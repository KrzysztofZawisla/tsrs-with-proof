//! Content-addressed certificate cache for incremental verification.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

use sha2::{Digest, Sha256};

use crate::ir::{Function, Program};
use crate::vc::{
    FunctionCertificate, Mode, certificate_for_function, collect_calls, replay_certificate,
};

const CACHE_PREFIX: &str = "tsrs-proof-cache-";
const CACHE_SCHEMA_VERSION: &str = "v3";

// Only discard coordinates and file digests. Module bindings, arithmetic,
// constants, contracts and the entire lowered body remain in the key.
pub(crate) fn semantic(f: &Function) -> Vec<u8> {
    fn strip(v: &mut serde_json::Value) {
        match v {
            serde_json::Value::Object(m)
                if m.len() == 4
                    && ["start", "end", "line", "column"]
                        .iter()
                        .all(|k| m.get(*k).is_some_and(serde_json::Value::is_u64)) =>
            {
                *v = serde_json::Value::Null;
            }
            serde_json::Value::Object(m) => m.values_mut().for_each(strip),
            serde_json::Value::Array(a) => a.iter_mut().for_each(strip),
            _ => {}
        }
    }
    let mut copy = f.clone();
    copy.source_hash = None;
    copy.line = 0;
    let Ok(mut value) = serde_json::to_value(&copy) else {
        // Wide integers outside JSON Value's range retain their full spelling.
        return serde_json::to_vec(&copy).expect("serializable IR");
    };
    strip(&mut value);
    serde_json::to_vec(&value).expect("serializable value")
}

/// Cumulative cache hit/miss/stale counters.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CacheStats {
    pub hits: usize,
    pub misses: usize,
    pub stale: usize,
}

/// A content-addressed on-disk cache of function certificates.
#[derive(Debug)]
pub struct CertificateCache {
    root: PathBuf,
    hits: AtomicUsize,
    misses: AtomicUsize,
    stale: AtomicUsize,
}

impl CertificateCache {
    pub fn new(root: impl Into<PathBuf>) -> CertificateCache {
        CertificateCache {
            root: root.into(),
            hits: AtomicUsize::new(0),
            misses: AtomicUsize::new(0),
            stale: AtomicUsize::new(0),
        }
    }

    pub fn root(&self) -> &Path {
        &self.root
    }

    pub fn stats(&self) -> CacheStats {
        CacheStats {
            hits: self.hits.load(Ordering::SeqCst),
            misses: self.misses.load(Ordering::SeqCst),
            stale: self.stale.load(Ordering::SeqCst),
        }
    }

    fn reset_stats(&self) {
        self.hits.store(0, Ordering::SeqCst);
        self.misses.store(0, Ordering::SeqCst);
        self.stale.store(0, Ordering::SeqCst);
    }

    /// Content key over the function IR, mode and every reachable callee's
    /// current IR. Coordinates are rebound only after validation.
    #[expect(
        clippy::unused_self,
        reason = "cache key derivation is exposed as a method on the cache object"
    )]
    pub fn key_for(&self, function: &Function, program: &Program, mode: Mode) -> String {
        let mut closure: BTreeMap<String, Function> = BTreeMap::new();
        closure.insert(function.name.clone(), function.clone());
        let mut pending: Vec<String> = collect_calls(&function.body).into_iter().collect();
        let mut visited = BTreeSet::new();
        while let Some(name) = pending.pop() {
            if !visited.insert(name.clone()) {
                continue;
            }
            if let Some(callee) = program.functions.iter().find(|candidate| candidate.name == name)
                && !closure.contains_key(&name)
            {
                closure.insert(name.clone(), callee.clone());
                pending.extend(collect_calls(&callee.body));
            }
        }
        let dependencies: Vec<_> = closure.values().map(semantic).collect();
        let payload =
            serde_json::to_vec(&(CACHE_SCHEMA_VERSION, mode, &function.name, &dependencies))
                .expect("proof cache key data is serializable");
        let digest = Sha256::digest(&payload);
        let mut key = String::with_capacity(digest.len() * 2);
        for byte in digest {
            use std::fmt::Write as _;
            let _ = write!(key, "{byte:02x}");
        }
        key
    }

    fn entry_path(&self, key: &str) -> PathBuf {
        self.root.join(format!("{CACHE_PREFIX}{key}.json"))
    }

    pub fn has_entry(&self, function: &Function, program: &Program, mode: Mode) -> bool {
        self.entry_path(&self.key_for(function, program, mode)).is_file()
    }

    /// Whether a parsed, replay-valid certificate is present, without
    /// changing cache statistics.
    pub fn has_valid_entry(&self, function: &Function, program: &Program, mode: Mode) -> bool {
        let path = self.entry_path(&self.key_for(function, program, mode));
        if !path.metadata().is_ok_and(|m| m.len() <= crate::vc::MAX_CERTIFICATE_JSON_BYTES as u64) {
            return false;
        }
        let Ok(json) = std::fs::read_to_string(path) else {
            return false;
        };
        let Ok(mut certificate) = FunctionCertificate::from_json(&json) else {
            return false;
        };
        crate::vc::refresh_cached(program, mode, &mut certificate).is_ok()
            && replay_certificate(function, program, mode, &certificate).is_ok()
    }

    /// Load and validate a cached certificate. Corrupt or stale entries count
    /// as stale misses and never fail verification.
    #[expect(
        clippy::unnecessary_wraps,
        reason = "cache I/O entry points share one fallible result shape"
    )]
    pub fn load(
        &self,
        function: &Function,
        program: &Program,
        mode: Mode,
    ) -> Result<Option<FunctionCertificate>, String> {
        let path = self.entry_path(&self.key_for(function, program, mode));
        let Ok(metadata) = std::fs::metadata(&path) else {
            self.misses.fetch_add(1, Ordering::SeqCst);
            return Ok(None);
        };
        if metadata.len() > crate::vc::MAX_CERTIFICATE_JSON_BYTES as u64 {
            self.stale.fetch_add(1, Ordering::SeqCst);
            self.misses.fetch_add(1, Ordering::SeqCst);
            return Ok(None);
        }
        let Ok(json) = std::fs::read_to_string(&path) else {
            self.misses.fetch_add(1, Ordering::SeqCst);
            return Ok(None);
        };
        let Ok(mut certificate) = FunctionCertificate::from_json(&json) else {
            self.stale.fetch_add(1, Ordering::SeqCst);
            self.misses.fetch_add(1, Ordering::SeqCst);
            return Ok(None);
        };
        if crate::vc::refresh_cached(program, mode, &mut certificate).is_ok()
            && replay_certificate(function, program, mode, &certificate).is_ok()
        {
            self.hits.fetch_add(1, Ordering::SeqCst);
            Ok(Some(certificate))
        } else {
            self.stale.fetch_add(1, Ordering::SeqCst);
            self.misses.fetch_add(1, Ordering::SeqCst);
            Ok(None)
        }
    }

    pub fn store(
        &self,
        function: &Function,
        program: &Program,
        mode: Mode,
        certificate: &FunctionCertificate,
    ) -> Result<(), String> {
        std::fs::create_dir_all(&self.root).map_err(|error| {
            format!("cannot create cache directory {}: {error}", self.root.display())
        })?;
        let path = self.entry_path(&self.key_for(function, program, mode));
        let json = certificate.to_json()?;
        let temporary = path.with_extension(format!("json.tmp-{}", std::process::id()));
        std::fs::write(&temporary, json).map_err(|error| {
            format!("cannot write cache entry {}: {error}", temporary.display())
        })?;
        if path.exists() {
            let _ = std::fs::remove_file(&path);
        }
        std::fs::rename(&temporary, &path).map_err(|error| {
            let _ = std::fs::remove_file(&temporary);
            format!("cannot publish cache entry {}: {error}", path.display())
        })?;
        Ok(())
    }

    /// Return a cached certificate on a hit, otherwise issue and store one.
    pub fn certificate_for_function_cached(
        &self,
        function: &Function,
        program: &Program,
        mode: Mode,
    ) -> Result<(FunctionCertificate, bool), String> {
        if let Some(certificate) = self.load(function, program, mode)? {
            return Ok((certificate, true));
        }
        let certificate = certificate_for_function(function, program, mode)?;
        let _ = self.store(function, program, mode, &certificate);
        Ok((certificate, false))
    }

    /// Remove cache entries owned by this cache (never unrelated files).
    pub fn clear(&self) -> Result<(), String> {
        let entries = match std::fs::read_dir(&self.root) {
            Ok(entries) => entries,
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(()),
            Err(error) => {
                return Err(format!(
                    "cannot read cache directory {}: {error}",
                    self.root.display()
                ));
            }
        };
        for entry in entries {
            let entry = entry.map_err(|error| {
                format!("cannot read cache entry in {}: {error}", self.root.display())
            })?;
            let name = entry.file_name();
            let name = name.to_string_lossy();
            let key = name.strip_prefix(CACHE_PREFIX).and_then(|name| name.strip_suffix(".json"));
            if key.is_some_and(|key| {
                key.len() == 64 && key.bytes().all(|byte| byte.is_ascii_hexdigit())
            }) {
                std::fs::remove_file(entry.path()).map_err(|error| {
                    format!("cannot remove cache entry {}: {error}", entry.path().display())
                })?;
            }
        }
        self.reset_stats();
        Ok(())
    }
}
