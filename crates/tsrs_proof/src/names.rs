//! Hygienic generated-name allocation.

use std::collections::BTreeSet;

/// Allocates names not already present in `used`.
#[derive(Clone, Debug, Default)]
pub struct NameAllocator {
    used: BTreeSet<String>,
}

impl NameAllocator {
    pub fn new(used: BTreeSet<String>) -> NameAllocator {
        NameAllocator { used }
    }

    pub fn reserve(&mut self, name: &str) {
        self.used.insert(name.to_owned());
    }

    /// Return `base` when unused, otherwise `base` with a numeric suffix.
    pub fn fresh(&mut self, base: &str) -> String {
        if self.used.insert(base.to_owned()) {
            return base.to_owned();
        }
        let mut index = 0usize;
        loop {
            let candidate = format!("{base}_{index}");
            index += 1;
            if self.used.insert(candidate.clone()) {
                return candidate;
            }
        }
    }
}
