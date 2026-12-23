//! Helpers for the scanner's cooked JavaScript string representation.
//!
//! The scanner stores unpaired UTF-16 surrogates and reserved characters as
//! three-character escapes inside valid UTF-8. Ordinary Rust string operations
//! therefore do not directly match JavaScript string semantics; the functions
//! here decode the cooked text into code points or UTF-16 code units first.

use tsrs_core::stringutil::{
    code_point_to_surrogate_pair, decode_js_string_rune, encode_js_string_rune,
};

/// Decode a cooked string into JavaScript code points, combining surrogate pairs.
pub fn code_points(text: &str) -> Vec<u32> {
    let mut points = Vec::new();
    let mut rest = text;
    while !rest.is_empty() {
        let (rune, size) = decode_js_string_rune(rest);
        rest = &rest[size..];
        if (0xD800..0xDC00).contains(&rune) && !rest.is_empty() {
            let (low, low_size) = decode_js_string_rune(rest);
            if (0xDC00..0xE000).contains(&low) {
                points.push(0x10000 + ((rune - 0xD800) << 10) + (low - 0xDC00));
                rest = &rest[low_size..];
                continue;
            }
        }
        points.push(rune);
    }
    points
}

/// Length of a cooked string in UTF-16 code units.
pub fn utf16_length(text: &str) -> usize {
    code_points(text).iter().map(|code| if *code > 0xFFFF { 2 } else { 1 }).sum()
}

/// Split a cooked string into one cooked string per JavaScript code point.
pub fn code_point_strings(text: &str) -> Vec<String> {
    code_points(text).into_iter().map(encode_js_string_rune).collect()
}

/// UTF-16 code units of a cooked string.
pub fn utf16_units(text: &str) -> Vec<u16> {
    let mut units = Vec::new();
    for code in code_points(text) {
        if code > 0xFFFF {
            let (high, low) = code_point_to_surrogate_pair(code);
            units.push(high as u16);
            units.push(low as u16);
        } else {
            units.push(code as u16);
        }
    }
    units
}

/// One UTF-16 code unit at `index` as a cooked JavaScript string.
pub fn code_unit_string(text: &str, index: usize) -> Option<String> {
    utf16_units(text).get(index).map(|unit| encode_js_string_rune(u32::from(*unit)))
}

/// JavaScript string equality on cooked strings.
pub fn strings_equal(left: &str, right: &str) -> bool {
    utf16_units(left) == utf16_units(right)
}
