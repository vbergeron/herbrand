use std::fmt;

use sha2::{Digest as _, Sha256};

/// Names a content, wherever it comes from: two contents have the same digest only if they
/// are the same. This is SHA-256, so it can be computed again without this crate.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Digest([u8; 32]);

impl Digest {
    /// The length of each part comes before it, on 8 bytes, the smallest last. So
    /// `["ab", "c"]` and `["a", "bc"]` differ.
    pub fn of<P: AsRef<[u8]>>(parts: impl IntoIterator<Item = P>) -> Digest {
        let mut hash = Sha256::new();
        for part in parts {
            let part = part.as_ref();
            hash.update((part.len() as u64).to_be_bytes());
            hash.update(part);
        }
        Digest(hash.finalize().into())
    }

    /// Of these bytes, and nothing else: what `sha256sum` gives for a file.
    pub fn of_file(bytes: &[u8]) -> Digest {
        Digest(Sha256::digest(bytes).into())
    }
}

/// Reads what [`Display`](fmt::Display) writes, and only that.
impl std::str::FromStr for Digest {
    type Err = ();
    fn from_str(text: &str) -> Result<Digest, ()> {
        let hex = text.strip_prefix("sha256:").filter(|h| h.len() == 64).ok_or(())?;
        let mut bytes = [0; 32];
        for (i, c) in hex.bytes().enumerate() {
            let half = match c {
                b'0'..=b'9' => c - b'0',
                b'a'..=b'f' => c - b'a' + 10,
                _ => return Err(()),
            };
            bytes[i / 2] = bytes[i / 2] << 4 | half;
        }
        Ok(Digest(bytes))
    }
}

impl TryFrom<&[u8]> for Digest {
    type Error = ();
    fn try_from(bytes: &[u8]) -> Result<Digest, ()> {
        Ok(Digest(bytes.try_into().map_err(|_| ())?))
    }
}

/// So that a digest can be a part of another one.
impl AsRef<[u8]> for Digest {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

/// The name of the function comes first, so that another one can be used some day.
impl fmt::Display for Digest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "sha256:")?;
        self.0.iter().try_for_each(|b| write!(f, "{b:02x}"))
    }
}

impl fmt::Debug for Digest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self}")
    }
}
