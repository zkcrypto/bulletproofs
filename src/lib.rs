#![cfg_attr(not(feature = "std"), no_std)]
#![cfg_attr(feature = "docs", deny(missing_docs))]
#![cfg_attr(feature = "docs", doc = include_str!("../README.md"))]
#![cfg_attr(
    feature = "docs",
    doc(html_root_url = "https://docs.rs/bulletproofs/6.0.0")
)]

extern crate alloc;

#[macro_use]
extern crate serde_derive;

#[cfg(feature = "yoloproofs")]
#[cfg(feature = "std")]
mod rng;
mod util;

#[cfg_attr(feature = "docs", doc = include_str!("../docs/notes-intro.md"))]
mod notes {
    #[cfg_attr(feature = "docs", doc = include_str!("../docs/notes-ipp.md"))]
    pub(crate) mod inner_product_proof {}
    #[cfg_attr(feature = "docs", doc = include_str!("../docs/notes-rp.md"))]
    pub(crate) mod range_proof {}
    #[cfg_attr(feature = "docs", doc = include_str!("../docs/notes-r1cs.md"))]
    pub(crate) mod r1cs_proof {}
}

mod errors;
mod generators;
mod inner_product_proof;
mod linear_proof;
mod range_proof;
mod transcript;

pub use crate::errors::ProofError;
pub use crate::generators::{BulletproofGens, BulletproofGensShare, PedersenGens};
pub use crate::linear_proof::LinearProof;
pub use crate::range_proof::RangeProof;

#[cfg_attr(feature = "docs", doc = include_str!("../docs/aggregation-api.md"))]
pub mod range_proof_mpc {
    pub use crate::errors::MPCError;
    pub use crate::range_proof::dealer;
    pub use crate::range_proof::messages;
    pub use crate::range_proof::party;
}

#[cfg(feature = "yoloproofs")]
#[cfg(feature = "std")]
pub mod r1cs;
