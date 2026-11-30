# Changelog

Entries are listed in reverse chronological order.

## 6.0.0

* Update to `curve25519-dalek` `5.1`, which carries the fix for
  [RUSTSEC-2026-0620](https://rustsec.org/advisories/RUSTSEC-2026-0620.html)
  (scalar multiplication in the AVX-512 backend); no `4.x` release has it.
  With it: `group` `0.14`, `sha3` and `digest` `0.11`, `rand_core` `0.10`
  and `rand` `0.10`. A major version bump is required because the public API
  takes `curve25519-dalek` `5` types and `rand_core` `0.10` RNGs
  (`T: CryptoRng`).
* `merlin` stays at `3`, whose transcript RNG speaks `rand_core` `0.6`: the
  R1CS prover and verifier bridge the two internally (`src/rng.rs`).
* Replace `clear_on_drop` (unmaintained, RUSTSEC-2026-0283) with `zeroize`.
  The R1CS prover's secret vectors are now erased on drop; `.clear()` on them
  resolved to `Vec::clear`, which does not overwrite the memory.
* `thiserror` `2`, so errors carry their messages in `no_std` builds too.
* The `docs` feature builds on stable (`doc = include_str!` in place of the
  removed `doc(include)`), and the documentation's intra-doc links resolve.
* Edition 2024 (MSRV 1.85); `criterion` `0.8` for the benchmarks; `postcard`
  in place of `bincode` (unmaintained) in the serde round-trip tests.
* Proofs, generators and transcripts are unchanged: `tests/compat.rs` checks
  proofs made by `5.0.0` on `curve25519-dalek` `4` byte for byte.

## 5.0.1

* Support for `serde_json`. Any library trying to deserialize RangeProof from json would run into an error, which is now fixed.

## 5.0.0

* Change `curve25519-dalek-ng` dependency to `curve25519-dalek`. A major version bump is required because one cannot import `curve25519-dalek` and `bulletproofs` without conflicts.

## 4.0.0

* Update to `rand_core` `0.6`.  This requires a major version bump but the API
  is otherwise unchanged from the `3.x` series.

## 3.0.1

* Update repository URL.

## 3.0.0

* Add support for stable Rust.
* Update `curve25519-dalek` and internal dependencies.
* Tweaks to the (unstable) R1CS API.

## 2.0.0

* Switch from `failure` to `std`-compatible errors via `thiserror`.
* Update `rand`, `curve25519-dalek`, `merlin` versions.
* Adds `no_std` support by @xoloki.

## 1.0.4

* Change doc-include paths to allow compilation on the latest Rust nightly
  (which changed the path root).
* Various changes to the (unreleased, unstable) R1CS implementation, which is
  disabled in the released version of the code.

## 1.0.3

* Mistakes were made. Yanked and replaced by 1.0.4 above.

## 1.0.2

* Updates the library to use the renamed functions in Merlin 1.1.
* Adds additional validation checks to prevent identity points being used as
  part of a proof.  This does not appear to have security content, but is
  intended as a defense-in-depth mechanism.
  See [this comment][identity_comment] for more motivation.
* Documentation tweaks.

## 1.0.1

* Tweaks to crate metadata.
* Minor documentation changes.
* Adds a regression test for deserialize-and-verify for proofs created using
  v1.0.0, to ensure they continue to verify in future versions.

## 1.0.0

* Minor tweaks to the prerelease version.
* Preliminary support for R1CS proofs, but this feature is hard-disabled in the
  published crate.

## 1.0.0-pre.0

Initial prerelease version, supporting single and aggregated range proofs, and
multiparty proof aggregation.

[identity_comment]: https://github.com/dalek-cryptography/bulletproofs/pull/248#discussion_r251916724
