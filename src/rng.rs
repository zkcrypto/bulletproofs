//! The two random number generator interfaces this crate meets.
//!
//! curve25519-dalek 5 draws scalars from a rand_core 0.10 RNG, and the
//! public API takes one; merlin 3 (its latest release, which arkworks shares)
//! builds its transcript RNG on rand_core 0.6. These carry one to the other
//! without changing a byte either draws.

use core::convert::Infallible;

/// A rand_core 0.10 cryptographic RNG presented as a rand_core 0.6 one, for
/// `merlin::TranscriptRngBuilder::finalize`.
pub(crate) struct Legacy<'a, R: rand_core::CryptoRng + ?Sized>(pub(crate) &'a mut R);

impl<R: rand_core::CryptoRng + ?Sized> rand_core06::RngCore for Legacy<'_, R> {
    fn next_u32(&mut self) -> u32 {
        self.0.next_u32()
    }

    fn next_u64(&mut self) -> u64 {
        self.0.next_u64()
    }

    fn fill_bytes(&mut self, dest: &mut [u8]) {
        self.0.fill_bytes(dest)
    }

    fn try_fill_bytes(&mut self, dest: &mut [u8]) -> Result<(), rand_core06::Error> {
        self.0.fill_bytes(dest);
        Ok(())
    }
}

impl<R: rand_core::CryptoRng + ?Sized> rand_core06::CryptoRng for Legacy<'_, R> {}

/// merlin's transcript RNG presented as a rand_core 0.10 cryptographic RNG,
/// for `Scalar::random`.
pub(crate) struct Transcribed(pub(crate) merlin::TranscriptRng);

impl rand_core::TryRng for Transcribed {
    type Error = Infallible;

    fn try_next_u32(&mut self) -> Result<u32, Infallible> {
        Ok(rand_core06::RngCore::next_u32(&mut self.0))
    }

    fn try_next_u64(&mut self) -> Result<u64, Infallible> {
        Ok(rand_core06::RngCore::next_u64(&mut self.0))
    }

    fn try_fill_bytes(&mut self, dst: &mut [u8]) -> Result<(), Infallible> {
        rand_core06::RngCore::fill_bytes(&mut self.0, dst);
        Ok(())
    }
}

impl rand_core::TryCryptoRng for Transcribed {}
