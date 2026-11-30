//! This release against bulletproofs 5.0.0 on curve25519-dalek 4, the release
//! it replaces: the same generators, and from the same random draws the same
//! proofs, byte for byte, which verify here.
//!
//! The vectors were made by 5.0.0 with `ChaChaRng::from_seed([7; 32])`
//! (rand_chacha 0.3), drawing the blindings and then proving with
//! `prove_single_with_rng` / `prove_multiple_with_rng`. rand_chacha 0.10's
//! ChaCha20 gives the same stream.

use bulletproofs::{BulletproofGens, PedersenGens, RangeProof};
use curve25519_dalek::ristretto::CompressedRistretto;
use curve25519_dalek::scalar::Scalar;
use merlin::Transcript;
use rand_chacha::ChaCha20Rng;
use rand_core::SeedableRng;

const B_BLINDING: &str = "8c9240b456a9e6dc65c377a1048d745f94a08cdb7f44cbcd7b46f34048871134";
const SINGLE_BLINDING: &str = "086565a2edb6121f62aeb259d634dadcbaa39a503cbb80b8e176643cb5d7d909";
const SINGLE_COMMITMENT: &str = "98e7b66d93f6cb1954a2ec588996ab7afe90472862f5020679c535b8a626637b";
const SINGLE_PROOF: [&str; 13] = [
    "ceb1852f9ef3395cab57f0095d49d0a3989fd3558b991ac0ca262fe8f923806daad51b18318b811b4af4b916fdb346c9",
    "f1cb061d98c6cbf0d604f0df08e7077bfa74b6571ed5b62daef8e3c240d94ca7fc1c228b98af4f9e3626a595437e734a",
    "a8fe061f4885c890ac142855a3bc5e634c666568377dfbf7a43498e2608b8a6046dfea26a3becb4c607ebf507b0df59a",
    "671090eb9370aa20b6e31cd4a15af802dfad93a8282c425eb6be1caa454a684f43751cf02ed5227b20a67ee59b3eb40e",
    "c118c9d722fb1c5c8ad92d20baabcdace3fa07b8ffabf3b114e7aeee443c33022aabbdd332fa30ad48c6c66065ca5dbd",
    "d2c9437e13516552a18b6f7dd513c126da574b658a71a273b49153200b16ae15de69dfae43ff66e90c2a956482130370",
    "f8bd3d79bac8fcb364f77b0d2a02bdd9d7fdff1199ba2fca167417b96eb98d18d4c9ba3c5d7882c93f2b06394657198b",
    "0ef74385ccfa3ea1fcd67a9c6f592111d6a33d7941dc4a37199b3c3572ade95990b4b302085dd5df15acc0d1a90a2a46",
    "2ea91b93494060fa60226df27daf0e5ee5b32daf7c2458faf458234e25f64f01429965c0cfd0500059f6de7b7e9e00e8",
    "70f7eb0db7c9395ebee327e86e501840e4f49e1d5444e32f549b025f8f4fe4f1b41c5eb1925ff9e831b2384da8507e32",
    "3cfa2d9568e76f5c3ca87c47338e91076dca4a12984863aa98a7655d8ef9094dea5904f80ec51afaf14b67c5916cd026",
    "933378d24988f32836e78b7449b2b0536b68a7f51e7a5ec478dd703edfb79fbe6ffac737648a6273a673520ea9e70d0f",
    "d55de3d75a9e20a02c0bdd8f4bfe02db5918f1b7dcd965004673001dac7b9106",
];
const MULTIPLE_VALUES: [u64; 4] = [0, 37, 1 << 40, u64::MAX];
const MULTIPLE_COMMITMENTS: [&str; 4] = [
    "a8e7c83e2c4f6c642ffe7b9542a9a7e4b4f11a661f3d6f180632ea321f2b2b62",
    "88e7b46171c2c7142fbab59978ac52cce479fb3a91f5fdfd8ac9d7861b42481c",
    "42155366303f0e9d489caeddd7a78a3a5f24481502825dec9ad242d0816cf07a",
    "d8323560bd204120abd8711b8f81b9d6e2b6308a7afcfb0fd0773d6509cda54e",
];
const MULTIPLE_PROOF: [&str; 17] = [
    "106c513ec40247444f1a80e7d6edac05faf184c74cba04603e1ac58de014197f2839687e6e531df3b796e341c4553668",
    "1f0fd02cc369b75d87669633a4be313f3086fe0f7206197ec7ba12eb3263bb948787ee31d8d5224b9e1a7e3e0fbcd274",
    "f69061bfbdd06135728f4b4174d761f790ec9c0af9d60052f95a139d1cbea72d21d1f5b4d1b0f0bd2d6eca99d9921a07",
    "c13ccd132fc0fdddfa4042ab6d49f50d65e55c0ba39fdf5817427ced0539d2ec0f416b9b4d99629fe3fe0c867307f30b",
    "0dddd995ed10459cded2e59ad057b71470446e8fcbcc82c62bdd16659aa5fc01c09d56738c95393c41831d9cc761ce4f",
    "5321ab59442a218e444088f4827aca50a65f28230056beb655cce5435f00bbaecc82b772d6f73c3fbe074970a237202e",
    "aa84c1424c5264ee5f3ec113cac299f0b6556b4a86ec0c6cd8d5dccb49e65035d20260d8b93572c28cbff5942ac6851e",
    "32f6d14f1ba88acde92577679daec76bb0296ea5a2f221b93e0d560bc164c58a832c4082786e0ced30302fc2261ba263",
    "a201584ec5e877b821911af311ac504bf1e5b3df3fb2b18e887d4bff690e5972268cd41d759b2bda85ace0100c158748",
    "281432a6f9fa13bbaf02a322e3cd0e44fabcbd97c73be5be9f1b084550287c8fa72e1b958842f6e357f49225096cb919",
    "24c1a97a91f288efd74d1e70b7f187c01e2bf32dff11251a7f5e6daaee60a8532896fd7f8e27f2bfe5afcde00b2c32a9",
    "9814fa35d76af5e038d30667efb4c55628ec505b662d50dcb7c017a3d09e7b2d3660651788a7092380c551b27cc1d33e",
    "f693a60f271e8abdbf22c8a9a5af4d52387c9c07d56e55a9c92347e5c3a4d02c486607ed2712c39d189634548d69fffb",
    "cb3f9a6d656cb5fa10e3d35484f21a4a84792c9ff10fd70cf4b8a3899591297d40306b5970cd750825d923166a7a6713",
    "e6394cc615a040754415bc936efb0dffed45fc5127bffa0a99c5b403ae9e3420b6cf6ba923557020d4d5d7c6e8525d73",
    "6e15b29e628ee0ab3a54e5945556232a875d372d5cdaacbcd7c75f3e762ee096a77a23bcdca89278e25910058b95f309",
    "a9f0d48fa58ea5e1e8132f5ada5f9e9d344ae0f267a3f7974572a18d42b55d02",
];

fn bytes(parts: &[&str]) -> Vec<u8> {
    hex::decode(parts.concat()).unwrap()
}

fn point(h: &str) -> CompressedRistretto {
    CompressedRistretto::from_slice(&hex::decode(h).unwrap()).unwrap()
}

#[test]
fn the_pedersen_generators_are_5_0_0s() {
    assert_eq!(
        hex::encode(PedersenGens::default().B_blinding.compress().as_bytes()),
        B_BLINDING
    );
}

#[test]
fn a_single_proof_is_5_0_0s_byte_for_byte() {
    let (pc, bp) = (PedersenGens::default(), BulletproofGens::new(64, 4));
    let mut rng = ChaCha20Rng::from_seed([7u8; 32]);
    let blinding = Scalar::random(&mut rng);
    assert_eq!(hex::encode(blinding.as_bytes()), SINGLE_BLINDING);
    let mut t = Transcript::new(b"bulletproofs-fixed compat single");
    let (proof, commitment) =
        RangeProof::prove_single_with_rng(&bp, &pc, &mut t, 1037578891, &blinding, 32, &mut rng)
            .unwrap();
    assert_eq!(hex::encode(commitment.as_bytes()), SINGLE_COMMITMENT);
    assert_eq!(proof.to_bytes(), bytes(&SINGLE_PROOF));
}

#[test]
fn an_aggregated_proof_is_5_0_0s_byte_for_byte() {
    let (pc, bp) = (PedersenGens::default(), BulletproofGens::new(64, 4));
    let mut rng = ChaCha20Rng::from_seed([7u8; 32]);
    let _single_blinding = Scalar::random(&mut rng);
    let mut t = Transcript::new(b"bulletproofs-fixed compat single");
    let _ = RangeProof::prove_single_with_rng(
        &bp,
        &pc,
        &mut t,
        1037578891,
        &_single_blinding,
        32,
        &mut rng,
    )
    .unwrap();
    let blindings: Vec<Scalar> = (0..4).map(|_| Scalar::random(&mut rng)).collect();
    let mut t = Transcript::new(b"bulletproofs-fixed compat multiple");
    let (proof, commitments) = RangeProof::prove_multiple_with_rng(
        &bp,
        &pc,
        &mut t,
        &MULTIPLE_VALUES,
        &blindings,
        64,
        &mut rng,
    )
    .unwrap();
    let expected: Vec<_> = MULTIPLE_COMMITMENTS.iter().map(|h| point(h)).collect();
    assert_eq!(commitments, expected);
    assert_eq!(proof.to_bytes(), bytes(&MULTIPLE_PROOF));
}

#[test]
fn proofs_made_by_5_0_0_verify() {
    let (pc, bp) = (PedersenGens::default(), BulletproofGens::new(64, 4));
    let single = RangeProof::from_bytes(&bytes(&SINGLE_PROOF)).unwrap();
    let mut t = Transcript::new(b"bulletproofs-fixed compat single");
    assert!(
        single
            .verify_single(&bp, &pc, &mut t, &point(SINGLE_COMMITMENT), 32)
            .is_ok()
    );

    let multiple = RangeProof::from_bytes(&bytes(&MULTIPLE_PROOF)).unwrap();
    let commitments: Vec<_> = MULTIPLE_COMMITMENTS.iter().map(|h| point(h)).collect();
    let mut t = Transcript::new(b"bulletproofs-fixed compat multiple");
    assert!(
        multiple
            .verify_multiple(&bp, &pc, &mut t, &commitments, 64)
            .is_ok()
    );

    // Bound to its statement: another commitment does not verify
    let mut t = Transcript::new(b"bulletproofs-fixed compat single");
    assert!(
        single
            .verify_single(&bp, &pc, &mut t, &commitments[1], 32)
            .is_err()
    );
}
