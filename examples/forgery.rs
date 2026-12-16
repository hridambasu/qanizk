//! Why the consistency equation (7) is needed.
//!
//! The previous version of the scheme never tied the on-the-fly CRS blocks to
//! the fixed `CRS₀`. For the false statement `C₁ = (g₁, 1)`, `C₂ = (1, h₁)`,
//! the trapdoor-free proof `Π = 1`, `CRS₁[3,4] = (CRS₀[3], 1)` passes the
//! Kiltz–Wee equations (5) and (6): it splits the trapdoor with a *matrix*
//! rather than a scalar. Equation (7) forces the split to be scalar (Lemma 3.4)
//! and rejects the forgery.
//!
//! Run with `cargo run --release --example forgery`.

use ark_bls12_381::{Bls12_381, G1Affine, G2Affine};
use ark_ec::AffineRepr;
use ark_std::rand::{SeedableRng, rngs::StdRng};
use qanizk::{
    crs::Crs,
    or2::{self, Equation, Proof, Statement},
    params::{DhStatement, Params},
};

fn main() {
    let rng = &mut StdRng::from_entropy();
    let params = Params::<Bls12_381>::setup(rng);
    let (crs, _) = Crs::generate(&params, rng);

    let id1 = G1Affine::zero();
    let stmt = Statement {
        c1: DhStatement {
            u1: params.g1,
            u2: id1,
        },
        c2: DhStatement {
            u1: id1,
            u2: params.h1,
        },
    };

    let mut forged = Proof::<Bls12_381> {
        pi: [id1; 4],
        crs1: crs.crs0,
    };
    forged.crs1.g2 = [crs.crs0.g2[0], G2Affine::zero()];

    println!("False statement C1 = (g1, 1), C2 = (1, h1); proof built without any trapdoor.");
    for (name, eq) in [
        ("(5) Kiltz-Wee check of C1", Equation::Five),
        ("(6) Kiltz-Wee check of C2", Equation::Six),
        ("(7) consistency of CRS1  ", Equation::Seven),
    ] {
        let ok = or2::verify_equation(&crs, &stmt, &forged, eq);
        println!("  {name}: {}", if ok { "passes" } else { "FAILS" });
    }
    let accepted = or2::verify(&crs, &stmt, &forged);
    println!(
        "Verifier decision: {}",
        if accepted { "accept" } else { "reject" }
    );
    assert!(!accepted);
}
