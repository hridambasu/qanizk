//! Common reference string (`Gen_crs`) and the Kiltz–Wee block `CRS(v)`.
//!
//! For `v = (v₁, v₂, v₃, v₄) ∈ Z_p⁴` the paper defines
//!
//! ```text
//! CRS(v) = ( g₁^{v₁} h₁^{v₃},  g₁^{v₂} h₁^{v₄},  g₂^{v₁} h₂^{v₂},  g₂^{v₃} h₂^{v₄} ) ∈ G₁² × G₂².
//! ```
//!
//! With `M = (1, w)ᵀ`, `A = (1, a)ᵀ` and `K_v = [[v₁, v₂], [v₃, v₄]]` this is
//! `([Mᵀ K_v]₁, [K_v A]₂)`. The map `v ↦ CRS(v)` is a homomorphism, so
//! `CRS(v + v') = CRS(v) + CRS(v')` componentwise (additive notation).
//!
//! The fixed part of the CRS is `CRS₀ = CRS(γ)` and the trapdoor is `γ`.
//! Indices `[1]`–`[4]` of the paper map to `g1[0]`, `g1[1]`, `g2[0]`, `g2[1]`.

use core::ops::{Add, Sub};

use ark_ec::{AffineRepr, CurveGroup, pairing::Pairing};
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};
use ark_std::{UniformRand, rand::Rng};

use crate::params::Params;

/// A vector `v ∈ Z_p⁴`, used for the trapdoor `γ` and its shares `α`, `β`, `κᵢ`.
pub type Share<E> = [<E as Pairing>::ScalarField; 4];

/// Samples a uniform share in `Z_p⁴`.
pub fn random_share<E: Pairing, R: Rng + ?Sized>(rng: &mut R) -> Share<E> {
    core::array::from_fn(|_| E::ScalarField::rand(rng))
}

/// A CRS block in `G₁² × G₂²`, kept in projective form while computing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Block<E: Pairing> {
    /// `[CRS[1], CRS[2]]` in `G₁`.
    pub g1: [E::G1; 2],
    /// `[CRS[3], CRS[4]]` in `G₂`.
    pub g2: [E::G2; 2],
}

impl<E: Pairing> Block<E> {
    /// `CRS(v)` for the parameters `par`.
    pub fn from_share(params: &Params<E>, v: &Share<E>) -> Self {
        let (g1, h1) = (params.g1.into_group(), params.h1.into_group());
        let (g2, h2) = (params.g2.into_group(), params.h2.into_group());
        Self {
            g1: [g1 * v[0] + h1 * v[2], g1 * v[1] + h1 * v[3]],
            g2: [g2 * v[0] + h2 * v[1], g2 * v[2] + h2 * v[3]],
        }
    }

    /// Affine form, for serialization inside a proof.
    pub fn to_affine(&self) -> BlockAffine<E> {
        let g1 = E::G1::normalize_batch(&self.g1);
        let g2 = E::G2::normalize_batch(&self.g2);
        BlockAffine {
            g1: [g1[0], g1[1]],
            g2: [g2[0], g2[1]],
        }
    }
}

impl<E: Pairing> Add for Block<E> {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        Self {
            g1: [self.g1[0] + rhs.g1[0], self.g1[1] + rhs.g1[1]],
            g2: [self.g2[0] + rhs.g2[0], self.g2[1] + rhs.g2[1]],
        }
    }
}

impl<E: Pairing> Sub for Block<E> {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        Self {
            g1: [self.g1[0] - rhs.g1[0], self.g1[1] - rhs.g1[1]],
            g2: [self.g2[0] - rhs.g2[0], self.g2[1] - rhs.g2[1]],
        }
    }
}

/// A CRS block in affine form: two elements of `G₁` and two of `G₂`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, CanonicalSerialize, CanonicalDeserialize)]
pub struct BlockAffine<E: Pairing> {
    /// `[CRS[1], CRS[2]]` in `G₁`.
    pub g1: [E::G1Affine; 2],
    /// `[CRS[3], CRS[4]]` in `G₂`.
    pub g2: [E::G2Affine; 2],
}

impl<E: Pairing> BlockAffine<E> {
    /// Projective form.
    pub fn to_group(&self) -> Block<E> {
        Block {
            g1: [self.g1[0].into_group(), self.g1[1].into_group()],
            g2: [self.g2[0].into_group(), self.g2[1].into_group()],
        }
    }
}

/// The QA-NIZK common reference string: the parameters and the fixed block
/// `CRS₀ = CRS(γ)`. The prover uses `CRS₀[1,2]` (in `G₁`), the verifier uses
/// `CRS₀[3,4]` (in `G₂`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, CanonicalSerialize, CanonicalDeserialize)]
pub struct Crs<E: Pairing> {
    /// Public parameters `par`.
    pub params: Params<E>,
    /// Fixed block `CRS₀`.
    pub crs0: BlockAffine<E>,
}

/// The simulation trapdoor `γ ∈ Z_p⁴`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Trapdoor<E: Pairing>(pub Share<E>);

impl<E: Pairing> Crs<E> {
    /// `Gen_crs(par, ρ)`: samples `γ ← Z_p⁴` and returns `(CRS(γ), γ)`.
    pub fn generate<R: Rng + ?Sized>(params: &Params<E>, rng: &mut R) -> (Self, Trapdoor<E>) {
        let gamma = random_share::<E, _>(rng);
        let crs = Self::from_trapdoor(params, &Trapdoor(gamma));
        (crs, Trapdoor(gamma))
    }

    /// The CRS determined by a given trapdoor.
    pub fn from_trapdoor(params: &Params<E>, trapdoor: &Trapdoor<E>) -> Self {
        Self {
            params: *params,
            crs0: Block::from_share(params, &trapdoor.0).to_affine(),
        }
    }
}
