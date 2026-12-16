//! SPHF with pre-processing for an `n`-way disjunction, using switchers (§2.2)
//! in ElGamal form (Example 2.5).
//!
//! # Construction
//!
//! The statement is `St = St₁ ∨ … ∨ Stₙ` with `Stᵢ : Cᵢ ∈ L₁`, where `L₁` is the
//! DH language `{(g₁^r, h₁^r)}` in `G₁`. `Trans` adds one *switcher* per
//! statement and outputs the conjunction of disjunctions
//!
//! ```text
//! St' = (St₁ ∨ E₁) ∧ … ∧ (Stₙ ∨ Eₙ) ∧ Prod,
//! ```
//!
//! where switchers are ElGamal ciphertexts in `G₂` under a key `Y`:
//! `Eᵢ = (Aᵢ Y^{rᵢ}, G^{rᵢ})` with `Aᵢ ∈ {1, G}` and `G = g₂`. A switcher is
//! *true* (`Eᵢ ∈ L₂ = {(Y^s, G^s)}`) iff `Aᵢ = 1`. The constraint "at least one
//! switcher is false" is enforced by the clause `Prod`:
//!
//! ```text
//! (C₀ / G, C₁) ∈ L₂,     where (C₀, C₁) = ∏ᵢ Eᵢ = (A₁⋯Aₙ Y^r, G^r),  r = Σ rᵢ,
//! ```
//!
//! which holds iff `A₁⋯Aₙ = G` (Lemma 2.6). Knowing a witness for `St_k`, the
//! prover sets `A_k = G` and `Aᵢ = 1` for `i ≠ k` (Lemma 2.1).
//!
//! Each clause `Stᵢ ∨ Eᵢ` uses the two-language disjunction SPHF
//! [`OrSphf`]; `Prod` uses the DH SPHF in `G₂`, lifted to `G_T` with
//! [`lift_g2`]. The hash values are added in `G_T` (conjunction, Theorems 2.2
//! and 2.4). If no `Stᵢ` holds, either some clause has both sides false or
//! `Prod` is false, so the hash is uniform given `hp`.

use ark_ec::{AffineRepr, CurveGroup, pairing::Pairing, pairing::PairingOutput};
use ark_std::{UniformRand, Zero, rand::Rng};

use crate::{
    Error,
    params::{DhStatement, Params},
    sphf::{DhSphf, OrProjKey, OrSphf, OrWitness, Sphf, lift_g2},
};

/// Public parameters of the disjunction SPHF: the language parameters
/// `(g₁, h₁)` and the switcher group `G₂` with generator `G = g₂` and ElGamal
/// key `Y = G^y` (the exponent `y` is discarded).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SwitcherParams<E: Pairing> {
    /// Language parameters; only `g1`, `h1` and `g2` are used.
    pub params: Params<E>,
    /// ElGamal public key `Y ∈ G₂`.
    pub y: E::G2Affine,
}

impl<E: Pairing> SwitcherParams<E> {
    /// Samples the ElGamal key `Y`.
    pub fn setup<R: Rng + ?Sized>(params: &Params<E>, rng: &mut R) -> Self {
        let y = E::ScalarField::rand(rng);
        Self {
            params: *params,
            y: (params.g2.into_group() * y).into_affine(),
        }
    }

    fn generator(&self) -> E::G2 {
        self.params.g2.into_group()
    }
}

/// An ElGamal switcher `E = (A Y^r, G^r) ∈ G₂²`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Switcher<E: Pairing> {
    /// `A Y^r`.
    pub e0: E::G2,
    /// `G^r`.
    pub e1: E::G2,
}

impl<E: Pairing> Switcher<E> {
    /// Encrypts `A = G^{bit}` with randomness `r`: `bit = false` gives a true
    /// switcher, `bit = true` a false one.
    pub fn encrypt(sp: &SwitcherParams<E>, bit: bool, r: &E::ScalarField) -> Self {
        let g = sp.generator();
        let a = if bit { g } else { E::G2::zero() };
        Self {
            e0: a + sp.y.into_group() * r,
            e1: g * r,
        }
    }
}

/// `(C₀, C₁) = ∏ᵢ Eᵢ` (Lemma 2.6 (a)).
pub fn product<E: Pairing>(switchers: &[Switcher<E>]) -> Switcher<E> {
    switchers.iter().fold(
        Switcher {
            e0: E::G2::zero(),
            e1: E::G2::zero(),
        },
        |acc, s| Switcher {
            e0: acc.e0 + s.e0,
            e1: acc.e1 + s.e1,
        },
    )
}

/// The transformed instance `St'`: the original statements and the switchers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TransformedInstance<E: Pairing> {
    /// `C₁, …, Cₙ`.
    pub statements: Vec<DhStatement<E>>,
    /// `E₁, …, Eₙ`.
    pub switchers: Vec<Switcher<E>>,
}

/// The transformed witness `w'`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TransformedWitness<F> {
    /// One witness per clause `Stᵢ ∨ Eᵢ`.
    pub clauses: Vec<OrWitness<F>>,
    /// `r = Σ rᵢ`, the witness for `Prod`.
    pub product: F,
}

/// `Trans(crs, St, w)`: given a witness `r` for statement `k`, outputs the
/// switchers (false at `k`, true elsewhere) and the transformed witnesses.
pub fn trans<E: Pairing, R: Rng + ?Sized>(
    sp: &SwitcherParams<E>,
    statements: &[DhStatement<E>],
    k: usize,
    r: &E::ScalarField,
    rng: &mut R,
) -> Result<(TransformedInstance<E>, TransformedWitness<E::ScalarField>), Error> {
    let n = statements.len();
    if n == 0 {
        return Err(Error::EmptyDisjunction);
    }
    if k >= n {
        return Err(Error::IndexOutOfRange { index: k, len: n });
    }
    if !statements[k].is_opened_by(&sp.params, r) {
        return Err(Error::InvalidWitness);
    }
    let coins: Vec<E::ScalarField> = (0..n).map(|_| E::ScalarField::rand(rng)).collect();
    let switchers = coins
        .iter()
        .enumerate()
        .map(|(i, ri)| Switcher::encrypt(sp, i == k, ri))
        .collect();
    let clauses = coins
        .iter()
        .enumerate()
        .map(|(i, ri)| {
            if i == k {
                OrWitness::Left(*r)
            } else {
                OrWitness::Right(*ri)
            }
        })
        .collect();
    let product = coins.iter().copied().sum();
    Ok((
        TransformedInstance {
            statements: statements.to_vec(),
            switchers,
        },
        TransformedWitness { clauses, product },
    ))
}

/// The SPHF with pre-processing for `n`-way disjunctions of `L₁`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DisjunctionSphf<E: Pairing> {
    sp: SwitcherParams<E>,
    n: usize,
    clause: OrSphf<E>,
    prod: DhSphf<E::G2>,
}

/// Hashing key: one key per clause and one for `Prod`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HashKey<E: Pairing> {
    /// Keys of the clauses `Stᵢ ∨ Eᵢ`.
    pub clauses: Vec<[[E::ScalarField; 2]; 2]>,
    /// Key of `Prod`.
    pub product: [E::ScalarField; 2],
}

/// Projection key.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProjKey<E: Pairing> {
    /// Projection keys of the clauses.
    pub clauses: Vec<OrProjKey<E>>,
    /// Projection key of `Prod`.
    pub product: E::G2,
}

impl<E: Pairing> DisjunctionSphf<E> {
    /// The SPHF for disjunctions of `n` statements.
    pub fn new(sp: SwitcherParams<E>, n: usize) -> Self {
        let p = &sp.params;
        let basis2 = [sp.y.into_group(), p.g2.into_group()];
        Self {
            sp,
            n,
            clause: OrSphf {
                l1: [p.g1.into_group(), p.h1.into_group()],
                l2: basis2,
            },
            prod: DhSphf { basis: basis2 },
        }
    }

    /// Number of disjuncts.
    pub fn arity(&self) -> usize {
        self.n
    }

    fn prod_word(&self, switchers: &[Switcher<E>]) -> [E::G2; 2] {
        let c = product(switchers);
        [c.e0 - self.sp.generator(), c.e1]
    }

    fn clause_word(c: &DhStatement<E>, e: &Switcher<E>) -> ([E::G1; 2], [E::G2; 2]) {
        ([c.u1.into_group(), c.u2.into_group()], [e.e0, e.e1])
    }

    fn check_len(&self, word: &TransformedInstance<E>) {
        assert_eq!(word.statements.len(), self.n, "statement count");
        assert_eq!(word.switchers.len(), self.n, "switcher count");
    }
}

impl<E: Pairing> Sphf for DisjunctionSphf<E> {
    type Word = TransformedInstance<E>;
    type Witness = TransformedWitness<E::ScalarField>;
    type HashKey = HashKey<E>;
    type ProjKey = ProjKey<E>;
    type Output = PairingOutput<E>;

    fn hash_kg<R: Rng + ?Sized>(&self, rng: &mut R) -> HashKey<E> {
        HashKey {
            clauses: (0..self.n).map(|_| self.clause.hash_kg(rng)).collect(),
            product: self.prod.hash_kg(rng),
        }
    }

    fn proj_kg(&self, hk: &HashKey<E>) -> ProjKey<E> {
        ProjKey {
            clauses: hk.clauses.iter().map(|k| self.clause.proj_kg(k)).collect(),
            product: self.prod.proj_kg(&hk.product),
        }
    }

    fn hash(&self, hk: &HashKey<E>, word: &TransformedInstance<E>) -> PairingOutput<E> {
        self.check_len(word);
        let clauses = word
            .statements
            .iter()
            .zip(&word.switchers)
            .zip(&hk.clauses)
            .fold(PairingOutput::<E>::zero(), |acc, ((c, e), k)| {
                acc + self.clause.hash(k, &Self::clause_word(c, e))
            });
        let prod = self
            .prod
            .hash(&hk.product, &self.prod_word(&word.switchers));
        clauses + lift_g2::<E>(&self.sp.params.g1, &prod)
    }

    fn proj_hash(
        &self,
        hp: &ProjKey<E>,
        word: &TransformedInstance<E>,
        w: &TransformedWitness<E::ScalarField>,
    ) -> PairingOutput<E> {
        self.check_len(word);
        assert_eq!(w.clauses.len(), self.n, "witness count");
        let clauses = word
            .statements
            .iter()
            .zip(&word.switchers)
            .zip(&hp.clauses)
            .zip(&w.clauses)
            .fold(PairingOutput::<E>::zero(), |acc, (((c, e), k), wi)| {
                acc + self.clause.proj_hash(k, &Self::clause_word(c, e), wi)
            });
        let prod = self
            .prod
            .proj_hash(&hp.product, &self.prod_word(&word.switchers), &w.product);
        clauses + lift_g2::<E>(&self.sp.params.g1, &prod)
    }
}
