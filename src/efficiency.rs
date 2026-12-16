//! Proof sizes and verification costs (§3.4, Table 1).
//!
//! | Scheme             | `G₁`     | `G₂`      | pairing-product equations |
//! |--------------------|----------|-----------|---------------------------|
//! | Groth–Sahai        | `6n + 2` | `4n + 10` | `3n + 2`                  |
//! | This construction  | `4n − 2` | `2n − 2`  | `2n − 1`                  |
//!
//! For `n = 2`: `(6, 2)` elements against `(14, 18)`, and 3 equations
//! (12 pairings, or 6 when batched) against 8 (15 pairings).

/// Cost of a proof for an `n`-way disjunction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cost {
    /// Elements of `G₁` in the proof.
    pub g1: usize,
    /// Elements of `G₂` in the proof.
    pub g2: usize,
    /// Pairing-product equations checked by the verifier.
    pub equations: usize,
}

impl Cost {
    /// Size in bytes with compressed points of `g1_bytes` and `g2_bytes`
    /// (48 and 96 for BLS12-381).
    pub fn bytes(&self, g1_bytes: usize, g2_bytes: usize) -> usize {
        self.g1 * g1_bytes + self.g2 * g2_bytes
    }

    /// Total number of group elements.
    pub fn elements(&self) -> usize {
        self.g1 + self.g2
    }
}

/// Our argument for `n ≥ 1` disjuncts.
pub const fn ours(n: usize) -> Cost {
    assert!(n >= 1);
    Cost {
        g1: 4 * n - 2,
        g2: 2 * n - 2,
        equations: 2 * n - 1,
    }
}

/// Pairings in the batched verification equation of our argument.
pub const fn ours_batched_pairings(n: usize) -> usize {
    2 * n + 2
}

/// Groth–Sahai proof for the same statement, as counted in §3.4.
pub const fn groth_sahai(n: usize) -> Cost {
    Cost {
        g1: 6 * n + 2,
        g2: 4 * n + 10,
        equations: 3 * n + 2,
    }
}

/// Compressed point sizes of BLS12-381 in bytes: `(G₁, G₂)`.
pub const BLS12_381_POINT_BYTES: (usize, usize) = (48, 96);

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn two_disjuncts_match_section_3_4() {
        assert_eq!(
            ours(2),
            Cost {
                g1: 6,
                g2: 2,
                equations: 3
            }
        );
        assert_eq!(
            groth_sahai(2),
            Cost {
                g1: 14,
                g2: 18,
                equations: 8
            }
        );
        assert_eq!(ours_batched_pairings(2), 6);
        // "4 times shorter": 32 elements against 8.
        assert_eq!(groth_sahai(2).elements(), 4 * ours(2).elements());
    }

    #[test]
    fn ours_is_smaller_for_every_n() {
        for n in 1..200 {
            let (a, b) = (ours(n), groth_sahai(n));
            assert!(a.g1 < b.g1 && a.g2 < b.g2 && a.equations < b.equations);
        }
    }
}
