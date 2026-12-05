module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki,
"Multivariate Hahn polynomials and difference equations", arXiv:2305.09170 (v3),
https://arxiv.org/abs/2305.09170. Original paper copyright (c) 2023-2025 Ryu Sasaki,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2305_09170.Operators

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Commutativity and Zero-Modes of Multivariate Hahn Difference Operators

This module establishes the mutual commutativity and zero-mode properties of the multivariate
Hahn difference operators defined in `Papers.arxiv_2305_09170.Operators`:

1. **Commutativity**: algebraic proof via the subset forward/backward/exchange intertwining
   identities that all operators `hahnTotalDiffOp` and `hahnDiffOpFamily` pairwise commute.
2. **Zero-modes**: annihilation of constants by every Hahn difference operator and annihilation by
   `hahnMinorDiffOp a r` (and `hahnDiffOpFamily a b N i` for `1 ≤ i`) of polynomials depending only
   on variables below the cutoff.

## Main declarations

* Commutativity: `Papers.arxiv_2305_09170.subsetExchangeOp_add_subsetForwardOp_subsetBackwardOp`,
  `Papers.arxiv_2305_09170.subsetExchangeOp_add_subsetBackwardOp_subsetForwardOp`,
  `Papers.arxiv_2305_09170.commute_subsetForwardOp_subsetExchangeOp`,
  `Papers.arxiv_2305_09170.commute_subsetBackwardOp_subsetExchangeOp`,
  `Papers.arxiv_2305_09170.commute_subsetExchangeOp_of_subset`,
  `Papers.arxiv_2305_09170.commute_hahnBirthDeathDiffOp_subsetExchangeOp`,
  `Papers.arxiv_2305_09170.commute_hahnMinorDiffOp`,
  `Papers.arxiv_2305_09170.commute_hahnBirthDeathDiffOp_hahnMinorDiffOp`,
  `Papers.arxiv_2305_09170.commute_hahnDiffOpFamily`,
  `Papers.arxiv_2305_09170.commute_hahnTotalDiffOp_hahnDiffOpFamily`.
* Zero-modes: `Papers.arxiv_2305_09170.hahnBirthDeathDiffOp_C`,
  `Papers.arxiv_2305_09170.hahnMinorDiffOp_C`, `Papers.arxiv_2305_09170.hahnTotalDiffOp_C`,
  `Papers.arxiv_2305_09170.hahnDiffOpFamily_C`,
  `Papers.arxiv_2305_09170.subsetExchangeOp_eq_zero_of_disjoint_vars`,
  `Papers.arxiv_2305_09170.hahnMinorDiffOp_eq_zero_of_vars_lt`,
  `Papers.arxiv_2305_09170.hahnDiffOpFamily_eq_zero_of_vars_lt`.

## Source correspondence

* Ryu Sasaki, "Multivariate Hahn polynomials and difference equations", arXiv:2305.09170v3:
  * `\label{prop:Htcomm}`: `Papers.arxiv_2305_09170.commute_hahnMinorDiffOp`,
    `Papers.arxiv_2305_09170.commute_hahnBirthDeathDiffOp_hahnMinorDiffOp`,
    `Papers.arxiv_2305_09170.commute_hahnDiffOpFamily`,
    `Papers.arxiv_2305_09170.commute_hahnTotalDiffOp_hahnDiffOpFamily`
  * `\label{prop:zero}`: `Papers.arxiv_2305_09170.hahnBirthDeathDiffOp_C`,
    `Papers.arxiv_2305_09170.hahnMinorDiffOp_C`, `Papers.arxiv_2305_09170.hahnTotalDiffOp_C`,
    `Papers.arxiv_2305_09170.hahnDiffOpFamily_C`,
    `Papers.arxiv_2305_09170.hahnMinorDiffOp_eq_zero_of_vars_lt`,
    `Papers.arxiv_2305_09170.hahnDiffOpFamily_eq_zero_of_vars_lt`.
-/

@[expose] public section

namespace Papers.arxiv_2305_09170

open MvPolynomial

/-! ### Section 4: Commutativity of All Difference Operators -/

section Commutativity

private lemma sum_erase_comm {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (S : Finset α) (g : α → α → β) :
    ∑ j ∈ S, ∑ k ∈ S.erase j, g j k = ∑ k ∈ S, ∑ j ∈ S.erase k, g j k := by
  have hL : ∑ j ∈ S, ∑ k ∈ S.erase j, g j k = ∑ j ∈ S, ∑ k ∈ S, if k ≠ j then g j k else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_filter, Finset.filter_ne']
  have hR : ∑ k ∈ S, ∑ j ∈ S.erase k, g j k = ∑ k ∈ S, ∑ j ∈ S, if j ≠ k then g j k else 0 :=
    Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.sum_filter, Finset.filter_ne']
  rw [hL, hR, Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    by_cases h : j = k <;> simp [h, Ne.symm]

private lemma sum_erase_add_diag {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (S : Finset α) (g : α → α → β) :
    (∑ j ∈ S, ∑ k ∈ S.erase j, g j k) + ∑ j ∈ S, g j j = ∑ j ∈ S, ∑ k ∈ S, g j k := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [add_comm, Finset.add_sum_erase S _ hj]

private lemma sum_prod_mul {α R : Type*} [CommRing R] (A B : Finset α) (f g : α → R) (p : R) :
    ∑ j ∈ A, ∑ k ∈ B, f j * g k * p = (∑ j ∈ A, f j) * (∑ k ∈ B, g k) * p := by
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]

/-- Fundamental forward-backward identity for subset operators:
`H_S(p) + F_S(G_S(p)) = (x_S + 1)(x_S + a_S) p`. -/
theorem subsetExchangeOp_add_subsetForwardOp_subsetBackwardOp {n : ℕ} (a : Fin n → ℝ)
    (S : Finset (Fin n)) (p : MvPolynomial (Fin n) ℝ) :
    subsetExchangeOp a S p + subsetForwardOp a S (subsetBackwardOp S p) =
      (subsetCoordPoly S + 1) * (subsetCoordPoly S + C (∑ k ∈ S, a k)) * p := by
  refine MvPolynomial.funext fun x ↦ ?_
  rw [map_add, eval_subsetExchangeOp, eval_subsetForwardOp]
  simp only [eval_subsetBackwardOp, map_mul, map_add, map_one, eval_subsetCoordPoly, eval_C]
  have hfg :
      ∑ k ∈ S, (x k + a k) *
          ∑ j ∈ S, (x + Pi.single (M := fun _ ↦ ℝ) k 1) j *
            eval (x + Pi.single (M := fun _ ↦ ℝ) k 1 - Pi.single j 1) p =
        (∑ k ∈ S, (x k + a k) * (x k + 1)) * eval x p +
          ∑ j ∈ S, ∑ k ∈ S.erase j,
            x j * (x k + a k) * eval (x - Pi.single j 1 + Pi.single k 1) p := by
    have hsplit : ∀ k ∈ S,
        (x k + a k) *
            ∑ j ∈ S, (x + Pi.single (M := fun _ ↦ ℝ) k 1) j *
              eval (x + Pi.single (M := fun _ ↦ ℝ) k 1 - Pi.single j 1) p =
          (x k + a k) * (x k + 1) * eval x p +
            ∑ j ∈ S.erase k, x j * (x k + a k) * eval (x - Pi.single j 1 + Pi.single k 1) p := by
      intro k hk
      rw [← Finset.add_sum_erase S _ hk, mul_add]
      congr 1
      · simp [mul_assoc]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
        have hshift :
            x + Pi.single (M := fun _ ↦ ℝ) k 1 - Pi.single j 1 =
              x - Pi.single j 1 + Pi.single k 1 := by abel
        have hcoord : (x + Pi.single (M := fun _ ↦ ℝ) k 1) j = x j := by simp [hjk]
        rw [hcoord, hshift]; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.sum_mul]
    congr 1
    exact (sum_erase_comm S _).symm
  have hexch :
      ∑ j ∈ S, ∑ k ∈ S.erase j,
          x j * (x k + a k) * (eval x p - eval (x - Pi.single j 1 + Pi.single k 1) p) =
        (∑ j ∈ S, ∑ k ∈ S.erase j, x j * (x k + a k)) * eval x p -
          ∑ j ∈ S, ∑ k ∈ S.erase j,
            x j * (x k + a k) * eval (x - Pi.single j 1 + Pi.single k 1) p := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  have hdiag :
      (∑ j ∈ S, ∑ k ∈ S.erase j, x j * (x k + a k)) + ∑ k ∈ S, (x k + a k) * (x k + 1) =
        ((∑ k ∈ S, x k) + 1) * ((∑ k ∈ S, x k) + ∑ k ∈ S, a k) := by
    have h2 : ∑ k ∈ S, (x k + a k) * (x k + 1) =
        (∑ k ∈ S, x k * (x k + a k)) + ∑ k ∈ S, (x k + a k) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have h3 := sum_prod_mul S S x (fun k ↦ x k + a k) 1
    simp only [mul_one] at h3
    rw [h2, ← add_assoc, sum_erase_add_diag S (fun j k ↦ x j * (x k + a k)), h3,
      Finset.sum_add_distrib]
    ring
  rw [hfg, hexch]
  linear_combination hdiag * eval x p

/-- Fundamental backward-forward identity for subset operators:
`H_S(p) + G_S(F_S(p)) = x_S (x_S + a_S - 1) p`. -/
theorem subsetExchangeOp_add_subsetBackwardOp_subsetForwardOp {n : ℕ} (a : Fin n → ℝ)
    (S : Finset (Fin n)) (p : MvPolynomial (Fin n) ℝ) :
    subsetExchangeOp a S p + subsetBackwardOp S (subsetForwardOp a S p) =
      subsetCoordPoly S * (subsetCoordPoly S + C (∑ k ∈ S, a k) - 1) * p := by
  refine MvPolynomial.funext fun x ↦ ?_
  rw [map_add, eval_subsetExchangeOp, eval_subsetBackwardOp]
  simp only [eval_subsetForwardOp, map_mul, map_sub, map_add, map_one, eval_subsetCoordPoly, eval_C]
  have hgf :
      ∑ j ∈ S, x j *
          ∑ k ∈ S, ((x - Pi.single (M := fun _ ↦ ℝ) j 1) k + a k) *
            eval (x - Pi.single (M := fun _ ↦ ℝ) j 1 + Pi.single k 1) p =
        (∑ j ∈ S, x j * (x j + a j - 1)) * eval x p +
          ∑ j ∈ S, ∑ k ∈ S.erase j,
            x j * (x k + a k) * eval (x - Pi.single j 1 + Pi.single k 1) p := by
    have hsplit : ∀ j ∈ S,
        x j *
            ∑ k ∈ S, ((x - Pi.single (M := fun _ ↦ ℝ) j 1) k + a k) *
              eval (x - Pi.single (M := fun _ ↦ ℝ) j 1 + Pi.single k 1) p =
          x j * (x j + a j - 1) * eval x p +
            ∑ k ∈ S.erase j, x j * (x k + a k) * eval (x - Pi.single j 1 + Pi.single k 1) p := by
      intro j hj
      rw [← Finset.add_sum_erase S _ hj, mul_add]
      congr 1
      · have hjj : (x - Pi.single (M := fun _ ↦ ℝ) j 1) j = x j - 1 := by simp
        rw [hjj, sub_add_cancel]; ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hcoord : (x - Pi.single (M := fun _ ↦ ℝ) j 1) k = x k := by simp [hkj]
        rw [hcoord]; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hexch :
      ∑ j ∈ S, ∑ k ∈ S.erase j,
          x j * (x k + a k) * (eval x p - eval (x - Pi.single j 1 + Pi.single k 1) p) =
        (∑ j ∈ S, ∑ k ∈ S.erase j, x j * (x k + a k)) * eval x p -
          ∑ j ∈ S, ∑ k ∈ S.erase j,
            x j * (x k + a k) * eval (x - Pi.single j 1 + Pi.single k 1) p := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  have hdiag :
      (∑ j ∈ S, ∑ k ∈ S.erase j, x j * (x k + a k)) + ∑ j ∈ S, x j * (x j + a j - 1) =
        (∑ k ∈ S, x k) * ((∑ k ∈ S, x k) + ∑ k ∈ S, a k - 1) := by
    have h2 : ∑ j ∈ S, x j * (x j + a j - 1) =
        (∑ j ∈ S, x j * (x j + a j)) - ∑ j ∈ S, x j := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have h3 := sum_prod_mul S S x (fun k ↦ x k + a k) 1
    simp only [mul_one] at h3
    rw [h2, ← add_sub_assoc, sum_erase_add_diag S (fun j k ↦ x j * (x k + a k)), h3,
      Finset.sum_add_distrib]
    ring
  rw [hgf, hexch]
  linear_combination hdiag * eval x p

/-- Intertwining of `subsetForwardOp a S` with multiplication by `subsetCoordPoly S`. -/
theorem subsetForwardOp_mul_subsetCoordPoly {n : ℕ} (a : Fin n → ℝ) (S : Finset (Fin n))
    (p : MvPolynomial (Fin n) ℝ) :
    subsetForwardOp a S (subsetCoordPoly S * p) =
      (subsetCoordPoly S + 1) * subsetForwardOp a S p := by
  simp only [subsetForwardOp_apply, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [coordShiftPos_subsetCoordPoly_of_mem hk]; ring

/-- Intertwining of `subsetBackwardOp S` with multiplication by `subsetCoordPoly S`. -/
theorem subsetBackwardOp_mul_subsetCoordPoly {n : ℕ} (S : Finset (Fin n))
    (p : MvPolynomial (Fin n) ℝ) :
    subsetBackwardOp S (subsetCoordPoly S * p) =
      (subsetCoordPoly S - 1) * subsetBackwardOp S p := by
  simp only [subsetBackwardOp_apply, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [coordShiftNeg_subsetCoordPoly_of_mem hj]; ring

/-- The subset forward operator `F_S` commutes with the subset exchange operator `H_S`. -/
theorem commute_subsetForwardOp_subsetExchangeOp {n : ℕ} (a : Fin n → ℝ) (S : Finset (Fin n)) :
    Commute (subsetForwardOp a S) (subsetExchangeOp a S) := by
  refine LinearMap.ext fun p ↦ ?_
  change subsetForwardOp a S (subsetExchangeOp a S p) = subsetExchangeOp a S (subsetForwardOp a S p)
  have h1 := subsetExchangeOp_add_subsetForwardOp_subsetBackwardOp a S (subsetForwardOp a S p)
  have h2 := congrArg (subsetForwardOp a S)
    (subsetExchangeOp_add_subsetBackwardOp_subsetForwardOp a S p)
  have hmulC : ∀ (c : ℝ) (q : MvPolynomial (Fin n) ℝ),
      subsetForwardOp a S (C c * q) = C c * subsetForwardOp a S q := fun c q ↦ by
    simpa [smul_eq_C_mul] using (subsetForwardOp a S).map_smul c q
  have hlin :
      subsetForwardOp a S
          (subsetCoordPoly S * (subsetCoordPoly S + C (∑ k ∈ S, a k) - 1) * p) =
        (subsetCoordPoly S + 1) * (subsetCoordPoly S + C (∑ k ∈ S, a k)) *
          subsetForwardOp a S p := by
    have hexp : (subsetCoordPoly S + C (∑ k ∈ S, a k) - 1) * p =
        subsetCoordPoly S * p + C (∑ k ∈ S, a k) * p - p := by ring
    rw [mul_assoc, subsetForwardOp_mul_subsetCoordPoly, hexp, map_sub, map_add,
      subsetForwardOp_mul_subsetCoordPoly, hmulC]
    ring
  rw [map_add, hlin] at h2
  rw [eq_sub_of_add_eq h2, eq_sub_of_add_eq h1]

/-- The subset backward operator `G_S` commutes with the subset exchange operator `H_S`. -/
theorem commute_subsetBackwardOp_subsetExchangeOp {n : ℕ} (a : Fin n → ℝ) (S : Finset (Fin n)) :
    Commute (subsetBackwardOp S) (subsetExchangeOp a S) := by
  refine LinearMap.ext fun p ↦ ?_
  change subsetBackwardOp S (subsetExchangeOp a S p) = subsetExchangeOp a S (subsetBackwardOp S p)
  have h1 := subsetExchangeOp_add_subsetBackwardOp_subsetForwardOp a S (subsetBackwardOp S p)
  have h2 := congrArg (subsetBackwardOp S)
    (subsetExchangeOp_add_subsetForwardOp_subsetBackwardOp a S p)
  have hmulC : ∀ (c : ℝ) (q : MvPolynomial (Fin n) ℝ),
      subsetBackwardOp S (C c * q) = C c * subsetBackwardOp S q := fun c q ↦ by
    simpa [smul_eq_C_mul] using (subsetBackwardOp S).map_smul c q
  have hlin :
      subsetBackwardOp S
          ((subsetCoordPoly S + 1) * (subsetCoordPoly S + C (∑ k ∈ S, a k)) * p) =
        subsetCoordPoly S * (subsetCoordPoly S + C (∑ k ∈ S, a k) - 1) *
          subsetBackwardOp S p := by
    have hexp1 : (subsetCoordPoly S + 1) * (subsetCoordPoly S + C (∑ k ∈ S, a k)) * p =
        subsetCoordPoly S * ((subsetCoordPoly S + C (∑ k ∈ S, a k)) * p) +
          (subsetCoordPoly S + C (∑ k ∈ S, a k)) * p := by ring
    have hexp2 : (subsetCoordPoly S + C (∑ k ∈ S, a k)) * p =
        subsetCoordPoly S * p + C (∑ k ∈ S, a k) * p := by ring
    rw [hexp1, map_add, subsetBackwardOp_mul_subsetCoordPoly, hexp2, map_add,
      subsetBackwardOp_mul_subsetCoordPoly, hmulC]
    ring
  rw [map_add, hlin] at h2
  rw [eq_sub_of_add_eq h2, eq_sub_of_add_eq h1]

private lemma subsetExchangeOp_mul_left_of_invariant {n : ℕ} (a : Fin n → ℝ)
    (S : Finset (Fin n)) {q : MvPolynomial (Fin n) ℝ}
    (hq : ∀ j ∈ S, ∀ k ∈ S.erase j, coordShiftExch j k q = q) (p : MvPolynomial (Fin n) ℝ) :
    subsetExchangeOp a S (q * p) = q * subsetExchangeOp a S p := by
  simp only [subsetExchangeOp_apply, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hq j hj k hk]; ring

private lemma subsetExchangeOp_taylorAlgEquiv_of_eq_zero {n : ℕ} (a : Fin n → ℝ)
    (S : Finset (Fin n)) {v : Fin n → ℝ} (hv : ∀ j ∈ S, v j = 0) (p : MvPolynomial (Fin n) ℝ) :
    subsetExchangeOp a S (taylorAlgEquiv v p) = taylorAlgEquiv v (subsetExchangeOp a S p) := by
  simp only [subsetExchangeOp_apply, map_sum, map_mul, map_sub, map_add, taylorAlgEquiv_apply,
    taylor_X, taylor_C]
  refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ ?_
  have hkS : k ∈ S := Finset.mem_of_mem_erase hk
  have hcomm : coordShiftExch j k (taylor v p) = taylor v (coordShiftExch j k p) := by
    simp only [coordShiftExch_def, taylorAlgEquiv_apply, taylor_taylor, add_comm]
  rw [hv j hj, hv k hkS, map_zero, add_zero, add_zero, hcomm]

private lemma commute_subsetForwardOp_subsetExchangeOp_of_disjoint {n : ℕ} (a : Fin n → ℝ)
    {D S : Finset (Fin n)} (hDS : Disjoint D S) :
    Commute (subsetForwardOp a D) (subsetExchangeOp a S) := by
  refine LinearMap.ext fun p ↦ ?_
  change subsetForwardOp a D (subsetExchangeOp a S p) = subsetExchangeOp a S (subsetForwardOp a D p)
  simp only [subsetForwardOp_apply, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmS : m ∉ S := Finset.disjoint_left.mp hDS hm
  have hmul : subsetExchangeOp a S ((X m + C (a m)) * coordShiftPos m p) =
      (X m + C (a m)) * subsetExchangeOp a S (coordShiftPos m p) :=
    subsetExchangeOp_mul_left_of_invariant a S (fun j hj k hk ↦ by
      simp [show m ≠ j from fun h ↦ hmS (h ▸ hj),
        show m ≠ k from fun h ↦ hmS (h ▸ Finset.mem_of_mem_erase hk)]) _
  rw [hmul, coordShiftPos_def, subsetExchangeOp_taylorAlgEquiv_of_eq_zero a S]
  exact fun j hj ↦ Pi.single_eq_of_ne (fun h : j = m ↦ hmS (h ▸ hj)) 1

private lemma commute_subsetBackwardOp_subsetExchangeOp_of_disjoint {n : ℕ} (a : Fin n → ℝ)
    {D S : Finset (Fin n)} (hDS : Disjoint D S) :
    Commute (subsetBackwardOp D) (subsetExchangeOp a S) := by
  refine LinearMap.ext fun p ↦ ?_
  change subsetBackwardOp D (subsetExchangeOp a S p) = subsetExchangeOp a S (subsetBackwardOp D p)
  simp only [subsetBackwardOp_apply, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmS : m ∉ S := Finset.disjoint_left.mp hDS hm
  have hmul : subsetExchangeOp a S (X m * coordShiftNeg m p) =
      X m * subsetExchangeOp a S (coordShiftNeg m p) :=
    subsetExchangeOp_mul_left_of_invariant a S (fun j hj k hk ↦ by
      simp [show m ≠ j from fun h ↦ hmS (h ▸ hj),
        show m ≠ k from fun h ↦ hmS (h ▸ Finset.mem_of_mem_erase hk)]) _
  rw [hmul, coordShiftNeg_def, subsetExchangeOp_taylorAlgEquiv_of_eq_zero a S]
  exact fun j hj ↦ Pi.single_eq_of_ne (fun h : j = m ↦ hmS (h ▸ hj)) (-1)

private lemma commute_apply {n : ℕ} {f g : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ}
    (h : Commute f g) (p : MvPolynomial (Fin n) ℝ) : g (f p) = f (g p) :=
  (LinearMap.congr_fun h.eq p).symm

private lemma commute_subsetExchangeOp_of_disjoint {n : ℕ} (a : Fin n → ℝ)
    {D S : Finset (Fin n)} (hDS : Disjoint D S) :
    Commute (subsetExchangeOp a D) (subsetExchangeOp a S) := by
  refine LinearMap.ext fun p ↦ ?_
  change subsetExchangeOp a D (subsetExchangeOp a S p) =
    subsetExchangeOp a S (subsetExchangeOp a D p)
  simp only [subsetExchangeOp_apply (S := D), map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun l hl ↦ ?_
  have hmS : m ∉ S := Finset.disjoint_left.mp hDS hm
  have hlS : l ∉ S := Finset.disjoint_left.mp hDS (Finset.mem_of_mem_erase hl)
  have hmul : subsetExchangeOp a S (X m * (X l + C (a l)) * (p - coordShiftExch m l p)) =
      X m * (X l + C (a l)) * subsetExchangeOp a S (p - coordShiftExch m l p) :=
    subsetExchangeOp_mul_left_of_invariant a S (fun j hj k hk ↦ by
      simp [show m ≠ j from fun h ↦ hmS (h ▸ hj),
        show m ≠ k from fun h ↦ hmS (h ▸ Finset.mem_of_mem_erase hk),
        show l ≠ j from fun h ↦ hlS (h ▸ hj),
        show l ≠ k from fun h ↦ hlS (h ▸ Finset.mem_of_mem_erase hk)]) _
  rw [hmul, map_sub, coordShiftExch_def, subsetExchangeOp_taylorAlgEquiv_of_eq_zero a S]
  exact fun j hj ↦ by
    simp [show j ≠ l from fun h ↦ hlS (h ▸ hj), show j ≠ m from fun h ↦ hmS (h ▸ hj)]

private lemma subsetExchangeOp_union_of_disjoint {n : ℕ} (a : Fin n → ℝ)
    {D S : Finset (Fin n)} (hDS : Disjoint D S) (p : MvPolynomial (Fin n) ℝ) :
    subsetExchangeOp a (D ∪ S) p =
      subsetExchangeOp a D p + subsetExchangeOp a S p +
        subsetCoordPoly D * (subsetCoordPoly S + C (∑ k ∈ S, a k)) * p +
        (subsetCoordPoly D + C (∑ k ∈ D, a k)) * subsetCoordPoly S * p -
        subsetBackwardOp D (subsetForwardOp a S p) -
        subsetForwardOp a D (subsetBackwardOp S p) := by
  have hsplit :
      subsetExchangeOp a (D ∪ S) p =
        (subsetExchangeOp a D p +
            ∑ j ∈ D, ∑ k ∈ S, X j * (X k + C (a k)) * (p - coordShiftExch j k p)) +
          (∑ j ∈ S, ∑ k ∈ D, X j * (X k + C (a k)) * (p - coordShiftExch j k p) +
            subsetExchangeOp a S p) := by
    rw [subsetExchangeOp_apply, Finset.sum_union hDS]
    congr 1
    · rw [subsetExchangeOp_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjS : j ∉ S := Finset.disjoint_left.mp hDS hj
      have herase : (D ∪ S).erase j = D.erase j ∪ S := by
        ext k; by_cases hkj : k = j <;> simp [hkj, hjS]
      rw [herase, Finset.sum_union (hDS.mono_left (Finset.erase_subset ..))]
    · rw [subsetExchangeOp_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjD : j ∉ D := Finset.disjoint_right.mp hDS hj
      have herase : (D ∪ S).erase j = D ∪ S.erase j := by
        ext k; by_cases hkj : k = j <;> simp [hkj, hjD]
      rw [herase, Finset.sum_union (hDS.mono_right (Finset.erase_subset ..))]
  have hcross1 :
      ∑ j ∈ D, ∑ k ∈ S, X j * (X k + C (a k)) * (p - coordShiftExch j k p) =
        subsetCoordPoly D * (subsetCoordPoly S + C (∑ k ∈ S, a k)) * p -
          subsetBackwardOp D (subsetForwardOp a S p) := by
    have h1 : ∑ j ∈ D, ∑ k ∈ S, X j * (X k + C (a k)) * p =
        subsetCoordPoly D * (subsetCoordPoly S + C (∑ k ∈ S, a k)) * p := by
      rw [sum_prod_mul D S (fun j ↦ X j) (fun k ↦ X k + C (a k)) p, subsetCoordPoly_def,
        subsetCoordPoly_def, map_sum, ← Finset.sum_add_distrib]
    have h2 : ∑ j ∈ D, ∑ k ∈ S, X j * (X k + C (a k)) * coordShiftExch j k p =
        subsetBackwardOp D (subsetForwardOp a S p) := by
      rw [subsetBackwardOp_apply, subsetForwardOp_apply]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkj : k ≠ j := fun h ↦ Finset.disjoint_left.mp hDS hj (h ▸ hk)
      rw [map_mul, map_add, coordShiftExch_eq_comp', coordShiftNeg_X, Pi.single_eq_of_ne hkj,
        map_zero, add_zero, coordShiftNeg_C]; ring
    simp only [mul_sub, Finset.sum_sub_distrib, h1, h2]
  have hcross2 :
      ∑ j ∈ S, ∑ k ∈ D, X j * (X k + C (a k)) * (p - coordShiftExch j k p) =
        (subsetCoordPoly D + C (∑ k ∈ D, a k)) * subsetCoordPoly S * p -
          subsetForwardOp a D (subsetBackwardOp S p) := by
    have h1 : ∑ j ∈ S, ∑ k ∈ D, X j * (X k + C (a k)) * p =
        (subsetCoordPoly D + C (∑ k ∈ D, a k)) * subsetCoordPoly S * p := by
      rw [sum_prod_mul S D (fun j ↦ X j) (fun k ↦ X k + C (a k)) p, subsetCoordPoly_def,
        subsetCoordPoly_def, map_sum, ← Finset.sum_add_distrib, mul_comm (∑ j ∈ S, X j)]
    have h2 : ∑ j ∈ S, ∑ k ∈ D, X j * (X k + C (a k)) * coordShiftExch j k p =
        subsetForwardOp a D (subsetBackwardOp S p) := by
      rw [Finset.sum_comm, subsetForwardOp_apply, subsetBackwardOp_apply]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≠ k := fun h ↦ Finset.disjoint_left.mp hDS hk (h ▸ hj)
      rw [map_mul, coordShiftExch_eq_comp, coordShiftPos_X, Pi.single_eq_of_ne hjk, map_zero,
        add_zero]; ring
    simp only [mul_sub, Finset.sum_sub_distrib, h1, h2]
  rw [hsplit, hcross1, hcross2]; ring

/-- Nested subset exchange operators commute: if `S ⊆ T`, then `H_T` commutes with `H_S`. -/
theorem commute_subsetExchangeOp_of_subset {n : ℕ} (a : Fin n → ℝ)
    {S T : Finset (Fin n)} (hST : S ⊆ T) :
    Commute (subsetExchangeOp a T) (subsetExchangeOp a S) := by
  let D := T \ S
  have hDS : Disjoint D S := Finset.sdiff_disjoint
  have hT : D ∪ S = T := Finset.sdiff_union_of_subset hST
  have hHD := commute_subsetExchangeOp_of_disjoint a hDS
  have hFD := commute_subsetForwardOp_subsetExchangeOp_of_disjoint a hDS
  have hGD := commute_subsetBackwardOp_subsetExchangeOp_of_disjoint a hDS
  have hFS := commute_subsetForwardOp_subsetExchangeOp a S
  have hGS := commute_subsetBackwardOp_subsetExchangeOp a S
  have hmulD : ∀ q, subsetExchangeOp a S (subsetCoordPoly D * q) =
      subsetCoordPoly D * subsetExchangeOp a S q := fun q ↦
    subsetExchangeOp_mul_left_of_invariant a S (fun j hj k hk ↦
      coordShiftExch_subsetCoordPoly_of_notMem (Finset.disjoint_right.mp hDS hj)
        (Finset.disjoint_right.mp hDS (Finset.mem_of_mem_erase hk))) q
  have hmulS : ∀ q, subsetExchangeOp a S (subsetCoordPoly S * q) =
      subsetCoordPoly S * subsetExchangeOp a S q := fun q ↦
    subsetExchangeOp_mul_left_of_invariant a S (fun j hj k hk ↦
      coordShiftExch_subsetCoordPoly_of_mem hj (Finset.mem_of_mem_erase hk)) q
  have hmulC : ∀ (c : ℝ) q, subsetExchangeOp a S (C c * q) =
      C c * subsetExchangeOp a S q := fun c q ↦ by
    simpa [smul_eq_C_mul] using (subsetExchangeOp a S).map_smul c q
  refine LinearMap.ext fun p ↦ ?_
  change subsetExchangeOp a T (subsetExchangeOp a S p) =
    subsetExchangeOp a S (subsetExchangeOp a T p)
  rw [← hT, subsetExchangeOp_union_of_disjoint a hDS p,
    subsetExchangeOp_union_of_disjoint a hDS (subsetExchangeOp a S p)]
  simp only [map_sub, map_add]
  have hc2 : subsetExchangeOp a S (subsetCoordPoly D * (subsetCoordPoly S + C (∑ k ∈ S, a k)) * p) =
      subsetCoordPoly D * (subsetCoordPoly S + C (∑ k ∈ S, a k)) * subsetExchangeOp a S p := by
    rw [mul_assoc, hmulD, add_mul, map_add, hmulS, hmulC, ← add_mul, ← mul_assoc]
  have hc3 : subsetExchangeOp a S ((subsetCoordPoly D + C (∑ k ∈ D, a k)) * subsetCoordPoly S * p) =
      (subsetCoordPoly D + C (∑ k ∈ D, a k)) * subsetCoordPoly S * subsetExchangeOp a S p := by
    rw [mul_assoc, add_mul, map_add, hmulD, hmulC, hmulS, ← add_mul, ← mul_assoc]
  rw [commute_apply hHD p, hc2, hc3, commute_apply hGD (subsetForwardOp a S p),
    commute_apply hFS p, commute_apply hFD (subsetBackwardOp S p), commute_apply hGS p]

private lemma hahnBirthDeathDiffOp_eq_split {n : ℕ} (a : Fin n → ℝ) (b N : ℝ)
    (S : Finset (Fin n)) (p : MvPolynomial (Fin n) ℝ) :
    hahnBirthDeathDiffOp a b N p =
      ((C N - totalCoordPoly n) * (totalCoordPoly n + C (∑ j : Fin n, a j)) +
          totalCoordPoly n * (C N - totalCoordPoly n + C b)) * p -
        (C N - totalCoordPoly n) * (subsetForwardOp a Sᶜ p + subsetForwardOp a S p) -
        (C N - totalCoordPoly n + C b) * (subsetBackwardOp Sᶜ p + subsetBackwardOp S p) := by
  have hF : subsetForwardOp a Sᶜ p + subsetForwardOp a S p =
      ∑ j : Fin n, (X j + C (a j)) * coordShiftPos j p := by
    rw [subsetForwardOp_apply, subsetForwardOp_apply, add_comm, S.sum_add_sum_compl]
  have hG : subsetBackwardOp Sᶜ p + subsetBackwardOp S p =
      ∑ j : Fin n, X j * coordShiftNeg j p := by
    rw [subsetBackwardOp_apply, subsetBackwardOp_apply, add_comm, S.sum_add_sum_compl]
  rw [hF, hG, hahnBirthDeathDiffOp_apply, Finset.sum_add_distrib]
  have hB : ∑ j : Fin n, hahnBirthPoly a N j * (p - coordShiftPos j p) =
      (C N - totalCoordPoly n) * (totalCoordPoly n + C (∑ j : Fin n, a j)) * p -
        (C N - totalCoordPoly n) * ∑ j : Fin n, (X j + C (a j)) * coordShiftPos j p := by
    simp only [hahnBirthPoly_def, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum,
      totalCoordPoly_def, map_sum, ← Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
  have hD : ∑ j : Fin n, hahnDeathPoly b N j * (p - coordShiftNeg j p) =
      totalCoordPoly n * (C N - totalCoordPoly n + C b) * p -
        (C N - totalCoordPoly n + C b) * ∑ j : Fin n, X j * coordShiftNeg j p := by
    simp only [hahnDeathPoly_def, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum,
      totalCoordPoly_def, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hB, hD]; ring

/-- The birth-death operator `H̃_0` commutes with every subset exchange operator `H_S`. -/
theorem commute_hahnBirthDeathDiffOp_subsetExchangeOp {n : ℕ} (a : Fin n → ℝ) (b N : ℝ)
    (S : Finset (Fin n)) :
    Commute (hahnBirthDeathDiffOp a b N) (subsetExchangeOp a S) := by
  have hcompl : Disjoint Sᶜ S := disjoint_compl_left
  have hFc := commute_subsetForwardOp_subsetExchangeOp_of_disjoint a hcompl
  have hGc := commute_subsetBackwardOp_subsetExchangeOp_of_disjoint a hcompl
  have hFS := commute_subsetForwardOp_subsetExchangeOp a S
  have hGS := commute_subsetBackwardOp_subsetExchangeOp a S
  have hmul_inv : ∀ q r, (∀ j ∈ S, ∀ k ∈ S.erase j, coordShiftExch j k q = q) →
      subsetExchangeOp a S (q * r) = q * subsetExchangeOp a S r := fun q r hq ↦
    subsetExchangeOp_mul_left_of_invariant a S hq r
  have hinv_coeff : ∀ j ∈ S, ∀ k ∈ S.erase j,
      coordShiftExch j k
          ((C N - totalCoordPoly n) * (totalCoordPoly n + C (∑ r : Fin n, a r)) +
            totalCoordPoly n * (C N - totalCoordPoly n + C b)) =
        (C N - totalCoordPoly n) * (totalCoordPoly n + C (∑ r : Fin n, a r)) +
          totalCoordPoly n * (C N - totalCoordPoly n + C b) := fun j _ k _ ↦ by simp
  have hinv_B : ∀ j ∈ S, ∀ k ∈ S.erase j,
      coordShiftExch j k (C N - totalCoordPoly n) = C N - totalCoordPoly n := fun j _ k _ ↦ by simp
  have hinv_D : ∀ j ∈ S, ∀ k ∈ S.erase j,
      coordShiftExch j k (C N - totalCoordPoly n + C b) =
        C N - totalCoordPoly n + C b := fun j _ k _ ↦ by simp
  refine LinearMap.ext fun p ↦ ?_
  change hahnBirthDeathDiffOp a b N (subsetExchangeOp a S p) =
    subsetExchangeOp a S (hahnBirthDeathDiffOp a b N p)
  rw [hahnBirthDeathDiffOp_eq_split a b N S p,
    hahnBirthDeathDiffOp_eq_split a b N S (subsetExchangeOp a S p)]
  simp only [map_sub, hmul_inv _ _ hinv_coeff, hmul_inv _ _ hinv_B, hmul_inv _ _ hinv_D, map_add]
  rw [commute_apply hFc p, commute_apply hFS p, commute_apply hGc p, commute_apply hGS p]

/-- Any two nested exchange operators `hahnMinorDiffOp a r` and `hahnMinorDiffOp a s` commute. -/
theorem commute_hahnMinorDiffOp {n : ℕ} (a : Fin n → ℝ) (r s : ℕ) :
    Commute (hahnMinorDiffOp a r) (hahnMinorDiffOp a s) := by
  rw [hahnMinorDiffOp_def, hahnMinorDiffOp_def]
  rcases le_total r s with hrs | hsr
  · refine commute_subsetExchangeOp_of_subset a fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hrs.trans hj
  · refine (commute_subsetExchangeOp_of_subset a fun j hj ↦ ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hsr.trans hj

/-- The birth-death operator `H̃_0` commutes with every nested exchange operator
`hahnMinorDiffOp a r`. -/
theorem commute_hahnBirthDeathDiffOp_hahnMinorDiffOp {n : ℕ} (a : Fin n → ℝ) (b N : ℝ) (r : ℕ) :
    Commute (hahnBirthDeathDiffOp a b N) (hahnMinorDiffOp a r) := by
  rw [hahnMinorDiffOp_def]
  exact commute_hahnBirthDeathDiffOp_subsetExchangeOp a b N _

/-- All operators in the Hahn difference operator family pairwise commute. -/
theorem commute_hahnDiffOpFamily {n : ℕ} (a : Fin n → ℝ) (b N : ℝ) (i j : Fin n) :
    Commute (hahnDiffOpFamily a b N i) (hahnDiffOpFamily a b N j) := by
  rw [hahnDiffOpFamily_def, hahnDiffOpFamily_def]
  split_ifs
  · exact Commute.refl _
  · exact commute_hahnBirthDeathDiffOp_hahnMinorDiffOp a b N _
  · exact (commute_hahnBirthDeathDiffOp_hahnMinorDiffOp a b N _).symm
  · exact commute_hahnMinorDiffOp a _ _

/-- The total Hahn difference operator `H̃_T` commutes with every operator in `hahnDiffOpFamily`. -/
theorem commute_hahnTotalDiffOp_hahnDiffOpFamily {n : ℕ} (a : Fin n → ℝ) (b N : ℝ) (i : Fin n) :
    Commute (hahnTotalDiffOp a b N) (hahnDiffOpFamily a b N i) := by
  rw [hahnTotalDiffOp_def]
  refine Commute.add_left ?_ ?_
  · rw [hahnDiffOpFamily_def]
    split_ifs
    · exact Commute.refl _
    · exact commute_hahnBirthDeathDiffOp_hahnMinorDiffOp a b N _
  · rw [hahnDiffOpFamily_def]
    split_ifs
    · exact (commute_hahnBirthDeathDiffOp_hahnMinorDiffOp a b N 0).symm
    · exact commute_hahnMinorDiffOp a 0 _

end Commutativity

/-! ### Section 5: Zero-Modes of the Hahn Difference Operators -/

section ZeroModes

/-- Every constant polynomial is a zero-mode of `subsetExchangeOp`. -/
@[grind =] theorem subsetExchangeOp_C {n : ℕ} (a : Fin n → ℝ) (S : Finset (Fin n)) (c : ℝ) :
    subsetExchangeOp a S (C c) = 0 := by simp

/-- The unit polynomial `1` is a zero-mode of `subsetExchangeOp`. -/
@[grind =] theorem subsetExchangeOp_one {n : ℕ} (a : Fin n → ℝ) (S : Finset (Fin n)) :
    subsetExchangeOp a S 1 = 0 := by simp

/-- Every constant polynomial is a zero-mode of `hahnBirthDeathDiffOp`. -/
@[grind =] theorem hahnBirthDeathDiffOp_C {n : ℕ} (a : Fin n → ℝ) (b N c : ℝ) :
    hahnBirthDeathDiffOp a b N (C c) = 0 := by simp

/-- The unit polynomial `1` is a zero-mode of `hahnBirthDeathDiffOp`. -/
@[grind =] theorem hahnBirthDeathDiffOp_one {n : ℕ} (a : Fin n → ℝ) (b N : ℝ) :
    hahnBirthDeathDiffOp a b N 1 = 0 := by simp

/-- Every constant polynomial is a zero-mode of `hahnMinorDiffOp`. -/
@[simp] theorem hahnMinorDiffOp_C {n : ℕ} (a : Fin n → ℝ) (r : ℕ) (c : ℝ) :
    hahnMinorDiffOp a r (C c) = 0 := by simp [hahnMinorDiffOp_def]

@[simp] theorem hahnMinorDiffOp_one {n : ℕ} (a : Fin n → ℝ) (r : ℕ) :
    hahnMinorDiffOp a r 1 = 0 := by simp [hahnMinorDiffOp_def]

/-- Every constant polynomial is a zero-mode of `hahnTotalDiffOp`. -/
@[grind =] theorem hahnTotalDiffOp_C {n : ℕ} (a : Fin n → ℝ) (b N c : ℝ) :
    hahnTotalDiffOp a b N (C c) = 0 := by simp [hahnTotalDiffOp_def]

/-- The unit polynomial `1` is a zero-mode of `hahnTotalDiffOp`. -/
@[grind =] theorem hahnTotalDiffOp_one {n : ℕ} (a : Fin n → ℝ) (b N : ℝ) :
    hahnTotalDiffOp a b N 1 = 0 := by simp

/-- Every constant polynomial is a zero-mode of every operator in `hahnDiffOpFamily`. -/
@[simp] theorem hahnDiffOpFamily_C {n : ℕ} (a : Fin n → ℝ) (b N : ℝ) (i : Fin n) (c : ℝ) :
    hahnDiffOpFamily a b N i (C c) = 0 := by rw [hahnDiffOpFamily_def]; split_ifs <;> simp

@[simp] theorem hahnDiffOpFamily_one {n : ℕ} (a : Fin n → ℝ) (b N : ℝ) (i : Fin n) :
    hahnDiffOpFamily a b N i 1 = 0 := by rw [hahnDiffOpFamily_def]; split_ifs <;> simp

/-- Any polynomial whose variables are disjoint from `S` is annihilated by
`subsetExchangeOp a S`. -/
theorem subsetExchangeOp_eq_zero_of_disjoint_vars {n : ℕ} (a : Fin n → ℝ)
    {S : Finset (Fin n)} {p : MvPolynomial (Fin n) ℝ} (hS : Disjoint p.vars S) :
    subsetExchangeOp a S p = 0 := by
  rw [subsetExchangeOp_apply]
  refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun k hk ↦ ?_
  rw [coordShiftExch_of_notMem_vars (Finset.disjoint_right.mp hS hj)
    (Finset.disjoint_right.mp hS (Finset.mem_of_mem_erase hk)), sub_self, mul_zero]

/-- Any polynomial depending only on variables with index `< r` is a zero-mode of
`hahnMinorDiffOp a r`. -/
theorem hahnMinorDiffOp_eq_zero_of_vars_lt {n : ℕ} (a : Fin n → ℝ) {r : ℕ}
    {p : MvPolynomial (Fin n) ℝ} (hp : ∀ v ∈ p.vars, (v : ℕ) < r) :
    hahnMinorDiffOp a r p = 0 := by
  rw [hahnMinorDiffOp_def]
  refine subsetExchangeOp_eq_zero_of_disjoint_vars a (Finset.disjoint_left.mpr fun v hv hmem ↦ ?_)
  have hlt := hp v hv
  have hge : r ≤ (v : ℕ) := (Finset.mem_filter.mp hmem).2
  omega

/-- For any positive index `i` (`1 ≤ i`), every polynomial depending only on variables with index
`< i - 1` is a zero-mode of `hahnDiffOpFamily a b N i`. -/
theorem hahnDiffOpFamily_eq_zero_of_vars_lt {n : ℕ} (a : Fin n → ℝ) (b N : ℝ)
    {i : Fin n} (hi : 1 ≤ (i : ℕ)) {p : MvPolynomial (Fin n) ℝ}
    (hp : ∀ v ∈ p.vars, (v : ℕ) < (i : ℕ) - 1) :
    hahnDiffOpFamily a b N i p = 0 := by
  rw [hahnDiffOpFamily_of_ne_zero a b N (by omega)]
  exact hahnMinorDiffOp_eq_zero_of_vars_lt a hp

end ZeroModes

end Papers.arxiv_2305_09170
