module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umpon Jairuk, Sikarin Yoo-Kong,
   "One-parameter discrete-time Calogero-Moser system", arXiv:2305.18168 (v2),
   https://arxiv.org/abs/2305.18168v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Complex.Basic
public import PaperLib.LinearAlgebra.Determinant.Cauchy
public import Papers.arxiv_2305_18168.LaxSystem

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ruijsenaars–Schneider Temporal Matrix Determinant and Appendix A Identities

This module formalizes Section 3 and Appendix A of
Umpon Jairuk and Sikarin Yoo-Kong, *One-parameter discrete-time Calogero-Moser system*
(`arXiv:2305.18168v2`).

## Main declarations

- `rsTemporalMatrix`, `rsAuxSq`, `rsAuxNextSq`: the Ruijsenaars–Schneider temporal matrix
  `M_RS` and the auxiliary square variables `h_i^2` and `h̃_i^2`.
- `det_rsTemporalMatrix_fin_two_unfactored`, `det_rsTemporalMatrix_fin_two`,
  `det_rsTemporalMatrix`, `det_rsTemporalMatrix_sq_eq`: closed-form Cauchy determinant
  evaluations for `M_RS` and its square `(det M_RS)^2`.
- `log_norm_det_rsTemporalMatrix_eq`, `log_abs_cauchySubMatrix_plus_half_log_rsAuxSq_eq`,
  `log_norm_det_rsTemporalMatrix_eq_sub_add_boundary`: repaired Appendix A logarithmic
  determinant identities exposing the exact discrete-time boundary difference term.
- `rsAuxSq_rsAuxNextSq_not_all_pos_fin_two`, `appendixA_literal_det_eq_false`,
  `appendixA_log_missing_boundary_false`, `appendixA_literal_line_typos_false`: structural
  real-positivity obstruction for `N = 2` and explicit counterexamples refuting the literal
  Appendix A typos and omitted boundary terms.

## Source correspondence

- `main.tex`, Section 3 and
  Appendix A (Eqs. `\label{AOCM}`).

## Formalization Notes

- Appendix A omits `ln |·|` on `\det M_{RS}` in `main.tex:994, 997, 1001` and omits the exact
  discrete-time boundary term `(1 / 2) * ∑ i j, ln |x̃_i - x̃_j + λ| - (1 / 2) * ∑ i j,
  ln |x_i - x_j + λ|` from the resulting Lagrangian expression.
- `main.tex:977, 979` drop the minus sign in `h̃_i^2` (and print `x̂` in one factor);
  `main.tex:986` prints `- ln |x̃_1 - x̃_2 - λ|` instead of `+`; `main.tex:996` drops the
  off-diagonal `x` and `x̃` terms and fails to cancel `ln |x̃_i - x_j + λ|`.
- For `N = 2`, no non-degenerate real `(x, x̃, λ)` makes all four `h_i^2, h̃_i^2` positive, so
  literal real `h_i, h̃_i` cannot exist at `N = 2` (`rsAuxSq_rsAuxNextSq_not_all_pos_fin_two`).
-/

public section

namespace Papers.arxiv_2305_18168

section Definitions

variable {K : Type*} [Field K]

/-- Temporal Lax matrix `M_RS` (or `N_RS`) of the discrete-time Ruijsenaars–Schneider model
with auxiliary weights `h, ht` and `(i, j)` entry `(ht i * h j) * (xt i - x j + lam)⁻¹`
(Eqs. `\label{OCM6}`). -/
def rsTemporalMatrix (N : ℕ) (lam : K) (x xt h ht : Fin N → K) :
    Matrix (Fin N) (Fin N) K :=
  Matrix.of fun i j ↦ (ht i * h j) * (xt i - x j + lam)⁻¹

/-- Definitional unfolding of `rsTemporalMatrix`. -/
theorem rsTemporalMatrix_def (N : ℕ) (lam : K) (x xt h ht : Fin N → K) :
    rsTemporalMatrix N lam x xt h ht =
      Matrix.of fun i j ↦ (ht i * h j) * (xt i - x j + lam)⁻¹ := by
  rfl

/-- Entrywise evaluation of `rsTemporalMatrix`. -/
@[simp]
theorem rsTemporalMatrix_apply (N : ℕ) (lam : K) (x xt h ht : Fin N → K) (i j : Fin N) :
    rsTemporalMatrix N lam x xt h ht i j = (ht i * h j) * (xt i - x j + lam)⁻¹ := by
  rfl

/-- Factorization of `rsTemporalMatrix` as `diag(ht) * C * diag(h)` where `C` is the
difference-denominator Cauchy matrix `Matrix.cauchySubMatrix (fun i ↦ xt i + lam) x`. -/
theorem rsTemporalMatrix_eq_diagonal_mul_cauchySubMatrix (N : ℕ) (lam : K)
    (x xt h ht : Fin N → K) :
    rsTemporalMatrix N lam x xt h ht =
      Matrix.diagonal ht * Matrix.cauchySubMatrix (fun i ↦ xt i + lam) x * Matrix.diagonal h := by
  ext i j
  simp only [rsTemporalMatrix_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.cauchySubMatrix_apply]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      have hsub : xt i + lam - x j = xt i - x j + lam := by ring
      rw [hsub]
      ring
    · intro k _ hki
      simp [Ne.symm hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · intro k _ hkj
    simp [hkj]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Specializing `lam = 0` and unit weights `h = ht = 1` recovers `temporalLaxMatrix`. -/
theorem rsTemporalMatrix_zero_ones (N : ℕ) (x xt : Fin N → K) :
    rsTemporalMatrix N 0 x xt (fun _ ↦ 1) (fun _ ↦ 1) = temporalLaxMatrix N x xt := by
  ext i j
  simp

/-- Auxiliary square `h_i^2` of the Ruijsenaars–Schneider temporal matrix (Appendix A). -/
def rsAuxSq (N : ℕ) (lam : K) (x xt : Fin N → K) (i : Fin N) : K :=
  -(∏ j : Fin N, (x i - x j + lam) * (x i - xt j - lam)) /
    ((∏ j ∈ Finset.univ.erase i, (x i - x j)) * ∏ j : Fin N, (x i - xt j))

/-- Definitional unfolding of `rsAuxSq`. -/
theorem rsAuxSq_def (N : ℕ) (lam : K) (x xt : Fin N → K) (i : Fin N) :
    rsAuxSq N lam x xt i =
      -(∏ j : Fin N, (x i - x j + lam) * (x i - xt j - lam)) /
        ((∏ j ∈ Finset.univ.erase i, (x i - x j)) * ∏ j : Fin N, (x i - xt j)) := by
  rfl

/-- Shifted auxiliary square `h̃_i^2` of the Ruijsenaars–Schneider temporal matrix
(Appendix A). -/
def rsAuxNextSq (N : ℕ) (lam : K) (x xt : Fin N → K) (i : Fin N) : K :=
  -(∏ j : Fin N, (xt i - x j + lam) * (xt i - xt j - lam)) /
    ((∏ j ∈ Finset.univ.erase i, (xt i - xt j)) * ∏ j : Fin N, (xt i - x j))

/-- Definitional unfolding of `rsAuxNextSq`. -/
theorem rsAuxNextSq_def (N : ℕ) (lam : K) (x xt : Fin N → K) (i : Fin N) :
    rsAuxNextSq N lam x xt i =
      -(∏ j : Fin N, (xt i - x j + lam) * (xt i - xt j - lam)) /
        ((∏ j ∈ Finset.univ.erase i, (xt i - xt j)) * ∏ j : Fin N, (xt i - x j)) := by
  rfl

end Definitions

section Determinants

variable {K : Type*} [Field K]

/-- Unfactored `2 × 2` determinant formula for `rsTemporalMatrix` (Eq. `\label{AOCM}`). -/
theorem det_rsTemporalMatrix_fin_two_unfactored {lam : K} {x xt h ht : Fin 2 → K}
    (hden : ∀ i j : Fin 2, xt i - x j + lam ≠ 0) :
    (rsTemporalMatrix 2 lam x xt h ht).det =
      (h 0 * ht 0 * h 1 * ht 1) *
        (((xt 1 - x 0 + lam) * (xt 0 - x 1 + lam) -
          (xt 0 - x 0 + lam) * (xt 1 - x 1 + lam)) /
          ((xt 0 - x 0 + lam) * (xt 0 - x 1 + lam) *
            (xt 1 - x 0 + lam) * (xt 1 - x 1 + lam))) := by
  rw [Matrix.det_fin_two]
  simp only [rsTemporalMatrix_apply]
  have h00 := hden 0 0
  have h01 := hden 0 1
  have h10 := hden 1 0
  have h11 := hden 1 1
  field_simp [h00, h01, h10, h11]

/-- Factored `2 × 2` determinant formula for `rsTemporalMatrix` (Eq. `\label{AOCM1}`). -/
theorem det_rsTemporalMatrix_fin_two {lam : K} {x xt h ht : Fin 2 → K}
    (hden : ∀ i j : Fin 2, xt i - x j + lam ≠ 0) :
    (rsTemporalMatrix 2 lam x xt h ht).det =
      (h 0 * ht 0 * h 1 * ht 1) *
        (((xt 1 - xt 0) * (x 0 - x 1)) /
          ((xt 0 - x 0 + lam) * (xt 0 - x 1 + lam) *
            (xt 1 - x 0 + lam) * (xt 1 - x 1 + lam))) := by
  rw [det_rsTemporalMatrix_fin_two_unfactored hden]
  congr 1
  congr 1
  ring

/-- General `N × N` closed-form Cauchy determinant for `rsTemporalMatrix`. -/
theorem det_rsTemporalMatrix {N : ℕ} {lam : K} {x xt h ht : Fin N → K}
    (hden : ∀ i j : Fin N, xt i - x j + lam ≠ 0) :
    (rsTemporalMatrix N lam x xt h ht).det =
      (∏ i : Fin N, ht i * h i) *
        ((∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (xt j - xt i) * (x i - x j)) /
          ∏ i : Fin N, ∏ j : Fin N, (xt i - x j + lam)) := by
  rw [rsTemporalMatrix_eq_diagonal_mul_cauchySubMatrix, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal, Matrix.det_diagonal]
  have hden' : ∀ i j : Fin N, (xt i + lam) - x j ≠ 0 := by
    intro i j
    have hsub : xt i + lam - x j = xt i - x j + lam := by ring
    exact hsub ▸ hden i j
  rw [Matrix.det_cauchySubMatrix hden']
  have hdiag : (∏ i : Fin N, ht i) *
      ((∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((xt j + lam) - (xt i + lam)) * (x i - x j)) /
        ∏ i : Fin N, ∏ j : Fin N, ((xt i + lam) - x j)) *
      (∏ i : Fin N, h i) =
      (∏ i : Fin N, ht i * h i) *
        ((∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((xt j + lam) - (xt i + lam)) * (x i - x j)) /
          ∏ i : Fin N, ∏ j : Fin N, ((xt i + lam) - x j)) := by
    rw [Finset.prod_mul_distrib]
    ring
  rw [hdiag]
  congr 2
  · refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    ring
  · refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    ring

/-- Invertibility criterion for `rsTemporalMatrix`: when all denominators are nonzero,
`det M_RS ≠ 0` iff all weights `ht i`, `h i` are nonzero and both `xt` and `x` are injective. -/
theorem det_rsTemporalMatrix_ne_zero_iff {N : ℕ} {lam : K} {x xt h ht : Fin N → K}
    (hden : ∀ i j : Fin N, xt i - x j + lam ≠ 0) :
    (rsTemporalMatrix N lam x xt h ht).det ≠ 0 ↔
      (∀ i, ht i ≠ 0) ∧ (∀ i, h i ≠ 0) ∧ Function.Injective xt ∧ Function.Injective x := by
  rw [rsTemporalMatrix_eq_diagonal_mul_cauchySubMatrix, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal, Matrix.det_diagonal]
  have hden' : ∀ i j : Fin N, (xt i + lam) - x j ≠ 0 := by
    intro i j
    have hsub : xt i + lam - x j = xt i - x j + lam := by ring
    exact hsub ▸ hden i j
  simp only [mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left,
    Matrix.det_cauchySubMatrix_ne_zero_iff hden']
  have hinj : Function.Injective (fun i ↦ xt i + lam) ↔ Function.Injective xt := by
    constructor <;> intro h a b hab
    · exact h (by dsimp; rw [hab])
    · exact h (add_right_cancel hab)
  rw [hinj]
  tauto

/-- Unit criterion for `rsTemporalMatrix`. -/
theorem isUnit_rsTemporalMatrix_iff {N : ℕ} {lam : K} {x xt h ht : Fin N → K}
    (hden : ∀ i j : Fin N, xt i - x j + lam ≠ 0) :
    IsUnit (rsTemporalMatrix N lam x xt h ht) ↔
      (∀ i, ht i ≠ 0) ∧ (∀ i, h i ≠ 0) ∧ Function.Injective xt ∧ Function.Injective x := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact det_rsTemporalMatrix_ne_zero_iff hden

private lemma prod_erase_eq_prod_Ioi {M : Type*} [CommMonoid M] {N : ℕ} (f : Fin N → Fin N → M) :
    (∏ i : Fin N, ∏ j ∈ Finset.univ.erase i, f i j) =
      ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, f i j * f j i := by
  have hsplit : ∀ i : Fin N,
      (∏ j ∈ Finset.univ.erase i, f i j) =
        (∏ j ∈ Finset.Iio i, f i j) * (∏ j ∈ Finset.Ioi i, f i j) := by
    intro i
    have hunion : Finset.Iio i ∪ Finset.Ioi i = Finset.univ.erase i := by
      ext j
      simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ioi, Finset.mem_erase,
        Finset.mem_univ, and_true]
      exact ⟨fun h ↦ h.elim ne_of_lt (fun hlt ↦ ne_of_gt hlt), fun h ↦ lt_or_gt_of_ne h⟩
    have hdisj : Disjoint (Finset.Iio i) (Finset.Ioi i) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_Iio] at hj1
      simp only [Finset.mem_Ioi] at hj2
      exact lt_asymm hj1 hj2
    rw [← hunion, Finset.prod_union hdisj]
  simp_rw [hsplit, Finset.prod_mul_distrib]
  have hswap : (∏ i : Fin N, ∏ j ∈ Finset.Iio i, f i j) =
      ∏ j : Fin N, ∏ i ∈ Finset.Ioi j, f i j := by
    let S₁ : Finset (Fin N × Fin N) :=
      (Finset.univ.sigma fun i ↦ Finset.Iio i).map
        ⟨fun p ↦ (p.1, p.2), fun p q h ↦ by cases p; cases q; simp_all⟩
    let S₂ : Finset (Fin N × Fin N) :=
      (Finset.univ.sigma fun j ↦ Finset.Ioi j).map
        ⟨fun p ↦ (p.2, p.1), fun p q h ↦ by cases p; cases q; simp_all⟩
    have hS : S₁ = S₂ := by
      ext ⟨a, b⟩
      simp only [S₁, S₂, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio,
        Finset.mem_Ioi, true_and, Sigma.exists]
      constructor
      · rintro ⟨a', b', hlt, hab⟩
        cases hab
        exact ⟨b', a', hlt, rfl⟩
      · rintro ⟨b', a', hlt, hab⟩
        cases hab
        exact ⟨a', b', hlt, rfl⟩
    have h1 : (∏ i : Fin N, ∏ j ∈ Finset.Iio i, f i j) = ∏ p ∈ S₁, f p.1 p.2 := by
      rw [Finset.prod_map, Finset.prod_sigma']
      rfl
    have h2 : (∏ j : Fin N, ∏ i ∈ Finset.Ioi j, f i j) = ∏ p ∈ S₂, f p.1 p.2 := by
      rw [Finset.prod_map, Finset.prod_sigma']
      rfl
    rw [h1, hS, h2]
  rw [hswap]
  simp_rw [← Finset.prod_mul_distrib, mul_comm]

private lemma neg_one_pow_mul_self {R : Type*} [Ring R] (N : ℕ) :
    (-1 : R) ^ (N * N) = (-1 : R) ^ N := by
  rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2 : k + k = 2 * k := by ring
    simp only [h2, pow_mul, neg_one_sq, one_pow]
  · have h1 : (2 * k + 1) * (2 * k + 1) = 2 * (2 * k * k + 2 * k) + 1 := by ring
    simp only [h1, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Exact algebraic square `(det M_RS)^2` for arbitrary particle number `N` over any field
`K`, derived from `rsAuxSq`, `rsAuxNextSq`, and Cauchy's determinant formula. -/
theorem det_rsTemporalMatrix_sq_eq {N : ℕ} {lam : K} {x xt h ht : Fin N → K}
    (hh : ∀ i : Fin N, h i ^ 2 = rsAuxSq N lam x xt i)
    (hht : ∀ i : Fin N, ht i ^ 2 = rsAuxNextSq N lam x xt i)
    (h_den1 : ∀ i j : Fin N, xt i - x j + lam ≠ 0)
    (h_den2 : ∀ i j : Fin N, x i - xt j ≠ 0)
    (h_x : ∀ i j : Fin N, i ≠ j → x i - x j ≠ 0)
    (h_xt : ∀ i j : Fin N, i ≠ j → xt i - xt j ≠ 0) :
    ((rsTemporalMatrix N lam x xt h ht).det) ^ 2 =
      (-1 : K) ^ N *
        (∏ i : Fin N, ∏ j : Fin N, (x i - x j + lam) * (xt i - xt j + lam)) /
        ∏ i : Fin N, ∏ j : Fin N, (x i - xt j) ^ 2 := by
  rw [det_rsTemporalMatrix h_den1, mul_pow, div_pow, ← Finset.prod_pow, ← Finset.prod_pow]
  have hht_h : (∏ i : Fin N, (ht i * h i) ^ 2) =
      (∏ i : Fin N, rsAuxSq N lam x xt i) * (∏ i : Fin N, rsAuxNextSq N lam x xt i) := by
    have hp : ∀ i : Fin N, (ht i * h i) ^ 2 = rsAuxSq N lam x xt i * rsAuxNextSq N lam x xt i := by
      intro i; rw [mul_pow, hh i, hht i, mul_comm]
    simp_rw [hp, Finset.prod_mul_distrib]
  rw [hht_h]
  have hprod_h : (∏ i : Fin N, rsAuxSq N lam x xt i) =
      (-1 : K) ^ N *
        ((∏ i : Fin N, ∏ j : Fin N, (x i - x j + lam)) *
          ((-1 : K) ^ (N * N) * ∏ i : Fin N, ∏ j : Fin N, (xt i - x j + lam))) /
        ((∏ i : Fin N, ∏ j ∈ Finset.univ.erase i, (x i - x j)) *
          ∏ i : Fin N, ∏ j : Fin N, (x i - xt j)) := by
    simp_rw [rsAuxSq_def]
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_neg, Finset.card_univ,
      Fintype.card_fin]
    have hnum1 : (∏ i : Fin N, ∏ j : Fin N, (x i - x j + lam) * (x i - xt j - lam)) =
        (∏ i : Fin N, ∏ j : Fin N, (x i - x j + lam)) *
          ((-1 : K) ^ (N * N) * ∏ i : Fin N, ∏ j : Fin N, (xt i - x j + lam)) := by
      simp_rw [Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_comm]
      have hneg : (∏ j : Fin N, ∏ i : Fin N, (x i - xt j - lam)) =
          ∏ j : Fin N, ∏ i : Fin N, (-(xt j - x i + lam)) :=
        Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun i _ ↦ by ring
      rw [hneg]
      simp_rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    rw [hnum1]
  have hprod_ht : (∏ i : Fin N, rsAuxNextSq N lam x xt i) =
      (-1 : K) ^ N *
        ((∏ i : Fin N, ∏ j : Fin N, (xt i - x j + lam)) *
          ((-1 : K) ^ (N * N) * ∏ i : Fin N, ∏ j : Fin N, (xt i - xt j + lam))) /
        ((∏ i : Fin N, ∏ j ∈ Finset.univ.erase i, (xt i - xt j)) *
          ((-1 : K) ^ (N * N) * ∏ i : Fin N, ∏ j : Fin N, (x i - xt j))) := by
    simp_rw [rsAuxNextSq_def]
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_neg, Finset.card_univ,
      Fintype.card_fin]
    have hnum2 : (∏ i : Fin N, ∏ j : Fin N, (xt i - x j + lam) * (xt i - xt j - lam)) =
        (∏ i : Fin N, ∏ j : Fin N, (xt i - x j + lam)) *
          ((-1 : K) ^ (N * N) * ∏ i : Fin N, ∏ j : Fin N, (xt i - xt j + lam)) := by
      simp_rw [Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_comm]
      have hneg : (∏ j : Fin N, ∏ i : Fin N, (xt i - xt j - lam)) =
          ∏ j : Fin N, ∏ i : Fin N, (-(xt j - xt i + lam)) :=
        Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun i _ ↦ by ring
      rw [hneg]
      simp_rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    have hden2' : (∏ i : Fin N, ∏ j : Fin N, (xt i - x j)) =
        (-1 : K) ^ (N * N) * ∏ i : Fin N, ∏ j : Fin N, (x i - xt j) := by
      rw [Finset.prod_comm]
      have hneg : (∏ j : Fin N, ∏ i : Fin N, (xt i - x j)) =
          ∏ j : Fin N, ∏ i : Fin N, (-(x j - xt i)) :=
        Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun i _ ↦ by ring
      rw [hneg]
      simp_rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    rw [hnum2, hden2']
  have hvand :
      (∏ i : Fin N, ∏ j ∈ Finset.univ.erase i, (x i - x j)) *
        (∏ i : Fin N, ∏ j ∈ Finset.univ.erase i, (xt i - xt j)) =
      (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (xt j - xt i) * (x i - x j)) ^ 2 := by
    rw [prod_erase_eq_prod_Ioi, prod_erase_eq_prod_Ioi, ← Finset.prod_mul_distrib,
      ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun j _ ↦ by ring
  have hvan_ne : (∏ i : Fin N, ∏ j ∈ Finset.univ.erase i, (x i - x j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
      h_x i j (Finset.ne_of_mem_erase hj).symm
  have hvand_t_ne : (∏ i : Fin N, ∏ j ∈ Finset.univ.erase i, (xt i - xt j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
      h_xt i j (Finset.ne_of_mem_erase hj).symm
  have hxt_x_ne : (∏ i : Fin N, ∏ j : Fin N, (x i - xt j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ h_den2 i j
  have hlam_ne : (∏ i : Fin N, ∏ j : Fin N, (xt i - x j + lam)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ h_den1 i j
  have hprod_sq : (∏ i : Fin N, ∏ j : Fin N, (x i - xt j) ^ 2) =
      (∏ i : Fin N, ∏ j : Fin N, (x i - xt j)) ^ 2 := by
    simp_rw [← Finset.prod_pow]
  have hprod_rhs : (∏ i : Fin N, ∏ j : Fin N, (x i - x j + lam) * (xt i - xt j + lam)) =
      (∏ i : Fin N, ∏ j : Fin N, (x i - x j + lam)) *
        (∏ i : Fin N, ∏ j : Fin N, (xt i - xt j + lam)) := by
    simp_rw [Finset.prod_mul_distrib]
  rw [hprod_h, hprod_ht, hprod_rhs]
  set Px := ∏ i : Fin N, ∏ j : Fin N, (x i - x j + lam)
  set Pxt := ∏ i : Fin N, ∏ j : Fin N, (xt i - xt j + lam)
  set Plam := ∏ i : Fin N, ∏ j : Fin N, (xt i - x j + lam)
  set Pdiff := ∏ i : Fin N, ∏ j : Fin N, (x i - xt j)
  set Vx := ∏ i : Fin N, ∏ j ∈ Finset.univ.erase i, (x i - x j)
  set Vxt := ∏ i : Fin N, ∏ j ∈ Finset.univ.erase i, (xt i - xt j)
  have hsign1 : (-1 : K) ^ N * (-1 : K) ^ N = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hsign2 : ((-1 : K) ^ (N * N)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hsign3 : (-1 : K) ^ (N * N) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hplam2 : Plam ^ 2 ≠ 0 := pow_ne_zero 2 hlam_ne
  have hvand_sq : (∏ i : Fin N, (∏ j ∈ Finset.Ioi i, (xt j - xt i) * (x i - x j)) ^ 2) =
      Vx * Vxt := by
    rw [Finset.prod_pow, ← hvand]
  rw [hvand_sq, hprod_sq]
  have hV : Vx * Vxt ≠ 0 := mul_ne_zero hvan_ne hvand_t_ne
  have hs3 : (-1 : K) ^ (N * N) = (-1 : K) ^ N := neg_one_pow_mul_self N
  have hinv_sign : ((-1 : K) ^ (N * N))⁻¹ = (-1 : K) ^ N := by
    rw [hs3]
    exact inv_eq_of_mul_eq_one_right hsign1
  calc
    (-1 : K) ^ N * (Px * ((-1 : K) ^ (N * N) * Plam)) / (Vx * Pdiff) *
        ((-1 : K) ^ N * (Plam * ((-1 : K) ^ (N * N) * Pxt)) /
          (Vxt * ((-1 : K) ^ (N * N) * Pdiff))) *
        (Vx * Vxt / Plam ^ 2)
      = ((-1 : K) ^ N * (-1 : K) ^ N) * ((-1 : K) ^ (N * N)) ^ 2 *
          ((-1 : K) ^ (N * N))⁻¹ * (Px * Pxt / Pdiff ^ 2) *
          ((Vx * Vxt / (Vx * Vxt)) * (Plam ^ 2 / Plam ^ 2)) := by
          field_simp [hvan_ne, hvand_t_ne, hxt_x_ne, hlam_ne, hsign3]
    _ = 1 * 1 * (-1 : K) ^ N * (Px * Pxt / Pdiff ^ 2) * (1 * 1) := by
          rw [hsign1, hsign2, hinv_sign, div_self hV, div_self hplam2]
    _ = (-1 : K) ^ N * (Px * Pxt) / Pdiff ^ 2 := by ring

end Determinants

section RepairedLogarithmicIdentities

private lemma log_abs_pow_two_eq (a : ℝ) :
    Real.log |a| = (1 / 2 : ℝ) * Real.log |a ^ 2| := by
  rw [abs_pow, Real.log_pow]
  ring

private lemma log_norm_pow_two_eq (z : ℂ) :
    Real.log ‖z‖ = (1 / 2 : ℝ) * Real.log ‖z ^ 2‖ := by
  rw [norm_pow, Real.log_pow]
  ring

private lemma log_abs_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, f i ≠ 0) :
    Real.log |∏ i ∈ s, f i| = ∑ i ∈ s, Real.log |f i| := by
  rw [Finset.abs_prod]
  exact Real.log_prod fun i hi ↦ abs_ne_zero.mpr (hf i hi)

private lemma log_norm_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ) (hf : ∀ i ∈ s, f i ≠ 0) :
    Real.log ‖∏ i ∈ s, f i‖ = ∑ i ∈ s, Real.log ‖f i‖ := by
  rw [norm_prod]
  exact Real.log_prod fun i hi ↦ norm_ne_zero_iff.mpr (hf i hi)

/-- Complex Appendix A identity (`Real.log ‖det M_RS‖`): always realizable on `ℂ` for any
non-degenerate real or complex coordinates `(x, x̃, λ)`. -/
theorem log_norm_det_rsTemporalMatrix_eq {N : ℕ} {lam : ℂ} {x xt h ht : Fin N → ℂ}
    (hh : ∀ i : Fin N, h i ^ 2 = rsAuxSq N lam x xt i)
    (hht : ∀ i : Fin N, ht i ^ 2 = rsAuxNextSq N lam x xt i)
    (h_den1 : ∀ i j : Fin N, xt i - x j + lam ≠ 0)
    (h_den2 : ∀ i j : Fin N, x i - xt j ≠ 0)
    (h_x : ∀ i j : Fin N, i ≠ j → x i - x j ≠ 0)
    (h_xt : ∀ i j : Fin N, i ≠ j → xt i - xt j ≠ 0)
    (h_xlam : ∀ i j : Fin N, x i - x j + lam ≠ 0)
    (h_xtlam : ∀ i j : Fin N, xt i - xt j + lam ≠ 0) :
    Real.log ‖(rsTemporalMatrix N lam x xt h ht).det‖ =
      -∑ i : Fin N, ∑ j : Fin N, Real.log ‖x i - xt j‖ +
        (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, Real.log ‖x i - x j + lam‖ +
        (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, Real.log ‖xt i - xt j + lam‖ := by
  have hsq := det_rsTemporalMatrix_sq_eq hh hht h_den1 h_den2 h_x h_xt
  have hnum_ne : (∏ i : Fin N, ∏ j : Fin N, (x i - x j + lam) * (xt i - xt j + lam)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦
      mul_ne_zero (h_xlam i j) (h_xtlam i j)
  have hden_ne : (∏ i : Fin N, ∏ j : Fin N, (x i - xt j) ^ 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦
      pow_ne_zero 2 (h_den2 i j)
  rw [log_norm_pow_two_eq, hsq, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, Real.log_div (norm_ne_zero_iff.mpr hnum_ne) (norm_ne_zero_iff.mpr hden_ne)]
  have hlog_num :
      Real.log ‖∏ i : Fin N, ∏ j : Fin N, (x i - x j + lam) * (xt i - xt j + lam)‖ =
        ∑ i : Fin N, ∑ j : Fin N, Real.log ‖x i - x j + lam‖ +
          ∑ i : Fin N, ∑ j : Fin N, Real.log ‖xt i - xt j + lam‖ := by
    rw [log_norm_prod _ _ fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦
      mul_ne_zero (h_xlam i j) (h_xtlam i j)]
    have hinner : ∀ i : Fin N,
        Real.log ‖∏ j : Fin N, (x i - x j + lam) * (xt i - xt j + lam)‖ =
          ∑ j : Fin N, (Real.log ‖x i - x j + lam‖ + Real.log ‖xt i - xt j + lam‖) := by
      intro i
      rw [log_norm_prod _ _ fun j _ ↦ mul_ne_zero (h_xlam i j) (h_xtlam i j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (h_xlam i j))
        (norm_ne_zero_iff.mpr (h_xtlam i j))]
    simp_rw [hinner, Finset.sum_add_distrib]
  have hlog_den :
      Real.log ‖∏ i : Fin N, ∏ j : Fin N, (x i - xt j) ^ 2‖ =
        2 * ∑ i : Fin N, ∑ j : Fin N, Real.log ‖x i - xt j‖ := by
    rw [log_norm_prod _ _ fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦
      pow_ne_zero 2 (h_den2 i j)]
    have hinner : ∀ i : Fin N,
        Real.log ‖∏ j : Fin N, (x i - xt j) ^ 2‖ =
          2 * ∑ j : Fin N, Real.log ‖x i - xt j‖ := by
      intro i
      rw [log_norm_prod _ _ fun j _ ↦ pow_ne_zero 2 (h_den2 i j), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [norm_pow, Real.log_pow]
      ring
    simp_rw [hinner, ← Finset.mul_sum]
  rw [hlog_num, hlog_den]
  ring

/-- Real logarithmic Appendix A identity phrased directly via `(1/2) * ∑ ln |h_i^2| +
(1/2) * ∑ ln |h̃_i^2| + ln |det C|`, holding unconditionally for all non-degenerate real
coordinates `(x, x̃, λ)` even when some `h_i^2 < 0` or `h̃_i^2 < 0`. -/
theorem log_abs_cauchySubMatrix_plus_half_log_rsAuxSq_eq {N : ℕ} {lam : ℝ} {x xt : Fin N → ℝ}
    (h_den1 : ∀ i j : Fin N, xt i - x j + lam ≠ 0)
    (h_den2 : ∀ i j : Fin N, x i - xt j ≠ 0)
    (h_x : ∀ i j : Fin N, i ≠ j → x i - x j ≠ 0)
    (h_xt : ∀ i j : Fin N, i ≠ j → xt i - xt j ≠ 0)
    (h_xlam : ∀ i j : Fin N, x i - x j + lam ≠ 0)
    (h_xtlam : ∀ i j : Fin N, xt i - xt j + lam ≠ 0) :
    (1 / 2 : ℝ) * ∑ i : Fin N, Real.log |rsAuxSq N lam x xt i| +
        (1 / 2 : ℝ) * ∑ i : Fin N, Real.log |rsAuxNextSq N lam x xt i| +
        Real.log |(Matrix.cauchySubMatrix (fun i ↦ xt i + lam) x).det| =
      -∑ i : Fin N, ∑ j : Fin N, Real.log |x i - xt j| +
        (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, Real.log |x i - x j + lam| +
        (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, Real.log |xt i - xt j + lam| := by
  let hC : Fin N → ℂ := fun i ↦ Complex.ofReal (Real.sqrt |rsAuxSq N lam x xt i|) *
    (if rsAuxSq N lam x xt i < 0 then Complex.I else 1)
  let htC : Fin N → ℂ := fun i ↦ Complex.ofReal (Real.sqrt |rsAuxNextSq N lam x xt i|) *
    (if rsAuxNextSq N lam x xt i < 0 then Complex.I else 1)
  have hhC : ∀ i : Fin N, hC i ^ 2 = ((rsAuxSq N lam x xt i : ℝ) : ℂ) := fun i ↦ by
    dsimp [hC]
    rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (abs_nonneg _)]
    split_ifs with hneg
    · rw [Complex.I_sq, abs_of_neg hneg]; push_cast; ring
    · rw [one_pow, mul_one, abs_of_nonneg (not_lt.mp hneg)]
  have hhtC : ∀ i : Fin N, htC i ^ 2 = ((rsAuxNextSq N lam x xt i : ℝ) : ℂ) := fun i ↦ by
    dsimp [htC]
    rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (abs_nonneg _)]
    split_ifs with hneg
    · rw [Complex.I_sq, abs_of_neg hneg]; push_cast; ring
    · rw [one_pow, mul_one, abs_of_nonneg (not_lt.mp hneg)]
  have hxC_lam : ∀ i j : Fin N, (x i : ℂ) - (x j : ℂ) + (lam : ℂ) ≠ 0 :=
    fun i j ↦ by exact_mod_cast h_xlam i j
  have hxtC_lam : ∀ i j : Fin N, (xt i : ℂ) - (xt j : ℂ) + (lam : ℂ) ≠ 0 :=
    fun i j ↦ by exact_mod_cast h_xtlam i j
  have hden1C : ∀ i j : Fin N, (xt i : ℂ) - (x j : ℂ) + (lam : ℂ) ≠ 0 :=
    fun i j ↦ by exact_mod_cast h_den1 i j
  have hden2C : ∀ i j : Fin N, (x i : ℂ) - (xt j : ℂ) ≠ 0 :=
    fun i j ↦ by exact_mod_cast h_den2 i j
  have hxC : ∀ i j : Fin N, i ≠ j → (x i : ℂ) - (x j : ℂ) ≠ 0 :=
    fun i j hij ↦ by exact_mod_cast h_x i j hij
  have hxtC : ∀ i j : Fin N, i ≠ j → (xt i : ℂ) - (xt j : ℂ) ≠ 0 :=
    fun i j hij ↦ by exact_mod_cast h_xt i j hij
  have hhC' : ∀ i : Fin N,
      hC i ^ 2 = rsAuxSq N (lam : ℂ) (fun k ↦ (x k : ℂ)) (fun k ↦ (xt k : ℂ)) i := fun i ↦ by
    have hrs : rsAuxSq N (lam : ℂ) (fun k ↦ (x k : ℂ)) (fun k ↦ (xt k : ℂ)) i =
        ((rsAuxSq N lam x xt i : ℝ) : ℂ) := by simp only [rsAuxSq_def]; push_cast; rfl
    rw [hrs, hhC i]
  have hhtC' : ∀ i : Fin N,
      htC i ^ 2 = rsAuxNextSq N (lam : ℂ) (fun k ↦ (x k : ℂ)) (fun k ↦ (xt k : ℂ)) i := fun i ↦ by
    have hrst : rsAuxNextSq N (lam : ℂ) (fun k ↦ (x k : ℂ)) (fun k ↦ (xt k : ℂ)) i =
        ((rsAuxNextSq N lam x xt i : ℝ) : ℂ) := by simp only [rsAuxNextSq_def]; push_cast; rfl
    rw [hrst, hhtC i]
  have hdetC_eq :
      (rsTemporalMatrix N (lam : ℂ) (fun k ↦ (x k : ℂ)) (fun k ↦ (xt k : ℂ)) hC htC).det =
        (∏ i : Fin N, htC i * hC i) *
          (((Matrix.cauchySubMatrix (fun i ↦ xt i + lam) x).det : ℝ) : ℂ) := by
    rw [rsTemporalMatrix_eq_diagonal_mul_cauchySubMatrix, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_diagonal, Matrix.det_diagonal]
    have hmap : Matrix.cauchySubMatrix (fun i ↦ (xt i : ℂ) + (lam : ℂ)) (fun j ↦ (x j : ℂ)) =
        (Complex.ofRealHom).mapMatrix (Matrix.cauchySubMatrix (fun i ↦ xt i + lam) x) := by
      ext i j; simp [Matrix.cauchySubMatrix_apply]
    rw [hmap, ← RingHom.map_det]
    simp only [Complex.ofRealHom_eq_coe, Finset.prod_mul_distrib]
    ring
  have hdetC_norm :
      ‖(rsTemporalMatrix N (lam : ℂ) (fun k ↦ (x k : ℂ)) (fun k ↦ (xt k : ℂ)) hC htC).det‖ =
        (∏ i : Fin N, Real.sqrt |rsAuxSq N lam x xt i| * Real.sqrt |rsAuxNextSq N lam x xt i|) *
          |(Matrix.cauchySubMatrix (fun i ↦ xt i + lam) x).det| := by
    rw [hdetC_eq, norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [norm_mul, mul_comm]
    dsimp [hC, htC]
    have hn1 : ‖Complex.ofReal (Real.sqrt |rsAuxSq N lam x xt i|) *
        (if rsAuxSq N lam x xt i < 0 then Complex.I else 1)‖ =
        Real.sqrt |rsAuxSq N lam x xt i| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      split_ifs <;> simp
    have hn2 : ‖Complex.ofReal (Real.sqrt |rsAuxNextSq N lam x xt i|) *
        (if rsAuxNextSq N lam x xt i < 0 then Complex.I else 1)‖ =
        Real.sqrt |rsAuxNextSq N lam x xt i| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      split_ifs <;> simp
    rw [hn1, hn2]
  have hrs_ne : ∀ i : Fin N, rsAuxSq N lam x xt i ≠ 0 := fun i ↦ by
    rw [rsAuxSq_def]
    refine div_ne_zero (neg_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_))
      (mul_ne_zero
        (Finset.prod_ne_zero_iff.mpr fun j hj ↦ h_x i j (Finset.ne_of_mem_erase hj).symm)
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ h_den2 i j))
    have h2 : x i - xt j - lam = -(xt j - x i + lam) := by ring
    exact mul_ne_zero (h_xlam i j) (h2 ▸ neg_ne_zero.mpr (h_den1 j i))
  have hrst_ne : ∀ i : Fin N, rsAuxNextSq N lam x xt i ≠ 0 := fun i ↦ by
    rw [rsAuxNextSq_def]
    refine div_ne_zero (neg_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_))
      (mul_ne_zero
        (Finset.prod_ne_zero_iff.mpr fun j hj ↦ h_xt i j (Finset.ne_of_mem_erase hj).symm)
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_))
    · have h2 : xt i - xt j - lam = -(xt j - xt i + lam) := by ring
      exact mul_ne_zero (h_den1 i j) (h2 ▸ neg_ne_zero.mpr (h_xtlam j i))
    · have h2 : xt i - x j = -(x j - xt i) := by ring
      exact h2 ▸ neg_ne_zero.mpr (h_den2 j i)
  have hdet_cauchy_ne : (Matrix.cauchySubMatrix (fun i ↦ xt i + lam) x).det ≠ 0 := by
    have hden1' : ∀ i j : Fin N, (xt i + lam) - x j ≠ 0 := fun i j ↦ by
      have hsub : xt i + lam - x j = xt i - x j + lam := by ring
      exact hsub ▸ h_den1 i j
    rw [Matrix.det_cauchySubMatrix_ne_zero_iff hden1']
    refine ⟨fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
    · by_contra hne; exact h_xt a b hne (by linear_combination hab)
    · by_contra hne; exact h_x a b hne (sub_eq_zero.mpr hab)
  have hlog_lhs :
      Real.log ‖(rsTemporalMatrix N (lam : ℂ) (fun k ↦ (x k : ℂ))
        (fun k ↦ (xt k : ℂ)) hC htC).det‖ =
      (1 / 2 : ℝ) * ∑ i : Fin N, Real.log |rsAuxSq N lam x xt i| +
        (1 / 2 : ℝ) * ∑ i : Fin N, Real.log |rsAuxNextSq N lam x xt i| +
        Real.log |(Matrix.cauchySubMatrix (fun i ↦ xt i + lam) x).det| := by
    rw [hdetC_norm]
    have hp_ne : (∏ i : Fin N, Real.sqrt |rsAuxSq N lam x xt i| *
        Real.sqrt |rsAuxNextSq N lam x xt i|) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ mul_ne_zero
        (Real.sqrt_ne_zero'.mpr (abs_pos.mpr (hrs_ne i)))
        (Real.sqrt_ne_zero'.mpr (abs_pos.mpr (hrst_ne i)))
    rw [Real.log_mul hp_ne (abs_ne_zero.mpr hdet_cauchy_ne),
      Real.log_prod fun i _ ↦ mul_ne_zero
        (Real.sqrt_ne_zero'.mpr (abs_pos.mpr (hrs_ne i)))
        (Real.sqrt_ne_zero'.mpr (abs_pos.mpr (hrst_ne i)))]
    have hterm : ∀ i : Fin N,
        Real.log (Real.sqrt |rsAuxSq N lam x xt i| * Real.sqrt |rsAuxNextSq N lam x xt i|) =
          (1 / 2 : ℝ) * Real.log |rsAuxSq N lam x xt i| +
            (1 / 2 : ℝ) * Real.log |rsAuxNextSq N lam x xt i| := fun i ↦ by
      rw [Real.log_mul (Real.sqrt_ne_zero'.mpr (abs_pos.mpr (hrs_ne i)))
        (Real.sqrt_ne_zero'.mpr (abs_pos.mpr (hrst_ne i))),
        Real.log_sqrt (abs_nonneg _), Real.log_sqrt (abs_nonneg _)]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← hlog_lhs, log_norm_det_rsTemporalMatrix_eq hhC' hhtC' hden1C hden2C hxC hxtC
    hxC_lam hxtC_lam]
  have hnorm1 : ∀ a b : ℝ, ‖((a : ℂ) - (b : ℂ))‖ = |a - b| := fun a b ↦ by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hnorm2 : ∀ a b : ℝ, ‖((a : ℂ) - (b : ℂ) + (lam : ℂ))‖ = |a - b + lam| := fun a b ↦ by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
  simp_rw [hnorm1, hnorm2]

/-- Boundary-term decomposition of `log_norm_det_rsTemporalMatrix_eq` over `ℂ`. -/
theorem log_norm_det_rsTemporalMatrix_eq_sub_add_boundary {N : ℕ} {lam : ℂ} {x xt h ht : Fin N → ℂ}
    (hh : ∀ i : Fin N, h i ^ 2 = rsAuxSq N lam x xt i)
    (hht : ∀ i : Fin N, ht i ^ 2 = rsAuxNextSq N lam x xt i)
    (h_den1 : ∀ i j : Fin N, xt i - x j + lam ≠ 0)
    (h_den2 : ∀ i j : Fin N, x i - xt j ≠ 0)
    (h_x : ∀ i j : Fin N, i ≠ j → x i - x j ≠ 0)
    (h_xt : ∀ i j : Fin N, i ≠ j → xt i - xt j ≠ 0)
    (h_xlam : ∀ i j : Fin N, x i - x j + lam ≠ 0)
    (h_xtlam : ∀ i j : Fin N, xt i - xt j + lam ≠ 0) :
    Real.log ‖(rsTemporalMatrix N lam x xt h ht).det‖ =
      (-∑ i : Fin N, ∑ j : Fin N, Real.log ‖x i - xt j‖ +
        ∑ i : Fin N, ∑ j : Fin N, Real.log ‖x i - x j + lam‖) +
      ((1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, Real.log ‖xt i - xt j + lam‖ -
        (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, Real.log ‖x i - x j + lam‖) := by
  rw [log_norm_det_rsTemporalMatrix_eq hh hht h_den1 h_den2 h_x h_xt h_xlam h_xtlam]
  ring

end RepairedLogarithmicIdentities

section CounterexamplesAndErrata

private lemma rsAuxSq_fin_two_formula {K : Type*} [Field K] (lam : K) (x xt : Fin 2 → K) :
    rsAuxSq 2 lam x xt 0 =
      -lam * (x 0 - x 1 + lam) * (x 0 - xt 0 - lam) * (x 0 - xt 1 - lam) /
        ((x 0 - x 1) * ((x 0 - xt 0) * (x 0 - xt 1))) ∧
    rsAuxSq 2 lam x xt 1 =
      -lam * (x 1 - x 0 + lam) * (x 1 - xt 0 - lam) * (x 1 - xt 1 - lam) /
        ((x 1 - x 0) * ((x 1 - xt 0) * (x 1 - xt 1))) ∧
    rsAuxNextSq 2 lam x xt 0 =
      lam * (xt 0 - x 0 + lam) * (xt 0 - x 1 + lam) * (xt 0 - xt 1 - lam) /
        ((xt 0 - xt 1) * ((xt 0 - x 0) * (xt 0 - x 1))) ∧
    rsAuxNextSq 2 lam x xt 1 =
      lam * (xt 1 - x 0 + lam) * (xt 1 - x 1 + lam) * (xt 1 - xt 0 - lam) /
        ((xt 1 - xt 0) * ((xt 1 - x 0) * (xt 1 - x 1))) := by
  have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  simp only [rsAuxSq_def, rsAuxNextSq_def, Fin.prod_univ_two, he0, he1, Finset.prod_singleton]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : x 0 - x 0 + lam = lam := by ring
    rw [h]
    ring
  · have h : x 1 - x 1 + lam = lam := by ring
    rw [h]
    ring
  · have h : xt 0 - xt 0 - lam = -lam := by ring
    rw [h]
    ring
  · have h : xt 1 - xt 1 - lam = -lam := by ring
    rw [h]
    ring

private lemma rsAuxSq_neg_symm (lam : ℝ) (x xt : Fin 2 → ℝ) (i : Fin 2) :
    rsAuxSq 2 (-lam) (-x) (-xt) i = -rsAuxSq 2 lam x xt i ∧
    rsAuxNextSq 2 (-lam) (-x) (-xt) i = -rsAuxNextSq 2 lam x xt i := by
  obtain ⟨e0, e1, et0, et1⟩ := rsAuxSq_fin_two_formula lam x xt
  obtain ⟨e0', e1', et0', et1'⟩ := rsAuxSq_fin_two_formula (-lam) (-x) (-xt)
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · constructor
    · rw [e0, e0']
      have hnum : -(-lam) * ((-x) 0 - (-x) 1 + -lam) * ((-x) 0 - (-xt) 0 - -lam) *
          ((-x) 0 - (-xt) 1 - -lam) =
          -lam * (x 0 - x 1 + lam) * (x 0 - xt 0 - lam) * (x 0 - xt 1 - lam) := by
        simp only [Pi.neg_apply]; ring
      have hden : ((-x) 0 - (-x) 1) * (((-x) 0 - (-xt) 0) * ((-x) 0 - (-xt) 1)) =
          -((x 0 - x 1) * ((x 0 - xt 0) * (x 0 - xt 1))) := by
        simp only [Pi.neg_apply]; ring
      rw [hnum, hden, div_neg]
    · rw [et0, et0']
      have hnum : (-lam) * ((-xt) 0 - (-x) 0 + -lam) * ((-xt) 0 - (-x) 1 + -lam) *
          ((-xt) 0 - (-xt) 1 - -lam) =
          lam * (xt 0 - x 0 + lam) * (xt 0 - x 1 + lam) * (xt 0 - xt 1 - lam) := by
        simp only [Pi.neg_apply]; ring
      have hden : ((-xt) 0 - (-xt) 1) * (((-xt) 0 - (-x) 0) * ((-xt) 0 - (-x) 1)) =
          -((xt 0 - xt 1) * ((xt 0 - x 0) * (xt 0 - x 1))) := by
        simp only [Pi.neg_apply]; ring
      rw [hnum, hden, div_neg]
  · constructor
    · rw [e1, e1']
      have hnum : -(-lam) * ((-x) 1 - (-x) 0 + -lam) * ((-x) 1 - (-xt) 0 - -lam) *
          ((-x) 1 - (-xt) 1 - -lam) =
          -lam * (x 1 - x 0 + lam) * (x 1 - xt 0 - lam) * (x 1 - xt 1 - lam) := by
        simp only [Pi.neg_apply]; ring
      have hden : ((-x) 1 - (-x) 0) * (((-x) 1 - (-xt) 0) * ((-x) 1 - (-xt) 1)) =
          -((x 1 - x 0) * ((x 1 - xt 0) * (x 1 - xt 1))) := by
        simp only [Pi.neg_apply]; ring
      rw [hnum, hden, div_neg]
    · rw [et1, et1']
      have hnum : (-lam) * ((-xt) 1 - (-x) 0 + -lam) * ((-xt) 1 - (-x) 1 + -lam) *
          ((-xt) 1 - (-xt) 0 - -lam) =
          lam * (xt 1 - x 0 + lam) * (xt 1 - x 1 + lam) * (xt 1 - xt 0 - lam) := by
        simp only [Pi.neg_apply]; ring
      have hden : ((-xt) 1 - (-xt) 0) * (((-xt) 1 - (-x) 0) * ((-xt) 1 - (-x) 1)) =
          -((xt 1 - xt 0) * ((xt 1 - x 0) * (xt 1 - x 1))) := by
        simp only [Pi.neg_apply]; ring
      rw [hnum, hden, div_neg]

private lemma rsAuxSq_swap_x (lam : ℝ) (x xt : Fin 2 → ℝ) :
    rsAuxSq 2 lam (x ∘ Equiv.swap 0 1) xt 0 = rsAuxSq 2 lam x xt 1 ∧
    rsAuxSq 2 lam (x ∘ Equiv.swap 0 1) xt 1 = rsAuxSq 2 lam x xt 0 ∧
    rsAuxNextSq 2 lam (x ∘ Equiv.swap 0 1) xt 0 = rsAuxNextSq 2 lam x xt 0 ∧
    rsAuxNextSq 2 lam (x ∘ Equiv.swap 0 1) xt 1 = rsAuxNextSq 2 lam x xt 1 := by
  obtain ⟨e0, e1, et0, et1⟩ := rsAuxSq_fin_two_formula lam x xt
  obtain ⟨e0', e1', et0', et1'⟩ := rsAuxSq_fin_two_formula lam (x ∘ Equiv.swap 0 1) xt
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at e0' e1'
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at et0' et1'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e0', e1]
  · rw [e1', e0]
  · rw [et0', et0, mul_comm (xt 0 - x 1) (xt 0 - x 0)]
    congr 1; ring
  · rw [et1', et1, mul_comm (xt 1 - x 1) (xt 1 - x 0)]
    congr 1; ring

private lemma rsAuxSq_swap_xt (lam : ℝ) (x xt : Fin 2 → ℝ) :
    rsAuxSq 2 lam x (xt ∘ Equiv.swap 0 1) 0 = rsAuxSq 2 lam x xt 0 ∧
    rsAuxSq 2 lam x (xt ∘ Equiv.swap 0 1) 1 = rsAuxSq 2 lam x xt 1 ∧
    rsAuxNextSq 2 lam x (xt ∘ Equiv.swap 0 1) 0 = rsAuxNextSq 2 lam x xt 1 ∧
    rsAuxNextSq 2 lam x (xt ∘ Equiv.swap 0 1) 1 = rsAuxNextSq 2 lam x xt 0 := by
  obtain ⟨e0, e1, et0, et1⟩ := rsAuxSq_fin_two_formula lam x xt
  obtain ⟨e0', e1', et0', et1'⟩ := rsAuxSq_fin_two_formula lam x (xt ∘ Equiv.swap 0 1)
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at e0' e1'
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at et0' et1'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e0', e0, mul_comm (x 0 - xt 1) (x 0 - xt 0)]
    congr 1; ring
  · rw [e1', e1, mul_comm (x 1 - xt 1) (x 1 - xt 0)]
    congr 1; ring
  · rw [et0', et1]
  · rw [et1', et0]

private lemma pos_iff_not_interval {lam a u p : ℝ} (hp_ne : p ≠ 0)
    (hp_neg : p < 0 ↔ a - lam < u ∧ u < a) :
    0 < p ↔ ¬(a - lam < u ∧ u < a) := by
  rw [← hp_neg]
  exact ⟨lt_asymm, fun hn ↦ lt_of_le_of_ne (not_lt.mp hn) hp_ne.symm⟩

private lemma not_all_same_sign_core {s lam x0 x1 xt0 xt1 c0 c1 p00 p01 p10 p11 : ℝ}
    (hs : s = 1 ∨ s = -1) (hx : x0 < x1) (hxt : xt0 < xt1)
    (hc0 : c0 = x0 + lam - x1) (hc1 : c1 = xt1 - xt0 - lam)
    (hp00_ne : p00 ≠ 0) (hp01_ne : p01 ≠ 0) (hp10_ne : p10 ≠ 0) (hp11_ne : p11 ≠ 0)
    (hp00_neg : p00 < 0 ↔ x0 - lam < xt0 ∧ xt0 < x0)
    (hp01_neg : p01 < 0 ↔ x0 - lam < xt1 ∧ xt1 < x0)
    (hp10_neg : p10 < 0 ↔ x1 - lam < xt0 ∧ xt0 < x1)
    (hp11_neg : p11 < 0 ↔ x1 - lam < xt1 ∧ xt1 < x1)
    (hq0 : 0 < s * c0 * (p00 * p01))
    (hq1 : 0 < (-s) * (p10 * p11))
    (hqt0 : 0 < s * (p00 * p10))
    (hqt1 : 0 < s * c1 * (p01 * p11)) : False := by
  have hs4 : s ^ 4 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hprod : 0 < -(c0 * c1) * (p00 * p01 * p10 * p11) ^ 2 := by
    have hm := mul_pos (mul_pos hq0 hq1) (mul_pos hqt0 hqt1)
    have heq : (s * c0 * (p00 * p01)) * ((-s) * (p10 * p11)) *
        ((s * (p00 * p10)) * (s * c1 * (p01 * p11))) =
        -(c0 * c1) * s ^ 4 * (p00 * p01 * p10 * p11) ^ 2 := by ring
    rwa [heq, hs4, mul_one] at hm
  have hsq_pos : 0 < (p00 * p01 * p10 * p11) ^ 2 :=
    sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hp00_ne hp01_ne) hp10_ne) hp11_ne)
  have hcc_neg : c0 * c1 < 0 := by linarith [pos_of_mul_pos_left hprod hsq_pos.le]
  rcases mul_neg_iff.mp hcc_neg with ⟨hc0_pos, hc1_neg⟩ | ⟨hc0_neg, hc1_pos⟩
  · have hc0' : 0 < x0 + lam - x1 := hc0 ▸ hc0_pos
    have hc1' : xt1 - xt0 - lam < 0 := hc1 ▸ hc1_neg
    rcases hs with rfl | rfl
    · have hp0_eq : 0 < p00 * p01 := by
        have h : 1 * c0 * (p00 * p01) = c0 * (p00 * p01) := by ring
        rw [h] at hq0; exact pos_of_mul_pos_right hq0 hc0_pos.le
      have hp1_neg' : p10 * p11 < 0 := by
        have h : (-1) * (p10 * p11) = -(p10 * p11) := by ring
        rw [h] at hq1; linarith
      have hpt0_pos : 0 < p00 * p10 := by simpa using hqt0
      have hpt1_neg : p01 * p11 < 0 := by
        have h : 1 * c1 * (p01 * p11) = (-c1) * (-(p01 * p11)) := by ring
        rw [h] at hqt1
        linarith [pos_of_mul_pos_right hqt1 (neg_pos.mpr hc1_neg).le]
      rcases lt_or_gt_of_ne hp00_ne with h00n | h00p
      · have h01n : p01 < 0 := neg_of_mul_pos_right hp0_eq h00n.le
        have h10n : p10 < 0 := neg_of_mul_pos_right hpt0_pos h00n.le
        have h11p : 0 < p11 := pos_of_mul_neg_right hpt1_neg h01n.le
        have hb01 := hp01_neg.mp h01n
        have hb10 := hp10_neg.mp h10n
        exact (pos_iff_not_interval hp11_ne hp11_neg).mp h11p ⟨by linarith, by linarith⟩
      · have h01p : 0 < p01 := pos_of_mul_pos_right hp0_eq h00p.le
        have h10p : 0 < p10 := pos_of_mul_pos_right hpt0_pos h00p.le
        have h11n : p11 < 0 := neg_of_mul_neg_right hpt1_neg h01p.le
        have hb11 := hp11_neg.mp h11n
        have hxt1_ge : x0 ≤ xt1 := by
          by_contra hlt; push Not at hlt
          exact (pos_iff_not_interval hp01_ne hp01_neg).mp h01p ⟨by linarith, hlt⟩
        have hxt0_lt : xt0 < x0 := by
          by_contra hle; push Not at hle
          exact (pos_iff_not_interval hp10_ne hp10_neg).mp h10p ⟨by linarith, by linarith⟩
        exact (pos_iff_not_interval hp00_ne hp00_neg).mp h00p ⟨by linarith, hxt0_lt⟩
    · have hp0_neg' : p00 * p01 < 0 := by
        have h : (-1) * c0 * (p00 * p01) = c0 * (-(p00 * p01)) := by ring
        rw [h] at hq0; linarith [pos_of_mul_pos_right hq0 hc0_pos.le]
      have hp1_pos' : 0 < p10 * p11 := by simpa using hq1
      have hpt0_neg : p00 * p10 < 0 := by linarith
      have hpt1_pos : 0 < p01 * p11 := by
        have h : (-1) * c1 * (p01 * p11) = (-c1) * (p01 * p11) := by ring
        rw [h] at hqt1; exact pos_of_mul_pos_right hqt1 (neg_pos.mpr hc1_neg).le
      rcases lt_or_gt_of_ne hp00_ne with h00n | h00p
      · have h01p : 0 < p01 := pos_of_mul_neg_right hp0_neg' h00n.le
        have h10p : 0 < p10 := pos_of_mul_neg_right hpt0_neg h00n.le
        have h11p : 0 < p11 := pos_of_mul_pos_right hpt1_pos h01p.le
        have hb00 := hp00_neg.mp h00n
        have hxt0_le1 : xt0 ≤ x1 - lam := by
          by_contra hgt; push Not at hgt
          exact (pos_iff_not_interval hp10_ne hp10_neg).mp h10p ⟨hgt, by linarith⟩
        have hxt1_ge0 : x0 ≤ xt1 := by
          by_contra hlt; push Not at hlt
          exact (pos_iff_not_interval hp01_ne hp01_neg).mp h01p ⟨by linarith, hlt⟩
        have hxt1_ge1 : x1 ≤ xt1 := by
          by_contra hlt; push Not at hlt
          exact (pos_iff_not_interval hp11_ne hp11_neg).mp h11p ⟨by linarith, hlt⟩
        linarith
      · have h01n : p01 < 0 := neg_of_mul_neg_right hp0_neg' h00p.le
        have h10n : p10 < 0 := neg_of_mul_neg_right hpt0_neg h00p.le
        have hb01 := hp01_neg.mp h01n
        have hb10 := hp10_neg.mp h10n
        exact (pos_iff_not_interval hp00_ne hp00_neg).mp h00p ⟨by linarith, by linarith⟩
  · have hc0' : x0 + lam - x1 < 0 := hc0 ▸ hc0_neg
    have hc1' : 0 < xt1 - xt0 - lam := hc1 ▸ hc1_pos
    rcases hs with rfl | rfl
    · have hp0_neg' : p00 * p01 < 0 := by
        have h : 1 * c0 * (p00 * p01) = (-c0) * (-(p00 * p01)) := by ring
        rw [h] at hq0; linarith [pos_of_mul_pos_right hq0 (neg_pos.mpr hc0_neg).le]
      have hpt0_pos : 0 < p00 * p10 := by simpa using hqt0
      have hpt1_pos : 0 < p01 * p11 := by
        have h : 1 * c1 * (p01 * p11) = c1 * (p01 * p11) := by ring
        rw [h] at hqt1; exact pos_of_mul_pos_right hqt1 hc1_pos.le
      rcases mul_neg_iff.mp hp0_neg' with ⟨_, h01n⟩ | ⟨h00n, _⟩
      · have hb01 := hp01_neg.mp h01n
        have hb11 := hp11_neg.mp (neg_of_mul_pos_right hpt1_pos h01n.le)
        linarith
      · have hb00 := hp00_neg.mp h00n
        have hb10 := hp10_neg.mp (neg_of_mul_pos_right hpt0_pos h00n.le)
        linarith
    · have hp0_pos' : 0 < p00 * p01 := by
        have h : (-1) * c0 * (p00 * p01) = (-c0) * (p00 * p01) := by ring
        rw [h] at hq0; exact pos_of_mul_pos_right hq0 (neg_pos.mpr hc0_neg).le
      have hp1_pos' : 0 < p10 * p11 := by simpa using hq1
      have hpt0_neg : p00 * p10 < 0 := by linarith
      rcases mul_neg_iff.mp hpt0_neg with ⟨_, h10n⟩ | ⟨h00n, _⟩
      · have hb10 := hp10_neg.mp h10n
        have hb11 := hp11_neg.mp (neg_of_mul_pos_right hp1_pos' h10n.le)
        linarith
      · have hb00 := hp00_neg.mp h00n
        have hb01 := hp01_neg.mp (neg_of_mul_pos_right hp0_pos' h00n.le)
        linarith

private lemma not_all_same_sign_fin_two_ordered {lam : ℝ} (hlam : 0 < lam)
    {x xt : Fin 2 → ℝ} (hx : x 0 < x 1) (hxt : xt 0 < xt 1)
    (h0ne : rsAuxSq 2 lam x xt 0 ≠ 0) (h1ne : rsAuxSq 2 lam x xt 1 ≠ 0)
    (ht0ne : rsAuxNextSq 2 lam x xt 0 ≠ 0) (ht1ne : rsAuxNextSq 2 lam x xt 1 ≠ 0)
    (h_same :
      (0 < rsAuxSq 2 lam x xt 0 ∧ 0 < rsAuxSq 2 lam x xt 1 ∧
        0 < rsAuxNextSq 2 lam x xt 0 ∧ 0 < rsAuxNextSq 2 lam x xt 1) ∨
      (rsAuxSq 2 lam x xt 0 < 0 ∧ rsAuxSq 2 lam x xt 1 < 0 ∧
        rsAuxNextSq 2 lam x xt 0 < 0 ∧ rsAuxNextSq 2 lam x xt 1 < 0)) : False := by
  obtain ⟨e0, e1, et0, et1⟩ := rsAuxSq_fin_two_formula lam x xt
  have hd00 : x 0 - xt 0 ≠ 0 := fun h ↦ h0ne (by rw [e0, h, zero_mul, mul_zero, div_zero])
  have hd01 : x 0 - xt 1 ≠ 0 := fun h ↦ h0ne (by rw [e0, h, mul_zero, mul_zero, div_zero])
  have hd10 : x 1 - xt 0 ≠ 0 := fun h ↦ h1ne (by rw [e1, h, zero_mul, mul_zero, div_zero])
  have hd11 : x 1 - xt 1 ≠ 0 := fun h ↦ h1ne (by rw [e1, h, mul_zero, mul_zero, div_zero])
  have hxne : x 1 - x 0 ≠ 0 := (sub_pos.mpr hx).ne'
  have hxtne : xt 1 - xt 0 ≠ 0 := (sub_pos.mpr hxt).ne'
  let p00 := (xt 0 - x 0 + lam) / (xt 0 - x 0)
  let p01 := (xt 1 - x 0 + lam) / (xt 1 - x 0)
  let p10 := (xt 0 - x 1 + lam) / (xt 0 - x 1)
  let p11 := (xt 1 - x 1 + lam) / (xt 1 - x 1)
  have hp_neg : ∀ (a u : ℝ), (u - a + lam) / (u - a) < 0 ↔ a - lam < u ∧ u < a := fun a u ↦ by
    rw [div_neg_iff]
    constructor
    · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩) <;> [exact ⟨by linarith, by linarith⟩; linarith]
    · rintro ⟨ha, hb⟩; exact Or.inl ⟨by linarith, by linarith⟩
  let c0 := x 0 + lam - x 1
  let c1 := xt 1 - xt 0 - lam
  have he0p : rsAuxSq 2 lam x xt 0 = (lam / (x 1 - x 0)) * c0 * (p00 * p01) := by
    rw [e0]; dsimp [c0, p00, p01]
    have h0' : xt 0 - x 0 ≠ 0 := fun h ↦ hd00 (by linarith)
    have h1' : xt 1 - x 0 ≠ 0 := fun h ↦ hd01 (by linarith)
    have h01' : x 0 - x 1 ≠ 0 := fun h ↦ hxne (by linarith)
    field_simp [h01', hd00, hd01, hxne, h0', h1']; ring
  have he1p : rsAuxSq 2 lam x xt 1 =
      -(lam * (x 1 - x 0 + lam) / (x 1 - x 0)) * (p10 * p11) := by
    rw [e1]; dsimp [p10, p11]
    have h0' : xt 0 - x 1 ≠ 0 := fun h ↦ hd10 (by linarith)
    have h1' : xt 1 - x 1 ≠ 0 := fun h ↦ hd11 (by linarith)
    field_simp [hxne, hd10, hd11, h0', h1']; ring
  have het0p : rsAuxNextSq 2 lam x xt 0 =
      (lam * (xt 1 - xt 0 + lam) / (xt 1 - xt 0)) * (p00 * p10) := by
    rw [et0]; dsimp [p00, p10]
    have h0' : xt 0 - x 0 ≠ 0 := fun h ↦ hd00 (by linarith)
    have h1' : xt 0 - x 1 ≠ 0 := fun h ↦ hd10 (by linarith)
    have hxt0' : xt 0 - xt 1 ≠ 0 := fun h ↦ hxtne (by linarith)
    field_simp [hxt0', hxtne, h0', h1']; ring
  have het1p : rsAuxNextSq 2 lam x xt 1 = (lam / (xt 1 - xt 0)) * c1 * (p01 * p11) := by
    rw [et1]; dsimp [c1, p01, p11]
    have h0' : xt 1 - x 0 ≠ 0 := fun h ↦ hd01 (by linarith)
    have h1' : xt 1 - x 1 ≠ 0 := fun h ↦ hd11 (by linarith)
    field_simp [hxtne, h0', h1']
  have hp00_ne : p00 ≠ 0 := fun h ↦ ht0ne (by rw [het0p, h, zero_mul, mul_zero])
  have hp01_ne : p01 ≠ 0 := fun h ↦ ht1ne (by rw [het1p, h, zero_mul, mul_zero])
  have hp10_ne : p10 ≠ 0 := fun h ↦ ht0ne (by rw [het0p, h, mul_zero, mul_zero])
  have hp11_ne : p11 ≠ 0 := fun h ↦ ht1ne (by rw [het1p, h, mul_zero, mul_zero])
  have hk0 : 0 < lam / (x 1 - x 0) := div_pos hlam (sub_pos.mpr hx)
  have hk1 : 0 < lam * (x 1 - x 0 + lam) / (x 1 - x 0) :=
    div_pos (mul_pos hlam (by linarith)) (sub_pos.mpr hx)
  have hkt0 : 0 < lam * (xt 1 - xt 0 + lam) / (xt 1 - xt 0) :=
    div_pos (mul_pos hlam (by linarith)) (sub_pos.mpr hxt)
  have hkt1 : 0 < lam / (xt 1 - xt 0) := div_pos hlam (sub_pos.mpr hxt)
  have run_core : ∀ (s : ℝ), s = 1 ∨ s = -1 →
      0 < s * rsAuxSq 2 lam x xt 0 → 0 < s * rsAuxSq 2 lam x xt 1 →
      0 < s * rsAuxNextSq 2 lam x xt 0 → 0 < s * rsAuxNextSq 2 lam x xt 1 → False := by
    intro s hs hs0 hs1 hst0 hst1
    refine not_all_same_sign_core hs hx hxt rfl rfl hp00_ne hp01_ne hp10_ne hp11_ne
      (hp_neg (x 0) (xt 0)) (hp_neg (x 0) (xt 1)) (hp_neg (x 1) (xt 0)) (hp_neg (x 1) (xt 1))
      ?_ ?_ ?_ ?_
    · rw [he0p] at hs0
      have hr : s * (lam / (x 1 - x 0) * c0 * (p00 * p01)) =
          (lam / (x 1 - x 0)) * (s * c0 * (p00 * p01)) := by ring
      rw [hr] at hs0; exact pos_of_mul_pos_right hs0 hk0.le
    · rw [he1p] at hs1
      have hr : s * (-(lam * (x 1 - x 0 + lam) / (x 1 - x 0)) * (p10 * p11)) =
          (lam * (x 1 - x 0 + lam) / (x 1 - x 0)) * ((-s) * (p10 * p11)) := by ring
      rw [hr] at hs1; exact pos_of_mul_pos_right hs1 hk1.le
    · rw [het0p] at hst0
      have hr : s * (lam * (xt 1 - xt 0 + lam) / (xt 1 - xt 0) * (p00 * p10)) =
          (lam * (xt 1 - xt 0 + lam) / (xt 1 - xt 0)) * (s * (p00 * p10)) := by ring
      rw [hr] at hst0; exact pos_of_mul_pos_right hst0 hkt0.le
    · rw [het1p] at hst1
      have hr : s * (lam / (xt 1 - xt 0) * c1 * (p01 * p11)) =
          (lam / (xt 1 - xt 0)) * (s * c1 * (p01 * p11)) := by ring
      rw [hr] at hst1; exact pos_of_mul_pos_right hst1 hkt1.le
  rcases h_same with ⟨h0, h1, ht0, ht1⟩ | ⟨h0, h1, ht0, ht1⟩
  · exact run_core 1 (Or.inl rfl) (by linarith) (by linarith) (by linarith) (by linarith)
  · exact run_core (-1) (Or.inr rfl) (by linarith) (by linarith) (by linarith) (by linarith)

private lemma not_all_same_sign_fin_two_pos_lam {lam : ℝ} (hlam : 0 < lam)
    {x xt : Fin 2 → ℝ} (hx : x 0 < x 1) (hxtne : xt 0 ≠ xt 1)
    (hsign : (∀ i, 0 < rsAuxSq 2 lam x xt i ∧ 0 < rsAuxNextSq 2 lam x xt i) ∨
      (∀ i, rsAuxSq 2 lam x xt i < 0 ∧ rsAuxNextSq 2 lam x xt i < 0)) : False := by
  rcases lt_or_gt_of_ne hxtne with hxt | hxt
  · have h0ne : rsAuxSq 2 lam x xt 0 ≠ 0 := by
      rcases hsign with hs | hs <;> [exact (hs 0).1.ne'; exact (hs 0).1.ne]
    have h1ne : rsAuxSq 2 lam x xt 1 ≠ 0 := by
      rcases hsign with hs | hs <;> [exact (hs 1).1.ne'; exact (hs 1).1.ne]
    have ht0ne : rsAuxNextSq 2 lam x xt 0 ≠ 0 := by
      rcases hsign with hs | hs <;> [exact (hs 0).2.ne'; exact (hs 0).2.ne]
    have ht1ne : rsAuxNextSq 2 lam x xt 1 ≠ 0 := by
      rcases hsign with hs | hs <;> [exact (hs 1).2.ne'; exact (hs 1).2.ne]
    refine not_all_same_sign_fin_two_ordered hlam hx hxt h0ne h1ne ht0ne ht1ne ?_
    rcases hsign with hs | hs
    · exact Or.inl ⟨(hs 0).1, (hs 1).1, (hs 0).2, (hs 1).2⟩
    · exact Or.inr ⟨(hs 0).1, (hs 1).1, (hs 0).2, (hs 1).2⟩
  · have hswap := rsAuxSq_swap_xt lam x xt
    have h0ne : rsAuxSq 2 lam x (xt ∘ Equiv.swap 0 1) 0 ≠ 0 := by
      rw [hswap.1]; rcases hsign with hs | hs <;> [exact (hs 0).1.ne'; exact (hs 0).1.ne]
    have h1ne : rsAuxSq 2 lam x (xt ∘ Equiv.swap 0 1) 1 ≠ 0 := by
      rw [hswap.2.1]; rcases hsign with hs | hs <;> [exact (hs 1).1.ne'; exact (hs 1).1.ne]
    have ht0ne : rsAuxNextSq 2 lam x (xt ∘ Equiv.swap 0 1) 0 ≠ 0 := by
      rw [hswap.2.2.1]; rcases hsign with hs | hs <;> [exact (hs 1).2.ne'; exact (hs 1).2.ne]
    have ht1ne : rsAuxNextSq 2 lam x (xt ∘ Equiv.swap 0 1) 1 ≠ 0 := by
      rw [hswap.2.2.2]; rcases hsign with hs | hs <;> [exact (hs 0).2.ne'; exact (hs 0).2.ne]
    refine not_all_same_sign_fin_two_ordered hlam hx hxt h0ne h1ne ht0ne ht1ne ?_
    rcases hsign with hs | hs
    · exact Or.inl ⟨hswap.1 ▸ (hs 0).1, hswap.2.1 ▸ (hs 1).1,
        hswap.2.2.1 ▸ (hs 1).2, hswap.2.2.2 ▸ (hs 0).2⟩
    · exact Or.inr ⟨hswap.1 ▸ (hs 0).1, hswap.2.1 ▸ (hs 1).1,
        hswap.2.2.1 ▸ (hs 1).2, hswap.2.2.2 ▸ (hs 0).2⟩

/-- Structural real-positivity obstruction for `N = 2`: there do not exist real coordinates
`x, x̃ : Fin 2 → ℝ` and `λ : ℝ` for which all four auxiliary squares `rsAuxSq 2 lam x xt i` and
`rsAuxNextSq 2 lam x xt i` (`i = 0, 1`) are simultaneously strictly positive. -/
theorem rsAuxSq_rsAuxNextSq_not_all_pos_fin_two :
    ¬∃ (lam : ℝ) (x xt : Fin 2 → ℝ),
      (∀ i : Fin 2, 0 < rsAuxSq 2 lam x xt i) ∧
      (∀ i : Fin 2, 0 < rsAuxNextSq 2 lam x xt i) := by
  rintro ⟨lam, x, xt, hx_pos, hxt_pos⟩
  have hlam_ne : lam ≠ 0 := by
    intro h0
    have := hx_pos 0
    obtain ⟨e0, -, -, -⟩ := rsAuxSq_fin_two_formula lam x xt
    rw [e0, h0] at this; norm_num at this
  have hx_ne : x 0 ≠ x 1 := by
    intro h0
    have := hx_pos 0
    obtain ⟨e0, -, -, -⟩ := rsAuxSq_fin_two_formula lam x xt
    rw [e0, h0, sub_self, zero_mul, div_zero] at this; exact lt_irrefl 0 this
  have hxt_ne : xt 0 ≠ xt 1 := by
    intro h0
    have := hxt_pos 0
    obtain ⟨-, -, et0, -⟩ := rsAuxSq_fin_two_formula lam x xt
    rw [et0, h0, sub_self, zero_mul, div_zero] at this; exact lt_irrefl 0 this
  have reduce_lam_pos : ∀ (lam' : ℝ) (x' xt' : Fin 2 → ℝ), 0 < lam' →
      ((∀ i, 0 < rsAuxSq 2 lam' x' xt' i ∧ 0 < rsAuxNextSq 2 lam' x' xt' i) ∨
       (∀ i, rsAuxSq 2 lam' x' xt' i < 0 ∧ rsAuxNextSq 2 lam' x' xt' i < 0)) →
      x' 0 ≠ x' 1 → xt' 0 ≠ xt' 1 → False := by
    intro lam' x' xt' hlp hsign hxne' hxtne'
    rcases lt_or_gt_of_ne hxne' with hxlt | hxgt
    · exact not_all_same_sign_fin_two_pos_lam hlp hxlt hxtne' hsign
    · have hswapx := rsAuxSq_swap_x lam' x' xt'
      have hxgt' : (x' ∘ Equiv.swap 0 1) 0 < (x' ∘ Equiv.swap 0 1) 1 := hxgt
      refine not_all_same_sign_fin_two_pos_lam hlp hxgt' hxtne' ?_
      rcases hsign with hs | hs
      · refine Or.inl fun i ↦ ?_
        obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        · exact ⟨hswapx.1 ▸ (hs 1).1, hswapx.2.2.1 ▸ (hs 0).2⟩
        · exact ⟨hswapx.2.1 ▸ (hs 0).1, hswapx.2.2.2 ▸ (hs 1).2⟩
      · refine Or.inr fun i ↦ ?_
        obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        · exact ⟨hswapx.1 ▸ (hs 1).1, hswapx.2.2.1 ▸ (hs 0).2⟩
        · exact ⟨hswapx.2.1 ▸ (hs 0).1, hswapx.2.2.2 ▸ (hs 1).2⟩
  rcases lt_or_gt_of_ne hlam_ne with hlam_neg | hlam_pos
  · refine reduce_lam_pos (-lam) (-x) (-xt) (neg_pos.mpr hlam_neg) ?_
      (fun h ↦ hx_ne (neg_inj.mp h)) (fun h ↦ hxt_ne (neg_inj.mp h))
    exact Or.inr fun i ↦
      ⟨by rw [(rsAuxSq_neg_symm lam x xt i).1]; exact neg_lt_zero.mpr (hx_pos i),
       by rw [(rsAuxSq_neg_symm lam x xt i).2]; exact neg_lt_zero.mpr (hxt_pos i)⟩
  · exact reduce_lam_pos lam x xt hlam_pos (Or.inl fun i ↦ ⟨hx_pos i, hxt_pos i⟩) hx_ne hxt_ne

/-- **Counterexample (a) (`main.tex:997, 1001` without `ln |·|` and boundary term)**:
For `N = 2`, `λ = 2`, `x = ![0, 1]`, `x̃ = ![3, 6]` over `ℂ`, all denominators are nonzero and
`h, ht` satisfy `h i ^ 2 = rsAuxSq` and `ht i ^ 2 = rsAuxNextSq`, yet `(det M_RS)^2 = -1/135 < 0`,
so `det M_RS` cannot equal any real expression including the literal RHS
`∑ ln |x_i - x_j + λ| - ∑ ln |x_i - x̃_j|`. -/
theorem appendixA_literal_det_eq_false :
    let x : Fin 2 → ℂ := ![0, 1]
    let xt : Fin 2 → ℂ := ![3, 6]
    let h : Fin 2 → ℂ := ![Real.sqrt (40 / 9 : ℝ), (Real.sqrt (84 / 5 : ℝ) : ℂ) * Complex.I]
    let ht : Fin 2 → ℂ := ![Real.sqrt (100 / 9 : ℝ), Real.sqrt (56 / 45 : ℝ)]
    (∀ i : Fin 2, h i ^ 2 = rsAuxSq 2 (2 : ℂ) x xt i) ∧
      (∀ i : Fin 2, ht i ^ 2 = rsAuxNextSq 2 (2 : ℂ) x xt i) ∧
      (∀ i j : Fin 2, xt i - x j + 2 ≠ 0) ∧
      (∀ i j : Fin 2, x i - xt j ≠ 0) ∧
      (rsTemporalMatrix 2 (2 : ℂ) x xt h ht).det ≠
        ((∑ i : Fin 2, ∑ j : Fin 2, Real.log ‖x i - x j + 2‖ -
          ∑ i : Fin 2, ∑ j : Fin 2, Real.log ‖x i - xt j‖ : ℝ) : ℂ) := by
  dsimp only
  obtain ⟨e0, e1, et0, et1⟩ :=
    rsAuxSq_fin_two_formula (2 : ℂ) (![0, 1] : Fin 2 → ℂ) (![3, 6] : Fin 2 → ℂ)
  have hh : ∀ i : Fin 2,
      (![(Real.sqrt (40 / 9 : ℝ) : ℂ), (Real.sqrt (84 / 5 : ℝ) : ℂ) * Complex.I] i) ^ 2 =
        rsAuxSq 2 (2 : ℂ) ![0, 1] ![3, 6] i := by
    intro i
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · rw [e0]; simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    · rw [e1]; simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.I_sq]; norm_num
  have hht : ∀ i : Fin 2,
      (![(Real.sqrt (100 / 9 : ℝ) : ℂ), (Real.sqrt (56 / 45 : ℝ) : ℂ)] i) ^ 2 =
        rsAuxNextSq 2 (2 : ℂ) ![0, 1] ![3, 6] i := by
    intro i
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · rw [et0]; simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    · rw [et1]; simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hden1 : ∀ i j : Fin 2, (![3, 6] : Fin 2 → ℂ) i - ![0, 1] j + 2 ≠ 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num
  have hden2 : ∀ i j : Fin 2, (![0, 1] : Fin 2 → ℂ) i - ![3, 6] j ≠ 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num
  refine ⟨hh, hht, hden1, hden2, ?_⟩
  have hx : ∀ i j : Fin 2, i ≠ j → (![0, 1] : Fin 2 → ℂ) i - ![0, 1] j ≠ 0 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have hxt : ∀ i j : Fin 2, i ≠ j → (![3, 6] : Fin 2 → ℂ) i - ![3, 6] j ≠ 0 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
  have hsq := det_rsTemporalMatrix_sq_eq hh hht hden1 hden2 hx hxt
  have hval : ((-1 : ℂ) ^ 2 *
      (∏ i : Fin 2, ∏ j : Fin 2,
        ((![0, 1] : Fin 2 → ℂ) i - ![0, 1] j + 2) * (![3, 6] i - ![3, 6] j + 2)) /
      ∏ i : Fin 2, ∏ j : Fin 2, ((![0, 1] : Fin 2 → ℂ) i - ![3, 6] j) ^ 2) =
      (-1 / 135 : ℂ) := by
    simp only [Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  rw [hval] at hsq
  intro heq
  rw [heq, ← Complex.ofReal_pow] at hsq
  have hre := congrArg Complex.re hsq
  simp only [Complex.ofReal_re, Complex.div_ofNat_re, Complex.neg_re, Complex.one_re] at hre
  have hsq_nonneg : 0 ≤ (∑ i : Fin 2, ∑ j : Fin 2,
      Real.log ‖(![0, 1] : Fin 2 → ℂ) i - ![0, 1] j + 2‖ -
      ∑ i : Fin 2, ∑ j : Fin 2, Real.log ‖(![0, 1] : Fin 2 → ℂ) i - ![3, 6] j‖) ^ 2 :=
    sq_nonneg _
  linarith

/-- **Counterexample (b) (`main.tex:997, 1001` missing boundary term even with `ln ‖·‖`)**:
For `N = 2`, `λ = 2`, `x = ![0, 1]`, `x̃ = ![3, 6]`, the boundary term `(1/2) ln (5/3) > 0`
is nonzero, so both `Real.log ‖det M_RS‖` (over `ℂ`) and `(1/2) ∑ ln |h_i^2| + (1/2) ∑ ln |h̃_i^2| +
ln |det C|` (over `ℝ`) strictly differ from `∑ ln |x_i - x_j + λ| - ∑ ln |x_i - x̃_j|`. -/
theorem appendixA_log_missing_boundary_false :
    let xR : Fin 2 → ℝ := ![0, 1]
    let xtR : Fin 2 → ℝ := ![3, 6]
    let xC : Fin 2 → ℂ := ![0, 1]
    let xtC : Fin 2 → ℂ := ![3, 6]
    let hC : Fin 2 → ℂ := ![Real.sqrt (40 / 9 : ℝ), (Real.sqrt (84 / 5 : ℝ) : ℂ) * Complex.I]
    let htC : Fin 2 → ℂ := ![Real.sqrt (100 / 9 : ℝ), Real.sqrt (56 / 45 : ℝ)]
    Real.log ‖(rsTemporalMatrix 2 (2 : ℂ) xC xtC hC htC).det‖ ≠
        (∑ i : Fin 2, ∑ j : Fin 2, Real.log ‖xC i - xC j + 2‖ -
          ∑ i : Fin 2, ∑ j : Fin 2, Real.log ‖xC i - xtC j‖) ∧
      ((1 / 2 : ℝ) * ∑ i : Fin 2, Real.log |rsAuxSq 2 (2 : ℝ) xR xtR i| +
          (1 / 2 : ℝ) * ∑ i : Fin 2, Real.log |rsAuxNextSq 2 (2 : ℝ) xR xtR i| +
          Real.log |(Matrix.cauchySubMatrix (fun i ↦ xtR i + 2) xR).det|) ≠
        (∑ i : Fin 2, ∑ j : Fin 2, Real.log |xR i - xR j + 2| -
          ∑ i : Fin 2, ∑ j : Fin 2, Real.log |xR i - xtR j|) := by
  dsimp only
  have hden1R : ∀ i j : Fin 2, (![3, 6] : Fin 2 → ℝ) i - ![0, 1] j + 2 ≠ 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num
  have hden2R : ∀ i j : Fin 2, (![0, 1] : Fin 2 → ℝ) i - ![3, 6] j ≠ 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num
  have hxR : ∀ i j : Fin 2, i ≠ j → (![0, 1] : Fin 2 → ℝ) i - ![0, 1] j ≠ 0 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have hxtR : ∀ i j : Fin 2, i ≠ j → (![3, 6] : Fin 2 → ℝ) i - ![3, 6] j ≠ 0 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
  have hxlamR : ∀ i j : Fin 2, (![0, 1] : Fin 2 → ℝ) i - ![0, 1] j + 2 ≠ 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num
  have hxtlamR : ∀ i j : Fin 2, (![3, 6] : Fin 2 → ℝ) i - ![3, 6] j + 2 ≠ 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num
  have hbdy_ne :
      ((1 / 2 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2, Real.log |![3, 6] i - ![3, 6] j + (2 : ℝ)| -
        (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2,
          Real.log |![0, 1] i - ![0, 1] j + (2 : ℝ)|) ≠ 0 := by
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hnum : (|3 - 3 + (2 : ℝ)| = 2) ∧ (|3 - 6 + (2 : ℝ)| = 1) ∧
        (|6 - 3 + (2 : ℝ)| = 5) ∧ (|6 - 6 + (2 : ℝ)| = 2) ∧
        (|0 - 0 + (2 : ℝ)| = 2) ∧ (|0 - 1 + (2 : ℝ)| = 1) ∧
        (|1 - 0 + (2 : ℝ)| = 3) ∧ (|1 - 1 + (2 : ℝ)| = 2) := by
      norm_num
    rw [hnum.1, hnum.2.1, hnum.2.2.1, hnum.2.2.2.1, hnum.2.2.2.2.1, hnum.2.2.2.2.2.1,
      hnum.2.2.2.2.2.2.1, hnum.2.2.2.2.2.2.2, Real.log_one]
    have hsimp : (1 / 2 : ℝ) * (Real.log 2 + 0 + (Real.log 5 + Real.log 2)) -
        (1 / 2 : ℝ) * (Real.log 2 + 0 + (Real.log 3 + Real.log 2)) =
        (1 / 2 : ℝ) * (Real.log 5 - Real.log 3) := by ring
    rw [hsimp, ← Real.log_div (by norm_num) (by norm_num)]
    have hpos : 0 < (1 / 2 : ℝ) * Real.log (5 / 3) :=
      mul_pos (by norm_num) (Real.log_pos (by norm_num))
    exact hpos.ne'
  have hC := appendixA_literal_det_eq_false
  have hden1C := hC.2.2.1
  have hden2C := hC.2.2.2.1
  have hxC : ∀ i j : Fin 2, i ≠ j → (![0, 1] : Fin 2 → ℂ) i - ![0, 1] j ≠ 0 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have hxtC : ∀ i j : Fin 2, i ≠ j → (![3, 6] : Fin 2 → ℂ) i - ![3, 6] j ≠ 0 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
  have hxlamC : ∀ i j : Fin 2, (![0, 1] : Fin 2 → ℂ) i - ![0, 1] j + 2 ≠ 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num
  have hxtlamC : ∀ i j : Fin 2, (![3, 6] : Fin 2 → ℂ) i - ![3, 6] j + 2 ≠ 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num
  constructor
  · rw [log_norm_det_rsTemporalMatrix_eq_sub_add_boundary hC.1 hC.2.1 hden1C hden2C hxC hxtC
      hxlamC hxtlamC]
    have hnorm_eq_abs : ∀ a b : ℝ, ‖((a : ℂ) - (b : ℂ) + (2 : ℂ))‖ = |a - b + 2| := fun a b ↦ by
      rw [← Complex.ofReal_sub, ← Complex.ofReal_ofNat, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_eq_abs]
    have hbdyC_ne :
        ((1 / 2 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2,
            Real.log ‖(![3, 6] : Fin 2 → ℂ) i - ![3, 6] j + 2‖ -
          (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2,
            Real.log ‖(![0, 1] : Fin 2 → ℂ) i - ![0, 1] j + 2‖) ≠ 0 := by
      have h1 : ∀ i j : Fin 2, ‖(![3, 6] : Fin 2 → ℂ) i - ![3, 6] j + 2‖ =
          |![3, 6] i - ![3, 6] j + (2 : ℝ)| := fun i j ↦ by
        fin_cases i <;> fin_cases j <;> [exact hnorm_eq_abs 3 3; exact hnorm_eq_abs 3 6;
          exact hnorm_eq_abs 6 3; exact hnorm_eq_abs 6 6]
      have h2 : ∀ i j : Fin 2, ‖(![0, 1] : Fin 2 → ℂ) i - ![0, 1] j + 2‖ =
          |![0, 1] i - ![0, 1] j + (2 : ℝ)| := fun i j ↦ by
        fin_cases i <;> fin_cases j <;> [exact hnorm_eq_abs 0 0; exact hnorm_eq_abs 0 1;
          exact hnorm_eq_abs 1 0; exact hnorm_eq_abs 1 1]
      simp_rw [h1, h2]
      exact hbdy_ne
    intro h
    apply hbdyC_ne
    linarith
  · rw [log_abs_cauchySubMatrix_plus_half_log_rsAuxSq_eq hden1R hden2R hxR hxtR hxlamR hxtlamR]
    intro h
    apply hbdy_ne
    linarith

/-- **Counterexamples (c) (line-level typos in Appendix A)**:
1. `main.tex:977, 979` omit the leading minus sign in `h̃_i^2`, flipping
   `rsAuxNextSq 2 2 ![0, 1] ![3, 6] 0` from `100/9` to `-100/9`.
2. `main.tex:986` prints `- ln |x̃_1 - x̃_2 - λ|` instead of `+ ln |x̃_1 - x̃_2 - λ|` inside
   `ln |h̃_1|`, altering the value by `Real.log 5 ≠ 0`.
3. `main.tex:996` intermediate expression `2 ln |λ| - ∑_{i,j} ln |x̃_i - x_j + λ|` omits the
   off-diagonal `x` and `x̃` terms and fails to cancel `∑ ln |x̃_i - x_j + λ|`. -/
theorem appendixA_literal_line_typos_false :
    let x : Fin 2 → ℝ := ![0, 1]
    let xt : Fin 2 → ℝ := ![3, 6]
    let lam : ℝ := 2
    (-rsAuxNextSq 2 lam x xt 0 ≠ rsAuxNextSq 2 lam x xt 0) ∧
    ((1 / 2 : ℝ) * (Real.log |lam| + Real.log |xt 0 - x 0 + lam| + Real.log |xt 0 - x 1 + lam| -
        Real.log |xt 0 - xt 1 - lam| - Real.log |xt 0 - xt 1| -
        Real.log |xt 0 - x 0| - Real.log |xt 0 - x 1|) ≠
      (1 / 2 : ℝ) * Real.log |rsAuxNextSq 2 lam x xt 0|) ∧
    ((2 * Real.log |lam| - ∑ i : Fin 2, ∑ j : Fin 2, Real.log |xt i - x j + lam|) ≠
      ((1 / 2 : ℝ) * ∑ i : Fin 2, Real.log |rsAuxSq 2 lam x xt i| +
        (1 / 2 : ℝ) * ∑ i : Fin 2, Real.log |rsAuxNextSq 2 lam x xt i| +
        Real.log |(Matrix.cauchySubMatrix (fun i ↦ xt i + lam) x).det|)) := by
  dsimp only
  have hden1 : ∀ i j : Fin 2, (![3, 6] : Fin 2 → ℝ) i - ![0, 1] j + 2 ≠ 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num
  have hden2 : ∀ i j : Fin 2, (![0, 1] : Fin 2 → ℝ) i - ![3, 6] j ≠ 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num
  have hx : ∀ i j : Fin 2, i ≠ j → (![0, 1] : Fin 2 → ℝ) i - ![0, 1] j ≠ 0 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have hxt : ∀ i j : Fin 2, i ≠ j → (![3, 6] : Fin 2 → ℝ) i - ![3, 6] j ≠ 0 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
  have hxlam : ∀ i j : Fin 2, (![0, 1] : Fin 2 → ℝ) i - ![0, 1] j + 2 ≠ 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num
  have hxtlam : ∀ i j : Fin 2, (![3, 6] : Fin 2 → ℝ) i - ![3, 6] j + 2 ≠ 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num
  have hrs0 : rsAuxNextSq 2 (2 : ℝ) ![0, 1] ![3, 6] 0 = 100 / 9 := by
    obtain ⟨-, -, et0, -⟩ := rsAuxSq_fin_two_formula (2 : ℝ) ![0, 1] ![3, 6]
    rw [et0]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [hrs0]
    norm_num
  · rw [hrs0]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hvals : (|(2 : ℝ)| = 2) ∧ (|3 - 0 + (2 : ℝ)| = 5) ∧ (|3 - 1 + (2 : ℝ)| = 4) ∧
        (|3 - 6 - (2 : ℝ)| = 5) ∧ (|3 - (6 : ℝ)| = 3) ∧ (|3 - (0 : ℝ)| = 3) ∧
        (|3 - (1 : ℝ)| = 2) ∧ (|(100 / 9 : ℝ)| = 100 / 9) := by norm_num
    rw [hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2.1, hvals.2.2.2.2.1, hvals.2.2.2.2.2.1,
      hvals.2.2.2.2.2.2.1, hvals.2.2.2.2.2.2.2]
    have hlhs : Real.log 2 + Real.log 5 + Real.log 4 - Real.log 5 - Real.log 3 -
        Real.log 3 - Real.log 2 = Real.log (4 / 9) := by
      rw [Real.log_div (by norm_num) (by norm_num)]
      have h9 : Real.log 9 = 2 * Real.log 3 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
        ring
      rw [h9]
      ring
    have hrhs : Real.log (100 / 9 : ℝ) = Real.log (4 / 9) + Real.log 25 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    rw [hlhs, hrhs]
    intro heq
    have hlog25 : Real.log 25 = 0 := by linarith
    have hpos : 0 < Real.log (25 : ℝ) := Real.log_pos (by norm_num)
    linarith
  · rw [log_abs_cauchySubMatrix_plus_half_log_rsAuxSq_eq hden1 hden2 hx hxt hxlam hxtlam]
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hvals : (|(2 : ℝ)| = 2) ∧ (|3 - 0 + (2 : ℝ)| = 5) ∧ (|3 - 1 + (2 : ℝ)| = 4) ∧
        (|6 - 0 + (2 : ℝ)| = 8) ∧ (|6 - 1 + (2 : ℝ)| = 7) ∧
        (|0 - (3 : ℝ)| = 3) ∧ (|0 - (6 : ℝ)| = 6) ∧
        (|1 - (3 : ℝ)| = 2) ∧ (|1 - (6 : ℝ)| = 5) ∧
        (|0 - 0 + (2 : ℝ)| = 2) ∧ (|0 - 1 + (2 : ℝ)| = 1) ∧
        (|1 - 0 + (2 : ℝ)| = 3) ∧ (|1 - 1 + (2 : ℝ)| = 2) ∧
        (|3 - 3 + (2 : ℝ)| = 2) ∧ (|3 - 6 + (2 : ℝ)| = 1) ∧
        (|6 - 3 + (2 : ℝ)| = 5) ∧ (|6 - 6 + (2 : ℝ)| = 2) := by norm_num
    rw [hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2.1, hvals.2.2.2.2.1, hvals.2.2.2.2.2.1,
      hvals.2.2.2.2.2.2.1, hvals.2.2.2.2.2.2.2.1, hvals.2.2.2.2.2.2.2.2.1,
      hvals.2.2.2.2.2.2.2.2.2.1, hvals.2.2.2.2.2.2.2.2.2.2.1,
      hvals.2.2.2.2.2.2.2.2.2.2.2.1, hvals.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hvals.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hvals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hvals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hvals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      Real.log_one]
    have hdiff :
        2 * ((-(Real.log 3 + Real.log 6 + (Real.log 2 + Real.log 5)) +
            (1 / 2 : ℝ) * (Real.log 2 + 0 + (Real.log 3 + Real.log 2)) +
            (1 / 2 : ℝ) * (Real.log 2 + 0 + (Real.log 5 + Real.log 2))) -
          (2 * Real.log 2 - (Real.log 5 + Real.log 4 + (Real.log 8 + Real.log 7)))) =
        Real.log (15680 / 27 : ℝ) := by
      have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
      have h6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
        rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; ring
      have hdecomp : (15680 / 27 : ℝ) = (2 ^ 6 * 5 * 7 ^ 2) / (3 ^ 3) := by norm_num
      have h15680 : Real.log (15680 / 27 : ℝ) =
          6 * Real.log 2 + Real.log 5 + 2 * Real.log 7 - 3 * Real.log 3 := by
        rw [hdecomp, Real.log_div (by norm_num) (by norm_num),
          Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
          Real.log_pow, Real.log_pow, Real.log_pow]
        ring
      rw [h4, h6, h8, h15680]
      ring
    intro heq
    have hzero : Real.log (15680 / 27 : ℝ) = 0 := by linarith
    have hpos : 0 < Real.log (15680 / 27 : ℝ) := Real.log_pos (by norm_num)
    linarith

end CounterexamplesAndErrata

end Papers.arxiv_2305_18168

end
