module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Pestana, David J. Silvester, "Fast
   solution of incompressible flow problems with two-level pressure approximation",
   arXiv:2303.10233, https://arxiv.org/abs/2303.10233, DOI:
   https://doi.org/10.1007/s00211-024-01420-z. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ideal Saddle-Point Preconditioner and Discrete Inf-Sup Generalized Eigenvalue Pencil

This module formalizes two spectral results from Pestana and Silvester,
*Fast solution of incompressible flow problems with two-level pressure approximation*
(`arXiv:2303.10233`), under standard Lean axioms:

1. **Ideal block-diagonal saddle-point preconditioner**: for a symmetric positive definite
   velocity block `A` and discrete divergence matrix `B`, the ideal preconditioner
   `P_ideal = diag(A, B A⁻¹ Bᵀ)` is symmetric positive semidefinite, and positive definite (hence
   invertible) whenever `B` has full row rank. Every generalized eigenvalue `λ` of
   `[[A, Bᵀ], [B, 0]] v = λ P_ideal v` with `P_ideal v ≠ 0` lies in
   `{1, (1 + √5) / 2, (1 - √5) / 2}`. When `Bᵀ k = 0`, `(0, k)` lies in the joint nullspace of
   both matrices. Conversely, `(1 ± √5) / 2` are attained whenever `B ≠ 0`, and `1` is attained
   whenever `ker B ≠ 0` (in particular whenever `card ι_p < card ι_u`).
2. **Singular generalized eigenvalue pencil and discrete inf-sup constant**: for the generalized
   eigenvalue problem `B A⁻¹ Bᵀ v = λ M_Q v`, any common null vector `k` of `Bᵀ` and `M_Q`
   satisfies the pencil equation for every `λ ∈ ℝ`, and shifting any vector by `ζ • k` leaves
   both sides of the pencil, both quadratic forms, and the Rayleigh quotient invariant.
   Projecting orthogonally onto `{k}⊥` preserves all generalized eigenpairs, ensures strict
   positivity `0 < v̄ ⬝ᵥ (M_Q *ᵥ v̄)` on `{k}⊥ \ {0}` when `ker M_Q = span {k}`, and confines every
   generalized eigenvalue outside `span {k}` to the spectral equivalence interval `[γ², Γ²]`.

## Main declarations

- `idealStokesPrecond`, `idealStokesPrecond_def`, `idealStokesPrecond_mulVec_sumElim`
- `idealStokesPrecond_isSymm`, `idealStokesPrecond_posSemidef`,
  `idealStokesPrecond_posDef_of_hasFullRowRank`, `idealStokesPrecond_isUnit_of_hasFullRowRank`
- `idealStokesPrecond_genEigenvalue_mem`, `idealStokesPrecond_inv_mul_eigenvalue_mem`,
  `idealStokesPrecond_eigenvalue_ne_zero`, `idealStokesPrecond_singular_nullVec`
- `idealStokesPrecond_exists_eigenpair_golden`, `idealStokesPrecond_exists_eigenpair_one`,
  `idealStokesPrecond_exists_eigenpair_one_of_card_lt`
- `infSupRayleighQuotient`, `infSupRayleighQuotient_def`, `infSupRayleighQuotient_nonneg`
- `infSupPencil_singular_at_nullVec`, `infSupPencil_shift_invariant`,
  `orthDecomp_infSupPencil`, `posSemidef_dotProduct_mulVec_pos_of_orth_ker`
- `infSupGenEigenvalue_eq_rayleighQuotient`, `infSupGenEigenvalue_nonneg`,
  `infSupGenEigenvalue_mem_Icc_of_spectralEquiv`,
  `infSupGenEigenvalue_mem_Icc_of_not_mem_span`

## Source correspondence

Corresponds to `two_level_pressure.tex` (`arXiv:2303.10233`):
- Section 2 (lines 395--398): `idealStokesPrecond`, `idealStokesPrecond_genEigenvalue_mem`,
  `idealStokesPrecond_inv_mul_eigenvalue_mem`, `idealStokesPrecond_singular_nullVec`,
  `idealStokesPrecond_exists_eigenpair_golden`, `idealStokesPrecond_exists_eigenpair_one`.
- Section 2 and Section 2.4:
  `infSupRayleighQuotient`, `infSupPencil_singular_at_nullVec`, `infSupPencil_shift_invariant`,
  `orthDecomp_infSupPencil`, `infSupGenEigenvalue_mem_Icc_of_spectralEquiv`,
  `infSupGenEigenvalue_mem_Icc_of_not_mem_span`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_10233

open Matrix

/-! ### Private Matrix-Quadratic Helpers -/

section Helpers

variable {ι : Type*} [Fintype ι]

/-- Over `ℝ`, a symmetric matrix `M` satisfies `x ⬝ᵥ (M *ᵥ y) = (M *ᵥ x) ⬝ᵥ y`. -/
private lemma isSymm_dotProduct_mulVec {M : Matrix ι ι ℝ} (hM : M.IsSymm) (x y : ι → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = (M *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq]

/-- Over `ℝ`, a real vector satisfies `v ⬝ᵥ v = 0 ↔ v = 0`. -/
private lemma dotProduct_self_eq_zero_iff (v : ι → ℝ) : v ⬝ᵥ v = 0 ↔ v = 0 := by
  simpa only [star_trivial] using (dotProduct_star_self_eq_zero (v := v))

/-- Over `ℝ`, a nonzero vector has strictly positive self-dot product. -/
private lemma dotProduct_self_pos_of_ne_zero {v : ι → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  have hge : 0 ≤ v ⬝ᵥ v := by
    simpa only [star_trivial] using (dotProduct_star_self_nonneg (v := v))
  exact lt_of_le_of_ne hge (Ne.symm (mt (dotProduct_self_eq_zero_iff v).mp hv))

/-- Over `ℝ`, a positive-semidefinite matrix `M` satisfies `M *ᵥ v = 0` whenever
`v ⬝ᵥ (M *ᵥ v) = 0`. -/
private lemma posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) {v : ι → ℝ} (hv : v ⬝ᵥ (M *ᵥ v) = 0) : M *ᵥ v = 0 := by
  set w : ι → ℝ := M *ᵥ v
  have hMsym : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
  have hquad : ∀ t : ℝ, 0 ≤ 2 * t * (w ⬝ᵥ w) + t ^ 2 * (w ⬝ᵥ (M *ᵥ w)) := by
    intro t
    have h0 : 0 ≤ (v + t • w) ⬝ᵥ (M *ᵥ (v + t • w)) := by
      simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg (v + t • w)
    have hvw : v ⬝ᵥ (M *ᵥ w) = w ⬝ᵥ w := by
      rw [isSymm_dotProduct_mulVec hMsym]
    have hvw2 : w ⬝ᵥ (M *ᵥ v) = w ⬝ᵥ w := rfl
    have hexp : (v + t • w) ⬝ᵥ (M *ᵥ (v + t • w)) =
        v ⬝ᵥ (M *ᵥ v) + 2 * t * (w ⬝ᵥ w) + t ^ 2 * (w ⬝ᵥ (M *ᵥ w)) := by
      simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, hvw, hvw2]
      ring
    linarith
  have hw_nonneg : 0 ≤ w ⬝ᵥ (M *ᵥ w) := by
    simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg w
  have hww_nonneg : 0 ≤ w ⬝ᵥ w := by
    simpa only [star_trivial] using (dotProduct_star_self_nonneg (v := w))
  have hww_zero : w ⬝ᵥ w = 0 := by
    by_contra hne
    have hpos : 0 < w ⬝ᵥ w := lt_of_le_of_ne hww_nonneg (Ne.symm hne)
    set t : ℝ := -(w ⬝ᵥ w) / (1 + w ⬝ᵥ (M *ᵥ w))
    have hden : 0 < 1 + w ⬝ᵥ (M *ᵥ w) := by linarith
    have ht_neg : t < 0 := div_neg_of_neg_of_pos (by linarith) hden
    have hbound : 2 * t * (w ⬝ᵥ w) + t ^ 2 * (w ⬝ᵥ (M *ᵥ w)) < 0 := by
      have h1 : t * (w ⬝ᵥ (M *ᵥ w)) > -(w ⬝ᵥ w) := by
        have hmul : (w ⬝ᵥ w) * (w ⬝ᵥ (M *ᵥ w)) < (w ⬝ᵥ w) * (1 + w ⬝ᵥ (M *ᵥ w)) := by nlinarith
        have : -(w ⬝ᵥ w) * (w ⬝ᵥ (M *ᵥ w)) / (1 + w ⬝ᵥ (M *ᵥ w)) > -(w ⬝ᵥ w) := by
          rw [gt_iff_lt, lt_div_iff₀ hden]
          linarith
        simpa only [t, div_mul_eq_mul_div] using this
      have h2 : 2 * (w ⬝ᵥ w) + t * (w ⬝ᵥ (M *ᵥ w)) > 0 := by linarith
      have hfac : 2 * t * (w ⬝ᵥ w) + t ^ 2 * (w ⬝ᵥ (M *ᵥ w)) =
          t * (2 * (w ⬝ᵥ w) + t * (w ⬝ᵥ (M *ᵥ w))) := by ring
      rw [hfac]
      exact mul_neg_of_neg_of_pos ht_neg h2
    linarith [hquad t]
  exact (dotProduct_self_eq_zero_iff w).mp hww_zero

/-- The first Schur complement `B * A⁻¹ * Bᵀ` is symmetric whenever `A` is symmetric. -/
private lemma schurComplement1_isSymm {ι_u ι_p : Type*} [Fintype ι_u] [DecidableEq ι_u]
    {A : Matrix ι_u ι_u ℝ} (hA : A.IsSymm) (B : Matrix ι_p ι_u ℝ) :
    (Matrix.schurComplement1 A B).IsSymm := by
  rw [Matrix.schurComplement1_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hA.eq, Matrix.mul_assoc]

/-- The first Schur complement `B * A⁻¹ * Bᵀ` is positive semidefinite whenever `A` is positive
definite. -/
private lemma schurComplement1_posSemidef {ι_u ι_p : Type*} [Fintype ι_u] [Finite ι_p]
    [DecidableEq ι_u] {A : Matrix ι_u ι_u ℝ} (hA : A.PosDef) (B : Matrix ι_p ι_u ℝ) :
    (Matrix.schurComplement1 A B).PosSemidef := by
  rw [Matrix.schurComplement1_def]
  have h := hA.inv.posSemidef.conjTranspose_mul_mul_same Bᵀ
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using h

/-- If `A` is positive definite and `(B * A⁻¹ * Bᵀ) *ᵥ p = 0`, then `Bᵀ *ᵥ p = 0`. -/
private lemma transpose_mulVec_eq_zero_of_schurComplement1_mulVec_eq_zero
    {ι_u ι_p : Type*} [Fintype ι_u] [Fintype ι_p] [DecidableEq ι_u]
    {A : Matrix ι_u ι_u ℝ} (hA : A.PosDef) {B : Matrix ι_p ι_u ℝ} {p : ι_p → ℝ}
    (hp : Matrix.schurComplement1 A B *ᵥ p = 0) : Bᵀ *ᵥ p = 0 := by
  by_contra hne
  have hpos : 0 < (Bᵀ *ᵥ p) ⬝ᵥ (A⁻¹ *ᵥ (Bᵀ *ᵥ p)) := by
    simpa only [star_trivial] using hA.inv.dotProduct_mulVec_pos hne
  have hzero : (Bᵀ *ᵥ p) ⬝ᵥ (A⁻¹ *ᵥ (Bᵀ *ᵥ p)) = 0 := by
    calc (Bᵀ *ᵥ p) ⬝ᵥ (A⁻¹ *ᵥ (Bᵀ *ᵥ p))
        = (p ᵥ* B) ⬝ᵥ (A⁻¹ *ᵥ (Bᵀ *ᵥ p)) := by rw [mulVec_transpose]
      _ = p ⬝ᵥ (B *ᵥ (A⁻¹ *ᵥ (Bᵀ *ᵥ p))) := by rw [← dotProduct_mulVec]
      _ = p ⬝ᵥ (Matrix.schurComplement1 A B *ᵥ p) := by
          rw [Matrix.schurComplement1_def, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
      _ = 0 := by rw [hp, dotProduct_zero]
  linarith

/-- Any root of `lam ^ 2 - lam - 1 = 0` equals `(1 + √5) / 2` or `(1 - √5) / 2`. -/
private lemma eq_golden_of_sq_sub_sub_one {lam : ℝ} (h : lam ^ 2 - lam - 1 = 0) :
    lam = (1 + Real.sqrt 5) / 2 ∨ lam = (1 - Real.sqrt 5) / 2 := by
  have hsq : (2 * lam - 1) ^ 2 = (Real.sqrt 5) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · left; linarith
  · right; linarith

end Helpers

/-! ### 1. Ideal Saddle-Point Preconditioner and Eigenvalues -/

section IdealPreconditioner

variable {ι_u ι_p : Type*} [Fintype ι_u] [DecidableEq ι_u]

/-- Ideal block-diagonal preconditioner `diag(A, B * A⁻¹ * Bᵀ)` for a symmetric Stokes
saddle-point matrix `[[A, Bᵀ], [B, 0]]`. -/
noncomputable def idealStokesPrecond (A : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ) :
    Matrix (ι_u ⊕ ι_p) (ι_u ⊕ ι_p) ℝ :=
  Matrix.fromBlocks A 0 0 (Matrix.schurComplement1 A B)

/-- Definitional unfolding of `idealStokesPrecond`. -/
theorem idealStokesPrecond_def (A : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ) :
    idealStokesPrecond A B = Matrix.fromBlocks A 0 0 (Matrix.schurComplement1 A B) := by
  rfl

/-- Top-left block entry of `idealStokesPrecond`. -/
@[simp]
theorem idealStokesPrecond_apply_inl_inl (A : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ)
    (i j : ι_u) : idealStokesPrecond A B (Sum.inl i) (Sum.inl j) = A i j := by
  rfl

/-- Top-right block entry of `idealStokesPrecond`. -/
@[simp]
theorem idealStokesPrecond_apply_inl_inr (A : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ)
    (i : ι_u) (j : ι_p) : idealStokesPrecond A B (Sum.inl i) (Sum.inr j) = 0 := by
  rfl

/-- Bottom-left block entry of `idealStokesPrecond`. -/
@[simp]
theorem idealStokesPrecond_apply_inr_inl (A : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ)
    (i : ι_p) (j : ι_u) : idealStokesPrecond A B (Sum.inr i) (Sum.inl j) = 0 := by
  rfl

/-- Bottom-right block entry of `idealStokesPrecond`. -/
@[simp]
theorem idealStokesPrecond_apply_inr_inr (A : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ)
    (i j : ι_p) :
    idealStokesPrecond A B (Sum.inr i) (Sum.inr j) = Matrix.schurComplement1 A B i j := by
  rfl

/-- Action of `idealStokesPrecond` on a block vector `Sum.elim u p`. -/
@[simp]
theorem idealStokesPrecond_mulVec_sumElim [Fintype ι_p] (A : Matrix ι_u ι_u ℝ)
    (B : Matrix ι_p ι_u ℝ) (u : ι_u → ℝ) (p : ι_p → ℝ) :
    idealStokesPrecond A B *ᵥ Sum.elim u p =
      Sum.elim (A *ᵥ u) (Matrix.schurComplement1 A B *ᵥ p) := by
  rw [idealStokesPrecond_def, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    zero_mulVec, zero_mulVec, add_zero, zero_add]

/-- The ideal saddle-point preconditioner is symmetric whenever `A` is symmetric. -/
theorem idealStokesPrecond_isSymm {A : Matrix ι_u ι_u ℝ} (hA : A.IsSymm)
    (B : Matrix ι_p ι_u ℝ) : (idealStokesPrecond A B).IsSymm := by
  rw [idealStokesPrecond_def, Matrix.IsSymm, fromBlocks_transpose, hA.eq,
    (schurComplement1_isSymm hA B).eq]
  simp only [transpose_zero]

/-- The ideal saddle-point preconditioner is positive semidefinite whenever `A` is positive
definite. -/
theorem idealStokesPrecond_posSemidef [Finite ι_p] {A : Matrix ι_u ι_u ℝ} (hA : A.PosDef)
    (B : Matrix ι_p ι_u ℝ) : (idealStokesPrecond A B).PosSemidef := by
  have := Fintype.ofFinite ι_p
  have hAsym : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hS : (Matrix.schurComplement1 A B).PosSemidef := schurComplement1_posSemidef hA B
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (idealStokesPrecond_isSymm hAsym B), fun x ↦ ?_⟩
  set u : ι_u → ℝ := x ∘ Sum.inl
  set p : ι_p → ℝ := x ∘ Sum.inr
  have hx : x = Sum.elim u p := by
    ext (i | j) <;> rfl
  rw [hx, idealStokesPrecond_mulVec_sumElim]
  have hdot : star (Sum.elim u p) ⬝ᵥ
      Sum.elim (A *ᵥ u) (Matrix.schurComplement1 A B *ᵥ p) =
      u ⬝ᵥ (A *ᵥ u) + p ⬝ᵥ (Matrix.schurComplement1 A B *ᵥ p) := by
    simp only [star_trivial, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [hdot]
  have hu : 0 ≤ u ⬝ᵥ (A *ᵥ u) := by
    simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg u
  have hp : 0 ≤ p ⬝ᵥ (Matrix.schurComplement1 A B *ᵥ p) := by
    simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg p
  linarith

/-- The ideal saddle-point preconditioner is positive definite whenever `A` is positive definite
and `B` has full row rank. -/
theorem idealStokesPrecond_posDef_of_hasFullRowRank [Finite ι_p] {A : Matrix ι_u ι_u ℝ}
    {B : Matrix ι_p ι_u ℝ} (hA : A.PosDef) (hB : B.HasFullRowRank) :
    (idealStokesPrecond A B).PosDef := by
  have := Fintype.ofFinite ι_p
  have hAsym : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hS : (Matrix.schurComplement1 A B).PosDef := hA.posDef_schurComplement1 hB
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (idealStokesPrecond_isSymm hAsym B), fun x hx0 ↦ ?_⟩
  set u : ι_u → ℝ := x ∘ Sum.inl
  set p : ι_p → ℝ := x ∘ Sum.inr
  have hx : x = Sum.elim u p := by
    ext (i | j) <;> rfl
  rw [hx, idealStokesPrecond_mulVec_sumElim]
  have hdot : star (Sum.elim u p) ⬝ᵥ
      Sum.elim (A *ᵥ u) (Matrix.schurComplement1 A B *ᵥ p) =
      u ⬝ᵥ (A *ᵥ u) + p ⬝ᵥ (Matrix.schurComplement1 A B *ᵥ p) := by
    simp only [star_trivial, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [hdot]
  have hu_nn : 0 ≤ u ⬝ᵥ (A *ᵥ u) := by
    simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg u
  have hp_nn : 0 ≤ p ⬝ᵥ (Matrix.schurComplement1 A B *ᵥ p) := by
    simpa only [star_trivial] using hS.posSemidef.dotProduct_mulVec_nonneg p
  by_cases hu : u = 0
  · have hp : p ≠ 0 := by
      intro hp0
      apply hx0
      rw [hx, hu, hp0]
      ext (i | j) <;> rfl
    have hp_pos : 0 < p ⬝ᵥ (Matrix.schurComplement1 A B *ᵥ p) := by
      simpa only [star_trivial] using hS.dotProduct_mulVec_pos hp
    linarith
  · have hu_pos : 0 < u ⬝ᵥ (A *ᵥ u) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_pos hu
    linarith

/-- The ideal saddle-point preconditioner is invertible whenever `A` is positive definite and `B`
has full row rank. -/
theorem idealStokesPrecond_isUnit_of_hasFullRowRank [Fintype ι_p] [DecidableEq ι_p]
    {A : Matrix ι_u ι_u ℝ} {B : Matrix ι_p ι_u ℝ} (hA : A.PosDef) (hB : B.HasFullRowRank) :
    IsUnit (idealStokesPrecond A B) :=
  (idealStokesPrecond_posDef_of_hasFullRowRank hA hB).isUnit

/-- Every generalized eigenvalue of the symmetric saddle-point matrix relative to the ideal
preconditioner, associated with a vector not in the nullspace of `idealStokesPrecond A B`, lies in
`{1, (1 + √5) / 2, (1 - √5) / 2}`. -/
theorem idealStokesPrecond_genEigenvalue_mem [Fintype ι_p] {A : Matrix ι_u ι_u ℝ}
    {B : Matrix ι_p ι_u ℝ} (hA : A.PosDef) {lam : ℝ} {u : ι_u → ℝ} {p : ι_p → ℝ}
    (heig : Matrix.fromBlocks A Bᵀ B 0 *ᵥ Sum.elim u p =
      lam • (idealStokesPrecond A B *ᵥ Sum.elim u p))
    (hns : idealStokesPrecond A B *ᵥ Sum.elim u p ≠ 0) :
    lam = 1 ∨ lam = (1 + Real.sqrt 5) / 2 ∨ lam = (1 - Real.sqrt 5) / 2 := by
  by_cases h1 : lam = 1
  · exact Or.inl h1
  right
  rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero,
    idealStokesPrecond_mulVec_sumElim] at heig
  have heq1 : A *ᵥ u + Bᵀ *ᵥ p = lam • (A *ᵥ u) := by
    ext i
    have hi := congrFun heig (Sum.inl i)
    simpa only [Pi.smul_apply, Sum.elim_inl] using hi
  have heq2 : B *ᵥ u = lam • (Matrix.schurComplement1 A B *ᵥ p) := by
    ext j
    have hj := congrFun heig (Sum.inr j)
    simpa only [Pi.smul_apply, Sum.elim_inr] using hj
  have hBt : Bᵀ *ᵥ p = (lam - 1) • (A *ᵥ u) := by
    rw [sub_smul, one_smul]
    exact eq_sub_of_add_eq' heq1
  have hAinv : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA.isUnit)
  have hu_eq : u = (lam - 1)⁻¹ • (A⁻¹ *ᵥ (Bᵀ *ᵥ p)) := by
    have hmul : A⁻¹ *ᵥ (Bᵀ *ᵥ p) = (lam - 1) • u := by
      rw [hBt, mulVec_smul, mulVec_mulVec, hAinv, one_mulVec]
    rw [hmul, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr h1), one_smul]
  have hS_ne : Matrix.schurComplement1 A B *ᵥ p ≠ 0 := by
    intro hSp
    have hBtp : Bᵀ *ᵥ p = 0 :=
      transpose_mulVec_eq_zero_of_schurComplement1_mulVec_eq_zero hA hSp
    have hu0 : u = 0 := by rw [hu_eq, hBtp, mulVec_zero, smul_zero]
    apply hns
    rw [idealStokesPrecond_mulVec_sumElim, hu0, mulVec_zero, hSp]
    ext (i | j) <;> rfl
  have hSchur_eq : (lam - 1)⁻¹ • (Matrix.schurComplement1 A B *ᵥ p) =
      lam • (Matrix.schurComplement1 A B *ᵥ p) := by
    have hBu : B *ᵥ u = (lam - 1)⁻¹ • (Matrix.schurComplement1 A B *ᵥ p) := by
      rw [hu_eq, mulVec_smul, Matrix.schurComplement1_def, mulVec_mulVec, mulVec_mulVec,
        Matrix.mul_assoc]
    rw [← hBu, heq2]
  have hcoeff : ((lam - 1)⁻¹ - lam) • (Matrix.schurComplement1 A B *ᵥ p) = 0 := by
    rw [sub_smul, hSchur_eq, sub_self]
  have hscalar : (lam - 1)⁻¹ - lam = 0 := (smul_eq_zero.mp hcoeff).resolve_right hS_ne
  have hquad : lam ^ 2 - lam - 1 = 0 := by
    have hinv : (lam - 1)⁻¹ = lam := sub_eq_zero.mp hscalar
    have hmul := congrArg (· * (lam - 1)) hinv
    rw [inv_mul_cancel₀ (sub_ne_zero.mpr h1)] at hmul
    linarith
  exact eq_golden_of_sq_sub_sub_one hquad

/-- Every eigenvalue of the ideally preconditioned saddle-point matrix
`(idealStokesPrecond A B)⁻¹ * [[A, Bᵀ], [B, 0]]` lies in `{1, (1 + √5) / 2, (1 - √5) / 2}` when
`A` is positive definite and `B` has full row rank. -/
theorem idealStokesPrecond_inv_mul_eigenvalue_mem [Fintype ι_p] [DecidableEq ι_p]
    {A : Matrix ι_u ι_u ℝ} {B : Matrix ι_p ι_u ℝ} (hA : A.PosDef) (hB : B.HasFullRowRank)
    {lam : ℝ} {v : ι_u ⊕ ι_p → ℝ} (hv : v ≠ 0)
    (heig : ((idealStokesPrecond A B)⁻¹ * Matrix.fromBlocks A Bᵀ B 0) *ᵥ v = lam • v) :
    lam = 1 ∨ lam = (1 + Real.sqrt 5) / 2 ∨ lam = (1 - Real.sqrt 5) / 2 := by
  set P := idealStokesPrecond A B
  have hPu : IsUnit P := idealStokesPrecond_isUnit_of_hasFullRowRank hA hB
  have hPPinv : P * P⁻¹ = 1 :=
    Matrix.mul_nonsing_inv P (P.isUnit_iff_isUnit_det.mp hPu)
  have hPinvP : P⁻¹ * P = 1 :=
    Matrix.nonsing_inv_mul P (P.isUnit_iff_isUnit_det.mp hPu)
  have hgen : Matrix.fromBlocks A Bᵀ B 0 *ᵥ v = lam • (P *ᵥ v) := by
    have h := congrArg (P *ᵥ ·) heig
    rw [mulVec_mulVec, ← Matrix.mul_assoc, hPPinv, Matrix.one_mul, mulVec_smul] at h
    exact h
  have hPv : P *ᵥ v ≠ 0 := by
    intro h0
    apply hv
    have h := congrArg (P⁻¹ *ᵥ ·) h0
    rw [mulVec_mulVec, hPinvP, one_mulVec, mulVec_zero] at h
    exact h
  set u : ι_u → ℝ := v ∘ Sum.inl
  set p : ι_p → ℝ := v ∘ Sum.inr
  have hv_eq : v = Sum.elim u p := by
    ext (i | j) <;> rfl
  rw [hv_eq] at hgen hPv
  exact idealStokesPrecond_genEigenvalue_mem hA hgen hPv

/-- None of the three nonzero ideal-preconditioner eigenvalues equals `0`. -/
theorem idealStokesPrecond_eigenvalue_ne_zero {lam : ℝ}
    (hlam : lam = 1 ∨ lam = (1 + Real.sqrt 5) / 2 ∨ lam = (1 - Real.sqrt 5) / 2) :
    lam ≠ 0 := by
  have hsqrt : Real.sqrt 5 ≠ 1 := by
    intro h
    have hsq := congrArg (· ^ 2) h
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)] at hsq
    norm_num at hsq
  have hsqrt_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  rcases hlam with rfl | rfl | rfl
  · norm_num
  · linarith
  · intro h
    apply hsqrt
    linarith

/-- Any null vector `k` of `Bᵀ` induces a common null vector `Sum.elim 0 k` of both the symmetric
saddle-point matrix and the ideal preconditioner. -/
theorem idealStokesPrecond_singular_nullVec [Fintype ι_p] (A : Matrix ι_u ι_u ℝ)
    {B : Matrix ι_p ι_u ℝ} {k : ι_p → ℝ} (hk : Bᵀ *ᵥ k = 0) :
    Matrix.fromBlocks A Bᵀ B 0 *ᵥ Sum.elim 0 k = 0 ∧
      idealStokesPrecond A B *ᵥ Sum.elim 0 k = 0 := by
  have hSk : Matrix.schurComplement1 A B *ᵥ k = 0 := by
    rw [Matrix.schurComplement1_def, ← mulVec_mulVec, ← mulVec_mulVec, hk, mulVec_zero, mulVec_zero]
  constructor
  · rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, hk, add_zero,
      mulVec_zero, zero_mulVec, add_zero]
    ext (i | j) <;> rfl
  · rw [idealStokesPrecond_mulVec_sumElim, mulVec_zero, hSk]
    ext (i | j) <;> rfl

/-- Whenever `B ≠ 0` and `A` is positive definite, both golden-ratio eigenvalues
`(1 + √5) / 2` and `(1 - √5) / 2` are attained by generalized eigenpairs with
`idealStokesPrecond A B *ᵥ Sum.elim u p ≠ 0`. -/
theorem idealStokesPrecond_exists_eigenpair_golden [Fintype ι_p] {A : Matrix ι_u ι_u ℝ}
    {B : Matrix ι_p ι_u ℝ} (hA : A.PosDef) (hB : B ≠ 0) {lam : ℝ}
    (hlam : lam = (1 + Real.sqrt 5) / 2 ∨ lam = (1 - Real.sqrt 5) / 2) :
    ∃ (u : ι_u → ℝ) (p : ι_p → ℝ),
      Matrix.fromBlocks A Bᵀ B 0 *ᵥ Sum.elim u p =
        lam • (idealStokesPrecond A B *ᵥ Sum.elim u p) ∧
      idealStokesPrecond A B *ᵥ Sum.elim u p ≠ 0 := by
  classical
  have hex : ∃ (i : ι_p) (j : ι_u), B i j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hB
    ext i j
    exact hall i j
  obtain ⟨i, j, hij⟩ := hex
  set p : ι_p → ℝ := Pi.single i (1 : ℝ)
  have hBtp : Bᵀ *ᵥ p ≠ 0 := by
    intro h0
    have hj := congrFun h0 j
    simp only [p, mulVec_single_one, Pi.zero_apply] at hj
    exact hij hj
  have hquad : lam ^ 2 = lam + 1 := by
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    rcases hlam with rfl | rfl <;> nlinarith
  have hlam_ne : lam ≠ 0 := idealStokesPrecond_eigenvalue_ne_zero (Or.inr hlam)
  have hAAinv : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA.isUnit)
  set u : ι_u → ℝ := lam • (A⁻¹ *ᵥ (Bᵀ *ᵥ p))
  have hAu : A *ᵥ u = lam • (Bᵀ *ᵥ p) := by
    rw [show u = lam • (A⁻¹ *ᵥ (Bᵀ *ᵥ p)) from rfl, mulVec_smul, mulVec_mulVec, hAAinv,
      one_mulVec]
  have hBu : B *ᵥ u = lam • (Matrix.schurComplement1 A B *ᵥ p) := by
    rw [show u = lam • (A⁻¹ *ᵥ (Bᵀ *ᵥ p)) from rfl, mulVec_smul, Matrix.schurComplement1_def,
      mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  refine ⟨u, p, ?_, ?_⟩
  · rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero,
      idealStokesPrecond_mulVec_sumElim, hAu, hBu]
    ext (i' | j')
    · simp only [Sum.elim_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc lam * (Bᵀ *ᵥ p) i' + (Bᵀ *ᵥ p) i'
          = (lam + 1) * (Bᵀ *ᵥ p) i' := by ring
        _ = lam ^ 2 * (Bᵀ *ᵥ p) i' := by rw [hquad]
        _ = lam * (lam * (Bᵀ *ᵥ p) i') := by ring
    · simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
  · intro h0
    have hAu0 : A *ᵥ u = 0 := by
      ext i'
      have hi' := congrFun h0 (Sum.inl i')
      simpa only [idealStokesPrecond_mulVec_sumElim, Sum.elim_inl, Pi.zero_apply] using hi'
    rw [hAu] at hAu0
    exact hBtp ((smul_eq_zero.mp hAu0).resolve_left hlam_ne)

/-- Whenever `B` has a nonzero null vector `u`, the eigenvalue `1` is attained by a generalized
eigenpair `(u, 0)` with `idealStokesPrecond A B *ᵥ Sum.elim u 0 ≠ 0`. -/
theorem idealStokesPrecond_exists_eigenpair_one [Fintype ι_p] {A : Matrix ι_u ι_u ℝ}
    {B : Matrix ι_p ι_u ℝ} (hA : A.PosDef) {u : ι_u → ℝ} (hu : u ≠ 0) (hBu : B *ᵥ u = 0) :
    Matrix.fromBlocks A Bᵀ B 0 *ᵥ Sum.elim u 0 =
      (1 : ℝ) • (idealStokesPrecond A B *ᵥ Sum.elim u 0) ∧
      idealStokesPrecond A B *ᵥ Sum.elim u 0 ≠ 0 := by
  constructor
  · rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      idealStokesPrecond_mulVec_sumElim]
    simp only [mulVec_zero, add_zero, hBu, one_smul]
  · intro h0
    have hAu : A *ᵥ u = 0 := by
      ext i
      have hi := congrFun h0 (Sum.inl i)
      simpa only [idealStokesPrecond_mulVec_sumElim, Sum.elim_inl, Pi.zero_apply] using hi
    have hpos : 0 < u ⬝ᵥ (A *ᵥ u) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_pos hu
    rw [hAu, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos

/-- Whenever there are strictly fewer pressure degrees of freedom than velocity degrees of freedom,
the eigenvalue `1` of the ideally preconditioned saddle-point system is attained. -/
theorem idealStokesPrecond_exists_eigenpair_one_of_card_lt [Fintype ι_p]
    {A : Matrix ι_u ι_u ℝ} {B : Matrix ι_p ι_u ℝ} (hA : A.PosDef)
    (hcard : Fintype.card ι_p < Fintype.card ι_u) :
    ∃ (u : ι_u → ℝ) (p : ι_p → ℝ),
      Matrix.fromBlocks A Bᵀ B 0 *ᵥ Sum.elim u p =
        (1 : ℝ) • (idealStokesPrecond A B *ᵥ Sum.elim u p) ∧
      idealStokesPrecond A B *ᵥ Sum.elim u p ≠ 0 := by
  have hker_ne : LinearMap.ker B.mulVecLin ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective B.mulVecLin := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_pi] at hle
    omega
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  exact ⟨u, 0, idealStokesPrecond_exists_eigenpair_one hA hu_ne hu_mem⟩

end IdealPreconditioner

/-! ### 2. Singular Generalized Eigenvalue Pencil and Discrete Inf-Sup Constant -/

section InfSupPencil

variable {ι_u ι_p : Type*} [Fintype ι_u] [Fintype ι_p] [DecidableEq ι_u]

/-- Rayleigh quotient `(qᵀ (B A⁻¹ Bᵀ) q) / (qᵀ M_Q q)` characterizing the discrete inf-sup
constant and spectral equivalence between the pressure Schur complement and the pressure mass
matrix. -/
noncomputable def infSupRayleighQuotient (A : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ)
    (M_Q : Matrix ι_p ι_p ℝ) (q : ι_p → ℝ) : ℝ :=
  (q ⬝ᵥ (Matrix.schurComplement1 A B *ᵥ q)) / (q ⬝ᵥ (M_Q *ᵥ q))

/-- Definitional unfolding of `infSupRayleighQuotient`. -/
theorem infSupRayleighQuotient_def (A : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ)
    (M_Q : Matrix ι_p ι_p ℝ) (q : ι_p → ℝ) :
    infSupRayleighQuotient A B M_Q q =
      (q ⬝ᵥ (Matrix.schurComplement1 A B *ᵥ q)) / (q ⬝ᵥ (M_Q *ᵥ q)) := by
  rfl

/-- Evaluating `infSupRayleighQuotient` at the zero vector yields `0`. -/
@[simp]
theorem infSupRayleighQuotient_zero (A : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ)
    (M_Q : Matrix ι_p ι_p ℝ) : infSupRayleighQuotient A B M_Q 0 = 0 := by
  simp only [infSupRayleighQuotient_def, mulVec_zero, dotProduct_zero, div_zero]

/-- The inf-sup Rayleigh quotient is nonnegative whenever `A` is positive definite and `M_Q` is
positive semidefinite. -/
theorem infSupRayleighQuotient_nonneg {A : Matrix ι_u ι_u ℝ} {B : Matrix ι_p ι_u ℝ}
    {M_Q : Matrix ι_p ι_p ℝ} (hA : A.PosDef) (hM : M_Q.PosSemidef) (q : ι_p → ℝ) :
    0 ≤ infSupRayleighQuotient A B M_Q q := by
  rw [infSupRayleighQuotient_def]
  have hnum : 0 ≤ q ⬝ᵥ (Matrix.schurComplement1 A B *ᵥ q) := by
    simpa only [star_trivial] using (schurComplement1_posSemidef hA B).dotProduct_mulVec_nonneg q
  have hden : 0 ≤ q ⬝ᵥ (M_Q *ᵥ q) := by
    simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg q
  exact div_nonneg hnum hden

/-- A common null vector `k` of `Bᵀ` and `M_Q` makes the generalized eigenvalue pencil
`(B A⁻¹ Bᵀ, M_Q)` singular: every real scalar `λ` satisfies the pencil equation at `k`. -/
theorem infSupPencil_singular_at_nullVec (A : Matrix ι_u ι_u ℝ) {B : Matrix ι_p ι_u ℝ}
    {M_Q : Matrix ι_p ι_p ℝ} {k : ι_p → ℝ} (hB : Bᵀ *ᵥ k = 0) (hM : M_Q *ᵥ k = 0) (lam : ℝ) :
    Matrix.schurComplement1 A B *ᵥ k = lam • (M_Q *ᵥ k) := by
  rw [Matrix.schurComplement1_def, ← mulVec_mulVec, ← mulVec_mulVec, hB, mulVec_zero,
    mulVec_zero, hM, smul_zero]

/-- Adding any scalar multiple `ζ • k` of a common null vector `k` of `Bᵀ` and `M_Q` leaves both
matrix-vector products, both quadratic forms, and the inf-sup Rayleigh quotient invariant. -/
theorem infSupPencil_shift_invariant {A : Matrix ι_u ι_u ℝ} {B : Matrix ι_p ι_u ℝ}
    {M_Q : Matrix ι_p ι_p ℝ} {k : ι_p → ℝ} (hA : A.IsSymm) (hB : Bᵀ *ᵥ k = 0)
    (hMsym : M_Q.IsSymm) (hM : M_Q *ᵥ k = 0) (v : ι_p → ℝ) (ζ : ℝ) :
    Matrix.schurComplement1 A B *ᵥ (v + ζ • k) = Matrix.schurComplement1 A B *ᵥ v ∧
      M_Q *ᵥ (v + ζ • k) = M_Q *ᵥ v ∧
      (v + ζ • k) ⬝ᵥ (Matrix.schurComplement1 A B *ᵥ (v + ζ • k)) =
        v ⬝ᵥ (Matrix.schurComplement1 A B *ᵥ v) ∧
      (v + ζ • k) ⬝ᵥ (M_Q *ᵥ (v + ζ • k)) = v ⬝ᵥ (M_Q *ᵥ v) ∧
      infSupRayleighQuotient A B M_Q (v + ζ • k) = infSupRayleighQuotient A B M_Q v := by
  have hSk : Matrix.schurComplement1 A B *ᵥ k = 0 := by
    rw [Matrix.schurComplement1_def, ← mulVec_mulVec, ← mulVec_mulVec, hB, mulVec_zero, mulVec_zero]
  have hS_mv : Matrix.schurComplement1 A B *ᵥ (v + ζ • k) = Matrix.schurComplement1 A B *ᵥ v := by
    rw [mulVec_add, mulVec_smul, hSk, smul_zero, add_zero]
  have hM_mv : M_Q *ᵥ (v + ζ • k) = M_Q *ᵥ v := by
    rw [mulVec_add, mulVec_smul, hM, smul_zero, add_zero]
  have hkSv : k ⬝ᵥ (Matrix.schurComplement1 A B *ᵥ v) = 0 := by
    rw [isSymm_dotProduct_mulVec (schurComplement1_isSymm hA B), hSk, zero_dotProduct]
  have hkMv : k ⬝ᵥ (M_Q *ᵥ v) = 0 := by
    rw [isSymm_dotProduct_mulVec hMsym, hM, zero_dotProduct]
  have hS_qf : (v + ζ • k) ⬝ᵥ (Matrix.schurComplement1 A B *ᵥ (v + ζ • k)) =
      v ⬝ᵥ (Matrix.schurComplement1 A B *ᵥ v) := by
    rw [hS_mv, add_dotProduct, smul_dotProduct, hkSv, smul_zero, add_zero]
  have hM_qf : (v + ζ • k) ⬝ᵥ (M_Q *ᵥ (v + ζ • k)) = v ⬝ᵥ (M_Q *ᵥ v) := by
    rw [hM_mv, add_dotProduct, smul_dotProduct, hkMv, smul_zero, add_zero]
  refine ⟨hS_mv, hM_mv, hS_qf, hM_qf, ?_⟩
  rw [infSupRayleighQuotient_def, infSupRayleighQuotient_def, hS_qf, hM_qf]

/-- If `M_Q` is positive semidefinite with one-dimensional nullspace `span {k}`, then its
quadratic form is strictly positive on every nonzero vector orthogonal to `k`. -/
theorem posSemidef_dotProduct_mulVec_pos_of_orth_ker {M_Q : Matrix ι_p ι_p ℝ} {k v : ι_p → ℝ}
    (hM : M_Q.PosSemidef) (hker : LinearMap.ker M_Q.mulVecLin = Submodule.span ℝ {k})
    (horth : k ⬝ᵥ v = 0) (hv : v ≠ 0) : 0 < v ⬝ᵥ (M_Q *ᵥ v) := by
  have hnn : 0 ≤ v ⬝ᵥ (M_Q *ᵥ v) := by
    simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg v
  refine lt_of_le_of_ne hnn (Ne.symm fun h0 ↦ hv ?_)
  have hMv : M_Q *ᵥ v = 0 := posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero hM h0
  have hv_ker : v ∈ LinearMap.ker M_Q.mulVecLin := hMv
  rw [hker, Submodule.mem_span_singleton] at hv_ker
  obtain ⟨c, rfl⟩ := hv_ker
  have hvv : (c • k) ⬝ᵥ (c • k) = 0 := by
    rw [smul_dotProduct, horth, smul_zero]
  exact (dotProduct_self_eq_zero_iff (c • k)).mp hvv

/-- Orthogonal projection of `v` onto `{k}⊥` produces a vector `v̄ = v - ((k ⬝ᵥ v) / (k ⬝ᵥ k)) • k`
that is orthogonal to `k` and satisfies the generalized eigenvalue pencil equation if and only if
`v` does. -/
theorem orthDecomp_infSupPencil (A : Matrix ι_u ι_u ℝ) {B : Matrix ι_p ι_u ℝ}
    {M_Q : Matrix ι_p ι_p ℝ} {k : ι_p → ℝ} (hk : k ≠ 0) (hB : Bᵀ *ᵥ k = 0) (hM : M_Q *ᵥ k = 0)
    (v : ι_p → ℝ) (lam : ℝ) :
    let v_orth := v - ((k ⬝ᵥ v) / (k ⬝ᵥ k)) • k
    k ⬝ᵥ v_orth = 0 ∧
      (Matrix.schurComplement1 A B *ᵥ v = lam • (M_Q *ᵥ v) ↔
        Matrix.schurComplement1 A B *ᵥ v_orth = lam • (M_Q *ᵥ v_orth)) := by
  intro v_orth
  have hkk : k ⬝ᵥ k ≠ 0 := ne_of_gt (dotProduct_self_pos_of_ne_zero hk)
  have hSk : Matrix.schurComplement1 A B *ᵥ k = 0 := by
    rw [Matrix.schurComplement1_def, ← mulVec_mulVec, ← mulVec_mulVec, hB, mulVec_zero, mulVec_zero]
  have horth : k ⬝ᵥ v_orth = 0 := by
    simp only [v_orth, dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hkk,
      sub_self]
  have hSv : Matrix.schurComplement1 A B *ᵥ v_orth = Matrix.schurComplement1 A B *ᵥ v := by
    simp only [v_orth, mulVec_sub, mulVec_smul, hSk, smul_zero, sub_zero]
  have hMv : M_Q *ᵥ v_orth = M_Q *ᵥ v := by
    simp only [v_orth, mulVec_sub, mulVec_smul, hM, smul_zero, sub_zero]
  exact ⟨horth, by rw [hSv, hMv]⟩

/-- Any generalized eigenvalue of `(B A⁻¹ Bᵀ, M_Q)` associated with a nonzero eigenvector orthogonal
to `k` equals its inf-sup Rayleigh quotient. -/
theorem infSupGenEigenvalue_eq_rayleighQuotient (A : Matrix ι_u ι_u ℝ) {B : Matrix ι_p ι_u ℝ}
    {M_Q : Matrix ι_p ι_p ℝ} {k v : ι_p → ℝ} {lam : ℝ}
    (hM : M_Q.PosSemidef) (hker : LinearMap.ker M_Q.mulVecLin = Submodule.span ℝ {k})
    (horth : k ⬝ᵥ v = 0) (hv : v ≠ 0)
    (heig : Matrix.schurComplement1 A B *ᵥ v = lam • (M_Q *ᵥ v)) :
    lam = infSupRayleighQuotient A B M_Q v := by
  have hden : 0 < v ⬝ᵥ (M_Q *ᵥ v) :=
    posSemidef_dotProduct_mulVec_pos_of_orth_ker hM hker horth hv
  rw [infSupRayleighQuotient_def, heig, dotProduct_smul, smul_eq_mul,
    mul_div_cancel_right₀ _ (ne_of_gt hden)]

/-- Every generalized eigenvalue of `(B A⁻¹ Bᵀ, M_Q)` with a nonzero eigenvector orthogonal to `k`
is nonnegative whenever `A` is positive definite and `M_Q` is positive semidefinite with kernel
`span {k}`. -/
theorem infSupGenEigenvalue_nonneg {A : Matrix ι_u ι_u ℝ} {B : Matrix ι_p ι_u ℝ}
    {M_Q : Matrix ι_p ι_p ℝ} {k v : ι_p → ℝ} {lam : ℝ}
    (hA : A.PosDef) (hM : M_Q.PosSemidef)
    (hker : LinearMap.ker M_Q.mulVecLin = Submodule.span ℝ {k})
    (horth : k ⬝ᵥ v = 0) (hv : v ≠ 0)
    (heig : Matrix.schurComplement1 A B *ᵥ v = lam • (M_Q *ᵥ v)) : 0 ≤ lam := by
  rw [infSupGenEigenvalue_eq_rayleighQuotient A hM hker horth hv heig]
  exact infSupRayleighQuotient_nonneg hA hM v

/-- Spectral-equivalence enclosure on a subspace `W ≤ {q | k ⬝ᵥ q = 0}`: if the inf-sup Rayleigh
quotient lies in `[γ², Γ²]` on `W \ {0}`, then every generalized eigenvalue with nonzero
eigenvector `v ∈ W` satisfies `0 ≤ lam` and `lam ∈ Set.Icc (γ ^ 2) (Γ ^ 2)`. -/
theorem infSupGenEigenvalue_mem_Icc_of_spectralEquiv (A : Matrix ι_u ι_u ℝ) {B : Matrix ι_p ι_u ℝ}
    {M_Q : Matrix ι_p ι_p ℝ} {k : ι_p → ℝ} {W : Submodule ℝ (ι_p → ℝ)} {γ Γ lam : ℝ}
    {v : ι_p → ℝ} (hM : M_Q.PosSemidef)
    (hker : LinearMap.ker M_Q.mulVecLin = Submodule.span ℝ {k})
    (hW : ∀ q ∈ W, k ⬝ᵥ q = 0)
    (hspec : ∀ q ∈ W, q ≠ 0 → infSupRayleighQuotient A B M_Q q ∈ Set.Icc (γ ^ 2) (Γ ^ 2))
    (hvW : v ∈ W) (hv : v ≠ 0)
    (heig : Matrix.schurComplement1 A B *ᵥ v = lam • (M_Q *ᵥ v)) :
    0 ≤ lam ∧ lam ∈ Set.Icc (γ ^ 2) (Γ ^ 2) := by
  have hlam : lam = infSupRayleighQuotient A B M_Q v :=
    infSupGenEigenvalue_eq_rayleighQuotient A hM hker (hW v hvW) hv heig
  have hmem : lam ∈ Set.Icc (γ ^ 2) (Γ ^ 2) := hlam ▸ hspec v hvW hv
  exact ⟨le_trans (sq_nonneg γ) hmem.1, hmem⟩

/-- Spectral-equivalence enclosure for arbitrary generalized eigenvectors outside `span {k}`:
projecting orthogonally onto `{k}⊥` yields a nonzero orthogonal eigenvector with the same
eigenvalue, which therefore satisfies `0 ≤ lam` and `lam ∈ Set.Icc (γ ^ 2) (Γ ^ 2)`. -/
theorem infSupGenEigenvalue_mem_Icc_of_not_mem_span (A : Matrix ι_u ι_u ℝ) {B : Matrix ι_p ι_u ℝ}
    {M_Q : Matrix ι_p ι_p ℝ} {k v : ι_p → ℝ} {γ Γ lam : ℝ}
    (hM : M_Q.PosSemidef) (hker : LinearMap.ker M_Q.mulVecLin = Submodule.span ℝ {k})
    (hB : Bᵀ *ᵥ k = 0)
    (hspec : ∀ q, k ⬝ᵥ q = 0 → q ≠ 0 →
      infSupRayleighQuotient A B M_Q q ∈ Set.Icc (γ ^ 2) (Γ ^ 2))
    (hv : v ∉ Submodule.span ℝ {k})
    (heig : Matrix.schurComplement1 A B *ᵥ v = lam • (M_Q *ᵥ v)) :
    0 ≤ lam ∧ lam ∈ Set.Icc (γ ^ 2) (Γ ^ 2) := by
  by_cases hk : k = 0
  · subst hk
    have hv0 : v ≠ 0 := by
      intro h0
      rw [h0] at hv
      exact hv (Submodule.zero_mem _)
    have horth : (0 : ι_p → ℝ) ⬝ᵥ v = 0 := zero_dotProduct v
    have hlam := infSupGenEigenvalue_eq_rayleighQuotient A hM hker horth hv0 heig
    have hmem : lam ∈ Set.Icc (γ ^ 2) (Γ ^ 2) := hlam ▸ hspec v horth hv0
    exact ⟨le_trans (sq_nonneg γ) hmem.1, hmem⟩
  · have hMk : M_Q *ᵥ k = 0 := by
      have hk_mem : k ∈ LinearMap.ker M_Q.mulVecLin := by
        rw [hker]
        exact Submodule.subset_span (Set.mem_singleton k)
      exact hk_mem
    obtain ⟨horth, heig_iff⟩ := orthDecomp_infSupPencil A hk hB hMk v lam
    set v_orth : ι_p → ℝ := v - ((k ⬝ᵥ v) / (k ⬝ᵥ k)) • k
    have hv_orth_ne : v_orth ≠ 0 := by
      intro h0
      apply hv
      have hv_eq : v = ((k ⬝ᵥ v) / (k ⬝ᵥ k)) • k := sub_eq_zero.mp h0
      rw [hv_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton k))
    have hlam := infSupGenEigenvalue_eq_rayleighQuotient A hM hker horth hv_orth_ne
      (heig_iff.mp heig)
    have hmem : lam ∈ Set.Icc (γ ^ 2) (Γ ^ 2) := hlam ▸ hspec v_orth horth hv_orth_ne
    exact ⟨le_trans (sq_nonneg γ) hmem.1, hmem⟩

end InfSupPencil

end Papers.arxiv_2303_10233
