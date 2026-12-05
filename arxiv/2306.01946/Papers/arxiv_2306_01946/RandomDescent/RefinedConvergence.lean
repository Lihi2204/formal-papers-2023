/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk A Lorenz, Felix Schneppe, Lionel
   Tondji, "Linearly convergent adjoint free solution of least squares problems by random
   descent", arXiv:2306.01946v2, https://arxiv.org/abs/2306.01946, DOI:
   https://doi.org/10.1088/1361-6420/ad08ed. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_01946/README.md.
-/

public import Papers.arxiv_2306_01946.RandomDescent.CoreConvergence
public import Papers.arxiv_2306_01946.Sampling.DiscreteLaws

import Mathlib.Probability.Independence.InfinitePi

/-!
# Random Descent Refined Convergence, Regime Analysis, and Discrete Witnesses

Formalization of `\label{thm:convergence-random-descent-refined}`,
discrete positivity criteria for `rdPrecondMatrix`, and joint non-vacuity witnesses in Section 3.2
of `arXiv:2306.01946v2`:

1. **Refined convergence**: exact one-step and
   full-trajectory squared residual decrease in terms of `rdPrecondMatrix A μ`; repaired `O(1 / N)`
   normal-residual rate `\label{eq:conv-ls-residual}` (Erratum 3); range-restricted linear rate
   `1 - λ_min(M) * σ_min⁺(A)²` (`\label{eq:conv-residual-rd-d-leq-m}`, Erratum 4); and
   unconditional linear rate `1 - λ_min(A M Aᵀ)`.
2. **Regime analysis**: rank obstruction `¬ (A * M * Aᵀ).PosDef` and
   `λ_min(A * M * Aᵀ) = 0` when `d < m`; positivity of `A * M * Aᵀ` when `A` is surjective and `M`
   is positive definite; and explicit `PosDef` criteria for `coordVecMeasure` and
   `rademacherVecMeasure`.
3. **Joint non-vacuity witnesses**: explicit realizations for full-rank convergence, underdetermined
   Rademacher positivity, and overdetermined tall rank deficiency.

## Main declarations

- **Refined convergence**: `integral_norm_toEuclideanLin_rdStep_sub_sq_eq`,
  `integral_sq_residual_rdIter_succ_eq`,
  `inf'_range_integral_sq_normal_residual_rdIter_le_of_minEigenvalue_pos`,
  `one_sub_minEigenvalue_mul_sq_minPosSingularValue_nonneg`,
  `integral_norm_toEuclideanLin_rdStep_sub_sq_le_of_mem_range`,
  `integral_sq_residual_rdIter_succ_le_of_mem_range`,
  `integral_sq_residual_rdIter_le_of_mem_range`,
  `minEigenvalue_mul_rdPrecondMatrix_transpose_mem_Icc`,
  `integral_norm_toEuclideanLin_rdStep_sub_sq_le_mul_transpose`,
  `integral_sq_residual_rdIter_succ_le_mul_transpose`,
  `integral_sq_residual_rdIter_le_mul_transpose`.
- **Regime & discrete criteria**: `not_posDef_mul_rdPrecondMatrix_transpose_of_lt`,
  `minEigenvalue_mul_rdPrecondMatrix_transpose_nonpos_of_lt`,
  `minEigenvalue_mul_rdPrecondMatrix_transpose_eq_zero_of_lt`,
  `posDef_mul_rdPrecondMatrix_transpose_of_surjective`,
  `minEigenvalue_mul_rdPrecondMatrix_transpose_pos_of_surjective`,
  `integrable_rdPrecondMatrix_coordVecMeasure`, `posDef_rdPrecondMatrix_coordVecMeasure`,
  `integrable_rdPrecondMatrix_rademacherVecMeasure`, `posDef_rdPrecondMatrix_rademacherVecMeasure`.
- **Witnesses**: `rd_joint_convergence_witness`, `rd_underdetermined_rademacher_witness`,
  `rd_overdetermined_tall_witness`.

## Source correspondence (`ip_article.tex`)

- `\label{thm:convergence-random-descent-refined}`,
  `\label{rem:M-matrix}`.

## Formalization Notes

- **Erratum 3** (`\label{thm:convergence-random-descent-refined}` Part 2): restores `𝔼` on LHS of
  `\label{eq:conv-ls-residual}`.
- **Erratum 4** (`\label{thm:convergence-random-descent-refined}` Part 3a): adds
  `b ∈ LinearMap.range A.toEuclideanLin`.
- **Remark `\label{rem:M-matrix}`**: `λ_min(A M Aᵀ) = 0` for `d < m` requires `hM_int`, while
  `¬ (A M Aᵀ).PosDef` and `λ_min(A M Aᵀ) ≤ 0` hold unconditionally.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_01946

open Filter MeasureTheory Matrix Optimization ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.L2Operator MatrixOrder InnerProductSpace

private lemma inner_toEuclideanLin_eq_transpose {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪y, A.toEuclideanLin x⟫_ℝ = ⟪Aᵀ.toEuclideanLin y, x⟫_ℝ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

private lemma norm_sq_eq_dotProduct_self {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    ‖y‖ ^ 2 = y.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]

private lemma real_inner_toLp_eq_dotProduct {n : ℕ} (u v : Fin n → ℝ) :
    ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫_ℝ = u ⬝ᵥ v := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [RCLike.inner_apply, mul_comm]

private lemma l2_opNorm_transpose_eq {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]

section RefinedConvergence

private lemma inner_transpose_rdPrecondMatrix_eq_dotProduct {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (r : EuclideanSpace ℝ (Fin m)) :
    ⟪Aᵀ.toEuclideanLin r, (rdPrecondMatrix A μ).toEuclideanLin (Aᵀ.toEuclideanLin r)⟫_ℝ =
      r.ofLp ⬝ᵥ (A * rdPrecondMatrix A μ * Aᵀ) *ᵥ r.ofLp := by
  calc ⟪Aᵀ.toEuclideanLin r, (rdPrecondMatrix A μ).toEuclideanLin (Aᵀ.toEuclideanLin r)⟫_ℝ
      = (Aᵀ *ᵥ r.ofLp) ⬝ᵥ rdPrecondMatrix A μ *ᵥ (Aᵀ *ᵥ r.ofLp) := by
        rw [← real_inner_toLp_eq_dotProduct]; rfl
    _ = (r.ofLp ᵥ* A) ⬝ᵥ rdPrecondMatrix A μ *ᵥ (Aᵀ *ᵥ r.ofLp) := by rw [mulVec_transpose]
    _ = r.ofLp ⬝ᵥ A *ᵥ (rdPrecondMatrix A μ *ᵥ (Aᵀ *ᵥ r.ofLp)) := by rw [← dotProduct_mulVec]
    _ = r.ofLp ⬝ᵥ (A * rdPrecondMatrix A μ * Aᵀ) *ᵥ r.ofLp := by
        simp only [mulVec_mulVec, Matrix.mul_assoc]

/-- One-step expected squared residual identity: exact expected squared residual decrease in terms
of `rdPrecondMatrix A μ`. -/
theorem integral_norm_toEuclideanLin_rdStep_sub_sq_eq {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hM_int : ∀ i j : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ∫ x, ‖A.toEuclideanLin (rdStep A b v x) - b‖ ^ 2 ∂μ =
      ‖A.toEuclideanLin v - b‖ ^ 2 -
        ⟪Aᵀ.toEuclideanLin (A.toEuclideanLin v - b),
          (rdPrecondMatrix A μ).toEuclideanLin (Aᵀ.toEuclideanLin (A.toEuclideanLin v - b))⟫_ℝ := by
  set r := A.toEuclideanLin v - b
  have hpt (x : EuclideanSpace ℝ (Fin d)) :
      ‖A.toEuclideanLin (rdStep A b v x) - b‖ ^ 2 =
        ‖r‖ ^ 2 -
          ⟪Aᵀ.toEuclideanLin r, x⟫_ℝ * ⟪Aᵀ.toEuclideanLin r, x⟫_ℝ / ‖A.toEuclideanLin x‖ ^ 2 := by
    rw [norm_toEuclideanLin_rdStep_sub_sq, inner_toEuclideanLin_eq_transpose]
    dsimp only [r]; rw [sq ⟪Aᵀ.toEuclideanLin (A.toEuclideanLin v - b), x⟫_ℝ]
  simp_rw [hpt]
  have hint := integrable_inner_mul_inner_div_toEuclideanLin_norm_sq A μ hM_int
    (Aᵀ.toEuclideanLin r) (Aᵀ.toEuclideanLin r)
  rw [integral_sub (integrable_const _) hint, integral_const, probReal_univ, one_smul,
    inner_rdPrecondMatrix_eq A μ hM_int]

private lemma integrable_inner_rdPrecondMatrix_normal_rdIter {m d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (A : Matrix (Fin m) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (v₀ : EuclideanSpace ℝ (Fin d)) {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ i, HasLaw (X i) μ P) (k : ℕ) :
    Integrable (fun ω ↦
      ⟪Aᵀ.toEuclideanLin (A.toEuclideanLin (rdIter A b v₀ X k ω) - b),
        (rdPrecondMatrix A μ).toEuclideanLin
          (Aᵀ.toEuclideanLin (A.toEuclideanLin (rdIter A b v₀ X k ω) - b))⟫_ℝ) P := by
  have hlinA := A.toEuclideanLin.continuous_of_finiteDimensional
  have hlinAT := Aᵀ.toEuclideanLin.continuous_of_finiteDimensional
  have hlinM := (rdPrecondMatrix A μ).toEuclideanLin.continuous_of_finiteDimensional
  refine integrable_comp_rdIter_of_bound A b v₀ hX k
    (φ := fun v ↦ ⟪Aᵀ.toEuclideanLin (A.toEuclideanLin v - b),
      (rdPrecondMatrix A μ).toEuclideanLin (Aᵀ.toEuclideanLin (A.toEuclideanLin v - b))⟫_ℝ)
    (by fun_prop) (C := ‖rdPrecondMatrix A μ‖ * (‖A‖ * ‖A.toEuclideanLin v₀ - b‖) ^ 2)
    fun v hv ↦ ?_
  set u := Aᵀ.toEuclideanLin (A.toEuclideanLin v - b)
  have hu1 : ‖u‖ ≤ ‖A‖ * ‖A.toEuclideanLin v₀ - b‖ := by
    have h1 := Aᵀ.l2_opNorm_mulVec (A.toEuclideanLin v - b)
    change ‖u‖ ≤ ‖Aᵀ‖ * ‖A.toEuclideanLin v - b‖ at h1
    rw [l2_opNorm_transpose_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  have hMu := (rdPrecondMatrix A μ).l2_opNorm_mulVec u
  change ‖(rdPrecondMatrix A μ).toEuclideanLin u‖ ≤ ‖rdPrecondMatrix A μ‖ * ‖u‖ at hMu
  rw [Real.norm_eq_abs]
  calc |⟪u, (rdPrecondMatrix A μ).toEuclideanLin u⟫_ℝ|
      ≤ ‖u‖ * ‖(rdPrecondMatrix A μ).toEuclideanLin u‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖rdPrecondMatrix A μ‖ * ‖u‖) := mul_le_mul_of_nonneg_left hMu (norm_nonneg _)
    _ = ‖rdPrecondMatrix A μ‖ * ‖u‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu1 2) (norm_nonneg _)

/-- Full-trajectory one-step expected squared residual identity: exact expected squared residual
decrease from step `k` to `k + 1` over `P`. -/
theorem integral_sq_residual_rdIter_succ_eq {m d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (A : Matrix (Fin m) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {P : Measure Ω} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hind : iIndepFun X P) (hX : ∀ i, HasLaw (X i) μ P)
    (hM_int : ∀ i j : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ)
    (k : ℕ) :
    ∫ ω, ‖A.toEuclideanLin (rdIter A b v₀ X (k + 1) ω) - b‖ ^ 2 ∂P =
      ∫ ω, ‖A.toEuclideanLin (rdIter A b v₀ X k ω) - b‖ ^ 2 ∂P -
        ∫ ω, ⟪Aᵀ.toEuclideanLin (A.toEuclideanLin (rdIter A b v₀ X k ω) - b),
          (rdPrecondMatrix A μ).toEuclideanLin
            (Aᵀ.toEuclideanLin (A.toEuclideanLin (rdIter A b v₀ X k ω) - b))⟫_ℝ ∂P := by
  let _ : IsProbabilityMeasure P := hind.isProbabilityMeasure
  rw [integral_sq_residual_rdIter_succ A b v₀ hind hX k]
  simp_rw [integral_norm_toEuclideanLin_rdStep_sub_sq_eq A b μ hM_int]
  exact integral_sub (integrable_sq_residual_rdIter A b v₀ hX k)
    (integrable_inner_rdPrecondMatrix_normal_rdIter A b v₀ hX k)

/-- Refined sublinear normal-residual expectation bound: taking expectations inside the infimum,
`min_{0 ≤ k < N} E[‖Aᵀ (A v^k - b)‖²] ≤ ‖b‖² / (λ_min(M) * N)` when `0 < λ_min(M)`. -/
theorem inf'_range_integral_sq_normal_residual_rdIter_le_of_minEigenvalue_pos
    {m d N : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (A : Matrix (Fin m) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {P : Measure Ω} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hind : iIndepFun X P) (hX : ∀ i, HasLaw (X i) μ P)
    (hM_int : ∀ i j : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ)
    (hM_pos : 0 < (isHermitian_rdPrecondMatrix A μ).minEigenvalue) (hN : 1 ≤ N) :
    (Finset.range N).inf' (Finset.nonempty_range_iff.mpr (by omega))
        (fun k ↦ ∫ ω, ‖Aᵀ.toEuclideanLin (A.toEuclideanLin (rdIter A b 0 X k ω) - b)‖ ^ 2 ∂P) ≤
      ‖b‖ ^ 2 / ((isHermitian_rdPrecondMatrix A μ).minEigenvalue * N) ∧
      ∃ k < N,
        ∫ ω, ‖Aᵀ.toEuclideanLin (A.toEuclideanLin (rdIter A b 0 X k ω) - b)‖ ^ 2 ∂P ≤
          ‖b‖ ^ 2 / ((isHermitian_rdPrecondMatrix A μ).minEigenvalue * N) := by
  let _ : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let hM := isHermitian_rdPrecondMatrix A μ
  let a : ℕ → ℝ := fun k ↦
    ∫ ω, ‖Aᵀ.toEuclideanLin (A.toEuclideanLin (rdIter A b 0 X k ω) - b)‖ ^ 2 ∂P
  let bSeq : ℕ → ℝ := fun k ↦ ∫ ω, ‖A.toEuclideanLin (rdIter A b 0 X k ω) - b‖ ^ 2 ∂P
  have hstep (k : ℕ) : a k ≤ hM.minEigenvalue⁻¹ * (bSeq k - bSeq (k + 1)) := by
    have heq := integral_sq_residual_rdIter_succ_eq A b 0 μ hind hX hM_int k
    have hquad : hM.minEigenvalue * a k ≤
        ∫ ω, ⟪Aᵀ.toEuclideanLin (A.toEuclideanLin (rdIter A b 0 X k ω) - b),
          (rdPrecondMatrix A μ).toEuclideanLin
            (Aᵀ.toEuclideanLin (A.toEuclideanLin (rdIter A b 0 X k ω) - b))⟫_ℝ ∂P := by
      rw [← integral_const_mul]
      refine integral_mono ((integrable_sq_normal_residual_rdIter A b 0 hX k).const_mul _)
        (integrable_inner_rdPrecondMatrix_normal_rdIter A b 0 hX k) fun ω ↦ ?_
      simpa only [RCLike.re_to_real] using hM.minEigenvalue_mul_norm_sq_le_re_inner
        (Aᵀ.toEuclideanLin (A.toEuclideanLin (rdIter A b 0 X k ω) - b))
    have hdiff : hM.minEigenvalue * a k ≤ bSeq k - bSeq (k + 1) := by linarith
    calc a k = hM.minEigenvalue⁻¹ * (hM.minEigenvalue * a k) := by
          rw [← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul]
      _ ≤ hM.minEigenvalue⁻¹ * (bSeq k - bSeq (k + 1)) :=
        mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hM_pos.le)
  have hres := inf'_range_le_of_telescoping hN (inv_nonneg.mpr hM_pos.le)
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hstep
  have hbound : hM.minEigenvalue⁻¹ *
        (∫ ω, ‖A.toEuclideanLin (rdIter A b 0 X 0 ω) - b‖ ^ 2 ∂P) / N =
      ‖b‖ ^ 2 / (hM.minEigenvalue * N) := by simp [rdIter_zero]; ring
  exact ⟨hres.1.trans_eq hbound, let ⟨k, hk, hle⟩ := hres.2; ⟨k, hk, hle.trans_eq hbound⟩⟩

/-- Nonnegativity of `1 - λ_min(M) * σ_min⁺(A)²`. -/
theorem one_sub_minEigenvalue_mul_sq_minPosSingularValue_nonneg {m d : ℕ} [NeZero d]
    (A : Matrix (Fin m) (Fin d) ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ]
    (hM_int : ∀ i j : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ) :
    0 ≤ 1 - (isHermitian_rdPrecondMatrix A μ).minEigenvalue * A.minPosSingularValue ^ 2 := by
  rw [sub_nonneg]
  by_cases hA : A = 0
  · subst hA; simp
  · have hnot0 : ∃ i j, A i j ≠ 0 := by by_contra h0; push Not at h0; exact hA (ext h0)
    obtain ⟨i₀, j₀, hij⟩ := hnot0
    let x : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j₀ (1 : ℝ)
    let r : EuclideanSpace ℝ (Fin m) := A.toEuclideanLin x
    have hx : r ≠ 0 := fun h0 ↦ hij (by
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i₀) h0
      simpa [r, x, toEuclideanLin, toLpLin_apply, mulVec, dotProduct] using hi)
    have hr_pos : 0 < ‖r‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
    have h1 : (isHermitian_rdPrecondMatrix A μ).minEigenvalue * A.minPosSingularValue ^ 2 *
          ‖r‖ ^ 2 ≤
        ⟪Aᵀ.toEuclideanLin r, (rdPrecondMatrix A μ).toEuclideanLin (Aᵀ.toEuclideanLin r)⟫_ℝ := by
      linarith [norm_sq_sub_inner_mul_transpose_le_of_mem_range A
        (posSemidef_rdPrecondMatrix A μ hM_int) ⟨x, rfl⟩]
    have h2 : ⟪Aᵀ.toEuclideanLin r,
          (rdPrecondMatrix A μ).toEuclideanLin (Aᵀ.toEuclideanLin r)⟫_ℝ ≤ ‖r‖ ^ 2 := by
      have hle_dot := (le_iff_dotProduct_mulVec_le
        (isHermitian_iff_isSymm.mp
          (isHermitian_mul_mul_transpose A (isHermitian_rdPrecondMatrix A μ)))
        (isHermitian_iff_isSymm.mp
          (isHermitian_one : (1 : Matrix (Fin m) (Fin m) ℝ).IsHermitian))).mp
        (mul_rdPrecondMatrix_transpose_le_one A μ hM_int) r.ofLp
      rw [one_mulVec, ← norm_sq_eq_dotProduct_self] at hle_dot
      exact (inner_transpose_rdPrecondMatrix_eq_dotProduct A μ r).trans_le hle_dot
    nlinarith [h1.trans h2]

/-- One-step refined linear residual contraction on `LinearMap.range A.toEuclideanLin`: when `b ∈
LinearMap.range A.toEuclideanLin`, `E[‖A (rdStep A b v x) - b‖²] ≤ (1 - λ_min(M) * σ_min⁺(A)²) *
‖A v - b‖²`. -/
theorem integral_norm_toEuclideanLin_rdStep_sub_sq_le_of_mem_range {m d : ℕ} [NeZero d]
    (A : Matrix (Fin m) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hM_int : ∀ i j : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ)
    (hb : b ∈ LinearMap.range A.toEuclideanLin) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ x, ‖A.toEuclideanLin (rdStep A b v x) - b‖ ^ 2 ∂μ ≤
      (1 - (isHermitian_rdPrecondMatrix A μ).minEigenvalue * A.minPosSingularValue ^ 2) *
        ‖A.toEuclideanLin v - b‖ ^ 2 := by
  rw [integral_norm_toEuclideanLin_rdStep_sub_sq_eq A b μ hM_int]
  exact norm_sq_sub_inner_mul_transpose_le_of_mem_range A (posSemidef_rdPrecondMatrix A μ hM_int)
    (Submodule.sub_mem _ (LinearMap.mem_range_self _ v) hb)

/-- One-step trajectory refined linear residual contraction on `LinearMap.range A.toEuclideanLin`:
under `hb : b ∈ LinearMap.range A.toEuclideanLin`, `E[‖A v^{k+1} - b‖²] ≤ (1 - λ_min(M) *
σ_min⁺(A)²) * E[‖A v^k - b‖²]`. -/
theorem integral_sq_residual_rdIter_succ_le_of_mem_range {m d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {P : Measure Ω} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hind : iIndepFun X P) (hX : ∀ i, HasLaw (X i) μ P)
    (hM_int : ∀ i j : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ)
    (hb : b ∈ LinearMap.range A.toEuclideanLin) (k : ℕ) :
    ∫ ω, ‖A.toEuclideanLin (rdIter A b v₀ X (k + 1) ω) - b‖ ^ 2 ∂P ≤
      (1 - (isHermitian_rdPrecondMatrix A μ).minEigenvalue * A.minPosSingularValue ^ 2) *
        ∫ ω, ‖A.toEuclideanLin (rdIter A b v₀ X k ω) - b‖ ^ 2 ∂P :=
  rdIter_succ_integral_le_of_step A b v₀ hind hX
    (integral_norm_toEuclideanLin_rdStep_sub_sq_le_of_mem_range A b μ hM_int hb) k

/-- Multi-step refined linear residual contraction on `LinearMap.range A.toEuclideanLin` without
requiring `d ≤ m`. -/
theorem integral_sq_residual_rdIter_le_of_mem_range {m d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {P : Measure Ω} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hind : iIndepFun X P) (hX : ∀ i, HasLaw (X i) μ P)
    (hM_int : ∀ i j : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ)
    (hb : b ∈ LinearMap.range A.toEuclideanLin) (k : ℕ) :
    ∫ ω, ‖A.toEuclideanLin (rdIter A b v₀ X k ω) - b‖ ^ 2 ∂P ≤
      (1 - (isHermitian_rdPrecondMatrix A μ).minEigenvalue * A.minPosSingularValue ^ 2) ^ k *
        ‖A.toEuclideanLin v₀ - b‖ ^ 2 :=
  rdIter_integral_sq_le_pow_of_step A b v₀ hind hX
    (one_sub_minEigenvalue_mul_sq_minPosSingularValue_nonneg A μ hM_int)
    (integral_norm_toEuclideanLin_rdStep_sub_sq_le_of_mem_range A b μ hM_int hb) k

/-- Spectral bounds `0 ≤ λ_min(A M Aᵀ) ≤ 1` whenever `M` exists under a probability measure `μ`.
-/
theorem minEigenvalue_mul_rdPrecondMatrix_transpose_mem_Icc {m d : ℕ} [NeZero m]
    (A : Matrix (Fin m) (Fin d) ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ]
    (hM_int : ∀ i j : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ) :
    0 ≤ (isHermitian_mul_mul_transpose A (isHermitian_rdPrecondMatrix A μ)).minEigenvalue ∧
      (isHermitian_mul_mul_transpose A (isHermitian_rdPrecondMatrix A μ)).minEigenvalue ≤ 1 := by
  let hAMA := isHermitian_mul_mul_transpose A (isHermitian_rdPrecondMatrix A μ)
  have hnn : 0 ≤ hAMA.minEigenvalue :=
    hAMA.posSemidef_iff_minEigenvalue_nonneg.mp
      (posSemidef_mul_rdPrecondMatrix_transpose A μ hM_int)
  have hmax : hAMA.maxEigenvalue ≤ 1 :=
    (le_smul_one_iff_maxEigenvalue_le hAMA 1).mp
      (by simpa only [one_smul] using mul_rdPrecondMatrix_transpose_le_one A μ hM_int)
  exact ⟨hnn, hAMA.minEigenvalue_le_maxEigenvalue.trans hmax⟩

/-- One-step refined linear residual contraction via `A * M * Aᵀ`: `E[‖A (rdStep A b v x) - b‖²] ≤
(1 - λ_min(A M Aᵀ)) * ‖A v - b‖²`. -/
theorem integral_norm_toEuclideanLin_rdStep_sub_sq_le_mul_transpose {m d : ℕ} [NeZero m]
    (A : Matrix (Fin m) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hM_int : ∀ i j : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ∫ x, ‖A.toEuclideanLin (rdStep A b v x) - b‖ ^ 2 ∂μ ≤
      (1 - (isHermitian_mul_mul_transpose A (isHermitian_rdPrecondMatrix A μ)).minEigenvalue) *
        ‖A.toEuclideanLin v - b‖ ^ 2 := by
  rw [integral_norm_toEuclideanLin_rdStep_sub_sq_eq A b μ hM_int]
  set r := A.toEuclideanLin v - b
  have hquad : ⟪Aᵀ.toEuclideanLin r,
        (rdPrecondMatrix A μ).toEuclideanLin (Aᵀ.toEuclideanLin r)⟫_ℝ =
      (Aᵀ *ᵥ r.ofLp) ⬝ᵥ rdPrecondMatrix A μ *ᵥ (Aᵀ *ᵥ r.ofLp) := by
    rw [← real_inner_toLp_eq_dotProduct]; rfl
  rw [norm_sq_eq_dotProduct_self r, hquad]
  exact dotProduct_sub_mul_transpose_le A (isHermitian_rdPrecondMatrix A μ) r.ofLp

/-- One-step trajectory refined linear residual contraction via `A * M * Aᵀ`: `E[‖A v^{k+1} - b‖²] ≤
(1 - λ_min(A M Aᵀ)) * E[‖A v^k - b‖²]`. -/
theorem integral_sq_residual_rdIter_succ_le_mul_transpose {m d : ℕ} [NeZero m]
    {Ω : Type*} [MeasurableSpace Ω] (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {P : Measure Ω} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hind : iIndepFun X P) (hX : ∀ i, HasLaw (X i) μ P)
    (hM_int : ∀ i j : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ)
    (k : ℕ) :
    ∫ ω, ‖A.toEuclideanLin (rdIter A b v₀ X (k + 1) ω) - b‖ ^ 2 ∂P ≤
      (1 - (isHermitian_mul_mul_transpose A (isHermitian_rdPrecondMatrix A μ)).minEigenvalue) *
        ∫ ω, ‖A.toEuclideanLin (rdIter A b v₀ X k ω) - b‖ ^ 2 ∂P :=
  rdIter_succ_integral_le_of_step A b v₀ hind hX
    (integral_norm_toEuclideanLin_rdStep_sub_sq_le_mul_transpose A b μ hM_int) k

/-- Multi-step refined linear residual contraction via `A * M * Aᵀ` without requiring `m ≤ d` or `b
∈ LinearMap.range A.toEuclideanLin`. -/
theorem integral_sq_residual_rdIter_le_mul_transpose {m d : ℕ} [NeZero m]
    {Ω : Type*} [MeasurableSpace Ω] (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {P : Measure Ω} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hind : iIndepFun X P) (hX : ∀ i, HasLaw (X i) μ P)
    (hM_int : ∀ i j : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ)
    (k : ℕ) :
    ∫ ω, ‖A.toEuclideanLin (rdIter A b v₀ X k ω) - b‖ ^ 2 ∂P ≤
      (1 - (isHermitian_mul_mul_transpose A (isHermitian_rdPrecondMatrix A μ)).minEigenvalue) ^ k *
        ‖A.toEuclideanLin v₀ - b‖ ^ 2 :=
  rdIter_integral_sq_le_pow_of_step A b v₀ hind hX
    (sub_nonneg.mpr (minEigenvalue_mul_rdPrecondMatrix_transpose_mem_Icc A μ hM_int).2)
    (integral_norm_toEuclideanLin_rdStep_sub_sq_le_mul_transpose A b μ hM_int) k

end RefinedConvergence

section RemarkMMatrix

/-- Preconditioner regime property: when `d < m` (overdetermined regime), `A * M * Aᵀ` has rank at
most `d < m` and hence cannot be positive definite. -/
theorem not_posDef_mul_rdPrecondMatrix_transpose_of_lt {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d))) (hd : d < m) :
    ¬ (A * rdPrecondMatrix A μ * Aᵀ).PosDef := by
  intro hpd
  have hrank_full : (A * rdPrecondMatrix A μ * Aᵀ).rank = m := by
    simpa only [Fintype.card_fin] using
      Matrix.rank_of_isUnit (A * rdPrecondMatrix A μ * Aᵀ) hpd.isUnit
  have hrank_le : (A * rdPrecondMatrix A μ * Aᵀ).rank ≤ d :=
    (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width A))
  omega

/-- Preconditioner regime property: when `d < m`, `λ_min(A * M * Aᵀ) ≤ 0` unconditionally. -/
theorem minEigenvalue_mul_rdPrecondMatrix_transpose_nonpos_of_lt {m d : ℕ} [NeZero m]
    (A : Matrix (Fin m) (Fin d) ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d))) (hd : d < m) :
    (isHermitian_mul_mul_transpose A (isHermitian_rdPrecondMatrix A μ)).minEigenvalue ≤ 0 := by
  by_contra hpos; push Not at hpos
  exact not_posDef_mul_rdPrecondMatrix_transpose_of_lt A μ hd
    ((isHermitian_mul_mul_transpose A
      (isHermitian_rdPrecondMatrix A μ)).posDef_iff_minEigenvalue_pos.mpr hpos)

/-- Preconditioner regime property: when `d < m` and `M` exists entrywise, `λ_min(A * M * Aᵀ) = 0`.
-/
theorem minEigenvalue_mul_rdPrecondMatrix_transpose_eq_zero_of_lt {m d : ℕ} [NeZero m]
    (A : Matrix (Fin m) (Fin d) ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d))) (hd : d < m)
    (hM_int : ∀ i j : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ) :
    (isHermitian_mul_mul_transpose A (isHermitian_rdPrecondMatrix A μ)).minEigenvalue = 0 :=
  le_antisymm (minEigenvalue_mul_rdPrecondMatrix_transpose_nonpos_of_lt A μ hd)
    ((isHermitian_mul_mul_transpose A
      (isHermitian_rdPrecondMatrix A μ)).posSemidef_iff_minEigenvalue_nonneg.mp
        (posSemidef_mul_rdPrecondMatrix_transpose A μ hM_int))

/-- Preconditioner regime property: when `A` is surjective and `M` is positive definite, `A * M *
Aᵀ` is positive definite. -/
theorem posDef_mul_rdPrecondMatrix_transpose_of_surjective {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (hA : Function.Surjective A.toEuclideanLin) (hM_pd : (rdPrecondMatrix A μ).PosDef) :
    (A * rdPrecondMatrix A μ * Aᵀ).PosDef := by
  have hAAt_pd : (A * Aᵀ).PosDef := (posDef_self_mul_transpose_iff_surjective A).mpr hA
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_mul_mul_transpose A (isHermitian_rdPrecondMatrix A μ)) fun r hr ↦ ?_
  have hATr_ne : Aᵀ *ᵥ r ≠ 0 := fun h0 ↦ by
    have hdot : r ⬝ᵥ (A * Aᵀ) *ᵥ r = 0 := by
      have : (A * Aᵀ) *ᵥ r = A *ᵥ (Aᵀ *ᵥ r) := by rw [← mulVec_mulVec]
      rw [this, h0, mulVec_zero, dotProduct_zero]
    exact (hAAt_pd.dotProduct_mulVec_pos hr).ne' (by simpa only [star_trivial] using hdot)
  have hquad : r ⬝ᵥ (A * rdPrecondMatrix A μ * Aᵀ) *ᵥ r =
      (Aᵀ *ᵥ r) ⬝ᵥ rdPrecondMatrix A μ *ᵥ (Aᵀ *ᵥ r) := by
    calc r ⬝ᵥ (A * rdPrecondMatrix A μ * Aᵀ) *ᵥ r
        = r ⬝ᵥ A *ᵥ (rdPrecondMatrix A μ *ᵥ (Aᵀ *ᵥ r)) := by
          simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = (r ᵥ* A) ⬝ᵥ rdPrecondMatrix A μ *ᵥ (Aᵀ *ᵥ r) := by rw [dotProduct_mulVec]
      _ = (Aᵀ *ᵥ r) ⬝ᵥ rdPrecondMatrix A μ *ᵥ (Aᵀ *ᵥ r) := by rw [mulVec_transpose]
  rw [star_trivial, hquad]
  simpa only [star_trivial] using hM_pd.dotProduct_mulVec_pos hATr_ne

/-- Preconditioner regime property: when `A` is surjective, `[NeZero m]`, and `M` is positive
definite, `0 < λ_min(A * M * Aᵀ)`. -/
theorem minEigenvalue_mul_rdPrecondMatrix_transpose_pos_of_surjective {m d : ℕ} [NeZero m]
    (A : Matrix (Fin m) (Fin d) ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (hA : Function.Surjective A.toEuclideanLin) (hM_pd : (rdPrecondMatrix A μ).PosDef) :
    0 < (isHermitian_mul_mul_transpose A (isHermitian_rdPrecondMatrix A μ)).minEigenvalue :=
  (isHermitian_mul_mul_transpose A
    (isHermitian_rdPrecondMatrix A μ)).posDef_iff_minEigenvalue_pos.mp
      (posDef_mul_rdPrecondMatrix_transpose_of_surjective A μ hA hM_pd)

/-- For uniform coordinate sampling `coordVecMeasure d`, every entry of `rdPrecondMatrix` is
integrable. -/
theorem integrable_rdPrecondMatrix_coordVecMeasure {m d : ℕ} [NeZero d]
    (A : Matrix (Fin m) (Fin d) ℝ) (i j : Fin d) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2)
      (coordVecMeasure d) := by
  rw [coordVecMeasure_def]; exact integrable_weightedCoordVecMeasure _ _

/-- For `coordVecMeasure d`, if every column vector is mapped nontrivially (`∀ k, A e_k ≠ 0`),
then `rdPrecondMatrix A (coordVecMeasure d)` is positive definite. -/
theorem posDef_rdPrecondMatrix_coordVecMeasure {m d : ℕ} [NeZero d]
    (A : Matrix (Fin m) (Fin d) ℝ)
    (hcol : ∀ k : Fin d, A.toEuclideanLin (EuclideanSpace.single k (1 : ℝ)) ≠ 0) :
    (rdPrecondMatrix A (coordVecMeasure d)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_rdPrecondMatrix A (coordVecMeasure d))
    fun u hu ↦ ?_
  rw [star_trivial, dotProduct_rdPrecondMatrix_mulVec A (coordVecMeasure d)
    (integrable_rdPrecondMatrix_coordVecMeasure A), integral_coordVecMeasure]
  obtain ⟨k, hk0⟩ := Function.ne_iff.mp hu
  have hk : u k ≠ 0 := by simpa using hk0
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hdot (j : Fin d) :
      u ⬝ᵥ (Real.sqrt d • EuclideanSpace.single j (1 : ℝ)).ofLp = Real.sqrt d * u j := by
    simp [dotProduct, PiLp.smul_apply, PiLp.single_apply, Finset.sum_ite_eq', mul_comm]
  have hsingle (j : Fin d) :
      0 ≤ (d : ℝ)⁻¹ * ((u ⬝ᵥ (Real.sqrt d • EuclideanSpace.single j (1 : ℝ)).ofLp) *
        (u ⬝ᵥ (Real.sqrt d • EuclideanSpace.single j (1 : ℝ)).ofLp) /
        ‖A.toEuclideanLin (Real.sqrt d • EuclideanSpace.single j (1 : ℝ))‖ ^ 2) := by
    rw [← sq]; positivity
  have hAk_pos : 0 < ‖A.toEuclideanLin (Real.sqrt d • EuclideanSpace.single k (1 : ℝ))‖ ^ 2 := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg d)]
    exact mul_pos hd_pos (pow_pos (norm_pos_iff.mpr (hcol k)) 2)
  have hk_pos :
      0 < (d : ℝ)⁻¹ * ((u ⬝ᵥ (Real.sqrt d • EuclideanSpace.single k (1 : ℝ)).ofLp) *
        (u ⬝ᵥ (Real.sqrt d • EuclideanSpace.single k (1 : ℝ)).ofLp) /
        ‖A.toEuclideanLin (Real.sqrt d • EuclideanSpace.single k (1 : ℝ))‖ ^ 2) := by
    rw [hdot k, show Real.sqrt d * u k * (Real.sqrt d * u k) =
      (Real.sqrt d) ^ 2 * u k ^ 2 by ring, Real.sq_sqrt (Nat.cast_nonneg d)]
    exact mul_pos (inv_pos.mpr hd_pos) (div_pos (mul_pos hd_pos (sq_pos_iff.mpr hk)) hAk_pos)
  simpa only [smul_eq_mul] using
    hk_pos.trans_le (Finset.single_le_sum (fun j _ ↦ hsingle j) (Finset.mem_univ k))

/-- For Rademacher sampling `rademacherVecMeasure d`, every entry of `rdPrecondMatrix` is
integrable. -/
theorem integrable_rdPrecondMatrix_rademacherVecMeasure {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℝ) (i j : Fin d) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2)
      (rademacherVecMeasure d) := by
  have hlin := A.toEuclideanLin.continuous_of_finiteDimensional
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      x i * x j / ‖A.toEuclideanLin x‖ ^ 2) := by fun_prop
  exact integrable_of_aestronglyMeasurable_rademacherVecMeasure hm.aestronglyMeasurable

/-- For `rademacherVecMeasure d`, if no sign vector `s : Fin d → Bool` lies in `ker A`, then
`rdPrecondMatrix A (rademacherVecMeasure d)` is positive definite. -/
theorem posDef_rdPrecondMatrix_rademacherVecMeasure {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℝ)
    (hnoker : ∀ s : Fin d → Bool,
      A.toEuclideanLin (WithLp.toLp 2 fun i ↦ if s i then (1 : ℝ) else -1) ≠ 0) :
    (rdPrecondMatrix A (rademacherVecMeasure d)).PosDef := by
  classical
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_rdPrecondMatrix A (rademacherVecMeasure d)) fun u hu ↦ ?_
  rw [star_trivial, dotProduct_rdPrecondMatrix_mulVec A (rademacherVecMeasure d)
    (integrable_rdPrecondMatrix_rademacherVecMeasure A)]
  let s : Fin d → Bool := fun i ↦ decide (0 ≤ u i)
  let x₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ if s i then (1 : ℝ) else -1
  let f : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ (u ⬝ᵥ x.ofLp) * (u ⬝ᵥ x.ofLp) / ‖A.toEuclideanLin x‖ ^ 2
  have hf_nn (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ f x := by
    dsimp only [f]; rw [← sq]; exact div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hf_int : Integrable f (rademacherVecMeasure d) := by
    have hlin := A.toEuclideanLin.continuous_of_finiteDimensional
    have hdot : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ u ⬝ᵥ x.ofLp) := by
      change Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, u i * x i); fun_prop
    have hm : Measurable f := by fun_prop
    exact integrable_of_aestronglyMeasurable_rademacherVecMeasure hm.aestronglyMeasurable
  have hdot_pos : 0 < u ⬝ᵥ x₀.ofLp := by
    have hsum : u ⬝ᵥ x₀.ofLp = ∑ i : Fin d, |u i| := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change u i * (if decide (0 ≤ u i) then (1 : ℝ) else -1) = |u i|
      by_cases hi : 0 ≤ u i
      · simp [hi, abs_of_nonneg hi]
      · simp [hi, abs_of_neg (lt_of_not_ge hi)]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu
    exact hsum ▸ (abs_pos.mpr (by simpa using hi₀)).trans_le
      (Finset.single_le_sum (fun i _ ↦ abs_nonneg (u i)) (Finset.mem_univ i₀))
  have hfx₀_pos : 0 < f x₀ :=
    div_pos (mul_pos hdot_pos hdot_pos) (pow_pos (norm_pos_iff.mpr (hnoker s)) 2)
  have hmeas_pos : 0 < rademacherVecMeasure d {x₀} := by
    rw [rademacherVecMeasure_def]
    have htoLp : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) := by fun_prop
    rw [Measure.map_apply htoLp (measurableSet_singleton x₀),
      show (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' {x₀} =
        Set.univ.pi fun i : Fin d ↦ {if s i then (1 : ℝ) else -1} by
        ext y; simp [x₀, Set.mem_pi, funext_iff],
      Measure.pi_pi]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
      by_cases hsi : s i <;> simp [hsi])
  exact (show 0 < ∫ x in {x₀}, f x ∂rademacherVecMeasure d by
    rw [MeasureTheory.integral_singleton, smul_eq_mul]
    exact mul_pos (ENNReal.toReal_pos hmeas_pos.ne' (measure_lt_top _ _).ne) hfx₀_pos).trans_le
      (setIntegral_le_integral hf_int (Eventually.of_forall hf_nn))

end RemarkMMatrix

section Witnesses

/-- **Joint intended-domain non-vacuity witness**: on the non-diagonal `2 × 2` positive definite
matrix `A = Matrix.of ![![2, 1], ![1, 2]]` with `μ = coordVecMeasure 2` and nonzero
`b = (1, 0)`, there exists an i.i.d. process `(Ω, P, X)` jointly satisfying ALL hypotheses of
`thm:convergence-random-descent` and `thm:convergence-random-descent-refined` with contraction
factors `< 1` and `‖b‖² = 1`. -/
theorem rd_joint_convergence_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) := coordVecMeasure 2
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    IsIsotropicSampling μ 2 ∧ IsProbabilityMeasure μ ∧
      (∀ i j : Fin 2, Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ) ∧
      0 < (isHermitian_self_mul_transpose_real A).minEigenvalue ∧
      0 < (isHermitian_rdPrecondMatrix A μ).minEigenvalue ∧
      b ∈ LinearMap.range A.toEuclideanLin ∧ b ≠ 0 ∧
      0 < (isHermitian_mul_mul_transpose A (isHermitian_rdPrecondMatrix A μ)).minEigenvalue ∧
      (1 - (isHermitian_self_mul_transpose_real A).minEigenvalue / (2 * ‖A‖ ^ 2) < 1) ∧
      (1 - (isHermitian_rdPrecondMatrix A μ).minEigenvalue * A.minPosSingularValue ^ 2 < 1) ∧
      (1 - (isHermitian_mul_mul_transpose A (isHermitian_rdPrecondMatrix A μ)).minEigenvalue < 1) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (X : ℕ → Ω → EuclideanSpace ℝ (Fin 2)),
        iIndepFun X P ∧ (∀ k : ℕ, HasLaw (X k) μ P) ∧
          (∀ k : ℕ, ∫ ω, ‖A.toEuclideanLin (rdIter A b 0 X k ω) - b‖ ^ 2 ∂P ≤
            (1 - (isHermitian_rdPrecondMatrix A μ).minEigenvalue * A.minPosSingularValue ^ 2) ^ k *
              ‖b‖ ^ 2) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := coordVecMeasure 2
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hiso : IsIsotropicSampling μ 2 := by simpa using isIsotropicSampling_coordVecMeasure 2
  have hM_int := integrable_rdPrecondMatrix_coordVecMeasure A
  have hA_inj : Function.Injective A.toEuclideanLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv; by_contra hv0
    have hq : v 0 ^ 2 + v 1 ^ 2 + (v 0 + v 1) ^ 2 = 0 := by
      have h0 : v.ofLp ⬝ᵥ A *ᵥ v.ofLp = 0 := by
        rw [show A *ᵥ v.ofLp = 0 from congrArg WithLp.ofLp hv, dotProduct_zero]
      simp only [A, dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h0
      linarith
    exact hv0 (by ext i; fin_cases i <;> simp [
      (by nlinarith [sq_nonneg (v 1), sq_nonneg (v 0 + v 1)] : v 0 = 0),
      (by nlinarith [sq_nonneg (v 0), sq_nonneg (v 0 + v 1)] : v 1 = 0)])
  have hAAt_pd : (A * Aᵀ).PosDef := by
    have hsym : Aᵀ = A := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
    rw [← hsym]; exact (posDef_transpose_mul_self_iff_injective A).mpr hA_inj
  have hAAt_pos := (isHermitian_self_mul_transpose_real A).posDef_iff_minEigenvalue_pos.mp hAAt_pd
  have hA_surj := (posDef_self_mul_transpose_iff_surjective A).mp hAAt_pd
  have hM_pd : (rdPrecondMatrix A μ).PosDef :=
    posDef_rdPrecondMatrix_coordVecMeasure A fun k h0 ↦ by
      have hk := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v k)
        (hA_inj (h0.trans (map_zero _).symm))
      simp at hk
  have hM_pos := (isHermitian_rdPrecondMatrix A μ).posDef_iff_minEigenvalue_pos.mp hM_pd
  have hAMA_pos := minEigenvalue_mul_rdPrecondMatrix_transpose_pos_of_surjective A μ hA_surj hM_pd
  have hb_mem := hA_surj b
  have hb_ne : b ≠ 0 := fun h0 ↦ by
    have h0' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp [b] at h0'
  have hsv_pos : 0 < A.minPosSingularValue ^ 2 := pow_pos (A.minPosSingularValue_pos_iff.mpr
    fun h0 ↦ by have h00 := congrFun (congrFun h0 0) 0; simp [A] at h00) 2
  let Ω := ℕ → EuclideanSpace ℝ (Fin 2)
  let P : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ μ
  let X : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun k ω ↦ ω k
  have hind :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have hX (k : ℕ) : HasLaw (X k) μ P :=
    ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) k⟩
  refine ⟨hiso, inferInstance, hM_int, hAAt_pos, hM_pos, hb_mem, hb_ne, hAMA_pos,
    (rd_linear_rate_bounds A μ 2 hAAt_pos).2, sub_lt_self 1 (mul_pos hM_pos hsv_pos),
    sub_lt_self 1 hAMA_pos, Ω, inferInstance, P, X, hind, hX, fun k ↦ ?_⟩
  simpa using integral_sq_residual_rdIter_le_of_mem_range A b 0 μ hind hX hM_int hb_mem k

/-- Underdetermined Rademacher joint witness: for `2 × 3` surjective `A = Matrix.of ![![2, 1, 1],
![1, 2, 0]]` with `m < d` and `μ = rademacherVecMeasure 3`, `M` exists, `M.PosDef`, and `0 <
λ_min(A * M * Aᵀ)`. -/
theorem rd_underdetermined_rademacher_witness :
    let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![2, 1, 1], ![1, 2, 0]]
    let μ : Measure (EuclideanSpace ℝ (Fin 3)) := rademacherVecMeasure 3
    Function.Surjective A.toEuclideanLin ∧
      (∀ i j : Fin 3, Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
        x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ) ∧
      (rdPrecondMatrix A μ).PosDef ∧
      0 < (isHermitian_mul_mul_transpose A (isHermitian_rdPrecondMatrix A μ)).minEigenvalue := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![2, 1, 1], ![1, 2, 0]]
  let μ : Measure (EuclideanSpace ℝ (Fin 3)) := rademacherVecMeasure 3
  have hAAt_pd : (A * Aᵀ).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_self_mul_transpose_real A)
      fun y hy ↦ ?_
    have hq : y ⬝ᵥ (A * Aᵀ) *ᵥ y = (2 * y 0 + y 1) ^ 2 + (y 0 + 2 * y 1) ^ 2 + y 0 ^ 2 := by
      simp [A, dotProduct, mulVec, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]; ring
    rw [star_trivial, hq]
    by_cases hy0 : y 0 = 0
    · have hy1 : y 1 ≠ 0 := fun h ↦ hy (by ext i; fin_cases i <;> simp [hy0, h])
      rw [hy0]
      simp only [mul_zero, zero_add, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      exact add_pos (sq_pos_iff.mpr hy1) (sq_pos_iff.mpr (mul_ne_zero two_ne_zero hy1))
    · have : 0 < y 0 ^ 2 := sq_pos_iff.mpr hy0
      linarith [sq_nonneg (2 * y 0 + y 1), sq_nonneg (y 0 + 2 * y 1)]
  have hA_surj : Function.Surjective A.toEuclideanLin :=
    (posDef_self_mul_transpose_iff_surjective A).mp hAAt_pd
  have hnoker : ∀ s : Fin 3 → Bool,
      A.toEuclideanLin (WithLp.toLp 2 fun i ↦ if s i then (1 : ℝ) else -1) ≠ 0 := fun s h0 ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    simp only [A, toEuclideanLin, toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.cons_val, PiLp.zero_apply] at h1
    cases h0b : s 0 <;> cases h1b : s 1 <;> simp [h0b, h1b] at h1 <;> norm_num at h1
  have hM_pd := posDef_rdPrecondMatrix_rademacherVecMeasure A hnoker
  exact ⟨hA_surj, integrable_rdPrecondMatrix_rademacherVecMeasure A, hM_pd,
    minEigenvalue_mul_rdPrecondMatrix_transpose_pos_of_surjective A μ hA_surj hM_pd⟩

/-- Overdetermined regime witness: for `3 × 2` tall matrix `A = Matrix.of ![![1, 0], ![0, 2], ![0,
0]]` (`d < m`) and `μ = coordVecMeasure 2`, `¬ (A * M * Aᵀ).PosDef` and `λ_min(A * M * Aᵀ) = 0`. -/
theorem rd_overdetermined_tall_witness :
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 2], ![0, 0]]
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) := coordVecMeasure 2
    ¬ (A * rdPrecondMatrix A μ * Aᵀ).PosDef ∧
      (isHermitian_mul_mul_transpose A (isHermitian_rdPrecondMatrix A μ)).minEigenvalue = 0 := by
  dsimp only
  let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 2], ![0, 0]]
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := coordVecMeasure 2
  exact ⟨not_posDef_mul_rdPrecondMatrix_transpose_of_lt A μ (by decide),
    minEigenvalue_mul_rdPrecondMatrix_transpose_eq_zero_of_lt A μ (by decide)
      (integrable_rdPrecondMatrix_coordVecMeasure A)⟩

end Witnesses

end Papers.arxiv_2306_01946

end

end
