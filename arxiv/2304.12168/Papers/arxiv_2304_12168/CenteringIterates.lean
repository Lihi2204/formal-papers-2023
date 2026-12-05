module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Chun Lau and Bahman Kalantari,
"On the Performance of a Novel Class of Linear System Solvers and Comparison with
State-of-The-Art Algorithms", arXiv:2304.12168 (v1), https://arxiv.org/abs/2304.12168.
Original paper copyright (c) 2023 Chun Lau and Bahman Kalantari, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2304_12168.CenteringOperators

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Centering Triangle Algorithm Solution Updates, Closed Forms, and Enhanced Steps

This module formalizes the primal solution updates, Examples 1 and 2, and Algorithm 1 of Sections
3.1 and 3.2 of Chun Lau and Bahman Kalantari, *"On the Performance of a Novel Class of Linear System
Solvers and Comparison with State-of-The-Art Algorithms"* (`arXiv:2304.12168v1`), under standard
Lean axioms:

1. **Mode 1 (`H = A`) and Mode 2 (`H = A * Aᵀ`) primal solution updates (`ctaSymmSolStep`,
   `ctaGenMatrix`, `ctaGenSolStep`)**: exact residual recurrences `b - A x'' = F_t(r)` and
   row-space increment invariance `x'' - x ∈ range Aᵀ`.
2. **Closed-form first-order (`t = 1`) and second-order (`t = 2`) steps (Example 1)**:
   `ctaStep1Coeff`, strict contraction `‖F_1(r)‖ < ‖r‖` when `H r ≠ 0`, normal-equation optimality
   when `H r_0 = 0`, and Cramer formulas for `α_{2,1}(r)` and `α_{2,2}(r)`.
3. **Algorithm 1 sequences, enhanced updates, and Example 2 analysis (`IsCTAStopped`,
   `ctaResidualSeq`, `ctaSymmSolSeq`, `ctaGenSolSeq`, `ctaSymmEnhancedStep`,
   `ctaGenEnhancedStep`, `ctaSymmPrintedEx2Enhanced`, `ctaPrintedEx2Enhanced`)**: normal-equation
   error bounds for Equation (11) and `Fin 3` counterexamples separating Equation (11) from
   both branches of printed Equation (14).

## Main declarations

- `Papers.arxiv_2304_12168.ctaSymmSolStep`, `Papers.arxiv_2304_12168.ctaGenMatrix`,
  `Papers.arxiv_2304_12168.ctaGenSolStep`, `Papers.arxiv_2304_12168.ctaStep1Coeff`,
  `Papers.arxiv_2304_12168.ctaResidualStep_one`,
  `Papers.arxiv_2304_12168.norm_ctaResidualStep_one_lt_of_toEuclideanLin_ne_zero`,
  `Papers.arxiv_2304_12168.ctaAlpha_two_zero_of_det_ne_zero`,
  `Papers.arxiv_2304_12168.ctaAlpha_two_one_of_det_ne_zero`.
- `Papers.arxiv_2304_12168.IsCTAStopped`, `Papers.arxiv_2304_12168.ctaResidualSeq`,
  `Papers.arxiv_2304_12168.ctaSymmSolSeq`, `Papers.arxiv_2304_12168.ctaGenSolSeq`,
  `Papers.arxiv_2304_12168.ctaSymmEnhancedStep`, `Papers.arxiv_2304_12168.ctaGenEnhancedStep`,
  `Papers.arxiv_2304_12168.norm_normal_ctaSymmEnhancedStep_le`,
  `Papers.arxiv_2304_12168.norm_normal_ctaGenEnhancedStep_le`,
  `Papers.arxiv_2304_12168.ctaSymmPrintedEx2Enhanced`,
  `Papers.arxiv_2304_12168.ctaPrintedEx2Enhanced`,
  `Papers.arxiv_2304_12168.ctaSymmPrintedEx2Enhanced_counterexample_fin_three`,
  `Papers.arxiv_2304_12168.ctaPrintedEx2Enhanced_counterexample_fin_three`.

## Source correspondence

- `main.tex` (`arXiv:2304.12168v1`), Sections 3.1–3.2:
  - Equation (7) (`\label{CTAGEN7A}`, lines 280–285): `ctaSymmSolStep`, `ctaGenMatrix`,
    `ctaGenSolStep`, `linearResidual_ctaSymmSolStep`, `linearResidual_ctaGenSolStep`.
  - Example 1 (`\label{exam1}`, lines 287–300): `ctaStep1Coeff`,
    `ctaAlpha_one_zero`, `ctaResidualStep_one`,
    `norm_ctaResidualStep_one_lt_of_toEuclideanLin_ne_zero`,
    `normal_eq_of_mul_transpose_self_linearResidual_eq_zero`,
    `normal_eq_of_posSemidef_linearResidual_eq_zero`, `ctaResidualStep_two`,
    `ctaAlpha_two_zero_of_det_ne_zero`, `ctaAlpha_two_one_of_det_ne_zero`.
  - Algorithm 1 & Equation (11) (`\label{widehatxB}`, lines 307–333):
    `IsCTAStopped`, `ctaResidualSeq`, `ctaSymmSolSeq`, `ctaGenSolSeq`, `ctaSymmEnhancedStep`,
    `ctaGenEnhancedStep`, `norm_normal_ctaSymmEnhancedStep_le`, `norm_normal_ctaGenEnhancedStep_le`.
  - Example 2 (`\label{CTAx2}`, lines 335–359):
    `norm_normal_ctaSymmEnhancedStep_one_le`, `norm_normal_ctaGenEnhancedStep_one_le`,
    `ctaSymmPrintedEx2Enhanced`, `ctaPrintedEx2Enhanced`,
    `ctaSymmPrintedEx2Enhanced_counterexample_fin_three`,
    `ctaPrintedEx2Enhanced_counterexample_fin_three`.

## Formalization notes

- **Example 2, Equation (14) (`\label{CTAx2pp}`, Section 3.2, lines 349–354)**: For `t = 2` and
  `j = 1`, specializing Equation (11) yields
  `x̂'' = x' + α_{1,1}(r') r'` (`H = A`, `ctaSymmEnhancedStep`) and
  `x̂'' = x' + α_{1,1}(r') Aᵀ r'` (`H = A Aᵀ`, `ctaGenEnhancedStep`), satisfying
  `b - A x̂'' = F_1(r')` (`norm_normal_ctaSymmEnhancedStep_one_le`,
  `norm_normal_ctaGenEnhancedStep_one_le`). In Example 2, Equation (14) writes
  `x'' + α_{1,1}(F_1(r')) F_1(r')` (`ctaSymmPrintedEx2Enhanced`, `H = A`) and
  `x'' + α_{1,1}(F_1(r')) Aᵀ F_1(r')` (`ctaPrintedEx2Enhanced`, `H = A Aᵀ`), adding a step from
  `F_1(r')` onto `x''` rather than `x'`. On `A = diag(1, 3, 0)`, `x' = 0`, and
  `b = (3/10, 1/10, 5)`:
  - For `H = A Aᵀ` and `ε = 3/25` (`ctaPrintedEx2Enhanced_counterexample_fin_three`),
    `F_1(r')ᵀ H F_1(r') ≤ ε` holds while `ctaPrintedEx2Enhanced` violates
    `‖Aᵀ A x̂'' - Aᵀ b‖ ≤ √ε`.
  - For `H = A` and `ε = 1/25` (`ctaSymmPrintedEx2Enhanced_counterexample_fin_three`),
    `F_1(r')ᵀ A F_1(r') ≤ ε` holds while `ctaSymmPrintedEx2Enhanced` violates
    `‖Aᵀ A x̂'' - Aᵀ b‖ ≤ √ε ‖A‖^{1/2}`.
-/

@[expose] public section

namespace Papers.arxiv_2304_12168

open Matrix Polynomial
open scoped Matrix ComplexOrder InnerProductSpace

private lemma isSymm_of_posSemidef_real {k : Type*} {H : Matrix k k ℝ} (hH : H.PosSemidef) :
    H.IsSymm := by
  rw [IsSymm, ← conjTranspose_eq_transpose_of_trivial, hH.isHermitian.eq]

/-! ### CTA Solution Updates in Symmetric PSD and General Rectangular Modes -/

section SolutionUpdates

section SymmMode

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Symmetric CTA solution update (`H = A`):
$x'' = x + \sum_{i=0}^{t-1} \alpha_{t,i}(r) A^i r$. -/
noncomputable def ctaSymmSolStep (A : Matrix m m ℝ) (t : ℕ)
    (x r : EuclideanSpace ℝ m) : EuclideanSpace ℝ m :=
  x + ∑ i : Fin t, ctaAlpha A r t i • (A ^ (i : ℕ)).toEuclideanLin r
/-- Definitional unfolding of `ctaSymmSolStep`. -/
theorem ctaSymmSolStep_def (A : Matrix m m ℝ) (t : ℕ) (x r : EuclideanSpace ℝ m) :
    ctaSymmSolStep A t x r =
      x + ∑ i : Fin t, ctaAlpha A r t i • (A ^ (i : ℕ)).toEuclideanLin r := rfl
@[simp, grind =] theorem ctaSymmSolStep_zero_order (A : Matrix m m ℝ) (x r : EuclideanSpace ℝ m) :
    ctaSymmSolStep A 0 x r = x := by simp [ctaSymmSolStep_def]
@[simp, grind =] theorem ctaSymmSolStep_zero_residual (A : Matrix m m ℝ) (t : ℕ)
    (x : EuclideanSpace ℝ m) : ctaSymmSolStep A t x 0 = x := by simp [ctaSymmSolStep_def]
/-- **Residual preservation for symmetric CTA (`H = A`).** Setting `r = A.linearResidual b x`,
the updated solution `x'' = ctaSymmSolStep A t x r` has residual $b - A x'' = F_t(r)$. -/
theorem linearResidual_ctaSymmSolStep (A : Matrix m m ℝ) (t : ℕ)
    (b x : EuclideanSpace ℝ m) :
    A.linearResidual b (ctaSymmSolStep A t x (A.linearResidual b x)) =
      ctaResidualStep A t (A.linearResidual b x) := by
  rw [linearResidual_def, ctaSymmSolStep_def, map_add, map_sum, sub_add_eq_sub_sub,
    ← linearResidual_def, ctaResidualStep_eq_sub_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, ← pow_succ']
end SymmMode

section GenMatrixBasic
variable {m n : Type*} [Fintype n]
/-- The symmetric positive semidefinite CTA operator matrix $H = A A^T \in \mathbb{R}^{m \times m}$
associated with a general rectangular matrix `A : Matrix m n ℝ`. -/
noncomputable def ctaGenMatrix (A : Matrix m n ℝ) : Matrix m m ℝ := A * Aᵀ
/-- Definitional unfolding of `ctaGenMatrix`. -/
theorem ctaGenMatrix_def (A : Matrix m n ℝ) : ctaGenMatrix A = A * Aᵀ := rfl
/-- `ctaGenMatrix A` (`A * Aᵀ`) is symmetric for every `A : Matrix m n ℝ`. -/
theorem isSymm_ctaGenMatrix (A : Matrix m n ℝ) : (ctaGenMatrix A).IsSymm := by
  rw [IsSymm, ctaGenMatrix_def, transpose_mul, transpose_transpose]
/-- `ctaGenMatrix A` (`A * Aᵀ`) is symmetric positive semidefinite for every `A : Matrix m n ℝ`. -/
theorem posSemidef_ctaGenMatrix [Finite m] (A : Matrix m n ℝ) : (ctaGenMatrix A).PosSemidef := by
  rw [ctaGenMatrix_def, ← conjTranspose_eq_transpose_of_trivial]
  exact posSemidef_self_mul_conjTranspose A
end GenMatrixBasic

section GenMode
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
/-- First-order moment identity $\phi_1(r) = r^T (A A^T) r = \|A^T r\|^2$ for `H = A * Aᵀ`. -/
theorem ctaMoment_one_mul_transpose_self (A : Matrix m n ℝ) (r : EuclideanSpace ℝ m) :
    ctaMoment (A * Aᵀ) r 1 = ‖Aᵀ.toEuclideanLin r‖ ^ 2 := by
  classical
  have hmul : A * Aᵀ = (Aᵀ)ᴴ * (1 : Matrix n n ℝ) * Aᵀ := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose, Matrix.mul_one]
  rw [ctaMoment_one_eq_inner, hmul, ← inner_toEuclideanLin_toEuclideanLin, toEuclideanLin,
    toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq]
/-- General rectangular CTA solution update (`H = A * Aᵀ`):
$x'' = x + \sum_{i=0}^{t-1} \alpha_{t,i}(r) A^T (A A^T)^i r$. -/
noncomputable def ctaGenSolStep (A : Matrix m n ℝ) (t : ℕ)
    (x : EuclideanSpace ℝ n) (r : EuclideanSpace ℝ m) : EuclideanSpace ℝ n :=
  x + ∑ i : Fin t,
    ctaAlpha (A * Aᵀ) r t i • Aᵀ.toEuclideanLin (((A * Aᵀ) ^ (i : ℕ)).toEuclideanLin r)
/-- Definitional unfolding of `ctaGenSolStep`. -/
theorem ctaGenSolStep_def (A : Matrix m n ℝ) (t : ℕ)
    (x : EuclideanSpace ℝ n) (r : EuclideanSpace ℝ m) :
    ctaGenSolStep A t x r =
      x + ∑ i : Fin t,
        ctaAlpha (A * Aᵀ) r t i • Aᵀ.toEuclideanLin (((A * Aᵀ) ^ (i : ℕ)).toEuclideanLin r) := rfl
@[simp, grind =] theorem ctaGenSolStep_zero_order (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n)
    (r : EuclideanSpace ℝ m) : ctaGenSolStep A 0 x r = x := by simp [ctaGenSolStep_def]
@[simp, grind =] theorem ctaGenSolStep_zero_residual (A : Matrix m n ℝ) (t : ℕ)
    (x : EuclideanSpace ℝ n) : ctaGenSolStep A t x 0 = x := by simp [ctaGenSolStep_def]
/-- **Row-space increment invariance.** The update increment `ctaGenSolStep A t x r - x` always
lies in `LinearMap.range Aᵀ.toEuclideanLin`. -/
theorem ctaGenSolStep_sub_mem_range_transpose (A : Matrix m n ℝ) (t : ℕ)
    (x : EuclideanSpace ℝ n) (r : EuclideanSpace ℝ m) :
    ctaGenSolStep A t x r - x ∈ LinearMap.range Aᵀ.toEuclideanLin := by
  refine ⟨∑ i : Fin t, ctaAlpha (A * Aᵀ) r t i • ((A * Aᵀ) ^ (i : ℕ)).toEuclideanLin r, ?_⟩
  rw [ctaGenSolStep_def, add_sub_cancel_left, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
/-- **Residual preservation for rectangular CTA (`H = A * Aᵀ`).** Setting
`r = A.linearResidual b x`, the updated solution `x'' = ctaGenSolStep A t x r` has residual
$b - A x'' = F_t(r)$ with respect to $H = A A^T$. -/
theorem linearResidual_ctaGenSolStep [DecidableEq n] (A : Matrix m n ℝ) (t : ℕ)
    (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    A.linearResidual b (ctaGenSolStep A t x (A.linearResidual b x)) =
      ctaResidualStep (A * Aᵀ) t (A.linearResidual b x) := by
  rw [linearResidual_def, ctaGenSolStep_def, map_add, map_sum, sub_add_eq_sub_sub,
    ← linearResidual_def, ctaResidualStep_eq_sub_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]; congr 1; apply WithLp.ofLp_injective 2
  change A *ᵥ (Aᵀ *ᵥ (((A * Aᵀ) ^ (i : ℕ)) *ᵥ _)) = ((A * Aᵀ) ^ ((i : ℕ) + 1)) *ᵥ _
  rw [mulVec_mulVec, mulVec_mulVec, ← pow_succ']
end GenMode
end SolutionUpdates

/-! ### Closed-Form First-Order (`t = 1`) and Second-Order (`t = 2`) Operators -/

section ExampleOne
section OrderOneAndTwo
variable {m : Type*} [Fintype m] [DecidableEq m]
/-- The closed-form first-order CTA step size
$\alpha_{1,1}(r) = \phi_1(r) / \phi_2(r) = (r^T H r) / (r^T H^2 r)$, evaluating to `0` when
$\phi_2(r) = 0$. -/
noncomputable def ctaStep1Coeff (H : Matrix m m ℝ) (r : EuclideanSpace ℝ m) : ℝ :=
  ctaMoment H r 1 / ctaMoment H r 2
/-- Definitional unfolding of `ctaStep1Coeff`. -/
theorem ctaStep1Coeff_def (H : Matrix m m ℝ) (r : EuclideanSpace ℝ m) :
    ctaStep1Coeff H r = ctaMoment H r 1 / ctaMoment H r 2 := rfl
@[simp, grind =] theorem ctaStep1Coeff_zero_vec (H : Matrix m m ℝ) : ctaStep1Coeff H 0 = 0 := by
  simp [ctaStep1Coeff_def]

/-- **Closed-form `t = 1` CTA coefficient.** For every symmetric matrix `H` and every vector `r`
(including $H r = 0$), `ctaAlpha H r 1 0 = ctaStep1Coeff H r`. -/
theorem ctaAlpha_one_zero {H : Matrix m m ℝ} (hH : H.IsSymm) (r : EuclideanSpace ℝ m) :
    ctaAlpha H r 1 0 = ctaStep1Coeff H r := by
  rcases eq_or_ne (H.toEuclideanLin r) 0 with hr0 | hr_ne
  · have hr_mul : H *ᵥ r.ofLp = 0 := congrArg (WithLp.ofLp (p := 2)) hr0
    have hB0 : ctaKrylovMatrix H r 1 = 0 := by
      ext i j; fin_cases j; simp [ctaKrylovMatrix_apply, hr_mul]
    rw [ctaAlpha_def, hB0, pinv_zero, map_zero, LinearMap.zero_apply, PiLp.zero_apply,
      ctaStep1Coeff_def, ctaMoment_two_eq_norm_sq hH r, hr0, norm_zero, sq, mul_zero, div_zero]
  · have hφ2_pos : 0 < ctaMoment H r 2 := by
      rw [ctaMoment_two_eq_norm_sq hH r]; exact sq_pos_of_pos (norm_pos_iff.mpr hr_ne)
    have haux := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
      (ctaHankelMatrix_toEuclideanLin_ctaAlpha hH r 1)
    change ((ctaHankelMatrix H r 1) *ᵥ (ctaAlpha H r 1).ofLp) 0 = ctaMomentVec H r 1 0 at haux
    simp only [mulVec, dotProduct, Fin.sum_univ_one, Fin.val_zero, ctaHankelMatrix_apply,
      ctaMomentVec_apply, zero_add] at haux
    rw [ctaStep1Coeff_def, eq_div_iff hφ2_pos.ne']; linarith

/-- **Closed-form `t = 1` CTA residual step.** For every symmetric matrix `H` and vector `r`,
$F_1(r) = r - \alpha_{1,1}(r) H r$. -/
theorem ctaResidualStep_one {H : Matrix m m ℝ} (hH : H.IsSymm) (r : EuclideanSpace ℝ m) :
    ctaResidualStep H 1 r = r - ctaStep1Coeff H r • H.toEuclideanLin r := by
  rw [ctaResidualStep_eq_sub_sum, Fin.sum_univ_one, Fin.val_zero, zero_add, pow_one,
    ctaAlpha_one_zero hH r]

/-- **Exact squared-norm identity for `F_1(r)`.** For every symmetric matrix `H` and vector `r`,
$\|F_1(r)\|^2 = \|r\|^2 - \phi_1(r)^2 / \phi_2(r)$. -/
theorem norm_ctaResidualStep_one_sq {H : Matrix m m ℝ} (hH : H.IsSymm) (r : EuclideanSpace ℝ m) :
    ‖ctaResidualStep H 1 r‖ ^ 2 = ‖r‖ ^ 2 - (ctaMoment H r 1) ^ 2 / ctaMoment H r 2 := by
  have hpyth := norm_sq_eq_norm_ctaResidualStep_sq_add H 1 r
  have hB : (ctaKrylovMatrix H r 1).toEuclideanLin (ctaAlpha H r 1) =
      ctaStep1Coeff H r • H.toEuclideanLin r := by
    rw [toEuclideanLin_ctaKrylovMatrix, Fin.sum_univ_one, Fin.val_zero, zero_add, pow_one,
      ctaAlpha_one_zero hH r]
  have hterm : ‖ctaStep1Coeff H r • H.toEuclideanLin r‖ ^ 2 =
      (ctaMoment H r 1) ^ 2 / ctaMoment H r 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← ctaMoment_two_eq_norm_sq hH r,
      ctaStep1Coeff_def]
    rcases eq_or_ne (ctaMoment H r 2) 0 with h0 | hne
    · simp [h0]
    · field_simp [hne]
  rw [hB, hterm] at hpyth; linarith

/-- When `H` is positive semidefinite and `H.toEuclideanLin r ≠ 0`, $\phi_1(r) > 0$. -/
theorem ctaMoment_one_pos_of_toEuclideanLin_ne_zero {H : Matrix m m ℝ} (hH : H.PosSemidef)
    {r : EuclideanSpace ℝ m} (hr : H.toEuclideanLin r ≠ 0) : 0 < ctaMoment H r 1 :=
  lt_of_le_of_ne (ctaMoment_posSemidef_nonneg hH r 1)
    (Ne.symm fun h0 ↦ hr ((ctaMoment_one_eq_zero_iff hH r).mp h0))

/-- When `H` is symmetric and `H.toEuclideanLin r ≠ 0`, $\phi_2(r) > 0$. -/
theorem ctaMoment_two_pos_of_toEuclideanLin_ne_zero {H : Matrix m m ℝ} (hH : H.IsSymm)
    {r : EuclideanSpace ℝ m} (hr : H.toEuclideanLin r ≠ 0) : 0 < ctaMoment H r 2 := by
  rw [ctaMoment_two_eq_norm_sq hH r]; exact sq_pos_of_pos (norm_pos_iff.mpr hr)

/-- When `H` is positive semidefinite and `H.toEuclideanLin r ≠ 0`, $\alpha_{1,1}(r) > 0$. -/
theorem ctaStep1Coeff_pos_of_toEuclideanLin_ne_zero {H : Matrix m m ℝ} (hH : H.PosSemidef)
    {r : EuclideanSpace ℝ m} (hr : H.toEuclideanLin r ≠ 0) : 0 < ctaStep1Coeff H r :=
  div_pos (ctaMoment_one_pos_of_toEuclideanLin_ne_zero hH hr)
    (ctaMoment_two_pos_of_toEuclideanLin_ne_zero (isSymm_of_posSemidef_real hH) hr)

/-- **Strict residual decrease of `F_1`.** When `H` is positive semidefinite and $H r \ne 0$,
$\|F_1(r)\| < \|r\|$. -/
theorem norm_ctaResidualStep_one_lt_of_toEuclideanLin_ne_zero {H : Matrix m m ℝ}
    (hH : H.PosSemidef) {r : EuclideanSpace ℝ m} (hr : H.toEuclideanLin r ≠ 0) :
    ‖ctaResidualStep H 1 r‖ < ‖r‖ := by
  have hH_symm := isSymm_of_posSemidef_real hH
  have hdec : 0 < (ctaMoment H r 1) ^ 2 / ctaMoment H r 2 :=
    div_pos (sq_pos_of_pos (ctaMoment_one_pos_of_toEuclideanLin_ne_zero hH hr))
      (ctaMoment_two_pos_of_toEuclideanLin_ne_zero hH_symm hr)
  have hsq : ‖ctaResidualStep H 1 r‖ ^ 2 < ‖r‖ ^ 2 := by
    rw [norm_ctaResidualStep_one_sq hH_symm r]; linarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq

/-- For any order `t ≥ 1`, if `H` is positive semidefinite and $H r \ne 0$, then
$\|F_t(r)\| < \|r\|$. -/
theorem norm_ctaResidualStep_lt_of_toEuclideanLin_ne_zero {H : Matrix m m ℝ}
    (hH : H.PosSemidef) {t : ℕ} (ht : 1 ≤ t) {r : EuclideanSpace ℝ m}
    (hr : H.toEuclideanLin r ≠ 0) : ‖ctaResidualStep H t r‖ < ‖r‖ :=
  (norm_ctaResidualStep_anti H r ht).trans_lt
    (norm_ctaResidualStep_one_lt_of_toEuclideanLin_ne_zero hH hr)

/-- **Second-order CTA residual expansion.** -/
theorem ctaResidualStep_two (H : Matrix m m ℝ) (r : EuclideanSpace ℝ m) :
    ctaResidualStep H 2 r =
      r - ctaAlpha H r 2 0 • H.toEuclideanLin r -
        ctaAlpha H r 2 1 • (H ^ 2).toEuclideanLin r := by
  rw [ctaResidualStep_eq_sub_sum, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, zero_add, pow_one,
    sub_sub]

private lemma ctaHankelMatrix_two_eqs {H : Matrix m m ℝ} (hH : H.IsSymm)
    (r : EuclideanSpace ℝ m) :
    ctaMoment H r 2 * ctaAlpha H r 2 0 + ctaMoment H r 3 * ctaAlpha H r 2 1 = ctaMoment H r 1 ∧
      ctaMoment H r 3 * ctaAlpha H r 2 0 + ctaMoment H r 4 * ctaAlpha H r 2 1 =
        ctaMoment H r 2 := by
  have haux := ctaHankelMatrix_toEuclideanLin_ctaAlpha hH r 2
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) haux
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) haux
  change ((ctaHankelMatrix H r 2) *ᵥ (ctaAlpha H r 2).ofLp) 0 = ctaMomentVec H r 2 0 at h0
  change ((ctaHankelMatrix H r 2) *ᵥ (ctaAlpha H r 2).ofLp) 1 = ctaMomentVec H r 2 1 at h1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
    ctaHankelMatrix_apply, ctaMomentVec_apply] at h0 h1
  exact ⟨h0, h1⟩

/-- **Cramer formula for the first `t = 2` CTA coefficient.** When `H` is symmetric and
$\phi_2(r)\phi_4(r) - \phi_3(r)^2 \ne 0$,
$\alpha_{2,1}(r) = (\phi_1\phi_4 - \phi_2\phi_3) / (\phi_2\phi_4 - \phi_3^2)$. -/
theorem ctaAlpha_two_zero_of_det_ne_zero {H : Matrix m m ℝ} (hH : H.IsSymm)
    {r : EuclideanSpace ℝ m}
    (hdet : ctaMoment H r 2 * ctaMoment H r 4 - (ctaMoment H r 3) ^ 2 ≠ 0) :
    ctaAlpha H r 2 0 =
      (ctaMoment H r 1 * ctaMoment H r 4 - ctaMoment H r 2 * ctaMoment H r 3) /
        (ctaMoment H r 2 * ctaMoment H r 4 - (ctaMoment H r 3) ^ 2) := by
  obtain ⟨h0, h1⟩ := ctaHankelMatrix_two_eqs hH r
  rw [eq_div_iff hdet]
  linear_combination (ctaMoment H) r 4 * h0 - ctaMoment H r 3 * h1

/-- **Cramer formula for the second `t = 2` CTA coefficient.** When `H` is symmetric and
$\phi_2(r)\phi_4(r) - \phi_3(r)^2 \ne 0$,
$\alpha_{2,2}(r) = (\phi_2^2 - \phi_1\phi_3) / (\phi_2\phi_4 - \phi_3^2)$. -/
theorem ctaAlpha_two_one_of_det_ne_zero {H : Matrix m m ℝ} (hH : H.IsSymm)
    {r : EuclideanSpace ℝ m}
    (hdet : ctaMoment H r 2 * ctaMoment H r 4 - (ctaMoment H r 3) ^ 2 ≠ 0) :
    ctaAlpha H r 2 1 =
      ((ctaMoment H r 2) ^ 2 - ctaMoment H r 1 * ctaMoment H r 3) /
        (ctaMoment H r 2 * ctaMoment H r 4 - (ctaMoment H r 3) ^ 2) := by
  obtain ⟨h0, h1⟩ := ctaHankelMatrix_two_eqs hH r
  rw [eq_div_iff hdet]
  linear_combination (ctaMoment H) r 2 * h1 - ctaMoment H r 3 * h0

end OrderOneAndTwo

section ZeroResidualNormalEq

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- For rectangular CTA (`H = A * Aᵀ`), $(A A^T) r_0 = 0$ implies $A^T r_0 = 0$. -/
theorem transpose_toEuclideanLin_eq_zero_of_mul_transpose_self {A : Matrix m n ℝ}
    {r₀ : EuclideanSpace ℝ m} (h : (A * Aᵀ).toEuclideanLin r₀ = 0) :
    Aᵀ.toEuclideanLin r₀ = 0 := by
  have hnorm : ‖Aᵀ.toEuclideanLin r₀‖ ^ 2 = 0 := by
    rw [← ctaMoment_one_mul_transpose_self, ctaMoment_one_eq_inner, h, inner_zero_right]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

/-- For rectangular CTA (`H = A * Aᵀ`), if $(A A^T)(b - A x_0) = 0$, then `x₀` solves the normal
equation $A^T A x_0 = A^T b$. -/
theorem normal_eq_of_mul_transpose_self_linearResidual_eq_zero {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {x₀ : EuclideanSpace ℝ n}
    (h : (A * Aᵀ).toEuclideanLin (A.linearResidual b x₀) = 0) :
    (Aᵀ * A).toEuclideanLin x₀ = Aᵀ.toEuclideanLin b := by
  have hAT : Aᵀ.toEuclideanLin (A.linearResidual b x₀) = 0 :=
    transpose_toEuclideanLin_eq_zero_of_mul_transpose_self h
  rw [linearResidual_def, map_sub, toEuclideanLin, ← LinearMap.comp_apply,
    ← toLpLin_mul_same] at hAT
  exact (sub_eq_zero.mp hAT).symm
/-- For symmetric CTA (`H = A`), if `A : Matrix m m ℝ` is positive semidefinite and
$A(b - A x_0) = 0$, then `x₀` solves the normal equation $A^T A x_0 = A^T b$. -/
theorem normal_eq_of_posSemidef_linearResidual_eq_zero {A : Matrix m m ℝ} (hA : A.PosSemidef)
    {b x₀ : EuclideanSpace ℝ m} (h : A.toEuclideanLin (A.linearResidual b x₀) = 0) :
    (Aᵀ * A).toEuclideanLin x₀ = Aᵀ.toEuclideanLin b := by
  rw [(isSymm_of_posSemidef_real hA).eq]
  rw [linearResidual_def, map_sub, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same] at h
  exact (sub_eq_zero.mp h).symm
/-- For symmetric CTA (`H = A`), if `A : Matrix m m ℝ` is positive semidefinite and
$r_0^T A r_0 = 0$ for $r_0 = b - A x_0$, then `x₀` solves the normal equation
$A^T A x_0 = A^T b$. -/
theorem normal_eq_of_posSemidef_ctaMoment_one_eq_zero {A : Matrix m m ℝ} (hA : A.PosSemidef)
    {b x₀ : EuclideanSpace ℝ m} (h : ctaMoment A (A.linearResidual b x₀) 1 = 0) :
    (Aᵀ * A).toEuclideanLin x₀ = Aᵀ.toEuclideanLin b :=
  normal_eq_of_posSemidef_linearResidual_eq_zero hA ((ctaMoment_one_eq_zero_iff hA _).mp h)
end ZeroResidualNormalEq
end ExampleOne

/-! ### Iterated CTA Sequences and Enhanced CTA Updates -/

section IteratedAndEnhanced
section ResidualSeqAndSymm
variable {m : Type*} [Fintype m] [DecidableEq m]
/-- The CTA stopping condition $\|r\| \le \varepsilon \vee r^T H r \le \varepsilon$. -/
def IsCTAStopped (H : Matrix m m ℝ) (ε : ℝ) (r : EuclideanSpace ℝ m) : Prop :=
  ‖r‖ ≤ ε ∨ ctaMoment H r 1 ≤ ε
/-- Definitional unfolding of `IsCTAStopped`. -/
theorem isCTAStopped_def (H : Matrix m m ℝ) (ε : ℝ) (r : EuclideanSpace ℝ m) :
    IsCTAStopped H ε r ↔ ‖r‖ ≤ ε ∨ ctaMoment H r 1 ≤ ε := Iff.rfl
@[simp, grind =] theorem isCTAStopped_iff {H : Matrix m m ℝ} {ε : ℝ} {r : EuclideanSpace ℝ m} :
    IsCTAStopped H ε r ↔ ‖r‖ ≤ ε ∨ ctaMoment H r 1 ≤ ε := Iff.rfl

/-- The iterated CTA residual sequence $r_k = F_t^{\circ k}(r_0)$. -/
noncomputable def ctaResidualSeq (H : Matrix m m ℝ) (t : ℕ)
    (r₀ : EuclideanSpace ℝ m) (k : ℕ) : EuclideanSpace ℝ m :=
  (ctaResidualStep H t)^[k] r₀
/-- Definitional unfolding of `ctaResidualSeq`. -/
theorem ctaResidualSeq_def (H : Matrix m m ℝ) (t : ℕ) (r₀ : EuclideanSpace ℝ m) (k : ℕ) :
    ctaResidualSeq H t r₀ k = (ctaResidualStep H t)^[k] r₀ := rfl
@[simp, grind =] theorem ctaResidualSeq_zero (H : Matrix m m ℝ) (t : ℕ) (r₀ : EuclideanSpace ℝ m) :
    ctaResidualSeq H t r₀ 0 = r₀ := rfl
@[simp, grind =] theorem ctaResidualSeq_succ (H : Matrix m m ℝ) (t : ℕ) (r₀ : EuclideanSpace ℝ m)
    (k : ℕ) : ctaResidualSeq H t r₀ (k + 1) = ctaResidualStep H t (ctaResidualSeq H t r₀ k) :=
  Function.iterate_succ_apply' _ k r₀
@[simp, grind =] theorem ctaResidualSeq_zero_vec (H : Matrix m m ℝ) (t k : ℕ) :
    ctaResidualSeq H t 0 k = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]
@[simp, grind =] theorem ctaResidualSeq_smul (H : Matrix m m ℝ) (t : ℕ) (c : ℝ)
    (r₀ : EuclideanSpace ℝ m) (k : ℕ) :
    ctaResidualSeq H t (c • r₀) k = c • ctaResidualSeq H t r₀ k := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]
/-- Norm monotonicity $\|r_k\|$ of the CTA residual sequence `ctaResidualSeq H t r₀`. -/
theorem norm_ctaResidualSeq_anti (H : Matrix m m ℝ) (t : ℕ) (r₀ : EuclideanSpace ℝ m) :
    Antitone (fun k ↦ ‖ctaResidualSeq H t r₀ k‖) :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [ctaResidualSeq_succ]; exact norm_ctaResidualStep_le_norm H t _
/-- Kernel-shift equivariance $F_t^{\circ k}(r_0 + r_1) = r_0 + F_t^{\circ k}(r_1)$ for symmetric
`H` and $H r_0 = 0$. -/
theorem ctaResidualSeq_add_left_of_toEuclideanLin_eq_zero {H : Matrix m m ℝ} (hH : H.IsSymm)
    {r₀ : EuclideanSpace ℝ m} (hr₀ : H.toEuclideanLin r₀ = 0)
    (r₁ : EuclideanSpace ℝ m) (t k : ℕ) :
    ctaResidualSeq H t (r₀ + r₁) k = r₀ + ctaResidualSeq H t r₁ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ctaResidualSeq_succ, ctaResidualSeq_succ, ih,
      ctaResidualStep_add_left_of_toEuclideanLin_eq_zero hH hr₀]

/-- Symmetric CTA iterated solution sequence $\{x_k\}$ (`H = A`). -/
noncomputable def ctaSymmSolSeq (A : Matrix m m ℝ) (b x₀ : EuclideanSpace ℝ m)
    (t : ℕ) : ℕ → EuclideanSpace ℝ m
  | 0 => x₀
  | k + 1 =>
    let xk := ctaSymmSolSeq A b x₀ t k
    ctaSymmSolStep A t xk (A.linearResidual b xk)
@[simp, grind =] theorem ctaSymmSolSeq_zero (A : Matrix m m ℝ) (b x₀ : EuclideanSpace ℝ m)
    (t : ℕ) : ctaSymmSolSeq A b x₀ t 0 = x₀ := rfl
@[simp, grind =] theorem ctaSymmSolSeq_succ (A : Matrix m m ℝ) (b x₀ : EuclideanSpace ℝ m)
    (t k : ℕ) : ctaSymmSolSeq A b x₀ t (k + 1) =
      ctaSymmSolStep A t (ctaSymmSolSeq A b x₀ t k)
        (A.linearResidual b (ctaSymmSolSeq A b x₀ t k)) := rfl
/-- **Residual recurrence for symmetric CTA.** At every iteration `k`,
`A.linearResidual b (ctaSymmSolSeq A b x₀ t k) = ctaResidualSeq A t (A.linearResidual b x₀) k`. -/
theorem linearResidual_ctaSymmSolSeq (A : Matrix m m ℝ) (b x₀ : EuclideanSpace ℝ m) (t k : ℕ) :
    A.linearResidual b (ctaSymmSolSeq A b x₀ t k) =
      ctaResidualSeq A t (A.linearResidual b x₀) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ctaSymmSolSeq_succ, linearResidual_ctaSymmSolStep, ih, ctaResidualSeq_succ]

/-- Symmetric enhanced CTA solution update (`H = A`):
$\widehat{x}'' = x + \sum_{i=0}^{j-1} \alpha_{1,1}(F_1^{\circ i}(r)) F_1^{\circ i}(r)$. -/
noncomputable def ctaSymmEnhancedStep (A : Matrix m m ℝ) (j : ℕ)
    (x r : EuclideanSpace ℝ m) : EuclideanSpace ℝ m :=
  x + ∑ i ∈ Finset.range j,
    ctaStep1Coeff A (ctaResidualSeq A 1 r i) • ctaResidualSeq A 1 r i
/-- Definitional unfolding of `ctaSymmEnhancedStep`. -/
theorem ctaSymmEnhancedStep_def (A : Matrix m m ℝ) (j : ℕ) (x r : EuclideanSpace ℝ m) :
    ctaSymmEnhancedStep A j x r =
      x + ∑ i ∈ Finset.range j,
        ctaStep1Coeff A (ctaResidualSeq A 1 r i) • ctaResidualSeq A 1 r i := rfl
@[simp, grind =] theorem ctaSymmEnhancedStep_zero (A : Matrix m m ℝ) (x r : EuclideanSpace ℝ m) :
    ctaSymmEnhancedStep A 0 x r = x := by simp [ctaSymmEnhancedStep_def]
/-- One-step index recurrence for `ctaSymmEnhancedStep`. -/
theorem ctaSymmEnhancedStep_succ (A : Matrix m m ℝ) (j : ℕ) (x r : EuclideanSpace ℝ m) :
    ctaSymmEnhancedStep A (j + 1) x r =
      ctaSymmEnhancedStep A j x r +
        ctaStep1Coeff A (ctaResidualSeq A 1 r j) • ctaResidualSeq A 1 r j := by
  rw [ctaSymmEnhancedStep_def, ctaSymmEnhancedStep_def, Finset.sum_range_succ, add_assoc]
@[simp, grind =] theorem ctaSymmEnhancedStep_one (A : Matrix m m ℝ) (x r : EuclideanSpace ℝ m) :
    ctaSymmEnhancedStep A 1 x r = x + ctaStep1Coeff A r • r := by
  rw [ctaSymmEnhancedStep_succ, ctaSymmEnhancedStep_zero, ctaResidualSeq_zero]
/-- **Residual preservation for symmetric enhanced CTA.** When `A` is symmetric and
`r = A.linearResidual b x`, the enhanced iterate $\widehat{x}''$ satisfies
$b - A \widehat{x}'' = F_1^{\circ j}(r)$. -/
theorem linearResidual_ctaSymmEnhancedStep {A : Matrix m m ℝ} (hA : A.IsSymm) (j : ℕ)
    (b x : EuclideanSpace ℝ m) :
    A.linearResidual b (ctaSymmEnhancedStep A j x (A.linearResidual b x)) =
      ctaResidualSeq A 1 (A.linearResidual b x) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ctaSymmEnhancedStep_succ, linearResidual_def, map_add, map_smul, sub_add_eq_sub_sub,
      ← linearResidual_def, ih, ctaResidualSeq_succ, ctaResidualStep_one hA]

/-- **Normal-equation error bound for symmetric enhanced CTA.** For positive semidefinite
`A : Matrix m m ℝ`, if $F_1^{\circ j}(r)^T A F_1^{\circ j}(r) \le \varepsilon$ where
$r = b - A x$, then $\|A^T A \widehat{x}'' - A^T b\| \le \sqrt{\varepsilon} \|A\|^{1/2}$. -/
theorem norm_normal_ctaSymmEnhancedStep_le {A : Matrix m m ℝ} (hA : A.PosSemidef) {j : ℕ}
    {b x : EuclideanSpace ℝ m} {ε : ℝ}
    (hε : ctaMoment A (ctaResidualSeq A 1 (A.linearResidual b x) j) 1 ≤ ε) :
    ‖(Aᵀ * A).toEuclideanLin (ctaSymmEnhancedStep A j x (A.linearResidual b x)) -
        Aᵀ.toEuclideanLin b‖ ≤
      Real.sqrt ε * ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ (1 / 2 : ℝ) := by
  have hA_symm := isSymm_of_posSemidef_real hA
  set rj := ctaResidualSeq A 1 (A.linearResidual b x) j
  have hε_nonneg : 0 ≤ ε := (ctaMoment_posSemidef_nonneg hA rj 1).trans hε
  have hnorm_eq :
      ‖(Aᵀ * A).toEuclideanLin (ctaSymmEnhancedStep A j x (A.linearResidual b x)) -
          Aᵀ.toEuclideanLin b‖ = ‖A.toEuclideanLin rj‖ := by
    have hres := linearResidual_ctaSymmEnhancedStep hA_symm j b x
    set xhat := ctaSymmEnhancedStep A j x (A.linearResidual b x)
    rw [hA_symm.eq, ← norm_neg, neg_sub]
    have hsub : A.toEuclideanLin b - (A * A).toEuclideanLin xhat =
        A.toEuclideanLin (A.linearResidual b xhat) := by
      rw [linearResidual_def, map_sub, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    rw [hsub, hres]
  have hsq : ‖A.toEuclideanLin rj‖ ^ 2 ≤
      ε * ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
    calc ‖A.toEuclideanLin rj‖ ^ 2
        ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ * ctaMoment A rj 1 :=
          norm_toEuclideanLin_sq_le_opNorm_mul_ctaMoment_one hA rj
      _ ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ * ε :=
          mul_le_mul_of_nonneg_left hε (ContinuousLinearMap.opNorm_nonneg _)
      _ = ε * ‖A.toEuclideanLin.toContinuousLinearMap‖ := mul_comm _ _
  rw [hnorm_eq, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hε_nonneg]
  exact Real.le_sqrt_of_sq_le hsq

/-- **Single-substep (`j = 1`) symmetric enhanced CTA bound.** For positive semidefinite `A`, if
$F_1(r)^T A F_1(r) \le \varepsilon$ where $r = b - A x$, then
$\|A^T A \widehat{x}'' - A^T b\| \le \sqrt{\varepsilon} \|A\|^{1/2}$. -/
theorem norm_normal_ctaSymmEnhancedStep_one_le {A : Matrix m m ℝ} (hA : A.PosSemidef)
    {b x : EuclideanSpace ℝ m} {ε : ℝ}
    (hε : ctaMoment A (ctaResidualStep A 1 (A.linearResidual b x)) 1 ≤ ε) :
    ‖(Aᵀ * A).toEuclideanLin (ctaSymmEnhancedStep A 1 x (A.linearResidual b x)) -
        Aᵀ.toEuclideanLin b‖ ≤
      Real.sqrt ε * ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ (1 / 2 : ℝ) := by
  apply norm_normal_ctaSymmEnhancedStep_le hA (j := 1)
  simpa using hε

/-- Symmetric (`H = A`) post-second-order expression $x'' + \alpha_{1,1}(F_1(r')) F_1(r')$
adding a first-order step from $F_1(r')$ onto the second-order iterate $x''$. -/
noncomputable def ctaSymmPrintedEx2Enhanced (A : Matrix m m ℝ)
    (x r : EuclideanSpace ℝ m) : EuclideanSpace ℝ m :=
  let r₁ := ctaResidualStep A 1 r
  ctaSymmSolStep A 2 x r + ctaStep1Coeff A r₁ • r₁
/-- Definitional unfolding of `ctaSymmPrintedEx2Enhanced`. -/
theorem ctaSymmPrintedEx2Enhanced_def (A : Matrix m m ℝ)
    (x r : EuclideanSpace ℝ m) :
    ctaSymmPrintedEx2Enhanced A x r =
      ctaSymmSolStep A 2 x r +
        ctaStep1Coeff A (ctaResidualStep A 1 r) • ctaResidualStep A 1 r := rfl

end ResidualSeqAndSymm

section GenSeqAndEnhanced
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
/-- Rectangular CTA iterated solution sequence $\{x_k\}$ (`H = A * Aᵀ`). -/
noncomputable def ctaGenSolSeq [DecidableEq n] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x₀ : EuclideanSpace ℝ n) (t : ℕ) : ℕ → EuclideanSpace ℝ n
  | 0 => x₀
  | k + 1 =>
    let xk := ctaGenSolSeq A b x₀ t k
    ctaGenSolStep A t xk (A.linearResidual b xk)
@[simp, grind =] theorem ctaGenSolSeq_zero [DecidableEq n] (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (x₀ : EuclideanSpace ℝ n) (t : ℕ) :
    ctaGenSolSeq A b x₀ t 0 = x₀ := rfl
@[simp, grind =] theorem ctaGenSolSeq_succ [DecidableEq n] (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (x₀ : EuclideanSpace ℝ n) (t k : ℕ) :
    ctaGenSolSeq A b x₀ t (k + 1) =
      ctaGenSolStep A t (ctaGenSolSeq A b x₀ t k)
        (A.linearResidual b (ctaGenSolSeq A b x₀ t k)) := rfl
/-- **Residual recurrence for rectangular CTA.** At every iteration `k`,
`A.linearResidual b (ctaGenSolSeq A b x₀ t k) = ctaResidualSeq (A * Aᵀ) t r₀ k`. -/
theorem linearResidual_ctaGenSolSeq [DecidableEq n] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x₀ : EuclideanSpace ℝ n) (t k : ℕ) :
    A.linearResidual b (ctaGenSolSeq A b x₀ t k) =
      ctaResidualSeq (A * Aᵀ) t (A.linearResidual b x₀) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ctaGenSolSeq_succ, linearResidual_ctaGenSolStep, ih, ctaResidualSeq_succ]
/-- Row-space invariance `ctaGenSolSeq A b x₀ t k - x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin` for all
iterations `k`. -/
theorem ctaGenSolSeq_sub_mem_range_transpose [DecidableEq n] (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (x₀ : EuclideanSpace ℝ n) (t k : ℕ) :
    ctaGenSolSeq A b x₀ t k - x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin := by
  induction k with
  | zero => rw [ctaGenSolSeq_zero, sub_self]; exact Submodule.zero_mem _
  | succ k ih =>
    have hsplit : ctaGenSolSeq A b x₀ t (k + 1) - x₀ =
        (ctaGenSolSeq A b x₀ t (k + 1) - ctaGenSolSeq A b x₀ t k) +
          (ctaGenSolSeq A b x₀ t k - x₀) := by abel
    rw [hsplit]
    exact Submodule.add_mem _ (ctaGenSolStep_sub_mem_range_transpose A t _ _) ih

/-- Rectangular enhanced CTA solution update (`H = A * Aᵀ`):
$\widehat{x}'' = x + \sum_{i=0}^{j-1} \alpha_{1,1}(F_1^{\circ i}(r)) A^T F_1^{\circ i}(r)$. -/
noncomputable def ctaGenEnhancedStep (A : Matrix m n ℝ) (j : ℕ)
    (x : EuclideanSpace ℝ n) (r : EuclideanSpace ℝ m) : EuclideanSpace ℝ n :=
  x + ∑ i ∈ Finset.range j,
    ctaStep1Coeff (A * Aᵀ) (ctaResidualSeq (A * Aᵀ) 1 r i) •
      Aᵀ.toEuclideanLin (ctaResidualSeq (A * Aᵀ) 1 r i)
/-- Definitional unfolding of `ctaGenEnhancedStep`. -/
theorem ctaGenEnhancedStep_def (A : Matrix m n ℝ) (j : ℕ)
    (x : EuclideanSpace ℝ n) (r : EuclideanSpace ℝ m) :
    ctaGenEnhancedStep A j x r =
      x + ∑ i ∈ Finset.range j,
        ctaStep1Coeff (A * Aᵀ) (ctaResidualSeq (A * Aᵀ) 1 r i) •
          Aᵀ.toEuclideanLin (ctaResidualSeq (A * Aᵀ) 1 r i) := rfl
@[simp, grind =] theorem ctaGenEnhancedStep_zero (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n)
    (r : EuclideanSpace ℝ m) : ctaGenEnhancedStep A 0 x r = x := by simp [ctaGenEnhancedStep_def]
/-- One-step index recurrence for `ctaGenEnhancedStep`. -/
theorem ctaGenEnhancedStep_succ (A : Matrix m n ℝ) (j : ℕ)
    (x : EuclideanSpace ℝ n) (r : EuclideanSpace ℝ m) :
    ctaGenEnhancedStep A (j + 1) x r =
      ctaGenEnhancedStep A j x r +
        ctaStep1Coeff (A * Aᵀ) (ctaResidualSeq (A * Aᵀ) 1 r j) •
          Aᵀ.toEuclideanLin (ctaResidualSeq (A * Aᵀ) 1 r j) := by
  rw [ctaGenEnhancedStep_def, ctaGenEnhancedStep_def, Finset.sum_range_succ, add_assoc]
@[simp, grind =] theorem ctaGenEnhancedStep_one (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n)
    (r : EuclideanSpace ℝ m) :
    ctaGenEnhancedStep A 1 x r = x + ctaStep1Coeff (A * Aᵀ) r • Aᵀ.toEuclideanLin r := by
  rw [ctaGenEnhancedStep_succ, ctaGenEnhancedStep_zero, ctaResidualSeq_zero]
/-- Row-space increment invariance `ctaGenEnhancedStep A j x r - x ∈ range Aᵀ`. -/
theorem ctaGenEnhancedStep_sub_mem_range_transpose (A : Matrix m n ℝ) (j : ℕ)
    (x : EuclideanSpace ℝ n) (r : EuclideanSpace ℝ m) :
    ctaGenEnhancedStep A j x r - x ∈ LinearMap.range Aᵀ.toEuclideanLin := by
  refine ⟨∑ i ∈ Finset.range j,
    ctaStep1Coeff (A * Aᵀ) (ctaResidualSeq (A * Aᵀ) 1 r i) • ctaResidualSeq (A * Aᵀ) 1 r i, ?_⟩
  rw [ctaGenEnhancedStep_def, add_sub_cancel_left, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
/-- **Residual preservation for rectangular enhanced CTA.** Setting `r = A.linearResidual b x`, the
enhanced iterate $\widehat{x}''$ satisfies $b - A \widehat{x}'' = F_1^{\circ j}(r)$ with respect to
$H = A A^T$. -/
theorem linearResidual_ctaGenEnhancedStep [DecidableEq n] (A : Matrix m n ℝ) (j : ℕ)
    (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    A.linearResidual b (ctaGenEnhancedStep A j x (A.linearResidual b x)) =
      ctaResidualSeq (A * Aᵀ) 1 (A.linearResidual b x) j := by
  have hH_symm : (A * Aᵀ).IsSymm := isSymm_ctaGenMatrix A
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ctaGenEnhancedStep_succ, linearResidual_def, map_add, map_smul, sub_add_eq_sub_sub,
      ← linearResidual_def, ih, ctaResidualSeq_succ, ctaResidualStep_one hH_symm]
    congr 2; apply WithLp.ofLp_injective 2
    change A *ᵥ (Aᵀ *ᵥ _) = (A * Aᵀ) *ᵥ _; rw [mulVec_mulVec]
/-- **Normal-equation error bound for rectangular enhanced CTA.** For any `A : Matrix m n ℝ`, if
$F_1^{\circ j}(r)^T (A A^T) F_1^{\circ j}(r) \le \varepsilon$ where $r = b - A x$, then
$\|A^T A \widehat{x}'' - A^T b\| \le \sqrt{\varepsilon}$. -/
theorem norm_normal_ctaGenEnhancedStep_le [DecidableEq n] {A : Matrix m n ℝ} {j : ℕ}
    {b : EuclideanSpace ℝ m} {x : EuclideanSpace ℝ n} {ε : ℝ}
    (hε : ctaMoment (A * Aᵀ) (ctaResidualSeq (A * Aᵀ) 1 (A.linearResidual b x) j) 1 ≤ ε) :
    ‖(Aᵀ * A).toEuclideanLin (ctaGenEnhancedStep A j x (A.linearResidual b x)) -
        Aᵀ.toEuclideanLin b‖ ≤ Real.sqrt ε := by
  set rj := ctaResidualSeq (A * Aᵀ) 1 (A.linearResidual b x) j
  have hres := linearResidual_ctaGenEnhancedStep A j b x
  set xhat := ctaGenEnhancedStep A j x (A.linearResidual b x)
  have hnorm_eq :
      ‖(Aᵀ * A).toEuclideanLin xhat - Aᵀ.toEuclideanLin b‖ = ‖Aᵀ.toEuclideanLin rj‖ := by
    rw [← norm_neg, neg_sub]
    have hsub : Aᵀ.toEuclideanLin b - (Aᵀ * A).toEuclideanLin xhat =
        Aᵀ.toEuclideanLin (A.linearResidual b xhat) := by
      rw [linearResidual_def, map_sub, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    rw [hsub, hres]
  rw [ctaMoment_one_mul_transpose_self] at hε; rw [hnorm_eq]
  exact Real.le_sqrt_of_sq_le hε
/-- **Single-substep (`j = 1`) rectangular enhanced CTA bound.** For any `A : Matrix m n ℝ`, if
$F_1(r)^T (A A^T) F_1(r) \le \varepsilon$ where $r = b - A x$, then
$\|A^T A \widehat{x}'' - A^T b\| \le \sqrt{\varepsilon}$. -/
theorem norm_normal_ctaGenEnhancedStep_one_le [DecidableEq n] {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {x : EuclideanSpace ℝ n} {ε : ℝ}
    (hε : ctaMoment (A * Aᵀ) (ctaResidualStep (A * Aᵀ) 1 (A.linearResidual b x)) 1 ≤ ε) :
    ‖(Aᵀ * A).toEuclideanLin (ctaGenEnhancedStep A 1 x (A.linearResidual b x)) -
        Aᵀ.toEuclideanLin b‖ ≤ Real.sqrt ε := by
  apply norm_normal_ctaGenEnhancedStep_le (j := 1); simpa using hε

/-- Post-second-order expression $x'' + \alpha_{1,1}(F_1(r')) A^T F_1(r')$ adding a first-order
step from $F_1(r')$ onto the second-order iterate $x''$. -/
noncomputable def ctaPrintedEx2Enhanced (A : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) (r : EuclideanSpace ℝ m) : EuclideanSpace ℝ n :=
  let H := A * Aᵀ
  let r₁ := ctaResidualStep H 1 r
  ctaGenSolStep A 2 x r + ctaStep1Coeff H r₁ • Aᵀ.toEuclideanLin r₁
/-- Definitional unfolding of `ctaPrintedEx2Enhanced`. -/
theorem ctaPrintedEx2Enhanced_def (A : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) (r : EuclideanSpace ℝ m) :
    ctaPrintedEx2Enhanced A x r =
      ctaGenSolStep A 2 x r +
        ctaStep1Coeff (A * Aᵀ) (ctaResidualStep (A * Aᵀ) 1 r) •
          Aᵀ.toEuclideanLin (ctaResidualStep (A * Aᵀ) 1 r) := rfl
end GenSeqAndEnhanced

/-! ### Separation Witness on `Fin 3` -/

section Ex2Counterexample
/-- **Concrete `Fin 3` separation between `ctaGenEnhancedStep` and `ctaPrintedEx2Enhanced`.** For
$A = \mathrm{diag}(1, 3, 0)$, $x' = 0$, $b = (3/10, 1/10, 5)^T$, and
$\varepsilon = 3/25 \in (0, 1)$, the residual $r' = b - A x'$ satisfies $\|r'\| > \varepsilon$,
$r'^T H r' > \varepsilon$, and $F_1(r')^T H F_1(r') \le \varepsilon$; `ctaGenEnhancedStep` achieves
$\|A^T A \widehat{x}'' - A^T b\| \le \sqrt{\varepsilon}$, whereas `ctaPrintedEx2Enhanced` exceeds
$\sqrt{\varepsilon}$. -/
theorem ctaPrintedEx2Enhanced_counterexample_fin_three :
    let A : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![(1 : ℝ), 3, 0]
    let x' : EuclideanSpace ℝ (Fin 3) := 0
    let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(3 / 10 : ℝ), 1 / 10, 5]
    let ε : ℝ := 3 / 25
    let r' : EuclideanSpace ℝ (Fin 3) := A.linearResidual b x'
    ε ∈ Set.Ioo (0 : ℝ) 1 ∧
      ε < ‖r'‖ ∧
      ε < ctaMoment (A * Aᵀ) r' 1 ∧
      ctaMoment (A * Aᵀ) (ctaResidualStep (A * Aᵀ) 1 r') 1 ≤ ε ∧
      ‖(Aᵀ * A).toEuclideanLin (ctaGenEnhancedStep A 1 x' r') - Aᵀ.toEuclideanLin b‖ ≤
        Real.sqrt ε ∧
      ¬ (‖(Aᵀ * A).toEuclideanLin (ctaPrintedEx2Enhanced A x' r') - Aᵀ.toEuclideanLin b‖ ≤
          Real.sqrt ε) := by
  dsimp only
  set A : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![(1 : ℝ), 3, 0]
  set b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(3 / 10 : ℝ), 1 / 10, 5]
  set ε : ℝ := 3 / 25
  set r' : EuclideanSpace ℝ (Fin 3) := A.linearResidual b 0
  have hr'_eq : r' = b := linearResidual_zero_right A b
  have hAT : Aᵀ = A := diagonal_transpose _
  have hH : A * Aᵀ = diagonal ![(1 : ℝ), 9, 0] := by
    rw [hAT, diagonal_mul_diagonal]
    congr 1; ext i; fin_cases i <;> norm_num
  have hH_symm : (A * Aᵀ).IsSymm := isSymm_ctaGenMatrix A
  have hnorm_vec3 (u v w : ℝ) :
      ‖(WithLp.toLp 2 ![u, v, w] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = u ^ 2 + v ^ 2 + w ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs, add_assoc]
  have hφ1_r' : ctaMoment (A * Aᵀ) r' 1 = 9 / 50 := by
    rw [hr'_eq, ctaMoment_one_eq_dotProduct, hH]
    simp [dotProduct, Fin.sum_univ_three, mulVec_diagonal, b]; norm_num
  have hφ2_r' : ctaMoment (A * Aᵀ) r' 2 = 9 / 10 := by
    rw [hr'_eq, ctaMoment_two_eq_norm_sq hH_symm, hH]
    have hact : (diagonal ![(1 : ℝ), 9, 0]).toEuclideanLin b =
        WithLp.toLp 2 ![(3 / 10 : ℝ), 9 / 10, 0] := by
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [b, mulVec_diagonal]; norm_num
    rw [hact, hnorm_vec3]; norm_num
  have hr1_eq : ctaResidualStep (A * Aᵀ) 1 r' = WithLp.toLp 2 ![(6 / 25 : ℝ), -2 / 25, 5] := by
    rw [ctaResidualStep_one hH_symm, ctaStep1Coeff_def, hφ1_r', hφ2_r', hr'_eq, hH]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [b, mulVec_diagonal] <;> norm_num
  have hφ1_r1 : ctaMoment (A * Aᵀ) (ctaResidualStep (A * Aᵀ) 1 r') 1 = 72 / 625 := by
    rw [hr1_eq, ctaMoment_one_eq_dotProduct, hH]
    simp [dotProduct, Fin.sum_univ_three, mulVec_diagonal]; norm_num
  have hφ2_r1 : ctaMoment (A * Aᵀ) (ctaResidualStep (A * Aᵀ) 1 r') 2 = 72 / 125 := by
    rw [hr1_eq, ctaMoment_two_eq_norm_sq hH_symm, hH]
    have hact : (diagonal ![(1 : ℝ), 9, 0]).toEuclideanLin
          (WithLp.toLp 2 ![(6 / 25 : ℝ), -2 / 25, 5]) =
        WithLp.toLp 2 ![(6 / 25 : ℝ), -18 / 25, 0] := by
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [mulVec_diagonal]; norm_num
    rw [hact, hnorm_vec3]; norm_num
  have hF2_eq : ctaResidualStep (A * Aᵀ) 2 r' = WithLp.toLp 2 ![(0 : ℝ), 0, 5] := by
    let r₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(0 : ℝ), 0, 5]
    let rPos : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(3 / 10 : ℝ), 1 / 10, 0]
    have hsplit : r' = r₀ + rPos := by
      rw [hr'_eq]; apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [b, r₀, rPos]
    have hr₀_ker : (A * Aᵀ).toEuclideanLin r₀ = 0 := by
      rw [hH]; apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [r₀, mulVec_diagonal]
    have hrPos_step : ctaResidualStep (A * Aᵀ) 2 rPos = 0 := by
      have hle := norm_ctaResidualStep_le_sum (A * Aᵀ) 2 rPos ![10 / 9, -1 / 9]
      have hzero : rPos - ∑ j : Fin 2, (![(10 / 9 : ℝ), -1 / 9] j) •
          ((A * Aᵀ) ^ ((j : ℕ) + 1)).toEuclideanLin rPos = 0 := by
        rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, zero_add, pow_one, hH]
        apply WithLp.ofLp_injective 2
        ext i; fin_cases i <;> simp [rPos, diagonal_pow, mulVec_diagonal] <;> norm_num
      rw [hzero, norm_zero] at hle
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    rw [hsplit, ctaResidualStep_add_left_of_toEuclideanLin_eq_zero hH_symm hr₀_ker, hrPos_step,
      add_zero]
  have hx2_normal : (Aᵀ * A).toEuclideanLin (ctaGenSolStep A 2 0 r') = Aᵀ.toEuclideanLin b := by
    have hres : A.linearResidual b (ctaGenSolStep A 2 0 r') = WithLp.toLp 2 ![(0 : ℝ), 0, 5] := by
      simpa only [r'] using (linearResidual_ctaGenSolStep A 2 b 0).trans hF2_eq
    have hAT_res : Aᵀ.toEuclideanLin (A.linearResidual b (ctaGenSolStep A 2 0 r')) = 0 := by
      rw [hres, hAT]
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [A, mulVec_diagonal]
    rw [linearResidual_def, map_sub, toEuclideanLin, ← LinearMap.comp_apply,
      ← toLpLin_mul_same] at hAT_res
    exact (sub_eq_zero.mp hAT_res).symm
  have herr_printed :
      (Aᵀ * A).toEuclideanLin (ctaPrintedEx2Enhanced A 0 r') - Aᵀ.toEuclideanLin b =
        WithLp.toLp 2 ![(6 / 125 : ℝ), -54 / 125, 0] := by
    rw [ctaPrintedEx2Enhanced_def, map_add, hx2_normal, add_sub_cancel_left, ctaStep1Coeff_def,
      hφ1_r1, hφ2_r1, hr1_eq, hAT]
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i <;> simp [A, diagonal_mul_diagonal, mulVec_diagonal] <;> norm_num
  have hε_lt_r' : ε < ‖r'‖ := by
    have hsq : ε ^ 2 < ‖r'‖ ^ 2 := by rw [hr'_eq, hnorm_vec3]; norm_num [ε]
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
  have hstop_r1 : ctaMoment (A * Aᵀ) (ctaResidualStep (A * Aᵀ) 1 r') 1 ≤ ε := by
    rw [hφ1_r1]; norm_num [ε]
  refine ⟨by norm_num [ε], hε_lt_r', by rw [hφ1_r']; norm_num [ε], hstop_r1,
    norm_normal_ctaGenEnhancedStep_one_le hstop_r1, fun hle ↦ ?_⟩
  have hsq_le : ‖(Aᵀ * A).toEuclideanLin (ctaPrintedEx2Enhanced A 0 r') -
      Aᵀ.toEuclideanLin b‖ ^ 2 ≤ ε := by
    calc ‖(Aᵀ * A).toEuclideanLin (ctaPrintedEx2Enhanced A 0 r') - Aᵀ.toEuclideanLin b‖ ^ 2
        ≤ (Real.sqrt ε) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = ε := Real.sq_sqrt (by norm_num [ε])
  rw [herr_printed, hnorm_vec3] at hsq_le
  norm_num [ε] at hsq_le

/-- **Concrete `Fin 3` separation between `ctaSymmEnhancedStep` and
`ctaSymmPrintedEx2Enhanced`.** For $A = \mathrm{diag}(1, 3, 0)$, $x' = 0$,
$b = (3/10, 1/10, 5)^T$, and $\varepsilon = 1/25 \in (0, 1)$, the residual $r' = b - A x'$
satisfies $\|r'\| > \varepsilon$, $r'^T A r' > \varepsilon$, and
$F_1(r')^T A F_1(r') \le \varepsilon$; `ctaSymmEnhancedStep` achieves
$\|A^T A \widehat{x}'' - A^T b\| \le \sqrt{\varepsilon} \|A\|^{1/2}$, whereas
`ctaSymmPrintedEx2Enhanced` exceeds $\sqrt{\varepsilon} \|A\|^{1/2}$. -/
theorem ctaSymmPrintedEx2Enhanced_counterexample_fin_three :
    let A : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![(1 : ℝ), 3, 0]
    let x' : EuclideanSpace ℝ (Fin 3) := 0
    let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(3 / 10 : ℝ), 1 / 10, 5]
    let ε : ℝ := 1 / 25
    let r' : EuclideanSpace ℝ (Fin 3) := A.linearResidual b x'
    ε ∈ Set.Ioo (0 : ℝ) 1 ∧
      ε < ‖r'‖ ∧
      ε < ctaMoment A r' 1 ∧
      ctaMoment A (ctaResidualStep A 1 r') 1 ≤ ε ∧
      ‖(Aᵀ * A).toEuclideanLin (ctaSymmEnhancedStep A 1 x' r') - Aᵀ.toEuclideanLin b‖ ≤
        Real.sqrt ε * ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ (1 / 2 : ℝ) ∧
      ¬ (‖(Aᵀ * A).toEuclideanLin (ctaSymmPrintedEx2Enhanced A x' r') - Aᵀ.toEuclideanLin b‖ ≤
          Real.sqrt ε * ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ (1 / 2 : ℝ)) := by
  dsimp only
  set A : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![(1 : ℝ), 3, 0]
  set b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(3 / 10 : ℝ), 1 / 10, 5]
  set ε : ℝ := 1 / 25
  set r' : EuclideanSpace ℝ (Fin 3) := A.linearResidual b 0
  have hr'_eq : r' = b := linearResidual_zero_right A b
  have hAT : Aᵀ = A := diagonal_transpose _
  have hA_psd : A.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hA_symm : A.IsSymm := isSymm_of_posSemidef_real hA_psd
  have hnorm_vec3 (u v w : ℝ) :
      ‖(WithLp.toLp 2 ![u, v, w] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = u ^ 2 + v ^ 2 + w ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs, add_assoc]
  have hφ1_r' : ctaMoment A r' 1 = 3 / 25 := by
    rw [hr'_eq, ctaMoment_one_eq_dotProduct]
    simp [A, dotProduct, Fin.sum_univ_three, mulVec_diagonal, b]; norm_num
  have hφ2_r' : ctaMoment A r' 2 = 9 / 50 := by
    rw [hr'_eq, ctaMoment_two_eq_norm_sq hA_symm]
    have hact : A.toEuclideanLin b = WithLp.toLp 2 ![(3 / 10 : ℝ), 3 / 10, 0] := by
      apply WithLp.ofLp_injective 2
      ext i; fin_cases i <;> simp [A, b, mulVec_diagonal]; norm_num
    rw [hact, hnorm_vec3]; norm_num
  have hr1_eq : ctaResidualStep A 1 r' = WithLp.toLp 2 ![(1 / 10 : ℝ), -1 / 10, 5] := by
    rw [ctaResidualStep_one hA_symm, ctaStep1Coeff_def, hφ1_r', hφ2_r', hr'_eq]
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i <;> simp [A, b, mulVec_diagonal] <;> norm_num
  have hφ1_r1 : ctaMoment A (ctaResidualStep A 1 r') 1 = 1 / 25 := by
    rw [hr1_eq, ctaMoment_one_eq_dotProduct]
    simp [A, dotProduct, Fin.sum_univ_three, mulVec_diagonal]; norm_num
  have hφ2_r1 : ctaMoment A (ctaResidualStep A 1 r') 2 = 1 / 10 := by
    rw [hr1_eq, ctaMoment_two_eq_norm_sq hA_symm]
    have hact : A.toEuclideanLin (WithLp.toLp 2 ![(1 / 10 : ℝ), -1 / 10, 5]) =
        WithLp.toLp 2 ![(1 / 10 : ℝ), -3 / 10, 0] := by
      apply WithLp.ofLp_injective 2
      ext i; fin_cases i <;> simp [A, mulVec_diagonal]; norm_num
    rw [hact, hnorm_vec3]; norm_num
  have hF2_eq : ctaResidualStep A 2 r' = WithLp.toLp 2 ![(0 : ℝ), 0, 5] := by
    let r₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(0 : ℝ), 0, 5]
    let rPos : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(3 / 10 : ℝ), 1 / 10, 0]
    have hsplit : r' = r₀ + rPos := by
      rw [hr'_eq]; apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [b, r₀, rPos]
    have hr₀_ker : A.toEuclideanLin r₀ = 0 := by
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [A, r₀, mulVec_diagonal]
    have hrPos_step : ctaResidualStep A 2 rPos = 0 := by
      have hle := norm_ctaResidualStep_le_sum A 2 rPos ![4 / 3, -1 / 3]
      have hzero : rPos - ∑ j : Fin 2, (![(4 / 3 : ℝ), -1 / 3] j) •
          (A ^ ((j : ℕ) + 1)).toEuclideanLin rPos = 0 := by
        rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, zero_add, pow_one]
        apply WithLp.ofLp_injective 2
        ext i; fin_cases i <;> simp [A, rPos, diagonal_pow, mulVec_diagonal] <;> norm_num
      rw [hzero, norm_zero] at hle
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    rw [hsplit, ctaResidualStep_add_left_of_toEuclideanLin_eq_zero hA_symm hr₀_ker, hrPos_step,
      add_zero]
  have hx2_normal : (Aᵀ * A).toEuclideanLin (ctaSymmSolStep A 2 0 r') = Aᵀ.toEuclideanLin b := by
    have hres : A.linearResidual b (ctaSymmSolStep A 2 0 r') = WithLp.toLp 2 ![(0 : ℝ), 0, 5] := by
      simpa only [r'] using (linearResidual_ctaSymmSolStep A 2 b 0).trans hF2_eq
    have hAT_res : Aᵀ.toEuclideanLin (A.linearResidual b (ctaSymmSolStep A 2 0 r')) = 0 := by
      rw [hres, hAT]
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [A, mulVec_diagonal]
    rw [linearResidual_def, map_sub, toEuclideanLin, ← LinearMap.comp_apply,
      ← toLpLin_mul_same] at hAT_res
    exact (sub_eq_zero.mp hAT_res).symm
  have herr_printed :
      (Aᵀ * A).toEuclideanLin (ctaSymmPrintedEx2Enhanced A 0 r') - Aᵀ.toEuclideanLin b =
        WithLp.toLp 2 ![(1 / 25 : ℝ), -9 / 25, 0] := by
    rw [ctaSymmPrintedEx2Enhanced_def, map_add, hx2_normal, add_sub_cancel_left, ctaStep1Coeff_def,
      hφ1_r1, hφ2_r1, hr1_eq, hAT]
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i <;> simp [A, diagonal_mul_diagonal, mulVec_diagonal]; norm_num
  have hA_opNorm : ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ 3 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    have hsq : ‖A.toEuclideanLin.toContinuousLinearMap x‖ ^ 2 ≤ (3 * ‖x‖) ^ 2 := by
      change ‖A.toEuclideanLin x‖ ^ 2 ≤ (3 * ‖x‖) ^ 2
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      have h0 : (A.toEuclideanLin x) 0 = x 0 := by simp [A, mulVec_diagonal]
      have h1 : (A.toEuclideanLin x) 1 = 3 * x 1 := by simp [A, mulVec_diagonal]
      have h2 : (A.toEuclideanLin x) 2 = 0 := by simp [A, mulVec_diagonal]
      rw [h0, h1, h2]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
    exact le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg (by norm_num) (norm_nonneg x)) hsq
  have hε_lt_r' : ε < ‖r'‖ := by
    have hsq : ε ^ 2 < ‖r'‖ ^ 2 := by rw [hr'_eq, hnorm_vec3]; norm_num [ε]
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
  have hstop_r1 : ctaMoment A (ctaResidualStep A 1 r') 1 ≤ ε := by rw [hφ1_r1]
  refine ⟨by norm_num [ε], hε_lt_r', by rw [hφ1_r']; norm_num [ε], hstop_r1,
    norm_normal_ctaSymmEnhancedStep_one_le hA_psd hstop_r1, fun hle ↦ ?_⟩
  have hle_sqrt3 :
      ‖(Aᵀ * A).toEuclideanLin (ctaSymmPrintedEx2Enhanced A 0 r') - Aᵀ.toEuclideanLin b‖ ≤
        Real.sqrt ε * Real.sqrt 3 := by
    rw [← Real.sqrt_eq_rpow] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hA_opNorm)
      (Real.sqrt_nonneg ε))
  have hsq_le : ‖(Aᵀ * A).toEuclideanLin (ctaSymmPrintedEx2Enhanced A 0 r') -
      Aᵀ.toEuclideanLin b‖ ^ 2 ≤ ε * 3 := by
    calc ‖(Aᵀ * A).toEuclideanLin (ctaSymmPrintedEx2Enhanced A 0 r') - Aᵀ.toEuclideanLin b‖ ^ 2
        ≤ (Real.sqrt ε * Real.sqrt 3) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle_sqrt3 2
      _ = (Real.sqrt ε) ^ 2 * (Real.sqrt 3) ^ 2 := mul_pow _ _ _
      _ = ε * 3 := by rw [Real.sq_sqrt (by norm_num [ε]), Real.sq_sqrt (by norm_num)]
  rw [herr_printed, hnorm_vec3] at hsq_le
  norm_num [ε] at hsq_le
end Ex2Counterexample
end IteratedAndEnhanced

end Papers.arxiv_2304_12168
