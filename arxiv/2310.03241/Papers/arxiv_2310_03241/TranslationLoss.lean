module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Alon Duvall and Eduardo Sontag, "Global exponential stability
(and contraction of an unforced system) does not imply entrainment to periodic
inputs", arXiv:2310.03241, https://arxiv.org/abs/2310.03241. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.RiemannianContraction.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Loss of Contraction Upon Constant Translation (`arXiv:2310.03241`, Section 3.2)

This module formalizes Section 3.2 (*Example of losing contraction upon translation*) of
Alon Duvall and Eduardo Sontag, *Global exponential stability (and contraction of an unforced
system) does not imply entrainment to periodic inputs* (`arXiv:2310.03241`), modeled genuinely on
`EuclideanSpace ℝ (Fin 1)` with `Matrix (Fin 1) (Fin 1) ℝ` Riemannian metric fields from
`PaperLib.Analysis.RiemannianContraction.Basic`:

1. **Scalar and 1-dimensional Euclidean carriers**:
   - `translationLossScalarField`: $f(x) = -x + \frac{x}{2}\sin(x^2)$.
   - `translationLossScalarM`: $m(x) = (\sin(x^2)/2 - 1)^{-2}$.
   - `translationLossField` and `translationLossMetric`: 1-dimensional realizations on
     `EuclideanSpace ℝ (Fin 1)` and `Matrix (Fin 1) (Fin 1) ℝ`.
2. **Uniform positivity and sharp lower bound**:
   - `four_ninths_le_translationLossScalarM`: global bound `4 / 9 ≤ m(x)`.
   - `exists_translationLossScalarM_eq_four_ninths`: attainment of `m(x) = 4 / 9` at
     `x = √(3π / 2)`.
   - `isUniformlyPosDef_translationLossMetric`: `Matrix.IsUniformlyPosDef` for
     `translationLossMetric`.
3. **Unforced contraction at rate `β = 1 / 3`**:
   - `contDiff_translationLossField` and `contDiff_translationLossMetric`.
   - `riemannianContractOp_translationLossMetric_apply`: exact identity
     `riemannianContractOp M f x 0 0 = 4 / (sin((x 0)^2) - 2)`.
   - `isContractionMetric_translationLossField`: `ODE.IsContractionMetric` at `β = 1 / 3`.
4. **Loss of contraction upon constant translation `c = 27 / 16`**:
   - `riemannianContractOp_translationLossMetric_add_const_apply`: exact shifted identity.
   - `not_isContractionMetric_translationLossField_add_const`: failure of contraction for
     every rate `β` under translation by `c = 27 / 16`, witnessed at `x = 4√(2π)`.
5. **Counterexample to the unscaled uniform positive-definiteness phrasing**:
   - `not_forall_inner_ge_pos_const`: refutation of `∀ x v, a ≤ vᵀ M(x) v` for any `a > 0`
     (evaluated at `v = 0`).

## Main declarations

- `translationLossScalarField`, `translationLossScalarField_def`,
  `translationLossScalarM`, `translationLossScalarM_def`,
  `translationLossField`, `translationLossField_def`, `translationLossField_apply`,
  `translationLossMetric`, `translationLossMetric_def`, `translationLossMetric_apply`.
- `four_ninths_le_translationLossScalarM`, `translationLossScalarM_le_four`,
  `translationLossScalarM_sqrt_three_pi_div_two`,
  `exists_translationLossScalarM_eq_four_ninths`,
  `four_ninths_mul_norm_sq_le_inner_translationLossMetric`,
  `isUniformlyPosDef_translationLossMetric`.
- `contDiff_translationLossField`, `contDiff_translationLossMetric`,
  `riemannianContractOp_translationLossMetric_apply`,
  `four_div_sin_sq_sub_two_le`, `isContractionMetric_translationLossField`.
- `riemannianContractOp_translationLossMetric_add_const_apply`,
  `riemannianContractOp_translationLossMetric_add_const_pos_witness`,
  `not_isContractionMetric_translationLossField_add_const`,
  `not_isUniformlyContractiveOn_univ_translationLossField`.
- `not_forall_inner_ge_pos_const`.

## Source correspondence

- `root.tex`, Section 3.2 (lines 253–308):
  - Scalar and 1D carriers (`translationLossScalarField`, `translationLossScalarM`,
    `translationLossField`, `translationLossMetric`).
  - Uniform positivity (`four_ninths_le_translationLossScalarM`,
    `exists_translationLossScalarM_eq_four_ninths`, `isUniformlyPosDef_translationLossMetric`).
  - Unforced contraction (`riemannianContractOp_translationLossMetric_apply`,
    `four_div_sin_sq_sub_two_le`, `isContractionMetric_translationLossField`).
  - Failure of contraction after adding `c = 27 / 16`
    (`riemannianContractOp_translationLossMetric_add_const_apply`,
    `not_isContractionMetric_translationLossField_add_const`).
  - Unscaled quadratic lower bound counterexample (`not_forall_inner_ge_pos_const`).

## Formalization Notes

Statement discrepancies and formalization notes for `arXiv:2310.03241` (Section 3.2):
- Line 262 writes the uniform positive-definiteness condition as `v^T M(x) v ≥ a` for all
  `x, v ∈ ℝ^n` with `a > 0`, omitting the squared-norm factor `‖v‖^2`; at `v = 0` this literal
  statement fails for every `M` and `a > 0` (`not_forall_inner_ge_pos_const`), so the
  formalization uses `Matrix.IsUniformlyPosDef` (`a * ‖v‖ ^ 2 ≤ ⟪v, (M x).toEuclideanLin v⟫_ℝ`).
- Line 288 states `m(x) > 4 / 9` for all `x`; the sharp global bound is `4 / 9 ≤ m(x)`
  (`four_ninths_le_translationLossScalarM`), with equality attained at `x = √(3π / 2)`
  (`exists_translationLossScalarM_eq_four_ninths`).
- Line 305 bounds `c * 16 * x * cos(x^2) / (2 - sin(x^2))^3 - 4` below by
  `c * 16 * x * cos(x^2) / 27 - 4`; this step holds under the sign condition `0 ≤ c * x * cos(x^2)`,
  which is satisfied at the chosen witness `c = 27 / 16`, `x = 4√(2π)`.
-/

@[expose] public section

namespace Papers.arxiv_2310_03241

open PaperLib PaperLib.ODE
open scoped InnerProductSpace MatrixOrder RealInnerProductSpace

/-! ### 1. Scalar and 1D Euclidean Carriers -/

section Carriers

/-- Scalar autonomous vector field `f(x) = -x + (x / 2) * sin(x^2)`. -/
noncomputable def translationLossScalarField (x : ℝ) : ℝ :=
  -x + (x / 2) * Real.sin (x ^ 2)

/-- Definitional unfolding of `translationLossScalarField`. -/
theorem translationLossScalarField_def (x : ℝ) :
    translationLossScalarField x = -x + (x / 2) * Real.sin (x ^ 2) := rfl

@[simp, grind =]
theorem translationLossScalarField_zero : translationLossScalarField 0 = 0 := by
  simp [translationLossScalarField_def]

/-- Scalar Riemannian metric coefficient `m(x) = 1 / (sin(x^2) / 2 - 1)^2`. -/
noncomputable def translationLossScalarM (x : ℝ) : ℝ :=
  1 / (Real.sin (x ^ 2) / 2 - 1) ^ 2

/-- Definitional unfolding of `translationLossScalarM`. -/
theorem translationLossScalarM_def (x : ℝ) :
    translationLossScalarM x = 1 / (Real.sin (x ^ 2) / 2 - 1) ^ 2 := rfl

@[simp, grind =]
theorem translationLossScalarM_zero : translationLossScalarM 0 = 1 := by
  simp [translationLossScalarM_def]

/-- One-dimensional Euclidean vector field realizing `translationLossScalarField` on
`EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def translationLossField (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![translationLossScalarField (x 0)]

/-- Definitional unfolding of `translationLossField`. -/
theorem translationLossField_def (x : EuclideanSpace ℝ (Fin 1)) :
    translationLossField x = WithLp.toLp 2 ![translationLossScalarField (x 0)] := rfl

@[simp, grind =]
theorem translationLossField_apply (x : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    translationLossField x i = translationLossScalarField (x 0) := by
  fin_cases i
  rfl

/-- One-dimensional `1 × 1` Riemannian metric field realizing `translationLossScalarM` on
`EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def translationLossMetric (x : EuclideanSpace ℝ (Fin 1)) :
    Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ translationLossScalarM (x 0)

/-- Definitional unfolding of `translationLossMetric`. -/
theorem translationLossMetric_def (x : EuclideanSpace ℝ (Fin 1)) :
    translationLossMetric x = Matrix.of fun _ _ ↦ translationLossScalarM (x 0) := rfl

@[simp, grind =]
theorem translationLossMetric_apply (x : EuclideanSpace ℝ (Fin 1)) (i j : Fin 1) :
    translationLossMetric x i j = translationLossScalarM (x 0) := rfl

private lemma translationLossMetric_eq_smul (x : EuclideanSpace ℝ (Fin 1)) :
    translationLossMetric x = translationLossScalarM (x 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  fin_cases i
  fin_cases j
  simp

end Carriers

/-! ### 2. Uniform Positivity and Exact Lower Bound -/

section UniformPositivity

private lemma neg_three_halves_le_sin_div_two_sub_one (r : ℝ) :
    -(3 / 2 : ℝ) ≤ Real.sin (r ^ 2) / 2 - 1 := by
  linarith [Real.neg_one_le_sin (r ^ 2)]

private lemma sin_div_two_sub_one_le_neg_half (r : ℝ) :
    Real.sin (r ^ 2) / 2 - 1 ≤ -(1 / 2 : ℝ) := by
  linarith [Real.sin_le_one (r ^ 2)]

private lemma sin_div_two_sub_one_ne_zero (r : ℝ) : Real.sin (r ^ 2) / 2 - 1 ≠ 0 := by
  linarith [sin_div_two_sub_one_le_neg_half r]

private lemma sin_sq_sub_two_ne_zero (r : ℝ) : Real.sin (r ^ 2) - 2 ≠ 0 := by
  linarith [Real.sin_le_one (r ^ 2)]

private lemma two_sub_sin_sq_pos (r : ℝ) : 0 < 2 - Real.sin (r ^ 2) := by
  linarith [Real.sin_le_one (r ^ 2)]

private lemma quarter_le_sin_div_two_sub_one_sq (r : ℝ) :
    (1 / 4 : ℝ) ≤ (Real.sin (r ^ 2) / 2 - 1) ^ 2 := by
  have hle := sin_div_two_sub_one_le_neg_half r
  nlinarith

private lemma sin_div_two_sub_one_sq_le_nine_fourths (r : ℝ) :
    (Real.sin (r ^ 2) / 2 - 1) ^ 2 ≤ 9 / 4 := by
  have hge := neg_three_halves_le_sin_div_two_sub_one r
  have hle := sin_div_two_sub_one_le_neg_half r
  nlinarith

/-- Sharp global lower bound `4 / 9 ≤ translationLossScalarM x` for all `x : ℝ`. -/
theorem four_ninths_le_translationLossScalarM (x : ℝ) :
    (4 / 9 : ℝ) ≤ translationLossScalarM x := by
  rw [translationLossScalarM_def,
    le_div_iff₀ (sq_pos_of_ne_zero (sin_div_two_sub_one_ne_zero x))]
  have hle := sin_div_two_sub_one_sq_le_nine_fourths x
  linarith

/-- Global upper bound `translationLossScalarM x ≤ 4` for all `x : ℝ`. -/
theorem translationLossScalarM_le_four (x : ℝ) :
    translationLossScalarM x ≤ 4 := by
  rw [translationLossScalarM_def,
    div_le_iff₀ (sq_pos_of_ne_zero (sin_div_two_sub_one_ne_zero x))]
  have hge := quarter_le_sin_div_two_sub_one_sq x
  linarith

/-- Exact attainment `translationLossScalarM (√(3π / 2)) = 4 / 9`. -/
theorem translationLossScalarM_sqrt_three_pi_div_two :
    translationLossScalarM (Real.sqrt (3 * Real.pi / 2)) = 4 / 9 := by
  have hnonneg : 0 ≤ 3 * Real.pi / 2 := by positivity
  have hsq : Real.sqrt (3 * Real.pi / 2) ^ 2 = 3 * Real.pi / 2 := Real.sq_sqrt hnonneg
  have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
  rw [translationLossScalarM_def, hsq, hsin]
  norm_num

/-- Sharpness witness for `four_ninths_le_translationLossScalarM`: there exists `x : ℝ`
with `translationLossScalarM x = 4 / 9`, refuting the strict `> 4 / 9` claim. -/
theorem exists_translationLossScalarM_eq_four_ninths :
    ∃ x : ℝ, translationLossScalarM x = 4 / 9 :=
  ⟨Real.sqrt (3 * Real.pi / 2), translationLossScalarM_sqrt_three_pi_div_two⟩

/-- Explicit quadratic lower bound
`(4 / 9) * ‖v‖ ^ 2 ≤ ⟪v, (translationLossMetric x).toEuclideanLin v⟫_ℝ`
for all `x, v : EuclideanSpace ℝ (Fin 1)`. -/
theorem four_ninths_mul_norm_sq_le_inner_translationLossMetric
    (x v : EuclideanSpace ℝ (Fin 1)) :
    (4 / 9 : ℝ) * ‖v‖ ^ 2 ≤ ⟪v, (translationLossMetric x).toEuclideanLin v⟫_ℝ := by
  have hnorm : ‖v‖ ^ 2 = (v 0) ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq]
  have hinner : ⟪v, (translationLossMetric x).toEuclideanLin v⟫_ℝ =
      translationLossScalarM (x 0) * (v 0) ^ 2 := by
    simp [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct]
    ring
  rw [hnorm, hinner]
  exact mul_le_mul_of_nonneg_right (four_ninths_le_translationLossScalarM (x 0)) (sq_nonneg (v 0))

/-- `translationLossMetric` is uniformly positive definite with uniform lower constant
`a = 4 / 9`. -/
theorem isUniformlyPosDef_translationLossMetric :
    Matrix.IsUniformlyPosDef translationLossMetric := by
  rw [Matrix.isUniformlyPosDef_iff]
  refine ⟨fun x ↦ ?_, 4 / 9, by norm_num, four_ninths_mul_norm_sq_le_inner_translationLossMetric⟩
  ext i j
  fin_cases i
  fin_cases j
  simp

end UniformPositivity

/-! ### 3. Unforced Contraction at Rate `β = 1 / 3` -/

section UnforcedContraction

private lemma hasDerivAt_translationLossScalarField (r : ℝ) :
    HasDerivAt translationLossScalarField
      (Real.sin (r ^ 2) / 2 - 1 + r ^ 2 * Real.cos (r ^ 2)) r := by
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (t ^ 2)) (Real.cos (r ^ 2) * (2 * r)) r :=
    ((hasDerivAt_pow 2 r).congr_deriv (by ring)).sin
  have hfull : HasDerivAt (fun t : ℝ ↦ -t + (t / 2) * Real.sin (t ^ 2))
      (-1 + ((1 / 2) * Real.sin (r ^ 2) + (r / 2) * (Real.cos (r ^ 2) * (2 * r)))) r := by
    refine (hasDerivAt_id r).neg.add ?_
    exact ((hasDerivAt_id r).div_const 2).mul hsin
  refine hfull.congr_deriv ?_
  ring

private lemma hasDerivAt_translationLossScalarM (r : ℝ) :
    HasDerivAt translationLossScalarM
      (16 * r * Real.cos (r ^ 2) / (2 - Real.sin (r ^ 2)) ^ 3) r := by
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (t ^ 2)) (Real.cos (r ^ 2) * (2 * r)) r :=
    ((hasDerivAt_pow 2 r).congr_deriv (by ring)).sin
  have hu : HasDerivAt (fun t : ℝ ↦ Real.sin (t ^ 2) / 2 - 1)
      (Real.cos (r ^ 2) * (2 * r) / 2) r :=
    (hsin.div_const 2).sub_const 1
  have hu2 : HasDerivAt (fun t : ℝ ↦ (Real.sin (t ^ 2) / 2 - 1) ^ 2)
      (2 * (Real.sin (r ^ 2) / 2 - 1) ^ (2 - 1) * (Real.cos (r ^ 2) * (2 * r) / 2)) r :=
    hu.fun_pow 2
  have hne : (Real.sin (r ^ 2) / 2 - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sin_div_two_sub_one_ne_zero r)
  have hinv : HasDerivAt (fun t : ℝ ↦ ((Real.sin (t ^ 2) / 2 - 1) ^ 2)⁻¹)
      (-(2 * (Real.sin (r ^ 2) / 2 - 1) ^ (2 - 1) * (Real.cos (r ^ 2) * (2 * r) / 2)) /
        ((Real.sin (r ^ 2) / 2 - 1) ^ 2) ^ 2) r :=
    hu2.inv hne
  have hfun : translationLossScalarM = fun t : ℝ ↦ ((Real.sin (t ^ 2) / 2 - 1) ^ 2)⁻¹ := by
    ext t
    simp [translationLossScalarM_def, one_div]
  rw [hfun]
  refine hinv.congr_deriv ?_
  have h2s : 2 - Real.sin (r ^ 2) ≠ 0 := (two_sub_sin_sq_pos r).ne'
  have hu_eq : Real.sin (r ^ 2) / 2 - 1 = -(2 - Real.sin (r ^ 2)) / 2 := by ring
  rw [hu_eq]
  field_simp
  ring

/-- `translationLossField` is continuously differentiable (`C^1`). -/
theorem contDiff_translationLossField : ContDiff ℝ 1 translationLossField := by
  have hfun : translationLossField =
      fun x : EuclideanSpace ℝ (Fin 1) ↦
        (-x 0 + (x 0 / 2) * Real.sin ((x 0) ^ 2)) •
          EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext x i
    fin_cases i
    simp [translationLossField_apply, translationLossScalarField_def]
  rw [hfun]
  have hproj : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hscalar : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦
      -x 0 + (x 0 / 2) * Real.sin ((x 0) ^ 2)) := by
    refine hproj.neg.add ((hproj.div_const 2).mul (Real.contDiff_sin.comp (hproj.pow 2)))
  exact hscalar.smul contDiff_const

open scoped Matrix.Norms.L2Operator in
/-- `translationLossMetric` is continuously differentiable (`C^1`) under the Euclidean `ℓ₂`
operator norm on `Matrix (Fin 1) (Fin 1) ℝ`. -/
theorem contDiff_translationLossMetric : ContDiff ℝ 1 translationLossMetric := by
  have hfun : translationLossMetric =
      fun x : EuclideanSpace ℝ (Fin 1) ↦
        ((Real.sin ((x 0) ^ 2) / 2 - 1) ^ 2)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext x i j
    have hmul := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M i j)
      (translationLossMetric_eq_smul x)
    simpa only [translationLossScalarM_def, one_div] using hmul
  rw [hfun]
  have hproj : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hden : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦
      (Real.sin ((x 0) ^ 2) / 2 - 1) ^ 2) :=
    (((Real.contDiff_sin.comp (hproj.pow 2)).div_const 2).sub contDiff_const).pow 2
  have hinv : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦
      ((Real.sin ((x 0) ^ 2) / 2 - 1) ^ 2)⁻¹) :=
    hden.inv fun x ↦ pow_ne_zero 2 (sin_div_two_sub_one_ne_zero (x 0))
  exact hinv.smul contDiff_const

private lemma fderiv_translationLossField_apply (x v : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ translationLossField x v 0 =
      (Real.sin ((x 0) ^ 2) / 2 - 1 + (x 0) ^ 2 * Real.cos ((x 0) ^ 2)) * v 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let π₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hfun : translationLossField = fun y ↦ (translationLossScalarField ∘ π₀) y • e₀ := by
    ext y i
    fin_cases i
    simp [e₀, π₀, translationLossField_apply]
  have hcomp : HasFDerivAt (translationLossScalarField ∘ π₀)
      ((Real.sin ((x 0) ^ 2) / 2 - 1 + (x 0) ^ 2 * Real.cos ((x 0) ^ 2)) • π₀) x :=
    (hasDerivAt_translationLossScalarField (x 0)).comp_hasFDerivAt x π₀.hasFDerivAt
  have hsmul : HasFDerivAt translationLossField
      (((Real.sin ((x 0) ^ 2) / 2 - 1 + (x 0) ^ 2 * Real.cos ((x 0) ^ 2)) • π₀).smulRight e₀)
      x := by
    rw [hfun]
    exact hcomp.smul_const e₀
  rw [hsmul.fderiv]
  simp [π₀, e₀]

private lemma deformationMatrix_translationLossField_apply (x : EuclideanSpace ℝ (Fin 1)) :
    Matrix.deformationMatrix translationLossField x 0 0 =
      Real.sin ((x 0) ^ 2) / 2 - 1 + (x 0) ^ 2 * Real.cos ((x 0) ^ 2) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hmul : (Matrix.deformationMatrix translationLossField x).toEuclideanLin e₀ 0 =
      Matrix.deformationMatrix translationLossField x 0 0 := by
    simp [e₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [← hmul, Matrix.deformationMatrix_mulVec, fderiv_translationLossField_apply]
  simp [e₀]

private lemma differentiableAt_translationLossMetric (x : EuclideanSpace ℝ (Fin 1)) :
    DifferentiableAt ℝ translationLossMetric x := by
  open scoped Matrix.Norms.L2Operator in
  exact contDiff_translationLossMetric.differentiable one_ne_zero x

private lemma metricDirDeriv_translationLossMetric_apply
    (v x : EuclideanSpace ℝ (Fin 1)) :
    Matrix.metricDirDeriv translationLossMetric v x 0 0 =
      v 0 * (16 * (x 0) * Real.cos ((x 0) ^ 2) / (2 - Real.sin ((x 0) ^ 2)) ^ 3) := by
  rw [Matrix.metricDirDeriv_apply_entry (differentiableAt_translationLossMetric x) v 0 0]
  let π₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hfun : (fun y ↦ translationLossMetric y 0 0) = translationLossScalarM ∘ π₀ := by
    ext y
    rfl
  have hcomp : HasFDerivAt (fun y ↦ translationLossMetric y 0 0)
      ((16 * (x 0) * Real.cos ((x 0) ^ 2) / (2 - Real.sin ((x 0) ^ 2)) ^ 3) • π₀) x := by
    rw [hfun]
    exact (hasDerivAt_translationLossScalarM (x 0)).comp_hasFDerivAt x π₀.hasFDerivAt
  rw [hcomp.fderiv]
  simp [π₀, mul_comm]

/-- Exact entrywise formula for the Riemannian contraction operator of
`translationLossMetric` and `translationLossField`. -/
theorem riemannianContractOp_translationLossMetric_apply (x : EuclideanSpace ℝ (Fin 1)) :
    Matrix.riemannianContractOp translationLossMetric translationLossField x 0 0 =
      4 / (Real.sin ((x 0) ^ 2) - 2) := by
  rw [Matrix.riemannianContractOp_def]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton]
  rw [deformationMatrix_translationLossField_apply, metricDirDeriv_translationLossMetric_apply]
  simp only [translationLossMetric_apply, translationLossField_apply,
    translationLossScalarField_def, translationLossScalarM_def]
  have h2s : 2 - Real.sin ((x 0) ^ 2) ≠ 0 := (two_sub_sin_sq_pos (x 0)).ne'
  have hs2 : Real.sin ((x 0) ^ 2) - 2 ≠ 0 := sin_sq_sub_two_ne_zero (x 0)
  have hu_eq : Real.sin ((x 0) ^ 2) / 2 - 1 = -(2 - Real.sin ((x 0) ^ 2)) / 2 := by ring
  rw [hu_eq]
  field_simp
  ring

/-- Scalar contraction inequality `4 / (sin(r^2) - 2) ≤ -(1 / 3) * m(r)` for all `r : ℝ`. -/
theorem four_div_sin_sq_sub_two_le (r : ℝ) :
    4 / (Real.sin (r ^ 2) - 2) ≤ -(1 / 3 : ℝ) * translationLossScalarM r := by
  rw [translationLossScalarM_def]
  set s := 2 - Real.sin (r ^ 2)
  have hs1 : 1 ≤ s := by dsimp only [s]; linarith [Real.sin_le_one (r ^ 2)]
  have hs_pos : 0 < s := by linarith
  have hlhs : 4 / (Real.sin (r ^ 2) - 2) = -(4 / s) := by
    have hs_eq : Real.sin (r ^ 2) - 2 = -s := by dsimp only [s]; ring
    rw [hs_eq, div_neg]
  have hrhs : -(1 / 3 : ℝ) * (1 / (Real.sin (r ^ 2) / 2 - 1) ^ 2) = -(4 / (3 * s ^ 2)) := by
    have hu_eq : Real.sin (r ^ 2) / 2 - 1 = -s / 2 := by dsimp only [s]; ring
    rw [hu_eq]
    field_simp
    ring
  rw [hlhs, hrhs, neg_le_neg_iff, div_le_div_iff₀ (by positivity) hs_pos]
  nlinarith

private lemma matrix_fin_one_le_iff (A B : Matrix (Fin 1) (Fin 1) ℝ) :
    A ≤ B ↔ A 0 0 ≤ B 0 0 := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hpos⟩
    have hv := hpos (fun _ ↦ 1)
    simpa only [star_trivial, dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.sub_apply, mul_one, one_mul, sub_nonneg] using hv
  · intro hle
    refine ⟨?_, fun v ↦ ?_⟩
    · ext i j
      fin_cases i
      fin_cases j
      simp
    · simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Matrix.sub_apply]
      nlinarith [sub_nonneg.mpr hle, sq_nonneg (v 0)]

/-- The unforced system `x' = translationLossField x` is contracting with respect to
`translationLossMetric` at rate `β = 1 / 3`. -/
theorem isContractionMetric_translationLossField :
    IsContractionMetric translationLossField translationLossMetric (1 / 3) := by
  rw [isContractionMetric_iff]
  refine ⟨contDiff_translationLossField, contDiff_translationLossMetric,
    isUniformlyPosDef_translationLossMetric, by norm_num, fun x ↦ ?_⟩
  rw [matrix_fin_one_le_iff]
  simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, translationLossMetric_apply]
  rw [riemannianContractOp_translationLossMetric_apply]
  exact (four_div_sin_sq_sub_two_le (x 0)).trans_eq (by ring)

end UnforcedContraction

/-! ### 4. Loss of Contraction Upon Constant Translation `c = 27 / 16` -/

section TranslationLoss

/-- Exact formula for the Riemannian contraction operator under additive constant shift `c`. -/
theorem riemannianContractOp_translationLossMetric_add_const_apply
    (c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    Matrix.riemannianContractOp translationLossMetric
        (fun y ↦ translationLossField y + WithLp.toLp 2 ![c]) x 0 0 =
      4 / (Real.sin ((x 0) ^ 2) - 2) +
        c * (16 * (x 0) * Real.cos ((x 0) ^ 2) / (2 - Real.sin ((x 0) ^ 2)) ^ 3) := by
  rw [Matrix.riemannianContractOp_add_const, Matrix.add_apply,
    riemannianContractOp_translationLossMetric_apply, metricDirDeriv_translationLossMetric_apply]
  rfl

/-- At `c = 27 / 16` and `x₀ = ![4 * √(2π)]`, the shifted contraction operator is strictly
positive (`≥ 25`). -/
theorem riemannianContractOp_translationLossMetric_add_const_pos_witness :
    0 < Matrix.riemannianContractOp translationLossMetric
      (fun y ↦ translationLossField y + WithLp.toLp 2 ![(27 / 16 : ℝ)])
      (WithLp.toLp 2 ![4 * Real.sqrt (2 * Real.pi)]) 0 0 := by
  rw [riemannianContractOp_translationLossMetric_add_const_apply]
  have hpi2 : 0 ≤ 2 * Real.pi := by positivity
  have hx0 : (WithLp.toLp 2 ![4 * Real.sqrt (2 * Real.pi)] : EuclideanSpace ℝ (Fin 1)) 0 =
      4 * Real.sqrt (2 * Real.pi) := rfl
  have hsq : (4 * Real.sqrt (2 * Real.pi)) ^ 2 = (32 : ℕ) * Real.pi := by
    calc (4 * Real.sqrt (2 * Real.pi)) ^ 2 = 16 * (Real.sqrt (2 * Real.pi)) ^ 2 := by ring
      _ = 16 * (2 * Real.pi) := by rw [Real.sq_sqrt hpi2]
      _ = (32 : ℕ) * Real.pi := by norm_num; ring
  have hsin : Real.sin ((4 * Real.sqrt (2 * Real.pi)) ^ 2) = 0 := by
    rw [hsq, Real.sin_nat_mul_pi 32]
  have hcos : Real.cos ((4 * Real.sqrt (2 * Real.pi)) ^ 2) = 1 := by
    rw [hsq, Real.cos_nat_mul_pi 32]
    norm_num
  have hsqrt : 2 ≤ Real.sqrt (2 * Real.pi) := by
    have h4 : (2 : ℝ) ^ 2 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    exact Real.le_sqrt_of_sq_le h4
  rw [hx0, hsin, hcos]
  have hval : 4 / ((0 : ℝ) - 2) +
      (27 / 16 : ℝ) * (16 * (4 * Real.sqrt (2 * Real.pi)) * 1 / (2 - 0) ^ 3) =
      (27 / 2 : ℝ) * Real.sqrt (2 * Real.pi) - 2 := by ring
  rw [hval]
  linarith

/-- Adding the constant input `c = ![27 / 16]` destroys contraction with respect to
`translationLossMetric` for every contraction rate `β : ℝ`. -/
theorem not_isContractionMetric_translationLossField_add_const (β : ℝ) :
    ¬ IsContractionMetric
      (fun x : EuclideanSpace ℝ (Fin 1) ↦
        translationLossField x + WithLp.toLp 2 ![(27 / 16 : ℝ)])
      translationLossMetric β := by
  intro h
  rw [isContractionMetric_iff] at h
  obtain ⟨_, _, _, hβ, hcon⟩ := h
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![4 * Real.sqrt (2 * Real.pi)]
  have hle := (matrix_fin_one_le_iff _ _).mp (hcon x₀)
  simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, translationLossMetric_apply] at hle
  have hm_pos : 0 < translationLossScalarM (x₀ 0) :=
    lt_of_lt_of_le (by norm_num) (four_ninths_le_translationLossScalarM (x₀ 0))
  have hrhs_neg : -(β * translationLossScalarM (x₀ 0)) < 0 :=
    neg_lt_zero.mpr (mul_pos hβ hm_pos)
  have hlhs_pos := riemannianContractOp_translationLossMetric_add_const_pos_witness
  linarith

/-- In particular, the additive-input family `x ↦ translationLossField x + u` is not
uniformly contractive over `u ∈ Set.univ` with respect to `translationLossMetric`. -/
theorem not_isUniformlyContractiveOn_univ_translationLossField (β : ℝ) :
    ¬ IsUniformlyContractiveOn
      (fun (u x : EuclideanSpace ℝ (Fin 1)) ↦ translationLossField x + u)
      Set.univ translationLossMetric β :=
  fun h ↦ not_isContractionMetric_translationLossField_add_const β
    (h.isContractionMetric (Set.mem_univ _))

end TranslationLoss

/-! ### 5. Counterexample to the Unscaled Quadratic Lower Bound -/

section UnscaledTypoCounterexample

/-- For any `1 × 1` matrix field `M` and any `a > 0`, the unscaled inequality
`∀ x v, a ≤ ⟪v, (M x).toEuclideanLin v⟫_ℝ` fails (at `v = 0`). -/
theorem not_forall_inner_ge_pos_const
    (M : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ) {a : ℝ} (ha : 0 < a) :
    ¬ (∀ x v : EuclideanSpace ℝ (Fin 1), a ≤ ⟪v, (M x).toEuclideanLin v⟫_ℝ) := by
  intro h
  have h0 := h 0 0
  simp only [inner_zero_left] at h0
  linarith

end UnscaledTypoCounterexample

end Papers.arxiv_2310_03241
