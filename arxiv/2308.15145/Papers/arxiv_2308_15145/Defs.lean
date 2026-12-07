module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Ferrandi, Michiel E. Hochstenbach,
   "Limited memory gradient methods for unconstrained optimization", arXiv:2308.15145v2,
   https://arxiv.org/abs/2308.15145v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Foundational Carriers and Algebraic Identities for Limited Memory Steepest Descent

This module develops the core objective, gradient, stepsize, and stored-matrix carriers together
with the foundational algebraic and spectral identities underlying limited memory steepest descent
(LMSD) methods for strictly convex quadratic and general unconstrained optimization problems.

## Main declarations

- `quadObj`, `quadGrad`, `sdStep`, `quadObjEuclidean`: strictly convex quadratic objective
  `(1 / 2) * (x ⬝ᵥ (A *ᵥ x)) - b ⬝ᵥ x`, its gradient `A *ᵥ x - b`, steepest descent update
  `x - β • g`, exact step expansion, strict global minimizer `A⁻¹ *ᵥ b` for positive definite `A`,
  and Fréchet gradient bridge on `EuclideanSpace ℝ (Fin n)`.
- `bb1Step`, `bb2Step`, `bb1InvStep`, `bb2InvStep`, `dotProduct_sq_mulVec_eq`, `secantBB1Inv`,
  `secantBB2Step`, `secantBB2Inv`: quadratic and general two-point Barzilai–Borwein stepsizes and
  inverse stepsizes, positivity, Rayleigh and harmonic Rayleigh quotient characterizations,
  Cauchy–Schwarz ordering, extreme eigenvalue interval bounds, and scalar least-squares secant
  uniqueness.
- `gradMatrix`, `extendedGradMatrix`, `appendCol`, `invStepDiag`, `stepMatrix`, `gradDiffMatrix`,
  `diffMatrixK`, `fletcherMatrixJ`, `harmonicMatrixJ`, `IsQuadGradientChain`: stored gradient,
  step, and gradient-difference matrices, bidiagonal difference and Fletcher matrices, lower
  cumulative-sum harmonic matrix, and their structural factorizations without extra Hessian-vector
  products.

## Source correspondence

Read against `lmsd2.tex` (`arXiv:2308.15145v2`):
- `\label{quad}` (`lmsd2.tex:198-200`): `quadObj`, `quadGrad`, `sdStep`, `quadObjEuclidean`,
  `isStrictMin_quadObj_inv_mulVec`, `hasGradientAt_quadObjEuclidean`, `gradient_quadObjEuclidean`.
- `\label{eq:bbsteps}` (`lmsd2.tex:263-267`) and scalar BB secant equations (`lmsd2.tex:551-554`):
  `bb1Step`, `bb2Step`, `bb1InvStep`, `bb2InvStep`, `bb1InvStep_eq_rayleighQuotient`,
  `secantBB1Inv`, `secantBB2Step`, `secantBB2Inv`, `isStrictMin_secantBB1Inv`,
  `isStrictMin_secantBB2Step`, `secantBB1Inv_quadratic`, `secantBB2Step_quadratic`.
- `\label{eq:sy-and-g}`, `\label{eq:yk}`
  (`lmsd2.tex:324-326, 351-360, 451-460, 706-715`): `gradMatrix`, `extendedGradMatrix`,
  `appendCol`, `invStepDiag`, `stepMatrix`, `gradDiffMatrix`, `diffMatrixK`, `fletcherMatrixJ`,
  `harmonicMatrixJ`, `IsQuadGradientChain`, `gradDiffMatrix_eq_extendedGradMatrix_mul_K`,
  `mul_gradMatrix_eq_extendedGradMatrix_mul_J`,
  `inv_mul_gradDiffMatrix_eq_appendCol_harmonicMatrixJ`.

## Formalization Notes

None in this module. All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2308_15145

open Matrix
open scoped Gradient InnerProductSpace MatrixOrder

/-! ### Vector Inner Product and Positive-Definite Helpers -/

private lemma dotProduct_mulVec_symm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (u v : Fin n → ℝ) : u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm]

private lemma dotProduct_self_pos {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)) fun h ↦
    hv (funext fun i ↦ mul_self_eq_zero.mp ?_)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (v j)).mp h.symm i
    (Finset.mem_univ i)

private lemma posDef_dotProduct_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {v : Fin n → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ (A *ᵥ v) := by
  simpa using hA.dotProduct_mulVec_pos hv

private lemma norm_toLp_sq_eq_dotProduct {n : ℕ} (v : Fin n → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Real.norm_eq_abs, sq, abs_mul_abs_self]

private lemma inner_toLp_eq_dotProduct {n : ℕ} (u v : Fin n → ℝ) :
    ⟪(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n)), WithLp.toLp 2 v⟫_ℝ = u ⬝ᵥ v := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm (v i) (u i)

/-! ### Quadratic Objective, Gradient, and Steepest Descent Step -/

/-- The quadratic objective function `(1 / 2) * (x ⬝ᵥ (A *ᵥ x)) - b ⬝ᵥ x` on `Fin n → ℝ`. -/
noncomputable def quadObj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ⬝ᵥ (A *ᵥ x)) - b ⬝ᵥ x
theorem quadObj_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    quadObj A b = fun x ↦ (1 / 2 : ℝ) * (x ⬝ᵥ (A *ᵥ x)) - b ⬝ᵥ x := by rfl
@[simp] theorem quadObj_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x : Fin n → ℝ) :
    quadObj A b x = (1 / 2 : ℝ) * (x ⬝ᵥ (A *ᵥ x)) - b ⬝ᵥ x := by rfl

/-- The gradient `A *ᵥ x - b` of a symmetric quadratic objective `quadObj A b` at `x`. -/
def quadGrad {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x : Fin n → ℝ) : Fin n → ℝ :=
  A *ᵥ x - b
theorem quadGrad_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    quadGrad A b = fun x ↦ A *ᵥ x - b := by rfl
@[simp] theorem quadGrad_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x : Fin n → ℝ) :
    quadGrad A b x = A *ᵥ x - b := by rfl

/-- Steepest descent step `x - β • g` from iterate `x` with stepsize `β` along direction `g`. -/
def sdStep {n : ℕ} (x : Fin n → ℝ) (β : ℝ) (g : Fin n → ℝ) : Fin n → ℝ :=
  x - β • g
theorem sdStep_def {n : ℕ} (x : Fin n → ℝ) (β : ℝ) :
    sdStep x β = fun g ↦ x - β • g := by rfl
@[simp] theorem sdStep_apply {n : ℕ} (x : Fin n → ℝ) (β : ℝ) (g : Fin n → ℝ) :
    sdStep x β g = x - β • g := by rfl

/-- Exact update formula for the linear residual `quadGrad A b` after a step `sdStep x β g`. -/
theorem quadGrad_sdStep {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x : Fin n → ℝ) (β : ℝ)
    (g : Fin n → ℝ) :
    quadGrad A b (sdStep x β g) = quadGrad A b x - β • (A *ᵥ g) := by
  rw [quadGrad_apply, quadGrad_apply, sdStep_apply, mulVec_sub, mulVec_smul, sub_right_comm]

/-- Exact quadratic Taylor expansion of `quadObj A b` along `sdStep x β d` for symmetric `A`. -/
theorem quadObj_sdStep_dir {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (b x : Fin n → ℝ) (β : ℝ) (d : Fin n → ℝ) :
    quadObj A b (sdStep x β d) =
      quadObj A b x - β * (quadGrad A b x ⬝ᵥ d) + (1 / 2 : ℝ) * β ^ 2 * (d ⬝ᵥ (A *ᵥ d)) := by
  have hsym : x ⬝ᵥ (A *ᵥ d) = d ⬝ᵥ (A *ᵥ x) := dotProduct_mulVec_symm hA x d
  simp only [quadObj_apply, sdStep_apply, quadGrad_apply, mulVec_sub, mulVec_smul, sub_dotProduct,
    dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [hsym, dotProduct_comm (A *ᵥ x) d, dotProduct_comm b d]
  ring

/-- Exact quadratic objective change after a steepest descent step along `g = quadGrad A b x`. -/
theorem quadObj_sdStep {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (b x : Fin n → ℝ) (β : ℝ) :
    quadObj A b (sdStep x β (quadGrad A b x)) =
      quadObj A b x - β * (quadGrad A b x ⬝ᵥ quadGrad A b x) +
        (1 / 2 : ℝ) * β ^ 2 * (quadGrad A b x ⬝ᵥ (A *ᵥ quadGrad A b x)) :=
  quadObj_sdStep_dir hA b x β (quadGrad A b x)

/-- Quadratic objective difference relative to any stationary point `x₀` with `A *ᵥ x₀ = b`. -/
theorem quadObj_sub_of_mulVec_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {b x₀ : Fin n → ℝ} (hx₀ : A *ᵥ x₀ = b) (x : Fin n → ℝ) :
    quadObj A b x - quadObj A b x₀ = (1 / 2 : ℝ) * ((x - x₀) ⬝ᵥ (A *ᵥ (x - x₀))) := by
  have hsym : x₀ ⬝ᵥ (A *ᵥ x) = b ⬝ᵥ x := by
    rw [dotProduct_mulVec_symm hA x₀ x, hx₀, dotProduct_comm]
  simp only [quadObj_apply, mulVec_sub, sub_dotProduct, dotProduct_sub]
  rw [hsym, hx₀, dotProduct_comm x b, dotProduct_comm x₀ b]
  ring

/-- For positive definite `A`, `x_star = A⁻¹ *ᵥ b` is the unique stationary point and strict
global minimizer of `quadObj A b`. -/
theorem isStrictMin_quadObj_inv_mulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b : Fin n → ℝ) :
    quadGrad A b (A⁻¹ *ᵥ b) = 0 ∧
      ∀ x : Fin n → ℝ, x ≠ A⁻¹ *ᵥ b → quadObj A b (A⁻¹ *ᵥ b) < quadObj A b x := by
  have hdet : IsUnit A.det := isUnit_iff_ne_zero.mpr (ne_of_gt hA.det_pos)
  have hx₀ : A *ᵥ (A⁻¹ *ᵥ b) = b := by
    rw [mulVec_mulVec, mul_nonsing_inv A hdet, one_mulVec]
  refine ⟨by rw [quadGrad_apply, hx₀, sub_self], fun x hx ↦ ?_⟩
  have hdiff := quadObj_sub_of_mulVec_eq hA.isHermitian.isSymm hx₀ x
  have hpos : 0 < (x - A⁻¹ *ᵥ b) ⬝ᵥ (A *ᵥ (x - A⁻¹ *ᵥ b)) :=
    posDef_dotProduct_pos hA (sub_ne_zero.mpr hx)
  linarith

/-- The quadratic objective lifted to `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def quadObjEuclidean {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  quadObj A b x.ofLp
theorem quadObjEuclidean_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    quadObjEuclidean A b = fun x ↦ quadObj A b x.ofLp := by rfl
@[simp] theorem quadObjEuclidean_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadObjEuclidean A b x = quadObj A b x.ofLp := by rfl

/-- For symmetric `A`, `quadObjEuclidean A b` has Fréchet gradient `WithLp.toLp 2 (quadGrad A b x)`
at every point `x : EuclideanSpace ℝ (Fin n)`. -/
theorem hasGradientAt_quadObjEuclidean {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (b : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (quadObjEuclidean A b) (WithLp.toLp 2 (quadGrad A b x.ofLp)) x := by
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    A.toEuclideanLin.toContinuousLinearMap
  have hrem : ∀ h : EuclideanSpace ℝ (Fin n),
      quadObjEuclidean A b (x + h) - quadObjEuclidean A b x -
          ⟪(WithLp.toLp 2 (quadGrad A b x.ofLp) : EuclideanSpace ℝ (Fin n)), h⟫_ℝ =
        (1 / 2 : ℝ) * ⟪T h, h⟫_ℝ := fun h ↦ by
    have hsym : x.ofLp ⬝ᵥ (A *ᵥ h.ofLp) = h.ofLp ⬝ᵥ (A *ᵥ x.ofLp) :=
      dotProduct_mulVec_symm hA x.ofLp h.ofLp
    have hTh : ⟪T h, h⟫_ℝ = h.ofLp ⬝ᵥ (A *ᵥ h.ofLp) := by
      have hT_ofLp : (T h).ofLp = A *ᵥ h.ofLp := rfl
      change ⟪WithLp.toLp 2 (T h).ofLp, WithLp.toLp 2 h.ofLp⟫_ℝ = _
      rw [inner_toLp_eq_dotProduct, hT_ofLp, dotProduct_comm]
    have hgh : ⟪(WithLp.toLp 2 (quadGrad A b x.ofLp) : EuclideanSpace ℝ (Fin n)), h⟫_ℝ =
        (A *ᵥ x.ofLp - b) ⬝ᵥ h.ofLp := by
      simpa only [quadGrad_apply, WithLp.toLp_ofLp] using
        inner_toLp_eq_dotProduct (quadGrad A b x.ofLp) h.ofLp
    rw [hTh, hgh, quadObjEuclidean_apply, quadObjEuclidean_apply, WithLp.ofLp_add]
    simp only [quadObj_apply, mulVec_add, add_dotProduct, dotProduct_add, sub_dotProduct]
    rw [hsym, dotProduct_comm h.ofLp (A *ᵥ x.ofLp)]
    ring
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  refine (Asymptotics.isLittleO_congr (Filter.Eventually.of_forall hrem)
    Filter.EventuallyEq.rfl).mpr ?_
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n))
    (div_pos hc (lt_of_le_of_lt (norm_nonneg T) (lt_add_one ‖T‖)))] with h hh
  rw [mem_ball_zero_iff] at hh
  have hle : ‖(1 / 2 : ℝ) * ⟪T h, h⟫_ℝ‖ ≤ (‖T‖ + 1) * ‖h‖ * ‖h‖ := by
    calc ‖(1 / 2 : ℝ) * ⟪T h, h⟫_ℝ‖
        = (1 / 2 : ℝ) * ‖⟪T h, h⟫_ℝ‖ := by rw [norm_mul, Real.norm_of_nonneg (by positivity)]
      _ ≤ 1 * (‖T h‖ * ‖h‖) :=
          mul_le_mul (by norm_num) (norm_inner_le_norm (T h) h) (by positivity) (by positivity)
      _ ≤ (‖T‖ + 1) * ‖h‖ * ‖h‖ := by
          rw [one_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
          exact le_trans (T.le_opNorm h)
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg h))
  refine le_trans hle (mul_le_mul_of_nonneg_right ?_ (norm_nonneg h))
  exact (lt_div_iff₀' (lt_of_le_of_lt (norm_nonneg T) (lt_add_one ‖T‖))).mp hh |>.le

/-- Fréchet gradient of `quadObjEuclidean A b` on `EuclideanSpace ℝ (Fin n)` for symmetric `A`. -/
theorem gradient_quadObjEuclidean {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (b : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (quadObjEuclidean A b) x = WithLp.toLp 2 (quadGrad A b x.ofLp) :=
  (hasGradientAt_quadObjEuclidean hA b x).gradient

/-! ### Barzilai–Borwein Stepsizes and Inverse Stepsizes -/

/-- The quadratic BB1 stepsize `(g ⬝ᵥ g) / (g ⬝ᵥ (A *ᵥ g))`. -/
noncomputable def bb1Step {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) : ℝ :=
  (g ⬝ᵥ g) / (g ⬝ᵥ (A *ᵥ g))
theorem bb1Step_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    bb1Step A = fun g ↦ (g ⬝ᵥ g) / (g ⬝ᵥ (A *ᵥ g)) := by rfl
@[simp] theorem bb1Step_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) :
    bb1Step A g = (g ⬝ᵥ g) / (g ⬝ᵥ (A *ᵥ g)) := by rfl

/-- The quadratic BB2 stepsize `(g ⬝ᵥ (A *ᵥ g)) / (g ⬝ᵥ ((A ^ 2) *ᵥ g))`. -/
noncomputable def bb2Step {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) : ℝ :=
  (g ⬝ᵥ (A *ᵥ g)) / (g ⬝ᵥ ((A ^ 2) *ᵥ g))
theorem bb2Step_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    bb2Step A = fun g ↦ (g ⬝ᵥ (A *ᵥ g)) / (g ⬝ᵥ ((A ^ 2) *ᵥ g)) := by rfl
@[simp] theorem bb2Step_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) :
    bb2Step A g = (g ⬝ᵥ (A *ᵥ g)) / (g ⬝ᵥ ((A ^ 2) *ᵥ g)) := by rfl

/-- The quadratic BB1 inverse stepsize `(bb1Step A g)⁻¹`. -/
noncomputable def bb1InvStep {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) : ℝ :=
  (bb1Step A g)⁻¹
theorem bb1InvStep_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    bb1InvStep A = fun g ↦ (bb1Step A g)⁻¹ := by rfl
theorem bb1InvStep_eq_inv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) :
    bb1InvStep A g = (bb1Step A g)⁻¹ := by rfl
@[simp] theorem bb1InvStep_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) :
    bb1InvStep A g = (g ⬝ᵥ (A *ᵥ g)) / (g ⬝ᵥ g) := by
  rw [bb1InvStep_eq_inv, bb1Step_apply, inv_div]

/-- The quadratic BB2 inverse stepsize `(bb2Step A g)⁻¹`. -/
noncomputable def bb2InvStep {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) : ℝ :=
  (bb2Step A g)⁻¹
theorem bb2InvStep_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    bb2InvStep A = fun g ↦ (bb2Step A g)⁻¹ := by rfl
theorem bb2InvStep_eq_inv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) :
    bb2InvStep A g = (bb2Step A g)⁻¹ := by rfl
@[simp] theorem bb2InvStep_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) :
    bb2InvStep A g = (g ⬝ᵥ ((A ^ 2) *ᵥ g)) / (g ⬝ᵥ (A *ᵥ g)) := by
  rw [bb2InvStep_eq_inv, bb2Step_apply, inv_div]

/-- General two-point BB1 inverse stepsize `(s ⬝ᵥ y) / (s ⬝ᵥ s)`. -/
noncomputable def secantBB1Inv {n : ℕ} (s y : Fin n → ℝ) : ℝ :=
  (s ⬝ᵥ y) / (s ⬝ᵥ s)
theorem secantBB1Inv_def {n : ℕ} (s : Fin n → ℝ) :
    secantBB1Inv s = fun y ↦ (s ⬝ᵥ y) / (s ⬝ᵥ s) := by rfl
@[simp] theorem secantBB1Inv_apply {n : ℕ} (s y : Fin n → ℝ) :
    secantBB1Inv s y = (s ⬝ᵥ y) / (s ⬝ᵥ s) := by rfl

/-- General two-point BB2 stepsize `(y ⬝ᵥ s) / (y ⬝ᵥ y)`. -/
noncomputable def secantBB2Step {n : ℕ} (s y : Fin n → ℝ) : ℝ :=
  (y ⬝ᵥ s) / (y ⬝ᵥ y)
theorem secantBB2Step_def {n : ℕ} (s : Fin n → ℝ) :
    secantBB2Step s = fun y ↦ (y ⬝ᵥ s) / (y ⬝ᵥ y) := by rfl
@[simp] theorem secantBB2Step_apply {n : ℕ} (s y : Fin n → ℝ) :
    secantBB2Step s y = (y ⬝ᵥ s) / (y ⬝ᵥ y) := by rfl

/-- General two-point BB2 inverse stepsize `(y ⬝ᵥ y) / (y ⬝ᵥ s)`. -/
noncomputable def secantBB2Inv {n : ℕ} (s y : Fin n → ℝ) : ℝ :=
  (y ⬝ᵥ y) / (y ⬝ᵥ s)
theorem secantBB2Inv_def {n : ℕ} (s : Fin n → ℝ) :
    secantBB2Inv s = fun y ↦ (y ⬝ᵥ y) / (y ⬝ᵥ s) := by rfl
@[simp] theorem secantBB2Inv_apply {n : ℕ} (s y : Fin n → ℝ) :
    secantBB2Inv s y = (y ⬝ᵥ y) / (y ⬝ᵥ s) := by rfl

/-- For symmetric `A`, `g ⬝ᵥ ((A ^ 2) *ᵥ g)` equals `(A *ᵥ g) ⬝ᵥ (A *ᵥ g)`. -/
theorem dotProduct_sq_mulVec_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (g : Fin n → ℝ) : g ⬝ᵥ ((A ^ 2) *ᵥ g) = (A *ᵥ g) ⬝ᵥ (A *ᵥ g) := by
  rw [sq, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hA.eq]

/-- For symmetric `A`, `bb2InvStep A g` is the harmonic Rayleigh quotient
`((A *ᵥ g) ⬝ᵥ (A *ᵥ g)) / (g ⬝ᵥ (A *ᵥ g))`. -/
theorem bb2InvStep_eq_harmonic {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (g : Fin n → ℝ) : bb2InvStep A g = ((A *ᵥ g) ⬝ᵥ (A *ᵥ g)) / (g ⬝ᵥ (A *ᵥ g)) := by
  rw [bb2InvStep_apply, dotProduct_sq_mulVec_eq hA]

/-- Positivity of `bb1Step A g` for positive definite `A` and nonzero `g`. -/
theorem bb1Step_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {g : Fin n → ℝ}
    (hg : g ≠ 0) : 0 < bb1Step A g := by
  rw [bb1Step_apply]; exact div_pos (dotProduct_self_pos hg) (posDef_dotProduct_pos hA hg)

/-- Positivity of `bb1InvStep A g` for positive definite `A` and nonzero `g`. -/
theorem bb1InvStep_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {g : Fin n → ℝ}
    (hg : g ≠ 0) : 0 < bb1InvStep A g := by
  rw [bb1InvStep_eq_inv]; exact inv_pos.mpr (bb1Step_pos hA hg)

/-- Positivity of `bb2Step A g` for positive definite `A` and nonzero `g`. -/
theorem bb2Step_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {g : Fin n → ℝ}
    (hg : g ≠ 0) : 0 < bb2Step A g := by
  have hgAg : 0 < g ⬝ᵥ (A *ᵥ g) := posDef_dotProduct_pos hA hg
  have hAg : A *ᵥ g ≠ 0 := fun h ↦ by simp [h] at hgAg
  rw [bb2Step_apply, dotProduct_sq_mulVec_eq hA.isHermitian.isSymm]
  exact div_pos hgAg (dotProduct_self_pos hAg)

/-- Positivity of `bb2InvStep A g` for positive definite `A` and nonzero `g`. -/
theorem bb2InvStep_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {g : Fin n → ℝ}
    (hg : g ≠ 0) : 0 < bb2InvStep A g := by
  rw [bb2InvStep_eq_inv]; exact inv_pos.mpr (bb2Step_pos hA hg)

/-- Cauchy–Schwarz ordering `bb1InvStep A g ≤ bb2InvStep A g` for positive definite `A`. -/
theorem bb1InvStep_le_bb2InvStep {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {g : Fin n → ℝ} (hg : g ≠ 0) : bb1InvStep A g ≤ bb2InvStep A g := by
  rw [bb1InvStep_apply, bb2InvStep_eq_harmonic hA.isHermitian.isSymm,
    div_le_div_iff₀ (dotProduct_self_pos hg) (posDef_dotProduct_pos hA hg)]
  set u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 g
  set v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (A *ᵥ g)
  have hcs := real_inner_mul_inner_self_le u v
  rw [inner_toLp_eq_dotProduct, inner_toLp_eq_dotProduct, inner_toLp_eq_dotProduct,
    mul_comm (g ⬝ᵥ g)] at hcs
  exact hcs

/-- Upper spectral bound `bb2InvStep A g ≤ λ_n(A)` for positive definite `A` and nonzero `g`. -/
theorem bb2InvStep_le_eigenvaluesInc_last {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {g : Fin n → ℝ} (hg : g ≠ 0) :
    bb2InvStep A g ≤
      hA.isHermitian.eigenvaluesInc ⟨Fintype.card (Fin n) - 1,
        Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  classical
  let S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt A
  have hS_sym : S.IsSymm :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).isHermitian.isSymm
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  let w : Fin n → ℝ := S *ᵥ g
  have hww : w ⬝ᵥ w = g ⬝ᵥ (A *ᵥ g) := by
    calc w ⬝ᵥ w = (S *ᵥ g) ⬝ᵥ w := rfl
      _ = g ⬝ᵥ (S *ᵥ w) := dotProduct_mulVec_symm hS_sym w g
      _ = g ⬝ᵥ ((S * S) *ᵥ g) := by rw [mulVec_mulVec]
      _ = g ⬝ᵥ (A *ᵥ g) := by rw [hSS]
  have hw : w ≠ 0 := fun h0 ↦ by
    have hpos := posDef_dotProduct_pos hA hg
    rw [← hww, h0, zero_dotProduct] at hpos
    exact lt_irrefl 0 hpos
  have hwAw : w ⬝ᵥ (A *ᵥ w) = (A *ᵥ g) ⬝ᵥ (A *ᵥ g) := by
    have hSw : S *ᵥ w = A *ᵥ g := by dsimp only [w]; rw [mulVec_mulVec, hSS]
    have hAw : A *ᵥ w = S *ᵥ (S *ᵥ w) :=
      (congrArg (· *ᵥ w) hSS.symm).trans (mulVec_mulVec w S S).symm
    rw [hAw, dotProduct_mulVec_symm hS_sym w (S *ᵥ w), hSw]
  have hrq : bb2InvStep A g = Matrix.rayleighQuotient A w := by
    rw [bb2InvStep_eq_harmonic hA.isHermitian.isSymm, Matrix.rayleighQuotient_def, hwAw, hww]
  rw [hrq]; exact hA.isHermitian.rayleighQuotient_le_eigenvaluesInc_last hw

/-- Complete Rayleigh, harmonic Rayleigh, positivity, Cauchy–Schwarz, and extreme eigenvalue
bounds for `bb1Step`, `bb1InvStep`, `bb2Step`, and `bb2InvStep`. -/
theorem bb1InvStep_eq_rayleighQuotient {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {g : Fin n → ℝ} (hg : g ≠ 0) :
    0 < bb1Step A g ∧
      bb1InvStep A g = Matrix.rayleighQuotient A g ∧
      Matrix.rayleighQuotient A g = (g ⬝ᵥ (A *ᵥ g)) / (g ⬝ᵥ g) ∧
      0 < bb2Step A g ∧
      bb2InvStep A g = ((A *ᵥ g) ⬝ᵥ (A *ᵥ g)) / (g ⬝ᵥ (A *ᵥ g)) ∧
      bb1InvStep A g ≤ bb2InvStep A g ∧
      hA.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩ ≤ bb1InvStep A g ∧
      bb2InvStep A g ≤
        hA.isHermitian.eigenvaluesInc ⟨Fintype.card (Fin n) - 1,
          Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  have hrq : bb1InvStep A g = Matrix.rayleighQuotient A g := by
    rw [bb1InvStep_apply, Matrix.rayleighQuotient_def]
  refine ⟨bb1Step_pos hA hg, hrq, Matrix.rayleighQuotient_def A g, bb2Step_pos hA hg,
    bb2InvStep_eq_harmonic hA.isHermitian.isSymm g, bb1InvStep_le_bb2InvStep hA hg, ?_,
    bb2InvStep_le_eigenvaluesInc_last hA hg⟩
  rw [hrq]; exact hA.isHermitian.eigenvaluesInc_zero_le_rayleighQuotient hg

/-- Exact Pythagorean identity for the scalar BB1 secant residual `y - α • s`. -/
theorem norm_sub_smul_secantBB1Inv_sq {n : ℕ} {s : Fin n → ℝ} (hs : s ≠ 0) (y : Fin n → ℝ)
    (α : ℝ) :
    ‖(WithLp.toLp 2 (y - α • s) : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
      ‖(WithLp.toLp 2 (y - secantBB1Inv s y • s) : EuclideanSpace ℝ (Fin n))‖ ^ 2 +
        (α - secantBB1Inv s y) ^ 2 * (s ⬝ᵥ s) := by
  have hss : s ⬝ᵥ s ≠ 0 := ne_of_gt (dotProduct_self_pos hs)
  rw [norm_toLp_sq_eq_dotProduct, norm_toLp_sq_eq_dotProduct]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    secantBB1Inv_apply]
  rw [dotProduct_comm y s]
  field_simp [hss]
  ring

/-- For nonzero `s`, `α₀ = secantBB1Inv s y` uniquely minimizes `α ↦ ‖y - α • s‖₂`. -/
theorem isStrictMin_secantBB1Inv {n : ℕ} {s : Fin n → ℝ} (hs : s ≠ 0) (y : Fin n → ℝ) :
    (∀ α : ℝ,
      ‖(WithLp.toLp 2 (y - secantBB1Inv s y • s) : EuclideanSpace ℝ (Fin n))‖ ≤
        ‖(WithLp.toLp 2 (y - α • s) : EuclideanSpace ℝ (Fin n))‖) ∧
      ∀ α : ℝ, α ≠ secantBB1Inv s y →
        ‖(WithLp.toLp 2 (y - secantBB1Inv s y • s) : EuclideanSpace ℝ (Fin n))‖ <
          ‖(WithLp.toLp 2 (y - α • s) : EuclideanSpace ℝ (Fin n))‖ := by
  have hss : 0 < s ⬝ᵥ s := dotProduct_self_pos hs
  refine ⟨fun α ↦ ?_, fun α hα ↦ ?_⟩
  · have hsq := norm_sub_smul_secantBB1Inv_sq hs y α
    have hnonneg : 0 ≤ (α - secantBB1Inv s y) ^ 2 * (s ⬝ᵥ s) :=
      mul_nonneg (sq_nonneg _) hss.le
    nlinarith [norm_nonneg (WithLp.toLp 2 (y - α • s) : EuclideanSpace ℝ (Fin n)),
      norm_nonneg (WithLp.toLp 2 (y - secantBB1Inv s y • s) : EuclideanSpace ℝ (Fin n))]
  · have hsq := norm_sub_smul_secantBB1Inv_sq hs y α
    have hpos : 0 < (α - secantBB1Inv s y) ^ 2 * (s ⬝ᵥ s) :=
      mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hα)) hss
    nlinarith [norm_nonneg (WithLp.toLp 2 (y - α • s) : EuclideanSpace ℝ (Fin n)),
      norm_nonneg (WithLp.toLp 2 (y - secantBB1Inv s y • s) : EuclideanSpace ℝ (Fin n))]

/-- Quadratic specialization of `secantBB1Inv`: when `s = -β • g` (`β ≠ 0`) and `y = A *ᵥ s`,
`secantBB1Inv s y = bb1InvStep A g`. -/
theorem secantBB1Inv_quadratic {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ)
    {β : ℝ} (hβ : β ≠ 0) :
    secantBB1Inv (-β • g) (A *ᵥ (-β • g)) = bb1InvStep A g := by
  simp only [secantBB1Inv_apply, bb1InvStep_apply, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, neg_mul, mul_neg, neg_neg, ← mul_assoc]
  exact mul_div_mul_left _ _ (mul_ne_zero hβ hβ)

/-- For nonzero `y`, `β₀ = secantBB2Step s y` uniquely minimizes `β ↦ ‖β • y - s‖₂`. -/
theorem isStrictMin_secantBB2Step {n : ℕ} (s : Fin n → ℝ) {y : Fin n → ℝ} (hy : y ≠ 0) :
    (∀ β : ℝ,
      ‖(WithLp.toLp 2 (secantBB2Step s y • y - s) : EuclideanSpace ℝ (Fin n))‖ ≤
        ‖(WithLp.toLp 2 (β • y - s) : EuclideanSpace ℝ (Fin n))‖) ∧
      ∀ β : ℝ, β ≠ secantBB2Step s y →
        ‖(WithLp.toLp 2 (secantBB2Step s y • y - s) : EuclideanSpace ℝ (Fin n))‖ <
          ‖(WithLp.toLp 2 (β • y - s) : EuclideanSpace ℝ (Fin n))‖ := by
  have heq : secantBB2Step s y = secantBB1Inv y s := by
    rw [secantBB2Step_apply, secantBB1Inv_apply]
  have hnorm : ∀ β : ℝ,
      ‖(WithLp.toLp 2 (β • y - s) : EuclideanSpace ℝ (Fin n))‖ =
        ‖(WithLp.toLp 2 (s - β • y) : EuclideanSpace ℝ (Fin n))‖ := fun β ↦ by
    rw [← norm_neg, ← WithLp.toLp_neg, neg_sub]
  simp_rw [hnorm, heq]
  exact isStrictMin_secantBB1Inv hy s

/-- Quadratic specialization of `secantBB2Step` and `secantBB2Inv` for symmetric (in particular,
positive definite) `A`. -/
theorem secantBB2Step_quadratic {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (g : Fin n → ℝ) {β : ℝ} (hβ : β ≠ 0) :
    secantBB2Step (-β • g) (A *ᵥ (-β • g)) = bb2Step A g ∧
      (secantBB2Inv (-β • g) (A *ᵥ (-β • g)))⁻¹ = bb2Step A g := by
  have hsym := hA.isHermitian.isSymm
  have h1 : secantBB2Step (-β • g) (A *ᵥ (-β • g)) = bb2Step A g := by
    rw [secantBB2Step_apply, bb2Step_apply, dotProduct_sq_mulVec_eq hsym]
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, neg_mul, mul_neg,
      neg_neg, ← mul_assoc]
    rw [dotProduct_comm (A *ᵥ g) g]
    exact mul_div_mul_left _ _ (mul_ne_zero hβ hβ)
  exact ⟨h1, by rw [secantBB2Inv_apply, inv_div, ← secantBB2Step_apply, h1]⟩

/-! ### Stored Gradient, Step, and Bidiagonal / Cumulative-Sum LMSD Matrices -/

/-- Stored `n × m` gradient matrix `G = [g₁ ⋯ gₘ]` taking the first `m` columns of `g`. -/
def gradMatrix {n m : ℕ} (g : Fin (m + 1) → Fin n → ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ g j.castSucc i
theorem gradMatrix_def {n m : ℕ} (g : Fin (m + 1) → Fin n → ℝ) :
    gradMatrix g = Matrix.of fun i j ↦ g j.castSucc i := by rfl
@[simp] theorem gradMatrix_apply {n m : ℕ} (g : Fin (m + 1) → Fin n → ℝ) (i : Fin n) (j : Fin m) :
    gradMatrix g i j = g j.castSucc i := by rfl

/-- Extended `n × (m + 1)` gradient matrix `[G  g_{m+1}]` storing all `m + 1` gradients. -/
def extendedGradMatrix {n m : ℕ} (g : Fin (m + 1) → Fin n → ℝ) :
    Matrix (Fin n) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦ g j i
theorem extendedGradMatrix_def {n m : ℕ} (g : Fin (m + 1) → Fin n → ℝ) :
    extendedGradMatrix g = Matrix.of fun i j ↦ g j i := by rfl
@[simp] theorem extendedGradMatrix_apply {n m : ℕ} (g : Fin (m + 1) → Fin n → ℝ) (i : Fin n)
    (j : Fin (m + 1)) : extendedGradMatrix g i j = g j i := by rfl

/-- Horizontal block matrix `[M  v]` obtained by appending a final column `v` to `M`. -/
def appendCol {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) (v : Fin r → ℝ) :
    Matrix (Fin r) (Fin (c + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.lastCases (v i) (fun k ↦ M i k) j
theorem appendCol_def {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) (v : Fin r → ℝ) :
    appendCol M v = Matrix.of fun i j ↦ Fin.lastCases (v i) (fun k ↦ M i k) j := by rfl
theorem appendCol_apply {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) (v : Fin r → ℝ)
    (i : Fin r) (j : Fin (c + 1)) :
    appendCol M v i j = Fin.lastCases (v i) (fun k ↦ M i k) j := by rfl

@[simp] theorem appendCol_castSucc {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) (v : Fin r → ℝ)
    (i : Fin r) (k : Fin c) : appendCol M v i k.castSucc = M i k := by
  simp [appendCol_apply]

@[simp] theorem appendCol_last {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) (v : Fin r → ℝ)
    (i : Fin r) : appendCol M v i (Fin.last c) = v i := by
  simp [appendCol_apply]

/-- `[G  g_{m+1}]` equals `appendCol (gradMatrix g) (g (Fin.last m))`. -/
theorem extendedGradMatrix_eq_appendCol {n m : ℕ} (g : Fin (m + 1) → Fin n → ℝ) :
    extendedGradMatrix g = appendCol (gradMatrix g) (g (Fin.last m)) := by
  ext i j
  refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp

/-- Left-multiplying `[M  v]` by `P` distributes as `[P * M  P *ᵥ v]`. -/
theorem mul_appendCol {p r c : ℕ} (P : Matrix (Fin p) (Fin r) ℝ) (M : Matrix (Fin r) (Fin c) ℝ)
    (v : Fin r → ℝ) : P * appendCol M v = appendCol (P * M) (P *ᵥ v) := by
  ext i j
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  · simp [Matrix.mul_apply]

/-- Left-multiplying `[M  v]` by a transpose `Qᵀ` distributes as `[Qᵀ * M  Qᵀ *ᵥ v]`. -/
theorem transpose_mul_appendCol {p r c : ℕ} (Q : Matrix (Fin r) (Fin p) ℝ)
    (M : Matrix (Fin r) (Fin c) ℝ) (v : Fin r → ℝ) :
    Qᵀ * appendCol M v = appendCol (Qᵀ * M) (Qᵀ *ᵥ v) :=
  mul_appendCol Qᵀ M v

/-- Diagonal matrix `D = diag(α₁, …, αₘ)` of stored inverse stepsizes. -/
def invStepDiag {m : ℕ} (α : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal α
theorem invStepDiag_def {m : ℕ} (α : Fin m → ℝ) :
    invStepDiag α = Matrix.diagonal α := by rfl
@[simp] theorem invStepDiag_apply_self {m : ℕ} (α : Fin m → ℝ) (j : Fin m) :
    invStepDiag α j j = α j := by
  simp [invStepDiag_def]
theorem invStepDiag_apply_of_ne {m : ℕ} (α : Fin m → ℝ) {i j : Fin m} (hij : i ≠ j) :
    invStepDiag α i j = 0 := by
  rw [invStepDiag_def]
  exact diagonal_apply_ne α hij

/-- When all inverse stepsizes `α j` are nonzero, `(invStepDiag α)⁻¹ = diagonal (fun j ↦ (α j)⁻¹)`.
-/
theorem invStepDiag_inv_eq_diagonal {m : ℕ} {α : Fin m → ℝ} (hα : ∀ j, α j ≠ 0) :
    (invStepDiag α)⁻¹ = Matrix.diagonal fun j ↦ (α j)⁻¹ := by
  refine inv_eq_right_inv ?_
  rw [invStepDiag_def, diagonal_mul_diagonal]
  convert diagonal_one (n := Fin m) (α := ℝ) with j
  exact mul_inv_cancel₀ (hα j)

theorem invStepDiag_mul_inv {m : ℕ} {α : Fin m → ℝ} (hα : ∀ j, α j ≠ 0) :
    invStepDiag α * (invStepDiag α)⁻¹ = 1 := by
  rw [invStepDiag_inv_eq_diagonal hα, invStepDiag_def, diagonal_mul_diagonal]
  convert diagonal_one (n := Fin m) (α := ℝ) with j
  exact mul_inv_cancel₀ (hα j)

theorem inv_mul_invStepDiag {m : ℕ} {α : Fin m → ℝ} (hα : ∀ j, α j ≠ 0) :
    (invStepDiag α)⁻¹ * invStepDiag α = 1 := by
  rw [invStepDiag_inv_eq_diagonal hα, invStepDiag_def, diagonal_mul_diagonal]
  convert diagonal_one (n := Fin m) (α := ℝ) with j
  exact inv_mul_cancel₀ (hα j)

/-- Stored `n × m` step matrix `S = -G * D⁻¹`. -/
noncomputable def stepMatrix {n m : ℕ} (g : Fin (m + 1) → Fin n → ℝ) (α : Fin m → ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  -(gradMatrix g * (invStepDiag α)⁻¹)
theorem stepMatrix_def {n m : ℕ} (g : Fin (m + 1) → Fin n → ℝ) (α : Fin m → ℝ) :
    stepMatrix g α = -(gradMatrix g * (invStepDiag α)⁻¹) := by rfl

theorem stepMatrix_apply_of_ne_zero {n m : ℕ} (g : Fin (m + 1) → Fin n → ℝ) {α : Fin m → ℝ}
    (hα : ∀ j, α j ≠ 0) (i : Fin n) (j : Fin m) :
    stepMatrix g α i j = -(α j)⁻¹ * g j.castSucc i := by
  rw [stepMatrix_def, invStepDiag_inv_eq_diagonal hα, Matrix.neg_apply, mul_diagonal,
    gradMatrix_apply]
  ring

/-- Stored `n × m` gradient-difference matrix `Y = [y₁ ⋯ yₘ]` with `yⱼ = g_{j+1} - gⱼ`. -/
def gradDiffMatrix {n m : ℕ} (g : Fin (m + 1) → Fin n → ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ g j.succ i - g j.castSucc i
theorem gradDiffMatrix_def {n m : ℕ} (g : Fin (m + 1) → Fin n → ℝ) :
    gradDiffMatrix g = Matrix.of fun i j ↦ g j.succ i - g j.castSucc i := by rfl
@[simp] theorem gradDiffMatrix_apply {n m : ℕ} (g : Fin (m + 1) → Fin n → ℝ) (i : Fin n)
    (j : Fin m) : gradDiffMatrix g i j = g j.succ i - g j.castSucc i := by rfl

/-- The `(m + 1) × m` forward-difference bidiagonal matrix `K` with `K_{j,j} = -1` and
`K_{j+1,j} = 1`. -/
def diffMatrixK (m : ℕ) : Matrix (Fin (m + 1)) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    (if i = j.succ then (1 : ℝ) else 0) - (if i = j.castSucc then (1 : ℝ) else 0)
theorem diffMatrixK_def (m : ℕ) :
    diffMatrixK m = Matrix.of fun i j ↦
      (if i = j.succ then (1 : ℝ) else 0) - (if i = j.castSucc then (1 : ℝ) else 0) := by rfl
@[simp] theorem diffMatrixK_apply (m : ℕ) (i : Fin (m + 1)) (j : Fin m) :
    diffMatrixK m i j =
      (if i = j.succ then (1 : ℝ) else 0) - (if i = j.castSucc then (1 : ℝ) else 0) := by rfl

/-- Fletcher's `(m + 1) × m` bidiagonal matrix `J = -(K * D)` with `J_{j,j} = αⱼ` and
`J_{j+1,j} = -αⱼ`. -/
def fletcherMatrixJ {m : ℕ} (α : Fin m → ℝ) : Matrix (Fin (m + 1)) (Fin m) ℝ :=
  -(diffMatrixK m * invStepDiag α)
theorem fletcherMatrixJ_def {m : ℕ} (α : Fin m → ℝ) :
    fletcherMatrixJ α = -(diffMatrixK m * invStepDiag α) := by rfl
@[simp] theorem fletcherMatrixJ_apply {m : ℕ} (α : Fin m → ℝ) (i : Fin (m + 1)) (j : Fin m) :
    fletcherMatrixJ α i j =
      (if i = j.castSucc then α j else 0) - (if i = j.succ then α j else 0) := by
  rw [fletcherMatrixJ_def, invStepDiag_def, Matrix.neg_apply, mul_diagonal, diffMatrixK_apply]
  split_ifs <;> ring

/-- The `(m + 1) × m` cumulative lower-ones matrix scaled on the right by `D⁻¹` for harmonic
Rayleigh–Ritz extraction. -/
noncomputable def harmonicMatrixJ {m : ℕ} (α : Fin m → ℝ) : Matrix (Fin (m + 1)) (Fin m) ℝ :=
  (Matrix.of fun (i : Fin (m + 1)) (j : Fin m) ↦ if (j : ℕ) ≤ (i : ℕ) then (1 : ℝ) else 0) *
    (invStepDiag α)⁻¹
theorem harmonicMatrixJ_def {m : ℕ} (α : Fin m → ℝ) :
    harmonicMatrixJ α =
      (Matrix.of fun (i : Fin (m + 1)) (j : Fin m) ↦ if (j : ℕ) ≤ (i : ℕ) then (1 : ℝ) else 0) *
        (invStepDiag α)⁻¹ := by rfl
theorem harmonicMatrixJ_apply_of_ne_zero {m : ℕ} {α : Fin m → ℝ} (hα : ∀ j, α j ≠ 0)
    (i : Fin (m + 1)) (j : Fin m) :
    harmonicMatrixJ α i j = if (j : ℕ) ≤ (i : ℕ) then (α j)⁻¹ else 0 := by
  rw [harmonicMatrixJ_def, invStepDiag_inv_eq_diagonal hα, mul_diagonal]
  simp only [of_apply]
  split_ifs <;> ring

/-- Steepest descent gradient recurrence `g_{j+1} = gⱼ - βⱼ • (A *ᵥ gⱼ)` for a quadratic objective
with Hessian `A`. -/
def IsQuadGradientChain {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin (m + 1) → Fin n → ℝ) (β : Fin m → ℝ) : Prop :=
  ∀ j : Fin m, g j.succ = g j.castSucc - β j • (A *ᵥ g j.castSucc)
theorem isQuadGradientChain_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin (m + 1) → Fin n → ℝ) (β : Fin m → ℝ) :
    IsQuadGradientChain A g β =
      ∀ j : Fin m, g j.succ = g j.castSucc - β j • (A *ᵥ g j.castSucc) := by rfl
@[simp] theorem isQuadGradientChain_iff {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin (m + 1) → Fin n → ℝ) (β : Fin m → ℝ) :
    IsQuadGradientChain A g β ↔
      ∀ j : Fin m, g j.succ = g j.castSucc - β j • (A *ᵥ g j.castSucc) := by rfl

/-- Gradients `gᵢ = quadGrad A b (xᵢ)` along steepest descent iterates `x_{j+1} = sdStep xⱼ βⱼ gⱼ`
satisfy `IsQuadGradientChain A g β`. -/
theorem isQuadGradientChain_of_iterates {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (x : Fin (m + 1) → Fin n → ℝ) (β : Fin m → ℝ)
    (hx : ∀ j : Fin m, x j.succ = sdStep (x j.castSucc) (β j) (quadGrad A b (x j.castSucc))) :
    IsQuadGradientChain A (fun i ↦ quadGrad A b (x i)) β := by
  rw [isQuadGradientChain_iff]
  intro j
  rw [hx j, quadGrad_sdStep]

/-! ### Foundational Matrix Identities -/

/-- Exact forward-difference factorization `Y = [G  g_{m+1}] * K`. -/
theorem gradDiffMatrix_eq_extendedGradMatrix_mul_K {n m : ℕ} (g : Fin (m + 1) → Fin n → ℝ) :
    gradDiffMatrix g = extendedGradMatrix g * diffMatrixK m := by
  ext i j
  simp only [gradDiffMatrix_apply, Matrix.mul_apply, extendedGradMatrix_apply, diffMatrixK_apply,
    mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- Scaled forward-difference identity `Y * D = -([G  g_{m+1}] * J)`. -/
theorem gradDiffMatrix_mul_invStepDiag {n m : ℕ} (g : Fin (m + 1) → Fin n → ℝ)
    (α : Fin m → ℝ) :
    gradDiffMatrix g * invStepDiag α = -(extendedGradMatrix g * fletcherMatrixJ α) := by
  rw [gradDiffMatrix_eq_extendedGradMatrix_mul_K, fletcherMatrixJ_def, Matrix.mul_neg, neg_neg,
    Matrix.mul_assoc]

/-- Telescoping cumulative-sum identity `-G * D⁻¹ = [Y  -g_{m+1}] * harmonicMatrixJ α`. -/
theorem neg_gradMatrix_mul_inv_eq_appendCol_harmonicMatrixJ {n m : ℕ}
    (g : Fin (m + 1) → Fin n → ℝ) {α : Fin m → ℝ} (hα : ∀ j, α j ≠ 0) :
    -(gradMatrix g * (invStepDiag α)⁻¹) =
      appendCol (gradDiffMatrix g) (-g (Fin.last m)) * harmonicMatrixJ α := by
  ext r j
  rw [Matrix.neg_apply, invStepDiag_inv_eq_diagonal hα, mul_diagonal, gradMatrix_apply,
    Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [appendCol_castSucc, appendCol_last, gradDiffMatrix_apply, Pi.neg_apply,
    harmonicMatrixJ_apply_of_ne_zero hα, Fin.val_castSucc, Fin.val_last, mul_ite, mul_zero,
    le_of_lt j.isLt, ↓reduceIte]
  set f : ℕ → ℝ := fun t ↦ if ht : t < m + 1 then g ⟨t, ht⟩ r else 0
  have hsum : (∑ k : Fin m,
      if (j : ℕ) ≤ (k : ℕ) then (g k.succ r - g k.castSucc r) * (α j)⁻¹ else 0) =
      (∑ t ∈ Finset.Ico (j : ℕ) m, (f (t + 1) - f t)) * (α j)⁻¹ := by
    rw [Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_bij (fun k _ ↦ (k : ℕ)) ?_ ?_ ?_ ?_
    · intro k hk; exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hk).2, k.isLt⟩
    · intro k₁ _ k₂ _ h; exact Fin.ext h
    · intro t ht
      exact ⟨⟨t, (Finset.mem_Ico.mp ht).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp ht).1⟩, rfl⟩
    · intro k _
      have hk1 : (k : ℕ) + 1 < m + 1 := Nat.add_lt_add_right k.isLt 1
      have hk0 : (k : ℕ) < m + 1 := Nat.lt_succ_of_lt k.isLt
      simp only [f, hk1, hk0, ↓reduceDIte]
      rfl
  have htel : ∑ t ∈ Finset.Ico (j : ℕ) m, (f (t + 1) - f t) =
      g (Fin.last m) r - g j.castSucc r := by
    rw [Finset.sum_Ico_sub f (le_of_lt j.isLt)]
    have hm : m < m + 1 := Nat.lt_succ_self m
    have hj : (j : ℕ) < m + 1 := Nat.lt_succ_of_lt j.isLt
    simp only [f, hm, hj, ↓reduceDIte]
    rfl
  rw [hsum, htel]
  ring

/-- Equivalent telescoping form `stepMatrix g α = [Y  -g_{m+1}] * harmonicMatrixJ α`. -/
theorem stepMatrix_eq_appendCol_harmonicMatrixJ {n m : ℕ} (g : Fin (m + 1) → Fin n → ℝ)
    {α : Fin m → ℝ} (hα : ∀ j, α j ≠ 0) :
    stepMatrix g α = appendCol (gradDiffMatrix g) (-g (Fin.last m)) * harmonicMatrixJ α := by
  rw [stepMatrix_def]
  exact neg_gradMatrix_mul_inv_eq_appendCol_harmonicMatrixJ g hα

/-- Quadratic multi-secant identity `Y = A * S` for steepest descent gradient chains. -/
theorem gradDiffMatrix_eq_mul_stepMatrix {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {g : Fin (m + 1) → Fin n → ℝ} {α : Fin m → ℝ}
    (hchain : IsQuadGradientChain A g fun j ↦ (α j)⁻¹) (hα : ∀ j, α j ≠ 0) :
    gradDiffMatrix g = A * stepMatrix g α := by
  rw [isQuadGradientChain_iff] at hchain
  ext i j
  rw [gradDiffMatrix_apply, hchain j, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stepMatrix_def,
    Matrix.mul_neg, ← Matrix.mul_assoc, invStepDiag_inv_eq_diagonal hα, Matrix.neg_apply,
    mul_diagonal]
  have hcol : (A * gradMatrix g) i j = (A *ᵥ g j.castSucc) i := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hcol]
  ring

/-- Quadratic gradient-difference relation `Y = -(A * G * D⁻¹)`. -/
theorem gradDiffMatrix_eq_neg_mul_gradMatrix_mul_inv {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {g : Fin (m + 1) → Fin n → ℝ} {α : Fin m → ℝ}
    (hchain : IsQuadGradientChain A g fun j ↦ (α j)⁻¹) (hα : ∀ j, α j ≠ 0) :
    gradDiffMatrix g = -(A * gradMatrix g * (invStepDiag α)⁻¹) := by
  rw [gradDiffMatrix_eq_mul_stepMatrix hchain hα, stepMatrix_def, Matrix.mul_neg,
    Matrix.mul_assoc]

/-- Quadratic Hessian-gradient identity `A * G = -(Y * D)`. -/
theorem mul_gradMatrix_eq_neg_gradDiffMatrix_mul_invStepDiag {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {g : Fin (m + 1) → Fin n → ℝ} {α : Fin m → ℝ}
    (hchain : IsQuadGradientChain A g fun j ↦ (α j)⁻¹) (hα : ∀ j, α j ≠ 0) :
    A * gradMatrix g = -(gradDiffMatrix g * invStepDiag α) := by
  rw [gradDiffMatrix_eq_neg_mul_gradMatrix_mul_inv hchain hα, Matrix.neg_mul, neg_neg,
    Matrix.mul_assoc, inv_mul_invStepDiag hα, Matrix.mul_one]

/-- Matrix-free Hessian-gradient factorization `A * G = [G  g_{m+1}] * J`. -/
theorem mul_gradMatrix_eq_extendedGradMatrix_mul_J {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {g : Fin (m + 1) → Fin n → ℝ} {α : Fin m → ℝ}
    (hchain : IsQuadGradientChain A g fun j ↦ (α j)⁻¹) (hα : ∀ j, α j ≠ 0) :
    A * gradMatrix g = extendedGradMatrix g * fletcherMatrixJ α := by
  rw [mul_gradMatrix_eq_neg_gradDiffMatrix_mul_invStepDiag hchain hα,
    gradDiffMatrix_mul_invStepDiag, neg_neg]

/-- Inverse-Hessian gradient-difference relation `A⁻¹ * Y = -G * D⁻¹` for invertible `A`. -/
theorem inv_mul_gradDiffMatrix_eq_neg_gradMatrix_mul_inv {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) {g : Fin (m + 1) → Fin n → ℝ} {α : Fin m → ℝ}
    (hchain : IsQuadGradientChain A g fun j ↦ (α j)⁻¹) (hα : ∀ j, α j ≠ 0) :
    A⁻¹ * gradDiffMatrix g = -(gradMatrix g * (invStepDiag α)⁻¹) := by
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA
  rw [gradDiffMatrix_eq_mul_stepMatrix hchain hα, ← Matrix.mul_assoc, nonsing_inv_mul A hdet,
    Matrix.one_mul, stepMatrix_def]

/-- Matrix-free inverse-Hessian factorization `A⁻¹ * Y = [Y  -g_{m+1}] * harmonicMatrixJ α`
for invertible `A` (in particular, when `A.PosDef`). -/
theorem inv_mul_gradDiffMatrix_eq_appendCol_harmonicMatrixJ {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) {g : Fin (m + 1) → Fin n → ℝ} {α : Fin m → ℝ}
    (hchain : IsQuadGradientChain A g fun j ↦ (α j)⁻¹) (hα : ∀ j, α j ≠ 0) :
    A⁻¹ * gradDiffMatrix g =
      appendCol (gradDiffMatrix g) (-g (Fin.last m)) * harmonicMatrixJ α := by
  rw [inv_mul_gradDiffMatrix_eq_neg_gradMatrix_mul_inv hA hchain hα,
    neg_gradMatrix_mul_inv_eq_appendCol_harmonicMatrixJ g hα]

/-- Specialization of `inv_mul_gradDiffMatrix_eq_appendCol_harmonicMatrixJ` to positive definite
`A`. -/
theorem inv_mul_gradDiffMatrix_eq_appendCol_harmonicMatrixJ_of_posDef {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {g : Fin (m + 1) → Fin n → ℝ} {α : Fin m → ℝ}
    (hchain : IsQuadGradientChain A g fun j ↦ (α j)⁻¹) (hα : ∀ j, α j ≠ 0) :
    A⁻¹ * gradDiffMatrix g =
      appendCol (gradDiffMatrix g) (-g (Fin.last m)) * harmonicMatrixJ α := by
  have hunit : IsUnit A :=
    (isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt hA.det_pos))
  exact inv_mul_gradDiffMatrix_eq_appendCol_harmonicMatrixJ hunit hchain hα

/-- Gramian factorization `Sᵀ * S = D⁻¹ * Gᵀ * G * D⁻¹` for the LMSD step matrix. -/
theorem transpose_stepMatrix_mul_stepMatrix {n m : ℕ} (g : Fin (m + 1) → Fin n → ℝ)
    (α : Fin m → ℝ) :
    (stepMatrix g α)ᵀ * stepMatrix g α =
      (invStepDiag α)⁻¹ * (gradMatrix g)ᵀ * gradMatrix g * (invStepDiag α)⁻¹ := by
  have hsym : ((invStepDiag α)⁻¹)ᵀ = (invStepDiag α)⁻¹ := by
    rw [transpose_nonsing_inv, invStepDiag_def, diagonal_transpose]
  rw [stepMatrix_def, transpose_neg, transpose_mul, hsym, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  simp only [Matrix.mul_assoc]

/-- Cross-Gramian factorization `Sᵀ * Y = -(D⁻¹ * Gᵀ * [G  g_{m+1}] * K)` for LMSD matrices. -/
theorem transpose_stepMatrix_mul_gradDiffMatrix {n m : ℕ} (g : Fin (m + 1) → Fin n → ℝ)
    (α : Fin m → ℝ) :
    (stepMatrix g α)ᵀ * gradDiffMatrix g =
      -((invStepDiag α)⁻¹ * (gradMatrix g)ᵀ * extendedGradMatrix g * diffMatrixK m) := by
  have hsym : ((invStepDiag α)⁻¹)ᵀ = (invStepDiag α)⁻¹ := by
    rw [transpose_nonsing_inv, invStepDiag_def, diagonal_transpose]
  rw [stepMatrix_def, gradDiffMatrix_eq_extendedGradMatrix_mul_K, transpose_neg, transpose_mul,
    hsym, Matrix.neg_mul]
  simp only [Matrix.mul_assoc]

end Papers.arxiv_2308_15145
