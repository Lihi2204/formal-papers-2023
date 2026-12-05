module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Schweiger, "On Moebius maps which are
   characterised by the configuration of their dual maps", arXiv:2311.14978 (v1),
   https://arxiv.org/abs/2311.14978. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Möbius Branch Systems, Dual Maps, and Jump Transformations

Formalization of Section 0 (Introduction) of Fritz Schweiger, *On Moebius maps which are
characterised by the configuration of their dual maps* (`arXiv:2311.14978`, 2023).

## Main declarations
- `mobiusMatrix`, `mobiusEval`, `dualMatrix`, `dualEval`, `mobiusJacobian`: fractional linear
  branches `V(x) = (c + d * x) / (a + b * x)` encoded via `Matrix (Fin 2) (Fin 2) ℝ`, their
  transposed duals `V*(y) = (b + d * y) / (a + c * y)`, and Jacobians `|a*d - b*c| / (a + b*x)^2`.
- `hasDerivAt_mobiusEval`, `abs_deriv_mobiusEval`, `mobiusEval_mul`, `mobiusJacobian_mul`:
  differentiability, derivative formula, and matrix-multiplication composition laws.
- `IsInvariantDensityTwo`, `IsInvariantDensityThree`: Perron-Frobenius fixed-point equations
  for two-branch and three-branch piecewise fractional linear maps.
- `dualIntervalDensity_eq`, `mobius_dual_partial_fraction`, `exceptionalDualThree_invariant`,
  `naturalDualThree_single_pole_invariant`: dual-interval density formula and general invariance
  criteria for natural and exceptional duals.
- `lemma1_jump_invariance`, `lemma1_jump_converse`, `lemma1_jump_swapped`: Lemma 1 (jump
  transformation / 1-step extension density relation) and branch-matching identities.

## Source correspondence
- Compiled `main.tex` (`arXiv:2311.14978`), Section 0 (lines 45-89),
  including Lemma 1 and Remarks 1-2.
-/

@[expose] public section

namespace Papers.arxiv_2311_14978

/-- Constructs the `2 × 2` real matrix `[[a, b], [c, d]]` associated to the fractional linear
branch `V(x) = (c + d * x) / (a + b * x)`. -/
def mobiusMatrix (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

/-- Unfolding lemma for `mobiusMatrix`. -/
theorem mobiusMatrix_def (a b c d : ℝ) :
    mobiusMatrix a b c d =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => a
        | 0, 1 => b
        | 1, 0 => c
        | 1, 1 => d := rfl

@[simp]
theorem mobiusMatrix_zero_zero (a b c d : ℝ) : mobiusMatrix a b c d 0 0 = a := rfl

@[simp]
theorem mobiusMatrix_zero_one (a b c d : ℝ) : mobiusMatrix a b c d 0 1 = b := rfl

@[simp]
theorem mobiusMatrix_one_zero (a b c d : ℝ) : mobiusMatrix a b c d 1 0 = c := rfl

@[simp]
theorem mobiusMatrix_one_one (a b c d : ℝ) : mobiusMatrix a b c d 1 1 = d := rfl

@[simp]
theorem mobiusMatrix_det (a b c d : ℝ) :
    (mobiusMatrix a b c d).det = a * d - b * c := by
  simp [Matrix.det_fin_two]

@[simp]
theorem mobiusMatrix_transpose (a b c d : ℝ) :
    (mobiusMatrix a b c d).transpose = mobiusMatrix a c b d := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Evaluation of the fractional linear branch `V_M(x) = (M 1 0 + M 1 1 * x) / (M 0 0 + M 0 1 * x)`
associated to a `2 × 2` matrix `M`. -/
noncomputable def mobiusEval (M : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) : ℝ :=
  (M 1 0 + M 1 1 * x) / (M 0 0 + M 0 1 * x)

/-- Unfolding lemma for `mobiusEval`. -/
theorem mobiusEval_def (M : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) :
    mobiusEval M x = (M 1 0 + M 1 1 * x) / (M 0 0 + M 0 1 * x) := rfl

@[simp]
theorem mobiusEval_matrix (a b c d x : ℝ) :
    mobiusEval (mobiusMatrix a b c d) x = (c + d * x) / (a + b * x) := rfl

/-- Adjoint (transposed) matrix `M* = Mᵀ` defining the dual fractional linear branch. -/
def dualMatrix (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  M.transpose

/-- Unfolding lemma for `dualMatrix`. -/
theorem dualMatrix_def (M : Matrix (Fin 2) (Fin 2) ℝ) : dualMatrix M = M.transpose := rfl

@[simp]
theorem dualMatrix_matrix (a b c d : ℝ) :
    dualMatrix (mobiusMatrix a b c d) = mobiusMatrix a c b d :=
  mobiusMatrix_transpose a b c d

@[simp]
theorem dualMatrix_det (M : Matrix (Fin 2) (Fin 2) ℝ) : (dualMatrix M).det = M.det :=
  Matrix.det_transpose M

/-- Evaluation of the dual fractional linear branch `V_M*(y) = (M 0 1 + M 1 1 * y) /
(M 0 0 + M 1 0 * y)`. -/
noncomputable def dualEval (M : Matrix (Fin 2) (Fin 2) ℝ) (y : ℝ) : ℝ :=
  mobiusEval (dualMatrix M) y

/-- Unfolding lemma for `dualEval`. -/
theorem dualEval_def (M : Matrix (Fin 2) (Fin 2) ℝ) (y : ℝ) :
    dualEval M y = (M 0 1 + M 1 1 * y) / (M 0 0 + M 1 0 * y) := rfl

@[simp]
theorem dualEval_matrix (a b c d y : ℝ) :
    dualEval (mobiusMatrix a b c d) y = (b + d * y) / (a + c * y) := rfl

/-- Jacobian `ω_M(x) = |det M| / (M 0 0 + M 0 1 * x)^2` of the fractional linear branch `V_M`,
representing `|V_M'(x)|` in the Perron-Frobenius operator. -/
noncomputable def mobiusJacobian (M : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) : ℝ :=
  |M.det| / (M 0 0 + M 0 1 * x) ^ 2

/-- Unfolding lemma for `mobiusJacobian`. -/
theorem mobiusJacobian_def (M : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) :
    mobiusJacobian M x = |M.det| / (M 0 0 + M 0 1 * x) ^ 2 := rfl

@[simp]
theorem mobiusJacobian_matrix (a b c d x : ℝ) :
    mobiusJacobian (mobiusMatrix a b c d) x = |a * d - b * c| / (a + b * x) ^ 2 := by
  simp [mobiusJacobian_def]

theorem mobiusJacobian_nonneg (M : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) :
    0 ≤ mobiusJacobian M x := by
  rw [mobiusJacobian_def]
  positivity

/-- Derivative of `mobiusEval M` at a point `x` where `M 0 0 + M 0 1 * x ≠ 0`. -/
theorem hasDerivAt_mobiusEval (M : Matrix (Fin 2) (Fin 2) ℝ) {x : ℝ}
    (hx : M 0 0 + M 0 1 * x ≠ 0) :
    HasDerivAt (mobiusEval M) (M.det / (M 0 0 + M 0 1 * x) ^ 2) x := by
  have hnum : HasDerivAt (fun t ↦ M 1 0 + M 1 1 * t) (M 1 1) x := by
    simpa using (hasDerivAt_id x).const_mul (M 1 1) |>.const_add (M 1 0)
  have hden : HasDerivAt (fun t ↦ M 0 0 + M 0 1 * t) (M 0 1) x := by
    simpa using (hasDerivAt_id x).const_mul (M 0 1) |>.const_add (M 0 0)
  have hdiv : HasDerivAt (fun t ↦ (M 1 0 + M 1 1 * t) / (M 0 0 + M 0 1 * t))
      ((M 1 1 * (M 0 0 + M 0 1 * x) - (M 1 0 + M 1 1 * x) * M 0 1) /
        (M 0 0 + M 0 1 * x) ^ 2) x :=
    hnum.div hden hx
  have hfun : (fun t ↦ (M 1 0 + M 1 1 * t) / (M 0 0 + M 0 1 * t)) = mobiusEval M :=
    funext fun t ↦ (mobiusEval_def M t).symm
  rw [hfun] at hdiv
  have hdet : M 1 1 * (M 0 0 + M 0 1 * x) - (M 1 0 + M 1 1 * x) * M 0 1 = M.det := by
    rw [Matrix.det_fin_two]
    ring
  rwa [hdet] at hdiv

/-- The Jacobian `mobiusJacobian M x` equals `|deriv (mobiusEval M) x|` whenever the denominator
is nonzero. -/
theorem abs_deriv_mobiusEval (M : Matrix (Fin 2) (Fin 2) ℝ) {x : ℝ}
    (hx : M 0 0 + M 0 1 * x ≠ 0) :
    |deriv (mobiusEval M) x| = mobiusJacobian M x := by
  rw [(hasDerivAt_mobiusEval M hx).deriv, mobiusJacobian_def, abs_div, abs_sq]

/-- Matrix multiplication corresponds to composition of fractional linear branches:
`V_{M₁}(V_{M₂}(x)) = V_{M₁ * M₂}(x)`. -/
theorem mobiusEval_mul (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ) {x : ℝ}
    (hx₂ : M₂ 0 0 + M₂ 0 1 * x ≠ 0) :
    mobiusEval M₁ (mobiusEval M₂ x) = mobiusEval (M₁ * M₂) x := by
  simp only [mobiusEval_def, Matrix.mul_apply, Fin.sum_univ_two]
  set d₂ := M₂ 0 0 + M₂ 0 1 * x
  set n₂ := M₂ 1 0 + M₂ 1 1 * x
  have h1 : M₁ 0 0 + M₁ 0 1 * (n₂ / d₂) = (M₁ 0 0 * d₂ + M₁ 0 1 * n₂) / d₂ := by
    rw [mul_div_assoc', add_div' _ _ _ hx₂]
  have h2 : M₁ 1 0 + M₁ 1 1 * (n₂ / d₂) = (M₁ 1 0 * d₂ + M₁ 1 1 * n₂) / d₂ := by
    rw [mul_div_assoc', add_div' _ _ _ hx₂]
  rw [h2, h1, div_div_div_cancel_right₀ hx₂]
  congr 1 <;> dsimp only [n₂, d₂] <;> ring

/-- Chain rule for Jacobians under matrix multiplication:
`ω_{M₁ * M₂}(x) = ω_{M₁}(V_{M₂}(x)) * ω_{M₂}(x)`. -/
theorem mobiusJacobian_mul (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ) {x : ℝ}
    (hx₂ : M₂ 0 0 + M₂ 0 1 * x ≠ 0) :
    mobiusJacobian (M₁ * M₂) x =
      mobiusJacobian M₁ (mobiusEval M₂ x) * mobiusJacobian M₂ x := by
  simp only [mobiusJacobian_def, mobiusEval_def, Matrix.det_mul, abs_mul,
    Matrix.mul_apply, Fin.sum_univ_two]
  set d₂ := M₂ 0 0 + M₂ 0 1 * x
  set n₂ := M₂ 1 0 + M₂ 1 1 * x
  have hlin : (M₁ 0 0 * M₂ 0 0 + M₁ 0 1 * M₂ 1 0) +
      (M₁ 0 0 * M₂ 0 1 + M₁ 0 1 * M₂ 1 1) * x =
      M₁ 0 0 * d₂ + M₁ 0 1 * n₂ := by
    dsimp only [d₂, n₂]; ring
  have h1 : M₁ 0 0 + M₁ 0 1 * (n₂ / d₂) = (M₁ 0 0 * d₂ + M₁ 0 1 * n₂) / d₂ := by
    rw [mul_div_assoc', add_div' _ _ _ hx₂]
  rw [hlin, h1, div_pow, div_div_eq_mul_div, div_mul_div_comm]
  have hsq : d₂ ^ 2 ≠ 0 := pow_ne_zero 2 hx₂
  by_cases hzero : M₁ 0 0 * d₂ + M₁ 0 1 * n₂ = 0
  · simp [hzero]
  · have hzero_sq : (M₁ 0 0 * d₂ + M₁ 0 1 * n₂) ^ 2 ≠ 0 := pow_ne_zero 2 hzero
    refine (div_eq_div_iff hzero_sq (mul_ne_zero hzero_sq hsq)).mpr ?_
    ring

/-- Sign (`+` increasing, `-` decreasing) of a fractional linear branch. -/
inductive BranchSign : Type
  | pos : BranchSign
  | neg : BranchSign
  deriving DecidableEq, Repr

/-- A branch matrix `M` is increasing (`+`) when `det M > 0`. -/
def IsIncreasingBranch (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  0 < M.det

@[simp]
theorem isIncreasingBranch_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    IsIncreasingBranch M ↔ 0 < M.det := Iff.rfl

/-- A branch matrix `M` is decreasing (`-`) when `det M < 0`. -/
def IsDecreasingBranch (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  M.det < 0

@[simp]
theorem isDecreasingBranch_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    IsDecreasingBranch M ↔ M.det < 0 := Iff.rfl

/-- A branch matrix `M` has sign `ε ∈ {+, -}`. -/
def HasBranchSign (M : Matrix (Fin 2) (Fin 2) ℝ) : BranchSign → Prop
  | .pos => IsIncreasingBranch M
  | .neg => IsDecreasingBranch M

@[simp]
theorem hasBranchSign_pos (M : Matrix (Fin 2) (Fin 2) ℝ) :
    HasBranchSign M .pos ↔ 0 < M.det := Iff.rfl

@[simp]
theorem hasBranchSign_neg (M : Matrix (Fin 2) (Fin 2) ℝ) :
    HasBranchSign M .neg ↔ M.det < 0 := Iff.rfl

/-- A three-branch map has type `(ε₁, ε₂, ε₃)` when its three branches have those signs. -/
def HasThreeBranchSigns (M₁ M₂ M₃ : Matrix (Fin 2) (Fin 2) ℝ)
    (ε₁ ε₂ ε₃ : BranchSign) : Prop :=
  HasBranchSign M₁ ε₁ ∧ HasBranchSign M₂ ε₂ ∧ HasBranchSign M₃ ε₃

/-- Perron-Frobenius fixed-point equation for a two-branch map on `S`:
`h(V₁ x) * ω₁(x) + h(V₂ x) * ω₂(x) = h(x)` for all `x ∈ S`. -/
def IsInvariantDensityTwo (V₁ V₂ ω₁ ω₂ h : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ x ∈ S, h (V₁ x) * ω₁ x + h (V₂ x) * ω₂ x = h x

/-- Perron-Frobenius fixed-point equation for a three-branch map on `S`:
`g(V₁ x) * ω₁(x) + g(V₂ x) * ω₂(x) + g(V₃ x) * ω₃(x) = g(x)` for all `x ∈ S`. -/
def IsInvariantDensityThree (V₁ V₂ V₃ ω₁ ω₂ ω₃ g : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ x ∈ S, g (V₁ x) * ω₁ x + g (V₂ x) * ω₂ x + g (V₃ x) * ω₃ x = g x

/-- Matrix-encoded Perron-Frobenius invariance for a two-branch fractional linear map. -/
def IsInvariantDensityTwoM (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ) (h : ℝ → ℝ) (S : Set ℝ) : Prop :=
  IsInvariantDensityTwo (mobiusEval M₁) (mobiusEval M₂)
    (mobiusJacobian M₁) (mobiusJacobian M₂) h S

/-- Matrix-encoded Perron-Frobenius invariance for a three-branch fractional linear map. -/
def IsInvariantDensityThreeM (M₁ M₂ M₃ : Matrix (Fin 2) (Fin 2) ℝ)
    (g : ℝ → ℝ) (S : Set ℝ) : Prop :=
  IsInvariantDensityThree (mobiusEval M₁) (mobiusEval M₂) (mobiusEval M₃)
    (mobiusJacobian M₁) (mobiusJacobian M₂) (mobiusJacobian M₃) g S

/-- Integral density `h(x) = ∫_{B*} dy / (1 + x * y)^2` associated to a dual interval
`B* = [u, v]`. -/
noncomputable def dualIntervalDensity (u v x : ℝ) : ℝ :=
  ∫ y in u..v, 1 / (1 + x * y) ^ 2

/-- Explicit closed form `∫_u^v dy / (1 + x * y)^2 = (v - u) / ((1 + u * x) * (1 + v * x))`
when `1 + x * y ≠ 0` on `[[u, v]]`. -/
theorem dualIntervalDensity_eq {u v x : ℝ}
    (hnonneg : ∀ y ∈ Set.uIcc u v, 1 + x * y ≠ 0) :
    dualIntervalDensity u v x = (v - u) / ((1 + u * x) * (1 + v * x)) := by
  have hderiv : ∀ y ∈ Set.uIcc u v,
      HasDerivAt (fun t ↦ t / (1 + x * t)) (1 / (1 + x * y) ^ 2) y := by
    intro y hy
    have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 y := hasDerivAt_id y
    have h2 : HasDerivAt (fun t ↦ 1 + x * t) x y := by
      simpa using (hasDerivAt_id y).const_mul x |>.const_add 1
    convert h1.div h2 (hnonneg y hy) using 1
    ring
  have hint : IntervalIntegrable (fun y ↦ 1 / (1 + x * y) ^ 2) MeasureTheory.volume u v := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.div ?_ (fun y hy ↦ pow_ne_zero 2 (hnonneg y hy))
    fun_prop
  rw [dualIntervalDensity, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hu : 1 + u * x ≠ 0 := by simpa [mul_comm] using hnonneg u Set.left_mem_uIcc
  have hv : 1 + v * x ≠ 0 := by simpa [mul_comm] using hnonneg v Set.right_mem_uIcc
  have hu' : 1 + x * u ≠ 0 := hnonneg u Set.left_mem_uIcc
  have hv' : 1 + x * v ≠ 0 := hnonneg v Set.right_mem_uIcc
  rw [div_sub_div _ _ hv' hu']
  refine (div_eq_div_iff (mul_ne_zero hv' hu') (mul_ne_zero hu hv)).mpr ?_
  ring

/-- Fundamental partial-fraction identity relating a two-pole density under a Möbius branch `V_M`
to the action of the dual branch `V_M*` on the poles `u, v`:
`((1 + u * V_M(x)) * (1 + v * V_M(x)))⁻¹ * (det M / (a + b * x)^2) =
  (u - v)⁻¹ * (V_M*(u) / (1 + V_M*(u) * x) - V_M*(v) / (1 + V_M*(v) * x))`. -/
theorem mobius_dual_partial_fraction (M : Matrix (Fin 2) (Fin 2) ℝ) {u v x : ℝ}
    (huv : u ≠ v)
    (hx : M 0 0 + M 0 1 * x ≠ 0)
    (hu_dual : M 0 0 + M 1 0 * u ≠ 0)
    (hv_dual : M 0 0 + M 1 0 * v ≠ 0)
    (hu_pole : 1 + dualEval M u * x ≠ 0)
    (hv_pole : 1 + dualEval M v * x ≠ 0) :
    (1 / ((1 + u * mobiusEval M x) * (1 + v * mobiusEval M x))) *
        (M.det / (M 0 0 + M 0 1 * x) ^ 2) =
      (1 / (u - v)) *
        (dualEval M u / (1 + dualEval M u * x) - dualEval M v / (1 + dualEval M v * x)) := by
  simp only [mobiusEval_def, dualEval_def, Matrix.det_fin_two] at hu_pole hv_pole ⊢
  set d := M 0 0 + M 0 1 * x
  set n := M 1 0 + M 1 1 * x
  set du := M 0 0 + M 1 0 * u
  set dv := M 0 0 + M 1 0 * v
  set nu := M 0 1 + M 1 1 * u
  set nv := M 0 1 + M 1 1 * v
  have huv' : u - v ≠ 0 := sub_ne_zero.mpr huv
  have h1u : d + u * n = du + nu * x := by dsimp only [d, n, du, nu]; ring
  have h1v : d + v * n = dv + nv * x := by dsimp only [d, n, dv, nv]; ring
  have h1u_ne : d + u * n ≠ 0 := by
    rw [h1u]
    intro h0
    apply hu_pole
    rw [div_mul_eq_mul_div, add_div' _ _ _ hu_dual, one_mul, h0, zero_div]
  have h1v_ne : d + v * n ≠ 0 := by
    rw [h1v]
    intro h0
    apply hv_pole
    rw [div_mul_eq_mul_div, add_div' _ _ _ hv_dual, one_mul, h0, zero_div]
  have hpu : 1 + u * (n / d) = (d + u * n) / d := by
    rw [mul_div_assoc', add_div' _ _ _ hx, one_mul]
  have hpv : 1 + v * (n / d) = (d + v * n) / d := by
    rw [mul_div_assoc', add_div' _ _ _ hx, one_mul]
  have hru : (nu / du) / (1 + (nu / du) * x) = nu / (d + u * n) := by
    rw [div_mul_eq_mul_div, add_div' _ _ _ hu_dual, one_mul,
      div_div_div_cancel_right₀ hu_dual, ← h1u]
  have hrv : (nv / dv) / (1 + (nv / dv) * x) = nv / (d + v * n) := by
    rw [div_mul_eq_mul_div, add_div' _ _ _ hv_dual, one_mul,
      div_div_div_cancel_right₀ hv_dual, ← h1v]
  have hsq : d ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have hden_cancel : ((d + u * n) / d * ((d + v * n) / d)) * d ^ 2 =
      (d + u * n) * (d + v * n) := by
    rw [div_mul_div_comm, ← sq, div_mul_cancel₀ _ hsq]
  rw [hpu, hpv, hru, hrv, div_mul_div_comm, one_mul, hden_cancel,
    div_sub_div _ _ h1u_ne h1v_ne, one_div_mul_eq_div, div_div]
  refine (div_eq_div_iff (mul_ne_zero h1u_ne h1v_ne)
    (mul_ne_zero (mul_ne_zero h1u_ne h1v_ne) huv')).mpr ?_
  calc
    (M 0 0 * M 1 1 - M 0 1 * M 1 0) * (((d + u * n) * (d + v * n)) * (u - v))
        = ((d + u * n) * (d + v * n)) *
            ((u - v) * (M 0 0 * M 1 1 - M 0 1 * M 1 0)) := by ring
    _ = ((d + u * n) * (d + v * n)) *
          (nu * (d + v * n) - (d + u * n) * nv) := by
        congr 1; dsimp only [d, n, nu, nv]; ring
    _ = (nu * (d + v * n) - (d + u * n) * nv) *
          ((d + u * n) * (d + v * n)) := mul_comm _ _

/-- Single-pole transformation law when `ξ` is a fixed point of the dual branch `V_M*`:
`(1 + ξ * V_M(x))⁻² * ω_M(x) = (|det M| / (M 0 0 + M 1 0 * ξ)^2) * (1 + ξ * x)⁻²`. -/
theorem mobius_dual_single_pole (M : Matrix (Fin 2) (Fin 2) ℝ) {ξ x : ℝ}
    (hx : M 0 0 + M 0 1 * x ≠ 0)
    (hξ_den : M 0 0 + M 1 0 * ξ ≠ 0)
    (hfix : dualEval M ξ = ξ)
    (hx_pole : 1 + ξ * x ≠ 0) :
    (1 / (1 + ξ * mobiusEval M x) ^ 2) * mobiusJacobian M x =
      (|M.det| / (M 0 0 + M 1 0 * ξ) ^ 2) * (1 / (1 + ξ * x) ^ 2) := by
  simp only [dualEval_def] at hfix
  have hlin_fix : M 0 1 + M 1 1 * ξ = ξ * (M 0 0 + M 1 0 * ξ) :=
    (div_eq_iff hξ_den).mp hfix
  have hnum_eq : M 0 0 + M 0 1 * x + ξ * (M 1 0 + M 1 1 * x) =
      (M 0 0 + M 1 0 * ξ) * (1 + ξ * x) := by
    calc
      M 0 0 + M 0 1 * x + ξ * (M 1 0 + M 1 1 * x)
          = (M 0 0 + M 1 0 * ξ) + (M 0 1 + M 1 1 * ξ) * x := by ring
      _ = (M 0 0 + M 1 0 * ξ) + ξ * (M 0 0 + M 1 0 * ξ) * x := by rw [hlin_fix]
      _ = (M 0 0 + M 1 0 * ξ) * (1 + ξ * x) := by ring
  have hden : 1 + ξ * mobiusEval M x =
      ((M 0 0 + M 1 0 * ξ) * (1 + ξ * x)) / (M 0 0 + M 0 1 * x) := by
    simp only [mobiusEval_def]
    rw [mul_div_assoc', add_div' _ _ _ hx, one_mul, hnum_eq]
  rw [hden, mobiusJacobian_def, div_pow, one_div_div, div_mul_div_comm, div_mul_div_comm]
  have hsq : (M 0 0 + M 0 1 * x) ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have hden_sq : ((M 0 0 + M 1 0 * ξ) * (1 + ξ * x)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero hξ_den hx_pole)
  have hrhs_sq : (M 0 0 + M 1 0 * ξ) ^ 2 * (1 + ξ * x) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hξ_den) (pow_ne_zero 2 hx_pole)
  refine (div_eq_div_iff (mul_ne_zero hden_sq hsq) hrhs_sq).mpr ?_
  ring

/-- A three-branch map possesses a natural dual on `[0, 1]` when a self-adjoint fractional linear
map `ψ(t) = (B + D * t) / (A + B * t)` conjugates each branch `V_k` to `V_k*` on `[0, 1]`. -/
def IsNaturalDualThree (M₁ M₂ M₃ : Matrix (Fin 2) (Fin 2) ℝ) (A B D : ℝ) : Prop :=
  let ψ : ℝ → ℝ := fun t ↦ (B + D * t) / (A + B * t)
  (∀ t ∈ Set.Icc (0 : ℝ) 1, A + B * t ≠ 0) ∧
  (∀ x ∈ Set.Icc (0 : ℝ) 1,
    ψ (mobiusEval M₁ x) = dualEval M₁ (ψ x) ∧
    ψ (mobiusEval M₂ x) = dualEval M₂ (ψ x) ∧
    ψ (mobiusEval M₃ x) = dualEval M₃ (ψ x))

/-- Invariance of the single-pole density `g(x) = 1 / (1 + ξ * x)^2` whenever `ξ` is a common
fixed point of all three dual branches and the normalized weights sum to `1`. -/
theorem naturalDualThree_single_pole_invariant
    (M₁ M₂ M₃ : Matrix (Fin 2) (Fin 2) ℝ) {ξ : ℝ} {S : Set ℝ}
    (hfix₁ : dualEval M₁ ξ = ξ) (hfix₂ : dualEval M₂ ξ = ξ) (hfix₃ : dualEval M₃ ξ = ξ)
    (hden₁ : M₁ 0 0 + M₁ 1 0 * ξ ≠ 0) (hden₂ : M₂ 0 0 + M₂ 1 0 * ξ ≠ 0)
    (hden₃ : M₃ 0 0 + M₃ 1 0 * ξ ≠ 0)
    (hsum : |M₁.det| / (M₁ 0 0 + M₁ 1 0 * ξ) ^ 2 +
      |M₂.det| / (M₂ 0 0 + M₂ 1 0 * ξ) ^ 2 +
      |M₃.det| / (M₃ 0 0 + M₃ 1 0 * ξ) ^ 2 = 1)
    (hx_all : ∀ x ∈ S,
      M₁ 0 0 + M₁ 0 1 * x ≠ 0 ∧
      M₂ 0 0 + M₂ 0 1 * x ≠ 0 ∧
      M₃ 0 0 + M₃ 0 1 * x ≠ 0 ∧
      1 + ξ * x ≠ 0) :
    IsInvariantDensityThreeM M₁ M₂ M₃ (fun x ↦ 1 / (1 + ξ * x) ^ 2) S := by
  intro x hx
  rcases hx_all x hx with ⟨hx₁, hx₂, hx₃, hxξ⟩
  rw [mobius_dual_single_pole M₁ hx₁ hden₁ hfix₁ hxξ,
    mobius_dual_single_pole M₂ hx₂ hden₂ hfix₂ hxξ,
    mobius_dual_single_pole M₃ hx₃ hden₃ hfix₃ hxξ]
  have hfac :
      (|M₁.det| / (M₁ 0 0 + M₁ 1 0 * ξ) ^ 2) * (1 / (1 + ξ * x) ^ 2) +
        (|M₂.det| / (M₂ 0 0 + M₂ 1 0 * ξ) ^ 2) * (1 / (1 + ξ * x) ^ 2) +
        (|M₃.det| / (M₃ 0 0 + M₃ 1 0 * ξ) ^ 2) * (1 / (1 + ξ * x) ^ 2) =
      (|M₁.det| / (M₁ 0 0 + M₁ 1 0 * ξ) ^ 2 +
        |M₂.det| / (M₂ 0 0 + M₂ 1 0 * ξ) ^ 2 +
        |M₃.det| / (M₃ 0 0 + M₃ 1 0 * ξ) ^ 2) * (1 / (1 + ξ * x) ^ 2) := by ring
  rw [hfac, hsum, one_mul]

/-- A three-branch map of type `(-, +, +)` has an exceptional dual configuration with endpoints
`(u, v)` (`u ≠ v`) when `V₂*(u) = u`, `V₂*(v) = V₁*(v)`, `V₁*(u) = V₃*(u)`, and `V₃*(v) = v`. -/
def IsExceptionalDualThree (M₁ M₂ M₃ : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ) : Prop :=
  u ≠ v ∧
  dualEval M₂ u = u ∧
  dualEval M₂ v = dualEval M₁ v ∧
  dualEval M₁ u = dualEval M₃ u ∧
  dualEval M₃ v = v

/-- Invariance of the two-pole density `g(x) = 1 / ((1 + v * x) * (1 + u * x))` for any
three-branch system `(M₁, M₂, M₃)` of type `(-, +, +)` satisfying the exceptional dual
configuration with endpoints `(u, v)`. -/
theorem exceptionalDualThree_invariant
    (M₁ M₂ M₃ : Matrix (Fin 2) (Fin 2) ℝ) {u v : ℝ} {S : Set ℝ}
    (hsign : HasThreeBranchSigns M₁ M₂ M₃ .neg .pos .pos)
    (hexc : IsExceptionalDualThree M₁ M₂ M₃ u v)
    (hdual_den :
      M₁ 0 0 + M₁ 1 0 * u ≠ 0 ∧ M₁ 0 0 + M₁ 1 0 * v ≠ 0 ∧
      M₂ 0 0 + M₂ 1 0 * u ≠ 0 ∧ M₂ 0 0 + M₂ 1 0 * v ≠ 0 ∧
      M₃ 0 0 + M₃ 1 0 * u ≠ 0 ∧ M₃ 0 0 + M₃ 1 0 * v ≠ 0)
    (hx_all : ∀ x ∈ S,
      M₁ 0 0 + M₁ 0 1 * x ≠ 0 ∧
      M₂ 0 0 + M₂ 0 1 * x ≠ 0 ∧
      M₃ 0 0 + M₃ 0 1 * x ≠ 0 ∧
      1 + dualEval M₁ u * x ≠ 0 ∧
      1 + dualEval M₁ v * x ≠ 0 ∧
      1 + dualEval M₂ u * x ≠ 0 ∧
      1 + dualEval M₂ v * x ≠ 0 ∧
      1 + dualEval M₃ u * x ≠ 0 ∧
      1 + dualEval M₃ v * x ≠ 0 ∧
      1 + u * x ≠ 0 ∧
      1 + v * x ≠ 0) :
    IsInvariantDensityThreeM M₁ M₂ M₃ (fun x ↦ 1 / ((1 + v * x) * (1 + u * x))) S := by
  rcases hsign with ⟨hneg₁, hpos₂, hpos₃⟩
  rcases hexc with ⟨huv, hM₂u, hM₂v, hM₁u, hM₃v⟩
  rcases hdual_den with ⟨hd₁u, hd₁v, hd₂u, hd₂v, hd₃u, hd₃v⟩
  intro x hx
  rcases hx_all x hx with
    ⟨hx₁, hx₂, hx₃, hp₁u, hp₁v, hp₂u, hp₂v, hp₃u, hp₃v, hpu, hpv⟩
  have habs₁ : |M₁.det| = -M₁.det := abs_of_neg hneg₁
  have habs₂ : |M₂.det| = M₂.det := abs_of_pos hpos₂
  have habs₃ : |M₃.det| = M₃.det := abs_of_pos hpos₃
  have ht₁ : (1 / ((1 + v * mobiusEval M₁ x) * (1 + u * mobiusEval M₁ x))) *
      mobiusJacobian M₁ x =
      -(1 / (u - v)) *
        (dualEval M₁ u / (1 + dualEval M₁ u * x) - dualEval M₁ v / (1 + dualEval M₁ v * x)) := by
    rw [mobiusJacobian_def, habs₁]
    have hpf := mobius_dual_partial_fraction M₁ huv hx₁ hd₁u hd₁v hp₁u hp₁v
    have hcomm : (1 + v * mobiusEval M₁ x) * (1 + u * mobiusEval M₁ x) =
        (1 + u * mobiusEval M₁ x) * (1 + v * mobiusEval M₁ x) := by ring
    rw [hcomm]
    calc
      (1 / ((1 + u * mobiusEval M₁ x) * (1 + v * mobiusEval M₁ x))) *
          (-M₁.det / (M₁ 0 0 + M₁ 0 1 * x) ^ 2)
          = -((1 / ((1 + u * mobiusEval M₁ x) * (1 + v * mobiusEval M₁ x))) *
              (M₁.det / (M₁ 0 0 + M₁ 0 1 * x) ^ 2)) := by ring
      _ = -(1 / (u - v)) *
          (dualEval M₁ u / (1 + dualEval M₁ u * x) - dualEval M₁ v / (1 + dualEval M₁ v * x)) := by
          rw [hpf]; ring
  have ht₂ : (1 / ((1 + v * mobiusEval M₂ x) * (1 + u * mobiusEval M₂ x))) *
      mobiusJacobian M₂ x =
      (1 / (u - v)) *
        (dualEval M₂ u / (1 + dualEval M₂ u * x) - dualEval M₂ v / (1 + dualEval M₂ v * x)) := by
    rw [mobiusJacobian_def, habs₂]
    have hpf := mobius_dual_partial_fraction M₂ huv hx₂ hd₂u hd₂v hp₂u hp₂v
    have hcomm : (1 + v * mobiusEval M₂ x) * (1 + u * mobiusEval M₂ x) =
        (1 + u * mobiusEval M₂ x) * (1 + v * mobiusEval M₂ x) := by ring
    rw [hcomm, hpf]
  have ht₃ : (1 / ((1 + v * mobiusEval M₃ x) * (1 + u * mobiusEval M₃ x))) *
      mobiusJacobian M₃ x =
      (1 / (u - v)) *
        (dualEval M₃ u / (1 + dualEval M₃ u * x) - dualEval M₃ v / (1 + dualEval M₃ v * x)) := by
    rw [mobiusJacobian_def, habs₃]
    have hpf := mobius_dual_partial_fraction M₃ huv hx₃ hd₃u hd₃v hp₃u hp₃v
    have hcomm : (1 + v * mobiusEval M₃ x) * (1 + u * mobiusEval M₃ x) =
        (1 + u * mobiusEval M₃ x) * (1 + v * mobiusEval M₃ x) := by ring
    rw [hcomm, hpf]
  rw [ht₁, ht₂, ht₃, hM₂u, hM₂v, hM₁u, hM₃v]
  have huv' : u - v ≠ 0 := sub_ne_zero.mpr huv
  have htel :
      -(1 / (u - v)) * (dualEval M₃ u / (1 + dualEval M₃ u * x) -
          dualEval M₁ v / (1 + dualEval M₁ v * x)) +
        (1 / (u - v)) * (u / (1 + u * x) - dualEval M₁ v / (1 + dualEval M₁ v * x)) +
        (1 / (u - v)) * (dualEval M₃ u / (1 + dualEval M₃ u * x) - v / (1 + v * x)) =
      (1 / (u - v)) * (u / (1 + u * x) - v / (1 + v * x)) := by ring
  dsimp only
  rw [htel, div_sub_div _ _ hpu hpv, one_div_mul_eq_div, div_div]
  refine (div_eq_div_iff (mul_ne_zero (mul_ne_zero hpu hpv) huv') (mul_ne_zero hpv hpu)).mpr ?_
  ring

/-- **Lemma 1** (`arXiv:2311.14978`, Section 0, lines 59-70): If `h` is an invariant density for a
two-branch map with inverse branches `V_α, V_β` and Jacobians `ω_α, ω_β`, and `g` satisfies
`h(x) = g(x) + g(V_α x) * ω_α(x)`, then `g` is an invariant density for the 1-step extension with
three branches `V_β`, `V_{αα} = V_α ∘ V_α`, and `V_{αβ} = V_α ∘ V_β`. -/
theorem lemma1_jump_invariance
    {V_α V_β ω_α ω_β h g : ℝ → ℝ} {S : Set ℝ}
    (h_inv : IsInvariantDensityTwo V_α V_β ω_α ω_β h S)
    (h_rel : ∀ x, h x = g x + g (V_α x) * ω_α x) :
    IsInvariantDensityThree
      V_β (V_α ∘ V_α) (V_α ∘ V_β)
      ω_β (fun x ↦ ω_α (V_α x) * ω_α x) (fun x ↦ ω_α (V_β x) * ω_β x)
      g S := by
  intro x hx
  have h1 : h (V_α x) * ω_α x =
      g (V_α x) * ω_α x + g (V_α (V_α x)) * (ω_α (V_α x) * ω_α x) := by
    rw [h_rel (V_α x)]
    ring
  have h2 : h (V_β x) * ω_β x =
      g (V_β x) * ω_β x + g (V_α (V_β x)) * (ω_α (V_β x) * ω_β x) := by
    rw [h_rel (V_β x)]
    ring
  have hsum := h_inv x hx
  rw [h1, h2, h_rel x] at hsum
  dsimp only [Function.comp_apply]
  linarith

/-- Converse direction of **Lemma 1** (lines 59-61): if `g` is an invariant density for the
1-step extension `(V_β, V_{αα}, V_{αβ})`, then `h(x) := g(x) + g(V_α x) * ω_α(x)` is an invariant
density for the two-branch map `(V_α, V_β)`. -/
theorem lemma1_jump_converse
    {V_α V_β ω_α ω_β h g : ℝ → ℝ} {S : Set ℝ}
    (g_inv : IsInvariantDensityThree
      V_β (V_α ∘ V_α) (V_α ∘ V_β)
      ω_β (fun x ↦ ω_α (V_α x) * ω_α x) (fun x ↦ ω_α (V_β x) * ω_β x)
      g S)
    (h_rel : ∀ x, h x = g x + g (V_α x) * ω_α x) :
    IsInvariantDensityTwo V_α V_β ω_α ω_β h S := by
  intro x hx
  have hg := g_inv x hx
  dsimp only [Function.comp_apply] at hg
  rw [h_rel (V_α x), h_rel (V_β x), h_rel x]
  linarith

/-- **Remark 1** (`arXiv:2311.14978`, Section 0, lines 71-73): Symmetrical jump relation when
keeping `V_l` and jumping over `V_β` (`h(x) = g(x) + g(V_β x) * ω_β(x)`), yielding branches
`V_l`, `V_{βl} = V_β ∘ V_l`, and `V_{ββ} = V_β ∘ V_β`. -/
theorem lemma1_jump_swapped
    {V_l V_β ω_l ω_β h g : ℝ → ℝ} {S : Set ℝ}
    (h_inv : IsInvariantDensityTwo V_l V_β ω_l ω_β h S)
    (h_rel : ∀ x, h x = g x + g (V_β x) * ω_β x) :
    IsInvariantDensityThree
      V_l (V_β ∘ V_l) (V_β ∘ V_β)
      ω_l (fun x ↦ ω_β (V_l x) * ω_l x) (fun x ↦ ω_β (V_β x) * ω_β x)
      g S := by
  have h_inv' : IsInvariantDensityTwo V_β V_l ω_β ω_l h S := by
    intro x hx
    linarith [h_inv x hx]
  have h_jump := lemma1_jump_invariance h_inv' h_rel
  intro x hx
  linarith [h_jump x hx]

/-- Section 0 branch-matching identity for case `(+, +, +)` (line 81):
with `V_l(x) = l*x / (1 + (2l - 1)*x)` and `V_b(x) = 1 / (2 - x)`, the 1-step extension branches
`V_b(V_l(x))` and `V_b(V_b(x))` coincide with the three-branch family at `μ = l` and `ν = 1`. -/
theorem sec0_oneStep_branches_ppp {l x : ℝ}
    (hx₁ : 1 + (2 * l - 1) * x ≠ 0)
    (hx₃ : 2 - x ≠ 0) :
    let V_l : ℝ → ℝ := fun t ↦ l * t / (1 + (2 * l - 1) * t)
    let V_b : ℝ → ℝ := fun t ↦ 1 / (2 - t)
    V_b (V_l x) = (1 + (2 * l - 1) * x) / (2 + (3 * l - 2) * x) ∧
    V_b (V_b x) = (2 + (1 - 2) * x) / (3 + (1 - 3) * x) := by
  dsimp only
  constructor
  · have hsub : 2 - l * x / (1 + (2 * l - 1) * x) =
        (2 + (3 * l - 2) * x) / (1 + (2 * l - 1) * x) := by
      rw [sub_div' hx₁]
      congr 1
      ring
    rw [hsub, one_div_div]
  · have hsub : 2 - 1 / (2 - x) = (3 - 2 * x) / (2 - x) := by
      rw [sub_div' hx₃]
      congr 1
      ring
    rw [hsub, one_div_div]
    congr 1 <;> ring

/-- Section 0 branch-matching identity for case `(+, -, -)` (line 82):
with `V_a(x) = x / (1 + x)` and `V_v(x) = (1 + (v - 1)*x) / (1 + (2v - 1)*x)`, the 1-step
extension branches `V_a(V_a(x))` and `V_a(V_v(x))` match the three-branch family at `l = 1`
and `μ = v`. -/
theorem sec0_oneStep_branches_pmm {v x : ℝ}
    (hx₁ : 1 + x ≠ 0)
    (hx₃ : 1 + (2 * v - 1) * x ≠ 0) :
    let V_a : ℝ → ℝ := fun t ↦ t / (1 + t)
    let V_v : ℝ → ℝ := fun t ↦ (1 + (v - 1) * t) / (1 + (2 * v - 1) * t)
    V_a (V_a x) = 1 * x / (1 + (3 * 1 - 1) * x) ∧
    V_a (V_v x) = (1 + (v - 1) * x) / (2 + (3 * v - 2) * x) := by
  dsimp only
  constructor
  · have hadd : 1 + x / (1 + x) = (1 + 2 * x) / (1 + x) := by
      rw [add_div' _ _ _ hx₁]
      congr 1
      ring
    rw [hadd, div_div_div_cancel_right₀ hx₁]
    congr 1 <;> ring
  · have hadd : 1 + (1 + (v - 1) * x) / (1 + (2 * v - 1) * x) =
        (2 + (3 * v - 2) * x) / (1 + (2 * v - 1) * x) := by
      rw [add_div' _ _ _ hx₃]
      congr 1
      ring
    rw [hadd, div_div_div_cancel_right₀ hx₃]

/-- Section 0 branch-matching identity for case `(-, +, +)` (line 83):
with `V_a(x) = (1 - x) / (2 - x)` and `V_v(x) = (1 + (v - 1)*x) / (2 + (v - 2)*x)`, the 1-step
extension branches `V_a(V_v(x))` and `V_a(V_a(x))` match the three-branch family at `l = v`
and `μ = 1`. -/
theorem sec0_oneStep_branches_mpp {v x : ℝ}
    (hx₁ : 2 - x ≠ 0)
    (hx₃ : 2 + (v - 2) * x ≠ 0) :
    let V_a : ℝ → ℝ := fun t ↦ (1 - t) / (2 - t)
    let V_v : ℝ → ℝ := fun t ↦ (1 + (v - 1) * t) / (2 + (v - 2) * t)
    V_a (V_v x) = (1 - x) / (3 + (v - 3) * x) ∧
    V_a (V_a x) = (1 + (1 - 1) * x) / (3 + (2 * 1 - 3) * x) := by
  dsimp only
  constructor
  · have hnum : 1 - (1 + (v - 1) * x) / (2 + (v - 2) * x) =
        (1 - x) / (2 + (v - 2) * x) := by
      rw [sub_div' hx₃]
      congr 1
      ring
    have hden : 2 - (1 + (v - 1) * x) / (2 + (v - 2) * x) =
        (3 + (v - 3) * x) / (2 + (v - 2) * x) := by
      rw [sub_div' hx₃]
      congr 1
      ring
    rw [hnum, hden, div_div_div_cancel_right₀ hx₃]
  · have hnum : 1 - (1 - x) / (2 - x) = 1 / (2 - x) := by
      rw [sub_div' hx₁]
      congr 1
      ring
    have hden : 2 - (1 - x) / (2 - x) = (3 - x) / (2 - x) := by
      rw [sub_div' hx₁]
      congr 1
      ring
    rw [hnum, hden, div_div_div_cancel_right₀ hx₁]
    congr 1 <;> ring

end Papers.arxiv_2311_14978
