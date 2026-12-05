module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: J. S. C. Prentice,
"Error propagation in an explicit and an implicit numerical method for Volterra
integro-differential equations", arXiv:2307.12196v1, https://arxiv.org/abs/2307.12196v1.
Original paper copyright (c) 2023 J. S. C. Prentice, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Explicit and Implicit Discretizations and Local Errors for Volterra IDEs

This module formalizes the continuous problem, uniform grid discretization, explicit and implicit
Euler-trapezium time-stepping operators, Banach fixed-point well-posedness of the implicit scheme,
global and local truncation errors, and quantitative $C^2$ local error bounds for first-order
scalar Volterra integro-differential equations of the form
$$y'(x) = f(x, y(x)) + \int_{x_0}^x K(x, y(t), t)\,dt, \qquad x \in [x_0, x_f].$$

## Main declarations

* **Continuous Volterra IDE solution predicate**:
  `IsVolterraIDESolutionOn` and its projection, restriction, and `HasDerivAt`
  constructor helpers.
* **Uniform grid and trapezoidal quadrature bridge**:
  `Papers.arxiv_2307_12196.volterraNode`, `Papers.arxiv_2307_12196.volterraTrapeziumSum`,
  `Papers.arxiv_2307_12196.volterraNode_eq_trapezoidalNode`,
  `Papers.arxiv_2307_12196.trapezoidalNode_volterraNode`, and
  `Papers.arxiv_2307_12196.half_mul_volterraTrapeziumSum_eq_compositeTrapezoidal`.
* **Explicit and implicit Volterra discretizations**:
  `Papers.arxiv_2307_12196.explicitVolterraStep`, `Papers.arxiv_2307_12196.IsExplicitVolterraSeq`,
  `Papers.arxiv_2307_12196.explicitVolterraSeq`, `Papers.arxiv_2307_12196.implicitVolterraStepRHS`,
  `Papers.arxiv_2307_12196.IsImplicitVolterraSeq`, and Banach fixed-point existence and uniqueness
  `Papers.arxiv_2307_12196.existsUnique_isImplicitVolterraSeq`.
* **Global error, local error, defect decomposition, and $C^2$ local error bounds**:
  `Papers.arxiv_2307_12196.volterraExactSeq`, `Papers.arxiv_2307_12196.volterraGlobalError`,
  `Papers.arxiv_2307_12196.explicitLocalError`, `Papers.arxiv_2307_12196.implicitLocalError`,
  `Papers.arxiv_2307_12196.volterraGlobalError_succ_sub_explicitLocalError`,
  `Papers.arxiv_2307_12196.volterraGlobalError_succ_sub_implicitLocalError`,
  `Papers.arxiv_2307_12196.explicitDerivDefect`, `Papers.arxiv_2307_12196.explicitQuadDefect`,
  `Papers.arxiv_2307_12196.implicitDerivDefect`, `Papers.arxiv_2307_12196.implicitQuadDefect`,
  `Papers.arxiv_2307_12196.explicitLocalError_eq_add_defects`,
  `Papers.arxiv_2307_12196.implicitLocalError_eq_add_defects`,
  `Papers.arxiv_2307_12196.abs_explicitDerivDefect_le`,
  `Papers.arxiv_2307_12196.abs_implicitDerivDefect_le`,
  `abs_explicitQuadDefect_le`, `abs_implicitQuadDefect_le`,
  `abs_explicitLocalError_le`, `abs_implicitLocalError_le`,
  `Papers.arxiv_2307_12196.abs_explicitLocalError_le_mul_sq`, and
  `Papers.arxiv_2307_12196.abs_implicitLocalError_le_mul_sq`.

## Source correspondence

`arXiv:2307.12196v1` (`Volterra_IDE_general_error_prop.tex`):
* Section 1 (eq. (1), case $n = 1$) and Section 2 (standing smoothness/integrability on
  $[x_0, x_f]$): `Papers.arxiv_2307_12196.IsVolterraIDESolutionOn`.
* Section 2 (uniform grid $x_i = x_0 + i h$, explicit method eq. (2), implicit method
  eq. (3)): `Papers.arxiv_2307_12196.volterraNode`, `Papers.arxiv_2307_12196.volterraTrapeziumSum`,
  `Papers.arxiv_2307_12196.explicitVolterraStep`, `Papers.arxiv_2307_12196.IsExplicitVolterraSeq`,
  `Papers.arxiv_2307_12196.explicitVolterraSeq`, `Papers.arxiv_2307_12196.implicitVolterraStepRHS`,
  `Papers.arxiv_2307_12196.IsImplicitVolterraSeq`,
  `Papers.arxiv_2307_12196.existsUnique_isImplicitVolterraSeq`.
* Section 2 (global error $\Delta_{i+1}$ and local error $\varepsilon_{i+1} = \varepsilon_{i+1}^D +
  \varepsilon_{i+1}^Q$) and Section 8.1 (Appendix, local $O(h^2)$ consistency):
  `Papers.arxiv_2307_12196.volterraExactSeq`, `Papers.arxiv_2307_12196.volterraGlobalError`,
  `Papers.arxiv_2307_12196.explicitLocalError`, `Papers.arxiv_2307_12196.implicitLocalError`,
  `Papers.arxiv_2307_12196.explicitDerivDefect`, `Papers.arxiv_2307_12196.explicitQuadDefect`,
  `Papers.arxiv_2307_12196.implicitDerivDefect`, `Papers.arxiv_2307_12196.implicitQuadDefect`,
  `Papers.arxiv_2307_12196.explicitLocalError_eq_add_defects`,
  `Papers.arxiv_2307_12196.implicitLocalError_eq_add_defects`,
  `abs_explicitLocalError_le`, `abs_implicitLocalError_le`.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace Papers.arxiv_2307_12196

/-! ### 1. First-Order Volterra Integro-Differential Equation -/

section ContinuousProblem

/-- `IsVolterraIDESolutionOn f K x₀ x_f y` states that `y : ℝ → ℝ` is continuous on `[x₀, x_f]`,
the kernel integrand `t ↦ K x (y t) t` is interval-integrable on `x₀..x` for every
`x ∈ [x₀, x_f]`, and `y` has derivative within `[x₀, x_f]` equal to
`f x (y x) + ∫ t in x₀..x, K x (y t) t` at every `x ∈ [x₀, x_f]`. -/
def IsVolterraIDESolutionOn (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (x₀ x_f : ℝ) (y : ℝ → ℝ) : Prop :=
  ContinuousOn y (Set.Icc x₀ x_f) ∧
  (∀ x ∈ Set.Icc x₀ x_f,
    IntervalIntegrable (fun t ↦ K x (y t) t) MeasureTheory.volume x₀ x) ∧
  ∀ x ∈ Set.Icc x₀ x_f,
    HasDerivWithinAt y (f x (y x) + ∫ t in x₀..x, K x (y t) t) (Set.Icc x₀ x_f) x

/-- Definitional unfolding of `IsVolterraIDESolutionOn`. -/
theorem isVolterraIDESolutionOn_def (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (x₀ x_f : ℝ) (y : ℝ → ℝ) :
    IsVolterraIDESolutionOn f K x₀ x_f y ↔
      ContinuousOn y (Set.Icc x₀ x_f) ∧
      (∀ x ∈ Set.Icc x₀ x_f,
        IntervalIntegrable (fun t ↦ K x (y t) t) MeasureTheory.volume x₀ x) ∧
      ∀ x ∈ Set.Icc x₀ x_f,
        HasDerivWithinAt y (f x (y x) + ∫ t in x₀..x, K x (y t) t) (Set.Icc x₀ x_f) x :=
  Iff.rfl

@[simp, grind =]
theorem isVolterraIDESolutionOn_iff (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (x₀ x_f : ℝ) (y : ℝ → ℝ) :
    IsVolterraIDESolutionOn f K x₀ x_f y ↔
      ContinuousOn y (Set.Icc x₀ x_f) ∧
      (∀ x ∈ Set.Icc x₀ x_f,
        IntervalIntegrable (fun t ↦ K x (y t) t) MeasureTheory.volume x₀ x) ∧
      ∀ x ∈ Set.Icc x₀ x_f,
        HasDerivWithinAt y (f x (y x) + ∫ t in x₀..x, K x (y t) t) (Set.Icc x₀ x_f) x :=
  Iff.rfl

/-- Continuity on `[x₀, x_f]` of a solution satisfying `IsVolterraIDESolutionOn`. -/
theorem IsVolterraIDESolutionOn.continuousOn {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    {x₀ x_f : ℝ} {y : ℝ → ℝ} (hy : IsVolterraIDESolutionOn f K x₀ x_f y) :
    ContinuousOn y (Set.Icc x₀ x_f) :=
  hy.1

/-- Kernel interval-integrability on `x₀..x` for `x ∈ [x₀, x_f]` from `IsVolterraIDESolutionOn`. -/
theorem IsVolterraIDESolutionOn.intervalIntegrable {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    {x₀ x_f : ℝ} {y : ℝ → ℝ} (hy : IsVolterraIDESolutionOn f K x₀ x_f y)
    {x : ℝ} (hx : x ∈ Set.Icc x₀ x_f) :
    IntervalIntegrable (fun t ↦ K x (y t) t) MeasureTheory.volume x₀ x :=
  hy.2.1 x hx

/-- Derivative within `[x₀, x_f]` at `x ∈ [x₀, x_f]` from `IsVolterraIDESolutionOn`. -/
theorem IsVolterraIDESolutionOn.hasDerivWithinAt {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    {x₀ x_f : ℝ} {y : ℝ → ℝ} (hy : IsVolterraIDESolutionOn f K x₀ x_f y)
    {x : ℝ} (hx : x ∈ Set.Icc x₀ x_f) :
    HasDerivWithinAt y (f x (y x) + ∫ t in x₀..x, K x (y t) t) (Set.Icc x₀ x_f) x :=
  hy.2.2 x hx

/-- Restriction of a Volterra IDE solution from `[x₀, x_f]` to a subinterval `[x₀, x_f']` with
`x_f' ≤ x_f`. -/
theorem IsVolterraIDESolutionOn.mono {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    {x₀ x_f x_f' : ℝ} {y : ℝ → ℝ} (hy : IsVolterraIDESolutionOn f K x₀ x_f y)
    (hx_f : x_f' ≤ x_f) :
    IsVolterraIDESolutionOn f K x₀ x_f' y := by
  have hsub : Set.Icc x₀ x_f' ⊆ Set.Icc x₀ x_f := Set.Icc_subset_Icc_right hx_f
  exact ⟨hy.continuousOn.mono hsub, fun x hx ↦ hy.intervalIntegrable (hsub hx),
    fun x hx ↦ (hy.hasDerivWithinAt (hsub hx)).mono hsub⟩

/-- Constructor for `IsVolterraIDESolutionOn` from `ContinuousOn`, kernel integrability, and
two-sided `HasDerivAt` on `[x₀, x_f]`. -/
theorem IsVolterraIDESolutionOn.of_hasDerivAt {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    {x₀ x_f : ℝ} {y : ℝ → ℝ} (hcont : ContinuousOn y (Set.Icc x₀ x_f))
    (hint : ∀ x ∈ Set.Icc x₀ x_f,
      IntervalIntegrable (fun t ↦ K x (y t) t) MeasureTheory.volume x₀ x)
    (hderiv : ∀ x ∈ Set.Icc x₀ x_f,
      HasDerivAt y (f x (y x) + ∫ t in x₀..x, K x (y t) t) x) :
    IsVolterraIDESolutionOn f K x₀ x_f y :=
  ⟨hcont, hint, fun x hx ↦ (hderiv x hx).hasDerivWithinAt⟩

end ContinuousProblem

/-! ### 2. Uniform Grid Nodes and Quadrature Node Bridges -/

section UniformGrid

/-- The `i`-th uniform Volterra grid node `x₀ + i * h` with initial point `x₀` and stepsize `h`. -/
noncomputable def volterraNode (x₀ h : ℝ) (i : ℕ) : ℝ := x₀ + (i : ℝ) * h

/-- Definitional unfolding of `volterraNode`. -/
theorem volterraNode_def (x₀ h : ℝ) (i : ℕ) : volterraNode x₀ h i = x₀ + (i : ℝ) * h := rfl

@[simp, grind =]
theorem volterraNode_zero (x₀ h : ℝ) : volterraNode x₀ h 0 = x₀ := by simp [volterraNode]

/-- The first Volterra grid node equals `x₀ + h`. -/
theorem volterraNode_one (x₀ h : ℝ) : volterraNode x₀ h 1 = x₀ + h := by simp [volterraNode]

/-- Stepping from node `i` to node `i + 1` adds `h`. -/
theorem volterraNode_succ (x₀ h : ℝ) (i : ℕ) :
    volterraNode x₀ h (i + 1) = volterraNode x₀ h i + h := by
  simp only [volterraNode, Nat.cast_add, Nat.cast_one]; ring

@[simp, grind =]
theorem volterraNode_sub_x₀ (x₀ h : ℝ) (i : ℕ) :
    volterraNode x₀ h i - x₀ = (i : ℝ) * h := by simp [volterraNode]

@[simp, grind =]
theorem volterraNode_succ_sub (x₀ h : ℝ) (i : ℕ) :
    volterraNode x₀ h (i + 1) - volterraNode x₀ h i = h := by
  rw [volterraNode_succ, add_sub_cancel_left]

/-- Strict monotonicity of `volterraNode x₀ h` when `0 < h`. -/
theorem volterraNode_strictMono {x₀ h : ℝ} (hh : 0 < h) : StrictMono (volterraNode x₀ h) := by
  intro i j hij
  simp only [volterraNode]
  exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hh) x₀

/-- Monotonicity of `volterraNode x₀ h` when `0 ≤ h`. -/
theorem volterraNode_mono {x₀ h : ℝ} (hh : 0 ≤ h) : Monotone (volterraNode x₀ h) := by
  intro i j hij
  simp only [volterraNode]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hh) x₀

/-- Every grid node `volterraNode x₀ h i` with `i ≤ N` lies in `[x₀, x_f]` when `0 ≤ h` and
`volterraNode x₀ h N ≤ x_f`. -/
theorem volterraNode_mem_Icc {x₀ x_f h : ℝ} {i N : ℕ} (hh : 0 ≤ h) (hi : i ≤ N)
    (hN : volterraNode x₀ h N ≤ x_f) : volterraNode x₀ h i ∈ Set.Icc x₀ x_f := by
  refine ⟨?_, (volterraNode_mono hh hi).trans hN⟩
  simpa only [volterraNode_zero] using volterraNode_mono hh (Nat.zero_le i)

/-- `volterraNode` with step `intervalIntegral.trapezoidalStep x₀ b n` coincides with
`intervalIntegral.trapezoidalNode x₀ b n`. -/
theorem volterraNode_eq_trapezoidalNode (x₀ b : ℝ) (n k : ℕ) :
    volterraNode x₀ (intervalIntegral.trapezoidalStep x₀ b n) k =
      intervalIntegral.trapezoidalNode x₀ b n k := by
  rw [volterraNode_def, intervalIntegral.trapezoidalNode_def]

/-- The uniform composite trapezoidal step size on `[x₀, volterraNode x₀ h m]` with `m ≠ 0`
panels recovers `h`. -/
theorem trapezoidalStep_volterraNode (x₀ h : ℝ) {m : ℕ} (hm : m ≠ 0) :
    intervalIntegral.trapezoidalStep x₀ (volterraNode x₀ h m) m = h := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [intervalIntegral.trapezoidalStep_def, volterraNode_sub_x₀, mul_div_cancel_left₀ h hm']

/-- The `j`-th trapezoidal quadrature node on `[x₀, volterraNode x₀ h m]` with `m ≠ 0` panels
coincides with `volterraNode x₀ h j`. -/
theorem trapezoidalNode_volterraNode (x₀ h : ℝ) {m : ℕ} (hm : m ≠ 0) (j : ℕ) :
    intervalIntegral.trapezoidalNode x₀ (volterraNode x₀ h m) m j = volterraNode x₀ h j := by
  rw [intervalIntegral.trapezoidalNode_def, trapezoidalStep_volterraNode x₀ h hm, volterraNode_def]

end UniformGrid

/-! ### 3. Trapezoidal Kernel Quadrature Sum -/

section TrapeziumSum

/-- Unscaled trapezoidal kernel sum
`(∑ j ∈ Finset.range (m + 1), 2 * K x (w j) x_j) - K x (w 0) x₀ - K x (w m) x_m`
appearing with prefactor `h ^ 2 / 2` in the explicit (`m = i`, `x = x_i`) and implicit
(`m = i + 1`, `x = x_{i+1}`) Volterra IDE methods. -/
noncomputable def volterraTrapeziumSum (K : ℝ → ℝ → ℝ → ℝ) (x₀ h x : ℝ) (w : ℕ → ℝ) (m : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (m + 1), 2 * K x (w j) (volterraNode x₀ h j)) -
    K x (w 0) x₀ - K x (w m) (volterraNode x₀ h m)

/-- Definitional unfolding of `volterraTrapeziumSum`. -/
theorem volterraTrapeziumSum_def (K : ℝ → ℝ → ℝ → ℝ) (x₀ h x : ℝ) (w : ℕ → ℝ) (m : ℕ) :
    volterraTrapeziumSum K x₀ h x w m =
      (∑ j ∈ Finset.range (m + 1), 2 * K x (w j) (volterraNode x₀ h j)) -
        K x (w 0) x₀ - K x (w m) (volterraNode x₀ h m) := rfl

@[simp, grind =]
theorem volterraTrapeziumSum_zero (K : ℝ → ℝ → ℝ → ℝ) (x₀ h x : ℝ) (w : ℕ → ℝ) :
    volterraTrapeziumSum K x₀ h x w 0 = 0 := by
  simp only [volterraTrapeziumSum, zero_add, Finset.sum_range_one, volterraNode_zero]; ring

/-- Endpoint-and-interior decomposition of `volterraTrapeziumSum` for `m + 1` panels. -/
theorem volterraTrapeziumSum_succ (K : ℝ → ℝ → ℝ → ℝ) (x₀ h x : ℝ) (w : ℕ → ℝ) (m : ℕ) :
    volterraTrapeziumSum K x₀ h x w (m + 1) =
      K x (w 0) x₀ + (∑ j ∈ Finset.Ico 1 (m + 1), 2 * K x (w j) (volterraNode x₀ h j)) +
        K x (w (m + 1)) (volterraNode x₀ h (m + 1)) := by
  rw [volterraTrapeziumSum_def, Finset.sum_range_succ, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m), volterraNode_zero]; ring

/-- Evaluation of `volterraTrapeziumSum` for a single panel (`m = 1`). -/
theorem volterraTrapeziumSum_one (K : ℝ → ℝ → ℝ → ℝ) (x₀ h x : ℝ) (w : ℕ → ℝ) :
    volterraTrapeziumSum K x₀ h x w 1 = K x (w 0) x₀ + K x (w 1) (volterraNode x₀ h 1) := by
  simpa using volterraTrapeziumSum_succ K x₀ h x w 0

/-- Evaluation of `volterraTrapeziumSum` for two panels (`m = 2`). -/
theorem volterraTrapeziumSum_two (K : ℝ → ℝ → ℝ → ℝ) (x₀ h x : ℝ) (w : ℕ → ℝ) :
    volterraTrapeziumSum K x₀ h x w 2 =
      K x (w 0) x₀ + 2 * K x (w 1) (volterraNode x₀ h 1) + K x (w 2) (volterraNode x₀ h 2) := by
  rw [volterraTrapeziumSum_succ K x₀ h x w 1, Nat.Ico_succ_singleton, Finset.sum_singleton]

/-- `volterraTrapeziumSum K x₀ h x w m` depends on `w` only at indices `j ≤ m`. -/
theorem volterraTrapeziumSum_congr (K : ℝ → ℝ → ℝ → ℝ) (x₀ h x : ℝ)
    {w u : ℕ → ℝ} {m : ℕ} (hwu : ∀ j ≤ m, w j = u j) :
    volterraTrapeziumSum K x₀ h x w m = volterraTrapeziumSum K x₀ h x u m := by
  rw [volterraTrapeziumSum_def, volterraTrapeziumSum_def, hwu 0 (Nat.zero_le m), hwu m (le_refl m)]
  congr 2
  exact Finset.sum_congr rfl fun j hj ↦
    by rw [hwu j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

/-- Exact difference of two trapezoidal kernel sums at `m + 1` panels, decomposed into initial,
interior, and final node differences. -/
theorem volterraTrapeziumSum_sub_succ (K : ℝ → ℝ → ℝ → ℝ) (x₀ h x : ℝ) (w u : ℕ → ℝ) (m : ℕ) :
    volterraTrapeziumSum K x₀ h x w (m + 1) - volterraTrapeziumSum K x₀ h x u (m + 1) =
      (K x (w 0) x₀ - K x (u 0) x₀) +
        (∑ j ∈ Finset.Ico 1 (m + 1),
          2 * (K x (w j) (volterraNode x₀ h j) - K x (u j) (volterraNode x₀ h j))) +
        (K x (w (m + 1)) (volterraNode x₀ h (m + 1)) -
          K x (u (m + 1)) (volterraNode x₀ h (m + 1))) := by
  rw [volterraTrapeziumSum_succ, volterraTrapeziumSum_succ]
  have hsum : (∑ j ∈ Finset.Ico 1 (m + 1), 2 * K x (w j) (volterraNode x₀ h j)) -
      (∑ j ∈ Finset.Ico 1 (m + 1), 2 * K x (u j) (volterraNode x₀ h j)) =
      ∑ j ∈ Finset.Ico 1 (m + 1),
        2 * (K x (w j) (volterraNode x₀ h j) - K x (u j) (volterraNode x₀ h j)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Bridge between `(h / 2) * volterraTrapeziumSum` evaluated along an exact function `y` and
`intervalIntegral.compositeTrapezoidal` of `t ↦ K x (y t) t` on `[x₀, volterraNode x₀ h m]`
for `m ≠ 0`. -/
theorem half_mul_volterraTrapeziumSum_eq_compositeTrapezoidal
    (K : ℝ → ℝ → ℝ → ℝ) (y : ℝ → ℝ) (x₀ h x : ℝ) {m : ℕ} (hm : m ≠ 0) :
    (h / 2) * volterraTrapeziumSum K x₀ h x (fun j ↦ y (volterraNode x₀ h j)) m =
      intervalIntegral.compositeTrapezoidal (fun t ↦ K x (y t) t) x₀ (volterraNode x₀ h m) m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico _ _ _ hm,
    trapezoidalStep_volterraNode x₀ h hm, volterraTrapeziumSum_succ, volterraNode_zero]
  have hsum : ∑ j ∈ Finset.Ico 1 (k + 1),
      K x (y (intervalIntegral.trapezoidalNode x₀ (volterraNode x₀ h (k + 1)) (k + 1) j))
        (intervalIntegral.trapezoidalNode x₀ (volterraNode x₀ h (k + 1)) (k + 1) j) =
      (1 / 2 : ℝ) * ∑ j ∈ Finset.Ico 1 (k + 1),
        2 * K x (y (volterraNode x₀ h j)) (volterraNode x₀ h j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [trapezoidalNode_volterraNode x₀ h hm j]; ring
  rw [hsum]; ring

end TrapeziumSum

/-! ### 4. Explicit and Implicit Volterra IDE Discretizations -/

section Discretizations

/-- Single-step operator `M_E(w_i)` of the explicit Euler-trapezium method for first-order
Volterra integro-differential equations. -/
noncomputable def explicitVolterraStep (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (x₀ h : ℝ) (w : ℕ → ℝ) (i : ℕ) : ℝ :=
  w i + h * f (volterraNode x₀ h i) (w i) +
    (h ^ 2 / 2) * volterraTrapeziumSum K x₀ h (volterraNode x₀ h i) w i

/-- Definitional unfolding of `explicitVolterraStep`. -/
theorem explicitVolterraStep_def (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (x₀ h : ℝ) (w : ℕ → ℝ) (i : ℕ) :
    explicitVolterraStep f K x₀ h w i =
      w i + h * f (volterraNode x₀ h i) (w i) +
        (h ^ 2 / 2) * volterraTrapeziumSum K x₀ h (volterraNode x₀ h i) w i := rfl

@[simp, grind =]
theorem explicitVolterraStep_zero (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (x₀ h : ℝ) (w : ℕ → ℝ) :
    explicitVolterraStep f K x₀ h w 0 = w 0 + h * f x₀ (w 0) := by simp [explicitVolterraStep]

/-- Explicit step formula at `i = 1` (producing `w 2`). -/
theorem explicitVolterraStep_one (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (x₀ h : ℝ) (w : ℕ → ℝ) :
    explicitVolterraStep f K x₀ h w 1 =
      w 1 + h * f (volterraNode x₀ h 1) (w 1) +
        (h ^ 2 / 2) * (K (volterraNode x₀ h 1) (w 0) x₀ +
          K (volterraNode x₀ h 1) (w 1) (volterraNode x₀ h 1)) := by
  rw [explicitVolterraStep_def, volterraTrapeziumSum_one]

/-- Explicit step formula at `i = 2` (producing `w 3`). -/
theorem explicitVolterraStep_two (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (x₀ h : ℝ) (w : ℕ → ℝ) :
    explicitVolterraStep f K x₀ h w 2 =
      w 2 + h * f (volterraNode x₀ h 2) (w 2) +
        (h ^ 2 / 2) * (K (volterraNode x₀ h 2) (w 0) x₀ +
          2 * K (volterraNode x₀ h 2) (w 1) (volterraNode x₀ h 1) +
          K (volterraNode x₀ h 2) (w 2) (volterraNode x₀ h 2)) := by
  rw [explicitVolterraStep_def, volterraTrapeziumSum_two]

/-- `explicitVolterraStep f K x₀ h w i` depends on `w` only at indices `j ≤ i`. -/
theorem explicitVolterraStep_congr (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (x₀ h : ℝ) {w u : ℕ → ℝ} {i : ℕ} (hwu : ∀ j ≤ i, w j = u j) :
    explicitVolterraStep f K x₀ h w i = explicitVolterraStep f K x₀ h u i := by
  rw [explicitVolterraStep_def, explicitVolterraStep_def, hwu i (le_refl i),
    volterraTrapeziumSum_congr K x₀ h (volterraNode x₀ h i) hwu]

/-- Difference of two explicit Volterra step evaluations at index `i`. -/
theorem explicitVolterraStep_sub (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (x₀ h : ℝ) (w u : ℕ → ℝ) (i : ℕ) :
    explicitVolterraStep f K x₀ h w i - explicitVolterraStep f K x₀ h u i =
      (w i - u i) + h * (f (volterraNode x₀ h i) (w i) - f (volterraNode x₀ h i) (u i)) +
        (h ^ 2 / 2) * (volterraTrapeziumSum K x₀ h (volterraNode x₀ h i) w i -
          volterraTrapeziumSum K x₀ h (volterraNode x₀ h i) u i) := by
  rw [explicitVolterraStep_def, explicitVolterraStep_def]; ring

/-- Predicate asserting that `w : ℕ → ℝ` satisfies the explicit Volterra IDE recurrence
`w (i + 1) = explicitVolterraStep f K x₀ h w i` for all `i : ℕ`. -/
def IsExplicitVolterraSeq (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (x₀ h : ℝ) (w : ℕ → ℝ) : Prop :=
  ∀ i, w (i + 1) = explicitVolterraStep f K x₀ h w i

/-- Definitional unfolding of `IsExplicitVolterraSeq`. -/
theorem isExplicitVolterraSeq_def (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (x₀ h : ℝ) (w : ℕ → ℝ) :
    IsExplicitVolterraSeq f K x₀ h w ↔ ∀ i, w (i + 1) = explicitVolterraStep f K x₀ h w i :=
  Iff.rfl

@[simp, grind =]
theorem isExplicitVolterraSeq_iff (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (x₀ h : ℝ) (w : ℕ → ℝ) :
    IsExplicitVolterraSeq f K x₀ h w ↔ ∀ i, w (i + 1) = explicitVolterraStep f K x₀ h w i :=
  Iff.rfl

/-- Canonical sequence generated by the explicit Volterra IDE method starting from initial value
`w₀` at `x₀`. -/
noncomputable def explicitVolterraSeq (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (x₀ h w₀ : ℝ) : ℕ → ℝ
  | 0 => w₀
  | i + 1 =>
    let prev : ℕ → ℝ := fun j ↦ if _hj : j ≤ i then explicitVolterraSeq f K x₀ h w₀ j else 0
    explicitVolterraStep f K x₀ h prev i
termination_by n => n

@[simp, grind =]
theorem explicitVolterraSeq_zero (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (x₀ h w₀ : ℝ) :
    explicitVolterraSeq f K x₀ h w₀ 0 = w₀ := by rw [explicitVolterraSeq]

@[simp]
theorem explicitVolterraSeq_succ (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (x₀ h w₀ : ℝ) (i : ℕ) :
    explicitVolterraSeq f K x₀ h w₀ (i + 1) =
      explicitVolterraStep f K x₀ h (explicitVolterraSeq f K x₀ h w₀) i := by
  conv_lhs => rw [explicitVolterraSeq]
  exact explicitVolterraStep_congr f K x₀ h fun j hj ↦ by simp [hj]

/-- `explicitVolterraSeq f K x₀ h w₀` satisfies `IsExplicitVolterraSeq f K x₀ h`. -/
theorem isExplicitVolterraSeq_explicitVolterraSeq (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (x₀ h w₀ : ℝ) : IsExplicitVolterraSeq f K x₀ h (explicitVolterraSeq f K x₀ h w₀) :=
  explicitVolterraSeq_succ f K x₀ h w₀

/-- Uniqueness of the explicit Volterra IDE sequence: any sequence satisfying
`IsExplicitVolterraSeq f K x₀ h w` with `w 0 = w₀` equals `explicitVolterraSeq f K x₀ h w₀`. -/
theorem IsExplicitVolterraSeq.eq_explicitVolterraSeq {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    {x₀ h w₀ : ℝ} {w : ℕ → ℝ} (hw : IsExplicitVolterraSeq f K x₀ h w) (hw₀ : w 0 = w₀) :
    w = explicitVolterraSeq f K x₀ h w₀ := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | i
    · simpa using hw₀
    · rw [hw i, explicitVolterraSeq_succ]
      exact explicitVolterraStep_congr f K x₀ h fun j hj ↦ ih j (Nat.lt_succ_of_le hj)

/-- Right-hand side operator `M_I` of the implicit Euler-trapezium method for first-order
Volterra integro-differential equations at step `i` (coupling `w i` with history up to
`w (i + 1)`). -/
noncomputable def implicitVolterraStepRHS (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (x₀ h : ℝ) (w : ℕ → ℝ) (i : ℕ) : ℝ :=
  w i + h * f (volterraNode x₀ h (i + 1)) (w (i + 1)) +
    (h ^ 2 / 2) * volterraTrapeziumSum K x₀ h (volterraNode x₀ h (i + 1)) w (i + 1)

/-- Definitional unfolding of `implicitVolterraStepRHS`. -/
theorem implicitVolterraStepRHS_def (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (x₀ h : ℝ) (w : ℕ → ℝ) (i : ℕ) :
    implicitVolterraStepRHS f K x₀ h w i =
      w i + h * f (volterraNode x₀ h (i + 1)) (w (i + 1)) +
        (h ^ 2 / 2) * volterraTrapeziumSum K x₀ h (volterraNode x₀ h (i + 1)) w (i + 1) := rfl

/-- Implicit step right-hand side at `i = 0` (the equation for `w 1`). -/
theorem implicitVolterraStepRHS_zero (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (x₀ h : ℝ) (w : ℕ → ℝ) :
    implicitVolterraStepRHS f K x₀ h w 0 =
      w 0 + h * f (volterraNode x₀ h 1) (w 1) +
        (h ^ 2 / 2) * (K (volterraNode x₀ h 1) (w 0) x₀ +
          K (volterraNode x₀ h 1) (w 1) (volterraNode x₀ h 1)) := by
  rw [implicitVolterraStepRHS_def, volterraTrapeziumSum_one]

/-- `implicitVolterraStepRHS f K x₀ h w i` depends on `w` only at indices `j ≤ i + 1`. -/
theorem implicitVolterraStepRHS_congr (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (x₀ h : ℝ) {w u : ℕ → ℝ} {i : ℕ} (hwu : ∀ j ≤ i + 1, w j = u j) :
    implicitVolterraStepRHS f K x₀ h w i = implicitVolterraStepRHS f K x₀ h u i := by
  rw [implicitVolterraStepRHS_def, implicitVolterraStepRHS_def,
    hwu i (Nat.le_succ i), hwu (i + 1) (le_refl (i + 1)),
    volterraTrapeziumSum_congr K x₀ h (volterraNode x₀ h (i + 1)) hwu]

/-- Difference of two implicit Volterra right-hand side evaluations at index `i`. -/
theorem implicitVolterraStepRHS_sub (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (x₀ h : ℝ) (w u : ℕ → ℝ) (i : ℕ) :
    implicitVolterraStepRHS f K x₀ h w i - implicitVolterraStepRHS f K x₀ h u i =
      (w i - u i) +
        h * (f (volterraNode x₀ h (i + 1)) (w (i + 1)) -
          f (volterraNode x₀ h (i + 1)) (u (i + 1))) +
        (h ^ 2 / 2) * (volterraTrapeziumSum K x₀ h (volterraNode x₀ h (i + 1)) w (i + 1) -
          volterraTrapeziumSum K x₀ h (volterraNode x₀ h (i + 1)) u (i + 1)) := by
  rw [implicitVolterraStepRHS_def, implicitVolterraStepRHS_def]; ring

/-- Predicate asserting that `w : ℕ → ℝ` satisfies the implicit Volterra IDE recurrence
`w (i + 1) = implicitVolterraStepRHS f K x₀ h w i` for all `i : ℕ`. -/
def IsImplicitVolterraSeq (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (x₀ h : ℝ) (w : ℕ → ℝ) : Prop :=
  ∀ i, w (i + 1) = implicitVolterraStepRHS f K x₀ h w i

/-- Definitional unfolding of `IsImplicitVolterraSeq`. -/
theorem isImplicitVolterraSeq_def (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (x₀ h : ℝ) (w : ℕ → ℝ) :
    IsImplicitVolterraSeq f K x₀ h w ↔ ∀ i, w (i + 1) = implicitVolterraStepRHS f K x₀ h w i :=
  Iff.rfl

@[simp, grind =]
theorem isImplicitVolterraSeq_iff (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (x₀ h : ℝ) (w : ℕ → ℝ) :
    IsImplicitVolterraSeq f K x₀ h w ↔ ∀ i, w (i + 1) = implicitVolterraStepRHS f K x₀ h w i :=
  Iff.rfl

/-- Contraction property of the scalar implicit step map
`z ↦ implicitVolterraStepRHS f K x₀ h (Function.update prev (i + 1) z) i`. -/
private lemma contractingWith_implicitStepMap {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    {x₀ h L_f L_K : ℝ} (hh : 0 ≤ h) (hLf : 0 ≤ L_f) (hLK : 0 ≤ L_K)
    (hq : h * L_f + (h ^ 2 / 2) * L_K < 1)
    (hf_lip : ∀ i u v,
      |f (volterraNode x₀ h (i + 1)) u - f (volterraNode x₀ h (i + 1)) v| ≤ L_f * |u - v|)
    (hK_lip : ∀ i u v,
      |K (volterraNode x₀ h (i + 1)) u (volterraNode x₀ h (i + 1)) -
        K (volterraNode x₀ h (i + 1)) v (volterraNode x₀ h (i + 1))| ≤ L_K * |u - v|)
    (prev : ℕ → ℝ) (i : ℕ) :
    ContractingWith
      (⟨h * L_f + (h ^ 2 / 2) * L_K, add_nonneg (mul_nonneg hh hLf)
        (mul_nonneg (div_nonneg (sq_nonneg h) zero_le_two) hLK)⟩ : ℝ≥0)
      (fun z ↦ implicitVolterraStepRHS f K x₀ h (Function.update prev (i + 1) z) i) := by
  refine ⟨hq, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  change dist (implicitVolterraStepRHS f K x₀ h (Function.update prev (i + 1) u) i)
      (implicitVolterraStepRHS f K x₀ h (Function.update prev (i + 1) v) i) ≤
    (h * L_f + (h ^ 2 / 2) * L_K) * dist u v
  rw [Real.dist_eq, Real.dist_eq, implicitVolterraStepRHS_sub, volterraTrapeziumSum_sub_succ]
  have h0 : Function.update prev (i + 1) u 0 = Function.update prev (i + 1) v 0 := by
    rw [Function.update_of_ne (Nat.zero_ne_add_one i),
      Function.update_of_ne (Nat.zero_ne_add_one i)]
  have hi : Function.update prev (i + 1) u i = Function.update prev (i + 1) v i := by
    rw [Function.update_of_ne (Nat.ne_add_one i), Function.update_of_ne (Nat.ne_add_one i)]
  have hsum : ∑ j ∈ Finset.Ico 1 (i + 1),
      2 * (K (volterraNode x₀ h (i + 1)) (Function.update prev (i + 1) u j) (volterraNode x₀ h j) -
        K (volterraNode x₀ h (i + 1)) (Function.update prev (i + 1) v j) (volterraNode x₀ h j)) =
      0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_ne : j ≠ i + 1 := (Finset.mem_Ico.mp hj).2.ne
    rw [Function.update_of_ne hj_ne, Function.update_of_ne hj_ne, sub_self, mul_zero]
  rw [h0, hi, hsum, Function.update_self, Function.update_self]
  simp only [sub_self, zero_add]
  have hh2 : 0 ≤ h ^ 2 / 2 := div_nonneg (sq_nonneg h) zero_le_two
  have h1 : |h * (f (volterraNode x₀ h (i + 1)) u - f (volterraNode x₀ h (i + 1)) v)| ≤
      h * (L_f * |u - v|) := by
    rw [abs_mul, abs_of_nonneg hh]; exact mul_le_mul_of_nonneg_left (hf_lip i u v) hh
  have h2 : |(h ^ 2 / 2) * (K (volterraNode x₀ h (i + 1)) u (volterraNode x₀ h (i + 1)) -
      K (volterraNode x₀ h (i + 1)) v (volterraNode x₀ h (i + 1)))| ≤
      (h ^ 2 / 2) * (L_K * |u - v|) := by
    rw [abs_mul, abs_of_nonneg hh2]; exact mul_le_mul_of_nonneg_left (hK_lip i u v) hh2
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Recursive sequence constructed via Banach fixed-point iteration at each implicit step. -/
private noncomputable def implicitVolterraAux {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    {x₀ h L_f L_K : ℝ} (hh : 0 ≤ h) (hLf : 0 ≤ L_f) (hLK : 0 ≤ L_K)
    (hq : h * L_f + (h ^ 2 / 2) * L_K < 1)
    (hf_lip : ∀ i u v,
      |f (volterraNode x₀ h (i + 1)) u - f (volterraNode x₀ h (i + 1)) v| ≤ L_f * |u - v|)
    (hK_lip : ∀ i u v,
      |K (volterraNode x₀ h (i + 1)) u (volterraNode x₀ h (i + 1)) -
        K (volterraNode x₀ h (i + 1)) v (volterraNode x₀ h (i + 1))| ≤ L_K * |u - v|)
    (w₀ : ℝ) : ℕ → ℝ
  | 0 => w₀
  | i + 1 =>
    let prev : ℕ → ℝ := fun j ↦
      if _hj : j ≤ i then implicitVolterraAux hh hLf hLK hq hf_lip hK_lip w₀ j else 0
    ContractingWith.fixedPoint
      (fun z ↦ implicitVolterraStepRHS f K x₀ h (Function.update prev (i + 1) z) i)
      (contractingWith_implicitStepMap hh hLf hLK hq hf_lip hK_lip prev i)
termination_by n => n

/-- **Banach Fixed-Point Existence and Uniqueness** for the implicit Volterra IDE discretization:
if `0 ≤ h`, `0 ≤ L_f`, `0 ≤ L_K`, `h * L_f + (h ^ 2 / 2) * L_K < 1`, and `f(x_{i+1}, ·)` and
`K(x_{i+1}, ·, x_{i+1})` are `L_f`- and `L_K`-Lipschitz in the state argument, then for every
initial value `w₀ : ℝ` there exists a unique sequence `w : ℕ → ℝ` with `w 0 = w₀` satisfying
`IsImplicitVolterraSeq f K x₀ h w`. -/
theorem existsUnique_isImplicitVolterraSeq {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    {x₀ h L_f L_K : ℝ} (hh : 0 ≤ h) (hLf : 0 ≤ L_f) (hLK : 0 ≤ L_K)
    (hq : h * L_f + (h ^ 2 / 2) * L_K < 1)
    (hf_lip : ∀ i u v,
      |f (volterraNode x₀ h (i + 1)) u - f (volterraNode x₀ h (i + 1)) v| ≤ L_f * |u - v|)
    (hK_lip : ∀ i u v,
      |K (volterraNode x₀ h (i + 1)) u (volterraNode x₀ h (i + 1)) -
        K (volterraNode x₀ h (i + 1)) v (volterraNode x₀ h (i + 1))| ≤ L_K * |u - v|)
    (w₀ : ℝ) :
    ∃! w : ℕ → ℝ, w 0 = w₀ ∧ IsImplicitVolterraSeq f K x₀ h w := by
  let w : ℕ → ℝ := implicitVolterraAux hh hLf hLK hq hf_lip hK_lip w₀
  have hw₀ : w 0 = w₀ := by dsimp only [w]; rw [implicitVolterraAux]
  have hw_seq : IsImplicitVolterraSeq f K x₀ h w := by
    intro i
    let prev : ℕ → ℝ := fun j ↦ if _hj : j ≤ i then w j else 0
    have hstep : w (i + 1) = ContractingWith.fixedPoint
        (fun z ↦ implicitVolterraStepRHS f K x₀ h (Function.update prev (i + 1) z) i)
        (contractingWith_implicitStepMap hh hLf hLK hq hf_lip hK_lip prev i) := by
      dsimp only [w, prev]; conv_lhs => rw [implicitVolterraAux]
    have hfp : implicitVolterraStepRHS f K x₀ h (Function.update prev (i + 1) (w (i + 1))) i =
        w (i + 1) := by
      rw [hstep]
      exact (contractingWith_implicitStepMap hh hLf hLK hq hf_lip hK_lip prev i)
        |>.fixedPoint_isFixedPt
    rw [← hfp]
    refine implicitVolterraStepRHS_congr f K x₀ h fun j hj ↦ ?_
    rcases eq_or_lt_of_le hj with rfl | hj_lt
    · simp
    · have hj_le : j ≤ i := Nat.lt_succ_iff.mp hj_lt
      rw [Function.update_of_ne hj_lt.ne]; simp [prev, hj_le]
  refine ⟨w, ⟨hw₀, hw_seq⟩, fun u ⟨hu₀, hu_seq⟩ ↦ ?_⟩
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | i
    · exact hu₀.trans hw₀.symm
    · have hcon := contractingWith_implicitStepMap hh hLf hLK hq hf_lip hK_lip w i
      have hu_fp : Function.IsFixedPt
          (fun z ↦ implicitVolterraStepRHS f K x₀ h (Function.update w (i + 1) z) i)
          (u (i + 1)) := by
        dsimp only [Function.IsFixedPt]; rw [hu_seq i]
        refine implicitVolterraStepRHS_congr f K x₀ h fun j hj ↦ ?_
        rcases eq_or_lt_of_le hj with rfl | hj_lt
        · rw [Function.update_self, ← hu_seq i]
        · rw [Function.update_of_ne hj_lt.ne, ih j hj_lt]
      have hw_fp : Function.IsFixedPt
          (fun z ↦ implicitVolterraStepRHS f K x₀ h (Function.update w (i + 1) z) i)
          (w (i + 1)) := by
        dsimp only [Function.IsFixedPt]; rw [Function.update_eq_self, ← hw_seq i]
      exact hcon.fixedPoint_unique' hu_fp hw_fp

end Discretizations

/-! ### 5. Global Error, Local Error, Defect Decomposition, and $C^2$ Local Error Bounds -/

section ErrorsAndConsistency

/-- Exact solution values `j ↦ y (volterraNode x₀ h j)` sampled along the uniform Volterra grid. -/
noncomputable def volterraExactSeq (y : ℝ → ℝ) (x₀ h : ℝ) : ℕ → ℝ :=
  fun j ↦ y (volterraNode x₀ h j)

/-- Definitional unfolding of `volterraExactSeq`. -/
theorem volterraExactSeq_def (y : ℝ → ℝ) (x₀ h : ℝ) :
    volterraExactSeq y x₀ h = fun j ↦ y (volterraNode x₀ h j) := rfl

@[simp, grind =]
theorem volterraExactSeq_apply (y : ℝ → ℝ) (x₀ h : ℝ) (j : ℕ) :
    volterraExactSeq y x₀ h j = y (volterraNode x₀ h j) := rfl

/-- Global discretization error `Δ_i = w i - y (volterraNode x₀ h i)` at the `i`-th grid node. -/
noncomputable def volterraGlobalError (w : ℕ → ℝ) (y : ℝ → ℝ) (x₀ h : ℝ) (i : ℕ) : ℝ :=
  w i - y (volterraNode x₀ h i)

/-- Definitional unfolding of `volterraGlobalError`. -/
theorem volterraGlobalError_def (w : ℕ → ℝ) (y : ℝ → ℝ) (x₀ h : ℝ) (i : ℕ) :
    volterraGlobalError w y x₀ h i = w i - y (volterraNode x₀ h i) := rfl

@[simp, grind =]
theorem volterraGlobalError_zero (w : ℕ → ℝ) (y : ℝ → ℝ) (x₀ h : ℝ) :
    volterraGlobalError w y x₀ h 0 = w 0 - y x₀ := by simp [volterraGlobalError]

/-- Recovery of the numerical state `w i = Δ_i + y_i` from global error and exact state. -/
theorem add_volterraGlobalError (w : ℕ → ℝ) (y : ℝ → ℝ) (x₀ h : ℝ) (i : ℕ) :
    volterraGlobalError w y x₀ h i + y (volterraNode x₀ h i) = w i :=
  sub_add_cancel (w i) (y (volterraNode x₀ h i))

/-- Local truncation error `ε_{i+1} = M_E(y_i) - y_{i+1}` of the explicit Volterra IDE method at
step `i ≥ 0` (so `explicitLocalError f K y x₀ h 0` is `ε_1` at `x_1`, and in general index `i`
represents `ε_{i+1}` at `volterraNode x₀ h (i + 1)`). -/
noncomputable def explicitLocalError (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (y : ℝ → ℝ) (x₀ h : ℝ) (i : ℕ) : ℝ :=
  explicitVolterraStep f K x₀ h (volterraExactSeq y x₀ h) i - y (volterraNode x₀ h (i + 1))

/-- Definitional unfolding of `explicitLocalError`. -/
theorem explicitLocalError_def (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (y : ℝ → ℝ) (x₀ h : ℝ) (i : ℕ) :
    explicitLocalError f K y x₀ h i =
      explicitVolterraStep f K x₀ h (volterraExactSeq y x₀ h) i -
        y (volterraNode x₀ h (i + 1)) := rfl

/-- Explicit local truncation error at `i = 0` (`ε_1 = y(x₀) + h f(x₀, y(x₀)) - y(x₁)`). -/
theorem explicitLocalError_zero (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (y : ℝ → ℝ) (x₀ h : ℝ) :
    explicitLocalError f K y x₀ h 0 = y x₀ + h * f x₀ (y x₀) - y (volterraNode x₀ h 1) := by
  simp [explicitLocalError]

/-- Local truncation error `ε_{i+1} = M_I(y_i) - y_{i+1}` of the implicit Volterra IDE method at
step `i ≥ 0` (so `implicitLocalError f K y x₀ h 0` is `ε_1` at `x_1`, and in general index `i`
represents `ε_{i+1}` at `volterraNode x₀ h (i + 1)`). -/
noncomputable def implicitLocalError (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (y : ℝ → ℝ) (x₀ h : ℝ) (i : ℕ) : ℝ :=
  implicitVolterraStepRHS f K x₀ h (volterraExactSeq y x₀ h) i - y (volterraNode x₀ h (i + 1))

/-- Definitional unfolding of `implicitLocalError`. -/
theorem implicitLocalError_def (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (y : ℝ → ℝ) (x₀ h : ℝ) (i : ℕ) :
    implicitLocalError f K y x₀ h i =
      implicitVolterraStepRHS f K x₀ h (volterraExactSeq y x₀ h) i -
        y (volterraNode x₀ h (i + 1)) := rfl

/-- Implicit local truncation error at `i = 0` (`ε_1` at `x_1`). -/
theorem implicitLocalError_zero (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (y : ℝ → ℝ) (x₀ h : ℝ) :
    implicitLocalError f K y x₀ h 0 =
      y x₀ + h * f (volterraNode x₀ h 1) (y (volterraNode x₀ h 1)) +
        (h ^ 2 / 2) * (K (volterraNode x₀ h 1) (y x₀) x₀ +
          K (volterraNode x₀ h 1) (y (volterraNode x₀ h 1)) (volterraNode x₀ h 1)) -
        y (volterraNode x₀ h 1) := by
  rw [implicitLocalError_def, implicitVolterraStepRHS_zero]; simp

/-- Exact algebraic identity `Δ_{i+1} - ε_{i+1} = M_E(w_i) - M_E(y_i)` for any explicit Volterra
sequence `w`. -/
theorem volterraGlobalError_succ_sub_explicitLocalError
    {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ} {x₀ h : ℝ} {w : ℕ → ℝ}
    (hw : IsExplicitVolterraSeq f K x₀ h w) (y : ℝ → ℝ) (i : ℕ) :
    volterraGlobalError w y x₀ h (i + 1) - explicitLocalError f K y x₀ h i =
      explicitVolterraStep f K x₀ h w i -
        explicitVolterraStep f K x₀ h (volterraExactSeq y x₀ h) i := by
  rw [volterraGlobalError_def, hw i, explicitLocalError_def]; ring

/-- Exact algebraic identity `Δ_{i+1} - ε_{i+1} = M_I(w_i) - M_I(y_i)` for any implicit Volterra
sequence `w`. -/
theorem volterraGlobalError_succ_sub_implicitLocalError
    {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ} {x₀ h : ℝ} {w : ℕ → ℝ}
    (hw : IsImplicitVolterraSeq f K x₀ h w) (y : ℝ → ℝ) (i : ℕ) :
    volterraGlobalError w y x₀ h (i + 1) - implicitLocalError f K y x₀ h i =
      implicitVolterraStepRHS f K x₀ h w i -
        implicitVolterraStepRHS f K x₀ h (volterraExactSeq y x₀ h) i := by
  rw [volterraGlobalError_def, hw i, implicitLocalError_def]; ring

/-- Forward Euler derivative truncation defect `ε_{i+1}^D = y(x_i) + h y'(x_i) - y(x_{i+1})` for
the explicit Volterra IDE method at step `i`. -/
noncomputable def explicitDerivDefect (y y' : ℝ → ℝ) (x₀ h : ℝ) (i : ℕ) : ℝ :=
  y (volterraNode x₀ h i) + h * y' (volterraNode x₀ h i) - y (volterraNode x₀ h (i + 1))

/-- Definitional unfolding of `explicitDerivDefect`. -/
theorem explicitDerivDefect_def (y y' : ℝ → ℝ) (x₀ h : ℝ) (i : ℕ) :
    explicitDerivDefect y y' x₀ h i =
      y (volterraNode x₀ h i) + h * y' (volterraNode x₀ h i) -
        y (volterraNode x₀ h (i + 1)) := rfl

/-- Composite trapezium quadrature defect
`ε_{i+1}^Q = (h ^ 2 / 2) * volterraTrapeziumSum ... i - h * ∫ t in x₀..x_i, K x_i (y t) t`
for the explicit Volterra IDE method at step `i`. -/
noncomputable def explicitQuadDefect (K : ℝ → ℝ → ℝ → ℝ) (y : ℝ → ℝ) (x₀ h : ℝ) (i : ℕ) : ℝ :=
  (h ^ 2 / 2) * volterraTrapeziumSum K x₀ h (volterraNode x₀ h i) (volterraExactSeq y x₀ h) i -
    h * ∫ t in x₀..(volterraNode x₀ h i), K (volterraNode x₀ h i) (y t) t

/-- Definitional unfolding of `explicitQuadDefect`. -/
theorem explicitQuadDefect_def (K : ℝ → ℝ → ℝ → ℝ) (y : ℝ → ℝ) (x₀ h : ℝ) (i : ℕ) :
    explicitQuadDefect K y x₀ h i =
      (h ^ 2 / 2) *
          volterraTrapeziumSum K x₀ h (volterraNode x₀ h i) (volterraExactSeq y x₀ h) i -
        h * ∫ t in x₀..(volterraNode x₀ h i), K (volterraNode x₀ h i) (y t) t := rfl

@[simp, grind =]
theorem explicitQuadDefect_zero (K : ℝ → ℝ → ℝ → ℝ) (y : ℝ → ℝ) (x₀ h : ℝ) :
    explicitQuadDefect K y x₀ h 0 = 0 := by simp [explicitQuadDefect]

/-- Backward Euler derivative truncation defect `ε_{i+1}^D = y(x_i) + h y'(x_{i+1}) - y(x_{i+1})`
for the implicit Volterra IDE method at step `i`. -/
noncomputable def implicitDerivDefect (y y' : ℝ → ℝ) (x₀ h : ℝ) (i : ℕ) : ℝ :=
  y (volterraNode x₀ h i) + h * y' (volterraNode x₀ h (i + 1)) - y (volterraNode x₀ h (i + 1))

/-- Definitional unfolding of `implicitDerivDefect`. -/
theorem implicitDerivDefect_def (y y' : ℝ → ℝ) (x₀ h : ℝ) (i : ℕ) :
    implicitDerivDefect y y' x₀ h i =
      y (volterraNode x₀ h i) + h * y' (volterraNode x₀ h (i + 1)) -
        y (volterraNode x₀ h (i + 1)) := rfl

/-- Composite trapezium quadrature defect
`ε_{i+1}^Q = (h ^ 2 / 2) * volterraTrapeziumSum ... (i + 1) - h * ∫ t in x₀..x_{i+1}, ...`
for the implicit Volterra IDE method at step `i`. -/
noncomputable def implicitQuadDefect (K : ℝ → ℝ → ℝ → ℝ) (y : ℝ → ℝ) (x₀ h : ℝ) (i : ℕ) : ℝ :=
  (h ^ 2 / 2) *
      volterraTrapeziumSum K x₀ h (volterraNode x₀ h (i + 1)) (volterraExactSeq y x₀ h) (i + 1) -
    h * ∫ t in x₀..(volterraNode x₀ h (i + 1)), K (volterraNode x₀ h (i + 1)) (y t) t

/-- Definitional unfolding of `implicitQuadDefect`. -/
theorem implicitQuadDefect_def (K : ℝ → ℝ → ℝ → ℝ) (y : ℝ → ℝ) (x₀ h : ℝ) (i : ℕ) :
    implicitQuadDefect K y x₀ h i =
      (h ^ 2 / 2) *
          volterraTrapeziumSum K x₀ h (volterraNode x₀ h (i + 1))
            (volterraExactSeq y x₀ h) (i + 1) -
        h * ∫ t in x₀..(volterraNode x₀ h (i + 1)), K (volterraNode x₀ h (i + 1)) (y t) t := rfl

/-- Exact decomposition `ε_{i+1} = ε_{i+1}^D + ε_{i+1}^Q` of the explicit local truncation error
into Forward Euler derivative defect plus composite trapezium quadrature defect for any solution of
`IsVolterraIDESolutionOn f K x₀ x_f y`. -/
theorem explicitLocalError_eq_add_defects
    {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ} {x₀ x_f h : ℝ} {y y' : ℝ → ℝ} {i : ℕ}
    (hy : IsVolterraIDESolutionOn f K x₀ x_f y) (hx₀ : x₀ < x_f)
    (hxi : volterraNode x₀ h i ∈ Set.Icc x₀ x_f)
    (hy' : HasDerivWithinAt y (y' (volterraNode x₀ h i)) (Set.Icc x₀ x_f) (volterraNode x₀ h i)) :
    explicitLocalError f K y x₀ h i =
      explicitDerivDefect y y' x₀ h i + explicitQuadDefect K y x₀ h i := by
  have heq := (uniqueDiffOn_Icc hx₀ _ hxi).eq_deriv _ hy' (hy.hasDerivWithinAt hxi)
  rw [explicitLocalError_def, explicitVolterraStep_def, volterraExactSeq_apply,
    explicitDerivDefect_def, explicitQuadDefect_def, heq]; ring

/-- Exact decomposition `ε_{i+1} = ε_{i+1}^D + ε_{i+1}^Q` of the implicit local truncation error
into Backward Euler derivative defect plus composite trapezium quadrature defect for any solution
of `IsVolterraIDESolutionOn f K x₀ x_f y`. -/
theorem implicitLocalError_eq_add_defects
    {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ} {x₀ x_f h : ℝ} {y y' : ℝ → ℝ} {i : ℕ}
    (hy : IsVolterraIDESolutionOn f K x₀ x_f y) (hx₀ : x₀ < x_f)
    (hxi : volterraNode x₀ h (i + 1) ∈ Set.Icc x₀ x_f)
    (hy' : HasDerivWithinAt y (y' (volterraNode x₀ h (i + 1)))
      (Set.Icc x₀ x_f) (volterraNode x₀ h (i + 1))) :
    implicitLocalError f K y x₀ h i =
      implicitDerivDefect y y' x₀ h i + implicitQuadDefect K y x₀ h i := by
  have heq := (uniqueDiffOn_Icc hx₀ _ hxi).eq_deriv _ hy' (hy.hasDerivWithinAt hxi)
  rw [implicitLocalError_def, implicitVolterraStepRHS_def, volterraExactSeq_apply,
    volterraExactSeq_apply, implicitDerivDefect_def, implicitQuadDefect_def, heq]; ring

/-- First-order Taylor remainder bound `|g b - g a - (b - a) * g' a| ≤ M * (b - a) ^ 2 / 2` on a
compact interval `[a, b]` (`a ≤ b`) using only one-sided `HasDerivWithinAt` on `Set.Icc a b`. -/
private lemma abs_sub_taylor_one_left_le {g g' g'' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hg : ∀ x ∈ Set.Icc a b, HasDerivWithinAt g (g' x) (Set.Icc a b) x)
    (hg' : ∀ x ∈ Set.Icc a b, HasDerivWithinAt g' (g'' x) (Set.Icc a b) x)
    (hM : ∀ x ∈ Set.Icc a b, |g'' x| ≤ M) :
    |g b - g a - (b - a) * g' a| ≤ M * (b - a) ^ 2 / 2 := by
  have ha_mem : a ∈ Set.Icc a b := Set.left_mem_Icc.mpr hab
  have hb_mem : b ∈ Set.Icc a b := Set.right_mem_Icc.mpr hab
  have hg_cont : ContinuousOn g (Set.Icc a b) := fun x hx ↦ (hg x hx).continuousWithinAt
  have hg'_lip : ∀ x ∈ Set.Icc a b, |g' x - g' a| ≤ M * (x - a) := by
    intro x hx
    have hnorm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg'
      (fun s hs ↦ by simpa [Real.norm_eq_abs] using hM s hs) (convex_Icc a b) ha_mem hx
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.1)] using hnorm
  have hnhds : ∀ x ∈ Set.Ico a b, Set.Icc a b ∈ nhdsWithin x (Set.Ici x) := fun x hx ↦
    Filter.mem_of_superset (Ico_mem_nhdsGE hx.2)
      (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc_left hx.1))
  let B : ℝ → ℝ := fun x ↦ M * ((x - a) * (x - a)) / 2
  have hB_cont : ContinuousOn B (Set.Icc a b) := by dsimp only [B]; fun_prop
  have hB_deriv : ∀ x ∈ Set.Ico a b, HasDerivWithinAt B (M * (x - a)) (Set.Ici x) x := by
    intro x _
    have hsub : HasDerivAt (fun t : ℝ ↦ t - a) 1 x := (hasDerivAt_id' x).sub_const a
    have hd : HasDerivAt B (M * (x - a)) x := by
      dsimp only [B]; convert ((hsub.mul hsub).const_mul M).div_const 2 using 1; ring
    exact hd.hasDerivWithinAt
  let F : ℝ → ℝ := fun x ↦ g x - g a - (x - a) * g' a
  have hF_cont : ContinuousOn F (Set.Icc a b) :=
    (hg_cont.sub continuousOn_const).sub
      ((continuousOn_id.sub continuousOn_const).mul continuousOn_const)
  have hF_deriv : ∀ x ∈ Set.Ico a b, HasDerivWithinAt F (g' x - g' a) (Set.Ici x) x := by
    intro x hx
    have h1 : HasDerivWithinAt g (g' x) (Set.Ici x) x :=
      (hg x ⟨hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin (hnhds x hx)
    have h2 : HasDerivWithinAt (fun t ↦ (t - a) * g' a) (g' a) (Set.Ici x) x := by
      simpa only [one_mul] using
        (((hasDerivAt_id' x).sub_const a).mul_const (g' a)).hasDerivWithinAt
    exact (h1.sub_const (g a)).sub h2
  have hupper : F b ≤ B b :=
    image_le_of_deriv_right_le_deriv_boundary hF_cont hF_deriv (by simp [F, B]) hB_cont hB_deriv
      (fun x hx ↦ (le_abs_self _).trans (hg'_lip x ⟨hx.1, hx.2.le⟩)) hb_mem
  have hlower : -F b ≤ B b :=
    image_le_of_deriv_right_le_deriv_boundary hF_cont.neg (fun x hx ↦ (hF_deriv x hx).neg)
      (by simp [F, B]) hB_cont hB_deriv
      (fun x hx ↦ (neg_le_abs _).trans (hg'_lip x ⟨hx.1, hx.2.le⟩)) hb_mem
  dsimp only [F, B] at hupper hlower; rw [← sq] at hupper hlower
  exact abs_le.mpr ⟨by linarith, hupper⟩

/-- Quantitative $C^2$ Forward Euler derivative defect bound: if `0 ≤ h` and `y` has first and
second derivatives `y'`, `y''` within `[x_i, x_{i+1}]` with `|y'' x| ≤ M_D`, then
`|explicitDerivDefect y y' x₀ h i| ≤ M_D * h ^ 2 / 2`. -/
theorem abs_explicitDerivDefect_le {y y' y'' : ℝ → ℝ} {x₀ h M_D : ℝ} {i : ℕ} (hh : 0 ≤ h)
    (hy : ∀ x ∈ Set.Icc (volterraNode x₀ h i) (volterraNode x₀ h (i + 1)),
      HasDerivWithinAt y (y' x) (Set.Icc (volterraNode x₀ h i) (volterraNode x₀ h (i + 1))) x)
    (hy' : ∀ x ∈ Set.Icc (volterraNode x₀ h i) (volterraNode x₀ h (i + 1)),
      HasDerivWithinAt y' (y'' x) (Set.Icc (volterraNode x₀ h i) (volterraNode x₀ h (i + 1))) x)
    (hM_D : ∀ x ∈ Set.Icc (volterraNode x₀ h i) (volterraNode x₀ h (i + 1)), |y'' x| ≤ M_D) :
    |explicitDerivDefect y y' x₀ h i| ≤ M_D * h ^ 2 / 2 := by
  have htaylor := abs_sub_taylor_one_left_le (volterraNode_mono hh (Nat.le_succ i)) hy hy' hM_D
  rw [volterraNode_succ_sub] at htaylor
  have heq : explicitDerivDefect y y' x₀ h i =
      -(y (volterraNode x₀ h (i + 1)) - y (volterraNode x₀ h i) -
        h * y' (volterraNode x₀ h i)) := by
    rw [explicitDerivDefect_def]; ring
  rwa [heq, abs_neg]

/-- Quantitative $C^2$ Backward Euler derivative defect bound: if `0 ≤ h` and `y` has first and
second derivatives `y'`, `y''` within `[x_i, x_{i+1}]` with `|y'' x| ≤ M_D`, then
`|implicitDerivDefect y y' x₀ h i| ≤ M_D * h ^ 2 / 2`. -/
theorem abs_implicitDerivDefect_le {y y' y'' : ℝ → ℝ} {x₀ h M_D : ℝ} {i : ℕ} (hh : 0 ≤ h)
    (hy : ∀ x ∈ Set.Icc (volterraNode x₀ h i) (volterraNode x₀ h (i + 1)),
      HasDerivWithinAt y (y' x) (Set.Icc (volterraNode x₀ h i) (volterraNode x₀ h (i + 1))) x)
    (hy' : ∀ x ∈ Set.Icc (volterraNode x₀ h i) (volterraNode x₀ h (i + 1)),
      HasDerivWithinAt y' (y'' x) (Set.Icc (volterraNode x₀ h i) (volterraNode x₀ h (i + 1))) x)
    (hM_D : ∀ x ∈ Set.Icc (volterraNode x₀ h i) (volterraNode x₀ h (i + 1)), |y'' x| ≤ M_D) :
    |implicitDerivDefect y y' x₀ h i| ≤ M_D * h ^ 2 / 2 := by
  set a := volterraNode x₀ h i
  set b := volterraNode x₀ h (i + 1)
  have hab : a ≤ b := volterraNode_mono hh (Nat.le_succ i)
  let r : ℝ → ℝ := fun x ↦ a + b - x
  have hr_maps : Set.MapsTo r (Set.Icc a b) (Set.Icc a b) := fun x hx ↦
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hr_deriv : ∀ x ∈ Set.Icc a b, HasDerivWithinAt r (-1) (Set.Icc a b) x := fun x _ ↦ by
    simpa using ((hasDerivAt_id' x).const_sub (a + b)).hasDerivWithinAt
  have hg : ∀ x ∈ Set.Icc a b,
      HasDerivWithinAt (fun t ↦ y (r t)) (-y' (r x)) (Set.Icc a b) x := fun x hx ↦ by
    simpa only [Function.comp_def, mul_neg, mul_one, neg_mul, one_mul] using
      (hy (r x) (hr_maps hx)).comp x (hr_deriv x hx) hr_maps
  have hg' : ∀ x ∈ Set.Icc a b,
      HasDerivWithinAt (-(fun t ↦ y' (r t))) (y'' (r x)) (Set.Icc a b) x := fun x hx ↦ by
    simpa only [Function.comp_def, mul_neg, mul_one, neg_mul, one_mul, neg_neg] using
      ((hy' (r x) (hr_maps hx)).comp x (hr_deriv x hx) hr_maps).neg
  have htaylor := abs_sub_taylor_one_left_le hab hg hg' (fun x hx ↦ hM_D (r x) (hr_maps hx))
  have hra : r a = b := by dsimp only [r]; ring
  have hrb : r b = a := by dsimp only [r]; ring
  rw [hra, hrb, volterraNode_succ_sub x₀ h i] at htaylor
  have heq : implicitDerivDefect y y' x₀ h i = y a - y b - h * (-y' b) := by
    rw [implicitDerivDefect_def]; dsimp only [a, b]; ring
  rwa [heq]

/-- Shared $O(h^3)$ quadrature defect bound for `m > 0` panels on `[x₀, volterraNode x₀ h m]`. -/
private lemma abs_volterraQuadDefectAux_le {K : ℝ → ℝ → ℝ → ℝ} {y g' g'' : ℝ → ℝ}
    {x₀ h M_Q : ℝ} {m : ℕ} (hh : 0 ≤ h) (hm : 0 < m)
    (hg : ∀ t ∈ Set.Icc x₀ (volterraNode x₀ h m),
      HasDerivAt (fun s ↦ K (volterraNode x₀ h m) (y s) s) (g' t) t)
    (hg' : ∀ t ∈ Set.Icc x₀ (volterraNode x₀ h m), HasDerivAt g' (g'' t) t)
    (hg'' : IntervalIntegrable g'' MeasureTheory.volume x₀ (volterraNode x₀ h m))
    (hM_Q : ∀ t ∈ Set.Icc x₀ (volterraNode x₀ h m), |g'' t| ≤ M_Q) :
    |(h ^ 2 / 2) * volterraTrapeziumSum K x₀ h (volterraNode x₀ h m) (volterraExactSeq y x₀ h) m -
        h * ∫ t in x₀..(volterraNode x₀ h m), K (volterraNode x₀ h m) (y t) t| ≤
      M_Q * (volterraNode x₀ h m - x₀) * h ^ 3 / 12 := by
  have hm_ne : m ≠ 0 := hm.ne'
  have hm_cast_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne
  have hab : x₀ ≤ volterraNode x₀ h m := by
    simpa only [volterraNode_zero] using volterraNode_mono hh (Nat.zero_le m)
  have hbridge : (h ^ 2 / 2) *
      volterraTrapeziumSum K x₀ h (volterraNode x₀ h m) (volterraExactSeq y x₀ h) m =
      h * intervalIntegral.compositeTrapezoidal
        (fun s ↦ K (volterraNode x₀ h m) (y s) s) x₀ (volterraNode x₀ h m) m := by
    rw [show (h ^ 2 / 2 : ℝ) = h * (h / 2) by ring, mul_assoc, volterraExactSeq_def,
      half_mul_volterraTrapeziumSum_eq_compositeTrapezoidal K y x₀ h _ hm_ne]
  have htrap := intervalIntegral.abs_integral_sub_compositeTrapezoidal_le hab hm hg hg' hg'' hM_Q
  rw [hbridge, ← mul_sub, abs_mul, abs_of_nonneg hh, abs_sub_comm]
  calc
    h * |(∫ t in x₀..(volterraNode x₀ h m), K (volterraNode x₀ h m) (y t) t) -
        intervalIntegral.compositeTrapezoidal
          (fun s ↦ K (volterraNode x₀ h m) (y s) s) x₀ (volterraNode x₀ h m) m|
        ≤ h * (M_Q * (volterraNode x₀ h m - x₀) ^ 3 / (12 * (m : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left htrap hh
    _ = M_Q * (volterraNode x₀ h m - x₀) * h ^ 3 / 12 := by
          rw [volterraNode_sub_x₀]; field_simp

/-- Quantitative $C^2$ bound on `explicitQuadDefect`: if `0 ≤ h` and the slice integrand
`s ↦ K x_i (y s) s` has first and second derivatives `g'`, `g''` on `[x₀, x_i]` with `g''`
interval-integrable and `|g'' t| ≤ M_Q`, then
`|explicitQuadDefect K y x₀ h i| ≤ M_Q * (volterraNode x₀ h i - x₀) * h ^ 3 / 12`. -/
theorem abs_explicitQuadDefect_le {K : ℝ → ℝ → ℝ → ℝ} {y g' g'' : ℝ → ℝ}
    {x₀ h M_Q : ℝ} {i : ℕ} (hh : 0 ≤ h)
    (hg : ∀ t ∈ Set.Icc x₀ (volterraNode x₀ h i),
      HasDerivAt (fun s ↦ K (volterraNode x₀ h i) (y s) s) (g' t) t)
    (hg' : ∀ t ∈ Set.Icc x₀ (volterraNode x₀ h i), HasDerivAt g' (g'' t) t)
    (hg'' : IntervalIntegrable g'' MeasureTheory.volume x₀ (volterraNode x₀ h i))
    (hM_Q : ∀ t ∈ Set.Icc x₀ (volterraNode x₀ h i), |g'' t| ≤ M_Q) :
    |explicitQuadDefect K y x₀ h i| ≤ M_Q * (volterraNode x₀ h i - x₀) * h ^ 3 / 12 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · rw [explicitQuadDefect_def]; exact abs_volterraQuadDefectAux_le hh hi hg hg' hg'' hM_Q

/-- Quantitative $C^2$ bound on `implicitQuadDefect`: if `0 ≤ h` and the slice integrand
`s ↦ K x_{i+1} (y s) s` has first and second derivatives `g'`, `g''` on `[x₀, x_{i+1}]` with
`g''` interval-integrable and `|g'' t| ≤ M_Q`, then
`|implicitQuadDefect K y x₀ h i| ≤ M_Q * (volterraNode x₀ h (i + 1) - x₀) * h ^ 3 / 12`. -/
theorem abs_implicitQuadDefect_le {K : ℝ → ℝ → ℝ → ℝ} {y g' g'' : ℝ → ℝ}
    {x₀ h M_Q : ℝ} {i : ℕ} (hh : 0 ≤ h)
    (hg : ∀ t ∈ Set.Icc x₀ (volterraNode x₀ h (i + 1)),
      HasDerivAt (fun s ↦ K (volterraNode x₀ h (i + 1)) (y s) s) (g' t) t)
    (hg' : ∀ t ∈ Set.Icc x₀ (volterraNode x₀ h (i + 1)), HasDerivAt g' (g'' t) t)
    (hg'' : IntervalIntegrable g'' MeasureTheory.volume x₀ (volterraNode x₀ h (i + 1)))
    (hM_Q : ∀ t ∈ Set.Icc x₀ (volterraNode x₀ h (i + 1)), |g'' t| ≤ M_Q) :
    |implicitQuadDefect K y x₀ h i| ≤ M_Q * (volterraNode x₀ h (i + 1) - x₀) * h ^ 3 / 12 := by
  rw [implicitQuadDefect_def]
  exact abs_volterraQuadDefectAux_le hh (Nat.succ_pos i) hg hg' hg'' hM_Q

/-- Combined quantitative $C^2$ local error bound for the explicit Volterra IDE method: if `y`
solves the Volterra IDE on `[x₀, x_f]`, `0 ≤ h`, `volterraNode x₀ h (i + 1) ≤ x_f`, `|y''| ≤ M_D`
on `[x₀, x_f]`, and the kernel slice integrand at `x_i` has second derivative bounded by `M_Q` on
`[x₀, x_i]`, then
`|explicitLocalError f K y x₀ h i| ≤ M_D * h ^ 2 / 2 + M_Q * (x_i - x₀) * h ^ 3 / 12`. -/
theorem abs_explicitLocalError_le
    {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ} {x₀ x_f h M_D M_Q : ℝ}
    {y y' y'' g' g'' : ℝ → ℝ} {i : ℕ}
    (hy_sol : IsVolterraIDESolutionOn f K x₀ x_f y)
    (hh : 0 ≤ h) (hxi1 : volterraNode x₀ h (i + 1) ≤ x_f)
    (hy : ∀ x ∈ Set.Icc x₀ x_f, HasDerivWithinAt y (y' x) (Set.Icc x₀ x_f) x)
    (hy' : ∀ x ∈ Set.Icc x₀ x_f, HasDerivWithinAt y' (y'' x) (Set.Icc x₀ x_f) x)
    (hM_D : ∀ x ∈ Set.Icc x₀ x_f, |y'' x| ≤ M_D)
    (hg : ∀ t ∈ Set.Icc x₀ (volterraNode x₀ h i),
      HasDerivAt (fun s ↦ K (volterraNode x₀ h i) (y s) s) (g' t) t)
    (hg' : ∀ t ∈ Set.Icc x₀ (volterraNode x₀ h i), HasDerivAt g' (g'' t) t)
    (hg'' : IntervalIntegrable g'' MeasureTheory.volume x₀ (volterraNode x₀ h i))
    (hM_Q : ∀ t ∈ Set.Icc x₀ (volterraNode x₀ h i), |g'' t| ≤ M_Q) :
    |explicitLocalError f K y x₀ h i| ≤
      M_D * h ^ 2 / 2 + M_Q * (volterraNode x₀ h i - x₀) * h ^ 3 / 12 := by
  rcases hh.eq_or_lt with rfl | hh_pos
  · simp [explicitLocalError_def, explicitVolterraStep_def, volterraNode_def]
  · have hx₀ : x₀ < x_f := by
      have hlt := volterraNode_strictMono (x₀ := x₀) hh_pos (Nat.succ_pos i)
      rw [volterraNode_zero] at hlt; exact hlt.trans_le hxi1
    have hxi_mem := volterraNode_mem_Icc hh (Nat.le_succ i) hxi1
    have hxi1_mem := volterraNode_mem_Icc hh (le_refl (i + 1)) hxi1
    have hsub := Set.Icc_subset_Icc hxi_mem.1 hxi1_mem.2
    rw [explicitLocalError_eq_add_defects hy_sol hx₀ hxi_mem (hy _ hxi_mem)]
    exact (abs_add_le _ _).trans (add_le_add
      (abs_explicitDerivDefect_le hh (fun x hx ↦ (hy x (hsub hx)).mono hsub)
        (fun x hx ↦ (hy' x (hsub hx)).mono hsub) (fun x hx ↦ hM_D x (hsub hx)))
      (abs_explicitQuadDefect_le hh hg hg' hg'' hM_Q))

/-- Combined quantitative $C^2$ local error bound for the implicit Volterra IDE method: if `y`
solves the Volterra IDE on `[x₀, x_f]`, `0 ≤ h`, `volterraNode x₀ h (i + 1) ≤ x_f`, `|y''| ≤ M_D`
on `[x₀, x_f]`, and the kernel slice integrand at `x_{i+1}` has second derivative bounded by `M_Q`
on `[x₀, x_{i+1}]`, then
`|implicitLocalError f K y x₀ h i| ≤ M_D * h ^ 2 / 2 + M_Q * (x_{i+1} - x₀) * h ^ 3 / 12`. -/
theorem abs_implicitLocalError_le
    {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ} {x₀ x_f h M_D M_Q : ℝ}
    {y y' y'' g' g'' : ℝ → ℝ} {i : ℕ}
    (hy_sol : IsVolterraIDESolutionOn f K x₀ x_f y)
    (hh : 0 ≤ h) (hxi1 : volterraNode x₀ h (i + 1) ≤ x_f)
    (hy : ∀ x ∈ Set.Icc x₀ x_f, HasDerivWithinAt y (y' x) (Set.Icc x₀ x_f) x)
    (hy' : ∀ x ∈ Set.Icc x₀ x_f, HasDerivWithinAt y' (y'' x) (Set.Icc x₀ x_f) x)
    (hM_D : ∀ x ∈ Set.Icc x₀ x_f, |y'' x| ≤ M_D)
    (hg : ∀ t ∈ Set.Icc x₀ (volterraNode x₀ h (i + 1)),
      HasDerivAt (fun s ↦ K (volterraNode x₀ h (i + 1)) (y s) s) (g' t) t)
    (hg' : ∀ t ∈ Set.Icc x₀ (volterraNode x₀ h (i + 1)), HasDerivAt g' (g'' t) t)
    (hg'' : IntervalIntegrable g'' MeasureTheory.volume x₀ (volterraNode x₀ h (i + 1)))
    (hM_Q : ∀ t ∈ Set.Icc x₀ (volterraNode x₀ h (i + 1)), |g'' t| ≤ M_Q) :
    |implicitLocalError f K y x₀ h i| ≤
      M_D * h ^ 2 / 2 + M_Q * (volterraNode x₀ h (i + 1) - x₀) * h ^ 3 / 12 := by
  rcases hh.eq_or_lt with rfl | hh_pos
  · simp [implicitLocalError_def, implicitVolterraStepRHS_def, volterraNode_def]
  · have hx₀ : x₀ < x_f := by
      have hlt := volterraNode_strictMono (x₀ := x₀) hh_pos (Nat.succ_pos i)
      rw [volterraNode_zero] at hlt; exact hlt.trans_le hxi1
    have hxi_mem := volterraNode_mem_Icc hh (Nat.le_succ i) hxi1
    have hxi1_mem := volterraNode_mem_Icc hh (le_refl (i + 1)) hxi1
    have hsub := Set.Icc_subset_Icc hxi_mem.1 hxi1_mem.2
    rw [implicitLocalError_eq_add_defects hy_sol hx₀ hxi1_mem (hy _ hxi1_mem)]
    exact (abs_add_le _ _).trans (add_le_add
      (abs_implicitDerivDefect_le hh (fun x hx ↦ (hy x (hsub hx)).mono hsub)
        (fun x hx ↦ (hy' x (hsub hx)).mono hsub) (fun x hx ↦ hM_D x (hsub hx)))
      (abs_implicitQuadDefect_le hh hg hg' hg'' hM_Q))

/-- Algebraic reduction of `M_D * h ^ 2 / 2 + M_Q * (x_m - x₀) * h ^ 3 / 12` to the uniform
step-independent bound `(M_D / 2 + M_Q * (x_f - x₀) ^ 2 / 12) * h ^ 2` when `x_{i+1} ≤ x_f`. -/
private lemma add_quad_le_mul_sq {x₀ x_f h M_D M_Q xm : ℝ} {i : ℕ}
    (hh : 0 ≤ h) (hM_Q_nn : 0 ≤ M_Q) (hx₀_xm : x₀ ≤ xm) (hxm_xf : xm ≤ x_f)
    (hxi1 : volterraNode x₀ h (i + 1) ≤ x_f) :
    M_D * h ^ 2 / 2 + M_Q * (xm - x₀) * h ^ 3 / 12 ≤
      (M_D / 2 + M_Q * (x_f - x₀) ^ 2 / 12) * h ^ 2 := by
  have hxm_sub : xm - x₀ ≤ x_f - x₀ := sub_le_sub_right hxm_xf x₀
  have hh_le_xf : h ≤ x_f - x₀ := by
    have h1 := volterraNode_mono (x₀ := x₀) hh (Nat.succ_le_succ (Nat.zero_le i))
    rw [volterraNode_one] at h1; linarith [h1.trans hxi1]
  have hprod : (xm - x₀) * h ≤ (x_f - x₀) ^ 2 := by
    rw [sq]; exact mul_le_mul hxm_sub hh_le_xf hh ((sub_nonneg.mpr hx₀_xm).trans hxm_sub)
  have hmul := mul_le_mul_of_nonneg_left hprod (mul_nonneg hM_Q_nn (sq_nonneg h))
  linarith

/-- Uniform $O(h^2)$ bound on `explicitLocalError` across `[x₀, x_f]` with step-independent
constant `M_D / 2 + M_Q * (x_f - x₀) ^ 2 / 12`. -/
theorem abs_explicitLocalError_le_mul_sq
    {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ} {x₀ x_f h M_D M_Q : ℝ}
    {y y' y'' g' g'' : ℝ → ℝ} {i : ℕ}
    (hy_sol : IsVolterraIDESolutionOn f K x₀ x_f y)
    (hh : 0 ≤ h) (hxi1 : volterraNode x₀ h (i + 1) ≤ x_f)
    (hy : ∀ x ∈ Set.Icc x₀ x_f, HasDerivWithinAt y (y' x) (Set.Icc x₀ x_f) x)
    (hy' : ∀ x ∈ Set.Icc x₀ x_f, HasDerivWithinAt y' (y'' x) (Set.Icc x₀ x_f) x)
    (hM_D : ∀ x ∈ Set.Icc x₀ x_f, |y'' x| ≤ M_D)
    (hg : ∀ t ∈ Set.Icc x₀ (volterraNode x₀ h i),
      HasDerivAt (fun s ↦ K (volterraNode x₀ h i) (y s) s) (g' t) t)
    (hg' : ∀ t ∈ Set.Icc x₀ (volterraNode x₀ h i), HasDerivAt g' (g'' t) t)
    (hg'' : IntervalIntegrable g'' MeasureTheory.volume x₀ (volterraNode x₀ h i))
    (hM_Q : ∀ t ∈ Set.Icc x₀ (volterraNode x₀ h i), |g'' t| ≤ M_Q) :
    |explicitLocalError f K y x₀ h i| ≤
      (M_D / 2 + M_Q * (x_f - x₀) ^ 2 / 12) * h ^ 2 := by
  have hx₀_xi : x₀ ≤ volterraNode x₀ h i := by
    simpa only [volterraNode_zero] using volterraNode_mono hh (Nat.zero_le i)
  exact (abs_explicitLocalError_le hy_sol hh hxi1 hy hy' hM_D hg hg' hg'' hM_Q).trans
    (add_quad_le_mul_sq hh ((abs_nonneg (g'' x₀)).trans (hM_Q x₀ ⟨le_refl x₀, hx₀_xi⟩)) hx₀_xi
      ((volterraNode_mono hh (Nat.le_succ i)).trans hxi1) hxi1)

/-- Uniform $O(h^2)$ bound on `implicitLocalError` across `[x₀, x_f]` with step-independent
constant `M_D / 2 + M_Q * (x_f - x₀) ^ 2 / 12`. -/
theorem abs_implicitLocalError_le_mul_sq
    {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ} {x₀ x_f h M_D M_Q : ℝ}
    {y y' y'' g' g'' : ℝ → ℝ} {i : ℕ}
    (hy_sol : IsVolterraIDESolutionOn f K x₀ x_f y)
    (hh : 0 ≤ h) (hxi1 : volterraNode x₀ h (i + 1) ≤ x_f)
    (hy : ∀ x ∈ Set.Icc x₀ x_f, HasDerivWithinAt y (y' x) (Set.Icc x₀ x_f) x)
    (hy' : ∀ x ∈ Set.Icc x₀ x_f, HasDerivWithinAt y' (y'' x) (Set.Icc x₀ x_f) x)
    (hM_D : ∀ x ∈ Set.Icc x₀ x_f, |y'' x| ≤ M_D)
    (hg : ∀ t ∈ Set.Icc x₀ (volterraNode x₀ h (i + 1)),
      HasDerivAt (fun s ↦ K (volterraNode x₀ h (i + 1)) (y s) s) (g' t) t)
    (hg' : ∀ t ∈ Set.Icc x₀ (volterraNode x₀ h (i + 1)), HasDerivAt g' (g'' t) t)
    (hg'' : IntervalIntegrable g'' MeasureTheory.volume x₀ (volterraNode x₀ h (i + 1)))
    (hM_Q : ∀ t ∈ Set.Icc x₀ (volterraNode x₀ h (i + 1)), |g'' t| ≤ M_Q) :
    |implicitLocalError f K y x₀ h i| ≤
      (M_D / 2 + M_Q * (x_f - x₀) ^ 2 / 12) * h ^ 2 := by
  have hx₀_xi1 : x₀ ≤ volterraNode x₀ h (i + 1) := by
    simpa only [volterraNode_zero] using volterraNode_mono hh (Nat.zero_le (i + 1))
  exact (abs_implicitLocalError_le hy_sol hh hxi1 hy hy' hM_D hg hg' hg'' hM_Q).trans
    (add_quad_le_mul_sq hh ((abs_nonneg (g'' x₀)).trans (hM_Q x₀ ⟨le_refl x₀, hx₀_xi1⟩))
      hx₀_xi1 hxi1 hxi1)

end ErrorsAndConsistency

end Papers.arxiv_2307_12196
