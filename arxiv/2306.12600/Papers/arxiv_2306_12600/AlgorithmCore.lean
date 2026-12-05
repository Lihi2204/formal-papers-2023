module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. C. Prentice, "Stability analysis of
   an implicit and explicit numerical method for Volterra integro-differential equations with
   kernel K(x,y(t),t)", arXiv:2306.12600 (v1), https://arxiv.org/abs/2306.12600, DOI:
   https://doi.org/10.15388/LMR.2025.44494. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.VolterraIntegroDiff.Basic
public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Volterra Integro-Differential Equations and Composite-Trapezium Algorithms (§1–§2)

Formalization of Sections 1 and 2 of J. S. C. Prentice, *"Stability analysis of an implicit and
explicit numerical method for Volterra integro-differential equations with kernel
$K(x, y(t), t)$"* (`arXiv:2306.12600`), under standard Lean axioms:

1. **Volterra IDEs (§1)**: `IsHigherOrderVolterraIDESol`, `IsFirstOrderVolterraIDESol`, `n = 1`
   equivalence for $y \in C^1([x_0, \infty))$, bridge to `MeasureTheory.IsVolterraIntegroDiffSolOn`,
   and witnesses `quadraticVolterraWitness_isFirstOrder` and
   `quadraticVolterraWitness_isVolterraIntegroDiffSolOn`.
2. **Equispaced mesh & composite trapezium rule (§2)**: `gridNode`, `trapeziumKernelSum`, exact
   bridge to `intervalIntegral.compositeTrapezoidal`, and $O(h^2)$ quadrature error bound.
3. **Implicit & explicit discretizations (§2)**: `IsImplicitVolterraStep`,
   `IsImplicitVolterraTrajectory`, `explicitVolterraNext`, `explicitVolterraSeq`, Banach
   contraction existence and uniqueness (`existsUnique_implicitVolterraTrajectory`), and concrete
   non-vacuity witness `existsUnique_implicitVolterraTrajectory_witness`.
-/

public section

open Filter MeasureTheory PaperLib Set
open scoped Nat NNReal Topology

namespace Papers.arxiv_2306_12600

/-! ### 1. Higher-Order and First-Order Volterra IDEs (§1) -/

section Section1Problem

/-- Solution predicate on `[x₀, ∞)` for `y⁽ⁿ⁾(x) = f(x, y(x)) + ∫ t in x₀..x, K(x, y(t), t)`. -/
def IsHigherOrderVolterraIDESol (n : ℕ) (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (x₀ : ℝ) (y : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ n y (Set.Ici x₀) ∧
    (∀ x, x₀ ≤ x → IntervalIntegrable (fun t ↦ K x (y t) t) MeasureTheory.volume x₀ x) ∧
    ∀ x, x₀ < x → iteratedDeriv n y x = f x (y x) + ∫ t in x₀..x, K x (y t) t

theorem isHigherOrderVolterraIDESol_def (n : ℕ) (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (x₀ : ℝ) (y : ℝ → ℝ) :
    IsHigherOrderVolterraIDESol n f K x₀ y = (ContDiffOn ℝ n y (Set.Ici x₀) ∧
      (∀ x, x₀ ≤ x → IntervalIntegrable (fun t ↦ K x (y t) t) MeasureTheory.volume x₀ x) ∧
      ∀ x, x₀ < x → iteratedDeriv n y x = f x (y x) + ∫ t in x₀..x, K x (y t) t) := by rfl

@[simp, grind =]
theorem isHigherOrderVolterraIDESol_iff (n : ℕ) (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (x₀ : ℝ) (y : ℝ → ℝ) :
    IsHigherOrderVolterraIDESol n f K x₀ y ↔ ContDiffOn ℝ n y (Set.Ici x₀) ∧
      (∀ x, x₀ ≤ x → IntervalIntegrable (fun t ↦ K x (y t) t) MeasureTheory.volume x₀ x) ∧
      ∀ x, x₀ < x → iteratedDeriv n y x = f x (y x) + ∫ t in x₀..x, K x (y t) t := by
  rw [isHigherOrderVolterraIDESol_def]

/-- Solution predicate for `y'(x) = f(x, y(x)) + ∫ t in x₀..x, K(x, y(t), t)` (`x > x₀`),
`y(x₀) = y₀`. -/
def IsFirstOrderVolterraIDESol (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (x₀ y₀ : ℝ) (y : ℝ → ℝ) : Prop :=
  y x₀ = y₀ ∧ ContinuousOn y (Set.Ici x₀) ∧
    (∀ x, x₀ ≤ x → IntervalIntegrable (fun t ↦ K x (y t) t) MeasureTheory.volume x₀ x) ∧
    ∀ x, x₀ < x → HasDerivAt y (f x (y x) + ∫ t in x₀..x, K x (y t) t) x

theorem isFirstOrderVolterraIDESol_def (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (x₀ y₀ : ℝ) (y : ℝ → ℝ) :
    IsFirstOrderVolterraIDESol f K x₀ y₀ y = (y x₀ = y₀ ∧ ContinuousOn y (Set.Ici x₀) ∧
      (∀ x, x₀ ≤ x → IntervalIntegrable (fun t ↦ K x (y t) t) MeasureTheory.volume x₀ x) ∧
      ∀ x, x₀ < x → HasDerivAt y (f x (y x) + ∫ t in x₀..x, K x (y t) t) x) := by rfl

@[simp, grind =]
theorem isFirstOrderVolterraIDESol_iff (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (x₀ y₀ : ℝ) (y : ℝ → ℝ) :
    IsFirstOrderVolterraIDESol f K x₀ y₀ y ↔ y x₀ = y₀ ∧ ContinuousOn y (Set.Ici x₀) ∧
      (∀ x, x₀ ≤ x → IntervalIntegrable (fun t ↦ K x (y t) t) MeasureTheory.volume x₀ x) ∧
      ∀ x, x₀ < x → HasDerivAt y (f x (y x) + ∫ t in x₀..x, K x (y t) t) x := by
  rw [isFirstOrderVolterraIDESol_def]

/-- On `[x₀, ∞)`, `ContDiffOn ℝ n y (Set.Ici x₀)` implies `HasDerivAt` for `iteratedDeriv k y`
at every interior point `x > x₀` when `k < n`. -/
theorem contDiffOn_Ici_hasDerivAt_iteratedDeriv {n k : ℕ} {x₀ x : ℝ} {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ n y (Set.Ici x₀)) (hkn : k < n) (hx : x₀ < x) :
    HasDerivAt (iteratedDeriv k y) (iteratedDeriv (k + 1) y x) x := by
  have hyOpen := hy.mono Ioi_subset_Ici_self
  have hdiff := hyOpen.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr hkn)
    isOpen_Ioi.uniqueDiffOn
  have heq : Set.EqOn (iteratedDerivWithin k y (Set.Ioi x₀)) (iteratedDeriv k y) (Set.Ioi x₀) :=
    iteratedDerivWithin_of_isOpen isOpen_Ioi
  rw [iteratedDeriv_succ]
  exact (((hdiff x hx).congr (fun z hz ↦ (heq hz).symm) (heq hx).symm).differentiableAt
    (isOpen_Ioi.mem_nhds hx)).hasDerivAt

/-- Equivalence between `IsFirstOrderVolterraIDESol` and `IsHigherOrderVolterraIDESol 1` for
`y ∈ C^1([x₀, ∞))`. -/
theorem isFirstOrderVolterraIDESol_iff_higherOrder_one {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    {x₀ y₀ : ℝ} {y : ℝ → ℝ} (hy : ContDiffOn ℝ 1 y (Set.Ici x₀)) :
    IsFirstOrderVolterraIDESol f K x₀ y₀ y ↔
      y x₀ = y₀ ∧ IsHigherOrderVolterraIDESol 1 f K x₀ y := by
  constructor
  · rintro ⟨hy0, _, hInt, hDeriv⟩
    exact ⟨hy0, hy, hInt, fun x hx ↦ by rw [iteratedDeriv_one]; exact (hDeriv x hx).deriv⟩
  · rintro ⟨hy0, hyC1, hInt, hIter⟩
    refine ⟨hy0, hyC1.continuousOn, hInt, fun x hx ↦ ?_⟩
    have hd := contDiffOn_Ici_hasDerivAt_iteratedDeriv hyC1 zero_lt_one hx
    rw [iteratedDeriv_zero, zero_add] at hd; rwa [hIter x hx] at hd

/-- Any `C^1` first-order Volterra IDE solution satisfies the `n = 1` higher-order equation. -/
theorem higherOrder_one_of_isFirstOrderVolterraIDESol {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    {x₀ y₀ : ℝ} {y : ℝ → ℝ} (hsol : IsFirstOrderVolterraIDESol f K x₀ y₀ y)
    (hy : ContDiffOn ℝ 1 y (Set.Ici x₀)) : IsHigherOrderVolterraIDESol 1 f K x₀ y :=
  ((isFirstOrderVolterraIDESol_iff_higherOrder_one hy).mp hsol).2

/-- Any `n = 1` higher-order Volterra IDE solution with `y x₀ = y₀` is a first-order solution. -/
theorem isFirstOrderVolterraIDESol_of_higherOrder_one {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    {x₀ y₀ : ℝ} {y : ℝ → ℝ} (hy0 : y x₀ = y₀)
    (hsol : IsHigherOrderVolterraIDESol 1 f K x₀ y) : IsFirstOrderVolterraIDESol f K x₀ y₀ y :=
  (isFirstOrderVolterraIDESol_iff_higherOrder_one hsol.1).mpr ⟨hy0, hsol⟩

/-- Concrete non-vacuity witness: `y(x) = x ^ 2 + 1` solves
`y'(x) = x + ∫ t in 0..x, (y(t) - t ^ 2)` with `y(0) = 1`. -/
theorem quadraticVolterraWitness_isFirstOrder :
    IsFirstOrderVolterraIDESol (fun x _ ↦ x) (fun _ u t ↦ u - t ^ 2) 0 1 (fun x ↦ x ^ 2 + 1) ∧
      IsHigherOrderVolterraIDESol 1 (fun x _ ↦ x) (fun _ u t ↦ u - t ^ 2) 0
        (fun x ↦ x ^ 2 + 1) := by
  have hyC1 : ContDiffOn ℝ 1 (fun x : ℝ ↦ x ^ 2 + 1) (Set.Ici 0) :=
    ((contDiff_id.pow 2).add contDiff_const).contDiffOn
  have hsol : IsFirstOrderVolterraIDESol (fun x _ ↦ x) (fun _ u t ↦ u - t ^ 2) 0 1
      (fun x ↦ x ^ 2 + 1) := by
    refine ⟨by norm_num, hyC1.continuousOn, fun _ _ ↦ by simp, fun x _ ↦ ?_⟩
    rw [show ∫ t in (0 : ℝ)..x, ((t ^ 2 + 1) - t ^ 2) = x by simp [intervalIntegral.integral_const]]
    convert ((hasDerivAt_pow 2 x).add_const (1 : ℝ)) using 1; ring
  exact ⟨hsol, higherOrder_one_of_isFirstOrderVolterraIDESol hsol hyC1⟩

/-- Bridge from `MeasureTheory.IsVolterraIntegroDiffSolOn` on `[x₀, ∞)` to
`IsFirstOrderVolterraIDESol`. -/
theorem isFirstOrderVolterraIDESol_of_isVolterraIntegroDiffSolOn
    {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ} {x₀ y₀ : ℝ} {y : ℝ → ℝ}
    (hsol : MeasureTheory.IsVolterraIntegroDiffSolOn f (fun x t u ↦ K x u t) x₀ y₀
      (Set.Ici x₀) y)
    (hInt : ∀ x, x₀ ≤ x → IntervalIntegrable (fun t ↦ K x (y t) t) MeasureTheory.volume x₀ x) :
    IsFirstOrderVolterraIDESol f K x₀ y₀ y := by
  refine ⟨hsol.apply_initial, hsol.continuousOn, hInt, fun x hx ↦ ?_⟩
  exact (hsol.hasDerivWithinAt hx.le).hasDerivAt (Ici_mem_nhds hx)

/-- Bridge from `IsFirstOrderVolterraIDESol` to `MeasureTheory.IsVolterraIntegroDiffSolOn` on
`[x₀, ∞)`, given the right-hand derivative at `x₀`. -/
theorem isVolterraIntegroDiffSolOn_of_isFirstOrderVolterraIDESol
    {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ} {x₀ y₀ : ℝ} {y : ℝ → ℝ}
    (hsol : IsFirstOrderVolterraIDESol f K x₀ y₀ y)
    (hderiv₀ : HasDerivWithinAt y (f x₀ y₀) (Set.Ici x₀) x₀) :
    MeasureTheory.IsVolterraIntegroDiffSolOn f (fun x t u ↦ K x u t) x₀ y₀ (Set.Ici x₀) y := by
  rw [MeasureTheory.isVolterraIntegroDiffSolOn_iff]
  rcases hsol with ⟨hy0, hcont, _, hderiv⟩
  refine ⟨hcont, hy0, fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with hxe | hlt
  · rw [← hxe, hy0, intervalIntegral.integral_same, add_zero]
    exact hderiv₀
  · exact (hderiv x hlt).hasDerivWithinAt

/-- Equivalence between `MeasureTheory.IsVolterraIntegroDiffSolOn` on `[x₀, ∞)` and
`IsFirstOrderVolterraIDESol` assuming kernel integrability and a right derivative at `x₀`. -/
theorem isVolterraIntegroDiffSolOn_iff_isFirstOrderVolterraIDESol
    {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ} {x₀ y₀ : ℝ} {y : ℝ → ℝ}
    (hInt : ∀ x, x₀ ≤ x → IntervalIntegrable (fun t ↦ K x (y t) t) MeasureTheory.volume x₀ x)
    (hderiv₀ : HasDerivWithinAt y (f x₀ y₀) (Set.Ici x₀) x₀) :
    MeasureTheory.IsVolterraIntegroDiffSolOn f (fun x t u ↦ K x u t) x₀ y₀ (Set.Ici x₀) y ↔
      IsFirstOrderVolterraIDESol f K x₀ y₀ y :=
  ⟨fun h ↦ isFirstOrderVolterraIDESol_of_isVolterraIntegroDiffSolOn h hInt,
    fun h ↦ isVolterraIntegroDiffSolOn_of_isFirstOrderVolterraIDESol h hderiv₀⟩

/-- Concrete non-vacuity witness for `MeasureTheory.IsVolterraIntegroDiffSolOn` on `[0, ∞)`:
`y(x) = x ^ 2 + 1` solves `y'(x) = x + ∫ t in 0..x, (y(t) - t ^ 2)` with `y(0) = 1`. -/
theorem quadraticVolterraWitness_isVolterraIntegroDiffSolOn :
    MeasureTheory.IsVolterraIntegroDiffSolOn
      (fun x _ ↦ x) (fun _ t u ↦ u - t ^ 2) 0 1 (Set.Ici 0) (fun x ↦ x ^ 2 + 1) := by
  refine isVolterraIntegroDiffSolOn_of_isFirstOrderVolterraIDESol
    quadraticVolterraWitness_isFirstOrder.1 ?_
  convert ((hasDerivAt_pow 2 (0 : ℝ)).add_const (1 : ℝ)).hasDerivWithinAt using 1
  norm_num

end Section1Problem

/-! ### 2. Equispaced Nodes, Composite Trapezium Sum, and Quadrature Bridge (§2) -/

section Section2GridAndQuadrature

/-- Equispaced grid node `xᵢ = x₀ + i * h`. -/
@[expose] def gridNode (x₀ h : ℝ) (i : ℕ) : ℝ := x₀ + (i : ℝ) * h

theorem gridNode_def (x₀ h : ℝ) (i : ℕ) : gridNode x₀ h i = x₀ + (i : ℝ) * h := rfl

@[simp, grind =]
theorem gridNode_zero (x₀ h : ℝ) : gridNode x₀ h 0 = x₀ := by simp [gridNode]

@[simp]
theorem gridNode_one (x₀ h : ℝ) : gridNode x₀ h 1 = x₀ + h := by simp [gridNode]

/-- Consecutive grid nodes advance by `h`. -/
theorem gridNode_succ (x₀ h : ℝ) (i : ℕ) : gridNode x₀ h (i + 1) = gridNode x₀ h i + h := by
  simp only [gridNode, Nat.cast_add, Nat.cast_one]; ring

/-- For `0 < h`, `gridNode x₀ h` is strictly monotone (`x₀ < x₁ < ... < x_N`). -/
theorem gridNode_strictMono {x₀ h : ℝ} (hh : 0 < h) : StrictMono (gridNode x₀ h) := by
  intro i j hij; simp only [gridNode]
  linarith [mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij : (i : ℝ) < (j : ℝ)) hh]

/-- For `0 ≤ h`, `gridNode x₀ h` is monotone. -/
theorem gridNode_mono {x₀ h : ℝ} (hh : 0 ≤ h) : Monotone (gridNode x₀ h) := by
  intro i j hij; simp only [gridNode]
  linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij : (i : ℝ) ≤ (j : ℝ)) hh]

/-- Partitioning `[x₀, xN]` into `N ≠ 0` equal subintervals places `x_N = xN`. -/
theorem gridNode_partition_end (x₀ xN : ℝ) {N : ℕ} (hN : N ≠ 0) :
    gridNode x₀ ((xN - x₀) / N) N = xN := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [gridNode_def, mul_div_cancel₀ _ hNR]; ring

/-- Partitioning `[x₀, xN]` with `x₀ < xN` into `N > 0` subintervals yields strictly increasing
nodes. -/
theorem gridNode_partition_strictMono (x₀ xN : ℝ) (hx : x₀ < xN) {N : ℕ} (hN : 0 < N) :
    StrictMono (gridNode x₀ ((xN - x₀) / N)) :=
  gridNode_strictMono (div_pos (sub_pos.mpr hx) (Nat.cast_pos.mpr hN))

/-- For `m ≠ 0`, `gridNode x₀ h j` agrees with `intervalIntegral.trapezoidalNode`. -/
theorem gridNode_eq_trapezoidalNode (x₀ h : ℝ) {m : ℕ} (hm : m ≠ 0) (j : ℕ) :
    gridNode x₀ h j = intervalIntegral.trapezoidalNode x₀ (gridNode x₀ h m) m j := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [intervalIntegral.trapezoidalNode_def, intervalIntegral.trapezoidalStep_def, gridNode_def,
    gridNode_def]; field_simp; ring

/-- Composite trapezium rule kernel sum on nodes `0..m`. -/
def trapeziumKernelSum (K : ℝ → ℝ → ℝ → ℝ) (x₀ h : ℝ) (m : ℕ) (xEval : ℝ) (y : ℕ → ℝ) : ℝ :=
  (∑ j ∈ Finset.range (m + 1), 2 * K xEval (y j) (gridNode x₀ h j)) -
    K xEval (y 0) (gridNode x₀ h 0) - K xEval (y m) (gridNode x₀ h m)

theorem trapeziumKernelSum_def (K : ℝ → ℝ → ℝ → ℝ) (x₀ h : ℝ) (m : ℕ) (xEval : ℝ) (y : ℕ → ℝ) :
    trapeziumKernelSum K x₀ h m xEval y =
      (∑ j ∈ Finset.range (m + 1), 2 * K xEval (y j) (gridNode x₀ h j)) -
        K xEval (y 0) (gridNode x₀ h 0) - K xEval (y m) (gridNode x₀ h m) := by rfl

@[simp, grind =]
theorem trapeziumKernelSum_zero (K : ℝ → ℝ → ℝ → ℝ) (x₀ h xEval : ℝ) (y : ℕ → ℝ) :
    trapeziumKernelSum K x₀ h 0 xEval y = 0 := by
  simp only [trapeziumKernelSum_def, zero_add, Finset.sum_range_one]; ring

theorem trapeziumKernelSum_one (K : ℝ → ℝ → ℝ → ℝ) (x₀ h xEval : ℝ) (y : ℕ → ℝ) :
    trapeziumKernelSum K x₀ h 1 xEval y =
      K xEval (y 0) (gridNode x₀ h 0) + K xEval (y 1) (gridNode x₀ h 1) := by
  simp only [trapeziumKernelSum_def, Finset.sum_range_succ]; ring

/-- At `m = 2`, `trapeziumKernelSum` equals `K₀ + 2 K₁ + K₂`. -/
theorem trapeziumKernelSum_two (K : ℝ → ℝ → ℝ → ℝ) (x₀ h xEval : ℝ) (y : ℕ → ℝ) :
    trapeziumKernelSum K x₀ h 2 xEval y = K xEval (y 0) (gridNode x₀ h 0) +
      2 * K xEval (y 1) (gridNode x₀ h 1) + K xEval (y 2) (gridNode x₀ h 2) := by
  simp only [trapeziumKernelSum_def, Finset.sum_range_succ]; ring

/-- One-step recurrence for `trapeziumKernelSum` at fixed `xEval`. -/
theorem trapeziumKernelSum_succ (K : ℝ → ℝ → ℝ → ℝ) (x₀ h : ℝ) (m : ℕ) (xEval : ℝ) (y : ℕ → ℝ) :
    trapeziumKernelSum K x₀ h (m + 1) xEval y = trapeziumKernelSum K x₀ h m xEval y +
      K xEval (y m) (gridNode x₀ h m) + K xEval (y (m + 1)) (gridNode x₀ h (m + 1)) := by
  simp only [trapeziumKernelSum_def, Finset.sum_range_succ]; ring

/-- Endpoint-and-interior decomposition of `trapeziumKernelSum` for `1 ≤ m`. -/
theorem trapeziumKernelSum_eq_endpoints_add_Ico (K : ℝ → ℝ → ℝ → ℝ) (x₀ h : ℝ) {m : ℕ}
    (hm : 1 ≤ m) (xEval : ℝ) (y : ℕ → ℝ) :
    trapeziumKernelSum K x₀ h m xEval y = K xEval (y 0) (gridNode x₀ h 0) +
      (∑ j ∈ Finset.Ico 1 m, 2 * K xEval (y j) (gridNode x₀ h j)) +
      K xEval (y m) (gridNode x₀ h m) := by
  rw [trapeziumKernelSum_def, Finset.sum_range_succ, ← Nat.Ico_zero_eq_range,
    Finset.sum_eq_sum_Ico_succ_bot hm]; ring

/-- Congruence of `trapeziumKernelSum` on prefixes `j ≤ m`. -/
theorem trapeziumKernelSum_congr {K : ℝ → ℝ → ℝ → ℝ} {x₀ h : ℝ} {m : ℕ} {xEval : ℝ}
    {y₁ y₂ : ℕ → ℝ} (hy : ∀ j, j ≤ m → y₁ j = y₂ j) :
    trapeziumKernelSum K x₀ h m xEval y₁ = trapeziumKernelSum K x₀ h m xEval y₂ := by
  simp only [trapeziumKernelSum_def]
  have hsum : ∑ j ∈ Finset.range (m + 1), 2 * K xEval (y₁ j) (gridNode x₀ h j) =
      ∑ j ∈ Finset.range (m + 1), 2 * K xEval (y₂ j) (gridNode x₀ h j) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hy j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  rw [hsum, hy 0 (Nat.zero_le m), hy m le_rfl]

/-- Updating `y` at index `i + 1` isolates `K xEval u (gridNode x₀ h (i + 1))`. -/
theorem trapeziumKernelSum_update_succ (K : ℝ → ℝ → ℝ → ℝ) (x₀ h : ℝ) (i : ℕ) (xEval : ℝ)
    (y : ℕ → ℝ) (u : ℝ) :
    trapeziumKernelSum K x₀ h (i + 1) xEval (Function.update y (i + 1) u) =
      trapeziumKernelSum K x₀ h i xEval y + K xEval (y i) (gridNode x₀ h i) +
        K xEval u (gridNode x₀ h (i + 1)) := by
  rw [trapeziumKernelSum_succ, trapeziumKernelSum_congr (y₁ := Function.update y (i + 1) u)
    (y₂ := y) fun j hj ↦ Function.update_of_ne (by omega) u y,
    Function.update_of_ne (by omega) u y, Function.update_self]

/-- Bridge between `(h / 2) * trapeziumKernelSum` and `intervalIntegral.compositeTrapezoidal` for
any interpolant `yCont` with `y j = yCont (gridNode x₀ h j)` on `j ≤ m` (`m ≥ 1`). -/
theorem half_mul_trapeziumKernelSum_eq_compositeTrapezoidal (K : ℝ → ℝ → ℝ → ℝ)
    (x₀ h : ℝ) {m : ℕ} (hm : 1 ≤ m) (xEval : ℝ) (y : ℕ → ℝ) (yCont : ℝ → ℝ)
    (hy : ∀ j, j ≤ m → y j = yCont (gridNode x₀ h j)) :
    (h / 2) * trapeziumKernelSum K x₀ h m xEval y =
      intervalIntegral.compositeTrapezoidal (fun t ↦ K xEval (yCont t) t)
        x₀ (gridNode x₀ h m) m := by
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  rw [trapeziumKernelSum_eq_endpoints_add_Ico K x₀ h hm,
    intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico _ _ _ hm0]
  have hstep : intervalIntegral.trapezoidalStep x₀ (gridNode x₀ h m) m = h := by
    rw [intervalIntegral.trapezoidalStep_def, gridNode_def]; field_simp; ring
  have hsum : ∑ k ∈ Finset.Ico 1 m, 2 * K xEval (y k) (gridNode x₀ h k) =
      2 * ∑ k ∈ Finset.Ico 1 m,
        K xEval (yCont (intervalIntegral.trapezoidalNode x₀ (gridNode x₀ h m) m k))
          (intervalIntegral.trapezoidalNode x₀ (gridNode x₀ h m) m k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [← gridNode_eq_trapezoidalNode x₀ h hm0 k, hy k (le_of_lt (Finset.mem_Ico.mp hk).2)]
  rw [hstep, hsum, hy 0 (Nat.zero_le m), hy m le_rfl, gridNode_zero]; ring

/-- $O(h^2)$ quadrature error bound for `(h / 2) * trapeziumKernelSum` via
`intervalIntegral.abs_integral_sub_compositeTrapezoidal_le`. -/
theorem abs_integral_sub_half_mul_trapeziumKernelSum_le
    {K : ℝ → ℝ → ℝ → ℝ} {x₀ h xEval M : ℝ} {m : ℕ} {y : ℕ → ℝ} {yCont g' g'' : ℝ → ℝ}
    (hh : 0 ≤ h) (hm : 1 ≤ m) (hy : ∀ j, j ≤ m → y j = yCont (gridNode x₀ h j))
    (hg : ∀ t ∈ Set.Icc x₀ (gridNode x₀ h m),
      HasDerivAt (fun s ↦ K xEval (yCont s) s) (g' t) t)
    (hg' : ∀ t ∈ Set.Icc x₀ (gridNode x₀ h m), HasDerivAt g' (g'' t) t)
    (hg'' : IntervalIntegrable g'' MeasureTheory.volume x₀ (gridNode x₀ h m))
    (hM : ∀ t ∈ Set.Icc x₀ (gridNode x₀ h m), |g'' t| ≤ M) :
    |(∫ t in x₀..gridNode x₀ h m, K xEval (yCont t) t) -
        (h / 2) * trapeziumKernelSum K x₀ h m xEval y| ≤
      M * (gridNode x₀ h m - x₀) * h ^ 2 / 12 := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
  have hab : x₀ ≤ gridNode x₀ h m := by simpa only [gridNode_zero] using gridNode_mono hh m.zero_le
  rw [half_mul_trapeziumKernelSum_eq_compositeTrapezoidal K x₀ h hm xEval y yCont hy]
  refine (intervalIntegral.abs_integral_sub_compositeTrapezoidal_le hab hm hg hg' hg'' hM).trans_eq
    ?_
  rw [gridNode_def]; field_simp; ring

end Section2GridAndQuadrature

/-! ### 3. Implicit and Explicit Algorithms & Banach Contraction (§2) -/

section Section2Algorithms

/-- Implicit step equation at index `i`. -/
def IsImplicitVolterraStep (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (x₀ h : ℝ)
    (y : ℕ → ℝ) (i : ℕ) : Prop :=
  y (i + 1) = y i + h * f (gridNode x₀ h (i + 1)) (y (i + 1)) +
    (h ^ 2 / 2) * trapeziumKernelSum K x₀ h (i + 1) (gridNode x₀ h (i + 1)) y

theorem isImplicitVolterraStep_def (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (x₀ h : ℝ)
    (y : ℕ → ℝ) (i : ℕ) :
    IsImplicitVolterraStep f K x₀ h y i = (y (i + 1) = y i +
      h * f (gridNode x₀ h (i + 1)) (y (i + 1)) +
      (h ^ 2 / 2) * trapeziumKernelSum K x₀ h (i + 1) (gridNode x₀ h (i + 1)) y) := by rfl

@[simp, grind =]
theorem isImplicitVolterraStep_iff (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (x₀ h : ℝ)
    (y : ℕ → ℝ) (i : ℕ) :
    IsImplicitVolterraStep f K x₀ h y i ↔ y (i + 1) = y i +
      h * f (gridNode x₀ h (i + 1)) (y (i + 1)) +
      (h ^ 2 / 2) * trapeziumKernelSum K x₀ h (i + 1) (gridNode x₀ h (i + 1)) y := by
  rw [isImplicitVolterraStep_def]

/-- First implicit step (`i = 0`) written explicitly in terms of `x₀` and `x₁`. -/
theorem isImplicitVolterraStep_zero_iff (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (x₀ h : ℝ)
    (y : ℕ → ℝ) :
    IsImplicitVolterraStep f K x₀ h y 0 ↔ y 1 = y 0 + h * f (gridNode x₀ h 1) (y 1) +
      (h ^ 2 / 2) * (K (gridNode x₀ h 1) (y 0) (gridNode x₀ h 0) +
        K (gridNode x₀ h 1) (y 1) (gridNode x₀ h 1)) := by
  rw [isImplicitVolterraStep_iff, trapeziumKernelSum_one]

/-- Second implicit step (`i = 1`) written explicitly in terms of `x₀, x₁, x₂`. -/
theorem isImplicitVolterraStep_one_iff (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (x₀ h : ℝ)
    (y : ℕ → ℝ) :
    IsImplicitVolterraStep f K x₀ h y 1 ↔ y 2 = y 1 + h * f (gridNode x₀ h 2) (y 2) +
      (h ^ 2 / 2) * (K (gridNode x₀ h 2) (y 0) (gridNode x₀ h 0) +
        2 * K (gridNode x₀ h 2) (y 1) (gridNode x₀ h 1) +
        K (gridNode x₀ h 2) (y 2) (gridNode x₀ h 2)) := by
  rw [isImplicitVolterraStep_iff, trapeziumKernelSum_two]

/-- Full trajectory predicate for the implicit Volterra algorithm with initial value `y₀`. -/
def IsImplicitVolterraTrajectory (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (x₀ y₀ h : ℝ) (y : ℕ → ℝ) : Prop :=
  y 0 = y₀ ∧ ∀ i : ℕ, IsImplicitVolterraStep f K x₀ h y i

theorem isImplicitVolterraTrajectory_def (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (x₀ y₀ h : ℝ) (y : ℕ → ℝ) :
    IsImplicitVolterraTrajectory f K x₀ y₀ h y =
      (y 0 = y₀ ∧ ∀ i : ℕ, IsImplicitVolterraStep f K x₀ h y i) := by rfl

@[simp, grind =]
theorem isImplicitVolterraTrajectory_iff (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (x₀ y₀ h : ℝ) (y : ℕ → ℝ) :
    IsImplicitVolterraTrajectory f K x₀ y₀ h y ↔
      y 0 = y₀ ∧ ∀ i : ℕ, IsImplicitVolterraStep f K x₀ h y i := by
  rw [isImplicitVolterraTrajectory_def]

/-- Explicit Volterra step update computing `y_{i+1}` from `y 0, ..., y i`. -/
noncomputable def explicitVolterraNext (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (x₀ h : ℝ)
    (y : ℕ → ℝ) (i : ℕ) : ℝ :=
  y i + h * f (gridNode x₀ h i) (y i) +
    (h ^ 2 / 2) * trapeziumKernelSum K x₀ h i (gridNode x₀ h i) y

theorem explicitVolterraNext_def (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (x₀ h : ℝ)
    (y : ℕ → ℝ) (i : ℕ) :
    explicitVolterraNext f K x₀ h y i = y i + h * f (gridNode x₀ h i) (y i) +
      (h ^ 2 / 2) * trapeziumKernelSum K x₀ h i (gridNode x₀ h i) y := by rfl

@[simp, grind =]
theorem explicitVolterraNext_zero (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (x₀ h : ℝ) (y : ℕ → ℝ) :
    explicitVolterraNext f K x₀ h y 0 = y 0 + h * f x₀ (y 0) := by
  rw [explicitVolterraNext_def, trapeziumKernelSum_zero, gridNode_zero]; ring

/-- `explicitVolterraNext` depends only on the prefix `y 0, ..., y i`. -/
theorem explicitVolterraNext_congr {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ} {x₀ h : ℝ}
    {y₁ y₂ : ℕ → ℝ} {i : ℕ} (hy : ∀ j, j ≤ i → y₁ j = y₂ j) :
    explicitVolterraNext f K x₀ h y₁ i = explicitVolterraNext f K x₀ h y₂ i := by
  simp only [explicitVolterraNext_def]; rw [hy i le_rfl, trapeziumKernelSum_congr hy]

/-- Sequence of iterates produced by the explicit algorithm starting at `y₀`. -/
noncomputable def explicitVolterraSeq (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (x₀ y₀ h : ℝ) (i : ℕ) : ℝ :=
  Nat.rec (motive := fun _ ↦ ℕ → ℝ) (fun _ ↦ y₀)
    (fun n prev k ↦ if k ≤ n then prev k else explicitVolterraNext f K x₀ h prev n) i i

private lemma explicitVolterraSeq_prefix_le (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (x₀ y₀ h : ℝ) {k n : ℕ} (hkn : k ≤ n) :
    Nat.rec (motive := fun _ ↦ ℕ → ℝ) (fun _ ↦ y₀)
        (fun m prev j ↦ if j ≤ m then prev j else explicitVolterraNext f K x₀ h prev m) n k =
      explicitVolterraSeq f K x₀ y₀ h k := by
  induction n with
  | zero => cases Nat.eq_zero_of_le_zero hkn; rfl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hkn with rfl | hlt
    · rfl
    · have hkm : k ≤ m := Nat.lt_succ_iff.mp hlt
      change (if k ≤ m then _ else _) = _; split_ifs; exact ih hkm

@[simp]
theorem explicitVolterraSeq_zero (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (x₀ y₀ h : ℝ) :
    explicitVolterraSeq f K x₀ y₀ h 0 = y₀ := by rfl

/-- Step recurrence for `explicitVolterraSeq`. -/
theorem explicitVolterraSeq_succ (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (x₀ y₀ h : ℝ) (i : ℕ) :
    explicitVolterraSeq f K x₀ y₀ h (i + 1) =
      explicitVolterraNext f K x₀ h (explicitVolterraSeq f K x₀ y₀ h) i := by
  dsimp only [explicitVolterraSeq]; simp only [Nat.not_succ_le_self i, ↓reduceIte]
  exact explicitVolterraNext_congr fun j hj ↦ explicitVolterraSeq_prefix_le f K x₀ y₀ h hj

@[simp]
theorem explicitVolterraSeq_one (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (x₀ y₀ h : ℝ) :
    explicitVolterraSeq f K x₀ y₀ h 1 = y₀ + h * f x₀ y₀ := by
  rw [explicitVolterraSeq_succ, explicitVolterraNext_zero, explicitVolterraSeq_zero]

/-- Second explicit step (`i = 2`) in terms of `y₀` and `y₁ = y₀ + h f(x₀, y₀)`. -/
theorem explicitVolterraSeq_two (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (x₀ y₀ h : ℝ) :
    let y₁ := explicitVolterraSeq f K x₀ y₀ h 1
    explicitVolterraSeq f K x₀ y₀ h 2 = y₁ + h * f (gridNode x₀ h 1) y₁ +
      (h ^ 2 / 2) * (K (gridNode x₀ h 1) y₀ x₀ + K (gridNode x₀ h 1) y₁ (gridNode x₀ h 1)) := by
  intro y₁
  rw [explicitVolterraSeq_succ, explicitVolterraNext_def, trapeziumKernelSum_one,
    explicitVolterraSeq_zero, gridNode_zero]

private noncomputable def implicitStepFixedPointMap (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (x₀ h : ℝ) (y : ℕ → ℝ) (i : ℕ) (u : ℝ) : ℝ :=
  y i + h * f (gridNode x₀ h (i + 1)) u + (h ^ 2 / 2) *
    trapeziumKernelSum K x₀ h (i + 1) (gridNode x₀ h (i + 1)) (Function.update y (i + 1) u)

private lemma isFixedPt_implicitStepFixedPointMap_iff (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (x₀ h : ℝ) (y : ℕ → ℝ) (i : ℕ) (u : ℝ) :
    Function.IsFixedPt (implicitStepFixedPointMap f K x₀ h y i) u ↔
      IsImplicitVolterraStep f K x₀ h (Function.update y (i + 1) u) i := by
  rw [Function.IsFixedPt, implicitStepFixedPointMap, isImplicitVolterraStep_iff,
    Function.update_self, Function.update_of_ne (by omega : i ≠ i + 1) u y]
  exact eq_comm

private lemma contractingWith_implicitStepFixedPointMap {f : ℝ → ℝ → ℝ}
    {K : ℝ → ℝ → ℝ → ℝ} {x₀ h Lf LK : ℝ} {y : ℕ → ℝ} {i : ℕ}
    (hf : ∀ u v : ℝ, |f (gridNode x₀ h (i + 1)) u - f (gridNode x₀ h (i + 1)) v| ≤ Lf * |u - v|)
    (hK : ∀ u v : ℝ, |K (gridNode x₀ h (i + 1)) u (gridNode x₀ h (i + 1)) -
        K (gridNode x₀ h (i + 1)) v (gridNode x₀ h (i + 1))| ≤ LK * |u - v|)
    (hcontr : |h| * Lf + (h ^ 2 / 2) * LK < 1) :
    ContractingWith (Real.toNNReal (|h| * Lf + (h ^ 2 / 2) * LK))
      (implicitStepFixedPointMap f K x₀ h y i) := by
  have hLf : 0 ≤ Lf := by simpa using le_trans (abs_nonneg _) (hf 0 1)
  have hLK : 0 ≤ LK := by simpa using le_trans (abs_nonneg _) (hK 0 1)
  have hnn : 0 ≤ |h| * Lf + (h ^ 2 / 2) * LK := by positivity
  refine ⟨by rw [← NNReal.coe_lt_one, Real.coe_toNNReal _ hnn]; exact hcontr, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul, Real.coe_toNNReal _ hnn]
  intro u v
  simp only [Real.dist_eq, implicitStepFixedPointMap, trapeziumKernelSum_update_succ]
  set x₁ := gridNode x₀ h (i + 1)
  rw [show (y i + h * f x₁ u + (h ^ 2 / 2) * (trapeziumKernelSum K x₀ h i x₁ y +
      K x₁ (y i) (gridNode x₀ h i) + K x₁ u x₁)) - (y i + h * f x₁ v +
      (h ^ 2 / 2) * (trapeziumKernelSum K x₀ h i x₁ y + K x₁ (y i) (gridNode x₀ h i) +
      K x₁ v x₁)) = h * (f x₁ u - f x₁ v) + (h ^ 2 / 2) * (K x₁ u x₁ - K x₁ v x₁) by ring]
  calc |h * (f x₁ u - f x₁ v) + (h ^ 2 / 2) * (K x₁ u x₁ - K x₁ v x₁)|
      ≤ |h * (f x₁ u - f x₁ v)| + |(h ^ 2 / 2) * (K x₁ u x₁ - K x₁ v x₁)| := abs_add_le _ _
    _ = |h| * |f x₁ u - f x₁ v| + (h ^ 2 / 2) * |K x₁ u x₁ - K x₁ v x₁| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg h) zero_le_two)]
    _ ≤ |h| * (Lf * |u - v|) + (h ^ 2 / 2) * (LK * |u - v|) := by
        gcongr <;> [exact hf u v; exact hK u v]
    _ = (|h| * Lf + (h ^ 2 / 2) * LK) * |u - v| := by ring

/-- **Existence and uniqueness of a single implicit step** via Banach contraction when
`|h| * Lf + (h ^ 2 / 2) * LK < 1`. -/
theorem existsUnique_implicitVolterraStep {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    {x₀ h Lf LK : ℝ} (y : ℕ → ℝ) (i : ℕ)
    (hf : ∀ u v : ℝ, |f (gridNode x₀ h (i + 1)) u - f (gridNode x₀ h (i + 1)) v| ≤ Lf * |u - v|)
    (hK : ∀ u v : ℝ, |K (gridNode x₀ h (i + 1)) u (gridNode x₀ h (i + 1)) -
        K (gridNode x₀ h (i + 1)) v (gridNode x₀ h (i + 1))| ≤ LK * |u - v|)
    (hcontr : |h| * Lf + (h ^ 2 / 2) * LK < 1) :
    ∃! u : ℝ, IsImplicitVolterraStep f K x₀ h (Function.update y (i + 1) u) i := by
  have hc := contractingWith_implicitStepFixedPointMap (y := y) (i := i) hf hK hcontr
  refine ⟨hc.fixedPoint _, ?_, fun u hu ↦ ?_⟩
  · dsimp only; rw [← isFixedPt_implicitStepFixedPointMap_iff]; exact hc.fixedPoint_isFixedPt
  · dsimp only at hu; rw [← isFixedPt_implicitStepFixedPointMap_iff] at hu
    exact hc.fixedPoint_unique hu

private noncomputable def implicitVolterraPrefixAux (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (x₀ y₀ h Lf LK : ℝ) (hf : ∀ i u v : ℝ, |f i u - f i v| ≤ Lf * |u - v|)
    (hK : ∀ i u v : ℝ, |K i u i - K i v i| ≤ LK * |u - v|)
    (hcontr : |h| * Lf + (h ^ 2 / 2) * LK < 1) : ℕ → ℕ → ℝ
  | 0 => fun _ ↦ y₀
  | n + 1 =>
    let prev := implicitVolterraPrefixAux f K x₀ y₀ h Lf LK hf hK hcontr n
    let hc := contractingWith_implicitStepFixedPointMap (y := prev) (i := n)
      (hf (gridNode x₀ h (n + 1))) (hK (gridNode x₀ h (n + 1))) hcontr
    fun k ↦ if k ≤ n then prev k else hc.fixedPoint _

private lemma implicitVolterraPrefixAux_le (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (x₀ y₀ h Lf LK : ℝ) (hf : ∀ i u v : ℝ, |f i u - f i v| ≤ Lf * |u - v|)
    (hK : ∀ i u v : ℝ, |K i u i - K i v i| ≤ LK * |u - v|)
    (hcontr : |h| * Lf + (h ^ 2 / 2) * LK < 1) {k n : ℕ} (hkn : k ≤ n) :
    implicitVolterraPrefixAux f K x₀ y₀ h Lf LK hf hK hcontr n k =
      implicitVolterraPrefixAux f K x₀ y₀ h Lf LK hf hK hcontr k k := by
  induction n with
  | zero => cases Nat.eq_zero_of_le_zero hkn; rfl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hkn with rfl | hlt
    · rfl
    · have hkm := Nat.lt_succ_iff.mp hlt; simp [implicitVolterraPrefixAux, hkm, ih hkm]

/-- **Global existence and uniqueness of the implicit trajectory** under uniform Lipschitz
bounds on `f` and `K(x, ·, x)` with `|h| * Lf + (h ^ 2 / 2) * LK < 1`. -/
theorem existsUnique_implicitVolterraTrajectory {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    (x₀ y₀ h Lf LK : ℝ) (hf : ∀ x u v : ℝ, |f x u - f x v| ≤ Lf * |u - v|)
    (hK : ∀ x u v : ℝ, |K x u x - K x v x| ≤ LK * |u - v|)
    (hcontr : |h| * Lf + (h ^ 2 / 2) * LK < 1) :
    ∃! y : ℕ → ℝ, IsImplicitVolterraTrajectory f K x₀ y₀ h y := by
  let seq := fun i ↦ implicitVolterraPrefixAux f K x₀ y₀ h Lf LK hf hK hcontr i i
  have hstep : ∀ i : ℕ, IsImplicitVolterraStep f K x₀ h seq i := fun i ↦ by
    let prev := implicitVolterraPrefixAux f K x₀ y₀ h Lf LK hf hK hcontr i
    let hc := contractingWith_implicitStepFixedPointMap (y := prev) (i := i)
      (hf (gridNode x₀ h (i + 1))) (hK (gridNode x₀ h (i + 1))) hcontr
    have hfp := (isFixedPt_implicitStepFixedPointMap_iff f K x₀ h prev i
      (hc.fixedPoint _)).mp hc.fixedPoint_isFixedPt
    have hagree : ∀ j, j ≤ i + 1 → Function.update prev (i + 1) (hc.fixedPoint _) j = seq j := by
      intro j hj; rcases Nat.lt_or_eq_of_le hj with hjlt | rfl
      · rw [Function.update_of_ne (Nat.ne_of_lt hjlt)]
        exact implicitVolterraPrefixAux_le f K x₀ y₀ h Lf LK hf hK hcontr (Nat.lt_succ_iff.mp hjlt)
      · rw [Function.update_self]; dsimp only [seq]
        simp [implicitVolterraPrefixAux, Nat.not_succ_le_self i, prev]
    rw [isImplicitVolterraStep_iff] at hfp ⊢
    rw [← hagree (i + 1) le_rfl, ← hagree i (Nat.le_succ i), ← trapeziumKernelSum_congr hagree]
    exact hfp
  refine ⟨seq, ⟨rfl, hstep⟩, fun y ⟨hy0, hyStep⟩ ↦ ?_⟩
  ext n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | i
    · exact hy0
    · have hprev : ∀ j, j ≤ i → y j = seq j := fun j hj ↦ ih j (Nat.lt_succ_of_le hj)
      have hu1 : IsImplicitVolterraStep f K x₀ h (Function.update seq (i + 1) (y (i + 1))) i := by
        rw [isImplicitVolterraStep_iff, Function.update_self,
          Function.update_of_ne (by omega : i ≠ i + 1) (y (i + 1)) seq]
        have hcongr : trapeziumKernelSum K x₀ h (i + 1) (gridNode x₀ h (i + 1))
              (Function.update seq (i + 1) (y (i + 1))) =
            trapeziumKernelSum K x₀ h (i + 1) (gridNode x₀ h (i + 1)) y :=
          trapeziumKernelSum_congr fun j hj ↦ by
            rcases Nat.lt_or_eq_of_le hj with hjlt | rfl
            · rw [Function.update_of_ne (Nat.ne_of_lt hjlt)]
              exact (hprev j (Nat.lt_succ_iff.mp hjlt)).symm
            · rw [Function.update_self]
        rw [hcongr, ← hprev i le_rfl]; exact hyStep i
      have hu2 : IsImplicitVolterraStep f K x₀ h (Function.update seq (i + 1) (seq (i + 1))) i :=
        by simpa [Function.update_eq_self] using hstep i
      obtain ⟨_, _, huniq⟩ := existsUnique_implicitVolterraStep seq i
        (hf (gridNode x₀ h (i + 1))) (hK (gridNode x₀ h (i + 1))) hcontr
      exact (huniq (y (i + 1)) hu1).trans (huniq (seq (i + 1)) hu2).symm

/-- Non-vacuity witness for `existsUnique_implicitVolterraTrajectory`: for `f(x, u) = -u / 2`,
`K(x, u, t) = -u / 2`, `x₀ = 0`, `y₀ = 1`, `h = 1 / 2`, a unique global implicit trajectory
exists (`|h| * (1/2) + (h^2 / 2) * (1/2) = 5 / 16 < 1`). -/
theorem existsUnique_implicitVolterraTrajectory_witness :
    ∃! y : ℕ → ℝ, IsImplicitVolterraTrajectory
      (fun _ u ↦ -(u / 2)) (fun _ u _ ↦ -(u / 2)) 0 1 (1 / 2) y := by
  refine existsUnique_implicitVolterraTrajectory 0 1 (1 / 2) (1 / 2) (1 / 2)
    (fun _ u v ↦ ?_) (fun _ u v ↦ ?_) (by norm_num)
  · rw [show -(u / 2) - -(v / 2) = -(1 / 2 : ℝ) * (u - v) by ring, abs_mul,
      abs_neg, abs_of_pos (by norm_num)]
  · rw [show -(u / 2) - -(v / 2) = -(1 / 2 : ℝ) * (u - v) by ring, abs_mul,
      abs_neg, abs_of_pos (by norm_num)]

end Section2Algorithms

end Papers.arxiv_2306_12600
