module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Hegland, Conrad J. Burden, and
   Zbigniew Stachurski, "Computing expected moments of the Rényi parking problem on the circle",
   arXiv:2301.12115 (2023-01-28), https://arxiv.org/abs/2301.12115. Original paper copyright (c)
   2023 Markus Hegland, Conrad J. Burden, and Zbigniew Stachurski, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Order.ProjIcc

/-!
# Block Lower-Triangular Delayed Volterra Integral Equations

This module formalizes the abstract delayed Volterra linear integral equation framework of
Section 4 of Hegland, Burden, and Stachurski. Given a
Banach space `E` over `ℝ`, a continuous linear operator kernel `M : ℝ → ℝ → E →L[ℝ] E`, and a
forcing term `g : ℝ → E`, the delayed Volterra operator `ℒ` acts by
`(ℒ u)(x) = (x - 1)⁻¹ • ∫ y in 0..(x - 1), M x y (u y)` for `x > 1` (and `0` for `x ≤ 1`),
and the integral equation `u = ℒ u + g` on `[1, ∞)` with `u(x) = 0` for `x < 1` admits a unique
solution constructed inductively across unit blocks `[0, 1), [1, 2], [2, 3], ...`.

## Main declarations

* `Papers.arxiv_2301_12115.delayedVolterraOp`: the delayed Volterra linear integral operator
  `ℒ`, together with its linearity lemmas `delayedVolterraOp_zero`,
  `delayedVolterraOp_add`, and `delayedVolterraOp_smul`.
* `Papers.arxiv_2301_12115.IsDelayedVolterraSol`: solution predicate combining `u x = 0` for
  `x < 1`, `u x = delayedVolterraOp M u x + g x` for `x ≥ 1`, and interval integrability of
  `y ↦ M x y (u y)` on `0..(x - 1)` for `x > 1`.
* `Papers.arxiv_2301_12115.isDelayedVolterraSol_eq_on_Icc_one_two`: closed-form base block
  `u x = g x` for `x ∈ [1, 2]`.
* `Papers.arxiv_2301_12115.isDelayedVolterraSol_step_Ioc`,
  `Papers.arxiv_2301_12115.isDelayedVolterraSol_step_Icc`,
  `Papers.arxiv_2301_12115.isDelayedVolterraSol_unique`,
  `Papers.arxiv_2301_12115.blockVolterraSol`,
  `Papers.arxiv_2301_12115.existsUnique_isDelayedVolterraSol`: block lower-triangular step
  formulas on `(k, k + 1]` (`k ≥ 1`) and `[k, k + 1]` (`k ≥ 2`) and unique existence via repeated
  block substitution.
* `Papers.arxiv_2301_12115.continuousOn_intervalIntegral_param`,
  `Papers.arxiv_2301_12115.isDelayedVolterraSol_continuousOn_Ici_one`: continuity of
  parameter-dependent interval integrals and of `u` on `[1, ∞)` when `g` is continuous on `[1, ∞)`
  and `M` is jointly continuous.
* `Papers.arxiv_2301_12115.contDiffOn_intervalIntegral_param`,
  `Papers.arxiv_2301_12115.contDiffOn_intervalIntegral_Icc`,
  `Papers.arxiv_2301_12115.isDelayedVolterraSol_contDiffOn_Ico_zero_one`,
  `Papers.arxiv_2301_12115.isDelayedVolterraSol_contDiffOn_Icc_of_piecewise`,
  `Papers.arxiv_2301_12115.isDelayedVolterraSol_contDiffOn_Icc`: piecewise `C^∞` regularity of
  parameter-dependent interval integrals and of `u` on `[0, 1)` and on every integer block
  `[k, k + 1]` for `k ≥ 1`.
* `Papers.arxiv_2301_12115.scalarVolterraKernel`,
  `Papers.arxiv_2301_12115.shiftVolterraKernel`: canonical scalar (`M(x, y) = 2 I`) and
  shift (`M(x, y) = A + B(x - y)`) kernels from Section 4.

## Source correspondence

* Section 4 (Equation (14), lines 326–342): abstract integral equation
  `u = ℒ u + g` on `[1, ∞)` with `u(x) = 0` for `x ∈ [0, 1)`, operator
  `(ℒ u)(x) = (x - 1)⁻¹ ∫₀^{x - 1} M(x, y) u(y) dy` for `x > 1`, and specializations
  `M(x, y) = 2` (scalar case) and `M(x, y) = I + Q(x - y)` (vector case) (`delayedVolterraOp`,
  `IsDelayedVolterraSol`, `scalarVolterraKernel`, `shiftVolterraKernel`).
* Section 4 (lines 343–353): base solution `u(x) = 0` on `[0, 1)` and `u(x) = g(x)` on `[1, 2)`
  (extending to `[1, 2]`), block lower-triangular step formula on `[k, k + 1]` (`k ≥ 2`),
  continuity on `[1, ∞)`, and piecewise `C^∞` smoothness on `[0, 1)` (`j = 1`) and `[k, k + 1]`
  (`j = k + 1 ≥ 2`) (`isDelayedVolterraSol_eq_on_Icc_one_two`, `isDelayedVolterraSol_step_Ioc`,
  `isDelayedVolterraSol_step_Icc`, `isDelayedVolterraSol_unique`,
  `isDelayedVolterraSol_continuousOn_Ici_one`, `isDelayedVolterraSol_contDiffOn_Ico_zero_one`,
  `isDelayedVolterraSol_contDiffOn_Icc`).

## Formalization notes

* Section 4 (line 353) states that `u` is `C^∞` on `[j - 1, j]` for `j = 1, 2, ...` and continuous
  on `[1, ∞)`. For `j = 1`, `[0, 1]` has `u(x) = 0` on `[0, 1)` and `u(1) = g(1)` (which is nonzero
  in the paper's applications, e.g. `u₁(1) = 1`), so `u` is `C^∞` on `[0, 1)` (`j = 1`) and `C^∞`
  on each closed block `[k, k + 1]` for `k ≥ 1` (`j ≥ 2`).
-/

public section

namespace Papers.arxiv_2301_12115

open scoped ContDiff Topology

section Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The delayed Volterra linear integral operator `ℒ` of Section 4, defined for
`x > 1` by `(ℒ u)(x) = (x - 1)⁻¹ • ∫ y in 0..(x - 1), M x y (u y)` and extended by `0` on
`(-∞, 1]`. -/
@[expose] noncomputable def delayedVolterraOp (M : ℝ → ℝ → E →L[ℝ] E) (u : ℝ → E) (x : ℝ) : E :=
  if 1 < x then (1 / (x - 1)) • ∫ y in (0 : ℝ)..(x - 1), M x y (u y) else 0

/-- Definitional unfolding of `delayedVolterraOp`. -/
theorem delayedVolterraOp_def (M : ℝ → ℝ → E →L[ℝ] E) (u : ℝ → E) :
    delayedVolterraOp M u =
      fun x ↦ if 1 < x then (1 / (x - 1)) • ∫ y in (0 : ℝ)..(x - 1), M x y (u y) else 0 := rfl

@[simp]
theorem delayedVolterraOp_of_le_one (M : ℝ → ℝ → E →L[ℝ] E) (u : ℝ → E) {x : ℝ} (hx : x ≤ 1) :
    delayedVolterraOp M u x = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)

/-- Evaluation of `delayedVolterraOp M u x` in the active region `1 < x`. -/
theorem delayedVolterraOp_of_one_lt (M : ℝ → ℝ → E →L[ℝ] E) (u : ℝ → E) {x : ℝ} (hx : 1 < x) :
    delayedVolterraOp M u x = (1 / (x - 1)) • ∫ y in (0 : ℝ)..(x - 1), M x y (u y) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

@[simp]
theorem delayedVolterraOp_zero (M : ℝ → ℝ → E →L[ℝ] E) :
    delayedVolterraOp M (0 : ℝ → E) = 0 := by
  ext x
  by_cases hx : 1 < x
  · simp [delayedVolterraOp_of_one_lt M _ hx]
  · simp [delayedVolterraOp_of_le_one M _ (not_lt.mp hx)]

/-- Additivity of the delayed Volterra operator `delayedVolterraOp M` on interval-integrable
functions. -/
theorem delayedVolterraOp_add (M : ℝ → ℝ → E →L[ℝ] E) {u₁ u₂ : ℝ → E}
    (h₁ : ∀ x > 1,
      IntervalIntegrable (fun y ↦ M x y (u₁ y)) MeasureTheory.volume 0 (x - 1))
    (h₂ : ∀ x > 1,
      IntervalIntegrable (fun y ↦ M x y (u₂ y)) MeasureTheory.volume 0 (x - 1)) :
    delayedVolterraOp M (u₁ + u₂) = delayedVolterraOp M u₁ + delayedVolterraOp M u₂ := by
  ext x
  by_cases hx : 1 < x
  · simp only [Pi.add_apply, delayedVolterraOp_of_one_lt M _ hx, map_add]
    rw [intervalIntegral.integral_add (h₁ x hx) (h₂ x hx), smul_add]
  · have hx' : x ≤ 1 := not_lt.mp hx
    simp [delayedVolterraOp_of_le_one M _ hx']

/-- Real scalar homogeneity of the delayed Volterra operator `delayedVolterraOp M`. -/
theorem delayedVolterraOp_smul (M : ℝ → ℝ → E →L[ℝ] E) (c : ℝ) (u : ℝ → E) :
    delayedVolterraOp M (c • u) = c • delayedVolterraOp M u := by
  ext x
  by_cases hx : 1 < x
  · simp only [Pi.smul_apply, delayedVolterraOp_of_one_lt M _ hx, map_smul]
    rw [intervalIntegral.integral_smul, smul_comm]
  · have hx' : x ≤ 1 := not_lt.mp hx
    simp [delayedVolterraOp_of_le_one M _ hx']

/-- Predicate expressing that `u : ℝ → E` solves the delayed Volterra integral equation
`u = ℒ u + g` on `[1, ∞)` with initial condition `u x = 0` for `x < 1` and interval-integrable
kernel integrand `y ↦ M x y (u y)` on `0..(x - 1)` for every `x > 1`. -/
@[expose] def IsDelayedVolterraSol (M : ℝ → ℝ → E →L[ℝ] E) (g u : ℝ → E) : Prop :=
  (∀ x < 1, u x = 0) ∧
    (∀ x ≥ 1, u x = delayedVolterraOp M u x + g x) ∧
    (∀ x > 1, IntervalIntegrable (fun y ↦ M x y (u y)) MeasureTheory.volume 0 (x - 1))

/-- Definitional unfolding of `IsDelayedVolterraSol`. -/
theorem isDelayedVolterraSol_def (M : ℝ → ℝ → E →L[ℝ] E) (g u : ℝ → E) :
    IsDelayedVolterraSol M g u ↔
      (∀ x < 1, u x = 0) ∧
        (∀ x ≥ 1, u x = delayedVolterraOp M u x + g x) ∧
        (∀ x > 1, IntervalIntegrable (fun y ↦ M x y (u y)) MeasureTheory.volume 0 (x - 1)) :=
  Iff.rfl

/-- Equivalence unfolding `IsDelayedVolterraSol`. -/
theorem isDelayedVolterraSol_iff (M : ℝ → ℝ → E →L[ℝ] E) (g u : ℝ → E) :
    IsDelayedVolterraSol M g u ↔
      (∀ x < 1, u x = 0) ∧
        (∀ x ≥ 1, u x = delayedVolterraOp M u x + g x) ∧
        (∀ x > 1, IntervalIntegrable (fun y ↦ M x y (u y)) MeasureTheory.volume 0 (x - 1)) :=
  Iff.rfl

/-! ### Block lower-triangular structure, closed-form base blocks, and unique existence -/

/-- Any solution `u` of `IsDelayedVolterraSol M g u` vanishes identically for `x < 1`. -/
theorem isDelayedVolterraSol_eq_zero_of_lt_one {M : ℝ → ℝ → E →L[ℝ] E} {g u : ℝ → E}
    (hu : IsDelayedVolterraSol M g u) {x : ℝ} (hx : x < 1) : u x = 0 :=
  hu.1 x hx

/-- On `[1, ∞)`, any solution `u` of `IsDelayedVolterraSol M g u` satisfies
`u x = delayedVolterraOp M u x + g x`. -/
theorem isDelayedVolterraSol_eq_delayedVolterraOp_add {M : ℝ → ℝ → E →L[ℝ] E} {g u : ℝ → E}
    (hu : IsDelayedVolterraSol M g u) {x : ℝ} (hx : 1 ≤ x) :
    u x = delayedVolterraOp M u x + g x :=
  hu.2.1 x hx

/-- For every `x > 1`, the kernel integrand `y ↦ M x y (u y)` of a solution `u` is
interval-integrable on `0..(x - 1)`. -/
theorem isDelayedVolterraSol_intervalIntegrable {M : ℝ → ℝ → E →L[ℝ] E} {g u : ℝ → E}
    (hu : IsDelayedVolterraSol M g u) {x : ℝ} (hx : 1 < x) :
    IntervalIntegrable (fun y ↦ M x y (u y)) MeasureTheory.volume 0 (x - 1) :=
  hu.2.2 x hx

/-- On `Set.Iio 1`, any solution `u` agrees with `0`. -/
theorem isDelayedVolterraSol_eq_zero_on_Iio_one {M : ℝ → ℝ → E →L[ℝ] E} {g u : ℝ → E}
    (hu : IsDelayedVolterraSol M g u) : Set.EqOn u 0 (Set.Iio 1) :=
  fun _ hx ↦ hu.1 _ hx

private lemma eq_on_Icc_one_two_of_volterra_eq {M : ℝ → ℝ → E →L[ℝ] E} {g u : ℝ → E}
    (hu0 : ∀ x < 1, u x = 0) (hu_eq : ∀ x ≥ 1, u x = delayedVolterraOp M u x + g x)
    {x : ℝ} (hx : x ∈ Set.Icc 1 2) : u x = g x := by
  rw [hu_eq x hx.1]
  suffices h0 : delayedVolterraOp M u x = 0 by rw [h0, zero_add]
  by_cases hx1 : x ≤ 1
  · exact delayedVolterraOp_of_le_one M u hx1
  · push Not at hx1
    rw [delayedVolterraOp_of_one_lt M u hx1]
    have hnonneg : (0 : ℝ) ≤ x - 1 := by linarith
    have hint0 : (∫ y in (0 : ℝ)..(x - 1), M x y (u y)) = ∫ y in (0 : ℝ)..(x - 1), (0 : E) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae1 : ∀ᵐ y ∂MeasureTheory.volume, y ≠ (1 : ℝ) := MeasureTheory.ae_iff.mpr (by simp)
      filter_upwards [hae1] with y hy1 hy_mem
      rw [Set.uIoc_of_le hnonneg] at hy_mem
      have hylt : y < 1 := lt_of_le_of_ne (hy_mem.2.trans (by linarith [hx.2])) hy1
      simp [hu0 y hylt]
    rw [hint0, intervalIntegral.integral_zero, smul_zero]

/-- Closed-form solution on the first active block `[1, 2]`: `u x = g x` for all `x ∈ [1, 2]`. -/
theorem isDelayedVolterraSol_eq_on_Icc_one_two {M : ℝ → ℝ → E →L[ℝ] E} {g u : ℝ → E}
    (hu : IsDelayedVolterraSol M g u) {x : ℝ} (hx : x ∈ Set.Icc 1 2) : u x = g x :=
  eq_on_Icc_one_two_of_volterra_eq hu.1 hu.2.1 hx

/-- Closed-form solution on `[1, 2)` (matching line 347 of the source paper). -/
theorem isDelayedVolterraSol_eq_on_Ico_one_two {M : ℝ → ℝ → E →L[ℝ] E} {g u : ℝ → E}
    (hu : IsDelayedVolterraSol M g u) {x : ℝ} (hx : x ∈ Set.Ico 1 2) : u x = g x :=
  isDelayedVolterraSol_eq_on_Icc_one_two hu ⟨hx.1, le_of_lt hx.2⟩

private lemma integral_kernel_congr_of_eqOn_Iio (M : ℝ → ℝ → E →L[ℝ] E) {u₁ u₂ : ℝ → E}
    {x : ℝ} (hx : 1 < x) (h : Set.EqOn u₁ u₂ (Set.Iio (x - 1))) :
    (∫ y in (0 : ℝ)..(x - 1), M x y (u₁ y)) = ∫ y in (0 : ℝ)..(x - 1), M x y (u₂ y) := by
  refine intervalIntegral.integral_congr_ae ?_
  have hae : ∀ᵐ y ∂MeasureTheory.volume, y ≠ x - 1 := MeasureTheory.ae_iff.mpr (by simp)
  filter_upwards [hae] with y hy_ne hy_mem
  rw [Set.uIoc_of_le (by linarith)] at hy_mem
  rw [h (lt_of_le_of_ne hy_mem.2 hy_ne)]

/-- `delayedVolterraOp M u x` depends only on the restriction of `u` to `Set.Iio (x - 1)`. -/
theorem delayedVolterraOp_congr_on_Iio (M : ℝ → ℝ → E →L[ℝ] E) {u₁ u₂ : ℝ → E} {x : ℝ}
    (h : Set.EqOn u₁ u₂ (Set.Iio (x - 1))) :
    delayedVolterraOp M u₁ x = delayedVolterraOp M u₂ x := by
  by_cases hx : 1 < x
  · rw [delayedVolterraOp_of_one_lt M u₁ hx, delayedVolterraOp_of_one_lt M u₂ hx,
      integral_kernel_congr_of_eqOn_Iio M hx h]
  · have hx' : x ≤ 1 := not_lt.mp hx
    rw [delayedVolterraOp_of_le_one M u₁ hx', delayedVolterraOp_of_le_one M u₂ hx']

/-- Recursive block lower-triangular step formula on `(k, k + 1]` for `k ≥ 1`: for
`x ∈ (k, k + 1]`, `u x` is expressed explicitly in terms of `u` on `[0, k]`. -/
theorem isDelayedVolterraSol_step_Ioc {M : ℝ → ℝ → E →L[ℝ] E} {g u : ℝ → E}
    (hu : IsDelayedVolterraSol M g u) {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Ioc (k : ℝ) (k + 1)) :
    u x = ((1 / (x - 1)) • ∫ y in (0 : ℝ)..(x - 1), M x y (u y)) + g x := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hx1 : 1 < x := lt_of_le_of_lt hk1 hx.1
  rw [hu.2.1 x (le_of_lt hx1), delayedVolterraOp_of_one_lt M u hx1]

private lemma step_Icc_of_volterra_eq {M : ℝ → ℝ → E →L[ℝ] E} {g u : ℝ → E}
    (hu_eq : ∀ x ≥ 1, u x = delayedVolterraOp M u x + g x) {k : ℕ} (hk : 2 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Icc (k : ℝ) (k + 1)) :
    u x = ((1 / (x - 1)) • ∫ y in (0 : ℝ)..(x - 1), M x y (u y)) + g x := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hx1 : 1 < x := by linarith [hx.1]
  rw [hu_eq x hx1.le, delayedVolterraOp_of_one_lt M u hx1]

/-- Block lower-triangular step formula on the closed block `[k, k + 1]` for `k ≥ 2`. -/
theorem isDelayedVolterraSol_step_Icc {M : ℝ → ℝ → E →L[ℝ] E} {g u : ℝ → E}
    (hu : IsDelayedVolterraSol M g u) {k : ℕ} (hk : 2 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Icc (k : ℝ) (k + 1)) :
    u x = ((1 / (x - 1)) • ∫ y in (0 : ℝ)..(x - 1), M x y (u y)) + g x :=
  step_Icc_of_volterra_eq hu.2.1 hk hx

/-- Global uniqueness of solutions to the delayed Volterra equation `IsDelayedVolterraSol M g`. -/
theorem isDelayedVolterraSol_unique {M : ℝ → ℝ → E →L[ℝ] E} {g u₁ u₂ : ℝ → E}
    (h₁ : IsDelayedVolterraSol M g u₁) (h₂ : IsDelayedVolterraSol M g u₂) (x : ℝ) :
    u₁ x = u₂ x := by
  suffices hnat : ∀ (n : ℕ) (z : ℝ), z < (n : ℝ) → u₁ z = u₂ z by
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact hnat n x hn
  intro n
  induction n with
  | zero =>
    intro z hz
    simp only [Nat.cast_zero] at hz
    have hz1 : z < 1 := by linarith
    rw [h₁.1 z hz1, h₂.1 z hz1]
  | succ n ih =>
    intro z hz
    by_cases hz1 : z < 1
    · rw [h₁.1 z hz1, h₂.1 z hz1]
    · push Not at hz1
      have hcongr : Set.EqOn u₁ u₂ (Set.Iio (z - 1)) := by
        intro y hy
        apply ih y
        have hsucc : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
        linarith [show y < z - 1 from hy]
      rw [h₁.2.1 z hz1, h₂.2.1 z hz1, delayedVolterraOp_congr_on_Iio M hcongr]

private noncomputable def blockVolterraSolAux (M : ℝ → ℝ → E →L[ℝ] E) (g : ℝ → E) :
    ℕ → ℝ → E
  | 0, _ => 0
  | n + 1, x =>
    if x < 1 then 0
    else delayedVolterraOp M (blockVolterraSolAux M g n) x + g x

private lemma blockVolterraSolAux_congr_of_le (M : ℝ → ℝ → E →L[ℝ] E) (g : ℝ → E) :
    ∀ {n m : ℕ}, n ≤ m → ∀ {x : ℝ}, x < (n : ℝ) →
      blockVolterraSolAux M g m x = blockVolterraSolAux M g n x
  | 0, m, _, x, hx => by
    simp only [Nat.cast_zero] at hx
    have hx1 : x < 1 := by linarith
    cases m with
    | zero => rfl
    | succ m => simp [blockVolterraSolAux, hx1]
  | n + 1, m, hnm, x, hx => by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hnm' : n ≤ m' := Nat.succ_le_succ_iff.mp hnm
    simp only [blockVolterraSolAux]
    split_ifs with hx1
    · rfl
    · refine congrArg (· + g x) (delayedVolterraOp_congr_on_Iio M fun y hy ↦ ?_)
      have hsucc : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      exact blockVolterraSolAux_congr_of_le M g hnm' (by linarith [show y < x - 1 from hy])

/-- Explicit block-recursive solution of `u = ℒ u + g` constructed by repeated substitution
across integer blocks (`blockVolterraSolAux M g (⌊max x 0⌋₊ + 1) x`). -/
noncomputable def blockVolterraSol (M : ℝ → ℝ → E →L[ℝ] E) (g : ℝ → E) (x : ℝ) : E :=
  blockVolterraSolAux M g (⌊max x 0⌋₊ + 1) x

private lemma blockVolterraSol_eq_zero_of_lt_one (M : ℝ → ℝ → E →L[ℝ] E) (g : ℝ → E)
    {x : ℝ} (hx : x < 1) : blockVolterraSol M g x = 0 := by
  simp [blockVolterraSol, blockVolterraSolAux, hx]

private lemma blockVolterraSol_eq_delayedVolterraOp_add (M : ℝ → ℝ → E →L[ℝ] E) (g : ℝ → E)
    {x : ℝ} (hx : 1 ≤ x) :
    blockVolterraSol M g x = delayedVolterraOp M (blockVolterraSol M g) x + g x := by
  set n := ⌊max x 0⌋₊
  have hxn : x < (n : ℝ) + 1 := by
    have hlt : max x 0 < (n : ℝ) + 1 := Nat.lt_floor_add_one (max x 0)
    exact lt_of_le_of_lt (le_max_left x 0) hlt
  have hnot_lt : ¬ x < 1 := not_lt.mpr hx
  have hval : blockVolterraSol M g x =
      delayedVolterraOp M (blockVolterraSolAux M g n) x + g x := by
    simp [blockVolterraSol, n, blockVolterraSolAux, hnot_lt]
  rw [hval]
  refine congrArg (· + g x) (delayedVolterraOp_congr_on_Iio M fun y hy ↦ ?_)
  have hyn : y < (n : ℝ) := by linarith [show y < x - 1 from hy]
  set m := ⌊max y 0⌋₊ + 1
  have hym : y < (m : ℝ) := by
    have hlt : max y 0 < (⌊max y 0⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (max y 0)
    have hm_cast : (m : ℝ) = (⌊max y 0⌋₊ : ℝ) + 1 := by simp [m]
    rw [hm_cast]
    exact lt_of_le_of_lt (le_max_left y 0) hlt
  rcases le_total n m with hnm | hmn
  · exact (blockVolterraSolAux_congr_of_le M g hnm hyn).symm
  · exact blockVolterraSolAux_congr_of_le M g hmn hym

end Operator

/-! ### Continuity on `[1, ∞)` -/

section Continuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private lemma intervalIntegrable_zero_one_of_eq_zero {u : ℝ → E}
    (hu0 : ∀ x < 1, u x = 0) :
    IntervalIntegrable u MeasureTheory.volume 0 1 := by
  refine (intervalIntegrable_const (c := (0 : E))).congr_ae ?_
  rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
  have hae1 : ∀ᵐ y ∂MeasureTheory.volume, y ≠ (1 : ℝ) := MeasureTheory.ae_iff.mpr (by simp)
  filter_upwards [hae1] with y hy1 hy_mem
  rw [Set.uIoc_of_le zero_le_one] at hy_mem
  exact (hu0 y (lt_of_le_of_ne hy_mem.2 hy1)).symm

omit [NormedSpace ℝ E] in
private lemma intervalIntegrable_zero_nat_of_continuousOn {u : ℝ → E}
    (hu0 : ∀ x < 1, u x = 0) {k : ℕ} (hk : 1 ≤ k)
    (hu_cont : ContinuousOn u (Set.Icc (1 : ℝ) k)) :
    IntervalIntegrable u MeasureTheory.volume 0 (k : ℝ) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact (intervalIntegrable_zero_one_of_eq_zero hu0).trans
    (hu_cont.intervalIntegrable_of_Icc hk1)

private lemma intervalIntegrable_kernel_apply {K : ℝ × ℝ → E →L[ℝ] E} {u : ℝ → E}
    {a b : ℝ} (hab : a ≤ b) (hK : Continuous K)
    (hu : IntervalIntegrable u MeasureTheory.volume a b) (x : ℝ) :
    IntervalIntegrable (fun y ↦ K (x, y) (u y)) MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hu ⊢
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (hK.comp (continuous_const.prodMk continuous_id)).continuousOn
  refine MeasureTheory.Integrable.mono' (hu.norm.const_mul (max C 0)) ?_ ?_
  · exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      ((hK.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.prodMk
        hu.aestronglyMeasurable)
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with y hy
    have hCy : ‖K (x, y)‖ ≤ max C 0 := (hC y ⟨le_of_lt hy.1, hy.2⟩).trans (le_max_left _ _)
    calc ‖K (x, y) (u y)‖ ≤ ‖K (x, y)‖ * ‖u y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ max C 0 * ‖u y‖ := mul_le_mul_of_nonneg_right hCy (norm_nonneg _)

private lemma continuousOn_intervalIntegral_fixed {K : ℝ × ℝ → E →L[ℝ] E} {u : ℝ → E}
    {c d : ℝ} {k : ℕ} (hK : Continuous K)
    (hu : IntervalIntegrable u MeasureTheory.volume 0 (k : ℝ)) :
    ContinuousOn (fun x ↦ ∫ y in (0 : ℝ)..(k : ℝ), K (x, y) (u y)) (Set.Icc c d) := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hk0] at hu
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Set.Icc c d ×ˢ Set.Icc (0 : ℝ) (k : ℝ)) hK.continuousOn
  set C₀ := max C 0
  intro x₀ _
  have hint_eq : ∀ x, (∫ y in (0 : ℝ)..(k : ℝ), K (x, y) (u y)) =
      ∫ y in Set.Ioc (0 : ℝ) (k : ℝ), K (x, y) (u y) :=
    fun x ↦ intervalIntegral.integral_of_le hk0
  simp_rw [hint_eq]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun y ↦ C₀ * ‖u y‖) ?_ ?_ (hu.norm.const_mul C₀) ?_
  · filter_upwards with x
    exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      ((hK.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.prodMk
        hu.aestronglyMeasurable)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with y hy
    have hKxy : ‖K (x, y)‖ ≤ C₀ :=
      (hC (x, y) ⟨hx, ⟨le_of_lt hy.1, hy.2⟩⟩).trans (le_max_left _ _)
    calc ‖K (x, y) (u y)‖ ≤ ‖K (x, y)‖ * ‖u y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C₀ * ‖u y‖ := mul_le_mul_of_nonneg_right hKxy (norm_nonneg _)
  · filter_upwards with y
    have hcont : Continuous (fun x ↦ K (x, y) (u y)) :=
      (hK.comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const
    exact hcont.continuousWithinAt

/-- Joint continuity of parameter-dependent interval integrals `x ↦ ∫ y in a..(φ x), F (x, y)`
on `[c, d]`. -/
theorem continuousOn_intervalIntegral_param {F : ℝ × ℝ → E} {φ : ℝ → ℝ}
    {c d a b : ℝ}
    (hF : ContinuousOn F (Set.Icc c d ×ˢ Set.Icc a b))
    (hφ : ContinuousOn φ (Set.Icc c d))
    (hφ_maps : Set.MapsTo φ (Set.Icc c d) (Set.Icc a b)) :
    ContinuousOn (fun x ↦ ∫ y in a..(φ x), F (x, y)) (Set.Icc c d) := by
  by_cases hcd : c ≤ d
  · obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF
    have hunif : UniformContinuousOn F (Set.Icc c d ×ˢ Set.Icc a b) :=
      (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF
    rw [Metric.continuousOn_iff]
    intro x₀ hx₀ ε hε
    set K := max (|φ x₀ - a| + 1) (max B 1)
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one
      ((le_max_right B 1).trans (le_max_right _ _))
    have hlen_le : |φ x₀ - a| ≤ K := (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
    have hB_le : max B 1 ≤ K := le_max_right _ _
    rw [Metric.uniformContinuousOn_iff] at hunif
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hunif (ε / (2 * K)) (by positivity)
    rw [Metric.continuousOn_iff] at hφ
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hφ x₀ hx₀ (ε / (2 * K)) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun x hx hdist ↦ ?_⟩
    have hdist₁ : dist x x₀ < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
    have hdist₂ : dist x x₀ < δ₂ := lt_of_lt_of_le hdist (min_le_right _ _)
    have hφx : φ x ∈ Set.Icc a b := hφ_maps hx
    have hφx₀ : φ x₀ ∈ Set.Icc a b := hφ_maps hx₀
    have hint_on : ∀ t ∈ Set.Icc c d, ∀ w ∈ Set.Icc a b,
        IntervalIntegrable (fun y ↦ F (t, y)) MeasureTheory.volume a w := by
      intro t ht w hw
      refine (hF.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ?_).intervalIntegrable
      rw [Set.uIcc_of_le hw.1] at hy
      exact ⟨ht, hy.1, hy.2.trans hw.2⟩
    have hint_x_x₀ := hint_on x hx (φ x₀) hφx₀
    have hint_x₀_x₀ := hint_on x₀ hx₀ (φ x₀) hφx₀
    have hint_tail :
        IntervalIntegrable (fun y ↦ F (x, y)) MeasureTheory.volume (φ x₀) (φ x) :=
      hint_x_x₀.symm.trans (hint_on x hx (φ x) hφx)
    have hsplit :
        (∫ y in a..(φ x), F (x, y)) - (∫ y in a..(φ x₀), F (x₀, y)) =
          (∫ y in a..(φ x₀), (F (x, y) - F (x₀, y))) +
            (∫ y in (φ x₀)..(φ x), F (x, y)) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_x_x₀ hint_tail,
        intervalIntegral.integral_sub hint_x_x₀ hint_x₀_x₀]
      abel
    rw [dist_eq_norm, hsplit]
    have hterm1 :
        ‖∫ y in a..(φ x₀), (F (x, y) - F (x₀, y))‖ ≤ (ε / (2 * K)) * |φ x₀ - a| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
      rw [Set.uIoc_of_le hφx₀.1] at hy
      have hyab : y ∈ Set.Icc a b := ⟨le_of_lt hy.1, hy.2.trans hφx₀.2⟩
      have hp_dist : dist (x, y) (x₀, y) < δ₁ := by
        simpa [Prod.dist_eq, dist_self] using hdist₁
      exact le_of_lt
        (by simpa [dist_eq_norm] using hδ₁ (x, y) ⟨hx, hyab⟩ (x₀, y) ⟨hx₀, hyab⟩ hp_dist)
    have hterm2 : ‖∫ y in (φ x₀)..(φ x), F (x, y)‖ ≤ max B 1 * |φ x - φ x₀| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
      have hyab : y ∈ Set.Icc a b :=
        Set.uIcc_subset_Icc hφx₀ hφx (Set.uIoc_subset_uIcc hy)
      exact (hB (x, y) ⟨hx, hyab⟩).trans (le_max_left _ _)
    have hφ_dist : |φ x - φ x₀| < ε / (2 * K) := by
      simpa [Real.dist_eq] using hδ₂ x hx hdist₂
    calc
      ‖(∫ y in a..(φ x₀), (F (x, y) - F (x₀, y))) + (∫ y in (φ x₀)..(φ x), F (x, y))‖
        ≤ ‖∫ y in a..(φ x₀), (F (x, y) - F (x₀, y))‖ +
            ‖∫ y in (φ x₀)..(φ x), F (x, y)‖ := norm_add_le _ _
      _ ≤ (ε / (2 * K)) * |φ x₀ - a| + max B 1 * |φ x - φ x₀| := add_le_add hterm1 hterm2
      _ < (ε / (2 * K)) * K + K * (ε / (2 * K)) := by
          have h1 : (ε / (2 * K)) * |φ x₀ - a| ≤ (ε / (2 * K)) * K :=
            mul_le_mul_of_nonneg_left hlen_le (by positivity)
          have h2 : max B 1 * |φ x - φ x₀| < K * (ε / (2 * K)) :=
            mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hB_le hφ_dist (abs_nonneg _) (by positivity)
          exact add_lt_add_of_le_of_lt h1 h2
      _ = ε := by field_simp [ne_of_gt hK_pos]; ring
  · simp [Set.Icc_eq_empty hcd]

private lemma continuousOn_Icc_one_of_volterra_eq {M : ℝ → ℝ → E →L[ℝ] E} {g u : ℝ → E}
    (hu0 : ∀ x < 1, u x = 0) (hu_eq : ∀ x ≥ 1, u x = delayedVolterraOp M u x + g x)
    (hg : ContinuousOn g (Set.Ici 1))
    (hM : Continuous (fun p : ℝ × ℝ ↦ M p.1 p.2)) :
    ∀ {k : ℕ}, 1 ≤ k → ContinuousOn u (Set.Icc (1 : ℝ) (k + 1 : ℝ)) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    have h12 : Set.Icc (1 : ℝ) ((1 : ℕ) + 1 : ℝ) = Set.Icc 1 2 := by norm_num
    rw [h12]
    refine (hg.mono fun (_ : ℝ) (hx : _ ∈ Set.Icc 1 2) ↦ hx.1).congr fun x hx ↦ ?_
    exact eq_on_Icc_one_two_of_volterra_eq hu0 hu_eq hx
  | succ k hk ih =>
    have hk_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have hsplit_set :
        Set.Icc (1 : ℝ) (((k + 1 : ℕ) : ℝ) + 1) =
          Set.Icc (1 : ℝ) ((k : ℝ) + 1) ∪ Set.Icc ((k : ℝ) + 1) (((k + 1 : ℕ) : ℝ) + 1) := by
      symm
      exact Set.Icc_union_Icc_eq_Icc (by linarith [show (1 : ℝ) ≤ k from by exact_mod_cast hk])
        (by linarith)
    rw [hsplit_set]
    refine ih.union_of_isClosed ?_ isClosed_Icc isClosed_Icc
    set S := Set.Icc ((k : ℝ) + 1) (((k + 1 : ℕ) : ℝ) + 1)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hu_int_k1 : IntervalIntegrable u MeasureTheory.volume 0 ((k : ℝ) + 1) := by
      rw [← hk_cast] at ih ⊢
      exact intervalIntegrable_zero_nat_of_continuousOn hu0 (by omega) ih
    have hk_mem : (k : ℝ) ∈ Set.uIcc (0 : ℝ) ((k : ℝ) + 1) :=
      Set.mem_uIcc.mpr (Or.inl ⟨Nat.cast_nonneg k, by linarith⟩)
    have hu_int_k : IntervalIntegrable u MeasureTheory.volume 0 (k : ℝ) :=
      hu_int_k1.mono_set (Set.uIcc_subset_uIcc_left hk_mem)
    have hF_cont :
        ContinuousOn (fun p : ℝ × ℝ ↦ M p.1 p.2 (u p.2))
          (S ×ˢ Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
      have hsub : Set.Icc (k : ℝ) ((k : ℝ) + 1) ⊆ Set.Icc (1 : ℝ) ((k : ℝ) + 1) :=
        fun _ hy ↦ ⟨hk1.trans hy.1, hy.2⟩
      exact hM.continuousOn.clm_apply ((ih.mono hsub).comp continuousOn_snd fun _ hp ↦ hp.2)
    have hφ_maps : Set.MapsTo (fun x : ℝ ↦ x - 1) S (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
      intro x hx
      refine ⟨by linarith [hx.1], ?_⟩
      linarith [hx.2, hk_cast]
    have hint_fixed_cont :
        ContinuousOn (fun x ↦ ∫ y in (0 : ℝ)..(k : ℝ), M x y (u y)) S :=
      continuousOn_intervalIntegral_fixed hM hu_int_k
    have hint_var_cont :
        ContinuousOn (fun x ↦ ∫ y in (k : ℝ)..(x - 1), M x y (u y)) S :=
      continuousOn_intervalIntegral_param hF_cont
        (continuousOn_id.sub continuousOn_const) hφ_maps
    have hint_total_cont :
        ContinuousOn (fun x ↦ ∫ y in (0 : ℝ)..(x - 1), M x y (u y)) S := by
      refine (hint_fixed_cont.add hint_var_cont).congr fun x hx ↦ ?_
      have h_int_x :
          IntervalIntegrable (fun y ↦ M x y (u y)) MeasureTheory.volume 0 ((k : ℝ) + 1) :=
        intervalIntegrable_kernel_apply (by linarith) hM hu_int_k1 x
      have hx_bounds : (k : ℝ) ≤ x - 1 ∧ x - 1 ≤ (k : ℝ) + 1 := hφ_maps hx
      have h_adj := intervalIntegral.integral_add_adjacent_intervals
        (h_int_x.mono_set (Set.uIcc_subset_uIcc_left hk_mem))
        (h_int_x.mono_set (Set.uIcc_subset_uIcc hk_mem
          (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, hx_bounds.2⟩))))
      exact h_adj.symm
    have h_inv_cont : ContinuousOn (fun x : ℝ ↦ (1 : ℝ) / (x - 1)) S :=
      continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun x hx ↦ by
        linarith [hx.1]
    have hg_S : ContinuousOn g S :=
      hg.mono fun (x : ℝ) (hx : x ∈ S) ↦
        Set.mem_Ici.mpr (by linarith [show (k : ℝ) + 1 ≤ x from hx.1])
    refine ((h_inv_cont.smul hint_total_cont).add hg_S).congr fun x hx ↦ ?_
    have hk_succ_ge2 : 2 ≤ k + 1 := by omega
    have hx_block : x ∈ Set.Icc (((k + 1 : ℕ) : ℝ)) (((k + 1 : ℕ) : ℝ) + 1) := by
      simpa [S, hk_cast] using hx
    exact step_Icc_of_volterra_eq hu_eq hk_succ_ge2 hx_block

/-- Continuity of `u` on `[1, k + 1]` for every integer `k ≥ 1`, proved by block induction. -/
theorem isDelayedVolterraSol_continuousOn_Icc_one {M : ℝ → ℝ → E →L[ℝ] E} {g u : ℝ → E}
    (hu : IsDelayedVolterraSol M g u) (hg : ContinuousOn g (Set.Ici 1))
    (hM : Continuous (fun p : ℝ × ℝ ↦ M p.1 p.2)) :
    ∀ {k : ℕ}, 1 ≤ k → ContinuousOn u (Set.Icc (1 : ℝ) (k + 1 : ℝ)) :=
  continuousOn_Icc_one_of_volterra_eq hu.1 hu.2.1 hg hM

/-- Continuity of `u` on the entire half-line `[1, ∞)` (`Set.Ici 1`, Section 4 line 353). -/
theorem isDelayedVolterraSol_continuousOn_Ici_one {M : ℝ → ℝ → E →L[ℝ] E} {g u : ℝ → E}
    (hu : IsDelayedVolterraSol M g u) (hg : ContinuousOn g (Set.Ici 1))
    (hM : Continuous (fun p : ℝ × ℝ ↦ M p.1 p.2)) :
    ContinuousOn u (Set.Ici 1) := by
  intro x hx
  obtain ⟨n, hn⟩ := exists_nat_gt x
  set k := max n 1
  have hk1 : 1 ≤ k := le_max_right n 1
  have hcont := isDelayedVolterraSol_continuousOn_Icc_one hu hg hM hk1
  have hx_lt : x < (k : ℝ) + 1 := by
    have hnk : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_left n 1
    linarith
  have hnhds : Set.Icc (1 : ℝ) ((k : ℝ) + 1) ∈ 𝓝[Set.Ici 1] x := by
    refine Filter.mem_of_superset
      (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hx_lt))) ?_
    intro y hy
    exact ⟨hy.1, le_of_lt hy.2⟩
  exact (hcont x ⟨hx, le_of_lt hx_lt⟩).mono_of_mem_nhdsWithin hnhds

/-- Continuity of `u` on `[1, ∞)` when `g` is globally continuous on `ℝ`. -/
theorem isDelayedVolterraSol_continuousOn_Ici_one_of_continuous {M : ℝ → ℝ → E →L[ℝ] E}
    {g u : ℝ → E} (hu : IsDelayedVolterraSol M g u) (hg : Continuous g)
    (hM : Continuous (fun p : ℝ × ℝ ↦ M p.1 p.2)) :
    ContinuousOn u (Set.Ici 1) :=
  isDelayedVolterraSol_continuousOn_Ici_one hu hg.continuousOn hM

/-- `blockVolterraSol M g` satisfies `IsDelayedVolterraSol M g` whenever `M` is jointly continuous
and `g` is continuous on `[1, ∞)`. -/
theorem isDelayedVolterraSol_blockVolterraSol (M : ℝ → ℝ → E →L[ℝ] E) (g : ℝ → E)
    (hM : Continuous (fun p : ℝ × ℝ ↦ M p.1 p.2)) (hg : ContinuousOn g (Set.Ici 1)) :
    IsDelayedVolterraSol M g (blockVolterraSol M g) := by
  refine ⟨fun _ hx ↦ blockVolterraSol_eq_zero_of_lt_one M g hx,
    fun _ hx ↦ blockVolterraSol_eq_delayedVolterraOp_add M g hx, fun x hx ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt x
  set k := max n 1
  have hk1 : 1 ≤ k := le_max_right n 1
  have hcont := continuousOn_Icc_one_of_volterra_eq
    (fun _ hy ↦ blockVolterraSol_eq_zero_of_lt_one M g hy)
    (fun _ hy ↦ blockVolterraSol_eq_delayedVolterraOp_add M g hy) hg hM hk1
  have hu_int_k1 :
      IntervalIntegrable (blockVolterraSol M g) MeasureTheory.volume 0 ((k : ℝ) + 1) := by
    have hk_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [← hk_cast] at hcont ⊢
    exact intervalIntegrable_zero_nat_of_continuousOn
      (fun _ hy ↦ blockVolterraSol_eq_zero_of_lt_one M g hy) (by omega) hcont
  have h_int_x : IntervalIntegrable (fun y ↦ M x y (blockVolterraSol M g y))
      MeasureTheory.volume 0 ((k : ℝ) + 1) :=
    intervalIntegrable_kernel_apply (by positivity) hM hu_int_k1 x
  have hnk : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_left n 1
  have hx_le : x - 1 ≤ (k : ℝ) + 1 := by linarith
  exact h_int_x.mono_set (Set.uIcc_subset_uIcc_left
    (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, hx_le⟩)))

/-- Unique existence of a global solution to the delayed Volterra integral equation
`IsDelayedVolterraSol M g` when `M` is jointly continuous and `g` is continuous on `[1, ∞)`. -/
theorem existsUnique_isDelayedVolterraSol (M : ℝ → ℝ → E →L[ℝ] E) (g : ℝ → E)
    (hM : Continuous (fun p : ℝ × ℝ ↦ M p.1 p.2)) (hg : ContinuousOn g (Set.Ici 1)) :
    ∃! u : ℝ → E, IsDelayedVolterraSol M g u :=
  ⟨blockVolterraSol M g, isDelayedVolterraSol_blockVolterraSol M g hM hg,
    fun _ hu ↦ funext fun x ↦ isDelayedVolterraSol_unique hu
      (isDelayedVolterraSol_blockVolterraSol M g hM hg) x⟩

end Continuity

/-! ### Piecewise `C^∞` regularity on integer blocks -/

section Smoothness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On the initial block `[0, 1)` (`j = 1`), any solution `u` vanishes identically and is
therefore smooth (`ContDiffOn ℝ ⊤ u (Set.Ico 0 1)`). -/
theorem isDelayedVolterraSol_contDiffOn_Ico_zero_one {M : ℝ → ℝ → E →L[ℝ] E} {g u : ℝ → E}
    (hu : IsDelayedVolterraSol M g u) :
    ContDiffOn ℝ ⊤ u (Set.Ico 0 1) :=
  contDiffOn_const.congr fun x hx ↦ hu.1 x hx.2

section CompleteSmoothness

private lemma hasDerivAt_kernel_fst {K : ℝ × ℝ → E →L[ℝ] E} (hK : ContDiff ℝ ∞ K) (x y : ℝ) :
    HasDerivAt (fun t ↦ K (t, y)) (fderiv ℝ K (x, y) (1, 0)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t, y)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  have h2 : HasFDerivAt K (fderiv ℝ K (x, y)) (x, y) :=
    (hK.differentiable (by simp) (x, y)).hasFDerivAt
  simpa [Function.comp_def] using h2.comp_hasDerivAt x h1

private lemma hasDerivAt_intervalIntegral_fixed {K : ℝ × ℝ → E →L[ℝ] E} {u : ℝ → E}
    {k : ℕ} (hK : ContDiff ℝ ∞ K)
    (hu_int : IntervalIntegrable u MeasureTheory.volume 0 (k : ℝ)) (x₀ : ℝ) :
    HasDerivAt (fun x ↦ ∫ y in (0 : ℝ)..(k : ℝ), K (x, y) (u y))
      (∫ y in (0 : ℝ)..(k : ℝ), fderiv ℝ K (x₀, y) (1, 0) (u y)) x₀ := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hu_ioc : MeasureTheory.IntegrableOn u (Set.Ioc (0 : ℝ) (k : ℝ)) MeasureTheory.volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hk0).mp hu_int
  set K₁ : ℝ × ℝ → E →L[ℝ] E := fun p ↦ fderiv ℝ K p (1, 0)
  have hK₁_cont : Continuous K₁ :=
    (hK.fderiv_right (m := ∞) (by simp)).continuous.clm_apply continuous_const
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Set.Icc (x₀ - 1) (x₀ + 1) ×ˢ Set.Icc (0 : ℝ) (k : ℝ)) hK₁_cont.continuousOn
  set C₀ := max C 0
  have hint_eq : ∀ x, (∫ y in (0 : ℝ)..(k : ℝ), K (x, y) (u y)) =
      ∫ y in Set.Ioc (0 : ℝ) (k : ℝ), K (x, y) (u y) :=
    fun x ↦ intervalIntegral.integral_of_le hk0
  have hint_eq₁ : (∫ y in (0 : ℝ)..(k : ℝ), K₁ (x₀, y) (u y)) =
      ∫ y in Set.Ioc (0 : ℝ) (k : ℝ), K₁ (x₀, y) (u y) :=
    intervalIntegral.integral_of_le hk0
  simp_rw [hint_eq]
  rw [hint_eq₁]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball x₀ 1)
    (F' := fun x y ↦ K₁ (x, y) (u y))
    (Metric.ball_mem_nhds x₀ zero_lt_one) ?_ ?_ ?_ ?_ (hu_ioc.norm.const_mul C₀) ?_).2
  · filter_upwards with x
    exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      ((hK.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.prodMk
        hu_ioc.aestronglyMeasurable)
  · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hk0).mp
      (intervalIntegrable_kernel_apply hk0 hK.continuous hu_int x₀))
  · exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      ((hK₁_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.prodMk
        hu_ioc.aestronglyMeasurable)
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with y hy x hx
    rw [Real.ball_eq_Ioo] at hx
    have hx_icc : x ∈ Set.Icc (x₀ - 1) (x₀ + 1) := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    have hK₁xy : ‖K₁ (x, y)‖ ≤ C₀ :=
      (hC (x, y) ⟨hx_icc, ⟨le_of_lt hy.1, hy.2⟩⟩).trans (le_max_left _ _)
    calc ‖K₁ (x, y) (u y)‖ ≤ ‖K₁ (x, y)‖ * ‖u y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C₀ * ‖u y‖ := mul_le_mul_of_nonneg_right hK₁xy (norm_nonneg _)
  · filter_upwards with y x _
    exact (ContinuousLinearMap.apply ℝ E (u y)).hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_kernel_fst hK x y)

private lemma contDiffOn_intervalIntegral_fixed {u : ℝ → E} {c d : ℝ} {k : ℕ} (hcd : c < d)
    (hu_int : IntervalIntegrable u MeasureTheory.volume 0 (k : ℝ)) :
    ∀ {K : ℝ × ℝ → E →L[ℝ] E}, ContDiff ℝ ∞ K →
      ContDiffOn ℝ ∞ (fun x ↦ ∫ y in (0 : ℝ)..(k : ℝ), K (x, y) (u y)) (Set.Icc c d) := by
  suffices hnat : ∀ (n : ℕ) {K : ℝ × ℝ → E →L[ℝ] E}, ContDiff ℝ ∞ K →
      ContDiffOn ℝ n (fun x ↦ ∫ y in (0 : ℝ)..(k : ℝ), K (x, y) (u y)) (Set.Icc c d) by
    intro K hK
    exact contDiffOn_infty.mpr fun n ↦ hnat n hK
  intro n
  induction n with
  | zero =>
    intro K hK
    rw [Nat.cast_zero, contDiffOn_zero]
    exact continuousOn_intervalIntegral_fixed hK.continuous hu_int
  | succ n ih =>
    intro K hK
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hcd)]
    refine ⟨fun x _ ↦
      (hasDerivAt_intervalIntegral_fixed hK hu_int x).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h WithTop.coe_ne_top, ?_⟩
    set K₁ : ℝ × ℝ → E →L[ℝ] E := fun p ↦ fderiv ℝ K p (1, 0)
    have hK₁ : ContDiff ℝ ∞ K₁ :=
      (hK.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    refine (ih hK₁).congr fun x hx ↦ ?_
    exact (hasDerivAt_intervalIntegral_fixed hK hu_int x).hasDerivWithinAt.derivWithin
      ((uniqueDiffOn_Icc hcd) x hx)

private lemma hasDerivWithinAt_intervalIntegral_const_upper {Φ Φ₁ : ℝ × ℝ → E}
    {c d a b v₀ : ℝ} (hv₀ : v₀ ∈ Set.Icc a b)
    (hΦ_cont : ContinuousOn Φ (Set.Icc c d ×ˢ Set.Icc a b))
    (hΦ₁_cont : ContinuousOn Φ₁ (Set.Icc c d ×ˢ Set.Icc a b))
    (hΦ_deriv : ∀ x ∈ Set.Icc c d, ∀ y ∈ Set.Icc a b,
      HasDerivWithinAt (fun t ↦ Φ (t, y)) (Φ₁ (x, y)) (Set.Icc c d) x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc c d) :
    HasDerivWithinAt (fun x ↦ ∫ y in a..v₀, Φ (x, y))
      (∫ y in a..v₀, Φ₁ (x₀, y)) (Set.Icc c d) x₀ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hΦ₁_cont
  set C₀ := max C 0
  have hmvt : ∀ x ∈ Set.Icc c d, ∀ y ∈ Set.Icc a b, ‖Φ (x, y) - Φ (x₀, y)‖ ≤ C₀ * ‖x - x₀‖ := by
    intro x hx y hy
    refine (convex_Icc c d).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ hΦ_deriv t ht y hy) (fun t ht ↦ (hC (t, y) ⟨ht, hy⟩).trans (le_max_left _ _))
      hx₀ hx
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hint_eq : ∀ x, (∫ y in a..v₀, Φ (x, y)) = ∫ y in Set.Ioc a v₀, Φ (x, y) :=
    fun x ↦ intervalIntegral.integral_of_le hv₀.1
  have hint_eq₁ : (∫ y in a..v₀, Φ₁ (x₀, y)) = ∫ y in Set.Ioc a v₀, Φ₁ (x₀, y) :=
    intervalIntegral.integral_of_le hv₀.1
  simp_rw [hint_eq]
  rw [hint_eq₁]
  have hslope_eq : ∀ x ∈ Set.Icc c d \ {x₀},
      slope (fun t ↦ ∫ y in Set.Ioc a v₀, Φ (t, y)) x₀ x =
        ∫ y in Set.Ioc a v₀, slope (fun t ↦ Φ (t, y)) x₀ x := by
    intro x hx
    simp only [slope_def_module]
    have hint_x : MeasureTheory.IntegrableOn (fun y ↦ Φ (x, y)) (Set.Ioc a v₀)
        MeasureTheory.volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hv₀.1).mp
        ((hΦ_cont.comp (continuousOn_const.prodMk continuousOn_id)
            fun (y : ℝ) (hy : y ∈ Set.Icc a v₀) ↦ ⟨hx.1, hy.1, hy.2.trans hv₀.2⟩
          ).intervalIntegrable_of_Icc hv₀.1)
    have hint_x₀ : MeasureTheory.IntegrableOn (fun y ↦ Φ (x₀, y)) (Set.Ioc a v₀)
        MeasureTheory.volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hv₀.1).mp
        ((hΦ_cont.comp (continuousOn_const.prodMk continuousOn_id)
            fun (y : ℝ) (hy : y ∈ Set.Icc a v₀) ↦ ⟨hx₀, hy.1, hy.2.trans hv₀.2⟩
          ).intervalIntegrable_of_Icc hv₀.1)
    rw [← MeasureTheory.integral_sub hint_x hint_x₀, ← MeasureTheory.integral_smul]
  refine Filter.Tendsto.congr' (f₁ := fun x ↦ ∫ y in Set.Ioc a v₀, slope (fun t ↦ Φ (t, y)) x₀ x)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ (hslope_eq x hx).symm)
    (MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ C₀) ?_ ?_ (MeasureTheory.integrableOn_const (by simp)) ?_)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hcont_y : ContinuousOn (fun y ↦ slope (fun t ↦ Φ (t, y)) x₀ x) (Set.Icc a v₀) := by
      simp only [slope_def_module]
      refine ((hΦ_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun (y : ℝ) (hy : y ∈ Set.Icc a v₀) ↦ ⟨hx.1, hy.1, hy.2.trans hv₀.2⟩).sub
        (hΦ_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun (y : ℝ) (hy : y ∈ Set.Icc a v₀) ↦ ⟨hx₀, hy.1, hy.2.trans hv₀.2⟩)).const_smul _
    exact (ContinuousOn.aestronglyMeasurable_of_isCompact hcont_y isCompact_Icc measurableSet_Icc)
      |>.mono_measure (MeasureTheory.Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with y hy
    have hyab : y ∈ Set.Icc a b := ⟨le_of_lt hy.1, hy.2.trans hv₀.2⟩
    simp only [slope_def_module, norm_smul, Real.norm_eq_abs, abs_inv]
    have hne : |x - x₀| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hx.2)
    calc |x - x₀|⁻¹ * ‖Φ (x, y) - Φ (x₀, y)‖
        ≤ |x - x₀|⁻¹ * (C₀ * ‖x - x₀‖) :=
          mul_le_mul_of_nonneg_left (hmvt x hx.1 y hyab) (inv_nonneg.mpr (abs_nonneg _))
      _ = C₀ := by rw [Real.norm_eq_abs]; field_simp [hne]
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with y hy
    have hyab : y ∈ Set.Icc a b := ⟨le_of_lt hy.1, hy.2.trans hv₀.2⟩
    exact hasDerivWithinAt_iff_tendsto_slope.mp (hΦ_deriv x₀ hx₀ y hyab)

variable [CompleteSpace E]

private lemma hasDerivWithinAt_intervalIntegral_upper {g : ℝ → E} {a b v₀ : ℝ}
    (hab : a < b) (hv₀ : v₀ ∈ Set.Icc a b) (hg : ContinuousOn g (Set.Icc a b)) :
    HasDerivWithinAt (fun w ↦ ∫ y in a..w, g y) (g v₀) (Set.Icc a b) v₀ := by
  set g_ext : ℝ → E := fun y ↦ g (Set.projIcc a b (le_of_lt hab) y : ℝ)
  have hg_ext_cont : Continuous g_ext :=
    hg.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun y ↦ (Set.projIcc a b (le_of_lt hab) y).2
  have hderiv : HasDerivAt (fun w ↦ ∫ y in a..w, g_ext y) (g_ext v₀) v₀ :=
    intervalIntegral.integral_hasDerivAt_right (hg_ext_cont.intervalIntegrable a v₀)
      (hg_ext_cont.stronglyMeasurableAtFilter _ _) hg_ext_cont.continuousAt
  have hv₀_eq : g_ext v₀ = g v₀ := by simp [g_ext, Set.projIcc_of_mem (le_of_lt hab) hv₀]
  have ha_mem : a ∈ Set.Icc a b := Set.left_mem_Icc.mpr (le_of_lt hab)
  rw [hv₀_eq] at hderiv
  refine hderiv.hasDerivWithinAt.congr (fun w hw ↦ ?_) ?_
  · refine intervalIntegral.integral_congr fun y hy ↦ ?_
    have hyab : y ∈ Set.Icc a b := Set.uIcc_subset_Icc ha_mem hw hy
    simp [g_ext, Set.projIcc_of_mem (le_of_lt hab) hyab]
  · refine intervalIntegral.integral_congr fun y hy ↦ ?_
    have hyab : y ∈ Set.Icc a b := Set.uIcc_subset_Icc ha_mem hv₀ hy
    simp [g_ext, Set.projIcc_of_mem (le_of_lt hab) hyab]

private lemma hasDerivWithinAt_intervalIntegral_param {Φ Φ₁ : ℝ × ℝ → E} {φ : ℝ → ℝ}
    {φ' : ℝ → ℝ} {c d a b : ℝ} (hab : a < b)
    (hΦ_cont : ContinuousOn Φ (Set.Icc c d ×ˢ Set.Icc a b))
    (hΦ₁_cont : ContinuousOn Φ₁ (Set.Icc c d ×ˢ Set.Icc a b))
    (hΦ_deriv : ∀ x ∈ Set.Icc c d, ∀ y ∈ Set.Icc a b,
      HasDerivWithinAt (fun t ↦ Φ (t, y)) (Φ₁ (x, y)) (Set.Icc c d) x)
    (hφ_maps : Set.MapsTo φ (Set.Icc c d) (Set.Icc a b))
    (hφ_deriv : ∀ x ∈ Set.Icc c d, HasDerivWithinAt φ (φ' x) (Set.Icc c d) x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc c d) :
    HasDerivWithinAt (fun x ↦ ∫ y in a..(φ x), Φ (x, y))
      ((∫ y in a..(φ x₀), Φ₁ (x₀, y)) + φ' x₀ • Φ (x₀, φ x₀)) (Set.Icc c d) x₀ := by
  have h1 : HasDerivWithinAt (fun x ↦ ∫ y in a..(φ x₀), Φ (x, y))
      (∫ y in a..(φ x₀), Φ₁ (x₀, y)) (Set.Icc c d) x₀ :=
    hasDerivWithinAt_intervalIntegral_const_upper (hφ_maps hx₀) hΦ_cont hΦ₁_cont hΦ_deriv hx₀
  have h2_outer : HasDerivWithinAt (fun w ↦ ∫ y in a..w, Φ (x₀, y))
      (Φ (x₀, φ x₀)) (Set.Icc a b) (φ x₀) :=
    hasDerivWithinAt_intervalIntegral_upper hab (hφ_maps hx₀)
      (hΦ_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hx₀, hy⟩)
  have h2 : HasDerivWithinAt (fun x ↦ (∫ y in a..(φ x), Φ (x₀, y)) - ∫ y in a..(φ x₀), Φ (x₀, y))
      (φ' x₀ • Φ (x₀, φ x₀)) (Set.Icc c d) x₀ :=
    (HasDerivWithinAt.scomp x₀ h2_outer (hφ_deriv x₀ hx₀) hφ_maps).sub_const _
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hΦ₁_cont
  set C₀ := max C 0
  have hmvt : ∀ x ∈ Set.Icc c d, ∀ y ∈ Set.Icc a b, ‖Φ (x, y) - Φ (x₀, y)‖ ≤ C₀ * |x - x₀| := by
    intro x hx y hy
    simpa [Real.norm_eq_abs] using (convex_Icc c d).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ hΦ_deriv t ht y hy) (fun t ht ↦ (hC (t, y) ⟨ht, hy⟩).trans (le_max_left _ _))
      hx₀ hx
  set R : ℝ → E := fun x ↦ ∫ y in (φ x₀)..(φ x), (Φ (x, y) - Φ (x₀, y))
  have hR : HasDerivWithinAt R 0 (Set.Icc c d) x₀ := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hR0 : R x₀ = 0 := by simp [R]
    have hbound : ∀ x ∈ Set.Icc c d \ {x₀}, ‖slope R x₀ x‖ ≤ C₀ * |φ x - φ x₀| := by
      intro x hx
      simp only [slope_def_module, hR0, sub_zero, norm_smul, Real.norm_eq_abs, abs_inv]
      have hne : |x - x₀| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hx.2)
      have hint_R : ‖R x‖ ≤ (C₀ * |x - x₀|) * |φ x - φ x₀| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
        have hyab : y ∈ Set.Icc a b :=
          Set.uIcc_subset_Icc (hφ_maps hx₀) (hφ_maps hx.1) (Set.uIoc_subset_uIcc hy)
        exact hmvt x hx.1 y hyab
      calc |x - x₀|⁻¹ * ‖R x‖
          ≤ |x - x₀|⁻¹ * ((C₀ * |x - x₀|) * |φ x - φ x₀|) :=
            mul_le_mul_of_nonneg_left hint_R (inv_nonneg.mpr (abs_nonneg _))
        _ = C₀ * |φ x - φ x₀| := by field_simp [hne]
    have htend0 : Filter.Tendsto (fun x ↦ C₀ * |φ x - φ x₀|)
        (𝓝[Set.Icc c d \ {x₀}] x₀) (𝓝 0) := by
      have hφ_cont := (hφ_deriv x₀ hx₀).continuousWithinAt.mono (Set.sdiff_subset (t := {x₀}))
      have hsub : Filter.Tendsto (fun x ↦ |φ x - φ x₀|)
          (𝓝[Set.Icc c d \ {x₀}] x₀) (𝓝 |φ x₀ - φ x₀|) :=
        (continuous_abs.tendsto _).comp (hφ_cont.sub tendsto_const_nhds)
      rw [sub_self, abs_zero] at hsub
      simpa using hsub.const_mul C₀
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Filter.eventually_of_mem self_mem_nhdsWithin hbound) htend0)
  have hsum : HasDerivWithinAt
      (fun x ↦ (∫ y in a..(φ x₀), Φ (x, y)) +
        ((∫ y in a..(φ x), Φ (x₀, y)) - ∫ y in a..(φ x₀), Φ (x₀, y)) + R x)
      ((∫ y in a..(φ x₀), Φ₁ (x₀, y)) + φ' x₀ • Φ (x₀, φ x₀) + 0) (Set.Icc c d) x₀ :=
    (h1.add h2).add hR
  rw [add_zero] at hsum
  refine hsum.congr (fun x hx ↦ ?_) ?_
  · have hint_on : ∀ t ∈ Set.Icc c d, ∀ w ∈ Set.Icc a b,
        IntervalIntegrable (fun y ↦ Φ (t, y)) MeasureTheory.volume a w := by
      intro t ht w hw
      refine (hΦ_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun y hy ↦ ?_).intervalIntegrable
      rw [Set.uIcc_of_le hw.1] at hy
      exact ⟨ht, hy.1, hy.2.trans hw.2⟩
    have hint1 := hint_on x hx (φ x₀) (hφ_maps hx₀)
    have hint2 := hint_on x₀ hx₀ (φ x₀) (hφ_maps hx₀)
    have hint5 : IntervalIntegrable (fun y ↦ Φ (x, y)) MeasureTheory.volume (φ x₀) (φ x) :=
      hint1.symm.trans (hint_on x hx (φ x) (hφ_maps hx))
    have hint6 : IntervalIntegrable (fun y ↦ Φ (x₀, y)) MeasureTheory.volume (φ x₀) (φ x) :=
      hint2.symm.trans (hint_on x₀ hx₀ (φ x) (hφ_maps hx))
    dsimp only [R]
    rw [intervalIntegral.integral_sub hint5 hint6,
      ← intervalIntegral.integral_add_adjacent_intervals hint1 hint5,
      ← intervalIntegral.integral_add_adjacent_intervals hint2 hint6]
    abel
  · simp [R]

/-- Smoothness (`C^∞`) of parameter-dependent interval integrals `x ↦ ∫ y in a..(φ x), Φ (x, y)`
on `[c, d]`. -/
theorem contDiffOn_intervalIntegral_param {c d a b : ℝ} (hcd : c < d) (hab : a < b) :
    ∀ {Φ : ℝ × ℝ → E} {φ : ℝ → ℝ},
      ContDiffOn ℝ ∞ Φ (Set.Icc c d ×ˢ Set.Icc a b) →
      ContDiffOn ℝ ∞ φ (Set.Icc c d) →
      Set.MapsTo φ (Set.Icc c d) (Set.Icc a b) →
      ContDiffOn ℝ ∞ (fun x ↦ ∫ y in a..(φ x), Φ (x, y)) (Set.Icc c d) := by
  suffices hnat : ∀ (n : ℕ) {Φ : ℝ × ℝ → E} {φ : ℝ → ℝ},
      ContDiffOn ℝ ∞ Φ (Set.Icc c d ×ˢ Set.Icc a b) →
      ContDiffOn ℝ ∞ φ (Set.Icc c d) →
      Set.MapsTo φ (Set.Icc c d) (Set.Icc a b) →
      ContDiffOn ℝ n (fun x ↦ ∫ y in a..(φ x), Φ (x, y)) (Set.Icc c d) by
    intro Φ φ hΦ hφ hφ_maps
    exact contDiffOn_infty.mpr fun n ↦ hnat n hΦ hφ hφ_maps
  intro n
  induction n with
  | zero =>
    intro Φ φ hΦ hφ hφ_maps
    rw [Nat.cast_zero, contDiffOn_zero]
    exact continuousOn_intervalIntegral_param hΦ.continuousOn hφ.continuousOn hφ_maps
  | succ n ih =>
    intro Φ φ hΦ hφ hφ_maps
    set S_prod := Set.Icc c d ×ˢ Set.Icc a b
    have hS_prod : UniqueDiffOn ℝ S_prod := (uniqueDiffOn_Icc hcd).prod (uniqueDiffOn_Icc hab)
    have hS_cd : UniqueDiffOn ℝ (Set.Icc c d) := uniqueDiffOn_Icc hcd
    set Φ₁ : ℝ × ℝ → E := fun p ↦ fderivWithin ℝ Φ S_prod p (1, 0)
    set φ' : ℝ → ℝ := derivWithin φ (Set.Icc c d)
    have hΦ₁ : ContDiffOn ℝ ∞ Φ₁ S_prod :=
      ((contDiffOn_infty_iff_fderivWithin hS_prod).mp hΦ).2.clm_apply contDiffOn_const
    have hφ' : ContDiffOn ℝ ∞ φ' (Set.Icc c d) :=
      ((contDiffOn_infty_iff_derivWithin hS_cd).mp hφ).2
    have hΦ_deriv : ∀ x ∈ Set.Icc c d, ∀ y ∈ Set.Icc a b,
        HasDerivWithinAt (fun t ↦ Φ (t, y)) (Φ₁ (x, y)) (Set.Icc c d) x := by
      intro x hx y hy
      have h1 : HasDerivWithinAt (fun t : ℝ ↦ (t, y)) ((1 : ℝ), (0 : ℝ)) (Set.Icc c d) x :=
        (hasDerivWithinAt_id x _).prodMk (hasDerivWithinAt_const x _ y)
      have h2 : HasFDerivWithinAt Φ (fderivWithin ℝ Φ S_prod (x, y)) S_prod (x, y) :=
        (hΦ.differentiableOn (by simp) (x, y) ⟨hx, hy⟩).hasFDerivWithinAt
      exact h2.comp_hasDerivWithinAt x h1
        fun _ ht ↦ show (_, y) ∈ Set.Icc c d ×ˢ Set.Icc a b from ⟨ht, hy⟩
    have hφ_deriv : ∀ x ∈ Set.Icc c d, HasDerivWithinAt φ (φ' x) (Set.Icc c d) x :=
      fun x hx ↦ (hφ.differentiableOn (by simp) x hx).hasDerivWithinAt
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin hS_cd]
    refine ⟨fun x hx ↦ (hasDerivWithinAt_intervalIntegral_param hab hΦ.continuousOn
      hΦ₁.continuousOn hΦ_deriv hφ_maps hφ_deriv hx).differentiableWithinAt,
      fun h ↦ absurd h WithTop.coe_ne_top, ?_⟩
    have hterm1 : ContDiffOn ℝ n (fun x ↦ ∫ y in a..(φ x), Φ₁ (x, y)) (Set.Icc c d) :=
      ih hΦ₁ hφ hφ_maps
    have hterm2 : ContDiffOn ℝ n (fun x ↦ φ' x • Φ (x, φ x)) (Set.Icc c d) := by
      have hpair : ContDiffOn ℝ ∞ (fun x ↦ (x, φ x)) (Set.Icc c d) :=
        contDiffOn_id.prodMk hφ
      have hcomp : ContDiffOn ℝ ∞ (fun x ↦ Φ (x, φ x)) (Set.Icc c d) :=
        hΦ.comp hpair fun x hx ↦ ⟨hx, hφ_maps hx⟩
      exact (hφ'.smul hcomp).of_le (by simp)
    refine (hterm1.add hterm2).congr fun x hx ↦ ?_
    exact (hasDerivWithinAt_intervalIntegral_param hab hΦ.continuousOn
      hΦ₁.continuousOn hΦ_deriv hφ_maps hφ_deriv hx).derivWithin (hS_cd x hx)

/-- Smoothness (`C^∞`) of fixed-limit parameter-dependent interval integrals
`x ↦ ∫ y in a..b, Φ (x, y)` on `[c, d]`. -/
theorem contDiffOn_intervalIntegral_Icc {c d a b : ℝ} (hcd : c < d) (hab : a < b)
    {Φ : ℝ × ℝ → E} (hΦ : ContDiffOn ℝ ∞ Φ (Set.Icc c d ×ˢ Set.Icc a b)) :
    ContDiffOn ℝ ∞ (fun x ↦ ∫ y in a..b, Φ (x, y)) (Set.Icc c d) :=
  contDiffOn_intervalIntegral_param hcd hab hΦ contDiffOn_const
    fun _ _ ↦ ⟨hab.le, le_rfl⟩

/-- Piecewise `C^∞` smoothness of `u` on every integer block `[k, k + 1]` (`k ≥ 1`) when `g` is
continuous on `[1, ∞)` and `C^∞` on each integer block `[k, k + 1]` (`k ≥ 1`) (Section 4
line 353). -/
theorem isDelayedVolterraSol_contDiffOn_Icc_of_piecewise {M : ℝ → ℝ → E →L[ℝ] E} {g u : ℝ → E}
    (hu : IsDelayedVolterraSol M g u) (hg_cont : ContinuousOn g (Set.Ici 1))
    (hg_smooth : ∀ {k : ℕ}, 1 ≤ k → ContDiffOn ℝ ∞ g (Set.Icc (k : ℝ) (k + 1 : ℝ)))
    (hM : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ M p.1 p.2)) :
    ∀ {k : ℕ}, 1 ≤ k → ContDiffOn ℝ ∞ u (Set.Icc (k : ℝ) (k + 1 : ℝ)) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    have h12 : Set.Icc ((1 : ℕ) : ℝ) ((1 : ℕ) + 1 : ℝ) = Set.Icc 1 2 := by norm_num
    rw [h12]
    have hg12 : ContDiffOn ℝ ∞ g (Set.Icc ((1 : ℕ) : ℝ) ((1 : ℕ) + 1 : ℝ)) :=
      hg_smooth (by omega : 1 ≤ 1)
    rw [h12] at hg12
    exact hg12.congr fun x hx ↦ isDelayedVolterraSol_eq_on_Icc_one_two hu hx
  | succ k hk ih =>
    have hk_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    set S := Set.Icc ((k : ℝ) + 1) (((k + 1 : ℕ) : ℝ) + 1)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hS_lt : (k : ℝ) + 1 < ((k + 1 : ℕ) : ℝ) + 1 := by linarith [hk_cast]
    have hblock_lt : (k : ℝ) < (k : ℝ) + 1 := by linarith
    have hu_cont_Icc1 : ContinuousOn u (Set.Icc (1 : ℝ) ((k : ℝ) + 1)) :=
      isDelayedVolterraSol_continuousOn_Icc_one hu hg_cont hM.continuous hk
    rw [← hk_cast] at hu_cont_Icc1
    have hu_int_k1 : IntervalIntegrable u MeasureTheory.volume 0 ((k : ℝ) + 1) := by
      rw [← hk_cast]
      exact intervalIntegrable_zero_nat_of_continuousOn hu.1 (by omega) hu_cont_Icc1
    have hk_mem : (k : ℝ) ∈ Set.uIcc (0 : ℝ) ((k : ℝ) + 1) :=
      Set.mem_uIcc.mpr (Or.inl ⟨Nat.cast_nonneg k, by linarith⟩)
    have hu_int_k : IntervalIntegrable u MeasureTheory.volume 0 (k : ℝ) :=
      hu_int_k1.mono_set (Set.uIcc_subset_uIcc_left hk_mem)
    have hF_smooth :
        ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ M p.1 p.2 (u p.2))
          (S ×ˢ Set.Icc (k : ℝ) ((k : ℝ) + 1)) :=
      (hM.contDiffOn).clm_apply (ih.comp contDiffOn_snd fun _ hp ↦ hp.2)
    have hφ_maps : Set.MapsTo (fun x : ℝ ↦ x - 1) S (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
      intro x hx
      refine ⟨by linarith [hx.1], ?_⟩
      linarith [hx.2, hk_cast]
    have hint_fixed_smooth :
        ContDiffOn ℝ ∞ (fun x ↦ ∫ y in (0 : ℝ)..(k : ℝ), M x y (u y)) S :=
      contDiffOn_intervalIntegral_fixed hS_lt hu_int_k hM
    have hint_var_smooth :
        ContDiffOn ℝ ∞ (fun x ↦ ∫ y in (k : ℝ)..(x - 1), M x y (u y)) S :=
      contDiffOn_intervalIntegral_param hS_lt hblock_lt hF_smooth
        (contDiffOn_id.sub contDiffOn_const) hφ_maps
    have hint_total_smooth :
        ContDiffOn ℝ ∞ (fun x ↦ ∫ y in (0 : ℝ)..(x - 1), M x y (u y)) S := by
      refine (hint_fixed_smooth.add hint_var_smooth).congr fun x hx ↦ ?_
      have h_int_x :
          IntervalIntegrable (fun y ↦ M x y (u y)) MeasureTheory.volume 0 ((k : ℝ) + 1) :=
        intervalIntegrable_kernel_apply (by linarith) hM.continuous hu_int_k1 x
      have hx_bounds : (k : ℝ) ≤ x - 1 ∧ x - 1 ≤ (k : ℝ) + 1 := hφ_maps hx
      have h_adj := intervalIntegral.integral_add_adjacent_intervals
        (h_int_x.mono_set (Set.uIcc_subset_uIcc_left hk_mem))
        (h_int_x.mono_set (Set.uIcc_subset_uIcc hk_mem
          (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, hx_bounds.2⟩))))
      exact h_adj.symm
    have h_inv_smooth : ContDiffOn ℝ ∞ (fun x : ℝ ↦ (1 : ℝ) / (x - 1)) S :=
      contDiffOn_const.div (contDiffOn_id.sub contDiffOn_const) fun x hx ↦ by
        linarith [hx.1]
    have hg_S : ContDiffOn ℝ ∞ g S := by
      simpa [S, hk_cast] using hg_smooth (by omega : 1 ≤ k + 1)
    have hres : ContDiffOn ℝ ∞ u S := by
      refine ((h_inv_smooth.smul hint_total_smooth).add hg_S).congr fun x hx ↦ ?_
      have hk_succ_ge2 : 2 ≤ k + 1 := by omega
      have hx_block : x ∈ Set.Icc (((k + 1 : ℕ) : ℝ)) (((k + 1 : ℕ) : ℝ) + 1) := by
        simpa [S, hk_cast] using hx
      exact isDelayedVolterraSol_step_Icc hu hk_succ_ge2 hx_block
    simpa [S, hk_cast] using hres

/-- Piecewise `C^∞` smoothness of `u` on every integer block `[k, k + 1]` for `k ≥ 1`
(Section 4 line 353). -/
theorem isDelayedVolterraSol_contDiffOn_Icc {M : ℝ → ℝ → E →L[ℝ] E} {g u : ℝ → E}
    (hu : IsDelayedVolterraSol M g u) (hg : ContDiffOn ℝ ∞ g (Set.Ici 1))
    (hM : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ M p.1 p.2)) :
    ∀ {k : ℕ}, 1 ≤ k → ContDiffOn ℝ ∞ u (Set.Icc (k : ℝ) (k + 1 : ℝ)) :=
  isDelayedVolterraSol_contDiffOn_Icc_of_piecewise hu hg.continuousOn
    (fun {k} hk ↦ hg.mono fun _ hx ↦ by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      exact hk1.trans hx.1)
    hM

/-- Piecewise `C^∞` smoothness of `u` on `[k, k + 1]` (`k ≥ 1`) when `g` and `M` are globally
`ContDiff ℝ ⊤`. -/
theorem isDelayedVolterraSol_contDiffOn_Icc_of_contDiff {M : ℝ → ℝ → E →L[ℝ] E} {g u : ℝ → E}
    (hu : IsDelayedVolterraSol M g u) (hg : ContDiff ℝ ⊤ g)
    (hM : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ M p.1 p.2))
    {k : ℕ} (hk : 1 ≤ k) :
    ContDiffOn ℝ ∞ u (Set.Icc (k : ℝ) (k + 1 : ℝ)) :=
  isDelayedVolterraSol_contDiffOn_Icc hu (hg.contDiffOn.of_le le_top) (hM.of_le le_top) hk

end CompleteSmoothness

end Smoothness

/-! ### Scalar and shift-kernel specializations from Section 4 -/

section Kernels

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The scalar delayed Volterra kernel `M(x, y) = 2 • id` from Section 4 line 341
(governing the expected count `u₁` and expected pair cosine sum `u₃`). -/
@[expose] noncomputable def scalarVolterraKernel : ℝ → ℝ → E →L[ℝ] E :=
  fun _ _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ E

/-- Definitional unfolding of `scalarVolterraKernel`. -/
theorem scalarVolterraKernel_def :
    scalarVolterraKernel E = fun _ _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ E := rfl

@[simp, grind =]
theorem scalarVolterraKernel_apply (x y : ℝ) (v : E) :
    scalarVolterraKernel E x y v = (2 : ℝ) • v := by
  simp [scalarVolterraKernel]

/-- Joint `C^∞` smoothness of `scalarVolterraKernel E`. -/
theorem contDiff_scalarVolterraKernel :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ scalarVolterraKernel E p.1 p.2) :=
  contDiff_const

/-- Joint continuity of `scalarVolterraKernel E`. -/
theorem continuous_scalarVolterraKernel :
    Continuous (fun p : ℝ × ℝ ↦ scalarVolterraKernel E p.1 p.2) :=
  continuous_const

end Kernels

section ShiftKernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Shift-invariant delayed Volterra kernel `M(x, y) = A + B(x - y)` generalizing the vector
kernel `M(x, y) = I + Q(x - y)` from Section 4 line 339. -/
@[expose] noncomputable def shiftVolterraKernel (A : E →L[ℝ] E) (B : ℝ → E →L[ℝ] E)
    (x y : ℝ) : E →L[ℝ] E :=
  A + B (x - y)

/-- Definitional unfolding of `shiftVolterraKernel`. -/
theorem shiftVolterraKernel_def (A : E →L[ℝ] E) (B : ℝ → E →L[ℝ] E) :
    shiftVolterraKernel A B = fun x y ↦ A + B (x - y) := rfl

@[simp, grind =]
theorem shiftVolterraKernel_apply (A : E →L[ℝ] E) (B : ℝ → E →L[ℝ] E) (x y : ℝ) (v : E) :
    shiftVolterraKernel A B x y v = A v + B (x - y) v := by
  simp [shiftVolterraKernel]

/-- Joint `C^∞` smoothness of `shiftVolterraKernel A B` whenever `B` is `ContDiff ℝ ⊤`. -/
theorem contDiff_shiftVolterraKernel (A : E →L[ℝ] E) {B : ℝ → E →L[ℝ] E} (hB : ContDiff ℝ ⊤ B) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ shiftVolterraKernel A B p.1 p.2) :=
  contDiff_const.add (hB.comp (contDiff_fst.sub contDiff_snd))

/-- Joint continuity of `shiftVolterraKernel A B` whenever `B` is continuous. -/
theorem continuous_shiftVolterraKernel (A : E →L[ℝ] E) {B : ℝ → E →L[ℝ] E} (hB : Continuous B) :
    Continuous (fun p : ℝ × ℝ ↦ shiftVolterraKernel A B p.1 p.2) :=
  continuous_const.add (hB.comp (continuous_fst.sub continuous_snd))

end ShiftKernel

end Papers.arxiv_2301_12115
