module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gioia Carinci, Chiara Franceschini, Davide
   Gabrielli, Cristian Giardinà, Dimitrios Tsagkarogiannis, "Solvable stationary non equilibrium
   states", arXiv:2307.02793 (v2), https://arxiv.org/abs/2307.02793. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Topology.MetricSpace.Lipschitz
public import PaperLib.MeasureTheory.Integral.OrderSimplex

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Continuous Integrable Heat Conduction Model (`s = 1/2`): Generators and Measure

This module defines the Markov generator, stationarity equations, exponential product mixture
measure, and moment generating functions for Sections 4 and 5 of Gioia Carinci, Chiara
Franceschini, Davide Gabrielli, Cristian Giardinà, and Dimitrios Tsagkarogiannis, *Solvable
stationary non equilibrium states* (`arXiv:2307.02793v2`, Theorem 4.1).

## Main definitions and results

* `energyDelta`, `leftSite`, `rightSite`, `adjacentSites`, `posDomain`: lattice geometry and
  open positive orthant `(0, ∞)^N`.
* `heatBulkGenerator`, `heatBoundGenerator`, `heatGenerator`: bulk and boundary Markov generator
  on `Fin N → ℝ`, with `heatGenerator_integrable_on_posDomain` and `heatGenerator_integrable` on
  bounded Lipschitz observables and `N = 1` specializations `heatGenerator_one_eq_on_posDomain` and
  `heatGenerator_one_eq`.
* `heatStationaryResidual`, `IsHeatStationary`, `IsHeatStationaryIntegrable`: repaired pointwise
  stationarity condition matching the adjoint of `heatGenerator` and its `N = 1` specialization.
* `unrepairedHeatStationaryResidual`, `IsUnrepairedHeatStationary`: literal boundary-sign form as
  printed in the source (`\eqref{stazcondN-levy}`).
* `exponentialDensity`, `prodExponentialDensity`, `heatInvariantDensity`, `heatInvariantMeasure`:
  exponential product mixture over `MeasureTheory.orderSimplex N TA TB`, together with
  `isProbabilityMeasure_heatInvariantMeasure`.
* `exponentialMGF`, `prodExponentialMGF`, `expMGFAntideriv`: moment generating functions and
  antiderivative `\eqref{formulachiavelevy}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_02793

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped NNReal ENNReal Topology

/-! ### Section 1: State Space and Markov Generator -/

/-- Unit energy vector `δ_x` at site `x : Fin N`. -/
def energyDelta {N : ℕ} (x : Fin N) : Fin N → ℝ :=
  Pi.single x 1

/-- Definitional formula for `energyDelta`. -/
theorem energyDelta_def {N : ℕ} (x : Fin N) :
    energyDelta x = Pi.single x (1 : ℝ) := by
  rw [energyDelta]

/-- Coordinate evaluation of `energyDelta`. -/
@[simp]
theorem energyDelta_apply {N : ℕ} (x y : Fin N) :
    energyDelta x y = if y = x then 1 else 0 := by
  simp [energyDelta, Pi.single_apply]

/-- Left boundary site `0 : Fin N` when `0 < N`. -/
def leftSite {N : ℕ} (hN : 0 < N) : Fin N :=
  ⟨0, hN⟩

/-- Definitional formula for `leftSite`. -/
theorem leftSite_def {N : ℕ} (hN : 0 < N) : leftSite hN = ⟨0, hN⟩ := by
  rw [leftSite]

@[simp]
theorem leftSite_val {N : ℕ} (hN : 0 < N) : (leftSite hN).val = 0 := by
  rw [leftSite_def]

@[simp]
theorem leftSite_succ {n : ℕ} : leftSite (Nat.succ_pos n) = (0 : Fin (n + 1)) := by
  rw [leftSite_def]; rfl

/-- Right boundary site `N - 1 : Fin N` when `0 < N`. -/
def rightSite {N : ℕ} (hN : 0 < N) : Fin N :=
  ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩

/-- Definitional formula for `rightSite`. -/
theorem rightSite_def {N : ℕ} (hN : 0 < N) :
    rightSite hN = ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ := by
  rw [rightSite]

@[simp]
theorem rightSite_val {N : ℕ} (hN : 0 < N) : (rightSite hN).val = N - 1 := by
  rw [rightSite_def]

@[simp]
theorem rightSite_succ {n : ℕ} : rightSite (Nat.succ_pos n) = Fin.last n := by
  ext; simp

/-- Nearest-neighbor adjacency predicate `|x - y| = 1` on `Fin N`. -/
def adjacentSites {N : ℕ} (x y : Fin N) : Prop :=
  x.val + 1 = y.val ∨ y.val + 1 = x.val

/-- Definitional characterization of `adjacentSites`. -/
theorem adjacentSites_def {N : ℕ} (x y : Fin N) :
    adjacentSites x y ↔ x.val + 1 = y.val ∨ y.val + 1 = x.val :=
  Iff.rfl

/-- Decidable adjacency relation on `Fin N`. -/
instance instDecidableRelAdjacentSites {N : ℕ} : DecidableRel (@adjacentSites N) :=
  fun x y ↦ inferInstanceAs (Decidable (x.val + 1 = y.val ∨ y.val + 1 = x.val))

/-- Symmetry of the nearest-neighbor adjacency relation `adjacentSites`. -/
theorem adjacentSites_symm {N : ℕ} {x y : Fin N} :
    adjacentSites x y ↔ adjacentSites y x := by
  simp only [adjacentSites_def]
  exact or_comm

/-- Adjacent sites on `Fin N` are distinct. -/
theorem adjacentSites_ne {N : ℕ} {x y : Fin N} (h : adjacentSites x y) : x ≠ y := by
  intro heq
  subst heq
  rcases h with h1 | h1 <;> omega

/-- Absence of adjacent pairs on the single-site lattice `Fin 1`. -/
theorem not_adjacentSites_fin_one (x y : Fin 1) : ¬ adjacentSites x y := by
  fin_cases x; fin_cases y
  simp [adjacentSites_def]

/-- Open positive orthant `(0, ∞)^N` in `Fin N → ℝ`. -/
def posDomain (N : ℕ) : Set (Fin N → ℝ) :=
  Set.univ.pi fun _ : Fin N ↦ Set.Ioi (0 : ℝ)

/-- Definitional formula for `posDomain`. -/
theorem posDomain_def (N : ℕ) :
    posDomain N = Set.univ.pi fun _ : Fin N ↦ Set.Ioi (0 : ℝ) := by
  rw [posDomain]

/-- Membership characterization for `posDomain`. -/
@[simp]
theorem mem_posDomain {N : ℕ} {z : Fin N → ℝ} :
    z ∈ posDomain N ↔ ∀ x : Fin N, 0 < z x := by
  simp [posDomain]

/-- Openness of the positive orthant `posDomain N`. -/
theorem isOpen_posDomain (N : ℕ) : IsOpen (posDomain N) :=
  isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi

/-- Borel measurability of the positive orthant `posDomain N`. -/
theorem measurableSet_posDomain (N : ℕ) : MeasurableSet (posDomain N) :=
  (isOpen_posDomain N).measurableSet

/-- Bulk generator `L_N^{bulk} f(z)` for the continuous heat conduction model. -/
def heatBulkGenerator (N : ℕ) (f : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) : ℝ :=
  ∑ x : Fin N, ∑ y : Fin N,
    if adjacentSites x y then
      ∫ α in Set.Ioo 0 (z x), α⁻¹ * (f (z - α • energyDelta x + α • energyDelta y) - f z)
    else 0

/-- Definitional formula for `heatBulkGenerator`. -/
theorem heatBulkGenerator_def (N : ℕ) (f : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) :
    heatBulkGenerator N f z =
      ∑ x : Fin N, ∑ y : Fin N,
        if adjacentSites x y then
          ∫ α in Set.Ioo 0 (z x), α⁻¹ * (f (z - α • energyDelta x + α • energyDelta y) - f z)
        else 0 := by
  rw [heatBulkGenerator]

/-- Boundary generator `L_N^{bound} f(z)` for reservoirs at temperatures `TA` and `TB`. -/
def heatBoundGenerator (N : ℕ) (hN : 0 < N) (TA TB : ℝ)
    (f : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) : ℝ :=
  (∫ α in Set.Ioo 0 (z (leftSite hN)), α⁻¹ * (f (z - α • energyDelta (leftSite hN)) - f z)) +
  (∫ α in Set.Ioi 0,
    α⁻¹ * Real.exp (-α / TA) * (f (z + α • energyDelta (leftSite hN)) - f z)) +
  (∫ α in Set.Ioo 0 (z (rightSite hN)), α⁻¹ * (f (z - α • energyDelta (rightSite hN)) - f z)) +
  (∫ α in Set.Ioi 0,
    α⁻¹ * Real.exp (-α / TB) * (f (z + α • energyDelta (rightSite hN)) - f z))

/-- Definitional formula for `heatBoundGenerator`. -/
theorem heatBoundGenerator_def (N : ℕ) (hN : 0 < N) (TA TB : ℝ)
    (f : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) :
    heatBoundGenerator N hN TA TB f z =
      (∫ α in Set.Ioo 0 (z (leftSite hN)), α⁻¹ * (f (z - α • energyDelta (leftSite hN)) - f z)) +
      (∫ α in Set.Ioi 0,
        α⁻¹ * Real.exp (-α / TA) * (f (z + α • energyDelta (leftSite hN)) - f z)) +
      (∫ α in Set.Ioo 0 (z (rightSite hN)),
        α⁻¹ * (f (z - α • energyDelta (rightSite hN)) - f z)) +
      (∫ α in Set.Ioi 0,
        α⁻¹ * Real.exp (-α / TB) * (f (z + α • energyDelta (rightSite hN)) - f z)) := by
  rw [heatBoundGenerator]

/-- Full Markov generator `L_N = L_N^{bulk} + L_N^{bound}`. -/
def heatGenerator (N : ℕ) (hN : 0 < N) (TA TB : ℝ)
    (f : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) : ℝ :=
  heatBulkGenerator N f z + heatBoundGenerator N hN TA TB f z

/-- Definitional formula for `heatGenerator`. -/
theorem heatGenerator_def (N : ℕ) (hN : 0 < N) (TA TB : ℝ)
    (f : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) :
    heatGenerator N hN TA TB f z =
      heatBulkGenerator N f z + heatBoundGenerator N hN TA TB f z := by
  rw [heatGenerator]

private lemma lip_bound_line_on {N : ℕ} {f : (Fin N → ℝ) → ℝ} {K : ℝ≥0}
    {s : Set (Fin N → ℝ)} (hf : LipschitzOnWith K f s) {z v : Fin N → ℝ} (hz : z ∈ s)
    {α : ℝ} (hα : 0 ≤ α) (hmem : z + α • v ∈ s) :
    |f (z + α • v) - f z| ≤ (K : ℝ) * ‖v‖ * α := by
  have hdist := hf.dist_le_mul (z + α • v) hmem z hz
  rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hα] at hdist
  simpa only [mul_assoc, mul_comm α ‖v‖] using hdist

private lemma integrableOn_Ioo_line_diff_on {N : ℕ} {f : (Fin N → ℝ) → ℝ} {K : ℝ≥0}
    {s : Set (Fin N → ℝ)} (hf : LipschitzOnWith K f s) {z v : Fin N → ℝ} (hz : z ∈ s) (b : ℝ)
    (hmaps : ∀ α ∈ Set.Ioo 0 b, z + α • v ∈ s) :
    IntegrableOn (fun α : ℝ ↦ α⁻¹ * (f (z + α • v) - f z)) (Set.Ioo 0 b) volume := by
  rcases le_or_gt b 0 with hb | hb
  · rw [Set.Ioo_eq_empty_of_le hb]
    exact integrableOn_empty
  · let C : ℝ := (K : ℝ) * ‖v‖
    have hcont : ContinuousOn (fun α : ℝ ↦ α⁻¹ * (f (z + α • v) - f z)) (Set.Ioo 0 b) := by
      refine ContinuousOn.mul ?_ ?_
      · exact fun α hα ↦ (continuousAt_inv₀ hα.1.ne').continuousWithinAt
      · refine (hf.continuousOn.comp ?_ hmaps).sub continuousOn_const
        exact (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    refine MeasureTheory.Integrable.mono'
      (integrableOn_const (C := C) (μ := volume) (s := Set.Ioo 0 b) measure_Ioo_lt_top.ne)
      (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun α hα ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hα.1]
    have hbound := lip_bound_line_on hf hz hα.1.le (hmaps α hα)
    calc
      α⁻¹ * |f (z + α • v) - f z| ≤ α⁻¹ * (C * α) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hα.1.le)
      _ = C := by field_simp [hα.1.ne']

private lemma integrableOn_Ioi_exp_line_diff_on {N : ℕ} {f : (Fin N → ℝ) → ℝ} {K : ℝ≥0}
    {s : Set (Fin N → ℝ)} (hf : LipschitzOnWith K f s)
    (hf_bdd : ∃ M : ℝ, ∀ w ∈ s, |f w| ≤ M) {T : ℝ} (hT : 0 < T) {z v : Fin N → ℝ}
    (hz : z ∈ s) (hmaps : ∀ α ∈ Set.Ioi (0 : ℝ), z + α • v ∈ s) :
    IntegrableOn (fun α : ℝ ↦ α⁻¹ * Real.exp (-α / T) * (f (z + α • v) - f z))
      (Set.Ioi 0) volume := by
  obtain ⟨M, hM⟩ := hf_bdd
  let C : ℝ := (K : ℝ) * ‖v‖
  let B : ℝ := max C (2 * M)
  have hB_exp : IntegrableOn (fun α : ℝ ↦ B * Real.exp (-α / T)) (Set.Ioi 0) volume := by
    have h1 : IntegrableOn (fun α : ℝ ↦ Real.exp (-T⁻¹ * α)) (Set.Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hT)) 0
    refine (h1.const_mul B).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun α _ ↦ ?_)
    ring_nf
  have hcont : ContinuousOn
      (fun α : ℝ ↦ α⁻¹ * Real.exp (-α / T) * (f (z + α • v) - f z)) (Set.Ioi 0) := by
    refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_
    · exact fun α hα ↦ (continuousAt_inv₀ (Set.mem_Ioi.mp hα).ne').continuousWithinAt
    · exact (Real.continuous_exp.comp (continuous_id.neg.div_const T)).continuousOn
    · refine (hf.continuousOn.comp ?_ hmaps).sub continuousOn_const
      exact (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
  refine hB_exp.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun α hα ↦ ?_
  have hα0 : 0 < α := Set.mem_Ioi.mp hα
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_inv, abs_of_pos hα0,
    abs_of_pos (Real.exp_pos _)]
  rcases le_or_gt α 1 with _ | hgt
  · have h1 := lip_bound_line_on hf hz hα0.le (hmaps α hα)
    calc
      α⁻¹ * Real.exp (-α / T) * |f (z + α • v) - f z|
          ≤ α⁻¹ * Real.exp (-α / T) * (C * α) := by
        gcongr
      _ = C * Real.exp (-α / T) := by field_simp [hα0.ne']
      _ ≤ B * Real.exp (-α / T) := by
        gcongr
        exact le_max_left _ _
  · have hinv : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hgt.le
    have hdiff : |f (z + α • v) - f z| ≤ 2 * M := by
      calc
        |f (z + α • v) - f z| ≤ |f (z + α • v)| + |f z| := abs_sub _ _
        _ ≤ M + M := add_le_add (hM _ (hmaps α hα)) (hM _ hz)
        _ = 2 * M := by ring
    calc
      α⁻¹ * Real.exp (-α / T) * |f (z + α • v) - f z|
          ≤ 1 * Real.exp (-α / T) * (2 * M) := by
        gcongr
      _ = (2 * M) * Real.exp (-α / T) := by ring
      _ ≤ B * Real.exp (-α / T) := by
        gcongr
        exact le_max_right _ _

private lemma mem_posDomain_bulk_jump {N : ℕ} {z : Fin N → ℝ} (hz : z ∈ posDomain N)
    (x y : Fin N) {α : ℝ} (hα : α ∈ Set.Ioo 0 (z x)) :
    z + α • (energyDelta y - energyDelta x) ∈ posDomain N := by
  rw [mem_posDomain] at hz ⊢
  intro k
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, energyDelta_apply]
  split_ifs with hky hkx <;> subst_vars <;> linarith [hz k, hα.1, hα.2]

private lemma mem_posDomain_bdry_sub {N : ℕ} {z : Fin N → ℝ} (hz : z ∈ posDomain N)
    (x : Fin N) {α : ℝ} (hα : α ∈ Set.Ioo 0 (z x)) :
    z + α • (-energyDelta x) ∈ posDomain N := by
  rw [mem_posDomain] at hz ⊢
  intro k
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, energyDelta_apply]
  split_ifs with hkx <;> subst_vars <;> linarith [hz k, hα.1, hα.2]

private lemma mem_posDomain_bdry_add {N : ℕ} {z : Fin N → ℝ} (hz : z ∈ posDomain N)
    (x : Fin N) {α : ℝ} (hα : α ∈ Set.Ioi (0 : ℝ)) :
    z + α • energyDelta x ∈ posDomain N := by
  rw [mem_posDomain] at hz ⊢
  intro k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, energyDelta_apply]
  split_ifs with hkx <;> linarith [hz k, Set.mem_Ioi.mp hα]

/-- Well-definedness of `heatGenerator` on `posDomain N`: for positive temperatures `TA, TB > 0`
and any observable `f` that is bounded and Lipschitz on `posDomain N`, every bulk and boundary
jump integral in `heatGenerator` is Lebesgue integrable at every `z ∈ posDomain N`. -/
theorem heatGenerator_integrable_on_posDomain {N : ℕ} (hN : 0 < N) {TA TB : ℝ}
    (hTA : 0 < TA) (hTB : 0 < TB) {f : (Fin N → ℝ) → ℝ} {K : ℝ≥0}
    (hf : LipschitzOnWith K f (posDomain N))
    (hf_bdd : ∃ M : ℝ, ∀ w ∈ posDomain N, |f w| ≤ M)
    {z : Fin N → ℝ} (hz : z ∈ posDomain N) :
    (∀ x y : Fin N, IntegrableOn
      (fun α : ℝ ↦ α⁻¹ * (f (z - α • energyDelta x + α • energyDelta y) - f z))
      (Set.Ioo 0 (z x)) volume) ∧
    IntegrableOn (fun α : ℝ ↦ α⁻¹ * (f (z - α • energyDelta (leftSite hN)) - f z))
      (Set.Ioo 0 (z (leftSite hN))) volume ∧
    IntegrableOn (fun α : ℝ ↦ α⁻¹ * Real.exp (-α / TA) *
      (f (z + α • energyDelta (leftSite hN)) - f z)) (Set.Ioi 0) volume ∧
    IntegrableOn (fun α : ℝ ↦ α⁻¹ * (f (z - α • energyDelta (rightSite hN)) - f z))
      (Set.Ioo 0 (z (rightSite hN))) volume ∧
    IntegrableOn (fun α : ℝ ↦ α⁻¹ * Real.exp (-α / TB) *
      (f (z + α • energyDelta (rightSite hN)) - f z)) (Set.Ioi 0) volume := by
  refine ⟨fun x y ↦ ?_, ?_, ?_, ?_, ?_⟩
  · have heq : (fun α : ℝ ↦ α⁻¹ * (f (z - α • energyDelta x + α • energyDelta y) - f z)) =
        fun α : ℝ ↦ α⁻¹ * (f (z + α • (energyDelta y - energyDelta x)) - f z) := by
      ext α
      congr 2
      rw [smul_sub]
      abel_nf
    rw [heq]
    exact integrableOn_Ioo_line_diff_on hf hz (z x) fun _ hα ↦ mem_posDomain_bulk_jump hz x y hα
  · have heq : (fun α : ℝ ↦ α⁻¹ * (f (z - α • energyDelta (leftSite hN)) - f z)) =
        fun α : ℝ ↦ α⁻¹ * (f (z + α • (-energyDelta (leftSite hN))) - f z) := by
      ext α
      congr 2
      rw [smul_neg, sub_eq_add_neg]
    rw [heq]
    exact integrableOn_Ioo_line_diff_on hf hz (z (leftSite hN))
      fun _ hα ↦ mem_posDomain_bdry_sub hz (leftSite hN) hα
  · exact integrableOn_Ioi_exp_line_diff_on hf hf_bdd hTA hz
      fun _ hα ↦ mem_posDomain_bdry_add hz (leftSite hN) hα
  · have heq : (fun α : ℝ ↦ α⁻¹ * (f (z - α • energyDelta (rightSite hN)) - f z)) =
        fun α : ℝ ↦ α⁻¹ * (f (z + α • (-energyDelta (rightSite hN))) - f z) := by
      ext α
      congr 2
      rw [smul_neg, sub_eq_add_neg]
    rw [heq]
    exact integrableOn_Ioo_line_diff_on hf hz (z (rightSite hN))
      fun _ hα ↦ mem_posDomain_bdry_sub hz (rightSite hN) hα
  · exact integrableOn_Ioi_exp_line_diff_on hf hf_bdd hTB hz
      fun _ hα ↦ mem_posDomain_bdry_add hz (rightSite hN) hα

/-- Well-definedness of `heatGenerator`: for positive temperatures `TA, TB > 0` and any globally
bounded Lipschitz observable `f`, every bulk and boundary jump integral in `heatGenerator` is
Lebesgue integrable at every `z`. -/
theorem heatGenerator_integrable {N : ℕ} (hN : 0 < N) {TA TB : ℝ} (hTA : 0 < TA) (hTB : 0 < TB)
    {f : (Fin N → ℝ) → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (hf_bdd : ∃ M : ℝ, ∀ w, |f w| ≤ M) (z : Fin N → ℝ) :
    (∀ x y : Fin N, IntegrableOn
      (fun α : ℝ ↦ α⁻¹ * (f (z - α • energyDelta x + α • energyDelta y) - f z))
      (Set.Ioo 0 (z x)) volume) ∧
    IntegrableOn (fun α : ℝ ↦ α⁻¹ * (f (z - α • energyDelta (leftSite hN)) - f z))
      (Set.Ioo 0 (z (leftSite hN))) volume ∧
    IntegrableOn (fun α : ℝ ↦ α⁻¹ * Real.exp (-α / TA) *
      (f (z + α • energyDelta (leftSite hN)) - f z)) (Set.Ioi 0) volume ∧
    IntegrableOn (fun α : ℝ ↦ α⁻¹ * (f (z - α • energyDelta (rightSite hN)) - f z))
      (Set.Ioo 0 (z (rightSite hN))) volume ∧
    IntegrableOn (fun α : ℝ ↦ α⁻¹ * Real.exp (-α / TB) *
      (f (z + α • energyDelta (rightSite hN)) - f z)) (Set.Ioi 0) volume := by
  have hf_on : LipschitzOnWith K f Set.univ := hf.lipschitzOnWith
  have hbdd_on : ∃ M : ℝ, ∀ w ∈ Set.univ, |f w| ≤ M := by
    obtain ⟨M, hM⟩ := hf_bdd
    exact ⟨M, fun w _ ↦ hM w⟩
  refine ⟨fun x y ↦ ?_, ?_, ?_, ?_, ?_⟩
  · have heq : (fun α : ℝ ↦ α⁻¹ * (f (z - α • energyDelta x + α • energyDelta y) - f z)) =
        fun α : ℝ ↦ α⁻¹ * (f (z + α • (energyDelta y - energyDelta x)) - f z) := by
      ext α
      congr 2
      rw [smul_sub]
      abel_nf
    rw [heq]
    exact integrableOn_Ioo_line_diff_on hf_on (Set.mem_univ z) (z x) fun _ _ ↦ Set.mem_univ _
  · have heq : (fun α : ℝ ↦ α⁻¹ * (f (z - α • energyDelta (leftSite hN)) - f z)) =
        fun α : ℝ ↦ α⁻¹ * (f (z + α • (-energyDelta (leftSite hN))) - f z) := by
      ext α
      congr 2
      rw [smul_neg, sub_eq_add_neg]
    rw [heq]
    exact integrableOn_Ioo_line_diff_on hf_on (Set.mem_univ z) (z (leftSite hN))
      fun _ _ ↦ Set.mem_univ _
  · exact integrableOn_Ioi_exp_line_diff_on hf_on hbdd_on hTA (Set.mem_univ z)
      fun _ _ ↦ Set.mem_univ _
  · have heq : (fun α : ℝ ↦ α⁻¹ * (f (z - α • energyDelta (rightSite hN)) - f z)) =
        fun α : ℝ ↦ α⁻¹ * (f (z + α • (-energyDelta (rightSite hN))) - f z) := by
      ext α
      congr 2
      rw [smul_neg, sub_eq_add_neg]
    rw [heq]
    exact integrableOn_Ioo_line_diff_on hf_on (Set.mem_univ z) (z (rightSite hN))
      fun _ _ ↦ Set.mem_univ _
  · exact integrableOn_Ioi_exp_line_diff_on hf_on hbdd_on hTB (Set.mem_univ z)
      fun _ _ ↦ Set.mem_univ _

private lemma heatGenerator_one_eq_of_integrable {TA TB : ℝ} {f : (Fin 1 → ℝ) → ℝ}
    {z : Fin 1 → ℝ}
    (hA : IntegrableOn
      (fun α : ℝ ↦ α⁻¹ * Real.exp (-α / TA) * (f (z + α • energyDelta 0) - f z))
      (Set.Ioi 0) volume)
    (hB : IntegrableOn
      (fun α : ℝ ↦ α⁻¹ * Real.exp (-α / TB) * (f (z + α • energyDelta 0) - f z))
      (Set.Ioi 0) volume) :
    heatGenerator 1 Nat.one_pos TA TB f z =
      2 * (∫ α in Set.Ioo 0 (z 0), α⁻¹ * (f (z - α • energyDelta 0) - f z)) +
      ∫ α in Set.Ioi 0,
        α⁻¹ * (Real.exp (-α / TA) + Real.exp (-α / TB)) * (f (z + α • energyDelta 0) - f z) := by
  have hbulk : heatBulkGenerator 1 f z = 0 := by
    rw [heatBulkGenerator_def]
    simp [not_adjacentSites_fin_one]
  have hl : leftSite Nat.one_pos = 0 := rfl
  have hr : rightSite Nat.one_pos = 0 := rfl
  have hsum_Ioi :
      (∫ α in Set.Ioi 0, α⁻¹ * Real.exp (-α / TA) * (f (z + α • energyDelta 0) - f z)) +
      (∫ α in Set.Ioi 0, α⁻¹ * Real.exp (-α / TB) * (f (z + α • energyDelta 0) - f z)) =
      ∫ α in Set.Ioi 0,
        α⁻¹ * (Real.exp (-α / TA) + Real.exp (-α / TB)) * (f (z + α • energyDelta 0) - f z) := by
    rw [← integral_add hA hB]
    congr 1
    ext α
    ring
  rw [heatGenerator_def, hbulk, zero_add, heatBoundGenerator_def, hl, hr]
  linarith [hsum_Ioi]

/-- Specialization of `heatGenerator` to `N = 1` site for bounded Lipschitz observables on
`posDomain 1`. -/
theorem heatGenerator_one_eq_on_posDomain {TA TB : ℝ} (hTA : 0 < TA) (hTB : 0 < TB)
    {f : (Fin 1 → ℝ) → ℝ} {K : ℝ≥0} (hf : LipschitzOnWith K f (posDomain 1))
    (hf_bdd : ∃ M : ℝ, ∀ w ∈ posDomain 1, |f w| ≤ M)
    {z : Fin 1 → ℝ} (hz : z ∈ posDomain 1) :
    heatGenerator 1 Nat.one_pos TA TB f z =
      2 * (∫ α in Set.Ioo 0 (z 0), α⁻¹ * (f (z - α • energyDelta 0) - f z)) +
      ∫ α in Set.Ioi 0,
        α⁻¹ * (Real.exp (-α / TA) + Real.exp (-α / TB)) * (f (z + α • energyDelta 0) - f z) := by
  have hint := heatGenerator_integrable_on_posDomain Nat.one_pos hTA hTB hf hf_bdd hz
  have hl : leftSite Nat.one_pos = 0 := rfl
  have hr : rightSite Nat.one_pos = 0 := rfl
  exact heatGenerator_one_eq_of_integrable
    (by rw [← hl]; exact hint.2.2.1) (by rw [← hr]; exact hint.2.2.2.2)

/-- Specialization of `heatGenerator` to `N = 1` site for globally bounded Lipschitz observables. -/
theorem heatGenerator_one_eq {TA TB : ℝ} (hTA : 0 < TA) (hTB : 0 < TB)
    {f : (Fin 1 → ℝ) → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (hf_bdd : ∃ M : ℝ, ∀ w, |f w| ≤ M) (z : Fin 1 → ℝ) :
    heatGenerator 1 Nat.one_pos TA TB f z =
      2 * (∫ α in Set.Ioo 0 (z 0), α⁻¹ * (f (z - α • energyDelta 0) - f z)) +
      ∫ α in Set.Ioi 0,
        α⁻¹ * (Real.exp (-α / TA) + Real.exp (-α / TB)) * (f (z + α • energyDelta 0) - f z) := by
  have hint := heatGenerator_integrable Nat.one_pos hTA hTB hf hf_bdd z
  have hl : leftSite Nat.one_pos = 0 := rfl
  have hr : rightSite Nat.one_pos = 0 := rfl
  exact heatGenerator_one_eq_of_integrable
    (by rw [← hl]; exact hint.2.2.1) (by rw [← hr]; exact hint.2.2.2.2)

/-! ### Section 2: Stationarity Condition (Repaired vs. Unrepaired) -/

/-- Boundary reservoir gain integral over `(0, z_x)` at temperature `T`. -/
def bdryGainIn {N : ℕ} (T : ℝ) (x : Fin N) (μ : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) : ℝ :=
  ∫ α in Set.Ioo 0 (z x), α⁻¹ * Real.exp (-α / T) * (μ (z - α • energyDelta x) - μ z)

/-- Definitional formula for `bdryGainIn`. -/
theorem bdryGainIn_def {N : ℕ} (T : ℝ) (x : Fin N) (μ : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) :
    bdryGainIn T x μ z =
      ∫ α in Set.Ioo 0 (z x), α⁻¹ * Real.exp (-α / T) * (μ (z - α • energyDelta x) - μ z) := by
  rw [bdryGainIn]

/-- Boundary reservoir tail loss integral over `(z_x, ∞)` at temperature `T`. -/
def bdryGainOut {N : ℕ} (T : ℝ) (x : Fin N) (μ : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) : ℝ :=
  μ z * ∫ α in Set.Ioi (z x), α⁻¹ * Real.exp (-α / T)

/-- Definitional formula for `bdryGainOut`. -/
theorem bdryGainOut_def {N : ℕ} (T : ℝ) (x : Fin N) (μ : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) :
    bdryGainOut T x μ z = μ z * ∫ α in Set.Ioi (z x), α⁻¹ * Real.exp (-α / T) := by
  rw [bdryGainOut]

/-- Boundary sink integral over `(0, z_x)`. -/
def bdryLossIn {N : ℕ} (x : Fin N) (μ : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) : ℝ :=
  ∫ α in Set.Ioo 0 (z x), α⁻¹ * (μ (z + α • energyDelta x) - μ z)

/-- Definitional formula for `bdryLossIn`. -/
theorem bdryLossIn_def {N : ℕ} (x : Fin N) (μ : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) :
    bdryLossIn x μ z = ∫ α in Set.Ioo 0 (z x), α⁻¹ * (μ (z + α • energyDelta x) - μ z) := by
  rw [bdryLossIn]

/-- Boundary sink tail integral over `(z_x, ∞)`. -/
def bdryLossOut {N : ℕ} (x : Fin N) (μ : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) : ℝ :=
  ∫ α in Set.Ioi (z x), α⁻¹ * μ (z + α • energyDelta x)

/-- Definitional formula for `bdryLossOut`. -/
theorem bdryLossOut_def {N : ℕ} (x : Fin N) (μ : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) :
    bdryLossOut x μ z = ∫ α in Set.Ioi (z x), α⁻¹ * μ (z + α • energyDelta x) := by
  rw [bdryLossOut]

/-- Bulk adjoint jump integral over `(0, z_x)` for directed pair `(x, y)`. -/
def bulkJumpIn {N : ℕ} (x y : Fin N) (μ : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) : ℝ :=
  ∫ α in Set.Ioo 0 (z x), α⁻¹ * (μ (z + α • energyDelta x - α • energyDelta y) - μ z)

/-- Definitional formula for `bulkJumpIn`. -/
theorem bulkJumpIn_def {N : ℕ} (x y : Fin N) (μ : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) :
    bulkJumpIn x y μ z =
      ∫ α in Set.Ioo 0 (z x), α⁻¹ * (μ (z + α • energyDelta x - α • energyDelta y) - μ z) := by
  rw [bulkJumpIn]

/-- Bulk adjoint tail jump integral over `(z_x, ∞)` for directed pair `(x, y)`. -/
def bulkJumpOut {N : ℕ} (x y : Fin N) (μ : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) : ℝ :=
  ∫ α in Set.Ioi (z x), α⁻¹ * μ (z + α • energyDelta x - α • energyDelta y)

/-- Definitional formula for `bulkJumpOut`. -/
theorem bulkJumpOut_def {N : ℕ} (x y : Fin N) (μ : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) :
    bulkJumpOut x y μ z =
      ∫ α in Set.Ioi (z x), α⁻¹ * μ (z + α • energyDelta x - α • energyDelta y) := by
  rw [bulkJumpOut]

/-- Repaired adjoint stationarity residual matching the generator adjoint and the `N = 1` and
Laplace equations (with `-` signs on the two reservoir tail terms `bdryGainOut`). -/
def heatStationaryResidual (N : ℕ) (hN : 0 < N) (TA TB : ℝ)
    (μ : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) : ℝ :=
  (bdryGainIn TA (leftSite hN) μ z - bdryGainOut TA (leftSite hN) μ z) +
  (bdryLossIn (leftSite hN) μ z + bdryLossOut (leftSite hN) μ z) +
  (bdryGainIn TB (rightSite hN) μ z - bdryGainOut TB (rightSite hN) μ z) +
  (bdryLossIn (rightSite hN) μ z + bdryLossOut (rightSite hN) μ z) +
  ∑ x : Fin N, ∑ y : Fin N,
    if adjacentSites x y then bulkJumpIn x y μ z + bulkJumpOut x y μ z else 0

/-- Definitional formula for `heatStationaryResidual`. -/
theorem heatStationaryResidual_def (N : ℕ) (hN : 0 < N) (TA TB : ℝ)
    (μ : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) :
    heatStationaryResidual N hN TA TB μ z =
      (bdryGainIn TA (leftSite hN) μ z - bdryGainOut TA (leftSite hN) μ z) +
      (bdryLossIn (leftSite hN) μ z + bdryLossOut (leftSite hN) μ z) +
      (bdryGainIn TB (rightSite hN) μ z - bdryGainOut TB (rightSite hN) μ z) +
      (bdryLossIn (rightSite hN) μ z + bdryLossOut (rightSite hN) μ z) +
      ∑ x : Fin N, ∑ y : Fin N,
        if adjacentSites x y then bulkJumpIn x y μ z + bulkJumpOut x y μ z else 0 := by
  rw [heatStationaryResidual]

/-- Repaired pointwise stationarity condition for density `μ` on `(0, ∞)^N`. -/
def IsHeatStationary (N : ℕ) (hN : 0 < N) (TA TB : ℝ) (μ : (Fin N → ℝ) → ℝ) : Prop :=
  ∀ z : Fin N → ℝ, (∀ x : Fin N, 0 < z x) → heatStationaryResidual N hN TA TB μ z = 0

/-- Definitional characterization of `IsHeatStationary`. -/
theorem isHeatStationary_def (N : ℕ) (hN : 0 < N) (TA TB : ℝ) (μ : (Fin N → ℝ) → ℝ) :
    IsHeatStationary N hN TA TB μ ↔
      ∀ z : Fin N → ℝ, (∀ x : Fin N, 0 < z x) → heatStationaryResidual N hN TA TB μ z = 0 :=
  Iff.rfl

/-- Absolute Lebesgue integrability of every constituent integral in `heatStationaryResidual`. -/
def IsHeatStationaryIntegrable (N : ℕ) (hN : 0 < N) (TA TB : ℝ)
    (μ : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) : Prop :=
  IntegrableOn (fun α ↦ α⁻¹ * Real.exp (-α / TA) * (μ (z - α • energyDelta (leftSite hN)) - μ z))
    (Set.Ioo 0 (z (leftSite hN))) volume ∧
  IntegrableOn (fun α ↦ α⁻¹ * Real.exp (-α / TA)) (Set.Ioi (z (leftSite hN))) volume ∧
  IntegrableOn (fun α ↦ α⁻¹ * (μ (z + α • energyDelta (leftSite hN)) - μ z))
    (Set.Ioo 0 (z (leftSite hN))) volume ∧
  IntegrableOn (fun α ↦ α⁻¹ * μ (z + α • energyDelta (leftSite hN)))
    (Set.Ioi (z (leftSite hN))) volume ∧
  IntegrableOn (fun α ↦ α⁻¹ * Real.exp (-α / TB) * (μ (z - α • energyDelta (rightSite hN)) - μ z))
    (Set.Ioo 0 (z (rightSite hN))) volume ∧
  IntegrableOn (fun α ↦ α⁻¹ * Real.exp (-α / TB)) (Set.Ioi (z (rightSite hN))) volume ∧
  IntegrableOn (fun α ↦ α⁻¹ * (μ (z + α • energyDelta (rightSite hN)) - μ z))
    (Set.Ioo 0 (z (rightSite hN))) volume ∧
  IntegrableOn (fun α ↦ α⁻¹ * μ (z + α • energyDelta (rightSite hN)))
    (Set.Ioi (z (rightSite hN))) volume ∧
  (∀ x y : Fin N, adjacentSites x y →
    IntegrableOn (fun α ↦ α⁻¹ * (μ (z + α • energyDelta x - α • energyDelta y) - μ z))
      (Set.Ioo 0 (z x)) volume ∧
    IntegrableOn (fun α ↦ α⁻¹ * μ (z + α • energyDelta x - α • energyDelta y))
      (Set.Ioi (z x)) volume)

/-- Definitional characterization of `IsHeatStationaryIntegrable`. -/
theorem isHeatStationaryIntegrable_def (N : ℕ) (hN : 0 < N) (TA TB : ℝ)
    (μ : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) :
    IsHeatStationaryIntegrable N hN TA TB μ z ↔
      IntegrableOn (fun α ↦ α⁻¹ * Real.exp (-α / TA) *
          (μ (z - α • energyDelta (leftSite hN)) - μ z))
        (Set.Ioo 0 (z (leftSite hN))) volume ∧
      IntegrableOn (fun α ↦ α⁻¹ * Real.exp (-α / TA)) (Set.Ioi (z (leftSite hN))) volume ∧
      IntegrableOn (fun α ↦ α⁻¹ * (μ (z + α • energyDelta (leftSite hN)) - μ z))
        (Set.Ioo 0 (z (leftSite hN))) volume ∧
      IntegrableOn (fun α ↦ α⁻¹ * μ (z + α • energyDelta (leftSite hN)))
        (Set.Ioi (z (leftSite hN))) volume ∧
      IntegrableOn (fun α ↦ α⁻¹ * Real.exp (-α / TB) *
          (μ (z - α • energyDelta (rightSite hN)) - μ z))
        (Set.Ioo 0 (z (rightSite hN))) volume ∧
      IntegrableOn (fun α ↦ α⁻¹ * Real.exp (-α / TB)) (Set.Ioi (z (rightSite hN))) volume ∧
      IntegrableOn (fun α ↦ α⁻¹ * (μ (z + α • energyDelta (rightSite hN)) - μ z))
        (Set.Ioo 0 (z (rightSite hN))) volume ∧
      IntegrableOn (fun α ↦ α⁻¹ * μ (z + α • energyDelta (rightSite hN)))
        (Set.Ioi (z (rightSite hN))) volume ∧
      (∀ x y : Fin N, adjacentSites x y →
        IntegrableOn (fun α ↦ α⁻¹ * (μ (z + α • energyDelta x - α • energyDelta y) - μ z))
          (Set.Ioo 0 (z x)) volume ∧
        IntegrableOn (fun α ↦ α⁻¹ * μ (z + α • energyDelta x - α • energyDelta y))
          (Set.Ioi (z x)) volume) :=
  Iff.rfl

/-- Unrepaired stationarity residual as printed literally with `+` signs on both `bdryGainOut`
reservoir tail terms. -/
def unrepairedHeatStationaryResidual (N : ℕ) (hN : 0 < N) (TA TB : ℝ)
    (μ : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) : ℝ :=
  (bdryGainIn TA (leftSite hN) μ z + bdryGainOut TA (leftSite hN) μ z) +
  (bdryLossIn (leftSite hN) μ z + bdryLossOut (leftSite hN) μ z) +
  (bdryGainIn TB (rightSite hN) μ z + bdryGainOut TB (rightSite hN) μ z) +
  (bdryLossIn (rightSite hN) μ z + bdryLossOut (rightSite hN) μ z) +
  ∑ x : Fin N, ∑ y : Fin N,
    if adjacentSites x y then bulkJumpIn x y μ z + bulkJumpOut x y μ z else 0

/-- Unrepaired stationarity predicate corresponding to `unrepairedHeatStationaryResidual`. -/
def IsUnrepairedHeatStationary (N : ℕ) (hN : 0 < N) (TA TB : ℝ)
    (μ : (Fin N → ℝ) → ℝ) : Prop :=
  ∀ z : Fin N → ℝ, (∀ x : Fin N, 0 < z x) → unrepairedHeatStationaryResidual N hN TA TB μ z = 0

/-- Definitional characterization of `IsUnrepairedHeatStationary`. -/
theorem isUnrepairedHeatStationary_def (N : ℕ) (hN : 0 < N) (TA TB : ℝ)
    (μ : (Fin N → ℝ) → ℝ) :
    IsUnrepairedHeatStationary N hN TA TB μ ↔
      ∀ z : Fin N → ℝ, (∀ x : Fin N, 0 < z x) →
        unrepairedHeatStationaryResidual N hN TA TB μ z = 0 :=
  Iff.rfl

/-- Relationship between the unrepaired and repaired stationarity residuals. -/
theorem unrepairedHeatStationaryResidual_eq_add (N : ℕ) (hN : 0 < N) (TA TB : ℝ)
    (μ : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) :
    unrepairedHeatStationaryResidual N hN TA TB μ z =
      heatStationaryResidual N hN TA TB μ z +
        2 * (bdryGainOut TA (leftSite hN) μ z + bdryGainOut TB (rightSite hN) μ z) := by
  rw [unrepairedHeatStationaryResidual, heatStationaryResidual_def]
  ring

/-- Scaling linearity of `heatStationaryResidual` under constant multiplication of `μ`. -/
theorem heatStationaryResidual_const_mul {N : ℕ} (hN : 0 < N) (TA TB c : ℝ)
    (μ : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) :
    heatStationaryResidual N hN TA TB (fun w ↦ c * μ w) z =
      c * heatStationaryResidual N hN TA TB μ z := by
  have hbgi (T : ℝ) (x : Fin N) :
      bdryGainIn T x (fun w ↦ c * μ w) z = c * bdryGainIn T x μ z := by
    simp only [bdryGainIn_def, ← mul_sub, ← integral_const_mul]
    congr 1; ext α; ring
  have hbgo (T : ℝ) (x : Fin N) :
      bdryGainOut T x (fun w ↦ c * μ w) z = c * bdryGainOut T x μ z := by
    simp only [bdryGainOut_def]; ring
  have hbli (x : Fin N) : bdryLossIn x (fun w ↦ c * μ w) z = c * bdryLossIn x μ z := by
    simp only [bdryLossIn_def, ← mul_sub, ← integral_const_mul]
    congr 1; ext α; ring
  have hblo (x : Fin N) : bdryLossOut x (fun w ↦ c * μ w) z = c * bdryLossOut x μ z := by
    simp only [bdryLossOut_def, ← integral_const_mul]
    congr 1; ext α; ring
  have hbji (x y : Fin N) : bulkJumpIn x y (fun w ↦ c * μ w) z = c * bulkJumpIn x y μ z := by
    simp only [bulkJumpIn_def, ← mul_sub, ← integral_const_mul]
    congr 1; ext α; ring
  have hbjo (x y : Fin N) : bulkJumpOut x y (fun w ↦ c * μ w) z = c * bulkJumpOut x y μ z := by
    simp only [bulkJumpOut_def, ← integral_const_mul]
    congr 1; ext α; ring
  rw [heatStationaryResidual_def, hbgi, hbgo, hbli, hblo, hbgi, hbgo, hbli, hblo]
  simp_rw [hbji, hbjo]
  have hsum :
      (∑ x : Fin N, ∑ y : Fin N,
        if adjacentSites x y then c * bulkJumpIn x y μ z + c * bulkJumpOut x y μ z else 0) =
      c * ∑ x : Fin N, ∑ y : Fin N,
        if adjacentSites x y then bulkJumpIn x y μ z + bulkJumpOut x y μ z else 0 := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs <;> ring
  rw [hsum, heatStationaryResidual_def]
  ring

/-- Equivalence between `heatStationaryResidual 1 ... = 0` and the `N = 1` stationarity equation
when the constituent integrals converge. -/
theorem heatStationaryResidual_one_eq {TA TB : ℝ} {μ : (Fin 1 → ℝ) → ℝ} {z : Fin 1 → ℝ}
    (hint : IsHeatStationaryIntegrable 1 Nat.one_pos TA TB μ z) :
    heatStationaryResidual 1 Nat.one_pos TA TB μ z =
      (2 * (∫ α in Set.Ioo 0 (z 0), α⁻¹ * (μ (z + α • energyDelta 0) - μ z)) +
       2 * (∫ α in Set.Ioi (z 0), α⁻¹ * μ (z + α • energyDelta 0))) -
      ((∫ α in Set.Ioo 0 (z 0),
          α⁻¹ * (Real.exp (-α / TA) + Real.exp (-α / TB)) * (μ z - μ (z - α • energyDelta 0))) +
       (∫ α in Set.Ioi (z 0), α⁻¹ * (Real.exp (-α / TA) + Real.exp (-α / TB)) * μ z)) := by
  have hbulk :
      (∑ x : Fin 1, ∑ y : Fin 1,
        if adjacentSites x y then bulkJumpIn x y μ z + bulkJumpOut x y μ z else 0) = 0 := by
    simp [not_adjacentSites_fin_one]
  have hl : leftSite Nat.one_pos = 0 := rfl
  have hr : rightSite Nat.one_pos = 0 := rfl
  obtain ⟨h1, h2, _, _, h5, h6, _, _, _⟩ := hint
  rw [hl] at h1 h2
  rw [hr] at h5 h6
  have hgainIn :
      bdryGainIn TA 0 μ z + bdryGainIn TB 0 μ z =
        -(∫ α in Set.Ioo 0 (z 0),
          α⁻¹ * (Real.exp (-α / TA) + Real.exp (-α / TB)) * (μ z - μ (z - α • energyDelta 0))) := by
    rw [bdryGainIn_def, bdryGainIn_def, ← integral_add h1 h5, ← integral_neg]
    congr 1; ext α; ring
  have hgainOut :
      bdryGainOut TA 0 μ z + bdryGainOut TB 0 μ z =
        ∫ α in Set.Ioi (z 0), α⁻¹ * (Real.exp (-α / TA) + Real.exp (-α / TB)) * μ z := by
    rw [bdryGainOut_def, bdryGainOut_def, ← mul_add, ← integral_add h2 h6,
      ← integral_const_mul]
    congr 1; ext α; ring
  rw [heatStationaryResidual_def, hbulk, add_zero, hl, hr]
  rw [show bdryGainIn TA 0 μ z - bdryGainOut TA 0 μ z + (bdryLossIn 0 μ z + bdryLossOut 0 μ z) +
      (bdryGainIn TB 0 μ z - bdryGainOut TB 0 μ z) + (bdryLossIn 0 μ z + bdryLossOut 0 μ z) =
      (2 * bdryLossIn 0 μ z + 2 * bdryLossOut 0 μ z) +
        (bdryGainIn TA 0 μ z + bdryGainIn TB 0 μ z) -
        (bdryGainOut TA 0 μ z + bdryGainOut TB 0 μ z) by ring]
  rw [hgainIn, hgainOut, bdryLossIn_def, bdryLossOut_def]
  ring

/-! ### Section 3: Invariant Exponential Mixture Density & Probability Measure -/

/-- Exponential probability density `E_m(z) = m⁻¹ exp(-z / m) 1_{z ≥ 0}` via Mathlib's
`ProbabilityTheory.exponentialPDFReal`. -/
def exponentialDensity (m z : ℝ) : ℝ :=
  ProbabilityTheory.exponentialPDFReal m⁻¹ z

/-- Definitional formula for `exponentialDensity`. -/
theorem exponentialDensity_def (m z : ℝ) :
    exponentialDensity m z = ProbabilityTheory.exponentialPDFReal m⁻¹ z := by
  rw [exponentialDensity]

/-- Explicit piecewise formula for `exponentialDensity m z`. -/
theorem exponentialDensity_eq_ite (m z : ℝ) :
    exponentialDensity m z = if 0 ≤ z then m⁻¹ * Real.exp (-(m⁻¹ * z)) else 0 := by
  rw [exponentialDensity, ProbabilityTheory.exponentialPDFReal, ProbabilityTheory.gammaPDFReal]
  simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]

@[simp]
theorem exponentialDensity_of_neg (m : ℝ) {z : ℝ} (hz : z < 0) :
    exponentialDensity m z = 0 := by
  rw [exponentialDensity_eq_ite, ite_eq_right (not_le.mpr hz)]

/-- Exponential density formula `m⁻¹ * exp (-(m⁻¹ * z))` for `0 ≤ z`. -/
theorem exponentialDensity_of_nonneg (m : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    exponentialDensity m z = m⁻¹ * Real.exp (-(m⁻¹ * z)) := by
  rw [exponentialDensity_eq_ite, ite_eq_left hz]

/-- Nonnegativity of `exponentialDensity m z` for `0 < m`. -/
theorem exponentialDensity_nonneg {m : ℝ} (hm : 0 < m) (z : ℝ) :
    0 ≤ exponentialDensity m z :=
  ProbabilityTheory.exponentialPDFReal_nonneg (inv_pos.mpr hm) z

/-- Strict positivity of `exponentialDensity m z` for `0 < m` and `0 < z`. -/
theorem exponentialDensity_pos {m : ℝ} (hm : 0 < m) {z : ℝ} (hz : 0 < z) :
    0 < exponentialDensity m z :=
  ProbabilityTheory.exponentialPDFReal_pos (inv_pos.mpr hm) hz

/-- Borel measurability of `exponentialDensity m`. -/
theorem measurable_exponentialDensity (m : ℝ) : Measurable (exponentialDensity m) :=
  ProbabilityTheory.measurable_exponentialPDFReal m⁻¹

/-- Joint Borel measurability of `(m, z) ↦ exponentialDensity m z`. -/
theorem measurable_exponentialDensity_uncurry :
    Measurable (fun p : ℝ × ℝ ↦ exponentialDensity p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ exponentialDensity p.1 p.2) =
      fun p : ℝ × ℝ ↦ if 0 ≤ p.2 then p.1⁻¹ * Real.exp (-(p.1⁻¹ * p.2)) else 0 := by
    ext p
    exact exponentialDensity_eq_ite p.1 p.2
  rw [heq]
  refine Measurable.ite (measurableSet_le measurable_const measurable_snd) ?_ measurable_const
  exact measurable_fst.inv.mul (Real.continuous_exp.measurable.comp
    (measurable_fst.inv.mul measurable_snd).neg)

/-- Backward shift scaling identity for `exponentialDensity m` when `0 ≤ z - α` and `0 ≤ z`. -/
theorem exponentialDensity_sub {m z α : ℝ} (hz : 0 ≤ z) (hza : 0 ≤ z - α) :
    exponentialDensity m (z - α) = exponentialDensity m z * Real.exp (α / m) := by
  rw [exponentialDensity_of_nonneg m hza, exponentialDensity_of_nonneg m hz]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Forward shift scaling identity for `exponentialDensity m` when `0 ≤ z` and `0 ≤ α`. -/
theorem exponentialDensity_add {m z α : ℝ} (hz : 0 ≤ z) (hα : 0 ≤ α) :
    exponentialDensity m (z + α) = exponentialDensity m z * Real.exp (-α / m) := by
  rw [exponentialDensity_of_nonneg m (add_nonneg hz hα), exponentialDensity_of_nonneg m hz]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Product exponential density `E_m(z) = ∏ x, E_{m_x}(z_x)`. -/
def prodExponentialDensity {N : ℕ} (m z : Fin N → ℝ) : ℝ :=
  ∏ x : Fin N, exponentialDensity (m x) (z x)

/-- Definitional formula for `prodExponentialDensity`. -/
theorem prodExponentialDensity_def {N : ℕ} (m z : Fin N → ℝ) :
    prodExponentialDensity m z = ∏ x : Fin N, exponentialDensity (m x) (z x) := by
  rw [prodExponentialDensity]

/-- Nonnegativity of `prodExponentialDensity m z` when `∀ x, 0 < m x`. -/
theorem prodExponentialDensity_nonneg {N : ℕ} {m : Fin N → ℝ} (hm : ∀ x, 0 < m x)
    (z : Fin N → ℝ) : 0 ≤ prodExponentialDensity m z :=
  Finset.prod_nonneg fun x _ ↦ exponentialDensity_nonneg (hm x) (z x)

/-- Joint Borel measurability of `(m, z) ↦ prodExponentialDensity m z`. -/
theorem measurable_prodExponentialDensity_uncurry (N : ℕ) :
    Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ prodExponentialDensity p.1 p.2) := by
  refine Finset.measurable_prod Finset.univ fun x _ ↦ ?_
  have hpair : Measurable fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ (p.1 x, p.2 x) :=
    ((measurable_pi_apply x).comp measurable_fst).prodMk
      ((measurable_pi_apply x).comp measurable_snd)
  exact measurable_exponentialDensity_uncurry.comp hpair

/-- Continuity of `m ↦ prodExponentialDensity m z` on `{m | ∀ x, a ≤ m x}` for `0 < a`. -/
theorem continuousOn_prodExponentialDensity_fst {N : ℕ} {a : ℝ} (ha : 0 < a)
    (z : Fin N → ℝ) :
    ContinuousOn (fun m : Fin N → ℝ ↦ prodExponentialDensity m z)
      {m | ∀ x : Fin N, a ≤ m x} := by
  have heq_prod : (fun m : Fin N → ℝ ↦ prodExponentialDensity m z) =
      fun m ↦ ∏ x : Fin N, exponentialDensity (m x) (z x) := by
    ext m; exact prodExponentialDensity_def m z
  rw [heq_prod]
  refine continuousOn_finsetProd Finset.univ fun x _ ↦ ?_
  by_cases hz : 0 ≤ z x
  · have heq : Set.EqOn (fun m : Fin N → ℝ ↦ exponentialDensity (m x) (z x))
        (fun m : Fin N → ℝ ↦ (m x)⁻¹ * Real.exp (-((m x)⁻¹ * z x)))
        {m | ∀ i : Fin N, a ≤ m i} := by
      intro m _
      exact exponentialDensity_of_nonneg (m x) hz
    refine ContinuousOn.congr ?_ heq
    intro m hm
    have hmx : m x ≠ 0 := (lt_of_lt_of_le ha (hm x)).ne'
    have h1 : ContinuousAt (fun m' : Fin N → ℝ ↦ (m' x)⁻¹) m :=
      ((continuous_apply x).continuousAt (x := m)).inv₀ hmx
    have h2 : ContinuousAt (fun m' : Fin N → ℝ ↦ Real.exp (-((m' x)⁻¹ * z x))) m :=
      Real.continuous_exp.continuousAt.comp ((h1.mul continuousAt_const).neg)
    exact (h1.mul h2).continuousWithinAt
  · have heq : Set.EqOn (fun m : Fin N → ℝ ↦ exponentialDensity (m x) (z x))
        (fun _ ↦ (0 : ℝ)) {m | ∀ i : Fin N, a ≤ m i} := by
      intro m _
      exact exponentialDensity_of_neg (m x) (not_le.mp hz)
    exact continuousOn_const.congr heq

/-- Invariant density `\mu_N^{T_A,T_B}(z)`: uniform mixture over the ordered simplex
`MeasureTheory.orderSimplex N TA TB` of inhomogeneous product exponential densities. -/
def heatInvariantDensity (N : ℕ) (TA TB : ℝ) (z : Fin N → ℝ) : ℝ :=
  (MeasureTheory.volume.real (MeasureTheory.orderSimplex N TA TB))⁻¹ *
    ∫ m in MeasureTheory.orderSimplex N TA TB, prodExponentialDensity m z

/-- Definitional formula for `heatInvariantDensity`. -/
theorem heatInvariantDensity_def (N : ℕ) (TA TB : ℝ) (z : Fin N → ℝ) :
    heatInvariantDensity N TA TB z =
      (MeasureTheory.volume.real (MeasureTheory.orderSimplex N TA TB))⁻¹ *
        ∫ m in MeasureTheory.orderSimplex N TA TB, prodExponentialDensity m z := by
  rw [heatInvariantDensity]

/-- Unnormalized simplex integral `∫ m in orderSimplex N TA TB, prodExponentialDensity m z`. -/
private def heatBaseDensity (N : ℕ) (TA TB : ℝ) (z : Fin N → ℝ) : ℝ :=
  ∫ m in MeasureTheory.orderSimplex N TA TB, prodExponentialDensity m z

private lemma heatInvariantDensity_eq_const_mul_base (N : ℕ) (TA TB : ℝ) (z : Fin N → ℝ) :
    heatInvariantDensity N TA TB z =
      (MeasureTheory.volume.real (MeasureTheory.orderSimplex N TA TB))⁻¹ *
        heatBaseDensity N TA TB z :=
  rfl

/-- Measurability of the invariant mixture density `heatInvariantDensity N TA TB`. -/
lemma measurable_heatInvariantDensity (N : ℕ) (TA TB : ℝ) :
    Measurable (heatInvariantDensity N TA TB) := by
  refine measurable_const.mul ?_
  have hsm : StronglyMeasurable
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ prodExponentialDensity p.2 p.1) :=
    ((measurable_prodExponentialDensity_uncurry N).comp measurable_swap).stronglyMeasurable
  exact (hsm.integral_prod_right' (ν := volume.restrict (orderSimplex N TA TB))).measurable

/-- Nonnegativity of `heatInvariantDensity N TA TB z` when `0 < TA`. -/
theorem heatInvariantDensity_nonneg {N : ℕ} {TA TB : ℝ} (hTA : 0 < TA) (z : Fin N → ℝ) :
    0 ≤ heatInvariantDensity N TA TB z := by
  rw [heatInvariantDensity_def]
  refine mul_nonneg (inv_nonneg.mpr MeasureTheory.measureReal_nonneg) ?_
  refine setIntegral_nonneg (measurableSet_orderSimplex N TA TB) fun m hm ↦ ?_
  exact prodExponentialDensity_nonneg (fun x ↦ lt_of_lt_of_le hTA (hm.2 x).1) z

/-- Vanishing of `prodExponentialDensity m z` outside `[0, ∞)^N`. -/
theorem prodExponentialDensity_eq_zero_of_not_nonneg {N : ℕ} {m z : Fin N → ℝ}
    (hz : ∃ x, z x < 0) : prodExponentialDensity m z = 0 := by
  obtain ⟨x, hx⟩ := hz
  rw [prodExponentialDensity_def]
  exact Finset.prod_eq_zero (Finset.mem_univ x) (exponentialDensity_of_neg (m x) hx)

/-- Vanishing of `heatInvariantDensity N TA TB z` outside `[0, ∞)^N`. -/
theorem heatInvariantDensity_eq_zero_of_not_nonneg {N : ℕ} {TA TB : ℝ} {z : Fin N → ℝ}
    (hz : ∃ x, z x < 0) : heatInvariantDensity N TA TB z = 0 := by
  rw [heatInvariantDensity_def]
  have hzero : (fun m : Fin N → ℝ ↦ prodExponentialDensity m z) = fun _ ↦ 0 := by
    ext m
    exact prodExponentialDensity_eq_zero_of_not_nonneg hz
  rw [hzero, integral_zero, mul_zero]

/-- Integrability of `m ↦ prodExponentialDensity m z` on `orderSimplex N TA TB` for `0 < TA`. -/
theorem integrableOn_orderSimplex_prodExponentialDensity {N : ℕ} {TA TB : ℝ} (hTA : 0 < TA)
    (z : Fin N → ℝ) :
    IntegrableOn (fun m : Fin N → ℝ ↦ prodExponentialDensity m z)
      (orderSimplex N TA TB) volume :=
  ((continuousOn_prodExponentialDensity_fst hTA z).mono
    (fun _ hm x ↦ (hm.2 x).1)).integrableOn_compact (isCompact_orderSimplex N TA TB)

private lemma lintegral_prodExponentialDensity_eq_one {N : ℕ} {m : Fin N → ℝ}
    (hm : ∀ x : Fin N, 0 < m x) :
    ∫⁻ z : Fin N → ℝ, ENNReal.ofReal (prodExponentialDensity m z) = 1 := by
  have heq : (fun z : Fin N → ℝ ↦ ENNReal.ofReal (prodExponentialDensity m z)) =
      fun z : Fin N → ℝ ↦ ∏ x : Fin N, ENNReal.ofReal (exponentialPDFReal (m x)⁻¹ (z x)) := by
    ext z
    rw [prodExponentialDensity_def, ENNReal.ofReal_prod_of_nonneg
      (fun x _ ↦ exponentialDensity_nonneg (hm x) (z x))]
    rfl
  rw [heq]
  have hpi : (volume : Measure (Fin N → ℝ)) = Measure.pi (fun _ : Fin N ↦ volume) := rfl
  rw [hpi, TauCeti.lintegral_fintype_prod_eq_prod (fun _ : Fin N ↦ volume)
    (fun x ↦ (measurable_exponentialPDFReal (m x)⁻¹).ennreal_ofReal)]
  have hunit (x : Fin N) :
      ∫⁻ u : ℝ, ENNReal.ofReal (exponentialPDFReal (m x)⁻¹ u) = 1 := by
    simpa [ProbabilityTheory.exponentialPDF] using
      ProbabilityTheory.lintegral_exponentialPDF_eq_one (inv_pos.mpr (hm x))
  simp_rw [hunit]
  simp

/-- Probability measure `heatInvariantMeasure N TA TB` with density `heatInvariantDensity`. -/
def heatInvariantMeasure (N : ℕ) (TA TB : ℝ) : Measure (Fin N → ℝ) :=
  MeasureTheory.volume.withDensity fun z ↦ ENNReal.ofReal (heatInvariantDensity N TA TB z)

/-- Definitional formula for `heatInvariantMeasure`. -/
theorem heatInvariantMeasure_def (N : ℕ) (TA TB : ℝ) :
    heatInvariantMeasure N TA TB =
      MeasureTheory.volume.withDensity fun z ↦ ENNReal.ofReal (heatInvariantDensity N TA TB z) := by
  rw [heatInvariantMeasure]

/-- `heatInvariantMeasure N TA TB` is a probability measure whenever `0 < TA < TB`. -/
theorem isProbabilityMeasure_heatInvariantMeasure {N : ℕ} {TA TB : ℝ}
    (hTA : 0 < TA) (hAB : TA < TB) :
    IsProbabilityMeasure (heatInvariantMeasure N TA TB) := by
  refine ⟨?_⟩
  rw [heatInvariantMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hvol_real : 0 < volume.real (orderSimplex N TA TB) := by
    rw [volume_real_orderSimplex N hAB.le]
    positivity
  have hvol_pos : 0 < volume (orderSimplex N TA TB) := by
    rw [volume_orderSimplex N hAB.le]
    exact ENNReal.ofReal_pos.mpr (by rw [← volume_real_orderSimplex N hAB.le]; exact hvol_real)
  have hvol_ne_top : volume (orderSimplex N TA TB) ≠ ⊤ :=
    (isCompact_orderSimplex N TA TB).measure_lt_top.ne
  have hz_eq (z : Fin N → ℝ) :
      ENNReal.ofReal (heatInvariantDensity N TA TB z) =
        ENNReal.ofReal (volume.real (orderSimplex N TA TB))⁻¹ *
          ∫⁻ m in orderSimplex N TA TB, ENNReal.ofReal (prodExponentialDensity m z) := by
    rw [heatInvariantDensity_def, ENNReal.ofReal_mul (inv_nonneg.mpr hvol_real.le),
      ofReal_integral_eq_lintegral_ofReal
        (integrableOn_orderSimplex_prodExponentialDensity hTA z)
        (ae_restrict_of_forall_mem (measurableSet_orderSimplex N TA TB) fun m hm ↦
          prodExponentialDensity_nonneg (fun x ↦ lt_of_lt_of_le hTA (hm.2 x).1) z)]
  simp_rw [hz_eq]
  have hmeas_z : Measurable fun z : Fin N → ℝ ↦
      ∫⁻ m in orderSimplex N TA TB, ENNReal.ofReal (prodExponentialDensity m z) :=
    Measurable.lintegral_prod_left'
      ((measurable_prodExponentialDensity_uncurry N).ennreal_ofReal)
  rw [lintegral_const_mul _ hmeas_z]
  have hswap :
      (∫⁻ z : Fin N → ℝ,
        ∫⁻ m in orderSimplex N TA TB, ENNReal.ofReal (prodExponentialDensity m z)) =
      ∫⁻ m in orderSimplex N TA TB,
        ∫⁻ z : Fin N → ℝ, ENNReal.ofReal (prodExponentialDensity m z) := by
    have hmeas_p : AEMeasurable
        (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ ENNReal.ofReal (prodExponentialDensity p.2 p.1))
        ((volume : Measure (Fin N → ℝ)).prod (volume.restrict (orderSimplex N TA TB))) :=
      (((measurable_prodExponentialDensity_uncurry N).comp
        measurable_swap).ennreal_ofReal).aemeasurable
    rw [← lintegral_prod _ hmeas_p, lintegral_prod_symm _ hmeas_p]
  rw [hswap]
  have hcongr :
      (∫⁻ m in orderSimplex N TA TB,
        ∫⁻ z : Fin N → ℝ, ENNReal.ofReal (prodExponentialDensity m z)) =
      ∫⁻ _ in orderSimplex N TA TB, (1 : ℝ≥0∞) := by
    refine setLIntegral_congr_fun (measurableSet_orderSimplex N TA TB) fun m hm ↦ ?_
    exact lintegral_prodExponentialDensity_eq_one (fun x ↦ lt_of_lt_of_le hTA (hm.2 x).1)
  rw [hcongr, setLIntegral_const, one_mul, measureReal_def,
    ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hvol_pos.ne' hvol_ne_top),
    ENNReal.ofReal_toReal hvol_ne_top]
  exact ENNReal.inv_mul_cancel hvol_pos.ne' hvol_ne_top

/-- Normalization `∫ z, heatInvariantDensity N TA TB z = 1` and integrability for `0 < TA < TB`. -/
theorem integrable_heatInvariantDensity {N : ℕ} {TA TB : ℝ} (hTA : 0 < TA) (hAB : TA < TB) :
    Integrable (heatInvariantDensity N TA TB) volume := by
  have hprob := isProbabilityMeasure_heatInvariantMeasure (N := N) hTA hAB
  have htot : ∫⁻ z, ENNReal.ofReal (heatInvariantDensity N TA TB z) ≠ ⊤ := by
    have h1 := hprob.measure_univ
    rw [heatInvariantMeasure_def, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at h1
    rw [h1]
    exact ENNReal.one_ne_top
  refine ⟨(measurable_heatInvariantDensity N TA TB).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (fun z ↦ ‖heatInvariantDensity N TA TB z‖ₑ) =
      fun z ↦ ENNReal.ofReal (heatInvariantDensity N TA TB z) := by
    ext z
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (heatInvariantDensity_nonneg hTA z)]
  rw [heq]
  exact lt_top_iff_ne_top.mpr htot

/-- Normalization `∫ z, heatInvariantDensity N TA TB z = 1` for `0 < TA < TB`. -/
theorem integral_heatInvariantDensity_eq_one {N : ℕ} {TA TB : ℝ}
    (hTA : 0 < TA) (hAB : TA < TB) :
    ∫ z : Fin N → ℝ, heatInvariantDensity N TA TB z = 1 := by
  have hprob := isProbabilityMeasure_heatInvariantMeasure (N := N) hTA hAB
  have hint := integrable_heatInvariantDensity (N := N) hTA hAB
  have hl : ∫⁻ z, ENNReal.ofReal (heatInvariantDensity N TA TB z) = 1 := by
    have h1 := hprob.measure_univ
    rw [heatInvariantMeasure_def, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at h1
    exact h1
  have heq : ENNReal.ofReal (∫ z, heatInvariantDensity N TA TB z) = 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (heatInvariantDensity_nonneg hTA)),
      hl]
  have hnonneg : 0 ≤ ∫ z, heatInvariantDensity N TA TB z :=
    integral_nonneg (heatInvariantDensity_nonneg hTA)
  rw [← ENNReal.ofReal_one] at heq
  exact (ENNReal.ofReal_eq_ofReal_iff hnonneg zero_le_one).mp heq

/-! ### Section 4: Moment Generating Function, Antiderivative, and Laplace–Frullani Proof -/

/-- Exponential moment generating function `\mathcal{F}_m(t) = (1 - t m)⁻¹`. -/
def exponentialMGF (m t : ℝ) : ℝ :=
  (1 - t * m)⁻¹

/-- Definitional formula for `exponentialMGF`. -/
theorem exponentialMGF_def (m t : ℝ) :
    exponentialMGF m t = (1 - t * m)⁻¹ := by
  rw [exponentialMGF]

/-- Product exponential MGF `\mathcal{F}_{\underline m}(\underline t)`. -/
def prodExponentialMGF {N : ℕ} (m t : Fin N → ℝ) : ℝ :=
  ∏ x : Fin N, exponentialMGF (m x) (t x)

/-- Definitional formula for `prodExponentialMGF`. -/
theorem prodExponentialMGF_def {N : ℕ} (m t : Fin N → ℝ) :
    prodExponentialMGF m t = ∏ x : Fin N, exponentialMGF (m x) (t x) := by
  rw [prodExponentialMGF]

private lemma exponentialMGF_pos {m t : ℝ} (hm : 0 < m) (ht : t < m⁻¹) :
    0 < exponentialMGF m t := by
  rw [exponentialMGF_def, inv_pos]
  nlinarith [mul_inv_cancel₀ hm.ne']

private lemma prodExponentialMGF_pos {N : ℕ} {m t : Fin N → ℝ}
    (hm : ∀ x, 0 < m x) (ht : ∀ x, t x < (m x)⁻¹) :
    0 < prodExponentialMGF m t := by
  rw [prodExponentialMGF_def]
  exact Finset.prod_pos fun x _ ↦ exponentialMGF_pos (hm x) (ht x)

/-- Evaluation of the exponential MGF via `TauCeti.Probability.mgf_id_expMeasure`. -/
theorem integral_Ioi_exponentialDensity_mul_exp {m t : ℝ} (hm : 0 < m) (ht : t < m⁻¹) :
    IntegrableOn (fun z : ℝ ↦ exponentialDensity m z * Real.exp (t * z)) (Set.Ioi 0) volume ∧
      ∫ z : ℝ in Set.Ioi 0, exponentialDensity m z * Real.exp (t * z) = exponentialMGF m t := by
  have hr : 0 < m⁻¹ := inv_pos.mpr hm
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (t * x)) (ProbabilityTheory.expMeasure m⁻¹) :=
    (TauCeti.Probability.integrable_exp_mul_expMeasure_iff hr).mpr ht
  have hint_Ioi : IntegrableOn
      (fun x : ℝ ↦ (m⁻¹ * Real.exp (-(m⁻¹ * x))) * Real.exp (t * x)) (Set.Ioi 0) volume := by
    simpa [smul_eq_mul] using
      (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr
        (fun x : ℝ ↦ Real.exp (t * x))).mp hint_exp
  have hcongr : Set.EqOn (fun z : ℝ ↦ exponentialDensity m z * Real.exp (t * z))
      (fun z : ℝ ↦ (m⁻¹ * Real.exp (-(m⁻¹ * z))) * Real.exp (t * z)) (Set.Ioi 0) := by
    intro z hz
    dsimp only
    rw [exponentialDensity_of_nonneg m (Set.mem_Ioi.mp hz).le]
  refine ⟨hint_Ioi.congr_fun hcongr.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  have heq : (∫ z : ℝ in Set.Ioi 0, (m⁻¹ * Real.exp (-(m⁻¹ * z))) * Real.exp (t * z)) =
      ∫ x : ℝ, Real.exp (t * x) ∂ProbabilityTheory.expMeasure m⁻¹ := by
    simpa [smul_eq_mul] using
      (TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr
        (fun x : ℝ ↦ Real.exp (t * x))).symm
  rw [heq]
  have hmgf : (∫ x : ℝ, Real.exp (t * x) ∂ProbabilityTheory.expMeasure m⁻¹) =
      ProbabilityTheory.mgf id (ProbabilityTheory.expMeasure m⁻¹) t :=
    rfl
  rw [hmgf, TauCeti.Probability.mgf_id_expMeasure hr ht, exponentialMGF_def]
  have hsub : m⁻¹ - t ≠ 0 := sub_ne_zero.mpr ht.ne'
  field_simp [hm.ne', hsub]

/-- Integrability and closed-form truncated MGF of `exponentialDensity m` on `(0, α)`. -/
lemma integral_Ioo_exponentialDensity_mul_exp {m t α : ℝ}
    (hm : 0 < m) (ht : t < m⁻¹) (hα : 0 ≤ α) :
    IntegrableOn (fun z : ℝ ↦ exponentialDensity m z * Real.exp (t * z)) (Set.Ioo 0 α) volume ∧
      ∫ z : ℝ in Set.Ioo 0 α, exponentialDensity m z * Real.exp (t * z) =
        (1 - Real.exp ((t - m⁻¹) * α)) * exponentialMGF m t := by
  have hint := (integral_Ioi_exponentialDensity_mul_exp hm ht).1.mono_set
    (fun _ hx ↦ hx.1 : Set.Ioo 0 α ⊆ Set.Ioi 0)
  refine ⟨hint, ?_⟩
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hα]
  have hcongr : Set.EqOn (fun z : ℝ ↦ exponentialDensity m z * Real.exp (t * z))
      (fun z : ℝ ↦ m⁻¹ * Real.exp (-((m⁻¹ - t) * z))) (Set.uIcc 0 α) := by
    intro z hz
    rw [Set.uIcc_of_le hα] at hz
    dsimp only
    rw [exponentialDensity_of_nonneg m hz.1, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [intervalIntegral.integral_congr hcongr]
  have hw : m⁻¹ - t ≠ 0 := sub_ne_zero.mpr ht.ne'
  have hderiv : ∀ z ∈ Set.uIcc 0 α,
      HasDerivAt (fun x : ℝ ↦ -(m⁻¹ / (m⁻¹ - t)) * Real.exp (-((m⁻¹ - t) * x)))
        (m⁻¹ * Real.exp (-((m⁻¹ - t) * z))) z := by
    intro z _
    have h1 : HasDerivAt (fun x : ℝ ↦ -((m⁻¹ - t) * x)) (-(m⁻¹ - t)) z := by
      have h0 : HasDerivAt (fun x : ℝ ↦ -((m⁻¹ - t) * x)) (-(m⁻¹ - t) * 1) z :=
        ((hasDerivAt_id' z).const_mul (-(m⁻¹ - t))).congr_of_eventuallyEq
          (Eventually.of_forall fun x ↦ by dsimp only; ring)
      simpa only [mul_one] using h0
    have h1mt : 1 - m * t ≠ 0 := by nlinarith [mul_inv_cancel₀ hm.ne']
    refine ((h1.exp).const_mul (-(m⁻¹ / (m⁻¹ - t)))).congr_deriv ?_
    field_simp [hm.ne', hw, h1mt]
  have hint_iv : IntervalIntegrable (fun z : ℝ ↦ m⁻¹ * Real.exp (-((m⁻¹ - t) * z)))
      volume 0 α :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id).neg)).intervalIntegrable 0 α
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv, exponentialMGF_def]
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
  have hexp : -((m⁻¹ - t) * α) = (t - m⁻¹) * α := by ring
  rw [hexp]
  field_simp [hm.ne', hw]
  ring

/-- Integrability and closed-form tail MGF of `exponentialDensity m` on `(α, ∞)`. -/
lemma integral_Ioi_tail_exponentialDensity_mul_exp {m t α : ℝ}
    (hm : 0 < m) (ht : t < m⁻¹) (hα : 0 ≤ α) :
    IntegrableOn (fun z : ℝ ↦ exponentialDensity m z * Real.exp (t * z)) (Set.Ioi α) volume ∧
      ∫ z : ℝ in Set.Ioi α, exponentialDensity m z * Real.exp (t * z) =
        Real.exp ((t - m⁻¹) * α) * exponentialMGF m t := by
  have hIoi := integral_Ioi_exponentialDensity_mul_exp hm ht
  have hint_tail : IntegrableOn (fun z : ℝ ↦ exponentialDensity m z * Real.exp (t * z))
      (Set.Ioi α) volume :=
    hIoi.1.mono_set (Set.Ioi_subset_Ioi hα)
  refine ⟨hint_tail, ?_⟩
  rcases eq_or_lt_of_le hα with rfl | hα0
  · simp [hIoi.2]
  have hIci : IntegrableOn (fun z : ℝ ↦ exponentialDensity m z * Real.exp (t * z))
      (Set.Ici α) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact hint_tail
  have hIoo := integral_Ioo_exponentialDensity_mul_exp hm ht hα
  have hunion : Set.Ioo (0 : ℝ) α ∪ Set.Ici α = Set.Ioi 0 := by
    ext x
    simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ici, Set.mem_Ioi]
    constructor
    · rintro (⟨hx0, _⟩ | hxa)
      · exact hx0
      · exact hα0.trans_le hxa
    · intro hx0
      exact (lt_or_ge x α).imp (fun h ↦ ⟨hx0, h⟩) id
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) α) (Set.Ici α) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_le_of_gt hx1.2 hx2
  have hsplit : (∫ z in Set.Ioi 0, exponentialDensity m z * Real.exp (t * z)) =
      (∫ z in Set.Ioo 0 α, exponentialDensity m z * Real.exp (t * z)) +
      ∫ z in Set.Ici α, exponentialDensity m z * Real.exp (t * z) := by
    rw [← hunion, setIntegral_union hdisj measurableSet_Ici hIoo.1 hIci]
  have hIci_eq : (∫ z in Set.Ici α, exponentialDensity m z * Real.exp (t * z)) =
      ∫ z in Set.Ioi α, exponentialDensity m z * Real.exp (t * z) :=
    MeasureTheory.integral_Ici_eq_integral_Ioi
  rw [hIoi.2, hIoo.2, hIci_eq] at hsplit
  linarith

/-- Antiderivative `F_m(t)` of `m ↦ \mathcal{F}_m(t)` satisfying `F_0(t) = 0`. -/
def expMGFAntideriv (m t : ℝ) : ℝ :=
  if t = 0 then m else -(t⁻¹) * Real.log (1 - t * m)

/-- Definitional formula for `expMGFAntideriv`. -/
theorem expMGFAntideriv_def (m t : ℝ) :
    expMGFAntideriv m t = if t = 0 then m else -(t⁻¹) * Real.log (1 - t * m) := by
  rw [expMGFAntideriv]

@[simp]
theorem expMGFAntideriv_zero_left (t : ℝ) : expMGFAntideriv 0 t = 0 := by
  rw [expMGFAntideriv_def]
  split_ifs <;> simp

/-- Representation `expMGFAntideriv m t = t⁻¹ * log (exponentialMGF m t)` for `t ≠ 0`. -/
theorem expMGFAntideriv_eq_inv_mul_log {m t : ℝ} (ht : t ≠ 0) :
    expMGFAntideriv m t = t⁻¹ * Real.log (exponentialMGF m t) := by
  rw [expMGFAntideriv_def, ite_eq_right ht, exponentialMGF_def,
    Real.log_inv (1 - t * m)]
  ring

/-- Identity `log (exponentialMGF m t) = t * expMGFAntideriv m t` for all `m, t`. -/
theorem log_exponentialMGF_eq_mul_antideriv (m t : ℝ) :
    Real.log (exponentialMGF m t) = t * expMGFAntideriv m t := by
  by_cases ht : t = 0
  · subst ht
    simp [exponentialMGF_def]
  · rw [expMGFAntideriv_eq_inv_mul_log ht, ← mul_assoc, mul_inv_cancel₀ ht, one_mul]

/-- Derivative `∂_m (expMGFAntideriv m t) = exponentialMGF m t` when `t * m < 1`. -/
theorem hasDerivAt_expMGFAntideriv {m t : ℝ} (htm : t * m < 1) :
    HasDerivAt (fun m' : ℝ ↦ expMGFAntideriv m' t) (exponentialMGF m t) m := by
  by_cases ht : t = 0
  · subst ht
    have hfun : (fun m' : ℝ ↦ expMGFAntideriv m' 0) = id := by
      ext m'
      simp [expMGFAntideriv_def]
    rw [hfun, exponentialMGF_def]
    simpa using hasDerivAt_id m
  · have heq : (fun m' : ℝ ↦ expMGFAntideriv m' t) =
        fun m' : ℝ ↦ -(t⁻¹) * Real.log (1 - t * m') := by
      ext m'
      rw [expMGFAntideriv_def, ite_eq_right ht]
    rw [heq, exponentialMGF_def]
    have hlin : HasDerivAt (fun m' : ℝ ↦ 1 - t * m') (-t) m := by
      simpa only [mul_one] using ((hasDerivAt_id' m).const_mul t).const_sub (1 : ℝ)
    have hpos : 1 - t * m ≠ 0 := (sub_pos.mpr htm).ne'
    refine ((hlin.log hpos).const_mul (-(t⁻¹))).congr_deriv ?_
    field_simp [ht]

/-- Interval integral `∫ m' in 0..m, exponentialMGF m' t = expMGFAntideriv m t`. -/
theorem intervalIntegral_exponentialMGF {m t : ℝ} (hm : 0 ≤ m) (htm : t * m < 1) :
    ∫ m' in (0 : ℝ)..m, exponentialMGF m' t = expMGFAntideriv m t := by
  have hsub : ∀ m' ∈ Set.uIcc 0 m,
      HasDerivAt (fun x : ℝ ↦ expMGFAntideriv x t) (exponentialMGF m' t) m' := by
    intro m' hm'
    rw [Set.uIcc_of_le hm] at hm'
    have htm' : t * m' < 1 := by
      rcases le_or_gt t 0 with ht0 | ht0
      · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg ht0 hm'.1) zero_lt_one
      · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm'.2 ht0.le) htm
    exact hasDerivAt_expMGFAntideriv htm'
  have hcont : ContinuousOn (fun m' : ℝ ↦ exponentialMGF m' t) (Set.Icc 0 m) := by
    intro m' hm'
    have htm' : t * m' < 1 := by
      rcases le_or_gt t 0 with ht0 | ht0
      · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg ht0 hm'.1) zero_lt_one
      · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm'.2 ht0.le) htm
    have hne : 1 - t * m' ≠ 0 := (sub_pos.mpr htm').ne'
    have h1 : ContinuousAt (fun x : ℝ ↦ 1 - t * x) m' :=
      continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
    exact (h1.inv₀ hne).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hsub
    (hcont.intervalIntegrable_of_Icc hm), expMGFAntideriv_zero_left, sub_zero]

end Papers.arxiv_2307_02793
