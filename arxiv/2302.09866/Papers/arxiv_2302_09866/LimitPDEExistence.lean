module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Barret, Niccolò Torri,
   "Hydrodynamic limit of the Schelling model with spontaneous Glauber and Kawasaki dynamics",
   arXiv:2302.09866v2, https://arxiv.org/abs/2302.09866, DOI: https://doi.org/10.1214/24-ejp1078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09866.ApproxMildPDE

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Existence, Non-Uniqueness, and Monotone Envelope Solutions for the Limiting Schelling PDE

Formalizes the subdifferential mild formulation of the limiting Schelling PDE in centered (`v`) and
`[0, 1]`-density (`u = (v + 1) / 2`) coordinates (Section 6.2.1, `\label{def:subdiff}`,
`\label{eq:limitePDE}`, `\label{eq:hydrlimit}`), reusable Arzelà–Ascoli compact-exhaustion diagonal
precompactness and weak-`L²` / Mazur subdifferential closure yielding existence of global mild
solutions (Section 6.2.1, `\label{prop:existence_sol_PDE}`), three explicit pairwise-distinct
homogeneous solutions from the threshold datum `2ρ(T)` (Section 6.2.2, `\label{rem:non-unique}`),
and the monotone lower/upper Duhamel iteration bracketing every mild solution (Section 6.2.2,
`\label{rem:monotone}`), in `arXiv:2302.09866v2`. All results are proved under standard Lean axioms.

## Main declarations

* `IsSubdiffMildSolution`, `IsGlobalSubdiffMildSolution`,
  `isSubdiffMildSolution_iff_exists_measurable_bounded`: centered subdifferential mild solution
  predicates (`\label{def:subdiff}`) and Borel-measurable `[-1, 1]`-bounded forcing equivalence.
* `IsLimitDensityMildSolution`, `IsGlobalLimitDensityMildSolution`,
  `isLimitDensityMildSolution_iff_isSubdiffMildSolution`,
  `IsLimitDensityMildSolution.exists_torusDuhamel`: `[0, 1]`-density mild solution predicates for
  `\label{eq:hydrlimit}` / `\label{eq:limitePDE}`, equivalence with `IsSubdiffMildSolution`, and
  `2β`-damped Duhamel representation.
* `exists_subseq_tendstoUniformlyOn_of_approx_torusDuhamel`,
  `isSubdiffMildSolution_of_tendsto_approx_torusDuhamel`,
  `isGlobalSubdiffMildSolution_of_tendsto_approx_torusDuhamel`: reusable Arzelà–Ascoli diagonal
  extraction and weak-`L²` / Mazur subdifferential closure for approximate Duhamel sequences.
* `isGlobalSubdiffMildSolution_of_tendsto_schellingApproxSol`,
  `exists_globalSubdiffMildSolution`, `exists_globalLimitDensityMildSolution`: existence of global
  centered and `[0, 1]`-density mild solutions (`\label{prop:existence_sol_PDE}`).
* `nonUniqueSol1`, `nonUniqueSol2`, `nonUniqueSol3`, `nonUniqueSol_strict_order`: three explicit
  pairwise-distinct mild solutions from `v₀ ≡ 2ρ(T)` (`\label{rem:non-unique}`).
* `lowerSubdiffOp`, `upperSubdiffOp`, `lowerSubdiffIter`, `upperSubdiffIter`,
  `lowerSubdiffIter_le_upperSubdiffIter_sandwich`, `isSubdiffMildSolution_mem_iter_interval`:
  monotone Duhamel envelope operators and minimal/maximal Picard brackets (`\label{rem:monotone}`).

## Source correspondence (`schelling_fin1_arxiv_fev2023_v2.tex`)

* `\label{eq:hydrlimit}`, `\label{eq:limitePDE}`, `\label{eq:limitePDE-3}`, `\label{def:subdiff}`:
  `IsSubdiffMildSolution`, `IsGlobalSubdiffMildSolution`,
  `isSubdiffMildSolution_iff_exists_measurable_bounded`, `IsLimitDensityMildSolution`,
  `IsGlobalLimitDensityMildSolution`, `isLimitDensityMildSolution_iff_isSubdiffMildSolution`,
  `IsLimitDensityMildSolution.exists_torusDuhamel`.
* `\label{prop:existence_sol_PDE}`: `exists_subseq_tendstoUniformlyOn_of_approx_torusDuhamel`,
  `isSubdiffMildSolution_of_tendsto_approx_torusDuhamel`,
  `isGlobalSubdiffMildSolution_of_tendsto_approx_torusDuhamel`,
  `isGlobalSubdiffMildSolution_of_tendsto_schellingApproxSol`,
  `exists_globalSubdiffMildSolution`, `exists_globalLimitDensityMildSolution`.
* `\label{rem:non-unique}`: `nonUniqueSol1`, `nonUniqueSol2`, `nonUniqueSol3`,
  `isGlobalSubdiffMildSolution_nonUniqueSol1`, `isGlobalSubdiffMildSolution_nonUniqueSol2`,
  `isGlobalSubdiffMildSolution_nonUniqueSol3`, `nonUniqueSol_strict_order`.
* `\label{rem:monotone}`: `lowerSubdiffOp`, `upperSubdiffOp`, `lowerSubdiffOp_mono`,
  `upperSubdiffOp_mono`, `lowerSubdiffOp_le_upperSubdiffOp`, `lowerSubdiffIter`, `upperSubdiffIter`,
  `lowerSubdiffIter_le_upperSubdiffIter_sandwich`, `isSubdiffMildSolution_mem_iter_interval`.

## Formalization notes

None.
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Metric Real Set Topology
open scoped BigOperators NNReal ENNReal

namespace Papers.arxiv_2302_09866

/-! ### 1. Subdifferential Mild Formulation of the Limiting PDE (`def:subdiff`) -/

/-- Mild solution on `[0, τ] × 𝕋^d` to the limiting centered subdifferential PDE. -/
def IsSubdiffMildSolution {d : ℕ} (T α β τ : ℝ)
    (v₀ : UnitAddTorus (Fin d) → ℝ) (v : ℝ → UnitAddTorus (Fin d) → ℝ) : Prop :=
  ∃ w : ℝ → UnitAddTorus (Fin d) → ℝ,
    MemLp (Function.uncurry w) 2 ((volume.restrict (Icc 0 τ)).prod volume) ∧
    (∀ᵐ p : ℝ × UnitAddTorus (Fin d) ∂((volume.restrict (Icc 0 τ)).prod volume),
      w p.1 p.2 ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ)
        (fun q ↦ (schellingPotential T q : EReal)) (v p.1 p.2)) ∧
    ∀ t ∈ Icc 0 τ, ∀ x, v t x = torusDuhamel (2 * β + 1) (4 * α) v₀ w t x

/-- Definitional expansion of `IsSubdiffMildSolution`. -/
theorem isSubdiffMildSolution_def {d : ℕ} (T α β τ : ℝ)
    (v₀ : UnitAddTorus (Fin d) → ℝ) (v : ℝ → UnitAddTorus (Fin d) → ℝ) :
    IsSubdiffMildSolution T α β τ v₀ v = ∃ w : ℝ → UnitAddTorus (Fin d) → ℝ,
      MemLp (Function.uncurry w) 2 ((volume.restrict (Icc 0 τ)).prod volume) ∧
      (∀ᵐ p : ℝ × UnitAddTorus (Fin d) ∂((volume.restrict (Icc 0 τ)).prod volume),
        w p.1 p.2 ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ)
          (fun q ↦ (schellingPotential T q : EReal)) (v p.1 p.2)) ∧
      ∀ t ∈ Icc 0 τ, ∀ x, v t x = torusDuhamel (2 * β + 1) (4 * α) v₀ w t x := rfl

@[simp]
theorem isSubdiffMildSolution_iff {d : ℕ} {T α β τ : ℝ}
    {v₀ : UnitAddTorus (Fin d) → ℝ} {v : ℝ → UnitAddTorus (Fin d) → ℝ} :
    IsSubdiffMildSolution T α β τ v₀ v ↔ ∃ w : ℝ → UnitAddTorus (Fin d) → ℝ,
      MemLp (Function.uncurry w) 2 ((volume.restrict (Icc 0 τ)).prod volume) ∧
      (∀ᵐ p : ℝ × UnitAddTorus (Fin d) ∂((volume.restrict (Icc 0 τ)).prod volume),
        w p.1 p.2 ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ)
          (fun q ↦ (schellingPotential T q : EReal)) (v p.1 p.2)) ∧
      ∀ t ∈ Icc 0 τ, ∀ x, v t x = torusDuhamel (2 * β + 1) (4 * α) v₀ w t x := Iff.rfl

/-- Global mild solution on `[0, ∞) × 𝕋^d` to the limiting centered subdifferential PDE. -/
def IsGlobalSubdiffMildSolution {d : ℕ} (T α β : ℝ)
    (v₀ : UnitAddTorus (Fin d) → ℝ) (v : ℝ → UnitAddTorus (Fin d) → ℝ) : Prop :=
  ∀ τ > 0, IsSubdiffMildSolution T α β τ v₀ v

/-- Definitional expansion of `IsGlobalSubdiffMildSolution`. -/
theorem isGlobalSubdiffMildSolution_def {d : ℕ} (T α β : ℝ)
    (v₀ : UnitAddTorus (Fin d) → ℝ) (v : ℝ → UnitAddTorus (Fin d) → ℝ) :
    IsGlobalSubdiffMildSolution T α β v₀ v = (∀ τ > 0, IsSubdiffMildSolution T α β τ v₀ v) := rfl

@[simp]
theorem isGlobalSubdiffMildSolution_iff {d : ℕ} {T α β : ℝ}
    {v₀ : UnitAddTorus (Fin d) → ℝ} {v : ℝ → UnitAddTorus (Fin d) → ℝ} :
    IsGlobalSubdiffMildSolution T α β v₀ v ↔ ∀ τ > 0, IsSubdiffMildSolution T α β τ v₀ v := Iff.rfl

/-- Unit bound `|schellingHInf T q| ≤ 1` for `T ∈ [0, 1]`. -/
theorem abs_schellingHInf_le_one {T : ℝ} (hT : T ∈ Icc 0 1) (q : ℝ) : |schellingHInf T q| ≤ 1 := by
  have h2ρ : 2 * thresholdShift T ≤ 1 := by linarith [thresholdShift_le_half hT]
  rw [schellingHInf_def, abs_le]; split_ifs <;> constructor <;> linarith [thresholdShift_nonneg T]

/-- Unit bound `|schellingHInfRight T q| ≤ 1` for `T ∈ [0, 1]`. -/
theorem abs_schellingHInfRight_le_one {T : ℝ} (hT : T ∈ Icc 0 1) (q : ℝ) :
    |schellingHInfRight T q| ≤ 1 := by
  have h2ρ : 2 * thresholdShift T ≤ 1 := by linarith [thresholdShift_le_half hT]
  rw [schellingHInfRight_def, abs_le]
  split_ifs <;> constructor <;> linarith [thresholdShift_nonneg T]

/-- Monotonicity of `schellingHInfRight T` on `ℝ` for `T ∈ [0, 1]`. -/
theorem schellingHInfRight_mono {T : ℝ} (hT : T ∈ Icc 0 1) : Monotone (schellingHInfRight T) := by
  have h2ρ : 2 * thresholdShift T ≤ 1 := by linarith [thresholdShift_le_half hT]
  intro x y hxy; rw [schellingHInfRight_def, schellingHInfRight_def]; split_ifs <;> linarith

/-- Characterization of `IsSubdiffMildSolution` via a jointly Borel measurable subdifferential
selection `w` bounded everywhere by `1`. -/
theorem isSubdiffMildSolution_iff_exists_measurable_bounded {d : ℕ} {T : ℝ} (hT : T ∈ Icc 0 1)
    (α β τ : ℝ) (v₀ : UnitAddTorus (Fin d) → ℝ) (v : ℝ → UnitAddTorus (Fin d) → ℝ) :
    IsSubdiffMildSolution T α β τ v₀ v ↔ ∃ w : ℝ → UnitAddTorus (Fin d) → ℝ,
      Measurable (Function.uncurry w) ∧ (∀ t x, |w t x| ≤ 1) ∧
      (∀ᵐ p : ℝ × UnitAddTorus (Fin d) ∂((volume.restrict (Icc 0 τ)).prod volume),
        schellingHInf T (v p.1 p.2) ≤ w p.1 p.2 ∧
          w p.1 p.2 ≤ schellingHInfRight T (v p.1 p.2)) ∧
      ∀ t ∈ Icc 0 τ, ∀ x, v t x = torusDuhamel (2 * β + 1) (4 * α) v₀ w t x := by
  set μ : Measure (ℝ × UnitAddTorus (Fin d)) := (volume.restrict (Icc 0 τ)).prod volume
  have : IsFiniteMeasure μ := isFiniteMeasure_spacetime_Icc d τ
  constructor
  · rintro ⟨w, hw_lp, hw_sub, hv_eq⟩
    have hw_meas : AEStronglyMeasurable (Function.uncurry w) μ := hw_lp.aestronglyMeasurable
    set w' : ℝ → UnitAddTorus (Fin d) → ℝ :=
      fun t x ↦ max (-1) (min 1 (hw_meas.mk (Function.uncurry w) (t, x)))
    have hw_ae_int : ∀ᵐ p ∂μ, schellingHInf T (v p.1 p.2) ≤ w p.1 p.2 ∧
        w p.1 p.2 ≤ schellingHInfRight T (v p.1 p.2) :=
      hw_sub.mono fun p hp ↦ (mem_subdifferential_schellingPotential_iff hT _ _).mp hp
    have hw'_ae : Function.uncurry w' =ᵐ[μ] Function.uncurry w := by
      filter_upwards [hw_meas.ae_eq_mk, hw_ae_int] with p hp_mk hp_int
      have hlo : -1 ≤ w p.1 p.2 := (abs_le.mp (abs_schellingHInf_le_one hT _)).1.trans hp_int.1
      have hhi : w p.1 p.2 ≤ 1 :=
        hp_int.2.trans (abs_le.mp (abs_schellingHInfRight_le_one hT _)).2
      have hW : hw_meas.mk (Function.uncurry w) (p.1, p.2) = w p.1 p.2 := hp_mk.symm
      simp only [Function.uncurry, w', hW, min_eq_right hhi, max_eq_right hlo]
    have hw'_m : Measurable (Function.uncurry w') :=
      measurable_const.max (measurable_const.min hw_meas.stronglyMeasurable_mk.measurable)
    refine ⟨w', hw'_m,
      fun t x ↦ abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, ?_, ?_⟩
    · filter_upwards [hw'_ae, hw_ae_int] with p hp_eq hp_int
      have hpeq : w' p.1 p.2 = w p.1 p.2 := hp_eq; rwa [hpeq]
    · intro t ht x; rw [hv_eq t ht x]
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · simp
      · rw [torusDuhamel_def, torusDuhamel_def]; congr 1
        have hslice := ae_restrict_of_ae_restrict_of_subset
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
          (Measure.ae_ae_of_ae_prod hw'_ae.symm)
        have hlt : ∀ᵐ s ∂(volume.restrict (Ioc 0 t)), s < t := by
          rw [← restrict_Ioo_eq_restrict_Ioc]
          exact (ae_restrict_mem measurableSet_Ioo).mono fun _ hs ↦ hs.2
        refine intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict ?_)
        rw [uIoc_of_le ht_pos.le]; filter_upwards [hslice, hlt] with s hs_eq hs_lt
        exact torusDampedSemigroup_congr_ae (sub_pos.mpr hs_lt) hs_eq x
  · rintro ⟨w, hw_m, hw_b, hw_int, hv_eq⟩
    refine ⟨w, MemLp.of_bound hw_m.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p ↦ by
      simpa [Real.norm_eq_abs, Function.uncurry] using hw_b p.1 p.2),
      hw_int.mono fun p hp ↦ (mem_subdifferential_schellingPotential_iff hT _ _).mpr hp, hv_eq⟩

/-- Every subdifferential mild solution equals `v₀` at `t = 0`. -/
theorem IsSubdiffMildSolution.zero_eq {d : ℕ} {T α β τ : ℝ} (hτ : 0 ≤ τ)
    {v₀ : UnitAddTorus (Fin d) → ℝ} {v : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hv : IsSubdiffMildSolution T α β τ v₀ v) (x : UnitAddTorus (Fin d)) : v 0 x = v₀ x := by
  obtain ⟨w, -, -, hv_eq⟩ := hv; simpa using hv_eq 0 ⟨le_rfl, hτ⟩ x

/-- Every subdifferential mild solution on `[0, τ]` with `|v₀| ≤ 1`, `0 < α`, `0 ≤ β` satisfies
`|v t x| ≤ 1`. -/
theorem IsSubdiffMildSolution.abs_le_one {d : ℕ} {T : ℝ} (hT : T ∈ Icc 0 1)
    {α β τ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) {v₀ : UnitAddTorus (Fin d) → ℝ}
    (hv₀_b : ∀ x, |v₀ x| ≤ 1) {v : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hv : IsSubdiffMildSolution T α β τ v₀ v) {t : ℝ} (ht : t ∈ Icc 0 τ)
    (x : UnitAddTorus (Fin d)) : |v t x| ≤ 1 := by
  obtain ⟨w, _, hw_b, _, hv_eq⟩ :=
    (isSubdiffMildSolution_iff_exists_measurable_bounded hT α β τ v₀ v).mp hv
  rw [hv_eq t ht x]; exact abs_torusDuhamel_le_one hα hβ ht.1 hv₀_b (fun s _ y ↦ hw_b s y) x

/-- Every subdifferential mild solution on `[0, τ]` is jointly continuous on `(0, τ] × 𝕋^d`. -/
theorem IsSubdiffMildSolution.continuousOn_Ioc {d : ℕ} {T : ℝ} (hT : T ∈ Icc 0 1)
    {α β τ M₀ : ℝ} (hα : 0 < α) (hβ : -1 / 2 < β)
    {v₀ : UnitAddTorus (Fin d) → ℝ} (hv₀_m : AEStronglyMeasurable v₀) (hv₀_b : ∀ x, |v₀ x| ≤ M₀)
    {v : ℝ → UnitAddTorus (Fin d) → ℝ} (hv : IsSubdiffMildSolution T α β τ v₀ v) :
    ContinuousOn (Function.uncurry v) (Ioc 0 τ ×ˢ univ) := by
  obtain ⟨w, hw_m, hw_b, _, hv_eq⟩ :=
    (isSubdiffMildSolution_iff_exists_measurable_bounded hT α β τ v₀ v).mp hv
  refine (continuousOn_torusDuhamel_Ioc (lam := 2 * β + 1) (γ := 4 * α) (τ := τ)
    (by linarith) (by positivity) hv₀_m hv₀_b hw_m (fun s _ y ↦ hw_b s y)).congr ?_
  rintro ⟨t, x⟩ ⟨ht, -⟩; exact hv_eq t ⟨ht.1.le, ht.2⟩ x

/-! ### 2. Uncentered `[0, 1]`-Density Limiting Mild Formulation (`eq:hydrlimit`, `eq:limitePDE`) -/

/-- Mild density solution on `[0, τ] × 𝕋^d` to the limiting reaction-diffusion PDE in
`[0, 1]`-density coordinates (`u = (v + 1) / 2`, `v = 2 u - 1`). -/
def IsLimitDensityMildSolution {d : ℕ} (T α β τ : ℝ)
    (u₀ : UnitAddTorus (Fin d) → ℝ) (u : ℝ → UnitAddTorus (Fin d) → ℝ) : Prop :=
  IsSubdiffMildSolution T α β τ (fun y ↦ 2 * u₀ y - 1) (fun t x ↦ 2 * u t x - 1)

/-- Definitional expansion of `IsLimitDensityMildSolution`. -/
theorem isLimitDensityMildSolution_def {d : ℕ} (T α β τ : ℝ)
    (u₀ : UnitAddTorus (Fin d) → ℝ) (u : ℝ → UnitAddTorus (Fin d) → ℝ) :
    IsLimitDensityMildSolution T α β τ u₀ u =
      IsSubdiffMildSolution T α β τ (fun y ↦ 2 * u₀ y - 1) (fun t x ↦ 2 * u t x - 1) := rfl

@[simp]
theorem isLimitDensityMildSolution_iff_isSubdiffMildSolution {d : ℕ} {T α β τ : ℝ}
    {u₀ : UnitAddTorus (Fin d) → ℝ} {u : ℝ → UnitAddTorus (Fin d) → ℝ} :
    IsLimitDensityMildSolution T α β τ u₀ u ↔
      IsSubdiffMildSolution T α β τ (fun y ↦ 2 * u₀ y - 1) (fun t x ↦ 2 * u t x - 1) := Iff.rfl

/-- Global mild density solution on `[0, ∞) × 𝕋^d` to the limiting reaction-diffusion PDE. -/
def IsGlobalLimitDensityMildSolution {d : ℕ} (T α β : ℝ)
    (u₀ : UnitAddTorus (Fin d) → ℝ) (u : ℝ → UnitAddTorus (Fin d) → ℝ) : Prop :=
  ∀ τ > 0, IsLimitDensityMildSolution T α β τ u₀ u

/-- Definitional expansion of `IsGlobalLimitDensityMildSolution`. -/
theorem isGlobalLimitDensityMildSolution_def {d : ℕ} (T α β : ℝ)
    (u₀ : UnitAddTorus (Fin d) → ℝ) (u : ℝ → UnitAddTorus (Fin d) → ℝ) :
    IsGlobalLimitDensityMildSolution T α β u₀ u =
      (∀ τ > 0, IsLimitDensityMildSolution T α β τ u₀ u) := rfl

@[simp]
theorem isGlobalLimitDensityMildSolution_iff {d : ℕ} {T α β : ℝ}
    {u₀ : UnitAddTorus (Fin d) → ℝ} {u : ℝ → UnitAddTorus (Fin d) → ℝ} :
    IsGlobalLimitDensityMildSolution T α β u₀ u ↔
      ∀ τ > 0, IsLimitDensityMildSolution T α β τ u₀ u := Iff.rfl

/-- Centering bijection between `IsGlobalLimitDensityMildSolution` (`u = (v + 1) / 2`) and
`IsGlobalSubdiffMildSolution` (`v`). -/
theorem isGlobalLimitDensityMildSolution_uncenter_iff {d : ℕ} {T α β : ℝ}
    {v₀ : UnitAddTorus (Fin d) → ℝ} {v : ℝ → UnitAddTorus (Fin d) → ℝ} :
    IsGlobalLimitDensityMildSolution T α β (fun y ↦ (v₀ y + 1) / 2) (fun t x ↦ (v t x + 1) / 2) ↔
      IsGlobalSubdiffMildSolution T α β v₀ v := by
  have h1 : (fun y ↦ 2 * ((v₀ y + 1) / 2) - 1) = v₀ := by ext y; ring
  have h2 : (fun t x ↦ 2 * ((v t x + 1) / 2) - 1) = v := by ext t x; ring
  simp [IsGlobalLimitDensityMildSolution, IsGlobalSubdiffMildSolution, h1, h2]

/-- Every limiting density mild solution equals `u₀` at `t = 0`. -/
theorem IsLimitDensityMildSolution.zero_eq {d : ℕ} {T α β τ : ℝ} (hτ : 0 ≤ τ)
    {u₀ : UnitAddTorus (Fin d) → ℝ} {u : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hu : IsLimitDensityMildSolution T α β τ u₀ u) (x : UnitAddTorus (Fin d)) : u 0 x = u₀ x := by
  linarith [IsSubdiffMildSolution.zero_eq hτ hu x]

/-- Every limiting density mild solution on `[0, τ]` with `u₀ ∈ [0, 1]`, `0 < α`, `0 ≤ β` takes
values in `[0, 1]`. -/
theorem IsLimitDensityMildSolution.mem_Icc {d : ℕ} {T : ℝ} (hT : T ∈ Icc 0 1)
    {α β τ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) {u₀ : UnitAddTorus (Fin d) → ℝ}
    (hu₀_b : ∀ x, u₀ x ∈ Icc 0 1) {u : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hu : IsLimitDensityMildSolution T α β τ u₀ u) {t : ℝ} (ht : t ∈ Icc 0 τ)
    (x : UnitAddTorus (Fin d)) : u t x ∈ Icc 0 1 := by
  have hv := abs_le.mp (IsSubdiffMildSolution.abs_le_one hT hα hβ
    (fun y ↦ abs_le.mpr ⟨by linarith [(hu₀_b y).1], by linarith [(hu₀_b y).2]⟩) hu ht x)
  exact ⟨by linarith, by linarith⟩

/-- Every limiting density mild solution on `[0, τ]` is jointly continuous on `(0, τ] × 𝕋^d`. -/
theorem IsLimitDensityMildSolution.continuousOn_Ioc {d : ℕ} {T : ℝ} (hT : T ∈ Icc 0 1)
    {α β τ M₀ : ℝ} (hα : 0 < α) (hβ : -1 / 2 < β)
    {u₀ : UnitAddTorus (Fin d) → ℝ} (hu₀_m : AEStronglyMeasurable u₀) (hu₀_b : ∀ x, |u₀ x| ≤ M₀)
    {u : ℝ → UnitAddTorus (Fin d) → ℝ} (hu : IsLimitDensityMildSolution T α β τ u₀ u) :
    ContinuousOn (Function.uncurry u) (Ioc 0 τ ×ˢ univ) := by
  have hc := IsSubdiffMildSolution.continuousOn_Ioc hT hα hβ
    (v₀ := fun y ↦ 2 * u₀ y - 1) ((hu₀_m.const_mul 2).sub aestronglyMeasurable_const)
    (M₀ := 2 * |M₀| + 1) (fun x ↦ (abs_sub _ _).trans (by
      rw [abs_mul, abs_of_pos two_pos, abs_one]
      linarith [(hu₀_b x).trans (le_abs_self M₀)])) hu
  exact ((hc.add (continuousOn_const (c := (1 : ℝ)))).div_const 2).congr fun ⟨t, x⟩ _ ↦ by
    dsimp [Function.uncurry]; ring

/-- Direct `[0, 1]`-density `(2β + 1)`-damped Duhamel representation for
`IsLimitDensityMildSolution` with Borel-measurable forcing `w` in the subdifferential envelope. -/
theorem IsLimitDensityMildSolution.exists_torusDuhamel {d : ℕ} {T : ℝ} (hT : T ∈ Icc 0 1)
    {α β τ : ℝ} (hα : 0 < α) {u₀ : UnitAddTorus (Fin d) → ℝ}
    (hu₀_m : AEStronglyMeasurable u₀) (hu₀_b : ∀ x, u₀ x ∈ Icc 0 1)
    {u : ℝ → UnitAddTorus (Fin d) → ℝ} (hu : IsLimitDensityMildSolution T α β τ u₀ u) :
    ∃ w : ℝ → UnitAddTorus (Fin d) → ℝ,
      Measurable (Function.uncurry w) ∧ (∀ t x, |w t x| ≤ 1) ∧
      (∀ᵐ p : ℝ × UnitAddTorus (Fin d) ∂((volume.restrict (Icc 0 τ)).prod volume),
        schellingHInf T (2 * u p.1 p.2 - 1) ≤ w p.1 p.2 ∧
          w p.1 p.2 ≤ schellingHInfRight T (2 * u p.1 p.2 - 1)) ∧
      ∀ t ∈ Icc 0 τ, ∀ x, u t x = torusDuhamel (2 * β + 1) (4 * α) u₀
        (fun s y ↦ β + (w s y + 1) / 2) t x := by
  obtain ⟨w, hw_m, hw_b, hw_env, hv_eq⟩ :=
    (isSubdiffMildSolution_iff_exists_measurable_bounded hT α β τ _ _).mp hu
  refine ⟨w, hw_m, hw_b, hw_env, fun t ht x ↦ ?_⟩
  have hu₀_abs : ∀ y, |u₀ y| ≤ 1 := fun y ↦ abs_le.mpr ⟨by linarith [(hu₀_b y).1], (hu₀_b y).2⟩
  have hu_eq : u t x = (torusDuhamel (2 * β + 1) (4 * α) (fun y ↦ 2 * u₀ y - 1) w t x + 1) / 2 :=
    by linarith [hv_eq t ht x]
  rw [hu_eq, torusDuhamel_uncenter_eq (by positivity) ht.1 hu₀_m hu₀_abs hw_m
    (fun s _ y ↦ hw_b s y) x]
  exact torusDuhamel_congr_pos ht.1 (fun s _ _ y ↦ by ring) x

/-! ### 3. Arzelà–Ascoli Diagonal Compactness and Weak-`L²` / Mazur Subdifferential Closure -/

private lemma exists_subseq_tendstoUniformlyOn_compact_torusDuhamel {d : ℕ}
    {lam γ τ M₀ M_g : ℝ} (hlam : 0 < lam) (hγ : 0 < γ) (hτ : 1 ≤ τ)
    {v₀ : UnitAddTorus (Fin d) → ℝ} (hv₀_m : AEStronglyMeasurable v₀) (hv₀_b : ∀ x, |v₀ x| ≤ M₀)
    {wSeq : ℕ → ℝ → UnitAddTorus (Fin d) → ℝ}
    (hw_m : ∀ n, Measurable (Function.uncurry (wSeq n)))
    (hw_b : ∀ n, ∀ s ∈ Icc 0 τ, ∀ y, |wSeq n s y| ≤ M_g) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ UniformCauchySeqOn
      (fun k (p : ℝ × UnitAddTorus (Fin d)) ↦ torusDuhamel lam γ v₀ (wSeq (φ k)) p.1 p.2)
      atTop (Icc (1 / τ) τ ×ˢ univ) := by
  set K : Set (ℝ × UnitAddTorus (Fin d)) := Icc (1 / τ) τ ×ˢ univ
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_univ)
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (hv₀_b 0)
  have hτ0 : 0 < τ := lt_of_lt_of_le zero_lt_one hτ
  have hMg : 0 ≤ M_g := (abs_nonneg _).trans (hw_b 0 0 ⟨le_rfl, hτ0.le⟩ 0)
  have hsub_K : K ⊆ Ioc 0 τ ×ˢ univ :=
    Set.prod_mono (fun s (hs : s ∈ Icc (1 / τ) τ) ↦ ⟨lt_of_lt_of_le (by positivity) hs.1, hs.2⟩)
      Subset.rfl
  set F : ℕ → BoundedContinuousFunction K ℝ := fun n ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun p : K ↦ torusDuhamel lam γ v₀ (wSeq n) p.1.1 p.1.2,
        continuousOn_iff_continuous_domRestrict.mp <|
          (continuousOn_torusDuhamel_Ioc hlam hγ hv₀_m hv₀_b (hw_m n) (hw_b n)).mono hsub_K⟩
  set B : ℝ := M₀ + M_g / lam
  have hF_in : ∀ (f : BoundedContinuousFunction K ℝ) (p : K), f ∈ range F → f p ∈ Icc (-B) B := by
    rintro _ ⟨⟨t, x⟩, ⟨ht, -⟩⟩ ⟨n, rfl⟩
    exact abs_le.mp (abs_torusDuhamel_le_add_div hlam hγ
      ((by positivity : (0 : ℝ) ≤ 1 / τ).trans ht.1) hv₀_b
      (fun s hs y ↦ hw_b n s ⟨hs.1, hs.2.trans ht.2⟩ y) x)
  obtain ⟨C, hC0, hC⟩ := exists_abs_torusDuhamel_sub_le d hlam hγ (by linarith : 1 ≤ 2 * τ)
  set φ_mod : ℝ → ℝ := fun r ↦ C * (r * (1 + |Real.log r|)) * (M_g + M₀)
  have hφ0 : Tendsto φ_mod (𝓝[>] 0) (𝓝 0) := by
    have hlog : Tendsto (fun r : ℝ ↦ r * |Real.log r|) (𝓝[>] 0) (𝓝 0) :=
      (by simpa only [ContinuousWithinAt, zero_mul, abs_zero] using
        ((Real.continuous_mul_log).continuousWithinAt (s := Ioi 0) (x := 0)).abs :
        Tendsto (fun r : ℝ ↦ |r * Real.log r|) (𝓝[>] 0) (𝓝 0)).congr'
          (eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) ↦ by rw [abs_mul, abs_of_pos hr])
    have h2 : Tendsto (fun r : ℝ ↦ r * (1 + |Real.log r|)) (𝓝[>] 0) (𝓝 0) := by
      simpa [mul_add] using
        ((continuous_id.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).tendsto).add hlog
    simpa [φ_mod] using (h2.const_mul C).mul_const (M_g + M₀)
  have hequi :
      Equicontinuous (fun (f : range F) (p : K) ↦ (f : BoundedContinuousFunction K ℝ) p) := by
    rintro ⟨⟨t₀, x₀⟩, ⟨ht₀, -⟩⟩; rw [Metric.equicontinuousAt_iff]; intro ε hε
    obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (hφ0.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))))
    have hCM : 0 < C * (M_g + M₀) + 1 := by positivity
    set δ₂ : ℝ := ε / (2 * (C * (M_g + M₀) + 1))
    refine ⟨min δ₁ δ₂, lt_min hδ₁ (by positivity), ?_⟩
    intro p hdist_p f
    rcases p with ⟨⟨t, x⟩, ⟨ht, _⟩⟩
    rcases f with ⟨_, ⟨n, rfl⟩⟩
    have hdist' : max (dist t t₀) (dist x x₀) < min δ₁ δ₂ := by
      simpa [Subtype.dist_eq, Prod.dist_eq] using hdist_p
    have hdt_lt : dist t t₀ < δ₁ := (le_max_left _ _).trans_lt (hdist'.trans_le (min_le_left _ _))
    have hdx_lt : dist x x₀ < δ₂ :=
      (le_max_right _ _).trans_lt (hdist'.trans_le (min_le_right _ _))
    have hx_bd : C * dist x x₀ * (M_g + M₀) < ε / 2 := by
      have : (C * (M_g + M₀) + 1) * δ₂ = ε / 2 := by simp only [δ₂]; field_simp
      nlinarith [dist_nonneg (x := x) (y := x₀), mul_lt_mul_of_pos_left hdx_lt hCM]
    set w' : ℝ → UnitAddTorus (Fin d) → ℝ := fun r z ↦ if r ≤ τ then wSeq n r z else 0
    have hw'_m : Measurable (Function.uncurry w') :=
      (hw_m n).ite (measurableSet_Iic.preimage measurable_fst) measurable_const
    have hw'_b : ∀ r ∈ Icc 0 (2 * τ), ∀ z, |w' r z| ≤ M_g := fun r hr z ↦ by
      simp only [w']; split_ifs with h; exacts [hw_b n r ⟨hr.1, h⟩ z, by simpa using hMg]
    have hEq (r : ℝ) (hr : r ∈ Icc (1 / τ) τ) (y : UnitAddTorus (Fin d)) :
        torusDuhamel lam γ v₀ (wSeq n) r y = torusDuhamel lam γ v₀ w' r y :=
      torusDuhamel_congr_pos ((by positivity : (0 : ℝ) ≤ 1 / τ).trans hr.1)
        (fun s _ hs _ ↦ by simp [w', hs.trans hr.2]) y
    have hmem2 (r : ℝ) (hr : r ∈ Icc (1 / τ) τ) : r ∈ Icc (1 / (2 * τ)) (2 * τ) :=
      ⟨((one_div_le_one_div (by positivity) hτ0).mpr (by linarith)).trans hr.1,
        hr.2.trans (by linarith)⟩
    have hφ_of_lt {r : ℝ} (hr0 : 0 < r) (hrδ : r < δ₁) : φ_mod r < ε / 4 := by
      have : dist r 0 < δ₁ := by rwa [Real.dist_eq, sub_zero, abs_of_pos hr0]
      simpa [Real.dist_eq] using hδ₁_spec this hr0
    change |torusDuhamel lam γ v₀ (wSeq n) t₀ x₀ - torusDuhamel lam γ v₀ (wSeq n) t x| < ε
    rw [hEq t₀ ht₀ x₀, hEq t ht x]
    rcases lt_trichotomy t t₀ with hlt | rfl | hgt
    · have hdt : 0 < t₀ - t := sub_pos.mpr hlt
      have hφ_lt := hφ_of_lt hdt (by rwa [Real.dist_eq, abs_sub_comm, abs_of_pos hdt] at hdt_lt)
      have hb := hC hv₀_m hv₀_b hw'_m hw'_b (hmem2 t ht) (hmem2 t₀ ht₀) hlt x₀ x
      rw [dist_comm x₀ x] at hb; simp only [φ_mod] at hφ_lt; linarith
    · set η : ℝ := min (δ₁ / 2) (1 / (2 * τ))
      have hη_pos : 0 < η := lt_min (half_pos hδ₁) (by positivity)
      have hη_φ := hφ_of_lt hη_pos ((min_le_left _ _).trans_lt (half_lt_self hδ₁))
      have hsub_mem : t - η ∈ Icc (1 / (2 * τ)) (2 * τ) := by
        have h1 : 1 / τ - 1 / (2 * τ) = 1 / (2 * τ) := by field_simp; ring
        exact ⟨by linarith [ht.1, min_le_right (δ₁ / 2) (1 / (2 * τ))], by linarith [ht.2]⟩
      have h1 := hC hv₀_m hv₀_b hw'_m hw'_b hsub_mem (hmem2 t ht) (by linarith) x₀ x
      have h2 := hC hv₀_m hv₀_b hw'_m hw'_b hsub_mem (hmem2 t ht) (by linarith) x x
      simp only [sub_sub_cancel, dist_self, add_zero] at h1 h2; rw [dist_comm x₀ x] at h1
      have htri := (abs_sub_le (torusDuhamel lam γ v₀ w' t x₀)
        (torusDuhamel lam γ v₀ w' (t - η) x) (torusDuhamel lam γ v₀ w' t x)).trans_eq
          (by rw [abs_sub_comm (torusDuhamel lam γ v₀ w' (t - η) x)])
      simp only [φ_mod] at hη_φ; linarith
    · have hdt : 0 < t - t₀ := sub_pos.mpr hgt
      have hφ_lt := hφ_of_lt hdt (by rwa [Real.dist_eq, abs_of_pos hdt] at hdt_lt)
      rw [abs_sub_comm]
      have hb := hC hv₀_m hv₀_b hw'_m hw'_b (hmem2 t₀ ht₀) (hmem2 t ht) hgt x x₀
      simp only [φ_mod] at hφ_lt; linarith
  have hcomp : IsCompact (closure (range F)) :=
    BoundedContinuousFunction.arzela_ascoli (Icc (-B) B) isCompact_Icc (range F) hF_in hequi
  obtain ⟨g, _, φ, hφ, hlim⟩ := hcomp.isSeqCompact.subseq_of_frequently_in
    (Filter.Eventually.of_forall fun n ↦ subset_closure (mem_range_self n)).frequently
  refine ⟨φ, hφ, ?_⟩; rw [Metric.uniformCauchySeqOn_iff]; intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (ε / 2) (half_pos hε)
  refine ⟨N, fun i hi j hj p hp ↦ (dist_triangle_right _ _ (g ⟨p, hp⟩)).trans_lt ?_⟩
  have hi' : dist (torusDuhamel lam γ v₀ (wSeq (φ i)) p.1 p.2) (g ⟨p, hp⟩) < ε / 2 :=
    (BoundedContinuousFunction.dist_coe_le_dist ⟨p, hp⟩).trans_lt (hN i hi)
  have hj' : dist (torusDuhamel lam γ v₀ (wSeq (φ j)) p.1 p.2) (g ⟨p, hp⟩) < ε / 2 :=
    (BoundedContinuousFunction.dist_coe_le_dist ⟨p, hp⟩).trans_lt (hN j hj)
  linarith

/-- Reusable Arzelà–Ascoli compact-exhaustion diagonal precompactness for sequences of uniformly
bounded mild Duhamel profiles (plus vanishing perturbations `vSeq n - torusDuhamel ... (wSeq n)` on
every compact `[1 / τ, τ] × 𝕋^d`). -/
theorem exists_subseq_tendstoUniformlyOn_of_approx_torusDuhamel {d : ℕ}
    {lam γ M₀ M_g : ℝ} (hlam : 0 < lam) (hγ : 0 < γ)
    {v₀ : UnitAddTorus (Fin d) → ℝ} (hv₀_m : AEStronglyMeasurable v₀) (hv₀_b : ∀ x, |v₀ x| ≤ M₀)
    {wSeq : ℕ → ℝ → UnitAddTorus (Fin d) → ℝ}
    (hw_m : ∀ n, Measurable (Function.uncurry (wSeq n)))
    (hw_b : ∀ n, ∀ s ≥ 0, ∀ y, |wSeq n s y| ≤ M_g)
    {vSeq : ℕ → ℝ → UnitAddTorus (Fin d) → ℝ}
    (hdiff : ∀ τ > 1, TendstoUniformlyOn
      (fun n (p : ℝ × UnitAddTorus (Fin d)) ↦
        vSeq n p.1 p.2 - torusDuhamel lam γ v₀ (wSeq n) p.1 p.2)
      (fun _ ↦ (0 : ℝ)) atTop (Icc (1 / τ) τ ×ˢ univ)) :
    ∃ (ψ : ℕ → ℕ) (v_inf : ℝ → UnitAddTorus (Fin d) → ℝ), StrictMono ψ ∧
      (∀ x, v_inf 0 x = v₀ x) ∧ ContinuousOn (Function.uncurry v_inf) (Ioi 0 ×ˢ univ) ∧
      ∀ τ > 1, TendstoUniformlyOn
        (fun k (p : ℝ × UnitAddTorus (Fin d)) ↦ vSeq (ψ k) p.1 p.2)
        (Function.uncurry v_inf) atTop (Icc (1 / τ) τ ×ˢ univ) := by
  let K : ℕ → Set (ℝ × UnitAddTorus (Fin d)) :=
    fun m ↦ Icc (1 / ((m + 2 : ℕ) : ℝ)) ((m + 2 : ℕ) : ℝ) ×ˢ univ
  let u : ℕ → ℝ × UnitAddTorus (Fin d) → ℝ := fun n p ↦ torusDuhamel lam γ v₀ (wSeq n) p.1 p.2
  have hstep (m : ℕ) (η : ℕ → ℕ) :
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ UniformCauchySeqOn (fun k ↦ u (η (σ k))) atTop (K m) :=
    exists_subseq_tendstoUniformlyOn_compact_torusDuhamel hlam hγ
      (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)) hv₀_m hv₀_b
      (fun k ↦ hw_m (η k)) (fun k s hs y ↦ hw_b (η k) s hs.1 y)
  let stepSeq : ℕ → (ℕ → ℕ) → ℕ → ℕ := fun m η ↦ Classical.choose (hstep m η)
  have hstep_sm (m : ℕ) (η : ℕ → ℕ) : StrictMono (stepSeq m η) :=
    (Classical.choose_spec (hstep m η)).1
  have hstep_cauchy (m : ℕ) (η : ℕ → ℕ) :
      UniformCauchySeqOn (fun k ↦ u (η (stepSeq m η k))) atTop (K m) :=
    (Classical.choose_spec (hstep m η)).2
  let sub : ℕ → ℕ → ℕ := Nat.rec (stepSeq 0 id) (fun m prev ↦ prev ∘ stepSeq (m + 1) prev)
  have hsub_sm : ∀ m, StrictMono (sub m) := fun m ↦ by
    induction m with | zero => exact hstep_sm 0 id | succ m ih => exact ih.comp (hstep_sm _ _)
  have hsub_cauchy : ∀ m, UniformCauchySeqOn (fun k ↦ u (sub m k)) atTop (K m) := fun m ↦ by
    cases m with | zero => exact hstep_cauchy 0 id | succ m => exact hstep_cauchy (m + 1) (sub m)
  have hsub_factor : ∀ m n, m ≤ n → ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ sub n = sub m ∘ ρ := by
    intro m n hmn; induction hmn with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step n' _ ih =>
      rcases ih with ⟨ρ, hρ, heq⟩
      refine ⟨ρ ∘ stepSeq (n' + 1) (sub n'), hρ.comp (hstep_sm (n' + 1) (sub n')), ?_⟩
      change sub n' ∘ stepSeq (n' + 1) (sub n') = sub m ∘ (ρ ∘ stepSeq (n' + 1) (sub n'))
      rw [heq]; rfl
  let ψ : ℕ → ℕ := fun k ↦ sub k k
  have hψ_sm : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
    hsub_sm k (Nat.lt_of_succ_le ((hstep_sm (k + 1) (sub k)).id_le (k + 1)))
  have hψ_cauchy (m : ℕ) : UniformCauchySeqOn (fun k ↦ u (ψ k)) atTop (K m) := by
    rw [Metric.uniformCauchySeqOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := (Metric.uniformCauchySeqOn_iff.mp (hsub_cauchy m)) ε hε
    refine ⟨max N m, fun i hi j hj p hp ↦ ?_⟩
    obtain ⟨ρi, hρi, heqi⟩ := hsub_factor m i (le_trans (le_max_right N m) hi)
    obtain ⟨ρj, hρj, heqj⟩ := hsub_factor m j (le_trans (le_max_right N m) hj)
    have hψi : ψ i = sub m (ρi i) := by simpa [ψ] using congrFun heqi i
    have hψj : ψ j = sub m (ρj j) := by simpa [ψ] using congrFun heqj j
    rw [hψi, hψj]; exact hN (ρi i) ((le_max_left N m).trans hi |>.trans (hρi.id_le i))
      (ρj j) ((le_max_left N m).trans hj |>.trans (hρj.id_le j)) p hp
  let v_inf : ℝ → UnitAddTorus (Fin d) → ℝ := fun t x ↦
    if 0 < t then limUnder atTop (fun k ↦ u (ψ k) (t, x)) else v₀ x
  have hunif_u : ∀ τ > 1, TendstoUniformlyOn (fun k ↦ u (ψ k))
      (Function.uncurry v_inf) atTop (Icc (1 / τ) τ ×ˢ univ) := by
    intro τ hτ; obtain ⟨m, hm⟩ := exists_nat_gt τ
    have hm2 : τ ≤ ((m + 2 : ℕ) : ℝ) := by push_cast; linarith
    have hc := (hψ_cauchy m).mono (Set.prod_mono (fun t (ht : t ∈ Icc (1 / τ) τ) ↦
      ⟨((one_div_le_one_div (by positivity) (by linarith)).mpr hm2).trans ht.1, ht.2.trans hm2⟩)
      Subset.rfl)
    refine hc.tendstoUniformlyOn_of_tendsto fun p hp ↦ ?_
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (hc.cauchySeq hp)
    have hlim_eq : v_inf p.1 p.2 = y := by
      simp only [v_inf, lt_of_lt_of_le (by positivity) hp.1.1, ↓reduceIte]; exact hy.limUnder_eq
    simpa [Function.uncurry, hlim_eq] using hy
  have hcont_v : ContinuousOn (Function.uncurry v_inf) (Ioi 0 ×ˢ univ) := by
    rintro ⟨t₀, x₀⟩ ⟨ht₀, -⟩; have ht₀_pos : 0 < t₀ := ht₀
    set τ : ℝ := max (t₀ + 1) (2 / t₀ + 1)
    have hτ1 : 1 < τ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hτ_gt : t₀ < τ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have h1τ_lt : 1 / τ < t₀ := by
      rw [div_lt_iff₀ (by linarith)]
      have h2 : 2 ≤ t₀ * (2 / t₀) := by field_simp; rfl
      nlinarith [le_max_right (t₀ + 1) (2 / t₀ + 1)]
    have hc_Icc := (hunif_u τ hτ1).continuousOn ((Filter.Eventually.of_forall fun k ↦
      (continuousOn_torusDuhamel_Ioc hlam hγ hv₀_m hv₀_b (hw_m (ψ k))
        (fun s hs y ↦ hw_b (ψ k) s hs.1 y)).mono (Set.prod_mono
          (fun s (hs : s ∈ Icc (1 / τ) τ) ↦ ⟨lt_of_lt_of_le (by positivity) hs.1, hs.2⟩)
          Subset.rfl)).frequently)
    exact ((hc_Icc (t₀, x₀) ⟨⟨h1τ_lt.le, hτ_gt.le⟩, trivial⟩).continuousAt
      (prod_mem_nhds (Icc_mem_nhds h1τ_lt hτ_gt) univ_mem)).continuousWithinAt
  refine ⟨ψ, v_inf, hψ_sm, fun x ↦ by simp [v_inf], hcont_v, fun τ hτ ↦ ?_⟩
  have hdiff_sub : TendstoUniformlyOn
      (fun k (p : ℝ × UnitAddTorus (Fin d)) ↦ vSeq (ψ k) p.1 p.2 - u (ψ k) p)
      (fun _ ↦ (0 : ℝ)) atTop (Icc (1 / τ) τ ×ˢ univ) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    exact hψ_sm.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp (hdiff τ hτ) ε hε)
  exact ((hdiff_sub.add (hunif_u τ hτ)).congr
    (Filter.Eventually.of_forall fun k p _ ↦ by simp [u])).congr_right fun p _ ↦ by simp

private lemma coeFn_sum_Lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    (⇑(∑ i ∈ s, f i) : α → ℝ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx; simpa using hx
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hx1 hx2
    simp only [Pi.add_apply, Finset.sum_insert ha] at hx1 ⊢; rw [hx1, hx2]

/-- Reusable weak-`L²` / Mazur subdifferential closure theorem for approximate Duhamel sequences
with asymptotic forcing envelope `[schellingHInf T (v_∞), schellingHInfRight T (v_∞)]` on
`[0, τ] × 𝕋^d`. -/
theorem isSubdiffMildSolution_of_tendsto_approx_torusDuhamel {d : ℕ}
    {T α β τ M_g : ℝ} (hT : T ∈ Icc 0 1) (hα : 0 < α) (hτ : 0 ≤ τ)
    {v₀ : UnitAddTorus (Fin d) → ℝ} {wSeq : ℕ → ℝ → UnitAddTorus (Fin d) → ℝ}
    (hw_m : ∀ n, Measurable (Function.uncurry (wSeq n)))
    (hw_b : ∀ n, ∀ s ∈ Icc 0 τ, ∀ y, |wSeq n s y| ≤ M_g)
    {v_inf : ℝ → UnitAddTorus (Fin d) → ℝ} (hv_zero : ∀ x, v_inf 0 x = v₀ x)
    (hv_lim : ∀ t ∈ Ioc 0 τ, ∀ x,
      Tendsto (fun n ↦ torusDuhamel (2 * β + 1) (4 * α) v₀ (wSeq n) t x) atTop (𝓝 (v_inf t x)))
    (henv : ∀ s ∈ Ioo 0 τ, ∀ y, ∀ ε > 0, ∀ᶠ n in atTop,
      schellingHInf T (v_inf s y) - ε ≤ wSeq n s y ∧
        wSeq n s y ≤ schellingHInfRight T (v_inf s y) + ε) :
    IsSubdiffMildSolution T α β τ v₀ v_inf := by
  set μ : Measure (ℝ × UnitAddTorus (Fin d)) := (volume.restrict (Icc 0 τ)).prod volume
  have : IsFiniteMeasure μ := isFiniteMeasure_spacetime_Icc d τ
  have hMg : 0 ≤ M_g := (abs_nonneg _).trans (hw_b 0 0 ⟨le_rfl, hτ⟩ 0)
  have hw_lp (n : ℕ) : MemLp (Function.uncurry (wSeq n)) 2 μ :=
    MemLp.of_bound (hw_m n).aestronglyMeasurable M_g (by
      filter_upwards [ae_prod_fst (ae_restrict_mem measurableSet_Icc)] with p hp
      simpa [Real.norm_eq_abs, Function.uncurry] using hw_b n p.1 hp p.2)
  let u : ℕ → Lp ℝ 2 μ := fun n ↦ (hw_lp n).toLp (Function.uncurry (wSeq n))
  have hu_bdd : Bornology.IsBounded (range u) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨(μ univ).toReal ^ (1 / 2 : ℝ) * M_g, ?_⟩
    rintro _ ⟨n, rfl⟩; rw [mem_closedBall_zero_iff, Lp.norm_toLp]
    have h1 : eLpNorm (Function.uncurry (wSeq n)) 2 μ ≤
        μ univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal M_g :=
      eLpNorm_le_of_ae_bound (hw_m n).aestronglyMeasurable (by
        filter_upwards [ae_prod_fst (ae_restrict_mem measurableSet_Icc)] with p hp
        simpa [Real.norm_eq_abs, Function.uncurry] using hw_b n p.1 hp p.2)
    rw [show (2 : ℝ≥0∞).toReal⁻¹ = (1 / 2 : ℝ) by norm_num] at h1
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ univ))
      ENNReal.ofReal_ne_top) h1).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hMg, ENNReal.toReal_rpow]
  have hcomp : IsCompact (closure (toWeakSpace ℝ (Lp ℝ 2 μ) '' range u)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded
      (MeasureTheory.Lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) (E := ℝ) (μ := μ)
        (p := 2) (by norm_num) (by norm_num)) hu_bdd
  obtain ⟨wLp, φ, hφ, hweak_raw⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp (fun n ↦ mem_range_self n)
  obtain ⟨s, c, hc_nn, hc_sum, hstrong⟩ :=
    TauCeti.exists_tendsto_sum_smul_of_tendsto_weak hweak_raw
  obtain ⟨ψ, hψ, hae_conv⟩ := (tendstoInMeasure_of_tendsto_Lp hstrong).exists_seq_tendsto_ae
  have hcomb_ae (k : ℕ) :
      (⇑(∑ i ∈ s k, c k i • u (φ (k + i))) : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[μ]
        fun p ↦ ∑ i ∈ s k, c k i * wSeq (φ (k + i)) p.1 p.2 := by
    have hterm (i : ℕ) (_ : i ∈ s k) :
        (⇑(c k i • u (φ (k + i))) : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[μ]
          fun p ↦ c k i * wSeq (φ (k + i)) p.1 p.2 := by
      filter_upwards [Lp.coeFn_smul (c k i) (u (φ (k + i))),
        (hw_lp (φ (k + i))).coeFn_toLp] with p hp1 hp2
      simp only [Pi.smul_apply, smul_eq_mul, u] at hp1 ⊢; rw [hp1, hp2]; rfl
    filter_upwards [coeFn_sum_Lp (s k) (fun i ↦ c k i • u (φ (k + i))),
      (ae_ball_iff (Finset.countable_toSet (s k))).mpr hterm] with p hp1 hp2
    rw [hp1]; exact Finset.sum_congr rfl fun i hi ↦ hp2 i hi
  have hwLp_meas : AEStronglyMeasurable (wLp : ℝ × UnitAddTorus (Fin d) → ℝ) μ :=
    Lp.aestronglyMeasurable wLp
  set w : ℝ → UnitAddTorus (Fin d) → ℝ := fun t x ↦
    max (-M_g) (min M_g (hwLp_meas.mk (wLp : ℝ × UnitAddTorus (Fin d) → ℝ) (t, x)))
  have hw_meas : Measurable (Function.uncurry w) :=
    measurable_const.max (measurable_const.min hwLp_meas.stronglyMeasurable_mk.measurable)
  have hw_bdd (t : ℝ) (x : UnitAddTorus (Fin d)) : |w t x| ≤ M_g :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hwLp_env : ∀ᵐ p ∂μ, schellingHInf T (v_inf p.1 p.2) ≤ wLp p ∧
      wLp p ≤ schellingHInfRight T (v_inf p.1 p.2) ∧ |wLp p| ≤ M_g := by
    filter_upwards [hae_conv, ae_all_iff.mpr hcomb_ae, ae_fst_Ioo_prod (d := d) τ] with
      p hp_conv hp_comb hp_Ioo
    have hpc : Tendsto (fun m ↦ ∑ i ∈ s (ψ m), c (ψ m) i * wSeq (φ (ψ m + i)) p.1 p.2)
        atTop (𝓝 (wLp p)) := hp_conv.congr fun m ↦ hp_comb (ψ m)
    have hbd : |wLp p| ≤ M_g := le_of_tendsto hpc.abs (Filter.Eventually.of_forall fun m ↦ by
      calc |∑ i ∈ s (ψ m), c (ψ m) i * wSeq (φ (ψ m + i)) p.1 p.2|
          ≤ ∑ i ∈ s (ψ m), |c (ψ m) i * wSeq (φ (ψ m + i)) p.1 p.2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ s (ψ m), c (ψ m) i * M_g := Finset.sum_le_sum fun i hi ↦ by
            rw [abs_mul, abs_of_nonneg (hc_nn (ψ m) i hi)]
            exact mul_le_mul_of_nonneg_left
              (hw_b _ p.1 ⟨hp_Ioo.1.le, hp_Ioo.2.le⟩ p.2) (hc_nn (ψ m) i hi)
        _ = M_g := by rw [← Finset.sum_mul, hc_sum (ψ m), one_mul])
    have hlo : schellingHInf T (v_inf p.1 p.2) ≤ wLp p := le_of_forall_pos_le_add fun ε hε ↦ by
      obtain ⟨N, hN⟩ := (henv p.1 hp_Ioo p.2 ε hε).exists_forall_of_atTop
      have hev : ∀ᶠ m in atTop, schellingHInf T (v_inf p.1 p.2) - ε ≤
          ∑ i ∈ s (ψ m), c (ψ m) i * wSeq (φ (ψ m + i)) p.1 p.2 := by
        filter_upwards [eventually_ge_atTop N] with m hm
        simpa [← Finset.sum_mul, hc_sum (ψ m)] using Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left
            (hN _ (hm.trans (((hψ.id_le m).trans (Nat.le_add_right _ i)).trans (hφ.id_le _)))).1
            (hc_nn (ψ m) i hi)
      linarith [ge_of_tendsto hpc hev]
    have hhi : wLp p ≤ schellingHInfRight T (v_inf p.1 p.2) :=
      le_of_forall_pos_le_add fun ε hε ↦ by
        obtain ⟨N, hN⟩ := (henv p.1 hp_Ioo p.2 ε hε).exists_forall_of_atTop
        have hev : ∀ᶠ m in atTop, ∑ i ∈ s (ψ m), c (ψ m) i * wSeq (φ (ψ m + i)) p.1 p.2 ≤
            schellingHInfRight T (v_inf p.1 p.2) + ε := by
          filter_upwards [eventually_ge_atTop N] with m hm
          simpa [← Finset.sum_mul, hc_sum (ψ m)] using Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_left
              (hN _ (hm.trans (((hψ.id_le m).trans (Nat.le_add_right _ i)).trans (hφ.id_le _)))).2
              (hc_nn (ψ m) i hi)
        exact le_of_tendsto hpc hev
    exact ⟨hlo, hhi, hbd⟩
  have hw_ae : Function.uncurry w =ᵐ[μ] (wLp : ℝ × UnitAddTorus (Fin d) → ℝ) := by
    filter_upwards [hwLp_meas.ae_eq_mk, hwLp_env] with p hp_mk hp_env
    have hb := abs_le.mp hp_env.2.2
    have hmk : hwLp_meas.mk (wLp : ℝ × UnitAddTorus (Fin d) → ℝ) (p.1, p.2) = wLp p := hp_mk.symm
    simp only [Function.uncurry, w, hmk, min_eq_right hb.2, max_eq_right hb.1]
  have hweak_int (g : Lp ℝ 2 μ) :
      Tendsto (fun n ↦ ∫ p, g p * wSeq (φ n) p.1 p.2 ∂μ) atTop (𝓝 (∫ p, g p * w p.1 p.2 ∂μ)) := by
    have hdual := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak_raw)
      (MeasureTheory.Lp.toDual ℝ μ 2 2 g)
    have h1 (n : ℕ) : MeasureTheory.Lp.toDual ℝ μ 2 2 g (u (φ n)) =
        ∫ p, g p * wSeq (φ n) p.1 p.2 ∂μ := by
      rw [MeasureTheory.Lp.toDual_apply]
      exact integral_congr_ae
        ((hw_lp (φ n)).coeFn_toLp.mono fun p hp ↦ by dsimp only [u]; rw [hp]; rfl)
    have h2 : MeasureTheory.Lp.toDual ℝ μ 2 2 g wLp = ∫ p, g p * w p.1 p.2 ∂μ := by
      rw [MeasureTheory.Lp.toDual_apply]
      exact integral_congr_ae (hw_ae.mono fun p hp ↦ by
        have hpeq : w p.1 p.2 = wLp p := hp; dsimp only; rw [hpeq])
    simpa only [h1, h2] using hdual
  refine ⟨w, MemLp.of_bound hw_meas.aestronglyMeasurable M_g (Filter.Eventually.of_forall fun p ↦
    by simpa [Real.norm_eq_abs, Function.uncurry] using hw_bdd p.1 p.2), ?_, ?_⟩
  · filter_upwards [hw_ae, hwLp_env] with p hp_eq hp_env
    have hpeq : w p.1 p.2 = wLp p := hp_eq; rw [hpeq]
    exact (mem_subdifferential_schellingPotential_iff hT _ _).mpr ⟨hp_env.1, hp_env.2.1⟩
  · intro t ht x; rcases ht.1.eq_or_lt with rfl | ht_pos
    · simpa using hv_zero x
    · exact tendsto_nhds_unique ((hv_lim t ⟨ht_pos, ht.2⟩ x).comp hφ.tendsto_atTop)
        (tendsto_torusDuhamel_of_weak_L2 (by positivity) hτ (fun n ↦ hw_m (φ n))
          (fun n s hs y ↦ hw_b (φ n) s hs y) hw_meas (fun s _ y ↦ hw_bdd s y) hweak_int ht x)

/-- Global weak-`L²` / Mazur subdifferential closure theorem for any bounded measurable forcing
sequence `wSeq` whose Duhamel integrals `ṽ_n` converge uniformly on `[1 / τ, τ] × 𝕋^d` to `v_∞`
with `v_∞ 0 = v₀` and whose asymptotic values lie in
`[schellingHInf T (v_∞ s y), schellingHInfRight T (v_∞ s y)]`. -/
theorem isGlobalSubdiffMildSolution_of_tendsto_approx_torusDuhamel {d : ℕ}
    {T α β M_g : ℝ} (hT : T ∈ Icc 0 1) (hα : 0 < α)
    {v₀ : UnitAddTorus (Fin d) → ℝ} {wSeq : ℕ → ℝ → UnitAddTorus (Fin d) → ℝ}
    (hw_m : ∀ n, Measurable (Function.uncurry (wSeq n)))
    (hw_b : ∀ n, ∀ s ≥ 0, ∀ y, |wSeq n s y| ≤ M_g)
    {v_inf : ℝ → UnitAddTorus (Fin d) → ℝ} (hv_zero : ∀ x, v_inf 0 x = v₀ x)
    (hv_unif : ∀ τ > 1, TendstoUniformlyOn
      (fun n (p : ℝ × UnitAddTorus (Fin d)) ↦
        torusDuhamel (2 * β + 1) (4 * α) v₀ (wSeq n) p.1 p.2)
      (Function.uncurry v_inf) atTop (Icc (1 / τ) τ ×ˢ univ))
    (henv : ∀ s > 0, ∀ y, ∀ ε > 0, ∀ᶠ n in atTop,
      schellingHInf T (v_inf s y) - ε ≤ wSeq n s y ∧
        wSeq n s y ≤ schellingHInfRight T (v_inf s y) + ε) :
    IsGlobalSubdiffMildSolution T α β v₀ v_inf := by
  intro τ hτ
  refine isSubdiffMildSolution_of_tendsto_approx_torusDuhamel hT hα hτ.le hw_m
    (fun n s hs y ↦ hw_b n s hs.1 y) hv_zero (fun t ht x ↦ ?_)
    (fun s hs y ε hε ↦ henv s hs.1 y ε hε)
  set τ' : ℝ := max (t + 1) (1 / t + 1)
  have ht_pos : 0 < t := ht.1
  have hτ'1 : 1 < τ' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have h1τ'_le : 1 / τ' ≤ t := (one_div_le (by linarith) ht_pos).mpr
    ((by linarith : 1 / t ≤ 1 / t + 1).trans (le_max_right _ _))
  have ht_le_τ' : t ≤ τ' := (by linarith : t ≤ t + 1).trans (le_max_left _ _)
  exact (hv_unif τ' hτ'1).tendsto_at (x := (t, x)) ⟨⟨h1τ'_le, ht_le_τ'⟩, trivial⟩

private lemma schellingH_eventually_in_subdiff_envelope {T : ℝ} (hT : T ∈ Icc 0 1)
    {KSeq : ℕ → ℕ} (hK : Tendsto KSeq atTop atTop)
    {qSeq : ℕ → ℝ} {q : ℝ} (hq : Tendsto qSeq atTop (𝓝 q)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, schellingHInf T q - ε ≤ schellingH (KSeq n) T (qSeq n) ∧
      schellingH (KSeq n) T (qSeq n) ≤ schellingHInfRight T q + ε := by
  set ρ := thresholdShift T
  have hρ0 : 0 ≤ ρ := thresholdShift_nonneg T
  have h2ρ : 2 * ρ ≤ 1 := by linarith [thresholdShift_le_half hT]
  have hconv_off : ∀ {a : ℝ}, a ≠ 2 * ρ → a ≠ -2 * ρ → Tendsto qSeq atTop (𝓝 a) →
      Tendsto (fun n ↦ schellingH (KSeq n) T (qSeq n)) atTop (𝓝 (schellingHInf T a)) := by
    intro a ha_pos ha_neg hqa
    have hcont_a : ContinuousAt (schellingHInf T) a := by
      rcases lt_or_gt_of_ne ha_neg with hlt | hgt
      · exact (continuousAt_const (x := a) (y := (-1 : ℝ))).congr
          (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun x hx ↦ by
            rw [schellingHInf_def]; split_ifs <;> linarith [mem_Iio.mp hx])
      · rcases lt_or_gt_of_ne ha_pos with hlt2 | hgt2
        · exact continuousAt_id.congr
            (Filter.eventually_of_mem (Ioo_mem_nhds hgt hlt2) fun x hx ↦ by
              dsimp only [id_eq]; rw [schellingHInf_def]; split_ifs <;> linarith [hx.1, hx.2])
        · exact (continuousAt_const (x := a) (y := (1 : ℝ))).congr
            (Filter.eventually_of_mem (Ioi_mem_nhds hgt2) fun x hx ↦ by
              rw [schellingHInf_def]; split_ifs <;> linarith [mem_Ioi.mp hx])
    set δ : ℝ := min |a - 2 * ρ| |a + 2 * ρ| / 2
    have hδ : 0 < δ := by
      have h1 : 0 < |a - 2 * ρ| := abs_pos.mpr (sub_ne_zero.mpr ha_pos)
      have h2 : 0 < |a + 2 * ρ| := abs_pos.mpr (fun h ↦ ha_neg (by linarith)); positivity
    have hdiff0 : Tendsto (fun n ↦ schellingH (KSeq n) T (qSeq n) - schellingHInf T (qSeq n))
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro η hη
      have hexp : Tendsto (fun K : ℕ ↦ 4 * Real.exp (-2 * (K : ℝ) * (δ / 2) ^ 2)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun K : ℕ ↦ -(2 * (δ / 2) ^ 2) * (K : ℝ)) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (by positivity))
            tendsto_natCast_atTop_atTop
        exact (by simpa [mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul 4 :
          Tendsto (fun K : ℕ ↦ 4 * Real.exp (-(2 * (δ / 2) ^ 2) * (K : ℝ))) atTop (𝓝 0)).congr
            fun K ↦ by congr 2; ring
      obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp hexp) η hη
      obtain ⟨N₁, hN₁⟩ := (hK.eventually (eventually_ge_atTop (max K₀ 1))).exists_forall_of_atTop
      obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hqa) δ hδ
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, sub_zero]
      have hKn : max K₀ 1 ≤ KSeq n := hN₁ n (le_of_max_le_left hn)
      have hqn_δ : |qSeq n - a| < δ := by simpa [Real.dist_eq] using hN₂ n (le_of_max_le_right hn)
      have hKpos : 0 < KSeq n := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_of_max_le_right hKn)
      have hdist_pos : δ ≤ |qSeq n - 2 * ρ| := by
        have h1 : 2 * δ ≤ |a - 2 * ρ| := by
          simp only [δ]; linarith [min_le_left |a - 2 * ρ| |a + 2 * ρ|]
        have htri := abs_sub_le a (qSeq n) (2 * ρ); rw [abs_sub_comm a (qSeq n)] at htri; linarith
      have hdist_neg : δ ≤ |qSeq n + 2 * ρ| := by
        have h1 : 2 * δ ≤ |a + 2 * ρ| := by
          simp only [δ]; linarith [min_le_right |a - 2 * ρ| |a + 2 * ρ|]
        have htri : |a + 2 * ρ| ≤ |qSeq n - a| + |qSeq n + 2 * ρ| := by
          simpa [sub_neg_eq_add, abs_sub_comm a (qSeq n)] using abs_sub_le a (qSeq n) (-2 * ρ)
        linarith
      rcases lt_or_ge (qSeq n) (-1) with hlt | hge
      · rw [schellingH_def, schellingHInf_def]
        split_ifs
        · simpa using hη
        all_goals exfalso; linarith
      · rcases le_or_gt (qSeq n) 1 with hle | hgt
        · rw [schellingH_eq_two_mul_schellingG_add _ _ ⟨hge, hle⟩,
            schellingHInf_eq_two_mul_schellingGInf_add]
          have hG := abs_schellingG_sub_schellingGInf_le hKpos T
            (⟨by linarith, by linarith⟩ : (qSeq n + 1) / 2 ∈ Icc 0 1)
          have hdeq : (2 * schellingG (KSeq n) T ((qSeq n + 1) / 2) + qSeq n) -
              (2 * schellingGInf T ((qSeq n + 1) / 2) + qSeq n) =
              2 * (schellingG (KSeq n) T ((qSeq n + 1) / 2) -
                schellingGInf T ((qSeq n + 1) / 2)) := by ring
          rw [hdeq, abs_mul, abs_of_pos two_pos]
          have htmin : thresholdMin T = 1 / 2 - ρ := by linarith [thresholdMin_add_thresholdShift T]
          have hsq1 : (δ / 2) ^ 2 ≤ (thresholdMin T - (qSeq n + 1) / 2) ^ 2 := by
            rw [htmin, show 1 / 2 - ρ - (qSeq n + 1) / 2 = -(qSeq n + 2 * ρ) / 2 by ring]
            have : δ ^ 2 ≤ (qSeq n + 2 * ρ) ^ 2 := by rw [← sq_abs (qSeq n + 2 * ρ)]; nlinarith
            nlinarith
          have hsq2 : (δ / 2) ^ 2 ≤ (thresholdMin T - (1 - (qSeq n + 1) / 2)) ^ 2 := by
            rw [htmin, show 1 / 2 - ρ - (1 - (qSeq n + 1) / 2) = (qSeq n - 2 * ρ) / 2 by ring]
            have : δ ^ 2 ≤ (qSeq n - 2 * ρ) ^ 2 := by rw [← sq_abs (qSeq n - 2 * ρ)]; nlinarith
            nlinarith
          have he1 := Real.exp_le_exp.mpr
            (show -2 * (KSeq n : ℝ) * (thresholdMin T - (qSeq n + 1) / 2) ^ 2 ≤
              -2 * (KSeq n : ℝ) * (δ / 2) ^ 2 by nlinarith [Nat.cast_nonneg (α := ℝ) (KSeq n)])
          have he2 := Real.exp_le_exp.mpr
            (show -2 * (KSeq n : ℝ) * (thresholdMin T - (1 - (qSeq n + 1) / 2)) ^ 2 ≤
              -2 * (KSeq n : ℝ) * (δ / 2) ^ 2 by nlinarith [Nat.cast_nonneg (α := ℝ) (KSeq n)])
          have hKbd := hK₀ (KSeq n) (le_of_max_le_left hKn)
          rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hKbd; linarith
        · rw [schellingH_def, schellingHInf_def]
          have h2ρ_lt : 2 * thresholdShift T < qSeq n := by linarith
          split_ifs
          all_goals first | (exfalso; linarith [thresholdShift_nonneg T]) | simpa using hη
    simpa [sub_add_cancel] using hdiff0.add (hcont_a.tendsto.comp hqa)
  by_cases hρ_zero : ρ = 0
  · by_cases hq0 : q = 0
    · subst hq0; refine Filter.Eventually.of_forall fun n ↦ ?_
      have hb := abs_le.mp (abs_schellingH_le_one (KSeq n) T (qSeq n))
      rw [schellingHInf_def, schellingHInfRight_def]
      have hρt : thresholdShift T = 0 := hρ_zero
      simp only [hρt, mul_zero, le_refl, ↓reduceIte, lt_self_iff_false]; constructor <;> linarith
    · obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp
        (hconv_off (by simpa [hρ_zero] using hq0) (by simpa [hρ_zero] using hq0) hq)) ε hε
      filter_upwards [eventually_ge_atTop N] with n hn
      have hd := abs_lt.mp (by simpa [Real.dist_eq] using hN n hn)
      have hle := schellingHInf_le_schellingHInfRight hT q; constructor <;> linarith
  · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm hρ_zero)
    by_cases hqp : q = 2 * ρ
    · subst hqp; set δ : ℝ := min (ε / 2) ρ
      obtain ⟨K₀, hK₀⟩ := schellingH_bounds_near_threshold hT (lt_min (half_pos hε) hρ_pos)
        (by linarith [min_le_right (ε / 2) ρ])
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hq) δ (lt_min (half_pos hε) hρ_pos)
      filter_upwards [hK.eventually (eventually_ge_atTop K₀), eventually_ge_atTop N] with n hKn hn
      have hqn := abs_lt.mp (by simpa [Real.dist_eq] using hN n hn)
      have hb := (hK₀ (KSeq n) hKn).1 (qSeq n) ⟨by linarith, by linarith⟩
      rw [schellingHInf_def, schellingHInfRight_def]; split_ifs <;> constructor <;>
        linarith [min_le_left (ε / 2) ρ]
    · by_cases hqn_eq : q = -2 * ρ
      · subst hqn_eq; set δ : ℝ := min (ε / 2) ρ
        obtain ⟨K₀, hK₀⟩ := schellingH_bounds_near_threshold hT (lt_min (half_pos hε) hρ_pos)
          (by linarith [min_le_right (ε / 2) ρ])
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hq) δ (lt_min (half_pos hε) hρ_pos)
        filter_upwards [hK.eventually (eventually_ge_atTop K₀), eventually_ge_atTop N] with
          n hKn hn
        have hqn := abs_lt.mp (by simpa [Real.dist_eq] using hN n hn)
        have hb := (hK₀ (KSeq n) hKn).2 (qSeq n) ⟨by linarith, by linarith⟩
        rw [schellingHInf_def, schellingHInfRight_def]; split_ifs <;> constructor <;>
          linarith [min_le_left (ε / 2) ρ]
      · obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hconv_off hqp hqn_eq hq)) ε hε
        filter_upwards [eventually_ge_atTop N] with n hn
        have hd := abs_lt.mp (by simpa [Real.dist_eq] using hN n hn)
        have hle := schellingHInf_le_schellingHInfRight hT q; constructor <;> linarith

/-- Any compact-uniform accumulation point `v_∞` of `schellingApproxSol K_n` along `K_n → ∞`
with `v_∞ 0 = v₀` is a global mild solution of the limiting subdifferential PDE bounded by `1`. -/
theorem isGlobalSubdiffMildSolution_of_tendsto_schellingApproxSol {d : ℕ}
    {T α β : ℝ} (hT : T ∈ Icc 0 1) (hα : 0 < α) (hβ : 0 ≤ β)
    {v₀ : UnitAddTorus (Fin d) → ℝ} (hv₀_m : AEStronglyMeasurable v₀) (hv₀_b : ∀ x, |v₀ x| ≤ 1)
    {KSeq : ℕ → ℕ} (hK_pos : ∀ n, 0 < KSeq n) (hK_top : Tendsto KSeq atTop atTop)
    {v_inf : ℝ → UnitAddTorus (Fin d) → ℝ} (hv_zero : ∀ x, v_inf 0 x = v₀ x)
    (hv_unif : ∀ τ > 1, TendstoUniformlyOn
      (fun n (p : ℝ × UnitAddTorus (Fin d)) ↦ schellingApproxSol (KSeq n) T α β v₀ p.1 p.2)
      (Function.uncurry v_inf) atTop (Icc (1 / τ) τ ×ˢ univ)) :
    IsGlobalSubdiffMildSolution T α β v₀ v_inf ∧
      (∀ t ≥ 0, ∀ x, |v_inf t x| ≤ 1) ∧
      ContinuousOn (Function.uncurry v_inf) (Ioi 0 ×ˢ univ) := by
  have hβ' : -1 / 2 < β := by linarith
  have hpt_pos : ∀ {t : ℝ}, 0 < t → ∀ x,
      Tendsto (fun n ↦ schellingApproxSol (KSeq n) T α β v₀ t x) atTop (𝓝 (v_inf t x)) := by
    intro t ht x; set τ : ℝ := max (t + 1) (1 / t + 1)
    have hτ1 : 1 < τ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have h1τ : 1 / τ ≤ t := (one_div_le (by linarith) ht).mpr
      ((by linarith : 1 / t ≤ 1 / t + 1).trans (le_max_right _ _))
    have htτ : t ≤ τ := (by linarith : t ≤ t + 1).trans (le_max_left _ _)
    exact (hv_unif τ hτ1).tendsto_at (x := (t, x)) ⟨⟨h1τ, htτ⟩, trivial⟩
  set wSeq : ℕ → ℝ → UnitAddTorus (Fin d) → ℝ := fun n s y ↦
    if 0 < s then schellingH (KSeq n) T (schellingApproxSol (KSeq n) T α β v₀ s y) else 0
  have hw_m (n : ℕ) : Measurable (Function.uncurry (wSeq n)) :=
    measurable_pos_time_ext ((continuous_schellingH (hK_pos n) T).comp_continuousOn
      (continuousOn_schellingApproxSol_Ioi (hK_pos n) T hα hβ' hv₀_m hv₀_b))
  have hw_b : ∀ n, ∀ s ≥ 0, ∀ y, |wSeq n s y| ≤ 1 := fun n s _ y ↦ by
    simp only [wSeq]; split_ifs <;> simp [abs_schellingH_le_one]
  have hglobal : IsGlobalSubdiffMildSolution T α β v₀ v_inf :=
    isGlobalSubdiffMildSolution_of_tendsto_approx_torusDuhamel (M_g := 1) hT hα hw_m hw_b hv_zero
      (fun τ hτ ↦ (hv_unif τ hτ).congr (Filter.Eventually.of_forall fun n p hp ↦ by
        have ht0 : 0 ≤ p.1 := (by positivity : (0 : ℝ) ≤ 1 / τ).trans hp.1.1
        exact ((isApproxMildSolution_schellingApproxSol (hK_pos n) T hα hβ' hv₀_m hv₀_b).2.2
          p.1 ht0 p.2).trans (torusDuhamel_congr_pos ht0 (fun r hr _ _ ↦ by simp [wSeq, hr]) p.2)))
      (fun s hs y ε hε ↦ (schellingH_eventually_in_subdiff_envelope hT hK_top (hpt_pos hs y)
        hε).mono fun n hn ↦ by simpa [wSeq, hs] using hn)
  refine ⟨hglobal, fun t ht x ↦
    (hglobal (t + 1) (by linarith)).abs_le_one hT hα hβ hv₀_b ⟨ht, by linarith⟩ x, ?_⟩
  rintro ⟨t₀, x₀⟩ ⟨ht₀, -⟩; have ht₀_pos : 0 < t₀ := ht₀
  have hc := (hglobal (t₀ + 1) (by linarith)).continuousOn_Ioc hT hα hβ' hv₀_m hv₀_b
  exact ((hc (t₀, x₀) ⟨⟨ht₀_pos, by linarith⟩, trivial⟩).continuousAt
    (prod_mem_nhds (Ioc_mem_nhds ht₀_pos (by linarith)) univ_mem)).continuousWithinAt

/-- Existence of a global mild solution `v_∞` to the limiting subdifferential PDE bounded by `1`
and jointly continuous on `(0, ∞) × 𝕋^d`. -/
theorem exists_globalSubdiffMildSolution {d : ℕ} {T α β : ℝ}
    (hT : T ∈ Icc 0 1) (hα : 0 < α) (hβ : 0 ≤ β)
    {v₀ : UnitAddTorus (Fin d) → ℝ} (hv₀_m : AEStronglyMeasurable v₀) (hv₀_b : ∀ x, |v₀ x| ≤ 1) :
    ∃ v_inf : ℝ → UnitAddTorus (Fin d) → ℝ, IsGlobalSubdiffMildSolution T α β v₀ v_inf ∧
      (∀ x, v_inf 0 x = v₀ x) ∧ (∀ t ≥ 0, ∀ x, |v_inf t x| ≤ 1) ∧
      ContinuousOn (Function.uncurry v_inf) (Ioi 0 ×ˢ univ) := by
  have hβ' : -1 / 2 < β := by linarith
  set wSeq : ℕ → ℝ → UnitAddTorus (Fin d) → ℝ := fun n s y ↦
    if 0 < s then schellingH (n + 1) T (schellingApproxSol (n + 1) T α β v₀ s y) else 0
  have hw_m (n : ℕ) : Measurable (Function.uncurry (wSeq n)) :=
    measurable_pos_time_ext ((continuous_schellingH (Nat.succ_pos n) T).comp_continuousOn
      (continuousOn_schellingApproxSol_Ioi (Nat.succ_pos n) T hα hβ' hv₀_m hv₀_b))
  have hw_b : ∀ n, ∀ s ≥ 0, ∀ y, |wSeq n s y| ≤ 1 := fun n s _ y ↦ by
    simp only [wSeq]; split_ifs <;> simp [abs_schellingH_le_one]
  have hdiff : ∀ τ > 1, TendstoUniformlyOn
      (fun n (p : ℝ × UnitAddTorus (Fin d)) ↦
        schellingApproxSol (n + 1) T α β v₀ p.1 p.2 -
          torusDuhamel (2 * β + 1) (4 * α) v₀ (wSeq n) p.1 p.2)
      (fun _ ↦ (0 : ℝ)) atTop (Icc (1 / τ) τ ×ˢ univ) := by
    intro τ hτ
    have hconst : TendstoUniformlyOn (fun (_ : ℕ) (_ : ℝ × UnitAddTorus (Fin d)) ↦ (0 : ℝ))
        (fun _ ↦ (0 : ℝ)) atTop (Icc (1 / τ) τ ×ˢ univ) :=
      tendsto_const_nhds.tendstoUniformlyOn_const _
    refine hconst.congr (Filter.Eventually.of_forall fun n p hp ↦ ?_)
    have ht0 : 0 ≤ p.1 := (by positivity : (0 : ℝ) ≤ 1 / τ).trans hp.1.1
    have hsol := isApproxMildSolution_schellingApproxSol (Nat.succ_pos n) T hα hβ' hv₀_m hv₀_b
    have heq : schellingApproxSol (n + 1) T α β v₀ p.1 p.2 =
        torusDuhamel (2 * β + 1) (4 * α) v₀ (wSeq n) p.1 p.2 :=
      (hsol.2.2 p.1 ht0 p.2).trans
        (torusDuhamel_congr_pos ht0 (fun r hr _ _ ↦ by simp [wSeq, hr]) p.2)
    dsimp only; rw [heq, sub_self]
  obtain ⟨ψ, v_inf, hψ_sm, hv_zero, _, hv_unif⟩ :=
    exists_subseq_tendstoUniformlyOn_of_approx_torusDuhamel (lam := 2 * β + 1) (γ := 4 * α)
      (M_g := 1) (by linarith) (by positivity) hv₀_m hv₀_b hw_m hw_b hdiff
  obtain ⟨hglobal, hbdd, hcont⟩ := isGlobalSubdiffMildSolution_of_tendsto_schellingApproxSol
    hT hα hβ hv₀_m hv₀_b (fun k ↦ Nat.succ_pos (ψ k))
    ((tendsto_add_atTop_nat 1).comp hψ_sm.tendsto_atTop) hv_zero hv_unif
  exact ⟨v_inf, hglobal, hv_zero, hbdd, hcont⟩

/-- Existence of a global `[0, 1]`-density mild solution `u_∞` to the limiting reaction-diffusion
PDE taking values in `[0, 1]` and jointly continuous on `(0, ∞) × 𝕋^d`. -/
theorem exists_globalLimitDensityMildSolution {d : ℕ} {T α β : ℝ}
    (hT : T ∈ Icc 0 1) (hα : 0 < α) (hβ : 0 ≤ β) {u₀ : UnitAddTorus (Fin d) → ℝ}
    (hu₀_m : AEStronglyMeasurable u₀) (hu₀_b : ∀ x, u₀ x ∈ Icc 0 1) :
    ∃ u_inf : ℝ → UnitAddTorus (Fin d) → ℝ, IsGlobalLimitDensityMildSolution T α β u₀ u_inf ∧
      (∀ x, u_inf 0 x = u₀ x) ∧ (∀ t ≥ 0, ∀ x, u_inf t x ∈ Icc 0 1) ∧
      ContinuousOn (Function.uncurry u_inf) (Ioi 0 ×ˢ univ) := by
  obtain ⟨v_inf, hv_sol, hv_zero, hv_bdd, hv_cont⟩ := exists_globalSubdiffMildSolution hT hα hβ
    (v₀ := fun y ↦ 2 * u₀ y - 1) ((hu₀_m.const_mul 2).sub aestronglyMeasurable_const)
    (fun x ↦ abs_le.mpr ⟨by linarith [(hu₀_b x).1], by linarith [(hu₀_b x).2]⟩)
  refine ⟨fun t x ↦ (v_inf t x + 1) / 2, fun τ hτ ↦ ?_,
    fun x ↦ by dsimp only; rw [hv_zero x]; ring,
    fun t ht x ↦ ⟨by linarith [(abs_le.mp (hv_bdd t ht x)).1],
      by linarith [(abs_le.mp (hv_bdd t ht x)).2]⟩,
    ((hv_cont.add (continuousOn_const (c := (1 : ℝ)))).div_const 2).congr fun ⟨t, x⟩ _ ↦ rfl⟩
  rw [isLimitDensityMildSolution_iff_isSubdiffMildSolution,
    show (fun t x ↦ 2 * ((v_inf t x + 1) / 2) - 1) = v_inf by ext t x; ring]
  exact hv_sol τ hτ

/-! ### 4. Non-Uniqueness: Three Explicit Mild Solutions (`rem:non-unique`) -/

/-- First spatially homogeneous mild solution from `v₀ ≡ 2ρ(T)`: `2ρ(T) e^{-2βt}`. -/
def nonUniqueSol1 {d : ℕ} (T β : ℝ) (t : ℝ) (_ : UnitAddTorus (Fin d)) : ℝ :=
  2 * thresholdShift T * Real.exp (-2 * β * t)

/-- Definitional expansion of `nonUniqueSol1`. -/
theorem nonUniqueSol1_def {d : ℕ} (T β : ℝ) :
    nonUniqueSol1 (d := d) T β = fun t _ ↦ 2 * thresholdShift T * Real.exp (-2 * β * t) := rfl

@[simp]
theorem nonUniqueSol1_apply {d : ℕ} (T β t : ℝ) (x : UnitAddTorus (Fin d)) :
    nonUniqueSol1 T β t x = 2 * thresholdShift T * Real.exp (-2 * β * t) := rfl

/-- Second spatially homogeneous mild solution from `v₀ ≡ 2ρ(T)`: segregation jump
`2ρ(T) e^{-(2β+1)t} + (1 / (1 + 2β)) (1 - e^{-(2β+1)t})`. -/
def nonUniqueSol2 {d : ℕ} (T β : ℝ) (t : ℝ) (_ : UnitAddTorus (Fin d)) : ℝ :=
  2 * thresholdShift T * Real.exp (-(2 * β + 1) * t) +
    (1 / (1 + 2 * β)) * (1 - Real.exp (-(2 * β + 1) * t))

/-- Definitional expansion of `nonUniqueSol2`. -/
theorem nonUniqueSol2_def {d : ℕ} (T β : ℝ) :
    nonUniqueSol2 (d := d) T β = fun t _ ↦ 2 * thresholdShift T * Real.exp (-(2 * β + 1) * t) +
      (1 / (1 + 2 * β)) * (1 - Real.exp (-(2 * β + 1) * t)) := rfl

@[simp]
theorem nonUniqueSol2_apply {d : ℕ} (T β t : ℝ) (x : UnitAddTorus (Fin d)) :
    nonUniqueSol2 T β t x = 2 * thresholdShift T * Real.exp (-(2 * β + 1) * t) +
      (1 / (1 + 2 * β)) * (1 - Real.exp (-(2 * β + 1) * t)) := rfl

/-- Third spatially homogeneous mild solution from `v₀ ≡ 2ρ(T)`: stationary `2ρ(T)`. -/
def nonUniqueSol3 {d : ℕ} (T : ℝ) (_ : ℝ) (_ : UnitAddTorus (Fin d)) : ℝ :=
  2 * thresholdShift T

/-- Definitional expansion of `nonUniqueSol3`. -/
theorem nonUniqueSol3_def {d : ℕ} (T : ℝ) :
    nonUniqueSol3 (d := d) T = fun _ _ ↦ 2 * thresholdShift T := rfl

@[simp]
theorem nonUniqueSol3_apply {d : ℕ} (T t : ℝ) (x : UnitAddTorus (Fin d)) :
    nonUniqueSol3 T t x = 2 * thresholdShift T := rfl

/-- `nonUniqueSol1` is a global subdifferential mild solution from `v₀ ≡ 2ρ(T)`. At `ρ = 0`,
`v₁ = v₃ = 0` while `±v₂` and `0` yield three distinct mild solutions. -/
theorem isGlobalSubdiffMildSolution_nonUniqueSol1 {d : ℕ} {T α β : ℝ}
    (hT : T ∈ Icc 0 1) (hα : 0 < α) (hβ : 0 < β) :
    IsGlobalSubdiffMildSolution T α β (fun _ ↦ 2 * thresholdShift T)
      (nonUniqueSol1 (d := d) T β) := by
  intro τ hτ; have hρ0 : 0 ≤ thresholdShift T := thresholdShift_nonneg T
  have h2ρ1 : 2 * thresholdShift T ≤ 1 := by linarith [thresholdShift_le_half hT]
  rw [isSubdiffMildSolution_iff_exists_measurable_bounded hT α β τ]
  refine ⟨fun s _ ↦ if 0 ≤ s then 2 * thresholdShift T * Real.exp (-2 * β * s) else 0,
    Measurable.ite (measurableSet_Ici.preimage measurable_fst)
      (measurable_const.mul ((measurable_const.mul measurable_fst).exp)) measurable_const,
    fun s _ ↦ ?_, ?_, fun t ht x ↦ ?_⟩
  · dsimp only; split_ifs with hs
    · rw [abs_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by nlinarith))).trans h2ρ1
    · norm_num
  · filter_upwards [ae_fst_Ioo_prod (d := d) τ] with p hp
    simp only [hp.1.le, ↓reduceIte, nonUniqueSol1_apply]
    have hq_nn : 0 ≤ 2 * thresholdShift T * Real.exp (-2 * β * p.1) := by positivity
    have hq_le : 2 * thresholdShift T * Real.exp (-2 * β * p.1) ≤ 2 * thresholdShift T :=
      mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith [hp.1]))
    rw [schellingHInf_def, schellingHInfRight_def]; split_ifs <;> constructor <;> linarith
  · rw [nonUniqueSol1_apply, torusDuhamel_const_space (by positivity) _ _ ht.1 x]
    have hcongr : ∫ s in (0 : ℝ)..t, Real.exp (-(2 * β + 1) * (t - s)) *
          (if 0 ≤ s then 2 * thresholdShift T * Real.exp (-2 * β * s) else 0) =
        2 * thresholdShift T * Real.exp (-(2 * β + 1) * t) * ∫ s in (0 : ℝ)..t, Real.exp s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs; simp only [hs.1, ↓reduceIte]
      have he : Real.exp (-(2 * β + 1) * (t - s)) * Real.exp (-2 * β * s) =
          Real.exp (-(2 * β + 1) * t) * Real.exp s := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      linear_combination 2 * thresholdShift T * he
    rw [hcongr, integral_exp, Real.exp_zero]
    have hm : Real.exp (-(2 * β + 1) * t) * Real.exp t = Real.exp (-2 * β * t) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination -2 * thresholdShift T * hm

/-- `nonUniqueSol2` is a global subdifferential mild solution from `v₀ ≡ 2ρ(T)` whenever
`2ρ(T) < 1 / (1 + 2β)`. -/
theorem isGlobalSubdiffMildSolution_nonUniqueSol2 {d : ℕ} {T α β : ℝ}
    (hT : T ∈ Icc 0 1) (hα : 0 < α) (hβ : 0 < β)
    (hsub : 2 * thresholdShift T < 1 / (1 + 2 * β)) :
    IsGlobalSubdiffMildSolution T α β (fun _ ↦ 2 * thresholdShift T)
      (nonUniqueSol2 (d := d) T β) := by
  intro τ hτ; have hlam : 0 < 2 * β + 1 := by linarith
  rw [isSubdiffMildSolution_iff_exists_measurable_bounded hT α β τ]
  refine ⟨fun _ _ ↦ 1, measurable_const, fun _ _ ↦ by norm_num, ?_, fun t ht x ↦ ?_⟩
  · filter_upwards [ae_fst_Ioo_prod (d := d) τ] with p hp
    have hexp_lt : Real.exp (-(2 * β + 1) * p.1) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [hp.1])
    have hv2_gt : 2 * thresholdShift T < nonUniqueSol2 (d := d) T β p.1 p.2 := by
      simp only [nonUniqueSol2_apply]; nlinarith [hsub, hexp_lt]
    rw [schellingHInf_def, schellingHInfRight_def]
    split_ifs <;> constructor <;> linarith [thresholdShift_nonneg T]
  · rw [nonUniqueSol2_apply, torusDuhamel_const_space (by positivity) _ _ ht.1 x]
    simp only [mul_one]
    rw [integral_exp_damped_const (2 * β + 1) t hlam.ne', show 1 + 2 * β = 2 * β + 1 by ring]
    ring

/-- `nonUniqueSol3` is a global subdifferential mild solution from `v₀ ≡ 2ρ(T)` whenever
`2ρ(T) ≤ 1 / (1 + 2β)`. -/
theorem isGlobalSubdiffMildSolution_nonUniqueSol3 {d : ℕ} {T α β : ℝ}
    (hT : T ∈ Icc 0 1) (hα : 0 < α) (hβ : 0 < β)
    (hsub : 2 * thresholdShift T ≤ 1 / (1 + 2 * β)) :
    IsGlobalSubdiffMildSolution T α β (fun _ ↦ 2 * thresholdShift T)
      (nonUniqueSol3 (d := d) T) := by
  intro τ hτ; have hρ0 : 0 ≤ thresholdShift T := thresholdShift_nonneg T
  have hlam : 0 < 2 * β + 1 := by linarith
  have hw_le1 : 2 * thresholdShift T * (2 * β + 1) ≤ 1 := by
    have := (le_div_iff₀ (by linarith : 0 < 1 + 2 * β)).mp hsub; linarith
  rw [isSubdiffMildSolution_iff_exists_measurable_bounded hT α β τ]
  refine ⟨fun _ _ ↦ 2 * thresholdShift T * (2 * β + 1), measurable_const,
    fun _ _ ↦ by rw [abs_of_nonneg (by positivity)]; exact hw_le1,
    ae_of_all _ fun _ ↦ by
      simp only [nonUniqueSol3_apply]; rw [schellingHInf_def, schellingHInfRight_def]
      split_ifs <;> constructor <;> nlinarith [hρ0, hβ, hw_le1],
    fun t ht x ↦ by
      rw [nonUniqueSol3_apply, torusDuhamel_const_space (by positivity) _ _ ht.1 x,
        intervalIntegral.integral_mul_const, integral_exp_damped_const (2 * β + 1) t hlam.ne']
      field_simp [hlam.ne']; ring⟩

/-- Strict pointwise ordering `v₁ < v₃ < v₂` at every `t > 0` and `x ∈ 𝕋^d` when
`0 < β` and `0 < 2ρ(T) < 1 / (1 + 2β)`. -/
theorem nonUniqueSol_strict_order {d : ℕ} {T β : ℝ} (hβ : 0 < β)
    (hρ_pos : 0 < 2 * thresholdShift T) (hsub : 2 * thresholdShift T < 1 / (1 + 2 * β))
    {t : ℝ} (ht : 0 < t) (x : UnitAddTorus (Fin d)) :
    nonUniqueSol1 T β t x < nonUniqueSol3 T t x ∧
      nonUniqueSol3 T t x < nonUniqueSol2 T β t x := by
  simp only [nonUniqueSol1_apply, nonUniqueSol2_apply, nonUniqueSol3_apply]
  have h1 : Real.exp (-2 * β * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have h2 : Real.exp (-(2 * β + 1) * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  constructor <;> nlinarith

/-! ### 5. Monotone Operators and Minimal/Maximal Iteration Sandwich (`rem:monotone`) -/

/-- Lower monotone Duhamel operator `\underline{F}` using `schellingHInf`. -/
def lowerSubdiffOp {d : ℕ} (T α β : ℝ) (v₀ : UnitAddTorus (Fin d) → ℝ)
    (v : ℝ → UnitAddTorus (Fin d) → ℝ) (t : ℝ) (x : UnitAddTorus (Fin d)) : ℝ :=
  torusDuhamel (2 * β + 1) (4 * α) v₀ (fun s y ↦ schellingHInf T (v s y)) t x

/-- Definitional expansion of `lowerSubdiffOp`. -/
theorem lowerSubdiffOp_def {d : ℕ} (T α β : ℝ) (v₀ : UnitAddTorus (Fin d) → ℝ)
    (v : ℝ → UnitAddTorus (Fin d) → ℝ) :
    lowerSubdiffOp T α β v₀ v = fun t x ↦
      torusDuhamel (2 * β + 1) (4 * α) v₀ (fun s y ↦ schellingHInf T (v s y)) t x := rfl

@[simp]
theorem lowerSubdiffOp_apply {d : ℕ} (T α β : ℝ) (v₀ : UnitAddTorus (Fin d) → ℝ)
    (v : ℝ → UnitAddTorus (Fin d) → ℝ) (t : ℝ) (x : UnitAddTorus (Fin d)) :
    lowerSubdiffOp T α β v₀ v t x =
      torusDuhamel (2 * β + 1) (4 * α) v₀ (fun s y ↦ schellingHInf T (v s y)) t x := rfl

/-- Upper monotone Duhamel operator `\overline{F}` using `schellingHInfRight`. -/
def upperSubdiffOp {d : ℕ} (T α β : ℝ) (v₀ : UnitAddTorus (Fin d) → ℝ)
    (v : ℝ → UnitAddTorus (Fin d) → ℝ) (t : ℝ) (x : UnitAddTorus (Fin d)) : ℝ :=
  torusDuhamel (2 * β + 1) (4 * α) v₀ (fun s y ↦ schellingHInfRight T (v s y)) t x

/-- Definitional expansion of `upperSubdiffOp`. -/
theorem upperSubdiffOp_def {d : ℕ} (T α β : ℝ) (v₀ : UnitAddTorus (Fin d) → ℝ)
    (v : ℝ → UnitAddTorus (Fin d) → ℝ) :
    upperSubdiffOp T α β v₀ v = fun t x ↦
      torusDuhamel (2 * β + 1) (4 * α) v₀ (fun s y ↦ schellingHInfRight T (v s y)) t x := rfl

@[simp]
theorem upperSubdiffOp_apply {d : ℕ} (T α β : ℝ) (v₀ : UnitAddTorus (Fin d) → ℝ)
    (v : ℝ → UnitAddTorus (Fin d) → ℝ) (t : ℝ) (x : UnitAddTorus (Fin d)) :
    upperSubdiffOp T α β v₀ v t x =
      torusDuhamel (2 * β + 1) (4 * α) v₀ (fun s y ↦ schellingHInfRight T (v s y)) t x := rfl

private lemma measurable_schellingHInf (T : ℝ) : Measurable (schellingHInf T) := by
  rw [show schellingHInf T = fun q ↦
      if q ≤ -2 * thresholdShift T then -1 else if q ≤ 2 * thresholdShift T then q else 1 from
    funext (schellingHInf_def T)]
  exact Measurable.ite measurableSet_Iic measurable_const
    (Measurable.ite measurableSet_Iic measurable_id measurable_const)

private lemma measurable_schellingHInfRight (T : ℝ) : Measurable (schellingHInfRight T) := by
  rw [show schellingHInfRight T = fun q ↦
      if q < -2 * thresholdShift T then -1 else if q < 2 * thresholdShift T then q else 1 from
    funext (schellingHInfRight_def T)]
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Iio measurable_id measurable_const)

/-- Monotonicity of `\underline{F}`. -/
theorem lowerSubdiffOp_mono {d : ℕ} {T α β : ℝ} (hT : T ∈ Icc 0 1) (hα : 0 < α)
    (v₀ : UnitAddTorus (Fin d) → ℝ) {u v : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hu_m : Measurable (Function.uncurry u)) (hv_m : Measurable (Function.uncurry v))
    {t : ℝ} (ht : 0 ≤ t) (hle : ∀ s ∈ Icc 0 t, ∀ y, u s y ≤ v s y) (x : UnitAddTorus (Fin d)) :
    lowerSubdiffOp T α β v₀ u t x ≤ lowerSubdiffOp T α β v₀ v t x :=
  torusDuhamel_mono_forcing (g₁ := fun s y ↦ schellingHInf T (u s y))
    (g₂ := fun s y ↦ schellingHInf T (v s y)) (M_g := 1) (by positivity) ht
    ((measurable_schellingHInf T).comp hu_m) (fun _ _ _ ↦ abs_schellingHInf_le_one hT _)
    ((measurable_schellingHInf T).comp hv_m) (fun _ _ _ ↦ abs_schellingHInf_le_one hT _)
    ((ae_prod_fst (ae_restrict_mem measurableSet_Icc)).mono fun p hp ↦
      schellingHInf_mono hT (hle p.1 hp p.2)) x

/-- Monotonicity of `\overline{F}`. -/
theorem upperSubdiffOp_mono {d : ℕ} {T α β : ℝ} (hT : T ∈ Icc 0 1) (hα : 0 < α)
    (v₀ : UnitAddTorus (Fin d) → ℝ) {u v : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hu_m : Measurable (Function.uncurry u)) (hv_m : Measurable (Function.uncurry v))
    {t : ℝ} (ht : 0 ≤ t) (hle : ∀ s ∈ Icc 0 t, ∀ y, u s y ≤ v s y) (x : UnitAddTorus (Fin d)) :
    upperSubdiffOp T α β v₀ u t x ≤ upperSubdiffOp T α β v₀ v t x :=
  torusDuhamel_mono_forcing (g₁ := fun s y ↦ schellingHInfRight T (u s y))
    (g₂ := fun s y ↦ schellingHInfRight T (v s y)) (M_g := 1) (by positivity) ht
    ((measurable_schellingHInfRight T).comp hu_m) (fun _ _ _ ↦ abs_schellingHInfRight_le_one hT _)
    ((measurable_schellingHInfRight T).comp hv_m) (fun _ _ _ ↦ abs_schellingHInfRight_le_one hT _)
    ((ae_prod_fst (ae_restrict_mem measurableSet_Icc)).mono fun p hp ↦
      schellingHInfRight_mono hT (hle p.1 hp p.2)) x

/-- Pointwise dominance `\underline{F}(u) ≤ \overline{F}(u)`. -/
theorem lowerSubdiffOp_le_upperSubdiffOp {d : ℕ} {T α β : ℝ} (hT : T ∈ Icc 0 1) (hα : 0 < α)
    (v₀ : UnitAddTorus (Fin d) → ℝ) {u : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hu_m : Measurable (Function.uncurry u)) {t : ℝ} (ht : 0 ≤ t) (x : UnitAddTorus (Fin d)) :
    lowerSubdiffOp T α β v₀ u t x ≤ upperSubdiffOp T α β v₀ u t x :=
  torusDuhamel_mono_forcing (g₁ := fun s y ↦ schellingHInf T (u s y))
    (g₂ := fun s y ↦ schellingHInfRight T (u s y)) (M_g := 1) (by positivity) ht
    ((measurable_schellingHInf T).comp hu_m) (fun _ _ _ ↦ abs_schellingHInf_le_one hT _)
    ((measurable_schellingHInfRight T).comp hu_m) (fun _ _ _ ↦ abs_schellingHInfRight_le_one hT _)
    (ae_of_all _ fun p ↦ schellingHInf_le_schellingHInfRight hT (u p.1 p.2)) x

/-- Lower monotone Picard iterates `W^n`: `W^0 = -1`, `W^{n+1} = \underline{F}(W^n)` for `t>0`. -/
def lowerSubdiffIter {d : ℕ} (T α β : ℝ) (v₀ : UnitAddTorus (Fin d) → ℝ) :
    ℕ → ℝ → UnitAddTorus (Fin d) → ℝ
  | 0 => fun _ _ ↦ -1
  | n + 1 => fun t x ↦ if 0 < t then lowerSubdiffOp T α β v₀ (lowerSubdiffIter T α β v₀ n) t x
      else v₀ x

/-- Upper monotone Picard iterates `V^n`: `V^0 = 1`, `V^{n+1} = \overline{F}(V^n)` for `t>0`. -/
def upperSubdiffIter {d : ℕ} (T α β : ℝ) (v₀ : UnitAddTorus (Fin d) → ℝ) :
    ℕ → ℝ → UnitAddTorus (Fin d) → ℝ
  | 0 => fun _ _ ↦ 1
  | n + 1 => fun t x ↦ if 0 < t then upperSubdiffOp T α β v₀ (upperSubdiffIter T α β v₀ n) t x
      else v₀ x

@[simp]
theorem lowerSubdiffIter_zero {d : ℕ} (T α β : ℝ) (v₀ : UnitAddTorus (Fin d) → ℝ)
    (t : ℝ) (x : UnitAddTorus (Fin d)) : lowerSubdiffIter T α β v₀ 0 t x = -1 := rfl

@[simp]
theorem upperSubdiffIter_zero {d : ℕ} (T α β : ℝ) (v₀ : UnitAddTorus (Fin d) → ℝ)
    (t : ℝ) (x : UnitAddTorus (Fin d)) : upperSubdiffIter T α β v₀ 0 t x = 1 := rfl

/-- Step equation `W^{n+1}(t, x) = \underline{F}(W^n)(t, x)` for `t ≥ 0`. -/
theorem lowerSubdiffIter_succ_of_nonneg {d : ℕ} (T α β : ℝ) (v₀ : UnitAddTorus (Fin d) → ℝ)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : UnitAddTorus (Fin d)) :
    lowerSubdiffIter T α β v₀ (n + 1) t x =
      lowerSubdiffOp T α β v₀ (lowerSubdiffIter T α β v₀ n) t x := by
  rcases ht.eq_or_lt with rfl | ht_pos <;> simp [lowerSubdiffIter, *]

/-- Step equation `V^{n+1}(t, x) = \overline{F}(V^n)(t, x)` for `t ≥ 0`. -/
theorem upperSubdiffIter_succ_of_nonneg {d : ℕ} (T α β : ℝ) (v₀ : UnitAddTorus (Fin d) → ℝ)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : UnitAddTorus (Fin d)) :
    upperSubdiffIter T α β v₀ (n + 1) t x =
      upperSubdiffOp T α β v₀ (upperSubdiffIter T α β v₀ n) t x := by
  rcases ht.eq_or_lt with rfl | ht_pos <;> simp [upperSubdiffIter, *]

private lemma measurable_monotoneIter_step {d : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : -1 / 2 < β)
    {v₀ : UnitAddTorus (Fin d) → ℝ} (hv₀_m : Measurable v₀) (hv₀_b : ∀ x, |v₀ x| ≤ 1)
    {g : ℝ → UnitAddTorus (Fin d) → ℝ} (hg_m : Measurable (Function.uncurry g))
    (hg_b : ∀ s y, |g s y| ≤ 1) :
    Measurable fun p : ℝ × UnitAddTorus (Fin d) ↦
      if 0 < p.1 then torusDuhamel (2 * β + 1) (4 * α) v₀ g p.1 p.2 else v₀ p.2 := by
  have hcont : ContinuousOn (fun p : ℝ × UnitAddTorus (Fin d) ↦
      torusDuhamel (2 * β + 1) (4 * α) v₀ g p.1 p.2) (Ioi 0 ×ˢ univ) := by
    rintro ⟨t₀, x₀⟩ ⟨ht₀, -⟩; have ht₀_pos : 0 < t₀ := ht₀
    have hc := continuousOn_torusDuhamel_Ioc (lam := 2 * β + 1) (γ := 4 * α) (τ := t₀ + 1)
      (by linarith) (by positivity) hv₀_m.aestronglyMeasurable hv₀_b hg_m (fun s _ y ↦ hg_b s y)
    exact ((hc (t₀, x₀) ⟨⟨ht₀_pos, by linarith⟩, trivial⟩).continuousAt
      (prod_mem_nhds (Ioc_mem_nhds ht₀_pos (by linarith)) univ_mem)).continuousWithinAt
  have hsum : (fun p : ℝ × UnitAddTorus (Fin d) ↦
        if 0 < p.1 then torusDuhamel (2 * β + 1) (4 * α) v₀ g p.1 p.2 else v₀ p.2) =
      (fun p : ℝ × UnitAddTorus (Fin d) ↦
        if 0 < p.1 then torusDuhamel (2 * β + 1) (4 * α) v₀ g p.1 p.2 else 0) +
      (fun p : ℝ × UnitAddTorus (Fin d) ↦ if 0 < p.1 then (0 : ℝ) else v₀ p.2) := by
    ext ⟨t, x⟩; dsimp only [Pi.add_apply]; split_ifs <;> simp
  rw [hsum]; exact (measurable_pos_time_ext hcont).add
    (Measurable.ite (measurableSet_Ioi.preimage measurable_fst) measurable_const
      (hv₀_m.comp measurable_snd))

private lemma measurable_subdiffIters {d : ℕ} {T α β : ℝ} (hT : T ∈ Icc 0 1)
    (hα : 0 < α) (hβ : -1 / 2 < β) {v₀ : UnitAddTorus (Fin d) → ℝ} (hv₀_m : Measurable v₀)
    (hv₀_b : ∀ x, |v₀ x| ≤ 1) (n : ℕ) :
    Measurable (Function.uncurry (lowerSubdiffIter T α β v₀ n)) ∧
      Measurable (Function.uncurry (upperSubdiffIter T α β v₀ n)) := by
  induction n with
  | zero => exact ⟨measurable_const, measurable_const⟩
  | succ n ih =>
    exact ⟨measurable_monotoneIter_step hα hβ hv₀_m hv₀_b
        (g := fun s y ↦ schellingHInf T (lowerSubdiffIter T α β v₀ n s y))
        ((measurable_schellingHInf T).comp ih.1) (fun _ _ ↦ abs_schellingHInf_le_one hT _),
      measurable_monotoneIter_step hα hβ hv₀_m hv₀_b
        (g := fun s y ↦ schellingHInfRight T (upperSubdiffIter T α β v₀ n s y))
        ((measurable_schellingHInfRight T).comp ih.2)
        (fun _ _ ↦ abs_schellingHInfRight_le_one hT _)⟩

/-- Inductive monotone sandwich `-1 ≤ W^n ≤ W^{n+1} ≤ V^{n+1} ≤ V^n ≤ 1` for all `n : ℕ`,
`t ≥ 0`, and `x ∈ 𝕋^d`. -/
theorem lowerSubdiffIter_le_upperSubdiffIter_sandwich {d : ℕ} {T α β : ℝ}
    (hT : T ∈ Icc 0 1) (hα : 0 < α) (hβ : 0 ≤ β)
    {v₀ : UnitAddTorus (Fin d) → ℝ} (hv₀_m : Measurable v₀) (hv₀_b : ∀ x, |v₀ x| ≤ 1) :
    ∀ n : ℕ, ∀ {t : ℝ}, 0 ≤ t → ∀ x,
      -1 ≤ lowerSubdiffIter T α β v₀ n t x ∧
      lowerSubdiffIter T α β v₀ n t x ≤ lowerSubdiffIter T α β v₀ (n + 1) t x ∧
      lowerSubdiffIter T α β v₀ (n + 1) t x ≤ upperSubdiffIter T α β v₀ (n + 1) t x ∧
      upperSubdiffIter T α β v₀ (n + 1) t x ≤ upperSubdiffIter T α β v₀ n t x ∧
      upperSubdiffIter T α β v₀ n t x ≤ 1 := by
  have hβ' : -1 / 2 < β := by linarith
  intro n; induction n with
  | zero =>
    intro t ht x
    have hW1 := abs_le.mp (abs_torusDuhamel_le_one hα hβ ht hv₀_b
      (fun _ _ _ ↦ abs_schellingHInf_le_one hT (-1)) x)
    have hV1 := abs_le.mp (abs_torusDuhamel_le_one hα hβ ht hv₀_b
      (fun _ _ _ ↦ abs_schellingHInfRight_le_one hT 1) x)
    rw [lowerSubdiffIter_zero, upperSubdiffIter_zero,
      lowerSubdiffIter_succ_of_nonneg _ _ _ _ _ ht, upperSubdiffIter_succ_of_nonneg _ _ _ _ _ ht]
    refine ⟨le_rfl, hW1.1, ?_, hV1.2, le_rfl⟩
    exact (lowerSubdiffOp_mono hT hα v₀ measurable_const measurable_const ht
      (fun _ _ _ ↦ by norm_num) x).trans
      (lowerSubdiffOp_le_upperSubdiffOp hT hα v₀ measurable_const ht x)
  | succ n ih =>
    intro t ht x
    have hm := measurable_subdiffIters hT hα hβ' hv₀_m hv₀_b
    refine ⟨(ih ht x).1.trans (ih ht x).2.1, ?_, ?_, ?_, (ih ht x).2.2.2.1.trans (ih ht x).2.2.2.2⟩
    · rw [lowerSubdiffIter_succ_of_nonneg _ _ _ _ _ ht,
        lowerSubdiffIter_succ_of_nonneg _ _ _ _ _ ht]
      exact lowerSubdiffOp_mono hT hα v₀ (hm n).1 (hm (n + 1)).1 ht (fun s hs y ↦ (ih hs.1 y).2.1) x
    · rw [lowerSubdiffIter_succ_of_nonneg _ _ _ _ _ ht,
        upperSubdiffIter_succ_of_nonneg _ _ _ _ _ ht]
      exact (lowerSubdiffOp_mono hT hα v₀ (hm (n + 1)).1 (hm (n + 1)).2 ht
        (fun s hs y ↦ (ih hs.1 y).2.2.1) x).trans
        (lowerSubdiffOp_le_upperSubdiffOp hT hα v₀ (hm (n + 1)).2 ht x)
    · rw [upperSubdiffIter_succ_of_nonneg _ _ _ _ _ ht,
        upperSubdiffIter_succ_of_nonneg _ _ _ _ _ ht]
      exact upperSubdiffOp_mono hT hα v₀ (hm (n + 1)).2 (hm n).2 ht
        (fun s hs y ↦ (ih hs.1 y).2.2.2.1) x

/-- Every subdifferential mild solution `v` on `[0, τ]` with `|v₀| ≤ 1` is bracketed pointwise
between every lower and upper monotone iterate: `W^n(t, x) ≤ v(t, x) ≤ V^n(t, x)`. -/
theorem isSubdiffMildSolution_mem_iter_interval {d : ℕ} {T α β τ : ℝ}
    (hT : T ∈ Icc 0 1) (hα : 0 < α) (hβ : 0 ≤ β)
    {v₀ : UnitAddTorus (Fin d) → ℝ} (hv₀_m : Measurable v₀) (hv₀_b : ∀ x, |v₀ x| ≤ 1)
    {v : ℝ → UnitAddTorus (Fin d) → ℝ} (hv : IsSubdiffMildSolution T α β τ v₀ v) :
    ∀ n : ℕ, ∀ t ∈ Icc 0 τ, ∀ x,
      lowerSubdiffIter T α β v₀ n t x ≤ v t x ∧ v t x ≤ upperSubdiffIter T α β v₀ n t x := by
  have hβ' : -1 / 2 < β := by linarith
  obtain ⟨w, hw_m, hw_b, hw_sub, hv_eq⟩ :=
    (isSubdiffMildSolution_iff_exists_measurable_bounded hT α β τ v₀ v).mp hv
  intro n; induction n with
  | zero =>
    intro t ht x; simpa [lowerSubdiffIter_zero, upperSubdiffIter_zero] using
      abs_le.mp (hv.abs_le_one hT hα hβ hv₀_b ht x)
  | succ n ih =>
    intro t ht x
    rw [lowerSubdiffIter_succ_of_nonneg _ _ _ _ _ ht.1,
      upperSubdiffIter_succ_of_nonneg _ _ _ _ _ ht.1, hv_eq t ht x]
    have hm := measurable_subdiffIters hT hα hβ' hv₀_m hv₀_b n
    have hsub_t : ∀ᵐ p : ℝ × UnitAddTorus (Fin d) ∂((volume.restrict (Icc 0 t)).prod volume),
        schellingHInf T (v p.1 p.2) ≤ w p.1 p.2 ∧
          w p.1 p.2 ≤ schellingHInfRight T (v p.1 p.2) :=
      ae_mono (Measure.prod_mono (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl)
        le_rfl) hw_sub
    have hIcc_t : ∀ᵐ p : ℝ × UnitAddTorus (Fin d) ∂((volume.restrict (Icc 0 t)).prod volume),
        p.1 ∈ Icc 0 t := ae_prod_fst (ae_restrict_mem measurableSet_Icc)
    constructor
    · refine torusDuhamel_mono_forcing
        (g₁ := fun s y ↦ schellingHInf T (lowerSubdiffIter T α β v₀ n s y)) (M_g := 1)
        (by positivity) ht.1 ((measurable_schellingHInf T).comp hm.1)
        (fun _ _ _ ↦ abs_schellingHInf_le_one hT _) hw_m (fun s _ y ↦ hw_b s y) ?_ x
      filter_upwards [hsub_t, hIcc_t] with p hp_sub hp_Icc
      exact (schellingHInf_mono hT (ih p.1 ⟨hp_Icc.1, hp_Icc.2.trans ht.2⟩ p.2).1).trans hp_sub.1
    · refine torusDuhamel_mono_forcing
        (g₂ := fun s y ↦ schellingHInfRight T (upperSubdiffIter T α β v₀ n s y)) (M_g := 1)
        (by positivity) ht.1 hw_m (fun s _ y ↦ hw_b s y)
        ((measurable_schellingHInfRight T).comp hm.2)
        (fun _ _ _ ↦ abs_schellingHInfRight_le_one hT _) ?_ x
      filter_upwards [hsub_t, hIcc_t] with p hp_sub hp_Icc
      exact hp_sub.2.trans
        (schellingHInfRight_mono hT (ih p.1 ⟨hp_Icc.1, hp_Icc.2.trans ht.2⟩ p.2).2)

end Papers.arxiv_2302_09866
