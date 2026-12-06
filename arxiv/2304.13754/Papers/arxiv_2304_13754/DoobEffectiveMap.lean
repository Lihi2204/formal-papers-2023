module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Gutiérrez, Adrián Canella-Ortiz,
   Carlos Pérez-Espigares, "Finding the effective dynamics to make rare events typical in
   chaotic maps", arXiv:2304.13754 (v1), https://arxiv.org/abs/2304.13754v1, DOI:
   https://doi.org/10.1103/PhysRevLett.131.227201. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Logic.Function.Conjugate
public import Mathlib.Probability.CDF

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Doob Effective Map via Cumulative-Distribution Conjugacy

This module formalizes the deterministic coordinate-conjugacy construction of the Doob effective
map $f^D = \gamma \circ f \circ \gamma^{-1}$ from `arXiv:2304.13754v1` under standard Lean axioms.
Given an interval map $f$ with strictly positive integrable invariant density $\rho$ on $[a, b]$
and a target Doob stationary density $\rho^D$ on $[a_D, b_D]$, the cumulative distribution
functions $F$ and $F^D$ define a strictly increasing homeomorphism
$\gamma = (F^D)^{-1} \circ F : [a, b] \to [a_D, b_D]$ pushing $\rho \, dx$ forward to
$\rho^D \, dy$, conjugating $f$ to $f^D$, preserving invariant measures and ergodicity, and
preserving fixed points, periodic orbits, minimal periods, and stability multipliers.

## Main declarations

* `Papers.arxiv_2304_13754.IsIntervalProbDensity`,
  `Papers.arxiv_2304_13754.densityMeasure`,
  `Papers.arxiv_2304_13754.IsIntervalProbDensity.isProbabilityMeasure`,
  `Papers.arxiv_2304_13754.IsIntervalProbDensity.cdf_eq_intervalIntegral`,
  `Papers.arxiv_2304_13754.IsIntervalProbDensity.continuous_cdf`,
  `Papers.arxiv_2304_13754.IsIntervalProbDensity.strictMonoOn_cdf`,
  `Papers.arxiv_2304_13754.IsIntervalProbDensity.hasDerivAt_cdf`: interval probability densities,
  their induced Borel probability measures, and smoothness and monotonicity of their cumulative
  distribution functions.
* `Papers.arxiv_2304_13754.cdfConjugacy`,
  `Papers.arxiv_2304_13754.cdf_cdfConjugacy`,
  `Papers.arxiv_2304_13754.cdfConjugacy_left_inv`,
  `Papers.arxiv_2304_13754.cdfConjugacy_right_inv`,
  `Papers.arxiv_2304_13754.bijOn_cdfConjugacy`,
  `Papers.arxiv_2304_13754.strictMonoOn_cdfConjugacy`,
  `Papers.arxiv_2304_13754.continuousOn_cdfConjugacy`,
  `Papers.arxiv_2304_13754.cdfConjugacyHomeomorph`,
  `Papers.arxiv_2304_13754.hasDerivAt_cdfConjugacy`: the cumulative-distribution conjugacy
  $\gamma = (F^D)^{-1} \circ F$, its inverse identities, compact-interval homeomorphism bundling,
  and interior derivative $\gamma'(x) = \rho(x) / \rho^D(\gamma(x))$.
* `Papers.arxiv_2304_13754.map_densityMeasure_cdfConjugacy`,
  `Papers.arxiv_2304_13754.measurePreserving_cdfConjugacy`: exact measure pushforward from
  $\rho \, dx$ to $\rho^D \, dy$ under $\gamma$.
* `Papers.arxiv_2304_13754.doobEffectiveMap`,
  `Papers.arxiv_2304_13754.doobEffectiveMap_comp_cdfConjugacy`,
  `Papers.arxiv_2304_13754.semiconj_cdfConjugacyHomeomorph`,
  `Papers.arxiv_2304_13754.iterate_doobEffectiveMap_apply`,
  `Papers.arxiv_2304_13754.measurePreserving_doobEffectiveMap`,
  `Papers.arxiv_2304_13754.ergodic_doobEffectiveMap_iff`: the Doob effective map
  $f^D = \gamma \circ f \circ \gamma^{-1}$, topological conjugacy on trajectories, invariant
  density preservation, and ergodicity equivalence.
* `Papers.arxiv_2304_13754.isFixedPt_doobEffectiveMap_iff`,
  `Papers.arxiv_2304_13754.isPeriodicPt_doobEffectiveMap_iff`,
  `Papers.arxiv_2304_13754.minimalPeriod_doobEffectiveMap`,
  `Papers.arxiv_2304_13754.hasDerivAt_doobEffectiveMap_of_isFixedPt`,
  `Papers.arxiv_2304_13754.hasDerivAt_iterate_doobEffectiveMap_of_isPeriodicPt`: preservation of
  fixed points, periodic orbits, minimal periods, and stability multipliers $(f^D)'(\gamma(x^*)) =
  f'(x^*)$ and $((f^D)^n)'(\gamma(x^*)) = (f^n)'(x^*)$.

## Source correspondence

* Main text lines 98–105, Eq. `\label{effmap}` in
  `LDs_chaotic_arXiv_vdef.tex` (`arXiv:2304.13754v1`):
  `cdfConjugacy`, `doobEffectiveMap`, `semiconj_cdfConjugacyHomeomorph`,
  `map_densityMeasure_cdfConjugacy`, `measurePreserving_doobEffectiveMap`,
  `ergodic_doobEffectiveMap_iff`.
* Main text line 107 in `LDs_chaotic_arXiv_vdef.tex`:
  `isFixedPt_doobEffectiveMap_iff`, `isPeriodicPt_doobEffectiveMap_iff`,
  `minimalPeriod_doobEffectiveMap`, `hasDerivAt_doobEffectiveMap_of_isFixedPt`,
  `hasDerivAt_iterate_doobEffectiveMap_of_isPeriodicPt`.
* Supplemental Material §S1.4 lines 965–996, Eqs. `\label{gamma}` and `\label{fD}` plus the
  commutative diagram (lines 984–991) in
  `LDs_chaotic_arXiv_vdef.tex`:
  `IsIntervalProbDensity`, `densityMeasure`, `cdf_cdfConjugacy`, `cdfConjugacyHomeomorph`,
  `hasDerivAt_cdfConjugacy`, `doobEffectiveMap_comp_cdfConjugacy`,
  `cdfConjugacy_inv_doobEffectiveMap_comp`, `iterate_doobEffectiveMap_apply`.

## Formalization Notes

None for the cumulative-distribution conjugacy and Doob effective map construction. Requiring
strict positivity $\rho(x) > 0$ on the open interior $(a, b)$ together with Lebesgue integrability
on $[a, b]$ naturally accommodates integrable endpoint-divergent densities such as the arcsine
invariant density $\rho(x) = (\pi \sqrt{x(1 - x)})^{-1}$ on $[0, 1]$ studied in the main text.
-/

public section

namespace Papers.arxiv_2304_13754

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Interval probability densities and cumulative distribution functions -/

section IntervalProbDensity

/-- Predicate asserting that `ρ : ℝ → ℝ` is a strictly positive Lebesgue-integrable probability
density on a nontrivial compact interval `[a, b]`: `a < b`, `0 < ρ x` for every interior point
`x ∈ (a, b)`, `ρ` is integrable on `[a, b]`, and `∫ x in a..b, ρ x = 1`. -/
def IsIntervalProbDensity (a b : ℝ) (ρ : ℝ → ℝ) : Prop :=
  a < b ∧ (∀ x ∈ Set.Ioo a b, 0 < ρ x) ∧ IntegrableOn ρ (Set.Icc a b) volume ∧
    (∫ x in a..b, ρ x = 1)

theorem isIntervalProbDensity_def (a b : ℝ) (ρ : ℝ → ℝ) :
    IsIntervalProbDensity a b ρ =
      (a < b ∧ (∀ x ∈ Set.Ioo a b, 0 < ρ x) ∧ IntegrableOn ρ (Set.Icc a b) volume ∧
        (∫ x in a..b, ρ x = 1)) := (rfl)

theorem isIntervalProbDensity_iff {a b : ℝ} {ρ : ℝ → ℝ} :
    IsIntervalProbDensity a b ρ ↔
      a < b ∧ (∀ x ∈ Set.Ioo a b, 0 < ρ x) ∧ IntegrableOn ρ (Set.Icc a b) volume ∧
        (∫ x in a..b, ρ x = 1) := Iff.rfl

variable {a b : ℝ} {ρ : ℝ → ℝ}

/-- Endpoint strict inequality `a < b` for an interval probability density. -/
theorem IsIntervalProbDensity.lt (hρ : IsIntervalProbDensity a b ρ) : a < b :=
  (isIntervalProbDensity_iff.mp hρ).1

/-- Endpoint inequality `a ≤ b` for an interval probability density. -/
theorem IsIntervalProbDensity.le (hρ : IsIntervalProbDensity a b ρ) : a ≤ b := hρ.lt.le

/-- Strict interior positivity `0 < ρ x` on `Set.Ioo a b`. -/
theorem IsIntervalProbDensity.pos (hρ : IsIntervalProbDensity a b ρ) {x : ℝ}
    (hx : x ∈ Set.Ioo a b) : 0 < ρ x := (isIntervalProbDensity_iff.mp hρ).2.1 x hx

/-- Lebesgue integrability of `ρ` on `Set.Icc a b`. -/
theorem IsIntervalProbDensity.integrableOn (hρ : IsIntervalProbDensity a b ρ) :
    IntegrableOn ρ (Set.Icc a b) volume := (isIntervalProbDensity_iff.mp hρ).2.2.1

/-- Unit normalization `∫ x in a..b, ρ x = 1` of an interval probability density. -/
theorem IsIntervalProbDensity.intervalIntegral_eq_one (hρ : IsIntervalProbDensity a b ρ) :
    ∫ x in a..b, ρ x = 1 := (isIntervalProbDensity_iff.mp hρ).2.2.2

/-- The uniform density `(b - a)⁻¹` on any nontrivial interval `[a, b]` (`a < b`) satisfies
`IsIntervalProbDensity`. -/
theorem isIntervalProbDensity_const (hab : a < b) :
    IsIntervalProbDensity a b (fun _ ↦ (b - a)⁻¹) := by
  have hsub : 0 < b - a := sub_pos.mpr hab
  rw [isIntervalProbDensity_iff]
  refine ⟨hab, fun _ _ ↦ inv_pos.mpr hsub, integrableOn_const (by simp), ?_⟩
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_inv_cancel₀ hsub.ne']

/-- Borel measure on `ℝ` supported on `Set.Icc a b` with Lebesgue density `ρ`. -/
noncomputable def densityMeasure (a b : ℝ) (ρ : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Set.Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (ρ x))

theorem densityMeasure_def (a b : ℝ) (ρ : ℝ → ℝ) :
    densityMeasure a b ρ =
      (volume.restrict (Set.Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (ρ x)) := (rfl)

/-- Every `densityMeasure` assigns zero mass to singletons. -/
theorem nullSingletonClass_densityMeasure (a b : ℝ) (ρ : ℝ → ℝ) :
    NullSingletonClass (densityMeasure a b ρ) :=
  ⟨fun x ↦ by
    rw [densityMeasure_def]
    exact withDensity_absolutelyContinuous _ _ (measure_singleton x)⟩

local instance instNullSingletonClassDensityMeasure (a b : ℝ) (ρ : ℝ → ℝ) :
    NullSingletonClass (densityMeasure a b ρ) := nullSingletonClass_densityMeasure a b ρ

/-- Almost every point under `densityMeasure a b ρ` belongs to `Set.Icc a b`. -/
theorem ae_mem_Icc_densityMeasure (a b : ℝ) (ρ : ℝ → ℝ) :
    ∀ᵐ x ∂densityMeasure a b ρ, x ∈ Set.Icc a b := by
  rw [ae_iff, show {x : ℝ | x ∉ Set.Icc a b} = (Set.Icc a b)ᶜ from rfl, densityMeasure_def]
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]

private lemma ae_nonneg_restrict_Icc (hρ : IsIntervalProbDensity a b ρ) {s : Set ℝ}
    (hs : s ⊆ Set.Icc a b) : 0 ≤ᵐ[volume.restrict s] ρ := by
  have hIoo : ∀ᵐ x ∂volume.restrict (Set.Ioo a b), 0 ≤ ρ x :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦ (hρ.pos hx).le
  have hIcc : 0 ≤ᵐ[volume.restrict (Set.Icc a b)] ρ := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hIoo
  exact ae_mono (Measure.restrict_mono hs le_rfl) hIcc

/-- If `ρ` is an interval probability density on `[a, b]`, then `densityMeasure a b ρ` is a Borel
probability measure on `ℝ`. -/
theorem IsIntervalProbDensity.isProbabilityMeasure (hρ : IsIntervalProbDensity a b ρ) :
    IsProbabilityMeasure (densityMeasure a b ρ) := by
  refine ⟨?_⟩
  rw [densityMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hρ.integrableOn (ae_nonneg_restrict_Icc hρ Subset.rfl),
    ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hρ.le,
    hρ.intervalIntegral_eq_one, ENNReal.ofReal_one]

/-- Below the left endpoint (`x ≤ a`), the cumulative distribution function of
`densityMeasure a b ρ` vanishes. -/
theorem IsIntervalProbDensity.cdf_eq_of_le_left (hρ : IsIntervalProbDensity a b ρ) {x : ℝ}
    (hx : x ≤ a) : ProbabilityTheory.cdf (densityMeasure a b ρ) x = 0 := by
  have := hρ.isProbabilityMeasure
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def]
  have hnull : densityMeasure a b ρ (Set.Iic x) = 0 := by
    rw [densityMeasure_def]
    refine withDensity_absolutelyContinuous _ _ ?_
    rw [Measure.restrict_apply measurableSet_Iic]
    refine measure_mono_null (fun u hu ↦ ?_) (measure_singleton a)
    exact mem_singleton_iff.mpr (le_antisymm (hu.1.trans hx) hu.2.1)
  simp [hnull]

/-- Above the right endpoint (`b ≤ x`), the cumulative distribution function of
`densityMeasure a b ρ` equals `1`. -/
theorem IsIntervalProbDensity.cdf_eq_of_le_right (hρ : IsIntervalProbDensity a b ρ) {x : ℝ}
    (hx : b ≤ x) : ProbabilityTheory.cdf (densityMeasure a b ρ) x = 1 := by
  have := hρ.isProbabilityMeasure
  exact Measure.cdf_eq_one_of_ae_le (densityMeasure a b ρ)
    ((ae_mem_Icc_densityMeasure a b ρ).mono fun _ hu ↦ hu.2.trans hx)

/-- On `[a, b]`, the cumulative distribution function of `densityMeasure a b ρ` is given by the
interval integral `∫ u in a..x, ρ u`. -/
theorem IsIntervalProbDensity.cdf_eq_intervalIntegral (hρ : IsIntervalProbDensity a b ρ) {x : ℝ}
    (hx : x ∈ Set.Icc a b) :
    ProbabilityTheory.cdf (densityMeasure a b ρ) x = ∫ u in a..x, ρ u := by
  have := hρ.isProbabilityMeasure
  have hsub : Set.Icc a x ⊆ Set.Icc a b := Icc_subset_Icc_right hx.2
  have hinter : Set.Iic x ∩ Set.Icc a b = Set.Icc a x := by
    ext u; simp only [mem_inter_iff, mem_Iic, mem_Icc]
    exact ⟨fun ⟨hux, hau, _⟩ ↦ ⟨hau, hux⟩, fun ⟨hau, hux⟩ ↦ ⟨hux, hau, hux.trans hx.2⟩⟩
  have hint : IntegrableOn ρ (Set.Icc a x) volume := hρ.integrableOn.mono_set hsub
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Icc a x)] ρ := ae_nonneg_restrict_Icc hρ hsub
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def, densityMeasure_def,
    withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, hinter,
    ← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
    ENNReal.toReal_ofReal (setIntegral_nonneg_of_ae_restrict hnonneg),
    ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hx.1]

/-- The cumulative distribution function of `densityMeasure a b ρ` is globally continuous on `ℝ`. -/
theorem IsIntervalProbDensity.continuous_cdf (hρ : IsIntervalProbDensity a b ρ) :
    Continuous (ProbabilityTheory.cdf (densityMeasure a b ρ)) := by
  have := hρ.isProbabilityMeasure
  exact Measure.continuous_cdf_of_noAtoms (densityMeasure a b ρ)

/-- The cumulative distribution function of `densityMeasure a b ρ` is strictly increasing on
`Set.Icc a b`. -/
theorem IsIntervalProbDensity.strictMonoOn_cdf (hρ : IsIntervalProbDensity a b ρ) :
    StrictMonoOn (ProbabilityTheory.cdf (densityMeasure a b ρ)) (Set.Icc a b) := by
  intro x hx y hy hxy
  rw [hρ.cdf_eq_intervalIntegral hx, hρ.cdf_eq_intervalIntegral hy]
  have hint_ax : IntervalIntegrable ρ volume a x :=
    (hρ.integrableOn.mono_set
      (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)).intervalIntegrable
  have hint_xy : IntervalIntegrable ρ volume x y :=
    (hρ.integrableOn.mono_set
      (by rw [uIcc_of_le hxy.le]; exact Icc_subset_Icc hx.1 hy.2)).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_ax hint_xy, lt_add_iff_pos_right,
    intervalIntegral.integral_of_le hxy.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  have hsub : Set.Ioo x y ⊆ Set.Icc a b := Ioo_subset_Icc_self.trans (Icc_subset_Icc hx.1 hy.2)
  have hpos_Ioo : ∀ u ∈ Set.Ioo x y, 0 < ρ u :=
    fun _ hu ↦ hρ.pos ⟨hx.1.trans_lt hu.1, hu.2.trans_le hy.2⟩
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioo x y)] ρ :=
    (ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ (hpos_Ioo u hu).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg (hρ.integrableOn.mono_set hsub),
    inter_eq_right.mpr fun u hu ↦ (hpos_Ioo u hu).ne', Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy)

/-- At every interior point `x ∈ Set.Ioo a b`, the cumulative distribution function of
`densityMeasure a b ρ` takes values strictly inside `(0, 1)`. -/
theorem IsIntervalProbDensity.cdf_mem_Ioo (hρ : IsIntervalProbDensity a b ρ) {x : ℝ}
    (hx : x ∈ Set.Ioo a b) : ProbabilityTheory.cdf (densityMeasure a b ρ) x ∈ Set.Ioo 0 1 := by
  have hmem : x ∈ Set.Icc a b := ⟨hx.1.le, hx.2.le⟩
  refine ⟨?_, ?_⟩
  · rw [← hρ.cdf_eq_of_le_left le_rfl]
    exact hρ.strictMonoOn_cdf (left_mem_Icc.mpr hρ.le) hmem hx.1
  · rw [← hρ.cdf_eq_of_le_right le_rfl]
    exact hρ.strictMonoOn_cdf hmem (right_mem_Icc.mpr hρ.le) hx.2

/-- Fundamental theorem of calculus for the cumulative distribution function of
`densityMeasure a b ρ`: at any interior point `x ∈ Set.Ioo a b` where `ρ` is continuous,
`ProbabilityTheory.cdf (densityMeasure a b ρ)` has derivative `ρ x`. -/
theorem IsIntervalProbDensity.hasDerivAt_cdf (hρ : IsIntervalProbDensity a b ρ) {x : ℝ}
    (hx : x ∈ Set.Ioo a b) (hcont : ContinuousAt ρ x) :
    HasDerivAt (ProbabilityTheory.cdf (densityMeasure a b ρ)) (ρ x) x := by
  have hint_ax : IntervalIntegrable ρ volume a x :=
    (hρ.integrableOn.mono_set
      (by rw [uIcc_of_le hx.1.le]; exact Icc_subset_Icc_right hx.2.le)).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter ρ (𝓝 x) volume :=
    AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hρ.integrableOn.aestronglyMeasurable
      (Icc_mem_nhds hx.1 hx.2)
  refine (intervalIntegral.integral_hasDerivAt_right hint_ax hmeas hcont).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with u hu
  exact hρ.cdf_eq_intervalIntegral ⟨hu.1.le, hu.2.le⟩

end IntervalProbDensity

/-! ### Cumulative-distribution conjugacy $\gamma = (F^D)^{-1} \circ F$ -/

section CdfConjugacy

/-- Cumulative-distribution coordinate conjugacy $\gamma = (F^D)^{-1} \circ F$ mapping `[a, b]`
with density `ρ` onto `[aD, bD]` with density `ρD`, clamped to `aD` on `(-∞, a]` and `bD` on
`[b, +∞)`. -/
noncomputable def cdfConjugacy (a b aD bD : ℝ) (ρ ρD : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ a then aD
  else if b ≤ x then bD
  else ProbabilityTheory.genInvCdf (ProbabilityTheory.cdf (densityMeasure aD bD ρD))
    (ProbabilityTheory.cdf (densityMeasure a b ρ) x)

theorem cdfConjugacy_def (a b aD bD : ℝ) (ρ ρD : ℝ → ℝ) :
    cdfConjugacy a b aD bD ρ ρD = fun x ↦
      if x ≤ a then aD
      else if b ≤ x then bD
      else ProbabilityTheory.genInvCdf (ProbabilityTheory.cdf (densityMeasure aD bD ρD))
        (ProbabilityTheory.cdf (densityMeasure a b ρ) x) := (rfl)

/-- Evaluation of `cdfConjugacy` below or at the left endpoint `x ≤ a`. -/
theorem cdfConjugacy_of_le_left {a b aD bD : ℝ} (ρ ρD : ℝ → ℝ) {x : ℝ} (hx : x ≤ a) :
    cdfConjugacy a b aD bD ρ ρD x = aD := by
  rw [cdfConjugacy_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

@[simp]
theorem cdfConjugacy_left (a b aD bD : ℝ) (ρ ρD : ℝ → ℝ) :
    cdfConjugacy a b aD bD ρ ρD a = aD := cdfConjugacy_of_le_left ρ ρD le_rfl

/-- Evaluation of `cdfConjugacy` at or above the right endpoint `b ≤ x` when `a < b`. -/
theorem cdfConjugacy_of_le_right {a b aD bD : ℝ} (ρ ρD : ℝ → ℝ) (hab : a < b) {x : ℝ}
    (hx : b ≤ x) : cdfConjugacy a b aD bD ρ ρD x = bD := by
  have hxa : ¬ x ≤ a := not_le_of_gt (hab.trans_le hx)
  rw [cdfConjugacy_def]; simp only [hxa, ↓reduceIte, hx]

/-- Evaluation of `cdfConjugacy` on the open interior `x ∈ Set.Ioo a b` as the generalized inverse
quantile `(F^D)⁻¹(F(x))`. -/
theorem cdfConjugacy_of_mem_Ioo {a b aD bD : ℝ} (ρ ρD : ℝ → ℝ) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    cdfConjugacy a b aD bD ρ ρD x =
      ProbabilityTheory.genInvCdf (ProbabilityTheory.cdf (densityMeasure aD bD ρD))
        (ProbabilityTheory.cdf (densityMeasure a b ρ) x) := by
  have hxa : ¬ x ≤ a := not_le_of_gt hx.1
  have hxb : ¬ b ≤ x := not_le_of_gt hx.2
  rw [cdfConjugacy_def]; simp only [hxa, ↓reduceIte, hxb]

variable {a b aD bD : ℝ} {ρ ρD : ℝ → ℝ}

private lemma genInvCdf_cdf_mem_Ioo (hρD : IsIntervalProbDensity aD bD ρD) {u : ℝ}
    (hu : u ∈ Set.Ioo 0 1) :
    ProbabilityTheory.genInvCdf (ProbabilityTheory.cdf (densityMeasure aD bD ρD)) u ∈
      Set.Ioo aD bD := by
  have hFD_eq :
      ProbabilityTheory.cdf (densityMeasure aD bD ρD)
        (ProbabilityTheory.genInvCdf (ProbabilityTheory.cdf (densityMeasure aD bD ρD)) u) = u :=
    (ProbabilityTheory.isCdf_cdf _).apply_genInvCdf hρD.continuous_cdf hu.1 hu.2
  refine ⟨lt_of_not_ge fun hle ↦ ?_, lt_of_not_ge fun hge ↦ ?_⟩
  · exact hu.1.not_ge (hFD_eq ▸
      (ProbabilityTheory.monotone_cdf _ hle).trans_eq (hρD.cdf_eq_of_le_left le_rfl))
  · exact hu.2.not_ge (hFD_eq ▸
      (hρD.cdf_eq_of_le_right le_rfl).symm.le.trans (ProbabilityTheory.monotone_cdf _ hge))

/-- `cdfConjugacy` maps every interior point `x ∈ Set.Ioo a b` into `Set.Ioo aD bD`. -/
theorem cdfConjugacy_mem_Ioo (hρ : IsIntervalProbDensity a b ρ)
    (hρD : IsIntervalProbDensity aD bD ρD) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    cdfConjugacy a b aD bD ρ ρD x ∈ Set.Ioo aD bD := by
  rw [cdfConjugacy_of_mem_Ioo ρ ρD hx]; exact genInvCdf_cdf_mem_Ioo hρD (hρ.cdf_mem_Ioo hx)

/-- For every real `x`, `cdfConjugacy a b aD bD ρ ρD x` lies in `Set.Icc aD bD`. -/
theorem cdfConjugacy_mem_Icc (hρ : IsIntervalProbDensity a b ρ)
    (hρD : IsIntervalProbDensity aD bD ρD) (x : ℝ) :
    cdfConjugacy a b aD bD ρ ρD x ∈ Set.Icc aD bD := by
  rcases le_or_gt x a with hxa | hxa
  · rw [cdfConjugacy_of_le_left ρ ρD hxa]; exact left_mem_Icc.mpr hρD.le
  · rcases le_or_gt b x with hbx | hbx
    · rw [cdfConjugacy_of_le_right ρ ρD hρ.lt hbx]; exact right_mem_Icc.mpr hρD.le
    · exact Ioo_subset_Icc_self (cdfConjugacy_mem_Ioo hρ hρD ⟨hxa, hbx⟩)

/-- `cdfConjugacy` maps `Set.Icc a b` into `Set.Icc aD bD`. -/
theorem mapsTo_cdfConjugacy (hρ : IsIntervalProbDensity a b ρ)
    (hρD : IsIntervalProbDensity aD bD ρD) :
    Set.MapsTo (cdfConjugacy a b aD bD ρ ρD) (Set.Icc a b) (Set.Icc aD bD) :=
  fun x _ ↦ cdfConjugacy_mem_Icc hρ hρD x

private lemma cdf_cdfConjugacy_all (hρ : IsIntervalProbDensity a b ρ)
    (hρD : IsIntervalProbDensity aD bD ρD) (x : ℝ) :
    ProbabilityTheory.cdf (densityMeasure aD bD ρD) (cdfConjugacy a b aD bD ρ ρD x) =
      ProbabilityTheory.cdf (densityMeasure a b ρ) x := by
  rcases le_or_gt x a with hxa | hxa
  · rw [cdfConjugacy_of_le_left ρ ρD hxa, hρD.cdf_eq_of_le_left le_rfl, hρ.cdf_eq_of_le_left hxa]
  · rcases le_or_gt b x with hbx | hbx
    · rw [cdfConjugacy_of_le_right ρ ρD hρ.lt hbx, hρD.cdf_eq_of_le_right le_rfl,
        hρ.cdf_eq_of_le_right hbx]
    · have hu := hρ.cdf_mem_Ioo ⟨hxa, hbx⟩
      rw [cdfConjugacy_of_mem_Ioo ρ ρD ⟨hxa, hbx⟩]
      exact (ProbabilityTheory.isCdf_cdf _).apply_genInvCdf hρD.continuous_cdf hu.1 hu.2

/-- Cumulative distribution identity $F^D(\gamma(x)) = F(x)$ on `[a, b]`. -/
theorem cdf_cdfConjugacy (hρ : IsIntervalProbDensity a b ρ)
    (hρD : IsIntervalProbDensity aD bD ρD) :
    ∀ x ∈ Set.Icc a b,
      ProbabilityTheory.cdf (densityMeasure aD bD ρD) (cdfConjugacy a b aD bD ρ ρD x) =
        ProbabilityTheory.cdf (densityMeasure a b ρ) x :=
  fun x _ ↦ cdf_cdfConjugacy_all hρ hρD x

/-- Left-inverse identity $\gamma^{-1}(\gamma(x)) = x$ on `[a, b]`, where $\gamma^{-1}$ is given by
swapping `(a, b, ρ)` and `(aD, bD, ρD)`. -/
theorem cdfConjugacy_left_inv (hρ : IsIntervalProbDensity a b ρ)
    (hρD : IsIntervalProbDensity aD bD ρD) :
    ∀ x ∈ Set.Icc a b, cdfConjugacy aD bD a b ρD ρ (cdfConjugacy a b aD bD ρ ρD x) = x := by
  intro x hx
  apply hρ.strictMonoOn_cdf.injOn (cdfConjugacy_mem_Icc hρD hρ _) hx
  rw [cdf_cdfConjugacy_all hρD hρ, cdf_cdfConjugacy_all hρ hρD]

/-- Right-inverse identity $\gamma(\gamma^{-1}(y)) = y$ on `[aD, bD]`. -/
theorem cdfConjugacy_right_inv (hρ : IsIntervalProbDensity a b ρ)
    (hρD : IsIntervalProbDensity aD bD ρD) :
    ∀ y ∈ Set.Icc aD bD, cdfConjugacy a b aD bD ρ ρD (cdfConjugacy aD bD a b ρD ρ y) = y :=
  cdfConjugacy_left_inv hρD hρ

/-- `cdfConjugacy` restricts to a bijection between `[a, b]` and `[aD, bD]`. -/
theorem bijOn_cdfConjugacy (hρ : IsIntervalProbDensity a b ρ)
    (hρD : IsIntervalProbDensity aD bD ρD) :
    Set.BijOn (cdfConjugacy a b aD bD ρ ρD) (Set.Icc a b) (Set.Icc aD bD) :=
  Set.InvOn.bijOn ⟨cdfConjugacy_left_inv hρ hρD, cdfConjugacy_right_inv hρ hρD⟩
    (mapsTo_cdfConjugacy hρ hρD) (mapsTo_cdfConjugacy hρD hρ)

/-- `cdfConjugacy` is strictly increasing on `[a, b]`. -/
theorem strictMonoOn_cdfConjugacy (hρ : IsIntervalProbDensity a b ρ)
    (hρD : IsIntervalProbDensity aD bD ρD) :
    StrictMonoOn (cdfConjugacy a b aD bD ρ ρD) (Set.Icc a b) := by
  intro x hx y hy hxy
  have hlt : ProbabilityTheory.cdf (densityMeasure aD bD ρD) (cdfConjugacy a b aD bD ρ ρD x) <
      ProbabilityTheory.cdf (densityMeasure aD bD ρD) (cdfConjugacy a b aD bD ρ ρD y) := by
    rw [cdf_cdfConjugacy hρ hρD x hx, cdf_cdfConjugacy hρ hρD y hy]
    exact hρ.strictMonoOn_cdf hx hy hxy
  exact lt_of_not_ge fun hle ↦ hlt.not_ge (ProbabilityTheory.monotone_cdf _ hle)

private noncomputable def cdfConjugacyOrderIso (hρ : IsIntervalProbDensity a b ρ)
    (hρD : IsIntervalProbDensity aD bD ρD) : Set.Icc a b ≃o Set.Icc aD bD where
  toFun x := ⟨cdfConjugacy a b aD bD ρ ρD x.1, mapsTo_cdfConjugacy hρ hρD x.2⟩
  invFun y := ⟨cdfConjugacy aD bD a b ρD ρ y.1, mapsTo_cdfConjugacy hρD hρ y.2⟩
  left_inv x := Subtype.ext (cdfConjugacy_left_inv hρ hρD x.1 x.2)
  right_inv y := Subtype.ext (cdfConjugacy_right_inv hρ hρD y.1 y.2)
  map_rel_iff' {x y} := (strictMonoOn_cdfConjugacy hρ hρD).le_iff_le x.2 y.2

/-- Topological homeomorphism `Set.Icc a b ≃ₜ Set.Icc aD bD` induced by the cumulative-distribution
conjugacy $\gamma = (F^D)^{-1} \circ F$. -/
noncomputable def cdfConjugacyHomeomorph (hρ : IsIntervalProbDensity a b ρ)
    (hρD : IsIntervalProbDensity aD bD ρD) : Set.Icc a b ≃ₜ Set.Icc aD bD :=
  (cdfConjugacyOrderIso hρ hρD).toHomeomorph

@[simp]
theorem cdfConjugacyHomeomorph_apply (hρ : IsIntervalProbDensity a b ρ)
    (hρD : IsIntervalProbDensity aD bD ρD) (x : Set.Icc a b) :
    (cdfConjugacyHomeomorph hρ hρD x : ℝ) = cdfConjugacy a b aD bD ρ ρD x.1 := (rfl)

@[simp]
theorem cdfConjugacyHomeomorph_symm_apply (hρ : IsIntervalProbDensity a b ρ)
    (hρD : IsIntervalProbDensity aD bD ρD) (y : Set.Icc aD bD) :
    ((cdfConjugacyHomeomorph hρ hρD).symm y : ℝ) = cdfConjugacy aD bD a b ρD ρ y.1 := (rfl)

/-- `cdfConjugacy` is continuous on `[a, b]`. -/
theorem continuousOn_cdfConjugacy (hρ : IsIntervalProbDensity a b ρ)
    (hρD : IsIntervalProbDensity aD bD ρD) :
    ContinuousOn (cdfConjugacy a b aD bD ρ ρD) (Set.Icc a b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp (cdfConjugacyHomeomorph hρ hρD).continuous

/-- `cdfConjugacy` is globally continuous on `ℝ`. -/
theorem continuous_cdfConjugacy (hρ : IsIntervalProbDensity a b ρ)
    (hρD : IsIntervalProbDensity aD bD ρD) : Continuous (cdfConjugacy a b aD bD ρ ρD) := by
  have hclamp_mem : ∀ x : ℝ, max a (min b x) ∈ Set.Icc a b := fun _ ↦
    ⟨le_max_left _ _, max_le hρ.le (min_le_left _ _)⟩
  have hclamp_eq : cdfConjugacy a b aD bD ρ ρD =
      fun x ↦ cdfConjugacy a b aD bD ρ ρD (max a (min b x)) := by
    ext x
    rcases le_or_gt x a with hxa | hxa
    · rw [min_eq_right (hxa.trans hρ.le), max_eq_left hxa, cdfConjugacy_of_le_left ρ ρD hxa,
        cdfConjugacy_left]
    · rcases le_or_gt b x with hbx | hbx
      · rw [min_eq_left hbx, max_eq_right hρ.le, cdfConjugacy_of_le_right ρ ρD hρ.lt hbx,
          cdfConjugacy_of_le_right ρ ρD hρ.lt le_rfl]
      · rw [min_eq_right hbx.le, max_eq_right hxa.le]
  rw [hclamp_eq]
  exact (continuousOn_cdfConjugacy hρ hρD).comp_continuous (by fun_prop) hclamp_mem

/-- Interior differentiability of `cdfConjugacy`: at `x ∈ Set.Ioo a b` where `ρ` is continuous at
`x` and `ρD` is continuous at `γ(x)`, `cdfConjugacy` has derivative `ρ(x) / ρD(γ(x))`. -/
theorem hasDerivAt_cdfConjugacy (hρ : IsIntervalProbDensity a b ρ)
    (hρD : IsIntervalProbDensity aD bD ρD) {x : ℝ} (hx : x ∈ Set.Ioo a b)
    (hcont : ContinuousAt ρ x)
    (hcontD : ContinuousAt ρD (cdfConjugacy a b aD bD ρ ρD x)) :
    HasDerivAt (cdfConjugacy a b aD bD ρ ρD)
      (ρ x / ρD (cdfConjugacy a b aD bD ρ ρD x)) x := by
  let μ := densityMeasure a b ρ
  let μD := densityMeasure aD bD ρD
  let u := ProbabilityTheory.cdf μ x
  have hu : u ∈ Set.Ioo 0 1 := hρ.cdf_mem_Ioo hx
  have hγx_eq : cdfConjugacy a b aD bD ρ ρD x =
      ProbabilityTheory.genInvCdf (ProbabilityTheory.cdf μD) u :=
    cdfConjugacy_of_mem_Ioo ρ ρD hx
  have hγx_mem : cdfConjugacy a b aD bD ρ ρD x ∈ Set.Ioo aD bD :=
    cdfConjugacy_mem_Ioo hρ hρD hx
  have hq_maps : Set.MapsTo μD.quantile (Set.Ioo 0 1) (Set.Icc aD bD) := fun v hv ↦ by
    rw [← ProbabilityTheory.genInvCdf_cdf]
    exact Ioo_subset_Icc_self (genInvCdf_cdf_mem_Ioo hρD hv)
  have hq_contOn : ContinuousOn (ProbabilityTheory.genInvCdf (ProbabilityTheory.cdf μD))
      (Set.Ioo 0 1) := by
    rw [funext (ProbabilityTheory.genInvCdf_cdf μD)]
    exact μD.continuousOn_quantile_of_strictMonoOn ordConnected_Icc hρD.strictMonoOn_cdf hq_maps
  have hq_contAt : ContinuousAt (ProbabilityTheory.genInvCdf (ProbabilityTheory.cdf μD)) u :=
    hq_contOn.continuousAt (Ioo_mem_nhds hu.1 hu.2)
  have hFD_deriv : HasDerivAt (ProbabilityTheory.cdf μD)
      (ρD (ProbabilityTheory.genInvCdf (ProbabilityTheory.cdf μD) u))
      (ProbabilityTheory.genInvCdf (ProbabilityTheory.cdf μD) u) :=
    hγx_eq ▸ hρD.hasDerivAt_cdf hγx_mem hcontD
  have hρD_ne : ρD (ProbabilityTheory.genInvCdf (ProbabilityTheory.cdf μD) u) ≠ 0 :=
    hγx_eq ▸ (hρD.pos hγx_mem).ne'
  have hFD_inv : ∀ᶠ v in 𝓝 u,
      ProbabilityTheory.cdf μD (ProbabilityTheory.genInvCdf (ProbabilityTheory.cdf μD) v) = v := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
    exact (ProbabilityTheory.isCdf_cdf μD).apply_genInvCdf hρD.continuous_cdf hv.1 hv.2
  have hq_deriv : HasDerivAt (ProbabilityTheory.genInvCdf (ProbabilityTheory.cdf μD))
      (ρD (cdfConjugacy a b aD bD ρ ρD x))⁻¹ u := by
    rw [hγx_eq]; exact HasDerivAt.of_local_left_inverse hq_contAt hFD_deriv hρD_ne hFD_inv
  rw [div_eq_inv_mul]
  refine (hq_deriv.comp x (hρ.hasDerivAt_cdf hx hcont)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
  exact cdfConjugacy_of_mem_Ioo ρ ρD hz

end CdfConjugacy

/-! ### Measure transport under cumulative-distribution conjugacy -/

section MeasureTransport

variable {a b aD bD : ℝ} {ρ ρD : ℝ → ℝ}

/-- Pushing `densityMeasure a b ρ` forward along `cdfConjugacy a b aD bD ρ ρD` yields
`densityMeasure aD bD ρD`. -/
theorem map_densityMeasure_cdfConjugacy (hρ : IsIntervalProbDensity a b ρ)
    (hρD : IsIntervalProbDensity aD bD ρD) :
    (densityMeasure a b ρ).map (cdfConjugacy a b aD bD ρ ρD) = densityMeasure aD bD ρD := by
  let μ := densityMeasure a b ρ
  let μD := densityMeasure aD bD ρD
  let γ := cdfConjugacy a b aD bD ρ ρD
  have := hρ.isProbabilityMeasure
  have := hρD.isProbabilityMeasure
  have hγ_meas : Measurable γ := (continuous_cdfConjugacy hρ hρD).measurable
  have : IsProbabilityMeasure (μ.map γ) :=
    ⟨by rw [Measure.map_apply hγ_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine Measure.eq_of_cdf (μ.map γ) μD ?_
  ext y
  rw [Measure.cdf_map μ γ hγ_meas.aemeasurable y]
  rcases lt_or_ge y aD with hy | hy
  · have hemp : γ ⁻¹' Set.Iic y = ∅ :=
      eq_empty_of_forall_notMem fun x (hx : γ x ≤ y) ↦
        not_lt_of_ge (cdfConjugacy_mem_Icc hρ hρD x).1 (hx.trans_lt hy)
    rw [hemp, measureReal_empty, hρD.cdf_eq_of_le_left hy.le]
  · rcases le_or_gt bD y with hy' | hy'
    · have huniv : γ ⁻¹' Set.Iic y = Set.univ :=
        eq_univ_of_forall fun x ↦ (cdfConjugacy_mem_Icc hρ hρD x).2.trans hy'
      rw [huniv, probReal_univ, hρD.cdf_eq_of_le_right hy']
    · have hy_mem : y ∈ Set.Icc aD bD := ⟨hy, hy'.le⟩
      let x := cdfConjugacy aD bD a b ρD ρ y
      have hx_mem : x ∈ Set.Icc a b := cdfConjugacy_mem_Icc hρD hρ y
      have hγx : γ x = y := cdfConjugacy_right_inv hρ hρD y hy_mem
      have hinter : γ ⁻¹' Set.Iic y ∩ Set.Icc a b = Set.Iic x ∩ Set.Icc a b := by
        ext z; simp only [mem_inter_iff, mem_preimage, mem_Iic]
        refine ⟨fun ⟨hz, hz_mem⟩ ↦ ⟨?_, hz_mem⟩, fun ⟨hz, hz_mem⟩ ↦ ⟨?_, hz_mem⟩⟩
        · rw [← hγx] at hz
          exact ((strictMonoOn_cdfConjugacy hρ hρD).le_iff_le hz_mem hx_mem).mp hz
        · rw [← hγx]; exact (strictMonoOn_cdfConjugacy hρ hρD).monotoneOn hz_mem hx_mem hz
      have hmeas_eq : μ (γ ⁻¹' Set.Iic y) = μ (Set.Iic x) := by
        simp only [μ, densityMeasure_def, withDensity_apply _ (hγ_meas measurableSet_Iic),
          withDensity_apply _ measurableSet_Iic,
          Measure.restrict_restrict (hγ_meas measurableSet_Iic),
          Measure.restrict_restrict measurableSet_Iic, hinter]
      rw [measureReal_def, hmeas_eq, ← measureReal_def, ← ProbabilityTheory.cdf_eq_real,
        ← cdf_cdfConjugacy hρD hρ y hy_mem]

/-- `cdfConjugacy a b aD bD ρ ρD` is measure-preserving from `densityMeasure a b ρ` to
`densityMeasure aD bD ρD`. -/
theorem measurePreserving_cdfConjugacy (hρ : IsIntervalProbDensity a b ρ)
    (hρD : IsIntervalProbDensity aD bD ρD) :
    MeasureTheory.MeasurePreserving (cdfConjugacy a b aD bD ρ ρD)
      (densityMeasure a b ρ) (densityMeasure aD bD ρD) :=
  ⟨(continuous_cdfConjugacy hρ hρD).measurable, map_densityMeasure_cdfConjugacy hρ hρD⟩

end MeasureTransport

/-! ### Doob effective map, trajectory conjugacy, invariant measure, and ergodicity -/

section DoobEffectiveMap

/-- The Doob effective map $f^D(y) = \gamma(f(\gamma^{-1}(y)))$ conjugate to `f : ℝ → ℝ` via the
cumulative-distribution conjugacy between `(a, b, ρ)` and `(aD, bD, ρD)`. -/
noncomputable def doobEffectiveMap (f : ℝ → ℝ) (a b aD bD : ℝ) (ρ ρD : ℝ → ℝ) (y : ℝ) : ℝ :=
  cdfConjugacy a b aD bD ρ ρD (f (cdfConjugacy aD bD a b ρD ρ y))

theorem doobEffectiveMap_def (f : ℝ → ℝ) (a b aD bD : ℝ) (ρ ρD : ℝ → ℝ) :
    doobEffectiveMap f a b aD bD ρ ρD =
      fun y ↦ cdfConjugacy a b aD bD ρ ρD (f (cdfConjugacy aD bD a b ρD ρ y)) := (rfl)

theorem doobEffectiveMap_apply (f : ℝ → ℝ) (a b aD bD : ℝ) (ρ ρD : ℝ → ℝ) (y : ℝ) :
    doobEffectiveMap f a b aD bD ρ ρD y =
      cdfConjugacy a b aD bD ρ ρD (f (cdfConjugacy aD bD a b ρD ρ y)) := (rfl)

variable {f : ℝ → ℝ} {a b aD bD : ℝ} {ρ ρD : ℝ → ℝ}

/-- `doobEffectiveMap` maps `[aD, bD]` into `[aD, bD]`. -/
theorem mapsTo_doobEffectiveMap (f : ℝ → ℝ) (hρ : IsIntervalProbDensity a b ρ)
    (hρD : IsIntervalProbDensity aD bD ρD) :
    Set.MapsTo (doobEffectiveMap f a b aD bD ρ ρD) (Set.Icc aD bD) (Set.Icc aD bD) :=
  fun _ _ ↦ cdfConjugacy_mem_Icc hρ hρD _

/-- Semiconjugacy identity $f^D(\gamma(x)) = \gamma(f(x))$ for every `x ∈ Set.Icc a b`, expressing
commutativity of the coordinate-change diagram. -/
theorem doobEffectiveMap_comp_cdfConjugacy (f : ℝ → ℝ) (hρ : IsIntervalProbDensity a b ρ)
    (hρD : IsIntervalProbDensity aD bD ρD) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    doobEffectiveMap f a b aD bD ρ ρD (cdfConjugacy a b aD bD ρ ρD x) =
      cdfConjugacy a b aD bD ρ ρD (f x) := by
  rw [doobEffectiveMap_apply, cdfConjugacy_left_inv hρ hρD x hx]

/-- Topological conjugacy between the restricted interval map on `[a, b]` and the restricted Doob
effective map on `[aD, bD]` via `cdfConjugacyHomeomorph`. -/
theorem semiconj_cdfConjugacyHomeomorph (hρ : IsIntervalProbDensity a b ρ)
    (hρD : IsIntervalProbDensity aD bD ρD) (hf : Set.MapsTo f (Set.Icc a b) (Set.Icc a b)) :
    Function.Semiconj (cdfConjugacyHomeomorph hρ hρD)
      (hf.restrict f _ _) ((mapsTo_doobEffectiveMap f hρ hρD).restrict _ _ _) := fun x ↦
  Subtype.ext (doobEffectiveMap_comp_cdfConjugacy f hρ hρD x.2).symm

/-- Inverse conjugacy identity $\gamma^{-1}(f^D(\gamma(x))) = f(x)$ whenever `x ∈ Set.Icc a b` and
`f x ∈ Set.Icc a b`. -/
theorem cdfConjugacy_inv_doobEffectiveMap_comp (f : ℝ → ℝ) (hρ : IsIntervalProbDensity a b ρ)
    (hρD : IsIntervalProbDensity aD bD ρD) {x : ℝ} (hx : x ∈ Set.Icc a b)
    (hfx : f x ∈ Set.Icc a b) :
    cdfConjugacy aD bD a b ρD ρ
      (doobEffectiveMap f a b aD bD ρ ρD (cdfConjugacy a b aD bD ρ ρD x)) = f x := by
  rw [doobEffectiveMap_comp_cdfConjugacy f hρ hρD hx, cdfConjugacy_left_inv hρ hρD (f x) hfx]

/-- Trajectory conjugacy $(f^D)^n(\gamma(x)) = \gamma(f^n(x))$ for all `n : ℕ` and
`x ∈ Set.Icc a b` when `f` maps `[a, b]` into `[a, b]`. -/
theorem iterate_doobEffectiveMap_apply (hρ : IsIntervalProbDensity a b ρ)
    (hρD : IsIntervalProbDensity aD bD ρD) (hf : Set.MapsTo f (Set.Icc a b) (Set.Icc a b))
    (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    (doobEffectiveMap f a b aD bD ρ ρD)^[n] (cdfConjugacy a b aD bD ρ ρD x) =
      cdfConjugacy a b aD bD ρ ρD (f^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih,
      doobEffectiveMap_comp_cdfConjugacy f hρ hρD (hf.iterate n hx),
      Function.iterate_succ_apply']

/-- Invariant-measure preservation: if `f` preserves `densityMeasure a b ρ`, then
`doobEffectiveMap f a b aD bD ρ ρD` preserves `densityMeasure aD bD ρD`. -/
theorem measurePreserving_doobEffectiveMap (hρ : IsIntervalProbDensity a b ρ)
    (hρD : IsIntervalProbDensity aD bD ρD)
    (hf : MeasureTheory.MeasurePreserving f (densityMeasure a b ρ) (densityMeasure a b ρ)) :
    MeasureTheory.MeasurePreserving (doobEffectiveMap f a b aD bD ρ ρD)
      (densityMeasure aD bD ρD) (densityMeasure aD bD ρD) := by
  rw [doobEffectiveMap_def]
  exact (measurePreserving_cdfConjugacy hρ hρD).comp
    (hf.comp (measurePreserving_cdfConjugacy hρD hρ))

private lemma ergodic_doobEffectiveMap_of_ergodic (hρ : IsIntervalProbDensity a b ρ)
    (hρD : IsIntervalProbDensity aD bD ρD) (hf : Ergodic f (densityMeasure a b ρ)) :
    Ergodic (doobEffectiveMap f a b aD bD ρ ρD) (densityMeasure aD bD ρD) := by
  let μ := densityMeasure a b ρ
  let μD := densityMeasure aD bD ρD
  let γ := cdfConjugacy a b aD bD ρ ρD
  have hγ_mp : MeasureTheory.MeasurePreserving γ μ μD := measurePreserving_cdfConjugacy hρ hρD
  refine Ergodic.of_preimage_eq
    (measurePreserving_doobEffectiveMap hρ hρD hf.toMeasurePreserving) fun s hs hsinv ↦ ?_
  have hae_inv : f ⁻¹' (γ ⁻¹' s) =ᵐ[μ] γ ⁻¹' s := by
    filter_upwards [ae_mem_Icc_densityMeasure a b ρ] with x hx
    change cdfConjugacy a b aD bD ρ ρD (f x) ∈ s ↔ γ x ∈ s
    rw [← doobEffectiveMap_comp_cdfConjugacy f hρ hρD hx]
    exact Set.ext_iff.mp hsinv (γ x)
  exact (hγ_mp.aeconst_preimage hs.nullMeasurableSet).mp
    (hf.aeconst_set (hγ_mp.measurable hs).nullMeasurableSet hae_inv)

/-- Ergodicity equivalence: for a measurable map `f` mapping `[a, b]` into `[a, b]`,
`doobEffectiveMap f a b aD bD ρ ρD` is ergodic with respect to `densityMeasure aD bD ρD` if and
only if `f` is ergodic with respect to `densityMeasure a b ρ`. -/
theorem ergodic_doobEffectiveMap_iff (hρ : IsIntervalProbDensity a b ρ)
    (hρD : IsIntervalProbDensity aD bD ρD) (hf_maps : Set.MapsTo f (Set.Icc a b) (Set.Icc a b))
    (hf_meas : Measurable f) :
    Ergodic (doobEffectiveMap f a b aD bD ρ ρD) (densityMeasure aD bD ρD) ↔
      Ergodic f (densityMeasure a b ρ) := by
  refine ⟨fun hfD ↦ ?_, ergodic_doobEffectiveMap_of_ergodic hρ hρD⟩
  let μ := densityMeasure a b ρ
  let f_rec := doobEffectiveMap (doobEffectiveMap f a b aD bD ρ ρD) aD bD a b ρD ρ
  have hf_rec_erg : Ergodic f_rec μ := ergodic_doobEffectiveMap_of_ergodic hρD hρ hfD
  have hae_eq : f_rec =ᵐ[μ] f := by
    filter_upwards [ae_mem_Icc_densityMeasure a b ρ] with x hx
    exact cdfConjugacy_inv_doobEffectiveMap_comp f hρ hρD hx (hf_maps hx)
  refine Ergodic.of_preimage_eq
    (hf_rec_erg.toMeasurePreserving.congr hf_meas hae_eq) fun s hs hsinv ↦ ?_
  refine hf_rec_erg.aeconst_set hs.nullMeasurableSet ?_
  filter_upwards [hae_eq] with x hx
  simp only [mem_preimage, hx]
  exact Set.ext_iff.mp hsinv x

end DoobEffectiveMap

/-! ### Periodic-orbit and stability-multiplier invariance -/

section PeriodicOrbitsAndStability

variable {f : ℝ → ℝ} {a b aD bD : ℝ} {ρ ρD : ℝ → ℝ}

/-- Fixed-point preservation: for `x ∈ Set.Icc a b` with `f x ∈ Set.Icc a b`, `γ(x)` is a fixed
point of `doobEffectiveMap f a b aD bD ρ ρD` if and only if `x` is a fixed point of `f`. -/
theorem isFixedPt_doobEffectiveMap_iff (hρ : IsIntervalProbDensity a b ρ)
    (hρD : IsIntervalProbDensity aD bD ρD) {x : ℝ} (hx : x ∈ Set.Icc a b)
    (hfx : f x ∈ Set.Icc a b) :
    Function.IsFixedPt (doobEffectiveMap f a b aD bD ρ ρD) (cdfConjugacy a b aD bD ρ ρD x) ↔
      Function.IsFixedPt f x := by
  simp only [Function.IsFixedPt, doobEffectiveMap_comp_cdfConjugacy f hρ hρD hx]
  exact (bijOn_cdfConjugacy hρ hρD).injOn.eq_iff hfx hx

/-- Periodic-point preservation: when `f` maps `[a, b]` into `[a, b]`, `γ(x)` is a period-`n` point
of `doobEffectiveMap f a b aD bD ρ ρD` if and only if `x` is a period-`n` point of `f`. -/
theorem isPeriodicPt_doobEffectiveMap_iff (hρ : IsIntervalProbDensity a b ρ)
    (hρD : IsIntervalProbDensity aD bD ρD) (hf : Set.MapsTo f (Set.Icc a b) (Set.Icc a b))
    (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    Function.IsPeriodicPt (doobEffectiveMap f a b aD bD ρ ρD) n
        (cdfConjugacy a b aD bD ρ ρD x) ↔
      Function.IsPeriodicPt f n x := by
  simp only [Function.IsPeriodicPt, Function.IsFixedPt,
    iterate_doobEffectiveMap_apply hρ hρD hf n hx]
  exact (bijOn_cdfConjugacy hρ hρD).injOn.eq_iff (hf.iterate n hx) hx

/-- Minimal-period preservation under `cdfConjugacy` when `f` maps `[a, b]` into `[a, b]`. -/
theorem minimalPeriod_doobEffectiveMap (hρ : IsIntervalProbDensity a b ρ)
    (hρD : IsIntervalProbDensity aD bD ρD) (hf : Set.MapsTo f (Set.Icc a b) (Set.Icc a b))
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    Function.minimalPeriod (doobEffectiveMap f a b aD bD ρ ρD)
        (cdfConjugacy a b aD bD ρ ρD x) =
      Function.minimalPeriod f x :=
  Function.minimalPeriod_eq_minimalPeriod_iff.mpr fun n ↦
    isPeriodicPt_doobEffectiveMap_iff hρ hρD hf n hx

/-- Stability-multiplier invariance at an interior fixed point: if `x₀ ∈ Set.Ioo a b` satisfies
`f x₀ = x₀`, `HasDerivAt f f' x₀`, and `HasDerivAt γ γ' x₀` with `γ' ≠ 0`, then
`doobEffectiveMap f a b aD bD ρ ρD` has derivative `f'` at `γ(x₀)`. -/
theorem hasDerivAt_doobEffectiveMap_of_isFixedPt (hρ : IsIntervalProbDensity a b ρ)
    (hρD : IsIntervalProbDensity aD bD ρD) {x₀ f' γ' : ℝ} (hx₀ : x₀ ∈ Set.Ioo a b)
    (hfix : f x₀ = x₀) (hf' : HasDerivAt f f' x₀)
    (hγ : HasDerivAt (cdfConjugacy a b aD bD ρ ρD) γ' x₀) (hγ' : γ' ≠ 0) :
    HasDerivAt (doobEffectiveMap f a b aD bD ρ ρD) f'
      (cdfConjugacy a b aD bD ρ ρD x₀) := by
  let γ := cdfConjugacy a b aD bD ρ ρD
  let γ_inv := cdfConjugacy aD bD a b ρD ρ
  let y₀ := γ x₀
  have hy₀ : y₀ ∈ Set.Ioo aD bD := cdfConjugacy_mem_Ioo hρ hρD hx₀
  have hinv_y₀ : γ_inv y₀ = x₀ := cdfConjugacy_left_inv hρ hρD x₀ ⟨hx₀.1.le, hx₀.2.le⟩
  have hright_inv : ∀ᶠ y in 𝓝 y₀, γ (γ_inv y) = y := by
    filter_upwards [Icc_mem_nhds hy₀.1 hy₀.2] with y hy
    exact cdfConjugacy_right_inv hρ hρD y hy
  have hγ_inv_deriv : HasDerivAt γ_inv γ'⁻¹ y₀ :=
    HasDerivAt.of_local_left_inverse (continuous_cdfConjugacy hρD hρ).continuousAt
      (hinv_y₀.symm ▸ hγ) hγ' hright_inv
  have hγ_at_fx₀ : HasDerivAt γ γ' (f (γ_inv y₀)) := by rw [hinv_y₀, hfix]; exact hγ
  have hcomp : HasDerivAt (fun y ↦ γ (f (γ_inv y))) ((γ' * f') * γ'⁻¹) y₀ :=
    (hγ_at_fx₀.comp (γ_inv y₀) (hinv_y₀.symm ▸ hf')).comp y₀ hγ_inv_deriv
  have hmul : (γ' * f') * γ'⁻¹ = f' := by rw [mul_right_comm, mul_inv_cancel₀ hγ', one_mul]
  rw [doobEffectiveMap_def]; rwa [hmul] at hcomp

/-- Stability-multiplier invariance along a periodic orbit: if `x₀ ∈ Set.Ioo a b` satisfies
`(f^[n]) x₀ = x₀`, `f` maps `[a, b]` into `[a, b]`, `HasDerivAt (f^[n]) d x₀`, and
`HasDerivAt γ γ' x₀` with `γ' ≠ 0`, then `(doobEffectiveMap f a b aD bD ρ ρD)^[n]` has derivative
`d` at `γ(x₀)`. -/
theorem hasDerivAt_iterate_doobEffectiveMap_of_isPeriodicPt (hρ : IsIntervalProbDensity a b ρ)
    (hρD : IsIntervalProbDensity aD bD ρD) {n : ℕ} {x₀ d γ' : ℝ} (hx₀ : x₀ ∈ Set.Ioo a b)
    (hper : f^[n] x₀ = x₀) (hf : Set.MapsTo f (Set.Icc a b) (Set.Icc a b))
    (hd : HasDerivAt (f^[n]) d x₀)
    (hγ : HasDerivAt (cdfConjugacy a b aD bD ρ ρD) γ' x₀) (hγ' : γ' ≠ 0) :
    HasDerivAt ((doobEffectiveMap f a b aD bD ρ ρD)^[n]) d
      (cdfConjugacy a b aD bD ρ ρD x₀) := by
  have hy₀ : cdfConjugacy a b aD bD ρ ρD x₀ ∈ Set.Ioo aD bD := cdfConjugacy_mem_Ioo hρ hρD hx₀
  refine (hasDerivAt_doobEffectiveMap_of_isFixedPt hρ hρD hx₀ hper hd hγ hγ').congr_of_eventuallyEq
    ?_
  filter_upwards [Icc_mem_nhds hy₀.1 hy₀.2] with y hy
  let x := cdfConjugacy aD bD a b ρD ρ y
  have hx : x ∈ Set.Icc a b := cdfConjugacy_mem_Icc hρD hρ y
  rw [← cdfConjugacy_right_inv hρ hρD y hy, iterate_doobEffectiveMap_apply hρ hρD hf n hx,
    doobEffectiveMap_comp_cdfConjugacy (f^[n]) hρ hρD hx]

end PeriodicOrbitsAndStability

end Papers.arxiv_2304_13754
