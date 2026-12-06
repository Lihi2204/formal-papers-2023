module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Liflyand, A. Mirotin, "Algebras of
   Hausdorff Operators on the Real Line", arXiv:2306.14000, https://arxiv.org/abs/2306.14000,
   DOI: https://doi.org/10.1007/s10958-023-06275-7. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14000.SemigroupScale

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Generalized Hausdorff Operator Algebra for Semigroup Scales

This module proves that Lemma 2.1, Theorem 2.2, and Corollary 2.3 of E. Liflyand and A. Mirotin,
*On Algebras of Hausdorff Operators on the Real Line* (`main.tex`, `arXiv:2306.14000v1`), extend
verbatim to every scaling function `a : ℝ → ℝ` satisfying `IsSemigroupScale a` (covering both
$a(0^+) = +\infty$ and bounded-at-$0^+$ scales with $0 < a(0^+) \le 1$, such as $a(u) = e^{-u}$),
constructing the non-unital commutative algebra `hausdorffSemigroupSubalgebra a hs` and the
injective isometric algebra homomorphism `hausdorffSemigroupSymbol a hs`.

It also develops the explicit non-degenerate witness `expNegTestOp` for `expNegScale`
($a(u) = e^{-u}$ on $(0, \infty)$), showing that its positive Mellin symbol is
$(1 - is)^{-1}$ while its negative symbol is $0$.

## Main declarations

* `logRange`, `logScaleMeasure_ac_volume_semigroup`, `volume_restrict_logRange_ac_logScaleMeasure`,
  `pushforwardKernelPosSemigroup`, `pushforwardKernelNegSemigroup`, `pullbackKernelSemigroup`:
  Radon--Nikodym logarithmic pushforward and pullback between `HasHausdorffWeight K a` and
  `l1SupportedSubalgebra (logRange a)`.
* `hausdorffSemigroupSubalgebra`, `hausdorffSemigroupSymbol`, `isometry_hausdorffSemigroupSymbol`,
  `hausdorffSemigroupSubalgebra_no_left_identity`,
  `one_notMem_hausdorffAlgebraSet_of_isSemigroupScale`,
  `not_isClosed_hausdorffAlgebraSet_of_isSemigroupScale`,
  `not_completeSpace_hausdorffSemigroupSubalgebra`:
  Lemma 2.1, Theorem 2.2, and Corollary 2.3 under `IsSemigroupScale a`.
* `expNegTestKernel`, `expNegTestOp`, `truePhiPos_expNegTestKernel`, `truePhiNeg_expNegTestKernel`,
  `expNegTestOp_ne_zero`: non-degenerate witness in `hausdorffSemigroupSubalgebra expNegScale`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set TopologicalSpace Topology
open scoped BoundedContinuousFunction ENNReal Matrix Matrix.Norms.L2Operator ZeroAtInfty

namespace Papers.arxiv_2306_14000

/-! ### Logarithmic Range and Radon--Nikodym Pushforward for `IsSemigroupScale` -/

section SemigroupLogPushforward

/-- Logarithmic image `Real.log '' (a '' (0, ∞))` of the positive half-line under `a`. -/
def logRange (a : ℝ → ℝ) : Set ℝ :=
  Real.log '' (a '' Set.Ioi (0 : ℝ))

/-- `logRange a` is either all of `ℝ` (when `a(0⁺) = +∞`) or an open left half-line `(-∞, c)`
with `c ≤ 0` (when `0 < a(0⁺) ≤ 1`). -/
theorem logRange_eq (a : ℝ → ℝ) (ha : IsSemigroupScale a) :
    logRange a = Set.univ ∨ ∃ c : ℝ, c ≤ 0 ∧ logRange a = Set.Iio c := by
  rcases ha.image_Ioi_eq with h | ⟨L, hL_pos, hL_le, h⟩
  · left
    ext t
    constructor
    · intro _; trivial
    · intro _
      refine ⟨Real.exp t, ?_, Real.log_exp t⟩
      rw [h]
      exact Real.exp_pos t
  · right
    refine ⟨Real.log L, Real.log_nonpos hL_pos.le hL_le, ?_⟩
    ext t
    rw [logRange, h]
    constructor
    · rintro ⟨y, ⟨hy0, hyL⟩, rfl⟩
      exact (Real.log_lt_log hy0 hyL)
    · intro ht
      refine ⟨Real.exp t, ⟨Real.exp_pos t, ?_⟩, Real.log_exp t⟩
      exact (Real.lt_log_iff_exp_lt hL_pos).1 ht

/-- `logRange a` is open in `ℝ`. -/
theorem isOpen_logRange {a : ℝ → ℝ} (ha : IsSemigroupScale a) : IsOpen (logRange a) := by
  rcases logRange_eq a ha with h | ⟨c, _, h⟩ <;> rw [h]
  · exact isOpen_univ
  · exact isOpen_Iio

/-- `logRange a` is Borel measurable. -/
theorem measurableSet_logRange {a : ℝ → ℝ} (ha : IsSemigroupScale a) :
    MeasurableSet (logRange a) :=
  (isOpen_logRange ha).measurableSet

/-- `logRange a` is closed under addition (an additive semigroup). -/
theorem logRange_add_mem {a : ℝ → ℝ} (ha : IsSemigroupScale a) {x y : ℝ}
    (hx : x ∈ logRange a) (hy : y ∈ logRange a) : x + y ∈ logRange a := by
  rcases logRange_eq a ha with h | ⟨c, hc, h⟩ <;> rw [h] at hx hy ⊢
  · trivial
  · change x < c at hx
    change y < c at hy
    change x + y < c
    linarith

/-- `logRange a` always contains some open left half-line `(-∞, c)`. -/
theorem exists_Iio_subset_logRange (a : ℝ → ℝ) (ha : IsSemigroupScale a) :
    ∃ c : ℝ, Set.Iio c ⊆ logRange a := by
  rcases logRange_eq a ha with h | ⟨c, _, h⟩ <;> rw [h]
  · exact ⟨0, Set.subset_univ _⟩
  · exact ⟨c, Subset.rfl⟩

/-- `logRange a` contains `log (a u)` for every `u > 0`. -/
theorem logScaleMap_mem_logRange {a : ℝ → ℝ} {u : ℝ} (hu : 0 < u) :
    logScaleMap a u ∈ logRange a := by
  rw [logScaleMap_def]
  exact ⟨a u, ⟨u, hu, rfl⟩, rfl⟩

/-- Exponential inverse of `logScaleMap a` for a semigroup scaling function `a`. -/
def expScaleInvSemigroup (a : ℝ → ℝ) (ha : IsSemigroupScale a) (t : ℝ) : ℝ :=
  scaleInvSemigroup a ha (Real.exp t)

theorem expScaleInvSemigroup_def (a : ℝ → ℝ) (_ha : IsSemigroupScale a) (t : ℝ) :
    expScaleInvSemigroup a _ha t = scaleInvSemigroup a _ha (Real.exp t) := by
  rw [expScaleInvSemigroup]

theorem exp_mem_image_Ioi_of_mem_logRange {a : ℝ → ℝ} (ha : IsSemigroupScale a) {t : ℝ}
    (ht : t ∈ logRange a) : Real.exp t ∈ a '' Set.Ioi (0 : ℝ) := by
  rcases ht with ⟨y, hy, rfl⟩
  have hy_pos : 0 < y := ha.image_Ioi_subset_Ioi hy
  rwa [Real.exp_log hy_pos]

theorem expScaleInvSemigroup_pos {a : ℝ → ℝ} (ha : IsSemigroupScale a) {t : ℝ}
    (ht : t ∈ logRange a) : 0 < expScaleInvSemigroup a ha t :=
  scaleInvSemigroup_pos ha (exp_mem_image_Ioi_of_mem_logRange ha ht)

theorem a_expScaleInvSemigroup {a : ℝ → ℝ} (ha : IsSemigroupScale a) {t : ℝ}
    (ht : t ∈ logRange a) : a (expScaleInvSemigroup a ha t) = Real.exp t :=
  a_scaleInvSemigroup ha (exp_mem_image_Ioi_of_mem_logRange ha ht)

theorem logScaleMap_expScaleInvSemigroup {a : ℝ → ℝ} (ha : IsSemigroupScale a) {t : ℝ}
    (ht : t ∈ logRange a) : logScaleMap a (expScaleInvSemigroup a ha t) = t := by
  rw [logScaleMap_def, a_expScaleInvSemigroup ha ht, Real.log_exp]

theorem expScaleInvSemigroup_logScaleMap {a : ℝ → ℝ} (ha : IsSemigroupScale a) {u : ℝ}
    (hu : 0 < u) : expScaleInvSemigroup a ha (logScaleMap a u) = u := by
  rw [expScaleInvSemigroup_def, logScaleMap_def, Real.exp_log (ha.pos_of_pos hu),
    scaleInvSemigroup_a ha hu]

theorem measurable_logScaleMap_semigroup {a : ℝ → ℝ} (ha : IsSemigroupScale a) :
    Measurable (logScaleMap a) := by
  have h : logScaleMap a = Real.log ∘ a := by
    ext u
    rw [Function.comp_apply, logScaleMap_def]
  rw [h]
  exact Real.measurable_log.comp ha.measurable

theorem measurable_expScaleInvSemigroup {a : ℝ → ℝ} (ha : IsSemigroupScale a) :
    Measurable (expScaleInvSemigroup a ha) :=
  (measurable_scaleInvSemigroup ha).comp Real.continuous_exp.measurable

private theorem preimage_Ici_logScaleMap_of_mem {a : ℝ → ℝ} (ha : IsSemigroupScale a) {r : ℝ}
    (hr : r ∈ logRange a) :
    Set.Ioi (0 : ℝ) ∩ logScaleMap a ⁻¹' Set.Ici r =
      Set.Ioc 0 (expScaleInvSemigroup a ha r) := by
  ext u
  constructor
  · rintro ⟨hu, h1⟩
    have hau : 0 < a u := ha.pos_of_pos hu
    rw [Set.mem_preimage, Set.mem_Ici, logScaleMap_def] at h1
    have he1 : Real.exp r ≤ a u := (Real.le_log_iff_exp_le hau).1 h1
    rw [← a_expScaleInvSemigroup ha hr] at he1
    exact ⟨hu, not_lt.1 fun h ↦
      not_le.2 (ha.strictAntiOn (expScaleInvSemigroup_pos ha hr) hu h) he1⟩
  · rintro ⟨hu, h2⟩
    have ha2 : Real.exp r ≤ a u := by
      rw [← a_expScaleInvSemigroup ha hr]
      exact ha.strictAntiOn.antitoneOn hu (expScaleInvSemigroup_pos ha hr) h2
    refine ⟨hu, ?_⟩
    rw [Set.mem_preimage, Set.mem_Ici, logScaleMap_def]
    exact (Real.le_log_iff_exp_le (ha.pos_of_pos hu)).2 ha2

private theorem preimage_Ici_logScaleMap_of_notMem {a : ℝ → ℝ} (ha : IsSemigroupScale a) {r : ℝ}
    (hr : r ∉ logRange a) :
    Set.Ioi (0 : ℝ) ∩ logScaleMap a ⁻¹' Set.Ici r = ∅ := by
  rcases logRange_eq a ha with h | ⟨c, _, h⟩
  · exfalso; apply hr; rw [h]; trivial
  · rw [h, Set.mem_Iio, not_lt] at hr
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_preimage, Set.mem_Ici,
      Set.mem_empty_iff_false, iff_false, not_and, not_le]
    intro hu
    have hm : logScaleMap a u ∈ logRange a := logScaleMap_mem_logRange hu
    rw [h] at hm
    exact hm.trans_le hr

/-- `logScaleMeasure a` is σ-finite for every semigroup scaling function `a`. -/
theorem sigmaFinite_logScaleMeasure_semigroup {a : ℝ → ℝ} (ha : IsSemigroupScale a) :
    SigmaFinite (logScaleMeasure a) := by
  refine ⟨⟨⟨fun n : ℕ ↦ Set.Ici (-(n : ℝ)), fun _ ↦ Set.mem_univ _, fun n ↦ ?_, ?_⟩⟩⟩
  · rw [logScaleMeasure_def,
      Measure.map_apply (measurable_logScaleMap_semigroup ha) measurableSet_Ici,
      Measure.restrict_apply ((measurable_logScaleMap_semigroup ha) measurableSet_Ici),
      inter_comm]
    by_cases hn : (-(n : ℝ)) ∈ logRange a
    · rw [preimage_Ici_logScaleMap_of_mem ha hn]
      exact measure_Ioc_lt_top
    · rw [preimage_Ici_logScaleMap_of_notMem ha hn, measure_empty]
      exact ENNReal.zero_lt_top
  · ext t
    simp only [Set.mem_iUnion, Set.mem_Ici, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_ge (-t)
    exact ⟨n, by linarith⟩

private theorem map_log_restrict_Ioi_semigroup :
    Measure.map Real.log (volume.restrict (Set.Ioi (0 : ℝ))) =
      (volume : Measure ℝ).withDensity (fun t : ℝ ↦ ENNReal.ofReal (Real.exp t)) := by
  have hcov := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul
    (f := fun t : ℝ ↦ ENNReal.ofReal (Real.exp t)) measurableSet_Ioi
    (fun u hu ↦ (Real.hasDerivAt_log (ne_of_gt hu)).hasDerivWithinAt) Real.log_injOn_pos
  have himg : Real.log '' Set.Ioi (0 : ℝ) = Set.univ := by
    ext t
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨Real.exp t, Real.exp_pos t, Real.log_exp t⟩⟩
  have hw : (fun u : ℝ ↦ ENNReal.ofReal |u⁻¹| * ENNReal.ofReal (Real.exp (Real.log u))) =ᵐ[
      volume.restrict (Set.Ioi (0 : ℝ))] 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : 0 < u := hu
    simp only [Pi.one_apply, abs_of_pos (inv_pos.2 hu'), Real.exp_log hu',
      ← ENNReal.ofReal_mul (inv_nonneg.2 hu'.le), inv_mul_cancel₀ hu'.ne', ENNReal.ofReal_one]
  rwa [withDensity_congr_ae hw, withDensity_one, himg, Measure.restrict_univ] at hcov

private theorem map_log_restrict_image_Ioi_semigroup {a : ℝ → ℝ} (ha : IsSemigroupScale a) :
    Measure.map Real.log (volume.restrict (a '' Set.Ioi (0 : ℝ))) =
      (volume.restrict (logRange a)).withDensity (fun t : ℝ ↦ ENNReal.ofReal (Real.exp t)) := by
  have hcov := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul
    (f := fun t : ℝ ↦ ENNReal.ofReal (Real.exp t)) ha.isOpen_image_Ioi.measurableSet
    (fun u hu ↦ (Real.hasDerivAt_log (ne_of_gt (ha.image_Ioi_subset_Ioi hu))).hasDerivWithinAt)
    (Real.log_injOn_pos.mono ha.image_Ioi_subset_Ioi)
  have hw : (fun u : ℝ ↦ ENNReal.ofReal |u⁻¹| * ENNReal.ofReal (Real.exp (Real.log u))) =ᵐ[
      volume.restrict (a '' Set.Ioi (0 : ℝ))] 1 := by
    filter_upwards [ae_restrict_mem ha.isOpen_image_Ioi.measurableSet] with u hu
    have hu' : 0 < u := ha.image_Ioi_subset_Ioi hu
    simp only [Pi.one_apply, abs_of_pos (inv_pos.2 hu'), Real.exp_log hu',
      ← ENNReal.ofReal_mul (inv_nonneg.2 hu'.le), inv_mul_cancel₀ hu'.ne', ENNReal.ofReal_one]
  rwa [withDensity_congr_ae hw, withDensity_one] at hcov

/-- `logScaleMeasure a` is absolutely continuous with respect to Lebesgue measure on `ℝ`. -/
theorem logScaleMeasure_ac_volume_semigroup {a : ℝ → ℝ} (ha : IsSemigroupScale a) :
    logScaleMeasure a ≪ (volume : Measure ℝ) := by
  have hmap : logScaleMeasure a =
      (Measure.map a (volume.restrict (Set.Ioi 0))).map Real.log := by
    have heq : logScaleMap a = Real.log ∘ a := by
      ext u; rw [Function.comp_apply, logScaleMap_def]
    rw [logScaleMeasure_def, heq, Measure.map_map Real.measurable_log ha.measurable]
  rw [hmap]
  refine (ha.ac_map.map Real.measurable_log).trans ?_
  rw [map_log_restrict_Ioi_semigroup]
  exact withDensity_absolutelyContinuous _ _

/-- Lebesgue measure restricted to `logRange a` is absolutely continuous with respect to
`logScaleMeasure a`. -/
theorem volume_restrict_logRange_ac_logScaleMeasure {a : ℝ → ℝ} (ha : IsSemigroupScale a) :
    volume.restrict (logRange a) ≪ logScaleMeasure a := by
  have hmap : logScaleMeasure a =
      (Measure.map a (volume.restrict (Set.Ioi 0))).map Real.log := by
    have heq : logScaleMap a = Real.log ∘ a := by
      ext u; rw [Function.comp_apply, logScaleMap_def]
    rw [logScaleMeasure_def, heq, Measure.map_map Real.measurable_log ha.measurable]
  have hvol_wd : volume.restrict (logRange a) ≪
      (volume.restrict (logRange a)).withDensity (fun t : ℝ ↦ ENNReal.ofReal (Real.exp t)) :=
    withDensity_absolutelyContinuous' Real.continuous_exp.measurable.ennreal_ofReal.aemeasurable
      (.of_forall fun t ↦ (ENNReal.ofReal_pos.2 (Real.exp_pos t)).ne')
  rw [hmap]
  refine hvol_wd.trans ?_
  rw [← map_log_restrict_image_Ioi_semigroup ha]
  exact ha.ac_vol.map Real.measurable_log

private def logScaleWeightSemi (a : ℝ → ℝ) : ℝ → ℝ≥0∞ :=
  (logScaleMeasure a).rnDeriv (volume : Measure ℝ)

private def invLogScaleWeightSemi (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  Set.indicator {s : ℝ | 0 < logScaleWeightSemi a s ∧ logScaleWeightSemi a s < ∞}
    (fun s ↦ ((logScaleWeightSemi a s).toReal)⁻¹) t

private theorem measurable_logScaleWeightSemi (a : ℝ → ℝ) :
    Measurable (logScaleWeightSemi a) :=
  Measure.measurable_rnDeriv _ _

private theorem measurable_invLogScaleWeightSemi (a : ℝ → ℝ) :
    Measurable (invLogScaleWeightSemi a) := by
  have hm := measurable_logScaleWeightSemi a
  have hs : MeasurableSet {s : ℝ | 0 < logScaleWeightSemi a s ∧ logScaleWeightSemi a s < ∞} :=
    (measurableSet_lt measurable_const hm).inter (measurableSet_lt hm measurable_const)
  exact (hm.ennreal_toReal.inv).indicator hs

private theorem logScaleMeasure_compl_logRange_eq_zero {a : ℝ → ℝ} (ha : IsSemigroupScale a) :
    logScaleMeasure a (logRange a)ᶜ = 0 := by
  rw [logScaleMeasure_def,
    Measure.map_apply (measurable_logScaleMap_semigroup ha) (measurableSet_logRange ha).compl,
    Measure.restrict_apply
      ((measurable_logScaleMap_semigroup ha) (measurableSet_logRange ha).compl)]
  have hempty : logScaleMap a ⁻¹' (logRange a)ᶜ ∩ Set.Ioi (0 : ℝ) = ∅ := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_Ioi,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hnot hu
    exact hnot (logScaleMap_mem_logRange hu)
  rw [hempty, measure_empty]

private theorem ae_logScaleWeightSemi_zero_compl {a : ℝ → ℝ} (ha : IsSemigroupScale a) :
    ∀ᵐ t ∂volume.restrict (logRange a)ᶜ, logScaleWeightSemi a t = 0 := by
  have : SigmaFinite (logScaleMeasure a) := sigmaFinite_logScaleMeasure_semigroup ha
  have hlint : ∫⁻ t in (logRange a)ᶜ, logScaleWeightSemi a t ∂volume = 0 := by
    dsimp only [logScaleWeightSemi]
    rw [Measure.setLIntegral_rnDeriv' (logScaleMeasure_ac_volume_semigroup ha)
      (measurableSet_logRange ha).compl]
    exact logScaleMeasure_compl_logRange_eq_zero ha
  exact (lintegral_eq_zero_iff' (measurable_logScaleWeightSemi a).aemeasurable).1 hlint

private theorem ae_logScaleWeightSemi_pos_and_lt_top {a : ℝ → ℝ} (ha : IsSemigroupScale a) :
    ∀ᵐ t ∂volume.restrict (logRange a),
      0 < logScaleWeightSemi a t ∧ logScaleWeightSemi a t < ∞ := by
  have : SigmaFinite (logScaleMeasure a) := sigmaFinite_logScaleMeasure_semigroup ha
  have hlt : ∀ᵐ t ∂volume.restrict (logRange a), logScaleWeightSemi a t < ∞ :=
    ae_restrict_of_ae (Measure.rnDeriv_lt_top _ _)
  let S₀ : Set ℝ := {t : ℝ | t ∈ logRange a ∧ logScaleWeightSemi a t = 0}
  have hS₀_meas : MeasurableSet S₀ :=
    (measurableSet_logRange ha).inter (measurable_logScaleWeightSemi a (measurableSet_singleton 0))
  have hS₀_sub : S₀ ⊆ logRange a := fun _ ht ↦ ht.1
  have hS₀_null_map : logScaleMeasure a S₀ = 0 := by
    rw [← Measure.setLIntegral_rnDeriv' (logScaleMeasure_ac_volume_semigroup ha) hS₀_meas]
    change ∫⁻ t in S₀, logScaleWeightSemi a t ∂volume = 0
    have h0 : ∀ t ∈ S₀, logScaleWeightSemi a t = 0 := fun _ ht ↦ ht.2
    rw [setLIntegral_congr_fun hS₀_meas h0, lintegral_zero]
  have hS₀_null_vol : volume S₀ = 0 := by
    have h1 := (volume_restrict_logRange_ac_logScaleMeasure ha) hS₀_null_map
    rwa [Measure.restrict_apply' (measurableSet_logRange ha), Set.inter_eq_left.2 hS₀_sub] at h1
  have hpos : ∀ᵐ t ∂volume.restrict (logRange a), 0 < logScaleWeightSemi a t := by
    rw [ae_restrict_iff' (measurableSet_logRange ha), ae_iff]
    have heq : {t : ℝ | ¬(t ∈ logRange a → 0 < logScaleWeightSemi a t)} = S₀ := by
      ext t
      simp [S₀, pos_iff_ne_zero]
    rw [heq]
    exact hS₀_null_vol
  exact hpos.and hlt

private theorem ae_invLogScaleWeightSemi_mul {a : ℝ → ℝ} (ha : IsSemigroupScale a) :
    ∀ᵐ t ∂volume.restrict (logRange a),
      0 < (logScaleWeightSemi a t).toReal ∧
      invLogScaleWeightSemi a t = ((logScaleWeightSemi a t).toReal)⁻¹ ∧
      (logScaleWeightSemi a t).toReal * invLogScaleWeightSemi a t = 1 := by
  filter_upwards [ae_logScaleWeightSemi_pos_and_lt_top ha] with t ⟨ht0, htTop⟩
  have hpos : 0 < (logScaleWeightSemi a t).toReal := ENNReal.toReal_pos ht0.ne' htTop.ne
  have ht_mem : t ∈ {s : ℝ | 0 < logScaleWeightSemi a s ∧ logScaleWeightSemi a s < ∞} :=
    ⟨ht0, htTop⟩
  have hind : invLogScaleWeightSemi a t = ((logScaleWeightSemi a t).toReal)⁻¹ := by
    rw [invLogScaleWeightSemi, Set.indicator_of_mem ht_mem]
  exact ⟨hpos, hind, by rw [hind, mul_inv_cancel₀ hpos.ne']⟩

/-- Reflection invariance of `HasHausdorffWeight` for any semigroup scaling function `a`. -/
theorem HasHausdorffWeight.comp_neg_semigroup {K : ℝ → ℂ} {a : ℝ → ℝ}
    (hK : HasHausdorffWeight K a) (ha : IsSemigroupScale a) :
    HasHausdorffWeight (fun u : ℝ ↦ K (-u)) a := by
  rw [hasHausdorffWeight_def] at hK ⊢
  refine hK.comp_neg.congr ?_
  filter_upwards [ha.ae_odd] with u hu
  rw [hu, _root_.abs_neg]

private def pushforwardFunPosSemigroup (a : ℝ → ℝ) (ha : IsSemigroupScale a) (K : ℝ → ℂ)
    (t : ℝ) : ℂ :=
  (logScaleWeightSemi a t).toReal •
    (K (expScaleInvSemigroup a ha t) / ((Real.sqrt (Real.exp t) : ℝ) : ℂ))

private theorem integrable_pushforwardFunPosSemigroup {a : ℝ → ℝ} (ha : IsSemigroupScale a)
    {K : ℝ → ℂ} (hK : Measurable K) (hK_int : HasHausdorffWeight K a) :
    Integrable (pushforwardFunPosSemigroup a ha K) volume := by
  have : SigmaFinite (logScaleMeasure a) := sigmaFinite_logScaleMeasure_semigroup ha
  have hIoi : Integrable (fun u : ℝ ↦ K u / ((Real.sqrt |a u| : ℝ) : ℂ))
      (volume.restrict (Set.Ioi 0)) :=
    ((hasHausdorffWeight_def K a).1 hK_int).restrict
  let F : ℝ → ℂ := fun t ↦ K (expScaleInvSemigroup a ha t) / ((Real.sqrt (Real.exp t) : ℝ) : ℂ)
  have hF_meas : Measurable F := (hK.comp (measurable_expScaleInvSemigroup ha)).div
    (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp Real.continuous_exp.measurable))
  have hF_comp : (F ∘ logScaleMap a) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun u : ℝ ↦ K u / ((Real.sqrt |a u| : ℝ) : ℂ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hau : 0 < a u := ha.pos_of_pos hu
    dsimp only [F, Function.comp_apply]
    rw [expScaleInvSemigroup_logScaleMap ha hu, logScaleMap_def, Real.exp_log hau, abs_of_pos hau]
  have hF_int : Integrable F (logScaleMeasure a) := by
    rw [logScaleMeasure_def, integrable_map_measure hF_meas.aestronglyMeasurable
      (measurable_logScaleMap_semigroup ha).aemeasurable]
    exact hIoi.congr hF_comp.symm
  exact (integrable_rnDeriv_smul_iff (logScaleMeasure_ac_volume_semigroup ha)).2 hF_int

/-- Positive logarithmic Radon--Nikodym pushforward of `K` into `L1ConvStarAlgebra ℝ` for a
semigroup scaling function `a`. -/
def pushforwardKernelPosSemigroup (a : ℝ → ℝ) (ha : IsSemigroupScale a) (K : ℝ → ℂ)
    (hK : Measurable K) (hK_int : HasHausdorffWeight K a) : L1ConvStarAlgebra ℝ :=
  L1ConvStarAlgebra.ofIntegrable (pushforwardFunPosSemigroup a ha K)
    (integrable_pushforwardFunPosSemigroup ha hK hK_int)

/-- Negative logarithmic Radon--Nikodym pushforward of `K` into `L1ConvStarAlgebra ℝ` for a
semigroup scaling function `a`. -/
def pushforwardKernelNegSemigroup (a : ℝ → ℝ) (ha : IsSemigroupScale a) (K : ℝ → ℂ)
    (hK : Measurable K) (hK_int : HasHausdorffWeight K a) : L1ConvStarAlgebra ℝ :=
  pushforwardKernelPosSemigroup a ha (fun u ↦ K (-u)) (hK.comp measurable_neg)
    (hK_int.comp_neg_semigroup ha)

/-- `pushforwardKernelPosSemigroup` is supported almost everywhere on `logRange a`. -/
theorem isSupportedOn_pushforwardKernelPosSemigroup (a : ℝ → ℝ) (ha : IsSemigroupScale a)
    (K : ℝ → ℂ) (hK : Measurable K) (hK_int : HasHausdorffWeight K a) :
    IsSupportedOn (logRange a) (pushforwardKernelPosSemigroup a ha K hK hK_int) := by
  rw [isSupportedOn_def]
  have hcoe : ∀ᵐ t ∂volume.restrict (logRange a)ᶜ,
      ((pushforwardKernelPosSemigroup a ha K hK hK_int).ofConv : ℝ → ℂ) t =
        pushforwardFunPosSemigroup a ha K t :=
    ae_restrict_of_ae (L1ConvStarAlgebra.coeFn_ofIntegrable _ _)
  filter_upwards [hcoe, ae_logScaleWeightSemi_zero_compl ha] with t ht hw0
  rw [ht]
  dsimp only [pushforwardFunPosSemigroup]
  rw [hw0, ENNReal.toReal_zero, zero_smul]

/-- `pushforwardKernelNegSemigroup` is supported almost everywhere on `logRange a`. -/
theorem isSupportedOn_pushforwardKernelNegSemigroup (a : ℝ → ℝ) (ha : IsSemigroupScale a)
    (K : ℝ → ℂ) (hK : Measurable K) (hK_int : HasHausdorffWeight K a) :
    IsSupportedOn (logRange a) (pushforwardKernelNegSemigroup a ha K hK hK_int) :=
  isSupportedOn_pushforwardKernelPosSemigroup a ha (fun u ↦ K (-u)) (hK.comp measurable_neg)
    (hK_int.comp_neg_semigroup ha)

private theorem exp_neg_mul_I_logScaleMap_semigroup {a : ℝ → ℝ} (ha : IsSemigroupScale a)
    {u : ℝ} (hu : 0 < u) (s : ℝ) :
    Complex.exp (-(s * logScaleMap a u : ℂ) * Complex.I) =
      ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I) := by
  have hau : 0 < a u := ha.pos_of_pos hu
  have hau_c : (a u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hau.ne'
  rw [abs_of_pos hau, Complex.cpow_def_of_ne_zero hau_c, logScaleMap_def,
    ← Complex.ofReal_log hau.le]
  congr 1
  ring

/-- Angular Fourier transform of `pushforwardKernelPosSemigroup` equals the positive half-line
Mellin integral of `K(u) / |a(u)|^{1/2}` against `|a(u)|^{-is}`. -/
theorem fourierC₀Angle_pushforwardKernelPosSemigroup (a : ℝ → ℝ) (ha : IsSemigroupScale a)
    (K : ℝ → ℂ) (hK : Measurable K) (hK_int : HasHausdorffWeight K a) (s : ℝ) :
    fourierC₀Angle (pushforwardKernelPosSemigroup a ha K hK hK_int) s =
      ∫ u in Set.Ioi (0 : ℝ),
        (K u / ((Real.sqrt |a u| : ℝ) : ℂ)) * ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I) := by
  have : SigmaFinite (logScaleMeasure a) := sigmaFinite_logScaleMeasure_semigroup ha
  rw [pushforwardKernelPosSemigroup, fourierC₀Angle_ofIntegrable_apply]
  let F : ℝ → ℂ := fun t ↦ Complex.exp (-(s * t : ℂ) * Complex.I) *
    (K (expScaleInvSemigroup a ha t) / ((Real.sqrt (Real.exp t) : ℝ) : ℂ))
  have hF_meas : Measurable F := by
    have hm_exp : Measurable (fun t : ℝ ↦ Complex.exp (-(s * t : ℂ) * Complex.I)) :=
      (Complex.continuous_exp.comp
        (((continuous_const.mul Complex.continuous_ofReal).neg).mul continuous_const)).measurable
    have hm_K : Measurable (fun t : ℝ ↦ K (expScaleInvSemigroup a ha t)) :=
      hK.comp (measurable_expScaleInvSemigroup ha)
    have hm_sq : Measurable (fun t : ℝ ↦ ((Real.sqrt (Real.exp t) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        (Real.continuous_sqrt.measurable.comp Real.continuous_exp.measurable)
    exact hm_exp.mul (hm_K.div hm_sq)
  have hrewrite : (fun t : ℝ ↦ Complex.exp (-(s * t : ℂ) * Complex.I) *
      pushforwardFunPosSemigroup a ha K t) =
      fun t : ℝ ↦ ((logScaleMeasure a).rnDeriv (volume : Measure ℝ) t).toReal • F t := by
    ext t
    dsimp only [pushforwardFunPosSemigroup, F]
    rw [Algebra.mul_smul_comm]
    rfl
  rw [hrewrite, integral_rnDeriv_smul (logScaleMeasure_ac_volume_semigroup ha),
    logScaleMeasure_def, integral_map (measurable_logScaleMap_semigroup ha).aemeasurable
      hF_meas.aestronglyMeasurable]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hau : 0 < a u := ha.pos_of_pos hu
  dsimp only [F]
  rw [expScaleInvSemigroup_logScaleMap ha hu, logScaleMap_def, Real.exp_log hau, abs_of_pos hau,
    ← logScaleMap_def a u, exp_neg_mul_I_logScaleMap_semigroup ha hu s, abs_of_pos hau, mul_comm]

private theorem measurePreserving_neg_Iio_Ioi_semigroup :
    MeasurePreserving (MeasurableEquiv.neg ℝ) (volume.restrict (Set.Iio (0 : ℝ)))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  refine ⟨(MeasurableEquiv.neg ℝ).measurable, ?_⟩
  have hpre : (MeasurableEquiv.neg ℝ : ℝ → ℝ) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
    ext x
    simp
  have hcoe : (MeasurableEquiv.neg ℝ : ℝ → ℝ) = fun x : ℝ ↦ -x := rfl
  conv_rhs => rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
  rw [← hpre, Measure.restrict_map measurable_neg measurableSet_Ioi, hcoe]

/-- Angular Fourier transform of `pushforwardKernelNegSemigroup` equals the negative half-line
Mellin integral of `K(u) / |a(u)|^{1/2}` against `|a(u)|^{-is}`. -/
theorem fourierC₀Angle_pushforwardKernelNegSemigroup (a : ℝ → ℝ) (ha : IsSemigroupScale a)
    (K : ℝ → ℂ) (hK : Measurable K) (hK_int : HasHausdorffWeight K a) (s : ℝ) :
    fourierC₀Angle (pushforwardKernelNegSemigroup a ha K hK hK_int) s =
      ∫ u in Set.Iio (0 : ℝ),
        (K u / ((Real.sqrt |a u| : ℝ) : ℂ)) * ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I) := by
  rw [pushforwardKernelNegSemigroup, fourierC₀Angle_pushforwardKernelPosSemigroup]
  rw [← measurePreserving_neg_Iio_Ioi_semigroup.integral_comp'
    (g := fun u : ℝ ↦
      (K (-u) / ((Real.sqrt |a u| : ℝ) : ℂ)) * ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I))]
  refine setIntegral_congr_fun measurableSet_Iio fun u hu ↦ ?_
  have hne : u ≠ 0 := ne_of_lt hu
  simp only [MeasurableEquiv.neg_apply, neg_neg, ha.abs_neg hne]

/-! ### Semigroup Pullback Kernel and Mutual Inversion -/

private lemma ae_eq_of_restrict_compl {S : Set ℝ} (hS : MeasurableSet S) {f g : ℝ → ℂ}
    (h1 : f =ᵐ[volume.restrict S] g) (h2 : f =ᵐ[volume.restrict Sᶜ] g) :
    f =ᵐ[volume] g := by
  filter_upwards [(ae_restrict_iff' hS).1 h1, (ae_restrict_iff' hS.compl).1 h2] with t ht1 ht2
  by_cases ht : t ∈ S
  · exact ht1 ht
  · exact ht2 ht

private def halfPullbackSemi (a : ℝ → ℝ) (k : L1ConvStarAlgebra ℝ) (u : ℝ) : ℂ :=
  ((Real.sqrt (a u) : ℝ) : ℂ) *
    (invLogScaleWeightSemi a (logScaleMap a u) • (k.ofConv : ℝ → ℂ) (logScaleMap a u))

private theorem measurable_halfPullbackSemi {a : ℝ → ℝ} (ha : IsSemigroupScale a)
    (k : L1ConvStarAlgebra ℝ) : Measurable (halfPullbackSemi a k) := by
  have h1 : Measurable (fun u : ℝ ↦ ((Real.sqrt (a u) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp ha.measurable)
  have h2 : Measurable (fun u : ℝ ↦ invLogScaleWeightSemi a (logScaleMap a u)) :=
    (measurable_invLogScaleWeightSemi a).comp (measurable_logScaleMap_semigroup ha)
  have h3 : Measurable (fun u : ℝ ↦ (k.ofConv : ℝ → ℂ) (logScaleMap a u)) :=
    (Lp.stronglyMeasurable k.ofConv).measurable.comp (measurable_logScaleMap_semigroup ha)
  exact h1.mul (h2.smul h3)

/-- Pullback of a pair `(kPos, kNeg)` supported on `logRange a` to a generalized Hausdorff kernel
`K : ℝ → ℂ` satisfying `HasHausdorffWeight K a`. -/
def pullbackKernelSemigroup (a : ℝ → ℝ) (_ha : IsSemigroupScale a)
    (kPos kNeg : L1ConvStarAlgebra ℝ) (u : ℝ) : ℂ :=
  Set.indicator (Set.Ioi (0 : ℝ)) (halfPullbackSemi a kPos) u +
    Set.indicator (Set.Iio (0 : ℝ)) (fun v ↦ halfPullbackSemi a kNeg (-v)) u

private theorem pullbackKernelSemigroup_apply_pos (a : ℝ → ℝ) (ha : IsSemigroupScale a)
    (kPos kNeg : L1ConvStarAlgebra ℝ) {u : ℝ} (hu : 0 < u) :
    pullbackKernelSemigroup a ha kPos kNeg u = halfPullbackSemi a kPos u := by
  have hmem : u ∈ Set.Ioi (0 : ℝ) := hu
  have hnot : u ∉ Set.Iio (0 : ℝ) := not_lt.mpr hu.le
  rw [pullbackKernelSemigroup, Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot, add_zero]

private theorem pullbackKernelSemigroup_apply_neg (a : ℝ → ℝ) (ha : IsSemigroupScale a)
    (kPos kNeg : L1ConvStarAlgebra ℝ) {u : ℝ} (hu : u < 0) :
    pullbackKernelSemigroup a ha kPos kNeg u = halfPullbackSemi a kNeg (-u) := by
  have hmem : u ∈ Set.Iio (0 : ℝ) := hu
  have hnot : u ∉ Set.Ioi (0 : ℝ) := not_lt.mpr hu.le
  rw [pullbackKernelSemigroup, Set.indicator_of_notMem hnot, Set.indicator_of_mem hmem, zero_add]

/-- Borel measurability of `pullbackKernelSemigroup a ha kPos kNeg`. -/
theorem measurable_pullbackKernelSemigroup (a : ℝ → ℝ) (ha : IsSemigroupScale a)
    (kPos kNeg : L1ConvStarAlgebra ℝ) : Measurable (pullbackKernelSemigroup a ha kPos kNeg) :=
  ((measurable_halfPullbackSemi ha kPos).indicator measurableSet_Ioi).add
    (((measurable_halfPullbackSemi ha kNeg).comp measurable_neg).indicator measurableSet_Iio)

private theorem integrableOn_Ioi_halfPullbackSemi_div {a : ℝ → ℝ} (ha : IsSemigroupScale a)
    (k : L1ConvStarAlgebra ℝ) :
    IntegrableOn (fun u : ℝ ↦ halfPullbackSemi a k u / ((Real.sqrt |a u| : ℝ) : ℂ))
      (Set.Ioi 0) volume := by
  have : SigmaFinite (logScaleMeasure a) := sigmaFinite_logScaleMeasure_semigroup ha
  let g : ℝ → ℂ := fun t ↦ invLogScaleWeightSemi a t • (k.ofConv : ℝ → ℂ) t
  have hg_meas : Measurable g :=
    (measurable_invLogScaleWeightSemi a).smul (Lp.stronglyMeasurable k.ofConv).measurable
  have hg_smul : (fun t : ℝ ↦ (logScaleWeightSemi a t).toReal • g t) =ᵐ[
      volume.restrict (logRange a)] (k.ofConv : ℝ → ℂ) := by
    filter_upwards [ae_invLogScaleWeightSemi_mul ha] with t ⟨_, _, hmul⟩
    dsimp only [g]
    rw [← smul_assoc, smul_eq_mul, hmul, one_smul]
  have hg_compl : (fun t : ℝ ↦ (logScaleWeightSemi a t).toReal • g t) =ᵐ[
      volume.restrict (logRange a)ᶜ] (0 : ℝ → ℂ) := by
    filter_upwards [ae_logScaleWeightSemi_zero_compl ha] with t hw0
    simp [hw0]
  have hg_int_vol : Integrable (fun t : ℝ ↦ (logScaleWeightSemi a t).toReal • g t) volume := by
    have hk_int : Integrable (fun t : ℝ ↦
        Set.indicator (logRange a) (k.ofConv : ℝ → ℂ) t) volume :=
      k.integrable_ofConv.indicator (measurableSet_logRange ha)
    refine hk_int.congr ?_
    refine ae_eq_of_restrict_compl (measurableSet_logRange ha) ?_ ?_
    · filter_upwards [hg_smul, ae_restrict_mem (measurableSet_logRange ha)] with t ht hmem
      rw [ht, Set.indicator_of_mem hmem]
    · filter_upwards [hg_compl, ae_restrict_mem (measurableSet_logRange ha).compl]
        with t ht hmem
      rw [ht, Pi.zero_apply, Set.indicator_of_notMem hmem]
  have hg_int_log : Integrable g (logScaleMeasure a) :=
    (integrable_rnDeriv_smul_iff (logScaleMeasure_ac_volume_semigroup ha)).1 hg_int_vol
  rw [logScaleMeasure_def, integrable_map_measure hg_meas.aestronglyMeasurable
    (measurable_logScaleMap_semigroup ha).aemeasurable] at hg_int_log
  refine hg_int_log.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hau : 0 < a u := ha.pos_of_pos hu
  have hsq : ((Real.sqrt (a u) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hau).ne'
  dsimp only [g, Function.comp_apply, halfPullbackSemi]
  rw [abs_of_pos hau, mul_div_cancel_left₀ _ hsq]

private lemma univ_ae_eq_Ioi_union_Iio_semigroup :
    (Set.univ : Set ℝ) =ᵐ[volume] Set.Ioi (0 : ℝ) ∪ Set.Iio (0 : ℝ) := by
  have h0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    simp only [ae_iff, ne_eq, not_not, Set.ofPred_eq_eq_singleton, Real.volume_singleton]
  filter_upwards [h0] with x hx
  simp only [Set.mem_univ, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, true_iff]
  exact (lt_or_gt_of_ne hx).symm

/-- `pullbackKernelSemigroup a ha kPos kNeg` satisfies `HasHausdorffWeight _ a`. -/
theorem hasHausdorffWeight_pullbackKernelSemigroup (a : ℝ → ℝ) (ha : IsSemigroupScale a)
    (kPos kNeg : L1ConvStarAlgebra ℝ) :
    HasHausdorffWeight (pullbackKernelSemigroup a ha kPos kNeg) a := by
  rw [hasHausdorffWeight_def]
  have hpos : IntegrableOn
      (fun u : ℝ ↦ pullbackKernelSemigroup a ha kPos kNeg u / ((Real.sqrt |a u| : ℝ) : ℂ))
      (Set.Ioi 0) volume := by
    refine (integrableOn_Ioi_halfPullbackSemi_div ha kPos).congr_fun (fun u hu ↦ ?_)
      measurableSet_Ioi
    dsimp only
    rw [pullbackKernelSemigroup_apply_pos a ha kPos kNeg hu]
  have hneg_Ioi : IntegrableOn
      (fun v : ℝ ↦ pullbackKernelSemigroup a ha kPos kNeg (-v) / ((Real.sqrt |a v| : ℝ) : ℂ))
      (Set.Ioi 0) volume := by
    refine (integrableOn_Ioi_halfPullbackSemi_div ha kNeg).congr_fun (fun v hv ↦ ?_)
      measurableSet_Ioi
    dsimp only
    rw [pullbackKernelSemigroup_apply_neg a ha kPos kNeg (neg_lt_zero.2 hv), neg_neg]
  have hneg : IntegrableOn
      (fun u : ℝ ↦ pullbackKernelSemigroup a ha kPos kNeg u / ((Real.sqrt |a u| : ℝ) : ℂ))
      (Set.Iio 0) volume := by
    have hcomp := (measurePreserving_neg_Iio_Ioi_semigroup.integrable_comp_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding).2 hneg_Ioi
    refine hcomp.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with u hu
    change pullbackKernelSemigroup a ha kPos kNeg (- -u) / ((Real.sqrt |a (-u)| : ℝ) : ℂ) = _
    rw [neg_neg, ha.abs_neg (ne_of_lt hu)]
  have hunion : IntegrableOn
      (fun u : ℝ ↦ pullbackKernelSemigroup a ha kPos kNeg u / ((Real.sqrt |a u| : ℝ) : ℂ))
      (Set.Ioi 0 ∪ Set.Iio 0) volume :=
    hpos.union hneg
  rw [← integrableOn_univ]
  exact hunion.congr_set_ae univ_ae_eq_Ioi_union_Iio_semigroup

/-- Right-inverse property on `(0, ∞)` when `kPos` is supported on `logRange a`. -/
theorem pushforwardKernelPosSemigroup_pullbackKernelSemigroup (a : ℝ → ℝ)
    (ha : IsSemigroupScale a) {kPos kNeg : L1ConvStarAlgebra ℝ}
    (hkPos : IsSupportedOn (logRange a) kPos) :
    pushforwardKernelPosSemigroup a ha (pullbackKernelSemigroup a ha kPos kNeg)
      (measurable_pullbackKernelSemigroup a ha kPos kNeg)
      (hasHausdorffWeight_pullbackKernelSemigroup a ha kPos kNeg) = kPos := by
  ext1
  refine Lp.ext ?_
  refine (L1ConvStarAlgebra.coeFn_ofIntegrable _ _).trans ?_
  refine ae_eq_of_restrict_compl (measurableSet_logRange ha) ?_ ?_
  · filter_upwards [ae_invLogScaleWeightSemi_mul ha,
      ae_restrict_mem (measurableSet_logRange ha)] with t ⟨_, _, hmul⟩ ht
    have hpos : 0 < expScaleInvSemigroup a ha t := expScaleInvSemigroup_pos ha ht
    have hae : a (expScaleInvSemigroup a ha t) = Real.exp t := a_expScaleInvSemigroup ha ht
    have hsq : ((Real.sqrt (Real.exp t) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (Real.exp_pos t)).ne'
    dsimp only [pushforwardFunPosSemigroup]
    rw [pullbackKernelSemigroup_apply_pos a ha kPos kNeg hpos, halfPullbackSemi, hae,
      logScaleMap_expScaleInvSemigroup ha ht, mul_div_cancel_left₀ _ hsq, ← smul_assoc,
      smul_eq_mul, hmul, one_smul]
  · rw [isSupportedOn_def] at hkPos
    filter_upwards [ae_logScaleWeightSemi_zero_compl ha, hkPos] with t hw0 hk0
    dsimp only [pushforwardFunPosSemigroup]
    rw [hw0, ENNReal.toReal_zero, zero_smul, hk0]

/-- Right-inverse property on `(-∞, 0)` when `kNeg` is supported on `logRange a`. -/
theorem pushforwardKernelNegSemigroup_pullbackKernelSemigroup (a : ℝ → ℝ)
    (ha : IsSemigroupScale a) {kPos kNeg : L1ConvStarAlgebra ℝ}
    (hkNeg : IsSupportedOn (logRange a) kNeg) :
    pushforwardKernelNegSemigroup a ha (pullbackKernelSemigroup a ha kPos kNeg)
      (measurable_pullbackKernelSemigroup a ha kPos kNeg)
      (hasHausdorffWeight_pullbackKernelSemigroup a ha kPos kNeg) = kNeg := by
  ext1
  refine Lp.ext ?_
  refine (L1ConvStarAlgebra.coeFn_ofIntegrable _ _).trans ?_
  refine ae_eq_of_restrict_compl (measurableSet_logRange ha) ?_ ?_
  · filter_upwards [ae_invLogScaleWeightSemi_mul ha,
      ae_restrict_mem (measurableSet_logRange ha)] with t ⟨_, _, hmul⟩ ht
    have hneg : -expScaleInvSemigroup a ha t < 0 :=
      neg_lt_zero.2 (expScaleInvSemigroup_pos ha ht)
    have hae : a (expScaleInvSemigroup a ha t) = Real.exp t := a_expScaleInvSemigroup ha ht
    have hsq : ((Real.sqrt (Real.exp t) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (Real.exp_pos t)).ne'
    dsimp only [pushforwardFunPosSemigroup]
    rw [pullbackKernelSemigroup_apply_neg a ha kPos kNeg hneg, neg_neg, halfPullbackSemi, hae,
      logScaleMap_expScaleInvSemigroup ha ht, mul_div_cancel_left₀ _ hsq, ← smul_assoc,
      smul_eq_mul, hmul, one_smul]
  · rw [isSupportedOn_def] at hkNeg
    filter_upwards [ae_logScaleWeightSemi_zero_compl ha, hkNeg] with t hw0 hk0
    dsimp only [pushforwardFunPosSemigroup]
    rw [hw0, ENNReal.toReal_zero, zero_smul, hk0]

end SemigroupLogPushforward

/-! ### Non-Unital Commutative Algebra and Symbol Isometry for `IsSemigroupScale` -/

section SemigroupAlgebra

/-- Agreement between `truePhiPos` and `fourierC₀Angle ∘ pushforwardKernelPosSemigroup`. -/
theorem truePhiPos_eq_fourierC₀Angle_semigroup (a : ℝ → ℝ) (ha : IsSemigroupScale a)
    (K : ℝ → ℂ) (hK : Measurable K) (hK_int : HasHausdorffWeight K a) :
    (truePhiPos K a hK ha.measurable ha.ae_ne_zero hK_int : ℝ →ᵇ ℂ) =
      (fourierC₀Angle (pushforwardKernelPosSemigroup a ha K hK hK_int)).toBCF := by
  ext s
  rw [truePhiPos_apply, ZeroAtInftyContinuousMap.toBCF_apply,
    fourierC₀Angle_pushforwardKernelPosSemigroup a ha]

/-- Agreement between `truePhiNeg` and `fourierC₀Angle ∘ pushforwardKernelNegSemigroup`. -/
theorem truePhiNeg_eq_fourierC₀Angle_semigroup (a : ℝ → ℝ) (ha : IsSemigroupScale a)
    (K : ℝ → ℂ) (hK : Measurable K) (hK_int : HasHausdorffWeight K a) :
    (truePhiNeg K a hK ha.measurable ha.ae_ne_zero hK_int : ℝ →ᵇ ℂ) =
      (fourierC₀Angle (pushforwardKernelNegSemigroup a ha K hK hK_int)).toBCF := by
  ext s
  rw [truePhiNeg_apply, ZeroAtInftyContinuousMap.toBCF_apply,
    fourierC₀Angle_pushforwardKernelNegSemigroup a ha]

/-- Positive `C₀(ℝ, ℂ)` Mellin symbol component under `IsSemigroupScale a`. -/
def truePhiPosC₀Semigroup (a : ℝ → ℝ) (ha : IsSemigroupScale a) (K : ℝ → ℂ)
    (hK : Measurable K) (hK_int : HasHausdorffWeight K a) : C₀(ℝ, ℂ) :=
  fourierC₀Angle (pushforwardKernelPosSemigroup a ha K hK hK_int)

/-- Negative `C₀(ℝ, ℂ)` Mellin symbol component under `IsSemigroupScale a`. -/
def truePhiNegC₀Semigroup (a : ℝ → ℝ) (ha : IsSemigroupScale a) (K : ℝ → ℂ)
    (hK : Measurable K) (hK_int : HasHausdorffWeight K a) : C₀(ℝ, ℂ) :=
  fourierC₀Angle (pushforwardKernelNegSemigroup a ha K hK hK_int)

/-- Full $2 \times 2$ circulant `C₀(ℝ, Matrix (Fin 2) (Fin 2) ℂ)` Mellin symbol under
`IsSemigroupScale a`. -/
def trueSymbolC₀Semigroup (a : ℝ → ℝ) (ha : IsSemigroupScale a) (K : ℝ → ℂ)
    (hK : Measurable K) (hK_int : HasHausdorffWeight K a) :
    C₀(ℝ, Matrix (Fin 2) (Fin 2) ℂ) :=
  circulantC₀ (truePhiPosC₀Semigroup a ha K hK hK_int)
    (truePhiNegC₀Semigroup a ha K hK hK_int)

@[simp]
theorem truePhiPosC₀Semigroup_apply (a : ℝ → ℝ) (ha : IsSemigroupScale a) (K : ℝ → ℂ)
    (hK : Measurable K) (hK_int : HasHausdorffWeight K a) (s : ℝ) :
    truePhiPosC₀Semigroup a ha K hK hK_int s =
      ∫ u in Set.Ioi (0 : ℝ),
        (K u / ((Real.sqrt |a u| : ℝ) : ℂ)) * ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I) := by
  rw [truePhiPosC₀Semigroup, fourierC₀Angle_pushforwardKernelPosSemigroup a ha]

@[simp]
theorem truePhiNegC₀Semigroup_apply (a : ℝ → ℝ) (ha : IsSemigroupScale a) (K : ℝ → ℂ)
    (hK : Measurable K) (hK_int : HasHausdorffWeight K a) (s : ℝ) :
    truePhiNegC₀Semigroup a ha K hK hK_int s =
      ∫ u in Set.Iio (0 : ℝ),
        (K u / ((Real.sqrt |a u| : ℝ) : ℂ)) * ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I) := by
  rw [truePhiNegC₀Semigroup, fourierC₀Angle_pushforwardKernelNegSemigroup a ha]

@[simp]
theorem trueSymbolC₀Semigroup_apply (a : ℝ → ℝ) (_ha : IsSemigroupScale a) (K : ℝ → ℂ)
    (hK : Measurable K) (hK_int : HasHausdorffWeight K a) (s : ℝ) :
    trueSymbolC₀Semigroup a _ha K hK hK_int s =
      circulantMat (truePhiPosC₀Semigroup a _ha K hK hK_int s)
        (truePhiNegC₀Semigroup a _ha K hK hK_int s) := by
  rw [trueSymbolC₀Semigroup, circulantC₀_apply]

@[simp]
theorem toBCF_trueSymbolC₀Semigroup (a : ℝ → ℝ) (ha : IsSemigroupScale a) (K : ℝ → ℂ)
    (hK : Measurable K) (hK_int : HasHausdorffWeight K a) :
    (trueSymbolC₀Semigroup a ha K hK hK_int).toBCF =
      trueSymbolBCF K a hK ha.measurable ha.ae_ne_zero hK_int := by
  ext s i j
  rw [ZeroAtInftyContinuousMap.toBCF_apply, trueSymbolC₀Semigroup_apply, trueSymbolBCF_apply,
    circulantMat_apply, circulantMat_apply, truePhiPosC₀Semigroup_apply a ha,
    truePhiNegC₀Semigroup_apply a ha, truePhiPos_apply, truePhiNeg_apply]

/-- Unitary Mellin intertwiner under `IsSemigroupScale a`. -/
theorem mellinSplitEquiv_conj_hausdorffOp_eq_matrixMulOp_semigroup (a : ℝ → ℝ)
    (ha : IsSemigroupScale a) (K : ℝ → ℂ) (hK : Measurable K)
    (hK_int : HasHausdorffWeight K a) :
    mellinSplitEquiv.conjStarAlgEquiv
        (hausdorffOp K a hK ha.measurable ha.ae_ne_zero hK_int) =
      matrixMulOp (trueSymbolC₀Semigroup a ha K hK hK_int) := by
  rw [conj_mellinSplitEquiv_hausdorffOp K a hK ha.measurable ha.ae_odd ha.ae_pos_Ioi hK_int,
    matrixMulOp_eq_matrixMulOpBCF, toBCF_trueSymbolC₀Semigroup]

@[simp]
theorem trueSymbolC₀Semigroup_pullbackKernelSemigroup (a : ℝ → ℝ) (ha : IsSemigroupScale a)
    {kPos kNeg : L1ConvStarAlgebra ℝ} (hkPos : IsSupportedOn (logRange a) kPos)
    (hkNeg : IsSupportedOn (logRange a) kNeg) :
    trueSymbolC₀Semigroup a ha (pullbackKernelSemigroup a ha kPos kNeg)
        (measurable_pullbackKernelSemigroup a ha kPos kNeg)
        (hasHausdorffWeight_pullbackKernelSemigroup a ha kPos kNeg) =
      circulantC₀ (fourierC₀Angle kPos) (fourierC₀Angle kNeg) := by
  rw [trueSymbolC₀Semigroup, truePhiPosC₀Semigroup, truePhiNegC₀Semigroup,
    pushforwardKernelPosSemigroup_pullbackKernelSemigroup a ha hkPos,
    pushforwardKernelNegSemigroup_pullbackKernelSemigroup a ha hkNeg]

private lemma matrixMulOp_injective_semigroup :
    Function.Injective (matrixMulOp :
      C₀(ℝ, Matrix (Fin 2) (Fin 2) ℂ) →
        (Lp (EuclideanSpace ℂ (Fin 2)) 2 (volume : Measure ℝ) →L[ℂ]
          Lp (EuclideanSpace ℂ (Fin 2)) 2 (volume : Measure ℝ))) := by
  intro Φ Ψ h
  have h0 : matrixMulOp (Φ - Ψ) = 0 := by rw [map_sub, h, sub_self]
  have hnorm : ‖Φ - Ψ‖ = 0 := by rw [← norm_matrixMulOp, h0, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- Composition of two generalized Hausdorff operators with the same semigroup scaling `a` stays
in `hausdorffAlgebraSet`, realized by the logarithmic pullback of the circulant convolution
product. -/
theorem hausdorffOp_mul_eq_pullback_semigroup (a : ℝ → ℝ) (ha : IsSemigroupScale a)
    (K L : ℝ → ℂ) (hK : Measurable K) (hL : Measurable L)
    (hK_int : HasHausdorffWeight K a) (hL_int : HasHausdorffWeight L a) :
    hausdorffOp K a hK ha.measurable ha.ae_ne_zero hK_int *
        hausdorffOp L a hL ha.measurable ha.ae_ne_zero hL_int =
      hausdorffOp
        (pullbackKernelSemigroup a ha
          (pushforwardKernelPosSemigroup a ha K hK hK_int *
            pushforwardKernelPosSemigroup a ha L hL hL_int +
           pushforwardKernelNegSemigroup a ha K hK hK_int *
            pushforwardKernelNegSemigroup a ha L hL hL_int)
          (pushforwardKernelPosSemigroup a ha K hK hK_int *
            pushforwardKernelNegSemigroup a ha L hL hL_int +
           pushforwardKernelNegSemigroup a ha K hK hK_int *
            pushforwardKernelPosSemigroup a ha L hL hL_int))
        a (measurable_pullbackKernelSemigroup a ha _ _) ha.measurable ha.ae_ne_zero
        (hasHausdorffWeight_pullbackKernelSemigroup a ha _ _) := by
  have hKpos := isSupportedOn_pushforwardKernelPosSemigroup a ha K hK hK_int
  have hKneg := isSupportedOn_pushforwardKernelNegSemigroup a ha K hK hK_int
  have hLpos := isSupportedOn_pushforwardKernelPosSemigroup a ha L hL hL_int
  have hLneg := isSupportedOn_pushforwardKernelNegSemigroup a ha L hL hL_int
  have hmeas := measurableSet_logRange ha
  have hadd : ∀ x ∈ logRange a, ∀ y ∈ logRange a, x + y ∈ logRange a :=
    fun _ hx _ hy ↦ logRange_add_mem ha hx hy
  have hpos_supp : IsSupportedOn (logRange a)
      (pushforwardKernelPosSemigroup a ha K hK hK_int *
        pushforwardKernelPosSemigroup a ha L hL hL_int +
       pushforwardKernelNegSemigroup a ha K hK hK_int *
        pushforwardKernelNegSemigroup a ha L hL hL_int) :=
    isSupportedOn_add (isSupportedOn_mul hmeas hadd hKpos hLpos)
      (isSupportedOn_mul hmeas hadd hKneg hLneg)
  have hneg_supp : IsSupportedOn (logRange a)
      (pushforwardKernelPosSemigroup a ha K hK hK_int *
        pushforwardKernelNegSemigroup a ha L hL hL_int +
       pushforwardKernelNegSemigroup a ha K hK hK_int *
        pushforwardKernelPosSemigroup a ha L hL hL_int) :=
    isSupportedOn_add (isSupportedOn_mul hmeas hadd hKpos hLneg)
      (isSupportedOn_mul hmeas hadd hKneg hLpos)
  refine EquivLike.injective mellinSplitEquiv.conjStarAlgEquiv ?_
  rw [map_mul mellinSplitEquiv.conjStarAlgEquiv,
    mellinSplitEquiv_conj_hausdorffOp_eq_matrixMulOp_semigroup a ha K hK hK_int,
    mellinSplitEquiv_conj_hausdorffOp_eq_matrixMulOp_semigroup a ha L hL hL_int,
    mellinSplitEquiv_conj_hausdorffOp_eq_matrixMulOp_semigroup a ha _ _ _,
    ← map_mul matrixMulOp, trueSymbolC₀Semigroup_pullbackKernelSemigroup a ha hpos_supp hneg_supp]
  congr 1
  ext s i j
  simp only [mul_apply, add_apply, trueSymbolC₀Semigroup_apply, truePhiPosC₀Semigroup,
    truePhiNegC₀Semigroup, circulantC₀_apply, circulantMat_mul, map_add, map_mul]

/-- Closure of `hausdorffAlgebraSet` under operator multiplication when `IsSemigroupScale a`. -/
theorem mul_mem_hausdorffAlgebraSet_of_isSemigroupScale {a : ℝ → ℝ} (ha : IsSemigroupScale a)
    {T₁ T₂ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)}
    (h₁ : T₁ ∈ hausdorffAlgebraSet a ha.measurable ha.ae_ne_zero)
    (h₂ : T₂ ∈ hausdorffAlgebraSet a ha.measurable ha.ae_ne_zero) :
    T₁ * T₂ ∈ hausdorffAlgebraSet a ha.measurable ha.ae_ne_zero := by
  rcases (mem_hausdorffAlgebraSet_iff _ _ _ _).mp h₁ with ⟨K, hK, hK_int, rfl⟩
  rcases (mem_hausdorffAlgebraSet_iff _ _ _ _).mp h₂ with ⟨L, hL, hL_int, rfl⟩
  rw [hausdorffOp_mul_eq_pullback_semigroup a ha K L hK hL hK_int hL_int]
  exact hausdorffOp_mem_hausdorffAlgebraSet _ a _ ha.measurable ha.ae_ne_zero _

/-- Commutativity of operators in `hausdorffAlgebraSet` when `IsSemigroupScale a`. -/
theorem hausdorffAlgebraSet_comm_of_isSemigroupScale {a : ℝ → ℝ} (ha : IsSemigroupScale a)
    {T₁ T₂ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)}
    (h₁ : T₁ ∈ hausdorffAlgebraSet a ha.measurable ha.ae_ne_zero)
    (h₂ : T₂ ∈ hausdorffAlgebraSet a ha.measurable ha.ae_ne_zero) :
    T₁ * T₂ = T₂ * T₁ := by
  rcases (mem_hausdorffAlgebraSet_iff _ _ _ _).mp h₁ with ⟨K, hK, hK_int, rfl⟩
  rcases (mem_hausdorffAlgebraSet_iff _ _ _ _).mp h₂ with ⟨L, hL, hL_int, rfl⟩
  exact hausdorffOp_comm K L a hK hL ha.measurable ha.ae_odd ha.ae_pos_Ioi hK_int hL_int

/-- The non-unital commutative complex subalgebra $\mathcal{A}_a$ of bounded linear operators on
$L^2(\mathbb{R})$ for any semigroup scaling function `a : ℝ → ℝ` (`IsSemigroupScale a`,
covering both $a(0^+) = +\infty$ and $0 < a(0^+) \le 1$). -/
def hausdorffSemigroupSubalgebra (a : ℝ → ℝ) (ha : IsSemigroupScale a) :
    NonUnitalSubalgebra ℂ
      (Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) where
  carrier := hausdorffAlgebraSet a ha.measurable ha.ae_ne_zero
  zero_mem' := zero_mem_hausdorffAlgebraSet a ha.measurable ha.ae_ne_zero
  add_mem' h₁ h₂ := add_mem_hausdorffAlgebraSet h₁ h₂
  mul_mem' h₁ h₂ := mul_mem_hausdorffAlgebraSet_of_isSemigroupScale ha h₁ h₂
  smul_mem' c _ h := smul_mem_hausdorffAlgebraSet c h

@[simp]
theorem coe_hausdorffSemigroupSubalgebra (a : ℝ → ℝ) (_ha : IsSemigroupScale a) :
    ((hausdorffSemigroupSubalgebra a _ha : NonUnitalSubalgebra ℂ
      (Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))) :
      Set (Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))) =
      hausdorffAlgebraSet a _ha.measurable _ha.ae_ne_zero := by
  rw [hausdorffSemigroupSubalgebra]
  rfl

@[simp]
theorem mem_hausdorffSemigroupSubalgebra_iff (a : ℝ → ℝ) (ha : IsSemigroupScale a)
    (T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) :
    T ∈ hausdorffSemigroupSubalgebra a ha ↔
      T ∈ hausdorffAlgebraSet a ha.measurable ha.ae_ne_zero := by
  rw [← SetLike.mem_coe, coe_hausdorffSemigroupSubalgebra a ha]

/-- Multiplication in `hausdorffSemigroupSubalgebra a ha` is commutative. -/
theorem hausdorffSemigroupSubalgebra_mul_comm (a : ℝ → ℝ) (ha : IsSemigroupScale a)
    (T₁ T₂ : hausdorffSemigroupSubalgebra a ha) : T₁ * T₂ = T₂ * T₁ :=
  Subtype.ext (hausdorffAlgebraSet_comm_of_isSemigroupScale ha
    ((mem_hausdorffSemigroupSubalgebra_iff a ha _).mp T₁.2)
    ((mem_hausdorffSemigroupSubalgebra_iff a ha _).mp T₂.2))

/-- Commutative non-unital ring instance on `hausdorffSemigroupSubalgebra a ha`, extending its
`NonUnitalRing` instance without a typeclass diamond. -/
instance instNonUnitalCommRingHausdorffSemigroupSubalgebra (a : ℝ → ℝ) (ha : IsSemigroupScale a) :
    NonUnitalCommRing (hausdorffSemigroupSubalgebra a ha) :=
  { (inferInstance : NonUnitalRing (hausdorffSemigroupSubalgebra a ha)) with
    mul_comm := hausdorffSemigroupSubalgebra_mul_comm a ha }

example (a : ℝ → ℝ) (ha : IsSemigroupScale a) :
    (instNonUnitalCommRingHausdorffSemigroupSubalgebra a ha).toNonUnitalRing =
      NonUnitalSubalgebra.toNonUnitalRing (hausdorffSemigroupSubalgebra a ha) :=
  rfl

private noncomputable def symbolOfMemSemi {a : ℝ → ℝ} (ha : IsSemigroupScale a)
    {T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)}
    (hT : T ∈ hausdorffAlgebraSet a ha.measurable ha.ae_ne_zero) :
    C₀(ℝ, Matrix (Fin 2) (Fin 2) ℂ) :=
  let h := (mem_hausdorffAlgebraSet_iff _ _ _ _).mp hT
  trueSymbolC₀Semigroup a ha h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose

private lemma symbolOfMemSemi_hausdorffOp {a : ℝ → ℝ} (ha : IsSemigroupScale a)
    {T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)}
    (hT : T ∈ hausdorffAlgebraSet a ha.measurable ha.ae_ne_zero)
    {K : ℝ → ℂ} (hK : Measurable K) (hK_int : HasHausdorffWeight K a)
    (hEq : T = hausdorffOp K a hK ha.measurable ha.ae_ne_zero hK_int) :
    symbolOfMemSemi ha hT = trueSymbolC₀Semigroup a ha K hK hK_int := by
  rw [symbolOfMemSemi]
  let h := (mem_hausdorffAlgebraSet_iff _ _ _ _).mp hT
  let K₀ := h.choose
  let hK₀ := h.choose_spec.choose
  let hW₀ := h.choose_spec.choose_spec.choose
  have hT₀ : T = hausdorffOp K₀ a hK₀ ha.measurable ha.ae_ne_zero hW₀ :=
    h.choose_spec.choose_spec.choose_spec
  have hOp : hausdorffOp K₀ a hK₀ ha.measurable ha.ae_ne_zero hW₀ =
      hausdorffOp K a hK ha.measurable ha.ae_ne_zero hK_int := hT₀.symm.trans hEq
  have hM : matrixMulOp (trueSymbolC₀Semigroup a ha K₀ hK₀ hW₀) =
      matrixMulOp (trueSymbolC₀Semigroup a ha K hK hK_int) := by
    rw [← mellinSplitEquiv_conj_hausdorffOp_eq_matrixMulOp_semigroup,
      ← mellinSplitEquiv_conj_hausdorffOp_eq_matrixMulOp_semigroup, hOp]
  exact matrixMulOp_injective_semigroup hM

private lemma trueSymbolC₀Semigroup_zero (a : ℝ → ℝ) (ha : IsSemigroupScale a) :
    trueSymbolC₀Semigroup a ha 0 measurable_zero (HasHausdorffWeight.zero a) = 0 := by
  ext s i j
  rw [trueSymbolC₀Semigroup_apply, truePhiPosC₀Semigroup_apply, truePhiNegC₀Semigroup_apply,
    zero_apply, Matrix.zero_apply, circulantMat_apply]
  simp only [Pi.zero_apply, zero_div, zero_mul, integral_zero, ite_self]

private lemma trueSymbolC₀Semigroup_add {a : ℝ → ℝ} (ha : IsSemigroupScale a)
    {K₁ K₂ : ℝ → ℂ} (hK₁ : Measurable K₁) (hK₂ : Measurable K₂)
    (h₁ : HasHausdorffWeight K₁ a) (h₂ : HasHausdorffWeight K₂ a) :
    trueSymbolC₀Semigroup a ha (K₁ + K₂) (hK₁.add hK₂) (h₁.add h₂) =
      trueSymbolC₀Semigroup a ha K₁ hK₁ h₁ + trueSymbolC₀Semigroup a ha K₂ hK₂ h₂ := by
  apply matrixMulOp_injective_semigroup
  rw [map_add, ← mellinSplitEquiv_conj_hausdorffOp_eq_matrixMulOp_semigroup,
    ← mellinSplitEquiv_conj_hausdorffOp_eq_matrixMulOp_semigroup,
    ← mellinSplitEquiv_conj_hausdorffOp_eq_matrixMulOp_semigroup,
    ← map_add mellinSplitEquiv.conjStarAlgEquiv, hausdorffOp_add]

private lemma trueSymbolC₀Semigroup_smul {a : ℝ → ℝ} (ha : IsSemigroupScale a) (c : ℂ)
    {K : ℝ → ℂ} (hK : Measurable K) (hK_int : HasHausdorffWeight K a) :
    trueSymbolC₀Semigroup a ha (c • K) (hK.const_smul c) (hK_int.smul c) =
      c • trueSymbolC₀Semigroup a ha K hK hK_int := by
  apply matrixMulOp_injective_semigroup
  rw [map_smul, ← mellinSplitEquiv_conj_hausdorffOp_eq_matrixMulOp_semigroup,
    ← mellinSplitEquiv_conj_hausdorffOp_eq_matrixMulOp_semigroup,
    ← map_smul mellinSplitEquiv.conjStarAlgEquiv, hausdorffOp_smul]

private lemma symbolOfSubSemi_zero {a : ℝ → ℝ} (ha : IsSemigroupScale a) :
    symbolOfMemSemi ha ((mem_hausdorffSemigroupSubalgebra_iff a ha _).mp
        (0 : hausdorffSemigroupSubalgebra a ha).2) = 0 := by
  rw [symbolOfMemSemi_hausdorffOp ha _ measurable_zero (HasHausdorffWeight.zero a)
      (by rw [ZeroMemClass.coe_zero, hausdorffOp_zero]),
    trueSymbolC₀Semigroup_zero]

private lemma symbolOfSubSemi_add {a : ℝ → ℝ} (ha : IsSemigroupScale a)
    (T₁ T₂ : hausdorffSemigroupSubalgebra a ha) :
    symbolOfMemSemi ha ((mem_hausdorffSemigroupSubalgebra_iff a ha _).mp (T₁ + T₂).2) =
      symbolOfMemSemi ha ((mem_hausdorffSemigroupSubalgebra_iff a ha _).mp T₁.2) +
        symbolOfMemSemi ha ((mem_hausdorffSemigroupSubalgebra_iff a ha _).mp T₂.2) := by
  obtain ⟨K₁, hK₁, hW₁, h₁⟩ := (mem_hausdorffAlgebraSet_iff _ _ _ _).mp
    ((mem_hausdorffSemigroupSubalgebra_iff a ha _).mp T₁.2)
  obtain ⟨K₂, hK₂, hW₂, h₂⟩ := (mem_hausdorffAlgebraSet_iff _ _ _ _).mp
    ((mem_hausdorffSemigroupSubalgebra_iff a ha _).mp T₂.2)
  rw [symbolOfMemSemi_hausdorffOp ha _ hK₁ hW₁ h₁, symbolOfMemSemi_hausdorffOp ha _ hK₂ hW₂ h₂,
    symbolOfMemSemi_hausdorffOp ha _ (hK₁.add hK₂) (hW₁.add hW₂)
      (by rw [NonUnitalSubalgebra.coe_add, h₁, h₂, hausdorffOp_add]),
    trueSymbolC₀Semigroup_add]

private lemma symbolOfSubSemi_mul {a : ℝ → ℝ} (ha : IsSemigroupScale a)
    (T₁ T₂ : hausdorffSemigroupSubalgebra a ha) :
    symbolOfMemSemi ha ((mem_hausdorffSemigroupSubalgebra_iff a ha _).mp (T₁ * T₂).2) =
      symbolOfMemSemi ha ((mem_hausdorffSemigroupSubalgebra_iff a ha _).mp T₁.2) *
        symbolOfMemSemi ha ((mem_hausdorffSemigroupSubalgebra_iff a ha _).mp T₂.2) := by
  obtain ⟨K₁, hK₁, hW₁, h₁⟩ := (mem_hausdorffAlgebraSet_iff _ _ _ _).mp
    ((mem_hausdorffSemigroupSubalgebra_iff a ha _).mp T₁.2)
  obtain ⟨K₂, hK₂, hW₂, h₂⟩ := (mem_hausdorffAlgebraSet_iff _ _ _ _).mp
    ((mem_hausdorffSemigroupSubalgebra_iff a ha _).mp T₂.2)
  have hmeas := measurableSet_logRange ha
  have hadd : ∀ x ∈ logRange a, ∀ y ∈ logRange a, x + y ∈ logRange a :=
    fun _ hx _ hy ↦ logRange_add_mem ha hx hy
  have hpos_supp : IsSupportedOn (logRange a)
      (pushforwardKernelPosSemigroup a ha K₁ hK₁ hW₁ *
        pushforwardKernelPosSemigroup a ha K₂ hK₂ hW₂ +
       pushforwardKernelNegSemigroup a ha K₁ hK₁ hW₁ *
        pushforwardKernelNegSemigroup a ha K₂ hK₂ hW₂) :=
    isSupportedOn_add
      (isSupportedOn_mul hmeas hadd
        (isSupportedOn_pushforwardKernelPosSemigroup a ha K₁ hK₁ hW₁)
        (isSupportedOn_pushforwardKernelPosSemigroup a ha K₂ hK₂ hW₂))
      (isSupportedOn_mul hmeas hadd
        (isSupportedOn_pushforwardKernelNegSemigroup a ha K₁ hK₁ hW₁)
        (isSupportedOn_pushforwardKernelNegSemigroup a ha K₂ hK₂ hW₂))
  have hneg_supp : IsSupportedOn (logRange a)
      (pushforwardKernelPosSemigroup a ha K₁ hK₁ hW₁ *
        pushforwardKernelNegSemigroup a ha K₂ hK₂ hW₂ +
       pushforwardKernelNegSemigroup a ha K₁ hK₁ hW₁ *
        pushforwardKernelPosSemigroup a ha K₂ hK₂ hW₂) :=
    isSupportedOn_add
      (isSupportedOn_mul hmeas hadd
        (isSupportedOn_pushforwardKernelPosSemigroup a ha K₁ hK₁ hW₁)
        (isSupportedOn_pushforwardKernelNegSemigroup a ha K₂ hK₂ hW₂))
      (isSupportedOn_mul hmeas hadd
        (isSupportedOn_pushforwardKernelNegSemigroup a ha K₁ hK₁ hW₁)
        (isSupportedOn_pushforwardKernelPosSemigroup a ha K₂ hK₂ hW₂))
  rw [symbolOfMemSemi_hausdorffOp ha _ hK₁ hW₁ h₁, symbolOfMemSemi_hausdorffOp ha _ hK₂ hW₂ h₂,
    symbolOfMemSemi_hausdorffOp ha _ (measurable_pullbackKernelSemigroup a ha _ _)
      (hasHausdorffWeight_pullbackKernelSemigroup a ha _ _)
      (by rw [NonUnitalSubalgebra.coe_mul, h₁, h₂, hausdorffOp_mul_eq_pullback_semigroup]),
    trueSymbolC₀Semigroup_pullbackKernelSemigroup a ha hpos_supp hneg_supp]
  ext s i j
  simp only [mul_apply, add_apply, trueSymbolC₀Semigroup_apply, truePhiPosC₀Semigroup,
    truePhiNegC₀Semigroup, circulantC₀_apply, circulantMat_mul, map_add, map_mul]

private lemma symbolOfSubSemi_smul {a : ℝ → ℝ} (ha : IsSemigroupScale a) (c : ℂ)
    (T : hausdorffSemigroupSubalgebra a ha) :
    symbolOfMemSemi ha ((mem_hausdorffSemigroupSubalgebra_iff a ha _).mp (c • T).2) =
      c • symbolOfMemSemi ha ((mem_hausdorffSemigroupSubalgebra_iff a ha _).mp T.2) := by
  obtain ⟨K, hK, hW, h⟩ := (mem_hausdorffAlgebraSet_iff _ _ _ _).mp
    ((mem_hausdorffSemigroupSubalgebra_iff a ha _).mp T.2)
  rw [symbolOfMemSemi_hausdorffOp ha _ hK hW h,
    symbolOfMemSemi_hausdorffOp ha _ (hK.const_smul c) (hW.smul c)
      (by rw [NonUnitalSubalgebra.coe_smul, h, hausdorffOp_smul]),
    trueSymbolC₀Semigroup_smul]

/-- Non-unital algebra symbol homomorphism
`hausdorffSemigroupSymbol a ha : hausdorffSemigroupSubalgebra a ha →ₙₐ[ℂ] C₀(ℝ, M₂(ℂ))`. -/
def hausdorffSemigroupSymbol (a : ℝ → ℝ) (ha : IsSemigroupScale a) :
    hausdorffSemigroupSubalgebra a ha →ₙₐ[ℂ] C₀(ℝ, Matrix (Fin 2) (Fin 2) ℂ) where
  toFun T := symbolOfMemSemi ha ((mem_hausdorffSemigroupSubalgebra_iff a ha _).mp T.2)
  map_zero' := symbolOfSubSemi_zero ha
  map_add' := symbolOfSubSemi_add ha
  map_mul' := symbolOfSubSemi_mul ha
  map_smul' := symbolOfSubSemi_smul ha

@[simp]
theorem hausdorffSemigroupSymbol_hausdorffOp (a : ℝ → ℝ) (ha : IsSemigroupScale a)
    (K : ℝ → ℂ) (hK : Measurable K) (hK_int : HasHausdorffWeight K a) :
    hausdorffSemigroupSymbol a ha
        ⟨hausdorffOp K a hK ha.measurable ha.ae_ne_zero hK_int,
          (mem_hausdorffSemigroupSubalgebra_iff a ha _).mpr
            (hausdorffOp_mem_hausdorffAlgebraSet K a hK ha.measurable ha.ae_ne_zero hK_int)⟩ =
      trueSymbolC₀Semigroup a ha K hK hK_int := by
  rw [hausdorffSemigroupSymbol]
  exact symbolOfMemSemi_hausdorffOp ha
    ((mem_hausdorffSemigroupSubalgebra_iff a ha _).mp
      ((mem_hausdorffSemigroupSubalgebra_iff a ha _).mpr
        (hausdorffOp_mem_hausdorffAlgebraSet K a hK ha.measurable ha.ae_ne_zero hK_int)))
    hK hK_int rfl

theorem hausdorffSemigroupSymbol_pullbackKernelSemigroup (a : ℝ → ℝ) (ha : IsSemigroupScale a)
    {kPos kNeg : L1ConvStarAlgebra ℝ} (hkPos : IsSupportedOn (logRange a) kPos)
    (hkNeg : IsSupportedOn (logRange a) kNeg) :
    hausdorffSemigroupSymbol a ha
        ⟨hausdorffOp (pullbackKernelSemigroup a ha kPos kNeg) a
            (measurable_pullbackKernelSemigroup a ha kPos kNeg) ha.measurable ha.ae_ne_zero
            (hasHausdorffWeight_pullbackKernelSemigroup a ha kPos kNeg),
          (mem_hausdorffSemigroupSubalgebra_iff a ha _).mpr
            (hausdorffOp_mem_hausdorffAlgebraSet _ a _ ha.measurable ha.ae_ne_zero _)⟩ =
      circulantC₀ (fourierC₀Angle kPos) (fourierC₀Angle kNeg) := by
  rw [hausdorffSemigroupSymbol_hausdorffOp,
    trueSymbolC₀Semigroup_pullbackKernelSemigroup a ha hkPos hkNeg]

/-- Exact norm isometry (Lemma 2.1) for `hausdorffSemigroupSymbol a ha`. -/
theorem norm_hausdorffSemigroupSymbol (a : ℝ → ℝ) (ha : IsSemigroupScale a)
    (T : hausdorffSemigroupSubalgebra a ha) :
    ‖hausdorffSemigroupSymbol a ha T‖ =
      ‖(T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))‖ := by
  rcases (mem_hausdorffAlgebraSet_iff _ _ _ _).mp
      ((mem_hausdorffSemigroupSubalgebra_iff a ha _).mp T.2) with ⟨K, hK, hK_int, hT_eq⟩
  have hT_sub : T = ⟨hausdorffOp K a hK ha.measurable ha.ae_ne_zero hK_int,
      (mem_hausdorffSemigroupSubalgebra_iff a ha _).mpr
        (hausdorffOp_mem_hausdorffAlgebraSet K a hK ha.measurable ha.ae_ne_zero hK_int)⟩ :=
    Subtype.ext hT_eq
  rw [hT_sub, hausdorffSemigroupSymbol_hausdorffOp]
  change ‖trueSymbolC₀Semigroup a ha K hK hK_int‖ =
    ‖hausdorffOp K a hK ha.measurable ha.ae_ne_zero hK_int‖
  rw [norm_hausdorffOp_eq_trueSymbol K a hK ha.measurable ha.ae_odd ha.ae_pos_Ioi hK_int,
    ← toBCF_trueSymbolC₀Semigroup a ha K hK hK_int]
  rfl

/-- `hausdorffSemigroupSymbol a ha` is an isometry (Lemma 2.1) for any `IsSemigroupScale a`. -/
theorem isometry_hausdorffSemigroupSymbol (a : ℝ → ℝ) (ha : IsSemigroupScale a) :
    Isometry (hausdorffSemigroupSymbol a ha) := by
  refine Isometry.of_dist_eq fun T₁ T₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_hausdorffSemigroupSymbol a ha (T₁ - T₂)]
  rfl

/-- `hausdorffSemigroupSymbol a ha` is injective. -/
theorem hausdorffSemigroupSymbol_injective (a : ℝ → ℝ) (ha : IsSemigroupScale a) :
    Function.Injective (hausdorffSemigroupSymbol a ha) :=
  (isometry_hausdorffSemigroupSymbol a ha).injective

/-- `hausdorffSemigroupSubalgebra a ha` has no left (hence no two-sided) multiplicative identity
(Theorem 2.2 "without unit"). -/
theorem hausdorffSemigroupSubalgebra_no_left_identity (a : ℝ → ℝ) (ha : IsSemigroupScale a)
    (U : hausdorffSemigroupSubalgebra a ha) :
    ∃ T : hausdorffSemigroupSubalgebra a ha, U * T ≠ T := by
  rcases U with ⟨U₀, hU₀⟩
  rcases (mem_hausdorffAlgebraSet_iff _ _ _ _).mp
      ((mem_hausdorffSemigroupSubalgebra_iff a ha _).mp hU₀) with ⟨K, hK, hK_int, rfl⟩
  obtain ⟨s₀, hs₀⟩ := Real.exists_ne_one_of_zeroAtInfty (truePhiPosC₀Semigroup a ha K hK hK_int)
  obtain ⟨c, hc⟩ := exists_Iio_subset_logRange a ha
  let kFun : ℝ → ℂ := Set.indicator (Set.Icc (c - 2) (c - 1))
    (fun t : ℝ ↦ Complex.exp ((s₀ * t : ℂ) * Complex.I))
  have hkFun_int : Integrable kFun volume := by
    have hcont : Continuous (fun t : ℝ ↦ Complex.exp ((s₀ * t : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
    exact hcont.continuousOn.integrableOn_Icc.integrable_indicator measurableSet_Icc
  let k : L1ConvStarAlgebra ℝ := L1ConvStarAlgebra.ofIntegrable kFun hkFun_int
  have hk_supp : IsSupportedOn (logRange a) k := by
    rw [isSupportedOn_iff_ae (logRange a) (measurableSet_logRange ha)]
    filter_upwards [L1ConvStarAlgebra.coeFn_ofIntegrable kFun hkFun_int] with t ht hnot
    rw [ht]
    apply Set.indicator_of_notMem
    intro ht_icc
    exact hnot (hc (show t < c by linarith [ht_icc.2]))
  have hk_eval : fourierC₀Angle k s₀ = 1 := by
    rw [fourierC₀Angle_ofIntegrable_apply]
    have heq : (fun t : ℝ ↦ Complex.exp (-(s₀ * t : ℂ) * Complex.I) * kFun t) =
        Set.indicator (Set.Icc (c - 2) (c - 1)) (fun _ ↦ (1 : ℂ)) := by
      ext t
      by_cases ht : t ∈ Set.Icc (c - 2) (c - 1)
      · rw [Set.indicator_of_mem ht]
        dsimp only [kFun]
        rw [Set.indicator_of_mem ht, ← Complex.exp_add]
        simp only [neg_mul, neg_add_cancel, Complex.exp_zero]
      · simp [kFun, ht]
    rw [heq, integral_indicator measurableSet_Icc, setIntegral_const, Complex.real_smul, mul_one,
      Real.volume_real_Icc_of_le (by linarith)]
    norm_num
  refine ⟨⟨hausdorffOp (pullbackKernelSemigroup a ha k 0) a
      (measurable_pullbackKernelSemigroup a ha k 0) ha.measurable ha.ae_ne_zero
      (hasHausdorffWeight_pullbackKernelSemigroup a ha k 0),
    (mem_hausdorffSemigroupSubalgebra_iff a ha _).mpr
      (hausdorffOp_mem_hausdorffAlgebraSet _ a _ ha.measurable ha.ae_ne_zero _)⟩, ?_⟩
  intro hmul
  apply hs₀
  have hsym := congrArg (fun S : hausdorffSemigroupSubalgebra a ha ↦
    hausdorffSemigroupSymbol a ha S s₀ 0 0) hmul
  rw [map_mul, FunLike.coe_mul, Pi.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    hausdorffSemigroupSymbol_hausdorffOp,
    hausdorffSemigroupSymbol_pullbackKernelSemigroup a ha hk_supp (isSupportedOn_zero _)] at hsym
  simp only [trueSymbolC₀Semigroup_apply, circulantC₀_apply, circulantMat_apply, map_zero,
    zero_apply, mul_zero, add_zero, ↓reduceIte, Fin.isValue, Fin.reduceEq, hk_eval, mul_one]
    at hsym
  exact hsym

/-- The identity operator on $L^2(\mathbb{R})$ does not belong to `hausdorffAlgebraSet` for any
semigroup scaling function `a` (`IsSemigroupScale a`). -/
theorem one_notMem_hausdorffAlgebraSet_of_isSemigroupScale (a : ℝ → ℝ) (ha : IsSemigroupScale a) :
    (1 : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) ∉
      hausdorffAlgebraSet a ha.measurable ha.ae_ne_zero := by
  intro h1
  rcases (mem_hausdorffAlgebraSet_iff _ _ _ _).mp h1 with ⟨K, hK, hK_int, h1⟩
  let Φ : ℝ →ᵇ Matrix (Fin 2) (Fin 2) ℂ :=
    1 - (trueSymbolC₀Semigroup a ha K hK hK_int).toBCF
  have hM : matrixMulOpBCF Φ = 0 := by
    rw [show Φ = 1 - (trueSymbolC₀Semigroup a ha K hK hK_int).toBCF from rfl, map_sub, map_one,
      ← matrixMulOp_eq_matrixMulOpBCF,
      ← mellinSplitEquiv_conj_hausdorffOp_eq_matrixMulOp_semigroup, ← h1, map_one, sub_self]
  have hΦ : Φ = 0 := by
    have hn : ‖Φ‖ = 0 := by rw [← norm_matrixMulOpBCF, hM, norm_zero]
    exact norm_eq_zero.mp hn
  have hsym : (trueSymbolC₀Semigroup a ha K hK hK_int).toBCF = 1 :=
    (sub_eq_zero.mp hΦ).symm
  obtain ⟨s, hs⟩ := Real.exists_ne_one_of_zeroAtInfty (truePhiPosC₀Semigroup a ha K hK hK_int)
  apply hs
  have h00 := congrArg (fun Ψ : ℝ →ᵇ Matrix (Fin 2) (Fin 2) ℂ ↦ Ψ s 0 0) hsym
  simpa only [ZeroAtInftyContinuousMap.toBCF_apply, trueSymbolC₀Semigroup_apply,
    circulantMat_apply, ↓reduceIte, FunLike.coe_one, Pi.one_apply, Matrix.one_apply_eq] using h00

private lemma isometry_circulantC₀_zero_right_semigroup :
    Isometry (fun g : C₀(ℝ, ℂ) ↦ circulantC₀ g 0) := by
  refine Isometry.of_dist_eq fun g₁ g₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : circulantC₀ g₁ 0 - circulantC₀ g₂ 0 = circulantC₀ (g₁ - g₂) 0 := by
    ext s i j
    simp only [sub_apply, circulantC₀_apply, zero_apply, Matrix.sub_apply, circulantMat_apply]
    split_ifs <;> simp
  rw [hsub]
  refine le_antisymm ?_ ?_
  · refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)).2 fun s ↦ ?_
    rw [circulantC₀_apply, zero_apply, norm_circulantMat, add_zero, sub_zero, max_self]
    exact ZeroAtInftyContinuousMap.norm_coe_le_norm (g₁ - g₂) s
  · refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)).2 fun s ↦ ?_
    have hs := ZeroAtInftyContinuousMap.norm_coe_le_norm (circulantC₀ (g₁ - g₂) 0) s
    simpa only [circulantC₀_apply, zero_apply, norm_circulantMat, add_zero, sub_zero,
      max_self] using hs

/-- `hausdorffAlgebraSet` is not closed in the operator norm topology on
$\mathcal{L}(L^2(\mathbb{R}))$ for any semigroup scaling function `a` (`IsSemigroupScale a`). -/
theorem not_isClosed_hausdorffAlgebraSet_of_isSemigroupScale (a : ℝ → ℝ)
    (ha : IsSemigroupScale a) :
    ¬ IsClosed (hausdorffAlgebraSet a ha.measurable ha.ae_ne_zero) := by
  intro hclosed
  obtain ⟨c, hc⟩ := exists_Iio_subset_logRange a ha
  have hmeas := measurableSet_logRange ha
  have hadd : ∀ x ∈ logRange a, ∀ y ∈ logRange a, x + y ∈ logRange a :=
    fun _ hx _ hy ↦ logRange_add_mem ha hx hy
  let WS := wienerSubalgebraAngleSupported (logRange a) hmeas hadd
  have hex : ∃ f : C₀(ℝ, ℂ), f ∈ closure (WS : Set C₀(ℝ, ℂ)) \ (WS : Set C₀(ℝ, ℂ)) := by
    by_contra hnot
    push Not at hnot
    apply not_isClosed_wienerSubalgebraAngle_supported (logRange a) hmeas hadd c hc
    rw [← closure_eq_iff_isClosed]
    refine subset_antisymm (fun f hf ↦ ?_) subset_closure
    by_contra hf_not
    exact hnot f ⟨hf, hf_not⟩
  rcases hex with ⟨f, hf_clos, hf_notMem⟩
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hf_clos
  have hk_ex : ∀ n : ℕ,
      ∃ k : L1ConvStarAlgebra ℝ, IsSupportedOn (logRange a) k ∧ fourierC₀Angle k = u n :=
    fun n ↦ (mem_wienerSubalgebraAngleSupported_iff (logRange a) hmeas hadd (u n)).1 (hu_mem n)
  choose k hk_supp hk using hk_ex
  let T : ℕ → hausdorffSemigroupSubalgebra a ha := fun n ↦
    ⟨hausdorffOp (pullbackKernelSemigroup a ha (k n) 0) a
        (measurable_pullbackKernelSemigroup a ha (k n) 0) ha.measurable ha.ae_ne_zero
        (hasHausdorffWeight_pullbackKernelSemigroup a ha (k n) 0),
      (mem_hausdorffSemigroupSubalgebra_iff a ha _).mpr
        (hausdorffOp_mem_hausdorffAlgebraSet _ a _ ha.measurable ha.ae_ne_zero _)⟩
  have hdist_T : ∀ m n : ℕ,
      dist ((T m : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)))
        (T n : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
        dist (u m) (u n) := by
    intro m n
    change dist (T m) (T n) = dist (u m) (u n)
    rw [← (isometry_hausdorffSemigroupSymbol a ha).dist_eq (T m) (T n)]
    dsimp only [T]
    rw [hausdorffSemigroupSymbol_pullbackKernelSemigroup a ha (hk_supp m) (isSupportedOn_zero _),
      hausdorffSemigroupSymbol_pullbackKernelSemigroup a ha (hk_supp n) (isSupportedOn_zero _),
      map_zero, hk m, hk n]
    exact isometry_circulantC₀_zero_right_semigroup.dist_eq (u m) (u n)
  have hT_cauchy :
      CauchySeq
        (fun n ↦ (T n : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu_lim.cauchySeq ε hε
    exact ⟨N, fun m hm n hn ↦ by rw [hdist_T m n]; exact hN m hm n hn⟩
  obtain ⟨L₀, hL₀_lim⟩ := cauchySeq_tendsto_of_complete hT_cauchy
  have hL₀_mem : L₀ ∈ hausdorffAlgebraSet a ha.measurable ha.ae_ne_zero :=
    hclosed.mem_of_tendsto hL₀_lim
      (Eventually.of_forall fun n ↦ (mem_hausdorffSemigroupSubalgebra_iff a ha _).mp (T n).2)
  let L : hausdorffSemigroupSubalgebra a ha :=
    ⟨L₀, (mem_hausdorffSemigroupSubalgebra_iff a ha _).mpr hL₀_mem⟩
  have hL_lim : Tendsto T atTop (𝓝 L) := tendsto_subtype_rng.mpr hL₀_lim
  have hsym_lim₁ : Tendsto (fun n ↦ hausdorffSemigroupSymbol a ha (T n)) atTop
      (𝓝 (hausdorffSemigroupSymbol a ha L)) :=
    ((isometry_hausdorffSemigroupSymbol a ha).continuous.tendsto L).comp hL_lim
  have hsym_lim₂ : Tendsto (fun n ↦ hausdorffSemigroupSymbol a ha (T n)) atTop
      (𝓝 (circulantC₀ f 0)) := by
    have heq : (fun n ↦ hausdorffSemigroupSymbol a ha (T n)) = fun n ↦ circulantC₀ (u n) 0 := by
      funext n
      dsimp only [T]
      rw [hausdorffSemigroupSymbol_pullbackKernelSemigroup a ha (hk_supp n)
        (isSupportedOn_zero _), map_zero, hk n]
    rw [heq]
    exact (isometry_circulantC₀_zero_right_semigroup.continuous.tendsto f).comp hu_lim
  have hsym_eq : hausdorffSemigroupSymbol a ha L = circulantC₀ f 0 :=
    tendsto_nhds_unique hsym_lim₁ hsym_lim₂
  rcases (mem_hausdorffAlgebraSet_iff _ _ _ _).mp hL₀_mem with ⟨K_L, hK_L, hK_L_int, hL_eq⟩
  have hL_sub : L = ⟨hausdorffOp K_L a hK_L ha.measurable ha.ae_ne_zero hK_L_int,
      (mem_hausdorffSemigroupSubalgebra_iff a ha _).mpr
        (hausdorffOp_mem_hausdorffAlgebraSet K_L a hK_L ha.measurable ha.ae_ne_zero hK_L_int)⟩ :=
    Subtype.ext hL_eq
  rw [hL_sub, hausdorffSemigroupSymbol_hausdorffOp] at hsym_eq
  have hf_eq : f = truePhiPosC₀Semigroup a ha K_L hK_L hK_L_int := by
    ext s
    have h00 := congrArg (fun Φ : C₀(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ↦ Φ s 0 0) hsym_eq
    simpa only [trueSymbolC₀Semigroup_apply, circulantC₀_apply, circulantMat_apply, ↓reduceIte]
      using h00.symm
  rw [hf_eq] at hf_notMem
  refine hf_notMem ((mem_wienerSubalgebraAngleSupported_iff (logRange a) hmeas hadd _).2 ?_)
  exact ⟨pushforwardKernelPosSemigroup a ha K_L hK_L hK_L_int,
    isSupportedOn_pushforwardKernelPosSemigroup a ha K_L hK_L hK_L_int, rfl⟩

/-- `hausdorffAlgebraSet` is not complete in the operator norm topology on
$\mathcal{L}(L^2(\mathbb{R}))$ for any semigroup scaling function `a` (`IsSemigroupScale a`)
(Corollary 2.3). -/
theorem not_isComplete_hausdorffAlgebraSet_of_isSemigroupScale (a : ℝ → ℝ)
    (ha : IsSemigroupScale a) :
    ¬ IsComplete (hausdorffAlgebraSet a ha.measurable ha.ae_ne_zero) := fun hcomp ↦
  not_isClosed_hausdorffAlgebraSet_of_isSemigroupScale a ha hcomp.isClosed

/-- `hausdorffSemigroupSubalgebra a ha` is not a complete normed algebra (not Banach;
Corollary 2.3). -/
theorem not_completeSpace_hausdorffSemigroupSubalgebra (a : ℝ → ℝ) (ha : IsSemigroupScale a) :
    ¬ CompleteSpace (hausdorffSemigroupSubalgebra a ha) := by
  intro hcomp
  apply not_isComplete_hausdorffAlgebraSet_of_isSemigroupScale a ha
  rw [← coe_hausdorffSemigroupSubalgebra a ha]
  exact completeSpace_coe_iff_isComplete.mp hcomp

end SemigroupAlgebra

/-! ### Bounded-at-`0⁺` Semigroup Witness (`a(u) = e^{-u}`) -/

section ExpNegWitness

/-- Concrete positive-half-line kernel `K(u) = 1_{(0, ∞)}(u) e^{-3u/2}` for `expNegScale`
(`a(u) = e^{-u}` on `(0, ∞)`). -/
def expNegTestKernel (u : ℝ) : ℂ :=
  Set.indicator (Set.Ioi (0 : ℝ)) (fun u : ℝ ↦ (Real.exp (-(3 / 2 : ℝ) * u) : ℂ)) u

/-- Borel measurability of `expNegTestKernel`. -/
theorem measurable_expNegTestKernel : Measurable expNegTestKernel :=
  (Complex.continuous_ofReal.measurable.comp
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))).indicator
    measurableSet_Ioi

/-- `expNegTestKernel` satisfies `HasHausdorffWeight expNegTestKernel expNegScale`. -/
theorem hasHausdorffWeight_expNegTestKernel :
    HasHausdorffWeight expNegTestKernel expNegScale := by
  rw [hasHausdorffWeight_def]
  have hint : IntegrableOn (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) (Set.Ioi (0 : ℝ)) volume := by
    have hreal : IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Set.Ioi (0 : ℝ)) volume :=
      (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).congr_fun
        (fun u _ ↦ by simp) measurableSet_Ioi
    exact hreal.ofReal
  have hind : Integrable (Set.indicator (Set.Ioi (0 : ℝ)) (fun u : ℝ ↦ (Real.exp (-u) : ℂ)))
      volume :=
    hint.integrable_indicator measurableSet_Ioi
  refine hind.congr ?_
  filter_upwards with u
  by_cases hu : 0 < u
  · have ha_pos : 0 < expNegScale u := isSemigroupScale_expNeg.pos_of_pos hu
    have hsq : Real.sqrt |expNegScale u| = Real.exp (-u / 2) := by
      rw [abs_of_pos ha_pos, expNegScale_of_pos hu, Real.sqrt_eq_iff_mul_self_eq_of_pos
        (Real.exp_pos _)]
      rw [← Real.exp_add]
      ring_nf
    rw [Set.indicator_of_mem hu, expNegTestKernel, Set.indicator_of_mem hu, hsq,
      ← Complex.ofReal_div, ← Real.exp_sub]
    congr 2
    ring
  · have hnot : u ∉ Set.Ioi (0 : ℝ) := hu
    simp [expNegTestKernel, hnot]

/-- Concrete Hausdorff operator on `expNegScale` (`a(u) = e^{-u}` on `(0, ∞)`). -/
def expNegTestOp : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  hausdorffOp expNegTestKernel expNegScale measurable_expNegTestKernel
    isSemigroupScale_expNeg.measurable isSemigroupScale_expNeg.ae_ne_zero
    hasHausdorffWeight_expNegTestKernel

/-- Definitional unfolding of `expNegTestOp`. -/
theorem expNegTestOp_def :
    expNegTestOp =
      hausdorffOp expNegTestKernel expNegScale measurable_expNegTestKernel
        isSemigroupScale_expNeg.measurable isSemigroupScale_expNeg.ae_ne_zero
        hasHausdorffWeight_expNegTestKernel := by
  rw [expNegTestOp]

/-- `expNegTestOp` belongs to `hausdorffSemigroupSubalgebra expNegScale isSemigroupScale_expNeg`. -/
theorem expNegTestOp_mem_hausdorffSemigroupSubalgebra :
    expNegTestOp ∈ hausdorffSemigroupSubalgebra expNegScale isSemigroupScale_expNeg :=
  (mem_hausdorffSemigroupSubalgebra_iff _ _ _).mpr
    (hausdorffOp_mem_hausdorffAlgebraSet _ _ _ _ _ _)

/-- Exact positive Mellin symbol of `expNegTestKernel` on `expNegScale`:
$\widetilde{\varphi}_+(s) = (1 - is)^{-1}$. -/
theorem truePhiPos_expNegTestKernel (s : ℝ) :
    truePhiPos expNegTestKernel expNegScale measurable_expNegTestKernel
        isSemigroupScale_expNeg.measurable isSemigroupScale_expNeg.ae_ne_zero
        hasHausdorffWeight_expNegTestKernel s =
      ((1 : ℂ) - (s : ℂ) * Complex.I)⁻¹ := by
  rw [truePhiPos_apply]
  have heq : (fun u : ℝ ↦
      (expNegTestKernel u / ((Real.sqrt |expNegScale u| : ℝ) : ℂ)) *
        ((|expNegScale u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I)) =
      Set.indicator (Set.Ioi (0 : ℝ))
        (fun u : ℝ ↦ Complex.exp (-((1 : ℂ) - (s : ℂ) * Complex.I) * (u : ℂ))) := by
    ext u
    by_cases hu : 0 < u
    · rw [Set.indicator_of_mem hu]
      have ha_pos : 0 < expNegScale u := isSemigroupScale_expNeg.pos_of_pos hu
      have hsq : Real.sqrt |expNegScale u| = Real.exp (-u / 2) := by
        rw [abs_of_pos ha_pos, expNegScale_of_pos hu, Real.sqrt_eq_iff_mul_self_eq_of_pos
          (Real.exp_pos _)]
        rw [← Real.exp_add]
        ring_nf
      have hcpow : ((|expNegScale u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I) =
          Complex.exp (((s : ℂ) * (u : ℂ)) * Complex.I) := by
        rw [abs_of_pos ha_pos, expNegScale_of_pos hu,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'),
          ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
        congr 1
        push_cast
        ring
      rw [expNegTestKernel, Set.indicator_of_mem hu, hsq, hcpow, ← Complex.ofReal_div,
        ← Real.exp_sub, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    · have hnot : u ∉ Set.Ioi (0 : ℝ) := hu
      simp [expNegTestKernel, hnot]
  rw [heq, setIntegral_congr_fun measurableSet_Ioi (fun _ hu ↦ Set.indicator_of_mem hu _)]
  have hre : (-((1 : ℂ) - (s : ℂ) * Complex.I)).re < 0 := by simp
  have hint := integral_exp_mul_complex_Ioi hre 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div] at hint
  simpa only [neg_mul] using hint

/-- Exact negative Mellin symbol of `expNegTestKernel` on `expNegScale`:
$\widetilde{\varphi}_-(s) = 0$. -/
theorem truePhiNeg_expNegTestKernel (s : ℝ) :
    truePhiNeg expNegTestKernel expNegScale measurable_expNegTestKernel
        isSemigroupScale_expNeg.measurable isSemigroupScale_expNeg.ae_ne_zero
        hasHausdorffWeight_expNegTestKernel s = 0 := by
  rw [truePhiNeg_apply]
  have heq : Set.EqOn
      (fun u : ℝ ↦ (expNegTestKernel u / ((Real.sqrt |expNegScale u| : ℝ) : ℂ)) *
        ((|expNegScale u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I))
      (fun _ : ℝ ↦ (0 : ℂ)) (Set.Iio 0) := by
    intro u hu
    have hnot : u ∉ Set.Ioi (0 : ℝ) := not_lt.2 (le_of_lt hu)
    simp [expNegTestKernel, hnot]
  rw [setIntegral_congr_fun measurableSet_Iio heq, integral_zero]

/-- `expNegTestOp` is nonzero (non-degenerate witness in `hausdorffSemigroupSubalgebra`). -/
theorem expNegTestOp_ne_zero : expNegTestOp ≠ 0 := by
  intro h0
  let T : hausdorffSemigroupSubalgebra expNegScale isSemigroupScale_expNeg :=
    ⟨expNegTestOp, expNegTestOp_mem_hausdorffSemigroupSubalgebra⟩
  have hT0 : T = 0 := Subtype.ext h0
  have hsym := congrArg (fun S : hausdorffSemigroupSubalgebra expNegScale isSemigroupScale_expNeg ↦
    hausdorffSemigroupSymbol expNegScale isSemigroupScale_expNeg S 0 0 0) hT0
  have hT_eq : T = ⟨hausdorffOp expNegTestKernel expNegScale measurable_expNegTestKernel
      isSemigroupScale_expNeg.measurable isSemigroupScale_expNeg.ae_ne_zero
      hasHausdorffWeight_expNegTestKernel,
    (mem_hausdorffSemigroupSubalgebra_iff expNegScale isSemigroupScale_expNeg _).mpr
      (hausdorffOp_mem_hausdorffAlgebraSet _ _ _ _ _ _)⟩ :=
    Subtype.ext expNegTestOp_def
  have h00 : ((hausdorffSemigroupSymbol expNegScale isSemigroupScale_expNeg 0) 0 0 0 : ℂ) = 0 := by
    simp
  rw [hT_eq, hausdorffSemigroupSymbol_hausdorffOp, trueSymbolC₀Semigroup_apply, circulantMat_apply,
    h00] at hsym
  simp only [↓reduceIte, truePhiPosC₀Semigroup_apply, Complex.ofReal_zero] at hsym
  have hpos := truePhiPos_expNegTestKernel 0
  rw [truePhiPos_apply] at hpos
  simp only [Complex.ofReal_zero, zero_mul, sub_zero, inv_one] at hpos
  rw [hsym] at hpos
  norm_num at hpos

end ExpNegWitness

end Papers.arxiv_2306_14000

end
