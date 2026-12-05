module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaaben Kouki, Melvin Drent, Collin Drent,
   Mohamed Zied Babai, "Dedicated maintenance and repair shop control for spare parts networks",
   arXiv:2308.12640v1, https://arxiv.org/abs/2308.12640. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Queueing.PollaczekKhinchin
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Density
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.Probability.Cdf
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Age-Based Component Installation Law, Lemma 1, and Mean Installation Time

This module formalizes the opening maintenance-time probability foundations from Section 3.1 and
Section 3.2 of Kouki, Drent, Drent, and Babai, *"Dedicated maintenance and repair shop control for
spare parts networks"* (`arXiv:2308.12640v1`), on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers:

1. **Installation time laws ($Z = \min(X, Y)$ and $Z = \min(X, \tau)$)**:
   `installationLaw`, `ageTruncatedLaw`, the Dirac specialization
   `ageTruncatedLaw_eq_installationLaw_dirac`, probability-measure instances, positivity on
   $(0, \infty)$, bounded-support integrability `integrable_id_ageTruncatedLaw`, and the
   pushforward bridge `hasLaw_min_installationLaw_of_indepFun`.
2. **Lemma 1 — CDF, PDF, and repaired degenerate-threshold LST**:
   the survival and CDF identities `one_sub_cdf_installationLaw_eq`, `cdf_installationLaw_eq`, and
   `cdf_ageTruncatedLaw_eq`, derivative identity `hasDerivAt_cdf_installationLaw`, exact Lebesgue
   density `installationLaw_eq_withDensity` and `hasPDF_min_of_indepFun`, the repaired degenerate
   Laplace–Stieltjes transform formulas `serviceLaplace_ageTruncatedLaw_eq_ibp` and
   `serviceLaplace_ageTruncatedLaw_eq_of_withDensity` (including the missing boundary atom
   $e^{-s\tau}(1 - F(\tau))$), exact characterization of when the atom-free integral formula
   holds, and a concrete `expMeasure 1` counterexample to the omitted atom.
3. **Mean installation time**:
   `meanInstallationTime` and `installationRate`, Fubini proof of
   $\frac{1}{\mu} = \int_0^\tau (1 - F(x))\,dx$ (`meanInstallationTime_eq_integral_one_sub_cdf`),
   positivity for $\tau > 0$, and the Laplace–Stieltjes derivative identity
   `hasDerivAt_serviceLaplace_ageTruncatedLaw_zero`.

All proofs use only standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_12640

open MeasureTheory ProbabilityTheory Filter Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Installation Time Laws -/

section InstallationLaws

/-- The distribution of the minimum $Z = \min(X, Y)$ of two independent components with laws
$\mu_X$ and $\mu_Y$. -/
def installationLaw (μX μY : Measure ℝ) : Measure ℝ :=
  (μX.prod μY).map (fun p : ℝ × ℝ ↦ min p.1 p.2)

/-- Definitional unfolding of `installationLaw`. -/
lemma installationLaw_def (μX μY : Measure ℝ) :
    installationLaw μX μY = (μX.prod μY).map (fun p : ℝ × ℝ ↦ min p.1 p.2) := by rfl

/-- Evaluation of `installationLaw` on a measurable set. -/
@[simp, grind =]
lemma installationLaw_apply (μX μY : Measure ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    installationLaw μX μY s = (μX.prod μY) ((fun p : ℝ × ℝ ↦ min p.1 p.2) ⁻¹' s) := by
  rw [installationLaw_def, Measure.map_apply (measurable_fst.min measurable_snd) hs]

/-- The distribution of the age-truncated installation time $Z = \min(X, \tau)$ under an
age-based preventive maintenance threshold $\tau$. -/
def ageTruncatedLaw (μX : Measure ℝ) (τ : ℝ) : Measure ℝ :=
  μX.map (fun x : ℝ ↦ min x τ)

/-- Definitional unfolding of `ageTruncatedLaw`. -/
lemma ageTruncatedLaw_def (μX : Measure ℝ) (τ : ℝ) :
    ageTruncatedLaw μX τ = μX.map (fun x : ℝ ↦ min x τ) := by rfl

/-- Evaluation of `ageTruncatedLaw` on a measurable set. -/
@[simp, grind =]
lemma ageTruncatedLaw_apply (μX : Measure ℝ) (τ : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    ageTruncatedLaw μX τ s = μX ((fun x : ℝ ↦ min x τ) ⁻¹' s) := by
  rw [ageTruncatedLaw_def]
  exact Measure.map_apply (measurable_id.min measurable_const) hs

/-- Treating the deterministic threshold $\tau$ as a Dirac distribution $\delta_\tau$ recovers
`ageTruncatedLaw` from `installationLaw`. -/
theorem ageTruncatedLaw_eq_installationLaw_dirac (μX : Measure ℝ) [SFinite μX] (τ : ℝ) :
    ageTruncatedLaw μX τ = installationLaw μX (Measure.dirac τ) := by
  rw [installationLaw_def, Measure.prod_dirac,
    Measure.map_map (measurable_fst.min measurable_snd) measurable_prodMk_right,
    ageTruncatedLaw_def]
  rfl

/-- `installationLaw μX μY` is a probability measure whenever `μX` and `μY` are. -/
scoped instance isProbabilityMeasure_installationLaw (μX μY : Measure ℝ) [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] : IsProbabilityMeasure (installationLaw μX μY) := by
  rw [installationLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.min measurable_snd).aemeasurable).mpr inferInstance

/-- `ageTruncatedLaw μX τ` is a probability measure whenever `μX` is. -/
scoped instance isProbabilityMeasure_ageTruncatedLaw (μX : Measure ℝ) [IsProbabilityMeasure μX]
    (τ : ℝ) : IsProbabilityMeasure (ageTruncatedLaw μX τ) := by
  rw [ageTruncatedLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_id.min measurable_const).aemeasurable).mpr inferInstance

/-- If `μX` and `μY` assign zero mass to `(-∞, 0]`, then so does `installationLaw μX μY`. -/
theorem installationLaw_Iic_zero {μX μY : Measure ℝ} (hX : μX (Set.Iic 0) = 0)
    (hY : μY (Set.Iic 0) = 0) :
    installationLaw μX μY (Set.Iic 0) = 0 := by
  by_cases hS : SFinite μY
  · have hpre : (fun p : ℝ × ℝ ↦ min p.1 p.2) ⁻¹' Set.Iic 0 =
        (Set.Iic 0 ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Iic 0) := by
      ext p
      simp [min_le_iff]
    have h1 : (μX.prod μY) (Set.Iic 0 ×ˢ Set.univ) = 0 := by
      rw [Measure.prod_prod, hX, zero_mul]
    have h2 : (μX.prod μY) (Set.univ ×ˢ Set.Iic 0) = 0 := by
      rw [Measure.prod_prod, hY, mul_zero]
    rw [installationLaw_apply _ _ measurableSet_Iic, hpre]
    exact le_antisymm ((measure_union_le _ _).trans (by rw [h1, h2, add_zero])) bot_le
  · rw [installationLaw_def, Measure.prod_eq_zero_of_not_sfinite hS, Measure.map_zero]
    simp

/-- If `μX` assigns zero mass to `(-∞, 0]` and `0 < τ`, then `ageTruncatedLaw μX τ` assigns zero
mass to `(-∞, 0]`. -/
theorem ageTruncatedLaw_Iic_zero {μX : Measure ℝ} {τ : ℝ} (hX : μX (Set.Iic 0) = 0)
    (hτ : 0 < τ) :
    ageTruncatedLaw μX τ (Set.Iic 0) = 0 := by
  have hpre : (fun x : ℝ ↦ min x τ) ⁻¹' Set.Iic 0 = Set.Iic 0 := by
    ext x
    simp [min_le_iff, not_le.mpr hτ]
  rw [ageTruncatedLaw_apply _ _ measurableSet_Iic, hpre, hX]

/-- If `μX` assigns zero mass to `(-∞, 0)` and `0 ≤ τ`, then `ageTruncatedLaw μX τ` assigns zero
mass to `(-∞, 0)`. -/
theorem ageTruncatedLaw_Iio_zero {μX : Measure ℝ} {τ : ℝ} (hX : μX (Set.Iio 0) = 0)
    (hτ : 0 ≤ τ) :
    ageTruncatedLaw μX τ (Set.Iio 0) = 0 := by
  have hpre : (fun x : ℝ ↦ min x τ) ⁻¹' Set.Iio 0 = Set.Iio 0 := by
    ext x
    simp [min_lt_iff, not_lt.mpr hτ]
  rw [ageTruncatedLaw_apply _ _ measurableSet_Iio, hpre, hX]

/-- On a nonnegative lifetime distribution and a nonnegative threshold `τ`, the age-truncated
installation time has finite mean (`id ∈ L¹`). -/
theorem integrable_id_ageTruncatedLaw {μX : Measure ℝ} [IsProbabilityMeasure μX] {τ : ℝ}
    (hX : μX (Set.Iic 0) = 0) (hτ : 0 ≤ τ) :
    Integrable id (ageTruncatedLaw μX τ) := by
  rw [ageTruncatedLaw_def]
  refine (integrable_map_measure aestronglyMeasurable_id
    (measurable_id.min measurable_const).aemeasurable).mpr ?_
  refine Integrable.of_bound (measurable_id.min measurable_const).aestronglyMeasurable τ ?_
  have hIio : μX (Set.Iio 0) = 0 := measure_mono_null Set.Iio_subset_Iic_self hX
  have hae : ∀ᵐ x ∂μX, 0 ≤ x := by
    rw [ae_iff, show {x : ℝ | ¬ (0 : ℝ) ≤ x} = Set.Iio 0 by ext x; simp]
    exact hIio
  filter_upwards [hae] with x hx
  have hmin0 : 0 ≤ min x τ := le_min hx hτ
  have hmint : min x τ ≤ τ := min_le_right x τ
  change ‖min x τ‖ ≤ τ
  rw [Real.norm_of_nonneg hmin0]
  exact hmint

/-- Pushforward bridge: the minimum of two independent real random variables has law
`installationLaw μX μY`. -/
theorem hasLaw_min_installationLaw_of_indepFun {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ℝ} {μX μY : Measure ℝ}
    (hXY : IndepFun X Y P) (hX : HasLaw X μX P) (hY : HasLaw Y μY P) :
    HasLaw (fun ω ↦ min (X ω) (Y ω)) (installationLaw μX μY) P := by
  have hpair : HasLaw (fun ω ↦ (X ω, Y ω)) (μX.prod μY) P := hXY.hasLaw_prod hX hY
  have hmin : HasLaw ((fun p : ℝ × ℝ ↦ min p.1 p.2) ∘ fun ω ↦ (X ω, Y ω))
      ((μX.prod μY).map (fun p : ℝ × ℝ ↦ min p.1 p.2)) P :=
    HasLaw.comp (hasLaw_map (measurable_fst.min measurable_snd).aemeasurable) hpair
  rw [← installationLaw_def] at hmin
  exact hmin.congr (ae_of_all _ fun _ ↦ rfl)

/-- Pushforward bridge for a deterministic age threshold $\tau$: $\min(X, \tau)$ has law
`ageTruncatedLaw μX τ`. -/
theorem hasLaw_min_const_ageTruncatedLaw {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → ℝ} {μX : Measure ℝ} (hX : HasLaw X μX P) (τ : ℝ) :
    HasLaw (fun ω ↦ min (X ω) τ) (ageTruncatedLaw μX τ) P := by
  let g : ℝ → ℝ := fun x ↦ min x τ
  have hg : Measurable g := measurable_id.min measurable_const
  have hmin : HasLaw (g ∘ X) (μX.map g) P := HasLaw.comp (hasLaw_map hg.aemeasurable) hX
  change HasLaw (g ∘ X) (ageTruncatedLaw μX τ) P at hmin
  exact hmin.congr (ae_of_all _ fun _ ↦ rfl)

end InstallationLaws

/-! ### 2. Lemma 1: CDF, PDF, and Repaired Degenerate-Threshold LST -/

section Lemma1

/-- Survival identity for `installationLaw`:
$1 - G(z) = (1 - F(z))(1 - H(z))$. -/
theorem one_sub_cdf_installationLaw_eq (μX μY : Measure ℝ) [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] (z : ℝ) :
    1 - cdf (installationLaw μX μY) z = (1 - cdf μX z) * (1 - cdf μY z) := by
  have hpre : (fun p : ℝ × ℝ ↦ min p.1 p.2) ⁻¹' Set.Ioi z = Set.Ioi z ×ˢ Set.Ioi z := by
    ext p
    simp [lt_min_iff]
  rw [← Measure.measureReal_Ioi_eq_one_sub_cdf, ← Measure.measureReal_Ioi_eq_one_sub_cdf,
    ← Measure.measureReal_Ioi_eq_one_sub_cdf, installationLaw_def,
    MeasureTheory.map_measureReal_apply (measurable_fst.min measurable_snd) measurableSet_Ioi,
    hpre, MeasureTheory.measureReal_prod_prod]

/-- CDF identity for `installationLaw`:
$G(z) = F(z) + H(z) - F(z)H(z)$. -/
theorem cdf_installationLaw_eq (μX μY : Measure ℝ) [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] (z : ℝ) :
    cdf (installationLaw μX μY) z = cdf μX z + cdf μY z - cdf μX z * cdf μY z := by
  have h := one_sub_cdf_installationLaw_eq μX μY z
  linarith

/-- Specialization of the CDF identity to `ageTruncatedLaw μX τ`:
$G(z) = 1$ for $z \ge \tau$ and $G(z) = F(z)$ for $z < \tau$. -/
theorem cdf_ageTruncatedLaw_eq (μX : Measure ℝ) [IsProbabilityMeasure μX] (τ z : ℝ) :
    cdf (ageTruncatedLaw μX τ) z = if τ ≤ z then 1 else cdf μX z := by
  have hdirac : cdf (Measure.dirac τ) z = if τ ≤ z then 1 else 0 := by
    rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
    by_cases h : τ ≤ z
    · simp [h]
    · simp [h]
  rw [ageTruncatedLaw_eq_installationLaw_dirac, cdf_installationLaw_eq, hdirac]
  split_ifs <;> ring

/-- Derivative identity for the CDF of `installationLaw`:
$G'(z) = f(z) + h(z) - f(z)H(z) - F(z)h(z)$. -/
theorem hasDerivAt_cdf_installationLaw {μX μY : Measure ℝ} [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] {fz hz z : ℝ} (hF : HasDerivAt (cdf μX) fz z)
    (hH : HasDerivAt (cdf μY) hz z) :
    HasDerivAt (cdf (installationLaw μX μY))
      (fz + hz - fz * cdf μY z - cdf μX z * hz) z := by
  have hfun : ⇑(cdf (installationLaw μX μY)) =
      fun w ↦ cdf μX w + cdf μY w - cdf μX w * cdf μY w := by
    ext w
    exact cdf_installationLaw_eq μX μY w
  rw [hfun]
  exact ((hF.add hH).sub (hF.mul hH)).congr_deriv (by ring)

/-- Exact Lebesgue density of `installationLaw`: when `μX` and `μY` have nonnegative densities `f`
and `h` against `volume`, `installationLaw μX μY` has density
$g(z) = f(z)(1 - H(z)) + h(z)(1 - F(z)) = f(z) + h(z) - f(z)H(z) - F(z)h(z)$. -/
theorem installationLaw_eq_withDensity {μX μY : Measure ℝ} [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] {f h : ℝ → ℝ}
    (hμX : μX = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hμY : μY = volume.withDensity fun y ↦ ENNReal.ofReal (h y))
    (hfm : AEMeasurable f) (hhm : AEMeasurable h)
    (hf_nn : 0 ≤ᵐ[volume] f) (hh_nn : 0 ≤ᵐ[volume] h) :
    installationLaw μX μY = volume.withDensity fun z ↦
      ENNReal.ofReal (f z * (1 - cdf μY z) + h z * (1 - cdf μX z)) := by
  have : NullSingletonClass μX := by rw [hμX]; infer_instance
  have : NullSingletonClass μY := by rw [hμY]; infer_instance
  have hF_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (1 - cdf μX x)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub (monotone_cdf μX).measurable)
  have hH_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (1 - cdf μY x)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub (monotone_cdf μY).measurable)
  have hμY_Ici (x : ℝ) : μY (Set.Ici x) = ENNReal.ofReal (1 - cdf μY x) := by
    have hae : (Set.Ioi x : Set ℝ) =ᵐ[μY] Set.Ici x := Ioi_ae_eq_Ici
    rw [← measure_congr hae, ← MeasureTheory.ofReal_measureReal (measure_ne_top μY (Set.Ioi x)),
      Measure.measureReal_Ioi_eq_one_sub_cdf]
  have hμX_Ioi (y : ℝ) : μX (Set.Ioi y) = ENNReal.ofReal (1 - cdf μX y) := by
    rw [← MeasureTheory.ofReal_measureReal (measure_ne_top μX (Set.Ioi y)),
      Measure.measureReal_Ioi_eq_one_sub_cdf]
  ext s hs
  let S₁ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ s ∧ p.1 ≤ p.2}
  let S₂ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ∈ s ∧ p.2 < p.1}
  have hS₁m : MeasurableSet S₁ :=
    (hs.preimage measurable_fst).inter (measurableSet_le measurable_fst measurable_snd)
  have hS₂m : MeasurableSet S₂ :=
    (hs.preimage measurable_snd).inter (measurableSet_lt measurable_snd measurable_fst)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    intro p hp1 hp2
    exact not_lt_of_ge hp1.2 hp2.2
  have hpre : (fun p : ℝ × ℝ ↦ min p.1 p.2) ⁻¹' s = S₁ ∪ S₂ := by
    ext p
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq, S₁, S₂]
    rcases le_total p.1 p.2 with h12 | h21
    · simp only [min_eq_left h12, h12, and_true, not_lt_of_ge h12, and_false, or_false]
    · constructor
      · intro hp
        rcases eq_or_lt_of_le h21 with heq | hlt
        · left; exact ⟨by simpa [min_eq_right h21, heq] using hp, heq.symm.le⟩
        · right; exact ⟨by simpa [min_eq_right h21] using hp, hlt⟩
      · rintro (⟨hp1, hp2⟩ | ⟨hp1, hlt⟩)
        · have heq : p.1 = p.2 := le_antisymm hp2 h21
          simpa [min_eq_right h21, heq] using hp1
        · simpa [min_eq_right hlt.le] using hp1
  have hI₁ : (μX.prod μY) S₁ =
      ∫⁻ z in s, ENNReal.ofReal (f z * (1 - cdf μY z)) ∂volume := by
    rw [Measure.prod_apply hS₁m]
    have hcongr : (fun x ↦ μY (Prod.mk x ⁻¹' S₁)) =
        s.indicator (fun x ↦ ENNReal.ofReal (1 - cdf μY x)) := by
      ext x
      by_cases hxs : x ∈ s
      · have hmk : Prod.mk x ⁻¹' S₁ = Set.Ici x := by
          ext y; simp [S₁, hxs]
        rw [hmk, Set.indicator_of_mem hxs, hμY_Ici]
      · have hmk : Prod.mk x ⁻¹' S₁ = ∅ := by
          ext y; simp [S₁, hxs]
        rw [hmk, measure_empty, Set.indicator_of_notMem hxs]
    rw [hcongr, lintegral_indicator hs, hμX,
      setLIntegral_withDensity_eq_lintegral_mul₀ hfm.ennreal_ofReal hH_meas.aemeasurable hs]
    refine setLIntegral_congr_fun_ae hs ?_
    filter_upwards [hf_nn] with x hx _
    rw [Pi.mul_apply, ENNReal.ofReal_mul hx]
  have hI₂ : (μX.prod μY) S₂ =
      ∫⁻ z in s, ENNReal.ofReal (h z * (1 - cdf μX z)) ∂volume := by
    rw [Measure.prod_apply_symm hS₂m]
    have hcongr : (fun y ↦ μX ((fun x ↦ (x, y)) ⁻¹' S₂)) =
        s.indicator (fun y ↦ ENNReal.ofReal (1 - cdf μX y)) := by
      ext y
      by_cases hys : y ∈ s
      · have hmk : (fun x ↦ (x, y)) ⁻¹' S₂ = Set.Ioi y := by
          ext x; simp [S₂, hys]
        rw [hmk, Set.indicator_of_mem hys, hμX_Ioi]
      · have hmk : (fun x ↦ (x, y)) ⁻¹' S₂ = ∅ := by
          ext x; simp [S₂, hys]
        rw [hmk, measure_empty, Set.indicator_of_notMem hys]
    rw [hcongr, lintegral_indicator hs, hμY,
      setLIntegral_withDensity_eq_lintegral_mul₀ hhm.ennreal_ofReal hF_meas.aemeasurable hs]
    refine setLIntegral_congr_fun_ae hs ?_
    filter_upwards [hh_nn] with y hy _
    rw [Pi.mul_apply, ENNReal.ofReal_mul hy]
  have hae_sum : ∀ᵐ z ∂volume.restrict s,
      ENNReal.ofReal (f z * (1 - cdf μY z) + h z * (1 - cdf μX z)) =
        ENNReal.ofReal (f z * (1 - cdf μY z)) + ENNReal.ofReal (h z * (1 - cdf μX z)) := by
    filter_upwards [ae_restrict_of_ae hf_nn, ae_restrict_of_ae hh_nn] with z hfz hhz
    have h1 : 0 ≤ f z * (1 - cdf μY z) := mul_nonneg hfz (sub_nonneg.mpr (cdf_le_one μY z))
    have h2 : 0 ≤ h z * (1 - cdf μX z) := mul_nonneg hhz (sub_nonneg.mpr (cdf_le_one μX z))
    exact ENNReal.ofReal_add h1 h2
  have hm_lhs : AEMeasurable (fun z ↦ ENNReal.ofReal (f z * (1 - cdf μY z)))
      (volume.restrict s) :=
    (hfm.mul (measurable_const.sub (monotone_cdf μY).measurable).aemeasurable)
      |>.ennreal_ofReal.mono_measure Measure.restrict_le_self
  rw [installationLaw_apply _ _ hs, hpre, measure_union hdisj hS₂m, hI₁, hI₂,
    withDensity_apply _ hs, lintegral_congr_ae hae_sum, lintegral_add_left' hm_lhs]

/-- Pushforward PDF theorem: if $X \sim \mu_X$ and $Y \sim \mu_Y$ are independent with densities
$f$ and $h$, then $\min(X, Y)$ has a Lebesgue PDF. -/
theorem hasPDF_min_of_indepFun {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} {μX μY : Measure ℝ} [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] {f h : ℝ → ℝ} (hXY : IndepFun X Y P) (hX : HasLaw X μX P)
    (hY : HasLaw Y μY P) (hμX : μX = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hμY : μY = volume.withDensity fun y ↦ ENNReal.ofReal (h y))
    (hfm : AEMeasurable f) (hhm : AEMeasurable h)
    (hf_nn : 0 ≤ᵐ[volume] f) (hh_nn : 0 ≤ᵐ[volume] h) :
    HasPDF (fun ω ↦ min (X ω) (Y ω)) P volume := by
  have hlaw : HasLaw (fun ω ↦ min (X ω) (Y ω)) (installationLaw μX μY) P :=
    hasLaw_min_installationLaw_of_indepFun hXY hX hY
  rw [installationLaw_eq_withDensity hμX hμY hfm hhm hf_nn hh_nn] at hlaw
  have hg_meas : AEMeasurable
      (fun z ↦ ENNReal.ofReal (f z * (1 - cdf μY z) + h z * (1 - cdf μX z))) volume :=
    ((hfm.mul (measurable_const.sub (monotone_cdf μY).measurable).aemeasurable).add
      (hhm.mul (measurable_const.sub (monotone_cdf μX).measurable).aemeasurable)).ennreal_ofReal
  exact hasPDF_of_hasLaw_withDensity hg_meas hlaw

private lemma integrable_exp_neg_mul_min_of_integrableOn {μX : Measure ℝ}
    [IsProbabilityMeasure μX] {τ s : ℝ}
    (hint : IntegrableOn (fun x ↦ Real.exp (-(s * x))) (Set.Iic τ) μX) :
    Integrable (fun x : ℝ ↦ Real.exp (-(s * min x τ))) μX := by
  rw [← integrableOn_univ]
  have huniv : (Set.univ : Set ℝ) = Set.Iic τ ∪ Set.Ioi τ := by
    ext x; simp
  rw [huniv, integrableOn_union]
  refine ⟨?_, ?_⟩
  · refine hint.congr_fun (fun x hx ↦ ?_) measurableSet_Iic
    rw [min_eq_left hx]
  · have hconst : IntegrableOn (fun _ : ℝ ↦ Real.exp (-(s * τ))) (Set.Ioi τ) μX :=
      integrableOn_const
    refine hconst.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    rw [min_eq_right (Set.mem_Ioi.mp hx).le]

/-- Repaired degenerate-threshold Laplace–Stieltjes transform (set-integral form, assuming
integrability on `(-∞, τ]`):
$\mathbb{E}[e^{-s\min(X,\tau)}] = \int_{(-\infty,\tau]} e^{-sx}\,\mu_X(dx) +
e^{-s\tau}(1 - F(\tau))$. -/
theorem serviceLaplace_ageTruncatedLaw_eq_of_integrableOn {μX : Measure ℝ}
    [IsProbabilityMeasure μX] {τ s : ℝ}
    (hint : IntegrableOn (fun x ↦ Real.exp (-(s * x))) (Set.Iic τ) μX) :
    serviceLaplace (ageTruncatedLaw μX τ) s =
      (∫ x in Set.Iic τ, Real.exp (-(s * x)) ∂μX) +
        Real.exp (-(s * τ)) * (1 - cdf μX τ) := by
  have hint_min := integrable_exp_neg_mul_min_of_integrableOn hint
  have h1 : ∫ x in Set.Iic τ, Real.exp (-(s * min x τ)) ∂μX =
      ∫ x in Set.Iic τ, Real.exp (-(s * x)) ∂μX :=
    setIntegral_congr_fun measurableSet_Iic fun x hx ↦ by rw [min_eq_left hx]
  have h2 : ∫ x in Set.Ioi τ, Real.exp (-(s * min x τ)) ∂μX =
      Real.exp (-(s * τ)) * (1 - cdf μX τ) := by
    have hcongr : ∫ x in Set.Ioi τ, Real.exp (-(s * min x τ)) ∂μX =
        ∫ _ in Set.Ioi τ, Real.exp (-(s * τ)) ∂μX :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
        rw [min_eq_right (Set.mem_Ioi.mp hx).le]
    rw [hcongr, setIntegral_const, smul_eq_mul, Measure.measureReal_Ioi_eq_one_sub_cdf,
      mul_comm]
  rw [serviceLaplace_apply, ageTruncatedLaw_def]
  have hmap := integral_map (μ := μX) (φ := fun x : ℝ ↦ min x τ)
    (f := fun z : ℝ ↦ Real.exp (-(s * z)))
    (measurable_id.min measurable_const).aemeasurable
    (by fun_prop : Continuous fun z : ℝ ↦ Real.exp (-(s * z))).aestronglyMeasurable
  rw [hmap, ← integral_add_compl measurableSet_Iic hint_min, Set.compl_Iic, h1, h2]

private lemma integrableOn_exp_neg_mul_Iic_of_nonneg {μX : Measure ℝ}
    [IsProbabilityMeasure μX] (hsupp : μX (Set.Iio 0) = 0) (τ s : ℝ) :
    IntegrableOn (fun x ↦ Real.exp (-(s * x))) (Set.Iic τ) μX := by
  refine Integrable.mono' (integrable_const (max 1 (Real.exp (-(s * τ)))))
    (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-(s * x))).aestronglyMeasurable ?_
  have hae : ∀ᵐ x ∂μX.restrict (Set.Iic τ), 0 ≤ x := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff, show {x : ℝ | ¬ (0 : ℝ) ≤ x} = Set.Iio 0 by ext x; simp]
    exact hsupp
  filter_upwards [hae, ae_restrict_mem measurableSet_Iic] with x hx0 hxτ
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  rcases le_or_gt s 0 with hs | hs
  · have hmul : -(s * x) ≤ -(s * τ) := by
      have hxτ' : x ≤ τ := Set.mem_Iic.mp hxτ
      nlinarith
    exact (Real.exp_le_exp.mpr hmul).trans (le_max_right _ _)
  · have hmul : -(s * x) ≤ 0 := neg_nonpos.mpr (mul_nonneg hs.le hx0)
    exact (Real.exp_le_one_iff.mpr hmul).trans (le_max_left _ _)

/-- Repaired degenerate-threshold Laplace–Stieltjes transform for nonnegative lifetime
distributions (`μX (Set.Iio 0) = 0`) across all `τ s : ℝ`. -/
theorem serviceLaplace_ageTruncatedLaw_eq {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hsupp : μX (Set.Iio 0) = 0) (τ s : ℝ) :
    serviceLaplace (ageTruncatedLaw μX τ) s =
      (∫ x in Set.Iic τ, Real.exp (-(s * x)) ∂μX) +
        Real.exp (-(s * τ)) * (1 - cdf μX τ) :=
  serviceLaplace_ageTruncatedLaw_eq_of_integrableOn
    (integrableOn_exp_neg_mul_Iic_of_nonneg hsupp τ s)

/-- Repaired degenerate-threshold Laplace–Stieltjes transform when `μX` has density `f`:
$\mathbb{E}[e^{-s\min(X,\tau)}] = \int_0^\tau f(x)e^{-sx}\,dx + e^{-s\tau}(1 - F(\tau))$. -/
theorem serviceLaplace_ageTruncatedLaw_eq_of_withDensity {μX : Measure ℝ}
    [IsProbabilityMeasure μX] {f : ℝ → ℝ}
    (hμX : μX = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hsupp : μX (Set.Iic 0) = 0) (hfm : AEMeasurable f) (hf_nn : 0 ≤ᵐ[volume] f)
    {τ : ℝ} (hτ : 0 ≤ τ) (s : ℝ) :
    serviceLaplace (ageTruncatedLaw μX τ) s =
      (∫ x in (0 : ℝ)..τ, f x * Real.exp (-(s * x))) +
        Real.exp (-(s * τ)) * (1 - cdf μX τ) := by
  have hIio : μX (Set.Iio 0) = 0 := measure_mono_null Set.Iio_subset_Iic_self hsupp
  rw [serviceLaplace_ageTruncatedLaw_eq hIio τ s]
  congr 1
  have hIoc_eq : ∫ x in Set.Iic τ, Real.exp (-(s * x)) ∂μX =
      ∫ x in Set.Ioc 0 τ, Real.exp (-(s * x)) ∂μX := by
    have hsdiff : Set.Iic τ \ Set.Ioc 0 τ ⊆ Set.Iic 0 := by
      intro x hx
      rcases hx with ⟨hx1, hnot⟩
      by_contra hpos
      exact hnot ⟨lt_of_not_ge hpos, hx1⟩
    have hnull1 : μX (Set.Iic τ \ Set.Ioc 0 τ) = 0 := measure_mono_null hsdiff hsupp
    have hnull2 : μX (Set.Ioc 0 τ \ Set.Iic τ) = 0 := by
      have hem : Set.Ioc 0 τ \ Set.Iic τ = ∅ := Set.sdiff_eq_empty.mpr Set.Ioc_subset_Iic_self
      rw [hem, measure_empty]
    exact setIntegral_congr_set (ae_eq_set.mpr ⟨hnull1, hnull2⟩)
  rw [hIoc_eq, hμX]
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀
    (hfm.ennreal_ofReal.mono_measure Measure.restrict_le_self)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)
    (fun x ↦ Real.exp (-(s * x))) measurableSet_Ioc]
  rw [← intervalIntegral.integral_of_le hτ]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hf_nn] with x hx _
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul]

/-- Exact characterization of when the literal atom-free integral formula in Lemma 1 holds:
$\mathbb{E}[e^{-s\min(X,\tau)}] = \int_0^\tau f(x)e^{-sx}\,dx$ holds if and only if
$F(\tau) = 1$. -/
theorem serviceLaplace_ageTruncatedLaw_eq_integral_only_iff {μX : Measure ℝ}
    [IsProbabilityMeasure μX] {f : ℝ → ℝ}
    (hμX : μX = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hsupp : μX (Set.Iic 0) = 0) (hfm : AEMeasurable f) (hf_nn : 0 ≤ᵐ[volume] f)
    {τ : ℝ} (hτ : 0 ≤ τ) (s : ℝ) :
    serviceLaplace (ageTruncatedLaw μX τ) s =
      (∫ x in (0 : ℝ)..τ, f x * Real.exp (-(s * x))) ↔ cdf μX τ = 1 := by
  rw [serviceLaplace_ageTruncatedLaw_eq_of_withDensity hμX hsupp hfm hf_nn hτ s]
  have hexp : Real.exp (-(s * τ)) ≠ 0 := (Real.exp_pos _).ne'
  constructor
  · intro h
    have hmul : Real.exp (-(s * τ)) * (1 - cdf μX τ) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | h1
    · exact absurd h0 hexp
    · linarith
  · intro h1
    rw [h1, sub_self, mul_zero, add_zero]

/-- Concrete `expMeasure 1` witness showing that `expMeasure 1` satisfies all standing
assumptions of Lemma 1 and Section 3.1 yet strictly violates the paper's atom-free formula
$\int_0^\tau f(x)e^{-sx}\,dx$ at $\tau = 1, s = 0$. -/
theorem not_serviceLaplace_ageTruncatedLaw_eq_integral_only_expMeasure :
    IsProbabilityMeasure (expMeasure 1) ∧
    (expMeasure 1) (Set.Iic 0) = 0 ∧
    (expMeasure 1 = volume.withDensity fun x ↦
      ENNReal.ofReal (if 0 < x then Real.exp (-x) else 0)) ∧
    serviceLaplace (ageTruncatedLaw (expMeasure 1) 1) 0 = 1 ∧
    (∫ x in (0 : ℝ)..1,
      (if 0 < x then Real.exp (-x) else 0) * Real.exp (-(0 * x))) = 1 - Real.exp (-1) ∧
    serviceLaplace (ageTruncatedLaw (expMeasure 1) 1) 0 ≠
      ∫ x in (0 : ℝ)..1,
        (if 0 < x then Real.exp (-x) else 0) * Real.exp (-(0 * x)) := by
  have hprob : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hsupp : (expMeasure 1) (Set.Iic 0) = 0 := by
    have hae : ∀ᵐ x ∂expMeasure 1, 0 < x := ae_pos_expMeasure 1
    rw [← compl_compl (Set.Iic (0 : ℝ))]
    refine ae_iff.mp ?_
    filter_upwards [hae] with x hx
    simpa [Set.mem_Iic] using hx
  let f : ℝ → ℝ := fun x ↦ if 0 < x then Real.exp (-x) else 0
  have hdens : expMeasure 1 = volume.withDensity fun x ↦ ENNReal.ofReal (f x) := by
    rw [expMeasure_eq_withDensity]
    refine withDensity_congr_ae ?_
    have h0 : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl, Real.volume_singleton]
    filter_upwards [h0] with x hx
    have hne : x ≠ 0 := hx
    rw [exponentialPDF_eq]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : ¬ (0 ≤ x) := not_le.mpr hlt
      have h2 : ¬ (0 < x) := not_lt.mpr hlt.le
      simp [f, h1, h2]
    · simp [f, hgt, hgt.le]
  have hlap : serviceLaplace (ageTruncatedLaw (expMeasure 1) 1) 0 = 1 := by
    rw [serviceLaplace_apply]
    simp only [zero_mul, neg_zero, Real.exp_zero, integral_const, probReal_univ, smul_eq_mul,
      mul_one]
  have hint : ∫ x in (0 : ℝ)..1, f x * Real.exp (-(0 * x)) = 1 - Real.exp (-1) := by
    have hcongr : ∫ x in (0 : ℝ)..1, f x * Real.exp (-(0 * x)) =
        ∫ x in (0 : ℝ)..1, Real.exp (-x) := by
      rw [intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      simp [f, hx.1]
    rw [hcongr]
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun y ↦ -Real.exp (-y)) (Real.exp (-x)) x := fun x _ ↦ by
      have h0 := (hasDerivAt_id x).neg.exp.neg
      exact h0.congr_deriv (by simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    simp only [neg_zero, Real.exp_zero]
    ring
  have hne : serviceLaplace (ageTruncatedLaw (expMeasure 1) 1) 0 ≠
      ∫ x in (0 : ℝ)..1, f x * Real.exp (-(0 * x)) := by
    rw [hlap, hint]
    have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos _
    linarith
  exact ⟨hprob, hsupp, hdens, hlap, hint, hne⟩

private lemma ae_nonneg_of_Iio_zero {μ : Measure ℝ} (hsupp : μ (Set.Iio 0) = 0) :
    ∀ᵐ x ∂μ, 0 ≤ x := by
  rw [ae_iff, show {x : ℝ | ¬ (0 : ℝ) ≤ x} = Set.Iio 0 by ext x; simp]
  exact hsupp

private lemma ageTruncatedLaw_mem_Icc_ae {μX : Measure ℝ}
    (hsupp : μX (Set.Iio 0) = 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∀ᵐ z ∂(ageTruncatedLaw μX τ), z ∈ Set.Icc 0 τ := by
  rw [ageTruncatedLaw_def]
  have h0 : ∀ᵐ x ∂μX, (fun y : ℝ ↦ min y τ) x ∈ Set.Icc 0 τ := by
    filter_upwards [ae_nonneg_of_Iio_zero hsupp] with x hx
    exact ⟨le_min hx hτ, min_le_right x τ⟩
  exact (ae_map_iff (measurable_id.min measurable_const).aemeasurable measurableSet_Icc).mpr h0

private lemma fubini_ageTruncatedLaw_integral {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hsupp : μX (Set.Iio 0) = 0) {τ : ℝ} (hτ : 0 ≤ τ) {w : ℝ → ℝ}
    (hw : IntegrableOn w (Set.Ioo 0 τ) volume) :
    (∫ z, (∫ y in Set.Ioo 0 z, w y) ∂(ageTruncatedLaw μX τ)) =
      ∫ y in (0 : ℝ)..τ, w y * (1 - cdf μX y) := by
  let ν : Measure ℝ := volume.restrict (Set.Ioo 0 τ)
  have : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  let F : ℝ × ℝ → ℝ := fun p ↦ if p.2 < p.1 then w p.2 else 0
  have hF_meas : AEStronglyMeasurable F ((ageTruncatedLaw μX τ).prod ν) := by
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
    have hSm : MeasurableSet S := measurableSet_lt measurable_snd measurable_fst
    have hF_eq : F = S.indicator (fun p ↦ w p.2) := by
      ext p
      simp [F, S, Set.indicator_apply]
    rw [hF_eq]
    exact (hw.aestronglyMeasurable.comp_snd).indicator hSm
  have hF_int : Integrable F ((ageTruncatedLaw μX τ).prod ν) := by
    have hW_int : Integrable (fun p : ℝ × ℝ ↦ ‖w p.2‖) ((ageTruncatedLaw μX τ).prod ν) :=
      hw.integrable.norm.comp_snd (ageTruncatedLaw μX τ)
    refine hW_int.mono' hF_meas (ae_of_all _ fun p ↦ ?_)
    dsimp only [F]
    split_ifs
    · exact le_rfl
    · simp
  have hL : (∫ z, (∫ y, F (z, y) ∂ν) ∂(ageTruncatedLaw μX τ)) =
      ∫ z, (∫ y in Set.Ioo 0 z, w y) ∂(ageTruncatedLaw μX τ) := by
    refine integral_congr_ae ?_
    filter_upwards [ageTruncatedLaw_mem_Icc_ae hsupp hτ] with z hz
    have hsub : Set.Ioo 0 z ⊆ Set.Ioo 0 τ := Set.Ioo_subset_Ioo_right hz.2
    have h_ae : (fun y ↦ F (z, y)) =ᵐ[ν] (Set.Ioo 0 z).indicator w := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      by_cases hlt : y < z
      · simp [F, hlt, hy.1]
      · simp [F, hlt]
    rw [integral_congr_ae h_ae, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr hsub]
  have hR : (∫ y, (∫ z, F (z, y) ∂(ageTruncatedLaw μX τ)) ∂ν) =
      ∫ y in (0 : ℝ)..τ, w y * (1 - cdf μX y) := by
    rw [intervalIntegral.integral_of_le hτ, ← restrict_Ioo_eq_restrict_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hcongr : (fun z ↦ F (z, y)) = (Set.Ioi y).indicator (fun _ ↦ w y) := by
      ext z
      by_cases hlt : y < z
      · simp [F, hlt]
      · simp [F, hlt]
    have hIoi_eq : (ageTruncatedLaw μX τ).real (Set.Ioi y) = 1 - cdf μX y := by
      rw [Measure.measureReal_Ioi_eq_one_sub_cdf, cdf_ageTruncatedLaw_eq,
        ite_eq_right (not_le.mpr hy.2)]
    rw [hcongr, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul,
      hIoi_eq, mul_comm]
  rw [← hL, ← hR]
  exact integral_integral_swap (f := fun z y ↦ F (z, y)) hF_int

/-- Integration-by-parts formula for `serviceLaplace (ageTruncatedLaw μX τ)`:
$\mathbb{E}[e^{-s\min(X,\tau)}] = 1 - s \int_0^\tau e^{-sx}(1 - F(x))\,dx$. -/
theorem serviceLaplace_ageTruncatedLaw_eq_ibp {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hsupp : μX (Set.Iio 0) = 0) {τ : ℝ} (hτ : 0 ≤ τ) (s : ℝ) :
    serviceLaplace (ageTruncatedLaw μX τ) s =
      1 - s * ∫ x in (0 : ℝ)..τ, Real.exp (-(s * x)) * (1 - cdf μX x) := by
  let w : ℝ → ℝ := fun y ↦ (-s) * Real.exp (-(s * y))
  have hw_int : IntegrableOn w (Set.Ioo 0 τ) volume :=
    (Continuous.integrableOn_Icc (by fun_prop) : IntegrableOn w (Set.Icc 0 τ) volume).mono_set
      Set.Ioo_subset_Icc_self
  have hfub := fubini_ageTruncatedLaw_integral hsupp hτ hw_int
  have hderiv : ∀ z ∈ Set.Icc 0 τ, ∫ y in Set.Ioo 0 z, w y = Real.exp (-(s * z)) - 1 := by
    intro z hz
    rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hz.1]
    have hd : ∀ x ∈ Set.uIcc 0 z,
        HasDerivAt (fun y ↦ Real.exp (-(s * y))) (w x) x := fun x _ ↦ by
      have h0 := ((hasDerivAt_id x).const_mul (-s)).exp
      have h0' : HasDerivAt (fun y ↦ Real.exp (-(s * y)))
          (Real.exp (-(s * x)) * -s) x := by
        simpa [neg_mul] using h0
      exact h0'.congr_deriv (by simp [w, mul_comm])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 z)]
    simp
  have hL : ∫ z, (∫ y in Set.Ioo 0 z, w y) ∂(ageTruncatedLaw μX τ) =
      serviceLaplace (ageTruncatedLaw μX τ) s - 1 := by
    have hint1 : Integrable (fun z ↦ Real.exp (-(s * z))) (ageTruncatedLaw μX τ) := by
      refine Integrable.mono' (integrable_const (max 1 (Real.exp (-(s * τ)))))
        (by fun_prop : Continuous fun z : ℝ ↦ Real.exp (-(s * z))).aestronglyMeasurable ?_
      filter_upwards [ageTruncatedLaw_mem_Icc_ae hsupp hτ] with z hz
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      rcases le_or_gt s 0 with hs | hs
      · exact (Real.exp_le_exp.mpr (by nlinarith [hz.2])).trans (le_max_right _ _)
      · exact (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs.le hz.1))).trans
          (le_max_left _ _)
    have hcongr : ∫ z, (∫ y in Set.Ioo 0 z, w y) ∂(ageTruncatedLaw μX τ) =
        ∫ z, (Real.exp (-(s * z)) - 1) ∂(ageTruncatedLaw μX τ) := by
      refine integral_congr_ae ?_
      filter_upwards [ageTruncatedLaw_mem_Icc_ae hsupp hτ] with z hz
      exact hderiv z hz
    rw [hcongr, integral_sub hint1 (integrable_const 1), integral_const, probReal_univ,
      one_smul, serviceLaplace_apply]
  have hR : ∫ y in (0 : ℝ)..τ, w y * (1 - cdf μX y) =
      (-s) * ∫ x in (0 : ℝ)..τ, Real.exp (-(s * x)) * (1 - cdf μX x) := by
    have hmul : (fun y ↦ w y * (1 - cdf μX y)) =
        fun y ↦ (-s) * (Real.exp (-(s * y)) * (1 - cdf μX y)) := by
      ext y; simp [w, mul_assoc]
    rw [hmul, intervalIntegral.integral_const_mul]
  rw [hL, hR] at hfub
  linarith

end Lemma1

/-! ### 3. Mean Installation Time -/

section MeanInstallationTime

/-- The mean installation time $\frac{1}{\mu} = \mathbb{E}[\min(X, \tau)]$ of a component under
lifetime law `μX` and age threshold `τ`. -/
def meanInstallationTime (μX : Measure ℝ) (τ : ℝ) : ℝ :=
  ∫ z, z ∂(ageTruncatedLaw μX τ)

/-- Definitional unfolding of `meanInstallationTime`. -/
lemma meanInstallationTime_def (μX : Measure ℝ) (τ : ℝ) :
    meanInstallationTime μX τ = ∫ z, z ∂(ageTruncatedLaw μX τ) := by rfl

/-- Pointwise evaluation of `meanInstallationTime`. -/
@[simp, grind =]
lemma meanInstallationTime_apply (μX : Measure ℝ) (τ : ℝ) :
    meanInstallationTime μX τ = ∫ z, z ∂(ageTruncatedLaw μX τ) := by rfl

/-- The installation rate $\mu = (\mathbb{E}[\min(X, \tau)])^{-1}$. -/
def installationRate (μX : Measure ℝ) (τ : ℝ) : ℝ :=
  (meanInstallationTime μX τ)⁻¹

/-- Definitional unfolding of `installationRate`. -/
lemma installationRate_def (μX : Measure ℝ) (τ : ℝ) :
    installationRate μX τ = (meanInstallationTime μX τ)⁻¹ := by rfl

/-- Pointwise evaluation of `installationRate`. -/
@[simp, grind =]
lemma installationRate_apply (μX : Measure ℝ) (τ : ℝ) :
    installationRate μX τ = (meanInstallationTime μX τ)⁻¹ := by rfl

/-- Equation `\eqref{meanInstall}`:
$\frac{1}{\mu} = \int_0^\tau (1 - F(x))\,dx$ for any nonnegative lifetime distribution `μX`
(`μX (Set.Iio 0) = 0`) and `0 ≤ τ`. -/
theorem meanInstallationTime_eq_integral_one_sub_cdf {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hsupp : μX (Set.Iio 0) = 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    meanInstallationTime μX τ = ∫ x in (0 : ℝ)..τ, (1 - cdf μX x) := by
  have hw_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioo 0 τ) volume :=
    integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hfub := fubini_ageTruncatedLaw_integral hsupp hτ hw_int
  have hL : ∫ z, (∫ _y in Set.Ioo 0 z, (1 : ℝ)) ∂(ageTruncatedLaw μX τ) =
      meanInstallationTime μX τ := by
    rw [meanInstallationTime_apply]
    refine integral_congr_ae ?_
    filter_upwards [ageTruncatedLaw_mem_Icc_ae hsupp hτ] with z hz
    rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hz.1), sub_zero]
  have hR : ∫ y in (0 : ℝ)..τ, (1 : ℝ) * (1 - cdf μX y) = ∫ x in (0 : ℝ)..τ, (1 - cdf μX x) := by
    simp
  rw [hL, hR] at hfub
  exact hfub

/-- Positivity of the mean installation time $\frac{1}{\mu} > 0$ and installation rate $\mu > 0$
whenever `μX (Set.Iic 0) = 0` and `0 < τ`. -/
theorem meanInstallationTime_pos {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hsupp : μX (Set.Iic 0) = 0) {τ : ℝ} (hτ : 0 < τ) :
    0 < meanInstallationTime μX τ ∧ 0 < installationRate μX τ := by
  have hIio : μX (Set.Iio 0) = 0 := measure_mono_null Set.Iio_subset_Iic_self hsupp
  rw [meanInstallationTime_eq_integral_one_sub_cdf hIio hτ.le]
  have hF0 : cdf μX 0 = 0 := by
    rw [cdf_eq_real, measureReal_eq_zero_iff]
    exact hsupp
  have hrc : ContinuousWithinAt (cdf μX) (Set.Ici 0) 0 := (cdf μX).right_continuous 0
  have hlt : ∀ᶠ x in 𝓝[Set.Ici 0] 0, cdf μX x < 1 / 2 :=
    hrc.tendsto.eventually (Iio_mem_nhds (by linarith [hF0]))
  rw [eventually_nhdsWithin_iff] at hlt
  obtain ⟨ε, hε, hmem⟩ := Metric.mem_nhds_iff.mp hlt
  let δ : ℝ := min τ (ε / 2)
  have hδ_pos : 0 < δ := lt_min hτ (half_pos hε)
  have hδ_lt_τ : δ ≤ τ := min_le_left _ _
  have hsub_pos : ∀ x ∈ Set.Ioo 0 δ, 0 < 1 - cdf μX x := by
    intro x hx
    have hx_mem : x ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hx.1.le]
      exact hx.2.trans_le ((min_le_right _ _).trans_lt (half_lt_self hε)).le
    have hx_cdf : cdf μX x < 1 / 2 := hmem hx_mem hx.1.le
    linarith
  have hanti : Antitone (fun x ↦ 1 - cdf μX x) := fun a b hab ↦
    sub_le_sub_left (monotone_cdf μX hab) 1
  have hint_pos : 0 < ∫ x in (0 : ℝ)..τ, (1 - cdf μX x) := by
    rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun x ↦ sub_nonneg.mpr (cdf_le_one μX x)) hanti.intervalIntegrable]
    refine ⟨hτ, ?_⟩
    have hIoo_sub : Set.Ioo 0 δ ⊆ Function.support (fun x ↦ 1 - cdf μX x) ∩ Set.Ioc 0 τ := by
      intro x hx
      refine ⟨Function.mem_support.mpr (hsub_pos x hx).ne', ⟨hx.1, hx.2.le.trans hδ_lt_τ⟩⟩
    refine lt_of_lt_of_le ?_ (measure_mono hIoo_sub)
    rw [Real.volume_Ioo, ENNReal.ofReal_pos]
    linarith
  refine ⟨hint_pos, ?_⟩
  rw [installationRate_apply, inv_pos, meanInstallationTime_eq_integral_one_sub_cdf hIio hτ.le]
  exact hint_pos

/-- Derivative of the installation-time Laplace–Stieltjes transform at `0`:
$\left.\frac{\mathrm{d}}{\mathrm{d}s} G^*(s)\right|_{s=0} = -\mathbb{E}[\min(X, \tau)]$. -/
theorem hasDerivAt_serviceLaplace_ageTruncatedLaw_zero {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hsupp : μX (Set.Iio 0) = 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    HasDerivAt (serviceLaplace (ageTruncatedLaw μX τ)) (-meanInstallationTime μX τ) 0 := by
  let ν := ageTruncatedLaw μX τ
  let F : ℝ → ℝ → ℝ := fun s z ↦ Real.exp (-(s * z))
  let F' : ℝ → ℝ → ℝ := fun s z ↦ (-z) * Real.exp (-(s * z))
  have hF_meas : ∀ᶠ s in 𝓝 (0 : ℝ), AEStronglyMeasurable (F s) ν :=
    Eventually.of_forall fun s ↦
      (by fun_prop : Continuous fun z : ℝ ↦ Real.exp (-(s * z))).aestronglyMeasurable
  have hF_int : Integrable (F 0) ν := by
    simp [F]
  have hF'_meas : AEStronglyMeasurable (F' 0) ν :=
    (by fun_prop : Continuous fun z : ℝ ↦ (-z) * Real.exp (-(0 * z))).aestronglyMeasurable
  let bound : ℝ → ℝ := fun _z ↦ τ * Real.exp τ
  have h_bound : ∀ᵐ z ∂ν, ∀ s ∈ Metric.ball (0 : ℝ) 1, ‖F' s z‖ ≤ bound z := by
    filter_upwards [ageTruncatedLaw_mem_Icc_ae hsupp hτ] with z hz s hs
    have hs1 : |s| ≤ 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using (Metric.mem_ball.mp hs).le
    have hsz : -(s * z) ≤ τ := by
      have h1 : -(s * z) ≤ |s| * z := by
        rw [← neg_mul]
        exact mul_le_mul_of_nonneg_right (neg_le_abs s) hz.1
      exact h1.trans (by nlinarith [hz.1, hz.2, hs1])
    dsimp only [F', bound]
    rw [norm_mul, norm_neg, Real.norm_of_nonneg hz.1,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul hz.2 (Real.exp_le_exp.mpr hsz) (Real.exp_pos _).le hτ
  have h_diff : ∀ᵐ z ∂ν, ∀ s ∈ Metric.ball (0 : ℝ) 1, HasDerivAt (F · z) (F' s z) s := by
    filter_upwards with z s _
    have hd := ((hasDerivAt_id s).mul_const z).neg.exp
    refine hd.congr_deriv ?_
    simp [F', mul_comm]
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) hF_meas hF_int hF'_meas h_bound
    (integrable_const _) h_diff).2
  have hfun_eq : (fun s ↦ ∫ z, F s z ∂ν) = serviceLaplace (ageTruncatedLaw μX τ) := by
    ext s
    exact (serviceLaplace_apply (ageTruncatedLaw μX τ) s).symm
  have hval_eq : ∫ z, F' 0 z ∂ν = -meanInstallationTime μX τ := by
    simp only [F', zero_mul, neg_zero, Real.exp_zero, mul_one]
    rw [integral_neg, meanInstallationTime_apply]
  rw [hfun_eq, hval_eq] at hmain
  exact hmain

end MeanInstallationTime

end Papers.arxiv_2308_12640
