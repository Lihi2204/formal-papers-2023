module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Liang, Venugopal V. Veeravalli,
   "Quickest Change Detection With Post-Change Density Estimation", arXiv:2311.15128,
   https://arxiv.org/abs/2311.15128, DOI: https://doi.org/10.1109/tit.2024.3418379. Original
   paper copyright (c) 2024 Yuchen Liang, Venugopal V. Veeravalli, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15128.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.EssSup

import Mathlib.Probability.ConditionalExpectation

/-!
# Conditional `ℝ≥0∞` Expectation, Lorden's WADD, False Alarm Class, and Asymptotic Orders

Extended-nonnegative conditional expectation `condExpENNReal` with tower, monotonicity,
essential-supremum variational identity, independence invariance, and Bochner bridge, together with
Lorden's worst-case average detection delay (`wadd`, `waddParam`), false alarm rate
(`falseAlarmRate`, `falseAlarmClass`), minimax delay (`minimaxWADD`), and Landau asymptotic
relations (`Asymptotics.IsEquivalent`, `IsThetaAt`).

## Main declarations

* `Papers.arxiv_2311_15128.condExpENNReal`,
  `Papers.arxiv_2311_15128.setLIntegral_condExpENNReal`,
  `Papers.arxiv_2311_15128.essSup_condExpENNReal_eq_sSup`,
  `Papers.arxiv_2311_15128.essSup_condExpENNReal_of_indep`,
  `Papers.arxiv_2311_15128.condExpENNReal_ae_eq_ofReal_condExp`.
* `Papers.arxiv_2311_15128.postChangeDelay`, `Papers.arxiv_2311_15128.wadd`,
  `Papers.arxiv_2311_15128.waddParam`, `Papers.arxiv_2311_15128.lintegral_le_wadd`,
  `Papers.arxiv_2311_15128.falseAlarmRate`, `Papers.arxiv_2311_15128.falseAlarmClass`,
  `Papers.arxiv_2311_15128.minimaxWADD`.
* `Papers.arxiv_2311_15128.isEquivalent_of_sandwich`, `Papers.arxiv_2311_15128.IsThetaAt`.

## Source correspondence

From `main.tex`:

* `\label{sec:qcd_loo}` (lines 310–316): `Asymptotics.IsEquivalent`, `IsThetaAt`.
* `\label{prob_def}`,
  `\label{eq:opt_prob_alph}` (lines 320–365): `postChangeDelay`, `wadd`, `waddParam`,
  `falseAlarmRate`, `falseAlarmClass`, `minimaxWADD`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_15128

local notation "ObsSpace " d:arg => EuclideanSpace ℝ (Fin d)
local notation "TrajSpace " d:arg => ℕ → EuclideanSpace ℝ (Fin d)

section CondExpENNReal

private lemma iSup_min_natCast_ennreal (y : ℝ≥0∞) : (⨆ N : ℕ, min y (N : ℝ≥0∞)) = y := by
  refine le_antisymm (iSup_le fun _ ↦ min_le_left y _) ?_
  rcases eq_or_ne y ⊤ with rfl | hy
  · rw [top_le_iff, iSup_eq_top]; intro b hb
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hb.ne; exact ⟨N, by rwa [min_eq_right le_top]⟩
  · obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hy; exact le_iSup_of_le N (min_eq_left hN.le).ge

private lemma integrable_toReal_min_natCast {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsFiniteMeasure P] {Y : Ω → ℝ≥0∞} (hY : Measurable Y) (N : ℕ) :
    Integrable (fun ω ↦ (min (Y ω) (N : ℝ≥0∞)).toReal) P := by
  refine Integrable.of_bound (hY.min measurable_const).ennreal_toReal.aestronglyMeasurable (N : ℝ)
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, ← ENNReal.toReal_natCast N]
  exact ENNReal.toReal_mono (ENNReal.natCast_ne_top N) (min_le_right (Y ω) _)

/-- Monotone-truncation conditional expectation of `Y : Ω → ℝ≥0∞` given `m` under `P`. -/
noncomputable def condExpENNReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (m : MeasurableSpace Ω) (Y : Ω → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ :=
  ⨆ N : ℕ, ENNReal.ofReal (P[fun ω' ↦ (min (Y ω') (N : ℝ≥0∞)).toReal | m] ω)

theorem condExpENNReal_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (m : MeasurableSpace Ω) (Y : Ω → ℝ≥0∞) (ω : Ω) :
    condExpENNReal P m Y ω =
      ⨆ N : ℕ, ENNReal.ofReal (P[fun ω' ↦ (min (Y ω') (N : ℝ≥0∞)).toReal | m] ω) := rfl

/-- `condExpENNReal P m Y` is measurable with respect to `m`. -/
theorem measurable_condExpENNReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (m : MeasurableSpace Ω) (Y : Ω → ℝ≥0∞) :
    Measurable[m] (condExpENNReal P m Y) :=
  Measurable.iSup fun N ↦
    (stronglyMeasurable_condExp (μ := P) (m := m)
      (f := fun ω' ↦ (min (Y ω') (N : ℝ≥0∞)).toReal)).measurable.ennreal_ofReal

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Set-lintegral identity `∫⁻ ω in A, condExpENNReal P m Y ω ∂P = ∫⁻ ω in A, Y ω ∂P` for
`m`-measurable `A`. -/
theorem setLIntegral_condExpENNReal [IsFiniteMeasure P] (hm : m ≤ mΩ) {Y : Ω → ℝ≥0∞}
    (hY : Measurable Y) {A : Set Ω} (hA : MeasurableSet[m] A) :
    ∫⁻ ω in A, condExpENNReal P m Y ω ∂P = ∫⁻ ω in A, Y ω ∂P := by
  let YN : ℕ → Ω → ℝ := fun N ω ↦ (min (Y ω) (N : ℝ≥0∞)).toReal
  let gN : ℕ → Ω → ℝ := fun N ↦ P[YN N | m]
  have hint (N : ℕ) : Integrable (YN N) P := integrable_toReal_min_natCast P hY N
  have hg_nn (N : ℕ) : 0 ≤ᵐ[P] gN N :=
    condExp_nonneg (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
  have hg_mono_pair : ∀ ⦃i j : ℕ⦄, i ≤ j → gN i ≤ᵐ[P] gN j := fun i j hij ↦
    condExp_mono (hint i) (hint j) (ae_of_all _ fun _ ↦
      ENNReal.toReal_mono (ne_top_of_le_ne_top (ENNReal.natCast_ne_top j) (min_le_right _ _))
        (min_le_min_left _ (Nat.cast_le.mpr hij)))
  have hae_pair (i j : ℕ) : ∀ᵐ ω ∂P, i ≤ j → ENNReal.ofReal (gN i ω) ≤ ENNReal.ofReal (gN j ω) := by
    by_cases hij : i ≤ j
    · filter_upwards [hg_mono_pair hij] with _ hω _ using ENNReal.ofReal_le_ofReal hω
    · exact ae_of_all _ fun _ h ↦ absurd h hij
  have hae_mono : ∀ᵐ ω ∂P.restrict A, Monotone (fun N : ℕ ↦ ENNReal.ofReal (gN N ω)) :=
    ae_restrict_of_ae ((ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hae_pair i)).mono
      fun _ h i j hij ↦ h i j hij)
  have hm_gN (N : ℕ) : Measurable (fun ω ↦ ENNReal.ofReal (gN N ω)) :=
    ((stronglyMeasurable_condExp (μ := P) (m := m) (f := YN N)).mono hm).measurable.ennreal_ofReal
  calc ∫⁻ ω in A, condExpENNReal P m Y ω ∂P
      = ⨆ N : ℕ, ∫⁻ ω in A, ENNReal.ofReal (gN N ω) ∂P :=
        lintegral_iSup' (fun N ↦ (hm_gN N).aemeasurable) hae_mono
    _ = ⨆ N : ℕ, ∫⁻ ω in A, min (Y ω) (N : ℝ≥0∞) ∂P := by
        refine iSup_congr fun N ↦ ?_
        rw [← ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn
            (ae_restrict_of_ae (hg_nn N)),
          setIntegral_condExp hm (hint N) hA,
          ofReal_integral_eq_lintegral_ofReal (hint N).integrableOn
            (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
        exact setLIntegral_congr_fun (hm A hA) fun _ _ ↦ ENNReal.ofReal_toReal
          (ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) (min_le_right _ _))
    _ = ∫⁻ ω in A, (⨆ N : ℕ, min (Y ω) (N : ℝ≥0∞)) ∂P :=
        (lintegral_iSup (fun N ↦ hY.min measurable_const)
          fun _ _ hij _ ↦ min_le_min_left _ (Nat.cast_le.mpr hij)).symm
    _ = ∫⁻ ω in A, Y ω ∂P := lintegral_congr fun ω ↦ iSup_min_natCast_ennreal (Y ω)

/-- Full-space tower identity `∫⁻ ω, condExpENNReal P m Y ω ∂P = ∫⁻ ω, Y ω ∂P`. -/
theorem lintegral_condExpENNReal [IsFiniteMeasure P] (hm : m ≤ mΩ) {Y : Ω → ℝ≥0∞}
    (hY : Measurable Y) : ∫⁻ ω, condExpENNReal P m Y ω ∂P = ∫⁻ ω, Y ω ∂P := by
  simpa only [Measure.restrict_univ] using
    setLIntegral_condExpENNReal hm hY (@MeasurableSet.univ _ m)

/-- Almost-everywhere monotonicity of `condExpENNReal` under `Y₁ ≤ᵐ[P] Y₂`. -/
theorem condExpENNReal_mono_ae [IsFiniteMeasure P] {Y₁ Y₂ : Ω → ℝ≥0∞}
    (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂) (hle : Y₁ ≤ᵐ[P] Y₂) :
    condExpENNReal P m Y₁ ≤ᵐ[P] condExpENNReal P m Y₂ := by
  have hstep (N : ℕ) :
      P[fun ω' ↦ (min (Y₁ ω') (N : ℝ≥0∞)).toReal | m] ≤ᵐ[P]
        P[fun ω' ↦ (min (Y₂ ω') (N : ℝ≥0∞)).toReal | m] :=
    condExp_mono (integrable_toReal_min_natCast P hY₁ N) (integrable_toReal_min_natCast P hY₂ N)
      (hle.mono fun _ hω ↦ ENNReal.toReal_mono
        (ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) (min_le_right _ _))
        (min_le_min_right _ hω))
  filter_upwards [ae_all_iff.mpr hstep] with _ hω
  exact iSup_mono fun N ↦ ENNReal.ofReal_le_ofReal (hω N)

/-- Essential-supremum monotonicity of `condExpENNReal` under `Y₁ ≤ᵐ[P] Y₂`. -/
theorem essSup_condExpENNReal_mono_ae [IsFiniteMeasure P]
    {Y₁ Y₂ : Ω → ℝ≥0∞} (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂) (hle : Y₁ ≤ᵐ[P] Y₂) :
    essSup (condExpENNReal P m Y₁) P ≤ essSup (condExpENNReal P m Y₂) P :=
  essSup_mono_ae (condExpENNReal_mono_ae hY₁ hY₂ hle)

/-- Set-average variational identity for `essSup (condExpENNReal P m Y) P`: on a probability space
`(Ω, P)` with `m ≤ mΩ` and measurable `Y`, the essential supremum of `condExpENNReal P m Y` equals
the supremum of `(∫⁻ ω in A, Y ω ∂P) / P A` over `m`-measurable events `A` with `P A ≠ 0`. -/
theorem essSup_condExpENNReal_eq_sSup [IsProbabilityMeasure P] (hm : m ≤ mΩ) {Y : Ω → ℝ≥0∞}
    (hY : Measurable Y) :
    essSup (condExpENNReal P m Y) P =
      sSup {r : ℝ≥0∞ | ∃ A : Set Ω, MeasurableSet[m] A ∧ P A ≠ 0 ∧
        r = (∫⁻ ω in A, Y ω ∂P) / P A} := by
  let Z := condExpENNReal P m Y
  let S : Set ℝ≥0∞ :=
    {r : ℝ≥0∞ | ∃ A : Set Ω, MeasurableSet[m] A ∧ P A ≠ 0 ∧ r = (∫⁻ ω in A, Y ω ∂P) / P A}
  change essSup Z P = sSup S; refine le_antisymm ?_ ?_
  · by_contra! hlt; obtain ⟨c, hsc, hcz⟩ := exists_between hlt
    let A : Set Ω := {ω | c < Z ω}
    have hA_meas : MeasurableSet[m] A :=
      measurableSet_lt measurable_const (measurable_condExpENNReal P m Y)
    have hPA_ne0 : P A ≠ 0 := fun h0 ↦ hcz.not_ge <| essSup_le_of_ae_le c <| by
      rw [EventuallyLE, ae_iff]; simpa [A, not_le] using h0
    have hmul : c * P A ≤ ∫⁻ ω in A, Y ω ∂P :=
      (setLIntegral_const A c).symm.trans_le <|
        (setLIntegral_mono' (hm A hA_meas) fun _ hω ↦ le_of_lt hω).trans_eq
          (setLIntegral_condExpENNReal hm hY hA_meas)
    have hmem : (∫⁻ ω in A, Y ω ∂P) / P A ∈ S := ⟨A, hA_meas, hPA_ne0, rfl⟩
    exact hsc.not_ge (((ENNReal.le_div_iff_mul_le (.inl hPA_ne0)
      (.inl (measure_ne_top P A))).mpr hmul).trans (le_sSup hmem))
  · refine sSup_le ?_; rintro _ ⟨A, hA_meas, hPA_ne0, rfl⟩
    rw [ENNReal.div_le_iff_le_mul (.inl hPA_ne0) (.inl (measure_ne_top P A)),
      ← setLIntegral_condExpENNReal hm hY hA_meas, ← setLIntegral_const]
    exact lintegral_mono_ae (ae_restrict_of_ae (ENNReal.ae_le_essSup Z))

/-- Subadditivity of `essSup (condExpENNReal P m ·) P` for measurable `Y₁, Y₂ : Ω → ℝ≥0∞`. -/
theorem essSup_condExpENNReal_add_le [IsProbabilityMeasure P] (hm : m ≤ mΩ) {Y₁ Y₂ : Ω → ℝ≥0∞}
    (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂) :
    essSup (condExpENNReal P m (fun ω ↦ Y₁ ω + Y₂ ω)) P ≤
      essSup (condExpENNReal P m Y₁) P + essSup (condExpENNReal P m Y₂) P := by
  have hY12 : Measurable (fun ω ↦ Y₁ ω + Y₂ ω) := hY₁.add hY₂
  rw [essSup_condExpENNReal_eq_sSup hm hY12]; refine sSup_le ?_
  rintro _ ⟨A, hA_meas, hPA_ne0, rfl⟩
  rw [lintegral_add_left hY₁, ENNReal.add_div]; refine add_le_add ?_ ?_
  · rw [essSup_condExpENNReal_eq_sSup hm hY₁]
    exact le_sSup (mem_ofPred_eq.mpr ⟨A, hA_meas, hPA_ne0, rfl⟩)
  · rw [essSup_condExpENNReal_eq_sSup hm hY₂]
    exact le_sSup (mem_ofPred_eq.mpr ⟨A, hA_meas, hPA_ne0, rfl⟩)

/-- At `⊥` on a probability space, `condExpENNReal P ⊥ Y` equals `∫⁻ ω', Y ω' ∂P` everywhere. -/
theorem condExpENNReal_bot [IsProbabilityMeasure P] {Y : Ω → ℝ≥0∞} (hY : Measurable Y) (ω : Ω) :
    condExpENNReal P ⊥ Y ω = ∫⁻ ω', Y ω' ∂P := by
  rw [condExpENNReal_def]
  calc (⨆ N : ℕ, ENNReal.ofReal (P[fun ω' ↦ (min (Y ω') (N : ℝ≥0∞)).toReal | ⊥] ω))
      = ⨆ N : ℕ, ∫⁻ ω', min (Y ω') (N : ℝ≥0∞) ∂P := by
        refine iSup_congr fun N ↦ ?_
        rw [condExp_bot, ofReal_integral_eq_lintegral_ofReal
          (integrable_toReal_min_natCast P hY N) (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
        exact lintegral_congr fun _ ↦ ENNReal.ofReal_toReal
          (ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) (min_le_right _ _))
    _ = ∫⁻ ω', (⨆ N : ℕ, min (Y ω') (N : ℝ≥0∞)) ∂P :=
        (lintegral_iSup (fun N ↦ hY.min measurable_const)
          fun _ _ hij _ ↦ min_le_min_left _ (Nat.cast_le.mpr hij)).symm
    _ = ∫⁻ ω', Y ω' ∂P := lintegral_congr fun ω' ↦ iSup_min_natCast_ennreal (Y ω')

/-- At `⊥` on a probability space, `essSup (condExpENNReal P ⊥ Y) P = ∫⁻ ω, Y ω ∂P`. -/
theorem essSup_condExpENNReal_bot [IsProbabilityMeasure P] {Y : Ω → ℝ≥0∞} (hY : Measurable Y) :
    essSup (condExpENNReal P ⊥ Y) P = ∫⁻ ω, Y ω ∂P := by
  rw [show condExpENNReal P ⊥ Y = fun _ ↦ ∫⁻ ω', Y ω' ∂P from funext (condExpENNReal_bot hY)]
  exact essSup_const' _

/-- When `Y` is independent of `m`, `condExpENNReal P m Y =ᵐ[P] fun _ ↦ ∫⁻ ω', Y ω' ∂P`. -/
theorem condExpENNReal_ae_eq_lintegral_of_indep [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {Y : Ω → ℝ≥0∞} (hY : Measurable Y)
    (hind : Indep m (MeasurableSpace.comap Y inferInstance) P) :
    condExpENNReal P m Y =ᵐ[P] fun _ ↦ ∫⁻ ω', Y ω' ∂P := by
  have hstep (N : ℕ) :
      P[fun ω' ↦ (min (Y ω') (N : ℝ≥0∞)).toReal | m] =ᵐ[P]
        P[fun ω' ↦ (min (Y ω') (N : ℝ≥0∞)).toReal | ⊥] := by
    have hfN : StronglyMeasurable[MeasurableSpace.comap Y inferInstance]
        (fun ω' ↦ (min (Y ω') (N : ℝ≥0∞)).toReal) :=
      (((measurable_id.min (measurable_const (a := (N : ℝ≥0∞)))).ennreal_toReal).comp
        (comap_measurable Y)).stronglyMeasurable
    exact (condExp_indep_eq hY.comap_le hm hfN hind.symm).trans
      (Eventually.of_forall fun ω ↦ (congrFun (condExp_bot _) ω).symm)
  filter_upwards [ae_all_iff.mpr hstep] with ω hω
  rw [← condExpENNReal_bot hY ω, condExpENNReal_def, condExpENNReal_def]
  exact iSup_congr fun N ↦ congrArg ENNReal.ofReal (hω N)

/-- When `Y` is independent of `m`, `essSup (condExpENNReal P m Y) P = ∫⁻ ω, Y ω ∂P`. -/
theorem essSup_condExpENNReal_of_indep [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {Y : Ω → ℝ≥0∞} (hY : Measurable Y)
    (hind : Indep m (MeasurableSpace.comap Y inferInstance) P) :
    essSup (condExpENNReal P m Y) P = ∫⁻ ω, Y ω ∂P := by
  rw [essSup_congr_ae (condExpENNReal_ae_eq_lintegral_of_indep hm hY hind)]
  exact essSup_const' _

/-- Bochner integrable bridge: when `Y` is measurable, `P`-a.e. finite, and `(Y ·).toReal` is
`P`-integrable, `condExpENNReal P m Y =ᵐ[P] fun ω ↦ ENNReal.ofReal (P[(Y ·).toReal | m] ω)`. -/
theorem condExpENNReal_ae_eq_ofReal_condExp [IsFiniteMeasure P] (hm : m ≤ mΩ) {Y : Ω → ℝ≥0∞}
    (hY : Measurable Y) (hfin : ∀ᵐ ω ∂P, Y ω ≠ ⊤)
    (hint : Integrable (fun ω ↦ (Y ω).toReal) P) :
    condExpENNReal P m Y =ᵐ[P] fun ω ↦ ENNReal.ofReal (P[fun ω' ↦ (Y ω').toReal | m] ω) := by
  let Z₁ := condExpENNReal P m Y
  let Z₂ : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (P[fun ω' ↦ (Y ω').toReal | m] ω)
  have hZ₁_m : Measurable[m] Z₁ := measurable_condExpENNReal P m Y
  have hZ₂_m : Measurable[m] Z₂ :=
    (stronglyMeasurable_condExp (μ := P) (m := m)
      (f := fun ω' ↦ (Y ω').toReal)).measurable.ennreal_ofReal
  have htrim_fin : IsFiniteMeasure (P.trim hm) :=
    ⟨by rw [trim_measurableSet_eq hm (@MeasurableSet.univ _ m)]; exact measure_lt_top P Set.univ⟩
  refine ae_eq_of_ae_eq_trim (hm := hm) ?_
  refine @ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite Ω m (P.trim hm) _ Z₁ Z₂ hZ₁_m hZ₂_m
    fun s hs _ ↦ ?_
  have hnn_Y : ∀ᵐ ω ∂P.restrict s, 0 ≤ (Y ω).toReal := ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg
  rw [setLIntegral_trim hm hZ₁_m hs, setLIntegral_trim hm hZ₂_m hs,
    setLIntegral_condExpENNReal hm hY hs,
    ← ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn
      (ae_restrict_of_ae (condExp_nonneg (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg))),
    setIntegral_condExp hm hint hs,
    ofReal_integral_eq_lintegral_ofReal hint.integrableOn hnn_Y]
  exact setLIntegral_congr_fun_ae (hm s hs)
    (hfin.mono fun ω hω _ ↦ (ENNReal.ofReal_toReal hω).symm)

end CondExpENNReal

section WADDAndFalseAlarm

/-- Post-change detection delay `(τ(ω) - ν + 1)^+ = ((τ ω + 1) - ν) ∈ ℝ≥0∞` at change-point `ν`. -/
noncomputable def postChangeDelay {Ω : Type*} (τ : Ω → WithTop ℕ) (ν : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ENat.toENNReal (((τ ω + (1 : WithTop ℕ)) - (ν : WithTop ℕ) : WithTop ℕ))

theorem postChangeDelay_def {Ω : Type*} (τ : Ω → WithTop ℕ) (ν : ℕ) (ω : Ω) :
    postChangeDelay τ ν ω =
      ENat.toENNReal (((τ ω + (1 : WithTop ℕ)) - (ν : WithTop ℕ) : WithTop ℕ)) := rfl

@[simp, grind =] theorem postChangeDelay_one {Ω : Type*} (τ : Ω → WithTop ℕ) (ω : Ω) :
    postChangeDelay τ 1 ω = ENat.toENNReal (τ ω) := by
  rw [postChangeDelay_def]
  refine congrArg (fun t : WithTop ℕ ↦ ENat.toENNReal t) ?_
  cases τ ω <;> rfl

/-- If `τ` is measurable, then `postChangeDelay τ ν` is measurable for every `ν : ℕ`. -/
@[fun_prop] theorem measurable_postChangeDelay {Ω : Type*} [MeasurableSpace Ω] {τ : Ω → WithTop ℕ}
    (hτ : Measurable τ) (ν : ℕ) : Measurable (postChangeDelay τ ν) :=
  (measurable_of_countable fun t : WithTop ℕ ↦
    ENat.toENNReal (((t + (1 : WithTop ℕ)) - (ν : WithTop ℕ) : WithTop ℕ))).comp hτ

/-- Monotonicity of `postChangeDelay` in the stopping time `τ`. -/
theorem postChangeDelay_mono {Ω : Type*} {τ₁ τ₂ : Ω → WithTop ℕ} {ω : Ω}
    (hle : τ₁ ω ≤ τ₂ ω) (ν : ℕ) : postChangeDelay τ₁ ν ω ≤ postChangeDelay τ₂ ν ω := by
  have hwt : (((τ₁ ω + (1 : WithTop ℕ)) - (ν : WithTop ℕ) : WithTop ℕ)) ≤
      ((τ₂ ω + (1 : WithTop ℕ)) - (ν : WithTop ℕ) : WithTop ℕ) := by gcongr
  have hen : ∀ {a b : WithTop ℕ}, a ≤ b → (a : ℕ∞) ≤ (b : ℕ∞) := by
    intro a b hab; cases a <;> cases b <;> simp_all
  exact ENat.toENNReal_mono (hen hwt)

variable {d : ℕ} {μ : Measure (ObsSpace d)}

/-- Lorden's worst-case average detection delay
`WADD(τ) = sup_{ν ≥ 1} essSup E_ν[(τ - ν + 1)^+ | ℱ_{ν-1}] ∈ ℝ≥0∞`. -/
noncomputable def wadd (μ : Measure (ObsSpace d)) (p₀ p₁ : ObsSpace d → ℝ)
    (τ : TrajSpace d → WithTop ℕ) : ℝ≥0∞ :=
  sSup ((fun ν : ℕ ↦ essSup
    (condExpENNReal (changePointMeasure μ p₀ p₁ ν) (obsFiltration d (ν - 1))
      (postChangeDelay τ ν))
    (changePointMeasure μ p₀ p₁ ν)) '' Set.Ici 1)

theorem wadd_def (μ : Measure (ObsSpace d)) (p₀ p₁ : ObsSpace d → ℝ)
    (τ : TrajSpace d → WithTop ℕ) : wadd μ p₀ p₁ τ = sSup ((fun ν : ℕ ↦ essSup
      (condExpENNReal (changePointMeasure μ p₀ p₁ ν) (obsFiltration d (ν - 1))
        (postChangeDelay τ ν))
      (changePointMeasure μ p₀ p₁ ν)) '' Set.Ici 1) := rfl

/-- Parameterized worst-case average detection delay `WADD^θ(τ) = wadd μ p₀ (p₁ θ) τ`. -/
noncomputable def waddParam {Θ : Type*} (μ : Measure (ObsSpace d)) (p₀ : ObsSpace d → ℝ)
    (p₁ : Θ → ObsSpace d → ℝ) (θ : Θ) (τ : TrajSpace d → WithTop ℕ) : ℝ≥0∞ :=
  wadd μ p₀ (p₁ θ) τ

theorem waddParam_def {Θ : Type*} (μ : Measure (ObsSpace d)) (p₀ : ObsSpace d → ℝ)
    (p₁ : Θ → ObsSpace d → ℝ) (θ : Θ) (τ : TrajSpace d → WithTop ℕ) :
    waddParam μ p₀ p₁ θ τ = wadd μ p₀ (p₁ θ) τ := rfl

@[simp, grind =] theorem waddParam_apply {Θ : Type*} (μ : Measure (ObsSpace d))
    (p₀ : ObsSpace d → ℝ) (p₁ : Θ → ObsSpace d → ℝ) (θ : Θ) (τ : TrajSpace d → WithTop ℕ) :
    waddParam μ p₀ p₁ θ τ = wadd μ p₀ (p₁ θ) τ := rfl

/-- Upper-bound characterization of `wadd μ p₀ p₁ τ ≤ c`. -/
theorem wadd_le_iff {p₀ p₁ : ObsSpace d → ℝ} {τ : TrajSpace d → WithTop ℕ} {c : ℝ≥0∞} :
    wadd μ p₀ p₁ τ ≤ c ↔ ∀ ν : ℕ, 1 ≤ ν →
      essSup (condExpENNReal (changePointMeasure μ p₀ p₁ ν) (obsFiltration d (ν - 1))
        (postChangeDelay τ ν)) (changePointMeasure μ p₀ p₁ ν) ≤ c := by
  rw [wadd_def, sSup_le_iff, Set.forall_mem_image]; rfl

/-- For every `ν ≥ 1`, the `ν`-th conditional delay essential supremum is `≤ wadd μ p₀ p₁ τ`. -/
theorem essSup_condExpENNReal_le_wadd {p₀ p₁ : ObsSpace d → ℝ}
    (τ : TrajSpace d → WithTop ℕ) {ν : ℕ} (hν : 1 ≤ ν) :
    essSup (condExpENNReal (changePointMeasure μ p₀ p₁ ν) (obsFiltration d (ν - 1))
      (postChangeDelay τ ν)) (changePointMeasure μ p₀ p₁ ν) ≤ wadd μ p₀ p₁ τ :=
  le_sSup (Set.mem_image_of_mem _ hν)

/-- Unconditional delay expectation bound `E_ν[(τ - ν + 1)^+] ≤ WADD(τ)` for `ν ≥ 1`. -/
theorem lintegral_postChangeDelay_le_wadd {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁)
    {τ : TrajSpace d → WithTop ℕ} (hτ : Measurable τ) {ν : ℕ} (hν : 1 ≤ ν) :
    ∫⁻ ω, postChangeDelay τ ν ω ∂changePointMeasure μ p₀ p₁ ν ≤ wadd μ p₀ p₁ τ := by
  let _ := isProbabilityMeasure_changePointMeasure hp₀ hp₁ ν
  refine (?_ : _ ≤ essSup _ _).trans (essSup_condExpENNReal_le_wadd τ hν)
  rw [essSup_condExpENNReal_eq_sSup ((obsFiltration d).le (ν - 1))
    (measurable_postChangeDelay hτ ν)]
  exact le_sSup (mem_ofPred_eq.mpr
    ⟨Set.univ, @MeasurableSet.univ _ (obsFiltration d (ν - 1)), by simp, by simp⟩)

/-- Immediate-change lower bound (`ν = 1`): `E_1[τ] ≤ WADD(τ)` for measurable `τ`. -/
theorem lintegral_le_wadd {p₀ p₁ : ObsSpace d → ℝ} (hp₀ : IsProbDensity μ p₀)
    (hp₁ : IsProbDensity μ p₁) {τ : TrajSpace d → WithTop ℕ} (hτ : Measurable τ) :
    ∫⁻ ω, ENat.toENNReal (τ ω) ∂iidSeqMeasure μ p₁ ≤ wadd μ p₀ p₁ τ := by
  simpa using lintegral_postChangeDelay_le_wadd hp₀ hp₁ hτ (le_rfl : 1 ≤ 1)

/-- False alarm rate `FAR(τ) = (E_∞[τ])⁻¹ ∈ ℝ≥0∞` under `iidSeqMeasure μ p₀`. -/
noncomputable def falseAlarmRate (μ : Measure (ObsSpace d)) (p₀ : ObsSpace d → ℝ)
    (τ : TrajSpace d → WithTop ℕ) : ℝ≥0∞ := (∫⁻ ω, ENat.toENNReal (τ ω) ∂iidSeqMeasure μ p₀)⁻¹

theorem falseAlarmRate_def (μ : Measure (ObsSpace d)) (p₀ : ObsSpace d → ℝ)
    (τ : TrajSpace d → WithTop ℕ) :
    falseAlarmRate μ p₀ τ = (∫⁻ ω, ENat.toENNReal (τ ω) ∂iidSeqMeasure μ p₀)⁻¹ := rfl

/-- Reciprocal inequality characterization `falseAlarmRate μ p₀ τ ≤ c ↔ c⁻¹ ≤ E_∞[τ]`. -/
theorem falseAlarmRate_le_iff {p₀ : ObsSpace d → ℝ} {τ : TrajSpace d → WithTop ℕ} {c : ℝ≥0∞} :
    falseAlarmRate μ p₀ τ ≤ c ↔ c⁻¹ ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂iidSeqMeasure μ p₀ :=
  ENNReal.inv_le_iff_inv_le

/-- Lorden's false-alarm constraint class `𝒞_α = {τ | IsStoppingTime τ ∧ FAR(τ) ≤ α}`. -/
def falseAlarmClass (μ : Measure (ObsSpace d)) (p₀ : ObsSpace d → ℝ) (α : ℝ) :
    Set (TrajSpace d → WithTop ℕ) :=
  {τ | IsStoppingTime (obsFiltration d) τ ∧ falseAlarmRate μ p₀ τ ≤ ENNReal.ofReal α}

theorem falseAlarmClass_def (μ : Measure (ObsSpace d)) (p₀ : ObsSpace d → ℝ) (α : ℝ) :
    falseAlarmClass μ p₀ α =
      {τ | IsStoppingTime (obsFiltration d) τ ∧ falseAlarmRate μ p₀ τ ≤ ENNReal.ofReal α} := rfl

@[simp, grind =] theorem mem_falseAlarmClass_iff {p₀ : ObsSpace d → ℝ} {α : ℝ}
    {τ : TrajSpace d → WithTop ℕ} : τ ∈ falseAlarmClass μ p₀ α ↔
      IsStoppingTime (obsFiltration d) τ ∧ falseAlarmRate μ p₀ τ ≤ ENNReal.ofReal α := Iff.rfl

/-- Monotonicity of `falseAlarmClass` in the false-alarm budget `α`. -/
theorem falseAlarmClass_mono {p₀ : ObsSpace d → ℝ} {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    falseAlarmClass μ p₀ α₁ ⊆ falseAlarmClass μ p₀ α₂ :=
  fun _ ⟨hτ, hfar⟩ ↦ ⟨hτ, hfar.trans (ENNReal.ofReal_le_ofReal hα)⟩

/-- The never-stopping rule `fun _ ↦ ⊤` belongs to `falseAlarmClass μ p₀ α`. -/
theorem top_mem_falseAlarmClass {p₀ : ObsSpace d → ℝ} (hp₀ : IsProbDensity μ p₀) (α : ℝ) :
    (fun _ : TrajSpace d ↦ (⊤ : WithTop ℕ)) ∈ falseAlarmClass μ p₀ α := by
  let _ := hp₀.isProbabilityMeasure_iidSeqMeasure
  have htop : (fun _ : TrajSpace d ↦ ENat.toENNReal (⊤ : WithTop ℕ)) = fun _ ↦ ⊤ := rfl
  exact ⟨fun _ ↦ by simp, by simp [falseAlarmRate, htop]⟩

/-- Minimax worst-case average detection delay `inf_{τ ∈ 𝒞_α} WADD(τ) ∈ ℝ≥0∞`. -/
noncomputable def minimaxWADD (μ : Measure (ObsSpace d)) (p₀ p₁ : ObsSpace d → ℝ) (α : ℝ) :
    ℝ≥0∞ := sInf (wadd μ p₀ p₁ '' falseAlarmClass μ p₀ α)

theorem minimaxWADD_def (μ : Measure (ObsSpace d)) (p₀ p₁ : ObsSpace d → ℝ) (α : ℝ) :
    minimaxWADD μ p₀ p₁ α = sInf (wadd μ p₀ p₁ '' falseAlarmClass μ p₀ α) := rfl

/-- Any `τ ∈ falseAlarmClass μ p₀ α` upper-bounds `minimaxWADD`. -/
theorem minimaxWADD_le_of_mem {p₀ p₁ : ObsSpace d → ℝ} {α : ℝ} {τ : TrajSpace d → WithTop ℕ}
    (hτ : τ ∈ falseAlarmClass μ p₀ α) : minimaxWADD μ p₀ p₁ α ≤ wadd μ p₀ p₁ τ :=
  sInf_le ⟨τ, hτ, rfl⟩

/-- Lower-bound characterization `c ≤ minimaxWADD μ p₀ p₁ α ↔ ∀ τ ∈ 𝒞_α, c ≤ wadd μ p₀ p₁ τ`. -/
theorem le_minimaxWADD_iff {p₀ p₁ : ObsSpace d → ℝ} {α : ℝ} {c : ℝ≥0∞} :
    c ≤ minimaxWADD μ p₀ p₁ α ↔ ∀ τ ∈ falseAlarmClass μ p₀ α, c ≤ wadd μ p₀ p₁ τ := by
  rw [minimaxWADD_def, le_sInf_iff, Set.forall_mem_image]

/-- Antitonicity of `minimaxWADD` with respect to `α`. -/
theorem minimaxWADD_antitone {p₀ p₁ : ObsSpace d → ℝ} {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    minimaxWADD μ p₀ p₁ α₂ ≤ minimaxWADD μ p₀ p₁ α₁ :=
  sInf_le_sInf (Set.image_mono (falseAlarmClass_mono hα))

end WADDAndFalseAlarm

section Asymptotics

/-- Sandwich principle for `Asymptotics.IsEquivalent` (`A ~[l] B`) when `0 < B x` eventually. -/
theorem isEquivalent_of_sandwich {β : Type*} {l : Filter β} {A₁ A₂ C B : β → ℝ}
    (h₁ : Asymptotics.IsEquivalent l A₁ B) (h₂ : Asymptotics.IsEquivalent l A₂ B)
    (hB : ∀ᶠ x in l, 0 < B x) (hle : ∀ᶠ x in l, A₁ x ≤ C x ∧ C x ≤ A₂ x) :
    Asymptotics.IsEquivalent l C B := by
  have hBne : ∀ᶠ x in l, B x ≠ 0 := hB.mono fun _ hx ↦ hx.ne'
  refine (Asymptotics.isEquivalent_iff_tendsto_one hBne).mpr ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((Asymptotics.isEquivalent_iff_tendsto_one hBne).mp h₁)
    ((Asymptotics.isEquivalent_iff_tendsto_one hBne).mp h₂) ?_ ?_
  · filter_upwards [hle, hB] with x hx hBx using div_le_div_of_nonneg_right hx.1 hBx.le
  · filter_upwards [hle, hB] with x hx hBx using div_le_div_of_nonneg_right hx.2 hBx.le

/-- Exact asymptotic order `h = Θ(g)` along `l`: eventually `0 ≤ h x` and `|h x / g x| → L > 0`. -/
def IsThetaAt {β : Type*} (l : Filter β) (h g : β → ℝ) : Prop :=
  (∀ᶠ x in l, 0 ≤ h x) ∧ ∃ L > 0, Tendsto (fun x ↦ |h x / g x|) l (𝓝 L)

theorem isThetaAt_def {β : Type*} (l : Filter β) (h g : β → ℝ) :
    IsThetaAt l h g =
      ((∀ᶠ x in l, 0 ≤ h x) ∧ ∃ L > 0, Tendsto (fun x ↦ |h x / g x|) l (𝓝 L)) := rfl

@[simp, grind =] theorem isThetaAt_iff {β : Type*} {l : Filter β} {h g : β → ℝ} :
    IsThetaAt l h g ↔
      (∀ᶠ x in l, 0 ≤ h x) ∧ ∃ L > 0, Tendsto (fun x ↦ |h x / g x|) l (𝓝 L) := Iff.rfl

/-- `IsThetaAt l h g` implies `0 < h x` and `g x ≠ 0` eventually along `l`. -/
theorem IsThetaAt.eventually_pos {β : Type*} {l : Filter β} {h g : β → ℝ}
    (hth : IsThetaAt l h g) : ∀ᶠ x in l, 0 < h x ∧ g x ≠ 0 := by
  obtain ⟨hnn, L, hL, ht⟩ := hth
  filter_upwards [hnn, ht.eventually (lt_mem_nhds hL)] with x hx0 habs
  obtain ⟨hne_h, hne_g⟩ := div_ne_zero_iff.mp (abs_pos.mp habs)
  exact ⟨lt_of_le_of_ne hx0 hne_h.symm, hne_g⟩

end Asymptotics

end Papers.arxiv_2311_15128

end
