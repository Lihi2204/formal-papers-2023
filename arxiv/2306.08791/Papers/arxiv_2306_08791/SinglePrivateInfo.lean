module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mevan Wijewardena, Michael J. Neely, "A
   Two-Player Resource-Sharing Game with Asymmetric Information", arXiv:2306.08791 (v3),
   https://arxiv.org/abs/2306.08791. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_08791.WorstCaseConvex
public import TauCeti.Probability.Cdf
public import PaperLib.Probability.Cdf.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Order.Filter.Extr

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single Private Information Resource (`a = 1`) With Continuous CDF

Formalizes Appendix H.2 (`\label{subsec:solving_a1}`, Appendices `\label{ColSecondAppendix}`–
`\label{SecondAppendix}`) of `arXiv:2306.08791v1` (`main_v3.tex`,
lines 1482–1531), reducing problem `(P1.1)` to `(P5)` when `P.A = {k₁}` and `W k₁` has a
continuous CDF.

## Main declarations

- `Papers.«arxiv-2306.08791».condTailMass`, `condTailMass_zero`,
  `condTailMass_eq_setIntegral`, `ae_eq_upperInvCdf_le_cdf_le`: conditional upper-tail reward mass,
  zero value, tail integral identity for all `p₁ ∈ [0, 1]`, and continuous-CDF quantile bridge.
- `Papers.«arxiv-2306.08791».rewardMassA_le_condTailMass`: upper bound on `q_{k₁}` (`col:3_1`).
- `Papers.«arxiv-2306.08791».tailThresholdStrategyA`, `condTailMass_mem_achievableSet`: explicit
  threshold-and-simplex strategy achieving `(fun _ ↦ condTailMass μ W k₁ (p k₁), p)` (`col:3_2`).
- `Papers.«arxiv-2306.08791».worstCaseObj_mergedMoment_le_condTailMass`,
  `isMaxOn_worstCaseObj_p5_iff`: reduction of worst-case maximization to `(P5)`.
- `Papers.«arxiv-2306.08791».monotoneOn_condTailMass`, `concaveOn_condTailMass`,
  `concaveOn_worstCaseObj_p5`: monotonicity and concavity of `condTailMass` on `[0, 1]` and
  concavity of the `(P5)` objective on `probSimplexSet n`.

## Source correspondence & errata

- `main_v3.tex` lines 1482–1531: Lemmas `\label{col:3_1}`, `\label{col:3_2}`, and problem `(P5)`
  (line 1507: concavity and monotonicity of `condTailMass`, and concavity of `(P5)`).
- Erratum (Appendix I, `\label{ColSecondAppendix}`): the paper's proof of Lemma `\label{col:3_1}`
  invokes the discrete point-mass function `P^A(W₁, Z)` from Appendix B, which vanishes identically
  when `cdf (μ.map (W k₁))` is continuous. We prove `rewardMassA_le_condTailMass` directly via the
  Neyman–Pearson inequality.
- Erratum (`main_v3.tex`, line 1507): the preprint states that
  `E[W₁ | F_{W₁}(W₁) ≥ 1 - p₁] p₁` is "non-increasing" in `p₁`. For nonnegative `W₁`,
  `condTailMass` is instead non-decreasing (`monotoneOn_condTailMass`; see
  `Papers/arxiv-2306.08791/Errata.lean` for a counterexample to the non-increasing claim), while
  concavity of `(P5)` (`concaveOn_worstCaseObj_p5`) holds as stated by combining
  `concaveOn_condTailMass` with entry-wise monotonicity and concavity of `worstCaseObj`.
-/

public section

namespace Papers.arxiv_2306_08791

open MeasureTheory ProbabilityTheory Finset

/-! ### 1. Conditional Upper-Tail Reward Mass and Quantile Bridge -/

/-- Conditional upper-tail reward mass `E[W_{k₁} | F(W_{k₁}) ≥ 1 - p₁] * p₁`, where
`F = cdf (μ.map (W k₁))`. -/
noncomputable def condTailMass {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (W : Fin n → Ω → ℝ) (k₁ : Fin n) (p₁ : ℝ) : ℝ :=
  (⨍ ω in {ω | 1 - p₁ ≤ cdf (μ.map (W k₁)) (W k₁ ω)}, W k₁ ω ∂μ) * p₁

/-- Structural unfolding of `condTailMass`. -/
theorem condTailMass_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (W : Fin n → Ω → ℝ) (k₁ : Fin n) (p₁ : ℝ) :
    condTailMass μ W k₁ p₁ =
      (⨍ ω in {ω | 1 - p₁ ≤ cdf (μ.map (W k₁)) (W k₁ ω)}, W k₁ ω ∂μ) * p₁ := (rfl)

/-- At probability `0`, the conditional upper-tail reward mass `condTailMass` vanishes. -/
@[simp]
theorem condTailMass_zero {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (W : Fin n → Ω → ℝ) (k₁ : Fin n) :
    condTailMass μ W k₁ 0 = 0 := by
  rw [condTailMass_def, mul_zero]

private lemma nullSingletonClass_of_continuous_cdf {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hF_cont : Continuous (cdf ν)) : NullSingletonClass ν :=
  ⟨fun x ↦ (Measure.continuousAt_cdf_iff ν x).mp hF_cont.continuousAt⟩

private lemma measure_cdf_eq_zero_of_continuous {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hF_cont : Continuous (cdf ν)) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    ν {x | cdf ν x = u} = 0 := by
  have hNull : NullSingletonClass ν := nullSingletonClass_of_continuous_cdf hF_cont
  have hF : IsCdf (cdf ν) := isCdf_cdf ν
  have hIcc := hF.setOf_eq_eq_Icc hF_cont hu0 hu1
  let a : ℝ := genInvCdf (cdf ν) u
  have ha : cdf ν a = u := hF.apply_genInvCdf hF_cont hu0 hu1
  have hsub : {x | cdf ν x = u} ⊆ {a} ∪ {x | a < x ∧ cdf ν a = cdf ν x} := by
    intro x hx
    rcases eq_or_lt_of_le (hIcc ▸ hx).1 with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr ⟨hlt, ha.trans hx.symm⟩
  exact measure_mono_null hsub
    (measure_union_null (measure_singleton a) Measure.measure_plateau_eq_zero)

private lemma measure_le_cdf_of_continuous {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hF_cont : Continuous (cdf ν)) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ν {x | u ≤ cdf ν x} = ENNReal.ofReal (1 - u) := by
  rcases eq_or_lt_of_le hu0 with rfl | hu0_pos
  · rw [show {x | (0 : ℝ) ≤ cdf ν x} = Set.univ from
        Set.eq_univ_of_forall fun x ↦ cdf_nonneg ν x,
      measure_univ, sub_zero, ENNReal.ofReal_one]
  rcases eq_or_lt_of_le hu1 with rfl | hu1_lt
  · have hNull : NullSingletonClass ν := nullSingletonClass_of_continuous_cdf hF_cont
    have hinter : Set.Ici (1 : ℝ) ∩ Set.Icc 0 1 = {(1 : ℝ)} := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc, Set.mem_singleton_iff]
      exact ⟨fun ⟨h1, _, h2⟩ ↦ le_antisymm h2 h1,
        fun h ↦ by rcases h with rfl; exact ⟨le_rfl, zero_le_one, le_rfl⟩⟩
    rw [show {x | (1 : ℝ) ≤ cdf ν x} = (cdf ν) ⁻¹' Set.Ici 1 from rfl,
      ← Measure.map_apply hF_cont.measurable measurableSet_Ici,
      Measure.cdf_map_eq_volume_restrict ν, Measure.restrict_apply measurableSet_Ici, hinter,
      measure_singleton, sub_self, ENNReal.ofReal_zero]
  · have hNull : NullSingletonClass ν := nullSingletonClass_of_continuous_cdf hF_cont
    have hlt_eq : {x | cdf ν x < u} = {x | cdf ν x ≤ u} \ {x | cdf ν x = u} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
      exact ⟨fun h ↦ ⟨h.le, h.ne⟩, fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 h2⟩
    have hlt_meas : ν {x | cdf ν x < u} = ENNReal.ofReal u := by
      rw [hlt_eq, measure_sdiff_null (measure_cdf_eq_zero_of_continuous hF_cont hu0_pos hu1_lt),
        Measure.cdf_sublevel_measure ν u hu1_lt]
    have hm : MeasurableSet {x | cdf ν x < u} :=
      measurableSet_lt hF_cont.measurable measurable_const
    rw [show {x | u ≤ cdf ν x} = ({x | cdf ν x < u})ᶜ from by ext x; simp [not_lt],
      prob_compl_eq_one_sub hm, hlt_meas, ← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 hu0]

private lemma measure_tailEvent {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Fin n → Ω → ℝ) (k₁ : Fin n)
    (hW_meas : Measurable (W k₁)) (hF_cont : Continuous (cdf (μ.map (W k₁))))
    {p₁ : ℝ} (hp0 : 0 ≤ p₁) (hp1 : p₁ ≤ 1) :
    μ {ω | 1 - p₁ ≤ cdf (μ.map (W k₁)) (W k₁ ω)} = ENNReal.ofReal p₁ := by
  have hprob : IsProbabilityMeasure (μ.map (W k₁)) :=
    (Measure.isProbabilityMeasure_map_iff hW_meas.aemeasurable).mpr inferInstance
  rw [show {ω | 1 - p₁ ≤ cdf (μ.map (W k₁)) (W k₁ ω)} =
      W k₁ ⁻¹' {x | 1 - p₁ ≤ cdf (μ.map (W k₁)) x} from rfl,
    ← Measure.map_apply hW_meas (measurableSet_le measurable_const hF_cont.measurable),
    measure_le_cdf_of_continuous hF_cont (sub_nonneg.mpr hp1) (sub_le_self 1 hp0), sub_sub_cancel]

private lemma measureReal_tailEvent {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Fin n → Ω → ℝ) (k₁ : Fin n)
    (hW_meas : Measurable (W k₁)) (hF_cont : Continuous (cdf (μ.map (W k₁))))
    {p₁ : ℝ} (hp0 : 0 ≤ p₁) (hp1 : p₁ ≤ 1) :
    μ.real {ω | 1 - p₁ ≤ cdf (μ.map (W k₁)) (W k₁ ω)} = p₁ := by
  rw [Measure.real_def, measure_tailEvent μ W k₁ hW_meas hF_cont hp0 hp1, ENNReal.toReal_ofReal hp0]

/-- For every `p₁ ∈ [0, 1]` (including the boundary points `p₁ = 0` and `p₁ = 1`),
`condTailMass μ W k₁ p₁` equals the set integral of `W k₁` over the upper-tail event
`{ω | 1 - p₁ ≤ cdf (μ.map (W k₁)) (W k₁ ω)}`. -/
theorem condTailMass_eq_setIntegral {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Fin n → Ω → ℝ) (k₁ : Fin n)
    (hW_meas : Measurable (W k₁)) (hF_cont : Continuous (cdf (μ.map (W k₁))))
    {p₁ : ℝ} (hp0 : 0 ≤ p₁) (hp1 : p₁ ≤ 1) :
    condTailMass μ W k₁ p₁ =
      ∫ ω in {ω | 1 - p₁ ≤ cdf (μ.map (W k₁)) (W k₁ ω)}, W k₁ ω ∂μ := by
  have hm : μ.real {ω | 1 - p₁ ≤ cdf (μ.map (W k₁)) (W k₁ ω)} = p₁ :=
    measureReal_tailEvent μ W k₁ hW_meas hF_cont hp0 hp1
  rw [condTailMass_def, mul_comm, ← smul_eq_mul]
  conv_lhs => arg 1; rw [← hm]
  exact measure_smul_setAverage (W k₁) (measure_ne_top μ _)

/-- Quantile bridge for continuous CDFs: for `0 < p₁ < 1`, the threshold event
`{ω | upperInvCdf F (1 - p₁) ≤ W k₁ ω}` agrees almost everywhere with
`{ω | 1 - p₁ ≤ F (W k₁ ω)}`. -/
theorem ae_eq_upperInvCdf_le_cdf_le {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Fin n → Ω → ℝ) (k₁ : Fin n)
    (hW_meas : Measurable (W k₁)) (hF_cont : Continuous (cdf (μ.map (W k₁))))
    {p₁ : ℝ} (hp0 : 0 < p₁) (hp1 : p₁ < 1) :
    {ω | upperInvCdf (cdf (μ.map (W k₁))) (1 - p₁) ≤ W k₁ ω} =ᵐ[μ]
      {ω | 1 - p₁ ≤ cdf (μ.map (W k₁)) (W k₁ ω)} := by
  let ν : Measure ℝ := μ.map (W k₁)
  have hprob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hW_meas.aemeasurable).mpr inferInstance
  have hNull : NullSingletonClass ν := nullSingletonClass_of_continuous_cdf hF_cont
  have hF : IsCdf (cdf ν) := isCdf_cdf ν
  have hu0 : 0 < 1 - p₁ := sub_pos.mpr hp1
  have hu1 : 1 - p₁ < 1 := sub_lt_self 1 hp0
  let τ : ℝ := upperInvCdf (cdf ν) (1 - p₁)
  have h_lt_eq : {ω | τ < W k₁ ω} = {ω | 1 - p₁ < cdf ν (W k₁ ω)} := by
    ext ω; exact hF.upperInvCdf_lt_iff hF_cont hu0 hu1
  have h_tau_null : μ {ω | W k₁ ω = τ} = 0 := by
    have hpre : {ω | W k₁ ω = τ} = W k₁ ⁻¹' {τ} := rfl
    rw [hpre, ← Measure.map_apply hW_meas (measurableSet_singleton τ), measure_singleton]
  have h_u_null : μ {ω | cdf ν (W k₁ ω) = 1 - p₁} = 0 := by
    have hm_u : MeasurableSet {x | cdf ν x = 1 - p₁} :=
      hF_cont.measurable (measurableSet_singleton _)
    have hpre : {ω | cdf ν (W k₁ ω) = 1 - p₁} = W k₁ ⁻¹' {x | cdf ν x = 1 - p₁} := rfl
    rw [hpre, ← Measure.map_apply hW_meas hm_u]
    exact measure_cdf_eq_zero_of_continuous hF_cont hu0 hu1
  have h1 : {ω | τ ≤ W k₁ ω} =ᵐ[μ] {ω | τ < W k₁ ω} := by
    have hae : ∀ᵐ ω ∂μ, W k₁ ω ≠ τ := ae_iff.mpr (by simpa using h_tau_null)
    filter_upwards [hae] with ω hω
    exact ⟨fun h ↦ lt_of_le_of_ne h (Ne.symm hω), le_of_lt⟩
  have h2 : {ω | 1 - p₁ < cdf ν (W k₁ ω)} =ᵐ[μ] {ω | 1 - p₁ ≤ cdf ν (W k₁ ω)} := by
    have hae : ∀ᵐ ω ∂μ, cdf ν (W k₁ ω) ≠ 1 - p₁ := ae_iff.mpr (by simpa using h_u_null)
    filter_upwards [hae] with ω hω
    exact ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h (Ne.symm hω)⟩
  exact h1.trans (h_lt_eq ▸ h2)

/-! ### 2. Neyman–Pearson Upper Bound (Lemma `col:3_1`) -/

private lemma integrable_mul_ind_of_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Integrable f μ) {p : Ω → Prop} [DecidablePred p]
    (hp : MeasurableSet {ω | p ω}) :
    Integrable (fun ω ↦ f ω * if p ω then (1 : ℝ) else 0) μ :=
  hf.norm.mono'
    (hf.1.mul (Measurable.ite hp measurable_const measurable_const).aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, Real.norm_eq_abs]; split_ifs <;> simp)

private lemma neyman_pearson_pointwise (x τ : ℝ) (a b : Prop) [Decidable a] [Decidable b]
    (hb : b ↔ τ ≤ x) :
    (x - τ) * ((if a then (1 : ℝ) else 0) - (if b then 1 else 0)) ≤ 0 := by
  by_cases hτ : τ ≤ x
  · have hbt : b := hb.mpr hτ
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hτ) (by split_ifs <;> linarith)
  · have hbf : ¬ b := fun h ↦ hτ (hb.mp h)
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hτ))
      (by split_ifs <;> linarith)

/-- Upper bound on player A's conditional reward mass for a single privately observed resource
`P.A = {k₁}` with continuous CDF: any achievable pair `(q, p)` satisfies
`q ⟨k₁, _⟩ ≤ condTailMass μ W k₁ (p k₁)`. -/
theorem rewardMassA_le_condTailMass {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : ResourcePartition n} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Fin n → Ω → ℝ} {UA : Ω → ℝ} {z : P.AB → ℝ}
    {k₁ : Fin n} (hA : P.A = {k₁})
    {q : P.A → ℝ} {p : Fin n → ℝ} (hqp : (q, p) ∈ achievableSet P μ W UA z)
    (hW_meas : Measurable (W k₁)) (hW_int : Integrable (W k₁) μ)
    (hUA_meas : Measurable UA) (hF_cont : Continuous (cdf (μ.map (W k₁)))) :
    q ⟨k₁, hA ▸ Finset.mem_singleton_self k₁⟩ ≤ condTailMass μ W k₁ (p k₁) := by
  obtain ⟨gA, hg_p, hg_q⟩ := (mem_achievableSet_iff P μ W UA z (q, p)).mp hqp
  dsimp only at hg_p hg_q
  let hk₁ : k₁ ∈ P.A := hA ▸ Finset.mem_singleton_self k₁
  let α : Ω → Fin n := fun ω ↦ gA (UA ω) (fun j : P.A ↦ W j.1 ω) z
  have hXA_meas : Measurable (fun ω (j : P.A) ↦ W j.1 ω) := by
    refine Measurable.of_eval fun j ↦ ?_
    have hj : j.1 = k₁ := Finset.mem_singleton.mp (hA ▸ j.2)
    simpa only [hj] using hW_meas
  have hα_meas : Measurable α :=
    gA.measurable_toFun.comp (hUA_meas.prodMk (hXA_meas.prodMk measurable_const))
  have hmα : MeasurableSet {ω | α ω = k₁} := hα_meas (measurableSet_singleton k₁)
  have hp_prob : p k₁ = μ.real {ω | α ω = k₁} := by
    rw [hg_p k₁, probA_def, show (fun ω ↦ if gA (UA ω) (fun j : P.A ↦ W j.1 ω) z = k₁
        then (1 : ℝ) else 0) = {ω | α ω = k₁}.indicator 1 from by
        ext ω; simp [α, Set.indicator_apply],
      integral_indicator_one hmα]
  have hp0 : 0 ≤ p k₁ := hp_prob ▸ measureReal_nonneg
  have hp1 : p k₁ ≤ 1 := hp_prob ▸ measureReal_le_one
  rw [hg_q ⟨k₁, hk₁⟩, rewardMassA_def]
  rcases eq_or_lt_of_le hp0 with hp0_eq | hp0_pos
  · have hμ0 : μ {ω | α ω = k₁} = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top μ _)).mp (by linarith [hp_prob, hp0_eq])
    have hae : ∀ᵐ ω ∂μ, W k₁ ω * (if α ω = k₁ then (1 : ℝ) else 0) = 0 := by
      have hne : ∀ᵐ ω ∂μ, α ω ≠ k₁ := ae_iff.mpr (by simpa using hμ0)
      filter_upwards [hne] with ω hω; simp [hω]
    rw [integral_congr_ae hae, integral_zero, ← hp0_eq, condTailMass_def, mul_zero]
  rcases eq_or_lt_of_le hp1 with hp1_eq | hp1_lt
  · have hμc : μ {ω | α ω ≠ k₁} = 0 := by
      have hcomp : {ω | α ω ≠ k₁} = ({ω | α ω = k₁})ᶜ := rfl
      rw [hcomp]
      exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp (by
        rw [probReal_compl_eq_one_sub hmα, ← hp_prob, hp1_eq, sub_self])
    have hae : ∀ᵐ ω ∂μ, W k₁ ω * (if α ω = k₁ then (1 : ℝ) else 0) = W k₁ ω := by
      have heq : ∀ᵐ ω ∂μ, α ω = k₁ := ae_iff.mpr (by simpa using hμc)
      filter_upwards [heq] with ω hω; simp [hω]
    rw [integral_congr_ae hae, condTailMass_eq_setIntegral μ W k₁ hW_meas hF_cont hp0 hp1, hp1_eq,
      sub_self, show {ω | (0 : ℝ) ≤ cdf (μ.map (W k₁)) (W k₁ ω)} = Set.univ from
        Set.eq_univ_of_forall fun ω ↦ cdf_nonneg _ _, setIntegral_univ]
  · let τ : ℝ := upperInvCdf (cdf (μ.map (W k₁))) (1 - p k₁)
    have hmτ : MeasurableSet {ω | τ ≤ W k₁ ω} := hW_meas measurableSet_Ici
    have hbridge := ae_eq_upperInvCdf_le_cdf_le μ W k₁ hW_meas hF_cont hp0_pos hp1_lt
    have htail_eq : condTailMass μ W k₁ (p k₁) =
        ∫ ω, W k₁ ω * (if τ ≤ W k₁ ω then (1 : ℝ) else 0) ∂μ := by
      rw [condTailMass_eq_setIntegral μ W k₁ hW_meas hF_cont hp0 hp1,
        ← setIntegral_congr_set hbridge, ← integral_indicator hmτ]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ by simp [Set.indicator_apply])
    have hf1 := integrable_mul_ind_of_integrable hW_int hmα
    have hf2 := integrable_mul_ind_of_integrable hW_int hmτ
    have hg1 := integrable_mul_ind_of_integrable (integrable_const (μ := μ) τ) hmα
    have hg2 := integrable_mul_ind_of_integrable (integrable_const (μ := μ) τ) hmτ
    have hnp : (∫ ω, W k₁ ω * (if α ω = k₁ then (1 : ℝ) else 0) ∂μ) -
          (∫ ω, W k₁ ω * (if τ ≤ W k₁ ω then (1 : ℝ) else 0) ∂μ) ≤
        (∫ ω, τ * (if α ω = k₁ then (1 : ℝ) else 0) ∂μ) -
          (∫ ω, τ * (if τ ≤ W k₁ ω then (1 : ℝ) else 0) ∂μ) := by
      rw [← integral_sub hf1 hf2, ← integral_sub hg1 hg2]
      refine integral_mono (hf1.sub hf2) (hg1.sub hg2) fun ω ↦ ?_
      have hle := neyman_pearson_pointwise (W k₁ ω) τ (α ω = k₁) (τ ≤ W k₁ ω) Iff.rfl
      dsimp only [Pi.sub_apply]; linarith
    have hg1_val : ∫ ω, τ * (if α ω = k₁ then (1 : ℝ) else 0) ∂μ = τ * p k₁ := by
      rw [integral_const_mul, hg_p k₁, probA_def]
    have hg2_val : ∫ ω, τ * (if τ ≤ W k₁ ω then (1 : ℝ) else 0) ∂μ = τ * p k₁ := by
      rw [integral_const_mul,
        show (fun ω ↦ if τ ≤ W k₁ ω then (1 : ℝ) else 0) = {ω | τ ≤ W k₁ ω}.indicator 1 from by
          ext ω; simp [Set.indicator_apply],
        integral_indicator_one hmτ, measureReal_congr hbridge,
        measureReal_tailEvent μ W k₁ hW_meas hF_cont hp0 hp1]
    change ∫ ω, W k₁ ω * (if α ω = k₁ then (1 : ℝ) else 0) ∂μ ≤ condTailMass μ W k₁ (p k₁)
    linarith [htail_eq]

/-! ### 3. Achievability via Explicit Threshold-and-Simplex Strategy (Lemma `col:3_2`) -/

private noncomputable def cumLeft {n : ℕ} (p : Fin n → ℝ) (k : Fin n) : ℝ :=
  ∑ j ∈ Finset.Iio k, p j

private noncomputable def cumRight {n : ℕ} (p : Fin n → ℝ) (k : Fin n) : ℝ :=
  ∑ j ∈ Finset.Iic k, p j

private lemma cumLeft_add_eq_cumRight {n : ℕ} (p : Fin n → ℝ) (k : Fin n) :
    cumLeft p k + p k = cumRight p k := by
  rw [cumRight, show Finset.Iic k = insert k (Finset.Iio k) from by ext; simp [le_iff_eq_or_lt],
    Finset.sum_insert Finset.notMem_Iio_self, add_comm, cumLeft]

private def clampFin {n : ℕ} [NeZero n] (m : ℕ) : Fin n :=
  ⟨min m (n - 1),
    Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (NeZero.pos n) Nat.one_pos)⟩

private noncomputable def simplexIntervalChoice {n : ℕ} [NeZero n] (p : Fin n → ℝ) (u : ℝ) :
    Fin n :=
  clampFin (∑ j : Fin n, if cumRight p j ≤ u then (1 : ℕ) else 0)

private lemma measurable_simplexIntervalChoice {n : ℕ} [NeZero n] (p : Fin n → ℝ) :
    Measurable (simplexIntervalChoice p) :=
  (measurable_from_top : Measurable (clampFin (n := n))).comp
    (Finset.measurable_sum Finset.univ fun _ _ ↦
      Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
        measurable_const)

private lemma simplexIntervalChoice_eq_iff_of_mem_Ico {n : ℕ} [NeZero n] {p : Fin n → ℝ}
    (hp : IsProbDist p) {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) (k : Fin n) :
    simplexIntervalChoice p u = k ↔ u ∈ Set.Ico (cumLeft p k) (cumRight p k) := by
  have hIco : ∀ j : Fin n, u ∈ Set.Ico (cumLeft p j) (cumRight p j) →
      simplexIntervalChoice p u = j := fun j hj ↦ by
    have heq : ∀ i : Fin n, (if cumRight p i ≤ u then (1 : ℕ) else 0) =
        if i ∈ Finset.Iio j then 1 else 0 := fun i ↦ by
      by_cases hij : i < j
      · have hle : cumRight p i ≤ cumLeft p j := Finset.sum_le_sum_of_subset_of_nonneg
          (fun _ hi ↦ Finset.mem_Iio.mpr ((Finset.mem_Iic.mp hi).trans_lt hij))
          fun _ _ _ ↦ hp.nonneg _
        simp [hle.trans hj.1, hij]
      · have hle : cumRight p j ≤ cumRight p i := Finset.sum_le_sum_of_subset_of_nonneg
          (fun _ hi ↦ Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hi).trans (le_of_not_gt hij)))
          fun _ _ _ ↦ hp.nonneg _
        simp [not_le_of_gt (hj.2.trans_le hle), hij]
    have hsum : ∑ i : Fin n, (if cumRight p i ≤ u then (1 : ℕ) else 0) = j.1 := by
      rw [Finset.sum_congr rfl fun i _ ↦ heq i, Finset.sum_boole,
        show Finset.univ.filter (· ∈ Finset.Iio j) = Finset.Iio j from by ext i; simp,
        Nat.cast_id, Fin.card_Iio]
    ext; simp only [simplexIntervalChoice, clampFin, hsum]
    exact Nat.min_eq_left (Nat.le_sub_one_of_lt j.isLt)
  refine ⟨fun hchoice ↦ ?_, hIco k⟩
  let S := Finset.univ.filter fun i : Fin n ↦ u < cumRight p i
  have hS : S.Nonempty := ⟨⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [cumRight, show Finset.Iic (⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ : Fin n) =
        Finset.univ from by ext i; simp [Fin.le_def]; omega, hp.sum_eq_one]; exact hu.2⟩⟩
  let j := S.min' hS
  have hj : u ∈ Set.Ico (cumLeft p j) (cumRight p j) := by
    refine ⟨?_, (Finset.mem_filter.mp (Finset.min'_mem S hS)).2⟩
    by_cases hj0 : j.1 = 0
    · rw [show j = 0 from Fin.ext hj0, cumLeft,
        show Finset.Iio (0 : Fin n) = ∅ from by ext i; simp, Finset.sum_empty]; exact hu.1
    · rw [cumLeft, show Finset.Iio j = Finset.Iic ⟨j.1 - 1, by omega⟩ from by
        ext i; simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def]; omega]
      by_contra! hlt
      exact absurd (Finset.min'_le S ⟨j.1 - 1, by omega⟩
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
        (not_le_of_gt (by simp only [Fin.lt_def]; omega))
  rw [← hchoice, hIco j hj]; exact hj

private lemma integral_simplexIntervalChoice {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {UA : Ω → ℝ} (hUA_unif : IsUniformUnit μ UA) (hUA_meas : Measurable UA)
    {q : Fin n → ℝ} (hq : IsProbDist q) (k : Fin n) :
    ∫ ω, (if simplexIntervalChoice q (UA ω) = k then (1 : ℝ) else 0) ∂μ = q k := by
  have hm : Measurable (fun u : ℝ ↦ if simplexIntervalChoice q u = k then (1 : ℝ) else 0) :=
    Measurable.ite ((measurable_simplexIntervalChoice q) (measurableSet_singleton k))
      measurable_const measurable_const
  change ∫ ω, (fun u : ℝ ↦ if simplexIntervalChoice q u = k then (1 : ℝ) else 0) (UA ω) ∂μ = q k
  rw [← integral_map hUA_meas.aemeasurable hm.aestronglyMeasurable, isUniformUnit_iff.mp hUA_unif,
    setIntegral_congr_fun measurableSet_Ico
      (g := (Set.Ico (cumLeft q k) (cumRight q k)).indicator fun _ ↦ (1 : ℝ)) fun u hu ↦ by
      simp [Set.indicator_apply, simplexIntervalChoice_eq_iff_of_mem_Ico hq hu k]]
  have hR1 : cumRight q k ≤ 1 := hq.sum_eq_one ▸ Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) fun _ _ _ ↦ hq.nonneg _
  rw [setIntegral_indicator measurableSet_Ico, Set.inter_eq_self_of_subset_right
    (Set.Ico_subset_Ico (show 0 ≤ cumLeft q k from Finset.sum_nonneg fun _ _ ↦ hq.nonneg _)
      hR1),
    setIntegral_const, Measure.real_def, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr
      (by rw [← cumLeft_add_eq_cumRight]; linarith [hq.nonneg k])),
    smul_eq_mul, mul_one, ← cumLeft_add_eq_cumRight, add_sub_cancel_left]

private noncomputable def condOffDiagProb {n : ℕ} (p : Fin n → ℝ) (k₁ k : Fin n) : ℝ :=
  if k = k₁ then 0 else p k / (1 - p k₁)

private lemma isProbDist_condOffDiagProb {n : ℕ} {p : Fin n → ℝ} (hp : IsProbDist p)
    {k₁ : Fin n} (hp1 : p k₁ < 1) : IsProbDist (condOffDiagProb p k₁) := by
  refine isProbDist_iff.mpr ⟨fun k ↦ ?_, ?_⟩
  · dsimp only [condOffDiagProb]
    split_ifs <;> [exact le_rfl; exact div_nonneg (hp.nonneg k) (sub_pos.mpr hp1).le]
  · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k₁)]
    simp only [condOffDiagProb, ↓reduceIte, add_zero]
    rw [Finset.sum_congr rfl fun k hk ↦ ite_eq_right_iff.mpr fun h ↦
        absurd h (Finset.ne_of_mem_erase hk),
      ← Finset.sum_div, Finset.sum_erase_eq_sub (Finset.mem_univ k₁), hp.sum_eq_one,
      div_self (sub_ne_zero.mpr hp1.ne')]

private lemma simplexIntervalChoice_condOffDiagProb_ne {n : ℕ} [NeZero n] {p : Fin n → ℝ}
    (hp : IsProbDist p) {k₁ : Fin n} (hp1 : p k₁ < 1) {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    simplexIntervalChoice (condOffDiagProb p k₁) u ≠ k₁ := by
  intro h
  rw [simplexIntervalChoice_eq_iff_of_mem_Ico (isProbDist_condOffDiagProb hp hp1) hu k₁] at h
  have hzero : condOffDiagProb p k₁ k₁ = 0 := ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne
  have hle := cumLeft_add_eq_cumRight (condOffDiagProb p k₁) k₁
  rw [hzero, add_zero] at hle; rw [hle] at h
  exact (not_le_of_gt h.2) h.1

/-- Explicit threshold-and-simplex strategy for player A when `k₁ ∈ P.A`: chooses `k₁` whenever
`τ ≤ x ⟨k₁, hk₁⟩` (or always if `1 ≤ p k₁`), and otherwise samples `k ≠ k₁` proportionally to
`p k / (1 - p k₁)` via cumulative subintervals of `[0, 1)`. -/
noncomputable def tailThresholdStrategyA {n : ℕ} (P : ResourcePartition n) (k₁ : Fin n)
    (hk₁ : k₁ ∈ P.A) (τ : ℝ) (p : Fin n → ℝ) : StrategyA P where
  toFun u x _ :=
    let _ : NeZero n := ⟨Nat.ne_zero_of_lt k₁.isLt⟩
    if p k₁ ≤ 0 then simplexIntervalChoice (condOffDiagProb p k₁) u
    else if 1 ≤ p k₁ then k₁
    else if τ ≤ x ⟨k₁, hk₁⟩ then k₁
    else simplexIntervalChoice (condOffDiagProb p k₁) u
  measurable_toFun := by
    let _ : NeZero n := ⟨Nat.ne_zero_of_lt k₁.isLt⟩
    by_cases hp0 : p k₁ ≤ 0
    · simp only [hp0, ↓reduceIte]
      exact (measurable_simplexIntervalChoice (condOffDiagProb p k₁)).comp measurable_fst
    · by_cases hp1 : 1 ≤ p k₁
      · simp only [hp0, hp1, ↓reduceIte, measurable_const]
      · simp only [hp0, hp1, ↓reduceIte]
        exact Measurable.ite
          (measurableSet_le measurable_const
            ((measurable_pi_apply (⟨k₁, hk₁⟩ : P.A)).comp (measurable_fst.comp measurable_snd)))
          measurable_const
          ((measurable_simplexIntervalChoice (condOffDiagProb p k₁)).comp measurable_fst)

/-- When `1 ≤ p k₁`, `tailThresholdStrategyA` deterministically selects `k₁`. -/
@[simp]
theorem tailThresholdStrategyA_of_one_le {n : ℕ} (P : ResourcePartition n) (k₁ : Fin n)
    (hk₁ : k₁ ∈ P.A) (τ : ℝ) {p : Fin n → ℝ} (hp0 : 0 < p k₁) (hp1 : 1 ≤ p k₁)
    (u : ℝ) (x : P.A → ℝ) (z : P.AB → ℝ) :
    tailThresholdStrategyA P k₁ hk₁ τ p u x z = k₁ := by
  change (if p k₁ ≤ 0 then _ else if 1 ≤ p k₁ then k₁ else _) = k₁
  simp [not_le_of_gt hp0, hp1]

/-- When `0 < p k₁ < 1` and `τ ≤ x ⟨k₁, hk₁⟩`, `tailThresholdStrategyA` selects `k₁`. -/
theorem tailThresholdStrategyA_of_le_val {n : ℕ} (P : ResourcePartition n) (k₁ : Fin n)
    (hk₁ : k₁ ∈ P.A) (τ : ℝ) {p : Fin n → ℝ} (hp0 : 0 < p k₁) (hp1 : p k₁ < 1)
    (u : ℝ) (x : P.A → ℝ) (hx : τ ≤ x ⟨k₁, hk₁⟩) (z : P.AB → ℝ) :
    tailThresholdStrategyA P k₁ hk₁ τ p u x z = k₁ := by
  change (if p k₁ ≤ 0 then _ else if 1 ≤ p k₁ then k₁ else if τ ≤ x ⟨k₁, hk₁⟩ then k₁ else _) = k₁
  simp [not_le_of_gt hp0, not_le_of_gt hp1, hx]

/-- For `p ∈ probSimplexSet n` and `u ∈ Set.Ico 0 1`, `tailThresholdStrategyA` avoids `k₁`
whenever `p k₁ ≤ 0` or `0 < p k₁ < 1` and `x ⟨k₁, hk₁⟩ < τ`. -/
theorem tailThresholdStrategyA_ne_of_lt {n : ℕ} (P : ResourcePartition n) (k₁ : Fin n)
    (hk₁ : k₁ ∈ P.A) (τ : ℝ) {p : Fin n → ℝ} (hp : p ∈ probSimplexSet n) (hp1 : p k₁ < 1)
    {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) (x : P.A → ℝ)
    (hx : p k₁ ≤ 0 ∨ x ⟨k₁, hk₁⟩ < τ) (z : P.AB → ℝ) :
    tailThresholdStrategyA P k₁ hk₁ τ p u x z ≠ k₁ := by
  let _ : NeZero n := ⟨Nat.ne_zero_of_lt k₁.isLt⟩
  change (if p k₁ ≤ 0 then _ else if 1 ≤ p k₁ then k₁ else if τ ≤ x ⟨k₁, hk₁⟩ then k₁ else _) ≠ k₁
  rcases hx with hp0 | hlt
  · simp only [hp0, ↓reduceIte]
    exact simplexIntervalChoice_condOffDiagProb_ne (mem_probSimplexSet_iff.mp hp) hp1 hu
  · by_cases hp0 : p k₁ ≤ 0
    · simp only [hp0, ↓reduceIte]
      exact simplexIntervalChoice_condOffDiagProb_ne (mem_probSimplexSet_iff.mp hp) hp1 hu
    · simp only [hp0, ↓reduceIte, not_le_of_gt hp1, not_le_of_gt hlt]
      exact simplexIntervalChoice_condOffDiagProb_ne (mem_probSimplexSet_iff.mp hp) hp1 hu

private lemma ae_mem_Ico_of_isUniformUnit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {UA : Ω → ℝ} (hUA_unif : IsUniformUnit μ UA) (hUA_meas : Measurable UA) :
    ∀ᵐ ω ∂μ, UA ω ∈ Set.Ico (0 : ℝ) 1 := by
  rw [ae_iff]
  have hpre : {ω | UA ω ∉ Set.Ico (0 : ℝ) 1} = UA ⁻¹' (Set.Ico (0 : ℝ) 1)ᶜ := rfl
  rw [hpre, ← Measure.map_apply hUA_meas measurableSet_Ico.compl, isUniformUnit_iff.mp hUA_unif,
    Measure.restrict_apply measurableSet_Ico.compl]
  simp

/-- Choice probabilities realized by `tailThresholdStrategyA` match `p` for every `k : Fin n`. -/
theorem probA_tailThresholdStrategyA {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Fin n → Ω → ℝ) (UA : Ω → ℝ) (z : P.AB → ℝ)
    {k₁ : Fin n} (hk₁ : k₁ ∈ P.A)
    (hUA_unif : IsUniformUnit μ UA) (hIndep : IndepFun UA (W k₁) μ)
    (hUA_meas : Measurable UA) (hW_meas : Measurable (W k₁))
    (hF_cont : Continuous (cdf (μ.map (W k₁))))
    {p : Fin n → ℝ} (hp : p ∈ probSimplexSet n) (k : Fin n) :
    probA P μ W UA (tailThresholdStrategyA P k₁ hk₁
      (upperInvCdf (cdf (μ.map (W k₁))) (1 - p k₁)) p) z k = p k := by
  let _ : NeZero n := ⟨Nat.ne_zero_of_lt k₁.isLt⟩
  have hp_dist : IsProbDist p := mem_probSimplexSet_iff.mp hp
  set τ : ℝ := upperInvCdf (cdf (μ.map (W k₁))) (1 - p k₁)
  rw [probA_def]
  rcases eq_or_lt_of_le (hp_dist.nonneg k₁) with hp0 | hp0_pos
  · have hp1 : p k₁ < 1 := by linarith [hp0]
    have hq_eq : condOffDiagProb p k₁ k = p k := by
      by_cases hkk₁ : k = k₁
      · subst hkk₁; simp [condOffDiagProb, ← hp0]
      · simp [condOffDiagProb, hkk₁, ← hp0]
    have hge : ∀ ω, tailThresholdStrategyA P k₁ hk₁ τ p (UA ω) (fun j : P.A ↦ W j.1 ω) z =
        simplexIntervalChoice (condOffDiagProb p k₁) (UA ω) := fun ω ↦ by
      change (if p k₁ ≤ 0 then _ else _) = _; simp [← hp0]
    simp_rw [hge]
    rw [integral_simplexIntervalChoice hUA_unif hUA_meas (isProbDist_condOffDiagProb hp_dist hp1) k,
      hq_eq]
  rcases eq_or_lt_of_le (hp_dist.le_one k₁) with hp1 | hp1_lt
  · have hge : ∀ ω, tailThresholdStrategyA P k₁ hk₁ τ p (UA ω) (fun j : P.A ↦ W j.1 ω) z = k₁ :=
      fun ω ↦ tailThresholdStrategyA_of_one_le P k₁ hk₁ τ hp0_pos hp1.ge _ _ _
    simp_rw [hge]
    by_cases hkk₁ : k = k₁
    · subst hkk₁; simp [hp1]
    · have hpk0 : p k = 0 := by
        have hle : p k₁ + p k ≤ ∑ j : Fin n, p j := Finset.add_le_sum (fun _ _ ↦ hp_dist.nonneg _)
          (Finset.mem_univ k₁) (Finset.mem_univ k) (Ne.symm hkk₁)
        linarith [hp_dist.sum_eq_one, hp_dist.nonneg k]
      simp [Ne.symm hkk₁, hpk0]
  · have hbridge := ae_eq_upperInvCdf_le_cdf_le μ W k₁ hW_meas hF_cont hp0_pos hp1_lt
    have hmτ : MeasurableSet {ω | τ ≤ W k₁ ω} := hW_meas measurableSet_Ici
    by_cases hkk₁ : k = k₁
    · subst hkk₁
      have hae : ∀ᵐ ω ∂μ,
          (if tailThresholdStrategyA P k hk₁ τ p (UA ω) (fun j : P.A ↦ W j.1 ω) z = k
            then (1 : ℝ) else 0) = if τ ≤ W k ω then 1 else 0 := by
        filter_upwards [ae_mem_Ico_of_isUniformUnit hUA_unif hUA_meas] with ω hu
        by_cases hτ : τ ≤ W k ω
        · rw [tailThresholdStrategyA_of_le_val P k hk₁ τ hp0_pos hp1_lt (UA ω) _ hτ z]
          simp [hτ]
        · have hne := tailThresholdStrategyA_ne_of_lt P k hk₁ τ hp hp1_lt hu (fun j : P.A ↦ W j.1 ω)
            (Or.inr (lt_of_not_ge hτ)) z
          simp [hne, hτ]
      rw [integral_congr_ae hae,
        show (fun ω ↦ if τ ≤ W k ω then (1 : ℝ) else 0) = {ω | τ ≤ W k ω}.indicator 1 from by
          ext ω; simp [Set.indicator_apply],
        integral_indicator_one hmτ, measureReal_congr hbridge,
        measureReal_tailEvent μ W k hW_meas hF_cont (hp_dist.nonneg k) (hp_dist.le_one k)]
    · have hpt : ∀ ω, (if tailThresholdStrategyA P k₁ hk₁ τ p (UA ω) (fun j : P.A ↦ W j.1 ω) z = k
          then (1 : ℝ) else 0) =
          (if simplexIntervalChoice (condOffDiagProb p k₁) (UA ω) = k then (1 : ℝ) else 0) *
            (if ¬ (τ ≤ W k₁ ω) then (1 : ℝ) else 0) := fun ω ↦ by
        by_cases hτ : τ ≤ W k₁ ω
        · rw [tailThresholdStrategyA_of_le_val P k₁ hk₁ τ hp0_pos hp1_lt (UA ω) _ hτ z]
          simp [Ne.symm hkk₁, hτ]
        · have hchoice : tailThresholdStrategyA P k₁ hk₁ τ p (UA ω) (fun j : P.A ↦ W j.1 ω) z =
              simplexIntervalChoice (condOffDiagProb p k₁) (UA ω) := by
            change (if p k₁ ≤ 0 then _ else if 1 ≤ p k₁ then _ else
              if τ ≤ W k₁ ω then _ else _) = _
            simp [not_le_of_gt hp0_pos, not_le_of_gt hp1_lt, hτ]
          rw [hchoice]; simp [hτ]
      simp_rw [hpt]
      let f₁ : ℝ → ℝ := fun u ↦ if simplexIntervalChoice (condOffDiagProb p k₁) u = k then 1 else 0
      let f₂ : ℝ → ℝ := fun w ↦ if ¬ (τ ≤ w) then 1 else 0
      have hf₁m : Measurable f₁ := Measurable.ite
        ((measurable_simplexIntervalChoice (condOffDiagProb p k₁)) (measurableSet_singleton k))
        measurable_const measurable_const
      have hf₂m : Measurable f₂ :=
        Measurable.ite (measurableSet_le measurable_const measurable_id).compl
          measurable_const measurable_const
      change ∫ ω, f₁ (UA ω) * f₂ (W k₁ ω) ∂μ = p k
      rw [hIndep.integral_fun_comp_mul_comp hUA_meas.aemeasurable hW_meas.aemeasurable
        hf₁m.aestronglyMeasurable hf₂m.aestronglyMeasurable]
      have hint1 : ∫ ω, f₁ (UA ω) ∂μ = p k / (1 - p k₁) := by
        rw [integral_simplexIntervalChoice hUA_unif hUA_meas
          (isProbDist_condOffDiagProb hp_dist hp1_lt) k]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hkk₁
      have hint2 : ∫ ω, f₂ (W k₁ ω) ∂μ = 1 - p k₁ := by
        rw [show (fun ω ↦ f₂ (W k₁ ω)) = ({ω | τ ≤ W k₁ ω}ᶜ).indicator 1 from by
            ext ω; simp [f₂, Set.indicator_apply],
          integral_indicator_one hmτ.compl, probReal_compl_eq_one_sub hmτ,
          measureReal_congr hbridge,
          measureReal_tailEvent μ W k₁ hW_meas hF_cont (hp_dist.nonneg k₁) (hp_dist.le_one k₁)]
      rw [hint1, hint2, div_mul_cancel₀ _ (sub_ne_zero.mpr hp1_lt.ne')]

/-- Conditional reward mass on `k₁` realized by `tailThresholdStrategyA` equals
`condTailMass μ W k₁ (p k₁)`. -/
theorem rewardMassA_tailThresholdStrategyA {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Fin n → Ω → ℝ) (UA : Ω → ℝ) (z : P.AB → ℝ)
    {k₁ : Fin n} (hk₁ : k₁ ∈ P.A)
    (hUA_unif : IsUniformUnit μ UA) (hUA_meas : Measurable UA) (hW_meas : Measurable (W k₁))
    (hF_cont : Continuous (cdf (μ.map (W k₁))))
    {p : Fin n → ℝ} (hp : p ∈ probSimplexSet n) :
    rewardMassA P μ W UA (tailThresholdStrategyA P k₁ hk₁
      (upperInvCdf (cdf (μ.map (W k₁))) (1 - p k₁)) p) z k₁ =
      condTailMass μ W k₁ (p k₁) := by
  have hp_dist : IsProbDist p := mem_probSimplexSet_iff.mp hp
  set τ : ℝ := upperInvCdf (cdf (μ.map (W k₁))) (1 - p k₁)
  rw [rewardMassA_def]
  rcases eq_or_lt_of_le (hp_dist.nonneg k₁) with hp0 | hp0_pos
  · have hp1 : p k₁ < 1 := by linarith [hp0]
    have hae : ∀ᵐ ω ∂μ, W k₁ ω * (if tailThresholdStrategyA P k₁ hk₁ τ p (UA ω)
        (fun j : P.A ↦ W j.1 ω) z = k₁ then 1 else 0) = 0 := by
      filter_upwards [ae_mem_Ico_of_isUniformUnit hUA_unif hUA_meas] with ω hu
      have hne := tailThresholdStrategyA_ne_of_lt P k₁ hk₁ τ hp hp1 hu (fun j : P.A ↦ W j.1 ω)
        (Or.inl hp0.symm.le) z
      simp [hne]
    rw [integral_congr_ae hae, integral_zero, ← hp0, condTailMass_def, mul_zero]
  rcases eq_or_lt_of_le (hp_dist.le_one k₁) with hp1 | hp1_lt
  · have hpt : ∀ ω, W k₁ ω * (if tailThresholdStrategyA P k₁ hk₁ τ p (UA ω)
        (fun j : P.A ↦ W j.1 ω) z = k₁ then 1 else 0) = W k₁ ω := fun ω ↦ by
      rw [tailThresholdStrategyA_of_one_le P k₁ hk₁ τ hp0_pos hp1.ge]; simp
    simp_rw [hpt]
    rw [condTailMass_eq_setIntegral μ W k₁ hW_meas hF_cont (hp_dist.nonneg k₁) (hp_dist.le_one k₁),
      hp1, sub_self, show {ω | (0 : ℝ) ≤ cdf (μ.map (W k₁)) (W k₁ ω)} = Set.univ from
        Set.eq_univ_of_forall fun ω ↦ cdf_nonneg _ _, setIntegral_univ]
  · have hbridge := ae_eq_upperInvCdf_le_cdf_le μ W k₁ hW_meas hF_cont hp0_pos hp1_lt
    have hmτ : MeasurableSet {ω | τ ≤ W k₁ ω} := hW_meas measurableSet_Ici
    have hae : ∀ᵐ ω ∂μ, W k₁ ω * (if tailThresholdStrategyA P k₁ hk₁ τ p (UA ω)
        (fun j : P.A ↦ W j.1 ω) z = k₁ then 1 else 0) =
        {ω | τ ≤ W k₁ ω}.indicator (W k₁) ω := by
      filter_upwards [ae_mem_Ico_of_isUniformUnit hUA_unif hUA_meas] with ω hu
      by_cases hτ : τ ≤ W k₁ ω
      · rw [tailThresholdStrategyA_of_le_val P k₁ hk₁ τ hp0_pos hp1_lt (UA ω) _ hτ z]
        simp [hτ]
      · have hne := tailThresholdStrategyA_ne_of_lt P k₁ hk₁ τ hp hp1_lt hu (fun j : P.A ↦ W j.1 ω)
          (Or.inr (lt_of_not_ge hτ)) z
        simp [hne, hτ]
    rw [integral_congr_ae hae, integral_indicator hmτ, setIntegral_congr_set hbridge,
      condTailMass_eq_setIntegral μ W k₁ hW_meas hF_cont (hp_dist.nonneg k₁) (hp_dist.le_one k₁)]

/-- Achievability of the upper-tail reward mass for a single privately observed resource
`P.A = {k₁}` with continuous CDF: every `p ∈ probSimplexSet n` pairs with `condTailMass`
inside `achievableSet P μ W UA z`. -/
theorem condTailMass_mem_achievableSet {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Fin n → Ω → ℝ) (UA : Ω → ℝ) (z : P.AB → ℝ)
    {k₁ : Fin n} (hA : P.A = {k₁})
    (hUA_unif : IsUniformUnit μ UA) (hIndep : IndepFun UA (W k₁) μ)
    (hUA_meas : Measurable UA) (hW_meas : Measurable (W k₁))
    (hF_cont : Continuous (cdf (μ.map (W k₁))))
    {p : Fin n → ℝ} (hp : p ∈ probSimplexSet n) :
    (fun _ ↦ condTailMass μ W k₁ (p k₁), p) ∈ achievableSet P μ W UA z := by
  let hk₁ : k₁ ∈ P.A := hA ▸ Finset.mem_singleton_self k₁
  refine (mem_achievableSet_iff P μ W UA z _).mpr ⟨tailThresholdStrategyA P k₁ hk₁
    (upperInvCdf (cdf (μ.map (W k₁))) (1 - p k₁)) p, fun k ↦ (probA_tailThresholdStrategyA
      P μ W UA z hk₁ hUA_unif hIndep hUA_meas hW_meas hF_cont hp k).symm, fun j ↦ by
    rw [show j.1 = k₁ from Finset.mem_singleton.mp (hA ▸ j.2)]
    exact (rewardMassA_tailThresholdStrategyA P μ W UA z hk₁ hUA_unif hUA_meas hW_meas hF_cont
      hp).symm⟩

/-! ### 4. Reduction of `(P1.1)` to Problem `(P5)` -/

/-- When `P.A = {k₁}` and `W k₁` has a continuous CDF, replacing `q` by `condTailMass` does
not decrease the worst-case objective `worstCaseObj`. -/
theorem worstCaseObj_mergedMoment_le_condTailMass {n : ℕ} [NeZero n] {Ω : Type*}
    [MeasurableSpace Ω] (P : ResourcePartition n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {W : Fin n → Ω → ℝ} {UA : Ω → ℝ} {z : P.AB → ℝ}
    {k₁ : Fin n} (hA : P.A = {k₁})
    (hW_nonneg : ∀ k ω, 0 ≤ W k ω) (hW_meas : ∀ k, Measurable (W k))
    (hW_int : ∀ k, Integrable (W k) μ) (hz : ∀ k, 0 ≤ z k)
    (hUA_meas : Measurable UA) (hF_cont : Continuous (cdf (μ.map (W k₁))))
    {q : P.A → ℝ} {p : Fin n → ℝ} (hqp : (q, p) ∈ achievableSet P μ W UA z) :
    worstCaseObj P μ W z (mergedMoment P q p) ≤
      worstCaseObj P μ W z (mergedMoment P (fun _ ↦ condTailMass μ W k₁ (p k₁)) p) := by
  refine worstCaseObj_monotone P μ hW_nonneg hW_meas hW_int hz fun k ↦ ?_
  by_cases hk : k ∈ P.A
  · rw [mergedMoment_of_mem_A P q p hk, mergedMoment_of_mem_A P _ p hk]
    rcases Finset.mem_singleton.mp (hA ▸ hk) with rfl
    exact rewardMassA_le_condTailMass hA hqp (hW_meas k) (hW_int k) hUA_meas hF_cont
  · rw [mergedMoment_of_notMem_A P q p hk, mergedMoment_of_notMem_A P _ p hk]

/-- Simplex optimality reduction for a single privately observed resource `P.A = {k₁}` with
continuous CDF: `pStar ∈ probSimplexSet n` maximizes the reduced upper-tail objective over
`probSimplexSet n` if and only if `(fun _ ↦ condTailMass μ W k₁ (pStar k₁), pStar)` is an
achievable moment pair maximizing `worstCaseObj` over `achievableSet P μ W UA z`. -/
theorem isMaxOn_worstCaseObj_p5_iff {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {W : Fin n → Ω → ℝ} {UA : Ω → ℝ} {z : P.AB → ℝ}
    {k₁ : Fin n} (hA : P.A = {k₁})
    (hW_nonneg : ∀ k ω, 0 ≤ W k ω) (hW_meas : ∀ k, Measurable (W k))
    (hW_int : ∀ k, Integrable (W k) μ) (hz : ∀ k, 0 ≤ z k)
    (hUA_unif : IsUniformUnit μ UA) (hIndep : IndepFun UA (W k₁) μ)
    (hUA_meas : Measurable UA) (hF_cont : Continuous (cdf (μ.map (W k₁))))
    {pStar : Fin n → ℝ} (hpStar : pStar ∈ probSimplexSet n) :
    IsMaxOn
        (fun p ↦ worstCaseObj P μ W z (mergedMoment P (fun _ ↦ condTailMass μ W k₁ (p k₁)) p))
        (probSimplexSet n) pStar ↔
      (fun _ ↦ condTailMass μ W k₁ (pStar k₁), pStar) ∈ achievableSet P μ W UA z ∧
        IsMaxOn (fun qp : (P.A → ℝ) × (Fin n → ℝ) ↦
          worstCaseObj P μ W z (mergedMoment P qp.1 qp.2))
          (achievableSet P μ W UA z)
          (fun _ ↦ condTailMass μ W k₁ (pStar k₁), pStar) := by
  have hmem := fun {p} (hp : p ∈ probSimplexSet n) ↦
    condTailMass_mem_achievableSet P μ W UA z hA hUA_unif hIndep hUA_meas (hW_meas k₁) hF_cont hp
  have hsnd := snd_image_achievableSet_eq_probSimplexSet P μ hUA_unif hUA_meas hW_meas z
  refine ⟨fun hmax ↦ ⟨hmem hpStar, isMaxOn_iff.mpr fun ⟨q, p⟩ hqp ↦ ?_⟩,
    fun ⟨_, hmax⟩ ↦ isMaxOn_iff.mpr fun p hp ↦ isMaxOn_iff.mp hmax _ (hmem hp)⟩
  exact (worstCaseObj_mergedMoment_le_condTailMass P μ hA hW_nonneg hW_meas hW_int hz hUA_meas
    hF_cont hqp).trans (isMaxOn_iff.mp hmax p (hsnd ▸ ⟨(q, p), hqp, rfl⟩))

/-! ### 5. Monotonicity and Concavity of Problem `(P5)` (`main_v3.tex`, line 1507) -/

/-- When `W k₁` is nonnegative, measurable, and integrable with a continuous CDF,
`condTailMass μ W k₁` is monotone non-decreasing on `[0, 1]`. -/
theorem monotoneOn_condTailMass {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {W : Fin n → Ω → ℝ} {k₁ : Fin n}
    (hW_nn : ∀ ω, 0 ≤ W k₁ ω) (hW_meas : Measurable (W k₁)) (hW_int : Integrable (W k₁) μ)
    (hCont : Continuous (cdf (μ.map (W k₁)))) :
    MonotoneOn (condTailMass μ W k₁) (Set.Icc 0 1) := by
  intro p₁ hp₁ p₂ hp₂ hle
  rw [condTailMass_eq_setIntegral μ W k₁ hW_meas hCont hp₁.1 hp₁.2,
    condTailMass_eq_setIntegral μ W k₁ hW_meas hCont hp₂.1 hp₂.2]
  refine setIntegral_mono_set hW_int.integrableOn (ae_of_all _ hW_nn) ?_
  filter_upwards with ω hω
  exact (sub_le_sub_left hle 1).trans hω

private lemma integrable_max_sub_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} (hX_meas : Measurable X) (hX_int : Integrable X μ)
    (τ : ℝ) :
    Integrable (fun ω ↦ max (X ω - τ) 0) μ := by
  refine (hX_int.sub (integrable_const τ)).mono
    ((hX_meas.sub measurable_const).max measurable_const).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Pi.sub_apply]
  rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
  exact max_le (le_abs_self _) (abs_nonneg _)

private lemma condTailMass_le_variational {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {W : Fin n → Ω → ℝ} {k₁ : Fin n}
    (hW_meas : Measurable (W k₁)) (hW_int : Integrable (W k₁) μ)
    (hCont : Continuous (cdf (μ.map (W k₁))))
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (τ : ℝ) :
    condTailMass μ W k₁ p ≤ τ * p + ∫ ω, max (W k₁ ω - τ) 0 ∂μ := by
  let E : Set Ω := {ω | 1 - p ≤ cdf (μ.map (W k₁)) (W k₁ ω)}
  have hmE : MeasurableSet E := measurableSet_le measurable_const (hCont.measurable.comp hW_meas)
  have hLHS : condTailMass μ W k₁ p = ∫ ω, E.indicator (W k₁) ω ∂μ := by
    rw [condTailMass_eq_setIntegral μ W k₁ hW_meas hCont hp.1 hp.2, ← integral_indicator hmE]
  have hInd1 : Integrable (E.indicator (1 : Ω → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hmE
  have hRHS : τ * p + ∫ ω, max (W k₁ ω - τ) 0 ∂μ =
      ∫ ω, (τ * E.indicator (1 : Ω → ℝ) ω + max (W k₁ ω - τ) 0) ∂μ := by
    rw [integral_add (hInd1.const_mul τ) (integrable_max_sub_zero hW_meas hW_int τ),
      integral_const_mul, integral_indicator_one hmE,
      measureReal_tailEvent μ W k₁ hW_meas hCont hp.1 hp.2]
  rw [hLHS, hRHS]
  refine integral_mono (hW_int.indicator hmE)
    ((hInd1.const_mul τ).add (integrable_max_sub_zero hW_meas hW_int τ)) fun ω ↦ ?_
  by_cases hω : ω ∈ E
  · simp only [Set.indicator_of_mem hω, Pi.one_apply, mul_one]
    linarith [le_max_left (W k₁ ω - τ) 0]
  · simp only [Set.indicator_of_notMem hω, mul_zero, zero_add]
    exact le_max_right _ _

private lemma condTailMass_eq_variational {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {W : Fin n → Ω → ℝ} {k₁ : Fin n}
    (hW_meas : Measurable (W k₁)) (hW_int : Integrable (W k₁) μ)
    (hCont : Continuous (cdf (μ.map (W k₁))))
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let τ := upperInvCdf (cdf (μ.map (W k₁))) (1 - p)
    condTailMass μ W k₁ p = τ * p + ∫ ω, max (W k₁ ω - τ) 0 ∂μ := by
  intro τ
  let E : Set Ω := {ω | 1 - p ≤ cdf (μ.map (W k₁)) (W k₁ ω)}
  let T : Set Ω := {ω | τ ≤ W k₁ ω}
  have hmT : MeasurableSet T := hW_meas measurableSet_Ici
  have hbridge : T =ᵐ[μ] E := ae_eq_upperInvCdf_le_cdf_le μ W k₁ hW_meas hCont hp.1 hp.2
  have hLHS : condTailMass μ W k₁ p = ∫ ω, T.indicator (W k₁) ω ∂μ := by
    rw [condTailMass_eq_setIntegral μ W k₁ hW_meas hCont hp.1.le hp.2.le,
      ← setIntegral_congr_set hbridge, ← integral_indicator hmT]
  have hInd1 : Integrable (T.indicator (1 : Ω → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hmT
  have hRHS : τ * p + ∫ ω, max (W k₁ ω - τ) 0 ∂μ =
      ∫ ω, (τ * T.indicator (1 : Ω → ℝ) ω + max (W k₁ ω - τ) 0) ∂μ := by
    rw [integral_add (hInd1.const_mul τ) (integrable_max_sub_zero hW_meas hW_int τ),
      integral_const_mul, integral_indicator_one hmT, measureReal_congr hbridge,
      measureReal_tailEvent μ W k₁ hW_meas hCont hp.1.le hp.2.le]
  rw [hLHS, hRHS]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  by_cases hω : ω ∈ T
  · have hτ : τ ≤ W k₁ ω := hω
    simp only [Set.indicator_of_mem hω, Pi.one_apply, mul_one, max_eq_left (sub_nonneg.mpr hτ)]
    ring
  · have hτ : W k₁ ω < τ := lt_of_not_ge hω
    simp only [Set.indicator_of_notMem hω, mul_zero, zero_add,
      max_eq_right (sub_nonpos.mpr hτ.le)]

/-- When `W k₁` is measurable and integrable with a continuous CDF, `condTailMass μ W k₁` is
concave on `[0, 1]`. -/
theorem concaveOn_condTailMass {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {W : Fin n → Ω → ℝ} {k₁ : Fin n}
    (hW_meas : Measurable (W k₁)) (hW_int : Integrable (W k₁) μ)
    (hCont : Continuous (cdf (μ.map (W k₁)))) :
    ConcaveOn ℝ (Set.Icc 0 1) (condTailMass μ W k₁) := by
  refine ⟨convex_Icc 0 1, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simp
  rcases eq_or_ne p₁ p₂ with rfl | hne
  · simp only [smul_eq_mul, ← add_mul, hab, one_mul, le_rfl]
  · simp only [smul_eq_mul]
    have hp_mem : a * p₁ + b * p₂ ∈ Set.Ioo (0 : ℝ) 1 := by
      simp only [Set.mem_Ioo]
      rcases lt_or_gt_of_ne hne with hlt | hlt <;>
        exact ⟨by nlinarith [hp₁.1, hp₂.1], by nlinarith [hp₁.2, hp₂.2]⟩
    let τ : ℝ := upperInvCdf (cdf (μ.map (W k₁))) (1 - (a * p₁ + b * p₂))
    have h1 := condTailMass_le_variational μ hW_meas hW_int hCont hp₁ τ
    have h2 := condTailMass_le_variational μ hW_meas hW_int hCont hp₂ τ
    have heq := condTailMass_eq_variational μ hW_meas hW_int hCont hp_mem
    calc a * condTailMass μ W k₁ p₁ + b * condTailMass μ W k₁ p₂
        ≤ a * (τ * p₁ + ∫ ω, max (W k₁ ω - τ) 0 ∂μ) +
            b * (τ * p₂ + ∫ ω, max (W k₁ ω - τ) 0 ∂μ) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
      _ = τ * (a * p₁ + b * p₂) + (a + b) * ∫ ω, max (W k₁ ω - τ) 0 ∂μ := by ring
      _ = condTailMass μ W k₁ (a * p₁ + b * p₂) := by rw [hab, one_mul, heq]

private lemma convex_probSimplexSet (n : ℕ) : Convex ℝ (probSimplexSet n) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  have h1 := mem_probSimplexSet_iff.mp hp₁
  have h2 := mem_probSimplexSet_iff.mp hp₂
  refine mem_probSimplexSet_iff.mpr (isProbDist_iff.mpr ⟨fun k ↦ ?_, ?_⟩)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (h1.nonneg k)) (mul_nonneg hb (h2.nonneg k))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, h1.sum_eq_one, h2.sum_eq_one, mul_one]
    exact hab

/-- Concavity on `probSimplexSet n` of the reduced worst-case objective obtained by substituting
`condTailMass μ W k₁ (p k₁)` on `P.A` and `p` on `P.Aᶜ`, for nonnegative measurable integrable
rewards `W`, nonnegative `z`, and continuous `cdf (μ.map (W k₁))`. -/
theorem concaveOn_worstCaseObj_p5 {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) [IsProbabilityMeasure μ] {k₁ : Fin n}
    {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω) (hWm : ∀ k, Measurable (W k))
    (hWi : ∀ k, Integrable (W k) μ) {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k)
    (hCont : Continuous (cdf (μ.map (W k₁)))) :
    ConcaveOn ℝ (probSimplexSet n)
      (fun p ↦ worstCaseObj P μ W z (mergedMoment P (fun _ ↦ condTailMass μ W k₁ (p k₁)) p)) := by
  refine ⟨convex_probSimplexSet n, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  have h1 := mem_probSimplexSet_iff.mp hp₁
  have h2 := mem_probSimplexSet_iff.mp hp₂
  let m : (Fin n → ℝ) → (Fin n → ℝ) :=
    fun p ↦ mergedMoment P (fun _ ↦ condTailMass μ W k₁ (p k₁)) p
  have hconc := (concaveOn_worstCaseObj P μ hWm hWi z).2
    (Set.mem_univ (m p₁)) (Set.mem_univ (m p₂)) ha hb hab
  have hmono : worstCaseObj P μ W z (a • m p₁ + b • m p₂) ≤
      worstCaseObj P μ W z (m (a • p₁ + b • p₂)) := by
    refine worstCaseObj_monotone P μ hW hWm hWi hz fun j ↦ ?_
    simp only [m, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hj : j ∈ P.A
    · simp only [mergedMoment_of_mem_A P _ _ hj]
      have htail := (concaveOn_condTailMass μ (hWm k₁) (hWi k₁) hCont).2
        ⟨h1.nonneg k₁, h1.le_one k₁⟩ ⟨h2.nonneg k₁, h2.le_one k₁⟩ ha hb hab
      simpa only [smul_eq_mul] using htail
    · simp only [mergedMoment_of_notMem_A P _ _ hj]
      rfl
  exact hconc.trans hmono

end Papers.arxiv_2306_08791
