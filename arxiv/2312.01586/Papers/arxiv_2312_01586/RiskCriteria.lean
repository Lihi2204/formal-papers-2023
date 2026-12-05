module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Xia, Zhihui Yu, Peter W. Glynn, "On the
   Maximization of Long-Run Reward CVaR for Markov Decision Processes", arXiv:2312.01586,
   https://arxiv.org/abs/2312.01586. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.TotalVariationAmbiguity

import TauCeti.Probability.Quantile.Map

/-!
# Left/Right CVaR Identities and Bounded Rockafellar–Uryasev Formula

Section 2.1 (`\label{sec:cvr}`) preliminaries for Xia–Yu–Glynn (*On the Maximization of
Long-Run Reward CVaR for Markov Decision Processes*, `arXiv:2312.01586v1`):

* Left-tailed CVaR (`leftExpectedShortfall`, `finCVaRLeft`), reflection duality
  `\mathrm{CVaR}_\alpha(\xi) = -\widehat{\mathrm{CVaR}}_{1-\alpha}(-\xi)`, and convex
  expectation decomposition
  `(1-\alpha)\mathrm{CVaR}_\alpha(\xi) + \alpha \widehat{\mathrm{CVaR}}_\alpha(\xi) = E[\xi]`.
* Unbounded and bounded-domain Rockafellar–Uryasev variational formulas (`\label{equ:CVaR}`).

## Main declarations

* `Papers.«arxiv-2312.01586».leftExpectedShortfall`, `Papers.«arxiv-2312.01586».finCVaRLeft`,
  `Papers.«arxiv-2312.01586».expectedShortfall_eq_neg_leftExpectedShortfall`,
  `Papers.«arxiv-2312.01586».one_sub_mul_expectedShortfall_add_mul_leftExpectedShortfall`,
  `Papers.«arxiv-2312.01586».finCVaR_eq_neg_finCVaRLeft`,
  `Papers.«arxiv-2312.01586».finCVaRLeft_eq_leftExpectedShortfall`,
  `Papers.«arxiv-2312.01586».one_sub_mul_finCVaR_add_mul_finCVaRLeft`.
* `Papers.«arxiv-2312.01586».valueAtRisk_mem_Icc`,
  `Papers.«arxiv-2312.01586».rvValueAtRisk_mem_Icc`,
  `Papers.«arxiv-2312.01586».expectedShortfall_mem_Icc`,
  `Papers.«arxiv-2312.01586».rvExpectedShortfall_mem_Icc`,
  `Papers.«arxiv-2312.01586».isLeast_rockafellarUryasevObj`,
  `Papers.«arxiv-2312.01586».isLeast_rockafellarUryasevObj_Icc`,
  `Papers.«arxiv-2312.01586».expectedShortfall_eq_sInf_rockafellarUryasev_Icc`,
  `Papers.«arxiv-2312.01586».rvExpectedShortfall_eq_sInf_rockafellarUryasev_Icc`.
* `Papers.«arxiv-2312.01586».finVaR_mem_Icc`,
  `Papers.«arxiv-2312.01586».isLeast_finCVaR_rockafellarUryasev`,
  `Papers.«arxiv-2312.01586».isLeast_rockafellarUryasev_Icc`,
  `Papers.«arxiv-2312.01586».finCVaR_eq_sInf_rockafellarUryasev_Icc`,
  `Papers.«arxiv-2312.01586».isMinOn_rockafellarUryasev_Icc_finVaR`,
  `Papers.«arxiv-2312.01586».finCVaR_mem_Icc`.

## Source correspondence

* Section 2.1 (`\label{sec:cvr}`): `VaR` (`finVaR`), `eq_CVaR` (`finCVaR`), left/right CVaR
  relations, `equ:CVaR`.

-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2312_01586

/-- Measure-theoretic **left-tailed CVaR** at level `α : ℝ`, defined as
`α⁻¹ * ∫ u in Ioo 0 α, μ.quantile u`. -/
noncomputable def leftExpectedShortfall (μ : Measure ℝ) (α : ℝ) : ℝ :=
  α⁻¹ * ∫ u in Set.Ioo (0 : ℝ) α, μ.quantile u

/-- Definitional equality for `leftExpectedShortfall`. -/
lemma leftExpectedShortfall_def (μ : Measure ℝ) (α : ℝ) :
    leftExpectedShortfall μ α = α⁻¹ * ∫ u in Set.Ioo (0 : ℝ) α, μ.quantile u := by
  rfl

/-- Pointwise evaluation of `leftExpectedShortfall`. -/
@[simp, grind =]
lemma leftExpectedShortfall_apply (μ : Measure ℝ) (α : ℝ) :
    leftExpectedShortfall μ α = α⁻¹ * ∫ u in Set.Ioo (0 : ℝ) α, μ.quantile u := by
  rfl

/-- At level `1`, left-tailed CVaR equals the expectation `∫ x, x ∂μ`. -/
theorem leftExpectedShortfall_one (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    leftExpectedShortfall μ 1 = ∫ x, x ∂μ := by
  rw [leftExpectedShortfall_apply, inv_one, one_mul, Measure.setIntegral_quantile_eq_integral]

private lemma setIntegral_quantile_neg_Ioo {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    ∫ u in Set.Ioo (1 - b) (1 - a), (μ.neg).quantile u =
      -∫ u in Set.Ioo a b, μ.quantile u := by
  have hsub1 : Set.Ioo (1 - b) (1 - a) ⊆ Set.Ioo (0 : ℝ) 1 :=
    Set.Ioo_subset_Ioo (by linarith) (by linarith)
  have hmp : MeasurePreserving (fun u : ℝ ↦ 1 - u) volume volume := by
    have hcomp : (fun u : ℝ ↦ 1 - u) = (fun x : ℝ ↦ 1 + x) ∘ (fun u : ℝ ↦ -u) := by
      ext u; simp [sub_eq_add_neg]
    rw [hcomp]
    exact (measurePreserving_add_left volume (1 : ℝ)).comp (Measure.measurePreserving_neg volume)
  have hcnt := (Measure.monotoneOn_quantile μ).countable_not_continuousWithinAt
  have hnull : volume ((fun u : ℝ ↦ 1 - u) ⁻¹' {t ∈ Set.Ioo (0 : ℝ) 1 |
      ¬ ContinuousWithinAt μ.quantile (Set.Ioo (0 : ℝ) 1) t}) = 0 := by
    rw [hmp.measure_preimage hcnt.measurableSet.nullMeasurableSet]
    exact hcnt.measure_zero volume
  have hae : ∀ᵐ u ∂volume, u ∉ (fun u : ℝ ↦ 1 - u) ⁻¹' {t ∈ Set.Ioo (0 : ℝ) 1 |
      ¬ ContinuousWithinAt μ.quantile (Set.Ioo (0 : ℝ) 1) t} := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hnull
  have hae_eq : ∀ᵐ u ∂volume, u ∈ Set.Ioo (1 - b) (1 - a) →
      (μ.neg).quantile u = -μ.quantile (1 - u) := by
    filter_upwards [hae] with u hu_not hu_mem
    have hu' := hsub1 hu_mem
    have h1u : 1 - u ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hu'.2], by linarith [hu'.1]⟩
    have hcw : ContinuousWithinAt μ.quantile (Set.Ioo (0 : ℝ) 1) (1 - u) := by
      by_contra h
      exact hu_not ⟨h1u, h⟩
    have hca : ContinuousAt μ.quantile (1 - u) :=
      hcw.continuousAt (Ioo_mem_nhds h1u.1 h1u.2)
    rw [Measure.quantile_neg hu'.1 hu'.2,
      Measure.upperQuantile_eq_quantile_of_continuousWithinAt μ hca.continuousWithinAt]
  rw [setIntegral_congr_ae measurableSet_Ioo hae_eq]
  let e : ℝ ≃ᵐ ℝ :=
    { toFun := fun u ↦ 1 - u
      invFun := fun u ↦ 1 - u
      left_inv := fun u ↦ by ring
      right_inv := fun u ↦ by ring
      measurable_toFun := measurable_const.sub measurable_id
      measurable_invFun := measurable_const.sub measurable_id }
  have hmpe : MeasurePreserving e volume volume := hmp
  have hind : ∀ u : ℝ,
      (Set.Ioo (1 - b) (1 - a)).indicator (fun u ↦ -μ.quantile (1 - u)) u =
        (Set.Ioo a b).indicator (fun w ↦ -μ.quantile w) (e u) := fun u ↦ by
    by_cases h : e u ∈ Set.Ioo a b
    · have he : 1 - u ∈ Set.Ioo a b := h
      have h' : u ∈ Set.Ioo (1 - b) (1 - a) := ⟨by linarith [he.2], by linarith [he.1]⟩
      simp [e, he, h']
    · have he : 1 - u ∉ Set.Ioo a b := h
      have h' : u ∉ Set.Ioo (1 - b) (1 - a) := fun hu ↦ he ⟨by linarith [hu.2], by linarith [hu.1]⟩
      simp [e, he, h']
  rw [← integral_indicator measurableSet_Ioo]
  simp_rw [hind]
  rw [hmpe.integral_comp' (fun w ↦ (Set.Ioo a b).indicator (fun z ↦ -μ.quantile z) w),
    integral_indicator measurableSet_Ioo, integral_neg]

/-- Reflection duality between right-tailed and left-tailed expected shortfall for `α ∈ (0, 1)`:
`expectedShortfall μ α = -leftExpectedShortfall μ.neg (1 - α)`. -/
theorem expectedShortfall_eq_neg_leftExpectedShortfall {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    expectedShortfall μ α = -leftExpectedShortfall μ.neg (1 - α) := by
  rw [expectedShortfall_apply, leftExpectedShortfall_apply]
  have hset := setIntegral_quantile_neg_Ioo (μ := μ) hα.1.le le_rfl
  rw [sub_self] at hset
  rw [hset]
  ring

/-- Convex-combination expectation identity `(1 - α) * ES_α(μ) + α * \widehat{ES}_α(μ) = E[μ]`
for `α ∈ (0, 1)` and integrable `μ`. -/
theorem one_sub_mul_expectedShortfall_add_mul_leftExpectedShortfall
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable id μ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - α) * expectedShortfall μ α + α * leftExpectedShortfall μ α = ∫ x, x ∂μ := by
  have hq : IntegrableOn μ.quantile (Set.Ioo 0 1) :=
    (Measure.integrableOn_quantile_iff μ).mpr hμ
  have hq1 : IntegrableOn μ.quantile (Set.Ioo 0 α) :=
    hq.mono_set (Set.Ioo_subset_Ioo le_rfl hα.2.le)
  have hq2 : IntegrableOn μ.quantile (Set.Ioo α 1) :=
    hq.mono_set (Set.Ioo_subset_Ioo hα.1.le le_rfl)
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) α) (Set.Ioo α 1) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ (hx1.2.trans hx2.1).false
  have hunion : Set.Ioo (0 : ℝ) α ∪ Set.Ioo α 1 = Set.Ioo (0 : ℝ) 1 \ {α} :=
    Set.Ioo_union_Ioo_eq_Ioo_sdiff_singleton hα.1.le hα.2.le
  have hae_set : (Set.Ioo (0 : ℝ) 1 \ {α} : Set ℝ) =ᵐ[volume] Set.Ioo (0 : ℝ) 1 :=
    (Set.countable_singleton α).ae_notMem volume |>.mono fun x hx ↦ by
      simp [Set.mem_sdiff, hx]
  have hsum_int : (∫ u in Set.Ioo (0 : ℝ) α, μ.quantile u) +
      (∫ u in Set.Ioo α 1, μ.quantile u) = ∫ x, x ∂μ := by
    rw [← setIntegral_union hdisj measurableSet_Ioo hq1 hq2, hunion,
      setIntegral_congr_set hae_set, Measure.setIntegral_quantile_eq_integral]
  rw [expectedShortfall_apply, leftExpectedShortfall_apply,
    mul_inv_cancel_left₀ (sub_pos.mpr hα.2).ne', mul_inv_cancel_left₀ hα.1.ne']
  linarith [hsum_int]

/-- Finite-space **left-tailed CVaR** at level `α : ℝ`, matching `finCVaR` via
`finCVaRLeft q α Z = -finCVaR q (1 - α) (-Z)`. -/
noncomputable def finCVaRLeft {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (q : Ω → ℝ) (α : ℝ) (Z : Ω → ℝ) : ℝ :=
  -finCVaR q (1 - α) (-Z)

/-- Definitional equality for `finCVaRLeft`. -/
lemma finCVaRLeft_def {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (q : Ω → ℝ) (α : ℝ) (Z : Ω → ℝ) :
    finCVaRLeft q α Z = -finCVaR q (1 - α) (-Z) := by
  rfl

/-- Right-tailed to left-tailed CVaR duality identity `CVaR_α(ξ) = -\widehat{CVaR}_{1-α}(-ξ)`. -/
theorem finCVaR_eq_neg_finCVaRLeft {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (q : Ω → ℝ) (α : ℝ) (Z : Ω → ℝ) :
    finCVaR q α Z = -finCVaRLeft q (1 - α) (-Z) := by
  simp [finCVaRLeft_def]

/-- Endpoint value of `finCVaRLeft` for `1 ≤ α`. -/
@[simp, grind =]
theorem finCVaRLeft_of_one_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (q : Ω → ℝ) {α : ℝ} (hα : 1 ≤ α) (Z : Ω → ℝ) :
    finCVaRLeft q α Z = ∑ ω : Ω, q ω * Z ω := by
  rw [finCVaRLeft_def, finCVaR_of_nonpos q (by linarith)]
  simp [← Finset.sum_neg_distrib]

/-- Endpoint value of `finCVaRLeft` for `α ≤ 0`. -/
@[simp, grind =]
theorem finCVaRLeft_of_nonpos {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (q : Ω → ℝ) {α : ℝ} (hα : α ≤ 0) (Z : Ω → ℝ) :
    finCVaRLeft q α Z = Finset.univ.inf' Finset.univ_nonempty Z := by
  rw [finCVaRLeft_def, finCVaR_of_one_le q (by linarith)]
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' Finset.univ_nonempty Z fun ω _ ↦ ?_
    rw [neg_le]
    exact Finset.le_sup' (-Z) (Finset.mem_univ ω)
  · rw [le_neg]
    refine Finset.sup'_le Finset.univ_nonempty (-Z) fun ω _ ↦ ?_
    exact neg_le_neg (Finset.inf'_le Z (Finset.mem_univ ω))

/-- Bridge between finite left-tailed CVaR `finCVaRLeft` and integral `leftExpectedShortfall`
for `α ∈ (0, 1)`. -/
theorem finCVaRLeft_eq_leftExpectedShortfall {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {q : Ω → ℝ} (hq : IsProbDist q)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (Z : Ω → ℝ) :
    finCVaRLeft q α Z = leftExpectedShortfall (hq.toPMF.toMeasure.map Z) α := by
  let _ : IsProbabilityMeasure hq.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure hq.toPMF
  let _ : IsProbabilityMeasure (hq.toPMF.toMeasure.map Z) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite Z).aemeasurable).mpr inferInstance
  have h1α : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, by linarith [hα.1]⟩
  have hmap_neg : hq.toPMF.toMeasure.map (-Z) = (hq.toPMF.toMeasure.map Z).neg := by
    rw [Measure.neg_def, Measure.map_map measurable_neg (measurable_of_finite Z)]
    rfl
  have hneg_neg : (hq.toPMF.toMeasure.map Z).neg.neg = hq.toPMF.toMeasure.map Z := by
    rw [Measure.neg_def, Measure.neg_def, Measure.map_map measurable_neg measurable_neg]
    have hid : (Neg.neg ∘ Neg.neg : ℝ → ℝ) = id := funext neg_neg
    rw [hid, Measure.map_id]
  rw [finCVaRLeft_def, finCVaR_eq_rvExpectedShortfall hq h1α (-Z), rvExpectedShortfall_apply,
    hmap_neg, expectedShortfall_eq_neg_leftExpectedShortfall h1α, neg_neg, sub_sub_cancel,
    hneg_neg]

/-- Expectation decomposition `(1 - α) * finCVaR q α Z + α * finCVaRLeft q α Z = ∑ ω, q ω * Z ω`
for `α ∈ (0, 1)`. -/
theorem one_sub_mul_finCVaR_add_mul_finCVaRLeft {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {q : Ω → ℝ} (hq : IsProbDist q) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (Z : Ω → ℝ) :
    (1 - α) * finCVaR q α Z + α * finCVaRLeft q α Z = ∑ ω : Ω, q ω * Z ω := by
  let _ : MeasurableSpace Ω := ⊤
  have _ : MeasurableSingletonClass Ω := ⟨fun _ ↦ trivial⟩
  let _ : IsProbabilityMeasure hq.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure hq.toPMF
  let _ : IsProbabilityMeasure (hq.toPMF.toMeasure.map Z) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite Z).aemeasurable).mpr inferInstance
  have hint_id : Integrable id (hq.toPMF.toMeasure.map Z) :=
    (integrable_map_measure aestronglyMeasurable_id (measurable_of_finite Z).aemeasurable).mpr
      Integrable.of_finite
  rw [finCVaR_eq_rvExpectedShortfall hq hα Z, rvExpectedShortfall_apply,
    finCVaRLeft_eq_leftExpectedShortfall hq hα Z,
    one_sub_mul_expectedShortfall_add_mul_leftExpectedShortfall hint_id hα]
  change ∫ x, id x ∂(hq.toPMF.toMeasure.map Z) = ∑ ω : Ω, q ω * Z ω
  rw [integral_map (measurable_of_finite Z).aemeasurable aestronglyMeasurable_id,
    integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [Measure.real_def, PMF.toMeasure_apply_singleton _ ω (measurableSet_singleton ω),
    hq.toReal_toPMF_apply, smul_eq_mul, id_eq]

private lemma integrable_id_of_ae_mem_Icc {μ : Measure ℝ} [IsFiniteMeasure μ]
    {L U : ℝ} (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc L U) : Integrable id μ := by
  refine Integrable.of_bound aestronglyMeasurable_id (max |L| |U|) ?_
  filter_upwards [hμ] with x hx
  rw [id_eq, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hx.1, neg_abs_le L, le_max_left |L| |U|],
    by linarith [hx.2, le_abs_self U, le_max_right |L| |U|]⟩

/-- For a probability measure supported almost everywhere on `[L, U]`, `valueAtRisk μ α ∈ [L, U]`
for `α ∈ (0, 1)`. -/
theorem valueAtRisk_mem_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {L U : ℝ} (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc L U) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    valueAtRisk μ α ∈ Set.Icc L U := by
  rw [valueAtRisk_apply]
  exact ordConnected_Icc.quantile_mem hμ hα.1 hα.2

/-- For an almost surely `[L, U]`-valued random variable `X`, `rvValueAtRisk P α X ∈ [L, U]`
for `α ∈ (0, 1)`. -/
theorem rvValueAtRisk_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L U : ℝ} {X : Ω → ℝ} (hXm : AEMeasurable X P)
    (hX : ∀ᵐ ω ∂P, X ω ∈ Set.Icc L U) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    rvValueAtRisk P α X ∈ Set.Icc L U := by
  rw [rvValueAtRisk_apply]
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hXm).mpr inferInstance
  exact valueAtRisk_mem_Icc ((ae_map_iff hXm measurableSet_Icc).mpr hX) hα

/-- For a probability measure supported almost everywhere on `[L, U]`,
`expectedShortfall μ α ∈ [L, U]` for `α ∈ [0, 1)`. -/
theorem expectedShortfall_mem_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {L U : ℝ} (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc L U) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    expectedShortfall μ α ∈ Set.Icc L U := by
  have hInt : Integrable id μ := integrable_id_of_ae_mem_Icc hμ
  have hL_int : L ≤ ∫ x, x ∂μ := by
    calc L = ∫ _ : ℝ, L ∂μ := by simp
      _ ≤ ∫ x, x ∂μ := integral_mono_ae (integrable_const L) hInt (hμ.mono fun _ hx ↦ hx.1)
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · rw [expectedShortfall_zero]
    refine ⟨hL_int, ?_⟩
    calc ∫ x, x ∂μ ≤ ∫ _ : ℝ, U ∂μ :=
        integral_mono_ae hInt (integrable_const U) (hμ.mono fun _ hx ↦ hx.2)
      _ = U := by simp
  · have hα' : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα0, hα.2⟩
    refine ⟨hL_int.trans (integral_le_expectedShortfall hInt hα), ?_⟩
    have hle : expectedShortfall μ α ≤ rockafellarUryasevObj μ α U :=
      expectedShortfall_le_rockafellarUryasevObj hInt hα' U
    have hmax0 : ∀ᵐ x ∂μ, max (x - U) 0 = 0 :=
      hμ.mono fun x hx ↦ max_eq_right (sub_nonpos.mpr hx.2)
    rw [rockafellarUryasevObj_apply, integral_congr_ae hmax0, integral_zero, mul_zero,
      add_zero] at hle
    exact hle

/-- For an almost surely `[L, U]`-valued random variable `X`,
`rvExpectedShortfall P α X ∈ [L, U]` for `α ∈ [0, 1)`. -/
theorem rvExpectedShortfall_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L U : ℝ} {X : Ω → ℝ} (hXm : AEMeasurable X P)
    (hX : ∀ᵐ ω ∂P, X ω ∈ Set.Icc L U) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    rvExpectedShortfall P α X ∈ Set.Icc L U := by
  rw [rvExpectedShortfall_apply]
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hXm).mpr inferInstance
  exact expectedShortfall_mem_Icc ((ae_map_iff hXm measurableSet_Icc).mpr hX) hα

/-- **Rockafellar–Uryasev variational characterization** (unbounded domain): for an integrable
probability measure `μ` on `ℝ` and `α ∈ (0, 1)`, the Rockafellar–Uryasev objective attains
`expectedShortfall μ α` as its global minimum over `ℝ` at `valueAtRisk μ α`. -/
theorem isLeast_rockafellarUryasevObj {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsLeast (Set.range (rockafellarUryasevObj μ α)) (expectedShortfall μ α) :=
  ⟨⟨valueAtRisk μ α, rockafellarUryasevObj_valueAtRisk hμ hα⟩,
    by rintro _ ⟨y, rfl⟩; exact expectedShortfall_le_rockafellarUryasevObj hμ hα y⟩

/-- **Bounded Rockafellar–Uryasev variational characterization** for a probability measure
supported almost everywhere on `[L, U]`: for `α ∈ (0, 1)`, the Rockafellar–Uryasev objective
attains `expectedShortfall μ α` as its minimum over `[L, U]` at `valueAtRisk μ α`. -/
theorem isLeast_rockafellarUryasevObj_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {L U : ℝ} (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc L U) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsLeast ((fun y : ℝ ↦ rockafellarUryasevObj μ α y) '' Set.Icc L U)
      (expectedShortfall μ α) := by
  have hInt : Integrable id μ := integrable_id_of_ae_mem_Icc hμ
  refine ⟨⟨valueAtRisk μ α, valueAtRisk_mem_Icc hμ hα,
    rockafellarUryasevObj_valueAtRisk hInt hα⟩, ?_⟩
  rintro _ ⟨y, _, rfl⟩
  exact expectedShortfall_le_rockafellarUryasevObj hInt hα y

/-- Bounded-domain Rockafellar–Uryasev `sInf` formula over `[L, U]` for a probability measure
supported almost everywhere on `[L, U]`. -/
theorem expectedShortfall_eq_sInf_rockafellarUryasev_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {L U : ℝ} (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc L U) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    expectedShortfall μ α =
      sInf ((fun y : ℝ ↦ rockafellarUryasevObj μ α y) '' Set.Icc L U) :=
  (isLeast_rockafellarUryasevObj_Icc hμ hα).csInf_eq.symm

/-- Bounded-domain Rockafellar–Uryasev `sInf` formula over `[L, U]` for an almost surely
`[L, U]`-valued random variable `X`. -/
theorem rvExpectedShortfall_eq_sInf_rockafellarUryasev_Icc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {L U : ℝ} {X : Ω → ℝ}
    (hXm : AEMeasurable X P) (hX : ∀ᵐ ω ∂P, X ω ∈ Set.Icc L U)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    rvExpectedShortfall P α X =
      sInf ((fun y : ℝ ↦ y + (1 - α)⁻¹ * ∫ ω, max (X ω - y) 0 ∂P) '' Set.Icc L U) := by
  rw [rvExpectedShortfall_apply]
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hXm).mpr inferInstance
  rw [expectedShortfall_eq_sInf_rockafellarUryasev_Icc
    ((ae_map_iff hXm measurableSet_Icc).mpr hX) hα]
  have hfun : (fun y : ℝ ↦ rockafellarUryasevObj (P.map X) α y) =
      fun y : ℝ ↦ y + (1 - α)⁻¹ * ∫ ω, max (X ω - y) 0 ∂P := funext fun y ↦ by
    rw [rockafellarUryasevObj_apply,
      integral_map hXm (Continuous.aestronglyMeasurable (by fun_prop))]
  rw [hfun]

/-- If `Z ω ∈ [L, U]` everywhere, then `finVaR q α Z ∈ [L, U]` for `α ∈ (0, 1]`. -/
theorem finVaR_mem_Icc {Ω : Type*} [Fintype Ω] {q : Ω → ℝ} (hq : IsProbDist q)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) {L U : ℝ} {Z : Ω → ℝ} (hZ : ∀ ω, Z ω ∈ Set.Icc L U) :
    finVaR q α Z ∈ Set.Icc L U := by
  obtain ⟨ω₀, _, hω₀⟩ := exists_pos_eq_finVaR hq hα Z
  exact hω₀ ▸ hZ ω₀

private lemma finCVaR_le_rockafellarUryasev {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {q : Ω → ℝ} (hq : IsProbDist q) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (Z : Ω → ℝ) (y : ℝ) :
    finCVaR q α Z ≤ y + (1 - α)⁻¹ * ∑ ω : Ω, q ω * max (Z ω - y) 0 := by
  let _ : MeasurableSpace Ω := ⊤
  have _ : MeasurableSingletonClass Ω := ⟨fun _ ↦ trivial⟩
  let _ : IsProbabilityMeasure hq.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure hq.toPMF
  let _ : IsProbabilityMeasure (hq.toPMF.toMeasure.map Z) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite Z).aemeasurable).mpr inferInstance
  have hint_id : Integrable id (hq.toPMF.toMeasure.map Z) :=
    (integrable_map_measure aestronglyMeasurable_id (measurable_of_finite Z).aemeasurable).mpr
      Integrable.of_finite
  have hle := expectedShortfall_le_rockafellarUryasevObj hint_id hα y
  rw [← rvExpectedShortfall_apply, ← finCVaR_eq_rvExpectedShortfall hq hα Z,
    rockafellarUryasevObj_apply,
    integral_map (measurable_of_finite Z).aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop)),
    integral_fintype Integrable.of_finite] at hle
  refine hle.trans_eq ?_
  congr 1; congr 1
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [Measure.real_def, PMF.toMeasure_apply_singleton _ ω (measurableSet_singleton ω),
    hq.toReal_toPMF_apply, smul_eq_mul]

/-- **Rockafellar–Uryasev variational characterization** (unbounded domain): for a finite
probability distribution `q` and `α ∈ (0, 1)`, the Rockafellar–Uryasev objective attains
`finCVaR q α Z` as its global minimum over `ℝ` at `finVaR q α Z`. -/
theorem isLeast_finCVaR_rockafellarUryasev {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {q : Ω → ℝ} (hq : IsProbDist q) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (Z : Ω → ℝ) :
    IsLeast (Set.range fun y : ℝ ↦ y + (1 - α)⁻¹ * ∑ ω : Ω, q ω * max (Z ω - y) 0)
      (finCVaR q α Z) :=
  ⟨⟨finVaR q α Z, (finCVaR_of_mem_Ioo q hα Z).symm⟩,
    by rintro _ ⟨y, rfl⟩; exact finCVaR_le_rockafellarUryasev hq hα Z y⟩

/-- **Bounded Rockafellar–Uryasev variational characterization**: when `Z ω ∈ [L, U]` and
`α ∈ (0, 1)`, the Rockafellar–Uryasev objective attains `finCVaR q α Z` as its minimum over
`[L, U]` at `finVaR q α Z`. -/
theorem isLeast_rockafellarUryasev_Icc {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {q : Ω → ℝ} (hq : IsProbDist q) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {L U : ℝ} {Z : Ω → ℝ} (hZ : ∀ ω, Z ω ∈ Set.Icc L U) :
    IsLeast ((fun y : ℝ ↦ y + (1 - α)⁻¹ * ∑ ω : Ω, q ω * max (Z ω - y) 0) '' Set.Icc L U)
      (finCVaR q α Z) :=
  ⟨⟨finVaR q α Z, finVaR_mem_Icc hq ⟨hα.1, hα.2.le⟩ hZ, (finCVaR_of_mem_Ioo q hα Z).symm⟩,
    by rintro _ ⟨y, _, rfl⟩; exact finCVaR_le_rockafellarUryasev hq hα Z y⟩

/-- Bounded-domain Rockafellar–Uryasev `sInf` formula over `[L, U]` (`\label{equ:CVaR}`). -/
theorem finCVaR_eq_sInf_rockafellarUryasev_Icc {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {q : Ω → ℝ} (hq : IsProbDist q) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {L U : ℝ} {Z : Ω → ℝ} (hZ : ∀ ω, Z ω ∈ Set.Icc L U) :
    finCVaR q α Z =
      sInf ((fun y : ℝ ↦ y + (1 - α)⁻¹ * ∑ ω : Ω, q ω * max (Z ω - y) 0) '' Set.Icc L U) :=
  (isLeast_rockafellarUryasev_Icc hq hα hZ).csInf_eq.symm

/-- `finVaR q α Z` minimizes the Rockafellar–Uryasev objective over `[L, U]`. -/
theorem isMinOn_rockafellarUryasev_Icc_finVaR {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {q : Ω → ℝ} (hq : IsProbDist q) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {L U : ℝ} {Z : Ω → ℝ} (hZ : ∀ ω, Z ω ∈ Set.Icc L U) :
    IsMinOn (fun y : ℝ ↦ y + (1 - α)⁻¹ * ∑ ω : Ω, q ω * max (Z ω - y) 0)
      (Set.Icc L U) (finVaR q α Z) := fun y hy ↦
  (finCVaR_of_mem_Ioo q hα Z).symm.trans_le
    ((isLeast_rockafellarUryasev_Icc hq hα hZ).2 ⟨y, hy, rfl⟩)

/-- Bounds `L ≤ finCVaR q α Z ≤ U` when `Z ω ∈ [L, U]` everywhere and `α ∈ [0, 1]`. -/
theorem finCVaR_mem_Icc {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {q : Ω → ℝ} (hq : IsProbDist q) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {L U : ℝ} {Z : Ω → ℝ} (hZ : ∀ ω, Z ω ∈ Set.Icc L U) :
    finCVaR q α Z ∈ Set.Icc L U := by
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · rw [finCVaR_of_nonpos q le_rfl]
    refine ⟨?_, ?_⟩
    · calc L = ∑ ω : Ω, q ω * L := by rw [← Finset.sum_mul, hq.sum_eq_one, one_mul]
        _ ≤ ∑ ω : Ω, q ω * Z ω := Finset.sum_le_sum fun ω _ ↦
            mul_le_mul_of_nonneg_left (hZ ω).1 (hq.nonneg ω)
    · calc ∑ ω : Ω, q ω * Z ω ≤ ∑ ω : Ω, q ω * U := Finset.sum_le_sum fun ω _ ↦
            mul_le_mul_of_nonneg_left (hZ ω).2 (hq.nonneg ω)
        _ = U := by rw [← Finset.sum_mul, hq.sum_eq_one, one_mul]
  · rcases eq_or_lt_of_le hα.2 with rfl | hα1
    · rw [finCVaR_of_one_le q le_rfl]
      obtain ⟨ω₀⟩ := ‹Nonempty Ω›
      exact ⟨(hZ ω₀).1.trans (Finset.le_sup' Z (Finset.mem_univ ω₀)),
        Finset.sup'_le _ _ fun ω _ ↦ (hZ ω).2⟩
    · have hmem := finVaR_mem_Icc hq ⟨hα0, hα1.le⟩ hZ
      have hru := isLeast_rockafellarUryasev_Icc hq ⟨hα0, hα1⟩ hZ
      refine ⟨?_, hru.2 ⟨U, ⟨hmem.1.trans hmem.2, le_rfl⟩, ?_⟩⟩
      · have hle : L ≤ finVaR q α Z := hmem.1
        have hsum_nn : 0 ≤ (1 - α)⁻¹ * ∑ ω : Ω, q ω * max (Z ω - finVaR q α Z) 0 :=
          mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hα1).le)
            (Finset.sum_nonneg fun ω _ ↦ mul_nonneg (hq.nonneg ω) (le_max_right _ _))
        linarith [finCVaR_of_mem_Ioo q ⟨hα0, hα1⟩ Z]
      · have hmax0 : ∀ ω : Ω, max (Z ω - U) 0 = 0 := fun ω ↦ max_eq_right (sub_nonpos.mpr (hZ ω).2)
        simp [hmax0]

end Papers.arxiv_2312_01586
