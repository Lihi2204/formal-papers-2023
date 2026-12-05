module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Hernandez, Angel Garcia-Fernandez,
   Simon Maskell, "Non-Myopic Sensor Control for Target Search and Track Using a Sample-Based
   GOSPA Implementation", arXiv:2308.07088, https://arxiv.org/abs/2308.07088. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07088.MultiStepGospa
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Probability.Moments.Mixture
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Detection-Sequence Disintegration and Variance-Reduced Stratified AMMS-GOSPA Sampling

This module formalizes the general and efficient detection-conditioned Monte Carlo estimators for
the Average Minimum Mean Squared GOSPA (AMMS-GOSPA) error from Sections 5.1–5.3 and Section 6.2.2
of Hernandez, Garcia-Fernandez, and Maskell (`arXiv:2308.07088`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_07088.marginalMeasLaw`,
  `Papers.arxiv_2308_07088.isProbabilityMeasure_marginalMeasLaw`,
  `Papers.arxiv_2308_07088.integral_marginalMeasLaw`,
  `Papers.arxiv_2308_07088.ammsGospa_marginalMeasLaw`:
  marginal measurement mixture over target hypotheses (`none` for no target, `some i` for
  location hypothesis `x i`) and its exact AMMS-GOSPA expectation identity.
- `Papers.arxiv_2308_07088.genSampleMeasure`, `Papers.arxiv_2308_07088.genAmmsEst`,
  `Papers.arxiv_2308_07088.genAmmsGospaEst`,
  `Papers.arxiv_2308_07088.genAmmsEst_unbiased`,
  `Papers.arxiv_2308_07088.genAmmsEst_variance`:
  general stratified Monte Carlo estimator across target hypotheses, unbiasedness, and exact
  variance formula.
- `Papers.arxiv_2308_07088.detProbStep`, `Papers.arxiv_2308_07088.detSeqProb`,
  `Papers.arxiv_2308_07088.isProbDist_detProbStep`,
  `Papers.arxiv_2308_07088.isProbDist_detSeqProb`,
  `Papers.arxiv_2308_07088.integral_measLaw_eq_detSeq_sum`,
  `Papers.arxiv_2308_07088.ammsGospa_eq_detSeq_sum`:
  single-step and multi-step target detection sequence distributions over `Fin t → Bool` and
  exact disintegration of measurement laws.
- `Papers.arxiv_2308_07088.effSampleMeasure`, `Papers.arxiv_2308_07088.effAmmsEst`,
  `Papers.arxiv_2308_07088.effAmmsGospaEst`,
  `Papers.arxiv_2308_07088.effAmmsEst_unbiased`,
  `Papers.arxiv_2308_07088.effAmmsEst_variance`:
  detection-conditioned stratified Monte Carlo estimator, unbiasedness, and variance formula.
- `Papers.arxiv_2308_07088.variance_measLaw_eq_totalVariance`,
  `Papers.arxiv_2308_07088.effAmmsEst_variance_le_genAmmsEst_variance`,
  `Papers.arxiv_2308_07088.effAmmsEst_variance_eq_zero_of_dirac`:
  law of total variance via `TauCeti.Probability.variance_bind`, variance reduction inequality
  relative to the general estimator when `m ≤ nh`, and zero variance for Dirac conditionals even
  with `nh = 1`.
- `Papers.arxiv_2308_07088.activeDetPairs`, `Papers.arxiv_2308_07088.card_activeDetPairs_le`,
  `Papers.arxiv_2308_07088.card_activeDetPairs_eq`:
  support characterization and exact `(2 ^ t * n + 1)` active pair count (yielding
  `(2 ^ t * n + 1) * nh` total samples).
- `Papers.arxiv_2308_07088.condNextMeasLaw`,
  `Papers.arxiv_2308_07088.condAmmsGospa_eq_sum`:
  one-step conditional AMMS-GOSPA mixture disintegration over posterior weights `wHat` and
  binary detection outcomes.
- `Papers.arxiv_2308_07088.detTwoStepCondObj`,
  `Papers.arxiv_2308_07088.detTwoStepBellmanObj`,
  `Papers.arxiv_2308_07088.detTwoStepBellmanObj_eq_iInf_mul`,
  `Papers.arxiv_2308_07088.detTwoStepPolicyCost`,
  `Papers.arxiv_2308_07088.detTwoStepPolicyCost_eq_sum`,
  `Papers.arxiv_2308_07088.detTwoStepBellmanObj_le_policyCost`,
  `Papers.arxiv_2308_07088.iInf_detTwoStepBellmanObj_le_policyCost`,
  `Papers.arxiv_2308_07088.exists_detTwoStepBellmanPolicy`,
  `Papers.arxiv_2308_07088.detTwoStepBellman_eq_policyCost`,
  `Papers.arxiv_2308_07088.detTwoStepPolicyCost_eq_amms`:
  repaired two-step (`T = 2`) detection-disintegrated closed-loop Bellman optimal-control
  objectives, policy optimality, evaluation identity `\hat{V}_{1:2}^\star`, and nested
  expectation bridge.

## Source correspondence

- `arXiv_manuscript_Oct_2023.tex` (`arXiv:2308.07088`):
  - Section 5.1 (, eqs. `(680)-(708)`): `marginalMeasLaw`,
    `integral_marginalMeasLaw`, `ammsGospa_marginalMeasLaw`, `genSampleMeasure`, `genAmmsEst`,
    `genAmmsEst_unbiased`, `genAmmsEst_variance`.
  - Section 5.2 (, eqs. `(721)-(753)`): `detProbStep`,
    `detSeqProb`, `isProbDist_detProbStep`, `isProbDist_detSeqProb`,
    `integral_measLaw_eq_detSeq_sum`, `ammsGospa_eq_detSeq_sum`, `effSampleMeasure`, `effAmmsEst`,
    `effAmmsEst_unbiased`, `effAmmsEst_variance`, `activeDetPairs`, `card_activeDetPairs_le`,
    `card_activeDetPairs_eq`.
  - Section 5.3 (lines `754-770`): `variance_measLaw_eq_totalVariance`,
    `effAmmsEst_variance_le_genAmmsEst_variance`, `effAmmsEst_variance_eq_zero_of_dirac`.
  - Section 6.2.2 (, eqs. `(1129)-(1150)`): `condNextMeasLaw`,
    `condAmmsGospa_eq_sum`.
  - Section 6.2.2 (, ,
    , eqs. `(1164)-(1191)`): `detTwoStepCondObj`, `detTwoStepBellmanObj`,
    `detTwoStepBellmanObj_eq_iInf_mul`, `detTwoStepPolicyCost`, `detTwoStepPolicyCost_eq_sum`,
    `detTwoStepBellmanObj_le_policyCost`, `iInf_detTwoStepBellmanObj_le_policyCost`,
    `exists_detTwoStepBellmanPolicy`, `detTwoStepBellman_eq_policyCost`,
    `detTwoStepPolicyCost_eq_amms`.
-/

public section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2308_07088

section PrivateHelpers

private lemma memLp_finset_sum_local {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 μ := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      exact MemLp.zero
  | insert a s ha ih =>
      have ha_mem : MemLp (f a) 2 μ := hf a (Finset.mem_insert_self a s)
      have hs_mem : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 μ :=
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      refine MemLp.ae_eq (ae_of_all _ fun ω ↦ ?_) (ha_mem.add hs_mem)
      simp [Finset.sum_insert ha]

private lemma integrable_finset_sum_local {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      exact integrable_zero _ _ _
  | insert a s ha ih =>
      have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
      have hs_int : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ :=
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      refine (ha_int.add hs_int).congr (ae_of_all _ fun ω ↦ ?_)
      simp [Finset.sum_insert ha]

private lemma bind_probDist_toMeasure_eq_sum {κ Ω : Type*} [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [MeasurableSpace Ω] {P : κ → ℝ} (hP : IsProbDist P)
    (K : κ → Measure Ω) :
    hP.toPMF.toMeasure.bind K = Measure.sum fun k : κ ↦ ENNReal.ofReal (P k) • K k := by
  ext s hs
  have hK : Measurable K := measurable_of_countable K
  rw [Measure.bind_apply hs hK.aemeasurable, Measure.sum_apply _ hs]
  have hμ :
      hP.toPMF.toMeasure = Measure.sum fun k : κ ↦ ENNReal.ofReal (P k) • Measure.dirac k := by
    rw [← Measure.sum_smul_dirac hP.toPMF.toMeasure]
    congr 1 with k
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k), hP.toPMF_apply]
  conv_lhs => rw [hμ, lintegral_sum_measure]
  refine tsum_congr fun k ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_apply, smul_eq_mul]

private lemma integrable_bind_probDist {κ Ω : Type*} [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [MeasurableSpace Ω] {P : κ → ℝ} (hP : IsProbDist P)
    (K : κ → Measure Ω) {f : Ω → ℝ} (hf : ∀ k, Integrable f (K k)) :
    Integrable f (hP.toPMF.toMeasure.bind K) := by
  rw [bind_probDist_toMeasure_eq_sum]
  exact integrable_sum_measure (fun k ↦ (hf k).smul_measure ENNReal.ofReal_ne_top)
    Summable.of_finite

private lemma integral_bind_probDist {κ Ω : Type*} [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [MeasurableSpace Ω] {P : κ → ℝ} (hP : IsProbDist P)
    (K : κ → Measure Ω) {f : Ω → ℝ} (hf : ∀ k, Integrable f (K k)) :
    ∫ z, f z ∂(hP.toPMF.toMeasure.bind K) = ∑ k : κ, P k * ∫ z, f z ∂(K k) := by
  have hint : Integrable f (hP.toPMF.toMeasure.bind K) := integrable_bind_probDist hP K hf
  rw [bind_probDist_toMeasure_eq_sum] at hint ⊢
  rw [integral_sum_measure hint, tsum_fintype]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (hP.nonneg k)]

private lemma memLp_two_bind_probDist {κ Ω : Type*} [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [MeasurableSpace Ω] {P : κ → ℝ} (hP : IsProbDist P)
    (K : κ → Measure Ω) {f : Ω → ℝ} (hf : ∀ k, MemLp f 2 (K k)) :
    MemLp f 2 (hP.toPMF.toMeasure.bind K) := by
  have hae : AEStronglyMeasurable f (hP.toPMF.toMeasure.bind K) := by
    rw [bind_probDist_toMeasure_eq_sum, aestronglyMeasurable_sum_measure_iff]
    exact fun k ↦ (hf k).aestronglyMeasurable.smul_measure _
  exact (Measure.memLp_two_bind_iff (measurable_of_countable K) hae).mpr
    ⟨Filter.Eventually.of_forall hf, Integrable.of_finite⟩

private lemma integral_probDist_toMeasure {κ : Type*} [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] {P : κ → ℝ} (hP : IsProbDist P) (g : κ → ℝ) :
    ∫ k, g k ∂(hP.toPMF.toMeasure) = ∑ k : κ, P k * g k := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k),
    hP.toPMF_apply, ENNReal.toReal_ofReal (hP.nonneg k), smul_eq_mul]

private lemma variance_pi_sum {κ : Type*} [Fintype κ] {γ : κ → Type*}
    [∀ k, MeasurableSpace (γ k)] {μ : (k : κ) → Measure (γ k)}
    [∀ k, IsProbabilityMeasure (μ k)] {X : (k : κ) → γ k → ℝ}
    (hX : ∀ k, MemLp (X k) 2 (μ k)) :
    variance (fun ω : ∀ k, γ k ↦ ∑ k : κ, X k (ω k)) (Measure.pi μ) =
      ∑ k : κ, variance (X k) (μ k) := by
  refine (variance_congr (ae_of_all _ fun ω ↦
    (Finset.sum_apply ω Finset.univ fun k (ω' : ∀ i, γ i) ↦ X k (ω' k)).symm)).trans ?_
  exact variance_sum_pi hX

end PrivateHelpers

section GeneralSampling

variable {ι Ω : Type*}

/-- Marginal measurement law formed by mixing hypothesis-conditional laws `measLaw o` according to
prior hypothesis probabilities `p o` (`none` denotes no target present; `some i` denotes target
hypothesis `i`). -/
noncomputable def marginalMeasLaw [MeasurableSpace Ω] (p : Option ι → ℝ)
    (measLaw : Option ι → Measure Ω) : Measure Ω :=
  Measure.sum fun o : Option ι ↦ ENNReal.ofReal (p o) • measLaw o

/-- Unfolding formula for `marginalMeasLaw`. -/
lemma marginalMeasLaw_def [MeasurableSpace Ω] (p : Option ι → ℝ)
    (measLaw : Option ι → Measure Ω) :
    marginalMeasLaw p measLaw =
      Measure.sum fun o : Option ι ↦ ENNReal.ofReal (p o) • measLaw o := by
  rfl

/-- `marginalMeasLaw` is a probability measure whenever `p` is a finite probability distribution
and each conditional measurement law `measLaw o` is a probability measure. -/
theorem isProbabilityMeasure_marginalMeasLaw [Fintype ι] [MeasurableSpace Ω]
    {p : Option ι → ℝ} (hp : IsProbDist p) (measLaw : Option ι → Measure Ω)
    [∀ o, IsProbabilityMeasure (measLaw o)] :
    IsProbabilityMeasure (marginalMeasLaw p measLaw) := by
  refine ⟨?_⟩
  rw [marginalMeasLaw_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact hp.sum_ofReal

/-- Any function integrable under every conditional measurement law `measLaw o` is integrable under
`marginalMeasLaw p measLaw`. -/
lemma integrable_marginalMeasLaw [Finite ι] [MeasurableSpace Ω] (p : Option ι → ℝ)
    {measLaw : Option ι → Measure Ω} {f : Ω → ℝ} (hf : ∀ o, Integrable f (measLaw o)) :
    Integrable f (marginalMeasLaw p measLaw) := by
  rw [marginalMeasLaw_def]
  exact integrable_sum_measure (fun o ↦ (hf o).smul_measure ENNReal.ofReal_ne_top)
    Summable.of_finite

/-- Exact expectation identity for the marginal measurement mixture over target hypotheses. -/
theorem integral_marginalMeasLaw [Fintype ι] [MeasurableSpace Ω] {p : Option ι → ℝ}
    (hp : IsProbDist p) {measLaw : Option ι → Measure Ω} {f : Ω → ℝ}
    (hf : ∀ o, Integrable f (measLaw o)) :
    ∫ z, f z ∂(marginalMeasLaw p measLaw) = ∑ o : Option ι, p o * ∫ z, f z ∂(measLaw o) := by
  have hint : Integrable f (marginalMeasLaw p measLaw) := integrable_marginalMeasLaw p hf
  rw [marginalMeasLaw_def] at hint ⊢
  rw [integral_sum_measure hint, tsum_fintype]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (hp.nonneg o)]

/-- Exact hypothesis decomposition of `ammsGospa` under `marginalMeasLaw`. -/
theorem ammsGospa_marginalMeasLaw {α : Type*} [PseudoMetricSpace α]
    [MeasurableSpace (Finset α)] [Fintype ι] [MeasurableSpace Ω]
    {p : Option ι → ℝ} (hp : IsProbDist p) {measLaw : Option ι → Measure Ω} (c : ℝ)
    (post : Ω → Measure (Finset α))
    (hint : ∀ o, Integrable (fun z ↦ mmsGospa c (post z)) (measLaw o)) :
    ammsGospa c post (marginalMeasLaw p measLaw) =
      ∑ o : Option ι, p o * ∫ z, mmsGospa c (post z) ∂(measLaw o) := by
  rw [ammsGospa_def]
  exact integral_marginalMeasLaw hp hint

/-- Canonical product sampling measure for `m` independent measurement samples per target
hypothesis `o : Option ι`. -/
noncomputable def genSampleMeasure [Fintype ι] [MeasurableSpace Ω] (m : ℕ)
    (measLaw : Option ι → Measure Ω) : Measure (Option ι → Fin m → Ω) :=
  Measure.pi fun o ↦ Measure.pi fun _ : Fin m ↦ measLaw o

/-- Unfolding formula for `genSampleMeasure`. -/
lemma genSampleMeasure_def [Fintype ι] [MeasurableSpace Ω] (m : ℕ)
    (measLaw : Option ι → Measure Ω) :
    genSampleMeasure m measLaw =
      Measure.pi fun o ↦ Measure.pi fun _ : Fin m ↦ measLaw o := by
  rfl

/-- General stratified Monte Carlo estimator averaging `f` over `m` samples per hypothesis `o`
weighted by `p o`. -/
noncomputable def genAmmsEst [Fintype ι] (m : ℕ) (f : Ω → ℝ) (p : Option ι → ℝ)
    (Zs : Option ι → Fin m → Ω) : ℝ :=
  (1 / (m : ℝ)) * ∑ o : Option ι, p o * ∑ l : Fin m, f (Zs o l)

/-- Unfolding formula for `genAmmsEst`. -/
lemma genAmmsEst_def [Fintype ι] (m : ℕ) (f : Ω → ℝ) (p : Option ι → ℝ) :
    genAmmsEst m f p =
      fun Zs ↦ (1 / (m : ℝ)) * ∑ o : Option ι, p o * ∑ l : Fin m, f (Zs o l) := by
  rfl

/-- Pointwise evaluation formula for `genAmmsEst`. -/
lemma genAmmsEst_apply [Fintype ι] (m : ℕ) (f : Ω → ℝ) (p : Option ι → ℝ)
    (Zs : Option ι → Fin m → Ω) :
    genAmmsEst m f p Zs = (1 / (m : ℝ)) * ∑ o : Option ι, p o * ∑ l : Fin m, f (Zs o l) := by
  rfl

/-- General stratified Monte Carlo estimator specialized to the MMS-GOSPA integrand. -/
noncomputable def genAmmsGospaEst {α : Type*} [PseudoMetricSpace α]
    [MeasurableSpace (Finset α)] [Fintype ι] (m : ℕ) (c : ℝ) (post : Ω → Measure (Finset α))
    (p : Option ι → ℝ) (Zs : Option ι → Fin m → Ω) : ℝ :=
  genAmmsEst m (fun z ↦ mmsGospa c (post z)) p Zs

/-- Unfolding formula for `genAmmsGospaEst`. -/
lemma genAmmsGospaEst_def {α : Type*} [PseudoMetricSpace α]
    [MeasurableSpace (Finset α)] [Fintype ι] (m : ℕ) (c : ℝ) (post : Ω → Measure (Finset α))
    (p : Option ι → ℝ) :
    genAmmsGospaEst m c post p = genAmmsEst m (fun z ↦ mmsGospa c (post z)) p := by
  rfl

/-- Unbiasedness of the general stratified Monte Carlo estimator `genAmmsEst` whenever `0 < m`. -/
theorem genAmmsEst_unbiased [Fintype ι] [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {p : Option ι → ℝ} (hp : IsProbDist p) {measLaw : Option ι → Measure Ω}
    [∀ o, IsProbabilityMeasure (measLaw o)] {f : Ω → ℝ}
    (hf : ∀ o, Integrable f (measLaw o)) :
    ∫ Zs, genAmmsEst m f p Zs ∂(genSampleMeasure m measLaw) =
      ∫ z, f z ∂(marginalMeasLaw p measLaw) := by
  have hmp : ∀ o l,
      MeasurePreserving (fun Zs : Option ι → Fin m → Ω ↦ Zs o l)
        (genSampleMeasure m measLaw) (measLaw o) := by
    intro o l
    rw [genSampleMeasure_def]
    exact (measurePreserving_eval (fun _ : Fin m ↦ measLaw o) l).comp
      (measurePreserving_eval (fun o' ↦ Measure.pi fun _ : Fin m ↦ measLaw o') o)
  have hint_eval : ∀ o l, Integrable (fun Zs ↦ f (Zs o l)) (genSampleMeasure m measLaw) :=
    fun o l ↦ (hmp o l).integrable_comp_of_integrable (hf o)
  have hint_eq : ∀ o l,
      ∫ Zs, f (Zs o l) ∂(genSampleMeasure m measLaw) = ∫ z, f z ∂(measLaw o) := by
    intro o l
    have hmap := (hmp o l).map_eq
    calc
      ∫ Zs, f (Zs o l) ∂(genSampleMeasure m measLaw)
          = ∫ z, f z ∂((genSampleMeasure m measLaw).map fun Zs ↦ Zs o l) :=
        (integral_map (hmp o l).aemeasurable (hmap ▸ (hf o).aestronglyMeasurable)).symm
      _ = ∫ z, f z ∂(measLaw o) := by rw [hmap]
  rw [genAmmsEst_def, integral_const_mul]
  rw [integral_finsetSum Finset.univ]
  · simp only [integral_const_mul]
    have hsum : ∀ o : Option ι,
        p o * ∫ Zs, (∑ l : Fin m, f (Zs o l)) ∂(genSampleMeasure m measLaw) =
          p o * ((m : ℝ) * ∫ z, f z ∂(measLaw o)) := by
      intro o
      rw [integral_finsetSum Finset.univ fun l _ ↦ hint_eval o l]
      simp [hint_eq]
    simp_rw [hsum]
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    calc
      (1 / (m : ℝ)) * ∑ o : Option ι, p o * ((m : ℝ) * ∫ z, f z ∂(measLaw o))
          = ((1 / (m : ℝ)) * (m : ℝ)) * ∑ o : Option ι, p o * ∫ z, f z ∂(measLaw o) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun o _ ↦ by ring
      _ = ∑ o : Option ι, p o * ∫ z, f z ∂(measLaw o) := by
        rw [one_div_mul_cancel hm0, one_mul]
      _ = ∫ z, f z ∂(marginalMeasLaw p measLaw) := (integral_marginalMeasLaw hp hf).symm
  · intro o _
    exact (integrable_finset_sum_local Finset.univ fun l _ ↦ hint_eval o l).const_mul (p o)

/-- Unbiasedness of `genAmmsGospaEst` with respect to `ammsGospa`. -/
theorem genAmmsGospaEst_unbiased {α : Type*} [PseudoMetricSpace α]
    [MeasurableSpace (Finset α)] [Fintype ι] [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {p : Option ι → ℝ} (hp : IsProbDist p) {measLaw : Option ι → Measure Ω}
    [∀ o, IsProbabilityMeasure (measLaw o)] (c : ℝ) (post : Ω → Measure (Finset α))
    (hint : ∀ o, Integrable (fun z ↦ mmsGospa c (post z)) (measLaw o)) :
    ∫ Zs, genAmmsGospaEst m c post p Zs ∂(genSampleMeasure m measLaw) =
      ammsGospa c post (marginalMeasLaw p measLaw) := by
  rw [genAmmsGospaEst_def, ammsGospa_def]
  exact genAmmsEst_unbiased hm hp hint

/-- Exact variance of the general stratified Monte Carlo estimator `genAmmsEst`. -/
theorem genAmmsEst_variance [Fintype ι] [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    (p : Option ι → ℝ) {measLaw : Option ι → Measure Ω}
    [∀ o, IsProbabilityMeasure (measLaw o)] {f : Ω → ℝ}
    (hf : ∀ o, MemLp f 2 (measLaw o)) :
    variance (genAmmsEst m f p) (genSampleMeasure m measLaw) =
      (1 / (m : ℝ)) * ∑ o : Option ι, p o ^ 2 * variance f (measLaw o) := by
  have hmem_inner : ∀ o : Option ι,
      MemLp (fun zs : Fin m → Ω ↦ p o * ∑ l : Fin m, f (zs l)) 2
        (Measure.pi fun _ : Fin m ↦ measLaw o) := by
    intro o
    have hcomp : ∀ l : Fin m,
        MemLp (fun zs : Fin m → Ω ↦ f (zs l)) 2 (Measure.pi fun _ : Fin m ↦ measLaw o) :=
      fun l ↦ (hf o).comp_measurePreserving (measurePreserving_eval _ l)
    exact (memLp_finset_sum_local Finset.univ fun l _ ↦ hcomp l).const_mul (p o)
  have hvar_outer :
      variance (fun Zs : Option ι → Fin m → Ω ↦
          ∑ o : Option ι, p o * ∑ l : Fin m, f (Zs o l)) (genSampleMeasure m measLaw) =
        ∑ o : Option ι, variance (fun zs : Fin m → Ω ↦ p o * ∑ l : Fin m, f (zs l))
          (Measure.pi fun _ : Fin m ↦ measLaw o) := by
    rw [genSampleMeasure_def]
    exact variance_pi_sum (μ := fun o ↦ Measure.pi fun _ : Fin m ↦ measLaw o)
      (X := fun o zs ↦ p o * ∑ l : Fin m, f (zs l)) hmem_inner
  have hvar_inner : ∀ o : Option ι,
      variance (fun zs : Fin m → Ω ↦ p o * ∑ l : Fin m, f (zs l))
          (Measure.pi fun _ : Fin m ↦ measLaw o) =
        p o ^ 2 * ((m : ℝ) * variance f (measLaw o)) := by
    intro o
    rw [variance_const_mul]
    congr 1
    rw [variance_pi_sum (μ := fun _ : Fin m ↦ measLaw o) (X := fun _ ↦ f) (fun _ ↦ hf o)]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [genAmmsEst_def, variance_const_mul, hvar_outer]
  simp_rw [hvar_inner]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  field_simp

end GeneralSampling

section DetectionSequences

/-- Single-step target detection probability `Pr(s_k = b | x_o, a)` (`none` corresponds to no
target present, `some i` to target hypothesis `x i`, `false` to missed detection, `true` to
detection). -/
def detProbStep {α ι A : Type*} (Pd : ℝ) (fov : A → Set α)
    [∀ a, DecidablePred (· ∈ fov a)] (x : ι → α) (a : A) : Option ι → Bool → ℝ
  | none, b => if b then 0 else 1
  | some i, b => if x i ∈ fov a then (if b then Pd else 1 - Pd) else (if b then 0 else 1)

/-- Evaluation of `detProbStep` under the no-target hypothesis `none`. -/
@[simp]
lemma detProbStep_none {α ι A : Type*} (Pd : ℝ) (fov : A → Set α)
    [∀ a, DecidablePred (· ∈ fov a)] (x : ι → α) (a : A) (b : Bool) :
    detProbStep Pd fov x a none b = if b then 0 else 1 := by
  rfl

/-- Evaluation of `detProbStep` when target hypothesis `x i` lies inside `fov a`. -/
@[simp]
lemma detProbStep_some_of_mem {α ι A : Type*} (Pd : ℝ) (fov : A → Set α)
    [∀ a, DecidablePred (· ∈ fov a)] (x : ι → α) (a : A) {i : ι} (hx : x i ∈ fov a)
    (b : Bool) :
    detProbStep Pd fov x a (some i) b = if b then Pd else 1 - Pd := by
  simp [detProbStep, hx]

/-- Evaluation of `detProbStep` when target hypothesis `x i` lies outside `fov a`. -/
@[simp]
lemma detProbStep_some_of_notMem {α ι A : Type*} (Pd : ℝ) (fov : A → Set α)
    [∀ a, DecidablePred (· ∈ fov a)] (x : ι → α) (a : A) {i : ι} (hx : x i ∉ fov a)
    (b : Bool) :
    detProbStep Pd fov x a (some i) b = if b then 0 else 1 := by
  simp [detProbStep, hx]

/-- Probability of a length-`t` detection/missed-detection sequence `s : Fin t → Bool` conditional
on target hypothesis `o : Option ι` and action sequence `a : Fin t → A`. -/
noncomputable def detSeqProb {α ι A : Type*} (t : ℕ) (Pd : ℝ) (fov : A → Set α)
    [∀ a, DecidablePred (· ∈ fov a)] (x : ι → α) (a : Fin t → A) (o : Option ι)
    (s : Fin t → Bool) : ℝ :=
  ∏ k : Fin t, detProbStep Pd fov x (a k) o (s k)

/-- Unfolding formula for `detSeqProb`. -/
lemma detSeqProb_apply {α ι A : Type*} (t : ℕ) (Pd : ℝ) (fov : A → Set α)
    [∀ a, DecidablePred (· ∈ fov a)] (x : ι → α) (a : Fin t → A) (o : Option ι)
    (s : Fin t → Bool) :
    detSeqProb t Pd fov x a o s = ∏ k : Fin t, detProbStep Pd fov x (a k) o (s k) := by
  rfl

/-- Each single-step detection distribution `detProbStep ... o` is a probability distribution on
`Bool` whenever `0 ≤ Pd ≤ 1`. -/
theorem isProbDist_detProbStep {α ι A : Type*} {Pd : ℝ} (fov : A → Set α)
    [∀ a, DecidablePred (· ∈ fov a)] (x : ι → α) (a : A) (o : Option ι)
    (h0 : 0 ≤ Pd) (h1 : Pd ≤ 1) :
    IsProbDist (detProbStep Pd fov x a o) := by
  rw [isProbDist_iff]
  rcases o with _ | i
  · refine ⟨fun b ↦ ?_, ?_⟩
    · cases b <;> norm_num
    · rw [Fintype.sum_bool]
      norm_num
  · by_cases hx : x i ∈ fov a
    · refine ⟨fun b ↦ ?_, ?_⟩
      · cases b <;> simp [hx, h0, sub_nonneg.mpr h1]
      · rw [Fintype.sum_bool]
        simp [hx]
    · refine ⟨fun b ↦ ?_, ?_⟩
      · cases b <;> simp [hx]
      · rw [Fintype.sum_bool]
        simp [hx]

/-- Each detection-sequence distribution `detSeqProb ... o` is a probability distribution on
`Fin t → Bool` whenever `0 ≤ Pd ≤ 1`. -/
theorem isProbDist_detSeqProb {α ι A : Type*} (t : ℕ) {Pd : ℝ} (fov : A → Set α)
    [∀ a, DecidablePred (· ∈ fov a)] (x : ι → α) (a : Fin t → A) (o : Option ι)
    (h0 : 0 ≤ Pd) (h1 : Pd ≤ 1) :
    IsProbDist (detSeqProb t Pd fov x a o) := by
  rw [isProbDist_iff]
  refine ⟨fun s ↦ ?_, ?_⟩
  · rw [detSeqProb_apply]
    exact Finset.prod_nonneg fun k _ ↦ (isProbDist_detProbStep fov x (a k) o h0 h1).nonneg (s k)
  · simp_rw [detSeqProb_apply]
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun k _ ↦ (isProbDist_detProbStep fov x (a k) o h0 h1).sum_eq_one

/-- Exact disintegration of a single hypothesis measurement law `measLaw o` across all `2 ^ t`
detection sequences `s : Fin t → Bool`. -/
theorem integral_measLaw_eq_detSeq_sum {α ι A Ω : Type*} (t : ℕ) {Pd : ℝ} (h0 : 0 ≤ Pd)
    (h1 : Pd ≤ 1) (fov : A → Set α) [∀ a, DecidablePred (· ∈ fov a)] (x : ι → α)
    (a : Fin t → A) [MeasurableSpace Ω] {measLaw : Option ι → Measure Ω}
    {condMeasLaw : Option ι → (Fin t → Bool) → Measure Ω} (o : Option ι)
    (hmeas : measLaw o =
      (isProbDist_detSeqProb t fov x a o h0 h1).toPMF.toMeasure.bind (condMeasLaw o))
    {f : Ω → ℝ} (hf : ∀ s, Integrable f (condMeasLaw o s)) :
    ∫ z, f z ∂(measLaw o) =
      ∑ s : Fin t → Bool, detSeqProb t Pd fov x a o s * ∫ z, f z ∂(condMeasLaw o s) := by
  rw [hmeas]
  exact integral_bind_probDist (isProbDist_detSeqProb t fov x a o h0 h1) (condMeasLaw o) hf

/-- Exact detection-sequence disintegration of `ammsGospa` under `marginalMeasLaw`. -/
theorem ammsGospa_eq_detSeq_sum {α β ι A Ω : Type*} [PseudoMetricSpace α]
    [MeasurableSpace (Finset α)] [Fintype ι] [MeasurableSpace Ω] (t : ℕ) {Pd : ℝ}
    (h0 : 0 ≤ Pd) (h1 : Pd ≤ 1) (fov : A → Set β) [∀ a, DecidablePred (· ∈ fov a)]
    (x : ι → β) (a : Fin t → A) {p : Option ι → ℝ} (hp : IsProbDist p)
    {measLaw : Option ι → Measure Ω} {condMeasLaw : Option ι → (Fin t → Bool) → Measure Ω}
    (hmeas : ∀ o, measLaw o =
      (isProbDist_detSeqProb t fov x a o h0 h1).toPMF.toMeasure.bind (condMeasLaw o))
    (c : ℝ) (post : Ω → Measure (Finset α))
    (hint : ∀ o s, Integrable (fun z ↦ mmsGospa c (post z)) (condMeasLaw o s)) :
    ammsGospa c post (marginalMeasLaw p measLaw) =
      ∑ o : Option ι, p o * ∑ s : Fin t → Bool,
        detSeqProb t Pd fov x a o s * ∫ z, mmsGospa c (post z) ∂(condMeasLaw o s) := by
  have hint_o : ∀ o, Integrable (fun z ↦ mmsGospa c (post z)) (measLaw o) := by
    intro o
    rw [hmeas o]
    exact integrable_bind_probDist (isProbDist_detSeqProb t fov x a o h0 h1)
      (condMeasLaw o) (hint o)
  rw [ammsGospa_marginalMeasLaw hp c post hint_o]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [integral_measLaw_eq_detSeq_sum t h0 h1 fov x a o (hmeas o) (hint o)]

/-- Product sampling measure for `nh` independent conditional measurement draws per target
hypothesis `o` and detection sequence `s : Fin t → Bool`. -/
noncomputable def effSampleMeasure {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {t : ℕ} (nh : ℕ) (condMeasLaw : Option ι → (Fin t → Bool) → Measure Ω) :
    Measure (Option ι → (Fin t → Bool) → Fin nh → Ω) :=
  Measure.pi fun o ↦ Measure.pi fun s ↦ Measure.pi fun _ : Fin nh ↦ condMeasLaw o s

/-- Unfolding formula for `effSampleMeasure`. -/
lemma effSampleMeasure_def {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {t : ℕ} (nh : ℕ)
    (condMeasLaw : Option ι → (Fin t → Bool) → Measure Ω) :
    effSampleMeasure nh condMeasLaw =
      Measure.pi fun o ↦ Measure.pi fun s ↦ Measure.pi fun _ : Fin nh ↦ condMeasLaw o s := by
  rfl

/-- Efficient detection-stratified Monte Carlo estimator averaging `f` over `nh` samples per
`(o, s)` pair weighted by `p o * detP o s`. -/
noncomputable def effAmmsEst {ι Ω : Type*} [Fintype ι] {t : ℕ} (nh : ℕ) (f : Ω → ℝ)
    (p : Option ι → ℝ) (detP : Option ι → (Fin t → Bool) → ℝ)
    (Zs : Option ι → (Fin t → Bool) → Fin nh → Ω) : ℝ :=
  (1 / (nh : ℝ)) * ∑ o : Option ι, p o * ∑ s : Fin t → Bool, detP o s * ∑ j : Fin nh, f (Zs o s j)

/-- Unfolding formula for `effAmmsEst`. -/
lemma effAmmsEst_def {ι Ω : Type*} [Fintype ι] {t : ℕ} (nh : ℕ) (f : Ω → ℝ)
    (p : Option ι → ℝ) (detP : Option ι → (Fin t → Bool) → ℝ) :
    effAmmsEst nh f p detP =
      fun Zs ↦ (1 / (nh : ℝ)) *
        ∑ o : Option ι, p o * ∑ s : Fin t → Bool, detP o s * ∑ j : Fin nh, f (Zs o s j) := by
  rfl

/-- Efficient detection-stratified estimator specialized to the MMS-GOSPA integrand. -/
noncomputable def effAmmsGospaEst {α ι Ω : Type*} [PseudoMetricSpace α]
    [MeasurableSpace (Finset α)] [Fintype ι] {t : ℕ} (nh : ℕ) (c : ℝ)
    (post : Ω → Measure (Finset α)) (p : Option ι → ℝ)
    (detP : Option ι → (Fin t → Bool) → ℝ)
    (Zs : Option ι → (Fin t → Bool) → Fin nh → Ω) : ℝ :=
  effAmmsEst nh (fun z ↦ mmsGospa c (post z)) p detP Zs

/-- Unfolding formula for `effAmmsGospaEst`. -/
lemma effAmmsGospaEst_def {α ι Ω : Type*} [PseudoMetricSpace α]
    [MeasurableSpace (Finset α)] [Fintype ι] {t : ℕ} (nh : ℕ) (c : ℝ)
    (post : Ω → Measure (Finset α)) (p : Option ι → ℝ)
    (detP : Option ι → (Fin t → Bool) → ℝ) :
    effAmmsGospaEst nh c post p detP =
      effAmmsEst nh (fun z ↦ mmsGospa c (post z)) p detP := by
  rfl

/-- Exact expectation of `effAmmsEst` over `effSampleMeasure` without assuming a disintegration. -/
lemma effAmmsEst_integral {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {t nh : ℕ}
    (hnh : 0 < nh) (p : Option ι → ℝ) (detP : Option ι → (Fin t → Bool) → ℝ)
    {condMeasLaw : Option ι → (Fin t → Bool) → Measure Ω}
    [∀ o s, IsProbabilityMeasure (condMeasLaw o s)] {f : Ω → ℝ}
    (hf : ∀ o s, Integrable f (condMeasLaw o s)) :
    ∫ Zs, effAmmsEst nh f p detP Zs ∂(effSampleMeasure nh condMeasLaw) =
      ∑ o : Option ι, p o * ∑ s : Fin t → Bool, detP o s * ∫ z, f z ∂(condMeasLaw o s) := by
  have hmp : ∀ o s j,
      MeasurePreserving (fun Zs : Option ι → (Fin t → Bool) → Fin nh → Ω ↦ Zs o s j)
        (effSampleMeasure nh condMeasLaw) (condMeasLaw o s) := by
    intro o s j
    rw [effSampleMeasure_def]
    exact ((measurePreserving_eval (fun _ : Fin nh ↦ condMeasLaw o s) j).comp
      (measurePreserving_eval (fun s' ↦ Measure.pi fun _ : Fin nh ↦ condMeasLaw o s') s)).comp
      (measurePreserving_eval
        (fun o' ↦ Measure.pi fun s' ↦ Measure.pi fun _ : Fin nh ↦ condMeasLaw o' s') o)
  have hint_eval : ∀ o s j,
      Integrable (fun Zs ↦ f (Zs o s j)) (effSampleMeasure nh condMeasLaw) :=
    fun o s j ↦ (hmp o s j).integrable_comp_of_integrable (hf o s)
  have hint_eq : ∀ o s j,
      ∫ Zs, f (Zs o s j) ∂(effSampleMeasure nh condMeasLaw) = ∫ z, f z ∂(condMeasLaw o s) := by
    intro o s j
    have hmap := (hmp o s j).map_eq
    calc
      ∫ Zs, f (Zs o s j) ∂(effSampleMeasure nh condMeasLaw)
          = ∫ z, f z ∂((effSampleMeasure nh condMeasLaw).map fun Zs ↦ Zs o s j) :=
        (integral_map (hmp o s j).aemeasurable (hmap ▸ (hf o s).aestronglyMeasurable)).symm
      _ = ∫ z, f z ∂(condMeasLaw o s) := by rw [hmap]
  rw [effAmmsEst_def, integral_const_mul]
  rw [integral_finsetSum Finset.univ]
  · simp only [integral_const_mul]
    have hsum_o : ∀ o : Option ι,
        p o * ∫ Zs, (∑ s : Fin t → Bool, detP o s * ∑ j : Fin nh, f (Zs o s j))
            ∂(effSampleMeasure nh condMeasLaw) =
          (nh : ℝ) * (p o * ∑ s : Fin t → Bool, detP o s * ∫ z, f z ∂(condMeasLaw o s)) := by
      intro o
      rw [integral_finsetSum Finset.univ]
      · simp only [integral_const_mul]
        have hsum_s : ∀ s : Fin t → Bool,
            detP o s * ∫ Zs, (∑ j : Fin nh, f (Zs o s j)) ∂(effSampleMeasure nh condMeasLaw) =
              (nh : ℝ) * (detP o s * ∫ z, f z ∂(condMeasLaw o s)) := by
          intro s
          rw [integral_finsetSum Finset.univ fun j _ ↦ hint_eval o s j]
          simp [hint_eq, mul_left_comm]
        simp_rw [hsum_s, ← Finset.mul_sum]
        ring
      · intro s _
        exact (integrable_finset_sum_local Finset.univ fun j _ ↦ hint_eval o s j).const_mul _
    simp_rw [hsum_o, ← Finset.mul_sum]
    have hnh0 : (nh : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnh.ne'
    rw [← mul_assoc, one_div_mul_cancel hnh0, one_mul]
  · intro o _
    refine (integrable_finset_sum_local Finset.univ fun s _ ↦ ?_).const_mul _
    exact (integrable_finset_sum_local Finset.univ fun j _ ↦ hint_eval o s j).const_mul _

/-- Unbiasedness of `effAmmsEst` with respect to `marginalMeasLaw p measLaw` under the
disintegration `measLaw o = (hdet o).toPMF.toMeasure.bind (condMeasLaw o)`. -/
theorem effAmmsEst_unbiased {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {t nh : ℕ}
    (hnh : 0 < nh) {p : Option ι → ℝ} (hp : IsProbDist p)
    {detP : Option ι → (Fin t → Bool) → ℝ} (hdet : ∀ o, IsProbDist (detP o))
    {measLaw : Option ι → Measure Ω} {condMeasLaw : Option ι → (Fin t → Bool) → Measure Ω}
    [∀ o s, IsProbabilityMeasure (condMeasLaw o s)]
    (hmeas : ∀ o, measLaw o = (hdet o).toPMF.toMeasure.bind (condMeasLaw o))
    {f : Ω → ℝ} (hf : ∀ o s, Integrable f (condMeasLaw o s)) :
    ∫ Zs, effAmmsEst nh f p detP Zs ∂(effSampleMeasure nh condMeasLaw) =
      ∫ z, f z ∂(marginalMeasLaw p measLaw) := by
  rw [effAmmsEst_integral hnh p detP hf]
  have hint_o : ∀ o, Integrable f (measLaw o) := by
    intro o
    rw [hmeas o]
    exact integrable_bind_probDist (hdet o) (condMeasLaw o) (hf o)
  rw [integral_marginalMeasLaw hp hint_o]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [hmeas o, integral_bind_probDist (hdet o) (condMeasLaw o) (hf o)]

/-- Unbiasedness of `effAmmsGospaEst` with respect to `ammsGospa`. -/
theorem effAmmsGospaEst_unbiased {α ι Ω : Type*} [PseudoMetricSpace α]
    [MeasurableSpace (Finset α)] [Fintype ι] [MeasurableSpace Ω] {t nh : ℕ} (hnh : 0 < nh)
    {p : Option ι → ℝ} (hp : IsProbDist p) {detP : Option ι → (Fin t → Bool) → ℝ}
    (hdet : ∀ o, IsProbDist (detP o)) {measLaw : Option ι → Measure Ω}
    {condMeasLaw : Option ι → (Fin t → Bool) → Measure Ω}
    [∀ o s, IsProbabilityMeasure (condMeasLaw o s)]
    (hmeas : ∀ o, measLaw o = (hdet o).toPMF.toMeasure.bind (condMeasLaw o))
    (c : ℝ) (post : Ω → Measure (Finset α))
    (hint : ∀ o s, Integrable (fun z ↦ mmsGospa c (post z)) (condMeasLaw o s)) :
    ∫ Zs, effAmmsGospaEst nh c post p detP Zs ∂(effSampleMeasure nh condMeasLaw) =
      ammsGospa c post (marginalMeasLaw p measLaw) := by
  rw [effAmmsGospaEst_def, ammsGospa_def]
  exact effAmmsEst_unbiased hnh hp hdet hmeas hint

/-- Exact variance of the efficient detection-stratified Monte Carlo estimator `effAmmsEst`. -/
theorem effAmmsEst_variance {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {t nh : ℕ}
    (hnh : 0 < nh) (p : Option ι → ℝ) (detP : Option ι → (Fin t → Bool) → ℝ)
    (condMeasLaw : Option ι → (Fin t → Bool) → Measure Ω)
    [∀ o s, IsProbabilityMeasure (condMeasLaw o s)] {f : Ω → ℝ}
    (hf : ∀ o s, MemLp f 2 (condMeasLaw o s)) :
    variance (effAmmsEst nh f p detP) (effSampleMeasure nh condMeasLaw) =
      (1 / (nh : ℝ)) * ∑ o : Option ι, p o ^ 2 *
        ∑ s : Fin t → Bool, detP o s ^ 2 * variance f (condMeasLaw o s) := by
  have hmem_s : ∀ o : Option ι, ∀ s : Fin t → Bool,
      MemLp (fun zs : Fin nh → Ω ↦ detP o s * ∑ j : Fin nh, f (zs j)) 2
        (Measure.pi fun _ : Fin nh ↦ condMeasLaw o s) := by
    intro o s
    have hcomp : ∀ j : Fin nh,
        MemLp (fun zs : Fin nh → Ω ↦ f (zs j)) 2
          (Measure.pi fun _ : Fin nh ↦ condMeasLaw o s) :=
      fun j ↦ (hf o s).comp_measurePreserving (measurePreserving_eval _ j)
    exact (memLp_finset_sum_local Finset.univ fun j _ ↦ hcomp j).const_mul (detP o s)
  have hmem_o : ∀ o : Option ι,
      MemLp (fun zs : (Fin t → Bool) → Fin nh → Ω ↦
          p o * ∑ s : Fin t → Bool, detP o s * ∑ j : Fin nh, f (zs s j)) 2
        (Measure.pi fun s ↦ Measure.pi fun _ : Fin nh ↦ condMeasLaw o s) := by
    intro o
    have hcomp : ∀ s : Fin t → Bool,
        MemLp (fun zs : (Fin t → Bool) → Fin nh → Ω ↦ detP o s * ∑ j : Fin nh, f (zs s j)) 2
          (Measure.pi fun s' ↦ Measure.pi fun _ : Fin nh ↦ condMeasLaw o s') :=
      fun s ↦ (hmem_s o s).comp_measurePreserving (measurePreserving_eval _ s)
    exact (memLp_finset_sum_local Finset.univ fun s _ ↦ hcomp s).const_mul (p o)
  have hvar_outer :
      variance (fun Zs : Option ι → (Fin t → Bool) → Fin nh → Ω ↦
          ∑ o : Option ι, p o * ∑ s : Fin t → Bool, detP o s * ∑ j : Fin nh, f (Zs o s j))
          (effSampleMeasure nh condMeasLaw) =
        ∑ o : Option ι, variance (fun zs : (Fin t → Bool) → Fin nh → Ω ↦
            p o * ∑ s : Fin t → Bool, detP o s * ∑ j : Fin nh, f (zs s j))
          (Measure.pi fun s ↦ Measure.pi fun _ : Fin nh ↦ condMeasLaw o s) := by
    rw [effSampleMeasure_def]
    exact variance_pi_sum
      (μ := fun o ↦ Measure.pi fun s ↦ Measure.pi fun _ : Fin nh ↦ condMeasLaw o s)
      (X := fun o zs ↦ p o * ∑ s : Fin t → Bool, detP o s * ∑ j : Fin nh, f (zs s j)) hmem_o
  have hvar_mid : ∀ o : Option ι,
      variance (fun zs : (Fin t → Bool) → Fin nh → Ω ↦
          p o * ∑ s : Fin t → Bool, detP o s * ∑ j : Fin nh, f (zs s j))
          (Measure.pi fun s ↦ Measure.pi fun _ : Fin nh ↦ condMeasLaw o s) =
        p o ^ 2 * ∑ s : Fin t → Bool, detP o s ^ 2 * ((nh : ℝ) * variance f (condMeasLaw o s)) := by
    intro o
    rw [variance_const_mul]
    congr 1
    rw [variance_pi_sum (μ := fun s ↦ Measure.pi fun _ : Fin nh ↦ condMeasLaw o s)
      (X := fun s zs ↦ detP o s * ∑ j : Fin nh, f (zs j)) (hmem_s o)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [variance_const_mul]
    congr 1
    rw [variance_pi_sum (μ := fun _ : Fin nh ↦ condMeasLaw o s) (X := fun _ ↦ f)
      (fun _ ↦ hf o s)]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [effAmmsEst_def, variance_const_mul, hvar_outer]
  simp_rw [hvar_mid]
  have hnh0 : (nh : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnh.ne'
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [← mul_assoc, Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  field_simp

end DetectionSequences

section VarianceReduction

/-- Law of total variance for a measurement law disintegrated over detection sequences
(`TauCeti.Probability.variance_bind`): the total variance equals the expected conditional variance
plus the variance of the conditional expectations. -/
theorem variance_measLaw_eq_totalVariance {Ω : Type*} [MeasurableSpace Ω] {t : ℕ}
    {detP : (Fin t → Bool) → ℝ} (hdet : IsProbDist detP)
    {measLaw : Measure Ω} {condMeasLaw : (Fin t → Bool) → Measure Ω}
    [∀ s, IsProbabilityMeasure (condMeasLaw s)]
    (hmeas : measLaw = hdet.toPMF.toMeasure.bind condMeasLaw)
    {f : Ω → ℝ} (hf : ∀ s, MemLp f 2 (condMeasLaw s)) :
    variance f measLaw =
      (∑ s : Fin t → Bool, detP s * variance f (condMeasLaw s)) +
        variance (fun s ↦ ∫ z, f z ∂(condMeasLaw s)) hdet.toPMF.toMeasure := by
  have hmem : MemLp f 2 (hdet.toPMF.toMeasure.bind condMeasLaw) :=
    memLp_two_bind_probDist hdet condMeasLaw hf
  have hbind := TauCeti.Probability.variance_bind (μ := hdet.toPMF.toMeasure)
    (measurable_of_countable condMeasLaw) (Filter.Eventually.of_forall fun _ ↦ inferInstance) hmem
  rw [hmeas, hbind, integral_probDist_toMeasure hdet]

/-- Variance reduction inequality: for any `0 < m ≤ nh`, the efficient detection-stratified
estimator `effAmmsEst` has variance no larger than the general estimator `genAmmsEst`. -/
theorem effAmmsEst_variance_le_genAmmsEst_variance {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {t m nh : ℕ} (hm : 0 < m) (hmnh : m ≤ nh) (p : Option ι → ℝ)
    {detP : Option ι → (Fin t → Bool) → ℝ} (hdet : ∀ o, IsProbDist (detP o))
    {measLaw : Option ι → Measure Ω} {condMeasLaw : Option ι → (Fin t → Bool) → Measure Ω}
    [∀ o s, IsProbabilityMeasure (condMeasLaw o s)]
    (hmeas : ∀ o, measLaw o = (hdet o).toPMF.toMeasure.bind (condMeasLaw o))
    {f : Ω → ℝ} (hf : ∀ o s, MemLp f 2 (condMeasLaw o s)) :
    variance (effAmmsEst nh f p detP) (effSampleMeasure nh condMeasLaw) ≤
      variance (genAmmsEst m f p) (genSampleMeasure m measLaw) := by
  have hnh : 0 < nh := lt_of_lt_of_le hm hmnh
  have hprob_meas : ∀ o, IsProbabilityMeasure (measLaw o) := fun o ↦
    hmeas o ▸ isProbabilityMeasure_bind (measurable_of_countable (condMeasLaw o)).aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ inferInstance)
  have hmem_meas : ∀ o, MemLp f 2 (measLaw o) := fun o ↦
    hmeas o ▸ memLp_two_bind_probDist (hdet o) (condMeasLaw o) (hf o)
  rw [effAmmsEst_variance hnh p detP condMeasLaw hf, genAmmsEst_variance hm p hmem_meas]
  have hinner : ∀ o : Option ι,
      ∑ s : Fin t → Bool, detP o s ^ 2 * variance f (condMeasLaw o s) ≤
        variance f (measLaw o) := by
    intro o
    have hsq : ∀ s : Fin t → Bool,
        detP o s ^ 2 * variance f (condMeasLaw o s) ≤ detP o s * variance f (condMeasLaw o s) := by
      intro s
      have hdet_sq : detP o s ^ 2 ≤ detP o s := by
        nlinarith [(hdet o).nonneg s, (hdet o).le_one s]
      exact mul_le_mul_of_nonneg_right hdet_sq (variance_nonneg _ _)
    calc
      ∑ s : Fin t → Bool, detP o s ^ 2 * variance f (condMeasLaw o s)
          ≤ ∑ s : Fin t → Bool, detP o s * variance f (condMeasLaw o s) :=
        Finset.sum_le_sum fun s _ ↦ hsq s
      _ ≤ variance f (measLaw o) := by
        rw [variance_measLaw_eq_totalVariance (hdet o) (hmeas o) (hf o)]
        exact le_add_of_nonneg_right (variance_nonneg _ _)
  have houter :
      ∑ o : Option ι, p o ^ 2 * ∑ s : Fin t → Bool, detP o s ^ 2 * variance f (condMeasLaw o s) ≤
        ∑ o : Option ι, p o ^ 2 * variance f (measLaw o) :=
    Finset.sum_le_sum fun o _ ↦ mul_le_mul_of_nonneg_left (hinner o) (sq_nonneg _)
  have hsum_nonneg : 0 ≤ ∑ o : Option ι, p o ^ 2 * variance f (measLaw o) :=
    Finset.sum_nonneg fun o _ ↦ mul_nonneg (sq_nonneg _) (variance_nonneg _ _)
  have hdiv : (1 / (nh : ℝ)) ≤ 1 / (m : ℝ) :=
    one_div_le_one_div_of_le (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hmnh)
  calc
    (1 / (nh : ℝ)) *
        ∑ o : Option ι, p o ^ 2 * ∑ s : Fin t → Bool, detP o s ^ 2 * variance f (condMeasLaw o s)
        ≤ (1 / (nh : ℝ)) * ∑ o : Option ι, p o ^ 2 * variance f (measLaw o) :=
      mul_le_mul_of_nonneg_left houter (by positivity)
    _ ≤ (1 / (m : ℝ)) * ∑ o : Option ι, p o ^ 2 * variance f (measLaw o) :=
      mul_le_mul_of_nonneg_right hdiv hsum_nonneg

/-- When each conditional measurement distribution given `(o, s)` is a Dirac point mass (zero
measurement noise), `effAmmsEst` has zero variance for every `nh ≥ 1` (including `nh = 1`). -/
theorem effAmmsEst_variance_eq_zero_of_dirac {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {t nh : ℕ} (hnh : 0 < nh) (p : Option ι → ℝ)
    (detP : Option ι → (Fin t → Bool) → ℝ) (z₀ : Option ι → (Fin t → Bool) → Ω)
    (f : Ω → ℝ) :
    variance (effAmmsEst nh f p detP)
        (effSampleMeasure nh fun o s ↦ Measure.dirac (z₀ o s)) = 0 := by
  have hf : ∀ o s, MemLp f 2 (Measure.dirac (z₀ o s)) := fun o s ↦ memLp_dirac (by simp)
  rw [effAmmsEst_variance hnh p detP (fun o s ↦ Measure.dirac (z₀ o s)) hf]
  simp [variance_dirac]

end VarianceReduction

section ActivePairs

/-- Finset of `(o, s)` hypothesis and detection-sequence pairs assigned strictly positive
detection-sequence probability `0 < detSeqProb t Pd fov x a o s`. -/
noncomputable def activeDetPairs {α A : Type*} (t n : ℕ) (Pd : ℝ) (fov : A → Set α)
    [∀ a, DecidablePred (· ∈ fov a)] (x : Fin n → α) (a : Fin t → A) :
    Finset (Option (Fin n) × (Fin t → Bool)) := by
  classical
  exact Finset.univ.filter fun q ↦ 0 < detSeqProb t Pd fov x a q.1 q.2

/-- Membership characterization for `activeDetPairs`. -/
@[simp]
lemma mem_activeDetPairs {α A : Type*} (t n : ℕ) (Pd : ℝ) (fov : A → Set α)
    [∀ a, DecidablePred (· ∈ fov a)] (x : Fin n → α) (a : Fin t → A)
    (q : Option (Fin n) × (Fin t → Bool)) :
    q ∈ activeDetPairs t n Pd fov x a ↔ 0 < detSeqProb t Pd fov x a q.1 q.2 := by
  classical
  rw [activeDetPairs]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private def activeDetCover {t n : ℕ} :
    Finset (Option (Fin n) × (Fin t → Bool)) :=
  insert (none, fun _ : Fin t ↦ false)
    (Finset.univ.image fun p : Fin n × (Fin t → Bool) ↦ (some p.1, p.2))

private lemma card_activeDetCover (t n : ℕ) :
    (activeDetCover (t := t) (n := n)).card = 2 ^ t * n + 1 := by
  have hnot : (none, fun _ : Fin t ↦ false) ∉
      Finset.univ.image (fun p : Fin n × (Fin t → Bool) ↦ (some p.1, p.2)) := by
    simp
  have hinj : Function.Injective (fun p : Fin n × (Fin t → Bool) ↦ (some p.1, p.2)) := by
    rintro ⟨i₁, s₁⟩ ⟨i₂, s₂⟩ h
    simp only [Prod.mk.injEq, Option.some.injEq] at h
    exact Prod.ext h.1 h.2
  rw [activeDetCover, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool]
  ring

/-- Upper bound on the number of active `(o, s)` detection pairs: at most `2 ^ t * n + 1`. -/
theorem card_activeDetPairs_le {α A : Type*} (t n : ℕ) (Pd : ℝ) (fov : A → Set α)
    [∀ a, DecidablePred (· ∈ fov a)] (x : Fin n → α) (a : Fin t → A) :
    (activeDetPairs t n Pd fov x a).card ≤ 2 ^ t * n + 1 := by
  have hsub : activeDetPairs t n Pd fov x a ⊆ activeDetCover := by
    intro q hq
    rw [mem_activeDetPairs] at hq
    rcases q with ⟨o, s⟩
    rcases o with _ | i
    · have hs : s = fun _ ↦ false := by
        ext k
        by_contra htrue
        have hsk : s k = true := Bool.eq_true_of_not_eq_false htrue
        have hzero : detSeqProb t Pd fov x a none s = 0 := by
          rw [detSeqProb_apply]
          exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hsk])
        linarith
      subst hs
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i, s), Finset.mem_univ _, rfl⟩)
  exact (Finset.card_le_card hsub).trans_eq (card_activeDetCover t n)

/-- Total number of conditional samples drawn across active pairs is at most
`(2 ^ t * n + 1) * nh`. -/
theorem sampleCount_activeDetPairs_le {α A : Type*} (t n nh : ℕ) (Pd : ℝ) (fov : A → Set α)
    [∀ a, DecidablePred (· ∈ fov a)] (x : Fin n → α) (a : Fin t → A) :
    nh * (activeDetPairs t n Pd fov x a).card ≤ (2 ^ t * n + 1) * nh := by
  rw [Nat.mul_comm (2 ^ t * n + 1) nh]
  exact Nat.mul_le_mul_left nh (card_activeDetPairs_le t n Pd fov x a)

/-- Exact count `(2 ^ t * n + 1)` of active `(o, s)` pairs when `0 < Pd < 1` and all `n` target
location hypotheses lie within the sensor field of view at every step. -/
theorem card_activeDetPairs_eq {α A : Type*} (t n : ℕ) {Pd : ℝ} (h0 : 0 < Pd) (h1 : Pd < 1)
    (fov : A → Set α) [∀ a, DecidablePred (· ∈ fov a)] (x : Fin n → α) (a : Fin t → A)
    (hfov : ∀ i k, x i ∈ fov (a k)) :
    (activeDetPairs t n Pd fov x a).card = 2 ^ t * n + 1 := by
  have heq : activeDetPairs t n Pd fov x a = activeDetCover := by
    refine le_antisymm ?_ ?_
    · intro q hq
      rw [mem_activeDetPairs] at hq
      rcases q with ⟨o, s⟩
      rcases o with _ | i
      · have hs : s = fun _ ↦ false := by
          ext k
          by_contra htrue
          have hsk : s k = true := Bool.eq_true_of_not_eq_false htrue
          have hzero : detSeqProb t Pd fov x a none s = 0 := by
            rw [detSeqProb_apply]
            exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hsk])
          linarith
        subst hs
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i, s), Finset.mem_univ _, rfl⟩)
    · intro q hq
      rw [mem_activeDetPairs]
      rcases Finset.mem_insert.mp hq with rfl | hmem
      · rw [detSeqProb_apply]
        simp
      · rcases Finset.mem_image.mp hmem with ⟨⟨i, s⟩, _, rfl⟩
        rw [detSeqProb_apply]
        refine Finset.prod_pos fun k _ ↦ ?_
        rw [detProbStep_some_of_mem _ _ _ _ (hfov i k)]
        cases hsk : s k
        · simp [hsk, sub_pos.mpr h1]
        · simp [hsk, h0]
  rw [heq, card_activeDetCover]

end ActivePairs

section ConditionalSampling

/-- One-step conditional measurement mixture over posterior hypothesis weights `wHat`. -/
noncomputable def condNextMeasLaw {ι Z : Type*} [MeasurableSpace Z] (wHat : Option ι → ℝ)
    (nextLaw : Option ι → Measure Z) : Measure Z :=
  Measure.sum fun o : Option ι ↦ ENNReal.ofReal (wHat o) • nextLaw o

/-- Unfolding formula for `condNextMeasLaw`. -/
lemma condNextMeasLaw_def {ι Z : Type*} [MeasurableSpace Z] (wHat : Option ι → ℝ)
    (nextLaw : Option ι → Measure Z) :
    condNextMeasLaw wHat nextLaw =
      Measure.sum fun o : Option ι ↦ ENNReal.ofReal (wHat o) • nextLaw o := by
  rfl

/-- `condNextMeasLaw` equals `marginalMeasLaw`. -/
lemma condNextMeasLaw_eq_marginalMeasLaw {ι Z : Type*} [MeasurableSpace Z]
    (wHat : Option ι → ℝ) (nextLaw : Option ι → Measure Z) :
    condNextMeasLaw wHat nextLaw = marginalMeasLaw wHat nextLaw := by
  rfl

/-- Conditional AMMS-GOSPA mixture disintegration over posterior target hypothesis weights `wHat`
and one-step binary detection outcome `m : Bool` (`Section 6.2.2`). -/
theorem condAmmsGospa_eq_sum {α β ι Z A : Type*} [PseudoMetricSpace α]
    [MeasurableSpace (Finset α)] [Fintype ι] [MeasurableSpace Z] {Pd : ℝ} (h0 : 0 ≤ Pd)
    (h1 : Pd ≤ 1) (fov : A → Set β) [∀ a, DecidablePred (· ∈ fov a)] (x : ι → β) (a_next : A)
    {wHat : Option ι → ℝ} (hw : IsProbDist wHat) {nextLaw : Option ι → Measure Z}
    {condStepLaw : Option ι → Bool → Measure Z}
    (hnext : ∀ o, nextLaw o =
      (isProbDist_detProbStep fov x a_next o h0 h1).toPMF.toMeasure.bind (condStepLaw o))
    (c : ℝ) (postNext : Z → Measure (Finset α))
    (hint : ∀ o m, Integrable (fun z_next ↦ mmsGospa c (postNext z_next)) (condStepLaw o m)) :
    ammsGospa c postNext (condNextMeasLaw wHat nextLaw) =
      ∑ o : Option ι, wHat o * ∑ m : Bool,
        detProbStep Pd fov x a_next o m *
          ∫ z_next, mmsGospa c (postNext z_next) ∂(condStepLaw o m) := by
  have hint_o : ∀ o, Integrable (fun z_next ↦ mmsGospa c (postNext z_next)) (nextLaw o) := by
    intro o
    rw [hnext o]
    exact integrable_bind_probDist (isProbDist_detProbStep fov x a_next o h0 h1)
      (condStepLaw o) (hint o)
  rw [condNextMeasLaw_eq_marginalMeasLaw, ammsGospa_marginalMeasLaw hw c postNext hint_o]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [hnext o]
  exact congrArg (wHat o * ·)
    (integral_bind_probDist (isProbDist_detProbStep fov x a_next o h0 h1)
      (condStepLaw o) (hint o))

end ConditionalSampling

section TwoStepDetBellman

/-- Conditional stage-2 expected cost given `(a₁, z₁, a₂)` disintegrated over posterior target
hypothesis weights `wHat z₁ a₁` and binary detection outcome `m' : Bool` (`Section 6.2.2`). -/
noncomputable def detTwoStepCondObj {β ι Z A : Type*} [Fintype ι] [MeasurableSpace Z]
    (Pd₂ : ℝ) (fov : A → Set β) [∀ a, DecidablePred (· ∈ fov a)] (x : ι → β)
    (wHat : Z → A → Option ι → ℝ) (r₂ : Z → Z → A → A → ℝ)
    (condStep2Law : A → Z → A → Option ι → Bool → Measure Z)
    (a₁ : A) (z₁ : Z) (a₂ : A) : ℝ :=
  ∑ o' : Option ι, ∑ m' : Bool,
    wHat z₁ a₁ o' * detProbStep Pd₂ fov x a₂ o' m' *
      ∫ z₂, r₂ z₁ z₂ a₁ a₂ ∂(condStep2Law a₁ z₁ a₂ o' m')

/-- Unfolding formula for `detTwoStepCondObj`. -/
lemma detTwoStepCondObj_def {β ι Z A : Type*} [Fintype ι] [MeasurableSpace Z]
    (Pd₂ : ℝ) (fov : A → Set β) [∀ a, DecidablePred (· ∈ fov a)] (x : ι → β)
    (wHat : Z → A → Option ι → ℝ) (r₂ : Z → Z → A → A → ℝ)
    (condStep2Law : A → Z → A → Option ι → Bool → Measure Z)
    (a₁ : A) (z₁ : Z) (a₂ : A) :
    detTwoStepCondObj Pd₂ fov x wHat r₂ condStep2Law a₁ z₁ a₂ =
      ∑ o' : Option ι, ∑ m' : Bool,
        wHat z₁ a₁ o' * detProbStep Pd₂ fov x a₂ o' m' *
          ∫ z₂, r₂ z₁ z₂ a₁ a₂ ∂(condStep2Law a₁ z₁ a₂ o' m') := by
  rfl

/-- Two-step detection-disintegrated closed-loop Bellman first-step objective (`Section 6.2.2`).
-/
noncomputable def detTwoStepBellmanObj {β ι Z A : Type*} [Fintype ι] [MeasurableSpace Z]
    (lam Pd₁ Pd₂ : ℝ) (fov : A → Set β) [∀ a, DecidablePred (· ∈ fov a)] (x : ι → β)
    (p : Option ι → ℝ) (wHat : Z → A → Option ι → ℝ)
    (r₁ : Z → A → ℝ) (r₂ : Z → Z → A → A → ℝ)
    (condStep1Law : A → Option ι → Bool → Measure Z)
    (condStep2Law : A → Z → A → Option ι → Bool → Measure Z) (a₁ : A) : ℝ :=
  ∑ o : Option ι, ∑ m : Bool,
    p o * detProbStep Pd₁ fov x a₁ o m *
      ∫ z₁,
        (r₁ z₁ a₁ +
          lam * ⨅ a₂ : A, detTwoStepCondObj Pd₂ fov x wHat r₂ condStep2Law a₁ z₁ a₂)
        ∂(condStep1Law a₁ o m)

/-- Unfolding formula for `detTwoStepBellmanObj`. -/
lemma detTwoStepBellmanObj_def {β ι Z A : Type*} [Fintype ι] [MeasurableSpace Z]
    (lam Pd₁ Pd₂ : ℝ) (fov : A → Set β) [∀ a, DecidablePred (· ∈ fov a)] (x : ι → β)
    (p : Option ι → ℝ) (wHat : Z → A → Option ι → ℝ)
    (r₁ : Z → A → ℝ) (r₂ : Z → Z → A → A → ℝ)
    (condStep1Law : A → Option ι → Bool → Measure Z)
    (condStep2Law : A → Z → A → Option ι → Bool → Measure Z) (a₁ : A) :
    detTwoStepBellmanObj lam Pd₁ Pd₂ fov x p wHat r₁ r₂ condStep1Law condStep2Law a₁ =
      ∑ o : Option ι, ∑ m : Bool,
        p o * detProbStep Pd₁ fov x a₁ o m *
          ∫ z₁,
            (r₁ z₁ a₁ +
              lam * ⨅ a₂ : A, detTwoStepCondObj Pd₂ fov x wHat r₂ condStep2Law a₁ z₁ a₂)
            ∂(condStep1Law a₁ o m) := by
  rfl

/-- Pulling nonnegative discount factor `lam` inside the stage-2 infimum in
`detTwoStepBellmanObj` (`Section 6.2.2`). -/
lemma detTwoStepBellmanObj_eq_iInf_mul {β ι Z A : Type*} [Fintype ι] [MeasurableSpace Z]
    {lam : ℝ} (hlam : 0 ≤ lam) (Pd₁ Pd₂ : ℝ) (fov : A → Set β)
    [∀ a, DecidablePred (· ∈ fov a)] (x : ι → β) (p : Option ι → ℝ)
    (wHat : Z → A → Option ι → ℝ) (r₁ : Z → A → ℝ) (r₂ : Z → Z → A → A → ℝ)
    (condStep1Law : A → Option ι → Bool → Measure Z)
    (condStep2Law : A → Z → A → Option ι → Bool → Measure Z) (a₁ : A) :
    detTwoStepBellmanObj lam Pd₁ Pd₂ fov x p wHat r₁ r₂ condStep1Law condStep2Law a₁ =
      ∑ o : Option ι, ∑ m : Bool,
        p o * detProbStep Pd₁ fov x a₁ o m *
          ∫ z₁,
            (r₁ z₁ a₁ +
              ⨅ a₂ : A, lam * detTwoStepCondObj Pd₂ fov x wHat r₂ condStep2Law a₁ z₁ a₂)
            ∂(condStep1Law a₁ o m) := by
  rw [detTwoStepBellmanObj_def]
  simp_rw [Real.mul_iInf_of_nonneg hlam]

/-- Two-step expected cost evaluated along first-step action `a₁ : A` and feedback policy
`π₂ : Z → A`, disintegrated over detection outcomes at both steps (`Section 6.2.2`). -/
noncomputable def detTwoStepPolicyCost {β ι Z A : Type*} [Fintype ι] [MeasurableSpace Z]
    (lam Pd₁ Pd₂ : ℝ) (fov : A → Set β) [∀ a, DecidablePred (· ∈ fov a)] (x : ι → β)
    (p : Option ι → ℝ) (wHat : Z → A → Option ι → ℝ)
    (r₁ : Z → A → ℝ) (r₂ : Z → Z → A → A → ℝ)
    (condStep1Law : A → Option ι → Bool → Measure Z)
    (condStep2Law : A → Z → A → Option ι → Bool → Measure Z)
    (a₁ : A) (π₂ : Z → A) : ℝ :=
  ∑ o : Option ι, ∑ m : Bool,
    p o * detProbStep Pd₁ fov x a₁ o m *
      ∫ z₁,
        (r₁ z₁ a₁ + lam * detTwoStepCondObj Pd₂ fov x wHat r₂ condStep2Law a₁ z₁ (π₂ z₁))
        ∂(condStep1Law a₁ o m)

/-- Unfolding formula for `detTwoStepPolicyCost`. -/
lemma detTwoStepPolicyCost_def {β ι Z A : Type*} [Fintype ι] [MeasurableSpace Z]
    (lam Pd₁ Pd₂ : ℝ) (fov : A → Set β) [∀ a, DecidablePred (· ∈ fov a)] (x : ι → β)
    (p : Option ι → ℝ) (wHat : Z → A → Option ι → ℝ)
    (r₁ : Z → A → ℝ) (r₂ : Z → Z → A → A → ℝ)
    (condStep1Law : A → Option ι → Bool → Measure Z)
    (condStep2Law : A → Z → A → Option ι → Bool → Measure Z)
    (a₁ : A) (π₂ : Z → A) :
    detTwoStepPolicyCost lam Pd₁ Pd₂ fov x p wHat r₁ r₂ condStep1Law condStep2Law a₁ π₂ =
      ∑ o : Option ι, ∑ m : Bool,
        p o * detProbStep Pd₁ fov x a₁ o m *
          ∫ z₁,
            (r₁ z₁ a₁ + lam * detTwoStepCondObj Pd₂ fov x wHat r₂ condStep2Law a₁ z₁ (π₂ z₁))
            ∂(condStep1Law a₁ o m) := by
  rfl

/-- Explicit doubly-disintegrated sum expansion of `detTwoStepPolicyCost` over step-1 and
step-2 target hypotheses and binary detection outcomes (`Section 6.2.2`). -/
lemma detTwoStepPolicyCost_eq_sum {β ι Z A : Type*} [Fintype ι] [MeasurableSpace Z]
    (lam Pd₁ Pd₂ : ℝ) (fov : A → Set β) [∀ a, DecidablePred (· ∈ fov a)] (x : ι → β)
    (p : Option ι → ℝ) (wHat : Z → A → Option ι → ℝ)
    (r₁ : Z → A → ℝ) (r₂ : Z → Z → A → A → ℝ)
    (condStep1Law : A → Option ι → Bool → Measure Z)
    (condStep2Law : A → Z → A → Option ι → Bool → Measure Z)
    (a₁ : A) (π₂ : Z → A) :
    detTwoStepPolicyCost lam Pd₁ Pd₂ fov x p wHat r₁ r₂ condStep1Law condStep2Law a₁ π₂ =
      ∑ o : Option ι, ∑ m : Bool,
        p o * detProbStep Pd₁ fov x a₁ o m *
          ∫ z₁,
            (r₁ z₁ a₁ + lam * ∑ o' : Option ι, ∑ m' : Bool,
              wHat z₁ a₁ o' * detProbStep Pd₂ fov x (π₂ z₁) o' m' *
                ∫ z₂, r₂ z₁ z₂ a₁ (π₂ z₁) ∂(condStep2Law a₁ z₁ (π₂ z₁) o' m'))
            ∂(condStep1Law a₁ o m) := by
  rw [detTwoStepPolicyCost_def]
  simp_rw [detTwoStepCondObj_def]

/-- Lower bound comparing the two-step closed-loop Bellman objective at `a₁` against any
feedback policy `π₂ : Z → A` (`Section 6.2.2`). -/
theorem detTwoStepBellmanObj_le_policyCost {β ι Z A : Type*} [Fintype ι] [MeasurableSpace Z]
    [Finite A] {lam Pd₁ : ℝ} (hlam : 0 ≤ lam) (hPd₁0 : 0 ≤ Pd₁)
    (hPd₁1 : Pd₁ ≤ 1) (Pd₂ : ℝ) (fov : A → Set β) [∀ a, DecidablePred (· ∈ fov a)]
    (x : ι → β) {p : Option ι → ℝ} (hp : IsProbDist p) (wHat : Z → A → Option ι → ℝ)
    (r₁ : Z → A → ℝ) (r₂ : Z → Z → A → A → ℝ)
    (condStep1Law : A → Option ι → Bool → Measure Z)
    (condStep2Law : A → Z → A → Option ι → Bool → Measure Z) (a₁ : A) (π₂ : Z → A)
    (hint_bell : ∀ o m, Integrable
      (fun z₁ ↦ r₁ z₁ a₁ +
        lam * ⨅ a₂ : A, detTwoStepCondObj Pd₂ fov x wHat r₂ condStep2Law a₁ z₁ a₂)
      (condStep1Law a₁ o m))
    (hint_pol : ∀ o m, Integrable
      (fun z₁ ↦ r₁ z₁ a₁ +
        lam * detTwoStepCondObj Pd₂ fov x wHat r₂ condStep2Law a₁ z₁ (π₂ z₁))
      (condStep1Law a₁ o m)) :
    detTwoStepBellmanObj lam Pd₁ Pd₂ fov x p wHat r₁ r₂ condStep1Law condStep2Law a₁ ≤
      detTwoStepPolicyCost lam Pd₁ Pd₂ fov x p wHat r₁ r₂ condStep1Law condStep2Law a₁ π₂ := by
  rw [detTwoStepBellmanObj_def, detTwoStepPolicyCost_def]
  refine Finset.sum_le_sum fun o _ ↦ Finset.sum_le_sum fun m _ ↦ ?_
  have hw_nonneg : 0 ≤ p o * detProbStep Pd₁ fov x a₁ o m :=
    mul_nonneg (hp.nonneg o) ((isProbDist_detProbStep fov x a₁ o hPd₁0 hPd₁1).nonneg m)
  refine mul_le_mul_of_nonneg_left ?_ hw_nonneg
  refine integral_mono (hint_bell o m) (hint_pol o m) fun z₁ ↦ ?_
  have hinf :
      (⨅ a₂ : A, detTwoStepCondObj Pd₂ fov x wHat r₂ condStep2Law a₁ z₁ a₂) ≤
        detTwoStepCondObj Pd₂ fov x wHat r₂ condStep2Law a₁ z₁ (π₂ z₁) :=
    ciInf_le (Finite.bddBelow_range _) (π₂ z₁)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hinf hlam)

/-- Optimal closed-loop Bellman value `⨅ a₁, detTwoStepBellmanObj ... a₁` lower-bounds the
expected cost of any action-policy pair `(a₁, π₂)` (`Section 6.2.2`). -/
theorem iInf_detTwoStepBellmanObj_le_policyCost {β ι Z A : Type*} [Fintype ι] [MeasurableSpace Z]
    [Finite A] {lam Pd₁ : ℝ} (hlam : 0 ≤ lam) (hPd₁0 : 0 ≤ Pd₁)
    (hPd₁1 : Pd₁ ≤ 1) (Pd₂ : ℝ) (fov : A → Set β) [∀ a, DecidablePred (· ∈ fov a)]
    (x : ι → β) {p : Option ι → ℝ} (hp : IsProbDist p) (wHat : Z → A → Option ι → ℝ)
    (r₁ : Z → A → ℝ) (r₂ : Z → Z → A → A → ℝ)
    (condStep1Law : A → Option ι → Bool → Measure Z)
    (condStep2Law : A → Z → A → Option ι → Bool → Measure Z) (a₁ : A) (π₂ : Z → A)
    (hint_bell : ∀ o m, Integrable
      (fun z₁ ↦ r₁ z₁ a₁ +
        lam * ⨅ a₂ : A, detTwoStepCondObj Pd₂ fov x wHat r₂ condStep2Law a₁ z₁ a₂)
      (condStep1Law a₁ o m))
    (hint_pol : ∀ o m, Integrable
      (fun z₁ ↦ r₁ z₁ a₁ +
        lam * detTwoStepCondObj Pd₂ fov x wHat r₂ condStep2Law a₁ z₁ (π₂ z₁))
      (condStep1Law a₁ o m)) :
    (⨅ a₁' : A, detTwoStepBellmanObj lam Pd₁ Pd₂ fov x p wHat r₁ r₂ condStep1Law condStep2Law a₁') ≤
      detTwoStepPolicyCost lam Pd₁ Pd₂ fov x p wHat r₁ r₂ condStep1Law condStep2Law a₁ π₂ :=
  (ciInf_le (Finite.bddBelow_range _) a₁).trans
    (detTwoStepBellmanObj_le_policyCost hlam hPd₁0 hPd₁1 Pd₂ fov x hp wHat r₁ r₂
      condStep1Law condStep2Law a₁ π₂ hint_bell hint_pol)

/-- Existence of an optimal two-step closed-loop policy `(a₁hat, a₂hat)` over a finite nonempty
action space `A`: `a₁hat` globally minimizes `detTwoStepBellmanObj` and `a₂hat a₁ z₁` globally
minimizes `detTwoStepCondObj ... a₁ z₁` for every `(a₁, z₁)` (`Section 6.2.2`). -/
theorem exists_detTwoStepBellmanPolicy {β ι Z A : Type*} [Fintype ι] [MeasurableSpace Z]
    [Finite A] [Nonempty A] (lam Pd₁ Pd₂ : ℝ) (fov : A → Set β)
    [∀ a, DecidablePred (· ∈ fov a)] (x : ι → β) (p : Option ι → ℝ)
    (wHat : Z → A → Option ι → ℝ) (r₁ : Z → A → ℝ) (r₂ : Z → Z → A → A → ℝ)
    (condStep1Law : A → Option ι → Bool → Measure Z)
    (condStep2Law : A → Z → A → Option ι → Bool → Measure Z) :
    ∃ (a₁hat : A) (a₂hat : A → Z → A),
      (∀ a₁ : A,
        detTwoStepBellmanObj lam Pd₁ Pd₂ fov x p wHat r₁ r₂ condStep1Law condStep2Law a₁hat ≤
          detTwoStepBellmanObj lam Pd₁ Pd₂ fov x p wHat r₁ r₂ condStep1Law condStep2Law a₁) ∧
      (∀ a₁ : A, ∀ z₁ : Z, ∀ a₂ : A,
        detTwoStepCondObj Pd₂ fov x wHat r₂ condStep2Law a₁ z₁ (a₂hat a₁ z₁) ≤
          detTwoStepCondObj Pd₂ fov x wHat r₂ condStep2Law a₁ z₁ a₂) := by
  have : Fintype A := Fintype.ofFinite A
  obtain ⟨a₁hat, _, ha₁⟩ := Finset.exists_min_image Finset.univ
    (detTwoStepBellmanObj lam Pd₁ Pd₂ fov x p wHat r₁ r₂ condStep1Law condStep2Law)
    Finset.univ_nonempty
  have hex₂ : ∀ a₁ : A, ∀ z₁ : Z, ∃ a₂ : A, ∀ a₂' : A,
      detTwoStepCondObj Pd₂ fov x wHat r₂ condStep2Law a₁ z₁ a₂ ≤
        detTwoStepCondObj Pd₂ fov x wHat r₂ condStep2Law a₁ z₁ a₂' := by
    intro a₁ z₁
    obtain ⟨a₂, _, ha₂⟩ := Finset.exists_min_image Finset.univ
      (detTwoStepCondObj Pd₂ fov x wHat r₂ condStep2Law a₁ z₁) Finset.univ_nonempty
    exact ⟨a₂, fun a₂' ↦ ha₂ a₂' (Finset.mem_univ a₂')⟩
  choose a₂hat ha₂ using hex₂
  exact ⟨a₁hat, a₂hat, fun a₁ ↦ ha₁ a₁ (Finset.mem_univ a₁), ha₂⟩

/-- Exact two-step optimal value evaluation `\hat{V}_{1:2}^\star`: for any global Bellman
minimizer `(a₁hat, a₂hat)`, the infimum of `detTwoStepBellmanObj` over `A` equals
`detTwoStepPolicyCost` evaluated at `(a₁hat, a₂hat a₁hat)` (`Section 6.2.2`). -/
theorem detTwoStepBellman_eq_policyCost {β ι Z A : Type*} [Fintype ι] [MeasurableSpace Z]
    (lam Pd₁ Pd₂ : ℝ) (fov : A → Set β) [∀ a, DecidablePred (· ∈ fov a)] (x : ι → β)
    (p : Option ι → ℝ) (wHat : Z → A → Option ι → ℝ)
    (r₁ : Z → A → ℝ) (r₂ : Z → Z → A → A → ℝ)
    (condStep1Law : A → Option ι → Bool → Measure Z)
    (condStep2Law : A → Z → A → Option ι → Bool → Measure Z)
    {a₁hat : A} {a₂hat : A → Z → A}
    (ha₁ : ∀ a₁ : A,
      detTwoStepBellmanObj lam Pd₁ Pd₂ fov x p wHat r₁ r₂ condStep1Law condStep2Law a₁hat ≤
        detTwoStepBellmanObj lam Pd₁ Pd₂ fov x p wHat r₁ r₂ condStep1Law condStep2Law a₁)
    (ha₂ : ∀ a₁ : A, ∀ z₁ : Z, ∀ a₂ : A,
      detTwoStepCondObj Pd₂ fov x wHat r₂ condStep2Law a₁ z₁ (a₂hat a₁ z₁) ≤
        detTwoStepCondObj Pd₂ fov x wHat r₂ condStep2Law a₁ z₁ a₂) :
    (⨅ a₁ : A, detTwoStepBellmanObj lam Pd₁ Pd₂ fov x p wHat r₁ r₂ condStep1Law condStep2Law a₁) =
      detTwoStepPolicyCost lam Pd₁ Pd₂ fov x p wHat r₁ r₂ condStep1Law condStep2Law
        a₁hat (a₂hat a₁hat) := by
  have : Nonempty A := ⟨a₁hat⟩
  have hmin1 :
      (⨅ a₁ : A,
          detTwoStepBellmanObj lam Pd₁ Pd₂ fov x p wHat r₁ r₂ condStep1Law condStep2Law a₁) =
        detTwoStepBellmanObj lam Pd₁ Pd₂ fov x p wHat r₁ r₂ condStep1Law condStep2Law a₁hat := by
    refine le_antisymm ?_ (le_ciInf ha₁)
    exact ciInf_le
      ⟨detTwoStepBellmanObj lam Pd₁ Pd₂ fov x p wHat r₁ r₂ condStep1Law condStep2Law a₁hat,
        by rintro _ ⟨a₁, rfl⟩; exact ha₁ a₁⟩ a₁hat
  have hmin2 : ∀ z₁ : Z,
      (⨅ a₂ : A, detTwoStepCondObj Pd₂ fov x wHat r₂ condStep2Law a₁hat z₁ a₂) =
        detTwoStepCondObj Pd₂ fov x wHat r₂ condStep2Law a₁hat z₁ (a₂hat a₁hat z₁) := by
    intro z₁
    refine le_antisymm ?_ (le_ciInf fun a₂ ↦ ha₂ a₁hat z₁ a₂)
    exact ciInf_le
      ⟨detTwoStepCondObj Pd₂ fov x wHat r₂ condStep2Law a₁hat z₁ (a₂hat a₁hat z₁),
        by rintro _ ⟨a₂, rfl⟩; exact ha₂ a₁hat z₁ a₂⟩ (a₂hat a₁hat z₁)
  rw [hmin1, detTwoStepBellmanObj_def, detTwoStepPolicyCost_def]
  simp_rw [hmin2]

/-- Exact equivalence between the detection-disintegrated two-step policy cost
`detTwoStepPolicyCost` and the nested expectation over `marginalMeasLaw` and `condNextMeasLaw`
(`Section 6.2.2`). -/
theorem detTwoStepPolicyCost_eq_amms {β ι Z A : Type*} [Fintype ι] [MeasurableSpace Z]
    (lam : ℝ) {Pd₁ Pd₂ : ℝ} (hPd₁0 : 0 ≤ Pd₁) (hPd₁1 : Pd₁ ≤ 1)
    (hPd₂0 : 0 ≤ Pd₂) (hPd₂1 : Pd₂ ≤ 1)
    (fov : A → Set β) [∀ a, DecidablePred (· ∈ fov a)] (x : ι → β)
    {p : Option ι → ℝ} (hp : IsProbDist p) (wHat : Z → A → Option ι → ℝ)
    (r₁ : Z → A → ℝ) (r₂ : Z → Z → A → A → ℝ) (a₁ : A) (π₂ : Z → A)
    (hw : ∀ z₁, IsProbDist (wHat z₁ a₁))
    {step1Law : Option ι → Measure Z} {condStep1Law : A → Option ι → Bool → Measure Z}
    (hstep1 : ∀ o, step1Law o =
      (isProbDist_detProbStep fov x a₁ o hPd₁0 hPd₁1).toPMF.toMeasure.bind (condStep1Law a₁ o))
    {step2Law : Z → Option ι → Measure Z}
    {condStep2Law : A → Z → A → Option ι → Bool → Measure Z}
    (hstep2 : ∀ z₁ o', step2Law z₁ o' =
      (isProbDist_detProbStep fov x (π₂ z₁) o' hPd₂0 hPd₂1).toPMF.toMeasure.bind
        (condStep2Law a₁ z₁ (π₂ z₁) o'))
    (hint1 : ∀ o m, Integrable
      (fun z₁ ↦ r₁ z₁ a₁ +
        lam * detTwoStepCondObj Pd₂ fov x wHat r₂ condStep2Law a₁ z₁ (π₂ z₁))
      (condStep1Law a₁ o m))
    (hint2 : ∀ z₁ o' m', Integrable (fun z₂ ↦ r₂ z₁ z₂ a₁ (π₂ z₁))
      (condStep2Law a₁ z₁ (π₂ z₁) o' m')) :
    detTwoStepPolicyCost lam Pd₁ Pd₂ fov x p wHat r₁ r₂ condStep1Law condStep2Law a₁ π₂ =
      ∫ z₁,
        (r₁ z₁ a₁ +
          lam * ∫ z₂, r₂ z₁ z₂ a₁ (π₂ z₁) ∂(condNextMeasLaw (wHat z₁ a₁) (step2Law z₁)))
        ∂(marginalMeasLaw p step1Law) := by
  have hinner : ∀ z₁ : Z,
      ∫ z₂, r₂ z₁ z₂ a₁ (π₂ z₁) ∂(condNextMeasLaw (wHat z₁ a₁) (step2Law z₁)) =
        detTwoStepCondObj Pd₂ fov x wHat r₂ condStep2Law a₁ z₁ (π₂ z₁) := by
    intro z₁
    have hint2_o' : ∀ o' : Option ι,
        Integrable (fun z₂ ↦ r₂ z₁ z₂ a₁ (π₂ z₁)) (step2Law z₁ o') := by
      intro o'
      rw [hstep2 z₁ o']
      exact integrable_bind_probDist (isProbDist_detProbStep fov x (π₂ z₁) o' hPd₂0 hPd₂1)
        (condStep2Law a₁ z₁ (π₂ z₁) o') (hint2 z₁ o')
    rw [condNextMeasLaw_eq_marginalMeasLaw, integral_marginalMeasLaw (hw z₁) hint2_o',
      detTwoStepCondObj_def]
    refine Finset.sum_congr rfl fun o' _ ↦ ?_
    rw [hstep2 z₁ o',
      integral_bind_probDist (isProbDist_detProbStep fov x (π₂ z₁) o' hPd₂0 hPd₂1)
        (condStep2Law a₁ z₁ (π₂ z₁) o') (hint2 z₁ o'),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    ring
  have hint1_o : ∀ o : Option ι,
      Integrable
        (fun z₁ ↦ r₁ z₁ a₁ +
          lam * detTwoStepCondObj Pd₂ fov x wHat r₂ condStep2Law a₁ z₁ (π₂ z₁))
        (step1Law o) := by
    intro o
    rw [hstep1 o]
    exact integrable_bind_probDist (isProbDist_detProbStep fov x a₁ o hPd₁0 hPd₁1)
      (condStep1Law a₁ o) (hint1 o)
  simp_rw [hinner]
  rw [integral_marginalMeasLaw hp hint1_o, detTwoStepPolicyCost_def]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [hstep1 o,
    integral_bind_probDist (isProbDist_detProbStep fov x a₁ o hPd₁0 hPd₁1)
      (condStep1Law a₁ o) (hint1 o),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

end TwoStepDetBellman

end Papers.arxiv_2308_07088
