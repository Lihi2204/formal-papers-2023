module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis González-De La Fuente, Alicia
   Nieto-Reyes, Pedro Terán, "Statistical depth and support medians for fuzzy data",
   arXiv:2310.13478 (2023-10-20), https://arxiv.org/abs/2310.13478. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv-2310.13478/README.md.
-/

public import Papers.arxiv_2310_13478.DepthAndMedians

import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional

/-!
# Simplicial Depth Medians for Continuous Fuzzy Random Variables

Formalizes Theorem 4.9 and the continuous-CDF Fubini representations of $D_{mS}$ and $D_{FS}$
(Section 5, proof of Theorem 4.9) of Luis González-De La Fuente, Alicia Nieto-Reyes, and Pedro
Terán (*Statistical depth and support medians for fuzzy data*, `arXiv:2310.13478v1`, 2023-10-20):

- `modifiedSimplicialDepth_eq_integral_continuous` and
  `fuzzySimplicialDepth_eq_iInf_integral_continuous`: Fubini integral
  formulas in terms of $2 F_{u,\alpha}(s_U(u,\alpha))(1 - F_{u,\alpha}(s_U(u,\alpha)))$ for
  $\mathcal{X} \in C^0[\mathcal{F}_c(\mathbb{R})]$.
- `modifiedSimplicialDepth_le_half_of_isContinuous`, `fuzzySimplicialDepth_le_half_of_isContinuous`,
  `modifiedSimplicialDepth_eq_half_of_mem_supportMedianSet`,
  `fuzzySimplicialDepth_eq_half_of_mem_supportMedianSet`: universal $1/2$ upper bound and
  attainment on $\Med_s(\mathcal{X})$.
- `supportMedianSet_eq_depthMedianSet_modifiedSimplicialDepth` and
  `supportMedianSet_eq_depthMedianSet_fuzzySimplicialDepth` (Theorem 4.9): equality
  $\Med_s(\mathcal{X}) = \Med(\mathcal{X}; D_{mS}) = \Med(\mathcal{X}; D_{FS})$ proved without
  requiring $L^1$-integrability of $\mathcal{X}$.
- `simplicial_medians_eq_singleton_of_unique_median`,
  `simplicial_medians_eq_singleton_of_strictMono_cdf`: sharp singleton coincidence
  $\{\med_{Si}(\mathcal{X})\} = \{\med_{Gr}(\mathcal{X})\}$ when univariate medians are unique
  (Theorem 4.9 repair; see `README.md#formalization-notes`).

## Source correspondence

- `Median-20231020bis.tex`:
  - Section 4 (Theorem 4.9) & Section 5 (lines 977–986):
    `modifiedSimplicialDepth_eq_integral_continuous`,
    `fuzzySimplicialDepth_eq_iInf_integral_continuous`,
    `supportMedianSet_eq_depthMedianSet_modifiedSimplicialDepth`,
    `supportMedianSet_eq_depthMedianSet_fuzzySimplicialDepth`,
    `simplicial_medians_eq_singleton_of_unique_median`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2310_13478

open _root_.ProbabilityTheory ProbabilityTheory

section ContinuousSimplicialIntegrals

variable {Ω : Type*} [MeasurableSpace Ω]

private def simplicialCdfIntegrand (X : Ω → FuzzyConvexBody ℝ) (P : Measure Ω)
    (U : FuzzyConvexBody ℝ) (u : Metric.sphere (0 : ℝ) 1) (α : Set.Icc (0 : ℝ) 1) : ℝ :=
  2 * _root_.ProbabilityTheory.cdf (P.map (fun ω ↦ (X ω).supportFun u α)) (U.supportFun u α) *
    (1 - _root_.ProbabilityTheory.cdf (P.map (fun ω ↦ (X ω).supportFun u α)) (U.supportFun u α))

private lemma two_mul_mul_one_sub_le_half (t : ℝ) : 2 * t * (1 - t) ≤ 1 / 2 := by
  nlinarith [sq_nonneg (t - 1 / 2)]

private lemma half_sub_two_mul_mul_one_sub_nonneg (t : ℝ) : 0 ≤ 1 / 2 - 2 * t * (1 - t) := by
  nlinarith [sq_nonneg (t - 1 / 2)]

private lemma half_sub_two_mul_mul_one_sub_eq_zero_iff (t : ℝ) :
    1 / 2 - 2 * t * (1 - t) = 0 ↔ t = 1 / 2 := by
  have hid : 1 / 2 - 2 * t * (1 - t) = 2 * (t - 1 / 2) ^ 2 := by ring
  rw [hid]
  exact ⟨fun h ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)), by rintro rfl; norm_num⟩

private lemma simplicial_prob_real_eq_integrand {X : Ω → FuzzyConvexBody ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsContinuousFuzzyRandomVar X P) (U : FuzzyConvexBody ℝ)
    (u : Metric.sphere (0 : ℝ) 1) (α : Set.Icc (0 : ℝ) 1) :
    (iidSampleMeasure (Module.finrank ℝ ℝ + 1) P).real
      {ωs | U.supportFun u α ∈ Set.Icc (simplicialMin X u α ωs) (simplicialMax X u α ωs)} =
      simplicialCdfIntegrand X P U u α := by
  have hdim : Module.finrank ℝ ℝ + 1 = 2 := by rw [Module.finrank_self ℝ]
  have hprob :
      (iidSampleMeasure (Module.finrank ℝ ℝ + 1) P).real
        {ωs | U.supportFun u α ∈
          Set.Icc (simplicialMin X u α ωs) (simplicialMax X u α ωs)} =
      1 - (1 - _root_.ProbabilityTheory.cdf (P.map (fun ω ↦ (X ω).supportFun u α))
            (U.supportFun u α)) ^ (Module.finrank ℝ ℝ + 1) -
        _root_.ProbabilityTheory.cdf (P.map (fun ω ↦ (X ω).supportFun u α))
          (U.supportFun u α) ^ (Module.finrank ℝ ℝ + 1) :=
    prob_mem_Icc_iid_min_max_of_hasContinuousCDF
      (measurable_supportFun_at hX.1 u α) (hX.2 u α)
      (by positivity : 0 < Module.finrank ℝ ℝ + 1) (U.supportFun u α)
  dsimp only [simplicialCdfIntegrand]
  rw [hprob, hdim]
  ring

/-- Continuous-CDF Fubini representation of `modifiedSimplicialDepth` on `ℝ`
(Section 5, proof of Theorem 4.9, line 984). -/
theorem modifiedSimplicialDepth_eq_integral_continuous {X : Ω → FuzzyConvexBody ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : IsContinuousFuzzyRandomVar X P)
    (U : FuzzyConvexBody ℝ) :
    modifiedSimplicialDepth U X P =
      ∫ p : Metric.sphere (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1,
        2 * _root_.ProbabilityTheory.cdf (P.map (fun ω ↦ (X ω).supportFun p.1 p.2))
          (U.supportFun p.1 p.2) *
          (1 - _root_.ProbabilityTheory.cdf (P.map (fun ω ↦ (X ω).supportFun p.1 p.2))
            (U.supportFun p.1 p.2))
        ∂rhoMeasure ℝ := by
  rw [modifiedSimplicialDepth_eq_integral hX.1 U]
  exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦
    simplicial_prob_real_eq_integrand hX U p.1 p.2)

/-- Continuous-CDF Fubini representation of `fuzzySimplicialDepth` on `ℝ`
(Section 5, proof of Theorem 4.9, line 988). -/
theorem fuzzySimplicialDepth_eq_iInf_integral_continuous {X : Ω → FuzzyConvexBody ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : IsContinuousFuzzyRandomVar X P)
    (U : FuzzyConvexBody ℝ) :
    fuzzySimplicialDepth U X P =
      ⨅ u : Metric.sphere (0 : ℝ) 1,
        ∫ α : Set.Icc (0 : ℝ) 1,
          2 * _root_.ProbabilityTheory.cdf (P.map (fun ω ↦ (X ω).supportFun u α))
            (U.supportFun u α) *
            (1 - _root_.ProbabilityTheory.cdf (P.map (fun ω ↦ (X ω).supportFun u α))
              (U.supportFun u α))
          ∂((volume : Measure ℝ).comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)) := by
  rw [fuzzySimplicialDepth_eq_iInf_integral hX.1 U]
  congr 1; ext u
  exact integral_congr_ae (Filter.Eventually.of_forall fun α ↦
    simplicial_prob_real_eq_integrand hX U u α)

private lemma measurable_simplicialEvent_prod_real {X : Ω → FuzzyConvexBody ℝ}
    (hX : IsFuzzyRandomVar X) (U : FuzzyConvexBody ℝ) :
    MeasurableSet
      {q : (Fin (Module.finrank ℝ ℝ + 1) → Ω) ×
            (Metric.sphere (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) |
        U.supportFun q.2.1 q.2.2 ∈
          Set.Icc (simplicialMin X q.2.1 q.2.2 q.1) (simplicialMax X q.2.1 q.2.2 q.1)} := by
  have hmU : Measurable (fun q : (Fin (Module.finrank ℝ ℝ + 1) → Ω) ×
      (Metric.sphere (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) ↦ U.supportFun q.2.1 q.2.2) :=
    (measurable_supportFun_pair U).comp measurable_snd
  have hm_i : ∀ i : Fin (Module.finrank ℝ ℝ + 1),
      Measurable (fun q : (Fin (Module.finrank ℝ ℝ + 1) → Ω) ×
        (Metric.sphere (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) ↦
          (X (q.1 i)).supportFun q.2.1 q.2.2) := fun i ↦
    (measurable_supportFun_prod hX).comp
      (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))
  have h_eq :
      {q : (Fin (Module.finrank ℝ ℝ + 1) → Ω) ×
            (Metric.sphere (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) |
        U.supportFun q.2.1 q.2.2 ∈
          Set.Icc (simplicialMin X q.2.1 q.2.2 q.1) (simplicialMax X q.2.1 q.2.2 q.1)} =
      (⋃ i : Fin (Module.finrank ℝ ℝ + 1),
        {q | (X (q.1 i)).supportFun q.2.1 q.2.2 ≤ U.supportFun q.2.1 q.2.2}) ∩
      (⋃ i : Fin (Module.finrank ℝ ℝ + 1),
        {q | U.supportFun q.2.1 q.2.2 ≤ (X (q.1 i)).supportFun q.2.1 q.2.2}) := by
    ext q
    change Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ (X (q.1 i)).supportFun q.2.1 q.2.2) ≤ U.supportFun q.2.1 q.2.2 ∧
      U.supportFun q.2.1 q.2.2 ≤ Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ (X (q.1 i)).supportFun q.2.1 q.2.2) ↔ _
    simp only [Set.mem_ofPred_eq, Finset.inf'_le_iff, Finset.le_sup'_iff,
      Finset.mem_univ, true_and, Set.mem_inter_iff, Set.mem_iUnion]
  rw [h_eq]
  exact (MeasurableSet.iUnion fun i ↦ measurableSet_le (hm_i i) hmU).inter
    (MeasurableSet.iUnion fun i ↦ measurableSet_le hmU (hm_i i))

private lemma integrable_section_real {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {ν : Measure β} [IsFiniteMeasure ν]
    {S : Set (α × β)} (hS : MeasurableSet S) :
    Integrable (fun y : β ↦ μ.real {x : α | (x, y) ∈ S}) ν := by
  have h_str : StronglyMeasurable (fun y : β ↦ ∫ x, S.indicator (fun _ ↦ (1 : ℝ)) (x, y) ∂μ) :=
    (measurable_const.indicator hS).stronglyMeasurable.integral_prod_left'
  have h_eq : (fun y : β ↦ μ.real {x : α | (x, y) ∈ S}) =
      fun y ↦ ∫ x, S.indicator (fun _ ↦ (1 : ℝ)) (x, y) ∂μ := by
    ext y
    have hm : MeasurableSet {x : α | (x, y) ∈ S} :=
      hS.preimage (measurable_id.prodMk measurable_const)
    change μ.real {x : α | (x, y) ∈ S} =
      ∫ x, {x : α | (x, y) ∈ S}.indicator (fun _ ↦ (1 : ℝ)) x ∂μ
    rw [integral_indicator_const (1 : ℝ) hm, smul_eq_mul, mul_one]
  rw [h_eq]
  refine Integrable.of_bound h_str.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [← congrFun h_eq y, Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

private lemma integrable_integrand_prod {X : Ω → FuzzyConvexBody ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsContinuousFuzzyRandomVar X P) (U : FuzzyConvexBody ℝ) :
    Integrable (fun p : Metric.sphere (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦
      simplicialCdfIntegrand X P U p.1 p.2) (rhoMeasure ℝ) := by
  have h_eq : (fun p : Metric.sphere (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦
      simplicialCdfIntegrand X P U p.1 p.2) =
      fun p ↦ (iidSampleMeasure (Module.finrank ℝ ℝ + 1) P).real
        {ωs | U.supportFun p.1 p.2 ∈
          Set.Icc (simplicialMin X p.1 p.2 ωs) (simplicialMax X p.1 p.2 ωs)} := by
    ext p; exact (simplicial_prob_real_eq_integrand hX U p.1 p.2).symm
  rw [h_eq]; exact integrable_section_real (measurable_simplicialEvent_prod_real hX.1 U)

private lemma integrable_integrand_Icc {X : Ω → FuzzyConvexBody ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsContinuousFuzzyRandomVar X P) (U : FuzzyConvexBody ℝ)
    (u : Metric.sphere (0 : ℝ) 1) :
    Integrable (fun α : Set.Icc (0 : ℝ) 1 ↦ simplicialCdfIntegrand X P U u α)
      ((volume : Measure ℝ).comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)) := by
  have h_eq : (fun α : Set.Icc (0 : ℝ) 1 ↦ simplicialCdfIntegrand X P U u α) =
      fun α ↦ (iidSampleMeasure (Module.finrank ℝ ℝ + 1) P).real
        {ωs | U.supportFun u α ∈ Set.Icc (simplicialMin X u α ωs) (simplicialMax X u α ωs)} := by
    ext α; exact (simplicial_prob_real_eq_integrand hX U u α).symm
  rw [h_eq]
  exact integrable_section_real ((measurable_simplicialEvent_prod_real hX.1 U).preimage
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))

private lemma integral_Icc_integrand_nonneg {X : Ω → FuzzyConvexBody ℝ} {P : Measure Ω}
    (U : FuzzyConvexBody ℝ) (u : Metric.sphere (0 : ℝ) 1) :
    0 ≤ ∫ α : Set.Icc (0 : ℝ) 1, simplicialCdfIntegrand X P U u α
      ∂((volume : Measure ℝ).comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)) :=
  integral_nonneg fun _ ↦
    mul_nonneg (mul_nonneg zero_le_two (cdf_nonneg _ _)) (sub_nonneg.mpr (cdf_le_one _ _))

private lemma integral_Icc_integrand_le_half {X : Ω → FuzzyConvexBody ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsContinuousFuzzyRandomVar X P) (U : FuzzyConvexBody ℝ)
    (u : Metric.sphere (0 : ℝ) 1) :
    ∫ α : Set.Icc (0 : ℝ) 1, simplicialCdfIntegrand X P U u α
      ∂((volume : Measure ℝ).comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)) ≤ 1 / 2 := by
  let νIcc : Measure (Set.Icc (0 : ℝ) 1) := (volume : Measure ℝ).comap Subtype.val
  refine (integral_mono (integrable_integrand_Icc hX U u) (integrable_const _) fun _ ↦
    two_mul_mul_one_sub_le_half _).trans_eq ?_
  rw [integral_const, smul_eq_mul, probReal_univ, one_mul]

/-- Universal upper bound `modifiedSimplicialDepth U X P ≤ 1 / 2` for continuous fuzzy random
variables on `ℝ`. -/
theorem modifiedSimplicialDepth_le_half_of_isContinuous {X : Ω → FuzzyConvexBody ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : IsContinuousFuzzyRandomVar X P)
    (U : FuzzyConvexBody ℝ) : modifiedSimplicialDepth U X P ≤ 1 / 2 := by
  rw [modifiedSimplicialDepth_eq_integral_continuous hX U]
  refine (integral_mono (integrable_integrand_prod hX U) (integrable_const _) fun _ ↦
    two_mul_mul_one_sub_le_half _).trans_eq ?_
  rw [integral_const, smul_eq_mul, probReal_univ, one_mul]

/-- Universal upper bound `fuzzySimplicialDepth U X P ≤ 1 / 2` for continuous fuzzy random
variables on `ℝ`. -/
theorem fuzzySimplicialDepth_le_half_of_isContinuous {X : Ω → FuzzyConvexBody ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : IsContinuousFuzzyRandomVar X P)
    (U : FuzzyConvexBody ℝ) : fuzzySimplicialDepth U X P ≤ 1 / 2 := by
  rw [fuzzySimplicialDepth_eq_iInf_integral_continuous hX U]
  have hbdd : BddBelow (Set.range fun u : Metric.sphere (0 : ℝ) 1 ↦
      ∫ α : Set.Icc (0 : ℝ) 1, simplicialCdfIntegrand X P U u α
        ∂((volume : Measure ℝ).comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ))) :=
    ⟨0, by rintro _ ⟨u, rfl⟩; exact integral_Icc_integrand_nonneg U u⟩
  exact (ciInf_le hbdd ⟨1, by simp⟩).trans (integral_Icc_integrand_le_half hX U ⟨1, by simp⟩)

/-- Every support median `A ∈ supportMedianSet X P` achieves `modifiedSimplicialDepth A X P = 1 / 2`
when `X` is a continuous fuzzy random variable on `ℝ`. -/
theorem modifiedSimplicialDepth_eq_half_of_mem_supportMedianSet {X : Ω → FuzzyConvexBody ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : IsContinuousFuzzyRandomVar X P)
    {A : FuzzyConvexBody ℝ} (hA : A ∈ supportMedianSet X P) :
    modifiedSimplicialDepth A X P = 1 / 2 := by
  rw [mem_supportMedianSet_iff] at hA
  rw [modifiedSimplicialDepth_eq_integral_continuous hX A]
  have hconst : (fun p : Metric.sphere (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦
      simplicialCdfIntegrand X P A p.1 p.2) = fun _ ↦ (1 / 2 : ℝ) := by
    ext p
    have hcdf := (mem_medianSet_iff_cdf_eq_half (hX.2 p.1 p.2) (A.supportFun p.1 p.2)).mp
      (hA p.1 p.2)
    dsimp only [simplicialCdfIntegrand]; rw [hcdf]; norm_num
  change ∫ p, simplicialCdfIntegrand X P A p.1 p.2 ∂rhoMeasure ℝ = 1 / 2
  rw [hconst, integral_const, smul_eq_mul, probReal_univ, one_mul]

/-- Every support median `A ∈ supportMedianSet X P` achieves `fuzzySimplicialDepth A X P = 1 / 2`
when `X` is a continuous fuzzy random variable on `ℝ`. -/
theorem fuzzySimplicialDepth_eq_half_of_mem_supportMedianSet {X : Ω → FuzzyConvexBody ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : IsContinuousFuzzyRandomVar X P)
    {A : FuzzyConvexBody ℝ} (hA : A ∈ supportMedianSet X P) :
    fuzzySimplicialDepth A X P = 1 / 2 := by
  rw [mem_supportMedianSet_iff] at hA
  rw [fuzzySimplicialDepth_eq_iInf_integral_continuous hX A]
  have hconst :
      (fun u : Metric.sphere (0 : ℝ) 1 ↦
        ∫ α : Set.Icc (0 : ℝ) 1, simplicialCdfIntegrand X P A u α
          ∂((volume : Measure ℝ).comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ))) =
      fun _ ↦ (1 / 2 : ℝ) := by
    ext u
    have hinner : (fun α : Set.Icc (0 : ℝ) 1 ↦ simplicialCdfIntegrand X P A u α) =
        fun _ ↦ (1 / 2 : ℝ) := by
      ext α
      have hcdf := (mem_medianSet_iff_cdf_eq_half (hX.2 u α) (A.supportFun u α)).mp (hA u α)
      dsimp only [simplicialCdfIntegrand]; rw [hcdf]; norm_num
    rw [hinner, integral_const, smul_eq_mul, probReal_univ, one_mul]
  have : Nonempty (Metric.sphere (0 : ℝ) 1) := ⟨⟨1, by simp⟩⟩
  change ⨅ u : Metric.sphere (0 : ℝ) 1,
    (∫ α : Set.Icc (0 : ℝ) 1, simplicialCdfIntegrand X P A u α
      ∂((volume : Measure ℝ).comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ))) = 1 / 2
  rw [hconst, ciInf_const]

end ContinuousSimplicialIntegrals

section SimplicialOneMedianTheorem

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma exists_mem_Ioo_of_ae_comap_Icc {Q : Set.Icc (0 : ℝ) 1 → Prop}
    (hae : ∀ᵐ α ∂((volume : Measure ℝ).comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)), Q α)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) :
    ∃ β : Set.Icc (0 : ℝ) 1, a < β.1 ∧ β.1 < b ∧ Q β := by
  let νIcc : Measure (Set.Icc (0 : ℝ) 1) := (volume : Measure ℝ).comap Subtype.val
  let S : Set (Set.Icc (0 : ℝ) 1) := {β | a < β.1 ∧ β.1 < b}
  have himg : Subtype.val '' S = Set.Ioo a b := by
    ext x
    simp only [Set.mem_image, S, Set.mem_ofPred_eq, Subtype.exists, Set.mem_Icc, Set.mem_Ioo]
    exact ⟨fun ⟨y, _, hy, heq⟩ ↦ heq ▸ hy,
      fun hx ↦ ⟨x, ⟨ha0.trans hx.1.le, hx.2.le.trans hb1⟩, hx, rfl⟩⟩
  have hpos : 0 < νIcc S := by
    rw [MeasurableEmbedding.subtype_coe measurableSet_Icc |>.comap_apply, himg, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  by_contra! hno
  have hsub : S ⊆ {β | ¬ Q β} := fun β hβ hQ ↦ hno β hβ.1 hβ.2 hQ
  have hzero : νIcc {β | ¬ Q β} = 0 := ae_iff.mp hae
  exact hpos.ne' (le_antisymm ((measure_mono hsub).trans hzero.le) bot_le)

private lemma half_le_measureReal_iInter_of_antitone {P : Measure Ω} [IsProbabilityMeasure P]
    {S : ℕ → Set Ω} (hS_meas : ∀ n, MeasurableSet (S n)) (hS_anti : Antitone S)
    (hS_half : ∀ n, 1 / 2 ≤ P.real (S n)) :
    1 / 2 ≤ P.real (⋂ n, S n) := by
  have ht := (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp
    (tendsto_measure_iInter_atTop (fun n ↦ (hS_meas n).nullMeasurableSet)
      hS_anti ⟨0, measure_ne_top P _⟩)
  exact ge_of_tendsto ht (Filter.Eventually.of_forall hS_half)

private lemma tendsto_Icc_of_abs_sub_lt {seq : ℕ → Set.Icc (0 : ℝ) 1} {α : Set.Icc (0 : ℝ) 1}
    (hbound : ∀ n, |(seq n).1 - α.1| < 1 / ((n + 1 : ℕ) : ℝ)) :
    Tendsto seq atTop (nhds α) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq]
  have h1 : 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
  have hlt := hbound n
  push_cast at hlt h1 hN
  linarith

private lemma half_le_measureReal_le_of_forall_add_one_div {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ : Measurable Z) (c : ℝ)
    (hstep : ∀ k : ℕ, 1 / 2 ≤ P.real {ω | Z ω ≤ c + 1 / ((k + 1 : ℕ) : ℝ)}) :
    1 / 2 ≤ P.real {ω | Z ω ≤ c} := by
  let T : ℕ → Set Ω := fun k ↦ {ω | Z ω ≤ c + 1 / ((k + 1 : ℕ) : ℝ)}
  have hT_inter : (⋂ k, T k) = {ω | Z ω ≤ c} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, T]
    refine ⟨fun h ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_, fun h k ↦ ?_⟩
    · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      have hk := h N
      push_cast at hk hN
      linarith
    · have hpos : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by positivity
      linarith
  rw [← hT_inter]
  exact half_le_measureReal_iInter_of_antitone
    (fun _ ↦ measurableSet_le hZ measurable_const)
    (fun k l hkl ω hω ↦ by
      simp only [T, Set.mem_ofPred_eq] at hω ⊢
      have h1 : 1 / ((l + 1 : ℕ) : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hkl)
      linarith)
    hstep

private lemma supportFun_mem_medianSet_of_ae_Icc {X : Ω → FuzzyConvexBody ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsFuzzyRandomVar X) (V : FuzzyConvexBody ℝ)
    (u : Metric.sphere (0 : ℝ) 1)
    (hae : ∀ᵐ α ∂((volume : Measure ℝ).comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)),
      V.supportFun u α ∈ medianSet P (fun ω ↦ (X ω).supportFun u α))
    (α : Set.Icc (0 : ℝ) 1) :
    V.supportFun u α ∈ medianSet P (fun ω ↦ (X ω).supportFun u α) := by
  rw [mem_medianSet_iff, isMedian_iff]
  rcases eq_or_lt_of_le α.2.1 with hα0 | hα_pos
  · have hα_eq : α = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext hα0.symm
    subst hα_eq
    let α₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
    let P_step : ℕ → Set.Icc (0 : ℝ) 1 → Prop := fun n γ ↦
      0 < γ.1 ∧ γ.1 < 1 / ((n + 1 : ℕ) : ℝ) ∧
        V.supportFun u γ ∈ medianSet P (fun ω ↦ (X ω).supportFun u γ)
    have h0 : ∃ γ, P_step 0 γ := by
      obtain ⟨γ, h1, h2, h3⟩ := exists_mem_Ioo_of_ae_comap_Icc hae le_rfl zero_lt_one le_rfl
      exact ⟨γ, h1, by simpa using h2, h3⟩
    have hsucc : ∀ n γ, P_step n γ → ∃ γ', P_step (n + 1) γ' ∧ γ' ≤ γ := by
      intro n γ hγ
      let b := min (1 / ((n + 2 : ℕ) : ℝ)) γ.1
      have hb0 : 0 < b := lt_min (by positivity) hγ.1
      have hb1 : b ≤ 1 := (min_le_left _ _).trans
        ((div_le_one (by positivity)).mpr (by exact_mod_cast Nat.succ_pos (n + 1)))
      obtain ⟨γ', h1, h2, h3⟩ := exists_mem_Ioo_of_ae_comap_Icc hae le_rfl hb0 hb1
      have h2' : γ'.1 < min (1 / ((n + 2 : ℕ) : ℝ)) γ.1 := h2
      exact ⟨γ', ⟨h1, lt_of_lt_of_le h2' (min_le_left _ _), h3⟩,
        Subtype.mk_le_mk.mpr (le_of_lt (lt_of_lt_of_le h2' (min_le_right _ _)))⟩
    let seqSub : ∀ n : ℕ, {γ : Set.Icc (0 : ℝ) 1 // P_step n γ} :=
      Nat.rec ⟨Classical.choose h0, Classical.choose_spec h0⟩
        (fun n prev ↦ ⟨Classical.choose (hsucc n prev.1 prev.2),
          (Classical.choose_spec (hsucc n prev.1 prev.2)).1⟩)
    let seq : ℕ → Set.Icc (0 : ℝ) 1 := fun n ↦ (seqSub n).1
    have hseq_anti : ∀ n, seq (n + 1) ≤ seq n := fun n ↦
      (Classical.choose_spec (hsucc n (seqSub n).1 (seqSub n).2)).2
    have hseq_med :
        ∀ n, V.supportFun u (seq n) ∈ medianSet P (fun ω ↦ (X ω).supportFun u (seq n)) :=
      fun n ↦ (seqSub n).2.2.2
    have hseq_lim : Tendsto seq atTop (nhds α₀) :=
      tendsto_Icc_of_abs_sub_lt fun n ↦ by
        rw [abs_of_nonneg (sub_nonneg.mpr (seq n).2.1)]
        simpa [α₀] using (seqSub n).2.2.1
    refine ⟨?_, ?_⟩
    · let S : ℕ → Set Ω := fun n ↦ {ω | (X ω).supportFun u (seq n) ≤ V.supportFun u α₀}
      have hS_inter : (⋂ n, S n) = {ω | (X ω).supportFun u α₀ ≤ V.supportFun u α₀} := by
        ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq, S]
        exact ⟨fun h ↦ le_of_tendsto ((X ω).tendsto_supportFun_seq_zero u hseq_lim)
          (Filter.Eventually.of_forall h),
          fun h n ↦ ((X ω).supportFun_antitone u (seq n).2.1).trans h⟩
      rw [← hS_inter]
      refine half_le_measureReal_iInter_of_antitone
        (fun n ↦ measurableSet_le (measurable_supportFun_at hX u (seq n)) measurable_const)
        (fun k l hkl ω hω ↦
          ((X ω).supportFun_antitone u (antitone_nat_of_succ_le hseq_anti hkl)).trans hω)
        fun n ↦ ?_
      have hm_n := hseq_med n
      rw [mem_medianSet_iff, isMedian_iff] at hm_n
      exact hm_n.1.trans
        (measureReal_mono fun ω hω ↦ hω.trans (V.supportFun_antitone u (seq n).2.1))
    · have hneg :
          {ω | V.supportFun u α₀ ≤ (X ω).supportFun u α₀} =
            {ω | -(X ω).supportFun u α₀ ≤ -V.supportFun u α₀} := by
        ext ω; simp
      rw [hneg]
      refine half_le_measureReal_le_of_forall_add_one_div
        (measurable_supportFun_at hX u α₀).neg (-V.supportFun u α₀) fun k ↦ ?_
      have hlimV := V.tendsto_supportFun_seq_zero u hseq_lim
      rw [Metric.tendsto_atTop] at hlimV
      obtain ⟨N, hN⟩ := hlimV (1 / ((k + 1 : ℕ) : ℝ)) (by positivity)
      have hdist := hN N le_rfl
      rw [Real.dist_eq] at hdist
      have hV_le : V.supportFun u α₀ - 1 / ((k + 1 : ℕ) : ℝ) ≤ V.supportFun u (seq N) := by
        dsimp only [α₀] at hdist ⊢; linarith [(abs_sub_le_iff.mp hdist.le).2]
      have hm_N := hseq_med N
      rw [mem_medianSet_iff, isMedian_iff] at hm_N
      refine hm_N.2.trans (measureReal_mono fun ω hω ↦ ?_)
      have hX_le := (X ω).supportFun_antitone u (show α₀ ≤ seq N from (seq N).2.1)
      change V.supportFun u (seq N) ≤ (X ω).supportFun u (seq N) at hω
      change -(X ω).supportFun u α₀ ≤ -V.supportFun u α₀ + 1 / ((k + 1 : ℕ) : ℝ)
      linarith
  · let P_step : ℕ → Set.Icc (0 : ℝ) 1 → Prop := fun n γ ↦
      α.1 - 1 / ((n + 1 : ℕ) : ℝ) < γ.1 ∧ γ < α ∧
        V.supportFun u γ ∈ medianSet P (fun ω ↦ (X ω).supportFun u γ)
    have h0 : ∃ γ, P_step 0 γ := by
      let a := max 0 (α.1 - 1 / ((0 + 1 : ℕ) : ℝ))
      have hab : a < α.1 := max_lt hα_pos (by push_cast; linarith)
      obtain ⟨γ, h1, h2, h3⟩ := exists_mem_Ioo_of_ae_comap_Icc hae (le_max_left _ _) hab α.2.2
      exact ⟨γ, lt_of_le_of_lt (le_max_right _ _) h1, Subtype.mk_lt_mk.mpr h2, h3⟩
    have hsucc : ∀ n γ, P_step n γ → ∃ γ', P_step (n + 1) γ' ∧ γ ≤ γ' := by
      intro n γ hγ
      let a := max (α.1 - 1 / ((n + 2 : ℕ) : ℝ)) γ.1
      have ha0 : 0 ≤ a := le_trans γ.2.1 (le_max_right _ _)
      have hab : a < α.1 :=
        max_lt (sub_lt_self _ (by positivity : (0 : ℝ) < 1 / ((n + 2 : ℕ) : ℝ))) hγ.2.1
      obtain ⟨γ', h1, h2, h3⟩ := exists_mem_Ioo_of_ae_comap_Icc hae ha0 hab α.2.2
      exact ⟨γ', ⟨lt_of_le_of_lt (le_max_left _ _) h1, Subtype.mk_lt_mk.mpr h2, h3⟩,
        Subtype.mk_le_mk.mpr (le_of_lt (lt_of_le_of_lt (le_max_right _ _) h1))⟩
    let seqSub : ∀ n : ℕ, {γ : Set.Icc (0 : ℝ) 1 // P_step n γ} :=
      Nat.rec ⟨Classical.choose h0, Classical.choose_spec h0⟩
        (fun n prev ↦ ⟨Classical.choose (hsucc n prev.1 prev.2),
          (Classical.choose_spec (hsucc n prev.1 prev.2)).1⟩)
    let seq : ℕ → Set.Icc (0 : ℝ) 1 := fun n ↦ (seqSub n).1
    have hseq_lt : ∀ n, seq n < α := fun n ↦ (seqSub n).2.2.1
    have hseq_mono : ∀ n, seq n ≤ seq (n + 1) := fun n ↦
      (Classical.choose_spec (hsucc n (seqSub n).1 (seqSub n).2)).2
    have hseq_med :
        ∀ n, V.supportFun u (seq n) ∈ medianSet P (fun ω ↦ (X ω).supportFun u (seq n)) :=
      fun n ↦ (seqSub n).2.2.2
    have hseq_lim : Tendsto seq atTop (nhds α) :=
      tendsto_Icc_of_abs_sub_lt fun n ↦ by
        rw [abs_of_nonpos (sub_nonpos.mpr (show (seq n).1 ≤ α.1 from (hseq_lt n).le)), neg_sub]
        linarith [(seqSub n).2.1]
    refine ⟨?_, ?_⟩
    · refine half_le_measureReal_le_of_forall_add_one_div
        (measurable_supportFun_at hX u α) (V.supportFun u α) fun k ↦ ?_
      have hlimV := V.tendsto_supportFun_seq_of_le u hα_pos (fun n ↦ (hseq_lt n).le) hseq_lim
      rw [Metric.tendsto_atTop] at hlimV
      obtain ⟨N, hN⟩ := hlimV (1 / ((k + 1 : ℕ) : ℝ)) (by positivity)
      have hdist := hN N le_rfl
      rw [Real.dist_eq] at hdist
      have hV_ge : V.supportFun u (seq N) ≤ V.supportFun u α + 1 / ((k + 1 : ℕ) : ℝ) := by
        linarith [(abs_sub_le_iff.mp hdist.le).1]
      have hm_N := hseq_med N
      rw [mem_medianSet_iff, isMedian_iff] at hm_N
      exact hm_N.1.trans (measureReal_mono fun ω hω ↦
        ((X ω).supportFun_antitone u (hseq_lt N).le).trans (hω.trans hV_ge))
    · let S : ℕ → Set Ω := fun n ↦ {ω | V.supportFun u α ≤ (X ω).supportFun u (seq n)}
      have hS_inter : (⋂ n, S n) = {ω | V.supportFun u α ≤ (X ω).supportFun u α} := by
        ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq, S]
        exact ⟨fun h ↦ ge_of_tendsto
          ((X ω).tendsto_supportFun_seq_of_le u hα_pos (fun n ↦ (hseq_lt n).le) hseq_lim)
          (Filter.Eventually.of_forall h),
          fun h n ↦ h.trans ((X ω).supportFun_antitone u (hseq_lt n).le)⟩
      rw [← hS_inter]
      refine half_le_measureReal_iInter_of_antitone
        (fun n ↦ measurableSet_le measurable_const (measurable_supportFun_at hX u (seq n)))
        (fun k l hkl ω hω ↦
          hω.trans ((X ω).supportFun_antitone u (monotone_nat_of_le_succ hseq_mono hkl)))
        fun n ↦ ?_
      have hm_n := hseq_med n
      rw [mem_medianSet_iff, isMedian_iff] at hm_n
      exact hm_n.2.trans (measureReal_mono fun ω hω ↦
        (V.supportFun_antitone u (hseq_lt n).le).trans hω)

private lemma ae_Icc_mem_medianSet_of_integral_eq_half {X : Ω → FuzzyConvexBody ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : IsContinuousFuzzyRandomVar X P)
    (V : FuzzyConvexBody ℝ) (u : Metric.sphere (0 : ℝ) 1)
    (hint_half :
      ∫ β : Set.Icc (0 : ℝ) 1, simplicialCdfIntegrand X P V u β
        ∂((volume : Measure ℝ).comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)) = 1 / 2) :
    ∀ᵐ β ∂((volume : Measure ℝ).comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)),
      V.supportFun u β ∈ medianSet P (fun ω ↦ (X ω).supportFun u β) := by
  let νIcc : Measure (Set.Icc (0 : ℝ) 1) := (volume : Measure ℝ).comap Subtype.val
  let g_u : Set.Icc (0 : ℝ) 1 → ℝ := fun β ↦ 1 / 2 - simplicialCdfIntegrand X P V u β
  have hgu_zero : ∫ β, g_u β ∂νIcc = 0 := by
    have hsub := integral_sub (integrable_const (1 / 2 : ℝ)) (integrable_integrand_Icc hX V u)
    have hc : ∫ _ : Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) ∂νIcc = 1 / 2 := by
      rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
    change ∫ β, ((1 / 2 : ℝ) - simplicialCdfIntegrand X P V u β) ∂νIcc = 0
    rw [hsub, hc, hint_half, sub_self]
  have hae_α : ∀ᵐ β ∂νIcc, g_u β = 0 :=
    (integral_eq_zero_iff_of_nonneg
      (fun β ↦ half_sub_two_mul_mul_one_sub_nonneg _)
      ((integrable_const (1 / 2 : ℝ)).sub (integrable_integrand_Icc hX V u))).mp hgu_zero
  filter_upwards [hae_α] with β hβ
  rw [mem_medianSet_iff_cdf_eq_half (hX.2 u β)]
  exact (half_sub_two_mul_mul_one_sub_eq_zero_iff _).mp hβ

/-- **Theorem 4.9** (modified simplicial depth part): for every
continuous fuzzy random variable $\mathcal{X} \in C^0[\mathcal{F}_c(\mathbb{R})]$, the support
median set coincides with the depth median set for modified simplicial depth $D_{mS}$. -/
theorem supportMedianSet_eq_depthMedianSet_modifiedSimplicialDepth
    {X : Ω → FuzzyConvexBody ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsContinuousFuzzyRandomVar X P) :
    supportMedianSet X P = depthMedianSet modifiedSimplicialDepth X P := by
  ext V
  rw [mem_depthMedianSet_iff]
  constructor
  · intro hV U
    rw [modifiedSimplicialDepth_eq_half_of_mem_supportMedianSet hX hV]
    exact modifiedSimplicialDepth_le_half_of_isContinuous hX U
  · intro hmax
    let A₀ := grzegorzewskiMedian X P hX.1
    have hA₀ : A₀ ∈ supportMedianSet X P := grzegorzewskiMedian_mem_supportMedianSet X P hX.1
    have hhalf_le : 1 / 2 ≤ modifiedSimplicialDepth V X P := by
      rw [← modifiedSimplicialDepth_eq_half_of_mem_supportMedianSet hX hA₀]
      exact hmax A₀
    have hV_eq : modifiedSimplicialDepth V X P = 1 / 2 :=
      le_antisymm (modifiedSimplicialDepth_le_half_of_isContinuous hX V) hhalf_le
    let g : Metric.sphere (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → ℝ :=
      fun p ↦ 1 / 2 - simplicialCdfIntegrand X P V p.1 p.2
    have hg_zero : ∫ p, g p ∂rhoMeasure ℝ = 0 := by
      have hsub := integral_sub (integrable_const (1 / 2 : ℝ)) (integrable_integrand_prod hX V)
      have hc : ∫ _ : Metric.sphere (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) ∂rhoMeasure ℝ =
          1 / 2 := by
        rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
      have hV_int : ∫ p, simplicialCdfIntegrand X P V p.1 p.2 ∂rhoMeasure ℝ = 1 / 2 := by
        simpa [simplicialCdfIntegrand, modifiedSimplicialDepth_eq_integral_continuous hX V]
          using hV_eq
      change ∫ p, ((1 / 2 : ℝ) - simplicialCdfIntegrand X P V p.1 p.2) ∂rhoMeasure ℝ = 0
      rw [hsub, hc, hV_int, sub_self]
    let μS : Measure (Metric.sphere (0 : ℝ) 1) := TauCeti.Probability.uniformSphereMeasure ℝ
    let νIcc : Measure (Set.Icc (0 : ℝ) 1) := (volume : Measure ℝ).comap Subtype.val
    have hg_prod_int : Integrable g (μS.prod νIcc) := by
      have h : Integrable g (rhoMeasure ℝ) :=
        (integrable_const (1 / 2 : ℝ)).sub (integrable_integrand_prod hX V)
      rwa [← rhoMeasure_def]
    have hiter_zero : ∫ u, (∫ α, g (u, α) ∂νIcc) ∂μS = 0 := by
      rw [← integral_prod g hg_prod_int, ← rhoMeasure_def]
      exact hg_zero
    have hae_u : ∀ᵐ u ∂μS, ∫ α, g (u, α) ∂νIcc = 0 :=
      (integral_eq_zero_iff_of_nonneg
        (fun u ↦ integral_nonneg fun α ↦ half_sub_two_mul_mul_one_sub_nonneg _)
        hg_prod_int.integral_prod_left).mp hiter_zero
    rw [mem_supportMedianSet_iff]
    intro u α
    have hu_pos : μS {u} ≠ 0 := by
      rw [TauCeti.Probability.uniformSphereMeasure_singleton_of_finrank_eq_one
        (Module.finrank_self ℝ) u]
      norm_num
    have hu_zero : ∫ β, g (u, β) ∂νIcc = 0 := by
      by_contra hne
      have hsub : ({u} : Set (Metric.sphere (0 : ℝ) 1)) ⊆
          {w : Metric.sphere (0 : ℝ) 1 | ¬ ∫ β, g (w, β) ∂νIcc = 0} := by
        rintro w rfl; exact hne
      exact hu_pos
        (le_antisymm ((measure_mono hsub).trans (ae_iff.mp hae_u).le) bot_le)
    have hIu_eq : ∫ β : Set.Icc (0 : ℝ) 1, simplicialCdfIntegrand X P V u β ∂νIcc = 1 / 2 := by
      have hsub := integral_sub (integrable_const (1 / 2 : ℝ)) (integrable_integrand_Icc hX V u)
      have hc : ∫ _ : Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) ∂νIcc = 1 / 2 := by
        rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
      change ∫ β, ((1 / 2 : ℝ) - simplicialCdfIntegrand X P V u β) ∂νIcc = 0 at hu_zero
      rw [hsub, hc] at hu_zero
      linarith
    exact supportFun_mem_medianSet_of_ae_Icc hX.1 V u
      (ae_Icc_mem_medianSet_of_integral_eq_half hX V u hIu_eq) α

/-- **Theorem 4.9** (fuzzy simplicial depth part): for every
continuous fuzzy random variable $\mathcal{X} \in C^0[\mathcal{F}_c(\mathbb{R})]$, the support
median set coincides with the depth median set for fuzzy simplicial depth $D_{FS}$. -/
theorem supportMedianSet_eq_depthMedianSet_fuzzySimplicialDepth
    {X : Ω → FuzzyConvexBody ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsContinuousFuzzyRandomVar X P) :
    supportMedianSet X P = depthMedianSet fuzzySimplicialDepth X P := by
  ext V
  rw [mem_depthMedianSet_iff]
  constructor
  · intro hV U
    rw [fuzzySimplicialDepth_eq_half_of_mem_supportMedianSet hX hV]
    exact fuzzySimplicialDepth_le_half_of_isContinuous hX U
  · intro hmax
    let A₀ := grzegorzewskiMedian X P hX.1
    have hA₀ : A₀ ∈ supportMedianSet X P := grzegorzewskiMedian_mem_supportMedianSet X P hX.1
    have hhalf_le : 1 / 2 ≤ fuzzySimplicialDepth V X P := by
      rw [← fuzzySimplicialDepth_eq_half_of_mem_supportMedianSet hX hA₀]
      exact hmax A₀
    have hV_eq : fuzzySimplicialDepth V X P = 1 / 2 :=
      le_antisymm (fuzzySimplicialDepth_le_half_of_isContinuous hX V) hhalf_le
    have hbdd : BddBelow (Set.range fun u : Metric.sphere (0 : ℝ) 1 ↦
        ∫ β : Set.Icc (0 : ℝ) 1, simplicialCdfIntegrand X P V u β
          ∂((volume : Measure ℝ).comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ))) :=
      ⟨0, by rintro _ ⟨u, rfl⟩; exact integral_Icc_integrand_nonneg V u⟩
    rw [mem_supportMedianSet_iff]
    intro u α
    have hIu_ge :
        1 / 2 ≤ ∫ β : Set.Icc (0 : ℝ) 1, simplicialCdfIntegrand X P V u β
          ∂((volume : Measure ℝ).comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)) := by
      have hiInf := fuzzySimplicialDepth_eq_iInf_integral_continuous hX V
      rw [hV_eq] at hiInf
      exact hiInf.le.trans (ciInf_le hbdd u)
    exact supportFun_mem_medianSet_of_ae_Icc hX.1 V u
      (ae_Icc_mem_medianSet_of_integral_eq_half hX V u
        (le_antisymm (integral_Icc_integrand_le_half hX V u) hIu_ge)) α

/-- **Sharp repair of Theorem 4.9**: for a continuous fuzzy random
variable $\mathcal{X} \in C^0[\mathcal{F}_c(\mathbb{R})]$ whose marginal support functions have
unique univariate medians (`lowerMedian = upperMedian`), the support median set and both
simplicial depth median sets coincide with the singleton
`{sinovaMedian X P hX.1} = {grzegorzewskiMedian X P hX.1}`. -/
theorem simplicial_medians_eq_singleton_of_unique_median
    {X : Ω → FuzzyConvexBody ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsContinuousFuzzyRandomVar X P)
    (huniq : ∀ (u : Metric.sphere (0 : ℝ) 1) (α : Set.Icc (0 : ℝ) 1),
      lowerMedian P (fun ω ↦ (X ω).supportFun u α) =
        upperMedian P (fun ω ↦ (X ω).supportFun u α)) :
    supportMedianSet X P = depthMedianSet modifiedSimplicialDepth X P ∧
      depthMedianSet modifiedSimplicialDepth X P = depthMedianSet fuzzySimplicialDepth X P ∧
      depthMedianSet fuzzySimplicialDepth X P = {sinovaMedian X P hX.1} ∧
      ({sinovaMedian X P hX.1} : Set (FuzzyConvexBody ℝ)) = {grzegorzewskiMedian X P hX.1} := by
  have hmS := supportMedianSet_eq_depthMedianSet_modifiedSimplicialDepth hX
  have hFS := supportMedianSet_eq_depthMedianSet_fuzzySimplicialDepth hX
  have hsing : supportMedianSet X P = {sinovaMedian X P hX.1} := by
    ext A; simp only [Set.mem_singleton_iff]
    refine ⟨fun hA ↦ ?_, fun hA ↦ hA ▸ sinovaMedian_mem_supportMedianSet X P hX.1⟩
    rw [FuzzyConvexBody.eq_iff_supportFun_eq_sphere]; intro u α
    have hA_mem := (mem_supportMedianSet_iff.mp hA) u α
    have hSi_mem := (mem_supportMedianSet_iff.mp (sinovaMedian_mem_supportMedianSet X P hX.1)) u α
    rw [medianSet_eq_Icc (measurable_supportFun_at hX.1 u α), Set.mem_Icc, huniq u α]
      at hA_mem hSi_mem
    exact (le_antisymm hA_mem.2 hA_mem.1).trans (le_antisymm hSi_mem.2 hSi_mem.1).symm
  exact ⟨hmS, hmS.symm.trans hFS, hFS.symm.trans hsing,
    congrArg singleton (sinovaMedian_eq_grzegorzewskiMedian_of_unique_median X P hX.1 huniq)⟩

/-- Corollary of `simplicial_medians_eq_singleton_of_unique_median` when every marginal CDF
`cdf (P.map (fun ω ↦ (X ω).supportFun u α))` is strictly increasing. -/
theorem simplicial_medians_eq_singleton_of_strictMono_cdf
    {X : Ω → FuzzyConvexBody ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsContinuousFuzzyRandomVar X P)
    (hstrict : ∀ (u : Metric.sphere (0 : ℝ) 1) (α : Set.Icc (0 : ℝ) 1),
      StrictMono (_root_.ProbabilityTheory.cdf (P.map (fun ω ↦ (X ω).supportFun u α)))) :
    supportMedianSet X P = depthMedianSet modifiedSimplicialDepth X P ∧
      depthMedianSet modifiedSimplicialDepth X P = depthMedianSet fuzzySimplicialDepth X P ∧
      depthMedianSet fuzzySimplicialDepth X P = {sinovaMedian X P hX.1} ∧
      ({sinovaMedian X P hX.1} : Set (FuzzyConvexBody ℝ)) = {grzegorzewskiMedian X P hX.1} := by
  refine simplicial_medians_eq_singleton_of_unique_median hX fun u α ↦ ?_
  have hm := measurable_supportFun_at hX.1 u α
  have hlo := (mem_medianSet_iff_cdf_eq_half (hX.2 u α) _).mp (lowerMedian_mem_medianSet hm)
  have hhi := (mem_medianSet_iff_cdf_eq_half (hX.2 u α) _).mp (upperMedian_mem_medianSet hm)
  exact (hstrict u α).injective (hlo.trans hhi.symm)

end SimplicialOneMedianTheorem
end Papers.arxiv_2310_13478
