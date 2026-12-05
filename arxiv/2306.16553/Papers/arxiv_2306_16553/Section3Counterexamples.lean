module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Delia Coculescu, Médéric Motte, Huyên Pham,
   "Opinion dynamics in communities with major influencers and implicit social influence via
   mean-field approximation", arXiv:2306.16553, https://arxiv.org/abs/2306.16553. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.16553/README.md.
-/

public import Papers.arxiv_2306_16553.EmpiricalConcentration

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Canonical-Model Counterexamples for Section 3 Error and Concentration Bounds

This module constructs genuine canonical-model counterexamples on `CanonicalSpace` and
`canonicalMeasure` under standard Lean axioms, simultaneously satisfying all standing Section 2--4
hypotheses (`IsIIDFeaturesIndepInfluencers`, `IsAsyncBernoulliClocks`, `IsCommonUniformSample`,
`IsIndepUniformSample`, and `IsLinearMeanFieldSetup`), for the two Section 3 multi-community
constant discrepancies in `arXiv:2306.16553v1`:

1. **Theorem 3.1 ($K = 3, N = 3, M = 1, T = 0$)**: under uniform three-community membership and
   initial opinion `1`, the exact local errors at $T = 0$ equal $8 / 9 > \sqrt{3} / (2 \sqrt{1})$
   for both common and independent $M$-samples and $16 / 27 > \sqrt{3} / (2 \sqrt{3}) = 1 / 2$
   for the McKean--Vlasov approximation.
2. **Line 777 ($K = 2, N = 2, M_0 = 1, \varepsilon = 9 / 10$)**: under uniform two-community
   membership, $c = 0$, $c^0 \equiv 1$, and uniform `[0, 1]` thresholds,
   $\mathbb{P}(\|\boldsymbol{\Phi}^2 - \boldsymbol{\phi}\| > 9 / 10) \ge 1 / 2 >
   2 \cdot 2 e^{-2 \cdot 2 (9 / 10)^2}$.

## Main declarations

* `Papers.«arxiv-2306.16553».threeClassFeatureMeasure`,
  `Papers.«arxiv-2306.16553».constOneInfluencerMeasure`,
  `Papers.«arxiv-2306.16553».threeClassCanonicalMeasure_realizes_all`,
  `Papers.«arxiv-2306.16553».isLinearMeanFieldSetup_threeClass`: canonical $K = 3$ realization.
* `Papers.«arxiv-2306.16553».localError_commonSample_counterexample_eq`,
  `Papers.«arxiv-2306.16553».localError_commonSample_counterexample_gt`,
  `Papers.«arxiv-2306.16553».localError_indepSample_counterexample_eq`,
  `Papers.«arxiv-2306.16553».localError_indepSample_counterexample_gt`,
  `Papers.«arxiv-2306.16553».localError_mkv_counterexample_eq`,
  `Papers.«arxiv-2306.16553».localError_mkv_counterexample_gt`: exact values and strict
  exceedance over the unadjusted $1 / 2$ factor in Theorem 3.1.
* `Papers.«arxiv-2306.16553».twoClassLinearFeatureMeasure`,
  `Papers.«arxiv-2306.16553».twoClassLinearCanonicalMeasure_realizes_all`,
  `Papers.«arxiv-2306.16553».isLinearMeanFieldSetup_twoClassLinear`,
  `Papers.«arxiv-2306.16553».empiricalInfluenceSupNorm_dkw_counterexample_ge`,
  `Papers.«arxiv-2306.16553».empiricalInfluenceSupNorm_dkw_counterexample_gt`: canonical $K = 2$
  linear mean-field counterexample to the unadjusted $2 K e^{-2 N \varepsilon^2}$ tail bound.

## Source correspondence

* Section 3 (`\label{sec-Estimate}`, lines 718--728, 773--778) and Appendix A.1
  (`\label{proof:theo-loc}`, lines 1903, 1909, 1928, 1935).

## Formalization notes

* On lines 721 and 725 (Appendix A.1 lines 1903, 1909, 1928, 1935) of `arXiv:2306.16553v1`, the
  factor $1 / 2$ in Theorem 3.1 fails for $K = 3, N = 3, M = 1$ at $T = 0$, where the exact local
  errors equal $8 / 9 > \sqrt{3} / 2$ ($M$-samples) and $16 / 27 > 1 / 2$ (McKean--Vlasov).
* On line 777 of `arXiv:2306.16553v1`, the unrescaled tail inequality
  $\mathbb{P}(\|\boldsymbol{\Phi}^N - \boldsymbol{\phi}\| > \varepsilon) <
  2 K e^{-2 N \varepsilon^2}$ fails on the two-community linear canonical model
  (`N = 2, K = 2, M₀ = 1`) at $\varepsilon = 9 / 10$, where the exceedance probability is at
  least $1 / 2 > 4 e^{-81 / 25}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_16553

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

/-! ### Shared uniform-class feature law helpers and constant-one influencer law -/

section FeatureLawHelpers

/-- Deterministic influencer trajectory law `Measure.dirac (fun _ _ ↦ 1)` in which the single
major influencer holds opinion `1` at every period. -/
def constOneInfluencerMeasure : Measure (ℕ → Fin 1 → Fin 2) :=
  Measure.dirac (fun _ _ ↦ 1)

lemma constOneInfluencerMeasure_def :
    constOneInfluencerMeasure = Measure.dirac (fun _ _ ↦ (1 : Fin 2)) := by rfl

instance isProbabilityMeasure_constOneInfluencerMeasure :
    IsProbabilityMeasure constOneInfluencerMeasure :=
  Measure.dirac.isProbabilityMeasure

private lemma isProbabilityMeasure_uniformOn_univ (K : ℕ) [NeZero K] :
    IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin K))) :=
  isProbabilityMeasure_uniformOn Set.finite_univ ⟨0, Set.mem_univ 0⟩

private lemma uniformOn_univ_singleton {K : ℕ} [NeZero K] (k : Fin K) :
    (uniformOn (Set.univ : Set (Fin K))) {k} = ENNReal.ofReal (K : ℝ)⁻¹ := by
  have hKpos : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  rw [show (Set.univ : Set (Fin K)) = ((Finset.univ : Finset (Fin K)) : Set (Fin K)) by simp,
    show ({k} : Set (Fin K)) = (({k} : Finset (Fin K)) : Set (Fin K)) by simp,
    uniformOn_apply_finset, show (Finset.univ : Finset (Fin K)) ∩ {k} = {k} by ext; simp]
  simp only [Finset.card_singleton, Nat.cast_one, Finset.card_univ, Fintype.card_fin, one_div]
  rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hKpos), ENNReal.ofReal_natCast]

private lemma uniformOn_univ_real_singleton {K : ℕ} [NeZero K] (k : Fin K) :
    (uniformOn (Set.univ : Set (Fin K))).real {k} = (K : ℝ)⁻¹ := by
  rw [measureReal_def, uniformOn_univ_singleton k, ENNReal.toReal_ofReal (by positivity)]

private def uniformClassFeatureMeasure (K : ℕ) (ξ : Fin 2) (w₀ : ℝ) :
    Measure (AgentFeatures K 1) :=
  ((uniformOn (Set.univ : Set (Fin K))).prod
    (TauCeti.Probability.uniformMeasure 0 1)).map
    (fun q : Fin K × ℝ ↦ ⟨ξ, q.1, fun _ ↦ w₀, q.2⟩)

private lemma isProbabilityMeasure_uniformClassFeatureMeasure (K : ℕ) [NeZero K]
    (ξ : Fin 2) (w₀ : ℝ) :
    IsProbabilityMeasure (uniformClassFeatureMeasure K ξ w₀) := by
  have _ := isProbabilityMeasure_uniformOn_univ K
  have hm : Measurable (fun q : Fin K × ℝ ↦ (⟨ξ, q.1, fun _ ↦ w₀, q.2⟩ : AgentFeatures K 1)) :=
    AgentFeatures.measurable_mk measurable_const measurable_fst measurable_const measurable_snd
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

private lemma hasLaw_community_of_hasLaw_uniformClass {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K : ℕ} [NeZero K] {ξ : Fin 2} {w₀ : ℝ} {f : Ω → AgentFeatures K 1}
    (hf_meas : Measurable f) (hf : HasLaw f (uniformClassFeatureMeasure K ξ w₀) P) :
    HasLaw (fun ω ↦ (f ω).community) (uniformOn (Set.univ : Set (Fin K))) P := by
  have _ := isProbabilityMeasure_uniformOn_univ K
  have hm : Measurable (fun q : Fin K × ℝ ↦ (⟨ξ, q.1, fun _ ↦ w₀, q.2⟩ : AgentFeatures K 1)) :=
    AgentFeatures.measurable_mk measurable_const measurable_fst measurable_const measurable_snd
  refine ⟨(AgentFeatures.measurable_community.comp hf_meas).aemeasurable, ?_⟩
  change P.map (AgentFeatures.community ∘ f) = _
  rw [← Measure.map_map AgentFeatures.measurable_community hf_meas, hf.map_eq,
    uniformClassFeatureMeasure, Measure.map_map AgentFeatures.measurable_community hm]
  exact measurePreserving_fst.map_eq

private lemma isLinearMeanFieldSetup_of_hasLaw_uniformClass {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ} [NeZero K] {ξ : Fin 2}
    {w₀ : ℝ} (hw₀_pos : 0 < w₀) (c : Matrix (Fin K) (Fin K) ℝ)
    (hc_nn : ∀ k l, 0 ≤ c k l) (hrow : ∀ k, (∑ l, c k l) + w₀ ≤ 1)
    {f₀ : Ω → AgentFeatures K 1} (hf₀_meas : Measurable f₀)
    (hlaw : HasLaw f₀ (uniformClassFeatureMeasure K ξ w₀) P) :
    IsLinearMeanFieldSetup P c (Matrix.of fun _ _ ↦ w₀) f₀ := by
  have _ := isProbabilityMeasure_uniformOn_univ K
  let μprod := (uniformOn (Set.univ : Set (Fin K))).prod (TauCeti.Probability.uniformMeasure 0 1)
  let mkF : Fin K × ℝ → AgentFeatures K 1 := fun q ↦ ⟨ξ, q.1, fun _ ↦ w₀, q.2⟩
  have hmk : Measurable mkF :=
    AgentFeatures.measurable_mk measurable_const measurable_fst measurable_const measurable_snd
  refine ⟨hf₀_meas, hc_nn, fun _ _ ↦ hw₀_pos.le, fun _ ↦ ⟨0, hw₀_pos.ne'⟩,
    fun k ↦ by simpa using hrow k, ?_, ?_, ?_⟩
  · let Sbad : Set (AgentFeatures K 1) := {a | ¬ ∀ m : Fin 1, a.influencerWeight m = w₀}
    have hSbad : MeasurableSet Sbad := by
      rw [show Sbad = (⋂ m : Fin 1, {a : AgentFeatures K 1 | a.influencerWeight m = w₀})ᶜ by
        ext; simp [Sbad]]
      exact (MeasurableSet.iInter fun m ↦
        measurableSet_eq_fun (AgentFeatures.measurable_influencerWeight_apply m)
          measurable_const).compl
    have hnull : (uniformClassFeatureMeasure K ξ w₀) Sbad = 0 := by
      dsimp only [uniformClassFeatureMeasure]
      rw [Measure.map_apply hmk hSbad]
      simp [Sbad, mkF]
    have hp : P (f₀ ⁻¹' Sbad) = 0 := by
      rw [← Measure.map_apply hf₀_meas hSbad, hlaw.map_eq, hnull]
    rw [ae_iff]; simpa [Sbad] using hp
  · refine ⟨(AgentFeatures.measurable_threshold.comp hf₀_meas).aemeasurable, ?_⟩
    change P.map (AgentFeatures.threshold ∘ f₀) = _
    rw [← Measure.map_map AgentFeatures.measurable_threshold hf₀_meas, hlaw.map_eq,
      uniformClassFeatureMeasure, Measure.map_map AgentFeatures.measurable_threshold hmk]
    exact measurePreserving_snd.map_eq
  · have hind_prod : IndepFun (Prod.snd : Fin K × ℝ → ℝ) (Prod.fst : Fin K × ℝ → Fin K) μprod :=
      (indepFun_prod measurable_id measurable_id).symm
    refine (indepFun_iff_map_prod_eq_prod_map_map
      (AgentFeatures.measurable_threshold.comp hf₀_meas).aemeasurable
      (AgentFeatures.measurable_community.comp hf₀_meas).aemeasurable).mpr ?_
    let pairF : AgentFeatures K 1 → ℝ × Fin K := fun a ↦ (a.threshold, a.community)
    have hpairF : Measurable pairF :=
      AgentFeatures.measurable_threshold.prodMk AgentFeatures.measurable_community
    change P.map (pairF ∘ f₀) =
      (P.map (AgentFeatures.threshold ∘ f₀)).prod (P.map (AgentFeatures.community ∘ f₀))
    rw [← Measure.map_map hpairF hf₀_meas,
      ← Measure.map_map AgentFeatures.measurable_threshold hf₀_meas,
      ← Measure.map_map AgentFeatures.measurable_community hf₀_meas, hlaw.map_eq,
      uniformClassFeatureMeasure, Measure.map_map hpairF hmk,
      Measure.map_map AgentFeatures.measurable_threshold hmk,
      Measure.map_map AgentFeatures.measurable_community hmk]
    exact hind_prod.map_prod_eq_prod_map_map measurable_snd.aemeasurable
      measurable_fst.aemeasurable

private lemma ae_initOpinion_of_hasLaw_uniformClass {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K : ℕ} {ξ : Fin 2} {w₀ : ℝ} {f : Ω → AgentFeatures K 1}
    (hf_meas : Measurable f) (hlaw : HasLaw f (uniformClassFeatureMeasure K ξ w₀) P) :
    ∀ᵐ ω ∂P, (f ω).initOpinion = ξ := by
  have hmk : Measurable (fun q : Fin K × ℝ ↦ (⟨ξ, q.1, fun _ ↦ w₀, q.2⟩ : AgentFeatures K 1)) :=
    AgentFeatures.measurable_mk measurable_const measurable_fst measurable_const measurable_snd
  have hm : MeasurableSet {a : AgentFeatures K 1 | a.initOpinion ≠ ξ} :=
    (measurableSet_eq_fun AgentFeatures.measurable_initOpinion measurable_const).compl
  rw [ae_iff]
  change P (f ⁻¹' {a | a.initOpinion ≠ ξ}) = 0
  rw [← Measure.map_apply hf_meas hm, hlaw.map_eq, uniformClassFeatureMeasure,
    Measure.map_apply hmk hm]
  simp

end FeatureLawHelpers

/-! ### Part 1: Theorem 3.1 ($K = 3, N = 3, M = 1, T = 0$) counterexamples -/

section Theorem31Counterexamples

/-- Single-agent feature law on `AgentFeatures 3 1` with initial opinion `1`, uniform community
membership on `Fin 3`, influencer weight `1 / 2`, and `Uniform[0, 1]` threshold. -/
def threeClassFeatureMeasure : Measure (AgentFeatures 3 1) :=
  uniformClassFeatureMeasure 3 1 (1 / 2)

lemma threeClassFeatureMeasure_def :
    threeClassFeatureMeasure =
      ((uniformOn (Set.univ : Set (Fin 3))).prod
        (TauCeti.Probability.uniformMeasure 0 1)).map
        (fun q : Fin 3 × ℝ ↦ ⟨1, q.1, fun _ ↦ 1 / 2, q.2⟩) := by rfl

instance isProbabilityMeasure_threeClassFeatureMeasure :
    IsProbabilityMeasure threeClassFeatureMeasure :=
  isProbabilityMeasure_uniformClassFeatureMeasure 3 1 (1 / 2)

/-- Joint realization of all Section 2--3 standing assumptions on `CanonicalSpace 3 3 1` for
`threeClassFeatureMeasure` and `constOneInfluencerMeasure` with `h = 1` and `M = 1`. -/
theorem threeClassCanonicalMeasure_realizes_all :
    IsCanonicalModelRealization (N := 3) threeClassFeatureMeasure constOneInfluencerMeasure 1 1 :=
  canonicalMeasure_realizes_all threeClassFeatureMeasure constOneInfluencerMeasure 1
    zero_lt_one le_rfl (by omega)

/-- `threeClassFeatureMeasure` also satisfies `IsLinearMeanFieldSetup` for any nonnegative
`3 × 3` peer matrix `c` with row sums at most `1 / 2` (in particular `c = 0`). -/
theorem isLinearMeanFieldSetup_threeClass (c : Matrix (Fin 3) (Fin 3) ℝ)
    (hc_nn : ∀ k l, 0 ≤ c k l) (hrow : ∀ k, ∑ l, c k l ≤ 1 / 2) :
    IsLinearMeanFieldSetup
      (canonicalMeasure (N := 3) threeClassFeatureMeasure constOneInfluencerMeasure 1 1)
      c (Matrix.of fun _ _ ↦ 1 / 2) (canonicalFeatures 0) := by
  have _ := isProbabilityMeasure_canonicalMeasure (N := 3) (M := 1) threeClassFeatureMeasure
    constOneInfluencerMeasure 1 (by omega)
  exact isLinearMeanFieldSetup_of_hasLaw_uniformClass (by norm_num : (0 : ℝ) < 1 / 2) c hc_nn
    (fun k ↦ by linarith [hrow k]) (measurable_canonicalFeatures 0)
    (hasLaw_canonicalFeatures (M := 1) threeClassFeatureMeasure constOneInfluencerMeasure 1
      (by omega) 0)

private def classTriple (ω : CanonicalSpace 3 3 1) : Fin 3 × Fin 3 × Fin 3 :=
  ((canonicalFeatures 0 ω).community, (canonicalFeatures 1 ω).community,
    (canonicalFeatures 2 ω).community)

private lemma measurable_classTriple : Measurable classTriple :=
  (AgentFeatures.measurable_community.comp (measurable_canonicalFeatures 0)).prodMk
    ((AgentFeatures.measurable_community.comp (measurable_canonicalFeatures 1)).prodMk
      (AgentFeatures.measurable_community.comp (measurable_canonicalFeatures 2)))

private lemma map_classTriple_real_singleton (q : Fin 3 × Fin 3 × Fin 3) :
    let P3 := canonicalMeasure (N := 3) threeClassFeatureMeasure constOneInfluencerMeasure 1 1
    (P3.map classTriple).real {q} = 1 / 27 := by
  intro P3
  have _ : IsProbabilityMeasure P3 := isProbabilityMeasure_canonicalMeasure (N := 3) (M := 1)
    threeClassFeatureMeasure constOneInfluencerMeasure 1 (by omega)
  have hreal := (isCanonicalModelRealization_def (N := 3) threeClassFeatureMeasure
    constOneInfluencerMeasure 1 1).mp threeClassCanonicalMeasure_realizes_all
  have hiid := (isIIDFeaturesIndepInfluencers_def P3 canonicalFeatures canonicalInfluencers).mp
    hreal.1
  let κ : Fin 3 → CanonicalSpace 3 3 1 → Fin 3 := fun i ω ↦ (canonicalFeatures i ω).community
  have hκ_indep : iIndepFun κ P3 :=
    hiid.2.2.1.comp _ fun _ ↦ AgentFeatures.measurable_community
  have hκ_prob (i : Fin 3) (k : Fin 3) : P3 (κ i ⁻¹' {k}) = ENNReal.ofReal (3 : ℝ)⁻¹ := by
    have hlaw := hasLaw_community_of_hasLaw_uniformClass (measurable_canonicalFeatures i)
      (hreal.2.2.2.2.1 i)
    change P3 ((AgentFeatures.community ∘ canonicalFeatures i) ⁻¹' {k}) = _
    rw [← Measure.map_apply (AgentFeatures.measurable_community.comp
      (measurable_canonicalFeatures i)) (measurableSet_singleton k)]
    change (P3.map (fun ω ↦ (canonicalFeatures i ω).community)) {k} = _
    rw [hlaw.map_eq, uniformOn_univ_singleton k]
    norm_num
  let v : Fin 3 → Fin 3 := ![q.1, q.2.1, q.2.2]
  have hpre : classTriple ⁻¹' {q} = ⋂ i ∈ (Finset.univ : Finset (Fin 3)), κ i ⁻¹' {v i} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, classTriple, Prod.ext_iff,
      Set.mem_iInter, Finset.mem_univ, forall_const]
    constructor
    · rintro ⟨h0, h1, h2⟩ i
      fin_cases i <;> simp [v, κ, h0, h1, h2]
    · intro h
      exact ⟨h 0, h 1, h 2⟩
  rw [map_measureReal_apply measurable_classTriple (measurableSet_singleton q), measureReal_def,
    hpre, hκ_indep.measure_inter_preimage_eq_mul _ fun _ _ ↦ measurableSet_singleton _,
    Fin.prod_univ_three, hκ_prob 0, hκ_prob 1, hκ_prob 2,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.toReal_ofReal (by norm_num)]
  norm_num

private lemma integral_classTriple_eq (G : Fin 3 × Fin 3 × Fin 3 → ℝ) :
    let P3 := canonicalMeasure (N := 3) threeClassFeatureMeasure constOneInfluencerMeasure 1 1
    ∫ ω, G (classTriple ω) ∂P3 =
      (1 / 27 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3, ∑ d : Fin 3, G (a, b, d) := by
  intro P3
  have _ : IsProbabilityMeasure P3 := isProbabilityMeasure_canonicalMeasure (N := 3) (M := 1)
    threeClassFeatureMeasure constOneInfluencerMeasure 1 (by omega)
  have _ : IsProbabilityMeasure (P3.map classTriple) :=
    (Measure.isProbabilityMeasure_map_iff measurable_classTriple.aemeasurable).mpr inferInstance
  rw [← integral_map measurable_classTriple.aemeasurable
    (Measurable.of_discrete (f := G)).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  have hsing (q : Fin 3 × Fin 3 × Fin 3) : (P3.map classTriple).real {q} = 1 / 27 :=
    map_classTriple_real_singleton q
  simp_rw [hsing, smul_eq_mul, ← Finset.mul_sum, Fintype.sum_prod_type]

private def tripleAt (q : Fin 3 × Fin 3 × Fin 3) : Fin 3 → Fin 3 :=
  ![q.1, q.2.1, q.2.2]

private lemma sample_localError_zero_threeClass_eq {S : CanonicalSpace 3 3 1 → Finset (Fin 3)}
    (hSm : Measurable S)
    (hSlaw : HasLaw S
      (uniformOn ((Finset.univ : Finset (Fin 3)).powersetCard 1 : Set (Finset (Fin 3))))
      (canonicalMeasure (N := 3) threeClassFeatureMeasure constOneInfluencerMeasure 1 1))
    (hSind : IndepFun S (fun ω i ↦ canonicalFeatures i ω)
      (canonicalMeasure (N := 3) threeClassFeatureMeasure constOneInfluencerMeasure 1 1))
    {X : Fin 3 → CanonicalSpace 3 3 1 → Fin 2}
    (hX : ∀ i ω, X i ω = (canonicalFeatures i ω).initOpinion) :
    let P3 := canonicalMeasure (N := 3) threeClassFeatureMeasure constOneInfluencerMeasure 1 1
    ∫ ω, (∑ k : Fin 3,
        |sampleCommunityOpinion 1 (fun i ω' ↦ (canonicalFeatures i ω').community) X (S ω) ω k -
          empiricalCommunityOpinion (fun i ω' ↦ (canonicalFeatures i ω').community) X ω k|) ∂P3 =
      8 / 9 := by
  intro P3
  have _ : IsProbabilityMeasure P3 := isProbabilityMeasure_canonicalMeasure (N := 3) (M := 1)
    threeClassFeatureMeasure constOneInfluencerMeasure 1 (by omega)
  have hreal := (isCanonicalModelRealization_def (N := 3) threeClassFeatureMeasure
    constOneInfluencerMeasure 1 1).mp threeClassCanonicalMeasure_realizes_all
  have hae_init : ∀ᵐ ω ∂P3, ∀ i : Fin 3, (canonicalFeatures i ω).initOpinion = 1 :=
    ae_all_iff.mpr fun i ↦ ae_initOpinion_of_hasLaw_uniformClass
      (measurable_canonicalFeatures i) (hreal.2.2.2.2.1 i)
  let F : Finset (Fin 3) × (Fin 3 × Fin 3 × Fin 3) → ℝ := fun sq ↦
    ∑ k : Fin 3,
      |(∑ i ∈ sq.1, if tripleAt sq.2 i = k then (1 : ℝ) else 0) -
        (3 : ℝ)⁻¹ * ∑ i : Fin 3, if tripleAt sq.2 i = k then (1 : ℝ) else 0|
  have hae_eq : (fun ω ↦ ∑ k : Fin 3,
      |sampleCommunityOpinion 1 (fun i ω' ↦ (canonicalFeatures i ω').community) X (S ω) ω k -
        empiricalCommunityOpinion (fun i ω' ↦ (canonicalFeatures i ω').community) X ω k|) =ᵐ[P3]
      fun ω ↦ F (S ω, classTriple ω) := by
    filter_upwards [hae_init] with ω hω
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have htr (i : Fin 3) : tripleAt (classTriple ω) i = (canonicalFeatures i ω).community := by
      fin_cases i <;> rfl
    simp only [sampleCommunityOpinion_def, empiricalCommunityOpinion_def, Nat.cast_one, inv_one,
      one_mul, Nat.cast_ofNat, hX, hω, opinionVal_one, htr]
  rw [integral_congr_ae hae_eq]
  have hind_tr : IndepFun S classTriple P3 := by
    let projTriple : (Fin 3 → AgentFeatures 3 1) → Fin 3 × Fin 3 × Fin 3 :=
      fun f ↦ ((f 0).community, (f 1).community, (f 2).community)
    have hproj_m : Measurable projTriple := by
      refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
      · exact AgentFeatures.measurable_community.comp (measurable_pi_apply 0)
      · exact AgentFeatures.measurable_community.comp (measurable_pi_apply 1)
      · exact AgentFeatures.measurable_community.comp (measurable_pi_apply 2)
    exact hSind.comp measurable_id hproj_m
  let unif1 := uniformOn ((Finset.univ : Finset (Fin 3)).powersetCard 1 : Set (Finset (Fin 3)))
  have _ : IsProbabilityMeasure unif1 := isProbabilityMeasure_uniformOn (Finset.finite_toSet _)
    (Finset.coe_nonempty.mpr (powersetCard_nonempty (by omega)))
  have _ : IsProbabilityMeasure (P3.map classTriple) :=
    (Measure.isProbabilityMeasure_map_iff measurable_classTriple.aemeasurable).mpr inferInstance
  change ∫ ω, F (S ω, classTriple ω) ∂P3 = 8 / 9
  rw [← integral_map (hSm.prodMk measurable_classTriple).aemeasurable
      (Measurable.of_discrete (f := F)).aestronglyMeasurable,
    hind_tr.map_prod_eq_prod_map_map hSm.aemeasurable measurable_classTriple.aemeasurable,
    hSlaw.map_eq, integral_prod _ Integrable.of_finite]
  have hinner (A : Finset (Fin 3)) :
      ∫ q, F (A, q) ∂(P3.map classTriple) =
        (1 / 27 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3, ∑ d : Fin 3, F (A, (a, b, d)) := by
    rw [integral_map measurable_classTriple.aemeasurable
      (Measurable.of_discrete (f := fun q ↦ F (A, q))).aestronglyMeasurable]
    exact integral_classTriple_eq (fun q ↦ F (A, q))
  simp_rw [hinner]
  rw [integral_uniformOn_finset (powersetCard_nonempty (by omega)), Finset.powersetCard_one,
    Finset.card_map, Finset.card_fin, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, F, tripleAt, Fin.sum_univ_three]
  norm_num

/-- Exact value `8 / 9` of the common $M$-sample local error at `T = 0` for
`K = 3, N = 3, M = 1`. -/
theorem localError_commonSample_counterexample_eq (c : Matrix (Fin 3) (Fin 3) ℝ) :
    let P3 := canonicalMeasure (N := 3) threeClassFeatureMeasure constOneInfluencerMeasure 1 1
    localError P3 canonicalFeatures
      (commonSampleOpinion 1 c canonicalFeatures canonicalInfluencers canonicalClocks
        canonicalCommonSample)
      (commonSampleApprox 1 c canonicalFeatures canonicalInfluencers canonicalClocks
        canonicalCommonSample) 0 = 8 / 9 := by
  intro P3
  have hreal := (isCanonicalModelRealization_def (N := 3) threeClassFeatureMeasure
    constOneInfluencerMeasure 1 1).mp threeClassCanonicalMeasure_realizes_all
  have hsamp := (isCommonUniformSample_def P3 1 canonicalFeatures canonicalInfluencers
    canonicalClocks canonicalCommonSample).mp hreal.2.2.1
  rw [localError_of_const_agent _ _ _ _ 0 fun _ ↦ rfl]
  simp_rw [commonSampleApprox_def]
  exact sample_localError_zero_threeClass_eq (hsamp.2.2.1 0) (hsamp.2.2.2.2.1 0)
    (hsamp.2.2.2.2.2.comp (measurable_pi_apply 0) measurable_fst) fun _ _ ↦ rfl

/-- Canonical $K = 3$ counterexample refuting the unadjusted $\sqrt{K} / (2 \sqrt{M})$ bound in
Theorem 3.1 (line 721) for the common $M$-sample approximation. -/
theorem localError_commonSample_counterexample_gt (c : Matrix (Fin 3) (Fin 3) ℝ) :
    let P3 := canonicalMeasure (N := 3) threeClassFeatureMeasure constOneInfluencerMeasure 1 1
    Real.sqrt 3 / (2 * Real.sqrt 1) <
      localError P3 canonicalFeatures
        (commonSampleOpinion 1 c canonicalFeatures canonicalInfluencers canonicalClocks
          canonicalCommonSample)
        (commonSampleApprox 1 c canonicalFeatures canonicalInfluencers canonicalClocks
          canonicalCommonSample) 0 := by
  intro P3
  rw [localError_commonSample_counterexample_eq c, Real.sqrt_one, mul_one]
  have hsq : Real.sqrt 3 < 16 / 9 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- Exact value `8 / 9` of the independent $M$-sample local error at `T = 0` for
`K = 3, N = 3, M = 1`. -/
theorem localError_indepSample_counterexample_eq (c : Matrix (Fin 3) (Fin 3) ℝ) :
    let P3 := canonicalMeasure (N := 3) threeClassFeatureMeasure constOneInfluencerMeasure 1 1
    localError P3 canonicalFeatures
      (indepSampleOpinion 1 c canonicalFeatures canonicalInfluencers canonicalClocks
        canonicalIndepSample)
      (indepSampleApprox 1 c canonicalFeatures canonicalInfluencers canonicalClocks
        canonicalIndepSample) 0 = 8 / 9 := by
  intro P3
  have hreal := (isCanonicalModelRealization_def (N := 3) threeClassFeatureMeasure
    constOneInfluencerMeasure 1 1).mp threeClassCanonicalMeasure_realizes_all
  have hsamp := (isIndepUniformSample_def P3 1 canonicalFeatures canonicalInfluencers
    canonicalClocks canonicalIndepSample).mp hreal.2.2.2.1
  rw [localError_def]
  refine Finset.sup'_eq_of_forall _ _ fun n _ ↦ ?_
  simp_rw [indepSampleApprox_def]
  exact sample_localError_zero_threeClass_eq (hsamp.2.2.1 0 n) (hsamp.2.2.2.2.1 0 n)
    (hsamp.2.2.2.2.2.comp (measurable_pi_apply (0, n)) measurable_fst) fun _ _ ↦ rfl

/-- Canonical $K = 3$ counterexample refuting the unadjusted $\sqrt{K} / (2 \sqrt{M})$ bound in
Theorem 3.1 (line 721) for the independent $M$-sample approximation. -/
theorem localError_indepSample_counterexample_gt (c : Matrix (Fin 3) (Fin 3) ℝ) :
    let P3 := canonicalMeasure (N := 3) threeClassFeatureMeasure constOneInfluencerMeasure 1 1
    Real.sqrt 3 / (2 * Real.sqrt 1) <
      localError P3 canonicalFeatures
        (indepSampleOpinion 1 c canonicalFeatures canonicalInfluencers canonicalClocks
          canonicalIndepSample)
        (indepSampleApprox 1 c canonicalFeatures canonicalInfluencers canonicalClocks
          canonicalIndepSample) 0 := by
  intro P3
  rw [localError_indepSample_counterexample_eq c, Real.sqrt_one, mul_one]
  have hsq : Real.sqrt 3 < 16 / 9 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- Exact value `16 / 27` of the McKean--Vlasov local error at `T = 0` for `K = 3, N = 3`. -/
theorem localError_mkv_counterexample_eq (c : Matrix (Fin 3) (Fin 3) ℝ) :
    let P3 := canonicalMeasure (N := 3) threeClassFeatureMeasure constOneInfluencerMeasure 1 1
    localError P3 canonicalFeatures
      (mkvOpinion P3 c canonicalFeatures canonicalInfluencers canonicalClocks)
      (mkvApprox P3 c canonicalFeatures canonicalInfluencers canonicalClocks) 0 = 16 / 27 := by
  intro P3
  have _ : IsProbabilityMeasure P3 := isProbabilityMeasure_canonicalMeasure (N := 3) (M := 1)
    threeClassFeatureMeasure constOneInfluencerMeasure 1 (by omega)
  have hreal := (isCanonicalModelRealization_def (N := 3) threeClassFeatureMeasure
    constOneInfluencerMeasure 1 1).mp threeClassCanonicalMeasure_realizes_all
  have hae_init : ∀ᵐ ω ∂P3, ∀ i : Fin 3, (canonicalFeatures i ω).initOpinion = 1 :=
    ae_all_iff.mpr fun i ↦ ae_initOpinion_of_hasLaw_uniformClass
      (measurable_canonicalFeatures i) (hreal.2.2.2.2.1 i)
  have hprob_k (k : Fin 3) :
      P3.real {ω | (canonicalFeatures 0 ω).initOpinion = 1 ∧
        (canonicalFeatures 0 ω).community = k} = 1 / 3 := by
    have hae_set : ({ω : CanonicalSpace 3 3 1 |
          (canonicalFeatures 0 ω).initOpinion = 1 ∧ (canonicalFeatures 0 ω).community = k}) =ᵐ[P3]
        {ω | (canonicalFeatures 0 ω).community = k} := by
      filter_upwards [ae_initOpinion_of_hasLaw_uniformClass (measurable_canonicalFeatures 0)
        (hreal.2.2.2.2.1 0)] with ω hω
      simp [hω]
    have hlaw := hasLaw_community_of_hasLaw_uniformClass (measurable_canonicalFeatures 0)
      (hreal.2.2.2.2.1 0)
    rw [measureReal_congr hae_set, hlaw.measureReal_eq (measurableSet_singleton k),
      show {x : Fin 3 | x = k} = {k} by ext; simp, uniformOn_univ_real_singleton k]
    norm_num
  rw [localError_of_const_agent _ _ _ _ 0 fun _ ↦ rfl]
  simp_rw [mkvApprox_apply]
  let G : Fin 3 × Fin 3 × Fin 3 → ℝ := fun q ↦
    ∑ k : Fin 3,
      |(1 / 3 : ℝ) - (3 : ℝ)⁻¹ * ∑ i : Fin 3, if tripleAt q i = k then (1 : ℝ) else 0|
  have hae_eq : (fun ω ↦ ∑ k : Fin 3,
      |mkvPublicOpinion P3 c canonicalFeatures canonicalInfluencers canonicalClocks 0 ω k -
        empiricalCommunityOpinion (fun i ω' ↦ (canonicalFeatures i ω').community)
          (mkvOpinion P3 c canonicalFeatures canonicalInfluencers canonicalClocks 0) ω k|) =ᵐ[P3]
      fun ω ↦ G (classTriple ω) := by
    filter_upwards [mkvPublicOpinion_zero_ae_eq c hreal.1 hreal.2.1, hae_init] with ω hmkv hinit
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have htr (i : Fin 3) : tripleAt (classTriple ω) i = (canonicalFeatures i ω).community := by
      fin_cases i <;> rfl
    simp only [hmkv k, hprob_k k, empiricalCommunityOpinion_def, mkvOpinion_zero, hinit,
      opinionVal_one, Nat.cast_ofNat, htr]
  rw [integral_congr_ae hae_eq, integral_classTriple_eq G]
  simp only [G, tripleAt, Fin.sum_univ_three]
  norm_num

/-- Canonical $K = 3$ counterexample refuting the unadjusted $\sqrt{K} / (2 \sqrt{N})$ bound in
Theorem 3.1 (line 725) for the McKean--Vlasov approximation. -/
theorem localError_mkv_counterexample_gt (c : Matrix (Fin 3) (Fin 3) ℝ) :
    let P3 := canonicalMeasure (N := 3) threeClassFeatureMeasure constOneInfluencerMeasure 1 1
    Real.sqrt 3 / (2 * Real.sqrt 3) <
      localError P3 canonicalFeatures
        (mkvOpinion P3 c canonicalFeatures canonicalInfluencers canonicalClocks)
        (mkvApprox P3 c canonicalFeatures canonicalInfluencers canonicalClocks) 0 := by
  intro P3
  rw [localError_mkv_counterexample_eq c]
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hhalf : Real.sqrt 3 / (2 * Real.sqrt 3) = 1 / 2 := by field_simp [hs3]
  rw [hhalf]; norm_num

end Theorem31Counterexamples

/-! ### Part 2: Line 777 ($K = 2, N = 2, M_0 = 1$) counterexample to $2 K e^{-2 N \varepsilon^2}$ -/

section Line777Counterexample

/-- Single-agent feature law on `AgentFeatures 2 1` for the two-community linear counterexample:
initial opinion `0`, uniform community membership on `Fin 2`, influencer weight `1`, and
`Uniform[0, 1]` threshold. -/
def twoClassLinearFeatureMeasure : Measure (AgentFeatures 2 1) :=
  uniformClassFeatureMeasure 2 0 1

lemma twoClassLinearFeatureMeasure_def :
    twoClassLinearFeatureMeasure =
      ((uniformOn (Set.univ : Set (Fin 2))).prod
        (TauCeti.Probability.uniformMeasure 0 1)).map
        (fun q : Fin 2 × ℝ ↦ ⟨0, q.1, fun _ ↦ 1, q.2⟩) := by rfl

instance isProbabilityMeasure_twoClassLinearFeatureMeasure :
    IsProbabilityMeasure twoClassLinearFeatureMeasure :=
  isProbabilityMeasure_uniformClassFeatureMeasure 2 0 1

/-- Joint realization of all Section 2--3 standing assumptions on `CanonicalSpace 2 2 1` for
`twoClassLinearFeatureMeasure` and `constOneInfluencerMeasure` with `h = 1` and `M = 1`. -/
theorem twoClassLinearCanonicalMeasure_realizes_all :
    IsCanonicalModelRealization (N := 2)
      twoClassLinearFeatureMeasure constOneInfluencerMeasure 1 1 :=
  canonicalMeasure_realizes_all twoClassLinearFeatureMeasure constOneInfluencerMeasure 1
    zero_lt_one le_rfl (by omega)

/-- `twoClassLinearFeatureMeasure` satisfies `IsLinearMeanFieldSetup` with `c = 0` and
`c0 = 1`. -/
theorem isLinearMeanFieldSetup_twoClassLinear :
    IsLinearMeanFieldSetup
      (canonicalMeasure (N := 2) twoClassLinearFeatureMeasure constOneInfluencerMeasure 1 1)
      0 (Matrix.of fun _ _ ↦ 1) (canonicalFeatures 0) := by
  have _ := isProbabilityMeasure_canonicalMeasure (N := 2) (M := 1) twoClassLinearFeatureMeasure
    constOneInfluencerMeasure 1 (by omega)
  exact isLinearMeanFieldSetup_of_hasLaw_uniformClass one_pos 0 (fun _ _ ↦ le_rfl)
    (fun _ ↦ by simp) (measurable_canonicalFeatures 0)
    (hasLaw_canonicalFeatures (M := 1) twoClassLinearFeatureMeasure constOneInfluencerMeasure 1
      (by omega) 0)

/-- On the two-community linear canonical model (`N = 2, K = 2, M₀ = 1`),
$\mathbb{P}(\|\boldsymbol{\Phi}^2 - \boldsymbol{\phi}\| > 9 / 10) \ge 1 / 2$. -/
theorem empiricalInfluenceSupNorm_dkw_counterexample_ge :
    let P2 := canonicalMeasure (N := 2)
      twoClassLinearFeatureMeasure constOneInfluencerMeasure 1 1
    (1 / 2 : ℝ) ≤
      P2.real {ω | (9 / 10 : ℝ) < empiricalInfluenceSupNorm P2 0 canonicalFeatures ω} := by
  intro P2
  have _ : IsProbabilityMeasure P2 := isProbabilityMeasure_canonicalMeasure (N := 2) (M := 1)
    twoClassLinearFeatureMeasure constOneInfluencerMeasure 1 (by omega)
  have hreal := (isCanonicalModelRealization_def (N := 2) twoClassLinearFeatureMeasure
    constOneInfluencerMeasure 1 1).mp twoClassLinearCanonicalMeasure_realizes_all
  have hiid := (isIIDFeaturesIndepInfluencers_def P2 canonicalFeatures canonicalInfluencers).mp
    hreal.1
  have hlin := isLinearMeanFieldSetup_twoClassLinear
  have hprob_k (i : Fin 2) (k : Fin 2) :
      P2.real {ω | (canonicalFeatures i ω).community = k} = 1 / 2 := by
    have hlaw := hasLaw_community_of_hasLaw_uniformClass (measurable_canonicalFeatures i)
      (hreal.2.2.2.2.1 i)
    rw [hlaw.measureReal_eq (measurableSet_singleton k),
      show {x : Fin 2 | x = k} = {k} by ext; simp, uniformOn_univ_real_singleton k]
    norm_num
  have hmean (k : Fin 2) :
      meanInfluence P2 0 (canonicalFeatures 0) 0 (fun _ ↦ 1) k = 1 / 2 := by
    rw [meanInfluence_eq_linear hlin (zero_mem_communitySimplex 2) (fun _ ↦ 1)]
    have hp0 := hprob_k 0 k
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, linearPeerMatrix_apply, Matrix.zero_apply,
      mul_zero, Pi.zero_apply, Finset.sum_const_zero, zero_add, Fin.sum_univ_one,
      linearInfluencerMatrix_apply, Matrix.of_apply, mul_one, opinionVal_one]
    exact hp0
  have hae_s (i : Fin 2) : ∀ᵐ ω ∂P2, (canonicalFeatures i ω).threshold < 1 := by
    have hlaw_s : HasLaw (fun ω ↦ (canonicalFeatures i ω).threshold)
        (TauCeti.Probability.uniformMeasure 0 1) P2 := by
      have hid := hiid.2.2.2.1 i 0
      refine ⟨(AgentFeatures.measurable_threshold.comp (measurable_canonicalFeatures i)
        ).aemeasurable, ?_⟩
      change P2.map (AgentFeatures.threshold ∘ canonicalFeatures i) = _
      rw [← Measure.map_map AgentFeatures.measurable_threshold (measurable_canonicalFeatures i),
        hid.map_eq, Measure.map_map AgentFeatures.measurable_threshold
          (measurable_canonicalFeatures 0)]
      exact hlin.hasLaw_threshold.map_eq
    rw [ae_iff, show {ω : CanonicalSpace 2 2 1 | ¬ (canonicalFeatures i ω).threshold < 1} =
        ((AgentFeatures.threshold ∘ canonicalFeatures i) ⁻¹' Set.Iio 1)ᶜ by ext; simp]
    rw [prob_compl_eq_one_sub (measurableSet_Iio.preimage
      (AgentFeatures.measurable_threshold.comp (measurable_canonicalFeatures i))),
      ← Measure.map_apply (AgentFeatures.measurable_threshold.comp
        (measurable_canonicalFeatures i)) measurableSet_Iio]
    change 1 - (P2.map (fun ω ↦ (canonicalFeatures i ω).threshold)) (Set.Iio 1) = 0
    rw [hlaw_s.map_eq, TauCeti.Probability.uniformMeasure_Iio zero_lt_one le_rfl]
    simp
  have hae_w (i : Fin 2) : ∀ᵐ ω ∂P2, (canonicalFeatures i ω).influencerWeight 0 = 1 := by
    have hmk : Measurable (fun q : Fin 2 × ℝ ↦ (⟨0, q.1, fun _ ↦ 1, q.2⟩ : AgentFeatures 2 1)) :=
      AgentFeatures.measurable_mk measurable_const measurable_fst measurable_const measurable_snd
    have hm : MeasurableSet {a : AgentFeatures 2 1 | a.influencerWeight 0 ≠ 1} :=
      (measurableSet_eq_fun (AgentFeatures.measurable_influencerWeight_apply 0)
        measurable_const).compl
    rw [ae_iff]
    change P2 (canonicalFeatures i ⁻¹' {a | a.influencerWeight 0 ≠ 1}) = 0
    rw [← Measure.map_apply (measurable_canonicalFeatures i) hm, (hreal.2.2.2.2.1 i).map_eq,
      twoClassLinearFeatureMeasure, uniformClassFeatureMeasure, Measure.map_apply hmk hm]
    simp
  let SameClass : Set (CanonicalSpace 2 2 1) :=
    {ω | (canonicalFeatures 0 ω).community = (canonicalFeatures 1 ω).community}
  let Good : Set (CanonicalSpace 2 2 1) :=
    {ω | (canonicalFeatures 0 ω).threshold < 1 ∧ (canonicalFeatures 1 ω).threshold < 1 ∧
      (canonicalFeatures 0 ω).influencerWeight 0 = 1 ∧
      (canonicalFeatures 1 ω).influencerWeight 0 = 1}
  have hae_good : ∀ᵐ ω ∂P2, ω ∈ Good := by
    filter_upwards [hae_s 0, hae_s 1, hae_w 0, hae_w 1] with ω hs0 hs1 hw0 hw1
    exact ⟨hs0, hs1, hw0, hw1⟩
  have hprob_same : P2.real SameClass = 1 / 2 := by
    have hind01 : IndepFun (fun ω ↦ (canonicalFeatures 0 ω).community)
        (fun ω ↦ (canonicalFeatures 1 ω).community) P2 :=
      (hiid.2.2.1.indepFun (by decide : (0 : Fin 2) ≠ 1)).comp
        AgentFeatures.measurable_community AgentFeatures.measurable_community
    have hpair (k : Fin 2) :
        P2.real ({ω | (canonicalFeatures 0 ω).community = k} ∩
          {ω | (canonicalFeatures 1 ω).community = k}) = 1 / 4 := by
      have hm := hind01.measure_inter_preimage_eq_mul {k} {k}
        (measurableSet_singleton k) (measurableSet_singleton k)
      change P2.real (((fun ω ↦ (canonicalFeatures 0 ω).community) ⁻¹' {k}) ∩
        ((fun ω ↦ (canonicalFeatures 1 ω).community) ⁻¹' {k})) = 1 / 4
      rw [measureReal_def, hm, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
      change P2.real {ω | (canonicalFeatures 0 ω).community = k} *
        P2.real {ω | (canonicalFeatures 1 ω).community = k} = 1 / 4
      rw [hprob_k 0 k, hprob_k 1 k]; norm_num
    have hunion : SameClass =
        ({ω | (canonicalFeatures 0 ω).community = 0} ∩
          {ω | (canonicalFeatures 1 ω).community = 0}) ∪
        ({ω | (canonicalFeatures 0 ω).community = 1} ∩
          {ω | (canonicalFeatures 1 ω).community = 1}) := by
      ext ω; simp only [SameClass, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
      rcases h0 : (canonicalFeatures 0 ω).community with ⟨_ | _, _⟩ <;>
        rcases h1 : (canonicalFeatures 1 ω).community with ⟨_ | _, _⟩ <;> omega
    have hdisj : Disjoint
        ({ω : CanonicalSpace 2 2 1 | (canonicalFeatures 0 ω).community = 0} ∩
          {ω | (canonicalFeatures 1 ω).community = 0})
        ({ω | (canonicalFeatures 0 ω).community = 1} ∩
          {ω | (canonicalFeatures 1 ω).community = 1}) := by
      rw [Set.disjoint_left]; rintro ω ⟨h0, _⟩ ⟨h1, _⟩; exact Fin.zero_ne_one (h0.symm.trans h1)
    have hm1 : MeasurableSet
        ({ω : CanonicalSpace 2 2 1 | (canonicalFeatures 0 ω).community = 1} ∩
          {ω | (canonicalFeatures 1 ω).community = 1}) :=
      (measurableSet_eq_fun (AgentFeatures.measurable_community.comp
        (measurable_canonicalFeatures 0)) measurable_const).inter
        (measurableSet_eq_fun (AgentFeatures.measurable_community.comp
          (measurable_canonicalFeatures 1)) measurable_const)
    rw [hunion, measureReal_union hdisj hm1 (measure_ne_top P2 _) (measure_ne_top P2 _),
      hpair 0, hpair 1]
    norm_num
  have hae_inter : (SameClass ∩ Good : Set (CanonicalSpace 2 2 1)) =ᵐ[P2] SameClass := by
    filter_upwards [hae_good] with ω hg
    simp [hg]
  have hsub : SameClass ∩ Good ⊆
      {ω | (9 / 10 : ℝ) < empiricalInfluenceSupNorm P2 0 canonicalFeatures ω} := by
    rintro ω ⟨hsame, hs0, hs1, hw0, hw1⟩
    have hscore (i : Fin 2) :
        opinionScore 0 (canonicalFeatures i ω) 0 (fun _ ↦ 1) >
          (canonicalFeatures i ω).threshold := by
      rw [opinionScore_def]; simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
        zero_add, Fin.sum_univ_one, opinionVal_one, mul_one, gt_iff_lt]
      fin_cases i <;> [simpa [hw0] using hs0; simpa [hw1] using hs1]
    have hl1 : ∑ k : Fin 2,
        |empiricalInfluence 0 canonicalFeatures 0 (fun _ ↦ 1) ω k -
          meanInfluence P2 0 (canonicalFeatures 0) 0 (fun _ ↦ 1) k| = 1 := by
      rw [Fin.sum_univ_two, hmean 0, hmean 1]
      simp only [empiricalInfluence_def, Fin.sum_univ_two, hscore 0, hscore 1, true_and,
        Nat.cast_ofNat]
      rcases h0 : (canonicalFeatures 0 ω).community with ⟨_ | n, hlt⟩
      · have h0' : (canonicalFeatures 0 ω).community = 0 := Fin.ext (by simp [h0])
        have h1' : (canonicalFeatures 1 ω).community = 0 := hsame.symm.trans h0'
        simp [h1']; norm_num
      · have hn0 : n = 0 := by omega
        have h0' : (canonicalFeatures 0 ω).community = 1 := Fin.ext (by simp [h0, hn0])
        have h1' : (canonicalFeatures 1 ω).community = 1 := hsame.symm.trans h0'
        simp [h1', hn0]; norm_num
    have hle := le_empiricalInfluenceSupNorm P2 0 canonicalFeatures
      (measurable_canonicalFeatures 0) (zero_mem_communitySimplex 2) (fun _ ↦ 1) ω
    rw [hl1] at hle
    exact Set.mem_ofPred_eq.mpr (by linarith)
  calc (1 / 2 : ℝ) = P2.real SameClass := hprob_same.symm
    _ = P2.real (SameClass ∩ Good) := (measureReal_congr hae_inter).symm
    _ ≤ P2.real {ω | (9 / 10 : ℝ) < empiricalInfluenceSupNorm P2 0 canonicalFeatures ω} :=
          measureReal_mono hsub (measure_ne_top P2 _)

/-- Strict refutation of the unadjusted $2 K e^{-2 N \varepsilon^2}$ inequality (Section 3,
line 777) on the two-community linear canonical model (`N = 2, K = 2, M₀ = 1`) at
$\varepsilon = 9 / 10$. -/
theorem empiricalInfluenceSupNorm_dkw_counterexample_gt :
    let P2 := canonicalMeasure (N := 2)
      twoClassLinearFeatureMeasure constOneInfluencerMeasure 1 1
    2 * (2 : ℝ) * Real.exp (-2 * (2 : ℝ) * (9 / 10 : ℝ) ^ 2) <
      P2.real {ω | (9 / 10 : ℝ) < empiricalInfluenceSupNorm P2 0 canonicalFeatures ω} := by
  intro P2
  have hexp_gt : (8 : ℝ) < Real.exp (81 / 25) := by
    have h1 : (52 / 25 : ℝ) < Real.exp (27 / 25) := by
      have h := Real.add_one_lt_exp (by norm_num : (27 / 25 : ℝ) ≠ 0)
      linarith
    have h3 : ((52 / 25 : ℝ) ^ 3) < (Real.exp (27 / 25)) ^ 3 :=
      pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul, show ((3 : ℕ) : ℝ) * (27 / 25) = 81 / 25 by norm_num] at h3
    linarith [show (8 : ℝ) < (52 / 25 : ℝ) ^ 3 by norm_num]
  have hexp_lt : 2 * (2 : ℝ) * Real.exp (-2 * (2 : ℝ) * (9 / 10 : ℝ) ^ 2) < 1 / 2 := by
    rw [show -2 * (2 : ℝ) * (9 / 10 : ℝ) ^ 2 = -(81 / 25 : ℝ) by norm_num, Real.exp_neg]
    have hinv : (Real.exp (81 / 25))⁻¹ < (8 : ℝ)⁻¹ :=
      (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr hexp_gt
    linarith
  exact hexp_lt.trans_le empiricalInfluenceSupNorm_dkw_counterexample_ge

end Line777Counterexample

end Papers.arxiv_2306_16553
