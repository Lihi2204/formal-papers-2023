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

public import Papers.arxiv_2306_16553.InfluenceMetrics
public import TauCeti.Probability.Distributions.Uniform.Basic

import TauCeti.Probability.Independence.InfinitePi

/-!
# Echo-Chamber and Fads Examples and Canonical Product-Space Realization

This module formalizes the concrete feature and influencer probability laws for Example 2.1
(echo-chambers) and Example 2.2 (cyclical fads with early and late adopters), together with a
unified product probability space simultaneously realizing all standing independence and sampling
assumptions of `arXiv:2306.16553v1`.

## Main declarations

* `Papers.«arxiv-2306.16553».echoChamberMatrix`,
  `Papers.«arxiv-2306.16553».echoChamberFeatureMeasure`,
  `Papers.«arxiv-2306.16553».echoChamberInfluencerMeasure`: inter-class matrix and probability
  laws for Example 2.1 (`\label{ex:eco-chambers}`).
* `Papers.«arxiv-2306.16553».fadsMatrix`,
  `Papers.«arxiv-2306.16553».fadsFeatureMeasure`,
  `Papers.«arxiv-2306.16553».fadsInfluencerMeasure`: inter-class matrix and probability laws for
  Example 2.2 (`\label{ex:cycles}`).
* `Papers.«arxiv-2306.16553».CanonicalSpace`, `Papers.«arxiv-2306.16553».canonicalMeasure`,
  `Papers.«arxiv-2306.16553».IsCanonicalModelRealization`,
  `Papers.«arxiv-2306.16553».canonicalMeasure_realizes_all`: unified product probability space
  realizing i.i.d. features, exogenous influencers, asynchronous Bernoulli clocks, common
  $M$-samples, and independent $M$-samples.

## Source correspondence

* Section 2 (`\label{sec-Model}`, lines 499--534): Example 2.1 (`\label{ex:eco-chambers}`)
  and Example 2.2 (`\label{ex:cycles}`), together with joint intended-domain inhabitation of
  Assumption 2.1 and Subsections 2.2--2.3.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_16553

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

/-! ### Examples 2.1 and 2.2 and canonical product-space realization -/

section ExamplesAndCanonicalSpace

/-- Inter-class influence matrix `diag(1/2, 1)` for the echo-chamber model. -/
def echoChamberMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun k l ↦ match k, l with
    | 0, 0 => 1 / 2
    | 1, 1 => 1
    | _, _ => 0

@[simp, grind =] lemma echoChamberMatrix_zero_zero : echoChamberMatrix 0 0 = 1 / 2 := rfl
@[simp, grind =] lemma echoChamberMatrix_zero_one : echoChamberMatrix 0 1 = 0 := rfl
@[simp, grind =] lemma echoChamberMatrix_one_zero : echoChamberMatrix 1 0 = 0 := rfl
@[simp, grind =] lemma echoChamberMatrix_one_one : echoChamberMatrix 1 1 = 1 := rfl

/-- Single-agent feature law for the echo-chamber model with initial `Bernoulli(ε)` opinion,
class-1 probability `p₁`, negative `Bernoulli(ν)` influencer weight in class 2 (and `1/2` in
class 1), and uniform `[0, 1]` threshold. -/
def echoChamberFeatureMeasure (ε p₁ ν : unitInterval) : Measure (AgentFeatures 2 1) :=
  let μξ : Measure (Fin 2) := bernoulliMeasure 1 0 ε
  let μκc0 : Measure (Fin 2 × (Fin 1 → ℝ)) :=
    (unitInterval.toNNReal p₁) • (Measure.dirac (0 : Fin 2)).prod
      (Measure.dirac (fun _ : Fin 1 ↦ (1 / 2 : ℝ))) +
    (unitInterval.toNNReal (unitInterval.symm p₁)) • (Measure.dirac (1 : Fin 2)).prod
      (bernoulliMeasure (fun _ : Fin 1 ↦ (-1 : ℝ)) (fun _ : Fin 1 ↦ (0 : ℝ)) ν)
  let μs : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  (μξ.prod (μκc0.prod μs)).map
    (fun q : Fin 2 × (Fin 2 × (Fin 1 → ℝ)) × ℝ ↦ ⟨q.1, q.2.1.1, q.2.1.2, q.2.2⟩)

instance isProbabilityMeasure_echoChamberFeatureMeasure (ε p₁ ν : unitInterval) :
    IsProbabilityMeasure (echoChamberFeatureMeasure ε p₁ ν) := by
  let μξ : Measure (Fin 2) := bernoulliMeasure 1 0 ε
  let μκc0 : Measure (Fin 2 × (Fin 1 → ℝ)) :=
    (unitInterval.toNNReal p₁) • (Measure.dirac (0 : Fin 2)).prod
      (Measure.dirac (fun _ : Fin 1 ↦ (1 / 2 : ℝ))) +
    (unitInterval.toNNReal (unitInterval.symm p₁)) • (Measure.dirac (1 : Fin 2)).prod
      (bernoulliMeasure (fun _ : Fin 1 ↦ (-1 : ℝ)) (fun _ : Fin 1 ↦ (0 : ℝ)) ν)
  have _ : IsProbabilityMeasure μκc0 := ⟨by
    simp only [μκc0, add_apply, FunLike.coe_smul, Pi.smul_apply, measure_univ]
    change (unitInterval.toNNReal p₁ : ℝ≥0∞) * 1 +
      (unitInterval.toNNReal (unitInterval.symm p₁) : ℝ≥0∞) * 1 = 1
    rw [mul_one, mul_one, ← ENNReal.coe_add, ENNReal.coe_eq_one, ← NNReal.coe_inj,
      NNReal.coe_add, NNReal.coe_one, unitInterval.coe_toNNReal, unitInterval.coe_toNNReal,
      unitInterval.coe_symm_eq]
    exact add_sub_cancel (p₁ : ℝ) 1⟩
  dsimp only [echoChamberFeatureMeasure]; infer_instance

/-- Influencer trajectory law for the echo-chamber model: i.i.d. `Bernoulli(1 - ε)`. -/
def echoChamberInfluencerMeasure (ε : unitInterval) : Measure (ℕ → Fin 1 → Fin 2) :=
  Measure.infinitePi fun _ : ℕ ↦
    (bernoulliMeasure (1 : Fin 2) 0 (unitInterval.symm ε)).map (fun x _ ↦ x)

instance isProbabilityMeasure_echoChamberInfluencerMeasure (ε : unitInterval) :
    IsProbabilityMeasure (echoChamberInfluencerMeasure ε) := by
  dsimp only [echoChamberInfluencerMeasure]
  infer_instance

/-- Inter-class influence matrix for the fads model with early and late adopters. -/
def fadsMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun k l ↦ match k, l with
    | 0, 0 => 1 / 2
    | 0, 1 => 0
    | 1, 0 => 1 / 3
    | 1, 1 => 1 / 3

@[simp, grind =] lemma fadsMatrix_zero_zero : fadsMatrix 0 0 = 1 / 2 := rfl
@[simp, grind =] lemma fadsMatrix_zero_one : fadsMatrix 0 1 = 0 := rfl
@[simp, grind =] lemma fadsMatrix_one_zero : fadsMatrix 1 0 = 1 / 3 := rfl
@[simp, grind =] lemma fadsMatrix_one_one : fadsMatrix 1 1 = 1 / 3 := rfl

/-- Class-dependent influencer weight `1/2` (early adopters) or `1/3` (late adopters). -/
def fadsInfluencerWeight (k : Fin 2) : Fin 1 → ℝ := fun _ ↦ if k = 0 then 1 / 2 else 1 / 3

@[simp, grind =] lemma fadsInfluencerWeight_apply (k : Fin 2) (m : Fin 1) :
    fadsInfluencerWeight k m = if k = 0 then 1 / 2 else 1 / 3 := rfl

/-- Single-agent feature law for the fads model: initial opinion `0`, class `Bernoulli(p₁)` on
`{0, 1}`, deterministic class-dependent influencer weight `fadsInfluencerWeight`, and uniform
`[0, 1]` threshold. -/
def fadsFeatureMeasure (p₁ : unitInterval) : Measure (AgentFeatures 2 1) :=
  let μκ : Measure (Fin 2) := bernoulliMeasure (0 : Fin 2) 1 p₁
  let μs : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  (μκ.prod μs).map (fun q : Fin 2 × ℝ ↦ ⟨0, q.1, fadsInfluencerWeight q.1, q.2⟩)

instance isProbabilityMeasure_fadsFeatureMeasure (p₁ : unitInterval) :
    IsProbabilityMeasure (fadsFeatureMeasure p₁) := by
  dsimp only [fadsFeatureMeasure]; infer_instance

/-- Deterministic `T`-periodic alternating influencer trajectory `x⁰(t) = 1` on `[2kT, (2k+1)T)`
and `0` on `[(2k+1)T, (2k+2)T)`. -/
def fadsInfluencerTrajectory (T : ℕ) (t : ℕ) : Fin 1 → Fin 2 :=
  fun _ ↦ if (t / T) % 2 = 0 then 1 else 0

/-- Deterministic law `Measure.dirac (fadsInfluencerTrajectory T)` of the periodic fad
influencer. -/
def fadsInfluencerMeasure (T : ℕ) : Measure (ℕ → Fin 1 → Fin 2) :=
  Measure.dirac (fadsInfluencerTrajectory T)

instance isProbabilityMeasure_fadsInfluencerMeasure (T : ℕ) :
    IsProbabilityMeasure (fadsInfluencerMeasure T) :=
  Measure.dirac.isProbabilityMeasure

/-- Canonical product sample space carrying i.i.d. features, exogenous influencers, asynchronous
Bernoulli clocks, common `M`-samples, and independent `M`-samples simultaneously. -/
abbrev CanonicalSpace (N K M₀ : ℕ) : Type :=
  ((((Fin N → AgentFeatures K M₀) × (ℕ → Fin M₀ → Fin 2)) × (ℕ × Fin N → Fin 2)) ×
    (ℕ → Finset (Fin N))) × (ℕ × Fin N → Finset (Fin N))

/-- Canonical product probability measure on `CanonicalSpace N K M₀` constructed from a
single-agent feature law `μ_χ`, an influencer trajectory law `μ_X0`, an update rate `h`, and a
sample size `M`. -/
def canonicalMeasure {N K M₀ : ℕ} (μ_χ : Measure (AgentFeatures K M₀))
    (μ_X0 : Measure (ℕ → Fin M₀ → Fin 2)) (h : unitInterval) (M : ℕ) :
    Measure (CanonicalSpace N K M₀) :=
  let mχ : Measure (Fin N → AgentFeatures K M₀) := Measure.infinitePi fun _ : Fin N ↦ μ_χ
  let mB : Measure (ℕ × Fin N → Fin 2) :=
    Measure.infinitePi fun _ : ℕ × Fin N ↦ bernoulliMeasure (1 : Fin 2) 0 h
  let unifM : Measure (Finset (Fin N)) :=
    uniformOn ((Finset.univ : Finset (Fin N)).powersetCard M : Set (Finset (Fin N)))
  let mIc : Measure (ℕ → Finset (Fin N)) := Measure.infinitePi fun _ : ℕ ↦ unifM
  let mIi : Measure (ℕ × Fin N → Finset (Fin N)) := Measure.infinitePi fun _ : ℕ × Fin N ↦ unifM
  (((mχ.prod μ_X0).prod mB).prod mIc).prod mIi

private lemma isProbabilityMeasure_uniformOn_powersetCard {N M : ℕ} (hMN : M ≤ N) :
    IsProbabilityMeasure (uniformOn
      ((Finset.univ : Finset (Fin N)).powersetCard M : Set (Finset (Fin N)))) := by
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin N)))
    (by simpa using hMN)
  exact isProbabilityMeasure_uniformOn (Finset.finite_toSet _)
    ⟨s, Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs⟩)⟩

theorem isProbabilityMeasure_canonicalMeasure {N K M₀ : ℕ}
    (μ_χ : Measure (AgentFeatures K M₀)) [IsProbabilityMeasure μ_χ]
    (μ_X0 : Measure (ℕ → Fin M₀ → Fin 2)) [IsProbabilityMeasure μ_X0]
    (h : unitInterval) {M : ℕ} (hMN : M ≤ N) :
    IsProbabilityMeasure (canonicalMeasure (N := N) μ_χ μ_X0 h M) := by
  have _ := isProbabilityMeasure_uniformOn_powersetCard (N := N) hMN
  dsimp only [canonicalMeasure]; infer_instance

/-- Feature coordinate process on `CanonicalSpace N K M₀`. -/
def canonicalFeatures {N K M₀ : ℕ} (i : Fin N) (ω : CanonicalSpace N K M₀) :
    AgentFeatures K M₀ := ω.1.1.1.1 i

/-- Influencer trajectory process on `CanonicalSpace N K M₀`. -/
def canonicalInfluencers {N K M₀ : ℕ} (t : ℕ) (ω : CanonicalSpace N K M₀) : Fin M₀ → Fin 2 :=
  ω.1.1.1.2 t

/-- Asynchronous Bernoulli clock process on `CanonicalSpace N K M₀`. -/
def canonicalClocks {N K M₀ : ℕ} (t : ℕ) (n : Fin N) (ω : CanonicalSpace N K M₀) : Fin 2 :=
  ω.1.1.2 (t, n)

/-- Common `M`-sample subset process on `CanonicalSpace N K M₀`. -/
def canonicalCommonSample {N K M₀ : ℕ} (t : ℕ) (ω : CanonicalSpace N K M₀) : Finset (Fin N) :=
  ω.1.2 t

/-- Independent `M`-sample subset process on `CanonicalSpace N K M₀`. -/
def canonicalIndepSample {N K M₀ : ℕ} (t : ℕ) (n : Fin N) (ω : CanonicalSpace N K M₀) :
    Finset (Fin N) := ω.2 (t, n)

@[fun_prop] lemma measurable_canonicalFeatures {N K M₀ : ℕ} (i : Fin N) :
    Measurable (@canonicalFeatures N K M₀ i) :=
  (measurable_pi_apply i).comp
    (measurable_fst.comp (measurable_fst.comp (measurable_fst.comp measurable_fst)))

@[fun_prop] lemma measurable_canonicalInfluencers {N K M₀ : ℕ} (t : ℕ) :
    Measurable (@canonicalInfluencers N K M₀ t) :=
  (measurable_pi_apply t).comp
    (measurable_snd.comp (measurable_fst.comp (measurable_fst.comp measurable_fst)))

@[fun_prop] lemma measurable_canonicalClocks {N K M₀ : ℕ} (t : ℕ) (n : Fin N) :
    Measurable (@canonicalClocks N K M₀ t n) :=
  (measurable_pi_apply (t, n)).comp (measurable_snd.comp (measurable_fst.comp measurable_fst))

@[fun_prop] lemma measurable_canonicalCommonSample {N K M₀ : ℕ} (t : ℕ) :
    Measurable (@canonicalCommonSample N K M₀ t) :=
  (measurable_pi_apply t).comp (measurable_snd.comp measurable_fst)

@[fun_prop] lemma measurable_canonicalIndepSample {N K M₀ : ℕ} (t : ℕ) (n : Fin N) :
    Measurable (@canonicalIndepSample N K M₀ t n) :=
  (measurable_pi_apply (t, n)).comp measurable_snd

private lemma indepFun_of_measurePreserving {Ω Ω' α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {π : Ω → Ω'} (hπ : MeasurePreserving π μ ν) {f : Ω' → α} {g : Ω' → β}
    (hf : Measurable f) (hg : Measurable g) (hfg : IndepFun f g ν) :
    IndepFun (f ∘ π) (g ∘ π) μ := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (hf.comp hπ.measurable).aemeasurable
    (hg.comp hπ.measurable).aemeasurable]
  change μ.map ((fun ω' ↦ (f ω', g ω')) ∘ π) = (μ.map (f ∘ π)).prod (μ.map (g ∘ π))
  rw [← Measure.map_map (hf.prodMk hg) hπ.measurable, ← Measure.map_map hf hπ.measurable,
    ← Measure.map_map hg hπ.measurable, hπ.map_eq]
  exact hfg.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable

private lemma iIndepFun_of_measurePreserving {Ω Ω' ι : Type*} {α : ι → Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [∀ i, MeasurableSpace (α i)]
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ]
    {π : Ω → Ω'} (hπ : MeasurePreserving π μ ν) {f : ∀ i, Ω' → α i}
    (hf : ∀ i, Measurable (f i)) (h : iIndepFun f ν) :
    iIndepFun (fun i ↦ f i ∘ π) μ := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i ↦ (hf i).comp hπ.measurable)]
  have h1 : μ.map (fun ω i ↦ (f i ∘ π) ω) = ν.map (fun ω' i ↦ f i ω') := by
    change μ.map ((fun ω' i ↦ f i ω') ∘ π) = _
    rw [← Measure.map_map (measurable_pi_iff.mpr hf) hπ.measurable, hπ.map_eq]
  have h2 (i : ι) : μ.map (f i ∘ π) = ν.map (f i) := by
    rw [← Measure.map_map (hf i) hπ.measurable, hπ.map_eq]
  simp_rw [h1, h2]
  exact h.map_fun_eq_infinitePi_map hf

theorem hasLaw_canonicalFeatures {N K M₀ : ℕ}
    (μ_χ : Measure (AgentFeatures K M₀)) [IsProbabilityMeasure μ_χ]
    (μ_X0 : Measure (ℕ → Fin M₀ → Fin 2)) [IsProbabilityMeasure μ_X0]
    (h : unitInterval) {M : ℕ} (hMN : M ≤ N) (i : Fin N) :
    HasLaw (canonicalFeatures i) μ_χ (canonicalMeasure μ_χ μ_X0 h M) := by
  have _ := isProbabilityMeasure_uniformOn_powersetCard (N := N) hMN
  exact ((measurePreserving_eval_infinitePi (fun _ : Fin N ↦ μ_χ) i).comp
    (measurePreserving_fst.comp (measurePreserving_fst.comp
      (measurePreserving_fst.comp measurePreserving_fst)))).hasLaw

theorem hasLaw_canonicalInfluencers {N K M₀ : ℕ}
    (μ_χ : Measure (AgentFeatures K M₀)) [IsProbabilityMeasure μ_χ]
    (μ_X0 : Measure (ℕ → Fin M₀ → Fin 2)) [IsProbabilityMeasure μ_X0]
    (h : unitInterval) {M : ℕ} (hMN : M ≤ N) :
    HasLaw (fun ω t ↦ canonicalInfluencers (N := N) (K := K) t ω) μ_X0
      (canonicalMeasure μ_χ μ_X0 h M) := by
  have _ := isProbabilityMeasure_uniformOn_powersetCard (N := N) hMN
  exact (measurePreserving_snd.comp (measurePreserving_fst.comp
    (measurePreserving_fst.comp measurePreserving_fst))).hasLaw

/-- Joint realization predicate on `CanonicalSpace N K M₀` bundling all standing assumptions:
i.i.d. features independent of influencers, asynchronous Bernoulli clocks, common $M$-samples,
independent $M$-samples, and exact marginal laws `μ_χ` and `μ_X0`. -/
def IsCanonicalModelRealization {N K M₀ : ℕ}
    (μ_χ : Measure (AgentFeatures K M₀))
    (μ_X0 : Measure (ℕ → Fin M₀ → Fin 2))
    (h : unitInterval) (M : ℕ) : Prop :=
  let P := canonicalMeasure (N := N) μ_χ μ_X0 h M
  IsIIDFeaturesIndepInfluencers P canonicalFeatures canonicalInfluencers ∧
  IsAsyncBernoulliClocks P h canonicalFeatures canonicalInfluencers canonicalClocks ∧
  IsCommonUniformSample P M canonicalFeatures canonicalInfluencers canonicalClocks
    canonicalCommonSample ∧
  IsIndepUniformSample P M canonicalFeatures canonicalInfluencers canonicalClocks
    canonicalIndepSample ∧
  (∀ i, HasLaw (canonicalFeatures i) μ_χ P) ∧
  HasLaw (fun ω t ↦ canonicalInfluencers t ω) μ_X0 P

lemma isCanonicalModelRealization_def {N K M₀ : ℕ}
    (μ_χ : Measure (AgentFeatures K M₀))
    (μ_X0 : Measure (ℕ → Fin M₀ → Fin 2))
    (h : unitInterval) (M : ℕ) :
    IsCanonicalModelRealization (N := N) μ_χ μ_X0 h M ↔
      let P := canonicalMeasure (N := N) μ_χ μ_X0 h M
      IsIIDFeaturesIndepInfluencers P canonicalFeatures canonicalInfluencers ∧
      IsAsyncBernoulliClocks P h canonicalFeatures canonicalInfluencers canonicalClocks ∧
      IsCommonUniformSample P M canonicalFeatures canonicalInfluencers canonicalClocks
        canonicalCommonSample ∧
      IsIndepUniformSample P M canonicalFeatures canonicalInfluencers canonicalClocks
        canonicalIndepSample ∧
      (∀ i, HasLaw (canonicalFeatures i) μ_χ P) ∧
      HasLaw (fun ω t ↦ canonicalInfluencers t ω) μ_X0 P := Iff.rfl

/-- Unified realization theorem: `canonicalMeasure` simultaneously satisfies
`IsIIDFeaturesIndepInfluencers`, `IsAsyncBernoulliClocks`, `IsCommonUniformSample`, and
`IsIndepUniformSample`, with feature law `μ_χ` and influencer trajectory law `μ_X0`. -/
theorem canonicalMeasure_realizes_all {N K M₀ : ℕ}
    (μ_χ : Measure (AgentFeatures K M₀)) [IsProbabilityMeasure μ_χ]
    (μ_X0 : Measure (ℕ → Fin M₀ → Fin 2)) [IsProbabilityMeasure μ_X0]
    (h : unitInterval) (hh : 0 < (h : ℝ)) {M : ℕ} (hM1 : 1 ≤ M) (hMN : M ≤ N) :
    IsCanonicalModelRealization (N := N) μ_χ μ_X0 h M := by
  let P := canonicalMeasure (N := N) μ_χ μ_X0 h M
  let mχ : Measure (Fin N → AgentFeatures K M₀) := Measure.infinitePi fun _ : Fin N ↦ μ_χ
  let mB : Measure (ℕ × Fin N → Fin 2) :=
    Measure.infinitePi fun _ : ℕ × Fin N ↦ bernoulliMeasure (1 : Fin 2) 0 h
  let unifM : Measure (Finset (Fin N)) :=
    uniformOn ((Finset.univ : Finset (Fin N)).powersetCard M : Set (Finset (Fin N)))
  have _ := isProbabilityMeasure_uniformOn_powersetCard (N := N) hMN
  have _ := isProbabilityMeasure_canonicalMeasure (N := N) μ_χ μ_X0 h hMN
  let mIc : Measure (ℕ → Finset (Fin N)) := Measure.infinitePi fun _ : ℕ ↦ unifM
  let mIi : Measure (ℕ × Fin N → Finset (Fin N)) := Measure.infinitePi fun _ : ℕ × Fin N ↦ unifM
  have hmp_Ic : MeasurePreserving (fun ω : CanonicalSpace N K M₀ ↦ ω.1) P
      (((mχ.prod μ_X0).prod mB).prod mIc) := measurePreserving_fst
  have hmp_B : MeasurePreserving (fun ω : CanonicalSpace N K M₀ ↦ ω.1.1) P
      ((mχ.prod μ_X0).prod mB) := measurePreserving_fst.comp hmp_Ic
  have hmp_χX0 : MeasurePreserving (fun ω : CanonicalSpace N K M₀ ↦ ω.1.1.1) P (mχ.prod μ_X0) :=
    measurePreserving_fst.comp hmp_B
  have hmp_χ : MeasurePreserving (fun ω : CanonicalSpace N K M₀ ↦ ω.1.1.1.1) P mχ :=
    measurePreserving_fst.comp hmp_χX0
  have hmp_B_only : MeasurePreserving (fun ω : CanonicalSpace N K M₀ ↦ ω.1.1.2) P mB :=
    measurePreserving_snd.comp hmp_B
  have hmp_Ic_only : MeasurePreserving (fun ω : CanonicalSpace N K M₀ ↦ ω.1.2) P mIc :=
    measurePreserving_snd.comp hmp_Ic
  have hmp_Ii_only : MeasurePreserving (fun ω : CanonicalSpace N K M₀ ↦ ω.2) P mIi :=
    measurePreserving_snd
  have hiid : IsIIDFeaturesIndepInfluencers P canonicalFeatures canonicalInfluencers :=
    ⟨measurable_canonicalFeatures, measurable_canonicalInfluencers,
      iIndepFun_of_measurePreserving hmp_χ (fun i ↦ measurable_pi_apply i)
        (TauCeti.Probability.iIndepFun_eval_infinitePi _),
      fun i j ↦ (hasLaw_canonicalFeatures μ_χ μ_X0 h hMN i).identDistrib
        (hasLaw_canonicalFeatures μ_χ μ_X0 h hMN j),
      indepFun_of_measurePreserving hmp_χX0 measurable_fst measurable_snd
        (indepFun_prod measurable_id measurable_id)⟩
  have hclocks : IsAsyncBernoulliClocks P h canonicalFeatures canonicalInfluencers
      canonicalClocks :=
    ⟨⟨hh, h.2.2⟩, measurable_canonicalClocks,
      iIndepFun_of_measurePreserving hmp_B_only (fun p ↦ measurable_pi_apply p)
        (TauCeti.Probability.iIndepFun_eval_infinitePi _),
      fun t n ↦ by
        have hlaw : HasLaw (canonicalClocks t n) (bernoulliMeasure (1 : Fin 2) 0 h) P :=
          ((measurePreserving_eval_infinitePi _ (t, n)).comp hmp_B_only).hasLaw
        rw [hlaw.measureReal_eq (measurableSet_singleton 1)]; simp,
      indepFun_of_measurePreserving hmp_B measurable_snd measurable_fst
        (indepFun_prod measurable_id measurable_id).symm⟩
  have hcom : IsCommonUniformSample P M canonicalFeatures canonicalInfluencers canonicalClocks
      canonicalCommonSample :=
    ⟨hM1, hMN, measurable_canonicalCommonSample,
      iIndepFun_of_measurePreserving hmp_Ic_only (fun t ↦ measurable_pi_apply t)
        (TauCeti.Probability.iIndepFun_eval_infinitePi _),
      fun t ↦ ((measurePreserving_eval_infinitePi _ t).comp hmp_Ic_only).hasLaw,
      (indepFun_of_measurePreserving hmp_Ic measurable_snd measurable_fst
        (indepFun_prod measurable_id measurable_id).symm).comp measurable_id
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))⟩
  have hindep_samp : IsIndepUniformSample P M canonicalFeatures canonicalInfluencers
      canonicalClocks canonicalIndepSample :=
    ⟨hM1, hMN, measurable_canonicalIndepSample,
      iIndepFun_of_measurePreserving hmp_Ii_only (fun p ↦ measurable_pi_apply p)
        (TauCeti.Probability.iIndepFun_eval_infinitePi _),
      fun t n ↦ ((measurePreserving_eval_infinitePi _ (t, n)).comp hmp_Ii_only).hasLaw,
      (indepFun_of_measurePreserving (MeasurePreserving.id P) measurable_snd measurable_fst
        (indepFun_prod measurable_id measurable_id).symm).comp measurable_id
        ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
          ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
            (measurable_snd.comp measurable_fst)))⟩
  exact ⟨hiid, hclocks, hcom, hindep_samp,
    fun i ↦ hasLaw_canonicalFeatures μ_χ μ_X0 h hMN i,
    hasLaw_canonicalInfluencers μ_χ μ_X0 h hMN⟩

/-- Explicit joint realization of the echo-chamber feature and influencer laws on
`CanonicalSpace N 2 1`. -/
theorem echoChamberCanonicalMeasure_realizes_all {N M : ℕ}
    (ε p₁ ν h : unitInterval) (hh : 0 < (h : ℝ)) (hM1 : 1 ≤ M) (hMN : M ≤ N) :
    IsCanonicalModelRealization (N := N) (echoChamberFeatureMeasure ε p₁ ν)
      (echoChamberInfluencerMeasure ε) h M :=
  canonicalMeasure_realizes_all (echoChamberFeatureMeasure ε p₁ ν)
    (echoChamberInfluencerMeasure ε) h hh hM1 hMN

/-- Explicit joint realization of the cyclical-fads (early/late adopters) feature and periodic
influencer laws on `CanonicalSpace N 2 1`. -/
theorem fadsCanonicalMeasure_realizes_all {N M : ℕ}
    (p₁ h : unitInterval) (T : ℕ) (hh : 0 < (h : ℝ)) (hM1 : 1 ≤ M) (hMN : M ≤ N) :
    IsCanonicalModelRealization (N := N) (fadsFeatureMeasure p₁)
      (fadsInfluencerMeasure T) h M :=
  canonicalMeasure_realizes_all (fadsFeatureMeasure p₁)
    (fadsInfluencerMeasure T) h hh hM1 hMN

end ExamplesAndCanonicalSpace

end Papers.arxiv_2306_16553
