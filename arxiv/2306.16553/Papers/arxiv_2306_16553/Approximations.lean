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

public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2306_16553.Dynamics

/-!
# Survey-Based and McKean--Vlasov Public Opinion Approximations

This module formalizes the three incomplete-information public opinion approximation mechanisms
studied in Subsection 2.3 of `arXiv:2306.16553v1`: common $M$-sample surveys, independent
$M$-sample surveys, and the McKean--Vlasov (mean-field / implicit influence) approximation.

## Main declarations

* `Papers.«arxiv-2306.16553».sampleCommunityOpinion`,
  `Papers.«arxiv-2306.16553».commonSampleOpinion`,
  `Papers.«arxiv-2306.16553».commonSampleApprox`,
  `Papers.«arxiv-2306.16553».IsCommonUniformSample`: common $M$-sample group dynamics and
  uniform without-replacement sampling law `\eqref{independent}`.
* `Papers.«arxiv-2306.16553».indepSampleOpinion`,
  `Papers.«arxiv-2306.16553».indepSampleApprox`,
  `Papers.«arxiv-2306.16553».IsIndepUniformSample`: independent $M$-sample group dynamics and
  i.i.d. uniform without-replacement sampling law `\eqref{sample}`.
* `Papers.«arxiv-2306.16553».influencerFiltration`,
  `Papers.«arxiv-2306.16553».mkvOpinion`,
  `Papers.«arxiv-2306.16553».mkvPublicOpinion`,
  `Papers.«arxiv-2306.16553».mkvApprox`: the exogenous influencer filtration $\mathcal{F}^0_t$
  and the McKean--Vlasov opinion and public-opinion processes `\eqref{tildeMKV}`.

## Source correspondence

* Subsection 2.3 (lines 642--686): common $M$-sample `\eqref{independent}`, independent
  $M$-sample `\eqref{sample}`, and McKean--Vlasov approximation `\eqref{tildeMKV}`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_16553

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

section Approximations

/-- Community opinion average computed from a surveyed subset `S : Finset (Fin N)` of nominal
size `M`: $\frac{1}{M} \sum_{i \in S} X_i \mathbf{1}_{\kappa_i = k}$. -/
def sampleCommunityOpinion {Ω : Type*} {N K : ℕ}
    (M : ℕ) (κ : Fin N → Ω → Fin K) (X : Fin N → Ω → Fin 2)
    (S : Finset (Fin N)) (ω : Ω) (k : Fin K) : ℝ :=
  (M : ℝ)⁻¹ * ∑ i ∈ S, if κ i ω = k then opinionVal (X i ω) else 0

lemma sampleCommunityOpinion_def {Ω : Type*} {N K : ℕ}
    (M : ℕ) (κ : Fin N → Ω → Fin K) (X : Fin N → Ω → Fin 2)
    (S : Finset (Fin N)) (ω : Ω) (k : Fin K) :
    sampleCommunityOpinion M κ X S ω k =
      (M : ℝ)⁻¹ * ∑ i ∈ S, if κ i ω = k then opinionVal (X i ω) else 0 := rfl

/-- When the sampled subset `S` has cardinality at most `M`, `sampleCommunityOpinion` lies in
`communitySimplex K`. -/
theorem sampleCommunityOpinion_mem_communitySimplex {Ω : Type*} {N K : ℕ}
    {M : ℕ} (κ : Fin N → Ω → Fin K) (X : Fin N → Ω → Fin 2)
    {S : Finset (Fin N)} (hS : S.card ≤ M) (ω : Ω) :
    sampleCommunityOpinion M κ X S ω ∈ communitySimplex K := by
  refine ⟨fun k ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))
    (Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact opinionVal_nonneg _; exact le_rfl]), ?_⟩
  simp only [sampleCommunityOpinion_def, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsum_k : (∑ x ∈ S, ∑ k : Fin K, if κ x ω = k then opinionVal (X x ω) else 0) =
      ∑ x ∈ S, opinionVal (X x ω) := Finset.sum_congr rfl fun x _ ↦ by simp
  rw [hsum_k]
  by_cases hM : M = 0
  · subst hM; simp
  · calc
      (M : ℝ)⁻¹ * ∑ x ∈ S, opinionVal (X x ω) ≤ (M : ℝ)⁻¹ * ∑ _x ∈ S, (1 : ℝ) := by
        gcongr with x; exact opinionVal_le_one (X x ω)
      _ = (M : ℝ)⁻¹ * (S.card : ℝ) := by simp
      _ ≤ (M : ℝ)⁻¹ * (M : ℝ) := by gcongr
      _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr hM)

@[simp] lemma sampleCommunityOpinion_univ {Ω : Type*} {N K : ℕ}
    (κ : Fin N → Ω → Fin K) (X : Fin N → Ω → Fin 2) (ω : Ω) :
    sampleCommunityOpinion N κ X Finset.univ ω = empiricalCommunityOpinion κ X ω := rfl

@[fun_prop] lemma measurable_sampleCommunityOpinion {Ω : Type*} [MeasurableSpace Ω] {N K : ℕ}
    (M : ℕ) {κ : Fin N → Ω → Fin K} {X : Fin N → Ω → Fin 2} {S : Ω → Finset (Fin N)}
    (hκ : ∀ i, Measurable (κ i)) (hX : ∀ i, Measurable (X i)) (hS : Measurable S) :
    Measurable (fun ω ↦ sampleCommunityOpinion M κ X (S ω) ω) := by
  refine measurable_pi_iff.mpr fun k ↦ measurable_const.mul ?_
  have hrew (ω : Ω) : (∑ i ∈ S ω, if κ i ω = k then opinionVal (X i ω) else 0) =
      ∑ i : Fin N, if i ∈ S ω then (if κ i ω = k then opinionVal (X i ω) else 0) else 0 := by
    classical
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  simp_rw [hrew]
  exact Finset.measurable_sum _ fun i _ ↦ Measurable.ite
    ((measurableSet_mem_finset i).preimage hS)
    (Measurable.ite (measurableSet_eq_fun (hκ i) measurable_const)
      (measurable_opinionVal.comp (hX i)) measurable_const) measurable_const

/-- Common $M$-sample group opinion dynamics driven by a sequence of sampled subsets `I`. -/
def commonSampleOpinion {Ω : Type*} {N K M₀ : ℕ}
    (M : ℕ) (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2)
    (I : ℕ → Ω → Finset (Fin N)) : ℕ → Fin N → Ω → Fin 2
  | 0, n, ω => (χ n ω).initOpinion
  | t + 1, n, ω =>
      if B t n ω = 1 then
        let p := sampleCommunityOpinion M
          (fun i ω' ↦ (χ i ω').community) (commonSampleOpinion M c χ X0 B I t) (I t ω) ω
        if opinionScore c (χ n ω) p (X0 t ω) > (χ n ω).threshold then 1 else 0
      else commonSampleOpinion M c χ X0 B I t n ω

/-- Common $M$-sample approximate community opinion process shared across all agents. -/
def commonSampleApprox {Ω : Type*} {N K M₀ : ℕ}
    (M : ℕ) (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2)
    (I : ℕ → Ω → Finset (Fin N)) : ℕ → Fin N → Ω → Fin K → ℝ :=
  fun t _ ω ↦ sampleCommunityOpinion M
    (fun i ω' ↦ (χ i ω').community) (commonSampleOpinion M c χ X0 B I t) (I t ω) ω

@[simp, grind =] lemma commonSampleOpinion_zero {Ω : Type*} {N K M₀ : ℕ}
    (M : ℕ) (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2)
    (I : ℕ → Ω → Finset (Fin N)) (n : Fin N) (ω : Ω) :
    commonSampleOpinion M c χ X0 B I 0 n ω = (χ n ω).initOpinion := rfl

@[simp, grind =] lemma commonSampleOpinion_succ {Ω : Type*} {N K M₀ : ℕ}
    (M : ℕ) (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2)
    (I : ℕ → Ω → Finset (Fin N)) (t : ℕ) (n : Fin N) (ω : Ω) :
    commonSampleOpinion M c χ X0 B I (t + 1) n ω =
      if B t n ω = 1 then
        let p := sampleCommunityOpinion M
          (fun i ω' ↦ (χ i ω').community) (commonSampleOpinion M c χ X0 B I t) (I t ω) ω
        if opinionScore c (χ n ω) p (X0 t ω) > (χ n ω).threshold then 1 else 0
      else commonSampleOpinion M c χ X0 B I t n ω := rfl

lemma commonSampleApprox_def {Ω : Type*} {N K M₀ : ℕ}
    (M : ℕ) (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2)
    (I : ℕ → Ω → Finset (Fin N)) (t : ℕ) (n : Fin N) (ω : Ω) :
    commonSampleApprox M c χ X0 B I t n ω =
      sampleCommunityOpinion M
        (fun i ω' ↦ (χ i ω').community) (commonSampleOpinion M c χ X0 B I t) (I t ω) ω := rfl

/-- `approxOpinion` instantiated with `commonSampleApprox` coincides with `commonSampleOpinion`. -/
theorem approxOpinion_commonSampleApprox {Ω : Type*} {N K M₀ : ℕ}
    (M : ℕ) (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2)
    (I : ℕ → Ω → Finset (Fin N)) :
    approxOpinion c χ X0 B (commonSampleApprox M c χ X0 B I) =
      commonSampleOpinion M c χ X0 B I := by
  funext t n ω; induction t generalizing n ω with
  | zero => rfl
  | succ t ih =>
      simp only [approxOpinion_succ, commonSampleOpinion_succ]
      have hsub : commonSampleOpinion M c χ X0 B I t =
          approxOpinion c χ X0 B (commonSampleApprox M c χ X0 B I) t := by
        funext i ω'; exact (ih i ω').symm
      simp only [commonSampleApprox_def, hsub]

@[fun_prop] theorem measurable_commonSampleOpinion {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ}
    (M : ℕ) (c : Matrix (Fin K) (Fin K) ℝ) {χ : Fin N → Ω → AgentFeatures K M₀}
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} {B : ℕ → Fin N → Ω → Fin 2}
    {I : ℕ → Ω → Finset (Fin N)} (hχ : ∀ n, Measurable (χ n)) (hX0 : ∀ t, Measurable (X0 t))
    (hB : ∀ t n, Measurable (B t n)) (hI : ∀ t, Measurable (I t)) (t : ℕ) (n : Fin N) :
    Measurable (commonSampleOpinion M c χ X0 B I t n) := by
  induction t generalizing n with
  | zero => exact AgentFeatures.measurable_initOpinion.comp (hχ n)
  | succ t ih =>
      have hp := measurable_sampleCommunityOpinion M
        (fun i ↦ AgentFeatures.measurable_community.comp (hχ i)) ih (hI t)
      exact (measurable_const.ite (measurableSet_lt (AgentFeatures.measurable_threshold.comp (hχ n))
        (measurable_opinionScore c (hχ n) hp (hX0 t))) measurable_const).ite
        (measurableSet_eq_fun (hB t n) measurable_const) (ih n)

@[fun_prop] theorem measurable_commonSampleApprox {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ}
    (M : ℕ) (c : Matrix (Fin K) (Fin K) ℝ) {χ : Fin N → Ω → AgentFeatures K M₀}
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} {B : ℕ → Fin N → Ω → Fin 2}
    {I : ℕ → Ω → Finset (Fin N)} (hχ : ∀ n, Measurable (χ n)) (hX0 : ∀ t, Measurable (X0 t))
    (hB : ∀ t n, Measurable (B t n)) (hI : ∀ t, Measurable (I t)) (t : ℕ) (n : Fin N) :
    Measurable (commonSampleApprox M c χ X0 B I t n) :=
  measurable_sampleCommunityOpinion M (fun i ↦ AgentFeatures.measurable_community.comp (hχ i))
    (measurable_commonSampleOpinion M c hχ hX0 hB hI t) (hI t)

/-- Distributional specification for common $M$-sample subsets `I : ℕ → Ω → Finset (Fin N)`
sampled uniformly without replacement and independently of `(χ, X0, B)`. -/
def IsCommonUniformSample {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ}
    (P : Measure Ω) (M : ℕ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2)
    (I : ℕ → Ω → Finset (Fin N)) : Prop :=
  1 ≤ M ∧ M ≤ N ∧ (∀ t, Measurable (I t)) ∧ iIndepFun I P ∧
  (∀ t, HasLaw (I t)
    (uniformOn ((Finset.univ : Finset (Fin N)).powersetCard M : Set (Finset (Fin N)))) P) ∧
  IndepFun (fun ω t ↦ I t ω)
    (fun ω ↦ (fun i ↦ χ i ω, fun t ↦ X0 t ω, fun p : ℕ × Fin N ↦ B p.1 p.2 ω)) P

lemma isCommonUniformSample_def {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ}
    (P : Measure Ω) (M : ℕ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2)
    (I : ℕ → Ω → Finset (Fin N)) :
    IsCommonUniformSample P M χ X0 B I ↔
      1 ≤ M ∧ M ≤ N ∧ (∀ t, Measurable (I t)) ∧ iIndepFun I P ∧
      (∀ t, HasLaw (I t)
        (uniformOn ((Finset.univ : Finset (Fin N)).powersetCard M : Set (Finset (Fin N)))) P) ∧
      IndepFun (fun ω t ↦ I t ω)
        (fun ω ↦ (fun i ↦ χ i ω, fun t ↦ X0 t ω, fun p : ℕ × Fin N ↦ B p.1 p.2 ω)) P := Iff.rfl

/-- Independent $M$-sample group opinion dynamics where each individual `n` draws an own
sampled subset `I t n ω` at time `t`. -/
def indepSampleOpinion {Ω : Type*} {N K M₀ : ℕ}
    (M : ℕ) (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2)
    (I : ℕ → Fin N → Ω → Finset (Fin N)) : ℕ → Fin N → Ω → Fin 2
  | 0, n, ω => (χ n ω).initOpinion
  | t + 1, n, ω =>
      if B t n ω = 1 then
        let p := sampleCommunityOpinion M
          (fun i ω' ↦ (χ i ω').community) (indepSampleOpinion M c χ X0 B I t) (I t n ω) ω
        if opinionScore c (χ n ω) p (X0 t ω) > (χ n ω).threshold then 1 else 0
      else indepSampleOpinion M c χ X0 B I t n ω

/-- Independent $M$-sample approximate community opinion process using agent `n`'s survey. -/
def indepSampleApprox {Ω : Type*} {N K M₀ : ℕ}
    (M : ℕ) (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2)
    (I : ℕ → Fin N → Ω → Finset (Fin N)) : ℕ → Fin N → Ω → Fin K → ℝ :=
  fun t n ω ↦ sampleCommunityOpinion M
    (fun i ω' ↦ (χ i ω').community) (indepSampleOpinion M c χ X0 B I t) (I t n ω) ω

@[simp, grind =] lemma indepSampleOpinion_zero {Ω : Type*} {N K M₀ : ℕ}
    (M : ℕ) (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2)
    (I : ℕ → Fin N → Ω → Finset (Fin N)) (n : Fin N) (ω : Ω) :
    indepSampleOpinion M c χ X0 B I 0 n ω = (χ n ω).initOpinion := rfl

@[simp, grind =] lemma indepSampleOpinion_succ {Ω : Type*} {N K M₀ : ℕ}
    (M : ℕ) (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2)
    (I : ℕ → Fin N → Ω → Finset (Fin N)) (t : ℕ) (n : Fin N) (ω : Ω) :
    indepSampleOpinion M c χ X0 B I (t + 1) n ω =
      if B t n ω = 1 then
        let p := sampleCommunityOpinion M
          (fun i ω' ↦ (χ i ω').community) (indepSampleOpinion M c χ X0 B I t) (I t n ω) ω
        if opinionScore c (χ n ω) p (X0 t ω) > (χ n ω).threshold then 1 else 0
      else indepSampleOpinion M c χ X0 B I t n ω := rfl

lemma indepSampleApprox_def {Ω : Type*} {N K M₀ : ℕ}
    (M : ℕ) (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2)
    (I : ℕ → Fin N → Ω → Finset (Fin N)) (t : ℕ) (n : Fin N) (ω : Ω) :
    indepSampleApprox M c χ X0 B I t n ω =
      sampleCommunityOpinion M
        (fun i ω' ↦ (χ i ω').community) (indepSampleOpinion M c χ X0 B I t) (I t n ω) ω := rfl

/-- `approxOpinion` instantiated with `indepSampleApprox` coincides with `indepSampleOpinion`. -/
theorem approxOpinion_indepSampleApprox {Ω : Type*} {N K M₀ : ℕ}
    (M : ℕ) (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2)
    (I : ℕ → Fin N → Ω → Finset (Fin N)) :
    approxOpinion c χ X0 B (indepSampleApprox M c χ X0 B I) =
      indepSampleOpinion M c χ X0 B I := by
  funext t n ω; induction t generalizing n ω with
  | zero => rfl
  | succ t ih =>
      simp only [approxOpinion_succ, indepSampleOpinion_succ]
      have hsub : indepSampleOpinion M c χ X0 B I t =
          approxOpinion c χ X0 B (indepSampleApprox M c χ X0 B I) t := by
        funext i ω'; exact (ih i ω').symm
      simp only [indepSampleApprox_def, hsub]

@[fun_prop] theorem measurable_indepSampleOpinion {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ}
    (M : ℕ) (c : Matrix (Fin K) (Fin K) ℝ) {χ : Fin N → Ω → AgentFeatures K M₀}
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} {B : ℕ → Fin N → Ω → Fin 2}
    {I : ℕ → Fin N → Ω → Finset (Fin N)}
    (hχ : ∀ n, Measurable (χ n)) (hX0 : ∀ t, Measurable (X0 t))
    (hB : ∀ t n, Measurable (B t n)) (hI : ∀ t n, Measurable (I t n))
    (t : ℕ) (n : Fin N) : Measurable (indepSampleOpinion M c χ X0 B I t n) := by
  induction t generalizing n with
  | zero => exact AgentFeatures.measurable_initOpinion.comp (hχ n)
  | succ t ih =>
      have hp := measurable_sampleCommunityOpinion M
        (fun i ↦ AgentFeatures.measurable_community.comp (hχ i)) ih (hI t n)
      exact (measurable_const.ite (measurableSet_lt (AgentFeatures.measurable_threshold.comp (hχ n))
        (measurable_opinionScore c (hχ n) hp (hX0 t))) measurable_const).ite
        (measurableSet_eq_fun (hB t n) measurable_const) (ih n)

@[fun_prop] theorem measurable_indepSampleApprox {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ}
    (M : ℕ) (c : Matrix (Fin K) (Fin K) ℝ) {χ : Fin N → Ω → AgentFeatures K M₀}
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} {B : ℕ → Fin N → Ω → Fin 2}
    {I : ℕ → Fin N → Ω → Finset (Fin N)}
    (hχ : ∀ n, Measurable (χ n)) (hX0 : ∀ t, Measurable (X0 t))
    (hB : ∀ t n, Measurable (B t n)) (hI : ∀ t n, Measurable (I t n))
    (t : ℕ) (n : Fin N) : Measurable (indepSampleApprox M c χ X0 B I t n) :=
  measurable_sampleCommunityOpinion M (fun i ↦ AgentFeatures.measurable_community.comp (hχ i))
    (measurable_indepSampleOpinion M c hχ hX0 hB hI t) (hI t n)

/-- Distributional specification for independent $M$-sample subsets
`I : ℕ → Fin N → Ω → Finset (Fin N)` sampled uniformly without replacement across `(t, n)` and
independently of `(χ, X0, B)`. -/
def IsIndepUniformSample {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ}
    (P : Measure Ω) (M : ℕ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2)
    (I : ℕ → Fin N → Ω → Finset (Fin N)) : Prop :=
  1 ≤ M ∧ M ≤ N ∧ (∀ t n, Measurable (I t n)) ∧
  iIndepFun (fun p : ℕ × Fin N ↦ I p.1 p.2) P ∧
  (∀ t n, HasLaw (I t n)
    (uniformOn ((Finset.univ : Finset (Fin N)).powersetCard M : Set (Finset (Fin N)))) P) ∧
  IndepFun (fun ω (p : ℕ × Fin N) ↦ I p.1 p.2 ω)
    (fun ω ↦ (fun i ↦ χ i ω, fun t ↦ X0 t ω, fun p : ℕ × Fin N ↦ B p.1 p.2 ω)) P

lemma isIndepUniformSample_def {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ}
    (P : Measure Ω) (M : ℕ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2)
    (I : ℕ → Fin N → Ω → Finset (Fin N)) :
    IsIndepUniformSample P M χ X0 B I ↔
      1 ≤ M ∧ M ≤ N ∧ (∀ t n, Measurable (I t n)) ∧
      iIndepFun (fun p : ℕ × Fin N ↦ I p.1 p.2) P ∧
      (∀ t n, HasLaw (I t n)
        (uniformOn ((Finset.univ : Finset (Fin N)).powersetCard M : Set (Finset (Fin N)))) P) ∧
      IndepFun (fun ω (p : ℕ × Fin N) ↦ I p.1 p.2 ω)
        (fun ω ↦ (fun i ↦ χ i ω, fun t ↦ X0 t ω, fun p : ℕ × Fin N ↦ B p.1 p.2 ω)) P := Iff.rfl

/-- $\sigma$-algebra $\mathcal{F}^0_t = \sigma(X^0(s), s \le t)$ generated by the major
influencers up to time `t`. -/
@[instance_reducible]
def influencerFiltration {Ω : Type*} {M₀ : ℕ} (X0 : ℕ → Ω → Fin M₀ → Fin 2) (t : ℕ) :
    MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (s : Fin (t + 1)) ↦ X0 s.1 ω) inferInstance

lemma influencerFiltration_def {Ω : Type*} {M₀ : ℕ}
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (t : ℕ) :
    influencerFiltration X0 t =
      MeasurableSpace.comap (fun ω (s : Fin (t + 1)) ↦ X0 s.1 ω) inferInstance := rfl

theorem influencerFiltration_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {M₀ : ℕ}
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} (hX0 : ∀ s, Measurable (X0 s)) (t : ℕ) :
    influencerFiltration X0 t ≤ mΩ :=
  (measurable_pi_iff.mpr fun (s : Fin (t + 1)) ↦ hX0 s.1).comap_le

theorem influencerFiltration_mono {Ω : Type*} {M₀ : ℕ}
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    influencerFiltration X0 t₁ ≤ influencerFiltration X0 t₂ := by
  let proj : (Fin (t₂ + 1) → Fin M₀ → Fin 2) → (Fin (t₁ + 1) → Fin M₀ → Fin 2) :=
    fun f s ↦ f (Fin.castLE (Nat.succ_le_succ ht) s)
  have hproj : Measurable proj := measurable_pi_iff.mpr fun s ↦ measurable_pi_apply _
  rw [influencerFiltration_def, show (fun ω (s : Fin (t₁ + 1)) ↦ X0 s.1 ω) =
    proj ∘ (fun ω (s : Fin (t₂ + 1)) ↦ X0 s.1 ω) from rfl, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hproj.comap_le

lemma measurable_influencer_of_le {Ω : Type*} {M₀ : ℕ}
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) {s t : ℕ} (hst : s ≤ t) :
    Measurable[influencerFiltration X0 t] (X0 s) := by
  let idx : Fin (t + 1) := ⟨s, Nat.lt_succ_of_le hst⟩
  exact (measurable_pi_apply idx).comp
    (Measurable.of_comap_le (le_rfl : influencerFiltration X0 t ≤ _))

/-- McKean--Vlasov (mean-field) individual opinion process $\tilde{X}^{\mathrm{MKV}}_n(t)$
driven by the conditional public opinion `P[1_{\kappa_0 = k} X_0(t) | \mathcal{F}^0_t]`. -/
noncomputable def mkvOpinion {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ} [NeZero N]
    (P : Measure Ω) (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2) :
    ℕ → Fin N → Ω → Fin 2
  | 0, n, ω => (χ n ω).initOpinion
  | t + 1, n, ω =>
      if B t n ω = 1 then
        let p : Fin K → ℝ := fun k ↦
          (P[fun ω' ↦ if (χ 0 ω').community = k
            then opinionVal (mkvOpinion P c χ X0 B t 0 ω') else 0
            | influencerFiltration X0 t]) ω
        if opinionScore c (χ n ω) p (X0 t ω) > (χ n ω).threshold then 1 else 0
      else mkvOpinion P c χ X0 B t n ω

/-- McKean--Vlasov public opinion process
$P^{\mathrm{MKV}}_k(t) =
\mathbb{E}[\tilde{X}_0(t)\mathbf{1}_{\kappa_0 = k} \mid \mathcal{F}^0_t]$. -/
noncomputable def mkvPublicOpinion {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ} [NeZero N]
    (P : Measure Ω) (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2)
    (t : ℕ) (ω : Ω) (k : Fin K) : ℝ :=
  (P[fun ω' ↦ if (χ 0 ω').community = k
    then opinionVal (mkvOpinion P c χ X0 B t 0 ω') else 0
    | influencerFiltration X0 t]) ω

/-- Shared McKean--Vlasov approximate opinion process. -/
noncomputable def mkvApprox {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ} [NeZero N]
    (P : Measure Ω) (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2) :
    ℕ → Fin N → Ω → Fin K → ℝ :=
  fun t _ ω k ↦ mkvPublicOpinion P c χ X0 B t ω k

@[simp, grind =] lemma mkvOpinion_zero {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ} [NeZero N]
    (P : Measure Ω) (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2) (n : Fin N) (ω : Ω) :
    mkvOpinion P c χ X0 B 0 n ω = (χ n ω).initOpinion := rfl

lemma mkvPublicOpinion_def {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ} [NeZero N]
    (P : Measure Ω) (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2)
    (t : ℕ) (ω : Ω) (k : Fin K) :
    mkvPublicOpinion P c χ X0 B t ω k =
      (P[fun ω' ↦ if (χ 0 ω').community = k
        then opinionVal (mkvOpinion P c χ X0 B t 0 ω') else 0
        | influencerFiltration X0 t]) ω := rfl

lemma mkvOpinion_succ {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ} [NeZero N]
    (P : Measure Ω) (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2)
    (t : ℕ) (n : Fin N) (ω : Ω) :
    mkvOpinion P c χ X0 B (t + 1) n ω =
      if B t n ω = 1 then
        if opinionScore c (χ n ω) (mkvPublicOpinion P c χ X0 B t ω) (X0 t ω) >
            (χ n ω).threshold
        then 1 else 0
      else mkvOpinion P c χ X0 B t n ω := rfl

lemma mkvApprox_def {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ} [NeZero N]
    (P : Measure Ω) (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2) :
    mkvApprox P c χ X0 B = fun t _ ω k ↦ mkvPublicOpinion P c χ X0 B t ω k := rfl

@[simp, grind =] lemma mkvApprox_apply {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ} [NeZero N]
    (P : Measure Ω) (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2)
    (t : ℕ) (n : Fin N) (ω : Ω) :
    mkvApprox P c χ X0 B t n ω = mkvPublicOpinion P c χ X0 B t ω := rfl

/-- `approxOpinion` instantiated with `mkvApprox` coincides with `mkvOpinion`. -/
theorem approxOpinion_mkvApprox {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ} [NeZero N]
    (P : Measure Ω) (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2) :
    approxOpinion c χ X0 B (mkvApprox P c χ X0 B) = mkvOpinion P c χ X0 B := by
  funext t n ω; induction t generalizing n with
  | zero => rfl
  | succ t ih => simp only [approxOpinion_succ, mkvOpinion_succ]; rw [ih n]; rfl

theorem measurable_mkvPublicOpinion_filtration {Ω : Type*} [MeasurableSpace Ω]
    {N K M₀ : ℕ} [NeZero N] (P : Measure Ω) (c : Matrix (Fin K) (Fin K) ℝ)
    (χ : Fin N → Ω → AgentFeatures K M₀) (X0 : ℕ → Ω → Fin M₀ → Fin 2)
    (B : ℕ → Fin N → Ω → Fin 2) (t : ℕ) :
    Measurable[influencerFiltration X0 t] (mkvPublicOpinion P c χ X0 B t) := by
  let _ : MeasurableSpace Ω := influencerFiltration X0 t
  refine measurable_pi_iff.mpr fun _ ↦ ?_
  exact stronglyMeasurable_condExp.measurable

@[fun_prop] theorem measurable_mkvPublicOpinion {Ω : Type*} [MeasurableSpace Ω]
    {N K M₀ : ℕ} [NeZero N] (P : Measure Ω) (c : Matrix (Fin K) (Fin K) ℝ)
    (χ : Fin N → Ω → AgentFeatures K M₀) {X0 : ℕ → Ω → Fin M₀ → Fin 2}
    (hX0 : ∀ t, Measurable (X0 t)) (B : ℕ → Fin N → Ω → Fin 2) (t : ℕ) :
    Measurable (mkvPublicOpinion P c χ X0 B t) :=
  (measurable_mkvPublicOpinion_filtration P c χ X0 B t).mono (influencerFiltration_le hX0 t) le_rfl

@[fun_prop] theorem measurable_mkvOpinion {Ω : Type*} [MeasurableSpace Ω]
    {N K M₀ : ℕ} [NeZero N] (P : Measure Ω) (c : Matrix (Fin K) (Fin K) ℝ)
    {χ : Fin N → Ω → AgentFeatures K M₀} {X0 : ℕ → Ω → Fin M₀ → Fin 2}
    {B : ℕ → Fin N → Ω → Fin 2} (hχ : ∀ n, Measurable (χ n))
    (hX0 : ∀ t, Measurable (X0 t)) (hB : ∀ t n, Measurable (B t n)) (t : ℕ) (n : Fin N) :
    Measurable (mkvOpinion P c χ X0 B t n) := by
  rw [← approxOpinion_mkvApprox P c χ X0 B]
  exact measurable_approxOpinion c hχ hX0 hB
    (fun s _ ↦ measurable_mkvPublicOpinion P c χ hX0 B s) t n


end Approximations

end Papers.arxiv_2306_16553
