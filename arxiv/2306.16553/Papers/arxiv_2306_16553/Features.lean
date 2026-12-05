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

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.StrongLaw

import Mathlib.Probability.Independence.Integration

/-!
# Individual Features, Community Simplex, Scores, and Weight Normalization

This module formalizes binary opinion embeddings, the community sub-probability simplex, static
individual characteristic vectors, inter-agent weights, empirical community opinion proportions,
individual opinion scores, and Remark 2.1 weight-normalization asymptotics for Coculescu, Motte,
and Pham, *Opinion dynamics in communities with major influencers and implicit social influence
via mean-field approximation* (`arXiv:2306.16553v1`).

## Main declarations

* `Papers.«arxiv-2306.16553».opinionVal`, `Papers.«arxiv-2306.16553».communitySimplex`,
  `Papers.«arxiv-2306.16553».communityL1Norm`: real embedding of binary opinions in `{0, 1}`,
  the community simplex $\mathcal{S}_K$, and the $\ell_1$ norm on $\mathbb{R}^K$.
* `Papers.«arxiv-2306.16553».AgentFeatures`,
  `Papers.«arxiv-2306.16553».IsIIDFeaturesIndepInfluencers`: static individual characteristic
  vectors $\chi_n = (\xi_n, \kappa_n, c^0_n, s_n)$ with induced product Borel measurable
  structure and the standing i.i.d. / exogenous-influencer independence assumption.
* `Papers.«arxiv-2306.16553».interAgentWeight`,
  `Papers.«arxiv-2306.16553».empiricalCommunityOpinion`,
  `Papers.«arxiv-2306.16553».opinionScore`,
  `Papers.«arxiv-2306.16553».IsNormalizedAgentWeight`: inter-agent weights $\pi^N_{i,j}$,
  empirical community proportions $P^N_k(t)$, opinion scores $S^N_n(t)$, and expected / almost
  sure total-weight normalization as $N \to \infty$.

## Source correspondence

* Section 2 (`\label{sec-Model}`, lines 424--543): binary opinions, inter-agent weights
  `\eqref{eq-pi}`, score `\eqref{eq-score}`, simplex $\mathcal{S}_K$, Definition 2.1
  (`\label{def:features}`), Assumption 2.1, and Remark 2.1.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_16553

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

/-! ### Binary opinion values, community simplex, and $\ell_1$ norm -/

section OpinionAndSimplex

/-- Real value in `{0, 1}` associated with a binary opinion in `Fin 2`. -/
def opinionVal (x : Fin 2) : ℝ := (x : ℕ)

lemma opinionVal_def (x : Fin 2) : opinionVal x = (x : ℕ) := rfl
@[simp, grind =] lemma opinionVal_zero : opinionVal 0 = 0 := by simp [opinionVal]
@[simp, grind =] lemma opinionVal_one : opinionVal 1 = 1 := by simp [opinionVal]
lemma opinionVal_nonneg (x : Fin 2) : 0 ≤ opinionVal x := Nat.cast_nonneg x
lemma opinionVal_le_one (x : Fin 2) : opinionVal x ≤ 1 := by fin_cases x <;> simp

lemma opinionVal_mem_Icc (x : Fin 2) : opinionVal x ∈ Set.Icc 0 1 :=
  ⟨opinionVal_nonneg x, opinionVal_le_one x⟩

@[simp, grind =] lemma opinionVal_sq (x : Fin 2) : opinionVal x ^ 2 = opinionVal x := by
  fin_cases x <;> simp

@[simp, grind =] lemma opinionVal_eq_one_iff {x : Fin 2} : opinionVal x = 1 ↔ x = 1 := by
  fin_cases x <;> simp

@[simp, grind =] lemma opinionVal_eq_zero_iff {x : Fin 2} : opinionVal x = 0 ↔ x = 0 := by
  fin_cases x <;> simp

lemma abs_opinionVal_sub_eq (x y : Fin 2) :
    |opinionVal x - opinionVal y| = if x = y then 0 else 1 := by
  fin_cases x <;> fin_cases y <;> simp

lemma abs_opinionVal_sub_le_one (x y : Fin 2) : |opinionVal x - opinionVal y| ≤ 1 := by
  rw [abs_opinionVal_sub_eq]; split_ifs <;> norm_num

@[fun_prop] lemma measurable_opinionVal : Measurable opinionVal := .of_discrete

/-- The $\ell_1$ norm $\sum_{k=1}^K |v_k|$ on community vectors `Fin K → ℝ`. -/
def communityL1Norm {K : ℕ} (v : Fin K → ℝ) : ℝ := ∑ k : Fin K, |v k|

lemma communityL1Norm_def {K : ℕ} (v : Fin K → ℝ) :
    communityL1Norm v = ∑ k : Fin K, |v k| := rfl

lemma communityL1Norm_nonneg {K : ℕ} (v : Fin K → ℝ) : 0 ≤ communityL1Norm v :=
  Finset.sum_nonneg fun k _ ↦ abs_nonneg (v k)

@[simp, grind =] lemma communityL1Norm_zero (K : ℕ) :
    communityL1Norm (0 : Fin K → ℝ) = 0 := by simp [communityL1Norm]

@[simp, grind =] lemma communityL1Norm_eq_zero_iff {K : ℕ} {v : Fin K → ℝ} :
    communityL1Norm v = 0 ↔ v = 0 := by
  rw [communityL1Norm_def, Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ abs_nonneg (v k))]
  simp [funext_iff]

@[simp, grind =] lemma communityL1Norm_neg {K : ℕ} (v : Fin K → ℝ) :
    communityL1Norm (-v) = communityL1Norm v := by simp [communityL1Norm]

lemma communityL1Norm_sub_comm {K : ℕ} (u v : Fin K → ℝ) :
    communityL1Norm (u - v) = communityL1Norm (v - u) := by
  simp only [communityL1Norm_def, Pi.sub_apply, abs_sub_comm]

lemma communityL1Norm_add_le {K : ℕ} (u v : Fin K → ℝ) :
    communityL1Norm (u + v) ≤ communityL1Norm u + communityL1Norm v := by
  simpa only [communityL1Norm_def, Pi.add_apply, ← Finset.sum_add_distrib] using
    Finset.sum_le_sum fun k _ ↦ abs_add_le (u k) (v k)

lemma communityL1Norm_sub_le {K : ℕ} (u v w : Fin K → ℝ) :
    communityL1Norm (u - w) ≤ communityL1Norm (u - v) + communityL1Norm (v - w) := by
  have h : u - w = (u - v) + (v - w) := by abel
  rw [h]; exact communityL1Norm_add_le (u - v) (v - w)

lemma communityL1Norm_smul {K : ℕ} (a : ℝ) (v : Fin K → ℝ) :
    communityL1Norm (a • v) = |a| * communityL1Norm v := by
  simp only [communityL1Norm_def, Pi.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]

/-- Cauchy--Schwarz bound comparing the $\ell_1$ norm on `Fin K → ℝ` with the Euclidean norm. -/
theorem communityL1Norm_le_sqrt_mul_sqrt_sum_sq {K : ℕ} (v : Fin K → ℝ) :
    communityL1Norm v ≤ Real.sqrt K * Real.sqrt (∑ k : Fin K, v k ^ 2) := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin K))
    (fun _ ↦ (1 : ℝ)) (fun k ↦ |v k|)
  simpa [communityL1Norm_def] using hcs

/-- The community sub-probability simplex
$\mathcal{S}_K = \{p \in [0, 1]^K \mid \sum_{k=1}^K p_k \le 1\}$. -/
def communitySimplex (K : ℕ) : Set (Fin K → ℝ) :=
  {p | (∀ k, 0 ≤ p k) ∧ ∑ k, p k ≤ 1}

lemma communitySimplex_def (K : ℕ) :
    communitySimplex K = {p | (∀ k, 0 ≤ p k) ∧ ∑ k, p k ≤ 1} := rfl

@[simp, grind =] lemma mem_communitySimplex_iff {K : ℕ} {p : Fin K → ℝ} :
    p ∈ communitySimplex K ↔ (∀ k, 0 ≤ p k) ∧ ∑ k, p k ≤ 1 := Iff.rfl

/-- Every coordinate of a vector in `communitySimplex K` is at most `1`. -/
theorem coord_le_one_of_mem_communitySimplex {K : ℕ} {p : Fin K → ℝ}
    (hp : p ∈ communitySimplex K) (k : Fin K) : p k ≤ 1 :=
  (Finset.single_le_sum (fun j _ ↦ hp.1 j) (Finset.mem_univ k)).trans hp.2

/-- Membership in `communitySimplex K` is equivalent to coordinatewise membership in `[0, 1]`
together with total sum at most `1`. -/
theorem mem_communitySimplex_iff_mem_Icc {K : ℕ} {p : Fin K → ℝ} :
    p ∈ communitySimplex K ↔ (∀ k, p k ∈ Set.Icc 0 1) ∧ ∑ k, p k ≤ 1 :=
  ⟨fun hp ↦ ⟨fun k ↦ ⟨hp.1 k, coord_le_one_of_mem_communitySimplex hp k⟩, hp.2⟩,
    fun hp ↦ ⟨fun k ↦ (hp.1 k).1, hp.2⟩⟩

lemma zero_mem_communitySimplex (K : ℕ) : (0 : Fin K → ℝ) ∈ communitySimplex K := by
  simp [communitySimplex]

/-- Any two vectors in `communitySimplex K` have $\ell_1$ distance at most `2`. -/
theorem l1Dist_le_two_of_mem_communitySimplex {K : ℕ} {p q : Fin K → ℝ}
    (hp : p ∈ communitySimplex K) (hq : q ∈ communitySimplex K) :
    ∑ k : Fin K, |p k - q k| ≤ 2 := by
  calc
    ∑ k : Fin K, |p k - q k| ≤ ∑ k : Fin K, (|p k| + |q k|) :=
      Finset.sum_le_sum fun k _ ↦ abs_sub (p k) (q k)
    _ = (∑ k : Fin K, p k) + ∑ k : Fin K, q k := by
      rw [Finset.sum_add_distrib]
      congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ abs_of_nonneg ?_
      · exact hp.1 k
      · exact hq.1 k
    _ ≤ 1 + 1 := add_le_add hp.2 hq.2
    _ = 2 := by norm_num

/-- The community simplex `communitySimplex K` is convex. -/
theorem convex_communitySimplex (K : ℕ) : Convex ℝ (communitySimplex K) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun k ↦ add_nonneg (mul_nonneg ha (hp.1 k)) (mul_nonneg hb (hq.1 k)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  calc
    a * ∑ k, p k + b * ∑ k, q k ≤ a * 1 + b * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hp.2 ha) (mul_le_mul_of_nonneg_left hq.2 hb)
    _ = 1 := by linear_combination hab

/-- The community simplex `communitySimplex K` is compact in `Fin K → ℝ`. -/
theorem isCompact_communitySimplex (K : ℕ) : IsCompact (communitySimplex K) := by
  have heq : communitySimplex K =
      (Set.univ.pi fun _ : Fin K ↦ Set.Icc (0 : ℝ) 1) ∩ {p | ∑ k, p k ≤ 1} := by
    ext p
    simp only [mem_communitySimplex_iff_mem_Icc, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
      forall_const, Set.mem_ofPred_eq]
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
    (isClosed_le (continuous_finsetSum _ fun k _ ↦ continuous_apply k) continuous_const)

end OpinionAndSimplex

/-! ### Individual features and i.i.d. feature assumption -/

section AgentFeatures

/-- Static characteristic features $(\xi_n, \kappa_n, c^0_n, s_n)$ of an individual in a
population partitioned into `K` communities with `M₀` major influencers. -/
@[ext]
structure AgentFeatures (K M₀ : ℕ) where
  /-- Initial binary opinion $\xi_n \in \{0, 1\}$ at time `0`. -/
  initOpinion : Fin 2
  /-- Community class $\kappa_n \in \{0, \dots, K - 1\}$ of the individual. -/
  community : Fin K
  /-- Vector $c^0_n \in \mathbb{R}^{M_0}$ of influence weights assigned to the major influencers. -/
  influencerWeight : Fin M₀ → ℝ
  /-- Personal adoption threshold $s_n \in \mathbb{R}$ of the individual. -/
  threshold : ℝ

/-- Canonical coordinate equivalence between `AgentFeatures K M₀` and
`Fin 2 × Fin K × (Fin M₀ → ℝ) × ℝ`. -/
def AgentFeatures.equivCoords (K M₀ : ℕ) :
    AgentFeatures K M₀ ≃ Fin 2 × Fin K × (Fin M₀ → ℝ) × ℝ where
  toFun f := (f.initOpinion, f.community, f.influencerWeight, f.threshold)
  invFun q := ⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩
  left_inv f := by cases f; rfl
  right_inv q := by rcases q with ⟨_, _, _, _⟩; rfl

@[simp, grind =] lemma AgentFeatures.equivCoords_apply {K M₀ : ℕ} (f : AgentFeatures K M₀) :
    AgentFeatures.equivCoords K M₀ f =
      (f.initOpinion, f.community, f.influencerWeight, f.threshold) := rfl

@[simp, grind =] lemma AgentFeatures.equivCoords_symm_apply {K M₀ : ℕ}
    (q : Fin 2 × Fin K × (Fin M₀ → ℝ) × ℝ) :
    (AgentFeatures.equivCoords K M₀).symm q = ⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩ := rfl

/-- Product Borel measurable structure on `AgentFeatures K M₀` induced by
`AgentFeatures.equivCoords`. -/
instance (K M₀ : ℕ) : MeasurableSpace (AgentFeatures K M₀) :=
  MeasurableSpace.comap (AgentFeatures.equivCoords K M₀) inferInstance

/-- Canonical measurable equivalence between `AgentFeatures K M₀` and its coordinate space. -/
def AgentFeatures.measurableEquivCoords (K M₀ : ℕ) :
    AgentFeatures K M₀ ≃ᵐ Fin 2 × Fin K × (Fin M₀ → ℝ) × ℝ where
  toEquiv := AgentFeatures.equivCoords K M₀
  measurable_toFun := comap_measurable _
  measurable_invFun := by
    intro s hs; rcases hs with ⟨t, ht, hts⟩
    have hpre : (AgentFeatures.equivCoords K M₀).symm ⁻¹' s = t := by
      ext q; rw [Set.mem_preimage, ← hts, Set.mem_preimage]; simp
    rwa [hpre]

@[simp] lemma AgentFeatures.coe_measurableEquivCoords (K M₀ : ℕ) :
    ⇑(AgentFeatures.measurableEquivCoords K M₀) = AgentFeatures.equivCoords K M₀ := rfl

@[simp] lemma AgentFeatures.measurableEquivCoords_symm_apply {K M₀ : ℕ}
    (q : Fin 2 × Fin K × (Fin M₀ → ℝ) × ℝ) :
    (AgentFeatures.measurableEquivCoords K M₀).symm q = ⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩ := rfl

instance (K M₀ : ℕ) : MeasurableSingletonClass (AgentFeatures K M₀) := by
  refine ⟨fun f ↦ ?_⟩
  have heq : ({f} : Set (AgentFeatures K M₀)) =
      (AgentFeatures.measurableEquivCoords K M₀) ⁻¹'
        {AgentFeatures.equivCoords K M₀ f} := by
    ext g
    simp only [Set.mem_singleton_iff, Set.mem_preimage, AgentFeatures.coe_measurableEquivCoords]
    exact ⟨fun h ↦ h ▸ rfl, fun h ↦ (AgentFeatures.equivCoords K M₀).injective h⟩
  rw [heq]; exact (AgentFeatures.measurableEquivCoords K M₀).measurable (measurableSet_singleton _)

@[fun_prop] lemma AgentFeatures.measurable_initOpinion {K M₀ : ℕ} :
    Measurable (@AgentFeatures.initOpinion K M₀) :=
  measurable_fst.comp (AgentFeatures.measurableEquivCoords K M₀).measurable

@[fun_prop] lemma AgentFeatures.measurable_community {K M₀ : ℕ} :
    Measurable (@AgentFeatures.community K M₀) :=
  (measurable_fst.comp measurable_snd).comp (AgentFeatures.measurableEquivCoords K M₀).measurable

@[fun_prop] lemma AgentFeatures.measurable_influencerWeight {K M₀ : ℕ} :
    Measurable (@AgentFeatures.influencerWeight K M₀) :=
  (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp
    (AgentFeatures.measurableEquivCoords K M₀).measurable

@[fun_prop] lemma AgentFeatures.measurable_influencerWeight_apply {K M₀ : ℕ} (m : Fin M₀) :
    Measurable (fun f : AgentFeatures K M₀ ↦ f.influencerWeight m) :=
  (measurable_pi_apply m).comp AgentFeatures.measurable_influencerWeight

@[fun_prop] lemma AgentFeatures.measurable_threshold {K M₀ : ℕ} :
    Measurable (@AgentFeatures.threshold K M₀) :=
  (measurable_snd.comp (measurable_snd.comp measurable_snd)).comp
    (AgentFeatures.measurableEquivCoords K M₀).measurable

@[fun_prop] lemma AgentFeatures.measurable_mk {α : Type*} [MeasurableSpace α] {K M₀ : ℕ}
    {ξ : α → Fin 2} {κ : α → Fin K} {c0 : α → Fin M₀ → ℝ} {s : α → ℝ}
    (hξ : Measurable ξ) (hκ : Measurable κ) (hc0 : Measurable c0) (hs : Measurable s) :
    Measurable (fun a ↦ AgentFeatures.mk (ξ a) (κ a) (c0 a) (s a)) :=
  (AgentFeatures.measurableEquivCoords K M₀).symm.measurable.comp
    (hξ.prodMk (hκ.prodMk (hc0.prodMk hs)))

/-- Standing i.i.d. and exogenous-independence assumption on individual feature vectors `χ` and
the major influencer opinion process `X0`. -/
def IsIIDFeaturesIndepInfluencers {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ}
    (P : Measure Ω) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) : Prop :=
  (∀ i, Measurable (χ i)) ∧ (∀ t, Measurable (X0 t)) ∧ iIndepFun χ P ∧
  (∀ i j, IdentDistrib (χ i) (χ j) P P) ∧
  IndepFun (fun ω i ↦ χ i ω) (fun ω t ↦ X0 t ω) P

lemma isIIDFeaturesIndepInfluencers_def {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ}
    (P : Measure Ω) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) :
    IsIIDFeaturesIndepInfluencers P χ X0 ↔
      (∀ i, Measurable (χ i)) ∧ (∀ t, Measurable (X0 t)) ∧ iIndepFun χ P ∧
      (∀ i j, IdentDistrib (χ i) (χ j) P P) ∧
      IndepFun (fun ω i ↦ χ i ω) (fun ω t ↦ X0 t ω) P := Iff.rfl

end AgentFeatures

/-! ### Inter-agent weights, empirical community opinion, scores, and weight normalization -/

section ScoresAndWeights

/-- Random inter-agent weight $\pi^N_{i,j} = \frac{1}{N} c_{\kappa_i, \kappa_j}$ assigned by
agent `i` to agent `j`. -/
def interAgentWeight {Ω : Type*} {N K M₀ : ℕ}
    (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (i j : Fin N) (ω : Ω) : ℝ :=
  (N : ℝ)⁻¹ * c (χ i ω).community (χ j ω).community

lemma interAgentWeight_def {Ω : Type*} {N K M₀ : ℕ}
    (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (i j : Fin N) (ω : Ω) :
    interAgentWeight c χ i j ω = (N : ℝ)⁻¹ * c (χ i ω).community (χ j ω).community := rfl

@[fun_prop] lemma measurable_interAgentWeight {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ}
    (c : Matrix (Fin K) (Fin K) ℝ) {χ : Fin N → Ω → AgentFeatures K M₀}
    (hχ : ∀ n, Measurable (χ n)) (i j : Fin N) :
    Measurable (interAgentWeight c χ i j) :=
  measurable_const.mul ((Measurable.of_discrete (f := fun p : Fin K × Fin K ↦ c p.1 p.2)).comp
    ((AgentFeatures.measurable_community.comp (hχ i)).prodMk
      (AgentFeatures.measurable_community.comp (hχ j))))

/-- Empirical proportion $P^N_k = \frac{1}{N} \sum_{i=1}^N X_i \mathbf{1}_{\kappa_i = k}$ of
individuals belonging to community `k` and holding opinion `1`. -/
def empiricalCommunityOpinion {Ω : Type*} {N K : ℕ}
    (κ : Fin N → Ω → Fin K) (X : Fin N → Ω → Fin 2) (ω : Ω) (k : Fin K) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, if κ i ω = k then opinionVal (X i ω) else 0

lemma empiricalCommunityOpinion_def {Ω : Type*} {N K : ℕ}
    (κ : Fin N → Ω → Fin K) (X : Fin N → Ω → Fin 2) (ω : Ω) (k : Fin K) :
    empiricalCommunityOpinion κ X ω k =
      (N : ℝ)⁻¹ * ∑ i : Fin N, if κ i ω = k then opinionVal (X i ω) else 0 := rfl

/-- Summing `empiricalCommunityOpinion κ X ω k` over all communities `k` recovers the overall
population average of opinion `1`. -/
theorem sum_empiricalCommunityOpinion_eq {Ω : Type*} {N K : ℕ}
    (κ : Fin N → Ω → Fin K) (X : Fin N → Ω → Fin 2) (ω : Ω) :
    ∑ k : Fin K, empiricalCommunityOpinion κ X ω k =
      (N : ℝ)⁻¹ * ∑ i : Fin N, opinionVal (X i ω) := by
  simp only [empiricalCommunityOpinion_def, ← Finset.mul_sum]
  rw [Finset.sum_comm]; simp

/-- The empirical community opinion vector always lies in `communitySimplex K`. -/
theorem empiricalCommunityOpinion_mem_communitySimplex {Ω : Type*} {N K : ℕ}
    (κ : Fin N → Ω → Fin K) (X : Fin N → Ω → Fin 2) (ω : Ω) :
    empiricalCommunityOpinion κ X ω ∈ communitySimplex K := by
  refine ⟨fun k ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact opinionVal_nonneg _; exact le_rfl]), ?_⟩
  rw [sum_empiricalCommunityOpinion_eq]
  by_cases hN : N = 0
  · subst hN; simp
  · calc
      (N : ℝ)⁻¹ * ∑ i : Fin N, opinionVal (X i ω) ≤
          (N : ℝ)⁻¹ * ∑ _i : Fin N, (1 : ℝ) := by gcongr with i; exact opinionVal_le_one _
      _ = 1 := by simp [inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr hN)]

@[fun_prop] lemma measurable_empiricalCommunityOpinion_apply {Ω : Type*} [MeasurableSpace Ω]
    {N K : ℕ} {κ : Fin N → Ω → Fin K} {X : Fin N → Ω → Fin 2}
    (hκ : ∀ i, Measurable (κ i)) (hX : ∀ i, Measurable (X i)) (k : Fin K) :
    Measurable (fun ω ↦ empiricalCommunityOpinion κ X ω k) :=
  measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
    Measurable.ite (measurableSet_eq_fun (hκ i) measurable_const)
      (measurable_opinionVal.comp (hX i)) measurable_const)

/-- Measurability of `ω ↦ empiricalCommunityOpinion κ X ω`. -/
@[fun_prop] theorem measurable_empiricalCommunityOpinion {Ω : Type*} [MeasurableSpace Ω] {N K : ℕ}
    {κ : Fin N → Ω → Fin K} {X : Fin N → Ω → Fin 2}
    (hκ : ∀ i, Measurable (κ i)) (hX : ∀ i, Measurable (X i)) :
    Measurable (empiricalCommunityOpinion κ X) :=
  measurable_pi_iff.mpr (measurable_empiricalCommunityOpinion_apply hκ hX)

/-- Opinion score $c_{\kappa_n} \cdot p + c^0_n \cdot x^0$ computed by an individual with features
`f` given community opinion proportions `p` and major influencer opinions `x0`. -/
def opinionScore {K M₀ : ℕ}
    (c : Matrix (Fin K) (Fin K) ℝ) (f : AgentFeatures K M₀)
    (p : Fin K → ℝ) (x0 : Fin M₀ → Fin 2) : ℝ :=
  (∑ l : Fin K, c f.community l * p l) +
    ∑ m : Fin M₀, f.influencerWeight m * opinionVal (x0 m)

lemma opinionScore_def {K M₀ : ℕ}
    (c : Matrix (Fin K) (Fin K) ℝ) (f : AgentFeatures K M₀)
    (p : Fin K → ℝ) (x0 : Fin M₀ → Fin 2) :
    opinionScore c f p x0 =
      (∑ l : Fin K, c f.community l * p l) +
        ∑ m : Fin M₀, f.influencerWeight m * opinionVal (x0 m) := rfl

@[fun_prop] lemma measurable_opinionScore {α : Type*} [MeasurableSpace α] {K M₀ : ℕ}
    (c : Matrix (Fin K) (Fin K) ℝ) {f : α → AgentFeatures K M₀}
    {p : α → Fin K → ℝ} {x0 : α → Fin M₀ → Fin 2}
    (hf : Measurable f) (hp : Measurable p) (hx0 : Measurable x0) :
    Measurable (fun a ↦ opinionScore c (f a) (p a) (x0 a)) :=
  (Finset.measurable_sum _ fun l _ ↦
    ((Measurable.of_discrete (f := fun k : Fin K ↦ c k l)).comp
      (AgentFeatures.measurable_community.comp hf)).mul ((measurable_pi_apply l).comp hp)).add
    (Finset.measurable_sum _ fun m _ ↦
      ((AgentFeatures.measurable_influencerWeight_apply m).comp hf).mul
        (measurable_opinionVal.comp ((measurable_pi_apply m).comp hx0)))

/-- Evaluating `opinionScore` at the empirical community opinion vector coincides with the direct
weighted sum over all `N` peers via `interAgentWeight`. -/
theorem opinionScore_empiricalCommunityOpinion_eq {Ω : Type*} {N K M₀ : ℕ}
    (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X : Fin N → Ω → Fin 2) (X0 : ℕ → Ω → Fin M₀ → Fin 2)
    (t : ℕ) (n : Fin N) (ω : Ω) :
    opinionScore c (χ n ω)
        (empiricalCommunityOpinion (fun i ω' ↦ (χ i ω').community) X ω) (X0 t ω) =
      (∑ j : Fin N, interAgentWeight c χ n j ω * opinionVal (X j ω)) +
        ∑ m : Fin M₀, (χ n ω).influencerWeight m * opinionVal (X0 t ω m) := by
  rw [opinionScore_def]; congr 1
  simp only [empiricalCommunityOpinion_def, interAgentWeight_def, ← mul_assoc, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsum : (∑ x : Fin K, c (χ n ω).community x * (N : ℝ)⁻¹ *
      if (χ j ω).community = x then opinionVal (X j ω) else 0) =
      ∑ x : Fin K, if (χ j ω).community = x then
        c (χ n ω).community x * (N : ℝ)⁻¹ * opinionVal (X j ω) else 0 :=
    Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
  rw [hsum, Finset.sum_ite_eq]; simp [mul_comm]

/-- Weight-normalization condition $\sum_{k=1}^K \mu_k c_{\kappa_i, k} + \sum_{m=1}^{M_0} c^0_{i,m}
= 1$ almost surely, where $\mu_k = \mathbb{P}(\kappa_0 = k)$ is the community mass of `f₀`. -/
def IsNormalizedAgentWeight {Ω : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    (P : Measure Ω) (c : Matrix (Fin K) (Fin K) ℝ)
    (f₀ fᵢ : Ω → AgentFeatures K M₀) : Prop :=
  ∀ᵐ ω ∂P,
    (∑ k : Fin K, P.real {ω' | (f₀ ω').community = k} * c (fᵢ ω).community k) +
      ∑ m : Fin M₀, (fᵢ ω).influencerWeight m = 1

lemma isNormalizedAgentWeight_def {Ω : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    (P : Measure Ω) (c : Matrix (Fin K) (Fin K) ℝ)
    (f₀ fᵢ : Ω → AgentFeatures K M₀) :
    IsNormalizedAgentWeight P c f₀ fᵢ ↔
      ∀ᵐ ω ∂P,
        (∑ k : Fin K, P.real {ω' | (f₀ ω').community = k} * c (fᵢ ω).community k) +
          ∑ m : Fin M₀, (fᵢ ω).influencerWeight m = 1 := Iff.rfl

private lemma integrable_of_fin_dom {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} [IsFiniteMeasure P] (g : ι → ℝ) {κ : Ω → ι} (hκ : Measurable κ) :
    Integrable (fun ω ↦ g (κ ω)) P := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  refine Integrable.of_bound ((Measurable.of_discrete (f := g)).comp hκ).aestronglyMeasurable
    (∑ a : ι, |g a|) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun a _ ↦ abs_nonneg (g a)) (Finset.mem_univ (κ ω))

private lemma integral_matrix_community_of_indep {Ω : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (c : Matrix (Fin K) (Fin K) ℝ)
    {f g h₀ : Ω → AgentFeatures K M₀}
    (hf : Measurable f) (hg : Measurable g) (hh₀ : Measurable h₀)
    (hindep : IndepFun f g P) (hident : IdentDistrib g h₀ P P) :
    ∫ ω, c (f ω).community (g ω).community ∂P =
      ∫ ω, (∑ k : Fin K, P.real {ω' | (h₀ ω').community = k} * c (f ω).community k) ∂P := by
  have hexpand (ω : Ω) : c (f ω).community (g ω).community = ∑ k : Fin K, c (f ω).community k *
      ({ω' : Ω | (g ω').community = k}.indicator (fun _ ↦ (1 : ℝ)) ω) := by
    simp [Set.indicator]
  simp_rw [hexpand]
  rw [integral_finsetSum _ fun k _ ↦ ?_, integral_finsetSum _ fun k _ ↦ ?_]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hc_m : Measurable (fun a : AgentFeatures K M₀ ↦ c a.community k) :=
      (Measurable.of_discrete (f := fun l ↦ c l k)).comp AgentFeatures.measurable_community
    have hi_m : Measurable (fun a : AgentFeatures K M₀ ↦ if a.community = k then (1 : ℝ) else 0) :=
      (Measurable.of_discrete (f := fun l : Fin K ↦ if l = k then (1 : ℝ) else 0)).comp
        AgentFeatures.measurable_community
    have hmul_fun :
        ∫ ω, c (f ω).community k *
            ((fun a : AgentFeatures K M₀ ↦ if a.community = k then (1 : ℝ) else 0) ∘ g) ω ∂P =
          (∫ ω, c (f ω).community k ∂P) *
            ∫ ω, ((fun a : AgentFeatures K M₀ ↦ if a.community = k then (1 : ℝ) else 0) ∘ g) ω
              ∂P := by
      simpa [Function.comp_def] using
        (hindep.comp hc_m hi_m).integral_mul_eq_mul_integral
          (hc_m.comp hf).aestronglyMeasurable (hi_m.comp hg).aestronglyMeasurable
    have h_ind_eq : (fun ω ↦ {ω' : Ω | (g ω').community = k}.indicator (fun _ ↦ (1 : ℝ)) ω) =
        (fun a : AgentFeatures K M₀ ↦ if a.community = k then (1 : ℝ) else 0) ∘ g := by
      ext ω; simp [Set.indicator]
    have hmul_ind :
        ∫ ω, c (f ω).community k *
            {ω' : Ω | (g ω').community = k}.indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
          (∫ ω, c (f ω).community k ∂P) *
            ∫ ω, ((fun a : AgentFeatures K M₀ ↦ if a.community = k then (1 : ℝ) else 0) ∘ g) ω
              ∂P := by simpa only [h_ind_eq] using hmul_fun
    have hm_g : MeasurableSet {ω' : Ω | (g ω').community = k} :=
      measurableSet_eq_fun (AgentFeatures.measurable_community.comp hg) measurable_const
    have hm_h : MeasurableSet {a : AgentFeatures K M₀ | a.community = k} :=
      measurableSet_eq_fun AgentFeatures.measurable_community measurable_const
    have hprob :
        ∫ ω, ((fun a : AgentFeatures K M₀ ↦ if a.community = k then (1 : ℝ) else 0) ∘ g) ω ∂P =
          P.real {ω' | (h₀ ω').community = k} := by
      rw [← h_ind_eq]
      simpa [smul_eq_mul] using (integral_indicator_const (1 : ℝ) hm_g).trans <| by
        have hmap := congrArg (fun μ : Measure (AgentFeatures K M₀) ↦
          μ.real {a | a.community = k}) hident.map_eq
        simp only [smul_eq_mul, mul_one]
        rwa [map_measureReal_apply hg hm_h, map_measureReal_apply hh₀ hm_h] at hmap
    rw [hmul_ind, hprob, mul_comm, ← integral_const_mul]
  · exact (integrable_of_fin_dom (fun l ↦ c l k)
      (AgentFeatures.measurable_community.comp hf)).const_mul _
  · refine Integrable.of_bound ?_ (∑ l : Fin K, |c l k|) (Eventually.of_forall fun ω ↦ ?_)
    · exact (((Measurable.of_discrete (f := fun l ↦ c l k)).comp
        (AgentFeatures.measurable_community.comp hf)).mul (measurable_const.indicator
          (measurableSet_eq_fun (AgentFeatures.measurable_community.comp hg)
            measurable_const))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      have h1 : |{ω' : Ω | (g ω').community = k}.indicator (fun _ ↦ (1 : ℝ)) ω| ≤ 1 := by
        simp only [Set.indicator]; split_ifs <;> norm_num
      exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans <| by
        rw [mul_one]
        have hf_le : |c (f ω).community k| ≤ ∑ l : Fin K, |c l k| :=
          Finset.single_le_sum (fun l _ ↦ abs_nonneg (c l k)) (Finset.mem_univ _)
        exact hf_le

/-- Under i.i.d. agent features satisfying `IsNormalizedAgentWeight`, the expected total weight of
agent `i` in a population of size `N ≥ 1` equals
$1 + \frac{1}{N}\mathbb{E}[c_{\kappa_i, \kappa_i} - \sum_k \mu_k c_{\kappa_i, k}]$. -/
theorem integral_totalWeight_eq {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ} [NeZero N]
    (P : Measure Ω) [IsProbabilityMeasure P] (c : Matrix (Fin K) (Fin K) ℝ)
    (χ : Fin N → Ω → AgentFeatures K M₀) (hχ_meas : ∀ j, Measurable (χ j))
    (hχ_indep : iIndepFun χ P) (hχ_ident : ∀ j₁ j₂, IdentDistrib (χ j₁) (χ j₂) P P)
    (i : Fin N) (hnorm : IsNormalizedAgentWeight P c (χ i) (χ i)) :
    ∫ ω, ((∑ j : Fin N, interAgentWeight c χ i j ω) +
        ∑ m : Fin M₀, (χ i ω).influencerWeight m) ∂P =
      1 + (N : ℝ)⁻¹ * ∫ ω, (c (χ i ω).community (χ i ω).community -
        ∑ k : Fin K, P.real {ω' | (χ i ω').community = k} * c (χ i ω).community k) ∂P := by
  let g : Ω → ℝ := fun ω ↦
    ∑ k : Fin K, P.real {ω' | (χ i ω').community = k} * c (χ i ω).community k
  have hg_int : Integrable g P := integrable_finsetSum _ fun k _ ↦
    (integrable_of_fin_dom (fun l ↦ c l k)
      (AgentFeatures.measurable_community.comp (hχ_meas i))).const_mul _
  have hc0_ae : (fun ω ↦ ∑ m : Fin M₀, (χ i ω).influencerWeight m) =ᵐ[P] fun ω ↦ 1 - g ω := by
    filter_upwards [hnorm] with ω hω; linarith
  have hc0_int : Integrable (fun ω ↦ ∑ m : Fin M₀, (χ i ω).influencerWeight m) P :=
    ((integrable_const 1).sub hg_int).congr hc0_ae.symm
  have hpi_int (j : Fin N) : Integrable (interAgentWeight c χ i j) P :=
    (integrable_of_fin_dom (fun p : Fin K × Fin K ↦ c p.1 p.2)
      ((AgentFeatures.measurable_community.comp (hχ_meas i)).prodMk
        (AgentFeatures.measurable_community.comp (hχ_meas j)))).const_mul (N : ℝ)⁻¹
  have hdiag_int : Integrable (fun ω ↦ c (χ i ω).community (χ i ω).community) P :=
    integrable_of_fin_dom (fun l : Fin K ↦ c l l)
      (AgentFeatures.measurable_community.comp (hχ_meas i))
  rw [integral_add (integrable_finsetSum _ fun j _ ↦ hpi_int j) hc0_int,
    integral_finsetSum _ fun j _ ↦ hpi_int j,
    integral_congr_ae hc0_ae, integral_sub (integrable_const 1) hg_int,
    integral_const, probReal_univ, smul_eq_mul, mul_one, integral_sub hdiag_int hg_int]
  have hterm (j : Fin N) :
      ∫ ω, interAgentWeight c χ i j ω ∂P =
        if j = i then (N : ℝ)⁻¹ * ∫ ω, c (χ i ω).community (χ i ω).community ∂P
        else (N : ℝ)⁻¹ * ∫ ω, g ω ∂P := by
    rw [show interAgentWeight c χ i j = fun ω ↦ (N : ℝ)⁻¹ * c (χ i ω).community (χ j ω).community
      from rfl, integral_const_mul]
    split_ifs with hji
    · subst hji; rfl
    · rw [integral_matrix_community_of_indep c (hχ_meas i) (hχ_meas j) (hχ_meas i)
        (hχ_indep.indepFun (Ne.symm hji)) (hχ_ident j i)]
  simp_rw [hterm]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have herase :
      (∑ x ∈ Finset.univ.erase i,
          if x = i then (N : ℝ)⁻¹ * ∫ ω, c (χ i ω).community (χ i ω).community ∂P
          else (N : ℝ)⁻¹ * ∫ ω, g ω ∂P) =
        ((N : ℝ) - 1) * ((N : ℝ)⁻¹ * ∫ ω, g ω ∂P) := by
    rw [Finset.sum_congr rfl fun x hx ↦ ite_eq_right (Finset.ne_of_mem_erase hx),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
      nsmul_eq_mul, Nat.cast_sub (Nat.pos_of_ne_zero (NeZero.ne N)), Nat.cast_one]
  rw [herase, ite_eq_left rfl]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  field_simp [hN0]; ring

/-- Along an infinite i.i.d. feature sequence $(\chi_n)_{n \in \mathbb{N}}$ satisfying
`IsNormalizedAgentWeight`, the expected total weight of agent `i` converges to `1` as
$N \to \infty$. -/
theorem tendsto_integral_totalWeight_one {Ω : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (c : Matrix (Fin K) (Fin K) ℝ)
    (χ : ℕ → Ω → AgentFeatures K M₀) (hχ_meas : ∀ n, Measurable (χ n))
    (hχ_indep : iIndepFun χ P) (hχ_ident : ∀ n, IdentDistrib (χ n) (χ 0) P P)
    (i : ℕ) (hnorm : IsNormalizedAgentWeight P c (χ 0) (χ i)) :
    Tendsto (fun N : ℕ ↦ ∫ ω,
        ((N : ℝ)⁻¹ * (∑ j ∈ Finset.range N, c (χ i ω).community (χ j ω).community) +
          ∑ m : Fin M₀, (χ i ω).influencerWeight m) ∂P)
      atTop (𝓝 1) := by
  have hnorm_i : IsNormalizedAgentWeight P c (χ i) (χ i) := by
    have hprob (k : Fin K) :
        P.real {ω' | (χ i ω').community = k} = P.real {ω' | (χ 0 ω').community = k} := by
      have hm : MeasurableSet {a : AgentFeatures K M₀ | a.community = k} :=
        measurableSet_eq_fun AgentFeatures.measurable_community measurable_const
      have hmap := congrArg (fun μ : Measure (AgentFeatures K M₀) ↦
        μ.real {a | a.community = k}) (hχ_ident i).map_eq
      rwa [map_measureReal_apply (hχ_meas i) hm, map_measureReal_apply (hχ_meas 0) hm] at hmap
    simpa only [IsNormalizedAgentWeight, hprob] using hnorm
  let err : ℝ := ∫ ω, (c (χ i ω).community (χ i ω).community -
    ∑ k : Fin K, P.real {ω' | (χ i ω').community = k} * c (χ i ω).community k) ∂P
  have htend : Tendsto (fun N : ℕ ↦ 1 + (N : ℝ)⁻¹ * err) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const err)
  refine htend.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop i] with N hNi
  let _ : NeZero N := ⟨(Nat.zero_le i |>.trans_lt hNi).ne'⟩
  let χFin : Fin N → Ω → AgentFeatures K M₀ := fun j ↦ χ j.1
  have h_eq := integral_totalWeight_eq P c χFin (fun j ↦ hχ_meas j.1)
    (hχ_indep.precomp Fin.val_injective)
    (fun j₁ j₂ ↦ (hχ_ident j₁.1).trans (hχ_ident j₂.1).symm) ⟨i, hNi⟩ hnorm_i
  have hfun : (fun ω ↦ (∑ j : Fin N, interAgentWeight c χFin ⟨i, hNi⟩ j ω) +
        ∑ m : Fin M₀, (χFin ⟨i, hNi⟩ ω).influencerWeight m) =
      fun ω ↦ (N : ℝ)⁻¹ * (∑ j ∈ Finset.range N, c (χ i ω).community (χ j ω).community) +
        ∑ m : Fin M₀, (χ i ω).influencerWeight m := by
    ext ω; simp only [interAgentWeight_def, χFin, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  rw [← hfun]; exact h_eq.symm

/-- Strong Law of Large Numbers for total agent weights: for an i.i.d. sequence
$(\chi_n)_{n \in \mathbb{N}}$ satisfying `IsNormalizedAgentWeight`, the random total weight
$\frac{1}{N} \sum_{j=0}^{N-1} c_{\kappa_i, \kappa_j} + \sum_{m=1}^{M_0} c^0_{i,m}$ converges to `1`
almost surely as $N \to \infty$. -/
theorem ae_tendsto_totalWeight_one {Ω : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (c : Matrix (Fin K) (Fin K) ℝ)
    (χ : ℕ → Ω → AgentFeatures K M₀) (hχ_meas : ∀ n, Measurable (χ n))
    (hχ_indep : iIndepFun χ P) (hχ_ident : ∀ n, IdentDistrib (χ n) (χ 0) P P)
    (i : ℕ) (hnorm : IsNormalizedAgentWeight P c (χ 0) (χ i)) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦
        (N : ℝ)⁻¹ * (∑ j ∈ Finset.range N, c (χ i ω).community (χ j ω).community) +
          ∑ m : Fin M₀, (χ i ω).influencerWeight m)
      atTop (𝓝 1) := by
  have hslln (k₀ : Fin K) : ∀ᵐ ω ∂P,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, c k₀ (χ j ω).community)
        atTop (𝓝 (∑ k : Fin K, P.real {ω' | (χ 0 ω').community = k} * c k₀ k)) := by
    let Y : ℕ → Ω → ℝ := fun j ω ↦ c k₀ (χ j ω).community
    have hY_m : Measurable (fun f : AgentFeatures K M₀ ↦ c k₀ f.community) :=
      (Measurable.of_discrete (f := fun k ↦ c k₀ k)).comp AgentFeatures.measurable_community
    have hmean : ∫ ω', Y 0 ω' ∂P =
        ∑ k : Fin K, P.real {ω' | (χ 0 ω').community = k} * c k₀ k := by
      have hexp (ω' : Ω) : Y 0 ω' =
          ∑ k : Fin K, {ω'' : Ω | (χ 0 ω'').community = k}.indicator (fun _ ↦ c k₀ k) ω' := by
        simp [Y, Set.indicator]
      simp_rw [hexp]
      rw [integral_finsetSum Finset.univ (f := fun k ω'' ↦
          {ω'' | (χ 0 ω'').community = k}.indicator (fun _ ↦ c k₀ k) ω'') fun k _ ↦
        (integrable_const _).indicator
          (measurableSet_eq_fun (AgentFeatures.measurable_community.comp (hχ_meas 0))
            measurable_const)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simpa [smul_eq_mul] using integral_indicator_const (c k₀ k)
        (measurableSet_eq_fun (AgentFeatures.measurable_community.comp (hχ_meas 0))
          measurable_const)
    simpa only [smul_eq_mul, hmean] using strong_law_ae Y
      (integrable_of_fin_dom (fun k ↦ c k₀ k) (AgentFeatures.measurable_community.comp (hχ_meas 0)))
      (fun j₁ j₂ hj ↦ (hχ_indep.indepFun hj).comp hY_m hY_m)
      (fun j ↦ (hχ_ident j).comp hY_m)
  filter_upwards [ae_all_iff.mpr hslln, hnorm] with ω hω hnorm_ω
  have h := (hω (χ i ω).community).add_const (∑ m : Fin M₀, (χ i ω).influencerWeight m)
  rwa [hnorm_ω] at h

end ScoresAndWeights

end Papers.arxiv_2306_16553
