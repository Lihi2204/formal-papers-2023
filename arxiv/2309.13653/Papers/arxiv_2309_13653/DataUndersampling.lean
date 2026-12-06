module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Probabilistic Bounds
   for Data Storage with Feature Selection and Undersampling", arXiv:2309.13653 (v1),
   https://arxiv.org/abs/2309.13653. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Statistics.Nonparametric.NearestNeighbors
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2309_13653.NeighborhoodDomination

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Directed Neighbourhood Domination and $k$-Nearest-Neighbor Data Undersampling

Formalization of the *Data Undersampling* application in Section 3
(`msast_prob_bds_str.tex:453-461`) of Ghurumuruhan Ganesan,
*"Probabilistic Bounds for Data Storage with Feature Selection and Undersampling"*
(`arXiv:2309.13653v1`), building on `Papers.«arxiv-2309.13653».NeighborhoodDomination`.

## Main declarations

- `Papers.«arxiv-2309.13653».outRelDegree_univ`,
  `Papers.«arxiv-2309.13653».isOutNeighborhoodDominatingSet_iff_outDegree`,
  `Papers.«arxiv-2309.13653».exists_isOutNeighborhoodDominatingSet_card_eq_min`,
  `Papers.«arxiv-2309.13653».outRelDegree_toDigraph_eq_relDegree`,
  `Papers.«arxiv-2309.13653».isOutNeighborhoodDominatingSet_toDigraph_iff`:
  directed $\theta$-out-neighbourhood domination API and `SimpleGraph.toDigraph` bridges.
- `Papers.«arxiv-2309.13653».exists_isOutNeighborhoodDominatingSet_card_le`,
  `Papers.«arxiv-2309.13653».minOutNeighborhoodDominatingSize_le_add_two_mul_eta`,
  `Papers.«arxiv-2309.13653».exists_const_digraph_isOutNeighborhoodDominatingSet`:
  probabilistic alteration upper bound on all finite digraphs without symmetry or in-degree
  assumptions, and the `M * log n ≤ k` out-regular corollary.
- `Papers.«arxiv-2309.13653».outDegree_knnOutDigraph_eq`,
  `Papers.«arxiv-2309.13653».outDegree_knnStrictOutDigraph_eq`,
  `Papers.«arxiv-2309.13653».isLoopless_knnStrictOutDigraph`,
  `Papers.«arxiv-2309.13653».exists_const_knnOutDigraph_isOutNeighborhoodDominatingSet`,
  `Papers.«arxiv-2309.13653».exists_const_knnStrictOutDigraph_isOutNeighborhoodDominatingSet`:
  metric $k$-NN digraph undersampling via canonical `ProbabilityTheory.knnSet`.
- `Papers.arxiv_2309_13653.exists_isNeighborhoodDominatingSet_of_isRegularOfDegree`,
  `Papers.arxiv_2309_13653.exists_const_isRegularOfDegree_isNeighborhoodDominatingSet`,
  `Papers.arxiv_2309_13653.not_exists_const_digraph_at_one`,
  `Papers.arxiv_2309_13653.not_exists_const_knnStrictOutDigraph_at_one`,
  `Papers.arxiv_2309_13653.exists_nontrivial_neighborhoodDomination_witness`,
  `Papers.arxiv_2309_13653.exists_asymmetric_knnDigraph_domination_witness`:
  undirected $k$-regular corollaries, `Fintype.card W = 1` obstructions, and strictly
  asymmetric metric $k$-NN witness.
-/

public section

namespace Papers.arxiv_2309_13653

open Finset MeasureTheory ProbabilityTheory Real SimpleGraph unitInterval
open scoped ENNReal NNReal ProbabilityTheory

/-! ### 1. Directed $\theta$-Out-Neighbourhood Domination and `SimpleGraph.toDigraph` Bridges -/

section DirectedDomination

variable {V : Type*}

/-- Under decidable adjacency, `outRelDegree D v S` equals `(S.filter fun w ↦ D.Adj v w).card`. -/
theorem outRelDegree_eq_card_filter (D : Digraph V) [DecidableRel D.Adj] (v : V)
    (S : Finset V) :
    outRelDegree D v S = (S.filter fun w ↦ D.Adj v w).card := by
  rw [outRelDegree_def, ← Set.ncard_coe_finset]
  congr 1; ext w; simp [and_comm]

/-- Taking `S = Finset.univ` in `outRelDegree D v S` recovers `D.outDegree v`. -/
theorem outRelDegree_univ [Fintype V] (D : Digraph V) (v : V) :
    outRelDegree D v Finset.univ = D.outDegree v := by
  rw [outRelDegree_def, D.outDegree_eq_ncard v, Finset.coe_univ, Set.inter_univ]

/-- Out-relative degree is monotone in the target vertex subset `S`. -/
theorem outRelDegree_mono (D : Digraph V) (v : V) {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) :
    outRelDegree D v S₁ ≤ outRelDegree D v S₂ := by
  rw [outRelDegree_def, outRelDegree_def]
  exact Set.ncard_le_ncard (Set.inter_subset_inter_right _ (Finset.coe_subset.mpr h))
    (S₂.finite_toSet.inter_of_right _)

/-- Every out-relative degree `outRelDegree D v S` is at most `D.outDegree v`. -/
theorem outRelDegree_le_outDegree [Fintype V] (D : Digraph V) (v : V) (S : Finset V) :
    outRelDegree D v S ≤ D.outDegree v :=
  (outRelDegree_mono D v (Finset.subset_univ S)).trans_eq (outRelDegree_univ D v)

/-- Under `[Fintype V]`, `[DecidableEq V]`, and `[DecidableRel D.Adj]`, `outRelDegree D v T`
equals `#((Finset.univ.filter fun w ↦ D.Adj v w) ∩ T)`. -/
theorem outRelDegree_eq_card_outNeighborFinset_inter [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (v : V) (T : Finset V) :
    outRelDegree D v T = #((Finset.univ.filter fun w ↦ D.Adj v w) ∩ T) := by
  rw [outRelDegree_eq_card_filter]
  congr 1; ext w; simp [and_comm]

/-- Under decidable equality and adjacency, `T` is a $\theta$-out-neighbourhood dominating set
of `D` iff `θ * (D.outDegree v : ℝ) ≤ (#((Finset.univ.filter fun w ↦ D.Adj v w) ∩ T) : ℝ)` for
every `v : V`. -/
theorem isOutNeighborhoodDominatingSet_iff_outDegree [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (θ : ℝ) (T : Finset V) :
    IsOutNeighborhoodDominatingSet D θ T ↔
      ∀ v : V, θ * (D.outDegree v : ℝ) ≤
        (#((Finset.univ.filter fun w ↦ D.Adj v w) ∩ T) : ℝ) := by
  rw [isOutNeighborhoodDominatingSet_iff]
  refine forall_congr' fun v ↦ ?_
  rw [outRelDegree_eq_card_outNeighborFinset_inter D v T]

/-- For `θ ≤ 0`, every vertex subset `T` is a $\theta$-out-neighbourhood dominating set of `D`. -/
theorem isOutNeighborhoodDominatingSet_of_nonpos [Fintype V] (D : Digraph V) {θ : ℝ}
    (hθ : θ ≤ 0) (T : Finset V) : IsOutNeighborhoodDominatingSet D θ T :=
  isOutNeighborhoodDominatingSet_iff.mpr fun _ ↦
    (mul_nonpos_of_nonpos_of_nonneg hθ (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)

/-- For `θ ≤ 1`, the full vertex set `Finset.univ` is a $\theta$-out-neighbourhood dominating set
of `D`. -/
theorem isOutNeighborhoodDominatingSet_univ [Fintype V] (D : Digraph V) {θ : ℝ} (hθ : θ ≤ 1) :
    IsOutNeighborhoodDominatingSet D θ Finset.univ :=
  isOutNeighborhoodDominatingSet_iff.mpr fun v ↦ by
    simpa [outRelDegree_univ] using
      mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg (D.outDegree v))

/-- Out-neighbourhood domination is upward closed under subset inclusion `T₁ ⊆ T₂`. -/
theorem IsOutNeighborhoodDominatingSet.mono [Fintype V] {D : Digraph V} {θ : ℝ}
    {T₁ T₂ : Finset V} (hT : IsOutNeighborhoodDominatingSet D θ T₁) (hsub : T₁ ⊆ T₂) :
    IsOutNeighborhoodDominatingSet D θ T₂ :=
  isOutNeighborhoodDominatingSet_iff.mpr fun v ↦
    (isOutNeighborhoodDominatingSet_iff.mp hT v).trans
      (Nat.cast_le.mpr (outRelDegree_mono D v hsub))

/-- Out-neighbourhood domination is antitone in the fraction parameter `θ`. -/
theorem IsOutNeighborhoodDominatingSet.anti_theta [Fintype V] {D : Digraph V} {θ₁ θ₂ : ℝ}
    {T : Finset V} (hθ : θ₁ ≤ θ₂) (hT : IsOutNeighborhoodDominatingSet D θ₂ T) :
    IsOutNeighborhoodDominatingSet D θ₁ T :=
  isOutNeighborhoodDominatingSet_iff.mpr fun v ↦
    (mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg _)).trans
      (isOutNeighborhoodDominatingSet_iff.mp hT v)

/-- For `θ ≤ 1`, there exists a $\theta$-out-neighbourhood dominating set of `D` attaining
`minOutNeighborhoodDominatingSize D θ`. -/
theorem exists_isOutNeighborhoodDominatingSet_card_eq_min [Fintype V] (D : Digraph V) {θ : ℝ}
    (hθ : θ ≤ 1) :
    ∃ T : Finset V,
      IsOutNeighborhoodDominatingSet D θ T ∧
        T.card = minOutNeighborhoodDominatingSize D θ := by
  rw [minOutNeighborhoodDominatingSize_def]
  exact Nat.sInf_mem
    (s := {k : ℕ | ∃ T : Finset V, IsOutNeighborhoodDominatingSet D θ T ∧ T.card = k})
    ⟨Fintype.card V, Finset.univ, isOutNeighborhoodDominatingSet_univ D hθ, Finset.card_univ⟩

/-- The minimum size `minOutNeighborhoodDominatingSize D θ` is at most `T.card` for any
$\theta$-out-neighbourhood dominating set `T`. -/
theorem minOutNeighborhoodDominatingSize_le_of_isOutNeighborhoodDominatingSet [Fintype V]
    {D : Digraph V} {θ : ℝ} {T : Finset V} (hT : IsOutNeighborhoodDominatingSet D θ T) :
    minOutNeighborhoodDominatingSize D θ ≤ T.card := by
  rw [minOutNeighborhoodDominatingSize_def]
  exact Nat.sInf_le ⟨T, hT, rfl⟩

/-- For `θ ≤ 1`, `minOutNeighborhoodDominatingSize D θ ≤ Fintype.card V`. -/
theorem minOutNeighborhoodDominatingSize_le_card_univ [Fintype V] (D : Digraph V) {θ : ℝ}
    (hθ : θ ≤ 1) :
    minOutNeighborhoodDominatingSize D θ ≤ Fintype.card V :=
  (minOutNeighborhoodDominatingSize_le_of_isOutNeighborhoodDominatingSet
    (isOutNeighborhoodDominatingSet_univ D hθ)).trans_eq Finset.card_univ

/-- For `θ₁ ≤ θ₂ ≤ 1`,
`minOutNeighborhoodDominatingSize D θ₁ ≤ minOutNeighborhoodDominatingSize D θ₂`. -/
theorem minOutNeighborhoodDominatingSize_mono_theta [Fintype V] (D : Digraph V) {θ₁ θ₂ : ℝ}
    (hθ : θ₁ ≤ θ₂) (hθ₂ : θ₂ ≤ 1) :
    minOutNeighborhoodDominatingSize D θ₁ ≤ minOutNeighborhoodDominatingSize D θ₂ := by
  obtain ⟨T, hT, hcard⟩ := exists_isOutNeighborhoodDominatingSet_card_eq_min D hθ₂
  exact hcard ▸ minOutNeighborhoodDominatingSize_le_of_isOutNeighborhoodDominatingSet
    (hT.anti_theta hθ)

/-- `outRelDegree H.toDigraph v S` equals `H.relDegree v S` for every simple graph `H`. -/
theorem outRelDegree_toDigraph_eq_relDegree (H : SimpleGraph V) (v : V) (S : Finset V) :
    outRelDegree H.toDigraph v S = H.relDegree v S := by
  classical
  rw [outRelDegree_eq_card_filter, H.relDegree_eq_card_filter v S]
  congr 2

private lemma outDegree_toDigraph [Fintype V] (H : SimpleGraph V) (v : V) :
    H.toDigraph.outDegree v = H.relDegree v Finset.univ := by
  rw [← outRelDegree_univ, outRelDegree_toDigraph_eq_relDegree]

/-- Out-neighbourhood domination in `H.toDigraph` is equivalent to neighbourhood domination in
`H`. -/
theorem isOutNeighborhoodDominatingSet_toDigraph_iff [Fintype V] (H : SimpleGraph V) (θ : ℝ)
    (T : Finset V) :
    IsOutNeighborhoodDominatingSet H.toDigraph θ T ↔ IsNeighborhoodDominatingSet H θ T := by
  simp only [isOutNeighborhoodDominatingSet_iff, isNeighborhoodDominatingSet_iff,
    outRelDegree_toDigraph_eq_relDegree, outDegree_toDigraph]

/-- `minOutNeighborhoodDominatingSize H.toDigraph θ = minNeighborhoodDominatingSize H θ`. -/
theorem minOutNeighborhoodDominatingSize_toDigraph_eq [Fintype V] (H : SimpleGraph V)
    (θ : ℝ) :
    minOutNeighborhoodDominatingSize H.toDigraph θ = minNeighborhoodDominatingSize H θ := by
  simp only [minOutNeighborhoodDominatingSize_def, minNeighborhoodDominatingSize_def,
    isOutNeighborhoodDominatingSet_toDigraph_iff]

end DirectedDomination

/-! ### 2. Probabilistic Alteration on Arbitrary Finite Digraphs -/

section DigraphAlteration

variable {V : Type*}

private noncomputable abbrev vertexBernMeasure (W : Type*) [Fintype W] (p : unitInterval) :
    Measure (W → ℕ) :=
  Measure.pi fun _ : W ↦ Ber((1 : ℕ), 0, p)

private def bernInd (v : V) (ω : V → ℕ) : ℝ :=
  if ω v = 1 then 1 else 0

private def sampledVertices [Fintype V] (ω : V → ℕ) : Finset V :=
  Finset.univ.filter fun v ↦ ω v = 1

private lemma iIndepFun_bernInd [Fintype V] (p : unitInterval) :
    iIndepFun (bernInd (V := V)) (vertexBernMeasure V p) := by
  change iIndepFun (fun v ↦ (fun k : ℕ ↦ if k = 1 then (1 : ℝ) else 0) ∘ (fun ω : V → ℕ ↦ ω v))
    (Measure.pi fun _ : V ↦ Ber((1 : ℕ), 0, p))
  exact (iIndepFun_eval_pi_bernoulliMeasure V p).comp
    (fun _ (k : ℕ) ↦ if k = 1 then (1 : ℝ) else 0) (fun _ ↦ Measurable.of_discrete)

private lemma measurable_bernInd (v : V) : Measurable (bernInd v) := by
  change Measurable ((fun k : ℕ ↦ if k = 1 then (1 : ℝ) else 0) ∘ (fun ω : V → ℕ ↦ ω v))
  exact Measurable.of_discrete.comp (measurable_pi_apply v)

private lemma bernInd_mem_Icc (v : V) (ω : V → ℕ) : bernInd v ω ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp [bernInd]; split_ifs <;> simp

private lemma integral_bernInd [Fintype V] (p : unitInterval) (v : V) :
    ∫ ω, bernInd v ω ∂(vertexBernMeasure V p) = (p : ℝ) := by
  have heq : bernInd v = ({ω : V → ℕ | ω v = 1}).indicator (1 : (V → ℕ) → ℝ) := by
    ext ω; dsimp [bernInd]; by_cases h : ω v = 1 <;> simp [h]
  have hm : MeasurableSet {ω : V → ℕ | ω v = 1} :=
    (measurableSet_singleton 1).preimage (measurable_pi_apply v)
  rw [heq, integral_indicator_one hm,
    measureReal_eq_one_of_hasLaw_bernoulliMeasure (hasLaw_eval_pi_bernoulliMeasure p v)]

private lemma sum_bernInd_eq_card_filter (A : Finset V) (ω : V → ℕ) :
    ∑ u ∈ A, bernInd u ω = (#(A.filter fun u ↦ ω u = 1) : ℝ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by dsimp [bernInd]; split_ifs <;> simp

private lemma sum_bernInd_outNeighborFinset [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (v : V) (ω : V → ℕ) :
    ∑ u ∈ Finset.univ.filter (fun w ↦ D.Adj v w), bernInd u ω =
      (outRelDegree D v (sampledVertices ω) : ℝ) := by
  rw [sum_bernInd_eq_card_filter, outRelDegree_eq_card_filter]
  congr 2; ext u; simp [sampledVertices, and_comm]

private lemma integrable_finset_sum_local {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ j ∈ s, Integrable (f j) P) :
    Integrable (fun ω ↦ ∑ j ∈ s, f j ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have ha_int : Integrable (f a) P := hf a (Finset.mem_insert_self a t)
    have ht_int : ∀ j ∈ t, Integrable (f j) P := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    convert ha_int.add (ih ht_int) using 1
    ext ω; exact Finset.sum_insert ha

private lemma integral_finset_sum_local {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ j ∈ s, Integrable (f j) P) :
    ∫ ω, (∑ j ∈ s, f j ω) ∂P = ∑ j ∈ s, ∫ ω, f j ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have ha_int : Integrable (f a) P := hf a (Finset.mem_insert_self a t)
    have ht_int : ∀ j ∈ t, Integrable (f j) P := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add ha_int (integrable_finset_sum_local t ht_int), ih ht_int]

private lemma measureReal_outRelDegree_sampledVertices_lt_le [Fintype V] (D : Digraph V)
    (p : unitInterval) {θ η : ℝ} (hp : (p : ℝ) = θ + η)
    (hθ : 0 < θ) (hη : 0 < η) (hp1 : (p : ℝ) < 1) {δ : ℕ} (v : V)
    (hv : δ ≤ D.outDegree v) :
    (vertexBernMeasure V p).real
        {ω : V → ℕ | (outRelDegree D v (sampledVertices ω) : ℝ) < θ * (D.outDegree v : ℝ)} ≤
      Real.exp (-neighborhoodDominationRate θ η * (δ : ℝ)) := by
  classical
  let P := vertexBernMeasure V p
  have hp0 : 0 < (p : ℝ) := by linarith
  let Nv : Finset V := Finset.univ.filter fun w ↦ D.Adj v w
  have hNv_card : Nv.card = D.outDegree v := (D.outDegree_eq_card_filter v).symm
  let γ : ℝ := η / (p : ℝ)
  have hγ : 0 ≤ γ := div_nonneg hη.le hp0.le
  have hmean : ∑ u ∈ Nv, P[bernInd u] = (p : ℝ) * (D.outDegree v : ℝ) := by
    simp_rw [P, integral_bernInd, Finset.sum_const, hNv_card, nsmul_eq_mul, mul_comm]
  have hsub :
      {ω : V → ℕ | (outRelDegree D v (sampledVertices ω) : ℝ) < θ * (D.outDegree v : ℝ)} ⊆
      {ω : V → ℕ | ∑ u ∈ Nv, bernInd u ω ≤ (1 - γ) * (∑ u ∈ Nv, P[bernInd u])} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [sum_bernInd_outNeighborFinset, hmean]
    have halg : (1 - γ) * ((p : ℝ) * (D.outDegree v : ℝ)) = θ * (D.outDegree v : ℝ) := by
      have h1 : (1 - γ) * (p : ℝ) = θ := by
        dsimp [γ]; rw [sub_mul, div_mul_cancel₀ _ hp0.ne']; linarith
      rw [← mul_assoc, h1]
    linarith
  refine (measureReal_mono hsub).trans ?_
  refine ((iIndepFun_bernInd p).measureReal_sum_le_one_sub_mul_le_exp
    (fun u _ ↦ (measurable_bernInd u).aemeasurable)
    (fun u _ ↦ Filter.Eventually.of_forall (bernInd_mem_Icc u)) hγ).trans ?_
  rw [hmean]
  refine Real.exp_le_exp.mpr ?_
  have hexp_eq : -((p : ℝ) * (D.outDegree v : ℝ)) * γ ^ 2 / 2 =
      -(η ^ 2 / (2 * (p : ℝ))) * (D.outDegree v : ℝ) := by
    dsimp [γ]; field_simp [hp0.ne']
  rw [hexp_eq, neighborhoodDominationRate_def, ← hp]
  have hdeg : (δ : ℝ) ≤ (D.outDegree v : ℝ) := by exact_mod_cast hv
  have hrate : η ^ 2 * (p : ℝ) / 4 ≤ η ^ 2 / (2 * (p : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hp_sq : (p : ℝ) * (2 * (p : ℝ)) ≤ 4 := by nlinarith [hp0, hp1]
    nlinarith [mul_le_mul_of_nonneg_left hp_sq (sq_nonneg η)]
  have hmul := mul_le_mul hrate hdeg (Nat.cast_nonneg _) (by positivity)
  linarith

/-- **Probabilistic alteration upper bound for finite digraphs**: for any finite digraph
`D : Digraph V` with `∀ v : V, δ ≤ D.outDegree v ∧ D.outDegree v ≤ Δ`, `0 < θ < 1`, `0 < η`,
and `z = neighborhoodDominationRate θ η = η ^ 2 * (θ + η) / 4`, if
`4 * (Δ : ℝ) ^ 2 * exp (-z * (δ : ℝ)) ≤ 1` and `exp (-z) + 2 * exp (-z * (δ : ℝ)) < 1`,
then `D` admits a $\theta$-out-neighbourhood dominating set `S` of cardinality at most
`(θ + 2 * η) * Fintype.card V`. No symmetry or in-degree bound on `D` is required. -/
theorem exists_isOutNeighborhoodDominatingSet_card_le [Fintype V] (D : Digraph V)
    {δ Δ : ℕ} (hdeg : ∀ v : V, δ ≤ D.outDegree v ∧ D.outDegree v ≤ Δ)
    {θ η : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hη : 0 < η)
    (h1 : 4 * ((Δ : ℝ) ^ 2) * Real.exp (-neighborhoodDominationRate θ η * (δ : ℝ)) ≤ 1)
    (h2 : Real.exp (-neighborhoodDominationRate θ η) +
      2 * Real.exp (-neighborhoodDominationRate θ η * (δ : ℝ)) < 1) :
    ∃ S : Finset V,
      IsOutNeighborhoodDominatingSet D θ S ∧ (S.card : ℝ) ≤ (θ + 2 * η) * (Fintype.card V : ℝ) := by
  classical
  by_cases hempty : IsEmpty V
  · refine ⟨∅, isOutNeighborhoodDominatingSet_iff.mpr fun v ↦ isEmptyElim v, ?_⟩
    rw [Finset.card_empty, @Fintype.card_eq_zero V _ hempty]; simp
  · rw [not_isEmpty_iff] at hempty
    rcases Nat.eq_zero_or_pos Δ with hΔ0 | hΔ_pos
    · refine ⟨∅, isOutNeighborhoodDominatingSet_iff.mpr fun v ↦ ?_, ?_⟩
      · have hdeg0 : D.outDegree v = 0 :=
          Nat.eq_zero_of_le_zero ((hdeg v).2.trans_eq hΔ0)
        rw [hdeg0]; simp
      · simp only [Finset.card_empty, Nat.cast_zero]; positivity
    · by_cases hθη : 1 ≤ θ + η
      · refine ⟨Finset.univ, isOutNeighborhoodDominatingSet_univ D hθ1.le, ?_⟩
        rw [Finset.card_univ]
        have hcard_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg (Fintype.card V)
        nlinarith
      · push Not at hθη
        let x : ℝ := θ + η
        have hx0 : 0 < x := by dsimp [x]; linarith
        let p : unitInterval := ⟨x, hx0.le, hθη.le⟩
        let P : Measure (V → ℕ) := vertexBernMeasure V p
        let z : ℝ := neighborhoodDominationRate θ η
        let α : ℝ := Real.exp (-z * (δ : ℝ))
        have hα_pos : 0 < α := Real.exp_pos _
        have hz_lt : z < η ^ 2 / 4 := by
          rw [show z = η ^ 2 * (θ + η) / 4 from neighborhoodDominationRate_def θ η]
          have hsq : 0 < η ^ 2 := sq_pos_of_pos hη
          nlinarith
        have hα_lt : α < η ^ 2 / 8 := by
          have h1z : 1 - z ≤ Real.exp (-z) := by linarith [Real.add_one_le_exp (-z)]
          have h2α : 2 * α < z := by linarith
          linarith
        have hΔα_lt_η : (Δ : ℝ) * α < η := by
          have hΔsqα : (Δ : ℝ) ^ 2 * α ≤ 1 / 4 := by linarith
          have hsq_lt : ((Δ : ℝ) * α) ^ 2 < η ^ 2 := by
            have h1' : ((Δ : ℝ) * α) ^ 2 = ((Δ : ℝ) ^ 2 * α) * α := by ring
            have h2' : ((Δ : ℝ) ^ 2 * α) * α ≤ (1 / 4 : ℝ) * α :=
              mul_le_mul_of_nonneg_right hΔsqα hα_pos.le
            have h3' : (1 / 4 : ℝ) * α < (1 / 4 : ℝ) * (η ^ 2 / 8) :=
              mul_lt_mul_of_pos_left hα_lt (by norm_num)
            linarith [sq_pos_of_pos hη]
          have hprod : ((Δ : ℝ) * α - η) * ((Δ : ℝ) * α + η) < 0 := by linarith
          have hpos_sum : 0 < (Δ : ℝ) * α + η := by positivity
          nlinarith
        let Nplus : V → Finset V := fun v ↦ Finset.univ.filter fun w ↦ D.Adj v w
        let BadSet : (V → ℕ) → Finset V :=
          fun ω ↦ Finset.univ.filter fun v ↦
            (outRelDegree D v (sampledVertices ω) : ℝ) < θ * (D.outDegree v : ℝ)
        let repaired : (V → ℕ) → Finset V :=
          fun ω ↦ sampledVertices ω ∪ (BadSet ω).biUnion Nplus
        have hdom_all : ∀ ω : V → ℕ, IsOutNeighborhoodDominatingSet D θ (repaired ω) := by
          intro ω
          rw [isOutNeighborhoodDominatingSet_iff]
          intro v
          by_cases hv : v ∈ BadSet ω
          · have hsub : Nplus v ⊆ repaired ω :=
              (Finset.subset_biUnion_of_mem Nplus hv).trans Finset.subset_union_right
            have hfull : outRelDegree D v (Nplus v) = D.outDegree v := by
              rw [← outRelDegree_univ D v, outRelDegree_eq_card_filter, outRelDegree_eq_card_filter]
              congr 1; ext w; simp [Nplus]
            have hle : (D.outDegree v : ℝ) ≤ (outRelDegree D v (repaired ω) : ℝ) := by
              exact_mod_cast hfull.symm.trans_le (outRelDegree_mono D v hsub)
            have hθle : θ * (D.outDegree v : ℝ) ≤ 1 * (D.outDegree v : ℝ) :=
              mul_le_mul_of_nonneg_right hθ1.le (Nat.cast_nonneg _)
            linarith
          · have hv_ge : θ * (D.outDegree v : ℝ) ≤ (outRelDegree D v (sampledVertices ω) : ℝ) := by
              simpa [BadSet] using hv
            exact hv_ge.trans
              (Nat.cast_le.mpr (outRelDegree_mono D v Finset.subset_union_left))
        have hcard_bound : ∀ ω : V → ℕ,
            ((repaired ω).card : ℝ) ≤
              ((sampledVertices ω).card : ℝ) + (Δ : ℝ) * ((BadSet ω).card : ℝ) := by
          intro ω
          have h1' :
              (repaired ω).card ≤ (sampledVertices ω).card + ((BadSet ω).biUnion Nplus).card :=
            Finset.card_union_le _ _
          have h2' : ((BadSet ω).biUnion Nplus).card ≤ ∑ v ∈ BadSet ω, (Nplus v).card :=
            Finset.card_biUnion_le
          have h3' : ∑ v ∈ BadSet ω, (Nplus v).card ≤ (BadSet ω).card * Δ := by
            calc
              ∑ v ∈ BadSet ω, (Nplus v).card
                ≤ ∑ _v ∈ BadSet ω, Δ := Finset.sum_le_sum fun v _ ↦ by
                  simpa [Nplus, ← D.outDegree_eq_card_filter v] using (hdeg v).2
              _ = (BadSet ω).card * Δ := by rw [Finset.sum_const, smul_eq_mul]
          have hnat : (repaired ω).card ≤ (sampledVertices ω).card + (BadSet ω).card * Δ :=
            h1'.trans (Nat.add_le_add_left (h2'.trans h3') _)
          have hreal : ((repaired ω).card : ℝ) ≤
              ((sampledVertices ω).card : ℝ) + ((BadSet ω).card : ℝ) * (Δ : ℝ) := by
            exact_mod_cast hnat
          linarith
        let B : V → Set (V → ℕ) :=
          fun v ↦ {ω | (outRelDegree D v (sampledVertices ω) : ℝ) < θ * (D.outDegree v : ℝ)}
        let badInd : V → (V → ℕ) → ℝ := fun v ω ↦ (B v).indicator (1 : (V → ℕ) → ℝ) ω
        have hB_meas : ∀ v : V, MeasurableSet (B v) := fun v ↦ by
          have hB_eq : B v = (fun ω : V → ℕ ↦ ∑ u ∈ Nplus v, bernInd u ω) ⁻¹'
              Set.Iio (θ * (D.outDegree v : ℝ)) := by
            ext ω; simp [B, Nplus, sum_bernInd_outNeighborFinset]
          rw [hB_eq]
          exact measurableSet_Iio.preimage
            (Finset.measurable_sum (Nplus v) fun u _ ↦ measurable_bernInd u)
        have hbadInd_meas : ∀ v : V, Measurable (badInd v) := fun v ↦
          measurable_const.indicator (hB_meas v)
        have hbadInd_Icc : ∀ v : V, ∀ ω : V → ℕ, badInd v ω ∈ Set.Icc (0 : ℝ) 1 := fun v ω ↦ by
          dsimp [badInd]; rw [Set.indicator_apply]; split_ifs <;> simp
        have hbern_int : ∀ v : V, Integrable (bernInd v) P := fun v ↦
          Integrable.of_mem_Icc 0 1 (measurable_bernInd v).aemeasurable
            (Filter.Eventually.of_forall (bernInd_mem_Icc v))
        have hbad_int : ∀ v : V, Integrable (badInd v) P := fun v ↦
          Integrable.of_mem_Icc 0 1 (hbadInd_meas v).aemeasurable
            (Filter.Eventually.of_forall (hbadInd_Icc v))
        let f : (V → ℕ) → ℝ :=
          fun ω ↦ (∑ v : V, bernInd v ω) + (Δ : ℝ) * (∑ v : V, badInd v ω)
        have hf_eq : ∀ ω : V → ℕ,
            ((sampledVertices ω).card : ℝ) + (Δ : ℝ) * ((BadSet ω).card : ℝ) = f ω := fun ω ↦ by
          have hs : ((sampledVertices ω).card : ℝ) = ∑ v : V, bernInd v ω := by
            rw [sampledVertices, sum_bernInd_eq_card_filter]
          have hb : ((BadSet ω).card : ℝ) = ∑ v : V, badInd v ω := by
            dsimp [BadSet]
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            dsimp [badInd, B]
            rw [Set.indicator_apply]
            simp
          rw [hs, hb]
        have hf_int : Integrable f P :=
          (integrable_finset_sum_local Finset.univ fun v _ ↦ hbern_int v).add
            ((integrable_finset_sum_local Finset.univ fun v _ ↦ hbad_int v).const_mul (Δ : ℝ))
        have hint_f : ∫ ω, f ω ∂P ≤ (x + (Δ : ℝ) * α) * (Fintype.card V : ℝ) := by
          have hadd : ∫ ω, f ω ∂P =
              (∫ ω, ∑ v : V, bernInd v ω ∂P) + (Δ : ℝ) * ∫ ω, ∑ v : V, badInd v ω ∂P := by
            dsimp [f]
            rw [integral_add (integrable_finset_sum_local _ fun v _ ↦ hbern_int v)
                ((integrable_finset_sum_local _ fun v _ ↦ hbad_int v).const_mul _),
              integral_const_mul]
          have hs1 : ∫ ω, ∑ v : V, bernInd v ω ∂P = x * (Fintype.card V : ℝ) := by
            rw [integral_finset_sum_local _ fun v _ ↦ hbern_int v]
            simp_rw [P, integral_bernInd p, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            exact mul_comm _ _
          have hs2 : ∫ ω, ∑ v : V, badInd v ω ∂P ≤ α * (Fintype.card V : ℝ) := by
            rw [integral_finset_sum_local _ fun v _ ↦ hbad_int v]
            calc
              ∑ v : V, ∫ ω, badInd v ω ∂P
                = ∑ v : V, P.real (B v) := Finset.sum_congr rfl fun v _ ↦ by
                  dsimp [badInd]; exact integral_indicator_one (hB_meas v)
              _ ≤ ∑ _v : V, α := Finset.sum_le_sum fun v _ ↦
                  measureReal_outRelDegree_sampledVertices_lt_le D p rfl hθ0 hη hθη v (hdeg v).1
              _ = α * (Fintype.card V : ℝ) := by
                  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
          rw [hadd, hs1]
          have hΔnn : (0 : ℝ) ≤ (Δ : ℝ) := Nat.cast_nonneg Δ
          linarith [mul_le_mul_of_nonneg_left hs2 hΔnn]
        have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
        have hlt_exp : ∫ ω, f ω ∂P < (θ + 2 * η) * (Fintype.card V : ℝ) := by
          have hcoef : x + (Δ : ℝ) * α < θ + 2 * η := by dsimp [x]; linarith
          exact hint_f.trans_lt (mul_lt_mul_of_pos_right hcoef hn_pos)
        by_contra hnone
        push Not at hnone
        have hge_all : ∀ ω : V → ℕ, (θ + 2 * η) * (Fintype.card V : ℝ) ≤ f ω := fun ω ↦
          (hnone (repaired ω) (hdom_all ω)).le.trans ((hcard_bound ω).trans_eq (hf_eq ω))
        have hmono : (θ + 2 * η) * (Fintype.card V : ℝ) ≤ ∫ ω, f ω ∂P := by
          have hc : ∫ _ω : V → ℕ, (θ + 2 * η) * (Fintype.card V : ℝ) ∂P =
              (θ + 2 * η) * (Fintype.card V : ℝ) := by simp
          rw [← hc]
          exact integral_mono (integrable_const _) hf_int hge_all
        linarith

/-- **Probabilistic upper bound on directed $M_n(\theta)$**: under
`4 * (Δ : ℝ) ^ 2 * exp (-z * (δ : ℝ)) ≤ 1` and `exp (-z) + 2 * exp (-z * (δ : ℝ)) < 1`
with `∀ v : V, δ ≤ D.outDegree v ∧ D.outDegree v ≤ Δ`,
`(minOutNeighborhoodDominatingSize D θ : ℝ) ≤ (θ + 2 * η) * (Fintype.card V : ℝ)`. -/
theorem minOutNeighborhoodDominatingSize_le_add_two_mul_eta [Fintype V] (D : Digraph V)
    {δ Δ : ℕ} (hdeg : ∀ v : V, δ ≤ D.outDegree v ∧ D.outDegree v ≤ Δ)
    {θ η : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hη : 0 < η)
    (h1 : 4 * ((Δ : ℝ) ^ 2) * Real.exp (-neighborhoodDominationRate θ η * (δ : ℝ)) ≤ 1)
    (h2 : Real.exp (-neighborhoodDominationRate θ η) +
      2 * Real.exp (-neighborhoodDominationRate θ η * (δ : ℝ)) < 1) :
    (minOutNeighborhoodDominatingSize D θ : ℝ) ≤ (θ + 2 * η) * (Fintype.card V : ℝ) := by
  obtain ⟨S, hS, hcard⟩ := exists_isOutNeighborhoodDominatingSet_card_le D hdeg hθ0 hθ1 hη h1 h2
  exact (Nat.cast_le.mpr
    (minOutNeighborhoodDominatingSize_le_of_isOutNeighborhoodDominatingSet hS)).trans hcard

/-- **Logarithmic out-degree threshold for arbitrary finite digraphs**: for `0 < θ < 1` and
`0 < η`, there exists `M > 0` such that on any finite vertex type `W` (`2 ≤ Fintype.card W`) and
any `k`-out-regular digraph `D : Digraph W` (`∀ v, D.outDegree v = k`) with
`M * log (Fintype.card W) ≤ k`, the sufficient conditions hold and `D` admits a
$\theta$-out-neighbourhood dominating set `S` of size at most `(θ + 2 * η) * Fintype.card W`. -/
theorem exists_const_digraph_isOutNeighborhoodDominatingSet
    {θ η : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hη : 0 < η) :
    ∃ M > 0, ∀ {W : Type*} [Fintype W] (D : Digraph W) {k : ℕ},
      2 ≤ Fintype.card W → M * Real.log (Fintype.card W : ℝ) ≤ (k : ℝ) →
      (∀ v : W, D.outDegree v = k) →
      4 * ((k : ℝ) ^ 2) * Real.exp (-neighborhoodDominationRate θ η * (k : ℝ)) ≤ 1 ∧
        Real.exp (-neighborhoodDominationRate θ η) +
          2 * Real.exp (-neighborhoodDominationRate θ η * (k : ℝ)) < 1 ∧
        ∃ S : Finset W,
          IsOutNeighborhoodDominatingSet D θ S ∧
            (∀ v : W, θ * (k : ℝ) ≤ (outRelDegree D v S : ℝ)) ∧
            (S.card : ℝ) ≤ (θ + 2 * η) * (Fintype.card W : ℝ) := by
  obtain ⟨z, hz_def⟩ : ∃ x : ℝ, x = neighborhoodDominationRate θ η := ⟨_, rfl⟩
  have hz_pos : 0 < z := by rw [hz_def]; exact neighborhoodDominationRate_pos hθ0.le hη
  have h1_sub : 0 < 1 - Real.exp (-z) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hz_pos))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨M, hM_def⟩ : ∃ x : ℝ,
      x = max (4 / z) (Real.log (4 / (1 - Real.exp (-z))) / (z * Real.log 2)) := ⟨_, rfl⟩
  have hM1 : 4 / z ≤ M := by rw [hM_def]; exact le_max_left _ _
  have hM2 : Real.log (4 / (1 - Real.exp (-z))) / (z * Real.log 2) ≤ M := by
    rw [hM_def]; exact le_max_right _ _
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM1
  clear hM_def
  refine ⟨M, hM_pos, fun {W} _ D {k} hn hk hreg ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (Fintype.card W : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card W)
  have hn_ge2 : (2 : ℝ) ≤ (Fintype.card W : ℝ) := by exact_mod_cast hn
  have hlog_ge : Real.log 2 ≤ Real.log (Fintype.card W : ℝ) := Real.log_le_log zero_lt_two hn_ge2
  have hlog_pos : 0 < Real.log (Fintype.card W : ℝ) := hlog2_pos.trans_le hlog_ge
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card W)
  have hk_le_n : (k : ℝ) ≤ (Fintype.card W : ℝ) := by
    have hle : k ≤ Fintype.card W := by
      calc
        k = D.outDegree v₀ := (hreg v₀).symm
        _ ≤ (⊤ : Digraph W).outDegree v₀ := Digraph.outDegree_mono le_top v₀
        _ = Fintype.card W := Digraph.outDegree_top v₀
    exact_mod_cast hle
  have hzk_ge4 : 4 * Real.log (Fintype.card W : ℝ) ≤ z * (k : ℝ) := by
    have h1 : 4 ≤ M * z := (div_le_iff₀ hz_pos).mp hM1
    have h2 := mul_le_mul_of_nonneg_right h1 hlog_pos.le
    have h3 := mul_le_mul_of_nonneg_left hk hz_pos.le
    linarith
  have hcond1 : 4 * ((k : ℝ) ^ 2) * Real.exp (-z * (k : ℝ)) ≤ 1 := by
    have h4k2 : 4 * ((k : ℝ) ^ 2) ≤ (Fintype.card W : ℝ) ^ 4 := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have h1 : (k : ℝ) ^ 2 ≤ (Fintype.card W : ℝ) ^ 2 :=
        pow_le_pow_left₀ hk_nn hk_le_n 2
      have h2 : (4 : ℝ) ≤ (Fintype.card W : ℝ) ^ 2 := by nlinarith
      calc
        4 * ((k : ℝ) ^ 2) ≤ (Fintype.card W : ℝ) ^ 2 * (Fintype.card W : ℝ) ^ 2 :=
          mul_le_mul h2 h1 (by positivity) (by positivity)
        _ = (Fintype.card W : ℝ) ^ 4 := by ring
    have hexp_le : Real.exp (-z * (k : ℝ)) ≤ ((Fintype.card W : ℝ) ^ 4)⁻¹ := by
      have h1 : Real.exp (-z * (k : ℝ)) ≤
          Real.exp (-((4 : ℕ) * Real.log (Fintype.card W : ℝ))) := by
        refine Real.exp_le_exp.mpr ?_
        have hcast : ((4 : ℕ) : ℝ) = 4 := by norm_num
        rw [hcast]; linarith
      rwa [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos] at h1
    calc
      4 * ((k : ℝ) ^ 2) * Real.exp (-z * (k : ℝ))
        ≤ (Fintype.card W : ℝ) ^ 4 * ((Fintype.card W : ℝ) ^ 4)⁻¹ :=
          mul_le_mul h4k2 hexp_le (Real.exp_pos _).le (by positivity)
      _ = 1 := mul_inv_cancel₀ (pow_ne_zero 4 hn_pos.ne')
  have hcond2 : Real.exp (-z) + 2 * Real.exp (-z * (k : ℝ)) < 1 := by
    have h1 : Real.log (4 / (1 - Real.exp (-z))) ≤ z * (k : ℝ) := by
      have h2 : Real.log (4 / (1 - Real.exp (-z))) ≤ M * (z * Real.log 2) :=
        (div_le_iff₀ (by positivity)).mp hM2
      have h3 : M * (z * Real.log 2) ≤ M * (z * Real.log (Fintype.card W : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hlog_ge hz_pos.le) hM_pos.le
      have h4 := mul_le_mul_of_nonneg_left hk hz_pos.le
      linarith
    have hexp_le : Real.exp (-z * (k : ℝ)) ≤ (1 - Real.exp (-z)) / 4 := by
      have h2 : Real.exp (-z * (k : ℝ)) ≤ Real.exp (-Real.log (4 / (1 - Real.exp (-z)))) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at h2
      exact h2
    linarith
  rw [hz_def] at hcond1 hcond2
  obtain ⟨S, hS, hcard⟩ := exists_isOutNeighborhoodDominatingSet_card_le D
    (fun v ↦ ⟨(hreg v).ge, (hreg v).le⟩) hθ0 hθ1 hη hcond1 hcond2
  refine ⟨hcond1, hcond2, S, hS, fun v ↦ ?_, hcard⟩
  simpa [hreg v] using isOutNeighborhoodDominatingSet_iff.mp hS v

end DigraphAlteration

/-! ### 3. Metric $k$-Nearest-Neighbor Digraph Undersampling -/

section KnnDigraphUndersampling

variable {V α : Type*} [Fintype V] [PseudoMetricSpace α]

/-- Under pairwise distinct distances from `X u`, the inclusive $k$-NN digraph `knnOutDigraph X k`
has out-degree `k` at every vertex `u` whenever `k ≤ Fintype.card V`. -/
theorem outDegree_knnOutDigraph_eq (X : V → α) {k : ℕ} (hk : k ≤ Fintype.card V)
    (hinj : ∀ u : V, Function.Injective (fun v : V ↦ dist (X u) (X v))) (u : V) :
    (knnOutDigraph X k).outDegree u = k := by
  rw [Digraph.outDegree_eq_ncard]
  have hset : (knnOutDigraph X k).outNeighborSet u =
      (ProbabilityTheory.knnSet k X (X u) : Set V) := by
    ext v; simp [Digraph.mem_outNeighborSet_iff, knnOutDigraph_adj]
  rw [hset, Set.ncard_coe_finset]
  exact ProbabilityTheory.card_knnSet_eq_of_injective_dist hk (hinj u)

/-- Under pairwise distinct distances from `X u`, the strict $k$-NN digraph
`knnStrictOutDigraph X k` has out-degree `k` at every vertex `u` whenever `k + 1 ≤ Fintype.card V`.
-/
theorem outDegree_knnStrictOutDigraph_eq (X : V → α) {k : ℕ} (hk : k + 1 ≤ Fintype.card V)
    (hinj : ∀ u : V, Function.Injective (fun v : V ↦ dist (X u) (X v))) (u : V) :
    (knnStrictOutDigraph X k).outDegree u = k := by
  classical
  have hu_min : ∀ v ≠ u, dist (X u) (X u) < dist (X u) (X v) := fun v hne ↦ by
    rw [_root_.dist_self]
    refine lt_of_le_of_ne dist_nonneg fun h0 ↦ hne ((hinj u) ?_)
    simpa [_root_.dist_self] using h0.symm
  have hu_mem : u ∈ ProbabilityTheory.knnSet (k + 1) X (X u) :=
    ProbabilityTheory.mem_knnSet_of_unique_min (by omega) hu_min
  have hset : (knnStrictOutDigraph X k).outNeighborSet u =
      ((ProbabilityTheory.knnSet (k + 1) X (X u)).erase u : Set V) := by
    ext v
    simp only [Digraph.mem_outNeighborSet_iff, knnStrictOutDigraph_adj, Finset.mem_coe,
      Finset.mem_erase, ProbabilityTheory.mem_knnSet_iff]
  rw [Digraph.outDegree_eq_ncard, hset, Set.ncard_coe_finset,
    Finset.card_erase_of_mem hu_mem,
    ProbabilityTheory.card_knnSet_eq_of_injective_dist hk (hinj u)]
  omega

/-- The strict $k$-NN digraph `knnStrictOutDigraph X k` is always loopless. -/
theorem isLoopless_knnStrictOutDigraph (X : V → α) (k : ℕ) :
    (knnStrictOutDigraph X k).IsLoopless :=
  fun _ h ↦ ((knnStrictOutDigraph_adj X k _ _).mp h).1 rfl

/-- **Data undersampling on inclusive metric $k$-NN digraphs**: under the sufficient conditions
for degree `k` (`k ≤ Fintype.card V`) and injective per-vertex distances, `knnOutDigraph X k`
admits a $\theta$-out-neighbourhood dominating set `S` of cardinality at most
`(θ + 2 * η) * Fintype.card V` with `θ * k ≤ outRelDegree (knnOutDigraph X k) v S` for every
`v : V`. -/
theorem exists_isOutNeighborhoodDominatingSet_knnOutDigraph (X : V → α) {k : ℕ}
    (hk : k ≤ Fintype.card V)
    (hinj : ∀ u : V, Function.Injective (fun v : V ↦ dist (X u) (X v)))
    {θ η : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hη : 0 < η)
    (h1 : 4 * ((k : ℝ) ^ 2) * Real.exp (-neighborhoodDominationRate θ η * (k : ℝ)) ≤ 1)
    (h2 : Real.exp (-neighborhoodDominationRate θ η) +
      2 * Real.exp (-neighborhoodDominationRate θ η * (k : ℝ)) < 1) :
    ∃ S : Finset V,
      IsOutNeighborhoodDominatingSet (knnOutDigraph X k) θ S ∧
        (∀ v : V, θ * (k : ℝ) ≤ (outRelDegree (knnOutDigraph X k) v S : ℝ)) ∧
        (S.card : ℝ) ≤ (θ + 2 * η) * (Fintype.card V : ℝ) := by
  have hdeg := outDegree_knnOutDigraph_eq X hk hinj
  obtain ⟨S, hS, hcard⟩ := exists_isOutNeighborhoodDominatingSet_card_le (knnOutDigraph X k)
    (fun v ↦ ⟨(hdeg v).ge, (hdeg v).le⟩) hθ0 hθ1 hη h1 h2
  refine ⟨S, hS, fun v ↦ ?_, hcard⟩
  simpa [hdeg v] using isOutNeighborhoodDominatingSet_iff.mp hS v

/-- **Data undersampling on loopless strict metric $k$-NN digraphs**: under the sufficient
conditions for degree `k` (`k + 1 ≤ Fintype.card V`) and injective per-vertex distances,
`knnStrictOutDigraph X k` admits a $\theta$-out-neighbourhood dominating set `S` of cardinality at
most `(θ + 2 * η) * Fintype.card V` with `θ * k ≤ outRelDegree (knnStrictOutDigraph X k) v S` for
every `v : V`. -/
theorem exists_isOutNeighborhoodDominatingSet_knnStrictOutDigraph (X : V → α) {k : ℕ}
    (hk : k + 1 ≤ Fintype.card V)
    (hinj : ∀ u : V, Function.Injective (fun v : V ↦ dist (X u) (X v)))
    {θ η : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hη : 0 < η)
    (h1 : 4 * ((k : ℝ) ^ 2) * Real.exp (-neighborhoodDominationRate θ η * (k : ℝ)) ≤ 1)
    (h2 : Real.exp (-neighborhoodDominationRate θ η) +
      2 * Real.exp (-neighborhoodDominationRate θ η * (k : ℝ)) < 1) :
    ∃ S : Finset V,
      IsOutNeighborhoodDominatingSet (knnStrictOutDigraph X k) θ S ∧
        (∀ v : V, θ * (k : ℝ) ≤ (outRelDegree (knnStrictOutDigraph X k) v S : ℝ)) ∧
        (S.card : ℝ) ≤ (θ + 2 * η) * (Fintype.card V : ℝ) := by
  have hdeg := outDegree_knnStrictOutDigraph_eq X hk hinj
  obtain ⟨S, hS, hcard⟩ := exists_isOutNeighborhoodDominatingSet_card_le (knnStrictOutDigraph X k)
    (fun v ↦ ⟨(hdeg v).ge, (hdeg v).le⟩) hθ0 hθ1 hη h1 h2
  refine ⟨S, hS, fun v ↦ ?_, hcard⟩
  simpa [hdeg v] using isOutNeighborhoodDominatingSet_iff.mp hS v

/-- **Logarithmic $k$-NN data undersampling on inclusive metric digraphs**: for `0 < θ < 1` and
`0 < η`, there exists `M > 0` such that whenever `2 ≤ Fintype.card W`, `k ≤ Fintype.card W`,
`M * log (Fintype.card W) ≤ k`, and distances from each `X u` are injective, `knnOutDigraph X k`
satisfies both sufficient conditions and admits a $\theta$-out-neighbourhood dominating set `S`
of size at most `(θ + 2 * η) * Fintype.card W`. (Take `α = W, X = id` for `[MetricSpace W]`.) -/
theorem exists_const_knnOutDigraph_isOutNeighborhoodDominatingSet
    {θ η : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hη : 0 < η) :
    ∃ M > 0, ∀ {W β : Type*} [Fintype W] [PseudoMetricSpace β] (X : W → β) {k : ℕ},
      2 ≤ Fintype.card W → k ≤ Fintype.card W →
      M * Real.log (Fintype.card W : ℝ) ≤ (k : ℝ) →
      (∀ u : W, Function.Injective (fun v : W ↦ dist (X u) (X v))) →
      4 * ((k : ℝ) ^ 2) * Real.exp (-neighborhoodDominationRate θ η * (k : ℝ)) ≤ 1 ∧
        Real.exp (-neighborhoodDominationRate θ η) +
          2 * Real.exp (-neighborhoodDominationRate θ η * (k : ℝ)) < 1 ∧
        ∃ S : Finset W,
          IsOutNeighborhoodDominatingSet (knnOutDigraph X k) θ S ∧
            (∀ v : W, θ * (k : ℝ) ≤ (outRelDegree (knnOutDigraph X k) v S : ℝ)) ∧
            (S.card : ℝ) ≤ (θ + 2 * η) * (Fintype.card W : ℝ) := by
  obtain ⟨M, hM, hdig⟩ := exists_const_digraph_isOutNeighborhoodDominatingSet hθ0 hθ1 hη
  refine ⟨M, hM, fun {W β} _ _ X {k} hn hkn hk hinj ↦ ?_⟩
  exact hdig (knnOutDigraph X k) hn hk (outDegree_knnOutDigraph_eq X hkn hinj)

/-- **Logarithmic $k$-NN data undersampling on loopless strict metric digraphs**: for `0 < θ < 1`
and `0 < η`, there exists `M > 0` such that whenever `2 ≤ Fintype.card W`,
`k + 1 ≤ Fintype.card W`, `M * log (Fintype.card W) ≤ k`, and distances from each `X u` are
injective, `knnStrictOutDigraph X k` satisfies both sufficient conditions and admits a
$\theta$-out-neighbourhood dominating set `S` of size at most `(θ + 2 * η) * Fintype.card W`. -/
theorem exists_const_knnStrictOutDigraph_isOutNeighborhoodDominatingSet
    {θ η : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hη : 0 < η) :
    ∃ M > 0, ∀ {W β : Type*} [Fintype W] [PseudoMetricSpace β] (X : W → β) {k : ℕ},
      2 ≤ Fintype.card W → k + 1 ≤ Fintype.card W →
      M * Real.log (Fintype.card W : ℝ) ≤ (k : ℝ) →
      (∀ u : W, Function.Injective (fun v : W ↦ dist (X u) (X v))) →
      4 * ((k : ℝ) ^ 2) * Real.exp (-neighborhoodDominationRate θ η * (k : ℝ)) ≤ 1 ∧
        Real.exp (-neighborhoodDominationRate θ η) +
          2 * Real.exp (-neighborhoodDominationRate θ η * (k : ℝ)) < 1 ∧
        ∃ S : Finset W,
          IsOutNeighborhoodDominatingSet (knnStrictOutDigraph X k) θ S ∧
            (∀ v : W, θ * (k : ℝ) ≤ (outRelDegree (knnStrictOutDigraph X k) v S : ℝ)) ∧
            (S.card : ℝ) ≤ (θ + 2 * η) * (Fintype.card W : ℝ) := by
  obtain ⟨M, hM, hdig⟩ := exists_const_digraph_isOutNeighborhoodDominatingSet hθ0 hθ1 hη
  refine ⟨M, hM, fun {W β} _ _ X {k} hn hkn hk hinj ↦ ?_⟩
  exact hdig (knnStrictOutDigraph X k) hn hk (outDegree_knnStrictOutDigraph_eq X hkn hinj)

end KnnDigraphUndersampling

/-! ### 4. Undirected $k$-Regular Corollaries and Non-Vacuity Witnesses -/

section RegularAndWitnesses

variable {V : Type*} [Fintype V]

/-- **$k$-regular graph specialization for data undersampling**: if `H : SimpleGraph V` is
$k$-regular (`H.IsRegularOfDegree k`), `0 < θ < 1`, `0 < η`,
`z = neighborhoodDominationRate θ η`, `4 * (k : ℝ) ^ 2 * exp (-z * (k : ℝ)) ≤ 1`, and
`exp (-z) + 2 * exp (-z * (k : ℝ)) < 1`, then `H` admits a $\theta$-neighbourhood dominating
set `S` of cardinality at most `(θ + 2 * η) * Fintype.card V` in which every vertex `v : V` has
at least `θ * k` neighbors. -/
theorem exists_isNeighborhoodDominatingSet_of_isRegularOfDegree
    (H : SimpleGraph V) [DecidableRel H.Adj] {k : ℕ} (hreg : H.IsRegularOfDegree k)
    {θ η : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hη : 0 < η)
    (h1 : 4 * ((k : ℝ) ^ 2) * Real.exp (-neighborhoodDominationRate θ η * (k : ℝ)) ≤ 1)
    (h2 : Real.exp (-neighborhoodDominationRate θ η) +
      2 * Real.exp (-neighborhoodDominationRate θ η * (k : ℝ)) < 1) :
    ∃ S : Finset V,
      IsNeighborhoodDominatingSet H θ S ∧
        (∀ v : V, θ * (k : ℝ) ≤ (H.relDegree v S : ℝ)) ∧
        (S.card : ℝ) ≤ (θ + 2 * η) * (Fintype.card V : ℝ) := by
  by_cases hempty : IsEmpty V
  · refine ⟨∅, isNeighborhoodDominatingSet_iff.mpr fun v ↦ isEmptyElim v,
      fun v ↦ isEmptyElim v, ?_⟩
    rw [Finset.card_empty, @Fintype.card_eq_zero V _ hempty]; simp
  · rw [not_isEmpty_iff] at hempty
    have hmin : H.minDegree = k := by
      obtain ⟨v, hv⟩ := H.exists_minimal_degree_vertex
      exact hv.trans (hreg v)
    have hmax : H.maxDegree = k := by
      obtain ⟨v, hv⟩ := H.exists_maximal_degree_vertex
      exact hv.trans (hreg v)
    obtain ⟨S, hS, hcard⟩ := exists_isNeighborhoodDominatingSet_card_le H hθ0 hθ1 hη
      (by rwa [hmin, hmax]) (by rwa [hmin])
    refine ⟨S, hS, fun v ↦ ?_, hcard⟩
    have hv := isNeighborhoodDominatingSet_iff.mp hS v
    rwa [H.relDegree_univ, hreg v] at hv

/-- **Logarithmic degree threshold for $k$-regular undirected undersampling**: for every
`0 < θ < 1` and `0 < η`, there exists `M > 0` such that on any finite vertex type `W` with
`2 ≤ Fintype.card W` and any `k : ℕ` with `M * log (Fintype.card W) ≤ k`, every $k$-regular
simple graph `H : SimpleGraph W` satisfies the sufficient conditions and admits a
$\theta$-neighbourhood dominating set `S` of cardinality at most `(θ + 2 * η) * Fintype.card W`.
-/
theorem exists_const_isRegularOfDegree_isNeighborhoodDominatingSet
    {θ η : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hη : 0 < η) :
    ∃ M > 0, ∀ {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] {k : ℕ},
      2 ≤ Fintype.card W → M * Real.log (Fintype.card W : ℝ) ≤ (k : ℝ) →
      H.IsRegularOfDegree k →
      4 * ((k : ℝ) ^ 2) * Real.exp (-neighborhoodDominationRate θ η * (k : ℝ)) ≤ 1 ∧
        Real.exp (-neighborhoodDominationRate θ η) +
          2 * Real.exp (-neighborhoodDominationRate θ η * (k : ℝ)) < 1 ∧
        ∃ S : Finset W,
          IsNeighborhoodDominatingSet H θ S ∧
            (∀ v : W, θ * (k : ℝ) ≤ (H.relDegree v S : ℝ)) ∧
            (S.card : ℝ) ≤ (θ + 2 * η) * (Fintype.card W : ℝ) := by
  obtain ⟨M, hM, hdig⟩ := exists_const_digraph_isOutNeighborhoodDominatingSet hθ0 hθ1 hη
  refine ⟨M, hM, fun {W} _ H _ {k} hn hk hreg ↦ ?_⟩
  have hdeg : ∀ v : W, H.toDigraph.outDegree v = k := fun v ↦ by
    rw [outDegree_toDigraph, H.relDegree_univ]; exact hreg v
  obtain ⟨hc1, hc2, S, hS, hrel, hcard⟩ := hdig H.toDigraph hn hk hdeg
  refine ⟨hc1, hc2, S, (isOutNeighborhoodDominatingSet_toDigraph_iff H θ S).mp hS, fun v ↦ ?_,
    hcard⟩
  simpa [outRelDegree_toDigraph_eq_relDegree] using hrel v

/-- **Boundary obstruction at `Fintype.card W = 1`**: without `2 ≤ Fintype.card W`,
`M * log (Fintype.card W) = 0 ≤ 0` holds at `k = 0` for every `M > 0`, whereas
`exp (-z) + 2 * exp (-z * 0) = exp (-z) + 2 > 1` fails. -/
theorem not_exists_const_digraph_at_one
    {θ η : ℝ} (_ : 0 < θ) (_ : 0 < η) :
    ¬ ∃ M > 0, ∀ {W : Type} [Fintype W] (D : Digraph W) {k : ℕ},
      1 ≤ Fintype.card W → M * Real.log (Fintype.card W : ℝ) ≤ (k : ℝ) →
      (∀ v : W, D.outDegree v = k) →
      4 * ((k : ℝ) ^ 2) * Real.exp (-neighborhoodDominationRate θ η * (k : ℝ)) ≤ 1 ∧
        Real.exp (-neighborhoodDominationRate θ η) +
          2 * Real.exp (-neighborhoodDominationRate θ η * (k : ℝ)) < 1 := by
  rintro ⟨M, _, h⟩
  have h1 := (h (W := Fin 1) (⊥ : Digraph (Fin 1)) (k := 0) (by simp)
    (by simp) (fun v ↦ by simp)).2
  have hexp : 0 < Real.exp (-neighborhoodDominationRate θ η) := Real.exp_pos _
  simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at h1
  linarith

/-- **Boundary obstruction at `Fintype.card W = 1` for strict $k$-NN digraphs**: when
`Fintype.card W = 1`, `k + 1 ≤ 1` forces `k = 0`, where `M * log 1 = 0 ≤ 0` holds for every
`M > 0` while `exp (-z) + 2 * exp (-z * 0) < 1` fails. -/
theorem not_exists_const_knnStrictOutDigraph_at_one
    {θ η : ℝ} (_ : 0 < θ) (_ : 0 < η) :
    ¬ ∃ M > 0, ∀ {W β : Type} [Fintype W] [PseudoMetricSpace β] (X : W → β) {k : ℕ},
      1 ≤ Fintype.card W → k + 1 ≤ Fintype.card W →
      M * Real.log (Fintype.card W : ℝ) ≤ (k : ℝ) →
      (∀ u : W, Function.Injective (fun v : W ↦ dist (X u) (X v))) →
      4 * ((k : ℝ) ^ 2) * Real.exp (-neighborhoodDominationRate θ η * (k : ℝ)) ≤ 1 ∧
        Real.exp (-neighborhoodDominationRate θ η) +
          2 * Real.exp (-neighborhoodDominationRate θ η * (k : ℝ)) < 1 := by
  rintro ⟨M, _, h⟩
  have h1 := (h (W := Fin 1) (β := ℝ) (fun _ ↦ (0 : ℝ)) (k := 0) (by simp) (by simp)
    (by simp) (fun _ v₁ v₂ _ ↦ Subsingleton.elim v₁ v₂)).2
  have hexp : 0 < Real.exp (-neighborhoodDominationRate θ η) := Real.exp_pos _
  simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at h1
  linarith

/-- **Concrete undirected non-vacuity witness**: on `H = (⊤ : SimpleGraph (Fin 12801))`
(`δ = Δ = 12800`) with `θ = 1 / 4` and `η = 1 / 4`, both sufficient conditions hold and yield a
$\theta$-neighbourhood dominating set of size at most `(3 / 4) * 12801`. -/
theorem exists_nontrivial_neighborhoodDomination_witness :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj) (θ η : ℝ),
      2 ≤ n ∧ 0 < θ ∧ θ < 1 ∧ 0 < η ∧ θ + 2 * η < 1 ∧
        1 ≤ H.minDegree ∧
        4 * ((H.maxDegree : ℝ) ^ 2) *
          Real.exp (-neighborhoodDominationRate θ η * (H.minDegree : ℝ)) ≤ 1 ∧
        Real.exp (-neighborhoodDominationRate θ η) +
          2 * Real.exp (-neighborhoodDominationRate θ η * (H.minDegree : ℝ)) < 1 ∧
        ∃ T : Finset (Fin n),
          IsNeighborhoodDominatingSet H θ T ∧ (T.card : ℝ) ≤ (3 / 4 : ℝ) * (n : ℝ) := by
  let n : ℕ := 12801
  let H : SimpleGraph (Fin n) := ⊤
  let θ : ℝ := 1 / 4
  let η : ℝ := 1 / 4
  have hreg : H.IsRegularOfDegree 12800 := by
    intro v
    have hnf : H.neighborFinset v = Finset.univ.erase v := by
      ext u; simp [H, ne_comm]
    rw [← H.card_neighborFinset_eq_degree, hnf, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin]
    rfl
  have hmin : H.minDegree = 12800 := by
    obtain ⟨v, hv⟩ := H.exists_minimal_degree_vertex
    exact hv.trans (hreg v)
  have hmax : H.maxDegree = 12800 := by
    obtain ⟨v, hv⟩ := H.exists_maximal_degree_vertex
    exact hv.trans (hreg v)
  have hz : neighborhoodDominationRate θ η = 1 / 128 := by
    rw [neighborhoodDominationRate_def]; dsimp [θ, η]; norm_num
  have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp100 : Real.exp (-100 : ℝ) ≤ ((2 : ℝ) ^ 100)⁻¹ := by
    rw [Real.exp_neg]
    have hpow : (2 : ℝ) ^ 100 ≤ Real.exp 100 := by
      have : (2 : ℝ) ^ 100 ≤ (Real.exp 1) ^ 100 :=
        pow_le_pow_left₀ zero_le_two h2_le_exp1 100
      rwa [← Real.exp_nat_mul, show (100 : ℕ) * (1 : ℝ) = 100 by norm_num] at this
    exact inv_anti₀ (by positivity) hpow
  have hexp_z : Real.exp (-(1 / 128 : ℝ)) ≤ 128 / 129 := by
    rw [Real.exp_neg]
    have h1 : (129 / 128 : ℝ) ≤ Real.exp (1 / 128 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 128 : ℝ)]
    have h2 := inv_anti₀ (by norm_num : (0 : ℝ) < 129 / 128) h1
    simpa using h2
  have hcond1 : 4 * ((H.maxDegree : ℝ) ^ 2) *
      Real.exp (-neighborhoodDominationRate θ η * (H.minDegree : ℝ)) ≤ 1 := by
    rw [hmin, hmax, hz, show -(1 / 128 : ℝ) * (12800 : ℕ) = -100 by norm_num]
    calc
      4 * ((12800 : ℕ) : ℝ) ^ 2 * Real.exp (-100 : ℝ)
        ≤ 4 * (12800 : ℝ) ^ 2 * ((2 : ℝ) ^ 100)⁻¹ :=
          mul_le_mul_of_nonneg_left hexp100 (by norm_num)
      _ ≤ 1 := by norm_num
  have hcond2 : Real.exp (-neighborhoodDominationRate θ η) +
      2 * Real.exp (-neighborhoodDominationRate θ η * (H.minDegree : ℝ)) < 1 := by
    rw [hmin, hz, show -(1 / 128 : ℝ) * (12800 : ℕ) = -100 by norm_num]
    calc
      Real.exp (-(1 / 128 : ℝ)) + 2 * Real.exp (-100 : ℝ)
        ≤ 128 / 129 + 2 * ((2 : ℝ) ^ 100)⁻¹ := add_le_add hexp_z (by linarith)
      _ < 1 := by norm_num
  obtain ⟨T, hT, hcard⟩ := exists_isNeighborhoodDominatingSet_card_le H
    (by dsimp [θ]; norm_num) (by dsimp [θ]; norm_num) (by dsimp [η]; norm_num) hcond1 hcond2
  refine ⟨n, H, inferInstance, θ, η, by dsimp [n]; norm_num, by dsimp [θ]; norm_num,
    by dsimp [θ]; norm_num, by dsimp [η]; norm_num, by dsimp [θ, η]; norm_num,
    by rw [hmin]; norm_num, hcond1, hcond2, T, hT, ?_⟩
  rw [Fintype.card_fin] at hcard
  have hcoeff : θ + 2 * η = 3 / 4 := by dsimp [θ, η]; norm_num
  rwa [hcoeff] at hcard

private lemma pow_three_dist_injective (n : ℕ) (u : Fin n) :
    Function.Injective (fun v : Fin n ↦ dist ((3 : ℝ) ^ u.1) ((3 : ℝ) ^ v.1)) := by
  intro v₁ v₂ hdist
  by_contra hne
  have hval_ne : v₁.1 ≠ v₂.1 := fun h ↦ hne (Fin.ext h)
  have hcase : ∀ a b : ℕ, a < b → dist ((3 : ℝ) ^ u.1) ((3 : ℝ) ^ a) ≠
      dist ((3 : ℝ) ^ u.1) ((3 : ℝ) ^ b) := by
    intro a b hab h
    rw [Real.dist_eq, Real.dist_eq] at h
    have ha_lt_b : (3 : ℝ) ^ a < (3 : ℝ) ^ b :=
      pow_lt_pow_right₀ (by norm_num) hab
    have h2a_lt_b : 2 * (3 : ℝ) ^ a < (3 : ℝ) ^ b := by
      have h3a : (3 : ℝ) ^ (a + 1) ≤ (3 : ℝ) ^ b :=
        pow_le_pow_right₀ (by norm_num) hab
      rw [pow_succ] at h3a
      have hpos : (0 : ℝ) < (3 : ℝ) ^ a := by positivity
      linarith
    rcases le_or_gt b u.1 with hbu | hub
    · have hau : (3 : ℝ) ^ a < (3 : ℝ) ^ u.1 :=
        pow_lt_pow_right₀ (by norm_num) (hab.trans_le hbu)
      have hbu' : (3 : ℝ) ^ b ≤ (3 : ℝ) ^ u.1 :=
        pow_le_pow_right₀ (by norm_num) hbu
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h
      linarith
    · rcases le_or_gt u.1 a with hua | hau
      · have hua' : (3 : ℝ) ^ u.1 ≤ (3 : ℝ) ^ a :=
          pow_le_pow_right₀ (by norm_num) hua
        have hub' : (3 : ℝ) ^ u.1 < (3 : ℝ) ^ b :=
          pow_lt_pow_right₀ (by norm_num) (hua.trans_lt hab)
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at h
        linarith
      · have hau' : (3 : ℝ) ^ a < (3 : ℝ) ^ u.1 :=
          pow_lt_pow_right₀ (by norm_num) hau
        have h2u_lt_b : 2 * (3 : ℝ) ^ u.1 < (3 : ℝ) ^ b := by
          have h3u : (3 : ℝ) ^ (u.1 + 1) ≤ (3 : ℝ) ^ b :=
            pow_le_pow_right₀ (by norm_num) hub
          rw [pow_succ] at h3u
          have hpos : (0 : ℝ) < (3 : ℝ) ^ u.1 := by positivity
          linarith
        have hpos_a : (0 : ℝ) < (3 : ℝ) ^ a := by positivity
        rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)] at h
        linarith
  rcases lt_or_gt_of_ne hval_ne with hlt | hgt
  · exact hcase v₁.1 v₂.1 hlt hdist
  · exact hcase v₂.1 v₁.1 hgt hdist.symm

/-- **Strictly asymmetric metric $k$-NN digraph witness**: on `Fin 12802` embedded in `ℝ` via
`X i = (3 : ℝ) ^ i.1` with `k = 12800`, `θ = 1 / 4`, and `η = 1 / 4`, BOTH `knnOutDigraph X k`
and the loopless `knnStrictOutDigraph X k` are strictly asymmetric (`¬ IsSymmetric`), have
constant out-degree `12800`, satisfy both sufficient conditions `h1` and `h2`, and admit
$\theta$-out-neighbourhood dominating sets of cardinality at most `(3 / 4) * 12802`. -/
theorem exists_asymmetric_knnDigraph_domination_witness :
    ∃ (n k : ℕ) (X : Fin n → ℝ) (θ η : ℝ),
      2 ≤ n ∧ k + 1 ≤ n ∧ 0 < θ ∧ θ < 1 ∧ 0 < η ∧ θ + 2 * η < 1 ∧
        (∀ u : Fin n, Function.Injective (fun v : Fin n ↦ dist (X u) (X v))) ∧
        (∀ u : Fin n, (knnOutDigraph X k).outDegree u = k) ∧
        (∀ u : Fin n, (knnStrictOutDigraph X k).outDegree u = k) ∧
        ¬ (knnOutDigraph X k).IsSymmetric ∧
        ¬ (knnStrictOutDigraph X k).IsSymmetric ∧
        4 * ((k : ℝ) ^ 2) * Real.exp (-neighborhoodDominationRate θ η * (k : ℝ)) ≤ 1 ∧
        Real.exp (-neighborhoodDominationRate θ η) +
          2 * Real.exp (-neighborhoodDominationRate θ η * (k : ℝ)) < 1 ∧
        (∃ S : Finset (Fin n),
          IsOutNeighborhoodDominatingSet (knnOutDigraph X k) θ S ∧
            (S.card : ℝ) ≤ (3 / 4 : ℝ) * (n : ℝ)) ∧
        (∃ S : Finset (Fin n),
          IsOutNeighborhoodDominatingSet (knnStrictOutDigraph X k) θ S ∧
            (S.card : ℝ) ≤ (3 / 4 : ℝ) * (n : ℝ)) := by
  classical
  let k : ℕ := 12800
  let X : Fin 12802 → ℝ := fun i ↦ (3 : ℝ) ^ i.1
  let θ : ℝ := 1 / 4
  let η : ℝ := 1 / 4
  have hinj : ∀ u : Fin 12802, Function.Injective (fun v : Fin 12802 ↦ dist (X u) (X v)) :=
    pow_three_dist_injective 12802
  have hdeg_in : ∀ u : Fin 12802, (knnOutDigraph X k).outDegree u = k :=
    outDegree_knnOutDigraph_eq X (by dsimp [k]; norm_num) hinj
  have hdeg_st : ∀ u : Fin 12802, (knnStrictOutDigraph X k).outDegree u = k :=
    outDegree_knnStrictOutDigraph_eq X (by dsimp [k]; norm_num) hinj
  let vtop : Fin 12802 := ⟨12801, by omega⟩
  let v1 : Fin 12802 := ⟨1, by omega⟩
  let v2 : Fin 12802 := ⟨2, by omega⟩
  have hvtop : vtop.1 = 12801 := rfl
  have h0val : ((0 : Fin 12802) : ℕ) = 0 := rfl
  have h1val : ((1 : Fin 12802) : ℕ) = 1 := rfl
  have htop_filter : ∀ {m : ℕ} (hm : m ≤ 12801),
      (Finset.univ.filter fun w : Fin 12802 ↦
        dist (X vtop) (X w) ≤ dist (X vtop) (X ⟨m, by omega⟩)) =
        Finset.univ.filter fun w : Fin 12802 ↦ m ≤ w.1 := by
    intro m hm
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Real.dist_eq, X]
    rw [hvtop]
    have hw_le : (3 : ℝ) ^ w.1 ≤ (3 : ℝ) ^ 12801 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hm_le : (3 : ℝ) ^ m ≤ (3 : ℝ) ^ 12801 :=
      pow_le_pow_right₀ (by norm_num) hm
    rw [abs_of_nonneg (sub_nonneg.mpr hw_le), abs_of_nonneg (sub_nonneg.mpr hm_le)]
    constructor <;> intro h
    · by_contra hlt
      push Not at hlt
      have hpow : (3 : ℝ) ^ w.1 < (3 : ℝ) ^ m := pow_lt_pow_right₀ (by norm_num) hlt
      exact absurd ((sub_le_sub_iff_left ((3 : ℝ) ^ 12801)).mp h) (not_le_of_gt hpow)
    · exact sub_le_sub_left (pow_le_pow_right₀ (by norm_num) h) ((3 : ℝ) ^ 12801)
  have hcount_top_v2 : ProbabilityTheory.knnCloserOrEqualCount X (X vtop) v2 = 12800 := by
    rw [ProbabilityTheory.knnCloserOrEqualCount_def]
    change (Finset.univ.filter fun w : Fin 12802 ↦
      dist (X vtop) (X w) ≤ dist (X vtop) (X v2)).card = 12800
    rw [htop_filter (m := 2) (by omega)]
    have hset : (Finset.univ.filter fun w : Fin 12802 ↦ 2 ≤ w.1) =
        ((Finset.univ : Finset (Fin 12802)).erase 0).erase 1 := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
        Fin.ext_iff, h0val, h1val, and_true]
      omega
    have h1mem : (1 : Fin 12802) ∈ (Finset.univ : Finset (Fin 12802)).erase 0 :=
      Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩
    rw [hset, Finset.card_erase_of_mem h1mem, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  have hcount_top_v1 : ProbabilityTheory.knnCloserOrEqualCount X (X vtop) v1 = 12801 := by
    rw [ProbabilityTheory.knnCloserOrEqualCount_def]
    change (Finset.univ.filter fun w : Fin 12802 ↦
      dist (X vtop) (X w) ≤ dist (X vtop) (X v1)).card = 12801
    rw [htop_filter (m := 1) (by omega)]
    have hset : (Finset.univ.filter fun w : Fin 12802 ↦ 1 ≤ w.1) =
        (Finset.univ : Finset (Fin 12802)).erase 0 := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
        Fin.ext_iff, h0val, and_true]
      omega
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hcount_all_vtop : ∀ {i : Fin 12802}, i.1 ≤ 2 →
      ProbabilityTheory.knnCloserOrEqualCount X (X i) vtop = 12802 := by
    intro i hi
    rw [ProbabilityTheory.knnCloserOrEqualCount_def]
    have hset : (Finset.univ.filter fun w : Fin 12802 ↦
        dist (X i) (X w) ≤ dist (X i) (X vtop)) = Finset.univ := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Real.dist_eq, X]
      rw [hvtop]
      have hi_le : (3 : ℝ) ^ i.1 ≤ 9 :=
        (pow_le_pow_right₀ (by norm_num) hi).trans (by norm_num)
      have htop_ge : (27 : ℝ) ≤ (3 : ℝ) ^ 12801 :=
        (by norm_num : (27 : ℝ) ≤ (3 : ℝ) ^ 3).trans (pow_le_pow_right₀ (by norm_num) (by omega))
      have hw_le : (3 : ℝ) ^ w.1 ≤ (3 : ℝ) ^ 12801 :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hw_nn : (0 : ℝ) ≤ (3 : ℝ) ^ w.1 := by positivity
      have hle_top : (3 : ℝ) ^ i.1 ≤ (3 : ℝ) ^ 12801 :=
        (hi_le.trans (by norm_num)).trans htop_ge
      have hrhs : |(3 : ℝ) ^ i.1 - (3 : ℝ) ^ 12801| = (3 : ℝ) ^ 12801 - (3 : ℝ) ^ i.1 := by
        rw [abs_of_nonpos (sub_nonpos.mpr hle_top), neg_sub]
      have hl : -((3 : ℝ) ^ 12801 - (3 : ℝ) ^ i.1) ≤ (3 : ℝ) ^ i.1 - (3 : ℝ) ^ w.1 := by
        rw [neg_sub]
        exact sub_le_sub_left hw_le _
      have hr : (3 : ℝ) ^ i.1 - (3 : ℝ) ^ w.1 ≤ (3 : ℝ) ^ 12801 - (3 : ℝ) ^ i.1 := by
        have h18 : (3 : ℝ) ^ i.1 - (3 : ℝ) ^ w.1 ≤ 18 - (3 : ℝ) ^ i.1 := by
          linarith [hi_le, hw_nn]
        exact h18.trans (sub_le_sub_right ((by norm_num : (18 : ℝ) ≤ 27).trans htop_ge) _)
      rw [hrhs]
      exact abs_le.mpr ⟨hl, hr⟩
    rw [hset, Finset.card_univ, Fintype.card_fin]
  have hnot_sym_in : ¬ (knnOutDigraph X k).IsSymmetric := by
    intro hsym
    have hadj : (knnOutDigraph X k).Adj vtop v2 := by
      rw [knnOutDigraph_adj, ProbabilityTheory.mem_knnSet_iff, hcount_top_v2]
    have hrev := hsym hadj
    rw [knnOutDigraph_adj, ProbabilityTheory.mem_knnSet_iff,
      hcount_all_vtop (i := v2) (by decide)] at hrev
    dsimp [k] at hrev
    omega
  have hnot_sym_st : ¬ (knnStrictOutDigraph X k).IsSymmetric := by
    intro hsym
    have hadj : (knnStrictOutDigraph X k).Adj vtop v1 := by
      rw [knnStrictOutDigraph_adj, ProbabilityTheory.mem_knnSet_iff, hcount_top_v1]
      exact ⟨by decide, by dsimp [k]; norm_num⟩
    have hrev := hsym hadj
    rw [knnStrictOutDigraph_adj, ProbabilityTheory.mem_knnSet_iff,
      hcount_all_vtop (i := v1) (by decide)] at hrev
    obtain ⟨_, hrev2⟩ := hrev
    dsimp [k] at hrev2
    omega
  have hz : neighborhoodDominationRate θ η = 1 / 128 := by
    rw [neighborhoodDominationRate_def]; dsimp [θ, η]; norm_num
  have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp100 : Real.exp (-100 : ℝ) ≤ ((2 : ℝ) ^ 100)⁻¹ := by
    rw [Real.exp_neg]
    have hpow : (2 : ℝ) ^ 100 ≤ Real.exp 100 := by
      have : (2 : ℝ) ^ 100 ≤ (Real.exp 1) ^ 100 :=
        pow_le_pow_left₀ zero_le_two h2_le_exp1 100
      rwa [← Real.exp_nat_mul, show (100 : ℕ) * (1 : ℝ) = 100 by norm_num] at this
    exact inv_anti₀ (by positivity) hpow
  have hexp_z : Real.exp (-(1 / 128 : ℝ)) ≤ 128 / 129 := by
    rw [Real.exp_neg]
    have h1 : (129 / 128 : ℝ) ≤ Real.exp (1 / 128 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 128 : ℝ)]
    have h2 := inv_anti₀ (by norm_num : (0 : ℝ) < 129 / 128) h1
    simpa using h2
  have hcond1 : 4 * ((k : ℝ) ^ 2) * Real.exp (-neighborhoodDominationRate θ η * (k : ℝ)) ≤ 1 := by
    rw [hz]; dsimp [k]; rw [show -(1 / 128 : ℝ) * (12800 : ℝ) = -100 by norm_num]
    calc
      4 * (12800 : ℝ) ^ 2 * Real.exp (-100 : ℝ)
        ≤ 4 * (12800 : ℝ) ^ 2 * ((2 : ℝ) ^ 100)⁻¹ :=
          mul_le_mul_of_nonneg_left hexp100 (by norm_num)
      _ ≤ 1 := by norm_num
  have hcond2 : Real.exp (-neighborhoodDominationRate θ η) +
      2 * Real.exp (-neighborhoodDominationRate θ η * (k : ℝ)) < 1 := by
    rw [hz]; dsimp [k]; rw [show -(1 / 128 : ℝ) * (12800 : ℝ) = -100 by norm_num]
    calc
      Real.exp (-(1 / 128 : ℝ)) + 2 * Real.exp (-100 : ℝ)
        ≤ 128 / 129 + 2 * ((2 : ℝ) ^ 100)⁻¹ := add_le_add hexp_z (by linarith)
      _ < 1 := by norm_num
  obtain ⟨S_in, hS_in, _, hcard_in⟩ := exists_isOutNeighborhoodDominatingSet_knnOutDigraph X
    (by dsimp [k]; norm_num) hinj (by dsimp [θ]; norm_num) (by dsimp [θ]; norm_num)
    (by dsimp [η]; norm_num) hcond1 hcond2
  obtain ⟨S_st, hS_st, _, hcard_st⟩ := exists_isOutNeighborhoodDominatingSet_knnStrictOutDigraph X
    (by dsimp [k]; norm_num) hinj (by dsimp [θ]; norm_num) (by dsimp [θ]; norm_num)
    (by dsimp [η]; norm_num) hcond1 hcond2
  rw [Fintype.card_fin] at hcard_in hcard_st
  have hcoeff : θ + 2 * η = 3 / 4 := by dsimp [θ, η]; norm_num
  rw [hcoeff] at hcard_in hcard_st
  exact ⟨12802, k, X, θ, η, by norm_num, by dsimp [k]; norm_num,
    by dsimp [θ]; norm_num, by dsimp [θ]; norm_num, by dsimp [η]; norm_num,
    by dsimp [θ, η]; norm_num, hinj, hdeg_in, hdeg_st, hnot_sym_in, hnot_sym_st,
    hcond1, hcond2, ⟨S_in, hS_in, hcard_in⟩, ⟨S_st, hS_st, hcard_st⟩⟩

end RegularAndWitnesses

end Papers.arxiv_2309_13653
