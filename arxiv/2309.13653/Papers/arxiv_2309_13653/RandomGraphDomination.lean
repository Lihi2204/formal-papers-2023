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

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import Papers.arxiv_2309_13653.NeighborhoodDomination

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Random Graph Optimality of Neighbourhood Domination (Theorem 2(b)) and $n = 1$ Counterexample

Formalization of Theorem 2(b) (`\label{res_one}`, `\label{low_bound}`) of Section 3
(`\label{sec_neigh}`) of Ghurumuruhan Ganesan,
*"Probabilistic Bounds for Data Storage with Feature Selection and Undersampling"*
(`arXiv:2309.13653v1`), building on `Papers.«arxiv-2309.13653».NeighborhoodDomination`.

## Main declarations

- `Papers.«arxiv-2309.13653».sum_relDegree_eq_two_mul_internalEdgeCount`,
  `Papers.«arxiv-2309.13653».hasLaw_relDegree_univ_binomialRandom`,
  `Papers.«arxiv-2309.13653».hasLaw_edgeSet_ncard_binomialRandom`,
  `Papers.«arxiv-2309.13653».hasLaw_internalEdgeCount_binomialRandom`:
  handshaking identity $\sum_{v \in S} d_S(v) = 2 m(S)$ and exact binomial distributions of vertex
  degrees and internal edge counts under $G(V, p)$.
- `Papers.«arxiv-2309.13653».exists_constants_binomialRandom_minNeighborhoodDominatingSize`,
  `not_exists_constants_binomialRandom_minNeighborhoodDominatingSize_at_one` (in
  `Papers.«arxiv-2309.13653»`),
  `Papers.«arxiv-2309.13653».binomialRandom_nonvacuity`:
  Theorem 2(b) (`\label{res_one}`, `\label{low_bound}`, with the sharp `2 ≤ n` repair), the
  `n = 1` counterexample refuting the unguarded statement, and a concrete non-vacuity witness at
  `θ = 1 / 2`, `ε = 1 / 4`, `p = 1 / 2`.
-/

public section

namespace Papers.arxiv_2309_13653

open Finset MeasureTheory ProbabilityTheory Real SimpleGraph unitInterval
open scoped ENNReal NNReal ProbabilityTheory


/-! ### 4. High-Probability Optimality in Erdős–Rényi Random Graphs $G(\mathrm{Fin}\;n, p)$ -/

section RandomGraphOptimality

variable {V : Type*}

private instance instIsProbabilityMeasureBinomialRandom (W : Type*) [Countable W]
    (p : unitInterval) : IsProbabilityMeasure G(W, p) := by
  rw [← binomialRandomMeasure_eq_binomialRandom]
  infer_instance

/-- Handshaking identity on an induced subgraph: the sum of relative degrees `G.relDegree v S` over
`v ∈ S` equals `2 * internalEdgeCount G S`. -/
theorem sum_relDegree_eq_two_mul_internalEdgeCount (G : SimpleGraph V) (S : Finset V) :
    ∑ v ∈ S, G.relDegree v S = 2 * internalEdgeCount G S := by
  classical
  let G' : SimpleGraph S := G.induce (S : Set V)
  have hdeg : ∀ v : S, G'.degree v = G.relDegree v.1 S := fun v ↦ by
    rw [G.relDegree_eq_card_filter v.1 S, ← G'.card_neighborFinset_eq_degree v]
    refine Finset.card_nbij Subtype.val
      (fun u hu ↦ Finset.mem_filter.mpr ⟨u.2, (G'.mem_neighborFinset v u).mp hu⟩)
      Subtype.val_injective.injOn ?_
    intro w hw
    obtain ⟨hwS, hadj⟩ := Finset.mem_filter.mp hw
    exact ⟨⟨w, hwS⟩, (G'.mem_neighborFinset v ⟨w, hwS⟩).mpr hadj, rfl⟩
  have hsum : ∑ v ∈ S, G.relDegree v S = ∑ v : S, G'.degree v := by
    rw [← Finset.sum_attach S (fun w ↦ G.relDegree w S)]
    refine Finset.sum_equiv (Equiv.refl S) (fun v ↦ by simp) (fun v _ ↦ (hdeg v).symm)
  have hedge : internalEdgeCount G S = #G'.edgeFinset := by
    rw [internalEdgeCount_def]
    change G'.edgeSet.ncard = #G'.edgeFinset
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
  rw [hsum, hedge, G'.sum_degrees_eq_twice_card_edges]

private lemma hasLaw_ncard_edgeSet_inter_binomialRandom [Finite V] (p : unitInterval)
    {w : Set (Sym2 V)} (hw : w ⊆ Sym2.diagSetᶜ) :
    HasLaw (fun G : SimpleGraph V ↦ (G.edgeSet ∩ w).ncard) Bin(w.ncard, p) G(V, p) := by
  have hm : Measurable (fun G : SimpleGraph V ↦ (G.edgeSet ∩ w).ncard) :=
    fun _ _ ↦ (Set.toFinite _).measurableSet
  refine ⟨hm.aemeasurable, ?_⟩
  rw [binomialRandom_eq_map, Measure.map_map hm measurable_fromEdgeSet]
  have hcomp : (fun G : SimpleGraph V ↦ (G.edgeSet ∩ w).ncard) ∘ fromEdgeSet =
      Set.ncard ∘ (fun S : Set (Sym2 V) ↦ S ∩ w) := by
    ext S
    simp only [Function.comp_apply, edgeSet_fromEdgeSet]
    congr 1; ext e
    exact ⟨fun ⟨⟨heS, _⟩, hew⟩ ↦ ⟨heS, hew⟩, fun ⟨heS, hew⟩ ↦ ⟨⟨heS, hw hew⟩, hew⟩⟩
  have hm_ncard : Measurable (Set.ncard : Set (Sym2 V) → ℕ) :=
    fun _ _ ↦ (Set.toFinite _).measurableSet
  rw [hcomp, ← Measure.map_map hm_ncard (ProbabilityTheory.measurable_inter_const w),
    ProbabilityTheory.map_inter_setBernoulli, Set.inter_eq_right.mpr hw]
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [map_ncard_setBernoulli_singleton (Set.toFinite w) p k, binomial_singleton]

/-- Under `G(V, p)`, the degree `G.relDegree v Finset.univ` of any fixed vertex `v : V` has law
`Bin(Fintype.card V - 1, p)`. -/
theorem hasLaw_relDegree_univ_binomialRandom [Fintype V] (p : unitInterval) (v : V) :
    HasLaw (fun G : SimpleGraph V ↦ G.relDegree v Finset.univ)
      Bin(Fintype.card V - 1, p) G(V, p) := by
  classical
  let f : V → Sym2 V := fun u ↦ s(v, u)
  have hf : Function.Injective f := fun u₁ u₂ h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  let w : Set (Sym2 V) := f '' {u : V | u ≠ v}
  have hw : w ⊆ Sym2.diagSetᶜ := by
    rintro _ ⟨u, hu, rfl⟩
    change ¬ (s(v, u)).IsDiag
    rw [Sym2.mk_isDiag_iff]
    exact Ne.symm hu
  have hcard : w.ncard = Fintype.card V - 1 := by
    rw [Set.ncard_image_of_injective _ hf]
    have hset : ({u : V | u ≠ v} : Set V) = ((Finset.univ.erase v : Finset V) : Set V) := by
      ext u; simp
    rw [hset, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  have hfun : (fun G : SimpleGraph V ↦ G.relDegree v Finset.univ) =
      fun G : SimpleGraph V ↦ (G.edgeSet ∩ w).ncard := by
    ext G
    rw [G.relDegree_univ_eq_ncard_neighborSet v, ← Set.ncard_image_of_injective _ hf]
    congr 1; ext e
    refine ⟨fun ⟨u, hu, he⟩ ↦ ⟨?_, u, hu.ne', he⟩,
      fun ⟨heG, u, _, he⟩ ↦ ⟨u, ?_, he⟩⟩
    · rw [← he]; exact G.mem_edgeSet.mpr hu
    · rw [← he] at heG; exact G.mem_edgeSet.mp heG
  rw [hfun, ← hcard]
  exact hasLaw_ncard_edgeSet_inter_binomialRandom p hw

/-- Under `G(V, p)`, the total number of edges `G.edgeSet.ncard` has law
`Bin((Fintype.card V).choose 2, p)`. -/
theorem hasLaw_edgeSet_ncard_binomialRandom [Fintype V] (p : unitInterval) :
    HasLaw (fun G : SimpleGraph V ↦ G.edgeSet.ncard)
      Bin((Fintype.card V).choose 2, p) G(V, p) := by
  classical
  have hcard : (Sym2.diagSetᶜ : Set (Sym2 V)).ncard = (Fintype.card V).choose 2 := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Sym2.card_diagSet_compl]
  have hfun : (fun G : SimpleGraph V ↦ G.edgeSet.ncard) =
      fun G : SimpleGraph V ↦ (G.edgeSet ∩ Sym2.diagSetᶜ).ncard := by
    ext G
    rw [Set.inter_eq_left.mpr G.edgeSet_subset_compl_diagSet]
  rw [hfun, ← hcard]
  exact hasLaw_ncard_edgeSet_inter_binomialRandom p Set.Subset.rfl

/-- Under `G(V, p)`, for any vertex subset `S : Finset V`, the internal edge count
`internalEdgeCount G S` has law `Bin(S.card.choose 2, p)`. -/
theorem hasLaw_internalEdgeCount_binomialRandom [Countable V] (p : unitInterval) (S : Finset V) :
    HasLaw (fun G : SimpleGraph V ↦ internalEdgeCount G S) Bin(S.card.choose 2, p) G(V, p) := by
  have hcomap : HasLaw (SimpleGraph.comap (Subtype.val : S → V)) G(S, p) G(V, p) :=
    ⟨(measurable_comap Subtype.val).aemeasurable,
      map_comap_binomialRandom Subtype.val_injective p⟩
  have hlawS : HasLaw (fun H : SimpleGraph S ↦ H.edgeSet.ncard)
      Bin((Fintype.card S).choose 2, p) G(S, p) :=
    hasLaw_edgeSet_ncard_binomialRandom p
  rw [Fintype.card_coe] at hlawS
  have hfun : (fun G : SimpleGraph V ↦ internalEdgeCount G S) =
      (fun H : SimpleGraph S ↦ H.edgeSet.ncard) ∘ SimpleGraph.comap (Subtype.val : S → V) :=
    funext fun G ↦ internalEdgeCount_def G S
  rw [hfun]
  exact hlawS.comp hcomap

private lemma binomialRandom_minDegree_lt_half_le {n : ℕ} (hn : 4 ≤ n) (p : unitInterval) :
    (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) | ∃ v : Fin n,
          (G.relDegree v Finset.univ : ℝ) < (n : ℝ) * (p : ℝ) / 2} ≤
      (n : ℝ) * Real.exp (-(1 / 24 : ℝ) * (n : ℝ) * (p : ℝ)) := by
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hsub : {G : SimpleGraph (Fin n) | ∃ v : Fin n,
        (G.relDegree v Finset.univ : ℝ) < (n : ℝ) * (p : ℝ) / 2} ⊆
      ⋃ v ∈ (Finset.univ : Finset (Fin n)),
        {G : SimpleGraph (Fin n) |
          (G.relDegree v Finset.univ : ℝ) ≤
            (1 - (1 / 3 : ℝ)) * ((p : ℝ) * ((n - 1 : ℕ) : ℝ))} := by
    intro G ⟨v, hv⟩
    refine Set.mem_biUnion (Finset.mem_univ v) ?_
    simp only [Set.mem_ofPred_eq]
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [hn1]
    nlinarith [p.2.1]
  refine ((measureReal_mono hsub (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le _ _)).trans ?_
  have hterm : ∀ v ∈ (Finset.univ : Finset (Fin n)),
      (G(Fin n, p)).real {G : SimpleGraph (Fin n) |
          (G.relDegree v Finset.univ : ℝ) ≤
            (1 - (1 / 3 : ℝ)) * ((p : ℝ) * ((n - 1 : ℕ) : ℝ))} ≤
        Real.exp (-(1 / 24 : ℝ) * (n : ℝ) * (p : ℝ)) := by
    intro v _
    have hlaw : HasLaw (fun G : SimpleGraph (Fin n) ↦ G.relDegree v Finset.univ)
        Bin(n - 1, p) G(Fin n, p) := by
      simpa [Fintype.card_fin] using hasLaw_relDegree_univ_binomialRandom p v
    refine (measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial hlaw (by norm_num)).trans ?_
    refine Real.exp_le_exp.mpr ?_
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [hn1]
    nlinarith [p.2.1]
  calc
    ∑ v ∈ (Finset.univ : Finset (Fin n)),
        (G(Fin n, p)).real {G : SimpleGraph (Fin n) |
          (G.relDegree v Finset.univ : ℝ) ≤
            (1 - (1 / 3 : ℝ)) * ((p : ℝ) * ((n - 1 : ℕ) : ℝ))}
      ≤ ∑ _v ∈ (Finset.univ : Finset (Fin n)),
          Real.exp (-(1 / 24 : ℝ) * (n : ℝ) * (p : ℝ)) := Finset.sum_le_sum hterm
    _ = (n : ℝ) * Real.exp (-(1 / 24 : ℝ) * (n : ℝ) * (p : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma binomialRandom_degree_lt_one_sub_le {n : ℕ} (hn : 4 ≤ n) (p : unitInterval)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) | ∃ v : Fin n,
          (G.relDegree v Finset.univ : ℝ) <
            (1 - δ) * ((p : ℝ) * ((n - 1 : ℕ) : ℝ))} ≤
      (n : ℝ) * Real.exp (-(3 * δ ^ 2 / 8) * (n : ℝ) * (p : ℝ)) := by
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hsub : {G : SimpleGraph (Fin n) | ∃ v : Fin n,
        (G.relDegree v Finset.univ : ℝ) <
          (1 - δ) * ((p : ℝ) * ((n - 1 : ℕ) : ℝ))} ⊆
      ⋃ v ∈ (Finset.univ : Finset (Fin n)),
        {G : SimpleGraph (Fin n) |
          (G.relDegree v Finset.univ : ℝ) ≤
            (1 - δ) * ((p : ℝ) * ((n - 1 : ℕ) : ℝ))} := by
    intro G ⟨v, hv⟩
    exact Set.mem_biUnion (Finset.mem_univ v) hv.le
  refine ((measureReal_mono hsub (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le _ _)).trans ?_
  have hterm : ∀ v ∈ (Finset.univ : Finset (Fin n)),
      (G(Fin n, p)).real {G : SimpleGraph (Fin n) |
          (G.relDegree v Finset.univ : ℝ) ≤
            (1 - δ) * ((p : ℝ) * ((n - 1 : ℕ) : ℝ))} ≤
        Real.exp (-(3 * δ ^ 2 / 8) * (n : ℝ) * (p : ℝ)) := by
    intro v _
    have hlaw : HasLaw (fun G : SimpleGraph (Fin n) ↦ G.relDegree v Finset.univ)
        Bin(n - 1, p) G(Fin n, p) := by
      simpa [Fintype.card_fin] using hasLaw_relDegree_univ_binomialRandom p v
    refine (measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial hlaw hδ).trans ?_
    refine Real.exp_le_exp.mpr ?_
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h34 : (3 : ℝ) * (n : ℝ) ≤ 4 * ((n : ℝ) - 1) := by linarith
    have hmul := mul_le_mul_of_nonneg_right h34 (mul_nonneg p.2.1 (sq_nonneg δ))
    rw [hn1]
    linarith
  calc
    ∑ v ∈ (Finset.univ : Finset (Fin n)),
        (G(Fin n, p)).real {G : SimpleGraph (Fin n) |
          (G.relDegree v Finset.univ : ℝ) ≤
            (1 - δ) * ((p : ℝ) * ((n - 1 : ℕ) : ℝ))}
      ≤ ∑ _v ∈ (Finset.univ : Finset (Fin n)),
          Real.exp (-(3 * δ ^ 2 / 8) * (n : ℝ) * (p : ℝ)) := Finset.sum_le_sum hterm
    _ = (n : ℝ) * Real.exp (-(3 * δ ^ 2 / 8) * (n : ℝ) * (p : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma cast_choose_two (k : ℕ) :
    (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  induction k with
  | zero => norm_num
  | succ m ih =>
    rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right, Nat.cast_add, ih, Nat.cast_succ]
    ring

private lemma choose_two_cast_ge_of_ge {k : ℕ} {c : ℝ} (hc : 2 ≤ c) (hk : c ≤ (k : ℝ)) :
    c ^ 2 / 4 ≤ (k.choose 2 : ℝ) := by
  rw [cast_choose_two]
  have h1 : c / 2 ≤ (k : ℝ) - 1 := by linarith
  have h2 := mul_le_mul hk h1 (by linarith) (by linarith)
  linarith

private lemma choose_two_cast_le_sq_div_two (k : ℕ) :
    (k.choose 2 : ℝ) ≤ (k : ℝ) ^ 2 / 2 := by
  rw [cast_choose_two]
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  linarith

private lemma binomialRandom_internalEdgeCount_union_le {n k : ℕ} (p : unitInterval)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) | ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          (1 + δ) * ((p : ℝ) * (k.choose 2 : ℝ)) ≤ (internalEdgeCount G S : ℝ)} ≤
      (2 : ℝ) ^ n * Real.exp (-((p : ℝ) * (k.choose 2 : ℝ)) * δ ^ 2 / 3) := by
  have hsub : {G : SimpleGraph (Fin n) | ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (1 + δ) * ((p : ℝ) * (k.choose 2 : ℝ)) ≤ (internalEdgeCount G S : ℝ)} ⊆
      ⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        {G : SimpleGraph (Fin n) |
          (1 + δ) * ((p : ℝ) * (k.choose 2 : ℝ)) ≤ (internalEdgeCount G S : ℝ)} := by
    intro G ⟨S, hS, hge⟩
    exact Set.mem_biUnion hS hge
  refine ((measureReal_mono hsub (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le _ _)).trans ?_
  have hterm : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (G(Fin n, p)).real {G : SimpleGraph (Fin n) |
          (1 + δ) * ((p : ℝ) * (k.choose 2 : ℝ)) ≤ (internalEdgeCount G S : ℝ)} ≤
        Real.exp (-((p : ℝ) * (k.choose 2 : ℝ)) * δ ^ 2 / 3) := by
    intro S hS
    have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    simpa [hcard] using measureReal_ge_one_add_mul_le_exp_div_three_of_hasLaw_binomial
      (hasLaw_internalEdgeCount_binomialRandom p S) hδ0 hδ1
  have hchoose_le : (n.choose k : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast Nat.choose_le_two_pow n k
  calc
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (G(Fin n, p)).real {G : SimpleGraph (Fin n) |
          (1 + δ) * ((p : ℝ) * (k.choose 2 : ℝ)) ≤ (internalEdgeCount G S : ℝ)}
      ≤ ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          Real.exp (-((p : ℝ) * (k.choose 2 : ℝ)) * δ ^ 2 / 3) := Finset.sum_le_sum hterm
    _ = (n.choose k : ℝ) * Real.exp (-((p : ℝ) * (k.choose 2 : ℝ)) * δ ^ 2 / 3) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ n * Real.exp (-((p : ℝ) * (k.choose 2 : ℝ)) * δ ^ 2 / 3) :=
        mul_le_mul_of_nonneg_right hchoose_le (Real.exp_pos _).le

private lemma minNeighborhoodDominatingSize_ge_of_degree_and_internalEdgeCount
    {n k : ℕ} (hn1 : 1 ≤ n) (hn_pos : (0 : ℝ) < (n : ℝ))
    {p : unitInterval} (G : SimpleGraph (Fin n))
    {θ ε ε₀ ζ δ_deg δ_edge : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hε₀_pos : 0 < ε₀) (hε₀_le_ε : ε₀ ≤ ε) (hε₀_le_θ : ε₀ ≤ θ / 2)
    (hζ_def : ζ = θ - ε₀ / 2) (hδ_deg_def : δ_deg = ε₀ / (8 * θ))
    (hδ_edge_def : δ_edge = ε₀ / (4 * θ)) (hδ_edge_pos : 0 < δ_edge)
    (hn_ge_16 : 16 / ε₀ ≤ (n : ℝ)) (hk_le : (k : ℝ) ≤ ζ * (n : ℝ))
    (hk_gt : (θ - ε₀) * (n : ℝ) < (k : ℝ))
    (hB2 : ∀ v : Fin n,
      (1 - δ_deg) * ((p : ℝ) * ((n - 1 : ℕ) : ℝ)) ≤ (G.relDegree v Finset.univ : ℝ))
    (hB3 : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (internalEdgeCount G S : ℝ) < (1 + δ_edge) * ((p : ℝ) * (k.choose 2 : ℝ))) :
    (θ - ε) * (n : ℝ) ≤ (minNeighborhoodDominatingSize G θ : ℝ) := by
  have hp_nn : 0 ≤ (p : ℝ) := p.2.1
  by_contra! hlt_min
  obtain ⟨T, hT, hTcard⟩ := exists_isNeighborhoodDominatingSet_card_eq_min G hθ1
  have hT_lt_k : T.card ≤ k := by
    have : (T.card : ℝ) < (k : ℝ) := by
      rw [hTcard]
      exact hlt_min.trans
        (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) hn_pos.le) hk_gt)
    exact_mod_cast this.le
  have hk_le_n : k ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    have hζ1 : ζ ≤ 1 := by linarith [hζ_def]
    have : (k : ℝ) ≤ (n : ℝ) :=
      hk_le.trans (by simpa using mul_le_mul_of_nonneg_right hζ1 hn_pos.le)
    exact_mod_cast this
  obtain ⟨S, hTS, hScard⟩ := Finset.exists_superset_card_eq hT_lt_k hk_le_n
  have hS_dom : IsNeighborhoodDominatingSet G θ S := hT.mono hTS
  have hS_mem : S ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩
  refine (hB3 S hS_mem).not_ge ?_
  have hhand : 2 * (internalEdgeCount G S : ℝ) = ∑ v ∈ S, (G.relDegree v S : ℝ) := by
    exact_mod_cast (sum_relDegree_eq_two_mul_internalEdgeCount G S).symm
  have hn1_ge : (1 - δ_deg) * (n : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn1, Nat.cast_one]
    have : 1 ≤ δ_deg * (n : ℝ) := by
      rw [hδ_deg_def, div_mul_eq_mul_div, one_le_div (by positivity)]
      have h16 : 16 ≤ (n : ℝ) * ε₀ := (div_le_iff₀ hε₀_pos).mp hn_ge_16
      linarith
    linarith
  have hdeg_all : ∀ v ∈ S,
      (θ - ε₀ / 4) * (n : ℝ) * (p : ℝ) ≤ (G.relDegree v S : ℝ) := fun v _ ↦ by
    refine (?_ : (θ - ε₀ / 4) * (n : ℝ) * (p : ℝ) ≤
        θ * (G.relDegree v Finset.univ : ℝ)).trans (isNeighborhoodDominatingSet_iff.mp hS_dom v)
    have hv := hB2 v
    have h1 : (θ - ε₀ / 4) ≤ θ * (1 - δ_deg) ^ 2 := by
      have : θ * (1 - 2 * δ_deg) ≤ θ * (1 - δ_deg) ^ 2 := by nlinarith [sq_nonneg δ_deg]
      have h2 : θ * (1 - 2 * δ_deg) = θ - ε₀ / 4 := by
        rw [hδ_deg_def]; field_simp [hθ0.ne']; ring
      linarith
    have h2 : (1 - δ_deg) ^ 2 * (n : ℝ) * (p : ℝ) ≤
        (1 - δ_deg) * ((p : ℝ) * ((n - 1 : ℕ) : ℝ)) := by
      have h1d : 0 ≤ 1 - δ_deg := by
        rw [hδ_deg_def, sub_nonneg, div_le_one (by positivity)]; linarith
      have hm1 := mul_le_mul_of_nonneg_left hn1_ge h1d
      have hm2 := mul_le_mul_of_nonneg_right hm1 hp_nn
      linarith [show (1 - δ_deg) * ((1 - δ_deg) * (n : ℝ)) * (p : ℝ) =
        (1 - δ_deg) ^ 2 * (n : ℝ) * (p : ℝ) by ring,
        show (1 - δ_deg) * ((n - 1 : ℕ) : ℝ) * (p : ℝ) =
        (1 - δ_deg) * ((p : ℝ) * ((n - 1 : ℕ) : ℝ)) by ring]
    calc
      (θ - ε₀ / 4) * (n : ℝ) * (p : ℝ)
        ≤ (θ * (1 - δ_deg) ^ 2) * ((n : ℝ) * (p : ℝ)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right h1 (mul_nonneg hn_pos.le hp_nn)
      _ = θ * ((1 - δ_deg) ^ 2 * (n : ℝ) * (p : ℝ)) := by ring
      _ ≤ θ * ((1 - δ_deg) * ((p : ℝ) * ((n - 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left h2 hθ0.le
      _ ≤ θ * (G.relDegree v Finset.univ : ℝ) :=
          mul_le_mul_of_nonneg_left hv hθ0.le
  have hsum_ge : (k : ℝ) * ((θ - ε₀ / 4) * (n : ℝ) * (p : ℝ)) ≤
      2 * (internalEdgeCount G S : ℝ) := by
    rw [hhand, ← hScard, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hdeg_all
  have hchoose_up : (k.choose 2 : ℝ) ≤ (k : ℝ) * ζ * (n : ℝ) / 2 := by
    refine (choose_two_cast_le_sq_div_two k).trans ?_
    have : (k : ℝ) ^ 2 ≤ (k : ℝ) * (ζ * (n : ℝ)) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hk_le (Nat.cast_nonneg k)
    linarith
  have h1add : (1 + δ_edge) * ζ ≤ θ - ε₀ / 4 := by
    have hprod : δ_edge * θ = ε₀ / 4 := by rw [hδ_edge_def]; field_simp [hθ0.ne']
    nlinarith [hζ_def]
  have hknp_nn : 0 ≤ (k : ℝ) * (n : ℝ) * (p : ℝ) / 2 :=
    div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hn_pos.le) hp_nn) zero_le_two
  have hup_edge : (1 + δ_edge) * ((p : ℝ) * (k.choose 2 : ℝ)) ≤
      (k : ℝ) * ((θ - ε₀ / 4) * (n : ℝ) * (p : ℝ)) / 2 := by
    calc
      (1 + δ_edge) * ((p : ℝ) * (k.choose 2 : ℝ))
        ≤ (1 + δ_edge) * ((p : ℝ) * ((k : ℝ) * ζ * (n : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hchoose_up hp_nn) (by positivity)
      _ = ((1 + δ_edge) * ζ) * ((k : ℝ) * (n : ℝ) * (p : ℝ) / 2) := by ring
      _ ≤ (θ - ε₀ / 4) * ((k : ℝ) * (n : ℝ) * (p : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right h1add hknp_nn
      _ = (k : ℝ) * ((θ - ε₀ / 4) * (n : ℝ) * (p : ℝ)) / 2 := by ring
  linarith

private lemma minNeighborhoodDominatingSize_le_of_minDegree_bound
    {n : ℕ} [Nonempty (Fin n)] (hn_pos : (0 : ℝ) < (n : ℝ)) (hn_ge2 : (2 : ℝ) ≤ (n : ℝ))
    {p : unitInterval} (G : SimpleGraph (Fin n))
    {θ ε ε₀ η z M : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hε₀_le_ε : ε₀ ≤ ε) (hη_def : η = ε₀ / 2) (hη_pos : 0 < η)
    (hz_def : z = neighborhoodDominationRate θ η) (hz_pos : 0 < z)
    (h1_sub_exp_z : 0 < 1 - Real.exp (-z)) (hM_pos : 0 < M)
    (hM2 : 8 / z ≤ M)
    (hM3 : 4 * Real.log (4 / (1 - Real.exp (-z))) / (z * Real.log 2) ≤ M)
    (hnp_ge : M * Real.log (n : ℝ) ≤ (n : ℝ) * (p : ℝ))
    (hB1 : ∀ v : Fin n, (n : ℝ) * (p : ℝ) / 2 ≤ (G.relDegree v Finset.univ : ℝ)) :
    (minNeighborhoodDominatingSize G θ : ℝ) ≤ (θ + ε) * (n : ℝ) := by
  classical
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log zero_lt_two hn_ge2
  have hlogn_pos : 0 < Real.log (n : ℝ) := hlog2_pos.trans_le hlogn_ge
  have hmin_ge : (n : ℝ) * (p : ℝ) / 2 ≤ (G.minDegree : ℝ) := by
    obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    have hv' : (G.minDegree : ℝ) = (G.degree v : ℝ) := by exact_mod_cast hv
    rw [hv', ← G.relDegree_univ v]
    exact hB1 v
  have hzmin_ge : 4 * Real.log (n : ℝ) ≤ z * (G.minDegree : ℝ) := by
    have h1 : 8 ≤ M * z := (div_le_iff₀ hz_pos).mp hM2
    have h2 := mul_le_mul_of_nonneg_right h1 hlogn_pos.le
    have h3 := mul_le_mul_of_nonneg_left hnp_ge hz_pos.le
    have h4 := mul_le_mul_of_nonneg_left hmin_ge hz_pos.le
    linarith
  have hcond1 : 4 * ((G.maxDegree : ℝ) ^ 2) *
      Real.exp (-z * (G.minDegree : ℝ)) ≤ 1 := by
    have hmax_le : (G.maxDegree : ℝ) ≤ (n : ℝ) := by
      have hlt : G.maxDegree < Fintype.card (Fin n) := G.maxDegree_lt_card_verts
      rw [Fintype.card_fin] at hlt
      exact_mod_cast hlt.le
    have h4n2 : 4 * ((G.maxDegree : ℝ) ^ 2) ≤ (n : ℝ) ^ 4 := by
      have hdeg_nn : (0 : ℝ) ≤ (G.maxDegree : ℝ) := Nat.cast_nonneg _
      have h1 : (G.maxDegree : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
        pow_le_pow_left₀ hdeg_nn hmax_le 2
      have h2 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      calc
        4 * ((G.maxDegree : ℝ) ^ 2) ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 2 :=
          mul_le_mul h2 h1 (by positivity) (by positivity)
        _ = (n : ℝ) ^ 4 := by ring
    have hexp_le : Real.exp (-z * (G.minDegree : ℝ)) ≤ ((n : ℝ) ^ 4)⁻¹ := by
      have : Real.exp (-z * (G.minDegree : ℝ)) ≤
          Real.exp (-((4 : ℕ) * Real.log (n : ℝ))) := by
        refine Real.exp_le_exp.mpr ?_
        have hcast : ((4 : ℕ) : ℝ) = 4 := by norm_num
        rw [hcast]; linarith
      rwa [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos] at this
    calc
      4 * ((G.maxDegree : ℝ) ^ 2) * Real.exp (-z * (G.minDegree : ℝ))
        ≤ (n : ℝ) ^ 4 * ((n : ℝ) ^ 4)⁻¹ :=
          mul_le_mul h4n2 hexp_le (Real.exp_pos _).le (by positivity)
      _ = 1 := mul_inv_cancel₀ (pow_ne_zero 4 hn_pos.ne')
  have hcond2 : Real.exp (-z) + 2 * Real.exp (-z * (G.minDegree : ℝ)) < 1 := by
    have h1 : Real.log (4 / (1 - Real.exp (-z))) ≤ z * (G.minDegree : ℝ) := by
      have h2 : 4 * Real.log (4 / (1 - Real.exp (-z))) ≤ M * (z * Real.log 2) :=
        (div_le_iff₀ (by positivity)).mp hM3
      have h3 : M * (z * Real.log 2) ≤ M * (z * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hlogn_ge hz_pos.le) hM_pos.le
      have h4 := mul_le_mul_of_nonneg_left hnp_ge hz_pos.le
      have h5 := mul_le_mul_of_nonneg_left hmin_ge hz_pos.le
      linarith
    have hexp_le : Real.exp (-z * (G.minDegree : ℝ)) ≤ (1 - Real.exp (-z)) / 4 := by
      have h2 : Real.exp (-z * (G.minDegree : ℝ)) ≤
          Real.exp (-Real.log (4 / (1 - Real.exp (-z)))) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at h2
      exact h2
    linarith
  rw [hz_def] at hcond1 hcond2
  have hup := minNeighborhoodDominatingSize_le_add_two_mul_eta G hθ0 hθ1 hη_pos hcond1 hcond2
  rw [Fintype.card_fin] at hup
  have h2η : θ + 2 * η ≤ θ + ε := by linarith
  exact hup.trans (mul_le_mul_of_nonneg_right h2η hn_pos.le)

/-- **Random graph concentration of $M_n(\theta)$**: for every `0 < θ < 1` and `0 < ε`, there
exist constants `M > 0` and `D > 0` such that for all `2 ≤ n` and `p : unitInterval` satisfying
`M * log n / n ≤ p`, the Erdős–Rényi random graph `G(Fin n, p)` satisfies
`(θ - ε) * n ≤ minNeighborhoodDominatingSize G θ ≤ (θ + ε) * n` with probability at least
`1 - exp (-D * n * p)`. -/
theorem exists_constants_binomialRandom_minNeighborhoodDominatingSize
    {θ ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hε : 0 < ε) :
    ∃ M > 0, ∃ D > 0, ∀ {n : ℕ}, 2 ≤ n → ∀ p : unitInterval,
      M * Real.log (n : ℝ) / (n : ℝ) ≤ (p : ℝ) →
      1 - Real.exp (-D * (n : ℝ) * (p : ℝ)) ≤
        (G(Fin n, p)).real {G : SimpleGraph (Fin n) |
          (θ - ε) * (n : ℝ) ≤ (minNeighborhoodDominatingSize G θ : ℝ) ∧
            (minNeighborhoodDominatingSize G θ : ℝ) ≤ (θ + ε) * (n : ℝ)} := by
  classical
  obtain ⟨ε₀, hε₀_def⟩ : ∃ x : ℝ, x = min ε (min (θ / 2) ((1 - θ) / 2)) := ⟨_, rfl⟩
  have hε₀_pos : 0 < ε₀ := by
    rw [hε₀_def]; exact lt_min hε (lt_min (half_pos hθ0) (half_pos (sub_pos.mpr hθ1)))
  have hε₀_le_ε : ε₀ ≤ ε := by rw [hε₀_def]; exact min_le_left _ _
  have hε₀_le_θ : ε₀ ≤ θ / 2 := by
    rw [hε₀_def]; exact (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨η, hη_def⟩ : ∃ x : ℝ, x = ε₀ / 2 := ⟨_, rfl⟩
  have hη_pos : 0 < η := by rw [hη_def]; exact half_pos hε₀_pos
  obtain ⟨z, hz_def⟩ : ∃ x : ℝ, x = neighborhoodDominationRate θ η := ⟨_, rfl⟩
  have hz_pos : 0 < z := by rw [hz_def]; exact neighborhoodDominationRate_pos hθ0.le hη_pos
  have h1_sub_exp_z : 0 < 1 - Real.exp (-z) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hz_pos))
  obtain ⟨δ_deg, hδ_deg_def⟩ : ∃ x : ℝ, x = ε₀ / (8 * θ) := ⟨_, rfl⟩
  have hδ_deg_pos : 0 < δ_deg := by rw [hδ_deg_def]; positivity
  obtain ⟨δ_edge, hδ_edge_def⟩ : ∃ x : ℝ, x = ε₀ / (4 * θ) := ⟨_, rfl⟩
  have hδ_edge_pos : 0 < δ_edge := by rw [hδ_edge_def]; positivity
  have hδ_edge_le_one : δ_edge ≤ 1 := by
    rw [hδ_edge_def, div_le_one (by positivity)]; linarith
  obtain ⟨C₁, hC₁_def⟩ : ∃ x : ℝ, x = min (1 / 24 : ℝ) (3 * δ_deg ^ 2 / 8) := ⟨_, rfl⟩
  have hC₁_pos : 0 < C₁ := by rw [hC₁_def]; exact lt_min (by norm_num) (by positivity)
  have hC₁_le1 : C₁ ≤ 1 / 24 := by rw [hC₁_def]; exact min_le_left _ _
  have hC₁_le2 : C₁ ≤ 3 * δ_deg ^ 2 / 8 := by rw [hC₁_def]; exact min_le_right _ _
  obtain ⟨C₂, hC₂_def⟩ : ∃ x : ℝ, x = (θ ^ 2 / 16) * δ_edge ^ 2 / 3 := ⟨_, rfl⟩
  have hC₂_pos : 0 < C₂ := by rw [hC₂_def]; positivity
  obtain ⟨D, hD_def⟩ : ∃ x : ℝ, x = min (C₁ / 2) (C₂ / 2) := ⟨_, rfl⟩
  have hD_pos : 0 < D := by rw [hD_def]; exact lt_min (half_pos hC₁_pos) (half_pos hC₂_pos)
  have hD_le1 : D ≤ C₁ / 2 := by rw [hD_def]; exact min_le_left _ _
  have hD_le2 : D ≤ C₂ / 2 := by rw [hD_def]; exact min_le_right _ _
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h4_div_gt : 1 < 4 / (1 - Real.exp (-z)) := by
    rw [one_lt_div h1_sub_exp_z]
    linarith [Real.exp_pos (-z)]
  have hlog4_pos : 0 < Real.log (4 / (1 - Real.exp (-z))) := Real.log_pos h4_div_gt
  have ht1 : 0 < 16 / (ε₀ * Real.log 2) := by positivity
  have ht2 : 0 < 8 / z := by positivity
  have ht3 : 0 < 4 * Real.log (4 / (1 - Real.exp (-z))) / (z * Real.log 2) := by positivity
  have ht4 : 0 < 4 / D := by positivity
  have ht5 : 0 < 4 / C₂ := by positivity
  obtain ⟨M, hM_def⟩ : ∃ x : ℝ,
      x = 16 / (ε₀ * Real.log 2) + 8 / z +
        4 * Real.log (4 / (1 - Real.exp (-z))) / (z * Real.log 2) +
        4 / D + 4 / C₂ := ⟨_, rfl⟩
  have hM_pos : 0 < M := by linarith
  have hM1 : 16 / (ε₀ * Real.log 2) ≤ M := by linarith
  have hM2 : 8 / z ≤ M := by linarith
  have hM3 : 4 * Real.log (4 / (1 - Real.exp (-z))) / (z * Real.log 2) ≤ M := by linarith
  have hM4 : 4 / D ≤ M := by linarith
  have hM5 : 4 / C₂ ≤ M := by linarith
  clear hM_def hD_def hC₁_def hε₀_def
  refine ⟨M, hM_pos, D, hD_pos, fun {n} hn p hp ↦ ?_⟩
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hp_nn : 0 ≤ (p : ℝ) := p.2.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log zero_lt_two hn_ge2
  have hlogn_pos : 0 < Real.log (n : ℝ) := hlog2_pos.trans_le hlogn_ge
  have hnp_ge : M * Real.log (n : ℝ) ≤ (n : ℝ) * (p : ℝ) := by
    linarith [(div_le_iff₀ hn_pos).mp hp]
  have hn_ge_Mlog2 : M * Real.log 2 ≤ (n : ℝ) := by
    have h1 : M * Real.log 2 ≤ M * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_left hlogn_ge hM_pos.le
    have h2 : (n : ℝ) * (p : ℝ) ≤ (n : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left p.2.2 hn_pos.le
    linarith
  have hn_ge_16_div_ε₀ : 16 / ε₀ ≤ (n : ℝ) := by
    have hmul : (16 / (ε₀ * Real.log 2)) * Real.log 2 = 16 / ε₀ := by
      field_simp [hε₀_pos.ne', hlog2_pos.ne']
    linarith [mul_le_mul_of_nonneg_right hM1 hlog2_pos.le]
  have hn4 : 4 ≤ n := by
    have : (16 : ℝ) ≤ (n : ℝ) := by
      have : 16 ≤ 16 / ε₀ := (le_div_iff₀ hε₀_pos).mpr (by linarith)
      linarith
    exact_mod_cast (by linarith : (4 : ℝ) ≤ (n : ℝ))
  obtain ⟨ζ, hζ_def⟩ : ∃ x : ℝ, x = θ - ε₀ / 2 := ⟨_, rfl⟩
  have hζ_ge : θ / 2 ≤ ζ := by linarith [hζ_def]
  have hζ_pos : 0 < ζ := (half_pos hθ0).trans_le hζ_ge
  obtain ⟨k, hk_def⟩ : ∃ m : ℕ, m = ⌊ζ * (n : ℝ)⌋₊ := ⟨_, rfl⟩
  have hk_le : (k : ℝ) ≤ ζ * (n : ℝ) := by rw [hk_def]; exact Nat.floor_le (by positivity)
  have hk_gt : (θ - ε₀) * (n : ℝ) < (k : ℝ) := by
    have hlt : ζ * (n : ℝ) < (k : ℝ) + 1 := by rw [hk_def]; exact Nat.lt_floor_add_one _
    have hgap : (θ - ε₀) * (n : ℝ) + 1 < ζ * (n : ℝ) := by
      have h16 : 16 ≤ (n : ℝ) * ε₀ := (div_le_iff₀ hε₀_pos).mp hn_ge_16_div_ε₀
      rw [hζ_def]; linarith
    linarith
  have hk_ge_half : (θ / 2) * (n : ℝ) ≤ (k : ℝ) := by
    have : (θ / 2) * (n : ℝ) ≤ (θ - ε₀) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hn_pos.le
    linarith
  have hk_choose_ge : (θ ^ 2 / 16) * (n : ℝ) ^ 2 ≤ (k.choose 2 : ℝ) := by
    have hc2 : 2 ≤ (θ / 2) * (n : ℝ) := by
      have : 16 / θ ≤ (n : ℝ) :=
        (div_le_div_of_nonneg_left (by norm_num) hε₀_pos (by linarith)).trans hn_ge_16_div_ε₀
      linarith [(div_le_iff₀ hθ0).mp this]
    have hch := choose_two_cast_ge_of_ge hc2 hk_ge_half
    linarith [show ((θ / 2) * (n : ℝ)) ^ 2 / 4 = (θ ^ 2 / 16) * (n : ℝ) ^ 2 by ring]
  let Bad1 : Set (SimpleGraph (Fin n)) :=
    {G | ∃ v : Fin n, (G.relDegree v Finset.univ : ℝ) < (n : ℝ) * (p : ℝ) / 2}
  let Bad2 : Set (SimpleGraph (Fin n)) :=
    {G | ∃ v : Fin n,
      (G.relDegree v Finset.univ : ℝ) < (1 - δ_deg) * ((p : ℝ) * ((n - 1 : ℕ) : ℝ))}
  let Bad3 : Set (SimpleGraph (Fin n)) :=
    {G | ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (1 + δ_edge) * ((p : ℝ) * (k.choose 2 : ℝ)) ≤ (internalEdgeCount G S : ℝ)}
  let Good : Set (SimpleGraph (Fin n)) :=
    {G | (θ - ε) * (n : ℝ) ≤ (minNeighborhoodDominatingSize G θ : ℝ) ∧
      (minNeighborhoodDominatingSize G θ : ℝ) ≤ (θ + ε) * (n : ℝ)}
  have hcompl_sub : Goodᶜ ⊆ (Bad1 ∪ Bad2) ∪ Bad3 := by
    intro G hG
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨hB1, hB2⟩, hB3⟩ := hnot
    apply hG
    simp only [Good, Set.mem_ofPred_eq]
    simp only [Bad1, Bad2, Bad3, Set.mem_ofPred_eq, not_exists, not_lt, not_le, not_and]
      at hB1 hB2 hB3
    exact ⟨minNeighborhoodDominatingSize_ge_of_degree_and_internalEdgeCount (by omega) hn_pos G
      hθ0 hθ1.le hε₀_pos hε₀_le_ε hε₀_le_θ hζ_def hδ_deg_def hδ_edge_def hδ_edge_pos
      hn_ge_16_div_ε₀ hk_le hk_gt hB2 hB3,
      minNeighborhoodDominatingSize_le_of_minDegree_bound hn_pos hn_ge2 G hθ0 hθ1
        hε₀_le_ε hη_def hη_pos hz_def hz_pos h1_sub_exp_z hM_pos hM2 hM3 hnp_ge hB1⟩
  have hB1_prob : (G(Fin n, p)).real Bad1 ≤ (n : ℝ) * Real.exp (-C₁ * (n : ℝ) * (p : ℝ)) := by
    refine (binomialRandom_minDegree_lt_half_le hn4 p).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hn_pos.le
    have hnp_nn : 0 ≤ (n : ℝ) * (p : ℝ) := mul_nonneg hn_pos.le hp_nn
    linarith [mul_le_mul_of_nonneg_right hC₁_le1 hnp_nn]
  have hB2_prob : (G(Fin n, p)).real Bad2 ≤ (n : ℝ) * Real.exp (-C₁ * (n : ℝ) * (p : ℝ)) := by
    refine (binomialRandom_degree_lt_one_sub_le hn4 p hδ_deg_pos.le).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hn_pos.le
    have hnp_nn : 0 ≤ (n : ℝ) * (p : ℝ) := mul_nonneg hn_pos.le hp_nn
    linarith [mul_le_mul_of_nonneg_right hC₁_le2 hnp_nn]
  have hB12_prob : (G(Fin n, p)).real (Bad1 ∪ Bad2) ≤
      (1 / 2 : ℝ) * Real.exp (-D * (n : ℝ) * (p : ℝ)) := by
    have hDnp_ge : 4 * Real.log (n : ℝ) ≤ D * (n : ℝ) * (p : ℝ) := by
      have h1 : 4 ≤ M * D := (div_le_iff₀ hD_pos).mp hM4
      have h2 := mul_le_mul_of_nonneg_right h1 hlogn_pos.le
      have h3 := mul_le_mul_of_nonneg_left hnp_ge hD_pos.le
      linarith
    have h2n_exp : 2 * (n : ℝ) * Real.exp (-D * (n : ℝ) * (p : ℝ)) ≤ 1 / 2 := by
      have hexp_le : Real.exp (-D * (n : ℝ) * (p : ℝ)) ≤ ((n : ℝ) ^ 4)⁻¹ := by
        have h1 : Real.exp (-D * (n : ℝ) * (p : ℝ)) ≤
            Real.exp (-((4 : ℕ) * Real.log (n : ℝ))) := by
          refine Real.exp_le_exp.mpr ?_
          have hcast : ((4 : ℕ) : ℝ) = 4 := by norm_num
          rw [hcast]; linarith
        rwa [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos] at h1
      have h4n_le : 4 * (n : ℝ) ≤ (n : ℝ) ^ 4 := by
        have : (4 : ℝ) ≤ (n : ℝ) ^ 3 :=
          (by norm_num : (4 : ℝ) ≤ 2 ^ 3).trans (pow_le_pow_left₀ zero_le_two hn_ge2 3)
        calc 4 * (n : ℝ) ≤ (n : ℝ) ^ 3 * (n : ℝ) := mul_le_mul_of_nonneg_right this hn_pos.le
          _ = (n : ℝ) ^ 4 := by ring
      calc
        2 * (n : ℝ) * Real.exp (-D * (n : ℝ) * (p : ℝ))
          ≤ 2 * (n : ℝ) * ((n : ℝ) ^ 4)⁻¹ :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ ≤ (1 / 2 : ℝ) * ((n : ℝ) ^ 4 * ((n : ℝ) ^ 4)⁻¹) := by
            have : 2 * (n : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ 4 := by linarith
            exact (mul_le_mul_of_nonneg_right this (by positivity)).trans_eq (by ring)
        _ = 1 / 2 := by rw [mul_inv_cancel₀ (pow_ne_zero 4 hn_pos.ne'), mul_one]
    have hnp_nn : 0 ≤ (n : ℝ) * (p : ℝ) := mul_nonneg hn_pos.le hp_nn
    calc
      (G(Fin n, p)).real (Bad1 ∪ Bad2)
        ≤ (G(Fin n, p)).real Bad1 + (G(Fin n, p)).real Bad2 := measureReal_union_le _ _
      _ ≤ 2 * (n : ℝ) * Real.exp (-C₁ * (n : ℝ) * (p : ℝ)) := by linarith
      _ ≤ 2 * (n : ℝ) * Real.exp (-(2 * D) * (n : ℝ) * (p : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right hD_le1 hnp_nn]))
            (by positivity)
      _ = (2 * (n : ℝ) * Real.exp (-D * (n : ℝ) * (p : ℝ))) *
            Real.exp (-D * (n : ℝ) * (p : ℝ)) := by
          rw [mul_assoc (2 * (n : ℝ)), ← Real.exp_add]; congr 2; ring
      _ ≤ (1 / 2 : ℝ) * Real.exp (-D * (n : ℝ) * (p : ℝ)) :=
          mul_le_mul_of_nonneg_right h2n_exp (Real.exp_pos _).le
  have hB3_prob : (G(Fin n, p)).real Bad3 ≤
      (1 / 2 : ℝ) * Real.exp (-D * (n : ℝ) * (p : ℝ)) := by
    have h1 := binomialRandom_internalEdgeCount_union_le (n := n) (k := k) p
      hδ_edge_pos.le hδ_edge_le_one
    have h2 : Real.exp (-((p : ℝ) * (k.choose 2 : ℝ)) * δ_edge ^ 2 / 3) ≤
        Real.exp (-C₂ * (n : ℝ) ^ 2 * (p : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hm := mul_le_mul_of_nonneg_right hk_choose_ge
        (mul_nonneg hp_nn (div_nonneg (sq_nonneg δ_edge) (by norm_num : (0 : ℝ) ≤ 3)))
      have hm' : C₂ * (n : ℝ) ^ 2 * (p : ℝ) ≤ (p : ℝ) * (k.choose 2 : ℝ) * δ_edge ^ 2 / 3 := by
        rw [hC₂_def]; linarith
      linarith
    have h2pow : (2 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos zero_lt_two, mul_comm]
    have hC₂_np : 4 * Real.log 2 ≤ C₂ * (n : ℝ) * (p : ℝ) := by
      have h3 : 4 ≤ M * C₂ := (div_le_iff₀ hC₂_pos).mp hM5
      have h4 := mul_le_mul_of_nonneg_right h3 hlogn_pos.le
      have h5 := mul_le_mul_of_nonneg_left hnp_ge hC₂_pos.le
      have h6 := mul_le_mul_of_nonneg_left hlogn_ge (by positivity : (0 : ℝ) ≤ 4)
      linarith
    have hhalf_exp : Real.exp ((n : ℝ) * Real.log 2 - (C₂ / 2) * (n : ℝ) ^ 2 * (p : ℝ)) ≤
        1 / 2 := by
      have harg : (n : ℝ) * Real.log 2 - (C₂ / 2) * (n : ℝ) ^ 2 * (p : ℝ) ≤ -Real.log 2 := by
        have hstep1 : 2 * (n : ℝ) * Real.log 2 ≤ ((n : ℝ) / 2) * (C₂ * (n : ℝ) * (p : ℝ)) := by
          have hm := mul_le_mul_of_nonneg_left hC₂_np (show 0 ≤ (n : ℝ) / 2 by positivity)
          linarith
        have hstep2 : Real.log 2 ≤ (n : ℝ) * Real.log 2 := by
          have hm := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ (n : ℝ)) hlog2_pos.le
          linarith
        linarith [show (C₂ / 2) * (n : ℝ) ^ 2 * (p : ℝ) =
          ((n : ℝ) / 2) * (C₂ * (n : ℝ) * (p : ℝ)) by ring]
      calc
        Real.exp ((n : ℝ) * Real.log 2 - (C₂ / 2) * (n : ℝ) ^ 2 * (p : ℝ))
          ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr harg
        _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log zero_lt_two, one_div]
    calc
      (G(Fin n, p)).real Bad3
        ≤ (2 : ℝ) ^ n * Real.exp (-C₂ * (n : ℝ) ^ 2 * (p : ℝ)) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = Real.exp ((n : ℝ) * Real.log 2 - (C₂ / 2) * (n : ℝ) ^ 2 * (p : ℝ)) *
            Real.exp (-(C₂ / 2) * (n : ℝ) ^ 2 * (p : ℝ)) := by
          rw [h2pow, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ (1 / 2 : ℝ) * Real.exp (-D * (n : ℝ) * (p : ℝ)) := by
          refine mul_le_mul hhalf_exp (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by norm_num)
          have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
            rw [sq]; exact le_mul_of_one_le_right hn_pos.le (by linarith)
          have hnp_le : (n : ℝ) * (p : ℝ) ≤ (n : ℝ) ^ 2 * (p : ℝ) :=
            mul_le_mul_of_nonneg_right hn_le_sq hp_nn
          have hD_mul := mul_le_mul_of_nonneg_left hnp_le hD_pos.le
          have hDC_mul := mul_le_mul_of_nonneg_right hD_le2 (mul_nonneg (sq_nonneg (n : ℝ)) hp_nn)
          linarith
  have hGood_compl : (G(Fin n, p)).real Goodᶜ ≤ Real.exp (-D * (n : ℝ) * (p : ℝ)) :=
    ((measureReal_mono hcompl_sub (measure_ne_top _ _)).trans (measureReal_union_le _ _)).trans
      (by linarith [hB12_prob, hB3_prob])
  have hmGood : MeasurableSet Good := (Set.toFinite Good).measurableSet
  rw [probReal_compl_eq_one_sub hmGood] at hGood_compl
  linarith

end RandomGraphOptimality

/-! ### 5. Boundary Counterexample at $n = 1$ and Non-Vacuity Witness -/

section CounterexampleAndWitnesses

/-- General `n = 1` obstruction for Theorem 2(b) whenever `ε < θ`: at `n = 1` and `p = 1 / 2`,
the empty set is $\theta$-neighbourhood dominating (`M_1(θ) = 0`), whereas `(θ - ε) * 1 > 0`. -/
theorem not_exists_constants_binomialRandom_minNeighborhoodDominatingSize_of_lt
    {θ ε : ℝ} (hεθ : ε < θ) :
    ¬ ∃ M > 0, ∃ D > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ p : unitInterval,
      0 < (p : ℝ) → (p : ℝ) < 1 →
      M * Real.log (n : ℝ) / (n : ℝ) ≤ (p : ℝ) →
      1 - Real.exp (-D * (n : ℝ) * (p : ℝ)) ≤
        (G(Fin n, p)).real {G : SimpleGraph (Fin n) |
          (θ - ε) * (n : ℝ) ≤ (minNeighborhoodDominatingSize G θ : ℝ) ∧
            (minNeighborhoodDominatingSize G θ : ℝ) ≤ (θ + ε) * (n : ℝ)} := by
  classical
  rintro ⟨M, _, D, hD, h⟩
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hp_bound : M * Real.log ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) ≤ (p : ℝ) := by
    simp [p]
  have h1 := h (n := 1) le_rfl p (by dsimp [p]; norm_num) (by dsimp [p]; norm_num) hp_bound
  have hempty : {G : SimpleGraph (Fin 1) |
      (θ - ε) * ((1 : ℕ) : ℝ) ≤ (minNeighborhoodDominatingSize G θ : ℝ) ∧
        (minNeighborhoodDominatingSize G θ : ℝ) ≤ (θ + ε) * ((1 : ℕ) : ℝ)} = ∅ := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hle
    exfalso
    have hdom : IsNeighborhoodDominatingSet G θ (∅ : Finset (Fin 1)) := by
      rw [isNeighborhoodDominatingSet_iff]
      intro v
      have hdeg0 : G.relDegree v Finset.univ = 0 := by
        rw [G.relDegree_univ]
        have hlt : G.degree v < Fintype.card (Fin 1) := G.degree_lt_card_verts v
        rw [Fintype.card_fin] at hlt
        omega
      rw [hdeg0]
      simp
    have hmin0 : minNeighborhoodDominatingSize G θ = 0 :=
      Nat.eq_zero_of_le_zero
        ((minNeighborhoodDominatingSize_le_of_isNeighborhoodDominatingSet hdom).trans_eq
          Finset.card_empty)
    rw [hmin0, Nat.cast_zero, Nat.cast_one, mul_one] at hle
    linarith
  rw [hempty, measureReal_empty] at h1
  have hexp_lt : Real.exp (-D * ((1 : ℕ) : ℝ) * (p : ℝ)) < 1 := by
    rw [Real.exp_lt_one_iff]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by dsimp [p]; norm_num
    have hDp : 0 < D * (p : ℝ) := mul_pos hD hp_pos
    simp only [Nat.cast_one, mul_one]
    linarith
  linarith

/-- Counterexample showing that Theorem 2(b) (`\label{res_one}`, `\label{low_bound}` in
`msast_prob_bds_str.tex:368`) fails at `n = 1` under its standing hypotheses (`0 < θ < 1`,
`0 < ε`): at `θ = 1 / 2` and `ε = 1 / 4`, no constants `M, D > 0` work for all `1 ≤ n` and
`p ∈ (0, 1)`. -/
theorem not_exists_constants_binomialRandom_minNeighborhoodDominatingSize_at_one :
    ∃ θ ε : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < ε ∧
      ¬ ∃ M > 0, ∃ D > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ p : unitInterval,
        0 < (p : ℝ) → (p : ℝ) < 1 →
        M * Real.log (n : ℝ) / (n : ℝ) ≤ (p : ℝ) →
        1 - Real.exp (-D * (n : ℝ) * (p : ℝ)) ≤
          (G(Fin n, p)).real {G : SimpleGraph (Fin n) |
            (θ - ε) * (n : ℝ) ≤ (minNeighborhoodDominatingSize G θ : ℝ) ∧
              (minNeighborhoodDominatingSize G θ : ℝ) ≤ (θ + ε) * (n : ℝ)} :=
  ⟨1 / 2, 1 / 4, by norm_num, by norm_num, by norm_num,
    not_exists_constants_binomialRandom_minNeighborhoodDominatingSize_of_lt (by norm_num)⟩

/-- **Intended-domain non-vacuity witness for Theorem 2(b)**: at `θ = 1 / 2`, `ε = 1 / 4`,
the constants `M, D > 0` produced by `exists_constants_binomialRandom_minNeighborhoodDominatingSize`
admit an explicit size `n ≥ 2` and `p = 1 / 2 ∈ (0, 1)` satisfying `M * log n / n ≤ p` with
strictly positive probability lower bound `0 < 1 - exp (-D * n * p)`. -/
theorem binomialRandom_nonvacuity :
    ∃ (M D : ℝ) (n : ℕ) (p : unitInterval),
      0 < M ∧ 0 < D ∧ 2 ≤ n ∧ 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧
      M * Real.log (n : ℝ) / (n : ℝ) ≤ (p : ℝ) ∧
      0 < 1 - Real.exp (-D * (n : ℝ) * (p : ℝ)) ∧
      1 - Real.exp (-D * (n : ℝ) * (p : ℝ)) ≤
        (G(Fin n, p)).real {G : SimpleGraph (Fin n) |
          (1 / 2 - 1 / 4 : ℝ) * (n : ℝ) ≤ (minNeighborhoodDominatingSize G (1 / 2) : ℝ) ∧
            (minNeighborhoodDominatingSize G (1 / 2) : ℝ) ≤ (1 / 2 + 1 / 4 : ℝ) * (n : ℝ)} := by
  obtain ⟨M, hM, D, hD, h⟩ :=
    exists_constants_binomialRandom_minNeighborhoodDominatingSize
      (θ := 1 / 2) (ε := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  let m : ℕ := ⌈4 * M⌉₊ + 2
  let n : ℕ := m ^ 2
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hm_ge2 : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ge4M : 4 * M ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈4 * M⌉₊ ≤ m))
  have hn2 : 2 ≤ n := by dsimp [n]; nlinarith
  have hn_cast : (n : ℝ) = (m : ℝ) ^ 2 := by dsimp [n]; push_cast; ring
  have hp_bound : M * Real.log (n : ℝ) / (n : ℝ) ≤ (p : ℝ) := by
    have hlogn : Real.log (n : ℝ) = 2 * Real.log (m : ℝ) := by
      rw [hn_cast, Real.log_pow, Nat.cast_ofNat]
    have hlogm_le : Real.log (m : ℝ) ≤ (m : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hm_pos]
    rw [hlogn, hn_cast]
    dsimp [p]
    rw [div_le_iff₀ (sq_pos_of_pos hm_pos)]
    have h1 : M * (2 * Real.log (m : ℝ)) ≤ M * (2 * (m : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hM.le
    have h2 : M * (2 * (m : ℝ)) ≤ (1 / 2 : ℝ) * (m : ℝ) ^ 2 := by
      have hm_sq : 4 * M * (m : ℝ) ≤ (m : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hm_ge4M hm_pos.le
      linarith
    exact h1.trans h2
  have hexp_lt : Real.exp (-D * (n : ℝ) * (p : ℝ)) < 1 := by
    rw [Real.exp_lt_one_iff]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by dsimp [p]; norm_num
    have hDnp : 0 < D * (n : ℝ) * (p : ℝ) := mul_pos (mul_pos hD hn_pos) hp_pos
    linarith
  exact ⟨M, D, n, p, hM, hD, hn2, by dsimp [p]; norm_num, by dsimp [p]; norm_num,
    hp_bound, sub_pos.mpr hexp_lt, h hn2 p hp_bound⟩

end CounterexampleAndWitnesses

end Papers.arxiv_2309_13653
