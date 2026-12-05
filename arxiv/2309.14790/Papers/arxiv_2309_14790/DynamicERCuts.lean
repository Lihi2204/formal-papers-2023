module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphael Erb, "Bounds on Mixing Time for
   Time-Inhomogeneous Markov Chains", arXiv:2309.14790, https://arxiv.org/abs/2309.14790v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.InhomogeneousMixing
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Probability.Distributions.Binomial

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.DegreeExtremum
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Choose.Bounds
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Cut-Edge, Internal-Edge Concentration, and Dynamic Reachability for Dynamic Erdős–Rényi Graphs

This module formalizes the single-graph cut-edge and internal-edge concentration estimates and the
dynamic reachability set process used in the conductance and mixing-time analysis of Raphael Erb,
*"Bounds on Mixing Time for Time-Inhomogeneous Markov Chains"* (`arXiv:2309.14790v1`,
`markovMixingBounds.tex`, lines 936–953, 1003–1068, and 1105–1112),
under standard Lean axioms:

1. **Cut-edge and internal-edge counts**: vertex-subset cut-edge count `cutEdges`, internal
   undirected edge count `internalEdges`, the handshaking identity
   $\sum_{x \in S} \deg_G(x) = e_G(S, S^c) + 2\,e_G(S, S)$
   (`sum_degree_eq_cutEdges_add_two_mul_internalEdges`), the exact binomial cut-edge marginal
   `cutEdges G S ~ Bin(|S| |S^c|, p)` under `G(V, p)` (`hasLaw_cutEdges_binomialRandom`), and
   the finite-`n` union bound on internal edges (`binomialRandom_real_internalEdges_ge_le`).
2. **Single-graph cut and internal-edge concentration**: super-polynomial lower-tail cut-edge
   concentration for large vertex sets $n / (\eta \log n) \le |S| \le (1 - 1 / 14) n$
   (`binomialRandom_real_exists_largeSet_cutEdges_lt_le`) and upper-tail internal-edge
   concentration for small vertex sets $1 \le |S| \le n / (\eta \log n)$ via monotonicity of the
   entropy exponent $q(s)$ (`binomialRandom_real_exists_smallSet_internalEdges_gt_le`).
3. **Dynamic reachability set process**: the time-indexed reachable vertex set $T_x^k$
   (`dynamicReachable`), monotonicity, strict growth on connected snapshots
   (`dynamicReachable_card_lt_succ_of_connected`), full-graph reachability in $|V| - 1$ connected
   steps (`dynamicReachable_eq_univ_of_connected`), exponential volume growth under uniform degree
   bounds (`dynamicReachable_card_le_pow`), and lower-bound / zero-support comparisons for the
   inhomogeneous transition matrix `inhomogTransition`
   (`inhomogTransition_ge_pow_of_mem_dynamicReachable`,
   `inhomogTransition_eq_zero_of_notMem_dynamicReachable`).
4. **Non-vacuity witness on `Fin 3`**: concrete dynamic graph sequence and row-stochastic matrices
   exercising the cut-edge, internal-edge, and dynamic-reachability results.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2309_14790

public section

open Filter Finset MeasureTheory ProbabilityTheory Real SimpleGraph unitInterval
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory Topology

/-! ### 1. Cut-Edge and Internal-Edge Counts -/

section CutAndInternalEdges

/-- Number of edges of `G` with one endpoint in `S` and the other in `Sᶜ`. -/
noncomputable def cutEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) : ℕ := by
  classical
  exact ∑ x ∈ S, (Sᶜ.filter (fun y ↦ G.Adj x y)).card

/-- Definitional unfolding of `cutEdges` for any decidable adjacency relation. -/
theorem cutEdges_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    cutEdges G S = ∑ x ∈ S, (Sᶜ.filter (fun y ↦ G.Adj x y)).card := by
  unfold cutEdges
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  ext y
  simp

/-- Number of undirected edges of `G` with both endpoints in `S`. -/
noncomputable def internalEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) : ℕ := by
  classical
  exact (G.edgeFinset.filter (fun e ↦ ∀ v ∈ e, v ∈ S)).card

/-- Definitional unfolding of `internalEdges` for any `Fintype` instance on `G.edgeSet`. -/
theorem internalEdges_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (S : Finset V) :
    internalEdges G S = (G.edgeFinset.filter (fun e ↦ ∀ v ∈ e, v ∈ S)).card := by
  unfold internalEdges
  congr 1
  ext e
  simp

private lemma internalEdges_eq_zero_of_card_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {S : Finset V} (hS : S.card ≤ 1) :
    internalEdges G S = 0 := by
  classical
  rw [internalEdges_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he hall
  induction e using Sym2.ind with | _ u v =>
  have huv : u ≠ v := G.ne_of_adj (by simpa [SimpleGraph.mem_edgeFinset] using he)
  have hu : u ∈ S := hall u (Sym2.mem_mk_left u v)
  have hv : v ∈ S := hall v (Sym2.mem_mk_right u v)
  have hlt : 1 < S.card := Finset.one_lt_card.mpr ⟨u, hu, v, hv, huv⟩
  omega

/-- Subset handshaking identity relating the degree sum on `S` to cut edges and internal edges:
$\sum_{x \in S} \deg_G(x) = \mathrm{cutEdges}(G, S) + 2\,\mathrm{internalEdges}(G, S)$. -/
theorem sum_degree_eq_cutEdges_add_two_mul_internalEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∑ x ∈ S, G.degree x = cutEdges G S + 2 * internalEdges G S := by
  classical
  have hsplit : ∀ x ∈ S,
      G.degree x = (Sᶜ.filter (fun y ↦ G.Adj x y)).card +
        (S.filter (fun y ↦ G.Adj x y)).card := by
    intro x _
    rw [← G.card_neighborFinset_eq_degree]
    have hdisj : Disjoint (Sᶜ.filter (fun y ↦ G.Adj x y)) (S.filter (fun y ↦ G.Adj x y)) :=
      Finset.disjoint_filter_filter disjoint_compl_left
    have hunion : G.neighborFinset x =
        Sᶜ.filter (fun y ↦ G.Adj x y) ∪ S.filter (fun y ↦ G.Adj x y) := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_filter,
        Finset.mem_compl]
      tauto
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← cutEdges_def G S]
  congr 1
  let H : SimpleGraph (↥S) := G.induce (S : Set V)
  have hdeg_sum : ∑ x ∈ S, (S.filter (fun y ↦ G.Adj x y)).card = ∑ x : ↥S, H.degree x := by
    rw [← Finset.sum_coe_sort S (fun x ↦ (S.filter (fun y ↦ G.Adj x y)).card)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← H.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y hy ↦ (⟨y, (Finset.mem_filter.mp hy).1⟩ : ↥S)) ?_ ?_ ?_
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset]
      exact (Finset.mem_filter.mp hy).2
    · intro y₁ _ y₂ _ heq
      exact congrArg Subtype.val heq
    · intro y hy
      exact ⟨y.1, Finset.mem_filter.mpr ⟨y.2, (SimpleGraph.mem_neighborFinset H x y).mp hy⟩, rfl⟩
  have hedge_card : H.edgeFinset.card = internalEdges G S := by
    rw [internalEdges_def]
    refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with | _ u v =>
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.map_mk,
        SimpleGraph.mem_edgeSet] at he ⊢
      refine ⟨he, fun w hw ↦ ?_⟩
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact u.2
      · exact v.2
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective Subtype.val_injective heq
    · intro e he
      induction e using Sym2.ind with | _ u v =>
      obtain ⟨heG, hall⟩ := Finset.mem_filter.mp he
      have hu : u ∈ S := hall u (Sym2.mem_mk_left u v)
      have hv : v ∈ S := hall v (Sym2.mem_mk_right u v)
      refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, rfl⟩
      simpa [SimpleGraph.mem_edgeFinset, H] using heG
  rw [hdeg_sum, H.sum_degrees_eq_twice_card_edges, hedge_card]

private def cutSym2Finset {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    Finset (Sym2 V) :=
  (S ×ˢ Sᶜ).image (fun q : V × V ↦ s(q.1, q.2))

private lemma injOn_mk_cut {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    Set.InjOn (fun q : V × V ↦ s(q.1, q.2)) ((S ×ˢ Sᶜ : Finset (V × V)) : Set (V × V)) := by
  rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
  obtain ⟨ha₁, _⟩ := Finset.mem_product.mp (Finset.mem_coe.mp h₁)
  obtain ⟨_, hb₂⟩ := Finset.mem_product.mp (Finset.mem_coe.mp h₂)
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact False.elim ((Finset.mem_compl.mp hb₂) ha₁)

private lemma card_cutSym2Finset {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    (cutSym2Finset S).card = S.card * Sᶜ.card := by
  rw [cutSym2Finset, Finset.card_image_of_injOn (injOn_mk_cut S), Finset.card_product]

private lemma not_isDiag_of_mem_cutSym2Finset {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset V} {e : Sym2 V} (he : e ∈ cutSym2Finset S) : ¬ e.IsDiag := by
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
  exact Sym2.mk_isDiag_iff.not.mpr fun h ↦ (Finset.mem_compl.mp hb) (h ▸ ha)

private lemma cutEdges_eq_card_filter_cutSym2Finset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    cutEdges G S =
      ((cutSym2Finset S).filter (fun e ↦ by classical exact e ∈ G.edgeSet)).card := by
  classical
  rw [cutEdges_def]
  have hprod : ∑ x ∈ S, (Sᶜ.filter (fun y ↦ G.Adj x y)).card =
      ((S ×ˢ Sᶜ).filter (fun q : V × V ↦ G.Adj q.1 q.2)).card := by
    simp_rw [Finset.card_filter, Finset.sum_product]
  rw [hprod]
  refine Finset.card_bij (fun q _ ↦ s(q.1, q.2)) ?_ ?_ ?_
  · intro q hq
    obtain ⟨hqmem, hqadj⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨q, hqmem, rfl⟩, by simpa [SimpleGraph.mem_edgeSet] using hqadj⟩
  · intro q₁ hq₁ q₂ hq₂ heq
    exact injOn_mk_cut S (Finset.mem_coe.mpr (Finset.mem_filter.mp hq₁).1)
      (Finset.mem_coe.mpr (Finset.mem_filter.mp hq₂).1) heq
  · intro e he
    obtain ⟨heC, heG⟩ := Finset.mem_filter.mp he
    obtain ⟨q, hqmem, rfl⟩ := Finset.mem_image.mp heC
    exact ⟨q, Finset.mem_filter.mpr ⟨hqmem, by simpa [SimpleGraph.mem_edgeSet] using heG⟩, rfl⟩

/-- **Exact binomial cut-edge marginal under `G(V, p)`**: for any subset `S : Finset V` of a finite
vertex type `V` and edge probability `p : unitInterval`, the random cut-edge count
`G ↦ cutEdges G S` has exact law `Bin(S.card * Sᶜ.card, p)`. -/
theorem hasLaw_cutEdges_binomialRandom {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (p : unitInterval) :
    HasLaw (fun G : SimpleGraph V ↦ cutEdges G S) Bin(S.card * Sᶜ.card, p) G(V, p) := by
  classical
  refine ⟨(SimpleGraph.measurable_of_fintype_simpleGraph _).aemeasurable,
    Measure.ext_of_measureReal_singleton fun k ↦ ?_⟩
  rw [map_measureReal_apply (SimpleGraph.measurable_of_fintype_simpleGraph _)
      (measurableSet_singleton k), binomial_real_singleton]
  let C : Finset (Sym2 V) := cutSym2Finset S
  have hC_card : C.card = S.card * Sᶜ.card := card_cutSym2Finset S
  have hpre : (fun G : SimpleGraph V ↦ cutEdges G S) ⁻¹' {k} =
      ⋃ E ∈ C.powersetCard k,
        {G : SimpleGraph V | C.filter (fun e ↦ e ∈ G.edgeSet) = E} := by
    ext G
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_powersetCard,
      Set.mem_ofPred_eq]
    refine ⟨fun hk ↦ ⟨C.filter (fun e ↦ e ∈ G.edgeSet),
        ⟨Finset.filter_subset _ C, by
          have hcut := cutEdges_eq_card_filter_cutSym2Finset G S
          simpa [C, hk] using hcut.symm⟩, rfl⟩,
      fun ⟨E, ⟨_, hEc⟩, hflt⟩ ↦ ?_⟩
    have hcut := cutEdges_eq_card_filter_cutSym2Finset G S
    have hflt' : (C.filter (fun e ↦ e ∈ G.edgeSet)).card = k := by rw [hflt, hEc]
    simpa [C] using hcut.trans hflt'
  have hdisj : Set.PairwiseDisjoint (↑(C.powersetCard k) : Set (Finset (Sym2 V)))
      (fun E ↦ {G : SimpleGraph V | C.filter (fun e ↦ e ∈ G.edgeSet) = E}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  rw [hpre, measureReal_biUnion_finset hdisj (fun _ _ ↦ (Set.toFinite _).measurableSet)]
  have hterm : ∀ E ∈ C.powersetCard k,
      (G(V, p)).real {G : SimpleGraph V | C.filter (fun e ↦ e ∈ G.edgeSet) = E} =
        (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (S.card * Sᶜ.card - k) := by
    intro E hE
    obtain ⟨hEC, hEcard⟩ := Finset.mem_powersetCard.mp hE
    let H₁ : SimpleGraph V := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))
    let H₂ : SimpleGraph V := SimpleGraph.fromEdgeSet ((C \ E : Finset (Sym2 V)) : Set (Sym2 V))
    have hdisj1 : Disjoint (E : Set (Sym2 V)) Sym2.diagSet :=
      Set.disjoint_left.mpr fun e he ↦ not_isDiag_of_mem_cutSym2Finset (hEC (Finset.mem_coe.mp he))
    have hdisj2 : Disjoint ((C \ E : Finset (Sym2 V)) : Set (Sym2 V)) Sym2.diagSet :=
      Set.disjoint_left.mpr fun e he ↦
        not_isDiag_of_mem_cutSym2Finset (Finset.mem_sdiff.mp (Finset.mem_coe.mp he)).1
    have hH₁_edge : H₁.edgeSet = (E : Set (Sym2 V)) := by
      rw [SimpleGraph.edgeSet_fromEdgeSet, hdisj1.sdiff_eq_left]
    have hH₂_edge : H₂.edgeSet = ((C \ E : Finset (Sym2 V)) : Set (Sym2 V)) := by
      rw [SimpleGraph.edgeSet_fromEdgeSet, hdisj2.sdiff_eq_left]
    have hdisjH : Disjoint H₁.edgeSet H₂.edgeSet := by
      rw [hH₁_edge, hH₂_edge]
      exact Finset.disjoint_coe.mpr disjoint_sdiff_self_right
    have heq : {G : SimpleGraph V | C.filter (fun e ↦ e ∈ G.edgeSet) = E} =
        {G : SimpleGraph V | H₁ ≤ G ∧ Disjoint H₂.edgeSet G.edgeSet} := by
      ext G
      simp only [Set.mem_ofPred_eq, Finset.ext_iff, Finset.mem_filter,
        ← SimpleGraph.edgeSet_subset_edgeSet, hH₁_edge, hH₂_edge, Set.subset_def,
        Set.disjoint_left, Finset.mem_coe, Finset.mem_sdiff]
      constructor
      · intro hG
        refine ⟨fun e he ↦ ((hG e).mpr he).2, fun e ⟨heC, heE⟩ heG ↦ heE ((hG e).mp ⟨heC, heG⟩)⟩
      · rintro ⟨hsub, hd⟩ e
        refine ⟨fun ⟨heC, heG⟩ ↦ by_contra fun heE ↦ hd ⟨heC, heE⟩ heG,
          fun heE ↦ ⟨hEC heE, hsub e heE⟩⟩
    rw [heq, SimpleGraph.binomialRandom_real_le_inter_disjoint p (Set.toFinite _) (Set.toFinite _)
        hdisjH, hH₁_edge, hH₂_edge, Set.ncard_coe_finset, Set.ncard_coe_finset, hEcard,
      Finset.card_sdiff, Finset.inter_eq_left.mpr hEC, hC_card, hEcard]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard,
    hC_card]
  ring

private lemma card_internalPairsFinset {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    ((Finset.univ : Finset (Sym2 V)).filter (fun e ↦ ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ S)).card =
      S.card.choose 2 := by
  classical
  let U : Finset (Sym2 ↥S) := Finset.univ.filter (fun e ↦ ¬ e.IsDiag)
  have hU : U.card = S.card.choose 2 := by
    rw [← Fintype.card_of_subtype U (p := fun e : Sym2 ↥S ↦ ¬ e.IsDiag) (fun _ ↦ by simp [U]),
      Sym2.card_subtype_not_diag, Fintype.card_coe]
  rw [← hU]
  symm
  refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with | _ u v =>
    have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp (Finset.mem_filter.mp he).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · exact Sym2.mk_isDiag_iff.not.mpr fun h ↦ huv (Subtype.ext h)
    · intro w hw
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact u.2
      · exact v.2
  · intro e₁ _ e₂ _ heq
    exact Sym2.map.injective Subtype.val_injective heq
  · intro e he
    induction e using Sym2.ind with | _ u v =>
    obtain ⟨_, hnd, hall⟩ := Finset.mem_filter.mp he
    have hu : u ∈ S := hall u (Sym2.mem_mk_left u v)
    have hv : v ∈ S := hall v (Sym2.mem_mk_right u v)
    have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hnd
    refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    exact Sym2.mk_isDiag_iff.not.mpr fun h ↦ huv (congrArg Subtype.val h)

/-- **Upper-tail union bound for internal edges under `G(V, p)`**: the probability that `G(V, p)`
contains at least `k` edges with both endpoints in `S` is at most
`((S.card.choose 2).choose k : ℝ) * (p : ℝ) ^ k`. -/
theorem binomialRandom_real_internalEdges_ge_le {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (p : unitInterval) (k : ℕ) :
    (G(V, p)).real {G : SimpleGraph V | k ≤ internalEdges G S} ≤
      ((S.card.choose 2).choose k : ℝ) * (p : ℝ) ^ k := by
  classical
  let P : Finset (Sym2 V) :=
    (Finset.univ : Finset (Sym2 V)).filter (fun e ↦ ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ S)
  have hP_card : P.card = S.card.choose 2 := card_internalPairsFinset S
  have hsub : {G : SimpleGraph V | k ≤ internalEdges G S} ⊆
      ⋃ E ∈ P.powersetCard k,
        {G : SimpleGraph V | SimpleGraph.fromEdgeSet (E : Set (Sym2 V)) ≤ G} := by
    intro G hG
    rw [Set.mem_ofPred_eq, internalEdges_def] at hG
    obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hG
    have hEP : E ⊆ P := by
      intro e he
      obtain ⟨heG, hall⟩ := Finset.mem_filter.mp (hEsub he)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ e, G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp heG), hall⟩
    refine Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨hEP, hEcard⟩) ?_
    rw [Set.mem_ofPred_eq, ← SimpleGraph.edgeSet_subset_edgeSet, SimpleGraph.edgeSet_fromEdgeSet]
    intro e he
    exact SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp (hEsub (Finset.mem_coe.mp he.1))).1
  calc (G(V, p)).real {G : SimpleGraph V | k ≤ internalEdges G S}
      ≤ (G(V, p)).real (⋃ E ∈ P.powersetCard k,
          {G : SimpleGraph V | SimpleGraph.fromEdgeSet (E : Set (Sym2 V)) ≤ G}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ E ∈ P.powersetCard k,
          (G(V, p)).real {G : SimpleGraph V | SimpleGraph.fromEdgeSet (E : Set (Sym2 V)) ≤ G} :=
        measureReal_biUnion_finset_le _ _
    _ = ∑ _E ∈ P.powersetCard k, (p : ℝ) ^ k := by
        refine Finset.sum_congr rfl fun E hE ↦ ?_
        obtain ⟨hEP, hEcard⟩ := Finset.mem_powersetCard.mp hE
        have hdisj : Disjoint (E : Set (Sym2 V)) Sym2.diagSet :=
          Set.disjoint_left.mpr fun e he ↦
            (Finset.mem_filter.mp (hEP (Finset.mem_coe.mp he))).2.1
        rw [SimpleGraph.binomialRandom_real_le p (Set.toFinite _),
          SimpleGraph.edgeSet_fromEdgeSet, hdisj.sdiff_eq_left, Set.ncard_coe_finset, hEcard]
    _ = ((S.card.choose 2).choose k : ℝ) * (p : ℝ) ^ k := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, hP_card]

end CutAndInternalEdges

/-! ### 2. Single-Graph Cut-Edge and Internal-Edge Concentration -/

section SingleGraphConcentration

private lemma choose_le_mul_exp_div_pow (n : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    (n.choose s : ℝ) ≤ ((n : ℝ) * Real.exp 1 / (s : ℝ)) ^ s := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hfact_pos : (0 : ℝ) < (s.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos s
  have hpow : (s : ℝ) ^ s / (s.factorial : ℝ) ≤ Real.exp (s : ℝ) :=
    Real.pow_div_factorial_le_exp (s : ℝ) hs_pos.le s
  calc (n.choose s : ℝ)
      ≤ (n : ℝ) ^ s / (s.factorial : ℝ) := Nat.choose_le_pow_div s n
    _ = ((n : ℝ) / (s : ℝ)) ^ s * ((s : ℝ) ^ s / (s.factorial : ℝ)) := by
        rw [div_pow]; field_simp [hs_pos.ne', hfact_pos.ne']
    _ ≤ ((n : ℝ) / (s : ℝ)) ^ s * Real.exp (s : ℝ) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = ((n : ℝ) * Real.exp 1 / (s : ℝ)) ^ s := by
        rw [show (s : ℝ) = (s : ℕ) * (1 : ℝ) by ring, Real.exp_nat_mul, ← mul_pow,
          div_mul_eq_mul_div]

private lemma choose_two_cast_le_sq_div_two (s : ℕ) :
    (s.choose 2 : ℝ) ≤ (s : ℝ) ^ 2 / 2 := by
  have hnat : 2 * s.choose 2 ≤ s * s := by
    rw [Nat.choose_two_right]
    calc 2 * (s * (s - 1) / 2) ≤ s * (s - 1) := Nat.mul_div_le _ 2
      _ ≤ s * s := Nat.mul_le_mul_left s (Nat.sub_le s 1)
  have hreal : (2 : ℝ) * (s.choose 2 : ℝ) ≤ (s : ℝ) ^ 2 := by
    simpa [sq] using (Nat.cast_le (α := ℝ)).mpr hnat
  linarith

private lemma eventually_log_le_mul {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, Real.log x ≤ c * x := by
  have hlo : (fun x : ℝ ↦ Real.log x) =o[atTop] (fun x : ℝ ↦ x ^ (1 : ℝ)) :=
    isLittleO_log_rpow_atTop zero_lt_one
  filter_upwards [hlo.bound hc, eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1.le
  rw [Real.norm_of_nonneg hlog_nn, Real.rpow_one, Real.norm_of_nonneg (by linarith)] at hx
  exact hx

private lemma eventually_log_le_mul_rpow_half {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, Real.log x ≤ c * x ^ (1 / 2 : ℝ) := by
  have hlo : (fun x : ℝ ↦ Real.log x) =o[atTop] (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) :=
    isLittleO_log_rpow_atTop (by norm_num)
  filter_upwards [hlo.bound hc, eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1.le
  have hrpow_nn : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hrpow_nn] at hx
  exact hx

/-- **Single-graph cut-edge concentration for large vertex subsets**: for `η > 50` and
$p_n = \eta \log n / (n - 1)$ eventually, the probability under `G(Fin n, p n)` that some subset
$S \subseteq \mathrm{Fin}\,n$ with $n / (\eta \log n) \le |S| \le (1 - 1/14) n$ has fewer than
$|S| \eta \log n / 28$ cut edges is eventually at most $n^{-23/10}$. -/
theorem binomialRandom_real_exists_largeSet_cutEdges_lt_le {η : ℝ} (hη : 50 < η)
    {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in Filter.atTop,
      (p n : ℝ) = η * Real.log (n : ℝ) / ((n : ℝ) - 1)) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (G(Fin n, p n)).real
        {G : SimpleGraph (Fin n) |
          ∃ S : Finset (Fin n),
            (n : ℝ) / (η * Real.log (n : ℝ)) ≤ (S.card : ℝ) ∧
            (S.card : ℝ) ≤ (1 - 1 / (2 * (7 : ℝ))) * (n : ℝ) ∧
            (cutEdges G S : ℝ) < (S.card : ℝ) * η * Real.log (n : ℝ) / (4 * 7)} ≤
        (n : ℝ) ^ (-(23 / 10 : ℝ)) := by
  have hη_pos : 0 < η := by linarith
  have hlog_nat : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_div : ∀ᶠ n : ℕ in atTop, η * Real.log (n : ℝ) ≤ (n : ℝ) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_log_le_mul (inv_pos.mpr hη_pos))] with n hn
    have hmul := mul_le_mul_of_nonneg_left hn hη_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hη_pos.ne', one_mul] at hmul
  have hlog_lin : ∀ᶠ n : ℕ in atTop,
      (33 / 10 : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) / 224 := by
    have hc : (0 : ℝ) < 1 / (224 * (33 / 10 : ℝ)) := by positivity
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_log_le_mul hc)] with n hn
    linarith
  have hll_lin : ∀ᶠ n : ℕ in atTop,
      Real.log (η * Real.log (n : ℝ)) + 1 ≤ (η / 224) * Real.log (n : ℝ) := by
    have h1 : ∀ᶠ n : ℕ in atTop, Real.log (Real.log (n : ℝ)) ≤ (η / 448) * Real.log (n : ℝ) :=
      hlog_nat.eventually (eventually_log_le_mul (by positivity : (0 : ℝ) < η / 448))
    have h2 : ∀ᶠ n : ℕ in atTop,
        Real.log η + 1 ≤ (η / 448) * Real.log (n : ℝ) := by
      filter_upwards [(tendsto_atTop.mp hlog_nat) ((Real.log η + 1) / (η / 448))] with n hn
      have hpos : (0 : ℝ) < η / 448 := by positivity
      exact (div_le_iff₀' hpos).mp hn
    filter_upwards [h1, h2, (tendsto_atTop.mp hlog_nat) 1] with n hn1 hn2 hL1
    have hL_pos : 0 < Real.log (n : ℝ) := by linarith
    rw [Real.log_mul hη_pos.ne' hL_pos.ne']
    linarith
  filter_upwards [hp, hlog_div, hlog_lin, hll_lin, eventually_ge_atTop (2 : ℕ),
    (tendsto_atTop.mp hlog_nat) 1] with n hpn hηL_le h33 hll_bd hn2 hL1
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hL_pos : 0 < Real.log (n : ℝ) := by linarith
  have hηL_pos : 0 < η * Real.log (n : ℝ) := mul_pos hη_pos hL_pos
  let rangeS : Finset ℕ :=
    (Finset.Icc 1 n).filter fun s ↦
      (n : ℝ) / (η * Real.log (n : ℝ)) ≤ (s : ℝ) ∧
        (s : ℝ) ≤ (1 - 1 / (2 * (7 : ℝ))) * (n : ℝ)
  let badSet : Finset (Fin n) → Set (SimpleGraph (Fin n)) := fun S ↦
    {G : SimpleGraph (Fin n) |
      (cutEdges G S : ℝ) < (S.card : ℝ) * η * Real.log (n : ℝ) / (4 * 7)}
  have hsub : {G : SimpleGraph (Fin n) |
      ∃ S : Finset (Fin n),
        (n : ℝ) / (η * Real.log (n : ℝ)) ≤ (S.card : ℝ) ∧
        (S.card : ℝ) ≤ (1 - 1 / (2 * (7 : ℝ))) * (n : ℝ) ∧
        (cutEdges G S : ℝ) < (S.card : ℝ) * η * Real.log (n : ℝ) / (4 * 7)} ⊆
      ⋃ s ∈ rangeS, ⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, badSet S := by
    rintro G ⟨S, hlo, hhi, hcut⟩
    have hs1_real : (1 : ℝ) ≤ (S.card : ℝ) := ((one_le_div hηL_pos).mpr hηL_le).trans hlo
    have hs1 : 1 ≤ S.card := by exact_mod_cast hs1_real
    have hsn : S.card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ S
    refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs1, hsn⟩, hlo, hhi⟩) ?_
    exact Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩) hcut
  have hperS : ∀ s ∈ rangeS, ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
      (G(Fin n, p n)).real (badSet S) ≤
        Real.exp (-(s : ℝ) * η * Real.log (n : ℝ) / 112) := by
    intro s hs S hS
    obtain ⟨hsIcc, _, hshi⟩ := Finset.mem_filter.mp hs
    have hScard : S.card = s := (Finset.mem_powersetCard.mp hS).2
    have hsn : s ≤ n := (Finset.mem_Icc.mp hsIcc).2
    have hScompl : Sᶜ.card = n - s := by
      have h := Finset.card_add_card_compl S
      rw [Fintype.card_fin, hScard] at h
      omega
    set μ : ℝ := (p n : ℝ) * ((S.card * Sᶜ.card : ℕ) : ℝ)
    have hμ_ge : (s : ℝ) * η * Real.log (n : ℝ) / 14 ≤ μ := by
      have hns : ((n : ℝ) - 1) / 14 ≤ ((n - s : ℕ) : ℝ) := by
        rw [Nat.cast_sub hsn]
        linarith
      calc (s : ℝ) * η * Real.log (n : ℝ) / 14
          = (η * Real.log (n : ℝ) / ((n : ℝ) - 1)) * ((s : ℝ) * (((n : ℝ) - 1) / 14)) := by
            field_simp [hn1_pos.ne']
        _ ≤ (η * Real.log (n : ℝ) / ((n : ℝ) - 1)) * ((s : ℝ) * ((n - s : ℕ) : ℝ)) := by
            gcongr
        _ = μ := by
            simp only [μ, hpn, hScard, hScompl, Nat.cast_mul]
    have hsub_ch : badSet S ⊆
        {G : SimpleGraph (Fin n) | (cutEdges G S : ℝ) ≤ (1 - (1 / 2 : ℝ)) * μ} := by
      intro G hG
      simp only [badSet, Set.mem_ofPred_eq, hScard] at hG ⊢
      linarith
    have hch := measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial
      (hasLaw_cutEdges_binomialRandom S (p n)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    calc (G(Fin n, p n)).real (badSet S)
        ≤ (G(Fin n, p n)).real {G | (cutEdges G S : ℝ) ≤ (1 - (1 / 2 : ℝ)) * μ} :=
          measureReal_mono hsub_ch (measure_ne_top _ _)
      _ ≤ Real.exp (-μ * (1 / 2 : ℝ) ^ 2 / 2) := hch
      _ ≤ Real.exp (-(s : ℝ) * η * Real.log (n : ℝ) / 112) := by
          apply Real.exp_le_exp.mpr
          linarith
  have hpers : ∀ s ∈ rangeS,
      (G(Fin n, p n)).real (⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, badSet S) ≤
        Real.exp (-(n : ℝ) / 224) := by
    intro s hs
    obtain ⟨hsIcc, hslo, _⟩ := Finset.mem_filter.mp hs
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hsIcc).1
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have hchoose : (n.choose s : ℝ) ≤
        Real.exp ((s : ℝ) * (Real.log ((n : ℝ) / (s : ℝ)) + 1)) := by
      refine (choose_le_mul_exp_div_pow n hs1).trans_eq ?_
      have hbase_pos : 0 < (n : ℝ) * Real.exp 1 / (s : ℝ) := by positivity
      calc ((n : ℝ) * Real.exp 1 / (s : ℝ)) ^ s
          = (Real.exp (Real.log ((n : ℝ) * Real.exp 1 / (s : ℝ)))) ^ s := by
            rw [Real.exp_log hbase_pos]
        _ = Real.exp ((s : ℝ) * Real.log ((n : ℝ) * Real.exp 1 / (s : ℝ))) :=
            (Real.exp_nat_mul _ _).symm
        _ = Real.exp ((s : ℝ) * (Real.log ((n : ℝ) / (s : ℝ)) + 1)) := by
            congr 2
            rw [mul_div_right_comm, Real.log_mul (div_pos hn_pos hs_pos).ne' (Real.exp_pos 1).ne',
              Real.log_exp]
    have hlog_ratio : Real.log ((n : ℝ) / (s : ℝ)) ≤ Real.log (η * Real.log (n : ℝ)) := by
      apply Real.log_le_log (div_pos hn_pos hs_pos)
      rw [div_le_iff₀ hs_pos]
      have h1 := (div_le_iff₀ hηL_pos).mp hslo
      linarith
    have hexp_bd : (s : ℝ) * (Real.log ((n : ℝ) / (s : ℝ)) + 1) +
        (-(s : ℝ) * η * Real.log (n : ℝ) / 112) ≤ -(n : ℝ) / 224 := by
      have hstep1 : Real.log ((n : ℝ) / (s : ℝ)) + 1 - η * Real.log (n : ℝ) / 112 ≤
          -(η / 224) * Real.log (n : ℝ) := by linarith
      have hstep2 := mul_le_mul_of_nonneg_left hstep1 hs_pos.le
      have hstep3 : (s : ℝ) * (-(η / 224) * Real.log (n : ℝ)) ≤
          ((n : ℝ) / (η * Real.log (n : ℝ))) * (-(η / 224) * Real.log (n : ℝ)) := by
        have hneg : -(η / 224) * Real.log (n : ℝ) ≤ 0 := by
          have : 0 ≤ (η / 224) * Real.log (n : ℝ) := by positivity
          linarith
        exact mul_le_mul_of_nonpos_right hslo hneg
      have hcancel : ((n : ℝ) / (η * Real.log (n : ℝ))) * (-(η / 224) * Real.log (n : ℝ)) =
          -(n : ℝ) / 224 := by field_simp [hη_pos.ne', hL_pos.ne']
      linarith
    calc (G(Fin n, p n)).real
            (⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, badSet S)
        ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            (G(Fin n, p n)).real (badSet S) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            Real.exp (-(s : ℝ) * η * Real.log (n : ℝ) / 112) :=
          Finset.sum_le_sum (hperS s hs)
      _ = (n.choose s : ℝ) * Real.exp (-(s : ℝ) * η * Real.log (n : ℝ) / 112) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_fin]
      _ ≤ Real.exp ((s : ℝ) * (Real.log ((n : ℝ) / (s : ℝ)) + 1)) *
            Real.exp (-(s : ℝ) * η * Real.log (n : ℝ) / 112) :=
          mul_le_mul_of_nonneg_right hchoose (Real.exp_pos _).le
      _ = Real.exp ((s : ℝ) * (Real.log ((n : ℝ) / (s : ℝ)) + 1) +
            (-(s : ℝ) * η * Real.log (n : ℝ) / 112)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(n : ℝ) / 224) := Real.exp_le_exp.mpr hexp_bd
  have hcard_range : (rangeS.card : ℝ) ≤ (n : ℝ) := by
    have hle : rangeS.card ≤ (Finset.Icc 1 n).card := Finset.card_filter_le _ _
    rw [Nat.card_Icc] at hle
    exact_mod_cast (by omega : rangeS.card ≤ n)
  calc (G(Fin n, p n)).real _
      ≤ (G(Fin n, p n)).real
          (⋃ s ∈ rangeS, ⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, badSet S) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ s ∈ rangeS, (G(Fin n, p n)).real
          (⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, badSet S) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _s ∈ rangeS, Real.exp (-(n : ℝ) / 224) := Finset.sum_le_sum hpers
    _ = (rangeS.card : ℝ) * Real.exp (-(n : ℝ) / 224) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * Real.exp (-(n : ℝ) / 224) :=
        mul_le_mul_of_nonneg_right hcard_range (Real.exp_pos _).le
    _ = Real.exp (Real.log (n : ℝ) + -(n : ℝ) / 224) := by
        rw [Real.exp_add, Real.exp_log hn_pos]
    _ ≤ Real.exp (Real.log (n : ℝ) * -(23 / 10 : ℝ)) := by
        apply Real.exp_le_exp.mpr
        linarith
    _ = (n : ℝ) ^ (-(23 / 10 : ℝ)) := (Real.rpow_def_of_pos hn_pos _).symm

private lemma smallSet_entropy_antitone {A B₀ x_max : ℝ} (hB₀ : 0 < B₀)
    (hderiv_end : A + B₀ * (Real.log x_max + 1) ≤ 0) :
    AntitoneOn (fun x : ℝ ↦ A * x + B₀ * (x * Real.log x)) (Set.Icc 1 x_max) := by
  let q : ℝ → ℝ := fun x ↦ A * x + B₀ * (x * Real.log x)
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt q (A + B₀ * (Real.log x + 1)) x := by
    intro x hx
    have hxne : x ≠ 0 := hx.ne'
    have h1 : HasDerivAt (fun y : ℝ ↦ A * y) A x := by
      simpa using (hasDerivAt_id x).const_mul A
    have h2 : HasDerivAt (fun y : ℝ ↦ y * Real.log y) (Real.log x + 1) x := by
      have hm := (hasDerivAt_id x).mul (Real.hasDerivAt_log hxne)
      rw [show (1 : ℝ) * Real.log x + id x * x⁻¹ = Real.log x + 1 by
        simp [mul_inv_cancel₀ hxne]] at hm
      exact hm
    exact h1.add (h2.const_mul B₀)
  refine antitoneOn_of_deriv_nonpos (convex_Icc 1 x_max) ?_ ?_ ?_
  · intro x hx
    have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx.1
    exact (hderiv x hx_pos).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hx_pos : (0 : ℝ) < x := lt_trans zero_lt_one hx.1
    exact (hderiv x hx_pos).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hx_pos : (0 : ℝ) < x := lt_trans zero_lt_one hx.1
    rw [(hderiv x hx_pos).deriv]
    have hlog_le : Real.log x ≤ Real.log x_max := Real.log_le_log hx_pos hx.2.le
    have hmul : B₀ * (Real.log x + 1) ≤ B₀ * (Real.log x_max + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hB₀.le
    linarith

private lemma eventually_smallSet_polylog_le (η : ℝ) :
    ∀ᶠ x : ℝ in atTop, 1 + Real.log x * (2 + Real.log η + Real.log x) ≤ x := by
  have hc1 : (0 : ℝ) < 1 / (4 * (|2 + Real.log η| + 1)) := by positivity
  filter_upwards [eventually_log_le_mul hc1,
    eventually_log_le_mul_rpow_half (by norm_num : (0 : ℝ) < 1 / 4),
    eventually_ge_atTop (4 : ℝ)] with x hlin hhalf hx4
  have hx_pos : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hsq : (Real.log x) ^ 2 ≤ (1 / 16 : ℝ) * x := by
    have h1 : (Real.log x) ^ 2 ≤ ((1 / 4 : ℝ) * x ^ (1 / 2 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlog_nn hhalf 2
    have hrpow_sq : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
      norm_num
    rw [mul_pow, hrpow_sq] at h1
    linarith
  have hmid : (2 + Real.log η) * Real.log x ≤ (1 / 4 : ℝ) * x := by
    have habs : 2 + Real.log η ≤ |2 + Real.log η| + 1 := by
      linarith [le_abs_self (2 + Real.log η)]
    have hpos : 0 < |2 + Real.log η| + 1 := by positivity
    calc (2 + Real.log η) * Real.log x
        ≤ (|2 + Real.log η| + 1) * Real.log x := mul_le_mul_of_nonneg_right habs hlog_nn
      _ ≤ (|2 + Real.log η| + 1) * (1 / (4 * (|2 + Real.log η| + 1)) * x) :=
          mul_le_mul_of_nonneg_left hlin hpos.le
      _ = (1 / 4 : ℝ) * x := by field_simp [hpos.ne']
  have h1 : (1 : ℝ) ≤ (1 / 4 : ℝ) * x := by linarith
  nlinarith [sq (Real.log x)]

/-- **Single-graph internal-edge concentration for small vertex subsets**: for `η > 50` and
$p_n = \eta \log n / (n - 1)$ eventually, the probability under `G(Fin n, p n)` that some subset
$S \subseteq \mathrm{Fin}\,n$ with $1 \le |S| \le n / (\eta \log n)$ spans strictly more than
$|S| \log \log n$ internal edges is eventually at most $n^{-23/10}$. -/
theorem binomialRandom_real_exists_smallSet_internalEdges_gt_le {η : ℝ} (hη : 50 < η)
    {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in Filter.atTop,
      (p n : ℝ) = η * Real.log (n : ℝ) / ((n : ℝ) - 1)) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (G(Fin n, p n)).real
        {G : SimpleGraph (Fin n) |
          ∃ S : Finset (Fin n),
            1 ≤ S.card ∧
            (S.card : ℝ) ≤ (n : ℝ) / (η * Real.log (n : ℝ)) ∧
            (S.card : ℝ) * Real.log (Real.log (n : ℝ)) < (internalEdges G S : ℝ)} ≤
        (n : ℝ) ^ (-(23 / 10 : ℝ)) := by
  have hη_pos : 0 < η := by linarith
  have hL_tend : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLL_tend : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hL_tend
  have hLLL_tend : Tendsto (fun n : ℕ ↦ Real.log (Real.log (Real.log (n : ℝ)))) atTop atTop :=
    Real.tendsto_log_atTop.comp hLL_tend
  have hlog_div : ∀ᶠ n : ℕ in atTop, η * Real.log (n : ℝ) ≤ (n : ℝ) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_log_le_mul (inv_pos.mpr hη_pos))] with n hn
    have hmul := mul_le_mul_of_nonneg_left hn hη_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hη_pos.ne', one_mul] at hmul
  have hpoly : ∀ᶠ n : ℕ in atTop,
      1 + Real.log (Real.log (n : ℝ)) *
        (2 + Real.log η + Real.log (Real.log (n : ℝ))) ≤ Real.log (n : ℝ) :=
    hL_tend.eventually (eventually_smallSet_polylog_le η)
  filter_upwards [hp, hlog_div, hpoly, eventually_ge_atTop (2 : ℕ),
    (tendsto_atTop.mp hL_tend) 1,
    (tendsto_atTop.mp hLL_tend) (max 10 (Real.log η + 1)),
    (tendsto_atTop.mp hLLL_tend) 5] with n hpn hηL_le hpoly_n hn2 hL1 hLL_ge hLLL5
  classical
  set L : ℝ := Real.log (n : ℝ)
  set LL : ℝ := Real.log L
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hL_pos : 0 < L := by linarith
  have hLL10 : (10 : ℝ) ≤ LL := (le_max_left _ _).trans hLL_ge
  have hLL_η : Real.log η + 1 ≤ LL := (le_max_right _ _).trans hLL_ge
  have hLL_pos : 0 < LL := by linarith
  have hηL_pos : 0 < η * L := mul_pos hη_pos hL_pos
  set x_max : ℝ := (n : ℝ) / (η * L)
  have hx_max_ge1 : 1 ≤ x_max := (one_le_div hηL_pos).mpr hηL_le
  set c₁ : ℝ := Real.log ((n : ℝ) * Real.exp 1)
  set c₂ : ℝ := Real.log (Real.exp 1 * η * L / (2 * ((n : ℝ) - 1) * LL))
  set A : ℝ := c₁ + LL * c₂
  set B₀ : ℝ := LL - 1
  have hB₀_pos : 0 < B₀ := by linarith
  have hc₁_eq : c₁ = L + 1 := by
    simp only [c₁]
    rw [Real.log_mul hn_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
  have hc₂_eq : c₂ = 1 + Real.log η + LL - Real.log 2 - Real.log ((n : ℝ) - 1) - Real.log LL := by
    simp only [c₂]
    have hnum : Real.exp 1 * η * L ≠ 0 := by positivity
    have hden : 2 * ((n : ℝ) - 1) * LL ≠ 0 := by positivity
    rw [Real.log_div hnum hden, Real.log_mul (mul_pos (Real.exp_pos 1) hη_pos).ne' hL_pos.ne',
      Real.log_mul (Real.exp_pos 1).ne' hη_pos.ne', Real.log_exp,
      Real.log_mul (by positivity : (2 * ((n : ℝ) - 1)) ≠ 0) hLL_pos.ne',
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hn1_pos.ne']
    ring
  have hlog_ratio_n : L - Real.log ((n : ℝ) - 1) ≤ 1 := by
    rw [← Real.log_div hn_pos.ne' hn1_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos)
    have h2 : (n : ℝ) / ((n : ℝ) - 1) - 1 = 1 / ((n : ℝ) - 1) := by field_simp [hn1_pos.ne']; ring
    have h3 : 1 / ((n : ℝ) - 1) ≤ 1 := (div_le_one hn1_pos).mpr (by linarith)
    linarith
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hderiv_end : A + B₀ * (Real.log x_max + 1) ≤ 0 := by
    have hxlog : Real.log x_max = L - Real.log η - LL := by
      simp only [x_max]
      rw [Real.log_div hn_pos.ne' hηL_pos.ne', Real.log_mul hη_pos.ne' hL_pos.ne']
      ring
    have halg : A + B₀ * (Real.log x_max + 1) =
        LL * (L - Real.log ((n : ℝ) - 1)) + Real.log η +
          LL * (3 - Real.log 2 - Real.log LL) := by
      simp only [A, B₀, hc₁_eq, hc₂_eq, hxlog]
      ring
    rw [halg]
    have h1 : LL * (L - Real.log ((n : ℝ) - 1)) ≤ LL := by nlinarith
    have h2 : LL * (3 - Real.log 2 - Real.log LL) ≤ LL * (-2) := by nlinarith
    linarith
  have hq_anti : AntitoneOn (fun x : ℝ ↦ A * x + B₀ * (x * Real.log x)) (Set.Icc 1 x_max) :=
    smallSet_entropy_antitone hB₀_pos hderiv_end
  have hq1_le : A ≤ -(33 / 10 : ℝ) * L := by
    have hlogLL_nn : 0 ≤ Real.log LL := by linarith
    have hc₂_le : c₂ ≤ 2 + Real.log η + LL - L := by
      rw [hc₂_eq]
      linarith
    have hA_le : A ≤ (L + 1) + LL * (2 + Real.log η + LL - L) := by
      simp only [A, hc₁_eq]
      nlinarith
    have hA_le2 : A ≤ L + (1 + LL * (2 + Real.log η + LL)) - L * LL := by linarith
    have hLL_sub : (6 : ℝ) ≤ LL - 2 := by linarith
    nlinarith
  let rangeS : Finset ℕ := (Finset.Icc 2 n).filter fun s ↦ (s : ℝ) ≤ x_max
  let badSet : Finset (Fin n) → Set (SimpleGraph (Fin n)) := fun S ↦
    {G : SimpleGraph (Fin n) | (S.card : ℝ) * LL < (internalEdges G S : ℝ)}
  have hsub : {G : SimpleGraph (Fin n) |
      ∃ S : Finset (Fin n),
        1 ≤ S.card ∧ (S.card : ℝ) ≤ x_max ∧ (S.card : ℝ) * LL < (internalEdges G S : ℝ)} ⊆
      ⋃ s ∈ rangeS, ⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, badSet S := by
    rintro G ⟨S, hS1, hSmax, hSint⟩
    have hS2 : 2 ≤ S.card := by
      by_contra hlt
      have hle1 : S.card ≤ 1 := by omega
      have hzero := internalEdges_eq_zero_of_card_le_one G hle1
      rw [hzero, Nat.cast_zero] at hSint
      have hpos : 0 < (S.card : ℝ) * LL := by
        have : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS1
        positivity
      linarith
    have hSn : S.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ S
    refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hS2, hSn⟩, hSmax⟩) ?_
    exact Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩) hSint
  have hpers : ∀ s ∈ rangeS,
      (G(Fin n, p n)).real (⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, badSet S) ≤
        Real.exp A := by
    intro s hs
    obtain ⟨hsIcc, hsmax⟩ := Finset.mem_filter.mp hs
    have hs2 : 2 ≤ s := (Finset.mem_Icc.mp hsIcc).1
    have hs1 : 1 ≤ s := by omega
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    let k : ℕ := ⌈(s : ℝ) * LL⌉₊
    have hk_ge : (s : ℝ) * LL ≤ (k : ℝ) := Nat.le_ceil _
    have hk_pos_real : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (mul_pos hs_pos hLL_pos) hk_ge
    have hk1 : 1 ≤ k := by exact_mod_cast (Nat.ceil_pos.mpr (mul_pos hs_pos hLL_pos))
    let base : ℝ := (s : ℝ) * Real.exp 1 * η * L / (2 * ((n : ℝ) - 1) * LL)
    have hbase_pos : 0 < base := by positivity
    have hbase_le1 : base ≤ 1 := by
      have hexp1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      have hnum : (s : ℝ) * Real.exp 1 * η * L ≤ (n : ℝ) * Real.exp 1 := by
        have h1 : (s : ℝ) * (η * L) ≤ (n : ℝ) := (le_div_iff₀ hηL_pos).mp hsmax
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos 1).le
        linarith
      have hden : (n : ℝ) * Real.exp 1 ≤ 2 * ((n : ℝ) - 1) * LL := by nlinarith
      exact (div_le_one (by positivity)).mpr (hnum.trans hden)
    have hperS : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        (G(Fin n, p n)).real (badSet S) ≤ Real.exp ((s : ℝ) * LL * Real.log base) := by
      intro S hS
      have hScard : S.card = s := (Finset.mem_powersetCard.mp hS).2
      have hsub_k : badSet S ⊆ {G : SimpleGraph (Fin n) | k ≤ internalEdges G S} := by
        intro G hG
        simp only [badSet, Set.mem_ofPred_eq, hScard] at hG ⊢
        exact Nat.ceil_le.mpr hG.le
      have hch_k : ((s.choose 2).choose k : ℝ) * (p n : ℝ) ^ k ≤ base ^ k := by
        have h1 := choose_le_mul_exp_div_pow (s.choose 2) hk1
        have hp_nn : 0 ≤ (p n : ℝ) := (p n).2.1
        have h2 : (s.choose 2 : ℝ) * Real.exp 1 / (k : ℝ) * (p n : ℝ) ≤ base := by
          have hch2 := choose_two_cast_le_sq_div_two s
          calc (s.choose 2 : ℝ) * Real.exp 1 / (k : ℝ) * (p n : ℝ)
              ≤ ((s : ℝ) ^ 2 / 2) * Real.exp 1 / (k : ℝ) * (p n : ℝ) := by gcongr
            _ ≤ ((s : ℝ) ^ 2 / 2) * Real.exp 1 / ((s : ℝ) * LL) * (p n : ℝ) := by
                gcongr
            _ = base := by
                simp only [base, hpn]
                field_simp [hs_pos.ne', hn1_pos.ne', hLL_pos.ne']
        calc ((s.choose 2).choose k : ℝ) * (p n : ℝ) ^ k
            ≤ ((s.choose 2 : ℝ) * Real.exp 1 / (k : ℝ)) ^ k * (p n : ℝ) ^ k :=
              mul_le_mul_of_nonneg_right h1 (pow_nonneg hp_nn k)
          _ = ((s.choose 2 : ℝ) * Real.exp 1 / (k : ℝ) * (p n : ℝ)) ^ k := (mul_pow _ _ k).symm
          _ ≤ base ^ k := pow_le_pow_left₀ (by positivity) h2 k
      have hrpow_le : base ^ k ≤ Real.exp ((s : ℝ) * LL * Real.log base) := by
        calc base ^ k = base ^ (k : ℝ) := (Real.rpow_natCast base k).symm
          _ ≤ base ^ ((s : ℝ) * LL) :=
              Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le1 hk_ge
          _ = Real.exp ((s : ℝ) * LL * Real.log base) := by
              rw [Real.rpow_def_of_pos hbase_pos, mul_comm]
      calc (G(Fin n, p n)).real (badSet S)
          ≤ (G(Fin n, p n)).real {G | k ≤ internalEdges G S} :=
            measureReal_mono hsub_k (measure_ne_top _ _)
        _ ≤ ((s.choose 2).choose k : ℝ) * (p n : ℝ) ^ k := by
            simpa [hScard] using binomialRandom_real_internalEdges_ge_le S (p n) k
        _ ≤ base ^ k := hch_k
        _ ≤ Real.exp ((s : ℝ) * LL * Real.log base) := hrpow_le
    have hchoose_s : (n.choose s : ℝ) ≤ Real.exp ((s : ℝ) * (c₁ - Real.log (s : ℝ))) := by
      refine (choose_le_mul_exp_div_pow n hs1).trans_eq ?_
      have hpos : 0 < (n : ℝ) * Real.exp 1 / (s : ℝ) := by positivity
      calc ((n : ℝ) * Real.exp 1 / (s : ℝ)) ^ s
          = (Real.exp (Real.log ((n : ℝ) * Real.exp 1 / (s : ℝ)))) ^ s := by
            rw [Real.exp_log hpos]
        _ = Real.exp ((s : ℝ) * Real.log ((n : ℝ) * Real.exp 1 / (s : ℝ))) :=
            (Real.exp_nat_mul _ _).symm
        _ = Real.exp ((s : ℝ) * (c₁ - Real.log (s : ℝ))) := by
            rw [Real.log_div (mul_pos hn_pos (Real.exp_pos 1)).ne' hs_pos.ne']
    have hlog_base : Real.log base = Real.log (s : ℝ) + c₂ := by
      have hfac : base = (s : ℝ) * (Real.exp 1 * η * L / (2 * ((n : ℝ) - 1) * LL)) := by
        simp only [base]; ring
      rw [hfac, Real.log_mul hs_pos.ne' (by positivity)]
    have hexp_eq : (s : ℝ) * (c₁ - Real.log (s : ℝ)) + (s : ℝ) * LL * Real.log base =
        A * (s : ℝ) + B₀ * ((s : ℝ) * Real.log (s : ℝ)) := by
      rw [hlog_base]
      simp only [A, B₀]
      ring
    have hq_le : A * (s : ℝ) + B₀ * ((s : ℝ) * Real.log (s : ℝ)) ≤ A := by
      have h1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
      have hle := hq_anti ⟨le_rfl, hx_max_ge1⟩ ⟨h1, hsmax⟩ h1
      simpa using hle
    calc (G(Fin n, p n)).real
            (⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, badSet S)
        ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            (G(Fin n, p n)).real (badSet S) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            Real.exp ((s : ℝ) * LL * Real.log base) := Finset.sum_le_sum hperS
      _ = (n.choose s : ℝ) * Real.exp ((s : ℝ) * LL * Real.log base) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_fin]
      _ ≤ Real.exp ((s : ℝ) * (c₁ - Real.log (s : ℝ))) *
            Real.exp ((s : ℝ) * LL * Real.log base) :=
          mul_le_mul_of_nonneg_right hchoose_s (Real.exp_pos _).le
      _ = Real.exp (A * (s : ℝ) + B₀ * ((s : ℝ) * Real.log (s : ℝ))) := by
          rw [← Real.exp_add, hexp_eq]
      _ ≤ Real.exp A := Real.exp_le_exp.mpr hq_le
  have hcard_range : (rangeS.card : ℝ) ≤ (n : ℝ) := by
    have hle : rangeS.card ≤ (Finset.Icc 2 n).card := Finset.card_filter_le _ _
    rw [Nat.card_Icc] at hle
    exact_mod_cast (by omega : rangeS.card ≤ n)
  calc (G(Fin n, p n)).real _
      ≤ (G(Fin n, p n)).real
          (⋃ s ∈ rangeS, ⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, badSet S) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ s ∈ rangeS, (G(Fin n, p n)).real
          (⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, badSet S) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _s ∈ rangeS, Real.exp A := Finset.sum_le_sum hpers
    _ = (rangeS.card : ℝ) * Real.exp A := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * Real.exp A := mul_le_mul_of_nonneg_right hcard_range (Real.exp_pos _).le
    _ = Real.exp (L + A) := by rw [← Real.exp_log hn_pos, ← Real.exp_add]
    _ ≤ Real.exp (L * -(23 / 10 : ℝ)) := by apply Real.exp_le_exp.mpr; linarith
    _ = (n : ℝ) ^ (-(23 / 10 : ℝ)) := (Real.rpow_def_of_pos hn_pos _).symm

end SingleGraphConcentration

/-! ### 3. Dynamic Reachability Set Process -/

section DynamicReachability

/-- Set of vertices reachable from `x` in `k` steps starting at time `s` along the dynamic graph
sequence `G : ℤ → SimpleGraph V`, permitting waiting at any vertex or traversing an edge of
`G (s + j + 1)` at step `j + 1`. -/
noncomputable def dynamicReachable {V : Type*} [Fintype V] [DecidableEq V]
    (G : ℤ → SimpleGraph V) (s : ℤ) (x : V) : ℕ → Finset V
  | 0 => {x}
  | k + 1 => by
    classical
    exact dynamicReachable G s x k ∪
      Finset.univ.filter (fun v ↦ ∃ z ∈ dynamicReachable G s x k, (G (s + k + 1)).Adj z v)

/-- Initial step of the dynamic reachability set process: $T_x^0 = \{x\}$. -/
@[simp]
theorem dynamicReachable_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : ℤ → SimpleGraph V) (s : ℤ) (x : V) :
    dynamicReachable G s x 0 = {x} := by
  unfold dynamicReachable
  rfl

/-- One-step recurrence of the dynamic reachability set process for any decidable adjacency
relation on `G (s + k + 1)`. -/
theorem dynamicReachable_succ {V : Type*} [Fintype V] [DecidableEq V]
    (G : ℤ → SimpleGraph V) (s : ℤ) (x : V) (k : ℕ)
    [DecidableRel (G (s + k + 1)).Adj] :
    dynamicReachable G s x (k + 1) =
      dynamicReachable G s x k ∪
        Finset.univ.filter
          (fun v ↦ ∃ z ∈ dynamicReachable G s x k, (G (s + k + 1)).Adj z v) := by
  rw [dynamicReachable]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership characterization for one step of the dynamic reachability set process. -/
theorem mem_dynamicReachable_succ {V : Type*} [Fintype V] [DecidableEq V]
    (G : ℤ → SimpleGraph V) (s : ℤ) (x : V) (k : ℕ) (v : V) :
    v ∈ dynamicReachable G s x (k + 1) ↔
      v ∈ dynamicReachable G s x k ∨
        ∃ z ∈ dynamicReachable G s x k, (G (s + k + 1)).Adj z v := by
  classical
  rw [dynamicReachable_succ]
  simp

/-- The starting vertex `x` belongs to `dynamicReachable G s x k` for every `k : ℕ`. -/
theorem mem_dynamicReachable_self {V : Type*} [Fintype V] [DecidableEq V]
    (G : ℤ → SimpleGraph V) (s : ℤ) (x : V) (k : ℕ) :
    x ∈ dynamicReachable G s x k := by
  induction k with
  | zero => exact Finset.mem_singleton_self x
  | succ k ih => exact (mem_dynamicReachable_succ G s x k x).mpr (Or.inl ih)

/-- Monotonicity of the dynamic reachability set process in the step count `k`. -/
theorem dynamicReachable_mono {V : Type*} [Fintype V] [DecidableEq V]
    (G : ℤ → SimpleGraph V) (s : ℤ) (x : V) {j k : ℕ} (hjk : j ≤ k) :
    dynamicReachable G s x j ⊆ dynamicReachable G s x k := by
  refine monotone_nat_of_le_succ (fun m v hv ↦ ?_) hjk
  exact (mem_dynamicReachable_succ G s x m v).mpr (Or.inl hv)

private lemma exists_adj_mem_notMem_of_walk {V : Type*} {H : SimpleGraph V}
    {T : Finset V} {u v : V} (p : H.Walk u v) (hu : u ∈ T) (hv : v ∉ T) :
    ∃ z ∈ T, ∃ w ∉ T, H.Adj z w := by
  induction p with
  | nil => exact absurd hu hv
  | @cons a b c hab p ih =>
    by_cases hb : b ∈ T
    · exact ih hb hv
    · exact ⟨a, hu, b, hb, hab⟩

/-- Strict cardinality growth of the dynamic reachability set across a connected graph snapshot
whenever the reachable set has not yet covered the whole vertex set. -/
theorem dynamicReachable_card_lt_succ_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    (G : ℤ → SimpleGraph V) (s : ℤ) (x : V) (k : ℕ)
    (hconn : (G (s + k + 1)).Connected)
    (hne : dynamicReachable G s x k ≠ Finset.univ) :
    (dynamicReachable G s x k).card < (dynamicReachable G s x (k + 1)).card := by
  have hy_ex : ∃ y : V, y ∉ dynamicReachable G s x k := by
    by_contra hall
    push Not at hall
    exact hne (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨y, hy⟩ := hy_ex
  obtain ⟨p⟩ := hconn x y
  obtain ⟨z, hz, w, hw, hzw⟩ :=
    exists_adj_mem_notMem_of_walk p (mem_dynamicReachable_self G s x k) hy
  have hw_next : w ∈ dynamicReachable G s x (k + 1) :=
    (mem_dynamicReachable_succ G s x k w).mpr (Or.inr ⟨z, hz, hzw⟩)
  exact Finset.card_lt_card
    (Finset.ssubset_iff_of_subset (dynamicReachable_mono G s x (Nat.le_succ k)) |>.mpr
      ⟨w, hw_next, hw⟩)

/-- Full-graph reachability after `|V| - 1` consecutive connected snapshots on a nonempty finite
vertex type `V`. -/
theorem dynamicReachable_eq_univ_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : ℤ → SimpleGraph V) (s : ℤ) (x : V)
    (hconn : ∀ j < Fintype.card V - 1, (G (s + j + 1)).Connected) :
    dynamicReachable G s x (Fintype.card V - 1) = Finset.univ := by
  have hstep : ∀ k ≤ Fintype.card V - 1,
      k + 1 ≤ (dynamicReachable G s x k).card ∨ dynamicReachable G s x k = Finset.univ := by
    intro k
    induction k with
    | zero =>
      intro _
      exact Or.inl (by simp)
    | succ k ih =>
      intro hk
      rcases ih (by omega) with hcard | huniv
      · by_cases hne : dynamicReachable G s x k = Finset.univ
        · right
          exact Finset.eq_univ_iff_forall.mpr fun v ↦
            dynamicReachable_mono G s x (Nat.le_succ k) (hne ▸ Finset.mem_univ v)
        · left
          have hlt := dynamicReachable_card_lt_succ_of_connected G s x k
            (hconn k (by omega)) hne
          omega
      · right
        exact Finset.eq_univ_iff_forall.mpr fun v ↦
          dynamicReachable_mono G s x (Nat.le_succ k) (huniv ▸ Finset.mem_univ v)
  have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ‹Nonempty V›
  rcases hstep (Fintype.card V - 1) le_rfl with hcard | huniv
  · exact Finset.eq_univ_of_card _
      (le_antisymm (Finset.card_le_univ _) (by omega))
  · exact huniv

/-- Exponential upper bound `(D + 1) ^ k` on the cardinality of `dynamicReachable G s x k` when
every graph snapshot in the window has maximum degree at most `D`. -/
theorem dynamicReachable_card_le_pow {V : Type*} [Fintype V] [DecidableEq V]
    (G : ℤ → SimpleGraph V) (s : ℤ) (x : V) (k D : ℕ)
    [∀ j : ℕ, DecidableRel (G (s + j + 1)).Adj]
    (hdeg : ∀ j < k, ∀ v : V, (G (s + j + 1)).degree v ≤ D) :
    (dynamicReachable G s x k).card ≤ (D + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    let T : Finset V := dynamicReachable G s x k
    have hsub : dynamicReachable G s x (k + 1) ⊆
        T.biUnion (fun z ↦ insert z ((G (s + k + 1)).neighborFinset z)) := by
      intro v hv
      rcases (mem_dynamicReachable_succ G s x k v).mp hv with hvT | ⟨z, hzT, hzv⟩
      · exact Finset.mem_biUnion.mpr ⟨v, hvT, Finset.mem_insert_self v _⟩
      · exact Finset.mem_biUnion.mpr
          ⟨z, hzT, Finset.mem_insert_of_mem ((G (s + k + 1)).mem_neighborFinset z v |>.mpr hzv)⟩
    have hT_le : T.card ≤ (D + 1) ^ k :=
      ih fun j hj v ↦ hdeg j (Nat.lt_succ_of_lt hj) v
    calc (dynamicReachable G s x (k + 1)).card
        ≤ (T.biUnion (fun z ↦ insert z ((G (s + k + 1)).neighborFinset z))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ z ∈ T, (insert z ((G (s + k + 1)).neighborFinset z)).card := Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ T, (D + 1) := by
          refine Finset.sum_le_sum fun z _ ↦ ?_
          calc (insert z ((G (s + k + 1)).neighborFinset z)).card
              ≤ ((G (s + k + 1)).neighborFinset z).card + 1 := Finset.card_insert_le _ _
            _ = (G (s + k + 1)).degree z + 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree]
            _ ≤ D + 1 := Nat.add_le_add_right (hdeg k (Nat.lt_succ_self k) z) 1
      _ = T.card * (D + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (D + 1) ^ k * (D + 1) := Nat.mul_le_mul_right (D + 1) hT_le
      _ = (D + 1) ^ (k + 1) := (pow_succ (D + 1) k).symm

/-- Lower bound `c ^ k ≤ inhomogTransition P s (s + k) x y` for every vertex `y` reachable in `k`
steps from `x`, whenever diagonal and adjacent one-step transition probabilities are bounded below
by `c ≥ 0`. -/
theorem inhomogTransition_ge_pow_of_mem_dynamicReachable {V : Type*} [Fintype V] [DecidableEq V]
    (G : ℤ → SimpleGraph V) (P : ℤ → Matrix V V ℝ) (s : ℤ) (x : V) (k : ℕ) {c : ℝ}
    (hP : ∀ u, IsStochasticMatrix (P u)) (hc : 0 ≤ c)
    (hdiag : ∀ j < k, ∀ z : V, c ≤ P (s + j + 1) z z)
    (hadj : ∀ j < k, ∀ z v : V, (G (s + j + 1)).Adj z v → c ≤ P (s + j + 1) z v)
    {y : V} (hy : y ∈ dynamicReachable G s x k) :
    c ^ k ≤ inhomogTransition P s (s + k) x y := by
  induction k generalizing y with
  | zero =>
    have hyx : y = x := Finset.mem_singleton.mp hy
    subst hyx
    simp
  | succ k ih =>
    have hsk : s ≤ s + (k : ℤ) := by omega
    rw [show s + ((k + 1 : ℕ) : ℤ) = (s + (k : ℤ)) + 1 by omega,
      inhomogTransition_succ_right P hsk, Matrix.mul_apply, pow_succ]
    have hnonneg : ∀ z : V, 0 ≤ inhomogTransition P s (s + k) x z * P (s + k + 1) z y := fun z ↦
      mul_nonneg ((isStochasticMatrix_inhomogTransition hP s (s + k)).nonneg x z)
        ((hP (s + k + 1)).nonneg z y)
    rcases (mem_dynamicReachable_succ G s x k y).mp hy with hyk | ⟨z, hzk, hzy⟩
    · have hih := ih (fun j hj ↦ hdiag j (Nat.lt_succ_of_lt hj))
        (fun j hj ↦ hadj j (Nat.lt_succ_of_lt hj)) hyk
      have hstep := hdiag k (Nat.lt_succ_self k) y
      calc c ^ k * c
          ≤ inhomogTransition P s (s + k) x y * P (s + k + 1) y y :=
            mul_le_mul hih hstep hc ((isStochasticMatrix_inhomogTransition hP s (s + k)).nonneg x y)
        _ ≤ ∑ z : V, inhomogTransition P s (s + k) x z * P (s + k + 1) z y :=
            Finset.single_le_sum (fun z _ ↦ hnonneg z) (Finset.mem_univ y)
    · have hih := ih (fun j hj ↦ hdiag j (Nat.lt_succ_of_lt hj))
        (fun j hj ↦ hadj j (Nat.lt_succ_of_lt hj)) hzk
      have hstep := hadj k (Nat.lt_succ_self k) z y hzy
      calc c ^ k * c
          ≤ inhomogTransition P s (s + k) x z * P (s + k + 1) z y :=
            mul_le_mul hih hstep hc ((isStochasticMatrix_inhomogTransition hP s (s + k)).nonneg x z)
        _ ≤ ∑ z' : V, inhomogTransition P s (s + k) x z' * P (s + k + 1) z' y :=
            Finset.single_le_sum (fun z' _ ↦ hnonneg z') (Finset.mem_univ z)

/-- Vanishing of `inhomogTransition P s (s + k) x y` outside `dynamicReachable G s x k` whenever
each one-step transition matrix `P (s + j + 1)` is supported on self-loops and edges of
`G (s + j + 1)`. -/
theorem inhomogTransition_eq_zero_of_notMem_dynamicReachable {V : Type*} [Fintype V]
    [DecidableEq V] (G : ℤ → SimpleGraph V) (P : ℤ → Matrix V V ℝ) (s : ℤ) (x : V) (k : ℕ)
    (hsupp : ∀ j < k, ∀ z v : V, z ≠ v → ¬ (G (s + j + 1)).Adj z v → P (s + j + 1) z v = 0)
    {y : V} (hy : y ∉ dynamicReachable G s x k) :
    inhomogTransition P s (s + k) x y = 0 := by
  induction k generalizing y with
  | zero =>
    have hxy : x ≠ y := fun h ↦ hy (h ▸ Finset.mem_singleton_self x)
    simp [Matrix.one_apply_ne hxy]
  | succ k ih =>
    have hsk : s ≤ s + (k : ℤ) := by omega
    rw [show s + ((k + 1 : ℕ) : ℤ) = (s + (k : ℤ)) + 1 by omega,
      inhomogTransition_succ_right P hsk, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hzk : z ∈ dynamicReachable G s x k
    · have hzy_ne : z ≠ y :=
        fun h ↦ hy ((mem_dynamicReachable_succ G s x k y).mpr (Or.inl (h ▸ hzk)))
      have hzy_nadj : ¬ (G (s + k + 1)).Adj z y :=
        fun hadj ↦ hy ((mem_dynamicReachable_succ G s x k y).mpr (Or.inr ⟨z, hzk, hadj⟩))
      rw [hsupp k (Nat.lt_succ_self k) z y hzy_ne hzy_nadj, mul_zero]
    · rw [ih (fun j hj ↦ hsupp j (Nat.lt_succ_of_lt hj)) hzk, zero_mul]

end DynamicReachability

/-! ### 4. Concrete Non-Vacuity Witness on `Fin 3` -/

section Witness

private def path3Graph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

private local instance instDecidableRelPath3Graph : DecidableRel path3Graph.Adj :=
  fun u v ↦ by unfold path3Graph; infer_instance

private lemma path3Graph_connected : path3Graph.Connected := by
  have h1 : ∀ v : Fin 3, path3Graph.Reachable 1 v := fun v ↦ by
    fin_cases v
    · exact (show path3Graph.Adj 1 0 by simp [path3Graph]).reachable
    · exact SimpleGraph.Reachable.refl 1
    · exact (show path3Graph.Adj 1 2 by simp [path3Graph]).reachable
  exact { preconnected := fun u v ↦ (h1 u).symm.trans (h1 v), nonempty := ⟨0⟩ }

private noncomputable def lazyPath3Matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1 / 2
    else if path3Graph.Adj i j then (if i = 1 then 1 / 4 else 1 / 2)
    else 0

private lemma isStochasticMatrix_lazyPath3Matrix : IsStochasticMatrix lazyPath3Matrix :=
  ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [lazyPath3Matrix, path3Graph],
   fun i ↦ by fin_cases i <;> norm_num [lazyPath3Matrix, path3Graph, Fin.sum_univ_three]⟩

/-- Non-vacuity witness on `Fin 3`: verifies the subset handshaking identity, exact cut-edge
binomial law, internal-edge union bound, full-graph dynamic reachability in two connected steps,
degree-based volume bound, and transition-probability lower and zero-support bounds. -/
theorem exists_dynamicERCuts_fin_three_witness :
    ∃ (G : ℤ → SimpleGraph (Fin 3)) (P : ℤ → Matrix (Fin 3) (Fin 3) ℝ)
      (S : Finset (Fin 3)) (p : unitInterval),
      (p : ℝ) = 1 / 2 ∧
      cutEdges (G 0) S = 1 ∧
      internalEdges (G 0) S = 1 ∧
      (∀ [DecidableRel (G 0).Adj],
        ∑ x ∈ S, (G 0).degree x = cutEdges (G 0) S + 2 * internalEdges (G 0) S) ∧
      HasLaw (fun H : SimpleGraph (Fin 3) ↦ cutEdges H S) Bin(2, p) G(Fin 3, p) ∧
      (G(Fin 3, p)).real {H : SimpleGraph (Fin 3) | 1 ≤ internalEdges H S} ≤ 1 / 2 ∧
      dynamicReachable G 0 0 2 = Finset.univ ∧
      (dynamicReachable G 0 0 1).card ≤ 3 ∧
      (1 / 16 : ℝ) ≤ inhomogTransition P 0 2 0 2 ∧
      inhomogTransition P 0 1 0 2 = 0 := by
  let G : ℤ → SimpleGraph (Fin 3) := fun _ ↦ path3Graph
  let P : ℤ → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ lazyPath3Matrix
  let S : Finset (Fin 3) := {0, 1}
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hcut : cutEdges path3Graph S = 1 := by
    rw [cutEdges_def]
    decide
  have hint : internalEdges path3Graph S = 1 := by
    classical
    have hsum := sum_degree_eq_cutEdges_add_two_mul_internalEdges path3Graph S
    have hdeg : ∑ x ∈ S, path3Graph.degree x = 3 := by decide
    omega
  have hScard : S.card * Sᶜ.card = 2 := by decide
  have hreach2 : dynamicReachable G 0 0 2 = Finset.univ := by
    have h := dynamicReachable_eq_univ_of_connected G 0 0 (fun _ _ ↦ path3Graph_connected)
    simpa [Fintype.card_fin] using h
  have hcard1 : (dynamicReachable G 0 0 1).card ≤ 3 := by
    have h := dynamicReachable_card_le_pow G 0 0 1 2 (fun _ _ v ↦ by
      fin_cases v <;> decide)
    simpa using h
  have hge2 : (1 / 16 : ℝ) ≤ inhomogTransition P 0 2 0 2 := by
    have h := inhomogTransition_ge_pow_of_mem_dynamicReachable G P 0 0 2 (c := 1 / 4)
      (fun _ ↦ isStochasticMatrix_lazyPath3Matrix) (by norm_num)
      (fun _ _ z ↦ by fin_cases z <;> norm_num [P, lazyPath3Matrix])
      (fun _ _ z v hzv ↦ by
        fin_cases z <;> fin_cases v <;> simp [G, path3Graph] at hzv <;>
          norm_num [P, lazyPath3Matrix, path3Graph])
      (y := 2) (by rw [hreach2]; exact Finset.mem_univ 2)
    norm_num at h
    exact h
  have hzero1 : inhomogTransition P 0 1 0 2 = 0 := by
    have hnot : (2 : Fin 3) ∉ dynamicReachable G 0 0 1 := by
      rw [mem_dynamicReachable_succ, dynamicReachable_zero]
      simp [G, path3Graph]
    exact inhomogTransition_eq_zero_of_notMem_dynamicReachable G P 0 0 1
      (fun _ _ z v hne hnadj ↦ by
        fin_cases z <;> fin_cases v <;>
          simp [G, P, lazyPath3Matrix, path3Graph] at hne hnadj ⊢) hnot
  refine ⟨G, P, S, half, rfl, hcut, hint,
    by intro _; exact sum_degree_eq_cutEdges_add_two_mul_internalEdges path3Graph S, ?_, ?_,
    hreach2, hcard1, hge2, hzero1⟩
  · simpa [hScard] using hasLaw_cutEdges_binomialRandom S half
  · have h := binomialRandom_real_internalEdges_ge_le S half 1
    have hSc : S.card = 2 := by decide
    rw [hSc] at h
    norm_num [half] at h
    exact h

end Witness

end

end Papers.arxiv_2309_14790
