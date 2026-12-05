module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingming Jin, Jiongzhi Zheng, Kun He,
   "KD-Club: An Efficient Exact Algorithm with New Coloring-based Upper Bound for the Maximum
   k-Defective Clique Problem", arXiv:2308.07235, https://arxiv.org/abs/2308.07235. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for the Maximum $k$-Defective Clique Problem

This module formalizes Section 1 and Section 2.1 (`sec-Pre`, `main.tex:222-311`) of
`arXiv:2308.07235` (Jin, Zheng, He, *KD-Club: An Efficient Exact Algorithm with New
Coloring-based Upper Bound for the Maximum $k$-Defective Clique Problem*).

## Main definitions

* `inducedEdgeCount G S`: $|E(G[S])|$, the number of edges in the subgraph induced by `S`.
* `missingEdgeCount G S`: $|E(\overline{G}[S])|$, the number of missing edges in `G[S]`.
* `graphDensity G`: $2|E| / (|V|(|V| - 1))$, the edge density of a finite simple graph.
* `closedNeighborFinset G v`, `commonNeighborFinset G u v`, `closedCommonNeighborFinset G u v`:
  neighborhood operators $N_G[v]$, $N_G(u, v)$, and $N_G[u, v]$.
* `IsKDefectiveClique G k S`: `S` is a $k$-defective clique in `G`
  ($|E(G[S])| \ge \binom{|S|}{2} - k$, equivalently $|E(\overline{G}[S])| \le k$).
* `IsKPlex G k S`: `S` is a $k$-plex in `G` (each vertex in `S` has at most $k - 1$ non-neighbors
  in `S \ {v}`).
* `maxDefectiveCliqueSizeOn G k U S`, `maxDefectiveCliqueSizeContaining G k S`,
  `maxDefectiveCliqueSize G k`: $\omega_{G[U],k}(S)$, $\omega_{G,k}(S)$, and
  $\omega_{G,k}(\emptyset)$.

## Main results

* `inducedEdgeCount_add_missingEdgeCount`: $|E(G[S])| + |E(\overline{G}[S])| = \binom{|S|}{2}$.
* `missingEdgeCount_insert` and `missingEdgeCount_union`: exact additive decomposition of missing
  edges under vertex insertion and disjoint union.
* `isKDefectiveClique_of_isClique` and `isKPlex_of_isKDefectiveClique`: a clique is a
  $k$-defective clique, and every $k$-defective clique is a $(k + 1)$-plex (`main.tex:230`).
* `maxDefectiveCliqueSizeOn_split`: binary branching identity
  $\omega_{G[U],k}(S) = \max(\omega_{G[U],k}(S \cup \{u\}), \omega_{G[U \setminus \{u\}],k}(S))$.
-/

public section

namespace Papers.arxiv_2308_07235

open Finset SimpleGraph

section InducedEdges

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The number of edges $|E(G[S])|$ in the subgraph induced by a finite vertex set `S`. -/
def inducedEdgeCount (S : Finset V) : ℕ :=
  (G.induce (S : Set V)).edgeFinset.card

/-- The vertices in `S` that are non-adjacent to `v`. -/
def nonAdjIn (S : Finset V) (v : V) : Finset V :=
  S.filter fun u => ¬G.Adj v u

/-- Membership in `nonAdjIn`. -/
theorem mem_nonAdjIn {S : Finset V} {v u : V} :
    u ∈ nonAdjIn G S v ↔ u ∈ S ∧ ¬G.Adj v u := by
  simp [nonAdjIn]

/-- `nonAdjIn G S v` is a subset of `S`. -/
theorem nonAdjIn_subset (S : Finset V) (v : V) : nonAdjIn G S v ⊆ S :=
  Finset.filter_subset _ S

/-- `nonAdjIn` on the empty set is empty. -/
@[simp]
theorem nonAdjIn_empty (v : V) : nonAdjIn G ∅ v = ∅ := by
  simp [nonAdjIn]

/-- Monotonicity of `nonAdjIn` with respect to `S`. -/
@[gcongr]
theorem nonAdjIn_mono {S T : Finset V} (h : S ⊆ T) (v : V) :
    nonAdjIn G S v ⊆ nonAdjIn G T v :=
  Finset.filter_subset_filter _ h

/-- The number of edges of `G[S]` is at most $\binom{|S|}{2}$. -/
theorem inducedEdgeCount_le_choose_two (S : Finset V) :
    inducedEdgeCount G S ≤ S.card.choose 2 := by
  classical
  unfold inducedEdgeCount
  simpa [Fintype.card_coe] using
    (G.induce (S : Set V)).card_edgeFinset_le_card_choose_two

/-- The empty vertex set has zero induced edges. -/
@[simp]
theorem inducedEdgeCount_empty : inducedEdgeCount G ∅ = 0 := by
  have h := inducedEdgeCount_le_choose_two G ∅
  simpa using h

/-- A singleton vertex set has zero induced edges. -/
@[simp]
theorem inducedEdgeCount_singleton (v : V) : inducedEdgeCount G {v} = 0 := by
  have h := inducedEdgeCount_le_choose_two G {v}
  simpa using h

end InducedEdges

section GraphCounts

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The number of missing edges $|E(\overline{G}[S])|$ in the subgraph induced by `S`. -/
def missingEdgeCount (S : Finset V) : ℕ :=
  (Gᶜ.induce (S : Set V)).edgeFinset.card

/-- The number of edges of `G[S]` plus the number of missing edges of `G[S]` equals
$\binom{|S|}{2}$. -/
theorem inducedEdgeCount_add_missingEdgeCount (S : Finset V) :
    inducedEdgeCount G S + missingEdgeCount G S = S.card.choose 2 := by
  classical
  unfold inducedEdgeCount missingEdgeCount
  have hcompl : (G.induce (S : Set V))ᶜ = Gᶜ.induce (S : Set V) := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    simp [SimpleGraph.compl_adj, Subtype.mk.injEq]
  have hcard_eq : (Gᶜ.induce (S : Set V)).edgeFinset.card =
      (G.induce (S : Set V))ᶜ.edgeFinset.card := by
    congr 1
    ext e
    simp only [SimpleGraph.mem_edgeFinset, hcompl]
  rw [hcard_eq]
  have hdisj : Disjoint (G.induce (S : Set V)).edgeFinset
      (G.induce (S : Set V))ᶜ.edgeFinset := by
    rw [SimpleGraph.disjoint_edgeFinset]
    exact disjoint_compl_right
  have hunion : (G.induce (S : Set V)).edgeFinset ∪ (G.induce (S : Set V))ᶜ.edgeFinset =
      (⊤ : SimpleGraph (S : Set V)).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        SimpleGraph.compl_adj, SimpleGraph.top_adj]
      by_cases h : (G.induce (S : Set V)).Adj a b
      · exact ⟨fun _ => (G.induce (S : Set V)).ne_of_adj h, fun _ => Or.inl h⟩
      · exact ⟨fun h' => h'.elim (fun h0 => absurd h0 h) And.left, fun hne => Or.inr ⟨hne, h⟩⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  simp [Fintype.card_coe]

/-- The number of missing edges of `G[S]` is at most $\binom{|S|}{2}$. -/
theorem missingEdgeCount_le_choose_two (S : Finset V) :
    missingEdgeCount G S ≤ S.card.choose 2 := by
  have := inducedEdgeCount_add_missingEdgeCount G S
  omega

/-- The empty vertex set has zero missing edges. -/
@[simp]
theorem missingEdgeCount_empty : missingEdgeCount G ∅ = 0 := by
  have h := missingEdgeCount_le_choose_two G ∅
  simpa using h

/-- A singleton vertex set has zero missing edges. -/
@[simp]
theorem missingEdgeCount_singleton (v : V) : missingEdgeCount G {v} = 0 := by
  have h := missingEdgeCount_le_choose_two G {v}
  simpa using h

/-- Image of the missing edges of `G[S]` in `Sym2 V`. -/
private def missingEdgeSym2 (S : Finset V) : Finset (Sym2 V) :=
  (Gᶜ.induce (S : Set V)).edgeFinset.image (Sym2.map Subtype.val)

private theorem missingEdgeCount_eq_card_missingEdgeSym2 (S : Finset V) :
    missingEdgeCount G S = (missingEdgeSym2 G S).card := by
  unfold missingEdgeCount missingEdgeSym2
  symm
  exact Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)

private theorem mem_missingEdgeSym2_iff (S : Finset V) (e : Sym2 V) :
    e ∈ missingEdgeSym2 G S ↔
      (∀ w ∈ e, w ∈ S) ∧ ¬e.IsDiag ∧ e ∈ Gᶜ.edgeSet := by
  unfold missingEdgeSym2
  constructor
  · intro he
    rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
    rw [SimpleGraph.mem_edgeFinset] at he'
    induction e' using Sym2.ind with
    | _ a b =>
      simp only [Sym2.map_mk, SimpleGraph.mem_edgeSet, SimpleGraph.comap_adj,
        Function.Embedding.coe_subtype, SimpleGraph.compl_adj] at he' ⊢
      refine ⟨fun w hw => ?_, ?_, ?_⟩
      · rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact a.2
        · exact b.2
      · rw [Sym2.mk_isDiag_iff]
        exact he'.1
      · exact he'
  · rintro ⟨hmem, hnd, hadj⟩
    induction e using Sym2.ind with
    | _ a b =>
      have ha : a ∈ (S : Set V) := hmem a (Sym2.mem_mk_left a b)
      have hb : b ∈ (S : Set V) := hmem b (Sym2.mem_mk_right a b)
      let a' : ↥(S : Set V) := ⟨a, ha⟩
      let b' : ↥(S : Set V) := ⟨b, hb⟩
      refine Finset.mem_image.mpr ⟨s(a', b'), ?_, rfl⟩
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      simpa [a', b'] using hadj

/-- Monotonicity of missing edge count with respect to vertex-set inclusion. -/
@[gcongr]
theorem missingEdgeCount_le_of_subset {S T : Finset V} (h : S ⊆ T) :
    missingEdgeCount G S ≤ missingEdgeCount G T := by
  rw [missingEdgeCount_eq_card_missingEdgeSym2, missingEdgeCount_eq_card_missingEdgeSym2]
  apply Finset.card_le_card
  intro e he
  rw [mem_missingEdgeSym2_iff] at he ⊢
  exact ⟨fun w hw => h (he.1 w hw), he.2.1, he.2.2⟩

/-- Monotonicity of missing edge count under passing to a sparser graph (`G₁ ≤ G₂`). -/
theorem missingEdgeCount_anti_graph {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ ≤ G₂) (S : Finset V) :
    missingEdgeCount G₂ S ≤ missingEdgeCount G₁ S := by
  rw [missingEdgeCount_eq_card_missingEdgeSym2, missingEdgeCount_eq_card_missingEdgeSym2]
  apply Finset.card_le_card
  intro e he
  rw [mem_missingEdgeSym2_iff] at he ⊢
  refine ⟨he.1, he.2.1, ?_⟩
  have hc : G₂ᶜ ≤ G₁ᶜ := compl_le_compl h
  exact SimpleGraph.edgeSet_mono hc he.2.2

/-- Exact decomposition of missing edges when inserting a new vertex `v ∉ S`. -/
theorem missingEdgeCount_insert {S : Finset V} {v : V} (hv : v ∉ S) :
    missingEdgeCount G (insert v S) = missingEdgeCount G S + (nonAdjIn G S v).card := by
  rw [missingEdgeCount_eq_card_missingEdgeSym2, missingEdgeCount_eq_card_missingEdgeSym2]
  let f : V → Sym2 V := fun u => s(v, u)
  have hf_inj : Set.InjOn f (nonAdjIn G S v : Set V) := by
    intro a _ b _ hab
    simp only [f, Sym2.eq_iff] at hab
    rcases hab with ⟨_, hab⟩ | ⟨h1, h2⟩
    · exact hab
    · exact h2.trans h1
  have hcard_img : ((nonAdjIn G S v).image f).card = (nonAdjIn G S v).card :=
    Finset.card_image_of_injOn hf_inj
  have hdisj : Disjoint (missingEdgeSym2 G S) ((nonAdjIn G S v).image f) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he2 with ⟨u, _, rfl⟩
    have hmem := (mem_missingEdgeSym2_iff G S s(v, u)).mp he1
    exact hv (hmem.1 v (Sym2.mem_mk_left v u))
  have hunion : missingEdgeSym2 G (insert v S) =
      missingEdgeSym2 G S ∪ (nonAdjIn G S v).image f := by
    ext e
    rw [Finset.mem_union, mem_missingEdgeSym2_iff, mem_missingEdgeSym2_iff, Finset.mem_image]
    induction e using Sym2.ind with
    | _ a b =>
      constructor
      · rintro ⟨hmem, hnd, hadj⟩
        have ha := Finset.mem_insert.mp (hmem a (Sym2.mem_mk_left a b))
        have hb := Finset.mem_insert.mp (hmem b (Sym2.mem_mk_right a b))
        have hne : a ≠ b := by
          intro h
          apply hnd
          rw [Sym2.mk_isDiag_iff]
          exact h
        have hnadj : ¬G.Adj a b := ((SimpleGraph.compl_adj G a b).mp hadj).2
        rcases ha with rfl | haS
        · rcases hb with rfl | hbS
          · exact absurd rfl hne
          · right
            exact ⟨b, Finset.mem_filter.mpr ⟨hbS, hnadj⟩, rfl⟩
        · rcases hb with rfl | hbS
          · right
            exact ⟨a, Finset.mem_filter.mpr ⟨haS, fun h => hnadj h.symm⟩, Sym2.eq_swap⟩
          · left
            refine ⟨fun w hw => ?_, hnd, hadj⟩
            rcases Sym2.mem_iff.mp hw with rfl | rfl
            · exact haS
            · exact hbS
      · rintro (⟨hmem, hnd, hadj⟩ | ⟨u, hu, heq⟩)
        · exact ⟨fun w hw => Finset.mem_insert_of_mem (hmem w hw), hnd, hadj⟩
        · have huS : u ∈ S := (Finset.mem_filter.mp hu).1
          have hnadj : ¬G.Adj v u := (Finset.mem_filter.mp hu).2
          have hvu : v ≠ u := fun h => hv (h ▸ huS)
          rw [← heq]
          refine ⟨fun w hw => ?_, ?_, ?_⟩
          · rcases Sym2.mem_iff.mp hw with h1 | h2
            · rw [h1]; exact Finset.mem_insert_self v S
            · rw [h2]; exact Finset.mem_insert_of_mem huS
          · rw [Sym2.mk_isDiag_iff]
            exact hvu
          · exact (SimpleGraph.compl_adj G v u).mpr ⟨hvu, hnadj⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_img]

/-- Exact decomposition of missing edges across a disjoint union `S ∪ A`. -/
theorem missingEdgeCount_union {S A : Finset V} (hdisj : Disjoint S A) :
    missingEdgeCount G (S ∪ A) =
      missingEdgeCount G S + missingEdgeCount G A + ∑ v ∈ A, (nonAdjIn G S v).card := by
  induction A using Finset.induction_on with
  | empty =>
    simp
  | @insert a A ha ih =>
    have hdisj' : Disjoint S A :=
      Finset.disjoint_of_subset_right (Finset.subset_insert a A) hdisj
    have haS : a ∉ S := fun h => Finset.disjoint_left.mp hdisj h (Finset.mem_insert_self a A)
    have haSA : a ∉ S ∪ A := by
      simp [haS, ha]
    rw [Finset.union_insert, missingEdgeCount_insert G haSA, ih hdisj',
      missingEdgeCount_insert G ha, Finset.sum_insert ha]
    have hfilter : nonAdjIn G (S ∪ A) a = nonAdjIn G S a ∪ nonAdjIn G A a := by
      ext u
      simp [nonAdjIn, or_and_right]
    have hdisj_f : Disjoint (nonAdjIn G S a) (nonAdjIn G A a) :=
      hdisj'.mono (Finset.filter_subset _ S) (Finset.filter_subset _ A)
    rw [hfilter, Finset.card_union_of_disjoint hdisj_f]
    omega

/-- Superadditivity of missing edges over a pairwise disjoint family of subsets of `A`. -/
theorem sum_missingEdgeCount_le_of_pairwiseDisjoint {ι : Type*}
    (I : Finset ι) (f : ι → Finset V) (A : Finset V)
    (hdisj : (I : Set ι).PairwiseDisjoint f) (hsub : ∀ i ∈ I, f i ⊆ A) :
    ∑ i ∈ I, missingEdgeCount G (f i) ≤ missingEdgeCount G A := by
  classical
  have hbi : ∑ i ∈ I, missingEdgeCount G (f i) ≤ missingEdgeCount G (I.biUnion f) := by
    induction I using Finset.induction_on with
    | empty => simp
    | @insert i I hi ih =>
      have hdisj_sub : (I : Set ι).PairwiseDisjoint f :=
        hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert i I))
      have hdisj_i : Disjoint (f i) (I.biUnion f) := by
        rw [Finset.disjoint_biUnion_right]
        intro j hj
        exact hdisj (Finset.mem_insert_self i I) (Finset.mem_insert_of_mem hj)
          (fun h => hi (h ▸ hj))
      rw [Finset.sum_insert hi, Finset.biUnion_insert, Finset.union_comm,
        missingEdgeCount_union G hdisj_i.symm]
      have hih := ih hdisj_sub (fun j hj => hsub j (Finset.mem_insert_of_mem hj))
      omega
  refine hbi.trans (missingEdgeCount_le_of_subset G ?_)
  exact Finset.biUnion_subset.mpr hsub

/-- An independent set `S` has $\binom{|S|}{2}$ missing edges. -/
theorem missingEdgeCount_of_isIndepSet {S : Finset V} (hI : G.IsIndepSet (S : Set V)) :
    missingEdgeCount G S = S.card.choose 2 := by
  have h0 : inducedEdgeCount G S = 0 := by
    unfold inducedEdgeCount
    rw [Finset.card_eq_zero, SimpleGraph.edgeFinset_eq_empty]
    ext ⟨a, ha⟩ ⟨b, hb⟩
    simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, SimpleGraph.bot_adj,
      iff_false]
    intro hadj
    exact hI ha hb (G.ne_of_adj hadj) hadj
  have hsum := inducedEdgeCount_add_missingEdgeCount G S
  omega

/-- A clique `S` has zero missing edges. -/
theorem missingEdgeCount_of_isClique {S : Finset V} (hC : G.IsClique (S : Set V)) :
    missingEdgeCount G S = 0 := by
  unfold missingEdgeCount
  rw [Finset.card_eq_zero, SimpleGraph.edgeFinset_eq_empty]
  ext ⟨a, ha⟩ ⟨b, hb⟩
  simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, SimpleGraph.compl_adj,
    SimpleGraph.bot_adj, iff_false, not_and, not_not]
  intro hne
  exact hC ha hb hne

/-- Deleting an edge `{u, v}` does not change the missing edge count of `S` unless both `u` and `v`
belong to `S`. -/
theorem missingEdgeCount_deleteEdges_of_not_both_mem {S : Finset V} {u v : V}
    (h : ¬(u ∈ S ∧ v ∈ S)) :
    missingEdgeCount (G.deleteEdges {s(u, v)}) S = missingEdgeCount G S := by
  rw [missingEdgeCount_eq_card_missingEdgeSym2, missingEdgeCount_eq_card_missingEdgeSym2]
  congr 1
  ext e
  rw [mem_missingEdgeSym2_iff, mem_missingEdgeSym2_iff]
  refine and_congr_right fun hmem => and_congr_right fun _ => ?_
  induction e using Sym2.ind with
  | _ a b =>
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj, SimpleGraph.deleteEdges_adj,
      Set.mem_singleton_iff]
    refine and_congr_right fun _ => ?_
    have hne : s(a, b) ≠ s(u, v) := by
      intro heq
      apply h
      have hu : u ∈ s(a, b) := heq ▸ Sym2.mem_mk_left u v
      have hv : v ∈ s(a, b) := heq ▸ Sym2.mem_mk_right u v
      exact ⟨hmem u hu, hmem v hv⟩
    simp [hne]

/-- `S` is a $k$-defective clique in `G` if $G[S]$ is missing at most $k$ edges
(`main.tex:303`: $|E(G[S])| \ge \binom{|S|}{2} - k$). -/
def IsKDefectiveClique (k : ℕ) (S : Finset V) : Prop :=
  missingEdgeCount G S ≤ k

/-- Characterization of `IsKDefectiveClique` in terms of missing edges. -/
theorem isKDefectiveClique_iff (k : ℕ) (S : Finset V) :
    IsKDefectiveClique G k S ↔ missingEdgeCount G S ≤ k := by
  rfl

/-- Two adjacent vertices have zero missing edges between them. -/
theorem missingEdgeCount_pair_of_adj {u v : V} (h : G.Adj u v) :
    missingEdgeCount G {u, v} = 0 := by
  rw [missingEdgeCount_insert G (by simpa using G.ne_of_adj h), missingEdgeCount_singleton]
  have hf : nonAdjIn G {v} u = ∅ := by
    ext w
    simp only [mem_nonAdjIn, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and,
      not_not]
    rintro rfl
    exact h
  rw [hf]
  simp

/-- Two distinct non-adjacent vertices have one missing edge between them. -/
theorem missingEdgeCount_pair_of_not_adj {u v : V} (hne : u ≠ v) (h : ¬G.Adj u v) :
    missingEdgeCount G {u, v} = 1 := by
  rw [missingEdgeCount_insert G (by simpa using hne), missingEdgeCount_singleton]
  have hf : nonAdjIn G {v} u = {v} := by
    ext w
    simp only [mem_nonAdjIn, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro rfl
    exact h
  rw [hf]
  simp

instance instDecidableIsKDefectiveClique (k : ℕ) (S : Finset V) :
    Decidable (IsKDefectiveClique G k S) :=
  inferInstanceAs (Decidable (missingEdgeCount G S ≤ k))

/-- Equivalent characterization matching `main.tex:303`: $G[S]$ has at least
$\binom{|S|}{2} - k$ edges. -/
theorem isKDefectiveClique_iff_edgeCount (k : ℕ) (S : Finset V) :
    IsKDefectiveClique G k S ↔ S.card.choose 2 - k ≤ inducedEdgeCount G S := by
  have h := inducedEdgeCount_add_missingEdgeCount G S
  unfold IsKDefectiveClique
  omega

/-- Equivalent additive characterization: $\binom{|S|}{2} \le |E(G[S])| + k$. -/
theorem isKDefectiveClique_iff_choose_le (k : ℕ) (S : Finset V) :
    IsKDefectiveClique G k S ↔ S.card.choose 2 ≤ inducedEdgeCount G S + k := by
  have h := inducedEdgeCount_add_missingEdgeCount G S
  unfold IsKDefectiveClique
  omega

/-- The empty set is always a $k$-defective clique. -/
@[simp]
theorem isKDefectiveClique_empty (k : ℕ) : IsKDefectiveClique G k ∅ := by
  simp [IsKDefectiveClique]

/-- Every singleton is a $k$-defective clique. -/
@[simp]
theorem isKDefectiveClique_singleton (k : ℕ) (v : V) : IsKDefectiveClique G k {v} := by
  simp [IsKDefectiveClique]

/-- Any subset of a $k$-defective clique is a $k$-defective clique. -/
theorem isKDefectiveClique_subset {k : ℕ} {S T : Finset V} (hST : S ⊆ T)
    (hT : IsKDefectiveClique G k T) : IsKDefectiveClique G k S :=
  (missingEdgeCount_le_of_subset G hST).trans hT

/-- Monotonicity of $k$-defective cliques in `k`. -/
theorem isKDefectiveClique_mono_k {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {S : Finset V}
    (hS : IsKDefectiveClique G k₁ S) : IsKDefectiveClique G k₂ S :=
  hS.trans hk

/-- Any $k$-defective clique in a sparser graph `G₁ ≤ G₂` is also a $k$-defective clique in `G₂`. -/
theorem isKDefectiveClique_mono_graph {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ ≤ G₂) {k : ℕ} {S : Finset V}
    (hS : IsKDefectiveClique G₁ k S) : IsKDefectiveClique G₂ k S :=
  (missingEdgeCount_anti_graph h S).trans hS

/-- Deleting an edge `{u, v}` preserves $k$-defective clique status on any set not containing both
endpoints. -/
theorem isKDefectiveClique_deleteEdges_iff {k : ℕ} {S : Finset V} {u v : V}
    (h : ¬(u ∈ S ∧ v ∈ S)) :
    IsKDefectiveClique (G.deleteEdges {s(u, v)}) k S ↔ IsKDefectiveClique G k S := by
  unfold IsKDefectiveClique
  rw [missingEdgeCount_deleteEdges_of_not_both_mem G h]

/-- Every clique is a $k$-defective clique (`main.tex:230`). -/
theorem isKDefectiveClique_of_isClique {k : ℕ} {S : Finset V} (hC : G.IsClique (S : Set V)) :
    IsKDefectiveClique G k S := by
  unfold IsKDefectiveClique
  rw [missingEdgeCount_of_isClique G hC]
  exact Nat.zero_le k

/-- A $0$-defective clique is precisely a clique. -/
theorem isKDefectiveClique_zero_iff {S : Finset V} :
    IsKDefectiveClique G 0 S ↔ G.IsClique (S : Set V) := by
  constructor
  · intro h a ha b hb hne
    by_contra hnadj
    have hsub : ({a, b} : Finset V) ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha
      · exact (Finset.mem_singleton.mp hx) ▸ hb
    have h2 : missingEdgeCount G {a, b} = 1 := by
      rw [missingEdgeCount_insert G (by simpa using hne), missingEdgeCount_singleton]
      have hf : nonAdjIn G {b} a = {b} := by
        ext u
        simp only [nonAdjIn, Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
        rintro rfl
        exact hnadj
      rw [hf]
      simp
    have hle := (missingEdgeCount_le_of_subset G hsub).trans h
    omega
  · exact isKDefectiveClique_of_isClique G

/-- `S` is a $k$-plex in `G` if each vertex $v \in S$ is non-adjacent to at most $k - 1$ other
vertices in `S` (`main.tex:230`). -/
def IsKPlex (k : ℕ) (S : Finset V) : Prop :=
  ∀ v ∈ S, (nonAdjIn G (S.erase v) v).card ≤ k - 1

/-- Every $k$-defective clique is a $(k + 1)$-plex (`main.tex:230`). -/
theorem isKPlex_of_isKDefectiveClique {k : ℕ} {S : Finset V}
    (hS : IsKDefectiveClique G k S) : IsKPlex G (k + 1) S := by
  intro v hv
  have hins : insert v (S.erase v) = S := Finset.insert_erase hv
  have hcnt := missingEdgeCount_insert G (Finset.notMem_erase v S)
  rw [hins] at hcnt
  unfold IsKDefectiveClique at hS
  omega

/-- Maximum size $\omega_{G[U],k}(S)$ of a $k$-defective clique $T \subseteq U$ containing `S`. -/
def maxDefectiveCliqueSizeOn (k : ℕ) (U S : Finset V) : ℕ :=
  (U.powerset.filter fun T => S ⊆ T ∧ IsKDefectiveClique G k T).sup Finset.card

/-- Upper bound criterion for $\omega_{G[U],k}(S)$. -/
theorem maxDefectiveCliqueSizeOn_le_iff {k : ℕ} {U S : Finset V} {b : ℕ} :
    maxDefectiveCliqueSizeOn G k U S ≤ b ↔
      ∀ T ⊆ U, S ⊆ T → IsKDefectiveClique G k T → T.card ≤ b := by
  unfold maxDefectiveCliqueSizeOn
  rw [Finset.sup_le_iff]
  constructor
  · intro h T hTU hST hT
    exact h T (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTU, hST, hT⟩)
  · intro h T hT
    rcases Finset.mem_filter.mp hT with ⟨hTU, hST, hdef⟩
    exact h T (Finset.mem_powerset.mp hTU) hST hdef

/-- Every $k$-defective clique $T \subseteq U$ containing `S` has cardinality at most
$\omega_{G[U],k}(S)$. -/
theorem card_le_maxDefectiveCliqueSizeOn {k : ℕ} {U S T : Finset V}
    (hTU : T ⊆ U) (hST : S ⊆ T) (hT : IsKDefectiveClique G k T) :
    T.card ≤ maxDefectiveCliqueSizeOn G k U S :=
  (maxDefectiveCliqueSizeOn_le_iff G).mp le_rfl T hTU hST hT

/-- Whenever `S ⊆ U` is itself a $k$-defective clique, $\omega_{G[U],k}(S)$ is attained by some
$k$-defective clique $T \subseteq U$ containing `S`. -/
theorem exists_maxDefectiveCliqueOn {k : ℕ} {U S : Finset V}
    (hSU : S ⊆ U) (hS : IsKDefectiveClique G k S) :
    ∃ T ⊆ U, S ⊆ T ∧ IsKDefectiveClique G k T ∧
      T.card = maxDefectiveCliqueSizeOn G k U S := by
  let F := U.powerset.filter fun T => S ⊆ T ∧ IsKDefectiveClique G k T
  have hne : F.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSU, Subset.rfl, hS⟩⟩
  obtain ⟨T, hTF, hcard⟩ := Finset.exists_mem_eq_sup F hne Finset.card
  rcases Finset.mem_filter.mp hTF with ⟨hTU, hST, hT⟩
  exact ⟨T, Finset.mem_powerset.mp hTU, hST, hT, hcard.symm⟩

/-- $\omega_{G[U],k}(S)$ is always at most $|U|$. -/
theorem maxDefectiveCliqueSizeOn_le_card {k : ℕ} {U S : Finset V} :
    maxDefectiveCliqueSizeOn G k U S ≤ U.card :=
  (maxDefectiveCliqueSizeOn_le_iff G).mpr fun _ hTU _ _ => Finset.card_le_card hTU

/-- When `U = S` and `S` is a $k$-defective clique, $\omega_{G[S],k}(S) = |S|$. -/
theorem maxDefectiveCliqueSizeOn_self {k : ℕ} {S : Finset V}
    (hS : IsKDefectiveClique G k S) :
    maxDefectiveCliqueSizeOn G k S S = S.card := by
  apply le_antisymm
  · exact maxDefectiveCliqueSizeOn_le_card G
  · exact card_le_maxDefectiveCliqueSizeOn G Subset.rfl Subset.rfl hS

/-- Monotonicity of $\omega_{G[U],k}(S)$ in the ambient vertex set `U`. -/
@[gcongr]
theorem maxDefectiveCliqueSizeOn_mono_vertices {k : ℕ} {U₁ U₂ S : Finset V} (h : U₁ ⊆ U₂) :
    maxDefectiveCliqueSizeOn G k U₁ S ≤ maxDefectiveCliqueSizeOn G k U₂ S :=
  (maxDefectiveCliqueSizeOn_le_iff G).mpr fun _ hTU hST hT =>
    card_le_maxDefectiveCliqueSizeOn G (hTU.trans h) hST hT

/-- Monotonicity of $\omega_{G[U],k}(S)$ in the graph (`G₁ ≤ G₂`). -/
theorem maxDefectiveCliqueSizeOn_mono_graph {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ ≤ G₂) (k : ℕ) (U S : Finset V) :
    maxDefectiveCliqueSizeOn G₁ k U S ≤ maxDefectiveCliqueSizeOn G₂ k U S :=
  (maxDefectiveCliqueSizeOn_le_iff G₁).mpr fun _ hTU hST hT =>
    card_le_maxDefectiveCliqueSizeOn G₂ hTU hST (isKDefectiveClique_mono_graph h hT)

/-- Binary branching decomposition: every $k$-defective clique $T \subseteq U$ containing `S`
either contains `u` or avoids `u`. -/
theorem maxDefectiveCliqueSizeOn_split {k : ℕ} {U S : Finset V} {u : V} :
    maxDefectiveCliqueSizeOn G k U S =
      max (maxDefectiveCliqueSizeOn G k U (insert u S))
        (maxDefectiveCliqueSizeOn G k (U.erase u) S) := by
  apply le_antisymm
  · rw [maxDefectiveCliqueSizeOn_le_iff]
    intro T hTU hST hT
    by_cases hu : u ∈ T
    · exact le_max_of_le_left
        (card_le_maxDefectiveCliqueSizeOn G hTU (Finset.insert_subset hu hST) hT)
    · exact le_max_of_le_right
        (card_le_maxDefectiveCliqueSizeOn G (Finset.subset_erase.mpr ⟨hTU, hu⟩) hST hT)
  · apply max_le
    · rw [maxDefectiveCliqueSizeOn_le_iff]
      intro T hTU hST hT
      exact card_le_maxDefectiveCliqueSizeOn G hTU
        ((Finset.subset_insert u S).trans hST) hT
    · exact maxDefectiveCliqueSizeOn_mono_vertices G (Finset.erase_subset u U)

/-- Generic vertex-removal soundness lemma: removing `v` from `U` preserves
$\max(LB, \omega_{G[U],k}(S))$ whenever $\omega_{G[U],k}(S \cup \{v\}) \le LB$. -/
theorem max_omega_erase_vertex_eq {k : ℕ} {U S : Finset V} {v : V} {LB : ℕ}
    (hub : maxDefectiveCliqueSizeOn G k U (insert v S) ≤ LB) :
    max LB (maxDefectiveCliqueSizeOn G k (U.erase v) S) =
      max LB (maxDefectiveCliqueSizeOn G k U S) := by
  conv_rhs => rw [maxDefectiveCliqueSizeOn_split G (u := v)]
  omega

/-- Generic edge-removal soundness lemma: removing edge `{u, v}` preserves
$\max(LB, \omega_{G[U],k}(S))$ whenever $\omega_{G[U],k}(S \cup \{u, v\}) \le LB$. -/
theorem max_omega_deleteEdge_eq {k : ℕ} {U S : Finset V} {u v : V} {LB : ℕ}
    (hub : maxDefectiveCliqueSizeOn G k U (insert u (insert v S)) ≤ LB) :
    max LB (maxDefectiveCliqueSizeOn (G.deleteEdges {s(u, v)}) k U S) =
      max LB (maxDefectiveCliqueSizeOn G k U S) := by
  apply le_antisymm
  · exact max_le_max_left LB
      (maxDefectiveCliqueSizeOn_mono_graph (G.deleteEdges_le {s(u, v)}) k U S)
  · apply max_le (le_max_left _ _)
    rw [maxDefectiveCliqueSizeOn_le_iff]
    intro T hTU hST hT
    by_cases huv : u ∈ T ∧ v ∈ T
    · have hsub : insert u (insert v S) ⊆ T :=
        Finset.insert_subset huv.1 (Finset.insert_subset huv.2 hST)
      have hle : T.card ≤ LB :=
        (card_le_maxDefectiveCliqueSizeOn G hTU hsub hT).trans hub
      exact le_max_of_le_left hle
    · have hT' : IsKDefectiveClique (G.deleteEdges {s(u, v)}) k T :=
        (isKDefectiveClique_deleteEdges_iff G huv).mpr hT
      exact le_max_of_le_right
        (card_le_maxDefectiveCliqueSizeOn (G.deleteEdges {s(u, v)}) hTU hST hT')

end GraphCounts

section Density

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The edge density $2|E| / (|V|(|V| - 1))$ of a finite graph `G` (`main.tex:296`). -/
noncomputable def graphDensity : ℝ :=
  (2 * (G.edgeFinset.card : ℝ)) / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))

/-- The edge density of a graph with at least two vertices lies in `[0, 1]`. -/
theorem graphDensity_mem_Icc (hV : 2 ≤ Fintype.card V) :
    0 ≤ graphDensity G ∧ graphDensity G ≤ 1 := by
  unfold graphDensity
  have hV2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
  have hden : 0 < (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by nlinarith
  constructor
  · positivity
  · rw [div_le_one hden]
    have hle : G.edgeFinset.card ≤ (Fintype.card V).choose 2 :=
      G.card_edgeFinset_le_card_choose_two
    have hch : 2 * (Fintype.card V).choose 2 = Fintype.card V * (Fintype.card V - 1) :=
      Nat.choose_two_right (Fintype.card V) ▸
        Nat.mul_div_cancel' (Nat.even_mul_pred_self (Fintype.card V)).two_dvd
    have hle2 : 2 * G.edgeFinset.card ≤ Fintype.card V * (Fintype.card V - 1) := by omega
    have hleR : (2 * (G.edgeFinset.card : ℝ)) ≤
        ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) := by exact_mod_cast hle2
    have hcast : ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) =
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
    linarith

end Density

section FiniteGraphDefs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The closed neighborhood $N_G[v] = N_G(v) \cup \{v\}$ (`main.tex:302`). -/
def closedNeighborFinset (v : V) : Finset V :=
  insert v (G.neighborFinset v)

/-- The common neighborhood $N_G(u, v) = N_G(u) \cap N_G(v)$ (`main.tex:302`). -/
def commonNeighborFinset (u v : V) : Finset V :=
  G.neighborFinset u ∩ G.neighborFinset v

/-- The closed common neighborhood $N_G[u, v] = N_G(u, v) \cup \{u, v\}$ (`main.tex:302`). -/
def closedCommonNeighborFinset (u v : V) : Finset V :=
  insert u (insert v (commonNeighborFinset G u v))

/-- The size $\omega_{G,k}(S)$ of a maximum $k$-defective clique in `G` containing `S`
(`main.tex:308`). -/
def maxDefectiveCliqueSizeContaining (k : ℕ) (S : Finset V) : ℕ :=
  maxDefectiveCliqueSizeOn G k Finset.univ S

/-- The size $\omega_{G,k}(\emptyset)$ of a maximum $k$-defective clique in `G`
(`main.tex:308`). -/
def maxDefectiveCliqueSize (k : ℕ) : ℕ :=
  maxDefectiveCliqueSizeContaining G k ∅

/-- `maxDefectiveCliqueSizeContaining` equals `maxDefectiveCliqueSizeOn` on `Finset.univ`. -/
theorem maxDefectiveCliqueSizeContaining_eq_on (k : ℕ) (S : Finset V) :
    maxDefectiveCliqueSizeContaining G k S = maxDefectiveCliqueSizeOn G k Finset.univ S := by
  rfl

/-- `maxDefectiveCliqueSize` equals `maxDefectiveCliqueSizeOn` on `Finset.univ` and `∅`. -/
theorem maxDefectiveCliqueSize_eq_on (k : ℕ) :
    maxDefectiveCliqueSize G k = maxDefectiveCliqueSizeOn G k Finset.univ ∅ := by
  rfl

/-- Upper bound criterion for $\omega_{G,k}(S)$. -/
theorem maxDefectiveCliqueSizeContaining_le_iff {k : ℕ} {S : Finset V} {b : ℕ} :
    maxDefectiveCliqueSizeContaining G k S ≤ b ↔
      ∀ T : Finset V, S ⊆ T → IsKDefectiveClique G k T → T.card ≤ b := by
  rw [maxDefectiveCliqueSizeContaining_eq_on, maxDefectiveCliqueSizeOn_le_iff]
  simp

/-- Every $k$-defective clique containing `S` has size at most $\omega_{G,k}(S)$. -/
theorem card_le_maxDefectiveCliqueSizeContaining {k : ℕ} {S T : Finset V}
    (hST : S ⊆ T) (hT : IsKDefectiveClique G k T) :
    T.card ≤ maxDefectiveCliqueSizeContaining G k S :=
  card_le_maxDefectiveCliqueSizeOn G (Finset.subset_univ T) hST hT

/-- Upper bound criterion for $\omega_{G,k}(\emptyset)$. -/
theorem maxDefectiveCliqueSize_le_iff {k : ℕ} {b : ℕ} :
    maxDefectiveCliqueSize G k ≤ b ↔
      ∀ T : Finset V, IsKDefectiveClique G k T → T.card ≤ b := by
  rw [maxDefectiveCliqueSize, maxDefectiveCliqueSizeContaining_le_iff]
  simp

/-- Every $k$-defective clique has size at most $\omega_{G,k}(\emptyset)$. -/
theorem card_le_maxDefectiveCliqueSize {k : ℕ} {T : Finset V}
    (hT : IsKDefectiveClique G k T) :
    T.card ≤ maxDefectiveCliqueSize G k :=
  card_le_maxDefectiveCliqueSizeContaining G (Finset.empty_subset T) hT

/-- There exists a $k$-defective clique attaining $\omega_{G,k}(\emptyset)$. -/
theorem exists_maxDefectiveClique (k : ℕ) :
    ∃ T : Finset V, IsKDefectiveClique G k T ∧ T.card = maxDefectiveCliqueSize G k := by
  obtain ⟨T, -, -, hT, hcard⟩ :=
    exists_maxDefectiveCliqueOn G (Finset.empty_subset Finset.univ) (isKDefectiveClique_empty G k)
  exact ⟨T, hT, hcard⟩

/-- `nonAdjIn G S v` coincides with `S \ G.neighborFinset v`. -/
theorem nonAdjIn_eq_sdiff_neighborFinset (S : Finset V) (v : V) :
    nonAdjIn G S v = S \ G.neighborFinset v := by
  ext u
  simp [nonAdjIn, SimpleGraph.mem_neighborFinset]

/-- The number of non-neighbors of `v` in `S` plus the number of neighbors of `v` in `S` equals
`|S|`. -/
theorem card_nonAdjIn_add_card_inter_neighborFinset (S : Finset V) (v : V) :
    (nonAdjIn G S v).card + (G.neighborFinset v ∩ S).card = S.card := by
  rw [nonAdjIn_eq_sdiff_neighborFinset, Finset.inter_comm]
  exact Finset.card_sdiff_add_card_inter S (G.neighborFinset v)

/-- Membership in `closedNeighborFinset`. -/
theorem mem_closedNeighborFinset {v w : V} :
    w ∈ closedNeighborFinset G v ↔ w = v ∨ G.Adj v w := by
  simp [closedNeighborFinset, SimpleGraph.mem_neighborFinset]

/-- Membership in `commonNeighborFinset`. -/
theorem mem_commonNeighborFinset {u v w : V} :
    w ∈ commonNeighborFinset G u v ↔ G.Adj u w ∧ G.Adj v w := by
  simp [commonNeighborFinset, SimpleGraph.mem_neighborFinset]

/-- Membership in `closedCommonNeighborFinset`. -/
theorem mem_closedCommonNeighborFinset {u v w : V} :
    w ∈ closedCommonNeighborFinset G u v ↔ w = u ∨ w = v ∨ (G.Adj u w ∧ G.Adj v w) := by
  simp [closedCommonNeighborFinset, mem_commonNeighborFinset]

end FiniteGraphDefs

end Papers.arxiv_2308_07235

end
