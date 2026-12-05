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

public import Papers.arxiv_2308_07235.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# KDBB Upper Bounds and Reduction Rules (Rules 1 and 2)

This module formalizes Section 2.2 (`main.tex:313-338`) of `arXiv:2308.07235`, revisiting the
upper bounds and reduction rules of KDBB used in the preprocessing stage of KD-Club.

## Main definitions

* `kdbbRemVertex`, `kdbbResVertex`, `kdbbUBVertex`: $rem_{G,k}(S, v)$, $res_{G,k}(S, v)$, and
  $UB_{G,k}(S, v)$ (`main.tex:315`).
* `kdbbRemEdge`, `kdbbResEdge`, `kdbbUBEdge`: $rem_{G,k}(S, u, v)$, $res_{G,k}(S, u, v)$, and
  $UB_{G,k}(S, u, v)$ (`main.tex:324`).

## Main results

* `card_le_kdbbUBVertex`, `maxDefectiveCliqueSizeOn_le_kdbbUBVertex`: soundness of the vertex
  upper bound $UB_{G,k}(S, v)$.
* `card_le_kdbbUBEdge`, `maxDefectiveCliqueSizeOn_le_kdbbUBEdge`: soundness of the edge upper
  bound $UB_{G,k}(S, u, v)$.
* `rule1_preserves_max`, `rule1_preserves_max_univ`: soundness of **Rule 1** (`main.tex:335`).
* `rule2_preserves_max`, `rule2_preserves_max_univ`: soundness of **Rule 2** (`main.tex:337`).
-/

public section

namespace Papers.arxiv_2308_07235

open Finset SimpleGraph

section KDBBBounds

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Remaining allowed missing edges $rem_{G,k}(S, v) = k - |E(\overline{G}[S \cup \{v\}])|$
(`main.tex:315`). -/
def kdbbRemVertex (k : ℕ) (S : Finset V) (v : V) : ℕ :=
  k - missingEdgeCount G (insert v S)

/-- Maximum extra non-neighbors of `v` in `C` allowed by KDBB:
$res_{G,k}(S, v) = \min\{rem_{G,k}(S, v), |C \setminus N_{G[C \cup \{v\}]}[v]|\}$
(`main.tex:315`). -/
def kdbbResVertex (k : ℕ) (S C : Finset V) (v : V) : ℕ :=
  min (kdbbRemVertex G k S v) (nonAdjIn G (C.erase v) v).card

/-- KDBB vertex upper bound:
$UB_{G,k}(S, v) = |S \cup \{v\}| + |N_{G[C]}(v)| + res_{G,k}(S, v)$ (`main.tex:315`). -/
def kdbbUBVertex (k : ℕ) (S C : Finset V) (v : V) : ℕ :=
  (insert v S).card + (C.filter fun w => G.Adj v w).card + kdbbResVertex G k S C v

/-- Remaining allowed missing edges
$rem_{G,k}(S, u, v) = k - |E(\overline{G}[S \cup \{u, v\}])|$ (`main.tex:324`). -/
def kdbbRemEdge (k : ℕ) (S : Finset V) (u v : V) : ℕ :=
  k - missingEdgeCount G (insert u (insert v S))

/-- Maximum extra vertices in `C` non-adjacent to `u` or `v` allowed by KDBB:
$res_{G,k}(S, u, v) = \min\{rem_{G,k}(S, u, v), |C \setminus N_{G[C \cup \{u, v\}]}[u, v]|\}$
(`main.tex:324`). -/
def kdbbResEdge (k : ℕ) (S C : Finset V) (u v : V) : ℕ :=
  min (kdbbRemEdge G k S u v)
    (((C.erase u).erase v).filter fun w => ¬(G.Adj u w ∧ G.Adj v w)).card

/-- KDBB edge upper bound:
$UB_{G,k}(S, u, v) = |S \cup \{u, v\}| + |N_{G[C]}(u, v)| + res_{G,k}(S, u, v)$
(`main.tex:324`). -/
def kdbbUBEdge (k : ℕ) (S C : Finset V) (u v : V) : ℕ :=
  (insert u (insert v S)).card + (C.filter fun w => G.Adj u w ∧ G.Adj v w).card +
    kdbbResEdge G k S C u v

/-- Explicit expansion of `kdbbUBVertex`. -/
theorem kdbbUBVertex_eq (k : ℕ) (S C : Finset V) (v : V) :
    kdbbUBVertex G k S C v =
      (insert v S).card + (C.filter fun w => G.Adj v w).card +
        min (k - missingEdgeCount G (insert v S)) (nonAdjIn G (C.erase v) v).card := by
  rfl

/-- Explicit expansion of `kdbbUBEdge`. -/
theorem kdbbUBEdge_eq (k : ℕ) (S C : Finset V) (u v : V) :
    kdbbUBEdge G k S C u v =
      (insert u (insert v S)).card + (C.filter fun w => G.Adj u w ∧ G.Adj v w).card +
        min (k - missingEdgeCount G (insert u (insert v S)))
          (((C.erase u).erase v).filter fun w => ¬(G.Adj u w ∧ G.Adj v w)).card := by
  rfl

/-- Soundness of the KDBB vertex upper bound $UB_{G,k}(S, v)$ (`main.tex:315`): every
$k$-defective clique $T$ with $S \cup \{v\} \subseteq T \subseteq S \cup \{v\} \cup C$ satisfies
$|T| \le UB_{G,k}(S, v)$. -/
theorem card_le_kdbbUBVertex {k : ℕ} {S C T : Finset V} {v : V}
    (hSvT : insert v S ⊆ T) (hTsub : T ⊆ insert v S ∪ C) (hT : IsKDefectiveClique G k T) :
    T.card ≤ kdbbUBVertex G k S C v := by
  let S' := insert v S
  let A := T \ S'
  have hdisj : Disjoint S' A := Finset.disjoint_sdiff
  have hunion : S' ∪ A = T := Finset.union_sdiff_of_subset hSvT
  have hAC : A ⊆ C := by
    intro w hw
    rcases Finset.mem_sdiff.mp hw with ⟨hwT, hwS'⟩
    exact (Finset.mem_union.mp (hTsub hwT)).resolve_left hwS'
  have hAne : ∀ w ∈ A, w ≠ v := by
    intro w hw heq
    exact (Finset.mem_sdiff.mp hw).2 (heq ▸ Finset.mem_insert_self v S)
  let A₁ := A.filter fun w => G.Adj v w
  let A₂ := A.filter fun w => ¬G.Adj v w
  have hAcard : A.card = A₁.card + A₂.card :=
    (Finset.card_filter_add_card_filter_not (s := A) (p := fun w => G.Adj v w)).symm
  have hA₁le : A₁.card ≤ (C.filter fun w => G.Adj v w).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ hAC)
  have hA₂sub : A₂ ⊆ nonAdjIn G (C.erase v) v := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwA, hnadj⟩
    rw [mem_nonAdjIn]
    exact ⟨Finset.mem_erase.mpr ⟨hAne w hwA, hAC hwA⟩, hnadj⟩
  have hA₂le_cand : A₂.card ≤ (nonAdjIn G (C.erase v) v).card := Finset.card_le_card hA₂sub
  have hsum_ge : A₂.card ≤ ∑ w ∈ A, (nonAdjIn G S' w).card := by
    calc A₂.card = ∑ _w ∈ A₂, 1 := by simp
      _ ≤ ∑ w ∈ A₂, (nonAdjIn G S' w).card := by
        apply Finset.sum_le_sum
        intro w hw
        have hnadj : ¬G.Adj v w := (Finset.mem_filter.mp hw).2
        have hv_mem : v ∈ nonAdjIn G S' w := by
          rw [mem_nonAdjIn]
          exact ⟨Finset.mem_insert_self v S, fun h => hnadj h.symm⟩
        exact Finset.card_pos.mpr ⟨v, hv_mem⟩
      _ ≤ ∑ w ∈ A, (nonAdjIn G S' w).card :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ A)
  have hmiss := missingEdgeCount_union G hdisj
  rw [hunion] at hmiss
  have hTmiss : missingEdgeCount G T ≤ k := (isKDefectiveClique_iff G k T).mp hT
  have hA₂le_rem : A₂.card ≤ kdbbRemVertex G k S v := by
    unfold kdbbRemVertex
    change missingEdgeCount G T = missingEdgeCount G (insert v S) + _ + _ at hmiss
    omega
  have hTcard : T.card = (insert v S).card + A.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hA₂le_res : A₂.card ≤ kdbbResVertex G k S C v := le_min hA₂le_rem hA₂le_cand
  unfold kdbbUBVertex
  omega

/-- $UB_{G,k}(S, v)$ upper-bounds $\omega_{G[U],k}(S \cup \{v\})$ with candidate set
$C = U \setminus (S \cup \{v\})$. -/
theorem maxDefectiveCliqueSizeOn_le_kdbbUBVertex {k : ℕ} {U S : Finset V} {v : V} :
    maxDefectiveCliqueSizeOn G k U (insert v S) ≤ kdbbUBVertex G k S (U \ insert v S) v := by
  rw [maxDefectiveCliqueSizeOn_le_iff]
  intro T hTU hSvT hT
  refine card_le_kdbbUBVertex G hSvT ?_ hT
  intro w hw
  by_cases h : w ∈ insert v S
  · exact Finset.mem_union_left _ h
  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hTU hw, h⟩)

/-- **Rule 1 soundness** (`main.tex:335`): if $UB_{G,k}(\emptyset, v) \le LB$ on `U`, then
removing `v` from `U` preserves $\max(LB, \omega_{G[U],k}(\emptyset))$. -/
theorem rule1_preserves_max {k : ℕ} {U : Finset V} {v : V} {LB : ℕ}
    (hrule : kdbbUBVertex G k ∅ (U.erase v) v ≤ LB) :
    max LB (maxDefectiveCliqueSizeOn G k (U.erase v) ∅) =
      max LB (maxDefectiveCliqueSizeOn G k U ∅) := by
  apply max_omega_erase_vertex_eq G
  have hsd : U \ insert v ∅ = U.erase v := by
    ext w
    simp [and_comm]
  exact (hsd ▸ maxDefectiveCliqueSizeOn_le_kdbbUBVertex G (U := U) (S := ∅) (v := v)).trans hrule

/-- Soundness of the KDBB edge upper bound $UB_{G,k}(S, u, v)$ (`main.tex:324`): every
$k$-defective clique $T$ with $S \cup \{u, v\} \subseteq T \subseteq S \cup \{u, v\} \cup C$
satisfies $|T| \le UB_{G,k}(S, u, v)$. -/
theorem card_le_kdbbUBEdge {k : ℕ} {S C T : Finset V} {u v : V}
    (hSuvT : insert u (insert v S) ⊆ T) (hTsub : T ⊆ insert u (insert v S) ∪ C)
    (hT : IsKDefectiveClique G k T) :
    T.card ≤ kdbbUBEdge G k S C u v := by
  let S' := insert u (insert v S)
  let A := T \ S'
  have hdisj : Disjoint S' A := Finset.disjoint_sdiff
  have hunion : S' ∪ A = T := Finset.union_sdiff_of_subset hSuvT
  have hAC : A ⊆ C := by
    intro w hw
    rcases Finset.mem_sdiff.mp hw with ⟨hwT, hwS'⟩
    exact (Finset.mem_union.mp (hTsub hwT)).resolve_left hwS'
  have hAne_u : ∀ w ∈ A, w ≠ u := by
    intro w hw heq
    exact (Finset.mem_sdiff.mp hw).2 (heq ▸ Finset.mem_insert_self u _)
  have hAne_v : ∀ w ∈ A, w ≠ v := by
    intro w hw heq
    exact (Finset.mem_sdiff.mp hw).2
      (heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self v S))
  let A₁ := A.filter fun w => G.Adj u w ∧ G.Adj v w
  let A₂ := A.filter fun w => ¬(G.Adj u w ∧ G.Adj v w)
  have hAcard : A.card = A₁.card + A₂.card :=
    (Finset.card_filter_add_card_filter_not (s := A)
      (p := fun w => G.Adj u w ∧ G.Adj v w)).symm
  have hA₁le : A₁.card ≤ (C.filter fun w => G.Adj u w ∧ G.Adj v w).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ hAC)
  have hA₂sub : A₂ ⊆ ((C.erase u).erase v).filter fun w => ¬(G.Adj u w ∧ G.Adj v w) := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwA, hnadj⟩
    refine Finset.mem_filter.mpr ⟨?_, hnadj⟩
    exact Finset.mem_erase.mpr ⟨hAne_v w hwA, Finset.mem_erase.mpr ⟨hAne_u w hwA, hAC hwA⟩⟩
  have hA₂le_cand : A₂.card ≤
      (((C.erase u).erase v).filter fun w => ¬(G.Adj u w ∧ G.Adj v w)).card :=
    Finset.card_le_card hA₂sub
  have hsum_ge : A₂.card ≤ ∑ w ∈ A, (nonAdjIn G S' w).card := by
    calc A₂.card = ∑ _w ∈ A₂, 1 := by simp
      _ ≤ ∑ w ∈ A₂, (nonAdjIn G S' w).card := by
        apply Finset.sum_le_sum
        intro w hw
        have hnadj : ¬(G.Adj u w ∧ G.Adj v w) := (Finset.mem_filter.mp hw).2
        by_cases huw : G.Adj u w
        · have hvw : ¬G.Adj v w := fun h => hnadj ⟨huw, h⟩
          have hv_mem : v ∈ nonAdjIn G S' w := by
            rw [mem_nonAdjIn]
            exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self v S),
              fun h => hvw h.symm⟩
          exact Finset.card_pos.mpr ⟨v, hv_mem⟩
        · have hu_mem : u ∈ nonAdjIn G S' w := by
            rw [mem_nonAdjIn]
            exact ⟨Finset.mem_insert_self u _, fun h => huw h.symm⟩
          exact Finset.card_pos.mpr ⟨u, hu_mem⟩
      _ ≤ ∑ w ∈ A, (nonAdjIn G S' w).card :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ A)
  have hmiss := missingEdgeCount_union G hdisj
  rw [hunion] at hmiss
  have hTmiss : missingEdgeCount G T ≤ k := (isKDefectiveClique_iff G k T).mp hT
  have hA₂le_rem : A₂.card ≤ kdbbRemEdge G k S u v := by
    unfold kdbbRemEdge
    change missingEdgeCount G T = missingEdgeCount G (insert u (insert v S)) + _ + _ at hmiss
    omega
  have hTcard : T.card = (insert u (insert v S)).card + A.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hA₂le_res : A₂.card ≤ kdbbResEdge G k S C u v := le_min hA₂le_rem hA₂le_cand
  unfold kdbbUBEdge
  omega

/-- $UB_{G,k}(S, u, v)$ upper-bounds $\omega_{G[U],k}(S \cup \{u, v\})$ with candidate set
$C = U \setminus (S \cup \{u, v\})$. -/
theorem maxDefectiveCliqueSizeOn_le_kdbbUBEdge {k : ℕ} {U S : Finset V} {u v : V} :
    maxDefectiveCliqueSizeOn G k U (insert u (insert v S)) ≤
      kdbbUBEdge G k S (U \ insert u (insert v S)) u v := by
  rw [maxDefectiveCliqueSizeOn_le_iff]
  intro T hTU hSuvT hT
  refine card_le_kdbbUBEdge G hSuvT ?_ hT
  intro w hw
  by_cases h : w ∈ insert u (insert v S)
  · exact Finset.mem_union_left _ h
  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hTU hw, h⟩)

/-- **Rule 2 soundness** (`main.tex:337`): if $UB_{G,k}(\emptyset, u, v) \le LB$ on `U`, then
removing edge `{u, v}` preserves $\max(LB, \omega_{G[U],k}(\emptyset))$. -/
theorem rule2_preserves_max {k : ℕ} {U : Finset V} {u v : V} {LB : ℕ}
    (hrule : kdbbUBEdge G k ∅ ((U.erase u).erase v) u v ≤ LB) :
    max LB (maxDefectiveCliqueSizeOn (G.deleteEdges {s(u, v)}) k U ∅) =
      max LB (maxDefectiveCliqueSizeOn G k U ∅) := by
  apply max_omega_deleteEdge_eq G
  have hsd : U \ insert u (insert v ∅) = (U.erase u).erase v := by
    ext w
    simp [Finset.mem_sdiff, Finset.mem_erase]
    tauto
  exact (hsd ▸ maxDefectiveCliqueSizeOn_le_kdbbUBEdge G (U := U) (S := ∅) (u := u) (v := v)).trans
    hrule

end KDBBBounds

section FiniteKDBB

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- On a finite graph, the neighbor filter `C.filter (G.Adj v ·)` equals `C ∩ N_G(v)`. -/
theorem filter_adj_eq_inter_neighborFinset (C : Finset V) (v : V) :
    (C.filter fun w => G.Adj v w) = C ∩ G.neighborFinset v := by
  ext w
  simp [SimpleGraph.mem_neighborFinset]

/-- On a finite graph, `nonAdjIn G (C.erase v) v` equals `C \ N_G[v]`. -/
theorem nonAdjIn_erase_eq_sdiff_closedNeighborFinset (C : Finset V) (v : V) :
    nonAdjIn G (C.erase v) v = C \ closedNeighborFinset G v := by
  ext w
  simp only [mem_nonAdjIn, Finset.mem_erase, Finset.mem_sdiff, mem_closedNeighborFinset, not_or]
  tauto

/-- On a finite graph, the common-neighbor filter equals `C ∩ N_G(u, v)`. -/
theorem filter_commonAdj_eq_inter_commonNeighborFinset (C : Finset V) (u v : V) :
    (C.filter fun w => G.Adj u w ∧ G.Adj v w) = C ∩ commonNeighborFinset G u v := by
  ext w
  simp [mem_commonNeighborFinset]

/-- On a finite graph, the non-common-neighbor filter equals `C \ N_G[u, v]`. -/
theorem filter_not_commonAdj_eq_sdiff_closedCommonNeighborFinset (C : Finset V) (u v : V) :
    (((C.erase u).erase v).filter fun w => ¬(G.Adj u w ∧ G.Adj v w)) =
      C \ closedCommonNeighborFinset G u v := by
  ext w
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_sdiff,
    mem_closedCommonNeighborFinset, not_or]
  tauto

/-- **Rule 1 on the full graph** (`main.tex:335`). -/
theorem rule1_preserves_max_univ {k : ℕ} {v : V} {LB : ℕ}
    (hrule : kdbbUBVertex G k ∅ (Finset.univ.erase v) v ≤ LB) :
    max LB (maxDefectiveCliqueSizeOn G k (Finset.univ.erase v) ∅) =
      max LB (maxDefectiveCliqueSize G k) := by
  rw [maxDefectiveCliqueSize_eq_on]
  exact rule1_preserves_max G hrule

/-- **Rule 2 on the full graph** (`main.tex:337`). -/
theorem rule2_preserves_max_univ {k : ℕ} {u v : V} {LB : ℕ}
    (hrule : kdbbUBEdge G k ∅ ((Finset.univ.erase u).erase v) u v ≤ LB) :
    max LB (maxDefectiveCliqueSize (G.deleteEdges {s(u, v)}) k) =
      max LB (maxDefectiveCliqueSize G k) := by
  rw [maxDefectiveCliqueSize_eq_on, maxDefectiveCliqueSize_eq_on]
  exact rule2_preserves_max G hrule

end FiniteKDBB

end Papers.arxiv_2308_07235

end
