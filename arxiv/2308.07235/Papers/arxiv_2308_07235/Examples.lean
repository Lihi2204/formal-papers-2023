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

public import Papers.arxiv_2308_07235.ClubBound
public import Papers.arxiv_2308_07235.ColorBound
public import Papers.arxiv_2308_07235.Defs
public import Papers.arxiv_2308_07235.KDBB
public import Papers.arxiv_2308_07235.KDClub

/-!
# Illustrative Example (Section 3.3), Formalization-Note Witness, and Non-Vacuity Witnesses

This module formalizes Section 3.3 (`main.tex:437-445`) of `arXiv:2308.07235` together with
concrete non-degenerate witnesses verifying:

1. **Section 3.3 Illustrative Example (`main.tex:438-445`)**: a concrete 7-vertex graph
   `exampleGraph` on `Fin 7` with $S = \{v_0\}$, $C = \{v_1, \dots, v_6\}$, $k = 1$, $LB = 6$,
   where KDBB gives $UB_{G,1}(\emptyset, v_0) = 7 > 6$ (cannot prune), while both the declarative
   Eq. (1) bound `clubFromOrd` and Algorithm 1 (`colorBound`) give $CLUB_{G,1}(\{v_0\}) = 5 < 6$
   (prunes $v_0$), demonstrating strict improvement of CLUB over KDBB.
2. **Lemma 1 Tightness Witness**: on $C_0 = \{v_1, \dots, v_5\}$ with $r_0 = 3$ independent sets
   $I_{0,1} = \{v_1, v_4\}$, $I_{0,2} = \{v_2\}$, $I_{0,3} = \{v_3, v_5\}$,
   $\mathcal{N}(3, 5) = 2 = |E(\overline{G}[C_0])|$.
3. **End-to-End `KD-Club` Execution Witnesses**: `kdClub exampleGraph 1 = 5` and
   `kdClub exampleGraph 2 = 6`, matching $\omega_{G,1}(\emptyset)$ and $\omega_{G,2}(\emptyset)$.
4. **Algorithm 5 Empty-Candidate Branch Witness (`main.tex:634-639`)**: explicit finite graph
   instance demonstrating that without the `V \ S = ∅` base case (commented out at
   `main.tex:634`), the `if ub > LB` branch of Algorithm 5 can be entered with empty candidate
   set `C = V \ S = ∅`, whereas our restored `bnb` returns `|S| = 2`.
-/

public section

namespace Papers.arxiv_2308_07235

open Finset SimpleGraph

section Section33Example

/-- Concrete 7-vertex graph realizing the Section 3.3 illustration (`main.tex:438-445`):
- `0` ($v_0$) is adjacent to `1, 2, 3, 4, 5` ($C_0$) and non-adjacent to `6` ($C_1$).
- On $C_0 = \{1, 2, 3, 4, 5\}$, the induced subgraph is the complete tripartite graph with
  independent sets $I_{0,1} = \{1, 4\}$, $I_{0,2} = \{2\}$, $I_{0,3} = \{3, 5\}$
  (so the only missing edges inside $C_0$ are $\{1, 4\}$ and $\{3, 5\}$).
- Vertex `6` ($v_6$) is isolated from `0, ..., 5`. -/
def exampleAdj (u v : Fin 7) : Prop :=
  u ≠ v ∧ u.val ≠ 6 ∧ v.val ≠ 6 ∧
    ¬((u.val = 1 ∧ v.val = 4) ∨ (u.val = 4 ∧ v.val = 1)) ∧
    ¬((u.val = 3 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 3))

/-- Computable decidability of `exampleAdj`. -/
instance instDecidableRelExampleAdj : DecidableRel exampleAdj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ u.val ≠ 6 ∧ v.val ≠ 6 ∧
    ¬((u.val = 1 ∧ v.val = 4) ∨ (u.val = 4 ∧ v.val = 1)) ∧
    ¬((u.val = 3 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 3))))

/-- The Section 3.3 illustrative graph (`main.tex:438-445`) as a Mathlib `SimpleGraph (Fin 7)`. -/
def exampleGraph : SimpleGraph (Fin 7) where
  Adj := exampleAdj
  symm := ⟨fun _ _ ⟨hne, hu, hv, h14, h35⟩ =>
    ⟨hne.symm, hv, hu,
      fun h => h14 (h.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩)),
      fun h => h35 (h.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩))⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Adjacency characterization of `exampleGraph`. -/
theorem exampleGraph_adj (u v : Fin 7) : exampleGraph.Adj u v ↔ exampleAdj u v := by
  rfl

/-- Computable adjacency decidability for `exampleGraph`. -/
instance instDecidableRelExampleGraph : DecidableRel exampleGraph.Adj := fun u v =>
  decidable_of_iff (exampleAdj u v) (exampleGraph_adj u v).symm

/-- Candidate set $C = \{v_1, v_2, v_3, v_4, v_5, v_6\}$ of `exampleGraph` for $S = \{v_0\}$. -/
def exampleCand : Finset (Fin 7) :=
  {1, 2, 3, 4, 5, 6}

/-- Subset $C_0 = \{v_1, v_2, v_3, v_4, v_5\}$ (`main.tex:438`). -/
def exampleC0 : Finset (Fin 7) :=
  {1, 2, 3, 4, 5}

/-- Subset $C_1 = \{v_6\}$ (`main.tex:438`). -/
def exampleC1 : Finset (Fin 7) :=
  {6}

/-- Explicit `Sub` assignment from `main.tex:444`:
$P_0 = I'_{0,1} = \{v_1, v_2, v_3\}$ (`Sub = 0`),
$P_1 = I'_{0,2} \cup I'_{1,1} = \{v_4, v_5, v_6\}$ (`Sub = 1`). -/
def exampleSub (v : Fin 7) : ℕ :=
  if v.val ≤ 3 then 0 else 1

/-- Sorted candidate list $ord(C) = [v_1, v_2, v_3, v_4, v_5, v_6]$. -/
def exampleOrd : List (Fin 7) :=
  [1, 2, 3, 4, 5, 6]

/-- The candidate set `exampleCand` equals `Finset.univ.erase 0`. -/
theorem exampleCand_eq_erase : exampleCand = Finset.univ.erase (0 : Fin 7) := by
  unfold exampleCand
  decide

/-- $C_0 = \{v_1, v_2, v_3, v_4, v_5\}$ in `exampleGraph` (`main.tex:438`). -/
theorem example_nonAdjPartition_zero :
    nonAdjPartition exampleGraph {0} exampleCand 0 = exampleC0 := by
  ext v
  rw [mem_nonAdjPartition]
  have hcard : ∀ w : Fin 7, (nonAdjIn exampleGraph {0} w).card =
      if exampleAdj w 0 then 0 else 1 := by
    intro w
    by_cases h : exampleAdj w 0
    · have hf : nonAdjIn exampleGraph {0} w = ∅ := by
        ext x
        simp only [mem_nonAdjIn, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and,
          not_not]
        rintro rfl
        exact h
      rw [hf, Finset.card_empty, ite_eq_left_iff.mpr (fun hn => absurd h hn)]
    · have hf : nonAdjIn exampleGraph {0} w = {0} := by
        ext x
        simp only [mem_nonAdjIn, Finset.mem_singleton, and_iff_left_iff_imp]
        rintro rfl
        exact h
      rw [hf, Finset.card_singleton, ite_eq_right_iff.mpr (fun hp => absurd hp h)]
  rw [hcard v]
  unfold exampleCand exampleC0 exampleAdj
  revert v
  decide

/-- $C_1 = \{v_6\}$ in `exampleGraph` (`main.tex:438`). -/
theorem example_nonAdjPartition_one :
    nonAdjPartition exampleGraph {0} exampleCand 1 = exampleC1 := by
  ext v
  rw [mem_nonAdjPartition]
  have hcard : ∀ w : Fin 7, (nonAdjIn exampleGraph {0} w).card =
      if exampleAdj w 0 then 0 else 1 := by
    intro w
    by_cases h : exampleAdj w 0
    · have hf : nonAdjIn exampleGraph {0} w = ∅ := by
        ext x
        simp only [mem_nonAdjIn, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and,
          not_not]
        rintro rfl
        exact h
      rw [hf, Finset.card_empty, ite_eq_left_iff.mpr (fun hn => absurd h hn)]
    · have hf : nonAdjIn exampleGraph {0} w = {0} := by
        ext x
        simp only [mem_nonAdjIn, Finset.mem_singleton, and_iff_left_iff_imp]
        rintro rfl
        exact h
      rw [hf, Finset.card_singleton, ite_eq_right_iff.mpr (fun hp => absurd hp h)]
  rw [hcard v]
  unfold exampleCand exampleC1 exampleAdj
  revert v
  decide

/-- Missing edge count of $C_0 = \{v_1, \dots, v_5\}$ in `exampleGraph` is 2 (edges $\{v_1, v_4\}$
and $\{v_3, v_5\}$), witnessing tightness of **Lemma 1** ($\mathcal{N}(3, 5) = 2$). -/
theorem example_lemma1_tight :
    clubMissingLowerBound 3 exampleC0.card = 2 ∧
      missingEdgeCount exampleGraph exampleC0 = 2 := by
  have h1 : clubMissingLowerBound 3 exampleC0.card = 2 := by
    rw [clubMissingLowerBound_eq]
    unfold exampleC0
    decide
  have h2 : missingEdgeCount exampleGraph exampleC0 = 2 := by
    have heq : exampleC0 = insert (1 : Fin 7) (insert 2 (insert 3 (insert 4 {5}))) := rfl
    rw [heq,
      missingEdgeCount_insert exampleGraph (by decide),
      missingEdgeCount_insert exampleGraph (by decide),
      missingEdgeCount_insert exampleGraph (by decide),
      missingEdgeCount_insert exampleGraph (by decide),
      missingEdgeCount_singleton]
    have hc4 : (nonAdjIn exampleGraph {5} 4).card = 0 := by
      have : nonAdjIn exampleGraph {5} 4 = ∅ := by
        ext x; rw [mem_nonAdjIn, exampleGraph_adj]; unfold exampleAdj; revert x; decide
      rw [this]; rfl
    have hc3 : (nonAdjIn exampleGraph {4, 5} 3).card = 1 := by
      have : nonAdjIn exampleGraph {4, 5} 3 = {5} := by
        ext x; rw [mem_nonAdjIn, exampleGraph_adj]; unfold exampleAdj; revert x; decide
      rw [this]; rfl
    have hc2 : (nonAdjIn exampleGraph {3, 4, 5} 2).card = 0 := by
      have : nonAdjIn exampleGraph {3, 4, 5} 2 = ∅ := by
        ext x; rw [mem_nonAdjIn, exampleGraph_adj]; unfold exampleAdj; revert x; decide
      rw [this]; rfl
    have hc1 : (nonAdjIn exampleGraph {2, 3, 4, 5} 1).card = 1 := by
      have : nonAdjIn exampleGraph {2, 3, 4, 5} 1 = {4} := by
        ext x; rw [mem_nonAdjIn, exampleGraph_adj]; unfold exampleAdj; revert x; decide
      rw [this]; rfl
    change ((((0 + (nonAdjIn exampleGraph {5} 4).card) +
      (nonAdjIn exampleGraph {4, 5} 3).card) +
      (nonAdjIn exampleGraph {3, 4, 5} 2).card) +
      (nonAdjIn exampleGraph {2, 3, 4, 5} 1).card) = 2
    rw [hc4, hc3, hc2, hc1]
  exact ⟨h1, h2⟩

/-- **KDBB bound on Section 3.3 example (`main.tex:441`)**: $UB_{G,1}(\emptyset, v_0) = 7 > 6$,
so KDBB cannot prune $v_0$ when $LB = 6$. -/
theorem example_kdbbUBVertex :
    kdbbUBVertex exampleGraph 1 ∅ exampleCand 0 = 7 := by
  rw [kdbbUBVertex_eq]
  have hmiss : missingEdgeCount exampleGraph (insert (0 : Fin 7) ∅) = 0 :=
    missingEdgeCount_singleton exampleGraph 0
  have hadj : (exampleCand.filter fun w => exampleGraph.Adj 0 w).card = 5 := by
    have : exampleCand.filter (fun w => exampleGraph.Adj 0 w) = exampleC0 := by
      ext w
      simp only [Finset.mem_filter, exampleGraph_adj]
      unfold exampleCand exampleC0 exampleAdj
      revert w; decide
    rw [this]; unfold exampleC0; decide
  have hnadj : (nonAdjIn exampleGraph (exampleCand.erase 0) 0).card = 1 := by
    have : nonAdjIn exampleGraph (exampleCand.erase 0) 0 = {6} := by
      ext w
      rw [mem_nonAdjIn, exampleGraph_adj]
      unfold exampleCand exampleAdj
      revert w; decide
    rw [this]; rfl
  rw [hmiss, hadj, hnadj]
  decide

/-- **Declarative CLUB on Section 3.3 example (`main.tex:444`)**: $CLUB_{G,1}(\{v_0\}) = 5 < 6$,
so CLUB prunes $v_0$ when $LB = 6$. -/
theorem example_clubFromOrd :
    clubFromOrd exampleGraph 1 {0} exampleSub exampleOrd = 5 := by
  rw [clubFromOrd_eq, missingEdgeCount_singleton]
  have hlb : ∀ t, lbInc exampleSub exampleOrd t = ((exampleOrd.take t).map exampleSub).sum :=
    fun t => lbInc_eq exampleSub exampleOrd t
  simp_rw [hlb]
  unfold exampleSub exampleOrd
  decide

/-- Sequential greedy coloring on $C_0$ uses exactly 3 colors ($r_0 = 3$),
matching `main.tex:444`. -/
theorem example_extractColorCount_zero :
    extractColorCount exampleGraph {0} exampleCand 0 = 3 := by
  rw [extractColorCount_eq, example_nonAdjPartition_zero]
  have hsort : exampleC0.sort (· ≤ ·) = [1, 2, 3, 4, 5] := by
    have hnd : ([1, 2, 3, 4, 5] : List (Fin 7)).Nodup := by decide
    have hpw : ([1, 2, 3, 4, 5] : List (Fin 7)).Pairwise (· ≤ ·) := by decide
    have hperm : (exampleC0.sort (· ≤ ·)).Perm [1, 2, 3, 4, 5] := by
      rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup ..) hnd]
      intro x
      rw [Finset.mem_sort]
      unfold exampleC0
      revert x; decide
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
      (Finset.pairwise_sort ..) hpw
  rw [hsort, greedyColorCount_eq, greedyColorAssoc_eq]
  simp only [List.foldl_cons, List.foldl_nil, greedyColorStep_eq, smallestUnusedColor_eq,
    exampleGraph_adj]
  unfold exampleAdj
  decide

/-- Sequential greedy coloring on $C_1 = \{v_6\}$ uses 1 color ($r_1 = 1$). -/
theorem example_extractColorCount_one :
    extractColorCount exampleGraph {0} exampleCand 1 = 1 := by
  rw [extractColorCount_eq, example_nonAdjPartition_one]
  have hsort : exampleC1.sort (· ≤ ·) = [6] := by
    unfold exampleC1
    exact Finset.sort_singleton (· ≤ ·) 6
  rw [hsort, greedyColorCount_eq, greedyColorAssoc_eq]
  simp only [List.foldl_cons, List.foldl_nil, greedyColorStep_eq, smallestUnusedColor_eq]
  decide

/-- **Algorithm 1 (`ColorBound`) on Section 3.3 example (`main.tex:444`)**:
`colorBound exampleGraph 1 {0} exampleCand = 5 < 7 = kdbbUBVertex`, strictly improving KDBB and
enabling pruning at $LB = 6$. -/
theorem example_colorBound :
    colorBound exampleGraph 1 {0} exampleCand = 5 := by
  rw [colorBound_eq_clubFromOrd]
  have hex_sub : IsClubSub exampleGraph 1 {0} exampleCand
      (extractColorCount exampleGraph {0} exampleCand) exampleSub := by
    refine ⟨?_, ?_, ?_⟩
    · intro i hi _
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
      · rw [example_extractColorCount_zero]; omega
      · rw [example_extractColorCount_one]; omega
    · intro i hi l
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
      · rw [example_extractColorCount_zero, example_nonAdjPartition_zero]
        by_cases hl : l ≤ 2
        · rcases (show l = 0 ∨ l = 1 ∨ l = 2 by omega) with rfl | rfl | rfl <;>
            (unfold exampleC0 exampleSub; decide)
        · have h1 : (exampleC0.filter fun v => exampleSub v = l) = ∅ := by
            ext v; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro _; unfold exampleSub; split_ifs <;> omega
          have h2 : ((Finset.range exampleC0.card).filter fun m => 0 + m / 3 = l) = ∅ := by
            ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty,
              iff_false, not_and]
            have hc : exampleC0.card = 5 := by unfold exampleC0; decide
            omega
          rw [h1, h2, Finset.card_empty, Finset.card_empty]
      · rw [example_extractColorCount_one, example_nonAdjPartition_one]
        by_cases hl : l ≤ 2
        · rcases (show l = 0 ∨ l = 1 ∨ l = 2 by omega) with rfl | rfl | rfl <;>
            (unfold exampleC1 exampleSub; decide)
        · have h1 : (exampleC1.filter fun v => exampleSub v = l) = ∅ := by
            ext v; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro _; unfold exampleSub; split_ifs <;> omega
          have h2 : ((Finset.range exampleC1.card).filter fun m => 1 + m / 1 = l) = ∅ := by
            ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty,
              iff_false, not_and]
            have hc : exampleC1.card = 1 := by unfold exampleC1; decide
            omega
          rw [h1, h2, Finset.card_empty, Finset.card_empty]
    · intro v _ hgt
      have hle : (nonAdjIn exampleGraph {0} v).card ≤ 1 := by
        exact (Finset.card_le_card (nonAdjIn_subset exampleGraph {0} v)).trans (by simp)
      omega
  have hex_ord : IsSubOrdered exampleCand exampleSub exampleOrd := by
    refine ⟨?_, ?_, ?_⟩
    · unfold exampleOrd; decide
    · unfold exampleOrd exampleCand; decide
    · unfold exampleOrd exampleSub; decide
  rw [clubFromOrd_invariance exampleGraph
    (extractSub_isClubSub exampleGraph 1 {0} exampleCand) hex_sub
    (extractOrd_isSubOrdered exampleGraph 1 {0} exampleCand) hex_ord]
  exact example_clubFromOrd

/-- **Strict separation witness (`CLUB < KDBB`, `main.tex:441-444`)**: on `exampleGraph` with
$k = 1$, $S = \{v_0\}$, $LB = 6$, we have `colorBound = 5 < 6 < 7 = kdbbUBVertex`. -/
theorem example_club_strictly_tighter_than_kdbb :
    colorBound exampleGraph 1 {0} exampleCand < 6 ∧
      6 < kdbbUBVertex exampleGraph 1 ∅ exampleCand 0 := by
  rw [example_colorBound, example_kdbbUBVertex]
  omega

/-- Helper: `{0, 1, 2, 3, 4}` is a 1-defective clique in `exampleGraph` (missing only `{1, 4}`). -/
private theorem example_five_clique :
    IsKDefectiveClique exampleGraph 1 ({0, 1, 2, 3, 4} : Finset (Fin 7)) := by
  rw [isKDefectiveClique_iff]
  have heq : ({0, 1, 2, 3, 4} : Finset (Fin 7)) =
      insert 0 (insert 1 (insert 2 (insert 3 {4}))) := rfl
  rw [heq,
    missingEdgeCount_insert exampleGraph (by decide),
    missingEdgeCount_insert exampleGraph (by decide),
    missingEdgeCount_insert exampleGraph (by decide),
    missingEdgeCount_insert exampleGraph (by decide),
    missingEdgeCount_singleton]
  have hc3 : (nonAdjIn exampleGraph {4} 3).card = 0 := by
    have : nonAdjIn exampleGraph {4} 3 = ∅ := by
      ext x; rw [mem_nonAdjIn, exampleGraph_adj]; unfold exampleAdj; revert x; decide
    rw [this]; rfl
  have hc2 : (nonAdjIn exampleGraph {3, 4} 2).card = 0 := by
    have : nonAdjIn exampleGraph {3, 4} 2 = ∅ := by
      ext x; rw [mem_nonAdjIn, exampleGraph_adj]; unfold exampleAdj; revert x; decide
    rw [this]; rfl
  have hc1 : (nonAdjIn exampleGraph {2, 3, 4} 1).card = 1 := by
    have : nonAdjIn exampleGraph {2, 3, 4} 1 = {4} := by
      ext x; rw [mem_nonAdjIn, exampleGraph_adj]; unfold exampleAdj; revert x; decide
    rw [this]; rfl
  have hc0 : (nonAdjIn exampleGraph {1, 2, 3, 4} 0).card = 0 := by
    have : nonAdjIn exampleGraph {1, 2, 3, 4} 0 = ∅ := by
      ext x; rw [mem_nonAdjIn, exampleGraph_adj]; unfold exampleAdj; revert x; decide
    rw [this]; rfl
  change ((((0 + (nonAdjIn exampleGraph {4} 3).card) +
    (nonAdjIn exampleGraph {3, 4} 2).card) +
    (nonAdjIn exampleGraph {2, 3, 4} 1).card) +
    (nonAdjIn exampleGraph {1, 2, 3, 4} 0).card) ≤ 1
  rw [hc3, hc2, hc1, hc0]

/-- Helper: `{0, 1, 2, 3, 4, 5}` is a 2-defective clique in `exampleGraph` (missing `{1, 4}` and
`{3, 5}`). -/
private theorem example_six_clique :
    IsKDefectiveClique exampleGraph 2 ({0, 1, 2, 3, 4, 5} : Finset (Fin 7)) := by
  rw [isKDefectiveClique_iff]
  have h1 : ({0, 1, 2, 3, 4, 5} : Finset (Fin 7)) = insert 0 exampleC0 := by
    unfold exampleC0; decide
  rw [h1, missingEdgeCount_insert exampleGraph (by unfold exampleC0; decide),
    example_lemma1_tight.2]
  have hc0 : (nonAdjIn exampleGraph exampleC0 0).card = 0 := by
    have : nonAdjIn exampleGraph exampleC0 0 = ∅ := by
      ext x; rw [mem_nonAdjIn, exampleGraph_adj]; unfold exampleC0 exampleAdj; revert x; decide
    rw [this]; rfl
  rw [hc0]

/-- **End-to-end `KD-Club` witness ($k = 1$)**: `kdClub exampleGraph 1 = 5 = ω_{G,1}(∅)`. -/
theorem example_kdClub_one :
    kdClub exampleGraph 1 = 5 ∧ maxDefectiveCliqueSize exampleGraph 1 = 5 := by
  have homega : maxDefectiveCliqueSize exampleGraph 1 = 5 := by
    apply le_antisymm
    · rw [maxDefectiveCliqueSize_le_iff]
      intro T hT
      by_cases h0 : (0 : Fin 7) ∈ T
      · have hle := card_le_colorBound exampleGraph (C := exampleCand)
          (Finset.singleton_subset_iff.mpr h0)
          (by
            intro w _
            by_cases hw : w = 0
            · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr hw)
            · exact Finset.mem_union_right _
                (exampleCand_eq_erase.symm ▸ Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩))
          hT
        rw [example_colorBound] at hle
        exact hle
      · by_contra hgt
        push Not at hgt
        have hsub : T ⊆ Finset.univ.erase (0 : Fin 7) :=
          Finset.subset_erase.mpr ⟨Finset.subset_univ T, h0⟩
        have hcard_le : T.card ≤ 6 := (Finset.card_le_card hsub).trans (by decide)
        have hcard_eq : T.card = 6 := by omega
        have hTeq : T = exampleCand := by
          rw [exampleCand_eq_erase]
          exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard_eq]; decide)
        have hsub2 : insert (6 : Fin 7) ({1, 2} : Finset (Fin 7)) ⊆ T := by
          rw [hTeq]; unfold exampleCand; decide
        have hmiss_le : missingEdgeCount exampleGraph
            (insert (6 : Fin 7) ({1, 2} : Finset (Fin 7))) ≤ 1 :=
          (missingEdgeCount_le_of_subset exampleGraph hsub2).trans
            ((isKDefectiveClique_iff exampleGraph 1 T).mp hT)
        rw [missingEdgeCount_insert exampleGraph (by decide)] at hmiss_le
        have hna : (nonAdjIn exampleGraph ({1, 2} : Finset (Fin 7)) 6).card = 2 := by
          have : nonAdjIn exampleGraph ({1, 2} : Finset (Fin 7)) 6 = {1, 2} := by
            ext x; rw [mem_nonAdjIn, exampleGraph_adj]; unfold exampleAdj; revert x; decide
          rw [this]; decide
        omega
    · exact (card_le_maxDefectiveCliqueSize exampleGraph example_five_clique)
  exact ⟨(kdClub_eq_omega exampleGraph 1).trans homega, homega⟩

/-- **End-to-end `KD-Club` witness ($k = 2$)**: `kdClub exampleGraph 2 = 6 = ω_{G,2}(∅)`. -/
theorem example_kdClub_two :
    kdClub exampleGraph 2 = 6 ∧ maxDefectiveCliqueSize exampleGraph 2 = 6 := by
  have homega : maxDefectiveCliqueSize exampleGraph 2 = 6 := by
    apply le_antisymm
    · rw [maxDefectiveCliqueSize_le_iff]
      intro T hT
      by_contra hgt
      push Not at hgt
      have hTeq : T = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ T) (by simp; omega)
      have hsub3 : insert (6 : Fin 7) ({0, 1, 2} : Finset (Fin 7)) ⊆ T := by
        rw [hTeq]; exact Finset.subset_univ _
      have hmiss_le : missingEdgeCount exampleGraph
          (insert (6 : Fin 7) ({0, 1, 2} : Finset (Fin 7))) ≤ 2 :=
        (missingEdgeCount_le_of_subset exampleGraph hsub3).trans
          ((isKDefectiveClique_iff exampleGraph 2 T).mp hT)
      rw [missingEdgeCount_insert exampleGraph (by decide)] at hmiss_le
      have hna : (nonAdjIn exampleGraph ({0, 1, 2} : Finset (Fin 7)) 6).card = 3 := by
        have : nonAdjIn exampleGraph ({0, 1, 2} : Finset (Fin 7)) 6 = {0, 1, 2} := by
          ext x; rw [mem_nonAdjIn, exampleGraph_adj]; unfold exampleAdj; revert x; decide
        rw [this]; decide
      omega
    · exact card_le_maxDefectiveCliqueSize exampleGraph example_six_clique
  exact ⟨(kdClub_eq_omega exampleGraph 2).trans homega, homega⟩

end Section33Example

section Algorithm5NoteWitness

/-- **Formalization-note witness for compiled Algorithm 5 (`main.tex:634-639`)**:
in `main.tex:634`, the base case `if V \ S = ∅ then return |S|` is commented out, so in the
compiled pseudocode the guard `|V| > LB` (line 635) and `ub > LB` (line 638) can both hold
while `C = V \ S = ∅` (making line 639's selection of `u ∈ C` undefined).
Here `G = K_2` (`⊤ : SimpleGraph (Fin 2)`), `k = 1`, `U = S = Finset.univ`, `LB = 1`:
all Algorithm 5 preconditions hold, `|U| > LB`, `colorBound G 1 S (U \ S) > LB`, and
`U \ S = ∅`, while our restored `bnb` returns `2 = max 1 ω_{K_2, 1}(V)`. -/
theorem bnb_empty_candidate_branch_witness :
    ∃ (G : SimpleGraph (Fin 2)) (_ : DecidableRel G.Adj) (k LB : ℕ) (U S : Finset (Fin 2)),
      S ⊆ U ∧
      IsKDefectiveClique G k S ∧
      LB < U.card ∧
      LB < colorBound G k S (U \ S) ∧
      U \ S = ∅ ∧
      bnb G k U ∅ S none LB = 2 := by
  let G : SimpleGraph (Fin 2) := ⊤
  refine ⟨G, inferInstance, 1, 1, Finset.univ, Finset.univ, Subset.rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact isKDefectiveClique_of_isClique G (fun _ _ _ _ hne => hne)
  · simp
  · rw [Finset.sdiff_self, colorBound_empty]
    simp
  · exact Finset.sdiff_self Finset.univ
  · have hbnb := bnb_eq_max_omega G 1 Finset.univ ∅ Finset.univ none 1
      Subset.rfl
      (isKDefectiveClique_of_isClique (currGraph G ∅) (fun _ _ _ _ hne => by
        rw [currGraph_adj]; exact ⟨hne, by simp⟩))
      (fun _ w hw => by simp at hw)
    rw [hbnb, maxDefectiveCliqueSizeOn_self (currGraph G ∅)
      (isKDefectiveClique_of_isClique (currGraph G ∅) (fun _ _ _ _ hne => by
        rw [currGraph_adj]; exact ⟨hne, by simp⟩))]
    simp

end Algorithm5NoteWitness

end Papers.arxiv_2308_07235

end
