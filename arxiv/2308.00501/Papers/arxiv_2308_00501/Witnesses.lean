module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lito Goldmann, Leon Kellerhals, Tomohiro
   Koana, "Structural Parameterizations of the Biclique-Free Vertex Deletion Problem",
   arXiv:2308.00501v1, https://arxiv.org/abs/2308.00501, DOI:
   https://doi.org/10.46298/dmtcs.13018. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00501.Defs
public import Papers.arxiv_2308_00501.FeedbackEdgeKernel
public import Papers.arxiv_2308_00501.FeedbackEdgeStruct
public import Papers.arxiv_2308_00501.PathMatrix
public import Papers.arxiv_2308_00501.WBDDKernel

import Mathlib.Tactic.Linarith

/-!
# Non-Degenerate Joint-Hypothesis Witnesses

Provides unconditional, non-degenerate witnesses on concrete multi-vertex graphs (`K_{2,2}`,
`K_{1,3}`, `P_5`, `C_3`, and weighted `P_7`) demonstrating that the main problem classes (`BFVD`,
`BFVDFixed 1`, `BFVDGe2`, `BDD`, `WBDDFixed`), structural predicates (`IsBiclique`,
`IsInnerDegTwoPath`, `IsValidPathWeight`), reduction rules, kernelizations, and
counterexample/repair theorems are jointly inhabited and nontrivial.

## Main results

* `Papers.«arxiv-2308.00501».witness_K22_bfvdGe2_yes`, `witness_K22_bfvdGe2_no`: concrete YES and
  NO instances of `BFVDGe2` on `K_{2,2}` (`|V| = 4`, `|E| = 4`, `fen = 1`).
* `Papers.«arxiv-2308.00501».witness_star3_bdd_yes`, `witness_star3_bdd_no`: concrete YES and NO
  instances of `BDD` (and `BFVDFixed 1`) on `K_{1,3}`.
* `Papers.«arxiv-2308.00501».witness_C4_wbdd_yes`, `witness_C4_wbdd_no`: concrete YES and NO
  instances of `WBDDFixed 2` on weighted `C_4`.
* `Papers.«arxiv-2308.00501».witness_innerDegTwoPath_path5`: concrete non-degenerate witness of
  `IsInnerDegTwoPath` on `P_5` jointly inhabiting Rule 9 / Lemma 24 (`lemma_rr_fen_bfvd_2`).
* `Papers.«arxiv-2308.00501».witness_case1_disproofs`: concrete witness of `IsValidPathWeight`
  on weighted `P_7`, paired with both counterexample witnesses (`lemma_v3_counterexample` and
  `lemma_shorter_path_base_counterexample`).
* `Papers.«arxiv-2308.00501».witness_kernels_separate_yes_no`: end-to-end YES/NO separation for
  all four Section 6 kernelizations.
-/

public section

namespace Papers.arxiv_2308_00501

open Cslib.Complexity SimpleGraph

/-- Concrete complete bipartite graph $K_{2,2} \cong C_4$ on vertices `[0, 1, 2, 3]` with parts
`{0, 1}` and `{2, 3}`. -/
def graphK22 : Graph :=
  ⟨[0, 1, 2, 3], [(0, 2), (0, 3), (1, 2), (1, 3)]⟩

/-- Concrete star graph $K_{1,3}$ on vertices `[0, 1, 2, 3]` with center `0`. -/
def graphStar3 : Graph :=
  ⟨[0, 1, 2, 3], [(0, 1), (0, 2), (0, 3)]⟩

private lemma graphK22_hasBiclique : HasBiclique graphK22.induced 2 2 := by
  let v0 : { u // u ∈ graphK22.vertices } := ⟨0, by simp [graphK22]⟩
  let v1 : { u // u ∈ graphK22.vertices } := ⟨1, by simp [graphK22]⟩
  let v2 : { u // u ∈ graphK22.vertices } := ⟨2, by simp [graphK22]⟩
  let v3 : { u // u ∈ graphK22.vertices } := ⟨3, by simp [graphK22]⟩
  rw [hasBiclique_iff]
  refine ⟨{v0, v1}, {v2, v3}, isBiclique_iff.mpr ⟨by decide, by decide, by decide, ?_⟩⟩
  intro s hs t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
    exact ⟨by decide, Or.inl (by simp [graphK22, v0, v1, v2, v3])⟩

/-- Non-degenerate YES witness for `BFVDGe2` (and hence `BFVD`) on $K_{2,2}$ with `k = 1`:
deleting vertex `0` leaves only 3 vertices, hence no $K_{2,2}$. -/
theorem witness_K22_bfvdGe2_yes : (⟨graphK22, 1, 2, 2⟩ : BFVDInstance) ∈ BFVDGe2 := by
  rw [mem_BFVDGe2_iff, mem_BFVD_iff, hasBFVDSolution_iff]
  dsimp only
  refine ⟨le_rfl, by omega, le_rfl, ?_⟩
  let v0 : { u // u ∈ graphK22.vertices } := ⟨0, by simp [graphK22]⟩
  refine ⟨{v0}, isBFVDSolution_iff_hits.mpr ⟨by simp, fun S T hST ⟨hDS, hDT⟩ => ?_⟩⟩
  have hST' := isBiclique_iff.mp hST
  have hsub : S ∪ T ⊆ ({⟨1, by simp [graphK22]⟩, ⟨2, by simp [graphK22]⟩,
      ⟨3, by simp [graphK22]⟩} : Finset { u // u ∈ graphK22.vertices }) := by
    intro x hx
    have hne : x ≠ v0 := by
      intro heq; subst heq
      rcases Finset.mem_union.mp hx with hS | hT
      · exact Finset.disjoint_left.mp hDS (Finset.mem_singleton_self v0) hS
      · exact Finset.disjoint_left.mp hDT (Finset.mem_singleton_self v0) hT
    rcases x with ⟨val, hval⟩
    simp only [graphK22, List.mem_cons, List.not_mem_nil, or_false] at hval
    rcases hval with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · simp
    · simp
    · simp
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hST'.1, hST'.2.1, hST'.2.2.1] at hcard
  have hle3 : ({⟨1, by simp [graphK22]⟩, ⟨2, by simp [graphK22]⟩,
      ⟨3, by simp [graphK22]⟩} : Finset { u // u ∈ graphK22.vertices }).card ≤ 3 := by
    decide
  omega

/-- Non-degenerate NO witness for `BFVDGe2` on $K_{2,2}$ with `k = 0`. -/
theorem witness_K22_bfvdGe2_no : (⟨graphK22, 0, 2, 2⟩ : BFVDInstance) ∉ BFVDGe2 := by
  rw [mem_BFVDGe2_iff, mem_BFVD_iff, hasBFVDSolution_iff]
  rintro ⟨_, _, _, D, hD⟩
  rw [isBFVDSolution_iff_hits] at hD
  have hD0 : D = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hD.1)
  obtain ⟨S, T, hST⟩ := hasBiclique_iff.mp graphK22_hasBiclique
  exact hD.2 S T hST ⟨by simp [hD0], by simp [hD0]⟩

/-- Non-degenerate YES witness for `BDD` (and `BFVDFixed 1`) on $K_{1,3}$ with `r = 2, k = 1`. -/
theorem witness_star3_bdd_yes :
    (⟨graphStar3, 1, 2⟩ : BDDInstance) ∈ BDD ∧
    (⟨graphStar3, 1, 1, 3⟩ : BFVDInstance) ∈ BFVDFixed 1 := by
  have hbdd : (⟨graphStar3, 1, 2⟩ : BDDInstance) ∈ BDD := by
    rw [mem_BDD_iff, hasBDDSolution_iff]
    dsimp only
    let v0 : { u // u ∈ graphStar3.vertices } := ⟨0, by simp [graphStar3]⟩
    refine ⟨{v0}, isBDDSolution_iff.mpr ⟨by simp, fun v hv => ?_⟩⟩
    have hzero : graphStar3.induced.neighborSet v \ ({v0} : Set _) = ∅ := by
      ext u
      simp only [Set.mem_sdiff, SimpleGraph.mem_neighborSet, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and, not_not]
      intro hadj
      rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at hadj
      have hvne : v.1 ≠ 0 := fun h0 => hv (Finset.mem_singleton.mpr (Subtype.ext h0))
      simp only [graphStar3, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hadj
      rcases hadj.2 with (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h2, _⟩ | ⟨h2, _⟩ | ⟨h2, _⟩)
      · exact (hvne h1).elim
      · exact (hvne h1).elim
      · exact (hvne h1).elim
      · exact Subtype.ext h2
      · exact Subtype.ext h2
      · exact Subtype.ext h2
    have hcoe : (({v0} : Finset { u // u ∈ graphStar3.vertices }) : Set _) = {v0} :=
      Finset.coe_singleton v0
    rw [hcoe, hzero, Set.encard_empty]
    exact bot_le
  exact ⟨hbdd, (bdd_mem_iff_bfvd_one ⟨graphStar3, 1, 2⟩).mp hbdd⟩

/-- Non-degenerate NO witness for `BDD` (and `BFVDFixed 1`) on $K_{1,3}$ with `r = 2, k = 0`. -/
theorem witness_star3_bdd_no :
    (⟨graphStar3, 0, 2⟩ : BDDInstance) ∉ BDD ∧
    (⟨graphStar3, 0, 1, 3⟩ : BFVDInstance) ∉ BFVDFixed 1 := by
  have hno : (⟨graphStar3, 0, 2⟩ : BDDInstance) ∉ BDD := by
    rw [mem_BDD_iff, hasBDDSolution_iff]
    dsimp only
    rintro ⟨D, hD⟩
    rw [isBDDSolution_iff] at hD
    have hD0 : D = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hD.1)
    let v0 : { u // u ∈ graphStar3.vertices } := ⟨0, by simp [graphStar3]⟩
    let v1 : { u // u ∈ graphStar3.vertices } := ⟨1, by simp [graphStar3]⟩
    let v2 : { u // u ∈ graphStar3.vertices } := ⟨2, by simp [graphStar3]⟩
    let v3 : { u // u ∈ graphStar3.vertices } := ⟨3, by simp [graphStar3]⟩
    have hbd := hD.2 v0 (by simp [hD0])
    have hsub : (({v1, v2, v3} : Finset { u // u ∈ graphStar3.vertices }) : Set _) ⊆
        graphStar3.induced.neighborSet v0 \ (D : Set _) := by
      intro x hx
      rw [Finset.mem_coe] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      refine ⟨?_, by simp [hD0]⟩
      rw [SimpleGraph.mem_neighborSet, Graph.induced_adj, Graph.toSimpleGraph_adj]
      rcases hx with rfl | rfl | rfl <;>
        exact ⟨by decide, Or.inl (by simp [graphStar3, v0, v1, v2, v3])⟩
    have hle := Set.encard_le_encard hsub
    rw [Set.encard_coe_eq_coe_finsetCard] at hle
    have hcard3 : ({v1, v2, v3} : Finset { u // u ∈ graphStar3.vertices }).card = 3 := by decide
    rw [hcard3] at hle
    have h3le2 : (3 : ℕ∞) ≤ (2 : ℕ∞) := le_trans hle hbd
    exact absurd h3le2 (by decide)
  exact ⟨hno, fun h => hno ((bdd_mem_iff_bfvd_one ⟨graphStar3, 0, 2⟩).mpr h)⟩

/-- Non-degenerate YES witness for `WBDDFixed 2` on weighted $C_4$ (`[1, 1, 1, 1]`, `k = 2`). -/
theorem witness_C4_wbdd_yes :
    (⟨graphK22, 2, 2, [1, 1, 1, 1]⟩ : WBDDInstance) ∈ WBDDFixed 2 := by
  rw [mem_WBDDFixed_iff, mem_WBDD_iff, hasWBDDSolution_iff]
  dsimp only
  refine ⟨rfl, ?_⟩
  let v0 : { u // u ∈ graphK22.vertices } := ⟨0, by simp [graphK22]⟩
  let v1 : { u // u ∈ graphK22.vertices } := ⟨1, by simp [graphK22]⟩
  refine ⟨{v0, v1}, isWBDDSolution_iff.mpr ⟨by decide, fun v hv => ?_⟩⟩
  have hzero : graphK22.induced.neighborSet v \ ({v0, v1} : Set _) = ∅ := by
    ext u
    simp only [Set.mem_sdiff, SimpleGraph.mem_neighborSet, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and, not_or, not_not]
    intro hadj
    rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at hadj
    have hv0 : v.1 ≠ 0 := fun h => hv (Finset.mem_insert.mpr (Or.inl (Subtype.ext h)))
    have hv1 : v.1 ≠ 1 := fun h =>
      hv (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Subtype.ext h))))
    simp only [graphK22, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hadj
    rcases hadj.2 with (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
    · exact (hv0 h).elim
    · exact (hv0 h).elim
    · exact (hv1 h).elim
    · exact (hv1 h).elim
    · exact fun hne => (hne (Subtype.ext (show u.1 = v0.1 from h))).elim
    · exact fun hne => (hne (Subtype.ext (show u.1 = v0.1 from h))).elim
    · exact fun _ => Subtype.ext (show u.1 = v1.1 from h)
    · exact fun _ => Subtype.ext (show u.1 = v1.1 from h)
  have hw_le : colorOf graphK22 [1, 1, 1, 1] v.1 ≤ 1 := by
    rcases v with ⟨val, hval⟩
    dsimp only
    simp only [graphK22, List.mem_cons, List.not_mem_nil, or_false] at hval
    rcases hval with rfl | rfl | rfl | rfl <;> decide
  have hcoe : (({v0, v1} : Finset { u // u ∈ graphK22.vertices }) : Set _) = {v0, v1} := by
    simp
  rw [hcoe, hzero, Set.encard_empty, zero_add]
  exact_mod_cast (hw_le.trans (by omega : 1 ≤ 2))

/-- Non-degenerate NO witness for `WBDDFixed 2` on weighted $C_4$ (`[1, 1, 1, 1]`, `k = 0`). -/
theorem witness_C4_wbdd_no :
    (⟨graphK22, 0, 2, [1, 1, 1, 1]⟩ : WBDDInstance) ∉ WBDDFixed 2 := by
  rw [mem_WBDDFixed_iff, mem_WBDD_iff, hasWBDDSolution_iff]
  dsimp only
  rintro ⟨_, D, hD⟩
  rw [isWBDDSolution_iff] at hD
  have hD0 : D = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hD.1)
  let v0 : { u // u ∈ graphK22.vertices } := ⟨0, by simp [graphK22]⟩
  let v2 : { u // u ∈ graphK22.vertices } := ⟨2, by simp [graphK22]⟩
  let v3 : { u // u ∈ graphK22.vertices } := ⟨3, by simp [graphK22]⟩
  have hbd := hD.2 v0 (by simp [hD0])
  have hw0 : colorOf graphK22 [1, 1, 1, 1] 0 = 1 := by decide
  have hsub : (({v2, v3} : Finset { u // u ∈ graphK22.vertices }) : Set _) ⊆
      graphK22.induced.neighborSet v0 \ (D : Set _) := by
    intro x hx
    rw [Finset.mem_coe] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    refine ⟨?_, by simp [hD0]⟩
    rw [SimpleGraph.mem_neighborSet, Graph.induced_adj, Graph.toSimpleGraph_adj]
    rcases hx with rfl | rfl <;> exact ⟨by decide, Or.inl (by simp [graphK22, v0, v2, v3])⟩
  have hle := Set.encard_le_encard hsub
  rw [Set.encard_coe_eq_coe_finsetCard] at hle
  have hcard2 : ({v2, v3} : Finset { u // u ∈ graphK22.vertices }).card = 2 := by decide
  rw [hcard2] at hle
  rw [show colorOf graphK22 [1, 1, 1, 1] v0.1 = 1 from hw0] at hbd
  have h3le2 : (2 : ℕ∞) + (1 : ℕ∞) ≤ (2 : ℕ∞) := le_trans (add_le_add_left hle 1) hbd
  exact absurd h3le2 (by decide)

/-- Non-degenerate witness of `IsInnerDegTwoPath` on $P_5$, jointly inhabiting Rule 9 / Lemma 24
(`lemma_rr_fen_bfvd_2`). -/
theorem witness_innerDegTwoPath_path5 :
    IsInnerDegTwoPath (pathGraph 5) 5 (Function.Embedding.refl (Fin 5)) := by
  rw [isInnerDegTwoPath_iff]
  refine ⟨le_rfl, fun i hi => ?_, fun i hi0 hi1 => ?_⟩
  · rw [pathGraph_adj_iff]
    exact Or.inl rfl
  · ext x
    simp only [SimpleGraph.mem_neighborSet, pathGraph_adj_iff, Function.Embedding.refl_apply,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | h)
      · right; exact Fin.ext h.symm
      · left; exact Fin.ext (by dsimp only; omega)
    · rintro (rfl | rfl)
      · right; dsimp only; omega
      · left; rfl

/-- Non-degenerate witness of `IsValidPathWeight` on weighted $P_7$, together with both
counterexample witnesses (`lemma_v3_counterexample` on $C_3$ and
`lemma_shorter_path_base_counterexample` for $r = 2$). -/
theorem witness_case1_disproofs :
    IsValidPathWeight 2 7 (capsToWeight 2 [0, 1, 0, 1, 0]) ∧
    (let G : SimpleGraph (Fin 3) := ⊤;
      (∀ v : Fin 3, 2 ≤ G.degree v) ∧
      SimpleGraph.fesNum G = 1 ∧
      Nat.card (MaximalChain G) = 1 ∧
      3 * SimpleGraph.fesNum G - 3 < Nat.card (MaximalChain G)) ∧
    (∃ w : Fin 7 → ℕ,
      IsValidPathWeight 2 7 w ∧
      ∀ w' : Fin 6 → ℕ, IsValidPathWeight 2 6 w' →
        charMatrix 2 6 (by omega) w' ≠ charMatrix 2 7 (by omega) w) :=
  ⟨capsToWeight_isValid (r := 2) (cs := [0, 1, 0, 1, 0]) (by decide)
      (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; omega),
   lemma_v3_counterexample,
   lemma_shorter_path_base_counterexample 2 le_rfl⟩

/-- Non-degenerate end-to-end kernelization witness verifying YES/NO separation for all four
Section 6 kernels (`bfvdGe2Kernel`, `bddKernel`, `bfvdOneKernel`, `wbddKernel 2`). -/
theorem witness_kernels_separate_yes_no :
    bfvdGe2Kernel ⟨graphK22, 1, 2, 2⟩ ∈ BFVDGe2 ∧
    bfvdGe2Kernel ⟨graphK22, 0, 2, 2⟩ ∉ BFVDGe2 ∧
    bddKernel ⟨graphStar3, 1, 2⟩ ∈ BDD ∧
    bddKernel ⟨graphStar3, 0, 2⟩ ∉ BDD ∧
    bfvdOneKernel ⟨graphStar3, 1, 1, 3⟩ ∈ BFVDFixed 1 ∧
    bfvdOneKernel ⟨graphStar3, 0, 1, 3⟩ ∉ BFVDFixed 1 ∧
    wbddKernel 2 ⟨graphK22, 2, 2, [1, 1, 1, 1]⟩ ∈ WBDDFixed 2 ∧
    wbddKernel 2 ⟨graphK22, 0, 2, [1, 1, 1, 1]⟩ ∉ WBDDFixed 2 :=
  ⟨(bfvdGe2Kernel_mem_iff _).mpr witness_K22_bfvdGe2_yes,
   mt (bfvdGe2Kernel_mem_iff _).mp witness_K22_bfvdGe2_no,
   (bddKernel_mem_iff _).mpr witness_star3_bdd_yes.1,
   mt (bddKernel_mem_iff _).mp witness_star3_bdd_no.1,
   (bfvdOneKernel_mem_iff _).mpr witness_star3_bdd_yes.2,
   mt (bfvdOneKernel_mem_iff _).mp witness_star3_bdd_no.2,
   (wbddKernel_mem_iff 2 _).mpr witness_C4_wbdd_yes,
   mt (wbddKernel_mem_iff 2 _).mp witness_C4_wbdd_no⟩

end Papers.arxiv_2308_00501
