module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kajal Das, "On Ahn-Hendrey-Kim-Oum question
   for twin-width of graphs with 6 vertices", arXiv:2309.05297,
   https://arxiv.org/abs/2309.05297. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_05297.Ingredients
public import Papers.arxiv_2309_05297.Section4.Graphs

/-!
# Section 4 Case Analysis, Part 2 (Graphs 57–112)

Proves the twin-width upper bounds for the second half (`k = 56..111 : Fin 112`, corresponding to
graphs `57..112`) of the `112` connected `6`-vertex simple graphs in Section 4 of Kajal Das,
*On Ahn-Hendrey-Kim-Oum question for twin-width of graphs with 6 vertices* (`arXiv:2309.05297`),
following each case's exact proof method in the source under standard Lean axioms:

* **24 twin-reduction cases (`5v`)**: contracting the specified pair `(u, v)` in `paperGraph k`
  creates zero red edges (`twinWidth_le_two_of_contractFin_no_red`), reducing to a `5`-vertex
  simple graph and applying `five_vertices_twinWidth_le_two` (`\ref{5vertices}`).
* **13 explicit contraction-sequence cases (`seq`)**: verified along the exact `5`-step contraction
  sequences from the source via `Trigraph.checkFinSeq` (`twinWidth_le_of_checkFinSeq`), establishing
  `(paperGraph 76).trigraphTww ≤ 1` for graph `77` and `≤ 2` for the remaining `12` cases.
* **13 unicyclic cases (`94..106`, indices `93..105`)**: proved unicyclic via
  `SimpleGraph.isUnicyclic_iff` (`paperGraph_connected` and `edgeFinset.card = 6`), hence
  pseudoforests (`SimpleGraph.IsUnicyclic.isPseudoforest`), yielding `twinWidth ≤ 2` by
  `onecycle_twinWidth_le_two` (`\ref{onecycle}`).
* **6 caterpillar cases (`107..112`, indices `106..111`)**: proved trees via
  `SimpleGraph.isTree_iff_connected_and_card` (`edgeFinset.card = 5`) and caterpillars via
  `checkAtMostTwoNonLeafNeighbors6`, yielding `twinWidth ≤ 1` (and hence `≤ 2`) by
  `caterpillar_twinWidth_le_one_iff` (`\ref{caterpillar}`).

## Source correspondence

* Section 4 (`arXiv:2309.05297`, lines 4374–8072), graphs `57..112` (`paperGraph 56` through
  `paperGraph 111`):
  - Twin-reduction cases (`57, 61–66, 69, 71, 73–76, 78–84, 88, 90, 91, 93`):
    `paperGraph_56_twinWidth_le_two`, `paperGraph_60_twinWidth_le_two` ..
    `paperGraph_92_twinWidth_le_two`.
  - Contraction-sequence cases (`58–60, 67, 68, 70, 72, 77, 85–87, 89, 92`):
    `paperGraph_76_twinWidth_le_one` (graph `77`) and `paperGraph_57_twinWidth_le_two` ..
    `paperGraph_91_twinWidth_le_two`.
  - Unicyclic list (`94–106`, lines 7532–7898): `paperGraph_93_isUnicyclic` ..
    `paperGraph_105_isUnicyclic` and `paperGraph_93_twinWidth_le_two` ..
    `paperGraph_105_twinWidth_le_two`.
  - Caterpillar list (`107–112`, lines 7900–8072): `paperGraph_106_isTree` ..
    `paperGraph_111_isTree`, `paperGraph_106_isCaterpillar` .. `paperGraph_111_isCaterpillar`,
    `paperGraph_106_twinWidth_le_one` .. `paperGraph_111_twinWidth_le_one`, and
    `paperGraph_twinWidth_le_one_of_ge_106`.
  - Combined second-half bound: `paperGraph_twinWidth_le_two_part2`.

## Formalization Notes

* In Section 4, item 63 (`arXiv:2309.05297`, lines 4993 and 5017), the contracted TikZ diagram
  correctly merges `b` and `d` (`\node (a2) at (0,1) {bd};`, vertices `1` and `3`), which share the
  exact neighborhood `{a, c, e}` and give an all-black `5`-vertex graph
  (`paperGraph_62_twinWidth_le_two`), whereas the accompanying sentence writes  `b' and `c'
  (a copy-paste typo from item 62; contracting `1` and `2` creates red edges,
  `paperGraph_62_contractFin_one_two_has_red`).
-/

@[expose] public section

namespace Papers.arxiv_2309_05297

/-! ### Reusable Proof-Method Helpers for Section 4 (`k = 56..111`) -/

/-- If contracting distinct vertices `u ≠ v` in `G : SimpleGraph (Fin 6)` creates no red edges on
`Fin 5`, then the contracted trigraph equals `H.toTrigraph` for a `5`-vertex simple graph `H`, so
`G.trigraphTww ≤ 2` by `five_vertices_twinWidth_le_two`. -/
theorem twinWidth_le_two_of_contractFin_no_red {G : SimpleGraph (Fin 6)}
    {u v : Fin 6} (huv : u ≠ v)
    (hnoRed : ∀ i j : Fin 5, ¬ (G.toTrigraph.contractFin u v huv).Red i j) :
    G.trigraphTww ≤ 2 := by
  let T' : Trigraph (Fin 5) := G.toTrigraph.contractFin u v huv
  let H : SimpleGraph (Fin 5) := T'.blackGraph
  have hT' : T' = H.toTrigraph := by
    ext i j
    · rfl
    · simp [T', H, hnoRed i j]
  have hH : H.trigraphTww ≤ 2 := five_vertices_twinWidth_le_two H (Fintype.card_fin 5)
  have hseqT' : T'.HasContractionSeq 2 := by
    rw [hT', ← SimpleGraph.hasTrigraphTwwLe_def]
    exact SimpleGraph.trigraphTww_le_iff.mp hH
  have hseqC : (G.toTrigraph.contract huv).HasContractionSeq 2 :=
    (G.toTrigraph.contractFinIso u v huv).hasContractionSeq_iff.mp hseqT'
  exact SimpleGraph.trigraphTww_le_iff.mpr
    (.step (Trigraph.isRedDegBounded_toTrigraph G 2) huv hseqC)

/-- Soundness wrapper converting a verified `Trigraph.checkFinSeq` trace on `Fin 6` into
`G.trigraphTww ≤ d`. -/
theorem twinWidth_le_of_checkFinSeq {G : SimpleGraph (Fin 6)} [DecidableRel G.Adj]
    {d : ℕ} {steps : List (ℕ × ℕ)}
    (h : Trigraph.checkFinSeq G.toTrigraph d steps = true) :
    G.trigraphTww ≤ d :=
  SimpleGraph.trigraphTww_le_iff.mpr (Trigraph.hasContractionSeq_of_checkFinSeq h)

/-- Every `paperGraph k` having `6` edges is unicyclic. -/
theorem paperGraph_isUnicyclic_of_card_edgeFinset (k : Fin 112)
    (hedge : (paperGraph k).edgeFinset.card = 6) :
    (paperGraph k).IsUnicyclic :=
  SimpleGraph.isUnicyclic_iff.mpr
    ⟨paperGraph_connected k, hedge.trans (Fintype.card_fin 6).symm⟩

/-- Every unicyclic `paperGraph k` is a pseudoforest and hence satisfies `twinWidth ≤ 2` by
`onecycle_twinWidth_le_two`. -/
theorem paperGraph_twinWidth_le_two_of_isUnicyclic (k : Fin 112)
    (huni : (paperGraph k).IsUnicyclic) :
    (paperGraph k).trigraphTww ≤ 2 :=
  onecycle_twinWidth_le_two huni.isPseudoforest

/-- Every `paperGraph k` having `5` edges is a tree. -/
theorem paperGraph_isTree_of_card_edgeFinset (k : Fin 112)
    (hedge : (paperGraph k).edgeFinset.card = 5) :
    (paperGraph k).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨paperGraph_connected k, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← SimpleGraph.edgeFinset_card, hedge]
  rfl

/-- Boolean checker verifying that every vertex in `(Fin 6, adj)` has at most two neighbors of
degree at least `2`. -/
def checkAtMostTwoNonLeafNeighbors6 (adj : Fin 6 → Fin 6 → Bool) : Bool :=
  (List.finRange 6).all fun v ↦
    decide (((List.finRange 6).filter fun u ↦
      adj v u && decide (2 ≤ ((List.finRange 6).filter (adj u ·)).length)).length ≤ 2)

/-- Soundness of `checkAtMostTwoNonLeafNeighbors6`: any tree `paperGraph k` passing the boolean
non-leaf neighbor check is a caterpillar tree. -/
theorem paperGraph_isCaterpillar_of_isTree (k : Fin 112)
    (hT : (paperGraph k).IsTree)
    (hcat : checkAtMostTwoNonLeafNeighbors6 (paperAdj k) = true) :
    (paperGraph k).IsCaterpillar := by
  rw [SimpleGraph.isCaterpillar_iff, SimpleGraph.isCaterpillarForest_iff]
  refine ⟨hT, hT.isAcyclic, fun v u₁ u₂ u₃ h1 h2 h3 hn1 hn2 hn3 ↦ ?_⟩
  let L : List (Fin 6) := (List.finRange 6).filter fun u ↦
    paperAdj k v u && decide (2 ≤ ((List.finRange 6).filter (paperAdj k u ·)).length)
  rw [checkAtMostTwoNonLeafNeighbors6, List.all_eq_true] at hcat
  have hL_len : L.length ≤ 2 := of_decide_eq_true (hcat v (List.mem_finRange v))
  have hmem : ∀ {u : Fin 6}, (paperGraph k).Adj v u →
      ((paperGraph k).neighborSet u).Nontrivial → u ∈ L := by
    intro u hvu ⟨a, ha, b, hb, hab⟩
    rw [SimpleGraph.mem_neighborSet] at ha hb
    let M : List (Fin 6) := (List.finRange 6).filter (paperAdj k u ·)
    have haM : a ∈ M := List.mem_filter.mpr ⟨List.mem_finRange a, (paperGraph_adj k u a).mp ha⟩
    have hbM : b ∈ M := List.mem_filter.mpr ⟨List.mem_finRange b, (paperGraph_adj k u b).mp hb⟩
    have hsubM : ({a, b} : Finset (Fin 6)) ⊆ M.toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact List.mem_toFinset.mpr haM
      · exact List.mem_toFinset.mpr hbM
    have hM_len : 2 ≤ M.length :=
      (Finset.card_pair hab ▸ Finset.card_le_card hsubM).trans (List.toFinset_card_le M)
    exact List.mem_filter.mpr ⟨List.mem_finRange u, by
      rw [Bool.and_eq_true]
      exact ⟨(paperGraph_adj k v u).mp hvu, decide_eq_true hM_len⟩⟩
  have hu₁ : u₁ ∈ L := hmem h1 hn1
  have hu₂ : u₂ ∈ L := hmem h2 hn2
  have hu₃ : u₃ ∈ L := hmem h3 hn3
  by_contra hne
  push Not at hne
  obtain ⟨h12, h13, h23⟩ := hne
  have hsubL : ({u₁, u₂, u₃} : Finset (Fin 6)) ⊆ L.toFinset := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact List.mem_toFinset.mpr hu₁
    · exact List.mem_toFinset.mpr hu₂
    · exact List.mem_toFinset.mpr hu₃
  have hcard3 : ({u₁, u₂, u₃} : Finset (Fin 6)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have hle2 : ({u₁, u₂, u₃} : Finset (Fin 6)).card ≤ 2 :=
    (Finset.card_le_card hsubL).trans ((List.toFinset_card_le L).trans hL_len)
  omega

/-- Every caterpillar `paperGraph k` satisfies `twinWidth ≤ 1` by
`caterpillar_twinWidth_le_one_iff`. -/
theorem paperGraph_twinWidth_le_one_of_isCaterpillar (k : Fin 112)
    (hcat : (paperGraph k).IsCaterpillar) :
    (paperGraph k).trigraphTww ≤ 1 :=
  (caterpillar_twinWidth_le_one_iff hcat.isTree).mpr hcat

/-! ### Twin-Reduction and Contraction-Sequence Cases (`k = 56..92`, Graphs 57–93) -/

/-- Twin-reduction bound for `paperGraph 56` by contracting vertices `1` and `3`. -/
theorem paperGraph_56_twinWidth_le_two : (paperGraph 56).trigraphTww ≤ 2 :=
  twinWidth_le_two_of_contractFin_no_red (u := 1) (v := 3) (by decide) (by decide)

/-- Explicit `2`-contraction sequence bound for `paperGraph 57`. -/
theorem paperGraph_57_twinWidth_le_two : (paperGraph 57).trigraphTww ≤ 2 :=
  twinWidth_le_of_checkFinSeq (steps := [(0, 1), (1, 3), (0, 1), (0, 2), (0, 1)]) (by decide)

/-- Explicit `2`-contraction sequence bound for `paperGraph 58`. -/
theorem paperGraph_58_twinWidth_le_two : (paperGraph 58).trigraphTww ≤ 2 :=
  twinWidth_le_of_checkFinSeq (steps := [(2, 4), (0, 1), (1, 3), (0, 2), (0, 1)]) (by decide)

/-- Explicit `2`-contraction sequence bound for `paperGraph 59`. -/
theorem paperGraph_59_twinWidth_le_two : (paperGraph 59).trigraphTww ≤ 2 :=
  twinWidth_le_of_checkFinSeq (steps := [(0, 1), (1, 3), (0, 3), (1, 2), (0, 1)]) (by decide)

/-- Twin-reduction bound for `paperGraph 60` by contracting vertices `1` and `2`. -/
theorem paperGraph_60_twinWidth_le_two : (paperGraph 60).trigraphTww ≤ 2 :=
  twinWidth_le_two_of_contractFin_no_red (u := 1) (v := 2) (by decide) (by decide)

/-- Twin-reduction bound for `paperGraph 61` by contracting vertices `1` and `2`. -/
theorem paperGraph_61_twinWidth_le_two : (paperGraph 61).trigraphTww ≤ 2 :=
  twinWidth_le_two_of_contractFin_no_red (u := 1) (v := 2) (by decide) (by decide)

/-- Twin-reduction bound for `paperGraph 62` by contracting vertices `1` and `3`. -/
theorem paperGraph_62_twinWidth_le_two : (paperGraph 62).trigraphTww ≤ 2 :=
  twinWidth_le_two_of_contractFin_no_red (u := 1) (v := 3) (by decide) (by decide)

/-- Contracting vertices `1` and `2` in `paperGraph 62` creates a red edge, confirming that `(1, 3)`
is the red-free twin pair. -/
theorem paperGraph_62_contractFin_one_two_has_red :
    ∃ i j : Fin 5, ((paperGraph 62).toTrigraph.contractFin 1 2 (by decide)).Red i j :=
  ⟨0, 1, by decide⟩

/-- Twin-reduction bound for `paperGraph 63` by contracting vertices `0` and `3`. -/
theorem paperGraph_63_twinWidth_le_two : (paperGraph 63).trigraphTww ≤ 2 :=
  twinWidth_le_two_of_contractFin_no_red (u := 0) (v := 3) (by decide) (by decide)

/-- Twin-reduction bound for `paperGraph 64` by contracting vertices `0` and `2`. -/
theorem paperGraph_64_twinWidth_le_two : (paperGraph 64).trigraphTww ≤ 2 :=
  twinWidth_le_two_of_contractFin_no_red (u := 0) (v := 2) (by decide) (by decide)

/-- Twin-reduction bound for `paperGraph 65` by contracting vertices `2` and `4`. -/
theorem paperGraph_65_twinWidth_le_two : (paperGraph 65).trigraphTww ≤ 2 :=
  twinWidth_le_two_of_contractFin_no_red (u := 2) (v := 4) (by decide) (by decide)

/-- Explicit `2`-contraction sequence bound for `paperGraph 66`. -/
theorem paperGraph_66_twinWidth_le_two : (paperGraph 66).trigraphTww ≤ 2 :=
  twinWidth_le_of_checkFinSeq (steps := [(3, 5), (0, 4), (0, 3), (1, 2), (0, 1)]) (by decide)

/-- Explicit `2`-contraction sequence bound for `paperGraph 67`. -/
theorem paperGraph_67_twinWidth_le_two : (paperGraph 67).trigraphTww ≤ 2 :=
  twinWidth_le_of_checkFinSeq (steps := [(0, 4), (1, 3), (0, 1), (0, 1), (0, 1)]) (by decide)

/-- Twin-reduction bound for `paperGraph 68` by contracting vertices `2` and `4`. -/
theorem paperGraph_68_twinWidth_le_two : (paperGraph 68).trigraphTww ≤ 2 :=
  twinWidth_le_two_of_contractFin_no_red (u := 2) (v := 4) (by decide) (by decide)

/-- Explicit `2`-contraction sequence bound for `paperGraph 69`. -/
theorem paperGraph_69_twinWidth_le_two : (paperGraph 69).trigraphTww ≤ 2 :=
  twinWidth_le_of_checkFinSeq (steps := [(1, 3), (0, 3), (0, 3), (1, 2), (0, 1)]) (by decide)

/-- Twin-reduction bound for `paperGraph 70` by contracting vertices `0` and `4`. -/
theorem paperGraph_70_twinWidth_le_two : (paperGraph 70).trigraphTww ≤ 2 :=
  twinWidth_le_two_of_contractFin_no_red (u := 0) (v := 4) (by decide) (by decide)

/-- Explicit `2`-contraction sequence bound for `paperGraph 71`. -/
theorem paperGraph_71_twinWidth_le_two : (paperGraph 71).trigraphTww ≤ 2 :=
  twinWidth_le_of_checkFinSeq (steps := [(1, 2), (2, 4), (1, 3), (0, 1), (0, 1)]) (by decide)

/-- Twin-reduction bound for `paperGraph 72` by contracting vertices `2` and `3`. -/
theorem paperGraph_72_twinWidth_le_two : (paperGraph 72).trigraphTww ≤ 2 :=
  twinWidth_le_two_of_contractFin_no_red (u := 2) (v := 3) (by decide) (by decide)

/-- Twin-reduction bound for `paperGraph 73` by contracting vertices `1` and `3`. -/
theorem paperGraph_73_twinWidth_le_two : (paperGraph 73).trigraphTww ≤ 2 :=
  twinWidth_le_two_of_contractFin_no_red (u := 1) (v := 3) (by decide) (by decide)

/-- Twin-reduction bound for `paperGraph 74` by contracting vertices `1` and `2`. -/
theorem paperGraph_74_twinWidth_le_two : (paperGraph 74).trigraphTww ≤ 2 :=
  twinWidth_le_two_of_contractFin_no_red (u := 1) (v := 2) (by decide) (by decide)

/-- Twin-reduction bound for `paperGraph 75` by contracting vertices `2` and `4`. -/
theorem paperGraph_75_twinWidth_le_two : (paperGraph 75).trigraphTww ≤ 2 :=
  twinWidth_le_two_of_contractFin_no_red (u := 2) (v := 4) (by decide) (by decide)

/-- Explicit `1`-contraction sequence bound for `paperGraph 76`. -/
theorem paperGraph_76_twinWidth_le_one : (paperGraph 76).trigraphTww ≤ 1 :=
  twinWidth_le_of_checkFinSeq (steps := [(1, 3), (0, 3), (0, 1), (0, 1), (0, 1)]) (by decide)

/-- Consequence `(paperGraph 76).trigraphTww ≤ 2` from `paperGraph_76_twinWidth_le_one`. -/
theorem paperGraph_76_twinWidth_le_two : (paperGraph 76).trigraphTww ≤ 2 :=
  paperGraph_76_twinWidth_le_one.trans (Nat.le_succ 1)

/-- Twin-reduction bound for `paperGraph 77` by contracting vertices `1` and `2`. -/
theorem paperGraph_77_twinWidth_le_two : (paperGraph 77).trigraphTww ≤ 2 :=
  twinWidth_le_two_of_contractFin_no_red (u := 1) (v := 2) (by decide) (by decide)

/-- Twin-reduction bound for `paperGraph 78` by contracting vertices `2` and `3`. -/
theorem paperGraph_78_twinWidth_le_two : (paperGraph 78).trigraphTww ≤ 2 :=
  twinWidth_le_two_of_contractFin_no_red (u := 2) (v := 3) (by decide) (by decide)

/-- Twin-reduction bound for `paperGraph 79` by contracting vertices `0` and `2`. -/
theorem paperGraph_79_twinWidth_le_two : (paperGraph 79).trigraphTww ≤ 2 :=
  twinWidth_le_two_of_contractFin_no_red (u := 0) (v := 2) (by decide) (by decide)

/-- Twin-reduction bound for `paperGraph 80` by contracting vertices `1` and `3`. -/
theorem paperGraph_80_twinWidth_le_two : (paperGraph 80).trigraphTww ≤ 2 :=
  twinWidth_le_two_of_contractFin_no_red (u := 1) (v := 3) (by decide) (by decide)

/-- Twin-reduction bound for `paperGraph 81` by contracting vertices `1` and `3`. -/
theorem paperGraph_81_twinWidth_le_two : (paperGraph 81).trigraphTww ≤ 2 :=
  twinWidth_le_two_of_contractFin_no_red (u := 1) (v := 3) (by decide) (by decide)

/-- Twin-reduction bound for `paperGraph 82` by contracting vertices `4` and `5`. -/
theorem paperGraph_82_twinWidth_le_two : (paperGraph 82).trigraphTww ≤ 2 :=
  twinWidth_le_two_of_contractFin_no_red (u := 4) (v := 5) (by decide) (by decide)

/-- Twin-reduction bound for `paperGraph 83` by contracting vertices `4` and `5`. -/
theorem paperGraph_83_twinWidth_le_two : (paperGraph 83).trigraphTww ≤ 2 :=
  twinWidth_le_two_of_contractFin_no_red (u := 4) (v := 5) (by decide) (by decide)

/-- Explicit `2`-contraction sequence bound for `paperGraph 84`. -/
theorem paperGraph_84_twinWidth_le_two : (paperGraph 84).trigraphTww ≤ 2 :=
  twinWidth_le_of_checkFinSeq (steps := [(0, 1), (1, 3), (0, 3), (1, 2), (0, 1)]) (by decide)

/-- Explicit `2`-contraction sequence bound for `paperGraph 85`. -/
theorem paperGraph_85_twinWidth_le_two : (paperGraph 85).trigraphTww ≤ 2 :=
  twinWidth_le_of_checkFinSeq (steps := [(0, 1), (1, 3), (0, 1), (1, 2), (0, 1)]) (by decide)

/-- Explicit `2`-contraction sequence bound for `paperGraph 86`. -/
theorem paperGraph_86_twinWidth_le_two : (paperGraph 86).trigraphTww ≤ 2 :=
  twinWidth_le_of_checkFinSeq (steps := [(2, 4), (0, 1), (0, 3), (0, 1), (0, 1)]) (by decide)

/-- Twin-reduction bound for `paperGraph 87` by contracting vertices `1` and `2`. -/
theorem paperGraph_87_twinWidth_le_two : (paperGraph 87).trigraphTww ≤ 2 :=
  twinWidth_le_two_of_contractFin_no_red (u := 1) (v := 2) (by decide) (by decide)

/-- Explicit `2`-contraction sequence bound for `paperGraph 88`. -/
theorem paperGraph_88_twinWidth_le_two : (paperGraph 88).trigraphTww ≤ 2 :=
  twinWidth_le_of_checkFinSeq (steps := [(1, 3), (0, 3), (1, 2), (0, 2), (0, 1)]) (by decide)

/-- Twin-reduction bound for `paperGraph 89` by contracting vertices `1` and `3`. -/
theorem paperGraph_89_twinWidth_le_two : (paperGraph 89).trigraphTww ≤ 2 :=
  twinWidth_le_two_of_contractFin_no_red (u := 1) (v := 3) (by decide) (by decide)

/-- Twin-reduction bound for `paperGraph 90` by contracting vertices `1` and `3`. -/
theorem paperGraph_90_twinWidth_le_two : (paperGraph 90).trigraphTww ≤ 2 :=
  twinWidth_le_two_of_contractFin_no_red (u := 1) (v := 3) (by decide) (by decide)

/-- Explicit `2`-contraction sequence bound for `paperGraph 91`. -/
theorem paperGraph_91_twinWidth_le_two : (paperGraph 91).trigraphTww ≤ 2 :=
  twinWidth_le_of_checkFinSeq (steps := [(4, 5), (0, 1), (1, 2), (0, 1), (0, 1)]) (by decide)

/-- Twin-reduction bound for `paperGraph 92` by contracting vertices `1` and `3`. -/
theorem paperGraph_92_twinWidth_le_two : (paperGraph 92).trigraphTww ≤ 2 :=
  twinWidth_le_two_of_contractFin_no_red (u := 1) (v := 3) (by decide) (by decide)

/-! ### Unicyclic Cases (`k = 93..105`, Graphs 94–106) -/

/-- `paperGraph 93` is unicyclic. -/
theorem paperGraph_93_isUnicyclic : (paperGraph 93).IsUnicyclic :=
  paperGraph_isUnicyclic_of_card_edgeFinset 93 (by decide)

/-- Unicyclic twin-width bound for `paperGraph 93`. -/
theorem paperGraph_93_twinWidth_le_two : (paperGraph 93).trigraphTww ≤ 2 :=
  paperGraph_twinWidth_le_two_of_isUnicyclic 93 paperGraph_93_isUnicyclic

/-- `paperGraph 94` is unicyclic. -/
theorem paperGraph_94_isUnicyclic : (paperGraph 94).IsUnicyclic :=
  paperGraph_isUnicyclic_of_card_edgeFinset 94 (by decide)

/-- Unicyclic twin-width bound for `paperGraph 94`. -/
theorem paperGraph_94_twinWidth_le_two : (paperGraph 94).trigraphTww ≤ 2 :=
  paperGraph_twinWidth_le_two_of_isUnicyclic 94 paperGraph_94_isUnicyclic

/-- `paperGraph 95` is unicyclic. -/
theorem paperGraph_95_isUnicyclic : (paperGraph 95).IsUnicyclic :=
  paperGraph_isUnicyclic_of_card_edgeFinset 95 (by decide)

/-- Unicyclic twin-width bound for `paperGraph 95`. -/
theorem paperGraph_95_twinWidth_le_two : (paperGraph 95).trigraphTww ≤ 2 :=
  paperGraph_twinWidth_le_two_of_isUnicyclic 95 paperGraph_95_isUnicyclic

/-- `paperGraph 96` is unicyclic. -/
theorem paperGraph_96_isUnicyclic : (paperGraph 96).IsUnicyclic :=
  paperGraph_isUnicyclic_of_card_edgeFinset 96 (by decide)

/-- Unicyclic twin-width bound for `paperGraph 96`. -/
theorem paperGraph_96_twinWidth_le_two : (paperGraph 96).trigraphTww ≤ 2 :=
  paperGraph_twinWidth_le_two_of_isUnicyclic 96 paperGraph_96_isUnicyclic

/-- `paperGraph 97` is unicyclic. -/
theorem paperGraph_97_isUnicyclic : (paperGraph 97).IsUnicyclic :=
  paperGraph_isUnicyclic_of_card_edgeFinset 97 (by decide)

/-- Unicyclic twin-width bound for `paperGraph 97`. -/
theorem paperGraph_97_twinWidth_le_two : (paperGraph 97).trigraphTww ≤ 2 :=
  paperGraph_twinWidth_le_two_of_isUnicyclic 97 paperGraph_97_isUnicyclic

/-- `paperGraph 98` is unicyclic. -/
theorem paperGraph_98_isUnicyclic : (paperGraph 98).IsUnicyclic :=
  paperGraph_isUnicyclic_of_card_edgeFinset 98 (by decide)

/-- Unicyclic twin-width bound for `paperGraph 98`. -/
theorem paperGraph_98_twinWidth_le_two : (paperGraph 98).trigraphTww ≤ 2 :=
  paperGraph_twinWidth_le_two_of_isUnicyclic 98 paperGraph_98_isUnicyclic

/-- `paperGraph 99` is unicyclic. -/
theorem paperGraph_99_isUnicyclic : (paperGraph 99).IsUnicyclic :=
  paperGraph_isUnicyclic_of_card_edgeFinset 99 (by decide)

/-- Unicyclic twin-width bound for `paperGraph 99`. -/
theorem paperGraph_99_twinWidth_le_two : (paperGraph 99).trigraphTww ≤ 2 :=
  paperGraph_twinWidth_le_two_of_isUnicyclic 99 paperGraph_99_isUnicyclic

/-- `paperGraph 100` is unicyclic. -/
theorem paperGraph_100_isUnicyclic : (paperGraph 100).IsUnicyclic :=
  paperGraph_isUnicyclic_of_card_edgeFinset 100 (by decide)

/-- Unicyclic twin-width bound for `paperGraph 100`. -/
theorem paperGraph_100_twinWidth_le_two : (paperGraph 100).trigraphTww ≤ 2 :=
  paperGraph_twinWidth_le_two_of_isUnicyclic 100 paperGraph_100_isUnicyclic

/-- `paperGraph 101` is unicyclic. -/
theorem paperGraph_101_isUnicyclic : (paperGraph 101).IsUnicyclic :=
  paperGraph_isUnicyclic_of_card_edgeFinset 101 (by decide)

/-- Unicyclic twin-width bound for `paperGraph 101`. -/
theorem paperGraph_101_twinWidth_le_two : (paperGraph 101).trigraphTww ≤ 2 :=
  paperGraph_twinWidth_le_two_of_isUnicyclic 101 paperGraph_101_isUnicyclic

/-- `paperGraph 102` is unicyclic. -/
theorem paperGraph_102_isUnicyclic : (paperGraph 102).IsUnicyclic :=
  paperGraph_isUnicyclic_of_card_edgeFinset 102 (by decide)

/-- Unicyclic twin-width bound for `paperGraph 102`. -/
theorem paperGraph_102_twinWidth_le_two : (paperGraph 102).trigraphTww ≤ 2 :=
  paperGraph_twinWidth_le_two_of_isUnicyclic 102 paperGraph_102_isUnicyclic

/-- `paperGraph 103` is unicyclic. -/
theorem paperGraph_103_isUnicyclic : (paperGraph 103).IsUnicyclic :=
  paperGraph_isUnicyclic_of_card_edgeFinset 103 (by decide)

/-- Unicyclic twin-width bound for `paperGraph 103`. -/
theorem paperGraph_103_twinWidth_le_two : (paperGraph 103).trigraphTww ≤ 2 :=
  paperGraph_twinWidth_le_two_of_isUnicyclic 103 paperGraph_103_isUnicyclic

/-- `paperGraph 104` is unicyclic. -/
theorem paperGraph_104_isUnicyclic : (paperGraph 104).IsUnicyclic :=
  paperGraph_isUnicyclic_of_card_edgeFinset 104 (by decide)

/-- Unicyclic twin-width bound for `paperGraph 104`. -/
theorem paperGraph_104_twinWidth_le_two : (paperGraph 104).trigraphTww ≤ 2 :=
  paperGraph_twinWidth_le_two_of_isUnicyclic 104 paperGraph_104_isUnicyclic

/-- `paperGraph 105` is unicyclic. -/
theorem paperGraph_105_isUnicyclic : (paperGraph 105).IsUnicyclic :=
  paperGraph_isUnicyclic_of_card_edgeFinset 105 (by decide)

/-- Unicyclic twin-width bound for `paperGraph 105`. -/
theorem paperGraph_105_twinWidth_le_two : (paperGraph 105).trigraphTww ≤ 2 :=
  paperGraph_twinWidth_le_two_of_isUnicyclic 105 paperGraph_105_isUnicyclic

/-! ### Caterpillar Cases (`k = 106..111`, Graphs 107–112) -/

/-- `paperGraph 106` is a tree. -/
theorem paperGraph_106_isTree : (paperGraph 106).IsTree :=
  paperGraph_isTree_of_card_edgeFinset 106 (by decide)

/-- `paperGraph 106` is a caterpillar tree. -/
theorem paperGraph_106_isCaterpillar : (paperGraph 106).IsCaterpillar :=
  paperGraph_isCaterpillar_of_isTree 106 paperGraph_106_isTree (by decide)

/-- Caterpillar twin-width bound `(paperGraph 106).trigraphTww ≤ 1`. -/
theorem paperGraph_106_twinWidth_le_one : (paperGraph 106).trigraphTww ≤ 1 :=
  paperGraph_twinWidth_le_one_of_isCaterpillar 106 paperGraph_106_isCaterpillar

/-- Consequence `(paperGraph 106).trigraphTww ≤ 2`. -/
theorem paperGraph_106_twinWidth_le_two : (paperGraph 106).trigraphTww ≤ 2 :=
  paperGraph_106_twinWidth_le_one.trans (Nat.le_succ 1)

/-- `paperGraph 107` is a tree. -/
theorem paperGraph_107_isTree : (paperGraph 107).IsTree :=
  paperGraph_isTree_of_card_edgeFinset 107 (by decide)

/-- `paperGraph 107` is a caterpillar tree. -/
theorem paperGraph_107_isCaterpillar : (paperGraph 107).IsCaterpillar :=
  paperGraph_isCaterpillar_of_isTree 107 paperGraph_107_isTree (by decide)

/-- Caterpillar twin-width bound `(paperGraph 107).trigraphTww ≤ 1`. -/
theorem paperGraph_107_twinWidth_le_one : (paperGraph 107).trigraphTww ≤ 1 :=
  paperGraph_twinWidth_le_one_of_isCaterpillar 107 paperGraph_107_isCaterpillar

/-- Consequence `(paperGraph 107).trigraphTww ≤ 2`. -/
theorem paperGraph_107_twinWidth_le_two : (paperGraph 107).trigraphTww ≤ 2 :=
  paperGraph_107_twinWidth_le_one.trans (Nat.le_succ 1)

/-- `paperGraph 108` is a tree. -/
theorem paperGraph_108_isTree : (paperGraph 108).IsTree :=
  paperGraph_isTree_of_card_edgeFinset 108 (by decide)

/-- `paperGraph 108` is a caterpillar tree. -/
theorem paperGraph_108_isCaterpillar : (paperGraph 108).IsCaterpillar :=
  paperGraph_isCaterpillar_of_isTree 108 paperGraph_108_isTree (by decide)

/-- Caterpillar twin-width bound `(paperGraph 108).trigraphTww ≤ 1`. -/
theorem paperGraph_108_twinWidth_le_one : (paperGraph 108).trigraphTww ≤ 1 :=
  paperGraph_twinWidth_le_one_of_isCaterpillar 108 paperGraph_108_isCaterpillar

/-- Consequence `(paperGraph 108).trigraphTww ≤ 2`. -/
theorem paperGraph_108_twinWidth_le_two : (paperGraph 108).trigraphTww ≤ 2 :=
  paperGraph_108_twinWidth_le_one.trans (Nat.le_succ 1)

/-- `paperGraph 109` is a tree. -/
theorem paperGraph_109_isTree : (paperGraph 109).IsTree :=
  paperGraph_isTree_of_card_edgeFinset 109 (by decide)

/-- `paperGraph 109` is a caterpillar tree. -/
theorem paperGraph_109_isCaterpillar : (paperGraph 109).IsCaterpillar :=
  paperGraph_isCaterpillar_of_isTree 109 paperGraph_109_isTree (by decide)

/-- Caterpillar twin-width bound `(paperGraph 109).trigraphTww ≤ 1`. -/
theorem paperGraph_109_twinWidth_le_one : (paperGraph 109).trigraphTww ≤ 1 :=
  paperGraph_twinWidth_le_one_of_isCaterpillar 109 paperGraph_109_isCaterpillar

/-- Consequence `(paperGraph 109).trigraphTww ≤ 2`. -/
theorem paperGraph_109_twinWidth_le_two : (paperGraph 109).trigraphTww ≤ 2 :=
  paperGraph_109_twinWidth_le_one.trans (Nat.le_succ 1)

/-- `paperGraph 110` is a tree. -/
theorem paperGraph_110_isTree : (paperGraph 110).IsTree :=
  paperGraph_isTree_of_card_edgeFinset 110 (by decide)

/-- `paperGraph 110` is a caterpillar tree. -/
theorem paperGraph_110_isCaterpillar : (paperGraph 110).IsCaterpillar :=
  paperGraph_isCaterpillar_of_isTree 110 paperGraph_110_isTree (by decide)

/-- Caterpillar twin-width bound `(paperGraph 110).trigraphTww ≤ 1`. -/
theorem paperGraph_110_twinWidth_le_one : (paperGraph 110).trigraphTww ≤ 1 :=
  paperGraph_twinWidth_le_one_of_isCaterpillar 110 paperGraph_110_isCaterpillar

/-- Consequence `(paperGraph 110).trigraphTww ≤ 2`. -/
theorem paperGraph_110_twinWidth_le_two : (paperGraph 110).trigraphTww ≤ 2 :=
  paperGraph_110_twinWidth_le_one.trans (Nat.le_succ 1)

/-- `paperGraph 111` is a tree. -/
theorem paperGraph_111_isTree : (paperGraph 111).IsTree :=
  paperGraph_isTree_of_card_edgeFinset 111 (by decide)

/-- `paperGraph 111` is a caterpillar tree. -/
theorem paperGraph_111_isCaterpillar : (paperGraph 111).IsCaterpillar :=
  paperGraph_isCaterpillar_of_isTree 111 paperGraph_111_isTree (by decide)

/-- Caterpillar twin-width bound `(paperGraph 111).trigraphTww ≤ 1`. -/
theorem paperGraph_111_twinWidth_le_one : (paperGraph 111).trigraphTww ≤ 1 :=
  paperGraph_twinWidth_le_one_of_isCaterpillar 111 paperGraph_111_isCaterpillar

/-- Consequence `(paperGraph 111).trigraphTww ≤ 2`. -/
theorem paperGraph_111_twinWidth_le_two : (paperGraph 111).trigraphTww ≤ 2 :=
  paperGraph_111_twinWidth_le_one.trans (Nat.le_succ 1)

/-- Every `6`-vertex tree in the caterpillar range `106 ≤ k.val` has twin-width at most `1`. -/
theorem paperGraph_twinWidth_le_one_of_ge_106 (k : Fin 112) (hk : 106 ≤ k.val) :
    (paperGraph k).trigraphTww ≤ 1 := by
  have hlt := k.isLt
  rcases (by omega :
      k.val = 106 ∨ k.val = 107 ∨ k.val = 108 ∨ k.val = 109 ∨ k.val = 110 ∨ k.val = 111) with
    h | h | h | h | h | h
  · exact (show k = 106 from Fin.ext h) ▸ paperGraph_106_twinWidth_le_one
  · exact (show k = 107 from Fin.ext h) ▸ paperGraph_107_twinWidth_le_one
  · exact (show k = 108 from Fin.ext h) ▸ paperGraph_108_twinWidth_le_one
  · exact (show k = 109 from Fin.ext h) ▸ paperGraph_109_twinWidth_le_one
  · exact (show k = 110 from Fin.ext h) ▸ paperGraph_110_twinWidth_le_one
  · exact (show k = 111 from Fin.ext h) ▸ paperGraph_111_twinWidth_le_one

/-! ### Combined Second-Half Bound (`56 ≤ k.val`) -/

/-- Every graph `paperGraph k` in the second half `56 ≤ k.val` (`57..112`) has twin-width at most
`2`. -/
theorem paperGraph_twinWidth_le_two_part2 (k : Fin 112) (hk : 56 ≤ k.val) :
    (paperGraph k).trigraphTww ≤ 2 := by
  have hlt := k.isLt
  by_cases h84 : k.val < 84
  · by_cases h70 : k.val < 70
    · rcases (by omega :
          k.val = 56 ∨ k.val = 57 ∨ k.val = 58 ∨ k.val = 59 ∨ k.val = 60 ∨ k.val = 61 ∨
            k.val = 62 ∨ k.val = 63 ∨ k.val = 64 ∨ k.val = 65 ∨ k.val = 66 ∨ k.val = 67 ∨
            k.val = 68 ∨ k.val = 69) with
        h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · exact (show k = 56 from Fin.ext h) ▸ paperGraph_56_twinWidth_le_two
      · exact (show k = 57 from Fin.ext h) ▸ paperGraph_57_twinWidth_le_two
      · exact (show k = 58 from Fin.ext h) ▸ paperGraph_58_twinWidth_le_two
      · exact (show k = 59 from Fin.ext h) ▸ paperGraph_59_twinWidth_le_two
      · exact (show k = 60 from Fin.ext h) ▸ paperGraph_60_twinWidth_le_two
      · exact (show k = 61 from Fin.ext h) ▸ paperGraph_61_twinWidth_le_two
      · exact (show k = 62 from Fin.ext h) ▸ paperGraph_62_twinWidth_le_two
      · exact (show k = 63 from Fin.ext h) ▸ paperGraph_63_twinWidth_le_two
      · exact (show k = 64 from Fin.ext h) ▸ paperGraph_64_twinWidth_le_two
      · exact (show k = 65 from Fin.ext h) ▸ paperGraph_65_twinWidth_le_two
      · exact (show k = 66 from Fin.ext h) ▸ paperGraph_66_twinWidth_le_two
      · exact (show k = 67 from Fin.ext h) ▸ paperGraph_67_twinWidth_le_two
      · exact (show k = 68 from Fin.ext h) ▸ paperGraph_68_twinWidth_le_two
      · exact (show k = 69 from Fin.ext h) ▸ paperGraph_69_twinWidth_le_two
    · rcases (by omega :
          k.val = 70 ∨ k.val = 71 ∨ k.val = 72 ∨ k.val = 73 ∨ k.val = 74 ∨ k.val = 75 ∨
            k.val = 76 ∨ k.val = 77 ∨ k.val = 78 ∨ k.val = 79 ∨ k.val = 80 ∨ k.val = 81 ∨
            k.val = 82 ∨ k.val = 83) with
        h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · exact (show k = 70 from Fin.ext h) ▸ paperGraph_70_twinWidth_le_two
      · exact (show k = 71 from Fin.ext h) ▸ paperGraph_71_twinWidth_le_two
      · exact (show k = 72 from Fin.ext h) ▸ paperGraph_72_twinWidth_le_two
      · exact (show k = 73 from Fin.ext h) ▸ paperGraph_73_twinWidth_le_two
      · exact (show k = 74 from Fin.ext h) ▸ paperGraph_74_twinWidth_le_two
      · exact (show k = 75 from Fin.ext h) ▸ paperGraph_75_twinWidth_le_two
      · exact (show k = 76 from Fin.ext h) ▸ paperGraph_76_twinWidth_le_two
      · exact (show k = 77 from Fin.ext h) ▸ paperGraph_77_twinWidth_le_two
      · exact (show k = 78 from Fin.ext h) ▸ paperGraph_78_twinWidth_le_two
      · exact (show k = 79 from Fin.ext h) ▸ paperGraph_79_twinWidth_le_two
      · exact (show k = 80 from Fin.ext h) ▸ paperGraph_80_twinWidth_le_two
      · exact (show k = 81 from Fin.ext h) ▸ paperGraph_81_twinWidth_le_two
      · exact (show k = 82 from Fin.ext h) ▸ paperGraph_82_twinWidth_le_two
      · exact (show k = 83 from Fin.ext h) ▸ paperGraph_83_twinWidth_le_two
  · by_cases h98 : k.val < 98
    · rcases (by omega :
          k.val = 84 ∨ k.val = 85 ∨ k.val = 86 ∨ k.val = 87 ∨ k.val = 88 ∨ k.val = 89 ∨
            k.val = 90 ∨ k.val = 91 ∨ k.val = 92 ∨ k.val = 93 ∨ k.val = 94 ∨ k.val = 95 ∨
            k.val = 96 ∨ k.val = 97) with
        h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · exact (show k = 84 from Fin.ext h) ▸ paperGraph_84_twinWidth_le_two
      · exact (show k = 85 from Fin.ext h) ▸ paperGraph_85_twinWidth_le_two
      · exact (show k = 86 from Fin.ext h) ▸ paperGraph_86_twinWidth_le_two
      · exact (show k = 87 from Fin.ext h) ▸ paperGraph_87_twinWidth_le_two
      · exact (show k = 88 from Fin.ext h) ▸ paperGraph_88_twinWidth_le_two
      · exact (show k = 89 from Fin.ext h) ▸ paperGraph_89_twinWidth_le_two
      · exact (show k = 90 from Fin.ext h) ▸ paperGraph_90_twinWidth_le_two
      · exact (show k = 91 from Fin.ext h) ▸ paperGraph_91_twinWidth_le_two
      · exact (show k = 92 from Fin.ext h) ▸ paperGraph_92_twinWidth_le_two
      · exact (show k = 93 from Fin.ext h) ▸ paperGraph_93_twinWidth_le_two
      · exact (show k = 94 from Fin.ext h) ▸ paperGraph_94_twinWidth_le_two
      · exact (show k = 95 from Fin.ext h) ▸ paperGraph_95_twinWidth_le_two
      · exact (show k = 96 from Fin.ext h) ▸ paperGraph_96_twinWidth_le_two
      · exact (show k = 97 from Fin.ext h) ▸ paperGraph_97_twinWidth_le_two
    · rcases (by omega :
          k.val = 98 ∨ k.val = 99 ∨ k.val = 100 ∨ k.val = 101 ∨ k.val = 102 ∨ k.val = 103 ∨
            k.val = 104 ∨ k.val = 105 ∨ 106 ≤ k.val) with
        h | h | h | h | h | h | h | h | h106
      · exact (show k = 98 from Fin.ext h) ▸ paperGraph_98_twinWidth_le_two
      · exact (show k = 99 from Fin.ext h) ▸ paperGraph_99_twinWidth_le_two
      · exact (show k = 100 from Fin.ext h) ▸ paperGraph_100_twinWidth_le_two
      · exact (show k = 101 from Fin.ext h) ▸ paperGraph_101_twinWidth_le_two
      · exact (show k = 102 from Fin.ext h) ▸ paperGraph_102_twinWidth_le_two
      · exact (show k = 103 from Fin.ext h) ▸ paperGraph_103_twinWidth_le_two
      · exact (show k = 104 from Fin.ext h) ▸ paperGraph_104_twinWidth_le_two
      · exact (show k = 105 from Fin.ext h) ▸ paperGraph_105_twinWidth_le_two
      · exact (paperGraph_twinWidth_le_one_of_ge_106 k h106).trans (Nat.le_succ 1)

end Papers.arxiv_2309_05297
