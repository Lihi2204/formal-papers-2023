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

public import Papers.arxiv_2309_05297.Section4.Graphs
public import Papers.arxiv_2309_05297.Ingredients

/-!
# Six-Vertex Connected Graph Case Analysis, Part 1 (Graphs 1–56)

Establishes twin-width upper bounds for the first `56` enumerated connected `6`-vertex simple
graphs (`paperGraph k` for `k.val < 56`) from Section 4 of Kajal Das, *On Ahn-Hendrey-Kim-Oum
question for twin-width of graphs with 6 vertices* (`arXiv:2309.05297`), under standard Lean
axioms, matching each graph to its proof method in the source:

* **Complete graph (`k = 0`)**: `paperGraph_0_eq_completeGraph` and
  `paperGraph_0_twinWidth_eq_zero` via `completeGraph_twinWidth_zero`.
* **Universal-vertex graphs (`18` cases)**: `paperGraph_<k>_isUniversal` for
  `k ∈ {1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 15, 18, 24, 27, 36, 37, 42}`, combined with
  `universal_twinWidth_le_two_of_card_le_six`.
* **Red-free single-contraction reductions to five vertices (`21` cases)**:
  `paperGraph_<k>_contractFin_redFree` for
  `k ∈ {8, 13, 16, 17, 19, 20, 22, 25, 28, 30, 31, 33, 34, 35, 38, 44, 48, 49, 51, 52, 54}`,
  combined with `five_vertices_twinWidth_le_two`.
* **Explicit five-step contraction sequences (`16` cases)**: `paperGraph_<k>_checkFinSeq` for
  `k ∈ {14, 21, 23, 26, 29, 32, 39, 40, 41, 43, 45, 46, 47, 50, 53, 55}`, including the sharp
  width-`1` bounds `paperGraph_<k>_twinWidth_le_one` for `k ∈ {23, 32, 39, 43, 47, 55}`.
* **Combined Part-1 bound**: `paperGraph_twinWidth_le_two_part1` proving
  `(paperGraph k).trigraphTww ≤ 2` for every `k : Fin 112` with `k.val < 56`.

## Source correspondence

* Section 4 (`arXiv:2309.05297`, lines 406–4372, graphs `1..56` indexed by `k = 0..55`):
  - Graph `1` (`k = 0`, lines 406–436): `paperGraph_0_eq_completeGraph`,
    `paperGraph_0_twinWidth_eq_zero`.
  - Graphs `2–8, 10–13, 16, 19, 25, 28, 37, 38, 43` (`ovcta` applications):
    `paperGraph_1_isUniversal` through `paperGraph_42_isUniversal`.
  - Graph `9` (lines 662–691, octahedron twin pair `(a, d)`) and graphs
    `14, 17, 18, 20, 21, 23, 26, 29, 31, 32, 34, 35, 36, 39, 45, 49, 50, 52, 53, 55`
    (`5vertices` reductions): `paperGraph_8_contractFin_redFree` through
    `paperGraph_54_contractFin_redFree`.
  - Graphs `24, 33, 40, 44, 48, 56` (`1`-contraction sequences):
    `paperGraph_23_twinWidth_le_one`, `paperGraph_32_twinWidth_le_one`,
    `paperGraph_39_twinWidth_le_one`, `paperGraph_43_twinWidth_le_one`,
    `paperGraph_47_twinWidth_le_one`, `paperGraph_55_twinWidth_le_one`.
  - Graphs `15, 22, 27, 30, 41, 42, 46, 47, 51, 54` (`2`-contraction sequences):
    `paperGraph_14_checkFinSeq` through `paperGraph_53_checkFinSeq`.

## Formalization Notes

* Universal-vertex cases invoke the `Fintype.card V ≤ 6` formulation
  `universal_twinWidth_le_two_of_card_le_six` documented in `Ingredients.lean`.
* In graph `48` (`k = 47`, line 3668), the sixth TikZ diagram (after contracting to the single
  vertex `abcdef`) retains a copy-pasted `\draw[red] (a3) -- (a4);` command; the `5`-step
  contraction sequence itself is a valid `1`-contraction sequence
  (`paperGraph_47_checkFinSeq`, `paperGraph_47_twinWidth_le_one`).
-/

@[expose] public section

namespace Papers.arxiv_2309_05297

/-! ### Reduction Helpers for Six-Vertex Cases -/

/-- Local decidability of `SimpleGraph.IsUniversal` on `paperGraph k`. -/
local instance instDecidablePaperGraphIsUniversalPart1 (k : Fin 112) (v : Fin 6) :
    Decidable ((paperGraph k).IsUniversal v) :=
  inferInstanceAs (Decidable (∀ ⦃w : Fin 6⦄, v ≠ w → (paperGraph k).Adj v w))

private lemma twinWidth_le_two_of_isUniversal {k : Fin 112} {v : Fin 6}
    (hv : (paperGraph k).IsUniversal v) : (paperGraph k).trigraphTww ≤ 2 :=
  universal_twinWidth_le_two_of_card_le_six (fun _ hxv ↦ hv hxv.symm)
    (by rw [Fintype.card_fin])

private lemma twinWidth_le_two_of_redFree_contract {k : Fin 112} {u v : Fin 6} (huv : u ≠ v)
    (hred : ∀ i j : Fin 5, ¬ ((paperGraph k).toTrigraph.contractFin u v huv).Red i j) :
    (paperGraph k).trigraphTww ≤ 2 := by
  let T' : Trigraph (Fin 5) := (paperGraph k).toTrigraph.contractFin u v huv
  let H : SimpleGraph (Fin 5) := T'.blackGraph
  have hT' : T' = H.toTrigraph := by
    ext i j
    · exact (T'.blackGraph_adj i j).symm.trans (H.toTrigraph_adj i j).symm
    · exact iff_of_false (hred i j) (H.toTrigraph_red i j)
  have hH : H.HasTrigraphTwwLe 2 :=
    SimpleGraph.trigraphTww_le_iff.mp (five_vertices_twinWidth_le_two H (Fintype.card_fin 5))
  have hfin : T'.HasContractionSeq 2 := by
    rw [hT', ← SimpleGraph.hasTrigraphTwwLe_def]
    exact hH
  have hstep : ((paperGraph k).toTrigraph.contract huv).HasContractionSeq 2 :=
    ((paperGraph k).toTrigraph.contractFinIso u v huv).hasContractionSeq_iff.mp hfin
  exact SimpleGraph.trigraphTww_le_iff.mpr
    (Trigraph.HasContractionSeq.step
      (Trigraph.isRedDegBounded_toTrigraph (paperGraph k) 2) huv hstep)

private lemma twinWidth_le_two_of_exists_redFree {k : Fin 112} {u v : Fin 6}
    (h : ∃ huv : u ≠ v,
      ∀ i j : Fin 5, ¬ ((paperGraph k).toTrigraph.contractFin u v huv).Red i j) :
    (paperGraph k).trigraphTww ≤ 2 :=
  let ⟨huv, hred⟩ := h
  twinWidth_le_two_of_redFree_contract huv hred

private lemma twinWidth_le_of_checkFinSeq {k : Fin 112} {d : ℕ} {steps : List (ℕ × ℕ)}
    (h : Trigraph.checkFinSeq (paperGraph k).toTrigraph d steps = true) :
    (paperGraph k).trigraphTww ≤ d :=
  SimpleGraph.trigraphTww_le_iff.mpr (Trigraph.hasContractionSeq_of_checkFinSeq h)

/-! ### Complete Six-Vertex Graph (`k = 0`) -/

/-- The enumerated graph `paperGraph 0` is the complete graph on `Fin 6`. -/
theorem paperGraph_0_eq_completeGraph : paperGraph 0 = SimpleGraph.completeGraph (Fin 6) := by
  have hall : ∀ a b : Fin 6, ((paperGraph 0).Adj a b ↔ a ≠ b) := by decide
  rw [SimpleGraph.completeGraph_eq_top]
  ext u v
  rw [SimpleGraph.top_adj]
  exact hall u v

/-- The complete six-vertex graph `paperGraph 0` has twin-width `0`. -/
theorem paperGraph_0_twinWidth_eq_zero : (paperGraph 0).trigraphTww = 0 := by
  rw [paperGraph_0_eq_completeGraph]
  exact completeGraph_twinWidth_zero

/-! ### Universal-Vertex Six-Vertex Graphs -/

/-- Vertex `1` is universal in `paperGraph 1`. -/
theorem paperGraph_1_isUniversal : (paperGraph 1).IsUniversal 1 := by decide

/-- Vertex `0` is universal in `paperGraph 2`. -/
theorem paperGraph_2_isUniversal : (paperGraph 2).IsUniversal 0 := by decide

/-- Vertex `2` is universal in `paperGraph 3`. -/
theorem paperGraph_3_isUniversal : (paperGraph 3).IsUniversal 2 := by decide

/-- Vertex `0` is universal in `paperGraph 4`. -/
theorem paperGraph_4_isUniversal : (paperGraph 4).IsUniversal 0 := by decide

/-- Vertex `1` is universal in `paperGraph 5`. -/
theorem paperGraph_5_isUniversal : (paperGraph 5).IsUniversal 1 := by decide

/-- Vertex `4` is universal in `paperGraph 6`. -/
theorem paperGraph_6_isUniversal : (paperGraph 6).IsUniversal 4 := by decide

/-- Vertex `0` is universal in `paperGraph 7`. -/
theorem paperGraph_7_isUniversal : (paperGraph 7).IsUniversal 0 := by decide

/-- Vertex `3` is universal in `paperGraph 9`. -/
theorem paperGraph_9_isUniversal : (paperGraph 9).IsUniversal 3 := by decide

/-- Vertex `3` is universal in `paperGraph 10`. -/
theorem paperGraph_10_isUniversal : (paperGraph 10).IsUniversal 3 := by decide

/-- Vertex `5` is universal in `paperGraph 11`. -/
theorem paperGraph_11_isUniversal : (paperGraph 11).IsUniversal 5 := by decide

/-- Vertex `2` is universal in `paperGraph 12`. -/
theorem paperGraph_12_isUniversal : (paperGraph 12).IsUniversal 2 := by decide

/-- Vertex `2` is universal in `paperGraph 15`. -/
theorem paperGraph_15_isUniversal : (paperGraph 15).IsUniversal 2 := by decide

/-- Vertex `3` is universal in `paperGraph 18`. -/
theorem paperGraph_18_isUniversal : (paperGraph 18).IsUniversal 3 := by decide

/-- Vertex `3` is universal in `paperGraph 24`. -/
theorem paperGraph_24_isUniversal : (paperGraph 24).IsUniversal 3 := by decide

/-- Vertex `0` is universal in `paperGraph 27`. -/
theorem paperGraph_27_isUniversal : (paperGraph 27).IsUniversal 0 := by decide

/-- Vertex `2` is universal in `paperGraph 36`. -/
theorem paperGraph_36_isUniversal : (paperGraph 36).IsUniversal 2 := by decide

/-- Vertex `2` is universal in `paperGraph 37`. -/
theorem paperGraph_37_isUniversal : (paperGraph 37).IsUniversal 2 := by decide

/-- Vertex `2` is universal in `paperGraph 42`. -/
theorem paperGraph_42_isUniversal : (paperGraph 42).IsUniversal 2 := by decide

/-! ### Red-Free Single-Contraction Reductions to Five Vertices -/

/-- Contracting vertices `0` and `3` in `paperGraph 8` produces no red edges. -/
theorem paperGraph_8_contractFin_redFree :
    ∃ huv : (0 : Fin 6) ≠ 3,
      ∀ i j : Fin 5, ¬ ((paperGraph 8).toTrigraph.contractFin 0 3 huv).Red i j :=
  ⟨by decide, by decide⟩

/-- Contracting vertices `0` and `1` in `paperGraph 13` produces no red edges. -/
theorem paperGraph_13_contractFin_redFree :
    ∃ huv : (0 : Fin 6) ≠ 1,
      ∀ i j : Fin 5, ¬ ((paperGraph 13).toTrigraph.contractFin 0 1 huv).Red i j :=
  ⟨by decide, by decide⟩

/-- Contracting vertices `1` and `3` in `paperGraph 16` produces no red edges. -/
theorem paperGraph_16_contractFin_redFree :
    ∃ huv : (1 : Fin 6) ≠ 3,
      ∀ i j : Fin 5, ¬ ((paperGraph 16).toTrigraph.contractFin 1 3 huv).Red i j :=
  ⟨by decide, by decide⟩

/-- Contracting vertices `4` and `5` in `paperGraph 17` produces no red edges. -/
theorem paperGraph_17_contractFin_redFree :
    ∃ huv : (4 : Fin 6) ≠ 5,
      ∀ i j : Fin 5, ¬ ((paperGraph 17).toTrigraph.contractFin 4 5 huv).Red i j :=
  ⟨by decide, by decide⟩

/-- Contracting vertices `4` and `5` in `paperGraph 19` produces no red edges. -/
theorem paperGraph_19_contractFin_redFree :
    ∃ huv : (4 : Fin 6) ≠ 5,
      ∀ i j : Fin 5, ¬ ((paperGraph 19).toTrigraph.contractFin 4 5 huv).Red i j :=
  ⟨by decide, by decide⟩

/-- Contracting vertices `4` and `5` in `paperGraph 20` produces no red edges. -/
theorem paperGraph_20_contractFin_redFree :
    ∃ huv : (4 : Fin 6) ≠ 5,
      ∀ i j : Fin 5, ¬ ((paperGraph 20).toTrigraph.contractFin 4 5 huv).Red i j :=
  ⟨by decide, by decide⟩

/-- Contracting vertices `1` and `3` in `paperGraph 22` produces no red edges. -/
theorem paperGraph_22_contractFin_redFree :
    ∃ huv : (1 : Fin 6) ≠ 3,
      ∀ i j : Fin 5, ¬ ((paperGraph 22).toTrigraph.contractFin 1 3 huv).Red i j :=
  ⟨by decide, by decide⟩

/-- Contracting vertices `4` and `5` in `paperGraph 25` produces no red edges. -/
theorem paperGraph_25_contractFin_redFree :
    ∃ huv : (4 : Fin 6) ≠ 5,
      ∀ i j : Fin 5, ¬ ((paperGraph 25).toTrigraph.contractFin 4 5 huv).Red i j :=
  ⟨by decide, by decide⟩

/-- Contracting vertices `1` and `3` in `paperGraph 28` produces no red edges. -/
theorem paperGraph_28_contractFin_redFree :
    ∃ huv : (1 : Fin 6) ≠ 3,
      ∀ i j : Fin 5, ¬ ((paperGraph 28).toTrigraph.contractFin 1 3 huv).Red i j :=
  ⟨by decide, by decide⟩

/-- Contracting vertices `4` and `5` in `paperGraph 30` produces no red edges. -/
theorem paperGraph_30_contractFin_redFree :
    ∃ huv : (4 : Fin 6) ≠ 5,
      ∀ i j : Fin 5, ¬ ((paperGraph 30).toTrigraph.contractFin 4 5 huv).Red i j :=
  ⟨by decide, by decide⟩

/-- Contracting vertices `1` and `3` in `paperGraph 31` produces no red edges. -/
theorem paperGraph_31_contractFin_redFree :
    ∃ huv : (1 : Fin 6) ≠ 3,
      ∀ i j : Fin 5, ¬ ((paperGraph 31).toTrigraph.contractFin 1 3 huv).Red i j :=
  ⟨by decide, by decide⟩

/-- Contracting vertices `3` and `5` in `paperGraph 33` produces no red edges. -/
theorem paperGraph_33_contractFin_redFree :
    ∃ huv : (3 : Fin 6) ≠ 5,
      ∀ i j : Fin 5, ¬ ((paperGraph 33).toTrigraph.contractFin 3 5 huv).Red i j :=
  ⟨by decide, by decide⟩

/-- Contracting vertices `2` and `4` in `paperGraph 34` produces no red edges. -/
theorem paperGraph_34_contractFin_redFree :
    ∃ huv : (2 : Fin 6) ≠ 4,
      ∀ i j : Fin 5, ¬ ((paperGraph 34).toTrigraph.contractFin 2 4 huv).Red i j :=
  ⟨by decide, by decide⟩

/-- Contracting vertices `1` and `2` in `paperGraph 35` produces no red edges. -/
theorem paperGraph_35_contractFin_redFree :
    ∃ huv : (1 : Fin 6) ≠ 2,
      ∀ i j : Fin 5, ¬ ((paperGraph 35).toTrigraph.contractFin 1 2 huv).Red i j :=
  ⟨by decide, by decide⟩

/-- Contracting vertices `1` and `3` in `paperGraph 38` produces no red edges. -/
theorem paperGraph_38_contractFin_redFree :
    ∃ huv : (1 : Fin 6) ≠ 3,
      ∀ i j : Fin 5, ¬ ((paperGraph 38).toTrigraph.contractFin 1 3 huv).Red i j :=
  ⟨by decide, by decide⟩

/-- Contracting vertices `3` and `5` in `paperGraph 44` produces no red edges. -/
theorem paperGraph_44_contractFin_redFree :
    ∃ huv : (3 : Fin 6) ≠ 5,
      ∀ i j : Fin 5, ¬ ((paperGraph 44).toTrigraph.contractFin 3 5 huv).Red i j :=
  ⟨by decide, by decide⟩

/-- Contracting vertices `0` and `4` in `paperGraph 48` produces no red edges. -/
theorem paperGraph_48_contractFin_redFree :
    ∃ huv : (0 : Fin 6) ≠ 4,
      ∀ i j : Fin 5, ¬ ((paperGraph 48).toTrigraph.contractFin 0 4 huv).Red i j :=
  ⟨by decide, by decide⟩

/-- Contracting vertices `3` and `5` in `paperGraph 49` produces no red edges. -/
theorem paperGraph_49_contractFin_redFree :
    ∃ huv : (3 : Fin 6) ≠ 5,
      ∀ i j : Fin 5, ¬ ((paperGraph 49).toTrigraph.contractFin 3 5 huv).Red i j :=
  ⟨by decide, by decide⟩

/-- Contracting vertices `1` and `3` in `paperGraph 51` produces no red edges. -/
theorem paperGraph_51_contractFin_redFree :
    ∃ huv : (1 : Fin 6) ≠ 3,
      ∀ i j : Fin 5, ¬ ((paperGraph 51).toTrigraph.contractFin 1 3 huv).Red i j :=
  ⟨by decide, by decide⟩

/-- Contracting vertices `4` and `5` in `paperGraph 52` produces no red edges. -/
theorem paperGraph_52_contractFin_redFree :
    ∃ huv : (4 : Fin 6) ≠ 5,
      ∀ i j : Fin 5, ¬ ((paperGraph 52).toTrigraph.contractFin 4 5 huv).Red i j :=
  ⟨by decide, by decide⟩

/-- Contracting vertices `4` and `5` in `paperGraph 54` produces no red edges. -/
theorem paperGraph_54_contractFin_redFree :
    ∃ huv : (4 : Fin 6) ≠ 5,
      ∀ i j : Fin 5, ¬ ((paperGraph 54).toTrigraph.contractFin 4 5 huv).Red i j :=
  ⟨by decide, by decide⟩

/-! ### Explicit Five-Step Contraction Sequences -/

/-- Verified `2`-contraction sequence trace `[(4, 5), (2, 3), (0, 1), (0, 2), (0, 1)]` for
`paperGraph 14`. -/
theorem paperGraph_14_checkFinSeq :
    Trigraph.checkFinSeq (paperGraph 14).toTrigraph 2
      [(4, 5), (2, 3), (0, 1), (0, 2), (0, 1)] = true := by
  decide

/-- Verified `2`-contraction sequence trace `[(1, 2), (0, 1), (1, 3), (0, 1), (0, 1)]` for
`paperGraph 21`. -/
theorem paperGraph_21_checkFinSeq :
    Trigraph.checkFinSeq (paperGraph 21).toTrigraph 2
      [(1, 2), (0, 1), (1, 3), (0, 1), (0, 1)] = true := by
  decide

/-- Verified `1`-contraction sequence trace `[(0, 3), (1, 2), (0, 3), (0, 2), (0, 1)]` for
`paperGraph 23`. -/
theorem paperGraph_23_checkFinSeq :
    Trigraph.checkFinSeq (paperGraph 23).toTrigraph 1
      [(0, 3), (1, 2), (0, 3), (0, 2), (0, 1)] = true := by
  decide

/-- The six-vertex graph `paperGraph 23` has twin-width at most `1`. -/
theorem paperGraph_23_twinWidth_le_one : (paperGraph 23).trigraphTww ≤ 1 :=
  twinWidth_le_of_checkFinSeq paperGraph_23_checkFinSeq

/-- Verified `2`-contraction sequence trace `[(3, 4), (1, 2), (1, 2), (0, 1), (0, 1)]` for
`paperGraph 26`. -/
theorem paperGraph_26_checkFinSeq :
    Trigraph.checkFinSeq (paperGraph 26).toTrigraph 2
      [(3, 4), (1, 2), (1, 2), (0, 1), (0, 1)] = true := by
  decide

/-- Verified `2`-contraction sequence trace `[(0, 1), (1, 4), (2, 3), (0, 1), (0, 1)]` for
`paperGraph 29`. -/
theorem paperGraph_29_checkFinSeq :
    Trigraph.checkFinSeq (paperGraph 29).toTrigraph 2
      [(0, 1), (1, 4), (2, 3), (0, 1), (0, 1)] = true := by
  decide

/-- Verified `1`-contraction sequence trace `[(1, 3), (3, 4), (2, 3), (1, 2), (0, 1)]` for
`paperGraph 32`. -/
theorem paperGraph_32_checkFinSeq :
    Trigraph.checkFinSeq (paperGraph 32).toTrigraph 1
      [(1, 3), (3, 4), (2, 3), (1, 2), (0, 1)] = true := by
  decide

/-- The six-vertex graph `paperGraph 32` has twin-width at most `1`. -/
theorem paperGraph_32_twinWidth_le_one : (paperGraph 32).trigraphTww ≤ 1 :=
  twinWidth_le_of_checkFinSeq paperGraph_32_checkFinSeq

/-- Verified `1`-contraction sequence trace `[(2, 4), (3, 4), (0, 1), (1, 2), (0, 1)]` for
`paperGraph 39`. -/
theorem paperGraph_39_checkFinSeq :
    Trigraph.checkFinSeq (paperGraph 39).toTrigraph 1
      [(2, 4), (3, 4), (0, 1), (1, 2), (0, 1)] = true := by
  decide

/-- The six-vertex graph `paperGraph 39` has twin-width at most `1`. -/
theorem paperGraph_39_twinWidth_le_one : (paperGraph 39).trigraphTww ≤ 1 :=
  twinWidth_le_of_checkFinSeq paperGraph_39_checkFinSeq

/-- Verified `2`-contraction sequence trace `[(0, 3), (3, 4), (1, 2), (0, 1), (0, 1)]` for
`paperGraph 40`. -/
theorem paperGraph_40_checkFinSeq :
    Trigraph.checkFinSeq (paperGraph 40).toTrigraph 2
      [(0, 3), (3, 4), (1, 2), (0, 1), (0, 1)] = true := by
  decide

/-- Verified `2`-contraction sequence trace `[(0, 1), (2, 4), (0, 2), (0, 1), (0, 1)]` for
`paperGraph 41`. -/
theorem paperGraph_41_checkFinSeq :
    Trigraph.checkFinSeq (paperGraph 41).toTrigraph 2
      [(0, 1), (2, 4), (0, 2), (0, 1), (0, 1)] = true := by
  decide

/-- Verified `1`-contraction sequence trace `[(1, 3), (0, 3), (1, 2), (0, 2), (0, 1)]` for
`paperGraph 43`. -/
theorem paperGraph_43_checkFinSeq :
    Trigraph.checkFinSeq (paperGraph 43).toTrigraph 1
      [(1, 3), (0, 3), (1, 2), (0, 2), (0, 1)] = true := by
  decide

/-- The six-vertex graph `paperGraph 43` has twin-width at most `1`. -/
theorem paperGraph_43_twinWidth_le_one : (paperGraph 43).trigraphTww ≤ 1 :=
  twinWidth_le_of_checkFinSeq paperGraph_43_checkFinSeq

/-- Verified `2`-contraction sequence trace `[(3, 4), (1, 2), (0, 2), (0, 1), (0, 1)]` for
`paperGraph 45`. -/
theorem paperGraph_45_checkFinSeq :
    Trigraph.checkFinSeq (paperGraph 45).toTrigraph 2
      [(3, 4), (1, 2), (0, 2), (0, 1), (0, 1)] = true := by
  decide

/-- Verified `2`-contraction sequence trace `[(1, 2), (2, 4), (1, 2), (0, 1), (0, 1)]` for
`paperGraph 46`. -/
theorem paperGraph_46_checkFinSeq :
    Trigraph.checkFinSeq (paperGraph 46).toTrigraph 2
      [(1, 2), (2, 4), (1, 2), (0, 1), (0, 1)] = true := by
  decide

/-- Verified `1`-contraction sequence trace `[(1, 3), (0, 2), (1, 3), (0, 2), (0, 1)]` for
`paperGraph 47`. -/
theorem paperGraph_47_checkFinSeq :
    Trigraph.checkFinSeq (paperGraph 47).toTrigraph 1
      [(1, 3), (0, 2), (1, 3), (0, 2), (0, 1)] = true := by
  decide

/-- The six-vertex graph `paperGraph 47` has twin-width at most `1`. -/
theorem paperGraph_47_twinWidth_le_one : (paperGraph 47).trigraphTww ≤ 1 :=
  twinWidth_le_of_checkFinSeq paperGraph_47_checkFinSeq

/-- Verified `2`-contraction sequence trace `[(0, 1), (2, 3), (0, 3), (0, 1), (0, 1)]` for
`paperGraph 50`. -/
theorem paperGraph_50_checkFinSeq :
    Trigraph.checkFinSeq (paperGraph 50).toTrigraph 2
      [(0, 1), (2, 3), (0, 3), (0, 1), (0, 1)] = true := by
  decide

/-- Verified `2`-contraction sequence trace `[(1, 3), (3, 4), (0, 2), (1, 2), (0, 1)]` for
`paperGraph 53`. -/
theorem paperGraph_53_checkFinSeq :
    Trigraph.checkFinSeq (paperGraph 53).toTrigraph 2
      [(1, 3), (3, 4), (0, 2), (1, 2), (0, 1)] = true := by
  decide

/-- Verified `1`-contraction sequence trace `[(1, 3), (3, 4), (2, 3), (1, 2), (0, 1)]` for
`paperGraph 55`. -/
theorem paperGraph_55_checkFinSeq :
    Trigraph.checkFinSeq (paperGraph 55).toTrigraph 1
      [(1, 3), (3, 4), (2, 3), (1, 2), (0, 1)] = true := by
  decide

/-- The six-vertex graph `paperGraph 55` has twin-width at most `1`. -/
theorem paperGraph_55_twinWidth_le_one : (paperGraph 55).trigraphTww ≤ 1 :=
  twinWidth_le_of_checkFinSeq paperGraph_55_checkFinSeq

/-! ### Combined Bound for Graphs 1–56 (`k.val < 56`) -/

/-- Every enumerated connected six-vertex graph `paperGraph k` with `k.val < 56` has twin-width at
most `2`. -/
theorem paperGraph_twinWidth_le_two_part1 (k : Fin 112) (hk : k.val < 56) :
    (paperGraph k).trigraphTww ≤ 2 := by
  rcases k with ⟨i, hi⟩
  match i, hi, hk with
  | 0, _, _ => exact paperGraph_0_twinWidth_eq_zero.le.trans (Nat.zero_le 2)
  | 1, _, _ => exact twinWidth_le_two_of_isUniversal paperGraph_1_isUniversal
  | 2, _, _ => exact twinWidth_le_two_of_isUniversal paperGraph_2_isUniversal
  | 3, _, _ => exact twinWidth_le_two_of_isUniversal paperGraph_3_isUniversal
  | 4, _, _ => exact twinWidth_le_two_of_isUniversal paperGraph_4_isUniversal
  | 5, _, _ => exact twinWidth_le_two_of_isUniversal paperGraph_5_isUniversal
  | 6, _, _ => exact twinWidth_le_two_of_isUniversal paperGraph_6_isUniversal
  | 7, _, _ => exact twinWidth_le_two_of_isUniversal paperGraph_7_isUniversal
  | 8, _, _ => exact twinWidth_le_two_of_exists_redFree paperGraph_8_contractFin_redFree
  | 9, _, _ => exact twinWidth_le_two_of_isUniversal paperGraph_9_isUniversal
  | 10, _, _ => exact twinWidth_le_two_of_isUniversal paperGraph_10_isUniversal
  | 11, _, _ => exact twinWidth_le_two_of_isUniversal paperGraph_11_isUniversal
  | 12, _, _ => exact twinWidth_le_two_of_isUniversal paperGraph_12_isUniversal
  | 13, _, _ => exact twinWidth_le_two_of_exists_redFree paperGraph_13_contractFin_redFree
  | 14, _, _ => exact twinWidth_le_of_checkFinSeq paperGraph_14_checkFinSeq
  | 15, _, _ => exact twinWidth_le_two_of_isUniversal paperGraph_15_isUniversal
  | 16, _, _ => exact twinWidth_le_two_of_exists_redFree paperGraph_16_contractFin_redFree
  | 17, _, _ => exact twinWidth_le_two_of_exists_redFree paperGraph_17_contractFin_redFree
  | 18, _, _ => exact twinWidth_le_two_of_isUniversal paperGraph_18_isUniversal
  | 19, _, _ => exact twinWidth_le_two_of_exists_redFree paperGraph_19_contractFin_redFree
  | 20, _, _ => exact twinWidth_le_two_of_exists_redFree paperGraph_20_contractFin_redFree
  | 21, _, _ => exact twinWidth_le_of_checkFinSeq paperGraph_21_checkFinSeq
  | 22, _, _ => exact twinWidth_le_two_of_exists_redFree paperGraph_22_contractFin_redFree
  | 23, _, _ => exact paperGraph_23_twinWidth_le_one.trans (Nat.le_succ 1)
  | 24, _, _ => exact twinWidth_le_two_of_isUniversal paperGraph_24_isUniversal
  | 25, _, _ => exact twinWidth_le_two_of_exists_redFree paperGraph_25_contractFin_redFree
  | 26, _, _ => exact twinWidth_le_of_checkFinSeq paperGraph_26_checkFinSeq
  | 27, _, _ => exact twinWidth_le_two_of_isUniversal paperGraph_27_isUniversal
  | 28, _, _ => exact twinWidth_le_two_of_exists_redFree paperGraph_28_contractFin_redFree
  | 29, _, _ => exact twinWidth_le_of_checkFinSeq paperGraph_29_checkFinSeq
  | 30, _, _ => exact twinWidth_le_two_of_exists_redFree paperGraph_30_contractFin_redFree
  | 31, _, _ => exact twinWidth_le_two_of_exists_redFree paperGraph_31_contractFin_redFree
  | 32, _, _ => exact paperGraph_32_twinWidth_le_one.trans (Nat.le_succ 1)
  | 33, _, _ => exact twinWidth_le_two_of_exists_redFree paperGraph_33_contractFin_redFree
  | 34, _, _ => exact twinWidth_le_two_of_exists_redFree paperGraph_34_contractFin_redFree
  | 35, _, _ => exact twinWidth_le_two_of_exists_redFree paperGraph_35_contractFin_redFree
  | 36, _, _ => exact twinWidth_le_two_of_isUniversal paperGraph_36_isUniversal
  | 37, _, _ => exact twinWidth_le_two_of_isUniversal paperGraph_37_isUniversal
  | 38, _, _ => exact twinWidth_le_two_of_exists_redFree paperGraph_38_contractFin_redFree
  | 39, _, _ => exact paperGraph_39_twinWidth_le_one.trans (Nat.le_succ 1)
  | 40, _, _ => exact twinWidth_le_of_checkFinSeq paperGraph_40_checkFinSeq
  | 41, _, _ => exact twinWidth_le_of_checkFinSeq paperGraph_41_checkFinSeq
  | 42, _, _ => exact twinWidth_le_two_of_isUniversal paperGraph_42_isUniversal
  | 43, _, _ => exact paperGraph_43_twinWidth_le_one.trans (Nat.le_succ 1)
  | 44, _, _ => exact twinWidth_le_two_of_exists_redFree paperGraph_44_contractFin_redFree
  | 45, _, _ => exact twinWidth_le_of_checkFinSeq paperGraph_45_checkFinSeq
  | 46, _, _ => exact twinWidth_le_of_checkFinSeq paperGraph_46_checkFinSeq
  | 47, _, _ => exact paperGraph_47_twinWidth_le_one.trans (Nat.le_succ 1)
  | 48, _, _ => exact twinWidth_le_two_of_exists_redFree paperGraph_48_contractFin_redFree
  | 49, _, _ => exact twinWidth_le_two_of_exists_redFree paperGraph_49_contractFin_redFree
  | 50, _, _ => exact twinWidth_le_of_checkFinSeq paperGraph_50_checkFinSeq
  | 51, _, _ => exact twinWidth_le_two_of_exists_redFree paperGraph_51_contractFin_redFree
  | 52, _, _ => exact twinWidth_le_two_of_exists_redFree paperGraph_52_contractFin_redFree
  | 53, _, _ => exact twinWidth_le_of_checkFinSeq paperGraph_53_checkFinSeq
  | 54, _, _ => exact twinWidth_le_two_of_exists_redFree paperGraph_54_contractFin_redFree
  | 55, _, _ => exact paperGraph_55_twinWidth_le_one.trans (Nat.le_succ 1)
  | n + 56, _, hk =>
    change n + 56 < 56 at hk
    omega

end Papers.arxiv_2309_05297
