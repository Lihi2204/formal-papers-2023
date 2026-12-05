module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Mantas Ališauskas, Giedrius
   Alkauskas, Valdas Dičiūnas, "Full Grid Lattice Polygons with Maximal Sum of Squares of
   Edge-Lengths", arXiv:2311.03011, https://arxiv.org/abs/2311.03011. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03011.ProperLowerBoundChains

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proper $\theta = 1/2$ Comb Boundary: Region Separation and Non-Crossing

Proves that every boundary edge of `properHalfVertices n` (`12 ≤ n`) stays outside the interior
strip region (`properHalfBoundary_edges_region`) and that no two boundary edges cross strictly in
their interiors (`properHalfBoundary_edges_nocross`).

## Main declarations

* `Papers.arxiv_2311_03011.properHalfBoundary_edges_region`: boundary edges satisfy `y ≤ 6`,
  `n - 4 ≤ y`, or `2 * k + 1 ≤ x`.
* `Papers.arxiv_2311_03011.properHalfBoundary_edges_nocross`: no two edges of the closed boundary
  chain cross strictly in their interiors.

## Source correspondence

* `full-grid.tex` Section 4 (`\section{The second sequence}`,
  lines 334–339).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_03011

private def edgesL : List (ℤ × ℤ) → List ((ℤ × ℤ) × (ℤ × ℤ))
  | [] => []
  | [_] => []
  | a :: b :: xs => (a, b) :: edgesL (b :: xs)

private lemma edgesL_eq : ∀ xs : List (ℤ × ℤ), edgesL xs = chainEdges xs
  | [] => by simp [edgesL]
  | [_] => by simp [edgesL]
  | a :: b :: xs => by simp [edgesL, edgesL_eq (b :: xs)]

private lemma chainEdges_append_split {A B : List (ℤ × ℤ)} (hA : A ≠ []) (hB : B ≠ [])
    {e : (ℤ × ℤ) × (ℤ × ℤ)} (he : e ∈ chainEdges (A ++ B)) :
    e ∈ chainEdges A ∨ e = (A.getLast hA, B.head hB) ∨ e ∈ chainEdges B := by
  rw [chainEdges_append A B hA hB] at he
  simp only [List.mem_append, List.mem_singleton] at he
  rcases he with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

private lemma shiftPt_chainEdges_mem {a b : ℤ} {T : List (ℤ × ℤ)} {e : (ℤ × ℤ) × (ℤ × ℤ)}
    (he : e ∈ chainEdges T) :
    (shiftPt a b e.1, shiftPt a b e.2) ∈ chainEdges (shiftList a b T) := by
  rw [chainEdges_shiftList]
  exact List.mem_map_of_mem he

private lemma shiftPt_pair_mem {a b c d dx dy : ℤ} {T : List (ℤ × ℤ)}
    {e' : (ℤ × ℤ) × (ℤ × ℤ)} (hdx : a - c = dx) (hdy : b - d = dy)
    (hq : ((e'.1.1 + dx, e'.1.2 + dy), (e'.2.1 + dx, e'.2.2 + dy)) ∈ edgesL T) :
    (shiftPt a b e'.1, shiftPt a b e'.2) ∈ chainEdges (shiftList c d T) := by
  rw [edgesL_eq] at hq
  have h1 := shiftPt_chainEdges_mem (a := c) (b := d) hq
  convert h1 using 2 <;> ext <;> simp [shiftPt_def] <;> omega

private lemma shiftPt_pair_mem_zero {a b dx dy : ℤ} {T : List (ℤ × ℤ)}
    {e' : (ℤ × ℤ) × (ℤ × ℤ)} (hdx : a = dx) (hdy : b = dy)
    (hq : ((e'.1.1 + dx, e'.1.2 + dy), (e'.2.1 + dx, e'.2.2 + dy)) ∈ edgesL T) :
    (shiftPt a b e'.1, shiftPt a b e'.2) ∈ chainEdges T := by
  rw [edgesL_eq] at hq
  convert hq using 2 <;> ext <;> simp [shiftPt_def] <;> omega

/-! ### Tight overlap edge decompositions for periodic boundary strips -/

private lemma botH4_tight {n : ℕ} (hn : 12 ≤ n) {e : (ℤ × ℤ) × (ℤ × ℤ)}
    (he : e ∈ chainEdges (properHalfBotH4 n)) :
    e ∈ chainEdges tplBL ∨ e ∈ chainEdges (shiftList (properHalfK n) 0 tplMB) ∨
      (3 ≤ e.1.1 ∧ 3 ≤ e.2.1 ∧
        e.1.1 ≤ (properHalfK n : ℤ) - 2 ∧ e.2.1 ≤ (properHalfK n : ℤ) - 2) := by
  have hk := (properHalfK_spec hn).1
  rw [botH4_eq_periodic] at he
  obtain ⟨i, hi, hei⟩ := periodicChain_edges_in (by omega : 2 ≤ properHalfK n - 3)
    (by rw [tileBotH4_def]; simp) he
  rw [chainEdges_shiftList, List.mem_map] at hei
  rcases hei with ⟨e', he', rfl⟩
  rcases chainEdges_append_split (by rw [tileBotH4_def]; simp)
      (by rw [shiftList_def, tileBotH4_def]; simp) he' with h1 | rfl | h2
  · rw [← edgesL_eq] at h1
    by_cases hi0 : i = 0
    · left
      have hdec : ∀ q ∈ edgesL tileBotH4,
          ((q.1.1 + 2, q.1.2 + 0), (q.2.1 + 2, q.2.2 + 0)) ∈ edgesL tplBL := by
        rw [tileBotH4_def, tplBL_def]; decide
      exact shiftPt_pair_mem_zero (by subst hi0; simp) rfl (hdec e' h1)
    · right; right
      have hb : ∀ q ∈ edgesL tileBotH4, 0 ≤ q.1.1 ∧ q.1.1 ≤ 1 ∧ 0 ≤ q.2.1 ∧ q.2.1 ≤ 1 := by
        rw [tileBotH4_def]; decide
      have h := hb e' h1
      simp only [shiftPt_def]; omega
  · have hbr : (tileBotH4.getLast (by rw [tileBotH4_def]; simp),
        (shiftList 1 0 tileBotH4).head (by rw [shiftList_def, tileBotH4_def]; simp)) =
        ((1, 3), (2, 1)) := by
      simp [tileBotH4_def, shiftList_def, shiftPt_def]
    rw [hbr]
    by_cases him : i + 2 = properHalfK n - 3
    · right; left
      have hmem : (((1 : ℤ) + (-3), (3 : ℤ) + 0), ((2 : ℤ) + (-3), (1 : ℤ) + 0)) ∈
          edgesL tplMB := by
        rw [tplMB_def]; decide
      exact shiftPt_pair_mem (by omega) rfl hmem
    · right; right; simp only [shiftPt_def]; omega
  · rw [chainEdges_shiftList, List.mem_map] at h2
    rcases h2 with ⟨e'', he'', rfl⟩
    rw [← edgesL_eq] at he''
    by_cases him : i + 2 = properHalfK n - 3
    · right; left
      have hdec : ∀ q ∈ edgesL tileBotH4,
          ((q.1.1 + (-2), q.1.2 + 0), (q.2.1 + (-2), q.2.2 + 0)) ∈ edgesL tplMB := by
        rw [tileBotH4_def, tplMB_def]; decide
      have h := shiftPt_pair_mem (a := 2 + (i : ℤ) * 1 + 1) (b := 0)
        (c := (properHalfK n : ℤ)) (d := 0) (by omega) rfl (hdec e'' he'')
      convert h using 2 <;> ext <;> simp [shiftPt_def] <;> ring
    · right; right
      have hb : ∀ q ∈ edgesL tileBotH4, 0 ≤ q.1.1 ∧ q.1.1 ≤ 1 ∧ 0 ≤ q.2.1 ∧ q.2.1 ≤ 1 := by
        rw [tileBotH4_def]; decide
      have h := hb e'' he''
      simp only [shiftPt_def]; omega

private lemma botH5_tight {n : ℕ} (hn : 12 ≤ n) {e : (ℤ × ℤ) × (ℤ × ℤ)}
    (he : e ∈ chainEdges (properHalfBotH5 n)) :
    e ∈ chainEdges (shiftList (properHalfK n) 0 tplMB) ∨
      e ∈ chainEdges (bPieceList n .tplBR) ∨
      ((properHalfK n : ℤ) + 2 ≤ e.1.1 ∧ (properHalfK n : ℤ) + 2 ≤ e.2.1 ∧
        e.1.1 ≤ 2 * (properHalfK n : ℤ) - 1 ∧ e.2.1 ≤ 2 * (properHalfK n : ℤ) - 1) := by
  have hk := (properHalfK_spec hn).1
  rw [botH5_eq_periodic] at he
  obtain ⟨i, hi, hei⟩ := periodicChain_edges_in (by omega : 2 ≤ properHalfK n - 1)
    (by rw [tileBotH5_def]; simp) he
  rw [chainEdges_shiftList, List.mem_map] at hei
  rcases hei with ⟨e', he', rfl⟩
  rcases chainEdges_append_split (by rw [tileBotH5_def]; simp)
      (by rw [shiftList_def, tileBotH5_def]; simp) he' with h1 | rfl | h2
  · rw [← edgesL_eq] at h1
    by_cases hi0 : i = 0
    · left
      have hdec : ∀ q ∈ edgesL tileBotH5,
          ((q.1.1 + 1, q.1.2 + 0), (q.2.1 + 1, q.2.2 + 0)) ∈ edgesL tplMB := by
        rw [tileBotH5_def, tplMB_def]; decide
      exact shiftPt_pair_mem (by subst hi0; simp) rfl (hdec e' h1)
    · right; right
      have hb : ∀ q ∈ edgesL tileBotH5, 0 ≤ q.1.1 ∧ q.1.1 ≤ 1 ∧ 0 ≤ q.2.1 ∧ q.2.1 ≤ 1 := by
        rw [tileBotH5_def]; decide
      have h := hb e' h1
      simp only [shiftPt_def]; omega
  · have hbr : (tileBotH5.getLast (by rw [tileBotH5_def]; simp),
        (shiftList 1 0 tileBotH5).head (by rw [shiftList_def, tileBotH5_def]; simp)) =
        ((1, 4), (2, 1)) := by
      simp [tileBotH5_def, shiftList_def, shiftPt_def]
    rw [hbr]
    by_cases him : i + 2 = properHalfK n - 1
    · right; left
      rw [bPieceList_def]; dsimp only
      by_cases heven : n % 2 = 0 <;> simp only [heven, ↓reduceIte]
      · have hmem : (((1 : ℤ) + (-2), (4 : ℤ) + 0), ((2 : ℤ) + (-2), (1 : ℤ) + 0)) ∈
            edgesL tplBRe := by
          rw [tplBRe_def]; decide
        exact shiftPt_pair_mem (a := ((properHalfK n : ℤ) + 1) + (i : ℤ) * 1)
          (b := 0 + (i : ℤ) * 0) (c := 2 * (properHalfK n : ℤ)) (d := 0)
          (dx := -2) (dy := 0) (e' := ((1, 4), (2, 1))) (by omega) (by ring) hmem
      · have hmem : (((1 : ℤ) + (-2), (4 : ℤ) + 0), ((2 : ℤ) + (-2), (1 : ℤ) + 0)) ∈
            edgesL tplBRo := by
          rw [tplBRo_def]; decide
        exact shiftPt_pair_mem (a := ((properHalfK n : ℤ) + 1) + (i : ℤ) * 1)
          (b := 0 + (i : ℤ) * 0) (c := 2 * (properHalfK n : ℤ)) (d := 0)
          (dx := -2) (dy := 0) (e' := ((1, 4), (2, 1))) (by omega) (by ring) hmem
    · right; right; simp only [shiftPt_def]; omega
  · rw [chainEdges_shiftList, List.mem_map] at h2
    rcases h2 with ⟨e'', he'', rfl⟩
    rw [← edgesL_eq] at he''
    by_cases him : i + 2 = properHalfK n - 1
    · right; left
      rw [bPieceList_def]; dsimp only
      by_cases heven : n % 2 = 0 <;> simp only [heven, ↓reduceIte]
      · have hdec : ∀ q ∈ edgesL tileBotH5,
            ((q.1.1 + (-1), q.1.2 + 0), (q.2.1 + (-1), q.2.2 + 0)) ∈ edgesL tplBRe := by
          rw [tileBotH5_def, tplBRe_def]; decide
        have h := shiftPt_pair_mem (a := ((properHalfK n : ℤ) + 1) + (i : ℤ) * 1 + 1) (b := 0)
          (c := 2 * (properHalfK n : ℤ)) (d := 0) (dx := -1) (dy := 0)
          (by omega) (by ring) (hdec e'' he'')
        convert h using 2 <;> ext <;> simp [shiftPt_def] <;> ring
      · have hdec : ∀ q ∈ edgesL tileBotH5,
            ((q.1.1 + (-1), q.1.2 + 0), (q.2.1 + (-1), q.2.2 + 0)) ∈ edgesL tplBRo := by
          rw [tileBotH5_def, tplBRo_def]; decide
        have h := shiftPt_pair_mem (a := ((properHalfK n : ℤ) + 1) + (i : ℤ) * 1 + 1) (b := 0)
          (c := 2 * (properHalfK n : ℤ)) (d := 0) (dx := -1) (dy := 0)
          (by omega) (by ring) (hdec e'' he'')
        convert h using 2 <;> ext <;> simp [shiftPt_def] <;> ring
    · right; right
      have hb : ∀ q ∈ edgesL tileBotH5, 0 ≤ q.1.1 ∧ q.1.1 ≤ 1 ∧ 0 ≤ q.2.1 ∧ q.2.1 ≤ 1 := by
        rw [tileBotH5_def]; decide
      have h := hb e'' he''
      simp only [shiftPt_def]; omega

private lemma rightO_tight {n : ℕ} (hn : 12 ≤ n) (ho : n % 2 ≠ 0) {e : (ℤ × ℤ) × (ℤ × ℤ)}
    (he : e ∈ chainEdges (properHalfRight n)) :
    e ∈ chainEdges (bPieceList n .tplBR) ∨
      e ∈ chainEdges (bPieceList n .tplTR) ∨
      (7 ≤ e.1.2 ∧ 7 ≤ e.2.2 ∧ e.1.2 ≤ (n : ℤ) - 5 ∧ e.2.2 ≤ (n : ℤ) - 5) := by
  have hm2 : 2 ≤ (n - 9) / 2 := by omega
  rw [rightO_eq_periodic ho] at he
  obtain ⟨i, hi, hei⟩ := periodicChain_edges_in hm2 (by rw [tileRightO_def]; simp) he
  rw [chainEdges_shiftList, List.mem_map] at hei
  rcases hei with ⟨e', he', rfl⟩
  rcases chainEdges_append_split (by rw [tileRightO_def]; simp)
      (by rw [shiftList_def, tileRightO_def]; simp) he' with h1 | rfl | h2
  · rw [← edgesL_eq] at h1
    by_cases hi0 : i = 0
    · left
      rw [bPieceList_def]; dsimp only; simp only [ho, ↓reduceIte]
      have hdec : ∀ q ∈ edgesL tileRightO,
          ((q.1.1 + 0, q.1.2 + 6), (q.2.1 + 0, q.2.2 + 6)) ∈ edgesL tplBRo := by
        rw [tileRightO_def, tplBRo_def]; decide
      exact shiftPt_pair_mem (c := 2 * (properHalfK n : ℤ)) (d := 0) (dx := 0) (dy := 6)
        (by ring) (by subst hi0; ring) (hdec e' h1)
    · right; right
      have hb : ∀ q ∈ edgesL tileRightO, 0 ≤ q.1.2 ∧ q.1.2 ≤ 1 ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ 1 := by
        rw [tileRightO_def]; decide
      have h := hb e' h1
      simp only [shiftPt_def]; omega
  · have hbr : (tileRightO.getLast (by rw [tileRightO_def]; simp),
        (shiftList 0 2 tileRightO).head (by rw [shiftList_def, tileRightO_def]; simp)) =
        ((3, 1), (1, 2)) := by
      simp [tileRightO_def, shiftList_def, shiftPt_def]
    rw [hbr]
    right; right; simp only [shiftPt_def]; omega
  · rw [chainEdges_shiftList, List.mem_map] at h2
    rcases h2 with ⟨e'', he'', rfl⟩
    rw [← edgesL_eq] at he''
    by_cases him : i + 2 = (n - 9) / 2
    · right; left
      rw [bPieceList_def]; dsimp only; simp only [ho, ↓reduceIte]
      have hdec : ∀ q ∈ edgesL tileRightO,
          ((q.1.1 + 0, q.1.2 + (-1)), (q.2.1 + 0, q.2.2 + (-1))) ∈ edgesL tplTRo := by
        rw [tileRightO_def, tplTRo_def]; decide
      have h := shiftPt_pair_mem (a := 2 * (properHalfK n : ℤ))
        (b := 6 + (i : ℤ) * 2 + 2) (c := 2 * (properHalfK n : ℤ)) (d := (n : ℤ) - 4)
        (dx := 0) (dy := -1) (by ring) (by omega) (hdec e'' he'')
      convert h using 2 <;> ext <;> simp [shiftPt_def] <;> ring
    · right; right
      have hb : ∀ q ∈ edgesL tileRightO, 0 ≤ q.1.2 ∧ q.1.2 ≤ 1 ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ 1 := by
        rw [tileRightO_def]; decide
      have h := hb e'' he''
      simp only [shiftPt_def]; omega

private lemma topH5_tight {n : ℕ} (hn : 12 ≤ n) {e : (ℤ × ℤ) × (ℤ × ℤ)}
    (he : e ∈ chainEdges (properHalfTopH5 n)) :
    e ∈ chainEdges (bPieceList n .tplTR) ∨
      e ∈ chainEdges (shiftList (properHalfK n) ((n : ℤ) - 4) tplMTA) ∨
      ((properHalfK n : ℤ) + 2 ≤ e.1.1 ∧ (properHalfK n : ℤ) + 2 ≤ e.2.1 ∧
        e.1.1 ≤ 2 * (properHalfK n : ℤ) - 1 ∧ e.2.1 ≤ 2 * (properHalfK n : ℤ) - 1) := by
  have hk := (properHalfK_spec hn).1
  rw [topH5_eq_periodic] at he
  obtain ⟨i, hi, hei⟩ := periodicChain_edges_in (by omega : 2 ≤ properHalfK n - 1)
    (by rw [tileTopH5_def]; simp) he
  rw [chainEdges_shiftList, List.mem_map] at hei
  rcases hei with ⟨e', he', rfl⟩
  rcases chainEdges_append_split (by rw [tileTopH5_def]; simp)
      (by rw [shiftList_def, tileTopH5_def]; simp) he' with h1 | rfl | h2
  · rw [← edgesL_eq] at h1
    by_cases hi0 : i = 0
    · left
      rw [bPieceList_def]; dsimp only
      by_cases heven : n % 2 = 0 <;> simp only [heven, ↓reduceIte]
      · have hdec : ∀ q ∈ edgesL tileTopH5,
            ((q.1.1 + (-1), q.1.2 + 0), (q.2.1 + (-1), q.2.2 + 0)) ∈ edgesL tplTRe := by
          rw [tileTopH5_def, tplTRe_def]; decide
        exact shiftPt_pair_mem (c := 2 * (properHalfK n : ℤ)) (d := (n : ℤ) - 4)
          (dx := -1) (dy := 0) (by subst hi0; ring) (by ring) (hdec e' h1)
      · have hdec : ∀ q ∈ edgesL tileTopH5,
            ((q.1.1 + (-1), q.1.2 + 0), (q.2.1 + (-1), q.2.2 + 0)) ∈ edgesL tplTRo := by
          rw [tileTopH5_def, tplTRo_def]; decide
        exact shiftPt_pair_mem (c := 2 * (properHalfK n : ℤ)) (d := (n : ℤ) - 4)
          (dx := -1) (dy := 0) (by subst hi0; ring) (by ring) (hdec e' h1)
    · right; right
      have hb : ∀ q ∈ edgesL tileTopH5, 0 ≤ q.1.1 ∧ q.1.1 ≤ 1 ∧ 0 ≤ q.2.1 ∧ q.2.1 ≤ 1 := by
        rw [tileTopH5_def]; decide
      have h := hb e' h1
      simp only [shiftPt_def]; omega
  · have hbr : (tileTopH5.getLast (by rw [tileTopH5_def]; simp),
        (shiftList (-1) 0 tileTopH5).head (by rw [shiftList_def, tileTopH5_def]; simp)) =
        ((0, 1), (-1, 4)) := by
      simp [tileTopH5_def, shiftList_def, shiftPt_def]
    rw [hbr]
    by_cases him : i + 2 = properHalfK n - 1
    · right; left
      have hmem : (((0 : ℤ) + 2, (1 : ℤ) + 0), ((-1 : ℤ) + 2, (4 : ℤ) + 0)) ∈ edgesL tplMTA := by
        rw [tplMTA_def]; decide
      exact shiftPt_pair_mem (c := (properHalfK n : ℤ)) (d := (n : ℤ) - 4)
        (dx := 2) (dy := 0) (by omega) (by ring) hmem
    · right; right; simp only [shiftPt_def]; omega
  · rw [chainEdges_shiftList, List.mem_map] at h2
    rcases h2 with ⟨e'', he'', rfl⟩
    rw [← edgesL_eq] at he''
    by_cases him : i + 2 = properHalfK n - 1
    · right; left
      have hdec : ∀ q ∈ edgesL tileTopH5,
          ((q.1.1 + 1, q.1.2 + 0), (q.2.1 + 1, q.2.2 + 0)) ∈ edgesL tplMTA := by
        rw [tileTopH5_def, tplMTA_def]; decide
      have h := shiftPt_pair_mem (a := (2 * (properHalfK n : ℤ) - 1) + (i : ℤ) * (-1) - 1)
        (b := (n : ℤ) - 4) (c := (properHalfK n : ℤ)) (d := (n : ℤ) - 4)
        (dx := 1) (dy := 0) (by omega) (by ring) (hdec e'' he'')
      convert h using 2 <;> ext <;> simp [shiftPt_def] <;> ring
    · right; right
      have hb : ∀ q ∈ edgesL tileTopH5, 0 ≤ q.1.1 ∧ q.1.1 ≤ 1 ∧ 0 ≤ q.2.1 ∧ q.2.1 ≤ 1 := by
        rw [tileTopH5_def]; decide
      have h := hb e'' he''
      simp only [shiftPt_def]; omega

/-! ### Affine bounding boxes and box-separation checker -/

private def bpAff (ev : Bool) : BPiece → (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)
  | .botSaw => ((0, 3), (1, 0), (0, 5), (0, 6))
  | .tplBL => ((0, 1), (0, 3), (0, 1), (0, 6))
  | .botH4 => ((0, 2), (1, -1), (0, 1), (0, 4))
  | .tplMB => ((1, -2), (1, 2), (0, 1), (0, 5))
  | .botH5 => ((1, 1), (2, 0), (0, 1), (0, 5))
  | .tplBR => if ev then ((2, -1), (2, 2), (0, 1), (0, 6))
      else ((2, -1), (2, 3), (0, 1), (0, 7))
  | .right => if ev then ((2, 1), (2, 2), (0, 6), (2, -2))
      else ((2, 1), (2, 3), (0, 6), (2, -1))
  | .tplTR => if ev then ((2, -1), (2, 2), (2, -2), (2, 2))
      else ((2, -1), (2, 3), (2, -2), (2, 3))
  | .topH5 => if ev then ((1, 1), (2, 0), (2, -2), (2, 2))
      else ((1, 1), (2, 0), (2, -1), (2, 3))
  | .tplMTA => if ev then ((1, -1), (1, 2), (2, -2), (2, 2))
      else ((1, -1), (1, 2), (2, -1), (2, 3))
  | .topSawHi => if ev then ((0, 3), (1, -1), (2, 1), (2, 2))
      else ((0, 3), (1, -1), (2, 2), (2, 3))
  | .tplTL => if ev then ((0, 1), (0, 3), (2, -1), (2, 2))
      else ((0, 1), (0, 3), (2, 0), (2, 3))
  | .topSawLo => if ev then ((0, 3), (1, -1), (2, -1), (2, 0))
      else ((0, 3), (1, -1), (2, 0), (2, 1))
  | .tplMTB => if ev then ((1, -1), (1, 1), (2, -2), (2, 1))
      else ((1, -1), (1, 1), (2, -1), (2, 2))

private def evalAff (k : ℤ) (c : ℤ × ℤ) : ℤ := c.1 * k + c.2

private def bpXMin (n : ℕ) (p : BPiece) : ℤ :=
  evalAff (properHalfK n) (bpAff (decide (n % 2 = 0)) p).1

private def bpXMax (n : ℕ) (p : BPiece) : ℤ :=
  evalAff (properHalfK n) (bpAff (decide (n % 2 = 0)) p).2.1

private def bpYMin (n : ℕ) (p : BPiece) : ℤ :=
  evalAff (properHalfK n) (bpAff (decide (n % 2 = 0)) p).2.2.1

private def bpYMax (n : ℕ) (p : BPiece) : ℤ :=
  evalAff (properHalfK n) (bpAff (decide (n % 2 = 0)) p).2.2.2

private def affLe5 (u v : ℤ × ℤ) : Bool :=
  decide (u.1 ≤ v.1) && decide (u.1 * 5 + u.2 ≤ v.1 * 5 + v.2)

private lemma affLe5_sound {u v : ℤ × ℤ} {k : ℤ} (hk : 5 ≤ k) (h : affLe5 u v = true) :
    evalAff k u ≤ evalAff k v := by
  simp only [affLe5, Bool.and_eq_true, decide_eq_true_eq] at h
  have hprod : 0 ≤ (v.1 - u.1) * (k - 5) := mul_nonneg (by omega) (by omega)
  simp only [evalAff]; linarith

private def sepAffB (ev : Bool) (p q : BPiece) : Bool :=
  let b1 := bpAff ev p
  let b2 := bpAff ev q
  affLe5 b1.2.1 b2.1 || affLe5 b2.2.1 b1.1 ||
    affLe5 b1.2.2.2 b2.2.2.1 || affLe5 b2.2.2.2 b1.2.2.1

private lemma bPiece_mem_box {n : ℕ} (hn : 12 ≤ n) (p : BPiece) {q : ℤ × ℤ}
    (hq : q ∈ bPieceList n p) :
    bpXMin n p ≤ q.1 ∧ q.1 ≤ bpXMax n p ∧ bpYMin n p ≤ q.2 ∧ q.2 ≤ bpYMax n p := by
  have hk := properHalfK_spec hn
  have hm : (n : ℤ) = 2 * (properHalfK n : ℤ) + 2 + (n % 2 : ℕ) := by exact_mod_cast hk.2.symm
  rw [bPieceList_def] at hq
  cases p <;> dsimp only at hq
  · have h := botSaw_mem_spec hn hq
    simp [bpXMin, bpXMax, bpYMin, bpYMax, evalAff, bpAff]; omega
  · have h : ∀ z ∈ tplBL, 1 ≤ z.1 ∧ z.1 ≤ 3 ∧ 1 ≤ z.2 ∧ z.2 ≤ 6 := by rw [tplBL_def]; decide
    have h' := h q hq
    simp [bpXMin, bpXMax, bpYMin, bpYMax, evalAff, bpAff]; omega
  · rcases botH4_mem_spec hn hq with h | h <;>
      · simp [bpXMin, bpXMax, bpYMin, bpYMax, evalAff, bpAff]; omega
  · rw [mem_shiftList_iff] at hq
    have h : ∀ z ∈ tplMB, -2 ≤ z.1 ∧ z.1 ≤ 2 ∧ 1 ≤ z.2 ∧ z.2 ≤ 5 := by rw [tplMB_def]; decide
    have h' := h _ hq
    simp [bpXMin, bpXMax, bpYMin, bpYMax, evalAff, bpAff]; omega
  · rcases botH5_mem_spec hn hq with h | h <;>
      · simp [bpXMin, bpXMax, bpYMin, bpYMax, evalAff, bpAff]; omega
  · by_cases he : n % 2 = 0 <;> simp only [he, ↓reduceIte, mem_shiftList_iff] at hq
    · have h : ∀ z ∈ tplBRe, -1 ≤ z.1 ∧ z.1 ≤ 2 ∧ 1 ≤ z.2 ∧ z.2 ≤ 6 := by
        rw [tplBRe_def]; decide
      have h' := h _ hq; simp [bpXMin, bpXMax, bpYMin, bpYMax, evalAff, he, bpAff]; omega
    · have h : ∀ z ∈ tplBRo, -1 ≤ z.1 ∧ z.1 ≤ 3 ∧ 1 ≤ z.2 ∧ z.2 ≤ 7 := by
        rw [tplBRo_def]; decide
      have h' := h _ hq; simp [bpXMin, bpXMax, bpYMin, bpYMax, evalAff, he, bpAff]; omega
  · have h := right_mem_spec hn hq
    by_cases he : n % 2 = 0 <;>
      simp [bpXMin, bpXMax, bpYMin, bpYMax, evalAff, he, bpAff] <;> omega
  · by_cases he : n % 2 = 0 <;> simp only [he, ↓reduceIte, mem_shiftList_iff] at hq
    · have h : ∀ z ∈ tplTRe, -1 ≤ z.1 ∧ z.1 ≤ 2 ∧ 0 ≤ z.2 ∧ z.2 ≤ 4 := by
        rw [tplTRe_def]; decide
      have h' := h _ hq; simp [bpXMin, bpXMax, bpYMin, bpYMax, evalAff, he, bpAff]; omega
    · have h : ∀ z ∈ tplTRo, -1 ≤ z.1 ∧ z.1 ≤ 3 ∧ -1 ≤ z.2 ∧ z.2 ≤ 4 := by
        rw [tplTRo_def]; decide
      have h' := h _ hq; simp [bpXMin, bpXMax, bpYMin, bpYMax, evalAff, he, bpAff]; omega
  · rcases topH5_mem_spec hn hq with h | h <;>
      · by_cases he : n % 2 = 0 <;>
          simp [bpXMin, bpXMax, bpYMin, bpYMax, evalAff, he, bpAff] <;> omega
  · rw [mem_shiftList_iff] at hq
    have h : ∀ z ∈ tplMTA, -1 ≤ z.1 ∧ z.1 ≤ 2 ∧ 0 ≤ z.2 ∧ z.2 ≤ 4 := by
      rw [tplMTA_def]; decide
    have h' := h _ hq
    by_cases he : n % 2 = 0 <;>
      simp [bpXMin, bpXMax, bpYMin, bpYMax, evalAff, he, bpAff] <;> omega
  · have h := topSawHi_mem_spec hn hq
    by_cases he : n % 2 = 0 <;>
      simp [bpXMin, bpXMax, bpYMin, bpYMax, evalAff, he, bpAff] <;> omega
  · rw [mem_shiftList_iff] at hq
    have h : ∀ z ∈ tplTL, 1 ≤ z.1 ∧ z.1 ≤ 3 ∧ 1 ≤ z.2 ∧ z.2 ≤ 4 := by rw [tplTL_def]; decide
    have h' := h _ hq
    by_cases he : n % 2 = 0 <;>
      simp [bpXMin, bpXMax, bpYMin, bpYMax, evalAff, he, bpAff] <;> omega
  · have h := topSawLo_mem_spec hn hq
    by_cases he : n % 2 = 0 <;>
      simp [bpXMin, bpXMax, bpYMin, bpYMax, evalAff, he, bpAff] <;> omega
  · rw [mem_shiftList_iff] at hq
    have h : ∀ z ∈ tplMTB, -1 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 3 := by
      rw [tplMTB_def]; decide
    have h' := h _ hq
    by_cases he : n % 2 = 0 <;>
      simp [bpXMin, bpXMax, bpYMin, bpYMax, evalAff, he, bpAff] <;> omega

private lemma bPiece_edges_box {n : ℕ} (hn : 12 ≤ n) (p : BPiece) {e : (ℤ × ℤ) × (ℤ × ℤ)}
    (he : e ∈ chainEdges (bPieceList n p)) :
    bpXMin n p ≤ e.1.1 ∧ bpXMin n p ≤ e.2.1 ∧ e.1.1 ≤ bpXMax n p ∧ e.2.1 ≤ bpXMax n p ∧
    bpYMin n p ≤ e.1.2 ∧ bpYMin n p ≤ e.2.2 ∧ e.1.2 ≤ bpYMax n p ∧ e.2.2 ≤ bpYMax n p := by
  obtain ⟨h1, h2⟩ := chainEdges_mem he
  obtain ⟨a1, a2, a3, a4⟩ := bPiece_mem_box hn p h1
  obtain ⟨b1, b2, b3, b4⟩ := bPiece_mem_box hn p h2
  exact ⟨a1, b1, a2, b2, a3, b3, a4, b4⟩

private lemma sepAffB_sound {n : ℕ} (hn : 12 ≤ n) {p q : BPiece}
    (hsep : sepAffB (decide (n % 2 = 0)) p q = true)
    {e₁ e₂ : (ℤ × ℤ) × (ℤ × ℤ)}
    (he₁ : e₁ ∈ chainEdges (bPieceList n p)) (he₂ : e₂ ∈ chainEdges (bPieceList n q)) :
    ¬ LatticeSegmentsCross e₁.1 e₁.2 e₂.1 e₂.2 := by
  have hk : (5 : ℤ) ≤ (properHalfK n : ℤ) := by exact_mod_cast (properHalfK_spec hn).1
  obtain ⟨x1a, x1b, X1a, X1b, y1a, y1b, Y1a, Y1b⟩ := bPiece_edges_box hn p he₁
  obtain ⟨x2a, x2b, X2a, X2b, y2a, y2b, Y2a, Y2b⟩ := bPiece_edges_box hn q he₂
  simp only [sepAffB, Bool.or_eq_true] at hsep
  rcases hsep with ((h | h) | h) | h
  · have hle : bpXMax n p ≤ bpXMin n q := affLe5_sound hk h
    exact not_latticeSegmentsCross_of_x_le ((max_le X1a X1b).trans (hle.trans (le_min x2a x2b)))
  · have hle : bpXMax n q ≤ bpXMin n p := affLe5_sound hk h
    exact not_latticeSegmentsCross_of_x_ge ((max_le X2a X2b).trans (hle.trans (le_min x1a x1b)))
  · have hle : bpYMax n p ≤ bpYMin n q := affLe5_sound hk h
    exact not_latticeSegmentsCross_of_y_le ((max_le Y1a Y1b).trans (hle.trans (le_min y2a y2b)))
  · have hle : bpYMax n q ≤ bpYMin n p := affLe5_sound hk h
    exact not_latticeSegmentsCross_of_y_ge ((max_le Y2a Y2b).trans (hle.trans (le_min y1a y1b)))

private def allBPieces : List BPiece :=
  [.botSaw, .tplBL, .botH4, .tplMB, .botH5, .tplBR, .right,
    .tplTR, .topH5, .tplMTA, .topSawHi, .tplTL, .topSawLo, .tplMTB]

private lemma mem_allBPieces (p : BPiece) : p ∈ allBPieces := by
  cases p <;> simp [allBPieces]

private def isAdjDir (ev : Bool) (p q : BPiece) : Bool :=
  (p == .tplMTA && q == .tplMTB) || (p == .tplBL && q == .botH4) ||
  (p == .botH4 && q == .tplMB) || (p == .tplMB && q == .botH5) ||
  (p == .botH5 && q == .tplBR) || (!ev && p == .tplBR && q == .right) ||
  (!ev && p == .right && q == .tplTR) || (p == .tplTR && q == .topH5) ||
  (p == .topH5 && q == .tplMTA)

private def isAdjPair (ev : Bool) (p q : BPiece) : Bool :=
  (p == q) || isAdjDir ev p q || isAdjDir ev q p

private lemma allBPieces_sep_check :
    ([true, false] : List Bool).all (fun ev ↦
      allBPieces.all fun p ↦ allBPieces.all fun q ↦ isAdjPair ev p q || sepAffB ev p q) = true := by
  rfl

/-! ### Region bounds and global boundary non-crossing -/

/-- Every edge of the closed boundary chain satisfies `y ≤ 6`, `n - 4 ≤ y`, or `2 * k + 1 ≤ x`. -/
theorem properHalfBoundary_edges_region {n : ℕ} (hn : 12 ≤ n) {e : (ℤ × ℤ) × (ℤ × ℤ)}
    (he : e ∈ chainEdges (properHalfBoundary n ++ [((properHalfK n : ℤ), (n : ℤ) - 4)])) :
    (e.1.2 ≤ 6 ∧ e.2.2 ≤ 6) ∨
      ((n : ℤ) - 4 ≤ e.1.2 ∧ (n : ℤ) - 4 ≤ e.2.2) ∨
      (2 * (properHalfK n : ℤ) + 1 ≤ e.1.1 ∧ 2 * (properHalfK n : ℤ) + 1 ≤ e.2.1) := by
  have hk := properHalfK_spec hn
  obtain ⟨p, hp⟩ := mem_chainEdges_boundary hn he
  have hbox := bPiece_edges_box hn p hp
  cases p
  · left; simp [bpYMax, evalAff, bpAff] at hbox; omega
  · left; simp [bpYMax, evalAff, bpAff] at hbox; omega
  · left; simp [bpYMax, evalAff, bpAff] at hbox; omega
  · left; simp [bpYMax, evalAff, bpAff] at hbox; omega
  · left; simp [bpYMax, evalAff, bpAff] at hbox; omega
  · by_cases hev : n % 2 = 0
    · left; simp [bpYMax, evalAff, hev, bpAff] at hbox; omega
    · rw [bPieceList_def] at hp; dsimp only at hp
      simp only [hev, ↓reduceIte, chainEdges_shiftList, List.mem_map] at hp
      rcases hp with ⟨e', he', rfl⟩
      rw [← edgesL_eq] at he'
      have hdec : ∀ q ∈ edgesL tplBRo, (q.1.2 ≤ 6 ∧ q.2.2 ≤ 6) ∨ (1 ≤ q.1.1 ∧ 1 ≤ q.2.1) := by
        rw [tplBRo_def]; decide
      rcases hdec e' he' with h | h
      · left; simp only [shiftPt_def]; omega
      · right; right; simp only [shiftPt_def]; omega
  · right; right; by_cases hev : n % 2 = 0 <;> simp [bpXMin, evalAff, hev, bpAff] at hbox <;> omega
  · by_cases hev : n % 2 = 0
    · right; left; simp [bpYMin, evalAff, hev, bpAff] at hbox; omega
    · rw [bPieceList_def] at hp; dsimp only at hp
      simp only [hev, ↓reduceIte, chainEdges_shiftList, List.mem_map] at hp
      rcases hp with ⟨e', he', rfl⟩
      rw [← edgesL_eq] at he'
      have hdec : ∀ q ∈ edgesL tplTRo, (0 ≤ q.1.2 ∧ 0 ≤ q.2.2) ∨ (1 ≤ q.1.1 ∧ 1 ≤ q.2.1) := by
        rw [tplTRo_def]; decide
      rcases hdec e' he' with h | h
      · right; left; simp only [shiftPt_def]; omega
      · right; right; simp only [shiftPt_def]; omega
  · right; left; by_cases hev : n % 2 = 0 <;> simp [bpYMin, evalAff, hev, bpAff] at hbox <;> omega
  · right; left; by_cases hev : n % 2 = 0 <;> simp [bpYMin, evalAff, hev, bpAff] at hbox <;> omega
  · right; left; by_cases hev : n % 2 = 0 <;> simp [bpYMin, evalAff, hev, bpAff] at hbox <;> omega
  · right; left; by_cases hev : n % 2 = 0 <;> simp [bpYMin, evalAff, hev, bpAff] at hbox <;> omega
  · right; left; by_cases hev : n % 2 = 0 <;> simp [bpYMin, evalAff, hev, bpAff] at hbox <;> omega
  · right; left; by_cases hev : n % 2 = 0 <;> simp [bpYMin, evalAff, hev, bpAff] at hbox <;> omega

private lemma nocross_dir {n : ℕ} (hn : 12 ≤ n) {p q : BPiece}
    (hadj : isAdjDir (decide (n % 2 = 0)) p q = true)
    {e₁ e₂ : (ℤ × ℤ) × (ℤ × ℤ)}
    (he₁ : e₁ ∈ chainEdges (bPieceList n p)) (he₂ : e₂ ∈ chainEdges (bPieceList n q)) :
    ¬ LatticeSegmentsCross e₁.1 e₁.2 e₂.1 e₂.2 := by
  have hk := properHalfK_spec hn
  simp only [isAdjDir, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    beq_iff_eq, decide_eq_false_iff_not] at hadj
  rcases hadj with ((((((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) |
      ⟨rfl, rfl⟩) | ⟨⟨ho, rfl⟩, rfl⟩) | ⟨⟨ho, rfl⟩, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩)
  · rw [bPieceList_def] at he₁ he₂; dsimp only at he₁ he₂
    rw [chainEdges_shiftList, List.mem_map] at he₁ he₂
    rcases he₁ with ⟨e₁', he₁', rfl⟩; rcases he₂ with ⟨e₂', he₂', rfl⟩
    exact mt (latticeSegmentsCross_shiftPt _ _ _ _ _ _).mp
      (tplMTA_MTB_nocross e₁' he₁' e₂' he₂')
  · have b1 := bPiece_edges_box hn .tplBL he₁
    rw [bPieceList_def] at he₂; dsimp only at he₂
    rcases botH4_tight hn he₂ with h | h | h
    · exact (bPiece_edges_proper hn .tplBL).2 e₁ he₁ e₂ (by rw [bPieceList_def]; exact h)
    · have b2 := bPiece_edges_box hn .tplMB (by rw [bPieceList_def]; exact h)
      exact not_latticeSegmentsCross_of_x_le (by
        simp [bpXMin, bpXMax, evalAff, bpAff] at b1 b2; omega)
    · exact not_latticeSegmentsCross_of_x_le (by
        simp [bpXMax, evalAff, bpAff] at b1; omega)
  · have b2 := bPiece_edges_box hn .tplMB he₂
    rw [bPieceList_def] at he₁; dsimp only at he₁
    rcases botH4_tight hn he₁ with h | h | h
    · have b1 := bPiece_edges_box hn .tplBL (by rw [bPieceList_def]; exact h)
      exact not_latticeSegmentsCross_of_x_le (by
        simp [bpXMin, bpXMax, evalAff, bpAff] at b1 b2; omega)
    · exact (bPiece_edges_proper hn .tplMB).2 e₁ (by rw [bPieceList_def]; exact h) e₂ he₂
    · exact not_latticeSegmentsCross_of_x_le (by
        simp [bpXMin, evalAff, bpAff] at b2; omega)
  · have b1 := bPiece_edges_box hn .tplMB he₁
    rw [bPieceList_def] at he₂; dsimp only at he₂
    rcases botH5_tight hn he₂ with h | h | h
    · exact (bPiece_edges_proper hn .tplMB).2 e₁ he₁ e₂ (by rw [bPieceList_def]; exact h)
    · have b2 := bPiece_edges_box hn .tplBR h
      exact not_latticeSegmentsCross_of_x_le (by
        by_cases hev : n % 2 = 0 <;> simp [bpXMin, bpXMax, evalAff, hev, bpAff] at b1 b2 <;> omega)
    · exact not_latticeSegmentsCross_of_x_le (by
        simp [bpXMax, evalAff, bpAff] at b1; omega)
  · have b2 := bPiece_edges_box hn .tplBR he₂
    rw [bPieceList_def] at he₁; dsimp only at he₁
    rcases botH5_tight hn he₁ with h | h | h
    · have b1 := bPiece_edges_box hn .tplMB (by rw [bPieceList_def]; exact h)
      exact not_latticeSegmentsCross_of_x_le (by
        by_cases hev : n % 2 = 0 <;> simp [bpXMin, bpXMax, evalAff, hev, bpAff] at b1 b2 <;> omega)
    · exact (bPiece_edges_proper hn .tplBR).2 e₁ h e₂ he₂
    · exact not_latticeSegmentsCross_of_x_le (by
        by_cases hev : n % 2 = 0 <;> simp [bpXMin, evalAff, hev, bpAff] at b2 <;> omega)
  · have b1 := bPiece_edges_box hn .tplBR he₁
    rw [bPieceList_def] at he₂; dsimp only at he₂
    rcases rightO_tight hn ho he₂ with h | h | h
    · exact (bPiece_edges_proper hn .tplBR).2 e₁ he₁ e₂ h
    · have b2 := bPiece_edges_box hn .tplTR h
      exact not_latticeSegmentsCross_of_y_le (by
        simp [bpYMin, bpYMax, evalAff, ho, bpAff] at b1 b2; omega)
    · exact not_latticeSegmentsCross_of_y_le (by
        simp [bpYMax, evalAff, ho, bpAff] at b1; omega)
  · have b2 := bPiece_edges_box hn .tplTR he₂
    rw [bPieceList_def] at he₁; dsimp only at he₁
    rcases rightO_tight hn ho he₁ with h | h | h
    · have b1 := bPiece_edges_box hn .tplBR h
      exact not_latticeSegmentsCross_of_y_le (by
        simp [bpYMin, bpYMax, evalAff, ho, bpAff] at b1 b2; omega)
    · exact (bPiece_edges_proper hn .tplTR).2 e₁ h e₂ he₂
    · exact not_latticeSegmentsCross_of_y_le (by
        simp [bpYMin, evalAff, ho, bpAff] at b2; omega)
  · have b1 := bPiece_edges_box hn .tplTR he₁
    rw [bPieceList_def] at he₂; dsimp only at he₂
    rcases topH5_tight hn he₂ with h | h | h
    · exact (bPiece_edges_proper hn .tplTR).2 e₁ he₁ e₂ h
    · have b2 := bPiece_edges_box hn .tplMTA (by rw [bPieceList_def]; exact h)
      exact not_latticeSegmentsCross_of_x_ge (by
        by_cases hev : n % 2 = 0 <;> simp [bpXMin, bpXMax, evalAff, hev, bpAff] at b1 b2 <;> omega)
    · exact not_latticeSegmentsCross_of_x_ge (by
        by_cases hev : n % 2 = 0 <;> simp [bpXMin, evalAff, hev, bpAff] at b1 <;> omega)
  · have b2 := bPiece_edges_box hn .tplMTA he₂
    rw [bPieceList_def] at he₁; dsimp only at he₁
    rcases topH5_tight hn he₁ with h | h | h
    · have b1 := bPiece_edges_box hn .tplTR h
      exact not_latticeSegmentsCross_of_x_ge (by
        by_cases hev : n % 2 = 0 <;> simp [bpXMin, bpXMax, evalAff, hev, bpAff] at b1 b2 <;> omega)
    · exact (bPiece_edges_proper hn .tplMTA).2 e₁ (by rw [bPieceList_def]; exact h) e₂ he₂
    · exact not_latticeSegmentsCross_of_x_ge (by
        by_cases hev : n % 2 = 0 <;> simp [bpXMax, evalAff, hev, bpAff] at b2 <;> omega)

/-- No two edges of the closed boundary chain cross strictly in their open interiors. -/
theorem properHalfBoundary_edges_nocross {n : ℕ} (hn : 12 ≤ n) {e₁ e₂ : (ℤ × ℤ) × (ℤ × ℤ)}
    (he₁ : e₁ ∈ chainEdges (properHalfBoundary n ++ [((properHalfK n : ℤ), (n : ℤ) - 4)]))
    (he₂ : e₂ ∈ chainEdges (properHalfBoundary n ++ [((properHalfK n : ℤ), (n : ℤ) - 4)])) :
    ¬ LatticeSegmentsCross e₁.1 e₁.2 e₂.1 e₂.2 := by
  obtain ⟨p, hp⟩ := mem_chainEdges_boundary hn he₁
  obtain ⟨q, hq⟩ := mem_chainEdges_boundary hn he₂
  have hchk := List.all_eq_true.mp allBPieces_sep_check (decide (n % 2 = 0))
    (by by_cases he : n % 2 = 0 <;> simp [he])
  have hpq := List.all_eq_true.mp (List.all_eq_true.mp hchk p (mem_allBPieces p)) q
    (mem_allBPieces q)
  rcases Bool.or_eq_true _ _ |>.mp hpq with hadj | hsep
  · rw [isAdjPair] at hadj
    rcases Bool.or_eq_true _ _ |>.mp hadj with h12 | h3
    · rcases Bool.or_eq_true _ _ |>.mp h12 with heq | hdir
      · rw [beq_iff_eq] at heq; subst heq
        exact (bPiece_edges_proper hn p).2 e₁ hp e₂ hq
      · exact nocross_dir hn hdir hp hq
    · exact fun hc ↦ nocross_dir hn h3 hq hp (not_latticeSegmentsCross_symm hc)
  · exact sepAffB_sound hn hsep hp hq

end Papers.arxiv_2311_03011
