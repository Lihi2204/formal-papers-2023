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

public import Papers.arxiv_2311_03011.ProperLowerBoundHalf

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proper $\theta = 1/2$ Comb Boundary: Grid Coverage and Vertex Distinctness

Establishes periodic chain realizations, coordinate bounds, grid membership
(`properHalfVertices_mem_gridFinset`), and vertex distinctness (`properHalfVertices_nodup`)
for the Section 4 polygon `properHalfVertices n` (`12 ≤ n`).

## Main declarations

* `Papers.arxiv_2311_03011.periodicChain`: periodically shifted tile chain helper.
* `Papers.arxiv_2311_03011.properHalfVertices_mem_gridFinset`: every vertex lies in
  `gridFinset n`.
* `Papers.arxiv_2311_03011.properHalfVertices_nodup`: all `n * n` vertices are distinct.

## Source correspondence

* `full-grid.tex` Section 4 (`\section{The second sequence}`,
  lines 334–339).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_03011

private lemma flatMap_eq_of_fn {α β : Type*} (xs : List α) {f g : α → List β}
    (h : ∀ x, f x = g x) : xs.flatMap f = xs.flatMap g := by
  rw [funext h]

/-! ### Shift helpers and periodic tile chains -/

/-- Concatenate `m` translated copies of tile `T₀` along `(a₀ + i * da, b₀ + i * db)`. -/
def periodicChain (m : ℕ) (a₀ b₀ da db : ℤ) (T₀ : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  (List.range m).flatMap fun i : ℕ ↦ shiftList (a₀ + (i : ℤ) * da) (b₀ + (i : ℤ) * db) T₀

lemma periodicChain_def (m : ℕ) (a₀ b₀ da db : ℤ) (T₀ : List (ℤ × ℤ)) :
    periodicChain m a₀ b₀ da db T₀ =
      (List.range m).flatMap fun i : ℕ ↦
        shiftList (a₀ + (i : ℤ) * da) (b₀ + (i : ℤ) * db) T₀ := by rfl

lemma shiftList_shiftList (a b c d : ℤ) (xs : List (ℤ × ℤ)) :
    shiftList a b (shiftList c d xs) = shiftList (a + c) (b + d) xs := by
  simp only [shiftList_def, List.map_map]
  refine List.map_congr_left fun p _ ↦ ?_
  ext <;> simp [shiftPt_def] <;> ring

lemma shiftList_append (a b : ℤ) (xs ys : List (ℤ × ℤ)) :
    shiftList a b (xs ++ ys) = shiftList a b xs ++ shiftList a b ys := by
  simp [shiftList_def, List.map_append]

lemma mem_shiftList_iff (a b : ℤ) (xs : List (ℤ × ℤ)) (p : ℤ × ℤ) :
    p ∈ shiftList a b xs ↔ (p.1 - a, p.2 - b) ∈ xs := by
  rw [shiftList_def, List.mem_map]
  exact ⟨fun ⟨q, hq, he⟩ ↦ by simpa [shiftPt_def, ← he] using hq,
    fun h ↦ ⟨(p.1 - a, p.2 - b), h, by ext <;> simp [shiftPt_def]⟩⟩

lemma periodicChain_nodup {m : ℕ} {a₀ b₀ da db : ℤ} {T₀ : List (ℤ × ℤ)}
    (hnodup : T₀.Nodup)
    (hdisj : ∀ i j : ℕ, i < j → j < m →
      ∀ p ∈ shiftList (a₀ + (i : ℤ) * da) (b₀ + (i : ℤ) * db) T₀,
        p ∉ shiftList (a₀ + (j : ℤ) * da) (b₀ + (j : ℤ) * db) T₀) :
    (periodicChain m a₀ b₀ da db T₀).Nodup := by
  rw [periodicChain_def, List.nodup_flatMap]
  refine ⟨fun i _ ↦ (nodup_shiftList _ _ _).mpr hnodup, ?_⟩
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij p hpi hpj
  simp only [List.length_range] at hi hj
  simp only [List.getElem_range] at hpi hpj
  exact hdisj i j hij hj p hpi hpj

/-! ### Constant tiles and periodic block realizations -/

/-- Unit tile for `properHalfBotSaw`. -/
def tileBotSaw : List (ℤ × ℤ) := [(0, 6), (0, 5)]
lemma tileBotSaw_def : tileBotSaw = [(0, 6), (0, 5)] := by rfl

/-- Unit tile for `properHalfBotH4`. -/
def tileBotH4 : List (ℤ × ℤ) := [(1, 1), (1, 2), (0, 4), (1, 3)]
lemma tileBotH4_def : tileBotH4 = [(1, 1), (1, 2), (0, 4), (1, 3)] := by rfl

/-- Unit tile for `properHalfBotH5`. -/
def tileBotH5 : List (ℤ × ℤ) := [(1, 1), (1, 2), (0, 5), (1, 3), (1, 4)]
lemma tileBotH5_def : tileBotH5 = [(1, 1), (1, 2), (0, 5), (1, 3), (1, 4)] := by rfl

/-- Unit tile for even `properHalfRight`. -/
def tileRightE : List (ℤ × ℤ) := [(1, 0), (2, 0)]
lemma tileRightE_def : tileRightE = [(1, 0), (2, 0)] := by rfl

/-- Unit tile for odd `properHalfRight`. -/
def tileRightO : List (ℤ × ℤ) := [(1, 0), (2, 0), (1, 1), (3, 0), (2, 1), (3, 1)]
lemma tileRightO_def : tileRightO = [(1, 0), (2, 0), (1, 1), (3, 0), (2, 1), (3, 1)] := by rfl

/-- Unit tile for `properHalfTopH5`. -/
def tileTopH5 : List (ℤ × ℤ) := [(0, 4), (0, 3), (1, 0), (0, 2), (0, 1)]
lemma tileTopH5_def : tileTopH5 = [(0, 4), (0, 3), (1, 0), (0, 2), (0, 1)] := by rfl

/-- Unit tile for `properHalfTopSawHi`. -/
def tileTopSawHi : List (ℤ × ℤ) := [(0, 4), (0, 3)]
lemma tileTopSawHi_def : tileTopSawHi = [(0, 4), (0, 3)] := by rfl

/-- Unit tile for `properHalfTopSawLo`. -/
def tileTopSawLo : List (ℤ × ℤ) := [(0, 1), (0, 2)]
lemma tileTopSawLo_def : tileTopSawLo = [(0, 1), (0, 2)] := by rfl

lemma botSaw_eq_periodic (n : ℕ) :
    properHalfBotSaw n =
      periodicChain (properHalfK n - 2) (properHalfK n) 0 (-1) 0 tileBotSaw := by
  rw [properHalfBotSaw_def, periodicChain_def]
  exact flatMap_eq_of_fn _ fun i ↦ by simp [shiftList_def, shiftPt_def, tileBotSaw_def]; ring_nf

lemma botH4_eq_periodic (n : ℕ) :
    properHalfBotH4 n = periodicChain (properHalfK n - 3) 2 0 1 0 tileBotH4 := by
  rw [properHalfBotH4_def, List.range'_eq_map_range, List.flatMap_map, periodicChain_def]
  exact flatMap_eq_of_fn _ fun i ↦ by simp [shiftList_def, shiftPt_def, tileBotH4_def]; ring_nf

lemma botH5_eq_periodic (n : ℕ) :
    properHalfBotH5 n =
      periodicChain (properHalfK n - 1) ((properHalfK n : ℤ) + 1) 0 1 0 tileBotH5 := by
  rw [properHalfBotH5_def, List.range'_eq_map_range, List.flatMap_map, periodicChain_def]
  exact flatMap_eq_of_fn _ fun i ↦ by simp [shiftList_def, shiftPt_def, tileBotH5_def]; ring_nf

lemma rightE_eq_periodic {n : ℕ} (he : n % 2 = 0) :
    properHalfRight n =
      periodicChain (n - 9) (2 * (properHalfK n : ℤ)) 6 0 1 tileRightE := by
  rw [properHalfRight_def]
  simp only [he, ↓reduceIte, List.range'_eq_map_range, List.flatMap_map, periodicChain_def]
  exact flatMap_eq_of_fn _ fun i ↦ by
    simp [shiftList_def, shiftPt_def, tileRightE_def]; ring_nf; simp

lemma rightO_eq_periodic {n : ℕ} (ho : n % 2 ≠ 0) :
    properHalfRight n =
      periodicChain ((n - 9) / 2) (2 * (properHalfK n : ℤ)) 6 0 2 tileRightO := by
  rw [properHalfRight_def]
  simp only [ho, ↓reduceIte, periodicChain_def]
  exact flatMap_eq_of_fn _ fun j ↦ by
    simp [shiftList_def, shiftPt_def, tileRightO_def]; ring_nf; simp

lemma topH5_eq_periodic (n : ℕ) :
    properHalfTopH5 n =
      periodicChain (properHalfK n - 1) (2 * (properHalfK n : ℤ) - 1) ((n : ℤ) - 4) (-1) 0
        tileTopH5 := by
  rw [properHalfTopH5_def, periodicChain_def]
  exact flatMap_eq_of_fn _ fun j ↦ by
    simp [shiftList_def, shiftPt_def, tileTopH5_def]; ring_nf; simp

lemma topSawHi_eq_periodic (n : ℕ) :
    properHalfTopSawHi n =
      periodicChain (properHalfK n - 3) ((properHalfK n : ℤ) - 1) ((n : ℤ) - 4) (-1) 0
        tileTopSawHi := by
  rw [properHalfTopSawHi_def, periodicChain_def]
  exact flatMap_eq_of_fn _ fun j ↦ by
    simp [shiftList_def, shiftPt_def, tileTopSawHi_def]; ring_nf; simp

lemma topSawLo_eq_periodic (n : ℕ) :
    properHalfTopSawLo n =
      periodicChain (properHalfK n - 3) 3 ((n : ℤ) - 4) 1 0 tileTopSawLo := by
  rw [properHalfTopSawLo_def, List.range'_eq_map_range, List.flatMap_map, periodicChain_def]
  exact flatMap_eq_of_fn _ fun i ↦ by
    simp [shiftList_def, shiftPt_def, tileTopSawLo_def]; ring_nf; simp

/-! ### Coordinate bounds for boundary blocks and grid coverage -/

lemma botSaw_mem_spec {n : ℕ} (hn : 12 ≤ n) {p : ℤ × ℤ} (hp : p ∈ properHalfBotSaw n) :
    3 ≤ p.1 ∧ p.1 ≤ properHalfK n ∧ (p.2 = 5 ∨ p.2 = 6) := by
  have hk := (properHalfK_spec hn).1
  rw [properHalfBotSaw_def, List.mem_flatMap] at hp
  rcases hp with ⟨i, hi, hp⟩; rw [List.mem_range] at hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> exact ⟨by omega, by omega, by simp⟩

lemma botBL_mem_spec {p : ℤ × ℤ} (hp : p ∈ properHalfBotBL) :
    1 ≤ p.1 ∧ p.1 ≤ 2 ∧ 1 ≤ p.2 ∧ p.2 ≤ 6 ∧ ¬ (p.1 = 2 ∧ p.2 = 4) := by
  rw [properHalfBotBL_def] at hp
  exact (by decide : ∀ q ∈ ([(2, 6), (1, 6), (1, 5), (2, 5), (1, 4), (1, 3), (2, 3),
    (1, 2), (1, 1), (2, 2), (2, 1)] : List (ℤ × ℤ)),
    1 ≤ q.1 ∧ q.1 ≤ 2 ∧ 1 ≤ q.2 ∧ q.2 ≤ 6 ∧ ¬ (q.1 = 2 ∧ q.2 = 4)) p hp

lemma botH4_mem_spec {n : ℕ} (hn : 12 ≤ n) {p : ℤ × ℤ} (hp : p ∈ properHalfBotH4 n) :
    (3 ≤ p.1 ∧ p.1 ≤ (properHalfK n : ℤ) - 1 ∧ 1 ≤ p.2 ∧ p.2 ≤ 3) ∨
      (2 ≤ p.1 ∧ p.1 ≤ (properHalfK n : ℤ) - 2 ∧ p.2 = 4) := by
  have hk := (properHalfK_spec hn).1
  rw [properHalfBotH4_def, List.mem_flatMap] at hp
  rcases hp with ⟨t, ht, hp⟩; rw [List.mem_range'] at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> [left; left; right; left] <;> exact by omega

lemma midBot_mem_spec {n : ℕ} {p : ℤ × ℤ} (hp : p ∈ properHalfMidBot n) :
    (p.1 = (properHalfK n : ℤ) - 1 ∧ p.2 = 4) ∨
      ((properHalfK n : ℤ) ≤ p.1 ∧ p.1 ≤ (properHalfK n : ℤ) + 1 ∧ 1 ≤ p.2 ∧ p.2 ≤ 4) := by
  rw [properHalfMidBot_def, mem_shiftList_iff] at hp
  have h : ∀ q ∈ ([(-1, 4), (0, 1), (0, 2), (1, 1), (0, 3), (1, 2), (0, 4), (1, 3), (1, 4)] :
      List (ℤ × ℤ)), (q.1 = -1 ∧ q.2 = 4) ∨ (0 ≤ q.1 ∧ q.1 ≤ 1 ∧ 1 ≤ q.2 ∧ q.2 ≤ 4) := by
    decide
  rcases h _ hp with ⟨h1, h2⟩ | hbox <;> [left; right] <;> omega

lemma botH5_mem_spec {n : ℕ} (hn : 12 ≤ n) {p : ℤ × ℤ} (hp : p ∈ properHalfBotH5 n) :
    ((properHalfK n : ℤ) + 2 ≤ p.1 ∧ p.1 ≤ 2 * properHalfK n ∧ 1 ≤ p.2 ∧ p.2 ≤ 4) ∨
      ((properHalfK n : ℤ) + 1 ≤ p.1 ∧ p.1 ≤ 2 * (properHalfK n : ℤ) - 1 ∧ p.2 = 5) := by
  have hk := (properHalfK_spec hn).1
  rw [properHalfBotH5_def, List.mem_flatMap] at hp
  rcases hp with ⟨t, ht, hp⟩; rw [List.mem_range'] at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> [left; left; right; left; left] <;> exact by omega

lemma botBR_mem_spec {n : ℕ} (hn : 12 ≤ n) {p : ℤ × ℤ} (hp : p ∈ properHalfBotBR n) :
    (p.1 = 2 * (properHalfK n : ℤ) ∧ p.2 = 5) ∨
      (2 * (properHalfK n : ℤ) + 1 ≤ p.1 ∧ p.1 ≤ n ∧ 1 ≤ p.2 ∧ p.2 ≤ 5) := by
  have hk := properHalfK_spec hn
  rw [properHalfBotBR_def] at hp
  by_cases he : n % 2 = 0
  · simp only [he, ↓reduceIte, mem_shiftList_iff] at hp
    have h : ∀ q ∈ ([(1, 1), (0, 5), (1, 2), (1, 3), (2, 1), (1, 4), (2, 2), (2, 3),
        (1, 5), (2, 4), (2, 5)] : List (ℤ × ℤ)),
        (q.1 = 0 ∧ q.2 = 5) ∨ (1 ≤ q.1 ∧ q.1 ≤ 2 ∧ 1 ≤ q.2 ∧ q.2 ≤ 5) := by decide
    rcases h _ hp with ⟨h1, h2⟩ | hbox <;> [left; right] <;> omega
  · simp only [he, ↓reduceIte, mem_shiftList_iff] at hp
    have h : ∀ q ∈ ([(1, 1), (0, 5), (1, 2), (1, 3), (2, 1), (1, 4), (1, 5), (2, 2),
        (2, 3), (3, 1), (2, 4), (3, 2), (3, 3), (2, 5), (3, 4), (3, 5)] : List (ℤ × ℤ)),
        (q.1 = 0 ∧ q.2 = 5) ∨ (1 ≤ q.1 ∧ q.1 ≤ 3 ∧ 1 ≤ q.2 ∧ q.2 ≤ 5) := by decide
    rcases h _ hp with ⟨h1, h2⟩ | hbox <;> [left; right] <;> omega

lemma right_mem_spec {n : ℕ} (hn : 12 ≤ n) {p : ℤ × ℤ} (hp : p ∈ properHalfRight n) :
    2 * (properHalfK n : ℤ) + 1 ≤ p.1 ∧ p.1 ≤ n ∧ 6 ≤ p.2 ∧ p.2 ≤ (n : ℤ) - 4 := by
  have hk := properHalfK_spec hn
  rw [properHalfRight_def] at hp
  by_cases he : n % 2 = 0
  · simp only [he, ↓reduceIte, List.mem_flatMap, List.mem_range'] at hp
    rcases hp with ⟨y, hy, hp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact by omega
  · simp only [he, ↓reduceIte, List.mem_flatMap, List.mem_range] at hp
    rcases hp with ⟨j, hj, hp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact by dsimp; omega

lemma topTR_mem_spec {n : ℕ} (hn : 12 ≤ n) {p : ℤ × ℤ} (hp : p ∈ properHalfTopTR n) :
    2 * (properHalfK n : ℤ) ≤ p.1 ∧ p.1 ≤ n ∧ (n : ℤ) - 3 ≤ p.2 ∧ p.2 ≤ n := by
  have hk := properHalfK_spec hn
  rw [properHalfTopTR_def] at hp
  by_cases he : n % 2 = 0
  · simp only [he, ↓reduceIte, mem_shiftList_iff] at hp
    have h : ∀ q ∈ ([(0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (2, 2), (1, 3), (2, 3),
        (2, 4), (1, 4), (0, 3), (0, 4)] : List (ℤ × ℤ)),
        0 ≤ q.1 ∧ q.1 ≤ 2 ∧ 1 ≤ q.2 ∧ q.2 ≤ 4 := by decide
    have hb := h _ hp; omega
  · simp only [he, ↓reduceIte, mem_shiftList_iff] at hp
    have h : ∀ q ∈ ([(0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (2, 2), (3, 1), (3, 2),
        (2, 3), (3, 3), (3, 4), (1, 3), (2, 4), (1, 4), (0, 3), (0, 4)] : List (ℤ × ℤ)),
        0 ≤ q.1 ∧ q.1 ≤ 3 ∧ 1 ≤ q.2 ∧ q.2 ≤ 4 := by decide
    have hb := h _ hp; omega

lemma topH5_mem_spec {n : ℕ} (hn : 12 ≤ n) {p : ℤ × ℤ} (hp : p ∈ properHalfTopH5 n) :
    ((properHalfK n : ℤ) + 1 ≤ p.1 ∧ p.1 ≤ 2 * (properHalfK n : ℤ) - 1 ∧
        (n : ℤ) - 3 ≤ p.2 ∧ p.2 ≤ n) ∨
      ((properHalfK n : ℤ) + 2 ≤ p.1 ∧ p.1 ≤ 2 * properHalfK n ∧ p.2 = (n : ℤ) - 4) := by
  have hk := (properHalfK_spec hn).1
  rw [properHalfTopH5_def, List.mem_flatMap] at hp
  rcases hp with ⟨j, hj, hp⟩; rw [List.mem_range] at hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> [left; left; right; left; left] <;>
    exact by dsimp; omega

lemma topSawHi_mem_spec {n : ℕ} (hn : 12 ≤ n) {p : ℤ × ℤ} (hp : p ∈ properHalfTopSawHi n) :
    3 ≤ p.1 ∧ p.1 ≤ (properHalfK n : ℤ) - 1 ∧ (p.2 = (n : ℤ) - 1 ∨ p.2 = n) := by
  have hk := (properHalfK_spec hn).1
  rw [properHalfTopSawHi_def, List.mem_flatMap] at hp
  rcases hp with ⟨j, hj, hp⟩; rw [List.mem_range] at hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> exact ⟨by dsimp; omega, by dsimp; omega, by simp⟩

lemma topTL_mem_spec {n : ℕ} {p : ℤ × ℤ} (hp : p ∈ properHalfTopTL n) :
    1 ≤ p.1 ∧ p.1 ≤ 2 ∧ (n : ℤ) - 3 ≤ p.2 ∧ p.2 ≤ n := by
  rw [properHalfTopTL_def, mem_shiftList_iff] at hp
  have h : ∀ q ∈ ([(2, 4), (1, 4), (1, 3), (2, 3), (1, 2), (1, 1), (2, 1), (2, 2)] :
      List (ℤ × ℤ)), 1 ≤ q.1 ∧ q.1 ≤ 2 ∧ 1 ≤ q.2 ∧ q.2 ≤ 4 := by decide
  have hb := h _ hp; omega

lemma topSawLo_mem_spec {n : ℕ} (hn : 12 ≤ n) {p : ℤ × ℤ} (hp : p ∈ properHalfTopSawLo n) :
    3 ≤ p.1 ∧ p.1 ≤ (properHalfK n : ℤ) - 1 ∧ (p.2 = (n : ℤ) - 3 ∨ p.2 = (n : ℤ) - 2) := by
  have hk := (properHalfK_spec hn).1
  rw [properHalfTopSawLo_def, List.mem_flatMap] at hp
  rcases hp with ⟨x, hx, hp⟩; rw [List.mem_range'] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> exact ⟨by omega, by omega, by simp⟩

lemma midTopB_mem_spec {n : ℕ} {p : ℤ × ℤ} (hp : p ∈ properHalfMidTopB n) :
    (p.1 = (properHalfK n : ℤ) ∧ p.2 = (n : ℤ) - 2) ∨
      (p.1 = (properHalfK n : ℤ) ∧ p.2 = (n : ℤ) - 1) ∨
      (p.1 = (properHalfK n : ℤ) + 1 ∧ p.2 = (n : ℤ) - 4) ∨
      (p.1 = (properHalfK n : ℤ) ∧ p.2 = (n : ℤ) - 3) := by
  rw [properHalfMidTopB_def, mem_shiftList_iff] at hp
  have h : ∀ q ∈ ([(0, 2), (0, 3), (1, 0), (0, 1)] : List (ℤ × ℤ)),
      (q.1 = 0 ∧ q.2 = 2) ∨ (q.1 = 0 ∧ q.2 = 3) ∨ (q.1 = 1 ∧ q.2 = 0) ∨
        (q.1 = 0 ∧ q.2 = 1) := by decide
  rcases h _ hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    [left; (right; left); (right; right; left); (right; right; right)] <;>
    exact ⟨by omega, by omega⟩

/-- Every vertex of `properHalfVertices n` lies in `gridFinset n` for `12 ≤ n`. -/
theorem properHalfVertices_mem_gridFinset {n : ℕ} (hn : 12 ≤ n) :
    ∀ p ∈ properHalfVertices n, p ∈ gridFinset n := by
  have hk := properHalfK_spec hn
  intro p hp
  rw [properHalfVertices_def] at hp
  simp only [List.mem_append, mem_gridFinset_iff] at hp ⊢
  rcases hp with (((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
  · rcases (mem_properHalfM_iff hn).mp h with hb | hb <;> omega
  · have := botSaw_mem_spec hn h; omega
  · have := botBL_mem_spec h; omega
  · rcases botH4_mem_spec hn h with hb | hb <;> omega
  · rcases midBot_mem_spec h with ⟨h1, h2⟩ | hb <;> omega
  · rcases botH5_mem_spec hn h with hb | hb <;> omega
  · rcases botBR_mem_spec hn h with ⟨h1, h2⟩ | hb <;> omega
  · have := right_mem_spec hn h; omega
  · have := topTR_mem_spec hn h; omega
  · rcases topH5_mem_spec hn h with hb | hb <;> omega
  · rw [properHalfMidTopA_def, List.mem_singleton] at h; subst h; omega
  · have := topSawHi_mem_spec hn h; omega
  · have := topTL_mem_spec h; omega
  · have := topSawLo_mem_spec hn h; omega
  · rcases midTopB_mem_spec h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-! ### Block separation tag and `Nodup` proof -/

private def botTag (k x y : ℤ) : ℕ :=
  if x ≤ 2 ∧ ¬ (x = 2 ∧ y = 4) then 2
  else if (3 ≤ x ∧ x ≤ k - 1 ∧ y ≤ 4 ∧ ¬ (x = k - 1 ∧ y = 4)) ∨ (x = 2 ∧ y = 4) then 3
  else if (x = k - 1 ∧ y = 4) ∨ (k ≤ x ∧ x ≤ k + 1 ∧ y ≤ 4) then 4
  else if 3 ≤ x ∧ x ≤ k ∧ y = 5 then 1
  else if (k + 1 ≤ x ∧ x ≤ 2 * k - 1 ∧ y = 5) ∨ (k + 2 ≤ x ∧ x ≤ 2 * k ∧ y ≤ 4) then 5
  else 6

private def midTag (k n x y : ℤ) : ℕ :=
  if x ≤ 2 ∧ y = 6 then 2
  else if 3 ≤ x ∧ x ≤ k ∧ y = 6 then 1
  else if 2 * k + 1 ≤ x then 7
  else if k + 2 ≤ x ∧ x ≤ 2 * k ∧ y = n - 4 then 9
  else if x = k + 1 ∧ y = n - 4 then 14
  else 0

private def topTag (k n x y : ℤ) : ℕ :=
  if x ≤ 2 then 12
  else if 3 ≤ x ∧ x ≤ k - 1 ∧ n - 1 ≤ y then 11
  else if 3 ≤ x ∧ x ≤ k - 1 ∧ y ≤ n - 2 then 13
  else if x = k ∧ y = n then 10
  else if x = k then 14
  else if k + 1 ≤ x ∧ x ≤ 2 * k - 1 then 9
  else 8

private def halfTag (n : ℕ) (p : ℤ × ℤ) : ℕ :=
  if p.2 ≤ 5 then botTag (properHalfK n) p.1 p.2
  else if p.2 ≤ (n : ℤ) - 4 then midTag (properHalfK n) n p.1 p.2
  else topTag (properHalfK n) n p.1 p.2

private lemma halfTag_bot {n : ℕ} {p : ℤ × ℤ} (h : p.2 ≤ 5) :
    halfTag n p = botTag (properHalfK n) p.1 p.2 := by simp [halfTag, h]

private lemma halfTag_mid {n : ℕ} {p : ℤ × ℤ} (h1 : 5 < p.2) (h2 : p.2 ≤ (n : ℤ) - 4) :
    halfTag n p = midTag (properHalfK n) n p.1 p.2 := by simp [halfTag, not_le.mpr h1, h2]

private lemma halfTag_top {n : ℕ} {p : ℤ × ℤ} (h1 : 5 < p.2) (h2 : (n : ℤ) - 4 < p.2) :
    halfTag n p = topTag (properHalfK n) n p.1 p.2 := by
  simp [halfTag, not_le.mpr h1, not_le.mpr h2]

private lemma nodup_flatten_of_tag {α : Type*} (tag : α → ℕ) :
    ∀ (Ls : List (List α)) (k : ℕ),
      (∀ i (hi : i < Ls.length), Ls[i].Nodup ∧ ∀ p ∈ Ls[i], tag p = k + i) →
      Ls.flatten.Nodup
  | [], _, _ => by simp
  | L :: Ls, k, h => by
    rw [List.flatten_cons, List.nodup_append]
    have h0 := h 0 (by simp); simp only [List.getElem_cons_zero, add_zero] at h0
    refine ⟨h0.1, nodup_flatten_of_tag tag Ls (k + 1) fun i hi ↦ ?_, fun p hpL q hqLs hpq ↦ ?_⟩
    · have hi' := h (i + 1) (by simpa using hi)
      simp only [List.getElem_cons_succ] at hi'
      rwa [show k + 1 + i = k + (i + 1) by omega]
    · subst hpq; rw [List.mem_flatten] at hqLs; rcases hqLs with ⟨L', hL', hpL'⟩
      rcases List.mem_iff_getElem.mp hL' with ⟨i, hi, rfl⟩
      have hi' := (h (i + 1) (by simpa using hi)).2 p hpL'
      have h0' := h0.2 p hpL
      omega

private lemma blocks_nodup (n : ℕ) :
    (properHalfBotSaw n).Nodup ∧ properHalfBotBL.Nodup ∧ (properHalfBotH4 n).Nodup ∧
    (properHalfMidBot n).Nodup ∧ (properHalfBotH5 n).Nodup ∧ (properHalfBotBR n).Nodup ∧
    (properHalfRight n).Nodup ∧ (properHalfTopTR n).Nodup ∧ (properHalfTopH5 n).Nodup ∧
    (properHalfMidTopA n).Nodup ∧ (properHalfTopSawHi n).Nodup ∧ (properHalfTopTL n).Nodup ∧
    (properHalfTopSawLo n).Nodup ∧ (properHalfMidTopB n).Nodup := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [botSaw_eq_periodic]
    refine periodicChain_nodup (by decide) fun i j hij _ p hpi hpj ↦ ?_
    rw [mem_shiftList_iff] at hpi hpj
    have b1 : ∀ q ∈ tileBotSaw, q.1 = 0 := by rw [tileBotSaw_def]; decide
    have := b1 _ hpi; have := b1 _ hpj; omega
  · rw [properHalfBotBL_def]; decide
  · rw [botH4_eq_periodic]
    refine periodicChain_nodup (by decide) fun i j hij _ p hpi hpj ↦ ?_
    rw [mem_shiftList_iff] at hpi hpj
    have b1 : ∀ q ∈ tileBotH4, (q.1 = 0 ∧ q.2 = 4) ∨ (q.1 = 1 ∧ 1 ≤ q.2 ∧ q.2 ≤ 3) := by
      rw [tileBotH4_def]; decide
    rcases b1 _ hpi with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;>
      rcases b1 _ hpj with ⟨h1', h2'⟩ | ⟨h1', h2', h3'⟩ <;> omega
  · rw [properHalfMidBot_def, nodup_shiftList]; decide
  · rw [botH5_eq_periodic]
    refine periodicChain_nodup (by decide) fun i j hij _ p hpi hpj ↦ ?_
    rw [mem_shiftList_iff] at hpi hpj
    have b1 : ∀ q ∈ tileBotH5, (q.1 = 0 ∧ q.2 = 5) ∨ (q.1 = 1 ∧ 1 ≤ q.2 ∧ q.2 ≤ 4) := by
      rw [tileBotH5_def]; decide
    rcases b1 _ hpi with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;>
      rcases b1 _ hpj with ⟨h1', h2'⟩ | ⟨h1', h2', h3'⟩ <;> omega
  · rw [properHalfBotBR_def]
    by_cases he : n % 2 = 0 <;> simp only [he, ↓reduceIte, nodup_shiftList] <;> decide
  · by_cases he : n % 2 = 0
    · rw [rightE_eq_periodic he]
      refine periodicChain_nodup (by decide) fun i j hij _ p hpi hpj ↦ ?_
      rw [mem_shiftList_iff] at hpi hpj
      have b1 : ∀ q ∈ tileRightE, q.2 = 0 := by rw [tileRightE_def]; decide
      have := b1 _ hpi; have := b1 _ hpj; omega
    · rw [rightO_eq_periodic he]
      refine periodicChain_nodup (by decide) fun i j hij _ p hpi hpj ↦ ?_
      rw [mem_shiftList_iff] at hpi hpj
      have b1 : ∀ q ∈ tileRightO, 0 ≤ q.2 ∧ q.2 ≤ 1 := by rw [tileRightO_def]; decide
      have := b1 _ hpi; have := b1 _ hpj; omega
  · rw [properHalfTopTR_def]
    by_cases he : n % 2 = 0 <;> simp only [he, ↓reduceIte, nodup_shiftList] <;> decide
  · rw [topH5_eq_periodic]
    refine periodicChain_nodup (by decide) fun i j hij _ p hpi hpj ↦ ?_
    rw [mem_shiftList_iff] at hpi hpj
    have b1 : ∀ q ∈ tileTopH5, (q.1 = 1 ∧ q.2 = 0) ∨ (q.1 = 0 ∧ 1 ≤ q.2 ∧ q.2 ≤ 4) := by
      rw [tileTopH5_def]; decide
    rcases b1 _ hpi with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;>
      rcases b1 _ hpj with ⟨h1', h2'⟩ | ⟨h1', h2', h3'⟩ <;> omega
  · rw [properHalfMidTopA_def]; exact List.nodup_singleton _
  · rw [topSawHi_eq_periodic]
    refine periodicChain_nodup (by decide) fun i j hij _ p hpi hpj ↦ ?_
    rw [mem_shiftList_iff] at hpi hpj
    have b1 : ∀ q ∈ tileTopSawHi, q.1 = 0 := by rw [tileTopSawHi_def]; decide
    have := b1 _ hpi; have := b1 _ hpj; omega
  · rw [properHalfTopTL_def, nodup_shiftList]; decide
  · rw [topSawLo_eq_periodic]
    refine periodicChain_nodup (by decide) fun i j hij _ p hpi hpj ↦ ?_
    rw [mem_shiftList_iff] at hpi hpj
    have b1 : ∀ q ∈ tileTopSawLo, q.1 = 0 := by rw [tileTopSawLo_def]; decide
    have := b1 _ hpi; have := b1 _ hpj; omega
  · rw [properHalfMidTopB_def, nodup_shiftList]; decide

/-- All vertices of `properHalfVertices n` are pairwise distinct for `12 ≤ n`. -/
theorem properHalfVertices_nodup {n : ℕ} (hn : 12 ≤ n) : (properHalfVertices n).Nodup := by
  have hk := properHalfK_spec hn
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ := blocks_nodup n
  let Ls : List (List (ℤ × ℤ)) :=
    [properHalfM n, properHalfBotSaw n, properHalfBotBL, properHalfBotH4 n, properHalfMidBot n,
      properHalfBotH5 n, properHalfBotBR n, properHalfRight n, properHalfTopTR n,
      properHalfTopH5 n, properHalfMidTopA n, properHalfTopSawHi n, properHalfTopTL n,
      properHalfTopSawLo n, properHalfMidTopB n]
  have hflat : properHalfVertices n = Ls.flatten := by
    simp [Ls, properHalfVertices_def, List.append_assoc]
  rw [hflat]
  refine nodup_flatten_of_tag (halfTag n) Ls 0 fun i hi ↦ ?_
  match i with
  | 0 =>
    refine ⟨properHalfM_nodup hn, fun p hp ↦ ?_⟩
    rcases (mem_properHalfM_iff hn).mp hp with h | h <;>
      · rw [halfTag_mid (by omega) (by omega)]; simp only [midTag]; split_ifs <;> omega
  | 1 =>
    refine ⟨n1, fun p hp ↦ ?_⟩
    rcases botSaw_mem_spec hn hp with ⟨h1, h2, h3 | h3⟩
    · rw [halfTag_bot (by omega)]; simp only [botTag]; split_ifs <;> omega
    · rw [halfTag_mid (by omega) (by omega)]; simp only [midTag]; split_ifs <;> omega
  | 2 =>
    refine ⟨n2, fun p hp ↦ ?_⟩
    have hb := botBL_mem_spec hp
    by_cases hy : p.2 ≤ 5
    · rw [halfTag_bot hy]; simp only [botTag]; split_ifs <;> omega
    · rw [halfTag_mid (by omega) (by omega)]; simp only [midTag]; split_ifs <;> omega
  | 3 =>
    refine ⟨n3, fun p hp ↦ ?_⟩
    rcases botH4_mem_spec hn hp with h | h <;>
      · rw [halfTag_bot (by omega)]; simp only [botTag]; split_ifs <;> omega
  | 4 =>
    refine ⟨n4, fun p hp ↦ ?_⟩
    rcases midBot_mem_spec hp with ⟨h1, h2⟩ | h <;>
      · rw [halfTag_bot (by omega)]; simp only [botTag]; split_ifs <;> omega
  | 5 =>
    refine ⟨n5, fun p hp ↦ ?_⟩
    rcases botH5_mem_spec hn hp with h | h <;>
      · rw [halfTag_bot (by omega)]; simp only [botTag]; split_ifs <;> omega
  | 6 =>
    refine ⟨n6, fun p hp ↦ ?_⟩
    rcases botBR_mem_spec hn hp with ⟨h1, h2⟩ | h <;>
      · rw [halfTag_bot (by omega)]; simp only [botTag]; split_ifs <;> omega
  | 7 =>
    refine ⟨n7, fun p hp ↦ ?_⟩
    have hb := right_mem_spec hn hp
    rw [halfTag_mid (by omega) (by omega)]; simp only [midTag]; split_ifs <;> omega
  | 8 =>
    refine ⟨n8, fun p hp ↦ ?_⟩
    have hb := topTR_mem_spec hn hp
    rw [halfTag_top (by omega) (by omega)]; simp only [topTag]; split_ifs <;> omega
  | 9 =>
    refine ⟨n9, fun p hp ↦ ?_⟩
    rcases topH5_mem_spec hn hp with h | h
    · rw [halfTag_top (by omega) (by omega)]; simp only [topTag]; split_ifs <;> omega
    · rw [halfTag_mid (by omega) (by omega)]; simp only [midTag]; split_ifs <;> omega
  | 10 =>
    refine ⟨n10, fun p hp ↦ ?_⟩
    dsimp [Ls] at hp; rw [properHalfMidTopA_def, List.mem_singleton] at hp
    have hx : p.1 = (properHalfK n : ℤ) := by rw [hp]
    have hy : p.2 = (n : ℤ) := by rw [hp]
    rw [halfTag_top (by omega) (by omega)]; simp only [topTag]; split_ifs <;> omega
  | 11 =>
    refine ⟨n11, fun p hp ↦ ?_⟩
    have hb := topSawHi_mem_spec hn hp
    rw [halfTag_top (by omega) (by omega)]; simp only [topTag]; split_ifs <;> omega
  | 12 =>
    refine ⟨n12, fun p hp ↦ ?_⟩
    have hb := topTL_mem_spec hp
    rw [halfTag_top (by omega) (by omega)]; simp only [topTag]; split_ifs <;> omega
  | 13 =>
    refine ⟨n13, fun p hp ↦ ?_⟩
    have hb := topSawLo_mem_spec hn hp
    rw [halfTag_top (by omega) (by omega)]; simp only [topTag]; split_ifs <;> omega
  | 14 =>
    refine ⟨n14, fun p hp ↦ ?_⟩
    rcases midTopB_mem_spec hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [halfTag_top (by omega) (by omega)]; simp only [topTag]; split_ifs <;> omega
    · rw [halfTag_top (by omega) (by omega)]; simp only [topTag]; split_ifs <;> omega
    · rw [halfTag_mid (by omega) (by omega)]; simp only [midTag]; split_ifs <;> omega
    · rw [halfTag_top (by omega) (by omega)]; simp only [topTag]; split_ifs <;> omega
  | m + 15 => simp [Ls] at hi

/-! ### Boundary chain splits -/

/-- Boundary portion of `properHalfVertices n` following `properHalfM n`. -/
def properHalfBoundary (n : ℕ) : List (ℤ × ℤ) :=
  properHalfBotSaw n ++ properHalfBotBL ++ properHalfBotH4 n ++ properHalfMidBot n ++
    properHalfBotH5 n ++ properHalfBotBR n ++ properHalfRight n ++ properHalfTopTR n ++
    properHalfTopH5 n ++ properHalfMidTopA n ++ properHalfTopSawHi n ++ properHalfTopTL n ++
    properHalfTopSawLo n ++ properHalfMidTopB n

lemma properHalfBoundary_def (n : ℕ) :
    properHalfBoundary n =
      properHalfBotSaw n ++ properHalfBotBL ++ properHalfBotH4 n ++ properHalfMidBot n ++
        properHalfBotH5 n ++ properHalfBotBR n ++ properHalfRight n ++ properHalfTopTR n ++
        properHalfTopH5 n ++ properHalfMidTopA n ++ properHalfTopSawHi n ++ properHalfTopTL n ++
        properHalfTopSawLo n ++ properHalfMidTopB n := by rfl

lemma properHalfVertices_eq_M_append (n : ℕ) :
    properHalfVertices n = properHalfM n ++ properHalfBoundary n := by
  simp [properHalfVertices_def, properHalfBoundary_def, List.append_assoc]

private lemma shiftList_eq_of_const {a b a' b' : ℤ} (c d : ℤ) {xs ys : List (ℤ × ℤ)}
    (ha : a - a' = c) (hb : b - b' = d) (h : ys = xs.map fun p ↦ (p.1 + c, p.2 + d)) :
    shiftList a b xs = shiftList a' b' ys := by
  have h1 : ys = shiftList c d xs := by
    rw [h, shiftList_def]
    exact List.map_congr_left fun p _ ↦ by simp [shiftPt_def]
  rw [h1, shiftList_shiftList, ← ha, ← hb]; congr 1 <;> ring

private lemma shiftList_zero_zero (xs : List (ℤ × ℤ)) : shiftList 0 0 xs = xs := by
  rw [shiftList_def]
  induction xs with
  | nil => rfl
  | cons p xs ih => simp [shiftPt_def, ih]

private lemma periodicChain_split_first {m : ℕ} (hm : 1 ≤ m) (a₀ b₀ da db : ℤ)
    (T₀ : List (ℤ × ℤ)) :
    ∃ R, periodicChain m a₀ b₀ da db T₀ = shiftList a₀ b₀ T₀ ++ R := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [periodicChain_def, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  simp only [Nat.cast_zero, zero_mul, add_zero]
  exact ⟨_, rfl⟩

private lemma periodicChain_split_last {m : ℕ} (hm : 1 ≤ m) (a₀ b₀ da db : ℤ)
    (T₀ : List (ℤ × ℤ)) :
    ∃ I, periodicChain m a₀ b₀ da db T₀ =
      I ++ shiftList (a₀ + ((m - 1 : ℕ) : ℤ) * da) (b₀ + ((m - 1 : ℕ) : ℤ) * db) T₀ := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [periodicChain_def, List.range_succ, List.flatMap_append, List.flatMap_singleton]
  simp only [Nat.succ_sub_one]
  exact ⟨_, rfl⟩

lemma bot_tile_splits {n : ℕ} (hn : 12 ≤ n) :
    (∃ R, properHalfBotSaw n = [((properHalfK n : ℤ), 6), ((properHalfK n : ℤ), 5)] ++ R) ∧
    (∃ I, properHalfBotSaw n = I ++ [(3, 6), (3, 5)]) ∧
    (∃ R, properHalfBotH4 n = [(3, 1), (3, 2), (2, 4), (3, 3)] ++ R) ∧
    (∃ I, properHalfBotH4 n =
      I ++ shiftList (properHalfK n) 0 [(-1, 1), (-1, 2), (-2, 4), (-1, 3)]) ∧
    (∃ R, properHalfBotH5 n =
      shiftList (properHalfK n) 0 [(2, 1), (2, 2), (1, 5), (2, 3), (2, 4)] ++ R) ∧
    (∃ I, properHalfBotH5 n =
      I ++ shiftList (2 * (properHalfK n : ℤ)) 0 [(0, 1), (0, 2), (-1, 5), (0, 3), (0, 4)]) := by
  have hk := (properHalfK_spec hn).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [botSaw_eq_periodic]
    obtain ⟨R, hR⟩ := periodicChain_split_first (by omega : 1 ≤ properHalfK n - 2)
      (properHalfK n) 0 (-1) 0 tileBotSaw
    exact ⟨R, by simpa [shiftList_def, shiftPt_def, tileBotSaw_def] using hR⟩
  · rw [botSaw_eq_periodic]
    obtain ⟨I, hI⟩ := periodicChain_split_last (by omega : 1 ≤ properHalfK n - 2)
      (properHalfK n) 0 (-1) 0 tileBotSaw
    refine ⟨I, ?_⟩
    rw [hI, tileBotSaw_def]; congr 1
    exact (shiftList_eq_of_const 3 0 (by omega) (by omega) rfl).trans (shiftList_zero_zero _)
  · rw [botH4_eq_periodic]
    obtain ⟨R, hR⟩ := periodicChain_split_first (by omega : 1 ≤ properHalfK n - 3) 2 0 1 0 tileBotH4
    exact ⟨R, by simpa [shiftList_def, shiftPt_def, tileBotH4_def] using hR⟩
  · rw [botH4_eq_periodic]
    obtain ⟨I, hI⟩ := periodicChain_split_last (by omega : 1 ≤ properHalfK n - 3) 2 0 1 0 tileBotH4
    refine ⟨I, ?_⟩
    rw [hI, tileBotH4_def]; congr 1
    exact shiftList_eq_of_const (-2) 0 (by omega) (by omega) rfl
  · rw [botH5_eq_periodic]
    obtain ⟨R, hR⟩ := periodicChain_split_first (by omega : 1 ≤ properHalfK n - 1)
      ((properHalfK n : ℤ) + 1) 0 1 0 tileBotH5
    refine ⟨R, ?_⟩
    rw [hR, tileBotH5_def]; congr 1
    exact shiftList_eq_of_const 1 0 (by omega) (by omega) rfl
  · rw [botH5_eq_periodic]
    obtain ⟨I, hI⟩ := periodicChain_split_last (by omega : 1 ≤ properHalfK n - 1)
      ((properHalfK n : ℤ) + 1) 0 1 0 tileBotH5
    refine ⟨I, ?_⟩
    rw [hI, tileBotH5_def]; congr 1
    exact shiftList_eq_of_const (-1) 0 (by omega) (by omega) rfl

lemma top_tile_splits {n : ℕ} (hn : 12 ≤ n) :
    (∃ R, properHalfRight n = shiftList (2 * (properHalfK n : ℤ)) 0
      (if n % 2 = 0 then [(1, 6), (2, 6)]
       else [(1, 6), (2, 6), (1, 7), (3, 6), (2, 7), (3, 7)]) ++ R) ∧
    (∃ I, properHalfRight n = I ++ shiftList (2 * (properHalfK n : ℤ)) ((n : ℤ) - 4)
      (if n % 2 = 0 then [(1, 0), (2, 0)]
       else [(1, -1), (2, -1), (1, 0), (3, -1), (2, 0), (3, 0)])) ∧
    (∃ R, properHalfTopH5 n = shiftList (2 * (properHalfK n : ℤ)) ((n : ℤ) - 4)
      [(-1, 4), (-1, 3), (0, 0), (-1, 2), (-1, 1)] ++ R) ∧
    (∃ I, properHalfTopH5 n = I ++ shiftList (properHalfK n) ((n : ℤ) - 4)
      [(1, 4), (1, 3), (2, 0), (1, 2), (1, 1)]) ∧
    (∃ R, properHalfTopSawHi n =
      shiftList (properHalfK n) ((n : ℤ) - 4) [(-1, 4), (-1, 3)] ++ R) ∧
    (∃ I, properHalfTopSawHi n = I ++ shiftList 0 ((n : ℤ) - 4) [(3, 4), (3, 3)]) ∧
    (∃ R, properHalfTopSawLo n = shiftList 0 ((n : ℤ) - 4) [(3, 1), (3, 2)] ++ R) ∧
    (∃ I, properHalfTopSawLo n =
      I ++ shiftList (properHalfK n) ((n : ℤ) - 4) [(-1, 1), (-1, 2)]) := by
  have hk := properHalfK_spec hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases he : n % 2 = 0
    · simp only [he, ↓reduceIte]; rw [rightE_eq_periodic he]
      obtain ⟨R, hR⟩ := periodicChain_split_first (by omega : 1 ≤ n - 9)
        (2 * (properHalfK n : ℤ)) 6 0 1 tileRightE
      refine ⟨R, ?_⟩
      rw [hR, tileRightE_def]; congr 1
      exact shiftList_eq_of_const 0 6 (by omega) (by omega) rfl
    · simp only [he, ↓reduceIte]; rw [rightO_eq_periodic he]
      obtain ⟨R, hR⟩ := periodicChain_split_first (by omega : 1 ≤ (n - 9) / 2)
        (2 * (properHalfK n : ℤ)) 6 0 2 tileRightO
      refine ⟨R, ?_⟩
      rw [hR, tileRightO_def]; congr 1
      exact shiftList_eq_of_const 0 6 (by omega) (by omega) rfl
  · by_cases he : n % 2 = 0
    · simp only [he, ↓reduceIte]; rw [rightE_eq_periodic he]
      obtain ⟨I, hI⟩ := periodicChain_split_last (by omega : 1 ≤ n - 9)
        (2 * (properHalfK n : ℤ)) 6 0 1 tileRightE
      refine ⟨I, ?_⟩
      rw [hI, tileRightE_def]; congr 1
      exact shiftList_eq_of_const 0 0 (by omega) (by omega) rfl
    · simp only [he, ↓reduceIte]; rw [rightO_eq_periodic he]
      obtain ⟨I, hI⟩ := periodicChain_split_last (by omega : 1 ≤ (n - 9) / 2)
        (2 * (properHalfK n : ℤ)) 6 0 2 tileRightO
      refine ⟨I, ?_⟩
      rw [hI, tileRightO_def]; congr 1
      exact shiftList_eq_of_const 0 (-1) (by omega) (by omega) rfl
  · rw [topH5_eq_periodic]
    obtain ⟨R, hR⟩ := periodicChain_split_first (by omega : 1 ≤ properHalfK n - 1)
      (2 * (properHalfK n : ℤ) - 1) ((n : ℤ) - 4) (-1) 0 tileTopH5
    refine ⟨R, ?_⟩
    rw [hR, tileTopH5_def]; congr 1
    exact shiftList_eq_of_const (-1) 0 (by omega) (by omega) rfl
  · rw [topH5_eq_periodic]
    obtain ⟨I, hI⟩ := periodicChain_split_last (by omega : 1 ≤ properHalfK n - 1)
      (2 * (properHalfK n : ℤ) - 1) ((n : ℤ) - 4) (-1) 0 tileTopH5
    refine ⟨I, ?_⟩
    rw [hI, tileTopH5_def]; congr 1
    exact shiftList_eq_of_const 1 0 (by omega) (by omega) rfl
  · rw [topSawHi_eq_periodic]
    obtain ⟨R, hR⟩ := periodicChain_split_first (by omega : 1 ≤ properHalfK n - 3)
      ((properHalfK n : ℤ) - 1) ((n : ℤ) - 4) (-1) 0 tileTopSawHi
    refine ⟨R, ?_⟩
    rw [hR, tileTopSawHi_def]; congr 1
    exact shiftList_eq_of_const (-1) 0 (by omega) (by omega) rfl
  · rw [topSawHi_eq_periodic]
    obtain ⟨I, hI⟩ := periodicChain_split_last (by omega : 1 ≤ properHalfK n - 3)
      ((properHalfK n : ℤ) - 1) ((n : ℤ) - 4) (-1) 0 tileTopSawHi
    refine ⟨I, ?_⟩
    rw [hI, tileTopSawHi_def]; congr 1
    exact shiftList_eq_of_const 3 0 (by omega) (by omega) rfl
  · rw [topSawLo_eq_periodic]
    obtain ⟨R, hR⟩ := periodicChain_split_first (by omega : 1 ≤ properHalfK n - 3)
      3 ((n : ℤ) - 4) 1 0 tileTopSawLo
    refine ⟨R, ?_⟩
    rw [hR, tileTopSawLo_def]; congr 1
    exact shiftList_eq_of_const 3 0 (by omega) (by omega) rfl
  · rw [topSawLo_eq_periodic]
    obtain ⟨I, hI⟩ := periodicChain_split_last (by omega : 1 ≤ properHalfK n - 3)
      3 ((n : ℤ) - 4) 1 0 tileTopSawLo
    refine ⟨I, ?_⟩
    rw [hI, tileTopSawLo_def]; congr 1
    exact shiftList_eq_of_const (-1) 0 (by omega) (by omega) rfl

lemma properHalfBoundary_head2 {n : ℕ} (hn : 12 ≤ n) :
    ∃ R, properHalfBoundary n = ((properHalfK n : ℤ), 6) :: ((properHalfK n : ℤ), 5) :: R := by
  obtain ⟨⟨R, hR⟩, _⟩ := bot_tile_splits hn
  rw [properHalfBoundary_def, hR]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  exact ⟨_, rfl⟩

lemma properHalfBoundary_last2 (n : ℕ) :
    ∃ I, properHalfBoundary n =
      I ++ [((properHalfK n : ℤ) + 1, (n : ℤ) - 4), ((properHalfK n : ℤ), (n : ℤ) - 3)] := by
  rw [properHalfBoundary_def, properHalfMidTopB_def, shiftList_def]
  simp only [List.map_cons, List.map_nil, shiftPt_def]
  have h1 : [(0 + (properHalfK n : ℤ), 2 + ((n : ℤ) - 4)),
      (0 + (properHalfK n : ℤ), 3 + ((n : ℤ) - 4)),
      (1 + (properHalfK n : ℤ), 0 + ((n : ℤ) - 4)),
      (0 + (properHalfK n : ℤ), 1 + ((n : ℤ) - 4))] =
      [(0 + (properHalfK n : ℤ), 2 + ((n : ℤ) - 4)),
        (0 + (properHalfK n : ℤ), 3 + ((n : ℤ) - 4))] ++
      [((properHalfK n : ℤ) + 1, (n : ℤ) - 4), ((properHalfK n : ℤ), (n : ℤ) - 3)] := by
    simp only [List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq,
      and_true, true_and]
    exact ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩
  rw [h1, ← List.append_assoc]
  exact ⟨_, rfl⟩

end Papers.arxiv_2311_03011
