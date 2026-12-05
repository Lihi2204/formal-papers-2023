module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Christian Clemen, Adam Zsolt Wagner,
   "A note on balanced edge-colorings avoiding rainbow cliques of size four", arXiv:2303.15476,
   https://arxiv.org/abs/2303.15476. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.Balanced

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Balanced 6-Coloring of `K₁₃` Avoiding Rainbow `K₄`

This module formalizes the explicit balanced 6-coloring of the complete graph `K₁₃` avoiding
rainbow copies of `K₄` constructed by Clemen and Wagner (`arXiv:2303.15476`), given both by its
13x13 adjacency matrix and by its explicit color-class edge lists, together with proofs that the
two descriptions coincide, that every color class is `2`-regular, and that no four vertices induce
a rainbow `K₄`.

## Main declarations

- `Papers.arxiv_2303_15476.figureOneMatrix`: the 13x13 color matrix (`1..6` shifted to
  `0..5 : Fin 6`, diagonal `0` mapped to `0`).
- `Papers.arxiv_2303_15476.figureOneColoring`: the resulting
  `SimpleGraph.TopEdgeLabeling (Fin 13) (Fin 6)`, with `@[simp] theorem figureOneColoring_get`.
- `Papers.arxiv_2303_15476.tikzColorGraph`: the six color-class graphs `Fin 6 → SimpleGraph
  (Fin 13)` defined directly from the explicit edge lists (`red = 0`, `blue = 1`, `green = 2`,
  `brown = 3`, `gray = 4`, `yellow = 5`, vertices `1..13` shifted to `0..12`), with
  `figureOneColoring_labelGraph_eq_tikzColorGraph`.
- `Papers.arxiv_2303_15476.figureOneColoring_isRegularColoring`,
  `Papers.arxiv_2303_15476.figureOneColoring_isBalanced`: `2`-regularity and balancedness.
- `Papers.arxiv_2303_15476.figureOneColoring_rainbowCliqueFree_four`: absence of rainbow `K₄`.
- `Papers.arxiv_2303_15476.figureOneColoring_witness`: bundled non-vacuity and non-degeneracy
  witness.

## Source correspondence

Corresponds to `rainbowK4.tex`:
-  (13x13 adjacency matrix): `figureOneMatrix`, `figureOneColoring`,
  `figureOneColoring_get`.
-  (TikZ drawing edge lists): `tikzColorGraph`,
  `figureOneColoring_labelGraph_eq_tikzColorGraph`.
- Section 1 discussion of Figure : `figureOneColoring_isRegularColoring`,
  `figureOneColoring_isBalanced`, `figureOneColoring_rainbowCliqueFree_four`, and
  `figureOneColoring_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_15476

/-! ### 1. Matrix Definition and Complete-Graph Edge Labeling -/

/-- Explicit 13x13 color matrix on `Fin 13` with values in `Fin 6` (obtained by shifting the
off-diagonal entries `1..6` to `0..5` and mapping the unused diagonal `0` entries to `0`). -/
@[expose] def figureOneMatrix (x y : Fin 13) : Fin 6 :=
  let rows : Vector (Vector (Fin 6) 13) 13 := #v[
    #v[0, 1, 4, 3, 0, 2, 2, 5, 3, 1, 5, 4, 0],
    #v[1, 0, 2, 5, 4, 5, 3, 0, 2, 0, 3, 4, 1],
    #v[4, 2, 0, 4, 3, 1, 5, 2, 0, 5, 1, 0, 3],
    #v[3, 5, 4, 0, 1, 3, 4, 1, 0, 2, 2, 0, 5],
    #v[0, 4, 3, 1, 0, 2, 0, 5, 1, 4, 3, 5, 2],
    #v[2, 5, 1, 3, 2, 0, 0, 3, 4, 5, 4, 1, 0],
    #v[2, 3, 5, 4, 0, 0, 0, 1, 4, 3, 1, 5, 2],
    #v[5, 0, 2, 1, 5, 3, 1, 0, 2, 4, 0, 3, 4],
    #v[3, 2, 0, 0, 1, 4, 4, 2, 0, 3, 5, 1, 5],
    #v[1, 0, 5, 2, 4, 5, 3, 4, 3, 0, 0, 2, 1],
    #v[5, 3, 1, 2, 3, 4, 1, 0, 5, 0, 0, 2, 4],
    #v[4, 4, 0, 0, 5, 1, 5, 3, 1, 2, 2, 0, 3],
    #v[0, 1, 3, 5, 2, 0, 2, 4, 5, 1, 4, 3, 0]
  ]
  rows[x][y]

private theorem figureOneMatrix_symm :
    ∀ x y : Fin 13, figureOneMatrix y x = figureOneMatrix x y := by
  decide

/-- The balanced 6-coloring of `K₁₃` defined by `figureOneMatrix`. -/
def figureOneColoring : SimpleGraph.TopEdgeLabeling (Fin 13) (Fin 6) :=
  SimpleGraph.EdgeLabeling.mk (fun x y _ ↦ figureOneMatrix x y)
    (fun x y _ ↦ figureOneMatrix_symm x y)

/-- Evaluation of `figureOneColoring.get` in terms of `figureOneMatrix`. -/
@[simp]
theorem figureOneColoring_get {x y : Fin 13} (h : x ≠ y) :
    figureOneColoring.get x y h = figureOneMatrix x y := by
  rw [figureOneColoring, SimpleGraph.EdgeLabeling.get_mk]

/-! ### 2. Explicit Color-Class Graphs and Equivalence -/

private def tikzEdges : Fin 6 → List (Fin 13 × Fin 13)
  | 0 => [(0, 4), (0, 12), (1, 7), (1, 9), (2, 8), (2, 11), (3, 8),
          (3, 11), (4, 6), (5, 6), (5, 12), (7, 10), (9, 10)]
  | 1 => [(0, 1), (0, 9), (1, 12), (2, 5), (2, 10), (3, 4), (3, 7),
          (4, 8), (5, 11), (6, 7), (6, 10), (8, 11), (9, 12)]
  | 2 => [(0, 5), (0, 6), (1, 2), (1, 8), (2, 7), (3, 9), (3, 10),
          (4, 5), (4, 12), (6, 12), (7, 8), (9, 11), (10, 11)]
  | 3 => [(0, 3), (0, 8), (1, 6), (1, 10), (2, 4), (2, 12), (3, 5),
          (4, 10), (5, 7), (6, 9), (7, 11), (8, 9), (11, 12)]
  | 4 => [(0, 2), (0, 11), (1, 4), (1, 11), (2, 3), (3, 6), (4, 9),
          (5, 8), (5, 10), (6, 8), (7, 9), (7, 12), (10, 12)]
  | 5 => [(0, 7), (0, 10), (1, 3), (1, 5), (2, 6), (2, 9), (3, 12),
          (4, 7), (4, 11), (5, 9), (6, 11), (8, 10), (8, 12)]

/-- The six monochromatic subgraphs on `Fin 13` defined directly from the explicit edge lists
(`red = 0`, `blue = 1`, `green = 2`, `brown = 3`, `gray = 4`, `yellow = 5`, vertices `1..13`
shifted to `0..12`). -/
def tikzColorGraph (c : Fin 6) : SimpleGraph (Fin 13) where
  Adj x y := x ≠ y ∧ ((x, y) ∈ tikzEdges c ∨ (y, x) ∈ tikzEdges c)
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

private lemma labelGraph_eq_tikz_aux (c : Fin 6)
    (h : ∀ x y : Fin 13,
      (x ≠ y ∧ figureOneMatrix x y = c) ↔
        (x ≠ y ∧ ((x, y) ∈ tikzEdges c ∨ (y, x) ∈ tikzEdges c))) :
    figureOneColoring.labelGraph c = tikzColorGraph c := by
  ext x y
  rw [SimpleGraph.TopEdgeLabeling.labelGraph_adj]
  simp only [figureOneColoring_get, exists_prop]
  exact h x y

/-- Each color class `figureOneColoring.labelGraph c` coincides with the corresponding edge-list
graph `tikzColorGraph c`. -/
theorem figureOneColoring_labelGraph_eq_tikzColorGraph :
    ∀ c : Fin 6, figureOneColoring.labelGraph c = tikzColorGraph c := by
  intro c
  fin_cases c
  · exact labelGraph_eq_tikz_aux 0 (by decide)
  · exact labelGraph_eq_tikz_aux 1 (by decide)
  · exact labelGraph_eq_tikz_aux 2 (by decide)
  · exact labelGraph_eq_tikz_aux 3 (by decide)
  · exact labelGraph_eq_tikz_aux 4 (by decide)
  · exact labelGraph_eq_tikz_aux 5 (by decide)

/-! ### 3. Regularity and Balancedness -/

private lemma neighborSet_labelGraph_eq (c : Fin 6) (v : Fin 13) :
    (figureOneColoring.labelGraph c).neighborSet v =
      ↑(Finset.univ.filter fun w ↦ v ≠ w ∧ figureOneMatrix v w = c) := by
  ext w
  simp only [SimpleGraph.mem_neighborSet, SimpleGraph.TopEdgeLabeling.labelGraph_adj,
    figureOneColoring_get, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
    exists_prop]

private lemma card_filter_eq_two (c : Fin 6)
    (h : ∀ v : Fin 13, (Finset.univ.filter fun w ↦ v ≠ w ∧ figureOneMatrix v w = c).card = 2)
    (v : Fin 13) : ((figureOneColoring.labelGraph c).neighborSet v).encard = 2 := by
  rw [neighborSet_labelGraph_eq, Set.encard_coe_eq_coe_finsetCard, h v]
  rfl

/-- Every color class of `figureOneColoring` is a `2`-factor of `K₁₃`. -/
theorem figureOneColoring_isRegularColoring : figureOneColoring.IsRegularColoring 2 := by
  rw [SimpleGraph.EdgeLabeling.isRegularColoring_iff_encard]
  intro c
  fin_cases c
  · exact card_filter_eq_two 0 (by decide)
  · exact card_filter_eq_two 1 (by decide)
  · exact card_filter_eq_two 2 (by decide)
  · exact card_filter_eq_two 3 (by decide)
  · exact card_filter_eq_two 4 (by decide)
  · exact card_filter_eq_two 5 (by decide)

/-- The coloring `figureOneColoring` of `K₁₃` is balanced. -/
theorem figureOneColoring_isBalanced : figureOneColoring.IsBalanced :=
  figureOneColoring_isRegularColoring.isBalanced

/-! ### 4. Absence of Rainbow `K₄` -/

private def bitmask6 (c0 c1 c2 c3 c4 c5 : Fin 6) : ℕ :=
  (1 <<< c0.1) ||| (1 <<< c1.1) ||| (1 <<< c2.1) |||
    (1 <<< c3.1) ||| (1 <<< c4.1) ||| (1 <<< c5.1)

private lemma shift_lt_64 (c : Fin 6) : 1 <<< c.1 < 64 := by
  fin_cases c <;> decide

private lemma or_lt_64 {a b : ℕ} (ha : a < 64) (hb : b < 64) : a ||| b < 64 :=
  Nat.or_lt_two_pow (n := 6) ha hb

private lemma bitmask6_lt (c0 c1 c2 c3 c4 c5 : Fin 6) :
    bitmask6 c0 c1 c2 c3 c4 c5 < 64 :=
  or_lt_64 (or_lt_64 (or_lt_64 (or_lt_64 (or_lt_64
    (shift_lt_64 c0) (shift_lt_64 c1)) (shift_lt_64 c2))
    (shift_lt_64 c3)) (shift_lt_64 c4)) (shift_lt_64 c5)

private lemma testBit_shift_self (c : Fin 6) : Nat.testBit (1 <<< c.1) c.1 = true := by
  fin_cases c <;> decide

private lemma mem_list6_of_nodup {c0 c1 c2 c3 c4 c5 : Fin 6}
    (h : ([c0, c1, c2, c3, c4, c5] : List (Fin 6)).Nodup) (k : Fin 6) :
    k = c0 ∨ k = c1 ∨ k = c2 ∨ k = c3 ∨ k = c4 ∨ k = c5 := by
  let l : List (Fin 6) := [c0, c1, c2, c3, c4, c5]
  have hcard : l.toFinset.card = 6 := by
    rw [List.toFinset_card_of_nodup h]
    rfl
  have huniv : l.toFinset = Finset.univ := Finset.eq_univ_of_card l.toFinset hcard
  have hmem : k ∈ l := by
    rw [← List.mem_toFinset, huniv]
    exact Finset.mem_univ k
  simpa [l] using hmem

private lemma testBit_bitmask6_of_mem {c0 c1 c2 c3 c4 c5 k : Fin 6}
    (hk : k = c0 ∨ k = c1 ∨ k = c2 ∨ k = c3 ∨ k = c4 ∨ k = c5) :
    Nat.testBit (bitmask6 c0 c1 c2 c3 c4 c5) k.1 = true := by
  simp only [bitmask6, Nat.testBit_or, Bool.or_eq_true, or_assoc]
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (testBit_shift_self _)
  · exact Or.inr (Or.inl (testBit_shift_self _))
  · exact Or.inr (Or.inr (Or.inl (testBit_shift_self _)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (testBit_shift_self _))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (testBit_shift_self _)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (testBit_shift_self _)))))

private lemma bitmask6_eq_63_of_nodup {c0 c1 c2 c3 c4 c5 : Fin 6}
    (h : ([c0, c1, c2, c3, c4, c5] : List (Fin 6)).Nodup) :
    bitmask6 c0 c1 c2 c3 c4 c5 = 63 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 6
  · have h1 : Nat.testBit (bitmask6 c0 c1 c2 c3 c4 c5) i = true :=
      testBit_bitmask6_of_mem (mem_list6_of_nodup h ⟨i, hi⟩)
    have h2 : Nat.testBit 63 i = true := by
      interval_cases i <;> decide
    exact h1.trans h2.symm
  · have hge : 6 ≤ i := Nat.le_of_not_lt hi
    have h1 : Nat.testBit (bitmask6 c0 c1 c2 c3 c4 c5) i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitmask6_lt c0 c1 c2 c3 c4 c5)
        (Nat.pow_le_pow_right Nat.zero_lt_two hge))
    have h2 : Nat.testBit 63 i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 63 < 2 ^ 6)
        (Nat.pow_le_pow_right Nat.zero_lt_two hge))
    exact h1.trans h2.symm

private def checkQuad (a b c d : Fin 13) : Bool :=
  bitmask6 (figureOneMatrix a b) (figureOneMatrix a c) (figureOneMatrix a d)
    (figureOneMatrix b c) (figureOneMatrix b d) (figureOneMatrix c d) != 63

private def checkFromD (a b c : Fin 13) (d : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    if hd : d < 13 then
      checkQuad a b c ⟨d, hd⟩ && checkFromD a b c (d + 1) k
    else true

private def checkFromC (a b : Fin 13) (c : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    if hc : c < 13 then
      checkFromD a b ⟨c, hc⟩ (c + 1) (13 - (c + 1)) && checkFromC a b (c + 1) k
    else true

private def checkFromB (a : Fin 13) (b : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    if hb : b < 13 then
      checkFromC a ⟨b, hb⟩ (b + 1) (13 - (b + 1)) && checkFromB a (b + 1) k
    else true

private def checkFromA (a : Fin 13) : Bool :=
  checkFromB a (a.1 + 1) (13 - (a.1 + 1))

private lemma checkQuad_sound {a b c d : Fin 13} (h : checkQuad a b c d = true)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ¬ ([figureOneColoring.get a b hab, figureOneColoring.get a c hac,
        figureOneColoring.get a d had, figureOneColoring.get b c hbc,
        figureOneColoring.get b d hbd, figureOneColoring.get c d hcd] : List (Fin 6)).Nodup := by
  intro hnodup
  simp only [figureOneColoring_get] at hnodup
  have h63 := bitmask6_eq_63_of_nodup hnodup
  simp only [checkQuad, bne_iff_ne, ne_eq] at h
  exact h h63

private lemma checkFromD_sound {a b c d : Fin 13} :
    ∀ (k d₀ : ℕ), d₀ ≤ d.1 → d.1 < d₀ + k →
      checkFromD a b c d₀ k = true → checkQuad a b c d = true := by
  intro k
  induction k with
  | zero => intro d₀ _ hlt _; omega
  | succ k ih =>
    intro d₀ hle hlt hchk
    have hd₀ : d₀ < 13 := by omega
    simp only [checkFromD, hd₀, ↓reduceDIte, Bool.and_eq_true] at hchk
    rcases Nat.eq_or_lt_of_le hle with h_eq | hlt'
    · have hd_eq : (⟨d₀, hd₀⟩ : Fin 13) = d := Fin.ext h_eq
      exact hd_eq ▸ hchk.1
    · exact ih (d₀ + 1) hlt' (by omega) hchk.2

private lemma checkFromC_sound {a b c d : Fin 13} (hcd : c < d) :
    ∀ (k c₀ : ℕ), c₀ ≤ c.1 → c.1 < c₀ + k →
      checkFromC a b c₀ k = true → checkQuad a b c d = true := by
  intro k
  induction k with
  | zero => intro c₀ _ hlt _; omega
  | succ k ih =>
    intro c₀ hle hlt hchk
    have hc₀ : c₀ < 13 := by omega
    simp only [checkFromC, hc₀, ↓reduceDIte, Bool.and_eq_true] at hchk
    rcases Nat.eq_or_lt_of_le hle with h_eq | hlt'
    · have hc_eq : (⟨c₀, hc₀⟩ : Fin 13) = c := Fin.ext h_eq
      rw [hc_eq, h_eq] at hchk
      exact checkFromD_sound (13 - (c.1 + 1)) (c.1 + 1) hcd (by omega) hchk.1
    · exact ih (c₀ + 1) hlt' (by omega) hchk.2

private lemma checkFromB_sound {a b c d : Fin 13} (hbc : b < c) (hcd : c < d) :
    ∀ (k b₀ : ℕ), b₀ ≤ b.1 → b.1 < b₀ + k →
      checkFromB a b₀ k = true → checkQuad a b c d = true := by
  intro k
  induction k with
  | zero => intro b₀ _ hlt _; omega
  | succ k ih =>
    intro b₀ hle hlt hchk
    have hb₀ : b₀ < 13 := by omega
    simp only [checkFromB, hb₀, ↓reduceDIte, Bool.and_eq_true] at hchk
    rcases Nat.eq_or_lt_of_le hle with h_eq | hlt'
    · have hb_eq : (⟨b₀, hb₀⟩ : Fin 13) = b := Fin.ext h_eq
      rw [hb_eq, h_eq] at hchk
      exact checkFromC_sound hcd (13 - (b.1 + 1)) (b.1 + 1) hbc (by omega) hchk.1
    · exact ih (b₀ + 1) hlt' (by omega) hchk.2

private theorem noRainbowFrom0 : checkFromA 0 = true := by decide
private theorem noRainbowFrom1 : checkFromA 1 = true := by decide
private theorem noRainbowFrom2 : checkFromA 2 = true := by decide
private theorem noRainbowFrom3 : checkFromA 3 = true := by decide
private theorem noRainbowFrom4 : checkFromA 4 = true := by decide
private theorem noRainbowFrom5 : checkFromA 5 = true := by decide
private theorem noRainbowFrom6 : checkFromA 6 = true := by decide
private theorem noRainbowFrom7 : checkFromA 7 = true := by decide
private theorem noRainbowFrom8 : checkFromA 8 = true := by decide
private theorem noRainbowFrom9 : checkFromA 9 = true := by decide
private theorem noRainbowFrom10 : checkFromA 10 = true := by decide
private theorem noRainbowFrom11 : checkFromA 11 = true := by decide
private theorem noRainbowFrom12 : checkFromA 12 = true := by decide

private lemma checkFromA_all (a : Fin 13) : checkFromA a = true := by
  fin_cases a
  · exact noRainbowFrom0
  · exact noRainbowFrom1
  · exact noRainbowFrom2
  · exact noRainbowFrom3
  · exact noRainbowFrom4
  · exact noRainbowFrom5
  · exact noRainbowFrom6
  · exact noRainbowFrom7
  · exact noRainbowFrom8
  · exact noRainbowFrom9
  · exact noRainbowFrom10
  · exact noRainbowFrom11
  · exact noRainbowFrom12

/-- The coloring `figureOneColoring` contains no rainbow copy of `K₄`. -/
theorem figureOneColoring_rainbowCliqueFree_four :
    SimpleGraph.RainbowCliqueFree 4 figureOneColoring.labelGraph := by
  rw [SimpleGraph.TopEdgeLabeling.rainbowCliqueFree_four_iff_nodup]
  intro a b c d hab hbc hcd
  have hquad : checkQuad a b c d = true :=
    checkFromB_sound hbc hcd (13 - (a.1 + 1)) (a.1 + 1) hab (by omega) (checkFromA_all a)
  exact checkQuad_sound hquad hab.ne (hab.trans hbc).ne
    (hab.trans (hbc.trans hcd)).ne hbc.ne (hbc.trans hcd).ne hcd.ne

/-! ### 5. Non-Vacuity Witness -/

/-- Bundled non-vacuity and non-degeneracy witness for `figureOneColoring`: `K₁₃` has `13`
vertices, every color class is `2`-regular (degree `2` at every vertex), `figureOneColoring` is
balanced, and `figureOneColoring` avoids rainbow `K₄`. -/
theorem figureOneColoring_witness :
    figureOneColoring.IsRegularColoring 2 ∧
      figureOneColoring.IsBalanced ∧
      SimpleGraph.RainbowCliqueFree 4 figureOneColoring.labelGraph ∧
      (∀ (c : Fin 6) (v : Fin 13)
        [Fintype ((figureOneColoring.labelGraph c).neighborSet v)],
        (figureOneColoring.labelGraph c).degree v = 2) ∧
      Fintype.card (Fin 13) = 13 :=
  ⟨figureOneColoring_isRegularColoring, figureOneColoring_isBalanced,
    figureOneColoring_rainbowCliqueFree_four,
    fun c v ↦ figureOneColoring_isRegularColoring.degree_eq c v, Fintype.card_fin 13⟩

end Papers.arxiv_2303_15476

end
