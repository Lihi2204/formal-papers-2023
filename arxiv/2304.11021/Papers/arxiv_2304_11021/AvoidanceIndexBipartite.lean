module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grahame Erskine, Terry Griggs, Robert
   Lewis, James Tuite, "Mutually avoiding Eulerian circuits", arXiv:2304.11021,
   https://arxiv.org/abs/2304.11021. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11021.AvoidanceBounds
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complete Bipartite Avoidance Index (arXiv:2304.11021)

This module formalizes the balanced and unbalanced complete bipartite avoidance-index theorems
from Section 5 (`sec:index`) of G. Erskine, T. Griggs, R. Lewis, and J. Tuite, *Mutually avoiding
Eulerian circuits* (`arXiv:2304.11021`):

1. **Balanced complete bipartite graphs (`thm:K2s2s`) and $K_{6,6}$ example**:
   - Zig-zag square `Q`, cyclic shifts `E'_i`, and row-0/row-`i` swaps `E_i` on `(2 * a) × (2 * b)`
     rectangles, proving `(completeBipartiteGraph (Fin (2 * s)) (Fin (2 * s))).avoidanceIndex =
     2 * s - 1` for all `1 ≤ s`, together with $K_{4,4}$ (`av = 3`) and an explicit check of the
     $K_{6,6}$ squares (`Eulerian.tex:643-696`).
2. **Unbalanced complete bipartite graphs (`thm:K2r2s`), $K_{2,2s}$, and $K_{4,6}$ example**:
   - For `1 ≤ r < s`, `completeBipartiteGraph (Fin (2 * r)) (Fin (2 * s))` has `avoidanceIndex =
     2 * r - 1` and `meanAvoidanceIndex = 2 * r - r / (r + s)`, specializing to
     `meanAvoidanceIndex (K_{2,2s}) = 2 - 1 / (s + 1)` and verifying the $K_{4,6}$ squares.

## Main declarations

- `Papers.arxiv_2304_11021.zigzagCellNat`, `Papers.arxiv_2304_11021.zigzagIndexNat`,
  `Papers.arxiv_2304_11021.shiftedSwapCellNat`, `Papers.arxiv_2304_11021.zigzagSquareEntry`
- `Papers.arxiv_2304_11021.bipartiteZigzagWalk`,
  `Papers.arxiv_2304_11021.bipartiteZigzagWalk_mutuallyAvoiding`
- `Papers.arxiv_2304_11021.avoidanceIndex_completeBipartite_even`,
  `Papers.arxiv_2304_11021.avoidanceIndex_completeEquipartite_two`,
  `Papers.arxiv_2304_11021.avoidanceIndex_completeBipartite_four`,
  `Papers.arxiv_2304_11021.k66_zigzag_squares_match`
- `Papers.arxiv_2304_11021.vertexAvoidanceIndex_completeBipartite_left`,
  `Papers.arxiv_2304_11021.vertexAvoidanceIndex_completeBipartite_right`,
  `Papers.arxiv_2304_11021.avoidanceIndex_completeBipartite_unbalanced`,
  `Papers.arxiv_2304_11021.meanAvoidanceIndex_completeBipartite_unbalanced`,
  `Papers.arxiv_2304_11021.meanAvoidanceIndex_completeBipartite_two`,
  `Papers.arxiv_2304_11021.k46_zigzag_squares_match`

## Source correspondence

`Eulerian.tex` (`arXiv:2304.11021`, Section 5 `sec:index`):
- `thm:K2s2s` (`Eulerian.tex:611-634`) and $K_{6,6}$ example (`Eulerian.tex:638-697`)
- `thm:K2r2s` (`Eulerian.tex:718-720`), $K_{2,2s}$ (`Eulerian.tex:714`), and $K_{4,6}$ example
  (`Eulerian.tex:722-797`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_11021

open SimpleGraph

/-! ### Complete Bipartite Graphs $K_{2s,2s}$ (`thm:K2s2s`) and Zig-Zag Squares -/

section BipartiteZigZag

/-- Row and column coordinates `(r, c)` (`0 ≤ r < 2 * a`, `0 ≤ c < 2 * b`) of the `(t + 1)`-th
edge (`0 ≤ t < 4 * a * b`) in the base zig-zag square `Q` of size `(2 * a) × (2 * b)` (`2 ≤ a`,
`1 ≤ b`). -/
@[expose] def zigzagCellNat (a b t : ℕ) : ℕ × ℕ :=
  let q := t / (4 * a)
  let u := t % (4 * a)
  let r := if u = 0 ∨ u = 4 * a - 1 then 0 else (u + 1) / 2
  let off := if u ≤ 1 then 0 else if u = 4 * a - 1 ∨ (u / 2) % 2 = 1 then 1 else 2
  (r, (2 * q + off) % (2 * b))

/-- Inverse of `zigzagCellNat`: returns the 0-based edge index `t` (`0 ≤ t < 4 * a * b`) at cell
`(r, c)` in the base zig-zag square `Q` (`1`-based entry is `zigzagIndexNat a b r c + 1`). -/
@[expose] def zigzagIndexNat (a b r c : ℕ) : ℕ :=
  let u :=
    if r = 0 then (if c % 2 = 0 then 0 else 4 * a - 1)
    else if r = 1 then (if c % 2 = 0 then 1 else 2)
    else if (r + c) % 2 = 1 then 2 * r - 1 else 2 * r
  let q :=
    if c % 2 = 1 ∨ r ≤ 1 then c / 2
    else if c = 0 then b - 1 else (c - 2) / 2
  q * (4 * a) + u

/-- Row swap map for `E_{i + 1}` (`1 ≤ i`): shifts non-zero rows up by `i` mod `2 * a - 1`, then
swaps rows `0` and `i + 1` whenever the original column is neither `0` nor `2 * b - 1`. -/
@[expose] def shiftedSwapRowNat (a b i r c : ℕ) : ℕ :=
  if i = 0 then r
  else
    let r' := if r = 0 then 0 else 1 + (r - 1 + (2 * a - 1 - i)) % (2 * a - 1)
    if c = 0 ∨ c = 2 * b - 1 then r'
    else if r' = 0 then i + 1
    else if r' = i + 1 then 0
    else r'

/-- Shifted and row-swapped cell `(r, c)` (`0 ≤ r < 2 * a`, `0 ≤ c < 2 * b`) for edge `t` in the
paper's `E_{i + 1}` square (`0 ≤ i ≤ min (2 * a - 2) (2 * b - 1)`). -/
@[expose] def shiftedSwapCellNat (a b i t : ℕ) : ℕ × ℕ :=
  let p := zigzagCellNat a b t
  if i = 0 then p
  else (shiftedSwapRowNat a b i p.1 p.2, (p.2 + i) % (2 * b))

/-- The `(i + 1)`-th zig-zag square `E_{i+1}` as a `Fin (2 * a) → Fin (2 * b) → ℕ` table of
1-based step labels `1..4*a*b` (matching the tables in `Eulerian.tex:643-696` and `727-796`). -/
@[expose] def zigzagSquareEntry (a b i : ℕ) (r : Fin (2 * a)) (c : Fin (2 * b)) : ℕ :=
  if i = 0 then zigzagIndexNat a b r.1 c.1 + 1
  else
    let c0 := (c.1 + (2 * b - i % (2 * b))) % (2 * b)
    let r' :=
      if c0 = 0 ∨ c0 = 2 * b - 1 then r.1
      else if r.1 = 0 then i + 1
      else if r.1 = i + 1 then 0
      else r.1
    let r0 := if r' = 0 then 0 else 1 + (r' - 1 + i) % (2 * a - 1)
    zigzagIndexNat a b r0 c0 + 1

private lemma zigzagCellNat_fst_lt {a b t : ℕ} (ha : 2 ≤ a) :
    (zigzagCellNat a b t).1 < 2 * a := by
  dsimp [zigzagCellNat]
  have hu : t % (4 * a) < 4 * a := Nat.mod_lt t (by omega)
  split_ifs <;> omega

private lemma zigzagCellNat_snd_lt {a b t : ℕ} (hb : 1 ≤ b) :
    (zigzagCellNat a b t).2 < 2 * b := by
  dsimp [zigzagCellNat]
  exact Nat.mod_lt _ (by omega)

private lemma mod_two_mul_mod_two (x b : ℕ) : (x % (2 * b)) % 2 = x % 2 :=
  Nat.mod_mod_of_dvd x ⟨b, rfl⟩

private lemma add_mod_inj_of_lt {m x y k : ℕ} (hx : x < m) (hy : y < m)
    (hk : k < m) (h : (x + k) % m = (y + k) % m) : x = y := by
  have hx' : (x + k) % m = if x + k < m then x + k else x + k - m := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have hy' : (y + k) % m = if y + k < m then y + k else y + k - m := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hx', hy'] at h
  split_ifs at h <;> omega

private lemma zigzagCellNat_left_inv {a b t : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b)
    (ht : t < 4 * a * b) :
    zigzagIndexNat a b (zigzagCellNat a b t).1 (zigzagCellNat a b t).2 = t := by
  have ha0 : 0 < 4 * a := by omega
  have hq_lt : t / (4 * a) < b := Nat.div_lt_of_lt_mul ht
  have hu_lt : t % (4 * a) < 4 * a := Nat.mod_lt t ha0
  have hdiv : t / (4 * a) * (4 * a) + t % (4 * a) = t := by
    rw [mul_comm]; exact Nat.div_add_mod t (4 * a)
  let q := t / (4 * a)
  let u := t % (4 * a)
  have hc_lt1 : ∀ k ≤ 1, 2 * q + k < 2 * b := fun k hk ↦ by omega
  have hq_div2 : ∀ k ≤ 1, (2 * q + k) % (2 * b) / 2 = q := fun k hk ↦ by
    rw [Nat.mod_eq_of_lt (hc_lt1 k hk)]; omega
  have hq_mod2 : ∀ k ≤ 1, (2 * q + k) % (2 * b) % 2 = k := fun k hk ↦ by
    rw [Nat.mod_eq_of_lt (hc_lt1 k hk)]; omega
  by_cases hu0 : u = 0
  · have hzz : zigzagCellNat a b t = (0, (2 * q) % (2 * b)) := by
      simp [zigzagCellNat, u, q, hu0]
    rw [hzz]; dsimp only [zigzagIndexNat]
    have h0 : (2 * q) % (2 * b) % 2 = 0 := by simpa only [add_zero] using hq_mod2 0 (by omega)
    have hd : (2 * q) % (2 * b) / 2 = q := by simpa only [add_zero] using hq_div2 0 (by omega)
    simp only [↓reduceIte, h0, hd, Nat.zero_le, or_true]
    change q * (4 * a) + u = t at hdiv; rw [hu0] at hdiv; exact hdiv
  · by_cases hu_last : u = 4 * a - 1
    · have hzz : zigzagCellNat a b t = (0, (2 * q + 1) % (2 * b)) := by
        have hu' : t % (4 * a) = 4 * a - 1 := hu_last
        have h1 : ¬ (4 * a - 1 ≤ 1) := by omega
        simp only [zigzagCellNat, hu', h1, or_true, ↓reduceIte]
        rfl
      rw [hzz]; dsimp only [zigzagIndexNat]
      have h1 : (2 * q + 1) % (2 * b) % 2 = 1 := hq_mod2 1 (by omega)
      have hd : (2 * q + 1) % (2 * b) / 2 = q := hq_div2 1 (by omega)
      simp only [↓reduceIte, h1, hd, true_or]
      change q * (4 * a) + (4 * a - 1) = t; rw [← hu_last]; exact hdiv
    · by_cases hu1 : u = 1
      · have hzz : zigzagCellNat a b t = (1, (2 * q) % (2 * b)) := by
          have hne_last : (1 : ℕ) ≠ 4 * a - 1 := by omega
          dsimp only [zigzagCellNat]; simp [u, q, hu1, hne_last]
        rw [hzz]; dsimp only [zigzagIndexNat]
        have h0 : (2 * q) % (2 * b) % 2 = 0 := by simpa only [add_zero] using hq_mod2 0 (by omega)
        have hd : (2 * q) % (2 * b) / 2 = q := by simpa only [add_zero] using hq_div2 0 (by omega)
        simp only [Nat.one_ne_zero, ↓reduceIte, h0, le_refl, or_true, hd]
        change q * (4 * a) + 1 = t; rw [← hu1]; exact hdiv
      · by_cases hu2 : u = 2
        · have hzz : zigzagCellNat a b t = (1, (2 * q + 1) % (2 * b)) := by
            have hne_last : (2 : ℕ) ≠ 4 * a - 1 := by omega
            dsimp only [zigzagCellNat]; simp [u, q, hu2, hne_last]
          rw [hzz]; dsimp only [zigzagIndexNat]
          have h1 : (2 * q + 1) % (2 * b) % 2 = 1 := hq_mod2 1 (by omega)
          have hd : (2 * q + 1) % (2 * b) / 2 = q := hq_div2 1 (by omega)
          simp only [Nat.one_ne_zero, ↓reduceIte, h1, true_or, hd]
          change q * (4 * a) + 2 = t; rw [← hu2]; exact hdiv
        · have hr2 : 2 ≤ (u + 1) / 2 := by omega
          have hr_ne0 : (u + 1) / 2 ≠ 0 := by omega
          have hr_ne1 : (u + 1) / 2 ≠ 1 := by omega
          by_cases hodd_div : (u / 2) % 2 = 1
          · have hzz : zigzagCellNat a b t = ((u + 1) / 2, (2 * q + 1) % (2 * b)) := by
              dsimp only [zigzagCellNat]
              have h1 : ¬ u ≤ 1 := by omega
              have h0 : ¬ (u = 0 ∨ u = 4 * a - 1) := by tauto
              simp only [q, u, h0, h1, hodd_div, or_true, ↓reduceIte]
            rw [hzz]; dsimp only [zigzagIndexNat]
            have h1 : (2 * q + 1) % (2 * b) % 2 = 1 := hq_mod2 1 (by omega)
            have hd : (2 * q + 1) % (2 * b) / 2 = q := hq_div2 1 (by omega)
            have hu_rec : (if ((u + 1) / 2 + (2 * q + 1) % (2 * b)) % 2 = 1 then
                2 * ((u + 1) / 2) - 1 else 2 * ((u + 1) / 2)) = u := by
              rw [Nat.add_mod, h1]; split_ifs <;> omega
            simp only [hr_ne0, hr_ne1, ↓reduceIte, hu_rec, h1, true_or, hd]
            exact hdiv
          · have hzz : zigzagCellNat a b t = ((u + 1) / 2, (2 * q + 2) % (2 * b)) := by
              dsimp only [zigzagCellNat]
              have h1 : ¬ u ≤ 1 := by omega
              have h0 : ¬ (u = 0 ∨ u = 4 * a - 1) := by tauto
              have h2 : ¬ (u = 4 * a - 1 ∨ (u / 2) % 2 = 1) := by tauto
              simp only [q, u, h0, h1, h2, ↓reduceIte]
            rw [hzz]; dsimp only [zigzagIndexNat]
            have hev : (2 * q + 2) % (2 * b) % 2 = 0 := by
              rw [mod_two_mul_mod_two]; omega
            have hnot1 : ¬ ((2 * q + 2) % (2 * b) % 2 = 1 ∨ (u + 1) / 2 ≤ 1) := by omega
            have hq_rec : (if (2 * q + 2) % (2 * b) = 0 then b - 1
                else ((2 * q + 2) % (2 * b) - 2) / 2) = q := by
              by_cases hqb : q + 1 = b
              · have h2qb : 2 * q + 2 = 2 * b := by omega
                rw [h2qb, Nat.mod_self]; simp only [↓reduceIte]; omega
              · have hne0 : (2 * q + 2) % (2 * b) ≠ 0 := by
                  rw [Nat.mod_eq_of_lt (by omega)]; omega
                split_ifs with hz
                · exact absurd hz hne0
                · rw [Nat.mod_eq_of_lt (by omega)]; omega
            have hu_rec : (if ((u + 1) / 2 + (2 * q + 2) % (2 * b)) % 2 = 1 then
                2 * ((u + 1) / 2) - 1 else 2 * ((u + 1) / 2)) = u := by
              rw [Nat.add_mod, hev]; split_ifs <;> omega
            simp only [hr_ne0, hr_ne1, ↓reduceIte, hu_rec, hnot1, hq_rec]
            exact hdiv

private lemma zigzagCellNat_consecutive_even {a b t : ℕ} (ha : 2 ≤ a)
    (_ht : t + 1 < 4 * a * b) (heven : Even t) :
    (zigzagCellNat a b t).2 = (zigzagCellNat a b (t + 1)).2 ∧
      (zigzagCellNat a b t).1 ≠ (zigzagCellNat a b (t + 1)).1 := by
  have ha0 : 0 < 4 * a := by omega
  have hev_u : (t % (4 * a)) % 2 = 0 := by
    rw [Nat.mod_mod_of_dvd t ⟨2 * a, by ring⟩]
    exact Nat.even_iff.mp heven
  have hu_lt : t % (4 * a) < 4 * a - 1 := by
    have hlt := Nat.mod_lt t ha0; omega
  have hdiv_t := Nat.div_add_mod t (4 * a)
  have hq1 : (t + 1) / (4 * a) = t / (4 * a) := by
    have h2 : t + 1 = 4 * a * (t / (4 * a)) + (t % (4 * a) + 1) := by omega
    have hz : (t % (4 * a) + 1) / (4 * a) = 0 := Nat.div_eq_of_lt (by omega)
    rw [h2, Nat.mul_add_div ha0, hz, add_zero]
  have hu1 : (t + 1) % (4 * a) = t % (4 * a) + 1 := by
    have h2 : t + 1 = 4 * a * (t / (4 * a)) + (t % (4 * a) + 1) := by omega
    rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  dsimp only [zigzagCellNat]
  rw [hq1, hu1]
  generalize t % (4 * a) = u at hu_lt hev_u ⊢
  constructor
  · have hoff :
        (if u ≤ 1 then 0 else if u = 4 * a - 1 ∨ (u / 2) % 2 = 1 then 1 else 2) =
        (if u + 1 ≤ 1 then 0 else
          if u + 1 = 4 * a - 1 ∨ ((u + 1) / 2) % 2 = 1 then 1 else 2) := by
      rcases eq_or_ne u 0 with rfl | hu0
      · simp
      · have h1 : ¬ u ≤ 1 := by omega
        have h2 : ¬ u + 1 ≤ 1 := by omega
        have h3 : u ≠ 4 * a - 1 := by omega
        have hdiv_eq : (u + 1) / 2 = u / 2 := by omega
        simp only [h1, h2, h3, false_or, ↓reduceIte]
        by_cases hlast1 : u + 1 = 4 * a - 1
        · have hodd : (u / 2) % 2 = 1 := by omega
          simp only [hodd, hlast1, true_or, ↓reduceIte]
        · simp only [hlast1, false_or, hdiv_eq]
    rw [hoff]
  · rcases eq_or_ne u 0 with rfl | hu0
    · have hneq : 0 + 1 ≠ 4 * a - 1 := by omega
      simp [hneq]
    · have hu_ne_last : u ≠ 4 * a - 1 := by omega
      have hu1_ne0 : u + 1 ≠ 0 := by omega
      simp only [hu0, hu_ne_last, hu1_ne0, false_or, or_self, ↓reduceIte]
      split_ifs <;> omega

private lemma zigzagCellNat_consecutive_odd {a b t : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b)
    (ht : t + 1 < 4 * a * b) (hodd : Odd t) :
    (zigzagCellNat a b t).1 = (zigzagCellNat a b (t + 1)).1 ∧
      (zigzagCellNat a b t).2 ≠ (zigzagCellNat a b (t + 1)).2 ∧
      ((zigzagCellNat a b t).1 = 0 →
        (zigzagCellNat a b t).2 ≠ 0 ∧ (zigzagCellNat a b t).2 ≠ 2 * b - 1 ∧
        (zigzagCellNat a b (t + 1)).2 ≠ 0 ∧ (zigzagCellNat a b (t + 1)).2 ≠ 2 * b - 1) ∧
      (2 ≤ (zigzagCellNat a b t).1 →
        (((zigzagCellNat a b t).2 = 0 ∨ (zigzagCellNat a b t).2 = 2 * b - 1) ↔
         ((zigzagCellNat a b (t + 1)).2 = 0 ∨ (zigzagCellNat a b (t + 1)).2 = 2 * b - 1))) := by
  have ha0 : 0 < 4 * a := by omega
  have hodd_u : (t % (4 * a)) % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd t ⟨2 * a, by ring⟩]
    exact Nat.odd_iff.mp hodd
  have hu_lt : t % (4 * a) < 4 * a := Nat.mod_lt t ha0
  have hdiv_t : 4 * a * (t / (4 * a)) + t % (4 * a) = t := Nat.div_add_mod t (4 * a)
  have hq_lt : t / (4 * a) < b := Nat.div_lt_of_lt_mul (by omega)
  by_cases hu_last : t % (4 * a) = 4 * a - 1
  · have h2 : t + 1 = 4 * a * (t / (4 * a) + 1) := by rw [mul_add, mul_one]; omega
    have hq1 : (t + 1) / (4 * a) = t / (4 * a) + 1 := by
      rw [h2, mul_comm (4 * a), Nat.mul_div_cancel _ ha0]
    have hu1 : (t + 1) % (4 * a) = 0 := by
      rw [h2, Nat.mul_mod_right]
    have hqb : t / (4 * a) + 1 < b := by
      have hlt_mul : 4 * a * (t / (4 * a) + 1) < 4 * a * b := by rw [mul_add, mul_one]; omega
      exact Nat.lt_of_mul_lt_mul_left hlt_mul
    have hzz1 : zigzagCellNat a b t = (0, 2 * (t / (4 * a)) + 1) := by
      dsimp only [zigzagCellNat]
      have h1 : ¬ (4 * a - 1 ≤ 1) := by omega
      simp only [hu_last, h1, or_true, true_or, ↓reduceIte]
      rw [Nat.mod_eq_of_lt (by omega : 2 * (t / (4 * a)) + 1 < 2 * b)]
    have hzz2 : zigzagCellNat a b (t + 1) = (0, 2 * (t / (4 * a)) + 2) := by
      dsimp only [zigzagCellNat]; rw [hq1, hu1]
      simp [Nat.mod_eq_of_lt (by omega : 2 * (t / (4 * a) + 1) < 2 * b)]
      omega
    rw [hzz1, hzz2]
    refine ⟨rfl, by omega, fun _ ↦ by omega, fun h2' ↦ by omega⟩
  · have h2 : t + 1 = 4 * a * (t / (4 * a)) + (t % (4 * a) + 1) := by omega
    have hq1 : (t + 1) / (4 * a) = t / (4 * a) := by
      have hz : (t % (4 * a) + 1) / (4 * a) = 0 := Nat.div_eq_of_lt (by omega)
      rw [h2, Nat.mul_add_div ha0, hz, add_zero]
    have hu1 : (t + 1) % (4 * a) = t % (4 * a) + 1 := by
      rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    dsimp only [zigzagCellNat]
    rw [hq1, hu1]
    generalize t / (4 * a) = q at hq_lt ⊢
    generalize t % (4 * a) = u at hu_lt hodd_u hu_last ⊢
    have hu_le : u ≤ 4 * a - 3 := by omega
    have h0_a : ¬ (u = 0 ∨ u = 4 * a - 1) := by omega
    have h0_b : ¬ (u + 1 = 0 ∨ u + 1 = 4 * a - 1) := by omega
    have hr_eq : (if u = 0 ∨ u = 4 * a - 1 then 0 else (u + 1) / 2) =
        (if u + 1 = 0 ∨ u + 1 = 4 * a - 1 then 0 else (u + 1 + 1) / 2) := by
      simp only [h0_a, h0_b, ↓reduceIte]; omega
    have hr_pos : 1 ≤ (if u = 0 ∨ u = 4 * a - 1 then 0 else (u + 1) / 2) := by
      simp only [h0_a, ↓reduceIte]; omega
    let off1 := if u ≤ 1 then 0 else if u = 4 * a - 1 ∨ (u / 2) % 2 = 1 then 1 else 2
    let off2 := if u + 1 ≤ 1 then 0 else
      if u + 1 = 4 * a - 1 ∨ ((u + 1) / 2) % 2 = 1 then 1 else 2
    have hoff_diff : off1 % 2 ≠ off2 % 2 := by
      dsimp only [off1, off2]
      rcases eq_or_ne u 1 with rfl | hu1_ne
      · have h12 : (2 / 2) % 2 = 1 := by decide
        simp [h12]
      · have h1 : ¬ u ≤ 1 := by omega
        have h2' : ¬ u + 1 ≤ 1 := by omega
        have h4 : u + 1 ≠ 4 * a - 1 := by omega
        simp only [h1, h2', hu_last, h4, false_or, ↓reduceIte]
        have hpar : ((u + 1) / 2) % 2 ≠ (u / 2) % 2 := by omega
        split_ifs <;> omega
    have hpar_diff : (2 * q + off1) % (2 * b) % 2 ≠ (2 * q + off2) % (2 * b) % 2 := by
      rw [mod_two_mul_mod_two, mod_two_mul_mod_two]; omega
    refine ⟨hr_eq, fun h ↦ hpar_diff (congrArg (· % 2) h), fun h0 ↦ by omega, fun hr2 ↦ ?_⟩
    simp only [h0_a, ↓reduceIte] at hr2 ⊢
    have h1 : ¬ u ≤ 1 := by omega
    have h2' : ¬ u + 1 ≤ 1 := by omega
    have h4 : u + 1 ≠ 4 * a - 1 := by omega
    simp only [h1, h2', hu_last, h4, false_or, ↓reduceIte]
    have hc_a : (2 * q + if (u / 2) % 2 = 1 then 1 else 2) % (2 * b) =
        if (u / 2) % 2 = 1 then 2 * q + 1 else if q + 1 = b then 0 else 2 * q + 2 := by
      split_ifs with hdiv hqb
      · exact Nat.mod_eq_of_lt (by omega)
      · rw [show 2 * q + 2 = 2 * b by omega, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    have hc_b : (2 * q + if ((u + 1) / 2) % 2 = 1 then 1 else 2) % (2 * b) =
        if ((u + 1) / 2) % 2 = 1 then 2 * q + 1 else if q + 1 = b then 0 else 2 * q + 2 := by
      split_ifs with hdiv hqb
      · exact Nat.mod_eq_of_lt (by omega)
      · rw [show 2 * q + 2 = 2 * b by omega, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [hc_a, hc_b]
    have hdiv_cases : (u / 2) % 2 = 1 ∧ ((u + 1) / 2) % 2 ≠ 1 ∨
        (u / 2) % 2 ≠ 1 ∧ ((u + 1) / 2) % 2 = 1 := by omega
    by_cases hqb : q + 1 = b
    · have h2q : 2 * q + 1 = 2 * b - 1 := by omega
      rcases hdiv_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [hqb, h1, h2, h2q]
    · have hn2 : 2 * q + 1 ≠ 2 * b - 1 := by omega
      have hn4 : 2 * q + 2 ≠ 2 * b - 1 := by omega
      rcases hdiv_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [hqb, h1, h2, hn2, hn4]

private lemma shiftedSwapRowNat_lt {a b i r c : ℕ} (ha : 2 ≤ a) (hi : i ≤ 2 * a - 2)
    (hr : r < 2 * a) : shiftedSwapRowNat a b i r c < 2 * a := by
  dsimp only [shiftedSwapRowNat]
  have hmod : (r - 1 + (2 * a - 1 - i)) % (2 * a - 1) < 2 * a - 1 := Nat.mod_lt _ (by omega)
  have hr'_lt : (if r = 0 then 0 else 1 + (r - 1 + (2 * a - 1 - i)) % (2 * a - 1)) < 2 * a := by
    split_ifs <;> omega
  split_ifs <;> omega

private lemma shiftedSwapCellNat_fst_lt {a b i t : ℕ} (ha : 2 ≤ a) (hi : i ≤ 2 * a - 2) :
    (shiftedSwapCellNat a b i t).1 < 2 * a := by
  dsimp only [shiftedSwapCellNat]
  split_ifs
  · exact zigzagCellNat_fst_lt ha
  · exact shiftedSwapRowNat_lt ha hi (zigzagCellNat_fst_lt ha)

private lemma shiftedSwapCellNat_snd_lt {a b i t : ℕ} (hb : 1 ≤ b) :
    (shiftedSwapCellNat a b i t).2 < 2 * b := by
  dsimp only [shiftedSwapCellNat]
  split_ifs
  · exact zigzagCellNat_snd_lt hb
  · exact Nat.mod_lt _ (by omega)

private lemma shiftedSwapRowNat_inj {a b i r₁ r₂ c : ℕ} (ha : 2 ≤ a) (_hi : i ≤ 2 * a - 2)
    (hr₁ : r₁ < 2 * a) (hr₂ : r₂ < 2 * a)
    (h : shiftedSwapRowNat a b i r₁ c = shiftedSwapRowNat a b i r₂ c) : r₁ = r₂ := by
  dsimp only [shiftedSwapRowNat] at h
  by_cases hi0 : i = 0
  · simpa [hi0] using h
  · simp only [hi0, ↓reduceIte] at h
    let r'₁ := if r₁ = 0 then 0 else 1 + (r₁ - 1 + (2 * a - 1 - i)) % (2 * a - 1)
    let r'₂ := if r₂ = 0 then 0 else 1 + (r₂ - 1 + (2 * a - 1 - i)) % (2 * a - 1)
    have hr'_eq : r'₁ = r'₂ := by
      change (if c = 0 ∨ c = 2 * b - 1 then r'₁
        else if r'₁ = 0 then i + 1 else if r'₁ = i + 1 then 0 else r'₁) =
        (if c = 0 ∨ c = 2 * b - 1 then r'₂
        else if r'₂ = 0 then i + 1 else if r'₂ = i + 1 then 0 else r'₂) at h
      split_ifs at h <;> omega
    dsimp only [r'₁, r'₂] at hr'_eq
    split_ifs at hr'_eq with h1 h2
    · omega
    · omega
    · omega
    · have hmod : (r₁ - 1 + (2 * a - 1 - i)) % (2 * a - 1) =
          (r₂ - 1 + (2 * a - 1 - i)) % (2 * a - 1) := by omega
      have hsub := add_mod_inj_of_lt (by omega : r₁ - 1 < 2 * a - 1)
        (by omega : r₂ - 1 < 2 * a - 1) (by omega : 2 * a - 1 - i < 2 * a - 1) hmod
      omega

private lemma shiftedSwapCellNat_inj {a b i t₁ t₂ : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b)
    (hi : i ≤ min (2 * a - 2) (2 * b - 1))
    (ht₁ : t₁ < 4 * a * b) (ht₂ : t₂ < 4 * a * b)
    (h : shiftedSwapCellNat a b i t₁ = shiftedSwapCellNat a b i t₂) : t₁ = t₂ := by
  by_cases hi0 : i = 0
  · simp only [shiftedSwapCellNat, hi0, ↓reduceIte] at h
    rw [← zigzagCellNat_left_inv ha hb ht₁, ← zigzagCellNat_left_inv ha hb ht₂, h]
  · have hi_a : i ≤ 2 * a - 2 := le_trans hi (min_le_left _ _)
    have hi_b : i ≤ 2 * b - 1 := le_trans hi (min_le_right _ _)
    have hsnd : (shiftedSwapCellNat a b i t₁).2 = (shiftedSwapCellNat a b i t₂).2 :=
      congrArg Prod.snd h
    dsimp only [shiftedSwapCellNat] at hsnd
    simp only [hi0, ↓reduceIte] at hsnd
    have hc_eq : (zigzagCellNat a b t₁).2 = (zigzagCellNat a b t₂).2 :=
      add_mod_inj_of_lt (zigzagCellNat_snd_lt hb) (zigzagCellNat_snd_lt hb) (by omega) hsnd
    have hfst : (shiftedSwapCellNat a b i t₁).1 = (shiftedSwapCellNat a b i t₂).1 :=
      congrArg Prod.fst h
    dsimp only [shiftedSwapCellNat] at hfst
    simp only [hi0, ↓reduceIte, ← hc_eq] at hfst
    have hr_eq : (zigzagCellNat a b t₁).1 = (zigzagCellNat a b t₂).1 :=
      shiftedSwapRowNat_inj ha hi_a (zigzagCellNat_fst_lt ha) (zigzagCellNat_fst_lt ha) hfst
    have hp : zigzagCellNat a b t₁ = zigzagCellNat a b t₂ := Prod.ext hr_eq hc_eq
    rw [← zigzagCellNat_left_inv ha hb ht₁, ← zigzagCellNat_left_inv ha hb ht₂, hp]

private lemma shiftedSwapCellNat_zero {a b i : ℕ} : (shiftedSwapCellNat a b i 0).1 = 0 := by
  have hz : zigzagCellNat a b 0 = (0, 0) := by simp [zigzagCellNat]
  by_cases hi : i = 0 <;> simp [shiftedSwapCellNat, shiftedSwapRowNat, hz, hi]

private lemma shiftedSwapCellNat_last {a b i : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) :
    (shiftedSwapCellNat a b i (4 * a * b - 1)).1 = 0 := by
  have ha0 : 0 < 4 * a := by omega
  have h4ab : 4 * a * b = 4 * a * (b - 1) + 4 * a := by
    cases b with
    | zero => omega
    | succ b' => simp [mul_add]
  have h1 : 4 * a * b - 1 = 4 * a * (b - 1) + (4 * a - 1) := by omega
  have hz : (4 * a - 1) / (4 * a) = 0 := Nat.div_eq_of_lt (by omega)
  have hq : (4 * a * b - 1) / (4 * a) = b - 1 := by
    rw [h1, Nat.mul_add_div ha0, hz, add_zero]
  have hu : (4 * a * b - 1) % (4 * a) = 4 * a - 1 := by
    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hzz : zigzagCellNat a b (4 * a * b - 1) = (0, 2 * b - 1) := by
    dsimp only [zigzagCellNat]; rw [hq, hu]
    have hnot1 : ¬ (4 * a - 1 ≤ 1) := by omega
    simp only [hnot1, or_true, true_or, ↓reduceIte]
    rw [show 2 * (b - 1) + 1 = 2 * b - 1 by omega,
      Nat.mod_eq_of_lt (by omega : 2 * b - 1 < 2 * b)]
  by_cases hi : i = 0 <;> simp [shiftedSwapCellNat, shiftedSwapRowNat, hzz, hi]

private lemma shiftedSwapCellNat_consecutive_even {a b i t : ℕ} (ha : 2 ≤ a)
    (hi : i ≤ min (2 * a - 2) (2 * b - 1)) (ht : t + 1 < 4 * a * b) (heven : Even t) :
    (shiftedSwapCellNat a b i t).2 = (shiftedSwapCellNat a b i (t + 1)).2 ∧
      (shiftedSwapCellNat a b i t).1 ≠ (shiftedSwapCellNat a b i (t + 1)).1 := by
  have hi_a : i ≤ 2 * a - 2 := le_trans hi (min_le_left _ _)
  obtain ⟨hc, hr⟩ := zigzagCellNat_consecutive_even ha ht heven
  dsimp only [shiftedSwapCellNat]
  split_ifs with hi0
  · exact ⟨hc, hr⟩
  · refine ⟨by rw [hc], fun hfst ↦ hr ?_⟩
    rw [← hc] at hfst
    exact shiftedSwapRowNat_inj ha hi_a (zigzagCellNat_fst_lt ha) (zigzagCellNat_fst_lt ha) hfst

private lemma shiftedSwapCellNat_consecutive_odd {a b i t : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b)
    (hi : i ≤ min (2 * a - 2) (2 * b - 1)) (ht : t + 1 < 4 * a * b) (hodd : Odd t) :
    (shiftedSwapCellNat a b i t).1 = (shiftedSwapCellNat a b i (t + 1)).1 ∧
      (shiftedSwapCellNat a b i t).2 ≠ (shiftedSwapCellNat a b i (t + 1)).2 := by
  have hi_b : i ≤ 2 * b - 1 := le_trans hi (min_le_right _ _)
  obtain ⟨hr, hc, h0, h2⟩ := zigzagCellNat_consecutive_odd ha hb ht hodd
  dsimp only [shiftedSwapCellNat]
  split_ifs with hi0
  · exact ⟨hr, hc⟩
  · refine ⟨?_, fun hc_eq ↦ hc (add_mod_inj_of_lt (zigzagCellNat_snd_lt hb)
        (zigzagCellNat_snd_lt hb) (by omega) hc_eq)⟩
    dsimp only [shiftedSwapRowNat]
    simp only [hi0, ↓reduceIte]
    generalize hr1 : (zigzagCellNat a b t).1 = r1 at hr h0 h2 ⊢
    generalize hr2 : (zigzagCellNat a b (t + 1)).1 = r2 at hr ⊢
    subst hr
    rcases eq_or_ne r1 0 with rfl | hr0
    · obtain ⟨hc1a, hc1b, hc2a, hc2b⟩ := h0 rfl
      simp only [↓reduceIte, hc1a, hc1b, hc2a, hc2b, or_self]
    · rcases eq_or_ne r1 1 with rfl | hr1'
      · have hr' : 1 + (1 - 1 + (2 * a - 1 - i)) % (2 * a - 1) = 2 * a - i := by
          rw [Nat.sub_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        have hne0 : 2 * a - i ≠ 0 := by omega
        have hne_i : 2 * a - i ≠ i + 1 := by omega
        simp only [Nat.one_ne_zero, ↓reduceIte, hr', hne0, hne_i]
        split_ifs <;> rfl
      · have heqv := h2 (by omega)
        by_cases hcol : (zigzagCellNat a b t).2 = 0 ∨ (zigzagCellNat a b t).2 = 2 * b - 1
        · have hcol' := heqv.mp hcol
          simp only [hcol, hcol', ↓reduceIte]
        · have hcol' : ¬ ((zigzagCellNat a b (t + 1)).2 = 0 ∨
              (zigzagCellNat a b (t + 1)).2 = 2 * b - 1) := fun h ↦ hcol (heqv.mpr h)
          simp only [hcol, hcol', ↓reduceIte]

private lemma shiftedSwapCellNat_avoiding {a b i₁ i₂ t : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b)
    (hi₁ : i₁ < i₂) (hi₂ : i₂ ≤ min (2 * a - 2) (2 * b - 1)) (ht : t < 4 * a * b) :
    (shiftedSwapCellNat a b i₁ t).2 ≠ (shiftedSwapCellNat a b i₂ t).2 ∧
      (1 ≤ t → t + 1 < 4 * a * b →
        (shiftedSwapCellNat a b i₁ t).1 ≠ (shiftedSwapCellNat a b i₂ t).1) := by
  have hi₂_a : i₂ ≤ 2 * a - 2 := le_trans hi₂ (min_le_left _ _)
  have hi₂_b : i₂ ≤ 2 * b - 1 := le_trans hi₂ (min_le_right _ _)
  have hc_neq : (shiftedSwapCellNat a b i₁ t).2 ≠ (shiftedSwapCellNat a b i₂ t).2 := by
    dsimp only [shiftedSwapCellNat]
    have hc_lt := zigzagCellNat_snd_lt (a := a) (t := t) hb
    have hneq_mod : ∀ j₁ j₂, j₁ < j₂ → j₂ < 2 * b →
        ((zigzagCellNat a b t).2 + j₁) % (2 * b) ≠
        ((zigzagCellNat a b t).2 + j₂) % (2 * b) := fun j₁ j₂ hj hjb h ↦ by
      have h1 := add_mod_inj_of_lt (m := 2 * b) (x := j₁) (y := j₂) (k := (zigzagCellNat a b t).2)
        (by omega) hjb hc_lt (by rw [add_comm j₁, add_comm j₂]; exact h)
      omega
    by_cases hi1_0 : i₁ = 0
    · have hi2_ne : i₂ ≠ 0 := by omega
      simp only [hi1_0, hi2_ne, ↓reduceIte]
      have h0mod := hneq_mod 0 i₂ (by omega) (by omega)
      rwa [add_zero, Nat.mod_eq_of_lt hc_lt] at h0mod
    · have hi2_ne : i₂ ≠ 0 := by omega
      simp only [hi1_0, hi2_ne, ↓reduceIte]
      exact hneq_mod i₁ i₂ hi₁ (by omega)
  refine ⟨hc_neq, fun ht1 ht_last heq_fst ↦ ?_⟩
  have hp_lt1 : (zigzagCellNat a b t).1 < 2 * a := zigzagCellNat_fst_lt ha
  have hp_lt2 : (zigzagCellNat a b t).2 < 2 * b := zigzagCellNat_snd_lt hb
  have hne00 : zigzagCellNat a b t ≠ (0, 0) := fun h ↦ by
    have hinv := zigzagCellNat_left_inv ha hb ht
    rw [h] at hinv; simp [zigzagIndexNat] at hinv; omega
  have hne0last : zigzagCellNat a b t ≠ (0, 2 * b - 1) := fun h ↦ by
    have hinv := zigzagCellNat_left_inv ha hb ht
    rw [h] at hinv; dsimp only [zigzagIndexNat] at hinv
    have hodd : (2 * b - 1) % 2 = 1 := by omega
    have hdiv : (2 * b - 1) / 2 = b - 1 := by omega
    simp only [Nat.one_ne_zero, ↓reduceIte, hodd, true_or, hdiv] at hinv
    have h4ab : 4 * a * b = 4 * a * (b - 1) + 4 * a := by
      cases b with
      | zero => omega
      | succ b' => simp [mul_add]
    have hcomm : (b - 1) * (4 * a) = 4 * a * (b - 1) := mul_comm _ _
    omega
  generalize hp : zigzagCellNat a b t = p at hp_lt1 hp_lt2 hne00 hne0last ⊢
  by_cases hr0 : p.1 = 0
  · dsimp only [shiftedSwapCellNat, shiftedSwapRowNat] at heq_fst
    rw [hp] at heq_fst
    have hc0 : p.2 ≠ 0 := fun hc ↦ hne00 (Prod.ext hr0 hc)
    have hclast : p.2 ≠ 2 * b - 1 := fun hc ↦ hne0last (Prod.ext hr0 hc)
    have hcol : ¬ (p.2 = 0 ∨ p.2 = 2 * b - 1) := by tauto
    have hi2_ne : i₂ ≠ 0 := by omega
    by_cases hi1_0 : i₁ = 0
    · simp only [hi1_0, hi2_ne, hcol, hr0, ↓reduceIte] at heq_fst; omega
    · simp only [hi1_0, hi2_ne, hcol, hr0, ↓reduceIte] at heq_fst; omega
  · have hr_pos : 1 ≤ p.1 := by omega
    let r' : ℕ → ℕ := fun i ↦ 1 + (p.1 - 1 + (2 * a - 1 - i)) % (2 * a - 1)
    have hr'_zero : r' 0 = p.1 := by
      dsimp only [r']; simp only [Nat.sub_zero]
      have hmod0 : (p.1 - 1 + (2 * a - 1)) % (2 * a - 1) = p.1 - 1 := by
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod0]; omega
    have hr'_ne : r' i₁ ≠ r' i₂ := fun h ↦ by
      dsimp only [r'] at h
      have hmod : (p.1 - 1 + (2 * a - 1 - i₁)) % (2 * a - 1) =
          (p.1 - 1 + (2 * a - 1 - i₂)) % (2 * a - 1) := by omega
      by_cases hi1_0 : i₁ = 0
      · subst hi1_0
        simp only [Nat.sub_zero, Nat.add_mod_right] at hmod
        rw [Nat.mod_eq_of_lt (by omega)] at hmod
        have hadd := add_mod_inj_of_lt (m := 2 * a - 1) (x := 0) (y := 2 * a - 1 - i₂)
          (k := p.1 - 1) (by omega) (by omega) (by omega)
          (by rw [zero_add, Nat.mod_eq_of_lt (by omega), add_comm _ (p.1 - 1)]; exact hmod)
        omega
      · have hadd := add_mod_inj_of_lt (m := 2 * a - 1) (x := 2 * a - 1 - i₁) (y := 2 * a - 1 - i₂)
          (k := p.1 - 1) (by omega) (by omega) (by omega)
          (by rw [add_comm _ (p.1 - 1), add_comm _ (p.1 - 1)]; exact hmod)
        omega
    let f : ℕ → ℕ := fun i ↦
      if i = 0 then p.1
      else if p.2 = 0 ∨ p.2 = 2 * b - 1 then r' i
      else if r' i = 0 then i + 1 else if r' i = i + 1 then 0 else r' i
    have hf1 : (shiftedSwapCellNat a b i₁ t).1 = f i₁ := by
      dsimp only [shiftedSwapCellNat, shiftedSwapRowNat, f, r']
      rw [hp]; split_ifs <;> simp_all
    have hf2 : (shiftedSwapCellNat a b i₂ t).1 = f i₂ := by
      dsimp only [shiftedSwapCellNat, shiftedSwapRowNat, f, r']
      rw [hp]; split_ifs <;> simp_all
    have hr''_cases : ∀ i, i ≤ 2 * a - 2 →
        f i = r' i ∨ (i ≠ 0 ∧ f i = 0 ∧ r' i = i + 1) := fun i hi ↦ by
      dsimp only [f]
      split_ifs with hi0 hc hf0 hfi
      · subst hi0; left; exact hr'_zero.symm
      · left; rfl
      · exact absurd hf0 (by dsimp [r']; omega)
      · right; exact ⟨hi0, rfl, hfi⟩
      · left; rfl
    have heq_f : f i₁ = f i₂ := hf1.symm.trans (heq_fst.trans hf2)
    rcases hr''_cases i₁ (by omega) with h1 | ⟨hi1_ne, h1z, h1eq⟩ <;>
    rcases hr''_cases i₂ hi₂_a with h2 | ⟨hi2_ne, h2z, h2eq⟩
    · rw [h1, h2] at heq_f; exact hr'_ne heq_f
    · rw [h1, h2z] at heq_f; dsimp [r'] at heq_f; omega
    · rw [h1z, h2] at heq_f; dsimp [r'] at heq_f; omega
    · dsimp [r'] at h1eq h2eq
      have hm : ∀ j ≤ 2 * a - 2, (p.1 - 1 + (2 * a - 1 - j)) % (2 * a - 1) = j →
          2 * j = p.1 - 1 ∨ 2 * j = p.1 - 1 + (2 * a - 1) := fun j hj hjm ↦ by
        by_cases hlt : p.1 - 1 + (2 * a - 1 - j) < 2 * a - 1
        · rw [Nat.mod_eq_of_lt hlt] at hjm; right; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hjm; left; omega
      rcases hm i₁ (by omega) (by omega) with ha1 | ha1 <;>
        rcases hm i₂ hi₂_a (by omega) with ha2 | ha2 <;> omega

/-- Vertex at step `k` (`0 ≤ k ≤ 4 * a * b`) along the closed bipartite walk induced by
`shiftedSwapCellNat a b i`. -/
@[expose] def zigzagWalkVert (a b i k : ℕ) (ha : 2 ≤ a) (hb : 1 ≤ b) :
    Fin (2 * a) ⊕ Fin (2 * b) :=
  if k = 0 then Sum.inl ⟨0, by omega⟩
  else if Even k then
    Sum.inl ⟨(shiftedSwapCellNat a b i (k - 1)).1 % (2 * a), Nat.mod_lt _ (by omega)⟩
  else
    Sum.inr ⟨(shiftedSwapCellNat a b i (k - 1)).2 % (2 * b), Nat.mod_lt _ (by omega)⟩

private lemma list_getLastD_eq {α : Type*} :
    ∀ (l : List α) (d : α) (hl : l ≠ []),
      l.getLastD d = l[l.length - 1]'(by cases l <;> simp at hl ⊢)
  | [_], _, _ => rfl
  | _ :: b :: t, d, _ => by
    simpa [List.getLastD_cons] using list_getLastD_eq (b :: t) d (List.cons_ne_nil _ _)

/-- Construct the `(i + 1)`-th Eulerian circuit of
`completeBipartiteGraph (Fin (2 * a)) (Fin (2 * b))` starting and ending at `Sum.inl ⟨0, _⟩` from
`shiftedSwapCellNat a b i` (`2 ≤ a`, `1 ≤ b`, `i ≤ min (2 * a - 2) (2 * b - 1)`). -/
def bipartiteZigzagWalk (a b i : ℕ) (ha : 2 ≤ a) (hb : 1 ≤ b)
    (hi : i ≤ min (2 * a - 2) (2 * b - 1)) :
    (completeBipartiteGraph (Fin (2 * a)) (Fin (2 * b))).Walk
      (Sum.inl ⟨0, by omega⟩) (Sum.inl ⟨0, by omega⟩) :=
  let u0 : Fin (2 * a) ⊕ Fin (2 * b) := Sum.inl ⟨0, by omega⟩
  let vs : List (Fin (2 * a) ⊕ Fin (2 * b)) :=
    List.ofFn fun t : Fin (4 * a * b) ↦ zigzagWalkVert a b i (t.1 + 1) ha hb
  have hadj : ∀ k (hk : k < vs.length),
      (completeBipartiteGraph (Fin (2 * a)) (Fin (2 * b))).Adj
        ((u0 :: vs)[k]'(by simp; omega)) (vs[k]'hk) := by
    intro k hk
    have hk_lt : k < 4 * a * b := by simpa [vs] using hk
    have hhead : ((u0 :: vs)[k]'(by simp; omega)) = zigzagWalkVert a b i k ha hb := by
      cases k with
      | zero => simp [u0, zigzagWalkVert]
      | succ k' => simp [vs, zigzagWalkVert]
    have htail : vs[k]'hk = zigzagWalkVert a b i (k + 1) ha hb := by simp [vs]
    rw [hhead, htail]
    rcases Nat.even_or_odd k with hk_ev | hk_odd
    · have hk1_odd : ¬ Even (k + 1) := Nat.not_even_iff_odd.mpr hk_ev.add_one
      by_cases hk0 : k = 0
      · subst hk0; simp [zigzagWalkVert]
      · simp [zigzagWalkVert, hk0, hk_ev, hk1_odd]
    · have hk0 : k ≠ 0 := by rintro rfl; simp at hk_odd
      have hk_not_ev : ¬ Even k := Nat.not_even_iff_odd.mpr hk_odd
      have hk1_ev : Even (k + 1) := hk_odd.add_one
      simp [zigzagWalkVert, hk0, hk_not_ev, hk1_ev]
  have hlast : vs.getLastD u0 = u0 := by
    have hpos : 0 < 4 * a * b := Nat.mul_pos (by omega) hb
    rw [list_getLastD_eq vs u0 (by simp [vs]; omega)]
    have hidx : vs[vs.length - 1]'(by simp [vs]; omega) =
        zigzagWalkVert a b i (4 * a * b) ha hb := by
      simp only [vs, List.length_ofFn, List.getElem_ofFn]
      congr 1; omega
    rw [hidx]
    have hne0 : 4 * a * b ≠ 0 := hpos.ne'
    have hev : Even (4 * a * b) := ⟨2 * a * b, by ring⟩
    simp only [zigzagWalkVert, hne0, ↓reduceIte, hev, u0]
    congr 1; apply Fin.ext
    simp only [Nat.mod_eq_of_lt (shiftedSwapCellNat_fst_lt ha (le_trans hi (min_le_left _ _)))]
    exact shiftedSwapCellNat_last ha hb
  (walkFromList vs u0 hadj).copy rfl hlast

theorem bipartiteZigzagWalk_length {a b i : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b)
    (hi : i ≤ min (2 * a - 2) (2 * b - 1)) :
    (bipartiteZigzagWalk a b i ha hb hi).length = 4 * a * b := by
  simp [bipartiteZigzagWalk]

theorem bipartiteZigzagWalk_getVert {a b i : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b)
    (hi : i ≤ min (2 * a - 2) (2 * b - 1)) {k : ℕ} (hk : k ≤ 4 * a * b) :
    (bipartiteZigzagWalk a b i ha hb hi).getVert k = zigzagWalkVert a b i k ha hb := by
  dsimp only [bipartiteZigzagWalk]
  rw [Walk.getVert_copy, walkFromList_getVert _ _ _ k (by simpa using hk)]
  cases k with
  | zero => simp [zigzagWalkVert]
  | succ k' => simp [zigzagWalkVert]

theorem bipartiteZigzagWalk_isEulerian {a b i : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b)
    (hi : i ≤ min (2 * a - 2) (2 * b - 1)) :
    (bipartiteZigzagWalk a b i ha hb hi).IsEulerian := by
  let G := completeBipartiteGraph (Fin (2 * a)) (Fin (2 * b))
  have hi_a : i ≤ 2 * a - 2 := le_trans hi (min_le_left _ _)
  let cell : Fin (4 * a * b) → Fin (2 * a) × Fin (2 * b) := fun t ↦
    (⟨(shiftedSwapCellNat a b i t.1).1, shiftedSwapCellNat_fst_lt ha hi_a⟩,
     ⟨(shiftedSwapCellNat a b i t.1).2, shiftedSwapCellNat_snd_lt hb⟩)
  have hcell_inj : Function.Injective cell := fun t₁ t₂ h ↦ by
    apply Fin.ext
    refine shiftedSwapCellNat_inj ha hb hi t₁.2 t₂.2 (Prod.ext ?_ ?_)
    · exact congrArg (Fin.val ∘ Prod.fst) h
    · exact congrArg (Fin.val ∘ Prod.snd) h
  have hcell_bij : Function.Bijective cell :=
    (Fintype.bijective_iff_injective_and_card cell).mpr ⟨hcell_inj, by simp; ring⟩
  let w := bipartiteZigzagWalk a b i ha hb hi
  have hlen : w.length = 4 * a * b := bipartiteZigzagWalk_length ha hb hi
  have hedge : ∀ t : Fin (4 * a * b),
      w.edges[t.1]'(by rw [Walk.length_edges, hlen]; exact t.2) =
        s(Sum.inl (cell t).1, Sum.inr (cell t).2) := fun t ↦ by
    rw [Walk.getElem_edges (by rw [Walk.length_edges, hlen]; exact t.2)]
    rw [bipartiteZigzagWalk_getVert ha hb hi (by omega),
      bipartiteZigzagWalk_getVert ha hb hi (by omega)]
    rcases Nat.even_or_odd t.1 with hev | hodd
    · have ht1_odd : ¬ Even (t.1 + 1) := Nat.not_even_iff_odd.mpr hev.add_one
      have hsnd : zigzagWalkVert a b i (t.1 + 1) ha hb = Sum.inr (cell t).2 := by
        simp only [zigzagWalkVert, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          ht1_odd, Nat.add_sub_cancel]
        congr 1; apply Fin.ext
        exact Nat.mod_eq_of_lt (shiftedSwapCellNat_snd_lt hb)
      have hfst : zigzagWalkVert a b i t.1 ha hb = Sum.inl (cell t).1 := by
        by_cases ht0 : t.1 = 0
        · simp only [ht0, zigzagWalkVert, ↓reduceIte]
          congr 1; apply Fin.ext
          change 0 = (cell t).1.1
          dsimp only [cell]
          rw [ht0, shiftedSwapCellNat_zero]
        · simp only [zigzagWalkVert, ht0, ↓reduceIte, hev]
          congr 1; apply Fin.ext
          have hprev : t.1 - 1 + 1 = t.1 := by omega
          have hodd_prev : Odd (t.1 - 1) := by obtain ⟨m, hm⟩ := hev; exact ⟨m - 1, by omega⟩
          have hcon := shiftedSwapCellNat_consecutive_odd ha hb hi (by omega) hodd_prev
          rw [hprev] at hcon
          change (shiftedSwapCellNat a b i (t.1 - 1)).1 % (2 * a) = (cell t).1.1
          dsimp only [cell]
          rw [Nat.mod_eq_of_lt (shiftedSwapCellNat_fst_lt ha hi_a), hcon.1]
      rw [hfst, hsnd]
    · have ht0 : t.1 ≠ 0 := by intro h0; rw [h0] at hodd; simp at hodd
      have ht_not_ev : ¬ Even t.1 := Nat.not_even_iff_odd.mpr hodd
      have ht1_ev : Even (t.1 + 1) := hodd.add_one
      have hfst : zigzagWalkVert a b i t.1 ha hb = Sum.inr (cell t).2 := by
        simp only [zigzagWalkVert, ht0, ↓reduceIte, ht_not_ev]
        congr 1; apply Fin.ext
        have hprev : t.1 - 1 + 1 = t.1 := by omega
        have hev_prev : Even (t.1 - 1) := by obtain ⟨m, hm⟩ := hodd; exact ⟨m, by omega⟩
        have hcon := shiftedSwapCellNat_consecutive_even ha hi (by omega) hev_prev
        rw [hprev] at hcon
        change (shiftedSwapCellNat a b i (t.1 - 1)).2 % (2 * b) = (cell t).2.1
        dsimp only [cell]
        rw [Nat.mod_eq_of_lt (shiftedSwapCellNat_snd_lt hb), hcon.1]
      have hsnd : zigzagWalkVert a b i (t.1 + 1) ha hb = Sum.inl (cell t).1 := by
        simp only [zigzagWalkVert, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          ht1_ev, Nat.add_sub_cancel]
        congr 1; apply Fin.ext
        exact Nat.mod_eq_of_lt (shiftedSwapCellNat_fst_lt ha hi_a)
      rw [hfst, hsnd, Sym2.eq_swap]
  have hnd : w.edges.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro t₁ t₂ heq
    have hlt1 : t₁.1 < 4 * a * b := by rw [← hlen, ← w.length_edges]; exact t₁.2
    have hlt2 : t₂.1 < 4 * a * b := by rw [← hlen, ← w.length_edges]; exact t₂.2
    have he1 := hedge ⟨t₁.1, hlt1⟩
    have he2 := hedge ⟨t₂.1, hlt2⟩
    have hsym : s(Sum.inl (cell ⟨t₁.1, hlt1⟩).1, Sum.inr (cell ⟨t₁.1, hlt1⟩).2) =
        s(Sum.inl (cell ⟨t₂.1, hlt2⟩).1, Sum.inr (cell ⟨t₂.1, hlt2⟩).2) := by
      rw [← he1, ← he2]; exact heq
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨hL, hR⟩ | ⟨hL, _⟩
    · have hc : cell ⟨t₁.1, hlt1⟩ = cell ⟨t₂.1, hlt2⟩ :=
        Prod.ext (Sum.inl.inj hL) (Sum.inr.inj hR)
      exact Fin.ext (by simpa using congrArg Fin.val (hcell_inj hc))
    · exact absurd hL (by simp)
  have htrail : w.IsTrail := ⟨hnd⟩
  refine htrail.isEulerian_of_forall_mem fun e he ↦ ?_
  induction e using Sym2.ind with | _ x y =>
    change (completeBipartiteGraph (Fin (2 * a)) (Fin (2 * b))).Adj x y at he
    rcases x with rx | cx <;> rcases y with ry | cy
    · simp at he
    · obtain ⟨t, ht⟩ := hcell_bij.2 (rx, cy)
      have hmem := List.getElem_mem (l := w.edges) (n := t.1)
        (by rw [w.length_edges, hlen]; exact t.2)
      rw [hedge t, ht] at hmem; exact hmem
    · obtain ⟨t, ht⟩ := hcell_bij.2 (ry, cx)
      have hmem := List.getElem_mem (l := w.edges) (n := t.1)
        (by rw [w.length_edges, hlen]; exact t.2)
      rw [hedge t, ht, Sym2.eq_swap] at hmem; exact hmem
    · simp at he

theorem bipartiteZigzagWalk_mutuallyAvoiding {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) :
    (completeBipartiteGraph (Fin (2 * a)) (Fin (2 * b))).MutuallyAvoidingEulerian
      (u := Sum.inl ⟨0, by omega⟩)
      (fun i : Fin (min (2 * a - 1) (2 * b)) ↦
        bipartiteZigzagWalk a b i.1 ha hb (by omega)) := by
  refine ⟨fun i ↦ bipartiteZigzagWalk_isEulerian ha hb _, fun i₁ i₂ hne ↦ ?_⟩
  wlog hlt : i₁.1 < i₂.1 with H
  · have hlt' : i₂.1 < i₁.1 := lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ hne (Fin.ext h).symm)
    exact (H ha hb i₂ i₁ hne.symm hlt').symm
  let G := completeBipartiteGraph (Fin (2 * a)) (Fin (2 * b))
  have hbip : G.IsBipartiteWith {v | v.isLeft} {v | v.isRight} := by
    refine ⟨Set.disjoint_left.mpr fun v hv1 hv2 ↦ by cases v <;> simp at hv1 hv2, ?_⟩
    intro u v huv; cases u <;> cases v <;> simp_all [G]
  refine AreAvoidingWalks.of_isBipartiteWith hbip ?_ ?_
  · simp [bipartiteZigzagWalk_length]
  · intro k hk1 hk_len
    rw [bipartiteZigzagWalk_length] at hk_len
    rw [bipartiteZigzagWalk_getVert ha hb _ hk_len.le,
      bipartiteZigzagWalk_getVert ha hb _ hk_len.le]
    have hav := shiftedSwapCellNat_avoiding ha hb hlt
      (by omega : i₂.1 ≤ min (2 * a - 2) (2 * b - 1)) (by omega : k - 1 < 4 * a * b)
    have hk0 : k ≠ 0 := by omega
    rcases Nat.even_or_odd k with hev | hodd
    · have hk2 : 2 ≤ k := by obtain ⟨m, hm⟩ := hev; omega
      simp only [zigzagWalkVert, hk0, ↓reduceIte, hev, ne_eq, Sum.inl.injEq, Fin.ext_iff]
      have hlt1 := shiftedSwapCellNat_fst_lt (b := b) (i := i₁.1) (t := k - 1) ha (by omega)
      have hlt2 := shiftedSwapCellNat_fst_lt (b := b) (i := i₂.1) (t := k - 1) ha (by omega)
      rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
      exact hav.2 (by omega) (by omega)
    · have hnot_ev : ¬ Even k := Nat.not_even_iff_odd.mpr hodd
      simp only [zigzagWalkVert, hk0, ↓reduceIte, hnot_ev, ne_eq, Sum.inr.injEq, Fin.ext_iff]
      have hlt1 := shiftedSwapCellNat_snd_lt (a := a) (i := i₁.1) (t := k - 1) hb
      have hlt2 := shiftedSwapCellNat_snd_lt (a := a) (i := i₂.1) (t := k - 1) hb
      rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
      exact hav.1

@[instance_reducible] private def decRelCompleteBipartite (m n : ℕ) :
    DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj
  | .inl _, .inl _ => isFalse (by simp)
  | .inl _, .inr _ => isTrue (by simp)
  | .inr _, .inl _ => isTrue (by simp)
  | .inr _, .inr _ => isFalse (by simp)

private def sumEquivCongr {α β : Type*} (σ : α ≃ α) (τ : β ≃ β) : (α ⊕ β) ≃ (α ⊕ β) where
  toFun
    | .inl a => .inl (σ a)
    | .inr b => .inr (τ b)
  invFun
    | .inl a => .inl (σ.symm a)
    | .inr b => .inr (τ.symm b)
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp

private def sumEquivSwap {α β : Type*} : (α ⊕ β) ≃ (β ⊕ α) where
  toFun
    | .inl a => .inr a
    | .inr b => .inl b
  invFun
    | .inl b => .inr b
    | .inr a => .inl a
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

private lemma degree_completeBipartite_inl (m n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] (x : Fin m) :
    (completeBipartiteGraph (Fin m) (Fin n)).degree (Sum.inl x) = n := by
  rw [← card_neighborFinset_eq_degree]
  have hnb : (completeBipartiteGraph (Fin m) (Fin n)).neighborFinset (Sum.inl x) =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by ext z; cases z <;> simp
  rw [hnb, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma degree_completeBipartite_inr (m n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] (y : Fin n) :
    (completeBipartiteGraph (Fin m) (Fin n)).degree (Sum.inr y) = m := by
  rw [← card_neighborFinset_eq_degree]
  have hnb : (completeBipartiteGraph (Fin m) (Fin n)).neighborFinset (Sum.inr y) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by ext z; cases z <;> simp
  rw [hnb, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma isEulerianGraph_completeBipartite (m n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin (2 * m)) (Fin (2 * n))).Adj]
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (completeBipartiteGraph (Fin (2 * m)) (Fin (2 * n))).IsEulerianGraph := by
  let G := completeBipartiteGraph (Fin (2 * m)) (Fin (2 * n))
  have h0_l : Fin (2 * m) := ⟨0, by omega⟩
  have h0_r : Fin (2 * n) := ⟨0, by omega⟩
  have : Nonempty (Fin (2 * m) ⊕ Fin (2 * n)) := ⟨.inl h0_l⟩
  have hconn : G.Connected := by
    have hreach : ∀ v : Fin (2 * m) ⊕ Fin (2 * n), G.Reachable (Sum.inl h0_l) v := by
      rintro (x | y)
      · exact (by simp [G] : G.Adj (Sum.inl h0_l) (Sum.inr h0_r)).reachable.trans
          (by simp [G] : G.Adj (Sum.inr h0_r) (Sum.inl x)).reachable
      · exact (by simp [G] : G.Adj (Sum.inl h0_l) (Sum.inr y)).reachable
    exact Connected.mk fun u v ↦ (hreach u).symm.trans (hreach v)
  refine isEulerianGraph_iff.mpr ⟨hconn, ?_⟩
  rintro (x | y)
  · rw [degree_completeBipartite_inl]; exact even_two_mul n
  · rw [degree_completeBipartite_inr]; exact even_two_mul m

private lemma completeBipartiteGraph_vertex_transitive (m : ℕ) :
    ∀ u v : Fin m ⊕ Fin m,
      ∃ φ : completeBipartiteGraph (Fin m) (Fin m) ≃g completeBipartiteGraph (Fin m) (Fin m),
        φ u = v := by
  intro u v
  have hcongr : ∀ (σ τ : Fin m ≃ Fin m) (x y : Fin m ⊕ Fin m),
      (completeBipartiteGraph (Fin m) (Fin m)).Adj (sumEquivCongr σ τ x)
        (sumEquivCongr σ τ y) ↔
      (completeBipartiteGraph (Fin m) (Fin m)).Adj x y := fun σ τ x y ↦ by
    cases x <;> cases y <;> simp [sumEquivCongr]
  have hcomm : ∀ (x y : Fin m ⊕ Fin m),
      (completeBipartiteGraph (Fin m) (Fin m)).Adj (sumEquivSwap x) (sumEquivSwap y) ↔
      (completeBipartiteGraph (Fin m) (Fin m)).Adj x y := fun x y ↦ by
    cases x <;> cases y <;> simp [sumEquivSwap]
  rcases u with a | a <;> rcases v with b | b
  · exact ⟨⟨sumEquivCongr (Equiv.swap a b) (Equiv.refl _), fun {x y} ↦ hcongr _ _ x y⟩,
      by simp [sumEquivCongr]⟩
  · refine ⟨⟨sumEquivSwap.trans (sumEquivCongr (Equiv.refl _) (Equiv.swap a b)),
        fun {x y} ↦ (hcongr _ _ _ _).trans (hcomm x y)⟩, by simp [sumEquivSwap, sumEquivCongr]⟩
  · refine ⟨⟨sumEquivSwap.trans (sumEquivCongr (Equiv.swap a b) (Equiv.refl _)),
        fun {x y} ↦ (hcongr _ _ _ _).trans (hcomm x y)⟩, by simp [sumEquivSwap, sumEquivCongr]⟩
  · exact ⟨⟨sumEquivCongr (Equiv.refl _) (Equiv.swap a b), fun {x y} ↦ hcongr _ _ x y⟩,
      by simp [sumEquivCongr]⟩

/-- **Theorem `thm:K2s2s` (`Eulerian.tex:611-634`)**: for every `s ≥ 1`,
`(completeBipartiteGraph (Fin (2 * s)) (Fin (2 * s))).avoidanceIndex = 2 * s - 1`. -/
theorem avoidanceIndex_completeBipartite_even {s : ℕ} (hs : 1 ≤ s) :
    (completeBipartiteGraph (Fin (2 * s)) (Fin (2 * s))).avoidanceIndex = 2 * s - 1 := by
  let _instDec := decRelCompleteBipartite (2 * s) (2 * s)
  let G := completeBipartiteGraph (Fin (2 * s)) (Fin (2 * s))
  have : Nonempty (Fin (2 * s) ⊕ Fin (2 * s)) := ⟨.inl ⟨0, by omega⟩⟩
  have heul : G.IsEulerianGraph := isEulerianGraph_completeBipartite s s hs hs
  have hne : G.edgeFinset.Nonempty := ⟨s(Sum.inl ⟨0, by omega⟩, Sum.inr ⟨0, by omega⟩), by
    rw [mem_edgeFinset, mem_edgeSet]; simp [G]⟩
  have hdeg_all : G.IsRegularOfDegree (2 * s) := fun v ↦ by
    cases v with
    | inl x => exact degree_completeBipartite_inl _ _ x
    | inr y => exact degree_completeBipartite_inr _ _ y
  have hmax_eq : G.maxDegree = 2 * s := hdeg_all.maxDegree_eq
  have hmax : G.maxDegree ≤ Fintype.card (Fin (2 * s) ⊕ Fin (2 * s)) - 2 := by
    rw [hmax_eq, Fintype.card_sum, Fintype.card_fin]; omega
  have hub : G.avoidanceIndex ≤ 2 * s - 1 := by
    have h := avoidanceIndex_le_card_sub_maxDegree_sub_one heul hne hmax
    rw [hmax_eq, Fintype.card_sum, Fintype.card_fin] at h; omega
  have hlb : 2 * s - 1 ≤ G.avoidanceIndex := by
    rcases eq_or_lt_of_le hs with rfl | hs2
    · exact one_le_avoidanceIndex heul hne
    · have hvt := avoidanceIndex_eq_vertexAvoidanceIndex_of_iso
        (completeBipartiteGraph_vertex_transitive (2 * s)) (Sum.inl ⟨0, by omega⟩)
      have hC := (bipartiteZigzagWalk_mutuallyAvoiding hs2
        (by omega : 1 ≤ s)).card_le_vertexAvoidanceIndex hne
      have hmin : min (2 * s - 1) (2 * s) = 2 * s - 1 := by omega
      rw [hmin] at hC
      change G.avoidanceIndex = G.vertexAvoidanceIndex (Sum.inl ⟨0, by omega⟩) at hvt
      omega
  exact le_antisymm hub hlb

/-- Isomorphism between `completeBipartiteGraph (Fin m) (Fin m)` and
`completeEquipartiteGraph 2 m`. -/
def completeBipartiteIsoEquipartite (m : ℕ) :
    completeBipartiteGraph (Fin m) (Fin m) ≃g completeEquipartiteGraph 2 m where
  toFun
    | .inl x => (0, x)
    | .inr y => (1, y)
  invFun p := if p.1 = 0 then .inl p.2 else .inr p.2
  left_inv x := by cases x <;> simp
  right_inv p := by rcases p with ⟨i, j⟩; fin_cases i <;> simp
  map_rel_iff' := by intro u v; cases u <;> cases v <;> simp

/-- **Theorem `thm:K2s2s` for `completeEquipartiteGraph 2 (2 * s)`**:
`(completeEquipartiteGraph 2 (2 * s)).avoidanceIndex = 2 * s - 1` for `s ≥ 1`. -/
theorem avoidanceIndex_completeEquipartite_two {s : ℕ} (hs : 1 ≤ s) :
    (completeEquipartiteGraph 2 (2 * s)).avoidanceIndex = 2 * s - 1 := by
  rw [← (completeBipartiteIsoEquipartite (2 * s)).avoidanceIndex_eq]
  exact avoidanceIndex_completeBipartite_even hs

/-- Observation (`Eulerian.tex:342`): $K_{4,4}$ has avoidance index `3`. -/
theorem avoidanceIndex_completeBipartite_four :
    (completeBipartiteGraph (Fin 4) (Fin 4)).avoidanceIndex = 3 :=
  avoidanceIndex_completeBipartite_even (s := 2) (by decide)

/-- Explicit verification of the $K_{6,6}$ squares `E_1, ..., E_5` in `Eulerian.tex:643-696`. -/
theorem k66_zigzag_squares_match :
    (List.ofFn fun r : Fin 6 ↦ List.ofFn fun c : Fin 6 ↦ zigzagSquareEntry 3 3 0 r c) =
      [[1, 12, 13, 24, 25, 36],
       [2, 3, 14, 15, 26, 27],
       [29, 4, 5, 16, 17, 28],
       [30, 7, 6, 19, 18, 31],
       [33, 8, 9, 20, 21, 32],
       [34, 11, 10, 23, 22, 35]] ∧
    (List.ofFn fun r : Fin 6 ↦ List.ofFn fun c : Fin 6 ↦ zigzagSquareEntry 3 3 1 r c) =
      [[36, 1, 7, 6, 19, 18],
       [28, 29, 4, 5, 16, 17],
       [31, 30, 12, 13, 24, 25],
       [32, 33, 8, 9, 20, 21],
       [35, 34, 11, 10, 23, 22],
       [27, 2, 3, 14, 15, 26]] ∧
    (List.ofFn fun r : Fin 6 ↦ List.ofFn fun c : Fin 6 ↦ zigzagSquareEntry 3 3 2 r c) =
      [[22, 36, 1, 11, 10, 23],
       [18, 31, 30, 7, 6, 19],
       [21, 32, 33, 8, 9, 20],
       [25, 35, 34, 12, 13, 24],
       [26, 27, 2, 3, 14, 15],
       [17, 28, 29, 4, 5, 16]] ∧
    (List.ofFn fun r : Fin 6 ↦ List.ofFn fun c : Fin 6 ↦ zigzagSquareEntry 3 3 3 r c) =
      [[16, 17, 36, 1, 4, 5],
       [20, 21, 32, 33, 8, 9],
       [23, 22, 35, 34, 11, 10],
       [15, 26, 27, 2, 3, 14],
       [24, 25, 28, 29, 12, 13],
       [19, 18, 31, 30, 7, 6]] ∧
    (List.ofFn fun r : Fin 6 ↦ List.ofFn fun c : Fin 6 ↦ zigzagSquareEntry 3 3 4 r c) =
      [[9, 20, 21, 36, 1, 8],
       [10, 23, 22, 35, 34, 11],
       [14, 15, 26, 27, 2, 3],
       [5, 16, 17, 28, 29, 4],
       [6, 19, 18, 31, 30, 7],
       [13, 24, 25, 32, 33, 12]] := by
  decide

end BipartiteZigZag

/-! ### Unbalanced Complete Bipartite Graphs $K_{2r,2s}$ (`thm:K2r2s`) -/

section UnbalancedBipartite

private lemma completeBipartite_same_part_iso_left (m n : ℕ) (x₁ x₂ : Fin m) :
    ∃ φ : completeBipartiteGraph (Fin m) (Fin n) ≃g completeBipartiteGraph (Fin m) (Fin n),
      φ (.inl x₁) = .inl x₂ := by
  refine ⟨⟨sumEquivCongr (Equiv.swap x₁ x₂) (Equiv.refl _), fun {u v} ↦ ?_⟩,
    by simp [sumEquivCongr]⟩
  cases u <;> cases v <;> simp [sumEquivCongr]

private lemma completeBipartite_same_part_iso_right (m n : ℕ) (y₁ y₂ : Fin n) :
    ∃ φ : completeBipartiteGraph (Fin m) (Fin n) ≃g completeBipartiteGraph (Fin m) (Fin n),
      φ (.inr y₁) = .inr y₂ := by
  refine ⟨⟨sumEquivCongr (Equiv.refl _) (Equiv.swap y₁ y₂), fun {u v} ↦ ?_⟩,
    by simp [sumEquivCongr]⟩
  cases u <;> cases v <;> simp [sumEquivCongr]

/-- For `1 ≤ r < s`, every vertex in the `2 * r`-part of $K_{2r,2s}$ has vertex avoidance index
`2 * r - 1`. -/
theorem vertexAvoidanceIndex_completeBipartite_left {r s : ℕ} (hr : 1 ≤ r) (hrs : r < s)
    (x : Fin (2 * r)) :
    (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * s))).vertexAvoidanceIndex (.inl x) =
      2 * r - 1 := by
  let _instDec := decRelCompleteBipartite (2 * r) (2 * s)
  let K := completeBipartiteGraph (Fin (2 * r)) (Fin (2 * s))
  have heul : K.IsEulerianGraph := isEulerianGraph_completeBipartite r s hr (by omega)
  have hne : K.edgeFinset.Nonempty := ⟨s(.inl ⟨0, by omega⟩, .inr ⟨0, by omega⟩), by
    rw [mem_edgeFinset, mem_edgeSet]; simp [K]⟩
  have hsame : ∀ x', K.vertexAvoidanceIndex (.inl x') =
      K.vertexAvoidanceIndex (.inl x) := fun x' ↦ by
    obtain ⟨φ, hφ⟩ := completeBipartite_same_part_iso_left (2 * r) (2 * s) x x'
    rw [← hφ, φ.vertexAvoidanceIndex_eq (.inl x)]
  have hub : K.vertexAvoidanceIndex (.inl x) ≤ 2 * r - 1 := by
    let x₀ : Fin (2 * r) := ⟨0, by omega⟩
    let x₁ : Fin (2 * r) := ⟨1, by omega⟩
    have hx10 : (.inl x₁ : Fin (2 * r) ⊕ Fin (2 * s)) ≠ .inl x₀ := by
      simp [x₀, x₁, Fin.ext_iff]
    have hnadj : ¬ K.Adj (.inl x₀) (.inl x₁) := by simp [K]
    have hbound := vertexAvoidanceIndex_sub_one_mul_degree_add_two_le_nonNeighborDegreeSum
      heul hne hx10 hnadj
    have hS : nonNeighborDegreeSum K (.inl x₀) = (2 * r - 1) * (2 * s) := by
      rw [nonNeighborDegreeSum_def]
      have hset : nonNeighborFinset K (.inl x₀) =
          (Finset.univ.erase x₀).map ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext z; cases z with
        | inl a => simp [K]
        | inr b => simp [K]
      rw [hset, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk]
      have hdeg_eq : ∀ a : Fin (2 * r), K.degree (Sum.inl a) = 2 * s :=
        fun a ↦ degree_completeBipartite_inl (2 * r) (2 * s) a
      simp_rw [hdeg_eq]
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    rw [hsame x₁, degree_completeBipartite_inl, hS] at hbound
    have hlt : (K.vertexAvoidanceIndex (.inl x) - 1) * (2 * s) < (2 * r - 1) * (2 * s) := by omega
    have hlt' := Nat.lt_of_mul_lt_mul_right hlt
    omega
  have hlb : 2 * r - 1 ≤ K.vertexAvoidanceIndex (.inl x) := by
    rcases eq_or_lt_of_le hr with rfl | hr2
    · exact one_le_vertexAvoidanceIndex heul hne (Sum.inl x)
    · rw [← hsame ⟨0, by omega⟩]
      have hC := (bipartiteZigzagWalk_mutuallyAvoiding hr2
        (by omega : 1 ≤ s)).card_le_vertexAvoidanceIndex hne
      have hmin : min (2 * r - 1) (2 * s) = 2 * r - 1 := by omega
      rwa [hmin] at hC
  exact le_antisymm hub hlb

/-- For `1 ≤ r < s`, every vertex in the `2 * s`-part of $K_{2r,2s}$ has vertex avoidance index
`2 * r`. -/
theorem vertexAvoidanceIndex_completeBipartite_right {r s : ℕ} (hr : 1 ≤ r) (hrs : r < s)
    (y : Fin (2 * s)) :
    (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * s))).vertexAvoidanceIndex (.inr y) =
      2 * r := by
  let _instDec := decRelCompleteBipartite (2 * r) (2 * s)
  let K := completeBipartiteGraph (Fin (2 * r)) (Fin (2 * s))
  have heul : K.IsEulerianGraph := isEulerianGraph_completeBipartite r s hr (by omega)
  have hne : K.edgeFinset.Nonempty := ⟨s(.inl ⟨0, by omega⟩, .inr ⟨0, by omega⟩), by
    rw [mem_edgeFinset, mem_edgeSet]; simp [K]⟩
  have hsame : ∀ y', K.vertexAvoidanceIndex (.inr y') =
      K.vertexAvoidanceIndex (.inr y) := fun y' ↦ by
    obtain ⟨φ, hφ⟩ := completeBipartite_same_part_iso_right (2 * r) (2 * s) y y'
    rw [← hφ, φ.vertexAvoidanceIndex_eq (.inr y)]
  have hub : K.vertexAvoidanceIndex (.inr y) ≤ 2 * r := by
    calc K.vertexAvoidanceIndex (Sum.inr y) ≤ K.degree (Sum.inr y) :=
          vertexAvoidanceIndex_le_degree hne (Sum.inr y)
      _ = 2 * r := degree_completeBipartite_inr (2 * r) (2 * s) y
  have hlb : 2 * r ≤ K.vertexAvoidanceIndex (.inr y) := by
    let φ : completeBipartiteGraph (Fin (2 * s)) (Fin (2 * r)) ≃g K :=
      ⟨sumEquivSwap, fun {u v} ↦ by cases u <;> cases v <;> simp [sumEquivSwap, K]⟩
    have hs2 : 2 ≤ s := by omega
    have hmut := bipartiteZigzagWalk_mutuallyAvoiding hs2 hr
    let C' : Fin (min (2 * s - 1) (2 * r)) → K.Walk (.inr ⟨0, by omega⟩) (.inr ⟨0, by omega⟩) :=
      fun i ↦ (bipartiteZigzagWalk s r i.1 hs2 hr (by omega)).map φ.toHom
    have hC' : K.MutuallyAvoidingEulerian C' :=
      ⟨fun i ↦ (hmut.1 i).map_iso φ, fun _ _ hne_ij ↦ (hmut.2 hne_ij).map_iso φ⟩
    have hcard := hC'.card_le_vertexAvoidanceIndex hne
    have hmin : min (2 * s - 1) (2 * r) = 2 * r := by omega
    rw [hmin, hsame ⟨0, by omega⟩] at hcard
    exact hcard
  exact le_antisymm hub hlb

/-- **Theorem `thm:K2r2s`, part 1 (`Eulerian.tex:718-720`)**: for `1 ≤ r < s`,
`(completeBipartiteGraph (Fin (2 * r)) (Fin (2 * s))).avoidanceIndex = 2 * r - 1`. -/
theorem avoidanceIndex_completeBipartite_unbalanced {r s : ℕ} (hr : 1 ≤ r) (hrs : r < s) :
    (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * s))).avoidanceIndex = 2 * r - 1 := by
  let K := completeBipartiteGraph (Fin (2 * r)) (Fin (2 * s))
  have : Nonempty (Fin (2 * r) ⊕ Fin (2 * s)) := ⟨.inl ⟨0, by omega⟩⟩
  refine le_antisymm ?_ ?_
  · calc K.avoidanceIndex ≤ K.vertexAvoidanceIndex (.inl ⟨0, by omega⟩) :=
        K.avoidanceIndex_le_vertexAvoidanceIndex _
      _ = 2 * r - 1 := vertexAvoidanceIndex_completeBipartite_left hr hrs _
  · rw [le_avoidanceIndex_iff]
    rintro (x | y)
    · rw [vertexAvoidanceIndex_completeBipartite_left hr hrs x]
    · rw [vertexAvoidanceIndex_completeBipartite_right hr hrs y]; omega

/-- **Theorem `thm:K2r2s`, part 2 (`Eulerian.tex:718-720`)**: for `1 ≤ r < s`,
`(completeBipartiteGraph (Fin (2 * r)) (Fin (2 * s))).meanAvoidanceIndex = 2 * r - r / (r + s)`. -/
theorem meanAvoidanceIndex_completeBipartite_unbalanced {r s : ℕ} (hr : 1 ≤ r) (hrs : r < s) :
    (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * s))).meanAvoidanceIndex =
      (2 * r : ℚ) - (r : ℚ) / ((r + s : ℕ) : ℚ) := by
  let K := completeBipartiteGraph (Fin (2 * r)) (Fin (2 * s))
  rw [meanAvoidanceIndex_def, Fintype.sum_sum_type, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin]
  simp_rw [vertexAvoidanceIndex_completeBipartite_left hr hrs,
    vertexAvoidanceIndex_completeBipartite_right hr hrs]
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  have hr_pos : (0 : ℚ) < (r : ℚ) + (s : ℚ) := by exact_mod_cast (by omega : 0 < r + s)
  have h1 : 1 ≤ 2 * r := by omega
  push_cast [Nat.cast_sub h1]
  field_simp
  ring

/-- Remark on $K_{2,2s}$ (`Eulerian.tex:714`): for `1 < s`,
`(completeBipartiteGraph (Fin 2) (Fin (2 * s))).meanAvoidanceIndex = 2 - 1 / (s + 1)`. -/
theorem meanAvoidanceIndex_completeBipartite_two {s : ℕ} (hs : 1 < s) :
    (completeBipartiteGraph (Fin 2) (Fin (2 * s))).meanAvoidanceIndex =
      2 - 1 / ((s + 1 : ℕ) : ℚ) := by
  rw [meanAvoidanceIndex_completeBipartite_unbalanced (r := 1) le_rfl hs]
  push_cast
  ring

/-- Explicit verification of all 7 rectangles for $K_{4,6}$ in `Eulerian.tex:727-796`. -/
theorem k46_zigzag_squares_match :
    (List.ofFn fun r : Fin 4 ↦ List.ofFn fun c : Fin 6 ↦ zigzagSquareEntry 2 3 0 r c) =
      [[1, 8, 9, 16, 17, 24],
       [2, 3, 10, 11, 18, 19],
       [21, 4, 5, 12, 13, 20],
       [22, 7, 6, 15, 14, 23]] ∧
    (List.ofFn fun r : Fin 4 ↦ List.ofFn fun c : Fin 6 ↦ zigzagSquareEntry 2 3 1 r c) =
      [[24, 1, 7, 6, 15, 14],
       [20, 21, 4, 5, 12, 13],
       [23, 22, 8, 9, 16, 17],
       [19, 2, 3, 10, 11, 18]] ∧
    (List.ofFn fun r : Fin 4 ↦ List.ofFn fun c : Fin 6 ↦ zigzagSquareEntry 2 3 2 r c) =
      [[13, 24, 1, 4, 5, 12],
       [14, 23, 22, 7, 6, 15],
       [18, 19, 2, 3, 10, 11],
       [17, 20, 21, 8, 9, 16]] ∧
    (List.ofFn fun r : Fin 6 ↦ List.ofFn fun c : Fin 4 ↦ zigzagSquareEntry 3 2 0 r c) =
      [[1, 12, 13, 24],
       [2, 3, 14, 15],
       [17, 4, 5, 16],
       [18, 7, 6, 19],
       [21, 8, 9, 20],
       [22, 11, 10, 23]] ∧
    (List.ofFn fun r : Fin 6 ↦ List.ofFn fun c : Fin 4 ↦ zigzagSquareEntry 3 2 1 r c) =
      [[24, 1, 7, 6],
       [16, 17, 4, 5],
       [19, 18, 12, 13],
       [20, 21, 8, 9],
       [23, 22, 11, 10],
       [15, 2, 3, 14]] ∧
    (List.ofFn fun r : Fin 6 ↦ List.ofFn fun c : Fin 4 ↦ zigzagSquareEntry 3 2 2 r c) =
      [[10, 24, 1, 11],
       [6, 19, 18, 7],
       [9, 20, 21, 8],
       [13, 23, 22, 12],
       [14, 15, 2, 3],
       [5, 16, 17, 4]] ∧
    (List.ofFn fun r : Fin 6 ↦ List.ofFn fun c : Fin 4 ↦ zigzagSquareEntry 3 2 3 r c) =
      [[4, 5, 24, 1],
       [8, 9, 20, 21],
       [11, 10, 23, 22],
       [3, 14, 15, 2],
       [12, 13, 16, 17],
       [7, 6, 19, 18]] := by
  decide

end UnbalancedBipartite

end Papers.arxiv_2304_11021
