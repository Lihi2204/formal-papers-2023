module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John S. Caughman, Ari J. Herman, Taiyo S.
   Terada, "The girth, odd girth, distance function, and diameter of generalized Johnson
   graphs", arXiv:2304.02864, https://arxiv.org/abs/2304.02864, DOI:
   https://doi.org/10.1016/j.disc.2017.08.022. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02864.GirthBounds

import Papers.arxiv_2304_02864.OddGraphGirth

/-!
# Girth of Generalized Johnson Graphs

This module completes the characterization of the extended girth and natural-number girth of
generalized Johnson graphs `SimpleGraph.generalizedJohnsonGraph V k i` under the standing
parameter assumptions `i < k`, `2 * k ≤ Fintype.card V`, and
`¬ (Fintype.card V = 2 * k ∧ i = 0)`:

1. **Odd graphs with `2 < k`**: for `2 < k` and `Fintype.card V = 2 * k + 1`, the odd graph
   `generalizedJohnsonGraph V k 0` is not acyclic and has extended girth and girth equal to `6`,
   ruling out length-`5` cycles via its extended odd girth `2 * k + 1`.
2. **Non-acyclicity and general girth formula**: `generalizedJohnsonGraph V k i` is never acyclic
   in this parameter range, and both `(generalizedJohnsonGraph V k i).egirth` and
   `(generalizedJohnsonGraph V k i).girth` equal `3` when `3 * (k - i) ≤ Fintype.card V`, `4` when
   `Fintype.card V < 3 * (k - i)` and `¬ (Fintype.card V = 2 * k + 1 ∧ i = 0)`, `5` for the
   Petersen graph `(5, 2, 0)`, and `6` for odd graphs `(2 * k + 1, k, 0)` with `2 < k`.
3. **Girth-`4` characterization**: `(generalizedJohnsonGraph V k i).egirth = 4` and
   `(generalizedJohnsonGraph V k i).girth = 4` hold if and only if
   `Fintype.card V < 3 * (k - i)` and `¬ (Fintype.card V = 2 * k + 1 ∧ i = 0)`.

## Main declarations

- `Papers.arxiv_2304_02864.egirth_oddGraph_of_two_lt`
- `Papers.arxiv_2304_02864.not_isAcyclic_generalizedJohnsonGraph`
- `Papers.arxiv_2304_02864.egirth_generalizedJohnsonGraph`
- `Papers.arxiv_2304_02864.girth_generalizedJohnsonGraph`
- `Papers.arxiv_2304_02864.egirth_generalizedJohnsonGraph_eq_four_iff`
- `Papers.arxiv_2304_02864.girth_generalizedJohnsonGraph_eq_four_iff`

## Source correspondence

Corresponds to `arXiv:2304.02864` (*The girth, odd girth, distance function, and diameter of
generalized Johnson graphs* by J. S. Caughman, A. J. Herman, and T. S. Terada),
`main.tex`:
- Theorem `\label{girth-thm}` (lines 241–255):
  `Papers.arxiv_2304_02864.egirth_oddGraph_of_two_lt`,
  `Papers.arxiv_2304_02864.not_isAcyclic_generalizedJohnsonGraph`,
  `Papers.arxiv_2304_02864.egirth_generalizedJohnsonGraph`,
  `Papers.arxiv_2304_02864.girth_generalizedJohnsonGraph`,
  `Papers.arxiv_2304_02864.egirth_generalizedJohnsonGraph_eq_four_iff`,
  `Papers.arxiv_2304_02864.girth_generalizedJohnsonGraph_eq_four_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_02864

open SimpleGraph Finset

section Helpers

private lemma natCast_girth_eq_egirth {α : Type*} {G : SimpleGraph α} (h : ¬ G.IsAcyclic) :
    (G.girth : ℕ∞) = G.egirth := by
  refine le_antisymm natCast_girth_le_egirth ?_
  obtain ⟨_, w, hw, hlen⟩ := exists_girth_eq_length.mpr h
  exact hlen ▸ hw.egirth_le_length

end Helpers

/-! ### 1. Girth of Odd Graphs for `2 < k` -/

section OddGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For `2 < k` and `Fintype.card V = 2 * k + 1`, the odd graph `generalizedJohnsonGraph V k 0`
is not acyclic and has extended girth `6` and natural-number girth `6`. -/
theorem egirth_oddGraph_of_two_lt {k : ℕ} (hk : 2 < k) (hcard : Fintype.card V = 2 * k + 1) :
    ¬ (generalizedJohnsonGraph V k 0).IsAcyclic ∧
      (generalizedJohnsonGraph V k 0).egirth = 6 ∧
      (generalizedJohnsonGraph V k 0).girth = 6 := by
  obtain ⟨hnot, hle⟩ := egirth_oddGraph_le_six (V := V) hk.le hcard
  have hge : 5 ≤ (generalizedJohnsonGraph V k 0).egirth :=
    five_le_egirth_oddGraph (V := V) hk.le hcard
  obtain ⟨_, w, hw, hlen⟩ := exists_egirth_eq_length.mpr hnot
  have hwle : w.length ≤ 6 := ENat.natCast_le_natCast.mp (hlen ▸ hle)
  have hwge : 5 ≤ w.length := ENat.natCast_le_natCast.mp (hlen ▸ hge)
  have hwne5 : w.length ≠ 5 := by
    intro h5
    have hodd : Odd w.length := h5 ▸ (by decide : Odd 5)
    have heodd : (generalizedJohnsonGraph V k 0).eoddGirth ≤ (w.length : ℕ∞) :=
      hw.eoddGirth_le_length hodd
    rw [eoddGirth_oddGraph hk hcard, h5] at heodd
    have hle5 : 2 * k + 1 ≤ 5 := ENat.natCast_le_natCast.mp heodd
    omega
  have hw6 : w.length = 6 := by omega
  have heg : (generalizedJohnsonGraph V k 0).egirth = 6 := by
    rw [hlen, hw6]
    rfl
  have hg : (generalizedJohnsonGraph V k 0).girth = 6 := by
    have hcast : ((generalizedJohnsonGraph V k 0).girth : ℕ∞) = 6 :=
      (natCast_girth_eq_egirth hnot).trans heg
    exact ENat.natCast_inj.mp hcast
  exact ⟨hnot, heg, hg⟩

end OddGraph

/-! ### 2. General Girth Formula -/

section GirthTheorem

variable {V : Type*} [Fintype V] [DecidableEq V] {k i : ℕ}

/-- Under `i < k`, `2 * k ≤ Fintype.card V`, and `¬ (Fintype.card V = 2 * k ∧ i = 0)`,
`generalizedJohnsonGraph V k i` is not acyclic. -/
theorem not_isAcyclic_generalizedJohnsonGraph (hik : i < k) (h2k : 2 * k ≤ Fintype.card V)
    (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0)) :
    ¬ (generalizedJohnsonGraph V k i).IsAcyclic := by
  by_cases h3 : 3 * (k - i) ≤ Fintype.card V
  · have heg3 : (generalizedJohnsonGraph V k i).egirth = 3 :=
      (egirth_generalizedJohnsonGraph_eq_three_iff hik h2k hne).mpr h3
    intro hacyc
    simp [hacyc.egirth_eq_top] at heg3
  · by_cases hodd : ¬ (Fintype.card V = 2 * k + 1 ∧ i = 0)
    · exact not_isAcyclic_generalizedJohnsonGraph_of_ne hik h2k hne hodd
    · push Not at hodd
      obtain ⟨hcard, hi0⟩ := hodd
      subst hi0
      have hk2 : 2 ≤ k := by omega
      rcases eq_or_lt_of_le hk2 with rfl | hkgt
      · exact (egirth_petersen_eq_five (V := V) hcard).1
      · exact (egirth_oddGraph_of_two_lt hkgt hcard).1

/-- Under `i < k`, `2 * k ≤ Fintype.card V`, and `¬ (Fintype.card V = 2 * k ∧ i = 0)`, the
extended girth of `generalizedJohnsonGraph V k i` equals `3` when `3 * (k - i) ≤ Fintype.card V`,
`4` when `Fintype.card V < 3 * (k - i)` and `¬ (Fintype.card V = 2 * k + 1 ∧ i = 0)`, `5` when
`(Fintype.card V, k, i) = (5, 2, 0)`, and `6` when `Fintype.card V = 2 * k + 1`, `i = 0`, and
`2 < k`. -/
theorem egirth_generalizedJohnsonGraph (hik : i < k) (h2k : 2 * k ≤ Fintype.card V)
    (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0)) :
    (generalizedJohnsonGraph V k i).egirth =
      if 3 * (k - i) ≤ Fintype.card V then 3
      else if ¬ (Fintype.card V = 2 * k + 1 ∧ i = 0) then 4
      else if Fintype.card V = 5 ∧ k = 2 ∧ i = 0 then 5
      else 6 := by
  by_cases h3 : 3 * (k - i) ≤ Fintype.card V
  · simp only [h3, ↓reduceIte]
    exact (egirth_generalizedJohnsonGraph_eq_three_iff hik h2k hne).mpr h3
  · simp only [h3, ↓reduceIte]
    by_cases hodd : ¬ (Fintype.card V = 2 * k + 1 ∧ i = 0)
    · simp only [hodd]
      obtain ⟨hnot, _, _⟩ := girth_generalizedJohnsonGraph_le_four hik h2k hne hodd
      have hne3 : (generalizedJohnsonGraph V k i).girth ≠ 3 := fun heq ↦
        h3 ((girth_generalizedJohnsonGraph_eq_three_iff hik h2k hne).mp heq)
      have hg4 : (generalizedJohnsonGraph V k i).girth = 4 := by omega
      rw [← natCast_girth_eq_egirth hnot, hg4]
      rfl
    · simp only [hodd]
      push Not at hodd
      by_cases hp : Fintype.card V = 5 ∧ k = 2 ∧ i = 0
      · simp only [hp]
        rcases hp with ⟨hcard5, rfl, rfl⟩
        exact (egirth_petersen_eq_five hcard5).2.1
      · simp only [hp]
        obtain ⟨hcard, hi0⟩ := hodd
        subst hi0
        have hkgt : 2 < k := by omega
        exact (egirth_oddGraph_of_two_lt hkgt hcard).2.1

/-- Under `i < k`, `2 * k ≤ Fintype.card V`, and `¬ (Fintype.card V = 2 * k ∧ i = 0)`, the
natural-number girth of `generalizedJohnsonGraph V k i` equals `3` when
`3 * (k - i) ≤ Fintype.card V`, `4` when `Fintype.card V < 3 * (k - i)` and
`¬ (Fintype.card V = 2 * k + 1 ∧ i = 0)`, `5` when `(Fintype.card V, k, i) = (5, 2, 0)`, and `6`
when `Fintype.card V = 2 * k + 1`, `i = 0`, and `2 < k`. -/
theorem girth_generalizedJohnsonGraph (hik : i < k) (h2k : 2 * k ≤ Fintype.card V)
    (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0)) :
    (generalizedJohnsonGraph V k i).girth =
      if 3 * (k - i) ≤ Fintype.card V then 3
      else if ¬ (Fintype.card V = 2 * k + 1 ∧ i = 0) then 4
      else if Fintype.card V = 5 ∧ k = 2 ∧ i = 0 then 5
      else 6 := by
  have hnot := not_isAcyclic_generalizedJohnsonGraph hik h2k hne
  have heg := egirth_generalizedJohnsonGraph hik h2k hne
  rw [← natCast_girth_eq_egirth hnot] at heg
  apply ENat.natCast_inj.mp
  rw [heg]
  split_ifs <;> rfl

/-- Under `i < k`, `2 * k ≤ Fintype.card V`, and `¬ (Fintype.card V = 2 * k ∧ i = 0)`, the
extended girth of `generalizedJohnsonGraph V k i` equals `4` if and only if
`Fintype.card V < 3 * (k - i)` and `¬ (Fintype.card V = 2 * k + 1 ∧ i = 0)`. -/
theorem egirth_generalizedJohnsonGraph_eq_four_iff (hik : i < k) (h2k : 2 * k ≤ Fintype.card V)
    (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0)) :
    (generalizedJohnsonGraph V k i).egirth = 4 ↔
      Fintype.card V < 3 * (k - i) ∧ ¬ (Fintype.card V = 2 * k + 1 ∧ i = 0) := by
  rw [egirth_generalizedJohnsonGraph hik h2k hne]
  split_ifs with h3 hodd hp
  · simp [Nat.not_lt.mpr h3]
  · simp [hodd]
  · simp [hodd]
  · simp [Nat.lt_of_not_ge h3, hodd]

/-- Under `i < k`, `2 * k ≤ Fintype.card V`, and `¬ (Fintype.card V = 2 * k ∧ i = 0)`, the
natural-number girth of `generalizedJohnsonGraph V k i` equals `4` if and only if
`Fintype.card V < 3 * (k - i)` and `¬ (Fintype.card V = 2 * k + 1 ∧ i = 0)`. -/
theorem girth_generalizedJohnsonGraph_eq_four_iff (hik : i < k) (h2k : 2 * k ≤ Fintype.card V)
    (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0)) :
    (generalizedJohnsonGraph V k i).girth = 4 ↔
      Fintype.card V < 3 * (k - i) ∧ ¬ (Fintype.card V = 2 * k + 1 ∧ i = 0) := by
  rw [girth_generalizedJohnsonGraph hik h2k hne]
  split_ifs with h3 hodd hp
  · simp [Nat.not_lt.mpr h3]
  · simp [hodd]
  · simp [hodd]
  · simp [Nat.lt_of_not_ge h3, hodd]

end GirthTheorem

end Papers.arxiv_2304_02864
