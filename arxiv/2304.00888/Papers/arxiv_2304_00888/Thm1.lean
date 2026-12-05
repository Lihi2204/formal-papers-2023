module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Krishnendu Bhowmick, Miriam Patry, and
Oliver Roche-Newton, "Local differences determined by convex sets", arXiv:2304.00888 (v1),
https://arxiv.org/abs/2304.00888. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2304_00888.Defs

/-!
# Exact Values of `D_3(n)` and `D_3^2(n)` and the `D_{\{1,2,3,5\}}` Correction

Formalizes Theorem 1, the `2`-convex analogue, and the
repaired analysis of `D_{\{1,2,3,5\}}` from Krishnendu Bhowmick, Miriam Patry, and
Oliver Roche-Newton, *Local differences determined by convex sets* (`arXiv:2304.00888v1`).

## Main declarations

* `Papers.arxiv_2304_00888.IsAddConvex.card_add_two_le_card_localDiffUpTo_three`: lower bound
  `|S| + 2 ≤ |D_3(S)|` for every convex finite set `S` of cardinality at least `5`.
* `Papers.arxiv_2304_00888.thm1Seq`, `Papers.arxiv_2304_00888.thm1Finset`: recursive
  `2`-convex extremal sequence `s_0 = 0, s_1 = 10, s_2 = 23, s_3 = 40`,
  `s_{i+4} = s_{i+3} + s_{i+2} - s_i`.
* `Papers.arxiv_2304_00888.isKAddConvex_two_thm1Finset`,
  `Papers.arxiv_2304_00888.card_localDiffUpTo_three_thm1Finset`: `2`-convexity and exact
  `|D_3(thm1Finset n)| = n + 2` for `n ≥ 5`.
* `Papers.arxiv_2304_00888.minLocalDiff_three`,
  `Papers.arxiv_2304_00888.minLocalDiffTwoConvex_three`: exact values `D_3(n) = n + 2` and
  `D_3^2(n) = n + 2` for all `n ≥ 5`.
* `Papers.arxiv_2304_00888.card_localDiffSet_1235_thm1Finset`,
  `Papers.arxiv_2304_00888.counterexample_localDiffSet_1235_six`,
  `Papers.arxiv_2304_00888.not_forall_card_localDiffSet_1235_ge_add_four`,
  `Papers.arxiv_2304_00888.IsAddConvex.card_add_three_le_card_localDiffSet_1235`,
  `Papers.arxiv_2304_00888.minLocalDiffSet_1235`: disproof of the `n + 4` claim for
  `D_{\{1,2,3,5\}}` and sharp determination `D_{\{1,2,3,5\}}(n) = n + 3` for all `n ≥ 6`.

## Source correspondence

* Section 1 (`\label{Thm 1}`, `\eqref{lowerbound}`) & Section 2
  (`\eqref{lowerboundd}`, `\eqref{eq 2}`, `\eqref{eq 3}`, `thm1Seq`):
  `IsAddConvex.card_add_two_le_card_localDiffUpTo_three`, `thm1Seq`,
  `thm1Finset`, `minLocalDiff_three`, `minLocalDiffTwoConvex_three`.
* Section 2 (lines 321–326, `D_{\{1,2,3,5\}}(S)`):
  `card_localDiffSet_1235_thm1Finset`, `counterexample_localDiffSet_1235_six`,
  `not_forall_card_localDiffSet_1235_ge_add_four`,
  `IsAddConvex.card_add_three_le_card_localDiffSet_1235`, `minLocalDiffSet_1235`.

## Formalization Notes

* In `arXiv:2304.00888v1` (Section 2, lines 321–326), the text asserts that the extremal set
  `S = thm1Finset n` satisfies `|D_{\{1,2,3,5\}}(S)| = n + 4` and that every convex set `S'` of
  size `n` satisfies `|D_{\{1,2,3,5\}}(S')| ≥ n + 4`. In fact `s_{k+5} - s_k = d_{k+8}` equals
  `s_{k+6} - s_{k+3} ∈ D_3(S)` for all `k ≤ n - 7`, leaving only `s_{n-1} - s_{n-6}` outside
  `D_3(S)`; hence `|D_{\{1,2,3,5\}}(thm1Finset n)| = n + 3` for `n ≥ 6` (`7` at `n = 5`) and
  `D_{\{1,2,3,5\}}(n) = n + 3` for all `n ≥ 6`.
-/

@[expose] public section

namespace Papers.arxiv_2304_00888

open Finset

/-! ### Lower Bound `|D_3(S)| ≥ |S| + 2` for `|S| ≥ 5` -/

section LowerBoundThree

section Helpers

variable {α : Type*} [AddCommGroup α] [LinearOrder α]

/-- Auxiliary ordered sequence `s_1-s_0, s_2-s_1, s_2-s_0, s_3-s_1, s_3-s_0, s_4-s_1, ...`
of length `#S + 1` in `D_3(S)`. -/
private def thm1SeqU (S : Finset α) (hcard : 5 ≤ #S) (k : Fin (#S + 1)) : α :=
  if k.1 = 0 then S.orderEmbOfFin rfl ⟨1, by omega⟩ - S.orderEmbOfFin rfl ⟨0, by omega⟩
  else if k.1 = 1 then S.orderEmbOfFin rfl ⟨2, by omega⟩ - S.orderEmbOfFin rfl ⟨1, by omega⟩
  else if k.1 = 2 then S.orderEmbOfFin rfl ⟨2, by omega⟩ - S.orderEmbOfFin rfl ⟨0, by omega⟩
  else if k.1 = 3 then S.orderEmbOfFin rfl ⟨3, by omega⟩ - S.orderEmbOfFin rfl ⟨1, by omega⟩
  else if k.1 = 4 then S.orderEmbOfFin rfl ⟨3, by omega⟩ - S.orderEmbOfFin rfl ⟨0, by omega⟩
  else S.orderEmbOfFin rfl ⟨k.1 - 1, by omega⟩ - S.orderEmbOfFin rfl ⟨k.1 - 4, by omega⟩

private lemma thm1SeqU_zero {S : Finset α} (hcard : 5 ≤ #S) :
    thm1SeqU S hcard ⟨0, by omega⟩ =
      S.orderEmbOfFin rfl ⟨1, by omega⟩ - S.orderEmbOfFin rfl ⟨0, by omega⟩ := by
  simp [thm1SeqU]

private lemma thm1SeqU_one {S : Finset α} (hcard : 5 ≤ #S) :
    thm1SeqU S hcard ⟨1, by omega⟩ =
      S.orderEmbOfFin rfl ⟨2, by omega⟩ - S.orderEmbOfFin rfl ⟨1, by omega⟩ := by
  simp [thm1SeqU]

private lemma thm1SeqU_two {S : Finset α} (hcard : 5 ≤ #S) :
    thm1SeqU S hcard ⟨2, by omega⟩ =
      S.orderEmbOfFin rfl ⟨2, by omega⟩ - S.orderEmbOfFin rfl ⟨0, by omega⟩ := by
  simp [thm1SeqU]

private lemma thm1SeqU_three {S : Finset α} (hcard : 5 ≤ #S) :
    thm1SeqU S hcard ⟨3, by omega⟩ =
      S.orderEmbOfFin rfl ⟨3, by omega⟩ - S.orderEmbOfFin rfl ⟨1, by omega⟩ := by
  simp [thm1SeqU]

private lemma thm1SeqU_four {S : Finset α} (hcard : 5 ≤ #S) :
    thm1SeqU S hcard ⟨4, by omega⟩ =
      S.orderEmbOfFin rfl ⟨3, by omega⟩ - S.orderEmbOfFin rfl ⟨0, by omega⟩ := by
  simp [thm1SeqU]

private lemma thm1SeqU_of_ge_five {S : Finset α} (hcard : 5 ≤ #S) {k : Fin (#S + 1)}
    (hk5 : 5 ≤ k.1) :
    thm1SeqU S hcard k =
      S.orderEmbOfFin rfl ⟨k.1 - 1, by omega⟩ - S.orderEmbOfFin rfl ⟨k.1 - 4, by omega⟩ := by
  simp [thm1SeqU, show k.1 ≠ 0 by omega, show k.1 ≠ 1 by omega, show k.1 ≠ 2 by omega,
    show k.1 ≠ 3 by omega, show k.1 ≠ 4 by omega]

private lemma thm1SeqU_add_five {S : Finset α} (hcard : 5 ≤ #S) {m : ℕ}
    (hm : m + 5 < #S + 1) :
    thm1SeqU S hcard ⟨m + 5, hm⟩ =
      S.orderEmbOfFin rfl ⟨m + 4, by omega⟩ - S.orderEmbOfFin rfl ⟨m + 1, by omega⟩ :=
  thm1SeqU_of_ge_five hcard (by dsimp; omega)

/-- Auxiliary ordered sequence `s_1-s_0, s_2-s_1, s_3-s_2, s_3-s_1, s_4-s_2, s_4-s_1, ...`
of length `#S + 1` in `D_3(S)`. -/
private def thm1SeqV (S : Finset α) (hcard : 5 ≤ #S) (k : Fin (#S + 1)) : α :=
  if k.1 = 0 then S.orderEmbOfFin rfl ⟨1, by omega⟩ - S.orderEmbOfFin rfl ⟨0, by omega⟩
  else if k.1 = 1 then S.orderEmbOfFin rfl ⟨2, by omega⟩ - S.orderEmbOfFin rfl ⟨1, by omega⟩
  else if k.1 = 2 then S.orderEmbOfFin rfl ⟨3, by omega⟩ - S.orderEmbOfFin rfl ⟨2, by omega⟩
  else if k.1 = 3 then S.orderEmbOfFin rfl ⟨3, by omega⟩ - S.orderEmbOfFin rfl ⟨1, by omega⟩
  else if k.1 = 4 then S.orderEmbOfFin rfl ⟨4, by omega⟩ - S.orderEmbOfFin rfl ⟨2, by omega⟩
  else S.orderEmbOfFin rfl ⟨k.1 - 1, by omega⟩ - S.orderEmbOfFin rfl ⟨k.1 - 4, by omega⟩

private lemma thm1SeqV_zero {S : Finset α} (hcard : 5 ≤ #S) :
    thm1SeqV S hcard ⟨0, by omega⟩ =
      S.orderEmbOfFin rfl ⟨1, by omega⟩ - S.orderEmbOfFin rfl ⟨0, by omega⟩ := by
  simp [thm1SeqV]

private lemma thm1SeqV_one {S : Finset α} (hcard : 5 ≤ #S) :
    thm1SeqV S hcard ⟨1, by omega⟩ =
      S.orderEmbOfFin rfl ⟨2, by omega⟩ - S.orderEmbOfFin rfl ⟨1, by omega⟩ := by
  simp [thm1SeqV]

private lemma thm1SeqV_two {S : Finset α} (hcard : 5 ≤ #S) :
    thm1SeqV S hcard ⟨2, by omega⟩ =
      S.orderEmbOfFin rfl ⟨3, by omega⟩ - S.orderEmbOfFin rfl ⟨2, by omega⟩ := by
  simp [thm1SeqV]

private lemma thm1SeqV_three {S : Finset α} (hcard : 5 ≤ #S) :
    thm1SeqV S hcard ⟨3, by omega⟩ =
      S.orderEmbOfFin rfl ⟨3, by omega⟩ - S.orderEmbOfFin rfl ⟨1, by omega⟩ := by
  simp [thm1SeqV]

private lemma thm1SeqV_four {S : Finset α} (hcard : 5 ≤ #S) :
    thm1SeqV S hcard ⟨4, by omega⟩ =
      S.orderEmbOfFin rfl ⟨4, by omega⟩ - S.orderEmbOfFin rfl ⟨2, by omega⟩ := by
  simp [thm1SeqV]

private lemma thm1SeqV_of_ge_five {S : Finset α} (hcard : 5 ≤ #S) {k : Fin (#S + 1)}
    (hk5 : 5 ≤ k.1) :
    thm1SeqV S hcard k =
      S.orderEmbOfFin rfl ⟨k.1 - 1, by omega⟩ - S.orderEmbOfFin rfl ⟨k.1 - 4, by omega⟩ := by
  simp [thm1SeqV, show k.1 ≠ 0 by omega, show k.1 ≠ 1 by omega, show k.1 ≠ 2 by omega,
    show k.1 ≠ 3 by omega, show k.1 ≠ 4 by omega]

private lemma thm1SeqV_add_five {S : Finset α} (hcard : 5 ≤ #S) {m : ℕ}
    (hm : m + 5 < #S + 1) :
    thm1SeqV S hcard ⟨m + 5, hm⟩ =
      S.orderEmbOfFin rfl ⟨m + 4, by omega⟩ - S.orderEmbOfFin rfl ⟨m + 1, by omega⟩ :=
  thm1SeqV_of_ge_five hcard (by dsimp; omega)

private lemma thm1SeqU_mem_localDiffUpTo_three {S : Finset α} (hcard : 5 ≤ #S)
    (k : Fin (#S + 1)) : thm1SeqU S hcard k ∈ localDiffUpTo 3 S := by
  rw [mem_localDiffUpTo_iff]
  rcases hk : k.1 with _ | _ | _ | _ | _ | m
  · refine ⟨⟨1, by omega⟩, ⟨0, by omega⟩, Fin.mk_lt_mk.mpr (by omega), by dsimp; omega, ?_⟩
    rw [show k = ⟨0, by omega⟩ from Fin.ext hk, thm1SeqU_zero]
  · refine ⟨⟨2, by omega⟩, ⟨1, by omega⟩, Fin.mk_lt_mk.mpr (by omega), by dsimp; omega, ?_⟩
    rw [show k = ⟨1, by omega⟩ from Fin.ext hk, thm1SeqU_one]
  · refine ⟨⟨2, by omega⟩, ⟨0, by omega⟩, Fin.mk_lt_mk.mpr (by omega), by dsimp; omega, ?_⟩
    rw [show k = ⟨2, by omega⟩ from Fin.ext hk, thm1SeqU_two]
  · refine ⟨⟨3, by omega⟩, ⟨1, by omega⟩, Fin.mk_lt_mk.mpr (by omega), by dsimp; omega, ?_⟩
    rw [show k = ⟨3, by omega⟩ from Fin.ext hk, thm1SeqU_three]
  · refine ⟨⟨3, by omega⟩, ⟨0, by omega⟩, Fin.mk_lt_mk.mpr (by omega), by dsimp; omega, ?_⟩
    rw [show k = ⟨4, by omega⟩ from Fin.ext hk, thm1SeqU_four]
  · refine ⟨⟨m + 4, by omega⟩, ⟨m + 1, by omega⟩,
      Fin.mk_lt_mk.mpr (by omega), by dsimp; omega, ?_⟩
    rw [thm1SeqU_of_ge_five hcard (by omega)]
    exact congrArg₂ (· - ·)
      (congrArg (S.orderEmbOfFin rfl) (Fin.ext (by dsimp; omega)))
      (congrArg (S.orderEmbOfFin rfl) (Fin.ext (by dsimp; omega)))

private lemma thm1SeqV_mem_localDiffUpTo_three {S : Finset α} (hcard : 5 ≤ #S)
    (k : Fin (#S + 1)) : thm1SeqV S hcard k ∈ localDiffUpTo 3 S := by
  rw [mem_localDiffUpTo_iff]
  rcases hk : k.1 with _ | _ | _ | _ | _ | m
  · refine ⟨⟨1, by omega⟩, ⟨0, by omega⟩, Fin.mk_lt_mk.mpr (by omega), by dsimp; omega, ?_⟩
    rw [show k = ⟨0, by omega⟩ from Fin.ext hk, thm1SeqV_zero]
  · refine ⟨⟨2, by omega⟩, ⟨1, by omega⟩, Fin.mk_lt_mk.mpr (by omega), by dsimp; omega, ?_⟩
    rw [show k = ⟨1, by omega⟩ from Fin.ext hk, thm1SeqV_one]
  · refine ⟨⟨3, by omega⟩, ⟨2, by omega⟩, Fin.mk_lt_mk.mpr (by omega), by dsimp; omega, ?_⟩
    rw [show k = ⟨2, by omega⟩ from Fin.ext hk, thm1SeqV_two]
  · refine ⟨⟨3, by omega⟩, ⟨1, by omega⟩, Fin.mk_lt_mk.mpr (by omega), by dsimp; omega, ?_⟩
    rw [show k = ⟨3, by omega⟩ from Fin.ext hk, thm1SeqV_three]
  · refine ⟨⟨4, by omega⟩, ⟨2, by omega⟩, Fin.mk_lt_mk.mpr (by omega), by dsimp; omega, ?_⟩
    rw [show k = ⟨4, by omega⟩ from Fin.ext hk, thm1SeqV_four]
  · refine ⟨⟨m + 4, by omega⟩, ⟨m + 1, by omega⟩,
      Fin.mk_lt_mk.mpr (by omega), by dsimp; omega, ?_⟩
    rw [thm1SeqV_of_ge_five hcard (by omega)]
    exact congrArg₂ (· - ·)
      (congrArg (S.orderEmbOfFin rfl) (Fin.ext (by dsimp; omega)))
      (congrArg (S.orderEmbOfFin rfl) (Fin.ext (by dsimp; omega)))

end Helpers

variable {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

private lemma thm1SeqU_strictMono {S : Finset α} (hS : S.IsAddConvex) (hcard : 5 ≤ #S) :
    StrictMono (thm1SeqU S hcard) := by
  have hstep : ∀ (i : ℕ) (hi : i + 1 < #S + 1),
      thm1SeqU S hcard ⟨i, by omega⟩ < thm1SeqU S hcard ⟨i + 1, hi⟩ := by
    intro i hi
    rcases i with _ | _ | _ | _ | _ | m
    · rw [thm1SeqU_zero, thm1SeqU_one]
      exact IsAddConvex.lagDiff_lt_lagDiff hS (d := 1) (i := 0) (j := 1)
        le_rfl (by omega) (by omega)
    · rw [thm1SeqU_one, thm1SeqU_two]
      exact sub_lt_sub_left
        ((S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))) _
    · rw [thm1SeqU_two, thm1SeqU_three]
      exact IsAddConvex.lagDiff_lt_lagDiff hS (d := 2) (i := 0) (j := 1)
        (by omega) (by omega) (by omega)
    · rw [thm1SeqU_three, thm1SeqU_four]
      exact sub_lt_sub_left
        ((S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))) _
    · have h1 := IsAddConvex.lagDiff_lt_lagDiff hS (d := 2) (i := 1) (j := 2)
        (by omega) (by omega) (by omega)
      have h2 := IsAddConvex.lagDiff_lt_lagDiff hS (d := 1) (i := 0) (j := 1)
        le_rfl (by omega) (by omega)
      rw [thm1SeqU_four, thm1SeqU_add_five hcard (m := 0) hi]
      calc S.orderEmbOfFin rfl ⟨3, by omega⟩ - S.orderEmbOfFin rfl ⟨0, by omega⟩
          = (S.orderEmbOfFin rfl ⟨3, by omega⟩ - S.orderEmbOfFin rfl ⟨1, by omega⟩) +
              (S.orderEmbOfFin rfl ⟨1, by omega⟩ - S.orderEmbOfFin rfl ⟨0, by omega⟩) := by abel
        _ < (S.orderEmbOfFin rfl ⟨4, by omega⟩ - S.orderEmbOfFin rfl ⟨2, by omega⟩) +
              (S.orderEmbOfFin rfl ⟨2, by omega⟩ - S.orderEmbOfFin rfl ⟨1, by omega⟩) :=
            add_lt_add h1 h2
        _ = S.orderEmbOfFin rfl ⟨4, by omega⟩ - S.orderEmbOfFin rfl ⟨1, by omega⟩ := by abel
    · rw [thm1SeqU_add_five hcard (m := m) (by omega),
        thm1SeqU_add_five hcard (m := m + 1) hi]
      exact IsAddConvex.lagDiff_lt_lagDiff hS (d := 3) (i := m + 1) (j := m + 2)
        (by omega) (by omega) (by omega)
  intro a b hab
  obtain ⟨d, hd⟩ : ∃ d : ℕ, b.1 = a.1 + 1 + d := ⟨b.1 - a.1 - 1, by omega⟩
  have aux : ∀ (d : ℕ) (hb : a.1 + 1 + d < #S + 1),
      thm1SeqU S hcard a < thm1SeqU S hcard ⟨a.1 + 1 + d, hb⟩ := fun d ↦ by
    induction d with
    | zero => intro hb; exact hstep a.1 hb
    | succ d ih => intro hb; exact (ih (by omega)).trans (hstep (a.1 + 1 + d) hb)
  have hb' : (⟨a.1 + 1 + d, by omega⟩ : Fin (#S + 1)) = b := Fin.ext hd.symm
  rw [← hb']; exact aux d (by omega)

private lemma thm1SeqV_strictMono {S : Finset α} (hS : S.IsAddConvex) (hcard : 5 ≤ #S) :
    StrictMono (thm1SeqV S hcard) := by
  have hstep : ∀ (i : ℕ) (hi : i + 1 < #S + 1),
      thm1SeqV S hcard ⟨i, by omega⟩ < thm1SeqV S hcard ⟨i + 1, hi⟩ := by
    intro i hi
    rcases i with _ | _ | _ | _ | _ | m
    · rw [thm1SeqV_zero, thm1SeqV_one]
      exact IsAddConvex.lagDiff_lt_lagDiff hS (d := 1) (i := 0) (j := 1)
        le_rfl (by omega) (by omega)
    · rw [thm1SeqV_one, thm1SeqV_two]
      exact IsAddConvex.lagDiff_lt_lagDiff hS (d := 1) (i := 1) (j := 2)
        le_rfl (by omega) (by omega)
    · rw [thm1SeqV_two, thm1SeqV_three]
      exact sub_lt_sub_left
        ((S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))) _
    · rw [thm1SeqV_three, thm1SeqV_four]
      exact IsAddConvex.lagDiff_lt_lagDiff hS (d := 2) (i := 1) (j := 2)
        (by omega) (by omega) (by omega)
    · rw [thm1SeqV_four, thm1SeqV_add_five hcard (m := 0) hi]
      exact sub_lt_sub_left
        ((S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))) _
    · rw [thm1SeqV_add_five hcard (m := m) (by omega),
        thm1SeqV_add_five hcard (m := m + 1) hi]
      exact IsAddConvex.lagDiff_lt_lagDiff hS (d := 3) (i := m + 1) (j := m + 2)
        (by omega) (by omega) (by omega)
  intro a b hab
  obtain ⟨d, hd⟩ : ∃ d : ℕ, b.1 = a.1 + 1 + d := ⟨b.1 - a.1 - 1, by omega⟩
  have aux : ∀ (d : ℕ) (hb : a.1 + 1 + d < #S + 1),
      thm1SeqV S hcard a < thm1SeqV S hcard ⟨a.1 + 1 + d, hb⟩ := fun d ↦ by
    induction d with
    | zero => intro hb; exact hstep a.1 hb
    | succ d ih => intro hb; exact (ih (by omega)).trans (hstep (a.1 + 1 + d) hb)
  have hb' : (⟨a.1 + 1 + d, by omega⟩ : Fin (#S + 1)) = b := Fin.ext hd.symm
  rw [← hb']; exact aux d (by omega)

/-- Lower bound `#S + 2 ≤ #(localDiffUpTo 3 S)` for every additively convex finite set `S` with
`5 ≤ #S`. -/
theorem IsAddConvex.card_add_two_le_card_localDiffUpTo_three {S : Finset α}
    (hcard : 5 ≤ #S) (hS : S.IsAddConvex) : #S + 2 ≤ #(localDiffUpTo 3 S) := by
  classical
  let w : α := S.orderEmbOfFin rfl ⟨#S - 1, by omega⟩ - S.orderEmbOfFin rfl ⟨#S - 4, by omega⟩
  have hw_not : w ∉ localDiffUpTo 2 S := by
    simpa [w, show #S - 1 - 3 = #S - 4 by omega] using
      IsAddConvex.last_lagDiff_notMem_localDiffUpTo hS (i := 2) (d := 3) (by omega) (by omega)
  have hw_mem : w ∈ localDiffUpTo 3 S := mem_localDiffUpTo_iff.mpr
    ⟨⟨#S - 1, by omega⟩, ⟨#S - 4, by omega⟩, Fin.mk_lt_mk.mpr (by omega), by dsimp; omega, rfl⟩
  have hge1 : #S + 1 ≤ #(localDiffUpTo 3 S) := by
    have h1 := card_le_card (insert_subset_iff.mpr
      ⟨hw_mem, localDiffUpTo_mono_left (by omega : 2 ≤ 3) S⟩)
    rw [card_insert_of_notMem hw_not] at h1
    exact (Nat.add_le_add_right
      (IsAddConvex.card_le_card_localDiffUpTo_two (by omega) hS) 1).trans h1
  by_contra hlt
  push Not at hlt
  have heq_card : #(localDiffUpTo 3 S) = #S + 1 := by omega
  have hu_sub : Finset.univ.image (thm1SeqU S hcard) ⊆ localDiffUpTo 3 S := by
    intro z hz
    obtain ⟨k, _, rfl⟩ := mem_image.mp hz
    exact thm1SeqU_mem_localDiffUpTo_three hcard k
  have hv_sub : Finset.univ.image (thm1SeqV S hcard) ⊆ localDiffUpTo 3 S := by
    intro z hz
    obtain ⟨k, _, rfl⟩ := mem_image.mp hz
    exact thm1SeqV_mem_localDiffUpTo_three hcard k
  have hu_eq : Finset.univ.image (thm1SeqU S hcard) = localDiffUpTo 3 S := by
    refine eq_of_subset_of_card_le hu_sub ?_
    rw [card_image_of_injective _ (thm1SeqU_strictMono hS hcard).injective, card_univ,
      Fintype.card_fin, heq_card]
  have hv_eq : Finset.univ.image (thm1SeqV S hcard) = localDiffUpTo 3 S := by
    refine eq_of_subset_of_card_le hv_sub ?_
    rw [card_image_of_injective _ (thm1SeqV_strictMono hS hcard).injective, card_univ,
      Fintype.card_fin, heq_card]
  have hembU : (localDiffUpTo 3 S).orderEmbOfFin heq_card =
      OrderEmbedding.ofStrictMono (thm1SeqU S hcard) (thm1SeqU_strictMono hS hcard) :=
    (orderEmbOfFin_unique' heq_card fun k ↦ by
      rw [← hu_eq]; exact mem_image_of_mem _ (mem_univ k)).symm
  have hembV : (localDiffUpTo 3 S).orderEmbOfFin heq_card =
      OrderEmbedding.ofStrictMono (thm1SeqV S hcard) (thm1SeqV_strictMono hS hcard) :=
    (orderEmbOfFin_unique' heq_card fun k ↦ by
      rw [← hv_eq]; exact mem_image_of_mem _ (mem_univ k)).symm
  have hUV : thm1SeqU S hcard = thm1SeqV S hcard := by
    ext k
    exact congrArg (fun f : Fin (#S + 1) ↪o α ↦ f k) (hembU.symm.trans hembV)
  have hk2 : thm1SeqU S hcard ⟨2, by omega⟩ = thm1SeqV S hcard ⟨2, by omega⟩ :=
    congrFun hUV ⟨2, by omega⟩
  have hk4 : thm1SeqU S hcard ⟨4, by omega⟩ = thm1SeqV S hcard ⟨4, by omega⟩ :=
    congrFun hUV ⟨4, by omega⟩
  rw [thm1SeqU_two, thm1SeqV_two] at hk2
  rw [thm1SeqU_four, thm1SeqV_four] at hk4
  have hcontra :
      S.orderEmbOfFin rfl ⟨3, by omega⟩ - S.orderEmbOfFin rfl ⟨2, by omega⟩ =
        S.orderEmbOfFin rfl ⟨4, by omega⟩ - S.orderEmbOfFin rfl ⟨3, by omega⟩ := by
    calc S.orderEmbOfFin rfl ⟨3, by omega⟩ - S.orderEmbOfFin rfl ⟨2, by omega⟩
        = S.orderEmbOfFin rfl ⟨2, by omega⟩ - S.orderEmbOfFin rfl ⟨0, by omega⟩ := hk2.symm
      _ = (S.orderEmbOfFin rfl ⟨3, by omega⟩ - S.orderEmbOfFin rfl ⟨0, by omega⟩) -
            (S.orderEmbOfFin rfl ⟨3, by omega⟩ - S.orderEmbOfFin rfl ⟨2, by omega⟩) := by
          abel
      _ = (S.orderEmbOfFin rfl ⟨4, by omega⟩ - S.orderEmbOfFin rfl ⟨2, by omega⟩) -
            (S.orderEmbOfFin rfl ⟨3, by omega⟩ - S.orderEmbOfFin rfl ⟨2, by omega⟩) := by
          rw [hk4]
      _ = S.orderEmbOfFin rfl ⟨4, by omega⟩ - S.orderEmbOfFin rfl ⟨3, by omega⟩ := by abel
  exact (hS 2 (by omega)).ne hcontra

end LowerBoundThree

/-- Lower bound `n + 2 ≤ D_3(n)` for `5 ≤ n`. -/
theorem minLocalDiff_three_ge {n : ℕ} (hn : 5 ≤ n) : n + 2 ≤ minLocalDiff 3 n :=
  le_minLocalDiff_iff.mpr fun _ ⟨hc, hS⟩ ↦
    hc ▸ IsAddConvex.card_add_two_le_card_localDiffUpTo_three (hc ▸ hn) hS

/-- Lower bound `n + 2 ≤ D_3^2(n)` for `5 ≤ n`. -/
theorem minLocalDiffTwoConvex_three_ge {n : ℕ} (hn : 5 ≤ n) : n + 2 ≤ minLocalDiffTwoConvex 3 n :=
  (minLocalDiff_three_ge hn).trans (minLocalDiff_le_minLocalDiffTwoConvex 3 n)

/-! ### Extremal Construction for `D_3(n) = D_3^2(n) = n + 2` -/

section WitnessThree

/-- Recursive integer sequence `s_0 = 0, s_1 = 10, s_2 = 23, s_3 = 40`,
`s_{i + 4} = s_{i + 3} + s_{i + 2} - s_i` realizing `D_3(n) = D_3^2(n) = n + 2`. -/
def thm1Seq : ℕ → ℤ
  | 0 => 0
  | 1 => 10
  | 2 => 23
  | 3 => 40
  | k + 4 => thm1Seq (k + 3) + thm1Seq (k + 2) - thm1Seq k

@[simp]
theorem thm1Seq_zero : thm1Seq 0 = 0 := rfl

@[simp]
theorem thm1Seq_one : thm1Seq 1 = 10 := rfl

@[simp]
theorem thm1Seq_two : thm1Seq 2 = 23 := rfl

@[simp]
theorem thm1Seq_three : thm1Seq 3 = 40 := rfl

/-- Recursive step relation `thm1Seq (k + 4) = thm1Seq (k + 3) + thm1Seq (k + 2) - thm1Seq k`. -/
theorem thm1Seq_step (k : ℕ) :
    thm1Seq (k + 4) = thm1Seq (k + 3) + thm1Seq (k + 2) - thm1Seq k := rfl

/-- Consecutive gap sequence `d_k = s_{k + 1} - s_k` of `Finset.thm1Seq`. -/
private def thm1Gap (k : ℕ) : ℤ := thm1Seq (k + 1) - thm1Seq k

private lemma thm1Gap_zero : thm1Gap 0 = 10 := rfl
private lemma thm1Gap_one : thm1Gap 1 = 13 := rfl
private lemma thm1Gap_two : thm1Gap 2 = 17 := rfl

private lemma thm1Gap_step (k : ℕ) : thm1Gap (k + 3) = thm1Gap (k + 1) + thm1Gap k := by
  dsimp only [thm1Gap]
  rw [thm1Seq_step k]
  ring

private lemma thm1Gap_three : thm1Gap 3 = 23 := by rw [thm1Gap_step 0]; decide
private lemma thm1Gap_four : thm1Gap 4 = 30 := by rw [thm1Gap_step 1]; decide

private lemma thm1Gap_strictMono : StrictMono thm1Gap := by
  have hstep : ∀ k : ℕ, thm1Gap k < thm1Gap (k + 1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | _ | _ | m
      · rw [thm1Gap_zero, thm1Gap_one]; omega
      · rw [thm1Gap_one, thm1Gap_two]; omega
      · rw [thm1Gap_two, thm1Gap_three]; omega
      · rw [thm1Gap_three, thm1Gap_four]; omega
      · rw [show m + 4 + 1 = (m + 2) + 3 by omega, show m + 4 = (m + 1) + 3 by omega,
          thm1Gap_step (m + 2), thm1Gap_step (m + 1)]
        have h1 := ih (m + 1) (by omega)
        have h3 := ih (m + 2) (by omega)
        have h13 : thm1Gap (m + 1) < thm1Gap (m + 3) := by
          calc thm1Gap (m + 1) < thm1Gap (m + 1 + 1) := h1
            _ = thm1Gap (m + 2) := rfl
            _ < thm1Gap (m + 2 + 1) := h3
        linarith
  exact strictMono_nat_of_lt_succ hstep

private lemma thm1Gap_pos (k : ℕ) : 0 < thm1Gap k := by
  calc (0 : ℤ) < thm1Gap 0 := by rw [thm1Gap_zero]; omega
    _ ≤ thm1Gap k := thm1Gap_strictMono.monotone (Nat.zero_le k)

private lemma thm1Gap_diff_strictMono : StrictMono (fun k : ℕ ↦ thm1Gap (k + 1) - thm1Gap k) := by
  let δ : ℕ → ℤ := fun k ↦ thm1Gap (k + 1) - thm1Gap k
  have hδ_step : ∀ k : ℕ, δ (k + 3) = δ (k + 1) + δ k := fun k ↦ by
    dsimp only [δ]
    rw [show k + 3 + 1 = (k + 1) + 3 by omega, thm1Gap_step (k + 1), thm1Gap_step k]
    ring
  have hstep : ∀ k : ℕ, δ k < δ (k + 1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | _ | _ | m
      · dsimp only [δ]; rw [thm1Gap_zero, thm1Gap_one, thm1Gap_two]; omega
      · dsimp only [δ]; rw [thm1Gap_one, thm1Gap_two, thm1Gap_three]; omega
      · dsimp only [δ]; rw [thm1Gap_two, thm1Gap_three, thm1Gap_four]; omega
      · have h5 : thm1Gap 5 = 40 := by rw [thm1Gap_step 2, thm1Gap_three, thm1Gap_two]; omega
        dsimp only [δ]; rw [thm1Gap_three, thm1Gap_four, h5]; omega
      · rw [show m + 4 + 1 = (m + 2) + 3 by omega, show m + 4 = (m + 1) + 3 by omega,
          hδ_step (m + 2), hδ_step (m + 1)]
        have h1 := ih (m + 1) (by omega)
        have h3 := ih (m + 2) (by omega)
        have h13 : δ (m + 1) < δ (m + 3) := by
          calc δ (m + 1) < δ (m + 1 + 1) := h1
            _ = δ (m + 2) := rfl
            _ < δ (m + 2 + 1) := h3
        linarith
  exact strictMono_nat_of_lt_succ hstep

private lemma thm1Seq_strictMono : StrictMono thm1Seq :=
  strictMono_nat_of_lt_succ fun k ↦ sub_pos.mp (thm1Gap_pos k)

private lemma thm1Seq_lag1 (k : ℕ) : thm1Seq (k + 1) - thm1Seq k = thm1Gap k := rfl

private lemma thm1Seq_lag2 (k : ℕ) : thm1Seq (k + 2) - thm1Seq k = thm1Gap (k + 3) := by
  rw [thm1Gap_step k]; dsimp only [thm1Gap]; ring

private lemma thm1Seq_lag3 (k : ℕ) : thm1Seq (k + 3) - thm1Seq k = thm1Gap (k + 5) := by
  rw [thm1Gap_step (k + 2), thm1Gap_step k]; dsimp only [thm1Gap]; ring

private lemma thm1Seq_lag5 (k : ℕ) : thm1Seq (k + 5) - thm1Seq k = thm1Gap (k + 8) := by
  have h1 := thm1Seq_lag3 k
  have h2 := thm1Gap_step (k + 5)
  have h3 := thm1Gap_step (k + 3)
  dsimp only [thm1Gap] at h1 h2 h3 ⊢
  linarith

/-- The `n`-element real witness set `{s_0, ..., s_{n-1}} ⊆ ℝ` from `Finset.thm1Seq`. -/
noncomputable def thm1Finset (n : ℕ) : Finset ℝ :=
  (Finset.range n).image (fun k : ℕ ↦ (thm1Seq k : ℝ))

/-- Definitional equality unfolding `Finset.thm1Finset`. -/
theorem thm1Finset_def (n : ℕ) :
    thm1Finset n = (Finset.range n).image (fun k : ℕ ↦ (thm1Seq k : ℝ)) := rfl

/-- `Finset.thm1Finset n` has cardinality `n`. -/
@[simp]
theorem card_thm1Finset (n : ℕ) : #(thm1Finset n) = n := by
  rw [thm1Finset, card_image_of_injective _
    (fun _ _ h ↦ thm1Seq_strictMono.injective (Int.cast_injective h)), card_range]

/-- `thm1Finset n` is `2`-convex for every `n : ℕ`. -/
theorem isKAddConvex_two_thm1Finset (n : ℕ) : IsKAddConvex 2 (thm1Finset n) := by
  rw [thm1Finset, isKAddConvex_two_image_range_iff
    (fun i j hij _ ↦ Int.cast_lt.mpr (thm1Seq_strictMono hij))]
  refine ⟨fun i _ ↦ ?_, fun i _ ↦ ?_⟩
  · exact_mod_cast thm1Gap_strictMono (Nat.lt_succ_self i)
  · exact_mod_cast thm1Gap_diff_strictMono (Nat.lt_succ_self i)

/-- `Finset.thm1Finset n` belongs to `twoConvexFinsets n` for every `n : ℕ`. -/
theorem thm1Finset_mem_twoConvexFinsets (n : ℕ) : thm1Finset n ∈ twoConvexFinsets n :=
  ⟨card_thm1Finset n, isKAddConvex_two_thm1Finset n⟩

/-- `Finset.thm1Finset n` belongs to `convexFinsets n` for every `n : ℕ`. -/
theorem thm1Finset_mem_convexFinsets (n : ℕ) : thm1Finset n ∈ convexFinsets n :=
  twoConvexFinsets_subset_convexFinsets n (thm1Finset_mem_twoConvexFinsets n)

private lemma localDiffUpTo_three_thm1Finset_eq {n : ℕ} (hn : 5 ≤ n) :
    localDiffUpTo 3 (thm1Finset n) =
      (Finset.range (n + 2)).image (fun m : ℕ ↦ (thm1Gap m : ℝ)) := by
  rw [thm1Finset]; ext z
  rw [mem_localDiffUpTo_image_range_iff (fun i j hij _ ↦ Int.cast_lt.mpr (thm1Seq_strictMono hij))]
  simp only [mem_image, mem_range]
  refine ⟨fun ⟨x, y, hyx, hxn, hle, hz⟩ ↦ ?_, fun ⟨m, hm, hz⟩ ↦ ?_⟩
  · rcases (show x = y + 1 ∨ x = y + 2 ∨ x = y + 3 by omega) with rfl | rfl | rfl
    · exact ⟨y, by omega, by
        have h := congrArg (Int.cast : ℤ → ℝ) (thm1Seq_lag1 y)
        push_cast at h; linarith⟩
    · exact ⟨y + 3, by omega, by
        have h := congrArg (Int.cast : ℤ → ℝ) (thm1Seq_lag2 y)
        push_cast at h; linarith⟩
    · exact ⟨y + 5, by omega, by
        have h := congrArg (Int.cast : ℤ → ℝ) (thm1Seq_lag3 y)
        push_cast at h; linarith⟩
  · by_cases hm1 : m ≤ n - 2
    · refine ⟨m + 1, m, by omega, by omega, by omega, ?_⟩
      have h := congrArg (Int.cast : ℤ → ℝ) (thm1Seq_lag1 m)
      push_cast at h; linarith
    · by_cases hm2 : m ≤ n
      · refine ⟨m - 1, m - 3, by omega, by omega, by omega, ?_⟩
        have h := congrArg (Int.cast : ℤ → ℝ) (thm1Seq_lag2 (m - 3))
        rw [show m - 3 + 2 = m - 1 by omega, show m - 3 + 3 = m by omega] at h
        push_cast at h; linarith
      · refine ⟨m - 2, m - 5, by omega, by omega, by omega, ?_⟩
        have h := congrArg (Int.cast : ℤ → ℝ) (thm1Seq_lag3 (m - 5))
        rw [show m - 5 + 3 = m - 2 by omega, show m - 5 + 5 = m by omega] at h
        push_cast at h; linarith

/-- For `n ≥ 5`, `|D_3(thm1Finset n)| = n + 2`. -/
theorem card_localDiffUpTo_three_thm1Finset {n : ℕ} (hn : 5 ≤ n) :
    #(localDiffUpTo 3 (thm1Finset n)) = n + 2 := by
  rw [localDiffUpTo_three_thm1Finset_eq hn,
    card_image_of_injective _ (fun _ _ h ↦ thm1Gap_strictMono.injective (Int.cast_injective h)),
    card_range]

/-- Exact minimum `minLocalDiff 3 n = n + 2` over all additively convex real sets of size `n`
for every `5 ≤ n`. -/
theorem minLocalDiff_three {n : ℕ} (hn : 5 ≤ n) : minLocalDiff 3 n = n + 2 :=
  le_antisymm
    ((minLocalDiff_le_of_mem (thm1Finset_mem_convexFinsets n)).trans_eq
      (card_localDiffUpTo_three_thm1Finset hn))
    (minLocalDiff_three_ge hn)

/-- Exact minimum `minLocalDiffTwoConvex 3 n = n + 2` over all `2`-convex real sets of size `n`
for every `5 ≤ n`. -/
theorem minLocalDiffTwoConvex_three {n : ℕ} (hn : 5 ≤ n) : minLocalDiffTwoConvex 3 n = n + 2 :=
  le_antisymm
    ((minLocalDiffTwoConvex_le_of_mem (thm1Finset_mem_twoConvexFinsets n)).trans_eq
      (card_localDiffUpTo_three_thm1Finset hn))
    (minLocalDiffTwoConvex_three_ge hn)

end WitnessThree

/-! ### Analysis of `D_{\{1,2,3,5\}}` and Correction of the `n + 4` Claim -/

section LocalDiff1235

private lemma localDiffSet_1235_eq (S : Finset ℝ) :
    localDiffSet ({1, 2, 3, 5} : Finset ℕ) S = localDiffUpTo 3 S ∪ localDiffSet {5} S := by
  have h123 : ({1, 2, 3, 5} : Finset ℕ) = Finset.Icc 1 3 ∪ {5} := by decide
  rw [h123, localDiffSet_union, localDiffUpTo_eq_localDiffSet]

private lemma localDiffSet_1235_thm1Finset_eq {n : ℕ} (hn : 6 ≤ n) :
    localDiffSet ({1, 2, 3, 5} : Finset ℕ) (thm1Finset n) =
      (Finset.range (n + 3)).image (fun m : ℕ ↦ (thm1Gap m : ℝ)) := by
  rw [localDiffSet_1235_eq, localDiffUpTo_three_thm1Finset_eq (by omega), thm1Finset]
  ext z
  rw [mem_union, mem_localDiffSet_image_range_iff
    (fun i j hij _ ↦ Int.cast_lt.mpr (thm1Seq_strictMono hij))]
  simp only [mem_image, mem_range, mem_singleton]
  constructor
  · rintro (⟨m, hm, rfl⟩ | ⟨x, y, hyx, hxn, hxy, hz⟩)
    · exact ⟨m, by omega, rfl⟩
    · obtain rfl : x = y + 5 := by omega
      refine ⟨y + 8, by omega, ?_⟩
      have h := congrArg (Int.cast : ℤ → ℝ) (thm1Seq_lag5 y)
      push_cast at h; linarith
  · rintro ⟨m, hm, rfl⟩
    by_cases hlt : m < n + 2
    · exact Or.inl ⟨m, hlt, rfl⟩
    · obtain rfl : m = n + 2 := by omega
      refine Or.inr ⟨n - 1, n - 6, by omega, by omega, by omega, ?_⟩
      have h := congrArg (Int.cast : ℤ → ℝ) (thm1Seq_lag5 (n - 6))
      rw [show n - 6 + 5 = n - 1 by omega, show n - 6 + 8 = n + 2 by omega] at h
      push_cast at h; linarith

/-- For `n ≥ 6`, `Finset.thm1Finset n` satisfies `|D_{\{1,2,3,5\}}(thm1Finset n)| = n + 3`
(rather than `n + 4`). -/
theorem card_localDiffSet_1235_thm1Finset {n : ℕ} (hn : 6 ≤ n) :
    #(localDiffSet ({1, 2, 3, 5} : Finset ℕ) (thm1Finset n)) = n + 3 := by
  rw [localDiffSet_1235_thm1Finset_eq hn,
    card_image_of_injective _ (fun _ _ h ↦ thm1Gap_strictMono.injective (Int.cast_injective h)),
    card_range]

/-- At `n = 5`, `Finset.thm1Finset 5` has `|D_{\{1,2,3,5\}}(thm1Finset 5)| = 7 = n + 2`. -/
theorem card_localDiffSet_1235_thm1Finset_five :
    #(localDiffSet ({1, 2, 3, 5} : Finset ℕ) (thm1Finset 5)) = 7 := by
  have hemp : localDiffSet ({5} : Finset ℕ) (thm1Finset 5) = ∅ := by
    ext z; simp only [mem_localDiffSet_singleton_iff, notMem_empty, iff_false, not_exists, not_and]
    intro x y _ hxy
    have hcard : #(thm1Finset 5) = 5 := card_thm1Finset 5
    omega
  rw [localDiffSet_1235_eq, hemp, union_empty]
  exact card_localDiffUpTo_three_thm1Finset le_rfl

/-- Concrete `6`-element `2`-convex set `thm1Finset 6` satisfying
`#(localDiffSet {1, 2, 3, 5} (thm1Finset 6)) = 9`. -/
theorem counterexample_localDiffSet_1235_six :
    thm1Finset 6 ∈ convexFinsets 6 ∧ thm1Finset 6 ∈ twoConvexFinsets 6 ∧
      #(localDiffSet ({1, 2, 3, 5} : Finset ℕ) (thm1Finset 6)) = 9 :=
  ⟨thm1Finset_mem_convexFinsets 6, thm1Finset_mem_twoConvexFinsets 6,
    card_localDiffSet_1235_thm1Finset le_rfl⟩

/-- Disproof for every `n ≥ 5` of the lower bound `∀ S ∈ S(n), n + 4 ≤ |D_{\{1,2,3,5\}}(S)|`. -/
theorem not_forall_card_localDiffSet_1235_ge_add_four {n : ℕ} (hn : 5 ≤ n) :
    ¬ ∀ S ∈ convexFinsets n, n + 4 ≤ #(localDiffSet ({1, 2, 3, 5} : Finset ℕ) S) := by
  intro h
  have hmem := thm1Finset_mem_convexFinsets n
  have hle := h (thm1Finset n) hmem
  rcases eq_or_lt_of_le hn with rfl | hn6
  · rw [card_localDiffSet_1235_thm1Finset_five] at hle; omega
  · rw [card_localDiffSet_1235_thm1Finset hn6] at hle; omega

/-- Sharp lower bound `|S| + 3 ≤ |D_{\{1,2,3,5\}}(S)|` for every convex set `S` with `6 ≤ |S|`. -/
theorem IsAddConvex.card_add_three_le_card_localDiffSet_1235 {S : Finset ℝ}
    (hcard : 6 ≤ #S) (hS : S.IsAddConvex) :
    #S + 3 ≤ #(localDiffSet ({1, 2, 3, 5} : Finset ℕ) S) := by
  let w : ℝ := S.orderEmbOfFin rfl ⟨#S - 1, by omega⟩ - S.orderEmbOfFin rfl ⟨#S - 6, by omega⟩
  have hw_not : w ∉ localDiffUpTo 3 S := by
    simpa [w, show #S - 1 - 5 = #S - 6 by omega] using
      IsAddConvex.last_lagDiff_notMem_localDiffUpTo hS (i := 3) (d := 5) (by omega) (by omega)
  have hw_mem : w ∈ localDiffSet ({1, 2, 3, 5} : Finset ℕ) S := mem_localDiffSet_iff.mpr
    ⟨⟨#S - 1, by omega⟩, ⟨#S - 6, by omega⟩, Fin.mk_lt_mk.mpr (by omega),
      by dsimp; rw [show #S - 1 - (#S - 6) = 5 by omega]; decide, rfl⟩
  have hsub : insert w (localDiffUpTo 3 S) ⊆ localDiffSet ({1, 2, 3, 5} : Finset ℕ) S := by
    rw [localDiffSet_1235_eq]
    exact insert_subset_iff.mpr ⟨by rwa [← localDiffSet_1235_eq], subset_union_left⟩
  have h1 := card_le_card hsub
  rw [card_insert_of_notMem hw_not] at h1
  exact (Nat.add_le_add_right
    (IsAddConvex.card_add_two_le_card_localDiffUpTo_three (by omega) hS) 1).trans h1

/-- Sharp repaired value `D_{\{1,2,3,5\}}(n) = n + 3` for all `n ≥ 6`. -/
theorem minLocalDiffSet_1235 {n : ℕ} (hn : 6 ≤ n) :
    minLocalDiffSet ({1, 2, 3, 5} : Finset ℕ) n = n + 3 :=
  le_antisymm
    ((minLocalDiffSet_le_of_mem (thm1Finset_mem_convexFinsets n)).trans_eq
      (card_localDiffSet_1235_thm1Finset hn))
    (le_minLocalDiffSet_iff.mpr fun _ ⟨hc, hS⟩ ↦
      hc ▸ IsAddConvex.card_add_three_le_card_localDiffSet_1235 (hc ▸ hn) hS)

end LocalDiff1235

end Papers.arxiv_2304_00888
