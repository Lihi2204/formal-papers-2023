module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kouta Okabe, Takuya Mieno, Yuto Nakashima,
   Shunsuke Inenaga, Hideo Bannai, "Linear-time computation of generalized minimal absent words
   for multiple strings", arXiv:2307.01967, https://arxiv.org/abs/2307.01967. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01967.Defs

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

/-!
# Combinatorial Theory, Case Table, and Skip-Link Analysis for `k = 2` Strings

Formalizes Sections 4 and 5 of `arXiv:2307.01967` (`main.tex:487-794`):
- Complete machine-checked verification of all 24 cells of the Fig. 2 label-case table
  (`main.tex:543-573`), including all 9 impossible label combinations.
- Exact characterizations of `MAW(𝒮_{10})` (Cases (1)–(4), `main.tex:582-587`) and
  `MAW(𝒮_{11})` (`main.tex:747`), plus length-1 MAWs.
- **Formalization Notes (Case-1 counterexamples and repairs)**:
  1. Literal Algorithm 1 (`main.tex:603-630`) defines `schar(u) = {b | label(ub) = #_1}` and
     omits the `b̂ ≺ b` branch, so it misses Case (1) (`label(aub) = #_2, label(ub) = #_1#_2`)
     and stalls when `b̂ ≺ b`. We prove concrete counterexamples (`literal_algo1_line7_unreachable`,
     `literal_algo1_counterexample`) and prove the repaired algorithm (Case (1) scan over
     `Char(au)` + two-pointer sorted set-difference `twoPointerDiff (Char au) (schar u)`).
  2. In Algorithm 2 (`main.tex:678-701`, `label(au) = #_1`), we prove `Char(au) ⊆ schar'(u)`
     holds unconditionally (`char_subset_schar10_only1`), so Algorithm 2 is exact as written.
  3. For `B = 11` (`main.tex:746-768`), we prove a concrete counterexample showing
     `Char(au) ⊈ schar''(u)` (`not_char_subset_schar11`), and prove the repaired two-pointer
     sorted set-difference `twoPointerDiff (Char au) (schar'' u)`.

## Main definitions

* `Papers.arxiv_2307_01967.TwoLabel`, `wordTwoLabel`: node/word presence label in
  `{absent, #_1, #_2, #_1#_2}`.
* `Papers.arxiv_2307_01967.fig2Table`: the 24-cell case table of Fig. 2 (`main.tex:543-573`).
* `Papers.arxiv_2307_01967.twoPointerDiff`, `twoPointerDiffSteps`: linear-time sorted
  set-difference scan with explicit step count.

## Main results

* `fig2_bitvec_classification`: verifies all 24 cells of Fig. 2 (`main.tex:543-573`).
* `mem_maw10_cons_append_iff`, `mem_maw11_cons_append_iff`: exact DAWG label characterizations.
* `literal_algo1_line7_unreachable`, `literal_algo1_counterexample`, `not_char_subset_schar11`,
  `char_subset_schar10_only1`: counterexamples and soundness proofs for Algorithms 1, 2, `B = 11`.
* `mem_twoPointerDiff_iff`, `twoPointerDiff_nodup`, `twoPointerDiffSteps_le`: correctness,
  deduplication, and exact step bound `≤ U.length + (twoPointerDiff U L).length`.
-/

public section

namespace Papers.arxiv_2307_01967

variable {α : Type*}

/-! ## Node Labels and the Fig. 2 Case Table (`main.tex:498-499, 543-573`) -/

/-- Presence label of a string or DAWG node with respect to two strings `(S₁, S₂)`
(`main.tex:499, 549-564`). -/
inductive TwoLabel where
  /-- Absent from both `S₁` and `S₂`. -/
  | absent
  /-- Substring of `S₁` only (`#_1`). -/
  | only1
  /-- Substring of `S₂` only (`#_2`). -/
  | only2
  /-- Substring of both `S₁` and `S₂` (`#_1#_2`). -/
  | both
  deriving DecidableEq, Repr

/-- Presence label `label(w)` of a string `w` with respect to `(S₁, S₂)`. -/
noncomputable def wordTwoLabel (S₁ S₂ w : List α) : TwoLabel := by
  classical
  exact match decide (w <:+: S₁), decide (w <:+: S₂) with
    | false, false => .absent
    | true, false => .only1
    | false, true => .only2
    | true, true => .both

theorem wordTwoLabel_in_S1_iff {S₁ S₂ w : List α} :
    (wordTwoLabel S₁ S₂ w = .only1 ∨ wordTwoLabel S₁ S₂ w = .both) ↔ w <:+: S₁ := by
  classical
  unfold wordTwoLabel
  by_cases h1 : w <:+: S₁ <;> by_cases h2 : w <:+: S₂ <;> simp [h1, h2]

theorem wordTwoLabel_in_S2_iff {S₁ S₂ w : List α} :
    (wordTwoLabel S₁ S₂ w = .only2 ∨ wordTwoLabel S₁ S₂ w = .both) ↔ w <:+: S₂ := by
  classical
  unfold wordTwoLabel
  by_cases h1 : w <:+: S₁ <;> by_cases h2 : w <:+: S₂ <;> simp [h1, h2]

theorem wordTwoLabel_eq_absent_iff {S₁ S₂ w : List α} :
    wordTwoLabel S₁ S₂ w = .absent ↔ ¬ w <:+: S₁ ∧ ¬ w <:+: S₂ := by
  classical
  unfold wordTwoLabel
  by_cases h1 : w <:+: S₁ <;> by_cases h2 : w <:+: S₂ <;> simp [h1, h2]

theorem wordTwoLabel_eq_only1_iff {S₁ S₂ w : List α} :
    wordTwoLabel S₁ S₂ w = .only1 ↔ w <:+: S₁ ∧ ¬ w <:+: S₂ := by
  classical
  unfold wordTwoLabel
  by_cases h1 : w <:+: S₁ <;> by_cases h2 : w <:+: S₂ <;> simp [h1, h2]

theorem wordTwoLabel_eq_only2_iff {S₁ S₂ w : List α} :
    wordTwoLabel S₁ S₂ w = .only2 ↔ ¬ w <:+: S₁ ∧ w <:+: S₂ := by
  classical
  unfold wordTwoLabel
  by_cases h1 : w <:+: S₁ <;> by_cases h2 : w <:+: S₂ <;> simp [h1, h2]

theorem wordTwoLabel_eq_both_iff {S₁ S₂ w : List α} :
    wordTwoLabel S₁ S₂ w = .both ↔ w <:+: S₁ ∧ w <:+: S₂ := by
  classical
  unfold wordTwoLabel
  by_cases h1 : w <:+: S₁ <;> by_cases h2 : w <:+: S₂ <;> simp [h1, h2]

/-- Expected bit-vector lookup table from Fig. 2 (`main.tex:543-573`): maps
`(label(au), label(aub), label(ub))` to `none` for impossible (`-`) cells and `some (b₁, b₂)`
for feasible cells where `b₁ = (aub ∈ MAW(S₁))` and `b₂ = (aub ∈ MAW(S₂))`. -/
def fig2Table : TwoLabel → TwoLabel → TwoLabel → Option (Bool × Bool)
  | .both,  .both,   .both  => some (false, false)
  | .only1, .both,   .both  => none
  | .only2, .both,   .both  => none
  | .both,  .only1,  .only1 => some (false, false)
  | .only1, .only1,  .only1 => some (false, false)
  | .only2, .only1,  .only1 => none
  | .both,  .only1,  .both  => some (false, true)
  | .only1, .only1,  .both  => some (false, false)
  | .only2, .only1,  .both  => none
  | .both,  .only2,  .only2 => some (false, false)
  | .only1, .only2,  .only2 => none
  | .only2, .only2,  .only2 => some (false, false)
  | .both,  .only2,  .both  => some (true, false)
  | .only1, .only2,  .both  => none
  | .only2, .only2,  .both  => some (false, false)
  | .both,  .absent, .only1 => some (true, false)
  | .only1, .absent, .only1 => some (true, false)
  | .only2, .absent, .only1 => some (false, false)
  | .both,  .absent, .only2 => some (false, true)
  | .only1, .absent, .only2 => some (false, false)
  | .only2, .absent, .only2 => some (false, true)
  | .both,  .absent, .both  => some (true, true)
  | .only1, .absent, .both  => some (true, false)
  | .only2, .absent, .both  => some (false, true)
  | _,      _,       _      => none

/-- **Complete Verification of Fig. 2 (`main.tex:543-573`)**:
Whenever `au ∈ Substr({S₁, S₂})` and `ub ∈ Substr({S₁, S₂})`, the triple
`(label(au), label(aub), label(ub))` never lands in a `none` (`-`) cell, and its `fig2Table`
entry `(b₁, b₂)` equals `(aub ∈ MAW(S₁), aub ∈ MAW(S₂))`. -/
theorem fig2_bitvec_classification {S₁ S₂ u : List α} {a b : α}
    (hau : wordTwoLabel S₁ S₂ (a :: u) ≠ .absent)
    (hub : wordTwoLabel S₁ S₂ (u ++ [b]) ≠ .absent) :
    ∃ b₁ b₂ : Bool,
      fig2Table (wordTwoLabel S₁ S₂ (a :: u))
        (wordTwoLabel S₁ S₂ (a :: (u ++ [b])))
        (wordTwoLabel S₁ S₂ (u ++ [b])) = some (b₁, b₂) ∧
      (b₁ = true ↔ a :: (u ++ [b]) ∈ maw S₁) ∧
      (b₂ = true ↔ a :: (u ++ [b]) ∈ maw S₂) := by
  classical
  have hau_sub1 : (a :: (u ++ [b])) <:+: S₁ → (a :: u) <:+: S₁ := fun h =>
    (show (a :: u) <:+: (a :: (u ++ [b])) from ⟨[], [b], by simp⟩).trans h
  have hau_sub2 : (a :: (u ++ [b])) <:+: S₂ → (a :: u) <:+: S₂ := fun h =>
    (show (a :: u) <:+: (a :: (u ++ [b])) from ⟨[], [b], by simp⟩).trans h
  have hub_sub1 : (a :: (u ++ [b])) <:+: S₁ → (u ++ [b]) <:+: S₁ := fun h =>
    (show (u ++ [b]) <:+: (a :: (u ++ [b])) from ⟨[a], [], by simp⟩).trans h
  have hub_sub2 : (a :: (u ++ [b])) <:+: S₂ → (u ++ [b]) <:+: S₂ := fun h =>
    (show (u ++ [b]) <:+: (a :: (u ++ [b])) from ⟨[a], [], by simp⟩).trans h
  unfold wordTwoLabel at hau hub ⊢
  rw [mem_maw_cons_append_iff, mem_maw_cons_append_iff]
  by_cases h_au1 : (a :: u) <:+: S₁ <;> by_cases h_au2 : (a :: u) <:+: S₂ <;>
  by_cases h_aub1 : (a :: (u ++ [b])) <:+: S₁ <;> by_cases h_aub2 : (a :: (u ++ [b])) <:+: S₂ <;>
  by_cases h_ub1 : (u ++ [b]) <:+: S₁ <;> by_cases h_ub2 : (u ++ [b]) <:+: S₂ <;>
  simp_all [fig2Table]

/-- **Section 5.1 Characterization (`main.tex:582-587`)**:
A length-`≥ 2` word `aub` belongs to `MAW(𝒮_{10})` iff one of Cases (1)–(4) holds. -/
theorem mem_maw10_cons_append_iff {S₁ S₂ u : List α} {a b : α} :
    a :: (u ++ [b]) ∈ mawFamily ![S₁, S₂] ![true, false] ↔
      (wordTwoLabel S₁ S₂ (a :: u) = .both ∧
        wordTwoLabel S₁ S₂ (a :: (u ++ [b])) = .only2 ∧
        wordTwoLabel S₁ S₂ (u ++ [b]) = .both) ∨
      (wordTwoLabel S₁ S₂ (a :: u) = .both ∧
        wordTwoLabel S₁ S₂ (a :: (u ++ [b])) = .absent ∧
        wordTwoLabel S₁ S₂ (u ++ [b]) = .only1) ∨
      (wordTwoLabel S₁ S₂ (a :: u) = .only1 ∧
        wordTwoLabel S₁ S₂ (a :: (u ++ [b])) = .absent ∧
        wordTwoLabel S₁ S₂ (u ++ [b]) = .only1) ∨
      (wordTwoLabel S₁ S₂ (a :: u) = .only1 ∧
        wordTwoLabel S₁ S₂ (a :: (u ++ [b])) = .absent ∧
        wordTwoLabel S₁ S₂ (u ++ [b]) = .both) := by
  classical
  rw [mawFamily_two_10, Set.mem_sdiff, mem_maw_cons_append_iff, mem_maw_cons_append_iff]
  have hau_sub2 : (a :: (u ++ [b])) <:+: S₂ → (a :: u) <:+: S₂ := fun h =>
    (show (a :: u) <:+: (a :: (u ++ [b])) from ⟨[], [b], by simp⟩).trans h
  have hub_sub2 : (a :: (u ++ [b])) <:+: S₂ → (u ++ [b]) <:+: S₂ := fun h =>
    (show (u ++ [b]) <:+: (a :: (u ++ [b])) from ⟨[a], [], by simp⟩).trans h
  unfold wordTwoLabel
  by_cases h_au1 : (a :: u) <:+: S₁ <;> by_cases h_au2 : (a :: u) <:+: S₂ <;>
  by_cases h_aub1 : (a :: (u ++ [b])) <:+: S₁ <;> by_cases h_aub2 : (a :: (u ++ [b])) <:+: S₂ <;>
  by_cases h_ub1 : (u ++ [b]) <:+: S₁ <;> by_cases h_ub2 : (u ++ [b]) <:+: S₂ <;>
  simp_all

/-- Length-1 characterization of `MAW(𝒮_{10})`: `[c] ∈ MAW(𝒮_{10})` iff `label([c]) = #_2`. -/
theorem mem_maw10_singleton_iff {S₁ S₂ : List α} {c : α} :
    [c] ∈ mawFamily ![S₁, S₂] ![true, false] ↔ wordTwoLabel S₁ S₂ [c] = .only2 := by
  rw [mawFamily_two_10, Set.mem_sdiff, mem_maw_singleton_iff, mem_maw_singleton_iff,
    wordTwoLabel_eq_only2_iff]
  have h1 : ∀ S : List α, [c] <:+: S ↔ c ∈ S := fun S =>
    ⟨fun ⟨p, t, h⟩ => h ▸ by simp, fun h => let ⟨p, t, hpt⟩ := List.append_of_mem h
      ⟨p, t, by simpa using hpt.symm⟩⟩
  simp only [h1, not_not]

/-- **Section 5.2 Characterization (`main.tex:747`)**:
A length-`≥ 2` word `aub` belongs to `MAW(𝒮_{11})` iff `label(au) = #_1#_2`,
`label(aub) = absent`, and `label(ub) = #_1#_2`. -/
theorem mem_maw11_cons_append_iff {S₁ S₂ u : List α} {a b : α} :
    a :: (u ++ [b]) ∈ mawFamily ![S₁, S₂] ![true, true] ↔
      wordTwoLabel S₁ S₂ (a :: u) = .both ∧
      wordTwoLabel S₁ S₂ (a :: (u ++ [b])) = .absent ∧
      wordTwoLabel S₁ S₂ (u ++ [b]) = .both := by
  classical
  rw [mawFamily_two_11, Set.mem_inter_iff, mem_maw_cons_append_iff, mem_maw_cons_append_iff]
  unfold wordTwoLabel
  by_cases h_au1 : (a :: u) <:+: S₁ <;> by_cases h_au2 : (a :: u) <:+: S₂ <;>
  by_cases h_aub1 : (a :: (u ++ [b])) <:+: S₁ <;> by_cases h_aub2 : (a :: (u ++ [b])) <:+: S₂ <;>
  by_cases h_ub1 : (u ++ [b]) <:+: S₁ <;> by_cases h_ub2 : (u ++ [b]) <:+: S₂ <;>
  simp_all

/-- Length-1 characterization of `MAW(𝒮_{11})`: `[c] ∈ MAW(𝒮_{11})` iff `label([c]) = absent`. -/
theorem mem_maw11_singleton_iff {S₁ S₂ : List α} {c : α} :
    [c] ∈ mawFamily ![S₁, S₂] ![true, true] ↔ wordTwoLabel S₁ S₂ [c] = .absent := by
  rw [mawFamily_two_11, Set.mem_inter_iff, mem_maw_singleton_iff, mem_maw_singleton_iff,
    wordTwoLabel_eq_absent_iff]
  have h1 : ∀ S : List α, [c] <:+: S ↔ c ∈ S := fun S =>
    ⟨fun ⟨p, t, h⟩ => h ▸ by simp, fun h => let ⟨p, t, hpt⟩ := List.append_of_mem h
      ⟨p, t, by simpa using hpt.symm⟩⟩
  simp only [h1]

/-! ## Formalization Notes: Analysis of Algorithm 1, Algorithm 2, and `B = 11` -/

/-- Exact `Char(au)` condition (`main.tex:597`): `b ∈ Char(au)` iff `aub ∈ Substr({S₁, S₂})`. -/
def inChar (S₁ S₂ au : List α) (b : α) : Prop :=
  wordTwoLabel S₁ S₂ (au ++ [b]) ≠ .absent

/-- Selected list `schar(u)` (`main.tex:595`): `b ∈ schar(u)` iff `label(ub) = #_1`. -/
def inSchar10Both (S₁ S₂ u : List α) (b : α) : Prop :=
  wordTwoLabel S₁ S₂ (u ++ [b]) = .only1

/-- Selected list `schar'(u)` (`main.tex:672`): `b ∈ schar'(u)` iff `label(ub) ∈ {#_1, #_1#_2}`. -/
def inSchar10Only1 (S₁ S₂ u : List α) (b : α) : Prop :=
  wordTwoLabel S₁ S₂ (u ++ [b]) = .only1 ∨ wordTwoLabel S₁ S₂ (u ++ [b]) = .both

/-- Selected list `schar''(u)` (`main.tex:754`): `b ∈ schar''(u)` iff `label(ub) = #_1#_2`. -/
def inSchar11 (S₁ S₂ u : List α) (b : α) : Prop :=
  wordTwoLabel S₁ S₂ (u ++ [b]) = .both

/-- **Algorithm 2 Subset Invariant (`main.tex:678-701`)**:
When `label(au) = #_1`, every outgoing edge `b ∈ Char(au)` satisfies `b ∈ schar'(u)`. Thus the
invariant `b̂ ⪰ b` holds throughout Algorithm 2 without needing a `b̂ ≺ b` branch. -/
theorem char_subset_schar10_only1 {S₁ S₂ u : List α} {a b : α}
    (hau : wordTwoLabel S₁ S₂ (a :: u) = .only1)
    (hb : inChar S₁ S₂ (a :: u) b) :
    inSchar10Only1 S₁ S₂ u b := by
  have hau_not2 : ¬ (a :: u) <:+: S₂ := (wordTwoLabel_eq_only1_iff.mp hau).2
  have haub_not2 : ¬ (a :: (u ++ [b])) <:+: S₂ := fun h =>
    hau_not2 ((show (a :: u) <:+: (a :: (u ++ [b])) from ⟨[], [b], by simp⟩).trans h)
  have haub_1 : (a :: (u ++ [b])) <:+: S₁ := by
    by_contra h1
    exact hb (wordTwoLabel_eq_absent_iff.mpr ⟨h1, haub_not2⟩)
  have hub_1 : (u ++ [b]) <:+: S₁ :=
    (show (u ++ [b]) <:+: (a :: (u ++ [b])) from ⟨[a], [], by simp⟩).trans haub_1
  exact wordTwoLabel_in_S1_iff.mpr hub_1

/-- **Formalization Note 1a (`main.tex:595, 616-619`)**:
In literal Algorithm 1, `L = schar(u) ∪ {$_L}` only contains characters `b` with
`label(ub) = #_1`, which is disjoint from `label(ub) = #_1#_2` checked on line 7. -/
theorem literal_algo1_line7_unreachable {S₁ S₂ u : List α} {b : α}
    (hb : inSchar10Both S₁ S₂ u b) :
    wordTwoLabel S₁ S₂ (u ++ [b]) ≠ .both := by
  rw [hb]; decide

private def checkInfix (u s : List ℕ) : Bool :=
  (List.range (s.length + 1)).any fun i => (s.drop i).take u.length == u

private theorem not_infix_of_check {u s : List ℕ} (h : checkInfix u s = false) :
    ¬ u <:+: s := by
  intro hin
  have : checkInfix u s = true := by
    obtain ⟨p, t, rfl⟩ := hin
    simp only [checkInfix, List.any_eq_true, List.mem_range, beq_iff_eq]
    refine ⟨p.length, by simp only [List.length_append]; omega, ?_⟩
    rw [List.append_assoc, List.drop_left, List.take_left]
  rw [this] at h
  cases h

/-- **Formalization Note 1b (`main.tex:595, 603-630`)**:
Concrete witness `S₁ = [0, 1, 3, 1, 0, 4, 1, 2]`, `S₂ = [0, 1, 0]` (with unique end-markers
if desired, e.g. appending `5` and `6`) where `au = [0, 1]` has `label(au) = #_1#_2`,
Case (1) MAW `[0, 1, 0] ∈ MAW(𝒮_{10})` has `0 ∈ Char(au) \ schar(u)`, and
Case (2) MAW `[0, 1, 2] ∈ MAW(𝒮_{10})` has `2 ∈ schar(u) \ Char(au)` with `0 < 2` (`b̂ ≺ b`,
where literal Algorithm 1 has no branch). -/
theorem literal_algo1_counterexample :
    let S₁ : List ℕ := [0, 1, 3, 1, 0, 4, 1, 2, 5]
    let S₂ : List ℕ := [0, 1, 0, 6]
    let a : ℕ := 0
    let u : List ℕ := [1]
    wordTwoLabel S₁ S₂ (a :: u) = .both ∧
    a :: (u ++ [0]) ∈ mawFamily ![S₁, S₂] ![true, false] ∧
    inChar S₁ S₂ (a :: u) 0 ∧
    ¬ inSchar10Both S₁ S₂ u 0 ∧
    a :: (u ++ [2]) ∈ mawFamily ![S₁, S₂] ![true, false] ∧
    inSchar10Both S₁ S₂ u 2 ∧
    ¬ inChar S₁ S₂ (a :: u) 2 := by
  dsimp only
  have h_au1 : ([0, 1] : List ℕ) <:+: [0, 1, 3, 1, 0, 4, 1, 2, 5] :=
    ⟨[], [3, 1, 0, 4, 1, 2, 5], rfl⟩
  have h_au2 : ([0, 1] : List ℕ) <:+: [0, 1, 0, 6] := ⟨[], [0, 6], rfl⟩
  have h_aub0_1 : ¬ ([0, 1, 0] : List ℕ) <:+: [0, 1, 3, 1, 0, 4, 1, 2, 5] :=
    not_infix_of_check (by decide)
  have h_aub0_2 : ([0, 1, 0] : List ℕ) <:+: [0, 1, 0, 6] := ⟨[], [6], rfl⟩
  have h_ub0_1 : ([1, 0] : List ℕ) <:+: [0, 1, 3, 1, 0, 4, 1, 2, 5] :=
    ⟨[0, 1, 3], [4, 1, 2, 5], rfl⟩
  have h_ub0_2 : ([1, 0] : List ℕ) <:+: [0, 1, 0, 6] := ⟨[0], [6], rfl⟩
  have h_aub2_1 : ¬ ([0, 1, 2] : List ℕ) <:+: [0, 1, 3, 1, 0, 4, 1, 2, 5] :=
    not_infix_of_check (by decide)
  have h_aub2_2 : ¬ ([0, 1, 2] : List ℕ) <:+: [0, 1, 0, 6] := not_infix_of_check (by decide)
  have h_ub2_1 : ([1, 2] : List ℕ) <:+: [0, 1, 3, 1, 0, 4, 1, 2, 5] :=
    ⟨[0, 1, 3, 1, 0, 4], [5], rfl⟩
  have h_ub2_2 : ¬ ([1, 2] : List ℕ) <:+: [0, 1, 0, 6] := not_infix_of_check (by decide)
  have hl_au : wordTwoLabel [0, 1, 3, 1, 0, 4, 1, 2, 5] [0, 1, 0, 6] [0, 1] = .both :=
    wordTwoLabel_eq_both_iff.mpr ⟨h_au1, h_au2⟩
  have hl_aub0 : wordTwoLabel [0, 1, 3, 1, 0, 4, 1, 2, 5] [0, 1, 0, 6] [0, 1, 0] = .only2 :=
    wordTwoLabel_eq_only2_iff.mpr ⟨h_aub0_1, h_aub0_2⟩
  have hl_ub0 : wordTwoLabel [0, 1, 3, 1, 0, 4, 1, 2, 5] [0, 1, 0, 6] [1, 0] = .both :=
    wordTwoLabel_eq_both_iff.mpr ⟨h_ub0_1, h_ub0_2⟩
  have hl_aub2 : wordTwoLabel [0, 1, 3, 1, 0, 4, 1, 2, 5] [0, 1, 0, 6] [0, 1, 2] = .absent :=
    wordTwoLabel_eq_absent_iff.mpr ⟨h_aub2_1, h_aub2_2⟩
  have hl_ub2 : wordTwoLabel [0, 1, 3, 1, 0, 4, 1, 2, 5] [0, 1, 0, 6] [1, 2] = .only1 :=
    wordTwoLabel_eq_only1_iff.mpr ⟨h_ub2_1, h_ub2_2⟩
  refine ⟨hl_au, ?_, ?_, ?_, ?_, hl_ub2, ?_⟩
  · rw [mem_maw10_cons_append_iff]
    exact Or.inl ⟨hl_au, hl_aub0, hl_ub0⟩
  · unfold inChar; rw [show [0, 1] ++ [0] = [0, 1, 0] from rfl, hl_aub0]; decide
  · unfold inSchar10Both; rw [show [1] ++ [0] = [1, 0] from rfl, hl_ub0]; decide
  · rw [mem_maw10_cons_append_iff]
    exact Or.inr (Or.inl ⟨hl_au, hl_aub2, hl_ub2⟩)
  · unfold inChar; rw [show [0, 1] ++ [2] = [0, 1, 2] from rfl, hl_aub2]; simp

/-- **Formalization Note 2 (`main.tex:758-760`)**:
In the `B = 11` case (`label(au) = #_1#_2`), `Char(au)` is NOT necessarily a subset of
`schar''(u) = {b | label(ub) = #_1#_2}`, so substituting `schar''(u)` into literal Algorithm 2
(which omits the `b̂ ≺ b` branch) stalls when `b̂ < b`. Concrete witness with unique end-markers:
`S₁ = [0, 1, 0, 3]`, `S₂ = [0, 1, 4]`, `au = [0, 1]`, `b = 0 ∈ Char(au) \ schar''(u)`. -/
theorem not_char_subset_schar11 :
    let S₁ : List ℕ := [0, 1, 0, 3]
    let S₂ : List ℕ := [0, 1, 4]
    let a : ℕ := 0
    let u : List ℕ := [1]
    wordTwoLabel S₁ S₂ (a :: u) = .both ∧
    inChar S₁ S₂ (a :: u) 0 ∧
    ¬ inSchar11 S₁ S₂ u 0 := by
  dsimp only
  have h_au1 : ([0, 1] : List ℕ) <:+: [0, 1, 0, 3] := ⟨[], [0, 3], rfl⟩
  have h_au2 : ([0, 1] : List ℕ) <:+: [0, 1, 4] := ⟨[], [4], rfl⟩
  have h_aub1 : ([0, 1, 0] : List ℕ) <:+: [0, 1, 0, 3] := ⟨[], [3], rfl⟩
  have h_aub2 : ¬ ([0, 1, 0] : List ℕ) <:+: [0, 1, 4] := not_infix_of_check (by decide)
  have h_ub1 : ([1, 0] : List ℕ) <:+: [0, 1, 0, 3] := ⟨[0], [3], rfl⟩
  have h_ub2 : ¬ ([1, 0] : List ℕ) <:+: [0, 1, 4] := not_infix_of_check (by decide)
  have hl_au : wordTwoLabel [0, 1, 0, 3] [0, 1, 4] [0, 1] = .both :=
    wordTwoLabel_eq_both_iff.mpr ⟨h_au1, h_au2⟩
  have hl_aub : wordTwoLabel [0, 1, 0, 3] [0, 1, 4] [0, 1, 0] = .only1 :=
    wordTwoLabel_eq_only1_iff.mpr ⟨h_aub1, h_aub2⟩
  have hl_ub : wordTwoLabel [0, 1, 0, 3] [0, 1, 4] [1, 0] = .only1 :=
    wordTwoLabel_eq_only1_iff.mpr ⟨h_ub1, h_ub2⟩
  refine ⟨hl_au, ?_, ?_⟩
  · unfold inChar; rw [show [0, 1] ++ [0] = [0, 1, 0] from rfl, hl_aub]; decide
  · unfold inSchar11; rw [show [1] ++ [0] = [1, 0] from rfl, hl_ub]; decide

/-! ## Repaired Linear-Time Two-Pointer Sorted Set-Difference (`L \ U`) -/

section SortedDiff

variable [LinearOrder α]

/-- Repaired two-pointer merge computing `L \ U` for strictly sorted lists `U` (`Char(au)`)
and `L` (the skip-link list `schar(u)`, `schar'(u)`, or `schar''(u)`), handling all three
comparison outcomes `u < l`, `u = l`, and `l < u`. -/
def twoPointerDiff : List α → List α → List α
  | [], L => L
  | _, [] => []
  | u :: U, l :: L =>
    if u < l then
      twoPointerDiff U (l :: L)
    else if u = l then
      twoPointerDiff U L
    else
      l :: twoPointerDiff (u :: U) L

/-- Exact comparison/iteration count of `twoPointerDiff U L`. -/
def twoPointerDiffSteps : List α → List α → ℕ
  | [], L => L.length
  | _, [] => 0
  | u :: U, l :: L =>
    if u < l then
      1 + twoPointerDiffSteps U (l :: L)
    else if u = l then
      1 + twoPointerDiffSteps U L
    else
      1 + twoPointerDiffSteps (u :: U) L

/-- Exact membership specification: for strictly increasing lists `U` and `L`,
`x ∈ twoPointerDiff U L ↔ x ∈ L ∧ x ∉ U`. -/
theorem mem_twoPointerDiff_iff {U L : List α} (hU : U.Pairwise (· < ·))
    (hL : L.Pairwise (· < ·)) {x : α} :
    x ∈ twoPointerDiff U L ↔ x ∈ L ∧ x ∉ U := by
  induction U generalizing L with
  | nil => simp [twoPointerDiff]
  | cons u U ihU =>
    induction L with
    | nil => simp [twoPointerDiff]
    | cons l L ihL =>
      have hU' := (List.pairwise_cons.mp hU)
      have hL' := (List.pairwise_cons.mp hL)
      unfold twoPointerDiff
      by_cases hlt : u < l
      · simp only [hlt, ↓reduceIte]
        rw [ihU hU'.2 hL]
        simp only [List.mem_cons, not_or]
        constructor
        · rintro ⟨hxL, hxU⟩
          refine ⟨hxL, ?_, hxU⟩
          rintro rfl
          rcases hxL with h | h
          · exact lt_irrefl _ (h ▸ hlt)
          · exact lt_asymm hlt (hL'.1 _ h)
        · rintro ⟨hxL, _, hxU⟩
          exact ⟨hxL, hxU⟩
      · simp only [hlt, ↓reduceIte]
        by_cases heq : u = l
        · subst heq
          simp only [↓reduceIte]
          rw [ihU hU'.2 hL'.2]
          simp only [List.mem_cons, not_or]
          constructor
          · rintro ⟨hxL, hxU⟩
            exact ⟨Or.inr hxL, fun h => lt_irrefl _ (h ▸ hL'.1 _ hxL), hxU⟩
          · rintro ⟨rfl | hxL, hne, hxU⟩
            · exact absurd rfl hne
            · exact ⟨hxL, hxU⟩
        · simp only [heq, ↓reduceIte, List.mem_cons]
          rw [ihL hL'.2]
          have hlu : l < u := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
          simp only [List.mem_cons, not_or]
          constructor
          · rintro (rfl | ⟨hxL, hxu, hxU⟩)
            · exact ⟨Or.inl rfl, ne_of_lt hlu, fun hxU => lt_asymm hlu (hU'.1 _ hxU)⟩
            · exact ⟨Or.inr hxL, hxu, hxU⟩
          · rintro ⟨rfl | hxL, hxu, hxU⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxL, hxu, hxU⟩

/-- `twoPointerDiff U L` is strictly increasing whenever `U` and `L` are. -/
theorem pairwise_twoPointerDiff {U L : List α} (hU : U.Pairwise (· < ·))
    (hL : L.Pairwise (· < ·)) : (twoPointerDiff U L).Pairwise (· < ·) := by
  induction U generalizing L with
  | nil => simpa [twoPointerDiff] using hL
  | cons u U ihU =>
    induction L with
    | nil => simp [twoPointerDiff]
    | cons l L ihL =>
      have hU' := List.pairwise_cons.mp hU
      have hL' := List.pairwise_cons.mp hL
      unfold twoPointerDiff
      split_ifs
      · exact ihU hU'.2 hL
      · exact ihU hU'.2 hL'.2
      · rw [List.pairwise_cons]
        refine ⟨fun y hy => ?_, ihL hL'.2⟩
        have hyL : y ∈ L := ((mem_twoPointerDiff_iff hU hL'.2).mp hy).1
        exact hL'.1 y hyL

/-- **Output-sensitive linear step bound**: every step of `twoPointerDiff U L` is charged either
to an element of `U` (`Char(au)`) or to an emitted output element in `twoPointerDiff U L`. -/
theorem twoPointerDiffSteps_le (U L : List α) :
    twoPointerDiffSteps U L ≤ U.length + (twoPointerDiff U L).length := by
  induction U generalizing L with
  | nil => simp [twoPointerDiffSteps, twoPointerDiff]
  | cons u U ihU =>
    induction L with
    | nil => simp [twoPointerDiffSteps, twoPointerDiff]
    | cons l L ihL =>
      unfold twoPointerDiffSteps twoPointerDiff
      split_ifs
      · have h := ihU (l :: L); simp only [List.length_cons] at h ⊢; omega
      · have h := ihU L; simp only [List.length_cons] at h ⊢; omega
      · have h := ihL; simp only [List.length_cons] at h ⊢; omega

end SortedDiff

end Papers.arxiv_2307_01967
