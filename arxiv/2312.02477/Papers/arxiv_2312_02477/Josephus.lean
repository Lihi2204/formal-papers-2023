module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shoei Takahashi, Hikaru Manabe, Aoi
   Murakami, Ryohei Miyadera, "Josephus Nim", arXiv:2312.02477,
   https://arxiv.org/abs/2312.02477. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Josephus.Basic
public import Papers.arxiv_2312_02477.GrundySet

import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Ring

/-!
# Josephus Elimination Order, Recurrences, and Connection to Grundy Blocks

This module formalizes Section 2 of *Josephus Nim* (`arXiv:2312.02477`), defining the `k = 2`
Josephus elimination sequence `e_r` and its from-the-end reindexing `F_s(v) = e_{v - s}` on top
of `List.josephusRound`, `List.josephusElim`, and `Nat.josephus` from
`PaperLib.Combinatorics.Enumerative.Josephus.Basic`, and proving the explicit formulas
relating `F_s` to the Grundy block sets `gBlock s n` and `grundyValue` from
`Papers.arxiv_2312_02477.GrundySet`.

## Main declarations

- `Papers.arxiv_2312_02477.listElimAt`: `(r + 1)`-th element eliminated from a list under
  repeated `List.josephusRound k`.
- `Papers.arxiv_2312_02477.josephusElimSeq`, `Papers.arxiv_2312_02477.josephusFromEnd`:
  1-indexed elimination order `e_r` on `[1, ..., v]` for `k = 2` and the from-the-end sequence
  `F_s(v) = e_{v - s}` for `s < v` (with `F_0(v) = Nat.josephus v 2`).
- `Papers.arxiv_2312_02477.josephusFromEnd_add`,
  `Papers.arxiv_2312_02477.josephusFromEnd_two_mul_add_one`: initial values
  `F_s(s + k) = 2 * k` (`1 ≤ k ≤ s`) and `F_s(2 * s + 1) = 1`.
- `Papers.arxiv_2312_02477.josephusFromEnd_two_mul`,
  `Papers.arxiv_2312_02477.josephusFromEnd_two_mul_add_one_step`: parity recursions
  `F_s(2 * v) = 2 * F_s(v) - 1` and `F_s(2 * v + 1) = 2 * F_s(v) + 1` for `s < v`.
- `Papers.arxiv_2312_02477.josephusFromEnd_two_pow_add`: closed form
  `F_s((2 * s + 1) * 2 ^ n + m) = 2 * m + 1` for `m ≤ (2 * s + 1) * 2 ^ n - 1`.
- `Papers.arxiv_2312_02477.josephusFromEnd_eq_of_mem_gBlock`,
  `Papers.arxiv_2312_02477.mem_gBlock_grundyValue_and_josephusFromEnd`,
  `Papers.arxiv_2312_02477.isPPosition_iff_josephus_eq`: relation
  `F_s(x + 1) = 2 * y + 1` for `(x, y) ∈ gBlock s n`, combined Grundy/Josephus bridge, and
  P-position equivalence `IsPPosition p ↔ Nat.josephus (p.1 + 1) 2 = 2 * p.2 + 1`.

## Source correspondence

- `main.tex` (`arXiv:2312.02477`, Section 2, L504–624):
  - Definition 2.1 (`main.tex:507–511`): `listElimAt`, `josephusElimSeq`, `josephusFromEnd`,
    `josephusFromEnd_zero`.
  - Lemma 2.1 (`main.tex:513–534`): `josephusElimSeq_of_two_mul_le`,
    `josephusFromEnd_add`, `josephusFromEnd_two_mul_add_one`.
  - Lemma 2.2 (`main.tex:536–564`):
    `josephusFromEnd_zero_two_mul`, `josephusFromEnd_zero_two_mul_add_one`,
    `josephusFromEnd_two_mul`, `josephusFromEnd_two_mul_add_one_step`.
  - Theorem 2.1 (`main.tex:567–606`):
    `josephusFromEnd_two_pow_add`.
  - Theorem 2.2 (`main.tex:608–621`):
    `josephusFromEnd_eq_of_mem_gBlock`.
  - Synthesis (`main.tex:40, 622–624`): `mem_gBlock_grundyValue_and_josephusFromEnd`,
    `isPPosition_iff_josephus_eq`.

## Formalization Notes

- In Lemma 2.2 (`main.tex:536–545`), the doubling recursions `F_s(2 * v) = 2 * F_s(v) - 1` and
  `F_s(2 * v + 1) = 2 * F_s(v) + 1` implicitly restrict `(s, v)` to Definition 2.1's domain
  `s < v` (`main.tex:510`, `s = 0, 1, ..., v - 1`). Because `josephusFromEnd` totalizes to `0`
  when `v ≤ s`, `josephusFromEnd_two_mul` and `josephusFromEnd_two_mul_add_one_step` state
  `s < v` explicitly (and `1 ≤ v` for `F_0`).
-/

public section

namespace Papers.arxiv_2312_02477

open PaperLib

/-! ### 1. General `(r + 1)`-th eliminated element under `List.josephusRound` -/

/-- After `r` circular elimination rounds, the length of the remaining list is `l.length - r`. -/
@[simp, grind =]
theorem length_iterate_josephusRound {α : Type*} (k r : ℕ) (l : List α) :
    ((List.josephusRound k)^[r] l).length = l.length - r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', List.length_josephusRound, ih]
    omega

/-- The `(r + 1)`-th element eliminated from `l` under repeated `List.josephusRound k`
(`r = 0` gives the first eliminated element). -/
@[nolint defsWithUnderscore]
def listElimAt {α : Type*} (k : ℕ) (l : List α) (r : ℕ) (hr : r < l.length) : α :=
  (((List.josephusRound k)^[r] l).rotate (k - 1)).head
    (by
      rw [ne_eq, List.rotate_eq_nil_iff, ← List.length_eq_zero_iff,
        length_iterate_josephusRound]
      omega)

/-- Definitional unfolding of `listElimAt`. -/
theorem listElimAt_def {α : Type*} (k : ℕ) (l : List α) (r : ℕ) (hr : r < l.length) :
    listElimAt k l r hr =
      (((List.josephusRound k)^[r] l).rotate (k - 1)).head
        (by
          rw [ne_eq, List.rotate_eq_nil_iff, ← List.length_eq_zero_iff,
            length_iterate_josephusRound]
          omega) := by
  rfl

private lemma listElimAt_congr {α : Type*} (k : ℕ) {l₁ l₂ : List α} (hl : l₁ = l₂)
    (r : ℕ) (hr₁ : r < l₁.length) (hr₂ : r < l₂.length) :
    listElimAt k l₁ r hr₁ = listElimAt k l₂ r hr₂ := by
  subst hl
  rfl

private lemma listElimAt_idx_congr {α : Type*} (k : ℕ) (l : List α) {r₁ r₂ : ℕ}
    (hr : r₁ = r₂) (h₁ : r₁ < l.length) (h₂ : r₂ < l.length) :
    listElimAt k l r₁ h₁ = listElimAt k l r₂ h₂ := by
  subst hr
  rfl

/-- At `r = 0`, `listElimAt` returns the head of `l.rotate (k - 1)`. -/
theorem listElimAt_zero {α : Type*} (k : ℕ) (l : List α) (hr : 0 < l.length) :
    listElimAt k l 0 hr =
      (l.rotate (k - 1)).head
        (by rw [ne_eq, List.rotate_eq_nil_iff, ← List.length_eq_zero_iff]; omega) := by
  rfl

/-- On a singleton list `[a]`, the sole element is eliminated at index `0`. -/
@[simp, grind =]
theorem listElimAt_singleton {α : Type*} (k : ℕ) (a : α)
    (hr : 0 < ([a] : List α).length := by simp) :
    listElimAt k [a] 0 hr = a := by
  rw [listElimAt_zero]
  simp

/-- Advancing by one elimination step shifts `listElimAt` to `l.josephusRound k`. -/
theorem listElimAt_succ {α : Type*} (k : ℕ) (l : List α) (r : ℕ) (hr : r + 1 < l.length) :
    listElimAt k l (r + 1) hr =
      listElimAt k (l.josephusRound k) r (by rw [List.length_josephusRound]; omega) := by
  simp only [listElimAt_def, Function.iterate_succ_apply]

/-- Splitting `a + b` elimination steps into `a` initial rounds followed by `listElimAt` at
index `b`. -/
theorem listElimAt_add_rounds {α : Type*} (k : ℕ) (l : List α) (a b : ℕ)
    (hab : a + b < l.length) :
    listElimAt k l (a + b) hab =
      listElimAt k ((List.josephusRound k)^[a] l) b
        (by rw [length_iterate_josephusRound]; omega) := by
  simp only [listElimAt_def]
  have hiter : (List.josephusRound k)^[a + b] l =
      (List.josephusRound k)^[b] ((List.josephusRound k)^[a] l) := by
    rw [Nat.add_comm, Function.iterate_add_apply]
  simp only [hiter]

/-- `listElimAt` commutes with `List.map`. -/
@[simp, grind =]
theorem listElimAt_map {α β : Type*} (f : α → β) (k : ℕ) (l : List α) (r : ℕ)
    (hr : r < l.length) (hrf : r < (l.map f).length := by rw [List.length_map]; exact hr) :
    listElimAt k (l.map f) r hrf = f (listElimAt k l r hr) := by
  simp only [listElimAt_def, List.josephusRound_iterate_map, ← List.map_rotate, List.head_map]

/-- Every eliminated element returned by `listElimAt` belongs to the initial list. -/
theorem listElimAt_mem {α : Type*} (k : ℕ) (l : List α) (r : ℕ) (hr : r < l.length) :
    listElimAt k l r hr ∈ l := by
  induction r generalizing l with
  | zero =>
    rw [listElimAt_zero]
    exact List.mem_rotate.mp (List.head_mem _)
  | succ r ih =>
    rw [listElimAt_succ]
    exact List.mem_josephusRound (ih (List.josephusRound k l) _)

/-- The final index `l.length - 1` in `listElimAt` agrees with the survivor `List.josephusElim`.
-/
theorem listElimAt_last {α : Type*} (k : ℕ) (l : List α) (hl : l ≠ []) :
    listElimAt k l (l.length - 1)
        (Nat.sub_lt (List.length_pos_iff.mpr hl) Nat.zero_lt_one) =
      l.josephusElim k hl := by
  if hlen : l.length = 1 then
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen
    simp
  else
    have htwo : 2 ≤ l.length := by
      have hpos : 0 < l.length := List.length_pos_iff.mpr hl
      omega
    have hsub : l.length - 1 = ((List.josephusRound k l).length - 1) + 1 := by
      rw [List.length_josephusRound]
      omega
    have hne : List.josephusRound k l ≠ [] := List.josephusRound_ne_nil htwo
    calc
      listElimAt k l (l.length - 1) _ =
          listElimAt k l (((List.josephusRound k l).length - 1) + 1)
            (by rw [List.length_josephusRound]; omega) :=
        listElimAt_idx_congr k l hsub _ _
      _ = listElimAt k (List.josephusRound k l) ((List.josephusRound k l).length - 1)
            (Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.zero_lt_one) :=
        listElimAt_succ k l _ _
      _ = List.josephusElim k (List.josephusRound k l) hne :=
        listElimAt_last k (List.josephusRound k l) hne
      _ = List.josephusElim k l hl :=
        (List.josephusElim_of_two_le_length hl htwo).symm
termination_by l.length
decreasing_by
  rw [List.length_josephusRound]
  omega

/-! ### 2. The `k = 2` elimination order `e_r` and `F_s(v)` -/

/-- The `r`-th number eliminated (`e_r`) in the `k = 2` Josephus circle `1, 2, ..., v` for
`1 ≤ r ≤ v` (with `e_v` the final survivor), and `0` outside `1 ≤ r ≤ v`. -/
@[nolint defsWithUnderscore]
def josephusElimSeq (v r : ℕ) : ℕ :=
  if hr : 1 ≤ r ∧ r ≤ v then
    listElimAt 2 (List.Ico 1 (v + 1)) (r - 1) (by rw [List.Ico.length]; omega)
  else 0

/-- Definitional unfolding of `josephusElimSeq`. -/
theorem josephusElimSeq_def (v r : ℕ) :
    josephusElimSeq v r =
      if hr : 1 ≤ r ∧ r ≤ v then
        listElimAt 2 (List.Ico 1 (v + 1)) (r - 1) (by rw [List.Ico.length]; omega)
      else 0 := by
  rfl

/-- Evaluation of `josephusElimSeq` on the domain `1 ≤ r ≤ v`. -/
theorem josephusElimSeq_eq_listElimAt {v r : ℕ} (hr1 : 1 ≤ r) (hrv : r ≤ v) :
    josephusElimSeq v r =
      listElimAt 2 (List.Ico 1 (v + 1)) (r - 1) (by rw [List.Ico.length]; omega) := by
  simp only [josephusElimSeq_def, hr1, hrv, and_self, ↓reduceDIte]

/-- At `v = 0`, `josephusElimSeq 0 r` is `0`. -/
@[simp, grind =]
theorem josephusElimSeq_zero_left (r : ℕ) : josephusElimSeq 0 r = 0 := by
  rw [josephusElimSeq_def]
  exact dite_eq_right_iff.mpr fun h ↦ by omega

/-- At `r = 0`, `josephusElimSeq v 0` is `0`. -/
@[simp, grind =]
theorem josephusElimSeq_zero_right (v : ℕ) : josephusElimSeq v 0 = 0 := by
  rw [josephusElimSeq_def]
  exact dite_eq_right_iff.mpr fun h ↦ by omega

/-- On `1 ≤ r ≤ v`, `josephusElimSeq v r` is at least `1`. -/
theorem one_le_josephusElimSeq {v r : ℕ} (hr1 : 1 ≤ r) (hrv : r ≤ v) :
    1 ≤ josephusElimSeq v r := by
  rw [josephusElimSeq_eq_listElimAt hr1 hrv]
  exact (List.Ico.mem.mp (listElimAt_mem 2 (List.Ico 1 (v + 1)) (r - 1) _)).1

/-- For all `v` and `r`, `josephusElimSeq v r ≤ v`. -/
theorem josephusElimSeq_le (v r : ℕ) : josephusElimSeq v r ≤ v := by
  by_cases hr : 1 ≤ r ∧ r ≤ v
  · rw [josephusElimSeq_eq_listElimAt hr.1 hr.2]
    have hmem := List.Ico.mem.mp
      (listElimAt_mem 2 (List.Ico 1 (v + 1)) (r - 1) (by rw [List.Ico.length]; omega))
    omega
  · rw [josephusElimSeq_def, dite_eq_right_iff.mpr fun h ↦ absurd h hr]
    exact Nat.zero_le v

/-- For `1 ≤ v`, `josephusElimSeq v v` equals the classical survivor `Nat.josephus v 2`. -/
theorem josephusElimSeq_self {v : ℕ} (hv : 1 ≤ v) :
    josephusElimSeq v v = Nat.josephus v 2 := by
  have hne : List.Ico 1 (v + 1) ≠ [] := by rw [ne_eq, List.Ico.eq_empty_iff]; omega
  have hvne : v ≠ 0 := by omega
  rw [josephusElimSeq_eq_listElimAt hv le_rfl]
  simp only [Nat.josephus_def, hvne, ↓reduceDIte]
  calc
    listElimAt 2 (List.Ico 1 (v + 1)) (v - 1) _ =
        listElimAt 2 (List.Ico 1 (v + 1)) ((List.Ico 1 (v + 1)).length - 1)
          (Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.zero_lt_one) :=
      listElimAt_idx_congr 2 (List.Ico 1 (v + 1)) (by rw [List.Ico.length]; omega) _ _
    _ = List.josephusElim 2 (List.Ico 1 (v + 1)) hne := listElimAt_last 2 _ hne

/-- The `(s + 1)`-th number from the end in the `k = 2` elimination sequence on `1, ..., v`:
`F_s(v) = e_{v - s}` for `s < v`, and `0` off-domain. -/
@[nolint defsWithUnderscore]
def josephusFromEnd (s v : ℕ) : ℕ :=
  if s < v then josephusElimSeq v (v - s) else 0

/-- Definitional unfolding of `josephusFromEnd`. -/
theorem josephusFromEnd_def (s v : ℕ) :
    josephusFromEnd s v = if s < v then josephusElimSeq v (v - s) else 0 := by
  rfl

/-- Outside the domain `s < v`, `josephusFromEnd s v` equals `0`. -/
@[simp, grind =]
theorem josephusFromEnd_of_le {s v : ℕ} (hvs : v ≤ s) : josephusFromEnd s v = 0 := by
  rw [josephusFromEnd_def, ite_eq_right_iff.mpr fun h ↦ by omega]

/-- On the domain `s < v`, `josephusFromEnd s v` evaluates directly via `listElimAt`. -/
theorem josephusFromEnd_eq_listElimAt {s v : ℕ} (hsv : s < v) :
    josephusFromEnd s v =
      listElimAt 2 (List.Ico 1 (v + 1)) (v - s - 1) (by rw [List.Ico.length]; omega) := by
  simp only [josephusFromEnd_def, hsv, ↓reduceIte]
  exact josephusElimSeq_eq_listElimAt (by omega) (by omega)

/-- On `s < v`, `1 ≤ josephusFromEnd s v`. -/
theorem one_le_josephusFromEnd {s v : ℕ} (hsv : s < v) : 1 ≤ josephusFromEnd s v := by
  simp only [josephusFromEnd_def, hsv, ↓reduceIte]
  exact one_le_josephusElimSeq (by omega) (by omega)

/-- For all `s` and `v`, `josephusFromEnd s v ≤ v`. -/
theorem josephusFromEnd_le (s v : ℕ) : josephusFromEnd s v ≤ v := by
  by_cases hsv : s < v
  · simp only [josephusFromEnd_def, hsv, ↓reduceIte]
    exact josephusElimSeq_le v (v - s)
  · rw [josephusFromEnd_of_le (by omega)]
    exact Nat.zero_le v

/-- For `1 ≤ v`, `F_0(v)` equals the `k = 2` survivor `Nat.josephus v 2`. -/
theorem josephusFromEnd_zero {v : ℕ} (hv : 1 ≤ v) :
    josephusFromEnd 0 v = Nat.josephus v 2 := by
  have hv0 : 0 < v := hv
  simp only [josephusFromEnd_def, hv0, ↓reduceIte, Nat.sub_zero, josephusElimSeq_self hv]

/-! ### 3. Pairwise-elimination helper for `k = 2` -/

private lemma josephusRound_two_cons_cons {α : Type*} (a b : α) (rest : List α) :
    List.josephusRound 2 (a :: b :: rest) = rest ++ [a] := by
  simp [List.josephusRound_def]

private lemma length_pairList {α : Type*} (ps : List (α × α)) :
    (ps.flatMap (fun p ↦ [p.1, p.2])).length = 2 * ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil,
      Nat.zero_add] at ih ⊢
    omega

/-- Performing `ps.length` rounds of `List.josephusRound 2` on a list of adjacent pairs
`ps.flatMap (fun p ↦ [p.1, p.2]) ++ tail` eliminates every second component `p.2` and leaves
`tail ++ ps.map Prod.fst`. -/
theorem iterate_josephusRound_two_pairList_append {α : Type*} (ps : List (α × α))
    (tail : List α) :
    (List.josephusRound 2)^[ps.length] (ps.flatMap (fun p ↦ [p.1, p.2]) ++ tail) =
      tail ++ ps.map Prod.fst := by
  induction ps generalizing tail with
  | nil => simp
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    simp only [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons, List.cons_append,
      List.nil_append, josephusRound_two_cons_cons, List.append_assoc, List.map_cons]
    rw [ih (tail ++ [a]), List.append_assoc, List.singleton_append]

/-- For `r < ps.length`, the `(r + 1)`-th eliminated element from
`ps.flatMap (fun p ↦ [p.1, p.2]) ++ tail` under `k = 2` is `ps[r].2`. -/
theorem listElimAt_two_pairList_append {α : Type*} (ps : List (α × α)) (tail : List α)
    (r : ℕ) (hr : r < ps.length)
    (hrl : r < (ps.flatMap (fun p ↦ [p.1, p.2]) ++ tail).length := by
      rw [List.length_append, length_pairList]; omega) :
    listElimAt 2 (ps.flatMap (fun p ↦ [p.1, p.2]) ++ tail) r hrl = ps[r].2 := by
  induction ps generalizing tail r with
  | nil => simp at hr
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    cases r with
    | zero =>
      rw [listElimAt_zero]
      simp [List.rotate_cons_succ]
    | succ r =>
      have hsub : r < ps.length := by simpa using hr
      have hr2 : r < (ps.flatMap (fun q ↦ [q.1, q.2]) ++ (tail ++ [a])).length := by
        rw [List.length_append, length_pairList]
        omega
      calc
        listElimAt 2 (((a, b) :: ps).flatMap (fun q ↦ [q.1, q.2]) ++ tail) (r + 1) hrl =
            listElimAt 2
              (List.josephusRound 2
                (((a, b) :: ps).flatMap (fun q ↦ [q.1, q.2]) ++ tail)) r
              (by rw [List.length_josephusRound]; exact Nat.lt_sub_of_add_lt hrl) :=
          listElimAt_succ 2 _ r hrl
        _ = listElimAt 2 (ps.flatMap (fun q ↦ [q.1, q.2]) ++ (tail ++ [a])) r hr2 := by
          apply listElimAt_congr
          simp [josephusRound_two_cons_cons, List.append_assoc]
        _ = ps[r].2 := ih (tail ++ [a]) r hsub hr2
        _ = ((a, b) :: ps)[r + 1].2 := rfl

private lemma ico_one_succ_eq_map_range (n : ℕ) :
    List.Ico 1 (n + 1) = (List.range n).map (· + 1) := by
  rw [← List.Ico.zero_bot, ← List.Ico.map_add 0 n 1]
  refine List.map_congr_left ?_
  intro x _
  omega

/-- Decomposition of `List.Ico 1 (2 * m + 1)` into consecutive odd-even pairs. -/
theorem ico_one_two_mul_add_one_eq_pairList (m : ℕ) :
    List.Ico 1 (2 * m + 1) =
      ((List.range m).map (fun i ↦ (2 * i + 1, 2 * i + 2))).flatMap (fun p ↦ [p.1, p.2]) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : List.Ico 1 (2 * (m + 1) + 1) =
        List.Ico 1 (2 * m + 1) ++ List.Ico (2 * m + 1) (2 * m + 3) :=
      (List.Ico.append_consecutive (by omega) (by omega)).symm
    have hpair : List.Ico (2 * m + 1) (2 * m + 3) = [2 * m + 1, 2 * m + 2] := by
      rw [List.Ico.eq_cons (by omega), List.Ico.eq_cons (by omega), List.Ico.self_empty]
    rw [hsplit, hpair, ih, List.range_succ, List.map_append, List.map_singleton,
      List.flatMap_append, List.flatMap_singleton]

/-- After `m` rounds of `List.josephusRound 2` on `List.Ico 1 (2 * m + 1) ++ tail`, the list
becomes `tail ++ (List.range m).map (fun i ↦ 2 * i + 1)`. -/
theorem iterate_josephusRound_two_ico_even_append (m : ℕ) (tail : List ℕ) :
    (List.josephusRound 2)^[m] (List.Ico 1 (2 * m + 1) ++ tail) =
      tail ++ (List.range m).map (fun i ↦ 2 * i + 1) := by
  let ps := (List.range m).map (fun i ↦ (2 * i + 1, 2 * i + 2))
  have hlen : ps.length = m := by simp [ps]
  have heq : List.Ico 1 (2 * m + 1) ++ tail = ps.flatMap (fun p ↦ [p.1, p.2]) ++ tail := by
    rw [ico_one_two_mul_add_one_eq_pairList]
  rw [heq, ← hlen, iterate_josephusRound_two_pairList_append]
  simp [ps, Function.comp_def]

/-- After `v` rounds of `List.josephusRound 2` on `List.Ico 1 (2 * v + 1)`, the odd numbers
`(List.Ico 1 (v + 1)).map (fun x ↦ 2 * x - 1)` remain. -/
theorem iterate_josephusRound_two_ico_two_mul (v : ℕ) :
    (List.josephusRound 2)^[v] (List.Ico 1 (2 * v + 1)) =
      (List.Ico 1 (v + 1)).map (fun x ↦ 2 * x - 1) := by
  have h := iterate_josephusRound_two_ico_even_append v []
  rw [List.append_nil, List.nil_append] at h
  rw [h, ico_one_succ_eq_map_range, List.map_map]
  refine List.map_congr_left ?_
  intro i _
  dsimp only [Function.comp_apply]
  omega

/-- After `v + 1` rounds of `List.josephusRound 2` on `List.Ico 1 (2 * v + 2)`, all even numbers
and `1` have been eliminated, leaving `(List.Ico 1 (v + 1)).map (fun x ↦ 2 * x + 1)`. -/
theorem iterate_josephusRound_two_ico_two_mul_add_one (v : ℕ) :
    (List.josephusRound 2)^[v + 1] (List.Ico 1 (2 * v + 2)) =
      (List.Ico 1 (v + 1)).map (fun x ↦ 2 * x + 1) := by
  have hsplit : List.Ico 1 (2 * v + 2) = List.Ico 1 (2 * v + 1) ++ [2 * v + 1] :=
    List.Ico.succ_top (by omega)
  rw [Function.iterate_succ_apply', hsplit, iterate_josephusRound_two_ico_even_append]
  have hround :
      List.josephusRound 2 ([2 * v + 1] ++ (List.range v).map (fun i ↦ 2 * i + 1)) =
      ((List.range (v + 1)).map (fun i ↦ 2 * i + 1)).tail := by
    rw [List.singleton_append, List.josephusRound_def]
    simp only [Nat.reduceSub, List.rotate_cons_succ, List.rotate_zero]
    rw [List.range_succ, List.map_append, List.map_singleton]
  rw [hround, List.range_succ_eq_map, List.map_cons, List.tail_cons, ico_one_succ_eq_map_range,
    List.map_map]

/-! ### 4. Initial values and parity recursions for `F_s(v)` -/

/-- For `1 ≤ r` and `2 * r ≤ v`, the `r`-th eliminated element is `2 * r`. -/
theorem josephusElimSeq_of_two_mul_le {v r : ℕ} (hr1 : 1 ≤ r) (hrv : 2 * r ≤ v) :
    josephusElimSeq v r = 2 * r := by
  let ps := (List.range r).map (fun i ↦ (2 * i + 1, 2 * i + 2))
  let tail := List.Ico (2 * r + 1) (v + 1)
  have hsplit : List.Ico 1 (v + 1) = ps.flatMap (fun p ↦ [p.1, p.2]) ++ tail := by
    rw [← ico_one_two_mul_add_one_eq_pairList]
    exact (List.Ico.append_consecutive (by omega) (by omega)).symm
  have hrp : r - 1 < ps.length := by simp [ps]; omega
  have hrl : r - 1 < (ps.flatMap (fun p ↦ [p.1, p.2]) ++ tail).length := by
    rw [← hsplit, List.Ico.length]
    omega
  rw [josephusElimSeq_eq_listElimAt hr1 (by omega)]
  calc
    listElimAt 2 (List.Ico 1 (v + 1)) (r - 1) _ =
        listElimAt 2 (ps.flatMap (fun p ↦ [p.1, p.2]) ++ tail) (r - 1) hrl :=
      listElimAt_congr 2 hsplit (r - 1) _ hrl
    _ = ps[r - 1].2 := listElimAt_two_pairList_append ps tail (r - 1) hrp hrl
    _ = 2 * r := by
      simp only [ps, List.getElem_map, List.getElem_range]
      omega

/-- Explicit formula `F_s(s + k) = 2 * k` for `1 ≤ k ≤ s`. -/
theorem josephusFromEnd_add {s k : ℕ} (hk1 : 1 ≤ k) (hks : k ≤ s) :
    josephusFromEnd s (s + k) = 2 * k := by
  have hlt : s < s + k := by omega
  simp only [josephusFromEnd_def, hlt, ↓reduceIte, Nat.add_sub_cancel_left]
  exact josephusElimSeq_of_two_mul_le hk1 (by omega)

/-- Explicit formula `F_s(2 * s + 1) = 1` for every `s : ℕ`. -/
theorem josephusFromEnd_two_mul_add_one (s : ℕ) : josephusFromEnd s (2 * s + 1) = 1 := by
  have hlt : s < 2 * s + 1 := by omega
  have hsub : 2 * s + 1 - s - 1 = s + 0 := by omega
  have hsplit : List.Ico 1 (2 * s + 2) = List.Ico 1 (2 * s + 1) ++ [2 * s + 1] :=
    List.Ico.succ_top (by omega)
  rw [josephusFromEnd_eq_listElimAt hlt]
  calc
    listElimAt 2 (List.Ico 1 (2 * s + 2)) (2 * s + 1 - s - 1) _ =
        listElimAt 2 (List.Ico 1 (2 * s + 2)) (s + 0) (by rw [List.Ico.length]; omega) :=
      listElimAt_idx_congr 2 _ hsub _ _
    _ = listElimAt 2 ((List.josephusRound 2)^[s] (List.Ico 1 (2 * s + 2))) 0
          (by rw [length_iterate_josephusRound, List.Ico.length]; omega) :=
      listElimAt_add_rounds 2 (List.Ico 1 (2 * s + 2)) s 0 _
    _ = listElimAt 2 ([2 * s + 1] ++ (List.range s).map (fun i ↦ 2 * i + 1)) 0
          (by simp) := by
      apply listElimAt_congr
      rw [hsplit, iterate_josephusRound_two_ico_even_append]
    _ = 1 := by
      rw [listElimAt_zero]
      have hrot : ([2 * s + 1] ++ (List.range s).map (fun i ↦ 2 * i + 1)).rotate 1 =
          (List.range (s + 1)).map (fun i ↦ 2 * i + 1) := by
        rw [List.singleton_append, List.rotate_cons_succ, List.rotate_zero, List.range_succ,
          List.map_append, List.map_singleton]
      simp only [Nat.reduceSub, hrot, List.range_succ_eq_map, List.map_cons, List.head_cons]

/-- Even doubling recursion: for `s < v`, `F_s(2 * v) = 2 * F_s(v) - 1`. -/
theorem josephusFromEnd_two_mul {s v : ℕ} (hsv : s < v) :
    josephusFromEnd s (2 * v) = 2 * josephusFromEnd s v - 1 := by
  have hlt2 : s < 2 * v := by omega
  have hsplit : 2 * v - s - 1 = v + (v - s - 1) := by omega
  have hb : v - s - 1 < ((List.josephusRound 2)^[v] (List.Ico 1 (2 * v + 1))).length := by
    rw [length_iterate_josephusRound, List.Ico.length]
    omega
  have hm : v - s - 1 < ((List.Ico 1 (v + 1)).map (fun x ↦ 2 * x - 1)).length := by
    rw [List.length_map, List.Ico.length]
    omega
  rw [josephusFromEnd_eq_listElimAt hlt2, josephusFromEnd_eq_listElimAt hsv]
  calc
    listElimAt 2 (List.Ico 1 (2 * v + 1)) (2 * v - s - 1) _ =
        listElimAt 2 (List.Ico 1 (2 * v + 1)) (v + (v - s - 1))
          (by rw [List.Ico.length]; omega) :=
      listElimAt_idx_congr 2 _ hsplit _ _
    _ = listElimAt 2 ((List.josephusRound 2)^[v] (List.Ico 1 (2 * v + 1))) (v - s - 1) hb :=
      listElimAt_add_rounds 2 _ v (v - s - 1) _
    _ = listElimAt 2 ((List.Ico 1 (v + 1)).map (fun x ↦ 2 * x - 1)) (v - s - 1) hm :=
      listElimAt_congr 2 (iterate_josephusRound_two_ico_two_mul v) (v - s - 1) hb hm
    _ = 2 * listElimAt 2 (List.Ico 1 (v + 1)) (v - s - 1) _ - 1 :=
      listElimAt_map (fun x ↦ 2 * x - 1) 2 (List.Ico 1 (v + 1)) (v - s - 1) _ hm

/-- Odd doubling recursion: for `s < v`, `F_s(2 * v + 1) = 2 * F_s(v) + 1`. -/
theorem josephusFromEnd_two_mul_add_one_step {s v : ℕ} (hsv : s < v) :
    josephusFromEnd s (2 * v + 1) = 2 * josephusFromEnd s v + 1 := by
  have hlt2 : s < 2 * v + 1 := by omega
  have hsplit : 2 * v + 1 - s - 1 = (v + 1) + (v - s - 1) := by omega
  have hb : v - s - 1 < ((List.josephusRound 2)^[v + 1] (List.Ico 1 (2 * v + 2))).length := by
    rw [length_iterate_josephusRound, List.Ico.length]
    omega
  have hm : v - s - 1 < ((List.Ico 1 (v + 1)).map (fun x ↦ 2 * x + 1)).length := by
    rw [List.length_map, List.Ico.length]
    omega
  rw [josephusFromEnd_eq_listElimAt hlt2, josephusFromEnd_eq_listElimAt hsv]
  calc
    listElimAt 2 (List.Ico 1 (2 * v + 2)) (2 * v + 1 - s - 1) _ =
        listElimAt 2 (List.Ico 1 (2 * v + 2)) ((v + 1) + (v - s - 1))
          (by rw [List.Ico.length]; omega) :=
      listElimAt_idx_congr 2 _ hsplit _ _
    _ = listElimAt 2 ((List.josephusRound 2)^[v + 1] (List.Ico 1 (2 * v + 2)))
          (v - s - 1) hb :=
      listElimAt_add_rounds 2 _ (v + 1) (v - s - 1) _
    _ = listElimAt 2 ((List.Ico 1 (v + 1)).map (fun x ↦ 2 * x + 1)) (v - s - 1) hm :=
      listElimAt_congr 2 (iterate_josephusRound_two_ico_two_mul_add_one v) (v - s - 1) hb hm
    _ = 2 * listElimAt 2 (List.Ico 1 (v + 1)) (v - s - 1) _ + 1 :=
      listElimAt_map (fun x ↦ 2 * x + 1) 2 (List.Ico 1 (v + 1)) (v - s - 1) _ hm

/-- Even doubling recursion for `F_0`: for `1 ≤ v`, `F_0(2 * v) = 2 * F_0(v) - 1`. -/
theorem josephusFromEnd_zero_two_mul {v : ℕ} (hv : 1 ≤ v) :
    josephusFromEnd 0 (2 * v) = 2 * josephusFromEnd 0 v - 1 :=
  josephusFromEnd_two_mul hv

/-- Odd doubling recursion for `F_0`: for `1 ≤ v`, `F_0(2 * v + 1) = 2 * F_0(v) + 1`. -/
theorem josephusFromEnd_zero_two_mul_add_one {v : ℕ} (hv : 1 ≤ v) :
    josephusFromEnd 0 (2 * v + 1) = 2 * josephusFromEnd 0 v + 1 :=
  josephusFromEnd_two_mul_add_one_step hv

/-! ### 5. Closed form for `F_s` and relation to `gBlock` -/

/-- Closed form for `F_s`: if `m ≤ (2 * s + 1) * 2 ^ n - 1`, then
`F_s((2 * s + 1) * 2 ^ n + m) = 2 * m + 1`. -/
theorem josephusFromEnd_two_pow_add {s n m : ℕ} (hm : m ≤ (2 * s + 1) * 2 ^ n - 1) :
    josephusFromEnd s ((2 * s + 1) * 2 ^ n + m) = 2 * m + 1 := by
  induction n generalizing m with
  | zero =>
    simp only [pow_zero, mul_one] at hm ⊢
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [Nat.add_zero, Nat.mul_zero, Nat.zero_add]
      exact josephusFromEnd_two_mul_add_one s
    · rcases Nat.mod_two_eq_zero_or_one m with hmod | hmod
      · have hk1 : 1 ≤ m / 2 := by omega
        have hks : m / 2 ≤ s := by omega
        have heq : 2 * s + 1 + m = 2 * (s + m / 2) + 1 := by omega
        rw [heq, josephusFromEnd_two_mul_add_one_step (by omega),
          josephusFromEnd_add hk1 hks]
        omega
      · have hk1 : 1 ≤ m / 2 + 1 := by omega
        have hks : m / 2 + 1 ≤ s := by omega
        have heq : 2 * s + 1 + m = 2 * (s + (m / 2 + 1)) := by omega
        rw [heq, josephusFromEnd_two_mul (by omega), josephusFromEnd_add hk1 hks]
        omega
  | succ n ih =>
    have hpow : 1 ≤ (2 * s + 1) * 2 ^ n :=
      Nat.mul_pos (by omega) (Nat.two_pow_pos n)
    have h2s : 2 * s + 1 ≤ (2 * s + 1) * 2 ^ n :=
      Nat.le_mul_of_pos_right _ (Nat.two_pow_pos n)
    have hp : (2 * s + 1) * 2 ^ (n + 1) = 2 * ((2 * s + 1) * 2 ^ n) := by
      rw [Nat.pow_succ]
      ring
    have hdiv : m / 2 ≤ (2 * s + 1) * 2 ^ n - 1 := by
      rw [hp] at hm
      omega
    have hlt : s < (2 * s + 1) * 2 ^ n + m / 2 := by omega
    rcases Nat.mod_two_eq_zero_or_one m with hmod | hmod
    · have heq : (2 * s + 1) * 2 ^ (n + 1) + m = 2 * ((2 * s + 1) * 2 ^ n + m / 2) := by
        rw [hp]
        omega
      rw [heq, josephusFromEnd_two_mul hlt, ih hdiv]
      omega
    · have heq : (2 * s + 1) * 2 ^ (n + 1) + m = 2 * ((2 * s + 1) * 2 ^ n + m / 2) + 1 := by
        rw [hp]
        omega
      rw [heq, josephusFromEnd_two_mul_add_one_step hlt, ih hdiv]
      omega

/-- Every position `p ∈ gBlock s n` satisfies `F_s(p.1 + 1) = 2 * p.2 + 1`. -/
theorem josephusFromEnd_eq_of_mem_gBlock {s n : ℕ} {p : ℕ × ℕ} (hp : p ∈ gBlock s n) :
    josephusFromEnd s (p.1 + 1) = 2 * p.2 + 1 := by
  rw [mem_gBlock_iff] at hp
  rcases hp with ⟨hm, hp1⟩
  have hpow : 1 ≤ (2 * s + 1) * 2 ^ n := Nat.mul_pos (by omega) (Nat.two_pow_pos n)
  have heq : p.1 + 1 = (2 * s + 1) * 2 ^ n + p.2 := by omega
  rw [heq]
  exact josephusFromEnd_two_pow_add hm

private lemma exists_two_pow_le_lt {N : ℕ} (hN : 1 ≤ N) :
    ∃ n : ℕ, 2 ^ n ≤ N ∧ N < 2 ^ (n + 1) := by
  by_cases hlt : N < 2
  · exact ⟨0, by simpa using hN, by simpa using hlt⟩
  · have hhalf_ge : 1 ≤ N / 2 := by omega
    have hhalf_lt : N / 2 < N := Nat.div_lt_self (by omega) (by decide)
    obtain ⟨n, hlo, hhi⟩ := exists_two_pow_le_lt hhalf_ge
    refine ⟨n + 1, ?_, ?_⟩
    · rw [Nat.pow_succ]
      omega
    · rw [Nat.pow_succ]
      omega
termination_by N

/-- Combined Grundy and Josephus characterization on `gBlock s n`: every position
`p ∈ gBlock s n` has Grundy value `s` and satisfies `F_s(p.1 + 1) = 2 * p.2 + 1`. -/
theorem mem_gBlock_grundyValue_and_josephusFromEnd {s n : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ gBlock s n) :
    grundyValue p = s ∧ josephusFromEnd s (p.1 + 1) = 2 * p.2 + 1 :=
  ⟨(mem_gSet_iff_grundyValue_eq s p).mp (mem_gSet_of_mem_gBlock hp),
    josephusFromEnd_eq_of_mem_gBlock hp⟩

/-- Complete P-position characterization via the classical `k = 2` Josephus survivor: a position
`p = (x, y)` is a P-position in `josephusNimDigraph` if and only if
`Nat.josephus (p.1 + 1) 2 = 2 * p.2 + 1`. -/
theorem isPPosition_iff_josephus_eq (p : ℕ × ℕ) :
    josephusNimDigraph.IsPPosition josephusNimDigraph_wellFounded_flip p ↔
      Nat.josephus (p.1 + 1) 2 = 2 * p.2 + 1 := by
  constructor
  · intro hp
    obtain ⟨n, hn⟩ := (isPPosition_iff_exists_gBlock_zero p).mp hp
    rw [← josephusFromEnd_zero (by omega : 1 ≤ p.1 + 1)]
    exact josephusFromEnd_eq_of_mem_gBlock hn
  · intro hj
    obtain ⟨n, hlo, hhi⟩ := exists_two_pow_le_lt (by omega : 1 ≤ p.1 + 1)
    let m : ℕ := p.1 + 1 - 2 ^ n
    have hm_lt : m < 2 ^ n := by
      rw [Nat.pow_succ] at hhi
      omega
    have hadd : 2 ^ n + m = p.1 + 1 := by omega
    have hj_eq := Nat.josephus_two_pow_add hm_lt
    rw [hadd, hj] at hj_eq
    have hp2 : p.2 = m := by omega
    have hpow_pos : 1 ≤ 2 ^ n := Nat.two_pow_pos n
    refine (isPPosition_iff_exists_gBlock_zero p).mpr ⟨n, mem_gBlock_iff.mpr ?_⟩
    simp only [Nat.mul_zero, Nat.zero_add, Nat.one_mul]
    exact ⟨by omega, by omega⟩

end Papers.arxiv_2312_02477
