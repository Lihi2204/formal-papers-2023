module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Kitaev, Philip B. Zhang,
   "Non-overlapping descents and ascents in stack-sortable permutations", arXiv:2310.17236,
   https://arxiv.org/abs/2310.17236. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Permutation.PatienceSorting.Records
public import PaperLib.Combinatorics.PermutationPattern.StackSort
public import PaperLib.Combinatorics.PermutationPattern.TopStatistics

/-!
# Permutation Statistics, Non-Overlapping Descents/Ascents, and Equidistribution

This module defines the stack-sortable permutation sets $SS_n = S_n(231)$ on canonical
`Equiv.Perm (Fin n)` carriers together with the word and permutation statistics studied in
Sections 1 and 2 of Kitaev and Zhang (`arXiv:2310.17236v1`), bridged directly to canonical
`PaperLib` permutation statistics (`Equiv.Perm.ascentCount`, `Equiv.Perm.descentCount`) and
canonical `Finset (Fin n)` record sets (`permLeftToRightMinima`, `permLeftToRightMaxima`):

- `ssPerm n`: the finite set of $231$-avoiding (equivalently, $1$-stack-sortable) permutations of
  `Fin n`.
- `wordAsc`, `wordDes`: adjacent ascent and descent counts on `List α`, bridged on `ω.toWord` to
  `ω.ascentCount` (`wordAsc_toWord`) and `ω.descentCount` (`wordDes_toWord`).
- `wordLdr`, `wordRar`, `permLdr`, `permRar`: lengths of the leftmost decreasing run (`ldr`) and
  rightmost ascending run (`rar`), with explicit maximal-run characterizations (`permLdr_spec`,
  `permRar_spec`).
- `wordLmin`, `wordRmin`, `wordRmax`, `permRmin`, `permRmax`, `permLeftToRightMaxima`:
  left-to-right and right-to-left record counts, with explicit index-filter formulas
  (`wordLmin_eq_card_filter`, `permRmin_eq_card_filter`, `permRmax_eq_card_filter`) and bridges
  to `(permLeftToRightMinima ω).card` (`wordLmin_toWord`),
  `(permLeftToRightMinima (ω * Fin.revPerm)).card`,
  and `(permLeftToRightMaxima (ω * Fin.revPerm)).card`.
- `wordMnd`, `wordMna`, `permMnd`, `permMna`: maximum numbers of pairwise non-overlapping
  adjacent descents (`MND`) and ascents (`MNA`), together with their linear-time greedy
  characterization and max-insertion parity recurrences.
- `redWord`: rank reduction of a word of distinct elements to `List (Fin w.length)`.
- `Equidistributed`: equidistribution of $k$-tuples of statistics over a finite set, characterized
  both via fiber cardinalities (`equidistributed_iff_card_filter_eq`) and via multivariate
  generating polynomials (`Equidistributed.sum_prod_pow_eq`).

## Main declarations

- `Papers.«arxiv-2310.17236».ssPerm`, `Papers.«arxiv-2310.17236».mem_ssPerm_iff_isStackSortable`:
  $231$-avoiding and $1$-stack-sortable permutations.
- `Papers.«arxiv-2310.17236».wordAsc`, `Papers.«arxiv-2310.17236».wordDes`,
  `Papers.«arxiv-2310.17236».wordLdr`, `Papers.«arxiv-2310.17236».wordRar`,
  `Papers.«arxiv-2310.17236».wordLmin`, `Papers.«arxiv-2310.17236».wordRmin`,
  `Papers.«arxiv-2310.17236».wordRmax`, `Papers.«arxiv-2310.17236».wordMnd`,
  `Papers.«arxiv-2310.17236».wordMna`, `Papers.«arxiv-2310.17236».permLdr`,
  `Papers.«arxiv-2310.17236».permRar`, `Papers.«arxiv-2310.17236».permRmin`,
  `Papers.«arxiv-2310.17236».permRmax`, `Papers.«arxiv-2310.17236».permMnd`,
  `Papers.«arxiv-2310.17236».permMna`.
- `Papers.«arxiv-2310.17236».wordAsc_toWord`, `Papers.«arxiv-2310.17236».wordDes_toWord`,
  `Papers.«arxiv-2310.17236».wordLmin_toWord`, `Papers.«arxiv-2310.17236».permLdr_spec`,
  `Papers.«arxiv-2310.17236».permRar_spec`, `Papers.«arxiv-2310.17236».permRmin_eq_card_filter`,
  `Papers.«arxiv-2310.17236».permRmax_eq_card_filter`: canonical `PaperLib` bridges and Table 1
  characterizations.
- `Papers.«arxiv-2310.17236».wordMnd_cons_max`, `Papers.«arxiv-2310.17236».wordMna_append_max`:
  parity recurrences for prepending/appending a new maximum element.
- `Papers.«arxiv-2310.17236».redWord`, `Papers.«arxiv-2310.17236».Equidistributed`,
  `Papers.«arxiv-2310.17236».equidistributed_iff_card_filter_eq`,
  `Papers.«arxiv-2310.17236».Equidistributed.ofBijection`, and concrete numerical checks.

## Source correspondence

- `main.tex` (`\label{intro-sec}`, `\label{tab-statistics}`):
  definitions of $SS_n = S_n(231)$, `asc`, `des`, `MND`, `MNA`, `lmin`, `rmin`, `ldr`, `rar`,
  `rmax`, `red`, equidistribution, and concrete examples in Sections 1–2 and Figures 1–2.
-/

public section

namespace Papers.arxiv_2310_17236

open Equiv Finset

section StackSortableSet

/-- The finite set $SS_n = S_n(231)$ of $231$-avoiding permutations of `Fin n`. -/
def ssPerm (n : ℕ) : Finset (Perm (Fin n)) :=
  Finset.univ.filter fun ω ↦ ω.AvoidsPattern PatternPerm.perm231

/-- Definitional characterization of `ssPerm`. -/
theorem ssPerm_def (n : ℕ) :
    ssPerm n = Finset.univ.filter fun ω ↦ ω.AvoidsPattern PatternPerm.perm231 := by
  unfold ssPerm; rfl

/-- Membership in `ssPerm n` is equivalent to avoiding `231`. -/
@[simp] theorem mem_ssPerm_iff {n : ℕ} {ω : Perm (Fin n)} :
    ω ∈ ssPerm n ↔ ω.AvoidsPattern PatternPerm.perm231 := by
  simp [ssPerm_def]

/-- By Knuth's characterization, `ω ∈ ssPerm n` holds iff `ω` is $1$-stack-sortable. -/
theorem mem_ssPerm_iff_isStackSortable {n : ℕ} {ω : Perm (Fin n)} :
    ω ∈ ssPerm n ↔ ω.IsStackSortable 1 := by
  rw [mem_ssPerm_iff, Equiv.Perm.isStackSortable_one_iff_avoidsPattern_perm231]

end StackSortableSet

section WordStatistics

private theorem two_step_rec {α : Type*} {P : List α → Prop} (h0 : P []) (h1 : ∀ a, P [a])
    (h2 : ∀ a b xs, P xs → P (b :: xs) → P (a :: b :: xs)) : ∀ w : List α, P w := by
  have hpair : ∀ w : List α, P w ∧ (∀ y, P (y :: w)) := by
    intro w
    induction w with
    | nil => exact ⟨h0, h1⟩
    | cons b xs ih => exact ⟨ih.2 b, fun a ↦ h2 a b xs ih.1 (ih.2 b)⟩
  exact fun w ↦ (hpair w).1

private theorem exists_append_singleton {α : Type*} {l : List α} (hl : l ≠ []) :
    ∃ u x, l = u ++ [x] := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a xs ih =>
    cases xs with
    | nil => exact ⟨[], a, rfl⟩
    | cons b ys =>
      rcases ih (by simp) with ⟨u, x, h⟩
      exact ⟨a :: u, x, by simp [h]⟩

variable {α : Type*} [LinearOrder α]

/-- Number of adjacent ascents $i$ with $w_i < w_{i+1}$ in a word `w`. -/
def wordAsc : List α → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: xs => (if a < b then 1 else 0) + wordAsc (b :: xs)

@[simp] theorem wordAsc_nil : wordAsc ([] : List α) = 0 := by unfold wordAsc; rfl
@[simp] theorem wordAsc_singleton (a : α) : wordAsc [a] = 0 := by unfold wordAsc; rfl
@[simp] theorem wordAsc_cons_cons (a b : α) (xs : List α) :
    wordAsc (a :: b :: xs) = (if a < b then 1 else 0) + wordAsc (b :: xs) := by
  simp [wordAsc]

/-- Number of adjacent descents $i$ with $w_i > w_{i+1}$ in a word `w`. -/
def wordDes : List α → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: xs => (if b < a then 1 else 0) + wordDes (b :: xs)

@[simp] theorem wordDes_nil : wordDes ([] : List α) = 0 := by unfold wordDes; rfl
@[simp] theorem wordDes_singleton (a : α) : wordDes [a] = 0 := by unfold wordDes; rfl
@[simp] theorem wordDes_cons_cons (a b : α) (xs : List α) :
    wordDes (a :: b :: xs) = (if b < a then 1 else 0) + wordDes (b :: xs) := by
  simp [wordDes]

/-- Order-duality relates `wordAsc` and `wordDes`. -/
theorem wordAsc_map_toDual (w : List α) : wordAsc (w.map OrderDual.toDual) = wordDes w := by
  induction w using two_step_rec with
  | h0 => simp
  | h1 _ => simp
  | h2 a b xs _ ih =>
    simp only [List.map_cons, wordAsc_cons_cons, OrderDual.toDual_lt_toDual, wordDes_cons_cons]
      at ih ⊢
    exact congrArg _ ih

/-- Order-duality relates `wordDes` and `wordAsc`. -/
theorem wordDes_map_toDual (w : List α) : wordDes (w.map OrderDual.toDual) = wordAsc w := by
  induction w using two_step_rec with
  | h0 => simp
  | h1 _ => simp
  | h2 a b xs _ ih =>
    simp only [List.map_cons, wordDes_cons_cons, OrderDual.toDual_lt_toDual, wordAsc_cons_cons]
      at ih ⊢
    exact congrArg _ ih

private theorem wordAsc_append_cons (u : List α) (x y : α) (v : List α) :
    wordAsc (u ++ x :: y :: v) =
      wordAsc (u ++ [x]) + (if x < y then 1 else 0) + wordAsc (y :: v) := by
  induction u with
  | nil => simp
  | cons a u ih =>
    cases u with
    | nil => simp [Nat.add_assoc]
    | cons b u' =>
      simp only [List.cons_append, wordAsc_cons_cons] at ih ⊢
      rw [ih]; omega

/-- Concatenation formula for `wordAsc` across a split `u ++ v` with nonempty parts. -/
theorem wordAsc_append_of_ne_nil {u v : List α} (hu : u ≠ []) (hv : v ≠ []) :
    wordAsc (u ++ v) =
      wordAsc u + (if u.getLast hu < v.head hv then 1 else 0) + wordAsc v := by
  obtain ⟨u', x, rfl⟩ := exists_append_singleton hu
  obtain ⟨y, v', rfl⟩ := List.exists_cons_of_ne_nil hv
  simpa using wordAsc_append_cons u' x y v'

private theorem wordDes_append_cons (u : List α) (x y : α) (v : List α) :
    wordDes (u ++ x :: y :: v) =
      wordDes (u ++ [x]) + (if y < x then 1 else 0) + wordDes (y :: v) := by
  induction u with
  | nil => simp
  | cons a u ih =>
    cases u with
    | nil => simp [Nat.add_assoc]
    | cons b u' =>
      simp only [List.cons_append, wordDes_cons_cons] at ih ⊢
      rw [ih]; omega

/-- Concatenation formula for `wordDes` across a split `u ++ v` with nonempty parts. -/
theorem wordDes_append_of_ne_nil {u v : List α} (hu : u ≠ []) (hv : v ≠ []) :
    wordDes (u ++ v) =
      wordDes u + (if v.head hv < u.getLast hu then 1 else 0) + wordDes v := by
  obtain ⟨u', x, rfl⟩ := exists_append_singleton hu
  obtain ⟨y, v', rfl⟩ := List.exists_cons_of_ne_nil hv
  simpa using wordDes_append_cons u' x y v'

/-- Reversing a word swaps `wordAsc` and `wordDes`. -/
theorem wordAsc_reverse (w : List α) : wordAsc w.reverse = wordDes w := by
  induction w using two_step_rec with
  | h0 => simp
  | h1 _ => simp
  | h2 a b xs _ ih =>
    have hne : (b :: xs).reverse ≠ [] := by simp
    rw [List.reverse_cons, wordAsc_append_of_ne_nil hne (by simp), ih,
      wordAsc_singleton, Nat.add_zero, List.getLast_reverse, List.head_cons,
      List.head_singleton, wordDes_cons_cons, Nat.add_comm]

/-- Reversing a word swaps `wordDes` and `wordAsc`. -/
theorem wordDes_reverse (w : List α) : wordDes w.reverse = wordAsc w := by
  simpa using (wordAsc_reverse w.reverse).symm

/-- Length `ldr(w)` of the leftmost decreasing run of a word `w` (`0` if `w = []`). -/
def wordLdr : List α → ℕ
  | [] => 0
  | [_] => 1
  | a :: b :: xs => if b < a then 1 + wordLdr (b :: xs) else 1

@[simp] theorem wordLdr_nil : wordLdr ([] : List α) = 0 := by unfold wordLdr; rfl
@[simp] theorem wordLdr_singleton (a : α) : wordLdr [a] = 1 := by unfold wordLdr; rfl
@[simp] theorem wordLdr_cons_cons (a b : α) (xs : List α) :
    wordLdr (a :: b :: xs) = if b < a then 1 + wordLdr (b :: xs) else 1 := by
  simp [wordLdr]

/-- Every nonempty word has `1 ≤ wordLdr w`. -/
theorem one_le_wordLdr {w : List α} (hw : w ≠ []) : 1 ≤ wordLdr w := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a xs =>
    cases xs with
    | nil => simp
    | cons b ys =>
      rw [wordLdr_cons_cons]; split_ifs <;> omega

/-- Prepending a strict upper bound `m` to a word `w` gives `wordLdr (m :: w) = 1 + wordLdr w`. -/
theorem wordLdr_cons_max {m : α} {w : List α} (hm : ∀ x ∈ w, x < m) :
    wordLdr (m :: w) = 1 + wordLdr w := by
  cases w with
  | nil => simp
  | cons b xs =>
    have hb : b < m := hm b List.mem_cons_self
    simp [wordLdr_cons_cons, hb]

/-- Appending an element after a strict maximum does not change `wordLdr`. -/
theorem wordLdr_append_of_le {u v : List α} (hu : u ≠ []) (hv : v ≠ [])
    (hmax : u.getLast hu ≤ v.head hv) : wordLdr (u ++ v) = wordLdr u := by
  induction u with
  | nil => exact absurd rfl hu
  | cons a u ih =>
    cases u with
    | nil =>
      obtain ⟨y, v', rfl⟩ := List.exists_cons_of_ne_nil hv
      simp only [List.getLast_singleton, List.head_cons] at hmax
      simp [wordLdr_cons_cons, not_lt.mpr hmax]
    | cons b u' =>
      have hne : b :: u' ≠ [] := List.cons_ne_nil b u'
      have hlast : (b :: u').getLast hne ≤ v.head hv := by
        simpa [List.getLast_cons hne] using hmax
      have happ : (a :: b :: u') ++ v = a :: b :: (u' ++ v) := rfl
      have hcons : b :: u' ++ v = b :: (u' ++ v) := rfl
      rw [happ, wordLdr_cons_cons, wordLdr_cons_cons, ← hcons, ih hne hlast]

/-- Length `rar(w)` of the rightmost ascending run of `w`, equal to `wordLdr w.reverse`. -/
def wordRar (w : List α) : ℕ :=
  wordLdr w.reverse

/-- Definitional characterization of `wordRar`. -/
theorem wordRar_def (w : List α) : wordRar w = wordLdr w.reverse := by
  unfold wordRar; rfl

@[simp] theorem wordRar_nil : wordRar ([] : List α) = 0 := by simp [wordRar_def]
@[simp] theorem wordRar_singleton (a : α) : wordRar [a] = 1 := by simp [wordRar_def]

/-- Reversal swaps `wordRar` and `wordLdr`. -/
theorem wordRar_reverse (w : List α) : wordRar w.reverse = wordLdr w := by
  simp [wordRar_def]

/-- Reversal swaps `wordLdr` and `wordRar`. -/
theorem wordLdr_reverse (w : List α) : wordLdr w.reverse = wordRar w := by
  rw [wordRar_def]

/-- Appending a strict upper bound `m` on the right gives `wordRar (w ++ [m]) = 1 + wordRar w`. -/
theorem wordRar_append_max {m : α} {w : List α} (hm : ∀ x ∈ w, x < m) :
    wordRar (w ++ [m]) = 1 + wordRar w := by
  rw [wordRar_def, List.reverse_append, List.reverse_singleton, List.singleton_append]
  exact wordLdr_cons_max fun x hx ↦ hm x (List.mem_reverse.mp hx)

/-- Prepending a strict upper bound `m` on the left of a nonempty word preserves `wordRar`. -/
theorem wordRar_cons_max {m : α} {w : List α} (hw : w ≠ []) (hm : ∀ x ∈ w, x < m) :
    wordRar (m :: w) = wordRar w := by
  rw [wordRar_def, wordRar_def, List.reverse_cons]
  have hrev : w.reverse ≠ [] := by simp [hw]
  refine wordLdr_append_of_le hrev (by simp) ?_
  have hlast : w.reverse.getLast hrev ∈ w :=
    List.mem_reverse.mp (List.getLast_mem hrev)
  rw [List.head_singleton]
  exact (hm _ hlast).le

private def wordLminAux : Option α → List α → ℕ
  | _, [] => 0
  | none, x :: xs => 1 + wordLminAux (some x) xs
  | some m, x :: xs =>
    if x < m then 1 + wordLminAux (some x) xs else wordLminAux (some m) xs

/-- Number `lmin(w)` of left-to-right minima of a word `w`. -/
def wordLmin (w : List α) : ℕ :=
  wordLminAux none w

@[simp] theorem wordLmin_nil : wordLmin ([] : List α) = 0 := by unfold wordLmin wordLminAux; rfl
@[simp] theorem wordLmin_singleton (a : α) : wordLmin [a] = 1 := by
  unfold wordLmin wordLminAux; rfl

private theorem wordLminAux_some_of_forall_gt {m : α} {w : List α} (hm : ∀ x ∈ w, m < x) :
    wordLminAux (some m) w = 0 := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    have hx : m < x := hm x List.mem_cons_self
    simp [wordLminAux, not_lt.mpr hx.le, ih fun y hy ↦ hm y (List.mem_cons_of_mem x hy)]

/-- Prepending a strict global minimum `m` gives `wordLmin (m :: w) = 1`. -/
theorem wordLmin_cons_min {m : α} {w : List α} (hm : ∀ x ∈ w, m < x) :
    wordLmin (m :: w) = 1 := by
  simp [wordLmin, wordLminAux, wordLminAux_some_of_forall_gt hm]

/-- Appending a strict global minimum `m` at the end increments `wordLmin` by `1`. -/
theorem wordLmin_append_min {u : List α} {m : α} (hm : ∀ x ∈ u, m < x) :
    wordLmin (u ++ [m]) = wordLmin u + 1 := by
  cases u with
  | nil => simp
  | cons a u =>
    have haux : ∀ (cur : α) (l : List α), m < cur → (∀ x ∈ l, m < x) →
        wordLminAux (some cur) (l ++ [m]) = wordLminAux (some cur) l + 1 := by
      intro cur l
      induction l generalizing cur with
      | nil =>
        intro hcur _
        simp [wordLminAux, hcur]
      | cons x xs ih =>
        intro hcur hl
        simp only [List.cons_append, wordLminAux]
        split_ifs with hxcur
        · rw [ih x (hl x List.mem_cons_self) fun y hy ↦ hl y (List.mem_cons_of_mem x hy)]
          omega
        · rw [ih cur hcur fun y hy ↦ hl y (List.mem_cons_of_mem x hy)]
    simp only [List.cons_append, wordLmin, wordLminAux]
    rw [haux a u (hm a List.mem_cons_self) fun y hy ↦ hm y (List.mem_cons_of_mem a hy)]
    omega

/-- Appending elements all strictly larger than every element of a nonempty prefix `u` preserves
`wordLmin`. -/
theorem wordLmin_append_gt {u v : List α} (hu : u ≠ [])
    (hgt : ∀ x ∈ u, ∀ y ∈ v, x < y) : wordLmin (u ++ v) = wordLmin u := by
  cases u with
  | nil => exact absurd rfl hu
  | cons a u =>
    have haux : ∀ (m : α) (l : List α), (∀ x ∈ l, ∀ y ∈ v, x < y) →
        (∀ y ∈ v, m < y) → wordLminAux (some m) (l ++ v) = wordLminAux (some m) l := by
      intro m l
      induction l generalizing m with
      | nil =>
        intro _ hm
        simp [wordLminAux, wordLminAux_some_of_forall_gt hm]
      | cons x xs ih =>
        intro hl hm
        simp only [List.cons_append, wordLminAux]
        split_ifs with hxm
        · rw [ih x (fun z hz y hy ↦ hl z (List.mem_cons_of_mem x hz) y hy)
            (fun y hy ↦ hl x List.mem_cons_self y hy)]
        · rw [ih m (fun z hz y hy ↦ hl z (List.mem_cons_of_mem x hz) y hy) hm]
    simp only [List.cons_append, wordLmin, wordLminAux]
    congr 1
    exact haux a u (fun z hz y hy ↦ hgt z (List.mem_cons_of_mem a hz) y hy)
      (fun y hy ↦ hgt a List.mem_cons_self y hy)

/-- Number `rmin(w)` of right-to-left minima of `w`. -/
def wordRmin (w : List α) : ℕ :=
  wordLmin w.reverse

/-- Definitional characterization of `wordRmin`. -/
theorem wordRmin_def (w : List α) : wordRmin w = wordLmin w.reverse := by unfold wordRmin; rfl

@[simp] theorem wordRmin_nil : wordRmin ([] : List α) = 0 := by simp [wordRmin_def]
@[simp] theorem wordRmin_singleton (a : α) : wordRmin [a] = 1 := by simp [wordRmin_def]

/-- Number `rmax(w)` of right-to-left maxima of `w`. -/
def wordRmax (w : List α) : ℕ :=
  wordLmin (w.reverse.map OrderDual.toDual)

/-- Definitional characterization of `wordRmax`. -/
theorem wordRmax_def (w : List α) : wordRmax w = wordLmin (w.reverse.map OrderDual.toDual) := by
  unfold wordRmax; rfl

@[simp] theorem wordRmax_nil : wordRmax ([] : List α) = 0 := by simp [wordRmax_def]
@[simp] theorem wordRmax_singleton (a : α) : wordRmax [a] = 1 := by simp [wordRmax_def]

/-- Appending a strict global maximum `m` on the right gives `wordRmax (w ++ [m]) = 1`. -/
theorem wordRmax_append_max {m : α} {w : List α} (hm : ∀ x ∈ w, x < m) :
    wordRmax (w ++ [m]) = 1 := by
  rw [wordRmax_def, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.map_cons]
  exact wordLmin_cons_min fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    exact OrderDual.toDual_lt_toDual.mpr (hm y (List.mem_reverse.mp hy))

/-- Prepending a strict global maximum `m` on the left increments `wordRmax` by `1`. -/
theorem wordRmax_cons_max {m : α} {w : List α} (hm : ∀ x ∈ w, x < m) :
    wordRmax (m :: w) = 1 + wordRmax w := by
  rw [wordRmax_def, List.reverse_cons, List.map_append, List.map_singleton, wordLmin_append_min,
    Nat.add_comm]
  · rfl
  · intro x hx
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    exact OrderDual.toDual_lt_toDual.mpr (hm y (List.mem_reverse.mp hy))

/-- Predicate asserting that `S : Finset ℕ` is a set of pairwise non-overlapping adjacent
descent indices in `w`: every `i ∈ S` satisfies `w[i + 1] < w[i]` and distinct indices in `S`
differ by at least `2`. -/
def IsNonOverlappingDescentSet (w : List α) (S : Finset ℕ) : Prop :=
  (∀ i ∈ S, ∃ h : i + 1 < w.length, w[i + 1] < w[i]) ∧
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2 ≤ Int.natAbs ((i : ℤ) - j))

instance instDecidableIsNonOverlappingDescentSet (w : List α) (S : Finset ℕ) :
    Decidable (IsNonOverlappingDescentSet w S) :=
  inferInstanceAs (Decidable ((∀ i ∈ S, ∃ h : i + 1 < w.length, w[i + 1] < w[i]) ∧
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2 ≤ Int.natAbs ((i : ℤ) - j))))

/-- Maximum number `MND(w)` of pairwise non-overlapping adjacent descents in `w`. -/
def wordMnd (w : List α) : ℕ :=
  ((Finset.range w.length).powerset.filter fun S ↦ IsNonOverlappingDescentSet w S).sup Finset.card

/-- Definitional characterization of `wordMnd`. -/
theorem wordMnd_def (w : List α) :
    wordMnd w =
      ((Finset.range w.length).powerset.filter fun S ↦ IsNonOverlappingDescentSet w S).sup
        Finset.card := by
  unfold wordMnd; rfl

private def wordMndGreedy : List α → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: xs => if b < a then 1 + wordMndGreedy xs else wordMndGreedy (b :: xs)

private lemma natAbs_sub_ge_two_of_sub_two {i₁ i₂ : ℕ} (h1 : 2 ≤ i₁) (h2 : 2 ≤ i₂)
    (h : 2 ≤ Int.natAbs ((i₁ : ℤ) - i₂)) :
    2 ≤ Int.natAbs (((i₁ - 2 : ℕ) : ℤ) - ((i₂ - 2 : ℕ) : ℤ)) := by
  omega

private lemma natAbs_sub_ge_two_of_sub_one {i₁ i₂ : ℕ} (h1 : 1 ≤ i₁) (h2 : 1 ≤ i₂)
    (h : 2 ≤ Int.natAbs ((i₁ : ℤ) - i₂)) :
    2 ≤ Int.natAbs (((i₁ - 1 : ℕ) : ℤ) - ((i₂ - 1 : ℕ) : ℤ)) := by
  omega

private lemma natAbs_add_two_ge_two (k : ℕ) : 2 ≤ Int.natAbs ((0 : ℤ) - ((k + 2 : ℕ) : ℤ)) := by
  omega

private lemma natAbs_add_two_ge_two' (k : ℕ) : 2 ≤ Int.natAbs (((k + 2 : ℕ) : ℤ) - (0 : ℤ)) := by
  omega

private lemma natAbs_add_ge_two {k₁ k₂ c : ℕ} (h : 2 ≤ Int.natAbs ((k₁ : ℤ) - k₂)) :
    2 ≤ Int.natAbs (((k₁ + c : ℕ) : ℤ) - ((k₂ + c : ℕ) : ℤ)) := by
  omega

private theorem wordMndGreedy_le_wordMnd (w : List α) : wordMndGreedy w ≤ wordMnd w := by
  suffices h : ∃ S ∈ (Finset.range w.length).powerset.filter (IsNonOverlappingDescentSet w),
      S.card = wordMndGreedy w by
    rcases h with ⟨S, hS, hcard⟩
    rw [← hcard]
    exact Finset.le_sup hS
  induction w using two_step_rec with
  | h0 =>
    refine ⟨∅, by simp [IsNonOverlappingDescentSet], rfl⟩
  | h1 a =>
    refine ⟨∅, by simp [IsNonOverlappingDescentSet], rfl⟩
  | h2 a b xs ih_xs ih_bxs =>
    by_cases hba : b < a
    · rcases ih_xs with ⟨S, hS, hcard⟩
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
      rcases hS with ⟨hsub, hdesc, hsep⟩
      let S' : Finset ℕ := insert 0 (S.image (· + 2))
      have h0not : 0 ∉ S.image (· + 2) := by simp
      refine ⟨S', Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ⟨?_, ?_⟩⟩, ?_⟩
      · intro i hi
        rw [Finset.mem_insert, Finset.mem_image] at hi
        rw [Finset.mem_range, List.length_cons, List.length_cons]
        rcases hi with rfl | ⟨k, hk, rfl⟩
        · omega
        · have hklt : k < xs.length := Finset.mem_range.mp (hsub hk)
          omega
      · intro i hi
        rw [Finset.mem_insert, Finset.mem_image] at hi
        rcases hi with rfl | ⟨k, hk, rfl⟩
        · exact ⟨by simp, hba⟩
        · rcases hdesc k hk with ⟨hklt, hlt⟩
          refine ⟨by simp; omega, ?_⟩
          simpa using hlt
      · intro i hi j hj hij
        rw [Finset.mem_insert, Finset.mem_image] at hi hj
        rcases hi with rfl | ⟨k₁, hk₁, rfl⟩ <;> rcases hj with rfl | ⟨k₂, hk₂, rfl⟩
        · exact absurd rfl hij
        · exact natAbs_add_two_ge_two k₂
        · exact natAbs_add_two_ge_two' k₁
        · have hk12 : k₁ ≠ k₂ := fun h ↦ hij (by omega)
          exact natAbs_add_ge_two (hsep k₁ hk₁ k₂ hk₂ hk12)
      · have himg : (S.image (· + 2)).card = S.card :=
          Finset.card_image_of_injective _ fun _ _ h ↦ by omega
        simp only [S', Finset.card_insert_of_notMem h0not, himg, hcard, wordMndGreedy, hba,
          ↓reduceIte]
        omega
    · rcases ih_bxs with ⟨S, hS, hcard⟩
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
      rcases hS with ⟨hsub, hdesc, hsep⟩
      let S' : Finset ℕ := S.image (· + 1)
      refine ⟨S', Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ⟨?_, ?_⟩⟩, ?_⟩
      · intro i hi
        rcases Finset.mem_image.mp hi with ⟨k, hk, rfl⟩
        have hklt : k < (b :: xs).length := Finset.mem_range.mp (hsub hk)
        simp only [Finset.mem_range, List.length_cons] at hklt ⊢
        omega
      · intro i hi
        rcases Finset.mem_image.mp hi with ⟨k, hk, rfl⟩
        rcases hdesc k hk with ⟨hklt, hlt⟩
        simp only [List.length_cons] at hklt ⊢
        exact ⟨by omega, by simpa using hlt⟩
      · intro i hi j hj hij
        rcases Finset.mem_image.mp hi with ⟨k₁, hk₁, rfl⟩
        rcases Finset.mem_image.mp hj with ⟨k₂, hk₂, rfl⟩
        have hk12 : k₁ ≠ k₂ := fun h ↦ hij (by omega)
        exact natAbs_add_ge_two (hsep k₁ hk₁ k₂ hk₂ hk12)
      · have himg : (S.image (· + 1)).card = S.card :=
          Finset.card_image_of_injective _ fun _ _ h ↦ by omega
        simp only [S', himg, hcard, wordMndGreedy, hba, ↓reduceIte]

private theorem wordMnd_le_wordMndGreedy (w : List α) : wordMnd w ≤ wordMndGreedy w := by
  rw [wordMnd_def, Finset.sup_le_iff]
  intro S hS
  rw [Finset.mem_filter, Finset.mem_powerset] at hS
  rcases hS with ⟨hsub, hdesc, hsep⟩
  suffices h : ∀ l : List α, ∀ T : Finset ℕ, T ⊆ Finset.range l.length →
      (∀ i ∈ T, ∃ h : i + 1 < l.length, l[i + 1] < l[i]) →
      (∀ i ∈ T, ∀ j ∈ T, i ≠ j → 2 ≤ Int.natAbs ((i : ℤ) - j)) →
      T.card ≤ wordMndGreedy l from h w S hsub hdesc hsep
  intro l
  induction l using two_step_rec with
  | h0 =>
    intro T hsub _ _
    have hT0 : T = ∅ := Finset.subset_empty.mp (by simpa using hsub)
    subst hT0; simp [wordMndGreedy]
  | h1 a =>
    intro T hsub hdesc _
    by_cases h0 : 0 ∈ T
    · rcases hdesc 0 h0 with ⟨h1, _⟩
      simp at h1
    · have hT0 : T = ∅ := by
        ext x; simp only [Finset.notMem_empty, iff_false]; intro hx
        have hlt : x < 1 := by simpa using hsub hx
        have hx0 : x = 0 := by omega
        subst hx0; exact h0 hx
      subst hT0; simp [wordMndGreedy]
  | h2 a b xs ih_xs ih_bxs =>
    intro T hsub hdesc hsep
    by_cases h0 : 0 ∈ T
    · rcases hdesc 0 h0 with ⟨_, hba⟩
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hba
      have h1not : 1 ∉ T := by
        intro h1
        have h := hsep 0 h0 1 h1 (by omega)
        omega
      let T₂ : Finset ℕ := (T.erase 0).image (· - 2)
      have hsub₂ : T₂ ⊆ Finset.range xs.length := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
        have hiT : i ∈ T := Finset.mem_of_mem_erase hi
        have hi0 : i ≠ 0 := Finset.ne_of_mem_erase hi
        have hi1 : i ≠ 1 := fun h ↦ h1not (h ▸ hiT)
        have hilt : i < (a :: b :: xs).length := Finset.mem_range.mp (hsub hiT)
        simp only [List.length_cons] at hilt
        rw [Finset.mem_range]; omega
      have hdesc₂ : ∀ k ∈ T₂, ∃ h : k + 1 < xs.length, xs[k + 1] < xs[k] := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
        have hiT : i ∈ T := Finset.mem_of_mem_erase hi
        have hi0 : i ≠ 0 := Finset.ne_of_mem_erase hi
        have hi1 : i ≠ 1 := fun h ↦ h1not (h ▸ hiT)
        rcases hdesc i hiT with ⟨hilt, hlt⟩
        simp only [List.length_cons] at hilt
        obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
        simp only [Nat.add_sub_cancel, List.getElem_cons_succ] at hlt ⊢
        exact ⟨by omega, hlt⟩
      have hsep₂ : ∀ k₁ ∈ T₂, ∀ k₂ ∈ T₂, k₁ ≠ k₂ → 2 ≤ Int.natAbs ((k₁ : ℤ) - k₂) := by
        intro k₁ hk₁ k₂ hk₂ hk12
        rcases Finset.mem_image.mp hk₁ with ⟨i₁, hi₁, rfl⟩
        rcases Finset.mem_image.mp hk₂ with ⟨i₂, hi₂, rfl⟩
        have hi1T : i₁ ∈ T := Finset.mem_of_mem_erase hi₁
        have hi2T : i₂ ∈ T := Finset.mem_of_mem_erase hi₂
        have hi1_0 : i₁ ≠ 0 := Finset.ne_of_mem_erase hi₁
        have hi2_0 : i₂ ≠ 0 := Finset.ne_of_mem_erase hi₂
        have hi1_1 : i₁ ≠ 1 := fun h ↦ h1not (h ▸ hi1T)
        have hi2_1 : i₂ ≠ 1 := fun h ↦ h1not (h ▸ hi2T)
        have hi12 : i₁ ≠ i₂ := fun h ↦ hk12 (by omega)
        exact natAbs_sub_ge_two_of_sub_two (by omega) (by omega) (hsep i₁ hi1T i₂ hi2T hi12)
      have hinj : Set.InjOn (· - 2) (T.erase 0 : Set ℕ) := by
        intro i₁ hi₁ i₂ hi₂ heq
        dsimp only at heq
        have hi1_0 : i₁ ≠ 0 := Finset.ne_of_mem_erase hi₁
        have hi2_0 : i₂ ≠ 0 := Finset.ne_of_mem_erase hi₂
        have hi1_1 : i₁ ≠ 1 := fun h ↦ h1not (h ▸ Finset.mem_of_mem_erase hi₁)
        have hi2_1 : i₂ ≠ 1 := fun h ↦ h1not (h ▸ Finset.mem_of_mem_erase hi₂)
        omega
      have hcard₂ : T₂.card = (T.erase 0).card := Finset.card_image_of_injOn hinj
      have hrec : T₂.card ≤ wordMndGreedy xs := ih_xs T₂ hsub₂ hdesc₂ hsep₂
      simp only [wordMndGreedy, hba, ↓reduceIte]
      have h0card : (T.erase 0).card + 1 = T.card := Finset.card_erase_add_one h0
      omega
    · let T₁ : Finset ℕ := T.image (· - 1)
      have hsub₁ : T₁ ⊆ Finset.range (b :: xs).length := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨i, hiT, rfl⟩
        have hi0 : i ≠ 0 := fun h ↦ h0 (h ▸ hiT)
        have hilt : i < (a :: b :: xs).length := Finset.mem_range.mp (hsub hiT)
        simp only [List.length_cons] at hilt ⊢
        rw [Finset.mem_range]; omega
      have hdesc₁ : ∀ k ∈ T₁, ∃ h : k + 1 < (b :: xs).length, (b :: xs)[k + 1] < (b :: xs)[k] := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨i, hiT, rfl⟩
        have hi0 : i ≠ 0 := fun h ↦ h0 (h ▸ hiT)
        rcases hdesc i hiT with ⟨hilt, hlt⟩
        obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
        simp only [Nat.add_sub_cancel, List.length_cons, List.getElem_cons_succ] at hilt hlt ⊢
        exact ⟨by omega, hlt⟩
      have hsep₁ : ∀ k₁ ∈ T₁, ∀ k₂ ∈ T₁, k₁ ≠ k₂ → 2 ≤ Int.natAbs ((k₁ : ℤ) - k₂) := by
        intro k₁ hk₁ k₂ hk₂ hk12
        rcases Finset.mem_image.mp hk₁ with ⟨i₁, hi1T, rfl⟩
        rcases Finset.mem_image.mp hk₂ with ⟨i₂, hi2T, rfl⟩
        have hi1_0 : i₁ ≠ 0 := fun h ↦ h0 (h ▸ hi1T)
        have hi2_0 : i₂ ≠ 0 := fun h ↦ h0 (h ▸ hi2T)
        have hi12 : i₁ ≠ i₂ := fun h ↦ hk12 (by omega)
        exact natAbs_sub_ge_two_of_sub_one (by omega) (by omega) (hsep i₁ hi1T i₂ hi2T hi12)
      have hinj : Set.InjOn (· - 1) (T : Set ℕ) := by
        intro i₁ hi1T i₂ hi2T heq
        dsimp only at heq
        have hi1_0 : i₁ ≠ 0 := fun h ↦ h0 (h ▸ hi1T)
        have hi2_0 : i₂ ≠ 0 := fun h ↦ h0 (h ▸ hi2T)
        omega
      have hcard₁ : T₁.card = T.card := Finset.card_image_of_injOn hinj
      have hrec : T₁.card ≤ wordMndGreedy (b :: xs) := ih_bxs T₁ hsub₁ hdesc₁ hsep₁
      simp only [wordMndGreedy]
      split_ifs with hba
      · have hle_step : ∀ l : List α, ∀ x : α,
            wordMndGreedy l ≤ wordMndGreedy (x :: l) ∧
              wordMndGreedy (x :: l) ≤ 1 + wordMndGreedy l := by
          intro l
          induction l using two_step_rec with
          | h0 => intro x; simp [wordMndGreedy]
          | h1 c => intro x; simp [wordMndGreedy]; split_ifs <;> omega
          | h2 c d ys ih_ys ih_dys =>
            intro x
            have h1 := ih_ys d
            have h2 := ih_dys x
            simp only [wordMndGreedy]
            split_ifs <;> omega
        have hstep := (hle_step xs b).2
        omega
      · omega

/-- Greedy matching on adjacent descents computes `wordMnd` exactly. -/
theorem wordMnd_eq_greedy (w : List α) :
    wordMnd w = match w with
      | [] => 0
      | [_] => 0
      | a :: b :: xs => if b < a then 1 + wordMnd xs else wordMnd (b :: xs) := by
  have heq : ∀ l : List α, wordMnd l = wordMndGreedy l :=
    fun l ↦ le_antisymm (wordMnd_le_wordMndGreedy l) (wordMndGreedy_le_wordMnd l)
  cases w with
  | nil => rw [heq []]; rfl
  | cons a xs =>
    cases xs with
    | nil => rw [heq [a]]; rfl
    | cons b ys =>
      rw [heq (a :: b :: ys)]
      simp only [wordMndGreedy]
      split_ifs with hba
      · rw [heq ys]
      · rw [heq (b :: ys)]

@[simp] theorem wordMnd_nil : wordMnd ([] : List α) = 0 := by rw [wordMnd_eq_greedy]
@[simp] theorem wordMnd_singleton (a : α) : wordMnd [a] = 0 := by rw [wordMnd_eq_greedy]
@[simp] theorem wordMnd_cons_cons (a b : α) (xs : List α) :
    wordMnd (a :: b :: xs) = if b < a then 1 + wordMnd xs else wordMnd (b :: xs) := by
  rw [wordMnd_eq_greedy]

/-- Prepending any element `x` increases `wordMnd` by `1` iff `wordLdr (x :: w)` is even. -/
theorem wordMnd_cons (x : α) (w : List α) :
    wordMnd (x :: w) = wordMnd w + if Even (wordLdr (x :: w)) then 1 else 0 := by
  suffices h : ∀ l : List α, ∀ y : α,
      wordMnd (y :: l) = wordMnd l + if Even (wordLdr (y :: l)) then 1 else 0 from h w x
  intro l
  induction l using two_step_rec with
  | h0 => intro y; simp
  | h1 c =>
    intro y
    simp only [wordMnd_cons_cons, wordMnd_nil, wordMnd_singleton, wordLdr_cons_cons,
      wordLdr_singleton]
    by_cases hcy : c < y
    · have hev2 : Even (1 + 1 : ℕ) := by decide
      simp [hcy, hev2]
    · have hnot1 : ¬ Even (1 : ℕ) := by decide
      simp [hcy, hnot1]
  | h2 c d ys _ ih_dys =>
    intro y
    by_cases hcy : c < y
    · rw [wordMnd_cons_cons y c (d :: ys), wordLdr_cons_cons y c (d :: ys)]
      simp only [hcy, ↓reduceIte]
      rw [ih_dys c]
      have hpar : Even (1 + wordLdr (c :: d :: ys)) ↔ ¬ Even (wordLdr (c :: d :: ys)) := by
        rw [Nat.add_comm, Nat.even_add_one]
      by_cases hev : Even (wordLdr (c :: d :: ys))
      · have hnot : ¬ Even (1 + wordLdr (c :: d :: ys)) := mt hpar.mp (not_not.mpr hev)
        simp only [hev, hnot, ↓reduceIte]; omega
      · have hyes : Even (1 + wordLdr (c :: d :: ys)) := hpar.mpr hev
        simp only [hev, hyes, ↓reduceIte]; omega
    · rw [wordMnd_cons_cons y c (d :: ys), wordLdr_cons_cons y c (d :: ys)]
      have hnot1 : ¬ Even (1 : ℕ) := by decide
      simp [hcy, hnot1]

/-- Prepending a strict global maximum `m` increases `wordMnd` by `1` iff `wordLdr w` is odd. -/
theorem wordMnd_cons_max {m : α} {w : List α} (hm : ∀ x ∈ w, x < m) :
    wordMnd (m :: w) = wordMnd w + if Odd (wordLdr w) then 1 else 0 := by
  simp only [wordMnd_cons, wordLdr_cons_max hm, Nat.add_comm 1 (wordLdr w), Nat.even_add_one,
    Nat.not_even_iff_odd]

/-- Appending an element after a strict maximum splits `wordMnd` additively. -/
theorem wordMnd_append_of_le {u v : List α} (hu : u ≠ []) (hv : v ≠ [])
    (hmax : u.getLast hu ≤ v.head hv) :
    wordMnd (u ++ v) = wordMnd u + wordMnd v := by
  induction u using two_step_rec with
  | h0 => exact absurd rfl hu
  | h1 a =>
    obtain ⟨y, v', rfl⟩ := List.exists_cons_of_ne_nil hv
    simp only [List.getLast_singleton, List.head_cons] at hmax
    simp [not_lt.mpr hmax]
  | h2 a b u' ih_u' ih_bu' =>
    have hne : b :: u' ≠ [] := List.cons_ne_nil b u'
    have hlast : (b :: u').getLast hne ≤ v.head hv := by
      simpa [List.getLast_cons hne] using hmax
    have happ : (a :: b :: u') ++ v = a :: b :: (u' ++ v) := rfl
    rw [happ, wordMnd_cons_cons, wordMnd_cons_cons]
    by_cases hba : b < a
    · simp only [hba, ↓reduceIte]
      cases u' with
      | nil =>
        obtain ⟨y, v', rfl⟩ := List.exists_cons_of_ne_nil hv
        simp only [List.getLast_cons hne, List.getLast_singleton, List.head_cons] at hmax
        simp
      | cons c u'' =>
        have hne' : c :: u'' ≠ [] := List.cons_ne_nil c u''
        have hlast' : (c :: u'').getLast hne' ≤ v.head hv := by
          simpa [List.getLast_cons hne'] using hlast
        rw [ih_u' hne' hlast']; omega
    · simp only [hba, ↓reduceIte]
      have hcons : b :: u' ++ v = b :: (u' ++ v) := rfl
      rw [← hcons]
      exact ih_bu' hne hlast

/-- Maximum number `MNA(w)` of pairwise non-overlapping adjacent ascents in `w`, defined via
order duality from `wordMnd`. -/
def wordMna (w : List α) : ℕ :=
  wordMnd (w.map OrderDual.toDual)

/-- Definitional characterization of `wordMna`. -/
theorem wordMna_def (w : List α) : wordMna w = wordMnd (w.map OrderDual.toDual) := by
  unfold wordMna; rfl

@[simp] theorem wordMna_nil : wordMna ([] : List α) = 0 := by simp [wordMna_def]
@[simp] theorem wordMna_singleton (a : α) : wordMna [a] = 0 := by simp [wordMna_def]

@[simp] theorem wordMna_cons_cons (a b : α) (xs : List α) :
    wordMna (a :: b :: xs) = if a < b then 1 + wordMna xs else wordMna (b :: xs) := by
  simp [wordMna_def, wordMnd_cons_cons]

/-- Order duality swaps `wordMnd` and `wordMna`. -/
theorem wordMnd_map_toDual (w : List α) : wordMnd (w.map OrderDual.toDual) = wordMna w := by
  rw [wordMna_def]

/-- Order duality swaps `wordMna` and `wordMnd`. -/
theorem wordMna_map_toDual (w : List α) : wordMna (w.map OrderDual.toDual) = wordMnd w := by
  have h : w.map (fun x ↦ OrderDual.toDual (OrderDual.toDual x)) = w := by
    induction w with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons]
      rw [ih]; rfl
  rw [wordMna_def, List.map_map]
  exact congrArg wordMnd h

private theorem wordMnd_append_two_of_gt (u : List α) {b a : α} (hab : a < b) :
    wordMnd (u ++ [b, a]) = wordMnd u + 1 := by
  induction u using two_step_rec with
  | h0 => simp [hab]
  | h1 x =>
    simp only [List.singleton_append, wordMnd_cons_cons, hab, ↓reduceIte, wordMnd_nil,
      wordMnd_singleton]
    split_ifs <;> omega
  | h2 x y u' ih_u' ih_yu' =>
    have happ : (x :: y :: u') ++ [b, a] = x :: y :: (u' ++ [b, a]) := rfl
    have hcons : y :: u' ++ [b, a] = y :: (u' ++ [b, a]) := rfl
    rw [happ, wordMnd_cons_cons, wordMnd_cons_cons]
    split_ifs with hyx
    · rw [ih_u']; omega
    · rw [← hcons, ih_yu']

/-- Reversal swaps `wordMnd` and `wordMna`. -/
theorem wordMnd_reverse (w : List α) : wordMnd w.reverse = wordMna w := by
  induction w using two_step_rec with
  | h0 => simp
  | h1 _ => simp
  | h2 a b xs ih_xs ih_bxs =>
    by_cases hab : a < b
    · have happ : (a :: b :: xs).reverse = xs.reverse ++ [b, a] := by
        simp [List.append_assoc]
      rw [happ, wordMnd_append_two_of_gt xs.reverse hab, ih_xs, wordMna_cons_cons]
      simp only [hab, ↓reduceIte, Nat.add_comm]
    · have hba : b ≤ a := not_lt.mp hab
      have hrev_ne : (b :: xs).reverse ≠ [] := by simp
      have hlast : (b :: xs).reverse.getLast hrev_ne = b := by
        rw [List.getLast_reverse]; rfl
      have hle : (b :: xs).reverse.getLast hrev_ne ≤ ([a] : List α).head (by simp) := by
        rw [hlast, List.head_singleton]; exact hba
      rw [List.reverse_cons, wordMnd_append_of_le hrev_ne (by simp) hle, ih_bxs,
        wordMnd_singleton, Nat.add_zero, wordMna_cons_cons]
      simp only [hab, ↓reduceIte]

/-- Reversal swaps `wordMna` and `wordMnd`. -/
theorem wordMna_reverse (w : List α) : wordMna w.reverse = wordMnd w := by
  simpa using (wordMnd_reverse w.reverse).symm

/-- Appending a strict global maximum `m` on the right increases `wordMna` by `1` iff
`wordRar w` is odd. -/
theorem wordMna_append_max {m : α} {w : List α} (hm : ∀ x ∈ w, x < m) :
    wordMna (w ++ [m]) = wordMna w + if Odd (wordRar w) then 1 else 0 := by
  rw [← wordMnd_reverse (w ++ [m]), List.reverse_append, List.reverse_singleton,
    List.singleton_append, wordMnd_cons_max, wordMnd_reverse, wordRar_def]
  intro x hx
  exact hm x (List.mem_reverse.mp hx)

/-- Prepending a strict global maximum `m` on the left splits `wordMna (m :: w) = wordMna w`. -/
theorem wordMna_cons_max {m : α} {w : List α} (hm : ∀ x ∈ w, x < m) :
    wordMna (m :: w) = wordMna w := by
  cases w with
  | nil => simp
  | cons a xs =>
    have ha : a < m := hm a List.mem_cons_self
    simp [wordMna_cons_cons, not_lt.mpr ha.le]

/-- Explicit adjacent-index filter formula for `wordAsc`. -/
theorem wordAsc_eq_card_filter (w : List α) :
    wordAsc w =
      ((Finset.univ : Finset (Fin w.length)).filter fun i ↦
        ∃ h : i.val + 1 < w.length, w[i.val] < w[i.val + 1]).card := by
  induction w using two_step_rec with
  | h0 => simp
  | h1 a =>
    rw [wordAsc_singleton, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _; fin_cases i; simp
  | h2 a b xs _ ih =>
    rw [wordAsc_cons_cons, ih]
    let P : Fin (a :: b :: xs).length → Prop := fun i ↦
      ∃ h : i.val + 1 < (a :: b :: xs).length, (a :: b :: xs)[i.val] < (a :: b :: xs)[i.val + 1]
    let Q : Fin (b :: xs).length → Prop := fun k ↦
      ∃ h : k.val + 1 < (b :: xs).length, (b :: xs)[k.val] < (b :: xs)[k.val + 1]
    have h0 : P 0 ↔ a < b := by simp [P]
    have hsucc : ∀ k : Fin (b :: xs).length, P k.succ ↔ Q k := fun k ↦ by
      simp only [P, Q, Fin.val_succ, List.length_cons, List.getElem_cons_succ]
      exact ⟨fun ⟨h, hlt⟩ ↦ ⟨by omega, hlt⟩, fun ⟨h, hlt⟩ ↦ ⟨by omega, hlt⟩⟩
    change (if a < b then 1 else 0) + (Finset.univ.filter Q).card = (Finset.univ.filter P).card
    rw [Fin.card_filter_univ_succ (p := P)]
    have hfilt : Finset.univ.filter (fun k ↦ P k.succ) = Finset.univ.filter Q := by
      ext k; simp [hsucc k]
    rw [hfilt]
    by_cases hab : a < b
    · simp only [h0.mpr hab, hab, ↓reduceIte]; omega
    · simp [mt h0.mp hab, hab]

/-- Explicit adjacent-index filter formula for `wordDes`. -/
theorem wordDes_eq_card_filter (w : List α) :
    wordDes w =
      ((Finset.univ : Finset (Fin w.length)).filter fun i ↦
        ∃ h : i.val + 1 < w.length, w[i.val + 1] < w[i.val]).card := by
  rw [← wordAsc_map_toDual, wordAsc_eq_card_filter]
  let e : Fin (w.map OrderDual.toDual).length ≃ Fin w.length :=
    finCongr (List.length_map OrderDual.toDual)
  refine Finset.card_bij (fun i _ ↦ e i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    (fun j hj ↦ ⟨e.symm j, ?_, e.apply_symm_apply j⟩) <;>
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.length_map,
      List.getElem_map, OrderDual.toDual_lt_toDual] at *
    assumption

private theorem wordLminAux_some_eq_card_filter (m : α) (w : List α) :
    wordLminAux (some m) w =
      ((Finset.univ : Finset (Fin w.length)).filter fun i ↦
        w[i] < m ∧ ∀ j : Fin w.length, j < i → w[i] < w[j]).card := by
  induction w generalizing m with
  | nil => simp [wordLminAux]
  | cons x xs ih =>
    let P : Fin (x :: xs).length → Prop := fun i ↦
      (x :: xs)[i] < m ∧ ∀ j : Fin (x :: xs).length, j < i → (x :: xs)[i] < (x :: xs)[j]
    change wordLminAux (some m) (x :: xs) = (Finset.univ.filter P).card
    rw [Fin.card_filter_univ_succ (p := P), wordLminAux]
    have h0 : P 0 ↔ x < m :=
      ⟨fun h ↦ h.1, fun hxm ↦ ⟨hxm, fun j hj ↦ absurd hj (Fin.not_lt_zero j)⟩⟩
    have hsucc : ∀ k : Fin xs.length,
        P k.succ ↔ xs[k] < min m x ∧ ∀ j : Fin xs.length, j < k → xs[k] < xs[j] := fun k ↦ by
      simp only [P, Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ, lt_min_iff]
      refine ⟨fun ⟨hkm, hall⟩ ↦ ⟨⟨hkm, by simpa using hall 0 (Fin.succ_pos k)⟩,
        fun j hjk ↦ by simpa using hall j.succ (Fin.succ_lt_succ_iff.mpr hjk)⟩,
        fun ⟨⟨hkm, hkx⟩, hall⟩ ↦ ⟨hkm, fun j hj ↦ ?_⟩⟩
      cases j using Fin.cases with
      | zero => simpa using hkx
      | succ j' => exact hall j' (Fin.succ_lt_succ_iff.mp hj)
    have hfilt : Finset.univ.filter (fun k : Fin xs.length ↦ P k.succ) =
        Finset.univ.filter (fun k : Fin xs.length ↦
          xs[k] < min m x ∧ ∀ j : Fin xs.length, j < k → xs[k] < xs[j]) := by
      ext k; simp [hsucc k]
    rw [hfilt]
    by_cases hxm : x < m
    · simp only [hxm, h0.mpr hxm, ↓reduceIte, min_eq_right hxm.le, ih x]; omega
    · simp only [hxm, mt h0.mp hxm, ↓reduceIte, min_eq_left (not_lt.mp hxm), ih m]

/-- Explicit index-filter formula for `wordLmin`: `wordLmin w` counts indices `i` with `w[i] < w[j]`
for all `j < i`. -/
theorem wordLmin_eq_card_filter (w : List α) :
    wordLmin w =
      ((Finset.univ : Finset (Fin w.length)).filter fun i ↦
        ∀ j : Fin w.length, j < i → w[i] < w[j]).card := by
  cases w with
  | nil => simp
  | cons x xs =>
    let P : Fin (x :: xs).length → Prop := fun i ↦
      ∀ j : Fin (x :: xs).length, j < i → (x :: xs)[i] < (x :: xs)[j]
    change wordLminAux none (x :: xs) = (Finset.univ.filter P).card
    rw [wordLminAux, wordLminAux_some_eq_card_filter x xs, Fin.card_filter_univ_succ (p := P)]
    have h0 : P 0 := fun j hj ↦ absurd hj (Fin.not_lt_zero j)
    have hsucc : ∀ k : Fin xs.length,
        P k.succ ↔ xs[k] < x ∧ ∀ j : Fin xs.length, j < k → xs[k] < xs[j] := fun k ↦ by
      simp only [P, Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ]
      refine ⟨fun hall ↦ ⟨by simpa using hall 0 (Fin.succ_pos k),
        fun j hjk ↦ by simpa using hall j.succ (Fin.succ_lt_succ_iff.mpr hjk)⟩,
        fun ⟨hkx, hall⟩ j hj ↦ ?_⟩
      cases j using Fin.cases with
      | zero => simpa using hkx
      | succ j' => exact hall j' (Fin.succ_lt_succ_iff.mp hj)
    have hfilt : Finset.univ.filter (fun k : Fin xs.length ↦ P k.succ) =
        Finset.univ.filter (fun k : Fin xs.length ↦
          xs[k] < x ∧ ∀ j : Fin xs.length, j < k → xs[k] < xs[j]) := by
      ext k; simp [hsucc k]
    simp only [h0, ↓reduceIte, hfilt]; omega

/-- `wordLdr w` never exceeds `w.length`. -/
theorem wordLdr_le_length (w : List α) : wordLdr w ≤ w.length := by
  induction w using two_step_rec with
  | h0 => simp
  | h1 _ => simp
  | h2 a b xs _ ih =>
    rw [wordLdr_cons_cons]
    simp only [List.length_cons] at ih ⊢
    split_ifs <;> omega

/-- The prefix of length `wordLdr w` is strictly decreasing (`Pairwise (· > ·)`). -/
theorem pairwise_gt_take_wordLdr (w : List α) :
    (w.take (wordLdr w)).Pairwise (· > ·) := by
  induction w using two_step_rec with
  | h0 => simp
  | h1 _ => simp
  | h2 a b xs _ ih =>
    rw [wordLdr_cons_cons]
    by_cases hba : b < a
    · simp only [hba, ↓reduceIte, Nat.add_comm 1 (wordLdr (b :: xs)), List.take_succ_cons]
      have hpos : 1 ≤ wordLdr (b :: xs) := one_le_wordLdr (by simp)
      obtain ⟨m, hm⟩ : ∃ m, wordLdr (b :: xs) = m + 1 := ⟨wordLdr (b :: xs) - 1, by omega⟩
      rw [hm, List.take_succ_cons] at ih ⊢
      have ih' := List.pairwise_cons.mp ih
      refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, ih⟩
      rcases List.mem_cons.mp hz with rfl | hzm
      · exact hba
      · exact lt_trans (ih'.1 z hzm) hba
    · simp [hba]

/-- Maximality of `wordLdr w`: every strictly decreasing prefix `w.take k` (`k ≤ w.length`) has
`k ≤ wordLdr w`. -/
theorem le_wordLdr_of_pairwise_gt_take :
    ∀ {w : List α} {k : ℕ}, k ≤ w.length → (w.take k).Pairwise (· > ·) → k ≤ wordLdr w := by
  intro w
  induction w using two_step_rec with
  | h0 => intro k hk _; simp at hk ⊢; omega
  | h1 _ => intro k hk _; simp at hk ⊢; omega
  | h2 a b xs _ ih =>
    intro k hk hp
    rcases k with _ | _ | m
    · exact Nat.zero_le _
    · exact one_le_wordLdr (by simp)
    · simp only [List.take_succ_cons, List.pairwise_cons] at hp
      have hba : b < a := hp.1 b List.mem_cons_self
      have hm_le : m + 1 ≤ (b :: xs).length := by simp only [List.length_cons] at hk ⊢; omega
      have hrec := ih hm_le (by simpa [List.take_succ_cons, List.pairwise_cons] using hp.2)
      rw [wordLdr_cons_cons]; simp only [hba, ↓reduceIte]; omega

/-- `wordRar w` never exceeds `w.length`. -/
theorem wordRar_le_length (w : List α) : wordRar w ≤ w.length := by
  rw [wordRar_def, ← List.length_reverse]
  exact wordLdr_le_length w.reverse

/-- The suffix of length `wordRar w` is strictly increasing (`Pairwise (· < ·)`). -/
theorem pairwise_lt_drop_sub_wordRar (w : List α) :
    (w.drop (w.length - wordRar w)).Pairwise (· < ·) := by
  have hle : wordRar w ≤ w.length := wordRar_le_length w
  have hrev : (w.drop (w.length - wordRar w)).reverse = w.reverse.take (wordLdr w.reverse) := by
    rw [List.reverse_drop, Nat.sub_sub_self hle, wordRar_def]
  have hp := pairwise_gt_take_wordLdr w.reverse
  rw [← hrev, List.pairwise_reverse] at hp
  exact hp

/-- Maximality of `wordRar w`: every strictly increasing suffix `w.drop (w.length - k)`
(`k ≤ w.length`) has `k ≤ wordRar w`. -/
theorem le_wordRar_of_pairwise_lt_drop {w : List α} {k : ℕ} (hk : k ≤ w.length)
    (hp : (w.drop (w.length - k)).Pairwise (· < ·)) : k ≤ wordRar w := by
  rw [wordRar_def]
  refine le_wordLdr_of_pairwise_gt_take (by simpa using hk) ?_
  have hrev : (w.drop (w.length - k)).reverse = w.reverse.take k := by
    rw [List.reverse_drop, Nat.sub_sub_self hk]
  rw [← hrev, List.pairwise_reverse]
  exact hp

end WordStatistics

section PermutationStatistics

variable {n : ℕ}

/-- Length `ldr(ω)` of the leftmost decreasing run of `ω : Perm (Fin n)`. -/
def permLdr (ω : Perm (Fin n)) : ℕ := wordLdr ω.toWord
/-- Length `rar(ω)` of the rightmost ascending run of `ω : Perm (Fin n)`. -/
def permRar (ω : Perm (Fin n)) : ℕ := wordRar ω.toWord
/-- Number `rmin(ω)` of right-to-left minima of `ω : Perm (Fin n)`. -/
def permRmin (ω : Perm (Fin n)) : ℕ := wordRmin ω.toWord
/-- Number `rmax(ω)` of right-to-left maxima of `ω : Perm (Fin n)`. -/
def permRmax (ω : Perm (Fin n)) : ℕ := wordRmax ω.toWord
/-- Maximum number `MND(ω)` of non-overlapping descents of `ω : Perm (Fin n)`. -/
def permMnd (ω : Perm (Fin n)) : ℕ := wordMnd ω.toWord
/-- Maximum number `MNA(ω)` of non-overlapping ascents of `ω : Perm (Fin n)`. -/
def permMna (ω : Perm (Fin n)) : ℕ := wordMna ω.toWord

theorem permLdr_def (ω : Perm (Fin n)) : permLdr ω = wordLdr ω.toWord := by unfold permLdr; rfl
theorem permRar_def (ω : Perm (Fin n)) : permRar ω = wordRar ω.toWord := by unfold permRar; rfl
theorem permRmin_def (ω : Perm (Fin n)) : permRmin ω = wordRmin ω.toWord := by unfold permRmin; rfl
theorem permRmax_def (ω : Perm (Fin n)) : permRmax ω = wordRmax ω.toWord := by unfold permRmax; rfl
theorem permMnd_def (ω : Perm (Fin n)) : permMnd ω = wordMnd ω.toWord := by unfold permMnd; rfl
theorem permMna_def (ω : Perm (Fin n)) : permMna ω = wordMna ω.toWord := by unfold permMna; rfl

/-- `wordAsc ω.toWord` coincides with the canonical ascent count `ω.ascentCount`. -/
@[simp] theorem wordAsc_toWord (ω : Perm (Fin n)) :
    wordAsc ω.toWord = ω.ascentCount := by
  rw [wordAsc_eq_card_filter, Equiv.Perm.ascentCount_def]
  let e : Fin ω.toWord.length ≃ Fin n := finCongr ω.length_toWord
  refine Finset.card_bij (fun i _ ↦ e i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    (fun j hj ↦ ⟨e.symm j, ?_, e.apply_symm_apply j⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mem_ascentSet_iff,
      Equiv.Perm.isAscentAt_iff] at hi ⊢
    rcases hi with ⟨h, hlt⟩
    refine ⟨by simpa [e] using h, ?_⟩
    rw [Equiv.Perm.getElem_toWord, Equiv.Perm.getElem_toWord] at hlt
    exact hlt
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mem_ascentSet_iff,
      Equiv.Perm.isAscentAt_iff] at hj ⊢
    rcases hj with ⟨hn, hlt⟩
    refine ⟨by simpa [e] using hn, ?_⟩
    rw [Equiv.Perm.getElem_toWord, Equiv.Perm.getElem_toWord]
    exact hlt

/-- `wordDes ω.toWord` coincides with the canonical descent count `ω.descentCount`. -/
@[simp] theorem wordDes_toWord (ω : Perm (Fin n)) :
    wordDes ω.toWord = ω.descentCount := by
  rw [wordDes_eq_card_filter, Equiv.Perm.descentCount_def]
  let e : Fin ω.toWord.length ≃ Fin n := finCongr ω.length_toWord
  refine Finset.card_bij (fun i _ ↦ e i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    (fun j hj ↦ ⟨e.symm j, ?_, e.apply_symm_apply j⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mem_descentSet_iff,
      Equiv.Perm.isDescentAt_iff] at hi ⊢
    rcases hi with ⟨h, hlt⟩
    refine ⟨by simpa [e] using h, ?_⟩
    rw [Equiv.Perm.getElem_toWord, Equiv.Perm.getElem_toWord] at hlt
    exact hlt
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mem_descentSet_iff,
      Equiv.Perm.isDescentAt_iff] at hj ⊢
    rcases hj with ⟨hn, hlt⟩
    refine ⟨by simpa [e] using hn, ?_⟩
    rw [Equiv.Perm.getElem_toWord, Equiv.Perm.getElem_toWord]
    exact hlt

/-- Left-to-right minima of `ω : Perm (Fin n)`: indices `i` such that `ω i < ω j` for all
`j < i`. -/
def permLeftToRightMinima (ω : Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ ∀ j : Fin n, j < i → ω i < ω j

/-- Definitional characterization of `permLeftToRightMinima`. -/
theorem permLeftToRightMinima_def (ω : Perm (Fin n)) :
    permLeftToRightMinima ω = Finset.univ.filter fun i ↦ ∀ j : Fin n, j < i → ω i < ω j := by
  unfold permLeftToRightMinima; rfl

/-- `wordLmin ω.toWord` coincides with the cardinality of `permLeftToRightMinima ω`. -/
@[simp] theorem wordLmin_toWord (ω : Perm (Fin n)) :
    wordLmin ω.toWord = (permLeftToRightMinima ω).card := by
  rw [wordLmin_eq_card_filter, permLeftToRightMinima_def]
  let e : Fin ω.toWord.length ≃ Fin n := finCongr ω.length_toWord
  refine Finset.card_bij (fun i _ ↦ e i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    (fun j hj ↦ ⟨e.symm j, ?_, e.apply_symm_apply j⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    intro k hk
    have hlt := hi (e.symm k) (by simpa [e, Fin.lt_def] using hk)
    simp only [Fin.getElem_fin, Equiv.Perm.getElem_toWord] at hlt
    have hi_eq : (⟨i.val, (e i).isLt⟩ : Fin n) = e i := rfl
    have hk_eq : (⟨(e.symm k).val, k.isLt⟩ : Fin n) = k := by ext; simp [e]
    simpa only [hi_eq, hk_eq] using hlt
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    intro k hk
    have hlt := hj (e k) (by simpa [e, Fin.lt_def] using hk)
    simp only [Fin.getElem_fin, Equiv.Perm.getElem_toWord]
    have hj_eq : (⟨(e.symm j).val, j.isLt⟩ : Fin n) = j := by ext; simp [e]
    have hk_eq : (⟨k.val, (e k).isLt⟩ : Fin n) = e k := rfl
    simpa only [hj_eq, hk_eq] using hlt

/-- `permRmin ω` equals the cardinality of `permLeftToRightMinima (ω * Fin.revPerm)`. -/
theorem permRmin_eq_card_leftToRightMinima_mul_revPerm (ω : Perm (Fin n)) :
    permRmin ω = (permLeftToRightMinima (ω * Fin.revPerm)).card := by
  rw [permRmin_def, wordRmin_def, ← Equiv.Perm.toWord_mul_revPerm, wordLmin_toWord]

/-- Explicit right-to-left minimum index-filter formula for `permRmin`: `permRmin ω` counts
indices `i` with `ω i < ω j` for all `j > i`. -/
theorem permRmin_eq_card_filter (ω : Perm (Fin n)) :
    permRmin ω =
      ((Finset.univ : Finset (Fin n)).filter fun i ↦ ∀ j : Fin n, i < j → ω i < ω j).card := by
  rw [permRmin_def, wordRmin_def, ← Equiv.Perm.toWord_mul_revPerm, wordLmin_eq_card_filter]
  let w := (ω * Fin.revPerm).toWord
  let e : Fin w.length ≃ Fin n := finCongr (ω * Fin.revPerm).length_toWord
  refine Finset.card_bij (fun i _ ↦ (e i).rev) (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ e.injective (Fin.rev_injective h))
    (fun j hj ↦ ⟨e.symm j.rev, ?_, by simp⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    intro k hk
    have hlt := hi (e.symm k.rev)
      (by simpa [e, Fin.lt_def, Fin.rev_rev] using Fin.rev_lt_rev.mpr hk)
    simp only [Fin.getElem_fin, w, Equiv.Perm.getElem_toWord, Perm.mul_apply,
      Fin.revPerm_apply] at hlt
    have hi_eq : (⟨i.val, (e i).isLt⟩ : Fin n) = e i := rfl
    have hk_eq : (⟨(e.symm k.rev).val, k.rev.isLt⟩ : Fin n) = k.rev := by ext; simp [e]
    simpa only [hi_eq, hk_eq, Fin.rev_rev] using hlt
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    intro k hk
    have hlt := hj (e k).rev (by
      have h2 : e k < j.rev := by simpa [e, Fin.lt_def] using hk
      simpa using Fin.rev_lt_rev.mpr h2)
    simp only [Fin.getElem_fin, w, Equiv.Perm.getElem_toWord, Perm.mul_apply,
      Fin.revPerm_apply]
    have hj_eq : (⟨(e.symm j.rev).val, j.rev.isLt⟩ : Fin n) = j.rev := by ext; simp [e]
    have hk_eq : (⟨k.val, (e k).isLt⟩ : Fin n) = e k := rfl
    simpa only [hj_eq, hk_eq, Fin.rev_rev] using hlt

/-- Left-to-right maxima of `ω : Perm (Fin n)`: indices `i` such that `ω j < ω i` for all
`j < i`. -/
def permLeftToRightMaxima (ω : Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ ∀ j : Fin n, j < i → ω j < ω i

/-- Definitional characterization of `permLeftToRightMaxima`. -/
theorem permLeftToRightMaxima_def (ω : Perm (Fin n)) :
    permLeftToRightMaxima ω = Finset.univ.filter fun i ↦ ∀ j : Fin n, j < i → ω j < ω i := by
  unfold permLeftToRightMaxima; rfl

/-- Explicit right-to-left maximum index-filter formula for `permRmax`: `permRmax ω` counts
indices `i` with `ω j < ω i` for all `j > i`. -/
theorem permRmax_eq_card_filter (ω : Perm (Fin n)) :
    permRmax ω =
      ((Finset.univ : Finset (Fin n)).filter fun i ↦ ∀ j : Fin n, i < j → ω j < ω i).card := by
  rw [permRmax_def, wordRmax_def, ← Equiv.Perm.toWord_mul_revPerm, wordLmin_eq_card_filter]
  let w := (ω * Fin.revPerm).toWord
  let e : Fin (w.map OrderDual.toDual).length ≃ Fin n :=
    finCongr ((List.length_map OrderDual.toDual).trans (ω * Fin.revPerm).length_toWord)
  refine Finset.card_bij (fun i _ ↦ (e i).rev) (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ e.injective (Fin.rev_injective h))
    (fun j hj ↦ ⟨e.symm j.rev, ?_, by simp⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    intro k hk
    have hlt := hi (e.symm k.rev)
      (by simpa [e, Fin.lt_def, Fin.rev_rev] using Fin.rev_lt_rev.mpr hk)
    simp only [Fin.getElem_fin, List.getElem_map, OrderDual.toDual_lt_toDual, w,
      Equiv.Perm.getElem_toWord, Perm.mul_apply, Fin.revPerm_apply] at hlt
    have hi_eq : (⟨i.val, (e i).isLt⟩ : Fin n) = e i := rfl
    have hk_eq : (⟨(e.symm k.rev).val, k.rev.isLt⟩ : Fin n) = k.rev := by ext; simp [e]
    simpa only [hi_eq, hk_eq, Fin.rev_rev] using hlt
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    intro k hk
    have hlt := hj (e k).rev (by
      have h2 : e k < j.rev := by simpa [e, Fin.lt_def] using hk
      simpa using Fin.rev_lt_rev.mpr h2)
    simp only [Fin.getElem_fin, List.getElem_map, OrderDual.toDual_lt_toDual, w,
      Equiv.Perm.getElem_toWord, Perm.mul_apply, Fin.revPerm_apply]
    have hj_eq : (⟨(e.symm j.rev).val, j.rev.isLt⟩ : Fin n) = j.rev := by ext; simp [e]
    have hk_eq : (⟨k.val, (e k).isLt⟩ : Fin n) = e k := rfl
    simpa only [hj_eq, hk_eq, Fin.rev_rev] using hlt

/-- `permRmax ω` equals the cardinality of `permLeftToRightMaxima (ω * Fin.revPerm)`. -/
theorem permRmax_eq_card_leftToRightMaxima_mul_revPerm (ω : Perm (Fin n)) :
    permRmax ω = (permLeftToRightMaxima (ω * Fin.revPerm)).card := by
  rw [permRmax_eq_card_filter, permLeftToRightMaxima_def]
  refine Finset.card_bij (fun i _ ↦ i.rev) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.rev_injective h)
    (fun j hj ↦ ⟨j.rev, ?_, Fin.rev_rev j⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Perm.mul_apply,
      Fin.revPerm_apply] at hi ⊢
    intro k hk
    simpa only [Fin.rev_rev] using
      hi k.rev (by simpa only [Fin.rev_rev] using Fin.rev_lt_rev.mpr hk)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Perm.mul_apply,
      Fin.revPerm_apply] at hj ⊢
    intro k hk
    simpa only [Fin.rev_rev] using
      hj k.rev (by simpa only [Fin.rev_rev] using Fin.rev_lt_rev.mpr hk)

/-- Maximal-run characterization of `permLdr`: `permLdr ω ≤ n` is the largest prefix length `k ≤ n`
on which `ω` is strictly decreasing (`i < j` and `j < k` imply `ω j < ω i`). -/
theorem permLdr_spec (ω : Perm (Fin n)) :
    permLdr ω ≤ n ∧
      (∀ i j : Fin n, i < j → j.val < permLdr ω → ω j < ω i) ∧
      ∀ k ≤ n, (∀ i j : Fin n, i < j → j.val < k → ω j < ω i) → k ≤ permLdr ω := by
  have hle : permLdr ω ≤ n := by
    rw [permLdr_def]; exact (wordLdr_le_length ω.toWord).trans_eq ω.length_toWord
  refine ⟨hle, fun i j hij hj ↦ ?_, fun k hk hall ↦ ?_⟩
  · have hp := (List.pairwise_iff_getElem.mp (pairwise_gt_take_wordLdr ω.toWord)) i.val j.val
    have hlen : (ω.toWord.take (wordLdr ω.toWord)).length = permLdr ω := by
      rw [List.length_take, ω.length_toWord, ← permLdr_def, min_eq_left hle]
    have hgt := hp (by rw [hlen]; exact lt_trans (Fin.lt_def.mp hij) hj)
      (by rw [hlen]; exact hj) (Fin.lt_def.mp hij)
    simpa only [List.getElem_take, Equiv.Perm.getElem_toWord] using hgt
  · rw [permLdr_def]
    refine le_wordLdr_of_pairwise_gt_take (by simpa using hk) (List.pairwise_iff_getElem.mpr ?_)
    intro a b ha hb hab
    have hlen : (ω.toWord.take k).length = k := by
      rw [List.length_take, ω.length_toWord, min_eq_left hk]
    rw [hlen] at ha hb
    simpa [List.getElem_take, Equiv.Perm.getElem_toWord] using
      hall ⟨a, lt_of_lt_of_le ha hk⟩ ⟨b, lt_of_lt_of_le hb hk⟩ (Fin.mk_lt_mk.mpr hab) hb

/-- Maximal-run characterization of `permRar`: `permRar ω ≤ n` is the largest suffix length `k ≤ n`
on which `ω` is strictly increasing (`n - k ≤ i` and `i < j` imply `ω i < ω j`). -/
theorem permRar_spec (ω : Perm (Fin n)) :
    permRar ω ≤ n ∧
      (∀ i j : Fin n, n - permRar ω ≤ i.val → i < j → ω i < ω j) ∧
      ∀ k ≤ n, (∀ i j : Fin n, n - k ≤ i.val → i < j → ω i < ω j) → k ≤ permRar ω := by
  have hle : permRar ω ≤ n := by
    rw [permRar_def]; exact (wordRar_le_length ω.toWord).trans_eq ω.length_toWord
  refine ⟨hle, fun i j hi hij ↦ ?_, fun k hk hall ↦ ?_⟩
  · have hp := List.pairwise_iff_getElem.mp (pairwise_lt_drop_sub_wordRar ω.toWord)
    have hlen : (ω.toWord.drop (ω.toWord.length - wordRar ω.toWord)).length = permRar ω := by
      rw [List.length_drop, ω.length_toWord, ← permRar_def, Nat.sub_sub_self hle]
    let a := i.val - (n - permRar ω)
    let b := j.val - (n - permRar ω)
    have ha : a < (ω.toWord.drop (ω.toWord.length - wordRar ω.toWord)).length := by
      rw [hlen]; have := i.isLt; omega
    have hb : b < (ω.toWord.drop (ω.toWord.length - wordRar ω.toWord)).length := by
      rw [hlen]; have := j.isLt; omega
    have hlt := hp a b ha hb (by have := Fin.lt_def.mp hij; omega)
    simp only [List.getElem_drop, Equiv.Perm.getElem_toWord] at hlt
    have hi_val : ω.toWord.length - wordRar ω.toWord + a = i.val := by
      dsimp [a]; rw [ω.length_toWord, ← permRar_def]; omega
    have hj_val : ω.toWord.length - wordRar ω.toWord + b = j.val := by
      dsimp [b]; rw [ω.length_toWord, ← permRar_def]; omega
    have hi_eq : (⟨ω.toWord.length - wordRar ω.toWord + a, by omega⟩ : Fin n) = i :=
      Fin.ext hi_val
    have hj_eq : (⟨ω.toWord.length - wordRar ω.toWord + b, by omega⟩ : Fin n) = j :=
      Fin.ext hj_val
    rwa [hi_eq, hj_eq] at hlt
  · rw [permRar_def]
    refine le_wordRar_of_pairwise_lt_drop (by simpa using hk) (List.pairwise_iff_getElem.mpr ?_)
    intro a b ha hb hab
    have hlen : (ω.toWord.drop (ω.toWord.length - k)).length = k := by
      rw [List.length_drop, ω.length_toWord, Nat.sub_sub_self hk]
    rw [hlen] at ha hb
    let i : Fin n := ⟨n - k + a, by omega⟩
    let j : Fin n := ⟨n - k + b, by omega⟩
    simpa [List.getElem_drop, ω.length_toWord, Equiv.Perm.getElem_toWord, i, j] using
      hall i j (by dsimp [i]; omega) (Fin.mk_lt_mk.mpr (by omega))

private lemma toWord_revPerm_mul (ω : Perm (Fin n)) :
    (Fin.revPerm * ω).toWord = ω.toWord.map Fin.rev := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  rw [Equiv.Perm.getElem_toWord, List.getElem_map, Equiv.Perm.getElem_toWord]
  rfl

private theorem wordMnd_map_rev {m : ℕ} (w : List (Fin m)) :
    wordMnd (w.map Fin.rev) = wordMna w := by
  induction w using two_step_rec with
  | h0 => simp
  | h1 _ => simp
  | h2 a b xs ih_xs ih_bxs =>
    simp only [List.map_cons, wordMnd_cons_cons, Fin.rev_lt_rev, wordMna_cons_cons]
    split_ifs with hab
    · rw [ih_xs]
    · simp only [List.map_cons] at ih_bxs
      rw [ih_bxs]

private theorem wordMna_map_rev {m : ℕ} (w : List (Fin m)) :
    wordMna (w.map Fin.rev) = wordMnd w := by
  have hid : w.map (fun x ↦ x.rev.rev) = w := by
    simp [Fin.rev_rev]
  have h := wordMnd_map_rev (w.map Fin.rev)
  rw [List.map_map] at h
  change wordMnd (w.map fun x ↦ x.rev.rev) = wordMna (w.map Fin.rev) at h
  rw [hid] at h
  exact h.symm

/-- Reversal `ω * Fin.revPerm` exchanges `permMnd` and `permMna`. -/
theorem permMnd_mul_revPerm (ω : Perm (Fin n)) : permMnd (ω * Fin.revPerm) = permMna ω := by
  rw [permMnd_def, Equiv.Perm.toWord_mul_revPerm, wordMnd_reverse, permMna_def]

/-- Reversal `ω * Fin.revPerm` exchanges `permMna` and `permMnd`. -/
theorem permMna_mul_revPerm (ω : Perm (Fin n)) : permMna (ω * Fin.revPerm) = permMnd ω := by
  rw [permMna_def, Equiv.Perm.toWord_mul_revPerm, wordMna_reverse, permMnd_def]

/-- Complement `Fin.revPerm * ω` exchanges `permMnd` and `permMna`. -/
theorem permMnd_revPerm_mul (ω : Perm (Fin n)) : permMnd (Fin.revPerm * ω) = permMna ω := by
  rw [permMnd_def, toWord_revPerm_mul, wordMnd_map_rev, permMna_def]

/-- Complement `Fin.revPerm * ω` exchanges `permMna` and `permMnd`. -/
theorem permMna_revPerm_mul (ω : Perm (Fin n)) : permMna (Fin.revPerm * ω) = permMnd ω := by
  rw [permMna_def, toWord_revPerm_mul, wordMna_map_rev, permMnd_def]

/-- Reverse-complement preserves `permMnd`. -/
theorem permMnd_revComplement (ω : Perm (Fin n)) :
    permMnd (Fin.revPerm * ω * Fin.revPerm) = permMnd ω := by
  rw [permMnd_mul_revPerm, permMna_revPerm_mul]

/-- Reverse-complement preserves `permMna`. -/
theorem permMna_revComplement (ω : Perm (Fin n)) :
    permMna (Fin.revPerm * ω * Fin.revPerm) = permMna ω := by
  rw [permMna_mul_revPerm, permMnd_revPerm_mul]

end PermutationStatistics

section ReductionAndEquidistribution

/-- Reduced word `red(w)` replacing each entry of `w` by its $0$-based rank among all entries of
`w`. -/
def redWord {α : Type*} [LinearOrder α] (w : List α) : List (Fin w.length) :=
  (List.finRange w.length).map fun i ↦
    ⟨(Finset.univ.filter fun j : Fin w.length ↦ w[j] < w[i]).card, by
      have hlt : (Finset.univ.filter fun j : Fin w.length ↦ w[j] < w[i]).card <
          (Finset.univ : Finset (Fin w.length)).card :=
        Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦
          lt_irrefl (w[i]) (Finset.mem_filter.mp (hsub (Finset.mem_univ i))).2⟩
      simpa using hlt⟩

@[simp] theorem length_redWord {α : Type*} [LinearOrder α] (w : List α) :
    (redWord w).length = w.length := by
  simp [redWord]

/-- For any word `w`, `redWord w` is order-isomorphic to `w`. -/
theorem isOrderIsomorphic_redWord {α : Type*} [LinearOrder α] (w : List α) :
    IsOrderIsomorphic (fun i : Fin w.length ↦ (redWord w)[i.val]'(by simp))
      (fun i : Fin w.length ↦ w[i.val]) := by
  rw [isOrderIsomorphic_def]
  intro i j
  simp only [redWord, List.getElem_map, List.getElem_finRange, Fin.mk_lt_mk]
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · by_contra hle
    have hji : w[j.val] ≤ w[i.val] := not_lt.mp hle
    have hsub : (Finset.univ.filter fun k : Fin w.length ↦ w[k] < w[j]) ⊆
        Finset.univ.filter fun k : Fin w.length ↦ w[k] < w[i] := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact lt_of_lt_of_le hk hji
    exact not_lt_of_ge (Finset.card_le_card hsub) hlt
  · refine Finset.card_lt_card ⟨fun k hk ↦ ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact lt_trans hk hlt
    · rw [Finset.not_subset]
      refine ⟨i, by simp [hlt], by simp⟩

/-- Two $k$-tuples of statistics `s, s' : α → Fin k → ℕ` are equidistributed over `S : Finset α`
when they induce identical multisets of value tuples on `S`. -/
def Equidistributed {α : Type*} {k : ℕ} (S : Finset α) (s s' : α → Fin k → ℕ) : Prop :=
  S.val.map s = S.val.map s'

/-- Definitional characterization of `Equidistributed`. -/
theorem equidistributed_def {α : Type*} {k : ℕ} (S : Finset α) (s s' : α → Fin k → ℕ) :
    Equidistributed S s s' ↔ S.val.map s = S.val.map s' := by
  unfold Equidistributed; rfl

/-- Equidistribution implies equal fiber cardinalities for every target tuple `v : Fin k → ℕ`. -/
theorem Equidistributed.card_filter_eq {α : Type*} {k : ℕ} {S : Finset α}
    {s s' : α → Fin k → ℕ} (h : Equidistributed S s s') (v : Fin k → ℕ) :
    (S.filter fun a ↦ s a = v).card = (S.filter fun a ↦ s' a = v).card := by
  classical
  have hc := congrArg (Multiset.count v) h
  rw [Multiset.count_map, Multiset.count_map] at hc
  simpa only [Finset.card_def, Finset.filter_val, eq_comm] using hc

/-- Two $k$-tuples of statistics are equidistributed over `S` if and only if they have equal fiber
cardinalities on `S` for every target tuple `v : Fin k → ℕ`. -/
theorem equidistributed_iff_card_filter_eq {α : Type*} {k : ℕ} (S : Finset α)
    (s s' : α → Fin k → ℕ) :
    Equidistributed S s s' ↔
      ∀ v : Fin k → ℕ, (S.filter fun a ↦ s a = v).card = (S.filter fun a ↦ s' a = v).card := by
  classical
  refine ⟨fun h v ↦ h.card_filter_eq v, fun hall ↦ ?_⟩
  rw [equidistributed_def, Multiset.ext]
  intro v
  have hv := hall v
  rw [Multiset.count_map, Multiset.count_map]
  simpa only [Finset.card_def, Finset.filter_val, eq_comm] using hv

/-- Equidistribution implies the multivariate generating polynomial identity
$\sum_{a \in S} \prod_i t_i^{s_i(a)} = \sum_{a \in S} \prod_i t_i^{s'_i(a)}$ over any
commutative semiring `R`. -/
theorem Equidistributed.sum_prod_pow_eq {α R : Type*} [CommSemiring R] {k : ℕ}
    {S : Finset α} {s s' : α → Fin k → ℕ} (h : Equidistributed S s s') (t : Fin k → R) :
    ∑ a ∈ S, ∏ i : Fin k, t i ^ s a i = ∑ a ∈ S, ∏ i : Fin k, t i ^ s' a i := by
  have hs := congrArg (fun m : Multiset (Fin k → ℕ) ↦ (m.map fun v ↦ ∏ i : Fin k, t i ^ v i).sum) h
  rw [Multiset.map_map, Multiset.map_map] at hs
  exact hs

/-- Any bijection `e : {a // a ∈ S} ≃ {a // a ∈ S}` satisfying `s' (e a) = s a` proves
`Equidistributed S s s'`. -/
theorem Equidistributed.ofBijection {α : Type*} {k : ℕ} (S : Finset α)
    (s s' : α → Fin k → ℕ) (e : {a : α // a ∈ S} ≃ {a : α // a ∈ S})
    (hstat : ∀ a : {a : α // a ∈ S}, s' (e a).1 = s a.1) :
    Equidistributed S s s' := by
  rw [equidistributed_def]
  have hattach : S.val = S.attach.val.map Subtype.val :=
    (congrArg Finset.val (Finset.attach_map_val (s := S))).symm
  conv_lhs => rw [hattach, Multiset.map_map]
  conv_rhs => rw [hattach, Multiset.map_map]
  have hmap : S.attach.val.map (fun a : {a : α // a ∈ S} ↦ s' (e a).1) =
      S.attach.val.map (fun a : {a : α // a ∈ S} ↦ s a.1) :=
    Multiset.map_congr rfl fun a _ ↦ hstat a
  have hperm_finset : S.attach.map ⟨e, e.injective⟩ = S.attach :=
    Finset.eq_of_subset_of_card_le (fun x _ ↦ Finset.mem_attach _ _) (by simp)
  have hperm : S.attach.val.map e = S.attach.val :=
    congrArg Finset.val hperm_finset
  calc
    S.attach.val.map (s ∘ Subtype.val)
      = S.attach.val.map (fun a : {a : α // a ∈ S} ↦ s' (e a).1) := hmap.symm
    _ = (S.attach.val.map e).map (s' ∘ Subtype.val) := by rw [Multiset.map_map]; rfl
    _ = S.attach.val.map (s' ∘ Subtype.val) := by rw [hperm]

end ReductionAndEquidistribution

section BenchmarkExamples

/-- Concrete word-statistic evaluations:
`des(562413) = 2`, `asc(35124) = 3`, `MND(13254) = MND(32154) = 2`, `des(32154) = 3`,
`lmin(52341) = rmax(52341) = rmin(413625) = 3`, `ldr(526341) = rar(413625) = 2`,
`MND(165243) = 2`, and `MND(6 2 1 4 3 5 10 9 8 7) = 4`. -/
theorem paper_benchmark_statistics :
    wordDes [5, 6, 2, 4, 1, 3] = 2 ∧
      wordAsc [3, 5, 1, 2, 4] = 3 ∧
      wordMnd [1, 3, 2, 5, 4] = 2 ∧
      wordMnd [3, 2, 1, 5, 4] = 2 ∧
      wordDes [1, 3, 2, 5, 4] = 2 ∧
      wordDes [3, 2, 1, 5, 4] = 3 ∧
      wordLmin [5, 2, 3, 4, 1] = 3 ∧
      wordRmax [5, 2, 3, 4, 1] = 3 ∧
      wordRmin [4, 1, 3, 6, 2, 5] = 3 ∧
      wordLdr [5, 2, 6, 3, 4, 1] = 2 ∧
      wordRar [4, 1, 3, 6, 2, 5] = 2 ∧
      wordMnd [1, 6, 5, 2, 4, 3] = 2 ∧
      wordMnd [6, 2, 1, 4, 3, 5, 10, 9, 8, 7] = 4 := by
  simp only [wordMnd_eq_greedy]
  decide

end BenchmarkExamples

end Papers.arxiv_2310_17236
end
