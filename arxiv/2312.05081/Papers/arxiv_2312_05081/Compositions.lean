module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Arndt-Carlitz
   compositions", arXiv:2312.05081 (v1), https://arxiv.org/abs/2312.05081v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Composition

import Mathlib.Data.List.Chain

/-!
# Arndt-Carlitz Compositions

Formalization of the combinatorial definitions, slice recurrences, odd-part bijection, and
small-size enumerations from Helmut Prodinger, *"Arndt-Carlitz compositions"*
(`arXiv:2312.05081v1`, Sections 1-3).

An integer composition `n = σ₁ + ... + σ_m` (represented by `c : Composition n`) is:
- **Carlitz** (`IsCarlitz`) if adjacent parts are distinct (`σ_i ≠ σ_{i+1}`),
- **Arndt** (`IsArndt`) if every odd-indexed pair satisfies `σ_{2i-1} > σ_{2i}`,
- **Arndt-Carlitz** (`IsArndtCarlitz`) if it satisfies both conditions.

We define list-level and composition-level predicates with decidable instances, partition nonempty
Arndt-Carlitz compositions by length parity (`arndtCarlitzEvenCompositions`,
`arndtCarlitzOddCompositions`) and by slice count and last part (`arndtCarlitzSliceCompositions`,
`arndtCarlitzSliceLastCompositions`), prove the slice-adding recurrence and odd-part bijection,
verify exact computable dynamic programming tables `sliceDP`, `evenDP`, `oddDP` for `n ≤ 11`,
and compute the explicit block-list sets for `n = 7` and `n = 8`.

## Main declarations

- `Papers.arxiv_2312_05081.IsCarlitzList`, `Papers.arxiv_2312_05081.IsArndtList`,
  `Papers.arxiv_2312_05081.IsArndtCarlitzList`,
  `Papers.arxiv_2312_05081.isCarlitzList_iff_forall_getElem`,
  `Papers.arxiv_2312_05081.isArndtList_concat_of_even`,
  `Papers.arxiv_2312_05081.isArndtCarlitzList_concat_of_even`.
- `Papers.arxiv_2312_05081.IsCarlitz`, `Papers.arxiv_2312_05081.IsArndt`,
  `Papers.arxiv_2312_05081.IsArndtCarlitz`,
  `Papers.arxiv_2312_05081.exists_arndt_carlitz_independence_witnesses`.
- `Papers.arxiv_2312_05081.arndtCarlitzCompositions`,
  `Papers.arxiv_2312_05081.arndtCarlitzEvenCompositions`,
  `Papers.arxiv_2312_05081.arndtCarlitzOddCompositions`,
  `Papers.arxiv_2312_05081.arndtCarlitzSliceCompositions`,
  `Papers.arxiv_2312_05081.arndtCarlitzSliceLastCompositions`.
- `Papers.arxiv_2312_05081.arndtCarlitzTotalCount`,
  `Papers.arxiv_2312_05081.arndtCarlitzEvenCount`,
  `Papers.arxiv_2312_05081.arndtCarlitzOddCount`,
  `Papers.arxiv_2312_05081.arndtCarlitzSliceCount`,
  `Papers.arxiv_2312_05081.arndtCarlitzSliceLastCount`.
- `Papers.arxiv_2312_05081.arndtCarlitzTotalCount_eq_even_add_odd`,
  `Papers.arxiv_2312_05081.arndtCarlitzTotalCount_le_two_pow`,
  `Papers.arxiv_2312_05081.three_mul_le_of_mem_arndtCarlitzSliceCompositions`,
  `Papers.arxiv_2312_05081.arndtCarlitzEvenCount_eq_sum_sliceCount`,
  `Papers.arxiv_2312_05081.arndtCarlitzSliceCount_eq_sum_last`,
  `Papers.arxiv_2312_05081.arndtCarlitzSliceLastCount_one`,
  `Papers.arxiv_2312_05081.arndtCarlitzSliceLastCount_succ`,
  `Papers.arxiv_2312_05081.arndtCarlitzOddCount_eq_sum_sliceLastCount`,
  `Papers.arxiv_2312_05081.arndtCarlitzOddCount_eq_sum_even_sub`.
- `Papers.arxiv_2312_05081.sliceDP`, `Papers.arxiv_2312_05081.evenDP`,
  `Papers.arxiv_2312_05081.oddDP`,
  `Papers.arxiv_2312_05081.arndtCarlitzEvenCount_eq_table`,
  `Papers.arxiv_2312_05081.arndtCarlitzOddCount_eq_table`,
  `Papers.arxiv_2312_05081.arndtCarlitzEvenCompositions_image_blocks_seven`,
  `Papers.arxiv_2312_05081.arndtCarlitzEvenCompositions_image_blocks_eight`,
  `Papers.arxiv_2312_05081.arndtCarlitzOddCompositions_image_blocks_eight`.

## Source correspondence

- Section 1 (definitions of Carlitz, Arndt, and Arndt-Carlitz compositions):
  `IsCarlitzList`, `IsArndtList`, `IsArndtCarlitzList`, `IsCarlitz`, `IsArndt`, `IsArndtCarlitz`,
  `arndtCarlitzCompositions`, `arndtCarlitzTotalCount`, and independence witnesses.
- Section 2 (even-part compositions, adding-a-new-slice decomposition, and `n ≤ 11` / `n = 7, 8`
  lists): `arndtCarlitzEvenCompositions`, `arndtCarlitzSliceCompositions`,
  `arndtCarlitzSliceLastCompositions`, `arndtCarlitzSliceLastCount_one`,
  `arndtCarlitzSliceLastCount_succ`, `sliceDP`, `evenDP`, `arndtCarlitzEvenCount_eq_table`,
  `arndtCarlitzEvenCompositions_image_blocks_seven`, and
  `arndtCarlitzEvenCompositions_image_blocks_eight`.
- Section 3 (odd-part compositions via appending a part distinct from the previous last part, and
  `n ≤ 11` / `n = 8` lists): `arndtCarlitzOddCompositions`,
  `arndtCarlitzOddCount_eq_sum_sliceLastCount`, `arndtCarlitzOddCount_eq_sum_even_sub`,
  `oddDP`, `arndtCarlitzOddCount_eq_table`, and
  `arndtCarlitzOddCompositions_image_blocks_eight`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_05081

/-! ### List-level predicates -/

/-- A list `l : List ℕ` satisfies the Carlitz condition if adjacent entries are distinct. -/
def IsCarlitzList (l : List ℕ) : Prop :=
  l.IsChain (· ≠ ·)

/-- Definitional equality unfolding `IsCarlitzList`. -/
theorem isCarlitzList_def (l : List ℕ) : IsCarlitzList l = l.IsChain (· ≠ ·) :=
  rfl

/-- Characterization of `IsCarlitzList` via `List.IsChain`. -/
theorem isCarlitzList_iff (l : List ℕ) : IsCarlitzList l ↔ l.IsChain (· ≠ ·) :=
  Iff.rfl

instance : DecidablePred IsCarlitzList :=
  fun l ↦ decidable_of_iff' (l.IsChain (· ≠ ·)) (isCarlitzList_iff l)

/-- Element-wise characterization of `IsCarlitzList`: consecutive entries are unequal. -/
theorem isCarlitzList_iff_forall_getElem {l : List ℕ} :
    IsCarlitzList l ↔ ∀ i (hi : i + 1 < l.length), l[i] ≠ l[i + 1] :=
  List.isChain_iff_getElem

/-- The empty list is Carlitz. -/
@[simp]
theorem isCarlitzList_nil : IsCarlitzList [] :=
  List.IsChain.nil

/-- Every singleton list is Carlitz. -/
@[simp]
theorem isCarlitzList_singleton (a : ℕ) : IsCarlitzList [a] :=
  List.IsChain.singleton a

/-- Consing two elements onto a list preserves `IsCarlitzList` iff they differ and the tail
beginning at the second element is Carlitz. -/
@[simp]
theorem isCarlitzList_cons_cons (a b : ℕ) (l : List ℕ) :
    IsCarlitzList (a :: b :: l) ↔ a ≠ b ∧ IsCarlitzList (b :: l) :=
  List.isChain_cons_cons

/-- Appending a single entry `a` at the end of `l` preserves `IsCarlitzList` iff `l` is Carlitz
and `a` differs from the last entry of `l` (if `l` is nonempty). -/
theorem isCarlitzList_concat {l : List ℕ} {a : ℕ} :
    IsCarlitzList (l.concat a) ↔ IsCarlitzList l ∧ ∀ x ∈ l.getLast?, x ≠ a := by
  rw [isCarlitzList_iff, List.concat_eq_append, List.isChain_append]
  simp [isCarlitzList_iff]

/-- Appending a pair `[i, r]` with `r < i` preserves `IsCarlitzList` iff `l` is Carlitz and `i`
differs from the last entry of `l` (if `l` is nonempty). -/
theorem isCarlitzList_append_pair {l : List ℕ} {i r : ℕ} (hri : r < i) :
    IsCarlitzList (l ++ [i, r]) ↔ IsCarlitzList l ∧ ∀ x ∈ l.getLast?, x ≠ i := by
  rw [isCarlitzList_iff, List.isChain_append]
  have hpair : List.IsChain (· ≠ ·) [i, r] :=
    List.isChain_cons_cons.mpr ⟨Nat.ne_of_gt hri, List.IsChain.singleton r⟩
  simp [isCarlitzList_iff, hpair]

/-- Every prefix of a Carlitz list is Carlitz. -/
theorem IsCarlitzList.left_of_append {l₁ l₂ : List ℕ} (h : IsCarlitzList (l₁ ++ l₂)) :
    IsCarlitzList l₁ :=
  List.IsChain.left_of_append h

/-- Dropping the last entry of a Carlitz list yields a Carlitz list. -/
theorem IsCarlitzList.dropLast {l : List ℕ} (h : IsCarlitzList l) : IsCarlitzList l.dropLast :=
  List.IsChain.dropLast h

/-- A list `l : List ℕ` satisfies the Arndt condition if `l[2 * i + 1] < l[2 * i]` for every
index `i` such that `2 * i + 1 < l.length`. -/
def IsArndtList (l : List ℕ) : Prop :=
  ∀ i (h : 2 * i + 1 < l.length), l[2 * i + 1]'h < l[2 * i]'(Nat.lt_of_succ_lt h)

/-- Definitional equality unfolding `IsArndtList`. -/
theorem isArndtList_def (l : List ℕ) :
    IsArndtList l =
      ∀ i (h : 2 * i + 1 < l.length), l[2 * i + 1]'h < l[2 * i]'(Nat.lt_of_succ_lt h) :=
  rfl

/-- Characterization of `IsArndtList`. -/
theorem isArndtList_iff (l : List ℕ) :
    IsArndtList l ↔
      ∀ i (h : 2 * i + 1 < l.length), l[2 * i + 1]'h < l[2 * i]'(Nat.lt_of_succ_lt h) :=
  Iff.rfl

/-- The empty list satisfies `IsArndtList`. -/
@[simp]
theorem isArndtList_nil : IsArndtList [] :=
  fun _ hi ↦ by simp at hi

/-- Every singleton list satisfies `IsArndtList`. -/
@[simp]
theorem isArndtList_singleton (a : ℕ) : IsArndtList [a] :=
  fun _ hi ↦ by simp at hi

/-- Consing two entries `a, b` onto `l` satisfies `IsArndtList` iff `b < a` and `IsArndtList l`. -/
@[simp]
theorem isArndtList_cons_cons (a b : ℕ) (l : List ℕ) :
    IsArndtList (a :: b :: l) ↔ b < a ∧ IsArndtList l := by
  constructor
  · intro h
    refine ⟨h 0 (by simp), fun i hi ↦ ?_⟩
    have hsucc := h (i + 1) (by simp only [List.length_cons]; omega)
    simpa [Nat.mul_add, Nat.add_assoc] using hsucc
  · rintro ⟨hba, hl⟩ i hi
    cases i with
    | zero => simpa using hba
    | succ i =>
      have hi' : 2 * i + 1 < l.length := by simp only [List.length_cons] at hi; omega
      simpa [Nat.mul_add, Nat.add_assoc] using hl i hi'

instance : DecidablePred IsArndtList
  | [] => isTrue isArndtList_nil
  | [a] => isTrue (isArndtList_singleton a)
  | a :: b :: l => go a b l
where
  go (a b : ℕ) (l : List ℕ) : Decidable (IsArndtList (a :: b :: l)) :=
    have : Decidable (IsArndtList l) := match l with
      | [] => isTrue isArndtList_nil
      | [x] => isTrue (isArndtList_singleton x)
      | x :: y :: xs => go x y xs
    decidable_of_iff' (b < a ∧ IsArndtList l) (isArndtList_cons_cons a b l)

/-- Appending a single entry `a` to an even-length list `l` preserves `IsArndtList` iff
`IsArndtList l`. -/
theorem isArndtList_concat_of_even {l : List ℕ} (hl : Even l.length) (a : ℕ) :
    IsArndtList (l.concat a) ↔ IsArndtList l := by
  rcases hl with ⟨m, hm⟩
  have hlen : l.length = 2 * m := by omega
  constructor
  · intro h i hi
    have hi' : 2 * i + 1 < (l.concat a).length := by simp only [List.length_concat]; omega
    have hlt := h i hi'
    simp only [List.concat_eq_append] at hlt
    rwa [List.getElem_append_left (by omega), List.getElem_append_left (by omega)] at hlt
  · intro h i hi
    have hi' : 2 * i + 1 < l.length := by
      rw [List.length_concat] at hi
      omega
    simp only [List.concat_eq_append]
    rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
    exact h i hi'

/-- Appending a pair `[i, r]` to an even-length list `l` satisfies `IsArndtList` iff
`IsArndtList l` and `r < i`. -/
theorem isArndtList_append_pair_of_even {l : List ℕ} (hl : Even l.length) (i r : ℕ) :
    IsArndtList (l ++ [i, r]) ↔ IsArndtList l ∧ r < i := by
  rcases hl with ⟨m, hm⟩
  have hlen : l.length = 2 * m := by omega
  constructor
  · intro h
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · have hj' : 2 * j + 1 < (l ++ [i, r]).length := by simp; omega
      have hlt := h j hj'
      rwa [List.getElem_append_left (by omega), List.getElem_append_left (by omega)] at hlt
    · have hm' : 2 * m + 1 < (l ++ [i, r]).length := by simp [hlen]
      have hlt := h m hm'
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at hlt
      simpa [hlen] using hlt
  · rintro ⟨hl', hri⟩ j hj
    simp only [List.length_append, List.length_cons, List.length_nil] at hj
    rcases lt_trichotomy j m with hjm | rfl | hjm
    · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
      exact hl' j (by omega)
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      simpa [hlen] using hri
    · omega

/-- Every prefix of an Arndt list is an Arndt list. -/
theorem IsArndtList.left_of_append {l₁ l₂ : List ℕ} (h : IsArndtList (l₁ ++ l₂)) :
    IsArndtList l₁ := by
  intro i hi
  have hi' : 2 * i + 1 < (l₁ ++ l₂).length := by simp; omega
  have hlt := h i hi'
  rwa [List.getElem_append_left (by omega), List.getElem_append_left (by omega)] at hlt

/-- A list `l : List ℕ` is Arndt-Carlitz if it satisfies both `IsCarlitzList` and `IsArndtList`. -/
def IsArndtCarlitzList (l : List ℕ) : Prop :=
  IsCarlitzList l ∧ IsArndtList l

/-- Definitional equality unfolding `IsArndtCarlitzList`. -/
theorem isArndtCarlitzList_def (l : List ℕ) :
    IsArndtCarlitzList l = (IsCarlitzList l ∧ IsArndtList l) :=
  rfl

/-- Equivalence unfolding `IsArndtCarlitzList`. -/
theorem isArndtCarlitzList_iff (l : List ℕ) :
    IsArndtCarlitzList l ↔ IsCarlitzList l ∧ IsArndtList l :=
  Iff.rfl

instance : DecidablePred IsArndtCarlitzList :=
  fun l ↦ decidable_of_iff' (IsCarlitzList l ∧ IsArndtList l) (isArndtCarlitzList_iff l)

/-- The empty list is Arndt-Carlitz. -/
@[simp]
theorem isArndtCarlitzList_nil : IsArndtCarlitzList [] :=
  ⟨isCarlitzList_nil, isArndtList_nil⟩

/-- Every singleton list is Arndt-Carlitz. -/
@[simp]
theorem isArndtCarlitzList_singleton (a : ℕ) : IsArndtCarlitzList [a] :=
  ⟨isCarlitzList_singleton a, isArndtList_singleton a⟩

/-- Appending a single entry `a` to an even-length list `l` gives an Arndt-Carlitz list iff `l`
is Arndt-Carlitz and `a` differs from the last entry of `l` (if `l` is nonempty). -/
theorem isArndtCarlitzList_concat_of_even {l : List ℕ} (hl : Even l.length) (a : ℕ) :
    IsArndtCarlitzList (l.concat a) ↔ IsArndtCarlitzList l ∧ ∀ x ∈ l.getLast?, x ≠ a := by
  rw [isArndtCarlitzList_iff, isArndtCarlitzList_iff, isCarlitzList_concat,
    isArndtList_concat_of_even hl]
  tauto

/-- Appending a pair `[i, r]` to an even-length list `l` gives an Arndt-Carlitz list iff `l` is
Arndt-Carlitz, `i` differs from the last entry of `l` (if nonempty), and `r < i`. -/
theorem isArndtCarlitzList_append_pair_of_even {l : List ℕ} (hl : Even l.length) (i r : ℕ) :
    IsArndtCarlitzList (l ++ [i, r]) ↔
      IsArndtCarlitzList l ∧ (∀ x ∈ l.getLast?, x ≠ i) ∧ r < i := by
  constructor
  · rintro ⟨hc, ha⟩
    have ha' := (isArndtList_append_pair_of_even hl i r).mp ha
    have hc' := (isCarlitzList_append_pair ha'.2).mp hc
    exact ⟨⟨hc'.1, ha'.1⟩, hc'.2, ha'.2⟩
  · rintro ⟨⟨hc, ha⟩, hlast, hri⟩
    exact ⟨(isCarlitzList_append_pair hri).mpr ⟨hc, hlast⟩,
      (isArndtList_append_pair_of_even hl i r).mpr ⟨ha, hri⟩⟩

/-- Every prefix of an Arndt-Carlitz list is Arndt-Carlitz. -/
theorem IsArndtCarlitzList.left_of_append {l₁ l₂ : List ℕ} (h : IsArndtCarlitzList (l₁ ++ l₂)) :
    IsArndtCarlitzList l₁ :=
  ⟨h.1.left_of_append, h.2.left_of_append⟩

/-! ### Composition-level predicates, witnesses, and Finsets -/

/-- A composition `c : Composition n` is Carlitz if its block list satisfies `IsCarlitzList`. -/
def IsCarlitz {n : ℕ} (c : Composition n) : Prop :=
  IsCarlitzList c.blocks

/-- Definitional equality unfolding `IsCarlitz`. -/
theorem isCarlitz_def {n : ℕ} (c : Composition n) : IsCarlitz c = IsCarlitzList c.blocks :=
  rfl

/-- Equivalence unfolding `IsCarlitz`. -/
theorem isCarlitz_iff {n : ℕ} (c : Composition n) : IsCarlitz c ↔ IsCarlitzList c.blocks :=
  Iff.rfl

instance {n : ℕ} : DecidablePred (IsCarlitz (n := n)) :=
  fun c ↦ decidable_of_iff' (IsCarlitzList c.blocks) (isCarlitz_iff c)

/-- A composition `c : Composition n` is Arndt if its block list satisfies `IsArndtList`. -/
def IsArndt {n : ℕ} (c : Composition n) : Prop :=
  IsArndtList c.blocks

/-- Definitional equality unfolding `IsArndt`. -/
theorem isArndt_def {n : ℕ} (c : Composition n) : IsArndt c = IsArndtList c.blocks :=
  rfl

/-- Equivalence unfolding `IsArndt`. -/
theorem isArndt_iff {n : ℕ} (c : Composition n) : IsArndt c ↔ IsArndtList c.blocks :=
  Iff.rfl

instance {n : ℕ} : DecidablePred (IsArndt (n := n)) :=
  fun c ↦ decidable_of_iff' (IsArndtList c.blocks) (isArndt_iff c)

/-- A composition `c : Composition n` is Arndt-Carlitz if its block list satisfies
`IsArndtCarlitzList`. -/
def IsArndtCarlitz {n : ℕ} (c : Composition n) : Prop :=
  IsArndtCarlitzList c.blocks

/-- Definitional equality unfolding `IsArndtCarlitz`. -/
theorem isArndtCarlitz_def {n : ℕ} (c : Composition n) :
    IsArndtCarlitz c = IsArndtCarlitzList c.blocks :=
  rfl

/-- Equivalence unfolding `IsArndtCarlitz` into `IsCarlitz c ∧ IsArndt c`. -/
theorem isArndtCarlitz_iff {n : ℕ} (c : Composition n) :
    IsArndtCarlitz c ↔ IsCarlitz c ∧ IsArndt c :=
  Iff.rfl

/-- Equivalence unfolding `IsArndtCarlitz` into `IsArndtCarlitzList c.blocks`. -/
theorem isArndtCarlitz_iff_blocks {n : ℕ} (c : Composition n) :
    IsArndtCarlitz c ↔ IsArndtCarlitzList c.blocks :=
  Iff.rfl

instance {n : ℕ} : DecidablePred (IsArndtCarlitz (n := n)) :=
  fun c ↦ decidable_of_iff' (IsArndtCarlitzList c.blocks) (isArndtCarlitz_iff_blocks c)

/-- Positive and negative witnesses establishing independence of the Carlitz and Arndt conditions:
`[2, 1]` is Arndt-Carlitz, `[1, 2]` is Carlitz but not Arndt, and `[2, 1, 1]` is Arndt but not
Carlitz. -/
theorem exists_arndt_carlitz_independence_witnesses :
    (∃ c : Composition 3, c.blocks = [2, 1] ∧ IsArndtCarlitz c) ∧
      (∃ c : Composition 3, c.blocks = [1, 2] ∧ IsCarlitz c ∧ ¬ IsArndt c) ∧
      (∃ c : Composition 4, c.blocks = [2, 1, 1] ∧ IsArndt c ∧ ¬ IsCarlitz c) := by
  refine ⟨⟨⟨[2, 1], by decide, by decide⟩, rfl, by decide⟩,
    ⟨⟨[1, 2], by decide, by decide⟩, rfl, by decide, by decide⟩,
    ⟨⟨[2, 1, 1], by decide, by decide⟩, rfl, by decide, by decide⟩⟩

/-- Finite set of all nonempty Arndt-Carlitz compositions of `n`. -/
def arndtCarlitzCompositions (n : ℕ) : Finset (Composition n) :=
  Finset.univ.filter fun c ↦ IsArndtCarlitz c ∧ 0 < c.length

/-- Definitional equality for `arndtCarlitzCompositions`. -/
theorem arndtCarlitzCompositions_def (n : ℕ) :
    arndtCarlitzCompositions n = Finset.univ.filter fun c ↦ IsArndtCarlitz c ∧ 0 < c.length :=
  rfl

/-- Membership characterization for `arndtCarlitzCompositions`. -/
@[simp, grind =]
theorem mem_arndtCarlitzCompositions_iff {n : ℕ} {c : Composition n} :
    c ∈ arndtCarlitzCompositions n ↔ IsArndtCarlitz c ∧ 0 < c.length := by
  simp [arndtCarlitzCompositions_def]

/-- There are no nonempty Arndt-Carlitz compositions of `0`. -/
@[simp]
theorem arndtCarlitzCompositions_zero : arndtCarlitzCompositions 0 = ∅ := by
  ext c
  simp

/-- For `0 < n`, every composition of `n` has positive length, so membership in
`arndtCarlitzCompositions n` reduces to `IsArndtCarlitz c`. -/
theorem mem_arndtCarlitzCompositions_iff_of_pos {n : ℕ} (hn : 0 < n) {c : Composition n} :
    c ∈ arndtCarlitzCompositions n ↔ IsArndtCarlitz c := by
  simp [c.length_pos_iff.mpr hn]

/-- Finite set of nonempty Arndt-Carlitz compositions of `n` with an even number of parts. -/
def arndtCarlitzEvenCompositions (n : ℕ) : Finset (Composition n) :=
  Finset.univ.filter fun c ↦ IsArndtCarlitz c ∧ Even c.length ∧ 0 < c.length

/-- Definitional equality for `arndtCarlitzEvenCompositions`. -/
theorem arndtCarlitzEvenCompositions_def (n : ℕ) :
    arndtCarlitzEvenCompositions n =
      Finset.univ.filter fun c ↦ IsArndtCarlitz c ∧ Even c.length ∧ 0 < c.length :=
  rfl

/-- Membership characterization for `arndtCarlitzEvenCompositions`. -/
@[simp, grind =]
theorem mem_arndtCarlitzEvenCompositions_iff {n : ℕ} {c : Composition n} :
    c ∈ arndtCarlitzEvenCompositions n ↔ IsArndtCarlitz c ∧ Even c.length ∧ 0 < c.length := by
  simp [arndtCarlitzEvenCompositions_def]

/-- Finite set of Arndt-Carlitz compositions of `n` with an odd number of parts. -/
def arndtCarlitzOddCompositions (n : ℕ) : Finset (Composition n) :=
  Finset.univ.filter fun c ↦ IsArndtCarlitz c ∧ Odd c.length

/-- Definitional equality for `arndtCarlitzOddCompositions`. -/
theorem arndtCarlitzOddCompositions_def (n : ℕ) :
    arndtCarlitzOddCompositions n = Finset.univ.filter fun c ↦ IsArndtCarlitz c ∧ Odd c.length :=
  rfl

/-- Membership characterization for `arndtCarlitzOddCompositions`. -/
@[simp, grind =]
theorem mem_arndtCarlitzOddCompositions_iff {n : ℕ} {c : Composition n} :
    c ∈ arndtCarlitzOddCompositions n ↔ IsArndtCarlitz c ∧ Odd c.length := by
  simp [arndtCarlitzOddCompositions_def]

/-- Finite set of Arndt-Carlitz compositions of `n` having `2 * k` parts (`k` slices). -/
def arndtCarlitzSliceCompositions (k n : ℕ) : Finset (Composition n) :=
  Finset.univ.filter fun c ↦ IsArndtCarlitz c ∧ c.length = 2 * k

/-- Definitional equality for `arndtCarlitzSliceCompositions`. -/
theorem arndtCarlitzSliceCompositions_def (k n : ℕ) :
    arndtCarlitzSliceCompositions k n =
      Finset.univ.filter fun c ↦ IsArndtCarlitz c ∧ c.length = 2 * k :=
  rfl

/-- Membership characterization for `arndtCarlitzSliceCompositions`. -/
@[simp, grind =]
theorem mem_arndtCarlitzSliceCompositions_iff {k n : ℕ} {c : Composition n} :
    c ∈ arndtCarlitzSliceCompositions k n ↔ IsArndtCarlitz c ∧ c.length = 2 * k := by
  simp [arndtCarlitzSliceCompositions_def]

/-- Finite set of Arndt-Carlitz compositions of `n` having `2 * k` parts and last part `j`. -/
def arndtCarlitzSliceLastCompositions (k n j : ℕ) : Finset (Composition n) :=
  (arndtCarlitzSliceCompositions k n).filter fun c ↦ c.blocks.getLast? = some j

/-- Definitional equality for `arndtCarlitzSliceLastCompositions`. -/
theorem arndtCarlitzSliceLastCompositions_def (k n j : ℕ) :
    arndtCarlitzSliceLastCompositions k n j =
      (arndtCarlitzSliceCompositions k n).filter fun c ↦ c.blocks.getLast? = some j :=
  rfl

/-- Membership characterization for `arndtCarlitzSliceLastCompositions`. -/
@[simp, grind =]
theorem mem_arndtCarlitzSliceLastCompositions_iff {k n j : ℕ} {c : Composition n} :
    c ∈ arndtCarlitzSliceLastCompositions k n j ↔
      IsArndtCarlitz c ∧ c.length = 2 * k ∧ c.blocks.getLast? = some j := by
  simp [arndtCarlitzSliceLastCompositions_def, and_assoc]

/-- Total number of nonempty Arndt-Carlitz compositions of `n`. -/
def arndtCarlitzTotalCount (n : ℕ) : ℕ :=
  (arndtCarlitzCompositions n).card

/-- Definitional equality for `arndtCarlitzTotalCount`. -/
theorem arndtCarlitzTotalCount_def (n : ℕ) :
    arndtCarlitzTotalCount n = (arndtCarlitzCompositions n).card :=
  rfl

/-- Number of nonempty Arndt-Carlitz compositions of `n` with an even number of parts. -/
def arndtCarlitzEvenCount (n : ℕ) : ℕ :=
  (arndtCarlitzEvenCompositions n).card

/-- Definitional equality for `arndtCarlitzEvenCount`. -/
theorem arndtCarlitzEvenCount_def (n : ℕ) :
    arndtCarlitzEvenCount n = (arndtCarlitzEvenCompositions n).card :=
  rfl

/-- Number of Arndt-Carlitz compositions of `n` with an odd number of parts. -/
def arndtCarlitzOddCount (n : ℕ) : ℕ :=
  (arndtCarlitzOddCompositions n).card

/-- Definitional equality for `arndtCarlitzOddCount`. -/
theorem arndtCarlitzOddCount_def (n : ℕ) :
    arndtCarlitzOddCount n = (arndtCarlitzOddCompositions n).card :=
  rfl

/-- Number of Arndt-Carlitz compositions of `n` having `2 * k` parts. -/
def arndtCarlitzSliceCount (k n : ℕ) : ℕ :=
  (arndtCarlitzSliceCompositions k n).card

/-- Definitional equality for `arndtCarlitzSliceCount`. -/
theorem arndtCarlitzSliceCount_def (k n : ℕ) :
    arndtCarlitzSliceCount k n = (arndtCarlitzSliceCompositions k n).card :=
  rfl

/-- Number of Arndt-Carlitz compositions of `n` having `2 * k` parts and last part `j`. -/
def arndtCarlitzSliceLastCount (k n j : ℕ) : ℕ :=
  (arndtCarlitzSliceLastCompositions k n j).card

/-- Definitional equality for `arndtCarlitzSliceLastCount`. -/
theorem arndtCarlitzSliceLastCount_def (k n j : ℕ) :
    arndtCarlitzSliceLastCount k n j = (arndtCarlitzSliceLastCompositions k n j).card :=
  rfl

/-! ### Structural lemmas, bounds, and partitions -/

/-- Nonempty Arndt-Carlitz compositions partition into even-length and odd-length subsets. -/
theorem arndtCarlitzCompositions_eq_even_union_odd (n : ℕ) :
    arndtCarlitzCompositions n =
      arndtCarlitzEvenCompositions n ∪ arndtCarlitzOddCompositions n := by
  ext c
  simp only [mem_arndtCarlitzCompositions_iff, Finset.mem_union,
    mem_arndtCarlitzEvenCompositions_iff, mem_arndtCarlitzOddCompositions_iff]
  constructor
  · rintro ⟨hc, hpos⟩
    rcases Nat.even_or_odd c.length with heven | hodd
    · exact Or.inl ⟨hc, heven, hpos⟩
    · exact Or.inr ⟨hc, hodd⟩
  · rintro (⟨hc, _, hpos⟩ | ⟨hc, hodd⟩)
    · exact ⟨hc, hpos⟩
    · refine ⟨hc, Nat.pos_of_ne_zero fun h0 ↦ ?_⟩
      rw [h0] at hodd
      exact Nat.not_odd_zero hodd

/-- Even-length and odd-length Arndt-Carlitz compositions are disjoint. -/
theorem disjoint_arndtCarlitzEvenCompositions_oddCompositions (n : ℕ) :
    Disjoint (arndtCarlitzEvenCompositions n) (arndtCarlitzOddCompositions n) := by
  refine Finset.disjoint_left.mpr fun c heven hodd ↦ ?_
  rw [mem_arndtCarlitzEvenCompositions_iff] at heven
  rw [mem_arndtCarlitzOddCompositions_iff] at hodd
  exact (Nat.not_odd_iff_even.mpr heven.2.1) hodd.2

/-- Total count equals the sum of even-length and odd-length counts. -/
theorem arndtCarlitzTotalCount_eq_even_add_odd (n : ℕ) :
    arndtCarlitzTotalCount n = arndtCarlitzEvenCount n + arndtCarlitzOddCount n := by
  rw [arndtCarlitzTotalCount_def, arndtCarlitzEvenCount_def, arndtCarlitzOddCount_def,
    arndtCarlitzCompositions_eq_even_union_odd,
    Finset.card_union_of_disjoint (disjoint_arndtCarlitzEvenCompositions_oddCompositions n)]

private theorem card_le_two_pow_of_subset_univ {n : ℕ} (s : Finset (Composition n)) :
    s.card ≤ 2 ^ n := by
  calc
    s.card ≤ (Finset.univ : Finset (Composition n)).card := Finset.card_le_univ s
    _ = Fintype.card (Composition n) := Finset.card_univ
    _ = 2 ^ (n - 1) := composition_card n
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.sub_le n 1)

/-- Upper bound `arndtCarlitzEvenCount n ≤ 2 ^ n`. -/
theorem arndtCarlitzEvenCount_le_two_pow (n : ℕ) : arndtCarlitzEvenCount n ≤ 2 ^ n :=
  card_le_two_pow_of_subset_univ _

/-- Upper bound `arndtCarlitzOddCount n ≤ 2 ^ n`. -/
theorem arndtCarlitzOddCount_le_two_pow (n : ℕ) : arndtCarlitzOddCount n ≤ 2 ^ n :=
  card_le_two_pow_of_subset_univ _

/-- Upper bound `arndtCarlitzTotalCount n ≤ 2 ^ n`. -/
theorem arndtCarlitzTotalCount_le_two_pow (n : ℕ) : arndtCarlitzTotalCount n ≤ 2 ^ n :=
  card_le_two_pow_of_subset_univ _

private theorem three_mul_le_sum_of_isArndtList :
    ∀ {k : ℕ} {l : List ℕ},
      (∀ x ∈ l, 1 ≤ x) → IsArndtList l → l.length = 2 * k → 3 * k ≤ l.sum
  | 0, _, _, _, _ => by simp
  | k + 1, l, hpos, ha, hlen => by
    rcases l with _ | ⟨a, _ | ⟨b, l'⟩⟩
    · simp at hlen
    · simp at hlen; omega
    · simp only [isArndtList_cons_cons] at ha
      have hb : 1 ≤ b := hpos b (by simp)
      have ha_ge : 2 ≤ a := by omega
      have hpos' : ∀ x ∈ l', 1 ≤ x := fun x hx ↦ hpos x (by simp [hx])
      have hlen' : l'.length = 2 * k := by simp at hlen; omega
      have ih := three_mul_le_sum_of_isArndtList hpos' ha.2 hlen'
      simp only [List.sum_cons]
      omega

/-- Every Arndt-Carlitz composition of `n` with `2 * k` parts satisfies `3 * k ≤ n`. -/
theorem three_mul_le_of_mem_arndtCarlitzSliceCompositions {k n : ℕ} {c : Composition n}
    (hc : c ∈ arndtCarlitzSliceCompositions k n) : 3 * k ≤ n := by
  rw [mem_arndtCarlitzSliceCompositions_iff] at hc
  have h := three_mul_le_sum_of_isArndtList
    (fun _ hx ↦ c.one_le_blocks hx) hc.1.2 hc.2
  rwa [c.blocks_sum] at h

/-- There are no Arndt-Carlitz compositions of `n` with `2 * k` parts when `n < 3 * k`. -/
theorem arndtCarlitzSliceCompositions_eq_empty_of_lt {k n : ℕ} (hn : n < 3 * k) :
    arndtCarlitzSliceCompositions k n = ∅ := by
  ext c
  simp only [Finset.notMem_empty, iff_false]
  intro hc
  have hle := three_mul_le_of_mem_arndtCarlitzSliceCompositions hc
  omega

/-- For `n < 3 * k`, `arndtCarlitzSliceCount k n = 0`. -/
theorem arndtCarlitzSliceCount_eq_zero_of_lt {k n : ℕ} (hn : n < 3 * k) :
    arndtCarlitzSliceCount k n = 0 := by
  rw [arndtCarlitzSliceCount_def, arndtCarlitzSliceCompositions_eq_empty_of_lt hn,
    Finset.card_empty]

/-- If `j = 0`, `n < 3 * k`, or `n < j`, then `arndtCarlitzSliceLastCompositions k n j = ∅`. -/
theorem arndtCarlitzSliceLastCompositions_eq_empty_of_invalid {k n j : ℕ}
    (h : j = 0 ∨ n < 3 * k ∨ n < j) :
    arndtCarlitzSliceLastCompositions k n j = ∅ := by
  ext c
  simp only [Finset.notMem_empty, iff_false, mem_arndtCarlitzSliceLastCompositions_iff]
  rintro ⟨hac, hlen, hlast⟩
  have hjmem : j ∈ c.blocks := List.mem_of_getLast? hlast
  have hj1 : 1 ≤ j := c.one_le_blocks hjmem
  have hjn : j ≤ n := c.blocks_le hjmem
  have h3k : 3 * k ≤ n :=
    three_mul_le_of_mem_arndtCarlitzSliceCompositions
      (mem_arndtCarlitzSliceCompositions_iff.mpr ⟨hac, hlen⟩)
  omega

/-- If `j = 0`, `n < 3 * k`, or `n < j`, then `arndtCarlitzSliceLastCount k n j = 0`. -/
theorem arndtCarlitzSliceLastCount_eq_zero_of_invalid {k n j : ℕ}
    (h : j = 0 ∨ n < 3 * k ∨ n < j) :
    arndtCarlitzSliceLastCount k n j = 0 := by
  rw [arndtCarlitzSliceLastCount_def, arndtCarlitzSliceLastCompositions_eq_empty_of_invalid h,
    Finset.card_empty]

/-- Partitioning even-length Arndt-Carlitz compositions by the number of slices `k ∈ [1, n]`. -/
theorem arndtCarlitzEvenCount_eq_sum_sliceCount (n : ℕ) :
    arndtCarlitzEvenCount n = ∑ k ∈ Finset.Icc 1 n, arndtCarlitzSliceCount k n := by
  have hpart : arndtCarlitzEvenCompositions n =
      (Finset.Icc 1 n).biUnion fun k ↦ arndtCarlitzSliceCompositions k n := by
    ext c
    simp only [mem_arndtCarlitzEvenCompositions_iff, Finset.mem_biUnion, Finset.mem_Icc,
      mem_arndtCarlitzSliceCompositions_iff]
    constructor
    · rintro ⟨hc, ⟨k, hk⟩, hpos⟩
      have hlen : c.length = 2 * k := by omega
      have h3k : 3 * k ≤ n :=
        three_mul_le_of_mem_arndtCarlitzSliceCompositions
          (mem_arndtCarlitzSliceCompositions_iff.mpr ⟨hc, hlen⟩)
      exact ⟨k, ⟨by omega, by omega⟩, hc, hlen⟩
    · rintro ⟨k, ⟨hk1, _⟩, hc, hlen⟩
      exact ⟨hc, ⟨k, by omega⟩, by omega⟩
  rw [arndtCarlitzEvenCount_def, hpart, Finset.card_biUnion]
  · rfl
  · intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr fun c h₁ h₂ ↦ ?_
    rw [mem_arndtCarlitzSliceCompositions_iff] at h₁ h₂
    omega

/-- Partitioning `arndtCarlitzSliceCount k n` by the last part `j ∈ [1, n]` when `1 ≤ k`. -/
theorem arndtCarlitzSliceCount_eq_sum_last {k n : ℕ} (hk : 1 ≤ k) :
    arndtCarlitzSliceCount k n = ∑ j ∈ Finset.Icc 1 n, arndtCarlitzSliceLastCount k n j := by
  have hpart : arndtCarlitzSliceCompositions k n =
      (Finset.Icc 1 n).biUnion fun j ↦ arndtCarlitzSliceLastCompositions k n j := by
    ext c
    simp only [mem_arndtCarlitzSliceCompositions_iff, Finset.mem_biUnion, Finset.mem_Icc,
      mem_arndtCarlitzSliceLastCompositions_iff]
    constructor
    · rintro ⟨hc, hlen⟩
      have hne : c.blocks ≠ [] := by
        intro hnil
        have hlen' : c.blocks.length = 2 * k := hlen
        simp [hnil] at hlen'
        omega
      rcases List.eq_nil_or_concat c.blocks with hnil | ⟨_, j, hj⟩
      · exact absurd hnil hne
      have hjlast : c.blocks.getLast? = some j := by simp [hj]
      have hjmem : j ∈ c.blocks := by simp [hj]
      exact ⟨j, ⟨c.one_le_blocks hjmem, c.blocks_le hjmem⟩, hc, hlen, hjlast⟩
    · rintro ⟨j, _, hc, hlen, _⟩
      exact ⟨hc, hlen⟩
  rw [arndtCarlitzSliceCount_def, hpart, Finset.card_biUnion]
  · rfl
  · intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun c h₁ h₂ ↦ ?_
    rw [mem_arndtCarlitzSliceLastCompositions_iff] at h₁ h₂
    have heq : some j₁ = some j₂ := h₁.2.2.symm.trans h₂.2.2
    exact hne (Option.some.inj heq)

/-- Double-sum decomposition of `arndtCarlitzEvenCount n` over slices `k` and last parts `j`. -/
theorem arndtCarlitzEvenCount_eq_sum_sum_last (n : ℕ) :
    arndtCarlitzEvenCount n =
      ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, arndtCarlitzSliceLastCount k n j := by
  rw [arndtCarlitzEvenCount_eq_sum_sliceCount]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  exact arndtCarlitzSliceCount_eq_sum_last hk.1

/-! ### Base cases and slice-adding recurrence -/

/-- For `0 < n`, there are no Arndt-Carlitz compositions of length `0`. -/
theorem arndtCarlitzSliceCompositions_zero_of_pos {n : ℕ} (hn : 0 < n) :
    arndtCarlitzSliceCompositions 0 n = ∅ := by
  ext c
  simp only [Finset.notMem_empty, iff_false, mem_arndtCarlitzSliceCompositions_iff, mul_zero]
  rintro ⟨_, hlen⟩
  have hpos := c.length_pos_iff.mpr hn
  omega

/-- For every `n` and `j`, `arndtCarlitzSliceLastCompositions 0 n j = ∅`. -/
@[simp]
theorem arndtCarlitzSliceLastCompositions_zero (n j : ℕ) :
    arndtCarlitzSliceLastCompositions 0 n j = ∅ := by
  ext c
  simp only [Finset.notMem_empty, iff_false, mem_arndtCarlitzSliceLastCompositions_iff, mul_zero]
  rintro ⟨_, hlen, hlast⟩
  have hnil : c.blocks = [] := List.length_eq_zero_iff.mp hlen
  simp [hnil] at hlast

/-- For every `n` and `j`, `arndtCarlitzSliceLastCount 0 n j = 0`. -/
@[simp]
theorem arndtCarlitzSliceLastCount_zero (n j : ℕ) : arndtCarlitzSliceLastCount 0 n j = 0 := by
  rw [arndtCarlitzSliceLastCount_def, arndtCarlitzSliceLastCompositions_zero, Finset.card_empty]

/-- Partitioning `arndtCarlitzSliceCount k n` by the last part `j ∈ [1, n]` when `1 ≤ n`. -/
theorem arndtCarlitzSliceCount_eq_sum_last_of_pos {k n : ℕ} (hn : 1 ≤ n) :
    arndtCarlitzSliceCount k n = ∑ j ∈ Finset.Icc 1 n, arndtCarlitzSliceLastCount k n j := by
  cases k with
  | zero =>
    rw [arndtCarlitzSliceCount_def, arndtCarlitzSliceCompositions_zero_of_pos hn,
      Finset.card_empty]
    simp
  | succ k => exact arndtCarlitzSliceCount_eq_sum_last (Nat.succ_pos k)

/-- Base case `k = 1`: `arndtCarlitzSliceLastCount 1 n j = 1` iff `1 ≤ j` and `2 * j < n`
(corresponding to the unique two-part composition `[n - j, j]`), and `0` otherwise. -/
theorem arndtCarlitzSliceLastCount_one (n j : ℕ) :
    arndtCarlitzSliceLastCount 1 n j = if 1 ≤ j ∧ 2 * j < n then 1 else 0 := by
  rw [arndtCarlitzSliceLastCount_def]
  split_ifs with h
  · rcases h with ⟨hj1, h2j⟩
    let c₀ : Composition n :=
      ⟨[n - j, j],
        fun {x} hx ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> omega,
        by simp; omega⟩
    have hsingle : arndtCarlitzSliceLastCompositions 1 n j = {c₀} := by
      ext c
      simp only [mem_arndtCarlitzSliceLastCompositions_iff, Finset.mem_singleton, mul_one]
      constructor
      · rintro ⟨hc, hlen, hlast⟩
        rcases List.length_eq_two.mp hlen with ⟨a, b, hab⟩
        have hsum := c.blocks_sum
        rw [hab] at hlast hsum
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
        rcases hlast.symm with rfl
        simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
        ext1
        rw [hab]
        change [a, j] = [n - j, j]
        congr 1
        omega
      · rintro rfl
        refine ⟨⟨?_, ?_⟩, rfl, rfl⟩
        · simp [c₀, isCarlitzList_cons_cons]; omega
        · simp [c₀, isArndtList_cons_cons]; omega
    rw [hsingle, Finset.card_singleton]
  · have hempty : arndtCarlitzSliceLastCompositions 1 n j = ∅ := by
      ext c
      simp only [Finset.notMem_empty, iff_false, mem_arndtCarlitzSliceLastCompositions_iff, mul_one]
      rintro ⟨hc, hlen, hlast⟩
      rcases List.length_eq_two.mp hlen with ⟨a, b, hab⟩
      have hsum := c.blocks_sum
      have harndt := hc.2
      have hb_mem : b ∈ c.blocks := by rw [hab]; simp
      have hb1 : 1 ≤ b := c.one_le_blocks hb_mem
      rw [hab] at hlast hsum harndt
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
      rcases hlast.symm with rfl
      simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
      simp only [isArndtList_cons_cons, isArndtList_nil, and_true] at harndt
      omega
    rw [hempty, Finset.card_empty]

private theorem eq_append_pair_of_length_eq {l : List ℕ} {m : ℕ} (hl : l.length = m + 2) :
    ∃ L i r, l = L ++ [i, r] ∧ L.length = m := by
  rcases List.eq_nil_or_concat l with rfl | ⟨l₁, r, rfl⟩
  · simp at hl
  · have hl₁ : l₁.length = m + 1 := by simp at hl; omega
    rcases List.eq_nil_or_concat l₁ with rfl | ⟨L, i, rfl⟩
    · simp at hl₁
    · refine ⟨L, i, r, ?_, by simp at hl₁; omega⟩
      simp [List.concat_eq_append, List.append_assoc]

private theorem exists_slice_prefix_of_succ {k n r : ℕ} (hk : 1 ≤ k) {c : Composition n}
    (hc : c ∈ arndtCarlitzSliceLastCompositions (k + 1) n r) :
    ∃ i ∈ Finset.Icc (r + 1) n,
      ∃ j ∈ (Finset.Icc 1 (n - (i + r))).filter (· ≠ i),
        ∃ cL ∈ arndtCarlitzSliceLastCompositions k (n - (i + r)) j,
          c.blocks = cL.blocks ++ [i, r] := by
  rw [mem_arndtCarlitzSliceLastCompositions_iff] at hc
  rcases hc with ⟨hac, hlen, hlast⟩
  have hlen2 : c.blocks.length = 2 * k + 2 := by rw [Composition.blocks_length, hlen]; omega
  obtain ⟨L, i, r', hblocks, hLlen⟩ := eq_append_pair_of_length_eq hlen2
  have hr_eq : r' = r := by
    rw [hblocks, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast
    simpa using hlast
  rcases hr_eq.symm with rfl
  have hLeven : Even L.length := ⟨k, by omega⟩
  have hac_unfold : IsArndtCarlitzList (L ++ [i, r]) := hblocks ▸ hac
  have hparts := (isArndtCarlitzList_append_pair_of_even hLeven i r).mp hac_unfold
  have hLpos : ∀ x ∈ L, 0 < x := fun x hx ↦ c.blocks_pos (by rw [hblocks]; simp [hx])
  have hipos : 0 < i := c.blocks_pos (by rw [hblocks]; simp)
  have hrpos : 0 < r := c.blocks_pos (by rw [hblocks]; simp)
  have hsum : L.sum + (i + r) = n := by
    have := c.blocks_sum
    rw [hblocks] at this
    simpa [List.sum_append, Nat.add_assoc] using this
  have hLsum : L.sum = n - (i + r) := by omega
  have hLne : L ≠ [] := by
    intro hnil
    simp [hnil] at hLlen
    omega
  rcases List.eq_nil_or_concat L with rfl | ⟨L', j, hLj⟩
  · exact absurd rfl hLne
  have hj : L.getLast? = some j := by simp [hLj]
  have hjmem : j ∈ L := by simp [hLj]
  have hj1 : 1 ≤ j := hLpos j hjmem
  have hjle : j ≤ n - (i + r) := by
    rw [← hLsum]
    exact List.le_sum_of_mem hjmem
  have hjnei : j ≠ i := hparts.2.1 j hj
  let cL : Composition (n - (i + r)) := ⟨L, fun hx ↦ hLpos _ hx, hLsum⟩
  refine ⟨i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
    j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hjle⟩, hjnei⟩,
    cL, mem_arndtCarlitzSliceLastCompositions_iff.mpr ⟨hparts.1, hLlen, hj⟩, hblocks⟩

/-- Adding-a-new-slice recurrence for `k ≥ 1`: appending a slice `[i, r]` (`r < i`, `i ≠ j`)
to a `2 * k`-part composition ending in `j` gives a bijection onto `(2 * (k + 1))`-part
compositions ending in `r`. -/
theorem arndtCarlitzSliceLastCount_succ {k : ℕ} (hk : 1 ≤ k) (n r : ℕ) :
    arndtCarlitzSliceLastCount (k + 1) n r =
      if 1 ≤ r then
        ∑ i ∈ Finset.Icc (r + 1) n,
          ∑ j ∈ (Finset.Icc 1 (n - (i + r))).filter (· ≠ i),
            arndtCarlitzSliceLastCount k (n - (i + r)) j
      else 0 := by
  split_ifs with hr
  · let T :=
      (Finset.Icc (r + 1) n).sigma fun i ↦
        ((Finset.Icc 1 (n - (i + r))).filter (· ≠ i)).sigma fun j ↦
          arndtCarlitzSliceLastCompositions k (n - (i + r)) j
    have hTcard :
        T.card =
          ∑ i ∈ Finset.Icc (r + 1) n,
            ∑ j ∈ (Finset.Icc 1 (n - (i + r))).filter (· ≠ i),
              arndtCarlitzSliceLastCount k (n - (i + r)) j := by
      simp only [T, Finset.card_sigma, arndtCarlitzSliceLastCount_def]
    rw [arndtCarlitzSliceLastCount_def, ← hTcard]
    symm
    refine Finset.card_bij
      (fun p hp ↦
        ⟨p.2.2.blocks ++ [p.1, r],
          fun {x} hx ↦ by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
            simp only [T, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at hp
            rcases hx with hx | rfl | rfl
            · exact p.2.2.blocks_pos hx
            · omega
            · omega,
          by
            simp only [T, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter,
              mem_arndtCarlitzSliceLastCompositions_iff] at hp
            have hle : p.1 + r ≤ n := by omega
            simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero,
              Composition.blocks_sum]
            omega⟩)
      (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
      (fun c hc ↦ ?_)
    · simp only [T, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter,
        mem_arndtCarlitzSliceLastCompositions_iff] at hp
      rcases hp with ⟨⟨hri, _⟩, ⟨⟨_, _⟩, hjnei⟩, ⟨hac, hlen, hlast⟩⟩
      have hlen' : p.2.2.blocks.length = 2 * k := hlen
      have hLeven : Even p.2.2.blocks.length := ⟨k, by omega⟩
      have hlast_ne : ∀ x ∈ p.2.2.blocks.getLast?, x ≠ p.1 := by
        intro x hx
        rw [hlast] at hx
        simpa using (Option.some.inj hx) ▸ hjnei
      refine mem_arndtCarlitzSliceLastCompositions_iff.mpr ⟨?_, ?_, ?_⟩
      · exact (isArndtCarlitzList_append_pair_of_even hLeven p.1 r).mpr ⟨hac, hlast_ne, by omega⟩
      · simp only [Composition.length, List.length_append, List.length_cons, List.length_nil]
        omega
      · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        simp
    · rcases p₁ with ⟨i₁, j₁, c₁⟩
      rcases p₂ with ⟨i₂, j₂, c₂⟩
      have hblocks : c₁.blocks ++ [i₁, r] = c₂.blocks ++ [i₂, r] :=
        congrArg Composition.blocks heq
      have hrev := congrArg List.reverse hblocks
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append] at hrev
      have hi : i₁ = i₂ := (List.cons.inj (List.cons.inj hrev).2).1
      have hcblocks : c₁.blocks = c₂.blocks :=
        List.reverse_injective (List.cons.inj (List.cons.inj hrev).2).2
      subst hi
      have hc : c₁ = c₂ := Composition.ext hcblocks
      subst hc
      simp only [T, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter,
        mem_arndtCarlitzSliceLastCompositions_iff] at hp₁ hp₂
      have hj : j₁ = j₂ := Option.some.inj (hp₁.2.2.2.2.symm.trans hp₂.2.2.2.2)
      subst hj
      rfl
    · obtain ⟨i, hi, j, hj, cL, hcL, hblocks⟩ := exists_slice_prefix_of_succ hk hc
      refine ⟨⟨i, j, cL⟩, Finset.mem_sigma.mpr ⟨hi, Finset.mem_sigma.mpr ⟨hj, hcL⟩⟩, ?_⟩
      exact Composition.ext hblocks.symm
  · have hr0 : r = 0 := by omega
    exact arndtCarlitzSliceLastCount_eq_zero_of_invalid (Or.inl hr0)

/-! ### Odd-part bijection -/

private theorem exists_odd_prefix_of_three_le {n : ℕ} {c : Composition n}
    (hc : c ∈ arndtCarlitzOddCompositions n) (h3 : 3 ≤ c.length) :
    ∃ a ∈ Finset.Icc 1 n,
      ∃ k ∈ Finset.Icc 1 (n - a),
        ∃ j ∈ (Finset.Icc 1 (n - a)).filter (· ≠ a),
          ∃ cL ∈ arndtCarlitzSliceLastCompositions k (n - a) j,
            c.blocks = cL.blocks.concat a := by
  rw [mem_arndtCarlitzOddCompositions_iff] at hc
  rcases hc with ⟨hac, k, hk⟩
  have hk1 : 1 ≤ k := by omega
  rcases List.eq_nil_or_concat c.blocks with hnil | ⟨L, a, hblocks⟩
  · simp [Composition.length, hnil] at hk
  · have hLlen : L.length = 2 * k := by
      have := congrArg List.length hblocks
      simp only [List.length_concat, Composition.blocks_length] at this
      omega
    have hLeven : Even L.length := ⟨k, by omega⟩
    have hac_unfold : IsArndtCarlitzList (L.concat a) := hblocks ▸ hac
    have hparts := (isArndtCarlitzList_concat_of_even hLeven a).mp hac_unfold
    have hLpos : ∀ x ∈ L, 0 < x := fun x hx ↦ c.blocks_pos (by rw [hblocks]; simp [hx])
    have hapos : 0 < a := c.blocks_pos (by rw [hblocks]; simp)
    have hsum : L.sum + a = n := by
      have := c.blocks_sum
      rw [hblocks] at this
      simpa [List.sum_concat] using this
    have hLsum : L.sum = n - a := by omega
    have hLne : L ≠ [] := by
      intro hnil
      simp [hnil] at hLlen
      omega
    rcases List.eq_nil_or_concat L with rfl | ⟨L', j, hLj⟩
    · exact absurd rfl hLne
    have hj : L.getLast? = some j := by simp [hLj]
    have hjmem : j ∈ L := by simp [hLj]
    have hj1 : 1 ≤ j := hLpos j hjmem
    have hjle : j ≤ n - a := by
      rw [← hLsum]
      exact List.le_sum_of_mem hjmem
    have hjnea : j ≠ a := hparts.2 j hj
    let cL : Composition (n - a) := ⟨L, fun hx ↦ hLpos _ hx, hLsum⟩
    have hcL : cL ∈ arndtCarlitzSliceLastCompositions k (n - a) j :=
      (mem_arndtCarlitzSliceLastCompositions_iff (c := cL)).mpr ⟨hparts.1, hLlen, hj⟩
    have h3k : 3 * k ≤ n - a :=
      three_mul_le_of_mem_arndtCarlitzSliceCompositions
        ((mem_arndtCarlitzSliceCompositions_iff (c := cL)).mpr ⟨hparts.1, hLlen⟩)
    refine ⟨a, Finset.mem_Icc.mpr ⟨hapos, by omega⟩,
      k, Finset.mem_Icc.mpr ⟨hk1, by omega⟩,
      j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hjle⟩, hjnea⟩,
      cL, hcL, hblocks⟩

/-- Bijective decomposition of odd-length Arndt-Carlitz compositions of `n` (Section 3):
either a single part `[n]` (when `1 ≤ n`), or obtained from an even-length composition of `n - a`
by appending a part `a ∈ [1, n]` distinct from the previous last part `j`. -/
theorem arndtCarlitzOddCount_eq_sum_sliceLastCount (n : ℕ) :
    arndtCarlitzOddCount n =
      (if 1 ≤ n then 1 else 0) +
        ∑ a ∈ Finset.Icc 1 n,
          ∑ k ∈ Finset.Icc 1 (n - a),
            ∑ j ∈ (Finset.Icc 1 (n - a)).filter (· ≠ a),
              arndtCarlitzSliceLastCount k (n - a) j := by
  by_cases hn : 1 ≤ n
  · rw [ite_eq_left hn]
    let S₁ : Finset (Composition n) := {Composition.single n hn}
    let S₃ : Finset (Composition n) :=
      (arndtCarlitzOddCompositions n).filter fun c ↦ 3 ≤ c.length
    have hpart : arndtCarlitzOddCompositions n = S₁ ∪ S₃ := by
      ext c
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
        mem_arndtCarlitzOddCompositions_iff, S₁, S₃]
      constructor
      · rintro ⟨hc, ⟨k, hk⟩⟩
        rcases k with _ | k
        · left
          exact (Composition.eq_single_iff_length hn).mpr (by omega)
        · right
          exact ⟨⟨hc, ⟨k + 1, hk⟩⟩, by omega⟩
      · rintro (rfl | ⟨hc, _⟩)
        · exact ⟨⟨isCarlitzList_singleton n, isArndtList_singleton n⟩, ⟨0, rfl⟩⟩
        · exact hc
    have hdisj : Disjoint S₁ S₃ := by
      refine Finset.disjoint_left.mpr fun c hc₁ hc₃ ↦ ?_
      simp only [Finset.mem_singleton, Finset.mem_filter, S₁, S₃] at hc₁ hc₃
      subst hc₁
      simp at hc₃
    have hS₃card :
        S₃.card =
          ∑ a ∈ Finset.Icc 1 n,
            ∑ k ∈ Finset.Icc 1 (n - a),
              ∑ j ∈ (Finset.Icc 1 (n - a)).filter (· ≠ a),
                arndtCarlitzSliceLastCount k (n - a) j := by
      let T :=
        (Finset.Icc 1 n).sigma fun a ↦
          (Finset.Icc 1 (n - a)).sigma fun k ↦
            ((Finset.Icc 1 (n - a)).filter (· ≠ a)).sigma fun j ↦
              arndtCarlitzSliceLastCompositions k (n - a) j
      have hTcard :
          T.card =
            ∑ a ∈ Finset.Icc 1 n,
              ∑ k ∈ Finset.Icc 1 (n - a),
                ∑ j ∈ (Finset.Icc 1 (n - a)).filter (· ≠ a),
                  arndtCarlitzSliceLastCount k (n - a) j := by
        simp only [T, Finset.card_sigma, arndtCarlitzSliceLastCount_def]
      rw [← hTcard]
      symm
      refine Finset.card_bij
        (fun p hp ↦
          ⟨p.2.2.2.blocks.concat p.1,
            fun {x} hx ↦ by
              simp only [List.concat_eq_append, List.mem_append, List.mem_singleton] at hx
              simp only [T, Finset.mem_sigma, Finset.mem_Icc] at hp
              rcases hx with hx | rfl
              · exact p.2.2.2.blocks_pos hx
              · exact hp.1.1,
            by
              simp only [T, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at hp
              have hle : p.1 ≤ n := hp.1.2
              simp only [List.sum_concat, Composition.blocks_sum]
              omega⟩)
        (fun p hp ↦ ?_)
        (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
        (fun c hc ↦ ?_)
      · simp only [T, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter,
          mem_arndtCarlitzSliceLastCompositions_iff] at hp
        rcases hp with ⟨_, ⟨hk1, _⟩, ⟨_, hjnea⟩, ⟨hac, hlen, hlast⟩⟩
        have hlen' : p.2.2.2.blocks.length = 2 * p.2.1 := hlen
        have hLeven : Even p.2.2.2.blocks.length := ⟨p.2.1, by omega⟩
        have hlast_ne : ∀ x ∈ p.2.2.2.blocks.getLast?, x ≠ p.1 := by
          intro x hx
          rw [hlast] at hx
          simpa using (Option.some.inj hx) ▸ hjnea
        refine Finset.mem_filter.mpr
          ⟨mem_arndtCarlitzOddCompositions_iff.mpr ⟨?_, ⟨p.2.1, ?_⟩⟩, ?_⟩
        · exact (isArndtCarlitzList_concat_of_even hLeven p.1).mpr ⟨hac, hlast_ne⟩
        · simp only [Composition.length, List.length_concat]
          omega
        · simp only [Composition.length, List.length_concat]
          omega
      · rcases p₁ with ⟨a₁, k₁, j₁, c₁⟩
        rcases p₂ with ⟨a₂, k₂, j₂, c₂⟩
        have hblocks : c₁.blocks.concat a₁ = c₂.blocks.concat a₂ :=
          congrArg Composition.blocks heq
        have hrev := congrArg List.reverse hblocks
        simp only [List.concat_eq_append, List.reverse_append, List.reverse_cons,
          List.reverse_nil, List.nil_append, List.cons_append] at hrev
        have ha_eq : a₁ = a₂ := (List.cons.inj hrev).1
        have hcblocks : c₁.blocks = c₂.blocks :=
          List.reverse_injective (List.cons.inj hrev).2
        subst ha_eq
        simp only [T, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter,
          mem_arndtCarlitzSliceLastCompositions_iff] at hp₁ hp₂
        have hk : k₁ = k₂ := by
          have := congrArg List.length hcblocks
          change c₁.length = c₂.length at this
          rw [hp₁.2.2.2.2.1, hp₂.2.2.2.2.1] at this
          omega
        subst hk
        have hc : c₁ = c₂ := Composition.ext hcblocks
        subst hc
        have hj : j₁ = j₂ := Option.some.inj (hp₁.2.2.2.2.2.symm.trans hp₂.2.2.2.2.2)
        subst hj
        rfl
      · rw [Finset.mem_filter] at hc
        obtain ⟨a, ha, k, hk, j, hj, cL, hcL, hblocks⟩ := exists_odd_prefix_of_three_le hc.1 hc.2
        refine ⟨⟨a, k, j, cL⟩,
          Finset.mem_sigma.mpr ⟨ha, Finset.mem_sigma.mpr ⟨hk, Finset.mem_sigma.mpr ⟨hj, hcL⟩⟩⟩,
          Composition.ext hblocks.symm⟩
    rw [arndtCarlitzOddCount_def, hpart, Finset.card_union_of_disjoint hdisj,
      Finset.card_singleton, hS₃card]
  · have hn0 : n = 0 := by omega
    subst hn0
    rw [ite_eq_right hn]
    have hempty : arndtCarlitzOddCompositions 0 = ∅ := by
      ext c
      simp only [Finset.notMem_empty, iff_false, mem_arndtCarlitzOddCompositions_iff]
      rintro ⟨_, hodd⟩
      have hlen : c.length = 0 := c.length_eq_zero.mpr rfl
      rw [hlen] at hodd
      exact Nat.not_odd_zero hodd
    rw [arndtCarlitzOddCount_def, hempty, Finset.card_empty]
    simp

/-- Equivalent generating-function form of the odd-part decomposition: summing
`arndtCarlitzEvenCount (n - a)` minus the compositions ending in `a`. -/
theorem arndtCarlitzOddCount_eq_sum_even_sub (n : ℕ) :
    arndtCarlitzOddCount n =
      (if 1 ≤ n then 1 else 0) +
        ∑ a ∈ Finset.Icc 1 n,
          (arndtCarlitzEvenCount (n - a) -
            ∑ k ∈ Finset.Icc 1 (n - a), arndtCarlitzSliceLastCount k (n - a) a) := by
  rw [arndtCarlitzOddCount_eq_sum_sliceLastCount]
  congr 1
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.mem_Icc] at ha
  have heven :
      arndtCarlitzEvenCount (n - a) =
        (∑ k ∈ Finset.Icc 1 (n - a),
          ∑ j ∈ (Finset.Icc 1 (n - a)).filter (· ≠ a),
            arndtCarlitzSliceLastCount k (n - a) j) +
          ∑ k ∈ Finset.Icc 1 (n - a), arndtCarlitzSliceLastCount k (n - a) a := by
    rw [arndtCarlitzEvenCount_eq_sum_sum_last, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases ha_mem : a ∈ Finset.Icc 1 (n - a)
    · rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (n - a)) (· ≠ a)]
      congr 1
      have hfilt : (Finset.Icc 1 (n - a)).filter (fun x ↦ ¬ x ≠ a) = {a} := by
        ext x
        simp only [Finset.mem_filter, not_not, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, by rintro rfl; exact ⟨ha_mem, rfl⟩⟩
      rw [hfilt, Finset.sum_singleton]
    · have hfilt : (Finset.Icc 1 (n - a)).filter (· ≠ a) = Finset.Icc 1 (n - a) := by
        refine Finset.filter_true_of_mem fun x hx heq ↦ ha_mem (heq ▸ hx)
      have hlt : n - a < a := by
        rw [Finset.mem_Icc] at ha_mem
        omega
      rw [hfilt, arndtCarlitzSliceLastCount_eq_zero_of_invalid (Or.inr (Or.inr hlt)), add_zero]
  exact Nat.eq_sub_of_add_eq heven.symm

/-! ### Computable DP tables, evaluations for `n ≤ 11`, and explicit `n = 7, 8` lists -/

/-- Computable dynamic programming recurrence matching `arndtCarlitzSliceLastCount k n j` for
`1 ≤ k`. -/
def sliceDP : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | 1, n, j => if 1 ≤ j ∧ 2 * j < n then 1 else 0
  | k + 2, n, r =>
    if 3 * (k + 2) ≤ n ∧ 1 ≤ r then
      ∑ i ∈ Finset.Icc (r + 1) n,
        ∑ j ∈ (Finset.Icc 1 (n - (i + r))).filter (· ≠ i),
          sliceDP (k + 1) (n - (i + r)) j
    else 0

/-- Evaluates `sliceDP 0 n j = 0`. -/
@[simp]
theorem sliceDP_zero (n j : ℕ) : sliceDP 0 n j = 0 :=
  rfl

/-- Evaluates `sliceDP 1 n j`. -/
@[simp]
theorem sliceDP_one (n j : ℕ) : sliceDP 1 n j = if 1 ≤ j ∧ 2 * j < n then 1 else 0 :=
  rfl

/-- Unfolding of `sliceDP (k + 2) n r`. -/
theorem sliceDP_add_two (k n r : ℕ) :
    sliceDP (k + 2) n r =
      if 3 * (k + 2) ≤ n ∧ 1 ≤ r then
        ∑ i ∈ Finset.Icc (r + 1) n,
          ∑ j ∈ (Finset.Icc 1 (n - (i + r))).filter (· ≠ i),
            sliceDP (k + 1) (n - (i + r)) j
      else 0 :=
  rfl

/-- Computable DP counter for even-length Arndt-Carlitz compositions of `n`. -/
def evenDP (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, sliceDP k n j

/-- Definitional equality for `evenDP`. -/
theorem evenDP_def (n : ℕ) :
    evenDP n = ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, sliceDP k n j :=
  rfl

/-- Computable DP counter for odd-length Arndt-Carlitz compositions of `n`. -/
def oddDP (n : ℕ) : ℕ :=
  (if 1 ≤ n then 1 else 0) +
    ∑ a ∈ Finset.Icc 1 n,
      ∑ k ∈ Finset.Icc 1 (n - a),
        ∑ j ∈ (Finset.Icc 1 (n - a)).filter (· ≠ a), sliceDP k (n - a) j

/-- Definitional equality for `oddDP`. -/
theorem oddDP_def (n : ℕ) :
    oddDP n =
      (if 1 ≤ n then 1 else 0) +
        ∑ a ∈ Finset.Icc 1 n,
          ∑ k ∈ Finset.Icc 1 (n - a),
            ∑ j ∈ (Finset.Icc 1 (n - a)).filter (· ≠ a), sliceDP k (n - a) j :=
  rfl

/-- For `1 ≤ k`, `arndtCarlitzSliceLastCount k n j` agrees with `sliceDP k n j`. -/
theorem arndtCarlitzSliceLastCount_eq_sliceDP {k : ℕ} (hk : 1 ≤ k) (n j : ℕ) :
    arndtCarlitzSliceLastCount k n j = sliceDP k n j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m generalizing n j with
  | zero =>
    rw [zero_add, arndtCarlitzSliceLastCount_one, sliceDP_one]
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, sliceDP_add_two]
    by_cases h3 : 3 * (m + 2) ≤ n
    · rw [arndtCarlitzSliceLastCount_succ (Nat.succ_pos m)]
      by_cases hj : 1 ≤ j
      · rw [ite_eq_left hj, ite_eq_left ⟨h3, hj⟩]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        exact ih (n - (i + j)) r
      · rw [ite_eq_right hj, ite_eq_right (fun hcond ↦ hj hcond.2)]
    · have hlt : n < 3 * (m + 1 + 1) := by omega
      rw [arndtCarlitzSliceLastCount_eq_zero_of_invalid (Or.inr (Or.inl hlt))]
      rw [ite_eq_right (fun hcond ↦ h3 hcond.1)]

/-- `arndtCarlitzEvenCount n` agrees with `evenDP n` for all `n`. -/
theorem arndtCarlitzEvenCount_eq_evenDP (n : ℕ) : arndtCarlitzEvenCount n = evenDP n := by
  rw [arndtCarlitzEvenCount_eq_sum_sum_last, evenDP_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact arndtCarlitzSliceLastCount_eq_sliceDP hk.1 n j

/-- `arndtCarlitzOddCount n` agrees with `oddDP n` for all `n`. -/
theorem arndtCarlitzOddCount_eq_oddDP (n : ℕ) : arndtCarlitzOddCount n = oddDP n := by
  rw [arndtCarlitzOddCount_eq_sum_sliceLastCount, oddDP_def]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact arndtCarlitzSliceLastCount_eq_sliceDP hk.1 (n - a) j

/-- Exact counts of even-length Arndt-Carlitz compositions for `0 ≤ n ≤ 11`. -/
theorem arndtCarlitzEvenCount_eq_table :
    (List.range 12).map arndtCarlitzEvenCount = [0, 0, 0, 1, 1, 2, 3, 5, 7, 12, 20, 30] := by
  rw [show arndtCarlitzEvenCount = evenDP from funext arndtCarlitzEvenCount_eq_evenDP]
  decide

/-- Exact counts of odd-length Arndt-Carlitz compositions for `0 ≤ n ≤ 11`. -/
theorem arndtCarlitzOddCount_eq_table :
    (List.range 12).map arndtCarlitzOddCount = [0, 1, 1, 1, 1, 2, 4, 5, 9, 15, 22, 36] := by
  rw [show arndtCarlitzOddCount = oddDP from funext arndtCarlitzOddCount_eq_oddDP]
  decide

private theorem getElem?_map_range_eq {f : ℕ → ℕ} {t : List ℕ} {i v : ℕ}
    (ht : (List.range 12).map f = t) (hi : i < 12) (hv : t[i]? = some v) : f i = v := by
  have h := congrArg (fun l ↦ l[i]?) ht
  simpa [List.getElem?_range hi] using h.trans hv

private theorem even_eval {i v : ℕ} (hi : i < 12)
    (hv : ([0, 0, 0, 1, 1, 2, 3, 5, 7, 12, 20, 30] : List ℕ)[i]? = some v) :
    arndtCarlitzEvenCount i = v :=
  getElem?_map_range_eq arndtCarlitzEvenCount_eq_table hi hv

private theorem odd_eval {i v : ℕ} (hi : i < 12)
    (hv : ([0, 1, 1, 1, 1, 2, 4, 5, 9, 15, 22, 36] : List ℕ)[i]? = some v) :
    arndtCarlitzOddCount i = v :=
  getElem?_map_range_eq arndtCarlitzOddCount_eq_table hi hv

/-- `arndtCarlitzEvenCount 0 = 0`. -/
theorem arndtCarlitzEvenCount_zero : arndtCarlitzEvenCount 0 = 0 := even_eval (by decide) rfl
/-- `arndtCarlitzEvenCount 1 = 0`. -/
theorem arndtCarlitzEvenCount_one : arndtCarlitzEvenCount 1 = 0 := even_eval (by decide) rfl
/-- `arndtCarlitzEvenCount 2 = 0`. -/
theorem arndtCarlitzEvenCount_two : arndtCarlitzEvenCount 2 = 0 := even_eval (by decide) rfl
/-- `arndtCarlitzEvenCount 3 = 1`. -/
theorem arndtCarlitzEvenCount_three : arndtCarlitzEvenCount 3 = 1 := even_eval (by decide) rfl
/-- `arndtCarlitzEvenCount 4 = 1`. -/
theorem arndtCarlitzEvenCount_four : arndtCarlitzEvenCount 4 = 1 := even_eval (by decide) rfl
/-- `arndtCarlitzEvenCount 5 = 2`. -/
theorem arndtCarlitzEvenCount_five : arndtCarlitzEvenCount 5 = 2 := even_eval (by decide) rfl
/-- `arndtCarlitzEvenCount 6 = 3`. -/
theorem arndtCarlitzEvenCount_six : arndtCarlitzEvenCount 6 = 3 := even_eval (by decide) rfl
/-- `arndtCarlitzEvenCount 7 = 5`. -/
theorem arndtCarlitzEvenCount_seven : arndtCarlitzEvenCount 7 = 5 := even_eval (by decide) rfl
/-- `arndtCarlitzEvenCount 8 = 7`. -/
theorem arndtCarlitzEvenCount_eight : arndtCarlitzEvenCount 8 = 7 := even_eval (by decide) rfl
/-- `arndtCarlitzEvenCount 9 = 12`. -/
theorem arndtCarlitzEvenCount_nine : arndtCarlitzEvenCount 9 = 12 := even_eval (by decide) rfl
/-- `arndtCarlitzEvenCount 10 = 20`. -/
theorem arndtCarlitzEvenCount_ten : arndtCarlitzEvenCount 10 = 20 := even_eval (by decide) rfl
/-- `arndtCarlitzEvenCount 11 = 30`. -/
theorem arndtCarlitzEvenCount_eleven : arndtCarlitzEvenCount 11 = 30 := even_eval (by decide) rfl

/-- `arndtCarlitzOddCount 0 = 0`. -/
theorem arndtCarlitzOddCount_zero : arndtCarlitzOddCount 0 = 0 := odd_eval (by decide) rfl
/-- `arndtCarlitzOddCount 1 = 1`. -/
theorem arndtCarlitzOddCount_one : arndtCarlitzOddCount 1 = 1 := odd_eval (by decide) rfl
/-- `arndtCarlitzOddCount 2 = 1`. -/
theorem arndtCarlitzOddCount_two : arndtCarlitzOddCount 2 = 1 := odd_eval (by decide) rfl
/-- `arndtCarlitzOddCount 3 = 1`. -/
theorem arndtCarlitzOddCount_three : arndtCarlitzOddCount 3 = 1 := odd_eval (by decide) rfl
/-- `arndtCarlitzOddCount 4 = 1`. -/
theorem arndtCarlitzOddCount_four : arndtCarlitzOddCount 4 = 1 := odd_eval (by decide) rfl
/-- `arndtCarlitzOddCount 5 = 2`. -/
theorem arndtCarlitzOddCount_five : arndtCarlitzOddCount 5 = 2 := odd_eval (by decide) rfl
/-- `arndtCarlitzOddCount 6 = 4`. -/
theorem arndtCarlitzOddCount_six : arndtCarlitzOddCount 6 = 4 := odd_eval (by decide) rfl
/-- `arndtCarlitzOddCount 7 = 5`. -/
theorem arndtCarlitzOddCount_seven : arndtCarlitzOddCount 7 = 5 := odd_eval (by decide) rfl
/-- `arndtCarlitzOddCount 8 = 9`. -/
theorem arndtCarlitzOddCount_eight : arndtCarlitzOddCount 8 = 9 := odd_eval (by decide) rfl
/-- `arndtCarlitzOddCount 9 = 15`. -/
theorem arndtCarlitzOddCount_nine : arndtCarlitzOddCount 9 = 15 := odd_eval (by decide) rfl
/-- `arndtCarlitzOddCount 10 = 22`. -/
theorem arndtCarlitzOddCount_ten : arndtCarlitzOddCount 10 = 22 := odd_eval (by decide) rfl
/-- `arndtCarlitzOddCount 11 = 36`. -/
theorem arndtCarlitzOddCount_eleven : arndtCarlitzOddCount 11 = 36 := odd_eval (by decide) rfl

private theorem mem_image_blocks_even_of_mem {n : ℕ} {l : List ℕ}
    (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = n)
    (hac : IsArndtCarlitzList l) (heven : Even l.length) (hlen : 0 < l.length) :
    l ∈ (arndtCarlitzEvenCompositions n).image Composition.blocks :=
  Finset.mem_image.mpr
    ⟨⟨l, fun hx ↦ hpos _ hx, hsum⟩,
      mem_arndtCarlitzEvenCompositions_iff.mpr ⟨hac, heven, hlen⟩, rfl⟩

private theorem mem_image_blocks_odd_of_mem {n : ℕ} {l : List ℕ}
    (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = n)
    (hac : IsArndtCarlitzList l) (hodd : Odd l.length) :
    l ∈ (arndtCarlitzOddCompositions n).image Composition.blocks :=
  Finset.mem_image.mpr
    ⟨⟨l, fun hx ↦ hpos _ hx, hsum⟩,
      mem_arndtCarlitzOddCompositions_iff.mpr ⟨hac, hodd⟩, rfl⟩

private theorem image_blocks_even_eq_of_subset {n : ℕ} {S : Finset (List ℕ)}
    (hsub : S ⊆ (arndtCarlitzEvenCompositions n).image Composition.blocks)
    (hcard : (arndtCarlitzEvenCount n) ≤ S.card) :
    (arndtCarlitzEvenCompositions n).image Composition.blocks = S := by
  have himg : ((arndtCarlitzEvenCompositions n).image Composition.blocks).card =
      arndtCarlitzEvenCount n := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Composition.ext h),
      arndtCarlitzEvenCount_def]
  exact (Finset.eq_of_subset_of_card_le hsub (himg.symm ▸ hcard)).symm

private theorem image_blocks_odd_eq_of_subset {n : ℕ} {S : Finset (List ℕ)}
    (hsub : S ⊆ (arndtCarlitzOddCompositions n).image Composition.blocks)
    (hcard : (arndtCarlitzOddCount n) ≤ S.card) :
    (arndtCarlitzOddCompositions n).image Composition.blocks = S := by
  have himg : ((arndtCarlitzOddCompositions n).image Composition.blocks).card =
      arndtCarlitzOddCount n := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Composition.ext h),
      arndtCarlitzOddCount_def]
  exact (Finset.eq_of_subset_of_card_le hsub (himg.symm ▸ hcard)).symm

/-- The `5` even-length Arndt-Carlitz compositions of `7`. -/
theorem arndtCarlitzEvenCompositions_image_blocks_seven :
    (arndtCarlitzEvenCompositions 7).image Composition.blocks =
      {[6, 1], [5, 2], [4, 3], [3, 1, 2, 1], [2, 1, 3, 1]} := by
  refine image_blocks_even_eq_of_subset ?_ (by rw [arndtCarlitzEvenCount_seven]; decide)
  intro l hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl <;>
    exact mem_image_blocks_even_of_mem (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The `7` even-length Arndt-Carlitz compositions of `8`. -/
theorem arndtCarlitzEvenCompositions_image_blocks_eight :
    (arndtCarlitzEvenCompositions 8).image Composition.blocks =
      {[7, 1], [6, 2], [5, 3], [3, 1, 3, 1], [2, 1, 4, 1], [2, 1, 3, 2], [4, 1, 2, 1]} := by
  refine image_blocks_even_eq_of_subset ?_ (by rw [arndtCarlitzEvenCount_eight]; decide)
  intro l hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact mem_image_blocks_even_of_mem (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The `9` odd-length Arndt-Carlitz compositions of `8`. -/
theorem arndtCarlitzOddCompositions_image_blocks_eight :
    (arndtCarlitzOddCompositions 8).image Composition.blocks =
      {[8], [2, 1, 5], [3, 1, 4], [3, 2, 3], [4, 1, 3],
        [5, 1, 2], [5, 2, 1], [4, 3, 1], [2, 1, 2, 1, 2]} := by
  refine image_blocks_odd_eq_of_subset ?_ (by rw [arndtCarlitzOddCount_eight]; decide)
  intro l hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact mem_image_blocks_odd_of_mem (by decide) (by decide) (by decide) (by decide)

end Papers.arxiv_2312_05081
