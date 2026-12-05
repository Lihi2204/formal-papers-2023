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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.List.Infix
public import Mathlib.Data.Set.Basic
public import Mathlib.Order.SymmDiff

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Set.SymmDiff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# Preliminaries, Generalized Minimal Absent Words, and the DAWG Data Structure

Formalizes Sections 2 and 3 (Definition 1 and structural DAWG–MAW properties) of K. Okabe,
T. Mieno, Y. Nakashima, S. Inenaga, and H. Bannai, *Linear-time computation of generalized minimal
absent words for multiple strings* (`arXiv:2307.01967`, `main.tex`).

## Main definitions

* `Papers.arxiv_2307_01967.substrSet`, `substrSetFamily`, `totalLen`: substrings of a string
  and of a string family, and total length `‖𝒮‖` (`main.tex:240-254`).
* `Papers.arxiv_2307_01967.aw`, `maw`, `nonMaw`: absent words `AW(S)`, minimal absent words
  `MAW(S)`, and non-minimal absent words `non-MAW(S)` (`main.tex:281-292`).
* `Papers.arxiv_2307_01967.mawFamily`: generalized minimal absent words `MAW(𝒮_B)` for a
  family `𝒮` of `k` strings and a bit vector `B : Fin k → Bool` (`main.tex:306-322`).
* `Papers.arxiv_2307_01967.endPos`, `endPosClass`, `dawgVertices`, `dawgEdges`,
  `dawgSuffixLinks`: end-position sets, equivalence classes `[x]_𝒮`, and the directed acyclic
  word graph `DAWG(𝒮)` with suffix links (Definition 1, `main.tex:365-392`).

## Main results

* `mem_maw_iff_dropLast_tail`, `not_mem_maw_iff`, `mem_mawFamily_iff_substr_or_nonMaw`:
  characterizations of single-string and multi-string MAWs (`main.tex:291-318`).
* `example1_maw10`, `example1_maw01`, `example1_maw11`, `introExample_maw`: machine-checked
  verification of Example 1 (`main.tex:325-330`) and the Introduction example (`main.tex:140-144`).
* `exists_unique_longest_of_mem_dawgVertices`, `exists_unique_shortest_of_mem_dawgVertices`,
  `dawg_maw_structural`: canonical longest/shortest strings, suffix links, and the structural
  bijection linking every length-`≥ 2` MAW `aub` to a node `[au]_𝒮` and edge `([u]_𝒮, b, [ub]_𝒮)`.
-/

public section

namespace Papers.arxiv_2307_01967

variable {α : Type*} {k : ℕ}

/-! ## Section 2.1: Strings and Substrings -/

/-- The set `Substr(S)` of all substrings (infixes) of a string `S` (`main.tex:240`). -/
def substrSet (S : List α) : Set (List α) :=
  { w | w <:+: S }

/-- The set `Substr(𝒮)` of all substrings of an indexed family `𝒮` of `k` strings, always
containing the empty string `ε` (`main.tex:254`). -/
def substrSetFamily (S : Fin k → List α) : Set (List α) :=
  { w | w = [] ∨ ∃ i, w <:+: S i }

/-- Total length `‖𝒮‖ = ∑ i, |S_i|` of a family of `k` strings (`main.tex:252-253`). -/
def totalLen (S : Fin k → List α) : ℕ :=
  ∑ i : Fin k, (S i).length

theorem totalLen_eq_sum (S : Fin k → List α) :
    totalLen S = ∑ i : Fin k, (S i).length := by
  rfl

theorem mem_substrSet_iff {S w : List α} : w ∈ substrSet S ↔ w <:+: S :=
  Iff.rfl

@[simp]
theorem nil_mem_substrSet (S : List α) : [] ∈ substrSet S :=
  List.nil_infix

@[simp]
theorem nil_mem_substrSetFamily (S : Fin k → List α) : [] ∈ substrSetFamily S :=
  Or.inl rfl

theorem mem_substrSetFamily_iff {S : Fin k → List α} {w : List α} :
    w ∈ substrSetFamily S ↔ w = [] ∨ ∃ i, w <:+: S i :=
  Iff.rfl

theorem mem_substrSetFamily_iff_exists [Nonempty (Fin k)] {S : Fin k → List α} {w : List α} :
    w ∈ substrSetFamily S ↔ ∃ i, w <:+: S i := by
  constructor
  · rintro (rfl | h)
    · exact ⟨Classical.arbitrary _, List.nil_infix⟩
    · exact h
  · exact Or.inr

theorem substrSet_closed_infix {S u w : List α} (hu : u <:+: w) (hw : w ∈ substrSet S) :
    u ∈ substrSet S :=
  hu.trans hw

theorem substrSetFamily_closed_infix {S : Fin k → List α} {u w : List α}
    (hu : u <:+: w) (hw : w ∈ substrSetFamily S) : u ∈ substrSetFamily S := by
  rcases hw with rfl | ⟨i, hi⟩
  · left; exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hu.length_le)
  · exact Or.inr ⟨i, hu.trans hi⟩

/-! ## Section 2.2: Absent Words and Minimal Absent Words -/

/-- The set `AW(S) = Σ* \ Substr(S)` of absent words for a string `S` (`main.tex:283`). -/
def aw (S : List α) : Set (List α) :=
  { w | ¬ w <:+: S }

/-- The set `MAW(S)` of minimal absent words for a string `S`: absent words all of whose proper
substrings occur in `S` (`main.tex:285-286`). -/
def maw (S : List α) : Set (List α) :=
  { w | ¬ w <:+: S ∧ ∀ u, u <:+: w → u ≠ w → u <:+: S }

/-- The set `non-MAW(S) = AW(S) \ MAW(S)` of non-minimal absent words (`main.tex:289`). -/
def nonMaw (S : List α) : Set (List α) :=
  aw S \ maw S

theorem mem_aw_iff {S w : List α} : w ∈ aw S ↔ ¬ w <:+: S :=
  Iff.rfl

theorem mem_maw_iff {S w : List α} :
    w ∈ maw S ↔ ¬ w <:+: S ∧ ∀ u, u <:+: w → u ≠ w → u <:+: S :=
  Iff.rfl

theorem maw_subset_aw (S : List α) : maw S ⊆ aw S :=
  fun _ h => h.1

theorem nil_not_mem_aw (S : List α) : [] ∉ aw S :=
  fun h => h List.nil_infix

theorem nil_not_mem_maw (S : List α) : [] ∉ maw S :=
  fun h => h.1 List.nil_infix

theorem ne_nil_of_mem_maw {S w : List α} (hw : w ∈ maw S) : w ≠ [] :=
  fun h => nil_not_mem_maw S (h ▸ hw)

private theorem singleton_infix_iff {S : List α} {c : α} : [c] <:+: S ↔ c ∈ S := by
  constructor
  · rintro ⟨p, t, rfl⟩
    simp
  · intro hc
    obtain ⟨p, t, rfl⟩ := List.append_of_mem hc
    exact ⟨p, t, by simp⟩

/-- A single character `[c]` is a MAW of `S` iff `c` does not occur in `S` (`main.tex:299-304`). -/
theorem mem_maw_singleton_iff {S : List α} {c : α} : [c] ∈ maw S ↔ c ∉ S := by
  constructor
  · intro h hc
    exact h.1 (singleton_infix_iff.mpr hc)
  · intro hc
    refine ⟨fun h => hc (singleton_infix_iff.mp h), fun u hu hne => ?_⟩
    have hlen : u.length ≤ 1 := hu.length_le
    cases u with
    | nil => exact List.nil_infix
    | cons a l =>
      have hl_len : l.length = 0 := by simp only [List.length_cons] at hlen; omega
      have hl : l = [] := List.eq_nil_of_length_eq_zero hl_len
      subst hl
      obtain ⟨s, t, hst⟩ := hu
      have hst_len : s.length + 1 + t.length = 1 := by
        have := congrArg List.length hst
        simp only [List.length_append, List.length_singleton] at this
        omega
      have hs : s = [] := List.eq_nil_of_length_eq_zero (by omega)
      have ht : t = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hs; subst ht
      simp only [List.nil_append, List.append_nil] at hst
      exact absurd hst hne

/-- Any proper infix of a nonempty list `w` is an infix of `w.dropLast` or of `w.tail`. -/
theorem infix_dropLast_or_tail_of_proper_infix {u w : List α}
    (hu : u <:+: w) (hne : u ≠ w) : u <:+: w.dropLast ∨ u <:+: w.tail := by
  obtain ⟨s, t, hst⟩ := hu
  cases s with
  | nil =>
    cases t with
    | nil => simp only [List.nil_append, List.append_nil] at hst; exact absurd hst hne
    | cons b t' =>
      left
      rw [← hst, List.nil_append, List.dropLast_append_of_ne_nil (List.cons_ne_nil b t')]
      exact ⟨[], (b :: t').dropLast, by simp⟩
  | cons a s' =>
    right
    have hst' : a :: (s' ++ u ++ t) = w := by simpa [List.cons_append] using hst
    rw [← hst', List.tail_cons]
    exact ⟨s', t, rfl⟩

/-- Standard characterization of MAWs (`main.tex:294-298`): `w ∈ MAW(S)` iff `w` does not occur
in `S`, `w ≠ ε`, and both `w.dropLast` and `w.tail` occur in `S`. -/
theorem mem_maw_iff_dropLast_tail {S w : List α} :
    w ∈ maw S ↔ ¬ w <:+: S ∧ w ≠ [] ∧ w.dropLast <:+: S ∧ w.tail <:+: S := by
  constructor
  · intro h
    have hw : w ≠ [] := ne_nil_of_mem_maw h
    have hdl_ne : w.dropLast ≠ w := by
      intro heq
      have := congrArg List.length heq
      simp only [List.length_dropLast] at this
      have : 0 < w.length := List.length_pos_of_ne_nil hw
      omega
    have htl_ne : w.tail ≠ w := by
      intro heq
      have := congrArg List.length heq
      simp only [List.length_tail] at this
      have : 0 < w.length := List.length_pos_of_ne_nil hw
      omega
    exact ⟨h.1, hw, h.2 _ (List.dropLast_prefix w).isInfix hdl_ne,
      h.2 _ (List.tail_suffix w).isInfix htl_ne⟩
  · rintro ⟨hnot, _, hdl, htl⟩
    refine ⟨hnot, fun u hu hne => ?_⟩
    rcases infix_dropLast_or_tail_of_proper_infix hu hne with h1 | h2
    · exact h1.trans hdl
    · exact h2.trans htl

/-- Characterization of length-`≥ 2` MAWs `a u b`: `a :: (u ++ [b]) ∈ MAW(S)` iff `aub ∉ Substr(S)`,
`au ∈ Substr(S)`, and `ub ∈ Substr(S)`. -/
theorem mem_maw_cons_append_iff {S u : List α} {a b : α} :
    a :: (u ++ [b]) ∈ maw S ↔
      ¬ (a :: (u ++ [b])) <:+: S ∧ (a :: u) <:+: S ∧ (u ++ [b]) <:+: S := by
  rw [mem_maw_iff_dropLast_tail]
  have hdl : (a :: (u ++ [b])).dropLast = a :: u := by
    rw [show a :: (u ++ [b]) = (a :: u) ++ [b] from rfl, List.dropLast_concat]
  simp [hdl]

/-- Partition identity (`main.tex:291-292`): `w ∉ MAW(S)` iff `w ∈ Substr(S) ∪ non-MAW(S)`. -/
theorem not_mem_maw_iff {S w : List α} :
    w ∉ maw S ↔ w ∈ substrSet S ∪ nonMaw S := by
  simp only [Set.mem_union, substrSet, nonMaw, aw, Set.mem_sdiff, Set.mem_ofPred_eq]
  constructor
  · intro hnot
    by_cases hsub : w <:+: S
    · exact Or.inl hsub
    · exact Or.inr ⟨hsub, hnot⟩
  · rintro (hsub | ⟨_, hnot⟩)
    · exact fun hm => hm.1 hsub
    · exact hnot

/-- Generalized minimal absent words `MAW(𝒮_B)` for a family `S : Fin k → List α` and a bit vector
`B : Fin k → Bool` (`main.tex:306-322`): `w ∈ MAW(S_i)` whenever `B i = true`, and `w ∉ MAW(S_i)`
whenever `B i = false`. -/
def mawFamily (S : Fin k → List α) (B : Fin k → Bool) : Set (List α) :=
  { w | (∀ i, B i = true → w ∈ maw (S i)) ∧ (∀ i, B i = false → w ∉ maw (S i)) }

theorem mem_mawFamily_iff {S : Fin k → List α} {B : Fin k → Bool} {w : List α} :
    w ∈ mawFamily S B ↔
      (∀ i, B i = true → w ∈ maw (S i)) ∧ (∀ i, B i = false → w ∉ maw (S i)) :=
  Iff.rfl

/-- Equivalent formulation (`main.tex:316-318`): condition (2) is equivalent to
`w ∈ ⋂_{B[i] = 0} (Substr(S_i) ∪ non-MAW(S_i))`. -/
theorem mem_mawFamily_iff_substr_or_nonMaw {S : Fin k → List α} {B : Fin k → Bool} {w : List α} :
    w ∈ mawFamily S B ↔
      (∀ i, B i = true → w ∈ maw (S i)) ∧
      (∀ i, B i = false → w ∈ substrSet (S i) ∪ nonMaw (S i)) := by
  simp only [mem_mawFamily_iff, not_mem_maw_iff]

/-- Distinct bit vectors define disjoint generalized MAW sets. -/
theorem disjoint_mawFamily_of_ne {S : Fin k → List α} {B₁ B₂ : Fin k → Bool} (hne : B₁ ≠ B₂) :
    Disjoint (mawFamily S B₁) (mawFamily S B₂) := by
  rw [Set.disjoint_left]
  intro w h₁ h₂
  have hex : ∃ i, B₁ i ≠ B₂ i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨i, hi⟩ := hex
  cases hB₁ : B₁ i <;> cases hB₂ : B₂ i
  · exact hi (hB₁.trans hB₂.symm)
  · exact h₁.2 i hB₁ (h₂.1 i hB₂)
  · exact h₂.2 i hB₂ (h₁.1 i hB₁)
  · exact hi (hB₁.trans hB₂.symm)

/-! ### Identities for `k = 2` strings (`main.tex:348-352, 575, 785-794`) -/

/-- `MAW(𝒮_{11}) = MAW(S₁) ∩ MAW(S₂)`. -/
theorem mawFamily_two_11 (S₁ S₂ : List α) :
    mawFamily ![S₁, S₂] ![true, true] = maw S₁ ∩ maw S₂ := by
  ext w
  simp only [mawFamily, Set.mem_ofPred_eq, Set.mem_inter_iff, Fin.forall_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Bool.true_eq_false,
    IsEmpty.forall_iff, and_true, forall_const]

/-- `MAW(𝒮_{10}) = MAW(S₁) \ MAW(S₂)`. -/
theorem mawFamily_two_10 (S₁ S₂ : List α) :
    mawFamily ![S₁, S₂] ![true, false] = maw S₁ \ maw S₂ := by
  ext w
  simp only [mawFamily, Set.mem_ofPred_eq, Set.mem_sdiff, Fin.forall_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Bool.false_eq_true,
    Bool.true_eq_false, IsEmpty.forall_iff, and_true, true_and, forall_const]

/-- `MAW(𝒮_{01}) = MAW(S₂) \ MAW(S₁)`. -/
theorem mawFamily_two_01 (S₁ S₂ : List α) :
    mawFamily ![S₁, S₂] ![false, true] = maw S₂ \ maw S₁ := by
  ext w
  simp only [mawFamily, Set.mem_ofPred_eq, Set.mem_sdiff, Fin.forall_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Bool.false_eq_true,
    Bool.true_eq_false, IsEmpty.forall_iff, and_true, true_and, forall_const]

/-- `MAW(𝒮_{00}) = (MAW(S₁) ∪ MAW(S₂))ᶜ` (`main.tex:575`). -/
theorem mawFamily_two_00 (S₁ S₂ : List α) :
    mawFamily ![S₁, S₂] ![false, false] = (maw S₁ ∪ maw S₂)ᶜ := by
  ext w
  simp only [mawFamily, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union, not_or,
    Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Bool.false_eq_true, IsEmpty.forall_iff, and_true, true_and, forall_const]

/-- Symmetric difference decomposition for Corollary 1 (`main.tex:193-194, 788-793`). -/
theorem symmDiff_maw_eq (S₁ S₂ : List α) :
    symmDiff (maw S₁) (maw S₂) =
      mawFamily ![S₁, S₂] ![true, false] ∪ mawFamily ![S₁, S₂] ![false, true] := by
  rw [mawFamily_two_10, mawFamily_two_01, Set.symmDiff_def]

/-- Union decomposition for Corollary 1 (`main.tex:788-793`). -/
theorem union_maw_eq (S₁ S₂ : List α) :
    maw S₁ ∪ maw S₂ =
      mawFamily ![S₁, S₂] ![true, true] ∪
      mawFamily ![S₁, S₂] ![true, false] ∪
      mawFamily ![S₁, S₂] ![false, true] := by
  rw [mawFamily_two_11, mawFamily_two_10, mawFamily_two_01]
  ext w
  classical
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
  tauto

/-! ### Verified Concrete Examples (`main.tex:140-144` and Example 1, `main.tex:325-330`) -/

/-- Decidable substring check on `List α` with `[DecidableEq α]`. -/
def isInfixBool [DecidableEq α] (u s : List α) : Bool :=
  (List.range (s.length + 1)).any fun i => (s.drop i).take u.length == u

private theorem isInfixBool_eq_true_iff [DecidableEq α] (u s : List α) :
    isInfixBool u s = true ↔ u <:+: s := by
  simp only [isInfixBool, List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨i, _, hi⟩
    refine ⟨s.take i, s.drop (i + u.length), ?_⟩
    calc s.take i ++ u ++ s.drop (i + u.length)
        = (s.take i ++ (s.drop i).take u.length) ++ s.drop (i + u.length) := by rw [hi]
      _ = s.take (i + u.length) ++ s.drop (i + u.length) := by rw [List.take_add]
      _ = s := List.take_append_drop (i + u.length) s
  · rintro ⟨p, t, rfl⟩
    refine ⟨p.length, by simp only [List.length_append]; omega, ?_⟩
    rw [List.append_assoc, List.drop_left, List.take_left]

/-- Decidable `MAW(S)` check on strings over a decidable alphabet. -/
def isMawBool [DecidableEq α] (S w : List α) : Bool :=
  !isInfixBool w S && !w.isEmpty && isInfixBool w.dropLast S && isInfixBool w.tail S

private theorem isMawBool_eq_true_iff [DecidableEq α] (S w : List α) :
    isMawBool S w = true ↔ w ∈ maw S := by
  rw [mem_maw_iff_dropLast_tail]
  simp only [isMawBool, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    List.isEmpty_iff, isInfixBool_eq_true_iff]
  tauto

/-- Bound on length of any MAW of `S`: `|w| ≤ |S| + 1`. -/
theorem length_le_of_mem_maw {S w : List α} (hw : w ∈ maw S) : w.length ≤ S.length + 1 := by
  have hdl := (mem_maw_iff_dropLast_tail.mp hw).2.2.1.length_le
  rw [List.length_dropLast] at hdl
  omega

/-- If every length-`L` substring of `S` occurs at most once, then every `w ∈ MAW(S)` has
length at most `L + 1`. -/
theorem length_le_of_unique_substrings {S : List α} {L : ℕ}
    (huniq : ∀ i j, i + L ≤ S.length → j + L ≤ S.length →
      (S.drop i).take L = (S.drop j).take L → i = j)
    {w : List α} (hw : w ∈ maw S) : w.length ≤ L + 1 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨hnot, hw_ne, hdl, htl⟩ := mem_maw_iff_dropLast_tail.mp hw
  obtain ⟨p₁, t₁, h₁⟩ := hdl
  obtain ⟨p₂, t₂, h₂⟩ := htl
  have hmid_eq1 : w.dropLast = w.take 1 ++ w.dropLast.tail := by
    cases w with
    | nil => contradiction
    | cons a l =>
      cases l with
      | nil => simp at hgt
      | cons b l' => simp
  have hmid_eq2 : w.tail = w.dropLast.tail ++ [w.getLast hw_ne] := by
    cases w with
    | nil => contradiction
    | cons a l =>
      cases l with
      | nil => simp at hgt
      | cons b l' =>
        simp only [List.tail_cons, List.dropLast_cons_of_ne_nil (List.cons_ne_nil b l'),
          List.getLast_cons (List.cons_ne_nil b l')]
        exact (List.dropLast_append_getLast (List.cons_ne_nil b l')).symm
  have hmid_len : L ≤ w.dropLast.tail.length := by simp; omega
  have hp1_le : p₁.length + 1 + L ≤ S.length := by
    have := congrArg List.length h₁
    simp only [List.length_append, List.length_dropLast] at this
    omega
  have hp2_le : p₂.length + L ≤ S.length := by
    have := congrArg List.length h₂
    simp only [List.length_append, List.length_tail] at this
    omega
  have hplen : (p₁ ++ w.take 1).length = p₁.length + 1 := by
    simp only [List.length_append, List.length_take]; omega
  have hS1 : S = (p₁ ++ w.take 1) ++ (w.dropLast.tail ++ t₁) := by
    calc S = p₁ ++ w.dropLast ++ t₁ := h₁.symm
      _ = p₁ ++ (w.take 1 ++ w.dropLast.tail) ++ t₁ :=
        congrArg (fun mid => p₁ ++ mid ++ t₁) hmid_eq1
      _ = (p₁ ++ w.take 1) ++ (w.dropLast.tail ++ t₁) := by simp [List.append_assoc]
  have hdrop1 : S.drop (p₁.length + 1) = w.dropLast.tail ++ t₁ := by
    rw [hS1, ← hplen, List.drop_left]
  have hdrop2 : S.drop p₂.length = w.dropLast.tail ++ ([w.getLast hw_ne] ++ t₂) := by
    rw [← h₂, List.append_assoc, List.drop_left, hmid_eq2, List.append_assoc]
  have heq_sub : (S.drop (p₁.length + 1)).take L = (S.drop p₂.length).take L := by
    rw [hdrop1, hdrop2, List.take_append_of_le_length hmid_len,
      List.take_append_of_le_length hmid_len]
  have hp_eq : p₁.length + 1 = p₂.length := huniq (p₁.length + 1) p₂.length hp1_le hp2_le heq_sub
  have hw_inf : w <:+: S := by
    refine ⟨p₁, t₂, ?_⟩
    have hpre : S.take (p₁.length + 1) = p₁ ++ w.take 1 := by
      rw [hS1, ← hplen, List.take_left]
    have hdrop2' : S.drop (p₁.length + 1) = w.tail ++ t₂ := by
      rw [hp_eq, ← h₂, List.append_assoc, List.drop_left]
    have hrecon : S = (p₁ ++ w.take 1) ++ (w.tail ++ t₂) := by
      rw [← hpre, ← hdrop2', List.take_append_drop]
    have hw_split : w.take 1 ++ w.tail = w := by
      cases w with
      | nil => contradiction
      | cons a l => simp
    rw [hrecon]
    simp only [List.append_assoc, ← List.append_assoc (w.take 1), hw_split]
  exact hnot hw_inf

/-- All strings of length at most `L` over `Fin 4`. -/
private def wordsUpTo (L : ℕ) : List (List (Fin 4)) :=
  match L with
  | 0 => [[]]
  | n + 1 =>
    let prev := wordsUpTo n
    [] :: prev.flatMap fun w => [0, 1, 2, 3].map (· :: w)

private theorem mem_wordsUpTo_iff {L : ℕ} {w : List (Fin 4)} :
    w ∈ wordsUpTo L ↔ w.length ≤ L := by
  induction L generalizing w with
  | zero => simp [wordsUpTo]
  | succ n ih =>
    simp only [wordsUpTo, List.mem_cons, List.mem_flatMap, List.mem_map]
    cases w with
    | nil => simp
    | cons a t =>
      simp only [List.cons_ne_nil, false_or, List.cons.injEq, List.length_cons,
        Nat.add_le_add_iff_right]
      constructor
      · rintro ⟨w', hw', b, _, rfl, rfl⟩
        exact ih.mp hw'
      · intro ht
        refine ⟨t, ih.mpr ht, a, ?_, rfl, rfl⟩
        fin_cases a <;> decide

private theorem maw_eq_of_filter_eq_bounded (S : List (Fin 4)) (B : ℕ)
    (hbd : ∀ w ∈ maw S, w.length ≤ B) (expected : List (List (Fin 4)))
    (h : ((wordsUpTo B).filter (isMawBool S)).toFinset = expected.toFinset) :
    maw S = { w | w ∈ expected } := by
  ext w
  constructor
  · intro hw
    have hmem : w ∈ (wordsUpTo B).filter (isMawBool S) := by
      rw [List.mem_filter]
      exact ⟨mem_wordsUpTo_iff.mpr (hbd w hw), (isMawBool_eq_true_iff S w).mpr hw⟩
    have hfin : w ∈ ((wordsUpTo B).filter (isMawBool S)).toFinset := List.mem_toFinset.mpr hmem
    rw [h, List.mem_toFinset] at hfin
    exact hfin
  · intro hw
    have hfin : w ∈ expected.toFinset := List.mem_toFinset.mpr hw
    rw [← h, List.mem_toFinset, List.mem_filter] at hfin
    exact (isMawBool_eq_true_iff S w).mp hfin.2

/-- Example 1 first string `S₁ = abaab` over `Σ = {a, b, c, d} ≃ Fin 4` (`main.tex:326`). -/
def example1S1 : List (Fin 4) := [0, 1, 0, 0, 1]

/-- Example 1 second string `S₂ = aacbba` over `Σ = {a, b, c, d} ≃ Fin 4` (`main.tex:326`). -/
def example1S2 : List (Fin 4) := [0, 0, 2, 1, 1, 0]

private theorem example1S1_maw_eq :
    maw example1S1 =
      { w | w ∈ ([[2], [3], [1, 1], [0, 0, 0], [1, 0, 1], [0, 0, 1, 0]] : List (List (Fin 4))) } :=
  maw_eq_of_filter_eq_bounded example1S1 4
    (fun _ hw => length_le_of_unique_substrings (L := 3) (fun i j hi hj heq => by
      have hi' : i ≤ 2 := by simp only [example1S1, List.length_cons, List.length_nil] at hi; omega
      have hj' : j ≤ 2 := by simp only [example1S1, List.length_cons, List.length_nil] at hj; omega
      interval_cases i <;> interval_cases j <;> simp_all [example1S1]) hw)
    _ (by decide)

private theorem example1S2_maw_eq :
    maw example1S2 =
      { w | w ∈ ([[3], [0, 1], [1, 2], [2, 0], [2, 2], [0, 0, 0], [1, 0, 0], [1, 0, 2],
        [1, 1, 1], [2, 1, 0]] : List (List (Fin 4))) } :=
  maw_eq_of_filter_eq_bounded example1S2 3
    (fun _ hw => length_le_of_unique_substrings (L := 2) (fun i j hi hj heq => by
      have hi' : i ≤ 4 := by simp only [example1S2, List.length_cons, List.length_nil] at hi; omega
      have hj' : j ≤ 4 := by simp only [example1S2, List.length_cons, List.length_nil] at hj; omega
      interval_cases i <;> interval_cases j <;> simp_all [example1S2]) hw)
    _ (by decide)

/-- Example 1 (`main.tex:327`): `MAW(𝒮_{10}) = {aaba, bab, bb, c}`. -/
theorem example1_maw10 :
    mawFamily ![example1S1, example1S2] ![true, false] =
      { w | w ∈ ([[0, 0, 1, 0], [1, 0, 1], [1, 1], [2]] : List (List (Fin 4))) } := by
  rw [mawFamily_two_10, example1S1_maw_eq, example1S2_maw_eq]
  ext w
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨h1, h2⟩
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
  · rintro (rfl | rfl | rfl | rfl) <;> decide

/-- Example 1 (`main.tex:328`): `MAW(𝒮_{01}) = {ab, baa, bac, bbb, bc, ca, cba, cc}`. -/
theorem example1_maw01 :
    mawFamily ![example1S1, example1S2] ![false, true] =
      { w | w ∈ ([[0, 1], [1, 0, 0], [1, 0, 2], [1, 1, 1], [1, 2], [2, 0], [2, 1, 0],
        [2, 2]] : List (List (Fin 4))) } := by
  rw [mawFamily_two_01, example1S1_maw_eq, example1S2_maw_eq]
  ext w
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨h1, h2⟩
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

/-- Example 1 (`main.tex:329`): `MAW(𝒮_{11}) = {aaa, d}`. -/
theorem example1_maw11 :
    mawFamily ![example1S1, example1S2] ![true, true] =
      { w | w ∈ ([[0, 0, 0], [3]] : List (List (Fin 4))) } := by
  rw [mawFamily_two_11, example1S1_maw_eq, example1S2_maw_eq]
  ext w
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨h1, h2⟩
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
  · rintro (rfl | rfl) <;> decide

/-- Introduction example string `S = bbacccbaa` over `{a, b, c, d} ≃ Fin 4` (`main.tex:140`). -/
def introExampleS : List (Fin 4) := [1, 1, 0, 2, 2, 2, 1, 0, 0]

/-- Introduction example (`main.tex:142-144`):
`MAW(bbacccbaa) = {aaa, bbb, cccc, d, ab, ca, bc, aac, acb, cbb, accb, cbac, bbaa}`. -/
theorem introExample_maw :
    maw introExampleS =
      { w | w ∈ ([[0, 0, 0], [1, 1, 1], [2, 2, 2, 2], [3], [0, 1], [2, 0], [1, 2],
        [0, 0, 2], [0, 2, 1], [2, 1, 1], [0, 2, 2, 1], [2, 1, 0, 2], [1, 1, 0, 0]] :
        List (List (Fin 4))) } :=
  maw_eq_of_filter_eq_bounded introExampleS 4
    (fun _ hw => length_le_of_unique_substrings (L := 3) (fun i j hi hj heq => by
      have hi' : i ≤ 6 := by
        simp only [introExampleS, List.length_cons, List.length_nil] at hi; omega
      have hj' : j ≤ 6 := by
        simp only [introExampleS, List.length_cons, List.length_nil] at hj; omega
      interval_cases i <;> interval_cases j <;> simp_all [introExampleS]) hw)
    _ (by decide)

/-! ## Section 3: End-Positions, Equivalence Classes, and `DAWG(𝒮)` -/

/-- Set of ending positions `End_Pos_𝒮(w)` of all occurrences of `w` in the string family `S`
(`main.tex:365-369`). A pair `(i, j)` records that `w` is a suffix of the `j`-prefix of `S i`
(`0 ≤ j ≤ |S_i|`); for `w ≠ ε`, this forces `|w| ≤ j ≤ |S_i|` (1-based `1 ≤ j ≤ |S_i|`), while
for `w = ε` the inclusion of `(i, 0)` separates `[ε]_𝒮` from every nonempty substring class. -/
def endPos (S : Fin k → List α) (w : List α) : Set (Fin k × ℕ) :=
  { p | p.2 ≤ (S p.1).length ∧ w <:+ (S p.1).take p.2 }

/-- End-position equivalence relation `w ≡_𝒮 u` (`main.tex:370-371`). -/
def endPosEquiv (S : Fin k → List α) (w u : List α) : Prop :=
  endPos S w = endPos S u

/-- Equivalence class `[x]_𝒮` of `x` with respect to `≡_𝒮` (`main.tex:372-373`). -/
def endPosClass (S : Fin k → List α) (x : List α) : Set (List α) :=
  { y | endPos S y = endPos S x }

/-- Vertex set `V` of `DAWG(𝒮)` (Definition 1, `main.tex:384`). -/
def dawgVertices (S : Fin k → List α) : Set (Set (List α)) :=
  { C | ∃ x ∈ substrSetFamily S, C = endPosClass S x }

/-- Directed edge set `E` of `DAWG(𝒮)` (Definition 1, `main.tex:385`). -/
def dawgEdges (S : Fin k → List α) : Set (Set (List α) × α × Set (List α)) :=
  { e | ∃ x b, x ∈ substrSetFamily S ∧ x ++ [b] ∈ substrSetFamily S ∧
      e = (endPosClass S x, b, endPosClass S (x ++ [b])) }

/-- Suffix link set `L` of `DAWG(𝒮)` (Definition 1, `main.tex:390`). -/
def dawgSuffixLinks (S : Fin k → List α) : Set (Set (List α) × α × Set (List α)) :=
  { e | ∃ a x, x ∈ substrSetFamily S ∧ a :: x ∈ substrSetFamily S ∧
      endPosClass S (a :: x) ≠ endPosClass S x ∧
      e = (endPosClass S (a :: x), a, endPosClass S x) }

/-- Node label predicate `label(v)[i]` (`main.tex:498, 804`): `v` represents a substring
of `S i`. -/
def dawgLabel (S : Fin k → List α) (v : Set (List α)) (i : Fin k) : Prop :=
  ∃ x ∈ v, x <:+: S i

theorem mem_endPos_iff {S : Fin k → List α} {w : List α} {p : Fin k × ℕ} :
    p ∈ endPos S w ↔ p.2 ≤ (S p.1).length ∧ w <:+ (S p.1).take p.2 :=
  Iff.rfl

theorem mem_endPosClass_iff {S : Fin k → List α} {x y : List α} :
    y ∈ endPosClass S x ↔ endPos S y = endPos S x :=
  Iff.rfl

theorem mem_dawgVertices_iff {S : Fin k → List α} {C : Set (List α)} :
    C ∈ dawgVertices S ↔ ∃ x ∈ substrSetFamily S, C = endPosClass S x :=
  Iff.rfl

theorem mem_dawgEdges_iff {S : Fin k → List α} {e : Set (List α) × α × Set (List α)} :
    e ∈ dawgEdges S ↔ ∃ x b, x ∈ substrSetFamily S ∧ x ++ [b] ∈ substrSetFamily S ∧
      e = (endPosClass S x, b, endPosClass S (x ++ [b])) :=
  Iff.rfl

theorem mem_dawgSuffixLinks_iff {S : Fin k → List α} {e : Set (List α) × α × Set (List α)} :
    e ∈ dawgSuffixLinks S ↔ ∃ a x, x ∈ substrSetFamily S ∧ a :: x ∈ substrSetFamily S ∧
      endPosClass S (a :: x) ≠ endPosClass S x ∧
      e = (endPosClass S (a :: x), a, endPosClass S x) :=
  Iff.rfl

theorem mem_endPosClass_self (S : Fin k → List α) (x : List α) : x ∈ endPosClass S x :=
  Set.mem_ofPred_eq.mpr rfl

theorem endPosClass_eq_iff {S : Fin k → List α} {x y : List α} :
    endPosClass S x = endPosClass S y ↔ endPos S x = endPos S y := by
  constructor
  · intro h
    have hx : x ∈ endPosClass S y := h ▸ mem_endPosClass_self S x
    exact hx
  · intro h
    ext z
    simp [endPosClass, h]

theorem mem_endPos_of_suffix {S : Fin k → List α} {u w : List α} (h : u <:+ w) :
    endPos S w ⊆ endPos S u :=
  fun _ ⟨hle, hsuf⟩ => ⟨hle, h.trans hsuf⟩

theorem infix_iff_exists_endPos {S : Fin k → List α} {w : List α} {i : Fin k} :
    w <:+: S i ↔ ∃ j, (i, j) ∈ endPos S w := by
  constructor
  · rintro ⟨p, t, hpt⟩
    refine ⟨p.length + w.length, ?_, ?_⟩
    · rw [← hpt]; simp only [List.length_append]; omega
    · dsimp only
      rw [← hpt]
      have hlen : (p ++ w).length = p.length + w.length := List.length_append
      rw [← hlen, List.take_left]
      exact List.suffix_append p w
  · rintro ⟨j, _, hsuf⟩
    exact hsuf.isInfix.trans (List.take_prefix j (S i)).isInfix

theorem endPos_nonempty_iff [Nonempty (Fin k)] {S : Fin k → List α} {w : List α} :
    (endPos S w).Nonempty ↔ w ∈ substrSetFamily S := by
  rw [mem_substrSetFamily_iff_exists]
  constructor
  · rintro ⟨⟨i, j⟩, hij⟩
    exact ⟨i, infix_iff_exists_endPos.mpr ⟨j, hij⟩⟩
  · rintro ⟨i, hi⟩
    obtain ⟨j, hj⟩ := infix_iff_exists_endPos.mp hi
    exact ⟨(i, j), hj⟩

theorem endPos_nil (S : Fin k → List α) :
    endPos S [] = { p | p.2 ≤ (S p.1).length } := by
  ext ⟨i, j⟩
  simp [endPos]

theorem endPos_ne_endPos_nil [Nonempty (Fin k)] {S : Fin k → List α} {w : List α} (hw : w ≠ []) :
    endPos S w ≠ endPos S [] := by
  intro heq
  let i : Fin k := Classical.arbitrary _
  have h0 : (i, 0) ∈ endPos S [] := by simp [endPos]
  rw [← heq] at h0
  have hlen : w.length ≤ 0 := by
    have := h0.2.length_le
    simpa using this
  exact hw (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen))

/-- `endPos` of `w ++ [b]` depends only on `endPos S w` and `b`. -/
theorem mem_endPos_concat_iff {S : Fin k → List α} {w : List α} {b : α} {i : Fin k} {j : ℕ} :
    (i, j) ∈ endPos S (w ++ [b]) ↔
      0 < j ∧ (i, j - 1) ∈ endPos S w ∧ (S i)[j - 1]? = some b := by
  simp only [mem_endPos_iff]
  constructor
  · rintro ⟨hj, hsuf⟩
    have hpos : 0 < j := by
      have := hsuf.length_le
      simp only [List.length_append, List.length_singleton, List.length_take] at this
      omega
    have hlt : j - 1 < (S i).length := by omega
    have htake : (S i).take j = (S i).take (j - 1) ++ [(S i)[j - 1]] := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega]
      rw [List.take_succ_eq_append_getElem hlt]
    rw [htake] at hsuf
    obtain ⟨p, hp⟩ := hsuf
    rw [← List.append_assoc] at hp
    have hlast : b = (S i)[j - 1] := by
      have hsing : [b] = [(S i)[j - 1]] := List.append_inj_right' hp (by simp)
      exact (List.cons.inj hsing).1
    have hinit : p ++ w = (S i).take (j - 1) := List.append_inj_left' hp (by simp)
    refine ⟨hpos, ⟨by omega, ⟨p, hinit⟩⟩, ?_⟩
    rw [List.getElem?_eq_getElem hlt, hlast]
  · rintro ⟨hpos, ⟨hj1, ⟨p, hp⟩⟩, hchar⟩
    have hlt : j - 1 < (S i).length := by
      by_contra hge
      rw [List.getElem?_eq_none (not_lt.mp hge)] at hchar
      cases hchar
    have hget : (S i)[j - 1] = b := by
      rw [List.getElem?_eq_getElem hlt] at hchar
      exact Option.some.inj hchar
    have htake : (S i).take j = (S i).take (j - 1) ++ [b] := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega]
      rw [List.take_succ_eq_append_getElem hlt, hget]
    exact ⟨by omega, ⟨p, by rw [htake, ← hp, List.append_assoc]⟩⟩

/-- Right congruence of `≡_𝒮`: equivalent strings remain equivalent after appending `b`. -/
theorem endPos_concat_congr {S : Fin k → List α} {w u : List α} (h : endPos S w = endPos S u)
    (b : α) : endPos S (w ++ [b]) = endPos S (u ++ [b]) := by
  ext ⟨i, j⟩
  simp only [mem_endPos_concat_iff, h]

/-- Edges of `DAWG(𝒮)` are deterministic: `(v, b, z₁), (v, b, z₂) ∈ E → z₁ = z₂`. -/
theorem dawgEdges_deterministic {S : Fin k → List α} {v z₁ z₂ : Set (List α)} {b : α}
    (h₁ : (v, b, z₁) ∈ dawgEdges S) (h₂ : (v, b, z₂) ∈ dawgEdges S) : z₁ = z₂ := by
  rcases h₁ with ⟨x₁, b₁, _, _, he₁⟩
  rcases h₂ with ⟨x₂, b₂, _, _, he₂⟩
  simp only [Prod.mk.injEq] at he₁ he₂
  rcases he₁ with ⟨rfl, rfl, rfl⟩
  rcases he₂ with ⟨hv, rfl, rfl⟩
  rw [endPosClass_eq_iff] at hv ⊢
  exact endPos_concat_congr hv b

/-- Every string in a nonempty `endPosClass` has the exact same set of containing strings `S i`. -/
theorem dawgLabel_iff_forall {S : Fin k → List α} {v : Set (List α)} {i : Fin k}
    (hv : v ∈ dawgVertices S) : dawgLabel S v i ↔ ∀ x ∈ v, x <:+: S i := by
  obtain ⟨x₀, _, rfl⟩ := hv
  constructor
  · rintro ⟨x, hx, hxi⟩ y hy
    rw [infix_iff_exists_endPos] at hxi ⊢
    have hxy : endPos S y = endPos S x := hy.trans hx.symm
    rwa [hxy]
  · intro hall
    exact ⟨x₀, mem_endPosClass_self S x₀, hall x₀ (mem_endPosClass_self S x₀)⟩

theorem dawgLabel_endPosClass_iff {S : Fin k → List α} {x : List α} {i : Fin k} :
    dawgLabel S (endPosClass S x) i ↔ x <:+: S i := by
  constructor
  · rintro ⟨y, hy, hyi⟩
    rw [infix_iff_exists_endPos] at hyi ⊢
    rwa [← hy]
  · intro hxi
    exact ⟨x, mem_endPosClass_self S x, hxi⟩

/-- Any two strings in the same non-degenerate equivalence class are suffix-comparable. -/
theorem suffix_or_suffix_of_endPos_eq [Nonempty (Fin k)] {S : Fin k → List α} {w u : List α}
    (hw : w ∈ substrSetFamily S) (heq : endPos S w = endPos S u) : w <:+ u ∨ u <:+ w := by
  obtain ⟨⟨i, j⟩, hij⟩ := endPos_nonempty_iff.mpr hw
  have hu : (i, j) ∈ endPos S u := heq ▸ hij
  obtain ⟨p₁, hp₁⟩ := hij.2
  obtain ⟨p₂, hp₂⟩ := hu.2
  by_cases hle : w.length ≤ u.length
  · left
    refine ⟨p₁.drop p₂.length, ?_⟩
    have h1 : p₂ ++ u = p₁ ++ w := hp₂.trans hp₁.symm
    have hlen : p₂.length ≤ p₁.length := by
      have := congrArg List.length h1
      simp only [List.length_append] at this
      omega
    have h2 : p₁.take p₂.length = p₂ := by
      have := congrArg (List.take p₂.length) h1
      rw [List.take_left, List.take_append_of_le_length hlen] at this
      exact this.symm
    have h3 : p₂ ++ (p₁.drop p₂.length ++ w) = p₂ ++ u := by
      calc p₂ ++ (p₁.drop p₂.length ++ w)
          = (p₁.take p₂.length ++ p₁.drop p₂.length) ++ w := by rw [h2, List.append_assoc]
        _ = p₁ ++ w := by rw [List.take_append_drop]
        _ = p₂ ++ u := h1.symm
    exact List.append_cancel_left h3
  · right
    refine ⟨p₂.drop p₁.length, ?_⟩
    have h1 : p₁ ++ w = p₂ ++ u := hp₁.trans hp₂.symm
    have hlen : p₁.length ≤ p₂.length := by
      have := congrArg List.length h1
      simp only [List.length_append] at this
      omega
    have h2 : p₂.take p₁.length = p₁ := by
      have := congrArg (List.take p₁.length) h1
      rw [List.take_left, List.take_append_of_le_length hlen] at this
      exact this.symm
    have h3 : p₁ ++ (p₂.drop p₁.length ++ u) = p₁ ++ w := by
      calc p₁ ++ (p₂.drop p₁.length ++ u)
          = (p₂.take p₁.length ++ p₂.drop p₁.length) ++ u := by rw [h2, List.append_assoc]
        _ = p₂ ++ u := by rw [List.take_append_drop]
        _ = p₁ ++ w := h1.symm
    exact List.append_cancel_left h3

/-- Two equal-length strings in the same non-degenerate equivalence class are equal. -/
theorem eq_of_endPos_eq_of_length_eq [Nonempty (Fin k)] {S : Fin k → List α} {w u : List α}
    (hw : w ∈ substrSetFamily S) (heq : endPos S w = endPos S u) (hlen : w.length = u.length) :
    w = u := by
  rcases suffix_or_suffix_of_endPos_eq hw heq with ⟨p, hp⟩ | ⟨p, hp⟩
  · have : p.length = 0 := by
      have := congrArg List.length hp; simp only [List.length_append] at this; omega
    rw [List.eq_nil_of_length_eq_zero this, List.nil_append] at hp
    exact hp
  · have : p.length = 0 := by
      have := congrArg List.length hp; simp only [List.length_append] at this; omega
    rw [List.eq_nil_of_length_eq_zero this, List.nil_append] at hp
    exact hp.symm

/-- Every vertex of `DAWG(𝒮)` has a unique longest string. -/
theorem exists_unique_longest_of_mem_dawgVertices [Nonempty (Fin k)] {S : Fin k → List α}
    {v : Set (List α)} (hv : v ∈ dawgVertices S) :
    ∃! w, w ∈ v ∧ ∀ u ∈ v, u.length ≤ w.length := by
  obtain ⟨x, hx, rfl⟩ := hv
  obtain ⟨⟨i₀, j₀⟩, hij₀⟩ := endPos_nonempty_iff.mpr hx
  have hbd : ∀ u ∈ endPosClass S x, u.length ≤ j₀ := fun u hu => by
    have hu' : (i₀, j₀) ∈ endPos S u := hu.symm ▸ hij₀
    exact hu'.2.length_le.trans (List.length_take_le j₀ (S i₀))
  let P : ℕ → Prop := fun m => ∃ u ∈ endPosClass S x, u.length = m
  have hne : ∃ m, P m := ⟨x.length, x, mem_endPosClass_self S x, rfl⟩
  have hle : ∀ m, P m → m ≤ j₀ := fun _ ⟨u, hu, hm⟩ => hm ▸ hbd u hu
  classical
  let s : Finset ℕ := (Finset.range (j₀ + 1)).filter P
  have hs_ne : s.Nonempty := by
    obtain ⟨m, hm⟩ := hne
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hle m hm)), hm⟩⟩
  let M := s.max' hs_ne
  have hM_mem : P M := (Finset.mem_filter.mp (Finset.max'_mem s hs_ne)).2
  obtain ⟨w, hw, hwlen⟩ := hM_mem
  refine ⟨w, ⟨hw, fun u hu => ?_⟩, fun w' ⟨hw', hmax'⟩ => ?_⟩
  · have hum : u.length ∈ s :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbd u hu)), u, hu, rfl⟩
    exact hwlen ▸ Finset.le_max' s u.length hum
  · have hlen_eq : w'.length = w.length :=
      le_antisymm (by
        have hwm : w'.length ∈ s :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbd w' hw')), w', hw', rfl⟩
        exact hwlen ▸ Finset.le_max' s w'.length hwm) (hmax' w hw)
    have hw_sub : w ∈ substrSetFamily S :=
      endPos_nonempty_iff.mp (hw.symm ▸ endPos_nonempty_iff.mpr hx)
    exact (eq_of_endPos_eq_of_length_eq hw_sub (hw.trans hw'.symm) hlen_eq.symm).symm

/-- Every vertex of `DAWG(𝒮)` has a unique shortest string. -/
theorem exists_unique_shortest_of_mem_dawgVertices [Nonempty (Fin k)] {S : Fin k → List α}
    {v : Set (List α)} (hv : v ∈ dawgVertices S) :
    ∃! w, w ∈ v ∧ ∀ u ∈ v, w.length ≤ u.length := by
  obtain ⟨x, hx, rfl⟩ := hv
  classical
  let P : ℕ → Prop := fun m => ∃ u ∈ endPosClass S x, u.length = m
  have hne : ∃ m, P m := ⟨x.length, x, mem_endPosClass_self S x, rfl⟩
  obtain ⟨w, hw, hwlen⟩ := Nat.find_spec hne
  refine ⟨w, ⟨hw, fun u hu => hwlen ▸ Nat.find_min' hne ⟨u, hu, rfl⟩⟩, fun w' ⟨hw', hmin'⟩ => ?_⟩
  have hlen_eq : w'.length = w.length :=
    le_antisymm (hmin' w hw) (hwlen ▸ Nat.find_min' hne ⟨w', hw', rfl⟩)
  have hw_sub : w ∈ substrSetFamily S :=
    endPos_nonempty_iff.mp (hw.symm ▸ endPos_nonempty_iff.mpr hx)
  exact (eq_of_endPos_eq_of_length_eq hw_sub (hw.trans hw'.symm) hlen_eq.symm).symm

/-- Convexity of equivalence classes under suffixes: if `w₁ <:+ u <:+ w₂` and `w₁ ≡_𝒮 w₂`,
then `u ≡_𝒮 w₁`. -/
theorem endPos_eq_of_suffix_between {S : Fin k → List α} {w₁ u w₂ : List α}
    (h₁ : w₁ <:+ u) (h₂ : u <:+ w₂) (heq : endPos S w₁ = endPos S w₂) :
    endPos S u = endPos S w₁ := by
  apply Set.Subset.antisymm
  · exact mem_endPos_of_suffix h₁
  · rw [heq]; exact mem_endPos_of_suffix h₂

/-- Suffix-link characterization (`main.tex:390, 503-510`): if `a :: u` is the shortest string of
vertex `v ∈ dawgVertices S`, then `u` is the unique longest string of `[u]_𝒮`, and
`(v, a, [u]_𝒮) ∈ dawgSuffixLinks S`. -/
theorem suffixLink_of_shortest [Nonempty (Fin k)] {S : Fin k → List α}
    {a : α} {u : List α}
    (hau : a :: u ∈ substrSetFamily S)
    (hmin : ∀ w ∈ endPosClass S (a :: u), (a :: u).length ≤ w.length) :
    (∀ w ∈ endPosClass S u, w.length ≤ u.length) ∧
      (endPosClass S (a :: u), a, endPosClass S u) ∈ dawgSuffixLinks S := by
  have hu_sub : u ∈ substrSetFamily S :=
    substrSetFamily_closed_infix (List.tail_suffix (a :: u)).isInfix hau
  have hne : endPosClass S (a :: u) ≠ endPosClass S u := by
    intro heq
    have hu_in : u ∈ endPosClass S (a :: u) := heq ▸ mem_endPosClass_self S u
    have hle := hmin u hu_in
    simp at hle
  refine ⟨fun w hw => ?_, ⟨a, u, hu_sub, hau, hne, rfl⟩⟩
  by_contra hgt
  push Not at hgt
  rcases suffix_or_suffix_of_endPos_eq hu_sub hw.symm with huw | hwu
  · obtain ⟨p, hp⟩ := huw
    have hp_ne : p ≠ [] := by
      intro hnil; rw [hnil, List.nil_append] at hp; rw [hp] at hgt; exact lt_irrefl _ hgt
    let c := p.getLast hp_ne
    have hcu_suf : c :: u <:+ w := by
      refine ⟨p.dropLast, ?_⟩
      have h1 := congrArg (· ++ u) (List.dropLast_append_getLast hp_ne)
      rw [hp] at h1
      simpa [c, List.append_assoc] using h1
    have hcu_eq : endPos S (c :: u) = endPos S u :=
      endPos_eq_of_suffix_between (List.suffix_cons c u) hcu_suf hw.symm
    obtain ⟨⟨i, j⟩, hij⟩ := endPos_nonempty_iff.mpr hau
    have hiu : (i, j) ∈ endPos S u := mem_endPos_of_suffix (List.suffix_cons a u) hij
    have hic : (i, j) ∈ endPos S (c :: u) := hcu_eq.symm ▸ hiu
    have hca : a = c := by
      obtain ⟨p₁, hp₁⟩ := hij.2
      obtain ⟨p₂, hp₂⟩ := hic.2
      have hlen_eq : p₁.length = p₂.length := by
        have h := congrArg List.length (hp₁.trans hp₂.symm)
        simp only [List.length_append, List.length_cons] at h
        omega
      have htail := congrArg (List.drop p₁.length) (hp₁.trans hp₂.symm)
      rw [List.drop_left, hlen_eq, List.drop_left] at htail
      exact (List.cons.inj htail).1
    subst hca
    exact hne (endPosClass_eq_iff.mpr hcu_eq)
  · exact absurd hwu.length_le (not_le.mpr hgt)

/-- **Fundamental DAWG–MAW Structural Theorem (`main.tex:503-511, 808-812`)**:
If `a :: (u ++ [b]) ∈ MAW(S_i)` for some `i : Fin k`, then:
1. `a :: u` is the unique shortest string of `[a :: u]_𝒮`,
2. `u` is the unique longest string of `[u]_𝒮`,
3. `([a :: u]_𝒮, a, [u]_𝒮) ∈ dawgSuffixLinks S`, and
4. `([u]_𝒮, b, [u ++ [b]]_𝒮) ∈ dawgEdges S`. -/
theorem dawg_maw_structural {S : Fin k → List α} {a b : α} {u : List α} {i : Fin k}
    (hmaw : a :: (u ++ [b]) ∈ maw (S i)) :
    (∀ w ∈ endPosClass S (a :: u), (a :: u).length ≤ w.length) ∧
    (∀ w ∈ endPosClass S u, w.length ≤ u.length) ∧
    (endPosClass S (a :: u), a, endPosClass S u) ∈ dawgSuffixLinks S ∧
    (endPosClass S u, b, endPosClass S (u ++ [b])) ∈ dawgEdges S := by
  have : Nonempty (Fin k) := ⟨i⟩
  obtain ⟨hnot, hau_i, hub_i⟩ := mem_maw_cons_append_iff.mp hmaw
  have hau_sub : a :: u ∈ substrSetFamily S := Or.inr ⟨i, hau_i⟩
  have hu_sub : u ∈ substrSetFamily S :=
    substrSetFamily_closed_infix (List.tail_suffix (a :: u)).isInfix hau_sub
  have hub_sub : u ++ [b] ∈ substrSetFamily S := Or.inr ⟨i, hub_i⟩
  have hmin : ∀ w ∈ endPosClass S (a :: u), (a :: u).length ≤ w.length := by
    intro w hw
    by_contra hlt
    push Not at hlt
    rcases suffix_or_suffix_of_endPos_eq hau_sub hw.symm with haw | hwa
    · exact absurd haw.length_le (not_le.mpr hlt)
    · have hwu : w <:+ u := by
        obtain ⟨p, hp⟩ := hwa
        cases p with
        | nil => simp only [List.nil_append] at hp; rw [hp] at hlt; exact absurd hlt (lt_irrefl _)
        | cons c p' =>
          rw [List.cons_append] at hp
          exact ⟨p', (List.cons.inj hp).2⟩
      have heq_u : endPos S u = endPos S w :=
        endPos_eq_of_suffix_between hwu (List.suffix_cons a u) hw
      have heq_ua : endPos S u = endPos S (a :: u) := heq_u.trans hw
      have heq_ub : endPos S (u ++ [b]) = endPos S (a :: (u ++ [b])) :=
        endPos_concat_congr heq_ua b
      obtain ⟨j, hj⟩ := infix_iff_exists_endPos.mp hub_i
      have hj' : (i, j) ∈ endPos S (a :: (u ++ [b])) := heq_ub ▸ hj
      exact hnot (infix_iff_exists_endPos.mpr ⟨j, hj'⟩)
  obtain ⟨hmax, hslink⟩ := suffixLink_of_shortest hau_sub hmin
  exact ⟨hmin, hmax, hslink, ⟨u, b, hu_sub, hub_sub, rfl⟩⟩

end Papers.arxiv_2307_01967
