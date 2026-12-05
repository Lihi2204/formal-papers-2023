module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumin Huang, Sergey Kitaev, Artem Pyatkin,
   "An embedding technique in the study of word-representabiliy of graphs", arXiv:2312.10377 (v1),
   https://arxiv.org/abs/2312.10377. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10377.Defs

/-!
# Binary Word Forms, 3-Colorability of $S(n,2)$, $S(2,k)$ Non-Representability, and $SP(n)$

This module formalizes the binary word-form preliminaries, the canonical 3-coloring and
word-representability of $S(n, 2) = S_0(n, 2)$, the non-word-representability of $S(2, k)$ for
$k \ge 3$ via an induced 5-wheel $W_5 \hookrightarrow S(2, 3)$, and the word-representability of
the simplified graph of overlapping permutations $SP(n)$ for all $n$ from Sumin Huang, Sergey
Kitaev, and Artem Pyatkin, "An embedding technique in the study of word-representabiliy of graphs"
(`arXiv:2312.10377v1`), under standard Lean axioms.

## Main declarations

- **Binary word forms and prefix-drop lemmas**: `IsEOne`, `IsEZero`, `IsOOne`, `IsOZero`, `IsAOne`,
  `IsAZero`, `IsBOne`, `IsBZero`, `WordSeq`, `observation_one_eOne_bZero`,
  `observation_one_eZero_bOne`, `observation_one_oOne_bZero`, `observation_one_oZero_bOne`,
  `split_leading_run`, `split_leading_run_unique`.
- **Canonical 3-coloring of $S(n, 2)$ and $S(2, k)$ non-representability**: `S0Color`,
  `HasEvenRed`, `HasEvenBlue`, `HasEvenGreen`, `HasOddRed`, `HasOddBlue`, `HasOddGreen`,
  `binaryWordColor`, `simplifiedDeBruijnTwoColoring`, `simplifiedDeBruijnGraph_two_colorable_three`,
  `isWordRepresentable_simplifiedDeBruijnGraph_two`,
  `isWordRepresentable_subSimplifiedDeBruijnGraph_zero_two`,
  `wheelGraphFiveEmbSimplifiedDeBruijnTwoThree`,
  `not_isWordRepresentable_simplifiedDeBruijnGraph_two_three`,
  `not_isWordRepresentable_simplifiedDeBruijnGraph_two_of_le`,
  `not_isWordRepresentable_subSimplifiedDeBruijnGraph_zero_two`.
- **Word-representability of $SP(n)$**: `permSignature`, `permSignatureHom`, `threeColorDigraph`,
  `isOrientationOf_threeColorDigraph`, `overlappingPermGraph_isSemiTransitiveOrientable`,
  `overlappingPermGraph_isWordRepresentable`.

## Source correspondence

Corresponds to `simpl-deBruijn-final.tex`:
- Section 1.3 (`\label{S0n2-thm}`(i)–(ii)): `isWordRepresentable_simplifiedDeBruijnGraph_two`,
  `isWordRepresentable_subSimplifiedDeBruijnGraph_zero_two`,
  `wheelGraphFiveEmbSimplifiedDeBruijnTwoThree`,
  `not_isWordRepresentable_simplifiedDeBruijnGraph_two_three`,
  `not_isWordRepresentable_simplifiedDeBruijnGraph_two_of_le`,
  `not_isWordRepresentable_subSimplifiedDeBruijnGraph_zero_two`.
- Section 1.4 (`\label{thmspn}`): `overlappingPermGraph_isWordRepresentable`.
- Section 2 (`\label{obs2}`): `IsEOne`, `IsEZero`, `IsOOne`, `IsOZero`, `IsAOne`, `IsAZero`,
  `IsBOne`, `IsBZero`, `WordSeq`, `observation_one_eOne_bZero`, `observation_one_eZero_bOne`,
  `observation_one_oOne_bZero`, `observation_one_oZero_bOne`, `S0Color`, `HasEvenRed`,
  `HasEvenBlue`, `HasEvenGreen`, `HasOddRed`, `HasOddBlue`, `HasOddGreen`,
  `simplifiedDeBruijnTwoColoring`, `simplifiedDeBruijnGraph_two_colorable_three`.
- Section 3 (`\label{SP(n)-sec}`): `permSignature`, `permSignatureHom`, `threeColorDigraph`,
  `isOrientationOf_threeColorDigraph`, `overlappingPermGraph_isSemiTransitiveOrientable`,
  `overlappingPermGraph_isWordRepresentable`.
-/

@[expose] public section

open scoped SimpleGraph

namespace Papers.arxiv_2312_10377

open SimpleGraph

/-! ### 1. Binary Word Forms and Leading-Run Decompositions -/

section BinaryWordForms

/-- A binary word has form `e₁` if it has positive even length and consists solely of `1`s. -/
def IsEOne (w : List (Fin 2)) : Prop := 0 < w.length ∧ Even w.length ∧ ∀ x ∈ w, x = 1

/-- Definitional unfolding of `IsEOne`. -/
lemma isEOne_def (w : List (Fin 2)) :
    IsEOne w = (0 < w.length ∧ Even w.length ∧ ∀ x ∈ w, x = 1) := rfl

/-- Characterization of `IsEOne` via positive even length and all-`1` entries. -/
@[simp, grind =] lemma isEOne_iff {w : List (Fin 2)} :
    IsEOne w ↔ 0 < w.length ∧ Even w.length ∧ ∀ x ∈ w, x = 1 := Iff.rfl

/-- Decidability of `IsEOne` on finite binary words. -/
instance instDecidablePredIsEOne : DecidablePred IsEOne :=
  fun w ↦ inferInstanceAs (Decidable (0 < w.length ∧ Even w.length ∧ ∀ x ∈ w, x = 1))

/-- A binary word has form `e₀` if it has positive even length and consists solely of `0`s. -/
def IsEZero (w : List (Fin 2)) : Prop := 0 < w.length ∧ Even w.length ∧ ∀ x ∈ w, x = 0

/-- Definitional unfolding of `IsEZero`. -/
lemma isEZero_def (w : List (Fin 2)) :
    IsEZero w = (0 < w.length ∧ Even w.length ∧ ∀ x ∈ w, x = 0) := rfl

/-- Characterization of `IsEZero` via positive even length and all-`0` entries. -/
@[simp, grind =] lemma isEZero_iff {w : List (Fin 2)} :
    IsEZero w ↔ 0 < w.length ∧ Even w.length ∧ ∀ x ∈ w, x = 0 := Iff.rfl

/-- Decidability of `IsEZero` on finite binary words. -/
instance instDecidablePredIsEZero : DecidablePred IsEZero :=
  fun w ↦ inferInstanceAs (Decidable (0 < w.length ∧ Even w.length ∧ ∀ x ∈ w, x = 0))

/-- A binary word has form `o₁` if it has odd length and consists solely of `1`s. -/
def IsOOne (w : List (Fin 2)) : Prop := Odd w.length ∧ ∀ x ∈ w, x = 1

/-- Definitional unfolding of `IsOOne`. -/
lemma isOOne_def (w : List (Fin 2)) : IsOOne w = (Odd w.length ∧ ∀ x ∈ w, x = 1) := rfl

/-- Characterization of `IsOOne` via odd length and all-`1` entries. -/
@[simp, grind =] lemma isOOne_iff {w : List (Fin 2)} :
    IsOOne w ↔ Odd w.length ∧ ∀ x ∈ w, x = 1 := Iff.rfl

/-- Decidability of `IsOOne` on finite binary words. -/
instance instDecidablePredIsOOne : DecidablePred IsOOne :=
  fun w ↦ inferInstanceAs (Decidable (Odd w.length ∧ ∀ x ∈ w, x = 1))

/-- A binary word has form `o₀` if it has odd length and consists solely of `0`s. -/
def IsOZero (w : List (Fin 2)) : Prop := Odd w.length ∧ ∀ x ∈ w, x = 0

/-- Definitional unfolding of `IsOZero`. -/
lemma isOZero_def (w : List (Fin 2)) : IsOZero w = (Odd w.length ∧ ∀ x ∈ w, x = 0) := rfl

/-- Characterization of `IsOZero` via odd length and all-`0` entries. -/
@[simp, grind =] lemma isOZero_iff {w : List (Fin 2)} :
    IsOZero w ↔ Odd w.length ∧ ∀ x ∈ w, x = 0 := Iff.rfl

/-- Decidability of `IsOZero` on finite binary words. -/
instance instDecidablePredIsOZero : DecidablePred IsOZero :=
  fun w ↦ inferInstanceAs (Decidable (Odd w.length ∧ ∀ x ∈ w, x = 0))

/-- A binary word has form `a₁` if it is nonempty and begins with `1`. -/
def IsAOne (w : List (Fin 2)) : Prop := w.head? = some 1

/-- Definitional unfolding of `IsAOne`. -/
lemma isAOne_def (w : List (Fin 2)) : IsAOne w = (w.head? = some 1) := rfl

/-- Characterization of `IsAOne` via `w.head? = some 1`. -/
@[simp, grind =] lemma isAOne_iff {w : List (Fin 2)} : IsAOne w ↔ w.head? = some 1 := Iff.rfl

/-- Decidability of `IsAOne` on finite binary words. -/
instance instDecidablePredIsAOne : DecidablePred IsAOne :=
  fun w ↦ inferInstanceAs (Decidable (w.head? = some 1))

/-- A binary word has form `a₀` if it is nonempty and begins with `0`. -/
def IsAZero (w : List (Fin 2)) : Prop := w.head? = some 0

/-- Definitional unfolding of `IsAZero`. -/
lemma isAZero_def (w : List (Fin 2)) : IsAZero w = (w.head? = some 0) := rfl

/-- Characterization of `IsAZero` via `w.head? = some 0`. -/
@[simp, grind =] lemma isAZero_iff {w : List (Fin 2)} : IsAZero w ↔ w.head? = some 0 := Iff.rfl

/-- Decidability of `IsAZero` on finite binary words. -/
instance instDecidablePredIsAZero : DecidablePred IsAZero :=
  fun w ↦ inferInstanceAs (Decidable (w.head? = some 0))

/-- A binary word has form `b₁` if it is empty or begins with `1`. -/
def IsBOne (w : List (Fin 2)) : Prop := w = [] ∨ IsAOne w

/-- Definitional unfolding of `IsBOne`. -/
lemma isBOne_def (w : List (Fin 2)) : IsBOne w = (w = [] ∨ IsAOne w) := rfl

/-- Characterization of `IsBOne` as either the empty word or a word of form `a₁`. -/
@[simp, grind =] lemma isBOne_iff {w : List (Fin 2)} : IsBOne w ↔ w = [] ∨ IsAOne w := Iff.rfl

/-- Decidability of `IsBOne` on finite binary words. -/
instance instDecidablePredIsBOne : DecidablePred IsBOne :=
  fun w ↦ inferInstanceAs (Decidable (w = [] ∨ IsAOne w))

/-- A binary word has form `b₀` if it is empty or begins with `0`. -/
def IsBZero (w : List (Fin 2)) : Prop := w = [] ∨ IsAZero w

/-- Definitional unfolding of `IsBZero`. -/
lemma isBZero_def (w : List (Fin 2)) : IsBZero w = (w = [] ∨ IsAZero w) := rfl

/-- Characterization of `IsBZero` as either the empty word or a word of form `a₀`. -/
@[simp, grind =] lemma isBZero_iff {w : List (Fin 2)} : IsBZero w ↔ w = [] ∨ IsAZero w := Iff.rfl

/-- Decidability of `IsBZero` on finite binary words. -/
instance instDecidablePredIsBZero : DecidablePred IsBZero :=
  fun w ↦ inferInstanceAs (Decidable (w = [] ∨ IsAZero w))

/-- Concatenation of two list predicates: `WordSeq P Q w` holds when `w = u ++ v` with `P u` and
`Q v`. -/
def WordSeq {α : Type*} (P Q : List α → Prop) (w : List α) : Prop :=
  ∃ u v : List α, w = u ++ v ∧ P u ∧ Q v

/-- Definitional unfolding of `WordSeq`. -/
lemma wordSeq_def {α : Type*} (P Q : List α → Prop) (w : List α) :
    WordSeq P Q w = (∃ u v : List α, w = u ++ v ∧ P u ∧ Q v) := rfl

/-- Characterization of `WordSeq P Q w` via decomposition `w = u ++ v` satisfying `P u` and `Q v`.
-/
@[simp, grind =] lemma wordSeq_iff {α : Type*} {P Q : List α → Prop} {w : List α} :
    WordSeq P Q w ↔ ∃ u v : List α, w = u ++ v ∧ P u ∧ Q v := Iff.rfl

section FormBasics

private lemma fin_two_cases (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

/-- Every word of form `e₁` has positive length. -/
lemma IsEOne.length_pos {w : List (Fin 2)} (h : IsEOne w) : 0 < w.length := h.1

private lemma IsEOne.two_le_length {w : List (Fin 2)} (h : IsEOne w) : 2 ≤ w.length := by
  have := h.1; have := Nat.even_iff.mp h.2.1; omega

/-- Every word of form `e₁` is nonempty. -/
lemma IsEOne.ne_nil {w : List (Fin 2)} (h : IsEOne w) : w ≠ [] := List.ne_nil_of_length_pos h.1

/-- Every word of form `e₁` has first letter `1`. -/
lemma IsEOne.head?_eq {w : List (Fin 2)} (h : IsEOne w) : w.head? = some 1 := by
  cases w with | nil => simp at h | cons a _ => simp [h.2.2 a List.mem_cons_self]

/-- Every word of form `e₁` also has form `a₁`. -/
lemma IsEOne.isAOne {w : List (Fin 2)} (h : IsEOne w) : IsAOne w := h.head?_eq

/-- Every word of form `e₁` also has form `b₁`. -/
lemma IsEOne.isBOne {w : List (Fin 2)} (h : IsEOne w) : IsBOne w := .inr h.isAOne

/-- Every word of form `e₀` has positive length. -/
lemma IsEZero.length_pos {w : List (Fin 2)} (h : IsEZero w) : 0 < w.length := h.1

/-- Every word of form `e₀` is nonempty. -/
lemma IsEZero.ne_nil {w : List (Fin 2)} (h : IsEZero w) : w ≠ [] := List.ne_nil_of_length_pos h.1

/-- Every word of form `e₀` has first letter `0`. -/
lemma IsEZero.head?_eq {w : List (Fin 2)} (h : IsEZero w) : w.head? = some 0 := by
  cases w with | nil => simp at h | cons a _ => simp [h.2.2 a List.mem_cons_self]

/-- Every word of form `e₀` also has form `a₀`. -/
lemma IsEZero.isAZero {w : List (Fin 2)} (h : IsEZero w) : IsAZero w := h.head?_eq

/-- Every word of form `e₀` also has form `b₀`. -/
lemma IsEZero.isBZero {w : List (Fin 2)} (h : IsEZero w) : IsBZero w := .inr h.isAZero

/-- Every word of form `o₁` has positive length. -/
lemma IsOOne.length_pos {w : List (Fin 2)} (h : IsOOne w) : 0 < w.length := by
  have := Nat.odd_iff.mp h.1; omega

/-- Every word of form `o₁` is nonempty. -/
lemma IsOOne.ne_nil {w : List (Fin 2)} (h : IsOOne w) : w ≠ [] :=
  List.ne_nil_of_length_pos h.length_pos

/-- Every word of form `o₁` has first letter `1`. -/
lemma IsOOne.head?_eq {w : List (Fin 2)} (h : IsOOne w) : w.head? = some 1 := by
  cases w with | nil => simp at h | cons a _ => simp [h.2 a List.mem_cons_self]

/-- Every word of form `o₁` also has form `a₁`. -/
lemma IsOOne.isAOne {w : List (Fin 2)} (h : IsOOne w) : IsAOne w := h.head?_eq

/-- Every word of form `o₁` also has form `b₁`. -/
lemma IsOOne.isBOne {w : List (Fin 2)} (h : IsOOne w) : IsBOne w := .inr h.isAOne

/-- Every word of form `o₀` has positive length. -/
lemma IsOZero.length_pos {w : List (Fin 2)} (h : IsOZero w) : 0 < w.length := by
  have := Nat.odd_iff.mp h.1; omega

/-- Every word of form `o₀` is nonempty. -/
lemma IsOZero.ne_nil {w : List (Fin 2)} (h : IsOZero w) : w ≠ [] :=
  List.ne_nil_of_length_pos h.length_pos

/-- Every word of form `o₀` has first letter `0`. -/
lemma IsOZero.head?_eq {w : List (Fin 2)} (h : IsOZero w) : w.head? = some 0 := by
  cases w with | nil => simp at h | cons a _ => simp [h.2 a List.mem_cons_self]

/-- Every word of form `o₀` also has form `a₀`. -/
lemma IsOZero.isAZero {w : List (Fin 2)} (h : IsOZero w) : IsAZero w := h.head?_eq

/-- Every word of form `o₀` also has form `b₀`. -/
lemma IsOZero.isBZero {w : List (Fin 2)} (h : IsOZero w) : IsBZero w := .inr h.isAZero

/-- Every word of form `a₁` is nonempty. -/
lemma IsAOne.ne_nil {w : List (Fin 2)} (h : IsAOne w) : w ≠ [] := by
  cases w with | nil => simp at h | cons _ _ => simp

/-- Every word of form `a₀` is nonempty. -/
lemma IsAZero.ne_nil {w : List (Fin 2)} (h : IsAZero w) : w ≠ [] := by
  cases w with | nil => simp at h | cons _ _ => simp

/-- A binary word has form `a₁` if and only if it is `1 :: t` for some tail `t`. -/
lemma isAOne_iff_exists_cons {w : List (Fin 2)} : IsAOne w ↔ ∃ t, w = 1 :: t := by
  cases w with | nil => simp | cons _ t =>
    exact ⟨fun h ↦ ⟨t, by simpa [isAOne_iff] using h⟩, fun ⟨_, h⟩ ↦ by cases h; rfl⟩

/-- A binary word has form `a₀` if and only if it is `0 :: t` for some tail `t`. -/
lemma isAZero_iff_exists_cons {w : List (Fin 2)} : IsAZero w ↔ ∃ t, w = 0 :: t := by
  cases w with | nil => simp | cons _ t =>
    exact ⟨fun h ↦ ⟨t, by simpa [isAZero_iff] using h⟩, fun ⟨_, h⟩ ↦ by cases h; rfl⟩

/-- Appending any suffix preserves form `a₁`. -/
lemma isAOne_append_left {u v : List (Fin 2)} (hu : IsAOne u) : IsAOne (u ++ v) := by
  obtain ⟨_, rfl⟩ := isAOne_iff_exists_cons.mp hu; simp

/-- Appending any suffix preserves form `a₀`. -/
lemma isAZero_append_left {u v : List (Fin 2)} (hu : IsAZero u) : IsAZero (u ++ v) := by
  obtain ⟨_, rfl⟩ := isAZero_iff_exists_cons.mp hu; simp

private lemma isConst_cons {a : Fin 2} {w : List (Fin 2)} (hw : ∀ x ∈ w, x = a) :
    ∀ x ∈ a :: w, x = a := fun _ hx ↦ (List.mem_cons.mp hx).elim id (hw _)

private def flipBit (a : Fin 2) : Fin 2 := 1 - a
private def flipWord (w : List (Fin 2)) : List (Fin 2) := w.map flipBit
private lemma flipBit_flipBit (a : Fin 2) : flipBit (flipBit a) = a := by fin_cases a <;> decide
private lemma flipWord_flipWord (w : List (Fin 2)) : flipWord (flipWord w) = w := by
  simp [flipWord, List.map_map, Function.comp_def, flipBit_flipBit]
private lemma flipWord_length (w : List (Fin 2)) : (flipWord w).length = w.length :=
  List.length_map _
private lemma flipWord_append (u v : List (Fin 2)) :
    flipWord (u ++ v) = flipWord u ++ flipWord v := List.map_append
private lemma flipWord_drop (k : ℕ) (w : List (Fin 2)) :
    flipWord (w.drop k) = (flipWord w).drop k := by simp [flipWord]
private lemma forall_flipWord {a : Fin 2} {w : List (Fin 2)} :
    (∀ x ∈ flipWord w, x = flipBit a) ↔ ∀ x ∈ w, x = a := by
  simp only [flipWord, List.mem_map]
  exact ⟨fun h x hx ↦
      flipBit_flipBit x ▸ flipBit_flipBit a ▸ congrArg flipBit (h _ ⟨x, hx, rfl⟩),
    fun h _ ⟨x, hx, heq⟩ ↦ heq ▸ congrArg flipBit (h x hx)⟩
private lemma isEOne_flipWord {w : List (Fin 2)} : IsEOne (flipWord w) ↔ IsEZero w := by
  simp only [isEOne_iff, isEZero_iff, flipWord_length]
  exact and_congr Iff.rfl (and_congr Iff.rfl (forall_flipWord (a := 0)))
private lemma isEZero_flipWord {w : List (Fin 2)} : IsEZero (flipWord w) ↔ IsEOne w := by
  rw [← isEOne_flipWord, flipWord_flipWord]
private lemma isOOne_flipWord {w : List (Fin 2)} : IsOOne (flipWord w) ↔ IsOZero w := by
  simp only [isOOne_iff, isOZero_iff, flipWord_length]
  exact and_congr Iff.rfl (forall_flipWord (a := 0))
private lemma isOZero_flipWord {w : List (Fin 2)} : IsOZero (flipWord w) ↔ IsOOne w := by
  rw [← isOOne_flipWord, flipWord_flipWord]
private lemma isAOne_flipWord {w : List (Fin 2)} : IsAOne (flipWord w) ↔ IsAZero w := by
  cases w with | nil => simp [flipWord] | cons a _ => rcases fin_two_cases a with rfl | rfl <;>
    simp [flipWord, flipBit]
private lemma isAZero_flipWord {w : List (Fin 2)} : IsAZero (flipWord w) ↔ IsAOne w := by
  rw [← isAOne_flipWord, flipWord_flipWord]
private lemma isBOne_flipWord {w : List (Fin 2)} : IsBOne (flipWord w) ↔ IsBZero w := by
  rw [isBOne_iff, isBZero_iff, isAOne_flipWord, flipWord, List.map_eq_nil_iff]
private lemma isBZero_flipWord {w : List (Fin 2)} : IsBZero (flipWord w) ↔ IsBOne w := by
  rw [← isBOne_flipWord, flipWord_flipWord]
private lemma wordSeq_flipWord {P Q P' Q' : List (Fin 2) → Prop}
    (hP : ∀ u, P (flipWord u) ↔ P' u) (hQ : ∀ v, Q (flipWord v) ↔ Q' v)
    {w : List (Fin 2)} : WordSeq P Q (flipWord w) ↔ WordSeq P' Q' w :=
  ⟨fun ⟨u, v, heq, hu, hv⟩ ↦ ⟨flipWord u, flipWord v,
      by have := congrArg flipWord heq; simpa [flipWord_flipWord, flipWord_append] using this,
      (hP _).mp (by simpa [flipWord_flipWord] using hu),
      (hQ _).mp (by simpa [flipWord_flipWord] using hv)⟩,
   fun ⟨u, v, heq, hu, hv⟩ ↦
      ⟨flipWord u, flipWord v, by rw [heq, flipWord_append], (hP u).mpr hu, (hQ v).mpr hv⟩⟩

private lemma isOOne_drop_one_of_isEOne {w : List (Fin 2)} (h : IsEOne w) : IsOOne (w.drop 1) :=
  ⟨by rw [List.length_drop, Nat.odd_iff]; have := h.two_le_length
      have := Nat.even_iff.mp h.2.1; omega, fun x hx ↦ h.2.2 x (List.mem_of_mem_drop hx)⟩

private lemma isEOne_or_nil_drop_one_of_isOOne {w : List (Fin 2)} (h : IsOOne w) :
    IsEOne (w.drop 1) ∨ w.drop 1 = [] := by
  by_cases hlen : w.length = 1
  · right; rw [List.drop_eq_nil_iff]; omega
  · left; have := h.length_pos; have := Nat.odd_iff.mp h.1
    exact ⟨by simp; omega, by rw [List.length_drop, Nat.even_iff]; omega,
      fun x hx ↦ h.2 x (List.mem_of_mem_drop hx)⟩

private lemma drop_one_append_of_ne_nil {α : Type*} {u v : List α} (hu : u ≠ []) :
    (u ++ v).drop 1 = u.drop 1 ++ v := by
  cases u with | nil => exact absurd rfl hu | cons _ _ => simp

/-- Dropping the first letter of a word of form `e₁ b₀` yields a word of form `o₁ b₀`. -/
theorem observation_one_eOne_bZero {w : List (Fin 2)} (h : WordSeq IsEOne IsBZero w) :
    WordSeq IsOOne IsBZero (w.drop 1) := by
  obtain ⟨u, v, rfl, hu, hv⟩ := h
  exact ⟨u.drop 1, v, drop_one_append_of_ne_nil hu.ne_nil, isOOne_drop_one_of_isEOne hu, hv⟩

/-- Dropping the first letter of a word of form `e₀ b₁` yields a word of form `o₀ b₁`. -/
theorem observation_one_eZero_bOne {w : List (Fin 2)} (h : WordSeq IsEZero IsBOne w) :
    WordSeq IsOZero IsBOne (w.drop 1) :=
  (wordSeq_flipWord (fun _ ↦ isOOne_flipWord) (fun _ ↦ isBZero_flipWord)).mp
    (flipWord_drop 1 w ▸ observation_one_eOne_bZero
      ((wordSeq_flipWord (fun _ ↦ isEOne_flipWord) (fun _ ↦ isBZero_flipWord)).mpr h))

/-- Dropping the first letter of a word of form `o₁ b₀` yields a word of form `e₁ b₀` or `b₀`. -/
theorem observation_one_oOne_bZero {w : List (Fin 2)} (h : WordSeq IsOOne IsBZero w) :
    WordSeq IsEOne IsBZero (w.drop 1) ∨ IsBZero (w.drop 1) := by
  obtain ⟨u, v, rfl, hu, hv⟩ := h; rw [drop_one_append_of_ne_nil hu.ne_nil]
  exact (isEOne_or_nil_drop_one_of_isOOne hu).elim (fun h1 ↦ .inl ⟨u.drop 1, v, rfl, h1, hv⟩)
    (fun h1 ↦ .inr (by simpa [h1] using hv))

/-- Dropping the first letter of a word of form `o₀ b₁` yields a word of form `e₀ b₁` or `b₁`. -/
theorem observation_one_oZero_bOne {w : List (Fin 2)} (h : WordSeq IsOZero IsBOne w) :
    WordSeq IsEZero IsBOne (w.drop 1) ∨ IsBOne (w.drop 1) := by
  have h' := observation_one_oOne_bZero
    ((wordSeq_flipWord (fun _ ↦ isOOne_flipWord) (fun _ ↦ isBZero_flipWord)).mpr h)
  rw [← flipWord_drop] at h'
  exact h'.imp ((wordSeq_flipWord (fun _ ↦ isEOne_flipWord) (fun _ ↦ isBZero_flipWord)).mp ·)
    isBZero_flipWord.mp

end FormBasics

section LeadingRunDecomposition

private def leadingRun (a : Fin 2) : List (Fin 2) → List (Fin 2)
  | [] => []
  | x :: xs => if x = a then x :: leadingRun a xs else []
private def dropLeadingRun (a : Fin 2) : List (Fin 2) → List (Fin 2)
  | [] => []
  | x :: xs => if x = a then dropLeadingRun a xs else x :: xs
private lemma leadingRun_eq_takeWhile (a : Fin 2) (t : List (Fin 2)) :
    leadingRun a t = t.takeWhile (· == a) := by
  induction t with | nil => rfl | cons x xs ih =>
    by_cases hx : x = a <;> simp [leadingRun, hx, ih, beq_false_of_ne]
private lemma leadingRun_append_dropLeadingRun (a : Fin 2) (t : List (Fin 2)) :
    leadingRun a t ++ dropLeadingRun a t = t := by
  induction t with | nil => rfl | cons x xs ih =>
    by_cases hx : x = a <;> simp [leadingRun, dropLeadingRun, hx, ih]
private lemma mem_leadingRun {a : Fin 2} {t : List (Fin 2)} {x : Fin 2}
    (hx : x ∈ leadingRun a t) : x = a := by
  induction t with | nil => simp [leadingRun] at hx | cons y ys ih =>
    by_cases hy : y = a
    · simp only [leadingRun, hy, ↓reduceIte, List.mem_cons] at hx; exact hx.elim id ih
    · simp [leadingRun, hy] at hx
private lemma dropLeadingRun_spec (a : Fin 2) (t : List (Fin 2)) :
    dropLeadingRun a t = [] ∨ ∃ b, b ≠ a ∧ (dropLeadingRun a t).head? = some b := by
  induction t with | nil => exact .inl rfl | cons x xs ih =>
    by_cases hx : x = a <;> [simpa [dropLeadingRun, hx] using ih;
      exact .inr ⟨x, hx, by simp [dropLeadingRun, hx]⟩]

/-- Maximal leading constant run decomposition of a nonempty binary word. -/
lemma split_leading_run {a : Fin 2} {w : List (Fin 2)} (hw : w.head? = some a) :
    ∃ u v : List (Fin 2), w = u ++ v ∧ 0 < u.length ∧ (∀ x ∈ u, x = a) ∧
      (v = [] ∨ ∃ b, b ≠ a ∧ v.head? = some b) := by
  cases w with | nil => simp at hw | cons c t =>
    simp only [List.head?_cons, Option.some.injEq] at hw; subst hw
    exact ⟨c :: leadingRun c t, dropLeadingRun c t,
      by rw [List.cons_append, leadingRun_append_dropLeadingRun], by simp,
      isConst_cons fun _ ↦ mem_leadingRun, dropLeadingRun_spec c t⟩

/-- Uniqueness of the maximal leading constant run decomposition. -/
lemma split_leading_run_unique {a : Fin 2} {u₁ v₁ u₂ v₂ : List (Fin 2)}
    (heq : u₁ ++ v₁ = u₂ ++ v₂) (h1u : ∀ x ∈ u₁, x = a) (h1v : v₁ = [] ∨ v₁.head? ≠ some a)
    (h2u : ∀ x ∈ u₂, x = a) (h2v : v₂ = [] ∨ v₂.head? ≠ some a) : u₁ = u₂ ∧ v₁ = v₂ := by
  induction u₁ generalizing u₂ with
  | nil => cases u₂ with
    | nil => exact ⟨rfl, by simpa using heq⟩
    | cons c₂ _ =>
      exfalso; have hc2 := h2u c₂ List.mem_cons_self; rw [List.nil_append, List.cons_append] at heq
      exact h1v.elim (fun h ↦ by simp [h] at heq) (fun hv1 ↦ hv1 (by simp [heq, hc2]))
  | cons c₁ u₁' ih => cases u₂ with
    | nil =>
      exfalso; have hc1 := h1u c₁ List.mem_cons_self; rw [List.cons_append, List.nil_append] at heq
      exact h2v.elim (fun h ↦ by simp [h] at heq) (fun hv2 ↦ hv2 (by simp [← heq, hc1]))
    | cons c₂ u₂' =>
      simp only [List.cons_append, List.cons.injEq] at heq; obtain ⟨rfl, htail⟩ := heq
      have hrec := ih htail (fun x hx ↦ h1u x (List.mem_cons_of_mem c₁ hx))
        (fun x hx ↦ h2u x (List.mem_cons_of_mem c₁ hx))
      exact ⟨congrArg (c₁ :: ·) hrec.1, hrec.2⟩

end LeadingRunDecomposition

end BinaryWordForms

/-! ### 2. Canonical 3-Coloring of $S(n,2)$ and Non-Word-Representability of $S(2,k)$ -/

section S0TwoColoring

/-- Canonical 3-color palette `Fin 3` (`0` = Red, `1` = Blue, `2` = Green) for $S(n, 2)$. -/
abbrev S0Color := Fin 3

/-- Red color (`0 : Fin 3`) in `S0Color`. -/
abbrev S0Color.red : S0Color := 0

/-- Blue color (`1 : Fin 3`) in `S0Color`. -/
abbrev S0Color.blue : S0Color := 1

/-- Green color (`2 : Fin 3`) in `S0Color`. -/
abbrev S0Color.green : S0Color := 2

/-- Even-length Red form (`e₀b₁ ∨ e₁b₀`) for the 3-coloring of $S(n, 2)$. -/
def HasEvenRed (w : List (Fin 2)) : Prop := WordSeq IsEZero IsBOne w ∨ WordSeq IsEOne IsBZero w

/-- Even-length Blue form (`o₁e₀a₁ ∨ o₁o₀b₁`) for the 3-coloring of $S(n, 2)$. -/
def HasEvenBlue (w : List (Fin 2)) : Prop :=
  WordSeq IsOOne (WordSeq IsEZero IsAOne) w ∨ WordSeq IsOOne (WordSeq IsOZero IsBOne) w

/-- Even-length Green form (`o₀e₁a₀ ∨ o₀o₁b₀`) for the 3-coloring of $S(n, 2)$. -/
def HasEvenGreen (w : List (Fin 2)) : Prop :=
  WordSeq IsOZero (WordSeq IsEOne IsAZero) w ∨ WordSeq IsOZero (WordSeq IsOOne IsBZero) w

/-- Odd-length Red form (`e₀a₁ ∨ e₁a₀`) for the 3-coloring of $S(n, 2)$. -/
def HasOddRed (w : List (Fin 2)) : Prop := WordSeq IsEZero IsAOne w ∨ WordSeq IsEOne IsAZero w

/-- Odd-length Blue form (`o₁ ∨ o₁o₀a₁ ∨ o₁e₀b₁`) for the 3-coloring of $S(n, 2)$. -/
def HasOddBlue (w : List (Fin 2)) : Prop :=
  IsOOne w ∨ WordSeq IsOOne (WordSeq IsOZero IsAOne) w ∨
    WordSeq IsOOne (WordSeq IsEZero IsBOne) w

/-- Odd-length Green form (`o₀ ∨ o₀o₁a₀ ∨ o₀e₁b₀`) for the 3-coloring of $S(n, 2)$. -/
def HasOddGreen (w : List (Fin 2)) : Prop :=
  IsOZero w ∨ WordSeq IsOZero (WordSeq IsOOne IsAZero) w ∨
    WordSeq IsOZero (WordSeq IsEOne IsBZero) w

/-- Definitional unfolding of `HasEvenRed`. -/
lemma hasEvenRed_def (w : List (Fin 2)) :
    HasEvenRed w = (WordSeq IsEZero IsBOne w ∨ WordSeq IsEOne IsBZero w) := rfl

/-- Characterization of `HasEvenRed` as `e₀b₁ ∨ e₁b₀`. -/
@[simp, grind =] lemma hasEvenRed_iff {w : List (Fin 2)} :
    HasEvenRed w ↔ WordSeq IsEZero IsBOne w ∨ WordSeq IsEOne IsBZero w := Iff.rfl

/-- Definitional unfolding of `HasEvenBlue`. -/
lemma hasEvenBlue_def (w : List (Fin 2)) :
    HasEvenBlue w = (WordSeq IsOOne (WordSeq IsEZero IsAOne) w ∨
      WordSeq IsOOne (WordSeq IsOZero IsBOne) w) := rfl

/-- Characterization of `HasEvenBlue` as `o₁e₀a₁ ∨ o₁o₀b₁`. -/
@[simp, grind =] lemma hasEvenBlue_iff {w : List (Fin 2)} :
    HasEvenBlue w ↔ WordSeq IsOOne (WordSeq IsEZero IsAOne) w ∨
      WordSeq IsOOne (WordSeq IsOZero IsBOne) w := Iff.rfl

/-- Definitional unfolding of `HasEvenGreen`. -/
lemma hasEvenGreen_def (w : List (Fin 2)) :
    HasEvenGreen w = (WordSeq IsOZero (WordSeq IsEOne IsAZero) w ∨
      WordSeq IsOZero (WordSeq IsOOne IsBZero) w) := rfl

/-- Characterization of `HasEvenGreen` as `o₀e₁a₀ ∨ o₀o₁b₀`. -/
@[simp, grind =] lemma hasEvenGreen_iff {w : List (Fin 2)} :
    HasEvenGreen w ↔ WordSeq IsOZero (WordSeq IsEOne IsAZero) w ∨
      WordSeq IsOZero (WordSeq IsOOne IsBZero) w := Iff.rfl

/-- Definitional unfolding of `HasOddRed`. -/
lemma hasOddRed_def (w : List (Fin 2)) :
    HasOddRed w = (WordSeq IsEZero IsAOne w ∨ WordSeq IsEOne IsAZero w) := rfl

/-- Characterization of `HasOddRed` as `e₀a₁ ∨ e₁a₀`. -/
@[simp, grind =] lemma hasOddRed_iff {w : List (Fin 2)} :
    HasOddRed w ↔ WordSeq IsEZero IsAOne w ∨ WordSeq IsEOne IsAZero w := Iff.rfl

/-- Definitional unfolding of `HasOddBlue`. -/
lemma hasOddBlue_def (w : List (Fin 2)) :
    HasOddBlue w = (IsOOne w ∨ WordSeq IsOOne (WordSeq IsOZero IsAOne) w ∨
      WordSeq IsOOne (WordSeq IsEZero IsBOne) w) := rfl

/-- Characterization of `HasOddBlue` as `o₁ ∨ o₁o₀a₁ ∨ o₁e₀b₁`. -/
@[simp, grind =] lemma hasOddBlue_iff {w : List (Fin 2)} :
    HasOddBlue w ↔ IsOOne w ∨ WordSeq IsOOne (WordSeq IsOZero IsAOne) w ∨
      WordSeq IsOOne (WordSeq IsEZero IsBOne) w := Iff.rfl

/-- Definitional unfolding of `HasOddGreen`. -/
lemma hasOddGreen_def (w : List (Fin 2)) :
    HasOddGreen w = (IsOZero w ∨ WordSeq IsOZero (WordSeq IsOOne IsAZero) w ∨
      WordSeq IsOZero (WordSeq IsEOne IsBZero) w) := rfl

/-- Characterization of `HasOddGreen` as `o₀ ∨ o₀o₁a₀ ∨ o₀e₁b₀`. -/
@[simp, grind =] lemma hasOddGreen_iff {w : List (Fin 2)} :
    HasOddGreen w ↔ IsOZero w ∨ WordSeq IsOZero (WordSeq IsOOne IsAZero) w ∨
      WordSeq IsOZero (WordSeq IsEOne IsBZero) w := Iff.rfl

private lemma hasEvenRed_flipWord {w : List (Fin 2)} : HasEvenRed (flipWord w) ↔ HasEvenRed w := by
  simp only [hasEvenRed_iff]
  rw [wordSeq_flipWord (fun _ ↦ isEOne_flipWord) (fun _ ↦ isBZero_flipWord),
    wordSeq_flipWord (fun _ ↦ isEZero_flipWord) (fun _ ↦ isBOne_flipWord)]; exact or_comm
private lemma hasEvenBlue_flipWord {w : List (Fin 2)} :
    HasEvenBlue (flipWord w) ↔ HasEvenGreen w := by
  simp only [hasEvenBlue_iff, hasEvenGreen_iff]
  rw [wordSeq_flipWord (fun _ ↦ isOOne_flipWord)
      (fun _ ↦ wordSeq_flipWord (fun _ ↦ isEZero_flipWord) (fun _ ↦ isAOne_flipWord)),
    wordSeq_flipWord (fun _ ↦ isOOne_flipWord)
      (fun _ ↦ wordSeq_flipWord (fun _ ↦ isOZero_flipWord) (fun _ ↦ isBOne_flipWord))]
private lemma hasOddRed_flipWord {w : List (Fin 2)} : HasOddRed (flipWord w) ↔ HasOddRed w := by
  simp only [hasOddRed_iff]
  rw [wordSeq_flipWord (fun _ ↦ isEOne_flipWord) (fun _ ↦ isAZero_flipWord),
    wordSeq_flipWord (fun _ ↦ isEZero_flipWord) (fun _ ↦ isAOne_flipWord)]; exact or_comm
private lemma hasOddBlue_flipWord {w : List (Fin 2)} :
    HasOddBlue (flipWord w) ↔ HasOddGreen w := by
  simp only [hasOddBlue_iff, hasOddGreen_iff, isOOne_flipWord]
  rw [wordSeq_flipWord (fun _ ↦ isOOne_flipWord)
      (fun _ ↦ wordSeq_flipWord (fun _ ↦ isOZero_flipWord) (fun _ ↦ isAOne_flipWord)),
    wordSeq_flipWord (fun _ ↦ isOOne_flipWord)
      (fun _ ↦ wordSeq_flipWord (fun _ ↦ isEZero_flipWord) (fun _ ↦ isBOne_flipWord))]

private lemma not_even_and_odd (n : ℕ) (he : Even n) (ho : Odd n) : False := by
  rw [Nat.even_iff] at he; rw [Nat.odd_iff] at ho; omega
private lemma head?_ne_zero_of_isAOne {w : List (Fin 2)} (h : IsAOne w) : w.head? ≠ some 0 := by
  rw [isAOne_iff] at h; rw [h]; decide
private lemma head?_ne_one_of_isAZero {w : List (Fin 2)} (h : IsAZero w) : w.head? ≠ some 1 := by
  rw [isAZero_iff] at h; rw [h]; decide
private lemma wordSeq_isEOne_head?_eq {Q : List (Fin 2) → Prop} {w : List (Fin 2)}
    (h : WordSeq IsEOne Q w) : w.head? = some 1 := by
  obtain ⟨_, _, rfl, hu, _⟩ := h; exact isAOne_append_left hu.isAOne
private lemma wordSeq_isOOne_head?_eq {Q : List (Fin 2) → Prop} {w : List (Fin 2)}
    (h : WordSeq IsOOne Q w) : w.head? = some 1 := by
  obtain ⟨_, _, rfl, hu, _⟩ := h; exact isAOne_append_left hu.isAOne
private lemma wordSeq_isEZero_head?_eq {Q : List (Fin 2) → Prop} {w : List (Fin 2)}
    (h : WordSeq IsEZero Q w) : w.head? = some 0 := by
  obtain ⟨_, _, rfl, hu, _⟩ := h; exact isAZero_append_left hu.isAZero
private lemma wordSeq_isOZero_head?_eq {Q : List (Fin 2) → Prop} {w : List (Fin 2)}
    (h : WordSeq IsOZero Q w) : w.head? = some 0 := by
  obtain ⟨_, _, rfl, hu, _⟩ := h; exact isAZero_append_left hu.isAZero

/-- Canonical 3-coloring of binary words: even leading run → Red; odd `1`-run → Blue; odd
`0`-run → Green. -/
def binaryWordColor : List (Fin 2) → S0Color
  | [] => S0Color.red
  | a :: t =>
    if Even (1 + (t.takeWhile (· == a)).length) then S0Color.red
    else if a = 1 then S0Color.blue else S0Color.green

private lemma binaryWordColor_eq_of_split {a : Fin 2} {u v : List (Fin 2)}
    (hu_pos : 0 < u.length) (hu_all : ∀ x ∈ u, x = a) (hv : v = [] ∨ v.head? ≠ some a) :
    binaryWordColor (u ++ v) =
      if Even u.length then S0Color.red else if a = 1 then S0Color.blue else S0Color.green := by
  cases hu_eq : u with | nil => simp [hu_eq] at hu_pos | cons c t =>
    have hc : c = a := hu_all c (by simp [hu_eq]); subst hc
    rw [show (c :: t) ++ v = c :: (t ++ v) from rfl, binaryWordColor]
    have huniq := split_leading_run_unique (a := c) (u₁ := c :: t) (v₁ := v)
      (u₂ := c :: leadingRun c (t ++ v)) (v₂ := dropLeadingRun c (t ++ v))
      (by rw [List.cons_append, List.cons_append, leadingRun_append_dropLeadingRun])
      (fun x hx ↦ hu_all x (by simpa [hu_eq] using hx)) hv (isConst_cons fun _ ↦ mem_leadingRun)
      ((dropLeadingRun_spec c (t ++ v)).imp id fun ⟨b, hbc, hhd⟩ ↦ by
        rw [hhd]; exact fun h ↦ hbc (Option.some.inj h))
    have hlen : 1 + ((t ++ v).takeWhile (· == c)).length = (c :: t).length := by
      rw [← leadingRun_eq_takeWhile]
      have hcongr := congrArg List.length huniq.1.symm; simpa [Nat.add_comm] using hcongr
    rw [hlen]

private lemma binaryWordColor_red_of_split {a : Fin 2} {u v : List (Fin 2)}
    (hu_pos : 0 < u.length) (hu_ev : Even u.length) (hu_all : ∀ x ∈ u, x = a)
    (hv : v = [] ∨ v.head? ≠ some a) : binaryWordColor (u ++ v) = S0Color.red := by
  rw [binaryWordColor_eq_of_split hu_pos hu_all hv]; simp [hu_ev]

private lemma binaryWordColor_blue_of_split {u v : List (Fin 2)} (hu : IsOOne u)
    (hv : v = [] ∨ v.head? ≠ some 1) : binaryWordColor (u ++ v) = S0Color.blue := by
  rw [binaryWordColor_eq_of_split hu.length_pos hu.2 hv]
  simp [show ¬ Even u.length from fun he ↦ not_even_and_odd _ he hu.1]

private lemma binaryWordColor_green_of_split {u v : List (Fin 2)} (hu : IsOZero u)
    (hv : v = [] ∨ v.head? ≠ some 0) : binaryWordColor (u ++ v) = S0Color.green := by
  rw [binaryWordColor_eq_of_split hu.length_pos hu.2 hv]
  simp [show ¬ Even u.length from fun he ↦ not_even_and_odd _ he hu.1]

private lemma binaryWordColor_red_of_hasEvenRed {w : List (Fin 2)} (h : HasEvenRed w) :
    binaryWordColor w = S0Color.red := by
  rcases h with ⟨u, _, rfl, hu, hv⟩ | ⟨u, _, rfl, hu, hv⟩
  · exact binaryWordColor_red_of_split hu.length_pos hu.2.1 hu.2.2
      (hv.imp id head?_ne_zero_of_isAOne)
  · exact binaryWordColor_red_of_split hu.length_pos hu.2.1 hu.2.2
      (hv.imp id head?_ne_one_of_isAZero)
private lemma binaryWordColor_blue_of_hasEvenBlue {w : List (Fin 2)} (h : HasEvenBlue w) :
    binaryWordColor w = S0Color.blue := by
  rcases h with ⟨u, _, rfl, hu, hvz⟩ | ⟨u, _, rfl, hu, hvz⟩
  · exact binaryWordColor_blue_of_split hu
      (.inr (head?_ne_one_of_isAZero (wordSeq_isEZero_head?_eq hvz)))
  · exact binaryWordColor_blue_of_split hu
      (.inr (head?_ne_one_of_isAZero (wordSeq_isOZero_head?_eq hvz)))
private lemma binaryWordColor_green_of_hasEvenGreen {w : List (Fin 2)} (h : HasEvenGreen w) :
    binaryWordColor w = S0Color.green := by
  rcases h with ⟨u, _, rfl, hu, hvz⟩ | ⟨u, _, rfl, hu, hvz⟩
  · exact binaryWordColor_green_of_split hu
      (.inr (head?_ne_zero_of_isAOne (wordSeq_isEOne_head?_eq hvz)))
  · exact binaryWordColor_green_of_split hu
      (.inr (head?_ne_zero_of_isAOne (wordSeq_isOOne_head?_eq hvz)))
private lemma binaryWordColor_red_of_hasOddRed {w : List (Fin 2)} (h : HasOddRed w) :
    binaryWordColor w = S0Color.red := by
  rcases h with ⟨u, _, rfl, hu, hv⟩ | ⟨u, _, rfl, hu, hv⟩
  · exact binaryWordColor_red_of_split hu.length_pos hu.2.1 hu.2.2
      (.inr (head?_ne_zero_of_isAOne hv))
  · exact binaryWordColor_red_of_split hu.length_pos hu.2.1 hu.2.2
      (.inr (head?_ne_one_of_isAZero hv))
private lemma binaryWordColor_blue_of_hasOddBlue {w : List (Fin 2)} (h : HasOddBlue w) :
    binaryWordColor w = S0Color.blue := by
  rcases h with hu | ⟨u, _, rfl, hu, hvz⟩ | ⟨u, _, rfl, hu, hvz⟩
  · simpa using binaryWordColor_blue_of_split hu (.inl rfl)
  · exact binaryWordColor_blue_of_split hu
      (.inr (head?_ne_one_of_isAZero (wordSeq_isOZero_head?_eq hvz)))
  · exact binaryWordColor_blue_of_split hu
      (.inr (head?_ne_one_of_isAZero (wordSeq_isEZero_head?_eq hvz)))
private lemma binaryWordColor_green_of_hasOddGreen {w : List (Fin 2)} (h : HasOddGreen w) :
    binaryWordColor w = S0Color.green := by
  rcases h with hu | ⟨u, _, rfl, hu, hvz⟩ | ⟨u, _, rfl, hu, hvz⟩
  · simpa using binaryWordColor_green_of_split hu (.inl rfl)
  · exact binaryWordColor_green_of_split hu
      (.inr (head?_ne_zero_of_isAOne (wordSeq_isOOne_head?_eq hvz)))
  · exact binaryWordColor_green_of_split hu
      (.inr (head?_ne_zero_of_isAOne (wordSeq_isEOne_head?_eq hvz)))
private lemma color_ne_of {w : List (Fin 2)} {c d : S0Color} (hne : d ≠ c)
    (h : binaryWordColor w = d) : binaryWordColor w ≠ c := fun hc ↦ hne (h.symm.trans hc)

/-- Even-length Red and Blue word forms are mutually exclusive. -/
lemma not_hasEvenRed_and_hasEvenBlue (w : List (Fin 2)) : ¬ (HasEvenRed w ∧ HasEvenBlue w) :=
  fun ⟨hr, hb⟩ ↦ color_ne_of (by decide) (binaryWordColor_red_of_hasEvenRed hr)
    (binaryWordColor_blue_of_hasEvenBlue hb)

/-- Even-length Red and Green word forms are mutually exclusive. -/
lemma not_hasEvenRed_and_hasEvenGreen (w : List (Fin 2)) : ¬ (HasEvenRed w ∧ HasEvenGreen w) :=
  fun ⟨hr, hg⟩ ↦ color_ne_of (by decide) (binaryWordColor_red_of_hasEvenRed hr)
    (binaryWordColor_green_of_hasEvenGreen hg)

/-- Even-length Blue and Green word forms are mutually exclusive. -/
lemma not_hasEvenBlue_and_hasEvenGreen (w : List (Fin 2)) : ¬ (HasEvenBlue w ∧ HasEvenGreen w) :=
  fun ⟨hb, hg⟩ ↦ color_ne_of (by decide) (binaryWordColor_blue_of_hasEvenBlue hb)
    (binaryWordColor_green_of_hasEvenGreen hg)

/-- Odd-length Red and Blue word forms are mutually exclusive. -/
lemma not_hasOddRed_and_hasOddBlue (w : List (Fin 2)) : ¬ (HasOddRed w ∧ HasOddBlue w) :=
  fun ⟨hr, hb⟩ ↦ color_ne_of (by decide) (binaryWordColor_red_of_hasOddRed hr)
    (binaryWordColor_blue_of_hasOddBlue hb)

/-- Odd-length Red and Green word forms are mutually exclusive. -/
lemma not_hasOddRed_and_hasOddGreen (w : List (Fin 2)) : ¬ (HasOddRed w ∧ HasOddGreen w) :=
  fun ⟨hr, hg⟩ ↦ color_ne_of (by decide) (binaryWordColor_red_of_hasOddRed hr)
    (binaryWordColor_green_of_hasOddGreen hg)

/-- Odd-length Blue and Green word forms are mutually exclusive. -/
lemma not_hasOddBlue_and_hasOddGreen (w : List (Fin 2)) : ¬ (HasOddBlue w ∧ HasOddGreen w) :=
  fun ⟨hb, hg⟩ ↦ color_ne_of (by decide) (binaryWordColor_blue_of_hasOddBlue hb)
    (binaryWordColor_green_of_hasOddGreen hg)

private lemma hasEven_partition_zero {w : List (Fin 2)} (he : Even w.length)
    (h0 : w.head? = some 0) : HasEvenRed w ∨ HasEvenGreen w := by
  obtain ⟨u, v, huv, hu_pos, hu_all, hv⟩ := split_leading_run h0
  have he' : Even (u ++ v).length := huv ▸ he; rw [List.length_append] at he'
  rcases Nat.even_or_odd u.length with hue | huo
  · exact .inl (.inl ⟨u, v, huv, ⟨hu_pos, hue, hu_all⟩,
      hv.imp id fun ⟨b, hb, hhd⟩ ↦ by rcases fin_two_cases b with rfl | rfl <;> simp_all⟩)
  · rcases hv with rfl | ⟨b, hb, hhd⟩
    · exact absurd (by simpa using he') (not_even_and_odd _ · huo)
    · have hb1 : b = 1 := by rcases fin_two_cases b with rfl | rfl <;> simp_all
      subst hb1; obtain ⟨u₂, s, hv_eq, hu₂_pos, hu₂_all, hs⟩ := split_leading_run hhd
      have hv_odd : Odd (u₂ ++ s).length := by
        rw [← hv_eq]; rw [Nat.even_iff] at he'; rw [Nat.odd_iff] at huo ⊢; omega
      rw [List.length_append] at hv_odd
      rcases Nat.even_or_odd u₂.length with hu₂e | hu₂o
      · rcases hs with rfl | ⟨c, hc, hchd⟩
        · exact absurd (by simpa using hv_odd) (not_even_and_odd _ hu₂e)
        · have hc0 : c = 0 := by rcases fin_two_cases c with rfl | rfl <;> simp_all
          subst hc0; exact .inr (.inl ⟨u, v, huv, ⟨huo, hu_all⟩, u₂, s, hv_eq,
            ⟨hu₂_pos, hu₂e, hu₂_all⟩, hchd⟩)
      · exact .inr (.inr ⟨u, v, huv, ⟨huo, hu_all⟩, u₂, s, hv_eq, ⟨hu₂o, hu₂_all⟩,
          hs.imp id fun ⟨c, hc, hchd⟩ ↦ by rcases fin_two_cases c with rfl | rfl <;> simp_all⟩)

/-- Partition of nonempty even-length binary words into Red, Blue, and Green forms. -/
theorem hasEven_partition {w : List (Fin 2)} (he : Even w.length) (hpos : 0 < w.length) :
    HasEvenRed w ∨ HasEvenBlue w ∨ HasEvenGreen w := by
  cases hw : w with | nil => simp [hw] at hpos | cons a t =>
    rcases fin_two_cases a with rfl | rfl
    · exact (hasEven_partition_zero (hw ▸ he) (by simp)).elim .inl (fun h ↦ .inr (.inr h))
    · have hf : (flipWord (1 :: t)).head? = some 0 := by simp [flipWord, flipBit]
      rcases hasEven_partition_zero (by simpa [flipWord_length, hw] using he) hf with hr | hg
      · exact .inl (hasEvenRed_flipWord.mp hr)
      · have hb := hasEvenBlue_flipWord.mpr hg; rw [flipWord_flipWord] at hb; exact .inr (.inl hb)

private lemma hasOdd_partition_zero {w : List (Fin 2)} (ho : Odd w.length)
    (h0 : w.head? = some 0) : HasOddRed w ∨ HasOddGreen w := by
  obtain ⟨u, v, huv, hu_pos, hu_all, hv⟩ := split_leading_run h0
  have ho' : Odd (u ++ v).length := huv ▸ ho; rw [List.length_append] at ho'
  rcases Nat.even_or_odd u.length with hue | huo
  · rcases hv with rfl | ⟨b, hb, hhd⟩
    · exact absurd (by simpa using ho') (not_even_and_odd _ hue)
    · have hb1 : b = 1 := by rcases fin_two_cases b with rfl | rfl <;> simp_all
      subst hb1; exact .inl (.inl ⟨u, v, huv, ⟨hu_pos, hue, hu_all⟩, hhd⟩)
  · rcases hv with rfl | ⟨b, hb, hhd⟩
    · exact .inr (.inl (by rw [huv, List.append_nil]; exact ⟨huo, hu_all⟩))
    · have hb1 : b = 1 := by rcases fin_two_cases b with rfl | rfl <;> simp_all
      subst hb1; obtain ⟨u₂, s, hv_eq, hu₂_pos, hu₂_all, hs⟩ := split_leading_run hhd
      have hv_ev : Even (u₂ ++ s).length := by
        rw [← hv_eq]; rw [Nat.odd_iff] at ho' huo; rw [Nat.even_iff]; omega
      rw [List.length_append] at hv_ev
      rcases Nat.even_or_odd u₂.length with hu₂e | hu₂o
      · exact .inr (.inr (.inr ⟨u, v, huv, ⟨huo, hu_all⟩, u₂, s, hv_eq,
          ⟨hu₂_pos, hu₂e, hu₂_all⟩,
          hs.imp id fun ⟨c, hc, hchd⟩ ↦ by rcases fin_two_cases c with rfl | rfl <;> simp_all⟩))
      · rcases hs with rfl | ⟨c, hc, hchd⟩
        · exact absurd (by simpa using hv_ev) (not_even_and_odd _ · hu₂o)
        · have hc0 : c = 0 := by rcases fin_two_cases c with rfl | rfl <;> simp_all
          subst hc0; exact .inr (.inr (.inl ⟨u, v, huv, ⟨huo, hu_all⟩, u₂, s, hv_eq,
            ⟨hu₂o, hu₂_all⟩, hchd⟩))

/-- Partition of odd-length binary words into Red, Blue, and Green forms. -/
theorem hasOdd_partition {w : List (Fin 2)} (ho : Odd w.length) :
    HasOddRed w ∨ HasOddBlue w ∨ HasOddGreen w := by
  have hpos : 0 < w.length := by rw [Nat.odd_iff] at ho; omega
  cases hw : w with | nil => simp [hw] at hpos | cons a t =>
    rcases fin_two_cases a with rfl | rfl
    · exact (hasOdd_partition_zero (hw ▸ ho) (by simp)).elim .inl (fun h ↦ .inr (.inr h))
    · have hf : (flipWord (1 :: t)).head? = some 0 := by simp [flipWord, flipBit]
      rcases hasOdd_partition_zero (by simpa [flipWord_length, hw] using ho) hf with hr | hg
      · exact .inl (hasOddRed_flipWord.mp hr)
      · have hb := hasOddBlue_flipWord.mpr hg; rw [flipWord_flipWord] at hb; exact .inr (.inl hb)

private lemma color_iff_of_part {w : List (Fin 2)} {R B G : Prop} {c : S0Color}
    (hpart : R ∨ B ∨ G) (hR : R → binaryWordColor w = c)
    (hB : B → binaryWordColor w ≠ c) (hG : G → binaryWordColor w ≠ c) :
    binaryWordColor w = c ↔ R :=
  ⟨fun hc ↦ hpart.elim id (fun h ↦ h.elim (fun hb ↦ absurd hc (hB hb))
    (fun hg ↦ absurd hc (hG hg))), hR⟩
private lemma binaryWordColor_eq_red_iff_hasEvenRed {w : List (Fin 2)}
    (he : Even w.length) (hpos : 0 < w.length) : binaryWordColor w = S0Color.red ↔ HasEvenRed w :=
  color_iff_of_part (hasEven_partition he hpos) binaryWordColor_red_of_hasEvenRed
    (fun h ↦ color_ne_of (by decide) (binaryWordColor_blue_of_hasEvenBlue h))
    (fun h ↦ color_ne_of (by decide) (binaryWordColor_green_of_hasEvenGreen h))
private lemma binaryWordColor_eq_blue_iff_hasEvenBlue {w : List (Fin 2)}
    (he : Even w.length) (hpos : 0 < w.length) : binaryWordColor w = S0Color.blue ↔ HasEvenBlue w :=
  color_iff_of_part ((hasEven_partition he hpos).elim (fun h ↦ .inr (.inl h))
      (fun h ↦ h.elim .inl (fun hg ↦ .inr (.inr hg)))) binaryWordColor_blue_of_hasEvenBlue
    (fun h ↦ color_ne_of (by decide) (binaryWordColor_red_of_hasEvenRed h))
    (fun h ↦ color_ne_of (by decide) (binaryWordColor_green_of_hasEvenGreen h))
private lemma binaryWordColor_eq_green_iff_hasEvenGreen {w : List (Fin 2)}
    (he : Even w.length) (hpos : 0 < w.length) :
    binaryWordColor w = S0Color.green ↔ HasEvenGreen w :=
  color_iff_of_part ((hasEven_partition he hpos).elim (fun h ↦ .inr (.inl h))
      (fun h ↦ h.elim (fun hb ↦ .inr (.inr hb)) .inl)) binaryWordColor_green_of_hasEvenGreen
    (fun h ↦ color_ne_of (by decide) (binaryWordColor_red_of_hasEvenRed h))
    (fun h ↦ color_ne_of (by decide) (binaryWordColor_blue_of_hasEvenBlue h))
private lemma binaryWordColor_eq_red_iff_hasOddRed {w : List (Fin 2)} (ho : Odd w.length) :
    binaryWordColor w = S0Color.red ↔ HasOddRed w :=
  color_iff_of_part (hasOdd_partition ho) binaryWordColor_red_of_hasOddRed
    (fun h ↦ color_ne_of (by decide) (binaryWordColor_blue_of_hasOddBlue h))
    (fun h ↦ color_ne_of (by decide) (binaryWordColor_green_of_hasOddGreen h))
private lemma binaryWordColor_eq_blue_iff_hasOddBlue {w : List (Fin 2)} (ho : Odd w.length) :
    binaryWordColor w = S0Color.blue ↔ HasOddBlue w :=
  color_iff_of_part ((hasOdd_partition ho).elim (fun h ↦ .inr (.inl h))
      (fun h ↦ h.elim .inl (fun hg ↦ .inr (.inr hg)))) binaryWordColor_blue_of_hasOddBlue
    (fun h ↦ color_ne_of (by decide) (binaryWordColor_red_of_hasOddRed h))
    (fun h ↦ color_ne_of (by decide) (binaryWordColor_green_of_hasOddGreen h))
private lemma binaryWordColor_eq_green_iff_hasOddGreen {w : List (Fin 2)} (ho : Odd w.length) :
    binaryWordColor w = S0Color.green ↔ HasOddGreen w :=
  color_iff_of_part ((hasOdd_partition ho).elim (fun h ↦ .inr (.inl h))
      (fun h ↦ h.elim (fun hb ↦ .inr (.inr hb)) .inl)) binaryWordColor_green_of_hasOddGreen
    (fun h ↦ color_ne_of (by decide) (binaryWordColor_red_of_hasOddRed h))
    (fun h ↦ color_ne_of (by decide) (binaryWordColor_blue_of_hasOddBlue h))

private lemma eq_cons_of_all_eq {α : Type*} {a : α} {t : List α} (ht : ∀ x ∈ t, x = a) :
    t ++ [a] = a :: t := by
  induction t with | nil => rfl | cons x _ ih =>
    have hx : x = a := ht x List.mem_cons_self; subst hx
    simp [ih (fun y hy ↦ ht y (List.mem_cons_of_mem x hy))]
private lemma binaryWordColor_cons_ne {a c : Fin 2} (hca : c ≠ a) (t : List (Fin 2)) :
    binaryWordColor (c :: t) ≠ (if a = 1 then S0Color.blue else S0Color.green) := by
  rcases fin_two_cases c with rfl | rfl <;> rcases fin_two_cases a with rfl | rfl
  · exact absurd rfl hca
  · simp only [binaryWordColor]
    by_cases he : Even (1 + (t.takeWhile (· == 0)).length) <;> simp only [he, ↓reduceIte] <;> decide
  · simp only [binaryWordColor]
    by_cases he : Even (1 + (t.takeWhile (· == 1)).length) <;> simp only [he, ↓reduceIte] <;> decide
  · exact absurd rfl hca
private lemma binaryWordColor_pair_ne {a : Fin 2} {k₁ k₂ : ℕ} (hk : Even k₁ ↔ ¬ Even k₂) :
    (if Even k₁ then S0Color.red else if a = 1 then S0Color.blue else S0Color.green) ≠
      (if Even k₂ then S0Color.red else if a = 1 then S0Color.blue else S0Color.green) := by
  rcases Nat.even_or_odd k₂ with hk2 | hk2
  · have hk1 : ¬ Even k₁ := fun h ↦ hk.mp h hk2
    rcases fin_two_cases a with rfl | rfl <;> simp only [hk1, hk2, ↓reduceIte] <;> decide
  · have hk1 : Even k₁ := hk.mpr (fun h ↦ not_even_and_odd _ h hk2)
    have hnk2 : ¬ Even k₂ := fun h ↦ not_even_and_odd _ h hk2
    rcases fin_two_cases a with rfl | rfl <;> simp only [hk1, hnk2, ↓reduceIte] <;> decide
private lemma binaryWordColor_ne_of_deBruijnAdj {n : ℕ} {u v : DeBruijnVertex (Fin 2) n}
    (hne : u ≠ v) (huv : DeBruijnAdj u v) : binaryWordColor u.val ≠ binaryWordColor v.val := by
  rw [deBruijnAdj_iff] at huv; obtain ⟨x, a, b, hu, hv⟩ := huv
  have ha_all : ∀ z ∈ leadingRun a x, z = a := fun _ hz ↦ mem_leadingRun hz
  have hux : u.val = (a :: leadingRun a x) ++ dropLeadingRun a x := by
    rw [hu, List.cons_append, leadingRun_append_dropLeadingRun]
  have hvx : v.val = leadingRun a x ++ (dropLeadingRun a x ++ [b]) := by
    conv_lhs => rw [hv, ← leadingRun_append_dropLeadingRun a x, List.append_assoc]
  have hdrop_hd : dropLeadingRun a x = [] ∨ (dropLeadingRun a x).head? ≠ some a :=
    (dropLeadingRun_spec a x).imp id fun ⟨c, hca, hhd⟩ ↦ by
      rw [hhd]; exact fun h ↦ hca (Option.some.inj h)
  have hu_col : binaryWordColor u.val =
      if Even (a :: leadingRun a x).length then S0Color.red
      else if a = 1 then S0Color.blue else S0Color.green :=
    hux ▸ binaryWordColor_eq_of_split (by simp) (isConst_cons ha_all) hdrop_hd
  rcases hrun_nil : leadingRun a x with _ | ⟨r0, rs⟩
  · have hxr : x = dropLeadingRun a x := by
      simpa [hrun_nil] using (leadingRun_append_dropLeadingRun a x).symm
    rcases dropLeadingRun_spec a x with hnil | ⟨c, hca, hhd⟩
    · have hba : b ≠ a := fun heq ↦
        hne (DeBruijnVertex.ext (by rw [hu, hv, hxr, hnil, heq]; simp))
      rw [show u.val = [a] by rw [hu, hxr, hnil], show v.val = [b] by rw [hv, hxr, hnil,
        List.nil_append]]
      rcases fin_two_cases a with rfl | rfl <;> rcases fin_two_cases b with rfl | rfl <;>
        first | exact absurd rfl hba | decide
    · cases hdl : dropLeadingRun a x with | nil => simp [hdl] at hhd | cons d ys =>
        rw [hdl] at hhd; simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
        rw [hv, hxr, hdl, show binaryWordColor u.val = if a = 1 then S0Color.blue else
          S0Color.green by rw [hu_col, hrun_nil]; rfl]
        exact (binaryWordColor_cons_ne hca (ys ++ [b])).symm
  · have hrun_pos : 0 < (leadingRun a x).length := by rw [hrun_nil]; simp
    have htail_hd : (dropLeadingRun a x ++ [b]).head? ≠ some a := by
      rcases dropLeadingRun_spec a x with hnil | ⟨c, hca, hhd⟩
      · have hx_eq : x = leadingRun a x := by
          simpa [hnil] using (leadingRun_append_dropLeadingRun a x).symm
        have hba : b ≠ a := fun heq ↦ hne (DeBruijnVertex.ext (by
          rw [hu, hv, heq, eq_cons_of_all_eq fun z hz ↦ ha_all z (hx_eq ▸ hz)]))
        simp [hnil, hba]
      · cases hdl : dropLeadingRun a x with | nil => simp [hdl] at hhd | cons d ys =>
          rw [hdl] at hhd; simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
          simp [hca]
    have hv_col : binaryWordColor v.val =
        if Even (leadingRun a x).length then S0Color.red
        else if a = 1 then S0Color.blue else S0Color.green :=
      hvx ▸ binaryWordColor_eq_of_split hrun_pos ha_all (.inr htail_hd)
    rw [hu_col, hv_col]
    exact binaryWordColor_pair_ne (by rw [List.length_cons, Nat.even_add_one])

/-- Canonical proper 3-coloring of the simplified binary de Bruijn graph $S(n, 2)$. -/
def simplifiedDeBruijnTwoColoring (n : ℕ) : (simplifiedDeBruijnGraph (Fin 2) n).Coloring (Fin 3) :=
  SimpleGraph.Coloring.mk (fun u : DeBruijnVertex (Fin 2) n ↦ binaryWordColor u.val)
    (fun {u v} huv ↦ by
      rw [simplifiedDeBruijnGraph_adj] at huv
      rcases huv with ⟨hne, h | h⟩
      · exact binaryWordColor_ne_of_deBruijnAdj hne h
      · exact (binaryWordColor_ne_of_deBruijnAdj hne.symm h).symm)

/-- Evaluation of `simplifiedDeBruijnTwoColoring` at a binary de Bruijn vertex. -/
@[simp, grind =]
lemma simplifiedDeBruijnTwoColoring_apply (n : ℕ) (u : DeBruijnVertex (Fin 2) n) :
    simplifiedDeBruijnTwoColoring n u = binaryWordColor u.val := rfl

/-- Characterization of Red vertices of $S(n, 2)$ for even `n ≥ 2` via `HasEvenRed`. -/
lemma simplifiedDeBruijnTwoColoring_eq_red_iff_even {n : ℕ} (he : Even n) (hn : 2 ≤ n)
    (u : DeBruijnVertex (Fin 2) n) :
    simplifiedDeBruijnTwoColoring n u = S0Color.red ↔ HasEvenRed u.val :=
  binaryWordColor_eq_red_iff_hasEvenRed (by simpa [u.length_val] using he)
    (by rw [u.length_val]; omega)

/-- Characterization of Blue vertices of $S(n, 2)$ for even `n ≥ 2` via `HasEvenBlue`. -/
lemma simplifiedDeBruijnTwoColoring_eq_blue_iff_even {n : ℕ} (he : Even n) (hn : 2 ≤ n)
    (u : DeBruijnVertex (Fin 2) n) :
    simplifiedDeBruijnTwoColoring n u = S0Color.blue ↔ HasEvenBlue u.val :=
  binaryWordColor_eq_blue_iff_hasEvenBlue (by simpa [u.length_val] using he)
    (by rw [u.length_val]; omega)

/-- Characterization of Green vertices of $S(n, 2)$ for even `n ≥ 2` via `HasEvenGreen`. -/
lemma simplifiedDeBruijnTwoColoring_eq_green_iff_even {n : ℕ} (he : Even n) (hn : 2 ≤ n)
    (u : DeBruijnVertex (Fin 2) n) :
    simplifiedDeBruijnTwoColoring n u = S0Color.green ↔ HasEvenGreen u.val :=
  binaryWordColor_eq_green_iff_hasEvenGreen (by simpa [u.length_val] using he)
    (by rw [u.length_val]; omega)

/-- Characterization of Red vertices of $S(n, 2)$ for odd `n` via `HasOddRed`. -/
lemma simplifiedDeBruijnTwoColoring_eq_red_iff_odd {n : ℕ} (ho : Odd n)
    (u : DeBruijnVertex (Fin 2) n) :
    simplifiedDeBruijnTwoColoring n u = S0Color.red ↔ HasOddRed u.val :=
  binaryWordColor_eq_red_iff_hasOddRed (by simpa [u.length_val] using ho)

/-- Characterization of Blue vertices of $S(n, 2)$ for odd `n` via `HasOddBlue`. -/
lemma simplifiedDeBruijnTwoColoring_eq_blue_iff_odd {n : ℕ} (ho : Odd n)
    (u : DeBruijnVertex (Fin 2) n) :
    simplifiedDeBruijnTwoColoring n u = S0Color.blue ↔ HasOddBlue u.val :=
  binaryWordColor_eq_blue_iff_hasOddBlue (by simpa [u.length_val] using ho)

/-- Characterization of Green vertices of $S(n, 2)$ for odd `n` via `HasOddGreen`. -/
lemma simplifiedDeBruijnTwoColoring_eq_green_iff_odd {n : ℕ} (ho : Odd n)
    (u : DeBruijnVertex (Fin 2) n) :
    simplifiedDeBruijnTwoColoring n u = S0Color.green ↔ HasOddGreen u.val :=
  binaryWordColor_eq_green_iff_hasOddGreen (by simpa [u.length_val] using ho)

/-- The simplified binary de Bruijn graph $S(n, 2)$ is 3-colorable for all `n`. -/
theorem simplifiedDeBruijnGraph_two_colorable_three (n : ℕ) :
    (simplifiedDeBruijnGraph (Fin 2) n).Colorable 3 := ⟨simplifiedDeBruijnTwoColoring n⟩

/-- The simplified binary de Bruijn graph $S(n, 2)$ is word-representable for all `n`. -/
theorem isWordRepresentable_simplifiedDeBruijnGraph_two (n : ℕ) :
    (simplifiedDeBruijnGraph (Fin 2) n).IsWordRepresentable :=
  (simplifiedDeBruijnGraph_two_colorable_three n).isWordRepresentable

/-- The `0`-gap simplified binary de Bruijn graph $S_0(n, 2)$ is word-representable for all `n`.
-/
theorem isWordRepresentable_subSimplifiedDeBruijnGraph_zero_two (n : ℕ) :
    (subSimplifiedDeBruijnGraph 0 n 2).IsWordRepresentable :=
  (isWordRepresentable_subSimplifiedDeBruijnGraph_zero_iff n 2).mpr
    (isWordRepresentable_simplifiedDeBruijnGraph_two n)

/-- Explicit induced graph embedding of `SimpleGraph.wheelGraph 5` into $S(2, 3)$. -/
def wheelGraphFiveEmbSimplifiedDeBruijnTwoThree :
    SimpleGraph.wheelGraph 5 ↪g simplifiedDeBruijnGraph (Fin 3) 2 where
  toFun
    | none => DeBruijnVertex.mk [0, 1] rfl
    | some 0 => DeBruijnVertex.mk [0, 0] rfl
    | some 1 => DeBruijnVertex.mk [1, 0] rfl
    | some 2 => DeBruijnVertex.mk [1, 1] rfl
    | some 3 => DeBruijnVertex.mk [1, 2] rfl
    | some 4 => DeBruijnVertex.mk [2, 0] rfl
  inj' x y h := by
    rcases x with _ | i <;> rcases y with _ | j <;> (try fin_cases i) <;> (try fin_cases j) <;>
      first | rfl | exact absurd h (by decide)
  map_rel_iff' {x y} := by
    rcases x with _ | i <;> rcases y with _ | j <;> (try fin_cases i) <;> (try fin_cases j) <;>
      decide

/-- The simplified de Bruijn graph $S(2, 3)$ is not word-representable. -/
theorem not_isWordRepresentable_simplifiedDeBruijnGraph_two_three :
    ¬ (simplifiedDeBruijnGraph (Fin 3) 2).IsWordRepresentable :=
  fun h ↦ SimpleGraph.not_isWordRepresentable_wheelGraph_five
    (h.of_embedding wheelGraphFiveEmbSimplifiedDeBruijnTwoThree)

/-- For every `k ≥ 3`, the simplified de Bruijn graph $S(2, k)$ is not word-representable. -/
theorem not_isWordRepresentable_simplifiedDeBruijnGraph_two_of_le {k : ℕ} (hk : 3 ≤ k) :
    ¬ (simplifiedDeBruijnGraph (Fin k) 2).IsWordRepresentable := by
  rw [← isWordRepresentable_subSimplifiedDeBruijnGraph_zero_iff]
  refine not_isWordRepresentable_subSimplifiedDeBruijnGraph_of_le hk ?_
  rw [isWordRepresentable_subSimplifiedDeBruijnGraph_zero_iff]
  exact not_isWordRepresentable_simplifiedDeBruijnGraph_two_three

/-- For every `k ≥ 3`, $S_0(2, k)$ is not word-representable. -/
theorem not_isWordRepresentable_subSimplifiedDeBruijnGraph_zero_two {k : ℕ} (hk : 3 ≤ k) :
    ¬ (subSimplifiedDeBruijnGraph 0 2 k).IsWordRepresentable := by
  rw [isWordRepresentable_subSimplifiedDeBruijnGraph_zero_iff]
  exact not_isWordRepresentable_simplifiedDeBruijnGraph_two_of_le hk

end S0TwoColoring

/-! ### 3. Word-Representability of $SP(n)$ -/

section OverlappingPermWordRepresentable

/-- Binary descent-ascent signature `τ(σ)` of a permutation `σ : Equiv.Perm (Fin n)` of length
`n - 1`. -/
def permSignature {n : ℕ} (σ : Equiv.Perm (Fin n)) : DeBruijnVertex (Fin 2) (n - 1) :=
  DeBruijnVertex.mk (List.ofFn fun i : Fin (n - 1) ↦
    if σ ⟨i.1, by omega⟩ > σ ⟨i.1 + 1, by omega⟩ then (0 : Fin 2) else 1) List.length_ofFn

/-- Entrywise characterization of `permSignature σ` at index `i < n - 1`. -/
@[simp, grind =]
lemma permSignature_getElem {n : ℕ} (σ : Equiv.Perm (Fin n)) {i : ℕ} (hi : i < n - 1) :
    (permSignature σ).val[i]'(by rw [DeBruijnVertex.length_val]; exact hi) =
      if σ ⟨i, by omega⟩ > σ ⟨i + 1, by omega⟩ then 0 else 1 := by simp [permSignature]

private lemma permSignature_getElem_eq_zero_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    {i : ℕ} (hi : i < n - 1) :
    (permSignature σ).val[i]'(by rw [DeBruijnVertex.length_val]; exact hi) = 0 ↔
      σ ⟨i + 1, by omega⟩ < σ ⟨i, by omega⟩ := by
  rw [permSignature_getElem σ hi]
  split_ifs with h <;> [exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩;
    exact ⟨fun h0 ↦ absurd h0 (by decide), fun hlt ↦ absurd hlt h⟩]

private lemma permSignature_getElem_eq_one_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    {i : ℕ} (hi : i < n - 1) :
    (permSignature σ).val[i]'(by rw [DeBruijnVertex.length_val]; exact hi) = 1 ↔
      σ ⟨i, by omega⟩ < σ ⟨i + 1, by omega⟩ := by
  rw [permSignature_getElem σ hi]
  have hne : σ ⟨i, by omega⟩ ≠ σ ⟨i + 1, by omega⟩ :=
    σ.injective.ne (fun heq ↦ by have hv := congrArg Fin.val heq; simp at hv)
  split_ifs with h
  · exact ⟨fun h1 ↦ absurd h1 (by decide), fun hlt ↦ absurd (lt_trans hlt h) (lt_irrefl _)⟩
  · exact ⟨fun _ ↦ lt_of_le_of_ne (not_lt.mp h) hne, fun _ ↦ rfl⟩

private lemma perm_eq_one_of_step_lt {n : ℕ} (σ : Equiv.Perm (Fin n))
    (h : ∀ i : ℕ, (hi : i + 1 < n) → σ ⟨i, by omega⟩ < σ ⟨i + 1, hi⟩) : σ = 1 := by
  have hmono : StrictMono σ := fun a b hab ↦ by
    have hstep : ∀ d, (hd : a.1 + d + 1 < n) → σ a < σ ⟨a.1 + d + 1, hd⟩ := fun d ↦ by
      induction d with | zero => exact h a.1 | succ d ih =>
        intro hd; exact (ih (by omega)).trans (h (a.1 + d + 1) hd)
    have ha := a.isLt; have hb := b.isLt; have hab' : a.1 < b.1 := hab
    have heq : b = ⟨a.1 + (b.1 - a.1 - 1) + 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [heq]; exact hstep (b.1 - a.1 - 1) (by omega)
  have hle : ∀ τ : Equiv.Perm (Fin n), StrictMono τ → ∀ i : Fin n, i.1 ≤ (τ i).1 :=
    fun τ hτ ⟨k, hk⟩ ↦ by
      induction k with | zero => exact Nat.zero_le _ | succ k ih =>
        have hlt : (τ ⟨k, by omega⟩).1 < (τ ⟨k + 1, hk⟩).1 :=
          hτ (show (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)
        have hk_le := ih (by omega); change k ≤ (τ ⟨k, by omega⟩).1 at hk_le
        change k + 1 ≤ (τ ⟨k + 1, hk⟩).1; omega
  have hsymm : StrictMono σ.symm := fun a b hab ↦ by
    by_contra hnot
    exact absurd (lt_of_lt_of_le hab (by simpa using hmono.monotone (not_lt.mp hnot))) (lt_irrefl _)
  ext i; have h1 := hle σ hmono i; have h2 := hle σ.symm hsymm (σ i)
  rw [σ.symm_apply_apply] at h2; simp only [Equiv.Perm.one_apply]; omega

private lemma perm_eq_of_step_gt {n : ℕ} {σ π : Equiv.Perm (Fin n)}
    (hσ : ∀ i : ℕ, (hi : i + 1 < n) → σ ⟨i + 1, hi⟩ < σ ⟨i, by omega⟩)
    (hπ : ∀ i : ℕ, (hi : i + 1 < n) → π ⟨i + 1, hi⟩ < π ⟨i, by omega⟩) : σ = π := by
  have hanti : StrictAnti σ := fun a b hab ↦ by
    have hstep : ∀ d, (hd : a.1 + d + 1 < n) → σ ⟨a.1 + d + 1, hd⟩ < σ a := fun d ↦ by
      induction d with | zero => exact hσ a.1 | succ d ih =>
        intro hd; exact (hσ (a.1 + d + 1) hd).trans (ih (by omega))
    have ha := a.isLt; have hb := b.isLt; have hab' : a.1 < b.1 := hab
    have heq : b = ⟨a.1 + (b.1 - a.1 - 1) + 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [heq]; exact hstep (b.1 - a.1 - 1) (by omega)
  have hsymm : StrictAnti σ.symm := fun a b hab ↦ by
    by_contra hnot
    exact absurd (lt_of_lt_of_le hab (by simpa using hanti.antitone (not_lt.mp hnot))) (lt_irrefl _)
  exact inv_mul_eq_one.mp (perm_eq_one_of_step_lt (σ⁻¹ * π) fun i hi ↦ by
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]; exact hsymm (hπ i hi))

private lemma deBruijnAdj_permSignature_of_overlappingPermAdj {n : ℕ} (hn : 2 ≤ n)
    {σ π : Equiv.Perm (Fin n)} (h : OverlappingPermAdj σ π) :
    DeBruijnAdj (permSignature σ) (permSignature π) := by
  rw [deBruijnAdj_iff_drop_eq_take (by omega : 1 ≤ n - 1)]
  rw [overlappingPermAdj_iff_lt_iff] at h
  apply List.ext_getElem (by simp [DeBruijnVertex.length_val])
  intro i hi1 _
  have hi' : i + 1 < n - 1 := by
    simp only [List.length_drop, DeBruijnVertex.length_val] at hi1; omega
  have hdrop : ((permSignature σ).val.drop 1)[i]'hi1 =
      (permSignature σ).val[i + 1]'(by rw [DeBruijnVertex.length_val]; exact hi') := by
    rw [List.getElem_drop]; congr 1; omega
  rw [hdrop, List.getElem_take, permSignature_getElem σ hi', permSignature_getElem π (by omega)]
  have hiff := h ⟨i + 1, hi'⟩ ⟨i, by omega⟩; dsimp at hiff
  by_cases hlt : σ ⟨i + 1 + 1, by omega⟩ < σ ⟨i + 1, by omega⟩
  · simp only [gt_iff_lt, hlt, hiff.mp hlt, ↓reduceIte]
  · have hlt' : ¬ π ⟨i + 1, by omega⟩ < π ⟨i, by omega⟩ := fun h2 ↦ hlt (hiff.mpr h2)
    simp only [gt_iff_lt, hlt, hlt', ↓reduceIte]

private lemma permSignature_ne_of_overlappingPermAdj {n : ℕ} (hn : 2 ≤ n)
    {σ π : Equiv.Perm (Fin n)} (hne : σ ≠ π) (h : OverlappingPermAdj σ π) :
    permSignature σ ≠ permSignature π := by
  intro heq
  have hadj : DeBruijnAdj (permSignature σ) (permSignature σ) := by
    have := deBruijnAdj_permSignature_of_overlappingPermAdj hn h; rwa [← heq] at this
  rw [deBruijnAdj_iff_drop_eq_take (by omega : 1 ≤ n - 1)] at hadj
  have hconst : ∀ i : ℕ, (hi : i < n - 1) →
      (permSignature σ).val[i]'(by rw [DeBruijnVertex.length_val]; exact hi) =
        (permSignature σ).val[0]'(by rw [DeBruijnVertex.length_val]; omega) := fun i ↦ by
    induction i with | zero => intro _; rfl | succ i ih =>
      intro hi; have hget := congrArg (fun l : List (Fin 2) ↦ l[i]?) hadj
      have hi1 : i < ((permSignature σ).val.drop 1).length := by
        simp [DeBruijnVertex.length_val]; omega
      have hi2 : i < ((permSignature σ).val.take (n - 1 - 1)).length := by
        simp [DeBruijnVertex.length_val]; omega
      simp only [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
        List.getElem_drop, List.getElem_take, Option.some.injEq] at hget
      have hidx : (permSignature σ).val[i + 1]'(by rw [DeBruijnVertex.length_val]; exact hi) =
          (permSignature σ).val[1 + i]'(by rw [DeBruijnVertex.length_val]; omega) := by
        congr 1; omega
      exact (hidx.trans hget).trans (ih (by omega))
  rcases fin_two_cases ((permSignature σ).val[0]'(by rw [DeBruijnVertex.length_val]; omega)) with
      hc | hc <;> apply hne
  · refine perm_eq_of_step_gt (fun i hi ↦ ?_) (fun i hi ↦ ?_)
    · rw [← permSignature_getElem_eq_zero_iff σ (by omega : i < n - 1)]
      exact (hconst i (by omega)).trans hc
    · rw [← permSignature_getElem_eq_zero_iff π (by omega : i < n - 1)]
      exact (by simp [heq] : (permSignature π).val[i]'(by rw [DeBruijnVertex.length_val]; omega) =
        (permSignature σ).val[i]'(by rw [DeBruijnVertex.length_val]; omega)).trans
        ((hconst i (by omega)).trans hc)
  · have hσ1 : σ = 1 := perm_eq_one_of_step_lt σ fun i hi ↦ by
      rw [← permSignature_getElem_eq_one_iff σ (by omega : i < n - 1)]
      exact (hconst i (by omega)).trans hc
    have hπ1 : π = 1 := perm_eq_one_of_step_lt π fun i hi ↦ by
      rw [← permSignature_getElem_eq_one_iff π (by omega : i < n - 1)]
      exact (by simp [heq] : (permSignature π).val[i]'(by rw [DeBruijnVertex.length_val]; omega) =
        (permSignature σ).val[i]'(by rw [DeBruijnVertex.length_val]; omega)).trans
        ((hconst i (by omega)).trans hc)
    exact hσ1.trans hπ1.symm

/-- Graph homomorphism `τ : SP(n) →g S(n - 1, 2)` induced by `permSignature` for `3 ≤ n`. -/
def permSignatureHom (n : ℕ) (hn : 3 ≤ n) :
    overlappingPermGraph n →g simplifiedDeBruijnGraph (Fin 2) (n - 1) where
  toFun := permSignature
  map_rel' {σ π} hadj := by
    rw [overlappingPermGraph_adj] at hadj; rw [simplifiedDeBruijnGraph_adj]
    rcases hadj with ⟨hne, h | h⟩
    · exact ⟨permSignature_ne_of_overlappingPermAdj (by omega) hne h,
        .inl (deBruijnAdj_permSignature_of_overlappingPermAdj (by omega) h)⟩
    · exact ⟨(permSignature_ne_of_overlappingPermAdj (by omega) hne.symm h).symm,
        .inr (deBruijnAdj_permSignature_of_overlappingPermAdj (by omega) h)⟩

/-- Evaluation of `permSignatureHom` at a permutation `σ`. -/
@[simp, grind =]
lemma permSignatureHom_apply (n : ℕ) (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) :
    permSignatureHom n hn σ = permSignature σ := rfl

/-- Orientation of a 3-colored simple graph `G` directing smaller colors to larger colors. -/
def threeColorDigraph {V : Type*} (G : SimpleGraph V) (c : G.Coloring (Fin 3)) : Digraph V where
  Adj u v := G.Adj u v ∧ c u < c v

/-- Definitional unfolding of `threeColorDigraph`. -/
lemma threeColorDigraph_def {V : Type*} (G : SimpleGraph V) (c : G.Coloring (Fin 3)) :
    threeColorDigraph G c = ⟨fun u v ↦ G.Adj u v ∧ c u < c v⟩ := rfl

/-- Adjacency characterization of `threeColorDigraph G c`. -/
@[simp, grind =]
lemma threeColorDigraph_adj {V : Type*} (G : SimpleGraph V) (c : G.Coloring (Fin 3)) (u v : V) :
    (threeColorDigraph G c).Adj u v ↔ G.Adj u v ∧ c u < c v := Iff.rfl

/-- `threeColorDigraph G c` is a valid orientation of `G`. -/
theorem isOrientationOf_threeColorDigraph {V : Type*} (G : SimpleGraph V)
    (c : G.Coloring (Fin 3)) : (threeColorDigraph G c).IsOrientationOf G := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  refine ⟨?_, ?_⟩
  · ext u v; simp only [Digraph.inf_adj, Digraph.reverse_adj, threeColorDigraph_adj,
      Digraph.bot_adj, iff_false]
    rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩; exact lt_asymm h1 h2
  · ext u v; simp only [Digraph.sup_adj, Digraph.reverse_adj, threeColorDigraph_adj,
      SimpleGraph.toDigraph_adj]
    refine ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1.symm), fun huv ↦ ?_⟩
    rcases lt_trichotomy (c u) (c v) with hlt | heq | hgt
    · exact .inl ⟨huv, hlt⟩
    · exact absurd heq (c.valid huv)
    · exact .inr ⟨huv.symm, hgt⟩

private lemma no_length_three_path_threeColorDigraph {V : Type*} (G : SimpleGraph V)
    (c : G.Coloring (Fin 3)) (x y z w : V)
    (hxy : (threeColorDigraph G c).Adj x y) (hyz : (threeColorDigraph G c).Adj y z)
    (hzw : (threeColorDigraph G c).Adj z w) : False := by
  have h1 : (c x).val < (c y).val := hxy.2; have h2 : (c y).val < (c z).val := hyz.2
  have h3 : (c z).val < (c w).val := hzw.2; have hlt : (c w).val < 3 := (c w).isLt; omega

/-- Every simplified graph of overlapping permutations $SP(n)$ admits a semi-transitive
orientation. -/
theorem overlappingPermGraph_isSemiTransitiveOrientable (n : ℕ) :
    (overlappingPermGraph n).SemiTransitivelyOrientable := by
  by_cases hn : 3 ≤ n
  · let c := simplifiedDeBruijnTwoColoring (n - 1)
    let D := threeColorDigraph (simplifiedDeBruijnGraph (Fin 2) (n - 1)) c
    exact ⟨(permSignatureHom n hn).pullbackDigraph D,
      (permSignatureHom n hn).isSemiTransitive_pullback_of_no_length_three_path
        (isOrientationOf_threeColorDigraph _ c) (no_length_three_path_threeColorDigraph _ c)⟩
  · have hcol : (overlappingPermGraph n).Colorable 3 := by
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl
      · exact ⟨SimpleGraph.Coloring.mk (fun _ ↦ 0) fun hadj ↦
          absurd (Subsingleton.elim _ _) ((overlappingPermGraph 0).ne_of_adj hadj)⟩
      · exact ⟨SimpleGraph.Coloring.mk (fun _ ↦ 0) fun {σ π} hadj ↦ by
          rw [overlappingPermGraph_one_eq_bot] at hadj; exact False.elim hadj⟩
      · classical
        have hvalid : ∀ σ π : Equiv.Perm (Fin 2), (overlappingPermGraph 2).Adj σ π →
            (if σ = 1 then (0 : Fin 3) else 1) ≠ (if π = 1 then 0 else 1) := by decide
        exact ⟨SimpleGraph.Coloring.mk (fun σ ↦ if σ = 1 then 0 else 1) fun h ↦ hvalid _ _ h⟩
    exact hcol.semiTransitivelyOrientable

/-- Every simplified graph of overlapping permutations $SP(n)$ is word-representable. -/
theorem overlappingPermGraph_isWordRepresentable (n : ℕ) :
    (overlappingPermGraph n).IsWordRepresentable :=
  SimpleGraph.isWordRepresentable_iff_semiTransitivelyOrientable.mpr
    (overlappingPermGraph_isSemiTransitiveOrientable n)

end OverlappingPermWordRepresentable

end Papers.arxiv_2312_10377
