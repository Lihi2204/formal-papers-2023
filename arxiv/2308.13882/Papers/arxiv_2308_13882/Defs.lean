module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jarosław Grytczuk, Bartłomiej Pawlik, and Mariusz Pleszczyński, "Variations on shuffle squares",
arXiv:2308.13882 (v2), https://arxiv.org/abs/2308.13882v2. Original paper copyright (c) 2023 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Words.Standardization

import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Rotate

/-!
# Squares, Word Shuffles, and Shuffle Squares

This module formalizes the foundational word-splitting definitions and structural closure laws from
Section 2.1 ("Notation and terminology") of Jarosław Grytczuk, Bartłomiej Pawlik, and Mariusz
Pleszczyński, *Variations on shuffle squares* (`arXiv:2308.13882v2`):

1. **Square words (`IsSquareWord`)**: nonempty tandem repeats $W = UU$ ($U \neq \varepsilon$),
   decidability, even length, and invariance under cyclic rotation `List.rotate`.
2. **Disjoint subword splittings / shuffles (`IsShuffleOf`)**: inductive interleaving of two
   words $U, V$ into $W$, exact equivalence with complementary index-set extraction
   `List.extractSubword` (`isShuffleOf_iff_exists_extractSubword`), decidability, symmetry,
   Parikh/count and length additivity, and closure under concatenation, reversal, `map`, and
   `flatMap`.
3. **Shuffle squares (`IsShuffleSquare`) and queue-automaton decision procedure
   (`isShuffleSquareBool`)**: words splitting into two identical disjoint subwords, closure
   under concatenation, `flatten`, reversal, `map`, and `flatMap`, letter-count parity, and an
   exact equivalence with a deduplicated FIFO unmatched-queue automaton via Dyck-excursion symmetry
   normalization (`isShuffleSquare_iff_isShuffleSquareBool`), providing fast kernel
   decidability alongside the concrete examples `attic`/`mathematics`, `thema`/`mathematics`,
   `hotshots`, and `tuteurer`.

## Main declarations

- `IsSquareWord`, `instDecidableIsSquareWord`, `IsSquareWord.ne_nil`, `IsSquareWord.even_length`,
  `IsSquareWord.rotate`: nonempty tandem repeats $W = UU$ and cyclic shift invariance.
- `IsShuffleOf`, `isShuffleOf_iff_exists_extractSubword`, `instDecidableIsShuffleOf`,
  `IsShuffleOf.symm`, `isShuffleOf_comm`, `IsShuffleOf.length_eq`, `IsShuffleOf.perm_append`,
  `IsShuffleOf.count_eq`, `IsShuffleOf.sublist_left`, `IsShuffleOf.sublist_right`,
  `IsShuffleOf.append`, `isShuffleOf_self_append`, `IsShuffleOf.reverse`, `IsShuffleOf.map`,
  `IsShuffleOf.flatMap`: disjoint subword splittings and structural closure laws.
- `IsShuffleSquare`, `isShuffleSquare_iff_exists_extractSubword`, `IsSquareWord.isShuffleSquare`,
  `IsShuffleSquare.append`, `isShuffleSquare_flatten`, `IsShuffleSquare.reverse`,
  `isShuffleSquare_reverse_iff`, `IsShuffleSquare.map`, `IsShuffleSquare.flatMap`,
  `IsShuffleSquare.even_length`, `IsShuffleSquare.even_count`: shuffle squares and closure
  properties.
- `unmatchedQueueStep`, `unmatchedQueuesFrom`, `isShuffleSquareBool`,
  `isShuffleSquare_iff_isShuffleSquareBool`, `instDecidableIsShuffleSquare`: computable FIFO
  queue-DP decision procedure and equivalence proof.
- `sublist_attic_mathematics`, `isInfix_thema_mathematics`, `isSquareWord_hotshots`,
  `isShuffleSquare_tuteurer`, `not_isSquareWord_tuteurer`: concrete word benchmarks from
  Section 2.1.

## Source correspondence

- `Variations.tex`, Section 2.1 ("Notation and terminology",
  lines 112–114):
  - Subwords, factors, prefixes, suffixes, and examples `attic` / `thema` in `mathematics`
    (lines 112–113): `sublist_attic_mathematics`, `isInfix_thema_mathematics`.
  - Squares, shuffle squares, even words, and examples `hotshots` / `tuteurer` (line 113):
    `IsSquareWord`, `IsShuffleOf`, `isShuffleOf_iff_exists_extractSubword`, `IsShuffleSquare`,
    `IsShuffleSquare.even_count`, `isSquareWord_hotshots`, `isShuffleSquare_tuteurer`,
    `not_isSquareWord_tuteurer`.
  - Concatenation and reversal closure of shuffle squares (Section 2.2, line 153) and cyclic
    rotation invariance of squares (Section 2.2, line 178): `IsShuffleSquare.append`,
    `isShuffleSquare_flatten`, `IsShuffleSquare.reverse`, `IsSquareWord.rotate`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_13882

open List

/-! ### 1. Square words -/

section Squares

variable {α : Type*}

/-- A finite word `w : List α` is a *square* if `w = u ++ u` for some nonempty word `u ≠ []`. -/
def IsSquareWord (w : List α) : Prop := ∃ u : List α, u ≠ [] ∧ w = u ++ u

lemma isSquareWord_def (w : List α) : IsSquareWord w = ∃ u : List α, u ≠ [] ∧ w = u ++ u := rfl

@[simp, grind =]
theorem isSquareWord_iff {w : List α} : IsSquareWord w ↔ ∃ u : List α, u ≠ [] ∧ w = u ++ u :=
  Iff.rfl

/-- Computable decidability of `IsSquareWord` by comparing `w` against doubling its first half
when `w` is nonempty of even length. -/
instance instDecidableIsSquareWord [DecidableEq α] (w : List α) : Decidable (IsSquareWord w) :=
  decidable_of_iff (w ≠ [] ∧ w.length % 2 = 0 ∧ w = w.take (w.length / 2) ++ w.take (w.length / 2))
    ⟨fun ⟨hne, _, htake⟩ ↦
      ⟨w.take (w.length / 2), fun hu ↦ by rw [hu, append_nil] at htake; exact hne htake, htake⟩,
     fun ⟨u, hu, hw⟩ ↦ by
      subst hw
      have hlen : (u ++ u).length / 2 = u.length := by rw [length_append]; omega
      refine ⟨append_ne_nil_of_left_ne_nil hu u, by rw [length_append]; omega, ?_⟩
      rw [hlen, take_left]⟩

/-- Every square word is nonempty. -/
theorem IsSquareWord.ne_nil {w : List α} (hw : IsSquareWord w) : w ≠ [] := by
  obtain ⟨u, hu, rfl⟩ := hw; exact append_ne_nil_of_left_ne_nil hu u

/-- Every square word has even length. -/
theorem IsSquareWord.even_length {w : List α} (hw : IsSquareWord w) : Even w.length := by
  obtain ⟨u, _, rfl⟩ := hw; exact ⟨u.length, length_append⟩

/-- Cyclic rotation by any `k : ℕ` preserves square words. -/
theorem IsSquareWord.rotate {w : List α} (hw : IsSquareWord w) (k : ℕ) :
    IsSquareWord (w.rotate k) := by
  have hstep : ∀ {z : List α}, IsSquareWord z → IsSquareWord (z.rotate 1) := by
    rintro z ⟨u, hu, rfl⟩
    rcases u with _ | ⟨a, u'⟩
    · contradiction
    · refine ⟨u' ++ [a], append_ne_nil_of_right_ne_nil u' (cons_ne_nil a []), ?_⟩
      change (a :: (u' ++ a :: u')).rotate 1 = (u' ++ [a]) ++ (u' ++ [a])
      rw [rotate_cons_succ, rotate_zero]
      simp only [append_assoc, cons_append, nil_append]
  induction k with
  | zero => simpa using hw
  | succ k ih => rw [← rotate_rotate]; exact hstep ih

end Squares

/-! ### 2. Disjoint subword splittings (shuffles) -/

section Shuffles

variable {α β : Type*}

/-- `IsShuffleOf u v w` holds when the word `w` can be partitioned into two disjoint scattered
subwords equal to `u` and `v` in order. -/
inductive IsShuffleOf : List α → List α → List α → Prop
  | nil : IsShuffleOf [] [] []
  | left {x : α} {u v w : List α} : IsShuffleOf u v w → IsShuffleOf (x :: u) v (x :: w)
  | right {y : α} {u v w : List α} : IsShuffleOf u v w → IsShuffleOf u (y :: v) (y :: w)

/-- Symmetry of disjoint subword splittings: swapping the two parts preserves `IsShuffleOf`. -/
theorem IsShuffleOf.symm {u v w : List α} (h : IsShuffleOf u v w) : IsShuffleOf v u w := by
  induction h with | nil => exact .nil | left _ ih => exact .right ih | right _ ih => exact .left ih

/-- Commutativity equivalence for `IsShuffleOf` in its first two arguments. -/
theorem isShuffleOf_comm {u v w : List α} : IsShuffleOf u v w ↔ IsShuffleOf v u w :=
  ⟨IsShuffleOf.symm, IsShuffleOf.symm⟩

@[simp, grind =]
theorem isShuffleOf_nil_left {v w : List α} : IsShuffleOf [] v w ↔ v = w := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · generalize hu : ([] : List α) = u at h
    induction h with | nil => rfl | left _ _ => cases hu | right _ ih => rw [ih hu]
  · subst h; induction v with | nil => exact .nil | cons y v ih => exact .right ih

@[simp, grind =]
theorem isShuffleOf_nil_right {u w : List α} : IsShuffleOf u [] w ↔ u = w := by
  rw [isShuffleOf_comm, isShuffleOf_nil_left]

@[simp, grind =]
theorem isShuffleOf_nil_iff {u v : List α} : IsShuffleOf u v [] ↔ u = [] ∧ v = [] := by
  refine ⟨fun h ↦ ?_, fun ⟨hu, hv⟩ ↦ by subst hu hv; exact .nil⟩
  generalize hw : ([] : List α) = w at h
  cases h with | nil => exact ⟨rfl, rfl⟩ | left _ => cases hw | right _ => cases hw

/-- If `w` splits into `u` and `v`, then `u.length + v.length = w.length`. -/
theorem IsShuffleOf.length_eq {u v w : List α} (h : IsShuffleOf u v w) :
    u.length + v.length = w.length := by
  induction h with
  | nil => rfl
  | left _ ih => simp only [length_cons]; omega
  | right _ ih => simp only [length_cons]; omega

/-- If `w` splits into `u` and `v`, then `w` is a permutation of `u ++ v`. -/
theorem IsShuffleOf.perm_append {u v w : List α} (h : IsShuffleOf u v w) : w.Perm (u ++ v) := by
  induction h with
  | nil => exact Perm.nil
  | left _ ih => exact ih.cons _
  | right _ ih => exact (ih.cons _).trans perm_middle.symm

/-- Every letter's multiplicity in `w` equals the sum of its multiplicities in `u` and `v`. -/
theorem IsShuffleOf.count_eq [DecidableEq α] {u v w : List α} (h : IsShuffleOf u v w) (a : α) :
    u.count a + v.count a = w.count a := by rw [← count_append, h.perm_append.count_eq]

/-- The left component of a shuffle is a scattered subword (`Sublist`) of the ambient word. -/
theorem IsShuffleOf.sublist_left {u v w : List α} (h : IsShuffleOf u v w) : u <+ w := by
  induction h with
  | nil => exact Sublist.slnil
  | left _ ih => exact ih.cons_cons _
  | right _ ih => exact ih.cons _

/-- The right component of a shuffle is a scattered subword (`Sublist`) of the ambient word. -/
theorem IsShuffleOf.sublist_right {u v w : List α} (h : IsShuffleOf u v w) : v <+ w :=
  h.symm.sublist_left

/-- Shuffles compose componentwise under word concatenation `++`. -/
theorem IsShuffleOf.append {u₁ v₁ w₁ u₂ v₂ w₂ : List α}
    (h₁ : IsShuffleOf u₁ v₁ w₁) (h₂ : IsShuffleOf u₂ v₂ w₂) :
    IsShuffleOf (u₁ ++ u₂) (v₁ ++ v₂) (w₁ ++ w₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

/-- The concatenation `u ++ v` trivially splits into `u` followed by `v`. -/
theorem isShuffleOf_self_append (u v : List α) : IsShuffleOf u v (u ++ v) := by
  simpa using (isShuffleOf_nil_right.mpr rfl : IsShuffleOf u [] u).append
    (isShuffleOf_nil_left.mpr rfl : IsShuffleOf [] v v)

/-- Reversing all three words preserves `IsShuffleOf`. -/
theorem IsShuffleOf.reverse {u v w : List α} (h : IsShuffleOf u v w) :
    IsShuffleOf u.reverse v.reverse w.reverse := by
  induction h with
  | nil => exact .nil
  | left _ ih => simpa only [reverse_cons, append_nil] using ih.append (IsShuffleOf.left .nil)
  | right _ ih => simpa only [reverse_cons, append_nil] using ih.append (IsShuffleOf.right .nil)

/-- Applying an alphabet map `f : α → β` preserves `IsShuffleOf`. -/
theorem IsShuffleOf.map (f : α → β) {u v w : List α} (h : IsShuffleOf u v w) :
    IsShuffleOf (u.map f) (v.map f) (w.map f) := by
  induction h with | nil => exact .nil | left _ ih => exact .left ih | right _ ih => exact .right ih

/-- Expanding each letter by a morphism `f : α → List β` (`flatMap`) preserves `IsShuffleOf`. -/
theorem IsShuffleOf.flatMap (f : α → List β) {u v w : List α} (h : IsShuffleOf u v w) :
    IsShuffleOf (u.flatMap f) (v.flatMap f) (w.flatMap f) := by
  induction h with
  | nil => exact .nil
  | @left x _ _ _ _ ih =>
    simpa only [flatMap_cons, nil_append] using
      (isShuffleOf_nil_right.mpr rfl : IsShuffleOf (f x) [] (f x)).append ih
  | @right y _ _ _ _ ih =>
    simpa only [flatMap_cons, nil_append] using
      (isShuffleOf_nil_left.mpr rfl : IsShuffleOf [] (f y) (f y)).append ih

private lemma extractSubword_cons_map_succ (c : α) (w : List α) (I : Finset (Fin w.length)) :
    (c :: w).extractSubword (I.map ⟨Fin.succ, Fin.succ_injective _⟩) = w.extractSubword I := by
  let emb : Fin w.length ↪ Fin (c :: w).length := ⟨Fin.succ, Fin.succ_injective _⟩
  have hcard : (I.map emb).card = I.card := Finset.card_map _
  have hord :
      (I.map emb).orderEmbOfFin hcard =
        (I.orderEmbOfFin rfl).trans ⟨emb, Fin.succ_le_succ_iff⟩ := by
    symm
    refine Finset.orderEmbOfFin_unique' hcard fun k ↦ ?_
    exact Finset.mem_map.mpr ⟨I.orderEmbOfFin rfl k, Finset.orderEmbOfFin_mem I rfl k, rfl⟩
  refine ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
  rw [getElem_extractSubword, getElem_extractSubword]
  have hkI : k < I.card := by simpa using hk₂
  have happ := congrArg (fun g : Fin I.card ↪o Fin (c :: w).length ↦ g ⟨k, hkI⟩) hord
  have hlhs : (I.map emb).orderEmbOfFin rfl ⟨k, by simpa using hk₁⟩ =
      (I.map emb).orderEmbOfFin hcard ⟨k, hkI⟩ := by simp [Finset.orderEmbOfFin_apply]
  rw [hlhs, happ]; rfl

private lemma extractSubword_cons_insert_zero (c : α) (w : List α) (I : Finset (Fin w.length)) :
    (c :: w).extractSubword (insert 0 (I.map ⟨Fin.succ, Fin.succ_injective _⟩)) =
      c :: w.extractSubword I := by
  let emb : Fin w.length ↪ Fin (c :: w).length := ⟨Fin.succ, Fin.succ_injective _⟩
  let J : Finset (Fin (c :: w).length) := insert 0 (I.map emb)
  change (c :: w).extractSubword J = c :: w.extractSubword I
  have h0 : (0 : Fin (c :: w).length) ∉ I.map emb := by simp [emb]
  have hcard : J.card = I.card + 1 := by rw [Finset.card_insert_of_notMem h0, Finset.card_map]
  let gFun : Fin (I.card + 1) → Fin (c :: w).length :=
    Fin.cons 0 (fun k ↦ (I.orderEmbOfFin rfl k).succ)
  have hgMono : StrictMono gFun := by
    intro a b
    refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b <;> intro hab
    · exact False.elim (lt_irrefl _ hab)
    · exact Fin.succ_pos _
    · exact False.elim (Nat.not_lt_zero _ hab)
    · simp only [gFun, Fin.cons_succ, Fin.succ_lt_succ_iff] at hab ⊢
      exact (I.orderEmbOfFin rfl).strictMono hab
  let g : Fin (I.card + 1) ↪o Fin (c :: w).length := OrderEmbedding.ofStrictMono gFun hgMono
  have hord : J.orderEmbOfFin hcard = g := by
    symm; refine Finset.orderEmbOfFin_unique' hcard fun x ↦ ?_
    refine Fin.cases (Finset.mem_insert_self 0 _) (fun k ↦ Finset.mem_insert_of_mem ?_) x
    exact Finset.mem_map.mpr ⟨I.orderEmbOfFin rfl k, Finset.orderEmbOfFin_mem I rfl k, rfl⟩
  refine ext_getElem (by rw [length_extractSubword, hcard, length_cons, length_extractSubword])
    fun k hk₁ _ ↦ ?_
  rw [getElem_extractSubword]
  have hkJ : k < J.card := by rwa [length_extractSubword] at hk₁
  have hk' : k < I.card + 1 := hcard ▸ hkJ
  have happ := congrArg (fun f : Fin (I.card + 1) ↪o Fin (c :: w).length ↦ f ⟨k, hk'⟩) hord
  have hlhs : J.orderEmbOfFin rfl ⟨k, hkJ⟩ = J.orderEmbOfFin hcard ⟨k, hk'⟩ := by
    simp [Finset.orderEmbOfFin_apply]
  rw [hlhs, happ]
  rcases k with _ | k
  · rfl
  · have hkI : k < I.card := Nat.lt_of_succ_lt_succ hk'
    have hkL : k < (w.extractSubword I).length := by rwa [length_extractSubword]
    change (c :: w).get ((I.orderEmbOfFin rfl ⟨k, hkI⟩).succ) = (w.extractSubword I)[k]'hkL
    rw [getElem_extractSubword]; rfl

/-- Exact index-partition characterization of `IsShuffleOf`: `w` splits into `u` and `v` if and
only if there is a subset of positions `I : Finset (Fin w.length)` whose extracted subword is `u`
and whose complementary extracted subword is `v`. -/
theorem isShuffleOf_iff_exists_extractSubword {u v w : List α} :
    IsShuffleOf u v w ↔
      ∃ I : Finset (Fin w.length), w.extractSubword I = u ∧ w.extractSubword Iᶜ = v := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction h with
    | nil =>
      refine ⟨∅, extractSubword_empty [], ?_⟩
      have hempty : (∅ : Finset (Fin ([] : List α).length))ᶜ = ∅ := by ext i; exact Fin.elim0 i
      rw [hempty, extractSubword_empty]
    | @left x u' v' w' _ ih =>
      obtain ⟨I, hu, hv⟩ := ih
      let emb : Fin w'.length ↪ Fin (x :: w').length := ⟨Fin.succ, Fin.succ_injective _⟩
      refine ⟨insert 0 (I.map emb), by rw [extractSubword_cons_insert_zero, hu], ?_⟩
      have hcompl : (insert (0 : Fin (x :: w').length) (I.map emb))ᶜ = Iᶜ.map emb := by
        ext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [emb]
      rw [hcompl, extractSubword_cons_map_succ, hv]
    | @right y u' v' w' _ ih =>
      obtain ⟨I, hu, hv⟩ := ih
      let emb : Fin w'.length ↪ Fin (y :: w').length := ⟨Fin.succ, Fin.succ_injective _⟩
      refine ⟨I.map emb, by rw [extractSubword_cons_map_succ, hu], ?_⟩
      have hcompl : (I.map emb)ᶜ = insert (0 : Fin (y :: w').length) (Iᶜ.map emb) := by
        ext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [emb]
      rw [hcompl, extractSubword_cons_insert_zero, hv]
  · induction w generalizing u v with
    | nil =>
      rintro ⟨I, rfl, rfl⟩
      have hI : I = ∅ := by ext i; exact Fin.elim0 i
      have hIc : Iᶜ = ∅ := by ext i; exact Fin.elim0 i
      rw [hIc, hI, extractSubword_empty]; exact .nil
    | cons c w' ih =>
      rintro ⟨J, rfl, rfl⟩
      let emb : Fin w'.length ↪ Fin (c :: w').length := ⟨Fin.succ, Fin.succ_injective _⟩
      let I : Finset (Fin w'.length) := Finset.univ.filter fun i ↦ i.succ ∈ J
      by_cases h0 : (0 : Fin (c :: w').length) ∈ J
      · have hJ : J = insert 0 (I.map emb) := by
          ext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [I, emb, h0]
        have hJc : Jᶜ = Iᶜ.map emb := by
          ext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [I, emb, h0]
        rw [hJc, hJ, extractSubword_cons_insert_zero, extractSubword_cons_map_succ]
        exact .left (ih ⟨I, rfl, rfl⟩)
      · have hJ : J = I.map emb := by
          ext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [I, emb, h0]
        have hJc : Jᶜ = insert 0 (Iᶜ.map emb) := by
          ext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [I, emb, h0]
        rw [hJc, hJ, extractSubword_cons_map_succ, extractSubword_cons_insert_zero]
        exact .right (ih ⟨I, rfl, rfl⟩)

/-- Computable structural decision procedure for `IsShuffleOf`. -/
instance instDecidableIsShuffleOf [DecidableEq α] :
    ∀ (u v w : List α), Decidable (IsShuffleOf u v w)
  | u, v, [] => decidable_of_iff (u = [] ∧ v = []) isShuffleOf_nil_iff.symm
  | [], v, c :: w => decidable_of_iff (v = c :: w) isShuffleOf_nil_left.symm
  | x :: u, [], c :: w => decidable_of_iff (x :: u = c :: w) isShuffleOf_nil_right.symm
  | x :: u, y :: v, c :: w =>
      let _ := instDecidableIsShuffleOf u (y :: v) w
      let _ := instDecidableIsShuffleOf (x :: u) v w
      decidable_of_iff ((x = c ∧ IsShuffleOf u (y :: v) w) ∨ (y = c ∧ IsShuffleOf (x :: u) v w))
        ⟨by rintro (⟨rfl, h⟩ | ⟨rfl, h⟩); exacts [.left h, .right h],
         fun h ↦ by cases h with
          | left h' => exact Or.inl ⟨rfl, h'⟩
          | right h' => exact Or.inr ⟨rfl, h'⟩⟩

end Shuffles

/-! ### 3. Shuffle squares and fast FIFO queue-automaton decision procedure -/

section ShuffleSquares

variable {α β : Type*}

/-- A finite word `w : List α` is a *shuffle square* if it can be split into two identical disjoint
subwords (`IsShuffleOf u u w` for some `u : List α`). -/
def IsShuffleSquare (w : List α) : Prop := ∃ u : List α, IsShuffleOf u u w

lemma isShuffleSquare_def (w : List α) : IsShuffleSquare w = ∃ u : List α, IsShuffleOf u u w := rfl

@[grind =]
theorem isShuffleSquare_iff {w : List α} : IsShuffleSquare w ↔ ∃ u : List α, IsShuffleOf u u w :=
  Iff.rfl

/-- Index-subset characterization of shuffle squares: `w` is a shuffle square iff `Fin w.length`
splits into a subset `I` and its complement `Iᶜ` yielding identical extracted subwords. -/
theorem isShuffleSquare_iff_exists_extractSubword {w : List α} :
    IsShuffleSquare w ↔
      ∃ I : Finset (Fin w.length), w.extractSubword I = w.extractSubword Iᶜ := by
  rw [isShuffleSquare_iff]
  refine ⟨fun ⟨u, h⟩ ↦ ?_, fun ⟨I, hI⟩ ↦ ?_⟩
  · obtain ⟨I, hu, hv⟩ := isShuffleOf_iff_exists_extractSubword.mp h
    exact ⟨I, hu.trans hv.symm⟩
  · exact ⟨w.extractSubword I, isShuffleOf_iff_exists_extractSubword.mpr ⟨I, rfl, hI.symm⟩⟩

@[simp]
theorem isShuffleSquare_nil : IsShuffleSquare ([] : List α) := ⟨[], .nil⟩

/-- Every doubled word `u ++ u` (including `u = []`) is a shuffle square. -/
theorem isShuffleSquare_self_append (u : List α) : IsShuffleSquare (u ++ u) :=
  ⟨u, isShuffleOf_self_append u u⟩

/-- Every square word is a shuffle square. -/
theorem IsSquareWord.isShuffleSquare {w : List α} (hw : IsSquareWord w) : IsShuffleSquare w := by
  obtain ⟨u, _, rfl⟩ := hw; exact isShuffleSquare_self_append u

/-- The concatenation of two shuffle squares is a shuffle square. -/
theorem IsShuffleSquare.append {w₁ w₂ : List α}
    (h₁ : IsShuffleSquare w₁) (h₂ : IsShuffleSquare w₂) : IsShuffleSquare (w₁ ++ w₂) := by
  obtain ⟨u₁, hu₁⟩ := h₁; obtain ⟨u₂, hu₂⟩ := h₂; exact ⟨u₁ ++ u₂, hu₁.append hu₂⟩

/-- Flattening a list of shuffle squares yields a shuffle square. -/
theorem isShuffleSquare_flatten {L : List (List α)} (hL : ∀ u ∈ L, IsShuffleSquare u) :
    IsShuffleSquare L.flatten := by
  induction L with
  | nil => exact isShuffleSquare_nil
  | cons u L ih =>
    rw [flatten_cons]
    exact (hL u mem_cons_self).append (ih fun v hv ↦ hL v (mem_cons_of_mem u hv))

/-- Reversing a shuffle square yields a shuffle square. -/
theorem IsShuffleSquare.reverse {w : List α} (h : IsShuffleSquare w) :
    IsShuffleSquare w.reverse := by
  obtain ⟨u, hu⟩ := h; exact ⟨u.reverse, hu.reverse⟩

@[simp, grind =]
theorem isShuffleSquare_reverse_iff {w : List α} :
    IsShuffleSquare w.reverse ↔ IsShuffleSquare w :=
  ⟨fun h ↦ by simpa using h.reverse, IsShuffleSquare.reverse⟩

/-- Mapping letters through `f : α → β` preserves shuffle squares. -/
theorem IsShuffleSquare.map (f : α → β) {w : List α} (h : IsShuffleSquare w) :
    IsShuffleSquare (w.map f) := by
  obtain ⟨u, hu⟩ := h; exact ⟨u.map f, hu.map f⟩

/-- Expanding each letter via `f : α → List β` (`flatMap`) preserves shuffle squares. -/
theorem IsShuffleSquare.flatMap (f : α → List β) {w : List α} (h : IsShuffleSquare w) :
    IsShuffleSquare (w.flatMap f) := by
  obtain ⟨u, hu⟩ := h; exact ⟨u.flatMap f, hu.flatMap f⟩

/-- Every shuffle square has even length. -/
theorem IsShuffleSquare.even_length {w : List α} (h : IsShuffleSquare w) : Even w.length := by
  obtain ⟨u, hu⟩ := h; exact ⟨u.length, hu.length_eq.symm⟩

/-- Every shuffle square is an *even word*: each letter occurs an even number of times. -/
theorem IsShuffleSquare.even_count [DecidableEq α] {w : List α} (h : IsShuffleSquare w)
    (a : α) : Even (w.count a) := by
  obtain ⟨u, hu⟩ := h; exact ⟨u.count a, (hu.count_eq a).symm⟩

/-- Single-letter transition of the unmatched-prefix FIFO queue automaton for shuffle squares:
reading `c` with `rem` letters remaining strictly after `c`, each active queue `q ∈ qs` can either
enqueue `c` (when `q.length + 1 ≤ rem`) or dequeue `c` from its head (when `q = c :: q'`), followed
by deduplication. -/
def unmatchedQueueStep [DecidableEq α] (rem : ℕ) (c : α) (qs : List (List α)) : List (List α) :=
  (qs.flatMap fun q ↦
    (if q.length + 1 ≤ rem then [q ++ [c]] else []) ++
    match q with
    | d :: q' => if d = c then [q'] else []
    | [] => []).dedup

lemma unmatchedQueueStep_def [DecidableEq α] (rem : ℕ) (c : α) (qs : List (List α)) :
    unmatchedQueueStep rem c qs =
      (qs.flatMap fun q ↦
        (if q.length + 1 ≤ rem then [q ++ [c]] else []) ++
        match q with
        | d :: q' => if d = c then [q'] else []
        | [] => []).dedup := rfl

@[simp]
theorem mem_unmatchedQueueStep [DecidableEq α] {rem : ℕ} {c : α} {qs : List (List α)}
    {q' : List α} :
    q' ∈ unmatchedQueueStep rem c qs ↔
      ∃ q ∈ qs, (q.length + 1 ≤ rem ∧ q' = q ++ [c]) ∨ q = c :: q' := by
  simp only [unmatchedQueueStep, mem_dedup, mem_flatMap, mem_append]
  refine ⟨fun ⟨q, hq, hstep⟩ ↦ ⟨q, hq, ?_⟩, fun ⟨q, hq, hstep⟩ ↦ ⟨q, hq, ?_⟩⟩
  · rcases hstep with h1 | h2
    · split_ifs at h1 with hle
      · simp only [mem_singleton] at h1; exact Or.inl ⟨hle, h1⟩
      · simp at h1
    · rcases q with _ | ⟨d, q₀⟩
      · simp at h2
      · dsimp only at h2
        split_ifs at h2 with hdc
        · simp only [mem_singleton] at h2; subst hdc h2; exact Or.inr rfl
        · simp at h2
  · rcases hstep with ⟨hle, rfl⟩ | rfl
    · exact Or.inl (by simp [hle])
    · exact Or.inr (by simp)

/-- Iterates `unmatchedQueueStep` across a remaining suffix `w`, passing the exact remaining
suffix length at each step. -/
def unmatchedQueuesFrom [DecidableEq α] (qs : List (List α)) : List α → List (List α)
  | [] => qs
  | c :: w => unmatchedQueuesFrom (unmatchedQueueStep w.length c qs) w

@[simp]
theorem unmatchedQueuesFrom_nil [DecidableEq α] (qs : List (List α)) :
    unmatchedQueuesFrom qs [] = qs := rfl

@[simp]
theorem unmatchedQueuesFrom_cons [DecidableEq α] (qs : List (List α)) (c : α) (w : List α) :
    unmatchedQueuesFrom qs (c :: w) =
      unmatchedQueuesFrom (unmatchedQueueStep w.length c qs) w := rfl

/-- Fast computable Boolean decision procedure for shuffle squares via deduplicated FIFO queue
dynamic programming. -/
def isShuffleSquareBool [DecidableEq α] (w : List α) : Bool :=
  (w.length % 2 == 0) && decide ([] ∈ unmatchedQueuesFrom [[]] w)

lemma isShuffleSquareBool_def [DecidableEq α] (w : List α) :
    isShuffleSquareBool w =
      ((w.length % 2 == 0) && decide ([] ∈ unmatchedQueuesFrom [[]] w)) := rfl

private inductive CanClearQueue : List α → List α → Prop
  | nil : CanClearQueue [] []
  | enqueue {c : α} {q w : List α} :
      q.length + 1 ≤ w.length → CanClearQueue (q ++ [c]) w → CanClearQueue q (c :: w)
  | dequeue {c : α} {q w : List α} :
      CanClearQueue q w → CanClearQueue (c :: q) (c :: w)

private lemma canClearQueue_nil_right_iff {q : List α} : CanClearQueue q [] ↔ q = [] := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ .nil⟩
  generalize hw : ([] : List α) = w at h
  cases h with | nil => rfl | enqueue _ _ => cases hw | dequeue _ => cases hw

private lemma nil_mem_unmatchedQueuesFrom_iff [DecidableEq α] (qs : List (List α)) (w : List α) :
    [] ∈ unmatchedQueuesFrom qs w ↔ ∃ q ∈ qs, CanClearQueue q w := by
  induction w generalizing qs with
  | nil => simp [canClearQueue_nil_right_iff]
  | cons c w ih =>
    rw [unmatchedQueuesFrom_cons, ih]
    refine ⟨fun ⟨q', hq', hclear⟩ ↦ ?_, fun ⟨q, hq, hclear⟩ ↦ ?_⟩
    · obtain ⟨q, hq, ⟨hle, rfl⟩ | rfl⟩ := mem_unmatchedQueueStep.mp hq'
      · exact ⟨q, hq, .enqueue hle hclear⟩
      · exact ⟨c :: q', hq, .dequeue hclear⟩
    · cases hclear with
      | enqueue hle hnext =>
        exact ⟨q ++ [c], mem_unmatchedQueueStep.mpr ⟨q, hq, Or.inl ⟨hle, rfl⟩⟩, hnext⟩
      | dequeue hnext =>
        rename_i q₀; exact ⟨q₀, mem_unmatchedQueueStep.mpr ⟨c :: q₀, hq, Or.inr rfl⟩, hnext⟩

private lemma CanClearQueue.exists_isShuffleOf {q w : List α} (h : CanClearQueue q w) :
    ∃ u : List α, IsShuffleOf u (q ++ u) w := by
  induction h with
  | nil => exact ⟨[], .nil⟩
  | enqueue _ _ ih =>
    obtain ⟨u, hu⟩ := ih; rw [append_assoc, singleton_append] at hu; exact ⟨_ :: u, .left hu⟩
  | dequeue _ ih => obtain ⟨u, hu⟩ := ih; exact ⟨u, .right hu⟩

private lemma canClearQueue_of_isShuffleOf :
    ∀ (w q u : List α), IsShuffleOf u (q ++ u) w → CanClearQueue q w
  | [], q, u, h => by
    obtain ⟨rfl, hq⟩ := isShuffleOf_nil_iff.mp h; rw [append_nil] at hq; subst hq; exact .nil
  | c :: w, [], u, h => by
    rw [nil_append] at h; generalize hv : u = v at h
    cases h with
    | left h' =>
      rename_i u₁; subst hv
      have hlen : ([] : List α).length + 1 ≤ w.length := by
        have := h'.length_eq; simp only [length_cons, length_nil] at this ⊢; omega
      exact .enqueue hlen (canClearQueue_of_isShuffleOf w [c] u₁ h')
    | right h' =>
      rename_i v₁; subst hv; have hsymm := h'.symm
      have hlen : ([] : List α).length + 1 ≤ w.length := by
        have := hsymm.length_eq; simp only [length_cons, length_nil] at this ⊢; omega
      exact .enqueue hlen (canClearQueue_of_isShuffleOf w [c] v₁ hsymm)
  | c :: w, d :: q', u, h => by
    rw [cons_append] at h; generalize hv : d :: (q' ++ u) = v at h
    cases h with
    | left h' =>
      rename_i u₁
      have hv' : v = ((d :: q') ++ [c]) ++ u₁ := by simpa [append_assoc] using hv.symm
      rw [hv'] at h'
      have hlen : (d :: q').length + 1 ≤ w.length := by
        have := h'.length_eq; simp only [length_append, length_cons, length_nil] at this ⊢; omega
      exact .enqueue hlen (canClearQueue_of_isShuffleOf w ((d :: q') ++ [c]) u₁ h')
    | right h' =>
      rename_i v₁; obtain ⟨rfl, hv₁⟩ := List.cons.inj hv; rw [← hv₁] at h'
      exact .dequeue (canClearQueue_of_isShuffleOf w q' u h')

/-- Exact equivalence between `IsShuffleSquare` and the FIFO queue-DP Boolean decision procedure
`isShuffleSquareBool`. -/
theorem isShuffleSquare_iff_isShuffleSquareBool [DecidableEq α] (w : List α) :
    IsShuffleSquare w ↔ isShuffleSquareBool w = true := by
  rw [isShuffleSquareBool_def, Bool.and_eq_true, beq_iff_eq, decide_eq_true_iff,
    nil_mem_unmatchedQueuesFrom_iff]
  refine ⟨fun hw ↦ ?_, fun ⟨_, q, hq, hclear⟩ ↦ ?_⟩
  · obtain ⟨k, hk⟩ := hw.even_length; obtain ⟨u, hu⟩ := hw
    exact ⟨by omega, [], mem_singleton_self [],
      canClearQueue_of_isShuffleOf w [] u (by simpa using hu)⟩
  · rw [mem_singleton] at hq; subst hq
    obtain ⟨u, hu⟩ := hclear.exists_isShuffleOf; exact ⟨u, by simpa using hu⟩

/-- Fast computable `Decidable` instance for `IsShuffleSquare` backed by `isShuffleSquareBool`. -/
instance instDecidableIsShuffleSquare [DecidableEq α] (w : List α) :
    Decidable (IsShuffleSquare w) :=
  decidable_of_iff (isShuffleSquareBool w = true) (isShuffleSquare_iff_isShuffleSquareBool w).symm

end ShuffleSquares

/-! ### 4. Concrete word benchmarks from Section 2.1 -/

section Benchmarks

/-- The word `attic` is a scattered subword of `mathematics`. -/
theorem sublist_attic_mathematics : "attic".toList <+ "mathematics".toList := by decide

/-- The word `thema` is a contiguous factor (`IsInfix`) of `mathematics`. -/
theorem isInfix_thema_mathematics : "thema".toList <:+: "mathematics".toList := by decide

/-- The word `hotshots` is a square word (`hots` repeated twice). -/
theorem isSquareWord_hotshots : IsSquareWord "hotshots".toList := by decide

/-- The word `tuteurer` is a shuffle square (splitting into two copies of `tuer`). -/
theorem isShuffleSquare_tuteurer : IsShuffleSquare "tuteurer".toList := by decide

/-- The shuffle square `tuteurer` is not a square word. -/
theorem not_isSquareWord_tuteurer : ¬ IsSquareWord "tuteurer".toList := by decide

end Benchmarks

end Papers.arxiv_2308_13882
