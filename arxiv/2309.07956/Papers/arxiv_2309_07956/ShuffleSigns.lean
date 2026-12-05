module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mykola Semenyakin, Yevheniia Cheipesh, and
   Yaroslav Herasymenko, "Classifying fermionic states via many-body correlation measures",
   arXiv:2309.07956v1, https://arxiv.org/abs/2309.07956v1, DOI:
   https://doi.org/10.22331/q-2025-04-15-1705, Quantum 9, 1705 (2025). Original paper copyright
   (c) 2025 Mykola Semenyakin, Yevheniia Cheipesh, and Yaroslav Herasymenko, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of CC BY 4.0 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Pairwise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Ordered Sequences, Finite Subsets, and Fermionic Shuffle Signs

Ordered mode sequences, inversion counts, binary and multi-argument shuffle signs $\sigma$, and
list/partition shuffle-sign laws from *Classifying fermionic states via many-body correlation
measures* (`arXiv:2309.07956v1`, Appendices A, H, and I).

## Main declarations

* `orderedSeqEquivFinset`: bijection between strictly increasing lists and `Finset ι`.
* `inversions`, `shuffleSign`, `listShuffleSign`, Eqs. (23)–(26) (`listShuffleSign_three`,
  `shuffleSign_union_left`, `shuffleSign_union_right`, `shuffleSign_comm`,
  `shuffleSign_eq_one_of_lt`).
* `listShuffleSign_append_eq`, `listShuffleSign_swap_adj`, `listPairShuffleSign_perm`,
  `listShuffleSign_union_chain`, `partitionSign`: list/partition shuffle signs for Theorems 2–3.
-/

public section

namespace Papers.arxiv_2309_07956

open scoped BigOperators

section OrderedSequences

variable {ι : Type*} [LinearOrder ι]

/-- Bijection between strictly increasing lists in `ι` and finite subsets `Finset ι`. -/
def orderedSeqEquivFinset : {L : List ι // L.Pairwise (· < ·)} ≃ Finset ι where
  toFun L := L.1.toFinset
  invFun A := ⟨A.sort (· ≤ ·), A.sortedLT_sort.pairwise⟩
  left_inv := by
    rintro ⟨L, hL⟩; ext1
    exact (List.toFinset_sort (· ≤ ·) hL.nodup).mpr (hL.imp le_of_lt)
  right_inv A := A.sort_toFinset (· ≤ ·)

@[simp] theorem orderedSeqEquivFinset_apply (L : {L : List ι // L.Pairwise (· < ·)}) :
    orderedSeqEquivFinset L = L.1.toFinset := by rfl
@[simp] theorem orderedSeqEquivFinset_symm_coe (A : Finset ι) :
    ((orderedSeqEquivFinset.symm A : {L : List ι // L.Pairwise (· < ·)}) : List ι) =
      A.sort (· ≤ ·) := by rfl

/-- Number of inversions `|(A ×ˢ B).filter (fun p ↦ p.2 < p.1)|`. -/
def inversions (A B : Finset ι) : ℕ :=
  ((A ×ˢ B).filter (fun p : ι × ι ↦ p.2 < p.1)).card

theorem inversions_def (A B : Finset ι) :
    inversions A B = ((A ×ˢ B).filter (fun p : ι × ι ↦ p.2 < p.1)).card := by rfl

/-- Permutation shuffle sign $\sigma(A, B) = (-1)^{\mathrm{inversions}(A, B)}$. -/
def shuffleSign (A B : Finset ι) : ℤ := (-1 : ℤ) ^ inversions A B

theorem shuffleSign_def (A B : Finset ι) :
    shuffleSign A B = (-1 : ℤ) ^ inversions A B := by rfl

/-- Multi-argument shuffle sign $\sigma(A_1, \dots, A_m)$ for a list of finite subsets. -/
def listShuffleSign : List (Finset ι) → ℤ
  | [] => 1
  | A :: L => (L.map (shuffleSign A)).prod * listShuffleSign L

@[simp] theorem inversions_empty_left (B : Finset ι) : inversions ∅ B = 0 := by simp [inversions]
@[simp] theorem inversions_empty_right (A : Finset ι) : inversions A ∅ = 0 := by simp [inversions]
@[simp] theorem shuffleSign_empty_left (B : Finset ι) :
    shuffleSign ∅ B = 1 := by simp [shuffleSign]
@[simp] theorem shuffleSign_empty_right (A : Finset ι) :
    shuffleSign A ∅ = 1 := by simp [shuffleSign]
@[simp] theorem shuffleSign_mul_self (A B : Finset ι) :
    shuffleSign A B * shuffleSign A B = 1 := by
  rw [shuffleSign_def, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
@[simp] theorem shuffleSign_cast_mul_self {R : Type*} [Ring R] (A B : Finset ι) :
    (shuffleSign A B : R) * (shuffleSign A B : R) = 1 := by
  rw [← Int.cast_mul, shuffleSign_mul_self, Int.cast_one]
@[simp] theorem shuffleSign_sq (A B : Finset ι) : shuffleSign A B ^ 2 = 1 := by
  rw [sq, shuffleSign_mul_self]
@[simp] theorem shuffleSign_ne_zero (A B : Finset ι) : shuffleSign A B ≠ 0 := by
  rw [shuffleSign_def]; exact pow_ne_zero _ (by decide)
@[simp] theorem listShuffleSign_nil : listShuffleSign ([] : List (Finset ι)) = 1 := by rfl
@[simp] theorem listShuffleSign_cons (A : Finset ι) (L : List (Finset ι)) :
    listShuffleSign (A :: L) = (L.map (shuffleSign A)).prod * listShuffleSign L := by rfl
theorem listShuffleSign_singleton (A : Finset ι) : listShuffleSign [A] = 1 := by simp
theorem listShuffleSign_reverse_singleton (A : Finset ι) :
    listShuffleSign ([A] : List (Finset ι)).reverse = 1 := by simp
theorem listShuffleSign_pair (A B : Finset ι) :
    listShuffleSign [A, B] = shuffleSign A B := by simp

theorem listShuffleSign_append (L₁ L₂ : List (Finset ι)) : listShuffleSign (L₁ ++ L₂) =
    listShuffleSign L₁ * (L₁.map (fun A ↦ (L₂.map (shuffleSign A)).prod)).prod *
      listShuffleSign L₂ := by
  induction L₁ with
  | nil => simp
  | cons A L₁ ih => simp only [List.cons_append, listShuffleSign_cons, List.map_append,
      List.prod_append, List.map_cons, List.prod_cons, ih]; ring

private lemma list_prod_mul_self {α : Type*} (L : List α) (f : α → ℤ)
    (hf : ∀ a, f a * f a = 1) : (L.map f).prod * (L.map f).prod = 1 := by
  induction L <;> simp_all [mul_mul_mul_comm]

/-- Cancellation of squared products of pairwise shuffle signs along a list. -/
theorem listShuffleSign_prod_mul_cancel {α : Type*} (L : List α) (f g : α → Finset ι) :
    (L.map (fun a ↦ shuffleSign (f a) (g a))).prod *
        (L.map (fun a ↦ shuffleSign (f a) (g a))).prod = 1 :=
  list_prod_mul_self L _ (fun _ ↦ shuffleSign_mul_self _ _)

@[simp] theorem listShuffleSign_mul_self (L : List (Finset ι)) :
    listShuffleSign L * listShuffleSign L = 1 := by
  induction L with | nil => simp | cons A L ih =>
    simp only [listShuffleSign_cons]
    rw [mul_mul_mul_comm, list_prod_mul_self L _ (shuffleSign_mul_self A), ih, mul_one]
@[simp] theorem listShuffleSign_cast_mul_self {R : Type*} [Ring R] (L : List (Finset ι)) :
    (listShuffleSign L : R) * (listShuffleSign L : R) = 1 := by
  rw [← Int.cast_mul, listShuffleSign_mul_self, Int.cast_one]
@[simp] theorem listShuffleSign_sq (L : List (Finset ι)) : listShuffleSign L ^ 2 = 1 := by
  rw [sq, listShuffleSign_mul_self]
@[simp] theorem listShuffleSign_ne_zero (L : List (Finset ι)) : listShuffleSign L ≠ 0 := by
  intro h; have hs := listShuffleSign_mul_self L; rw [h, zero_mul] at hs; exact zero_ne_one hs

/-- Additivity of inversion counts in the left argument for disjoint sets. -/
theorem inversions_union_left {A B : Finset ι} (hAB : Disjoint A B) (C : Finset ι) :
    inversions (A ∪ B) C = inversions A C + inversions B C := by
  simp only [inversions, Finset.union_product, Finset.filter_union]
  exact Finset.card_union_of_disjoint <| Disjoint.mono (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) (Finset.disjoint_product.mpr (Or.inl hAB))

/-- Additivity of inversion counts in the right argument for disjoint sets. -/
theorem inversions_union_right (A : Finset ι) {B C : Finset ι} (hBC : Disjoint B C) :
    inversions A (B ∪ C) = inversions A B + inversions A C := by
  simp only [inversions, Finset.product_union, Finset.filter_union]
  exact Finset.card_union_of_disjoint <| Disjoint.mono (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) (Finset.disjoint_product.mpr (Or.inr hBC))

/-- Left multiplicativity $\sigma(A \cup B, C) = \sigma(A, C)\sigma(B, C)$. -/
theorem shuffleSign_union_left {A B : Finset ι} (hAB : Disjoint A B) (C : Finset ι) :
    shuffleSign (A ∪ B) C = shuffleSign A C * shuffleSign B C := by
  rw [shuffleSign_def, inversions_union_left hAB, pow_add]; rfl

/-- Right multiplicativity $\sigma(A, B \cup C) = \sigma(A, B)\sigma(A, C)$. -/
theorem shuffleSign_union_right (A : Finset ι) {B C : Finset ι} (hBC : Disjoint B C) :
    shuffleSign A (B ∪ C) = shuffleSign A B * shuffleSign A C := by
  rw [shuffleSign_def, inversions_union_right A hBC, pow_add]; rfl

/-- Three-argument shuffle sign decomposition (Eq. (23)). -/
theorem listShuffleSign_three {A B : Finset ι} (hAB : Disjoint A B) (C : Finset ι) :
    listShuffleSign [A, B, C] = shuffleSign A B * shuffleSign (A ∪ B) C := by
  simp only [listShuffleSign, List.map, List.prod_cons, List.prod_nil, mul_one,
    shuffleSign_union_left hAB]; ring

/-- For disjoint `A` and `B`, `inversions A B + inversions B A = A.card * B.card`. -/
theorem inversions_add_inversions_comm {A B : Finset ι} (hAB : Disjoint A B) :
    inversions A B + inversions B A = A.card * B.card := by
  rw [inversions_def, inversions_def]
  have hswap : ((B ×ˢ A).filter (fun p : ι × ι ↦ p.2 < p.1)).card =
      ((A ×ˢ B).filter (fun p : ι × ι ↦ p.1 < p.2)).card :=
    Finset.card_bij (fun p _ ↦ p.swap)
      (fun ⟨_, _⟩ hp ↦ by simpa [Finset.mem_filter, Finset.mem_product, and_comm] using hp)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ Prod.swap_inj.mp h)
      (fun ⟨a, b⟩ hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_product] at hp
        exact ⟨(b, a), by simp [Finset.mem_filter, Finset.mem_product, hp.1.1, hp.1.2, hp.2],
          rfl⟩)
  rw [hswap, ← Finset.card_union_of_disjoint]
  · have hunion : (A ×ˢ B).filter (fun p : ι × ι ↦ p.2 < p.1) ∪
        (A ×ˢ B).filter (fun p : ι × ι ↦ p.1 < p.2) = A ×ˢ B := by
      ext ⟨a, b⟩; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      refine ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun ⟨ha, hb⟩ ↦ ?_⟩
      rcases lt_or_gt_of_ne (fun h : a = b ↦ Finset.disjoint_left.mp hAB ha (h ▸ hb)) with
        h | h <;> [exact Or.inr ⟨⟨ha, hb⟩, h⟩; exact Or.inl ⟨⟨ha, hb⟩, h⟩]
    rw [hunion, Finset.card_product]
  · rw [Finset.disjoint_filter]; exact fun ⟨_, _⟩ _ h1 h2 ↦ lt_asymm h1 h2

/-- Commutation rule $\sigma(A, B) = (-1)^{|A| \cdot |B|} \sigma(B, A)$ (Eq. (25)). -/
theorem shuffleSign_comm {A B : Finset ι} (hAB : Disjoint A B) :
    shuffleSign A B = (-1 : ℤ) ^ (A.card * B.card) * shuffleSign B A := by
  rw [← inversions_add_inversions_comm hAB, pow_add, ← shuffleSign_def, ← shuffleSign_def,
    mul_assoc, shuffleSign_mul_self, mul_one]

/-- When all elements of `A` are strictly less than all elements of `B`, `inversions A B = 0`. -/
theorem inversions_eq_zero_of_lt {A B : Finset ι} (h : ∀ a ∈ A, ∀ b ∈ B, a < b) :
    inversions A B = 0 := by
  rw [inversions_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun ⟨a, b⟩ hp ↦
    not_lt_of_gt (h a (Finset.mem_product.mp hp).1 b (Finset.mem_product.mp hp).2)

/-- When $A < B$, the shuffle sign $\sigma(A, B)$ equals `1` (Eq. (26)). -/
theorem shuffleSign_eq_one_of_lt {A B : Finset ι} (h : ∀ a ∈ A, ∀ b ∈ B, a < b) :
    shuffleSign A B = 1 := by rw [shuffleSign_def, inversions_eq_zero_of_lt h, pow_zero]

/-- Inversions between `S` and `{j}` equal `(S.filter (fun s ↦ j < s)).card`. -/
theorem inversions_singleton_right (S : Finset ι) (j : ι) :
    inversions S {j} = (S.filter (fun s ↦ j < s)).card := by
  rw [inversions_def]
  refine Finset.card_bij (fun p _ ↦ p.1)
    (fun ⟨_, _⟩ hp ↦ by simp_all [Finset.mem_filter])
    (fun ⟨_, _⟩ hp₁ ⟨_, _⟩ hp₂ h ↦ by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp₁ hp₂
      exact Prod.ext h (hp₁.1.2.trans hp₂.1.2.symm))
    (fun s hs ↦ ⟨(s, j), by simpa [Finset.mem_filter] using hs, rfl⟩)

/-- Inversions between `{j}` and `S` equal `(S.filter (fun s ↦ s < j)).card`. -/
theorem inversions_singleton_left (j : ι) (S : Finset ι) :
    inversions {j} S = (S.filter (fun s ↦ s < j)).card := by
  rw [inversions_def]
  refine Finset.card_bij (fun p _ ↦ p.2)
    (fun ⟨_, _⟩ hp ↦ by simp_all [Finset.mem_filter])
    (fun ⟨_, _⟩ hp₁ ⟨_, _⟩ hp₂ h ↦ by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp₁ hp₂
      exact Prod.ext (hp₁.1.1.trans hp₂.1.1.symm) h)
    (fun s hs ↦ ⟨(j, s), by simpa [Finset.mem_filter] using hs, rfl⟩)

/-- Two-element singleton shuffle sign anticommutation for distinct elements `i ≠ j`. -/
theorem shuffleSign_singleton_comm {i j : ι} (hij : i ≠ j) :
    shuffleSign ({i} : Finset ι) {j} = - shuffleSign ({j} : Finset ι) {i} := by
  rw [shuffleSign_comm (Finset.disjoint_singleton.mpr hij)]; simp

/-- Two-element deletion exchange identity for shuffle signs when `i ∈ S`, `j ∈ S`, `i ≠ j`. -/
theorem shuffleSign_sdiff_exchange {S : Finset ι} {i j : ι} (hi : i ∈ S) (hj : j ∈ S)
    (hij : i ≠ j) :
    shuffleSign (S \ {i, j}) {i} * shuffleSign (S \ {j}) {j} =
      - (shuffleSign (S \ {i, j}) {j} * shuffleSign (S \ {i}) {i}) := by
  have hSj : S \ {j} = (S \ {i, j}) ∪ {i} := by
    ext x; by_cases hxi : x = i <;> simp [hxi, hi, hij]
  have hSi : S \ {i} = (S \ {i, j}) ∪ {j} := by
    ext x; by_cases hxj : x = j <;> simp [hxj, hj, hij.symm]
  rw [hSj, hSi, shuffleSign_union_left (by simp [Finset.disjoint_singleton_right]),
    shuffleSign_union_left (by simp [Finset.disjoint_singleton_right]),
    shuffleSign_singleton_comm hij]; ring

/-- Two-element insertion exchange identity for shuffle signs when `i ∉ S`, `j ∉ S`, `i ≠ j`. -/
theorem shuffleSign_union_singleton_exchange {S : Finset ι} {i j : ι} (hi : i ∉ S) (hj : j ∉ S)
    (hij : i ≠ j) :
    shuffleSign S {i} * shuffleSign (S ∪ {i}) {j} =
      - (shuffleSign S {j} * shuffleSign (S ∪ {j}) {i}) := by
  rw [shuffleSign_union_left (Finset.disjoint_singleton_right.mpr hi),
    shuffleSign_union_left (Finset.disjoint_singleton_right.mpr hj),
    shuffleSign_singleton_comm hij]; ring

/-! ### List unions, splitting, adjacent swaps, and partition signs -/

theorem mem_foldr_union {x : ι} {L : List (Finset ι)} :
    x ∈ L.foldr (· ∪ ·) (∅ : Finset ι) ↔ ∃ A ∈ L, x ∈ A := by
  induction L with
  | nil => simp
  | cons A L ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]
    exact ⟨fun h ↦ h.elim (⟨A, Or.inl rfl, ·⟩) (fun ⟨B, h⟩ ↦ ⟨B, Or.inr h.1, h.2⟩),
      fun ⟨B, h, hx⟩ ↦ h.elim (· ▸ Or.inl hx) (fun hB ↦ Or.inr ⟨B, hB, hx⟩)⟩
theorem foldr_union_perm {L₁ L₂ : List (Finset ι)} (h : L₁.Perm L₂) :
    L₁.foldr (· ∪ ·) (∅ : Finset ι) = L₂.foldr (· ∪ ·) (∅ : Finset ι) := by
  ext x; simp only [mem_foldr_union]
  exact ⟨fun ⟨A, hA, hx⟩ ↦ ⟨A, h.mem_iff.mp hA, hx⟩, fun ⟨A, hA, hx⟩ ↦ ⟨A, h.mem_iff.mpr hA, hx⟩⟩
theorem foldr_union_reverse (L : List (Finset ι)) :
    L.reverse.foldr (· ∪ ·) (∅ : Finset ι) = L.foldr (· ∪ ·) (∅ : Finset ι) :=
  foldr_union_perm L.reverse_perm
theorem foldr_union_eq_biUnion {α : Type*} [DecidableEq α] (L : List α) (f : α → Finset ι) :
    (L.map f).foldr (· ∪ ·) (∅ : Finset ι) = L.toFinset.biUnion f := by
  ext x; simp only [mem_foldr_union, List.mem_map, Finset.mem_biUnion, List.mem_toFinset]
  exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hx⟩ ↦ ⟨a, ha, hx⟩, fun ⟨a, ha, hx⟩ ↦ ⟨f a, ⟨a, ha, rfl⟩, hx⟩⟩
theorem disjoint_foldr_union_right {A : Finset ι} {L : List (Finset ι)} :
    Disjoint A (L.foldr (· ∪ ·) (∅ : Finset ι)) ↔ ∀ B ∈ L, Disjoint A B := by
  simp only [Finset.disjoint_right, mem_foldr_union]
  exact ⟨fun h B hB x hx ↦ h ⟨B, hB, hx⟩, fun h x ⟨B, hB, hx⟩ ↦ h B hB hx⟩
theorem card_foldr_union_of_pairwise {L : List (Finset ι)} (hL : L.Pairwise Disjoint) :
    (L.foldr (· ∪ ·) (∅ : Finset ι)).card = (L.map Finset.card).sum := by
  induction L <;>
    simp_all [List.pairwise_cons, Finset.card_union_of_disjoint, disjoint_foldr_union_right]
theorem shuffleSign_foldr_union_left {L : List (Finset ι)} (hL : L.Pairwise Disjoint)
    (B : Finset ι) :
    shuffleSign (L.foldr (· ∪ ·) (∅ : Finset ι)) B = (L.map (fun A ↦ shuffleSign A B)).prod := by
  induction L <;>
    simp_all [List.pairwise_cons, shuffleSign_union_left, disjoint_foldr_union_right]
theorem shuffleSign_foldr_union_right (A : Finset ι) {L : List (Finset ι)}
    (hL : L.Pairwise Disjoint) :
    shuffleSign A (L.foldr (· ∪ ·) (∅ : Finset ι)) = (L.map (shuffleSign A)).prod := by
  induction L <;>
    simp_all [List.pairwise_cons, shuffleSign_union_right, disjoint_foldr_union_right]

/-- Multi-argument shuffle sign of an appended list of pairwise disjoint subsets. -/
theorem listShuffleSign_append_eq {L₁ L₂ : List (Finset ι)}
    (h₁ : L₁.Pairwise Disjoint) (h₂ : L₂.Pairwise Disjoint) :
    listShuffleSign (L₁ ++ L₂) = listShuffleSign L₁ * listShuffleSign L₂ *
      shuffleSign (L₁.foldr (· ∪ ·) (∅ : Finset ι)) (L₂.foldr (· ∪ ·) (∅ : Finset ι)) := by
  rw [listShuffleSign_append, shuffleSign_foldr_union_left h₁]
  have hcon : L₁.map (fun A ↦ (L₂.map (shuffleSign A)).prod) =
      L₁.map (fun A ↦ shuffleSign A (L₂.foldr (· ∪ ·) (∅ : Finset ι))) :=
    List.map_congr_left fun A _ ↦ (shuffleSign_foldr_union_right A h₂).symm
  rw [hcon]; ring

theorem listShuffleSign_append_singleton (L : List (Finset ι)) (A : Finset ι) :
    listShuffleSign (L ++ [A]) = listShuffleSign L * (L.map (fun B ↦ shuffleSign B A)).prod := by
  rw [listShuffleSign_append, listShuffleSign_singleton, mul_one]; congr 1; simp

theorem listShuffleSign_reverse_cons {A : Finset ι} {L : List (Finset ι)}
    (hL : L.Pairwise Disjoint) :
    listShuffleSign (A :: L).reverse =
      listShuffleSign L.reverse * shuffleSign (L.foldr (· ∪ ·) (∅ : Finset ι)) A := by
  have hrev := (L.reverse_perm.pairwise_iff (fun h ↦ h.symm)).mpr hL
  rw [List.reverse_cons, listShuffleSign_append_singleton,
    ← shuffleSign_foldr_union_left hrev A, foldr_union_reverse]

/-- Swapping two leading disjoint subsets multiplies `listShuffleSign` by $(-1)^{|A| |B|}$. -/
theorem listShuffleSign_swap_head {A B : Finset ι} (hAB : Disjoint A B) (L : List (Finset ι)) :
    listShuffleSign (A :: B :: L) =
      (-1 : ℤ) ^ (A.card * B.card) * listShuffleSign (B :: A :: L) := by
  simp only [listShuffleSign_cons, List.map_cons, List.prod_cons, shuffleSign_comm hAB]; ring

/-- Swapping two adjacent disjoint subsets inside `L₁ ++ A :: B :: L₂` multiplies
`listShuffleSign` by $(-1)^{|A| \cdot |B|}$. -/
theorem listShuffleSign_swap_adj (L₁ L₂ : List (Finset ι)) {A B : Finset ι}
    (hAB : Disjoint A B) :
    listShuffleSign (L₁ ++ A :: B :: L₂) =
      (-1 : ℤ) ^ (A.card * B.card) * listShuffleSign (L₁ ++ B :: A :: L₂) := by
  induction L₁ with
  | nil => exact listShuffleSign_swap_head hAB L₂
  | cons X L₁ ih =>
    simp only [List.cons_append, listShuffleSign_cons, List.map_append, List.map_cons,
      List.prod_append, List.prod_cons, ih]; ring

private lemma shuffleSign_sdiff_split {G A B : Finset ι} (hB : B ⊆ G) (hAB : Disjoint A B) :
    shuffleSign (G \ A) A = shuffleSign (G \ (A ∪ B)) A * shuffleSign B A := by
  have hEq : G \ A = (G \ (A ∪ B)) ∪ B := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
    have : x ∈ B → x ∈ G := (hB ·)
    have : x ∈ A → x ∉ B := (Finset.disjoint_left.mp hAB ·); tauto
  rw [hEq]; exact shuffleSign_union_left
    (Disjoint.mono_right Finset.subset_union_right Finset.sdiff_disjoint) A

/-- Chain decomposition for $\sigma(G \setminus P, P)$ when $P = \bigcup_{A \in L} A$ is a
pairwise disjoint union of subsets of $G$ (Appendix I, Eq. `\label{eq:G_P_chain}`). -/
theorem listShuffleSign_union_chain {G : Finset ι} {L : List (Finset ι)}
    (hsub : ∀ P ∈ L, P ⊆ G) (hdisj : L.Pairwise Disjoint) :
    shuffleSign (G \ L.foldr (· ∪ ·) (∅ : Finset ι)) (L.foldr (· ∪ ·) (∅ : Finset ι)) =
      listShuffleSign L.reverse * listShuffleSign L *
        (L.map (fun P ↦ shuffleSign (G \ P) P)).prod := by
  induction L with
  | nil => simp
  | cons P L ih =>
    rw [List.pairwise_cons] at hdisj
    let U : Finset ι := L.foldr (· ∪ ·) (∅ : Finset ι)
    have hsubL : ∀ A ∈ L, A ⊆ G := fun A hA ↦ hsub A (List.mem_cons_of_mem P hA)
    have hUG : U ⊆ G := fun x hx ↦
      let ⟨A, hA, hxA⟩ := mem_foldr_union.mp hx; hsubL A hA hxA
    have hPU : Disjoint P U := disjoint_foldr_union_right.mpr hdisj.1
    have hGP := shuffleSign_sdiff_split hUG hPU
    have hGU := shuffleSign_sdiff_split (hsub P List.mem_cons_self) hPU.symm
    rw [Finset.union_comm U P] at hGU
    simp only [List.foldr_cons, List.map_cons, List.prod_cons, listShuffleSign_cons,
      listShuffleSign_reverse_cons hdisj.2, ← shuffleSign_foldr_union_right P hdisj.2]
    calc shuffleSign (G \ (P ∪ U)) (P ∪ U)
        = shuffleSign (G \ (P ∪ U)) P * (shuffleSign P U * shuffleSign P U) *
            (shuffleSign U P * shuffleSign U P) * shuffleSign (G \ (P ∪ U)) U := by
          rw [shuffleSign_union_right _ hPU, shuffleSign_mul_self, shuffleSign_mul_self]; ring
      _ = shuffleSign (G \ P) P * shuffleSign (G \ U) U *
            (shuffleSign P U * shuffleSign U P) := by rw [hGP, hGU]; ring
      _ = _ := by rw [ih hsubL hdisj.2]; ring

/-- Permutation invariance of $\sigma(\mathcal{R})$ for lists of matched disjoint pairs. -/
theorem listPairShuffleSign_perm {L₁ L₂ : List (Finset ι × Finset ι)}
    (hperm : L₁.Perm L₂) (hcard : ∀ p ∈ L₁, p.1.card = p.2.card)
    (hdisj₁ : (L₁.map Prod.fst).Pairwise Disjoint)
    (hdisj₂ : (L₁.map Prod.snd).Pairwise Disjoint) :
    listShuffleSign (L₁.map Prod.fst).reverse * listShuffleSign (L₁.map Prod.snd) =
      listShuffleSign (L₂.map Prod.fst).reverse * listShuffleSign (L₂.map Prod.snd) := by
  induction hperm with
  | nil => rfl
  | @cons x l₁ l₂ h ih =>
    have hrev := ((List.reverse_perm _).trans (h.map Prod.fst)).trans (List.reverse_perm _).symm
    have hIH := ih (fun p hp ↦ hcard p (List.mem_cons_of_mem x hp))
      (List.pairwise_cons.mp hdisj₁).2 (List.pairwise_cons.mp hdisj₂).2
    simp only [List.map_cons, List.reverse_cons, listShuffleSign_append_singleton,
      listShuffleSign_cons, (hrev.map (fun b ↦ shuffleSign b x.1)).prod_eq,
      ((h.map Prod.snd).map (shuffleSign x.2)).prod_eq]
    rw [mul_comm _ (listShuffleSign (l₁.map Prod.snd)), mul_mul_mul_comm, hIH]; ring
  | @swap x y l =>
    have hxy₁ := ((List.pairwise_cons.mp hdisj₁).1 _
      (List.mem_map_of_mem List.mem_cons_self)).symm
    have hyx₂ := (List.pairwise_cons.mp hdisj₂).1 _ (List.mem_map_of_mem List.mem_cons_self)
    have hsign : (-1 : ℤ) ^ (x.1.card * y.1.card) * (-1 : ℤ) ^ (y.2.card * x.2.card) = 1 := by
      rw [← hcard x (by simp), ← hcard y (by simp), Nat.mul_comm y.1.card x.1.card, ← pow_add,
        ← two_mul, pow_mul, neg_one_sq, one_pow]
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append]
    rw [listShuffleSign_swap_adj _ [] hxy₁, listShuffleSign_swap_head hyx₂,
      mul_mul_mul_comm, hsign, one_mul]
  | @trans l₁ l₂ l₃ h₁₂ h₂₃ ih₁₂ ih₂₃ =>
    exact (ih₁₂ hcard hdisj₁ hdisj₂).trans (ih₂₃ (fun p hp ↦ hcard p (h₁₂.mem_iff.mpr hp))
      (((h₁₂.map Prod.fst).pairwise_iff (fun h ↦ h.symm)).mp hdisj₁)
      (((h₁₂.map Prod.snd).pairwise_iff (fun h ↦ h.symm)).mp hdisj₂))

/-- Swapping which coordinate is reversed leaves the paired shuffle sign unchanged when
$|P'| = |Q'|$ (Appendix I, Eqs. (90)–(91), lines 966–974). -/
theorem listPairShuffleSign_reverse_swap {L : List (Finset ι × Finset ι)}
    (hcard : ∀ p ∈ L, p.1.card = p.2.card)
    (hdisj₁ : (L.map Prod.fst).Pairwise Disjoint)
    (hdisj₂ : (L.map Prod.snd).Pairwise Disjoint) :
    listShuffleSign (L.map Prod.snd).reverse * listShuffleSign (L.map Prod.fst) =
      listShuffleSign (L.map Prod.fst).reverse * listShuffleSign (L.map Prod.snd) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have hcardL : ∀ q ∈ L, q.1.card = q.2.card := fun q hq ↦ hcard q (List.mem_cons_of_mem p hq)
    simp only [List.map_cons, List.pairwise_cons] at hdisj₁ hdisj₂
    let U₁ : Finset ι := (L.map Prod.fst).foldr (· ∪ ·) (∅ : Finset ι)
    let U₂ : Finset ι := (L.map Prod.snd).foldr (· ∪ ·) (∅ : Finset ι)
    have hUcard : U₁.card = U₂.card := by
      dsimp [U₁, U₂]
      rw [card_foldr_union_of_pairwise hdisj₁.2, card_foldr_union_of_pairwise hdisj₂.2,
        List.map_map, List.map_map]; exact congrArg List.sum (List.map_congr_left hcardL)
    have hsign : (-1 : ℤ) ^ (U₂.card * p.2.card) * (-1 : ℤ) ^ (p.1.card * U₁.card) = 1 := by
      rw [← hcard p (by simp), ← hUcard, Nat.mul_comm U₁.card p.1.card, ← pow_add, ← two_mul,
        pow_mul, neg_one_sq, one_pow]
    simp only [List.map_cons, listShuffleSign_reverse_cons hdisj₂.2,
      listShuffleSign_reverse_cons hdisj₁.2, listShuffleSign_cons,
      ← shuffleSign_foldr_union_right p.1 hdisj₁.2, ← shuffleSign_foldr_union_right p.2 hdisj₂.2]
    calc _ = (shuffleSign U₂ p.2 * shuffleSign p.1 U₁) *
          (listShuffleSign (L.map Prod.snd).reverse * listShuffleSign (L.map Prod.fst)) := by ring
      _ = ((-1 : ℤ) ^ (U₂.card * p.2.card) * (-1 : ℤ) ^ (p.1.card * U₁.card)) *
            (shuffleSign U₁ p.1 * shuffleSign p.2 U₂ *
              (listShuffleSign (L.map Prod.fst).reverse * listShuffleSign (L.map Prod.snd))) := by
          rw [shuffleSign_comm (disjoint_foldr_union_right.mpr hdisj₁.1),
            shuffleSign_comm (disjoint_foldr_union_right.mpr hdisj₂.1).symm,
            ih hcardL hdisj₁.2 hdisj₂.2]; ring
      _ = _ := by rw [hsign, one_mul]; ring

/-- Canonical partition sign $\sigma(\mathcal{R}) = \sigma(P'_{|\mathcal{R}|}, \dots, P'_1)
\sigma(Q'_1, \dots, Q'_{|\mathcal{R}|})$ on `Finset (Finset ι × Finset ι)`. -/
noncomputable def partitionSign (R : Finset (Finset ι × Finset ι)) : ℤ :=
  listShuffleSign (R.toList.map Prod.fst).reverse * listShuffleSign (R.toList.map Prod.snd)

theorem partitionSign_def (R : Finset (Finset ι × Finset ι)) :
    partitionSign R = listShuffleSign (R.toList.map Prod.fst).reverse *
      listShuffleSign (R.toList.map Prod.snd) := by rfl

private lemma pairwise_disjoint_map {R : Finset (Finset ι × Finset ι)}
    {L : List (Finset ι × Finset ι)} (hnodup : L.Nodup) (hset : L.toFinset = R)
    (f : Finset ι × Finset ι → Finset ι)
    (hdisj : (R : Set (Finset ι × Finset ι)).PairwiseDisjoint f) :
    (L.map f).Pairwise Disjoint :=
  List.pairwise_map.mpr <| (List.pairwise_iff_coe_toFinset_pairwise
    (r := fun p q ↦ Disjoint (f p) (f q)) hnodup).mp (hset ▸ hdisj)

theorem partitionSign_eq_of_nodup {R : Finset (Finset ι × Finset ι)}
    {L : List (Finset ι × Finset ι)} (hnodup : L.Nodup) (hset : L.toFinset = R)
    (hcard : ∀ p ∈ L, p.1.card = p.2.card) (hdisj₁ : (L.map Prod.fst).Pairwise Disjoint)
    (hdisj₂ : (L.map Prod.snd).Pairwise Disjoint) :
    partitionSign R =
      listShuffleSign (L.map Prod.fst).reverse * listShuffleSign (L.map Prod.snd) :=
  (listPairShuffleSign_perm ((List.perm_ext_iff_of_nodup hnodup R.nodup_toList).mpr fun p ↦ by
    rw [← List.mem_toFinset, hset, Finset.mem_toList]) hcard hdisj₁ hdisj₂).symm

theorem partitionSign_eq {R : Finset (Finset ι × Finset ι)}
    {L : List (Finset ι × Finset ι)} (hnodup : L.Nodup) (hset : L.toFinset = R)
    (hcard : ∀ p ∈ R, p.1.card = p.2.card)
    (hdisj₁ : (R : Set (Finset ι × Finset ι)).PairwiseDisjoint Prod.fst)
    (hdisj₂ : (R : Set (Finset ι × Finset ι)).PairwiseDisjoint Prod.snd) :
    partitionSign R =
      listShuffleSign (L.map Prod.fst).reverse * listShuffleSign (L.map Prod.snd) :=
  partitionSign_eq_of_nodup hnodup hset (fun p hp ↦ hcard p (hset ▸ List.mem_toFinset.mpr hp))
    (pairwise_disjoint_map hnodup hset Prod.fst hdisj₁)
    (pairwise_disjoint_map hnodup hset Prod.snd hdisj₂)

@[simp] theorem partitionSign_empty :
    partitionSign (∅ : Finset (Finset ι × Finset ι)) = 1 := by simp [partitionSign]
@[simp] theorem partitionSign_singleton (p : Finset ι × Finset ι) :
    partitionSign ({p} : Finset (Finset ι × Finset ι)) = 1 := by
  have htoList : ({p} : Finset (Finset ι × Finset ι)).toList = [p] := List.Perm.eq_singleton <|
    (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_singleton p)).mpr (by simp)
  simp [partitionSign, htoList]
@[simp] theorem partitionSign_mul_self (R : Finset (Finset ι × Finset ι)) :
    partitionSign R * partitionSign R = 1 := by
  rw [partitionSign_def, mul_mul_mul_comm, listShuffleSign_mul_self, listShuffleSign_mul_self,
    mul_one]
@[simp] theorem partitionSign_cast_mul_self {S : Type*} [Ring S]
    (R : Finset (Finset ι × Finset ι)) :
    (partitionSign R : S) * (partitionSign R : S) = 1 := by
  rw [← Int.cast_mul, partitionSign_mul_self, Int.cast_one]
@[simp] theorem partitionSign_ne_zero (R : Finset (Finset ι × Finset ι)) :
    partitionSign R ≠ 0 := by
  intro h; have hs := partitionSign_mul_self R; rw [h, zero_mul] at hs; exact zero_ne_one hs

/-- Multiplicativity of `partitionSign` under disjoint union of two partition pieces
(Appendix H, line 877). -/
theorem partitionSign_union {R₁ R₂ : Finset (Finset ι × Finset ι)} (hR : Disjoint R₁ R₂)
    (hcard : ∀ p ∈ R₁ ∪ R₂, p.1.card = p.2.card)
    (hdisj₁ : ((R₁ ∪ R₂ : Finset _) : Set (Finset ι × Finset ι)).PairwiseDisjoint Prod.fst)
    (hdisj₂ : ((R₁ ∪ R₂ : Finset _) : Set (Finset ι × Finset ι)).PairwiseDisjoint Prod.snd) :
    partitionSign (R₁ ∪ R₂) =
      partitionSign R₁ * partitionSign R₂ *
        shuffleSign (R₂.biUnion Prod.fst) (R₁.biUnion Prod.fst) *
        shuffleSign (R₁.biUnion Prod.snd) (R₂.biUnion Prod.snd) := by
  have hnodup : (R₁.toList ++ R₂.toList).Nodup :=
    List.nodup_append.mpr ⟨R₁.nodup_toList, R₂.nodup_toList, fun p hp₁ q hp₂ hpq ↦
      Finset.disjoint_left.mp hR (Finset.mem_toList.mp hp₁) (hpq ▸ Finset.mem_toList.mp hp₂)⟩
  rw [partitionSign_eq hnodup (by ext p; simp) hcard hdisj₁ hdisj₂]
  have subPair {R : Finset (Finset ι × Finset ι)} (hsub : R ⊆ R₁ ∪ R₂)
      {f : Finset ι × Finset ι → Finset ι}
      (hf : ((R₁ ∪ R₂ : Finset _) : Set _).PairwiseDisjoint f) :
      (R.toList.map f).Pairwise Disjoint :=
    pairwise_disjoint_map R.nodup_toList (Finset.toList_toFinset R) f
      (hf.subset (Finset.coe_subset.mpr hsub))
  have hd₁rev := ((R₁.toList.map Prod.fst).reverse_perm.pairwise_iff (fun h ↦ h.symm)).mpr
    (subPair Finset.subset_union_left hdisj₁)
  have hd₂rev := ((R₂.toList.map Prod.fst).reverse_perm.pairwise_iff (fun h ↦ h.symm)).mpr
    (subPair Finset.subset_union_right hdisj₁)
  simp only [List.map_append, List.reverse_append, listShuffleSign_append_eq hd₂rev hd₁rev,
    listShuffleSign_append_eq (subPair Finset.subset_union_left hdisj₂)
      (subPair Finset.subset_union_right hdisj₂),
    foldr_union_reverse, foldr_union_eq_biUnion, Finset.toList_toFinset, partitionSign_def]; ring

theorem partitionSign_eq_reverse_swap {R : Finset (Finset ι × Finset ι)}
    {L : List (Finset ι × Finset ι)} (hnodup : L.Nodup) (hset : L.toFinset = R)
    (hcard : ∀ p ∈ R, p.1.card = p.2.card)
    (hdisj₁ : (R : Set (Finset ι × Finset ι)).PairwiseDisjoint Prod.fst)
    (hdisj₂ : (R : Set (Finset ι × Finset ι)).PairwiseDisjoint Prod.snd) :
    partitionSign R =
      listShuffleSign (L.map Prod.snd).reverse * listShuffleSign (L.map Prod.fst) :=
  (partitionSign_eq hnodup hset hcard hdisj₁ hdisj₂).trans
    (listPairShuffleSign_reverse_swap (fun p hp ↦ hcard p (hset ▸ List.mem_toFinset.mpr hp))
      (pairwise_disjoint_map hnodup hset Prod.fst hdisj₁)
      (pairwise_disjoint_map hnodup hset Prod.snd hdisj₂)).symm

end OrderedSequences

end Papers.arxiv_2309_07956
