module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Beanland, Hung Viet Chu, "On
   Schreier-type Sets, Partitions, and Compositions", arXiv:2311.01926,
   https://arxiv.org/abs/2311.01926v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Definitions for Sparse Schreier-Type Sets, Partitions, and Compositions

Core definitions and basic API lemmas for Kevin Beanland and Hùng Việt Chu,
*On Schreier-type Sets, Partitions, and Compositions* (`arXiv:2311.01926`):

1. **Consecutive differences, prefix sums, and sparsity** (`consecutiveDiffs`, `prefixSums`,
   `diffMultiset`, `IsSparse`, `IsStronglySparse`): non-decreasing and strictly increasing
   consecutive differences of a finite set of natural numbers sorted in increasing order, plus
   exact reconstruction from minimum and consecutive differences.
2. **$\ell$-strong Schreier sets** (`IsStrongSchreier`): finite sets $A \subset \mathbb{N}$
   satisfying $\min A \ge \ell(|A| - 1) + 1$ when non-empty, together with level monotonicity,
   hereditary closure, and equivalence with `Finset.IsSchreier` at $\ell = 1$.
3. **Schreier-type families, restricted partitions, and compositions**
   (`schreierSparseMaxMinFinset`, `schreierSparseMaxFinset`, `strongSchreierSparseFinset`,
   `strongSchreierStronglySparseFinset`, `partitionsPartsGe`, `distinctPartitionsPartsGe`,
   `partitionsAvoidIcc`, `partitionsAvoidIccAndLargeEven`, `strongSchreierFinset`,
   `strongSchreierCardFinset`, `compositionsPartsGeCard`, `compositionsPartsGe`, and the
   boundary auxiliary families `auxSparseBoundaryFinset`, `auxStronglySparseBoundaryFinset`).
-/

@[expose] public section

namespace Finset

/-- A finite set of natural numbers `A` is *Schreier* if `A` is empty or
`A.card ≤ A.min' hA`. -/
def IsSchreier (A : Finset ℕ) : Prop :=
  ∀ hA : A.Nonempty, A.card ≤ A.min' hA

/-- Computable decidability of `Finset.IsSchreier`. -/
instance instDecidablePredIsSchreier : DecidablePred IsSchreier :=
  fun A ↦
    if hA : A.Nonempty then
      decidable_of_iff (A.card ≤ A.min' hA) ⟨fun h _ ↦ h, fun h ↦ h hA⟩
    else
      isTrue fun h ↦ False.elim (hA h)

/-- A non-empty finset is Schreier iff its cardinality is at most its minimum element. -/
theorem isSchreier_iff_card_le_min' {A : Finset ℕ} (hA : A.Nonempty) :
    A.IsSchreier ↔ A.card ≤ A.min' hA :=
  ⟨fun h ↦ h hA, fun h _ ↦ h⟩

/-- A non-empty Schreier finset satisfies `A.card ≤ A.min' hA`. -/
theorem IsSchreier.card_le_min' {A : Finset ℕ} (h : A.IsSchreier)
    (hA : A.Nonempty := by assumption) : A.card ≤ A.min' hA :=
  h hA

/-- Every element of a Schreier finset is at least `1`. -/
theorem IsSchreier.one_le_of_mem {A : Finset ℕ} (h : A.IsSchreier) {x : ℕ} (hx : x ∈ A) :
    1 ≤ x := by
  have hne : A.Nonempty := ⟨x, hx⟩
  have h1 : 1 ≤ A.card := hne.card_pos
  have h2 : A.card ≤ A.min' hne := h hne
  have h3 : A.min' hne ≤ x := Finset.min'_le A x hx
  omega

/-- A singleton `{a}` is Schreier iff `1 ≤ a`. -/
theorem isSchreier_singleton_iff {a : ℕ} : ({a} : Finset ℕ).IsSchreier ↔ 1 ≤ a := by
  rw [isSchreier_iff_card_le_min' (Finset.singleton_nonempty a)]
  simp

end Finset

namespace Papers.arxiv_2311_01926

/-! ### 1. Consecutive differences, prefix sums, and (strongly) sparse sets -/

/-- Consecutive differences `[a₂ - a₁, a₃ - a₂, ..., aₖ - aₖ₋₁]` of a list of natural numbers. -/
def consecutiveDiffs : List ℕ → List ℕ
  | [] => []
  | [_] => []
  | a :: b :: rest => (b - a) :: consecutiveDiffs (b :: rest)

@[simp]
theorem consecutiveDiffs_nil : consecutiveDiffs [] = [] := rfl

@[simp]
theorem consecutiveDiffs_singleton (a : ℕ) : consecutiveDiffs [a] = [] := rfl

@[simp]
theorem consecutiveDiffs_cons_cons (a b : ℕ) (rest : List ℕ) :
    consecutiveDiffs (a :: b :: rest) = (b - a) :: consecutiveDiffs (b :: rest) := rfl

/-- Length of `consecutiveDiffs l` is `l.length - 1`. -/
@[simp]
theorem length_consecutiveDiffs (l : List ℕ) :
    (consecutiveDiffs l).length = l.length - 1 := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      simp only [consecutiveDiffs_cons_cons, List.length_cons, Nat.add_sub_cancel] at ih ⊢
      exact congrArg (· + 1) ih

/-- Indexing into `consecutiveDiffs l`. -/
theorem getElem_consecutiveDiffs {l : List ℕ} {i : ℕ} (hi : i < (consecutiveDiffs l).length) :
    (consecutiveDiffs l)[i] =
      l[i + 1]'(by rw [length_consecutiveDiffs] at hi; omega) -
      l[i]'(by rw [length_consecutiveDiffs] at hi; omega) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    cases rest with
    | nil => simp at hi
    | cons b tail =>
      cases i with
      | zero => rfl
      | succ j =>
        simp only [consecutiveDiffs_cons_cons, List.getElem_cons_succ]
        exact ih (by simpa using hi)

/-- In a strictly increasing list, every consecutive difference is at least `1`. -/
theorem consecutiveDiffs_pos_of_pairwise_lt {l : List ℕ} (hl : l.Pairwise (· < ·)) :
    ∀ d ∈ consecutiveDiffs l, 1 ≤ d := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b tail =>
      rw [List.pairwise_cons] at hl
      simp only [consecutiveDiffs_cons_cons, List.mem_cons]
      rintro d (rfl | hd)
      · have hab : a < b := hl.1 b List.mem_cons_self
        omega
      · exact ih hl.2 d hd

/-- Telescoping sum of `consecutiveDiffs l` for a non-decreasing non-empty list `l`. -/
theorem sum_consecutiveDiffs_of_pairwise_le {l : List ℕ} (hl : l.Pairwise (· ≤ ·))
    (hne : l ≠ []) : (consecutiveDiffs l).sum + l.head hne = l.getLast hne := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b tail =>
      rw [List.pairwise_cons] at hl
      have hab : a ≤ b := hl.1 b List.mem_cons_self
      have hih := ih hl.2 (List.cons_ne_nil b tail)
      simp only [consecutiveDiffs_cons_cons, List.sum_cons, List.head_cons,
        List.getLast_cons_cons] at hih ⊢
      omega

/-- Reconstruct a sorted list from its initial element `a₀` and consecutive differences `ds`. -/
def prefixSums (a₀ : ℕ) : List ℕ → List ℕ
  | [] => [a₀]
  | d :: ds => a₀ :: prefixSums (a₀ + d) ds

@[simp]
theorem prefixSums_nil (a₀ : ℕ) : prefixSums a₀ [] = [a₀] := rfl

@[simp]
theorem prefixSums_cons (a₀ d : ℕ) (ds : List ℕ) :
    prefixSums a₀ (d :: ds) = a₀ :: prefixSums (a₀ + d) ds := rfl

@[simp]
theorem length_prefixSums (a₀ : ℕ) (ds : List ℕ) :
    (prefixSums a₀ ds).length = ds.length + 1 := by
  induction ds generalizing a₀ with
  | nil => rfl
  | cons d ds ih => simp [ih]

theorem prefixSums_ne_nil (a₀ : ℕ) (ds : List ℕ) : prefixSums a₀ ds ≠ [] := by
  cases ds <;> simp

@[simp]
theorem head_prefixSums (a₀ : ℕ) (ds : List ℕ) :
    (prefixSums a₀ ds).head (prefixSums_ne_nil a₀ ds) = a₀ := by
  cases ds <;> rfl

@[simp]
theorem getLast_prefixSums (a₀ : ℕ) (ds : List ℕ) :
    (prefixSums a₀ ds).getLast (prefixSums_ne_nil a₀ ds) = a₀ + ds.sum := by
  induction ds generalizing a₀ with
  | nil => simp
  | cons d ds ih =>
    simp only [prefixSums_cons, List.getLast_cons (prefixSums_ne_nil (a₀ + d) ds),
      ih, List.sum_cons, Nat.add_assoc]

@[simp]
theorem consecutiveDiffs_prefixSums (a₀ : ℕ) (ds : List ℕ) :
    consecutiveDiffs (prefixSums a₀ ds) = ds := by
  induction ds generalizing a₀ with
  | nil => rfl
  | cons d ds ih =>
    cases ds with
    | nil => simp
    | cons d₂ ds₂ =>
      simp only [prefixSums_cons, consecutiveDiffs_cons_cons, Nat.add_sub_cancel_left]
      exact congrArg (d :: ·) (ih (a₀ + d))

theorem prefixSums_consecutiveDiffs {l : List ℕ} (hl : l ≠ []) (hle : l.Pairwise (· ≤ ·)) :
    prefixSums (l.head hl) (consecutiveDiffs l) = l := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      rw [List.pairwise_cons] at hle
      have hab : a ≤ b := hle.1 b List.mem_cons_self
      simp only [List.head_cons, consecutiveDiffs_cons_cons, prefixSums_cons,
        Nat.add_sub_of_le hab]
      exact congrArg (a :: ·) (ih (List.cons_ne_nil b tail) hle.2)

theorem le_of_mem_prefixSums {a₀ : ℕ} {ds : List ℕ} {x : ℕ} (hx : x ∈ prefixSums a₀ ds) :
    a₀ ≤ x := by
  induction ds generalizing a₀ with
  | nil =>
    simp only [prefixSums_nil, List.mem_singleton] at hx
    omega
  | cons d ds ih =>
    simp only [prefixSums_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_rfl
    · exact (Nat.le_add_right a₀ d).trans (ih hx)

theorem pairwise_lt_prefixSums (a₀ : ℕ) {ds : List ℕ} (hpos : ∀ d ∈ ds, 1 ≤ d) :
    (prefixSums a₀ ds).Pairwise (· < ·) := by
  induction ds generalizing a₀ with
  | nil => exact List.pairwise_singleton _ _
  | cons d ds ih =>
    rw [prefixSums_cons, List.pairwise_cons]
    have hd : 1 ≤ d := hpos d List.mem_cons_self
    have hrec := ih (a₀ + d) fun x hx ↦ hpos x (List.mem_cons_of_mem d hx)
    refine ⟨fun x hx ↦ ?_, hrec⟩
    have hx' := le_of_mem_prefixSums hx
    omega

theorem sort_toFinset_prefixSums (a₀ : ℕ) {ds : List ℕ} (hpos : ∀ d ∈ ds, 1 ≤ d) :
    (prefixSums a₀ ds).toFinset.sort (· ≤ ·) = prefixSums a₀ ds := by
  have hlt := pairwise_lt_prefixSums a₀ hpos
  have hnodup : (prefixSums a₀ ds).Nodup := hlt.imp fun h ↦ h.ne
  have hle : (prefixSums a₀ ds).Pairwise (· ≤ ·) := hlt.imp fun h ↦ h.le
  have hperm : ((prefixSums a₀ ds).toFinset.sort (· ≤ ·)).Perm (prefixSums a₀ ds) := by
    rw [← Multiset.coe_eq_coe, Finset.sort_eq, List.toFinset_val, hnodup.dedup]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ Nat.le_antisymm h₁ h₂)
    (Finset.pairwise_sort _ _) hle

/-- Multiset $\mathcal{D}(F)$ of consecutive differences of a finite set $F \subset \mathbb{N}$
sorted in increasing order. -/
def diffMultiset (F : Finset ℕ) : Multiset ℕ :=
  ↑(consecutiveDiffs (F.sort (· ≤ ·)))

/-- Definitional unfolding of `diffMultiset`. -/
theorem diffMultiset_def (F : Finset ℕ) :
    diffMultiset F = ↑(consecutiveDiffs (F.sort (· ≤ ·))) := rfl

/-- A finite set $A \subset \mathbb{N}$ is *sparse* if either $|A| \le 2$ or the consecutive
differences of $A$ in increasing order are non-decreasing. -/
def IsSparse (A : Finset ℕ) : Prop :=
  (consecutiveDiffs (A.sort (· ≤ ·))).Pairwise (· ≤ ·)

/-- Computable decidability of `IsSparse`. -/
instance instDecidablePredIsSparse : DecidablePred IsSparse := fun A ↦
  inferInstanceAs (Decidable ((consecutiveDiffs (A.sort (· ≤ ·))).Pairwise (· ≤ ·)))

/-- Definitional unfolding of `IsSparse`. -/
theorem isSparse_def {A : Finset ℕ} :
    IsSparse A ↔ (consecutiveDiffs (A.sort (· ≤ ·))).Pairwise (· ≤ ·) := Iff.rfl

/-- Any finite set of cardinality at most `2` is sparse. -/
theorem isSparse_of_card_le_two {A : Finset ℕ} (hA : A.card ≤ 2) : IsSparse A := by
  rw [isSparse_def]
  have hlen : (consecutiveDiffs (A.sort (· ≤ ·))).length ≤ 1 := by
    rw [length_consecutiveDiffs, Finset.length_sort]; omega
  cases hd : consecutiveDiffs (A.sort (· ≤ ·)) with
  | nil => exact List.Pairwise.nil
  | cons x xs =>
    rw [hd, List.length_cons] at hlen
    have hxs : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst hxs
    exact List.pairwise_singleton _ _

/-- Index characterization of `IsSparse`: `a_{i+1} - a_i ≤ a_{i+2} - a_{i+1}` for all
`i + 2 < A.card` in the sorted list `a = A.sort (· ≤ ·)`. -/
theorem isSparse_iff_getElem {A : Finset ℕ} :
    IsSparse A ↔ ∀ (i : ℕ) (hi : i + 2 < (A.sort (· ≤ ·)).length),
      (A.sort (· ≤ ·))[i + 1] - (A.sort (· ≤ ·))[i] ≤
        (A.sort (· ≤ ·))[i + 2] - (A.sort (· ≤ ·))[i + 1] := by
  rw [isSparse_def, List.pairwise_iff_getElem]
  constructor
  · intro h i hi
    have hi1 : i < (consecutiveDiffs (A.sort (· ≤ ·))).length := by
      rw [length_consecutiveDiffs]; omega
    have hi2 : i + 1 < (consecutiveDiffs (A.sort (· ≤ ·))).length := by
      rw [length_consecutiveDiffs]; omega
    have hle := h i (i + 1) hi1 hi2 (Nat.lt_succ_self i)
    rwa [getElem_consecutiveDiffs hi1, getElem_consecutiveDiffs hi2] at hle
  · intro h i j hi hj hij
    rw [getElem_consecutiveDiffs hi, getElem_consecutiveDiffs hj]
    obtain ⟨d, rfl⟩ : ∃ d, j = i + d + 1 := ⟨j - i - 1, by omega⟩
    induction d with
    | zero =>
      exact h i (by rw [length_consecutiveDiffs] at hj; omega)
    | succ d ih =>
      have hj' : i + d + 1 < (consecutiveDiffs (A.sort (· ≤ ·))).length := by omega
      exact (ih hj' (by omega)).trans (h (i + d + 1) (by rw [length_consecutiveDiffs] at hj; omega))

/-- A finite set $A \subset \mathbb{N}$ is *strongly sparse* if either $|A| \le 2$ or the
consecutive differences of $A$ in increasing order are strictly increasing. -/
def IsStronglySparse (A : Finset ℕ) : Prop :=
  (consecutiveDiffs (A.sort (· ≤ ·))).Pairwise (· < ·)

/-- Computable decidability of `IsStronglySparse`. -/
instance instDecidablePredIsStronglySparse : DecidablePred IsStronglySparse := fun A ↦
  inferInstanceAs (Decidable ((consecutiveDiffs (A.sort (· ≤ ·))).Pairwise (· < ·)))

/-- Definitional unfolding of `IsStronglySparse`. -/
theorem isStronglySparse_def {A : Finset ℕ} :
    IsStronglySparse A ↔ (consecutiveDiffs (A.sort (· ≤ ·))).Pairwise (· < ·) := Iff.rfl

/-- Every strongly sparse set is sparse. -/
theorem IsStronglySparse.isSparse {A : Finset ℕ} (hA : IsStronglySparse A) : IsSparse A :=
  hA.imp fun h ↦ h.le

/-- Any finite set of cardinality at most `2` is strongly sparse. -/
theorem isStronglySparse_of_card_le_two {A : Finset ℕ} (hA : A.card ≤ 2) : IsStronglySparse A := by
  rw [isStronglySparse_def]
  have hlen : (consecutiveDiffs (A.sort (· ≤ ·))).length ≤ 1 := by
    rw [length_consecutiveDiffs, Finset.length_sort]; omega
  cases hd : consecutiveDiffs (A.sort (· ≤ ·)) with
  | nil => exact List.Pairwise.nil
  | cons x xs =>
    rw [hd, List.length_cons] at hlen
    have hxs : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst hxs
    exact List.pairwise_singleton _ _

/-- Index characterization of `IsStronglySparse`: `a_{i+1} - a_i < a_{i+2} - a_{i+1}` for all
`i + 2 < A.card` in the sorted list `a = A.sort (· ≤ ·)`. -/
theorem isStronglySparse_iff_getElem {A : Finset ℕ} :
    IsStronglySparse A ↔ ∀ (i : ℕ) (hi : i + 2 < (A.sort (· ≤ ·)).length),
      (A.sort (· ≤ ·))[i + 1] - (A.sort (· ≤ ·))[i] <
        (A.sort (· ≤ ·))[i + 2] - (A.sort (· ≤ ·))[i + 1] := by
  rw [isStronglySparse_def, List.pairwise_iff_getElem]
  constructor
  · intro h i hi
    have hi1 : i < (consecutiveDiffs (A.sort (· ≤ ·))).length := by
      rw [length_consecutiveDiffs]; omega
    have hi2 : i + 1 < (consecutiveDiffs (A.sort (· ≤ ·))).length := by
      rw [length_consecutiveDiffs]; omega
    have hlt := h i (i + 1) hi1 hi2 (Nat.lt_succ_self i)
    rwa [getElem_consecutiveDiffs hi1, getElem_consecutiveDiffs hi2] at hlt
  · intro h i j hi hj hij
    rw [getElem_consecutiveDiffs hi, getElem_consecutiveDiffs hj]
    obtain ⟨d, rfl⟩ : ∃ d, j = i + d + 1 := ⟨j - i - 1, by omega⟩
    induction d with
    | zero =>
      exact h i (by rw [length_consecutiveDiffs] at hj; omega)
    | succ d ih =>
      have hj' : i + d + 1 < (consecutiveDiffs (A.sort (· ≤ ·))).length := by omega
      exact (ih hj' (by omega)).trans (h (i + d + 1) (by rw [length_consecutiveDiffs] at hj; omega))

/-! ### 2. $\ell$-strong Schreier sets -/

/-- A finite set $A \subset \mathbb{N}$ is *$\ell$-strong Schreier* if either $A = \emptyset$ or
$\min A \ge \ell(|A| - 1) + 1$ (i.e., $\min A \ge \ell|A| - \ell + 1$ for $A \neq \emptyset$).
-/
def IsStrongSchreier (ℓ : ℕ) (A : Finset ℕ) : Prop :=
  ∀ hA : A.Nonempty, ℓ * (A.card - 1) + 1 ≤ A.min' hA

/-- Computable decidability of `IsStrongSchreier`. -/
instance instDecidablePredIsStrongSchreier (ℓ : ℕ) : DecidablePred (IsStrongSchreier ℓ) :=
  fun A ↦
    if hA : A.Nonempty then
      decidable_of_iff (ℓ * (A.card - 1) + 1 ≤ A.min' hA)
        ⟨fun h _ ↦ h, fun h ↦ h hA⟩
    else
      isTrue fun h ↦ False.elim (hA h)

/-- Definitional unfolding of `IsStrongSchreier`. -/
theorem isStrongSchreier_def {ℓ : ℕ} {A : Finset ℕ} :
    IsStrongSchreier ℓ A ↔ ∀ hA : A.Nonempty, ℓ * (A.card - 1) + 1 ≤ A.min' hA := Iff.rfl

/-- Arithmetic equivalence between `ℓ * (c - 1) + 1` and `ℓ * c - ℓ + 1` when `1 ≤ c`. -/
theorem mul_sub_one_add_one_eq {ℓ c : ℕ} (hc : 1 ≤ c) :
    ℓ * (c - 1) + 1 = ℓ * c - ℓ + 1 := by
  cases c with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel, Nat.mul_succ]

/-- The empty finset is $\ell$-strong Schreier for every $\ell$. -/
@[simp]
theorem isStrongSchreier_empty (ℓ : ℕ) : IsStrongSchreier ℓ ∅ :=
  fun h ↦ False.elim (Finset.not_nonempty_empty h)

/-- Any finite set of positive integers (`∀ a ∈ A, 1 ≤ a`) is $0$-strong Schreier. -/
theorem isStrongSchreier_zero_of_one_le {A : Finset ℕ} (hpos : ∀ a ∈ A, 1 ≤ a) :
    IsStrongSchreier 0 A := fun hA ↦ by
  simpa using hpos (A.min' hA) (Finset.min'_mem A hA)

/-- Monotonicity in the parameter $\ell$: if $k \le \ell$, every $\ell$-strong Schreier set is
$k$-strong Schreier. -/
theorem IsStrongSchreier.anti_level {k ℓ : ℕ} {A : Finset ℕ}
    (hA : IsStrongSchreier ℓ A) (hkl : k ≤ ℓ) : IsStrongSchreier k A := fun hne ↦
  (Nat.add_le_add_right (Nat.mul_le_mul_right _ hkl) 1).trans (hA hne)

/-- For a non-empty set $A$, `IsStrongSchreier 1 A` coincides with `A.IsSchreier`. -/
theorem isStrongSchreier_one_iff_isSchreier {A : Finset ℕ} (hne : A.Nonempty) :
    IsStrongSchreier 1 A ↔ A.IsSchreier := by
  rw [isStrongSchreier_def, Finset.isSchreier_iff_card_le_min' hne]
  have hc : 1 ≤ A.card := hne.card_pos
  constructor
  · intro h
    have h1 := h hne
    omega
  · intro h _
    omega

/-- A singleton `{a}` is $\ell$-strong Schreier for every $\ell$ if and only if `1 ≤ a`. -/
@[simp]
theorem isStrongSchreier_singleton_iff {ℓ a : ℕ} :
    IsStrongSchreier ℓ {a} ↔ 1 ≤ a := by
  rw [isStrongSchreier_def]
  exact ⟨fun h ↦ by simpa using h (Finset.singleton_nonempty a),
    fun ha _ ↦ by simpa using ha⟩

/-- Every element of a non-empty $\ell$-strong Schreier set is at least `1`. -/
theorem IsStrongSchreier.one_le_of_mem {ℓ : ℕ} {A : Finset ℕ}
    (hA : IsStrongSchreier ℓ A) {x : ℕ} (hx : x ∈ A) : 1 ≤ x := by
  have hne : A.Nonempty := ⟨x, hx⟩
  have h1 := hA hne
  have h2 := Finset.min'_le A x hx
  omega

/-- Hereditary property: every subset of an $\ell$-strong Schreier set is $\ell$-strong Schreier. -/
theorem IsStrongSchreier.subset {ℓ : ℕ} {E F : Finset ℕ}
    (hF : IsStrongSchreier ℓ F) (hEF : E ⊆ F) : IsStrongSchreier ℓ E := fun hE ↦ by
  have hneF : F.Nonempty := hE.mono hEF
  have hcard : E.card - 1 ≤ F.card - 1 := Nat.sub_le_sub_right (Finset.card_le_card hEF) 1
  have hmin : F.min' hneF ≤ E.min' hE := Finset.min'_le F _ (hEF (Finset.min'_mem E hE))
  exact ((Nat.add_le_add_right (Nat.mul_le_mul_left ℓ hcard) 1).trans (hF hneF)).trans hmin

/-! ### 3. Paper families of sets, partitions, and compositions -/

/-- $\mathcal{F}_{n,m}$: subsets $F \subseteq \{1, \ldots, n\}$ that are Schreier and sparse,
contain $n$, and have minimum $m$. -/
def schreierSparseMaxMinFinset (n m : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 n).powerset.filter fun F ↦
    F.IsSchreier ∧ IsSparse F ∧ n ∈ F ∧ ∃ hF : F.Nonempty, F.min' hF = m

/-- $\mathcal{F}_n$: subsets $F \subseteq \{1, \ldots, n\}$ that are Schreier and sparse and
contain $n$. -/
def schreierSparseMaxFinset (n : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 n).powerset.filter fun F ↦ F.IsSchreier ∧ IsSparse F ∧ n ∈ F

/-- Partitions of $u$ into exactly $k$ parts (`p(u, k)`). -/
def partitionsExactParts (u k : ℕ) : Finset u.Partition :=
  Finset.univ.filter fun p ↦ p.parts.card = k

/-- $\mathcal{A}_{n,\ell}$: subsets $A \subseteq \{1, \ldots, n\}$ containing $n$ that are sparse
and $\ell$-strong Schreier. -/
def strongSchreierSparseFinset (n ℓ : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 n).powerset.filter fun A ↦
    n ∈ A ∧ IsSparse A ∧ IsStrongSchreier ℓ A

/-- $\mathcal{A}^s_{n,\ell}$: subsets $A \subseteq \{1, \ldots, n\}$ containing $n$ that are
strongly sparse and $\ell$-strong Schreier. -/
def strongSchreierStronglySparseFinset (n ℓ : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 n).powerset.filter fun A ↦
    n ∈ A ∧ IsStronglySparse A ∧ IsStrongSchreier ℓ A

/-- $\mathcal{E}_{n,\ell}$: partitions of $n$ into parts that are at least $\ell$. -/
def partitionsPartsGe (n ℓ : ℕ) : Finset n.Partition :=
  Nat.Partition.restricted n fun i ↦ ℓ ≤ i

/-- $\mathcal{E}^d_{n,\ell}$: partitions of $n$ into distinct parts that are at least $\ell$. -/
def distinctPartitionsPartsGe (n ℓ : ℕ) : Finset n.Partition :=
  partitionsPartsGe n ℓ ∩ Nat.Partition.distincts n

/-- $\mathcal{G}_{n,\ell}$: partitions of $n$ with no parts in $\{2, \ldots, \ell\}$. -/
def partitionsAvoidIcc (n ℓ : ℕ) : Finset n.Partition :=
  Nat.Partition.restricted n fun i ↦ i ∉ Finset.Icc 2 ℓ

/-- $\mathcal{H}_{n,\ell}$: partitions of $n$ with no parts in $\{2, \ldots, \ell\}$ and no even
parts greater than $2\ell$. -/
def partitionsAvoidIccAndLargeEven (n ℓ : ℕ) : Finset n.Partition :=
  Nat.Partition.restricted n fun i ↦ i ∉ Finset.Icc 2 ℓ ∧ ¬ (Even i ∧ 2 * ℓ < i)

/-- $\mathcal{B}_{n,\ell}$: subsets $B \subseteq \{1, \ldots, n\}$ containing $n$ that are
$\ell$-strong Schreier. -/
def strongSchreierFinset (n ℓ : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 n).powerset.filter fun B ↦ n ∈ B ∧ IsStrongSchreier ℓ B

/-- $\mathcal{B}_{n,\ell,m}$: subsets $B \subseteq \{1, \ldots, n\}$ containing $n$ of size $m$
that are $\ell$-strong Schreier. -/
def strongSchreierCardFinset (n ℓ m : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 n).powerset.filter fun B ↦ n ∈ B ∧ B.card = m ∧ IsStrongSchreier ℓ B

/-- Compositions of $u$ into exactly $s$ parts, each at least $v$ (`c(u, v, s)`). -/
def compositionsPartsGeCard (u v s : ℕ) : Finset (Composition u) :=
  Finset.univ.filter fun c ↦ c.length = s ∧ ∀ i ∈ c.blocks, v ≤ i

/-- Compositions of $u$ into parts that are at least $v$ (`c(u, v)`). -/
def compositionsPartsGe (u v : ℕ) : Finset (Composition u) :=
  Finset.univ.filter fun c ↦ ∀ i ∈ c.blocks, v ≤ i

/-- $\mathcal{E}_{n,\ell,k}$: partitions in $\mathcal{E}_{n,\ell}$ with exactly $k$ parts. -/
def partitionsPartsGeExact (n ℓ k : ℕ) : Finset n.Partition :=
  (partitionsPartsGe n ℓ).filter fun p ↦ p.parts.card = k

/-- Difference between the largest and second-largest parts of a partition (or `0` if fewer than
`2` parts). -/
def topTwoPartDiff {n : ℕ} (p : n.Partition) : ℕ :=
  let s := p.parts.sort (· ≤ ·)
  s[s.length - 1]?.getD 0 - s[s.length - 2]?.getD 0

/-- $\mathcal{E}_{n,\ell,k,q}$: partitions in $\mathcal{E}_{n,\ell,k}$ where the difference
between the largest and second-largest parts is $q$. -/
def partitionsPartsGeDiff (n ℓ k q : ℕ) : Finset n.Partition :=
  (partitionsPartsGeExact n ℓ k).filter fun p ↦ topTwoPartDiff p = q

/-- $\mathcal{E}^d_{n,\ell,k,q}$: partitions in $\mathcal{E}^d_{n,\ell}$ with $k$ parts where the
difference between the largest and second-largest parts is $q$. -/
def distinctPartitionsPartsGeDiff (n ℓ k q : ℕ) : Finset n.Partition :=
  (distinctPartitionsPartsGe n ℓ).filter fun p ↦ p.parts.card = k ∧ topTwoPartDiff p = q

/-- Predicate for condition iii) of $\mathcal{F}_{n,\ell}$: $(n + 1) + a_{p-1} = 2 a_p$ on the
sorted elements $a_1 < \cdots < a_p < n + 1$ of $A$. -/
def HasEqualTopTwoDiffs (A : Finset ℕ) : Prop :=
  let s := A.sort (· ≤ ·)
  3 ≤ s.length ∧ s[s.length - 1]?.getD 0 + s[s.length - 3]?.getD 0 = 2 * s[s.length - 2]?.getD 0

instance instDecidablePredHasEqualTopTwoDiffs : DecidablePred HasEqualTopTwoDiffs :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- Predicate for condition iii) of $\mathcal{F}^s_{n,\ell}$: $n + a_{p-1} = 2 a_p$ on the
sorted elements $a_1 < \cdots < a_p < n + 1$ of $A$. -/
def HasUnitTopTwoDiffStep (A : Finset ℕ) : Prop :=
  let s := A.sort (· ≤ ·)
  3 ≤ s.length ∧
    s[s.length - 1]?.getD 0 + s[s.length - 3]?.getD 0 = 2 * s[s.length - 2]?.getD 0 + 1

instance instDecidablePredHasUnitTopTwoDiffStep : DecidablePred HasUnitTopTwoDiffStep :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- Auxiliary family $\mathcal{F}_{n,\ell}$ from Section 2: subsets $A \subseteq \{1, \ldots, n+1\}$
with $|A| \ge 3$, $n + 1 \in A$, sparse, $\ell$-strong Schreier, and $(n + 1) + a_{p-1} = 2 a_p$. -/
def auxSparseBoundaryFinset (n ℓ : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 (n + 1)).powerset.filter fun A ↦
    3 ≤ A.card ∧ n + 1 ∈ A ∧ IsSparse A ∧ IsStrongSchreier ℓ A ∧ HasEqualTopTwoDiffs A

/-- $\mathcal{F}_{n,\ell,k}$: sets in $\mathcal{F}_{n,\ell}$ with exactly $k$ elements. -/
def auxSparseBoundaryCardFinset (n ℓ k : ℕ) : Finset (Finset ℕ) :=
  (auxSparseBoundaryFinset n ℓ).filter fun A ↦ A.card = k

/-- $\mathcal{F}_{n,\ell,k,q}$: sets in $\mathcal{F}_{n,\ell,k}$ with smallest element $q$. -/
def auxSparseBoundaryCardMinFinset (n ℓ k q : ℕ) : Finset (Finset ℕ) :=
  (auxSparseBoundaryCardFinset n ℓ k).filter fun A ↦ ∃ hA : A.Nonempty, A.min' hA = q

/-- Strongly sparse counterpart $\mathcal{F}^s_{n,\ell}$ from Section 2. -/
def auxStronglySparseBoundaryFinset (n ℓ : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 (n + 1)).powerset.filter fun A ↦
    3 ≤ A.card ∧ n + 1 ∈ A ∧ IsStronglySparse A ∧ IsStrongSchreier ℓ A ∧ HasUnitTopTwoDiffStep A

/-- Strongly sparse counterpart $\mathcal{F}^s_{n,\ell,k,q}$ from Section 2. -/
def auxStronglySparseBoundaryCardMinFinset (n ℓ k q : ℕ) : Finset (Finset ℕ) :=
  (auxStronglySparseBoundaryFinset n ℓ).filter fun A ↦
    A.card = k ∧ ∃ hA : A.Nonempty, A.min' hA = q

/-- Strongly sparse counterpart $\mathcal{F}^s_{n,\ell,k}$ from Section 2: sets in
$\mathcal{F}^s_{n,\ell}$ with exactly $k$ elements. -/
def auxStronglySparseBoundaryCardFinset (n ℓ k : ℕ) : Finset (Finset ℕ) :=
  (auxStronglySparseBoundaryFinset n ℓ).filter fun A ↦ A.card = k

/-- $\mathcal{E}^d_{n,\ell,k}$: partitions in $\mathcal{E}^d_{n,\ell}$ with exactly $k$ parts. -/
def distinctPartitionsPartsGeExact (n ℓ k : ℕ) : Finset n.Partition :=
  (distinctPartitionsPartsGe n ℓ).filter fun p ↦ p.parts.card = k

theorem map_id_of_forall {α : Type*} (f : α → α) (l : List α) (hf : ∀ x ∈ l, f x = x) :
    l.map f = l := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, hf a List.mem_cons_self,
      ih fun x hx ↦ hf x (List.mem_cons_of_mem a hx)]

theorem schreierSparseMaxMinFinset_def (n m : ℕ) :
    schreierSparseMaxMinFinset n m = (Finset.Icc 1 n).powerset.filter fun F ↦
      F.IsSchreier ∧ IsSparse F ∧ n ∈ F ∧ ∃ hF : F.Nonempty, F.min' hF = m := rfl

theorem schreierSparseMaxFinset_def (n : ℕ) :
    schreierSparseMaxFinset n =
      (Finset.Icc 1 n).powerset.filter fun F ↦ F.IsSchreier ∧ IsSparse F ∧ n ∈ F := rfl

theorem partitionsExactParts_def (u k : ℕ) :
    partitionsExactParts u k = Finset.univ.filter fun p ↦ p.parts.card = k := rfl

theorem strongSchreierSparseFinset_def (n ℓ : ℕ) :
    strongSchreierSparseFinset n ℓ = (Finset.Icc 1 n).powerset.filter fun A ↦
      n ∈ A ∧ IsSparse A ∧ IsStrongSchreier ℓ A := rfl

theorem strongSchreierStronglySparseFinset_def (n ℓ : ℕ) :
    strongSchreierStronglySparseFinset n ℓ = (Finset.Icc 1 n).powerset.filter fun A ↦
      n ∈ A ∧ IsStronglySparse A ∧ IsStrongSchreier ℓ A := rfl

theorem partitionsPartsGe_def (n ℓ : ℕ) :
    partitionsPartsGe n ℓ = Nat.Partition.restricted n fun i ↦ ℓ ≤ i := rfl

theorem distinctPartitionsPartsGe_def (n ℓ : ℕ) :
    distinctPartitionsPartsGe n ℓ = partitionsPartsGe n ℓ ∩ Nat.Partition.distincts n := rfl

theorem partitionsAvoidIcc_def (n ℓ : ℕ) :
    partitionsAvoidIcc n ℓ = Nat.Partition.restricted n fun i ↦ i ∉ Finset.Icc 2 ℓ := rfl

theorem partitionsAvoidIccAndLargeEven_def (n ℓ : ℕ) :
    partitionsAvoidIccAndLargeEven n ℓ =
      Nat.Partition.restricted n fun i ↦ i ∉ Finset.Icc 2 ℓ ∧ ¬ (Even i ∧ 2 * ℓ < i) := rfl

theorem strongSchreierFinset_def (n ℓ : ℕ) :
    strongSchreierFinset n ℓ =
      (Finset.Icc 1 n).powerset.filter fun B ↦ n ∈ B ∧ IsStrongSchreier ℓ B := rfl

theorem strongSchreierCardFinset_def (n ℓ m : ℕ) :
    strongSchreierCardFinset n ℓ m =
      (Finset.Icc 1 n).powerset.filter fun B ↦ n ∈ B ∧ B.card = m ∧ IsStrongSchreier ℓ B := rfl

theorem compositionsPartsGeCard_def (u v s : ℕ) :
    compositionsPartsGeCard u v s =
      Finset.univ.filter fun c ↦ c.length = s ∧ ∀ i ∈ c.blocks, v ≤ i := rfl

theorem compositionsPartsGe_def (u v : ℕ) :
    compositionsPartsGe u v = Finset.univ.filter fun c ↦ ∀ i ∈ c.blocks, v ≤ i := rfl

theorem partitionsPartsGeExact_def (n ℓ k : ℕ) :
    partitionsPartsGeExact n ℓ k = (partitionsPartsGe n ℓ).filter fun p ↦ p.parts.card = k := rfl

theorem topTwoPartDiff_def {n : ℕ} (p : n.Partition) :
    topTwoPartDiff p =
      let s := p.parts.sort (· ≤ ·)
      s[s.length - 1]?.getD 0 - s[s.length - 2]?.getD 0 := rfl

theorem partitionsPartsGeDiff_def (n ℓ k q : ℕ) :
    partitionsPartsGeDiff n ℓ k q =
      (partitionsPartsGeExact n ℓ k).filter fun p ↦ topTwoPartDiff p = q := rfl

theorem distinctPartitionsPartsGeDiff_def (n ℓ k q : ℕ) :
    distinctPartitionsPartsGeDiff n ℓ k q =
      (distinctPartitionsPartsGe n ℓ).filter fun p ↦ p.parts.card = k ∧ topTwoPartDiff p = q := rfl

theorem auxSparseBoundaryFinset_def (n ℓ : ℕ) :
    auxSparseBoundaryFinset n ℓ = (Finset.Icc 1 (n + 1)).powerset.filter fun A ↦
      3 ≤ A.card ∧ n + 1 ∈ A ∧ IsSparse A ∧ IsStrongSchreier ℓ A ∧ HasEqualTopTwoDiffs A := rfl

theorem auxSparseBoundaryCardFinset_def (n ℓ k : ℕ) :
    auxSparseBoundaryCardFinset n ℓ k =
      (auxSparseBoundaryFinset n ℓ).filter fun A ↦ A.card = k := rfl

theorem auxSparseBoundaryCardMinFinset_def (n ℓ k q : ℕ) :
    auxSparseBoundaryCardMinFinset n ℓ k q =
      (auxSparseBoundaryCardFinset n ℓ k).filter fun A ↦ ∃ hA : A.Nonempty, A.min' hA = q := rfl

theorem auxStronglySparseBoundaryFinset_def (n ℓ : ℕ) :
    auxStronglySparseBoundaryFinset n ℓ = (Finset.Icc 1 (n + 1)).powerset.filter fun A ↦
      3 ≤ A.card ∧ n + 1 ∈ A ∧ IsStronglySparse A ∧ IsStrongSchreier ℓ A ∧
        HasUnitTopTwoDiffStep A := rfl

theorem auxStronglySparseBoundaryCardFinset_def (n ℓ k : ℕ) :
    auxStronglySparseBoundaryCardFinset n ℓ k =
      (auxStronglySparseBoundaryFinset n ℓ).filter fun A ↦ A.card = k := rfl

theorem auxStronglySparseBoundaryCardMinFinset_def (n ℓ k q : ℕ) :
    auxStronglySparseBoundaryCardMinFinset n ℓ k q =
      (auxStronglySparseBoundaryFinset n ℓ).filter fun A ↦
        A.card = k ∧ ∃ hA : A.Nonempty, A.min' hA = q := rfl

theorem distinctPartitionsPartsGeExact_def (n ℓ k : ℕ) :
    distinctPartitionsPartsGeExact n ℓ k =
      (distinctPartitionsPartsGe n ℓ).filter fun p ↦ p.parts.card = k := rfl

end Papers.arxiv_2311_01926
