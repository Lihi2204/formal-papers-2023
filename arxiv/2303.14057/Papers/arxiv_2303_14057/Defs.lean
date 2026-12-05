module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John Engbers, David Galvin, and Cliff Smyth (Clifford Smyth),
"Reciprocals of thinned exponential series", arXiv:2303.14057v1 (4-arxiv-submission-2.tex,
2023-03-24), https://arxiv.org/abs/2303.14057v1. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Analytic.ThinnedExp
public import PaperLib.Combinatorics.Enumerative.OrderedSetPartition
public import PaperLib.Combinatorics.NoncommSymmetricFunction.RunTheorem

/-!
# Shared Definitions, Signed Partition Bridges, and Run Equivalences

Foundational definitions, `@[simp]`/`@[grind =]` APIs, and bridges for Engbers, Galvin, and
Smyth, *"Reciprocals of thinned exponential series"*
([arXiv:2303.14057v1](https://arxiv.org/abs/2303.14057v1), `4-arxiv-submission-2.tex`), proved
under standard Lean axioms.

## Main declarations
- **Index sets & `nStar`**: `oddPosSet`, `evenPosSet`, `stretchedOddSet`, `stretchedEvenSet`,
  `stretchedNatSet`, `nStar`, `strictMono_nStar`, `dvd_nStar`, and image/modular APIs.
- **Odd-endedness & endpoints**: `IsOddEnded`, `isTop`, `isBottom`, `IsStretchedOddEnded`,
  `IsStretchedTop`, `IsStretchedBottom`, `isOddEnded_iff_maximalIntervals`,
  `isStretchedOddEnded_iff_preimage_nStar`.
- **Signed partitions & EGF bridge**: `negBlockCount`, `validPartitions`, `posPartitions`,
  `negPartitions`, `factorial_mul_coeff_invOfUnit_thinnedExp_eq_sub`,
  `card_posPartitions_sub_card_negPartitions_eq_sub_fixed`,
  `card_posPartitions_sub_card_negPartitions_eq_card_fixedPos`,
  `factorial_mul_coeff_invOfUnit_thinnedExp_eq_card_fixedPos`.
- **Transport, permutations & runs**: `orderIsoToIcc`, `orderedSetPartitionUnderlyingPerm`,
  `sortedUnderlying_eq_map_permWord`, `maxIncreasingRunLengths`,
  `nondecreasingRuns_permWord_isChain_lt`, `maxIncreasingRunLengths_eq_splitBy_lt`.
- **Conjecture equivalence**: `conj_sufficient_iff_thinnedExpReciprocalConjecture`.

## Source correspondence (`4-arxiv-submission-2.tex`)
- Sec. 1: `oddPosSet`, `evenPosSet`, `IsOddEnded`, `isTop`, `isBottom`,
  `isOddEnded_iff_maximalIntervals`, `negBlockCount`, `validPartitions`, `posPartitions`,
  `negPartitions`, `factorial_mul_coeff_invOfUnit_thinnedExp_eq_sub`.
- Sec. 1 & 5: `conj_sufficient_iff_thinnedExpReciprocalConjecture`.
- Sec. 1, 3 & 4: `stretchedOddSet`, `stretchedEvenSet`, `stretchedNatSet`, `IsStretchedOddEnded`,
  `IsStretchedTop`, `IsStretchedBottom`, `orderIsoToIcc`, `orderedSetPartitionUnderlyingPerm`,
  `card_posPartitions_sub_card_negPartitions_eq_sub_fixed`,
  `card_posPartitions_sub_card_negPartitions_eq_card_fixedPos`.
- Sec. 1 & 6: `nStar`, `maxIncreasingRunLengths`, `maxIncreasingRunLengths_eq_splitBy_lt`.
-/
@[expose] public section
namespace Papers.arxiv_2303_14057
open Combinatorics
/-! ### Index Sets and the Stretching Map `nStar` -/
section IndexSets

/-- The set of positive odd natural numbers `{1, 3, 5, ...}`. -/
def oddPosSet : Set ℕ := {a : ℕ | Odd a}
theorem oddPosSet_def : oddPosSet = {a : ℕ | Odd a} := rfl
@[simp, grind =] theorem mem_oddPosSet_iff {a : ℕ} : a ∈ oddPosSet ↔ Odd a := Iff.rfl
/-- Every element of `oddPosSet` is strictly positive. -/
theorem oddPosSet_pos {a : ℕ} (ha : a ∈ oddPosSet) : 0 < a := (mem_oddPosSet_iff.mp ha).pos
/-- The set of positive even natural numbers `{2, 4, 6, ...}`. -/
def evenPosSet : Set ℕ := {b : ℕ | Even b ∧ 0 < b}
theorem evenPosSet_def : evenPosSet = {b : ℕ | Even b ∧ 0 < b} := rfl
@[simp, grind =] theorem mem_evenPosSet_iff {b : ℕ} : b ∈ evenPosSet ↔ Even b ∧ 0 < b := Iff.rfl
/-- The sets `oddPosSet` and `evenPosSet` are disjoint. -/
theorem disjoint_oddPosSet_evenPosSet : Disjoint oddPosSet evenPosSet := by
  rw [Set.disjoint_left]; intro x hxO hxE
  exact Nat.not_even_iff_odd.mpr (mem_oddPosSet_iff.mp hxO) (mem_evenPosSet_iff.mp hxE).1
/-- The union of `oddPosSet` and `evenPosSet` is `{k : ℕ | 0 < k}`. -/
theorem oddPosSet_union_evenPosSet : oddPosSet ∪ evenPosSet = {k : ℕ | 0 < k} := by
  ext k; simp only [Set.mem_union, mem_oddPosSet_iff, mem_evenPosSet_iff, Set.mem_ofPred_eq]
  rcases Nat.even_or_odd k with hev | hodd
  · exact ⟨fun h ↦ h.elim Odd.pos And.right, fun hk ↦ Or.inr ⟨hev, hk⟩⟩
  · exact ⟨fun _ ↦ hodd.pos, fun _ ↦ Or.inl hodd⟩
/-- The `(b, r)`-stretched odd set `{(j * r + 1) * b | j : ℕ}`. -/
def stretchedOddSet (b r : ℕ) : Set ℕ := {x : ℕ | ∃ j : ℕ, x = (j * r + 1) * b}
theorem stretchedOddSet_def (b r : ℕ) :
    stretchedOddSet b r = {x : ℕ | ∃ j : ℕ, x = (j * r + 1) * b} := rfl
@[simp, grind =] theorem mem_stretchedOddSet_iff {b r x : ℕ} :
    x ∈ stretchedOddSet b r ↔ ∃ j : ℕ, x = (j * r + 1) * b := Iff.rfl
@[simp] theorem stretchedOddSet_one_two : stretchedOddSet 1 2 = oddPosSet := by
  ext x; simp only [mem_stretchedOddSet_iff, mem_oddPosSet_iff, mul_one]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, by omega⟩, fun ⟨j, hj⟩ ↦ ⟨j, by omega⟩⟩
/-- Modular characterization of `stretchedOddSet 1 r` for `2 ≤ r`. -/
theorem mem_stretchedOddSet_one_iff {r x : ℕ} (hr : 2 ≤ r) :
    x ∈ stretchedOddSet 1 r ↔ 1 ≤ x ∧ x % r = 1 := by
  rw [mem_stretchedOddSet_iff]; refine ⟨?_, fun ⟨_, hmod⟩ ↦ ⟨x / r, ?_⟩⟩
  · rintro ⟨j, rfl⟩; rw [mul_one, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : 1 < r)]
    exact ⟨by omega, rfl⟩
  · have hdiv := Nat.div_add_mod x r; rw [hmod] at hdiv; rw [mul_one, mul_comm (x / r) r, hdiv]
/-- Every element of `stretchedOddSet b r` is at least `b`. -/
theorem le_of_mem_stretchedOddSet {b r x : ℕ} (hx : x ∈ stretchedOddSet b r) : b ≤ x := by
  rcases mem_stretchedOddSet_iff.mp hx with ⟨j, rfl⟩
  exact Nat.le_mul_of_pos_left b (Nat.succ_pos _)
/-- `b` itself belongs to `stretchedOddSet b r` (at `j = 0`). -/
theorem left_mem_stretchedOddSet (b r : ℕ) : b ∈ stretchedOddSet b r := ⟨0, by simp⟩
/-- The `(b, r)`-stretched even set `{j * r * b | j ≥ 1}`. -/
def stretchedEvenSet (b r : ℕ) : Set ℕ := {x : ℕ | ∃ j : ℕ, 1 ≤ j ∧ x = j * r * b}
theorem stretchedEvenSet_def (b r : ℕ) :
    stretchedEvenSet b r = {x : ℕ | ∃ j : ℕ, 1 ≤ j ∧ x = j * r * b} := rfl
@[simp, grind =] theorem mem_stretchedEvenSet_iff {b r x : ℕ} :
    x ∈ stretchedEvenSet b r ↔ ∃ j : ℕ, 1 ≤ j ∧ x = j * r * b := Iff.rfl
@[simp] theorem stretchedEvenSet_one_two : stretchedEvenSet 1 2 = evenPosSet := by
  ext x; simp only [mem_stretchedEvenSet_iff, mem_evenPosSet_iff, mul_one]
  exact ⟨fun ⟨j, hj, _⟩ ↦ ⟨⟨j, by omega⟩, by omega⟩, fun ⟨⟨k, _⟩, _⟩ ↦ ⟨k, by omega, by omega⟩⟩
/-- Modular characterization of `stretchedEvenSet 1 r` for `2 ≤ r`. -/
theorem mem_stretchedEvenSet_one_iff {r x : ℕ} (hr : 2 ≤ r) :
    x ∈ stretchedEvenSet 1 r ↔ 1 ≤ x ∧ x % r = 0 := by
  rw [mem_stretchedEvenSet_iff]; refine ⟨?_, fun ⟨hx1, hmod⟩ ↦ ?_⟩
  · rintro ⟨j, hj, rfl⟩; rw [mul_one, Nat.mul_mod_left]; exact ⟨Nat.mul_pos hj (by omega), rfl⟩
  · have hdiv := Nat.div_add_mod x r; rw [hmod, add_zero, mul_comm] at hdiv
    refine ⟨x / r, Nat.pos_of_ne_zero fun h0 ↦ ?_, by rw [mul_one, hdiv]⟩
    rw [h0, zero_mul] at hdiv; omega
/-- For `1 ≤ b` and `2 ≤ r`, `stretchedOddSet b r` and `stretchedEvenSet b r` are disjoint. -/
theorem disjoint_stretchedOddSet_stretchedEvenSet {b r : ℕ} (hb : 1 ≤ b) (hr : 2 ≤ r) :
    Disjoint (stretchedOddSet b r) (stretchedEvenSet b r) := by
  rw [Set.disjoint_left]; intro x hxO hxE
  rcases mem_stretchedOddSet_iff.mp hxO with ⟨j₁, rfl⟩
  rcases mem_stretchedEvenSet_iff.mp hxE with ⟨j₂, _, hEq⟩
  have hmod := congrArg (· % r) (Nat.eq_of_mul_eq_mul_right hb hEq)
  rw [Nat.mul_add_mod_self_right, Nat.mul_mod_left, Nat.mod_eq_of_lt (by omega : 1 < r)] at hmod
  exact one_ne_zero hmod
/-- The stretched ground set `stretchedOddSet b r ∪ stretchedEvenSet b r`. -/
def stretchedNatSet (b r : ℕ) : Set ℕ := stretchedOddSet b r ∪ stretchedEvenSet b r
theorem stretchedNatSet_def (b r : ℕ) :
    stretchedNatSet b r = stretchedOddSet b r ∪ stretchedEvenSet b r := rfl
/-- Membership in `stretchedNatSet b r` decomposes into
`stretchedOddSet b r ∨ stretchedEvenSet b r`. -/
theorem mem_stretchedNatSet_iff_or {b r x : ℕ} :
    x ∈ stretchedNatSet b r ↔ x ∈ stretchedOddSet b r ∨ x ∈ stretchedEvenSet b r := Iff.rfl
@[simp, grind =] theorem mem_stretchedNatSet_iff {b r x : ℕ} :
    x ∈ stretchedNatSet b r ↔
      (∃ j : ℕ, x = (j * r + 1) * b) ∨ (∃ j : ℕ, 1 ≤ j ∧ x = j * r * b) := Iff.rfl
@[simp] theorem stretchedNatSet_one_two : stretchedNatSet 1 2 = {x : ℕ | 1 ≤ x} := by
  rw [stretchedNatSet_def, stretchedOddSet_one_two, stretchedEvenSet_one_two,
    oddPosSet_union_evenPosSet]
  ext x; simp only [Set.mem_ofPred_eq]; omega
/-- Stretching map `n*(k)`: `0 ↦ 0`, odds `↦ stretchedOddSet`, evens `↦ stretchedEvenSet`. -/
def nStar (b r k : ℕ) : ℕ := if Even k then (k / 2) * r * b else (((k - 1) / 2) * r + 1) * b
theorem nStar_def (b r k : ℕ) :
    nStar b r k = if Even k then (k / 2) * r * b else (((k - 1) / 2) * r + 1) * b := rfl
@[simp, grind =] theorem nStar_zero (b r : ℕ) : nStar b r 0 = 0 := by simp [nStar_def]
@[simp, grind =] theorem nStar_one (b r : ℕ) : nStar b r 1 = b := by simp [nStar_def]
@[simp, grind =] theorem nStar_two_mul (b r j : ℕ) : nStar b r (2 * j) = j * r * b := by
  rw [nStar_def, ite_eq_left (even_two_mul j), Nat.mul_div_right _ two_pos]
@[simp, grind =] theorem nStar_two_mul_add_one (b r j : ℕ) :
    nStar b r (2 * j + 1) = (j * r + 1) * b := by
  rw [nStar_def, ite_eq_right (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one j)),
    show (2 * j + 1 - 1) / 2 = j by omega]
/-- At `b = 1, r = 2`, `nStar 1 2` is the identity on `ℕ`. -/
theorem nStar_one_two : nStar 1 2 = id := by
  funext k; rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [← two_mul, nStar_two_mul, mul_one, mul_comm]; rfl
  · rw [nStar_two_mul_add_one, mul_one, mul_comm j 2]; rfl
/-- For `1 ≤ b` and `2 ≤ r`, `nStar b r` is strictly monotone. -/
theorem strictMono_nStar {b r : ℕ} (hb : 1 ≤ b) (hr : 2 ≤ r) : StrictMono (nStar b r) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [← two_mul, nStar_two_mul, nStar_two_mul_add_one, add_mul, one_mul]
    exact lt_add_of_pos_right _ hb
  · rw [nStar_two_mul_add_one, show 2 * j + 1 + 1 = 2 * (j + 1) by ring, nStar_two_mul,
      add_mul, one_mul, add_one_mul, add_mul]
    exact Nat.add_lt_add_left (show b < r * b by nlinarith) (j * r * b)
/-- Every value `nStar b r k` is divisible by `b`. -/
theorem dvd_nStar (b r k : ℕ) : b ∣ nStar b r k := by
  rw [nStar_def]; split_ifs <;> exact dvd_mul_left b _
/-- `nStar b r` maps `oddPosSet` onto `stretchedOddSet b r`. -/
theorem image_oddPosSet_nStar (b r : ℕ) : nStar b r '' oddPosSet = stretchedOddSet b r := by
  ext x; simp only [Set.mem_image, mem_oddPosSet_iff, mem_stretchedOddSet_iff]
  exact ⟨fun ⟨a, ⟨j, ha⟩, hx⟩ ↦ ⟨j, by rw [← hx, ha, nStar_two_mul_add_one]⟩,
    fun ⟨j, hx⟩ ↦ ⟨2 * j + 1, odd_two_mul_add_one j, by rw [nStar_two_mul_add_one, hx]⟩⟩
/-- `nStar b r` maps `evenPosSet` onto `stretchedEvenSet b r`. -/
theorem image_evenPosSet_nStar (b r : ℕ) : nStar b r '' evenPosSet = stretchedEvenSet b r := by
  ext x; simp only [Set.mem_image, mem_evenPosSet_iff, mem_stretchedEvenSet_iff]
  exact ⟨fun ⟨k, ⟨⟨j, hk⟩, hpos⟩, hx⟩ ↦ ⟨j, by omega, by rw [← hx, hk, ← two_mul, nStar_two_mul]⟩,
    fun ⟨j, hj, hx⟩ ↦ ⟨2 * j, ⟨even_two_mul j, by omega⟩, by rw [nStar_two_mul, hx]⟩⟩
/-- `nStar b r` maps `{k : ℕ | 0 < k}` onto `stretchedNatSet b r`. -/
theorem image_pos_nStar (b r : ℕ) : nStar b r '' {k : ℕ | 0 < k} = stretchedNatSet b r := by
  rw [← oddPosSet_union_evenPosSet, Set.image_union, image_oddPosSet_nStar, image_evenPosSet_nStar,
    stretchedNatSet_def]
private lemma nStar_two_mul_sub_one (b r j : ℕ) (hj : 1 ≤ j) (hr : 2 ≤ r) :
    nStar b r (2 * j - 1) = nStar b r (2 * j) - (r - 1) * b := by
  rw [show 2 * j - 1 = 2 * (j - 1) + 1 by omega, nStar_two_mul_add_one, nStar_two_mul]
  symm; apply Nat.sub_eq_of_eq_add
  rw [← add_mul, add_assoc, add_comm 1 (r - 1), Nat.sub_add_cancel (by omega : 1 ≤ r),
    ← add_one_mul, Nat.sub_add_cancel hj]
private lemma nStar_two_mul_add_one_eq (b r j : ℕ) :
    nStar b r (2 * j + 1) = nStar b r (2 * j) + b := by
  rw [nStar_two_mul_add_one, nStar_two_mul, add_mul, one_mul]
private lemma nStar_two_mul_add_two_eq (b r j : ℕ) (hr : 2 ≤ r) :
    nStar b r (2 * j + 2) = nStar b r (2 * j + 1) + (r - 1) * b := by
  rw [show 2 * j + 2 = 2 * (j + 1) by ring, nStar_two_mul, nStar_two_mul_add_one, ← add_mul,
    add_assoc, add_comm 1 (r - 1), Nat.sub_add_cancel (by omega : 1 ≤ r), add_one_mul]
private lemma nStar_two_mul_eq_sub (b r j : ℕ) :
    nStar b r (2 * j) = nStar b r (2 * j + 1) - b := by
  rw [nStar_two_mul_add_one_eq, Nat.add_sub_cancel]
private lemma zero_notMem_stretchedOddSet {b r : ℕ} (hb : 1 ≤ b) : 0 ∉ stretchedOddSet b r :=
  fun h ↦ by have := le_of_mem_stretchedOddSet h; omega
private lemma zero_notMem_stretchedEvenSet {b r : ℕ} (hb : 1 ≤ b) (hr : 2 ≤ r) :
    0 ∉ stretchedEvenSet b r := by
  rintro ⟨j, hj, hEq⟩; have : 0 < j * r * b := Nat.mul_pos (Nat.mul_pos hj (by omega)) hb; omega
private lemma notMem_union_of_subset {A B : Set ℕ} (hA : A ⊆ oddPosSet) (hB : B ⊆ evenPosSet) :
    0 ∉ A ∪ B := by
  rintro (h | h); exacts [(oddPosSet_pos (hA h)).ne' rfl, (mem_evenPosSet_iff.mp (hB h)).2.ne' rfl]
end IndexSets

/-! ### Odd-Endedness, Interval Endpoints, and Stretched Transfer -/
section IntervalEndpoints

/-- `(A, B)` is *odd-ended* when every even in `A ∪ B` is flanked by `n - 1` and `n + 1`. -/
def IsOddEnded (A B : Set ℕ) : Prop := ∀ n ∈ A ∪ B, Even n → n - 1 ∈ A ∪ B ∧ n + 1 ∈ A ∪ B
theorem isOddEnded_def (A B : Set ℕ) :
    IsOddEnded A B = ∀ n ∈ A ∪ B, Even n → n - 1 ∈ A ∪ B ∧ n + 1 ∈ A ∪ B := rfl
theorem isOddEnded_iff {A B : Set ℕ} :
    IsOddEnded A B ↔ ∀ n ∈ A ∪ B, Even n → n - 1 ∈ A ∪ B ∧ n + 1 ∈ A ∪ B := Iff.rfl
/-- An element `x` is a *top endpoint* of `A ∪ B` when `x ∈ A ∪ B` and `x + 1 ∉ A ∪ B`. -/
def isTop (A B : Set ℕ) (x : ℕ) : Prop := x ∈ A ∪ B ∧ x + 1 ∉ A ∪ B
theorem isTop_def (A B : Set ℕ) (x : ℕ) : isTop A B x = (x ∈ A ∪ B ∧ x + 1 ∉ A ∪ B) := rfl
/-- Union-form characterization of `isTop A B x`. -/
theorem isTop_iff_union {A B : Set ℕ} {x : ℕ} : isTop A B x ↔ x ∈ A ∪ B ∧ x + 1 ∉ A ∪ B := Iff.rfl
@[simp, grind =] theorem isTop_iff {A B : Set ℕ} {x : ℕ} :
    isTop A B x ↔ (x ∈ A ∨ x ∈ B) ∧ x + 1 ∉ A ∧ x + 1 ∉ B := by
  rw [isTop_iff_union, Set.mem_union, Set.mem_union, not_or]
/-- When `(A, B)` is odd-ended with `B ⊆ evenPosSet`, every top endpoint belongs to `A`. -/
theorem isTop_mem_left {A B : Set ℕ} (hB : B ⊆ evenPosSet) (hOE : IsOddEnded A B) {x : ℕ}
    (hx : isTop A B x) : x ∈ A := by
  rcases isTop_iff_union.mp hx with ⟨hxAB, hx1⟩
  exact hxAB.resolve_right fun hxB ↦ hx1 (hOE x hxAB (mem_evenPosSet_iff.mp (hB hxB)).1).2
/-- `x` is a *bottom endpoint* of `A ∪ B` when `x ∈ A ∪ B`, `1 ≤ x`, and `x = 1 ∨ x - 1 ∉ A ∪ B`. -/
def isBottom (A B : Set ℕ) (x : ℕ) : Prop := x ∈ A ∪ B ∧ 1 ≤ x ∧ (x = 1 ∨ x - 1 ∉ A ∪ B)
theorem isBottom_def (A B : Set ℕ) (x : ℕ) :
    isBottom A B x = (x ∈ A ∪ B ∧ 1 ≤ x ∧ (x = 1 ∨ x - 1 ∉ A ∪ B)) := rfl
/-- Union-form characterization of `isBottom A B x`. -/
theorem isBottom_iff_union {A B : Set ℕ} {x : ℕ} :
    isBottom A B x ↔ x ∈ A ∪ B ∧ 1 ≤ x ∧ (x = 1 ∨ x - 1 ∉ A ∪ B) := Iff.rfl
@[simp, grind =] theorem isBottom_iff {A B : Set ℕ} {x : ℕ} :
    isBottom A B x ↔ (x ∈ A ∨ x ∈ B) ∧ 1 ≤ x ∧ (x = 1 ∨ x - 1 ∉ A ∧ x - 1 ∉ B) := by
  rw [isBottom_iff_union, Set.mem_union, Set.mem_union, not_or]
/-- Whenever `1 ∈ A`, `1` is a bottom endpoint of `A ∪ B`. -/
theorem isBottom_one {A B : Set ℕ} (h1 : 1 ∈ A) : isBottom A B 1 := ⟨Or.inl h1, le_rfl, Or.inl rfl⟩
/-- When `(A, B)` is odd-ended with `B ⊆ evenPosSet`, every bottom endpoint belongs to `A`. -/
theorem isBottom_mem_left {A B : Set ℕ} (hB : B ⊆ evenPosSet) (hOE : IsOddEnded A B) {x : ℕ}
    (hx : isBottom A B x) : x ∈ A := by
  rcases isBottom_iff_union.mp hx with ⟨hxAB, _, h1⟩
  refine hxAB.resolve_right fun hxB ↦ ?_
  have hev := (mem_evenPosSet_iff.mp (hB hxB)).1
  exact (h1.resolve_left fun h ↦ Nat.not_even_one (h ▸ hev)) (hOE x hxAB hev).1
/-- For `A ⊆ oddPosSet`, `B ⊆ evenPosSet`, `IsOddEnded A B` iff `∀ b ∈ B, b - 1 ∈ A ∧ b + 1 ∈ A`. -/
theorem isOddEnded_iff_even_pred_succ {A B : Set ℕ}
    (hA : A ⊆ oddPosSet) (hB : B ⊆ evenPosSet) :
    IsOddEnded A B ↔ ∀ b ∈ B, b - 1 ∈ A ∧ b + 1 ∈ A := by
  rw [isOddEnded_iff]; refine ⟨fun hOE b hb ↦ ?_, fun h n hn hev ↦ ?_⟩
  · rcases mem_evenPosSet_iff.mp (hB hb) with ⟨⟨k, rfl⟩, _⟩
    obtain ⟨hm, hp⟩ := hOE (k + k) (Or.inr hb) ⟨k, rfl⟩
    exact ⟨hm.resolve_right fun h' ↦ Nat.not_even_iff_odd.mpr ⟨k - 1, by omega⟩ (hB h').1,
      hp.resolve_right fun h' ↦ Nat.not_even_iff_odd.mpr ⟨k, by omega⟩ (hB h').1⟩
  · have hnB := hn.resolve_left fun hnA ↦ Nat.not_even_iff_odd.mpr (hA hnA) hev
    exact ⟨Or.inl (h n hnB).1, Or.inl (h n hnB).2⟩
/-- Characterization of `IsOddEnded A B` by oddness of endpoints of maximal intervals. -/
theorem isOddEnded_iff_maximalIntervals {A B : Set ℕ}
    (hA : A ⊆ oddPosSet) (hB : B ⊆ evenPosSet) :
    IsOddEnded A B ↔
      (∀ u v, u ≤ v → Set.Icc u v ⊆ A ∪ B → isBottom A B u → isTop A B v → Odd u ∧ Odd v) ∧
      (∀ u, Set.Ici u ⊆ A ∪ B → isBottom A B u → Odd u) := by
  have h0 : 0 ∉ A ∪ B := notMem_union_of_subset hA hB
  refine ⟨fun hOE ↦ ⟨fun u v _ _ hbot htop ↦
      ⟨hA (isBottom_mem_left hB hOE hbot), hA (isTop_mem_left hB hOE htop)⟩,
      fun u _ hbot ↦ hA (isBottom_mem_left hB hOE hbot)⟩, ?_⟩
  rintro ⟨hfin, hinf⟩ n hn hev; classical
  let S := (Finset.range (n + 1)).filter fun k ↦ ∀ j, k ≤ j → j ≤ n → j ∈ A ∪ B
  have hnS : n ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self n),
    fun j hnj hjn ↦ by rw [Nat.le_antisymm hjn hnj]; exact hn⟩
  let u := S.min' ⟨n, hnS⟩; have hu_mem := Finset.min'_mem S ⟨n, hnS⟩
  have hu_le : u ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hu_mem).1)
  have hu_Icc : Set.Icc u n ⊆ A ∪ B := fun j ⟨huj, hjn⟩ ↦ (Finset.mem_filter.mp hu_mem).2 j huj hjn
  have hu_pos : 1 ≤ u := by by_contra hlt; exact h0 (hu_Icc ⟨by omega, Nat.zero_le n⟩)
  have hu_pred : u - 1 ∉ A ∪ B := fun hup ↦ by
    have hmem : u - 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun j h1 h2 ↦
      (eq_or_lt_of_le h1).elim (fun h ↦ h ▸ hup) fun _ ↦ hu_Icc ⟨by omega, h2⟩⟩
    have hle := Finset.min'_le S (u - 1) hmem; change u ≤ u - 1 at hle; omega
  have hu_bot : isBottom A B u := ⟨hu_Icc ⟨le_rfl, hu_le⟩, hu_pos, Or.inr hu_pred⟩
  by_cases hIci : Set.Ici u ⊆ A ∪ B
  · have : u ≠ n := fun h ↦ Nat.not_even_iff_odd.mpr (h ▸ hinf u hIci hu_bot) hev
    exact ⟨hu_Icc ⟨Nat.le_sub_of_add_le (by omega), Nat.sub_le n 1⟩, hIci (show u ≤ n + 1 by omega)⟩
  · rw [Set.not_subset] at hIci; obtain ⟨m, hm_ge, hm_not⟩ := hIci
    have hm_gt : n < m := by by_contra hle; exact hm_not (hu_Icc ⟨hm_ge, by omega⟩)
    let p : ℕ → Prop := fun k ↦ n < k ∧ k ∉ A ∪ B
    let m' := Nat.find (⟨m, hm_gt, hm_not⟩ : ∃ k, p k)
    have hm'_spec : p m' := Nat.find_spec (⟨m, hm_gt, hm_not⟩ : ∃ k, p k)
    let v := m' - 1
    have hv_Icc : Set.Icc u v ⊆ A ∪ B := fun j ⟨huj, hjv⟩ ↦ (le_or_gt j n).elim
      (fun hjn ↦ hu_Icc ⟨huj, hjn⟩) fun hnj ↦ by
        by_contra hj_not; have hle := Nat.find_min' (⟨m, hm_gt, hm_not⟩ : ∃ k, p k) ⟨hnj, hj_not⟩
        change m' ≤ j at hle; omega
    obtain ⟨hu_odd, hv_odd⟩ := hfin u v (by omega) hv_Icc hu_bot
      ⟨hv_Icc ⟨by omega, le_rfl⟩, by rw [show v + 1 = m' by omega]; exact hm'_spec.2⟩
    have : u ≠ n := fun h ↦ Nat.not_even_iff_odd.mpr (h ▸ hu_odd) hev
    have : v ≠ n := fun h ↦ Nat.not_even_iff_odd.mpr (h ▸ hv_odd) hev
    exact ⟨hv_Icc ⟨by omega, by omega⟩, hv_Icc ⟨by omega, by omega⟩⟩

/-- `(A, B)` is `(b, r)`-*stretched odd-ended* when `stretchedEvenSet b r` elements are flanked. -/
def IsStretchedOddEnded (b r : ℕ) (A B : Set ℕ) : Prop :=
  ∀ x ∈ A ∪ B, x ∈ stretchedEvenSet b r → x - (r - 1) * b ∈ A ∪ B ∧ x + b ∈ A ∪ B
theorem isStretchedOddEnded_def (b r : ℕ) (A B : Set ℕ) : IsStretchedOddEnded b r A B =
    ∀ x ∈ A ∪ B, x ∈ stretchedEvenSet b r → x - (r - 1) * b ∈ A ∪ B ∧ x + b ∈ A ∪ B := rfl
theorem isStretchedOddEnded_iff {b r : ℕ} {A B : Set ℕ} : IsStretchedOddEnded b r A B ↔
    ∀ x ∈ A ∪ B, x ∈ stretchedEvenSet b r → x - (r - 1) * b ∈ A ∪ B ∧ x + b ∈ A ∪ B := Iff.rfl
/-- At `b = 1, r = 2`, `IsStretchedOddEnded 1 2 A B` agrees with `IsOddEnded A B` if `0 ∉ A ∪ B`. -/
theorem isStretchedOddEnded_one_two_iff {A B : Set ℕ} (h0 : 0 ∉ A ∪ B) :
    IsStretchedOddEnded 1 2 A B ↔ IsOddEnded A B := by
  rw [isStretchedOddEnded_iff, isOddEnded_iff, stretchedEvenSet_one_two]
  refine forall₂_congr fun x hx ↦ ?_
  have hxpos : 0 < x := Nat.pos_of_ne_zero fun h ↦ h0 (h ▸ hx); simp [hxpos]
/-- For `A ⊆ oddPosSet` and `B ⊆ evenPosSet`, `IsStretchedOddEnded 1 2 A B ↔ IsOddEnded A B`. -/
theorem isStretchedOddEnded_one_two_iff_of_subset {A B : Set ℕ}
    (hA : A ⊆ oddPosSet) (hB : B ⊆ evenPosSet) :
    IsStretchedOddEnded 1 2 A B ↔ IsOddEnded A B :=
  isStretchedOddEnded_one_two_iff (notMem_union_of_subset hA hB)
/-- Stretched odd-endedness iff `x - (r - 1) * b ∈ A ∧ x + b ∈ A` for all `x ∈ B`. -/
theorem isStretchedOddEnded_iff_even_pred_succ {b r : ℕ} (hb : 1 ≤ b) (hr : 2 ≤ r)
    {A B : Set ℕ} (hA : A ⊆ stretchedOddSet b r) (hB : B ⊆ stretchedEvenSet b r) :
    IsStretchedOddEnded b r A B ↔ ∀ x ∈ B, x - (r - 1) * b ∈ A ∧ x + b ∈ A := by
  have hdisj := disjoint_stretchedOddSet_stretchedEvenSet hb hr
  rw [isStretchedOddEnded_iff]; refine ⟨fun hOE x hxB ↦ ?_, fun h x hxAB hxE ↦ ?_⟩
  · obtain ⟨hm, hp⟩ := hOE x (Or.inr hxB) (hB hxB)
    rcases mem_stretchedEvenSet_iff.mp (hB hxB) with ⟨j, hj, rfl⟩
    have hmO : j * r * b - (r - 1) * b ∈ stretchedOddSet b r := by
      rw [← nStar_two_mul b r j, ← nStar_two_mul_sub_one b r j hj hr,
        show 2 * j - 1 = 2 * (j - 1) + 1 by omega, nStar_two_mul_add_one]; exact ⟨j - 1, rfl⟩
    have hpO : j * r * b + b ∈ stretchedOddSet b r := by
      rw [← nStar_two_mul b r j, ← nStar_two_mul_add_one_eq, nStar_two_mul_add_one]; exact ⟨j, rfl⟩
    exact ⟨hm.resolve_right fun h ↦ Set.disjoint_left.mp hdisj hmO (hB h),
      hp.resolve_right fun h ↦ Set.disjoint_left.mp hdisj hpO (hB h)⟩
  · have hxB := hxAB.resolve_left fun hxA ↦ Set.disjoint_left.mp hdisj (hA hxA) hxE
    exact ⟨Or.inl (h x hxB).1, Or.inl (h x hxB).2⟩
/-- Preimage of `A ⊆ stretchedOddSet b r` under `nStar b r` lies in `oddPosSet`. -/
theorem preimage_nStar_subset_oddPosSet {b r : ℕ} (hb : 1 ≤ b) (hr : 2 ≤ r)
    {A : Set ℕ} (hA : A ⊆ stretchedOddSet b r) : nStar b r ⁻¹' A ⊆ oddPosSet := by
  intro k hk; have hdisj := disjoint_stretchedOddSet_stretchedEvenSet hb hr
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | hodd
  · rcases eq_or_ne k 0 with rfl | _
    · have h0 : 0 ∈ stretchedOddSet b r := by simpa using hA hk
      exact absurd h0 (zero_notMem_stretchedOddSet hb)
    · have hkE : nStar b r k ∈ stretchedEvenSet b r :=
        ⟨j, by omega, by rw [show k = 2 * j by omega, nStar_two_mul]⟩
      exact absurd (hA hk) (Set.disjoint_right.mp hdisj hkE)
  · exact hodd
/-- Preimage of `B ⊆ stretchedEvenSet b r` under `nStar b r` lies in `evenPosSet`. -/
theorem preimage_nStar_subset_evenPosSet {b r : ℕ} (hb : 1 ≤ b) (hr : 2 ≤ r)
    {B : Set ℕ} (hB : B ⊆ stretchedEvenSet b r) : nStar b r ⁻¹' B ⊆ evenPosSet := by
  intro k hk; have hdisj := disjoint_stretchedOddSet_stretchedEvenSet hb hr
  rcases Nat.even_or_odd k with hev | ⟨j, rfl⟩
  · exact ⟨hev, Nat.pos_of_ne_zero fun hk0 ↦
      zero_notMem_stretchedEvenSet hb hr (by simpa [hk0] using hB hk)⟩
  · exact absurd (hB hk) (Set.disjoint_left.mp hdisj ⟨j, nStar_two_mul_add_one b r j⟩)
/-- Equivalence between `IsStretchedOddEnded b r A B` and `IsOddEnded` on `nStar b r` preimages. -/
theorem isStretchedOddEnded_iff_preimage_nStar {b r : ℕ} (hb : 1 ≤ b) (hr : 2 ≤ r)
    {A B : Set ℕ} (hA : A ⊆ stretchedOddSet b r) (hB : B ⊆ stretchedEvenSet b r) :
    IsStretchedOddEnded b r A B ↔ IsOddEnded (nStar b r ⁻¹' A) (nStar b r ⁻¹' B) := by
  have hApre := preimage_nStar_subset_oddPosSet hb hr hA
  have hBpre := preimage_nStar_subset_evenPosSet hb hr hB
  rw [isStretchedOddEnded_iff_even_pred_succ hb hr hA hB, isOddEnded_iff_even_pred_succ hApre hBpre]
  refine ⟨fun h k hkB ↦ ?_, fun h x hxB ↦ ?_⟩
  · rcases mem_evenPosSet_iff.mp (hBpre hkB) with ⟨⟨j, hj⟩, hkpos⟩
    have hkj : k = 2 * j := by omega
    subst hkj; obtain ⟨hm, hp⟩ := h (nStar b r (2 * j)) hkB
    exact ⟨by change nStar b r (2 * j - 1) ∈ A; rwa [nStar_two_mul_sub_one b r j (by omega) hr],
      by change nStar b r (2 * j + 1) ∈ A; rwa [nStar_two_mul_add_one_eq]⟩
  · rcases mem_stretchedEvenSet_iff.mp (hB hxB) with ⟨j, hj, rfl⟩
    obtain ⟨hm, hp⟩ := h (2 * j) (by change nStar b r (2 * j) ∈ B; rwa [nStar_two_mul])
    change nStar b r (2 * j - 1) ∈ A at hm; change nStar b r (2 * j + 1) ∈ A at hp
    rw [nStar_two_mul_sub_one b r j hj hr, nStar_two_mul] at hm
    rw [nStar_two_mul_add_one_eq b r j, nStar_two_mul] at hp; exact ⟨hm, hp⟩
/-- `x` is a `(b, r)`-*stretched top endpoint* if `x ∈ A ∪ B` and its successor is absent. -/
def IsStretchedTop (b r : ℕ) (A B : Set ℕ) (x : ℕ) : Prop :=
  x ∈ A ∪ B ∧ ((x ∈ stretchedOddSet b r ∧ x + (r - 1) * b ∉ A ∪ B) ∨
    (x ∈ stretchedEvenSet b r ∧ x + b ∉ A ∪ B))
theorem isStretchedTop_def (b r : ℕ) (A B : Set ℕ) (x : ℕ) :
    IsStretchedTop b r A B x = (x ∈ A ∪ B ∧ ((x ∈ stretchedOddSet b r ∧
      x + (r - 1) * b ∉ A ∪ B) ∨ (x ∈ stretchedEvenSet b r ∧ x + b ∉ A ∪ B))) := rfl
/-- Union-form characterization of `IsStretchedTop b r A B x`. -/
theorem isStretchedTop_iff_union {b r : ℕ} {A B : Set ℕ} {x : ℕ} :
    IsStretchedTop b r A B x ↔ x ∈ A ∪ B ∧ ((x ∈ stretchedOddSet b r ∧
      x + (r - 1) * b ∉ A ∪ B) ∨ (x ∈ stretchedEvenSet b r ∧ x + b ∉ A ∪ B)) := Iff.rfl
@[simp, grind =] theorem isStretchedTop_iff {b r : ℕ} {A B : Set ℕ} {x : ℕ} :
    IsStretchedTop b r A B x ↔ (x ∈ A ∨ x ∈ B) ∧
      (((∃ j : ℕ, x = (j * r + 1) * b) ∧ x + (r - 1) * b ∉ A ∧ x + (r - 1) * b ∉ B) ∨
        ((∃ j : ℕ, 1 ≤ j ∧ x = j * r * b) ∧ x + b ∉ A ∧ x + b ∉ B)) := by
  rw [isStretchedTop_iff_union, Set.mem_union, Set.mem_union, Set.mem_union, not_or, not_or]; rfl
/-- At `b = 1, r = 2`, `IsStretchedTop 1 2 A B x` agrees with `isTop A B x` for `1 ≤ x`. -/
theorem isStretchedTop_one_two_iff {A B : Set ℕ} {x : ℕ} (hx : 1 ≤ x) :
    IsStretchedTop 1 2 A B x ↔ isTop A B x := by
  rw [isStretchedTop_iff_union, isTop_iff_union, stretchedOddSet_one_two, stretchedEvenSet_one_two]
  simp only [Nat.reduceSub, mul_one, mem_oddPosSet_iff, mem_evenPosSet_iff]
  have hxpos : 0 < x := by omega
  rcases Nat.even_or_odd x with hev | hodd
  · simp [hev, Nat.not_odd_iff_even.mpr hev, hxpos]
  · simp [hodd, Nat.not_even_iff_odd.mpr hodd]
/-- For `A ⊆ oddPosSet` and `B ⊆ evenPosSet`, `IsStretchedTop 1 2 A B x ↔ isTop A B x`. -/
theorem isStretchedTop_one_two_iff_of_subset {A B : Set ℕ}
    (hA : A ⊆ oddPosSet) (hB : B ⊆ evenPosSet) (x : ℕ) :
    IsStretchedTop 1 2 A B x ↔ isTop A B x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [isStretchedTop_iff_union, isTop_iff_union, notMem_union_of_subset hA hB, false_and]
  · exact isStretchedTop_one_two_iff (Nat.pos_of_ne_zero hx)
private lemma nStar_even_mem {b r k j : ℕ} (hkj : k + 1 = 2 * j) :
    nStar b r (k + 1) ∈ stretchedEvenSet b r := ⟨j, by omega, by rw [hkj, nStar_two_mul]⟩
private lemma nStar_odd_mem {b r k j : ℕ} (hkj : k + 1 = 2 * j + 1) :
    nStar b r (k + 1) ∈ stretchedOddSet b r := ⟨j, by rw [hkj, nStar_two_mul_add_one]⟩
/-- Preimage transfer for `IsStretchedTop` along `nStar b r` (`1 ≤ b`, `2 ≤ r`, `0 ∉ A ∪ B`). -/
theorem isStretchedTop_nStar_iff {b r : ℕ} (hb : 1 ≤ b) (hr : 2 ≤ r) {A B : Set ℕ}
    (h0 : 0 ∉ A ∪ B) (k : ℕ) :
    IsStretchedTop b r A B (nStar b r k) ↔ isTop (nStar b r ⁻¹' A) (nStar b r ⁻¹' B) k := by
  simp only [isStretchedTop_iff_union, isTop_iff_union, Set.mem_union, Set.mem_preimage]
  have hdisj := disjoint_stretchedOddSet_stretchedEvenSet hb hr
  rcases k with _ | k
  · simp only [nStar_zero]; have h0' : ¬ (0 ∈ A ∨ 0 ∈ B) := h0; simp [h0']
  · rcases Nat.even_or_odd (k + 1) with ⟨j, hj⟩ | ⟨j, hj⟩
    · have hkj : k + 1 = 2 * j := by omega
      have hE := nStar_even_mem (b := b) (r := r) hkj
      simp [Set.disjoint_right.mp hdisj hE, hE, show nStar b r (k + 1) + b = nStar b r (k + 1 + 1)
        by rw [hkj, nStar_two_mul_add_one_eq]]
    · have hkj : k + 1 = 2 * j + 1 := by omega
      have hO := nStar_odd_mem (b := b) (r := r) hkj
      simp [hO, Set.disjoint_left.mp hdisj hO, show nStar b r (k + 1) + (r - 1) * b =
        nStar b r (k + 1 + 1) by rw [hkj, show 2 * j + 1 + 1 = 2 * j + 2 by ring,
          nStar_two_mul_add_two_eq b r j hr]]
/-- Every `(b, r)`-stretched top endpoint lies in `A` under stretched odd-endedness. -/
theorem isStretchedTop_mem_left {b r : ℕ} (hb : 1 ≤ b) (hr : 2 ≤ r)
    {A B : Set ℕ} (hB : B ⊆ stretchedEvenSet b r) (hOE : IsStretchedOddEnded b r A B)
    {x : ℕ} (hx : IsStretchedTop b r A B x) : x ∈ A := by
  have hdisj := disjoint_stretchedOddSet_stretchedEvenSet hb hr
  rcases isStretchedTop_iff_union.mp hx with ⟨hxAB, ⟨hxO, _⟩ | ⟨hxE, hxnot⟩⟩
  · exact hxAB.resolve_right fun hxB ↦ Set.disjoint_left.mp hdisj hxO (hB hxB)
  · exact False.elim (hxnot (hOE x hxAB hxE).2)
/-- `x` is a `(b, r)`-*stretched bottom endpoint* if `x ∈ A ∪ B` and `x = b` or prev absent. -/
def IsStretchedBottom (b r : ℕ) (A B : Set ℕ) (x : ℕ) : Prop :=
  x ∈ A ∪ B ∧ ((x ∈ stretchedOddSet b r ∧ (x = b ∨ x - b ∉ A ∪ B)) ∨
    (x ∈ stretchedEvenSet b r ∧ x - (r - 1) * b ∉ A ∪ B))
theorem isStretchedBottom_def (b r : ℕ) (A B : Set ℕ) (x : ℕ) :
    IsStretchedBottom b r A B x = (x ∈ A ∪ B ∧ ((x ∈ stretchedOddSet b r ∧
      (x = b ∨ x - b ∉ A ∪ B)) ∨ (x ∈ stretchedEvenSet b r ∧ x - (r - 1) * b ∉ A ∪ B))) := rfl
/-- Union-form characterization of `IsStretchedBottom b r A B x`. -/
theorem isStretchedBottom_iff_union {b r : ℕ} {A B : Set ℕ} {x : ℕ} :
    IsStretchedBottom b r A B x ↔ x ∈ A ∪ B ∧ ((x ∈ stretchedOddSet b r ∧
      (x = b ∨ x - b ∉ A ∪ B)) ∨ (x ∈ stretchedEvenSet b r ∧ x - (r - 1) * b ∉ A ∪ B)) := Iff.rfl
@[simp, grind =] theorem isStretchedBottom_iff {b r : ℕ} {A B : Set ℕ} {x : ℕ} :
    IsStretchedBottom b r A B x ↔ (x ∈ A ∨ x ∈ B) ∧
      (((∃ j : ℕ, x = (j * r + 1) * b) ∧ (x = b ∨ x - b ∉ A ∧ x - b ∉ B)) ∨
        ((∃ j : ℕ, 1 ≤ j ∧ x = j * r * b) ∧ x - (r - 1) * b ∉ A ∧ x - (r - 1) * b ∉ B)) := by
  rw [isStretchedBottom_iff_union, Set.mem_union, Set.mem_union, Set.mem_union, not_or, not_or]; rfl
/-- Whenever `b ∈ A`, `b` is a `(b, r)`-stretched bottom endpoint of `A ∪ B`. -/
theorem isStretchedBottom_self {b r : ℕ} {A B : Set ℕ} (hb : b ∈ A) :
    IsStretchedBottom b r A B b := ⟨Or.inl hb, Or.inl ⟨left_mem_stretchedOddSet b r, Or.inl rfl⟩⟩
/-- At `b = 1, r = 2`, `IsStretchedBottom 1 2 A B x` agrees with `isBottom A B x`. -/
theorem isStretchedBottom_one_two_iff {A B : Set ℕ} {x : ℕ} :
    IsStretchedBottom 1 2 A B x ↔ isBottom A B x := by
  rw [isStretchedBottom_iff_union, isBottom_iff_union, stretchedOddSet_one_two,
    stretchedEvenSet_one_two]
  simp only [Nat.reduceSub, mul_one, mem_oddPosSet_iff, mem_evenPosSet_iff]
  rcases Nat.eq_zero_or_pos x with rfl | hxpos
  · simp
  · have hx1 : 1 ≤ x := hxpos; rcases Nat.even_or_odd x with hev | hodd
    · have hne1 : x ≠ 1 := fun h ↦ Nat.not_even_one (h ▸ hev)
      simp [hxpos, hx1, hev, Nat.not_odd_iff_even.mpr hev, hne1]
    · simp [hx1, hodd, Nat.not_even_iff_odd.mpr hodd]
/-- Preimage transfer for `IsStretchedBottom` along `nStar b r` (`1 ≤ b`, `2 ≤ r`). -/
theorem isStretchedBottom_nStar_iff {b r : ℕ} (hb : 1 ≤ b) (hr : 2 ≤ r) (A B : Set ℕ) (k : ℕ) :
    IsStretchedBottom b r A B (nStar b r k) ↔ isBottom (nStar b r ⁻¹' A) (nStar b r ⁻¹' B) k := by
  simp only [isStretchedBottom_iff_union, isBottom_iff_union, Set.mem_union, Set.mem_preimage]
  have hdisj := disjoint_stretchedOddSet_stretchedEvenSet hb hr
  rcases k with _ | k
  · simp [nStar_zero, zero_notMem_stretchedOddSet hb, zero_notMem_stretchedEvenSet hb hr]
  · rcases Nat.even_or_odd (k + 1) with ⟨j, hj⟩ | ⟨j, hj⟩
    · have hkj : k + 1 = 2 * j := by omega
      have hE := nStar_even_mem (b := b) (r := r) hkj; have hne0 : k ≠ 0 := by omega
      simp [Set.disjoint_right.mp hdisj hE, hE, hne0, show nStar b r (k + 1) - (r - 1) * b =
        nStar b r k by rw [hkj, show k = 2 * j - 1 by omega,
          nStar_two_mul_sub_one b r j (by omega) hr]]
    · have hkj : k + 1 = 2 * j + 1 := by omega
      have hO := nStar_odd_mem (b := b) (r := r) hkj
      have hEqb : nStar b r (k + 1) = b ↔ k = 0 := by
        rw [hkj, nStar_two_mul_add_one]
        refine ⟨fun hEq ↦ ?_, fun _ ↦ by simp [show j = 0 by omega]⟩
        have h1 : j * r + 1 = 1 := by
          have := congrArg (· / b) hEq; rwa [Nat.mul_div_cancel _ hb, Nat.div_self hb] at this
        have hj0 : j = 0 := by nlinarith
        omega
      simp [hO, Set.disjoint_left.mp hdisj hO, hEqb, show nStar b r (k + 1) - b = nStar b r k by
        rw [hkj, show k = 2 * j by omega, nStar_two_mul_eq_sub]]
/-- Every `(b, r)`-stretched bottom endpoint lies in `A` under stretched odd-endedness. -/
theorem isStretchedBottom_mem_left {b r : ℕ} (hb : 1 ≤ b) (hr : 2 ≤ r)
    {A B : Set ℕ} (hB : B ⊆ stretchedEvenSet b r) (hOE : IsStretchedOddEnded b r A B)
    {x : ℕ} (hx : IsStretchedBottom b r A B x) : x ∈ A := by
  have hdisj := disjoint_stretchedOddSet_stretchedEvenSet hb hr
  rcases isStretchedBottom_iff_union.mp hx with ⟨hxAB, ⟨hxO, _⟩ | ⟨hxE, hxnot⟩⟩
  · exact hxAB.resolve_right fun hxB ↦ Set.disjoint_left.mp hdisj hxO (hB hxB)
  · exact False.elim (hxnot (hOE x hxAB hxE).1)
end IntervalEndpoints

/-! ### Signed Ordered Set Partitions and Exponential Generating Series Bridge -/
section SignedPartitions

/-- The number of blocks in `P : OrderedSetPartition s` whose cardinality belongs to `B`. -/
noncomputable def negBlockCount (B : Set ℕ) {α : Type*} [DecidableEq α] {s : Finset α}
    (P : OrderedSetPartition s) : ℕ := by
  classical
  exact (P.blocks.filter fun C ↦ C.card ∈ B).length
theorem negBlockCount_def (B : Set ℕ) {α : Type*} [DecidableEq α] {s : Finset α}
    (P : OrderedSetPartition s) : negBlockCount B P = by
      classical
      exact (P.blocks.filter fun C ↦ C.card ∈ B).length := rfl
private lemma length_filter_card_singleton {α : Type*} (B : Set ℕ) (C : Finset α) :
    ([C].filter fun D ↦ @decide (D.card ∈ B) (Classical.propDecidable _)).length =
      by classical exact if C.card ∈ B then 1 else 0 := by
  classical
  by_cases h : C.card ∈ B <;> simp [h]
/-- Unfolding of `negBlockCount` in terms of `P.blockSizes` under any `[DecidablePred]`. -/
theorem negBlockCount_eq_length_filter_blockSizes (B : Set ℕ) [DecidablePred (· ∈ B)]
    {α : Type*} [DecidableEq α] {s : Finset α} (P : OrderedSetPartition s) :
    negBlockCount B P = (P.blockSizes.filter fun k ↦ k ∈ B).length := by
  rw [negBlockCount_def, OrderedSetPartition.blockSizes_def]; classical
  induction P.blocks with
  | nil => simp
  | cons C rest ih => by_cases hC : C.card ∈ B <;> simp [hC, ih]
/-- `negBlockCount B P = 0` holds iff no block of `P` has size in `B`. -/
theorem negBlockCount_eq_zero_iff (B : Set ℕ) {α : Type*} [DecidableEq α] {s : Finset α}
    (P : OrderedSetPartition s) : negBlockCount B P = 0 ↔ ∀ C ∈ P.blocks, C.card ∉ B := by
  rw [negBlockCount_def, List.length_eq_zero_iff, List.filter_eq_nil_iff]; simp
/-- If `Disjoint A B` and every block of `P` has size in `A`, then `negBlockCount B P = 0`. -/
theorem negBlockCount_eq_zero_of_disjoint {A B : Set ℕ} (hAB : Disjoint A B)
    {α : Type*} [DecidableEq α] {s : Finset α} {P : OrderedSetPartition s}
    (hP : ∀ C ∈ P.blocks, C.card ∈ A) : negBlockCount B P = 0 :=
  (negBlockCount_eq_zero_iff B P).mpr fun C hC ↦ Set.disjoint_left.mp hAB (hP C hC)
@[simp, grind =] theorem negBlockCount_empty (B : Set ℕ) {α : Type*} [DecidableEq α] :
    negBlockCount B (OrderedSetPartition.empty : OrderedSetPartition (∅ : Finset α)) = 0 := by
  simp [negBlockCount_def]
@[simp, grind =] theorem negBlockCount_singleton (B : Set ℕ) {α : Type*} [DecidableEq α]
    (a : α) : negBlockCount B (OrderedSetPartition.singleton a) = by
      classical
      exact if 1 ∈ B then 1 else 0 := by
  rw [negBlockCount_def, OrderedSetPartition.blocks_singleton]; classical
  by_cases h1 : 1 ∈ B <;> simp [h1]
@[simp, grind =] theorem negBlockCount_cast (B : Set ℕ) {α : Type*} [DecidableEq α]
    {s t : Finset α} (h : s = t) (P : OrderedSetPartition s) :
    negBlockCount B (P.cast h) = negBlockCount B P := by simp [negBlockCount_def]
@[simp, grind =] theorem negBlockCount_snoc (B : Set ℕ) {α : Type*} [DecidableEq α]
    {s C : Finset α} (P : OrderedSetPartition s) (hC : C.Nonempty) (hdisj : Disjoint s C) :
    negBlockCount B (P.snoc hC hdisj) = negBlockCount B P + by
      classical
      exact if C.card ∈ B then 1 else 0 := by
  rw [negBlockCount_def, negBlockCount_def, OrderedSetPartition.blocks_snoc, List.filter_append,
    List.length_append, length_filter_card_singleton]
@[simp, grind =] theorem negBlockCount_cons (B : Set ℕ) {α : Type*} [DecidableEq α]
    {s C : Finset α} (hCne : C.Nonempty) (hCsub : C ⊆ s) (Q : OrderedSetPartition (s \ C)) :
    negBlockCount B (OrderedSetPartition.cons hCne hCsub Q) = (by
      classical
      exact if C.card ∈ B then 1 else 0) + negBlockCount B Q := by
  rw [negBlockCount_def, negBlockCount_def, OrderedSetPartition.blocks_cons]; classical
  by_cases hCB : C.card ∈ B <;> simp [hCB, add_comm]
/-- Additive decomposition of `negBlockCount` with `OrderedSetPartition.dropLast`. -/
theorem negBlockCount_dropLast_add (B : Set ℕ) {α : Type*} [DecidableEq α] {s : Finset α}
    (P : OrderedSetPartition s) (hne : P.blocks ≠ []) :
    negBlockCount B (P.dropLast hne) + (by
      classical
      exact if (P.blocks.getLast hne).card ∈ B then 1 else 0) = negBlockCount B P := by
  rw [negBlockCount_def, negBlockCount_def, OrderedSetPartition.blocks_dropLast]
  conv_rhs => rw [← List.dropLast_append_getLast hne]
  rw [List.filter_append, List.length_append, length_filter_card_singleton]
@[simp, grind =] theorem negBlockCount_dropLast (B : Set ℕ) {α : Type*} [DecidableEq α]
    {s : Finset α} (P : OrderedSetPartition s) (hne : P.blocks ≠ []) :
    negBlockCount B (P.dropLast hne) = negBlockCount B P - by
      classical
      exact if (P.blocks.getLast hne).card ∈ B then 1 else 0 := by
  have h := negBlockCount_dropLast_add B P hne; omega
@[simp, grind =] theorem negBlockCount_transport (B : Set ℕ) {α β : Type*}
    [DecidableEq α] [DecidableEq β] {s : Finset α} {t : Finset β}
    (e : s ≃ t) (P : OrderedSetPartition s) :
    negBlockCount B (OrderedSetPartition.transport e P) = negBlockCount B P := by
  classical
  rw [negBlockCount_eq_length_filter_blockSizes, negBlockCount_eq_length_filter_blockSizes,
    OrderedSetPartition.blockSizes_transport]
@[simp, grind =] theorem negBlockCount_mergeLast (B : Set ℕ) {α : Type*} [DecidableEq α]
    {s : Finset α} (P : OrderedSetPartition s) (h₂ : 2 ≤ P.blocks.length) :
    negBlockCount B (P.mergeLast h₂) = by
      classical
      exact negBlockCount B P - (if (P.blocks.dropLast.getLast
            (P.dropLast_blocks_ne_nil_of_two_le h₂)).card ∈ B then 1 else 0) -
          (if (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)).card ∈ B then 1 else 0) +
          (if (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂)).card +
            (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)).card ∈ B then 1 else 0) := by
  classical
  let hne := P.blocks_ne_nil_of_two_le h₂; let hQne := P.dropLast_blocks_ne_nil_of_two_le h₂
  let L₁ := P.blocks.getLast hne; let L₂ := P.blocks.dropLast.getLast hQne
  have h1 : P.blocks = P.blocks.dropLast ++ [L₁] := (List.dropLast_append_getLast hne).symm
  have h2 : P.blocks.dropLast = P.blocks.dropLast.dropLast ++ [L₂] :=
    (List.dropLast_append_getLast hQne).symm
  have hpw := P.pairwise_disjoint; rw [h1, h2, List.pairwise_append] at hpw
  have hcardU := Finset.card_union_of_disjoint (hpw.2.2 L₂ (by simp) L₁ (by simp))
  have hP : negBlockCount B P = (P.blocks.dropLast.dropLast.filter fun C ↦ C.card ∈ B).length +
      (if L₂.card ∈ B then 1 else 0) + (if L₁.card ∈ B then 1 else 0) := by
    rw [negBlockCount_def]; conv_lhs => rw [h1, h2]
    simp only [List.filter_append, List.length_append, length_filter_card_singleton]
  have hm : negBlockCount B (P.mergeLast h₂) = (P.blocks.dropLast.dropLast.filter
      fun C ↦ C.card ∈ B).length + (if L₂.card + L₁.card ∈ B then 1 else 0) := by
    rw [negBlockCount_def, P.blocks_mergeLast h₂, List.filter_append, List.length_append,
      length_filter_card_singleton, hcardU]
  change negBlockCount B (P.mergeLast h₂) = negBlockCount B P - (if L₂.card ∈ B then 1 else 0) -
    (if L₁.card ∈ B then 1 else 0) + (if L₂.card + L₁.card ∈ B then 1 else 0); omega
@[simp, grind =] theorem negBlockCount_splitLast {α : Type*} [LinearOrder α] (B : Set ℕ)
    {s : Finset α} (P : OrderedSetPartition s) (hne : P.blocks ≠ [])
    (hcard : 2 ≤ (P.blocks.getLast hne).card) : negBlockCount B (P.splitLast hne hcard) = by
      classical
      exact negBlockCount B P - (if (P.blocks.getLast hne).card ∈ B then 1 else 0) +
          (if (P.blocks.getLast hne).card - 1 ∈ B then 1 else 0) + (if 1 ∈ B then 1 else 0) := by
  classical
  let L := P.blocks.getLast hne; let m := L.max' (P.nonempty_mem L (List.getLast_mem hne))
  have herase : (L.erase m).card = L.card - 1 := Finset.card_erase_of_mem (Finset.max'_mem L _)
  have hP : negBlockCount B P = negBlockCount B (P.dropLast hne) + (if L.card ∈ B then 1 else 0) :=
    (negBlockCount_dropLast_add B P hne).symm
  have hsp : negBlockCount B (P.splitLast hne hcard) = negBlockCount B (P.dropLast hne) +
      (if L.card - 1 ∈ B then 1 else 0) + (if 1 ∈ B then 1 else 0) := by
    rw [negBlockCount_def, negBlockCount_def, P.blocks_splitLast hne hcard,
      OrderedSetPartition.blocks_dropLast]
    change (List.filter _ (P.blocks.dropLast ++ ([L.erase m] ++ [{m}]))).length = _
    simp only [List.filter_append, List.length_append, length_filter_card_singleton, herase,
      Finset.card_singleton, add_assoc]
  change negBlockCount B (P.splitLast hne hcard) = negBlockCount B P -
    (if L.card ∈ B then 1 else 0) + (if L.card - 1 ∈ B then 1 else 0) + (if 1 ∈ B then 1 else 0)
  omega
/-- The finite set of ordered set partitions of `s` whose block sizes all belong to `A ∪ B`. -/
noncomputable def validPartitions (s : Finset ℕ) (A B : Set ℕ) :
    Finset (OrderedSetPartition s) := by
  classical
  exact Finset.univ.filter fun P ↦ ∀ C ∈ P.blocks, C.card ∈ A ∪ B
theorem validPartitions_def (s : Finset ℕ) (A B : Set ℕ) : validPartitions s A B = by
    classical
    exact Finset.univ.filter fun P ↦ ∀ C ∈ P.blocks, C.card ∈ A ∪ B := rfl
@[simp, grind =] theorem mem_validPartitions_iff {s : Finset ℕ} {A B : Set ℕ}
    {P : OrderedSetPartition s} :
    P ∈ validPartitions s A B ↔ ∀ C ∈ P.blocks, C.card ∈ A ∨ C.card ∈ B := by
  rw [validPartitions_def]; classical
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_union]
/-- Casting an ordered set partition along `s = t` preserves membership in `validPartitions`. -/
theorem cast_mem_validPartitions_iff {s t : Finset ℕ} (h : s = t) (A B : Set ℕ)
    (P : OrderedSetPartition s) : P.cast h ∈ validPartitions t A B ↔ P ∈ validPartitions s A B := by
  simp [mem_validPartitions_iff]
/-- Casting `validPartitions s A B` along `h : s = t` yields `validPartitions t A B`. -/
theorem validPartitions_cast {s t : Finset ℕ} (h : s = t) (A B : Set ℕ) :
    (validPartitions s A B).image (OrderedSetPartition.cast h) = validPartitions t A B := by
  subst h; ext P; simp
/-- Transporting an ordered set partition along `e : s ≃ t` preserves membership in
`validPartitions`. -/
theorem transport_mem_validPartitions_iff {s t : Finset ℕ} (e : s ≃ t)
    (A B : Set ℕ) (P : OrderedSetPartition s) :
    OrderedSetPartition.transport e P ∈ validPartitions t A B ↔ P ∈ validPartitions s A B := by
  simp only [mem_validPartitions_iff, OrderedSetPartition.blocks_transport, List.mem_map]
  refine ⟨fun h C hC ↦ ?_, fun h D ⟨C, hC, hEq⟩ ↦ ?_⟩
  · have hc := h (OrderedSetPartition.mapBlock e C) ⟨C, hC, rfl⟩
    rwa [OrderedSetPartition.card_mapBlock_of_subset e (P.blocks_subset hC)] at hc
  · rw [← hEq, OrderedSetPartition.card_mapBlock_of_subset e (P.blocks_subset hC)]; exact h C hC
/-- Positive-sign partitions of `s` with block sizes in `A ∪ B` and even `negBlockCount B P`. -/
noncomputable def posPartitions (s : Finset ℕ) (A B : Set ℕ) :
    Finset (OrderedSetPartition s) := by
  classical
  exact (validPartitions s A B).filter fun P ↦ Even (negBlockCount B P)
theorem posPartitions_def (s : Finset ℕ) (A B : Set ℕ) : posPartitions s A B = by
    classical
    exact (validPartitions s A B).filter fun P ↦ Even (negBlockCount B P) := rfl
@[simp, grind =] theorem mem_posPartitions_iff {s : Finset ℕ} {A B : Set ℕ}
    {P : OrderedSetPartition s} : P ∈ posPartitions s A B ↔
      (∀ C ∈ P.blocks, C.card ∈ A ∨ C.card ∈ B) ∧ Even (negBlockCount B P) := by
  rw [posPartitions_def]
  classical
  simp only [Finset.mem_filter, mem_validPartitions_iff]
/-- Negative-sign partitions of `s` with block sizes in `A ∪ B` and odd `negBlockCount B P`. -/
noncomputable def negPartitions (s : Finset ℕ) (A B : Set ℕ) :
    Finset (OrderedSetPartition s) := by
  classical
  exact (validPartitions s A B).filter fun P ↦ Odd (negBlockCount B P)
theorem negPartitions_def (s : Finset ℕ) (A B : Set ℕ) : negPartitions s A B = by
    classical
    exact (validPartitions s A B).filter fun P ↦ Odd (negBlockCount B P) := rfl
@[simp, grind =] theorem mem_negPartitions_iff {s : Finset ℕ} {A B : Set ℕ}
    {P : OrderedSetPartition s} : P ∈ negPartitions s A B ↔
      (∀ C ∈ P.blocks, C.card ∈ A ∨ C.card ∈ B) ∧ Odd (negBlockCount B P) := by
  rw [negPartitions_def]
  classical
  simp only [Finset.mem_filter, mem_validPartitions_iff]
/-- `posPartitions s A B` and `negPartitions s A B` are disjoint. -/
theorem disjoint_posPartitions_negPartitions (s : Finset ℕ) (A B : Set ℕ) :
    Disjoint (posPartitions s A B) (negPartitions s A B) := by
  rw [Finset.disjoint_left]; intro P hPpos hPneg
  exact Nat.not_odd_iff_even.mpr
    (mem_posPartitions_iff.mp hPpos).2 (mem_negPartitions_iff.mp hPneg).2
/-- The union of `posPartitions s A B` and `negPartitions s A B` equals `validPartitions s A B`. -/
theorem posPartitions_union_negPartitions (s : Finset ℕ) (A B : Set ℕ) :
    posPartitions s A B ∪ negPartitions s A B = validPartitions s A B := by
  ext P; simp only [Finset.mem_union, mem_posPartitions_iff, mem_negPartitions_iff,
    mem_validPartitions_iff]
  refine ⟨fun h ↦ h.elim And.left And.left, fun h ↦ ?_⟩
  rcases Nat.even_or_odd (negBlockCount B P) with hev | hodd
  · exact Or.inl ⟨h, hev⟩
  · exact Or.inr ⟨h, hodd⟩
private lemma neg_one_pow_length_mul_prod_map {F : Type*} [CommRing F] (f : Finset ℕ → F) :
    ∀ L : List (Finset ℕ),
      (-1 : F) ^ L.length * (L.map f).prod = (L.map fun C ↦ (-1 : F) * f C).prod
  | [] => by simp
  | C :: rest => by
    simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ']
    linear_combination (-1 : F) * f C * neg_one_pow_length_mul_prod_map f rest
private lemma prod_map_neg_one_ite {F : Type*} [CommRing F] (p : Finset ℕ → Prop)
    [DecidablePred p] :
    ∀ L : List (Finset ℕ),
      (L.map fun C ↦ if p C then (-1 : F) else 1).prod = (-1 : F) ^ (L.filter p).length
  | [] => by simp
  | C :: rest => by by_cases hC : p C <;> simp [hC, prod_map_neg_one_ite p rest, pow_succ']
/-- **Exponential generating reciprocal bridge** (since `thinnedExp` ignores `0` and
`OrderedSetPartition` blocks are nonempty, `Disjoint A B` suffices without `0 ∉ A ∪ B`). -/
theorem factorial_mul_coeff_invOfUnit_thinnedExp_eq_sub
    {F : Type*} [CommRing F] [Algebra ℚ F] {A B : Set ℕ}
    (hAB : Disjoint A B) (s : Finset ℕ) {n : ℕ} (hs : s.card = n) :
    (n.factorial : F) *
        PowerSeries.coeff n (PowerSeries.invOfUnit (PowerSeries.thinnedExp F A B) 1) =
      ((posPartitions s A B).card : F) - ((negPartitions s A B).card : F) := by
  classical
  let y : ℕ → F := fun k ↦ (if k ∈ A then (-1 : F) else 0) + (if k ∈ B then 1 else 0)
  rw [PowerSeries.thinnedExp_eq_egf F A B, Combinatorics.coeff_invOfUnit_egf_eq_sum y s hs]
  have hterm (P : OrderedSetPartition s) :
      (-1 : F) ^ P.blocks.length * (P.blockSizes.map y).prod =
        if P ∈ posPartitions s A B then (1 : F)
        else if P ∈ negPartitions s A B then (-1 : F) else 0 := by
    rw [OrderedSetPartition.blockSizes_def, List.map_map, Function.comp_def,
      neg_one_pow_length_mul_prod_map (fun C ↦ y C.card) P.blocks]
    by_cases hval : P ∈ validPartitions s A B
    · have hmap : (P.blocks.map fun C ↦ (-1 : F) * y C.card) =
          P.blocks.map fun C ↦ if C.card ∈ B then (-1 : F) else 1 := by
        refine List.map_congr_left fun C hC ↦ ?_
        by_cases hCB : C.card ∈ B
        · simp [y, Set.disjoint_right.mp hAB hCB, hCB]
        · simp [y, (mem_validPartitions_iff.mp hval C hC).resolve_right hCB, hCB]
      rw [hmap, prod_map_neg_one_ite (fun C ↦ C.card ∈ B) P.blocks, ← negBlockCount_def B P]
      rcases Nat.even_or_odd (negBlockCount B P) with hev | hodd
      · rw [ite_eq_left (mem_posPartitions_iff.mpr ⟨mem_validPartitions_iff.mp hval, hev⟩),
          hev.neg_one_pow]
      · have hnegP := mem_negPartitions_iff.mpr ⟨mem_validPartitions_iff.mp hval, hodd⟩
        rw [ite_eq_right (Finset.disjoint_right.mp (disjoint_posPartitions_negPartitions s A B)
          hnegP), ite_eq_left hnegP, hodd.neg_one_pow]
    · have hnposP : P ∉ posPartitions s A B :=
        fun h ↦ hval (mem_validPartitions_iff.mpr (mem_posPartitions_iff.mp h).1)
      have hnnegP : P ∉ negPartitions s A B :=
        fun h ↦ hval (mem_validPartitions_iff.mpr (mem_negPartitions_iff.mp h).1)
      rw [ite_eq_right hnposP, ite_eq_right hnnegP]
      rw [mem_validPartitions_iff, not_forall] at hval
      rcases hval with ⟨C, hC⟩; rw [not_imp] at hC
      exact List.prod_eq_zero (List.mem_map.mpr ⟨C, hC.1, by
        have hCA : C.card ∉ A := fun h ↦ hC.2 (Or.inl h)
        have hCB : C.card ∉ B := fun h ↦ hC.2 (Or.inr h)
        simp [y, hCA, hCB]⟩)
  simp_rw [hterm]
  have hsum : (∑ P : OrderedSetPartition s, if P ∈ posPartitions s A B then (1 : F)
        else if P ∈ negPartitions s A B then (-1 : F) else 0) =
      ∑ P ∈ posPartitions s A B ∪ negPartitions s A B,
        if P ∈ posPartitions s A B then (1 : F) else (-1 : F) := by
    symm
    rw [← Finset.filter_univ_mem (posPartitions s A B ∪ negPartitions s A B), Finset.sum_filter]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    by_cases h1 : P ∈ posPartitions s A B <;> by_cases h2 : P ∈ negPartitions s A B <;>
      simp [h1, h2]
  rw [hsum, Finset.sum_union (disjoint_posPartitions_negPartitions s A B),
    Finset.sum_congr rfl (fun P hP ↦ ite_eq_left hP),
    Finset.sum_congr rfl (fun P hP ↦ ite_eq_right
      (Finset.disjoint_right.mp (disjoint_posPartitions_negPartitions s A B) hP)),
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_neg_one,
    sub_eq_add_neg]
private lemma card_pos_neg_eq_fixed_add {s : Finset ℕ} {A B : Set ℕ}
    {τ : OrderedSetPartition s → OrderedSetPartition s}
    (hmem : ∀ P ∈ validPartitions s A B, τ P ∈ validPartitions s A B)
    (hinv : ∀ P ∈ validPartitions s A B, τ (τ P) = P)
    (hsign : ∀ P ∈ validPartitions s A B, τ P ≠ P →
      (Even (negBlockCount B P) ↔ Odd (negBlockCount B (τ P)))) :
    (posPartitions s A B).card + ((negPartitions s A B).filter fun P ↦ τ P = P).card =
      (negPartitions s A B).card + ((posPartitions s A B).filter fun P ↦ τ P = P).card := by
  have hbij : ((posPartitions s A B).filter fun P ↦ ¬ (τ P = P)).card =
      ((negPartitions s A B).filter fun P ↦ ¬ (τ P = P)).card := by
    refine Finset.card_bij (fun P _ ↦ τ P) ?_ ?_ ?_
    · intro P hP; rcases Finset.mem_filter.mp hP with ⟨hPpos, hPne⟩
      have hPv := mem_validPartitions_iff.mpr (mem_posPartitions_iff.mp hPpos).1
      exact Finset.mem_filter.mpr ⟨mem_negPartitions_iff.mpr ⟨mem_validPartitions_iff.mp
        (hmem P hPv), (hsign P hPv hPne).mp (mem_posPartitions_iff.mp hPpos).2⟩,
        by rw [hinv P hPv]; exact Ne.symm hPne⟩
    · intro P₁ hP₁ P₂ hP₂ hEq
      have h1 := mem_validPartitions_iff.mpr
        (mem_posPartitions_iff.mp (Finset.mem_filter.mp hP₁).1).1
      have h2 := mem_validPartitions_iff.mpr
        (mem_posPartitions_iff.mp (Finset.mem_filter.mp hP₂).1).1
      rw [← hinv P₁ h1, ← hinv P₂ h2, hEq]
    · intro Q hQ; rcases Finset.mem_filter.mp hQ with ⟨hQneg, hQne⟩
      have hQv := mem_validPartitions_iff.mpr (mem_negPartitions_iff.mp hQneg).1
      have hτev : Even (negBlockCount B (τ Q)) := by
        by_contra hnot
        exact Nat.not_odd_iff_even.mpr ((hsign Q hQv hQne).mpr (Nat.not_even_iff_odd.mp hnot))
          (mem_negPartitions_iff.mp hQneg).2
      exact ⟨τ Q, Finset.mem_filter.mpr ⟨mem_posPartitions_iff.mpr ⟨mem_validPartitions_iff.mp
        (hmem Q hQv), hτev⟩, by rw [hinv Q hQv]; exact Ne.symm hQne⟩, hinv Q hQv⟩
  have h1 := Finset.card_filter_add_card_filter_not (s := posPartitions s A B) (fun P ↦ τ P = P)
  have h2 := Finset.card_filter_add_card_filter_not (s := negPartitions s A B) (fun P ↦ τ P = P)
  omega
/-- **Sign-reversing involution signed fixed-point identity** over any ring `R`. -/
theorem card_posPartitions_sub_card_negPartitions_eq_sub_fixed {R : Type*} [Ring R]
    {s : Finset ℕ} {A B : Set ℕ} (τ : OrderedSetPartition s → OrderedSetPartition s)
    (hmem : ∀ P ∈ validPartitions s A B, τ P ∈ validPartitions s A B)
    (hinv : ∀ P ∈ validPartitions s A B, τ (τ P) = P)
    (hsign : ∀ P ∈ validPartitions s A B, τ P ≠ P →
      (Even (negBlockCount B P) ↔ Odd (negBlockCount B (τ P)))) :
    ((posPartitions s A B).card : R) - ((negPartitions s A B).card : R) =
      (((posPartitions s A B).filter fun P ↦ τ P = P).card : R) -
        (((negPartitions s A B).filter fun P ↦ τ P = P).card : R) := by
  have hR := congrArg (Nat.cast : ℕ → R) (card_pos_neg_eq_fixed_add hmem hinv hsign)
  push_cast at hR; rw [add_comm ((negPartitions s A B).card : R) _] at hR
  exact sub_eq_sub_iff_add_eq_add.mpr hR
/-- **Sign-reversing involution positive fixed-point identity** when fixed points are positive. -/
theorem card_posPartitions_sub_card_negPartitions_eq_card_fixedPos {R : Type*} [Ring R]
    {s : Finset ℕ} {A B : Set ℕ} (τ : OrderedSetPartition s → OrderedSetPartition s)
    (hmem : ∀ P ∈ validPartitions s A B, τ P ∈ validPartitions s A B)
    (hinv : ∀ P ∈ validPartitions s A B, τ (τ P) = P)
    (hsign : ∀ P ∈ validPartitions s A B, τ P ≠ P →
      (Even (negBlockCount B P) ↔ Odd (negBlockCount B (τ P))))
    (hfix : ∀ P ∈ validPartitions s A B, τ P = P → Even (negBlockCount B P)) :
    ((posPartitions s A B).card : R) - ((negPartitions s A B).card : R) =
      (((validPartitions s A B).filter fun P ↦ τ P = P).card : R) := by
  have hneg_empty : (negPartitions s A B).filter (fun P ↦ τ P = P) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro P hP hfixP
    exact Nat.not_odd_iff_even.mpr (hfix P (mem_validPartitions_iff.mpr
      (mem_negPartitions_iff.mp hP).1) hfixP) (mem_negPartitions_iff.mp hP).2
  have hpos_eq : (posPartitions s A B).filter (fun P ↦ τ P = P) =
      (validPartitions s A B).filter (fun P ↦ τ P = P) := by
    ext P; simp only [Finset.mem_filter, mem_posPartitions_iff, mem_validPartitions_iff]
    exact ⟨fun ⟨⟨hPval, _⟩, hτ⟩ ↦ ⟨hPval, hτ⟩,
      fun ⟨hPval, hτ⟩ ↦ ⟨⟨hPval, hfix P (mem_validPartitions_iff.mpr hPval) hτ⟩, hτ⟩⟩
  rw [card_posPartitions_sub_card_negPartitions_eq_sub_fixed τ hmem hinv hsign,
    hneg_empty, hpos_eq, Finset.card_empty, Nat.cast_zero, sub_zero]
/-- **Combined EGF coefficient and positive fixed-point count** over any `ℚ`-algebra `F`. -/
theorem factorial_mul_coeff_invOfUnit_thinnedExp_eq_card_fixedPos
    {F : Type*} [CommRing F] [Algebra ℚ F] {A B : Set ℕ}
    (hAB : Disjoint A B) (s : Finset ℕ) {n : ℕ} (hs : s.card = n)
    (τ : OrderedSetPartition s → OrderedSetPartition s)
    (hmem : ∀ P ∈ validPartitions s A B, τ P ∈ validPartitions s A B)
    (hinv : ∀ P ∈ validPartitions s A B, τ (τ P) = P)
    (hsign : ∀ P ∈ validPartitions s A B, τ P ≠ P →
      (Even (negBlockCount B P) ↔ Odd (negBlockCount B (τ P))))
    (hfix : ∀ P ∈ validPartitions s A B, τ P = P → Even (negBlockCount B P)) :
    (n.factorial : F) *
        PowerSeries.coeff n (PowerSeries.invOfUnit (PowerSeries.thinnedExp F A B) 1) =
      (((validPartitions s A B).filter fun P ↦ τ P = P).card : F) := by
  rw [factorial_mul_coeff_invOfUnit_thinnedExp_eq_sub hAB s hs,
    card_posPartitions_sub_card_negPartitions_eq_card_fixedPos τ hmem hinv hsign hfix]
end SignedPartitions

/-! ### Order Transport, Underlying Permutations, and Increasing Runs -/
section PermutationsAndRuns
/-- Canonical order isomorphism from `s : Finset ℕ` of cardinality `m` onto `Finset.Icc 1 m`. -/
def orderIsoToIcc {s : Finset ℕ} {m : ℕ} (hs : s.card = m) : s ≃o Finset.Icc 1 m :=
  (s.orderIsoOfFin hs).symm.trans ((Finset.Icc 1 m).orderIsoOfFin (by rw [Nat.card_Icc]; omega))
/-- Transport along `orderIsoToIcc hs` maps `P.sortedUnderlying` entrywise by `orderIsoToIcc hs`. -/
theorem transport_orderIsoToIcc_sortedUnderlying {s : Finset ℕ} {m : ℕ} (hs : s.card = m)
    (P : OrderedSetPartition s) :
    (OrderedSetPartition.transport (orderIsoToIcc hs).toEquiv P).sortedUnderlying =
      P.sortedUnderlying.pmap (fun a ha ↦ ((orderIsoToIcc hs) ⟨a, ha⟩).1)
        (fun _ ha ↦ P.mem_sortedUnderlying_iff.mp ha) :=
  OrderedSetPartition.sortedUnderlying_transport_orderIso (orderIsoToIcc hs) P
/-- Transporting back along `(orderIsoToIcc hs).symm` preserves `sortedUnderlying` equality. -/
theorem sortedUnderlying_transport_orderIsoToIcc_symm {s : Finset ℕ} {m : ℕ} (hs : s.card = m)
    {P : OrderedSetPartition s} {Q : OrderedSetPartition (Finset.Icc 1 m)}
    (h : Q.sortedUnderlying =
      (OrderedSetPartition.transport (orderIsoToIcc hs).toEquiv P).sortedUnderlying) :
    (OrderedSetPartition.transport (orderIsoToIcc hs).symm.toEquiv Q).sortedUnderlying =
      P.sortedUnderlying := by
  let e := orderIsoToIcc hs
  have htr := OrderedSetPartition.sortedUnderlying_transport_orderIso e.symm Q
  have hP := transport_orderIsoToIcc_sortedUnderlying hs P
  refine List.ext_getElem (by simp only [OrderedSetPartition.length_sortedUnderlying, hs])
    fun i hi₁ hi₂ ↦ ?_
  have hiQ : i < Q.sortedUnderlying.length := by
    simpa [OrderedSetPartition.length_sortedUnderlying, hs] using hi₂
  have hiT : i < (OrderedSetPartition.transport e.toEquiv P).sortedUnderlying.length := by
    simpa [OrderedSetPartition.length_sortedUnderlying, hs] using hi₂
  have h1 : ((OrderedSetPartition.transport e.symm.toEquiv Q).sortedUnderlying)[i]'hi₁ = (e.symm
      ⟨Q.sortedUnderlying[i]'hiQ, Q.mem_sortedUnderlying_iff.mp (List.getElem_mem hiQ)⟩).1 := by
    simp only [htr, List.getElem_pmap]
  have hq := congrArg (·[i]?) h
  rw [List.getElem?_eq_getElem hiQ, List.getElem?_eq_getElem hiT, Option.some.injEq] at hq
  have ht : ((OrderedSetPartition.transport e.toEquiv P).sortedUnderlying)[i]'hiT = (e
      ⟨P.sortedUnderlying[i]'hi₂, P.mem_sortedUnderlying_iff.mp (List.getElem_mem hi₂)⟩).1 := by
    change ((OrderedSetPartition.transport (orderIsoToIcc hs).toEquiv P).sortedUnderlying)[i]'_ = _
    simp only [hP, List.getElem_pmap]; rfl
  rw [h1, show (⟨Q.sortedUnderlying[i]'hiQ, Q.mem_sortedUnderlying_iff.mp (List.getElem_mem hiQ)⟩ :
      Finset.Icc 1 m) = e ⟨P.sortedUnderlying[i]'hi₂,
        P.mem_sortedUnderlying_iff.mp (List.getElem_mem hi₂)⟩ from Subtype.ext (hq.trans ht),
    e.symm_apply_apply]
private lemma length_sortedUnderlying_Icc {n : ℕ} (P : OrderedSetPartition (Finset.Icc 1 n)) :
    P.sortedUnderlying.length = n := by
  rw [OrderedSetPartition.length_sortedUnderlying, Nat.card_Icc]; omega
private lemma getElem_sortedUnderlying_mem_Icc {n : ℕ}
    (P : OrderedSetPartition (Finset.Icc 1 n)) {i : ℕ} (hi : i < n) :
    1 ≤ P.sortedUnderlying[i]'(by rw [length_sortedUnderlying_Icc]; exact hi) ∧
      P.sortedUnderlying[i]'(by rw [length_sortedUnderlying_Icc]; exact hi) ≤ n :=
  Finset.mem_Icc.mp (P.mem_sortedUnderlying_iff.mp
    (List.getElem_mem (by rw [length_sortedUnderlying_Icc]; exact hi)))
/-- Underlying permutation `Equiv.Perm (Fin n)` of `P : OrderedSetPartition (Finset.Icc 1 n)`. -/
noncomputable def orderedSetPartitionUnderlyingPerm {n : ℕ}
    (P : OrderedSetPartition (Finset.Icc 1 n)) : Equiv.Perm (Fin n) :=
  let f : Fin n → Fin n := fun i ↦
    ⟨P.sortedUnderlying[i.val]'(by rw [length_sortedUnderlying_Icc]; exact i.isLt) - 1,
      by have ⟨h1, hn⟩ := getElem_sortedUnderlying_mem_Icc P i.isLt; omega⟩
  have hf_inj : Function.Injective f := fun i j hEq ↦ by
    have hval := congrArg Fin.val hEq; dsimp [f] at hval
    have h1i := (getElem_sortedUnderlying_mem_Icc P i.isLt).1
    have h1j := (getElem_sortedUnderlying_mem_Icc P j.isLt).1
    exact Fin.ext ((List.Nodup.getElem_inj_iff P.nodup_sortedUnderlying).mp (by omega))
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
/-- Entrywise evaluation of `orderedSetPartitionUnderlyingPerm P` via `P.sortedUnderlying`. -/
theorem orderedSetPartitionUnderlyingPerm_apply {n : ℕ}
    (P : OrderedSetPartition (Finset.Icc 1 n)) (i : Fin n) :
    (orderedSetPartitionUnderlyingPerm P i).val + 1 =
      P.sortedUnderlying[i.val]'(by rw [length_sortedUnderlying_Icc]; exact i.isLt) := by
  dsimp [orderedSetPartitionUnderlyingPerm]
  have h1 := (getElem_sortedUnderlying_mem_Icc P i.isLt).1; omega
/-- `P.sortedUnderlying` equals `(NSym.permWord (orderedSetPartitionUnderlyingPerm P)).map val`. -/
theorem sortedUnderlying_eq_map_permWord {n : ℕ} (P : OrderedSetPartition (Finset.Icc 1 n)) :
    P.sortedUnderlying = (NSym.permWord (orderedSetPartitionUnderlyingPerm P)).map PNat.val := by
  refine List.ext_getElem (by rw [length_sortedUnderlying_Icc, List.length_map,
    NSym.length_permWord]) fun i hi₁ hi₂ ↦ ?_
  rw [List.getElem_map, NSym.getElem_permWord]
  exact (orderedSetPartitionUnderlyingPerm_apply P
    ⟨i, by rwa [length_sortedUnderlying_Icc] at hi₁⟩).symm
/-- Congruence for `orderedSetPartitionUnderlyingPerm`. -/
theorem orderedSetPartitionUnderlyingPerm_congr {n : ℕ}
    {P Q : OrderedSetPartition (Finset.Icc 1 n)} (h : P.sortedUnderlying = Q.sortedUnderlying) :
    orderedSetPartitionUnderlyingPerm P = orderedSetPartitionUnderlyingPerm Q := by
  ext i; have h1 := orderedSetPartitionUnderlyingPerm_apply P i
  have h2 := orderedSetPartitionUnderlyingPerm_apply Q i
  have hiP : i.val < P.sortedUnderlying.length := by rw [length_sortedUnderlying_Icc]; exact i.isLt
  have hiQ : i.val < Q.sortedUnderlying.length := by rw [length_sortedUnderlying_Icc]; exact i.isLt
  have hopt := congrArg (·[i.val]?) h
  rw [List.getElem?_eq_getElem hiP, List.getElem?_eq_getElem hiQ, Option.some.injEq] at hopt; omega
/-- Two partitions of `Finset.Icc 1 n` have equal underlying perms iff equal `sortedUnderlying`. -/
theorem orderedSetPartitionUnderlyingPerm_eq_iff {n : ℕ}
    {P Q : OrderedSetPartition (Finset.Icc 1 n)} :
    orderedSetPartitionUnderlyingPerm P = orderedSetPartitionUnderlyingPerm Q ↔
      P.sortedUnderlying = Q.sortedUnderlying :=
  ⟨fun h ↦ by rw [sortedUnderlying_eq_map_permWord P, sortedUnderlying_eq_map_permWord Q, h],
    orderedSetPartitionUnderlyingPerm_congr⟩
/-- The list of lengths of maximal increasing runs of a permutation `σ : Equiv.Perm (Fin n)`. -/
def maxIncreasingRunLengths {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ :=
  (NSym.permRunComp σ).map PNat.val
theorem maxIncreasingRunLengths_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    maxIncreasingRunLengths σ = (NSym.permRunComp σ).map PNat.val := rfl
@[simp, grind =] theorem sum_maxIncreasingRunLengths {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (maxIncreasingRunLengths σ).sum = n := by
  rw [maxIncreasingRunLengths_def, ← NSym.compWeight_def, NSym.compWeight_permRunComp]
private lemma nodup_permWord {n : ℕ} (σ : Equiv.Perm (Fin n)) : (NSym.permWord σ).Nodup := by
  rw [NSym.permWord_def, List.nodup_ofFn]; intro i j hEq
  have hval := congrArg PNat.val hEq; change (σ i).val + 1 = (σ j).val + 1 at hval
  exact σ.injective (Fin.ext (by omega))
/-- Every non-decreasing run of `NSym.permWord σ` is strictly increasing (`IsChain (· < ·)`). -/
theorem nondecreasingRuns_permWord_isChain_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∀ r ∈ NSym.nondecreasingRuns (NSym.permWord σ), r.IsChain (· < ·) := by
  intro r hr
  have hflat : (NSym.nondecreasingRuns (NSym.permWord σ)).flatten.Nodup := by
    rw [NSym.flatten_nondecreasingRuns]; exact nodup_permWord σ
  have hr_nodup : r.Nodup := (List.nodup_flatten.mp hflat).1 r hr
  have hr_le := NSym.isChain_le_of_mem_nondecreasingRuns hr
  rw [List.isChain_iff_getElem] at hr_le ⊢; intro i hi
  exact lt_of_le_of_ne (hr_le i hi) (mt (List.Nodup.getElem_inj_iff hr_nodup).mp (by omega))
/-- `maxIncreasingRunLengths σ` equals the block lengths of `splitBy (· < ·)` on `permWord σ`. -/
theorem maxIncreasingRunLengths_eq_splitBy_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    maxIncreasingRunLengths σ =
      ((NSym.permWord σ).splitBy fun a b ↦ decide (a < b)).map List.length := by
  rw [maxIncreasingRunLengths_def, NSym.permRunComp_def, NSym.map_val_runCompositionList]
  congr 1; symm; rw [List.splitBy_eq_iff]
  refine ⟨(NSym.flatten_nondecreasingRuns _).symm, NSym.nil_notMem_nondecreasingRuns _,
    fun r hr ↦ (List.IsChain.iff fun _ _ ↦ decide_eq_true_iff).mpr
      (nondecreasingRuns_permWord_isChain_lt σ r hr), ?_⟩
  exact (NSym.isChain_gt_nondecreasingRuns (NSym.permWord σ)).imp fun r₁ r₂ ⟨h₁, h₂, hlt⟩ ↦
    ⟨h₁, h₂, decide_eq_false (not_lt.mpr hlt.le)⟩
end PermutationsAndRuns
/-! ### Equivalence with the Canonical Open Reciprocal Conjecture -/
section ConjectureEquivalence
/-- Equivalence of initial-gap positivity with `Combinatorics.ThinnedExpReciprocalConjecture`. -/
theorem conj_sufficient_iff_thinnedExpReciprocalConjecture :
    (∀ (A B : Set ℕ) (m : ℕ), A ⊆ oddPosSet → B ⊆ evenPosSet → 1 ∈ A → 1 ≤ m →
      (∀ k, 1 ≤ k → k < 2 * m → k ∈ A ∪ B) → 2 * m ∉ A ∪ B → ∀ n : ℕ, 0 ≤ (n.factorial : ℝ) *
        PowerSeries.coeff n (PowerSeries.invOfUnit (PowerSeries.thinnedExp ℝ A B) 1)) ↔
      Combinatorics.ThinnedExpReciprocalConjecture := by
  rw [Combinatorics.thinnedExpReciprocalConjecture_iff_real]; refine forall₃_congr fun A B m ↦ ?_
  have hA : A ⊆ oddPosSet ↔ ∀ a ∈ A, Odd a := Iff.rfl
  have hB : B ⊆ evenPosSet ↔ ∀ b ∈ B, Even b ∧ 0 < b := Iff.rfl
  have hcoeff : (∀ n : ℕ, 0 ≤ (n.factorial : ℝ) *
      PowerSeries.coeff n (PowerSeries.invOfUnit (PowerSeries.thinnedExp ℝ A B) 1)) ↔
      PowerSeries.HasNonnegCoeffs (PowerSeries.invOfUnit (PowerSeries.thinnedExp ℝ A B) 1) := by
    rw [PowerSeries.hasNonnegCoeffs_iff]
    exact forall_congr' fun n ↦ mul_nonneg_iff_of_pos_left (Nat.cast_pos.mpr (Nat.factorial_pos n))
  simp only [hA, hB, hcoeff]
end ConjectureEquivalence
end Papers.arxiv_2303_14057
