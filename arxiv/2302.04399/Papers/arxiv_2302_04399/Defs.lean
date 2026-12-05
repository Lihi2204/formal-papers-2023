module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dimitrios Los and Thomas Sauerwald, "Balanced Allocations in Batches: The Tower of Two Choices",
arXiv:2302.04399 (v1), https://arxiv.org/abs/2302.04399 (SPAA 2023,
https://doi.org/10.1145/3558481.3591088). Original paper copyright (c) 2023 Dimitrios Los and
Thomas Sauerwald, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Notation

/-!
# Notation, Processes, Conditions, and Batched Settings for Balanced Allocations

This file formalizes Section 2 ("Notation, Processes and Settings", lines 178–422) and Remark 3.5
(lines 581–583) of Dimitrios Los and Thomas Sauerwald, *Balanced Allocations in Batches: The Tower
of Two Choices* (`arXiv:2302.04399`).

## Main declarations

* `Papers.«arxiv-2302.04399».totalWeight`,
  `Papers.«arxiv-2302.04399».normalizedLoad`,
  `Papers.«arxiv-2302.04399».sortDesc`,
  `Papers.«arxiv-2302.04399».sortedNormalizedLoad`,
  `Papers.«arxiv-2302.04399».IsSortedNormalized`,
  `Papers.«arxiv-2302.04399».gap`,
  `Papers.«arxiv-2302.04399».IsOverloaded`,
  `Papers.«arxiv-2302.04399».IsUnderloaded`,
  `Papers.«arxiv-2302.04399».IsProbVec`: basic load-vector, sorting, gap, and
  probability-vector definitions (Section 2.1).
* `Papers.«arxiv-2302.04399».oneChoiceVec`,
  `Papers.«arxiv-2302.04399».twoChoiceVec`,
  `Papers.«arxiv-2302.04399».onePlusBetaVec`,
  `Papers.«arxiv-2302.04399».quantileVec`,
  `Papers.«arxiv-2302.04399».mixedQuantileHalfVec`: probability allocation vectors for
  the `One-Choice`, `Two-Choice`, `(1 + β)`, `Quantile(δ)`, and mixed `Quantile(1/2)` processes
  (Section 2.2 and Section 2.3).
* `Papers.«arxiv-2302.04399».SatisfiesC1`,
  `Papers.«arxiv-2302.04399».SatisfiesC2`,
  `Papers.«arxiv-2302.04399».SatisfiesC3`: Conditions `C₁`, `C₂`, `C₃` on probability
  allocation vectors, together with Lemma 2.1 (`one_plus_beta_c123`), the `One-Choice` mixing
  lemma (`satisfiesC3_mix_oneChoiceVec`), and Observation 2.2
  (`satisfiesC1_mixedQuantileHalfVec`, `satisfiesC2_mixedQuantileHalfVec`,
  `satisfiesC3_mixedQuantileHalfVec`) (Section 2.3).
* `Papers.«arxiv-2302.04399».IsWeightDist`,
  `Papers.«arxiv-2302.04399».IsFiniteMgfDist`,
  `Papers.«arxiv-2302.04399».bounded_weight_moment`: weight distributions with unit
  mean and finite exponential moment, the `Finite-MGF(ζ, S)` property, and Lemma 2.3 (Section 2.4).
* `Papers.«arxiv-2302.04399».tieBrokenProbVec`,
  `Papers.«arxiv-2302.04399».batchRawUpdate`,
  `Papers.«arxiv-2302.04399».batchSortedUpdate`: random tie-breaking probability vector
  and batched load-update operators, together with Remark 3.5 preservation properties
  (`satisfiesC3_tieBrokenProbVec`, `sum_mul_tieBrokenProbVec_eq`) (Section 2.4 and Remark 3.5).

## Source correspondence

* `main.tex`, Section 2.1 (lines 182–193): `totalWeight`,
  `normalizedLoad`, `sortDescPerm`, `sortDesc`, `sortedNormalizedLoad`, `IsSortedNormalized`,
  `gap`, `IsOverloaded`, `IsUnderloaded`, `IsProbVec`.
* `main.tex`, Section 2.2 (lines 194–275): `oneChoiceVec`,
  `twoChoiceVec`, `onePlusBetaVec`, `quantileVec`.
* `main.tex`, Section 2.3 (lines 276–353): `SatisfiesC1`,
  `SatisfiesC2`, `SatisfiesC3`, `satisfiesC1_onePlusBetaVec`, `satisfiesC2_onePlusBetaVec`,
  `satisfiesC3_onePlusBetaVec`, `one_plus_beta_c123`, `satisfiesC3_mix_oneChoiceVec`,
  `mixedQuantileHalfVec`, `satisfiesC1_mixedQuantileHalfVec`, `satisfiesC2_mixedQuantileHalfVec`,
  `satisfiesC3_mixedQuantileHalfVec`.
* `main.tex`, Section 2.4 (lines 354–422) and Remark 3.5 (lines
  581–583): `IsWeightDist`, `IsFiniteMgfDist`, `bounded_weight_moment`, `tieBrokenProbVec`,
  `satisfiesC3_tieBrokenProbVec`, `sum_mul_tieBrokenProbVec_eq`, `batchRawUpdate`,
  `batchSortedUpdate`.
-/

@[expose] public noncomputable section

open MeasureTheory Finset

namespace Papers.arxiv_2302_04399

/-! ### Section 2.1: Basic Notation -/

/-- The total weight `W = ∑_{i=1}^n x_i` of a load vector `x : Fin n → ℝ`
(Section 2.1 and Section 2.4). -/
def totalWeight {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i

theorem totalWeight_def {n : ℕ} (x : Fin n → ℝ) :
    totalWeight x = ∑ i : Fin n, x i :=
  rfl

@[simp, grind =]
theorem totalWeight_zero {n : ℕ} :
    totalWeight (0 : Fin n → ℝ) = 0 := by
  simp [totalWeight]

/-- The normalized load vector `x̃_i = x_i - W / n` of a load vector `x : Fin n → ℝ`
(Section 2.1 and Section 2.4). -/
def normalizedLoad {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  x i - totalWeight x / (n : ℝ)

theorem normalizedLoad_def {n : ℕ} (x : Fin n → ℝ) :
    normalizedLoad x = fun i ↦ x i - totalWeight x / (n : ℝ) :=
  rfl

@[simp, grind =]
theorem normalizedLoad_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    normalizedLoad x i = x i - totalWeight x / (n : ℝ) :=
  rfl

@[simp]
theorem normalizedLoad_zero {n : ℕ} :
    normalizedLoad (0 : Fin n → ℝ) = 0 := by
  ext i
  simp [normalizedLoad]

theorem sum_normalizedLoad_eq_zero {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    (∑ i : Fin n, normalizedLoad x i) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [normalizedLoad_apply, sum_sub_distrib, sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← totalWeight_def, mul_div_cancel₀ _ hn0, sub_self]

/-- The permutation of `Fin n` that sorts a vector `y : Fin n → ℝ` in decreasing (antitone) order,
defined by composing the order-reversing permutation `Fin.revPerm` with `Tuple.sort y`. -/
def sortDescPerm {n : ℕ} (y : Fin n → ℝ) : Equiv.Perm (Fin n) :=
  Fin.revPerm.trans (Tuple.sort y)

/-- The vector `y : Fin n → ℝ` sorted in decreasing (antitone) order `y_1 ≥ y_2 ≥ ⋯ ≥ y_n`
(Section 2.1). -/
def sortDesc {n : ℕ} (y : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ y (sortDescPerm y i)

theorem sortDesc_def {n : ℕ} (y : Fin n → ℝ) :
    sortDesc y = fun i ↦ y (sortDescPerm y i) :=
  rfl

@[simp, grind =]
theorem sortDesc_apply {n : ℕ} (y : Fin n → ℝ) (i : Fin n) :
    sortDesc y i = y (sortDescPerm y i) :=
  rfl

theorem antitone_sortDesc {n : ℕ} (y : Fin n → ℝ) :
    Antitone (sortDesc y) := by
  intro i j hij
  exact Tuple.monotone_sort y (Fin.rev_le_rev.mpr hij)

theorem sum_comp_sortDesc {n : ℕ} {α : Type*} [AddCommMonoid α] (g : ℝ → α) (y : Fin n → ℝ) :
    (∑ i : Fin n, g (sortDesc y i)) = ∑ i : Fin n, g (y i) :=
  Equiv.sum_comp (sortDescPerm y) (fun i ↦ g (y i))

theorem sum_sortDesc_eq {n : ℕ} (y : Fin n → ℝ) :
    (∑ i : Fin n, sortDesc y i) = ∑ i : Fin n, y i :=
  sum_comp_sortDesc id y

@[simp]
theorem sortDesc_zero {n : ℕ} :
    sortDesc (0 : Fin n → ℝ) = 0 := by
  ext i
  rfl

/-- The decreasingly sorted normalized load vector `y` obtained by sorting `normalizedLoad x` in
decreasing order (Section 2.1 and Section 2.4). -/
def sortedNormalizedLoad {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  sortDesc (normalizedLoad x)

theorem sortedNormalizedLoad_def {n : ℕ} (x : Fin n → ℝ) :
    sortedNormalizedLoad x = sortDesc (normalizedLoad x) :=
  rfl

theorem antitone_sortedNormalizedLoad {n : ℕ} (x : Fin n → ℝ) :
    Antitone (sortedNormalizedLoad x) :=
  antitone_sortDesc (normalizedLoad x)

theorem sum_sortedNormalizedLoad_eq_zero {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    (∑ i : Fin n, sortedNormalizedLoad x i) = 0 := by
  rw [sortedNormalizedLoad_def, sum_sortDesc_eq, sum_normalizedLoad_eq_zero hn]

/-- A vector `y : Fin n → ℝ` is sorted and normalized if it is decreasing (`Antitone y`) and its
entries sum to `0` (Section 2.1). -/
def IsSortedNormalized {n : ℕ} (y : Fin n → ℝ) : Prop :=
  Antitone y ∧ ∑ i : Fin n, y i = 0

@[simp, grind =]
theorem isSortedNormalized_iff {n : ℕ} (y : Fin n → ℝ) :
    IsSortedNormalized y ↔ Antitone y ∧ ∑ i : Fin n, y i = 0 :=
  Iff.rfl

theorem isSortedNormalized_sortedNormalizedLoad {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    IsSortedNormalized (sortedNormalizedLoad x) :=
  ⟨antitone_sortedNormalizedLoad x, sum_sortedNormalizedLoad_eq_zero hn x⟩

theorem isSortedNormalized_sortDesc_of_sum_eq_zero {n : ℕ} {y : Fin n → ℝ}
    (hy : (∑ i : Fin n, y i) = 0) :
    IsSortedNormalized (sortDesc y) :=
  ⟨antitone_sortDesc y, by rw [sum_sortDesc_eq, hy]⟩

/-- The gap `Gap = max_{i ∈ [n]} x_i - W / n = y_1` of a load vector `x : Fin n → ℝ`
(Section 2.1 and Section 2.4). -/
def gap {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  if h : 0 < n then sortedNormalizedLoad x ⟨0, h⟩ else 0

theorem gap_def {n : ℕ} (x : Fin n → ℝ) :
    gap x = if h : 0 < n then sortedNormalizedLoad x ⟨0, h⟩ else 0 :=
  rfl

theorem gap_eq_sortedNormalizedLoad_zero {n : ℕ} (h : 0 < n) (x : Fin n → ℝ) :
    gap x = sortedNormalizedLoad x ⟨0, h⟩ := by
  simp [gap, h]

theorem exists_normalizedLoad_eq_gap {n : ℕ} (h : 0 < n) (x : Fin n → ℝ) :
    ∃ i : Fin n, normalizedLoad x i = gap x :=
  ⟨sortDescPerm (normalizedLoad x) ⟨0, h⟩, (gap_eq_sortedNormalizedLoad_zero h x).symm⟩

theorem normalizedLoad_le_gap {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    normalizedLoad x i ≤ gap x := by
  have hn : 0 < n := i.pos
  rw [gap_eq_sortedNormalizedLoad_zero hn x]
  let j : Fin n := (sortDescPerm (normalizedLoad x)).symm i
  have hj0 : (⟨0, hn⟩ : Fin n) ≤ j := Fin.le_iff_val_le_val.mpr (Nat.zero_le _)
  have hle := antitone_sortedNormalizedLoad x hj0
  simpa [sortedNormalizedLoad, sortDesc, j] using hle

theorem gap_le_of_forall_le {n : ℕ} {x : Fin n → ℝ} {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ i : Fin n, normalizedLoad x i ≤ B) :
    gap x ≤ B := by
  by_cases hn : 0 < n
  · rcases exists_normalizedLoad_eq_gap hn x with ⟨i, hi⟩
    rw [← hi]
    exact hB i
  · simp [gap, hn, hB0]

theorem nonneg_gap {n : ℕ} (h : 0 < n) (x : Fin n → ℝ) :
    0 ≤ gap x := by
  by_contra hlt
  have hlt' : gap x < 0 := not_le.mp hlt
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, h⟩, mem_univ _⟩
  have hsum_neg : (∑ i : Fin n, normalizedLoad x i) < ∑ _i : Fin n, (0 : ℝ) :=
    sum_lt_sum_of_nonempty hne (fun i _ ↦ (normalizedLoad_le_gap x i).trans_lt hlt')
  rw [sum_normalizedLoad_eq_zero h x, sum_const_zero] at hsum_neg
  exact lt_irrefl 0 hsum_neg

/-- A bin `i ∈ [n]` is overloaded with respect to the normalized load vector `y` if `0 ≤ y i`
(Section 2.1). -/
def IsOverloaded {n : ℕ} (y : Fin n → ℝ) (i : Fin n) : Prop :=
  0 ≤ y i

/-- A bin `i ∈ [n]` is underloaded with respect to the normalized load vector `y` if `y i < 0`
(Section 2.1). -/
def IsUnderloaded {n : ℕ} (y : Fin n → ℝ) (i : Fin n) : Prop :=
  y i < 0

@[simp, grind =]
theorem isOverloaded_iff {n : ℕ} (y : Fin n → ℝ) (i : Fin n) :
    IsOverloaded y i ↔ 0 ≤ y i :=
  Iff.rfl

@[simp, grind =]
theorem isUnderloaded_iff {n : ℕ} (y : Fin n → ℝ) (i : Fin n) :
    IsUnderloaded y i ↔ y i < 0 :=
  Iff.rfl

/-- A vector `p : Fin n → ℝ` is a probability vector if its entries are nonnegative and sum to `1`
(Section 2.1). -/
def IsProbVec {n : ℕ} (p : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, 0 ≤ p i) ∧ ∑ i : Fin n, p i = 1

@[simp, grind =]
theorem isProbVec_iff {n : ℕ} (p : Fin n → ℝ) :
    IsProbVec p ↔ (∀ i : Fin n, 0 ≤ p i) ∧ ∑ i : Fin n, p i = 1 :=
  Iff.rfl

theorem IsProbVec.nonneg {n : ℕ} {p : Fin n → ℝ} (hp : IsProbVec p) (i : Fin n) :
    0 ≤ p i :=
  hp.1 i

theorem IsProbVec.sum_eq_one {n : ℕ} {p : Fin n → ℝ} (hp : IsProbVec p) :
    (∑ i : Fin n, p i) = 1 :=
  hp.2

theorem IsProbVec.le_one {n : ℕ} {p : Fin n → ℝ} (hp : IsProbVec p) (i : Fin n) :
    p i ≤ 1 := by
  rw [← hp.sum_eq_one]
  exact single_le_sum (fun j _ ↦ hp.nonneg j) (mem_univ i)

/-! ### Private Finset Range and Summation Helpers -/

private lemma sum_filter_fin_eq_sum_filter_range {n : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (f : ℕ → ℝ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ P (i : ℕ)), f (i : ℕ)) =
      ∑ x ∈ (Finset.range n).filter P, f x := by
  have hmap : Finset.map ⟨Fin.val, Fin.val_injective⟩
      (Finset.univ.filter (fun i : Fin n ↦ P (i : ℕ))) = (Finset.range n).filter P := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk, mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i.isLt, hi⟩
    · rintro ⟨hxn, hxP⟩
      exact ⟨⟨x, hxn⟩, hxP, rfl⟩
  rw [← hmap, sum_map]
  rfl

private lemma filter_range_add_one_le {n k : ℕ} (hkn : k ≤ n) :
    (Finset.range n).filter (fun x ↦ x + 1 ≤ k) = Finset.range k := by
  ext x
  simp only [mem_filter, mem_range]
  omega

private lemma filter_range_not_le_add_one {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (Finset.range n).filter (fun x ↦ ¬ (k ≤ x + 1)) = Finset.range (k - 1) := by
  ext x
  simp only [mem_filter, mem_range]
  omega

private lemma sum_filter_range_le_add_one {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (f : ℕ → ℝ) :
    (∑ x ∈ (Finset.range n).filter (fun x ↦ k ≤ x + 1), f x) =
      (∑ x ∈ Finset.range n, f x) - ∑ x ∈ Finset.range (k - 1), f x := by
  have hsplit := sum_filter_add_sum_filter_not (Finset.range n) (fun x ↦ k ≤ x + 1) f
  rw [filter_range_not_le_add_one hk1 hkn] at hsplit
  linarith

private lemma sum_range_two_mul_add_one_sub_one (m : ℕ) :
    (∑ x ∈ Finset.range m, (2 * ((x : ℝ) + 1) - 1)) = (m : ℝ) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.cast_add, Nat.cast_one]
    ring

/-! ### Section 2.2: Processes -/

/-- The probability allocation vector `p_i = 1 / n` of the `One-Choice` process (Section 2.2). -/
def oneChoiceVec (n : ℕ) : Fin n → ℝ :=
  fun _ ↦ 1 / (n : ℝ)

theorem oneChoiceVec_def (n : ℕ) :
    oneChoiceVec n = fun _ ↦ 1 / (n : ℝ) :=
  rfl

@[simp, grind =]
theorem oneChoiceVec_apply (n : ℕ) (i : Fin n) :
    oneChoiceVec n i = 1 / (n : ℝ) :=
  rfl

theorem isProbVec_oneChoiceVec {n : ℕ} (hn : 1 ≤ n) :
    IsProbVec (oneChoiceVec n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  refine ⟨fun _ ↦ by simp only [oneChoiceVec_apply]; positivity, ?_⟩
  simp [oneChoiceVec, hn0]

/-- The probability allocation vector `p_i = (2i - 1) / n^2` (for 1-indexed `i ∈ [n]`) of the
`Two-Choice` process (Section 2.2). -/
def twoChoiceVec (n : ℕ) : Fin n → ℝ :=
  fun i : Fin n ↦ (2 * ((i : ℕ) + 1 : ℝ) - 1) / (n : ℝ) ^ 2

theorem twoChoiceVec_def (n : ℕ) :
    twoChoiceVec n = fun i : Fin n ↦ (2 * ((i : ℕ) + 1 : ℝ) - 1) / (n : ℝ) ^ 2 :=
  rfl

@[simp, grind =]
theorem twoChoiceVec_apply (n : ℕ) (i : Fin n) :
    twoChoiceVec n i = (2 * ((i : ℕ) + 1 : ℝ) - 1) / (n : ℝ) ^ 2 :=
  rfl

theorem isProbVec_twoChoiceVec {n : ℕ} (hn : 1 ≤ n) :
    IsProbVec (twoChoiceVec n) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hi : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    exact div_nonneg (by linarith) (sq_nonneg _)
  · simp only [twoChoiceVec_apply, ← sum_div]
    rw [Fin.sum_univ_eq_sum_range (fun x : ℕ ↦ 2 * ((x : ℝ) + 1) - 1) n,
      sum_range_two_mul_add_one_sub_one, div_self (pow_ne_zero 2 hn0)]

/-- The probability allocation vector `p_i = (1 - β) / n + β (2i - 1) / n^2` of the `(1 + β)`
process (Section 2.2). -/
def onePlusBetaVec (n : ℕ) (β : ℝ) : Fin n → ℝ :=
  fun i : Fin n ↦ (1 - β) * (1 / (n : ℝ)) + β * ((2 * ((i : ℕ) + 1 : ℝ) - 1) / (n : ℝ) ^ 2)

theorem onePlusBetaVec_def (n : ℕ) (β : ℝ) :
    onePlusBetaVec n β =
      fun i : Fin n ↦ (1 - β) * (1 / (n : ℝ)) + β * ((2 * ((i : ℕ) + 1 : ℝ) - 1) / (n : ℝ) ^ 2) :=
  rfl

@[simp, grind =]
theorem onePlusBetaVec_apply (n : ℕ) (β : ℝ) (i : Fin n) :
    onePlusBetaVec n β i =
      (1 - β) * (1 / (n : ℝ)) + β * ((2 * ((i : ℕ) + 1 : ℝ) - 1) / (n : ℝ) ^ 2) :=
  rfl

theorem isProbVec_onePlusBetaVec {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    IsProbVec (onePlusBetaVec n β) := by
  have h1 := isProbVec_oneChoiceVec hn
  have h2 := isProbVec_twoChoiceVec hn
  refine ⟨fun i ↦ ?_, ?_⟩
  · exact add_nonneg (mul_nonneg (by linarith) (h1.nonneg i)) (mul_nonneg hβ0 (h2.nonneg i))
  · have hsum : (∑ i : Fin n, onePlusBetaVec n β i) =
        (1 - β) * (∑ i : Fin n, oneChoiceVec n i) + β * (∑ i : Fin n, twoChoiceVec n i) := by
      simp only [onePlusBetaVec_apply, oneChoiceVec_apply, twoChoiceVec_apply, sum_add_distrib,
        ← mul_sum]
    rw [hsum, h1.sum_eq_one, h2.sum_eq_one]
    ring

/-- The probability allocation vector of the `Quantile(δ)` process (Section 2.2), taking value
`δ / n` on the `δ n` heaviest bins (`1 ≤ i ≤ δ n`) and `(1 + δ) / n` on the remaining bins. -/
def quantileVec (n : ℕ) (δ : ℝ) : Fin n → ℝ :=
  fun i : Fin n ↦ if ((i : ℕ) + 1 : ℝ) ≤ δ * (n : ℝ) then δ / (n : ℝ) else (1 + δ) / (n : ℝ)

theorem quantileVec_def (n : ℕ) (δ : ℝ) :
    quantileVec n δ =
      fun i : Fin n ↦
        if ((i : ℕ) + 1 : ℝ) ≤ δ * (n : ℝ) then δ / (n : ℝ) else (1 + δ) / (n : ℝ) :=
  rfl

@[simp, grind =]
theorem quantileVec_apply (n : ℕ) (δ : ℝ) (i : Fin n) :
    quantileVec n δ i =
      if ((i : ℕ) + 1 : ℝ) ≤ δ * (n : ℝ) then δ / (n : ℝ) else (1 + δ) / (n : ℝ) :=
  rfl

theorem isProbVec_quantileVec {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    IsProbVec (quantileVec n ((k : ℝ) / (n : ℝ))) := by
  have hn1 : 1 ≤ n := hk1.trans hkn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hδ0 : 0 ≤ (k : ℝ) / (n : ℝ) := div_nonneg hk_nonneg hn_pos.le
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [quantileVec_apply]
    split_ifs <;> positivity
  · have hrewrite : ∀ i : Fin n,
        quantileVec n ((k : ℝ) / (n : ℝ)) i =
          (1 + (k : ℝ) / (n : ℝ)) / (n : ℝ) -
            if (i : ℕ) + 1 ≤ k then 1 / (n : ℝ) else 0 := by
      intro i
      simp only [quantileVec_apply, div_mul_cancel₀ _ hn0]
      have hiff : (((i : ℕ) + 1 : ℝ) ≤ (k : ℝ)) ↔ (i : ℕ) + 1 ≤ k := by
        exact_mod_cast Iff.rfl
      by_cases hi : (i : ℕ) + 1 ≤ k
      · have hi' : ((i : ℕ) + 1 : ℝ) ≤ (k : ℝ) := hiff.mpr hi
        simp only [hi, hi', ↓reduceIte]
        ring
      · have hi' : ¬ (((i : ℕ) + 1 : ℝ) ≤ (k : ℝ)) := mt hiff.mp hi
        simp only [hi, hi', ↓reduceIte]
        ring
    simp_rw [hrewrite, sum_sub_distrib, sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← sum_filter]
    have hcard : (∑ x ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) + 1 ≤ k),
        (1 / (n : ℝ))) = (k : ℝ) * (1 / (n : ℝ)) := by
      rw [sum_filter_fin_eq_sum_filter_range (fun x ↦ x + 1 ≤ k) (fun _ ↦ 1 / (n : ℝ)),
        filter_range_add_one_le hkn, sum_const, card_range, nsmul_eq_mul]
    rw [hcard]
    field_simp [hn0]
    ring

/-- The probability allocation vector obtained by mixing `Quantile(1/2)` with `One-Choice` with
mixing parameter `η ∈ [0, 1]` (Section 2.3, lines 342–348). -/
def mixedQuantileHalfVec (n : ℕ) (η : ℝ) : Fin n → ℝ :=
  fun i : Fin n ↦
    if ((i : ℕ) + 1 : ℝ) ≤ (n : ℝ) / 2 then
      (1 / (n : ℝ)) * (1 - η) + (1 / (2 * (n : ℝ))) * η
    else
      (1 / (n : ℝ)) * (1 - η) + (3 / (2 * (n : ℝ))) * η

theorem mixedQuantileHalfVec_def (n : ℕ) (η : ℝ) :
    mixedQuantileHalfVec n η =
      fun i : Fin n ↦
        if ((i : ℕ) + 1 : ℝ) ≤ (n : ℝ) / 2 then
          (1 / (n : ℝ)) * (1 - η) + (1 / (2 * (n : ℝ))) * η
        else
          (1 / (n : ℝ)) * (1 - η) + (3 / (2 * (n : ℝ))) * η :=
  rfl

@[simp, grind =]
theorem mixedQuantileHalfVec_apply (n : ℕ) (η : ℝ) (i : Fin n) :
    mixedQuantileHalfVec n η i =
      if ((i : ℕ) + 1 : ℝ) ≤ (n : ℝ) / 2 then
        (1 / (n : ℝ)) * (1 - η) + (1 / (2 * (n : ℝ))) * η
      else
        (1 / (n : ℝ)) * (1 - η) + (3 / (2 * (n : ℝ))) * η :=
  rfl

theorem isProbVec_mixedQuantileHalfVec {n : ℕ} (hn : 1 ≤ n) (heven : Even n)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    IsProbVec (mixedQuantileHalfVec n η) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [mixedQuantileHalfVec_apply]
    split_ifs <;>
      exact add_nonneg (mul_nonneg (by positivity) (by linarith))
        (mul_nonneg (by positivity) hη0)
  · rcases heven with ⟨m, rfl⟩
    have hm1 : 1 ≤ m := by omega
    have hmn : m ≤ m + m := by omega
    have hrewrite : ∀ i : Fin (m + m),
        mixedQuantileHalfVec (m + m) η i =
          ((1 / ((m + m : ℕ) : ℝ)) * (1 - η) + (3 / (2 * ((m + m : ℕ) : ℝ))) * η) -
            if (i : ℕ) + 1 ≤ m then η / ((m + m : ℕ) : ℝ) else 0 := by
      intro i
      simp only [mixedQuantileHalfVec_apply]
      have hiff : (((i : ℕ) + 1 : ℝ) ≤ ((m + m : ℕ) : ℝ) / 2) ↔ (i : ℕ) + 1 ≤ m := by
        constructor
        · intro h
          have h2 : (((i : ℕ) + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
            push_cast at h ⊢
            linarith
          exact_mod_cast h2
        · intro h
          have h2 : (((i : ℕ) + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h
          push_cast at h2 ⊢
          linarith
      by_cases hi : (i : ℕ) + 1 ≤ m
      · have hi' : ((i : ℕ) + 1 : ℝ) ≤ ((m + m : ℕ) : ℝ) / 2 := hiff.mpr hi
        simp only [hi, hi', ↓reduceIte]
        ring
      · have hi' : ¬ (((i : ℕ) + 1 : ℝ) ≤ ((m + m : ℕ) : ℝ) / 2) := mt hiff.mp hi
        simp only [hi, hi', ↓reduceIte]
        ring
    simp_rw [hrewrite, sum_sub_distrib, sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← sum_filter]
    have hcard : (∑ x ∈ Finset.univ.filter (fun i : Fin (m + m) ↦ (i : ℕ) + 1 ≤ m),
        (η / ((m + m : ℕ) : ℝ))) = (m : ℝ) * (η / ((m + m : ℕ) : ℝ)) := by
      rw [sum_filter_fin_eq_sum_filter_range (fun x ↦ x + 1 ≤ m)
        (fun _ ↦ η / ((m + m : ℕ) : ℝ)), filter_range_add_one_le hmn, sum_const, card_range,
        nsmul_eq_mul]
    rw [hcard]
    push_cast at hn0 ⊢
    field_simp [hn0]
    ring

/-! ### Section 2.3: Conditions on Probability Vectors -/

/-- Condition `C₁` on a probability allocation vector `p : Fin n → ℝ` with quantile `δ ∈ (0, 1)`
and bias parameter `ε ∈ (0, 1)` (Section 2.3, lines 281–288). -/
def SatisfiesC1 {n : ℕ} (p : Fin n → ℝ) (δ ε : ℝ) : Prop :=
  0 < δ ∧ δ < 1 ∧ 0 < ε ∧ ε < 1 ∧
  (∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ δ * (n : ℝ) →
    (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) + 1 ≤ k), p i) ≤
      (1 - ε) * ((k : ℝ) / (n : ℝ))) ∧
  (∀ k : ℕ, δ * (n : ℝ) + 1 ≤ (k : ℝ) → k ≤ n →
    (1 + ε * (δ / (1 - δ))) * (((n : ℝ) - (k : ℝ) + 1) / (n : ℝ)) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ (i : ℕ) + 1), p i)

@[simp, grind =]
theorem satisfiesC1_iff {n : ℕ} (p : Fin n → ℝ) (δ ε : ℝ) :
    SatisfiesC1 p δ ε ↔
      0 < δ ∧ δ < 1 ∧ 0 < ε ∧ ε < 1 ∧
      (∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ δ * (n : ℝ) →
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) + 1 ≤ k), p i) ≤
          (1 - ε) * ((k : ℝ) / (n : ℝ))) ∧
      (∀ k : ℕ, δ * (n : ℝ) + 1 ≤ (k : ℝ) → k ≤ n →
        (1 + ε * (δ / (1 - δ))) * (((n : ℝ) - (k : ℝ) + 1) / (n : ℝ)) ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ (i : ℕ) + 1), p i) :=
  Iff.rfl

/-- Condition `C₂` on a probability allocation vector `p : Fin n → ℝ` with constant `C > 1`:
`max_{i ∈ [n]} p_i ≤ C / n` (Section 2.3, line 290). -/
def SatisfiesC2 {n : ℕ} (p : Fin n → ℝ) (C : ℝ) : Prop :=
  1 < C ∧ ∀ i : Fin n, p i ≤ C / (n : ℝ)

@[simp, grind =]
theorem satisfiesC2_iff {n : ℕ} (p : Fin n → ℝ) (C : ℝ) :
    SatisfiesC2 p C ↔ 1 < C ∧ ∀ i : Fin n, p i ≤ C / (n : ℝ) :=
  Iff.rfl

/-- Condition `C₃` on a probability allocation vector `p : Fin n → ℝ` with constant `C > 1`:
`max_{i ∈ [n]} |p_i - 1 / n| ≤ (C - 1) / n` (Section 2.3, lines 298–301). -/
def SatisfiesC3 {n : ℕ} (p : Fin n → ℝ) (C : ℝ) : Prop :=
  1 < C ∧ ∀ i : Fin n, |p i - 1 / (n : ℝ)| ≤ (C - 1) / (n : ℝ)

@[simp, grind =]
theorem satisfiesC3_iff {n : ℕ} (p : Fin n → ℝ) (C : ℝ) :
    SatisfiesC3 p C ↔ 1 < C ∧ ∀ i : Fin n, |p i - 1 / (n : ℝ)| ≤ (C - 1) / (n : ℝ) :=
  Iff.rfl

/-- Condition `C₃` implies Condition `C₂` for the same parameter `C > 1` (Section 2.3, line 304). -/
theorem SatisfiesC3.satisfiesC2 {n : ℕ} {p : Fin n → ℝ} {C : ℝ} (h : SatisfiesC3 p C) :
    SatisfiesC2 p C := by
  refine ⟨h.1, fun i ↦ ?_⟩
  have hi := (le_abs_self _).trans (h.2 i)
  linarith [
    show p i - 1 / (n : ℝ) + 1 / (n : ℝ) = p i by ring,
    show (C - 1) / (n : ℝ) + 1 / (n : ℝ) = C / (n : ℝ) by ring]

/-- First part of Lemma 2.1: for `β ∈ (0, 1]`, the `(1 + β)` process satisfies Condition `C₁` with
`δ = 1 / 4` and `ε = β / 2` (Section 2.3, lines 306–327). -/
theorem satisfiesC1_onePlusBetaVec {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    SatisfiesC1 (onePlusBetaVec n β) (1 / 4) (β / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  refine ⟨by norm_num, by norm_num, by linarith, by linarith, ?_, ?_⟩
  · intro k _hk1 hkn_quarter
    have hkn_real : (k : ℝ) ≤ (n : ℝ) := by linarith
    have hkn : k ≤ n := by exact_mod_cast hkn_real
    have hsum : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) + 1 ≤ k),
        onePlusBetaVec n β i) =
        (1 - β) * ((k : ℝ) / (n : ℝ)) + β * ((k : ℝ) ^ 2 / (n : ℝ) ^ 2) := by
      simp only [onePlusBetaVec_apply]
      rw [sum_filter_fin_eq_sum_filter_range (fun x ↦ x + 1 ≤ k)
        (fun x ↦ (1 - β) * (1 / (n : ℝ)) + β * ((2 * ((x : ℝ) + 1) - 1) / (n : ℝ) ^ 2)),
        filter_range_add_one_le hkn]
      simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, ← sum_div,
        sum_range_two_mul_add_one_sub_one]
      ring
    rw [hsum]
    have h_diff : (1 - β / 2) * ((k : ℝ) / (n : ℝ)) -
        ((1 - β) * ((k : ℝ) / (n : ℝ)) + β * ((k : ℝ) ^ 2 / (n : ℝ) ^ 2)) =
        β * (k : ℝ) * ((n : ℝ) / 2 - (k : ℝ)) / (n : ℝ) ^ 2 := by
      field_simp [hn0]
      ring
    have h_nonneg : 0 ≤ β * (k : ℝ) * ((n : ℝ) / 2 - (k : ℝ)) / (n : ℝ) ^ 2 := by
      refine div_nonneg (mul_nonneg (mul_nonneg hβ0.le (Nat.cast_nonneg k)) ?_) (sq_nonneg _)
      linarith
    linarith
  · intro k hk_lower hkn
    have hk1_real : (1 : ℝ) ≤ (k : ℝ) := by linarith
    have hk1 : 1 ≤ k := by exact_mod_cast hk1_real
    have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk1, Nat.cast_one]
    have hsum : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ (i : ℕ) + 1),
        onePlusBetaVec n β i) =
        (1 - β) * (((n : ℝ) - (k : ℝ) + 1) / (n : ℝ)) +
          β * (((n : ℝ) ^ 2 - ((k : ℝ) - 1) ^ 2) / (n : ℝ) ^ 2) := by
      simp only [onePlusBetaVec_apply]
      rw [sum_filter_fin_eq_sum_filter_range (fun x ↦ k ≤ x + 1)
        (fun x ↦ (1 - β) * (1 / (n : ℝ)) + β * ((2 * ((x : ℝ) + 1) - 1) / (n : ℝ) ^ 2)),
        sum_filter_range_le_add_one hk1 hkn]
      simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, ← sum_div,
        sum_range_two_mul_add_one_sub_one, hkm1]
      ring
    rw [hsum]
    have hkn_nonneg : 0 ≤ (n : ℝ) - (k : ℝ) + 1 := by
      have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
      linarith
    have h_diff : ((1 - β) * (((n : ℝ) - (k : ℝ) + 1) / (n : ℝ)) +
          β * (((n : ℝ) ^ 2 - ((k : ℝ) - 1) ^ 2) / (n : ℝ) ^ 2)) -
        (1 + (β / 2) * ((1 / 4 : ℝ) / (1 - 1 / 4))) * (((n : ℝ) - (k : ℝ) + 1) / (n : ℝ)) =
        β * ((n : ℝ) - (k : ℝ) + 1) * ((k : ℝ) - 1 - (n : ℝ) / 6) / (n : ℝ) ^ 2 := by
      field_simp [hn0]
      ring
    have h_nonneg : 0 ≤
        β * ((n : ℝ) - (k : ℝ) + 1) * ((k : ℝ) - 1 - (n : ℝ) / 6) / (n : ℝ) ^ 2 := by
      refine div_nonneg (mul_nonneg (mul_nonneg hβ0.le hkn_nonneg) ?_) (sq_nonneg _)
      linarith
    linarith

/-- Third part of Lemma 2.1: for `β > 0`, the `(1 + β)` process satisfies Condition `C₃` with
`C = 1 + β` (Section 2.3, lines 329–335). -/
theorem satisfiesC3_onePlusBetaVec {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ0 : 0 < β) :
    SatisfiesC3 (onePlusBetaVec n β) (1 + β) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  refine ⟨by linarith, fun i ↦ ?_⟩
  simp only [onePlusBetaVec_apply, add_sub_cancel_left]
  have hi_lt : ((i : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
  have hi_nonneg : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have h_eq : (1 - β) * (1 / (n : ℝ)) + β * ((2 * ((i : ℕ) + 1 : ℝ) - 1) / (n : ℝ) ^ 2) -
      1 / (n : ℝ) = β * (2 * ((i : ℕ) : ℝ) + 1 - (n : ℝ)) / (n : ℝ) ^ 2 := by
    field_simp [hn0]
    ring
  rw [h_eq, abs_div, abs_mul, abs_of_pos hβ0, abs_of_pos (sq_pos_of_pos hn_pos)]
  have habs : |2 * ((i : ℕ) : ℝ) + 1 - (n : ℝ)| ≤ (n : ℝ) := by
    rw [abs_le]
    constructor <;> linarith
  calc
    β * |2 * ((i : ℕ) : ℝ) + 1 - (n : ℝ)| / (n : ℝ) ^ 2
      ≤ β * (n : ℝ) / (n : ℝ) ^ 2 := by gcongr
    _ = β / (n : ℝ) := by
      field_simp [hn0]

/-- Second part of Lemma 2.1: for `β > 0`, the `(1 + β)` process satisfies Condition `C₂` with
`C = 1 + β` (Section 2.3, line 307). -/
theorem satisfiesC2_onePlusBetaVec {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ0 : 0 < β) :
    SatisfiesC2 (onePlusBetaVec n β) (1 + β) :=
  (satisfiesC3_onePlusBetaVec hn hβ0).satisfiesC2

/-- Lemma 2.1 (`\label{lem:one_plus_beta_c123}`): for any `β ∈ (0, 1]`, the `(1 + β)` process
satisfies Condition `C₁` with `δ = 1 / 4` and `ε = β / 2`, Condition `C₂` with `C = 1 + β`, and
Condition `C₃` with `C = 1 + β` (Section 2.3, lines 306–308). -/
theorem one_plus_beta_c123 {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    SatisfiesC1 (onePlusBetaVec n β) (1 / 4) (β / 2) ∧
      SatisfiesC2 (onePlusBetaVec n β) (1 + β) ∧
      SatisfiesC3 (onePlusBetaVec n β) (1 + β) :=
  ⟨satisfiesC1_onePlusBetaVec hn hβ0 hβ1,
    satisfiesC2_onePlusBetaVec hn hβ0,
    satisfiesC3_onePlusBetaVec hn hβ0⟩

/-- Mixing any probability allocation vector `p` satisfying Condition `C₃` for `C > 1` with
`One-Choice` using weight `η = (C' - 1) / (C - 1)` yields a vector satisfying Condition `C₃` for
`C' ∈ (1, C)` (Section 2.3, line 340). -/
theorem satisfiesC3_mix_oneChoiceVec {n : ℕ} {p : Fin n → ℝ} {C C' : ℝ}
    (hp : SatisfiesC3 p C) (hC'1 : 1 < C') (hC'C : C' < C) :
    SatisfiesC3
      ((1 - (C' - 1) / (C - 1)) • oneChoiceVec n + ((C' - 1) / (C - 1)) • p) C' := by
  refine ⟨hC'1, fun i ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, oneChoiceVec_apply]
  have hC1 : 0 < C - 1 := by linarith [hp.1]
  have hη_pos : 0 < (C' - 1) / (C - 1) := div_pos (by linarith) hC1
  have h_eq : (1 - (C' - 1) / (C - 1)) * (1 / (n : ℝ)) + (C' - 1) / (C - 1) * p i - 1 / (n : ℝ) =
      ((C' - 1) / (C - 1)) * (p i - 1 / (n : ℝ)) := by ring
  rw [h_eq, abs_mul, abs_of_pos hη_pos]
  calc
    (C' - 1) / (C - 1) * |p i - 1 / (n : ℝ)|
      ≤ (C' - 1) / (C - 1) * ((C - 1) / (n : ℝ)) := by
        gcongr
        exact hp.2 i
    _ = (C' - 1) / (n : ℝ) := by
      rw [div_mul_div_cancel₀ hC1.ne']

/-- First part of Observation 2.2: the process obtained by mixing `Quantile(1/2)` with `One-Choice`
with mixing parameter `η ∈ (0, 1]` satisfies Condition `C₁` with `δ = 1 / 2` and `ε = η / 2`
(Section 2.3, lines 350–352). -/
theorem satisfiesC1_mixedQuantileHalfVec {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    SatisfiesC1 (mixedQuantileHalfVec n η) (1 / 2) (η / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  refine ⟨by norm_num, by norm_num, by linarith, by linarith, ?_, ?_⟩
  · intro k _hk1 hkn_half
    have hkn_real : (k : ℝ) ≤ (n : ℝ) := by linarith
    have hkn : k ≤ n := by exact_mod_cast hkn_real
    have hcongr : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) + 1 ≤ k),
        mixedQuantileHalfVec n η i = (1 - η / 2) / (n : ℝ) := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      have hi_real : ((i : ℕ) + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hi
      have hi_half : ((i : ℕ) + 1 : ℝ) ≤ (n : ℝ) / 2 := by linarith
      simp only [mixedQuantileHalfVec_apply, hi_half, ↓reduceIte]
      field_simp [hn0]
      ring
    rw [sum_congr rfl hcongr,
      sum_filter_fin_eq_sum_filter_range (fun x ↦ x + 1 ≤ k) (fun _ ↦ (1 - η / 2) / (n : ℝ)),
      filter_range_add_one_le hkn, sum_const, card_range, nsmul_eq_mul]
    linarith [show (k : ℝ) * ((1 - η / 2) / (n : ℝ)) = (1 - η / 2) * ((k : ℝ) / (n : ℝ)) by ring]
  · intro k hk_lower hkn
    have hk1_real : (1 : ℝ) ≤ (k : ℝ) := by linarith
    have hk1 : 1 ≤ k := by exact_mod_cast hk1_real
    have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk1, Nat.cast_one]
    have hcongr : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ (i : ℕ) + 1),
        mixedQuantileHalfVec n η i = (1 + η / 2) / (n : ℝ) := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      have hi_real : (k : ℝ) ≤ ((i : ℕ) + 1 : ℝ) := by exact_mod_cast hi
      have hi_not_half : ¬ (((i : ℕ) + 1 : ℝ) ≤ (n : ℝ) / 2) := by linarith
      simp only [mixedQuantileHalfVec_apply, hi_not_half, ↓reduceIte]
      field_simp [hn0]
      ring
    rw [sum_congr rfl hcongr,
      sum_filter_fin_eq_sum_filter_range (fun x ↦ k ≤ x + 1) (fun _ ↦ (1 + η / 2) / (n : ℝ)),
      sum_filter_range_le_add_one hk1 hkn]
    simp only [sum_const, card_range, nsmul_eq_mul, hkm1]
    have h_eq : (1 + η / 2 * (1 / 2 / (1 - 1 / 2))) * (((n : ℝ) - (k : ℝ) + 1) / (n : ℝ)) =
        (n : ℝ) * ((1 + η / 2) / (n : ℝ)) - ((k : ℝ) - 1) * ((1 + η / 2) / (n : ℝ)) := by
      field_simp [hn0]
      ring
    linarith

/-- Third part of Observation 2.2: the process obtained by mixing `Quantile(1/2)` with `One-Choice`
with mixing parameter `η > 0` satisfies Condition `C₃` with `C = 1 + η / 2`
(Section 2.3, lines 342–352). -/
theorem satisfiesC3_mixedQuantileHalfVec {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη0 : 0 < η) :
    SatisfiesC3 (mixedQuantileHalfVec n η) (1 + η / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  refine ⟨by linarith, fun i ↦ ?_⟩
  simp only [mixedQuantileHalfVec_apply, add_sub_cancel_left]
  split_ifs
  · have h_eq : (1 / (n : ℝ)) * (1 - η) + (1 / (2 * (n : ℝ))) * η - 1 / (n : ℝ) =
        -(η / 2 / (n : ℝ)) := by
      field_simp [hn0]
      ring
    rw [h_eq, abs_neg, abs_of_pos (by positivity)]
  · have h_eq : (1 / (n : ℝ)) * (1 - η) + (3 / (2 * (n : ℝ))) * η - 1 / (n : ℝ) =
        η / 2 / (n : ℝ) := by
      field_simp [hn0]
      ring
    rw [h_eq, abs_of_pos (by positivity)]

/-- Second part of Observation 2.2: the process obtained by mixing `Quantile(1/2)` with `One-Choice`
with mixing parameter `η > 0` satisfies Condition `C₂` with `C = 1 + η / 2`
(Section 2.3, lines 350–352). -/
theorem satisfiesC2_mixedQuantileHalfVec {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη0 : 0 < η) :
    SatisfiesC2 (mixedQuantileHalfVec n η) (1 + η / 2) :=
  (satisfiesC3_mixedQuantileHalfVec hn hη0).satisfiesC2

/-! ### Section 2.4: Weighted and Batched Settings -/

/-- A probability distribution `μ` on `ℝ` is a valid ball weight distribution with exponential
moment parameter `ζ > 0` if `μ` is supported on `[0, ∞)`, has expectation `1`, and satisfies
`E[e^{ζ W}] < ∞` (Section 2.4, lines 359–363). -/
def IsWeightDist (μ : Measure ℝ) (ζ : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧
  0 < ζ ∧
  (∀ᵐ w ∂μ, 0 ≤ w) ∧
  Integrable id μ ∧
  (∫ w, w ∂μ = 1) ∧
  Integrable (fun w ↦ Real.exp (ζ * w)) μ

@[simp, grind =]
theorem isWeightDist_iff (μ : Measure ℝ) (ζ : ℝ) :
    IsWeightDist μ ζ ↔
      IsProbabilityMeasure μ ∧
      0 < ζ ∧
      (∀ᵐ w ∂μ, 0 ≤ w) ∧
      Integrable id μ ∧
      (∫ w, w ∂μ = 1) ∧
      Integrable (fun w ↦ Real.exp (ζ * w)) μ :=
  Iff.rfl

/-- A weight distribution `μ` satisfies the `Finite-MGF(ζ, S)` condition with parameters `ζ > 0`
and `S ≥ max(1, 1 / ζ)` if for all `γ ∈ (0, min(ζ / 2, 1))` and `κ ∈ [-1, 1]`,
`E[e^{γ κ W}] ≤ 1 + γ κ + S γ^2 κ^2` (Section 2.4, Lemma 2.3, lines 366–372). -/
def IsFiniteMgfDist (μ : Measure ℝ) (ζ S : ℝ) : Prop :=
  IsWeightDist μ ζ ∧
  max 1 (1 / ζ) ≤ S ∧
  ∀ γ ∈ Set.Ioo 0 (min (ζ / 2) 1), ∀ κ ∈ Set.Icc (-1 : ℝ) 1,
    Integrable (fun w ↦ Real.exp (γ * κ * w)) μ ∧
    ∫ w, Real.exp (γ * κ * w) ∂μ ≤ 1 + γ * κ + S * γ ^ 2 * κ ^ 2

@[simp, grind =]
theorem isFiniteMgfDist_iff (μ : Measure ℝ) (ζ S : ℝ) :
    IsFiniteMgfDist μ ζ S ↔
      IsWeightDist μ ζ ∧
      max 1 (1 / ζ) ≤ S ∧
      ∀ γ ∈ Set.Ioo 0 (min (ζ / 2) 1), ∀ κ ∈ Set.Icc (-1 : ℝ) 1,
        Integrable (fun w ↦ Real.exp (γ * κ * w)) μ ∧
        ∫ w, Real.exp (γ * κ * w) ∂μ ≤ 1 + γ * κ + S * γ ^ 2 * κ ^ 2 :=
  Iff.rfl

private lemma exp_le_one_add_add_sq_mul_exp_abs (x : ℝ) :
    Real.exp x ≤ 1 + x + x ^ 2 * Real.exp |x| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 2
  simp only [sum_range_succ, range_one, sum_singleton, _root_.pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one] at h
  have h_re : ((Real.exp x - (1 + x) : ℝ) : ℂ) = Complex.exp (x : ℂ) - (1 + (x : ℂ)) := by
    push_cast
    rfl
  simp only [← h_re, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  linarith [le_abs_self (Real.exp x - (1 + x))]

private lemma sq_mul_exp_half_le_eight_div_sq_mul_exp {ζ w : ℝ} (hζ : 0 < ζ) (hw : 0 ≤ w) :
    w ^ 2 * Real.exp (ζ * w / 2) ≤ (8 / ζ ^ 2) * Real.exp (ζ * w) := by
  have hquad := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ ζ * w / 2)
  have h1 : (ζ * w / 2) ^ 2 / 2 ≤ Real.exp (ζ * w / 2) := by
    linarith [show 0 ≤ 1 + ζ * w / 2 by positivity]
  have h2 : w ^ 2 ≤ (8 / ζ ^ 2) * Real.exp (ζ * w / 2) := by
    have hζ2 : 0 < ζ ^ 2 := sq_pos_of_pos hζ
    rw [div_mul_eq_mul_div, le_div_iff₀ hζ2]
    linarith [show (ζ * w / 2) ^ 2 / 2 = w ^ 2 * ζ ^ 2 / 8 by ring]
  calc
    w ^ 2 * Real.exp (ζ * w / 2)
      ≤ ((8 / ζ ^ 2) * Real.exp (ζ * w / 2)) * Real.exp (ζ * w / 2) := by
        gcongr
    _ = (8 / ζ ^ 2) * (Real.exp (ζ * w / 2) * Real.exp (ζ * w / 2)) := by ring
    _ = (8 / ζ ^ 2) * Real.exp (ζ * w) := by
        rw [← Real.exp_add]
        ring_nf

/-- Lemma 2.3 (`\label{lem:bounded_weight_moment}`): every weight distribution `μ` satisfying
`IsWeightDist μ ζ` satisfies `IsFiniteMgfDist μ ζ S` for some `S ≥ max(1, 1 / ζ)`
(Section 2.4, lines 367–372). -/
theorem bounded_weight_moment {μ : Measure ℝ} {ζ : ℝ} (hμ : IsWeightDist μ ζ) :
    ∃ S ≥ max 1 (1 / ζ), IsFiniteMgfDist μ ζ S := by
  rcases hμ with ⟨hprob, hζ, hae_nonneg, hint_id, hmean_one, hint_exp⟩
  have hint_w : Integrable (fun w : ℝ ↦ w) μ := hint_id
  let S : ℝ := max (max 1 (1 / ζ)) ((8 / ζ ^ 2) * ∫ w, Real.exp (ζ * w) ∂μ)
  refine ⟨S, le_max_left _ _, ⟨hprob, hζ, hae_nonneg, hint_id, hmean_one, hint_exp⟩,
    le_max_left _ _, ?_⟩
  intro γ hγ κ hκ
  have hγ0 : 0 < γ := hγ.1
  have hγ_half : γ ≤ ζ / 2 := (hγ.2.trans_le (min_le_left _ _)).le
  have hκ_abs : |κ| ≤ 1 := abs_le.mpr ⟨hκ.1, hκ.2⟩
  have hu_abs : |γ * κ| ≤ ζ / 2 := by
    rw [abs_mul, abs_of_pos hγ0]
    nlinarith [abs_nonneg κ]
  have hint_u : Integrable (fun w ↦ Real.exp (γ * κ * w)) μ := by
    refine hint_exp.mono' (by fun_prop) ?_
    filter_upwards [hae_nonneg] with w hw
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    have h1 : γ * κ ≤ |γ * κ| := le_abs_self _
    have h2 : |γ * κ| ≤ ζ := by linarith
    nlinarith
  refine ⟨hint_u, ?_⟩
  have h1_int : Integrable (fun w : ℝ ↦ 1 + γ * κ * w) μ :=
    (integrable_const (1 : ℝ)).add (hint_w.const_mul (γ * κ))
  have h2_int : Integrable (fun w : ℝ ↦ (γ * κ) ^ 2 * ((8 / ζ ^ 2) * Real.exp (ζ * w))) μ :=
    (hint_exp.const_mul (8 / ζ ^ 2)).const_mul ((γ * κ) ^ 2)
  have hdom_int : Integrable (fun w : ℝ ↦ 1 + γ * κ * w +
      (γ * κ) ^ 2 * ((8 / ζ ^ 2) * Real.exp (ζ * w))) μ :=
    h1_int.add h2_int
  have hae_le : ∀ᵐ w ∂μ, Real.exp (γ * κ * w) ≤
      1 + γ * κ * w + (γ * κ) ^ 2 * ((8 / ζ ^ 2) * Real.exp (ζ * w)) := by
    filter_upwards [hae_nonneg] with w hw
    have h1 := exp_le_one_add_add_sq_mul_exp_abs (γ * κ * w)
    have habs_w : |γ * κ * w| ≤ ζ * w / 2 := by
      rw [abs_mul, abs_of_nonneg hw]
      nlinarith
    have h2 : (γ * κ * w) ^ 2 * Real.exp |γ * κ * w| ≤
        (γ * κ) ^ 2 * (w ^ 2 * Real.exp (ζ * w / 2)) := by
      calc
        (γ * κ * w) ^ 2 * Real.exp |γ * κ * w|
          ≤ (γ * κ * w) ^ 2 * Real.exp (ζ * w / 2) := by
            gcongr
        _ = (γ * κ) ^ 2 * (w ^ 2 * Real.exp (ζ * w / 2)) := by ring
    have h3 : (γ * κ) ^ 2 * (w ^ 2 * Real.exp (ζ * w / 2)) ≤
        (γ * κ) ^ 2 * ((8 / ζ ^ 2) * Real.exp (ζ * w)) :=
      mul_le_mul_of_nonneg_left (sq_mul_exp_half_le_eight_div_sq_mul_exp hζ hw) (sq_nonneg _)
    linarith
  have hint_le := integral_mono_ae hint_u hdom_int hae_le
  have h_eval : (∫ w, (1 + γ * κ * w +
      (γ * κ) ^ 2 * ((8 / ζ ^ 2) * Real.exp (ζ * w))) ∂μ) =
      1 + γ * κ + ((8 / ζ ^ 2) * ∫ w, Real.exp (ζ * w) ∂μ) * γ ^ 2 * κ ^ 2 := by
    change (∫ w, ((fun w : ℝ ↦ 1 + γ * κ * w) w +
      (fun w : ℝ ↦ (γ * κ) ^ 2 * ((8 / ζ ^ 2) * Real.exp (ζ * w))) w) ∂μ) = _
    rw [integral_add h1_int h2_int]
    change (∫ w, ((fun _ : ℝ ↦ (1 : ℝ)) w + (fun w : ℝ ↦ (γ * κ) * w) w) ∂μ) +
      ∫ w, (γ * κ) ^ 2 * ((8 / ζ ^ 2) * Real.exp (ζ * w)) ∂μ = _
    rw [integral_add (integrable_const (1 : ℝ)) (hint_w.const_mul (γ * κ)),
      integral_const, probReal_univ, one_smul, integral_const_mul, hmean_one,
      integral_const_mul, integral_const_mul]
    ring
  have hS_le : (8 / ζ ^ 2) * ∫ w, Real.exp (ζ * w) ∂μ ≤ S := le_max_right _ _
  calc
    ∫ w, Real.exp (γ * κ * w) ∂μ
      ≤ 1 + γ * κ + ((8 / ζ ^ 2) * ∫ w, Real.exp (ζ * w) ∂μ) * γ ^ 2 * κ ^ 2 :=
        hint_le.trans_eq h_eval
    _ ≤ 1 + γ * κ + S * γ ^ 2 * κ ^ 2 := by
        have hgk_nonneg : 0 ≤ γ ^ 2 * κ ^ 2 := by positivity
        nlinarith

/-- The unit weight distribution `Measure.dirac 1` satisfies `IsWeightDist` with `ζ = 1`
(Section 2.1 and Section 2.4). -/
theorem isWeightDist_dirac_one :
    IsWeightDist (Measure.dirac (1 : ℝ)) 1 := by
  refine ⟨inferInstance, one_pos, ?_, integrable_dirac (by simp), ?_, integrable_dirac (by simp)⟩
  · rw [ae_dirac_iff measurableSet_Ici]
    exact zero_le_one
  · simp [integral_dirac]

/-- The unit weight distribution `Measure.dirac 1` satisfies `IsFiniteMgfDist` with `ζ = 1` and
`S = 2` (Section 2.4). -/
theorem isFiniteMgfDist_dirac_one :
    IsFiniteMgfDist (Measure.dirac (1 : ℝ)) 1 2 := by
  refine ⟨isWeightDist_dirac_one, by norm_num, ?_⟩
  intro γ hγ κ hκ
  refine ⟨integrable_dirac (by simp), ?_⟩
  rw [integral_dirac, mul_one]
  have hγ0 : 0 < γ := hγ.1
  have hγ_half : γ ≤ 1 / 2 := (hγ.2.trans_le (min_le_left _ _)).le
  have hκ_abs : |κ| ≤ 1 := abs_le.mpr ⟨hκ.1, hκ.2⟩
  have hu_abs : |γ * κ| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hγ0]
    nlinarith [abs_nonneg κ]
  have hexp_abs : Real.exp |γ * κ| ≤ 2 := by
    have h1 := Real.add_one_le_exp (-|γ * κ|)
    have h2 : (1 / 2 : ℝ) * Real.exp |γ * κ| ≤ Real.exp (-|γ * κ|) * Real.exp |γ * κ| := by
      gcongr
      linarith
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    linarith
  have hquad := exp_le_one_add_add_sq_mul_exp_abs (γ * κ)
  calc
    Real.exp (γ * κ)
      ≤ 1 + γ * κ + (γ * κ) ^ 2 * Real.exp |γ * κ| := hquad
    _ ≤ 1 + γ * κ + (γ * κ) ^ 2 * 2 := by gcongr
    _ = 1 + γ * κ + 2 * γ ^ 2 * κ ^ 2 := by ring

/-- The probability allocation vector with random tie-breaking `p̃(y)` obtained by averaging `p`
over each equivalence class of bins having equal load in `y`
(Section 2.4, equation (1), line 400). -/
def tieBrokenProbVec {n : ℕ} (p y : Fin n → ℝ) (i : Fin n) : ℝ :=
  (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ y j = y i), p j) /
    ((Finset.univ.filter (fun j : Fin n ↦ y j = y i)).card : ℝ)

theorem tieBrokenProbVec_def {n : ℕ} (p y : Fin n → ℝ) :
    tieBrokenProbVec p y =
      fun i ↦
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ y j = y i), p j) /
          ((Finset.univ.filter (fun j : Fin n ↦ y j = y i)).card : ℝ) :=
  rfl

@[simp, grind =]
theorem tieBrokenProbVec_apply {n : ℕ} (p y : Fin n → ℝ) (i : Fin n) :
    tieBrokenProbVec p y i =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ y j = y i), p j) /
        ((Finset.univ.filter (fun j : Fin n ↦ y j = y i)).card : ℝ) :=
  rfl

private lemma card_filter_eq_pos {n : ℕ} (y : Fin n → ℝ) (i : Fin n) :
    0 < ((Finset.univ.filter (fun j : Fin n ↦ y j = y i)).card : ℝ) := by
  exact_mod_cast Finset.card_pos.mpr ⟨i, by simp⟩

/-- If all bins have equal load (`∀ i j, y i = y j`), then random tie-breaking turns any
probability allocation vector `p` into the uniform `One-Choice` allocation vector `oneChoiceVec n`
(Section 2.4, line 400). -/
theorem tieBrokenProbVec_const {n : ℕ} {p y : Fin n → ℝ}
    (hp : IsProbVec p) (hy : ∀ i j : Fin n, y i = y j) :
    tieBrokenProbVec p y = oneChoiceVec n := by
  ext i
  have hfilter : Finset.univ.filter (fun j : Fin n ↦ y j = y i) = Finset.univ := by
    ext j
    simp [hy j i]
  simp [tieBrokenProbVec, hfilter, hp.sum_eq_one, oneChoiceVec]

/-- Remark 3.5(ii): for any vector `f : Fin n → ℝ` that is constant on bins of equal load in `y`,
expectation against `tieBrokenProbVec p y` equals expectation against `p`
(Section 3, Remark 3.5, lines 581–583). -/
theorem sum_mul_tieBrokenProbVec_eq {n : ℕ} (p y f : Fin n → ℝ)
    (hf : ∀ i j : Fin n, y i = y j → f i = f j) :
    (∑ i : Fin n, f i * tieBrokenProbVec p y i) = ∑ i : Fin n, f i * p i := by
  have hterm : ∀ i : Fin n,
      f i * tieBrokenProbVec p y i =
        ∑ j : Fin n,
          if y j = y i then
            (f j * p j) / ((Finset.univ.filter (fun k : Fin n ↦ y k = y j)).card : ℝ)
          else 0 := by
    intro i
    rw [tieBrokenProbVec_apply, mul_div_assoc', mul_sum, sum_div, sum_filter]
    refine sum_congr rfl fun j _ ↦ ?_
    split_ifs with hji
    · have hfeq : f i = f j := hf i j hji.symm
      have hfil : Finset.univ.filter (fun k : Fin n ↦ y k = y i) =
          Finset.univ.filter (fun k : Fin n ↦ y k = y j) := by
        ext k
        simp [hji]
      rw [hfeq, hfil]
    · rfl
  simp_rw [hterm]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← sum_filter]
  have hfil_symm : Finset.univ.filter (fun i : Fin n ↦ y j = y i) =
      Finset.univ.filter (fun k : Fin n ↦ y k = y j) := by
    ext k
    simp [eq_comm]
  rw [hfil_symm, sum_const, nsmul_eq_mul,
    mul_div_cancel₀ _ (card_filter_eq_pos y j).ne']

/-- Random tie-breaking preserves the probability vector property `IsProbVec` (Section 2.4). -/
theorem isProbVec_tieBrokenProbVec {n : ℕ} {p : Fin n → ℝ} (hp : IsProbVec p) (y : Fin n → ℝ) :
    IsProbVec (tieBrokenProbVec p y) := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · exact div_nonneg (sum_nonneg fun j _ ↦ hp.nonneg j) (card_filter_eq_pos y i).le
  · have h := sum_mul_tieBrokenProbVec_eq p y (fun _ ↦ 1) (fun _ _ _ ↦ rfl)
    simpa [hp.sum_eq_one] using h

/-- Remark 3.5(i): random tie-breaking preserves Condition `C₃` with the same parameter `C > 1`
(Section 3, Remark 3.5, lines 581–583). -/
theorem satisfiesC3_tieBrokenProbVec {n : ℕ} {p : Fin n → ℝ} {C : ℝ}
    (hp : SatisfiesC3 p C) (y : Fin n → ℝ) :
    SatisfiesC3 (tieBrokenProbVec p y) C := by
  refine ⟨hp.1, fun i ↦ ?_⟩
  let S := Finset.univ.filter (fun j : Fin n ↦ y j = y i)
  have hS_pos : 0 < (S.card : ℝ) := card_filter_eq_pos y i
  have h_diff : tieBrokenProbVec p y i - 1 / (n : ℝ) =
      (∑ j ∈ S, (p j - 1 / (n : ℝ))) / (S.card : ℝ) := by
    rw [tieBrokenProbVec_apply, sum_sub_distrib, sum_const, nsmul_eq_mul]
    change (∑ j ∈ S, p j) / (S.card : ℝ) - 1 / (n : ℝ) =
      ((∑ j ∈ S, p j) - (S.card : ℝ) * (1 / (n : ℝ))) / (S.card : ℝ)
    rw [sub_div, mul_div_cancel_left₀ _ hS_pos.ne']
  rw [h_diff, abs_div, abs_of_pos hS_pos, div_le_iff₀ hS_pos]
  calc
    |∑ j ∈ S, (p j - 1 / (n : ℝ))|
      ≤ ∑ j ∈ S, |p j - 1 / (n : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ S, (C - 1) / (n : ℝ) := sum_le_sum fun j _ ↦ hp.2 j
    _ = (C - 1) / (n : ℝ) * (S.card : ℝ) := by
      rw [sum_const, nsmul_eq_mul, mul_comm]

/-- The raw (pre-sorting) normalized load vector `z` after allocating the first `r` balls of a
batch of `b` weighted balls with bin choices `bins : Fin b → Fin n` and ball weights
`weights : Fin b → ℝ` starting from normalized load vector `y : Fin n → ℝ`
(Section 2.4, lines 390–392 and 415–417). -/
def batchRawUpdate {n b : ℕ} (y : Fin n → ℝ) (bins : Fin b → Fin n) (weights : Fin b → ℝ)
    (r : ℕ) (i : Fin n) : ℝ :=
  y i + ∑ j ∈ Finset.univ.filter (fun j : Fin b ↦ (j : ℕ) < r),
    ((if bins j = i then weights j else 0) - weights j / (n : ℝ))

theorem batchRawUpdate_def {n b : ℕ} (y : Fin n → ℝ) (bins : Fin b → Fin n) (weights : Fin b → ℝ)
    (r : ℕ) :
    batchRawUpdate y bins weights r =
      fun i ↦ y i + ∑ j ∈ Finset.univ.filter (fun j : Fin b ↦ (j : ℕ) < r),
        ((if bins j = i then weights j else 0) - weights j / (n : ℝ)) :=
  rfl

@[simp, grind =]
theorem batchRawUpdate_apply {n b : ℕ} (y : Fin n → ℝ) (bins : Fin b → Fin n) (weights : Fin b → ℝ)
    (r : ℕ) (i : Fin n) :
    batchRawUpdate y bins weights r i =
      y i + ∑ j ∈ Finset.univ.filter (fun j : Fin b ↦ (j : ℕ) < r),
        ((if bins j = i then weights j else 0) - weights j / (n : ℝ)) :=
  rfl

@[simp]
theorem batchRawUpdate_zero {n b : ℕ} (y : Fin n → ℝ) (bins : Fin b → Fin n)
    (weights : Fin b → ℝ) :
    batchRawUpdate y bins weights 0 = y := by
  ext i
  simp [batchRawUpdate]

theorem batchRawUpdate_succ {n b : ℕ} (y : Fin n → ℝ) (bins : Fin b → Fin n)
    (weights : Fin b → ℝ) (r : Fin b) (i : Fin n) :
    batchRawUpdate y bins weights ((r : ℕ) + 1) i =
      batchRawUpdate y bins weights (r : ℕ) i +
        ((if bins r = i then weights r else 0) - weights r / (n : ℝ)) := by
  simp only [batchRawUpdate_apply]
  have hfil : Finset.univ.filter (fun j : Fin b ↦ (j : ℕ) < (r : ℕ) + 1) =
      insert r (Finset.univ.filter (fun j : Fin b ↦ (j : ℕ) < (r : ℕ))) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  have hr_not_mem : r ∉ Finset.univ.filter (fun j : Fin b ↦ (j : ℕ) < (r : ℕ)) := by
    simp
  rw [hfil, sum_insert hr_not_mem]
  ring

theorem sum_batchRawUpdate_eq {n b : ℕ} (hn : 1 ≤ n) (y : Fin n → ℝ)
    (bins : Fin b → Fin n) (weights : Fin b → ℝ) (r : ℕ) :
    (∑ i : Fin n, batchRawUpdate y bins weights r i) = ∑ i : Fin n, y i := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [batchRawUpdate_apply, sum_add_distrib]
  rw [sum_comm]
  have hzero : (∑ x ∈ Finset.univ.filter (fun j : Fin b ↦ (j : ℕ) < r),
      ∑ i : Fin n, ((if bins x = i then weights x else 0) - weights x / (n : ℝ))) = 0 := by
    refine sum_eq_zero fun j _ ↦ ?_
    rw [sum_sub_distrib, sum_ite_eq, sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_div_cancel₀ _ hn0]
    simp [mem_univ (bins j)]
  rw [hzero, add_zero]

/-- The decreasingly sorted normalized load vector `y^{t+b}` after allocating the first `r` balls
of a batch of `b` weighted balls (Section 2.4, lines 393 and 418). -/
def batchSortedUpdate {n b : ℕ} (y : Fin n → ℝ) (bins : Fin b → Fin n) (weights : Fin b → ℝ)
    (r : ℕ) : Fin n → ℝ :=
  sortDesc (batchRawUpdate y bins weights r)

theorem batchSortedUpdate_def {n b : ℕ} (y : Fin n → ℝ) (bins : Fin b → Fin n)
    (weights : Fin b → ℝ) (r : ℕ) :
    batchSortedUpdate y bins weights r = sortDesc (batchRawUpdate y bins weights r) :=
  rfl

@[simp, grind =]
theorem batchSortedUpdate_apply {n b : ℕ} (y : Fin n → ℝ) (bins : Fin b → Fin n)
    (weights : Fin b → ℝ) (r : ℕ) (i : Fin n) :
    batchSortedUpdate y bins weights r i = sortDesc (batchRawUpdate y bins weights r) i :=
  rfl

theorem isSortedNormalized_batchSortedUpdate {n b : ℕ} (hn : 1 ≤ n) {y : Fin n → ℝ}
    (hy : (∑ i : Fin n, y i) = 0) (bins : Fin b → Fin n) (weights : Fin b → ℝ) (r : ℕ) :
    IsSortedNormalized (batchSortedUpdate y bins weights r) := by
  apply isSortedNormalized_sortDesc_of_sum_eq_zero
  rw [sum_batchRawUpdate_eq hn, hy]

end Papers.arxiv_2302_04399
