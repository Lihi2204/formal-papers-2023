module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Norbert Hegyvári, "On arithmetic sums of
   Cantor-type sequences of integers", arXiv:2307.07237, https://arxiv.org/abs/2307.07237.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_07237/README.md.
-/

public import PaperLib.NumberTheory.Additive.CompleteSequence.Basic
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Cantor-Type Sequences of Integers and Subset Sums

This module formalizes the definition of Cantor-type sequences of integers, prefix subset-sum
constructions, forward and converse counterexamples, and the repaired converse characterization
for finite subset sums of superincreasing sequences from Norbert Hegyvári's preprint
`arXiv:2307.07237` (under standard Lean axioms).

## Main declarations

- `Papers.arxiv_2307_07237.setSubsetSums`: finite subset sums `FS(B)` of an integer set
  `B : Set ℕ`, with API lemmas connecting it to `Nat.subsetSums` for strictly monotone sequences.
- `Papers.arxiv_2307_07237.IsMaxGap`,
  `Papers.arxiv_2307_07237.IsLargestNoLongerGapPrefix`,
  `Papers.arxiv_2307_07237.IsPiecewiseShiftInvariant`,
  `Papers.arxiv_2307_07237.IsCantorTypeSeq`: maximal open integer gaps, largest left-adjacent
  intervals free of gaps of at least equal length, piecewise shift invariance, and Cantor-type
  sequences of integers.
- `Papers.arxiv_2307_07237.prefixSet1`, `prefixSet2`, `prefixSet3`, `prefixSet4`,
  `p4_r14_construction_counterexample`, `exists_setSubsetSums_eq_prefixSet4`: prefix subset-sum
  realizations, the `r = 14` (`n = 4`) gap-7 counterexample in the `B_4` construction, and a
  repaired realization for all `r ≥ 10`.
- `Papers.arxiv_2307_07237.counterexampleA`,
  `isCantorTypeSeq_counterexampleA`, `not_exists_setSubsetSums_eq_counterexampleA`:
  explicit Cantor-type sequence with prefix `P_1` that is not `setSubsetSums B` for any `B`.
- `Papers.arxiv_2307_07237.counterexampleB`,
  `not_isPiecewiseShiftInvariant_subsetSums_counterexampleB`:
  explicit superincreasing sequence `1, 3, 5, 27, 81, ...` whose finite subset sums are not
  piecewise shift invariant.
- `Papers.arxiv_2307_07237.isCantorTypeSeq_subsetSums`: repaired converse showing that if
  `b 0 = 1`, `∀ i, ∑ j ∈ Finset.range (i + 1), b j < b (i + 1)`, and the gap lengths
  `i ↦ b (i + 1) - ∑ j ∈ Finset.range (i + 1), b j` are monotone nondecreasing, then
  `Nat.subsetSums b` is a Cantor-type sequence of integers.

## Source correspondence

- `main.tex` (`arXiv:2307.07237`):
  - Section 1 (definitions of piecewise shift invariance and Cantor-type sequences of integers):
    `IsMaxGap`, `IsLargestNoLongerGapPrefix`, `IsPiecewiseShiftInvariant`, `IsCantorTypeSeq`.
  - Section 1 (prefixes `P_1`, `P_2`, `P_3`, `P_4`) and Proof of Proposition 1:
    `prefixSet1`, `prefixSet2`, `prefixSet3`, `prefixSet4`, `setSubsetSums_prefixWitness1`,
    `setSubsetSums_prefixWitness2`, `setSubsetSums_prefixWitness3`,
    `p4_r14_construction_counterexample`, `exists_setSubsetSums_eq_prefixSet4`.
  - Proposition 1 (forward direction): `counterexampleA`, `isCantorTypeSeq_counterexampleA`,
    `not_exists_setSubsetSums_eq_counterexampleA`.
  - Proposition 1 (converse direction): `counterexampleB`,
    `not_isPiecewiseShiftInvariant_subsetSums_counterexampleB`, `isCantorTypeSeq_subsetSums`.

## Formalization Notes

- In Proposition 1, the forward statement claiming every Cantor-type sequence of integers with
  prefix `P_1`, `P_2`, `P_3`, or `P_4` equals `FS(B)` for some `B ⊆ ℕ` fails for
  `counterexampleA = {n | n % 10 ∈ {0, 1, 3, 4, 6, 7}}`.
- In the proof of Proposition 1, `B_4 = {0, ..., n - 1, n + s, k : k > r + 1}` fails when `r = 14`
  (`n = 4`, `s = 4`), omitting `7`, and `B_3 = {0, 1, 2, 4, k : k > 7}` contains `8` so its subset
  sums equal `ℕ` rather than `P_3` (`k > 8` is required for `P_3`).
- In Proposition 1, the converse requires monotonicity of the gap lengths
  `b (i + 1) - ∑ j ≤ i, b j`, failing for `counterexampleB = [1, 3, 5, 27, 81, ...]`.
-/

@[expose] public section

namespace Papers.arxiv_2307_07237

open PaperLib

/-! ### 1. Finite Subset Sums of Sets -/

/-- The set of all finite subset sums `∑ b ∈ F, b` over finite subsets `F ⊆ B` of `B : Set ℕ`. -/
def setSubsetSums (B : Set ℕ) : Set ℕ :=
  {m | ∃ F : Finset ℕ, (↑F : Set ℕ) ⊆ B ∧ ∑ b ∈ F, b = m}

/-- Definitional equality for `setSubsetSums`. -/
theorem setSubsetSums_def (B : Set ℕ) :
    setSubsetSums B = {m | ∃ F : Finset ℕ, (↑F : Set ℕ) ⊆ B ∧ ∑ b ∈ F, b = m} :=
  rfl

/-- Membership characterization for `setSubsetSums`. -/
@[simp, grind =]
theorem mem_setSubsetSums_iff {B : Set ℕ} {m : ℕ} :
    m ∈ setSubsetSums B ↔ ∃ F : Finset ℕ, (↑F : Set ℕ) ⊆ B ∧ ∑ b ∈ F, b = m :=
  Iff.rfl

/-- Zero is always a finite subset sum of any `B : Set ℕ`. -/
theorem zero_mem_setSubsetSums (B : Set ℕ) : 0 ∈ setSubsetSums B :=
  ⟨∅, by simp⟩

/-- Every element of `B` belongs to `setSubsetSums B`. -/
theorem mem_setSubsetSums_of_mem {B : Set ℕ} {b : ℕ} (hb : b ∈ B) : b ∈ setSubsetSums B :=
  ⟨{b}, by simp [hb], by simp⟩

/-- `B` is contained in `setSubsetSums B`. -/
theorem subset_setSubsetSums (B : Set ℕ) : B ⊆ setSubsetSums B :=
  fun _ hb ↦ mem_setSubsetSums_of_mem hb

/-- Monotonicity of `setSubsetSums` with respect to set inclusion. -/
theorem setSubsetSums_mono {B C : Set ℕ} (h : B ⊆ C) : setSubsetSums B ⊆ setSubsetSums C :=
  fun _ ⟨F, hFB, hF⟩ ↦ ⟨F, hFB.trans h, hF⟩

/-- Inserting `0` into `B` does not change `setSubsetSums B`. -/
theorem setSubsetSums_insert_zero (B : Set ℕ) : setSubsetSums (insert 0 B) = setSubsetSums B := by
  refine Set.Subset.antisymm ?_ (setSubsetSums_mono (Set.subset_insert 0 B))
  rintro m ⟨F, hF, rfl⟩
  refine ⟨F.erase 0, fun x hx ↦ ?_, ?_⟩
  · have hxF := Finset.mem_erase.mp hx
    rcases hF hxF.2 with rfl | hxB <;> [exact absurd rfl hxF.1; exact hxB]
  · by_cases h0 : 0 ∈ F
    · simpa using Finset.add_sum_erase F (fun x ↦ x) h0
    · rw [Finset.erase_eq_of_notMem h0]

/-- Adding a fresh element `x ∉ B` to `B` adjoins `setSubsetSums B + {x}` to `setSubsetSums B`. -/
theorem setSubsetSums_insert_of_notMem {x : ℕ} {B : Set ℕ} (hx : x ∉ B) :
    setSubsetSums (insert x B) = setSubsetSums B ∪ (fun m ↦ m + x) '' setSubsetSums B := by
  ext m; constructor
  · rintro ⟨F, hF, rfl⟩
    by_cases hxF : x ∈ F
    · refine Or.inr ⟨∑ b ∈ F.erase x, b, ⟨F.erase x, fun y hy ↦ ?_, rfl⟩,
        by dsimp only; rw [add_comm, Finset.add_sum_erase F (fun y ↦ y) hxF]⟩
      have hyF := Finset.mem_erase.mp hy
      rcases hF hyF.2 with rfl | hyB <;> [exact absurd rfl hyF.1; exact hyB]
    · refine Or.inl ⟨F, fun y hy ↦ ?_, rfl⟩
      rcases hF hy with rfl | hyB <;> [exact absurd hy hxF; exact hyB]
  · rintro (⟨F, hFB, rfl⟩ | ⟨s, ⟨F, hFB, rfl⟩, rfl⟩)
    · exact ⟨F, hFB.trans (Set.subset_insert x B), rfl⟩
    · refine ⟨insert x F, fun y hy ↦ ?_,
        by rw [Finset.sum_insert (fun hmem ↦ hx (hFB hmem)), add_comm]⟩
      rcases Finset.mem_insert.mp hy with rfl | hyF
      · exact Set.mem_insert y B
      · exact Set.mem_insert_of_mem x (hFB hyF)

/-- For any injective sequence `b : ℕ → ℕ`, the set-based finite subset sums of `Set.range b`
coincide with `Nat.subsetSums b`. -/
theorem setSubsetSums_range_eq_subsetSums {b : ℕ → ℕ} (hb : Function.Injective b) :
    setSubsetSums (Set.range b) = Nat.subsetSums b := by
  ext m; constructor
  · rintro ⟨F, hF, rfl⟩
    classical
    choose g hg using fun x (hx : x ∈ F) ↦ hF hx
    refine ⟨F.attach.image (fun p ↦ g p.1 p.2), ?_⟩
    rw [Finset.sum_image]
    · rw [← Finset.sum_attach F (fun x ↦ x)]
      exact Finset.sum_congr rfl fun p _ ↦ hg p.1 p.2
    · intro a _ b' _ hab; dsimp only at hab
      exact Subtype.ext (by rw [← hg a.1 a.2, ← hg b'.1 b'.2, hab])
  · rintro ⟨F, rfl⟩
    exact ⟨F.image b, fun y hy ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact Set.mem_range_self i,
      Finset.sum_image fun i _ j _ hij ↦ hb hij⟩

/-- For a strictly monotone sequence `b : ℕ → ℕ`, `setSubsetSums (Set.range b) = Nat.subsetSums b`.
-/
theorem setSubsetSums_range_eq_subsetSums_of_strictMono {b : ℕ → ℕ} (hb : StrictMono b) :
    setSubsetSums (Set.range b) = Nat.subsetSums b :=
  setSubsetSums_range_eq_subsetSums hb.injective

/-! ### 2. Maximal Gaps, Piecewise Shift Invariance, and Cantor-Type Sequences -/

/-- `IsMaxGap A x y` holds when `(x, y)` is a maximal nonempty open integer gap of `A`:
`x + 1 < y`, `x ∈ A`, `y ∈ A`, and no integer strictly between `x` and `y` belongs to `A`. -/
def IsMaxGap (A : Set ℕ) (x y : ℕ) : Prop :=
  x + 1 < y ∧ x ∈ A ∧ y ∈ A ∧ ∀ z, x < z → z < y → z ∉ A

/-- Definitional equality for `IsMaxGap`. -/
theorem isMaxGap_def (A : Set ℕ) (x y : ℕ) :
    IsMaxGap A x y = (x + 1 < y ∧ x ∈ A ∧ y ∈ A ∧ ∀ z, x < z → z < y → z ∉ A) :=
  rfl

/-- Maximal gaps satisfy `x + 1 < y`, so `Set.Ioo x y` is nonempty. -/
theorem IsMaxGap.nonempty_Ioo {A : Set ℕ} {x y : ℕ} (h : IsMaxGap A x y) :
    (Set.Ioo x y).Nonempty :=
  ⟨x + 1, Nat.lt_succ_self x, h.1⟩

/-- Every element strictly between `x` and `y` lies outside `A` when `IsMaxGap A x y`. -/
theorem IsMaxGap.Ioo_subset_compl {A : Set ℕ} {x y : ℕ} (h : IsMaxGap A x y) :
    Set.Ioo x y ⊆ Aᶜ :=
  fun _ hz ↦ h.2.2.2 _ hz.1 hz.2

/-- Two maximal gaps of the same set `A` are either identical or ordered as disjoint open intervals
(`y₁ ≤ x₂ ∨ y₂ ≤ x₁`). -/
theorem IsMaxGap.ordered_or_eq {A : Set ℕ} {x₁ y₁ x₂ y₂ : ℕ}
    (h₁ : IsMaxGap A x₁ y₁) (h₂ : IsMaxGap A x₂ y₂) :
    (y₁ ≤ x₂ ∨ y₂ ≤ x₁) ∨ (x₁ = x₂ ∧ y₁ = y₂) := by
  have h1 := h₁.1; have h2 := h₂.1
  rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
  · left; left; by_contra hlt2; exact h₁.2.2.2 x₂ hlt (Nat.lt_of_not_le hlt2) h₂.2.1
  · right; refine ⟨rfl, ?_⟩
    rcases lt_trichotomy y₁ y₂ with hlt | rfl | hgt
    · exact absurd h₁.2.2.1 (h₂.2.2.2 y₁ (by omega) hlt)
    · rfl
    · exact absurd h₂.2.2.1 (h₁.2.2.2 y₂ (by omega) hgt)
  · left; right; by_contra hlt2; exact h₂.2.2.2 x₁ hgt (Nat.lt_of_not_le hlt2) h₁.2.1

/-- Two maximal gaps of the same set `A` are either identical or disjoint as open intervals. -/
theorem IsMaxGap.disjoint_or_eq {A : Set ℕ} {x₁ y₁ x₂ y₂ : ℕ}
    (h₁ : IsMaxGap A x₁ y₁) (h₂ : IsMaxGap A x₂ y₂) :
    Disjoint (Set.Ioo x₁ y₁) (Set.Ioo x₂ y₂) ∨ (x₁ = x₂ ∧ y₁ = y₂) := by
  rcases h₁.ordered_or_eq h₂ with (hle | hle) | heq
  · left; rw [Set.disjoint_left]; rintro z ⟨_, hzy₁⟩ ⟨hx₂z, _⟩; omega
  · left; rw [Set.disjoint_left]; rintro z ⟨hx₁z, _⟩ ⟨_, hzy₂⟩; omega
  · right; exact heq

/-- Comparing lengths of two maximal gaps via endpoint differences `y - x` coincides with comparing
cardinalities of their open integer intervals `Finset.Ioo x y`. -/
theorem IsMaxGap.le_iff_card_Ioo_le {A : Set ℕ} {x₁ y₁ x₂ y₂ : ℕ}
    (h₁ : IsMaxGap A x₁ y₁) (h₂ : IsMaxGap A x₂ y₂) :
    y₁ - x₁ ≤ y₂ - x₂ ↔ (Finset.Ioo x₁ y₁).card ≤ (Finset.Ioo x₂ y₂).card := by
  have := h₁.1; have := h₂.1
  rw [Nat.card_Ioo, Nat.card_Ioo]; omega

/-- `IsLargestNoLongerGapPrefix A α x y` means `[α, x]` is the largest closed interval left
adjacent to `(x, y)` containing no maximal gap of `A` of length at least `y - x`, i.e., `α ≤ x`
is minimal such that every maximal gap `(x', y')` with `y' ≤ x` and `y - x ≤ y' - x'` satisfies
`y' ≤ α`. -/
def IsLargestNoLongerGapPrefix (A : Set ℕ) (α x y : ℕ) : Prop :=
  α ≤ x ∧
    (∀ x' y', α ≤ x' → y' ≤ x → IsMaxGap A x' y' → y' - x' < y - x) ∧
    (α = 0 ∨ ∃ x', IsMaxGap A x' α ∧ y - x ≤ α - x')

/-- Definitional equality for `IsLargestNoLongerGapPrefix`. -/
theorem isLargestNoLongerGapPrefix_def (A : Set ℕ) (α x y : ℕ) :
    IsLargestNoLongerGapPrefix A α x y =
      (α ≤ x ∧
        (∀ x' y', α ≤ x' → y' ≤ x → IsMaxGap A x' y' → y' - x' < y - x) ∧
        (α = 0 ∨ ∃ x', IsMaxGap A x' α ∧ y - x ≤ α - x')) :=
  rfl

/-- For any gap `(x, y)` of `A`, there is at most one `α` satisfying
`IsLargestNoLongerGapPrefix A α x y`. -/
theorem IsLargestNoLongerGapPrefix.unique {A : Set ℕ} {α₁ α₂ x y : ℕ}
    (h₁ : IsLargestNoLongerGapPrefix A α₁ x y) (h₂ : IsLargestNoLongerGapPrefix A α₂ x y) :
    α₁ = α₂ := by
  wlog hlt : α₁ < α₂ generalizing α₁ α₂
  · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt <;> [rfl; exact (this h₂ h₁ hgt).symm]
  rcases h₂.2.2 with rfl | ⟨x', hx', hlen⟩
  · omega
  · have hx₁ : α₁ ≤ x' := by
      rcases h₁.2.2 with rfl | ⟨x₀, hx₀, _⟩
      · exact Nat.zero_le _
      · by_contra hlt2; exact hx'.2.2.2 α₁ (not_le.mp hlt2) hlt hx₀.2.2.1
    have := h₁.2.1 x' α₂ hx₁ h₂.1 hx'; omega

/-- Any `α` satisfying `IsLargestNoLongerGapPrefix A α x y` lies above the right endpoint of every
maximal gap `(x', y')` with `y' ≤ x` and length at least `y - x`. -/
theorem IsLargestNoLongerGapPrefix.le_of_long_gap {A : Set ℕ} {α x y x' y' : ℕ}
    (h : IsLargestNoLongerGapPrefix A α x y) (hg : IsMaxGap A x' y') (hyx : y' ≤ x)
    (hlen : y - x ≤ y' - x') : y' ≤ α := by
  by_contra hlt
  have hαy : α < y' := not_le.mp hlt
  have hαx : α ≤ x' := by
    rcases h.2.2 with rfl | ⟨x₀, hx₀, _⟩
    · exact Nat.zero_le _
    · by_contra hlt2; exact hg.2.2.2 α (not_le.mp hlt2) hαy hx₀.2.2.1
  have := h.2.1 x' y' hαx hyx hg; omega

/-- Existence of `α` satisfying `IsLargestNoLongerGapPrefix A α x y` for any `A` and `x, y : ℕ`.
-/
theorem exists_isLargestNoLongerGapPrefix (A : Set ℕ) (x y : ℕ) :
    ∃ α, IsLargestNoLongerGapPrefix A α x y := by
  classical
  let S := (Finset.range (x + 1)).filter (fun y' ↦ ∃ x', IsMaxGap A x' y' ∧ y - x ≤ y' - x')
  by_cases hS : S.Nonempty
  · refine ⟨S.max' hS, Nat.lt_succ_iff.mp (Finset.mem_range.mp
        (Finset.mem_filter.mp (Finset.max'_mem S hS)).1),
      fun x' y' hx' hyx hg ↦ ?_, Or.inr (Finset.mem_filter.mp (Finset.max'_mem S hS)).2⟩
    by_contra hlen
    have hle := Finset.le_max' S y' (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hyx), ⟨x', hg, not_lt.mp hlen⟩⟩)
    have := hg.1; omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    refine ⟨0, Nat.zero_le _, fun x' y' _ hyx hg ↦ ?_, Or.inl rfl⟩
    by_contra hlen
    have hy'S : y' ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hyx), ⟨x', hg, not_lt.mp hlen⟩⟩
    rw [hS] at hy'S; simp at hy'S

/-- Equivalence between `IsLargestNoLongerGapPrefix` and being minimal `α ≤ x` dominating the right
endpoints of all preceding gaps of length at least `y - x`. -/
theorem isLargestNoLongerGapPrefix_iff_min {A : Set ℕ} {α x y : ℕ} :
    IsLargestNoLongerGapPrefix A α x y ↔
      α ≤ x ∧
        (∀ x' y', IsMaxGap A x' y' → y' ≤ x → y - x ≤ y' - x' → y' ≤ α) ∧
        (α = 0 ∨ ∃ x', IsMaxGap A x' α ∧ y - x ≤ α - x') := by
  refine ⟨fun h ↦ ⟨h.1, fun _ _ hg hyx hlen ↦ h.le_of_long_gap hg hyx hlen, h.2.2⟩,
    fun ⟨hαx, hdom, hmin⟩ ↦ ⟨hαx, fun x' y' hx' hyx hg ↦ ?_, hmin⟩⟩
  by_contra hlen
  have := hdom x' y' hg hyx (not_lt.mp hlen); have := hg.1; omega

/-- A set `A : Set ℕ` is piecewise shift invariant if for every maximal gap `(x, y)` of `A` and
its largest left-adjacent interval `[α, x]` free of gaps of length at least `y - x`, shifting by
`t = y - α` maps `A ∩ [α, x]` into `A` and `(x, y)` into another maximal gap `(x', y')` of `A`.
-/
def IsPiecewiseShiftInvariant (A : Set ℕ) : Prop :=
  ∀ ⦃α x y : ℕ⦄, IsMaxGap A x y → IsLargestNoLongerGapPrefix A α x y →
    (∀ z ∈ A, α ≤ z → z ≤ x → z + (y - α) ∈ A) ∧
      ∃ x' y', IsMaxGap A x' y' ∧ ∀ z, x < z → z < y → x' < z + (y - α) ∧ z + (y - α) < y'

/-- Definitional equality for `IsPiecewiseShiftInvariant`. -/
theorem isPiecewiseShiftInvariant_def (A : Set ℕ) :
    IsPiecewiseShiftInvariant A =
      (∀ ⦃α x y : ℕ⦄, IsMaxGap A x y → IsLargestNoLongerGapPrefix A α x y →
        (∀ z ∈ A, α ≤ z → z ≤ x → z + (y - α) ∈ A) ∧
          ∃ x' y', IsMaxGap A x' y' ∧ ∀ z, x < z → z < y → x' < z + (y - α) ∧ z + (y - α) < y') :=
  rfl

/-- Helper equivalence for containment of a shifted open integer gap `(x, y) + t ⊆ (x', y')`. -/
theorem shift_Ioo_subset_Ioo_iff {x y x' y' t : ℕ} (hxy : x + 1 < y) :
    (∀ z, x < z → z < y → x' < z + t ∧ z + t < y') ↔ x' ≤ x + t ∧ y + t ≤ y' :=
  ⟨fun h ↦ by
      have := h (x + 1) (Nat.lt_succ_self x) hxy; have := h (y - 1) (by omega) (by omega); omega,
    fun ⟨hx', hy'⟩ z hzx hzy ↦ by omega⟩

/-- `A : Set ℕ` is a Cantor-type sequence of integers if `0, 1 ∈ A`, every element of `Aᶜ` lies
in a maximal open gap of `A` (so `A` is the complement of the union of its disjoint maximal open
gaps), and `A` is piecewise shift invariant. -/
def IsCantorTypeSeq (A : Set ℕ) : Prop :=
  0 ∈ A ∧ 1 ∈ A ∧ (∀ z, z ∉ A → ∃ x y, IsMaxGap A x y ∧ x < z ∧ z < y) ∧
    IsPiecewiseShiftInvariant A

/-- Definitional equality for `IsCantorTypeSeq`. -/
theorem isCantorTypeSeq_def (A : Set ℕ) :
    IsCantorTypeSeq A =
      (0 ∈ A ∧ 1 ∈ A ∧ (∀ z, z ∉ A → ∃ x y, IsMaxGap A x y ∧ x < z ∧ z < y) ∧
        IsPiecewiseShiftInvariant A) :=
  rfl

/-- Characterization of `IsCantorTypeSeq A` in terms of a countable system of pairwise
non-overlapping nonempty open integer gaps (`y i ≤ x j ∨ y j ≤ x i` for `i ≠ j`) whose complement
is `A`. -/
theorem isCantorTypeSeq_iff_exists_countable_gaps (A : Set ℕ) :
    IsCantorTypeSeq A ↔
      0 ∈ A ∧ 1 ∈ A ∧
        (∃ (ι : Type) (_ : Countable ι) (x y : ι → ℕ),
          (∀ i, x i + 1 < y i) ∧
          (∀ ⦃i j⦄, i ≠ j → y i ≤ x j ∨ y j ≤ x i) ∧
          A = Set.univ \ ⋃ i, Set.Ioo (x i) (y i)) ∧
        IsPiecewiseShiftInvariant A := by
  constructor
  · rintro ⟨h0, h1, hgaps, hpsi⟩
    refine ⟨h0, h1, ⟨{p : ℕ × ℕ // IsMaxGap A p.1 p.2}, inferInstance,
      fun i ↦ i.1.1, fun i ↦ i.1.2, fun i ↦ i.2.1, ?_, ?_⟩, hpsi⟩
    · intro i j hij
      rcases i.2.ordered_or_eq j.2 with hord | ⟨hx, hy⟩
      · exact hord
      · exact absurd (Subtype.ext (Prod.ext hx hy)) hij
    · ext z
      simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_iUnion, Set.mem_Ioo, true_and,
        not_exists, not_and]
      refine ⟨fun hz p hzx hzy ↦ p.2.2.2.2 z hzx hzy hz, fun hno ↦ ?_⟩
      by_contra hz
      obtain ⟨x, y, hgap, hzx, hzy⟩ := hgaps z hz
      exact hno ⟨(x, y), hgap⟩ hzx hzy
  · rintro ⟨h0, h1, ⟨ι, _, x, y, hlen, hdisj, hA⟩, hpsi⟩
    refine ⟨h0, h1, fun z hz ↦ ?_, hpsi⟩
    have hz' : z ∈ ⋃ i, Set.Ioo (x i) (y i) := by rw [hA] at hz; simpa using hz
    obtain ⟨i, hzx, hzy⟩ := Set.mem_iUnion.mp hz'
    have hmem : ∀ (u : ℕ), (∀ j, x j < u → u < y j → False) → u ∈ A := fun u hu ↦ by
      rw [hA]; simpa using hu
    refine ⟨x i, y i, ⟨hlen i, hmem _ fun j hxj hyj ↦ ?_, hmem _ fun j hxj hyj ↦ ?_,
      fun w hwx hwy hwA ↦ ?_⟩, hzx, hzy⟩
    · have hne : j ≠ i := fun h ↦ by subst h; omega
      rcases hdisj hne with hle | hle <;> [omega; exact absurd (hlen i) (by omega)]
    · have hne : j ≠ i := fun h ↦ by subst h; omega
      rcases hdisj hne with hle | hle <;> [exact absurd (hlen i) (by omega); omega]
    · rw [hA] at hwA; simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_iUnion, Set.mem_Ioo,
        true_and, not_exists, not_and] at hwA
      exact hwA i hwx hwy

/-! ### 3. Prefixes `P_1, P_2, P_3, P_4` and Subset-Sum Realizations -/

/-- The first prefix set `P_1 = {0, 1} ∪ {k | k > 2}`. -/
def prefixSet1 : Set ℕ := {0, 1} ∪ Set.Ioi 2

/-- The second prefix set `P_2 = {0, 1, 2, 3} ∪ {k | k > 4}`. -/
def prefixSet2 : Set ℕ := Set.Iic 3 ∪ Set.Ioi 4

/-- The third prefix set `P_3 = {0, ..., 7} ∪ {k | k > 8}`. -/
def prefixSet3 : Set ℕ := Set.Iic 7 ∪ Set.Ioi 8

/-- The fourth prefix set `P_4(r) = {0, ..., r} ∪ {k | k > r + 1}`. -/
def prefixSet4 (r : ℕ) : Set ℕ := Set.Iic r ∪ Set.Ioi (r + 1)

/-- Helper: every element of `F` is at most `∑ y ∈ F, y`. -/
private theorem mem_le_sum_of_mem {F : Finset ℕ} {x : ℕ} (hx : x ∈ F) : x ≤ ∑ y ∈ F, y :=
  Finset.single_le_sum (f := fun y : ℕ ↦ y) (fun _ _ ↦ Nat.zero_le _) hx

/-- Helper: if `S : Finset ℕ` has sum `r` and its subset sums cover `Set.Iic r`, then
`setSubsetSums (S ∪ Set.Ioi (r + 1)) = Set.Iic r ∪ Set.Ioi (r + 1)`. -/
private theorem subsetSums_eq_prefix_of_finite_cover {S : Finset ℕ} {r : ℕ}
    (hSsum : ∑ y ∈ S, y = r) (hcover : ∀ m ≤ r, ∃ F ⊆ S, ∑ y ∈ F, y = m) :
    setSubsetSums ((↑S : Set ℕ) ∪ Set.Ioi (r + 1)) = Set.Iic r ∪ Set.Ioi (r + 1) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨F, hF, rfl⟩
    by_cases hm : ∑ y ∈ F, y ≤ r + 1
    · left
      by_contra hnot
      have hmr1 : ∑ y ∈ F, y = r + 1 := by simp only [Set.mem_Iic] at hnot; omega
      have hFsub : F ⊆ S := fun x hx ↦ by
        rcases hF hx with hxS | hxgt
        · exact hxS
        · have := mem_le_sum_of_mem hx; have hxgt' : r + 1 < x := hxgt; omega
      have hle : ∑ y ∈ F, y ≤ ∑ y ∈ S, y := Finset.sum_le_sum_of_subset hFsub
      omega
    · right; exact Nat.lt_of_not_le hm
  · rintro m (hm | hm)
    · obtain ⟨F, hFsub, hFsum⟩ := hcover m hm
      exact ⟨F, fun x hx ↦ Or.inl (hFsub hx), hFsum⟩
    · exact mem_setSubsetSums_of_mem (Or.inr hm)

/-- Witness set `B_1 = {0, 1} ∪ {k | k > 2}` has `setSubsetSums B_1 = P_1`. -/
theorem setSubsetSums_prefixWitness1 : setSubsetSums ({0, 1} ∪ Set.Ioi 2) = prefixSet1 := by
  have h1 : setSubsetSums (({0, 1} : Finset ℕ) ∪ Set.Ioi 2) = Set.Iic 1 ∪ Set.Ioi 2 :=
    subsetSums_eq_prefix_of_finite_cover (r := 1) (by decide) fun m hm ↦ by
      rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
      · exact ⟨∅, by decide, by decide⟩
      · exact ⟨{1}, by decide, by decide⟩
  have hset : (↑({0, 1} : Finset ℕ) : Set ℕ) ∪ Set.Ioi 2 = {0, 1} ∪ Set.Ioi 2 := by
    simp [Finset.coe_insert, Finset.coe_singleton]
  have hp1 : Set.Iic 1 ∪ Set.Ioi 2 = prefixSet1 := by
    ext m; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioi, prefixSet1, Set.mem_insert_iff,
      Set.mem_singleton_iff]; omega
  rw [← hset, h1, hp1]

/-- Witness set `B_2 = {0, 1, 2} ∪ {k | k > 4}` has `setSubsetSums B_2 = P_2`. -/
theorem setSubsetSums_prefixWitness2 :
    setSubsetSums (Set.Iic 2 ∪ Set.Ioi 4) = prefixSet2 := by
  have h2 : setSubsetSums ((Finset.Iic 2 : Finset ℕ) ∪ Set.Ioi 4) = prefixSet2 :=
    subsetSums_eq_prefix_of_finite_cover (r := 3) (by decide) fun m hm ↦ by
      rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl
      · exact ⟨∅, by decide, by decide⟩
      · exact ⟨{1}, by decide, by decide⟩
      · exact ⟨{2}, by decide, by decide⟩
      · exact ⟨{1, 2}, by decide, by decide⟩
  simpa [Finset.coe_Iic] using h2

/-- Helper: every `m ≤ 7` is a subset sum of `{1, 2, 4} : Finset ℕ`. -/
private theorem mem_subsetSums_one_two_four {m : ℕ} (hm : m ≤ 7) :
    ∃ F : Finset ℕ, F ⊆ ({1, 2, 4} : Finset ℕ) ∧ ∑ y ∈ F, y = m := by
  have hsum_pow : ∀ j, ∑ i ∈ Finset.range j, 2 ^ i = 2 ^ j - 1 := fun j ↦ by
    induction j with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ']
      have := Nat.one_le_two_pow (n := k); omega
  have hpow : m ∈ Nat.prefixSubsetSums (fun i ↦ 2 ^ i) 3 := by
    rw [Nat.prefixSubsetSums_eq_Iic_sum_range]
    · exact (by decide : ∑ i ∈ Finset.range 3, 2 ^ i = 7) ▸ hm
    · intro j _; rw [hsum_pow j]; have := Nat.one_le_two_pow (n := j); omega
  obtain ⟨G, hG3, hGsum⟩ := hpow
  refine ⟨G.image (2 ^ ·), fun x hx ↦ ?_,
    by rwa [Finset.sum_image (fun a _ b _ h ↦ Nat.pow_right_injective (by omega) h)]⟩
  obtain ⟨i, hiG, rfl⟩ := Finset.mem_image.mp hx
  have hi3 := Finset.mem_range.mp (hG3 hiG)
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> decide

/-- The set `{0, 1, 2, 4} ∪ {k | k > 7}` as written in the paper contains `8`, so its finite
subset sums equal `Set.univ` rather than `P_3`; replacing `k > 7` with `k > 8` yields `P_3`. -/
theorem setSubsetSums_prefixWitness3_verbatim_eq_univ :
    setSubsetSums ({0, 1, 2, 4} ∪ Set.Ioi 7) = Set.univ := by
  ext m
  simp only [Set.mem_univ, iff_true]
  by_cases hm : m ≤ 7
  · obtain ⟨F, hFsub, hFsum⟩ := mem_subsetSums_one_two_four hm
    refine ⟨F, fun x hx ↦ Or.inl ?_, hFsum⟩
    have := hFsub hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl <;> simp
  · exact mem_setSubsetSums_of_mem (Or.inr (Nat.lt_of_not_le hm))

/-- Corrected witness set `B_3' = {0, 1, 2, 4} ∪ {k | k > 8}` satisfies
`setSubsetSums B_3' = P_3`. -/
theorem setSubsetSums_prefixWitness3 :
    setSubsetSums ({0, 1, 2, 4} ∪ Set.Ioi 8) = prefixSet3 := by
  have h3 : setSubsetSums (({0, 1, 2, 4} : Finset ℕ) ∪ Set.Ioi 8) = prefixSet3 :=
    subsetSums_eq_prefix_of_finite_cover (r := 7) (by decide) fun m hm ↦ by
      obtain ⟨F, hFsub, hFsum⟩ := mem_subsetSums_one_two_four hm
      exact ⟨F, hFsub.trans (by decide), hFsum⟩
  simpa [Finset.coe_insert, Finset.coe_singleton] using h3

/-- Helper: `∑ i ∈ Finset.range n, i = n.choose 2`. -/
private theorem sum_range_eq_choose_two (n : ℕ) : ∑ i ∈ Finset.range n, i = n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- Helper: `prefixSubsetSums id n = Set.Iic (n.choose 2)` for every `n : ℕ`. -/
private theorem prefixSubsetSums_id_eq_Iic_choose (n : ℕ) :
    Nat.prefixSubsetSums id n = Set.Iic (n.choose 2) := by
  rw [Nat.prefixSubsetSums_eq_Iic_sum_range]
  · simp [sum_range_eq_choose_two]
  · intro j _; rcases j with _ | j
    · simp
    · rw [Finset.sum_range_succ]; simp only [id_eq]; omega

/-- At `r = 14`, the paper's `B_4` construction (`n = 4`, `s = 14 - C(5, 2) = 4`,
`B_4 = {0, 1, 2, 3, 8} ∪ {k | k > 15}`) omits `7` from its finite subset sums, so
`setSubsetSums B_4 ≠ P_4(14)`. -/
theorem p4_r14_construction_counterexample :
    7 ∉ setSubsetSums (Set.Iio 4 ∪ {8} ∪ Set.Ioi 15) ∧
      setSubsetSums (Set.Iio 4 ∪ {8} ∪ Set.Ioi 15) ≠ prefixSet4 14 := by
  have h7 : 7 ∉ setSubsetSums (Set.Iio 4 ∪ {8} ∪ Set.Ioi 15) := by
    rintro ⟨F, hF, hsum⟩
    have hF4 : F ⊆ Finset.range 4 := fun x hx ↦ by
      rcases hF hx with (hx4 | hx8) | hx15
      · exact Finset.mem_range.mpr hx4
      · have hxeq : x = 8 := hx8; have := mem_le_sum_of_mem hx; omega
      · have hxgt : 15 < x := hx15; have := mem_le_sum_of_mem hx; omega
    have hle : ∑ y ∈ F, y ≤ ∑ y ∈ Finset.range 4, y := Finset.sum_le_sum_of_subset hF4
    have hsum4 : ∑ y ∈ Finset.range 4, y = 6 := by decide
    omega
  refine ⟨h7, fun heq ↦ h7 ?_⟩
  rw [heq]; left; exact (by decide : 7 ≤ 14)

/-- General `B_4` formula theorem: whenever `(n + 1).choose 2 ≤ r` and
`n + (r - (n + 1).choose 2) ≤ n.choose 2 + 1`, the set `Set.Iio n ∪ {n + s} ∪ Set.Ioi (r + 1)`
has subset sums equal to `prefixSet4 r`. -/
theorem setSubsetSums_p4_formula {n r : ℕ}
    (hr1 : (n + 1).choose 2 ≤ r) (hcover : n + (r - (n + 1).choose 2) ≤ n.choose 2 + 1) :
    setSubsetSums (Set.Iio n ∪ {n + (r - (n + 1).choose 2)} ∪ Set.Ioi (r + 1)) = prefixSet4 r := by
  set s := r - (n + 1).choose 2
  have hcn1 : (n + 1).choose 2 = n.choose 2 + n := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  have hr_eq : n.choose 2 + (n + s) = r := by omega
  have hnotmem : n + s ∉ Finset.range n := by simp only [Finset.mem_range, not_lt]; omega
  have hmain := subsetSums_eq_prefix_of_finite_cover (S := insert (n + s) (Finset.range n))
    (r := r) (by rw [Finset.sum_insert hnotmem, sum_range_eq_choose_two]; omega) fun m hm ↦ by
      by_cases hm1 : m ≤ n.choose 2
      · obtain ⟨F, hFn, hFsum⟩ := (prefixSubsetSums_id_eq_Iic_choose n ▸ hm1 :
          m ∈ Nat.prefixSubsetSums id n)
        exact ⟨F, hFn.trans (Finset.subset_insert _ _), hFsum⟩
      · have hrem : m - (n + s) ≤ n.choose 2 := by omega
        obtain ⟨F, hFn, hFsum⟩ := (prefixSubsetSums_id_eq_Iic_choose n ▸ hrem :
          m - (n + s) ∈ Nat.prefixSubsetSums id n)
        have hnotF : n + s ∉ F := fun hmem ↦ hnotmem (hFn hmem)
        exact ⟨insert (n + s) F, Finset.insert_subset_insert (n + s) hFn,
          by rw [Finset.sum_insert hnotF]; simp only [id_eq] at hFsum; omega⟩
  have hset : (↑(insert (n + s) (Finset.range n)) : Set ℕ) ∪ Set.Ioi (r + 1) =
      Set.Iio n ∪ {n + s} ∪ Set.Ioi (r + 1) := by
    ext x; simp only [Finset.coe_insert, Finset.coe_range, Set.mem_union, Set.mem_insert_iff,
      Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Ioi]; tauto
  rwa [← hset]

/-- For `n ≥ 5`, the paper's `B_4` construction works for every
`(n + 1).choose 2 ≤ r < (n + 2).choose 2`. -/
theorem setSubsetSums_p4_formula_of_ge_five {n r : ℕ} (hn : 5 ≤ n)
    (hr1 : (n + 1).choose 2 ≤ r) (hr2 : r < (n + 2).choose 2) :
    setSubsetSums (Set.Iio n ∪ {n + (r - (n + 1).choose 2)} ∪ Set.Ioi (r + 1)) = prefixSet4 r := by
  have hcn2 : (n + 2).choose 2 = (n + 1).choose 2 + (n + 1) := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  have hs_le : r - (n + 1).choose 2 ≤ n := by omega
  have hmul : 4 * n ≤ n * (n - 1) := by
    calc 4 * n = n * 4 := Nat.mul_comm 4 n
      _ ≤ n * (n - 1) := Nat.mul_le_mul_left n (by omega)
  have hc_ge : 2 * n ≤ n.choose 2 + 1 := by rw [Nat.choose_two_right]; omega
  exact setSubsetSums_p4_formula hr1 (by omega)

/-- For every `r ≥ 10`, there exists a set `B : Set ℕ` with `setSubsetSums B = prefixSet4 r`.
This repairs the `r = 14` gap in the `B_4` construction using `{0, 1, 2, 4, 7} ∪ Set.Ioi 15` for
`r = 14` and the `B_4` formula for all other `r ≥ 10`. -/
theorem exists_setSubsetSums_eq_prefixSet4 {r : ℕ} (hr : 10 ≤ r) :
    ∃ B : Set ℕ, setSubsetSums B = prefixSet4 r := by
  by_cases hr14 : r = 14
  · subst hr14
    refine ⟨(↑({0, 1, 2, 4, 7} : Finset ℕ) : Set ℕ) ∪ Set.Ioi 15,
      subsetSums_eq_prefix_of_finite_cover (S := {0, 1, 2, 4, 7}) (r := 14) (by decide)
        fun m hm ↦ ?_⟩
    by_cases hm7 : m ≤ 7
    · obtain ⟨F, hFsub, hFsum⟩ := mem_subsetSums_one_two_four hm7
      exact ⟨F, hFsub.trans (by decide), hFsum⟩
    · obtain ⟨F, hFsub, hFsum⟩ := mem_subsetSums_one_two_four (m := m - 7) (by omega)
      have hnot7 : 7 ∉ F := fun hmem ↦ by have := hFsub hmem; simp at this
      exact ⟨insert 7 F, Finset.insert_subset (by decide) (hFsub.trans (by decide)),
        by rw [Finset.sum_insert hnot7, hFsum]; omega⟩
  · by_cases hr13 : r ≤ 13
    · have h5 : (4 + 1 : ℕ).choose 2 = 10 := by decide
      have h4 : (4 : ℕ).choose 2 = 6 := by decide
      exact ⟨_, setSubsetSums_p4_formula (n := 4) (r := r) (by omega) (by omega)⟩
    · have hr15 : 15 ≤ r := by omega
      let S : Finset ℕ := (Finset.range (r + 2)).filter (fun n ↦ (n + 1).choose 2 ≤ r)
      have h5S : 5 ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega),
          by rw [show (5 + 1 : ℕ).choose 2 = 15 by decide]; exact hr15⟩
      have hS : S.Nonempty := ⟨5, h5S⟩
      refine ⟨_, setSubsetSums_p4_formula_of_ge_five (Finset.le_max' S 5 h5S)
        (Finset.mem_filter.mp (Finset.max'_mem S hS)).2 ?_⟩
      by_contra hle
      have hle' : (S.max' hS + 2).choose 2 ≤ r := not_lt.mp hle
      have h5 : 5 ≤ S.max' hS := Finset.le_max' S 5 h5S
      have hchoose : S.max' hS + 2 ≤ (S.max' hS + 2).choose 2 := by
        have hmul : 2 * (S.max' hS + 2) ≤ (S.max' hS + 2) * (S.max' hS + 1) := by
          calc 2 * (S.max' hS + 2) = (S.max' hS + 2) * 2 := Nat.mul_comm _ _
            _ ≤ (S.max' hS + 2) * (S.max' hS + 1) := Nat.mul_le_mul_left _ (by omega)
        have hdiv : S.max' hS + 2 ≤ (S.max' hS + 2) * (S.max' hS + 1) / 2 := by omega
        have hsub : S.max' hS + 2 - 1 = S.max' hS + 1 := rfl
        rw [Nat.choose_two_right, hsub]; exact hdiv
      have hmax := Finset.le_max' S (S.max' hS + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle'⟩)
      omega

/-! ### 4. Forward Counterexample to Proposition 1 -/

/-- Periodic set `A = {n ∈ ℕ | n % 10 ∈ {0, 1, 3, 4, 6, 7}}`, which is a Cantor-type sequence
of integers with prefix `P_1` (`0, 1 ∈ A`, `2 ∉ A`, `3 ∈ A`) that cannot be written as `FS(B)`
for any `B : Set ℕ`. -/
def counterexampleA : Set ℕ :=
  {n | n % 10 ∈ ({0, 1, 3, 4, 6, 7} : Finset ℕ)}

/-- Membership characterization for `counterexampleA`. -/
theorem mem_counterexampleA_iff {n : ℕ} :
    n ∈ counterexampleA ↔
      n % 10 = 0 ∨ n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 4 ∨ n % 10 = 6 ∨ n % 10 = 7 := by
  simp [counterexampleA, Finset.mem_insert, Finset.mem_singleton]

/-- Periodicity of `counterexampleA` modulo `10`. -/
theorem counterexampleA_add_ten {n : ℕ} :
    n + 10 ∈ counterexampleA ↔ n ∈ counterexampleA := by
  simp [counterexampleA]

/-- `counterexampleA` has the `P_1` prefix `{0, 1}` followed by `2 ∉ A` and `3 ∈ A`. -/
theorem counterexampleA_prefix_P1 :
    0 ∈ counterexampleA ∧ 1 ∈ counterexampleA ∧ 2 ∉ counterexampleA ∧ 3 ∈ counterexampleA ∧
      ∀ n ≤ 2, n ∈ counterexampleA ↔ n ∈ prefixSet1 := by
  refine ⟨mem_counterexampleA_iff.mpr (by decide), mem_counterexampleA_iff.mpr (by decide),
    fun h ↦ by rw [mem_counterexampleA_iff] at h; omega,
    mem_counterexampleA_iff.mpr (by decide), fun n hn ↦ ?_⟩
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;>
    simp [counterexampleA, prefixSet1]

/-- Complete classification of maximal open gaps of `counterexampleA`. -/
theorem isMaxGap_counterexampleA_iff {x y : ℕ} :
    IsMaxGap counterexampleA x y ↔
      ∃ q, (x = 10 * q + 1 ∧ y = 10 * q + 3) ∨
        (x = 10 * q + 4 ∧ y = 10 * q + 6) ∨
        (x = 10 * q + 7 ∧ y = 10 * q + 10) := by
  constructor
  · rintro ⟨hxy, hx, hy, hno⟩
    let q := x / 10
    have hq : x = 10 * q + x % 10 := by omega
    rw [mem_counterexampleA_iff] at hx
    rcases hx with hr | hr | hr | hr | hr | hr
    · exact absurd (mem_counterexampleA_iff.mpr (by omega) : 10 * q + 1 ∈ counterexampleA)
        (hno (10 * q + 1) (by omega) (by omega))
    · refine ⟨q, Or.inl ⟨by omega, ?_⟩⟩
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · omega
      · exact hno (10 * q + 3) (by omega) hgt (mem_counterexampleA_iff.mpr (by omega))
    · exact absurd (mem_counterexampleA_iff.mpr (by omega) : 10 * q + 4 ∈ counterexampleA)
        (hno (10 * q + 4) (by omega) (by omega))
    · refine ⟨q, Or.inr (Or.inl ⟨by omega, ?_⟩)⟩
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · omega
      · exact hno (10 * q + 6) (by omega) hgt (mem_counterexampleA_iff.mpr (by omega))
    · exact absurd (mem_counterexampleA_iff.mpr (by omega) : 10 * q + 7 ∈ counterexampleA)
        (hno (10 * q + 7) (by omega) (by omega))
    · refine ⟨q, Or.inr (Or.inr ⟨by omega, ?_⟩)⟩
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · rcases (by omega : y = 10 * q + 8 ∨ y = 10 * q + 9) with rfl | rfl <;>
          rw [mem_counterexampleA_iff] at hy <;> omega
      · exact hno (10 * q + 10) (by omega) hgt (mem_counterexampleA_iff.mpr (by omega))
  · rintro ⟨q, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨by omega, mem_counterexampleA_iff.mpr (by omega),
        mem_counterexampleA_iff.mpr (by omega), fun z hzx hzy hz ↦ by
          rw [mem_counterexampleA_iff] at hz; omega⟩
    · exact ⟨by omega, mem_counterexampleA_iff.mpr (by omega),
        mem_counterexampleA_iff.mpr (by omega), fun z hzx hzy hz ↦ by
          rw [mem_counterexampleA_iff] at hz; omega⟩
    · exact ⟨by omega, mem_counterexampleA_iff.mpr (by omega),
        mem_counterexampleA_iff.mpr (by omega), fun z hzx hzy hz ↦ by
          rw [mem_counterexampleA_iff] at hz; omega⟩

/-- Helper: every maximal gap of `counterexampleA` has length `2` or `3` and lies at known
residues modulo `10`. -/
private theorem no_gap_in_counterexampleA_interval {α x y : ℕ}
    (hnone : ∀ q', ¬ (α ≤ 10 * q' + 1 ∧ 10 * q' + 3 ≤ x ∧ y - x ≤ 2) ∧
      ¬ (α ≤ 10 * q' + 4 ∧ 10 * q' + 6 ≤ x ∧ y - x ≤ 2) ∧
      ¬ (α ≤ 10 * q' + 7 ∧ 10 * q' + 10 ≤ x ∧ y - x ≤ 3)) :
    ∀ x' y', α ≤ x' → y' ≤ x → IsMaxGap counterexampleA x' y' → y' - x' < y - x := by
  intro x' y' hx' hyx hg'
  by_contra hlen
  have hlen' : y - x ≤ y' - x' := not_lt.mp hlen
  rcases isMaxGap_counterexampleA_iff.mp hg' with ⟨q', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact (hnone q').1 ⟨hx', hyx, by omega⟩
  · exact (hnone q').2.1 ⟨hx', hyx, by omega⟩
  · exact (hnone q').2.2 ⟨hx', hyx, by omega⟩

/-- `counterexampleA` is piecewise shift invariant. -/
theorem isPiecewiseShiftInvariant_counterexampleA :
    IsPiecewiseShiftInvariant counterexampleA := by
  intro α x y hgap hpref
  rcases isMaxGap_counterexampleA_iff.mp hgap with ⟨q, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rcases q with _ | q
    · have hα0 : IsLargestNoLongerGapPrefix counterexampleA 0 1 3 :=
        ⟨by omega, no_gap_in_counterexampleA_interval fun q' ↦ by omega, Or.inl rfl⟩
      rcases hpref.unique hα0 with rfl
      refine ⟨fun z hz _ hzx ↦ ?_, 4, 6,
        isMaxGap_counterexampleA_iff.mpr ⟨0, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, fun z _ _ ↦ by omega⟩
      rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;> rw [mem_counterexampleA_iff] <;> omega
    · have hαq : IsLargestNoLongerGapPrefix counterexampleA (10 * (q + 1)) (10 * (q + 1) + 1)
          (10 * (q + 1) + 3) :=
        ⟨by omega, no_gap_in_counterexampleA_interval fun q' ↦ by omega,
          Or.inr ⟨10 * q + 7, isMaxGap_counterexampleA_iff.mpr ⟨q, Or.inr (Or.inr ⟨rfl, by omega⟩)⟩,
            by omega⟩⟩
      rcases hpref.unique hαq with rfl
      refine ⟨fun z hz hzl hzr ↦ ?_, 10 * (q + 1) + 4, 10 * (q + 1) + 6,
        isMaxGap_counterexampleA_iff.mpr ⟨q + 1, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩,
        fun z hzx hzy ↦ by omega⟩
      rcases (by omega : z = 10 * (q + 1) ∨ z = 10 * (q + 1) + 1) with rfl | rfl <;>
        rw [mem_counterexampleA_iff] <;> omega
  · have hαq : IsLargestNoLongerGapPrefix counterexampleA (10 * q + 3) (10 * q + 4)
        (10 * q + 6) :=
      ⟨by omega, no_gap_in_counterexampleA_interval fun q' ↦ by omega,
        Or.inr ⟨10 * q + 1, isMaxGap_counterexampleA_iff.mpr ⟨q, Or.inl ⟨rfl, rfl⟩⟩, by omega⟩⟩
    rcases hpref.unique hαq with rfl
    refine ⟨fun z hz hzl hzr ↦ ?_, 10 * q + 7, 10 * q + 10,
      isMaxGap_counterexampleA_iff.mpr ⟨q, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩, fun z hzx hzy ↦ by omega⟩
    rcases (by omega : z = 10 * q + 3 ∨ z = 10 * q + 4) with rfl | rfl <;>
      rw [mem_counterexampleA_iff] <;> omega
  · rcases q with _ | q
    · have hα0 : IsLargestNoLongerGapPrefix counterexampleA 0 7 10 :=
        ⟨by omega, no_gap_in_counterexampleA_interval fun q' ↦ by omega, Or.inl rfl⟩
      rcases hpref.unique hα0 with rfl
      exact ⟨fun z hz _ _ ↦ counterexampleA_add_ten.mpr hz, 17, 20,
        isMaxGap_counterexampleA_iff.mpr ⟨1, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩, fun z hzx hzy ↦ by omega⟩
    · have hαq : IsLargestNoLongerGapPrefix counterexampleA (10 * (q + 1)) (10 * (q + 1) + 7)
          (10 * (q + 1) + 10) :=
        ⟨by omega, no_gap_in_counterexampleA_interval fun q' ↦ by omega,
          Or.inr ⟨10 * q + 7, isMaxGap_counterexampleA_iff.mpr ⟨q, Or.inr (Or.inr ⟨rfl, by omega⟩)⟩,
            by omega⟩⟩
      rcases hpref.unique hαq with rfl
      refine ⟨fun z hz _ _ ↦ ?_, 10 * (q + 2) + 7, 10 * (q + 2) + 10,
        isMaxGap_counterexampleA_iff.mpr ⟨q + 2, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩,
        fun z hzx hzy ↦ by omega⟩
      rw [show 10 * (q + 1) + 10 - 10 * (q + 1) = 10 by omega]
      exact counterexampleA_add_ten.mpr hz

/-- `counterexampleA` is a Cantor-type sequence of integers (complement of infinitely many
pairwise disjoint nonempty gaps). -/
theorem isCantorTypeSeq_counterexampleA : IsCantorTypeSeq counterexampleA := by
  refine ⟨mem_counterexampleA_iff.mpr (by decide), mem_counterexampleA_iff.mpr (by decide), ?_,
    isPiecewiseShiftInvariant_counterexampleA⟩
  intro z hz
  let q := z / 10
  rw [mem_counterexampleA_iff] at hz
  rcases (by omega : z % 10 = 2 ∨ z % 10 = 5 ∨ z % 10 = 8 ∨ z % 10 = 9) with hr | hr | hr | hr
  · exact ⟨10 * q + 1, 10 * q + 3, isMaxGap_counterexampleA_iff.mpr ⟨q, Or.inl ⟨rfl, rfl⟩⟩,
      by omega, by omega⟩
  · exact ⟨10 * q + 4, 10 * q + 6,
      isMaxGap_counterexampleA_iff.mpr ⟨q, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, by omega, by omega⟩
  · exact ⟨10 * q + 7, 10 * q + 10,
      isMaxGap_counterexampleA_iff.mpr ⟨q, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩, by omega, by omega⟩
  · exact ⟨10 * q + 7, 10 * q + 10,
      isMaxGap_counterexampleA_iff.mpr ⟨q, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩, by omega, by omega⟩

/-- No set `B : Set ℕ` satisfies `setSubsetSums B = counterexampleA`, refuting the unamended
forward subset-sum claim even for Cantor-type sequences with prefix `P_1`. -/
theorem not_exists_setSubsetSums_eq_counterexampleA :
    ¬ ∃ B : Set ℕ, setSubsetSums B = counterexampleA := by
  rintro ⟨B, hB⟩
  have hBsub : B ⊆ counterexampleA := hB ▸ subset_setSubsetSums B
  have hnotA : ∀ m ∈ ({2, 5, 9} : Finset ℕ), m ∉ counterexampleA := fun m hm hmem ↦ by
    rw [mem_counterexampleA_iff] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> omega
  have h1B : (1 : ℕ) ∈ B := by
    have h1mem : (1 : ℕ) ∈ setSubsetSums B := hB ▸ mem_counterexampleA_iff.mpr (by decide)
    obtain ⟨F, hFB, hFsum⟩ := h1mem
    have h1F : 1 ∈ F := by
      by_contra h1not
      have hsum0 : ∑ y ∈ F, y = 0 := Finset.sum_eq_zero fun x hx ↦ by
        have := mem_le_sum_of_mem hx
        rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> [rfl; exact absurd hx h1not]
      omega
    exact hFB h1F
  have h2notB : (2 : ℕ) ∉ B := fun h ↦ hnotA 2 (by decide) (hBsub h)
  have h3B : (3 : ℕ) ∈ B := by
    have h3mem : (3 : ℕ) ∈ setSubsetSums B := hB ▸ mem_counterexampleA_iff.mpr (by decide)
    obtain ⟨F, hFB, hFsum⟩ := h3mem
    by_contra h3not
    have hF01 : F ⊆ ({0, 1} : Finset ℕ) := fun x hx ↦ by
      have := mem_le_sum_of_mem hx
      rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl | rfl
      · simp
      · simp
      · exact absurd (hFB hx) h2notB
      · exact absurd (hFB hx) h3not
    have hle : ∑ y ∈ F, y ≤ ∑ y ∈ ({0, 1} : Finset ℕ), y := Finset.sum_le_sum_of_subset hF01
    have hsum01 : ∑ y ∈ ({0, 1} : Finset ℕ), y = 1 := by decide
    omega
  have h5notA := hnotA 5 (by decide)
  have h4notB : (4 : ℕ) ∉ B := fun h4B ↦ h5notA <| by
    rw [← hB]
    exact ⟨{1, 4}, fun x hx ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> assumption, by decide⟩
  have h6B : (6 : ℕ) ∈ B := by
    have h6mem : (6 : ℕ) ∈ setSubsetSums B := hB ▸ mem_counterexampleA_iff.mpr (by decide)
    obtain ⟨F, hFB, hFsum⟩ := h6mem
    by_contra h6not
    have hF013 : F ⊆ ({0, 1, 3} : Finset ℕ) := fun x hx ↦ by
      have := mem_le_sum_of_mem hx
      rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp
      · simp
      · exact absurd (hFB hx) h2notB
      · simp
      · exact absurd (hFB hx) h4notB
      · exact absurd (hBsub (hFB hx)) h5notA
      · exact absurd (hFB hx) h6not
    have hle : ∑ y ∈ F, y ≤ ∑ y ∈ ({0, 1, 3} : Finset ℕ), y := Finset.sum_le_sum_of_subset hF013
    have hsum013 : ∑ y ∈ ({0, 1, 3} : Finset ℕ), y = 4 := by decide
    omega
  have h9mem : (9 : ℕ) ∈ setSubsetSums B := ⟨{3, 6}, fun x hx ↦ by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> assumption, by decide⟩
  rw [hB] at h9mem
  exact hnotA 9 (by decide) h9mem

/-! ### 5. Converse Counterexample to Proposition 1 -/

/-- The superincreasing sequence `b = (1, 3, 5, 27, 81, ...)`, satisfying `b 0 = 1` and
`b (i + 1) > ∑ j ≤ i, b j` for all `i`, whose subset sums fail piecewise shift invariance at the
gap `(6, 8)`. -/
def counterexampleB (k : ℕ) : ℕ :=
  if k = 0 then 1 else if k = 1 then 3 else if k = 2 then 5 else 3 ^ k

/-- Helper formula for `counterexampleB` at indices `k ≥ 3`. -/
private theorem counterexampleB_of_ge_three {k : ℕ} (hk : 3 ≤ k) :
    counterexampleB k = 3 ^ k := by
  unfold counterexampleB
  split_ifs <;> omega

/-- Helper bound: `2 * ∑ j ∈ Finset.range (i + 1), counterexampleB j < 3 ^ (i + 1)` for `i ≥ 2`.
-/
private theorem two_mul_sum_counterexampleB_lt {i : ℕ} (hi : 2 ≤ i) :
    2 * ∑ j ∈ Finset.range (i + 1), counterexampleB j < 3 ^ (i + 1) := by
  induction i, hi using Nat.le_induction with
  | base =>
    have hsum : ∑ j ∈ Finset.range 3, counterexampleB j = 9 := by
      simp [Finset.sum_range_succ, counterexampleB]
    rw [hsum]
    decide
  | succ k hk ih =>
    rw [Finset.sum_range_succ, counterexampleB_of_ge_three (by omega), pow_succ]
    omega

/-- `counterexampleB` satisfies the superincreasing condition `∑ j ≤ i, b j < b (i + 1)` for all
`i : ℕ`. -/
theorem counterexampleB_superincreasing (i : ℕ) :
    ∑ j ∈ Finset.range (i + 1), counterexampleB j < counterexampleB (i + 1) := by
  rcases i with _ | _ | k
  · simp [counterexampleB]
  · simp [Finset.sum_range_succ, counterexampleB]
  · have hbound := two_mul_sum_counterexampleB_lt (i := k + 2) (by omega)
    rw [counterexampleB_of_ge_three (by omega), show k + 1 + 1 + 1 = k + 2 + 1 by omega]
    omega

/-- `counterexampleB` is strictly monotone. -/
theorem counterexampleB_strictMono : StrictMono counterexampleB := by
  refine strictMono_nat_of_lt_succ fun i ↦ ?_
  have hle : counterexampleB i ≤ ∑ j ∈ Finset.range (i + 1), counterexampleB j :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self i))
  exact lt_of_le_of_lt hle (counterexampleB_superincreasing i)

/-- Every index `k ≥ 3` gives `counterexampleB k ≥ 27`. -/
private theorem counterexampleB_ge_of_ge_three {k : ℕ} (hk : 3 ≤ k) :
    27 ≤ counterexampleB k := by
  rw [counterexampleB_of_ge_three hk]
  have hpow : 3 ^ 3 ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) hk
  omega

/-- Small subset sums of `counterexampleB` up to `10`. -/
theorem subsetSums_counterexampleB_le_ten {m : ℕ} (hm : m ≤ 10) :
    m ∈ Nat.subsetSums counterexampleB ↔ m ∈ ({0, 1, 3, 4, 5, 6, 8, 9} : Finset ℕ) := by
  constructor
  · rintro ⟨F, rfl⟩
    have hF3 : F ⊆ Finset.range 3 := fun i hi ↦ by
      by_contra hlt
      have hi3 : 3 ≤ i := not_lt.mp (Finset.mem_range.not.mp hlt)
      have hbi : 27 ≤ counterexampleB i := counterexampleB_ge_of_ge_three hi3
      have hle : counterexampleB i ≤ ∑ j ∈ F, counterexampleB j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
      omega
    exact (by decide : ∀ G : Finset ℕ, G ⊆ Finset.range 3 →
      ∑ j ∈ G, counterexampleB j ∈ ({0, 1, 3, 4, 5, 6, 8, 9} : Finset ℕ)) F hF3
  · intro hm'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
    rcases hm' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Nat.zero_mem_subsetSums _
    · exact ⟨{0}, by simp [counterexampleB]⟩
    · exact ⟨{1}, by simp [counterexampleB]⟩
    · exact ⟨{0, 1}, by decide⟩
    · exact ⟨{2}, by simp [counterexampleB]⟩
    · exact ⟨{0, 2}, by decide⟩
    · exact ⟨{1, 2}, by decide⟩
    · exact ⟨{0, 1, 2}, by decide⟩

/-- `Nat.subsetSums counterexampleB` is NOT piecewise shift invariant (witnessed by `(6, 8)`,
prefix `[3, 6]`, shift `t = 8 - 3 = 5`, and `5 + 5 = 10 ∉ Nat.subsetSums counterexampleB`). -/
theorem not_isPiecewiseShiftInvariant_subsetSums_counterexampleB :
    ¬ IsPiecewiseShiftInvariant (Nat.subsetSums counterexampleB) := by
  intro hpsi
  have hgap13 : IsMaxGap (Nat.subsetSums counterexampleB) 1 3 := by
    refine ⟨by omega, (subsetSums_counterexampleB_le_ten (by omega)).mpr (by decide),
      (subsetSums_counterexampleB_le_ten (by omega)).mpr (by decide), fun z hzl hzr hz ↦ ?_⟩
    have hz2 : z = 2 := by omega
    subst hz2
    have := (subsetSums_counterexampleB_le_ten (by omega)).mp hz
    simp at this
  have hgap68 : IsMaxGap (Nat.subsetSums counterexampleB) 6 8 := by
    refine ⟨by omega, (subsetSums_counterexampleB_le_ten (by omega)).mpr (by decide),
      (subsetSums_counterexampleB_le_ten (by omega)).mpr (by decide), fun z hzl hzr hz ↦ ?_⟩
    have hz7 : z = 7 := by omega
    subst hz7
    have := (subsetSums_counterexampleB_le_ten (by omega)).mp hz
    simp at this
  have hpref : IsLargestNoLongerGapPrefix (Nat.subsetSums counterexampleB) 3 6 8 := by
    refine ⟨by omega, ?_, Or.inr ⟨1, hgap13, by omega⟩⟩
    intro x' y' hx' hyx hg'
    exfalso
    have hlen := hg'.1
    have hz_not : x' + 1 ∉ Nat.subsetSums counterexampleB :=
      hg'.2.2.2 _ (Nat.lt_succ_self x') hlen
    rcases (by omega : x' + 1 = 4 ∨ x' + 1 = 5 ∨ x' + 1 = 6) with h | h | h <;> rw [h] at hz_not
    · exact hz_not ((subsetSums_counterexampleB_le_ten (by omega)).mpr (by decide))
    · exact hz_not ((subsetSums_counterexampleB_le_ten (by omega)).mpr (by decide))
    · exact hz_not ((subsetSums_counterexampleB_le_ten (by omega)).mpr (by decide))
  have h10mem : 5 + (8 - 3) ∈ Nat.subsetSums counterexampleB :=
    (hpsi hgap68 hpref).1 5 ((subsetSums_counterexampleB_le_ten (by omega)).mpr (by decide))
      (by omega) (by omega)
  have h10not : 10 ∉ Nat.subsetSums counterexampleB := fun h ↦ by
    have := (subsetSums_counterexampleB_le_ten (by omega)).mp h
    simp at this
  exact h10not (by simpa using h10mem)

/-- Consequently, `Nat.subsetSums counterexampleB` is not a Cantor-type sequence of integers,
refuting the unamended superincreasing converse claim. -/
theorem not_isCantorTypeSeq_subsetSums_counterexampleB :
    ¬ IsCantorTypeSeq (Nat.subsetSums counterexampleB) :=
  fun h ↦ not_isPiecewiseShiftInvariant_subsetSums_counterexampleB h.2.2.2

/-! ### 6. Repaired Converse of Proposition 1 -/

/-- Any sequence `b : ℕ → ℕ` satisfying `∀ i, ∑ j ∈ Finset.range (i + 1), b j < b (i + 1)` is
strictly monotone. -/
theorem strictMono_of_superincreasing {b : ℕ → ℕ}
    (hsuper : ∀ i, ∑ j ∈ Finset.range (i + 1), b j < b (i + 1)) : StrictMono b := by
  refine strictMono_nat_of_lt_succ fun i ↦ ?_
  have hle : b i ≤ ∑ j ∈ Finset.range (i + 1), b j :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self i))
  exact lt_of_le_of_lt hle (hsuper i)

private theorem sum_Ico_succ_top_nat {k m : ℕ} (h : k ≤ m) (f : ℕ → ℕ) :
    ∑ j ∈ Finset.Ico k (m + 1), f j = ∑ j ∈ Finset.Ico k m, f j + f m := by
  have heq : Finset.Ico k (m + 1) = insert m (Finset.Ico k m) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [heq, Finset.sum_insert (by simp), add_comm]

private theorem sum_range_add_sum_Ico_nat {a b : ℕ} (h : a ≤ b) (f : ℕ → ℕ) :
    ∑ j ∈ Finset.range a, f j + ∑ j ∈ Finset.Ico a b, f j = ∑ j ∈ Finset.range b, f j := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ m hm ih => rw [sum_Ico_succ_top_nat hm, Finset.sum_range_succ, ← ih, add_assoc]

private theorem sum_range_lt_of_super {b : ℕ → ℕ} (hb0 : b 0 = 1)
    (hsuper : ∀ i, ∑ j ∈ Finset.range (i + 1), b j < b (i + 1)) (n : ℕ) :
    ∑ j ∈ Finset.range n, b j < b n := by
  rcases n with _ | i
  · simp [hb0]
  · exact hsuper i

private theorem gap_mono_le {b : ℕ → ℕ}
    (hgap : Monotone (fun i ↦ b (i + 1) - ∑ j ∈ Finset.range (i + 1), b j))
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    b i - ∑ r ∈ Finset.range i, b r ≤ b j - ∑ r ∈ Finset.range j, b r := by
  rcases i with _ | i'
  · omega
  · rcases j with _ | j'
    · omega
    · exact hgap (by omega)

private theorem two_mul_le_succ_of_gap {b : ℕ → ℕ} (hb0 : b 0 = 1)
    (hgap : Monotone (fun i ↦ b (i + 1) - ∑ j ∈ Finset.range (i + 1), b j))
    (hsuper : ∀ i, ∑ j ∈ Finset.range (i + 1), b j < b (i + 1)) {k : ℕ} (hk : 1 ≤ k) :
    2 * b k ≤ b (k + 1) := by
  have hle := gap_mono_le hgap hk (by omega : k ≤ k + 1)
  rw [Finset.sum_range_succ] at hle
  have hlt := sum_range_lt_of_super hb0 hsuper k
  omega

private theorem add_sum_Ico_le_of_gap {b : ℕ → ℕ} (hb0 : b 0 = 1)
    (hgap : Monotone (fun i ↦ b (i + 1) - ∑ j ∈ Finset.range (i + 1), b j))
    (hsuper : ∀ i, ∑ j ∈ Finset.range (i + 1), b j < b (i + 1)) {k L : ℕ}
    (hk : 1 ≤ k) (hkL : k ≤ L) :
    b k + ∑ j ∈ Finset.Ico k L, b j ≤ b L := by
  induction L, hkL using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [sum_Ico_succ_top_nat hm]
    have h2 := two_mul_le_succ_of_gap hb0 hgap hsuper (by omega : 1 ≤ m)
    omega

private theorem sum_filter_split (b : ℕ → ℕ) (F : Finset ℕ) (M : ℕ) :
    ∑ j ∈ F.filter (· < M), b j + ∑ j ∈ F.filter (M ≤ ·), b j = ∑ j ∈ F, b j := by
  have hdisj : Disjoint (F.filter (· < M)) (F.filter (M ≤ ·)) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    simp only [Finset.mem_filter] at hj1 hj2; omega
  have hunion : F.filter (· < M) ∪ F.filter (M ≤ ·) = F := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun h ↦ by by_cases hj : j < M <;> [left; right] <;> exact ⟨h, by omega⟩⟩
  rw [← Finset.sum_union hdisj, hunion]

private theorem max_symmDiff_mem_right {b : ℕ → ℕ} (hb0 : b 0 = 1)
    (hsuper : ∀ i, ∑ j ∈ Finset.range (i + 1), b j < b (i + 1)) {F₁ F₂ : Finset ℕ}
    (hlt : ∑ j ∈ F₁, b j < ∑ j ∈ F₂, b j) :
    ∃ k, k ∈ F₂ ∧ k ∉ F₁ ∧ F₁.filter (k + 1 ≤ ·) = F₂.filter (k + 1 ≤ ·) ∧
      ∑ j ∈ F₁.filter (· < k + 1), b j ≤ ∑ j ∈ Finset.range k, b j ∧
      b k ≤ ∑ j ∈ F₂.filter (· < k + 1), b j := by
  let D : Finset ℕ := (F₁ \ F₂) ∪ (F₂ \ F₁)
  have hD : D.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have heq : F₁ = F₂ := Finset.Subset.antisymm
      (Finset.sdiff_eq_empty_iff_subset.mp
        (Finset.Subset.antisymm (hne ▸ Finset.subset_union_left) (Finset.empty_subset _)))
      (Finset.sdiff_eq_empty_iff_subset.mp
        (Finset.Subset.antisymm (hne ▸ Finset.subset_union_right) (Finset.empty_subset _)))
    subst heq; omega
  let k : ℕ := D.max' hD
  have hk_mem : k ∈ D := Finset.max'_mem D hD
  have hhi : F₁.filter (k + 1 ≤ ·) = F₂.filter (k + 1 ≤ ·) := by
    ext j; simp only [Finset.mem_filter]
    constructor <;> rintro ⟨hj, hkj⟩ <;> refine ⟨?_, hkj⟩ <;> by_contra hj'
    · have := Finset.le_max' D j (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hj, hj'⟩)); omega
    · have := Finset.le_max' D j (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hj, hj'⟩)); omega
  have hsplit1 := sum_filter_split b F₁ (k + 1)
  have hsplit2 := sum_filter_split b F₂ (k + 1)
  have hk2 : k ∈ F₂ \ F₁ := by
    rcases Finset.mem_union.mp hk_mem with hk1 | hk2
    · exfalso
      have hk_not2 : k ∉ F₂ := (Finset.mem_sdiff.mp hk1).2
      have hle1 : b k ≤ ∑ j ∈ F₁.filter (· < k + 1), b j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hk1).1, Nat.lt_succ_self k⟩)
      have hle2 : ∑ j ∈ F₂.filter (· < k + 1), b j ≤ ∑ j ∈ Finset.range k, b j :=
        Finset.sum_le_sum_of_subset fun j hj ↦ by
          have hj' := Finset.mem_filter.mp hj
          exact Finset.mem_range.mpr (lt_of_le_of_ne (Nat.lt_succ_iff.mp hj'.2)
            (fun heq ↦ hk_not2 (heq ▸ hj'.1)))
      have hlt_k := sum_range_lt_of_super hb0 hsuper k
      rw [hhi] at hsplit1; omega
    · exact hk2
  have hk_not1 : k ∉ F₁ := (Finset.mem_sdiff.mp hk2).2
  refine ⟨k, (Finset.mem_sdiff.mp hk2).1, hk_not1, hhi, ?_, ?_⟩
  · exact Finset.sum_le_sum_of_subset fun j hj ↦ by
      have hj' := Finset.mem_filter.mp hj
      exact Finset.mem_range.mpr (lt_of_le_of_ne (Nat.lt_succ_iff.mp hj'.2)
        (fun heq ↦ hk_not1 (heq ▸ hj'.1)))
  · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hk2).1, Nat.lt_succ_self k⟩)

private theorem tail_sum_sep {b : ℕ → ℕ} (hb0 : b 0 = 1)
    (hsuper : ∀ i, ∑ j ∈ Finset.range (i + 1), b j < b (i + 1)) {n : ℕ} {H₁ H₂ : Finset ℕ}
    (hH₁ : ∀ j ∈ H₁, n ≤ j) (hH₂ : ∀ j ∈ H₂, n ≤ j)
    (hlt : ∑ j ∈ H₁, b j < ∑ j ∈ H₂, b j) :
    ∑ j ∈ H₁, b j + ∑ j ∈ Finset.range n, b j < ∑ j ∈ H₂, b j := by
  obtain ⟨M, hM2, hM_not1, hhi, _, hle2⟩ := max_symmDiff_mem_right hb0 hsuper hlt
  have hsplit1 := sum_filter_split b H₁ (M + 1)
  have hsplit2 := sum_filter_split b H₂ (M + 1)
  have hle1 : ∑ j ∈ H₁.filter (· < M + 1), b j ≤ ∑ j ∈ Finset.Ico n M, b j :=
    Finset.sum_le_sum_of_subset fun j hj ↦ by
      have hj' := Finset.mem_filter.mp hj
      exact Finset.mem_Ico.mpr ⟨hH₁ j hj'.1, lt_of_le_of_ne (Nat.lt_succ_iff.mp hj'.2)
        (fun heq ↦ hM_not1 (heq ▸ hj'.1))⟩
  have hsum_Ico := sum_range_add_sum_Ico_nat (hH₂ M hM2) b
  have hltM := sum_range_lt_of_super hb0 hsuper M
  rw [hhi] at hsplit1; omega

private theorem isMaxGap_subsetSums_iff {b : ℕ → ℕ} (hb0 : b 0 = 1)
    (hsuper : ∀ i, ∑ j ∈ Finset.range (i + 1), b j < b (i + 1)) {x y : ℕ} :
    IsMaxGap (Nat.subsetSums b) x y ↔
      ∃ k H, (∀ j ∈ H, k < j) ∧ ∑ j ∈ Finset.range k, b j + 1 < b k ∧
        x = ∑ j ∈ H, b j + ∑ j ∈ Finset.range k, b j ∧ y = ∑ j ∈ H, b j + b k := by
  constructor
  · rintro ⟨hxy, ⟨F₁, rfl⟩, ⟨F₂, rfl⟩, hno⟩
    obtain ⟨k, _, _, hhi, hle1, hle2⟩ :=
      max_symmDiff_mem_right hb0 hsuper (by omega : ∑ j ∈ F₁, b j < ∑ j ∈ F₂, b j)
    have hsplit1 := sum_filter_split b F₁ (k + 1)
    have hsplit2 := sum_filter_split b F₂ (k + 1)
    rw [hhi] at hsplit1
    set H := F₂.filter (k + 1 ≤ ·)
    have hmem_x' : ∑ j ∈ H, b j + ∑ j ∈ Finset.range k, b j ∈ Nat.subsetSums b := by
      refine ⟨H ∪ Finset.range k, ?_⟩
      have hdisj : Disjoint H (Finset.range k) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [H, Finset.mem_filter, Finset.mem_range] at hj1 hj2; omega
      rw [Finset.sum_union hdisj]
    have hmem_y' : ∑ j ∈ H, b j + b k ∈ Nat.subsetSums b :=
      ⟨insert k H, by rw [Finset.sum_insert (by simp [H]), add_comm]⟩
    have hlt := sum_range_lt_of_super hb0 hsuper k
    have hx_eq : ∑ j ∈ F₁, b j = ∑ j ∈ H, b j + ∑ j ∈ Finset.range k, b j := by
      by_contra hne; exact hno _ (by omega) (by omega) hmem_x'
    have hy_eq : ∑ j ∈ F₂, b j = ∑ j ∈ H, b j + b k := by
      by_contra hne; exact hno _ (by omega) (by omega) hmem_y'
    exact ⟨k, H, fun j hj ↦ (Finset.mem_filter.mp hj).2, by omega, hx_eq, hy_eq⟩
  · rintro ⟨k, H, hH, hgap_k, rfl, rfl⟩
    refine ⟨by omega, ?_, ⟨insert k H, by
        rw [Finset.sum_insert (fun h ↦ by have := hH k h; omega), add_comm]⟩, ?_⟩
    · refine ⟨H ∪ Finset.range k, ?_⟩
      have hdisj : Disjoint H (Finset.range k) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        have := hH j hj1; have := Finset.mem_range.mp hj2; omega
      rw [Finset.sum_union hdisj]
    · rintro z hzl hzr ⟨G, rfl⟩
      have hGsplit := sum_filter_split b G (k + 1)
      have hH_ge : ∀ j ∈ H, k + 1 ≤ j := fun j hj ↦ Nat.succ_le_of_lt (hH j hj)
      have hG_ge : ∀ j ∈ G.filter (k + 1 ≤ ·), k + 1 ≤ j := fun j hj ↦ (Finset.mem_filter.mp hj).2
      have hlo_bound : ∑ j ∈ G.filter (· < k + 1), b j ≤ ∑ j ∈ Finset.range (k + 1), b j :=
        Finset.sum_le_sum_of_subset fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      rcases lt_trichotomy (∑ j ∈ G.filter (k + 1 ≤ ·), b j) (∑ j ∈ H, b j) with hlt | heq | hgt
      · have := tail_sum_sep hb0 hsuper hG_ge hH_ge hlt; omega
      · rw [heq] at hGsplit
        by_cases hkG : k ∈ G.filter (· < k + 1)
        · have := Finset.single_le_sum (f := b) (fun _ _ ↦ Nat.zero_le _) hkG; omega
        · have hle : ∑ j ∈ G.filter (· < k + 1), b j ≤ ∑ j ∈ Finset.range k, b j :=
            Finset.sum_le_sum_of_subset fun j hj ↦ by
              have hj' := Finset.mem_filter.mp hj
              exact Finset.mem_range.mpr (lt_of_le_of_ne (Nat.lt_succ_iff.mp hj'.2)
                (fun hjk ↦ hkG (hjk ▸ hj)))
          omega
      · have := tail_sum_sep hb0 hsuper hH_ge hG_ge hgt
        have hbk_le : b k ≤ ∑ j ∈ Finset.range (k + 1), b j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self k))
        omega

private theorem mem_subsetSums_Icc_tail {b : ℕ → ℕ} (hb0 : b 0 = 1)
    (hsuper : ∀ i, ∑ j ∈ Finset.range (i + 1), b j < b (i + 1)) {k z : ℕ} {H : Finset ℕ}
    (hH : ∀ j ∈ H, k < j) (hz : z ∈ Nat.subsetSums b)
    (hzl : ∑ j ∈ H, b j ≤ z) (hzr : z ≤ ∑ j ∈ H, b j + ∑ j ∈ Finset.range k, b j) :
    ∃ G₀ : Finset ℕ, G₀ ⊆ Finset.range k ∧ z = ∑ j ∈ H, b j + ∑ j ∈ G₀, b j := by
  obtain ⟨G, rfl⟩ := hz
  have hGsplit := sum_filter_split b G (k + 1)
  have hH_ge : ∀ j ∈ H, k + 1 ≤ j := fun j hj ↦ Nat.succ_le_of_lt (hH j hj)
  have hG_ge : ∀ j ∈ G.filter (k + 1 ≤ ·), k + 1 ≤ j := fun j hj ↦ (Finset.mem_filter.mp hj).2
  have hlo_bound : ∑ j ∈ G.filter (· < k + 1), b j ≤ ∑ j ∈ Finset.range (k + 1), b j :=
    Finset.sum_le_sum_of_subset fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
  rcases lt_trichotomy (∑ j ∈ G.filter (k + 1 ≤ ·), b j) (∑ j ∈ H, b j) with hlt | heq | hgt
  · have := tail_sum_sep hb0 hsuper hG_ge hH_ge hlt; omega
  · rw [heq] at hGsplit
    have hlt_k := sum_range_lt_of_super hb0 hsuper k
    have hk_not : k ∉ G.filter (· < k + 1) := fun hkG ↦ by
      have := Finset.single_le_sum (f := b) (fun _ _ ↦ Nat.zero_le _) hkG; omega
    refine ⟨G.filter (· < k + 1), fun j hj ↦ ?_, by omega⟩
    have hj' := Finset.mem_filter.mp hj
    exact Finset.mem_range.mpr (lt_of_le_of_ne (Nat.lt_succ_iff.mp hj'.2)
      (fun hjk ↦ hk_not (hjk ▸ hj)))
  · have := tail_sum_sep hb0 hsuper hH_ge hG_ge hgt
    have hbk_le : b k ≤ ∑ j ∈ Finset.range (k + 1), b j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self k))
    have hlt_k := sum_range_lt_of_super hb0 hsuper k; omega

private theorem gap_above_tail_lt_index {b : ℕ → ℕ} (hb0 : b 0 = 1)
    (hsuper : ∀ i, ∑ j ∈ Finset.range (i + 1), b j < b (i + 1)) {k x' y' : ℕ} {H : Finset ℕ}
    (hH : ∀ j ∈ H, k < j) (hg : IsMaxGap (Nat.subsetSums b) x' y')
    (hcx : ∑ j ∈ H, b j ≤ x') (hyc : y' ≤ ∑ j ∈ H, b j + ∑ j ∈ Finset.range k, b j) :
    ∃ j H', j < k ∧ (∀ i ∈ H', j < i) ∧ ∑ i ∈ Finset.range j, b i + 1 < b j ∧
      x' = ∑ i ∈ H', b i + ∑ i ∈ Finset.range j, b i ∧ y' = ∑ i ∈ H', b i + b j ∧
      ∑ i ∈ H'.filter (k + 1 ≤ ·), b i = ∑ i ∈ H, b i ∧ k ∉ H' := by
  have hg_lt := hg.1
  obtain ⟨j, H', hH', hgap_j, hx', hy'⟩ := (isMaxGap_subsetSums_iff hb0 hsuper).mp hg
  have hH_ge : ∀ i ∈ H, k + 1 ≤ i := fun i hi ↦ Nat.succ_le_of_lt (hH i hi)
  have hlt_k := sum_range_lt_of_super hb0 hsuper k
  have hle_r : ∑ i ∈ Finset.range k, b i ≤ ∑ i ∈ Finset.range (k + 1), b i := by
    rw [Finset.sum_range_succ]; omega
  have hjk : j < k := by
    by_contra hkj
    have hkj' : k ≤ j := not_lt.mp hkj
    have hsub1 : ∀ i ∈ H', k + 1 ≤ i := fun i hi ↦ by have := hH' i hi; omega
    by_cases hjk_eq : j = k
    · subst hjk_eq
      rcases lt_trichotomy (∑ i ∈ H', b i) (∑ i ∈ H, b i) with hlt | heq | hgt
      · have := tail_sum_sep hb0 hsuper hsub1 hH_ge hlt
        have := Finset.sum_range_succ b j; omega
      · omega
      · have := tail_sum_sep hb0 hsuper hH_ge hsub1 hgt; omega
    · have hklt : k < j := lt_of_le_of_ne hkj' (Ne.symm hjk_eq)
      have hy'_eq : y' = ∑ i ∈ insert j H', b i := by
        rw [hy', Finset.sum_insert (fun hmem ↦ by have := hH' j hmem; omega), add_comm]
      have hge_k1 : ∀ i ∈ insert j H', k + 1 ≤ i := fun i hi ↦ by
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact Nat.succ_le_of_lt hklt
        · exact hsub1 i hi'
      rcases lt_trichotomy y' (∑ i ∈ H, b i) with hlt | heq | hgt
      · omega
      · omega
      · rw [hy'_eq] at hgt
        have hsep := tail_sum_sep hb0 hsuper hH_ge hge_k1 hgt
        rw [← hy'_eq] at hsep; omega
  have hH'_split := sum_filter_split b H' (k + 1)
  have hH'_ge : ∀ i ∈ H'.filter (k + 1 ≤ ·), k + 1 ≤ i := fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hhi_eq : ∑ i ∈ H'.filter (k + 1 ≤ ·), b i = ∑ i ∈ H, b i := by
    rcases lt_trichotomy (∑ i ∈ H'.filter (k + 1 ≤ ·), b i) (∑ i ∈ H, b i) with hlt | heq | hgt
    · have := tail_sum_sep hb0 hsuper hH'_ge hH_ge hlt
      have hlo_sub : H'.filter (· < k + 1) ∪ {j} ⊆ Finset.range (k + 1) := fun i hi ↦ by
        rcases Finset.mem_union.mp hi with hi1 | hi2
        · exact Finset.mem_range.mpr (Finset.mem_filter.mp hi1).2
        · rw [Finset.mem_singleton.mp hi2]; exact Finset.mem_range.mpr (Nat.lt_succ_of_lt hjk)
      have hlo_disj : Disjoint (H'.filter (· < k + 1)) {j} := by
        rw [Finset.disjoint_singleton_right]
        intro hmem; have := hH' j (Finset.mem_filter.mp hmem).1; omega
      have hle_sum : ∑ i ∈ H'.filter (· < k + 1), b i + b j ≤ ∑ i ∈ Finset.range (k + 1), b i := by
        rw [← Finset.sum_singleton b j, ← Finset.sum_union hlo_disj]
        exact Finset.sum_le_sum_of_subset hlo_sub
      omega
    · exact heq
    · have := tail_sum_sep hb0 hsuper hH_ge hH'_ge hgt; omega
  have hk_not_H' : k ∉ H' := fun hkH ↦ by
    have hbk_le := Finset.single_le_sum (f := b) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨hkH, Nat.lt_succ_self k⟩ : k ∈ H'.filter (· < k + 1))
    omega
  exact ⟨j, H', hjk, hH', hgap_j, hx', hy', hhi_eq, hk_not_H'⟩

/-- **Repaired superincreasing converse**: if `b : ℕ → ℕ` satisfies `b 0 = 1`, the
superincreasing condition `∀ i, ∑ j ≤ i, b j < b (i + 1)`, and monotonicity of gap lengths
`i ↦ b (i + 1) - ∑ j ≤ i, b j`, then `Nat.subsetSums b` is a Cantor-type sequence of integers. -/
theorem isCantorTypeSeq_subsetSums {b : ℕ → ℕ} (hb0 : b 0 = 1)
    (hsuper : ∀ i, ∑ j ∈ Finset.range (i + 1), b j < b (i + 1))
    (hgap : Monotone (fun i ↦ b (i + 1) - ∑ j ∈ Finset.range (i + 1), b j)) :
    IsCantorTypeSeq (Nat.subsetSums b) := by
  classical
  have hmono : StrictMono b := strictMono_of_superincreasing hsuper
  refine ⟨Nat.zero_mem_subsetSums b, hb0 ▸ Nat.apply_mem_subsetSums b 0, ?_, ?_⟩
  · intro z hz
    have hz0 : z ≠ 0 := fun h0 ↦ hz (h0 ▸ Nat.zero_mem_subsetSums b)
    have hzb : z < b (z + 1) := lt_of_lt_of_le (Nat.lt_succ_self z) (hmono.id_le (z + 1))
    let Slo := (Finset.range z).filter (· ∈ Nat.subsetSums b)
    have h0S : 0 ∈ Slo := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.pos_of_ne_zero hz0), Nat.zero_mem_subsetSums b⟩
    let Shi := (Finset.Ioc z (b (z + 1))).filter (· ∈ Nat.subsetSums b)
    have hbS : b (z + 1) ∈ Shi := Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨hzb, le_rfl⟩, Nat.apply_mem_subsetSums b (z + 1)⟩
    let x := Slo.max' ⟨0, h0S⟩; let y := Shi.min' ⟨b (z + 1), hbS⟩
    have hx_m := Finset.mem_filter.mp (Finset.max'_mem Slo ⟨0, h0S⟩)
    have hy_m := Finset.mem_filter.mp (Finset.min'_mem Shi ⟨b (z + 1), hbS⟩)
    have hx_lt : x < z := Finset.mem_range.mp hx_m.1
    have hy_ioc := Finset.mem_Ioc.mp hy_m.1
    refine ⟨x, y, ⟨by omega, hx_m.2, hy_m.2, fun w hwx hwy hw ↦ ?_⟩, hx_lt, hy_ioc.1⟩
    rcases lt_trichotomy w z with hwz | rfl | hwz
    · have := Finset.le_max' Slo w (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hwz, hw⟩); omega
    · exact hz hw
    · have := Finset.min'_le Shi w
        (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hwz, hy_ioc.2.trans' hwy.le⟩, hw⟩)
      omega
  · intro α x y hgap_xy hpref
    obtain ⟨k, H, hH, hgap_k, rfl, rfl⟩ := (isMaxGap_subsetSums_iff hb0 hsuper).mp hgap_xy
    have hk1 : 1 ≤ k := by
      by_contra hk0; have hk0' : k = 0 := by omega
      subst hk0'; simp [hb0] at hgap_k
    let R := (Finset.Ico 1 (k + 1)).filter
      (fun r ↦ b r - ∑ j ∈ Finset.range r, b j = b k - ∑ j ∈ Finset.range k, b j)
    have hkR : k ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hk1, Nat.lt_succ_self k⟩, rfl⟩
    let r := R.min' ⟨k, hkR⟩
    have hrR := Finset.mem_filter.mp (R.min'_mem ⟨k, hkR⟩)
    have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hrR.1).1
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hrR.1).2
    have hgap_r : b r - ∑ j ∈ Finset.range r, b j = b k - ∑ j ∈ Finset.range k, b j := hrR.2
    have hr_min : ∀ j, 1 ≤ j → j < r →
        b j - ∑ i ∈ Finset.range j, b i < b k - ∑ i ∈ Finset.range k, b i := fun j hj1 hjr ↦ by
      have hle := gap_mono_le hgap hj1 (le_trans hjr.le hrk)
      have hne : b j - ∑ i ∈ Finset.range j, b i ≠ b k - ∑ i ∈ Finset.range k, b i := fun heq ↦ by
        have := Finset.min'_le R j (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, by omega⟩, heq⟩)
        omega
      omega
    have hdoub : ∀ j, r ≤ j → j < k → b (j + 1) = 2 * b j := fun j hrj hjk ↦ by
      have hle1 := gap_mono_le hgap hr1 hrj
      have hle2 := gap_mono_le hgap (by omega : 1 ≤ j) (by omega : j ≤ j + 1)
      have hle3 := gap_mono_le hgap (by omega : 1 ≤ j + 1) (Nat.succ_le_of_lt hjk)
      have hsum_j1 := Finset.sum_range_succ b j
      have h2 := two_mul_le_succ_of_gap hb0 hgap hsuper (by omega : 1 ≤ j); omega
    have hsum_Ico_add : ∀ m, r ≤ m → m ≤ k → b r + ∑ i ∈ Finset.Ico r m, b i = b m := by
      intro m hrm hmk
      induction m, hrm using Nat.le_induction with
      | base => simp
      | succ j hj ih =>
        rw [sum_Ico_succ_top_nat hj, ← add_assoc, ih (by omega), hdoub j hj (by omega)]; omega
    have hsum_range_split := sum_range_add_sum_Ico_nat hrk b
    rcases lt_or_eq_of_le hrk with hrk_lt | hrk_eq
    · let H_prev : Finset ℕ := H ∪ Finset.Ico (r + 1) k
      have hH_prev : ∀ i ∈ H_prev, r < i := fun i hi ↦ by
        rcases Finset.mem_union.mp hi with hiH | hiIco
        · exact lt_of_lt_of_le hrk_lt (hH i hiH).le
        · exact (Finset.mem_Ico.mp hiIco).1
      have hdisj_HIco : Disjoint H (Finset.Ico (r + 1) k) := by
        rw [Finset.disjoint_left]; intro i hiH hiIco
        have := hH i hiH; have := (Finset.mem_Ico.mp hiIco).2; omega
      have hα_val : ∑ i ∈ H_prev, b i + b r = ∑ i ∈ H, b i + ∑ i ∈ Finset.Ico r k, b i := by
        have hIco_succ : Finset.Ico r k = insert r (Finset.Ico (r + 1) k) := by
          ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [Finset.sum_union hdisj_HIco, hIco_succ, Finset.sum_insert (by simp)]; omega
      have hgap_prev : IsMaxGap (Nat.subsetSums b)
          (∑ i ∈ H_prev, b i + ∑ i ∈ Finset.range r, b i) (∑ i ∈ H_prev, b i + b r) :=
        (isMaxGap_subsetSums_iff hb0 hsuper).mpr ⟨r, H_prev, hH_prev, by omega, rfl, rfl⟩
      have hα_pref : IsLargestNoLongerGapPrefix (Nat.subsetSums b) (∑ i ∈ H_prev, b i + b r)
          (∑ i ∈ H, b i + ∑ i ∈ Finset.range k, b i) (∑ i ∈ H, b i + b k) := by
        refine isLargestNoLongerGapPrefix_iff_min.mpr ⟨by omega, ?_, Or.inr
          ⟨∑ i ∈ H_prev, b i + ∑ i ∈ Finset.range r, b i, hgap_prev, by omega⟩⟩
        intro x' y' hg' hyx hlen'; by_contra hlt_α
        have hα_lt : ∑ i ∈ H_prev, b i + b r < y' := not_le.mp hlt_α
        have hyx' : ∑ i ∈ H, b i ≤ x' := by
          have := hg'.1; by_contra hltc
          exact hg'.2.2.2 (∑ i ∈ H, b i) (not_le.mp hltc) (by omega) ⟨H, rfl⟩
        obtain ⟨j, H', hjk, hH', hgap_j, hx', hy', hhi_eq, hk_not_H'⟩ :=
          gap_above_tail_lt_index hb0 hsuper hH hg' hyx' hyx
        by_cases hjr : j < r
        · have hj1 : 1 ≤ j := by
            by_contra hj0; have hj0' : j = 0 := by omega
            subst hj0'; simp [hb0] at hgap_j
          have := hr_min j hj1 hjr; omega
        · have hrj : r ≤ j := not_lt.mp hjr
          have hsplit_H' := sum_filter_split b H' (k + 1)
          have hlo_le : ∑ i ∈ H'.filter (· < k + 1), b i ≤ ∑ i ∈ Finset.Ico (j + 1) k, b i :=
            Finset.sum_le_sum_of_subset fun i hi ↦ by
              have hi' := Finset.mem_filter.mp hi
              exact Finset.mem_Ico.mpr ⟨hH' i hi'.1,
                lt_of_le_of_ne (Nat.lt_succ_iff.mp hi'.2) (fun heq ↦ hk_not_H' (heq ▸ hi'.1))⟩
          have hIco_jk : b j + ∑ i ∈ Finset.Ico (j + 1) k, b i ≤ ∑ i ∈ Finset.Ico r k, b i := by
            have h1 : Finset.Ico j k = insert j (Finset.Ico (j + 1) k) := by
              ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [← Finset.sum_insert (by simp : j ∉ Finset.Ico (j + 1) k), ← h1]
            exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left hrj)
          omega
      rcases hpref.unique hα_pref with rfl
      have := hsum_Ico_add k hrk_lt.le le_rfl
      rw [show ∑ i ∈ H, b i + b k - (∑ i ∈ H_prev, b i + b r) = b r by omega]
      refine ⟨fun z hz hzl hzr ↦ ?_, ∑ i ∈ insert k H, b i + ∑ i ∈ Finset.range r, b i,
        ∑ i ∈ insert k H, b i + b r, ?_, ?_⟩
      · obtain ⟨G₀, hG₀, rfl⟩ := mem_subsetSums_Icc_tail hb0 hsuper hH hz (by omega) hzr
        have hIco_sub : Finset.Ico r k ⊆ G₀ := fun i hiIco ↦ by
          by_contra hiG₀
          have hle1 := Finset.sum_le_sum_of_subset (f := b) (fun j hj ↦
            Finset.mem_erase.mpr ⟨fun heq ↦ hiG₀ (heq ▸ hj), hG₀ hj⟩ :
            G₀ ⊆ (Finset.range k).erase i)
          have hadd := Finset.add_sum_erase (Finset.range k) b
            (Finset.mem_range.mpr (Finset.mem_Ico.mp hiIco).2)
          have hbi_ge : b r ≤ b i := hmono.monotone (Finset.mem_Ico.mp hiIco).1
          have hlt_r := sum_range_lt_of_super hb0 hsuper r; omega
        have hk_not_H : k ∉ H := fun hmem ↦ by have := hH k hmem; omega
        have hG₀_split : ∑ j ∈ G₀, b j = ∑ j ∈ Finset.Ico r k, b j +
            ∑ j ∈ G₀ \ Finset.Ico r k, b j := by rw [← Finset.sum_sdiff hIco_sub, add_comm]
        have hdisj_rem : Disjoint (G₀ \ Finset.Ico r k) (insert k H) := by
          rw [Finset.disjoint_left]; intro j hj1 hj2
          have hj1' := hG₀ (Finset.mem_sdiff.mp hj1).1
          have hj2' := (Finset.mem_sdiff.mp hj1).2
          simp only [Finset.mem_range, Finset.mem_Ico, not_and] at hj1' hj2'
          rcases Finset.mem_insert.mp hj2 with rfl | hjH <;> [omega; (have := hH j hjH; omega)]
        refine ⟨(G₀ \ Finset.Ico r k) ∪ insert k H, ?_⟩
        rw [Finset.sum_union hdisj_rem, Finset.sum_insert hk_not_H, hG₀_split]; omega
      · refine (isMaxGap_subsetSums_iff hb0 hsuper).mpr ⟨r, insert k H, ?_, by omega, rfl, rfl⟩
        intro j hj; rcases Finset.mem_insert.mp hj with rfl | hjH
        · exact hrk_lt
        · exact lt_trans hrk_lt (hH j hjH)
      · have hk_not_H : k ∉ H := fun hmem ↦ by have := hH k hmem; omega
        have hsum_ins : ∑ i ∈ insert k H, b i = b k + ∑ i ∈ H, b i := Finset.sum_insert hk_not_H
        intro z hzx hzy; omega
    · have hk_eq_r : k = r := hrk_eq.symm
      rw [hk_eq_r] at hH hgap_k hpref ⊢
      have hα_eq : α = ∑ i ∈ H, b i := by
        by_cases hH_empty : H = ∅
        · subst hH_empty; simp only [Finset.sum_empty]
          refine hpref.unique
            (isLargestNoLongerGapPrefix_iff_min.mpr ⟨Nat.zero_le _, ?_, Or.inl rfl⟩)
          intro x' y' hg' hyx hlen'
          obtain ⟨j, H', _, _, hx', hy'⟩ := (isMaxGap_subsetSums_iff hb0 hsuper).mp hg'
          simp only [Finset.sum_empty, zero_add] at hyx hlen'
          have hj_lt : j < r := by
            by_contra hle
            have hbrj : b r ≤ b j := hmono.monotone (not_lt.mp hle)
            have hlt_r := sum_range_lt_of_super hb0 hsuper r; omega
          by_cases hj0 : j = 0
          · subst hj0; have := hg'.1; simp [hb0] at *
          · have := hr_min j (by omega) hj_lt; rw [hx', hy'] at hlen'; omega
        · obtain ⟨j₀, hj₀H⟩ := Finset.nonempty_iff_ne_empty.mpr hH_empty
          let j_min := H.min' ⟨j₀, hj₀H⟩
          have hj_min_mem : j_min ∈ H := Finset.min'_mem H ⟨j₀, hj₀H⟩
          have hkj : r < j_min := hH j_min hj_min_mem
          let H_prev := H.erase j_min
          have hH_prev : ∀ i ∈ H_prev, j_min < i := fun i hi ↦ by
            have hi' := Finset.mem_erase.mp hi
            exact lt_of_le_of_ne (Finset.min'_le H i hi'.2) (Ne.symm hi'.1)
          have hgap_mono_j := gap_mono_le hgap hr1 (le_of_lt hkj)
          have hH_sum : ∑ i ∈ H, b i = ∑ i ∈ H_prev, b i + b j_min := by
            rw [← Finset.add_sum_erase H b hj_min_mem, add_comm]
          have hgap_prev : IsMaxGap (Nat.subsetSums b)
              (∑ i ∈ H_prev, b i + ∑ i ∈ Finset.range j_min, b i) (∑ i ∈ H, b i) := by
            rw [hH_sum]
            exact (isMaxGap_subsetSums_iff hb0 hsuper).mpr
              ⟨j_min, H_prev, hH_prev, by omega, rfl, rfl⟩
          refine hpref.unique (isLargestNoLongerGapPrefix_iff_min.mpr ⟨Nat.le_add_right _ _, ?_,
            Or.inr ⟨∑ i ∈ H_prev, b i + ∑ i ∈ Finset.range j_min, b i, hgap_prev,
              by rw [hH_sum]; omega⟩⟩)
          intro x' y' hg' hyx hlen'; by_contra hlt_α
          have hα_lt : ∑ i ∈ H, b i < y' := not_le.mp hlt_α
          have hyx' : ∑ i ∈ H, b i ≤ x' := by
            by_contra hltc
            exact hg'.2.2.2 (∑ i ∈ H, b i) (not_le.mp hltc) hα_lt ⟨H, rfl⟩
          obtain ⟨j, _, hjr, _, _, _, _, _, _⟩ :=
            gap_above_tail_lt_index hb0 hsuper hH hg' hyx' hyx
          have hj0 : 1 ≤ j := by
            by_contra hj0'; have hj0'' : j = 0 := by omega
            subst hj0''; have := hg'.1; omega
          have := hr_min j hj0 hjr; omega
      subst hα_eq
      rw [show ∑ i ∈ H, b i + b r - ∑ i ∈ H, b i = b r by omega]
      let B_sup := max (r + 1) (H.sup id + 1)
      let L_set := (Finset.Ico (r + 1) (B_sup + 1)).filter (· ∉ H)
      have hL_ne : L_set.Nonempty := ⟨B_sup, Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨le_max_left _ _, Nat.lt_succ_self B_sup⟩, fun hmem ↦ by
          have := Finset.le_sup (f := id) hmem; simp only [id_eq] at this; omega⟩⟩
      let L := L_set.min' hL_ne
      have hL_mem := Finset.mem_filter.mp (L_set.min'_mem hL_ne)
      have hrL : r + 1 ≤ L := (Finset.mem_Ico.mp hL_mem.1).1
      have hL_lt : L < B_sup + 1 := (Finset.mem_Ico.mp hL_mem.1).2
      have hL_not_H : L ∉ H := hL_mem.2
      have hIco_sub_H : Finset.Ico (r + 1) L ⊆ H := fun i hi ↦ by
        by_contra hiH
        have hi_ico := Finset.mem_Ico.mp hi
        have := Finset.min'_le L_set i
          (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi_ico.1, by omega⟩, hiH⟩)
        omega
      let H_hi := H \ Finset.Ico (r + 1) L
      have hH_hi : ∀ i ∈ H_hi, L < i := fun i hi ↦ by
        have hi1 := (Finset.mem_sdiff.mp hi).1; have hi2 := (Finset.mem_sdiff.mp hi).2
        simp only [Finset.mem_Ico, not_and, not_lt] at hi2
        exact lt_of_le_of_ne (hi2 (Nat.succ_le_of_lt (hH i hi1)))
          (fun heq ↦ hL_not_H (heq ▸ hi1))
      have hH_split : ∑ i ∈ H, b i = ∑ i ∈ H_hi, b i + ∑ i ∈ Finset.Ico (r + 1) L, b i := by
        rw [← Finset.sum_sdiff hIco_sub_H, add_comm]
      have hsum_L := sum_range_add_sum_Ico_nat hrL b
      have h2r := two_mul_le_succ_of_gap hb0 hgap hsuper hr1
      have hIco_L := add_sum_Ico_le_of_gap hb0 hgap hsuper (by omega : 1 ≤ r + 1) hrL
      have hgap_L : ∑ i ∈ Finset.range L, b i + 1 < b L := by
        have hlt_r := sum_range_lt_of_super hb0 hsuper r
        rw [← hsum_L, Finset.sum_range_succ]; omega
      refine ⟨fun z hz hzl hzr ↦ ?_, ∑ i ∈ H_hi, b i + ∑ i ∈ Finset.range L, b i,
        ∑ i ∈ H_hi, b i + b L, (isMaxGap_subsetSums_iff hb0 hsuper).mpr
          ⟨L, H_hi, hH_hi, hgap_L, rfl, rfl⟩, ?_⟩
      · obtain ⟨G₀, hG₀, rfl⟩ := mem_subsetSums_Icc_tail hb0 hsuper hH hz hzl hzr
        have hdisj : Disjoint G₀ (insert r H) := by
          rw [Finset.disjoint_left]; intro i hi1 hi2
          have := Finset.mem_range.mp (hG₀ hi1)
          rcases Finset.mem_insert.mp hi2 with rfl | hiH
          · omega
          · have := hH i hiH; omega
        refine ⟨G₀ ∪ insert r H, ?_⟩
        rw [Finset.sum_union hdisj,
          Finset.sum_insert (fun hmem ↦ by have := hH r hmem; omega)]; omega
      · intro z hzx hzy
        rw [hH_split] at hzx hzy
        rw [← hsum_L, Finset.sum_range_succ]; omega

end Papers.arxiv_2307_07237
