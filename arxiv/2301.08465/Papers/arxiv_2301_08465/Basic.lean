module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Tang, "Hinged-rulers fold in
   $2-\Theta(\frac{1}{2^{n/4}})$", arXiv:2301.08465 (v2), https://arxiv.org/abs/2301.08465v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.Lattice

import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Hinged-Ruler Step-Cover and Fit Definitions

Basic definitions and elementary properties for the one-dimensional hinged-ruler-folding problem:
partial sums `partialSum`, folding range `hingeRange`, step-cover `stepCover`, and worst-case fit
`fit`, together with continuity, compactness attainment, monotonicity in dimension, the greedy
upper bound `fit n ≤ 2`, and the numerical example from Figure 1.

## Main declarations

- `Papers.arxiv_2301_08465.unitCube`: the cube `[0, 1]^n` of admissible segment lengths.
- `Papers.arxiv_2301_08465.partialSum`: partial sums `s_i` of signed segment lengths.
- `Papers.arxiv_2301_08465.hingeRange`: range `max_k s_k - min_k s_k` of a folding.
- `Papers.arxiv_2301_08465.stepCover`: minimum range over all sign choices `e ∈ {±1}^n`.
- `Papers.arxiv_2301_08465.fit`: maximum step-cover over `a ∈ [0, 1]^n`.
- `Papers.arxiv_2301_08465.fit_mono`: monotonicity `fit n ≤ fit (n + 1)`.
- `Papers.arxiv_2301_08465.fit_le_two`: greedy upper bound `fit n ≤ 2`.
- `Papers.arxiv_2301_08465.fig_range_example`: exact folding range and step-cover for the
  seven-segment example.

## Source correspondence

Formalizes Section 1 (`stepcover.tex:32-86`) and Figure 1 (,
`stepcover.tex:45-75`) of Colin Tang (`arXiv:2301.08465v2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_08465

/-- The unit hypercube `[0, 1]^n` of admissible hinged-ruler segment lengths. -/
def unitCube (n : ℕ) : Set (Fin n → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1

theorem unitCube_def (n : ℕ) :
    unitCube n = Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1 := by
  simp only [unitCube]

@[simp]
theorem mem_unitCube_iff {n : ℕ} {a : Fin n → ℝ} :
    a ∈ unitCube n ↔ ∀ i : Fin n, a i ∈ Set.Icc (0 : ℝ) 1 := by
  simp [unitCube, Pi.le_def, forall_and]

/-- The unit hypercube `[0, 1]^n` is nonempty for every `n : ℕ`. -/
theorem unitCube_nonempty (n : ℕ) : (unitCube n).Nonempty :=
  ⟨fun _ ↦ 0, mem_unitCube_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩

/-- The unit hypercube `[0, 1]^n` is compact in the product topology. -/
theorem isCompact_unitCube (n : ℕ) : IsCompact (unitCube n) := by
  rw [unitCube_def]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Partial sums `s_i = ∑_{k < i} e_k a_k` for `0 ≤ i ≤ n` along a folded hinged ruler. -/
def partialSum {n : ℕ} (e : Fin n → ℤˣ) (a : Fin n → ℝ) (i : Fin (n + 1)) : ℝ :=
  ∑ k : Fin n, if (k : ℕ) < i then ((e k : ℤ) : ℝ) * a k else 0

theorem partialSum_def {n : ℕ} :
    @partialSum n = fun (e : Fin n → ℤˣ) (a : Fin n → ℝ) (i : Fin (n + 1)) ↦
      ∑ k : Fin n, if (k : ℕ) < i then ((e k : ℤ) : ℝ) * a k else 0 := by
  ext e a i
  simp only [partialSum]

theorem partialSum_apply {n : ℕ} (e : Fin n → ℤˣ) (a : Fin n → ℝ) (i : Fin (n + 1)) :
    partialSum e a i = ∑ k : Fin n, if (k : ℕ) < i then ((e k : ℤ) : ℝ) * a k else 0 := by
  simp only [partialSum]

@[simp]
theorem partialSum_zero {n : ℕ} (e : Fin n → ℤˣ) (a : Fin n → ℝ) :
    partialSum e a 0 = 0 := by
  simp [partialSum]

/-- Recurrence relation `s_{i+1} = s_i + e_i a_i` for partial sums. -/
theorem partialSum_succ {n : ℕ} (e : Fin n → ℤˣ) (a : Fin n → ℝ) (i : Fin n) :
    partialSum e a i.succ = partialSum e a i.castSucc + ((e i : ℤ) : ℝ) * a i := by
  rw [partialSum_apply, partialSum_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h1 : (if (i : ℕ) < (i.succ : ℕ) then ((e i : ℤ) : ℝ) * a i else 0) =
      ((e i : ℤ) : ℝ) * a i := by
    simp
  have h2 : (if (i : ℕ) < (i.castSucc : ℕ) then ((e i : ℤ) : ℝ) * a i else 0) = 0 := by
    simp
  rw [h1, h2, zero_add, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hki : k ≠ i := (Finset.mem_erase.mp hk).1
  have hne : (k : ℕ) ≠ (i : ℕ) := fun h ↦ hki (Fin.ext h)
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff_lt_or_eq, hne, or_false]

/-- Difference between consecutive partial sums. -/
theorem partialSum_succ_sub_castSucc {n : ℕ} (e : Fin n → ℤˣ) (a : Fin n → ℝ) (i : Fin n) :
    partialSum e a i.succ - partialSum e a i.castSucc = ((e i : ℤ) : ℝ) * a i := by
  rw [partialSum_succ, add_sub_cancel_left]

@[simp]
theorem partialSum_neg {n : ℕ} (e : Fin n → ℤˣ) (a : Fin n → ℝ) (i : Fin (n + 1)) :
    partialSum (-e) a i = -partialSum e a i := by
  simp only [partialSum_apply, Pi.neg_apply, Units.val_neg, Int.cast_neg, neg_mul]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> ring

/-- Segment sum expression for `s_j - s_i` when `i ≤ j`. -/
theorem partialSum_sub_eq_sum {n : ℕ} (e : Fin n → ℤˣ) (a : Fin n → ℝ)
    {i j : Fin (n + 1)} (hij : i ≤ j) :
    partialSum e a j - partialSum e a i =
      ∑ k : Fin n, if (i : ℕ) ≤ k ∧ (k : ℕ) < j then ((e k : ℤ) : ℝ) * a k else 0 := by
  simp only [partialSum_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hij' : (i : ℕ) ≤ (j : ℕ) := hij
  by_cases hk1 : (i : ℕ) ≤ (k : ℕ) <;> by_cases hk2 : (k : ℕ) < (j : ℕ)
  · have hki : ¬ (k : ℕ) < (i : ℕ) := not_lt_of_ge hk1
    simp [hk1, hk2, hki]
  · have hki : ¬ (k : ℕ) < (i : ℕ) := not_lt_of_ge hk1
    simp [hk1, hk2, hki]
  · have hkj : (k : ℕ) < (j : ℕ) := lt_of_lt_of_le (lt_of_not_ge hk1) hij'
    have hki : (k : ℕ) < (i : ℕ) := lt_of_not_ge hk1
    simp [hk1, hkj, hki]
  · have hki : (k : ℕ) < (i : ℕ) := lt_of_not_ge hk1
    have hkj : (k : ℕ) < (j : ℕ) := lt_of_lt_of_le hki hij'
    simp [hk1, hkj, hki]

/-- Each partial sum depends continuously on the segment lengths. -/
theorem continuous_partialSum {n : ℕ} (e : Fin n → ℤˣ) (i : Fin (n + 1)) :
    Continuous fun a : Fin n → ℝ ↦ partialSum e a i := by
  simp only [partialSum_def]
  have hterm : ∀ k : Fin n,
      Continuous fun a : Fin n → ℝ ↦ if (k : ℕ) < i then ((e k : ℤ) : ℝ) * a k else 0 := by
    intro k
    by_cases hk : (k : ℕ) < i
    · simp only [hk, ↓reduceIte]
      exact continuous_const.mul (continuous_apply k)
    · simp only [hk, ↓reduceIte]
      exact continuous_const
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuous_const
  | @insert k s hks ih =>
    simp only [Finset.sum_insert hks]
    exact (hterm k).add ih

/-- The range `g(e, a) = max_k s_k - min_k s_k` of a hinged-ruler folding. -/
def hingeRange {n : ℕ} (e : Fin n → ℤˣ) (a : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (partialSum e a) -
    Finset.univ.inf' Finset.univ_nonempty (partialSum e a)

theorem hingeRange_def {n : ℕ} :
    @hingeRange n = fun (e : Fin n → ℤˣ) (a : Fin n → ℝ) ↦
      Finset.univ.sup' Finset.univ_nonempty (partialSum e a) -
        Finset.univ.inf' Finset.univ_nonempty (partialSum e a) := by
  ext e a
  simp only [hingeRange]

theorem hingeRange_apply {n : ℕ} (e : Fin n → ℤˣ) (a : Fin n → ℝ) :
    hingeRange e a =
      Finset.univ.sup' Finset.univ_nonempty (partialSum e a) -
        Finset.univ.inf' Finset.univ_nonempty (partialSum e a) := by
  simp only [hingeRange]

@[simp]
theorem hingeRange_neg {n : ℕ} (e : Fin n → ℤˣ) (a : Fin n → ℝ) :
    hingeRange (-e) a = hingeRange e a := by
  simp only [hingeRange_apply, partialSum_neg]
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ -partialSum e a i) =
      -Finset.univ.inf' Finset.univ_nonempty (partialSum e a) := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro i _
      exact neg_le_neg (Finset.inf'_le (partialSum e a) (Finset.mem_univ i))
    · rw [neg_le, Finset.le_inf'_iff]
      intro i _
      rw [neg_le]
      exact Finset.le_sup' (fun i ↦ -partialSum e a i) (Finset.mem_univ i)
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ -partialSum e a i) =
      -Finset.univ.sup' Finset.univ_nonempty (partialSum e a) := by
    apply le_antisymm
    · rw [← neg_le_neg_iff, neg_neg, Finset.sup'_le_iff]
      intro i _
      rw [← neg_le_neg_iff, neg_neg]
      exact Finset.inf'_le (fun i ↦ -partialSum e a i) (Finset.mem_univ i)
    · rw [Finset.le_inf'_iff]
      intro i _
      exact neg_le_neg (Finset.le_sup' (partialSum e a) (Finset.mem_univ i))
  rw [hsup, hinf]
  ring

/-- The folding range is always nonnegative. -/
theorem hingeRange_nonneg {n : ℕ} (e : Fin n → ℤˣ) (a : Fin n → ℝ) :
    0 ≤ hingeRange e a := by
  rw [hingeRange_apply, sub_nonneg]
  exact (Finset.inf'_le (partialSum e a) (Finset.mem_univ 0)).trans
    (Finset.le_sup' (partialSum e a) (Finset.mem_univ 0))

/-- Every difference of two partial sums is bounded above by the folding range. -/
theorem partialSum_sub_le_hingeRange {n : ℕ} (e : Fin n → ℤˣ) (a : Fin n → ℝ)
    (i j : Fin (n + 1)) :
    partialSum e a i - partialSum e a j ≤ hingeRange e a := by
  rw [hingeRange_apply]
  exact sub_le_sub (Finset.le_sup' (partialSum e a) (Finset.mem_univ i))
    (Finset.inf'_le (partialSum e a) (Finset.mem_univ j))

/-- The absolute difference between any two partial sums is at most the folding range. -/
theorem abs_partialSum_sub_le_hingeRange {n : ℕ} (e : Fin n → ℤˣ) (a : Fin n → ℝ)
    (i j : Fin (n + 1)) :
    |partialSum e a i - partialSum e a j| ≤ hingeRange e a := by
  rw [abs_le]
  refine ⟨?_, partialSum_sub_le_hingeRange e a i j⟩
  have h := partialSum_sub_le_hingeRange e a j i
  linarith

theorem hingeRange_le_iff {n : ℕ} (e : Fin n → ℤˣ) (a : Fin n → ℝ) {M : ℝ} :
    hingeRange e a ≤ M ↔ ∀ i j : Fin (n + 1), partialSum e a i - partialSum e a j ≤ M := by
  refine ⟨fun h i j ↦ (partialSum_sub_le_hingeRange e a i j).trans h, fun h ↦ ?_⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (partialSum e a)
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (partialSum e a)
  rw [hingeRange_apply, hi, hj]
  exact h i j

/-- If all partial sums lie in `[l, u]`, the folding range is at most `u - l`. -/
theorem hingeRange_le_of_mem_Icc {n : ℕ} (e : Fin n → ℤˣ) (a : Fin n → ℝ) {l u : ℝ}
    (hmem : ∀ i : Fin (n + 1), partialSum e a i ∈ Set.Icc l u) :
    hingeRange e a ≤ u - l := by
  rw [hingeRange_le_iff]
  intro i j
  exact sub_le_sub (hmem i).2 (hmem j).1

/-- Lower bound on `hingeRange` from a single pair of partial sums. -/
theorem le_hingeRange_of_exists {n : ℕ} (e : Fin n → ℤˣ) (a : Fin n → ℝ) {M : ℝ}
    (i j : Fin (n + 1)) (h : M ≤ partialSum e a i - partialSum e a j) :
    M ≤ hingeRange e a :=
  h.trans (partialSum_sub_le_hingeRange e a i j)

/-- For fixed signs `e`, the folding range depends continuously on the segment lengths. -/
theorem continuous_hingeRange {n : ℕ} (e : Fin n → ℤˣ) :
    Continuous fun a : Fin n → ℝ ↦ hingeRange e a := by
  simp only [hingeRange_def]
  refine Continuous.sub ?_ ?_
  · exact Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ continuous_partialSum e i
  · exact Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦ continuous_partialSum e i

/-- The step-cover `f(a) = min_{e ∈ {±1}^n} g(e, a)` of a sequence of segment lengths. -/
noncomputable def stepCover {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun e : Fin n → ℤˣ ↦ hingeRange e a

theorem stepCover_def {n : ℕ} :
    @stepCover n = fun a : Fin n → ℝ ↦
      Finset.univ.inf' Finset.univ_nonempty fun e : Fin n → ℤˣ ↦ hingeRange e a := by
  ext a
  simp only [stepCover]

/-- The step-cover is always nonnegative. -/
theorem stepCover_nonneg {n : ℕ} (a : Fin n → ℝ) : 0 ≤ stepCover a := by
  rw [stepCover, Finset.le_inf'_iff]
  intro e _
  exact hingeRange_nonneg e a

/-- The step-cover is bounded above by the range of any particular sign assignment. -/
theorem stepCover_le_hingeRange {n : ℕ} (e : Fin n → ℤˣ) (a : Fin n → ℝ) :
    stepCover a ≤ hingeRange e a :=
  Finset.inf'_le (fun e ↦ hingeRange e a) (Finset.mem_univ e)

theorem stepCover_le_iff {n : ℕ} (a : Fin n → ℝ) {M : ℝ} :
    stepCover a ≤ M ↔ ∃ e : Fin n → ℤˣ, hingeRange e a ≤ M := by
  simp [stepCover, Finset.inf'_le_iff]

theorem le_stepCover_iff {n : ℕ} (a : Fin n → ℝ) {M : ℝ} :
    M ≤ stepCover a ↔ ∀ e : Fin n → ℤˣ, M ≤ hingeRange e a := by
  simp [stepCover, Finset.le_inf'_iff]

/-- Every segment sequence admits an optimal sign assignment attaining `stepCover a`. -/
theorem exists_hingeRange_eq_stepCover {n : ℕ} (a : Fin n → ℝ) :
    ∃ e : Fin n → ℤˣ, hingeRange e a = stepCover a := by
  obtain ⟨e, _, he⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun e : Fin n → ℤˣ ↦ hingeRange e a)
  exact ⟨e, he.symm⟩

/-- The step-cover `stepCover` is a continuous function on `ℝ^n`. -/
theorem continuous_stepCover {n : ℕ} : Continuous (stepCover : (Fin n → ℝ) → ℝ) := by
  simp only [stepCover_def]
  exact Continuous.finset_inf'_apply Finset.univ_nonempty fun e _ ↦ continuous_hingeRange e

@[simp]
theorem stepCover_zero_dim (a : Fin 0 → ℝ) : stepCover a = 0 := by
  apply le_antisymm
  · rw [stepCover_le_iff]
    refine ⟨fun i ↦ Fin.elim0 i, ?_⟩
    rw [hingeRange_le_iff]
    intro i j
    have hi : i = 0 := Fin.eq_zero i
    have hj : j = 0 := Fin.eq_zero j
    simp [hi, hj]
  · exact stepCover_nonneg a

/-- The worst-case fit `p_n = max_{a ∈ [0, 1]^n} f(a)` for `n` segments in `[0, 1]`. -/
noncomputable def fit (n : ℕ) : ℝ :=
  sSup (stepCover '' unitCube n)

theorem fit_def (n : ℕ) : fit n = sSup (stepCover '' unitCube n) := by
  simp only [fit]

/-- Compactness and continuity ensure the supremum defining `fit n` is attained on `[0, 1]^n`. -/
theorem exists_fit_eq (n : ℕ) :
    ∃ a ∈ unitCube n, IsMaxOn stepCover (unitCube n) a ∧ stepCover a = fit n := by
  have hc : IsCompact (unitCube n) := isCompact_unitCube n
  have hne : (unitCube n).Nonempty := unitCube_nonempty n
  obtain ⟨a, ha, hmax⟩ := hc.exists_isMaxOn hne continuous_stepCover.continuousOn
  refine ⟨a, ha, hmax, ?_⟩
  rw [fit_def]
  apply le_antisymm
  · exact le_csSup ((hc.image continuous_stepCover).bddAbove) ⟨a, ha, rfl⟩
  · exact csSup_le (hne.image stepCover) fun y hy ↦ by
      rcases hy with ⟨b, hb, rfl⟩
      exact hmax hb

/-- For every `a ∈ [0, 1]^n`, the step-cover of `a` is at most `fit n`. -/
theorem stepCover_le_fit {n : ℕ} {a : Fin n → ℝ} (ha : a ∈ unitCube n) :
    stepCover a ≤ fit n := by
  obtain ⟨a₀, _, hmax, heq⟩ := exists_fit_eq n
  rw [← heq]
  exact hmax ha

theorem fit_le_iff {n : ℕ} {M : ℝ} :
    fit n ≤ M ↔ ∀ a ∈ unitCube n, stepCover a ≤ M := by
  refine ⟨fun h a ha ↦ (stepCover_le_fit ha).trans h, fun h ↦ ?_⟩
  obtain ⟨a₀, ha₀, _, heq⟩ := exists_fit_eq n
  rw [← heq]
  exact h a₀ ha₀

theorem le_fit_iff {n : ℕ} {M : ℝ} :
    M ≤ fit n ↔ ∃ a ∈ unitCube n, M ≤ stepCover a := by
  refine ⟨fun h ↦ ?_, fun ⟨a, ha, h⟩ ↦ h.trans (stepCover_le_fit ha)⟩
  obtain ⟨a₀, ha₀, _, heq⟩ := exists_fit_eq n
  exact ⟨a₀, ha₀, heq ▸ h⟩

/-- The worst-case fit `fit n` is nonnegative for every `n : ℕ`. -/
theorem fit_nonneg (n : ℕ) : 0 ≤ fit n :=
  le_fit_iff.mpr
    ⟨fun _ ↦ 0, mem_unitCube_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩, stepCover_nonneg _⟩

@[simp]
theorem fit_zero : fit 0 = 0 := by
  obtain ⟨a, _, _, heq⟩ := exists_fit_eq 0
  rw [← heq, stepCover_zero_dim]

/-- Padding a sequence with a zero-length segment shows `p_n ≤ p_{n + 1}`. -/
theorem fit_mono (n : ℕ) : fit n ≤ fit (n + 1) := by
  obtain ⟨a, ha, _, hfa⟩ := exists_fit_eq n
  let b : Fin (n + 1) → ℝ := Fin.snoc a 0
  have hb : b ∈ unitCube (n + 1) := by
    rw [mem_unitCube_iff]
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [b]
    · simp [b, mem_unitCube_iff.mp ha j]
  have hle : stepCover a ≤ stepCover b := by
    rw [le_stepCover_iff]
    intro e'
    let e : Fin n → ℤˣ := fun k ↦ e' k.castSucc
    refine (stepCover_le_hingeRange e a).trans ?_
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (partialSum e a)
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (partialSum e a)
    rw [hingeRange_apply, hi, hj]
    have hps : ∀ k : Fin (n + 1), partialSum e a k = partialSum e' b k.castSucc := by
      intro k
      simp only [partialSum_apply, Fin.sum_univ_castSucc, Fin.val_castSucc]
      have hlast : ¬ (n : ℕ) < (k : ℕ) := not_lt_of_ge (Nat.le_of_lt_succ k.isLt)
      simp only [Fin.val_last, hlast, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [b, e, Fin.snoc_castSucc]
    rw [hps i, hps j]
    exact partialSum_sub_le_hingeRange e' b i.castSucc j.castSucc
  rw [← hfa]
  exact hle.trans (stepCover_le_fit hb)

/-- The worst-case fit `p_n` is monotonically nondecreasing in `n`. -/
theorem fit_le_mono {m n : ℕ} (hmn : m ≤ n) : fit m ≤ fit n := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hmn
    exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (fit_mono k)

private lemma greedy_signs_aux {n : ℕ} (a : Fin n → ℝ) (ha : a ∈ unitCube n) :
    ∀ k : ℕ, k ≤ n →
      ∃ e : Fin n → ℤˣ, ∀ i : Fin (n + 1), (i : ℕ) ≤ k →
        partialSum e a i ∈ Set.Icc (-1 : ℝ) 1 := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun _ ↦ 1, fun i hi ↦ ?_⟩
    have hi0 : i = 0 := Fin.ext (Nat.le_zero.mp hi)
    subst hi0
    simp
  | succ k ih =>
    intro hk
    obtain ⟨e, he⟩ := ih (Nat.le_of_succ_le hk)
    let kFin : Fin n := ⟨k, hk⟩
    have hprev := he kFin.castSucc (by simp [kFin])
    let s : ℝ := partialSum e a kFin.castSucc
    let sg : ℤˣ := if 0 < s then -1 else 1
    let e' : Fin n → ℤˣ := fun j ↦ if j = kFin then sg else e j
    refine ⟨e', fun i hi ↦ ?_⟩
    have hsame : ∀ j : Fin (n + 1), (j : ℕ) ≤ k → partialSum e' a j = partialSum e a j := by
      intro j hj
      simp only [partialSum_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hr : (r : ℕ) < (j : ℕ)
      · have hrk : r ≠ kFin := by
          intro h
          subst h
          exact not_lt_of_ge hj hr
        simp [hr, e', hrk]
      · simp [hr]
    rcases Nat.eq_or_lt_of_le hi with hEq | hLt
    · have hi' : i = kFin.succ := Fin.ext hEq
      subst hi'
      rw [partialSum_succ, hsame kFin.castSucc (by simp [kFin])]
      have ha_mem := mem_unitCube_iff.mp ha kFin
      have hsg : ((e' kFin : ℤ) : ℝ) = if 0 < s then -1 else 1 := by
        simp only [e', ↓reduceIte, sg]
        split_ifs <;> simp
      rw [hsg]
      change s + (if 0 < s then -1 else 1) * a kFin ∈ Set.Icc (-1 : ℝ) 1
      rcases le_or_gt s 0 with hs | hs
      · have hif : (if 0 < s then (-1 : ℝ) else 1) = 1 :=
          ite_eq_right_iff.mpr (not_lt_of_ge hs · |>.elim)
        rw [hif, one_mul]
        exact ⟨by linarith [hprev.1, ha_mem.1], by linarith [ha_mem.2]⟩
      · have hif : (if 0 < s then (-1 : ℝ) else 1) = -1 :=
          ite_eq_left_iff.mpr (fun h ↦ (h hs).elim)
        rw [hif, neg_one_mul]
        exact ⟨by linarith [ha_mem.2], by linarith [hprev.2, ha_mem.1]⟩
    · rw [hsame i (Nat.lt_succ_iff.mp hLt)]
      exact he i (Nat.lt_succ_iff.mp hLt)

/-- Greedy folding bound: every length sequence in `[0, 1]^n` folds into an interval of length at
most `2`. -/
theorem stepCover_le_two {n : ℕ} {a : Fin n → ℝ} (ha : a ∈ unitCube n) :
    stepCover a ≤ 2 := by
  obtain ⟨e, he⟩ := greedy_signs_aux a ha n le_rfl
  rw [stepCover_le_iff]
  refine ⟨e, ?_⟩
  have hle := hingeRange_le_of_mem_Icc e a (l := -1) (u := 1) fun i ↦
    he i (Nat.le_of_lt_succ i.isLt)
  linarith

/-- The greedy folding algorithm shows `p_n ≤ 2` for every `n`. -/
theorem fit_le_two (n : ℕ) : fit n ≤ 2 :=
  fit_le_iff.mpr fun _ ha ↦ stepCover_le_two ha

private lemma fig_range_lower_aux (e : Fin 7 → ℤˣ) (he6 : e 6 = -1) :
    let a : Fin 7 → ℝ := ![7 / 10, 0, 2 / 10, 1 / 10, 5 / 10, 5 / 10, 8 / 10]
    (9 / 10 : ℝ) ≤ hingeRange e a := by
  intro a
  rcases Int.units_eq_one_or (e 5) with h5 | h5
  · rcases Int.units_eq_one_or (e 4) with h4 | h4
    · refine le_hingeRange_of_exists e a 6 4 ?_
      simp [partialSum_apply, Fin.sum_univ_succ, a, h4, h5]
      norm_num
    · rcases Int.units_eq_one_or (e 0) with h0 | h0 <;>
        rcases Int.units_eq_one_or (e 2) with h2 | h2 <;>
        rcases Int.units_eq_one_or (e 3) with h3 | h3
      · refine le_hingeRange_of_exists e a 4 0 ?_
        simp [partialSum_apply, Fin.sum_univ_succ, a, h0, h2, h3]; norm_num
      · refine le_hingeRange_of_exists e a 3 0 ?_
        simp [partialSum_apply, Fin.sum_univ_succ, a, h0, h2]; norm_num
      · refine le_hingeRange_of_exists e a 1 7 ?_
        simp [partialSum_apply, Fin.sum_univ_succ, a, h0, h2, h3, h4, h5, he6]; norm_num
      · refine le_hingeRange_of_exists e a 1 7 ?_
        simp [partialSum_apply, Fin.sum_univ_succ, a, h0, h2, h3, h4, h5, he6]; norm_num
      · refine le_hingeRange_of_exists e a 0 5 ?_
        simp [partialSum_apply, Fin.sum_univ_succ, a, h0, h2, h3, h4]; norm_num
      · refine le_hingeRange_of_exists e a 0 5 ?_
        simp [partialSum_apply, Fin.sum_univ_succ, a, h0, h2, h3, h4]; norm_num
      · refine le_hingeRange_of_exists e a 0 3 ?_
        simp [partialSum_apply, Fin.sum_univ_succ, a, h0, h2]; norm_num
      · refine le_hingeRange_of_exists e a 0 3 ?_
        simp [partialSum_apply, Fin.sum_univ_succ, a, h0, h2]; norm_num
  · refine le_hingeRange_of_exists e a 5 7 ?_
    simp [partialSum_apply, Fin.sum_univ_succ, a, h5, he6]
    norm_num

/-- Concrete seven-segment example: for `a = (0.7, 0.0, 0.2, 0.1, 0.5, 0.5, 0.8)` and signs
`(-, -, +, +, +, -, +)`, the folding range is `1.1`, while the optimal step-cover equals `0.9`. -/
theorem fig_range_example :
    let a : Fin 7 → ℝ := ![7 / 10, 0, 2 / 10, 1 / 10, 5 / 10, 5 / 10, 8 / 10]
    let e₁ : Fin 7 → ℤˣ := ![-1, -1, 1, 1, 1, -1, 1]
    let e₂ : Fin 7 → ℤˣ := ![1, 1, 1, -1, -1, 1, -1]
    a ∈ unitCube 7 ∧ hingeRange e₁ a = 11 / 10 ∧ hingeRange e₂ a = 9 / 10 ∧
      stepCover a = 9 / 10 := by
  intro a e₁ e₂
  have ha : a ∈ unitCube 7 := by
    rw [mem_unitCube_iff]
    intro i
    fin_cases i <;> norm_num [a]
  have hps1 : partialSum e₁ a =
      ![0, -7 / 10, -7 / 10, -5 / 10, -4 / 10, 1 / 10, -4 / 10, 4 / 10] := by
    ext i
    fin_cases i <;> simp [partialSum_apply, Fin.sum_univ_succ, a, e₁] <;> norm_num
  have hr1 : hingeRange e₁ a = 11 / 10 := by
    rw [hingeRange_apply, hps1]
    set v1 : Fin 8 → ℝ := ![0, -7 / 10, -7 / 10, -5 / 10, -4 / 10, 1 / 10, -4 / 10, 4 / 10]
    have hsup_le : Finset.univ.sup' Finset.univ_nonempty v1 ≤ 4 / 10 := by
      rw [Finset.sup'_le_iff]
      intro i _
      fin_cases i <;> norm_num [v1]
    have hinf_ge : -7 / 10 ≤ Finset.univ.inf' Finset.univ_nonempty v1 := by
      rw [Finset.le_inf'_iff]
      intro i _
      fin_cases i <;> norm_num [v1]
    have hsup_ge : 4 / 10 ≤ Finset.univ.sup' Finset.univ_nonempty v1 :=
      (by norm_num [v1] : (4 / 10 : ℝ) ≤ v1 7).trans
        (Finset.le_sup' v1 (Finset.mem_univ (7 : Fin 8)))
    have hinf_le : Finset.univ.inf' Finset.univ_nonempty v1 ≤ -7 / 10 :=
      (Finset.inf'_le v1 (Finset.mem_univ (1 : Fin 8))).trans (by norm_num [v1])
    linarith
  have hps2 : partialSum e₂ a =
      ![0, 7 / 10, 7 / 10, 9 / 10, 8 / 10, 3 / 10, 8 / 10, 0] := by
    ext i
    fin_cases i <;> simp [partialSum_apply, Fin.sum_univ_succ, a, e₂] <;> norm_num
  have hr2 : hingeRange e₂ a = 9 / 10 := by
    rw [hingeRange_apply, hps2]
    set v2 : Fin 8 → ℝ := ![0, 7 / 10, 7 / 10, 9 / 10, 8 / 10, 3 / 10, 8 / 10, 0]
    have hsup_le : Finset.univ.sup' Finset.univ_nonempty v2 ≤ 9 / 10 := by
      rw [Finset.sup'_le_iff]
      intro i _
      fin_cases i <;> norm_num [v2]
    have hinf_ge : 0 ≤ Finset.univ.inf' Finset.univ_nonempty v2 := by
      rw [Finset.le_inf'_iff]
      intro i _
      fin_cases i <;> norm_num [v2]
    have hsup_ge : 9 / 10 ≤ Finset.univ.sup' Finset.univ_nonempty v2 :=
      (by norm_num [v2] : (9 / 10 : ℝ) ≤ v2 3).trans
        (Finset.le_sup' v2 (Finset.mem_univ (3 : Fin 8)))
    have hinf_le : Finset.univ.inf' Finset.univ_nonempty v2 ≤ 0 :=
      (Finset.inf'_le v2 (Finset.mem_univ (0 : Fin 8))).trans (by norm_num [v2])
    linarith
  have hsc_ge : 9 / 10 ≤ stepCover a := by
    rw [le_stepCover_iff]
    intro e
    rcases Int.units_eq_one_or (e 6) with he6 | he6
    · rw [← hingeRange_neg e a]
      exact fig_range_lower_aux (-e) (by simp [he6])
    · exact fig_range_lower_aux e he6
  exact ⟨ha, hr1, hr2, le_antisymm (hr2 ▸ stepCover_le_hingeRange e₂ a) hsc_ge⟩

end Papers.arxiv_2301_08465
