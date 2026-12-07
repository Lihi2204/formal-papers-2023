module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prakash Gawas, Antoine Legrain,
   Louis-Martin Rousseau, "Notification Timing for On-Demand Personnel Scheduling",
   arXiv:2312.06139, https://arxiv.org/abs/2312.06139. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06139.NoBumpMakespan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Polynomial-Time Reduction from Subset-Sum to Offline Notification Timing

This module formalizes the polynomial-time reduction from Subset-Sum to the offline Notification
Timing Problem (NTP), block notification schedules, structural bump-exclusion properties, and the
exact equivalence between Subset-Sum feasibility and achieving `W` potential bumps from Gawas,
Legrain, and Rousseau, *Notification Timing for On-Demand Personnel Scheduling*
(arXiv:2312.06139), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_06139.SubsetSumInstance`, `SubsetSumInstance.totalSum`,
  `SubsetSumInstance.HasSolution`, `SubsetSumInstance.prefixSum`,
  `SubsetSumInstance.numEmployees`: positive-integer Subset-Sum instances and prefix sums.
* `Papers.arxiv_2312_06139.critIdx`, `critSet`, `critOrLastIdx`, `stableBlock`, `stableSet`,
  `lastEmp`, `lastSet`: employee index partition into critical, stable, and final employees.
* `Papers.arxiv_2312_06139.reducedDelayList`, `reducedNTP`, `minNBSMakespan_reducedNTP`:
  reduced offline NTP instance, closed-form no-bump makespan `2 * S.totalSum`, and positive-delay
  shift compatibility via `NTPInstance.shiftDelay`.
* `Papers.arxiv_2312_06139.blockSchedule`, `respectsSeniority_blockSchedule`,
  `totalPotentialBumps_blockSchedule`, `makespan_blockSchedule`: block notification schedules
  associated with subsets `A' ⊆ Fin S.N` and their potential-bump and makespan formulas.
* `Papers.arxiv_2312_06139.makespan_reducedNTP_eq_last`,
  `crit_notMem_potentialBumpSet_crit`, `stable_potentialBumpSet_eq_empty`,
  `notMem_potentialBumpSet_crit_of_ge_next`, `mem_potentialBumpSet_crit_imp_mem_stableBlock`,
  `totalPotentialBumps_reducedNTP_eq_sum_crit`: structural bump-set restrictions on `reducedNTP`.
* `Papers.arxiv_2312_06139.potentialBumpsBy_crit_eq_or_zero_of_isOptimal`,
  `isFeasibleSchedule_blockSchedule_univ`, `exists_blockSchedule_isOptimalPotentialSchedule`,
  `target_le_totalPotentialBumps_of_isOptimal`,
  `minPotentialBumps_reducedNTP_eq_iff_hasSolution`,
  `exists_isOptimalPotentialSchedule_bumps_eq_iff_hasSolution`,
  `exists_isFeasibleSchedule_bumps_le_iff_hasSolution`: all-or-nothing optimality on stable blocks,
  optimality of block schedules, and exact reduction equivalence with
  `SubsetSumInstance.HasSolution`.
* `Papers.arxiv_2312_06139.example2SubsetSum`: benchmark Subset-Sum instance (`N = 3`,
  `a = ![1, 4, 7]`, `W = 5`) and verification of its 16-employee reduced NTP schedule.

## Source correspondence

* Decision problems, employee-set partition, and reduced response delays: `pdes.tex`, Section 2.6,
  Table 2.
* Illustrative reduction example and Gantt schedules: `pdes.tex`, Section 2.6, Figure 2.
* Block schedule definition and reduction intuition: `pdes.tex`, Sections 2.6–2.7.
* Properties of block schedules, structural bump propositions, lemmas, corollaries, and main
  reduction theorem: `pdes.tex`, Section 2.8 (Propositions 2.2–2.6, Corollaries 2.2–2.4,
  Lemmas 2.1–2.3, Theorem 2.2) and
  `appendix.tex`, Proofs of Propositions 2–6, Corollaries 1–3, Lemmas 1–3, and Theorem 2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_06139

/-! ### 1. Subset-Sum Instances and Employee Partition -/

/-- An instance of the positive-integer Subset-Sum problem consisting of `N` items with positive
integer sizes `a : Fin N → ℕ` and positive target sum `W : ℕ`. -/
@[ext]
structure SubsetSumInstance where
  /-- Number of items in the ground set `Fin N`. -/
  N : ℕ
  /-- Positive integer size `a j` of each item `j : Fin N`. -/
  a : Fin N → ℕ
  /-- Target subset sum `W`. -/
  W : ℕ
  /-- Every item has strictly positive size. -/
  a_pos : ∀ j : Fin N, 0 < a j
  /-- The target sum is strictly positive. -/
  W_pos : 0 < W

/-- Sum of all item sizes in a Subset-Sum instance. -/
def SubsetSumInstance.totalSum (S : SubsetSumInstance) : ℕ :=
  ∑ j : Fin S.N, S.a j

/-- Definitional expansion of `SubsetSumInstance.totalSum`. -/
theorem SubsetSumInstance.totalSum_def (S : SubsetSumInstance) :
    S.totalSum = ∑ j : Fin S.N, S.a j := by rfl

/-- A Subset-Sum instance admits a solution if some subset of items sums to `S.W`. -/
def SubsetSumInstance.HasSolution (S : SubsetSumInstance) : Prop :=
  ∃ A' : Finset (Fin S.N), ∑ j ∈ A', S.a j = S.W

/-- Definitional expansion of `SubsetSumInstance.HasSolution`. -/
theorem SubsetSumInstance.hasSolution_def (S : SubsetSumInstance) :
    S.HasSolution ↔ ∃ A' : Finset (Fin S.N), ∑ j ∈ A', S.a j = S.W := by rfl

/-- Existential characterization of `SubsetSumInstance.HasSolution`. -/
@[simp, grind =] theorem SubsetSumInstance.hasSolution_iff (S : SubsetSumInstance) :
    S.HasSolution ↔ ∃ A' : Finset (Fin S.N), ∑ j ∈ A', S.a j = S.W := by rfl

/-- Prefix sum of item sizes `S.a j` over indices `j : Fin S.N` with `j.val < k`. -/
def SubsetSumInstance.prefixSum (S : SubsetSumInstance) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin S.N ↦ j.val < k), S.a j

/-- Definitional expansion of `SubsetSumInstance.prefixSum`. -/
theorem SubsetSumInstance.prefixSum_def (S : SubsetSumInstance) (k : ℕ) :
    S.prefixSum k = ∑ j ∈ Finset.univ.filter (fun j : Fin S.N ↦ j.val < k), S.a j := by rfl

/-- The empty prefix sum at index `0` equals `0`. -/
@[simp, grind =] theorem SubsetSumInstance.prefixSum_zero (S : SubsetSumInstance) :
    S.prefixSum 0 = 0 := by
  simp [SubsetSumInstance.prefixSum]

/-- Stepping `prefixSum` from `k` to `k + 1` for `k < S.N` adds `S.a ⟨k, hk⟩`. -/
theorem SubsetSumInstance.prefixSum_succ (S : SubsetSumInstance) {k : ℕ} (hk : k < S.N) :
    S.prefixSum (k + 1) = S.prefixSum k + S.a ⟨k, hk⟩ := by
  have hfilt : (Finset.univ.filter fun j : Fin S.N ↦ j.val < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter fun j : Fin S.N ↦ j.val < k) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotMem : (⟨k, hk⟩ : Fin S.N) ∉ Finset.univ.filter (fun j : Fin S.N ↦ j.val < k) := by simp
  rw [SubsetSumInstance.prefixSum, SubsetSumInstance.prefixSum, hfilt,
    Finset.sum_insert hnotMem, add_comm]

/-- Stepping `prefixSum` across `k : Fin S.N` adds `S.a k`. -/
theorem SubsetSumInstance.prefixSum_succ_fin (S : SubsetSumInstance) (k : Fin S.N) :
    S.prefixSum (k.val + 1) = S.prefixSum k.val + S.a k := by
  simp [S.prefixSum_succ k.isLt]

/-- For `k ≥ S.N`, `prefixSum k` equals `S.totalSum`. -/
theorem SubsetSumInstance.prefixSum_eq_totalSum_of_le (S : SubsetSumInstance) {k : ℕ}
    (hk : S.N ≤ k) : S.prefixSum k = S.totalSum := by
  rw [SubsetSumInstance.prefixSum, SubsetSumInstance.totalSum]
  congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact lt_of_lt_of_le j.isLt hk

/-- At `k = S.N`, `prefixSum S.N` equals `S.totalSum`. -/
@[simp, grind =] theorem SubsetSumInstance.prefixSum_N (S : SubsetSumInstance) :
    S.prefixSum S.N = S.totalSum :=
  S.prefixSum_eq_totalSum_of_le le_rfl

/-- `S.prefixSum` is monotone in its cutoff argument. -/
theorem SubsetSumInstance.monotone_prefixSum (S : SubsetSumInstance) :
    Monotone S.prefixSum := fun _ _ hk ↦
  Finset.sum_le_sum_of_subset fun _ hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact lt_of_lt_of_le hj hk

/-- Every prefix sum is bounded above by `S.totalSum`. -/
theorem SubsetSumInstance.prefixSum_le_totalSum (S : SubsetSumInstance) (k : ℕ) :
    S.prefixSum k ≤ S.totalSum := by
  rw [S.prefixSum_def, S.totalSum_def]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- Total number of employees `M = N + ∑ a_j + 1` in the reduced NTP instance. -/
def SubsetSumInstance.numEmployees (S : SubsetSumInstance) : ℕ := S.N + S.totalSum + 1

/-- Definitional expansion of `SubsetSumInstance.numEmployees`. -/
@[simp, grind =] theorem SubsetSumInstance.numEmployees_def (S : SubsetSumInstance) :
    S.numEmployees = S.N + S.totalSum + 1 := by rfl

/-- The reduced NTP instance always has at least one employee. -/
theorem SubsetSumInstance.numEmployees_pos (S : SubsetSumInstance) : 0 < S.numEmployees := by
  simp [SubsetSumInstance.numEmployees]

/-- Seniority index `i_k = k + prefixSum k` of the `k`-th critical employee. -/
def critIdx (S : SubsetSumInstance) (k : Fin S.N) : Fin S.numEmployees :=
  ⟨k.val + S.prefixSum k.val, by
    have := S.prefixSum_le_totalSum k.val; have := k.isLt
    simp only [SubsetSumInstance.numEmployees]; omega⟩

/-- Underlying natural-number value of `critIdx S k`. -/
@[simp, grind =] theorem val_critIdx (S : SubsetSumInstance) (k : Fin S.N) :
    (critIdx S k).val = k.val + S.prefixSum k.val := by rfl

/-- The first critical employee (when `0 < S.N`) has seniority index `0`. -/
@[simp] theorem critIdx_zero (S : SubsetSumInstance) (hN : 0 < S.N) :
    critIdx S ⟨0, hN⟩ = ⟨0, S.numEmployees_pos⟩ := by
  ext; simp [critIdx, S.prefixSum_zero]

/-- Step identity between consecutive critical indices: `i_{k+1} = i_k + a_k + 1`. -/
theorem val_critIdx_succ (S : SubsetSumInstance) {k : ℕ} (hk : k + 1 < S.N) :
    (critIdx S ⟨k + 1, hk⟩).val =
      (critIdx S ⟨k, Nat.lt_of_succ_lt hk⟩).val + S.a ⟨k, Nat.lt_of_succ_lt hk⟩ + 1 := by
  simp only [val_critIdx, S.prefixSum_succ (Nat.lt_of_succ_lt hk)]; omega

/-- `critIdx S` is strictly increasing in `k`. -/
theorem strictMono_critIdx (S : SubsetSumInstance) : StrictMono (critIdx S) := fun k l hkl ↦ by
  rw [Fin.lt_def, val_critIdx, val_critIdx]
  have := S.monotone_prefixSum (le_of_lt (Fin.lt_def.mp hkl))
  have := Fin.lt_def.mp hkl; omega

/-- Set of all critical employees in the reduced NTP instance. -/
def critSet (S : SubsetSumInstance) : Finset (Fin S.numEmployees) := Finset.univ.image (critIdx S)

/-- Membership in `critSet S`. -/
@[simp, grind =] theorem mem_critSet (S : SubsetSumInstance) (i : Fin S.numEmployees) :
    i ∈ critSet S ↔ ∃ k : Fin S.N, critIdx S k = i := by simp [critSet]

/-- `critSet S` contains exactly `S.N` employees. -/
@[simp] theorem card_critSet (S : SubsetSumInstance) : (critSet S).card = S.N := by
  rw [critSet, Finset.card_image_of_injective _ (strictMono_critIdx S).injective,
    Finset.card_univ, Fintype.card_fin]

/-- Final employee of seniority index `N + totalSum = numEmployees - 1`. -/
def lastEmp (S : SubsetSumInstance) : Fin S.numEmployees :=
  ⟨S.N + S.totalSum, by simp [SubsetSumInstance.numEmployees]⟩

/-- Underlying natural-number value of `lastEmp S`. -/
@[simp, grind =] theorem val_lastEmp (S : SubsetSumInstance) :
    (lastEmp S).val = S.N + S.totalSum := by rfl

/-- Singleton set containing `lastEmp S`. -/
def lastSet (S : SubsetSumInstance) : Finset (Fin S.numEmployees) := {lastEmp S}

/-- Membership in `lastSet S`. -/
@[simp, grind =] theorem mem_lastSet (S : SubsetSumInstance) (i : Fin S.numEmployees) :
    i ∈ lastSet S ↔ i = lastEmp S := by simp [lastSet]

/-- `lastSet S` has cardinality `1`. -/
@[simp] theorem card_lastSet (S : SubsetSumInstance) : (lastSet S).card = 1 := by simp [lastSet]

/-- Extended boundary index mapping `k : Fin (S.N + 1)` to `k + prefixSum k`, coinciding with
`critIdx S` for `k < S.N` and `lastEmp S` at `k = S.N`. -/
def critOrLastIdx (S : SubsetSumInstance) (k : Fin (S.N + 1)) : Fin S.numEmployees :=
  ⟨k.val + S.prefixSum k.val, by
    have := S.prefixSum_le_totalSum k.val; have := k.isLt
    simp only [SubsetSumInstance.numEmployees]; omega⟩

/-- Underlying natural-number value of `critOrLastIdx S k`. -/
@[simp, grind =] theorem val_critOrLastIdx (S : SubsetSumInstance) (k : Fin (S.N + 1)) :
    (critOrLastIdx S k).val = k.val + S.prefixSum k.val := by rfl

/-- `critOrLastIdx` agrees with `critIdx` on `Fin.castSucc k`. -/
@[simp] theorem critOrLastIdx_castSucc (S : SubsetSumInstance) (k : Fin S.N) :
    critOrLastIdx S k.castSucc = critIdx S k := by
  ext; rw [val_critOrLastIdx S k.castSucc, val_critIdx S k]; rfl

/-- At `Fin.last S.N`, `critOrLastIdx` equals `lastEmp S`. -/
@[simp] theorem critOrLastIdx_last (S : SubsetSumInstance) :
    critOrLastIdx S (Fin.last S.N) = lastEmp S := by
  ext; rw [val_critOrLastIdx S (Fin.last S.N), val_lastEmp S]; simp

/-- Step formula `val (critOrLastIdx S ⟨k + 1, _⟩) = val (critIdx S k) + S.a k + 1`. -/
theorem val_critOrLastIdx_succ (S : SubsetSumInstance) (k : Fin S.N) :
    (critOrLastIdx S ⟨k.val + 1, Nat.add_lt_add_right k.isLt 1⟩).val =
      (critIdx S k).val + S.a k + 1 := by
  simp only [val_critOrLastIdx, val_critIdx, S.prefixSum_succ_fin]; omega

/-- `critOrLastIdx S` is strictly increasing. -/
theorem strictMono_critOrLastIdx (S : SubsetSumInstance) : StrictMono (critOrLastIdx S) :=
  fun k l hkl ↦ by
    rw [Fin.lt_def, val_critOrLastIdx, val_critOrLastIdx]
    have := S.monotone_prefixSum (le_of_lt (Fin.lt_def.mp hkl))
    have := Fin.lt_def.mp hkl; omega

/-- The `k`-th block of stable employees `{i | critIdx S k < i ≤ critIdx S k + S.a k}`. -/
def stableBlock (S : SubsetSumInstance) (k : Fin S.N) : Finset (Fin S.numEmployees) :=
  Finset.univ.filter fun i : Fin S.numEmployees ↦
    (critIdx S k).val < i.val ∧ i.val ≤ (critIdx S k).val + S.a k

/-- Membership characterization for `stableBlock S k`. -/
@[simp, grind =] theorem mem_stableBlock (S : SubsetSumInstance) (k : Fin S.N)
    (i : Fin S.numEmployees) :
    i ∈ stableBlock S k ↔ (critIdx S k).val < i.val ∧ i.val ≤ (critIdx S k).val + S.a k := by
  simp [stableBlock]

/-- Equivalent strict upper-bound characterization of `stableBlock S k` via `critOrLastIdx`. -/
theorem mem_stableBlock_iff_lt_critOrLastIdx (S : SubsetSumInstance) (k : Fin S.N)
    (i : Fin S.numEmployees) :
    i ∈ stableBlock S k ↔
      critIdx S k < i ∧ i < critOrLastIdx S ⟨k.val + 1, Nat.add_lt_add_right k.isLt 1⟩ := by
  rw [mem_stableBlock, Fin.lt_def, Fin.lt_def, val_critOrLastIdx_succ]
  omega

/-- The `k`-th stable block has cardinality `S.a k`. -/
@[simp] theorem card_stableBlock (S : SubsetSumInstance) (k : Fin S.N) :
    (stableBlock S k).card = S.a k := by
  have hbound : (critIdx S k).val + S.a k < S.numEmployees := by
    have := (critOrLastIdx S ⟨k.val + 1, Nat.add_lt_add_right k.isLt 1⟩).isLt
    rw [val_critOrLastIdx_succ] at this
    omega
  refine (Finset.card_bij (fun (i : Fin S.numEmployees) _ ↦ i.val - ((critIdx S k).val + 1))
    (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_) (fun m hm ↦ ?_)).trans (Finset.card_range (S.a k))
  · obtain ⟨h1, h2⟩ := (mem_stableBlock S k i).mp hi
    rw [Finset.mem_range]; omega
  · obtain ⟨h1, _⟩ := (mem_stableBlock S k i₁).mp hi₁
    obtain ⟨h2, _⟩ := (mem_stableBlock S k i₂).mp hi₂
    ext; omega
  · rw [Finset.mem_range] at hm
    refine ⟨⟨(critIdx S k).val + 1 + m, by omega⟩, ?_, by simp only; omega⟩
    rw [mem_stableBlock]; simp only; omega

/-- Distinct stable blocks are pairwise disjoint. -/
theorem pairwiseDisjoint_stableBlock (S : SubsetSumInstance) :
    (↑(Finset.univ : Finset (Fin S.N)) : Set (Fin S.N)).PairwiseDisjoint (stableBlock S) := by
  intro k _ l _ hne
  change Disjoint (stableBlock S k) (stableBlock S l)
  rw [Finset.disjoint_left]
  intro i hik hil
  rw [mem_stableBlock_iff_lt_critOrLastIdx] at hik hil
  rcases lt_trichotomy k l with hkl | rfl | hlk
  · have hle : critOrLastIdx S ⟨k.val + 1, Nat.add_lt_add_right k.isLt 1⟩ ≤ critIdx S l := by
      rw [← critOrLastIdx_castSucc]
      exact (strictMono_critOrLastIdx S).monotone (Fin.le_def.mpr hkl)
    exact not_lt_of_ge (hle.trans (le_of_lt hil.1)) hik.2
  · exact hne rfl
  · have hle : critOrLastIdx S ⟨l.val + 1, Nat.add_lt_add_right l.isLt 1⟩ ≤ critIdx S k := by
      rw [← critOrLastIdx_castSucc]
      exact (strictMono_critOrLastIdx S).monotone (Fin.le_def.mpr hlk)
    exact not_lt_of_ge (hle.trans (le_of_lt hik.1)) hil.2

/-- Set of all stable employees across all `N` blocks. -/
def stableSet (S : SubsetSumInstance) : Finset (Fin S.numEmployees) :=
  Finset.univ.biUnion (stableBlock S)

/-- Membership in `stableSet S`. -/
@[simp, grind =] theorem mem_stableSet (S : SubsetSumInstance) (i : Fin S.numEmployees) :
    i ∈ stableSet S ↔ ∃ k : Fin S.N, i ∈ stableBlock S k := by
  simp [stableSet]

/-- `stableSet S` has cardinality `S.totalSum`. -/
@[simp] theorem card_stableSet (S : SubsetSumInstance) :
    (stableSet S).card = S.totalSum := by
  rw [stableSet, Finset.card_biUnion (pairwiseDisjoint_stableBlock S)]
  simp [SubsetSumInstance.totalSum]

/-- `critSet S` and `stableSet S` are disjoint. -/
theorem disjoint_critSet_stableSet (S : SubsetSumInstance) :
    Disjoint (critSet S) (stableSet S) := by
  rw [Finset.disjoint_left]
  intro i hc hs
  rcases (mem_critSet S i).mp hc with ⟨l, rfl⟩
  rcases (mem_stableSet S _).mp hs with ⟨k, hk⟩
  rw [mem_stableBlock_iff_lt_critOrLastIdx] at hk
  rcases le_or_gt l k with hlk | hkl
  · exact not_lt_of_ge ((strictMono_critIdx S).monotone hlk) hk.1
  · have hle : critOrLastIdx S ⟨k.val + 1, Nat.add_lt_add_right k.isLt 1⟩ ≤ critIdx S l := by
      rw [← critOrLastIdx_castSucc]
      exact (strictMono_critOrLastIdx S).monotone (Fin.le_def.mpr hkl)
    exact not_lt_of_ge hle hk.2

/-- `critSet S` and `lastSet S` are disjoint. -/
theorem disjoint_critSet_lastSet (S : SubsetSumInstance) :
    Disjoint (critSet S) (lastSet S) := by
  rw [Finset.disjoint_left]
  intro i hc hl
  rcases (mem_critSet S i).mp hc with ⟨k, rfl⟩
  rw [mem_lastSet, ← critOrLastIdx_last, ← critOrLastIdx_castSucc] at hl
  have hlt : k.castSucc < Fin.last S.N := Fin.castSucc_lt_last k
  exact (strictMono_critOrLastIdx S hlt).ne hl

/-- `stableSet S` and `lastSet S` are disjoint. -/
theorem disjoint_stableSet_lastSet (S : SubsetSumInstance) :
    Disjoint (stableSet S) (lastSet S) := by
  rw [Finset.disjoint_left]
  intro i hs hl
  rcases (mem_stableSet S i).mp hs with ⟨k, hk⟩
  rw [mem_lastSet] at hl
  subst hl
  rw [mem_stableBlock_iff_lt_critOrLastIdx] at hk
  have hle : critOrLastIdx S ⟨k.val + 1, Nat.add_lt_add_right k.isLt 1⟩ ≤ lastEmp S := by
    rw [← critOrLastIdx_last]
    exact (strictMono_critOrLastIdx S).monotone (Fin.le_def.mpr k.isLt)
  exact not_lt_of_ge hle hk.2

/-- Every employee belongs to `critSet S`, `stableSet S`, or `lastSet S`. -/
theorem critSet_union_stableSet_union_lastSet (S : SubsetSumInstance) :
    critSet S ∪ stableSet S ∪ lastSet S = Finset.univ := by
  apply Finset.eq_univ_of_card
  have hd1 : Disjoint (critSet S ∪ stableSet S) (lastSet S) :=
    Finset.disjoint_union_left.mpr ⟨disjoint_critSet_lastSet S, disjoint_stableSet_lastSet S⟩
  rw [Finset.card_union_of_disjoint hd1,
    Finset.card_union_of_disjoint (disjoint_critSet_stableSet S),
    card_critSet, card_stableSet, card_lastSet, Fintype.card_fin, S.numEmployees_def]

/-! ### 2. Reduced Offline NTP Instance and Minimum No-Bump Makespan -/

/-- Block-structured list of response delays for the reduced NTP instance: for each item `k`,
the critical delay `S.prefixSum (k.val + 1)` followed by `S.a k` copies of `S.prefixSum k.val`,
ending with `S.totalSum` for the final employee. -/
def reducedDelayList (S : SubsetSumInstance) : List ℕ :=
  (List.finRange S.N).flatMap
    (fun k ↦ S.prefixSum (k.val + 1) :: List.replicate (S.a k) (S.prefixSum k.val)) ++
    [S.totalSum]

/-- Response delay of employee `i` in the reduced offline NTP instance of `S`. -/
def reducedDelay (S : SubsetSumInstance) (i : Fin S.numEmployees) : ℕ :=
  ∑ j ∈ Finset.univ.filter
    (fun j : Fin S.N ↦ i = critIdx S j ∨ (critIdx S j).val + S.a j < i.val), S.a j

/-- Reduced offline NTP instance associated with a Subset-Sum instance `S`, having
`M = S.numEmployees`, horizon `H = 2 * S.totalSum - S.W`, and response delays `S.prefixSum (k + 1)`
at `critIdx S k`, `S.prefixSum k` on `stableBlock S k`, and `S.totalSum` at `lastEmp S`. -/
@[expose, reducible] def reducedNTP (S : SubsetSumInstance) : NTPInstance where
  M := S.numEmployees
  H := 2 * S.totalSum - S.W
  r := reducedDelay S

/-- Number of employees in `reducedNTP S`. -/
theorem reducedNTP_M (S : SubsetSumInstance) :
    (reducedNTP S).M = S.numEmployees := by rfl

/-- Planning horizon of `reducedNTP S`. -/
@[simp, grind =] theorem reducedNTP_H (S : SubsetSumInstance) :
    (reducedNTP S).H = 2 * S.totalSum - S.W := by rfl

private theorem critIdx_add_a_lt_critIdx_of_lt (S : SubsetSumInstance) {j k : Fin S.N}
    (hjk : j < k) : (critIdx S j).val + S.a j < (critIdx S k).val := by
  have hle : critOrLastIdx S ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩ ≤ critIdx S k := by
    rw [← critOrLastIdx_castSucc]
    exact (strictMono_critOrLastIdx S).monotone (Fin.le_def.mpr hjk)
  rw [Fin.le_def, val_critOrLastIdx_succ] at hle
  omega

/-- Response delay of critical employee `critIdx S k` in `reducedNTP S`. -/
@[simp, grind =] theorem reducedNTP_r_critIdx (S : SubsetSumInstance) (k : Fin S.N) :
    (reducedNTP S).r (critIdx S k) = S.prefixSum (k.val + 1) := by
  change reducedDelay S (critIdx S k) = _
  unfold reducedDelay
  rw [S.prefixSum_def]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, (strictMono_critIdx S).injective.eq_iff]
  constructor
  · rintro (rfl | hlt)
    · omega
    · by_contra! hge
      have hkj : k ≤ j := Fin.le_def.mpr (by omega)
      have hle := (strictMono_critIdx S).monotone hkj
      rw [Fin.le_def] at hle
      omega
  · intro hlt
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hjk | heq
    · exact Or.inr (critIdx_add_a_lt_critIdx_of_lt S (Fin.lt_def.mpr hjk))
    · exact Or.inl (Fin.ext heq.symm)

/-- Response delay of any employee `i ∈ stableBlock S k` in `reducedNTP S`. -/
theorem reducedNTP_r_stableBlock (S : SubsetSumInstance) {k : Fin S.N}
    {i : Fin S.numEmployees} (hi : i ∈ stableBlock S k) :
    (reducedNTP S).r i = S.prefixSum k.val := by
  obtain ⟨hi1, hi2⟩ := (mem_stableBlock S k i).mp hi
  change reducedDelay S i = _
  unfold reducedDelay
  rw [S.prefixSum_def]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | hlt)
    · exact absurd ((mem_stableSet S _).mpr ⟨k, hi⟩)
        (Finset.disjoint_left.mp (disjoint_critSet_stableSet S) ((mem_critSet S _).mpr ⟨j, rfl⟩))
    · by_contra! hge
      rcases eq_or_lt_of_le (Fin.le_def.mpr hge) with rfl | hkj
      · omega
      · have := critIdx_add_a_lt_critIdx_of_lt S hkj
        omega
  · intro hlt
    exact Or.inr ((critIdx_add_a_lt_critIdx_of_lt S (Fin.lt_def.mpr hlt)).trans hi1)

/-- Response delay of `lastEmp S` in `reducedNTP S`. -/
@[simp, grind =] theorem reducedNTP_r_lastEmp (S : SubsetSumInstance) :
    (reducedNTP S).r (lastEmp S) = S.totalSum := by
  change reducedDelay S (lastEmp S) = _
  unfold reducedDelay
  rw [S.totalSum_def]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  right
  have hle : critOrLastIdx S ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩ ≤ lastEmp S := by
    rw [← critOrLastIdx_last]
    exact (strictMono_critOrLastIdx S).monotone (Fin.le_def.mpr j.isLt)
  rw [Fin.le_def, val_critOrLastIdx_succ] at hle
  omega

/-- Every employee's response delay in `reducedNTP S` is at most `S.totalSum`. -/
theorem reducedNTP_r_le_totalSum (S : SubsetSumInstance) (i : Fin (reducedNTP S).M) :
    (reducedNTP S).r i ≤ S.totalSum := by
  change reducedDelay S i ≤ _
  unfold reducedDelay
  rw [S.totalSum_def]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

private def takeDelayList (S : SubsetSumInstance) (m : ℕ) : List ℕ :=
  ((List.finRange S.N).take m).flatMap
    (fun k ↦ S.prefixSum (k.val + 1) :: List.replicate (S.a k) (S.prefixSum k.val))

private theorem takeDelayList_succ (S : SubsetSumInstance) {m : ℕ} (hm : m < S.N) :
    takeDelayList S (m + 1) = takeDelayList S m ++
      (S.prefixSum (m + 1) :: List.replicate (S.a ⟨m, hm⟩) (S.prefixSum m)) := by
  have hfin_len : m < (List.finRange S.N).length := by simpa using hm
  have htake : (List.finRange S.N).take (m + 1) = (List.finRange S.N).take m ++ [⟨m, hm⟩] := by
    rw [List.take_succ_eq_append_getElem hfin_len, List.getElem_finRange]
    rfl
  simp only [takeDelayList, htake, List.flatMap_append, List.flatMap_singleton]

private theorem length_takeDelayList (S : SubsetSumInstance) :
    ∀ (m : ℕ), m ≤ S.N → (takeDelayList S m).length = m + S.prefixSum m
  | 0, _ => by simp [takeDelayList]
  | m + 1, hm => by
    have hm_lt : m < S.N := Nat.lt_of_succ_le hm
    rw [takeDelayList_succ S hm_lt, List.length_append, length_takeDelayList S m (le_of_lt hm_lt),
      List.length_cons, List.length_replicate, S.prefixSum_succ hm_lt]
    omega

private theorem getElem_takeDelayList (S : SubsetSumInstance) :
    ∀ (m : ℕ) (hm : m ≤ S.N) (idx : ℕ) (hidx : idx < (takeDelayList S m).length),
      (takeDelayList S m)[idx] = (reducedNTP S).r ⟨idx, by
        have hlen := length_takeDelayList S m hm
        have htot := S.prefixSum_le_totalSum m
        simp only [SubsetSumInstance.numEmployees]
        omega⟩
  | 0, _, _, hidx => absurd hidx (by simp [takeDelayList])
  | m + 1, hm, idx, hidx => by
    have hm_lt : m < S.N := Nat.lt_of_succ_le hm
    have hlen_m := length_takeDelayList S m (le_of_lt hm_lt)
    have hlen_m1 := length_takeDelayList S (m + 1) hm
    have hidx_emp : idx < S.numEmployees := by
      have htot := S.prefixSum_le_totalSum (m + 1)
      simp only [SubsetSumInstance.numEmployees]
      omega
    simp only [takeDelayList_succ S hm_lt]
    by_cases hlt : idx < (takeDelayList S m).length
    · rw [List.getElem_append_left hlt]
      exact getElem_takeDelayList S m (le_of_lt hm_lt) idx hlt
    · rw [List.getElem_append_right (Nat.not_lt.mp hlt)]
      rcases Nat.eq_zero_or_pos (idx - (takeDelayList S m).length) with h0 | hpos
      · have heq : idx = m + S.prefixSum m := by omega
        subst heq
        simp only [h0, List.getElem_cons_zero]
        have hcrit : (⟨m + S.prefixSum m, hidx_emp⟩ : Fin S.numEmployees) =
            critIdx S ⟨m, hm_lt⟩ := by
          ext; simp
        rw [hcrit]
        exact (reducedNTP_r_critIdx S ⟨m, hm_lt⟩).symm
      · obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
        simp only [ht, List.getElem_cons_succ, List.getElem_replicate]
        have hmem : (⟨idx, hidx_emp⟩ : Fin S.numEmployees) ∈ stableBlock S ⟨m, hm_lt⟩ := by
          rw [mem_stableBlock, val_critIdx]
          simp only [S.prefixSum_succ hm_lt] at hlen_m1
          dsimp only
          omega
        exact (reducedNTP_r_stableBlock S hmem).symm

/-- `List.ofFn (reducedNTP S).r` coincides with `reducedDelayList S`. -/
theorem ofFn_reducedNTP_r (S : SubsetSumInstance) :
    List.ofFn (reducedNTP S).r = reducedDelayList S := by
  have htake : takeDelayList S S.N =
      (List.finRange S.N).flatMap
        (fun k ↦ S.prefixSum (k.val + 1) :: List.replicate (S.a k) (S.prefixSum k.val)) := by
    simp [takeDelayList, List.take_of_length_le]
  have hlen := length_takeDelayList S S.N le_rfl
  rw [S.prefixSum_N] at hlen
  have hlen_full : (reducedDelayList S).length = S.numEmployees := by
    rw [reducedDelayList, ← htake, List.length_append, hlen, List.length_singleton,
      S.numEmployees_def]
  refine List.ext_getElem (by simp [hlen_full]) fun idx h1 h2 ↦ ?_
  rw [List.getElem_ofFn]
  simp only [reducedDelayList, ← htake]
  by_cases hlt : idx < (takeDelayList S S.N).length
  · rw [List.getElem_append_left hlt]
    exact (getElem_takeDelayList S S.N le_rfl idx hlt).symm
  · have heq : idx = S.N + S.totalSum := by
      simp only [hlen_full, S.numEmployees_def] at h2
      omega
    subst heq
    rw [List.getElem_append_right (Nat.not_lt.mp hlt)]
    simp only [hlen, Nat.sub_self, List.getElem_singleton]
    have hlast : (⟨S.N + S.totalSum, (lastEmp S).isLt⟩ : Fin S.numEmployees) = lastEmp S := by
      ext; simp
    rw [hlast]
    exact reducedNTP_r_lastEmp S

/-- `reducedDelayList S` has length `S.numEmployees`. -/
@[simp] theorem length_reducedDelayList (S : SubsetSumInstance) :
    (reducedDelayList S).length = S.numEmployees := by
  rw [← ofFn_reducedNTP_r, List.length_ofFn, reducedNTP_M]

private theorem responseTime_canonicalNBS_stableBlock_aux (S : SubsetSumInstance) (k : Fin S.N)
    (he_crit : responseTime (reducedNTP S) (canonicalNBS (reducedNTP S)) (critIdx S k) =
      2 * S.prefixSum k.val + S.a k) :
    ∀ (m : ℕ), m ≤ S.a k → ∀ (hbound : (critIdx S k).val + m < S.numEmployees),
      responseTime (reducedNTP S) (canonicalNBS (reducedNTP S)) ⟨(critIdx S k).val + m, hbound⟩ =
        2 * S.prefixSum k.val + S.a k
  | 0, _, hbound => by
    have h0 : (⟨(critIdx S k).val + 0, hbound⟩ : Fin S.numEmployees) = critIdx S k := by
      ext; simp
    rw [h0]
    exact he_crit
  | m + 1, hm, hbound => by
    have hbound_prev : (critIdx S k).val + m < S.numEmployees := Nat.lt_of_succ_lt hbound
    have hstep : (⟨(critIdx S k).val + (m + 1), hbound⟩ : Fin S.numEmployees) =
        ⟨((critIdx S k).val + m) + 1, hbound⟩ := by
      ext; simp only; omega
    rw [hstep, responseTime_canonicalNBS_succ (reducedNTP S) (k := (critIdx S k).val + m) hbound,
      responseTime_canonicalNBS_stableBlock_aux S k he_crit m (Nat.le_of_succ_le hm) hbound_prev]
    have hmem_succ : (⟨((critIdx S k).val + m) + 1, hbound⟩ : Fin S.numEmployees) ∈
        stableBlock S k := by
      rw [mem_stableBlock]; simp only; omega
    have hr_succ : (reducedNTP S).r ⟨((critIdx S k).val + m) + 1, hbound⟩ = S.prefixSum k.val :=
      reducedNTP_r_stableBlock S hmem_succ
    have hr_prev : S.prefixSum k.val ≤
        (reducedNTP S).r ⟨(critIdx S k).val + m, hbound_prev⟩ := by
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · have h0 : (⟨(critIdx S k).val + 0, hbound_prev⟩ : Fin S.numEmployees) = critIdx S k := by
          ext; simp
        rw [h0, reducedNTP_r_critIdx, S.prefixSum_succ k.isLt]
        omega
      · have hmem_prev : (⟨(critIdx S k).val + m, hbound_prev⟩ : Fin S.numEmployees) ∈
            stableBlock S k := by
          rw [mem_stableBlock]; simp only; omega
        rw [reducedNTP_r_stableBlock S hmem_prev]
    rw [hr_succ]
    omega

private theorem responseTime_canonicalNBS_critIdx (S : SubsetSumInstance) :
    ∀ (n : ℕ) (hn : n < S.N),
      responseTime (reducedNTP S) (canonicalNBS (reducedNTP S)) (critIdx S ⟨n, hn⟩) =
        2 * S.prefixSum n + S.a ⟨n, hn⟩
  | 0, hn => by
    have h0 : critIdx S ⟨0, hn⟩ = ⟨0, S.numEmployees_pos⟩ := critIdx_zero S hn
    rw [h0, responseTime_canonicalNBS_zero (reducedNTP S) S.numEmployees_pos,
      ← h0, reducedNTP_r_critIdx, S.prefixSum_succ hn, S.prefixSum_zero]
  | n + 1, hn => by
    have hn' : n < S.N := Nat.lt_of_succ_lt hn
    have hbound1 : ((critIdx S ⟨n, hn'⟩).val + S.a ⟨n, hn'⟩) + 1 < S.numEmployees := by
      have := (critIdx S ⟨n + 1, hn⟩).isLt
      rw [val_critIdx_succ S hn] at this
      exact this
    have he_end := responseTime_canonicalNBS_stableBlock_aux S ⟨n, hn'⟩
      (responseTime_canonicalNBS_critIdx S n hn') (S.a ⟨n, hn'⟩) le_rfl
      (Nat.lt_of_succ_lt hbound1)
    have hidx : critIdx S ⟨n + 1, hn⟩ =
        ⟨((critIdx S ⟨n, hn'⟩).val + S.a ⟨n, hn'⟩) + 1, hbound1⟩ := by
      ext; exact val_critIdx_succ S hn
    rw [hidx, responseTime_canonicalNBS_succ (reducedNTP S) hbound1, he_end, ← hidx,
      reducedNTP_r_critIdx]
    have hmem_end : (⟨(critIdx S ⟨n, hn'⟩).val + S.a ⟨n, hn'⟩, Nat.lt_of_succ_lt hbound1⟩ :
        Fin S.numEmployees) ∈ stableBlock S ⟨n, hn'⟩ := by
      rw [mem_stableBlock]; simp only
      have := S.a_pos ⟨n, hn'⟩; omega
    rw [reducedNTP_r_stableBlock S hmem_end]
    change 2 * S.prefixSum n + S.a ⟨n, hn'⟩ + (S.prefixSum (n + 1 + 1) - S.prefixSum n) = _
    rw [S.prefixSum_succ hn, S.prefixSum_succ hn']
    omega

/-- The minimum no-bump makespan of `reducedNTP S` equals `2 * S.totalSum`. -/
@[simp] theorem minNBSMakespan_reducedNTP (S : SubsetSumInstance) :
    minNBSMakespan (reducedNTP S) = 2 * S.totalSum := by
  rw [minNBSMakespan_eq_makespan_canonicalNBS,
    makespan_eq_last_of_monotone_responseTime (reducedNTP S) (canonicalNBS (reducedNTP S))
      S.numEmployees_pos (monotone_responseTime_canonicalNBS (reducedNTP S))]
  have hlast : (⟨(reducedNTP S).M - 1, Nat.sub_lt S.numEmployees_pos Nat.one_pos⟩ :
      Fin S.numEmployees) = lastEmp S := by
    ext; simp [SubsetSumInstance.numEmployees]
  rw [hlast]
  rcases Nat.eq_zero_or_pos S.N with hN0 | hN_pos
  · have htot0 : S.totalSum = 0 := by
      rw [S.totalSum_def]
      exact Finset.sum_eq_zero fun j _ ↦ absurd j.isLt (by omega)
    have hl0 : lastEmp S = ⟨0, S.numEmployees_pos⟩ := by
      ext; simp [hN0, htot0]
    rw [hl0, responseTime_canonicalNBS_zero (reducedNTP S) S.numEmployees_pos,
      ← hl0, reducedNTP_r_lastEmp, htot0]
  · let kLast : Fin S.N := ⟨S.N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩
    have hval_last : (lastEmp S).val = ((critIdx S kLast).val + S.a kLast) + 1 := by
      have hsucc := val_critOrLastIdx_succ S kLast
      have hk1 : (⟨kLast.val + 1, Nat.add_lt_add_right kLast.isLt 1⟩ : Fin (S.N + 1)) =
          Fin.last S.N := by
        ext; dsimp only [kLast, Fin.val_last]; omega
      rw [hk1, critOrLastIdx_last] at hsucc
      omega
    have hbound1 : ((critIdx S kLast).val + S.a kLast) + 1 < S.numEmployees :=
      hval_last ▸ (lastEmp S).isLt
    have he_end := responseTime_canonicalNBS_stableBlock_aux S kLast
      (responseTime_canonicalNBS_critIdx S (S.N - 1) kLast.isLt) (S.a kLast) le_rfl
      (Nat.lt_of_succ_lt hbound1)
    have hl_eq : lastEmp S = ⟨((critIdx S kLast).val + S.a kLast) + 1, hbound1⟩ :=
      Fin.ext hval_last
    rw [hl_eq, responseTime_canonicalNBS_succ (reducedNTP S) hbound1, he_end, ← hl_eq,
      reducedNTP_r_lastEmp]
    have hmem_end : (⟨(critIdx S kLast).val + S.a kLast, Nat.lt_of_succ_lt hbound1⟩ :
        Fin S.numEmployees) ∈ stableBlock S kLast := by
      rw [mem_stableBlock]; simp only
      have := S.a_pos kLast; omega
    rw [reducedNTP_r_stableBlock S hmem_end]
    have htot : S.totalSum = S.prefixSum kLast.val + S.a kLast := by
      have hSN : S.N = kLast.val + 1 := by dsimp only [kLast]; omega
      conv_lhs => rw [← S.prefixSum_N, hSN, S.prefixSum_succ kLast.isLt]
    omega

/-- Shifting `reducedNTP S` by `1` produces strictly positive integer response delays for all
employees while preserving feasibility, potential bumps, optimal schedules, and `minPotentialBumps`
via `NTPInstance.shiftDelay`. -/
theorem one_le_shiftDelay_reducedNTP_r (S : SubsetSumInstance) (i : Fin (reducedNTP S).M) :
    1 ≤ ((reducedNTP S).shiftDelay 1).r i := by
  rw [NTPInstance.shiftDelay_r]
  omega

/-! ### 3. Structural Makespan and Potential-Bump Exclusions -/

/-- Under any seniority-respecting schedule on `reducedNTP S`, the makespan equals the response
time of `lastEmp S`. -/
theorem makespan_reducedNTP_eq_last (S : SubsetSumInstance) {s : Fin (reducedNTP S).M → ℕ}
    (hs : RespectsSeniority s) :
    makespan (reducedNTP S) s = responseTime (reducedNTP S) s (lastEmp S) := by
  refine le_antisymm ?_ (responseTime_le_makespan (reducedNTP S) s (lastEmp S))
  rw [makespan_le_iff]; intro i
  rw [responseTime_apply, responseTime_apply, reducedNTP_r_lastEmp]
  have hsi : s i ≤ s (lastEmp S) := by
    refine (respectsSeniority_iff s).mp hs i (lastEmp S) (Fin.le_def.mpr ?_)
    have hi := i.isLt; simp only [SubsetSumInstance.numEmployees, val_lastEmp] at hi ⊢; omega
  exact Nat.add_le_add hsi (reducedNTP_r_le_totalSum S i)

/-- Under any seniority-respecting schedule on `reducedNTP S`, no critical employee can potentially
bump another critical employee. -/
theorem crit_notMem_potentialBumpSet_crit (S : SubsetSumInstance) {s : Fin (reducedNTP S).M → ℕ}
    (hs : RespectsSeniority s) (k l : Fin S.N) :
    critIdx S l ∉ potentialBumpSet (reducedNTP S) s (critIdx S k) := by
  rcases le_or_gt l k with hlk | hkl
  · rw [mem_potentialBumpSet]; rintro ⟨hlt, -⟩
    exact not_lt_of_ge ((strictMono_critIdx S).monotone hlk) hlt
  · refine notMem_potentialBumpSet_of_le (reducedNTP S) hs (strictMono_critIdx S hkl) ?_
    rw [reducedNTP_r_critIdx, reducedNTP_r_critIdx]
    exact S.monotone_prefixSum (Nat.add_le_add_right (le_of_lt (Fin.lt_def.mp hkl)) 1)

/-- Under any seniority-respecting schedule on `reducedNTP S`, no stable employee can potentially
bump any employee. -/
theorem notMem_potentialBumpSet_of_mem_stableSet (S : SubsetSumInstance)
    {s : Fin (reducedNTP S).M → ℕ} (hs : RespectsSeniority s) {i : Fin (reducedNTP S).M}
    (hi : i ∈ stableSet S) (i' : Fin (reducedNTP S).M) :
    i' ∉ potentialBumpSet (reducedNTP S) s i := by
  rcases le_or_gt i' i with hle | hlt
  · rw [mem_potentialBumpSet]; rintro ⟨hii', -⟩; exact not_lt_of_ge hle hii'
  · refine notMem_potentialBumpSet_of_le (reducedNTP S) hs hlt ?_
    rcases (mem_stableSet S i).mp hi with ⟨k, hik⟩
    rw [reducedNTP_r_stableBlock S hik, S.prefixSum_def]
    change _ ≤ reducedDelay S i'; unfold reducedDelay
    refine Finset.sum_le_sum_of_subset fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    obtain ⟨hi1, -⟩ := (mem_stableBlock S k i).mp hik
    exact Or.inr ((critIdx_add_a_lt_critIdx_of_lt S (Fin.lt_def.mpr hj)).trans
      (hi1.trans (Fin.lt_def.mp hlt)))

/-- Under any seniority-respecting schedule on `reducedNTP S`, the potential bump set of every
stable employee is empty. -/
theorem stable_potentialBumpSet_eq_empty (S : SubsetSumInstance)
    {s : Fin (reducedNTP S).M → ℕ} (hs : RespectsSeniority s) {i : Fin (reducedNTP S).M}
    (hi : i ∈ stableSet S) :
    potentialBumpSet (reducedNTP S) s i = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr (notMem_potentialBumpSet_of_mem_stableSet S hs hi)

/-- Under any seniority-respecting schedule on `reducedNTP S`, every stable employee incurs `0`
potential bumps. -/
theorem potentialBumpsBy_eq_zero_of_mem_stableSet (S : SubsetSumInstance)
    {s : Fin (reducedNTP S).M → ℕ} (hs : RespectsSeniority s) {i : Fin (reducedNTP S).M}
    (hi : i ∈ stableSet S) :
    potentialBumpsBy (reducedNTP S) s i = 0 := by
  rw [potentialBumpsBy_apply, stable_potentialBumpSet_eq_empty S hs hi, Finset.card_empty]

/-- Under any seniority-respecting schedule on `reducedNTP S`, critical employee `critIdx S k`
cannot potentially bump any employee `i ≥ critOrLastIdx S ⟨k + 1, _⟩`. -/
theorem notMem_potentialBumpSet_crit_of_ge_next (S : SubsetSumInstance)
    {s : Fin (reducedNTP S).M → ℕ} (hs : RespectsSeniority s) (k : Fin S.N)
    {i : Fin (reducedNTP S).M}
    (hi : critOrLastIdx S ⟨k.val + 1, Nat.add_lt_add_right k.isLt 1⟩ ≤ i) :
    i ∉ potentialBumpSet (reducedNTP S) s (critIdx S k) := by
  have hlt : critIdx S k < i := lt_of_lt_of_le (by
    rw [← critOrLastIdx_castSucc]
    exact strictMono_critOrLastIdx S (Fin.lt_def.mpr (Nat.lt_succ_self k.val))) hi
  refine notMem_potentialBumpSet_of_le (reducedNTP S) hs hlt ?_
  rw [reducedNTP_r_critIdx, S.prefixSum_def]
  change _ ≤ reducedDelay S i; unfold reducedDelay
  refine Finset.sum_le_sum_of_subset fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  right; rw [Fin.le_def, val_critOrLastIdx_succ] at hi
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjk | heq
  · have := critIdx_add_a_lt_critIdx_of_lt S (Fin.lt_def.mpr hjk); omega
  · obtain rfl : j = k := Fin.ext heq; omega

/-- Under any seniority-respecting schedule on `reducedNTP S`, every employee potentially bumped by
`critIdx S k` belongs to `stableBlock S k`. -/
theorem mem_potentialBumpSet_crit_imp_mem_stableBlock (S : SubsetSumInstance)
    {s : Fin (reducedNTP S).M → ℕ} (hs : RespectsSeniority s) {k : Fin S.N}
    {i : Fin (reducedNTP S).M} (hi : i ∈ potentialBumpSet (reducedNTP S) s (critIdx S k)) :
    i ∈ stableBlock S k := by
  rw [mem_stableBlock_iff_lt_critOrLastIdx]
  refine ⟨((mem_potentialBumpSet (reducedNTP S) s (critIdx S k) i).mp hi).1, ?_⟩
  by_contra! hge; exact notMem_potentialBumpSet_crit_of_ge_next S hs k hge hi

/-- Under any seniority-respecting schedule on `reducedNTP S`, the potential bump set of
`critIdx S k` is a subset of `stableBlock S k`. -/
theorem potentialBumpSet_crit_subset_stableBlock (S : SubsetSumInstance)
    {s : Fin (reducedNTP S).M → ℕ} (hs : RespectsSeniority s) (k : Fin S.N) :
    potentialBumpSet (reducedNTP S) s (critIdx S k) ⊆ stableBlock S k :=
  fun _ hi ↦ mem_potentialBumpSet_crit_imp_mem_stableBlock S hs hi

/-- Under any seniority-respecting schedule on `reducedNTP S`, critical employee `critIdx S k`
incurs at most `S.a k` potential bumps. -/
theorem potentialBumpsBy_crit_le (S : SubsetSumInstance) {s : Fin (reducedNTP S).M → ℕ}
    (hs : RespectsSeniority s) (k : Fin S.N) :
    potentialBumpsBy (reducedNTP S) s (critIdx S k) ≤ S.a k := by
  rw [potentialBumpsBy_apply, ← card_stableBlock S k]
  exact Finset.card_le_card (potentialBumpSet_crit_subset_stableBlock S hs k)

/-- The potential bump set of `lastEmp S` is always empty. -/
@[simp] theorem lastEmp_potentialBumpSet_eq_empty (S : SubsetSumInstance)
    (s : Fin (reducedNTP S).M → ℕ) :
    potentialBumpSet (reducedNTP S) s (lastEmp S) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro j hj
  obtain ⟨hlt, -⟩ := (mem_potentialBumpSet (reducedNTP S) s (lastEmp S) j).mp hj
  have hj_lt := j.isLt; rw [Fin.lt_def, val_lastEmp] at hlt
  simp only [SubsetSumInstance.numEmployees] at hj_lt; omega

/-- `lastEmp S` incurs `0` potential bumps under any schedule. -/
theorem potentialBumpsBy_lastEmp (S : SubsetSumInstance) (s : Fin (reducedNTP S).M → ℕ) :
    potentialBumpsBy (reducedNTP S) s (lastEmp S) = 0 := by
  simp [potentialBumpsBy_apply, lastEmp_potentialBumpSet_eq_empty S s]

/-- Under any seniority-respecting schedule on `reducedNTP S`, total potential bumps equal the sum
of potential bumps caused by the critical employees. -/
theorem totalPotentialBumps_reducedNTP_eq_sum_crit_of_respectsSeniority (S : SubsetSumInstance)
    {s : Fin (reducedNTP S).M → ℕ} (hs : RespectsSeniority s) :
    totalPotentialBumps (reducedNTP S) s =
      ∑ k : Fin S.N, potentialBumpsBy (reducedNTP S) s (critIdx S k) := by
  rw [totalPotentialBumps_apply, ← critSet_union_stableSet_union_lastSet S]
  have hd1 : Disjoint (critSet S ∪ stableSet S) (lastSet S) :=
    Finset.disjoint_union_left.mpr ⟨disjoint_critSet_lastSet S, disjoint_stableSet_lastSet S⟩
  rw [Finset.sum_union hd1, Finset.sum_union (disjoint_critSet_stableSet S)]
  have hstable : ∑ i ∈ stableSet S, potentialBumpsBy (reducedNTP S) s i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ potentialBumpsBy_eq_zero_of_mem_stableSet S hs hi
  have hlast : ∑ i ∈ lastSet S, potentialBumpsBy (reducedNTP S) s i = 0 := by simp [lastSet]
  rw [hstable, hlast, add_zero, add_zero, critSet,
    Finset.sum_image fun _ _ _ _ h ↦ (strictMono_critIdx S).injective h]

/-- For every feasible schedule on `reducedNTP S`, total potential bumps equal the sum of potential
bumps caused by the critical employees. -/
theorem totalPotentialBumps_reducedNTP_eq_sum_crit (S : SubsetSumInstance)
    {s : Fin (reducedNTP S).M → ℕ} (hs : IsFeasibleSchedule (reducedNTP S) s) :
    totalPotentialBumps (reducedNTP S) s =
      ∑ k : Fin S.N, potentialBumpsBy (reducedNTP S) s (critIdx S k) :=
  totalPotentialBumps_reducedNTP_eq_sum_crit_of_respectsSeniority S
    ((isFeasibleSchedule_iff (reducedNTP S) s).mp hs).1

/-! ### 4. Block Notification Schedules and Their Structural Properties -/

private def blockScheduleNat (S : SubsetSumInstance) (A' : Finset (Fin S.N)) : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
    if hm : m + 1 < S.numEmployees then
      if ∃ k : Fin S.N, k ∉ A' ∧ (critIdx S k).val = m then
        blockScheduleNat S A' m +
          ((reducedNTP S).r ⟨m, Nat.lt_of_succ_lt hm⟩ - (reducedNTP S).r ⟨m + 1, hm⟩)
      else
        blockScheduleNat S A' m
    else 0

/-- Block notification schedule `S(A')` on `reducedNTP S` associated with a subset `A'` of items:
employee `0` is notified at `0`, the first stable employee after `critIdx S k` for `k ∉ A'` is
notified at `s (critIdx S k) + (r (critIdx S k) - r (critIdx S k + 1))`, and every other employee
is notified simultaneously with its immediate predecessor. -/
def blockSchedule (S : SubsetSumInstance) (A' : Finset (Fin S.N))
    (i : Fin (reducedNTP S).M) : ℕ :=
  blockScheduleNat S A' i.val

/-- Under `blockSchedule S A'`, employee `0` is notified at time `0`. -/
@[simp] theorem blockSchedule_zero (S : SubsetSumInstance) (A' : Finset (Fin S.N)) :
    blockSchedule S A' ⟨0, S.numEmployees_pos⟩ = 0 := by rfl

/-- The successor of every critical index lies strictly within `S.numEmployees`. -/
theorem critIdx_succ_lt_numEmployees (S : SubsetSumInstance) (k : Fin S.N) :
    (critIdx S k).val + 1 < S.numEmployees := by
  have hlt := (critOrLastIdx S ⟨k.val + 1, Nat.add_lt_add_right k.isLt 1⟩).isLt
  rw [val_critOrLastIdx_succ] at hlt; have := S.a_pos k; omega

/-- Recurrence step of `blockSchedule S A'` at `(critIdx S k).val + 1` when `k ∉ A'`, expressed in
terms of response delays. -/
theorem blockSchedule_critIdx_succ_eq_sub (S : SubsetSumInstance) (A' : Finset (Fin S.N))
    {k : Fin S.N} (hk : k ∉ A')
    (h : (critIdx S k).val + 1 < (reducedNTP S).M := critIdx_succ_lt_numEmployees S k) :
    blockSchedule S A' ⟨(critIdx S k).val + 1, h⟩ =
      blockSchedule S A' (critIdx S k) +
        ((reducedNTP S).r (critIdx S k) - (reducedNTP S).r ⟨(critIdx S k).val + 1, h⟩) := by
  have h' : (critIdx S k).val + 1 < S.numEmployees := h
  have hex : ∃ l : Fin S.N, l ∉ A' ∧ (critIdx S l).val = (critIdx S k).val := ⟨k, hk, rfl⟩
  change blockScheduleNat S A' ((critIdx S k).val + 1) = _
  conv_lhs => unfold blockScheduleNat
  split_ifs; rfl

/-- Recurrence step of `blockSchedule S A'` at `(critIdx S k).val + 1` when `k ∉ A'`, simplified to
`blockSchedule S A' (critIdx S k) + S.a k`. -/
theorem blockSchedule_critIdx_succ_of_notMem (S : SubsetSumInstance) (A' : Finset (Fin S.N))
    {k : Fin S.N} (hk : k ∉ A')
    (h : (critIdx S k).val + 1 < (reducedNTP S).M := critIdx_succ_lt_numEmployees S k) :
    blockSchedule S A' ⟨(critIdx S k).val + 1, h⟩ =
      blockSchedule S A' (critIdx S k) + S.a k := by
  rw [blockSchedule_critIdx_succ_eq_sub S A' hk h, reducedNTP_r_critIdx]
  have hmem : (⟨(critIdx S k).val + 1, h⟩ : Fin S.numEmployees) ∈ stableBlock S k := by
    rw [mem_stableBlock]; simp only; have := S.a_pos k; omega
  rw [reducedNTP_r_stableBlock S hmem, S.prefixSum_succ_fin]; omega

/-- Whenever `m` is not a critical index outside `A'`, `blockSchedule S A'` does not advance from
`m` to `m + 1`. -/
theorem blockSchedule_succ_eq_prev (S : SubsetSumInstance) (A' : Finset (Fin S.N))
    {m : ℕ} (hm : m + 1 < (reducedNTP S).M)
    (hno : ¬ ∃ k : Fin S.N, k ∉ A' ∧ (critIdx S k).val = m) :
    blockSchedule S A' ⟨m + 1, hm⟩ = blockSchedule S A' ⟨m, Nat.lt_of_succ_lt hm⟩ := by
  have hm' : m + 1 < S.numEmployees := hm
  change blockScheduleNat S A' (m + 1) = blockScheduleNat S A' m
  conv_lhs => unfold blockScheduleNat
  split_ifs; rfl

/-- Closed-form sum representation of `blockSchedule S A'`: employee `i` is notified at the sum of
`S.a k` over all items `k ∉ A'` with `critIdx S k < i`. -/
theorem blockSchedule_eq_sum (S : SubsetSumInstance) (A' : Finset (Fin S.N))
    (i : Fin (reducedNTP S).M) :
    blockSchedule S A' i =
      ∑ k ∈ Finset.univ.filter (fun k : Fin S.N ↦ k ∉ A' ∧ critIdx S k < i), S.a k := by
  have haux : ∀ (m : ℕ) (hm : m < S.numEmployees),
      blockSchedule S A' ⟨m, hm⟩ =
        ∑ k ∈ Finset.univ.filter (fun k : Fin S.N ↦ k ∉ A' ∧ (critIdx S k).val < m), S.a k := by
    intro m
    induction m with
    | zero => intro _; simp [blockSchedule_zero]
    | succ m ih =>
      intro hm
      by_cases hex : ∃ k : Fin S.N, k ∉ A' ∧ (critIdx S k).val = m
      · rcases hex with ⟨k, hk_notMem, hk_val⟩
        have hstep : (⟨m + 1, hm⟩ : Fin S.numEmployees) =
            ⟨(critIdx S k).val + 1, hk_val ▸ hm⟩ := by ext; simp only; omega
        rw [hstep, blockSchedule_critIdx_succ_of_notMem S A' hk_notMem (hk_val ▸ hm)]
        have hprev : critIdx S k = ⟨m, Nat.lt_of_succ_lt hm⟩ := Fin.ext hk_val
        rw [hprev, ih (Nat.lt_of_succ_lt hm)]
        have hfilt : (Finset.univ.filter fun l : Fin S.N ↦ l ∉ A' ∧ (critIdx S l).val < m + 1) =
            insert k (Finset.univ.filter fun l : Fin S.N ↦ l ∉ A' ∧ (critIdx S l).val < m) := by
          ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          refine ⟨fun ⟨hlA, hlt⟩ ↦ ?_, fun h ↦ ?_⟩
          · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt' | heq
            · exact Or.inr ⟨hlA, hlt'⟩
            · exact Or.inl ((strictMono_critIdx S).injective (Fin.ext (heq.trans hk_val.symm)))
          · rcases h with rfl | ⟨hlA, hlt'⟩
            · exact ⟨hk_notMem, by omega⟩
            · exact ⟨hlA, by omega⟩
        have hnotIn : k ∉ Finset.univ.filter
            (fun l : Fin S.N ↦ l ∉ A' ∧ (critIdx S l).val < m) := by
          rw [Finset.mem_filter]; rintro ⟨-, ⟨-, hlt⟩⟩; omega
        rw [hfilt, Finset.sum_insert hnotIn, add_comm]
      · rw [blockSchedule_succ_eq_prev S A' hm hex, ih (Nat.lt_of_succ_lt hm)]
        congr 1; ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨hlA, hlt⟩ ↦ ⟨hlA, by omega⟩, fun ⟨hlA, hlt⟩ ↦ ⟨hlA, ?_⟩⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt' | heq
        · exact hlt'
        · exact absurd ⟨l, hlA, heq⟩ hex
  exact haux i.val i.isLt

/-- Every block schedule `blockSchedule S A'` respects employee seniority. -/
theorem respectsSeniority_blockSchedule (S : SubsetSumInstance) (A' : Finset (Fin S.N)) :
    RespectsSeniority (blockSchedule S A') := by
  rw [respectsSeniority_iff]; intro i j hij
  rw [blockSchedule_eq_sum, blockSchedule_eq_sum]
  exact Finset.sum_le_sum_of_subset fun k hk ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨hk.1, lt_of_lt_of_le hk.2 hij⟩

/-- Every critical employee after index `0` is notified simultaneously with its immediate
predecessor under `blockSchedule S A'`. -/
theorem blockSchedule_critIdx_eq_pred (S : SubsetSumInstance) (A' : Finset (Fin S.N))
    (k : Fin S.N) (hpos : 0 < (critIdx S k).val) :
    blockSchedule S A' (critIdx S k) =
      blockSchedule S A' ⟨(critIdx S k).val - 1, Nat.lt_trans (Nat.sub_lt hpos Nat.one_pos)
        (critIdx S k).isLt⟩ := by
  have hm : ((critIdx S k).val - 1) + 1 < S.numEmployees := by have := (critIdx S k).isLt; omega
  have hstep : critIdx S k = ⟨((critIdx S k).val - 1) + 1, hm⟩ := by ext; simp only; omega
  have hno : ¬ ∃ l : Fin S.N, l ∉ A' ∧ (critIdx S l).val = (critIdx S k).val - 1 := by
    rintro ⟨l, -, hval⟩
    have hlk : critIdx S l < critIdx S k := by rw [Fin.lt_def, hval]; omega
    have := critIdx_add_a_lt_critIdx_of_lt S ((strictMono_critIdx S).lt_iff_lt.mp hlk)
    have := S.a_pos l; omega
  conv_lhs => rw [hstep]
  exact blockSchedule_succ_eq_prev S A' hm hno

private theorem critIdx_lt_iff_le_of_between (S : SubsetSumInstance) {k l : Fin S.N}
    {u : Fin S.numEmployees} (h1 : critIdx S k < u)
    (h2 : u ≤ critOrLastIdx S ⟨k.val + 1, Nat.add_lt_add_right k.isLt 1⟩) :
    critIdx S l < u ↔ l ≤ k := by
  refine ⟨fun hlu ↦ ?_, fun hlk ↦ ((strictMono_critIdx S).monotone hlk).trans_lt h1⟩
  by_contra! hkl
  have hle : critOrLastIdx S ⟨k.val + 1, Nat.add_lt_add_right k.isLt 1⟩ ≤ critIdx S l := by
    rw [← critOrLastIdx_castSucc]
    exact (strictMono_critOrLastIdx S).monotone (Fin.le_def.mpr hkl)
  exact not_le_of_gt hlu (h2.trans hle)

private theorem blockSchedule_between_eq (S : SubsetSumInstance) (A' : Finset (Fin S.N))
    (k : Fin S.N) {u : Fin S.numEmployees} (h1 : critIdx S k < u)
    (h2 : u ≤ critOrLastIdx S ⟨k.val + 1, Nat.add_lt_add_right k.isLt 1⟩) :
    blockSchedule S A' u = blockSchedule S A' (critIdx S k) + if k ∈ A' then 0 else S.a k := by
  rw [blockSchedule_eq_sum, blockSchedule_eq_sum]
  by_cases hk : k ∈ A'
  · simp only [hk, ↓reduceIte, add_zero]
    congr 1; ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      critIdx_lt_iff_le_of_between S h1 h2, (strictMono_critIdx S).lt_iff_lt]
    exact ⟨fun ⟨hlA, hlk⟩ ↦ ⟨hlA, lt_of_le_of_ne hlk fun heq ↦ hlA (heq ▸ hk)⟩,
      fun ⟨hlA, hlk⟩ ↦ ⟨hlA, le_of_lt hlk⟩⟩
  · simp only [hk, ↓reduceIte]
    have hfilt : (Finset.univ.filter fun l : Fin S.N ↦ l ∉ A' ∧ critIdx S l < u) =
        insert k (Finset.univ.filter fun l : Fin S.N ↦ l ∉ A' ∧ critIdx S l < critIdx S k) := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        critIdx_lt_iff_le_of_between S h1 h2, (strictMono_critIdx S).lt_iff_lt]
      refine ⟨fun ⟨hlA, hlk⟩ ↦ ?_, fun h ↦ ?_⟩
      · exact (lt_or_eq_of_le hlk).elim (fun hlt ↦ Or.inr ⟨hlA, hlt⟩) (Or.inl ·)
      · exact h.elim (fun heq ↦ ⟨heq ▸ hk, heq ▸ le_rfl⟩) fun ⟨hlA, hlt⟩ ↦ ⟨hlA, le_of_lt hlt⟩
    have hnotIn : k ∉ Finset.univ.filter
        (fun l : Fin S.N ↦ l ∉ A' ∧ critIdx S l < critIdx S k) := by simp
    rw [hfilt, Finset.sum_insert hnotIn, add_comm]

/-- For `k ∈ A'`, every employee in `stableBlock S k` is notified at the same time as
`critIdx S k`. -/
theorem blockSchedule_stableBlock_of_mem (S : SubsetSumInstance) {A' : Finset (Fin S.N)}
    {k : Fin S.N} (hk : k ∈ A') {i : Fin (reducedNTP S).M} (hi : i ∈ stableBlock S k) :
    blockSchedule S A' i = blockSchedule S A' (critIdx S k) := by
  obtain ⟨h1, h2⟩ := (mem_stableBlock_iff_lt_critOrLastIdx S k i).mp hi
  simpa [hk] using blockSchedule_between_eq S A' k h1 (le_of_lt h2)

/-- For `k ∉ A'`, every employee in `stableBlock S k` is notified at
`blockSchedule S A' (critIdx S k) + S.a k`. -/
theorem blockSchedule_stableBlock_of_notMem (S : SubsetSumInstance) {A' : Finset (Fin S.N)}
    {k : Fin S.N} (hk : k ∉ A') {i : Fin (reducedNTP S).M} (hi : i ∈ stableBlock S k) :
    blockSchedule S A' i = blockSchedule S A' (critIdx S k) + S.a k := by
  obtain ⟨h1, h2⟩ := (mem_stableBlock_iff_lt_critOrLastIdx S k i).mp hi
  simpa [hk] using blockSchedule_between_eq S A' k h1 (le_of_lt h2)

/-- For `k ∉ A'`, every employee in `stableBlock S k` responds at the same time as
`critIdx S k` under `blockSchedule S A'`. -/
theorem responseTime_blockSchedule_stableBlock_of_notMem (S : SubsetSumInstance)
    {A' : Finset (Fin S.N)} {k : Fin S.N} (hk : k ∉ A') {i : Fin (reducedNTP S).M}
    (hi : i ∈ stableBlock S k) :
    responseTime (reducedNTP S) (blockSchedule S A') i =
      responseTime (reducedNTP S) (blockSchedule S A') (critIdx S k) := by
  rw [responseTime_apply, responseTime_apply, blockSchedule_stableBlock_of_notMem S hk hi,
    reducedNTP_r_stableBlock S hi, reducedNTP_r_critIdx, S.prefixSum_succ_fin]; omega

/-- Every employee in `stableBlock S k` either responds simultaneously with `critIdx S k` (when
`k ∉ A'`) or is notified simultaneously with `critIdx S k` (when `k ∈ A'`). -/
theorem blockSchedule_stableBlock_eq_or_responseTime_eq (S : SubsetSumInstance)
    (A' : Finset (Fin S.N)) (k : Fin S.N) {i : Fin (reducedNTP S).M}
    (hi : i ∈ stableBlock S k) :
    responseTime (reducedNTP S) (blockSchedule S A') i =
        responseTime (reducedNTP S) (blockSchedule S A') (critIdx S k) ∨
      blockSchedule S A' i = blockSchedule S A' (critIdx S k) :=
  if hk : k ∈ A' then Or.inr (blockSchedule_stableBlock_of_mem S hk hi)
  else Or.inl (responseTime_blockSchedule_stableBlock_of_notMem S hk hi)

/-- Step equation for `blockSchedule S A'` across block `k`: the next boundary employee
`critOrLastIdx S ⟨k + 1, _⟩` is notified at `blockSchedule S A' (critIdx S k)` plus `0` if
`k ∈ A'` and `S.a k` if `k ∉ A'`. -/
theorem blockSchedule_critOrLastIdx_succ (S : SubsetSumInstance) (A' : Finset (Fin S.N))
    (k : Fin S.N) :
    blockSchedule S A' (critOrLastIdx S ⟨k.val + 1, Nat.add_lt_add_right k.isLt 1⟩) =
      blockSchedule S A' (critIdx S k) + if k ∈ A' then 0 else S.a k := by
  refine blockSchedule_between_eq S A' k ?_ le_rfl
  rw [← critOrLastIdx_castSucc]
  exact strictMono_critOrLastIdx S (Fin.lt_def.mpr (Nat.lt_succ_self k.val))

/-- Potential bump set of `critIdx S k` under `blockSchedule S A'`: equal to `stableBlock S k` if
`k ∈ A'` and empty otherwise. -/
theorem potentialBumpSet_blockSchedule_crit (S : SubsetSumInstance) (A' : Finset (Fin S.N))
    (k : Fin S.N) :
    potentialBumpSet (reducedNTP S) (blockSchedule S A') (critIdx S k) =
      if k ∈ A' then stableBlock S k else ∅ := by
  have hs := respectsSeniority_blockSchedule S A'
  split_ifs with hk
  · refine Finset.Subset.antisymm (potentialBumpSet_crit_subset_stableBlock S hs k) fun i hi ↦ ?_
    rw [mem_potentialBumpSet, responseTime_apply, responseTime_apply,
      blockSchedule_stableBlock_of_mem S hk hi, reducedNTP_r_stableBlock S hi,
      reducedNTP_r_critIdx, S.prefixSum_succ_fin]
    have hlt : critIdx S k < i := ((mem_stableBlock_iff_lt_critOrLastIdx S k i).mp hi).1
    have ha := S.a_pos k
    exact ⟨hlt, by omega⟩
  · rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
    have hmem := mem_potentialBumpSet_crit_imp_mem_stableBlock S hs hi
    have heq := responseTime_blockSchedule_stableBlock_of_notMem S hk hmem
    obtain ⟨-, hlt⟩ := (mem_potentialBumpSet (reducedNTP S) (blockSchedule S A')
      (critIdx S k) i).mp hi
    omega

/-- Potential bumps caused by `critIdx S k` under `blockSchedule S A'`. -/
theorem potentialBumpsBy_blockSchedule_crit (S : SubsetSumInstance)
    (A' : Finset (Fin S.N)) (k : Fin S.N) :
    potentialBumpsBy (reducedNTP S) (blockSchedule S A') (critIdx S k) =
      if k ∈ A' then S.a k else 0 := by
  rw [potentialBumpsBy_apply, potentialBumpSet_blockSchedule_crit]; split_ifs <;> simp

/-- Total potential bumps of `blockSchedule S A'` equal `∑ j ∈ A', S.a j`. -/
@[simp] theorem totalPotentialBumps_blockSchedule (S : SubsetSumInstance)
    (A' : Finset (Fin S.N)) :
    totalPotentialBumps (reducedNTP S) (blockSchedule S A') = ∑ j ∈ A', S.a j := by
  rw [totalPotentialBumps_reducedNTP_eq_sum_crit_of_respectsSeniority S
    (respectsSeniority_blockSchedule S A')]
  simp only [potentialBumpsBy_blockSchedule_crit, ← Finset.sum_filter]
  congr 1; ext j; simp

/-- Notification time of `lastEmp S` under `blockSchedule S A'`. -/
theorem blockSchedule_lastEmp (S : SubsetSumInstance) (A' : Finset (Fin S.N)) :
    blockSchedule S A' (lastEmp S) = S.totalSum - ∑ j ∈ A', S.a j := by
  rw [blockSchedule_eq_sum]
  have hfilt : (Finset.univ.filter fun k : Fin S.N ↦ k ∉ A' ∧ critIdx S k < lastEmp S) =
      Finset.univ \ A' := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    refine ⟨fun h ↦ h.1, fun hk ↦ ⟨hk, ?_⟩⟩
    rw [← critOrLastIdx_castSucc, ← critOrLastIdx_last]
    exact strictMono_critOrLastIdx S (Fin.castSucc_lt_last k)
  rw [hfilt, S.totalSum_def]
  have := Finset.sum_sdiff (s₁ := A') (f := S.a) (Finset.subset_univ A')
  omega

/-- Makespan of `blockSchedule S A'` equals `minNBSMakespan (reducedNTP S) - ∑ j ∈ A', S.a j`. -/
@[simp] theorem makespan_blockSchedule (S : SubsetSumInstance) (A' : Finset (Fin S.N)) :
    makespan (reducedNTP S) (blockSchedule S A') =
      minNBSMakespan (reducedNTP S) - ∑ j ∈ A', S.a j := by
  rw [makespan_reducedNTP_eq_last S (respectsSeniority_blockSchedule S A'),
    responseTime_apply, blockSchedule_lastEmp, reducedNTP_r_lastEmp, minNBSMakespan_reducedNTP]
  have hle : ∑ j ∈ A', S.a j ≤ S.totalSum :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ A')
  omega

/-! ### 5. Optimality of Block Schedules and Subset-Sum Equivalence -/

/-- In every optimal potential-bump schedule on `reducedNTP S`, each critical employee `critIdx S k`
incurs either `S.a k` or `0` potential bumps. -/
theorem potentialBumpsBy_crit_eq_or_zero_of_isOptimal (S : SubsetSumInstance)
    {s : Fin (reducedNTP S).M → ℕ} (hs : IsOptimalPotentialSchedule (reducedNTP S) s)
    (k : Fin S.N) :
    potentialBumpsBy (reducedNTP S) s (critIdx S k) = S.a k ∨
      potentialBumpsBy (reducedNTP S) s (critIdx S k) = 0 := by
  obtain ⟨hfeas, hmin⟩ := (isOptimalPotentialSchedule_iff (reducedNTP S) s).mp hs
  obtain ⟨hsen, hhor⟩ := (isFeasibleSchedule_iff (reducedNTP S) s).mp hfeas
  by_cases hall : ∀ i ∈ stableBlock S k,
      responseTime (reducedNTP S) s i < responseTime (reducedNTP S) s (critIdx S k)
  · left
    have hsub : stableBlock S k ⊆ potentialBumpSet (reducedNTP S) s (critIdx S k) := fun i hi ↦
      (mem_potentialBumpSet (reducedNTP S) s (critIdx S k) i).mpr
        ⟨((mem_stableBlock_iff_lt_critOrLastIdx S k i).mp hi).1, hall i hi⟩
    rw [potentialBumpsBy_apply,
      Finset.Subset.antisymm (potentialBumpSet_crit_subset_stableBlock S hsen k) hsub,
      card_stableBlock]
  · right
    push Not at hall; rcases hall with ⟨i₀, hi₀, hge₀⟩
    have hs_i₀ : s (critIdx S k) + S.a k ≤ s i₀ := by
      rw [responseTime_apply, responseTime_apply, reducedNTP_r_critIdx,
        reducedNTP_r_stableBlock S hi₀, S.prefixSum_succ_fin] at hge₀; omega
    let s' : Fin (reducedNTP S).M → ℕ := fun u ↦
      if u ∈ stableBlock S k then max (s u) (s (critIdx S k) + S.a k) else s u
    have hs'_mem : ∀ u ∈ stableBlock S k, s' u = max (s u) (s (critIdx S k) + S.a k) :=
      fun u hu ↦ ite_eq_left_iff.mpr fun h ↦ absurd hu h
    have hs'_not : ∀ u ∉ stableBlock S k, s' u = s u :=
      fun u hu ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hu
    have hs'_crit : ∀ l : Fin S.N, s' (critIdx S l) = s (critIdx S l) := fun l ↦
      hs'_not _ fun hm ↦ Finset.disjoint_left.mp (disjoint_critSet_stableSet S)
        ((mem_critSet S _).mpr ⟨l, rfl⟩) ((mem_stableSet S _).mpr ⟨k, hm⟩)
    have hsen' : RespectsSeniority s' := by
      rw [respectsSeniority_iff]; intro u₁ u₂ hu
      have hsu : s u₁ ≤ s u₂ := (respectsSeniority_iff s).mp hsen u₁ u₂ hu
      dsimp only [s']; split_ifs with h1 h2 h2
      · exact max_le_max_right _ hsu
      · refine max_le hsu (hs_i₀.trans ((respectsSeniority_iff s).mp hsen i₀ u₂ ?_))
        have hu₁ := (mem_stableBlock S k u₁).mp h1
        have hi₀' := (mem_stableBlock S k i₀).mp hi₀
        have hu₂ : ¬ ((critIdx S k).val < u₂.val ∧ u₂.val ≤ (critIdx S k).val + S.a k) := by
          rwa [mem_stableBlock] at h2
        rw [Fin.le_def] at hu ⊢; omega
      · exact le_max_of_le_left hsu
      · exact hsu
    have hhor' : WithinHorizon (reducedNTP S) s' := by
      rw [withinHorizon_iff]; intro u
      by_cases hu : u ∈ stableBlock S k
      · rw [hs'_mem u hu, reducedNTP_r_stableBlock S hu]
        rcases le_total (s (critIdx S k) + S.a k) (s u) with hle | hle
        · rw [max_eq_left hle, ← reducedNTP_r_stableBlock S hu]
          exact (withinHorizon_iff (reducedNTP S) s).mp hhor u
        · rw [max_eq_right hle]
          have hck := (withinHorizon_iff (reducedNTP S) s).mp hhor (critIdx S k)
          rw [reducedNTP_r_critIdx, S.prefixSum_succ_fin] at hck; omega
      · rw [hs'_not u hu]; exact (withinHorizon_iff (reducedNTP S) s).mp hhor u
    have hfeas' : IsFeasibleSchedule (reducedNTP S) s' :=
      (isFeasibleSchedule_iff (reducedNTP S) s').mpr ⟨hsen', hhor'⟩
    have hbk' : potentialBumpsBy (reducedNTP S) s' (critIdx S k) = 0 := by
      rw [potentialBumpsBy_apply, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu
      have hmem := mem_potentialBumpSet_crit_imp_mem_stableBlock S hsen' hu
      obtain ⟨-, hlt⟩ := (mem_potentialBumpSet (reducedNTP S) s' (critIdx S k) u).mp hu
      rw [responseTime_apply, responseTime_apply, hs'_crit k, hs'_mem u hmem,
        reducedNTP_r_critIdx, reducedNTP_r_stableBlock S hmem, S.prefixSum_succ_fin] at hlt
      omega
    have hbl' : ∀ l : Fin S.N, l ≠ k →
        potentialBumpsBy (reducedNTP S) s' (critIdx S l) =
          potentialBumpsBy (reducedNTP S) s (critIdx S l) := fun l hlk ↦ by
      rw [potentialBumpsBy_apply, potentialBumpsBy_apply]; congr 1; ext u; constructor
      · intro hu
        have hmem := mem_potentialBumpSet_crit_imp_mem_stableBlock S hsen' hu
        have hnotk : u ∉ stableBlock S k := Finset.disjoint_left.mp
          (pairwiseDisjoint_stableBlock S (Finset.mem_univ l) (Finset.mem_univ k) hlk) hmem
        rw [mem_potentialBumpSet, responseTime_apply, responseTime_apply] at hu ⊢
        rwa [hs'_crit l, hs'_not u hnotk] at hu
      · intro hu
        have hmem := mem_potentialBumpSet_crit_imp_mem_stableBlock S hsen hu
        have hnotk : u ∉ stableBlock S k := Finset.disjoint_left.mp
          (pairwiseDisjoint_stableBlock S (Finset.mem_univ l) (Finset.mem_univ k) hlk) hmem
        rw [mem_potentialBumpSet, responseTime_apply, responseTime_apply] at hu ⊢
        rwa [hs'_crit l, hs'_not u hnotk]
    have hle_tot := hmin s' hfeas'
    rw [totalPotentialBumps_reducedNTP_eq_sum_crit S hfeas,
      totalPotentialBumps_reducedNTP_eq_sum_crit S hfeas'] at hle_tot
    have hsum_eq : (∑ l : Fin S.N, potentialBumpsBy (reducedNTP S) s (critIdx S l)) =
        (∑ l : Fin S.N, potentialBumpsBy (reducedNTP S) s' (critIdx S l)) +
          potentialBumpsBy (reducedNTP S) s (critIdx S k) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
        ← Finset.add_sum_erase _ (fun l ↦ potentialBumpsBy (reducedNTP S) s' (critIdx S l))
          (Finset.mem_univ k), hbk', zero_add, add_comm]
      congr 1; exact Finset.sum_congr rfl fun l hl ↦ (hbl' l (Finset.ne_of_mem_erase hl)).symm
    omega

/-- When `S.W ≤ S.totalSum`, `blockSchedule S A'` is feasible for `reducedNTP S` if and only if
`S.W ≤ ∑ j ∈ A', S.a j`. -/
theorem isFeasibleSchedule_blockSchedule_iff (S : SubsetSumInstance) (hW : S.W ≤ S.totalSum)
    (A' : Finset (Fin S.N)) :
    IsFeasibleSchedule (reducedNTP S) (blockSchedule S A') ↔ S.W ≤ ∑ j ∈ A', S.a j := by
  rw [isFeasibleSchedule_iff_makespan_le, makespan_blockSchedule, minNBSMakespan_reducedNTP,
    reducedNTP_H]
  have hsub : ∑ j ∈ A', S.a j ≤ S.totalSum :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ A')
  exact ⟨fun ⟨_, hle⟩ ↦ by omega, fun hle ↦ ⟨respectsSeniority_blockSchedule S A', by omega⟩⟩

/-- When `S.W ≤ S.totalSum`, the full block schedule `blockSchedule S Finset.univ` (which notifies
every employee at time `0`) is feasible for `reducedNTP S`. -/
theorem isFeasibleSchedule_blockSchedule_univ (S : SubsetSumInstance) (hW : S.W ≤ S.totalSum) :
    IsFeasibleSchedule (reducedNTP S) (blockSchedule S Finset.univ) := by
  rw [isFeasibleSchedule_blockSchedule_iff S hW, ← S.totalSum_def]; exact hW

/-- When `S.W ≤ S.totalSum`, there exists a subset `A' ⊆ Fin S.N` whose block schedule
`blockSchedule S A'` is an optimal potential-bump schedule for `reducedNTP S`. -/
theorem exists_blockSchedule_isOptimalPotentialSchedule (S : SubsetSumInstance)
    (hW : S.W ≤ S.totalSum) :
    ∃ A' : Finset (Fin S.N), IsOptimalPotentialSchedule (reducedNTP S) (blockSchedule S A') := by
  have hfeas_univ := isFeasibleSchedule_blockSchedule_univ S hW
  have hr_le : ∀ i : Fin (reducedNTP S).M, (reducedNTP S).r i ≤ (reducedNTP S).H :=
    (exists_isFeasibleSchedule_iff (reducedNTP S)).mp ⟨_, hfeas_univ⟩
  obtain ⟨s, hs⟩ := exists_isOptimalPotentialSchedule (reducedNTP S) hr_le
  obtain ⟨hfeas, hmin⟩ := (isOptimalPotentialSchedule_iff (reducedNTP S) s).mp hs
  obtain ⟨hsen, hhor⟩ := (isFeasibleSchedule_iff (reducedNTP S) s).mp hfeas
  let A' : Finset (Fin S.N) := Finset.univ.filter
    fun k : Fin S.N ↦ potentialBumpsBy (reducedNTP S) s (critIdx S k) = S.a k
  have hbumps_eq : totalPotentialBumps (reducedNTP S) (blockSchedule S A') =
      totalPotentialBumps (reducedNTP S) s := by
    rw [totalPotentialBumps_blockSchedule, totalPotentialBumps_reducedNTP_eq_sum_crit S hfeas,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases potentialBumpsBy_crit_eq_or_zero_of_isOptimal S hs k with heq | hzero
    · simp only [heq, ↓reduceIte]
    · have hne : (0 : ℕ) ≠ S.a k := (S.a_pos k).ne
      simp only [hzero, hne, ↓reduceIte]
  have hle_crit : ∀ (m : ℕ) (hm : m ≤ S.N),
      blockSchedule S A' (critOrLastIdx S ⟨m, Nat.lt_succ_of_le hm⟩) ≤
        s (critOrLastIdx S ⟨m, Nat.lt_succ_of_le hm⟩) := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0 : critOrLastIdx S ⟨0, Nat.zero_lt_succ S.N⟩ = ⟨0, S.numEmployees_pos⟩ := by ext; simp
      rw [h0, blockSchedule_zero]; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      let k : Fin S.N := ⟨m, hm⟩
      have hprev : critOrLastIdx S ⟨m, Nat.lt_succ_of_le (le_of_lt hm)⟩ = critIdx S k :=
        critOrLastIdx_castSucc S k
      have ihk := ih (le_of_lt hm); rw [hprev] at ihk
      have hsucc_eq : (⟨m + 1, Nat.lt_succ_of_le hm⟩ : Fin (S.N + 1)) =
          ⟨k.val + 1, Nat.add_lt_add_right k.isLt 1⟩ := rfl
      rw [hsucc_eq, blockSchedule_critOrLastIdx_succ]
      by_cases hk : k ∈ A'
      · simp only [hk, ↓reduceIte, add_zero]
        refine ihk.trans ((respectsSeniority_iff s).mp hsen (critIdx S k) _ ?_)
        rw [← critOrLastIdx_castSucc]
        exact (strictMono_critOrLastIdx S).monotone (Fin.le_def.mpr (Nat.le_succ k.val))
      · simp only [hk, ↓reduceIte]
        have hzero : potentialBumpsBy (reducedNTP S) s (critIdx S k) = 0 :=
          (potentialBumpsBy_crit_eq_or_zero_of_isOptimal S hs k).resolve_left fun heq ↦
            hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, heq⟩)
        let i₁ : Fin S.numEmployees := ⟨(critIdx S k).val + 1, critIdx_succ_lt_numEmployees S k⟩
        have hi₁ : i₁ ∈ stableBlock S k := by
          rw [mem_stableBlock]; dsimp only [i₁]; have := S.a_pos k; omega
        have hnotBump : i₁ ∉ potentialBumpSet (reducedNTP S) s (critIdx S k) := by
          rw [potentialBumpsBy_apply, Finset.card_eq_zero] at hzero; simp [hzero]
        have hlt_i₁ : critIdx S k < i₁ := ((mem_stableBlock_iff_lt_critOrLastIdx S k i₁).mp hi₁).1
        have hge_resp : responseTime (reducedNTP S) s (critIdx S k) ≤
            responseTime (reducedNTP S) s i₁ := by
          by_contra! hlt_resp
          exact hnotBump ((mem_potentialBumpSet (reducedNTP S) s (critIdx S k) i₁).mpr
            ⟨hlt_i₁, hlt_resp⟩)
        rw [responseTime_apply, responseTime_apply, reducedNTP_r_critIdx,
          reducedNTP_r_stableBlock S hi₁, S.prefixSum_succ_fin] at hge_resp
        have hi₁_le := le_of_lt ((mem_stableBlock_iff_lt_critOrLastIdx S k i₁).mp hi₁).2
        have hsi₁ := (respectsSeniority_iff s).mp hsen i₁ _ hi₁_le
        omega
  have hlast_le : blockSchedule S A' (lastEmp S) ≤ s (lastEmp S) := by
    have hl : critOrLastIdx S ⟨S.N, Nat.lt_succ_of_le le_rfl⟩ = lastEmp S := critOrLastIdx_last S
    rw [← hl]; exact hle_crit S.N le_rfl
  have hmake_le : makespan (reducedNTP S) (blockSchedule S A') ≤ (reducedNTP S).H := by
    rw [makespan_reducedNTP_eq_last S (respectsSeniority_blockSchedule S A'), responseTime_apply]
    have hmake_s := (withinHorizon_iff_makespan_le (reducedNTP S) s).mp hhor
    rw [makespan_reducedNTP_eq_last S hsen, responseTime_apply] at hmake_s
    omega
  exact ⟨A', (isOptimalPotentialSchedule_iff (reducedNTP S) _).mpr
    ⟨(isFeasibleSchedule_iff_makespan_le (reducedNTP S) _).mpr
      ⟨respectsSeniority_blockSchedule S A', hmake_le⟩,
      fun s' hs' ↦ hbumps_eq ▸ hmin s' hs'⟩⟩

/-- When `S.W ≤ S.totalSum`, every optimal potential-bump schedule on `reducedNTP S` incurs at
least `S.W` potential bumps. -/
theorem target_le_totalPotentialBumps_of_isOptimal (S : SubsetSumInstance)
    (hW : S.W ≤ S.totalSum) {s : Fin (reducedNTP S).M → ℕ}
    (hs : IsOptimalPotentialSchedule (reducedNTP S) s) :
    S.W ≤ totalPotentialBumps (reducedNTP S) s := by
  obtain ⟨A', hoptA⟩ := exists_blockSchedule_isOptimalPotentialSchedule S hW
  obtain ⟨hfeasA, hminA⟩ := (isOptimalPotentialSchedule_iff (reducedNTP S) _).mp hoptA
  have hWA : S.W ≤ ∑ j ∈ A', S.a j := (isFeasibleSchedule_blockSchedule_iff S hW A').mp hfeasA
  have hle := hminA s ((isOptimalPotentialSchedule_iff (reducedNTP S) s).mp hs).1
  rw [totalPotentialBumps_blockSchedule] at hle
  exact hWA.trans hle

/-- When `S.W ≤ S.totalSum`, the minimum potential bumps of `reducedNTP S` is at least `S.W`. -/
theorem target_le_minPotentialBumps_reducedNTP (S : SubsetSumInstance) (hW : S.W ≤ S.totalSum) :
    S.W ≤ minPotentialBumps (reducedNTP S) := by
  obtain ⟨A', hoptA⟩ := exists_blockSchedule_isOptimalPotentialSchedule S hW
  obtain ⟨_, heq⟩ := (isOptimalPotentialSchedule_iff_eq_minPotentialBumps (reducedNTP S)
    ⟨_, isFeasibleSchedule_blockSchedule_univ S hW⟩ (blockSchedule S A')).mp hoptA
  exact heq ▸ target_le_totalPotentialBumps_of_isOptimal S hW hoptA

/-- When `S.W ≤ S.totalSum`, every feasible schedule on `reducedNTP S` incurs at least `S.W`
potential bumps. -/
theorem target_le_totalPotentialBumps_of_isFeasibleSchedule (S : SubsetSumInstance)
    (hW : S.W ≤ S.totalSum) {s : Fin (reducedNTP S).M → ℕ}
    (hs : IsFeasibleSchedule (reducedNTP S) s) :
    S.W ≤ totalPotentialBumps (reducedNTP S) s :=
  (target_le_minPotentialBumps_reducedNTP S hW).trans
    (minPotentialBumps_le_of_feasible (reducedNTP S) hs)

/-- Main Subset-Sum reduction theorem (value form): for `S.W ≤ S.totalSum`, the minimum potential
bumps of `reducedNTP S` equals `S.W` if and only if `S` admits a Subset-Sum solution. -/
theorem minPotentialBumps_reducedNTP_eq_iff_hasSolution (S : SubsetSumInstance)
    (hW : S.W ≤ S.totalSum) :
    minPotentialBumps (reducedNTP S) = S.W ↔ S.HasSolution := by
  have hfeas_ex : ∃ s, IsFeasibleSchedule (reducedNTP S) s :=
    ⟨_, isFeasibleSchedule_blockSchedule_univ S hW⟩
  constructor
  · intro hmin
    obtain ⟨A', hoptA⟩ := exists_blockSchedule_isOptimalPotentialSchedule S hW
    obtain ⟨_, heq⟩ := (isOptimalPotentialSchedule_iff_eq_minPotentialBumps (reducedNTP S)
      hfeas_ex (blockSchedule S A')).mp hoptA
    rw [totalPotentialBumps_blockSchedule, hmin] at heq
    exact ⟨A', heq⟩
  · rintro ⟨A', hsum⟩
    have hfeasA := (isFeasibleSchedule_blockSchedule_iff S hW A').mpr (le_of_eq hsum.symm)
    have hle := minPotentialBumps_le_of_feasible (reducedNTP S) hfeasA
    rw [totalPotentialBumps_blockSchedule, hsum] at hle
    exact le_antisymm hle (target_le_minPotentialBumps_reducedNTP S hW)

/-- Main Subset-Sum reduction theorem (optimal-schedule form): for `S.W ≤ S.totalSum`, there exists
an optimal potential-bump schedule on `reducedNTP S` with `S.W` potential bumps if and only if `S`
admits a Subset-Sum solution. -/
theorem exists_isOptimalPotentialSchedule_bumps_eq_iff_hasSolution (S : SubsetSumInstance)
    (hW : S.W ≤ S.totalSum) :
    (∃ s, IsOptimalPotentialSchedule (reducedNTP S) s ∧
      totalPotentialBumps (reducedNTP S) s = S.W) ↔ S.HasSolution := by
  have hfeas_ex : ∃ s, IsFeasibleSchedule (reducedNTP S) s :=
    ⟨_, isFeasibleSchedule_blockSchedule_univ S hW⟩
  rw [← minPotentialBumps_reducedNTP_eq_iff_hasSolution S hW]
  refine ⟨fun ⟨s, hopt, hval⟩ ↦ ?_, fun hmin ↦ ?_⟩
  · exact ((isOptimalPotentialSchedule_iff_eq_minPotentialBumps (reducedNTP S) hfeas_ex s).mp
      hopt).2.symm.trans hval
  · obtain ⟨A', hoptA⟩ := exists_blockSchedule_isOptimalPotentialSchedule S hW
    exact ⟨blockSchedule S A', hoptA, ((isOptimalPotentialSchedule_iff_eq_minPotentialBumps
      (reducedNTP S) hfeas_ex _).mp hoptA).2.trans hmin⟩

/-- Main Subset-Sum reduction theorem (decision-problem form): for `S.W ≤ S.totalSum`,
`reducedNTP S` admits a feasible schedule with at most `S.W` potential bumps if and only if `S`
admits a Subset-Sum solution. -/
theorem exists_isFeasibleSchedule_bumps_le_iff_hasSolution (S : SubsetSumInstance)
    (hW : S.W ≤ S.totalSum) :
    (∃ s, IsFeasibleSchedule (reducedNTP S) s ∧
      totalPotentialBumps (reducedNTP S) s ≤ S.W) ↔ S.HasSolution := by
  rw [← minPotentialBumps_reducedNTP_eq_iff_hasSolution S hW]
  refine ⟨fun ⟨s, hfeas, hle⟩ ↦ le_antisymm
    ((minPotentialBumps_le_of_feasible (reducedNTP S) hfeas).trans hle)
    (target_le_minPotentialBumps_reducedNTP S hW), fun hmin ↦ ?_⟩
  obtain ⟨A', hoptA⟩ := exists_blockSchedule_isOptimalPotentialSchedule S hW
  obtain ⟨hfeasA, heq⟩ := (isOptimalPotentialSchedule_iff_eq_minPotentialBumps (reducedNTP S)
    ⟨_, isFeasibleSchedule_blockSchedule_univ S hW⟩ (blockSchedule S A')).mp hoptA
  exact ⟨blockSchedule S A', hfeasA, le_of_eq (heq.trans hmin)⟩

/-! ### 6. Illustrative 16-Employee Reduction Benchmark -/

/-- Benchmark 3-item Subset-Sum instance with sizes `![1, 4, 7]` and target `W = 5`. -/
@[expose, reducible] def example2SubsetSum : SubsetSumInstance where
  N := 3
  a := ![1, 4, 7]
  W := 5
  a_pos := by decide
  W_pos := by decide

/-- Total item sum of `example2SubsetSum` is `12`. -/
theorem totalSum_example2SubsetSum : example2SubsetSum.totalSum = 12 := by decide

/-- `reducedNTP example2SubsetSum` has `16` employees. -/
theorem reducedNTP_example2SubsetSum_M : (reducedNTP example2SubsetSum).M = 16 := by decide

/-- `reducedNTP example2SubsetSum` has planning horizon `19`. -/
theorem reducedNTP_example2SubsetSum_H : (reducedNTP example2SubsetSum).H = 19 := by decide

/-- The minimum no-bump makespan of `reducedNTP example2SubsetSum` is `24`. -/
theorem minNBSMakespan_example2SubsetSum :
    minNBSMakespan (reducedNTP example2SubsetSum) = 24 := by
  rw [minNBSMakespan_reducedNTP, totalSum_example2SubsetSum]

/-- Response delay vector `[1, 0, 5, 1, 1, 1, 1, 12, 5, 5, 5, 5, 5, 5, 5, 12]` of
`reducedNTP example2SubsetSum`. -/
theorem ofFn_reducedNTP_example2SubsetSum_r :
    List.ofFn (reducedNTP example2SubsetSum).r =
      [1, 0, 5, 1, 1, 1, 1, 12, 5, 5, 5, 5, 5, 5, 5, 12] := by
  rw [ofFn_reducedNTP_r]; decide

/-- The block schedule `blockSchedule example2SubsetSum {0, 1}` incurs `5` potential bumps. -/
theorem totalPotentialBumps_example2_blockSchedule :
    totalPotentialBumps (reducedNTP example2SubsetSum)
      (blockSchedule example2SubsetSum {0, 1}) = 5 := by
  rw [totalPotentialBumps_blockSchedule]; decide

/-- The block schedule `blockSchedule example2SubsetSum {0, 1}` achieves makespan `19`. -/
theorem makespan_example2_blockSchedule :
    makespan (reducedNTP example2SubsetSum) (blockSchedule example2SubsetSum {0, 1}) = 19 := by
  rw [makespan_blockSchedule, minNBSMakespan_example2SubsetSum]; decide

/-- The block schedule `blockSchedule example2SubsetSum {0, 1}` is an optimal potential-bump
schedule for `reducedNTP example2SubsetSum`. -/
theorem isOptimalPotentialSchedule_example2_blockSchedule :
    IsOptimalPotentialSchedule (reducedNTP example2SubsetSum)
      (blockSchedule example2SubsetSum {0, 1}) := by
  have hW : example2SubsetSum.W ≤ example2SubsetSum.totalSum := by
    rw [totalSum_example2SubsetSum]; decide
  have hfeas : IsFeasibleSchedule (reducedNTP example2SubsetSum)
      (blockSchedule example2SubsetSum {0, 1}) := by
    rw [isFeasibleSchedule_blockSchedule_iff example2SubsetSum hW]; decide
  rw [isOptimalPotentialSchedule_iff]
  refine ⟨hfeas, fun s' hs' ↦ ?_⟩
  rw [totalPotentialBumps_example2_blockSchedule]
  exact target_le_totalPotentialBumps_of_isFeasibleSchedule example2SubsetSum hW hs'

end Papers.arxiv_2312_06139
