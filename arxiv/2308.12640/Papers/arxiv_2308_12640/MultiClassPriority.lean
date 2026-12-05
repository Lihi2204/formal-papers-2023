module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaaben Kouki, Melvin Drent, Collin Drent,
   Mohamed Zied Babai, "Dedicated maintenance and repair shop control for spare parts networks",
   arXiv:2308.12640v1, https://arxiv.org/abs/2308.12640. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_12640.MultiplePriority
public import Papers.arxiv_2308_12640.InfinitePriorityQBD

import Mathlib.Algebra.BigOperators.Fin

/-!
# Extension of Preemptive-Resume Priority Analysis to `J > 2` Classes

This module formalizes the `J > 2` priority class extension at the end of Section 4.2
(`Paper.tex:691-696`) of `arXiv:2308.12640v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Higher-Priority Aggregate Arrival Rate**: `aggregateHigherPriorityRate` (`Paper.tex:693`),
   formalizing `λ = ∑_{i < j} ∑_{n=0}^{S_i - 1} λ_i(n) P_i(n)` (with `λ_i(S_i) = 0`), together
   with nonnegativity and per-class upper-bound estimates. (The inner summation index is
   disambiguated from the outer class index `i`; see `README.md#formalization-notes`.)
2. **Three-Way Recursive Multi-Class Priority Approximation (`multiClassPriorityApproxProb`)**:
   - Class 1 (`j = 0`): exact `M_n/M/1/S_1` distribution `priorityClass1Prob`.
   - Class 2 (`j = 1`): exact two-class Bitran–Caldentey marginal `priorityClass2Prob` (Lemma 3).
   - Classes `2 ≤ j < J`: exact `S₁ = ∞` preemptive priority QBD Class-2 marginal
     `infPriorityClass2Prob` driven by the aggregated Poisson arrival rate `λ` (`Paper.tex:695`).
3. **Probability Normalization & Concrete Three-Class Witness**:
   `multiClassPriorityApproxProb_nonneg_and_sum` proves nonnegativity, strict positivity on
   `0 ≤ n ≤ S_j`, and unit sum over `Finset.range (S_j + 1)` for every class `j : Fin J` under
   stability (`λ < μ_r`); `multiClassPriorityApproxProb_threeClass_witness` verifies joint
   satisfiability on a concrete three-class network (`J = 3`).
-/

public section

namespace Papers.arxiv_2308_12640

open scoped BigOperators

/-! ### 1. Aggregate Arrival Rate of Higher-Priority Classes (`Paper.tex:693`) -/

/-- Aggregate arrival rate of all higher-priority classes `i < j` seen by class `j`.
Matches `Paper.tex:693` with the inner sum up to `S i - 1` (since `λ_i(S_i) = 0`). -/
def aggregateHigherPriorityRate (J : ℕ) (S : Fin J → ℕ) (lam : Fin J → ℕ → ℝ)
    (P : Fin J → ℕ → ℝ) (j : Fin J) : ℝ :=
  ∑ i ∈ Finset.univ.filter (· < j), ∑ n ∈ Finset.range (S i), lam i n * P i n

theorem aggregateHigherPriorityRate_def (J : ℕ) (S : Fin J → ℕ) (lam : Fin J → ℕ → ℝ)
    (P : Fin J → ℕ → ℝ) (j : Fin J) :
    aggregateHigherPriorityRate J S lam P j =
      ∑ i ∈ Finset.univ.filter (· < j), ∑ n ∈ Finset.range (S i), lam i n * P i n := by
  unfold aggregateHigherPriorityRate; rfl

@[simp, grind =]
theorem aggregateHigherPriorityRate_apply (J : ℕ) (S : Fin J → ℕ) (lam : Fin J → ℕ → ℝ)
    (P : Fin J → ℕ → ℝ) (j : Fin J) :
    aggregateHigherPriorityRate J S lam P j =
      ∑ i ∈ Finset.univ.filter (· < j), ∑ n ∈ Finset.range (S i), lam i n * P i n :=
  aggregateHigherPriorityRate_def J S lam P j

/-- Equivalence with the `Finset.range (S i + 1)` sum when `lam i (S i) = 0`. -/
theorem aggregateHigherPriorityRate_eq_sum_range_succ (J : ℕ) (S : Fin J → ℕ)
    (lam : Fin J → ℕ → ℝ) (P : Fin J → ℕ → ℝ) (hzero : ∀ i, lam i (S i) = 0) (j : Fin J) :
    aggregateHigherPriorityRate J S lam P j =
      ∑ i ∈ Finset.univ.filter (· < j), ∑ n ∈ Finset.range (S i + 1), lam i n * P i n := by
  rw [aggregateHigherPriorityRate_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_range_succ, hzero i, zero_mul, add_zero]

/-- Nonnegativity of `aggregateHigherPriorityRate` when rates and probabilities are nonnegative. -/
theorem aggregateHigherPriorityRate_nonneg (J : ℕ) (S : Fin J → ℕ) (lam : Fin J → ℕ → ℝ)
    (P : Fin J → ℕ → ℝ) (j : Fin J)
    (hlam : ∀ i < j, ∀ n < S i, 0 ≤ lam i n) (hP : ∀ i < j, ∀ n < S i, 0 ≤ P i n) :
    0 ≤ aggregateHigherPriorityRate J S lam P j := by
  rw [aggregateHigherPriorityRate_apply]
  refine Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun n hn ↦ ?_
  have hij : i < j := (Finset.mem_filter.mp hi).2
  have hnS : n < S i := Finset.mem_range.mp hn
  exact mul_nonneg (hlam i hij n hnS) (hP i hij n hnS)

/-- Upper bound on `aggregateHigherPriorityRate` from per-class arrival rate bounds `M i` and
sub-unit probability mass `∑ n < S i, P i n ≤ 1`. -/
theorem aggregateHigherPriorityRate_le_sum (J : ℕ) (S : Fin J → ℕ) (lam : Fin J → ℕ → ℝ)
    (P : Fin J → ℕ → ℝ) (M : Fin J → ℝ) (j : Fin J)
    (hM : ∀ i < j, 0 ≤ M i)
    (hlam : ∀ i < j, ∀ n < S i, 0 ≤ lam i n ∧ lam i n ≤ M i)
    (hP : ∀ i < j, ∀ n < S i, 0 ≤ P i n)
    (hPsum : ∀ i < j, ∑ n ∈ Finset.range (S i), P i n ≤ 1) :
    aggregateHigherPriorityRate J S lam P j ≤ ∑ i ∈ Finset.univ.filter (· < j), M i := by
  rw [aggregateHigherPriorityRate_apply]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hij : i < j := (Finset.mem_filter.mp hi).2
  calc
    ∑ n ∈ Finset.range (S i), lam i n * P i n
      ≤ ∑ n ∈ Finset.range (S i), M i * P i n :=
        Finset.sum_le_sum fun n hn ↦
          mul_le_mul_of_nonneg_right (hlam i hij n (Finset.mem_range.mp hn)).2
            (hP i hij n (Finset.mem_range.mp hn))
    _ = M i * ∑ n ∈ Finset.range (S i), P i n := (Finset.mul_sum _ _ _).symm
    _ ≤ M i * 1 := mul_le_mul_of_nonneg_left (hPsum i hij) (hM i hij)
    _ = M i := mul_one _

/-! ### 2. Three-Way Recursive `J`-Class Priority Approximation (`Paper.tex:691-696`) -/

private noncomputable def multiClassPriorityApproxAux (J : ℕ) (S : Fin J → ℕ)
    (lam : Fin J → ℕ → ℝ) (μr : ℝ) : ℕ → ℕ → ℝ
  | 0, n => if h : 0 < J then priorityClass1Prob (S ⟨0, h⟩) (lam ⟨0, h⟩) μr n else 0
  | 1, n =>
    if h : 1 < J then
      priorityClass2Prob (S ⟨0, by omega⟩) (S ⟨1, h⟩) (lam ⟨0, by omega⟩) (lam ⟨1, h⟩) μr n
    else 0
  | k + 2, n =>
    if h : k + 2 < J then
      let lam_agg :=
        ∑ i ∈ (Finset.range (k + 2)).attach,
          if hi : i.1 < J then
            ∑ m ∈ Finset.range (S ⟨i.1, hi⟩),
              lam ⟨i.1, hi⟩ m * multiClassPriorityApproxAux J S lam μr i.1 m
          else 0
      infPriorityClass2Prob (S ⟨k + 2, h⟩) lam_agg (lam ⟨k + 2, h⟩) μr n
    else 0
termination_by k _ => k
decreasing_by
  have := Finset.mem_range.mp i.2; omega

/-- Multi-class preemptive-resume priority steady-state probability approximation
`P_j(n)` for `j : Fin J` (`Paper.tex:691-696`):
- `j = 0` (`1`-indexed Class 1): exact `priorityClass1Prob`.
- `j = 1` (`1`-indexed Class 2): exact two-class `priorityClass2Prob` (Lemma 3).
- `2 ≤ j < J` (`1`-indexed Class `> 2`): `infPriorityClass2Prob` (`S₁ = ∞`) with constant Class-1
  arrival rate `aggregateHigherPriorityRate`. -/
noncomputable def multiClassPriorityApproxProb (J : ℕ) (S : Fin J → ℕ) (lam : Fin J → ℕ → ℝ)
    (μr : ℝ) (j : Fin J) (n : ℕ) : ℝ :=
  multiClassPriorityApproxAux J S lam μr j.1 n

private lemma multiClassPriorityApproxProb_def (J : ℕ) (S : Fin J → ℕ) (lam : Fin J → ℕ → ℝ)
    (μr : ℝ) (j : Fin J) (n : ℕ) :
    multiClassPriorityApproxProb J S lam μr j n =
      multiClassPriorityApproxAux J S lam μr j.1 n := by
  unfold multiClassPriorityApproxProb; rfl

/-- Class 1 (`j = 0`) uses the exact `M_n/M/1/S_1` formula `priorityClass1Prob`. -/
theorem multiClassPriorityApproxProb_zero (J : ℕ) (S : Fin J → ℕ) (lam : Fin J → ℕ → ℝ)
    (μr : ℝ) (h0 : 0 < J) (n : ℕ) :
    multiClassPriorityApproxProb J S lam μr ⟨0, h0⟩ n =
      priorityClass1Prob (S ⟨0, h0⟩) (lam ⟨0, h0⟩) μr n := by
  rw [multiClassPriorityApproxProb_def]; dsimp only
  rw [multiClassPriorityApproxAux]
  simp only [h0, ↓reduceDIte]

/-- Class 2 (`j = 1`) uses the exact two-class Bitran–Caldentey formula `priorityClass2Prob`. -/
theorem multiClassPriorityApproxProb_one (J : ℕ) (S : Fin J → ℕ) (lam : Fin J → ℕ → ℝ)
    (μr : ℝ) (h1 : 1 < J) (n : ℕ) :
    multiClassPriorityApproxProb J S lam μr ⟨1, h1⟩ n =
      priorityClass2Prob (S ⟨0, by omega⟩) (S ⟨1, h1⟩) (lam ⟨0, by omega⟩) (lam ⟨1, h1⟩) μr n := by
  rw [multiClassPriorityApproxProb_def]; dsimp only
  rw [multiClassPriorityApproxAux]
  simp only [h1, ↓reduceDIte]

/-- Classes `2 ≤ j < J` use the `S₁ = ∞` preemptive priority QBD marginal `infPriorityClass2Prob`
driven by `aggregateHigherPriorityRate` (`Paper.tex:695`). -/
theorem multiClassPriorityApproxProb_ge_two (J : ℕ) (S : Fin J → ℕ) (lam : Fin J → ℕ → ℝ)
    (μr : ℝ) {j : Fin J} (hj : 2 ≤ j.1) (n : ℕ) :
    multiClassPriorityApproxProb J S lam μr j n =
      infPriorityClass2Prob (S j)
        (aggregateHigherPriorityRate J S lam (multiClassPriorityApproxProb J S lam μr) j)
        (lam j) μr n := by
  obtain ⟨k, hk⟩ : ∃ k, j.1 = k + 2 := ⟨j.1 - 2, by omega⟩
  have hk_lt : k + 2 < J := hk ▸ j.2
  have hj_eq : j = ⟨k + 2, hk_lt⟩ := Fin.ext hk
  subst hj_eq
  rw [multiClassPriorityApproxProb_def]; dsimp only
  rw [multiClassPriorityApproxAux]
  simp only [hk_lt, ↓reduceDIte]
  congr 1
  rw [aggregateHigherPriorityRate_apply, Finset.sum_attach
    (Finset.range (k + 2)) (fun m ↦ if hm : m < J then
      ∑ r ∈ Finset.range (S ⟨m, hm⟩),
        lam ⟨m, hm⟩ r * multiClassPriorityApproxAux J S lam μr m r else 0)]
  refine Finset.sum_bij (fun m hm ↦ ⟨m, lt_trans (Finset.mem_range.mp hm) hk_lt⟩)
    (fun m hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩)
    (fun m₁ _ m₂ _ h ↦ congr_arg Fin.val h)
    (fun i hi ↦ ⟨i.1, Finset.mem_range.mpr (Finset.mem_filter.mp hi).2, Fin.ext rfl⟩)
    (fun m hm ↦ ?_)
  have hm_lt : m < J := lt_trans (Finset.mem_range.mp hm) hk_lt
  simp only [hm_lt, ↓reduceDIte]
  rfl

/-- Nonnegativity, strict positivity on `n ≤ S j`, and unit-sum normalization of
`multiClassPriorityApproxProb` for every class `j : Fin J` under stability of the
aggregated higher-priority arrival rate (`λ_agg < μ_r`). -/
theorem multiClassPriorityApproxProb_nonneg_and_sum (J : ℕ) (S : Fin J → ℕ)
    (lam : Fin J → ℕ → ℝ) (μr : ℝ)
    (hlam : ∀ j : Fin J, ∀ n < S j, 0 < lam j n) (hμ : 0 < μr)
    (hstab : ∀ j : Fin J, 2 ≤ j.1 →
      aggregateHigherPriorityRate J S lam (multiClassPriorityApproxProb J S lam μr) j < μr) :
    ∀ j : Fin J,
      (∀ n : ℕ, 0 ≤ multiClassPriorityApproxProb J S lam μr j n) ∧
      (∀ n ≤ S j, 0 < multiClassPriorityApproxProb J S lam μr j n) ∧
      (∑ n ∈ Finset.range (S j + 1), multiClassPriorityApproxProb J S lam μr j n = 1) := by
  have hmain : ∀ m : ℕ, ∀ hm : m < J,
      (∀ n : ℕ, 0 ≤ multiClassPriorityApproxProb J S lam μr ⟨m, hm⟩ n) ∧
      (∀ n ≤ S ⟨m, hm⟩, 0 < multiClassPriorityApproxProb J S lam μr ⟨m, hm⟩ n) ∧
      (∑ n ∈ Finset.range (S ⟨m, hm⟩ + 1),
        multiClassPriorityApproxProb J S lam μr ⟨m, hm⟩ n = 1) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      rcases m with _ | _ | k
      · refine ⟨fun n ↦ ?_, fun n hn ↦ ?_, ?_⟩
        · rw [multiClassPriorityApproxProb_zero]
          exact priorityClass1Prob_nonneg (S ⟨0, hm⟩) (fun r hr ↦ (hlam ⟨0, hm⟩ r hr).le) hμ.le n
        · rw [multiClassPriorityApproxProb_zero]
          exact priorityClass1Prob_pos (hlam ⟨0, hm⟩) hμ hn
        · simp_rw [multiClassPriorityApproxProb_zero J S lam μr hm]
          rw [← Fin.sum_univ_eq_sum_range
            (fun n ↦ priorityClass1Prob (S ⟨0, hm⟩) (lam ⟨0, hm⟩) μr n)]
          exact sum_priorityClass1Prob (S ⟨0, hm⟩) (fun r hr ↦ (hlam ⟨0, hm⟩ r hr).le) hμ.le
      · let j0 : Fin J := ⟨0, by omega⟩
        let j1 : Fin J := ⟨1, hm⟩
        refine ⟨fun n ↦ ?_, fun n hn ↦ ?_, ?_⟩
        · rw [multiClassPriorityApproxProb_one J S lam μr hm n, priorityClass2Prob_apply]
          split_ifs with hnS
          · have hcol := sum_priorityJointProb_fst_eq_class2 (S j0) (S j1) (lam j0) (lam j1) μr
              ⟨n, Nat.lt_succ_of_le hnS⟩
            rw [priorityClass2Prob_apply, ite_eq_left_iff.mpr fun h ↦ absurd hnS h] at hcol
            rw [← hcol]
            exact Finset.sum_nonneg fun i _ ↦
              (priorityJointProb_pos (S j0) (S j1) (lam j0) (lam j1) μr (hlam j0) (hlam j1) hμ
                (i, ⟨n, Nat.lt_succ_of_le hnS⟩)).le
          · exact le_rfl
        · rw [multiClassPriorityApproxProb_one J S lam μr hm n]
          have hcol := sum_priorityJointProb_fst_eq_class2 (S j0) (S j1) (lam j0) (lam j1) μr
            ⟨n, Nat.lt_succ_of_le hn⟩
          rw [← hcol]
          exact Finset.sum_pos (fun i _ ↦ priorityJointProb_pos (S j0) (S j1) (lam j0) (lam j1)
            μr (hlam j0) (hlam j1) hμ (i, ⟨n, Nat.lt_succ_of_le hn⟩)) ⟨0, Finset.mem_univ 0⟩
        · simp_rw [multiClassPriorityApproxProb_one J S lam μr hm]
          rw [← Fin.sum_univ_eq_sum_range
            (fun n ↦ priorityClass2Prob (S j0) (S j1) (lam j0) (lam j1) μr n)]
          have hcongr : ∑ n : Fin (S j1 + 1),
              priorityClass2Prob (S j0) (S j1) (lam j0) (lam j1) μr n.1 =
              ∑ s : Fin (S j0 + 1) × Fin (S j1 + 1),
                priorityJointProb (S j0) (S j1) (lam j0) (lam j1) μr s := by
            rw [Fintype.sum_prod_type, Finset.sum_comm]
            exact Finset.sum_congr rfl fun n _ ↦
              (sum_priorityJointProb_fst_eq_class2 (S j0) (S j1) (lam j0) (lam j1) μr n).symm
          rw [hcongr]
          exact sum_priorityJointProb (S j0) (S j1) (lam j0) (lam j1) μr (hlam j0) (hlam j1) hμ
      · let jk : Fin J := ⟨k + 2, hm⟩
        have hagg_nonneg : 0 ≤ aggregateHigherPriorityRate J S lam
            (multiClassPriorityApproxProb J S lam μr) jk := by
          refine aggregateHigherPriorityRate_nonneg J S lam
            (multiClassPriorityApproxProb J S lam μr) jk
            (fun i _ n hn ↦ (hlam i n hn).le) (fun i hij n _ ↦ ?_)
          have hi_lt : i.1 < k + 2 := hij
          exact (ih i.1 hi_lt i.2).1 n
        have hjk2 : 2 ≤ jk.1 := by dsimp [jk]; omega
        have hagg_lt := hstab jk hjk2
        refine ⟨fun n ↦ ?_, fun n hn ↦ ?_, ?_⟩
        · rw [multiClassPriorityApproxProb_ge_two J S lam μr hjk2]
          exact infPriorityClass2Prob_nonneg (S jk) hagg_nonneg hagg_lt (hlam jk) n
        · rw [multiClassPriorityApproxProb_ge_two J S lam μr hjk2]
          exact infPriorityClass2Prob_pos (S jk) hagg_nonneg hagg_lt (hlam jk) hn
        · change ∑ n ∈ Finset.range (S jk + 1), multiClassPriorityApproxProb J S lam μr jk n = 1
          simp_rw [multiClassPriorityApproxProb_ge_two J S lam μr hjk2]
          exact sum_infPriorityClass2Prob (S jk) hagg_nonneg hagg_lt (hlam jk)
  intro j
  simpa [Fin.eta] using hmain j.1 j.2

/-- Unit-sum normalization of `multiClassPriorityApproxProb` for every class `j : Fin J`. -/
theorem sum_multiClassPriorityApproxProb (J : ℕ) (S : Fin J → ℕ) (lam : Fin J → ℕ → ℝ)
    (μr : ℝ) (hlam : ∀ j : Fin J, ∀ n < S j, 0 < lam j n) (hμ : 0 < μr)
    (hstab : ∀ j : Fin J, 2 ≤ j.1 →
      aggregateHigherPriorityRate J S lam (multiClassPriorityApproxProb J S lam μr) j < μr)
    (j : Fin J) :
    ∑ n ∈ Finset.range (S j + 1), multiClassPriorityApproxProb J S lam μr j n = 1 :=
  (multiClassPriorityApproxProb_nonneg_and_sum J S lam μr hlam hμ hstab j).2.2

/-- Nonnegativity of `multiClassPriorityApproxProb` for every class `j : Fin J` and `n : ℕ`. -/
theorem multiClassPriorityApproxProb_nonneg (J : ℕ) (S : Fin J → ℕ) (lam : Fin J → ℕ → ℝ)
    (μr : ℝ) (hlam : ∀ j : Fin J, ∀ n < S j, 0 < lam j n) (hμ : 0 < μr)
    (hstab : ∀ j : Fin J, 2 ≤ j.1 →
      aggregateHigherPriorityRate J S lam (multiClassPriorityApproxProb J S lam μr) j < μr)
    (j : Fin J) (n : ℕ) :
    0 ≤ multiClassPriorityApproxProb J S lam μr j n :=
  (multiClassPriorityApproxProb_nonneg_and_sum J S lam μr hlam hμ hstab j).1 n

/-- Concrete three-class witness (`J = 3`, `S = ![1, 1, 1]`, `λ = ![1/4, 1/4, 1/2]`, `μ_r = 2`)
verifying joint satisfiability of the stability condition and positivity/unit-sum across all
three priority regimes (`j = 0`, `j = 1`, `j = 2`). -/
theorem multiClassPriorityApproxProb_threeClass_witness :
    let S : Fin 3 → ℕ := ![1, 1, 1]
    let lam : Fin 3 → ℕ → ℝ := ![fun _ ↦ 1 / 4, fun _ ↦ 1 / 4, fun _ ↦ 1 / 2]
    let μr : ℝ := 2
    (∀ j : Fin 3, 2 ≤ j.1 →
      aggregateHigherPriorityRate 3 S lam (multiClassPriorityApproxProb 3 S lam μr) j < μr) ∧
    (∀ j : Fin 3, ∀ n ≤ S j, 0 < multiClassPriorityApproxProb 3 S lam μr j n) ∧
    (∀ j : Fin 3,
      ∑ n ∈ Finset.range (S j + 1), multiClassPriorityApproxProb 3 S lam μr j n = 1) := by
  intro S lam μr
  have hlam : ∀ j : Fin 3, ∀ n < S j, 0 < lam j n := by
    intro j n _
    fin_cases j <;> norm_num [lam]
  have hμ : (0 : ℝ) < μr := by norm_num [μr]
  have h01 : ∀ m : ℕ, ∀ hm : m < 2,
      (∀ n : ℕ, 0 ≤ multiClassPriorityApproxProb 3 S lam μr ⟨m, by omega⟩ n) ∧
      (∑ n ∈ Finset.range (S ⟨m, by omega⟩ + 1),
        multiClassPriorityApproxProb 3 S lam μr ⟨m, by omega⟩ n = 1) := by
    intro m hm
    rcases m with _ | _ | m
    · refine ⟨fun n ↦ ?_, ?_⟩
      · rw [multiClassPriorityApproxProb_zero]
        exact priorityClass1Prob_nonneg _ (fun r hr ↦ (hlam _ r hr).le) hμ.le n
      · simp_rw [multiClassPriorityApproxProb_zero 3 S lam μr (by omega : 0 < 3)]
        rw [← Fin.sum_univ_eq_sum_range]
        exact sum_priorityClass1Prob _ (fun r hr ↦ (hlam _ r hr).le) hμ.le
    · refine ⟨fun n ↦ ?_, ?_⟩
      · rw [multiClassPriorityApproxProb_one 3 S lam μr (by omega : 1 < 3) n,
          priorityClass2Prob_apply]
        split_ifs with hnS
        · have hcol := sum_priorityJointProb_fst_eq_class2 (S ⟨0, by omega⟩) (S ⟨1, by omega⟩)
            (lam ⟨0, by omega⟩) (lam ⟨1, by omega⟩) μr ⟨n, Nat.lt_succ_of_le hnS⟩
          rw [priorityClass2Prob_apply, ite_eq_left_iff.mpr fun h ↦ absurd hnS h] at hcol
          rw [← hcol]
          exact Finset.sum_nonneg fun i _ ↦
            (priorityJointProb_pos _ _ _ _ μr (hlam _) (hlam _) hμ
              (i, ⟨n, Nat.lt_succ_of_le hnS⟩)).le
        · exact le_rfl
      · simp_rw [multiClassPriorityApproxProb_one 3 S lam μr (by omega : 1 < 3)]
        rw [← Fin.sum_univ_eq_sum_range]
        have hcongr : ∑ n : Fin (S ⟨1, by omega⟩ + 1),
            priorityClass2Prob (S ⟨0, by omega⟩) (S ⟨1, by omega⟩)
              (lam ⟨0, by omega⟩) (lam ⟨1, by omega⟩) μr n.1 =
            ∑ s : Fin (S ⟨0, by omega⟩ + 1) × Fin (S ⟨1, by omega⟩ + 1),
              priorityJointProb (S ⟨0, by omega⟩) (S ⟨1, by omega⟩)
                (lam ⟨0, by omega⟩) (lam ⟨1, by omega⟩) μr s := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          exact Finset.sum_congr rfl fun n _ ↦
            (sum_priorityJointProb_fst_eq_class2 _ _ _ _ μr n).symm
        rw [hcongr]
        exact sum_priorityJointProb _ _ _ _ μr (hlam _) (hlam _) hμ
    · omega
  have hstab : ∀ j : Fin 3, 2 ≤ j.1 →
      aggregateHigherPriorityRate 3 S lam (multiClassPriorityApproxProb 3 S lam μr) j < μr := by
    intro j hj
    fin_cases j
    · simp at hj
    · simp at hj
    · have hle := aggregateHigherPriorityRate_le_sum 3 S lam
        (multiClassPriorityApproxProb 3 S lam μr) (![1 / 4, 1 / 4, 1 / 2]) 2
        (fun i _ ↦ by fin_cases i <;> norm_num)
        (fun i _ n _ ↦ by fin_cases i <;> norm_num [lam])
        (fun i hij n _ ↦ (h01 i.1 hij).1 n)
        (fun i hij ↦ by
          have hsum1 := (h01 i.1 hij).2
          rw [Finset.sum_range_succ] at hsum1
          have hp_last := (h01 i.1 hij).1 (S ⟨i.1, by omega⟩)
          linarith)
      have hsum_bound : ∑ i ∈ Finset.univ.filter (· < (2 : Fin 3)),
          (![1 / 4, 1 / 4, 1 / 2] : Fin 3 → ℝ) i < μr := by
        rw [Finset.sum_filter, Fin.sum_univ_three]
        simp only [Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two,
          Nat.zero_lt_succ, Nat.one_lt_two, lt_self_iff_false, ↓reduceIte, add_zero]
        norm_num [μr]
      exact lt_of_le_of_lt hle hsum_bound
  have hall := multiClassPriorityApproxProb_nonneg_and_sum 3 S lam μr hlam hμ hstab
  exact ⟨hstab, fun j n hn ↦ (hall j).2.1 n hn, fun j ↦ (hall j).2.2⟩

end Papers.arxiv_2308_12640

end
