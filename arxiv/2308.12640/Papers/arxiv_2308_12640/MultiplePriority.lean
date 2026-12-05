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

public import Papers.arxiv_2308_12640.PriorityGenerator

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Preemptive-Resume Priority Repair Shop Stationary Analysis and Multiple Classes

This module continues the formalization of Section 4.2 ("Repairing under a priority
discipline") of `arXiv:2308.12640v1` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Lemma 3 (Bitran–Caldentey 2002) Recursive Solution & Stationarity**: recursive vectors
   `bitranVecC`, joint stationary distribution `priorityJointProb`, exact CTMC stationarity
   `priorityJointProb_vecMul_generator`, uniqueness among unit-sum stationary vectors, and Class-1 /
   Class-2 marginals (`priorityClass1Prob`, `priorityClass2Prob`).
2. **Genuine-Carrier Counterexamples for Lemma 3 Typos**:
   `priorityClass1_lower_limit_one_counterexample` (`Paper.tex:659`) and
   `bitranDiag_i_pos_typo_counterexample` (`Paper.tex:683`).

The extension to `J > 2` priority classes via the `S₁ = ∞` preemptive priority QBD is
formalized in `Papers.arxiv_2308_12640.MultiClassPriority`.

## Formalization Notes

* `Paper.tex:659`: the displayed normalizing sum for `P₁(0)` starts at `n = 1`
  instead of `n = 0` and uses exponent `k` instead of `n`, omitting the `n = 0` term `1`.
* `Paper.tex:663`: the displayed `P₂(n)` uses `C_k` and index `n`
  inconsistently (formalized consistently as `P₂(k) = eC_k / ∑ m, eC_m`).
* `Paper.tex:683`: the second case of `a_{i, j}` writes
  `λ₁(0) + λ₂(j) + μ_r` for `i, j > 0` instead of `i = 0, j > 0`.
-/

public section

namespace Papers.arxiv_2308_12640

open scoped Matrix BigOperators


/-- Bitran–Caldentey recursive vector sequence `C_k` for `k ≥ 0`:
`C_0 = bitranNullVecC0` and `C_{k+1} = λ₂(k) • B_{k+1}⁻¹ *ᵥ C_k`. -/
noncomputable def bitranVecC (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ) :
    ℕ → Fin (S₁ + 1) → ℝ
  | 0 => bitranNullVecC0 S₁ S₂ lam₁ lam₂ μr
  | k + 1 =>
    effRate S₂ lam₂ k •
      ((bitranMatrixB S₁ S₂ lam₁ lam₂ μr (k + 1))⁻¹ *ᵥ bitranVecC S₁ S₂ lam₁ lam₂ μr k)

theorem bitranVecC_zero (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ) :
    bitranVecC S₁ S₂ lam₁ lam₂ μr 0 = bitranNullVecC0 S₁ S₂ lam₁ lam₂ μr := by
  rw [bitranVecC]

theorem bitranVecC_succ (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ) (k : ℕ) :
    bitranVecC S₁ S₂ lam₁ lam₂ μr (k + 1) =
      effRate S₂ lam₂ k •
        ((bitranMatrixB S₁ S₂ lam₁ lam₂ μr (k + 1))⁻¹ *ᵥ bitranVecC S₁ S₂ lam₁ lam₂ μr k) := by
  rw [bitranVecC]

/-- Fundamental recursion `B_{k+1} *ᵥ C_{k+1} = λ₂(k) • C_k` for `k < S₂`. -/
theorem bitranMatrixB_mulVec_bitranVecC_succ (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ)
    (h₁ : ∀ i < S₁, 0 < lam₁ i) (h₂ : ∀ k ≤ S₂, 0 ≤ effRate S₂ lam₂ k) (hμ : 0 < μr)
    (k : ℕ) (hk : k < S₂) :
    bitranMatrixB S₁ S₂ lam₁ lam₂ μr (k + 1) *ᵥ bitranVecC S₁ S₂ lam₁ lam₂ μr (k + 1) =
      effRate S₂ lam₂ k • bitranVecC S₁ S₂ lam₁ lam₂ μr k := by
  have hdet : IsUnit (bitranMatrixB S₁ S₂ lam₁ lam₂ μr (k + 1)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_bitranMatrixB S₁ S₂ lam₁ lam₂ μr (Nat.succ_pos k) h₁ (h₂ (k + 1) hk) hμ)
  rw [bitranVecC_succ, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Strict positivity of `C_k` for all `k ≤ S₂`. -/
theorem bitranVecC_pos (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ)
    (h₁ : ∀ i < S₁, 0 < lam₁ i) (h₂ : ∀ k < S₂, 0 < lam₂ k) (hμ : 0 < μr) :
    ∀ k ≤ S₂, ∀ i : Fin (S₁ + 1), 0 < bitranVecC S₁ S₂ lam₁ lam₂ μr k i := by
  intro k
  induction k with
  | zero =>
    intro _ i; rw [bitranVecC_zero]
    exact bitranNullVecC0_pos S₁ S₂ lam₁ lam₂ μr h₁
      (effRate_nonneg (fun m hm ↦ (h₂ m hm).le) 0) hμ i
  | succ k ih =>
    intro hk i
    have hk_lt : k < S₂ := Nat.lt_of_succ_le hk
    rw [bitranVecC_succ, Pi.smul_apply, smul_eq_mul]
    exact mul_pos (effRate_pos h₂ hk_lt)
      (bitranMatrixB_inv_mulVec_pos_of_pos S₁ S₂ lam₁ lam₂ μr (Nat.succ_pos k) h₁
        (effRate_nonneg (fun m hm ↦ (h₂ m hm).le) (k + 1)) hμ (ih hk_lt.le) i)

/-- Column-sum cut-balance identity: `μ_r * C_{k+1}(0) = λ₂(k) * ∑_i C_k(i)` for `k < S₂`. -/
theorem mul_bitranVecC_zero_eq (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ)
    (h₁ : ∀ i < S₁, 0 < lam₁ i) (h₂ : ∀ k < S₂, 0 < lam₂ k) (hμ : 0 < μr)
    (k : ℕ) (hk : k < S₂) :
    μr * bitranVecC S₁ S₂ lam₁ lam₂ μr (k + 1) 0 =
      effRate S₂ lam₂ k * (onesVec S₁ ⬝ᵥ bitranVecC S₁ S₂ lam₁ lam₂ μr k) := by
  have hdot := congr_arg (onesVec S₁ ⬝ᵥ ·)
    (bitranMatrixB_mulVec_bitranVecC_succ S₁ S₂ lam₁ lam₂ μr h₁
      (fun m _ ↦ effRate_nonneg (fun j hj ↦ (h₂ j hj).le) m) hμ k hk)
  rwa [Matrix.dotProduct_mulVec, onesVec_vecMul_bitranMatrixB,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)),
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    firstBasisVec_dotProduct] at hdot

/-- Joint steady-state distribution of `(i, k) : Fin (S₁ + 1) × Fin (S₂ + 1)` for the two-class
preemptive-resume `M_n/M/1` repair shop. -/
noncomputable def priorityJointProb (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ)
    (s : Fin (S₁ + 1) × Fin (S₂ + 1)) : ℝ :=
  bitranVecC S₁ S₂ lam₁ lam₂ μr s.2.1 s.1 /
    ∑ m ∈ Finset.range (S₂ + 1), (onesVec S₁ ⬝ᵥ bitranVecC S₁ S₂ lam₁ lam₂ μr m)

theorem priorityJointProb_def (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ)
    (s : Fin (S₁ + 1) × Fin (S₂ + 1)) :
    priorityJointProb S₁ S₂ lam₁ lam₂ μr s =
      bitranVecC S₁ S₂ lam₁ lam₂ μr s.2.1 s.1 /
        ∑ m ∈ Finset.range (S₂ + 1), (onesVec S₁ ⬝ᵥ bitranVecC S₁ S₂ lam₁ lam₂ μr m) := by
  unfold priorityJointProb; rfl

@[simp, grind =]
theorem priorityJointProb_apply (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ)
    (s : Fin (S₁ + 1) × Fin (S₂ + 1)) :
    priorityJointProb S₁ S₂ lam₁ lam₂ μr s =
      bitranVecC S₁ S₂ lam₁ lam₂ μr s.2.1 s.1 /
        ∑ m ∈ Finset.range (S₂ + 1), (onesVec S₁ ⬝ᵥ bitranVecC S₁ S₂ lam₁ lam₂ μr m) :=
  priorityJointProb_def S₁ S₂ lam₁ lam₂ μr s

/-- Exact Class-2 marginal steady-state probability `P₂(k)` (`0 ≤ k ≤ S₂`). -/
noncomputable def priorityClass2Prob (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ)
    (k : ℕ) : ℝ :=
  if k ≤ S₂ then
    (onesVec S₁ ⬝ᵥ bitranVecC S₁ S₂ lam₁ lam₂ μr k) /
      ∑ m ∈ Finset.range (S₂ + 1), (onesVec S₁ ⬝ᵥ bitranVecC S₁ S₂ lam₁ lam₂ μr m)
  else 0

theorem priorityClass2Prob_def (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ) (k : ℕ) :
    priorityClass2Prob S₁ S₂ lam₁ lam₂ μr k =
      if k ≤ S₂ then
        (onesVec S₁ ⬝ᵥ bitranVecC S₁ S₂ lam₁ lam₂ μr k) /
          ∑ m ∈ Finset.range (S₂ + 1), (onesVec S₁ ⬝ᵥ bitranVecC S₁ S₂ lam₁ lam₂ μr m)
      else 0 := by
  unfold priorityClass2Prob; rfl

@[simp, grind =]
theorem priorityClass2Prob_apply (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ) (k : ℕ) :
    priorityClass2Prob S₁ S₂ lam₁ lam₂ μr k =
      if k ≤ S₂ then
        (onesVec S₁ ⬝ᵥ bitranVecC S₁ S₂ lam₁ lam₂ μr k) /
          ∑ m ∈ Finset.range (S₂ + 1), (onesVec S₁ ⬝ᵥ bitranVecC S₁ S₂ lam₁ lam₂ μr m)
      else 0 :=
  priorityClass2Prob_def S₁ S₂ lam₁ lam₂ μr k

private lemma bitranNorm_pos (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ)
    (h₁ : ∀ i < S₁, 0 < lam₁ i) (h₂ : ∀ k < S₂, 0 < lam₂ k) (hμ : 0 < μr) :
    0 < ∑ m ∈ Finset.range (S₂ + 1), (onesVec S₁ ⬝ᵥ bitranVecC S₁ S₂ lam₁ lam₂ μr m) := by
  refine Finset.sum_pos (fun m hm ↦ Finset.sum_pos (fun i _ ↦ ?_) ⟨0, Finset.mem_univ 0⟩)
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos S₂)⟩
  rw [onesVec_apply, one_mul]
  exact bitranVecC_pos S₁ S₂ lam₁ lam₂ μr h₁ h₂ hμ m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) i

/-- Every joint probability `priorityJointProb ... s` is strictly positive. -/
theorem priorityJointProb_pos (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ)
    (h₁ : ∀ i < S₁, 0 < lam₁ i) (h₂ : ∀ k < S₂, 0 < lam₂ k) (hμ : 0 < μr)
    (s : Fin (S₁ + 1) × Fin (S₂ + 1)) :
    0 < priorityJointProb S₁ S₂ lam₁ lam₂ μr s := by
  rw [priorityJointProb_apply]
  exact div_pos (bitranVecC_pos S₁ S₂ lam₁ lam₂ μr h₁ h₂ hμ s.2.1 (Nat.lt_succ_iff.mp s.2.2) s.1)
    (bitranNorm_pos S₁ S₂ lam₁ lam₂ μr h₁ h₂ hμ)

/-- The joint probabilities `priorityJointProb` sum to `1`. -/
theorem sum_priorityJointProb (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ)
    (h₁ : ∀ i < S₁, 0 < lam₁ i) (h₂ : ∀ k < S₂, 0 < lam₂ k) (hμ : 0 < μr) :
    ∑ s : Fin (S₁ + 1) × Fin (S₂ + 1), priorityJointProb S₁ S₂ lam₁ lam₂ μr s = 1 := by
  have hnorm_pos := bitranNorm_pos S₁ S₂ lam₁ lam₂ μr h₁ h₂ hμ
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hcol : ∀ k : Fin (S₂ + 1),
      ∑ i : Fin (S₁ + 1), priorityJointProb S₁ S₂ lam₁ lam₂ μr (i, k) =
        (onesVec S₁ ⬝ᵥ bitranVecC S₁ S₂ lam₁ lam₂ μr k.1) /
          ∑ m ∈ Finset.range (S₂ + 1), (onesVec S₁ ⬝ᵥ bitranVecC S₁ S₂ lam₁ lam₂ μr m) := by
    intro k
    simp only [priorityJointProb_apply, ← Finset.sum_div, dotProduct, onesVec_apply, one_mul]
  simp_rw [hcol, ← Finset.sum_div, Fin.sum_univ_eq_sum_range
    (fun k ↦ onesVec S₁ ⬝ᵥ bitranVecC S₁ S₂ lam₁ lam₂ μr k)]
  exact div_self hnorm_pos.ne'

private lemma sum_ite_of_false {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (f : α → ℝ) (hp : ∀ y, ¬ p y) :
    ∑ y : α, (if p y then f y else 0) = 0 :=
  Finset.sum_eq_zero fun y _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hp y)

private lemma sum_prod_ite_eq_of {α β : Type*} [Fintype α] [Fintype β]
    (x : α × β) (p : α × β → Prop) [DecidablePred p] (f : α × β → ℝ) (hp : ∀ s, p s ↔ s = x) :
    ∑ s : α × β, (if p s then f s else 0) = f x :=
  sum_ite_of_eq x p f hp

private lemma neg_vecMul_preemptiveTwoClassGenerator_apply (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ)
    (p : Fin (S₁ + 1) × Fin (S₂ + 1) → ℝ) (j : Fin (S₁ + 1)) (l : Fin (S₂ + 1)) :
    -(p ᵥ* preemptiveTwoClassGenerator S₁ S₂ lam₁ lam₂ μr) (j, l) =
      (bitranMatrixA S₁ S₂ lam₁ lam₂ μr l.1 *ᵥ (fun i ↦ p (i, l))) j -
        (if _ : 0 < l.1 then
          effRate S₂ lam₂ (l.1 - 1) * p (j, ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) l.2⟩)
        else 0) -
        (if h : j.1 = 0 ∧ l.1 < S₂ then
          μr * p ((0 : Fin (S₁ + 1)), ⟨l.1 + 1, Nat.lt_succ_of_le h.2⟩)
        else 0) := by
  let q := preemptiveTwoClassOffDiag S₁ S₂ lam₁ lam₂ μr
  have hdiag_q : q (j, l) (j, l) = 0 := by simp [q, preemptiveTwoClassOffDiag_apply]
  have hQ_col : -(p ᵥ* preemptiveTwoClassGenerator S₁ S₂ lam₁ lam₂ μr) (j, l) =
      p (j, l) * ∑ t, q (j, l) t - ∑ s, p s * q s (j, l) := by
    rw [Matrix.vecMul_apply_eq_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (j, l)),
      preemptiveTwoClassGenerator_apply, ProbabilityTheory.jumpRateMatrix_diag]
    have hoff : ∑ s ∈ Finset.univ.erase (j, l),
        p s * preemptiveTwoClassGenerator S₁ S₂ lam₁ lam₂ μr s (j, l) =
        ∑ s ∈ Finset.univ.erase (j, l), p s * q s (j, l) :=
      Finset.sum_congr rfl fun s hs ↦ by
        rw [preemptiveTwoClassGenerator_apply,
          ProbabilityTheory.jumpRateMatrix_of_ne _ (Finset.ne_of_mem_erase hs)]
    have h1 := Finset.add_sum_erase Finset.univ (fun t ↦ q (j, l) t) (Finset.mem_univ (j, l))
    have h2 := Finset.add_sum_erase Finset.univ (fun s ↦ p s * q s (j, l))
      (Finset.mem_univ (j, l))
    rw [hdiag_q, zero_add] at h1; rw [hdiag_q, mul_zero, zero_add] at h2
    rw [hoff, h1, h2]; ring
  have hq_split : ∀ s t : Fin (S₁ + 1) × Fin (S₂ + 1),
      q s t =
        (if t.1.1 = s.1.1 + 1 ∧ t.2 = s.2 then effRate S₁ lam₁ s.1.1 else 0) +
        (if t.1 = s.1 ∧ t.2.1 = s.2.1 + 1 then effRate S₂ lam₂ s.2.1 else 0) +
        (if s.1.1 = t.1.1 + 1 ∧ t.2 = s.2 then μr else 0) +
        (if s.1.1 = 0 ∧ t.1.1 = 0 ∧ s.2.1 = t.2.1 + 1 then μr else 0) := by
    intro s t; change preemptiveTwoClassOffDiag S₁ S₂ lam₁ lam₂ μr s t = _
    rw [preemptiveTwoClassOffDiag_apply]
    by_cases h1 : t.1.1 = s.1.1 + 1 ∧ t.2 = s.2
    · have h2 : ¬ (t.1 = s.1 ∧ t.2.1 = s.2.1 + 1) := fun h ↦ by
        have := congr_arg Fin.val h.1; omega
      have h3 : ¬ (s.1.1 = t.1.1 + 1 ∧ t.2 = s.2) := fun h ↦ by omega
      have h4 : ¬ (s.1.1 = 0 ∧ t.1.1 = 0 ∧ s.2.1 = t.2.1 + 1) := fun h ↦ by omega
      simp only [eq_true h1, eq_false h2, eq_false h3, eq_false h4, ↓reduceIte, add_zero]
    · by_cases h2 : t.1 = s.1 ∧ t.2.1 = s.2.1 + 1
      · have h3 : ¬ (s.1.1 = t.1.1 + 1 ∧ t.2 = s.2) := fun h ↦ by
          have := congr_arg Fin.val h2.1; omega
        have h4 : ¬ (s.1.1 = 0 ∧ t.1.1 = 0 ∧ s.2.1 = t.2.1 + 1) := fun h ↦ by omega
        simp only [eq_false h1, eq_true h2, eq_false h3, eq_false h4, ↓reduceIte, add_zero,
          zero_add]
      · by_cases h3 : s.1.1 = t.1.1 + 1 ∧ t.2 = s.2
        · have h4 : ¬ (s.1.1 = 0 ∧ t.1.1 = 0 ∧ s.2.1 = t.2.1 + 1) := fun h ↦ by omega
          simp only [eq_false h1, eq_false h2, eq_true h3, eq_false h4, ↓reduceIte, add_zero,
            zero_add]
        · by_cases h4 : s.1.1 = 0 ∧ t.1.1 = 0 ∧ s.2.1 = t.2.1 + 1
          · simp only [eq_false h1, eq_false h2, eq_false h3, eq_true h4, ↓reduceIte, zero_add]
          · simp only [eq_false h1, eq_false h2, eq_false h3, eq_false h4, ↓reduceIte, add_zero]
  have hout : ∑ t, q (j, l) t = bitranDiag S₁ S₂ lam₁ lam₂ μr j l.1 := by
    simp_rw [hq_split (j, l), Finset.sum_add_distrib]
    have t1 : ∑ t : Fin (S₁ + 1) × Fin (S₂ + 1),
        (if t.1.1 = j.1 + 1 ∧ t.2 = l then effRate S₁ lam₁ j.1 else 0) =
        effRate S₁ lam₁ j.1 := by
      by_cases hjS : j.1 < S₁
      · rw [effRate_of_lt hjS, sum_prod_ite_eq_of (⟨j.1 + 1, Nat.lt_succ_of_le hjS⟩, l) _ _
          fun t ↦ ⟨fun h ↦ Prod.ext (Fin.ext h.1) h.2,
            fun h ↦ ⟨by simp [h], congr_arg Prod.snd h⟩⟩]
      · rw [effRate_of_ge (Nat.not_lt.mp hjS), sum_ite_of_false _ _ fun t h ↦ hjS (by omega)]
    have t2 : ∑ t : Fin (S₁ + 1) × Fin (S₂ + 1),
        (if t.1 = j ∧ t.2.1 = l.1 + 1 then effRate S₂ lam₂ l.1 else 0) =
        effRate S₂ lam₂ l.1 := by
      by_cases hlS : l.1 < S₂
      · rw [effRate_of_lt hlS, sum_prod_ite_eq_of (j, ⟨l.1 + 1, Nat.lt_succ_of_le hlS⟩) _ _
          fun t ↦ ⟨fun h ↦ Prod.ext h.1 (Fin.ext h.2),
            fun h ↦ ⟨congr_arg Prod.fst h, by simp [h]⟩⟩]
      · rw [effRate_of_ge (Nat.not_lt.mp hlS), sum_ite_of_false _ _ fun t h ↦ hlS (by omega)]
    have t3 : ∑ t : Fin (S₁ + 1) × Fin (S₂ + 1),
        (if j.1 = t.1.1 + 1 ∧ t.2 = l then μr else 0) = if 0 < j.1 then μr else 0 := by
      by_cases hj0 : 0 < j.1
      · simp only [hj0, ↓reduceIte]
        exact sum_prod_ite_eq_of (⟨j.1 - 1, by omega⟩, l) _ _ fun t ↦
          ⟨fun h ↦ Prod.ext (Fin.ext (by simp; omega)) h.2,
            fun h ↦ ⟨by simp [h]; omega, congr_arg Prod.snd h⟩⟩
      · simp only [hj0, ↓reduceIte]; exact sum_ite_of_false _ _ fun t h ↦ hj0 (by omega)
    have t4 : ∑ t : Fin (S₁ + 1) × Fin (S₂ + 1),
        (if j.1 = 0 ∧ t.1.1 = 0 ∧ l.1 = t.2.1 + 1 then μr else 0) =
        if j.1 = 0 ∧ 0 < l.1 then μr else 0 := by
      by_cases hjl : j.1 = 0 ∧ 0 < l.1
      · simp only [hjl, and_self, ↓reduceIte]
        exact sum_prod_ite_eq_of ((0 : Fin (S₁ + 1)), ⟨l.1 - 1, by omega⟩) _ _ fun t ↦
          ⟨fun h ↦ Prod.ext (Fin.ext h.2.1) (Fin.ext (by simp; omega)),
            fun h ↦ ⟨by simp, by simp [h]; omega⟩⟩
      · simp only [hjl, ↓reduceIte]; exact sum_ite_of_false _ _ fun t h ↦ hjl ⟨h.1, by omega⟩
    rw [t1, t2, t3, t4]
    by_cases hj0 : j.1 = 0 <;> by_cases hl0 : l.1 = 0 <;>
      simp [bitranDiag_apply, hj0, hl0, Nat.pos_of_ne_zero]
  have hin : ∑ s, p s * q s (j, l) =
      (if h : 0 < j.1 then
        effRate S₁ lam₁ (j.1 - 1) *
          p (⟨j.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩, l) else 0) +
      (if h : 0 < l.1 then
        effRate S₂ lam₂ (l.1 - 1) *
          p (j, ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) l.2⟩) else 0) +
      (if h : j.1 < S₁ then μr * p (⟨j.1 + 1, Nat.lt_succ_of_le h⟩, l) else 0) +
      (if h : j.1 = 0 ∧ l.1 < S₂ then
        μr * p ((0 : Fin (S₁ + 1)), ⟨l.1 + 1, Nat.lt_succ_of_le h.2⟩) else 0) := by
    have hsplit_s : ∀ s : Fin (S₁ + 1) × Fin (S₂ + 1),
        p s * q s (j, l) =
          (if j.1 = s.1.1 + 1 ∧ l = s.2 then effRate S₁ lam₁ s.1.1 * p s else 0) +
          (if j = s.1 ∧ l.1 = s.2.1 + 1 then effRate S₂ lam₂ s.2.1 * p s else 0) +
          (if s.1.1 = j.1 + 1 ∧ l = s.2 then μr * p s else 0) +
          (if s.1.1 = 0 ∧ j.1 = 0 ∧ s.2.1 = l.1 + 1 then μr * p s else 0) := by
      intro s; rw [hq_split s (j, l)]
      simp only [mul_add, mul_ite, mul_zero]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
      · by_cases h : j.1 = s.1.1 + 1 ∧ l = s.2 <;> simp [h, mul_comm]
      · by_cases h : j = s.1 ∧ l.1 = s.2.1 + 1 <;> simp [h, mul_comm]
      · by_cases h : s.1.1 = j.1 + 1 ∧ l = s.2 <;> simp [h, mul_comm]
      · by_cases h : s.1.1 = 0 ∧ j.1 = 0 ∧ s.2.1 = l.1 + 1 <;> simp [h, mul_comm]
    simp_rw [hsplit_s, Finset.sum_add_distrib]
    have i1 : ∑ s : Fin (S₁ + 1) × Fin (S₂ + 1),
        (if j.1 = s.1.1 + 1 ∧ l = s.2 then effRate S₁ lam₁ s.1.1 * p s else 0) =
        if h : 0 < j.1 then
          effRate S₁ lam₁ (j.1 - 1) *
            p (⟨j.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩, l)
        else 0 := by
      by_cases hj0 : 0 < j.1
      · simp only [hj0, ↓reduceDIte]
        exact sum_prod_ite_eq_of (⟨j.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩, l)
          (fun s ↦ j.1 = s.1.1 + 1 ∧ l = s.2) (fun s ↦ effRate S₁ lam₁ s.1.1 * p s)
          fun s ↦ ⟨fun h ↦ Prod.ext (Fin.ext (by simp; omega)) h.2.symm,
            fun h ↦ ⟨by simp [h]; omega, (congr_arg Prod.snd h).symm⟩⟩
      · simp only [hj0, ↓reduceDIte]; exact sum_ite_of_false _ _ fun s h ↦ hj0 (by omega)
    have i2 : ∑ s : Fin (S₁ + 1) × Fin (S₂ + 1),
        (if j = s.1 ∧ l.1 = s.2.1 + 1 then effRate S₂ lam₂ s.2.1 * p s else 0) =
        if h : 0 < l.1 then
          effRate S₂ lam₂ (l.1 - 1) *
            p (j, ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) l.2⟩)
        else 0 := by
      by_cases hl0 : 0 < l.1
      · simp only [hl0, ↓reduceDIte]
        exact sum_prod_ite_eq_of (j, ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) l.2⟩)
          (fun s ↦ j = s.1 ∧ l.1 = s.2.1 + 1) (fun s ↦ effRate S₂ lam₂ s.2.1 * p s)
          fun s ↦ ⟨fun h ↦ Prod.ext h.1.symm (Fin.ext (by simp; omega)),
            fun h ↦ ⟨(congr_arg Prod.fst h).symm, by simp [h]; omega⟩⟩
      · simp only [hl0, ↓reduceDIte]; exact sum_ite_of_false _ _ fun s h ↦ hl0 (by omega)
    have i3 : ∑ s : Fin (S₁ + 1) × Fin (S₂ + 1),
        (if s.1.1 = j.1 + 1 ∧ l = s.2 then μr * p s else 0) =
        if h : j.1 < S₁ then μr * p (⟨j.1 + 1, Nat.lt_succ_of_le h⟩, l) else 0 := by
      by_cases hjS : j.1 < S₁
      · simp only [hjS, ↓reduceDIte]
        exact sum_prod_ite_eq_of (⟨j.1 + 1, Nat.lt_succ_of_le hjS⟩, l)
          (fun s ↦ s.1.1 = j.1 + 1 ∧ l = s.2) (fun s ↦ μr * p s)
          fun s ↦ ⟨fun h ↦ Prod.ext (Fin.ext h.1) h.2.symm,
            fun h ↦ ⟨by simp [h], (congr_arg Prod.snd h).symm⟩⟩
      · simp only [hjS, ↓reduceDIte]; exact sum_ite_of_false _ _ fun s h ↦ hjS (by omega)
    have i4 : ∑ s : Fin (S₁ + 1) × Fin (S₂ + 1),
        (if s.1.1 = 0 ∧ j.1 = 0 ∧ s.2.1 = l.1 + 1 then μr * p s else 0) =
        if h : j.1 = 0 ∧ l.1 < S₂ then
          μr * p ((0 : Fin (S₁ + 1)), ⟨l.1 + 1, Nat.lt_succ_of_le h.2⟩) else 0 := by
      by_cases hjl : j.1 = 0 ∧ l.1 < S₂
      · rw [dite_eq_left_of_eq_true (eq_true hjl)]
        exact sum_prod_ite_eq_of ((0 : Fin (S₁ + 1)), ⟨l.1 + 1, Nat.lt_succ_of_le hjl.2⟩) _
          (fun s ↦ μr * p s)
          fun s ↦ ⟨fun h ↦ Prod.ext (Fin.ext h.1) (Fin.ext h.2.2),
            fun h ↦ ⟨by simp [h], hjl.1, by simp [h]⟩⟩
      · rw [dite_eq_right_iff.mpr fun h ↦ absurd h hjl]
        exact sum_ite_of_false _ _ fun s h ↦ hjl ⟨h.2.1, by omega⟩
    rw [i1, i2, i3, i4]
  have hA_col := bitranMatrixA_mulVec_apply S₁ S₂ lam₁ lam₂ μr l.1 (fun i ↦ p (i, l)) j
  have hlam_eq : (if h : 0 < j.1 then
      -lam₁ (j.1 - 1) * p (⟨j.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩, l) else 0) =
      -(if h : 0 < j.1 then
        effRate S₁ lam₁ (j.1 - 1) *
          p (⟨j.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩, l)
      else 0) := by
    by_cases hj0 : 0 < j.1
    · have hjlt : j.1 - 1 < S₁ := by omega
      simp only [hj0, ↓reduceDIte, effRate_of_lt hjlt, neg_mul]
    · simp only [hj0, ↓reduceDIte, neg_zero]
  rw [hQ_col, hout, hin, hA_col, hlam_eq]
  split_ifs <;> ring

/-- Stationarity of `priorityJointProb` for `preemptiveTwoClassGenerator`: `π ᵥ* Q = 0`. -/
theorem priorityJointProb_vecMul_generator (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ)
    (h₁ : ∀ i < S₁, 0 < lam₁ i) (h₂ : ∀ k < S₂, 0 < lam₂ k) (hμ : 0 < μr) :
    priorityJointProb S₁ S₂ lam₁ lam₂ μr ᵥ*
      preemptiveTwoClassGenerator S₁ S₂ lam₁ lam₂ μr = 0 := by
  let Z := ∑ m ∈ Finset.range (S₂ + 1), (onesVec S₁ ⬝ᵥ bitranVecC S₁ S₂ lam₁ lam₂ μr m)
  ext ⟨j, l⟩
  rw [Pi.zero_apply, ← neg_eq_zero, neg_vecMul_preemptiveTwoClassGenerator_apply]
  have hp_col : (fun i ↦ priorityJointProb S₁ S₂ lam₁ lam₂ μr (i, l)) =
      Z⁻¹ • bitranVecC S₁ S₂ lam₁ lam₂ μr l.1 := by
    ext i; simp [priorityJointProb_apply, Z, div_eq_inv_mul]
  have hAB : bitranMatrixA S₁ S₂ lam₁ lam₂ μr l.1 *ᵥ bitranVecC S₁ S₂ lam₁ lam₂ μr l.1 =
      bitranMatrixB S₁ S₂ lam₁ lam₂ μr l.1 *ᵥ bitranVecC S₁ S₂ lam₁ lam₂ μr l.1 +
        (effRate S₂ lam₂ l.1 * (onesVec S₁ ⬝ᵥ bitranVecC S₁ S₂ lam₁ lam₂ μr l.1)) •
          firstBasisVec S₁ := by
    rw [bitranMatrixB_def, Matrix.sub_mulVec, Matrix.smul_mulVec, vecMulVec_firstBasis_mulVec,
      smul_smul, sub_add_cancel]
  have hB_term : bitranMatrixB S₁ S₂ lam₁ lam₂ μr l.1 *ᵥ bitranVecC S₁ S₂ lam₁ lam₂ μr l.1 =
      if h : 0 < l.1 then effRate S₂ lam₂ (l.1 - 1) • bitranVecC S₁ S₂ lam₁ lam₂ μr (l.1 - 1)
      else 0 := by
    by_cases hl0 : 0 < l.1
    · simp only [hl0, ↓reduceDIte]
      have hrec := bitranMatrixB_mulVec_bitranVecC_succ S₁ S₂ lam₁ lam₂ μr h₁
        (fun m _ ↦ effRate_nonneg (fun i hi ↦ (h₂ i hi).le) m) hμ (l.1 - 1) (by omega)
      rwa [Nat.sub_add_cancel hl0] at hrec
    · have hl_eq0 : l.1 = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp hl0)
      rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hl0), hl_eq0, bitranVecC_zero]
      exact bitranMatrixB_zero_mulVec_bitranNullVecC0 S₁ S₂ lam₁ lam₂ μr h₁
  have hcut_term :
      (effRate S₂ lam₂ l.1 * (onesVec S₁ ⬝ᵥ bitranVecC S₁ S₂ lam₁ lam₂ μr l.1)) •
        firstBasisVec S₁ =
      if h : l.1 < S₂ then (μr * bitranVecC S₁ S₂ lam₁ lam₂ μr (l.1 + 1) 0) • firstBasisVec S₁
      else 0 := by
    by_cases hlS : l.1 < S₂
    · simp only [hlS, ↓reduceDIte, mul_bitranVecC_zero_eq S₁ S₂ lam₁ lam₂ μr h₁ h₂ hμ l.1 hlS]
    · simp only [hlS, ↓reduceDIte, effRate_of_ge (Nat.not_lt.mp hlS), zero_mul, zero_smul]
  rw [hp_col, Matrix.mulVec_smul, hAB, hB_term, hcut_term]
  by_cases hl0 : 0 < l.1
  · rw [dite_eq_left_of_eq_true (eq_true hl0), dite_eq_left_of_eq_true (eq_true hl0)]
    by_cases hlS : l.1 < S₂
    · rw [dite_eq_left_of_eq_true (eq_true hlS)]
      by_cases hj0 : j.1 = 0
      · have hjl : j.1 = 0 ∧ l.1 < S₂ := ⟨hj0, hlS⟩
        rw [dite_eq_left_of_eq_true (eq_true hjl)]
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, priorityJointProb_apply,
          div_eq_inv_mul, firstBasisVec_apply, hj0, ↓reduceIte, mul_one, Z]
        ring
      · have hjl : ¬ (j.1 = 0 ∧ l.1 < S₂) := fun h ↦ hj0 h.1
        rw [dite_eq_right_of_eq_false (eq_false hjl)]
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, priorityJointProb_apply,
          div_eq_inv_mul, firstBasisVec_apply, hj0, ↓reduceIte, mul_zero, add_zero, Z]
        ring
    · rw [dite_eq_right_of_eq_false (eq_false hlS)]
      have hjl : ¬ (j.1 = 0 ∧ l.1 < S₂) := fun h ↦ hlS h.2
      rw [dite_eq_right_of_eq_false (eq_false hjl)]
      simp only [Pi.smul_apply, smul_eq_mul, priorityJointProb_apply,
        div_eq_inv_mul, add_zero, Z]
      ring
  · rw [dite_eq_right_of_eq_false (eq_false hl0), dite_eq_right_of_eq_false (eq_false hl0)]
    by_cases hlS : l.1 < S₂
    · rw [dite_eq_left_of_eq_true (eq_true hlS)]
      by_cases hj0 : j.1 = 0
      · have hjl : j.1 = 0 ∧ l.1 < S₂ := ⟨hj0, hlS⟩
        rw [dite_eq_left_of_eq_true (eq_true hjl)]
        simp only [Pi.smul_apply, smul_eq_mul, priorityJointProb_apply,
          div_eq_inv_mul, firstBasisVec_apply, hj0, ↓reduceIte, mul_one, zero_add, Z]
        ring
      · have hjl : ¬ (j.1 = 0 ∧ l.1 < S₂) := fun h ↦ hj0 h.1
        rw [dite_eq_right_of_eq_false (eq_false hjl)]
        simp only [Pi.smul_apply, smul_eq_mul, firstBasisVec_apply, hj0,
          ↓reduceIte, mul_zero, zero_add, sub_zero]
    · rw [dite_eq_right_of_eq_false (eq_false hlS)]
      have hjl : ¬ (j.1 = 0 ∧ l.1 < S₂) := fun h ↦ hlS h.2
      rw [dite_eq_right_of_eq_false (eq_false hjl)]
      simp

/-- Uniqueness of the stationary distribution: any vector `π` on `Fin (S₁ + 1) × Fin (S₂ + 1)`
with `π ᵥ* Q = 0` and `∑ s, π s = 1` equals `priorityJointProb`. -/
theorem eq_priorityJointProb_of_vecMul_eq_zero (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ)
    (h₁ : ∀ i < S₁, 0 < lam₁ i) (h₂ : ∀ k < S₂, 0 < lam₂ k) (hμ : 0 < μr)
    (π : Fin (S₁ + 1) × Fin (S₂ + 1) → ℝ)
    (hstat : π ᵥ* preemptiveTwoClassGenerator S₁ S₂ lam₁ lam₂ μr = 0)
    (hsum : ∑ s : Fin (S₁ + 1) × Fin (S₂ + 1), π s = 1) :
    π = priorityJointProb S₁ S₂ lam₁ lam₂ μr := by
  let col : ℕ → Fin (S₁ + 1) → ℝ := fun k i ↦
    if hk : k ≤ S₂ then π (i, ⟨k, Nat.lt_succ_of_le hk⟩) else 0
  have hcol_balance : ∀ l : Fin (S₂ + 1), ∀ j : Fin (S₁ + 1),
      (bitranMatrixA S₁ S₂ lam₁ lam₂ μr l.1 *ᵥ col l.1) j =
        (if h : 0 < l.1 then effRate S₂ lam₂ (l.1 - 1) * col (l.1 - 1) j else 0) +
        (if h : j.1 = 0 ∧ l.1 < S₂ then μr * col (l.1 + 1) 0 else 0) := by
    intro l j
    have hneg := neg_vecMul_preemptiveTwoClassGenerator_apply S₁ S₂ lam₁ lam₂ μr π j l
    rw [congr_fun hstat (j, l), Pi.zero_apply, neg_zero] at hneg
    have hcol_l : (fun i ↦ π (i, l)) = col l.1 := by ext i; simp [col, Nat.lt_succ_iff.mp l.2]
    rw [hcol_l] at hneg
    have hprev : (if h : 0 < l.1 then
        effRate S₂ lam₂ (l.1 - 1) *
          π (j, ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) l.2⟩) else 0) =
        if h : 0 < l.1 then effRate S₂ lam₂ (l.1 - 1) * col (l.1 - 1) j else 0 := by
      split_ifs with hl0 <;> [simp [col, show l.1 - 1 ≤ S₂ by omega]; rfl]
    have hnext : (if h : j.1 = 0 ∧ l.1 < S₂ then
        μr * π ((0 : Fin (S₁ + 1)), ⟨l.1 + 1, Nat.lt_succ_of_le h.2⟩) else 0) =
        if h : j.1 = 0 ∧ l.1 < S₂ then μr * col (l.1 + 1) 0 else 0 := by
      split_ifs with hjl <;> [simp [col, hjl.2]; rfl]
    rw [hprev, hnext] at hneg; linarith
  have hcut : ∀ k < S₂, μr * col (k + 1) 0 = effRate S₂ lam₂ k * (onesVec S₁ ⬝ᵥ col k) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hvec : bitranMatrixA S₁ S₂ lam₁ lam₂ μr 0 *ᵥ col 0 =
          (μr * col 1 0) • firstBasisVec S₁ := by
        ext j; have hb := hcol_balance ⟨0, Nat.succ_pos S₂⟩ j
        simp only [Nat.lt_irrefl, ↓reduceDIte, zero_add, hk, and_true] at hb
        rw [hb, Pi.smul_apply, firstBasisVec_apply, smul_eq_mul]; split_ifs <;> ring
      have hdot := congr_arg (onesVec S₁ ⬝ᵥ ·) hvec
      rw [Matrix.dotProduct_mulVec, onesVec_vecMul_bitranMatrixA] at hdot
      simp only [↓reduceIte, smul_dotProduct, dotProduct_smul,
        onesVec_dotProduct_firstBasisVec, smul_eq_mul, mul_one] at hdot
      linarith
    | succ k ih =>
      intro hk
      have hk_prev := ih (Nat.lt_of_succ_lt hk)
      have hvec : bitranMatrixA S₁ S₂ lam₁ lam₂ μr (k + 1) *ᵥ col (k + 1) =
          effRate S₂ lam₂ k • col k + (μr * col (k + 2) 0) • firstBasisVec S₁ := by
        ext j; have hb := hcol_balance ⟨k + 1, Nat.lt_succ_of_le hk.le⟩ j
        simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, hk, and_true] at hb
        rw [hb, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, firstBasisVec_apply,
          smul_eq_mul, smul_eq_mul]; split_ifs <;> ring
      have hdot := congr_arg (onesVec S₁ ⬝ᵥ ·) hvec
      rw [Matrix.dotProduct_mulVec, onesVec_vecMul_bitranMatrixA,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)),
        add_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul,
        dotProduct_smul, firstBasisVec_dotProduct, onesVec_dotProduct_firstBasisVec,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, hk_prev] at hdot
      linarith
  have hB0 : bitranMatrixB S₁ S₂ lam₁ lam₂ μr 0 *ᵥ col 0 = 0 := by
    by_cases hS2 : 0 < S₂
    · have hcut0 := hcut 0 hS2
      ext j; have hb := hcol_balance ⟨0, Nat.succ_pos S₂⟩ j
      simp only [Nat.lt_irrefl, ↓reduceDIte, zero_add, hS2, and_true] at hb
      rw [bitranMatrixB_def, Matrix.sub_mulVec, Pi.sub_apply, Matrix.smul_mulVec,
        vecMulVec_firstBasis_mulVec, smul_smul, Pi.smul_apply, smul_eq_mul,
        hb, ← hcut0, firstBasisVec_apply, Pi.zero_apply]
      split_ifs <;> ring
    · have hS20 : S₂ = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp hS2)
      subst hS20; ext j; have hb := hcol_balance ⟨0, Nat.succ_pos 0⟩ j
      simp only [Nat.lt_irrefl, ↓reduceDIte, and_false, add_zero] at hb
      rw [bitranMatrixB_def, effRate_of_ge (le_refl 0), zero_smul, sub_zero, hb, Pi.zero_apply]
  have hcol0_Apos : ∀ i : Fin (S₁ + 1), 0 < i.1 →
      (bitranMatrixA S₁ S₂ lam₁ lam₂ μr 0 *ᵥ col 0) i = 0 := by
    intro i hi
    have hBi : (bitranMatrixB S₁ S₂ lam₁ lam₂ μr 0 *ᵥ col 0) i = 0 := by rw [hB0]; rfl
    rwa [bitranMatrixB_def, Matrix.sub_mulVec, Pi.sub_apply, Matrix.smul_mulVec,
      vecMulVec_firstBasis_mulVec, Pi.smul_apply, Pi.smul_apply, firstBasisVec_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hi.ne'), smul_zero, smul_zero, sub_zero] at hBi
  set α := col 0 ⟨S₁, Nat.lt_succ_self S₁⟩
  have hcol_smul : ∀ k ≤ S₂, col k = α • bitranVecC S₁ S₂ lam₁ lam₂ μr k := by
    intro k
    induction k with
    | zero =>
      intro _; rw [bitranVecC_zero]
      exact eq_smul_bitranNullVecC0_of_mulVec_pos_eq_zero S₁ S₂ lam₁ lam₂ μr h₁ (col 0) hcol0_Apos
    | succ k ih =>
      intro hk
      have hk_lt : k < S₂ := Nat.lt_of_succ_le hk
      have hBk : bitranMatrixB S₁ S₂ lam₁ lam₂ μr (k + 1) *ᵥ col (k + 1) =
          effRate S₂ lam₂ k • col k := by
        ext j; have hb := hcol_balance ⟨k + 1, Nat.lt_succ_of_le hk⟩ j
        simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel] at hb
        rw [bitranMatrixB_def, Matrix.sub_mulVec, Pi.sub_apply, Matrix.smul_mulVec,
          vecMulVec_firstBasis_mulVec, smul_smul, Pi.smul_apply, smul_eq_mul, hb]
        by_cases hk1 : k + 1 < S₂
        · have hcutk := hcut (k + 1) hk1
          by_cases hj0 : j.1 = 0
          · simp only [hk1, hj0, and_self, ↓reduceDIte, firstBasisVec_apply, ↓reduceIte,
              mul_one, Pi.smul_apply, smul_eq_mul]
            rw [hcutk]; ring
          · simp only [hk1, hj0, false_and, ↓reduceDIte, firstBasisVec_apply, ↓reduceIte,
              mul_zero, sub_zero, add_zero, Pi.smul_apply, smul_eq_mul]
        · have hge : S₂ ≤ k + 1 := Nat.not_lt.mp hk1
          simp only [hk1, and_false, ↓reduceDIte, add_zero, effRate_of_ge hge, zero_mul,
            sub_zero, Pi.smul_apply, smul_eq_mul]
      have hdet : IsUnit (bitranMatrixB S₁ S₂ lam₁ lam₂ μr (k + 1)).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_bitranMatrixB S₁ S₂ lam₁ lam₂ μr
          (Nat.succ_pos k) h₁ (effRate_nonneg (fun m hm ↦ (h₂ m hm).le) (k + 1)) hμ)
      have hmul_eq : bitranMatrixB S₁ S₂ lam₁ lam₂ μr (k + 1) *ᵥ col (k + 1) =
          bitranMatrixB S₁ S₂ lam₁ lam₂ μr (k + 1) *ᵥ
            (α • bitranVecC S₁ S₂ lam₁ lam₂ μr (k + 1)) := by
        rw [Matrix.mulVec_smul, bitranMatrixB_mulVec_bitranVecC_succ S₁ S₂ lam₁ lam₂ μr h₁
          (fun m _ ↦ effRate_nonneg (fun j hj ↦ (h₂ j hj).le) m) hμ k hk_lt,
          hBk, ih hk_lt.le, smul_comm]
      exact (Matrix.mulVec_injective_of_det_ne_zero hdet.ne_zero) hmul_eq
  let Z := ∑ m ∈ Finset.range (S₂ + 1), (onesVec S₁ ⬝ᵥ bitranVecC S₁ S₂ lam₁ lam₂ μr m)
  have hsum_col : ∑ s : Fin (S₁ + 1) × Fin (S₂ + 1), π s = α * Z := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hinner : ∀ k : Fin (S₂ + 1), ∑ i : Fin (S₁ + 1), π (i, k) =
        α * (onesVec S₁ ⬝ᵥ bitranVecC S₁ S₂ lam₁ lam₂ μr k.1) := by
      intro k; have hk : k.1 ≤ S₂ := Nat.lt_succ_iff.mp k.2
      have hsumk : ∑ i : Fin (S₁ + 1), π (i, k) = ∑ i : Fin (S₁ + 1), col k.1 i :=
        Finset.sum_congr rfl fun i _ ↦ by simp [col, hk]
      rw [hsumk, hcol_smul k.1 hk, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [onesVec_apply]
    simp_rw [hinner, ← Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ onesVec S₁ ⬝ᵥ bitranVecC S₁ S₂ lam₁ lam₂ μr k)]
  have hα : α = Z⁻¹ := eq_inv_of_mul_eq_one_left (hsum_col.symm.trans hsum)
  ext ⟨i, k⟩
  have hk : k.1 ≤ S₂ := Nat.lt_succ_iff.mp k.2
  have hpi : π (i, k) = col k.1 i := by simp [col, hk]
  rw [hpi, hcol_smul k.1 hk, hα, Pi.smul_apply, smul_eq_mul, priorityJointProb_apply,
    div_eq_inv_mul]

/-- Class-1 marginal of `priorityJointProb` equals `priorityClass1Prob`. -/
theorem sum_priorityJointProb_snd_eq_class1 (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ)
    (h₁ : ∀ i < S₁, 0 < lam₁ i) (h₂ : ∀ k < S₂, 0 < lam₂ k) (hμ : 0 < μr)
    (i : Fin (S₁ + 1)) :
    ∑ k : Fin (S₂ + 1), priorityJointProb S₁ S₂ lam₁ lam₂ μr (i, k) =
      priorityClass1Prob S₁ lam₁ μr i.1 := by
  let p := priorityJointProb S₁ S₂ lam₁ lam₂ μr
  let M : Fin (S₁ + 1) → ℝ := fun j ↦ ∑ l : Fin (S₂ + 1), p (j, l)
  have hstat := priorityJointProb_vecMul_generator S₁ S₂ lam₁ lam₂ μr h₁ h₂ hμ
  have hbal : ∀ j : Fin (S₁ + 1),
      (if h : 0 < j.1 then
        effRate S₁ lam₁ (j.1 - 1) * M ⟨j.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩ else 0) -
      (effRate S₁ lam₁ j.1 + (if 0 < j.1 then μr else 0)) * M j +
      (if h : j.1 < S₁ then μr * M ⟨j.1 + 1, Nat.lt_succ_of_le h⟩ else 0) = 0 := by
    intro j
    have hsum_l : ∑ l : Fin (S₂ + 1),
        (-(p ᵥ* preemptiveTwoClassGenerator S₁ S₂ lam₁ lam₂ μr) (j, l)) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by rw [congr_fun hstat (j, l), Pi.zero_apply, neg_zero]
    simp_rw [neg_vecMul_preemptiveTwoClassGenerator_apply S₁ S₂ lam₁ lam₂ μr p j,
      bitranMatrixA_mulVec_apply] at hsum_l
    have htel_arr : ∑ l : Fin (S₂ + 1),
        (if h : 0 < l.1 then
          effRate S₂ lam₂ (l.1 - 1) * p (j, ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) l.2⟩)
        else 0) = ∑ l : Fin (S₂ + 1), effRate S₂ lam₂ l.1 * p (j, l) := by
      rw [Fin.sum_univ_succ, dite_eq_right_iff.mpr (by simp), zero_add, Fin.sum_univ_castSucc,
        Fin.val_last, effRate_of_ge (le_refl S₂), zero_mul, add_zero]
      exact Finset.sum_congr rfl fun l _ ↦ rfl
    have htel_dep : ∑ l : Fin (S₂ + 1),
        (if h : j.1 = 0 ∧ l.1 < S₂ then
          μr * p ((0 : Fin (S₁ + 1)), ⟨l.1 + 1, Nat.lt_succ_of_le h.2⟩) else 0) =
        if j.1 = 0 then ∑ l : Fin (S₂ + 1), (if 0 < l.1 then μr * p (0, l) else 0) else 0 := by
      by_cases hj0 : j.1 = 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj0 h, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
        have h00 : ¬ (0 < (0 : Fin (S₂ + 1)).1) := by simp
        have hlast : ¬ (j.1 = 0 ∧ (Fin.last S₂ : Fin (S₂ + 1)).1 < S₂) := by simp
        rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hlast),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h00), add_zero, zero_add]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have h1 : j.1 = 0 ∧ l.castSucc.1 < S₂ := ⟨hj0, l.2⟩
        have h2 : 0 < l.succ.1 := Nat.succ_pos l.1
        rw [dite_eq_left_of_eq_true (eq_true h1),
          ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
          show (⟨l.castSucc.1 + 1, Nat.lt_succ_of_le l.2⟩ : Fin (S₂ + 1)) = l.succ from
            Fin.ext rfl]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj0]
        exact Finset.sum_eq_zero fun l _ ↦ dite_eq_right_iff.mpr fun h ↦ absurd h.1 hj0
    have hdiag_sum : ∑ l : Fin (S₂ + 1), bitranDiag S₁ S₂ lam₁ lam₂ μr j l.1 * p (j, l) =
        (effRate S₁ lam₁ j.1 + (if 0 < j.1 then μr else 0)) * M j +
          (∑ l : Fin (S₂ + 1), effRate S₂ lam₂ l.1 * p (j, l)) +
          (if j.1 = 0 then
            ∑ l : Fin (S₂ + 1), (if 0 < l.1 then μr * p (0, l) else 0) else 0) := by
      have hterm : ∀ l : Fin (S₂ + 1), bitranDiag S₁ S₂ lam₁ lam₂ μr j l.1 * p (j, l) =
          (effRate S₁ lam₁ j.1 + (if 0 < j.1 then μr else 0)) * p (j, l) +
          effRate S₂ lam₂ l.1 * p (j, l) +
          (if j.1 = 0 then (if 0 < l.1 then μr * p (0, l) else 0) else 0) := by
        intro l; rw [bitranDiag_apply]
        by_cases hj0 : j.1 = 0 <;> by_cases hl0 : l.1 = 0
        · simp only [hj0, hl0, and_self, ↓reduceIte, Nat.lt_irrefl, add_zero, effRate_apply]
          ring
        · have hj_eq : j = 0 := Fin.ext hj0
          have hlpos : 0 < l.1 := Nat.pos_of_ne_zero hl0
          simp only [hl0, and_false, ↓reduceIte, hj_eq, hlpos, effRate_apply,
            Fin.val_zero, Nat.lt_irrefl, add_zero]
          ring
        · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero hj0
          simp only [hj0, hjpos, false_and, ↓reduceIte, effRate_apply]
          ring
        · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero hj0
          simp only [hj0, hjpos, false_and, ↓reduceIte, effRate_apply]
          ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      by_cases hj0 : j.1 = 0
      · simp [hj0, M]
      · simp [hj0, M]
    have hs1 : ∑ l : Fin (S₂ + 1), (if h : 0 < j.1 then
        -lam₁ (j.1 - 1) * p (⟨j.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩, l) else 0) =
        -(if h : 0 < j.1 then
          effRate S₁ lam₁ (j.1 - 1) *
            M ⟨j.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩ else 0) := by
      by_cases hj0 : 0 < j.1
      · simp only [hj0, ↓reduceDIte, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum,
          effRate_of_lt (by omega : j.1 - 1 < S₁), M]
      · simp [hj0]
    have hs3 : ∑ l : Fin (S₂ + 1), (if h : j.1 < S₁ then
        -μr * p (⟨j.1 + 1, Nat.lt_succ_of_le h⟩, l) else 0) =
        -(if h : j.1 < S₁ then μr * M ⟨j.1 + 1, Nat.lt_succ_of_le h⟩ else 0) := by
      by_cases hjS : j.1 < S₁
      · simp only [hjS, ↓reduceDIte, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum, M]
      · simp [hjS]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum_l
    rw [hs1, hdiag_sum, hs3, htel_arr, htel_dep] at hsum_l
    linarith
  have hstep : ∀ m < S₁, ∀ (hm1 : m < S₁ + 1) (hm2 : m + 1 < S₁ + 1),
      effRate S₁ lam₁ m * M ⟨m, hm1⟩ = μr * M ⟨m + 1, hm2⟩ := by
    intro m
    induction m with
    | zero =>
      intro hmS hm1 hm2
      have hbm := hbal ⟨0, hm1⟩
      simp only [lt_self_iff_false, ↓reduceDIte, ↓reduceIte, hmS, add_zero] at hbm
      linarith
    | succ m ih =>
      intro hmS hm1 hm2
      have hmS_lt : m < S₁ := Nat.lt_of_succ_lt hmS
      have hbm := hbal ⟨m + 1, hm1⟩
      simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, hmS, ↓reduceIte] at hbm
      have ih_m := ih hmS_lt (Nat.lt_succ_of_lt hmS_lt) hm1
      linarith
  have hM_mul : ∀ n ≤ S₁, ∀ h : n < S₁ + 1,
      M ⟨n, h⟩ = M 0 * priorityClass1Weight lam₁ μr n := by
    intro n
    induction n with
    | zero => intro _ h; rw [priorityClass1Weight_zero, mul_one]; rfl
    | succ n ih =>
      intro hnS h; have hn_lt : n < S₁ := Nat.lt_of_succ_le hnS
      have hst := hstep n hn_lt (Nat.lt_succ_of_lt hn_lt) h
      rw [effRate_of_lt hn_lt] at hst
      have ih_n := ih hn_lt.le (Nat.lt_succ_of_lt hn_lt)
      have hM_succ : M ⟨n + 1, h⟩ = (lam₁ n / μr) * M ⟨n, Nat.lt_succ_of_lt hn_lt⟩ := by
        rw [div_mul_eq_mul_div, hst, mul_div_cancel_left₀ _ hμ.ne']
      rw [hM_succ, ih_n, priorityClass1Weight_apply, priorityClass1Weight_apply,
        pow_succ, Finset.prod_range_succ, one_div]; ring
  have hsum_M : ∑ j : Fin (S₁ + 1), M j = 1 := by
    simp only [M, ← Fintype.sum_prod_type]
    exact sum_priorityJointProb S₁ S₂ lam₁ lam₂ μr h₁ h₂ hμ
  have hsum_M_eq : ∑ j : Fin (S₁ + 1), M j =
      M 0 * ∑ m ∈ Finset.range (S₁ + 1), priorityClass1Weight lam₁ μr m := by
    have h1 : ∑ j : Fin (S₁ + 1), M j =
        ∑ j : Fin (S₁ + 1), M 0 * priorityClass1Weight lam₁ μr j.1 :=
      Finset.sum_congr rfl fun j _ ↦ by
        simpa [Fin.eta] using hM_mul j.1 (Nat.lt_succ_iff.mp j.2) j.2
    rw [h1, Fin.sum_univ_eq_sum_range (fun n ↦ M 0 * priorityClass1Weight lam₁ μr n),
      ← Finset.mul_sum]
  have hM0 : M 0 = (∑ m ∈ Finset.range (S₁ + 1), priorityClass1Weight lam₁ μr m)⁻¹ :=
    eq_inv_of_mul_eq_one_left (hsum_M_eq.symm.trans hsum_M)
  have hi_le : i.1 ≤ S₁ := Nat.lt_succ_iff.mp i.2
  have hMi : M i = M 0 * priorityClass1Weight lam₁ μr i.1 := by
    simpa [Fin.eta] using hM_mul i.1 hi_le i.2
  change M i = priorityClass1Prob S₁ lam₁ μr i.1
  rw [hMi, hM0, priorityClass1Prob_of_pos hi_le, priorityClass1Prob_zero]

/-- Class-2 marginal of `priorityJointProb` equals `priorityClass2Prob`. -/
theorem sum_priorityJointProb_fst_eq_class2 (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ)
    (k : Fin (S₂ + 1)) :
    ∑ i : Fin (S₁ + 1), priorityJointProb S₁ S₂ lam₁ lam₂ μr (i, k) =
      priorityClass2Prob S₁ S₂ lam₁ lam₂ μr k.1 := by
  rw [priorityClass2Prob_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.lt_succ_iff.mp k.2) h)]
  simp only [priorityJointProb_apply, ← Finset.sum_div, dotProduct, onesVec_apply, one_mul]

/-! ### 6. Counterexamples for Lemma 3 Typographical Discrepancies (`README.md#formalization-notes`
support) -/

/-- Counterexample to the literal `n = 1` lower summation limit in `Paper.tex:659` for `P₁(0)`:
at `S₁ = 1`, `λ₁ ≡ 1`, `μr = 1`, starting the denominator sum at `m = 1` gives `p₀ = 1` and
`p₁ = 1`, so `p₀ + p₁ = 2 ≠ 1` (whereas `priorityClass1Prob` sums to `1`). -/
theorem priorityClass1_lower_limit_one_counterexample :
    let p0_lit :=
      (∑ m ∈ Finset.Icc 1 1, (1 / 1 : ℝ) ^ m * ∏ _ ∈ Finset.range m, (1 : ℝ))⁻¹
    let p1_lit := p0_lit * ((1 / 1 : ℝ) ^ 1 * ∏ _ ∈ Finset.range 1, (1 : ℝ))
    p0_lit + p1_lit = 2 ∧ p0_lit + p1_lit ≠ 1 ∧
      priorityClass1Prob 1 (fun _ ↦ 1) 1 0 + priorityClass1Prob 1 (fun _ ↦ 1) 1 1 = 1 := by
  norm_num [priorityClass1Prob_apply, priorityClass1Weight_apply, Finset.sum_range_succ]

/-- Counterexample to the literal `i, j > 0` diagonal condition in `Paper.tex:683`:
at `S₁ = 2`, `S₂ = 1`, `λ₁ = ![2, 1, 0]`, `λ₂ = ![1, 0]`, `μr = 1`, replacing `i = 0 ∧ 0 < k` by
`0 < i ∧ 0 < k` yields a matrix `B₁_lit` violating `B₁_lit *ᵥ C₁ = λ₂(0) • C₀`. -/
theorem bitranDiag_i_pos_typo_counterexample :
    let S₁ := 2
    let S₂ := 1
    let lam₁ : ℕ → ℝ := fun n ↦ if n = 0 then 2 else if n = 1 then 1 else 0
    let lam₂ : ℕ → ℝ := fun n ↦ if n = 0 then 1 else 0
    let μr : ℝ := 1
    let diag_lit : Fin (S₁ + 1) → ℕ → ℝ := fun i k ↦
      if i.1 = 0 ∧ k = 0 then effRate S₁ lam₁ 0 + effRate S₂ lam₂ 0
      else if 0 < i.1 ∧ 0 < k then effRate S₁ lam₁ 0 + effRate S₂ lam₂ k + μr
      else if i.1 = S₁ then effRate S₂ lam₂ k + μr
      else effRate S₁ lam₁ i.1 + effRate S₂ lam₂ k + μr
    let A₁_lit : Matrix (Fin (S₁ + 1)) (Fin (S₁ + 1)) ℝ := Matrix.of fun i j ↦
      if i = j then diag_lit i 1
      else if j.1 = i.1 + 1 then -μr
      else if i.1 = j.1 + 1 then -lam₁ j.1
      else 0
    let B₁_lit : Matrix (Fin (S₁ + 1)) (Fin (S₁ + 1)) ℝ :=
      A₁_lit - effRate S₂ lam₂ 1 • Matrix.vecMulVec (firstBasisVec S₁) (onesVec S₁)
    B₁_lit *ᵥ bitranVecC S₁ S₂ lam₁ lam₂ μr 1 ≠
      effRate S₂ lam₂ 0 • bitranVecC S₁ S₂ lam₁ lam₂ μr 0 := by
  intro S₁ S₂ lam₁ lam₂ μr diag_lit A₁_lit B₁_lit h_eq
  have h₁ : ∀ i < S₁, 0 < lam₁ i := fun i hi ↦ by
    rcases i with _ | _ | i <;> [norm_num [lam₁]; norm_num [lam₁]; omega]
  have h₂_pos : ∀ k < S₂, 0 < lam₂ k := fun k hk ↦ by
    rcases k with _ | k <;> [norm_num [lam₂]; omega]
  have h₂ : ∀ k ≤ S₂, 0 ≤ effRate S₂ lam₂ k := fun k _ ↦
    effRate_nonneg (fun m hm ↦ (h₂_pos m hm).le) k
  have hμ : (0 : ℝ) < μr := one_pos
  have hrec := bitranMatrixB_mulVec_bitranVecC_succ S₁ S₂ lam₁ lam₂ μr h₁ h₂ hμ 0 (by omega)
  have hdiff : (B₁_lit - bitranMatrixB S₁ S₂ lam₁ lam₂ μr 1) *ᵥ
      bitranVecC S₁ S₂ lam₁ lam₂ μr 1 = 0 := by
    rw [Matrix.sub_mulVec, h_eq, hrec, sub_self]
  have hrow1 := congr_fun hdiff 1
  have hC1_pos : 0 < bitranVecC S₁ S₂ lam₁ lam₂ μr 1 1 :=
    bitranVecC_pos S₁ S₂ lam₁ lam₂ μr h₁ h₂_pos hμ 1 (le_refl 1) 1
  have hentry : (B₁_lit - bitranMatrixB S₁ S₂ lam₁ lam₂ μr 1) 1 1 = 1 := by
    norm_num [B₁_lit, A₁_lit, diag_lit, bitranMatrixB_apply, bitranMatrixA_apply,
      bitranDiag_apply, effRate_apply, lam₁, lam₂, μr, firstBasisVec_apply]
  have hrow1_eval : ((B₁_lit - bitranMatrixB S₁ S₂ lam₁ lam₂ μr 1) *ᵥ
      bitranVecC S₁ S₂ lam₁ lam₂ μr 1) 1 = bitranVecC S₁ S₂ lam₁ lam₂ μr 1 1 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h10 : (B₁_lit - bitranMatrixB S₁ S₂ lam₁ lam₂ μr 1) 1 0 = 0 := by
      dsimp [B₁_lit, A₁_lit, S₁, S₂, lam₁, lam₂, μr]
      norm_num [bitranMatrixB_apply, bitranMatrixA_apply, effRate_apply, firstBasisVec_apply]
    have h12 : (B₁_lit - bitranMatrixB S₁ S₂ lam₁ lam₂ μr 1) 1 2 = 0 := by
      have hne : (1 : Fin (S₁ + 1)) ≠ 2 := by decide
      dsimp [B₁_lit, A₁_lit, S₁, S₂, lam₁, lam₂, μr]
      norm_num [bitranMatrixB_apply, bitranMatrixA_apply, effRate_apply, firstBasisVec_apply, hne]
    rw [h10, h12, hentry]; ring
  rw [Pi.zero_apply, hrow1_eval] at hrow1
  linarith

end Papers.arxiv_2308_12640

end
