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

public import PaperLib.Probability.MarkovProcess.MatrixUniformization

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Preemptive-Resume Priority Repair Shop Generator and Bitran–Caldentey Matrices

This module formalizes the two-class preemptive-resume `M_n/M/1` continuous-time Markov chain
generator and the Bitran–Caldentey (2002) tridiagonal-rank-1 matrix machinery from Section 4.2
of `arXiv:2308.12640v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Two-Class Preemptive-Resume CTMC Generator**: `preemptiveTwoClassGenerator` on
   `Fin (S₁ + 1) × Fin (S₂ + 1)`, proved to be a `Matrix.IsMarkovGenerator`.
2. **Class-1 Marginal Distribution**: `priorityClass1Prob`, positivity, and unit sum.
3. **Bitran–Caldentey Matrices and Operator Properties**: tridiagonal `bitranMatrixA`, rank-1
   perturbed `bitranMatrixB`, column-sum identities, explicit strictly positive right nullvector
   `bitranNullVecC0` of `B₀`, invertibility (`isUnit_bitranMatrixB`), and inverse positivity for
   `k ≥ 1`.

## Source correspondence

* `Paper.tex` (lines 650–689), `arXiv:2308.12640v1`:
  - Section 4.2 opening (`Paper.tex:650–655`): `preemptiveTwoClassGenerator`,
    `isMarkovGenerator_preemptiveTwoClassGenerator`.
  - Lemma 3 (`\label{lemma3}`, `Paper.tex:656–689`, citing Bitran & Caldentey 2002):
    `priorityClass1Prob`, `bitranMatrixA`, `bitranMatrixB`, `bitranNullVecC0`,
    `isUnit_bitranMatrixB`, `bitranMatrixB_inv_mulVec_nonneg`.
-/

public section

namespace Papers.arxiv_2308_12640

open scoped Matrix BigOperators

/-! ### 1. Effective Arrival Rates and Preemptive-Resume Two-Class CTMC Generator -/

/-- Effective state-dependent arrival rate `lam m` for `m < S`, and `0` at capacity `S` or above. -/
def effRate (S : ℕ) (lam : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m < S then lam m else 0

theorem effRate_def (S : ℕ) (lam : ℕ → ℝ) (m : ℕ) :
    effRate S lam m = if m < S then lam m else 0 := by
  unfold effRate; rfl

@[simp, grind =]
theorem effRate_apply (S : ℕ) (lam : ℕ → ℝ) (m : ℕ) :
    effRate S lam m = if m < S then lam m else 0 :=
  effRate_def S lam m

lemma effRate_of_lt {S : ℕ} {lam : ℕ → ℝ} {m : ℕ} (hm : m < S) :
    effRate S lam m = lam m := by
  rw [effRate_apply, ite_eq_left_iff.mpr fun h ↦ absurd hm h]

lemma effRate_of_ge {S : ℕ} {lam : ℕ → ℝ} {m : ℕ} (hm : S ≤ m) :
    effRate S lam m = 0 := by
  rw [effRate_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_lt.mpr hm)]

lemma effRate_nonneg {S : ℕ} {lam : ℕ → ℝ} (hlam : ∀ m < S, 0 ≤ lam m) (m : ℕ) :
    0 ≤ effRate S lam m := by
  by_cases hm : m < S
  · simpa [effRate_apply, hm] using hlam m hm
  · simp [effRate_apply, hm]

lemma effRate_pos {S : ℕ} {lam : ℕ → ℝ} (hlam : ∀ m < S, 0 < lam m) {m : ℕ} (hm : m < S) :
    0 < effRate S lam m := by
  simpa [effRate_apply, hm] using hlam m hm

/-- Off-diagonal transition rate of the two-class preemptive-resume `M_n/M/1` repair shop CTMC
from state `s = (i, k)` to state `t = (j, l)` on `Fin (S₁ + 1) × Fin (S₂ + 1)`. -/
def preemptiveTwoClassOffDiag (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ)
    (s t : Fin (S₁ + 1) × Fin (S₂ + 1)) : ℝ :=
  if t.1.1 = s.1.1 + 1 ∧ t.2 = s.2 then effRate S₁ lam₁ s.1.1
  else if t.1 = s.1 ∧ t.2.1 = s.2.1 + 1 then effRate S₂ lam₂ s.2.1
  else if s.1.1 = t.1.1 + 1 ∧ t.2 = s.2 then μr
  else if s.1.1 = 0 ∧ t.1.1 = 0 ∧ s.2.1 = t.2.1 + 1 then μr
  else 0

theorem preemptiveTwoClassOffDiag_def (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ)
    (s t : Fin (S₁ + 1) × Fin (S₂ + 1)) :
    preemptiveTwoClassOffDiag S₁ S₂ lam₁ lam₂ μr s t =
      if t.1.1 = s.1.1 + 1 ∧ t.2 = s.2 then effRate S₁ lam₁ s.1.1
      else if t.1 = s.1 ∧ t.2.1 = s.2.1 + 1 then effRate S₂ lam₂ s.2.1
      else if s.1.1 = t.1.1 + 1 ∧ t.2 = s.2 then μr
      else if s.1.1 = 0 ∧ t.1.1 = 0 ∧ s.2.1 = t.2.1 + 1 then μr
      else 0 := by
  unfold preemptiveTwoClassOffDiag; rfl

@[simp, grind =]
theorem preemptiveTwoClassOffDiag_apply (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ)
    (s t : Fin (S₁ + 1) × Fin (S₂ + 1)) :
    preemptiveTwoClassOffDiag S₁ S₂ lam₁ lam₂ μr s t =
      if t.1.1 = s.1.1 + 1 ∧ t.2 = s.2 then effRate S₁ lam₁ s.1.1
      else if t.1 = s.1 ∧ t.2.1 = s.2.1 + 1 then effRate S₂ lam₂ s.2.1
      else if s.1.1 = t.1.1 + 1 ∧ t.2 = s.2 then μr
      else if s.1.1 = 0 ∧ t.1.1 = 0 ∧ s.2.1 = t.2.1 + 1 then μr
      else 0 :=
  preemptiveTwoClassOffDiag_def S₁ S₂ lam₁ lam₂ μr s t

/-- Exact continuous-time Markov generator of the two-class preemptive-resume `M_n/M/1` repair
shop on `Fin (S₁ + 1) × Fin (S₂ + 1)`. Class 1 has preemptive priority over Class 2. -/
noncomputable def preemptiveTwoClassGenerator (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ) :
    Matrix (Fin (S₁ + 1) × Fin (S₂ + 1)) (Fin (S₁ + 1) × Fin (S₂ + 1)) ℝ :=
  ProbabilityTheory.jumpRateMatrix (preemptiveTwoClassOffDiag S₁ S₂ lam₁ lam₂ μr)

theorem preemptiveTwoClassGenerator_def (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ) :
    preemptiveTwoClassGenerator S₁ S₂ lam₁ lam₂ μr =
      ProbabilityTheory.jumpRateMatrix (preemptiveTwoClassOffDiag S₁ S₂ lam₁ lam₂ μr) := by
  unfold preemptiveTwoClassGenerator; rfl

@[simp, grind =]
theorem preemptiveTwoClassGenerator_apply (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ)
    (s t : Fin (S₁ + 1) × Fin (S₂ + 1)) :
    preemptiveTwoClassGenerator S₁ S₂ lam₁ lam₂ μr s t =
      ProbabilityTheory.jumpRateMatrix (preemptiveTwoClassOffDiag S₁ S₂ lam₁ lam₂ μr) s t := by
  rw [preemptiveTwoClassGenerator_def]

/-- The two-class preemptive-resume rate matrix is a valid Markov generator whenever the arrival
rates and repair rate are nonnegative. -/
theorem isMarkovGenerator_preemptiveTwoClassGenerator (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ)
    (h₁ : ∀ i < S₁, 0 ≤ lam₁ i) (h₂ : ∀ k < S₂, 0 ≤ lam₂ k) (hμ : 0 ≤ μr) :
    (preemptiveTwoClassGenerator S₁ S₂ lam₁ lam₂ μr).IsMarkovGenerator := by
  rw [preemptiveTwoClassGenerator_def, Matrix.isMarkovGenerator_jumpRateMatrix_iff,
    ProbabilityTheory.hasNonnegOffDiag_iff]
  intro s t _
  rw [preemptiveTwoClassOffDiag_apply]
  split_ifs
  · exact effRate_nonneg h₁ s.1.1
  · exact effRate_nonneg h₂ s.2.1
  · exact hμ
  · exact hμ
  · exact le_rfl

/-! ### 2. Class-1 Marginal Distribution (`priorityClass1Prob`) -/

/-- Unnormalized birth-death product weight `(1 / μr) ^ n * ∏ k < n, lam₁ k` for Class 1. -/
noncomputable def priorityClass1Weight (lam₁ : ℕ → ℝ) (μr : ℝ) (n : ℕ) : ℝ :=
  (1 / μr) ^ n * ∏ k ∈ Finset.range n, lam₁ k

theorem priorityClass1Weight_def (lam₁ : ℕ → ℝ) (μr : ℝ) (n : ℕ) :
    priorityClass1Weight lam₁ μr n = (1 / μr) ^ n * ∏ k ∈ Finset.range n, lam₁ k := by
  unfold priorityClass1Weight; rfl

@[simp, grind =]
theorem priorityClass1Weight_apply (lam₁ : ℕ → ℝ) (μr : ℝ) (n : ℕ) :
    priorityClass1Weight lam₁ μr n = (1 / μr) ^ n * ∏ k ∈ Finset.range n, lam₁ k :=
  priorityClass1Weight_def lam₁ μr n

lemma priorityClass1Weight_zero (lam₁ : ℕ → ℝ) (μr : ℝ) :
    priorityClass1Weight lam₁ μr 0 = 1 := by
  simp [priorityClass1Weight_apply]

private lemma priorityClass1Weight_nonneg {S₁ : ℕ} {lam₁ : ℕ → ℝ} {μr : ℝ}
    (h₁ : ∀ k < S₁, 0 ≤ lam₁ k) (hμ : 0 ≤ μr) {n : ℕ} (hn : n ≤ S₁) :
    0 ≤ priorityClass1Weight lam₁ μr n := by
  rw [priorityClass1Weight_apply]
  exact mul_nonneg (pow_nonneg (one_div_nonneg.mpr hμ) n)
    (Finset.prod_nonneg fun k hk ↦ h₁ k (lt_of_lt_of_le (Finset.mem_range.mp hk) hn))

private lemma priorityClass1Weight_pos {S₁ : ℕ} {lam₁ : ℕ → ℝ} {μr : ℝ}
    (h₁ : ∀ k < S₁, 0 < lam₁ k) (hμ : 0 < μr) {n : ℕ} (hn : n ≤ S₁) :
    0 < priorityClass1Weight lam₁ μr n := by
  rw [priorityClass1Weight_apply]
  exact mul_pos (pow_pos (one_div_pos.mpr hμ) n)
    (Finset.prod_pos fun k hk ↦ h₁ k (lt_of_lt_of_le (Finset.mem_range.mp hk) hn))

/-- Exact Class-1 marginal steady-state probability `P₁(n)` on `0 ≤ n ≤ S₁`. -/
noncomputable def priorityClass1Prob (S₁ : ℕ) (lam₁ : ℕ → ℝ) (μr : ℝ) (n : ℕ) : ℝ :=
  if n ≤ S₁ then
    priorityClass1Weight lam₁ μr n /
      ∑ m ∈ Finset.range (S₁ + 1), priorityClass1Weight lam₁ μr m
  else 0

theorem priorityClass1Prob_def (S₁ : ℕ) (lam₁ : ℕ → ℝ) (μr : ℝ) (n : ℕ) :
    priorityClass1Prob S₁ lam₁ μr n =
      if n ≤ S₁ then
        priorityClass1Weight lam₁ μr n /
          ∑ m ∈ Finset.range (S₁ + 1), priorityClass1Weight lam₁ μr m
      else 0 := by
  unfold priorityClass1Prob; rfl

@[simp, grind =]
theorem priorityClass1Prob_apply (S₁ : ℕ) (lam₁ : ℕ → ℝ) (μr : ℝ) (n : ℕ) :
    priorityClass1Prob S₁ lam₁ μr n =
      if n ≤ S₁ then
        priorityClass1Weight lam₁ μr n /
          ∑ m ∈ Finset.range (S₁ + 1), priorityClass1Weight lam₁ μr m
      else 0 :=
  priorityClass1Prob_def S₁ lam₁ μr n

private lemma sum_priorityClass1Weight_pos {S₁ : ℕ} {lam₁ : ℕ → ℝ} {μr : ℝ}
    (h₁ : ∀ k < S₁, 0 ≤ lam₁ k) (hμ : 0 ≤ μr) :
    0 < ∑ m ∈ Finset.range (S₁ + 1), priorityClass1Weight lam₁ μr m := by
  have hmem : (0 : ℕ) ∈ Finset.range (S₁ + 1) := Finset.mem_range.mpr (Nat.succ_pos S₁)
  have hle : priorityClass1Weight lam₁ μr 0 ≤
      ∑ m ∈ Finset.range (S₁ + 1), priorityClass1Weight lam₁ μr m :=
    Finset.single_le_sum
      (fun m hm ↦ priorityClass1Weight_nonneg h₁ hμ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))
      hmem
  linarith [priorityClass1Weight_zero lam₁ μr]

/-- Explicit value of `P₁(0)` as the reciprocal of the Class-1 normalizing sum. -/
theorem priorityClass1Prob_zero (S₁ : ℕ) (lam₁ : ℕ → ℝ) (μr : ℝ) :
    priorityClass1Prob S₁ lam₁ μr 0 =
      (∑ m ∈ Finset.range (S₁ + 1), priorityClass1Weight lam₁ μr m)⁻¹ := by
  rw [priorityClass1Prob_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.zero_le S₁) h),
    priorityClass1Weight_zero, one_div]

/-- Multiplicative recurrence `P₁(n) = P₁(0) * (1 / μr) ^ n * ∏ k < n, lam₁ k` for `n ≤ S₁`. -/
theorem priorityClass1Prob_of_pos {S₁ : ℕ} {lam₁ : ℕ → ℝ} {μr : ℝ} {n : ℕ} (hn : n ≤ S₁) :
    priorityClass1Prob S₁ lam₁ μr n =
      priorityClass1Prob S₁ lam₁ μr 0 * priorityClass1Weight lam₁ μr n := by
  rw [priorityClass1Prob_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hn h),
    priorityClass1Prob_zero, div_eq_mul_inv, mul_comm]

/-- Nonnegativity of `priorityClass1Prob` under nonnegative rates. -/
theorem priorityClass1Prob_nonneg (S₁ : ℕ) {lam₁ : ℕ → ℝ} {μr : ℝ}
    (h₁ : ∀ k < S₁, 0 ≤ lam₁ k) (hμ : 0 ≤ μr) (n : ℕ) :
    0 ≤ priorityClass1Prob S₁ lam₁ μr n := by
  rw [priorityClass1Prob_apply]
  split_ifs with hn
  · exact div_nonneg (priorityClass1Weight_nonneg h₁ hμ hn)
      (sum_priorityClass1Weight_pos h₁ hμ).le
  · exact le_rfl

/-- Strict positivity of `priorityClass1Prob` for `n ≤ S₁` when rates are positive. -/
theorem priorityClass1Prob_pos {S₁ : ℕ} {lam₁ : ℕ → ℝ} {μr : ℝ}
    (h₁ : ∀ k < S₁, 0 < lam₁ k) (hμ : 0 < μr) {n : ℕ} (hn : n ≤ S₁) :
    0 < priorityClass1Prob S₁ lam₁ μr n := by
  rw [priorityClass1Prob_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hn h)]
  exact div_pos (priorityClass1Weight_pos h₁ hμ hn)
    (sum_priorityClass1Weight_pos (fun k hk ↦ (h₁ k hk).le) hμ.le)

/-- Normalization of `priorityClass1Prob` over `Fin (S₁ + 1)`. -/
theorem sum_priorityClass1Prob (S₁ : ℕ) {lam₁ : ℕ → ℝ} {μr : ℝ}
    (h₁ : ∀ k < S₁, 0 ≤ lam₁ k) (hμ : 0 ≤ μr) :
    ∑ n : Fin (S₁ + 1), priorityClass1Prob S₁ lam₁ μr n.1 = 1 := by
  have hsum_pos := sum_priorityClass1Weight_pos h₁ hμ
  rw [Fin.sum_univ_eq_sum_range (fun n ↦ priorityClass1Prob S₁ lam₁ μr n)]
  have hcongr :
      ∑ n ∈ Finset.range (S₁ + 1), priorityClass1Prob S₁ lam₁ μr n =
        ∑ n ∈ Finset.range (S₁ + 1),
          priorityClass1Weight lam₁ μr n /
            ∑ m ∈ Finset.range (S₁ + 1), priorityClass1Weight lam₁ μr m :=
    Finset.sum_congr rfl fun n hn ↦ by
      rw [priorityClass1Prob_apply,
        ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) h)]
  rw [hcongr, ← Finset.sum_div, div_self hsum_pos.ne']

/-! ### 3. Bitran–Caldentey Tridiagonal Matrices `A_k`, `B_k` and Column-Sum Identities -/

/-- Diagonal entry `a_{i, k}` of the Bitran–Caldentey matrix `A_k` (using the corrected condition
`i = 0 ∧ k = 0` for the sole idle state `(0, 0)`). -/
def bitranDiag (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ)
    (i : Fin (S₁ + 1)) (k : ℕ) : ℝ :=
  if i.1 = 0 ∧ k = 0 then effRate S₁ lam₁ 0 + effRate S₂ lam₂ 0
  else effRate S₁ lam₁ i.1 + effRate S₂ lam₂ k + μr

theorem bitranDiag_def (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ)
    (i : Fin (S₁ + 1)) (k : ℕ) :
    bitranDiag S₁ S₂ lam₁ lam₂ μr i k =
      if i.1 = 0 ∧ k = 0 then effRate S₁ lam₁ 0 + effRate S₂ lam₂ 0
      else effRate S₁ lam₁ i.1 + effRate S₂ lam₂ k + μr := by
  unfold bitranDiag; rfl

@[simp, grind =]
theorem bitranDiag_apply (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ)
    (i : Fin (S₁ + 1)) (k : ℕ) :
    bitranDiag S₁ S₂ lam₁ lam₂ μr i k =
      if i.1 = 0 ∧ k = 0 then effRate S₁ lam₁ 0 + effRate S₂ lam₂ 0
      else effRate S₁ lam₁ i.1 + effRate S₂ lam₂ k + μr :=
  bitranDiag_def S₁ S₂ lam₁ lam₂ μr i k

/-- Explicit four-case characterization of `bitranDiag` matching the corrected diagonal formula. -/
theorem bitranDiag_cases (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ)
    (i : Fin (S₁ + 1)) (k : ℕ) :
    (i.1 = 0 ∧ k = 0 → bitranDiag S₁ S₂ lam₁ lam₂ μr i k =
        effRate S₁ lam₁ 0 + effRate S₂ lam₂ 0) ∧
      (i.1 = 0 ∧ 0 < k → bitranDiag S₁ S₂ lam₁ lam₂ μr i k =
        effRate S₁ lam₁ 0 + effRate S₂ lam₂ k + μr) ∧
      (i.1 = S₁ ∧ (0 < S₁ ∨ 0 < k) → bitranDiag S₁ S₂ lam₁ lam₂ μr i k =
        effRate S₂ lam₂ k + μr) ∧
      (0 < i.1 ∧ i.1 < S₁ → bitranDiag S₁ S₂ lam₁ lam₂ μr i k =
        lam₁ i.1 + effRate S₂ lam₂ k + μr) := by
  refine ⟨fun ⟨hi, hk⟩ ↦ ?_, fun ⟨hi, hk⟩ ↦ ?_, fun ⟨hi, hne⟩ ↦ ?_, fun ⟨hi0, hi1⟩ ↦ ?_⟩
  · simp [bitranDiag_apply, hi, hk]
  · simp [bitranDiag_apply, hi, hk.ne']
  · have hcond : ¬ (i.1 = 0 ∧ k = 0) := by
      rcases hne with hS | hk <;> [exact fun h ↦ hS.ne' (hi ▸ h.1); exact fun h ↦ hk.ne' h.2]
    rw [bitranDiag_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hcond), hi,
      effRate_of_ge (le_refl S₁), zero_add]
  · have hcond : ¬ (i.1 = 0 ∧ k = 0) := fun h ↦ hi0.ne' h.1
    rw [bitranDiag_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hcond), effRate_of_lt hi1]

/-- Bitran–Caldentey tridiagonal matrix `A_k` of size `(S₁ + 1) × (S₁ + 1)` at Class-2 level `k`. -/
def bitranMatrixA (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ) (k : ℕ) :
    Matrix (Fin (S₁ + 1)) (Fin (S₁ + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i = j then bitranDiag S₁ S₂ lam₁ lam₂ μr i k
    else if j.1 = i.1 + 1 then -μr
    else if i.1 = j.1 + 1 then -lam₁ j.1
    else 0

theorem bitranMatrixA_def (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ) (k : ℕ) :
    bitranMatrixA S₁ S₂ lam₁ lam₂ μr k = Matrix.of fun i j ↦
      if i = j then bitranDiag S₁ S₂ lam₁ lam₂ μr i k
      else if j.1 = i.1 + 1 then -μr
      else if i.1 = j.1 + 1 then -lam₁ j.1
      else 0 := by
  unfold bitranMatrixA; rfl

@[simp, grind =]
theorem bitranMatrixA_apply (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ) (k : ℕ)
    (i j : Fin (S₁ + 1)) :
    bitranMatrixA S₁ S₂ lam₁ lam₂ μr k i j =
      if i = j then bitranDiag S₁ S₂ lam₁ lam₂ μr i k
      else if j.1 = i.1 + 1 then -μr
      else if i.1 = j.1 + 1 then -lam₁ j.1
      else 0 := by
  rw [bitranMatrixA_def, Matrix.of_apply]

/-- All-ones vector `e` of length `S₁ + 1`. -/
def onesVec (S₁ : ℕ) : Fin (S₁ + 1) → ℝ := fun _ ↦ 1

theorem onesVec_def (S₁ : ℕ) : onesVec S₁ = fun _ ↦ (1 : ℝ) := by
  unfold onesVec; rfl

@[simp, grind =]
theorem onesVec_apply (S₁ : ℕ) (i : Fin (S₁ + 1)) : onesVec S₁ i = 1 := by
  rw [onesVec_def]

/-- First standard basis vector `e₁` of length `S₁ + 1`. -/
def firstBasisVec (S₁ : ℕ) : Fin (S₁ + 1) → ℝ := fun i ↦ if i.1 = 0 then 1 else 0

theorem firstBasisVec_def (S₁ : ℕ) :
    firstBasisVec S₁ = fun i : Fin (S₁ + 1) ↦ if i.1 = 0 then (1 : ℝ) else 0 := by
  unfold firstBasisVec; rfl

@[simp, grind =]
theorem firstBasisVec_apply (S₁ : ℕ) (i : Fin (S₁ + 1)) :
    firstBasisVec S₁ i = if i.1 = 0 then 1 else 0 := by
  rw [firstBasisVec_def]

/-- Bitran–Caldentey matrix `B_k = A_k - effRate S₂ lam₂ k • e₁ e'`. -/
def bitranMatrixB (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ) (k : ℕ) :
    Matrix (Fin (S₁ + 1)) (Fin (S₁ + 1)) ℝ :=
  bitranMatrixA S₁ S₂ lam₁ lam₂ μr k -
    effRate S₂ lam₂ k • Matrix.vecMulVec (firstBasisVec S₁) (onesVec S₁)

theorem bitranMatrixB_def (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ) (k : ℕ) :
    bitranMatrixB S₁ S₂ lam₁ lam₂ μr k =
      bitranMatrixA S₁ S₂ lam₁ lam₂ μr k -
        effRate S₂ lam₂ k • Matrix.vecMulVec (firstBasisVec S₁) (onesVec S₁) := by
  unfold bitranMatrixB; rfl

@[simp, grind =]
theorem bitranMatrixB_apply (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ) (k : ℕ)
    (i j : Fin (S₁ + 1)) :
    bitranMatrixB S₁ S₂ lam₁ lam₂ μr k i j =
      bitranMatrixA S₁ S₂ lam₁ lam₂ μr k i j -
        effRate S₂ lam₂ k * firstBasisVec S₁ i := by
  rw [bitranMatrixB_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    onesVec_apply, mul_one, smul_eq_mul]

lemma sum_ite_of_eq {α : Type*} [Fintype α] (x : α) (p : α → Prop) [DecidablePred p]
    (f : α → ℝ) (hp : ∀ y, p y ↔ y = x) :
    ∑ y : α, (if p y then f y else 0) = f x := by
  rw [Finset.sum_eq_single x
    (fun y _ hy ↦ ite_eq_right_iff.mpr fun h ↦ absurd ((hp y).mp h) hy)
    (fun h ↦ absurd (Finset.mem_univ x) h),
    ite_eq_left_iff.mpr fun h ↦ absurd ((hp x).mpr rfl) h]

private lemma sum_ite_of_false {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (f : α → ℝ) (hp : ∀ y, ¬ p y) :
    ∑ y : α, (if p y then f y else 0) = 0 :=
  Finset.sum_eq_zero fun y _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hp y)

lemma vecMulVec_firstBasis_mulVec (S₁ : ℕ) (v : Fin (S₁ + 1) → ℝ) :
    Matrix.vecMulVec (firstBasisVec S₁) (onesVec S₁) *ᵥ v =
      (onesVec S₁ ⬝ᵥ v) • firstBasisVec S₁ := by
  rw [Matrix.vecMulVec_mulVec]
  ext i
  simp [MulOpposite.smul_eq_mul_unop, mul_comm]

lemma firstBasisVec_dotProduct (S₁ : ℕ) (v : Fin (S₁ + 1) → ℝ) :
    firstBasisVec S₁ ⬝ᵥ v = v 0 := by
  rw [dotProduct, Fin.sum_univ_succ]
  simp [firstBasisVec_apply, Fin.val_succ]

lemma onesVec_dotProduct_firstBasisVec (S₁ : ℕ) :
    onesVec S₁ ⬝ᵥ firstBasisVec S₁ = 1 := by
  rw [dotProduct, Fin.sum_univ_succ]
  simp [onesVec_apply, firstBasisVec_apply, Fin.val_succ]

/-- Decomposes column `j` of `bitranMatrixA` into diagonal, subdiagonal, and superdiagonal. -/
private lemma sum_col_bitranMatrixA (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ) (k : ℕ)
    (j : Fin (S₁ + 1)) :
    ∑ i : Fin (S₁ + 1), bitranMatrixA S₁ S₂ lam₁ lam₂ μr k i j =
      bitranDiag S₁ S₂ lam₁ lam₂ μr j k - effRate S₁ lam₁ j.1 +
        (if 0 < j.1 then -μr else 0) := by
  have hsplit : ∀ i : Fin (S₁ + 1),
      bitranMatrixA S₁ S₂ lam₁ lam₂ μr k i j =
        (if i = j then bitranDiag S₁ S₂ lam₁ lam₂ μr j k else 0) +
        (if j.1 + 1 = i.1 then -lam₁ j.1 else 0) +
        (if i.1 + 1 = j.1 then -μr else 0) := by
    intro i; rw [bitranMatrixA_apply]
    by_cases hij : i = j
    · subst hij
      have h1 : ¬ i.1 + 1 = i.1 := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]; ring
    · by_cases hsup : j.1 = i.1 + 1
      · have h1 : ¬ j.1 + 1 = i.1 := by omega
        have h2 : ¬ i.1 = j.1 + 1 := by omega
        have h3 : i.1 + 1 = j.1 := hsup.symm
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
          ite_eq_left_iff.mpr (fun h ↦ absurd hsup h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_left_iff.mpr (fun h ↦ absurd h3 h)]; ring
      · by_cases hsub : i.1 = j.1 + 1
        · have h1 : j.1 + 1 = i.1 := hsub.symm
          have h2 : ¬ i.1 + 1 = j.1 := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hsup),
            ite_eq_left_iff.mpr (fun h ↦ absurd hsub h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
            ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]; ring
        · have h1 : ¬ j.1 + 1 = i.1 := fun h ↦ hsub h.symm
          have h2 : ¬ i.1 + 1 = j.1 := fun h ↦ hsup h.symm
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hsup),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hsub),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]; ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have s1 : ∑ i : Fin (S₁ + 1), (if i = j then bitranDiag S₁ S₂ lam₁ lam₂ μr j k else 0) =
      bitranDiag S₁ S₂ lam₁ lam₂ μr j k :=
    sum_ite_of_eq j (· = j) _ fun _ ↦ Iff.rfl
  have s2 : ∑ i : Fin (S₁ + 1), (if j.1 + 1 = i.1 then -lam₁ j.1 else 0) =
      -effRate S₁ lam₁ j.1 := by
    by_cases hjS : j.1 < S₁
    · rw [effRate_of_lt hjS, sum_ite_of_eq ⟨j.1 + 1, Nat.lt_succ_of_le hjS⟩ _ _
        fun i ↦ ⟨fun h ↦ Fin.ext h.symm, fun h ↦ by simp [h]⟩]
    · rw [effRate_of_ge (Nat.not_lt.mp hjS), sum_ite_of_false _ _ fun i h ↦ hjS (by omega),
        neg_zero]
  have s3 : ∑ i : Fin (S₁ + 1), (if i.1 + 1 = j.1 then -μr else 0) =
      if 0 < j.1 then -μr else 0 := by
    by_cases hj0 : 0 < j.1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj0 h, sum_ite_of_eq ⟨j.1 - 1, by omega⟩ _ _
        fun i ↦ ⟨fun h ↦ Fin.ext (by simp; omega), fun h ↦ by simp [h]; omega⟩]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj0,
        sum_ite_of_false _ _ fun i h ↦ hj0 (by omega)]
  rw [s1, s2, s3]; ring

/-- Column-sum identity for `A_k`: at `k = 0`, `e' A_0 = λ₂(0) e'`; at `k ≥ 1`,
`e' A_k = λ₂(k) e' + μ_r e₁'`. -/
theorem onesVec_vecMul_bitranMatrixA (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ) (k : ℕ) :
    onesVec S₁ ᵥ* bitranMatrixA S₁ S₂ lam₁ lam₂ μr k =
      if k = 0 then effRate S₂ lam₂ 0 • onesVec S₁
      else effRate S₂ lam₂ k • onesVec S₁ + μr • firstBasisVec S₁ := by
  ext j
  simp only [Matrix.vecMul, dotProduct, onesVec_apply, one_mul]
  rw [sum_col_bitranMatrixA, bitranDiag_apply]
  by_cases hk0 : k = 0 <;> by_cases hj0 : j.1 = 0
  · simp [hk0, hj0, effRate_apply]
  · simp [hk0, hj0, Nat.pos_of_ne_zero hj0, effRate_apply]; ring
  · by_cases hkS : k < S₂ <;> simp [hk0, hj0, hkS, effRate_apply]; ring
  · by_cases hkS : k < S₂ <;> simp [hk0, hj0, hkS, Nat.pos_of_ne_zero hj0, effRate_apply]; ring

/-- Column-sum identity for `B_k`: `e' B_0 = 0`, and `e' B_k = μ_r e₁'` for `k ≥ 1`. -/
theorem onesVec_vecMul_bitranMatrixB (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ) (k : ℕ) :
    onesVec S₁ ᵥ* bitranMatrixB S₁ S₂ lam₁ lam₂ μr k =
      if k = 0 then 0 else μr • firstBasisVec S₁ := by
  rw [bitranMatrixB_def, Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_vecMulVec,
    onesVec_vecMul_bitranMatrixA, onesVec_dotProduct_firstBasisVec, one_smul]
  split_ifs with hk0
  · subst hk0; simp
  · simp

/-! ### 4. Right Nullvector `C_0` of `B_0`, Invertibility and Inverse Positivity of `B_k` -/

private noncomputable def bitranBackwardSeq (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ) (k : ℕ) :
    ℕ → ℝ
  | 0 => 1
  | m + 1 =>
    let i := S₁ - (m + 1)
    let x₁ := bitranBackwardSeq S₁ S₂ lam₁ lam₂ μr k m
    let x₂ := if m = 0 then 0 else bitranBackwardSeq S₁ S₂ lam₁ lam₂ μr k (m - 1)
    ((effRate S₁ lam₁ (i + 1) + effRate S₂ lam₂ k + μr) * x₁ - μr * x₂) / lam₁ i

private lemma bitranBackwardSeq_succ (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ) (k m : ℕ) :
    bitranBackwardSeq S₁ S₂ lam₁ lam₂ μr k (m + 1) =
      ((effRate S₁ lam₁ (S₁ - (m + 1) + 1) + effRate S₂ lam₂ k + μr) *
        bitranBackwardSeq S₁ S₂ lam₁ lam₂ μr k m -
        μr * (if m = 0 then 0 else bitranBackwardSeq S₁ S₂ lam₁ lam₂ μr k (m - 1))) /
        lam₁ (S₁ - (m + 1)) := by
  simp [bitranBackwardSeq]

private lemma bitranBackwardSeq_pos_and_bound (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ) (k : ℕ)
    (h₁ : ∀ i < S₁, 0 < lam₁ i) (h₂k : 0 ≤ effRate S₂ lam₂ k) (hμ : 0 < μr) :
    ∀ m ≤ S₁,
      0 < bitranBackwardSeq S₁ S₂ lam₁ lam₂ μr k m ∧
        μr * (if m = 0 then 0 else bitranBackwardSeq S₁ S₂ lam₁ lam₂ μr k (m - 1)) ≤
          effRate S₁ lam₁ (S₁ - m) * bitranBackwardSeq S₁ S₂ lam₁ lam₂ μr k m := by
  intro m
  induction m with
  | zero => intro _; simp [bitranBackwardSeq]
  | succ m ih =>
    intro hm
    obtain ⟨hm_pos, hm_bd⟩ := ih (Nat.le_of_succ_le hm)
    set i := S₁ - (m + 1)
    have hi_lt : i < S₁ := Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.succ_pos m) hm) (Nat.succ_pos m)
    have hlam_pos : 0 < lam₁ i := h₁ i hi_lt
    set x₁ := bitranBackwardSeq S₁ S₂ lam₁ lam₂ μr k m
    set x₂ := if m = 0 then 0 else bitranBackwardSeq S₁ S₂ lam₁ lam₂ μr k (m - 1)
    have hnum_ge : (effRate S₂ lam₂ k + μr) * x₁ ≤
        (effRate S₁ lam₁ (i + 1) + effRate S₂ lam₂ k + μr) * x₁ - μr * x₂ := by
      have hsub : μr * x₂ ≤ effRate S₁ lam₁ (i + 1) * x₁ := by
        simpa [show i + 1 = S₁ - m by omega] using hm_bd
      linarith
    have hnum_pos : 0 < (effRate S₁ lam₁ (i + 1) + effRate S₂ lam₂ k + μr) * x₁ - μr * x₂ :=
      lt_of_lt_of_le (mul_pos (add_pos_of_nonneg_of_pos h₂k hμ) hm_pos) hnum_ge
    have hnext_def := bitranBackwardSeq_succ S₁ S₂ lam₁ lam₂ μr k m
    have hmul_eq : lam₁ i * bitranBackwardSeq S₁ S₂ lam₁ lam₂ μr k (m + 1) =
        (effRate S₁ lam₁ (i + 1) + effRate S₂ lam₂ k + μr) * x₁ - μr * x₂ := by
      rw [hnext_def, mul_div_cancel₀ _ hlam_pos.ne']
    refine ⟨by rw [hnext_def]; exact div_pos hnum_pos hlam_pos, ?_⟩
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [effRate_of_lt hi_lt, hmul_eq]
    nlinarith [h₂k, hm_pos]

private noncomputable def bitranBackwardVec (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ) (k : ℕ) :
    Fin (S₁ + 1) → ℝ :=
  fun i ↦ bitranBackwardSeq S₁ S₂ lam₁ lam₂ μr k (S₁ - i.1)

private lemma bitranBackwardVec_pos (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ) (k : ℕ)
    (h₁ : ∀ i < S₁, 0 < lam₁ i) (h₂k : 0 ≤ effRate S₂ lam₂ k) (hμ : 0 < μr)
    (i : Fin (S₁ + 1)) : 0 < bitranBackwardVec S₁ S₂ lam₁ lam₂ μr k i :=
  (bitranBackwardSeq_pos_and_bound S₁ S₂ lam₁ lam₂ μr k h₁ h₂k hμ (S₁ - i.1) (Nat.sub_le _ _)).1

lemma bitranMatrixA_mulVec_apply (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ) (k : ℕ)
    (v : Fin (S₁ + 1) → ℝ) (i : Fin (S₁ + 1)) :
    (bitranMatrixA S₁ S₂ lam₁ lam₂ μr k *ᵥ v) i =
      (if _ : 0 < i.1 then
        -lam₁ (i.1 - 1) * v ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ else 0) +
      bitranDiag S₁ S₂ lam₁ lam₂ μr i k * v i +
      (if h : i.1 < S₁ then -μr * v ⟨i.1 + 1, Nat.lt_succ_of_le h⟩ else 0) := by
  simp only [Matrix.mulVec, dotProduct]
  have hsplit : ∀ j : Fin (S₁ + 1),
      bitranMatrixA S₁ S₂ lam₁ lam₂ μr k i j * v j =
        (if j.1 + 1 = i.1 then -lam₁ (i.1 - 1) * v j else 0) +
        (if j = i then bitranDiag S₁ S₂ lam₁ lam₂ μr i k * v i else 0) +
        (if j.1 = i.1 + 1 then -μr * v j else 0) := by
    intro j; rw [bitranMatrixA_apply]
    by_cases hij : i = j
    · subst hij
      have h1 : ¬ i.1 + 1 = i.1 := by omega
      have h2 : ¬ i.1 = i.1 + 1 := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]; ring
    · have hji : j ≠ i := Ne.symm hij
      by_cases hsup : j.1 = i.1 + 1
      · have h1 : ¬ j.1 + 1 = i.1 := by omega
        have h2 : ¬ i.1 = j.1 + 1 := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
          ite_eq_left_iff.mpr (fun h ↦ absurd hsup h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hji),
          ite_eq_left_iff.mpr (fun h ↦ absurd hsup h)]; ring
      · by_cases hsub : i.1 = j.1 + 1
        · have h1 : j.1 + 1 = i.1 := hsub.symm
          have hj : lam₁ j.1 = lam₁ (i.1 - 1) := congr_arg lam₁ (by omega : j.1 = i.1 - 1)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hsup),
            ite_eq_left_iff.mpr (fun h ↦ absurd hsub h),
            ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hji),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hsup), hj]; ring
        · have h1 : ¬ j.1 + 1 = i.1 := fun h ↦ hsub h.symm
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hsup),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hsub),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hji),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hsup)]; ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have s1 : ∑ j : Fin (S₁ + 1), (if j.1 + 1 = i.1 then -lam₁ (i.1 - 1) * v j else 0) =
      if h : 0 < i.1 then
        -lam₁ (i.1 - 1) * v ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ else 0 := by
    by_cases hi0 : 0 < i.1
    · simp only [hi0, ↓reduceDIte]
      exact sum_ite_of_eq ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩
        (fun j ↦ j.1 + 1 = i.1) (fun j ↦ -lam₁ (i.1 - 1) * v j)
        fun j ↦ ⟨fun h ↦ Fin.ext (by simp; omega), fun h ↦ by simp [h]; omega⟩
    · simp only [hi0, ↓reduceDIte]; exact sum_ite_of_false _ _ fun j h ↦ hi0 (by omega)
  have s2 : ∑ j : Fin (S₁ + 1), (if j = i then bitranDiag S₁ S₂ lam₁ lam₂ μr i k * v i else 0) =
      bitranDiag S₁ S₂ lam₁ lam₂ μr i k * v i :=
    sum_ite_of_eq i (· = i) _ fun _ ↦ Iff.rfl
  have s3 : ∑ j : Fin (S₁ + 1), (if j.1 = i.1 + 1 then -μr * v j else 0) =
      if h : i.1 < S₁ then -μr * v ⟨i.1 + 1, Nat.lt_succ_of_le h⟩ else 0 := by
    by_cases his : i.1 < S₁
    · simp only [his, ↓reduceDIte]
      exact sum_ite_of_eq ⟨i.1 + 1, Nat.lt_succ_of_le his⟩ (fun j ↦ j.1 = i.1 + 1)
        (fun j ↦ -μr * v j) fun j ↦ ⟨fun h ↦ Fin.ext h, fun h ↦ by simp [h]⟩
    · simp only [his, ↓reduceDIte]; exact sum_ite_of_false _ _ fun j h ↦ his (by omega)
  rw [s1, s2, s3]

private lemma bitranMatrixA_mulVec_of_pos (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ) (k : ℕ)
    (v : Fin (S₁ + 1) → ℝ) {i : Fin (S₁ + 1)} (hi : 0 < i.1) :
    (bitranMatrixA S₁ S₂ lam₁ lam₂ μr k *ᵥ v) i =
      -lam₁ (i.1 - 1) * v ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ +
      bitranDiag S₁ S₂ lam₁ lam₂ μr i k * v i +
      (if h : i.1 < S₁ then -μr * v ⟨i.1 + 1, Nat.lt_succ_of_le h⟩ else 0) := by
  rw [bitranMatrixA_mulVec_apply]; simp only [hi, ↓reduceDIte]

private lemma bitranMatrixA_mulVec_backward_of_pos (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ)
    (k : ℕ) (h₁ : ∀ i < S₁, 0 < lam₁ i) {i : Fin (S₁ + 1)} (hi : 0 < i.1) :
    (bitranMatrixA S₁ S₂ lam₁ lam₂ μr k *ᵥ
      bitranBackwardVec S₁ S₂ lam₁ lam₂ μr k) i = 0 := by
  let w := bitranBackwardVec S₁ S₂ lam₁ lam₂ μr k
  change (bitranMatrixA S₁ S₂ lam₁ lam₂ μr k *ᵥ w) i = 0
  rw [bitranMatrixA_mulVec_of_pos S₁ S₂ lam₁ lam₂ μr k w hi]
  set m := S₁ - i.1
  have hm_eq : S₁ - (i.1 - 1) = m + 1 := by omega
  have hlam_ne : lam₁ (i.1 - 1) ≠ 0 := (h₁ (i.1 - 1) (by omega)).ne'
  have hw_pred : w ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ =
      ((effRate S₁ lam₁ i.1 + effRate S₂ lam₂ k + μr) * w i -
        μr * (if hm0 : m = 0 then 0 else w ⟨i.1 + 1, by omega⟩)) / lam₁ (i.1 - 1) := by
    change bitranBackwardSeq S₁ S₂ lam₁ lam₂ μr k (S₁ - (i.1 - 1)) = _
    rw [hm_eq, bitranBackwardSeq_succ, show S₁ - (m + 1) + 1 = i.1 by omega,
      show S₁ - (m + 1) = i.1 - 1 by omega]
    change ((effRate S₁ lam₁ i.1 + effRate S₂ lam₂ k + μr) * w i -
        μr * (if m = 0 then 0 else bitranBackwardSeq S₁ S₂ lam₁ lam₂ μr k (m - 1))) /
        lam₁ (i.1 - 1) = _
    by_cases hm0 : m = 0
    · simp [hm0]
    · simp [hm0, w, bitranBackwardVec, show m - 1 = S₁ - (i.1 + 1) by omega]
  have hdiag : bitranDiag S₁ S₂ lam₁ lam₂ μr i k =
      effRate S₁ lam₁ i.1 + effRate S₂ lam₂ k + μr := by
    rw [bitranDiag_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hi.ne']
  rw [hw_pred, hdiag]
  by_cases his : i.1 < S₁
  · have hm0 : m ≠ 0 := by omega
    simp only [his, hm0, ↓reduceDIte]; field_simp [hlam_ne]; ring
  · have hm0 : m = 0 := by omega
    simp only [his, hm0, ↓reduceDIte]; field_simp [hlam_ne]; ring

private lemma bitranMatrixB_mulVec_backward_eq (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ)
    (k : ℕ) (h₁ : ∀ i < S₁, 0 < lam₁ i) :
    bitranMatrixB S₁ S₂ lam₁ lam₂ μr k *ᵥ bitranBackwardVec S₁ S₂ lam₁ lam₂ μr k =
      if k = 0 then 0 else (μr * bitranBackwardVec S₁ S₂ lam₁ lam₂ μr k 0) • firstBasisVec S₁ := by
  let w := bitranBackwardVec S₁ S₂ lam₁ lam₂ μr k
  change bitranMatrixB S₁ S₂ lam₁ lam₂ μr k *ᵥ w = _
  have hpos_rows : ∀ i : Fin (S₁ + 1), 0 < i.1 →
      (bitranMatrixB S₁ S₂ lam₁ lam₂ μr k *ᵥ w) i = 0 := by
    intro i hi
    rw [bitranMatrixB_def, Matrix.sub_mulVec, Pi.sub_apply, Matrix.smul_mulVec,
      vecMulVec_firstBasis_mulVec, Pi.smul_apply, Pi.smul_apply, firstBasisVec_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hi.ne'), smul_zero, smul_zero, sub_zero,
      bitranMatrixA_mulVec_backward_of_pos S₁ S₂ lam₁ lam₂ μr k h₁ hi]
  have hdot : onesVec S₁ ⬝ᵥ (bitranMatrixB S₁ S₂ lam₁ lam₂ μr k *ᵥ w) =
      (bitranMatrixB S₁ S₂ lam₁ lam₂ μr k *ᵥ w) 0 := by
    rw [dotProduct, Fin.sum_univ_succ]
    simp only [onesVec_apply, one_mul]
    rw [Finset.sum_eq_zero (fun i _ ↦ hpos_rows i.succ (Nat.succ_pos i.1)), add_zero]
  have hdot2 : onesVec S₁ ⬝ᵥ (bitranMatrixB S₁ S₂ lam₁ lam₂ μr k *ᵥ w) =
      if k = 0 then 0 else μr * w 0 := by
    rw [Matrix.dotProduct_mulVec, onesVec_vecMul_bitranMatrixB]
    split_ifs with hk0
    · simp
    · rw [smul_dotProduct, firstBasisVec_dotProduct, smul_eq_mul]
  have hrow0 : (bitranMatrixB S₁ S₂ lam₁ lam₂ μr k *ᵥ w) 0 = if k = 0 then 0 else μr * w 0 :=
    hdot.symm.trans hdot2
  ext i
  by_cases hi : i = 0
  · subst hi; rw [hrow0]; split_ifs <;> simp [firstBasisVec_apply, w]
  · have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero (fun h ↦ hi (Fin.ext h))
    rw [hpos_rows i hi_pos]; split_ifs <;> simp [firstBasisVec_apply, hi_pos.ne']

/-- Explicit strictly positive right nullvector `C_0` of `B_0`, normalized at `i = S₁` to `1`. -/
noncomputable def bitranNullVecC0 (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ) :
    Fin (S₁ + 1) → ℝ :=
  bitranBackwardVec S₁ S₂ lam₁ lam₂ μr 0

/-- Boundary normalization `C_0(S_1) = 1`. -/
theorem bitranNullVecC0_last (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ) :
    bitranNullVecC0 S₁ S₂ lam₁ lam₂ μr ⟨S₁, Nat.lt_succ_self S₁⟩ = 1 := by
  unfold bitranNullVecC0 bitranBackwardVec bitranBackwardSeq
  simp

/-- Every coordinate of `bitranNullVecC0` is strictly positive. -/
theorem bitranNullVecC0_pos (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ)
    (h₁ : ∀ i < S₁, 0 < lam₁ i) (h₂0 : 0 ≤ effRate S₂ lam₂ 0) (hμ : 0 < μr)
    (i : Fin (S₁ + 1)) : 0 < bitranNullVecC0 S₁ S₂ lam₁ lam₂ μr i := by
  unfold bitranNullVecC0
  exact bitranBackwardVec_pos S₁ S₂ lam₁ lam₂ μr 0 h₁ h₂0 hμ i

/-- `C_0` is a right nullvector of `B_0`: `B_0 *ᵥ C_0 = 0`. -/
theorem bitranMatrixB_zero_mulVec_bitranNullVecC0 (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ)
    (h₁ : ∀ i < S₁, 0 < lam₁ i) :
    bitranMatrixB S₁ S₂ lam₁ lam₂ μr 0 *ᵥ bitranNullVecC0 S₁ S₂ lam₁ lam₂ μr = 0 := by
  unfold bitranNullVecC0
  simpa using bitranMatrixB_mulVec_backward_eq S₁ S₂ lam₁ lam₂ μr 0 h₁

private lemma eq_smul_backwardVec_of_mulVec_pos_eq_zero (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ)
    (k : ℕ) (h₁ : ∀ i < S₁, 0 < lam₁ i) (x : Fin (S₁ + 1) → ℝ)
    (hx : ∀ i : Fin (S₁ + 1), 0 < i.1 → (bitranMatrixA S₁ S₂ lam₁ lam₂ μr k *ᵥ x) i = 0) :
    x = x ⟨S₁, Nat.lt_succ_self S₁⟩ • bitranBackwardVec S₁ S₂ lam₁ lam₂ μr k := by
  set c := x ⟨S₁, Nat.lt_succ_self S₁⟩
  let d := x - c • bitranBackwardVec S₁ S₂ lam₁ lam₂ μr k
  have hd_S : d ⟨S₁, Nat.lt_succ_self S₁⟩ = 0 := by
    simp [d, c, bitranBackwardVec, bitranBackwardSeq]
  have hd_pos : ∀ i : Fin (S₁ + 1), 0 < i.1 → (bitranMatrixA S₁ S₂ lam₁ lam₂ μr k *ᵥ d) i = 0 := by
    intro i hi
    simp only [d, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply]
    rw [hx i hi, bitranMatrixA_mulVec_backward_of_pos S₁ S₂ lam₁ lam₂ μr k h₁ hi,
      smul_zero, sub_zero]
  have hd_zero_rev : ∀ m ≤ S₁, d ⟨S₁ - m, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      cases m with
      | zero => simpa using hd_S
      | succ m =>
        have hm_le : m ≤ S₁ := Nat.le_of_succ_le hm
        have hd_m := ih m (Nat.lt_succ_self m) hm_le
        let i : Fin (S₁ + 1) := ⟨S₁ - m, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
        have hi_pos : 0 < i.1 := by dsimp [i]; omega
        have hrow := bitranMatrixA_mulVec_of_pos S₁ S₂ lam₁ lam₂ μr k d hi_pos
        have hsucc_zero :
            (if h : i.1 < S₁ then -μr * d ⟨i.1 + 1, Nat.lt_succ_of_le h⟩ else 0) = 0 := by
          split_ifs with his
          · have hm_pos : 0 < m := by dsimp [i] at his; omega
            have heq_idx : (⟨i.1 + 1, Nat.lt_succ_of_le his⟩ : Fin (S₁ + 1)) =
                ⟨S₁ - (m - 1), Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ := by
              ext; dsimp [i]; omega
            rw [heq_idx, ih (m - 1) (by omega) (le_trans (Nat.sub_le m 1) hm_le), mul_zero]
          · rfl
        have hrow_eq0 := hd_pos i hi_pos
        rw [hrow, hd_m, hsucc_zero, mul_zero, add_zero, add_zero] at hrow_eq0
        have hpred0 := (mul_eq_zero.mp hrow_eq0).resolve_left
          (neg_ne_zero.mpr (h₁ (i.1 - 1) (by omega)).ne')
        have hidx_eq : (⟨S₁ - (m + 1), Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ : Fin (S₁ + 1)) =
            ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ := by ext; dsimp [i]; omega
        rwa [hidx_eq]
  have hd_zero : d = 0 := by
    ext j
    have heq := hd_zero_rev (S₁ - j.1) (Nat.sub_le _ _)
    have hidx : (⟨S₁ - (S₁ - j.1), Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ : Fin (S₁ + 1)) = j := by
      ext; simp; omega
    rwa [hidx] at heq
  exact sub_eq_zero.mp hd_zero

lemma eq_smul_bitranNullVecC0_of_mulVec_pos_eq_zero (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ)
    (h₁ : ∀ i < S₁, 0 < lam₁ i) (x : Fin (S₁ + 1) → ℝ)
    (hx : ∀ i : Fin (S₁ + 1), 0 < i.1 → (bitranMatrixA S₁ S₂ lam₁ lam₂ μr 0 *ᵥ x) i = 0) :
    x = x ⟨S₁, Nat.lt_succ_self S₁⟩ • bitranNullVecC0 S₁ S₂ lam₁ lam₂ μr := by
  exact eq_smul_backwardVec_of_mulVec_pos_eq_zero S₁ S₂ lam₁ lam₂ μr 0 h₁ x hx

/-- Kernel characterization for `B_k` (`k ≥ 1`): `B_k *ᵥ x = 0 ↔ x = 0`. -/
theorem mulVec_bitranMatrixB_eq_zero_iff (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ) {k : ℕ}
    (hk : 1 ≤ k) (h₁ : ∀ i < S₁, 0 < lam₁ i) (h₂k : 0 ≤ effRate S₂ lam₂ k) (hμ : 0 < μr)
    (x : Fin (S₁ + 1) → ℝ) :
    bitranMatrixB S₁ S₂ lam₁ lam₂ μr k *ᵥ x = 0 ↔ x = 0 := by
  refine ⟨fun hBx ↦ ?_, fun hx ↦ by simp [hx]⟩
  have hdot : onesVec S₁ ⬝ᵥ (bitranMatrixB S₁ S₂ lam₁ lam₂ μr k *ᵥ x) = 0 := by
    rw [hBx, dotProduct_zero]
  rw [Matrix.dotProduct_mulVec, onesVec_vecMul_bitranMatrixB,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), smul_dotProduct,
    firstBasisVec_dotProduct, smul_eq_mul, mul_eq_zero] at hdot
  have hx0 : x 0 = 0 := hdot.resolve_left hμ.ne'
  have hA_pos : ∀ i : Fin (S₁ + 1), 0 < i.1 →
      (bitranMatrixA S₁ S₂ lam₁ lam₂ μr k *ᵥ x) i = 0 := by
    intro i hi
    have hBi : (bitranMatrixB S₁ S₂ lam₁ lam₂ μr k *ᵥ x) i = 0 := by rw [hBx]; rfl
    rwa [bitranMatrixB_def, Matrix.sub_mulVec, Pi.sub_apply, Matrix.smul_mulVec,
      vecMulVec_firstBasis_mulVec, Pi.smul_apply, Pi.smul_apply, firstBasisVec_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hi.ne'), smul_zero, smul_zero, sub_zero] at hBi
  have hx_smul := eq_smul_backwardVec_of_mulVec_pos_eq_zero S₁ S₂ lam₁ lam₂ μr k h₁ x hA_pos
  have hc0 : x ⟨S₁, Nat.lt_succ_self S₁⟩ = 0 := by
    have h0 := congr_fun hx_smul 0
    rw [hx0, Pi.smul_apply, smul_eq_mul, eq_comm, mul_eq_zero] at h0
    exact h0.resolve_right (bitranBackwardVec_pos S₁ S₂ lam₁ lam₂ μr k h₁ h₂k hμ 0).ne'
  rw [hx_smul, hc0, zero_smul]

/-- Invertibility of `B_k` for `k ≥ 1` under positive rates. -/
theorem isUnit_bitranMatrixB (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ) {k : ℕ}
    (hk : 1 ≤ k) (h₁ : ∀ i < S₁, 0 < lam₁ i) (h₂k : 0 ≤ effRate S₂ lam₂ k) (hμ : 0 < μr) :
    IsUnit (bitranMatrixB S₁ S₂ lam₁ lam₂ μr k) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  exact sub_eq_zero.mp ((mulVec_bitranMatrixB_eq_zero_iff S₁ S₂ lam₁ lam₂ μr hk h₁ h₂k hμ
    (x - y)).mp (by rw [Matrix.mulVec_sub, hxy, sub_self]))

private lemma bitranMatrixB_offDiag_nonpos (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ) (k : ℕ)
    (h₁ : ∀ i < S₁, 0 ≤ lam₁ i) (h₂k : 0 ≤ effRate S₂ lam₂ k) (hμ : 0 ≤ μr)
    {i j : Fin (S₁ + 1)} (hij : i ≠ j) :
    bitranMatrixB S₁ S₂ lam₁ lam₂ μr k i j ≤ 0 := by
  rw [bitranMatrixB_apply, bitranMatrixA_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
  have hterm2 : 0 ≤ effRate S₂ lam₂ k * firstBasisVec S₁ i := by
    rw [firstBasisVec_apply]; split_ifs <;> [exact mul_nonneg h₂k zero_le_one; simp]
  have hterm1 : (if j.1 = i.1 + 1 then -μr else if i.1 = j.1 + 1 then -lam₁ j.1 else 0) ≤ 0 := by
    split_ifs <;> [linarith; linarith [h₁ j.1 (by omega)]; exact le_rfl]
  linarith

private lemma bitranMatrixB_inv_mulVec_nonneg_aux (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ)
    {k : ℕ} (hk : 1 ≤ k) (h₁ : ∀ i < S₁, 0 < lam₁ i) (h₂k : 0 ≤ effRate S₂ lam₂ k)
    (hμ : 0 < μr) {x y : Fin (S₁ + 1) → ℝ}
    (hxy : bitranMatrixB S₁ S₂ lam₁ lam₂ μr k *ᵥ x = y) (hy : ∀ i, 0 ≤ y i) :
    ∀ i, 0 ≤ x i := by
  let w := bitranBackwardVec S₁ S₂ lam₁ lam₂ μr k
  have hw_pos : ∀ i, 0 < w i := bitranBackwardVec_pos S₁ S₂ lam₁ lam₂ μr k h₁ h₂k hμ
  have hBw : bitranMatrixB S₁ S₂ lam₁ lam₂ μr k *ᵥ w = (μr * w 0) • firstBasisVec S₁ := by
    have heq := bitranMatrixB_mulVec_backward_eq S₁ S₂ lam₁ lam₂ μr k h₁
    rwa [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))] at heq
  let r : Fin (S₁ + 1) → ℝ := fun i ↦ x i / w i
  obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  set c := r i₀
  by_cases hc : 0 ≤ c
  · exact fun i ↦ le_trans (mul_nonneg hc (hw_pos i).le)
      ((le_div_iff₀ (hw_pos i)).mp (hi₀_min i (Finset.mem_univ i)))
  · exfalso
    have hc_neg : c < 0 := lt_of_not_ge hc
    let z : Fin (S₁ + 1) → ℝ := x - c • w
    have hz_nonneg : ∀ j, 0 ≤ z j := fun j ↦ by
      have hle : c * w j ≤ x j := (le_div_iff₀ (hw_pos j)).mp (hi₀_min j (Finset.mem_univ j))
      change 0 ≤ x j - c * w j; linarith
    have hz_i₀ : z i₀ = 0 := by
      change x i₀ - (x i₀ / w i₀) * w i₀ = 0; rw [div_mul_cancel₀ _ (hw_pos i₀).ne', sub_self]
    have hBz : ∀ j, (bitranMatrixB S₁ S₂ lam₁ lam₂ μr k *ᵥ z) j =
        y j - c * (μr * w 0) * firstBasisVec S₁ j := fun j ↦ by
      simp only [z, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, hxy, hBw,
        smul_eq_mul]; ring
    have hz_down : ∀ d : ℕ, d ≤ i₀.1 →
        z ⟨i₀.1 - d, lt_of_le_of_lt (Nat.sub_le _ _) i₀.2⟩ = 0 := by
      intro d
      induction d with
      | zero => intro _; simpa using hz_i₀
      | succ d ih =>
        intro hd
        let i : Fin (S₁ + 1) := ⟨i₀.1 - d, lt_of_le_of_lt (Nat.sub_le _ _) i₀.2⟩
        have hi_pos : 0 < i.1 := by dsimp [i]; omega
        have hzi : z i = 0 := ih (Nat.le_of_succ_le hd)
        have hBzi_ge : 0 ≤ (bitranMatrixB S₁ S₂ lam₁ lam₂ μr k *ᵥ z) i := by
          rw [hBz, firstBasisVec_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hi_pos.ne'),
            mul_zero, sub_zero]
          exact hy i
        let jpred : Fin (S₁ + 1) := ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩
        have hjpred_ne : jpred ≠ i := fun h ↦ by
          have := Fin.val_eq_of_eq h; dsimp [jpred] at this; omega
        have hBzi_le : (bitranMatrixB S₁ S₂ lam₁ lam₂ μr k *ᵥ z) i ≤
            bitranMatrixB S₁ S₂ lam₁ lam₂ μr k i jpred * z jpred := by
          rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
            hzi, mul_zero, zero_add, ← Finset.add_sum_erase (Finset.univ.erase i) _
              (Finset.mem_erase.mpr ⟨hjpred_ne, Finset.mem_univ jpred⟩)]
          have hrest : ∑ j ∈ (Finset.univ.erase i).erase jpred,
              bitranMatrixB S₁ S₂ lam₁ lam₂ μr k i j * z j ≤ 0 := Finset.sum_nonpos fun j hj ↦
            mul_nonpos_of_nonpos_of_nonneg (bitranMatrixB_offDiag_nonpos S₁ S₂ lam₁ lam₂ μr k
              (fun n hn ↦ (h₁ n hn).le) h₂k hμ.le
              (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)).symm) (hz_nonneg j)
          linarith
        have hB_pred : bitranMatrixB S₁ S₂ lam₁ lam₂ μr k i jpred = -lam₁ (i.1 - 1) := by
          have h1 : jpred.1 ≠ i.1 + 1 := by dsimp [jpred]; omega
          have h2 : i.1 = jpred.1 + 1 := by dsimp [jpred]; omega
          rw [bitranMatrixB_apply, firstBasisVec_apply,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hi_pos.ne'), mul_zero, sub_zero,
            bitranMatrixA_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hjpred_ne.symm),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
            ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
        have hlam_pos : 0 < lam₁ (i.1 - 1) := h₁ (i.1 - 1) (by omega)
        rw [hB_pred] at hBzi_le
        have hprod0 : -lam₁ (i.1 - 1) * z jpred = 0 := le_antisymm
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam_pos.le) (hz_nonneg jpred))
          (le_trans hBzi_ge hBzi_le)
        have hz_pred0 := (mul_eq_zero.mp hprod0).resolve_left (neg_ne_zero.mpr hlam_pos.ne')
        rwa [show (⟨i₀.1 - (d + 1), lt_of_le_of_lt (Nat.sub_le _ _) i₀.2⟩ : Fin (S₁ + 1)) = jpred
          from Fin.ext (by dsimp [jpred, i]; omega)]
    have hz0 : z 0 = 0 := by simpa using hz_down i₀.1 (le_refl i₀.1)
    have hBz0_pos : 0 < (bitranMatrixB S₁ S₂ lam₁ lam₂ μr k *ᵥ z) 0 := by
      rw [hBz, firstBasisVec_apply, show (if (0 : Fin (S₁ + 1)).1 = 0 then (1 : ℝ) else 0) = 1
        by simp, mul_one]
      nlinarith [hy 0, mul_pos (neg_pos.mpr hc_neg) (mul_pos hμ (hw_pos 0))]
    have hBz0_le : (bitranMatrixB S₁ S₂ lam₁ lam₂ μr k *ᵥ z) 0 ≤ 0 := by
      rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0),
        hz0, mul_zero, zero_add]
      exact Finset.sum_nonpos fun j hj ↦ mul_nonpos_of_nonpos_of_nonneg
        (bitranMatrixB_offDiag_nonpos S₁ S₂ lam₁ lam₂ μr k (fun n hn ↦ (h₁ n hn).le) h₂k hμ.le
          (Finset.ne_of_mem_erase hj).symm) (hz_nonneg j)
    linarith

/-- Inverse nonnegativity of `B_k` (`k ≥ 1`): for `y ≥ 0`, `B_k⁻¹ *ᵥ y ≥ 0`. -/
theorem bitranMatrixB_inv_mulVec_nonneg (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ) {k : ℕ}
    (hk : 1 ≤ k) (h₁ : ∀ i < S₁, 0 < lam₁ i) (h₂k : 0 ≤ effRate S₂ lam₂ k) (hμ : 0 < μr)
    {y : Fin (S₁ + 1) → ℝ} (hy : ∀ i, 0 ≤ y i) (i : Fin (S₁ + 1)) :
    0 ≤ ((bitranMatrixB S₁ S₂ lam₁ lam₂ μr k)⁻¹ *ᵥ y) i := by
  have hdet : IsUnit (bitranMatrixB S₁ S₂ lam₁ lam₂ μr k).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_bitranMatrixB S₁ S₂ lam₁ lam₂ μr hk h₁ h₂k hμ)
  have hmul : bitranMatrixB S₁ S₂ lam₁ lam₂ μr k *ᵥ
      ((bitranMatrixB S₁ S₂ lam₁ lam₂ μr k)⁻¹ *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  exact bitranMatrixB_inv_mulVec_nonneg_aux S₁ S₂ lam₁ lam₂ μr hk h₁ h₂k hμ hmul hy i

/-- Strict inverse positivity of `B_k` (`k ≥ 1`) when `y` is strictly positive everywhere. -/
theorem bitranMatrixB_inv_mulVec_pos_of_pos (S₁ S₂ : ℕ) (lam₁ lam₂ : ℕ → ℝ) (μr : ℝ) {k : ℕ}
    (hk : 1 ≤ k) (h₁ : ∀ i < S₁, 0 < lam₁ i) (h₂k : 0 ≤ effRate S₂ lam₂ k) (hμ : 0 < μr)
    {y : Fin (S₁ + 1) → ℝ} (hy : ∀ i, 0 < y i) (i : Fin (S₁ + 1)) :
    0 < ((bitranMatrixB S₁ S₂ lam₁ lam₂ μr k)⁻¹ *ᵥ y) i := by
  let x := (bitranMatrixB S₁ S₂ lam₁ lam₂ μr k)⁻¹ *ᵥ y
  have hx_nonneg := bitranMatrixB_inv_mulVec_nonneg S₁ S₂ lam₁ lam₂ μr hk h₁ h₂k hμ
    (fun j ↦ (hy j).le)
  have hdet : IsUnit (bitranMatrixB S₁ S₂ lam₁ lam₂ μr k).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_bitranMatrixB S₁ S₂ lam₁ lam₂ μr hk h₁ h₂k hμ)
  have hmul : bitranMatrixB S₁ S₂ lam₁ lam₂ μr k *ᵥ x = y := by
    simp only [x, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  by_contra hle
  have hxi0 : x i = 0 := le_antisymm (not_lt.mp hle) (hx_nonneg i)
  have hBxi_le : (bitranMatrixB S₁ S₂ lam₁ lam₂ μr k *ᵥ x) i ≤ 0 := by
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      hxi0, mul_zero, zero_add]
    exact Finset.sum_nonpos fun j hj ↦ mul_nonpos_of_nonpos_of_nonneg
      (bitranMatrixB_offDiag_nonpos S₁ S₂ lam₁ lam₂ μr k (fun n hn ↦ (h₁ n hn).le) h₂k hμ.le
        (Finset.ne_of_mem_erase hj).symm) (hx_nonneg j)
  linarith [show 0 < (bitranMatrixB S₁ S₂ lam₁ lam₂ μr k *ᵥ x) i by rw [hmul]; exact hy i]

end Papers.arxiv_2308_12640
