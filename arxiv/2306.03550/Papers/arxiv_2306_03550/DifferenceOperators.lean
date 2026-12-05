module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bosco García-Archilla, Volker John, Julia
   Novo, "Second order error bounds for POD-ROM methods based on first order divided
   differences", arXiv:2306.03550, https://arxiv.org/abs/2306.03550v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Backward Difference Operators, Truncation Bounds, and Discrete Gronwall Inequality

Formalization of the discrete backward divided difference operators, snapshot mean options,
pointwise-in-time stability bounds in terms of first-order divided differences, consistency
truncation estimates for $\mathrm{BDF}1$ and $\mathrm{BDF}2$, and the discrete Gronwall lemma
from García-Archilla, John, and Novo (`arXiv:2306.03550`).

## Main declarations

- `Papers.arxiv_2306_03550.backwardDiff1`, `Papers.arxiv_2306_03550.backwardDiff2`,
  `Papers.arxiv_2306_03550.bdfStepDiff`: first-order, second-order, and combined $\mathrm{BDF}$
  backward difference operators on vector-valued sequences.
- `Papers.arxiv_2306_03550.snapshotMean`, `Papers.arxiv_2306_03550.InitialSnapshotOption`,
  `Papers.arxiv_2306_03550.initialSnapshot`, `Papers.arxiv_2306_03550.tildeC`:
  snapshot arithmetic mean and initial POD snapshot selection constants.
- `Papers.arxiv_2306_03550.norm_sq_le_init_add_sum_backwardDiff1`,
  `Papers.arxiv_2306_03550.norm_sq_le_mean_add_sum_backwardDiff1`,
  `Papers.arxiv_2306_03550.norm_sq_le_initialSnapshot_add_sum_backwardDiff1`:
  pointwise-in-time norm-squared bounds in Banach spaces.
- `Papers.arxiv_2306_03550.norm_deriv_sub_backwardDiff1_le`,
  `Papers.arxiv_2306_03550.norm_deriv_sub_backwardDiff2_le`:
  truncation error bounds for $D^1$ and $D^2$ on smooth Banach-space curves.
- `Papers.arxiv_2306_03550.discrete_gronwall_le_exp`:
  discrete Gronwall inequality with exponential constant $\exp(4)$ for $\Delta t \le T / 4$.

## Source correspondence

- `temporal_POD_arxiv.tex` (`arXiv:2306.03550v1`):
  - Section 2 & Section 3 (unnumbered displays): `backwardDiff1`, `backwardDiff2`, `bdfStepDiff`,
    `snapshotMean`, `InitialSnapshotOption`, `initialSnapshot`, `tildeC`.
  - :
    `norm_sq_le_init_add_sum_backwardDiff1`, `norm_sq_le_mean_add_sum_backwardDiff1`,
    `norm_sq_le_initialSnapshot_add_sum_backwardDiff1`.
  - :
    `norm_deriv_sub_backwardDiff1_le`, `norm_deriv_sub_backwardDiff2_le`.
  -  (Step applying Heywood–Rannacher Lemma 5.1): `discrete_gronwall_le_exp`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Interval

namespace Papers.arxiv_2306_03550

section DifferenceOperators

/-- First-order backward divided difference operator
$D^1 v^n = \Delta t^{-1}(v^n - v^{n-1})$ on a sequence in a real vector space. -/
noncomputable def backwardDiff1 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Δt : ℝ) (v : ℕ → V) (n : ℕ) : V :=
  Δt⁻¹ • (v n - v (n - 1))

/-- Definitional unfolding of `backwardDiff1`. -/
lemma backwardDiff1_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Δt : ℝ) (v : ℕ → V) (n : ℕ) :
    backwardDiff1 Δt v n = Δt⁻¹ • (v n - v (n - 1)) := rfl

/-- Evaluation of `backwardDiff1` at `n + 1`. -/
@[simp]
lemma backwardDiff1_succ {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Δt : ℝ) (v : ℕ → V) (n : ℕ) :
    backwardDiff1 Δt v (n + 1) = Δt⁻¹ • (v (n + 1) - v n) := rfl

/-- Evaluation of `backwardDiff1` at `n = 1`. -/
@[simp]
lemma backwardDiff1_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Δt : ℝ) (v : ℕ → V) :
    backwardDiff1 Δt v 1 = Δt⁻¹ • (v 1 - v 0) := rfl

/-- Evaluation of `backwardDiff1` at `n = 0`. -/
@[simp]
lemma backwardDiff1_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Δt : ℝ) (v : ℕ → V) :
    backwardDiff1 Δt v 0 = 0 := by
  simp [backwardDiff1]

/-- Second-order backward divided difference operator
$D^2 v^n = \Delta t^{-1}(\frac{3}{2} v^n - 2 v^{n-1} + \frac{1}{2} v^{n-2})$
on a sequence in a real vector space. -/
noncomputable def backwardDiff2 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Δt : ℝ) (v : ℕ → V) (n : ℕ) : V :=
  Δt⁻¹ • ((3 / 2 : ℝ) • v n - (2 : ℝ) • v (n - 1) + (1 / 2 : ℝ) • v (n - 2))

/-- Definitional unfolding of `backwardDiff2`. -/
lemma backwardDiff2_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Δt : ℝ) (v : ℕ → V) (n : ℕ) :
    backwardDiff2 Δt v n =
      Δt⁻¹ • ((3 / 2 : ℝ) • v n - (2 : ℝ) • v (n - 1) + (1 / 2 : ℝ) • v (n - 2)) := rfl

/-- Evaluation of `backwardDiff2` at `n + 2`. -/
@[simp]
lemma backwardDiff2_add_two {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Δt : ℝ) (v : ℕ → V) (n : ℕ) :
    backwardDiff2 Δt v (n + 2) =
      Δt⁻¹ • ((3 / 2 : ℝ) • v (n + 2) - (2 : ℝ) • v (n + 1) + (1 / 2 : ℝ) • v n) := rfl

/-- For `2 ≤ n`, the second-order backward difference decomposes as
$D^2 v^n = \frac{3}{2} D^1 v^n - \frac{1}{2} D^1 v^{n-1}$. -/
lemma backwardDiff2_eq_linearComb_backwardDiff1 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Δt : ℝ) (v : ℕ → V) {n : ℕ} (hn : 2 ≤ n) :
    backwardDiff2 Δt v n =
      (3 / 2 : ℝ) • backwardDiff1 Δt v n - (1 / 2 : ℝ) • backwardDiff1 Δt v (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hm1 : m + 2 - 1 = m + 1 := by omega
  rw [hm1]
  simp only [backwardDiff2_add_two, backwardDiff1_succ]
  module

/-- Combined backward difference operator $D v^n$, equal to $D^1 v^1$ for $n = 1$ and
$D^2 v^n$ for $n \ge 2$. -/
noncomputable def bdfStepDiff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Δt : ℝ) (v : ℕ → V) (n : ℕ) : V :=
  if n = 1 then backwardDiff1 Δt v 1 else backwardDiff2 Δt v n

/-- Definitional unfolding of `bdfStepDiff`. -/
lemma bdfStepDiff_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Δt : ℝ) (v : ℕ → V) (n : ℕ) :
    bdfStepDiff Δt v n = if n = 1 then backwardDiff1 Δt v 1 else backwardDiff2 Δt v n := rfl

/-- At `n = 1`, `bdfStepDiff` reduces to `backwardDiff1`. -/
@[simp]
lemma bdfStepDiff_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Δt : ℝ) (v : ℕ → V) :
    bdfStepDiff Δt v 1 = backwardDiff1 Δt v 1 := rfl

/-- For `2 ≤ n`, `bdfStepDiff` reduces to `backwardDiff2`. -/
@[simp]
lemma bdfStepDiff_of_two_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Δt : ℝ) (v : ℕ → V) {n : ℕ} (hn : 2 ≤ n) :
    bdfStepDiff Δt v n = backwardDiff2 Δt v n := by
  have hn1 : n ≠ 1 := by omega
  simp [bdfStepDiff, hn1]

/-- Arithmetic mean $\overline{z} = \frac{1}{M+1} \sum_{j=0}^M z^j$ of $M + 1$ snapshots. -/
noncomputable def snapshotMean {V : Type*} [AddCommGroup V] [Module ℝ V]
    (M : ℕ) (z : ℕ → V) : V :=
  ((M + 1 : ℕ) : ℝ)⁻¹ • ∑ j ∈ Finset.range (M + 1), z j

/-- Definitional unfolding of `snapshotMean`. -/
lemma snapshotMean_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (M : ℕ) (z : ℕ → V) :
    snapshotMean M z = ((M + 1 : ℕ) : ℝ)⁻¹ • ∑ j ∈ Finset.range (M + 1), z j := rfl

/-- Choice of initial POD snapshot element $w_0$: either the initial value $z^0$ or the
snapshot average $\overline{z}$. -/
inductive InitialSnapshotOption where
  /-- Use the initial snapshot $w_0 = z^0$. -/
  | initValue
  /-- Use the snapshot mean $w_0 = \overline{z}$. -/
  | meanValue
  deriving DecidableEq, Repr

/-- Selected initial snapshot vector $w_0$ corresponding to an `InitialSnapshotOption`. -/
noncomputable def initialSnapshot {V : Type*} [AddCommGroup V] [Module ℝ V]
    (opt : InitialSnapshotOption) (M : ℕ) (z : ℕ → V) : V :=
  match opt with
  | .initValue => z 0
  | .meanValue => snapshotMean M z

/-- Evaluation of `initialSnapshot` for `.initValue`. -/
@[simp]
lemma initialSnapshot_initValue {V : Type*} [AddCommGroup V] [Module ℝ V]
    (M : ℕ) (z : ℕ → V) :
    initialSnapshot .initValue M z = z 0 := rfl

/-- Evaluation of `initialSnapshot` for `.meanValue`. -/
@[simp]
lemma initialSnapshot_meanValue {V : Type*} [AddCommGroup V] [Module ℝ V]
    (M : ℕ) (z : ℕ → V) :
    initialSnapshot .meanValue M z = snapshotMean M z := rfl

/-- Constant $\tilde{C}$ associated with the choice of initial snapshot ($\tilde{C} = 1$ for
$w_0 = z^0$ and $\tilde{C} = 4$ for $w_0 = \overline{z}$). -/
def tildeC : InitialSnapshotOption → ℝ
  | .initValue => 1
  | .meanValue => 4

/-- Value of `tildeC` on `.initValue`. -/
@[simp]
lemma tildeC_initValue : tildeC .initValue = 1 := rfl

/-- Value of `tildeC` on `.meanValue`. -/
@[simp]
lemma tildeC_meanValue : tildeC .meanValue = 4 := rfl

/-- Positivity of `tildeC opt` for every initial snapshot choice. -/
lemma tildeC_pos (opt : InitialSnapshotOption) : 0 < tildeC opt := by
  cases opt <;> norm_num

end DifferenceOperators

section SnapshotBounds

private lemma sub_zero_eq_smul_sum_backwardDiff1 {V : Type*} [AddCommGroup V] [Module ℝ V]
    {Δt : ℝ} (hΔt : Δt ≠ 0) (z : ℕ → V) (k : ℕ) :
    z k - z 0 = Δt • ∑ n ∈ Finset.Icc 1 k, backwardDiff1 Δt z n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnotmem, smul_add, ← ih, backwardDiff1_succ,
      smul_smul, mul_inv_cancel₀ hΔt, one_smul]
    abel

private lemma norm_sub_zero_le_sum_backwardDiff1 {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] {Δt : ℝ} (hΔt : 0 < Δt) (z : ℕ → B) {k M : ℕ} (hk : k ≤ M) :
    ‖z k - z 0‖ ≤ Δt * ∑ n ∈ Finset.Icc 1 M, ‖backwardDiff1 Δt z n‖ := by
  rw [sub_zero_eq_smul_sum_backwardDiff1 hΔt.ne' z k, norm_smul, Real.norm_of_nonneg hΔt.le]
  gcongr
  calc
    ‖∑ n ∈ Finset.Icc 1 k, backwardDiff1 Δt z n‖
      ≤ ∑ n ∈ Finset.Icc 1 k, ‖backwardDiff1 Δt z n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 M, ‖backwardDiff1 Δt z n‖ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.Icc_subset_Icc_right hk
      · intro _ _ _; exact norm_nonneg _

private lemma norm_zero_sub_mean_le_sum_backwardDiff1 {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] {Δt : ℝ} (hΔt : 0 < Δt) (z : ℕ → B) (M : ℕ) :
    ‖z 0 - snapshotMean M z‖ ≤ Δt * ∑ n ∈ Finset.Icc 1 M, ‖backwardDiff1 Δt z n‖ := by
  have hM1 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  have hdiff : z 0 - snapshotMean M z =
      ((M + 1 : ℕ) : ℝ)⁻¹ • ∑ j ∈ Finset.range (M + 1), (z 0 - z j) := by
    rw [snapshotMean_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hM1.ne', one_smul]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM1.le)]
  have hsum : ‖∑ j ∈ Finset.range (M + 1), (z 0 - z j)‖ ≤
      ((M + 1 : ℕ) : ℝ) * (Δt * ∑ n ∈ Finset.Icc 1 M, ‖backwardDiff1 Δt z n‖) := by
    calc
      ‖∑ j ∈ Finset.range (M + 1), (z 0 - z j)‖
        ≤ ∑ j ∈ Finset.range (M + 1), ‖z 0 - z j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range (M + 1),
            (Δt * ∑ n ∈ Finset.Icc 1 M, ‖backwardDiff1 Δt z n‖) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [norm_sub_rev]
          exact norm_sub_zero_le_sum_backwardDiff1 hΔt z
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      _ = ((M + 1 : ℕ) : ℝ) * (Δt * ∑ n ∈ Finset.Icc 1 M, ‖backwardDiff1 Δt z n‖) := by
          simp [nsmul_eq_mul]
  calc
    ((M + 1 : ℕ) : ℝ)⁻¹ * ‖∑ j ∈ Finset.range (M + 1), (z 0 - z j)‖
      ≤ ((M + 1 : ℕ) : ℝ)⁻¹ *
          (((M + 1 : ℕ) : ℝ) * (Δt * ∑ n ∈ Finset.Icc 1 M, ‖backwardDiff1 Δt z n‖)) := by
        gcongr
    _ = Δt * ∑ n ∈ Finset.Icc 1 M, ‖backwardDiff1 Δt z n‖ := by
        rw [← mul_assoc, inv_mul_cancel₀ hM1.ne', one_mul]

private lemma sq_dt_mul_sum_le {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (T : ℝ) {M : ℕ} (hM : 0 < M) (z : ℕ → B) :
    ((T / (M : ℝ)) * ∑ n ∈ Finset.Icc 1 M, ‖backwardDiff1 (T / (M : ℝ)) z n‖) ^ 2 ≤
      (T ^ 2 / (M : ℝ)) * ∑ n ∈ Finset.Icc 1 M, ‖backwardDiff1 (T / (M : ℝ)) z n‖ ^ 2 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hcs : (∑ n ∈ Finset.Icc 1 M, ‖backwardDiff1 (T / (M : ℝ)) z n‖) ^ 2 ≤
      (M : ℝ) * ∑ n ∈ Finset.Icc 1 M, ‖backwardDiff1 (T / (M : ℝ)) z n‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 M)
      (fun _ ↦ (1 : ℝ)) (fun n ↦ ‖backwardDiff1 (T / (M : ℝ)) z n‖)
    simpa [Nat.card_Icc] using h
  calc
    ((T / (M : ℝ)) * ∑ n ∈ Finset.Icc 1 M, ‖backwardDiff1 (T / (M : ℝ)) z n‖) ^ 2
      = (T / (M : ℝ)) ^ 2 * (∑ n ∈ Finset.Icc 1 M, ‖backwardDiff1 (T / (M : ℝ)) z n‖) ^ 2 := by
        ring
    _ ≤ (T / (M : ℝ)) ^ 2 *
          ((M : ℝ) * ∑ n ∈ Finset.Icc 1 M, ‖backwardDiff1 (T / (M : ℝ)) z n‖ ^ 2) := by
        gcongr
    _ = (T ^ 2 / (M : ℝ)) * ∑ n ∈ Finset.Icc 1 M, ‖backwardDiff1 (T / (M : ℝ)) z n‖ ^ 2 := by
        field_simp [hM_pos.ne']

/-- Pointwise-in-time norm-squared bound in terms of the initial snapshot $z^0$ and the
discrete $L^2$ norm of first-order backward differences. -/
theorem norm_sq_le_init_add_sum_backwardDiff1 {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] {T : ℝ} (hT : 0 < T) {M : ℕ} (hM : 0 < M) (z : ℕ → B) :
    ∀ k ≤ M, ‖z k‖ ^ 2 ≤ 2 * ‖z 0‖ ^ 2 +
      (2 * T ^ 2 / (M : ℝ)) * ∑ n ∈ Finset.Icc 1 M, ‖backwardDiff1 (T / (M : ℝ)) z n‖ ^ 2 := by
  intro k hk
  have hΔt : 0 < T / (M : ℝ) := div_pos hT (Nat.cast_pos.mpr hM)
  set S := (T / (M : ℝ)) * ∑ n ∈ Finset.Icc 1 M, ‖backwardDiff1 (T / (M : ℝ)) z n‖
  have hzk : ‖z k‖ ≤ ‖z 0‖ + S := by
    calc
      ‖z k‖ = ‖z 0 + (z k - z 0)‖ := by rw [add_sub_cancel]
      _ ≤ ‖z 0‖ + ‖z k - z 0‖ := norm_add_le _ _
      _ ≤ ‖z 0‖ + S := by gcongr; exact norm_sub_zero_le_sum_backwardDiff1 hΔt z hk
  have hsq : ‖z k‖ ^ 2 ≤ (‖z 0‖ + S) ^ 2 := by gcongr
  have hquad : (‖z 0‖ + S) ^ 2 ≤ 2 * ‖z 0‖ ^ 2 + 2 * S ^ 2 := by
    nlinarith [sq_nonneg (‖z 0‖ - S)]
  have hS2 : 2 * S ^ 2 ≤
      (2 * T ^ 2 / (M : ℝ)) * ∑ n ∈ Finset.Icc 1 M, ‖backwardDiff1 (T / (M : ℝ)) z n‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left (sq_dt_mul_sum_le T hM z) (by norm_num : (0 : ℝ) ≤ 2)
    linarith [show 2 * ((T ^ 2 / (M : ℝ)) *
        ∑ n ∈ Finset.Icc 1 M, ‖backwardDiff1 (T / (M : ℝ)) z n‖ ^ 2) =
      (2 * T ^ 2 / (M : ℝ)) *
        ∑ n ∈ Finset.Icc 1 M, ‖backwardDiff1 (T / (M : ℝ)) z n‖ ^ 2 by ring]
  linarith

/-- Pointwise-in-time norm-squared bound in terms of the snapshot arithmetic mean $\overline{z}$
and the discrete $L^2$ norm of first-order backward differences. -/
theorem norm_sq_le_mean_add_sum_backwardDiff1 {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] {T : ℝ} (hT : 0 < T) {M : ℕ} (hM : 0 < M) (z : ℕ → B) :
    ∀ k ≤ M, ‖z k‖ ^ 2 ≤ 2 * ‖snapshotMean M z‖ ^ 2 +
      (8 * T ^ 2 / (M : ℝ)) * ∑ n ∈ Finset.Icc 1 M, ‖backwardDiff1 (T / (M : ℝ)) z n‖ ^ 2 := by
  intro k hk
  have hΔt : 0 < T / (M : ℝ) := div_pos hT (Nat.cast_pos.mpr hM)
  set S := (T / (M : ℝ)) * ∑ n ∈ Finset.Icc 1 M, ‖backwardDiff1 (T / (M : ℝ)) z n‖
  have hzk : ‖z k‖ ≤ ‖snapshotMean M z‖ + 2 * S := by
    calc
      ‖z k‖ = ‖snapshotMean M z + (z 0 - snapshotMean M z) + (z k - z 0)‖ := by
        congr 1; abel
      _ ≤ ‖snapshotMean M z + (z 0 - snapshotMean M z)‖ + ‖z k - z 0‖ := norm_add_le _ _
      _ ≤ ‖snapshotMean M z‖ + ‖z 0 - snapshotMean M z‖ + ‖z k - z 0‖ := by
        gcongr; exact norm_add_le _ _
      _ ≤ ‖snapshotMean M z‖ + S + S := by
        gcongr
        · exact norm_zero_sub_mean_le_sum_backwardDiff1 hΔt z M
        · exact norm_sub_zero_le_sum_backwardDiff1 hΔt z hk
      _ = ‖snapshotMean M z‖ + 2 * S := by ring
  have hsq : ‖z k‖ ^ 2 ≤ (‖snapshotMean M z‖ + 2 * S) ^ 2 := by gcongr
  have hquad : (‖snapshotMean M z‖ + 2 * S) ^ 2 ≤ 2 * ‖snapshotMean M z‖ ^ 2 + 8 * S ^ 2 := by
    nlinarith [sq_nonneg (‖snapshotMean M z‖ - 2 * S)]
  have hS2 : 8 * S ^ 2 ≤
      (8 * T ^ 2 / (M : ℝ)) * ∑ n ∈ Finset.Icc 1 M, ‖backwardDiff1 (T / (M : ℝ)) z n‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left (sq_dt_mul_sum_le T hM z) (by norm_num : (0 : ℝ) ≤ 8)
    linarith [show 8 * ((T ^ 2 / (M : ℝ)) *
        ∑ n ∈ Finset.Icc 1 M, ‖backwardDiff1 (T / (M : ℝ)) z n‖ ^ 2) =
      (8 * T ^ 2 / (M : ℝ)) *
        ∑ n ∈ Finset.Icc 1 M, ‖backwardDiff1 (T / (M : ℝ)) z n‖ ^ 2 by ring]
  linarith

/-- Unified pointwise-in-time norm-squared bound in terms of `initialSnapshot opt M z` and
`tildeC opt` ($\tilde{C} = 1$ for $z^0$, $\tilde{C} = 4$ for $\overline{z}$). -/
theorem norm_sq_le_initialSnapshot_add_sum_backwardDiff1 {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] (opt : InitialSnapshotOption) {T : ℝ} (hT : 0 < T) {M : ℕ}
    (hM : 0 < M) (z : ℕ → B) :
    ∀ k ≤ M, ‖z k‖ ^ 2 ≤ 2 * ‖initialSnapshot opt M z‖ ^ 2 +
      (2 * tildeC opt * T ^ 2 / (M : ℝ)) *
        ∑ n ∈ Finset.Icc 1 M, ‖backwardDiff1 (T / (M : ℝ)) z n‖ ^ 2 := by
  cases opt with
  | initValue =>
    simpa [initialSnapshot, tildeC] using norm_sq_le_init_add_sum_backwardDiff1 hT hM z
  | meanValue =>
    have h := norm_sq_le_mean_add_sum_backwardDiff1 hT hM z
    have hcoef : (2 * (4 : ℝ) * T ^ 2 / (M : ℝ)) = 8 * T ^ 2 / (M : ℝ) := by ring
    simpa [initialSnapshot, tildeC, hcoef] using h

end SnapshotBounds

section Consistency

private lemma intervalIntegral_nonneg_mul_le_sqrt_mul_sqrt {a b : ℝ} (hab : a ≤ b)
    {p q : ℝ → ℝ} (hp : ContinuousOn p (Set.Icc a b)) (hq : ContinuousOn q (Set.Icc a b))
    (hp_nn : ∀ t ∈ Set.Icc a b, 0 ≤ p t) (hq_nn : ∀ t ∈ Set.Icc a b, 0 ≤ q t) :
    ∫ t in a..b, p t * q t ≤
      Real.sqrt (∫ t in a..b, p t ^ 2) * Real.sqrt (∫ t in a..b, q t ^ 2) := by
  set P := ∫ t in a..b, p t ^ 2
  set Q := ∫ t in a..b, q t ^ 2
  have hp2_int : IntervalIntegrable (fun t ↦ p t ^ 2) MeasureTheory.volume a b :=
    (hp.pow 2).intervalIntegrable_of_Icc hab
  have hq2_int : IntervalIntegrable (fun t ↦ q t ^ 2) MeasureTheory.volume a b :=
    (hq.pow 2).intervalIntegrable_of_Icc hab
  have hpq_int : IntervalIntegrable (fun t ↦ p t * q t) MeasureTheory.volume a b :=
    (hp.mul hq).intervalIntegrable_of_Icc hab
  have hP_nn : 0 ≤ P :=
    intervalIntegral.integral_nonneg hab fun t _ ↦ sq_nonneg (p t)
  have hQ_nn : 0 ≤ Q :=
    intervalIntegral.integral_nonneg hab fun t _ ↦ sq_nonneg (q t)
  have heps : ∀ ε : ℝ, 0 < ε →
      ∫ t in a..b, p t * q t ≤ Real.sqrt (P + ε) * Real.sqrt (Q + ε) := by
    intro ε hε
    set A := Real.sqrt (P + ε)
    set B := Real.sqrt (Q + ε)
    have hA : 0 < A := Real.sqrt_pos.mpr (by linarith)
    have hB : 0 < B := Real.sqrt_pos.mpr (by linarith)
    have hpt : ∀ t ∈ Set.Icc a b,
        p t * q t ≤ (B / (2 * A)) * p t ^ 2 + (A / (2 * B)) * q t ^ 2 := by
      intro t ht
      have _ := hp_nn t ht
      have _ := hq_nn t ht
      have hsq : 0 ≤ (B * p t - A * q t) ^ 2 := sq_nonneg _
      have hdiv : 0 ≤ (B * p t - A * q t) ^ 2 / (2 * A * B) := by positivity
      have hid : (B * p t - A * q t) ^ 2 / (2 * A * B) =
          (B / (2 * A)) * p t ^ 2 + (A / (2 * B)) * q t ^ 2 - p t * q t := by
        field_simp [hA.ne', hB.ne']
        ring
      linarith
    have hint_le : ∫ t in a..b, p t * q t ≤
        ∫ t in a..b, ((B / (2 * A)) * p t ^ 2 + (A / (2 * B)) * q t ^ 2) := by
      refine intervalIntegral.integral_mono_on hab hpq_int ?_ hpt
      exact (hp2_int.const_mul _).add (hq2_int.const_mul _)
    rw [intervalIntegral.integral_add (hp2_int.const_mul _) (hq2_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_le
    have hPε : P ≤ P + ε := by linarith
    have hQε : Q ≤ Q + ε := by linarith
    have h1 : (B / (2 * A)) * P + (A / (2 * B)) * Q ≤
        (B / (2 * A)) * (P + ε) + (A / (2 * B)) * (Q + ε) := by
      gcongr
    have h2 : (B / (2 * A)) * (P + ε) + (A / (2 * B)) * (Q + ε) = A * B := by
      have hA2 : A ^ 2 = P + ε := Real.sq_sqrt (by linarith)
      have hB2 : B ^ 2 = Q + ε := Real.sq_sqrt (by linarith)
      rw [← hA2, ← hB2]
      field_simp [hA.ne', hB.ne']
      ring
    linarith
  have hcont : Continuous fun ε : ℝ ↦ Real.sqrt (P + ε) * Real.sqrt (Q + ε) :=
    (Real.continuous_sqrt.comp (continuous_const.add continuous_id)).mul
      (Real.continuous_sqrt.comp (continuous_const.add continuous_id))
  have htend := hcont.tendsto 0
  simp only [add_zero] at htend
  refine ge_of_tendsto (htend.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
    (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ heps ε (Set.mem_Ioi.mp hε))

private lemma norm_intervalIntegral_smul_le_sqrt_mul_sqrt {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] {a b : ℝ} (hab : a ≤ b) {w : ℝ → ℝ} {g : ℝ → B}
    (hw : ContinuousOn w (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b)) :
    ‖∫ t in a..b, w t • g t‖ ≤
      Real.sqrt (∫ t in a..b, w t ^ 2) * Real.sqrt (∫ t in a..b, ‖g t‖ ^ 2) := by
  have h1 : ‖∫ t in a..b, w t • g t‖ ≤ ∫ t in a..b, ‖w t • g t‖ :=
    intervalIntegral.norm_integral_le_integral_norm hab
  have h2 : (∫ t in a..b, ‖w t • g t‖) = ∫ t in a..b, |w t| * ‖g t‖ := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
  have h3 := intervalIntegral_nonneg_mul_le_sqrt_mul_sqrt hab hw.abs hg.norm
    (fun t _ ↦ abs_nonneg _) (fun t _ ↦ norm_nonneg _)
  have hw2 : (fun t ↦ |w t| ^ 2) = fun t ↦ w t ^ 2 := by
    ext t; exact sq_abs (w t)
  rw [hw2] at h3
  linarith

private lemma hasDerivAt_neg_half_const_sub_sq (a t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (-1 / 2 : ℝ) * (a - x) ^ 2) (a - t) t := by
  convert (((hasDerivAt_id t).const_sub a).pow 2).const_mul (-1 / 2 : ℝ) using 1
  · ext y; simp only [Pi.pow_apply, id]
  · simp only [id]; ring

private lemma taylor_second_order_integral_remainder {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [CompleteSpace B] {u u' u'' u''' : ℝ → B} {a b : ℝ}
    (hu : ∀ t ∈ [[b, a]], HasDerivAt u (u' t) t)
    (hu' : ∀ t ∈ [[b, a]], HasDerivAt u' (u'' t) t)
    (hu'' : ∀ t ∈ [[b, a]], HasDerivAt u'' (u''' t) t)
    (hu'''_cont : ContinuousOn u''' [[b, a]]) :
    u a - u b - (a - b) • u' b - ((a - b) ^ 2 / 2) • u'' b =
      (1 / 2 : ℝ) • ∫ t in b..a, (a - t) ^ 2 • u''' t := by
  have hu'_cont : ContinuousOn u' [[b, a]] := HasDerivAt.continuousOn hu'
  have hu''_cont : ContinuousOn u'' [[b, a]] := HasDerivAt.continuousOn hu''
  have hu'_int : IntervalIntegrable u' MeasureTheory.volume b a := hu'_cont.intervalIntegrable
  have hu''_int : IntervalIntegrable u'' MeasureTheory.volume b a := hu''_cont.intervalIntegrable
  have hu'''_int : IntervalIntegrable u''' MeasureTheory.volume b a := hu'''_cont.intervalIntegrable
  have h1 : ∫ t in b..a, (a - t) • u'' t =
      (a - a) • u' a - (a - b) • u' b - ∫ t in b..a, (-1 : ℝ) • u' t := by
    refine intervalIntegral.integral_smul_deriv_eq_deriv_smul (fun t _ ↦ ?_) hu' ?_ hu''_int
    · exact (hasDerivAt_id t).const_sub a
    · exact intervalIntegrable_const
  have h1_rhs : ∫ t in b..a, (-1 : ℝ) • u' t = -(u a - u b) := by
    simp only [neg_smul, one_smul]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt hu hu'_int]
  have hstep1 : u a - u b - (a - b) • u' b = ∫ t in b..a, (a - t) • u'' t := by
    rw [h1, h1_rhs, sub_self, zero_smul, zero_sub]
    abel
  have h2 : ∫ t in b..a, ((-1 / 2 : ℝ) * (a - t) ^ 2) • u''' t =
      ((-1 / 2 : ℝ) * (a - a) ^ 2) • u'' a - ((-1 / 2 : ℝ) * (a - b) ^ 2) • u'' b -
        ∫ t in b..a, (a - t) • u'' t := by
    refine intervalIntegral.integral_smul_deriv_eq_deriv_smul
      (fun t _ ↦ hasDerivAt_neg_half_const_sub_sq a t) hu'' ?_ hu'''_int
    exact (continuous_const.sub continuous_id).continuousOn.intervalIntegrable
  have h2_lhs : ∫ t in b..a, ((-1 / 2 : ℝ) * (a - t) ^ 2) • u''' t =
      -((1 / 2 : ℝ) • ∫ t in b..a, (a - t) ^ 2 • u''' t) := by
    have hfun : (fun t ↦ ((-1 / 2 : ℝ) * (a - t) ^ 2) • u''' t) =
        fun t ↦ -(1 / 2 : ℝ) • ((a - t) ^ 2 • u''' t) := by
      ext t; rw [smul_smul]; congr 1; ring
    rw [hfun, intervalIntegral.integral_smul, neg_smul]
  rw [hstep1]
  rw [h2_lhs, sub_self, zero_pow two_ne_zero, mul_zero, zero_smul, zero_sub] at h2
  have h2' : -((1 / 2 : ℝ) • ∫ t in b..a, (a - t) ^ 2 • u''' t) =
      ((a - b) ^ 2 / 2) • u'' b - ∫ t in b..a, (a - t) • u'' t := by
    have hneg : -(((-1 / 2 : ℝ) * (a - b) ^ 2) • u'' b) = ((a - b) ^ 2 / 2) • u'' b := by
      rw [← neg_smul]
      congr 1
      ring
    rw [h2, hneg]
  calc
    (∫ t in b..a, (a - t) • u'' t) - ((a - b) ^ 2 / 2) • u'' b
      = -(((a - b) ^ 2 / 2) • u'' b - ∫ t in b..a, (a - t) • u'' t) := by abel
    _ = (1 / 2 : ℝ) • ∫ t in b..a, (a - t) ^ 2 • u''' t := by rw [← h2', neg_neg]

private lemma integral_sub_left_sq_sq {a b : ℝ} :
    ∫ t in a..b, ((t - a) ^ 2) ^ 2 = (b - a) ^ 5 / 5 := by
  have hd : ∀ t ∈ [[a, b]],
      HasDerivAt (fun s : ℝ ↦ (s - a) ^ 5 / 5) (((t - a) ^ 2) ^ 2) t := by
    intro t _
    convert (((hasDerivAt_id t).sub_const a).pow 5).div_const 5 using 1
    · ext s; simp only [Pi.pow_apply, id]
    · simp only [id]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_id.sub continuous_const).pow 2).pow 2).continuousOn.intervalIntegrable]
  ring

/-- Consistency truncation error bound for the first-order backward difference $D^1$
at the first step:
$\|u'(\Delta t) - D^1 u^1\| \le \frac{\Delta t}{2} M_2$. -/
theorem norm_deriv_sub_backwardDiff1_le {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] {u u' u'' : ℝ → B} {Δt M₂ : ℝ} (hΔt : 0 < Δt)
    (hu' : ∀ t ∈ Set.Icc 0 Δt, HasDerivAt u (u' t) t)
    (hu'' : ∀ t ∈ Set.Icc 0 Δt, HasDerivAt u' (u'' t) t)
    (hu''_cont : ContinuousOn u'' (Set.Icc 0 Δt))
    (hM₂ : ∀ t ∈ Set.Icc 0 Δt, ‖u'' t‖ ≤ M₂) :
    ‖u' Δt - backwardDiff1 Δt (fun n ↦ u ((n : ℝ) * Δt)) 1‖ ≤ (Δt / 2) * M₂ := by
  have hu_cont : ContinuousOn u (Set.Icc 0 Δt) :=
    HasDerivAt.continuousOn (f := u) (f' := u') (by simpa [Set.uIcc_of_le hΔt.le] using hu')
  have hu'_cont : ContinuousOn u' (Set.Icc 0 Δt) :=
    HasDerivAt.continuousOn (f := u') (f' := u'') (by simpa [Set.uIcc_of_le hΔt.le] using hu'')
  have hu'_int : IntervalIntegrable u' MeasureTheory.volume 0 Δt :=
    hu'_cont.intervalIntegrable_of_Icc hΔt.le
  have hu''_int : IntervalIntegrable u'' MeasureTheory.volume 0 Δt :=
    hu''_cont.intervalIntegrable_of_Icc hΔt.le
  have hftc1 : u Δt - u 0 = ∫ s in (0 : ℝ)..Δt, u' s :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hΔt.le hu_cont
      (fun s hs ↦ hu' s (Set.Ioo_subset_Icc_self hs)) hu'_int).symm
  have hdiff : u' Δt - backwardDiff1 Δt (fun n ↦ u ((n : ℝ) * Δt)) 1 =
      Δt⁻¹ • ∫ s in (0 : ℝ)..Δt, (u' Δt - u' s) := by
    simp only [backwardDiff1_one, Nat.cast_one, one_mul, Nat.cast_zero, zero_mul]
    have hconst : ∫ _s in (0 : ℝ)..Δt, u' Δt = Δt • u' Δt := by simp
    rw [hftc1, intervalIntegral.integral_sub intervalIntegrable_const hu'_int, hconst,
      smul_sub, smul_smul, inv_mul_cancel₀ hΔt.ne', one_smul]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hΔt.le)]
  have hinner : ∀ s ∈ Set.Icc 0 Δt, ‖u' Δt - u' s‖ ≤ M₂ * (Δt - s) := by
    intro s hs
    have hs_le : s ≤ Δt := hs.2
    have hu''_s : ∀ t ∈ Set.Icc s Δt, HasDerivAt u' (u'' t) t :=
      fun t ht ↦ hu'' t ⟨hs.1.trans ht.1, ht.2⟩
    have hu'_s_cont : ContinuousOn u' (Set.Icc s Δt) :=
      HasDerivAt.continuousOn (f := u') (f' := u'')
        (by simpa [Set.uIcc_of_le hs_le] using hu''_s)
    have hftc2 : u' Δt - u' s = ∫ t in s..Δt, u'' t :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs_le hu'_s_cont
        (fun t ht ↦ hu''_s t (Set.Ioo_subset_Icc_self ht))
        (hu''_int.mono_set (by
          rw [Set.uIcc_of_le hs_le, Set.uIcc_of_le hΔt.le]
          exact Set.Icc_subset_Icc_left hs.1))).symm
    rw [hftc2]
    have hu''_s_int : IntervalIntegrable u'' MeasureTheory.volume s Δt :=
      hu''_int.mono_set (by
        rw [Set.uIcc_of_le hs_le, Set.uIcc_of_le hΔt.le]
        exact Set.Icc_subset_Icc_left hs.1)
    calc
      ‖∫ t in s..Δt, u'' t‖ ≤ ∫ t in s..Δt, ‖u'' t‖ :=
        intervalIntegral.norm_integral_le_integral_norm hs_le
      _ ≤ ∫ _t in s..Δt, M₂ :=
        intervalIntegral.integral_mono_on hs_le hu''_s_int.norm intervalIntegrable_const
          (fun t ht ↦ hM₂ t ⟨hs.1.trans ht.1, ht.2⟩)
      _ = M₂ * (Δt - s) := by simp [smul_eq_mul, mul_comm]
  have hint_bound : ‖∫ s in (0 : ℝ)..Δt, (u' Δt - u' s)‖ ≤ (Δt ^ 2 / 2) * M₂ := by
    have hlin_int : IntervalIntegrable (fun s ↦ M₂ * (Δt - s)) MeasureTheory.volume 0 Δt :=
      (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn.intervalIntegrable
    calc
      ‖∫ s in (0 : ℝ)..Δt, (u' Δt - u' s)‖
        ≤ ∫ s in (0 : ℝ)..Δt, ‖u' Δt - u' s‖ :=
          intervalIntegral.norm_integral_le_integral_norm hΔt.le
      _ ≤ ∫ s in (0 : ℝ)..Δt, M₂ * (Δt - s) :=
          intervalIntegral.integral_mono_on hΔt.le
            (intervalIntegrable_const.sub hu'_int).norm hlin_int hinner
      _ = M₂ * ∫ s in (0 : ℝ)..Δt, (Δt - s) := intervalIntegral.integral_const_mul _ _
      _ = (Δt ^ 2 / 2) * M₂ := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun s _ ↦ hasDerivAt_neg_half_const_sub_sq Δt s)
            (continuous_const.sub continuous_id).continuousOn.intervalIntegrable]
          ring
  calc
    Δt⁻¹ * ‖∫ s in (0 : ℝ)..Δt, (u' Δt - u' s)‖ ≤ Δt⁻¹ * ((Δt ^ 2 / 2) * M₂) := by gcongr
    _ = (Δt / 2) * M₂ := by field_simp [hΔt.ne']

/-- Consistency truncation error bound for the second-order backward difference $D^2$
for $n \ge 2$:
$\|u'(t_n) - D^2 u^n\| \le \sqrt{5}\,\Delta t^{3/2}
\left(\int_{t_{n-2}}^{t_n} \|u'''(t)\|^2\,dt\right)^{1/2}$. -/
theorem norm_deriv_sub_backwardDiff2_le {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] {u u' u'' u''' : ℝ → B} {Δt : ℝ} (hΔt : 0 < Δt) {n : ℕ} (hn : 2 ≤ n)
    (hu : ∀ t ∈ Set.Icc (((n - 2 : ℕ) : ℝ) * Δt) ((n : ℝ) * Δt), HasDerivAt u (u' t) t)
    (hu' : ∀ t ∈ Set.Icc (((n - 2 : ℕ) : ℝ) * Δt) ((n : ℝ) * Δt), HasDerivAt u' (u'' t) t)
    (hu'' : ∀ t ∈ Set.Icc (((n - 2 : ℕ) : ℝ) * Δt) ((n : ℝ) * Δt), HasDerivAt u'' (u''' t) t)
    (hu'''_cont : ContinuousOn u''' (Set.Icc (((n - 2 : ℕ) : ℝ) * Δt) ((n : ℝ) * Δt))) :
    ‖u' ((n : ℝ) * Δt) - backwardDiff2 Δt (fun k ↦ u ((k : ℝ) * Δt)) n‖ ≤
      Real.sqrt 5 * Δt ^ ((3 : ℝ) / 2) *
        Real.sqrt (∫ t in (((n - 2 : ℕ) : ℝ) * Δt)..((n : ℝ) * Δt), ‖u''' t‖ ^ 2) := by
  set t₀ := ((n - 2 : ℕ) : ℝ) * Δt
  set t₁ := ((n - 1 : ℕ) : ℝ) * Δt
  set t₂ := (n : ℝ) * Δt
  have ht₁_eq : t₁ = t₂ - Δt := by
    have : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (Nat.sub_add_cancel (by omega)).symm
    dsimp [t₁, t₂]; rw [this]; ring
  have ht₀_eq : t₀ = t₂ - 2 * Δt := by
    have : (n : ℝ) = ((n - 2 : ℕ) : ℝ) + 2 := by exact_mod_cast (Nat.sub_add_cancel hn).symm
    dsimp [t₀, t₂]; rw [this]; ring
  have ht₀₁ : t₀ ≤ t₁ := by linarith
  have ht₁₂ : t₁ ≤ t₂ := by linarith
  have ht₀₂ : t₀ ≤ t₂ := ht₀₁.trans ht₁₂
  have hsub₁ : Set.Icc t₁ t₂ ⊆ Set.Icc t₀ t₂ := Set.Icc_subset_Icc_left ht₀₁
  have hrem₁ := taylor_second_order_integral_remainder (a := t₁) (b := t₂)
    (fun t ht ↦ hu t (hsub₁ (by simpa [Set.uIcc_of_ge ht₁₂] using ht)))
    (fun t ht ↦ hu' t (hsub₁ (by simpa [Set.uIcc_of_ge ht₁₂] using ht)))
    (fun t ht ↦ hu'' t (hsub₁ (by simpa [Set.uIcc_of_ge ht₁₂] using ht)))
    (hu'''_cont.mono (by simpa [Set.uIcc_of_ge ht₁₂] using hsub₁))
  have hrem₀ := taylor_second_order_integral_remainder (a := t₀) (b := t₂)
    (fun t ht ↦ hu t (by simpa [Set.uIcc_of_ge ht₀₂] using ht))
    (fun t ht ↦ hu' t (by simpa [Set.uIcc_of_ge ht₀₂] using ht))
    (fun t ht ↦ hu'' t (by simpa [Set.uIcc_of_ge ht₀₂] using ht))
    (hu'''_cont.mono (by simp [Set.uIcc_of_ge ht₀₂]))
  have hint₁_symm : (∫ t in t₂..t₁, (t₁ - t) ^ 2 • u''' t) =
      -(∫ t in t₁..t₂, (t - t₁) ^ 2 • u''' t) := by
    rw [intervalIntegral.integral_symm]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    congr 1; ring
  have hint₀_symm : (∫ t in t₂..t₀, (t₀ - t) ^ 2 • u''' t) =
      -(∫ t in t₀..t₂, (t - t₀) ^ 2 • u''' t) := by
    rw [intervalIntegral.integral_symm]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    congr 1; ring
  rw [hint₁_symm, smul_neg] at hrem₁
  rw [hint₀_symm, smul_neg] at hrem₀
  have hu₁_eq : u t₁ = u t₂ - Δt • u' t₂ + (Δt ^ 2 / 2) • u'' t₂ -
      (1 / 2 : ℝ) • ∫ t in t₁..t₂, (t - t₁) ^ 2 • u''' t := by
    have h1a : t₁ - t₂ = -Δt := by linarith
    rw [h1a, neg_sq, neg_smul] at hrem₁
    calc
      u t₁ = (u t₁ - u t₂ - -(Δt • u' t₂) - (Δt ^ 2 / 2) • u'' t₂) +
          u t₂ - Δt • u' t₂ + (Δt ^ 2 / 2) • u'' t₂ := by module
      _ = u t₂ - Δt • u' t₂ + (Δt ^ 2 / 2) • u'' t₂ -
          (1 / 2 : ℝ) • ∫ t in t₁..t₂, (t - t₁) ^ 2 • u''' t := by rw [hrem₁]; module
  have hu₀_eq : u t₀ = u t₂ - (2 * Δt) • u' t₂ + (2 * Δt ^ 2) • u'' t₂ -
      (1 / 2 : ℝ) • ∫ t in t₀..t₂, (t - t₀) ^ 2 • u''' t := by
    have h0a : t₀ - t₂ = -(2 * Δt) := by linarith
    have h0b : (-(2 * Δt)) ^ 2 / 2 = 2 * Δt ^ 2 := by ring
    rw [h0a, h0b, neg_smul] at hrem₀
    calc
      u t₀ = (u t₀ - u t₂ - -((2 * Δt) • u' t₂) - (2 * Δt ^ 2) • u'' t₂) +
          u t₂ - (2 * Δt) • u' t₂ + (2 * Δt ^ 2) • u'' t₂ := by module
      _ = u t₂ - (2 * Δt) • u' t₂ + (2 * Δt ^ 2) • u'' t₂ -
          (1 / 2 : ℝ) • ∫ t in t₀..t₂, (t - t₀) ^ 2 • u''' t := by rw [hrem₀]; module
  have herr : u' t₂ - backwardDiff2 Δt (fun k ↦ u ((k : ℝ) * Δt)) n =
      -(Δt⁻¹ • ∫ t in t₁..t₂, (t - t₁) ^ 2 • u''' t) +
        (4 * Δt)⁻¹ • ∫ t in t₀..t₂, (t - t₀) ^ 2 • u''' t := by
    change u' t₂ - Δt⁻¹ • ((3 / 2 : ℝ) • u t₂ - (2 : ℝ) • u t₁ + (1 / 2 : ℝ) • u t₀) = _
    rw [hu₁_eq, hu₀_eq]
    have hcomb : (3 / 2 : ℝ) • u t₂ -
        (2 : ℝ) • (u t₂ - Δt • u' t₂ + (Δt ^ 2 / 2) • u'' t₂ -
          (1 / 2 : ℝ) • ∫ t in t₁..t₂, (t - t₁) ^ 2 • u''' t) +
        (1 / 2 : ℝ) • (u t₂ - (2 * Δt) • u' t₂ + (2 * Δt ^ 2) • u'' t₂ -
          (1 / 2 : ℝ) • ∫ t in t₀..t₂, (t - t₀) ^ 2 • u''' t) =
        Δt • u' t₂ + (∫ t in t₁..t₂, (t - t₁) ^ 2 • u''' t) -
          (1 / 4 : ℝ) • ∫ t in t₀..t₂, (t - t₀) ^ 2 • u''' t := by
      module
    rw [hcomb, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hΔt.ne', one_smul, smul_smul]
    have h4 : Δt⁻¹ * (1 / 4 : ℝ) = (4 * Δt)⁻¹ := by field_simp [hΔt.ne']
    rw [h4]
    abel
  set I := ∫ t in t₀..t₂, ‖u''' t‖ ^ 2
  have hI_mono : ∫ t in t₁..t₂, ‖u''' t‖ ^ 2 ≤ I := by
    have hsq_cont : ContinuousOn (fun t ↦ ‖u''' t‖ ^ 2) (Set.Icc t₀ t₂) :=
      hu'''_cont.norm.pow 2
    have hadj : (∫ t in t₀..t₁, ‖u''' t‖ ^ 2) + (∫ t in t₁..t₂, ‖u''' t‖ ^ 2) =
        ∫ t in t₀..t₂, ‖u''' t‖ ^ 2 :=
      intervalIntegral.integral_add_adjacent_intervals
        ((hsq_cont.mono (Set.Icc_subset_Icc_right ht₁₂)).intervalIntegrable_of_Icc ht₀₁)
        ((hsq_cont.mono hsub₁).intervalIntegrable_of_Icc ht₁₂)
    have hnonneg : 0 ≤ ∫ t in t₀..t₁, ‖u''' t‖ ^ 2 :=
      intervalIntegral.integral_nonneg (μ := MeasureTheory.volume)
        (f := fun t ↦ ‖u''' t‖ ^ 2) ht₀₁ fun t _ ↦ sq_nonneg _
    dsimp [I]
    linarith
  have hbnd₁ : ‖Δt⁻¹ • ∫ t in t₁..t₂, (t - t₁) ^ 2 • u''' t‖ ≤
      (1 / Real.sqrt 5) * Δt ^ ((3 : ℝ) / 2) * Real.sqrt I := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hΔt.le)]
    have hcs₁ := norm_intervalIntegral_smul_le_sqrt_mul_sqrt ht₁₂
      (w := fun t ↦ (t - t₁) ^ 2) (by fun_prop) (hu'''_cont.mono hsub₁)
    rw [integral_sub_left_sq_sq, show t₂ - t₁ = Δt by linarith] at hcs₁
    have hsqrt_pow : Real.sqrt (Δt ^ 5 / 5) = (1 / Real.sqrt 5) * (Δt ^ 2 * Real.sqrt Δt) := by
      rw [Real.sqrt_div (by positivity),
        show Δt ^ 5 = (Δt ^ 2) ^ 2 * Δt by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg Δt)]
      ring
    have hrpow : Δt⁻¹ * (Δt ^ 2 * Real.sqrt Δt) = Δt ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + (1 / 2 : ℝ) by norm_num,
        Real.rpow_add hΔt, Real.rpow_one]
      field_simp [hΔt.ne']
    calc
      Δt⁻¹ * ‖∫ t in t₁..t₂, (t - t₁) ^ 2 • u''' t‖
        ≤ Δt⁻¹ * (Real.sqrt (Δt ^ 5 / 5) * Real.sqrt (∫ t in t₁..t₂, ‖u''' t‖ ^ 2)) := by
          gcongr
      _ ≤ Δt⁻¹ * (Real.sqrt (Δt ^ 5 / 5) * Real.sqrt I) := by gcongr
      _ = (1 / Real.sqrt 5) * (Δt⁻¹ * (Δt ^ 2 * Real.sqrt Δt)) * Real.sqrt I := by
          rw [hsqrt_pow]; ring
      _ = (1 / Real.sqrt 5) * Δt ^ ((3 : ℝ) / 2) * Real.sqrt I := by rw [hrpow]
  have hbnd₀ : ‖(4 * Δt)⁻¹ • ∫ t in t₀..t₂, (t - t₀) ^ 2 • u''' t‖ ≤
      (Real.sqrt 2 / Real.sqrt 5) * Δt ^ ((3 : ℝ) / 2) * Real.sqrt I := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
    have hcs₀ := norm_intervalIntegral_smul_le_sqrt_mul_sqrt ht₀₂
      (w := fun t ↦ (t - t₀) ^ 2) (by fun_prop) hu'''_cont
    rw [integral_sub_left_sq_sq, show t₂ - t₀ = 2 * Δt by linarith] at hcs₀
    have hsqrt_pow : Real.sqrt ((2 * Δt) ^ 5 / 5) =
        (4 * Real.sqrt 2 / Real.sqrt 5) * (Δt ^ 2 * Real.sqrt Δt) := by
      rw [Real.sqrt_div (by positivity),
        show (2 * Δt) ^ 5 = (4 * Δt ^ 2) ^ 2 * (2 * Δt) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
        Real.sqrt_mul (by norm_num)]
      ring
    have hrpow : (4 * Δt)⁻¹ * ((4 * Real.sqrt 2 / Real.sqrt 5) * (Δt ^ 2 * Real.sqrt Δt)) =
        (Real.sqrt 2 / Real.sqrt 5) * Δt ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow Δt, show (3 : ℝ) / 2 = 1 + (1 / 2 : ℝ) by norm_num,
        Real.rpow_add hΔt, Real.rpow_one]
      field_simp [hΔt.ne']
    calc
      (4 * Δt)⁻¹ * ‖∫ t in t₀..t₂, (t - t₀) ^ 2 • u''' t‖
        ≤ (4 * Δt)⁻¹ * (Real.sqrt ((2 * Δt) ^ 5 / 5) * Real.sqrt I) := by gcongr
      _ = (Real.sqrt 2 / Real.sqrt 5) * Δt ^ ((3 : ℝ) / 2) * Real.sqrt I := by
          rw [hsqrt_pow, ← mul_assoc, hrpow]
  have hconst_le : 1 / Real.sqrt 5 + Real.sqrt 2 / Real.sqrt 5 ≤ Real.sqrt 5 := by
    have h5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    rw [← add_div, div_le_iff₀ h5, ← Real.sqrt_mul (by norm_num),
      show (5 : ℝ) * 5 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  calc
    ‖u' t₂ - backwardDiff2 Δt (fun k ↦ u ((k : ℝ) * Δt)) n‖
      = ‖-(Δt⁻¹ • ∫ t in t₁..t₂, (t - t₁) ^ 2 • u''' t) +
          (4 * Δt)⁻¹ • ∫ t in t₀..t₂, (t - t₀) ^ 2 • u''' t‖ := by rw [herr]
    _ ≤ ‖-(Δt⁻¹ • ∫ t in t₁..t₂, (t - t₁) ^ 2 • u''' t)‖ +
          ‖(4 * Δt)⁻¹ • ∫ t in t₀..t₂, (t - t₀) ^ 2 • u''' t‖ := norm_add_le _ _
    _ = ‖Δt⁻¹ • ∫ t in t₁..t₂, (t - t₁) ^ 2 • u''' t‖ +
          ‖(4 * Δt)⁻¹ • ∫ t in t₀..t₂, (t - t₀) ^ 2 • u''' t‖ := by rw [norm_neg]
    _ ≤ (1 / Real.sqrt 5) * Δt ^ ((3 : ℝ) / 2) * Real.sqrt I +
          (Real.sqrt 2 / Real.sqrt 5) * Δt ^ ((3 : ℝ) / 2) * Real.sqrt I := add_le_add hbnd₁ hbnd₀
    _ = (1 / Real.sqrt 5 + Real.sqrt 2 / Real.sqrt 5) *
          (Δt ^ ((3 : ℝ) / 2) * Real.sqrt I) := by ring
    _ ≤ Real.sqrt 5 * (Δt ^ ((3 : ℝ) / 2) * Real.sqrt I) := by
          gcongr
    _ = Real.sqrt 5 * Δt ^ ((3 : ℝ) / 2) * Real.sqrt I := by ring

end Consistency

section DiscreteGronwall

/-- Discrete Gronwall inequality (Heywood–Rannacher Lemma 5.1) for step size
$\Delta t \le T / 4$ and $n \Delta t \le T$. -/
theorem discrete_gronwall_le_exp {T Δt : ℝ} (hT : 0 < T) (hΔt : 0 < Δt)
    (hΔt_le : Δt ≤ T / 4) {n : ℕ} (hn1 : 1 ≤ n) (hnT : (n : ℝ) * Δt ≤ T)
    {A B : ℕ → ℝ} (hA_nonneg : ∀ m, 0 ≤ A m) (hB_mono : Monotone B) (hB1 : 0 ≤ B 1)
    (hA1 : A 1 ≤ B 1)
    (hrec : ∀ m ∈ Set.Icc 2 n, A m ≤ B m + (2 * Δt / T) * ∑ j ∈ Finset.Icc 2 m, A j) :
    A n ≤ Real.exp 4 * B n := by
  set α := 2 * Δt / T
  have hα_pos : 0 < α := by positivity
  have hα_le : α ≤ 1 / 2 := by
    dsimp [α]
    rw [div_le_iff₀ hT]
    linarith
  set r := 1 - α
  have hr_pos : 0 < r := by linarith
  have hr_le : r ≤ 1 := by linarith
  have hinv_ge_one : 1 ≤ r⁻¹ := (one_le_inv₀ hr_pos).mpr hr_le
  have hind : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      0 ≤ A k ∧ A k ≤ r⁻¹ ^ (k - 1) * B k ∧
        B k + α * ∑ j ∈ Finset.Icc 2 k, A j ≤ r⁻¹ ^ (k - 1) * B k := by
    intro k hk1 hkn
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        simp [hA_nonneg 1, hA1]
      · have hk1' : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        obtain ⟨_, _, ih_sum⟩ := ih hk1' (Nat.le_of_succ_le hkn)
        have hBk : B k ≤ B (k + 1) := hB_mono (Nat.le_succ k)
        have hr_pow_ge : 1 ≤ r⁻¹ ^ (k - 1) := one_le_pow₀ hinv_ge_one
        have hmul_le : 1 * (B (k + 1) - B k) ≤ r⁻¹ ^ (k - 1) * (B (k + 1) - B k) :=
          mul_le_mul_of_nonneg_right hr_pow_ge (sub_nonneg.mpr hBk)
        have hprev : B (k + 1) + α * ∑ j ∈ Finset.Icc 2 k, A j ≤ r⁻¹ ^ (k - 1) * B (k + 1) := by
          calc
            B (k + 1) + α * ∑ j ∈ Finset.Icc 2 k, A j
              = (B (k + 1) - B k) + (B k + α * ∑ j ∈ Finset.Icc 2 k, A j) := by ring
            _ ≤ 1 * (B (k + 1) - B k) + r⁻¹ ^ (k - 1) * B k := by linarith
            _ ≤ r⁻¹ ^ (k - 1) * (B (k + 1) - B k) + r⁻¹ ^ (k - 1) * B k := by linarith
            _ = r⁻¹ ^ (k - 1) * B (k + 1) := by ring
        have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
          ext j
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnotmem : k + 1 ∉ Finset.Icc 2 k := by simp
        have hstep := hrec (k + 1) ⟨by omega, hkn⟩
        rw [hIcc, Finset.sum_insert hnotmem, mul_add] at hstep
        have hrA : r * A (k + 1) ≤ B (k + 1) + α * ∑ j ∈ Finset.Icc 2 k, A j := by
          dsimp [r]; linarith
        have hAk1 : A (k + 1) ≤ r⁻¹ ^ k * B (k + 1) := by
          have hk_sub : k - 1 + 1 = k := Nat.sub_add_cancel hk1'
          calc
            A (k + 1) = r⁻¹ * (r * A (k + 1)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul]
            _ ≤ r⁻¹ * (r⁻¹ ^ (k - 1) * B (k + 1)) :=
              mul_le_mul_of_nonneg_left (hrA.trans hprev) (inv_nonneg.mpr hr_pos.le)
            _ = r⁻¹ ^ (k - 1 + 1) * B (k + 1) := by rw [pow_succ']; ring
            _ = r⁻¹ ^ k * B (k + 1) := by rw [hk_sub]
        refine ⟨hA_nonneg (k + 1), hAk1, ?_⟩
        rw [hIcc, Finset.sum_insert hnotmem, mul_add]
        have hcombine : r⁻¹ ^ (k - 1) + α * r⁻¹ ^ k = r⁻¹ ^ k := by
          have hpow : r⁻¹ ^ k = r⁻¹ ^ (k - 1) * r⁻¹ := by
            conv_lhs => rw [← Nat.sub_add_cancel hk1', pow_succ]
          calc
            r⁻¹ ^ (k - 1) + α * r⁻¹ ^ k
              = r⁻¹ ^ (k - 1) + α * (r⁻¹ ^ (k - 1) * r⁻¹) := by rw [hpow]
            _ = r⁻¹ ^ (k - 1) * (r⁻¹ * (r + α)) := by
                rw [mul_add, inv_mul_cancel₀ hr_pos.ne']; ring
            _ = r⁻¹ ^ (k - 1) * (r⁻¹ * 1) := by rw [show r + α = 1 by dsimp [r]; ring]
            _ = r⁻¹ ^ (k - 1) * r⁻¹ := by rw [mul_one]
            _ = r⁻¹ ^ k := hpow.symm
        calc
          B (k + 1) + (α * A (k + 1) + α * ∑ j ∈ Finset.Icc 2 k, A j)
            = (B (k + 1) + α * ∑ j ∈ Finset.Icc 2 k, A j) + α * A (k + 1) := by ring
          _ ≤ r⁻¹ ^ (k - 1) * B (k + 1) + α * (r⁻¹ ^ k * B (k + 1)) := by gcongr
          _ = (r⁻¹ ^ (k - 1) + α * r⁻¹ ^ k) * B (k + 1) := by ring
          _ = r⁻¹ ^ k * B (k + 1) := by rw [hcombine]
  have hAn := (hind n hn1 le_rfl).2.1
  have hinv_le_exp : r⁻¹ ≤ Real.exp (2 * α) := by
    have hmul : 1 ≤ (1 + 2 * α) * r := by
      dsimp [r]
      nlinarith
    have h1 : r⁻¹ ≤ 1 + 2 * α := by
      calc
        r⁻¹ = 1 * r⁻¹ := (one_mul _).symm
        _ ≤ ((1 + 2 * α) * r) * r⁻¹ := by gcongr
        _ = 1 + 2 * α := by rw [mul_assoc, mul_inv_cancel₀ hr_pos.ne', mul_one]
    exact h1.trans (by linarith [Real.add_one_le_exp (2 * α)])
  have hpow_le : r⁻¹ ^ (n - 1) ≤ Real.exp 4 := by
    calc
      r⁻¹ ^ (n - 1) ≤ Real.exp (2 * α) ^ (n - 1) := pow_le_pow_left₀ (by positivity) hinv_le_exp _
      _ = Real.exp (((n - 1 : ℕ) : ℝ) * (2 * α)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp 4 := by
        apply Real.exp_le_exp.mpr
        have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n 1)
        calc
          ((n - 1 : ℕ) : ℝ) * (2 * α) ≤ (n : ℝ) * (2 * α) := by gcongr
          _ = 4 * ((n : ℝ) * Δt) / T := by dsimp [α]; ring
          _ ≤ 4 * T / T := by gcongr
          _ = 4 := by field_simp [hT.ne']
  have hBn_nn : 0 ≤ B n := hB1.trans (hB_mono hn1)
  calc
    A n ≤ r⁻¹ ^ (n - 1) * B n := hAn
    _ ≤ Real.exp 4 * B n := by gcongr

end DiscreteGronwall

end Papers.arxiv_2306_03550
