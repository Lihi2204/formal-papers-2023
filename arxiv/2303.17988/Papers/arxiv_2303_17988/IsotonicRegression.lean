module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Piet Groeneboom and Geurt Jongbloed, "Confidence intervals in monotone regression",
arXiv:2303.17988 (v1), https://arxiv.org/abs/2303.17988. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Sample Isotonic Regression and Piecewise-Constant Projections

This module formalizes finite-sample isotonic regression (the monotone least-squares estimator)
on ordered and unordered samples, its greatest convex minorant (GCM) and Karush-Kuhn-Tucker
characterizations, its right-continuous step function extension on `ℝ`, and the piecewise-constant
test-function projection used in the asymptotic analysis of smoothed monotone regression.

## Main declarations

- **Ordered isotonic regression (`Fin n → ℝ`)**:
  - `Papers.arxiv_2303_17988.cusum`: cumulative sums of ordered observations.
  - `Papers.arxiv_2303_17988.blockAvg`: arithmetic averages over discrete intervals.
  - `Papers.arxiv_2303_17988.isotonicOrdered`: min-max formula for the monotone
    least-squares estimator on ordered data.
  - `Papers.arxiv_2303_17988.monotone_isotonicOrdered`: monotonicity of the estimator.
  - `Papers.arxiv_2303_17988.gcmCusum`,
    `Papers.arxiv_2303_17988.gcmCusum_le_cusum`,
    `Papers.arxiv_2303_17988.gcmCusum_eq_cusum_end`,
    `Papers.arxiv_2303_17988.gcmCusum_eq_cusum_of_lt`,
    `Papers.arxiv_2303_17988.le_gcmCusum_of_convex_minorant`: greatest convex
    minorant characterization of the cumulative sums of `isotonicOrdered`.
  - `Papers.arxiv_2303_17988.sum_mul_sub_isotonicOrdered_eq_zero`,
    `Papers.arxiv_2303_17988.sum_mul_sub_isotonicOrdered_le_zero`,
    `Papers.arxiv_2303_17988.sum_sq_sub_add_sum_sq_sub_le`,
    `Papers.arxiv_2303_17988.isotonicOrdered_eq_of_isMinimizer`,
    `Papers.arxiv_2303_17988.sum_sq_isotonicOrdered_sub_le`: orthogonality, KKT
    conditions, least-squares optimality, uniqueness, and basic inequality.
  - `Papers.arxiv_2303_17988.isotonicOrdered_mono`,
    `Papers.arxiv_2303_17988.isotonicOrdered_add_const`,
    `Papers.arxiv_2303_17988.isotonicOrdered_const_mul`,
    `Papers.arxiv_2303_17988.isotonicOrdered_const`,
    `Papers.arxiv_2303_17988.sum_sq_isotonicOrdered_sub_isotonicOrdered_le`,
    `Papers.arxiv_2303_17988.lipschitzWith_one_isotonicOrdered`,
    `Papers.arxiv_2303_17988.continuous_isotonicOrdered`,
    `Papers.arxiv_2303_17988.measurable_isotonicOrdered`: order, equivariance,
    `L²` contraction, `1`-Lipschitz continuity, and measurability.
  - `Papers.arxiv_2303_17988.isotonicOrdered_le_of_monotone`,
    `Papers.arxiv_2303_17988.le_isotonicOrdered_of_monotone`: pointwise signal-plus-
    noise bounds.
- **Right-continuous step function (`ℝ → ℝ`)**:
  - `Papers.arxiv_2303_17988.isotonicStepFun`: right-continuous monotone step
    function extension of the least-squares estimator for general covariates `x : Fin n → ℝ`.
  - `Papers.arxiv_2303_17988.monotone_isotonicStepFun`,
    `Papers.arxiv_2303_17988.isotonicStepFun_apply_of_injective`,
    `Papers.arxiv_2303_17988.isotonicStepFun_eq_sum_indicator`,
    `Papers.arxiv_2303_17988.isotonicStepFun_mem_Icc`,
    `Papers.arxiv_2303_17988.measurable_isotonicStepFun_uncurry`,
    `Papers.arxiv_2303_17988.measurable_isotonicStepFun_eval`,
    `Papers.arxiv_2303_17988.sum_mul_sub_isotonicStepFun_eq_zero`.
- **Piecewise-constant test-function projection**:
  - `Papers.arxiv_2303_17988.barPsi`: piecewise-constant projection constant on
    level sets of `isotonicStepFun x y`.
  - `Papers.arxiv_2303_17988.barPsi_eq_of_isotonicStepFun_eq`,
    `Papers.arxiv_2303_17988.sum_barPsi_mul_sub_isotonicStepFun_eq_zero`,
    `Papers.arxiv_2303_17988.measurable_barPsi`,
    `Papers.arxiv_2303_17988.abs_barPsi_sub_le_of_levelSet_subset`,
    `Papers.arxiv_2303_17988.barPsi_eq_zero_of_not_mem_Icc`,
    `Papers.arxiv_2303_17988.abs_barPsi_sub_le`.

## Source correspondence

Formalizes the finite-sample isotonic regression estimator, its cusum-diagram / greatest convex
minorant characterization (Section `\ref{sec:Intro}`), and the piecewise-constant test-function
approximation `\bar\psi_{t,h}` (Section `\ref{section:appendix}`, proofs of
`\ref{th:limit_SLSE}` and `\ref{th:bootstrap_SLSE}`) of Piet Groeneboom and Geurt Jongbloed,
*Confidence intervals in monotone regression*, arXiv:2303.17988v1.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_17988


section OrderedData

variable {n : ℕ}

/-! ### Cumulative Sums and Block Averages -/

/-- Cumulative sum of the first `k` coordinates of `y : Fin n → ℝ`. -/
def cusum (y : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), y i

theorem cusum_def (y : Fin n → ℝ) (k : ℕ) :
    cusum y k = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), y i := rfl

@[simp, grind =]
theorem cusum_zero (y : Fin n → ℝ) : cusum y 0 = 0 := by simp [cusum]

/-- Increment identity for the cumulative sum at step `k < n`. -/
theorem cusum_succ (y : Fin n → ℝ) {k : ℕ} (hk : k < n) :
    cusum y (k + 1) = cusum y k + y ⟨k, hk⟩ := by
  unfold cusum
  have hmem : (⟨k, hk⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n ↦ i.val < k) := by simp
  have heq : Finset.univ.filter (fun i : Fin n ↦ i.val < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin n ↦ i.val < k)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [heq, Finset.sum_insert hmem, add_comm]

/-- For `n ≤ k`, `cusum y k` equals the total sum of `y`. -/
theorem cusum_of_le (y : Fin n → ℝ) {k : ℕ} (hk : n ≤ k) :
    cusum y k = ∑ i : Fin n, y i := by
  unfold cusum; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact lt_of_lt_of_le i.isLt hk

/-- Difference of cumulative sums over a discrete closed interval `[a, b] ⊆ Fin n`. -/
theorem cusum_sub_cusum (y : Fin n → ℝ) {a b : Fin n} (hab : a ≤ b) :
    cusum y (b.val + 1) - cusum y a.val = ∑ j ∈ Finset.Icc a b, y j := by
  unfold cusum
  have hsub : Finset.univ.filter (fun i : Fin n ↦ i.val < a.val) ⊆
      Finset.univ.filter (fun i : Fin n ↦ i.val < b.val + 1) := fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact lt_of_lt_of_le hi (Nat.le_succ_of_le hab)
  have hsdiff : Finset.univ.filter (fun i : Fin n ↦ i.val < b.val + 1) \
      Finset.univ.filter (fun i : Fin n ↦ i.val < a.val) = Finset.Icc a b := by
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc,
      Fin.le_def]
    omega
  rw [← Finset.sum_sdiff_eq_sub hsub, hsdiff]

/-- Arithmetic mean of `y : Fin n → ℝ` over the discrete closed interval `[a, b] ⊆ Fin n`. -/
noncomputable def blockAvg (y : Fin n → ℝ) (a b : Fin n) : ℝ :=
  (∑ j ∈ Finset.Icc a b, y j) / ((b.val - a.val + 1 : ℕ) : ℝ)

theorem blockAvg_def (y : Fin n → ℝ) (a b : Fin n) :
    blockAvg y a b = (∑ j ∈ Finset.Icc a b, y j) / ((b.val - a.val + 1 : ℕ) : ℝ) := rfl

@[simp, grind =]
theorem blockAvg_self (y : Fin n → ℝ) (i : Fin n) : blockAvg y i i = y i := by simp [blockAvg]

private lemma card_Icc_fin {a b : Fin n} (hab : a ≤ b) :
    (Finset.Icc a b).card = b.val - a.val + 1 := by
  rw [Fin.card_Icc]; have : a.val ≤ b.val := hab; omega

/-- Monotonicity of `blockAvg` in the data vector `y`. -/
theorem blockAvg_mono {y₁ y₂ : Fin n → ℝ} (h : ∀ j, y₁ j ≤ y₂ j) (a b : Fin n) :
    blockAvg y₁ a b ≤ blockAvg y₂ a b :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ h j) (by positivity)

/-- Additivity of `blockAvg` in the data vector `y`. -/
theorem blockAvg_add (y₁ y₂ : Fin n → ℝ) (a b : Fin n) :
    blockAvg (fun j ↦ y₁ j + y₂ j) a b = blockAvg y₁ a b + blockAvg y₂ a b := by
  simp [blockAvg, Finset.sum_add_distrib, add_div]

/-- Homogeneity of `blockAvg` with respect to scalar multiplication of `y`. -/
theorem blockAvg_const_mul (c : ℝ) (y : Fin n → ℝ) (a b : Fin n) :
    blockAvg (fun j ↦ c * y j) a b = c * blockAvg y a b := by
  unfold blockAvg; rw [← Finset.mul_sum, mul_div_assoc]

/-- The block average of a constant vector on any nonempty interval `[a, b]` (`a ≤ b`) is `c`. -/
theorem blockAvg_const (c : ℝ) {a b : Fin n} (hab : a ≤ b) : blockAvg (fun _ ↦ c) a b = c := by
  unfold blockAvg
  rw [Finset.sum_const, nsmul_eq_mul, card_Icc_fin hab, mul_div_cancel_left₀ c (by positivity)]

/-- Shift equivariance of `blockAvg` on any nonempty interval `[a, b]` (`a ≤ b`). -/
theorem blockAvg_add_const (y : Fin n → ℝ) (c : ℝ) {a b : Fin n} (hab : a ≤ b) :
    blockAvg (fun j ↦ y j + c) a b = blockAvg y a b + c := by
  rw [blockAvg_add, blockAvg_const c hab]

private lemma sum_Icc_eq_mul_blockAvg (y : Fin n → ℝ) (a b : Fin n) :
    ∑ j ∈ Finset.Icc a b, y j = ((b.val - a.val + 1 : ℕ) : ℝ) * blockAvg y a b := by
  unfold blockAvg; have hpos : ((b.val - a.val + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hpos]

private lemma blockAvg_split_eq (y : Fin n → ℝ) {a m b : Fin n} (ham : a ≤ m) (hmb : m < b) :
    ((b.val - a.val + 1 : ℕ) : ℝ) * blockAvg y a b =
      ((m.val - a.val + 1 : ℕ) : ℝ) * blockAvg y a m +
        ((b.val - (m.val + 1) + 1 : ℕ) : ℝ) * blockAvg y ⟨m.val + 1, by omega⟩ b := by
  rw [← sum_Icc_eq_mul_blockAvg y a b, ← sum_Icc_eq_mul_blockAvg y a m,
    ← sum_Icc_eq_mul_blockAvg y ⟨m.val + 1, by omega⟩ b]
  have hdisj : Disjoint (Finset.Icc a m) (Finset.Icc (⟨m.val + 1, by omega⟩ : Fin n) b) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      simp only [Finset.mem_Icc, Fin.le_def] at hj1 hj2; omega
  have hunion : Finset.Icc a m ∪ Finset.Icc (⟨m.val + 1, by omega⟩ : Fin n) b =
      Finset.Icc a b := by
    ext j; simp only [Finset.mem_union, Finset.mem_Icc, Fin.le_def]
    have h1 : a.val ≤ m.val := ham; have h2 : m.val < b.val := hmb; omega
  rw [← Finset.sum_union hdisj, hunion]

private lemma blockAvg_split_bounds (y : Fin n → ℝ) {a m b : Fin n} (ham : a ≤ m) (hmb : m < b) :
    min (blockAvg y a m) (blockAvg y ⟨m.val + 1, by omega⟩ b) ≤ blockAvg y a b ∧
      blockAvg y a b ≤ max (blockAvg y a m) (blockAvg y ⟨m.val + 1, by omega⟩ b) := by
  set w1 : ℝ := ((m.val - a.val + 1 : ℕ) : ℝ)
  set w2 : ℝ := ((b.val - (m.val + 1) + 1 : ℕ) : ℝ)
  set w : ℝ := ((b.val - a.val + 1 : ℕ) : ℝ)
  have hw_eq : w = w1 + w2 := by
    dsimp [w, w1, w2]; norm_cast
    have h1 : a.val ≤ m.val := ham; have h2 : m.val < b.val := hmb; omega
  have hw_pos : 0 < w := by positivity
  have hw1_pos : 0 < w1 := by positivity
  have hw2_pos : 0 < w2 := by positivity
  have hsplit : w * blockAvg y a b =
      w1 * blockAvg y a m + w2 * blockAvg y ⟨m.val + 1, by omega⟩ b :=
    blockAvg_split_eq y ham hmb
  refine ⟨le_of_mul_le_mul_left ?_ hw_pos, le_of_mul_le_mul_left ?_ hw_pos⟩
  · have h1 := min_le_left (blockAvg y a m) (blockAvg y ⟨m.val + 1, by omega⟩ b)
    have h2 := min_le_right (blockAvg y a m) (blockAvg y ⟨m.val + 1, by omega⟩ b)
    rw [hsplit, hw_eq]; nlinarith
  · have h1 := le_max_left (blockAvg y a m) (blockAvg y ⟨m.val + 1, by omega⟩ b)
    have h2 := le_max_right (blockAvg y a m) (blockAvg y ⟨m.val + 1, by omega⟩ b)
    rw [hsplit, hw_eq]; nlinarith

/-! ### Min-Max Formula for Ordered Isotonic Regression -/

/-- Finite-sample isotonic regression (monotone least-squares estimator) of ordered data
`y : Fin n → ℝ`, defined by the Barlow-Bartholomew-Bremner-Brunk min-max formula. -/
noncomputable def isotonicOrdered (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  (Finset.univ.filter (i ≤ ·)).inf' ⟨i, by simp⟩ fun b ↦
    (Finset.univ.filter (· ≤ i)).sup' ⟨i, by simp⟩ fun a ↦ blockAvg y a b

theorem isotonicOrdered_def (y : Fin n → ℝ) (i : Fin n) :
    isotonicOrdered y i =
      (Finset.univ.filter (i ≤ ·)).inf' ⟨i, by simp⟩ fun b ↦
        (Finset.univ.filter (· ≤ i)).sup' ⟨i, by simp⟩ fun a ↦ blockAvg y a b := rfl

/-- The ordered isotonic regression `isotonicOrdered y` is nondecreasing. -/
theorem monotone_isotonicOrdered (y : Fin n → ℝ) : Monotone (isotonicOrdered y) := by
  intro i j hij
  unfold isotonicOrdered
  refine Finset.le_inf' _ _ fun b hb ↦ ?_
  have hbi : b ∈ Finset.univ.filter (i ≤ ·) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; exact le_trans hij hb
  refine le_trans (Finset.inf'_le _ hbi) (Finset.sup'_le _ _ fun a ha ↦ ?_)
  have haj : a ∈ Finset.univ.filter (· ≤ j) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact le_trans ha hij
  exact Finset.le_sup' (fun a' ↦ blockAvg y a' b) haj

/-- Order preservation: `y₁ ≤ y₂` pointwise implies `isotonicOrdered y₁ ≤ isotonicOrdered y₂`. -/
theorem isotonicOrdered_mono {y₁ y₂ : Fin n → ℝ} (h : ∀ i, y₁ i ≤ y₂ i) (i : Fin n) :
    isotonicOrdered y₁ i ≤ isotonicOrdered y₂ i := by
  unfold isotonicOrdered
  refine Finset.le_inf' _ _ fun b hb ↦
    le_trans (Finset.inf'_le _ hb) (Finset.sup'_le _ _ fun a ha ↦ ?_)
  exact le_trans (blockAvg_mono h a b) (Finset.le_sup' (fun a' ↦ blockAvg y₂ a' b) ha)

/-- Shift equivariance of `isotonicOrdered`. -/
theorem isotonicOrdered_add_const (y : Fin n → ℝ) (c : ℝ) (i : Fin n) :
    isotonicOrdered (fun j ↦ y j + c) i = isotonicOrdered y i + c := by
  unfold isotonicOrdered
  apply le_antisymm
  · rw [← sub_le_iff_le_add]
    refine Finset.le_inf' _ _ fun b hb ↦ ?_
    rw [sub_le_iff_le_add]
    refine le_trans (Finset.inf'_le _ hb) (Finset.sup'_le _ _ fun a ha ↦ ?_)
    have hab : a ≤ b := le_trans (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    rw [blockAvg_add_const y c hab]
    exact add_le_add_left (Finset.le_sup' (fun a' ↦ blockAvg y a' b) ha) c
  · refine Finset.le_inf' _ _ fun b hb ↦ ?_
    have hinf := Finset.inf'_le (fun b' ↦ (Finset.univ.filter (· ≤ i)).sup' ⟨i, by simp⟩
      fun a ↦ blockAvg y a b') hb
    refine le_trans (add_le_add_left hinf c) ?_
    rw [← le_sub_iff_add_le]
    refine Finset.sup'_le _ _ fun a ha ↦ ?_
    rw [le_sub_iff_add_le]
    have hab : a ≤ b := le_trans (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    rw [← blockAvg_add_const y c hab]
    exact Finset.le_sup' (fun a' ↦ blockAvg (fun j ↦ y j + c) a' b) ha

/-- Positive scale equivariance of `isotonicOrdered`. -/
theorem isotonicOrdered_const_mul (y : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c) (i : Fin n) :
    isotonicOrdered (fun j ↦ c * y j) i = c * isotonicOrdered y i := by
  unfold isotonicOrdered
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp only [zero_mul]
    apply le_antisymm
    · refine le_trans (Finset.inf'_le _ (by simp : i ∈ Finset.univ.filter (i ≤ ·)))
        (Finset.sup'_le _ _ fun a _ ↦ by simp [blockAvg])
    · refine Finset.le_inf' _ _ fun b _ ↦
        le_trans (by simp [blockAvg]) (Finset.le_sup' _ (by simp : i ∈ Finset.univ.filter (· ≤ i)))
  · apply le_antisymm
    · rw [← div_le_iff₀' hc_pos]
      refine Finset.le_inf' _ _ fun b hb ↦ ?_
      rw [div_le_iff₀' hc_pos]
      refine le_trans (Finset.inf'_le _ hb) (Finset.sup'_le _ _ fun a ha ↦ ?_)
      rw [blockAvg_const_mul]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun a' ↦ blockAvg y a' b) ha) hc
    · refine Finset.le_inf' _ _ fun b hb ↦ ?_
      have hinf := Finset.inf'_le (fun b' ↦ (Finset.univ.filter (· ≤ i)).sup' ⟨i, by simp⟩
        fun a ↦ blockAvg y a b') hb
      refine le_trans (mul_le_mul_of_nonneg_left hinf hc) ?_
      rw [← le_div_iff₀' hc_pos]
      refine Finset.sup'_le _ _ fun a ha ↦ ?_
      rw [le_div_iff₀' hc_pos, ← blockAvg_const_mul]
      exact Finset.le_sup' (fun a' ↦ blockAvg (fun j ↦ c * y j) a' b) ha

/-- Isotonic regression of a constant vector equals the constant. -/
@[simp]
theorem isotonicOrdered_const (c : ℝ) (i : Fin n) : isotonicOrdered (fun _ ↦ c) i = c := by
  unfold isotonicOrdered
  apply le_antisymm
  · refine le_trans (Finset.inf'_le _ (by simp : i ∈ Finset.univ.filter (i ≤ ·)))
      (Finset.sup'_le _ _ fun a ha ↦ by rw [blockAvg_const c (Finset.mem_filter.mp ha).2])
  · refine Finset.le_inf' _ _ fun b hb ↦
      le_trans (by rw [blockAvg_const c (Finset.mem_filter.mp hb).2])
        (Finset.le_sup' _ (by simp : i ∈ Finset.univ.filter (· ≤ i)))

/-- Uniform lower bound propagation for `isotonicOrdered`. -/
theorem le_isotonicOrdered_of_le {y : Fin n → ℝ} {a : ℝ} (h : ∀ j, a ≤ y j) (i : Fin n) :
    a ≤ isotonicOrdered y i :=
  isotonicOrdered_const a i ▸ isotonicOrdered_mono h i

/-- Uniform upper bound propagation for `isotonicOrdered`. -/
theorem isotonicOrdered_le_of_le {y : Fin n → ℝ} {b : ℝ} (h : ∀ j, y j ≤ b) (i : Fin n) :
    isotonicOrdered y i ≤ b :=
  isotonicOrdered_const b i ▸ isotonicOrdered_mono h i

/-- `isotonicOrdered` is `1`-Lipschitz in the supremum metric on `Fin n → ℝ`. -/
theorem lipschitzWith_one_isotonicOrdered : LipschitzWith 1 (isotonicOrdered (n := n)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro y₁ y₂
  simp only [NNReal.coe_one, one_mul]
  rw [dist_pi_le_iff dist_nonneg]
  intro i
  rw [Real.dist_eq, abs_le]
  have hle : ∀ u v : Fin n → ℝ, ∀ j, u j ≤ v j + dist u v := fun u v j ↦ by
    have hj : |u j - v j| ≤ dist u v := by simpa [Real.dist_eq] using dist_le_pi_dist u v j
    linarith [(abs_le.mp hj).2]
  have hu := isotonicOrdered_mono (hle y₁ y₂) i
  have hl := isotonicOrdered_mono (hle y₂ y₁) i
  rw [isotonicOrdered_add_const] at hu hl
  rw [dist_comm] at hl
  exact ⟨by linarith, by linarith⟩

/-- Continuity of `isotonicOrdered` on `Fin n → ℝ`. -/
theorem continuous_isotonicOrdered : Continuous (isotonicOrdered (n := n)) :=
  lipschitzWith_one_isotonicOrdered.continuous

/-- Borel measurability of `isotonicOrdered` on `Fin n → ℝ`. -/
theorem measurable_isotonicOrdered : Measurable (isotonicOrdered (n := n)) :=
  continuous_isotonicOrdered.measurable

/-- Pointwise upper bound on `isotonicOrdered (f + ε) i` for a monotone signal `f` and any
window right endpoint `b ≥ i`. -/
theorem isotonicOrdered_le_of_monotone {f : Fin n → ℝ} (hf : Monotone f) (ε : Fin n → ℝ)
    {i b : Fin n} (hib : i ≤ b) :
    isotonicOrdered (fun j ↦ f j + ε j) i ≤
      f b + (Finset.univ.filter (· ≤ i)).sup' ⟨i, by simp⟩ (fun a ↦ blockAvg ε a b) := by
  unfold isotonicOrdered
  refine le_trans (Finset.inf'_le _ (by simp [hib] : b ∈ Finset.univ.filter (i ≤ ·)))
    (Finset.sup'_le _ _ fun a ha ↦ ?_)
  have hab : a ≤ b := le_trans (Finset.mem_filter.mp ha).2 hib
  rw [blockAvg_add]
  have hf_le : blockAvg f a b ≤ f b := by
    unfold blockAvg
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((b.val - a.val + 1 : ℕ) : ℝ))]
    calc ∑ j ∈ Finset.Icc a b, f j
        ≤ ∑ _j ∈ Finset.Icc a b, f b := Finset.sum_le_sum fun j hj ↦ hf (Finset.mem_Icc.mp hj).2
      _ = f b * ((b.val - a.val + 1 : ℕ) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, card_Icc_fin hab, mul_comm]
  exact add_le_add hf_le (Finset.le_sup' (fun a' ↦ blockAvg ε a' b) ha)

/-- Pointwise lower bound on `isotonicOrdered (f + ε) i` for a monotone signal `f` and any
window left endpoint `a ≤ i`. -/
theorem le_isotonicOrdered_of_monotone {f : Fin n → ℝ} (hf : Monotone f) (ε : Fin n → ℝ)
    {a i : Fin n} (hai : a ≤ i) :
    f a + (Finset.univ.filter (i ≤ ·)).inf' ⟨i, by simp⟩ (fun b ↦ blockAvg ε a b) ≤
      isotonicOrdered (fun j ↦ f j + ε j) i := by
  unfold isotonicOrdered
  refine Finset.le_inf' _ _ fun b hb ↦ ?_
  have hab : a ≤ b := le_trans hai (Finset.mem_filter.mp hb).2
  have ha : a ∈ Finset.univ.filter (· ≤ i) := by simp [hai]
  refine le_trans ?_ (Finset.le_sup' (fun a' ↦ blockAvg (fun j ↦ f j + ε j) a' b) ha)
  rw [blockAvg_add]
  have hf_ge : f a ≤ blockAvg f a b := by
    unfold blockAvg
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((b.val - a.val + 1 : ℕ) : ℝ))]
    calc f a * ((b.val - a.val + 1 : ℕ) : ℝ)
        = ∑ _j ∈ Finset.Icc a b, f a := by
          rw [Finset.sum_const, nsmul_eq_mul, card_Icc_fin hab, mul_comm]
      _ ≤ ∑ j ∈ Finset.Icc a b, f j := Finset.sum_le_sum fun j hj ↦ hf (Finset.mem_Icc.mp hj).1
  exact add_le_add hf_ge (Finset.inf'_le (fun b' ↦ blockAvg ε a b') hb)

/-! ### Greatest Convex Minorant (GCM) Characterization -/

/-- Cumulative sum of `isotonicOrdered y`, forming the greatest convex minorant of the cusum
diagram of `y`. -/
noncomputable def gcmCusum (y : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), isotonicOrdered y j

theorem gcmCusum_def (y : Fin n → ℝ) (k : ℕ) :
    gcmCusum y k = ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), isotonicOrdered y j := rfl

@[simp, grind =]
theorem gcmCusum_zero (y : Fin n → ℝ) : gcmCusum y 0 = 0 := by simp [gcmCusum]

private lemma blockAvg_le_of_right_jump (y : Fin n → ℝ) {q : Fin n}
    (hq : ∀ h : q.val + 1 < n, isotonicOrdered y q < isotonicOrdered y ⟨q.val + 1, h⟩)
    {a : Fin n} (haq : a ≤ q) : blockAvg y a q ≤ isotonicOrdered y q := by
  by_contra hlt; push Not at hlt
  obtain ⟨bstar, hbstar_mem, hbstar_eq⟩ := Finset.exists_mem_eq_inf'
    (⟨q, by simp⟩ : (Finset.univ.filter (q ≤ ·)).Nonempty)
    (fun b ↦ (Finset.univ.filter (· ≤ q)).sup' ⟨q, by simp⟩ fun a' ↦ blockAvg y a' b)
  have hbstar_bound : ∀ a' ≤ q, blockAvg y a' bstar ≤ isotonicOrdered y q := fun a' ha' ↦
    calc
      blockAvg y a' bstar ≤
          (Finset.univ.filter (· ≤ q)).sup' ⟨q, by simp⟩ (fun a'' ↦ blockAvg y a'' bstar) :=
        Finset.le_sup' (fun a'' ↦ blockAvg y a'' bstar) (by simp [ha'])
      _ = isotonicOrdered y q := hbstar_eq.symm
  have hqb : q < bstar :=
    lt_of_le_of_ne (Finset.mem_filter.mp hbstar_mem).2 fun hEq ↦ by
      have h := hbstar_bound a haq; rw [← hEq] at h; linarith
  have hq1_lt : q.val + 1 < n := by omega
  let q1 : Fin n := ⟨q.val + 1, hq1_lt⟩
  have hsup_ge : isotonicOrdered y q1 ≤
      (Finset.univ.filter (· ≤ q1)).sup' ⟨q1, by simp⟩ (fun a' ↦ blockAvg y a' bstar) :=
    Finset.inf'_le (fun b ↦ (Finset.univ.filter (· ≤ q1)).sup' ⟨q1, by simp⟩ fun a' ↦
      blockAvg y a' b) (by simp [show q1 ≤ bstar from hqb])
  obtain ⟨astar, hastar_mem, hastar_eq⟩ := Finset.exists_mem_eq_sup'
    (⟨q1, by simp⟩ : (Finset.univ.filter (· ≤ q1)).Nonempty) (fun a' ↦ blockAvg y a' bstar)
  have havg_astar : isotonicOrdered y q1 ≤ blockAvg y astar bstar := by rwa [← hastar_eq]
  rcases (Finset.mem_filter.mp hastar_mem).2.eq_or_lt with rfl | hastar_lt
  · have hmin := (blockAvg_split_bounds y haq hqb).1
    have hgt := lt_min hlt (lt_of_lt_of_le (hq hq1_lt) havg_astar)
    linarith [hbstar_bound a haq]
  · have hastar_le_q : astar ≤ q := by
      change astar.val ≤ q.val; have : astar.val < q.val + 1 := hastar_lt; omega
    linarith [hbstar_bound astar hastar_le_q, hq hq1_lt]

private lemma le_blockAvg_of_left_jump (y : Fin n → ℝ) {p : Fin n}
    (hp : ∀ h : 0 < p.val, isotonicOrdered y ⟨p.val - 1, by omega⟩ < isotonicOrdered y p)
    {b : Fin n} (hpb : p ≤ b) : isotonicOrdered y p ≤ blockAvg y p b := by
  by_contra hlt; push Not at hlt
  have hsup_ge : isotonicOrdered y p ≤
      (Finset.univ.filter (· ≤ p)).sup' ⟨p, by simp⟩ (fun a ↦ blockAvg y a b) :=
    Finset.inf'_le (fun b' ↦ (Finset.univ.filter (· ≤ p)).sup' ⟨p, by simp⟩ fun a ↦
      blockAvg y a b') (by simp [hpb])
  obtain ⟨astar, hastar_mem, hastar_eq⟩ := Finset.exists_mem_eq_sup'
    (⟨p, by simp⟩ : (Finset.univ.filter (· ≤ p)).Nonempty) (fun a ↦ blockAvg y a b)
  have havg_astar : isotonicOrdered y p ≤ blockAvg y astar b := by rwa [← hastar_eq]
  have hastar_lt : astar < p :=
    lt_of_le_of_ne (Finset.mem_filter.mp hastar_mem).2 fun hEq ↦ by linarith [hEq ▸ havg_astar]
  have hp_pos : 0 < p.val := by omega
  let p' : Fin n := ⟨p.val - 1, by omega⟩
  have hp'_succ : (⟨p'.val + 1, by change p.val - 1 + 1 < n; omega⟩ : Fin n) = p := by
    ext; change p.val - 1 + 1 = p.val; omega
  have hp'_jump : ∀ h : p'.val + 1 < n,
      isotonicOrdered y p' < isotonicOrdered y ⟨p'.val + 1, h⟩ := fun h ↦ by
    have heq : (⟨p'.val + 1, h⟩ : Fin n) = p := by ext; change p.val - 1 + 1 = p.val; omega
    rw [heq]; exact hp hp_pos
  have hastar_le_p' : astar ≤ p' := by
    change astar.val ≤ p.val - 1; have : astar.val < p.val := hastar_lt; omega
  have hlt_left := lt_of_le_of_lt (blockAvg_le_of_right_jump y hp'_jump hastar_le_p') (hp hp_pos)
  have hp'_lt_b : p' < b := by
    change p.val - 1 < b.val; have : p.val ≤ b.val := hpb; omega
  have hmax := (blockAvg_split_bounds y hastar_le_p' hp'_lt_b).2
  rw [hp'_succ] at hmax
  have hmax_lt := max_lt hlt_left hlt
  linarith

private lemma exists_left_endpoint (y : Fin n → ℝ) (r : Fin n) :
    ∃ p : Fin n, p ≤ r ∧
      (∀ j ∈ Finset.Icc p r, isotonicOrdered y j = isotonicOrdered y r) ∧
      (∀ h : 0 < p.val, isotonicOrdered y ⟨p.val - 1, by omega⟩ < isotonicOrdered y p) := by
  let S := Finset.univ.filter (fun j : Fin n ↦ j ≤ r ∧ isotonicOrdered y j = isotonicOrdered y r)
  have hS : S.Nonempty := ⟨r, by simp [S]⟩
  let p := S.min' hS
  have hp_mem := Finset.min'_mem S hS
  have hp_le : p ≤ r := (Finset.mem_filter.mp hp_mem).2.1
  have hp_eq : isotonicOrdered y p = isotonicOrdered y r := (Finset.mem_filter.mp hp_mem).2.2
  refine ⟨p, hp_le, fun j hj ↦ ?_, fun hpos ↦ ?_⟩
  · have h1 := monotone_isotonicOrdered y (Finset.mem_Icc.mp hj).1
    have h2 := monotone_isotonicOrdered y (Finset.mem_Icc.mp hj).2
    linarith
  · let p' : Fin n := ⟨p.val - 1, by omega⟩
    have hp'_lt : p' < p := by change p.val - 1 < p.val; omega
    rcases (monotone_isotonicOrdered y hp'_lt.le).eq_or_lt with heq | hlt
    · have hp'_mem : p' ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨le_trans hp'_lt.le hp_le, heq.trans hp_eq⟩
      exact absurd (lt_of_le_of_lt (Finset.min'_le S p' hp'_mem) hp'_lt) (lt_irrefl _)
    · exact hlt

private lemma gcmCusum_eq_cusum_of_right_jump (y : Fin n → ℝ) (m : ℕ) :
    ∀ (q : Fin n), q.val ≤ m →
      (∀ h : q.val + 1 < n, isotonicOrdered y q < isotonicOrdered y ⟨q.val + 1, h⟩) →
      gcmCusum y (q.val + 1) = cusum y (q.val + 1) := by
  induction m with
  | zero =>
    intro q hq0 hq_jump
    have hq_eq0 : q.val = 0 := Nat.eq_zero_of_le_zero hq0
    have hle := blockAvg_le_of_right_jump y hq_jump (le_refl q)
    have hge := le_blockAvg_of_left_jump y (p := q) (fun h ↦ absurd h (by omega)) (le_refl q)
    have hval : isotonicOrdered y q = y q := by simp only [blockAvg_self] at hle hge; linarith
    change cusum (isotonicOrdered y) (q.val + 1) = cusum y (q.val + 1)
    rw [hq_eq0, cusum_succ (isotonicOrdered y) (by omega), cusum_succ y (by omega),
      cusum_zero, cusum_zero]
    have hq' : (⟨0, by omega⟩ : Fin n) = q := by ext; exact hq_eq0.symm
    rw [hq', hval]
  | succ m ih =>
    intro q hqm hq_jump
    obtain ⟨p, hpq, hconst, hp_jump⟩ := exists_left_endpoint y q
    have havg_le := blockAvg_le_of_right_jump y hq_jump hpq
    have havg_ge := le_blockAvg_of_left_jump y hp_jump hpq
    have hpq_val : isotonicOrdered y p = isotonicOrdered y q :=
      hconst p (Finset.left_mem_Icc.mpr hpq)
    have hsum_block : ∑ j ∈ Finset.Icc p q, isotonicOrdered y j = ∑ j ∈ Finset.Icc p q, y j := by
      rw [sum_Icc_eq_mul_blockAvg y p q, show blockAvg y p q = isotonicOrdered y q by linarith]
      calc ∑ j ∈ Finset.Icc p q, isotonicOrdered y j
          = ∑ _j ∈ Finset.Icc p q, isotonicOrdered y q := Finset.sum_congr rfl hconst
        _ = ((q.val - p.val + 1 : ℕ) : ℝ) * isotonicOrdered y q := by
          rw [Finset.sum_const, nsmul_eq_mul, card_Icc_fin hpq]
    have hprev : gcmCusum y p.val = cusum y p.val := by
      by_cases hp0 : p.val = 0
      · simp [hp0]
      · have hp_pos : 0 < p.val := Nat.pos_of_ne_zero hp0
        let p' : Fin n := ⟨p.val - 1, by omega⟩
        have hp'_le_m : p'.val ≤ m := by
          have : p.val ≤ q.val := hpq; change p.val - 1 ≤ m; omega
        have hp'_jump : ∀ h : p'.val + 1 < n,
            isotonicOrdered y p' < isotonicOrdered y ⟨p'.val + 1, h⟩ := fun h ↦ by
          have heq : (⟨p'.val + 1, h⟩ : Fin n) = p := by ext; change p.val - 1 + 1 = p.val; omega
          rw [heq]; exact hp_jump hp_pos
        have := ih p' hp'_le_m hp'_jump
        have hp'_succ : p'.val + 1 = p.val := by change p.val - 1 + 1 = p.val; omega
        rwa [hp'_succ] at this
    have h1 := cusum_sub_cusum (isotonicOrdered y) hpq
    have h2 := cusum_sub_cusum y hpq
    change cusum (isotonicOrdered y) p.val = cusum y p.val at hprev
    change cusum (isotonicOrdered y) (q.val + 1) = cusum y (q.val + 1)
    linarith

/-- At every strict jump `isotonicOrdered y ⟨k - 1, _⟩ < isotonicOrdered y ⟨k, hk⟩`, the GCM
cusum touches the original cusum diagram. -/
theorem gcmCusum_eq_cusum_of_lt (y : Fin n → ℝ) {k : ℕ} (hk : k < n) (hk0 : 0 < k)
    (hlt : isotonicOrdered y ⟨k - 1, by omega⟩ < isotonicOrdered y ⟨k, hk⟩) :
    gcmCusum y k = cusum y k := by
  let q : Fin n := ⟨k - 1, by omega⟩
  have hq_succ : q.val + 1 = k := by change k - 1 + 1 = k; omega
  have h := gcmCusum_eq_cusum_of_right_jump y q.val q le_rfl fun h' ↦ by
    have heq : (⟨q.val + 1, h'⟩ : Fin n) = ⟨k, hk⟩ := by ext; exact hq_succ
    rw [heq]; exact hlt
  rwa [hq_succ] at h

/-- At the right endpoint `n`, the GCM cusum equals the total cusum. -/
theorem gcmCusum_eq_cusum_end (y : Fin n → ℝ) : gcmCusum y n = cusum y n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · let q : Fin n := ⟨n - 1, by omega⟩
    have hq_succ : q.val + 1 = n := by change n - 1 + 1 = n; omega
    have h := gcmCusum_eq_cusum_of_right_jump y q.val q le_rfl (fun h ↦ absurd h (by omega))
    rwa [hq_succ] at h

/-- The GCM cusum lies everywhere below the cusum diagram on `{0, ..., n}`. -/
theorem gcmCusum_le_cusum (y : Fin n → ℝ) {k : ℕ} (hk : k ≤ n) :
    gcmCusum y k ≤ cusum y k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  · let r : Fin n := ⟨k - 1, by omega⟩
    have hr_succ : r.val + 1 = k := by change k - 1 + 1 = k; omega
    obtain ⟨p, hpr, hconst, hp_jump⟩ := exists_left_endpoint y r
    have havg_ge := le_blockAvg_of_left_jump y hp_jump hpr
    have hpr_val : isotonicOrdered y p = isotonicOrdered y r :=
      hconst p (Finset.left_mem_Icc.mpr hpr)
    have hsum_le : ∑ j ∈ Finset.Icc p r, isotonicOrdered y j ≤ ∑ j ∈ Finset.Icc p r, y j := by
      rw [sum_Icc_eq_mul_blockAvg y p r]
      calc ∑ j ∈ Finset.Icc p r, isotonicOrdered y j
          = ((r.val - p.val + 1 : ℕ) : ℝ) * isotonicOrdered y r := by
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_Icc_fin hpr]
        _ ≤ ((r.val - p.val + 1 : ℕ) : ℝ) * blockAvg y p r := by
            rw [← hpr_val]; exact mul_le_mul_of_nonneg_left havg_ge (by positivity)
    have hprev : gcmCusum y p.val = cusum y p.val := by
      by_cases hp0 : p.val = 0
      · simp [hp0]
      · exact gcmCusum_eq_cusum_of_lt y p.isLt (Nat.pos_of_ne_zero hp0)
          (hp_jump (Nat.pos_of_ne_zero hp0))
    have h1 := cusum_sub_cusum (isotonicOrdered y) hpr
    have h2 := cusum_sub_cusum y hpr
    rw [hr_succ] at h1 h2
    change cusum (isotonicOrdered y) p.val = cusum y p.val at hprev
    change cusum (isotonicOrdered y) k ≤ cusum y k
    linarith

private lemma discrete_convex_secant {h : ℕ → ℝ}
    (hconv : ∀ j, j + 1 < n → h (j + 1) - h j ≤ h (j + 2) - h (j + 1))
    {L k R : ℕ} (hLk : L ≤ k) (hkR : k ≤ R) (hRn : R ≤ n) :
    ((R - L : ℕ) : ℝ) * h k ≤ ((R - k : ℕ) : ℝ) * h L + ((k - L : ℕ) : ℝ) * h R := by
  have hmono : ∀ a b, a ≤ b → b + 1 ≤ n → h (a + 1) - h a ≤ h (b + 1) - h b := fun a b hab hbn ↦ by
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih => exact le_trans (ih (by omega)) (hconv m (by omega))
  have htele : ∀ a b, a ≤ b → h b - h a = ∑ j ∈ Finset.Ico a b, (h (j + 1) - h j) :=
    fun a b hab ↦ by
      induction hab with
      | refl => simp
      | @step m hm ih => rw [Finset.sum_Ico_succ_top hm, ← ih]; ring
  rcases hLk.eq_or_lt with rfl | hLk_lt
  · simp
  · rcases hkR.eq_or_lt with rfl | hkR_lt
    · simp
    · set d := h k - h (k - 1)
      have hleft : h k - h L ≤ ((k - L : ℕ) : ℝ) * d := by
        rw [htele L k hLk]
        calc ∑ j ∈ Finset.Ico L k, (h (j + 1) - h j)
            ≤ ∑ _j ∈ Finset.Ico L k, d := Finset.sum_le_sum fun j hj ↦ by
              have := hmono j (k - 1) (by have := (Finset.mem_Ico.mp hj).2; omega) (by omega)
              rwa [show k - 1 + 1 = k by omega] at this
          _ = ((k - L : ℕ) : ℝ) * d := by rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
      have hright : ((R - k : ℕ) : ℝ) * d ≤ h R - h k := by
        rw [htele k R hkR]
        calc ((R - k : ℕ) : ℝ) * d = ∑ _j ∈ Finset.Ico k R, d := by
              rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
          _ ≤ ∑ j ∈ Finset.Ico k R, (h (j + 1) - h j) := Finset.sum_le_sum fun j hj ↦ by
              have hmem := Finset.mem_Ico.mp hj
              have := hmono (k - 1) j (by omega) (by omega)
              rwa [show k - 1 + 1 = k by omega] at this
      have hRL : ((R - L : ℕ) : ℝ) = ((R - k : ℕ) : ℝ) + ((k - L : ℕ) : ℝ) := by norm_cast; omega
      have h1 := mul_le_mul_of_nonneg_left hleft (by positivity : (0 : ℝ) ≤ ((R - k : ℕ) : ℝ))
      have h2 := mul_le_mul_of_nonneg_left hright (by positivity : (0 : ℝ) ≤ ((k - L : ℕ) : ℝ))
      have hcomm : ((R - k : ℕ) : ℝ) * (((k - L : ℕ) : ℝ) * d) =
          ((k - L : ℕ) : ℝ) * (((R - k : ℕ) : ℝ) * d) := by ring
      have hcomb : ((R - k : ℕ) : ℝ) * (h k - h L) ≤ ((k - L : ℕ) : ℝ) * (h R - h k) :=
        le_trans h1 (hcomm ▸ h2)
      rw [hRL]; linarith

/-- Greatest convex minorant property: every discretely convex function `h` lying below `cusum y`
on `{0, ..., n}` lies everywhere below `gcmCusum y`. -/
theorem le_gcmCusum_of_convex_minorant (y : Fin n → ℝ) {h : ℕ → ℝ}
    (hle : ∀ k ≤ n, h k ≤ cusum y k)
    (hconv : ∀ j, j + 1 < n → h (j + 1) - h j ≤ h (j + 2) - h (j + 1)) :
    ∀ k ≤ n, h k ≤ gcmCusum y k := by
  intro k hk
  by_cases htouch : gcmCusum y k = cusum y k
  · rw [htouch]; exact hle k hk
  · let SL := (Finset.range (k + 1)).filter (fun j ↦ gcmCusum y j = cusum y j)
    let SR := (Finset.Icc k n).filter (fun j ↦ gcmCusum y j = cusum y j)
    have hSL : SL.Nonempty := ⟨0, by simp [SL]⟩
    have hSR : SR.Nonempty := ⟨n, by simp [SR, hk, gcmCusum_eq_cusum_end]⟩
    let L := SL.max' hSL
    let R := SR.min' hSR
    have hL_mem := Finset.max'_mem SL hSL
    have hR_mem := Finset.min'_mem SR hSR
    have hLk : L ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hL_mem).1)
    have hL_eq : gcmCusum y L = cusum y L := (Finset.mem_filter.mp hL_mem).2
    have hkR : k ≤ R := (Finset.mem_Icc.mp (Finset.mem_filter.mp hR_mem).1).1
    have hRn : R ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hR_mem).1).2
    have hR_eq : gcmCusum y R = cusum y R := (Finset.mem_filter.mp hR_mem).2
    have hL_lt_k : L < k := lt_of_le_of_ne hLk (fun hEq ↦ htouch (hEq ▸ hL_eq))
    have hk_lt_R : k < R := lt_of_le_of_ne hkR (fun hEq ↦ htouch (hEq.symm ▸ hR_eq))
    have hno_touch : ∀ m, L < m → m < R → gcmCusum y m ≠ cusum y m := fun m hLm hmR heq ↦ by
      rcases le_or_gt m k with hmk | hkm
      · have := Finset.le_max' SL m (by
          simp only [SL, Finset.mem_filter, Finset.mem_range]; exact ⟨Nat.lt_succ_of_le hmk, heq⟩)
        omega
      · have := Finset.min'_le SR m (by
          simp only [SR, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨le_of_lt hkm, le_trans (le_of_lt hmR) hRn⟩, heq⟩)
        omega
    have hstep_eq : ∀ j : ℕ, L ≤ j → ∀ hjR : j + 1 < R,
        isotonicOrdered y ⟨j, by omega⟩ = isotonicOrdered y ⟨j + 1, by omega⟩ := fun j hLj hjR ↦ by
      have hle_v := monotone_isotonicOrdered y (show (⟨j, by omega⟩ : Fin n) ≤ ⟨j + 1, by omega⟩
        from by change j ≤ j + 1; omega)
      rcases hle_v.eq_or_lt with heq | hlt
      · exact heq
      · exact absurd (gcmCusum_eq_cusum_of_lt y (by omega) (by omega) (by simpa using hlt))
          (hno_touch (j + 1) (by omega) hjR)
    have hconst : ∀ j : ℕ, L ≤ j → ∀ hjR : j < R,
        isotonicOrdered y ⟨j, by omega⟩ = isotonicOrdered y ⟨L, by omega⟩ := fun j hLj hjR ↦ by
      induction j with
      | zero =>
        have hL0 : L = 0 := by omega
        congr 1; ext; exact hL0.symm
      | succ j ih =>
        rcases hLj.eq_or_lt with hEq | hLt
        · congr 1; ext; exact hEq.symm
        · rw [← hstep_eq j (by omega) hjR, ih (by omega) (by omega)]
    set c := isotonicOrdered y ⟨L, by omega⟩
    have hgcm_lin : ∀ m, L ≤ m → m ≤ R →
        gcmCusum y m = gcmCusum y L + ((m - L : ℕ) : ℝ) * c := fun m hLm hmR ↦ by
      induction m with
      | zero => have hL0 : L = 0 := by omega
                simp [hL0]
      | succ m ih =>
        rcases hLm.eq_or_lt with hEq | hLt
        · rw [← hEq]; simp
        · change cusum (isotonicOrdered y) (m + 1) = _
          rw [cusum_succ (isotonicOrdered y) (by omega)]
          change gcmCusum y m + _ = _
          rw [ih (by omega) (by omega), hconst m (by omega) (by omega)]
          have hsub : ((m + 1 - L : ℕ) : ℝ) = ((m - L : ℕ) : ℝ) + 1 := by norm_cast; omega
          rw [hsub]; ring
    have hRL_pos : (0 : ℝ) < ((R - L : ℕ) : ℝ) := by
      have : 0 < R - L := by omega
      exact_mod_cast this
    have hRL_split : ((R - L : ℕ) : ℝ) = ((R - k : ℕ) : ℝ) + ((k - L : ℕ) : ℝ) := by
      norm_cast; omega
    have hgcm_sec : ((R - L : ℕ) : ℝ) * gcmCusum y k =
        ((R - k : ℕ) : ℝ) * gcmCusum y L + ((k - L : ℕ) : ℝ) * gcmCusum y R := by
      rw [hgcm_lin k hLk hkR, hgcm_lin R (le_trans hLk hkR) le_rfl, hRL_split]; ring
    have hsec := discrete_convex_secant hconv hLk hkR hRn
    have h1 := mul_le_mul_of_nonneg_left (hL_eq ▸ hle L (le_trans hLk hk))
      (by positivity : (0 : ℝ) ≤ ((R - k : ℕ) : ℝ))
    have h2 := mul_le_mul_of_nonneg_left (hR_eq ▸ hle R hRn)
      (by positivity : (0 : ℝ) ≤ ((k - L : ℕ) : ℝ))
    exact le_of_mul_le_mul_left (by linarith) hRL_pos

/-! ### KKT Conditions, Orthogonality, Least-Squares Optimality, and `L²` Contraction -/

private lemma sum_mul_sub_isotonicOrdered_eq_abel (y g : Fin n → ℝ) :
    ∑ i : Fin n, g i * (y i - isotonicOrdered y i) =
      ∑ k : Fin (n - 1),
        (g ⟨k.val, by omega⟩ - g ⟨k.val + 1, by omega⟩) *
          (cusum y (k.val + 1) - gcmCusum y (k.val + 1)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · set D : ℕ → ℝ := fun k ↦ cusum y k - gcmCusum y k
    have hD0 : D 0 = 0 := by simp [D]
    have hDn : D n = 0 := by simp [D, gcmCusum_eq_cusum_end]
    have hdiff : ∀ i : Fin n, y i - isotonicOrdered y i = D (i.val + 1) - D i.val := fun i ↦ by
      dsimp [D]
      change y i - isotonicOrdered y i =
        (cusum y (i.val + 1) - cusum (isotonicOrdered y) (i.val + 1)) -
          (cusum y i.val - cusum (isotonicOrdered y) i.val)
      rw [cusum_succ y i.isLt, cusum_succ (isotonicOrdered y) i.isLt]; ring
    rw [show ∑ i : Fin n, g i * (y i - isotonicOrdered y i) =
        (∑ i : Fin n, g i * D (i.val + 1)) - ∑ i : Fin n, g i * D i.val by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hdiff i, mul_sub]]
    have hn_eq : n = (n - 1) + 1 := by omega
    have hsum1 : ∑ i : Fin n, g i * D (i.val + 1) =
        ∑ k : Fin (n - 1), g ⟨k.val, by omega⟩ * D (k.val + 1) := by
      rw [Fintype.sum_equiv (finCongr hn_eq) _ (fun i ↦ g ⟨i.val, by omega⟩ * D (i.val + 1))
        (fun i ↦ by simp), Fin.sum_univ_castSucc]
      have hlast : D ((Fin.last (n - 1)).val + 1) = 0 := by
        change D ((n - 1) + 1) = 0; rw [← hn_eq, hDn]
      rw [hlast, mul_zero, add_zero]; rfl
    have hsum2 : ∑ i : Fin n, g i * D i.val =
        ∑ k : Fin (n - 1), g ⟨k.val + 1, by omega⟩ * D (k.val + 1) := by
      rw [Fintype.sum_equiv (finCongr hn_eq) _ (fun i ↦ g ⟨i.val, by omega⟩ * D i.val)
        (fun i ↦ by simp), Fin.sum_univ_succ]
      simp [hD0]
    rw [hsum1, hsum2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Exact orthogonality of the isotonic regression residuals to every vector `φ` constant on the
level sets of `isotonicOrdered y`. -/
theorem sum_mul_sub_isotonicOrdered_eq_zero (y φ : Fin n → ℝ)
    (hφ : ∀ i j : Fin n, isotonicOrdered y i = isotonicOrdered y j → φ i = φ j) :
    ∑ i : Fin n, φ i * (y i - isotonicOrdered y i) = 0 := by
  rw [sum_mul_sub_isotonicOrdered_eq_abel]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rcases (monotone_isotonicOrdered y (show (⟨k.val, by omega⟩ : Fin n) ≤ ⟨k.val + 1, by omega⟩
      from by change k.val ≤ k.val + 1; omega)).eq_or_lt with heq | hlt
  · rw [hφ _ _ heq, sub_self, zero_mul]
  · rw [gcmCusum_eq_cusum_of_lt y (by omega) (by omega) (by simpa using hlt), sub_self, mul_zero]

/-- KKT optimality inequality: the inner product of any nondecreasing vector `g` with the isotonic
regression residuals `y - isotonicOrdered y` is nonpositive. -/
theorem sum_mul_sub_isotonicOrdered_le_zero (y : Fin n → ℝ) {g : Fin n → ℝ} (hg : Monotone g) :
    ∑ i : Fin n, g i * (y i - isotonicOrdered y i) ≤ 0 := by
  rw [sum_mul_sub_isotonicOrdered_eq_abel]
  refine Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hg (by change k.val ≤ k.val + 1; omega)))
    (sub_nonneg.mpr (gcmCusum_le_cusum y (by omega)))

private lemma sum_sub_mul_resid_nonneg (y : Fin n → ℝ) {g : Fin n → ℝ} (hg : Monotone g) :
    0 ≤ ∑ i : Fin n, (isotonicOrdered y i - g i) * (y i - isotonicOrdered y i) := by
  have heq := sum_mul_sub_isotonicOrdered_eq_zero y (isotonicOrdered y) (fun _ _ h ↦ h)
  have hle := sum_mul_sub_isotonicOrdered_le_zero y hg
  have hsplit : ∑ i : Fin n, (isotonicOrdered y i - g i) * (y i - isotonicOrdered y i) =
      (∑ i : Fin n, isotonicOrdered y i * (y i - isotonicOrdered y i)) -
        ∑ i : Fin n, g i * (y i - isotonicOrdered y i) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Pythagorean / least-squares optimality inequality for `isotonicOrdered y` over all
nondecreasing vectors `g : Fin n → ℝ`. -/
theorem sum_sq_sub_add_sum_sq_sub_le (y : Fin n → ℝ) {g : Fin n → ℝ} (hg : Monotone g) :
    ∑ i : Fin n, (y i - isotonicOrdered y i) ^ 2 +
      ∑ i : Fin n, (isotonicOrdered y i - g i) ^ 2 ≤ ∑ i : Fin n, (y i - g i) ^ 2 := by
  have hcross := sum_sub_mul_resid_nonneg y hg
  have hexpand : ∑ i : Fin n, (y i - g i) ^ 2 =
      ∑ i : Fin n, (y i - isotonicOrdered y i) ^ 2 +
        ∑ i : Fin n, (isotonicOrdered y i - g i) ^ 2 +
          2 * ∑ i : Fin n, (isotonicOrdered y i - g i) * (y i - isotonicOrdered y i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Uniqueness of the monotone least-squares minimizer: any minimizer of `∑ i, (y i - g i)^2`
over `Monotone g` equals `isotonicOrdered y`. -/
theorem isotonicOrdered_eq_of_isMinimizer (y : Fin n → ℝ) {g : Fin n → ℝ} (hg : Monotone g)
    (hmin : ∀ h : Fin n → ℝ, Monotone h →
      ∑ i : Fin n, (y i - g i) ^ 2 ≤ ∑ i : Fin n, (y i - h i) ^ 2) :
    isotonicOrdered y = g := by
  have h1 := sum_sq_sub_add_sum_sq_sub_le y hg
  have h2 := hmin (isotonicOrdered y) (monotone_isotonicOrdered y)
  have hsum_eq : ∑ i : Fin n, (isotonicOrdered y i - g i) ^ 2 = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)).mp hsum_eq
  funext i
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hzero i (Finset.mem_univ i)))

/-- Basic inequality for isotonic regression: for any nondecreasing vector `f`,
`∑ (v_i - f_i)^2 ≤ ∑ (y_i - f_i)(v_i - f_i)`. -/
theorem sum_sq_isotonicOrdered_sub_le (y : Fin n → ℝ) {f : Fin n → ℝ} (hf : Monotone f) :
    ∑ i : Fin n, (isotonicOrdered y i - f i) ^ 2 ≤
      ∑ i : Fin n, (y i - f i) * (isotonicOrdered y i - f i) := by
  have hcross := sum_sub_mul_resid_nonneg y hf
  have hdiff : ∑ i : Fin n, (y i - f i) * (isotonicOrdered y i - f i) -
      ∑ i : Fin n, (isotonicOrdered y i - f i) ^ 2 =
        ∑ i : Fin n, (isotonicOrdered y i - f i) * (y i - isotonicOrdered y i) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Non-expansiveness (`L²` contraction) of `isotonicOrdered`. -/
theorem sum_sq_isotonicOrdered_sub_isotonicOrdered_le (y₁ y₂ : Fin n → ℝ) :
    ∑ i : Fin n, (isotonicOrdered y₁ i - isotonicOrdered y₂ i) ^ 2 ≤
      ∑ i : Fin n, (y₁ i - y₂ i) ^ 2 := by
  have h1 := sum_sub_mul_resid_nonneg y₁ (monotone_isotonicOrdered y₂)
  have h2 := sum_sub_mul_resid_nonneg y₂ (monotone_isotonicOrdered y₁)
  have hid : ∑ i : Fin n, (isotonicOrdered y₁ i - isotonicOrdered y₂ i) * (y₁ i - y₂ i) -
      ∑ i : Fin n, (isotonicOrdered y₁ i - isotonicOrdered y₂ i) ^ 2 =
      ∑ i : Fin n, (isotonicOrdered y₁ i - isotonicOrdered y₂ i) * (y₁ i - isotonicOrdered y₁ i) +
        ∑ i : Fin n,
          (isotonicOrdered y₂ i - isotonicOrdered y₁ i) * (y₂ i - isotonicOrdered y₂ i) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hnonneg : 0 ≤ ∑ i : Fin n,
      ((y₁ i - y₂ i) - (isotonicOrdered y₁ i - isotonicOrdered y₂ i)) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hexp : ∑ i : Fin n, ((y₁ i - y₂ i) - (isotonicOrdered y₁ i - isotonicOrdered y₂ i)) ^ 2 =
      ∑ i : Fin n, (y₁ i - y₂ i) ^ 2 +
        ∑ i : Fin n, (isotonicOrdered y₁ i - isotonicOrdered y₂ i) ^ 2 -
          2 * ∑ i : Fin n, (isotonicOrdered y₁ i - isotonicOrdered y₂ i) * (y₁ i - y₂ i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

end OrderedData

/-! ### Right-Continuous Isotonic Step Function on `ℝ` -/

section StepFunction

variable {n : ℕ}

/-- Right-continuous isotonic regression step function on `ℝ` associated with sample pairs
`(x i, y i)` for `i : Fin n`. Takes the constant value `0` when `n = 0`, and for `0 < n` takes
the value of `isotonicOrdered (y ∘ Tuple.sort x)` at the largest sorted index `k` with
`x (Tuple.sort x k) ≤ t` (or at index `0` if `t < min_i x i`). -/
noncomputable def isotonicStepFun (x y : Fin n → ℝ) (t : ℝ) : ℝ :=
  if hn : 0 < n then
    if h : (Finset.univ.filter (fun k : Fin n ↦ x (Tuple.sort x k) ≤ t)).Nonempty then
      (Finset.univ.filter (fun k : Fin n ↦ x (Tuple.sort x k) ≤ t)).sup' h
        (isotonicOrdered (y ∘ Tuple.sort x))
    else
      isotonicOrdered (y ∘ Tuple.sort x) ⟨0, hn⟩
  else
    0

theorem isotonicStepFun_def (x y : Fin n → ℝ) (t : ℝ) :
    isotonicStepFun x y t =
      if hn : 0 < n then
        if h : (Finset.univ.filter (fun k : Fin n ↦ x (Tuple.sort x k) ≤ t)).Nonempty then
          (Finset.univ.filter (fun k : Fin n ↦ x (Tuple.sort x k) ≤ t)).sup' h
            (isotonicOrdered (y ∘ Tuple.sort x))
        else
          isotonicOrdered (y ∘ Tuple.sort x) ⟨0, hn⟩
      else
        0 := rfl

@[simp, grind =]
theorem isotonicStepFun_zero (x y : Fin 0 → ℝ) (t : ℝ) : isotonicStepFun x y t = 0 := by
  simp [isotonicStepFun]

/-- The isotonic step function `isotonicStepFun x y` is nondecreasing on `ℝ`. -/
theorem monotone_isotonicStepFun (x y : Fin n → ℝ) : Monotone (isotonicStepFun x y) := by
  intro t₁ t₂ ht
  unfold isotonicStepFun
  split_ifs with hn h1 h2 h2
  · refine Finset.sup'_le _ _ fun k hk ↦ Finset.le_sup' (isotonicOrdered (y ∘ Tuple.sort x)) (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact le_trans hk ht)
  · obtain ⟨k, hk⟩ := h1
    exact absurd ⟨k, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact le_trans hk ht⟩ h2
  · obtain ⟨k, hk⟩ := h2
    exact le_trans (monotone_isotonicOrdered (y ∘ Tuple.sort x) (Nat.zero_le k.val))
      (Finset.le_sup' (isotonicOrdered (y ∘ Tuple.sort x)) hk)
  · exact le_rfl
  · exact le_rfl

/-- When the covariates `x : Fin n → ℝ` are distinct, evaluating `isotonicStepFun x y` at `x i`
recovers the ordered isotonic regression value at the sorted position `(Tuple.sort x).symm i`. -/
theorem isotonicStepFun_apply_of_injective {x : Fin n → ℝ} (hx : Function.Injective x)
    (y : Fin n → ℝ) (i : Fin n) :
    isotonicStepFun x y (x i) = isotonicOrdered (y ∘ Tuple.sort x) ((Tuple.sort x).symm i) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  set σ := Tuple.sort x
  set k₀ := σ.symm i
  have hk₀_mem : k₀ ∈ Finset.univ.filter (fun k : Fin n ↦ x (σ k) ≤ x i) := by simp [k₀]
  have hne : (Finset.univ.filter (fun k : Fin n ↦ x (σ k) ≤ x i)).Nonempty := ⟨k₀, hk₀_mem⟩
  unfold isotonicStepFun
  rw [dite_eq_left hn, dite_eq_left hne]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun k hk ↦ ?_
    have hxk : x (σ k) ≤ x (σ k₀) := by simpa [k₀] using (Finset.mem_filter.mp hk).2
    have hstrict := (Tuple.monotone_sort x).strictMono_of_injective (hx.comp σ.injective)
    exact monotone_isotonicOrdered (y ∘ σ) (hstrict.le_iff_le.mp hxk)
  · exact Finset.le_sup' (isotonicOrdered (y ∘ σ)) hk₀_mem

private lemma telescoping_fin_sum (hn : 0 < n) (v : Fin n → ℝ) (m : Fin n) :
    v ⟨0, hn⟩ + ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ k.val < m.val),
      (v ⟨k.val + 1, by omega⟩ - v ⟨k.val, by omega⟩) = v m := by
  rcases m with ⟨mval, hm⟩
  induction mval with
  | zero => simp
  | succ r ih =>
    let k₀ : Fin (n - 1) := ⟨r, by omega⟩
    have hfilt : Finset.univ.filter (fun k : Fin (n - 1) ↦ k.val < r + 1) =
        insert k₀ (Finset.univ.filter (fun k : Fin (n - 1) ↦ k.val < r)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, k₀]
      omega
    rw [hfilt, Finset.sum_insert (by simp [k₀])]
    have := ih (by omega); dsimp [k₀] at this ⊢; linarith

/-- Exact telescoping indicator-sum representation of `isotonicStepFun x y t` for `0 < n`.
Holds for all `x y : Fin n → ℝ` without requiring injectivity of `x`. -/
theorem isotonicStepFun_eq_sum_indicator (hn : 0 < n) (x y : Fin n → ℝ) (t : ℝ) :
    isotonicStepFun x y t =
      isotonicOrdered (y ∘ Tuple.sort x) ⟨0, hn⟩ +
        ∑ k : Fin (n - 1),
          (isotonicOrdered (y ∘ Tuple.sort x) ⟨k.val + 1, by omega⟩ -
            isotonicOrdered (y ∘ Tuple.sort x) ⟨k.val, by omega⟩) *
            Set.indicator (Set.Ici (x (Tuple.sort x ⟨k.val + 1, by omega⟩)))
              (fun _ ↦ (1 : ℝ)) t := by
  set σ := Tuple.sort x
  set v := isotonicOrdered (y ∘ σ)
  set S := Finset.univ.filter (fun k : Fin n ↦ x (σ k) ≤ t)
  unfold isotonicStepFun
  rw [dite_eq_left hn]
  by_cases hS : S.Nonempty
  · rw [dite_eq_left hS]
    let m := S.max' hS
    have hm_mem : m ∈ S := Finset.max'_mem S hS
    have hxm : x (σ m) ≤ t := (Finset.mem_filter.mp hm_mem).2
    have hsup_eq : S.sup' hS v = v m :=
      le_antisymm (Finset.sup'_le _ _ fun k hk ↦
        monotone_isotonicOrdered (y ∘ σ) (Finset.le_max' S k hk)) (Finset.le_sup' v hm_mem)
    rw [hsup_eq, ← telescoping_fin_sum hn v m]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (n - 1) ↦ k.val < m.val)]
    have hpart1 : ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ k.val < m.val),
        (v ⟨k.val + 1, by omega⟩ - v ⟨k.val, by omega⟩) *
          Set.indicator (Set.Ici (x (σ ⟨k.val + 1, by omega⟩))) (fun _ ↦ (1 : ℝ)) t =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ k.val < m.val),
          (v ⟨k.val + 1, by omega⟩ - v ⟨k.val, by omega⟩) :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hk_lt : k.val < m.val := (Finset.mem_filter.mp hk).2
        have hle_m : (⟨k.val + 1, by omega⟩ : Fin n) ≤ m := by change k.val + 1 ≤ m.val; omega
        have ht_mem : t ∈ Set.Ici (x (σ ⟨k.val + 1, by omega⟩)) :=
          le_trans (Tuple.monotone_sort x hle_m) hxm
        simp [Set.indicator_of_mem ht_mem]
    have hpart2 : ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ ¬ k.val < m.val),
        (v ⟨k.val + 1, by omega⟩ - v ⟨k.val, by omega⟩) *
          Set.indicator (Set.Ici (x (σ ⟨k.val + 1, by omega⟩))) (fun _ ↦ (1 : ℝ)) t = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hk_ge : m.val ≤ k.val := Nat.not_lt.mp (Finset.mem_filter.mp hk).2
        have ht_notmem : t ∉ Set.Ici (x (σ ⟨k.val + 1, by omega⟩)) := fun hmem ↦ by
          have hle := Finset.le_max' S ⟨k.val + 1, by omega⟩ (by simpa [S] using hmem)
          change k.val + 1 ≤ m.val at hle; omega
        simp [Set.indicator_of_notMem ht_notmem]
    rw [hpart1, hpart2, add_zero]
  · rw [dite_eq_right hS]
    have hsum0 : ∑ k : Fin (n - 1),
        (v ⟨k.val + 1, by omega⟩ - v ⟨k.val, by omega⟩) *
          Set.indicator (Set.Ici (x (σ ⟨k.val + 1, by omega⟩))) (fun _ ↦ (1 : ℝ)) t = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        have ht_notmem : t ∉ Set.Ici (x (σ ⟨k.val + 1, by omega⟩)) := fun hmem ↦
          hS ⟨⟨k.val + 1, by omega⟩, by simpa [S] using hmem⟩
        simp [Set.indicator_of_notMem ht_notmem]
    rw [hsum0, add_zero]

/-- Uniform lower bound propagation for `isotonicStepFun` when `0 < n`. -/
theorem le_isotonicStepFun_of_le (hn : 0 < n) (x : Fin n → ℝ) {y : Fin n → ℝ} {a : ℝ}
    (h : ∀ j, a ≤ y j) (t : ℝ) : a ≤ isotonicStepFun x y t := by
  unfold isotonicStepFun; rw [dite_eq_left hn]
  split_ifs with hne
  · obtain ⟨k, hk⟩ := hne
    exact le_trans (le_isotonicOrdered_of_le (fun j ↦ h (Tuple.sort x j)) k)
      (Finset.le_sup' (isotonicOrdered (y ∘ Tuple.sort x)) hk)
  · exact le_isotonicOrdered_of_le (fun j ↦ h (Tuple.sort x j)) ⟨0, hn⟩

/-- Uniform upper bound propagation for `isotonicStepFun` when `0 < n`. -/
theorem isotonicStepFun_le_of_le (hn : 0 < n) (x : Fin n → ℝ) {y : Fin n → ℝ} {b : ℝ}
    (h : ∀ j, y j ≤ b) (t : ℝ) : isotonicStepFun x y t ≤ b := by
  unfold isotonicStepFun; rw [dite_eq_left hn]
  split_ifs with hne
  · exact Finset.sup'_le _ _ fun k _ ↦ isotonicOrdered_le_of_le (fun j ↦ h (Tuple.sort x j)) k
  · exact isotonicOrdered_le_of_le (fun j ↦ h (Tuple.sort x j)) ⟨0, hn⟩

/-- For `0 < n`, every value of `isotonicStepFun x y` lies in `[min y, max y]`. -/
theorem isotonicStepFun_mem_Icc (hn : 0 < n) (x y : Fin n → ℝ) (t : ℝ) :
    isotonicStepFun x y t ∈
      Set.Icc (Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ y)
        (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ y) :=
  ⟨le_isotonicStepFun_of_le hn x (fun j ↦ Finset.inf'_le y (Finset.mem_univ j)) t,
   isotonicStepFun_le_of_le hn x (fun j ↦ Finset.le_sup' y (Finset.mem_univ j)) t⟩

private lemma measurableSet_tupleSort_eq (σ : Equiv.Perm (Fin n)) :
    MeasurableSet {x : Fin n → ℝ | Tuple.sort x = σ} := by
  have heq : {x : Fin n → ℝ | Tuple.sort x = σ} =
      (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≤ j), {x : Fin n → ℝ | x (σ i) ≤ x (σ j)}) ∩
      (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≤ j), ⋂ (_ : σ j < σ i),
        {x : Fin n → ℝ | x (σ i) < x (σ j)}) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [eq_comm, Tuple.eq_sort_iff]
    refine ⟨fun ⟨hmono, hstab⟩ ↦ ⟨fun i j hij ↦ hmono hij, fun i j hij hji ↦
      (hmono hij).lt_of_ne fun hEq ↦ not_le_of_gt hji (hstab hij hEq)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun i j hij ↦ h1 i j hij, fun i j hij hEq ↦ by
        by_contra hnot; push Not at hnot; linarith [h2 i j hij hnot]⟩⟩
  rw [heq]
  exact (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (continuous_apply (σ i)).measurable
        (continuous_apply (σ j)).measurable).inter
    (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun _ ↦
        measurableSet_lt (continuous_apply (σ i)).measurable (continuous_apply (σ j)).measurable)

/-- Joint Borel measurability of `isotonicStepFun` in `((x, y), t)`. -/
theorem measurable_isotonicStepFun_uncurry :
    Measurable (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ ↦ isotonicStepFun p.1.1 p.1.2 p.2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [isotonicStepFun_zero]; exact measurable_const
  · let F : Equiv.Perm (Fin n) → ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ → ℝ := fun σ p ↦
      isotonicOrdered (p.1.2 ∘ σ) ⟨0, hn⟩ +
        ∑ k : Fin (n - 1),
          (isotonicOrdered (p.1.2 ∘ σ) ⟨k.val + 1, by omega⟩ -
            isotonicOrdered (p.1.2 ∘ σ) ⟨k.val, by omega⟩) *
            Set.indicator {q : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ |
              q.1.1 (σ ⟨k.val + 1, by omega⟩) ≤ q.2} (fun _ ↦ (1 : ℝ)) p
    have hfun : (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ ↦ isotonicStepFun p.1.1 p.1.2 p.2) =
        fun p ↦ ∑ σ : Equiv.Perm (Fin n),
          Set.indicator {q : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ | Tuple.sort q.1.1 = σ}
            (F σ) p := by
      funext p
      rw [Finset.sum_eq_single (Tuple.sort p.1.1)]
      · rw [Set.indicator_of_mem (by simp : Tuple.sort p.1.1 = Tuple.sort p.1.1)]
        simpa [F, Set.indicator, Set.mem_Ici] using
          isotonicStepFun_eq_sum_indicator hn p.1.1 p.1.2 p.2
      · intro σ _ hne; rw [Set.indicator_of_notMem]; simpa using hne.symm
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hfun]
    refine Finset.measurable_sum Finset.univ fun σ _ ↦ ?_
    have hS : MeasurableSet {q : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ | Tuple.sort q.1.1 = σ} :=
      (measurableSet_tupleSort_eq σ).preimage (measurable_fst.comp measurable_fst)
    have hcomp : ∀ j : Fin n,
        Measurable (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ ↦
          isotonicOrdered (p.1.2 ∘ σ) j) := fun j ↦
      ((continuous_apply j).comp
        (continuous_isotonicOrdered.comp
          ((continuous_pi fun k ↦ continuous_apply (σ k)).comp
            (continuous_snd.comp continuous_fst)))).measurable
    have hF : Measurable (F σ) :=
      (hcomp ⟨0, hn⟩).add (Finset.measurable_sum Finset.univ fun k _ ↦
        ((hcomp ⟨k.val + 1, by omega⟩).sub (hcomp ⟨k.val, by omega⟩)).mul
          (measurable_const.indicator
            (measurableSet_le
              ((continuous_apply (σ ⟨k.val + 1, by omega⟩)).comp
                (continuous_fst.comp continuous_fst)).measurable measurable_snd)))
    exact hF.indicator hS

/-- Borel measurability of `(x, y) ↦ isotonicStepFun x y t` for any fixed evaluation point `t`. -/
theorem measurable_isotonicStepFun_eval (t : ℝ) :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ isotonicStepFun p.1 p.2 t) :=
  measurable_isotonicStepFun_uncurry.comp (measurable_id.prodMk measurable_const)

/-- Exact empirical orthogonality for `isotonicStepFun` when covariates `x` are distinct:
for any `φ : ℝ → ℝ` constant on the sample level sets of `isotonicStepFun x y`,
`∑ i, φ (x i) * (y i - isotonicStepFun x y (x i)) = 0`. -/
theorem sum_mul_sub_isotonicStepFun_eq_zero {x : Fin n → ℝ} (hx : Function.Injective x)
    (y : Fin n → ℝ) (φ : ℝ → ℝ)
    (hφ : ∀ i j : Fin n,
      isotonicStepFun x y (x i) = isotonicStepFun x y (x j) → φ (x i) = φ (x j)) :
    ∑ i : Fin n, φ (x i) * (y i - isotonicStepFun x y (x i)) = 0 := by
  set σ := Tuple.sort x
  have hval : ∀ k : Fin n, isotonicStepFun x y (x (σ k)) = isotonicOrdered (y ∘ σ) k := fun k ↦ by
    rw [isotonicStepFun_apply_of_injective hx y (σ k)]; simp [σ]
  rw [← Equiv.sum_comp σ]
  simpa only [hval, Function.comp_apply] using
    sum_mul_sub_isotonicOrdered_eq_zero (y ∘ σ) (fun j ↦ φ (x (σ j)))
      fun k₁ k₂ hk ↦ hφ (σ k₁) (σ k₂) (by rw [hval k₁, hval k₂, hk])

/-- Empirical KKT inequality for `isotonicStepFun` when covariates `x` are distinct. -/
theorem sum_mul_sub_isotonicStepFun_le_zero {x : Fin n → ℝ} (hx : Function.Injective x)
    (y : Fin n → ℝ) {g : ℝ → ℝ} (hg : Monotone g) :
    ∑ i : Fin n, g (x i) * (y i - isotonicStepFun x y (x i)) ≤ 0 := by
  set σ := Tuple.sort x
  have hval : ∀ k : Fin n, isotonicStepFun x y (x (σ k)) = isotonicOrdered (y ∘ σ) k := fun k ↦ by
    rw [isotonicStepFun_apply_of_injective hx y (σ k)]; simp [σ]
  rw [← Equiv.sum_comp σ]
  simpa only [hval, Function.comp_apply] using
    sum_mul_sub_isotonicOrdered_le_zero (y ∘ σ) (hg.comp (Tuple.monotone_sort x))

/-- Pythagorean / least-squares optimality for `isotonicStepFun` when covariates `x` are
distinct. -/
theorem sum_sq_sub_add_sum_sq_sub_isotonicStepFun_le {x : Fin n → ℝ} (hx : Function.Injective x)
    (y : Fin n → ℝ) {g : ℝ → ℝ} (hg : Monotone g) :
    ∑ i : Fin n, (y i - isotonicStepFun x y (x i)) ^ 2 +
      ∑ i : Fin n, (isotonicStepFun x y (x i) - g (x i)) ^ 2 ≤
        ∑ i : Fin n, (y i - g (x i)) ^ 2 := by
  set σ := Tuple.sort x
  have hval : ∀ k : Fin n, isotonicStepFun x y (x (σ k)) = isotonicOrdered (y ∘ σ) k := fun k ↦ by
    rw [isotonicStepFun_apply_of_injective hx y (σ k)]; simp [σ]
  rw [← Equiv.sum_comp σ (fun i ↦ (y i - isotonicStepFun x y (x i)) ^ 2),
    ← Equiv.sum_comp σ (fun i ↦ (isotonicStepFun x y (x i) - g (x i)) ^ 2),
    ← Equiv.sum_comp σ (fun i ↦ (y i - g (x i)) ^ 2)]
  simpa only [hval, Function.comp_apply] using
    sum_sq_sub_add_sum_sq_sub_le (y ∘ σ) (hg.comp (Tuple.monotone_sort x))

end StepFunction

end Papers.arxiv_2303_17988
