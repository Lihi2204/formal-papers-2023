module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Chen, C. Deng, M. H. Duong, T. A. Han,
   "On the number of equilibria of the replicator-mutator dynamics for noisy social dilemmas",
   arXiv:2303.16558 (v1), https://arxiv.org/abs/2303.16558. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.SymmDiff
public import Papers.arxiv_2303_16558.Dynamics
public import Papers.arxiv_2303_16558.GaussianErf

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Equilibrium Probabilities for Pairwise Social Dilemmas with Random $S$

This module formalizes the analytical equilibrium-count probability formulas, derivative and
monotonicity properties, and benchmark dilemma evaluations when the sucker's payoff $S$ is
normally distributed ($S \sim \mathcal{N}(S_0, \eta^2)$ with $\eta > 0$) and $T = T_0$ is fixed.

## Main declarations

* `Papers.«arxiv-2303.16558».auxX`, `Papers.«arxiv-2303.16558».auxY`,
  `Papers.«arxiv-2303.16558».reducedDiscrim_eq_auxXY`: auxiliary coordinates $X(\hat{T}, S)$ and
  $Y(\hat{T}, S)$ and the reduced discriminant identity $\Delta = X^2 + 4 q Y + 4 q^2$.
* `Papers.«arxiv-2303.16558».threshS₁_of_T`, `Papers.«arxiv-2303.16558».threshS₂_of_T`,
  `Papers.«arxiv-2303.16558».threshS₁_of_T_def`, `Papers.«arxiv-2303.16558».threshS₂_of_T_def`,
  `Papers.«arxiv-2303.16558».reducedDiscrim_eq_mul_sub_threshS`: discriminant roots $S_1(T_0, q)$
  and $S_2(T_0, q)$ in $S$ and the quadratic factorization of $\Delta$ in $S$.
* `Papers.«arxiv-2303.16558».threshold_order_of_gt_threshold`,
  `Papers.«arxiv-2303.16558».threshold_order_of_lt_threshold`,
  `Papers.«arxiv-2303.16558».threshold_eq_of_eq_threshold`,
  `Papers.«arxiv-2303.16558».eq_three_set_of_gt_threshold`,
  `Papers.«arxiv-2303.16558».eq_three_set_of_lt_threshold`,
  `Papers.«arxiv-2303.16558».eq_three_set_eq_p3DomainS`: threshold orderings relative to
  $(1 - q)^2 / (1 - 2 q)$ and exact set characterizations for three equilibria.
* `Papers.«arxiv-2303.16558».probEqS`, `Papers.«arxiv-2303.16558».p2FormulaS`,
  `Papers.«arxiv-2303.16558».p3FormulaS`, `Papers.«arxiv-2303.16558».probEqS_two`,
  `Papers.«arxiv-2303.16558».probEqS_three_eq_p3FormulaS`,
  `Papers.«arxiv-2303.16558».probEqS_one_eq`: closed-form Gaussian error-function probabilities
  $p_1, p_2, p_3$.
* `Papers.«arxiv-2303.16558».hasDerivAt_p2FormulaS`,
  `Papers.«arxiv-2303.16558».hasDerivAt_probEqS_two`,
  `Papers.«arxiv-2303.16558».strictMonoOn_probEqS_two_of_pos`,
  `Papers.«arxiv-2303.16558».monotoneOn_probEqS_two_of_nonneg`,
  `Papers.«arxiv-2303.16558».probEqS_two_bounds_of_pos`: derivative with respect to $q$,
  monotonicity across all four social dilemmas, and endpoint bounds.
* `Papers.«arxiv-2303.16558».p2FormulaS_zero_q`, `Papers.«arxiv-2303.16558».p2FormulaS_half_q`,
  `Papers.«arxiv-2303.16558».probEqS_two_gt_half_of_sd`,
  `Papers.«arxiv-2303.16558».probEqS_two_gt_half_of_h`: endpoint evaluations, dominance of $p_2$
  in Snow-Drift and Harmony games, and specific parameter evaluations.

## Source correspondence

* Section 2.3 (Theorem 2, lines 172–188) and Section 4.1–4.3 (Eqs. (19)–(27), Lemma 2, and
  Example 2, lines 541–721) of Chen, Deng, Duong, and Han (`arXiv:2303.16558v1`): analysis of
  random $S \sim \mathcal{N}(S_0, \eta^2)$ with deterministic $T = T_0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_16558

open MeasureTheory Filter Set Real ProbabilityTheory
open scoped Topology NNReal

/-! ### Section 4.1: Auxiliary Coordinates and Discriminant Roots in $S$ -/

section AuxiliaryCoordinates

/-- Auxiliary coordinate $X(\hat{T}, S) = (1 - q)(T_0 - 1) + q S = q + a - c$. -/
def auxX (T₀ S q : ℝ) : ℝ := (1 - q) * (T₀ - 1) + q * S

/-- Unfolding lemma for `auxX`. -/
theorem auxX_def (T₀ S q : ℝ) : auxX T₀ S q = (1 - q) * (T₀ - 1) + q * S := by rfl

/-- Expression of `auxX` in terms of `coeffA` and `coeffC`: $X = q + a - c$. -/
theorem auxX_eq (T₀ S q : ℝ) : auxX T₀ S q = q + coeffA T₀ S - coeffC T₀ S q := by
  rw [auxX_def, coeffA_def, coeffC_def]; ring

/-- Negated `auxX` equals the linear coefficient $-q - a + c$ of the reduced quadratic. -/
theorem neg_auxX_eq (T₀ S q : ℝ) : -auxX T₀ S q = -q - coeffA T₀ S + coeffC T₀ S q := by
  rw [auxX_eq]; ring

/-- Auxiliary coordinate $Y(\hat{T}, S) = q(T_0 - 1) + (1 - q) S = c - q$. -/
def auxY (T₀ S q : ℝ) : ℝ := q * (T₀ - 1) + (1 - q) * S

/-- Unfolding lemma for `auxY`. -/
theorem auxY_def (T₀ S q : ℝ) : auxY T₀ S q = q * (T₀ - 1) + (1 - q) * S := by rfl

/-- Expression of `auxY` in terms of `coeffC`: $Y = c - q$. -/
theorem auxY_eq (T₀ S q : ℝ) : auxY T₀ S q = coeffC T₀ S q - q := by
  rw [auxY_def, coeffC_def]; ring

/-- Reduced discriminant in terms of the auxiliary coordinates:
$\Delta = X^2 + 4 q Y + 4 q^2$. -/
theorem reducedDiscrim_eq_auxXY (T₀ S q : ℝ) :
    reducedDiscrim T₀ S q = auxX T₀ S q ^ 2 + 4 * q * auxY T₀ S q + 4 * q ^ 2 := by
  rw [reducedDiscrim_def, auxX_def, auxY_def, coeffA_def, coeffC_def]; ring

/-- Completed-square form of $\Delta$ in $S$:
$\Delta = (q S + (1 - q)(T_0 + 1))^2 - 4(T_0 - 2 q T_0)$. -/
theorem reducedDiscrim_eq_sq_sub (T₀ S q : ℝ) :
    reducedDiscrim T₀ S q = (q * S + (1 - q) * (T₀ + 1)) ^ 2 - 4 * (T₀ - 2 * q * T₀) := by
  rw [reducedDiscrim_eq_quadratic_S]; ring

/-- Lower root $S_1(T_0, q) = ((q - 1)(T_0 + 1) - 2\sqrt{T_0 - 2 q T_0}) / q$ of $\Delta(S) = 0$. -/
def threshS₁_of_T (T₀ q : ℝ) : ℝ :=
  ((q - 1) * (T₀ + 1) - 2 * Real.sqrt (T₀ - 2 * q * T₀)) / q

/-- Unfolding lemma for `threshS₁_of_T`. -/
theorem threshS₁_of_T_def (T₀ q : ℝ) :
    threshS₁_of_T T₀ q = ((q - 1) * (T₀ + 1) - 2 * Real.sqrt (T₀ - 2 * q * T₀)) / q := by rfl

/-- Upper root $S_2(T_0, q) = ((q - 1)(T_0 + 1) + 2\sqrt{T_0 - 2 q T_0}) / q$ of $\Delta(S) = 0$. -/
def threshS₂_of_T (T₀ q : ℝ) : ℝ :=
  ((q - 1) * (T₀ + 1) + 2 * Real.sqrt (T₀ - 2 * q * T₀)) / q

/-- Unfolding lemma for `threshS₂_of_T`. -/
theorem threshS₂_of_T_def (T₀ q : ℝ) :
    threshS₂_of_T T₀ q = ((q - 1) * (T₀ + 1) + 2 * Real.sqrt (T₀ - 2 * q * T₀)) / q := by rfl

/-- Factorization of $\Delta(T_0, S, q)$ in terms of $S_1(T_0, q)$ and $S_2(T_0, q)$ for
$T_0 \ge 0$ and $0 < q < 1 / 2$. -/
theorem reducedDiscrim_eq_mul_sub_threshS {T₀ q : ℝ} (hT : 0 ≤ T₀) (hq0 : 0 < q)
    (hq1 : q < 1 / 2) (S : ℝ) :
    reducedDiscrim T₀ S q = q ^ 2 * (S - threshS₁_of_T T₀ q) * (S - threshS₂_of_T T₀ q) := by
  rw [reducedDiscrim_eq_sq_sub, threshS₁_of_T_def, threshS₂_of_T_def]
  have hsq : Real.sqrt (T₀ - 2 * q * T₀) ^ 2 = T₀ - 2 * q * T₀ := Real.sq_sqrt (by nlinarith)
  have hq_ne : q ≠ 0 := ne_of_gt hq0
  calc (q * S + (1 - q) * (T₀ + 1)) ^ 2 - 4 * (T₀ - 2 * q * T₀)
      = (q * S + (1 - q) * (T₀ + 1)) ^ 2 - (2 * Real.sqrt (T₀ - 2 * q * T₀)) ^ 2 := by
        rw [mul_pow, hsq]; ring
    _ = q ^ 2 * (S - ((q - 1) * (T₀ + 1) - 2 * Real.sqrt (T₀ - 2 * q * T₀)) / q) *
          (S - ((q - 1) * (T₀ + 1) + 2 * Real.sqrt (T₀ - 2 * q * T₀)) / q) := by
        field_simp; ring

/-- For $T_0 > 0$ and $0 < q < 1 / 2$, the discriminant roots satisfy
$S_1(T_0, q) < S_2(T_0, q)$. -/
theorem threshS₁_of_T_lt_threshS₂_of_T {T₀ q : ℝ} (hT : 0 < T₀) (hq0 : 0 < q)
    (hq1 : q < 1 / 2) : threshS₁_of_T T₀ q < threshS₂_of_T T₀ q := by
  rw [threshS₁_of_T_def, threshS₂_of_T_def]; refine div_lt_div_of_pos_right ?_ hq0
  linarith [Real.sqrt_pos.2 (show 0 < T₀ - 2 * q * T₀ by nlinarith)]

/-- For $T_0 \ge 0$ and $0 < q < 1 / 2$, $S_1(T_0, q) \le S_2(T_0, q)$. -/
theorem threshS₁_of_T_le_threshS₂_of_T {T₀ q : ℝ} (hT : 0 ≤ T₀) (hq0 : 0 < q)
    (hq1 : q < 1 / 2) : threshS₁_of_T T₀ q ≤ threshS₂_of_T T₀ q := by
  rcases eq_or_lt_of_le hT with rfl | hpos
  · simp [threshS₁_of_T_def, threshS₂_of_T_def]
  · exact le_of_lt (threshS₁_of_T_lt_threshS₂_of_T hpos hq0 hq1)

private theorem neg_q_mul_div_sub_threshS₂ {T₀ q : ℝ} (hT : 0 ≤ T₀) (hq0 : 0 < q)
    (hq1 : q < 1 / 2) :
    -q * T₀ / (1 - q) - threshS₂_of_T T₀ q =
      (Real.sqrt (T₀ - 2 * q * T₀) - (1 - q)) ^ 2 / (q * (1 - q)) := by
  rw [threshS₂_of_T_def]
  have hq_ne : q ≠ 0 := ne_of_gt hq0; have h1q_ne : 1 - q ≠ 0 := by linarith
  have hsq : Real.sqrt (T₀ - 2 * q * T₀) ^ 2 = T₀ - 2 * q * T₀ := Real.sq_sqrt (by nlinarith)
  rw [show (Real.sqrt (T₀ - 2 * q * T₀) - (1 - q)) ^ 2 =
      (T₀ - 2 * q * T₀) - 2 * (1 - q) * Real.sqrt (T₀ - 2 * q * T₀) + (1 - q) ^ 2 by
    linear_combination hsq]
  field_simp; ring

/-- For $T_0 \ge 0$ and $0 < q < 1 / 2$, $S_2(T_0, q) \le -q T_0 / (1 - q)$. -/
theorem threshS₂_of_T_le_neg_q_mul_div {T₀ q : ℝ} (hT : 0 ≤ T₀) (hq0 : 0 < q)
    (hq1 : q < 1 / 2) : threshS₂_of_T T₀ q ≤ -q * T₀ / (1 - q) := by
  have hnonneg : 0 ≤ -q * T₀ / (1 - q) - threshS₂_of_T T₀ q := by
    rw [neg_q_mul_div_sub_threshS₂ hT hq0 hq1]
    exact div_nonneg (sq_nonneg _) (mul_pos hq0 (by linarith)).le
  linarith

/-- For $T_0 \ge 0$ and $0 < q < 1 / 2$, equality $S_2(T_0, q) = -q T_0 / (1 - q)$ holds if and
only if $T_0 = (1 - q)^2 / (1 - 2 q)$. -/
theorem threshS₂_of_T_eq_neg_q_mul_div_iff {T₀ q : ℝ} (hT : 0 ≤ T₀) (hq0 : 0 < q)
    (hq1 : q < 1 / 2) :
    threshS₂_of_T T₀ q = -q * T₀ / (1 - q) ↔ T₀ = (1 - q) ^ 2 / (1 - 2 * q) := by
  have hden : 0 < q * (1 - q) := mul_pos hq0 (by linarith)
  have h12q : 0 < 1 - 2 * q := by linarith
  have hD : 0 ≤ T₀ - 2 * q * T₀ := by nlinarith
  rw [eq_comm, ← sub_eq_zero, neg_q_mul_div_sub_threshS₂ hT hq0 hq1, div_eq_zero_iff,
    or_iff_left (ne_of_gt hden), sq_eq_zero_iff, sub_eq_zero]
  refine ⟨fun hsqrt => ?_, fun hT_eq => ?_⟩
  · have hsq : T₀ - 2 * q * T₀ = (1 - q) ^ 2 := by rw [← Real.sq_sqrt hD, hsqrt]
    rw [eq_div_iff (ne_of_gt h12q)]; linear_combination hsq
  · have hsq : T₀ - 2 * q * T₀ = (1 - q) ^ 2 := by
      have hmul : T₀ * (1 - 2 * q) = (1 - q) ^ 2 := (eq_div_iff (ne_of_gt h12q)).1 hT_eq
      linear_combination hmul
    rw [hsq, Real.sqrt_sq (by linarith)]

/-- For $T_0 \ge 0$ and $0 < q < 1 / 2$ away from the boundary $T_0 = (1 - q)^2 / (1 - 2 q)$,
$S_2(T_0, q) < -q T_0 / (1 - q)$. -/
theorem threshS₂_of_T_lt_neg_q_mul_div {T₀ q : ℝ} (hT : 0 ≤ T₀) (hq0 : 0 < q)
    (hq1 : q < 1 / 2) (hTne : T₀ ≠ (1 - q) ^ 2 / (1 - 2 * q)) :
    threshS₂_of_T T₀ q < -q * T₀ / (1 - q) :=
  lt_of_le_of_ne (threshS₂_of_T_le_neg_q_mul_div hT hq0 hq1)
    fun heq => hTne ((threshS₂_of_T_eq_neg_q_mul_div_iff hT hq0 hq1).1 heq)

end AuxiliaryCoordinates

/-! ### Section 4.3: Threshold Orderings and Exact Three-Equilibria Sets -/

section ThresholdOrderingAndSets

/-- For $0 < q < 1 / 2$ and $T_0 > (1 - q)^2 / (1 - 2 q)$, the thresholds satisfy
$-q T_0 / (1 - q) > S_2 > (q - 1)(T_0 - 1) / q > S_1$. -/
theorem threshold_order_of_gt_threshold {T₀ q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hT : T₀ > (1 - q) ^ 2 / (1 - 2 * q)) :
    -q * T₀ / (1 - q) > threshS₂_of_T T₀ q ∧
      threshS₂_of_T T₀ q > (q - 1) * (T₀ - 1) / q ∧
      (q - 1) * (T₀ - 1) / q > threshS₁_of_T T₀ q := by
  have h1q : 0 < 1 - q := by linarith
  have h12q : 0 < 1 - 2 * q := by linarith
  have hT_pos : 0 < T₀ := lt_trans (div_pos (sq_pos_of_pos h1q) h12q) hT
  have hmul : (1 - q) ^ 2 < T₀ * (1 - 2 * q) := (div_lt_iff₀ h12q).1 hT
  have hsqrt_gt : 1 - q < Real.sqrt (T₀ - 2 * q * T₀) := by
    rw [← Real.sqrt_sq h1q.le]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  refine ⟨threshS₂_of_T_lt_neg_q_mul_div hT_pos.le hq0 hq1 (ne_of_gt hT), ?_, ?_⟩
  · rw [threshS₂_of_T_def]; refine div_lt_div_of_pos_right ?_ hq0; linarith
  · rw [threshS₁_of_T_def]; refine div_lt_div_of_pos_right ?_ hq0
    linarith [Real.sqrt_nonneg (T₀ - 2 * q * T₀)]

private theorem auxX_thresh_sub {T₀ q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    (q - 1) * (T₀ - 1) / q - (-q * T₀ / (1 - q)) =
      ((1 - q) ^ 2 - T₀ * (1 - 2 * q)) / (q * (1 - q)) := by
  have hq_ne : q ≠ 0 := ne_of_gt hq0; have h1q_ne : 1 - q ≠ 0 := by linarith
  field_simp; ring

/-- For $0 < q < 1 / 2$ and $0 < T_0 < (1 - q)^2 / (1 - 2 q)$, the thresholds satisfy
$(q - 1)(T_0 - 1) / q > -q T_0 / (1 - q) > S_2 > S_1$. -/
theorem threshold_order_of_lt_threshold {T₀ q : ℝ} (hT0 : 0 < T₀) (hq0 : 0 < q)
    (hq1 : q < 1 / 2) (hT : T₀ < (1 - q) ^ 2 / (1 - 2 * q)) :
    (q - 1) * (T₀ - 1) / q > -q * T₀ / (1 - q) ∧
      -q * T₀ / (1 - q) > threshS₂_of_T T₀ q ∧
      threshS₂_of_T T₀ q > threshS₁_of_T T₀ q := by
  have h1q : 0 < 1 - q := by linarith
  have h12q : 0 < 1 - 2 * q := by linarith
  have hmul : T₀ * (1 - 2 * q) < (1 - q) ^ 2 := (lt_div_iff₀ h12q).1 hT
  refine ⟨?_, threshS₂_of_T_lt_neg_q_mul_div hT0.le hq0 hq1 (ne_of_lt hT),
    threshS₁_of_T_lt_threshS₂_of_T hT0 hq0 hq1⟩
  have hpos : 0 < (q - 1) * (T₀ - 1) / q - (-q * T₀ / (1 - q)) := by
    rw [auxX_thresh_sub hq0 hq1]; exact div_pos (by linarith) (mul_pos hq0 h1q)
  linarith

/-- At the boundary $T_0 = (1 - q)^2 / (1 - 2 q)$ with $0 < q < 1 / 2$, the thresholds collapse
to $S_2(T_0, q) = (q - 1)(T_0 - 1) / q = -q T_0 / (1 - q)$. -/
theorem threshold_eq_of_eq_threshold {T₀ q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hT : T₀ = (1 - q) ^ 2 / (1 - 2 * q)) :
    threshS₂_of_T T₀ q = -q * T₀ / (1 - q) ∧
      (q - 1) * (T₀ - 1) / q = -q * T₀ / (1 - q) := by
  have h12q : 0 < 1 - 2 * q := by linarith
  have hT_pos : 0 < T₀ := by rw [hT]; exact div_pos (sq_pos_of_pos (by linarith)) h12q
  refine ⟨(threshS₂_of_T_eq_neg_q_mul_div_iff hT_pos.le hq0 hq1).2 hT, ?_⟩
  have hmul : T₀ * (1 - 2 * q) = (1 - q) ^ 2 := (eq_div_iff (ne_of_gt h12q)).1 hT
  rw [← sub_eq_zero, auxX_thresh_sub hq0 hq1, hmul, sub_self, zero_div]

private theorem coeffC_pos_iff_of_lt_one {T₀ S q : ℝ} (hq1 : q < 1) :
    0 < coeffC T₀ S q ↔ -q * T₀ / (1 - q) < S := by
  rw [coeffC_def, show S + q * (T₀ - S) = (1 - q) * S + q * T₀ by ring, div_lt_iff₀ (sub_pos.2 hq1)]
  constructor <;> intro h <;> linarith

private theorem coeffC_neg_iff_of_lt_one {T₀ S q : ℝ} (hq1 : q < 1) :
    coeffC T₀ S q < 0 ↔ S < -q * T₀ / (1 - q) := by
  rw [coeffC_def, show S + q * (T₀ - S) = (1 - q) * S + q * T₀ by ring, lt_div_iff₀ (sub_pos.2 hq1)]
  constructor <;> intro h <;> linarith

private theorem coeffC_eq_zero_iff_of_lt_one {T₀ S q : ℝ} (hq1 : q < 1) :
    coeffC T₀ S q = 0 ↔ S = -q * T₀ / (1 - q) := by
  rw [coeffC_def, show S + q * (T₀ - S) = (1 - q) * S + q * T₀ by ring,
    eq_div_iff (ne_of_gt (sub_pos.2 hq1))]
  constructor <;> intro h <;> linarith

private theorem neg_auxX_pos_iff_of_pos {T₀ S q : ℝ} (hq0 : 0 < q) :
    0 < -q - coeffA T₀ S + coeffC T₀ S q ↔ S < (q - 1) * (T₀ - 1) / q := by
  rw [← neg_auxX_eq, auxX_def, lt_div_iff₀ hq0]; constructor <;> intro h <;> linarith

private theorem reducedDiscrim_pos_iff_of_nonneg {T₀ S q : ℝ} (hT : 0 ≤ T₀) (hq0 : 0 < q)
    (hq1 : q < 1 / 2) :
    0 < reducedDiscrim T₀ S q ↔ S < threshS₁_of_T T₀ q ∨ threshS₂_of_T T₀ q < S := by
  rw [reducedDiscrim_eq_mul_sub_threshS hT hq0 hq1]
  have hle := threshS₁_of_T_le_threshS₂_of_T hT hq0 hq1
  rw [show q ^ 2 * (S - threshS₁_of_T T₀ q) * (S - threshS₂_of_T T₀ q) =
      q ^ 2 * ((S - threshS₁_of_T T₀ q) * (S - threshS₂_of_T T₀ q)) by ring,
    mul_pos_iff_of_pos_left (sq_pos_of_pos hq0), mul_pos_iff]
  exact ⟨fun h => h.elim (fun ⟨_, h2⟩ => Or.inr (sub_pos.1 h2)) fun ⟨h1,
    _⟩ => Or.inl (sub_neg.1 h1),
    fun h => h.elim (fun h1 => Or.inr ⟨sub_neg.2 h1, sub_neg.2 (lt_of_lt_of_le h1 hle)⟩)
      fun h2 => Or.inl ⟨sub_pos.2 (lt_of_le_of_lt hle h2), sub_pos.2 h2⟩⟩

/-- Pointwise characterization of having $3$ equilibria for $T_0 \ge 0$ and $0 < q < 1 / 2$. -/
theorem equilibriumCount_eq_three_iff_of_nonneg {T₀ S q : ℝ} (hT : 0 ≤ T₀) (hq0 : 0 < q)
    (hq1 : q < 1 / 2) :
    equilibriumCount (socialDilemmaMatrix T₀ S) (twoStrategyMutation q) = 3 ↔
      (S < threshS₁_of_T T₀ q ∨ threshS₂_of_T T₀ q < S) ∧
        S < -q * T₀ / (1 - q) ∧ S < (q - 1) * (T₀ - 1) / q := by
  rw [equilibriumCount_eq_three_iff hq0, gt_iff_lt, reducedDiscrim_pos_iff_of_nonneg hT hq0 hq1,
    coeffC_neg_iff_of_lt_one (by linarith), gt_iff_lt, neg_auxX_pos_iff_of_pos hq0]

/-- When $0 < q < 1 / 2$ and $T_0 > (1 - q)^2 / (1 - 2 q)$, the set of $S$ yielding $3$
equilibria is the open half-line $(-\infty, S_1(T_0, q))$. -/
theorem eq_three_set_of_gt_threshold {T₀ q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hT : T₀ > (1 - q) ^ 2 / (1 - 2 * q)) :
    {S : ℝ | equilibriumCount (socialDilemmaMatrix T₀ S) (twoStrategyMutation q) = 3} =
      Set.Iio (threshS₁_of_T T₀ q) := by
  have hT_pos : 0 < T₀ := lt_trans (div_pos (sq_pos_of_pos (by linarith)) (by linarith)) hT
  obtain ⟨_, _, _⟩ := threshold_order_of_gt_threshold hq0 hq1 hT
  ext S
  simp only [Set.mem_ofPred_eq, Set.mem_Iio,
    equilibriumCount_eq_three_iff_of_nonneg hT_pos.le hq0 hq1]
  exact ⟨fun ⟨h, _, _⟩ => h.elim id fun _ => by linarith, fun h => ⟨Or.inl h, by linarith,
    by linarith⟩⟩

/-- When $0 \le T_0 \le (1 - q)^2 / (1 - 2 q)$ and $0 < q < 1 / 2$, the set of $S$ yielding $3$
equilibria is $(-\infty, S_1(T_0, q)) \cup (S_2(T_0, q), -q T_0 / (1 - q))$. -/
theorem eq_three_set_of_le_threshold {T₀ q : ℝ} (hT0 : 0 ≤ T₀) (hq0 : 0 < q)
    (hq1 : q < 1 / 2) (hT : T₀ ≤ (1 - q) ^ 2 / (1 - 2 * q)) :
    {S : ℝ | equilibriumCount (socialDilemmaMatrix T₀ S) (twoStrategyMutation q) = 3} =
      Set.Iio (threshS₁_of_T T₀ q) ∪ Set.Ioo (threshS₂_of_T T₀ q) (-q * T₀ / (1 - q)) := by
  have h12q : 0 < 1 - 2 * q := by linarith
  have hmul : T₀ * (1 - 2 * q) ≤ (1 - q) ^ 2 := (le_div_iff₀ h12q).1 hT
  have hYX : -q * T₀ / (1 - q) ≤ (q - 1) * (T₀ - 1) / q := by
    have : 0 ≤ (q - 1) * (T₀ - 1) / q - (-q * T₀ / (1 - q)) := by
      rw [auxX_thresh_sub hq0 hq1]; exact div_nonneg (by linarith) (mul_pos hq0 (by linarith)).le
    linarith
  have hS12 := threshS₁_of_T_le_threshS₂_of_T hT0 hq0 hq1
  have hS2Y := threshS₂_of_T_le_neg_q_mul_div hT0 hq0 hq1
  ext S; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioo,
    equilibriumCount_eq_three_iff_of_nonneg hT0 hq0 hq1]
  exact ⟨fun ⟨h, hY, _⟩ => h.elim Or.inl fun h2 => Or.inr ⟨h2, hY⟩,
    fun h => h.elim (fun h1 => ⟨Or.inl h1, by linarith, by linarith⟩)
      fun ⟨h2, hY⟩ => ⟨Or.inr h2, hY, by linarith⟩⟩

/-- When $0 < q < 1 / 2$ and $0 < T_0 < (1 - q)^2 / (1 - 2 q)$, the set of $S$ yielding $3$
equilibria is $(-\infty, S_1(T_0, q)) \cup (S_2(T_0, q), -q T_0 / (1 - q))$. -/
theorem eq_three_set_of_lt_threshold {T₀ q : ℝ} (hT0 : 0 < T₀) (hq0 : 0 < q)
    (hq1 : q < 1 / 2) (hT : T₀ < (1 - q) ^ 2 / (1 - 2 * q)) :
    {S : ℝ | equilibriumCount (socialDilemmaMatrix T₀ S) (twoStrategyMutation q) = 3} =
      Set.Iio (threshS₁_of_T T₀ q) ∪ Set.Ioo (threshS₂_of_T T₀ q) (-q * T₀ / (1 - q)) :=
  eq_three_set_of_le_threshold hT0.le hq0 hq1 hT.le

/-- Piecewise domain in $S$ corresponding to the closed-form formula for $p_3$. -/
def p3DomainS (T₀ q : ℝ) : Set ℝ :=
  if T₀ > (1 - q) ^ 2 / (1 - 2 * q) then Set.Iio (threshS₁_of_T T₀ q)
  else Set.Iio (threshS₁_of_T T₀ q) ∪ Set.Ioo (threshS₂_of_T T₀ q) (-q * T₀ / (1 - q))

/-- Unfolding lemma for `p3DomainS`. -/
theorem p3DomainS_def (T₀ q : ℝ) :
    p3DomainS T₀ q =
      if T₀ > (1 - q) ^ 2 / (1 - 2 * q) then Set.Iio (threshS₁_of_T T₀ q)
      else Set.Iio (threshS₁_of_T T₀ q) ∪ Set.Ioo (threshS₂_of_T T₀ q) (-q * T₀ / (1 - q)) := by rfl

/-- For all $T_0 \ge 0$ and $0 < q < 1 / 2$, the three-equilibria set equals `p3DomainS T₀ q`. -/
theorem eq_three_set_eq_p3DomainS {T₀ q : ℝ} (hT : 0 ≤ T₀) (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    {S : ℝ | equilibriumCount (socialDilemmaMatrix T₀ S) (twoStrategyMutation q) = 3} =
      p3DomainS T₀ q := by
  rw [p3DomainS_def]; split_ifs with hgt
  · exact eq_three_set_of_gt_threshold hq0 hq1 hgt
  · exact eq_three_set_of_le_threshold hT hq0 hq1 (not_lt.1 hgt)

/-- For all $T_0 \ge 0$ and $0 < q < 1 / 2$, the symmetric difference between the
three-equilibria set and `p3DomainS T₀ q` is finite. -/
theorem symmDiff_eq_three_set_p3DomainS_finite {T₀ q : ℝ} (hT : 0 ≤ T₀) (hq0 : 0 < q)
    (hq1 : q < 1 / 2) :
    (symmDiff
      {S : ℝ | equilibriumCount (socialDilemmaMatrix T₀ S) (twoStrategyMutation q) = 3}
      (p3DomainS T₀ q)).Finite := by
  rw [eq_three_set_eq_p3DomainS hT hq0 hq1, symmDiff_self]; exact Set.finite_empty

/-- For all $T_0 \in \mathbb{R}$ and $0 < q < 1 / 2$, the symmetric difference between the
two-equilibria set and $(-q T_0 / (1 - q), \infty)$ is finite. -/
theorem symmDiff_eq_two_set_Ioi_finite (T₀ : ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    (symmDiff
      {S : ℝ | equilibriumCount (socialDilemmaMatrix T₀ S) (twoStrategyMutation q) = 2}
      (Set.Ioi (-q * T₀ / (1 - q)))).Finite := by
  have hq_lt1 : q < 1 := by linarith
  have hsub :
      symmDiff {S : ℝ | equilibriumCount (socialDilemmaMatrix T₀ S) (twoStrategyMutation q) = 2}
        (Set.Ioi (-q * T₀ / (1 - q))) ⊆
        {-q * T₀ / (1 - q), threshS₁_of_T T₀ q, threshS₂_of_T T₀ q} := by
    intro S hS; rw [Set.mem_symmDiff] at hS; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases hgt : -q * T₀ / (1 - q) < S
    · exfalso
      have h2 := (equilibriumCount_eq_two_iff (T := T₀) (S := S) hq0).2
        (Or.inl ((coeffC_pos_iff_of_lt_one hq_lt1).2 hgt))
      exact hS.elim (fun h => h.2 hgt) fun h => h.2 h2
    · rcases hS with ⟨h2, _⟩ | ⟨hgt', _⟩
      · rcases (equilibriumCount_eq_two_iff hq0).1 h2 with hCpos | ⟨hCeq, _⟩ | ⟨hΔ, _, _⟩
        · exact absurd ((coeffC_pos_iff_of_lt_one hq_lt1).1 hCpos) hgt
        · exact Or.inl ((coeffC_eq_zero_iff_of_lt_one hq_lt1).1 hCeq)
        · by_cases hT0 : 0 ≤ T₀
          · rw [reducedDiscrim_eq_mul_sub_threshS hT0 hq0 hq1, mul_eq_zero, mul_eq_zero,
              pow_eq_zero_iff (by norm_num), sub_eq_zero, sub_eq_zero] at hΔ
            rcases hΔ with (hq_eq | hS1) | hS2
            · exact absurd hq_eq (ne_of_gt hq0)
            · exact Or.inr (Or.inl hS1)
            · exact Or.inr (Or.inr hS2)
          · push Not at hT0; exfalso
            have hΔ_pos : 0 < reducedDiscrim T₀ S q := by
              rw [reducedDiscrim_eq_sq_sub]
              nlinarith [sq_nonneg (q * S + (1 - q) * (T₀ +
                1)), show T₀ - 2 * q * T₀ < 0 by nlinarith]
            linarith
      · exact absurd hgt' hgt
  exact ((Set.finite_singleton _).insert _ |>.insert _).subset hsub

end ThresholdOrderingAndSets

/-! ### Section 4.1–4.3 and Theorem 2: Equilibrium Probability Formulas -/

section ProbabilityFormulas

/-- Probability $p_k = \mathbb{P}(N_{\mathrm{eq}} = k)$ that the replicator-mutator dynamics for
`socialDilemmaMatrix T₀ S` with mutation rate $q$ has $k$ equilibria when $S$ is random. -/
def probEqS {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (S : Ω → ℝ)
    (T₀ q : ℝ) (k : ℕ) : ℝ :=
  P.real {ω | equilibriumCount (socialDilemmaMatrix T₀ (S ω)) (twoStrategyMutation q) = k}

/-- Unfolding lemma for `probEqS`. -/
theorem probEqS_def {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (S : Ω → ℝ)
    (T₀ q : ℝ) (k : ℕ) :
    probEqS P S T₀ q k =
      P.real
        {ω | equilibriumCount (socialDilemmaMatrix T₀ (S ω)) (twoStrategyMutation q) = k} := by
  rfl

/-- Closed-form formula for the probability $p_2$ of having $2$ equilibria when
$S \sim \mathcal{N}(S_0, \eta^2)$. -/
def p2FormulaS (T₀ S₀ η q : ℝ) : ℝ :=
  1 / 2 - 1 / 2 * TauCeti.Real.erf (((-q * T₀ / (1 - q)) - S₀) / (Real.sqrt 2 * η))

/-- Unfolding lemma for `p2FormulaS`. -/
theorem p2FormulaS_def (T₀ S₀ η q : ℝ) :
    p2FormulaS T₀ S₀ η q =
      1 / 2 - 1 / 2 * TauCeti.Real.erf (((-q * T₀ / (1 - q)) - S₀) / (Real.sqrt 2 * η)) := by
  rfl

/-- Relation between `p2FormulaS` and `halfSubHalfErf`. -/
theorem p2FormulaS_eq_halfSubHalfErf (T₀ S₀ η q : ℝ) :
    p2FormulaS T₀ S₀ η q =
      halfSubHalfErf (((-q * T₀ / (1 - q)) - S₀) / (Real.sqrt 2 * η)) := by
  rw [p2FormulaS_def, halfSubHalfErf_def]

/-- Closed-form piecewise formula for the probability $p_3$ of having $3$ equilibria when
$S \sim \mathcal{N}(S_0, \eta^2)$, guarded at the boundaries $q \le 0$ and $q \ge 1 / 2$. -/
def p3FormulaS (T₀ S₀ η q : ℝ) : ℝ :=
  if q ≤ 0 then
    if T₀ < 1 then
      1 / 2 + 1 / 2 * TauCeti.Real.erf (-S₀ / (Real.sqrt 2 * η))
    else if 1 < T₀ then
      1 / 2 - 1 / 2 * TauCeti.Real.erf (-S₀ / (Real.sqrt 2 * η))
    else 0
  else if 1 / 2 ≤ q then
    1 / 2 + 1 / 2 * TauCeti.Real.erf ((-T₀ - S₀) / (Real.sqrt 2 * η))
  else if T₀ > (1 - q) ^ 2 / (1 - 2 * q) then
    1 / 2 + 1 / 2 * TauCeti.Real.erf ((threshS₁_of_T T₀ q - S₀) / (Real.sqrt 2 * η))
  else
    1 / 2 + 1 / 2 * TauCeti.Real.erf ((threshS₁_of_T T₀ q - S₀) / (Real.sqrt 2 * η)) +
      1 / 2 * TauCeti.Real.erf (((-q * T₀ / (1 - q)) - S₀) / (Real.sqrt 2 * η)) -
      1 / 2 * TauCeti.Real.erf ((threshS₂_of_T T₀ q - S₀) / (Real.sqrt 2 * η))

/-- Unfolding lemma for `p3FormulaS`. -/
theorem p3FormulaS_def (T₀ S₀ η q : ℝ) :
    p3FormulaS T₀ S₀ η q =
      if q ≤ 0 then
        if T₀ < 1 then
          1 / 2 + 1 / 2 * TauCeti.Real.erf (-S₀ / (Real.sqrt 2 * η))
        else if 1 < T₀ then
          1 / 2 - 1 / 2 * TauCeti.Real.erf (-S₀ / (Real.sqrt 2 * η))
        else 0
      else if 1 / 2 ≤ q then
        1 / 2 + 1 / 2 * TauCeti.Real.erf ((-T₀ - S₀) / (Real.sqrt 2 * η))
      else if T₀ > (1 - q) ^ 2 / (1 - 2 * q) then
        1 / 2 + 1 / 2 * TauCeti.Real.erf ((threshS₁_of_T T₀ q - S₀) / (Real.sqrt 2 * η))
      else
        1 / 2 + 1 / 2 * TauCeti.Real.erf ((threshS₁_of_T T₀ q - S₀) / (Real.sqrt 2 * η)) +
          1 / 2 * TauCeti.Real.erf (((-q * T₀ / (1 - q)) - S₀) / (Real.sqrt 2 * η)) -
          1 / 2 * TauCeti.Real.erf ((threshS₂_of_T T₀ q - S₀) / (Real.sqrt 2 * η)) := by
  rfl

private theorem continuous_reducedDiscrim_S (T₀ q : ℝ) :
    Continuous fun S : ℝ => reducedDiscrim T₀ S q := by
  rw [show (fun S : ℝ => reducedDiscrim T₀ S q) =
      fun S : ℝ => q ^ 2 * S ^ 2 + 2 * q * (1 - q) * (T₀ + 1) * S +
        (4 * q ^ 2 * T₀ + (1 - q) ^ 2 * (T₀ - 1) ^ 2) from
    funext fun S => reducedDiscrim_eq_quadratic_S T₀ S q]
  fun_prop

private theorem continuous_coeffC_S (T₀ q : ℝ) :
    Continuous fun S : ℝ => coeffC T₀ S q := by
  rw [show (fun S : ℝ => coeffC T₀ S q) = fun S : ℝ => S + q * (T₀ - S) from
    funext fun S => coeffC_def T₀ S q]
  fun_prop

private theorem continuous_neg_auxX_S (T₀ q : ℝ) :
    Continuous fun S : ℝ => -q - coeffA T₀ S + coeffC T₀ S q := by
  rw [show (fun S : ℝ => -q - coeffA T₀ S + coeffC T₀ S q) =
      fun S : ℝ => -q - (T₀ + S - 1) + (S + q * (T₀ - S)) from
    funext fun S => by rw [coeffA_def, coeffC_def]]
  fun_prop

private theorem measurableSet_eq_three_set (T₀ q : ℝ) (hq0 : 0 < q) :
    MeasurableSet
      {S : ℝ | equilibriumCount (socialDilemmaMatrix T₀ S) (twoStrategyMutation q) = 3} := by
  rw [show {S : ℝ | equilibriumCount (socialDilemmaMatrix T₀ S) (twoStrategyMutation q) = 3} =
      {S : ℝ | 0 < reducedDiscrim T₀ S q} ∩
        ({S : ℝ | coeffC T₀ S q < 0} ∩
          {S : ℝ | 0 < -q - coeffA T₀ S + coeffC T₀ S q}) by
    ext S; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, equilibriumCount_eq_three_iff hq0]]
  exact (measurableSet_lt measurable_const (continuous_reducedDiscrim_S T₀ q).measurable).inter
    ((measurableSet_lt (continuous_coeffC_S T₀ q).measurable measurable_const).inter
      (measurableSet_lt measurable_const (continuous_neg_auxX_S T₀ q).measurable))

private theorem measurableSet_eq_two_set (T₀ q : ℝ) (hq0 : 0 < q) :
    MeasurableSet
      {S : ℝ | equilibriumCount (socialDilemmaMatrix T₀ S) (twoStrategyMutation q) = 2} := by
  rw [show {S : ℝ | equilibriumCount (socialDilemmaMatrix T₀ S) (twoStrategyMutation q) = 2} =
      {S : ℝ | 0 < coeffC T₀ S q} ∪ (({S : ℝ | coeffC T₀ S q = 0} ∩
          {S : ℝ | 0 < -q - coeffA T₀ S + coeffC T₀ S q}) ∪
        ({S : ℝ | reducedDiscrim T₀ S q = 0} ∩ ({S : ℝ | coeffC T₀ S q < 0} ∩
          {S : ℝ | 0 < -q - coeffA T₀ S + coeffC T₀ S q}))) by
    ext S; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff,
      equilibriumCount_eq_two_iff hq0]]
  have hC := (continuous_coeffC_S T₀ q).measurable; have hB :=
    (continuous_neg_auxX_S T₀ q).measurable
  exact (measurableSet_lt measurable_const hC).union
    (((measurableSet_eq_fun hC measurable_const).inter (measurableSet_lt measurable_const hB)).union
      ((measurableSet_eq_fun (continuous_reducedDiscrim_S T₀ q).measurable measurable_const).inter
        ((measurableSet_lt hC measurable_const).inter (measurableSet_lt measurable_const hB))))

/-- For all $T_0 \in \mathbb{R}$, $\eta > 0$, $0 < q < 1 / 2$, and
$S \sim \mathcal{N}(S_0, \eta^2)$, the probability of having $2$ equilibria equals
`p2FormulaS T₀ S₀ η q`. -/
theorem probEqS_two {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {S : Ω → ℝ} {T₀ S₀ η q : ℝ} (hη : 0 < η) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hS : ProbabilityTheory.HasLaw S
      (ProbabilityTheory.gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P) :
    probEqS P S T₀ q 2 = p2FormulaS T₀ S₀ η q := by
  rw [probEqS_def, p2FormulaS_def]
  change P.real {ω | S ω ∈ {s : ℝ | equilibriumCount (socialDilemmaMatrix T₀ s)
    (twoStrategyMutation q) = 2}} = _
  rw [probReal_congr_set_of_hasLaw_gaussianReal hη hS (measurableSet_eq_two_set T₀ q hq0)
    measurableSet_Ioi (symmDiff_eq_two_set_Ioi_finite T₀ hq0 hq1)]
  change P.real {ω | -q * T₀ / (1 - q) < S ω} = _
  rw [probReal_gt_of_hasLaw_gaussianReal hη hS (-q * T₀ / (1 - q)), mul_comm η (Real.sqrt 2)]

/-- When $T_0 > (1 - q)^2 / (1 - 2 q)$, the probability of having $3$ equilibria is
$\frac{1}{2} + \frac{1}{2}\mathrm{erf}\!\left(\frac{S_1 - S_0}{\sqrt{2}\eta}\right)$. -/
theorem probEqS_three_of_gt_threshold {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {S : Ω → ℝ} {T₀ S₀ η q : ℝ} (hη : 0 < η) (hq0 : 0 < q)
    (hq1 : q < 1 / 2)
    (hS : ProbabilityTheory.HasLaw S
      (ProbabilityTheory.gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P)
    (hT : T₀ > (1 - q) ^ 2 / (1 - 2 * q)) :
    probEqS P S T₀ q 3 =
      1 / 2 + 1 / 2 * TauCeti.Real.erf ((threshS₁_of_T T₀ q - S₀) / (Real.sqrt 2 * η)) := by
  rw [probEqS_def, show {ω | equilibriumCount (socialDilemmaMatrix T₀ (S ω))
      (twoStrategyMutation q) = 3} = {ω | S ω < threshS₁_of_T T₀ q} from by
    ext ω; exact Set.ext_iff.1 (eq_three_set_of_gt_threshold hq0 hq1 hT) (S ω)]
  rw [probReal_lt_of_hasLaw_gaussianReal hη hS (threshS₁_of_T T₀ q), mul_comm η (Real.sqrt 2)]

private theorem probEqS_three_of_le_threshold {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {S : Ω → ℝ} {T₀ S₀ η q : ℝ} (hη : 0 < η) (hT0 : 0 ≤ T₀)
    (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hS : ProbabilityTheory.HasLaw S
      (ProbabilityTheory.gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P)
    (hT : T₀ ≤ (1 - q) ^ 2 / (1 - 2 * q)) :
    probEqS P S T₀ q 3 =
      1 / 2 + 1 / 2 * TauCeti.Real.erf ((threshS₁_of_T T₀ q - S₀) / (Real.sqrt 2 * η)) +
        1 / 2 * TauCeti.Real.erf (((-q * T₀ / (1 - q)) - S₀) / (Real.sqrt 2 * η)) -
        1 / 2 * TauCeti.Real.erf ((threshS₂_of_T T₀ q - S₀) / (Real.sqrt 2 * η)) := by
  rw [probEqS_def]
  have hS12 := threshS₁_of_T_le_threshS₂_of_T hT0 hq0 hq1
  have hdisj : Disjoint (Set.Iio (threshS₁_of_T T₀ q))
      (Set.Ioo (threshS₂_of_T T₀ q) (-q * T₀ / (1 - q))) :=
    Set.disjoint_left.2 fun _ h1 h2 => not_lt.2 hS12 (h2.1.trans h1)
  rw [show {ω | equilibriumCount (socialDilemmaMatrix T₀ (S ω)) (twoStrategyMutation q) = 3} =
      {ω | S ω ∈ Set.Iio (threshS₁_of_T T₀ q) ∪
        Set.Ioo (threshS₂_of_T T₀ q) (-q * T₀ / (1 - q))} from by
    ext ω; exact Set.ext_iff.1 (eq_three_set_of_le_threshold hT0 hq0 hq1 hT) (S ω),
    probReal_union_disjoint_of_hasLaw_gaussianReal hS measurableSet_Iio measurableSet_Ioo hdisj]
  change P.real {ω | S ω < threshS₁_of_T T₀ q} +
    P.real {ω | threshS₂_of_T T₀ q < S ω ∧ S ω < -q * T₀ / (1 - q)} = _
  rw [probReal_lt_of_hasLaw_gaussianReal hη hS (threshS₁_of_T T₀ q),
    probReal_mem_Ioo_of_hasLaw_gaussianReal hη hS (threshS₂_of_T_le_neg_q_mul_div hT0 hq0 hq1),
    mul_comm η (Real.sqrt 2)]; ring

/-- When $0 < T_0 < (1 - q)^2 / (1 - 2 q)$, the probability of having $3$ equilibria is given by
the second branch of `p3FormulaS`. -/
theorem probEqS_three_of_lt_threshold {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {S : Ω → ℝ} {T₀ S₀ η q : ℝ} (hη : 0 < η) (hT0 : 0 < T₀)
    (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hS : ProbabilityTheory.HasLaw S
      (ProbabilityTheory.gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P)
    (hT : T₀ < (1 - q) ^ 2 / (1 - 2 * q)) :
    probEqS P S T₀ q 3 =
      1 / 2 + 1 / 2 * TauCeti.Real.erf ((threshS₁_of_T T₀ q - S₀) / (Real.sqrt 2 * η)) +
        1 / 2 * TauCeti.Real.erf (((-q * T₀ / (1 - q)) - S₀) / (Real.sqrt 2 * η)) -
        1 / 2 * TauCeti.Real.erf ((threshS₂_of_T T₀ q - S₀) / (Real.sqrt 2 * η)) :=
  probEqS_three_of_le_threshold hη hT0.le hq0 hq1 hS hT.le

/-- For all $T_0 \ge 0$, $\eta > 0$, $0 < q < 1 / 2$, and $S \sim \mathcal{N}(S_0, \eta^2)$,
the probability of having $3$ equilibria equals `p3FormulaS T₀ S₀ η q`. -/
theorem probEqS_three_eq_p3FormulaS {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {S : Ω → ℝ} {T₀ S₀ η q : ℝ} (hη : 0 < η) (hT : 0 ≤ T₀)
    (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hS : ProbabilityTheory.HasLaw S
      (ProbabilityTheory.gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P) :
    probEqS P S T₀ q 3 = p3FormulaS T₀ S₀ η q := by
  rw [p3FormulaS_def, ite_eq_right_iff.mpr fun h => absurd h (not_le.2 hq0),
    ite_eq_right_iff.mpr fun h => absurd h (not_le.2 hq1)]
  split_ifs with hgt
  · exact probEqS_three_of_gt_threshold hη hq0 hq1 hS hgt
  · exact probEqS_three_of_le_threshold hη hT hq0 hq1 hS (not_lt.1 hgt)

/-- Complement identity $p_1 = 1 - p_2 - p_3$ for all $q > 0$. -/
theorem probEqS_one_eq {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {S : Ω → ℝ} {T₀ S₀ η q : ℝ} (hq0 : 0 < q)
    (hS : ProbabilityTheory.HasLaw S
      (ProbabilityTheory.gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P) :
    probEqS P S T₀ q 1 = 1 - probEqS P S T₀ q 2 - probEqS P S T₀ q 3 := by
  let E₂ : Set ℝ :=
    {s : ℝ | equilibriumCount (socialDilemmaMatrix T₀ s) (twoStrategyMutation q) = 2}
  let E₃ : Set ℝ :=
    {s : ℝ | equilibriumCount (socialDilemmaMatrix T₀ s) (twoStrategyMutation q) = 3}
  have hE₂ := measurableSet_eq_two_set T₀ q hq0; have hE₃ := measurableSet_eq_three_set T₀ q hq0
  have hdisj : Disjoint E₂ E₃ := Set.disjoint_left.2 fun s h2 h3 => by
    simp only [E₂, E₃, Set.mem_ofPred_eq] at h2 h3; omega
  have hpre1 : {ω | equilibriumCount (socialDilemmaMatrix T₀ (S ω)) (twoStrategyMutation q) = 1} =
      {ω | S ω ∉ E₂ ∪ E₃} := by
    ext ω; simp only [E₂, E₃, Set.mem_ofPred_eq, Set.mem_union,
      equilibriumCount_eq_one_iff (T := T₀) (S := S ω) hq0]; tauto
  rw [probEqS_def, hpre1, probReal_compl_of_hasLaw_gaussianReal hS (hE₂.union hE₃),
    probReal_union_disjoint_of_hasLaw_gaussianReal hS hE₂ hE₃ hdisj]
  change 1 - (probEqS P S T₀ q 2 + probEqS P S T₀ q 3) = _; ring

/-- Total probability identity $p_1 + p_2 + p_3 = 1$ for all $q > 0$. -/
theorem probEqS_sum_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {S : Ω → ℝ} {T₀ S₀ η q : ℝ} (hq0 : 0 < q)
    (hS : ProbabilityTheory.HasLaw S
      (ProbabilityTheory.gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P) :
    probEqS P S T₀ q 1 + probEqS P S T₀ q 2 + probEqS P S T₀ q 3 = 1 := by
  linarith [probEqS_one_eq (T₀ := T₀) hq0 hS]

private theorem eq_two_set_half (T₀ : ℝ) :
    {S : ℝ | equilibriumCount (socialDilemmaMatrix T₀ S) (twoStrategyMutation (1 / 2)) = 2} =
      Set.Ici (-T₀) ∪ {-T₀ - 1} := by
  ext S; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ici, Set.mem_singleton_iff]
  refine ⟨fun h => ?_, fun h => h.elim
    (fun h1 => equilibriumCount_socialDilemma_half_eq_two_of_nonneg (by linarith))
    (fun h2 => equilibriumCount_socialDilemma_half_eq_two_of_eq_neg_one (by linarith))⟩
  by_cases h1 : 0 ≤ T₀ + S
  · exact Or.inl (by linarith)
  · by_cases h2 : T₀ + S = -1
    · exact Or.inr (by linarith)
    · exact absurd h (by have :=
      equilibriumCount_socialDilemma_half_eq_three (not_le.1 h1) h2; omega)

private theorem eq_three_set_half (T₀ : ℝ) :
    {S : ℝ | equilibriumCount (socialDilemmaMatrix T₀ S) (twoStrategyMutation (1 / 2)) = 3} =
      Set.Iio (-T₀) \ {-T₀ - 1} := by
  ext S; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_Iio, Set.mem_singleton_iff]
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ =>
    equilibriumCount_socialDilemma_half_eq_three (by linarith) (fun heq => h2 (by linarith))⟩
  by_contra hnot; rw [not_and_or, not_lt, not_not] at hnot
  rcases hnot with h1 | h1
  · have := equilibriumCount_socialDilemma_half_eq_two_of_nonneg (T := T₀) (S := S) (by linarith)
    omega
  · have := equilibriumCount_socialDilemma_half_eq_two_of_eq_neg_one (T := T₀) (S := S)
      (by linarith)
    omega

/-- At $q = 1 / 2$, $p_2 = \text{p2FormulaS}\ T_0\ S_0\ \eta\ (1 / 2)$ for all
$T_0 \in \mathbb{R}$. -/
theorem probEqS_two_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Ω → ℝ}
    {T₀ S₀ η : ℝ} (hη : 0 < η) (hS : HasLaw S (gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P) :
    probEqS P S T₀ (1 / 2) 2 = p2FormulaS T₀ S₀ η (1 / 2) := by
  rw [probEqS_def, p2FormulaS_def]
  have hfin : (symmDiff (Set.Ici (-T₀) ∪ {-T₀ - 1}) (Set.Ioi (-T₀))).Finite := by
    refine ({-T₀, -T₀ - 1} : Set ℝ).toFinite.subset fun s hs => ?_
    simp only [Set.mem_symmDiff, Set.mem_union, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_Ioi,
      Set.mem_insert_iff] at hs ⊢
    rcases hs with ⟨h1 | h2, hn⟩ | ⟨hgt, hn⟩
    · exact Or.inl (le_antisymm (not_lt.1 hn) h1)
    · exact Or.inr h2
    · exact absurd (Or.inl hgt.le) hn
  change P.real {ω | S ω ∈ {s : ℝ | equilibriumCount (socialDilemmaMatrix T₀ s)
    (twoStrategyMutation (1 / 2)) = 2}} = _
  rw [eq_two_set_half T₀, probReal_congr_set_of_hasLaw_gaussianReal hη hS
    (measurableSet_Ici.union (measurableSet_singleton _)) measurableSet_Ioi hfin]
  change P.real {ω | -T₀ < S ω} = _
  rw [probReal_gt_of_hasLaw_gaussianReal hη hS (-T₀), mul_comm η (Real.sqrt 2)]; congr 3; ring

/-- At $q = 1 / 2$, $p_3 = \text{p3FormulaS}\ T_0\ S_0\ \eta\ (1 / 2)$ for all
$T_0 \in \mathbb{R}$. -/
theorem probEqS_three_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Ω → ℝ}
    {T₀ S₀ η : ℝ} (hη : 0 < η) (hS : HasLaw S (gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P) :
    probEqS P S T₀ (1 / 2) 3 = p3FormulaS T₀ S₀ η (1 / 2) := by
  simp only [probEqS_def, p3FormulaS_def, show ¬(1 / 2 : ℝ) ≤ 0 by norm_num, le_rfl, ↓reduceIte]
  have hfin : (symmDiff (Set.Iio (-T₀) \ {-T₀ - 1}) (Set.Iio (-T₀))).Finite := by
    refine (Set.finite_singleton (-T₀ - 1)).subset fun s hs => ?_
    simp only [Set.mem_symmDiff, Set.mem_sdiff, Set.mem_Iio, Set.mem_singleton_iff] at hs ⊢
    rcases hs with ⟨⟨h1, _⟩, hn⟩ | ⟨h1, hn⟩
    · exact absurd h1 hn
    · by_contra hne; exact hn ⟨h1, hne⟩
  change P.real {ω | S ω ∈ {s : ℝ | equilibriumCount (socialDilemmaMatrix T₀ s)
    (twoStrategyMutation (1 / 2)) = 3}} = _
  rw [eq_three_set_half T₀, probReal_congr_set_of_hasLaw_gaussianReal hη hS
    (measurableSet_Iio.diff (measurableSet_singleton _)) measurableSet_Iio hfin]
  change P.real {ω | S ω < -T₀} = _
  rw [probReal_lt_of_hasLaw_gaussianReal hη hS (-T₀), mul_comm η (Real.sqrt 2)]

/-- At $q = 1 / 2$, $p_1 = 0$ for all $T_0 \in \mathbb{R}$. -/
theorem probEqS_one_half {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (S : Ω → ℝ) (T₀ : ℝ) :
    probEqS P S T₀ (1 / 2) 1 = 0 := by
  rw [probEqS_def, show {ω | equilibriumCount (socialDilemmaMatrix T₀ (S ω))
      (twoStrategyMutation (1 / 2)) = 1} = ∅ from by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    by_cases h1 : 0 ≤ T₀ + S ω
    · have := equilibriumCount_socialDilemma_half_eq_two_of_nonneg h1; omega
    · by_cases h2 : T₀ + S ω = -1
      · have := equilibriumCount_socialDilemma_half_eq_two_of_eq_neg_one h2; omega
      · have := equilibriumCount_socialDilemma_half_eq_three (not_le.1 h1) h2; omega]
  exact measureReal_empty

/-- Unified formula for $p_2$ on $(0, 1 / 2]$ for all $T_0 \in \mathbb{R}$. -/
theorem probEqS_two_Ioc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Ω → ℝ}
    {T₀ S₀ η q : ℝ} (hη : 0 < η) (hq : q ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hS : HasLaw S (gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P) :
    probEqS P S T₀ q 2 = p2FormulaS T₀ S₀ η q :=
  (lt_or_eq_of_le hq.2).elim (fun h1 => probEqS_two hη hq.1 h1 hS)
    fun h => h ▸ probEqS_two_half hη hS

/-- Unified formula for $p_3$ on $(0, 1 / 2]$ for all $T_0 \ge 0$. -/
theorem probEqS_three_eq_p3FormulaS_Ioc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → ℝ} {T₀ S₀ η q : ℝ} (hη : 0 < η) (hT : 0 ≤ T₀)
    (hq : q ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hS : HasLaw S (gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P) :
    probEqS P S T₀ q 3 = p3FormulaS T₀ S₀ η q :=
  (lt_or_eq_of_le hq.2).elim (fun h1 => probEqS_three_eq_p3FormulaS hη hT hq.1 h1 hS)
    fun h => h ▸ probEqS_three_half hη hS

private theorem eq_count_zero_of_lt_one {T₀ S : ℝ} (hT : T₀ < 1) :
    (S < 0 → equilibriumCount (socialDilemmaMatrix T₀ S) (twoStrategyMutation 0) = 3) ∧
      (0 ≤ S → equilibriumCount (socialDilemmaMatrix T₀ S) (twoStrategyMutation 0) = 2) := by
  refine ⟨fun hS => ?_, fun hS => ?_⟩
  · have hden : S + T₀ - 1 < 0 := by linarith
    exact equilibriumCount_socialDilemma_zero_eq_three_of_mem_Ioo
      (div_pos_of_neg_of_neg hS hden) ((div_lt_one_of_neg hden).2 (by linarith))
  · by_cases hsum : S + T₀ - 1 = 0
    · exact equilibriumCount_socialDilemma_zero_eq_two_of_add_sub_one_eq_zero hsum (by linarith)
    · exact equilibriumCount_socialDilemma_zero_eq_two_of_not_mem_Ioo hsum
        ((lt_or_gt_of_ne hsum).elim (fun hn => Or.inl (div_nonpos_of_nonneg_of_nonpos hS hn.le))
          fun hp => Or.inr ((le_div_iff₀ hp).2 (by linarith)))

private theorem eq_count_zero_of_gt_one {T₀ S : ℝ} (hT : 1 < T₀) :
    (0 < S → equilibriumCount (socialDilemmaMatrix T₀ S) (twoStrategyMutation 0) = 3) ∧
      (S ≤ 0 → equilibriumCount (socialDilemmaMatrix T₀ S) (twoStrategyMutation 0) = 2) := by
  refine ⟨fun hS => ?_, fun hS => ?_⟩
  · have hden : 0 < S + T₀ - 1 := by linarith
    exact equilibriumCount_socialDilemma_zero_eq_three_of_mem_Ioo (div_pos hS hden)
      ((div_lt_one hden).2 (by linarith))
  · by_cases hsum : S + T₀ - 1 = 0
    · exact equilibriumCount_socialDilemma_zero_eq_two_of_add_sub_one_eq_zero hsum (by linarith)
    · exact equilibriumCount_socialDilemma_zero_eq_two_of_not_mem_Ioo hsum
        ((lt_or_gt_of_ne hsum).elim (fun hn => Or.inr ((le_div_iff_of_neg hn).2 (by linarith)))
          fun hp => Or.inl (div_nonpos_of_nonpos_of_nonneg hS hp.le))

private theorem eq_count_zero_of_eq_one {T₀ S : ℝ} (hT : T₀ = 1) :
    (S = 0 → equilibriumCount (socialDilemmaMatrix T₀ S) (twoStrategyMutation 0) = 0) ∧
      (S ≠ 0 → equilibriumCount (socialDilemmaMatrix T₀ S) (twoStrategyMutation 0) = 2) := by
  subst hT
  exact ⟨fun h => h ▸ equilibriumCount_socialDilemma_zero_eq_zero_of_eq_one_zero, fun hS =>
    equilibriumCount_socialDilemma_zero_eq_two_of_not_mem_Ioo (fun h => hS (by linarith))
      (Or.inr (by rw [show S + 1 - 1 = S by ring, div_self hS]))⟩

/-- At $q = 0$, when $T_0 < 1$, $p_2 = \frac{1}{2} - \frac{1}{2}\mathrm{erf}(-S_0 /
(\sqrt{2}\eta))$. -/
theorem probEqS_two_zero_of_lt_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Ω → ℝ}
    {T₀ S₀ η : ℝ} (hη : 0 < η) (hT : T₀ < 1)
    (hS : HasLaw S (gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P) :
    probEqS P S T₀ 0 2 = 1 / 2 - 1 / 2 * TauCeti.Real.erf (-S₀ / (Real.sqrt 2 * η)) := by
  rw [probEqS_def, show {ω | equilibriumCount (socialDilemmaMatrix T₀ (S ω))
      (twoStrategyMutation 0) = 2} = {ω | 0 ≤ S ω} from by
    ext ω; simp only [Set.mem_ofPred_eq]
    exact ⟨fun h2 => by by_contra h; have := (eq_count_zero_of_lt_one hT).1 (not_le.1 h); omega,
      (eq_count_zero_of_lt_one hT).2⟩]
  rw [probReal_ge_of_hasLaw_gaussianReal hη hS 0, zero_sub, mul_comm η (Real.sqrt 2)]

/-- At $q = 0$, when $T_0 > 1$, $p_2 = \frac{1}{2} + \frac{1}{2}\mathrm{erf}(-S_0 /
(\sqrt{2}\eta))$. -/
theorem probEqS_two_zero_of_gt_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Ω → ℝ}
    {T₀ S₀ η : ℝ} (hη : 0 < η) (hT : 1 < T₀)
    (hS : HasLaw S (gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P) :
    probEqS P S T₀ 0 2 = 1 / 2 + 1 / 2 * TauCeti.Real.erf (-S₀ / (Real.sqrt 2 * η)) := by
  rw [probEqS_def, show {ω | equilibriumCount (socialDilemmaMatrix T₀ (S ω))
      (twoStrategyMutation 0) = 2} = {ω | S ω ≤ 0} from by
    ext ω; simp only [Set.mem_ofPred_eq]
    exact ⟨fun h2 => by by_contra h; have := (eq_count_zero_of_gt_one hT).1 (not_le.1 h); omega,
      (eq_count_zero_of_gt_one hT).2⟩]
  rw [probReal_le_of_hasLaw_gaussianReal hη hS 0, zero_sub, mul_comm η (Real.sqrt 2)]

/-- At $q = 0$, when $T_0 = 1$, $p_2 = 1$. -/
theorem probEqS_two_zero_of_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Ω → ℝ}
    {T₀ S₀ η : ℝ} (hη : 0 < η) (hT : T₀ = 1)
    (hS : HasLaw S (gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P) :
    probEqS P S T₀ 0 2 = 1 := by
  rw [probEqS_def]
  have hset : {s : ℝ | equilibriumCount (socialDilemmaMatrix T₀ s) (twoStrategyMutation 0) = 2} =
      ({0} : Set ℝ)ᶜ := by
    ext s; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ⟨fun h2 hs => by have := (eq_count_zero_of_eq_one hT).1 hs; omega,
      (eq_count_zero_of_eq_one hT).2⟩
  have hfin : (symmDiff ({0} : Set ℝ)ᶜ Set.univ).Finite :=
    (Set.finite_singleton (0 : ℝ)).subset fun s hs => by
      simp only [Set.mem_symmDiff, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_univ,
        not_true_eq_false, and_false, true_and, not_not, false_or] at hs; exact hs
  change P.real {ω | S ω ∈ {s : ℝ | equilibriumCount (socialDilemmaMatrix T₀ s)
    (twoStrategyMutation 0) = 2}} = 1
  rw [hset, probReal_congr_set_of_hasLaw_gaussianReal hη hS (measurableSet_singleton 0).compl
    MeasurableSet.univ hfin, show {ω | S ω ∈ (Set.univ : Set ℝ)} = {ω | S ω ∉ (∅ : Set ℝ)} from
    by ext ω; simp, probReal_compl_of_hasLaw_gaussianReal hS MeasurableSet.empty]
  simp

/-- At $q = 0$, $p_3 = \text{p3FormulaS}\ T_0\ S_0\ \eta\ 0$ for all $T_0 \in \mathbb{R}$. -/
theorem probEqS_three_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Ω → ℝ}
    {T₀ S₀ η : ℝ} (hη : 0 < η) (hS : HasLaw S (gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P) :
    probEqS P S T₀ 0 3 = p3FormulaS T₀ S₀ η 0 := by
  simp only [probEqS_def, p3FormulaS_def, le_rfl, ↓reduceIte]
  rcases lt_trichotomy T₀ 1 with hT | rfl | hT
  · simp only [hT, ↓reduceIte, show {ω | equilibriumCount (socialDilemmaMatrix T₀ (S ω))
        (twoStrategyMutation 0) = 3} = {ω | S ω < 0} from by
      ext ω; simp only [Set.mem_ofPred_eq]
      exact ⟨fun h3 => by by_contra h; have := (eq_count_zero_of_lt_one hT).2 (not_lt.1 h); omega,
        (eq_count_zero_of_lt_one hT).1⟩]
    rw [probReal_lt_of_hasLaw_gaussianReal hη hS 0, zero_sub, mul_comm η (Real.sqrt 2)]
  · simp only [lt_irrefl, ↓reduceIte,
      show {ω | equilibriumCount (socialDilemmaMatrix 1 (S ω)) (twoStrategyMutation 0) = 3} =
        ∅ from by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      by_cases hs : S ω = 0
      · have := (eq_count_zero_of_eq_one rfl).1 hs; omega
      · have := (eq_count_zero_of_eq_one rfl).2 hs; omega, measureReal_empty]
  · simp only [not_lt.2 hT.le, hT, ↓reduceIte, show {ω | equilibriumCount
        (socialDilemmaMatrix T₀ (S ω)) (twoStrategyMutation 0) = 3} = {ω | 0 < S ω} from by
      ext ω; simp only [Set.mem_ofPred_eq]
      exact ⟨fun h3 => by by_contra h; have := (eq_count_zero_of_gt_one hT).2 (not_lt.1 h); omega,
        (eq_count_zero_of_gt_one hT).1⟩]
    rw [probReal_gt_of_hasLaw_gaussianReal hη hS 0, zero_sub, mul_comm η (Real.sqrt 2)]

/-- At $q = 0$, $p_1 = 0$ for all $T_0 \in \mathbb{R}$. -/
theorem probEqS_one_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (S : Ω → ℝ) (T₀ : ℝ) :
    probEqS P S T₀ 0 1 = 0 := by
  rw [probEqS_def, show {ω | equilibriumCount (socialDilemmaMatrix T₀ (S ω))
      (twoStrategyMutation 0) = 1} = ∅ from by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rcases lt_trichotomy T₀ 1 with hT | rfl | hT
    · by_cases hs : S ω < 0
      · have := (eq_count_zero_of_lt_one hT).1 hs; omega
      · have := (eq_count_zero_of_lt_one hT).2 (not_lt.1 hs); omega
    · by_cases hs : S ω = 0
      · have := (eq_count_zero_of_eq_one rfl).1 hs; omega
      · have := (eq_count_zero_of_eq_one rfl).2 hs; omega
    · by_cases hs : 0 < S ω
      · have := (eq_count_zero_of_gt_one hT).1 hs; omega
      · have := (eq_count_zero_of_gt_one hT).2 (not_lt.1 hs); omega]
  exact measureReal_empty

/-- Unified formula for $p_3$ on $[0, 1 / 2]$ for all $T_0 \ge 0$. -/
theorem probEqS_three_eq_p3FormulaS_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → ℝ} {T₀ S₀ η q : ℝ} (hη : 0 < η) (hT : 0 ≤ T₀)
    (hq : q ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hS : HasLaw S (gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P) :
    probEqS P S T₀ q 3 = p3FormulaS T₀ S₀ η q :=
  (eq_or_lt_of_le hq.1).elim (fun h0 => h0 ▸ probEqS_three_zero hη hS)
    fun hpos => probEqS_three_eq_p3FormulaS_Ioc hη hT ⟨hpos, hq.2⟩ hS

end ProbabilityFormulas

/-! ### Lemma 2 and Theorem 2: Derivative, Monotonicity, and Bounds for $p_2$ -/

section QualitativeProperties

/-- Derivative of `p2FormulaS` with respect to the mutation rate $q$ for $\eta > 0$ and
$q \ne 1$. -/
theorem hasDerivAt_p2FormulaS {T₀ S₀ η q : ℝ} (hη : 0 < η) (hq : q ≠ 1) :
    HasDerivAt (fun q' ↦ p2FormulaS T₀ S₀ η q')
      (1 / Real.sqrt Real.pi *
        Real.exp (-(((-q * T₀ / (1 - q) - S₀) / (Real.sqrt 2 * η)) ^ 2)) *
        (T₀ / (η * Real.sqrt 2 * (1 - q) ^ 2))) q := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.2 hq.symm
  have hden : Real.sqrt 2 * η ≠ 0 := mul_ne_zero (Real.sqrt_ne_zero'.2 two_pos) (ne_of_gt hη)
  have hz : HasDerivAt (fun q' : ℝ => ((-q' * T₀ / (1 - q')) - S₀) / (Real.sqrt 2 * η))
      (((-T₀ * (1 - q) - (-q * T₀) * (-1)) / (1 - q) ^ 2) / (Real.sqrt 2 * η)) q :=
    ((((by simpa using (hasDerivAt_id q).neg.mul_const T₀ : HasDerivAt (fun q' => -q' * T₀)
      (-T₀) q).div (by simpa using (hasDerivAt_id q).const_sub (1 : ℝ) :
        HasDerivAt (fun q' => 1 - q') (-1) q) h1q).sub_const S₀).div_const (Real.sqrt 2 * η))
  have hcomp := hasDerivAt_halfSubHalfErf_comp hz
  rw [show (fun q' : ℝ => halfSubHalfErf (((-q' * T₀ / (1 - q')) - S₀) / (Real.sqrt 2 * η))) =
      fun q' : ℝ => p2FormulaS T₀ S₀ η q' from
    funext fun q' => (p2FormulaS_eq_halfSubHalfErf T₀ S₀ η q').symm] at hcomp
  convert hcomp using 1
  have hden' : η * Real.sqrt 2 * (1 - q) ^ 2 ≠ 0 := by positivity
  field_simp; ring

/-- Derivative of $q \mapsto p_2(q)$ on $(0, 1 / 2)$ for $\eta > 0$ and
$S \sim \mathcal{N}(S_0, \eta^2)$. -/
theorem hasDerivAt_probEqS_two {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {S : Ω → ℝ} {T₀ S₀ η q : ℝ} (hη : 0 < η) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hS : ProbabilityTheory.HasLaw S
      (ProbabilityTheory.gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P) :
    HasDerivAt (fun q' ↦ probEqS P S T₀ q' 2)
      (1 / Real.sqrt Real.pi *
        Real.exp (-(((-q * T₀ / (1 - q) - S₀) / (Real.sqrt 2 * η)) ^ 2)) *
        (T₀ / (η * Real.sqrt 2 * (1 - q) ^ 2))) q := by
  refine (hasDerivAt_p2FormulaS (T₀ := T₀) (S₀ := S₀) hη (by linarith)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hq0 hq1] with q' hq'; exact probEqS_two hη hq'.1 hq'.2 hS

private theorem p2_arg_sub {T₀ S₀ q₁ q₂ : ℝ} (hq₁ : q₁ < 1) (hq₂ : q₂ < 1) :
    (-q₁ * T₀ / (1 - q₁) - S₀) - (-q₂ * T₀ / (1 - q₂) - S₀) =
      T₀ * (q₂ - q₁) / ((1 - q₁) * (1 - q₂)) := by
  have h1' : 1 - q₁ ≠ 0 := ne_of_gt (sub_pos.2 hq₁)
  have h2' : 1 - q₂ ≠ 0 := ne_of_gt (sub_pos.2 hq₂)
  field_simp; ring

/-- For $T_0 > 0$ and $\eta > 0$, `p2FormulaS` is strictly increasing on $(-\infty, 1)$. -/
theorem strictMonoOn_p2FormulaS_of_pos {T₀ S₀ η : ℝ} (hT : 0 < T₀) (hη : 0 < η) :
    StrictMonoOn (fun q' ↦ p2FormulaS T₀ S₀ η q') (Set.Iio (1 : ℝ)) := by
  intro q₁ hq₁ q₂ hq₂ hlt; dsimp only; simp only [Set.mem_Iio] at hq₁ hq₂
  rw [p2FormulaS_eq_halfSubHalfErf, p2FormulaS_eq_halfSubHalfErf]
  refine strictAnti_halfSubHalfErf (div_lt_div_of_pos_right ?_ (mul_pos (Real.sqrt_pos.2 two_pos)
    hη))
  have := div_pos (mul_pos hT (sub_pos.2 hlt)) (mul_pos (sub_pos.2 hq₁) (sub_pos.2 hq₂))
  linarith [p2_arg_sub (T₀ := T₀) (S₀ := S₀) hq₁ hq₂]

/-- For $T_0 \ge 0$ and $\eta > 0$, `p2FormulaS` is monotone increasing on $(-\infty, 1)$. -/
theorem monotoneOn_p2FormulaS_of_nonneg {T₀ S₀ η : ℝ} (hT : 0 ≤ T₀) (hη : 0 < η) :
    MonotoneOn (fun q' ↦ p2FormulaS T₀ S₀ η q') (Set.Iio (1 : ℝ)) := by
  intro q₁ hq₁ q₂ hq₂ hle; dsimp only; simp only [Set.mem_Iio] at hq₁ hq₂
  rw [p2FormulaS_eq_halfSubHalfErf, p2FormulaS_eq_halfSubHalfErf]
  refine strictAnti_halfSubHalfErf.antitone (div_le_div_of_nonneg_right ?_
    (mul_pos (Real.sqrt_pos.2 two_pos) hη).le)
  have := div_nonneg (mul_nonneg hT (sub_nonneg.2 hle))
    (mul_pos (sub_pos.2 hq₁) (sub_pos.2 hq₂)).le
  linarith [p2_arg_sub (T₀ := T₀) (S₀ := S₀) hq₁ hq₂]

/-- For $T_0 > 0$, the probability $p_2(q)$ is strictly increasing on $(0, 1 / 2)$. -/
theorem strictMonoOn_probEqS_two_of_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {S : Ω → ℝ} {T₀ S₀ η : ℝ} (hT : 0 < T₀) (hη : 0 < η)
    (hS : ProbabilityTheory.HasLaw S
      (ProbabilityTheory.gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P) :
    StrictMonoOn (fun q' ↦ probEqS P S T₀ q' 2) (Set.Ioo (0 : ℝ) (1 / 2)) := by
  intro q₁ h₁ q₂ h₂ hlt; dsimp only; rw [probEqS_two hη h₁.1 h₁.2 hS, probEqS_two hη h₂.1 h₂.2 hS]
  exact strictMonoOn_p2FormulaS_of_pos hT hη (show q₁ < 1 by linarith [h₁.2])
    (show q₂ < 1 by linarith [h₂.2]) hlt

/-- For $T_0 \ge 0$, the probability $p_2(q)$ is monotone increasing on $(0, 1 / 2)$. -/
theorem monotoneOn_probEqS_two_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {S : Ω → ℝ} {T₀ S₀ η : ℝ} (hT : 0 ≤ T₀) (hη : 0 < η)
    (hS : ProbabilityTheory.HasLaw S
      (ProbabilityTheory.gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P) :
    MonotoneOn (fun q' ↦ probEqS P S T₀ q' 2) (Set.Ioo (0 : ℝ) (1 / 2)) := by
  intro q₁ h₁ q₂ h₂ hle; dsimp only; rw [probEqS_two hη h₁.1 h₁.2 hS, probEqS_two hη h₂.1 h₂.2 hS]
  exact monotoneOn_p2FormulaS_of_nonneg hT hη (show q₁ < 1 by linarith [h₁.2])
    (show q₂ < 1 by linarith [h₂.2]) hle

/-- In the Prisoner's Dilemma regime, $p_2(q)$ is strictly increasing on $(0, 1 / 2)$. -/
theorem strictMonoOn_probEqS_two_of_pd {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {S : Ω → ℝ} {T₀ S₀ η : ℝ}
    (hpd : IsPrisonersDilemma T₀ S₀) (hη : 0 < η)
    (hS : ProbabilityTheory.HasLaw S
      (ProbabilityTheory.gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P) :
    StrictMonoOn (fun q' ↦ probEqS P S T₀ q' 2) (Set.Ioo (0 : ℝ) (1 / 2)) :=
  strictMonoOn_probEqS_two_of_pos (isPrisonersDilemma_T_pos hpd) hη hS

/-- In the Snow-Drift regime, $p_2(q)$ is strictly increasing on $(0, 1 / 2)$. -/
theorem strictMonoOn_probEqS_two_of_sd {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {S : Ω → ℝ} {T₀ S₀ η : ℝ}
    (hsd : IsSnowDrift T₀ S₀) (hη : 0 < η)
    (hS : ProbabilityTheory.HasLaw S
      (ProbabilityTheory.gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P) :
    StrictMonoOn (fun q' ↦ probEqS P S T₀ q' 2) (Set.Ioo (0 : ℝ) (1 / 2)) :=
  strictMonoOn_probEqS_two_of_pos (isSnowDrift_T_pos hsd) hη hS

/-- In the Stag Hunt regime, $p_2(q)$ is strictly increasing on $(0, 1 / 2)$. -/
theorem strictMonoOn_probEqS_two_of_sh {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {S : Ω → ℝ} {T₀ S₀ η : ℝ}
    (hsh : IsStagHunt T₀ S₀) (hη : 0 < η)
    (hS : ProbabilityTheory.HasLaw S
      (ProbabilityTheory.gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P) :
    StrictMonoOn (fun q' ↦ probEqS P S T₀ q' 2) (Set.Ioo (0 : ℝ) (1 / 2)) :=
  strictMonoOn_probEqS_two_of_pos (isStagHunt_T_pos hsh) hη hS

/-- In the Harmony regime with $T_0 \neq 0$, $p_2(q)$ is strictly increasing on $(0, 1 / 2)$. -/
theorem strictMonoOn_probEqS_two_of_h_of_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {S : Ω → ℝ} {T₀ S₀ η : ℝ}
    (hh : IsHarmony T₀ S₀) (hT : T₀ ≠ 0) (hη : 0 < η)
    (hS : ProbabilityTheory.HasLaw S
      (ProbabilityTheory.gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P) :
    StrictMonoOn (fun q' ↦ probEqS P S T₀ q' 2) (Set.Ioo (0 : ℝ) (1 / 2)) :=
  strictMonoOn_probEqS_two_of_pos (lt_of_le_of_ne (isHarmony_T_nonneg hh) hT.symm) hη hS

/-- In the Harmony regime (including $T_0 = 0$), $p_2(q)$ is monotone increasing on $(0, 1 / 2)$. -/
theorem monotoneOn_probEqS_two_of_h {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {S : Ω → ℝ} {T₀ S₀ η : ℝ}
    (hh : IsHarmony T₀ S₀) (hη : 0 < η)
    (hS : ProbabilityTheory.HasLaw S
      (ProbabilityTheory.gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P) :
    MonotoneOn (fun q' ↦ probEqS P S T₀ q' 2) (Set.Ioo (0 : ℝ) (1 / 2)) :=
  monotoneOn_probEqS_two_of_nonneg (isHarmony_T_nonneg hh) hη hS

/-- Endpoint evaluation of `p2FormulaS` at $q = 0$. -/
theorem p2FormulaS_zero_q (T₀ S₀ η : ℝ) :
    p2FormulaS T₀ S₀ η 0 = 1 / 2 - 1 / 2 * TauCeti.Real.erf (-S₀ / (Real.sqrt 2 * η)) := by
  rw [p2FormulaS_def]; simp

/-- Endpoint evaluation of `p2FormulaS` at $q = 1 / 2$. -/
theorem p2FormulaS_half_q (T₀ S₀ η : ℝ) :
    p2FormulaS T₀ S₀ η (1 / 2) =
      1 / 2 - 1 / 2 * TauCeti.Real.erf ((-T₀ - S₀) / (Real.sqrt 2 * η)) := by
  rw [p2FormulaS_def]; congr 3; ring

/-- Strict lower and upper endpoint bounds on $p_2$ for $T_0 > 0$ and $0 < q < 1 / 2$. -/
theorem probEqS_two_bounds_of_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {S : Ω → ℝ} {T₀ S₀ η q : ℝ} (hT : 0 < T₀) (hη : 0 < η)
    (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hS : ProbabilityTheory.HasLaw S
      (ProbabilityTheory.gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P) :
    1 / 2 - 1 / 2 * TauCeti.Real.erf (-S₀ / (Real.sqrt 2 * η)) < probEqS P S T₀ q 2 ∧
      probEqS P S T₀ q 2 <
        1 / 2 - 1 / 2 * TauCeti.Real.erf ((-T₀ - S₀) / (Real.sqrt 2 * η)) := by
  rw [probEqS_two hη hq0 hq1 hS, ← p2FormulaS_zero_q T₀ S₀ η, ← p2FormulaS_half_q T₀ S₀ η]
  have hmono := strictMonoOn_p2FormulaS_of_pos (S₀ := S₀) hT hη
  exact ⟨hmono (by simp) (show q < 1 by linarith) hq0,
    hmono (show q < 1 by linarith) (by norm_num) hq1⟩

/-- Weak lower and upper endpoint bounds on $p_2$ for all $T_0 \ge 0$ and $0 < q < 1 / 2$. -/
theorem probEqS_two_bounds_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {S : Ω → ℝ} {T₀ S₀ η q : ℝ} (hT : 0 ≤ T₀) (hη : 0 < η)
    (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hS : ProbabilityTheory.HasLaw S
      (ProbabilityTheory.gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P) :
    1 / 2 - 1 / 2 * TauCeti.Real.erf (-S₀ / (Real.sqrt 2 * η)) ≤ probEqS P S T₀ q 2 ∧
      probEqS P S T₀ q 2 ≤
        1 / 2 - 1 / 2 * TauCeti.Real.erf ((-T₀ - S₀) / (Real.sqrt 2 * η)) := by
  rw [probEqS_two hη hq0 hq1 hS, ← p2FormulaS_zero_q T₀ S₀ η, ← p2FormulaS_half_q T₀ S₀ η]
  have hmono := monotoneOn_p2FormulaS_of_nonneg (S₀ := S₀) hT hη
  exact ⟨hmono (by simp) (show q < 1 by linarith) hq0.le,
    hmono (show q < 1 by linarith) (by norm_num) hq1.le⟩

/-- For $T_0 > 0$, $p_2(q)$ is strictly increasing on $(0, 1 / 2]$. -/
theorem strictMonoOn_probEqS_two_Ioc_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → ℝ} {T₀ S₀ η : ℝ} (hT : 0 < T₀) (hη : 0 < η)
    (hS : HasLaw S (gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P) :
    StrictMonoOn (fun q' ↦ probEqS P S T₀ q' 2) (Set.Ioc (0 : ℝ) (1 / 2)) := by
  intro q₁ h₁ q₂ h₂ hlt; dsimp only; rw [probEqS_two_Ioc hη h₁ hS, probEqS_two_Ioc hη h₂ hS]
  exact strictMonoOn_p2FormulaS_of_pos hT hη
    (show q₁ < 1 by linarith [h₁.2]) (show q₂ < 1 by linarith [h₂.2]) hlt

/-- In the Prisoner's Dilemma regime, $p_2(q)$ is strictly increasing on $(0, 1 / 2]$. -/
theorem strictMonoOn_probEqS_two_Ioc_of_pd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → ℝ} {T₀ S₀ η : ℝ} (hpd : IsPrisonersDilemma T₀ S₀) (hη : 0 < η)
    (hS : HasLaw S (gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P) :
    StrictMonoOn (fun q' ↦ probEqS P S T₀ q' 2) (Set.Ioc (0 : ℝ) (1 / 2)) :=
  strictMonoOn_probEqS_two_Ioc_of_pos (isPrisonersDilemma_T_pos hpd) hη hS

/-- In the Snow-Drift regime, $p_2(q)$ is strictly increasing on $(0, 1 / 2]$. -/
theorem strictMonoOn_probEqS_two_Ioc_of_sd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → ℝ} {T₀ S₀ η : ℝ} (hsd : IsSnowDrift T₀ S₀) (hη : 0 < η)
    (hS : HasLaw S (gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P) :
    StrictMonoOn (fun q' ↦ probEqS P S T₀ q' 2) (Set.Ioc (0 : ℝ) (1 / 2)) :=
  strictMonoOn_probEqS_two_Ioc_of_pos (isSnowDrift_T_pos hsd) hη hS

/-- In the Stag Hunt regime, $p_2(q)$ is strictly increasing on $(0, 1 / 2]$. -/
theorem strictMonoOn_probEqS_two_Ioc_of_sh {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → ℝ} {T₀ S₀ η : ℝ} (hsh : IsStagHunt T₀ S₀) (hη : 0 < η)
    (hS : HasLaw S (gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P) :
    StrictMonoOn (fun q' ↦ probEqS P S T₀ q' 2) (Set.Ioc (0 : ℝ) (1 / 2)) :=
  strictMonoOn_probEqS_two_Ioc_of_pos (isStagHunt_T_pos hsh) hη hS

/-- In the Harmony regime with $T_0 \neq 0$, $p_2(q)$ is strictly increasing on $(0, 1 / 2]$. -/
theorem strictMonoOn_probEqS_two_Ioc_of_h_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → ℝ} {T₀ S₀ η : ℝ} (hh : IsHarmony T₀ S₀) (hT : T₀ ≠ 0) (hη : 0 < η)
    (hS : HasLaw S (gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P) :
    StrictMonoOn (fun q' ↦ probEqS P S T₀ q' 2) (Set.Ioc (0 : ℝ) (1 / 2)) :=
  strictMonoOn_probEqS_two_Ioc_of_pos (lt_of_le_of_ne (isHarmony_T_nonneg hh) hT.symm) hη hS

/-- For $T_0 \ge 0$, $p_2(q)$ is monotone increasing on $(0, 1 / 2]$. -/
theorem monotoneOn_probEqS_two_Ioc_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → ℝ} {T₀ S₀ η : ℝ} (hT : 0 ≤ T₀) (hη : 0 < η)
    (hS : HasLaw S (gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P) :
    MonotoneOn (fun q' ↦ probEqS P S T₀ q' 2) (Set.Ioc (0 : ℝ) (1 / 2)) := by
  intro q₁ h₁ q₂ h₂ hle; dsimp only; rw [probEqS_two_Ioc hη h₁ hS, probEqS_two_Ioc hη h₂ hS]
  exact monotoneOn_p2FormulaS_of_nonneg hT hη
    (show q₁ < 1 by linarith [h₁.2]) (show q₂ < 1 by linarith [h₂.2]) hle

/-- In the Harmony regime, $p_2(q)$ is monotone increasing on $(0, 1 / 2]$. -/
theorem monotoneOn_probEqS_two_Ioc_of_h {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → ℝ} {T₀ S₀ η : ℝ} (hh : IsHarmony T₀ S₀) (hη : 0 < η)
    (hS : HasLaw S (gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P) :
    MonotoneOn (fun q' ↦ probEqS P S T₀ q' 2) (Set.Ioc (0 : ℝ) (1 / 2)) :=
  monotoneOn_probEqS_two_Ioc_of_nonneg (isHarmony_T_nonneg hh) hη hS

private theorem probEqS_two_Icc_eq_p2FormulaS {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → ℝ} {T₀ S₀ η q : ℝ} (hη : 0 < η) (hT : T₀ < 1) (hq : q ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hS : HasLaw S (gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P) :
    probEqS P S T₀ q 2 = p2FormulaS T₀ S₀ η q :=
  (eq_or_lt_of_le hq.1).elim
    (fun h0 => h0 ▸ (probEqS_two_zero_of_lt_one hη hT hS).trans (p2FormulaS_zero_q T₀ S₀ η).symm)
    fun hp => probEqS_two_Ioc hη ⟨hp, hq.2⟩ hS

/-- For $0 < T_0 < 1$, $p_2(q)$ is strictly increasing on $[0, 1 / 2]$. -/
theorem strictMonoOn_probEqS_two_Icc_of_pos_lt_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → ℝ} {T₀ S₀ η : ℝ} (hT0 : 0 < T₀) (hT1 : T₀ < 1) (hη : 0 < η)
    (hS : HasLaw S (gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P) :
    StrictMonoOn (fun q' ↦ probEqS P S T₀ q' 2) (Set.Icc (0 : ℝ) (1 / 2)) := by
  intro q₁ h₁ q₂ h₂ hlt; dsimp only
  rw [probEqS_two_Icc_eq_p2FormulaS hη hT1 h₁ hS, probEqS_two_Icc_eq_p2FormulaS hη hT1 h₂ hS]
  exact strictMonoOn_p2FormulaS_of_pos hT0 hη
    (show q₁ < 1 by linarith [h₁.2]) (show q₂ < 1 by linarith [h₂.2]) hlt

/-- For $0 \le T_0 < 1$, $p_2(q)$ is monotone increasing on $[0, 1 / 2]$. -/
theorem monotoneOn_probEqS_two_Icc_of_nonneg_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : Ω → ℝ} {T₀ S₀ η : ℝ} (hT0 : 0 ≤ T₀) (hT1 : T₀ < 1) (hη : 0 < η)
    (hS : HasLaw S (gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P) :
    MonotoneOn (fun q' ↦ probEqS P S T₀ q' 2) (Set.Icc (0 : ℝ) (1 / 2)) := by
  intro q₁ h₁ q₂ h₂ hle; dsimp only
  rw [probEqS_two_Icc_eq_p2FormulaS hη hT1 h₁ hS, probEqS_two_Icc_eq_p2FormulaS hη hT1 h₂ hS]
  exact monotoneOn_p2FormulaS_of_nonneg hT0 hη
    (show q₁ < 1 by linarith [h₁.2]) (show q₂ < 1 by linarith [h₂.2]) hle

/-- Endpoint bounds on $p_2$ for $T_0 > 0$ and $q \in (0, 1 / 2]$ (strict below, non-strict at
$q = 1 / 2$). -/
theorem probEqS_two_Ioc_bounds_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → ℝ} {T₀ S₀ η q : ℝ} (hT : 0 < T₀) (hη : 0 < η)
    (hq : q ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hS : HasLaw S (gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P) :
    1 / 2 - 1 / 2 * TauCeti.Real.erf (-S₀ / (Real.sqrt 2 * η)) < probEqS P S T₀ q 2 ∧
      probEqS P S T₀ q 2 ≤
        1 / 2 - 1 / 2 * TauCeti.Real.erf ((-T₀ - S₀) / (Real.sqrt 2 * η)) := by
  rw [probEqS_two_Ioc hη hq hS, ← p2FormulaS_zero_q T₀ S₀ η, ← p2FormulaS_half_q T₀ S₀ η]
  have hm := strictMonoOn_p2FormulaS_of_pos (S₀ := S₀) hT hη
  exact ⟨hm (by simp) (show q < 1 by linarith [hq.2]) hq.1,
    hm.monotoneOn (show q < 1 by linarith [hq.2]) (by norm_num) hq.2⟩

/-- Weak endpoint bounds on $p_2$ for $T_0 \ge 0$ and $q \in (0, 1 / 2]$. -/
theorem probEqS_two_Ioc_bounds_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → ℝ} {T₀ S₀ η q : ℝ} (hT : 0 ≤ T₀) (hη : 0 < η)
    (hq : q ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hS : HasLaw S (gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P) :
    1 / 2 - 1 / 2 * TauCeti.Real.erf (-S₀ / (Real.sqrt 2 * η)) ≤ probEqS P S T₀ q 2 ∧
      probEqS P S T₀ q 2 ≤
        1 / 2 - 1 / 2 * TauCeti.Real.erf ((-T₀ - S₀) / (Real.sqrt 2 * η)) := by
  rw [probEqS_two_Ioc hη hq hS, ← p2FormulaS_zero_q T₀ S₀ η, ← p2FormulaS_half_q T₀ S₀ η]
  have hm := monotoneOn_p2FormulaS_of_nonneg (S₀ := S₀) hT hη
  exact ⟨hm (by simp) (show q < 1 by linarith [hq.2]) hq.1.le,
    hm (show q < 1 by linarith [hq.2]) (by norm_num) hq.2⟩

/-- Weak endpoint bounds on $p_2$ for $0 \le T_0 < 1$ and $q \in [0, 1 / 2]$. -/
theorem probEqS_two_Icc_bounds_of_nonneg_lt_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → ℝ} {T₀ S₀ η q : ℝ} (hT0 : 0 ≤ T₀) (hT1 : T₀ < 1) (hη : 0 < η)
    (hq : q ∈ Set.Icc (0 : ℝ) (1 / 2)) (hS : HasLaw S (gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P) :
    1 / 2 - 1 / 2 * TauCeti.Real.erf (-S₀ / (Real.sqrt 2 * η)) ≤ probEqS P S T₀ q 2 ∧
      probEqS P S T₀ q 2 ≤
        1 / 2 - 1 / 2 * TauCeti.Real.erf ((-T₀ - S₀) / (Real.sqrt 2 * η)) := by
  rw [probEqS_two_Icc_eq_p2FormulaS hη hT1 hq hS, ← p2FormulaS_zero_q T₀ S₀ η,
    ← p2FormulaS_half_q T₀ S₀ η]
  have hm := monotoneOn_p2FormulaS_of_nonneg (S₀ := S₀) hT0 hη
  exact ⟨hm (by simp) (show q < 1 by linarith [hq.2]) hq.1,
    hm (show q < 1 by linarith [hq.2]) (by norm_num) hq.2⟩

/-- Small-mutation limit: $p_2(q) \to \frac{1}{2} - \frac{1}{2}\mathrm{erf}(-S_0 / (\sqrt{2}\eta))$
as $q \to 0^+$. -/
theorem tendsto_probEqS_two_nhdsGT_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → ℝ} {T₀ S₀ η : ℝ} (hη : 0 < η)
    (hS : HasLaw S (gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P) :
    Tendsto (fun q' ↦ probEqS P S T₀ q' 2) (𝓝[>] 0)
      (𝓝 (1 / 2 - 1 / 2 * TauCeti.Real.erf (-S₀ / (Real.sqrt 2 * η)))) := by
  have ht : Tendsto (fun q' ↦ p2FormulaS T₀ S₀ η q') (𝓝[>] 0)
      (𝓝 (1 / 2 - 1 / 2 * TauCeti.Real.erf (-S₀ / (Real.sqrt 2 * η)))) := by
    rw [← p2FormulaS_zero_q T₀ S₀ η]
    exact (hasDerivAt_p2FormulaS hη (by norm_num)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with q' hq'
  exact (probEqS_two hη hq'.1 hq'.2 hS).symm

/-- High-mutation limit: $p_2(q) \to \frac{1}{2} - \frac{1}{2}\mathrm{erf}((-T_0 - S_0) /
(\sqrt{2}\eta))$ as $q \to (1 / 2)^-$. -/
theorem tendsto_probEqS_two_nhdsLT_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → ℝ} {T₀ S₀ η : ℝ} (hη : 0 < η)
    (hS : HasLaw S (gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P) :
    Tendsto (fun q' ↦ probEqS P S T₀ q' 2) (𝓝[<] (1 / 2))
      (𝓝 (1 / 2 - 1 / 2 * TauCeti.Real.erf ((-T₀ - S₀) / (Real.sqrt 2 * η)))) := by
  have ht : Tendsto (fun q' ↦ p2FormulaS T₀ S₀ η q') (𝓝[<] (1 / 2))
      (𝓝 (1 / 2 - 1 / 2 * TauCeti.Real.erf ((-T₀ - S₀) / (Real.sqrt 2 * η)))) := by
    rw [← p2FormulaS_half_q T₀ S₀ η]
    exact (hasDerivAt_p2FormulaS hη (by norm_num)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)] with q' hq'
  exact (probEqS_two hη hq'.1 hq'.2 hS).symm

/-- High-mutation limit: for $T_0 \ge 0$, $p_3(q) \to \frac{1}{2} + \frac{1}{2}\mathrm{erf}((-T_0 -
S_0) / (\sqrt{2}\eta))$ as $q \to (1 / 2)^-$. -/
theorem tendsto_probEqS_three_nhdsLT_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → ℝ} {T₀ S₀ η : ℝ} (hT : 0 ≤ T₀) (hη : 0 < η)
    (hS : HasLaw S (gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P) :
    Tendsto (fun q' ↦ probEqS P S T₀ q' 3) (𝓝[<] (1 / 2))
      (𝓝 (1 / 2 + 1 / 2 * TauCeti.Real.erf ((-T₀ - S₀) / (Real.sqrt 2 * η)))) := by
  let f : ℝ → ℝ := fun q' =>
    1 / 2 + 1 / 2 * TauCeti.Real.erf ((threshS₁_of_T T₀ q' - S₀) / (Real.sqrt 2 * η)) +
      1 / 2 * TauCeti.Real.erf (((-q' * T₀ / (1 - q')) - S₀) / (Real.sqrt 2 * η)) -
      1 / 2 * TauCeti.Real.erf ((threshS₂_of_T T₀ q' - S₀) / (Real.sqrt 2 * η))
  have hS1c : ContinuousAt (threshS₁_of_T T₀) (1 / 2) := by
    rw [show threshS₁_of_T T₀ = fun q' =>
        ((q' - 1) * (T₀ + 1) - 2 * Real.sqrt (T₀ - 2 * q' * T₀)) / q' from
      funext (threshS₁_of_T_def T₀)]
    exact (((continuousAt_id.sub continuousAt_const).mul continuousAt_const).sub
      (continuousAt_const.mul ((continuousAt_const.sub ((continuousAt_const.mul
        continuousAt_id).mul continuousAt_const)).sqrt))).div continuousAt_id (by norm_num)
  have hS2c : ContinuousAt (threshS₂_of_T T₀) (1 / 2) := by
    rw [show threshS₂_of_T T₀ = fun q' =>
        ((q' - 1) * (T₀ + 1) + 2 * Real.sqrt (T₀ - 2 * q' * T₀)) / q' from
      funext (threshS₂_of_T_def T₀)]
    exact (((continuousAt_id.sub continuousAt_const).mul continuousAt_const).add
      (continuousAt_const.mul ((continuousAt_const.sub ((continuousAt_const.mul
        continuousAt_id).mul continuousAt_const)).sqrt))).div continuousAt_id (by norm_num)
  have hmc : ContinuousAt (fun q' : ℝ => -q' * T₀ / (1 - q')) (1 / 2) :=
    (continuousAt_id.neg.mul continuousAt_const).div (continuousAt_const.sub continuousAt_id)
      (by norm_num)
  have hcont : ContinuousAt f (1 / 2) :=
    ((continuousAt_const.add (continuousAt_const.mul (TauCeti.Real.continuous_erf.continuousAt.comp
      ((hS1c.sub (continuousAt_const (y := S₀))).div_const _)))).add (continuousAt_const.mul
      (TauCeti.Real.continuous_erf.continuousAt.comp
        ((hmc.sub (continuousAt_const (y := S₀))).div_const _)))).sub
      (continuousAt_const.mul (TauCeti.Real.continuous_erf.continuousAt.comp
        ((hS2c.sub (continuousAt_const (y := S₀))).div_const _)))
  have hf : f (1 / 2) = 1 / 2 + 1 / 2 * TauCeti.Real.erf ((-T₀ - S₀) / (Real.sqrt 2 * η)) := by
    have h1 : threshS₁_of_T T₀ (1 / 2) = -T₀ - 1 := by
      rw [threshS₁_of_T_def, show T₀ - 2 * (1 / 2) * T₀ = 0 by ring, Real.sqrt_zero]; ring
    have h2 : threshS₂_of_T T₀ (1 / 2) = -T₀ - 1 := by
      rw [threshS₂_of_T_def, show T₀ - 2 * (1 / 2) * T₀ = 0 by ring, Real.sqrt_zero]; ring
    simp only [f, h1, h2, show -(1 / 2 : ℝ) * T₀ / (1 - 1 / 2) = -T₀ by ring]; ring
  refine (hf ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  have ha : max (1 / 4 : ℝ) (1 / 2 - 1 / (8 * (T₀ + 1))) < 1 / 2 :=
    max_lt (by norm_num) (by linarith [show 0 < 1 / (8 * (T₀ + 1)) by positivity])
  filter_upwards [Ioo_mem_nhdsLT ha] with q' hq'
  have hq0 : 0 < q' := lt_of_le_of_lt (le_trans (by norm_num) (le_max_left _ _)) hq'.1
  have h12q : 0 < 1 - 2 * q' := by linarith [hq'.2]
  have hq_lb : 1 / 2 - 1 / (8 * (T₀ + 1)) < q' := lt_of_le_of_lt (le_max_right _ _) hq'.1
  have h12q_ub : 1 - 2 * q' < 1 / (4 * (T₀ + 1)) := by
    have heq : 1 - 2 * (1 / 2 - 1 / (8 * (T₀ + 1))) = 1 / (4 * (T₀ + 1)) := by
      have : 0 < T₀ + 1 := by positivity
      field_simp; ring
    linarith
  have hT_lt : T₀ < (1 - q') ^ 2 / (1 - 2 * q') := by
    refine (lt_div_iff₀ h12q).2 ?_
    have h1 : T₀ * (1 - 2 * q') ≤ (T₀ + 1) * (1 - 2 * q') :=
      mul_le_mul_of_nonneg_right (by linarith) h12q.le
    have h2 : (T₀ + 1) * (1 - 2 * q') < (T₀ + 1) * (1 / (4 * (T₀ + 1))) :=
      mul_lt_mul_of_pos_left h12q_ub (by positivity)
    have h3 : (T₀ + 1) * (1 / (4 * (T₀ + 1))) = 1 / 4 := by field_simp
    nlinarith [hq'.2]
  rw [probEqS_three_eq_p3FormulaS hη hT hq0 hq'.2 hS, p3FormulaS_def,
    ite_eq_right_iff.mpr fun h => absurd h (not_le.2 hq0),
    ite_eq_right_iff.mpr fun h => absurd h (not_le.2 hq'.2),
    ite_eq_right_iff.mpr fun h => absurd h (not_lt.2 hT_lt.le)]

end QualitativeProperties

/-! ### Example 2: Specific Dilemma Evaluations and Dominance of $p_2$ -/

section ExampleTwo

private theorem probEqS_two_gt_half_of_nonneg_of_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {S : Ω → ℝ} {T₀ S₀ η q : ℝ} (hT : 0 ≤ T₀) (hS0 : 0 < S₀)
    (hη : 0 < η) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hS : ProbabilityTheory.HasLaw S
      (ProbabilityTheory.gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P) :
    1 / 2 < probEqS P S T₀ q 2 := by
  rw [probEqS_two hη hq0 hq1 hS, p2FormulaS_eq_halfSubHalfErf]
  refine halfSubHalfErf_gt_half_of_neg (div_neg_of_neg_of_pos ?_ (mul_pos (Real.sqrt_pos.2 two_pos)
    hη))
  have : -q * T₀ / (1 - q) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (by linarith) hT) (by linarith)
  linarith

/-- In the Snow-Drift game, $p_2 > 1 / 2$ for all $0 < q < 1 / 2$ and $\eta > 0$. -/
theorem probEqS_two_gt_half_of_sd {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {S : Ω → ℝ} {T₀ S₀ η q : ℝ}
    (hsd : IsSnowDrift T₀ S₀) (hη : 0 < η) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hS : ProbabilityTheory.HasLaw S
      (ProbabilityTheory.gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P) :
    1 / 2 < probEqS P S T₀ q 2 :=
  probEqS_two_gt_half_of_nonneg_of_pos (isSnowDrift_T_pos hsd).le (isSnowDrift_S_pos hsd)
    hη hq0 hq1 hS

/-- In the Harmony game, $p_2 > 1 / 2$ for all $0 < q < 1 / 2$ and $\eta > 0$. -/
theorem probEqS_two_gt_half_of_h {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {S : Ω → ℝ} {T₀ S₀ η q : ℝ}
    (hh : IsHarmony T₀ S₀) (hη : 0 < η) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hS : ProbabilityTheory.HasLaw S
      (ProbabilityTheory.gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P) :
    1 / 2 < probEqS P S T₀ q 2 :=
  probEqS_two_gt_half_of_nonneg_of_pos (isHarmony_T_nonneg hh) (isHarmony_S_pos hh) hη hq0 hq1 hS

private theorem example2_bounds_aux {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {S : Ω → ℝ} {T₀ S₀ q a b lo hi : ℝ} (hT : 0 < T₀) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hS : ProbabilityTheory.HasLaw S
      (ProbabilityTheory.gaussianReal S₀ ⟨1 ^ 2, sq_nonneg 1⟩) P)
    (heq1 : -S₀ / (Real.sqrt 2 * 1) = a) (heq2 : (-T₀ - S₀) / (Real.sqrt 2 * 1) = b)
    (hlo : lo < halfSubHalfErf a) (hhi : halfSubHalfErf b < hi) :
    (1 / 2 - 1 / 2 * TauCeti.Real.erf a < probEqS P S T₀ q 2 ∧
        probEqS P S T₀ q 2 < 1 / 2 - 1 / 2 * TauCeti.Real.erf b) ∧
      (lo < probEqS P S T₀ q 2 ∧ probEqS P S T₀ q 2 < hi) := by
  have hb := probEqS_two_bounds_of_pos hT (by norm_num : (0 : ℝ) < 1) hq0 hq1 hS
  rw [heq1, heq2] at hb; rw [halfSubHalfErf_def] at hlo hhi
  exact ⟨hb, by linarith [hb.1], by linarith [hb.2]⟩

/-- Benchmark Snow-Drift parameter values $T_0 = 3 / 2$, $S_0 = 1 / 2$ satisfy `IsSnowDrift`. -/
theorem example2_sd_params : IsSnowDrift (3 / 2) (1 / 2) := by rw [isSnowDrift_iff]; norm_num

/-- Benchmark Snow-Drift evaluation ($T_0 = 3 / 2$, $S_0 = 1 / 2$, $\eta = 1$): exact error-function
endpoint bounds and 3-decimal numerical enclosure $0.691 < p_2 < 0.978$. -/
theorem example2_sd_bounds {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {S : Ω → ℝ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hS : ProbabilityTheory.HasLaw S
      (ProbabilityTheory.gaussianReal (1 / 2) ⟨1 ^ 2, sq_nonneg 1⟩) P) :
    (1 / 2 - 1 / 2 * TauCeti.Real.erf (-(1 / 2) / Real.sqrt 2) < probEqS P S (3 / 2) q 2 ∧
        probEqS P S (3 / 2) q 2 < 1 / 2 - 1 / 2 * TauCeti.Real.erf (-2 / Real.sqrt 2)) ∧
      ((691 : ℝ) / 1000 < probEqS P S (3 / 2) q 2 ∧
        probEqS P S (3 / 2) q 2 < (978 : ℝ) / 1000) :=
  example2_bounds_aux (by norm_num) hq0 hq1 hS (by ring) (by ring)
    halfSubHalfErf_neg_half_div_sqrt_two_bounds.1 halfSubHalfErf_neg_two_div_sqrt_two_bounds.2

/-- Benchmark Prisoner's Dilemma parameter values $T_0 = 3 / 2$, $S_0 = -1 / 2$ satisfy
`IsPrisonersDilemma`. -/
theorem example2_pd_params : IsPrisonersDilemma (3 / 2) (-(1 / 2)) := by
  rw [isPrisonersDilemma_iff]; norm_num

/-- Benchmark Prisoner's Dilemma evaluation ($T_0 = 3 / 2$, $S_0 = -1 / 2$, $\eta = 1$): exact
error-function endpoint bounds and 3-decimal numerical enclosure $0.308 < p_2 < 0.842$. -/
theorem example2_pd_bounds {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {S : Ω → ℝ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hS : ProbabilityTheory.HasLaw S
      (ProbabilityTheory.gaussianReal (-(1 / 2)) ⟨1 ^ 2, sq_nonneg 1⟩) P) :
    (1 / 2 - 1 / 2 * TauCeti.Real.erf ((1 / 2) / Real.sqrt 2) < probEqS P S (3 / 2) q 2 ∧
        probEqS P S (3 / 2) q 2 < 1 / 2 - 1 / 2 * TauCeti.Real.erf (-1 / Real.sqrt 2)) ∧
      ((308 : ℝ) / 1000 < probEqS P S (3 / 2) q 2 ∧
        probEqS P S (3 / 2) q 2 < (842 : ℝ) / 1000) :=
  example2_bounds_aux (by norm_num) hq0 hq1 hS (by ring) (by ring)
    halfSubHalfErf_half_div_sqrt_two_bounds.1 halfSubHalfErf_neg_one_div_sqrt_two_bounds.2

/-- Benchmark Stag Hunt parameter values $T_0 = 1 / 2$, $S_0 = -1 / 2$ satisfy `IsStagHunt`. -/
theorem example2_sh_params : IsStagHunt (1 / 2) (-(1 / 2)) := by rw [isStagHunt_iff]; norm_num

/-- Benchmark Stag Hunt evaluation ($T_0 = 1 / 2$, $S_0 = -1 / 2$, $\eta = 1$): exact
error-function endpoint bounds and numerical enclosure $0.308 < p_2 < 1 / 2$. -/
theorem example2_sh_bounds {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {S : Ω → ℝ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hS : ProbabilityTheory.HasLaw S
      (ProbabilityTheory.gaussianReal (-(1 / 2)) ⟨1 ^ 2, sq_nonneg 1⟩) P) :
    (1 / 2 - 1 / 2 * TauCeti.Real.erf ((1 / 2) / Real.sqrt 2) < probEqS P S (1 / 2) q 2 ∧
        probEqS P S (1 / 2) q 2 < 1 / 2) ∧
      ((308 : ℝ) / 1000 < probEqS P S (1 / 2) q 2 ∧ probEqS P S (1 / 2) q 2 < 1 / 2) := by
  have hb := probEqS_two_bounds_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hq0 hq1 hS
  rw [show -(-(1 / 2 : ℝ)) / (Real.sqrt 2 * 1) = (1 / 2) / Real.sqrt 2 by ring,
    show (-(1 / 2 : ℝ) - -(1 / 2)) / (Real.sqrt 2 * 1) = 0 by ring, TauCeti.Real.erf_zero] at hb
  have h1 := halfSubHalfErf_half_div_sqrt_two_bounds; rw [halfSubHalfErf_def] at h1
  exact ⟨⟨hb.1, by linarith [hb.2]⟩, by linarith [hb.1, h1.1], by linarith [hb.2]⟩

/-- Benchmark Harmony parameter values $T_0 = 1 / 2$, $S_0 = 1 / 2$ satisfy `IsHarmony`. -/
theorem example2_h_params : IsHarmony (1 / 2) (1 / 2) := by rw [isHarmony_iff]; norm_num

/-- Benchmark Harmony evaluation ($T_0 = 1 / 2$, $S_0 = 1 / 2$, $\eta = 1$): exact error-function
endpoint bounds and 3-decimal numerical enclosure $0.691 < p_2 < 0.842$. -/
theorem example2_h_bounds {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {S : Ω → ℝ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hS : ProbabilityTheory.HasLaw S
      (ProbabilityTheory.gaussianReal (1 / 2) ⟨1 ^ 2, sq_nonneg 1⟩) P) :
    (1 / 2 - 1 / 2 * TauCeti.Real.erf (-(1 / 2) / Real.sqrt 2) < probEqS P S (1 / 2) q 2 ∧
        probEqS P S (1 / 2) q 2 < 1 / 2 - 1 / 2 * TauCeti.Real.erf (-1 / Real.sqrt 2)) ∧
      ((691 : ℝ) / 1000 < probEqS P S (1 / 2) q 2 ∧
        probEqS P S (1 / 2) q 2 < (842 : ℝ) / 1000) :=
  example2_bounds_aux (by norm_num) hq0 hq1 hS (by ring) (by ring)
    halfSubHalfErf_neg_half_div_sqrt_two_bounds.1 halfSubHalfErf_neg_one_div_sqrt_two_bounds.2

end ExampleTwo

section NonVacuityWitnesses

private theorem hasLaw_id_gaussianReal (S₀ η : ℝ) :
    HasLaw (id : ℝ → ℝ) (gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩)
      (gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) :=
  ⟨aemeasurable_id, Measure.map_id⟩

/-- Concrete Gaussian witnesses on `ℝ` realizing PD, SD, SH, and H with $0 < q < 1 / 2$,
$\eta > 0$. -/
theorem exists_randomS_dilemma_witnesses :
    (∃ T₀ S₀ η q : ℝ, 0 < η ∧ 0 < q ∧ q < 1 / 2 ∧ IsPrisonersDilemma T₀ S₀ ∧
      let P := gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩
      probEqS P id T₀ q 2 = p2FormulaS T₀ S₀ η q ∧
        probEqS P id T₀ q 3 = p3FormulaS T₀ S₀ η q) ∧
    (∃ T₀ S₀ η q : ℝ, 0 < η ∧ 0 < q ∧ q < 1 / 2 ∧ IsSnowDrift T₀ S₀ ∧
      let P := gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩
      probEqS P id T₀ q 2 = p2FormulaS T₀ S₀ η q ∧ 1 / 2 < probEqS P id T₀ q 2) ∧
    (∃ T₀ S₀ η q : ℝ, 0 < η ∧ 0 < q ∧ q < 1 / 2 ∧ IsStagHunt T₀ S₀ ∧
      let P := gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩
      probEqS P id T₀ q 2 = p2FormulaS T₀ S₀ η q ∧
        probEqS P id T₀ q 3 = p3FormulaS T₀ S₀ η q) ∧
    (∃ T₀ S₀ η q : ℝ, 0 < η ∧ 0 < q ∧ q < 1 / 2 ∧ IsHarmony T₀ S₀ ∧
      let P := gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩
      probEqS P id T₀ q 2 = p2FormulaS T₀ S₀ η q ∧ 1 / 2 < probEqS P id T₀ q 2) := by
  have hl := hasLaw_id_gaussianReal
  exact ⟨⟨3 / 2, -(1 / 2), 1, 1 / 4, by norm_num, by norm_num, by norm_num, example2_pd_params,
      probEqS_two (by norm_num) (by norm_num) (by norm_num) (hl _ _),
      probEqS_three_eq_p3FormulaS (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hl _ _)⟩,
    ⟨3 / 2, 1 / 2, 1, 1 / 4, by norm_num, by norm_num, by norm_num, example2_sd_params,
      probEqS_two (by norm_num) (by norm_num) (by norm_num) (hl _ _),
      probEqS_two_gt_half_of_sd example2_sd_params (by norm_num) (by norm_num) (by norm_num)
        (hl _ _)⟩,
    ⟨1 / 2, -(1 / 2), 1, 1 / 4, by norm_num, by norm_num, by norm_num, example2_sh_params,
      probEqS_two (by norm_num) (by norm_num) (by norm_num) (hl _ _),
      probEqS_three_eq_p3FormulaS (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hl _ _)⟩,
    ⟨1 / 2, 1 / 2, 1, 1 / 4, by norm_num, by norm_num, by norm_num, example2_h_params,
      probEqS_two (by norm_num) (by norm_num) (by norm_num) (hl _ _),
      probEqS_two_gt_half_of_h example2_h_params (by norm_num) (by norm_num) (by norm_num)
        (hl _ _)⟩⟩

/-- Concrete Gaussian witnesses on `ℝ` realizing all three threshold regimes of `p3FormulaS`. -/
theorem exists_randomS_p3_branches_witnesses :
    (∃ T₀ S₀ η q : ℝ, 0 < η ∧ 0 < q ∧ q < 1 / 2 ∧ T₀ > (1 - q) ^ 2 / (1 - 2 * q) ∧
      probEqS (gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) id T₀ q 3 = p3FormulaS T₀ S₀ η q) ∧
    (∃ T₀ S₀ η q : ℝ, 0 < η ∧ 0 ≤ T₀ ∧ 0 < q ∧ q < 1 / 2 ∧ T₀ < (1 - q) ^ 2 / (1 - 2 * q) ∧
      probEqS (gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) id T₀ q 3 = p3FormulaS T₀ S₀ η q) ∧
    (∃ T₀ S₀ η q : ℝ, 0 < η ∧ 0 ≤ T₀ ∧ 0 < q ∧ q < 1 / 2 ∧ T₀ = (1 - q) ^ 2 / (1 - 2 * q) ∧
      probEqS (gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) id T₀ q 3 = p3FormulaS T₀ S₀ η q) := by
  have hl := hasLaw_id_gaussianReal
  exact ⟨⟨2, -(1 / 2), 1, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num,
      probEqS_three_eq_p3FormulaS (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hl _ _)⟩,
    ⟨1 / 2, -(1 / 2), 1, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      probEqS_three_eq_p3FormulaS (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hl _ _)⟩,
    ⟨9 / 8, -(1 / 2), 1, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      probEqS_three_eq_p3FormulaS (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hl _ _)⟩⟩

end NonVacuityWitnesses

end Papers.arxiv_2303_16558
