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

public import Papers.arxiv_2303_16558.Dynamics
public import Papers.arxiv_2303_16558.GaussianErf

import Mathlib.Tactic

/-!
# Thresholds and Equilibrium Probabilities for Random Temptation Payoff $T$

This module formalizes the equilibrium-count probability definitions, closed-form Gaussian
error-function formulas `p2FormulaT` and `p3FormulaT`, algebraic threshold comparisons in $T$,
critical mutation thresholds $q_1(S)$ and $q_2(S)$, measurability of equilibrium-count loci, and
interior ($0 < q < 1 / 2$) equilibrium probability formulas when $T \sim \mathcal{N}(T_0, \sigma^2)$
with $\sigma > 0$ and deterministic sucker payoff $S$.

## Main declarations

* `Papers.«arxiv-2303.16558».probEqT`, `Papers.«arxiv-2303.16558».p2FormulaT`,
  `Papers.«arxiv-2303.16558».p3FormulaT`: equilibrium-count probability and closed-form Gaussian
  formulas in `TauCeti.Real.erf`.
* `Papers.«arxiv-2303.16558».coeffC_pos_iff_threshT₃_lt`,
  `Papers.«arxiv-2303.16558».threshT₂_le_threshT₃_of_le_threshS₂`,
  `Papers.«arxiv-2303.16558».threshT₁_lt_sumThresh_and_lt_threshT₂`: algebraic threshold
  comparisons in $T$ and discriminant nonnegativity/positivity conditions.
* `Papers.«arxiv-2303.16558».setOf_equilibriumCount_eq_three_of_gt_threshS₂`,
  `Papers.«arxiv-2303.16558».setOf_equilibriumCount_eq_three_of_eq_threshS₂`,
  `Papers.«arxiv-2303.16558».setOf_equilibriumCount_eq_three_of_between_threshS₁_threshS₂`,
  `Papers.«arxiv-2303.16558».setOf_equilibriumCount_eq_three_of_le_threshS₁`: exact
  characterizations of the three-equilibrium locus in Cases (C1)–(C4).
* `Papers.«arxiv-2303.16558».critQ₁`, `Papers.«arxiv-2303.16558».critQ₂`,
  `Papers.«arxiv-2303.16558».existsUnique_critQ₁`,
  `Papers.«arxiv-2303.16558».existsUnique_critQ₂`,
  `Papers.«arxiv-2303.16558».critQ₁_lt_critQ₂`: critical mutation thresholds $q_1(S)$ and $q_2(S)$
  for $S < 0$.
* `Papers.«arxiv-2303.16558».probEqT_two`, `Papers.«arxiv-2303.16558».probEqT_three_eq_p3FormulaT`,
  `Papers.«arxiv-2303.16558».probEqT_three_piecewise_critQ`,
  `Papers.«arxiv-2303.16558».probEqT_sum_eq_one`,
  `Papers.«arxiv-2303.16558».probEqT_one_eq`: closed-form interior Gaussian probabilities $p_1, p_2,
  p_3$ across all four social dilemmas.

## Source correspondence

* `main3AMC.tex`, Section 2.3 (Theorem 1, lines 142–158): interior Gaussian probability formulas.
* `main3AMC.tex`, Section 3.1 (Eqs. (9)–(11), lines 260–290): algebraic threshold inequalities and
  discriminant factorization in $T$.
* `main3AMC.tex`, Section 3.2 (Eq. (12), lines 291–316): critical mutation thresholds and
  equilibrium-count probability evaluations.
* `main3AMC.tex`, Section 3.3 (Cases (C1)–(C4), lines 390–461): piecewise three-equilibrium loci
  and error-function probability formulas.
-/

public section

namespace Papers.arxiv_2303_16558

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### Core probability definitions and closed-form formulas -/

/-- Probability that the two-strategy replicator-mutator dynamics with random temptation payoff
`T`, deterministic sucker payoff `S`, and mutation rate `q` has exactly `k` equilibria. -/
@[expose] noncomputable def probEqT {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : Ω → ℝ) (S q : ℝ) (k : ℕ) : ℝ :=
  P.real {ω | equilibriumCount (socialDilemmaMatrix (T ω) S) (twoStrategyMutation q) = k}

/-- Unfolding lemma for `probEqT`. -/
theorem probEqT_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : Ω → ℝ) (S q : ℝ) (k : ℕ) :
    probEqT P T S q k =
      P.real {ω | equilibriumCount (socialDilemmaMatrix (T ω) S) (twoStrategyMutation q) = k} := rfl

/-- Closed-form Gaussian error-function formula for `p₂` when `T ∼ N(T₀, σ²)`, guarded at
`q ≤ 0`. -/
@[expose] noncomputable def p2FormulaT (T₀ σ S q : ℝ) : ℝ :=
  if q ≤ 0 then
    if 0 < S then 1 / 2 + 1 / 2 * TauCeti.Real.erf ((1 - T₀) / (σ * Real.sqrt 2))
    else if S < 0 then 1 / 2 - 1 / 2 * TauCeti.Real.erf ((1 - T₀) / (σ * Real.sqrt 2))
    else 1
  else 1 / 2 - 1 / 2 * TauCeti.Real.erf ((threshT₃ S q - T₀) / (σ * Real.sqrt 2))

/-- Unfolding lemma for `p2FormulaT`. -/
theorem p2FormulaT_def (T₀ σ S q : ℝ) :
    p2FormulaT T₀ σ S q =
      if q ≤ 0 then
        if 0 < S then 1 / 2 + 1 / 2 * TauCeti.Real.erf ((1 - T₀) / (σ * Real.sqrt 2))
        else if S < 0 then 1 / 2 - 1 / 2 * TauCeti.Real.erf ((1 - T₀) / (σ * Real.sqrt 2))
        else 1
      else 1 / 2 - 1 / 2 * TauCeti.Real.erf ((threshT₃ S q - T₀) / (σ * Real.sqrt 2)) := rfl

/-- Expresses `p2FormulaT` via `halfSubHalfErf` for `q > 0`. -/
theorem p2FormulaT_eq_halfSubHalfErf (T₀ σ S : ℝ) {q : ℝ} (hq : 0 < q) :
    p2FormulaT T₀ σ S q = halfSubHalfErf ((threshT₃ S q - T₀) / (σ * Real.sqrt 2)) := by
  rw [p2FormulaT_def, ite_eq_right_iff.mpr fun h => absurd h (not_le.2 hq), halfSubHalfErf_def]

/-- Piecewise Gaussian error-function formula for `p₃` when `T ∼ N(T₀, σ²)`, guarded at `q ≤ 0`
and `1 / 2 ≤ q`. -/
@[expose] noncomputable def p3FormulaT (T₀ σ S q : ℝ) : ℝ :=
  if q ≤ 0 then
    if 0 < S then 1 / 2 - 1 / 2 * TauCeti.Real.erf ((1 - T₀) / (σ * Real.sqrt 2))
    else if S < 0 then 1 / 2 + 1 / 2 * TauCeti.Real.erf ((1 - T₀) / (σ * Real.sqrt 2))
    else 0
  else if 1 / 2 ≤ q then 1 / 2 * (1 + TauCeti.Real.erf ((-S - T₀) / (σ * Real.sqrt 2)))
  else if S ≤ threshS₁ q then
    1 / 2 * (1 + TauCeti.Real.erf ((threshT₁ S q - T₀) / (σ * Real.sqrt 2)))
  else if S < threshS₂ q then
    1 / 2 * (1 + TauCeti.Real.erf ((threshT₁ S q - T₀) / (σ * Real.sqrt 2)) +
      TauCeti.Real.erf ((threshT₃ S q - T₀) / (σ * Real.sqrt 2)) -
      TauCeti.Real.erf ((threshT₂ S q - T₀) / (σ * Real.sqrt 2)))
  else 1 / 2 * (1 + TauCeti.Real.erf ((threshT₃ S q - T₀) / (σ * Real.sqrt 2)))

/-- Unfolding lemma for `p3FormulaT`. -/
theorem p3FormulaT_def (T₀ σ S q : ℝ) :
    p3FormulaT T₀ σ S q =
      if q ≤ 0 then
        if 0 < S then 1 / 2 - 1 / 2 * TauCeti.Real.erf ((1 - T₀) / (σ * Real.sqrt 2))
        else if S < 0 then 1 / 2 + 1 / 2 * TauCeti.Real.erf ((1 - T₀) / (σ * Real.sqrt 2))
        else 0
      else if 1 / 2 ≤ q then 1 / 2 * (1 + TauCeti.Real.erf ((-S - T₀) / (σ * Real.sqrt 2)))
      else if S ≤ threshS₁ q then
        1 / 2 * (1 + TauCeti.Real.erf ((threshT₁ S q - T₀) / (σ * Real.sqrt 2)))
      else if S < threshS₂ q then
        1 / 2 * (1 + TauCeti.Real.erf ((threshT₁ S q - T₀) / (σ * Real.sqrt 2)) +
          TauCeti.Real.erf ((threshT₃ S q - T₀) / (σ * Real.sqrt 2)) -
          TauCeti.Real.erf ((threshT₂ S q - T₀) / (σ * Real.sqrt 2)))
      else 1 / 2 * (1 + TauCeti.Real.erf ((threshT₃ S q - T₀) / (σ * Real.sqrt 2))) := rfl

/-! ### Algebraic threshold comparisons and three-equilibrium locus -/

private lemma coeffC_eq_mul_sub_threshT₃ (T S : ℝ) {q : ℝ} (hq : q ≠ 0) :
    coeffC T S q = q * (T - threshT₃ S q) := by
  rw [coeffC_def, threshT₃_def]; field_simp; ring

/-- For `q > 0`, `coeffC T S q > 0` if and only if `threshT₃ S q < T`. -/
theorem coeffC_pos_iff_threshT₃_lt (T S : ℝ) {q : ℝ} (hq0 : 0 < q) :
    coeffC T S q > 0 ↔ threshT₃ S q < T := by
  rw [coeffC_eq_mul_sub_threshT₃ T S hq0.ne', gt_iff_lt, mul_pos_iff_of_pos_left hq0, sub_pos]

/-- For `q > 0`, `coeffC T S q = 0` if and only if `T = threshT₃ S q`. -/
theorem coeffC_eq_zero_iff_eq_threshT₃ (T S : ℝ) {q : ℝ} (hq0 : 0 < q) :
    coeffC T S q = 0 ↔ T = threshT₃ S q := by
  rw [coeffC_eq_mul_sub_threshT₃ T S hq0.ne', mul_eq_zero, or_iff_right hq0.ne', sub_eq_zero]

/-- For `q > 0`, `coeffC T S q < 0` if and only if `T < threshT₃ S q`. -/
theorem coeffC_neg_iff_lt_threshT₃ (T S : ℝ) {q : ℝ} (hq0 : 0 < q) :
    coeffC T S q < 0 ↔ T < threshT₃ S q := by
  rw [coeffC_eq_mul_sub_threshT₃ T S hq0.ne']
  exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩

private lemma neg_q_sub_coeffA_add_coeffC_eq (T S : ℝ) {q : ℝ} (hq1 : q < 1 / 2) :
    -q - coeffA T S + coeffC T S q = (1 - q) * ((1 - (S + 1) * q) / (1 - q) - T) := by
  have h1q : 1 - q ≠ 0 := by linarith
  rw [coeffA_def, coeffC_def]; field_simp; ring

/-- For `q < 1 / 2`, `-q - coeffA T S + coeffC T S q > 0` if and only if
`T < (1 - (S + 1) * q) / (1 - q)`. -/
theorem neg_q_sub_coeffA_add_coeffC_pos_iff (T S : ℝ) {q : ℝ} (hq1 : q < 1 / 2) :
    -q - coeffA T S + coeffC T S q > 0 ↔ T < (1 - (S + 1) * q) / (1 - q) := by
  rw [neg_q_sub_coeffA_add_coeffC_eq T S hq1, gt_iff_lt,
    mul_pos_iff_of_pos_left (by linarith), sub_pos]

private lemma sumThresh_sub_threshT₃_eq (S : ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    (1 - (S + 1) * q) / (1 - q) - threshT₃ S q =
      (1 - 2 * q) * (S - threshS₁ q) / (q * (1 - q)) := by
  have hq : q ≠ 0 := hq0.ne'
  have h1q : 1 - q ≠ 0 := by linarith
  have h2q : 1 - q * 2 ≠ 0 := by linarith
  rw [threshT₃_def, threshS₁_def]; field_simp; ring

/-- For `0 < q < 1 / 2`, `threshT₃ S q < (1 - (S + 1) * q) / (1 - q)` if and only if
`threshS₁ q < S`. -/
theorem threshT₃_lt_sumThresh_iff (S : ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    threshT₃ S q < (1 - (S + 1) * q) / (1 - q) ↔ threshS₁ q < S := by
  rw [← sub_pos, sumThresh_sub_threshT₃_eq S hq0 hq1,
    div_pos_iff_of_pos_right (mul_pos hq0 (by linarith)),
    mul_pos_iff_of_pos_left (by linarith), sub_pos]

/-- For `0 < q < 1 / 2`, `threshT₃ S q = (1 - (S + 1) * q) / (1 - q)` if and only if
`S = threshS₁ q`. -/
theorem threshT₃_eq_sumThresh_iff (S : ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    threshT₃ S q = (1 - (S + 1) * q) / (1 - q) ↔ S = threshS₁ q := by
  rw [eq_comm, ← sub_eq_zero, sumThresh_sub_threshT₃_eq S hq0 hq1, div_eq_zero_iff,
    or_iff_left (mul_ne_zero hq0.ne' (by linarith)), mul_eq_zero,
    or_iff_right (by linarith), sub_eq_zero]

/-- For `0 < q < 1 / 2`, `(1 - (S + 1) * q) / (1 - q) < threshT₃ S q` if and only if
`S < threshS₁ q`. -/
theorem sumThresh_lt_threshT₃_iff (S : ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    (1 - (S + 1) * q) / (1 - q) < threshT₃ S q ↔ S < threshS₁ q := by
  have hdiff : threshT₃ S q - (1 - (S + 1) * q) / (1 - q) =
      (1 - 2 * q) * (threshS₁ q - S) / (q * (1 - q)) := by
    linear_combination -sumThresh_sub_threshT₃_eq S hq0 hq1
  rw [← sub_pos, hdiff, div_pos_iff_of_pos_right (mul_pos hq0 (by linarith)),
    mul_pos_iff_of_pos_left (by linarith), sub_pos]

private lemma discrimT_eq_mul_sub_threshS₂ (S : ℝ) {q : ℝ} (hq1 : q < 1 / 2) :
    2 * q ^ 3 - q ^ 2 - (2 * q ^ 3 - 3 * q ^ 2 + q) * S =
      q * (1 - 2 * q) * (1 - q) * (threshS₂ q - S) := by
  have hq : q - 1 ≠ 0 := by linarith
  rw [threshS₂_def]; field_simp; ring

/-- Nonnegativity of the `T`-discriminant polynomial when `0 < q < 1 / 2` and `S ≤ threshS₂ q`. -/
theorem discrimT_nonneg_of_le_threshS₂ {S q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hS : S ≤ threshS₂ q) : 0 ≤ 2 * q ^ 3 - q ^ 2 - (2 * q ^ 3 - 3 * q ^ 2 + q) * S := by
  rw [discrimT_eq_mul_sub_threshS₂ S hq1]
  exact mul_nonneg (mul_nonneg (mul_nonneg hq0.le (by linarith)) (by linarith)) (sub_nonneg.2 hS)

/-- Strict positivity of the `T`-discriminant polynomial when `0 < q < 1 / 2` and
`S < threshS₂ q`. -/
theorem discrimT_pos_of_lt_threshS₂ {S q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hS : S < threshS₂ q) : 0 < 2 * q ^ 3 - q ^ 2 - (2 * q ^ 3 - 3 * q ^ 2 + q) * S := by
  rw [discrimT_eq_mul_sub_threshS₂ S hq1]
  exact mul_pos (mul_pos (mul_pos hq0 (by linarith)) (by linarith)) (sub_pos.2 hS)

/-- Strict positivity of `reducedDiscrim T S q` for all `T` when `0 < q < 1 / 2` and
`threshS₂ q < S`. -/
theorem reducedDiscrim_pos_of_gt_threshS₂ {S q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hS : threshS₂ q < S) (T : ℝ) : 0 < reducedDiscrim T S q := by
  have hD : 2 * q ^ 3 - q ^ 2 - (2 * q ^ 3 - 3 * q ^ 2 + q) * S < 0 := by
    rw [discrimT_eq_mul_sub_threshS₂ S hq1]
    exact mul_neg_of_pos_of_neg (mul_pos (mul_pos hq0 (by linarith)) (by linarith)) (sub_neg.2 hS)
  have hid : (1 - q) ^ 2 * reducedDiscrim T S q =
      ((1 - q) ^ 2 * T + ((q - q ^ 2) * S + q ^ 2 + 2 * q - 1)) ^ 2 -
        4 * (2 * q ^ 3 - q ^ 2 - (2 * q ^ 3 - 3 * q ^ 2 + q) * S) := by
    rw [reducedDiscrim_eq_quadratic_T]; ring
  exact pos_of_mul_pos_right (by nlinarith [sq_nonneg ((1 - q) ^ 2 * T + ((q - q ^ 2) * S +
    q ^ 2 + 2 * q - 1))]) (sq_nonneg (1 - q))

private lemma threshT₃_sub_prod_and_sum {S q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hS : S ≤ threshS₂ q) :
    (threshT₃ S q - threshT₁ S q) * (threshT₃ S q - threshT₂ S q) =
      ((1 - 2 * q) * (S - threshS₁ q) / (q * (1 - q))) ^ 2 ∧
      0 < (threshT₃ S q - threshT₁ S q) + (threshT₃ S q - threshT₂ S q) := by
  have h1q : 0 < 1 - q := by linarith
  have h2q : 0 < 1 - 2 * q := by linarith
  have hq' : q ≠ 0 := hq0.ne'
  have h1q' : 1 - q ≠ 0 := h1q.ne'
  have h2q' : 1 - 2 * q ≠ 0 := h2q.ne'
  have hq1' : q - 1 ≠ 0 := by linarith
  have hfac := reducedDiscrim_eq_mul_sub_threshT (S := S) (q := q) (by linarith)
    (discrimT_nonneg_of_le_threshS₂ hq0 hq1 hS) (threshT₃ S q)
  have hC : coeffC (threshT₃ S q) S q = 0 := (coeffC_eq_zero_iff_eq_threshT₃ _ S hq0).2 rfl
  have hB : -q - coeffA (threshT₃ S q) S + coeffC (threshT₃ S q) S q =
      (1 - 2 * q) * (S - threshS₁ q) / q := by
    rw [neg_q_sub_coeffA_add_coeffC_eq _ S hq1, sumThresh_sub_threshT₃_eq S hq0 hq1]; field_simp
  have hdisc : reducedDiscrim (threshT₃ S q) S q = ((1 - 2 * q) * (S - threshS₁ q) / q) ^ 2 := by
    rw [reducedDiscrim_def, hB, hC]; ring
  refine ⟨mul_left_cancel₀ (pow_ne_zero 2 h1q') ?_, ?_⟩
  · calc (1 - q) ^ 2 * ((threshT₃ S q - threshT₁ S q) * (threshT₃ S q - threshT₂ S q))
        = reducedDiscrim (threshT₃ S q) S q := by linear_combination -hfac
      _ = (1 - q) ^ 2 * (((1 - 2 * q) * (S - threshS₁ q) / (q * (1 - q))) ^ 2) := by
          rw [hdisc]; field_simp
  · have hst : threshS₂ q - threshS₁ q = q ^ 3 / ((1 - q) * (1 - 2 * q)) := by
      rw [threshS₂_def, threshS₁_def, div_sub_div _ _ hq1' h2q',
        div_eq_div_iff (mul_ne_zero hq1' h2q') (mul_ne_zero h1q' h2q')]
      ring
    have hmul := mul_le_mul_of_nonneg_left
      (show S - threshS₁ q ≤ q ^ 3 / ((1 - q) * (1 - 2 * q)) by linarith)
      (mul_nonneg h1q.le h2q.le)
    rw [mul_div_cancel₀ _ (mul_ne_zero h1q' h2q')] at hmul
    have hnum : 0 < 2 * q ^ 3 - (1 - q) * (1 - 2 * q) * (S - threshS₁ q) := by
      nlinarith [pow_pos hq0 3]
    have hid : (threshT₃ S q - threshT₁ S q) + (threshT₃ S q - threshT₂ S q) =
        2 * (2 * q ^ 3 - (1 - q) * (1 - 2 * q) * (S - threshS₁ q)) / (q * (1 - q) ^ 2) := by
      rw [threshT₃_def, threshT₁_def, threshT₂_def, threshS₁_def]
      have h2q'' : 1 - q * 2 ≠ 0 := by linarith
      field_simp [hq', h1q', hq1', h2q', h2q'']
      ring
    rw [hid]; positivity

/-- Ordering `threshT₂ S q ≤ threshT₃ S q` when `0 < q < 1 / 2` and `S ≤ threshS₂ q`. -/
theorem threshT₂_le_threshT₃_of_le_threshS₂ {S q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hS : S ≤ threshS₂ q) : threshT₂ S q ≤ threshT₃ S q := by
  obtain ⟨hprod, _⟩ := threshT₃_sub_prod_and_sum hq0 hq1 hS
  have hmul : 0 ≤ (threshT₃ S q - threshT₁ S q) * (threshT₃ S q - threshT₂ S q) :=
    hprod ▸ sq_nonneg _
  by_contra hlt; push Not at hlt
  nlinarith [mul_neg_of_pos_of_neg (by linarith [threshT₁_le_threshT₂ S q] :
    0 < threshT₃ S q - threshT₁ S q) (sub_neg.2 hlt)]

/-- Under `0 < q < 1 / 2` and `S ≤ threshS₂ q`, `threshT₂ S q = threshT₃ S q` if and only if
`S = threshS₁ q`. -/
theorem threshT₂_eq_threshT₃_iff {S q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hS : S ≤ threshS₂ q) : threshT₂ S q = threshT₃ S q ↔ S = threshS₁ q := by
  obtain ⟨hprod, _⟩ := threshT₃_sub_prod_and_sum hq0 hq1 hS
  constructor
  · intro heq
    have h0 : ((1 - 2 * q) * (S - threshS₁ q) / (q * (1 - q))) ^ 2 = 0 := by
      rw [← hprod, heq, sub_self, mul_zero]
    rwa [sq_eq_zero_iff, div_eq_zero_iff, or_iff_left (mul_ne_zero hq0.ne' (by linarith)),
      mul_eq_zero, or_iff_right (by linarith), sub_eq_zero] at h0
  · intro hS1
    have hmul0 : (threshT₃ S q - threshT₁ S q) * (threshT₃ S q - threshT₂ S q) = 0 := by
      rw [hprod, hS1, sub_self, mul_zero, zero_div, sq, zero_mul]
    rcases mul_eq_zero.1 hmul0 with h1 | h2
    · linarith [threshT₁_le_threshT₂ S q]
    · exact (sub_eq_zero.1 h2).symm

/-- Strict ordering `threshT₁ S q < threshT₂ S q` when `0 < q < 1 / 2` and `S < threshS₂ q`. -/
theorem threshT₁_lt_threshT₂_of_lt_threshS₂ {S q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hS : S < threshS₂ q) : threshT₁ S q < threshT₂ S q := by
  rw [threshT₁_def, threshT₂_def]
  exact div_lt_div_of_pos_right
    (by linarith [Real.sqrt_pos.2 (discrimT_pos_of_lt_threshS₂ hq0 hq1 hS)])
    (sq_pos_of_pos (by linarith))

/-- Coincidence `threshT₁ S q = threshT₂ S q` when `q < 1 / 2` and `S = threshS₂ q`. -/
theorem threshT₁_eq_threshT₂_of_eq_threshS₂ {S q : ℝ} (hq1 : q < 1 / 2) (hS : S = threshS₂ q) :
    threshT₁ S q = threshT₂ S q := by
  have hD : 2 * q ^ 3 - q ^ 2 - (2 * q ^ 3 - 3 * q ^ 2 + q) * S = 0 := by
    rw [discrimT_eq_mul_sub_threshS₂ S hq1, hS, sub_self, mul_zero]
  rw [threshT₁_def, threshT₂_def, hD, Real.sqrt_zero]; ring

/-- Strict ordering `threshT₁ S q < threshT₃ S q` when `0 < q < 1 / 2` and `S = threshS₂ q`. -/
theorem threshT₁_lt_threshT₃_of_eq_threshS₂ {S q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hS : S = threshS₂ q) : threshT₁ S q < threshT₃ S q := by
  rw [threshT₁_eq_threshT₂_of_eq_threshS₂ hq1 hS]
  exact lt_of_le_of_ne (threshT₂_le_threshT₃_of_le_threshS₂ hq0 hq1 hS.le)
    ((threshT₂_eq_threshT₃_iff hq0 hq1 hS.le).not.2 (hS ▸ ne_of_gt (threshS₁_lt_threshS₂ hq0 hq1)))

/-- Ordering `threshT₁ S q < (1 - (S + 1) * q) / (1 - q) < threshT₂ S q` when `0 < q < 1 / 2`
and `S < threshS₁ q`. -/
theorem threshT₁_lt_sumThresh_and_lt_threshT₂ {S q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hS : S < threshS₁ q) :
    threshT₁ S q < (1 - (S + 1) * q) / (1 - q) ∧
      (1 - (S + 1) * q) / (1 - q) < threshT₂ S q := by
  have h1q : 0 < 1 - q := by linarith
  have hD := discrimT_nonneg_of_le_threshS₂ hq0 hq1 (hS.trans (threshS₁_lt_threshS₂ hq0 hq1)).le
  set Tsum := (1 - (S + 1) * q) / (1 - q)
  have hB : -q - coeffA Tsum S + coeffC Tsum S q = 0 := by
    rw [neg_q_sub_coeffA_add_coeffC_eq Tsum S hq1]; simp [Tsum]
  have hC : coeffC Tsum S q < 0 :=
    (coeffC_neg_iff_lt_threshT₃ Tsum S hq0).2 ((sumThresh_lt_threshT₃_iff S hq0 hq1).2 hS)
  have hdisc_neg : reducedDiscrim Tsum S q < 0 := by
    rw [reducedDiscrim_def, hB]
    nlinarith [mul_neg_of_pos_of_neg (by positivity : (0 : ℝ) < 4 * q) hC]
  rw [reducedDiscrim_eq_mul_sub_threshT (by linarith) hD Tsum] at hdisc_neg
  have hprod_neg : (Tsum - threshT₁ S q) * (Tsum - threshT₂ S q) < 0 := by
    have : (1 - q) ^ 2 * ((Tsum - threshT₁ S q) * (Tsum - threshT₂ S q)) < 0 := by linarith
    exact (mul_neg_iff.1 this).elim (·.2) fun h => absurd (sq_pos_of_pos h1q) (not_lt.2 h.1.le)
  exact (mul_neg_iff.1 hprod_neg).elim (fun ⟨h1, h2⟩ => ⟨sub_pos.1 h1, sub_neg.1 h2⟩)
    fun ⟨_, _⟩ => by linarith [threshT₁_le_threshT₂ S q]

private lemma reducedDiscrim_pos_iff_of_lt_threshS₂ {S q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hS : S < threshS₂ q) (T : ℝ) :
    0 < reducedDiscrim T S q ↔ T < threshT₁ S q ∨ threshT₂ S q < T := by
  have h12 := threshT₁_lt_threshT₂_of_lt_threshS₂ hq0 hq1 hS
  rw [reducedDiscrim_eq_mul_sub_threshT (by linarith)
    (discrimT_nonneg_of_le_threshS₂ hq0 hq1 hS.le) T,
    show (1 - q) ^ 2 * (T - threshT₁ S q) * (T - threshT₂ S q) =
      (1 - q) ^ 2 * ((T - threshT₁ S q) * (T - threshT₂ S q)) by ring,
    mul_pos_iff_of_pos_left (sq_pos_of_pos (by linarith)), mul_pos_iff]
  exact ⟨fun h => h.elim (fun ⟨_, h2⟩ => Or.inr (sub_pos.1 h2))
      fun ⟨h1, _⟩ => Or.inl (sub_neg.1 h1),
    fun h => h.elim (fun h1 => Or.inr ⟨sub_neg.2 h1, sub_neg.2 (h1.trans h12)⟩)
      fun h2 => Or.inl ⟨sub_pos.2 (h12.trans h2), sub_pos.2 h2⟩⟩

/-- For `0 < q < 1 / 2` and `threshS₂ q < S`, the three-equilibrium locus in `T` is
`(-∞, threshT₃ S q)`. -/
theorem setOf_equilibriumCount_eq_three_of_gt_threshS₂ {S q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hS : threshS₂ q < S) :
    {T : ℝ | equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation q) = 3} =
      Set.Iio (threshT₃ S q) := by
  ext T
  simp only [Set.mem_ofPred_eq, Set.mem_Iio, equilibriumCount_eq_three_iff hq0,
    coeffC_neg_iff_lt_threshT₃ T S hq0, neg_q_sub_coeffA_add_coeffC_pos_iff T S hq1]
  have hT3 := (threshT₃_lt_sumThresh_iff S hq0 hq1).2 ((threshS₁_lt_threshS₂ hq0 hq1).trans hS)
  exact ⟨fun h => h.2.1, fun h => ⟨reducedDiscrim_pos_of_gt_threshS₂ hq0 hq1 hS T, h, h.trans hT3⟩⟩

/-- For `0 < q < 1 / 2` and `S = threshS₂ q`, the three-equilibrium locus in `T` is
`(-∞, threshT₃ S q) \ {threshT₁ S q}`. -/
theorem setOf_equilibriumCount_eq_three_of_eq_threshS₂ {S q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hS : S = threshS₂ q) :
    {T : ℝ | equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation q) = 3} =
      Set.Iio (threshT₃ S q) \ {threshT₁ S q} := by
  have h1q : 0 < 1 - q := by linarith
  have h12 := threshT₁_eq_threshT₂_of_eq_threshS₂ hq1 hS
  have hT3 := (threshT₃_lt_sumThresh_iff S hq0 hq1).2 (hS ▸ threshS₁_lt_threshS₂ hq0 hq1)
  ext T
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_Iio, Set.mem_singleton_iff, gt_iff_lt,
    equilibriumCount_eq_three_iff hq0, reducedDiscrim_eq_mul_sub_threshT (by linarith)
      (discrimT_nonneg_of_le_threshS₂ hq0 hq1 hS.le) T, ← h12,
    coeffC_neg_iff_lt_threshT₃ T S hq0, neg_q_sub_coeffA_add_coeffC_pos_iff T S hq1]
  rw [show 0 < (1 - q) ^ 2 * (T - threshT₁ S q) * (T - threshT₁ S q) ↔ ¬T = threshT₁ S q by
    rw [show (1 - q) ^ 2 * (T - threshT₁ S q) * (T - threshT₁ S q) =
      ((1 - q) * (T - threshT₁ S q)) ^ 2 by ring, sq_pos_iff, mul_ne_zero_iff,
      and_iff_right h1q.ne', sub_ne_zero, ne_eq]]
  exact ⟨fun ⟨hne, h3, _⟩ => ⟨h3, hne⟩, fun ⟨h3, hne⟩ => ⟨hne, h3, h3.trans hT3⟩⟩

/-- For `0 < q < 1 / 2` and `threshS₁ q < S < threshS₂ q`, the three-equilibrium locus in `T` is
`(-∞, threshT₁ S q) ∪ (threshT₂ S q, threshT₃ S q)`. -/
theorem setOf_equilibriumCount_eq_three_of_between_threshS₁_threshS₂ {S q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1 / 2) (hS1 : threshS₁ q < S) (hS2 : S < threshS₂ q) :
    {T : ℝ | equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation q) = 3} =
      Set.Iio (threshT₁ S q) ∪ Set.Ioo (threshT₂ S q) (threshT₃ S q) := by
  have h12 := threshT₁_lt_threshT₂_of_lt_threshS₂ hq0 hq1 hS2
  have h23 := lt_of_le_of_ne (threshT₂_le_threshT₃_of_le_threshS₂ hq0 hq1 hS2.le)
    ((threshT₂_eq_threshT₃_iff hq0 hq1 hS2.le).not.2 (ne_of_gt hS1))
  have hT3 := (threshT₃_lt_sumThresh_iff S hq0 hq1).2 hS1
  ext T
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioo,
    equilibriumCount_eq_three_iff hq0, reducedDiscrim_pos_iff_of_lt_threshS₂ hq0 hq1 hS2 T,
    coeffC_neg_iff_lt_threshT₃ T S hq0, neg_q_sub_coeffA_add_coeffC_pos_iff T S hq1]
  exact ⟨fun ⟨h, h3, _⟩ => h.elim Or.inl fun h2 => Or.inr ⟨h2, h3⟩,
    fun h => h.elim (fun h1 => ⟨Or.inl h1, h1.trans (h12.trans h23),
      h1.trans (h12.trans (h23.trans hT3))⟩) fun ⟨h2, h3⟩ => ⟨Or.inr h2, h3, h3.trans hT3⟩⟩

/-- For `0 < q < 1 / 2` and `S ≤ threshS₁ q`, the three-equilibrium locus in `T` is
`(-∞, threshT₁ S q)`. -/
theorem setOf_equilibriumCount_eq_three_of_le_threshS₁ {S q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hS : S ≤ threshS₁ q) :
    {T : ℝ | equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation q) = 3} =
      Set.Iio (threshT₁ S q) := by
  have hS2 : S < threshS₂ q := hS.trans_lt (threshS₁_lt_threshS₂ hq0 hq1)
  have hsum_3 : (1 - (S + 1) * q) / (1 - q) ≤ threshT₃ S q := by
    rcases lt_or_eq_of_le hS with hlt | rfl
    · exact ((sumThresh_lt_threshT₃_iff S hq0 hq1).2 hlt).le
    · exact ((threshT₃_eq_sumThresh_iff (threshS₁ q) hq0 hq1).2 rfl).ge
  have h1_sum_2 : threshT₁ S q < (1 - (S + 1) * q) / (1 - q) ∧
      (1 - (S + 1) * q) / (1 - q) ≤ threshT₂ S q := by
    rcases lt_or_eq_of_le hS with hlt | rfl
    · obtain ⟨h1, h2⟩ := threshT₁_lt_sumThresh_and_lt_threshT₂ hq0 hq1 hlt
      exact ⟨h1, h2.le⟩
    · rw [← (threshT₃_eq_sumThresh_iff (threshS₁ q) hq0 hq1).2 rfl,
        ← (threshT₂_eq_threshT₃_iff hq0 hq1 hS2.le).2 rfl]
      exact ⟨threshT₁_lt_threshT₂_of_lt_threshS₂ hq0 hq1 hS2, le_rfl⟩
  ext T
  simp only [Set.mem_ofPred_eq, Set.mem_Iio, equilibriumCount_eq_three_iff hq0,
    reducedDiscrim_pos_iff_of_lt_threshS₂ hq0 hq1 hS2 T,
    coeffC_neg_iff_lt_threshT₃ T S hq0, neg_q_sub_coeffA_add_coeffC_pos_iff T S hq1]
  refine ⟨?_, fun h1 => ⟨Or.inl h1, h1.trans (h1_sum_2.1.trans_le hsum_3), h1.trans h1_sum_2.1⟩⟩
  rintro ⟨h1 | h2, _, hsum⟩
  · exact h1
  · linarith

/-! ### Critical mutation thresholds `q₁, q₂` -/

/-- Lower critical mutation threshold `q₁(S) = (1 - 2S - √(4S² + 1)) / 2`. -/
noncomputable def critQ₁ (S : ℝ) : ℝ := (1 - 2 * S - Real.sqrt (4 * S ^ 2 + 1)) / 2
/-- Unfolding lemma for `critQ₁`. -/
theorem critQ₁_def (S : ℝ) : critQ₁ S = (1 - 2 * S - Real.sqrt (4 * S ^ 2 + 1)) / 2 := by rfl

/-- Upper critical mutation threshold `q₂(S) = S / (S - 1)`. -/
noncomputable def critQ₂ (S : ℝ) : ℝ := S / (S - 1)
/-- Unfolding lemma for `critQ₂`. -/
theorem critQ₂_def (S : ℝ) : critQ₂ S = S / (S - 1) := by rfl

/-- For `S < 0`, the lower critical mutation threshold `critQ₁ S` lies in `(0, 1 / 2)`. -/
theorem critQ₁_mem_Ioo {S : ℝ} (hS : S < 0) : critQ₁ S ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  rw [critQ₁_def, Set.mem_Ioo]
  have hsqrt_pos : 0 < Real.sqrt (4 * S ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
  have hsq : Real.sqrt (4 * S ^ 2 + 1) ^ 2 = 4 * S ^ 2 + 1 := Real.sq_sqrt (by positivity)
  exact ⟨by nlinarith [sq_nonneg (1 - 2 * S)], by nlinarith [sq_nonneg (-2 * S)]⟩

private lemma critQ₁_eq_iff_of_mem_Ioo {S q : ℝ} (hS : S < 0)
    (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2)) : q * (q - 1) / (1 - 2 * q) = S ↔ q = critQ₁ S := by
  have h2q : 1 - 2 * q ≠ 0 := by linarith [hq.2]
  have hsqrt_pos : 0 < Real.sqrt (4 * S ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
  have hsq : Real.sqrt (4 * S ^ 2 + 1) ^ 2 = 4 * S ^ 2 + 1 := Real.sq_sqrt (by positivity)
  rw [div_eq_iff h2q, critQ₁_def]
  constructor
  · intro heq
    have hcomp : (2 * q - (1 - 2 * S)) ^ 2 = Real.sqrt (4 * S ^ 2 + 1) ^ 2 := by
      rw [hsq]; linear_combination 4 * heq
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hcomp with hpos | hneg <;> linarith [hq.2]
  · intro hq_eq
    have hcomp : (2 * q - (1 - 2 * S)) ^ 2 = Real.sqrt (4 * S ^ 2 + 1) ^ 2 := by
      rw [show 2 * q - (1 - 2 * S) = -Real.sqrt (4 * S ^ 2 + 1) by linarith, neg_sq]
    rw [hsq] at hcomp; linear_combination (1 / 4 : ℝ) * hcomp

/-- Defining equation `critQ₁ S * (critQ₁ S - 1) / (1 - 2 * critQ₁ S) = S` for `S < 0`. -/
theorem critQ₁_spec {S : ℝ} (hS : S < 0) :
    critQ₁ S * (critQ₁ S - 1) / (1 - 2 * critQ₁ S) = S :=
  (critQ₁_eq_iff_of_mem_Ioo hS (critQ₁_mem_Ioo hS)).2 rfl

/-- Uniqueness of `critQ₁ S` as the solution of `q * (q - 1) / (1 - 2 * q) = S` in `(0, 1 / 2)`
for `S < 0`. -/
theorem existsUnique_critQ₁ {S : ℝ} (hS : S < 0) :
    ∃! q, q ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ q * (q - 1) / (1 - 2 * q) = S :=
  ⟨critQ₁ S, ⟨critQ₁_mem_Ioo hS, critQ₁_spec hS⟩,
    fun _ ⟨hq, heq⟩ => (critQ₁_eq_iff_of_mem_Ioo hS hq).1 heq⟩

/-- For `0 < q < 1 / 2` and `S < 0`, `S ≤ threshS₁ q` if and only if `q ≤ critQ₁ S`. -/
theorem le_threshS₁_iff_le_critQ₁ {S q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) (hS : S < 0) :
    S ≤ threshS₁ q ↔ q ≤ critQ₁ S := by
  have h2q : 0 < 1 - 2 * q := by linarith
  have hsqrt_pos : 0 < Real.sqrt (4 * S ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
  have hsq : Real.sqrt (4 * S ^ 2 + 1) ^ 2 = 4 * S ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hX : 0 < 1 - 2 * S - 2 * q := by linarith
  rw [threshS₁_def, critQ₁_def, le_div_iff₀ h2q]
  have hid : -q * (1 - q) - S * (1 - 2 * q) =
      ((1 - 2 * S - 2 * q) ^ 2 - Real.sqrt (4 * S ^ 2 + 1) ^ 2) / 4 := by rw [hsq]; ring
  exact ⟨fun hle => by nlinarith, fun hle => by nlinarith⟩

/-- For `-1 ≤ S < 0`, the upper critical mutation threshold `critQ₂ S` lies in `(0, 1 / 2]`. -/
theorem critQ₂_mem_Ioc {S : ℝ} (hS1 : -1 ≤ S) (hS0 : S < 0) :
    critQ₂ S ∈ Set.Ioc (0 : ℝ) (1 / 2) := by
  rw [critQ₂_def, Set.mem_Ioc, div_le_iff_of_neg (by linarith)]
  exact ⟨div_pos_of_neg_of_neg hS0 (by linarith), by linarith⟩

/-- Defining equation `critQ₂ S / (critQ₂ S - 1) = S` for `S < 0`. -/
theorem critQ₂_spec {S : ℝ} (hS : S < 0) : critQ₂ S / (critQ₂ S - 1) = S := by
  have hden : S - 1 ≠ 0 := by linarith
  rw [critQ₂_def]; field_simp; ring

/-- Uniqueness of `critQ₂ S` as the solution of `q / (q - 1) = S` in `(0, 1 / 2]` for
`-1 ≤ S < 0`. -/
theorem existsUnique_critQ₂ {S : ℝ} (hS1 : -1 ≤ S) (hS0 : S < 0) :
    ∃! q, q ∈ Set.Ioc (0 : ℝ) (1 / 2) ∧ q / (q - 1) = S := by
  refine ⟨critQ₂ S, ⟨critQ₂_mem_Ioc hS1 hS0, critQ₂_spec hS0⟩, fun q ⟨hq, heq⟩ => ?_⟩
  have hq1 : q - 1 ≠ 0 := by linarith [hq.2]
  have h1S : 1 - S ≠ 0 := by linarith
  have hS_ne : S - 1 ≠ 0 := by linarith
  rw [div_eq_iff hq1] at heq; rw [critQ₂_def]; field_simp; linear_combination -heq

/-- For `0 < q < 1 / 2` and `S < 0`, `threshS₂ q ≤ S` if and only if `critQ₂ S ≤ q`. -/
theorem threshS₂_le_iff_critQ₂_le {S q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) (hS : S < 0) :
    threshS₂ q ≤ S ↔ critQ₂ S ≤ q := by
  rw [threshS₂_def, critQ₂_def, div_le_iff_of_neg (by linarith), div_le_iff_of_neg (by linarith)]
  exact ⟨fun h => by linarith, fun h => by linarith⟩

/-- Strict ordering `critQ₁ S < critQ₂ S` for `S < 0`. -/
theorem critQ₁_lt_critQ₂ {S : ℝ} (hS : S < 0) : critQ₁ S < critQ₂ S := by
  have hq1 := critQ₁_mem_Ioo hS
  have hS1_eq : threshS₁ (critQ₁ S) = S := by
    rw [threshS₁_def]; have hspec := critQ₁_spec hS; linear_combination hspec
  have hlt : S < threshS₂ (critQ₁ S) := by
    calc S = threshS₁ (critQ₁ S) := hS1_eq.symm
      _ < threshS₂ (critQ₁ S) := threshS₁_lt_threshS₂ hq1.1 hq1.2
  by_contra hle; push Not at hle
  exact not_le_of_gt hlt ((threshS₂_le_iff_critQ₂_le hq1.1 hq1.2 hS).2 hle)

/-! ### Measurability, null-set invariance, and interior probability formulas -/

private lemma symmDiff_equilibriumCount_eq_two_subset {S q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    symmDiff {t : ℝ | equilibriumCount (socialDilemmaMatrix t S) (twoStrategyMutation q) = 2}
      (Set.Ioi (threshT₃ S q)) ⊆ {threshT₃ S q, threshT₁ S q, threshT₂ S q} := by
  intro t ht; rw [Set.mem_symmDiff] at ht
  rcases ht with ⟨ht2, ht_not⟩ | ⟨ht_ioi, ht_not2⟩
  · simp only [Set.mem_Ioi, not_lt] at ht_not
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    simp only [Set.mem_ofPred_eq, equilibriumCount_eq_two_iff hq0] at ht2
    rcases ht2 with hCpos | ⟨hC0, _⟩ | ⟨hΔ0, _, _⟩
    · linarith [(coeffC_pos_iff_threshT₃_lt t S hq0).1 hCpos]
    · exact Or.inl ((coeffC_eq_zero_iff_eq_threshT₃ t S hq0).1 hC0)
    · by_cases hS : threshS₂ q < S
      · linarith [reducedDiscrim_pos_of_gt_threshS₂ hq0 hq1 hS t]
      · push Not at hS
        rw [reducedDiscrim_eq_mul_sub_threshT (by linarith)
          (discrimT_nonneg_of_le_threshS₂ hq0 hq1 hS) t] at hΔ0
        have hmul0 : (t - threshT₁ S q) * (t - threshT₂ S q) = 0 := by
          have h0' : (1 - q) ^ 2 * ((t - threshT₁ S q) * (t - threshT₂ S q)) = 0 := by
            linear_combination hΔ0
          exact (mul_eq_zero.1 h0').resolve_left (pow_ne_zero 2 (by linarith))
        exact (mul_eq_zero.1 hmul0).elim (fun h => Or.inr (Or.inl (sub_eq_zero.1 h)))
          fun h => Or.inr (Or.inr (sub_eq_zero.1 h))
  · exact absurd ((equilibriumCount_eq_two_iff hq0).2
      (Or.inl ((coeffC_pos_iff_threshT₃_lt t S hq0).2 ht_ioi))) ht_not2

private lemma measurableSet_equilibriumCount_eq_two (S : ℝ) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1 / 2) :
    MeasurableSet
      {T : ℝ | equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation q) = 2} := by
  let A := {t : ℝ | equilibriumCount (socialDilemmaMatrix t S) (twoStrategyMutation q) = 2}
  let F : Set ℝ := {threshT₃ S q, threshT₁ S q, threshT₂ S q}
  have hF : F.Finite := by simp [F]
  have hsub := symmDiff_equilibriumCount_eq_two_subset (S := S) hq0 hq1
  have hA : A = (Set.Ioi (threshT₃ S q) \ F) ∪ (A ∩ F) := by
    ext t; by_cases htF : t ∈ F
    · simp [htF]
    · exact ⟨fun ht => Or.inl ⟨by_contra fun hn =>
        htF (hsub (Set.mem_symmDiff.2 (Or.inl ⟨ht, hn⟩))), htF⟩, fun h => h.elim
        (fun ⟨htI, _⟩ => by_contra fun hn => htF (hsub (Set.mem_symmDiff.2 (Or.inr ⟨htI, hn⟩))))
        fun ⟨htA, _⟩ => htA⟩
  change MeasurableSet A; rw [hA]
  exact (measurableSet_Ioi.diff hF.measurableSet).union (hF.subset inter_subset_right).measurableSet

private lemma measurableSet_equilibriumCount_eq_three (S : ℝ) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    MeasurableSet
      {T : ℝ | equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation q) = 3} := by
  by_cases h1 : S ≤ threshS₁ q
  · rw [setOf_equilibriumCount_eq_three_of_le_threshS₁ hq0 hq1 h1]; exact measurableSet_Iio
  · push Not at h1
    rcases lt_trichotomy S (threshS₂ q) with h2 | rfl | h2
    · rw [setOf_equilibriumCount_eq_three_of_between_threshS₁_threshS₂ hq0 hq1 h1 h2]
      exact measurableSet_Iio.union measurableSet_Ioo
    · rw [setOf_equilibriumCount_eq_three_of_eq_threshS₂ hq0 hq1 rfl]
      exact measurableSet_Iio.diff (measurableSet_singleton _)
    · rw [setOf_equilibriumCount_eq_three_of_gt_threshS₂ hq0 hq1 h2]; exact measurableSet_Iio

section GaussianLaw

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : Ω → ℝ} {T₀ σ S q : ℝ}

/-- For `T ∼ N(T₀, σ²)` with `σ > 0` and `0 < q < 1 / 2`, `probEqT P T S q 2` equals
`p2FormulaT T₀ σ S q`. -/
theorem probEqT_two (hσ : 0 < σ) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    probEqT P T S q 2 = p2FormulaT T₀ σ S q := by
  rw [probEqT_def, p2FormulaT_def, ite_eq_right_iff.mpr fun h => absurd h (not_le.2 hq0)]
  change P.real {ω | T ω ∈
      {t : ℝ | equilibriumCount (socialDilemmaMatrix t S) (twoStrategyMutation q) = 2}} = _
  rw [probReal_congr_set_of_hasLaw_gaussianReal hσ hT
    (measurableSet_equilibriumCount_eq_two S hq0 hq1) measurableSet_Ioi
    (({threshT₃ S q, threshT₁ S q, threshT₂ S q} : Set ℝ).toFinite.subset
      (symmDiff_equilibriumCount_eq_two_subset hq0 hq1))]
  exact probReal_gt_of_hasLaw_gaussianReal hσ hT (threshT₃ S q)

private lemma probEqT_eq_gaussianReal (hσ : 0 < σ)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) {A : Set ℝ} (hA : MeasurableSet A)
    (heq : {t : ℝ | equilibriumCount (socialDilemmaMatrix t S) (twoStrategyMutation q) = 3} = A) :
    probEqT P T S q 3 = P.real {ω | T ω ∈ A} := by
  rw [probEqT_def]
  exact probReal_congr_set_of_hasLaw_gaussianReal hσ hT (heq ▸ hA) hA
    (by rw [heq, symmDiff_self]; exact Set.finite_empty)

private lemma probEqT_three_of_eq_Iio (hσ : 0 < σ)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) {c : ℝ}
    (heq : {t : ℝ | equilibriumCount (socialDilemmaMatrix t S) (twoStrategyMutation q) = 3} =
      Set.Iio c) :
    probEqT P T S q 3 = 1 / 2 * (1 + TauCeti.Real.erf ((c - T₀) / (σ * Real.sqrt 2))) := by
  rw [probEqT_eq_gaussianReal hσ hT measurableSet_Iio heq]
  change P.real {ω | T ω < c} = _; rw [probReal_lt_of_hasLaw_gaussianReal hσ hT c]; ring

/-- Closed-form formula for `probEqT P T S q 3` when `0 < q < 1 / 2` and `threshS₂ q < S`. -/
theorem probEqT_three_of_gt_threshS₂ (hσ : 0 < σ) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) (hS : threshS₂ q < S) :
    probEqT P T S q 3 =
      1 / 2 * (1 + TauCeti.Real.erf ((threshT₃ S q - T₀) / (σ * Real.sqrt 2))) :=
  probEqT_three_of_eq_Iio hσ hT (setOf_equilibriumCount_eq_three_of_gt_threshS₂ hq0 hq1 hS)

/-- Closed-form formula for `probEqT P T S q 3` when `0 < q < 1 / 2` and `S = threshS₂ q`. -/
theorem probEqT_three_of_eq_threshS₂ (hσ : 0 < σ) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) (hS : S = threshS₂ q) :
    probEqT P T S q 3 =
      1 / 2 * (1 + TauCeti.Real.erf ((threshT₃ S q - T₀) / (σ * Real.sqrt 2))) := by
  rw [probEqT_eq_gaussianReal hσ hT (measurableSet_Iio.diff (measurableSet_singleton _))
    (setOf_equilibriumCount_eq_three_of_eq_threshS₂ hq0 hq1 hS)]
  have hsymm :
      (symmDiff (Set.Iio (threshT₃ S q) \ {threshT₁ S q}) (Set.Iio (threshT₃ S q))).Finite :=
    (Set.finite_singleton (threshT₁ S q)).subset fun x hx => by
      simp only [Set.mem_symmDiff, Set.mem_sdiff, Set.mem_singleton_iff] at hx ⊢; tauto
  rw [probReal_congr_set_of_hasLaw_gaussianReal hσ hT
    (measurableSet_Iio.diff (measurableSet_singleton _)) measurableSet_Iio hsymm]
  change P.real {ω | T ω < threshT₃ S q} = _
  rw [probReal_lt_of_hasLaw_gaussianReal hσ hT (threshT₃ S q)]; ring

/-- Closed-form formula for `probEqT P T S q 3` when `0 < q < 1 / 2` and
`threshS₁ q < S < threshS₂ q`. -/
theorem probEqT_three_of_between_threshS₁_threshS₂ (hσ : 0 < σ) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hS1 : threshS₁ q < S) (hS2 : S < threshS₂ q) :
    probEqT P T S q 3 =
      1 / 2 * (1 + TauCeti.Real.erf ((threshT₁ S q - T₀) / (σ * Real.sqrt 2)) +
        TauCeti.Real.erf ((threshT₃ S q - T₀) / (σ * Real.sqrt 2)) -
        TauCeti.Real.erf ((threshT₂ S q - T₀) / (σ * Real.sqrt 2))) := by
  rw [probEqT_eq_gaussianReal hσ hT (measurableSet_Iio.union measurableSet_Ioo)
    (setOf_equilibriumCount_eq_three_of_between_threshS₁_threshS₂ hq0 hq1 hS1 hS2)]
  have h12 := threshT₁_lt_threshT₂_of_lt_threshS₂ hq0 hq1 hS2
  have h23 := lt_of_le_of_ne (threshT₂_le_threshT₃_of_le_threshS₂ hq0 hq1 hS2.le)
    ((threshT₂_eq_threshT₃_iff hq0 hq1 hS2.le).not.2 (ne_of_gt hS1))
  rw [probReal_union_disjoint_of_hasLaw_gaussianReal hT measurableSet_Iio measurableSet_Ioo
    (Set.disjoint_left.2 fun _ hx1 hx2 => not_lt_of_gt (hx1.trans h12) hx2.1)]
  change P.real {ω | T ω < threshT₁ S q} +
      P.real {ω | threshT₂ S q < T ω ∧ T ω < threshT₃ S q} = _
  rw [probReal_lt_of_hasLaw_gaussianReal hσ hT (threshT₁ S q),
    probReal_mem_Ioo_of_hasLaw_gaussianReal hσ hT h23.le]; ring

/-- Closed-form formula for `probEqT P T S q 3` when `0 < q < 1 / 2` and `S ≤ threshS₁ q`. -/
theorem probEqT_three_of_le_threshS₁ (hσ : 0 < σ) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) (hS : S ≤ threshS₁ q) :
    probEqT P T S q 3 =
      1 / 2 * (1 + TauCeti.Real.erf ((threshT₁ S q - T₀) / (σ * Real.sqrt 2))) :=
  probEqT_three_of_eq_Iio hσ hT (setOf_equilibriumCount_eq_three_of_le_threshS₁ hq0 hq1 hS)

/-- Complement identity `probEqT P T S q 3 = 1 - probEqT P T S q 2` when `0 < q < 1 / 2` and
`0 < S`. -/
theorem probEqT_three_of_pos (hσ : 0 < σ) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) (hS : 0 < S) :
    probEqT P T S q 3 = 1 - probEqT P T S q 2 := by
  rw [probEqT_three_of_gt_threshS₂ hσ hq0 hq1 hT ((threshS₂_mem_Ioo hq0 hq1).2.trans hS),
    probEqT_two hσ hq0 hq1 hT, p2FormulaT_def,
    ite_eq_right_iff.mpr fun h => absurd h (not_le.2 hq0)]; ring

/-- Complement identity `probEqT P T S q 3 = 1 - probEqT P T S q 2` in Snow-Drift games
(`IsSnowDrift T₀ S`) for `0 < q < 1 / 2`. -/
theorem probEqT_three_of_sd (hσ : 0 < σ) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) (h : IsSnowDrift T₀ S) :
    probEqT P T S q 3 = 1 - probEqT P T S q 2 :=
  probEqT_three_of_pos hσ hq0 hq1 hT (isSnowDrift_S_pos h)

/-- Complement identity `probEqT P T S q 3 = 1 - probEqT P T S q 2` in Harmony games
(`IsHarmony T₀ S`) for `0 < q < 1 / 2`. -/
theorem probEqT_three_of_h (hσ : 0 < σ) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) (h : IsHarmony T₀ S) :
    probEqT P T S q 3 = 1 - probEqT P T S q 2 :=
  probEqT_three_of_pos hσ hq0 hq1 hT (isHarmony_S_pos h)

/-- For `T ∼ N(T₀, σ²)` with `σ > 0` and `0 < q < 1 / 2`, `probEqT P T S q 3` equals
`p3FormulaT T₀ σ S q`. -/
theorem probEqT_three_eq_p3FormulaT (hσ : 0 < σ) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    probEqT P T S q 3 = p3FormulaT T₀ σ S q := by
  rw [p3FormulaT_def, ite_eq_right_iff.mpr fun h => absurd h (not_le.2 hq0),
    ite_eq_right_iff.mpr fun h => absurd h (not_le.2 hq1)]
  split_ifs with h1 h2
  · exact probEqT_three_of_le_threshS₁ hσ hq0 hq1 hT h1
  · exact probEqT_three_of_between_threshS₁_threshS₂ hσ hq0 hq1 hT (not_le.1 h1) h2
  · exact (eq_or_lt_of_le (not_lt.1 h2)).elim (fun heq => probEqT_three_of_eq_threshS₂ hσ hq0 hq1
      hT heq.symm) fun hgt => probEqT_three_of_gt_threshS₂ hσ hq0 hq1 hT hgt

/-- Piecewise formula for `probEqT P T S q 3` expressed via `critQ₁ S` and `critQ₂ S` when
`0 < q < 1 / 2` and `S < 0`. -/
theorem probEqT_three_piecewise_critQ (hσ : 0 < σ) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) (hS : S < 0) :
    probEqT P T S q 3 =
      if q ≤ critQ₁ S then
        1 / 2 * (1 + TauCeti.Real.erf ((threshT₁ S q - T₀) / (σ * Real.sqrt 2)))
      else if q < critQ₂ S then
        1 / 2 * (1 + TauCeti.Real.erf ((threshT₁ S q - T₀) / (σ * Real.sqrt 2)) +
          TauCeti.Real.erf ((threshT₃ S q - T₀) / (σ * Real.sqrt 2)) -
          TauCeti.Real.erf ((threshT₂ S q - T₀) / (σ * Real.sqrt 2)))
      else
        1 / 2 * (1 + TauCeti.Real.erf ((threshT₃ S q - T₀) / (σ * Real.sqrt 2))) := by
  rw [probEqT_three_eq_p3FormulaT hσ hq0 hq1 hT, p3FormulaT_def,
    ite_eq_right_iff.mpr fun h => absurd h (not_le.2 hq0),
    ite_eq_right_iff.mpr fun h => absurd h (not_le.2 hq1)]
  simp only [le_threshS₁_iff_le_critQ₁ hq0 hq1 hS, ← not_le,
    threshS₂_le_iff_critQ₂_le hq0 hq1 hS]

/-- Piecewise formula for `probEqT P T S q 3` in Prisoner's Dilemma games
(`IsPrisonersDilemma T₀ S`) for `0 < q < 1 / 2`. -/
theorem probEqT_three_of_pd (hσ : 0 < σ) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) (h : IsPrisonersDilemma T₀ S) :
    probEqT P T S q 3 =
      if q ≤ critQ₁ S then
        1 / 2 * (1 + TauCeti.Real.erf ((threshT₁ S q - T₀) / (σ * Real.sqrt 2)))
      else if q < critQ₂ S then
        1 / 2 * (1 + TauCeti.Real.erf ((threshT₁ S q - T₀) / (σ * Real.sqrt 2)) +
          TauCeti.Real.erf ((threshT₃ S q - T₀) / (σ * Real.sqrt 2)) -
          TauCeti.Real.erf ((threshT₂ S q - T₀) / (σ * Real.sqrt 2)))
      else
        1 / 2 * (1 + TauCeti.Real.erf ((threshT₃ S q - T₀) / (σ * Real.sqrt 2))) :=
  probEqT_three_piecewise_critQ hσ hq0 hq1 hT (isPrisonersDilemma_S_neg h)

/-- Piecewise formula for `probEqT P T S q 3` in Stag Hunt games (`IsStagHunt T₀ S`) for
`0 < q < 1 / 2`. -/
theorem probEqT_three_of_sh (hσ : 0 < σ) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) (h : IsStagHunt T₀ S) :
    probEqT P T S q 3 =
      if q ≤ critQ₁ S then
        1 / 2 * (1 + TauCeti.Real.erf ((threshT₁ S q - T₀) / (σ * Real.sqrt 2)))
      else if q < critQ₂ S then
        1 / 2 * (1 + TauCeti.Real.erf ((threshT₁ S q - T₀) / (σ * Real.sqrt 2)) +
          TauCeti.Real.erf ((threshT₃ S q - T₀) / (σ * Real.sqrt 2)) -
          TauCeti.Real.erf ((threshT₂ S q - T₀) / (σ * Real.sqrt 2)))
      else
        1 / 2 * (1 + TauCeti.Real.erf ((threshT₃ S q - T₀) / (σ * Real.sqrt 2))) :=
  probEqT_three_piecewise_critQ hσ hq0 hq1 hT (isStagHunt_S_neg h)

/-- Total probability identity `p₁ + p₂ + p₃ = 1` for `0 < q < 1 / 2`. -/
theorem probEqT_sum_eq_one (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    probEqT P T S q 1 + probEqT P T S q 2 + probEqT P T S q 3 = 1 := by
  let S₂ := {t : ℝ | equilibriumCount (socialDilemmaMatrix t S) (twoStrategyMutation q) = 2}
  let S₃ := {t : ℝ | equilibriumCount (socialDilemmaMatrix t S) (twoStrategyMutation q) = 3}
  have hS₂ : MeasurableSet S₂ := measurableSet_equilibriumCount_eq_two S hq0 hq1
  have hS₃ : MeasurableSet S₃ := measurableSet_equilibriumCount_eq_three S hq0 hq1
  have hdisj : Disjoint S₂ S₃ := Set.disjoint_left.2 fun _ h2 h3 => by
    simp only [S₂, S₃, Set.mem_ofPred_eq] at h2 h3; omega
  have h1 : probEqT P T S q 1 = P.real {ω | T ω ∉ S₂ ∪ S₃} := by
    rw [probEqT_def]; congr 1; ext ω
    simp only [S₂, S₃, Set.mem_ofPred_eq, Set.mem_union, not_or]
    obtain ⟨hge1, hle3⟩ := equilibriumCount_mem_one_two_three (T := T ω) (S := S) hq0; omega
  rw [h1, probReal_compl_of_hasLaw_gaussianReal hT (hS₂.union hS₃),
    probReal_union_disjoint_of_hasLaw_gaussianReal hT hS₂ hS₃ hdisj, probEqT_def, probEqT_def]
  change 1 - (P.real {ω | T ω ∈ S₂} + P.real {ω | T ω ∈ S₃}) +
    P.real {ω | T ω ∈ S₂} + P.real {ω | T ω ∈ S₃} = 1; ring

/-- Expression `p₁ = 1 - p₂ - p₃` for `0 < q < 1 / 2`. -/
theorem probEqT_one_eq (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    probEqT P T S q 1 = 1 - probEqT P T S q 2 - probEqT P T S q 3 := by
  linarith [probEqT_sum_eq_one (P := P) (T := T) (S := S) hq0 hq1 hT]

/-- Vanishing of `p₁` for `0 < q < 1 / 2` and `0 < S`. -/
theorem probEqT_one_of_pos (hσ : 0 < σ) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) (hS : 0 < S) :
    probEqT P T S q 1 = 0 := by
  rw [probEqT_one_eq hq0 hq1 hT, probEqT_three_of_pos hσ hq0 hq1 hT hS]; ring

/-- Vanishing of `p₁` in Snow-Drift games (`IsSnowDrift T₀ S`) for `0 < q < 1 / 2`. -/
theorem probEqT_one_of_sd (hσ : 0 < σ) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) (h : IsSnowDrift T₀ S) :
    probEqT P T S q 1 = 0 := probEqT_one_of_pos hσ hq0 hq1 hT (isSnowDrift_S_pos h)

/-- Vanishing of `p₁` in Harmony games (`IsHarmony T₀ S`) for `0 < q < 1 / 2`. -/
theorem probEqT_one_of_h (hσ : 0 < σ) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) (h : IsHarmony T₀ S) :
    probEqT P T S q 1 = 0 := probEqT_one_of_pos hσ hq0 hq1 hT (isHarmony_S_pos h)

end GaussianLaw

end Papers.arxiv_2303_16558
