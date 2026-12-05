module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriela Ileana Sebe, Dan Lascu, "Hausdorff
   dimension of exceptional sets arising in $\theta$-expansions", arXiv:2309.12662 (v1),
   https://arxiv.org/abs/2309.12662v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12662.MeasureLowerBound

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Jarník-Type Dimension Bounds for Bounded-Digit $\theta$-Expansion Sets

This module formalizes , , ,
, and the regular continued fraction comparison remark of Sebe and Lascu
(`arXiv:2309.12662v1`), establishing explicit lower and upper bounds on $\dim_H(E_M)$ and showing
$\dim_H(E) = 1$ for $E = \{x \in \Omega : \sup_{n \ge 1} a_n(x) < +\infty\}$.

## Main declarations

- `Papers.arxiv_2309_12662.dimH_exceptionalBounded_ge`: explicit lower bound on $\dim_H(E_M)$ for
  $M > 2m + 1$.
- `Papers.arxiv_2309_12662.dimH_bounded_le_of_cylinder_sum_ge`: cylinder-covering upper bound
  criterion.
- `Papers.arxiv_2309_12662.dimH_exceptionalBounded_le`: explicit upper bound on $\dim_H(E_M)$ for
  $M \ge m$.
- `Papers.arxiv_2309_12662.dimH_exceptionalBounded_bounds`,
  `Papers.arxiv_2309_12662.dimH_exceptionalBoundedSet_eq_one`: two-sided Jarník bounds for
  $E_M$ and $\dim_H(E) = 1$.
- `Papers.arxiv_2309_12662.jarnik_rcf_bounds_strict_improvement`: strict improvement over
  Jarník's bounds `(3.6)` for $m = 1$ and $M > 8$.
- `Papers.arxiv_2309_12662.counterexample_prop_3_4_step_not_strict`: boundary witness for
  $q_{n-2} < M q_{n-2}$ at $M = m = 1$ and $n = 1$.

## Source correspondence

- `main.tex` (`arXiv:2309.12662v1`):
  - : `dimH_exceptionalBounded_ge`
  - : `dimH_bounded_le_of_cylinder_sum_ge`
  - : `dimH_exceptionalBounded_le`
  - : `dimH_exceptionalBounded_bounds`, `dimH_exceptionalBoundedSet_eq_one`
  - Section 4 Remark (lines 670–679) & `(3.6)`: `jarnik_rcf_bounds_strict_improvement`

## Formalization Notes

Proposition  holds for all $1 \le m \le M$; in its proof (line 620), the inline
inequality $q_{n-2} < M q_{n-2}$ fails at $M = m = 1$ and $n = 1$
(`counterexample_prop_3_4_step_not_strict`) and is replaced by $q_{n-2} \le \frac{M+1}{m} q_{n-2}$.
See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2309_12662

open Filter MeasureTheory Set Topology
open scoped ENNReal MeasureTheory NNReal

/-! ### Explicit Lower Bound -/

private lemma neg_log_one_sub_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -Real.log (1 - x) ≤ 2 * x := by
  have hpos : 0 < 1 - x := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hlog
  have hdiv : (1 - x)⁻¹ - 1 ≤ 2 * x := by
    have hid : (1 - x)⁻¹ - 1 = x / (1 - x) := by
      field_simp [hpos.ne']
      ring
    rw [hid, div_le_iff₀ hpos]
    nlinarith
  linarith

/-- **Explicit lower bound on $\dim_H(E_M)$**: for any $m \ge 1$ and $M > 2m + 1$,
$$\dim_H(E_M) \ge 1 - \frac{2(m + 1)}{(M + 1)\log(m + 1)}.$$ -/
theorem dimH_exceptionalBounded_ge {m M : ℕ} (hm : 1 ≤ m) (hM : 2 * m + 1 < M) :
    ENNReal.ofReal (1 - 2 * ((m : ℝ) + 1) / ((M : ℝ) + 1) / Real.log ((m : ℝ) + 1)) ≤
      dimH (exceptionalBounded m M) := by
  set s : ℝ := 1 - 2 * ((m : ℝ) + 1) / ((M : ℝ) + 1) / Real.log ((m : ℝ) + 1)
  rcases le_or_gt s 0 with hs_le | hs0
  · rw [ENNReal.ofReal_of_nonpos hs_le]
    exact bot_le
  · have hm1_gt : (1 : ℝ) < (m : ℝ) + 1 := by
      have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
      linarith
    have hlog_pos : 0 < Real.log ((m : ℝ) + 1) := Real.log_pos hm1_gt
    have hrem_pos : 0 < 2 * ((m : ℝ) + 1) / ((M : ℝ) + 1) / Real.log ((m : ℝ) + 1) := by
      positivity
    have hs1 : s < 1 := by linarith
    refine dimH_bounded_ge_of_cylinder_sum_le hm (by omega) hs0 hs1 fun l hl ↦ ?_
    have hm_l : ∀ a ∈ l, m ≤ a := fun a ha ↦ (hl a ha).1
    have hθ := theta_pos hm
    have hq := convDen_pos hm hm_l
    have hqp := convDenPrev_nonneg hm hm_l
    have hqp_le := convDenPrev_le_theta_mul_convDen hm hm_l
    have hid := cylinder_sum_identity hm (by omega : m ≤ M) hm_l
    have h1s_nn : 0 ≤ 1 - s := by linarith
    have hterm_ge : ∀ k ∈ Finset.Icc m M,
        ((m : ℝ) * theta m * convDen m l + convDenPrev m l) ^ (1 - s) *
          (((m : ℝ) + 1) * theta m * convDen m l) ^ (1 - s) ≤
        ((k : ℝ) * theta m * convDen m l + convDenPrev m l) ^ (1 - s) *
          (((k + 1 : ℕ) : ℝ) * theta m * convDen m l + convDenPrev m l) ^ (1 - s) := by
      intro k hk
      have hmk : (m : ℝ) ≤ k := Nat.cast_le.mpr (Finset.mem_Icc.mp hk).1
      have hf1 : (m : ℝ) * theta m * convDen m l + convDenPrev m l ≤
          (k : ℝ) * theta m * convDen m l + convDenPrev m l := by gcongr
      have hf2 : ((m : ℝ) + 1) * theta m * convDen m l ≤
          ((k + 1 : ℕ) : ℝ) * theta m * convDen m l + convDenPrev m l := by
        push_cast
        have h2 : ((m : ℝ) + 1) * theta m * convDen m l ≤
            ((k : ℝ) + 1) * theta m * convDen m l := by gcongr
        linarith
      have hbase1 : 0 ≤ (m : ℝ) * theta m * convDen m l + convDenPrev m l := by positivity
      have hbase2 : 0 ≤ ((m : ℝ) + 1) * theta m * convDen m l := by positivity
      exact mul_le_mul (Real.rpow_le_rpow hbase1 hf1 h1s_nn)
        (Real.rpow_le_rpow hbase2 hf2 h1s_nn) (by positivity) (by positivity)
    have hsplit_pow : ∀ k ∈ Finset.Icc m M,
        Metric.diam (cylinder m (l ++ [k])) ^ s =
          theta m ^ s *
            (((k : ℝ) * theta m * convDen m l + convDenPrev m l) ^ (1 - s) *
              (((k + 1 : ℕ) : ℝ) * theta m * convDen m l + convDenPrev m l) ^ (1 - s)) *
            (1 / (((k : ℝ) * theta m * convDen m l + convDenPrev m l) *
              (((k + 1 : ℕ) : ℝ) * theta m * convDen m l + convDenPrev m l))) := by
      intro k hk
      have hk_m : m ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le hm hk_m)
      rw [diam_cylinder_append_singleton hm hm_l hk_m]
      set X : ℝ := (k : ℝ) * theta m * convDen m l + convDenPrev m l
      set Y : ℝ := ((k + 1 : ℕ) : ℝ) * theta m * convDen m l + convDenPrev m l
      have hX : 0 < X := by positivity
      have hY : 0 < Y := by
        dsimp only [Y]
        push_cast
        positivity
      rw [Real.div_rpow hθ.le (mul_pos hX hY).le, Real.mul_rpow hX.le hY.le]
      have hXs : X ^ (1 - s) * X⁻¹ = (X ^ s)⁻¹ := by
        rw [Real.rpow_sub hX, Real.rpow_one]
        field_simp [hX.ne']
      have hYs : Y ^ (1 - s) * Y⁻¹ = (Y ^ s)⁻¹ := by
        rw [Real.rpow_sub hY, Real.rpow_one]
        field_simp [hY.ne']
      calc
        theta m ^ s / (X ^ s * Y ^ s)
          = theta m ^ s * ((X ^ s)⁻¹ * (Y ^ s)⁻¹) := by
            rw [div_eq_mul_inv, mul_inv]
        _ = theta m ^ s * ((X ^ (1 - s) * X⁻¹) * (Y ^ (1 - s) * Y⁻¹)) := by
            rw [hXs, hYs]
        _ = theta m ^ s * (X ^ (1 - s) * Y ^ (1 - s)) * (1 / (X * Y)) := by
            rw [one_div, mul_inv]
            ring
    have hsum_ge :
        theta m ^ s *
          (((m : ℝ) * theta m * convDen m l + convDenPrev m l) ^ (1 - s) *
            (((m : ℝ) + 1) * theta m * convDen m l) ^ (1 - s)) *
          (1 / (convDen m l * (convDen m l + theta m * convDenPrev m l)) *
            (1 - (convDen m l + theta m * convDenPrev m l) /
              (((M : ℝ) + 1) * theta m ^ 2 * convDen m l + theta m * convDenPrev m l))) ≤
        ∑ k ∈ Finset.Icc m M, Metric.diam (cylinder m (l ++ [k])) ^ s := by
      rw [Finset.sum_congr rfl hsplit_pow, ← hid, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_m : m ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le hm hk_m)
      have hden_pos : 0 < ((k : ℝ) * theta m * convDen m l + convDenPrev m l) *
          (((k + 1 : ℕ) : ℝ) * theta m * convDen m l + convDenPrev m l) := by
        have h1 : 0 < (k : ℝ) * theta m * convDen m l + convDenPrev m l := by positivity
        have h2 : 0 < ((k + 1 : ℕ) : ℝ) * theta m * convDen m l + convDenPrev m l := by
          push_cast
          positivity
        exact mul_pos h1 h2
      have hnum_le := mul_le_mul_of_nonneg_left (hterm_ge k hk)
        (Real.rpow_nonneg hθ.le s)
      exact mul_le_mul_of_nonneg_right hnum_le (one_div_nonneg.mpr hden_pos.le)
    have hm_q_eq : (m : ℝ) * theta m * convDen m l + convDenPrev m l =
        (theta m)⁻¹ * (convDen m l + theta m * convDenPrev m l) := by
      calc
        (m : ℝ) * theta m * convDen m l + convDenPrev m l
          = ((m : ℝ) * theta m) * convDen m l + (theta m)⁻¹ * (theta m * convDenPrev m l) := by
            rw [inv_mul_cancel_left₀ hθ.ne']
        _ = (theta m)⁻¹ * (convDen m l + theta m * convDenPrev m l) := by
            rw [mul_theta_eq_inv hm]
            ring
    have hmain_eq :
        theta m ^ s *
          (((m : ℝ) * theta m * convDen m l + convDenPrev m l) ^ (1 - s) *
            (((m : ℝ) + 1) * theta m * convDen m l) ^ (1 - s)) *
          (1 / (convDen m l * (convDen m l + theta m * convDenPrev m l))) =
        ((m : ℝ) + 1) ^ (1 - s) * Metric.diam (cylinder m l) ^ s := by
      rw [hm_q_eq]
      have hA_pos : 0 < convDen m l + theta m * convDenPrev m l := by positivity
      have hB_pos : 0 < (m : ℝ) + 1 := by positivity
      rw [Real.mul_rpow (inv_nonneg.mpr hθ.le) hA_pos.le,
        Real.mul_rpow (mul_nonneg hB_pos.le hθ.le) hq.le,
        Real.mul_rpow hB_pos.le hθ.le, Real.inv_rpow hθ.le]
      rw [diam_cylinder hm hm_l, Real.div_rpow hθ.le (mul_pos hq hA_pos).le,
        Real.mul_rpow hq.le hA_pos.le]
      have hθ1 : theta m ^ s * ((theta m ^ (1 - s))⁻¹ * theta m ^ (1 - s)) = theta m ^ s := by
        rw [inv_mul_cancel₀ (Real.rpow_pos_of_pos hθ (1 - s)).ne', mul_one]
      have hA_pow : (convDen m l + theta m * convDenPrev m l) ^ (1 - s) /
          (convDen m l + theta m * convDenPrev m l) =
          ((convDen m l + theta m * convDenPrev m l) ^ s)⁻¹ := by
        rw [Real.rpow_sub hA_pos, Real.rpow_one]
        field_simp [hA_pos.ne']
      have hq_pow : convDen m l ^ (1 - s) / convDen m l = (convDen m l ^ s)⁻¹ := by
        rw [Real.rpow_sub hq, Real.rpow_one]
        field_simp [hq.ne']
      calc
        theta m ^ s *
            (((theta m ^ (1 - s))⁻¹ * (convDen m l + theta m * convDenPrev m l) ^ (1 - s)) *
              ((((m : ℝ) + 1) ^ (1 - s) * theta m ^ (1 - s)) * convDen m l ^ (1 - s))) *
            (1 / (convDen m l * (convDen m l + theta m * convDenPrev m l)))
          = ((m : ℝ) + 1) ^ (1 - s) *
              (theta m ^ s * ((theta m ^ (1 - s))⁻¹ * theta m ^ (1 - s))) *
              (((convDen m l + theta m * convDenPrev m l) ^ (1 - s) /
                (convDen m l + theta m * convDenPrev m l)) *
               (convDen m l ^ (1 - s) / convDen m l)) := by
            rw [one_div, mul_inv]
            ring
        _ = ((m : ℝ) + 1) ^ (1 - s) * theta m ^ s *
              (((convDen m l + theta m * convDenPrev m l) ^ s)⁻¹ * (convDen m l ^ s)⁻¹) := by
            rw [hθ1, hA_pow, hq_pow]
        _ = ((m : ℝ) + 1) ^ (1 - s) * (theta m ^ s / (convDen m l ^ s *
              (convDen m l + theta m * convDenPrev m l) ^ s)) := by
            rw [div_eq_mul_inv, mul_inv]
            ring
    have hfrac_le :
        (convDen m l + theta m * convDenPrev m l) /
          (((M : ℝ) + 1) * theta m ^ 2 * convDen m l + theta m * convDenPrev m l) ≤
        ((m : ℝ) + 1) / ((M : ℝ) + 1) := by
      have hnum_le : convDen m l + theta m * convDenPrev m l ≤
          (1 + theta m ^ 2) * convDen m l := by
        have : theta m * convDenPrev m l ≤ theta m * (theta m * convDen m l) := by gcongr
        linarith
      have hden_ge : ((M : ℝ) + 1) * theta m ^ 2 * convDen m l ≤
          ((M : ℝ) + 1) * theta m ^ 2 * convDen m l + theta m * convDenPrev m l :=
        le_add_of_nonneg_right (mul_nonneg hθ.le hqp)
      have hden1_pos : 0 < ((M : ℝ) + 1) * theta m ^ 2 * convDen m l := by positivity
      have hstep1 :
          (convDen m l + theta m * convDenPrev m l) /
            (((M : ℝ) + 1) * theta m ^ 2 * convDen m l + theta m * convDenPrev m l) ≤
          ((1 + theta m ^ 2) * convDen m l) / (((M : ℝ) + 1) * theta m ^ 2 * convDen m l) :=
        (div_le_div_of_nonneg_right hnum_le (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) hden1_pos hden_ge)
      have heq_m : ((1 + theta m ^ 2) * convDen m l) / (((M : ℝ) + 1) * theta m ^ 2 * convDen m l) =
          ((m : ℝ) + 1) / ((M : ℝ) + 1) := by
        have hsq : (m : ℝ) * theta m ^ 2 = 1 := mul_theta_sq hm
        calc
          ((1 + theta m ^ 2) * convDen m l) / (((M : ℝ) + 1) * theta m ^ 2 * convDen m l)
            = (1 + theta m ^ 2) / (((M : ℝ) + 1) * theta m ^ 2) := by
                rw [mul_div_mul_right _ _ hq.ne']
          _ = ((m : ℝ) * theta m ^ 2 + theta m ^ 2) / (((M : ℝ) + 1) * theta m ^ 2) := by
                rw [hsq]
          _ = ((m : ℝ) + 1) / ((M : ℝ) + 1) := by
                rw [show (m : ℝ) * theta m ^ 2 + theta m ^ 2 = ((m : ℝ) + 1) * theta m ^ 2 by ring,
                  mul_div_mul_right _ _ (pow_ne_zero 2 hθ.ne')]
      exact hstep1.trans_eq heq_m
    have hlog_ge : -Real.log (1 - ((m : ℝ) + 1) / ((M : ℝ) + 1)) ≤
        (1 - s) * Real.log ((m : ℝ) + 1) := by
      have hx0 : 0 ≤ ((m : ℝ) + 1) / ((M : ℝ) + 1) := by positivity
      have hx1 : ((m : ℝ) + 1) / ((M : ℝ) + 1) ≤ 1 / 2 := by
        have hM_real : 2 * ((m : ℝ) + 1) ≤ (M : ℝ) + 1 := by
          have : 2 * m + 2 ≤ M + 1 := by omega
          exact_mod_cast this
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have h1 : -Real.log (1 - ((m : ℝ) + 1) / ((M : ℝ) + 1)) ≤
          2 * (((m : ℝ) + 1) / ((M : ℝ) + 1)) :=
        neg_log_one_sub_le_two_mul hx0 hx1
      have h2 : 2 * (((m : ℝ) + 1) / ((M : ℝ) + 1)) = (1 - s) * Real.log ((m : ℝ) + 1) := by
        simp only [s]
        have hM1 : (M : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hlog_pos.ne', hM1]
        ring
      linarith
    have hone_le_prod : 1 ≤ ((m : ℝ) + 1) ^ (1 - s) * (1 - ((m : ℝ) + 1) / ((M : ℝ) + 1)) := by
      have hdiv_le : ((m : ℝ) + 1) / ((M : ℝ) + 1) ≤ 1 / 2 := by
        have hM_real : 2 * ((m : ℝ) + 1) ≤ (M : ℝ) + 1 := by
          have : 2 * m + 2 ≤ M + 1 := by omega
          exact_mod_cast this
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hpos_sub : 0 < 1 - ((m : ℝ) + 1) / ((M : ℝ) + 1) := by linarith
      have hpow_eq : ((m : ℝ) + 1) ^ (1 - s) = Real.exp (Real.log ((m : ℝ) + 1) * (1 - s)) :=
        Real.rpow_def_of_pos (by positivity) (1 - s)
      rw [hpow_eq, ← Real.exp_log hpos_sub, ← Real.exp_add]
      exact Real.exp_zero.symm.trans_le (Real.exp_le_exp.mpr (by linarith))
    have hone_le_actual :
        1 ≤ ((m : ℝ) + 1) ^ (1 - s) *
          (1 - (convDen m l + theta m * convDenPrev m l) /
            (((M : ℝ) + 1) * theta m ^ 2 * convDen m l + theta m * convDenPrev m l)) := by
      have h1 : 1 - ((m : ℝ) + 1) / ((M : ℝ) + 1) ≤
          1 - (convDen m l + theta m * convDenPrev m l) /
            (((M : ℝ) + 1) * theta m ^ 2 * convDen m l + theta m * convDenPrev m l) := by
        linarith
      exact hone_le_prod.trans
        (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by positivity) (1 - s)))
    calc
      Metric.diam (cylinder m l) ^ s
        = 1 * Metric.diam (cylinder m l) ^ s := (one_mul _).symm
      _ ≤ (((m : ℝ) + 1) ^ (1 - s) *
            (1 - (convDen m l + theta m * convDenPrev m l) /
              (((M : ℝ) + 1) * theta m ^ 2 * convDen m l + theta m * convDenPrev m l))) *
            Metric.diam (cylinder m l) ^ s :=
          mul_le_mul_of_nonneg_right hone_le_actual (Real.rpow_nonneg Metric.diam_nonneg s)
      _ = (((m : ℝ) + 1) ^ (1 - s) * Metric.diam (cylinder m l) ^ s) *
            (1 - (convDen m l + theta m * convDenPrev m l) /
              (((M : ℝ) + 1) * theta m ^ 2 * convDen m l + theta m * convDenPrev m l)) := by
          ring
      _ = (theta m ^ s *
            (((m : ℝ) * theta m * convDen m l + convDenPrev m l) ^ (1 - s) *
              (((m : ℝ) + 1) * theta m * convDen m l) ^ (1 - s)) *
            (1 / (convDen m l * (convDen m l + theta m * convDenPrev m l)))) *
            (1 - (convDen m l + theta m * convDenPrev m l) /
              (((M : ℝ) + 1) * theta m ^ 2 * convDen m l + theta m * convDenPrev m l)) := by
          rw [← hmain_eq]
      _ = theta m ^ s *
            (((m : ℝ) * theta m * convDen m l + convDenPrev m l) ^ (1 - s) *
              (((m : ℝ) + 1) * theta m * convDen m l) ^ (1 - s)) *
            (1 / (convDen m l * (convDen m l + theta m * convDenPrev m l)) *
              (1 - (convDen m l + theta m * convDenPrev m l) /
                (((M : ℝ) + 1) * theta m ^ 2 * convDen m l + theta m * convDenPrev m l))) := by
          ring
      _ ≤ ∑ k ∈ Finset.Icc m M, Metric.diam (cylinder m (l ++ [k])) ^ s := hsum_ge

/-! ### Covering Upper Bound (, , and ) -/

/-- **Cylinder-covering upper bound**: if $s \in (0, 1)$, $M \ge m \ge 1$,
and $\sum_{k=m}^M |I_n(a_1, \dots, a_{n-1}, k)|^s \le |I_{n-1}(a_1, \dots, a_{n-1})|^s$ for
all finite digit tuples in $\{m, \dots, M\}$, then $\dim_H(E_M) \le s$. -/
theorem dimH_bounded_le_of_cylinder_sum_ge {m M : ℕ} (hm : 1 ≤ m) (hM : m ≤ M)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hsum : ∀ l : List ℕ, (∀ a ∈ l, m ≤ a ∧ a ≤ M) →
      ∑ k ∈ Finset.Icc m M, Metric.diam (cylinder m (l ++ [k])) ^ s ≤
        Metric.diam (cylinder m l) ^ s) :
    dimH (exceptionalBounded m M) ≤ ENNReal.ofReal s := by
  classical
  let D := Fin (M - m + 1)
  have hθ := theta_pos hm
  have hlevel_sum : ∀ n : ℕ,
      (∑ f : Fin n → D,
        Metric.diam (cylinder m ((List.ofFn f).map fun a ↦ m + a.1)) ^ s) ≤
        theta m ^ s := by
    intro n
    induction n with
    | zero =>
      have hdiam_nil : Metric.diam (omegaSet m) = theta m := by
        rw [← cylinder_nil, diam_cylinder hm (by simp)]
        simp
      simp [hdiam_nil]
    | succ n ih =>
      let e : (Fin (n + 1) → D) ≃ (Fin n → D) × D :=
        { toFun := fun f ↦ (Fin.init f, f (Fin.last n))
          invFun := fun p ↦ Fin.snoc p.1 p.2
          left_inv := Fin.snoc_init_self
          right_inv := fun p ↦
            Prod.ext (@Fin.init_snoc n (fun _ ↦ D) p.2 p.1)
              (@Fin.snoc_last n (fun _ ↦ D) p.2 p.1) }
      have hsnoc : ∀ (g : Fin n → D) (a : D),
          (List.ofFn (Fin.snoc g a)).map (fun b ↦ m + b.1) =
            (List.ofFn g).map (fun b ↦ m + b.1) ++ [m + a.1] := by
        intro g a
        rw [List.ofFn_succ', Fin.snoc_last, List.concat_eq_append, List.map_append,
          List.map_singleton]
        congr 2
        exact congr_arg List.ofFn (funext fun i ↦ @Fin.snoc_castSucc n (fun _ ↦ D) a g i)
      calc
        (∑ f : Fin (n + 1) → D,
            Metric.diam (cylinder m ((List.ofFn f).map fun b ↦ m + b.1)) ^ s)
          = ∑ p : (Fin n → D) × D,
              Metric.diam (cylinder m ((List.ofFn (Fin.snoc p.1 p.2)).map fun b ↦ m + b.1)) ^ s :=
            Fintype.sum_equiv e
              (fun f ↦ Metric.diam (cylinder m ((List.ofFn f).map fun b ↦ m + b.1)) ^ s)
              (fun p ↦
                Metric.diam (cylinder m ((List.ofFn (Fin.snoc p.1 p.2)).map fun b ↦ m + b.1)) ^ s)
              fun f ↦ by dsimp [e]; rw [Fin.snoc_init_self]
        _ = ∑ g : Fin n → D, ∑ a : D,
              Metric.diam (cylinder m (((List.ofFn g).map fun b ↦ m + b.1) ++ [m + a.1])) ^ s := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
            rw [hsnoc]
        _ = ∑ g : Fin n → D, ∑ k ∈ Finset.Icc m M,
              Metric.diam (cylinder m (((List.ofFn g).map fun b ↦ m + b.1) ++ [k])) ^ s := by
            refine Finset.sum_congr rfl fun g _ ↦ ?_
            refine Finset.sum_bij (fun a _ ↦ m + a.1)
              (fun a _ ↦ Finset.mem_Icc.mpr ⟨Nat.le_add_right m a.1, by omega⟩)
              (fun a₁ _ a₂ _ h ↦ Fin.ext (by omega))
              (fun k hk ↦ ⟨⟨k - m, by have := Finset.mem_Icc.mp hk; omega⟩,
                Finset.mem_univ _, by have := Finset.mem_Icc.mp hk; dsimp; omega⟩)
              (fun _ _ ↦ rfl)
        _ ≤ ∑ g : Fin n → D,
              Metric.diam (cylinder m ((List.ofFn g).map fun b ↦ m + b.1)) ^ s := by
            refine Finset.sum_le_sum fun g _ ↦ hsum _ fun b hb ↦ ?_
            rcases List.mem_map.mp hb with ⟨a, _, rfl⟩
            exact ⟨Nat.le_add_right m a.1, by omega⟩
        _ ≤ theta m ^ s := ih
  let r : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (theta m / ((m : ℝ) + 1) ^ (n - 1))
  have hr : Tendsto r atTop (𝓝 0) := by
    have hm1_gt : (1 : ℝ) < (m : ℝ) + 1 := by
      have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
      linarith
    have hpow0 : Tendsto (fun n : ℕ ↦ ((m : ℝ) + 1)⁻¹ ^ (n - 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ hm1_gt)).comp (tendsto_sub_atTop_nat 1)
    have hreal0 : Tendsto (fun n : ℕ ↦ theta m / ((m : ℝ) + 1) ^ (n - 1)) atTop (𝓝 0) := by
      have heq : (fun n : ℕ ↦ theta m / ((m : ℝ) + 1) ^ (n - 1)) =
          fun n : ℕ ↦ theta m * (((m : ℝ) + 1)⁻¹ ^ (n - 1)) := by
        ext n
        rw [inv_pow, div_eq_mul_inv]
      rw [heq]
      simpa using tendsto_const_nhds.mul hpow0
    simpa [r, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal0
  let t : ∀ n : ℕ, (Fin n → D) → Set ℝ :=
    fun n f ↦ cylinderClosed m ((List.ofFn f).map fun a ↦ m + a.1)
  have ht : ∀ᶠ n in atTop, ∀ f : Fin n → D, Metric.ediam (t n f) ≤ r n := by
    filter_upwards [eventually_ge_atTop 1] with n hn f
    set l := (List.ofFn f).map fun a ↦ m + a.1
    have hl : ∀ a ∈ l, m ≤ a := fun a ha ↦ by
      rcases List.mem_map.mp ha with ⟨b, _, rfl⟩
      exact Nat.le_add_right m _
    have hl_ne : l ≠ [] := by
      simp [l, List.ofFn_eq_nil_iff, Nat.pos_iff_ne_zero.mp hn]
    have hpow := diam_cylinder_le_pow hm hl_ne hl
    have hlen_l : l.length = n := by simp [l]
    rw [hlen_l] at hpow
    have hq := convDen_pos hm hl
    have hqp := convDenPrev_nonneg hm hl
    have hnn : 0 ≤ theta m / (convDen m l * (convDen m l + theta m * convDenPrev m l)) := by
      positivity
    have hediam : Metric.ediam (t n f) = ENNReal.ofReal (Metric.diam (cylinder m l)) := by
      rw [ediam_cylinderClosed hm hl, diam_cylinder hm hl]
    rw [hediam]
    exact ENNReal.ofReal_le_ofReal hpow
  have hcov : ∀ᶠ n in atTop, exceptionalBounded m M ⊆ ⋃ f : Fin n → D, t n f := by
    refine Eventually.of_forall fun n x hx ↦ ?_
    rcases mem_exceptionalBounded_iff.mp hx with ⟨hxΩ, hbd⟩
    have hxIco := mem_omegaSet_iff.mp hxΩ
    have hfin : ∀ i, 1 ≤ i → digit m i x ≠ ⊤ := fun i hi ↦
      lt_top_iff_ne_top.mp ((hbd i hi).2.trans_lt (ENat.natCast_lt_top M))
    obtain ⟨hα_m, hx_eq⟩ := eq_infThetaEval_of_digit_ne_top hm hxIco.1 hxIco.2.1 hfin
    have hα_M : ∀ i, (digit m (i + 1) x).toNat ≤ M := by
      intro i
      have hle := (hbd (i + 1) (by omega)).2
      rw [← ENat.natCast_toNat (hfin (i + 1) (by omega)), Nat.cast_le] at hle
      exact hle
    let f : Fin n → D := fun i ↦
      ⟨(digit m (i.1 + 1) x).toNat - m, by have := hα_m i.1; have := hα_M i.1; omega⟩
    refine Set.mem_iUnion.mpr ⟨f, ?_⟩
    have hlist : ((List.ofFn f).map fun a ↦ m + a.1) =
        (List.range n).map (fun i ↦ (digit m (i + 1) x).toNat) := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
      have hi_n : i < n := by simpa using hi1
      have := hα_m i
      simp only [List.getElem_map, List.getElem_ofFn, f, List.getElem_range]
      omega
    rw [hx_eq]
    dsimp only [t]
    rw [hlist]
    exact infThetaEval_mem_cylinderClosed hm hα_m n
  have hH_le := Measure.hausdorffMeasure_le_liminf_sum s (exceptionalBounded m M) r hr t ht hcov
  have hsum_le : ∀ n : ℕ,
      (∑ f : Fin n → D, Metric.ediam (t n f) ^ s) ≤ ENNReal.ofReal (theta m ^ s) := by
    intro n
    have h1 : (∑ f : Fin n → D, Metric.ediam (t n f) ^ s) =
        ENNReal.ofReal (∑ f : Fin n → D,
          Metric.diam (cylinder m ((List.ofFn f).map fun a ↦ m + a.1)) ^ s) := by
      have hterm : ∀ f : Fin n → D, Metric.ediam (t n f) ^ s =
          ENNReal.ofReal (Metric.diam (cylinder m ((List.ofFn f).map fun a ↦ m + a.1)) ^ s) := by
        intro f
        set l := (List.ofFn f).map fun a ↦ m + a.1
        have hl : ∀ a ∈ l, m ≤ a := fun a ha ↦ by
          rcases List.mem_map.mp ha with ⟨b, _, rfl⟩
          exact Nat.le_add_right m _
        rw [← ENNReal.ofReal_rpow_of_pos (diam_cylinder_pos hm hl), ediam_cylinderClosed hm hl,
          diam_cylinder hm hl]
      rw [Finset.sum_congr rfl fun f _ ↦ hterm f,
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg Metric.diam_nonneg s]
    rw [h1]
    exact ENNReal.ofReal_le_ofReal (hlevel_sum n)
  have hlim_le : liminf (fun n ↦ ∑ f : Fin n → D, Metric.ediam (t n f) ^ s) atTop ≤
      ENNReal.ofReal (theta m ^ s) :=
    (liminf_le_liminf (Eventually.of_forall hsum_le)).trans_eq
      (liminf_const (ENNReal.ofReal (theta m ^ s)))
  have hH_ne_top : μH[s] (exceptionalBounded m M) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hH_le.trans hlim_le)
  let d : ℝ≥0 := ⟨s, hs0.le⟩
  have hd_ne_top : μH[(d : ℝ)] (exceptionalBounded m M) ≠ ⊤ := hH_ne_top
  have hdim_le := dimH_le_of_hausdorffMeasure_ne_top hd_ne_top
  rwa [← ENNReal.ofReal_coe_nnreal] at hdim_le

private lemma self_le_neg_log_one_sub {x : ℝ} (hx : x < 1) : x ≤ -Real.log (1 - x) := by
  have hpos : 0 < 1 - x := by linarith
  have hlog := Real.log_le_sub_one_of_pos hpos
  linarith

/-- **Explicit upper bound on $\dim_H(E_M)$**: for any $1 \le m \le M$,
$$\dim_H(E_M) \le 1 - \frac{m}{(M + 2)\log\!\left(\frac{2M(M+1)}{m}\right)}.$$ -/
theorem dimH_exceptionalBounded_le {m M : ℕ} (hm : 1 ≤ m) (hM : m ≤ M) :
    dimH (exceptionalBounded m M) ≤
      ENNReal.ofReal
        (1 - (m : ℝ) / ((M : ℝ) + 2) /
          Real.log (2 * (M : ℝ) * ((M : ℝ) + 1) / (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmM : (m : ℝ) ≤ M := Nat.cast_le.mpr hM
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have harg_gt : 4 ≤ 2 * (M : ℝ) * ((M : ℝ) + 1) / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos]
    nlinarith
  have hexp_lt : Real.exp 1 < 2 * (M : ℝ) * ((M : ℝ) + 1) / (m : ℝ) :=
    Real.exp_one_lt_d9.trans_le (by linarith)
  have hlog_gt : 1 < Real.log (2 * (M : ℝ) * ((M : ℝ) + 1) / (m : ℝ)) := by
    conv_lhs => rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp_lt
  have hlog_pos : 0 < Real.log (2 * (M : ℝ) * ((M : ℝ) + 1) / (m : ℝ)) := by linarith
  set s : ℝ :=
    1 - (m : ℝ) / ((M : ℝ) + 2) / Real.log (2 * (M : ℝ) * ((M : ℝ) + 1) / (m : ℝ))
  have hfrac_pos : 0 < (m : ℝ) / ((M : ℝ) + 2) := by positivity
  have hfrac_lt : (m : ℝ) / ((M : ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hs0 : 0 < s := by
    have hrem_lt : (m : ℝ) / ((M : ℝ) + 2) /
        Real.log (2 * (M : ℝ) * ((M : ℝ) + 1) / (m : ℝ)) < 1 :=
      (div_lt_one hlog_pos).mpr (hfrac_lt.trans hlog_gt)
    linarith
  have hs1 : s < 1 := by
    have hrem_pos : 0 < (m : ℝ) / ((M : ℝ) + 2) /
        Real.log (2 * (M : ℝ) * ((M : ℝ) + 1) / (m : ℝ)) := by positivity
    linarith
  refine dimH_bounded_le_of_cylinder_sum_ge hm hM hs0 hs1 fun l hl ↦ ?_
  have hm_l : ∀ a ∈ l, m ≤ a := fun a ha ↦ (hl a ha).1
  have hθ := theta_pos hm
  have hq := convDen_pos hm hm_l
  have hqp := convDenPrev_nonneg hm hm_l
  have hqp_le := convDenPrev_le_theta_mul_convDen hm hm_l
  have hid := cylinder_sum_identity hm hM hm_l
  have h1s_nn : 0 ≤ 1 - s := by linarith
  have hterm_le : ∀ k ∈ Finset.Icc m M,
      ((k : ℝ) * theta m * convDen m l + convDenPrev m l) ^ (1 - s) *
        (((k + 1 : ℕ) : ℝ) * theta m * convDen m l + convDenPrev m l) ^ (1 - s) ≤
      (2 * (M : ℝ) * theta m * convDen m l) ^ (1 - s) *
        (((M : ℝ) + 1) * theta m * (convDen m l + theta m * convDenPrev m l)) ^ (1 - s) := by
    intro k hk
    have hkM : (k : ℝ) ≤ M := Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2
    have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr (le_trans hm hM)
    have hf1 : (k : ℝ) * theta m * convDen m l + convDenPrev m l ≤
        2 * (M : ℝ) * theta m * convDen m l := by
      have h1 : (k : ℝ) * theta m * convDen m l ≤ (M : ℝ) * theta m * convDen m l := by gcongr
      have h2 : convDenPrev m l ≤ (M : ℝ) * theta m * convDen m l := by
        calc
          convDenPrev m l ≤ theta m * convDen m l := hqp_le
          _ = 1 * theta m * convDen m l := by ring
          _ ≤ (M : ℝ) * theta m * convDen m l := by gcongr
      linarith
    have hf2 : ((k + 1 : ℕ) : ℝ) * theta m * convDen m l + convDenPrev m l ≤
        ((M : ℝ) + 1) * theta m * (convDen m l + theta m * convDenPrev m l) := by
      push_cast
      have h1 : ((k : ℝ) + 1) * theta m * convDen m l ≤
          ((M : ℝ) + 1) * theta m * convDen m l := by gcongr
      have h2 : convDenPrev m l ≤ ((M : ℝ) + 1) * theta m ^ 2 * convDenPrev m l := by
        have hM_div : (1 : ℝ) ≤ ((M : ℝ) + 1) / (m : ℝ) := by
          rw [one_le_div hm_pos]
          linarith
        calc
          convDenPrev m l = 1 * convDenPrev m l := (one_mul _).symm
          _ ≤ (((M : ℝ) + 1) / (m : ℝ)) * convDenPrev m l :=
              mul_le_mul_of_nonneg_right hM_div hqp
          _ = ((M : ℝ) + 1) * (m : ℝ)⁻¹ * convDenPrev m l := by ring
          _ = ((M : ℝ) + 1) * theta m ^ 2 * convDenPrev m l := by rw [theta_sq m]
      linarith
    have hk_pos : (0 : ℝ) < k :=
      Nat.cast_pos.mpr (lt_of_lt_of_le hm (Finset.mem_Icc.mp hk).1)
    have hbase1 : 0 ≤ (k : ℝ) * theta m * convDen m l + convDenPrev m l := by positivity
    have hbase2 : 0 ≤ ((k + 1 : ℕ) : ℝ) * theta m * convDen m l + convDenPrev m l := by
      push_cast
      positivity
    exact mul_le_mul (Real.rpow_le_rpow hbase1 hf1 h1s_nn)
      (Real.rpow_le_rpow hbase2 hf2 h1s_nn)
      (Real.rpow_nonneg hbase2 (1 - s)) (by positivity)
  have hsplit_pow : ∀ k ∈ Finset.Icc m M,
      Metric.diam (cylinder m (l ++ [k])) ^ s =
        theta m ^ s *
          (((k : ℝ) * theta m * convDen m l + convDenPrev m l) ^ (1 - s) *
            (((k + 1 : ℕ) : ℝ) * theta m * convDen m l + convDenPrev m l) ^ (1 - s)) *
          (1 / (((k : ℝ) * theta m * convDen m l + convDenPrev m l) *
            (((k + 1 : ℕ) : ℝ) * theta m * convDen m l + convDenPrev m l))) := by
    intro k hk
    have hk_m : m ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le hm hk_m)
    rw [diam_cylinder_append_singleton hm hm_l hk_m]
    set X : ℝ := (k : ℝ) * theta m * convDen m l + convDenPrev m l
    set Y : ℝ := ((k + 1 : ℕ) : ℝ) * theta m * convDen m l + convDenPrev m l
    have hX : 0 < X := by positivity
    have hY : 0 < Y := by
      dsimp only [Y]
      push_cast
      positivity
    rw [Real.div_rpow hθ.le (mul_pos hX hY).le, Real.mul_rpow hX.le hY.le]
    have hXs : X ^ (1 - s) * X⁻¹ = (X ^ s)⁻¹ := by
      rw [Real.rpow_sub hX, Real.rpow_one]
      field_simp [hX.ne']
    have hYs : Y ^ (1 - s) * Y⁻¹ = (Y ^ s)⁻¹ := by
      rw [Real.rpow_sub hY, Real.rpow_one]
      field_simp [hY.ne']
    calc
      theta m ^ s / (X ^ s * Y ^ s)
        = theta m ^ s * ((X ^ s)⁻¹ * (Y ^ s)⁻¹) := by
          rw [div_eq_mul_inv, mul_inv]
      _ = theta m ^ s * ((X ^ (1 - s) * X⁻¹) * (Y ^ (1 - s) * Y⁻¹)) := by
          rw [hXs, hYs]
      _ = theta m ^ s * (X ^ (1 - s) * Y ^ (1 - s)) * (1 / (X * Y)) := by
          ring_nf
  have hsum_le :
      (∑ k ∈ Finset.Icc m M, Metric.diam (cylinder m (l ++ [k])) ^ s) ≤
        theta m ^ s *
          ((2 * (M : ℝ) * theta m * convDen m l) ^ (1 - s) *
            (((M : ℝ) + 1) * theta m * (convDen m l + theta m * convDenPrev m l)) ^ (1 - s)) *
          (1 / (convDen m l * (convDen m l + theta m * convDenPrev m l)) *
            (1 - (convDen m l + theta m * convDenPrev m l) /
              (((M : ℝ) + 1) * theta m ^ 2 * convDen m l + theta m * convDenPrev m l))) := by
    rw [Finset.sum_congr rfl hsplit_pow, ← hid, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_m : m ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le hm hk_m)
    have hden_pos : 0 < ((k : ℝ) * theta m * convDen m l + convDenPrev m l) *
        (((k + 1 : ℕ) : ℝ) * theta m * convDen m l + convDenPrev m l) := by
      have h1 : 0 < (k : ℝ) * theta m * convDen m l + convDenPrev m l := by positivity
      have h2 : 0 < ((k + 1 : ℕ) : ℝ) * theta m * convDen m l + convDenPrev m l := by
        push_cast
        positivity
      exact mul_pos h1 h2
    have hnum_le := mul_le_mul_of_nonneg_left (hterm_le k hk)
      (Real.rpow_nonneg hθ.le s)
    exact mul_le_mul_of_nonneg_right hnum_le (one_div_nonneg.mpr hden_pos.le)
  have hmain_eq :
      theta m ^ s *
        ((2 * (M : ℝ) * theta m * convDen m l) ^ (1 - s) *
          (((M : ℝ) + 1) * theta m * (convDen m l + theta m * convDenPrev m l)) ^ (1 - s)) *
        (1 / (convDen m l * (convDen m l + theta m * convDenPrev m l))) =
      (2 * (M : ℝ) * ((M : ℝ) + 1) / (m : ℝ)) ^ (1 - s) * Metric.diam (cylinder m l) ^ s := by
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (lt_of_lt_of_le hm hM)
    have hA_pos : 0 < convDen m l + theta m * convDenPrev m l := by positivity
    have hF1_pos : 0 < 2 * (M : ℝ) := by positivity
    have hF2_pos : 0 < (M : ℝ) + 1 := by positivity
    have hθ_rpow : ((m : ℝ)⁻¹) ^ (1 - s) = theta m ^ (1 - s) * theta m ^ (1 - s) := by
      rw [← theta_sq m, sq, Real.mul_rpow hθ.le hθ.le]
    rw [show 2 * (M : ℝ) * theta m * convDen m l = (2 * (M : ℝ)) * (theta m * convDen m l) by ring,
      Real.mul_rpow hF1_pos.le (mul_pos hθ hq).le,
      Real.mul_rpow hθ.le hq.le,
      show ((M : ℝ) + 1) * theta m * (convDen m l + theta m * convDenPrev m l) =
        ((M : ℝ) + 1) * (theta m * (convDen m l + theta m * convDenPrev m l)) by ring,
      Real.mul_rpow hF2_pos.le (mul_pos hθ hA_pos).le,
      Real.mul_rpow hθ.le hA_pos.le]
    rw [show 2 * (M : ℝ) * ((M : ℝ) + 1) / (m : ℝ) = (2 * (M : ℝ) * ((M : ℝ) + 1)) * (m : ℝ)⁻¹
        by ring,
      Real.mul_rpow (mul_pos hF1_pos hF2_pos).le (inv_nonneg.mpr hm_pos.le),
      Real.mul_rpow hF1_pos.le hF2_pos.le, hθ_rpow]
    rw [diam_cylinder hm hm_l, Real.div_rpow hθ.le (mul_pos hq hA_pos).le,
      Real.mul_rpow hq.le hA_pos.le]
    have hA_pow : (convDen m l + theta m * convDenPrev m l) ^ (1 - s) /
        (convDen m l + theta m * convDenPrev m l) =
        ((convDen m l + theta m * convDenPrev m l) ^ s)⁻¹ := by
      rw [Real.rpow_sub hA_pos, Real.rpow_one]
      field_simp [hA_pos.ne']
    have hq_pow : convDen m l ^ (1 - s) / convDen m l = (convDen m l ^ s)⁻¹ := by
      rw [Real.rpow_sub hq, Real.rpow_one]
      field_simp [hq.ne']
    calc
      theta m ^ s *
          (((2 * (M : ℝ)) ^ (1 - s) * (theta m ^ (1 - s) * convDen m l ^ (1 - s))) *
            (((M : ℝ) + 1) ^ (1 - s) *
              (theta m ^ (1 - s) * (convDen m l + theta m * convDenPrev m l) ^ (1 - s)))) *
          (1 / (convDen m l * (convDen m l + theta m * convDenPrev m l)))
        = ((2 * (M : ℝ)) ^ (1 - s) * ((M : ℝ) + 1) ^ (1 - s) *
            (theta m ^ (1 - s) * theta m ^ (1 - s))) *
            theta m ^ s *
            (((convDen m l + theta m * convDenPrev m l) ^ (1 - s) /
              (convDen m l + theta m * convDenPrev m l)) *
             (convDen m l ^ (1 - s) / convDen m l)) := by
            rw [one_div, mul_inv]
            ring
      _ = ((2 * (M : ℝ)) ^ (1 - s) * ((M : ℝ) + 1) ^ (1 - s) *
            (theta m ^ (1 - s) * theta m ^ (1 - s))) *
            (theta m ^ s / (convDen m l ^ s *
              (convDen m l + theta m * convDenPrev m l) ^ s)) := by
            rw [hA_pow, hq_pow, div_eq_mul_inv, mul_inv]
            ring
  have hfrac_ge :
      (m : ℝ) / ((M : ℝ) + 2) ≤
        (convDen m l + theta m * convDenPrev m l) /
          (((M : ℝ) + 1) * theta m ^ 2 * convDen m l + theta m * convDenPrev m l) := by
    have hA_pos : 0 < convDen m l + theta m * convDenPrev m l := by positivity
    have hden_le : ((M : ℝ) + 1) * theta m ^ 2 * convDen m l + theta m * convDenPrev m l ≤
        ((M : ℝ) + 2) * theta m ^ 2 * (convDen m l + theta m * convDenPrev m l) := by
      have h1 : theta m * convDenPrev m l ≤ theta m ^ 2 * convDen m l := by
        calc
          theta m * convDenPrev m l ≤ theta m * (theta m * convDen m l) := by gcongr
          _ = theta m ^ 2 * convDen m l := by ring
      have h2 : 0 ≤ ((M : ℝ) + 2) * theta m ^ 3 * convDenPrev m l := by positivity
      calc
        ((M : ℝ) + 1) * theta m ^ 2 * convDen m l + theta m * convDenPrev m l
          ≤ ((M : ℝ) + 1) * theta m ^ 2 * convDen m l + theta m ^ 2 * convDen m l := by linarith
        _ = ((M : ℝ) + 2) * theta m ^ 2 * convDen m l := by ring
        _ ≤ ((M : ℝ) + 2) * theta m ^ 2 * convDen m l +
              ((M : ℝ) + 2) * theta m ^ 3 * convDenPrev m l := by linarith
        _ = ((M : ℝ) + 2) * theta m ^ 2 * (convDen m l + theta m * convDenPrev m l) := by ring
    have hden_pos : 0 < ((M : ℝ) + 1) * theta m ^ 2 * convDen m l + theta m * convDenPrev m l := by
      positivity
    have heq_m : (m : ℝ) / ((M : ℝ) + 2) =
        (convDen m l + theta m * convDenPrev m l) /
          (((M : ℝ) + 2) * theta m ^ 2 * (convDen m l + theta m * convDenPrev m l)) := by
      have hsq : (m : ℝ) * theta m ^ 2 = 1 := mul_theta_sq hm
      calc
        (m : ℝ) / ((M : ℝ) + 2)
          = ((m : ℝ) * theta m ^ 2) / (((M : ℝ) + 2) * theta m ^ 2) := by
              rw [mul_div_mul_right _ _ (pow_ne_zero 2 hθ.ne')]
        _ = 1 / (((M : ℝ) + 2) * theta m ^ 2) := by rw [hsq]
        _ = (convDen m l + theta m * convDenPrev m l) /
              (((M : ℝ) + 2) * theta m ^ 2 * (convDen m l + theta m * convDenPrev m l)) := by
              rw [← mul_div_mul_right 1 _ hA_pos.ne', one_mul]
    rw [heq_m]
    exact div_le_div_of_nonneg_left hA_pos.le hden_pos hden_le
  have hprod_le_one :
      (2 * (M : ℝ) * ((M : ℝ) + 1) / (m : ℝ)) ^ (1 - s) * (1 - (m : ℝ) / ((M : ℝ) + 2)) ≤ 1 := by
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (lt_of_lt_of_le hm hM)
    have hpos_arg : 0 < 2 * (M : ℝ) * ((M : ℝ) + 1) / (m : ℝ) := by positivity
    have hpos_sub : 0 < 1 - (m : ℝ) / ((M : ℝ) + 2) := by linarith
    have hlog_le : (1 - s) * Real.log (2 * (M : ℝ) * ((M : ℝ) + 1) / (m : ℝ)) ≤
        -Real.log (1 - (m : ℝ) / ((M : ℝ) + 2)) := by
      have h1 : (1 - s) * Real.log (2 * (M : ℝ) * ((M : ℝ) + 1) / (m : ℝ)) =
          (m : ℝ) / ((M : ℝ) + 2) := by
        simp only [s, sub_sub_cancel]
        exact div_mul_cancel₀ _ hlog_pos.ne'
      rw [h1]
      exact self_le_neg_log_one_sub hfrac_lt
    rw [← Real.exp_log hpos_arg, ← Real.exp_mul, ← Real.exp_log hpos_sub, ← Real.exp_add]
    exact (Real.exp_le_exp.mpr (by linarith)).trans_eq Real.exp_zero
  have hprod_actual :
      (2 * (M : ℝ) * ((M : ℝ) + 1) / (m : ℝ)) ^ (1 - s) *
        (1 - (convDen m l + theta m * convDenPrev m l) /
          (((M : ℝ) + 1) * theta m ^ 2 * convDen m l + theta m * convDenPrev m l)) ≤ 1 := by
    have h1 : 1 - (convDen m l + theta m * convDenPrev m l) /
          (((M : ℝ) + 1) * theta m ^ 2 * convDen m l + theta m * convDenPrev m l) ≤
        1 - (m : ℝ) / ((M : ℝ) + 2) := by
      linarith
    exact (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by positivity) (1 - s))).trans
      hprod_le_one
  calc
    ∑ k ∈ Finset.Icc m M, Metric.diam (cylinder m (l ++ [k])) ^ s
      ≤ (theta m ^ s *
          ((2 * (M : ℝ) * theta m * convDen m l) ^ (1 - s) *
            (((M : ℝ) + 1) * theta m * (convDen m l + theta m * convDenPrev m l)) ^ (1 - s)) *
          (1 / (convDen m l * (convDen m l + theta m * convDenPrev m l)))) *
          (1 - (convDen m l + theta m * convDenPrev m l) /
            (((M : ℝ) + 1) * theta m ^ 2 * convDen m l + theta m * convDenPrev m l)) := by
        have := hsum_le
        linarith
    _ = ((2 * (M : ℝ) * ((M : ℝ) + 1) / (m : ℝ)) ^ (1 - s) *
          (1 - (convDen m l + theta m * convDenPrev m l) /
            (((M : ℝ) + 1) * theta m ^ 2 * convDen m l + theta m * convDenPrev m l))) *
          Metric.diam (cylinder m l) ^ s := by
        rw [hmain_eq]
        ring
    _ ≤ 1 * Metric.diam (cylinder m l) ^ s :=
        mul_le_mul_of_nonneg_right hprod_actual (Real.rpow_nonneg Metric.diam_nonneg s)
    _ = Metric.diam (cylinder m l) ^ s := one_mul _

/-- **Two-sided Jarník bounds for $E_M$**: for any $m \ge 1$ and $M > 2m + 1$,
$$1 - \frac{2(m + 1)}{(M + 1)\log(m + 1)} \le \dim_H(E_M) \le
1 - \frac{m}{(M + 2)\log\!\left(\frac{2M(M+1)}{m}\right)}.$$ -/
theorem dimH_exceptionalBounded_bounds {m M : ℕ} (hm : 1 ≤ m) (hM : 2 * m + 1 < M) :
    ENNReal.ofReal (1 - 2 * ((m : ℝ) + 1) / ((M : ℝ) + 1) / Real.log ((m : ℝ) + 1)) ≤
      dimH (exceptionalBounded m M) ∧
    dimH (exceptionalBounded m M) ≤
      ENNReal.ofReal
        (1 - (m : ℝ) / ((M : ℝ) + 2) /
          Real.log (2 * (M : ℝ) * ((M : ℝ) + 1) / (m : ℝ))) :=
  ⟨dimH_exceptionalBounded_ge hm hM, dimH_exceptionalBounded_le hm (by omega)⟩

/-- **Full Hausdorff dimension of badly approximable $\theta$-expansions**: for any $m \ge 1$,
the set $E = \{x \in \Omega : \sup_{n \ge 1} a_n(x) < +\infty\}$ satisfies $\dim_H(E) = 1$. -/
theorem dimH_exceptionalBoundedSet_eq_one {m : ℕ} (hm : 1 ≤ m) :
    dimH (exceptionalBoundedSet m) = 1 := by
  refine le_antisymm ((dimH_mono (Set.subset_univ _)).trans_eq Real.dimH_univ) ?_
  have hm1_gt : (1 : ℝ) < (m : ℝ) + 1 := by
    have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    linarith
  have hlog_pos : 0 < Real.log ((m : ℝ) + 1) := Real.log_pos hm1_gt
  let lb : ℕ → ℝ≥0∞ := fun M ↦
    ENNReal.ofReal (1 - 2 * ((m : ℝ) + 1) / ((M : ℝ) + 1) / Real.log ((m : ℝ) + 1))
  have hle : ∀ᶠ M : ℕ in atTop, lb M ≤ dimH (exceptionalBoundedSet m) := by
    filter_upwards [eventually_gt_atTop (2 * m + 1)] with M hM
    have hsub : exceptionalBounded m M ⊆ exceptionalBoundedSet m :=
      fun x hx ↦ (mem_exceptionalBoundedSet_iff hm).mpr ⟨M, by omega, hx⟩
    exact (dimH_exceptionalBounded_ge hm hM).trans (dimH_mono hsub)
  have htend : Tendsto lb atTop (𝓝 (1 : ℝ≥0∞)) := by
    have hinv : Tendsto (fun M : ℕ ↦ ((M : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hrem : Tendsto
        (fun M : ℕ ↦ (2 * ((m : ℝ) + 1) / Real.log ((m : ℝ) + 1)) * ((M : ℝ) + 1)⁻¹)
        atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hinv
    have hreal : Tendsto
        (fun M : ℕ ↦ 1 - 2 * ((m : ℝ) + 1) / ((M : ℝ) + 1) / Real.log ((m : ℝ) + 1))
        atTop (𝓝 1) := by
      have heq :
          (fun M : ℕ ↦ 1 - 2 * ((m : ℝ) + 1) / ((M : ℝ) + 1) / Real.log ((m : ℝ) + 1)) =
          fun M : ℕ ↦
            1 - (2 * ((m : ℝ) + 1) / Real.log ((m : ℝ) + 1)) * ((M : ℝ) + 1)⁻¹ := by
        ext M
        ring
      rw [heq]
      simpa using tendsto_const_nhds.sub hrem
    simpa [lb, ENNReal.ofReal_one] using ENNReal.tendsto_ofReal hreal
  exact le_of_tendsto htend hle

/-- **Strict improvement over Jarník's regular continued fraction bounds**: for $m = 1$
($\theta = 1$) and every $M > 8$, the lower bound $1 - \frac{4}{(M + 1)\log 2}$ strictly exceeds
Jarník's lower bound $1 - \frac{4}{M\log 2}$ and the upper bound
$1 - \frac{1}{(M + 2)\log(2M(M+1))}$ is strictly smaller than Jarník's upper bound
$1 - \frac{1}{8M\log M}$. -/
theorem jarnik_rcf_bounds_strict_improvement {M : ℕ} (hM : 8 < M) :
    1 - 4 / ((M : ℝ) * Real.log 2) < 1 - 4 / ((M : ℝ) + 1) / Real.log 2 ∧
      1 - 1 / ((M : ℝ) + 2) / Real.log (2 * (M : ℝ) * ((M : ℝ) + 1)) <
        1 - 1 / (8 * (M : ℝ) * Real.log (M : ℝ)) := by
  have hM9 : (9 : ℝ) ≤ M := by exact_mod_cast hM
  have hM_pos : (0 : ℝ) < M := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · rw [div_div]
    have hlt : 4 / (((M : ℝ) + 1) * Real.log 2) < 4 / ((M : ℝ) * Real.log 2) :=
      div_lt_div_of_pos_left (by norm_num) (mul_pos hM_pos hlog2)
        (mul_lt_mul_of_pos_right (by linarith) hlog2)
    linarith
  · rw [div_div]
    have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
    have hquad : 2 * ((M : ℝ) + 1) < (M : ℝ) ^ 2 := by nlinarith
    have hcub : 2 * (M : ℝ) * ((M : ℝ) + 1) < (M : ℝ) ^ 3 := by
      calc
        2 * (M : ℝ) * ((M : ℝ) + 1) = (M : ℝ) * (2 * ((M : ℝ) + 1)) := by ring
        _ < (M : ℝ) * (M : ℝ) ^ 2 := mul_lt_mul_of_pos_left hquad hM_pos
        _ = (M : ℝ) ^ 3 := by ring
    have hlog_lt : Real.log (2 * (M : ℝ) * ((M : ℝ) + 1)) < 3 * Real.log (M : ℝ) := by
      calc
        Real.log (2 * (M : ℝ) * ((M : ℝ) + 1))
          < Real.log ((M : ℝ) ^ 3) := Real.log_lt_log (by positivity) hcub
        _ = 3 * Real.log (M : ℝ) := by
          rw [Real.log_pow]
          norm_num
    have hlog2M_pos : 0 < Real.log (2 * (M : ℝ) * ((M : ℝ) + 1)) := Real.log_pos (by nlinarith)
    have hden_lt :
        ((M : ℝ) + 2) * Real.log (2 * (M : ℝ) * ((M : ℝ) + 1)) <
          8 * (M : ℝ) * Real.log (M : ℝ) := by
      calc
        ((M : ℝ) + 2) * Real.log (2 * (M : ℝ) * ((M : ℝ) + 1))
          < ((M : ℝ) + 2) * (3 * Real.log (M : ℝ)) :=
            mul_lt_mul_of_pos_left hlog_lt (by positivity)
        _ < 8 * (M : ℝ) * Real.log (M : ℝ) := by nlinarith
    have hdiv :
        1 / (8 * (M : ℝ) * Real.log (M : ℝ)) <
          1 / (((M : ℝ) + 2) * Real.log (2 * (M : ℝ) * ((M : ℝ) + 1))) :=
      one_div_lt_one_div_of_lt (mul_pos (by positivity) hlog2M_pos) hden_lt
    linarith

/-- Boundary witness showing that the intermediate strict inequality $q_{n-2} < M q_{n-2}$ fails
when $M = m = 1$ ($l = [1]$, $q_0 = 1$) and when $n = 1$ ($l = []$, $q_{-1} = 0$). -/
theorem counterexample_prop_3_4_step_not_strict :
    (∀ a ∈ ([1] : List ℕ), 1 ≤ a ∧ a ≤ 1) ∧
      ¬ (convDenPrev 1 [1] < (1 : ℝ) * convDenPrev 1 [1]) ∧
      ¬ (convDenPrev 1 [] < (1 : ℝ) * convDenPrev 1 []) := by
  refine ⟨by simp, ?_, by simp⟩
  rw [convDenPrev_of_ne_nil (List.cons_ne_nil 1 []), List.dropLast_singleton, convDen_nil]
  norm_num

end Papers.arxiv_2309_12662
