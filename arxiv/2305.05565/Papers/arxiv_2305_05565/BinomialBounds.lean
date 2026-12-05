module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Arpino, Daniil Dmitriev, Nicolo
   Grometto, "Greedy Heuristics and Linear Relaxations for the Random Hitting Set Problem",
   arXiv:2305.05565 (v1), https://arxiv.org/abs/2305.05565v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05565.Defs

/-!
# Finite-Sample and Asymptotic Binomial Bounds and Monotonicity

Finite-sample and asymptotic binomial probability-mass lower bounds, together with binomial
point-mass and upper-tail monotonicity under standard Lean axioms:

- **Binomial PMF lower bounds**: elementary Stirling upper bound on `k!`, falling-factorial lower
  bound, finite-sample lower bounds on `Bin(m, p).real {r}`, and asymptotic logarithmic lower
  bounds for `⌈a n⌉₊` and `⌊a n⌋₊` in both the small-`b` (`C * a * p ≤ b`) and large-`b`
  (`b ≫ a * p`) regimes.
- **Binomial monotonicity**: mode-tail singleton monotonicity in outcome `r` and trial count `m`
  above `m * p`, plus unconditional stochastic upper-tail dominance in trial count `m`.

## Main declarations

- `Papers.arxiv_2305_05565.factorial_le_exp_mul_self_mul_div_exp_pow`,
  `Papers.arxiv_2305_05565.pow_sub_add_one_le_factorial_mul_choose`,
  `Papers.arxiv_2305_05565.binomial_real_singleton_ge_of_pos`,
  `Papers.arxiv_2305_05565.binomial_real_singleton_ge_of_sq_le`
- `Papers.arxiv_2305_05565.eventually_log_binomial_real_ceil_ge_small_b`,
  `Papers.arxiv_2305_05565.eventually_log_binomial_real_floor_ge_small_b`,
  `Papers.arxiv_2305_05565.eventually_log_binomial_real_floor_floor_ge_small_b`,
  `Papers.arxiv_2305_05565.eventually_log_binomial_real_ceil_ge_large_b`,
  `Papers.arxiv_2305_05565.eventually_log_binomial_real_floor_ge_large_b`,
  `Papers.arxiv_2305_05565.eventually_log_binomial_real_floor_floor_ge_large_b`,
  `Papers.arxiv_2305_05565.binomial_real_singleton_succ_le`,
  `Papers.arxiv_2305_05565.binomial_real_singleton_pred_le`,
  `Papers.arxiv_2305_05565.binomial_real_singleton_mono_left`,
  `Papers.arxiv_2305_05565.binomial_real_Ici_mono_left`

## Source correspondence

- `arXiv:2305.05565v1`, Appendix A.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory unitInterval NNReal ENNReal

namespace Papers.arxiv_2305_05565

/-! ### Section 1: Finite-Sample and Asymptotic Binomial PMF Lower Bounds -/

section BinomialLowerBounds

/-- Elementary Stirling upper bound `(k.factorial : ℝ) ≤ e * k * (k / e) ^ k` for all `1 ≤ k`. -/
theorem factorial_le_exp_mul_self_mul_div_exp_pow {k : ℕ} (hk : 1 ≤ k) :
    (k.factorial : ℝ) ≤ Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k := by
  induction k, hk using Nat.le_induction with
  | base =>
      simp only [Nat.factorial_one, Nat.cast_one, pow_one]
      rw [mul_one, mul_div_cancel₀ _ (Real.exp_pos 1).ne']
  | succ k hk ih =>
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
      have hstep : (k : ℝ) / (k + 1 : ℝ) ≤ Real.exp (-(1 / (k + 1 : ℝ))) := by
        have h1 := Real.add_one_le_exp (-(1 / (k + 1 : ℝ)))
        have h2 : -(1 / (k + 1 : ℝ)) + 1 = (k : ℝ) / (k + 1 : ℝ) := by field_simp; ring
        linarith
      have hpow : ((k : ℝ) / (k + 1 : ℝ)) ^ (k + 1) ≤ Real.exp (-1) := by
        refine (pow_le_pow_left₀ (by positivity) hstep (k + 1)).trans_eq ?_
        rw [← Real.exp_nat_mul]
        congr 1; push_cast; field_simp
      have hexp_pow : (k : ℝ) ^ (k + 1) * Real.exp 1 ≤ (k + 1 : ℝ) ^ (k + 1) := by
        rw [div_pow, div_le_iff₀ (pow_pos hk1_pos (k + 1)), Real.exp_neg] at hpow
        exact (le_inv_mul_iff₀' (Real.exp_pos 1)).mp (by simpa [mul_comm] using hpow)
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      refine (mul_le_mul_of_nonneg_left ih hk1_pos.le).trans ?_
      rw [div_pow, div_pow, pow_succ (Real.exp 1) k]
      have hden : 0 < Real.exp 1 ^ k := pow_pos (Real.exp_pos 1) k
      have h1 : (k + 1 : ℝ) * (Real.exp 1 * (k : ℝ) * ((k : ℝ) ^ k / Real.exp 1 ^ k)) =
          (k + 1 : ℝ) * ((k : ℝ) ^ (k + 1) * Real.exp 1) / Real.exp 1 ^ k := by
        rw [pow_succ (k : ℝ) k]; ring
      have h2 : Real.exp 1 * (k + 1 : ℝ) * ((k + 1 : ℝ) ^ (k + 1) /
          (Real.exp 1 ^ k * Real.exp 1)) =
          (k + 1 : ℝ) * (k + 1 : ℝ) ^ (k + 1) / Real.exp 1 ^ k := by
        field_simp [(Real.exp_pos 1).ne']
      rw [h1, h2]
      gcongr

/-- Falling-factorial lower bound `(m - r + 1) ^ r ≤ r! * m.choose r` for `r ≤ m`. -/
theorem pow_sub_add_one_le_factorial_mul_choose {m r : ℕ} (hrm : r ≤ m) :
    ((m - r + 1 : ℕ) : ℝ) ^ r ≤ (r.factorial : ℝ) * (m.choose r : ℝ) := by
  exact_mod_cast (by
    induction r generalizing m with
    | zero => simp
    | succ r ih =>
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        have hrk : r ≤ k := by omega
        have hid : (r + 1).factorial * (k + 1).choose (r + 1) =
            (k + 1) * (r.factorial * k.choose r) := by
          rw [Nat.factorial_succ, mul_assoc, mul_comm (r.factorial) _, ← mul_assoc,
            ← mul_comm ((k + 1).choose (r + 1)) (r + 1), ← Nat.add_one_mul_choose_eq k r]
          ring
        rw [hid, pow_succ', show k + 1 - (r + 1) + 1 = k - r + 1 by omega]
        exact Nat.mul_le_mul (by omega) (ih hrk) :
    (m - r + 1) ^ r ≤ r.factorial * m.choose r)

/-- Unconditional finite-sample lower bound on `Bin(m, p).real {r}` for `1 ≤ r ≤ m`. -/
theorem binomial_real_singleton_ge_of_pos {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m)
    (p : unitInterval) :
    (1 / (Real.exp 1 * (r : ℝ))) *
        (((m - r + 1 : ℕ) : ℝ) * Real.exp 1 * (p : ℝ) / (r : ℝ)) ^ r *
        (1 - (p : ℝ)) ^ (m - r) ≤
      Bin(m, p).real {r} := by
  rw [binomial_real_singleton]
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hch : (1 / (Real.exp 1 * (r : ℝ))) * (((m - r + 1 : ℕ) : ℝ) * Real.exp 1 / (r : ℝ)) ^ r ≤
      (m.choose r : ℝ) := by
    have hfac := factorial_le_exp_mul_self_mul_div_exp_pow hr1
    have hpow := pow_sub_add_one_le_factorial_mul_choose hrm
    have halg : (1 / (Real.exp 1 * (r : ℝ))) *
        (((m - r + 1 : ℕ) : ℝ) * Real.exp 1 / (r : ℝ)) ^ r *
        (Real.exp 1 * (r : ℝ) * ((r : ℝ) / Real.exp 1) ^ r) =
        ((m - r + 1 : ℕ) : ℝ) ^ r := by
      rw [div_pow, mul_pow, div_pow]
      field_simp [hr_pos.ne', he_pos.ne']
    have hfac_pos : 0 < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
    refine le_of_mul_le_mul_right ?_ hfac_pos
    exact ((mul_le_mul_of_nonneg_left hfac (by positivity)).trans_eq halg).trans
      (hpow.trans_eq (mul_comm _ _))
  have hrewrite : (1 / (Real.exp 1 * (r : ℝ))) *
      (((m - r + 1 : ℕ) : ℝ) * Real.exp 1 * (p : ℝ) / (r : ℝ)) ^ r =
      (1 / (Real.exp 1 * (r : ℝ))) *
      (((m - r + 1 : ℕ) : ℝ) * Real.exp 1 / (r : ℝ)) ^ r * (p : ℝ) ^ r := by
    rw [show ((m - r + 1 : ℕ) : ℝ) * Real.exp 1 * (p : ℝ) / (r : ℝ) =
        (((m - r + 1 : ℕ) : ℝ) * Real.exp 1 / (r : ℝ)) * (p : ℝ) by ring, mul_pow, mul_assoc]
  rw [hrewrite]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hch (pow_nonneg (unitInterval.nonneg p) r))
    (pow_nonneg (sub_nonneg.mpr (unitInterval.le_one p)) (m - r))

/-- Finite-sample lower bound on `Bin(m, p).real {r}` in terms of `m * e * p / r` for `1 ≤ r` and
`r ^ 2 ≤ m`. -/
theorem binomial_real_singleton_ge_of_sq_le {m r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ^ 2 ≤ m)
    (p : unitInterval) :
    ((1 - (r : ℝ) ^ 2 / (m : ℝ)) / (Real.exp 1 * (r : ℝ))) *
        ((m : ℝ) * Real.exp 1 * (p : ℝ) / (r : ℝ)) ^ r *
        (1 - (p : ℝ)) ^ (m - r) ≤
      Bin(m, p).real {r} := by
  have hrm : r ≤ m := (Nat.le_self_pow two_ne_zero r).trans hr2
  have hm1 : 1 ≤ m := hr1.trans hrm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  refine (le_trans ?_ (binomial_real_singleton_ge_of_pos hr1 hrm p))
  have hbern : (1 - (r : ℝ) ^ 2 / (m : ℝ)) * (m : ℝ) ^ r ≤ ((m - r + 1 : ℕ) : ℝ) ^ r := by
    have ha : -1 ≤ -(((r - 1 : ℕ) : ℝ) / (m : ℝ)) := by
      rw [neg_le_neg_iff]
      exact div_le_one_of_le₀ (Nat.cast_le.mpr ((Nat.sub_le r 1).trans hrm)) hm_pos.le
    have hb := one_add_mul_le_pow (by linarith : -2 ≤ -(((r - 1 : ℕ) : ℝ) / (m : ℝ))) r
    have h1 : 1 - (r : ℝ) ^ 2 / (m : ℝ) ≤ 1 + (r : ℝ) * -(((r - 1 : ℕ) : ℝ) / (m : ℝ)) := by
      have hr_le : (r : ℝ) * ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le r 1)) hr_pos.le
      have : (r : ℝ) * -(((r - 1 : ℕ) : ℝ) / (m : ℝ)) =
          -(((r : ℝ) * ((r - 1 : ℕ) : ℝ)) / (m : ℝ)) := by ring
      rw [this, sub_eq_add_neg]; gcongr
    have h2 : 1 + -(((r - 1 : ℕ) : ℝ) / (m : ℝ)) = ((m - r + 1 : ℕ) : ℝ) / (m : ℝ) := by
      have hcast1 : ((m - r + 1 : ℕ) : ℝ) = (m : ℝ) - (r : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hrm, Nat.cast_one]
      have hcast2 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
        rw [Nat.cast_sub hr1, Nat.cast_one]
      rw [hcast1, hcast2]; field_simp [hm_pos.ne']; ring
    rw [h2, div_pow] at hb
    exact (le_div_iff₀ (pow_pos hm_pos r)).mp (h1.trans hb)
  have hfactor : ((1 - (r : ℝ) ^ 2 / (m : ℝ)) / (Real.exp 1 * (r : ℝ))) *
      ((m : ℝ) * Real.exp 1 * (p : ℝ) / (r : ℝ)) ^ r =
      (1 / (Real.exp 1 * (r : ℝ))) * ((1 - (r : ℝ) ^ 2 / (m : ℝ)) * (m : ℝ) ^ r) *
        (Real.exp 1 * (p : ℝ) / (r : ℝ)) ^ r := by
    rw [show (m : ℝ) * Real.exp 1 * (p : ℝ) / (r : ℝ) =
        (m : ℝ) * (Real.exp 1 * (p : ℝ) / (r : ℝ)) by ring, mul_pow]
    ring
  have hfactor2 : (1 / (Real.exp 1 * (r : ℝ))) *
      (((m - r + 1 : ℕ) : ℝ) * Real.exp 1 * (p : ℝ) / (r : ℝ)) ^ r =
      (1 / (Real.exp 1 * (r : ℝ))) * ((m - r + 1 : ℕ) : ℝ) ^ r *
        (Real.exp 1 * (p : ℝ) / (r : ℝ)) ^ r := by
    rw [show ((m - r + 1 : ℕ) : ℝ) * Real.exp 1 * (p : ℝ) / (r : ℝ) =
        ((m - r + 1 : ℕ) : ℝ) * (Real.exp 1 * (p : ℝ) / (r : ℝ)) by ring, mul_pow]
    ring
  have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have h1p0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr (unitInterval.le_one p)
  rw [hfactor, hfactor2]
  gcongr

private lemma cramer_rate_lb_of_ge {C u : ℝ} (hC : 1 < C) (hu : C ≤ u) :
    (Real.log C - 1 + 1 / C) ≤ Real.log u - 1 + 1 / u ∧
      0 < Real.log C - 1 + 1 / C ∧
      min ((Real.log C - 1 + 1 / C) / 2) (1 / 2) * Real.log u ≤ Real.log u - 1 + 1 / u := by
  have hC_pos : 0 < C := by linarith
  have hu_pos : 0 < u := hC_pos.trans_le hu
  have hγ_pos : 0 < Real.log C - 1 + 1 / C := by
    have hlt := Real.add_one_lt_exp (show -Real.log C ≠ 0 by
      exact neg_ne_zero.mpr (Real.log_pos hC).ne')
    rw [Real.exp_neg, Real.exp_log hC_pos, ← one_div] at hlt
    linarith
  have hmono : Real.log C - 1 + 1 / C ≤ Real.log u - 1 + 1 / u := by
    have hlog : 1 - C / u ≤ Real.log (u / C) := by
      have h := Real.one_sub_inv_le_log_of_pos (div_pos hu_pos hC_pos)
      rwa [inv_div] at h
    have hfrac : 1 / C - 1 / u ≤ 1 - C / u := by
      have h1 : 1 / C - 1 / u = (u - C) / (C * u) := by field_simp [hC_pos.ne', hu_pos.ne']
      have h2 : 1 - C / u = (u - C) / u := by field_simp [hu_pos.ne']
      rw [h1, h2]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hu) hu_pos (by nlinarith)
    rw [Real.log_div hu_pos.ne' hC_pos.ne'] at hlog
    linarith
  refine ⟨hmono, hγ_pos, ?_⟩
  by_cases hlog2 : Real.log u ≤ 2
  · have hmin : min ((Real.log C - 1 + 1 / C) / 2) (1 / 2) ≤ (Real.log C - 1 + 1 / C) / 2 :=
      min_le_left _ _
    have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
    calc min ((Real.log C - 1 + 1 / C) / 2) (1 / 2) * Real.log u
        ≤ ((Real.log C - 1 + 1 / C) / 2) * 2 :=
          mul_le_mul hmin hlog2 hlog_nn (by linarith)
      _ = Real.log C - 1 + 1 / C := by ring
      _ ≤ Real.log u - 1 + 1 / u := hmono
  · push Not at hlog2
    have hmin : min ((Real.log C - 1 + 1 / C) / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    calc min ((Real.log C - 1 + 1 / C) / 2) (1 / 2) * Real.log u
        ≤ (1 / 2) * Real.log u := mul_le_mul_of_nonneg_right hmin (by linarith)
      _ ≤ Real.log u - 1 + 1 / u := by linarith [one_div_pos.mpr hu_pos]

private lemma log_binomial_real_ge_small_b_step
    {a b : ℝ} {p : unitInterval} {M R : ℕ} {C η : ℝ}
    (ha : 0 < a) (hp : 0 < (p : ℝ)) (hMn : |(M : ℝ) - a| ≤ 1) (hRn : |(R : ℝ) - b| ≤ 1)
    (hC : 1 < C) (hCbn : C * (a * (p : ℝ)) ≤ b) (hη : 0 < η)
    (hb4 : 4 ≤ b)
    (hb_c0 : 1 / (min ((Real.log C - 1 + 1 / C) / 2) (1 / 2) * (η / 5)) ≤ b)
    (hb_γ : 2 / ((Real.log C - 1 + 1 / C) * (η / 5)) ≤ b)
    (ha_ge : 4 ≤ a) (hba_lt : b / Real.sqrt a < 1 / 4)
    (hp_half : (p : ℝ) < 1 / 2)
    (hp_γε : (p : ℝ) < (Real.log C - 1 + 1 / C) * (η / 5) / 4)
    (hlogb_lt : Real.log (4 * Real.exp 1 * (b + 1)) / b < (Real.log C - 1 + 1 / C) * (η / 5))
    (hratio_lt : |((R : ℝ) / b) * Real.log (((R : ℝ) / b) / ((M : ℝ) / a))| <
      (Real.log C - 1 + 1 / C) * (η / 5)) :
    -(1 + η) * (b * Real.log (b / (a * (p : ℝ))) - b + a * (p : ℝ)) ≤
      Real.log (Bin(M, p).real {R}) := by
  set γ := Real.log C - 1 + 1 / C
  set c₀ := min (γ / 2) (1 / 2)
  set ε := η / 5
  have hγ_pos : 0 < γ := (cramer_rate_lb_of_ge hC le_rfl).2.1
  have hc₀_pos : 0 < c₀ := lt_min (half_pos hγ_pos) (by norm_num)
  have hε : 0 < ε := by positivity
  have hb_pos : 0 < b := by linarith only [hb4]
  have hR1 : 1 ≤ R := by exact_mod_cast (by linarith only [abs_le.mp hRn, hb4] : (1 : ℝ) ≤ R)
  have hM_pos : 0 < (M : ℝ) := by linarith only [abs_le.mp hMn, ha_ge]
  have hR_pos : 0 < (R : ℝ) := Nat.cast_pos.mpr hR1
  have hR2_le : 2 * (R : ℝ) ^ 2 ≤ (M : ℝ) := by
    have hR_ub : (R : ℝ) ≤ 2 * b := by linarith only [abs_le.mp hRn, hb4]
    have hM_lb : a / 2 ≤ (M : ℝ) := by linarith only [abs_le.mp hMn, ha_ge]
    have hba_sq : b < Real.sqrt a / 4 :=
      (div_lt_iff₀ (Real.sqrt_pos.mpr ha)).mp hba_lt |>.trans_eq (by ring)
    have hb2_lt : b ^ 2 ≤ a / 16 := by
      have h := pow_le_pow_left₀ hb_pos.le hba_sq.le 2
      rwa [div_pow, Real.sq_sqrt ha.le, show (4 : ℝ) ^ 2 = 16 by norm_num] at h
    calc 2 * (R : ℝ) ^ 2 ≤ 2 * (2 * b) ^ 2 := by gcongr
      _ = 8 * b ^ 2 := by ring
      _ ≤ 8 * (a / 16) := by gcongr
      _ = a / 2 := by ring
      _ ≤ (M : ℝ) := hM_lb
  have hR2_nat : R ^ 2 ≤ M := by exact_mod_cast (by nlinarith only [hR2_le] : (R : ℝ) ^ 2 ≤ M)
  have h1_sub_R2 : 1 / 2 ≤ 1 - (R : ℝ) ^ 2 / (M : ℝ) := by
    rw [le_sub_comm, div_le_iff₀ hM_pos]; linarith only [hR2_le]
  have hpmf := binomial_real_singleton_ge_of_sq_le hR1 hR2_nat p
  have h1p_pos : 0 < 1 - (p : ℝ) := by linarith only [hp_half]
  have hpow_1p : (1 - (p : ℝ)) ^ M ≤ (1 - (p : ℝ)) ^ (M - R) :=
    pow_le_pow_of_le_one h1p_pos.le (sub_le_self 1 hp.le) (Nat.sub_le M R)
  have hexp_1p : Real.exp (-(M : ℝ) * (p : ℝ) / (1 - (p : ℝ))) ≤ (1 - (p : ℝ)) ^ M := by
    have hinv : 1 / (1 - (p : ℝ)) ≤ Real.exp ((p : ℝ) / (1 - (p : ℝ))) := by
      have h := Real.add_one_le_exp ((p : ℝ) / (1 - (p : ℝ)))
      have hid : (p : ℝ) / (1 - (p : ℝ)) + 1 = 1 / (1 - (p : ℝ)) := by
        field_simp [h1p_pos.ne']; ring
      linarith only [h, hid]
    have hbase : Real.exp (-((p : ℝ) / (1 - (p : ℝ)))) ≤ 1 - (p : ℝ) := by
      rw [Real.exp_neg]
      simpa [one_div] using inv_anti₀ (one_div_pos.mpr h1p_pos) hinv
    calc Real.exp (-(M : ℝ) * (p : ℝ) / (1 - (p : ℝ)))
        = (Real.exp (-((p : ℝ) / (1 - (p : ℝ))))) ^ M := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (1 - (p : ℝ)) ^ M := pow_le_pow_left₀ (Real.exp_pos _).le hbase M
  have hpmf2 : (1 / (2 * Real.exp 1 * (R : ℝ))) *
      ((M : ℝ) * Real.exp 1 * (p : ℝ) / (R : ℝ)) ^ R *
      Real.exp (-(M : ℝ) * (p : ℝ) / (1 - (p : ℝ))) ≤ Bin(M, p).real {R} := by
    refine le_trans ?_ hpmf
    have hcoef : 1 / (2 * Real.exp 1 * (R : ℝ)) ≤
        (1 - (R : ℝ) ^ 2 / (M : ℝ)) / (Real.exp 1 * (R : ℝ)) := by
      rw [show 1 / (2 * Real.exp 1 * (R : ℝ)) = (1 / 2) / (Real.exp 1 * (R : ℝ)) by ring]
      exact div_le_div_of_nonneg_right h1_sub_R2 (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_right hcoef (by positivity))
      (hexp_1p.trans hpow_1p) (Real.exp_pos _).le (by positivity)
  have hlog_pmf := Real.log_le_log (by positivity) hpmf2
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub,
    Real.log_pow, Real.log_exp] at hlog_pmf
  have hlog_term : (R : ℝ) * Real.log ((M : ℝ) * Real.exp 1 * (p : ℝ) / (R : ℝ)) =
      -((R : ℝ) * Real.log ((R : ℝ) / ((M : ℝ) * (p : ℝ)))) + (R : ℝ) := by
    have h1 : (M : ℝ) * Real.exp 1 * (p : ℝ) / (R : ℝ) =
        Real.exp 1 / ((R : ℝ) / ((M : ℝ) * (p : ℝ))) := by
      field_simp [hM_pos.ne', hp.ne']
    rw [h1, Real.log_div (Real.exp_pos 1).ne' (by positivity), Real.log_exp]; ring
  rw [hlog_term] at hlog_pmf
  set u := b / (a * (p : ℝ))
  have hu_ge : C ≤ u := (le_div_iff₀ (mul_pos ha hp)).mpr hCbn
  obtain ⟨hu_γ, _, hu_c0⟩ := cramer_rate_lb_of_ge hC hu_ge
  set I' := b * Real.log u - b + a * (p : ℝ)
  have hI_eq : I' = b * (Real.log u - 1 + 1 / u) := by
    dsimp [I', u]; field_simp [ha.ne', hp.ne', hb_pos.ne']
  have hI_ge_γb : γ * b ≤ I' := by
    rw [hI_eq, mul_comm]; exact mul_le_mul_of_nonneg_left hu_γ hb_pos.le
  have hI_ge_c0 : c₀ * b * Real.log u ≤ I' := by
    rw [hI_eq]; linarith only [mul_le_mul_of_nonneg_left hu_c0 hb_pos.le]
  have herr1 : Real.log (2 * Real.exp 1 * (R : ℝ)) ≤ ε * I' := by
    have hR_le : 2 * Real.exp 1 * (R : ℝ) ≤ 4 * Real.exp 1 * (b + 1) :=
      mul_le_mul (by linarith only [Real.exp_pos 1]) (by linarith only [abs_le.mp hRn])
        (Nat.cast_nonneg R) (by positivity)
    have h1 := Real.log_le_log (by positivity) hR_le
    have h2 : Real.log (4 * Real.exp 1 * (b + 1)) < γ * ε * b := (div_lt_iff₀ hb_pos).mp hlogb_lt
    linarith only [h1, h2, mul_le_mul_of_nonneg_left hI_ge_γb hε.le]
  have herr2 : (M : ℝ) * (p : ℝ) / (1 - (p : ℝ)) - (M : ℝ) * (p : ℝ) ≤ ε * I' := by
    have hid : (M : ℝ) * (p : ℝ) / (1 - (p : ℝ)) - (M : ℝ) * (p : ℝ) =
        (M : ℝ) * (p : ℝ) * ((p : ℝ) / (1 - (p : ℝ))) := by
      field_simp [h1p_pos.ne']; ring
    have hMp_le : (M : ℝ) * (p : ℝ) ≤ 2 * b := by
      have hMa2 : (M : ℝ) ≤ 2 * a := by linarith only [abs_le.mp hMn, ha_ge]
      have hap_le : a * (p : ℝ) ≤ b :=
        (le_mul_of_one_le_left (mul_pos ha hp).le hC.le).trans hCbn
      calc (M : ℝ) * (p : ℝ) ≤ (2 * a) * (p : ℝ) := mul_le_mul_of_nonneg_right hMa2 hp.le
        _ = 2 * (a * (p : ℝ)) := by ring
        _ ≤ 2 * b := mul_le_mul_of_nonneg_left hap_le zero_le_two
    have hp_frac : (p : ℝ) / (1 - (p : ℝ)) ≤ 2 * (p : ℝ) := by
      rw [div_le_iff₀ h1p_pos]
      have h12 : (1 : ℝ) ≤ 2 * (1 - (p : ℝ)) := by linarith only [hp_half]
      calc (p : ℝ) = 1 * (p : ℝ) := (one_mul _).symm
        _ ≤ (2 * (1 - (p : ℝ))) * (p : ℝ) := mul_le_mul_of_nonneg_right h12 hp.le
        _ = 2 * (p : ℝ) * (1 - (p : ℝ)) := by ring
    rw [hid]
    calc (M : ℝ) * (p : ℝ) * ((p : ℝ) / (1 - (p : ℝ)))
        ≤ (2 * b) * (2 * (p : ℝ)) := mul_le_mul hMp_le hp_frac (by positivity) (by positivity)
      _ = 4 * b * (p : ℝ) := by ring
      _ ≤ 4 * b * (γ * ε / 4) := mul_le_mul_of_nonneg_left hp_γε.le (by positivity)
      _ = ε * (γ * b) := by ring
      _ ≤ ε * I' := mul_le_mul_of_nonneg_left hI_ge_γb hε.le
  have herr3 : ((R : ℝ) - b) * Real.log u ≤ ε * I' := by
    have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg (by linarith only [hC, hu_ge])
    have h1 : ((R : ℝ) - b) * Real.log u ≤ 1 * Real.log u :=
      mul_le_mul_of_nonneg_right (by linarith only [abs_le.mp hRn]) hlog_nn
    have h2 : (1 : ℝ) ≤ ε * (c₀ * b) := by
      have := (div_le_iff₀ (mul_pos hc₀_pos hε)).mp hb_c0; linarith only [this]
    calc ((R : ℝ) - b) * Real.log u ≤ 1 * Real.log u := h1
      _ ≤ (ε * (c₀ * b)) * Real.log u := mul_le_mul_of_nonneg_right h2 hlog_nn
      _ = ε * (c₀ * b * Real.log u) := by ring
      _ ≤ ε * I' := mul_le_mul_of_nonneg_left hI_ge_c0 hε.le
  have herr4 : (R : ℝ) * Real.log (((R : ℝ) / b) / ((M : ℝ) / a)) ≤ ε * I' := by
    have hmul := mul_lt_mul_of_pos_right (le_abs_self _ |>.trans_lt hratio_lt) hb_pos
    have hid : ((R : ℝ) / b) * Real.log (((R : ℝ) / b) / ((M : ℝ) / a)) * b =
        (R : ℝ) * Real.log (((R : ℝ) / b) / ((M : ℝ) / a)) := by
      field_simp [hb_pos.ne']
    rw [hid] at hmul
    linarith only [hmul, mul_le_mul_of_nonneg_left hI_ge_γb hε.le]
  have herr5 : -(R : ℝ) + b + ((M : ℝ) - a) * (p : ℝ) ≤ ε * I' := by
    have hle2 : -(R : ℝ) + b + ((M : ℝ) - a) * (p : ℝ) ≤ 2 := by
      have h1 : -(R : ℝ) + b ≤ 1 := by linarith only [abs_le.mp hRn]
      have h2 : ((M : ℝ) - a) * (p : ℝ) ≤ 1 * 1 :=
        mul_le_mul (by linarith only [abs_le.mp hMn]) (unitInterval.le_one _)
          (unitInterval.nonneg _) zero_le_one
      linarith only [h1, h2]
    have h2le : (2 : ℝ) ≤ ε * (γ * b) := by
      have := (div_le_iff₀ (mul_pos hγ_pos hε)).mp hb_γ; linarith only [this]
    exact hle2.trans (h2le.trans (mul_le_mul_of_nonneg_left hI_ge_γb hε.le))
  have hlog_split : (R : ℝ) * Real.log ((R : ℝ) / ((M : ℝ) * (p : ℝ))) =
      b * Real.log u + ((R : ℝ) - b) * Real.log u +
        (R : ℝ) * Real.log (((R : ℝ) / b) / ((M : ℝ) / a)) := by
    have harg : (R : ℝ) / ((M : ℝ) * (p : ℝ)) = u * (((R : ℝ) / b) / ((M : ℝ) / a)) := by
      dsimp [u]
      rw [div_div_eq_mul_div, div_mul_div_comm, ← mul_assoc b, mul_comm b ((R : ℝ) / b),
        div_mul_cancel₀ _ hb_pos.ne', mul_comm (R : ℝ) a,
        show a * (p : ℝ) * (M : ℝ) = a * ((M : ℝ) * (p : ℝ)) by ring,
        mul_div_mul_left _ _ ha.ne']
    rw [harg, Real.log_mul (div_pos hb_pos (mul_pos ha hp)).ne'
      (div_pos (div_pos hR_pos hb_pos) (div_pos hM_pos ha)).ne']
    ring
  rw [hlog_split] at hlog_pmf
  have h5_eq : -(1 + η) * I' = -I' - 5 * (ε * I') := by dsimp [ε]; ring
  set S := Real.log (2 * Real.exp 1 * (R : ℝ)) +
    ((M : ℝ) * (p : ℝ) / (1 - (p : ℝ)) - (M : ℝ) * (p : ℝ)) + ((R : ℝ) - b) * Real.log u +
    (R : ℝ) * Real.log (((R : ℝ) / b) / ((M : ℝ) / a)) +
    (-(R : ℝ) + b + ((M : ℝ) - a) * (p : ℝ))
  have hsum : S ≤ 5 * (ε * I') := by
    have h := add_le_add (add_le_add (add_le_add (add_le_add herr1 herr2) herr3) herr4) herr5
    dsimp [S]; linarith only [h]
  have hid_lhs : -I' - S = -Real.log (2 * Real.exp 1 * (R : ℝ)) +
      (-(b * Real.log u + ((R : ℝ) - b) * Real.log u +
        (R : ℝ) * Real.log (((R : ℝ) / b) / ((M : ℝ) / a))) + (R : ℝ)) +
      -(M : ℝ) * (p : ℝ) / (1 - (p : ℝ)) := by dsimp [I', S]; ring
  rw [← hid_lhs] at hlog_pmf
  change -(1 + η) * I' ≤ _
  exact h5_eq.le.trans ((sub_le_sub_left hsum (-I')).trans hlog_pmf)

private lemma eventually_log_binomial_real_ge_small_b_master
    {a b : ℕ → ℝ} {p : ℕ → unitInterval} {M R : ℕ → ℕ} {C η : ℝ}
    (ha_pos : ∀ᶠ n in Filter.atTop, 0 < a n)
    (hb_top : Filter.Tendsto b Filter.atTop Filter.atTop)
    (hba : Filter.Tendsto (fun n ↦ b n / Real.sqrt (a n)) Filter.atTop (nhds 0))
    (hp0 : Filter.Tendsto (fun n ↦ (p n : ℝ)) Filter.atTop (nhds 0))
    (hp_pos : ∀ᶠ n in Filter.atTop, 0 < (p n : ℝ))
    (hM : ∀ᶠ n in Filter.atTop, |(M n : ℝ) - a n| ≤ 1)
    (hR : ∀ᶠ n in Filter.atTop, |(R n : ℝ) - b n| ≤ 1)
    (hC : 1 < C) (hCb : ∀ᶠ n in Filter.atTop, C * (a n * (p n : ℝ)) ≤ b n)
    (hη : 0 < η) :
    ∀ᶠ n in Filter.atTop,
      -(1 + η) * (b n * Real.log (b n / (a n * (p n : ℝ))) - b n + a n * (p n : ℝ)) ≤
        Real.log (Bin(M n, p n).real {R n}) := by
  have hγ_pos : 0 < Real.log C - 1 + 1 / C := (cramer_rate_lb_of_ge hC le_rfl).2.1
  set γ := Real.log C - 1 + 1 / C
  set c₀ := min (γ / 2) (1 / 2)
  have ha_top : Filter.Tendsto a Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro K
    filter_upwards [ha_pos, hb_top.eventually_ge_atTop (max 1 (Real.sqrt (max 1 K))),
      hba.eventually_lt_const one_pos] with n ha hb hdiv
    have hsq_pos : 0 < Real.sqrt (a n) := Real.sqrt_pos.mpr ha
    have hlt1 : b n < Real.sqrt (a n) := (div_lt_one hsq_pos).mp hdiv
    have hge : Real.sqrt (max 1 K) ≤ Real.sqrt (a n) :=
      ((le_max_right _ _).trans hb).trans hlt1.le
    exact (le_max_right 1 K).trans ((Real.sqrt_le_sqrt_iff (by positivity)).mp hge)
  have hRb_one : Filter.Tendsto (fun n ↦ (R n : ℝ) / b n) Filter.atTop (nhds 1) := by
    have hsub0 : Filter.Tendsto (fun n ↦ ((R n : ℝ) - b n) / b n) Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' (hb_top.const_div_atTop (-1 : ℝ))
        (hb_top.const_div_atTop (1 : ℝ))
        (by filter_upwards [hb_top.eventually_gt_atTop 0, hR] with n hbn hRn
            exact div_le_div_of_nonneg_right (neg_le_of_abs_le hRn) hbn.le)
        (by filter_upwards [hb_top.eventually_gt_atTop 0, hR] with n hbn hRn
            exact div_le_div_of_nonneg_right (le_of_abs_le hRn) hbn.le)
    simpa using hsub0.add (tendsto_const_nhds (x := (1 : ℝ))) |>.congr' (by
      filter_upwards [hb_top.eventually_gt_atTop 0] with n hbn; field_simp [hbn.ne']; ring)
  have hMa_one : Filter.Tendsto (fun n ↦ (M n : ℝ) / a n) Filter.atTop (nhds 1) := by
    have hsub0 : Filter.Tendsto (fun n ↦ ((M n : ℝ) - a n) / a n) Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' (ha_top.const_div_atTop (-1 : ℝ))
        (ha_top.const_div_atTop (1 : ℝ))
        (by filter_upwards [ha_top.eventually_gt_atTop 0, hM] with n han hMn
            exact div_le_div_of_nonneg_right (neg_le_of_abs_le hMn) han.le)
        (by filter_upwards [ha_top.eventually_gt_atTop 0, hM] with n han hMn
            exact div_le_div_of_nonneg_right (le_of_abs_le hMn) han.le)
    simpa using hsub0.add (tendsto_const_nhds (x := (1 : ℝ))) |>.congr' (by
      filter_upwards [ha_top.eventually_gt_atTop 0] with n han; field_simp [han.ne']; ring)
  have hlog_ratio0 : Filter.Tendsto
      (fun n ↦ ((R n : ℝ) / b n) * Real.log (((R n : ℝ) / b n) / ((M n : ℝ) / a n)))
      Filter.atTop (nhds 0) := by
    have hdiv1 : Filter.Tendsto (fun n ↦ ((R n : ℝ) / b n) / ((M n : ℝ) / a n))
        Filter.atTop (nhds 1) := div_one (1 : ℝ) ▸ hRb_one.div hMa_one one_ne_zero
    have hlog1 : Filter.Tendsto
        (fun n ↦ Real.log (((R n : ℝ) / b n) / ((M n : ℝ) / a n))) Filter.atTop (nhds 0) :=
      Real.log_one ▸ (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv1
    exact mul_zero (1 : ℝ) ▸ hRb_one.mul hlog1
  have hlog_b0 : Filter.Tendsto (fun n ↦ Real.log (4 * Real.exp 1 * (b n + 1)) / b n)
      Filter.atTop (nhds 0) := by
    have hup : Filter.Tendsto (fun n ↦ (Real.log (8 * Real.exp 1) + 2 * Real.sqrt (b n)) / b n)
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n ↦ Real.log (8 * Real.exp 1) / b n)
          Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop hb_top
      have h2 : Filter.Tendsto (fun n ↦ (2 : ℝ) / Real.sqrt (b n)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hb_top)
      simpa using (h1.add h2).congr' (by
        filter_upwards [hb_top.eventually_gt_atTop 0] with n hbn
        rw [add_div]; congr 1; field_simp [(Real.sqrt_pos.mpr hbn).ne']; rw [Real.sq_sqrt hbn.le])
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [hb_top.eventually_ge_atTop 1] with n hbn
      exact div_nonneg (Real.log_nonneg (by nlinarith [Real.one_lt_exp_iff.mpr one_pos]))
        (by linarith)
    · filter_upwards [hb_top.eventually_ge_atTop 1] with n hbn
      have hb_pos : 0 < b n := by linarith
      have h8 : 4 * Real.exp 1 * (b n + 1) ≤ 8 * Real.exp 1 * b n := by
        nlinarith [Real.exp_pos 1]
      have hlog_le : Real.log (4 * Real.exp 1 * (b n + 1)) ≤
          Real.log (8 * Real.exp 1) + 2 * Real.sqrt (b n) := by
        refine (Real.log_le_log (by positivity) h8).trans ?_
        rw [Real.log_mul (by positivity) hb_pos.ne']
        have hsq_log : Real.log (b n) ≤ 2 * Real.sqrt (b n) := by
          have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hb_pos)
          have hsq : Real.log (Real.sqrt (b n)) = Real.log (b n) / 2 := Real.log_sqrt hb_pos.le
          linarith
        linarith
      exact div_le_div_of_nonneg_right hlog_le hb_pos.le
  set ε := η / 5
  have hε : 0 < ε := by positivity
  filter_upwards [ha_pos, hp_pos, hM, hR, hCb,
    hb_top.eventually_ge_atTop (max 4 (max (1 / (c₀ * ε)) (2 / (γ * ε)))),
    ha_top.eventually_ge_atTop 4,
    hba.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4),
    hp0.eventually_lt_const
      (lt_min (by norm_num) (by positivity) : (0 : ℝ) < min (1 / 2) (γ * ε / 4)),
    hlog_b0.eventually_lt_const (by positivity : (0 : ℝ) < γ * ε),
    (tendsto_norm_zero.comp hlog_ratio0).eventually_lt_const (by positivity : (0 : ℝ) < γ * ε)]
    with n ha hp hMn hRn hCbn hb_ge ha_ge hba_lt hp_lt hlogb_lt hratio_lt
  have hratio_abs :
      |((R n : ℝ) / b n) * Real.log (((R n : ℝ) / b n) / ((M n : ℝ) / a n))| < γ * ε := by
    simpa [Real.norm_eq_abs] using hratio_lt
  exact log_binomial_real_ge_small_b_step ha hp hMn hRn hC hCbn hη
    ((le_max_left _ _).trans hb_ge) (((le_max_left _ _).trans (le_max_right _ _)).trans hb_ge)
    (((le_max_right _ _).trans (le_max_right _ _)).trans hb_ge) ha_ge hba_lt
    (lt_of_lt_of_le hp_lt (min_le_left _ _)) (lt_of_lt_of_le hp_lt (min_le_right _ _))
    hlogb_lt hratio_abs

/-- Small-`b` asymptotic binomial PMF lower bound for `⌈a n⌉₊` and `⌈b n⌉₊`: under `a > 0`,
`1 ≪ b ≪ √a`, `0 < p ≪ 1`, and `C * (a * p) ≤ b` (`C > 1`), for every `η > 0`, eventually
`-(1 + η) * (b * log (b / (a * p)) - b + a * p) ≤ log (Bin(⌈a n⌉₊, p n).real {⌈b n⌉₊})`. -/
theorem eventually_log_binomial_real_ceil_ge_small_b
    {a b : ℕ → ℝ} {p : ℕ → unitInterval} {C η : ℝ}
    (ha_pos : ∀ᶠ n in Filter.atTop, 0 < a n)
    (hb_top : Filter.Tendsto b Filter.atTop Filter.atTop)
    (hba : Filter.Tendsto (fun n ↦ b n / Real.sqrt (a n)) Filter.atTop (nhds 0))
    (hp0 : Filter.Tendsto (fun n ↦ (p n : ℝ)) Filter.atTop (nhds 0))
    (hp_pos : ∀ᶠ n in Filter.atTop, 0 < (p n : ℝ))
    (hC : 1 < C) (hCb : ∀ᶠ n in Filter.atTop, C * (a n * (p n : ℝ)) ≤ b n)
    (hη : 0 < η) :
    ∀ᶠ n in Filter.atTop,
      -(1 + η) * (b n * Real.log (b n / (a n * (p n : ℝ))) - b n + a n * (p n : ℝ)) ≤
        Real.log (Bin(⌈a n⌉₊, p n).real {⌈b n⌉₊}) :=
  eventually_log_binomial_real_ge_small_b_master ha_pos hb_top hba hp0 hp_pos
    (ha_pos.mono fun n hn ↦ abs_le.mpr ⟨by linarith [Nat.le_ceil (a n)],
      by linarith [(Nat.ceil_lt_add_one hn.le).le]⟩)
    ((hb_top.eventually_gt_atTop 0).mono fun n hn ↦ abs_le.mpr ⟨by linarith [Nat.le_ceil (b n)],
      by linarith [(Nat.ceil_lt_add_one hn.le).le]⟩)
    hC hCb hη

/-- Small-`b` asymptotic binomial PMF lower bound for `⌊a n⌋₊` and `⌈b n⌉₊`. -/
theorem eventually_log_binomial_real_floor_ge_small_b
    {a b : ℕ → ℝ} {p : ℕ → unitInterval} {C η : ℝ}
    (ha_pos : ∀ᶠ n in Filter.atTop, 0 < a n)
    (hb_top : Filter.Tendsto b Filter.atTop Filter.atTop)
    (hba : Filter.Tendsto (fun n ↦ b n / Real.sqrt (a n)) Filter.atTop (nhds 0))
    (hp0 : Filter.Tendsto (fun n ↦ (p n : ℝ)) Filter.atTop (nhds 0))
    (hp_pos : ∀ᶠ n in Filter.atTop, 0 < (p n : ℝ))
    (hC : 1 < C) (hCb : ∀ᶠ n in Filter.atTop, C * (a n * (p n : ℝ)) ≤ b n)
    (hη : 0 < η) :
    ∀ᶠ n in Filter.atTop,
      -(1 + η) * (b n * Real.log (b n / (a n * (p n : ℝ))) - b n + a n * (p n : ℝ)) ≤
        Real.log (Bin(⌊a n⌋₊, p n).real {⌈b n⌉₊}) :=
  eventually_log_binomial_real_ge_small_b_master ha_pos hb_top hba hp0 hp_pos
    (ha_pos.mono fun n hn ↦ abs_le.mpr ⟨by linarith [(Nat.lt_floor_add_one (a n)).le],
      by linarith [Nat.floor_le hn.le]⟩)
    ((hb_top.eventually_gt_atTop 0).mono fun n hn ↦ abs_le.mpr ⟨by linarith [Nat.le_ceil (b n)],
      by linarith [(Nat.ceil_lt_add_one hn.le).le]⟩)
    hC hCb hη

/-- Small-`b` asymptotic binomial PMF lower bound for `⌊a n⌋₊` and `⌊b n⌋₊`. -/
theorem eventually_log_binomial_real_floor_floor_ge_small_b
    {a b : ℕ → ℝ} {p : ℕ → unitInterval} {C η : ℝ}
    (ha_pos : ∀ᶠ n in Filter.atTop, 0 < a n)
    (hb_top : Filter.Tendsto b Filter.atTop Filter.atTop)
    (hba : Filter.Tendsto (fun n ↦ b n / Real.sqrt (a n)) Filter.atTop (nhds 0))
    (hp0 : Filter.Tendsto (fun n ↦ (p n : ℝ)) Filter.atTop (nhds 0))
    (hp_pos : ∀ᶠ n in Filter.atTop, 0 < (p n : ℝ))
    (hC : 1 < C) (hCb : ∀ᶠ n in Filter.atTop, C * (a n * (p n : ℝ)) ≤ b n)
    (hη : 0 < η) :
    ∀ᶠ n in Filter.atTop,
      -(1 + η) * (b n * Real.log (b n / (a n * (p n : ℝ))) - b n + a n * (p n : ℝ)) ≤
        Real.log (Bin(⌊a n⌋₊, p n).real {⌊b n⌋₊}) :=
  eventually_log_binomial_real_ge_small_b_master ha_pos hb_top hba hp0 hp_pos
    (ha_pos.mono fun n hn ↦ abs_le.mpr ⟨by linarith [(Nat.lt_floor_add_one (a n)).le],
      by linarith [Nat.floor_le hn.le]⟩)
    ((hb_top.eventually_gt_atTop 0).mono fun n hn ↦ abs_le.mpr
      ⟨by linarith [(Nat.lt_floor_add_one (b n)).le], by linarith [Nat.floor_le hn.le]⟩)
    hC hCb hη

private lemma eventually_log_binomial_real_ge_large_b_master
    {a b : ℕ → ℝ} {p : ℕ → unitInterval} {M R : ℕ → ℕ} {η : ℝ}
    (hb_top : Filter.Tendsto b Filter.atTop Filter.atTop)
    (hba : Filter.Tendsto (fun n ↦ b n / Real.sqrt (a n)) Filter.atTop (nhds 0))
    (hp0 : Filter.Tendsto (fun n ↦ (p n : ℝ)) Filter.atTop (nhds 0))
    (hp_pos : ∀ᶠ n in Filter.atTop, 0 < (p n : ℝ))
    (hbap : Filter.Tendsto (fun n ↦ b n / (a n * (p n : ℝ))) Filter.atTop Filter.atTop)
    (hM : ∀ᶠ n in Filter.atTop, 0 < a n → |(M n : ℝ) - a n| ≤ 1)
    (hR : ∀ᶠ n in Filter.atTop, |(R n : ℝ) - b n| ≤ 1)
    (hη : 0 < η) :
    ∀ᶠ n in Filter.atTop,
      -(1 + η) * (b n * Real.log (b n / (a n * (p n : ℝ)))) ≤
        Real.log (Bin(M n, p n).real {R n}) := by
  have ha_pos : ∀ᶠ n in Filter.atTop, 0 < a n := by
    filter_upwards [hb_top.eventually_gt_atTop 0, hp_pos, hbap.eventually_gt_atTop 0]
      with n hb hp hdiv
    by_contra hna
    have hanp : a n * (p n : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hna) hp.le
    have : b n / (a n * (p n : ℝ)) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hb.le hanp
    linarith
  have h2b : ∀ᶠ n in Filter.atTop, 2 * (a n * (p n : ℝ)) ≤ b n := by
    filter_upwards [ha_pos, hp_pos, hbap.eventually_ge_atTop 2] with n ha hp hge
    exact (le_div_iff₀ (mul_pos ha hp)).mp hge
  have hsmall := eventually_log_binomial_real_ge_small_b_master ha_pos hb_top hba hp0 hp_pos
    (by filter_upwards [ha_pos, hM] with n ha hm; exact hm ha) hR one_lt_two h2b hη
  filter_upwards [ha_pos, hp_pos, h2b, hsmall] with n ha hp h2 hlb
  have hap_le_b : a n * (p n : ℝ) ≤ b n :=
    (le_mul_of_one_le_left (mul_pos ha hp).le (by norm_num)).trans h2
  exact le_trans (mul_le_mul_of_nonpos_left (by linarith only [hap_le_b]) (by linarith only [hη]))
    hlb

/-- Large-`b` (`b ≫ a * p`) asymptotic binomial PMF lower bound for `⌈a n⌉₊` and `⌈b n⌉₊`:
for every `η > 0`, eventually `-(1 + η) * (b * log (b / (a * p))) ≤
  log (Bin(⌈a n⌉₊, p n).real {⌈b n⌉₊})`. -/
theorem eventually_log_binomial_real_ceil_ge_large_b
    {a b : ℕ → ℝ} {p : ℕ → unitInterval} {η : ℝ}
    (hb_top : Filter.Tendsto b Filter.atTop Filter.atTop)
    (hba : Filter.Tendsto (fun n ↦ b n / Real.sqrt (a n)) Filter.atTop (nhds 0))
    (hp0 : Filter.Tendsto (fun n ↦ (p n : ℝ)) Filter.atTop (nhds 0))
    (hp_pos : ∀ᶠ n in Filter.atTop, 0 < (p n : ℝ))
    (hbap : Filter.Tendsto (fun n ↦ b n / (a n * (p n : ℝ))) Filter.atTop Filter.atTop)
    (hη : 0 < η) :
    ∀ᶠ n in Filter.atTop,
      -(1 + η) * (b n * Real.log (b n / (a n * (p n : ℝ)))) ≤
        Real.log (Bin(⌈a n⌉₊, p n).real {⌈b n⌉₊}) :=
  eventually_log_binomial_real_ge_large_b_master hb_top hba hp0 hp_pos hbap
    (Filter.Eventually.of_forall fun n hn ↦ abs_le.mpr
      ⟨by linarith [Nat.le_ceil (a n)], by linarith [(Nat.ceil_lt_add_one hn.le).le]⟩)
    ((hb_top.eventually_gt_atTop 0).mono fun n hn ↦ abs_le.mpr
      ⟨by linarith [Nat.le_ceil (b n)], by linarith [(Nat.ceil_lt_add_one hn.le).le]⟩)
    hη

/-- Large-`b` (`b ≫ a * p`) asymptotic binomial PMF lower bound for `⌊a n⌋₊` and `⌈b n⌉₊`. -/
theorem eventually_log_binomial_real_floor_ge_large_b
    {a b : ℕ → ℝ} {p : ℕ → unitInterval} {η : ℝ}
    (hb_top : Filter.Tendsto b Filter.atTop Filter.atTop)
    (hba : Filter.Tendsto (fun n ↦ b n / Real.sqrt (a n)) Filter.atTop (nhds 0))
    (hp0 : Filter.Tendsto (fun n ↦ (p n : ℝ)) Filter.atTop (nhds 0))
    (hp_pos : ∀ᶠ n in Filter.atTop, 0 < (p n : ℝ))
    (hbap : Filter.Tendsto (fun n ↦ b n / (a n * (p n : ℝ))) Filter.atTop Filter.atTop)
    (hη : 0 < η) :
    ∀ᶠ n in Filter.atTop,
      -(1 + η) * (b n * Real.log (b n / (a n * (p n : ℝ)))) ≤
        Real.log (Bin(⌊a n⌋₊, p n).real {⌈b n⌉₊}) :=
  eventually_log_binomial_real_ge_large_b_master hb_top hba hp0 hp_pos hbap
    (Filter.Eventually.of_forall fun n hn ↦ abs_le.mpr
      ⟨by linarith [(Nat.lt_floor_add_one (a n)).le], by linarith [Nat.floor_le hn.le]⟩)
    ((hb_top.eventually_gt_atTop 0).mono fun n hn ↦ abs_le.mpr
      ⟨by linarith [Nat.le_ceil (b n)], by linarith [(Nat.ceil_lt_add_one hn.le).le]⟩)
    hη

/-- Large-`b` (`b ≫ a * p`) asymptotic binomial PMF lower bound for `⌊a n⌋₊` and `⌊b n⌋₊`. -/
theorem eventually_log_binomial_real_floor_floor_ge_large_b
    {a b : ℕ → ℝ} {p : ℕ → unitInterval} {η : ℝ}
    (hb_top : Filter.Tendsto b Filter.atTop Filter.atTop)
    (hba : Filter.Tendsto (fun n ↦ b n / Real.sqrt (a n)) Filter.atTop (nhds 0))
    (hp0 : Filter.Tendsto (fun n ↦ (p n : ℝ)) Filter.atTop (nhds 0))
    (hp_pos : ∀ᶠ n in Filter.atTop, 0 < (p n : ℝ))
    (hbap : Filter.Tendsto (fun n ↦ b n / (a n * (p n : ℝ))) Filter.atTop Filter.atTop)
    (hη : 0 < η) :
    ∀ᶠ n in Filter.atTop,
      -(1 + η) * (b n * Real.log (b n / (a n * (p n : ℝ)))) ≤
        Real.log (Bin(⌊a n⌋₊, p n).real {⌊b n⌋₊}) :=
  eventually_log_binomial_real_ge_large_b_master hb_top hba hp0 hp_pos hbap
    (Filter.Eventually.of_forall fun n hn ↦ abs_le.mpr
      ⟨by linarith [(Nat.lt_floor_add_one (a n)).le], by linarith [Nat.floor_le hn.le]⟩)
    ((hb_top.eventually_gt_atTop 0).mono fun n hn ↦ abs_le.mpr
      ⟨by linarith [(Nat.lt_floor_add_one (b n)).le], by linarith [Nat.floor_le hn.le]⟩)
    hη

end BinomialLowerBounds

/-! ### Section 2: Binomial Point-Mass and Stochastic Tail Monotonicity -/

section BinomialMonotonicity

/-- Upper-tail singleton monotonicity in the outcome: if `(m : ℝ) * p ≤ r`, then
`Bin(m, p).real {r + 1} ≤ Bin(m, p).real {r}`. -/
theorem binomial_real_singleton_succ_le {m r : ℕ} {p : unitInterval}
    (hmp : (m : ℝ) * (p : ℝ) ≤ (r : ℝ)) :
    Bin(m, p).real {r + 1} ≤ Bin(m, p).real {r} := by
  by_cases hlt : m < r + 1
  · rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul, zero_mul,
      binomial_real_singleton]
    exact binomial_nonneg
  · push Not at hlt
    rw [binomial_real_singleton, binomial_real_singleton]
    have hr1_pos : (0 : ℝ) < (r + 1 : ℝ) := by positivity
    rw [← mul_le_mul_iff_left₀ hr1_pos]
    have hch : ((m.choose (r + 1) : ℕ) : ℝ) * (r + 1 : ℝ) =
        (m.choose r : ℝ) * ((m - r : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq m r
    have hsub_pow : (1 - (p : ℝ)) ^ (m - r) =
        (1 - (p : ℝ)) ^ (m - (r + 1)) * (1 - (p : ℝ)) := by
      rw [← pow_succ, show m - (r + 1) + 1 = m - r by omega]
    have hkey : ((m - r : ℕ) : ℝ) * (p : ℝ) ≤ (r + 1 : ℝ) * (1 - (p : ℝ)) := by
      rw [Nat.cast_sub (by omega : r ≤ m)]
      nlinarith [unitInterval.nonneg p, unitInterval.le_one p]
    calc
      (m.choose (r + 1) : ℝ) * (p : ℝ) ^ (r + 1) * (1 - (p : ℝ)) ^ (m - (r + 1)) * (r + 1 : ℝ)
        = ((m.choose (r + 1) : ℝ) * (r + 1 : ℝ)) * ((p : ℝ) ^ r * (p : ℝ)) *
            (1 - (p : ℝ)) ^ (m - (r + 1)) := by rw [pow_succ]; ring
      _ = (m.choose r : ℝ) * (p : ℝ) ^ r * (1 - (p : ℝ)) ^ (m - (r + 1)) *
            (((m - r : ℕ) : ℝ) * (p : ℝ)) := by rw [hch]; ring
      _ ≤ (m.choose r : ℝ) * (p : ℝ) ^ r * (1 - (p : ℝ)) ^ (m - (r + 1)) *
            ((r + 1 : ℝ) * (1 - (p : ℝ))) :=
          mul_le_mul_of_nonneg_left hkey
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (unitInterval.nonneg p) r))
              (pow_nonneg (sub_nonneg.mpr (unitInterval.le_one p)) _))
      _ = (m.choose r : ℝ) * (p : ℝ) ^ r * (1 - (p : ℝ)) ^ (m - r) * (r + 1 : ℝ) := by
          rw [hsub_pow]; ring

/-- Trial-count singleton monotonicity above the mean: if `(m : ℝ) * p ≤ r`, then
`Bin(m - 1, p).real {r} ≤ Bin(m, p).real {r}`. -/
theorem binomial_real_singleton_pred_le {m r : ℕ} {p : unitInterval}
    (hmp : (m : ℝ) * (p : ℝ) ≤ (r : ℝ)) :
    Bin(m - 1, p).real {r} ≤ Bin(m, p).real {r} := by
  rcases m with _ | k
  · simp
  · simp only [Nat.add_sub_cancel]
    by_cases hrk : k < r
    · rw [binomial_real_singleton k r, Nat.choose_eq_zero_of_lt hrk, Nat.cast_zero, zero_mul,
        zero_mul, binomial_real_singleton]
      exact binomial_nonneg
    · push Not at hrk
      rw [binomial_real_singleton, binomial_real_singleton]
      have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
      rw [← mul_le_mul_iff_left₀ hk1_pos]
      have hch_nat : k.choose r * (k + 1) = (k + 1).choose r * (k + 1 - r) := by
        set s := k - r
        have hks : k - s = r := by omega
        have hk1s : k + 1 - (s + 1) = r := by omega
        have h1 : k.choose r = k.choose s := by
          rw [← hks, Nat.choose_symm (by omega : s ≤ k)]
        have h2 : (k + 1).choose r = (k + 1).choose (s + 1) := by
          rw [← hk1s, Nat.choose_symm (by omega : s + 1 ≤ k + 1)]
        rw [h1, h2, show k + 1 - r = s + 1 by omega, mul_comm]
        exact Nat.add_one_mul_choose_eq k s
      have hch : (k.choose r : ℝ) * (k + 1 : ℝ) =
          ((k + 1).choose r : ℝ) * ((k + 1 - r : ℕ) : ℝ) := by exact_mod_cast hch_nat
      have hsub_pow : (1 - (p : ℝ)) ^ (k + 1 - r) =
          (1 - (p : ℝ)) ^ (k - r) * (1 - (p : ℝ)) := by
        rw [← pow_succ, show k - r + 1 = k + 1 - r by omega]
      have hkey : ((k + 1 - r : ℕ) : ℝ) ≤ (k + 1 : ℝ) * (1 - (p : ℝ)) := by
        rw [Nat.cast_sub (by omega : r ≤ k + 1), Nat.cast_add, Nat.cast_one]
        push_cast at hmp
        linarith
      calc
        (k.choose r : ℝ) * (p : ℝ) ^ r * (1 - (p : ℝ)) ^ (k - r) * (k + 1 : ℝ)
          = ((k.choose r : ℝ) * (k + 1 : ℝ)) * (p : ℝ) ^ r * (1 - (p : ℝ)) ^ (k - r) := by ring
        _ = ((k + 1).choose r : ℝ) * (p : ℝ) ^ r * (1 - (p : ℝ)) ^ (k - r) *
              ((k + 1 - r : ℕ) : ℝ) := by rw [hch]; ring
        _ ≤ ((k + 1).choose r : ℝ) * (p : ℝ) ^ r * (1 - (p : ℝ)) ^ (k - r) *
              ((k + 1 : ℝ) * (1 - (p : ℝ))) :=
            mul_le_mul_of_nonneg_left hkey
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (unitInterval.nonneg p) r))
                (pow_nonneg (sub_nonneg.mpr (unitInterval.le_one p)) _))
        _ = ((k + 1).choose r : ℝ) * (p : ℝ) ^ r * (1 - (p : ℝ)) ^ (k + 1 - r) * (k + 1 : ℝ) := by
            rw [hsub_pow]; ring

/-- Iterated trial-count singleton monotonicity: if `m₁ ≤ m₂` and `(m₂ : ℝ) * p ≤ r`, then
`Bin(m₁, p).real {r} ≤ Bin(m₂, p).real {r}`. -/
theorem binomial_real_singleton_mono_left {m₁ m₂ r : ℕ} {p : unitInterval} (hm : m₁ ≤ m₂)
    (hmp : (m₂ : ℝ) * (p : ℝ) ≤ (r : ℝ)) :
    Bin(m₁, p).real {r} ≤ Bin(m₂, p).real {r} := by
  induction m₂, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ k hmk ih =>
      have hk_mp : (k : ℝ) * (p : ℝ) ≤ (r : ℝ) :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k))
          (unitInterval.nonneg p)).trans hmp
      exact (ih hk_mp).trans (binomial_real_singleton_pred_le (m := k + 1) hmp)

/-- Stochastic upper-tail monotonicity of `Bin(m, p)` in the number of trials: for all
`m₁ ≤ m₂`, `p : unitInterval`, and `r : ℕ`,
`Bin(m₁, p).real (Set.Ici r) ≤ Bin(m₂, p).real (Set.Ici r)`. -/
theorem binomial_real_Ici_mono_left {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (p : unitInterval) (r : ℕ) :
    Bin(m₁, p).real (Set.Ici r) ≤ Bin(m₂, p).real (Set.Ici r) := by
  let U₁ : Finset (Fin m₂) := Finset.map ⟨Fin.castLE hm, Fin.castLE_injective hm⟩ Finset.univ
  have hcard₁ : U₁.card = m₁ := by simp [U₁]
  have hlaw₁ := hasLaw_card_filter_colMeasure m₂ p U₁
  have hlaw₂ := hasLaw_card_filter_colMeasure m₂ p Finset.univ
  rw [hcard₁] at hlaw₁
  rw [Finset.card_fin m₂] at hlaw₂
  change Bin(m₁, p).real {x | r ≤ x} ≤ Bin(m₂, p).real {x | r ≤ x}
  rw [← hlaw₁.measureReal_eq measurableSet_Ici, ← hlaw₂.measureReal_eq measurableSet_Ici]
  refine measureReal_mono fun c hc ↦ ?_
  refine hc.trans (Finset.card_le_card fun i hi ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.2

end BinomialMonotonicity

end Papers.arxiv_2305_05565
