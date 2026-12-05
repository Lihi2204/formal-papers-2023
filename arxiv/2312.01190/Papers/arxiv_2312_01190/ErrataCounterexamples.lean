module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miklos Bona, Ovidiu Costin, Boris Pittel,
   "The likely maximum size of twin subtrees in a large random tree", arXiv:2312.01190,
   https://arxiv.org/abs/2312.01190. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01190.GenFun
public import Papers.arxiv_2312_01190.BesselBound
public import Papers.arxiv_2312_01190.PartAEstimates
public import Papers.arxiv_2312_01190.CauchyFormula
public import Papers.arxiv_2312_01190.LowerBoundOuter
public import Papers.arxiv_2312_01190.LowerBoundInner
public import Papers.arxiv_2312_01190.UpperBound

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Formal Disproofs of Errata in Bóna–Costin–Pittel

Standard-axiom disproofs and counterexamples for the four analytic and asymptotic errata in
`arXiv:2312.01190` (`main.tex`):

* Part (a) cosine damping `\eqref{3.02}` (`main.tex:299–302`) and `\eqref{4star}` typo
  (`main.tex:385`): `erratum_eq_3_02_finite_false`, `erratum_eq_3_02_false`,
  `erratum_eq_4star_typo_false`.
* Part (b) additive remainder in `\eqref{3.06}` (`main.tex:483–486`):
  `erratum_eq_3_06_additive_tendsto`, `erratum_eq_3_06_additive_false`.
* Part (b) quadratic-form cross-term sign flip (`main.tex:500–625`, `\eqref{3.07}`):
  `quadFormWrong`, `quadFormWrong_def`, `quadFormWrong_zero_ang`, `erratum_quadForm_sign_diff`,
  `erratum_eq_3_07_sign_false`.
* Part (b) premature cutoff `j(k)`, omitted triple-log term, and 2D Gaussian `1/k` decay
  (`main.tex:534–636`, `\eqref{3.09}`–`\eqref{3.11}`): `jCutPaper`, `jCutPaper_def`,
  `jCutPaper_zero`, `jCutPaper_one`, `jCutPaper_two`, `erratum_k_div_jCutPaper_factorial_tendsto`,
  `erratum_eq_3_10_false`, `erratum_eq_3_09_false`, `erratum_eq_3_11_false`,
  `erratum_line626_gaussian_integral_tendsto_zero`, `erratum_line636_twinCount_false`,
  `erratum_line636_twinCountDegLT_false`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Nat

namespace Papers.arxiv_2312_01190

/-! ### Common asymptotic, exponential, and saddle-point helpers -/

private lemma tendsto_log_nat : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_ll_nat : Tendsto (fun k : ℕ ↦ Real.log (Real.log (k : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_nat

private lemma tendsto_lll_nat :
    Tendsto (fun k : ℕ ↦ Real.log (Real.log (Real.log (k : ℝ)))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_ll_nat

private lemma tendsto_lll_div_ll :
    Tendsto (fun k : ℕ ↦ Real.log (Real.log (Real.log (k : ℝ))) /
      Real.log (Real.log (k : ℝ))) atTop (nhds 0) :=
  tendsto_log_div_self_atTop.comp tendsto_ll_nat

private lemma tendsto_rpow_neg_const_mul (c a : ℝ) (ha : 0 < a) :
    Tendsto (fun k : ℕ ↦ c * (k : ℝ) ^ (-a)) atTop (nhds 0) := by
  simpa only [Function.comp_def, mul_zero] using
    ((tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop).const_mul c

private lemma eventually_log_le_half_nat : ∀ᶠ k : ℕ in atTop, Real.log (k : ℝ) ≤ (k : ℝ) / 2 := by
  filter_upwards [eventually_ge_atTop 1, (tendsto_order.mp
    (tendsto_log_div_self_atTop.comp tendsto_natCast_atTop_atTop)).2 (1 / 2) (by norm_num)] with
    k hk1 hlt
  linarith [(div_lt_iff₀ (Nat.cast_pos.mpr hk1 : (0 : ℝ) < k)).mp hlt]

private lemma tendsto_log_div_log_log_nat :
    Tendsto (fun k : ℕ ↦ Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) atTop atTop := by
  refine tendsto_atTop_mono' atTop (eventually_ge_atTop 3 |>.mono fun k hk3 ↦ ?_)
    ((tendsto_natCast_atTop_atTop.comp tendsto_dCutB_atTop).atTop_div_const zero_lt_two)
  rw [div_le_iff₀ zero_lt_two, mul_comm, ← mul_div_assoc]; exact dCutB_le_of_three_le hk3

private lemma tendsto_ll_sq_div_log_nat :
    Tendsto (fun k : ℕ ↦ (Real.log (Real.log (k : ℝ))) ^ 2 / Real.log (k : ℝ))
      atTop (nhds 0) := by
  have hsq : Tendsto (fun x : ℝ ↦ (Real.log x / x ^ (1 / 2 : ℝ)) ^ 2) atTop (nhds 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0)] using
      ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero).pow 2
  refine (hsq.comp tendsto_log_nat).congr'
    (tendsto_log_nat.eventually_gt_atTop 0 |>.mono fun k hk ↦ ?_)
  dsimp only [Function.comp_def]
  rw [div_pow, ← Real.rpow_natCast (Real.log (k : ℝ) ^ (1 / 2 : ℝ)) 2,
    ← Real.rpow_mul hk.le, show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]

private lemma log_two_lt_one : Real.log 2 < 1 := by
  simpa [Real.log_exp] using
    Real.log_lt_log (by norm_num) (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) < Real.exp 1)

private lemma factorial_le_exp_mul_log (j : ℕ) :
    (j ! : ℝ) ≤ Real.exp ((j : ℝ) * Real.log (j : ℝ)) := by
  have hpow : j ! ≤ j ^ j := by
    induction j with | zero => simp | succ n ih =>
      rw [Nat.factorial_succ, pow_succ']
      exact Nat.mul_le_mul_left _ (ih.trans (Nat.pow_le_pow_left (Nat.le_succ n) n))
  refine (Nat.eq_zero_or_pos j).elim (fun h ↦ by simp [h]) fun hj ↦
    (by exact_mod_cast hpow : (j ! : ℝ) ≤ (j : ℝ) ^ j).trans_eq
      (by rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.mpr hj)])

private lemma exp_ge_one_add_add_sq_half {x : ℝ} (hx0 : 0 ≤ x) : 1 + x + x ^ 2 / 2 ≤ Real.exp x :=
  (show ∑ i ∈ Finset.range 3, x ^ i / (i ! : ℝ) = 1 + x + x ^ 2 / 2 by
    norm_num [Finset.sum_range_succ]).symm.trans_le (Real.sum_le_exp_of_nonneg hx0 3)

private lemma exp_neg_two_mul_le_one_sub {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) :
    Real.exp (-2 * a) ≤ 1 - a := by
  rw [show (-2 : ℝ) * a = -(2 * a) by ring, Real.exp_neg]
  exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr
    ((by nlinarith : 1 ≤ (1 - a) * (1 + 2 * a)).trans (mul_le_mul_of_nonneg_left
      (by simpa [add_comm] using Real.add_one_le_exp (2 * a)) (by linarith)))

private lemma half_le_one_sub_exp_neg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ 1 - Real.exp (-x) := by
  rw [Real.exp_neg]
  linarith [(inv_le_iff_one_le_mul₀ (Real.exp_pos x)).mpr
    ((by nlinarith [sq_nonneg x] : 1 ≤ (1 - x / 2) * (1 + x + x ^ 2 / 2)).trans
      (mul_le_mul_of_nonneg_left (exp_ge_one_add_add_sq_half hx0) (by linarith)))]

private lemma x1Opt_ge_sq_exp_neg_two {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ 2 * Real.exp (-2) ≤ x1Opt k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [x1Opt_def]; refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
  rw [show -2 * ((k : ℝ) - 1) / k = -2 * (((k : ℝ) - 1) / k) by ring]
  linarith [(div_le_one hk_pos).mpr (by linarith : (k : ℝ) - 1 ≤ k)]

private lemma sqrt_x1Opt_ge_exp_neg_one {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * Real.exp (-1) ≤ Real.sqrt (x1Opt k) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [sqrt_x1Opt hk]; refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hk_pos.le
  rw [neg_div]; linarith [(div_le_one hk_pos).mpr (by linarith : (k : ℝ) - 1 ≤ k)]

private lemma sqrt_x2Opt_pow_ge_half {k j : ℕ} (hk : 1 ≤ k) (hjk : (j : ℝ) ≤ (k : ℝ) / 2) :
    (1 / 2 : ℝ) ≤ Real.sqrt (x2Opt k) ^ j := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [sqrt_x2Opt hk, show ((k : ℝ) - 1) / k = 1 + (-(k : ℝ)⁻¹) by field_simp [hk_pos.ne']; ring]
  have hbern := one_add_mul_le_pow (by
    linarith [inv_anti₀ one_pos (by exact_mod_cast hk : (1 : ℝ) ≤ k)] : (-2 : ℝ) ≤ -(k : ℝ)⁻¹) j
  have hdiv : (j : ℝ) / (k : ℝ) ≤ 1 / 2 := (div_le_iff₀ hk_pos).mpr (by linarith)
  linarith [show (j : ℝ) * (-(k : ℝ)⁻¹) = -((j : ℝ) / (k : ℝ)) by ring]

private lemma norm_zAng_term (k j : ℕ) (ξ₁ ξ₂ : ℝ) :
    ‖z1Ang k ξ₁ * z2Ang k ξ₂ ^ j / ((j ! : ℂ) ^ 2)‖ = XTerm k j := by
  rw [z1Ang_mul_z2Ang_pow_div_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (XTerm_nonneg k j), mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma norm_H_sub_one_le (w : ℂ) :
    ‖H w - 1‖ ≤ ‖w‖ * Real.exp (2 * Real.sqrt ‖w‖) := by
  have hsub : H w - 1 = ∑' r : ℕ, w ^ (r + 1) / (((r + 1)! : ℂ) ^ 2) := by
    rw [H_def, (summable_H_term w).tsum_eq_zero_add]; ring
  have hsumm : Summable (fun r : ℕ ↦ ‖w ^ (r + 1) / (((r + 1)! : ℂ) ^ 2)‖) := by
    simpa [Function.comp_def] using (summable_norm_H_term w).comp_injective Nat.succ_injective
  have hterm : ∑' r : ℕ, ‖w ^ (r + 1) / (((r + 1)! : ℂ) ^ 2)‖ ≤
      ∑' r : ℕ, ‖w‖ * (‖w‖ ^ r / ((r ! : ℝ) ^ 2)) := by
    refine hsumm.tsum_le_tsum (fun r ↦ ?_) ((summable_HReal_term ‖w‖).mul_left ‖w‖)
    rw [norm_div, norm_pow, norm_pow, Complex.norm_natCast, pow_succ', mul_div_assoc]
    have hfac : (r ! : ℝ) ≤ ((r + 1)! : ℝ) := by exact_mod_cast Nat.factorial_le (Nat.le_succ r)
    gcongr
  refine ((hsub ▸ norm_tsum_le_tsum_norm hsumm).trans hterm).trans ?_
  rw [tsum_mul_left, ← HReal_def]
  exact mul_le_mul_of_nonneg_left (HReal_le_exp_two_sqrt (norm_nonneg w)) (norm_nonneg w)

private lemma XSqrt_decay_iter (k : ℕ) {m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    XSqrt k (m + i) ≤ (1 / 2 : ℝ) ^ i * XSqrt k m := by
  induction i with | zero => simp | succ i ih =>
    have hdiv : Real.sqrt (x2Opt k) / ((m + i + 1 : ℕ) : ℝ) ≤ 1 / 2 :=
      div_le_div₀ zero_le_one (Real.sqrt_le_one.mpr (x2Opt_le_one k)) zero_lt_two
        (by exact_mod_cast (by omega : 2 ≤ m + i + 1))
    have hstep : XSqrt k (m + i + 1) ≤ (1 / 2 : ℝ) * XSqrt k (m + i) := by
      rw [show XSqrt k (m + i + 1) = XSqrt k (m + i) *
          (Real.sqrt (x2Opt k) / ((m + i + 1 : ℕ) : ℝ)) by
        rw [XSqrt_eq_mul_pow, XSqrt_eq_mul_pow, pow_succ, Nat.factorial_succ, Nat.cast_mul]; ring,
        mul_comm (1 / 2 : ℝ)]
      exact mul_le_mul_of_nonneg_left hdiv (XSqrt_nonneg k (m + i))
    rw [← add_assoc, pow_succ']
    exact hstep.trans ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq (by ring))

/-! ### Erratum 1: Cosine damping and integral typo -/

private lemma multipliable_norm_H_ang (k : ℕ) (ξ₁ ξ₂ : ℝ) :
    Multipliable (fun j : ℕ ↦ ‖H (z1Ang k ξ₁ * z2Ang k ξ₂ ^ j / ((j ! : ℂ) ^ 2))‖) := by
  have hsum :
      Summable (fun j : ℕ ↦ ‖H (z1Ang k ξ₁ * z2Ang k ξ₂ ^ j / ((j ! : ℂ) ^ 2))‖ - 1) :=
    (summable_norm_genFunTerm_sub_one (z1Ang k ξ₁) (z2Ang k ξ₂)).of_norm_bounded fun j ↦ by
      simpa only [Real.norm_eq_abs, norm_one] using
        abs_norm_sub_norm_le (H (z1Ang k ξ₁ * z2Ang k ξ₂ ^ j / ((j ! : ℂ) ^ 2))) 1
  simpa using Real.multipliable_one_add_of_summable hsum

private lemma multipliable_eq_3_02_rhs (k : ℕ) (α ξ₁ ξ₂ : ℝ) :
    Multipliable (fun j : ℕ ↦
      (Real.exp (2 * XSqrt k j) / max 1 (α * (XTerm k j) ^ (1 / 4 : ℝ))) *
        Real.exp (XTerm k j * (Real.cos (ξ₁ + (j : ℝ) * ξ₂) - 1))) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp [XSqrt_zero_left, XTerm_def, x1Opt_zero]
  have hs_sqrt : Summable (XSqrt k) := (hasSum_XSqrt hk1).summable
  have hs_term : Summable (XTerm k) := by
    refine Summable.of_nonneg_of_le (XTerm_nonneg k) (fun j ↦ ?_) (hs_sqrt.mul_left (k : ℝ))
    rw [← XSqrt_sq, sq]
    exact mul_le_mul_of_nonneg_right ((XSqrt_le_div_factorial hk1 j).trans
      (div_le_self (Nat.cast_nonneg k) (by exact_mod_cast Nat.factorial_pos j)))
      (XSqrt_nonneg k j)
  let u : ℕ → ℝ := fun j ↦ 2 * XSqrt k j + XTerm k j * (Real.cos (ξ₁ + (j : ℝ) * ξ₂) - 1)
  have hsum_u : Summable u :=
    Summable.of_norm_bounded ((hs_sqrt.mul_left 2).add (hs_term.mul_left 2)) fun j ↦ by
      have hcos : |Real.cos (ξ₁ + (j : ℝ) * ξ₂) - 1| ≤ 2 := abs_le.mpr
        ⟨by linarith [Real.neg_one_le_cos (ξ₁ + (j : ℝ) * ξ₂)],
          by linarith [Real.cos_le_one (ξ₁ + (j : ℝ) * ξ₂)]⟩
      refine (norm_add_le _ _).trans ?_
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2),
        abs_of_nonneg (XSqrt_nonneg k j), abs_of_nonneg (XTerm_nonneg k j)]
      nlinarith [XTerm_nonneg k j]
  have hrpow_zero : Tendsto (fun j : ℕ ↦ α * (XTerm k j) ^ (1 / 4 : ℝ)) atTop (nhds 0) := by
    simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0), mul_zero]
      using (((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)).tendsto 0).comp
        hs_term.tendsto_atTop_zero).const_mul α
  have hev_diff : ∀ᶠ j : ℕ in atTop,
      ‖(Real.exp (2 * XSqrt k j) / max 1 (α * (XTerm k j) ^ (1 / 4 : ℝ))) *
          Real.exp (XTerm k j * (Real.cos (ξ₁ + (j : ℝ) * ξ₂) - 1)) - 1‖ ≤ 2 * ‖u j‖ := by
    filter_upwards [(tendsto_order.mp hrpow_zero).2 1 one_pos,
      (tendsto_order.mp hsum_u.tendsto_atTop_zero).2 1 one_pos,
      (tendsto_order.mp hsum_u.tendsto_atTop_zero).1 (-1) (by norm_num)]
      with j hj_max hj_u1 hj_um1
    rw [max_eq_left hj_max.le, div_one, ← Real.exp_add]
    exact Real.abs_exp_sub_one_le (abs_le.mpr ⟨hj_um1.le, hj_u1.le⟩)
  simpa only [add_sub_cancel] using Real.multipliable_one_add_of_summable
    (Summable.of_norm_bounded_eventually_nat (hsum_u.norm.mul_left 2) hev_diff)

private lemma eq_3_02_lhs_lower :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, dCutB k ≤ n →
      (1 / 2 : ℝ) * Real.exp (2 * (k : ℝ) - (Real.log (k : ℝ)) ^ 2 - 2) ≤
        ∏ j ∈ Finset.range n,
          ‖H (z1Ang k ((k : ℝ) ^ (-(7 / 8 : ℝ))) * z2Ang k 0 ^ j / ((j ! : ℂ) ^ 2))‖ := by
  obtain ⟨E_tot, hE_lim, hE_bd⟩ := inner_integrand_eq_main_mul_one_add_err
    (ε := 1 / 12) (by constructor <;> norm_num)
  obtain ⟨C₁, hC₁, hinner_ge⟩ := innerRealProd_ge_of_eventually
  filter_upwards [eventually_ge_atTop 2, eventually_two_le_dCutB, hE_bd, hinner_ge,
    (tendsto_order.mp tendsto_prefactorTail_dCutB).2 (1 / 3 : ℝ) (by norm_num),
    (tendsto_order.mp hE_lim).2 (1 / 2) (by norm_num),
    (tendsto_order.mp (tendsto_rpow_neg_const_mul 1 (3 / 4) (by norm_num))).2 4 (by norm_num),
    tendsto_ll_nat.eventually_ge_atTop 1,
    (tendsto_order.mp tendsto_lll_div_ll).2 (1 / (2 * (C₁ + 1))) (by positivity)]
    with k hk2 hd2 hE hinner htail_lt hE_half hpow34 hLL1 hlll_small n hd_le_n
  have hk1 : 1 ≤ k := le_trans (by decide : 1 ≤ 2) hk2
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  let ξ₁ : ℝ := (k : ℝ) ^ (-(7 / 8 : ℝ))
  have hξ_disk : ξ₁ ^ 2 + 0 ^ 2 ≤ (rCut k (1 / 12)) ^ 2 := by
    rw [zero_pow (by decide : 2 ≠ 0), add_zero, rCut_sq, ← Real.rpow_natCast ξ₁ 2,
      ← Real.rpow_mul hk_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk1) (by norm_num)
  obtain ⟨hinner_eq, hinner_err⟩ := hE ξ₁ 0 hξ_disk
  have hnorm_head :
      ∏ j ∈ Finset.range (dCutB k), ‖H (z1Ang k ξ₁ * z2Ang k 0 ^ j / ((j ! : ℂ) ^ 2))‖ =
        Real.exp (2 * (k : ℝ)) * Real.exp (-(k : ℝ) / 4 * ξ₁ ^ 2) *
          innerRealProd k * ‖1 + innerErr k ξ₁ 0‖ := by
    have hnorm := congrArg ((x1Opt k ^ k * x2Opt k ^ (k - 1)) * norm ·) hinner_eq
    rw [show quadFormB k ξ₁ 0 = ξ₁ ^ 2 by rw [quadFormB_def]; ring] at hnorm
    simp only [norm_mul, norm_inv, norm_pow, norm_z1Ang, norm_z2Ang, norm_prod, Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_pow,
      abs_of_pos (x1Opt_pos hk1), abs_of_pos (x2Opt_pos hk2),
      abs_of_nonneg (innerRealProd_pos k).le] at hnorm
    field_simp [(x1Opt_pos hk1).ne', (x2Opt_pos hk2).ne'] at hnorm
    rwa [show -((k : ℝ) * ξ₁ ^ 2 / 4) = -(k : ℝ) / 4 * ξ₁ ^ 2 by ring] at hnorm
  have hk_ξ_sq : (k : ℝ) / 4 * ξ₁ ^ 2 ≤ 1 := by
    have hkq : (k : ℝ) * ξ₁ ^ 2 = (k : ℝ) ^ (-(3 / 4 : ℝ)) := by
      dsimp [ξ₁]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hk_pos.le]
      nth_rw 1 [← Real.rpow_one (k : ℝ)]; rw [← Real.rpow_add hk_pos]; congr 1; norm_num
    rw [one_mul] at hpow34; linarith [show (k : ℝ) / 4 * ξ₁ ^ 2 = ((k : ℝ) * ξ₁ ^ 2) / 4 by ring]
  have h1p_err : (1 / 2 : ℝ) ≤ ‖1 + innerErr k ξ₁ 0‖ := by
    have htri := norm_add_le (1 + innerErr k ξ₁ 0) (-innerErr k ξ₁ 0)
    simp only [add_neg_cancel_right, norm_one, norm_neg] at htri; linarith [hinner_err, hE_half]
  have hinner_crude : Real.exp (-(Real.log (k : ℝ)) ^ 2) ≤ innerRealProd k := by
    refine (Real.exp_le_exp.mpr ?_).trans hinner
    let L := Real.log (k : ℝ); let LL := Real.log L; let LLL := Real.log LL
    have h1 : 1 / (4 * LL) ≤ 1 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (by linarith)
    have h2 : C₁ * LLL / LL ^ 2 ≤ 1 / 2 := by
      rw [sq, mul_div_assoc, ← div_div]
      exact (mul_le_mul_of_nonneg_left ((div_le_self (div_nonneg (Real.log_nonneg hLL1)
        (by linarith)) hLL1).trans hlll_small.le) hC₁.le).trans
        (by rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith)
    linarith [mul_le_mul_of_nonneg_left (by linarith : 1 / (4 * LL) + C₁ * LLL / LL ^ 2 ≤ 1)
      (sq_nonneg L), show -L ^ 2 / (4 * LL) - C₁ * L ^ 2 * LLL / LL ^ 2 =
      -(L ^ 2 * (1 / (4 * LL) + C₁ * LLL / LL ^ 2)) by ring]
  have hhead_ge : (1 / 2 : ℝ) * Real.exp (2 * (k : ℝ) - (Real.log (k : ℝ)) ^ 2 - 1) ≤
      ∏ j ∈ Finset.range (dCutB k), ‖H (z1Ang k ξ₁ * z2Ang k 0 ^ j / ((j ! : ℂ) ^ 2))‖ := by
    have hxi_exp : Real.exp (-1) ≤ Real.exp (-(k : ℝ) / 4 * ξ₁ ^ 2) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [show (1 / 2 : ℝ) * Real.exp (2 * (k : ℝ) - (Real.log (k : ℝ)) ^ 2 - 1) =
        Real.exp (2 * (k : ℝ)) * Real.exp (-1) * Real.exp (-(Real.log (k : ℝ)) ^ 2) * (1 / 2) by
      simp only [sub_eq_add_neg, Real.exp_add]; ring, hnorm_head]
    have := (innerRealProd_pos k).le; gcongr
  have hxterm_d : XTerm k (dCutB k) ≤ 1 / 36 := by
    have hsq_le : Real.sqrt (x1Opt k) ≤ (k : ℝ) := by
      rw [sqrt_x1Opt hk1]; exact mul_le_of_le_one_right hk_pos.le (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (by linarith [(by exact_mod_cast hk1 : (1 : ℝ) ≤ k)])
          hk_pos.le))
    have hx_le : XSqrt k (dCutB k) ≤ 1 / 6 := by
      rw [XSqrt_eq_mul_pow, mul_div_assoc]; rw [mul_assoc] at htail_lt
      linarith [mul_le_mul_of_nonneg_right hsq_le (div_nonneg
        (pow_nonneg (Real.sqrt_nonneg (x2Opt k)) (dCutB k)) (Nat.cast_nonneg ((dCutB k)!)))]
    rw [← XSqrt_sq]; nlinarith [XSqrt_nonneg k (dCutB k)]
  have htail_ge : Real.exp (-1) ≤
      ∏ j ∈ Finset.Ico (dCutB k) n, ‖H (z1Ang k ξ₁ * z2Ang k 0 ^ j / ((j ! : ℂ) ^ 2))‖ := by
    let m : ℕ := dCutB k
    have hterm_ge : ∀ j ∈ Finset.Ico m n,
        Real.exp (-18 * XTerm k j) ≤ ‖H (z1Ang k ξ₁ * z2Ang k 0 ^ j / ((j ! : ℂ) ^ 2))‖ := by
      intro j hj
      have hx_le : XTerm k j ≤ 1 / 36 := by
        rw [← XSqrt_sq]; exact (pow_le_pow_left₀ (XSqrt_nonneg _ _)
          (XSqrt_antitone hk2 (Finset.mem_Ico.mp hj).1) 2).trans ((XSqrt_sq k m).symm ▸ hxterm_d)
      let w : ℂ := z1Ang k ξ₁ * z2Ang k 0 ^ j / ((j ! : ℂ) ^ 2)
      have hexp2 : Real.exp (2 * Real.sqrt ‖w‖) ≤ 9 := by
        have hw1 : ‖w‖ ≤ 1 := by linarith [norm_zAng_term k j ξ₁ 0]
        exact ((Real.exp_le_exp.mpr (by linarith [Real.sqrt_le_one.mpr hw1] :
          2 * Real.sqrt ‖w‖ ≤ 1 + 1)).trans_eq (Real.exp_add 1 1)).trans
          (by nlinarith [Real.exp_one_lt_three, (Real.exp_pos 1).le])
      have htri := norm_add_le (H w) (1 - H w)
      have hd := (norm_H_sub_one_le w).trans (mul_le_mul_of_nonneg_left hexp2 (norm_nonneg w))
      rw [norm_zAng_term] at hd; rw [add_sub_cancel, norm_one, norm_sub_rev] at htri
      exact (Real.exp_le_exp.mpr (by linarith)).trans ((exp_neg_two_mul_le_one_sub
        (a := 9 * XTerm k j) (mul_nonneg (by norm_num) (XTerm_nonneg k j)) (by linarith)).trans
        (by linarith))
    have hsum_tail : ∑ j ∈ Finset.Ico m n, XTerm k j ≤ 1 / 18 := by
      rw [Finset.sum_Ico_eq_sum_range]
      have hterm_dec : ∀ i, XTerm k (m + i) ≤ (1 / 2 : ℝ) ^ i * XTerm k m := fun i ↦ by
        rw [← XSqrt_sq, ← XSqrt_sq]
        have h1 := pow_le_pow_left₀ (XSqrt_nonneg _ _) (XSqrt_decay_iter k (by omega : 1 ≤ m) i) 2
        rw [mul_pow, ← pow_mul, mul_comm i 2, pow_mul] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (by norm_num) i) (sq_nonneg _))
      have hgeo : ∑ i ∈ Finset.range (n - m), (1 / 2 : ℝ) ^ i ≤ 2 := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (n - m), show
          ((1 / 2 : ℝ) ^ (n - m) - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ (n - m)) by ring]
      exact ((Finset.sum_le_sum fun i _ ↦ hterm_dec i).trans_eq (Finset.sum_mul _ _ _).symm).trans
        ((mul_le_mul hgeo hxterm_d (XTerm_nonneg k m) zero_le_two).trans_eq (by norm_num))
    refine (Real.exp_le_exp.mpr (by linarith :
      (-1 : ℝ) ≤ -18 * ∑ j ∈ Finset.Ico m n, XTerm k j)).trans ?_
    rw [Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) hterm_ge
  rw [← Finset.prod_range_mul_prod_Ico _ hd_le_n]
  refine (mul_le_mul hhead_ge htail_ge (Real.exp_pos _).le (by positivity)).trans_eq' ?_
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma eq_3_02_rhs_upper :
    ∀ᶠ k : ℕ in atTop, ∀ (α : ℝ) (n : ℕ),
      ∏ j ∈ Finset.range n,
          (Real.exp (2 * XSqrt k j) / max 1 (α * (XTerm k j) ^ (1 / 4 : ℝ))) *
            Real.exp (XTerm k j * (Real.cos ((k : ℝ) ^ (-(7 / 8 : ℝ)) + (j : ℝ) * 0) - 1)) ≤
        Real.exp (2 * (k : ℝ) - (2 * Real.exp (-2) / Real.pi ^ 2) * (k : ℝ) ^ (1 / 4 : ℝ)) := by
  filter_upwards [eventually_ge_atTop 1] with k hk1 α n
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · simp only [Finset.range_zero, Finset.prod_empty, Real.one_le_exp_iff]
    have hkr : (k : ℝ) ^ (1 / 4 : ℝ) ≤ (k : ℝ) := (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hk1 : (1 : ℝ) ≤ k) (by norm_num)).trans_eq (Real.rpow_one _)
    have hc : 2 * Real.exp (-2) / Real.pi ^ 2 ≤ 2 := (div_le_iff₀ (by positivity)).mpr
      (by nlinarith [Real.exp_le_one_iff.mpr (by norm_num : (-2 : ℝ) ≤ 0), Real.pi_gt_three])
    nlinarith [mul_le_mul hc hkr (by positivity) zero_le_two]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  let ξ₁ : ℝ := (k : ℝ) ^ (-(7 / 8 : ℝ))
  have hfac_le : ∀ j : ℕ,
      (Real.exp (2 * XSqrt k j) / max 1 (α * (XTerm k j) ^ (1 / 4 : ℝ))) *
          Real.exp (XTerm k j * (Real.cos (ξ₁ + (j : ℝ) * 0) - 1)) ≤
        Real.exp (2 * XSqrt k j + XTerm k j * (Real.cos ξ₁ - 1)) := fun j ↦ by
    rw [mul_zero, add_zero, Real.exp_add]
    exact mul_le_mul_of_nonneg_right (div_le_self (Real.exp_pos _).le (le_max_left 1 _))
      (Real.exp_pos _).le
  have hterm_ge1 : ∀ j ∈ Finset.Ico 1 n,
      (Real.exp (2 * XSqrt k j) / max 1 (α * (XTerm k j) ^ (1 / 4 : ℝ))) *
          Real.exp (XTerm k j * (Real.cos (ξ₁ + (j : ℝ) * 0) - 1)) ≤
        Real.exp (2 * XSqrt k j) := fun j _ ↦ (hfac_le j).trans (Real.exp_le_exp.mpr
    (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (XTerm_nonneg k j)
      (sub_nonpos.mpr (Real.cos_le_one ξ₁)))))
  have h0_le :
      (Real.exp (2 * XSqrt k 0) / max 1 (α * (XTerm k 0) ^ (1 / 4 : ℝ))) *
          Real.exp (XTerm k 0 * (Real.cos (ξ₁ + (0 : ℕ) * 0) - 1)) ≤
        Real.exp (2 * XSqrt k 0 - (2 * Real.exp (-2) / Real.pi ^ 2) * (k : ℝ) ^ (1 / 4 : ℝ)) := by
    have hξ₁_le1 : ξ₁ ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hk1) (by norm_num)
    have hcos_ξ₁ : Real.cos ξ₁ - 1 ≤ -(2 / Real.pi ^ 2) * ξ₁ ^ 2 := by
      linarith [Real.cos_le_one_sub_mul_cos_sq (abs_le.mpr
        ⟨by linarith [Real.rpow_pos_of_pos hk_pos (-(7 / 8 : ℝ)), Real.pi_pos],
          hξ₁_le1.trans (by linarith [Real.pi_gt_three])⟩)]
    have hk_ξ_rpow : (k : ℝ) ^ 2 * ξ₁ ^ 2 = (k : ℝ) ^ (1 / 4 : ℝ) := by
      dsimp [ξ₁]; rw [← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_natCast ((k : ℝ) ^ _) 2,
        ← Real.rpow_mul hk_pos.le, ← Real.rpow_add hk_pos]; congr 1; norm_num
    refine (hfac_le 0).trans (Real.exp_le_exp.mpr ?_); rw [XTerm_zero]
    linarith [mul_le_mul_of_nonneg_left hcos_ξ₁ (x1Opt_nonneg k),
      mul_le_mul_of_nonneg_right (x1Opt_ge_sq_exp_neg_two hk1)
        (by positivity : 0 ≤ 2 / Real.pi ^ 2 * ξ₁ ^ 2),
      show ((k : ℝ) ^ 2 * Real.exp (-2)) * (2 / Real.pi ^ 2 * ξ₁ ^ 2) =
        (2 * Real.exp (-2) / Real.pi ^ 2) * (k : ℝ) ^ (1 / 4 : ℝ) by rw [← hk_ξ_rpow]; ring]
  rw [← Finset.prod_range_mul_prod_Ico _ hn1, Finset.prod_range_one]
  refine (mul_le_mul h0_le (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hterm_ge1)
    (by positivity) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_sum, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have hsum_X : ∑ j ∈ Finset.range n, XSqrt k j ≤ (k : ℝ) :=
    ((hasSum_XSqrt hk1).summable.sum_le_tsum (Finset.range n)
      fun _ _ ↦ XSqrt_nonneg k _).trans_eq (hasSum_XSqrt hk1).tsum_eq
  rw [← Finset.mul_sum, ← Finset.sum_range_add_sum_Ico (XSqrt k) hn1, Finset.sum_range_one] at *
  linarith

private lemma eventually_log_sq_lt_rpow_quarter (c : ℝ) (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop,
      (Real.log (k : ℝ)) ^ 2 + 2 - Real.log (1 / 2) < c * (k : ℝ) ^ (1 / 4 : ℝ) := by
  have h1 : Tendsto (fun k : ℕ ↦ (Real.log (k : ℝ)) ^ 2 / (k : ℝ) ^ (1 / 4 : ℝ))
      atTop (nhds 0) := by
    refine ((((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).tendsto_div_nhds_zero
      ).pow 2).comp tendsto_natCast_atTop_atTop).congr' ?_ |>.trans_eq (by norm_num)
    filter_upwards [eventually_ge_atTop 1] with k _
    dsimp only [Function.comp_def]
    rw [div_pow, ← Real.rpow_natCast ((k : ℝ) ^ (1 / 8 : ℝ)) 2,
      ← Real.rpow_mul (Nat.cast_nonneg k), show (1 / 8 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 4 by norm_num]
  have h2 : Tendsto (fun k : ℕ ↦ (Real.log (k : ℝ)) ^ 2 / (k : ℝ) ^ (1 / 4 : ℝ) +
      (2 - Real.log (1 / 2)) * (k : ℝ) ^ (-(1 / 4 : ℝ))) atTop (nhds 0) := by
    simpa only [add_zero] using
      h1.add (tendsto_rpow_neg_const_mul (2 - Real.log (1 / 2)) (1 / 4) (by norm_num))
  have hsq : Tendsto (fun k : ℕ ↦ ((Real.log (k : ℝ)) ^ 2 + 2 - Real.log (1 / 2)) /
      (k : ℝ) ^ (1 / 4 : ℝ)) atTop (nhds 0) :=
    h2.congr' (eventually_ge_atTop 1 |>.mono fun k _ ↦ by
      rw [Real.rpow_neg (Nat.cast_nonneg k), ← div_eq_mul_inv]; ring)
  filter_upwards [eventually_ge_atTop 1, (tendsto_order.mp hsq).2 (c / 2) (by positivity)]
    with k hk1 hlt
  have hrp_pos : 0 < (k : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk1) _
  linarith [(div_lt_iff₀ hrp_pos).mp hlt,
    mul_lt_mul_of_pos_right (by linarith : c / 2 < c) hrp_pos]

private lemma eventually_test_ang_in_box : ∀ᶠ k : ℕ in atTop,
    (k : ℝ) ^ (-(7 / 8 : ℝ)) ∈ Set.Icc (-Real.pi) Real.pi ∧
      (0 : ℝ) ∈ Set.Icc (-Real.pi) Real.pi := by
  filter_upwards [eventually_ge_atTop 1] with k hk1
  have hle1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hk1 : (1 : ℝ) ≤ k)
    (by norm_num : -(7 / 8 : ℝ) ≤ 0)
  exact ⟨⟨by linarith [Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk1) (-(7 / 8 : ℝ)), Real.pi_pos],
    hle1.trans (by linarith [Real.pi_gt_three])⟩, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩

/-- Disproof of the finite cosine-damped Bessel product inequality for any truncation sequence `d`
eventually satisfying `dCutB k ≤ d k`. -/
theorem erratum_eq_3_02_finite_false {d : ℕ → ℕ}
    (hd : ∀ᶠ k : ℕ in atTop, dCutB k ≤ d k) :
    ¬ (∃ α > 0, ∀ᶠ k : ℕ in atTop,
      ∀ ξ₁ ∈ Set.Icc (-Real.pi) Real.pi, ∀ ξ₂ ∈ Set.Icc (-Real.pi) Real.pi,
        ∏ j ∈ Finset.range (d k),
          ‖H (z1Ang k ξ₁ * z2Ang k ξ₂ ^ j / ((j ! : ℂ) ^ 2))‖ ≤
          ∏ j ∈ Finset.range (d k),
            (Real.exp (2 * XSqrt k j) / max 1 (α * (XTerm k j) ^ (1 / 4 : ℝ))) *
              Real.exp (XTerm k j * (Real.cos (ξ₁ + (j : ℝ) * ξ₂) - 1))) := by
  rintro ⟨α, _hα, hbd⟩
  refine (Filter.Eventually.exists (?_ : ∀ᶠ k : ℕ in atTop, False)).elim fun _ ↦ id
  filter_upwards [hd, hbd, eq_3_02_lhs_lower, eq_3_02_rhs_upper, eventually_test_ang_in_box,
    eventually_log_sq_lt_rpow_quarter (2 * Real.exp (-2) / Real.pi ^ 2) (by positivity)]
    with k hdk hk_bd hlhs hrhs hmem hlt_q
  have hle := (hlhs (d k) hdk).trans ((hk_bd _ hmem.1 0 hmem.2).trans (hrhs α (d k)))
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2), ← Real.exp_add, Real.exp_le_exp] at hle
  linarith

/-- Disproof of the infinite-product cosine-damped Bessel inequality on `[ -π, π ]^2`. -/
theorem erratum_eq_3_02_false :
    ¬ (∃ α > 0, ∀ᶠ k : ℕ in atTop,
      ∀ ξ₁ ∈ Set.Icc (-Real.pi) Real.pi, ∀ ξ₂ ∈ Set.Icc (-Real.pi) Real.pi,
        ∏' j : ℕ, ‖H (z1Ang k ξ₁ * z2Ang k ξ₂ ^ j / ((j ! : ℂ) ^ 2))‖ ≤
          ∏' j : ℕ,
            (Real.exp (2 * XSqrt k j) / max 1 (α * (XTerm k j) ^ (1 / 4 : ℝ))) *
              Real.exp (XTerm k j * (Real.cos (ξ₁ + (j : ℝ) * ξ₂) - 1))) := by
  rintro ⟨α, _hα, hbd⟩
  refine (Filter.Eventually.exists (?_ : ∀ᶠ k : ℕ in atTop, False)).elim fun _ ↦ id
  filter_upwards [hbd, eq_3_02_lhs_lower, eq_3_02_rhs_upper, eventually_test_ang_in_box,
    eventually_log_sq_lt_rpow_quarter (2 * Real.exp (-2) / Real.pi ^ 2) (by positivity)]
    with k hk_bd hlhs hrhs hmem hlt_q
  let ξ₁ : ℝ := (k : ℝ) ^ (-(7 / 8 : ℝ))
  have hlhs_inf : (1 / 2 : ℝ) * Real.exp (2 * (k : ℝ) - (Real.log (k : ℝ)) ^ 2 - 2) ≤
      ∏' j : ℕ, ‖H (z1Ang k ξ₁ * z2Ang k 0 ^ j / ((j ! : ℂ) ^ 2))‖ :=
    ge_of_tendsto (multipliable_norm_H_ang k ξ₁ 0).hasProd.tendsto_prod_nat
      (eventually_ge_atTop (dCutB k) |>.mono fun n hn ↦ hlhs n hn)
  have hle := hlhs_inf.trans ((hk_bd ξ₁ hmem.1 0 hmem.2).trans
    ((multipliable_eq_3_02_rhs k α ξ₁ 0).tprod_le_of_prod_range_le (hrhs α)))
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2), ← Real.exp_add, Real.exp_le_exp] at hle
  linarith

private lemma intervalIntegral_ge_len_mul_of_cont {f : ℝ → ℝ} (hf : Continuous f)
    (hf_nn : ∀ x, 0 ≤ f x) {a b c : ℝ} (ha : -Real.pi ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi)
    (hfc : ∀ x ∈ Set.Icc a b, c ≤ f x) :
    (b - a) * c ≤ ∫ x in (-Real.pi)..Real.pi, f x := by
  have hbox := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (μ := volume))
    (hf.intervalIntegrable a b) hfc
  rw [intervalIntegral.integral_const, smul_eq_mul] at hbox
  exact hbox.trans (intervalIntegral.integral_mono_interval (μ := volume) ha hab hb
    (Eventually.of_forall hf_nn) (hf.intervalIntegrable (-Real.pi) Real.pi))

/-- Disproof of the literal `cos(ξ₁ - 1)` inequality: for every `d > 0`, the left-hand side
diverges exponentially while the Gaussian right-hand side tends to `0`. -/
theorem erratum_eq_4star_typo_false :
    ¬ (∃ d > 0, ∀ᶠ k : ℕ in atTop,
      ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi,
        Real.exp
          (x1Opt k * Real.cos (ξ₁ - 1) + x1Opt k * x2Opt k * (Real.cos (ξ₁ + ξ₂) - 1)) ≤
        ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi,
          Real.exp (-d * (k : ℝ) ^ 2 * (ξ₁ ^ 2 + ξ₂ ^ 2))) := by
  rintro ⟨d, hd_pos, hbd⟩
  have hpi3 := Real.pi_gt_three; have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hx1_tend : Tendsto (fun k : ℕ ↦ (1 / 25 : ℝ) * Real.exp ((1 / 4 : ℝ) * x1Opt k))
      atTop atTop := (Real.tendsto_exp_atTop.comp ((tendsto_atTop_mono' atTop
    (eventually_ge_atTop 1 |>.mono fun _ hk1 ↦ x1Opt_ge_sq_exp_neg_two hk1)
    (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).atTop_mul_const
      (Real.exp_pos (-2)))).const_mul_atTop (by norm_num))).const_mul_atTop (by norm_num)
  have hrhs_tend : Tendsto (fun k : ℕ ↦ Real.pi / (d * (k : ℝ) ^ 2)) atTop (nhds 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using (tendsto_inv_atTop_zero.comp
      (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
        hd_pos)).const_mul Real.pi
  refine (Filter.Eventually.exists (?_ : ∀ᶠ k : ℕ in atTop, False)).elim fun _ ↦ id
  filter_upwards [eventually_ge_atTop 1, hbd, hx1_tend.eventually_gt_atTop 1,
    (tendsto_order.mp hrhs_tend).2 1 one_pos] with k _ hk_bd hlhs_gt1 hrhs_lt1
  let g : ℝ → ℝ → ℝ := fun ξ₁ ξ₂ ↦
    Real.exp (x1Opt k * Real.cos (ξ₁ - 1) + x1Opt k * x2Opt k * (Real.cos (ξ₁ + ξ₂) - 1))
  have hg_cont : Continuous (Function.uncurry g) := by dsimp only [Function.uncurry, g]; fun_prop
  have hg_pt : ∀ ξ₁ ∈ Set.Icc (9 / 10 : ℝ) (11 / 10),
      ∀ ξ₂ ∈ Set.Icc (-11 / 10 : ℝ) (-9 / 10),
        Real.exp ((1 / 4 : ℝ) * x1Opt k) ≤ g ξ₁ ξ₂ := fun ξ₁ hξ₁ ξ₂ hξ₂ ↦ by
    refine Real.exp_le_exp.mpr ?_
    have hcos1 : (1 / 2 : ℝ) ≤ Real.cos (ξ₁ - 1) := by
      have habs : |ξ₁ - 1| ≤ Real.pi / 3 := abs_le.mpr ⟨by linarith [hξ₁.1], by linarith [hξ₁.2]⟩
      rw [← Real.cos_pi_div_three, ← Real.cos_abs (ξ₁ - 1)]
      exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _,
        habs.trans (by linarith [Real.pi_pos])⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ habs
    have hcos2 : -(1 / 4 : ℝ) ≤ Real.cos (ξ₁ + ξ₂) - 1 := by
      have hsin := (Real.abs_sin_le_abs).trans (abs_le.mpr
        ⟨by linarith [hξ₁.1, hξ₂.1], by linarith [hξ₁.2, hξ₂.2]⟩ : |(ξ₁ + ξ₂) / 2| ≤ 1 / 10)
      have h := Real.cos_two_mul ((ξ₁ + ξ₂) / 2)
      rw [show 2 * ((ξ₁ + ξ₂) / 2) = ξ₁ + ξ₂ by ring, Real.cos_sq'] at h
      nlinarith [abs_le.mp hsin]
    have hx1 := x1Opt_nonneg k; have hx2 := x2Opt_nonneg k; have hx21 := x2Opt_le_one k
    nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : -(1 / 4 : ℝ) * x2Opt k ≤
      x2Opt k * (Real.cos (ξ₁ + ξ₂) - 1)) hx1]
  have hinner_ge : ∀ ξ₁ ∈ Set.Icc (9 / 10 : ℝ) (11 / 10),
      (1 / 5 : ℝ) * Real.exp ((1 / 4 : ℝ) * x1Opt k) ≤
        ∫ ξ₂ in (-Real.pi)..Real.pi, g ξ₁ ξ₂ := fun ξ₁ hξ₁ ↦ by
    have h := intervalIntegral_ge_len_mul_of_cont
      (hg_cont.comp (continuous_const.prodMk continuous_id)) (fun _ ↦ (Real.exp_pos _).le)
      (by linarith) (by norm_num : (-11 / 10 : ℝ) ≤ -9 / 10) (by linarith) (hg_pt ξ₁ hξ₁)
    dsimp only [Function.comp_def, Function.uncurry, id_eq] at h; linarith
  have houter_ge : (1 / 25 : ℝ) * Real.exp ((1 / 4 : ℝ) * x1Opt k) ≤
      ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi, g ξ₁ ξ₂ := by
    linarith [intervalIntegral_ge_len_mul_of_cont
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) hg_cont (-Real.pi) Real.pi)
      (fun _ ↦ intervalIntegral.integral_nonneg hpi_le fun _ _ ↦ (Real.exp_pos _).le)
      (by linarith) (by norm_num : (9 / 10 : ℝ) ≤ 11 / 10) (by linarith) hinner_ge]
  have hgauss : ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi,
      Real.exp (-d * (k : ℝ) ^ 2 * (ξ₁ ^ 2 + ξ₂ ^ 2)) ≤ Real.pi / (d * (k : ℝ) ^ 2) := by
    simpa only [neg_mul] using integral_exp_neg_mul_sq_box (c := d * (k : ℝ) ^ 2) (by positivity)
  linarith

/-! ### Erratum 2: Part (b) additive remainder in exponential truncation -/

private lemma exp_zAng_zero_eq {k : ℕ} (hk1 : 1 ≤ k) :
    (z1Ang k 0) ^ ((1 / 2 : ℝ) : ℂ) * Complex.exp ((z2Ang k 0) ^ ((1 / 2 : ℝ) : ℂ)) =
      (k : ℂ) := by
  rw [z1Ang_zero_ang, z2Ang_zero_ang, ← Complex.ofReal_cpow (x1Opt_nonneg k),
    ← Complex.ofReal_cpow (x2Opt_nonneg k), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    ← Complex.ofReal_exp]
  exact_mod_cast sqrt_x1Opt_mul_exp_sqrt_x2Opt hk1

/-- Divergence to `+∞` of the ratio between the exact truncation remainder at `(0, 0)` and the
scale `√(x2Opt k)^(dCutB k) / (dCutB k)!`. -/
theorem erratum_eq_3_06_additive_tendsto :
    Tendsto (fun k : ℕ ↦
      ‖∏ j ∈ Finset.range (dCutB k), Complex.exp (2 * ZTerm k 0 0 j) -
        Complex.exp (2 * (z1Ang k 0) ^ ((1 / 2 : ℝ) : ℂ) *
          Complex.exp ((z2Ang k 0) ^ ((1 / 2 : ℝ) : ℂ)))‖ /
        (Real.sqrt (x2Opt k) ^ (dCutB k) / ((dCutB k)! : ℝ))) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (((Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two)).atTop_mul_atTop₀
      tendsto_natCast_atTop_atTop).atTop_mul_const (Real.exp_pos (-1)))
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_order.mp tendsto_prefactorTail_dCutB).2 1 one_pos] with k hk2 htail1
  have hk1 : 1 ≤ k := le_trans (by decide : 1 ≤ 2) hk2
  let d : ℕ := dCutB k; let T : ℝ := ∑' m : ℕ, XSqrt k (m + d)
  have hsX := hasSum_XSqrt hk1
  have hT_nn : 0 ≤ T := tsum_nonneg fun _ ↦ XSqrt_nonneg k _
  have hsum_eq : ∑ j ∈ Finset.range d, XSqrt k j = (k : ℝ) - T := eq_sub_of_add_eq (by
    dsimp only [T]; simpa [hsX.tsum_eq] using hsX.summable.sum_add_tsum_nat_add d)
  have hZsum : ∑ j ∈ Finset.range d, ZTerm k 0 0 j = (((k : ℝ) - T : ℝ) : ℂ) := by
    simp_rw [ZTerm_zero_ang]; rw [← Complex.ofReal_sum, hsum_eq]
  have hnorm_eq : ‖∏ j ∈ Finset.range d, Complex.exp (2 * ZTerm k 0 0 j) -
        Complex.exp (2 * (z1Ang k 0) ^ ((1 / 2 : ℝ) : ℂ) *
          Complex.exp ((z2Ang k 0) ^ ((1 / 2 : ℝ) : ℂ)))‖ =
      Real.exp (2 * (k : ℝ)) * (1 - Real.exp (-2 * T)) := by
    have hprod_eq : (∏ j ∈ Finset.range d, Complex.exp (2 * ZTerm k 0 0 j)) =
        (Real.exp (2 * ((k : ℝ) - T)) : ℂ) := by
      rw [← Complex.exp_sum, ← Finset.mul_sum, hZsum]; push_cast; rfl
    have hmain_eq : Complex.exp (2 * (z1Ang k 0) ^ ((1 / 2 : ℝ) : ℂ) *
          Complex.exp ((z2Ang k 0) ^ ((1 / 2 : ℝ) : ℂ))) = (Real.exp (2 * (k : ℝ)) : ℂ) := by
      rw [mul_assoc, exp_zAng_zero_eq hk1,
        show (2 : ℂ) * (k : ℂ) = ((2 * (k : ℝ) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
    rw [hprod_eq, hmain_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith))),
      show 2 * ((k : ℝ) - T) = 2 * (k : ℝ) + -2 * T by ring, Real.exp_add]; ring
  have hT_le_tail : 2 * T ≤ 1 := by
    have hpre := prefactorTail_norm_le hk1 d 0 0
    simp only [zero_div, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, mul_assoc]
      at hpre
    rw [← Complex.ofReal_exp, ← Complex.ofReal_mul, sqrt_x1Opt_mul_exp_sqrt_x2Opt hk1,
      ← mul_assoc, hZsum, show (2 : ℂ) * ((k : ℝ) : ℂ) - 2 * (((k : ℝ) - T : ℝ) : ℂ) =
        ((2 * T : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at hpre
    exact hpre.trans htail1.le
  have hT_ge : (k : ℝ) * Real.exp (-1) * (Real.sqrt (x2Opt k) ^ d / (d ! : ℝ)) ≤ T := by
    have h0 := ((summable_nat_add_iff d).mpr hsX.summable).le_tsum 0 fun _ _ ↦ XSqrt_nonneg k _
    rw [zero_add, XSqrt_eq_mul_pow, mul_div_assoc] at h0
    exact (mul_le_mul_of_nonneg_right (sqrt_x1Opt_ge_exp_neg_one hk1)
      (div_nonneg (pow_nonneg (Real.sqrt_nonneg (x2Opt k)) d) (Nat.cast_nonneg (d !)))).trans h0
  have h1m_ge : T ≤ 1 - Real.exp (-2 * T) := by
    simpa [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using
      half_le_one_sub_exp_neg (by positivity : 0 ≤ 2 * T) hT_le_tail
  have hden_pos : 0 < Real.sqrt (x2Opt k) ^ d / (d ! : ℝ) :=
    div_pos (pow_pos (Real.sqrt_pos.mpr (x2Opt_pos hk2)) d) (by positivity)
  rw [hnorm_eq, le_div_iff₀ hden_pos]
  exact (mul_le_mul_of_nonneg_left (hT_ge.trans h1m_ge)
    (Real.exp_pos (2 * (k : ℝ))).le).trans_eq' (by dsimp only [Function.comp_def]; ring)

/-- Disproof of the additive `O(x_2^{d/2} / d!)` numerator remainder on the inner disk
`ξ₁^2 + ξ₂^2 ≤ rCut k ε ^ 2` for every `ε > 0`. -/
theorem erratum_eq_3_06_additive_false {ε : ℝ} (_hε : 0 < ε) :
    ¬ (∃ C : ℝ, ∀ᶠ k : ℕ in atTop, ∀ ξ₁ ξ₂ : ℝ,
      ξ₁ ^ 2 + ξ₂ ^ 2 ≤ (rCut k ε) ^ 2 →
        ‖((z1Ang k ξ₁ ^ k)⁻¹ * (z2Ang k ξ₂ ^ (k - 1))⁻¹ *
            ∏ j ∈ Finset.range (dCutB k), Complex.exp (2 * ZTerm k ξ₁ ξ₂ j)) -
          Complex.exp
              (2 * (z1Ang k ξ₁) ^ ((1 / 2 : ℝ) : ℂ) *
                Complex.exp ((z2Ang k ξ₂) ^ ((1 / 2 : ℝ) : ℂ))) /
            (z1Ang k ξ₁ ^ k * z2Ang k ξ₂ ^ (k - 1))‖ ≤
          C * (Real.sqrt (x2Opt k) ^ (dCutB k) / ((dCutB k)! : ℝ)) /
            ‖z1Ang k ξ₁ ^ k * z2Ang k ξ₂ ^ (k - 1)‖) := by
  rintro ⟨C, hbd⟩
  refine (Filter.Eventually.exists (?_ : ∀ᶠ k : ℕ in atTop, False)).elim fun _ ↦ id
  filter_upwards [eventually_ge_atTop 2, hbd,
    erratum_eq_3_06_additive_tendsto.eventually_gt_atTop C] with k hk2 hk_bd hgt
  have hk1 : 1 ≤ k := le_trans (by decide : 1 ≤ 2) hk2
  have h0 := hk_bd 0 0 (by simp only [zero_pow (by decide : 2 ≠ 0), add_zero]; exact sq_nonneg _)
  have hden_ne : z1Ang k 0 ^ k * z2Ang k 0 ^ (k - 1) ≠ 0 := mul_ne_zero
    (pow_ne_zero k (z1Ang_ne_zero hk1 0)) (pow_ne_zero (k - 1) (z2Ang_ne_zero hk2 0))
  rw [← mul_inv_rev, mul_comm (z2Ang k 0 ^ (k - 1)), inv_mul_eq_div, div_sub_div_same,
    norm_div] at h0
  have hmul := (div_le_div_iff_of_pos_right (norm_pos_iff.mpr hden_ne)).mp h0
  have hden_tail_pos : 0 < Real.sqrt (x2Opt k) ^ (dCutB k) / ((dCutB k)! : ℝ) :=
    div_pos (pow_pos (Real.sqrt_pos.mpr (x2Opt_pos hk2)) _) (by positivity)
  linarith [(div_le_iff₀ hden_tail_pos).mpr hmul]

/-! ### Erratum 3: Part (b) quadratic-form sign flip `-2 ξ₁ ξ₂ √x₂` -/

/-- Erroneous quadratic form with flipped cross-term sign `-2 ξ₁ ξ₂ √(x2Opt k)`. -/
noncomputable def quadFormWrong (k : ℕ) (ξ₁ ξ₂ : ℝ) : ℝ :=
  ξ₁ ^ 2 + (x2Opt k + Real.sqrt (x2Opt k)) * ξ₂ ^ 2 - 2 * ξ₁ * ξ₂ * Real.sqrt (x2Opt k)

/-- Definitional formula for `quadFormWrong`. -/
theorem quadFormWrong_def (k : ℕ) (ξ₁ ξ₂ : ℝ) :
    quadFormWrong k ξ₁ ξ₂ =
      ξ₁ ^ 2 + (x2Opt k + Real.sqrt (x2Opt k)) * ξ₂ ^ 2 - 2 * ξ₁ * ξ₂ * Real.sqrt (x2Opt k) :=
  by rfl

/-- Evaluation of `quadFormWrong` at `(0, 0)`. -/
@[simp] theorem quadFormWrong_zero_ang (k : ℕ) : quadFormWrong k 0 0 = 0 := by
  simp [quadFormWrong_def]

private lemma quadFormWrong_eq_quadFormB_neg (k : ℕ) (ξ₁ ξ₂ : ℝ) :
    quadFormWrong k ξ₁ ξ₂ = quadFormB k ξ₁ (-ξ₂) := by
  rw [quadFormWrong_def, quadFormB_def]; ring

/-- Exact difference between `quadFormB` and `quadFormWrong` at `(1, 1)`, showing they are unequal
for every `k ≥ 2`. -/
theorem erratum_quadForm_sign_diff {k : ℕ} (hk : 2 ≤ k) :
    quadFormB k 1 1 - quadFormWrong k 1 1 = 4 * Real.sqrt (x2Opt k) ∧
      quadFormWrong k 1 1 ≠ quadFormB k 1 1 := by
  have hdiff : quadFormB k 1 1 - quadFormWrong k 1 1 = 4 * Real.sqrt (x2Opt k) := by
    rw [quadFormB_def, quadFormWrong_def]; ring
  exact ⟨hdiff, fun heq ↦ by linarith [Real.sqrt_pos.mpr (x2Opt_pos hk)]⟩

/-- Disproof of the sign-flipped saddle-point exponent expansion with `quadFormWrong` on the inner
disk `ξ₁^2 + ξ₂^2 ≤ rCut k ε ^ 2` for `ε ∈ (0, 1 / 6)`. -/
theorem erratum_eq_3_07_sign_false {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 6)) :
    ¬ (∃ (C : ℝ) (R : ℕ → ℝ → ℝ → ℂ), ∀ᶠ k : ℕ in atTop,
      ∀ ξ₁ ξ₂ : ℝ, ξ₁ ^ 2 + ξ₂ ^ 2 ≤ (rCut k ε) ^ 2 →
        ((z1Ang k ξ₁ ^ k)⁻¹ * (z2Ang k ξ₂ ^ (k - 1))⁻¹ *
            ∏ j ∈ Finset.range (dCutB k), Complex.exp (2 * ZTerm k ξ₁ ξ₂ j)) =
          ((Real.exp (2 * (k : ℝ)) / (x1Opt k ^ k * x2Opt k ^ (k - 1)) : ℝ) : ℂ) *
            Complex.exp (-((k : ℝ) / 4 * quadFormWrong k ξ₁ ξ₂ : ℂ) + R k ξ₁ ξ₂) ∧
          ‖R k ξ₁ ξ₂‖ ≤
            C * ((k : ℝ) * (ξ₁ ^ 2 + ξ₂ ^ 2) ^ (3 / 2 : ℝ) + Real.exp (-(k : ℝ)))) := by
  rintro ⟨C, R, hbd⟩
  obtain ⟨E, hE_lim, hE_bd⟩ := prefactorErr_tendsto_zero hε
  have h2eps : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (2 * ε)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith [hε.1] : 0 < 2 * ε)).comp tendsto_natCast_atTop_atTop
  have hRem_lim : Tendsto (fun k : ℕ ↦ C * ((2 : ℝ) ^ (3 / 2 : ℝ) * (k : ℝ) ^ (-(1 / 2 : ℝ)) +
      Real.exp (-(k : ℝ)))) atTop (nhds 0) := by
    simpa only [Function.comp_def, add_zero, mul_zero] using
      ((tendsto_rpow_neg_const_mul ((2 : ℝ) ^ (3 / 2 : ℝ)) (1 / 2) (by norm_num)).add
        (Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))).const_mul C
  refine (Filter.Eventually.exists (?_ : ∀ᶠ k : ℕ in atTop, False)).elim fun _ ↦ id
  filter_upwards [eventually_ge_atTop 2, hbd, hE_bd, h2eps.eventually_ge_atTop 2,
    (tendsto_order.mp hE_lim).2 (1 / 4) (by norm_num),
    (tendsto_order.mp hRem_lim).2 (1 / 4) (by norm_num)]
    with k hk2 hk_bd hk_E hk2e hE_small hR_small
  have hk1 : 1 ≤ k := le_trans (by decide : 1 ≤ 2) hk2
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  let ξ : ℝ := (k : ℝ) ^ (-(1 / 2 : ℝ))
  have hξ2 : ξ ^ 2 = (k : ℝ)⁻¹ := by
    dsimp [ξ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le,
      show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have hξ_sq : ξ ^ 2 + ξ ^ 2 = 2 * (k : ℝ)⁻¹ := by rw [hξ2]; ring
  have hdisk : ξ ^ 2 + ξ ^ 2 ≤ (rCut k ε) ^ 2 := by
    rw [hξ_sq, rCut_sq, show (-1 + 2 * ε : ℝ) = (-1) + 2 * ε by ring,
      Real.rpow_add hk_pos, Real.rpow_neg_one, mul_comm 2]
    exact mul_le_mul_of_nonneg_left hk2e (inv_nonneg.mpr hk_pos.le)
  obtain ⟨heq_wrong, hR_bd⟩ := hk_bd ξ ξ hdisk
  have hpref_ne : ((Real.exp (2 * (k : ℝ)) /
      (x1Opt k ^ k * x2Opt k ^ (k - 1)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (div_pos (Real.exp_pos _) (mul_pos (pow_pos (x1Opt_pos hk1) k)
      (pow_pos (x2Opt_pos hk2) (k - 1)))).ne'
  have hexp_eq : Complex.exp (-((k : ℝ) / 4 * quadFormB k ξ ξ : ℂ) + prefactorErr k ξ ξ) =
      Complex.exp (-((k : ℝ) / 4 * quadFormWrong k ξ ξ : ℂ) + R k ξ ξ) := by
    refine mul_left_cancel₀ hpref_ne ?_
    rw [Complex.exp_add, show -((k : ℝ) / 4 * (quadFormB k ξ ξ : ℂ)) =
        ((-(k : ℝ) / 4 * quadFormB k ξ ξ : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, ← mul_assoc, ← Complex.ofReal_mul]
    exact (prefactor_eq_exp_quadFormB_mul hk2 ξ ξ).symm.trans heq_wrong
  have hre_eq :=
    Real.exp_injective (by simpa only [Complex.norm_exp] using congrArg norm hexp_eq)
  have hre_cast : ∀ (a : ℝ) (z : ℂ),
      (-((k : ℝ) / 4 * (a : ℂ)) + z).re = -((k : ℝ) / 4 * a) + z.re := fun a z ↦ by simp
  rw [hre_cast (quadFormB k ξ ξ), hre_cast (quadFormWrong k ξ ξ)] at hre_eq
  have hdiff_id : (k : ℝ) / 4 * (quadFormB k ξ ξ - quadFormWrong k ξ ξ) =
      Real.sqrt (x2Opt k) := by
    rw [show quadFormB k ξ ξ - quadFormWrong k ξ ξ = 4 * Real.sqrt (x2Opt k) * ξ ^ 2 by
      rw [quadFormB_def, quadFormWrong_def]; ring, hξ2]; field_simp [hk_pos.ne']
  have hx2_ge : (1 / 2 : ℝ) ≤ Real.sqrt (x2Opt k) := by
    have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    rw [sqrt_x2Opt hk1, le_div_iff₀ hk_pos]; linarith
  have hR_eq : (k : ℝ) * (ξ ^ 2 + ξ ^ 2) ^ (3 / 2 : ℝ) =
      (2 : ℝ) ^ (3 / 2 : ℝ) * (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [hξ_sq, Real.mul_rpow (by norm_num) (inv_nonneg.mpr hk_pos.le), ← Real.rpow_neg_one,
      ← Real.rpow_mul hk_pos.le]; nth_rw 1 [← Real.rpow_one (k : ℝ)]
    rw [mul_left_comm, ← Real.rpow_add hk_pos]; congr 2; norm_num
  rw [hR_eq] at hR_bd
  linarith [hk_E ξ ξ hdisk, hE_small, hR_bd, hR_small, Complex.re_le_norm (prefactorErr k ξ ξ),
    (by simpa using Complex.re_le_norm (-R k ξ ξ) : -(R k ξ ξ).re ≤ ‖R k ξ ξ‖)]

/-! ### Erratum 4: `jCutPaper` cutoff, Bessel product asymptotics, and Gaussian decay -/

/-- Erroneous truncation cutoff `⌊log k / log log k⌋`. -/
noncomputable def jCutPaper (k : ℕ) : ℕ :=
  ⌊Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))⌋₊

/-- Definitional formula for `jCutPaper`. -/
theorem jCutPaper_def (k : ℕ) :
    jCutPaper k = ⌊Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))⌋₊ := by rfl

/-- Evaluation of `jCutPaper` at `k = 0`. -/
@[simp] theorem jCutPaper_zero : jCutPaper 0 = 0 := by simp [jCutPaper_def]

/-- Evaluation of `jCutPaper` at `k = 1`. -/
@[simp] theorem jCutPaper_one : jCutPaper 1 = 0 := by simp [jCutPaper_def]

/-- Evaluation of `jCutPaper` at `k = 2`. -/
@[simp] theorem jCutPaper_two : jCutPaper 2 = 0 := by
  rw [jCutPaper_def]; apply Nat.floor_of_nonpos
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  exact_mod_cast div_nonpos_of_nonneg_of_nonpos
    hlog2_pos.le (Real.log_neg hlog2_pos log_two_lt_one).le

private lemma tendsto_jCutPaper_atTop : Tendsto jCutPaper atTop atTop :=
  tendsto_nat_floor_atTop.comp tendsto_log_div_log_log_nat

private lemma jCutPaper_le {k : ℕ} (hL : 0 ≤ Real.log (k : ℝ))
    (hLL : 0 ≤ Real.log (Real.log (k : ℝ))) :
    (jCutPaper k : ℝ) ≤ Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)) := by
  rw [jCutPaper_def]; exact Nat.floor_le (div_nonneg hL hLL)

private lemma c_pow_jCutPaper_le_exp {c : ℝ} (hc : 0 ≤ c) {k : ℕ}
    (hL1 : 1 ≤ Real.log (k : ℝ)) (hLL1 : 1 ≤ Real.log (Real.log (k : ℝ))) :
    c ^ (jCutPaper k) ≤ Real.exp (Real.log (max 1 c) * Real.log (k : ℝ)) := by
  have hJ := (jCutPaper_le (by linarith) (by linarith)).trans (div_le_self (by linarith) hLL1)
  have h2 : (max 1 c) ^ (jCutPaper k) = Real.exp ((jCutPaper k : ℝ) * Real.log (max 1 c)) := by
    rw [Real.exp_nat_mul, Real.exp_log (one_pos.trans_le (le_max_left 1 c))]
  exact (pow_le_pow_left₀ hc (le_max_right 1 c) _).trans (h2 ▸ Real.exp_le_exp.mpr
    ((mul_le_mul_of_nonneg_right hJ (Real.log_nonneg (le_max_left 1 c))).trans_eq (mul_comm _ _)))

private lemma factorial_jCutPaper_le :
    ∀ᶠ k : ℕ in atTop, ((jCutPaper k)! : ℝ) ≤ (k : ℝ) *
      Real.exp (-(Real.log (k : ℝ) * Real.log (Real.log (Real.log (k : ℝ))) /
        Real.log (Real.log (k : ℝ)))) := by
  filter_upwards [eventually_ge_atTop 3, tendsto_jCutPaper_atTop.eventually_ge_atTop 1,
    tendsto_log_nat.eventually_gt_atTop 1, tendsto_ll_nat.eventually_gt_atTop 1]
    with k hk3 hj1 hL1 hLL1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  let L := Real.log (k : ℝ); let LL := Real.log L; let LLL := Real.log LL
  have hj_le : (jCutPaper k : ℝ) ≤ L / LL := jCutPaper_le (by linarith) (by linarith)
  have hlog_j : Real.log (jCutPaper k : ℝ) ≤ LL - LLL := by
    simpa only [Real.log_div (by linarith : L ≠ 0) (by linarith : LL ≠ 0)] using
      Real.log_le_log (Nat.cast_pos.mpr hj1) hj_le
  have hexp_eq : Real.exp ((L / LL) * (LL - LLL)) = (k : ℝ) * Real.exp (-(L * LLL / LL)) := by
    rw [show (L / LL) * (LL - LLL) = L + -(L * LLL / LL) by
      field_simp [(by linarith : LL ≠ 0)]; ring, Real.exp_add, Real.exp_log hk_pos]
  exact (factorial_le_exp_mul_log (jCutPaper k)).trans (hexp_eq ▸ Real.exp_le_exp.mpr
    (mul_le_mul hj_le hlog_j (Real.log_nonneg (by exact_mod_cast hj1))
      (div_nonneg (by linarith) (by linarith))))

/-- Proof that `(k / (jCutPaper k)!) / log k → ∞`, refuting the assumption that `k / j(k)!` is
sub-logarithmic or bounded. -/
theorem erratum_k_div_jCutPaper_factorial_tendsto :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) / ((jCutPaper k)! : ℝ)) / Real.log (k : ℝ)) atTop atTop := by
  have hexp_tend : Tendsto (fun k : ℕ ↦ Real.exp (Real.log (k : ℝ) *
      Real.log (Real.log (Real.log (k : ℝ))) / Real.log (Real.log (k : ℝ)) -
        Real.log (Real.log (k : ℝ)))) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_log_div_log_log_nat.atTop_mul_atTop₀
      (tendsto_lll_nat.atTop_add tendsto_ll_sq_div_log_nat.neg)).congr' (by
        filter_upwards [tendsto_log_nat.eventually_gt_atTop 0,
          tendsto_ll_nat.eventually_gt_atTop 0] with k hL hLL
        field_simp [hL.ne', hLL.ne']; ring))
  refine tendsto_atTop_mono' atTop ?_ hexp_tend
  filter_upwards [eventually_ge_atTop 3, tendsto_log_nat.eventually_gt_atTop 1,
    tendsto_ll_nat.eventually_gt_atTop 1, factorial_jCutPaper_le]
    with k hk3 hL1 hLL1 hfac_le
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hdiv1 : Real.exp (Real.log (k : ℝ) * Real.log (Real.log (Real.log (k : ℝ))) /
      Real.log (Real.log (k : ℝ))) ≤ (k : ℝ) / ((jCutPaper k)! : ℝ) :=
    (div_le_div_of_nonneg_left hk_pos.le (by positivity) hfac_le).trans_eq'
      (by rw [Real.exp_neg]; field_simp [hk_pos.ne'])
  rw [Real.exp_sub, Real.exp_log (by linarith)]
  exact div_le_div_of_nonneg_right hdiv1 (by linarith)

/-- Disproof of the `k^{O(log log log k / log log k)}` tail bound: for every `C : ℝ`, eventually
the tail product is strictly smaller than `k ^ (-C * (log log log k / log log k))`. -/
theorem erratum_eq_3_10_false :
    ∀ C : ℝ, ∀ᶠ k : ℕ in atTop,
      Real.exp (-2 * ∑ j ∈ Finset.Ico (jCutPaper k) (dCutB k), XSqrt k j) <
        (k : ℝ) ^ (-C *
          (Real.log (Real.log (Real.log (k : ℝ))) / Real.log (Real.log (k : ℝ)))) := by
  intro C
  have hL_mul : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ) *
      Real.log (Real.log (Real.log (k : ℝ))) / Real.log (Real.log (k : ℝ))) atTop atTop := by
    simpa only [mul_div_right_comm] using
      tendsto_log_div_log_log_nat.atTop_mul_atTop₀ tendsto_lll_nat
  filter_upwards [eventually_ge_atTop 3, tendsto_jCutPaper_atTop.eventually_ge_atTop 2,
    tendsto_log_nat.eventually_gt_atTop 1, tendsto_ll_nat.eventually_gt_atTop 1,
    eventually_log_le_half_nat, hL_mul.eventually_ge_atTop (max 3 (2 * |C| + 3)),
    factorial_jCutPaper_le] with k hk3 hj2 hL1 hLL1 hL_le hu_ge hfac_le
  let L := Real.log (k : ℝ); let LL := Real.log L; let LLL := Real.log LL; let j := jCutPaper k
  have hk1 : 1 ≤ k := (by omega); have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hj_le : (j : ℝ) ≤ L / LL := jCutPaper_le (by linarith) (by linarith)
  have hj_lt_d : j < dCutB k := by
    have hd_gt : 2 * (L / LL) - 1 < (dCutB k : ℝ) := by
      rw [dCutB_def, mul_div_assoc]; exact Nat.sub_one_lt_floor _
    exact_mod_cast (by linarith [le_trans (by exact_mod_cast hj2 : (2 : ℝ) ≤ j) hj_le] :
      (j : ℝ) < dCutB k)
  have hx_ge : Real.exp (L * LLL / LL - 1) / 2 ≤ XSqrt k j := by
    have hjk := hj_le.trans ((div_le_self (by linarith) hLL1.le).trans hL_le)
    have hdiv := div_le_div₀ (by positivity) (mul_le_mul (sqrt_x1Opt_ge_exp_neg_one hk1)
      (sqrt_x2Opt_pow_ge_half hk1 hjk) (by norm_num) (Real.sqrt_nonneg _)) (by positivity) hfac_le
    rw [← XSqrt_eq_mul_pow] at hdiv
    refine hdiv.trans_eq' ?_
    dsimp only [L, LL, LLL]
    rw [Real.exp_sub, Real.exp_neg, Real.exp_neg]; field_simp [hk_pos.ne']
  have hsum_ge : XSqrt k j ≤ ∑ i ∈ Finset.Ico j (dCutB k), XSqrt k i :=
    Finset.single_le_sum (fun i _ ↦ XSqrt_nonneg k i) (Finset.mem_Ico.mpr ⟨le_rfl, hj_lt_d⟩)
  let u : ℝ := L * LLL / LL
  have hCu_lt : C * u < Real.exp (u - 1) := by
    have hu_ge3 : 3 ≤ u := le_trans (le_max_left 3 _) hu_ge
    have hexp_u := exp_ge_one_add_add_sq_half (by linarith : 0 ≤ u - 1)
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith : 0 ≤ u),
      le_trans (le_max_right 3 _) hu_ge]
  rw [Real.rpow_def_of_pos hk_pos, show Real.log (k : ℝ) * (-C * (LLL / LL)) = -C * u by
    dsimp [u, L, LL, LLL]; ring, Real.exp_lt_exp]
  linarith

private lemma prod_rpow_neg_half_XSqrt_le :
    ∀ᶠ k : ℕ in atTop,
      ∏ j ∈ Finset.range (jCutPaper k), (XSqrt k j) ^ (-(1 / 2 : ℝ)) ≤
        Real.exp (-(Real.log (k : ℝ)) ^ 2 / (4 * Real.log (Real.log (k : ℝ))) -
          (1 / 4 : ℝ) * ((Real.log (k : ℝ)) ^ 2 * Real.log (Real.log (Real.log (k : ℝ))) /
            (Real.log (Real.log (k : ℝ))) ^ 2) + (3 / 2 : ℝ) * Real.log (k : ℝ)) := by
  filter_upwards [eventually_ge_atTop 2, tendsto_jCutPaper_atTop.eventually_ge_atTop 1,
    tendsto_log_nat.eventually_gt_atTop 1, tendsto_ll_nat.eventually_gt_atTop 1,
    (tendsto_order.mp tendsto_lll_div_ll).2 1 one_pos, eventually_log_le_half_nat]
    with k hk2 hj1 hL1 hLL1 hlll_lt1 hL_le
  let L := Real.log (k : ℝ); let LL := Real.log L; let LLL := Real.log LL; let J := jCutPaper k
  have hk1 : 1 ≤ k := (by omega); have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hj_le : (J : ℝ) ≤ L / LL := jCutPaper_le (by linarith) (by linarith)
  have hj_gt : L / LL - 1 < (J : ℝ) := by
    dsimp only [J]; rw [jCutPaper_def]; exact Nat.sub_one_lt_floor _
  have hterm_le : ∀ j ∈ Finset.range J, (XSqrt k j) ^ (-(1 / 2 : ℝ)) ≤
      Real.exp (-(1 / 2 : ℝ) * (L - 1 - Real.log 2 - (j : ℝ) * Real.log (j : ℝ))) :=
    fun j hj ↦ by
      have hjl : (j : ℝ) ≤ (k : ℝ) / 2 := ((by exact_mod_cast (Finset.mem_range.mp hj).le :
        (j : ℝ) ≤ J)).trans (hj_le.trans ((div_le_self (by linarith) hLL1.le).trans hL_le))
      have hx_ge : Real.exp (L - 1 - Real.log 2 - (j : ℝ) * Real.log (j : ℝ)) ≤ XSqrt k j := by
        rw [Real.exp_sub, Real.exp_sub, Real.exp_sub, Real.exp_log hk_pos,
          Real.exp_log (by norm_num : (0 : ℝ) < 2), XSqrt_eq_mul_pow]
        exact (div_le_div₀ (by positivity) (mul_le_mul (sqrt_x1Opt_ge_exp_neg_one hk1)
          (sqrt_x2Opt_pow_ge_half hk1 hjl) (by norm_num) (Real.sqrt_nonneg _))
          (by positivity) (factorial_le_exp_mul_log j)).trans_eq' (by rw [Real.exp_neg]; ring)
      exact (Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hx_ge (by norm_num)).trans_eq
        (by rw [← Real.exp_mul, mul_comm])
  have hprod_le : ∏ j ∈ Finset.range J, (XSqrt k j) ^ (-(1 / 2 : ℝ)) ≤
      Real.exp (-(1 / 2 : ℝ) * (J : ℝ) * L + (1 / 2 : ℝ) * (J : ℝ) * (1 + Real.log 2) +
        (1 / 2 : ℝ) * ∑ j ∈ Finset.range J, (j : ℝ) * Real.log (j : ℝ)) := by
    refine ((Finset.prod_le_prod₀ (fun j _ ↦ Real.rpow_nonneg (XSqrt_nonneg k j) _)
      hterm_le).trans_eq (Real.exp_sum _ _).symm).trans_eq (congrArg Real.exp ?_)
    simp_rw [show ∀ j : ℕ, -(1 / 2 : ℝ) * (L - 1 - Real.log 2 - (j : ℝ) * Real.log (j : ℝ)) =
      -(1 / 2 : ℝ) * L + (1 / 2 : ℝ) * (1 + Real.log 2) +
        (1 / 2 : ℝ) * ((j : ℝ) * Real.log (j : ℝ)) from fun _ ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  have hsum_pLog : ∑ j ∈ Finset.range J, (j : ℝ) * Real.log (j : ℝ) ≤
      (1 / 2 : ℝ) * (L ^ 2 / LL) - (1 / 2 : ℝ) * (L ^ 2 * LLL / LL ^ 2) := by
    have hlog_le : ∀ j ∈ Finset.range J, (j : ℝ) * Real.log (j : ℝ) ≤ (j : ℝ) * (LL - LLL) :=
      fun j hj ↦ (Nat.eq_zero_or_pos j).elim (fun h0 ↦ by simp [h0]) fun hj_pos ↦ by
        have hle := Real.log_le_log (Nat.cast_pos.mpr hj_pos)
          (((by exact_mod_cast (Finset.mem_range.mp hj).le : (j : ℝ) ≤ J)).trans hj_le)
        rw [Real.log_div (by linarith : L ≠ 0) (by linarith : LL ≠ 0)] at hle
        exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg j)
    have hnat : ∀ n : ℕ, 2 * ∑ j ∈ Finset.range n, (j : ℝ) ≤ (n : ℝ) ^ 2 := fun n ↦ by
      induction n with | zero => simp | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, Nat.cast_succ]; nlinarith
    have hsum_j : ∑ j ∈ Finset.range J, (j : ℝ) ≤ L ^ 2 / (2 * LL ^ 2) := by
      have hsq := (hnat J).trans (pow_le_pow_left₀ (Nat.cast_nonneg J) hj_le 2)
      rw [div_pow] at hsq; linarith [show L ^ 2 / LL ^ 2 = 2 * (L ^ 2 / (2 * LL ^ 2)) by ring]
    have hdiff_nn : 0 ≤ LL - LLL := by linarith [(div_lt_one (by linarith : 0 < LL)).mp hlll_lt1]
    exact ((Finset.sum_le_sum hlog_le).trans_eq (Finset.sum_mul _ _ _).symm).trans
      ((mul_le_mul_of_nonneg_right hsum_j hdiff_nn).trans_eq
        (by field_simp [(by linarith : LL ≠ 0)]))
  have hJ_le_L : (J : ℝ) ≤ L := hj_le.trans (div_le_self (by linarith) hLL1.le)
  have hJL_ge : L ^ 2 / LL - L ≤ (J : ℝ) * L := by
    linarith [mul_le_mul_of_nonneg_right hj_gt.le (by linarith : 0 ≤ L),
      show (L / LL - 1) * L = L ^ 2 / LL - L by ring]
  refine hprod_le.trans (Real.exp_le_exp.mpr ?_)
  dsimp only [L, LL, LLL] at hJL_ge hsum_pLog hJ_le_L hL1 ⊢
  linarith [hJL_ge, hsum_pLog,
    show -(1 / 2 : ℝ) * (J : ℝ) * Real.log (k : ℝ) = -(1 / 2 : ℝ) * ((J : ℝ) * Real.log k) by
      ring,
    show (1 / 2 : ℝ) * (J : ℝ) * (1 + Real.log 2) ≤ Real.log (k : ℝ) by
      nlinarith [log_two_lt_one, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)],
    show -(Real.log (k : ℝ)) ^ 2 / (4 * Real.log (Real.log (k : ℝ))) =
      -(1 / 4 : ℝ) * ((Real.log (k : ℝ)) ^ 2 / Real.log (Real.log (k : ℝ))) by ring]

private lemma eventually_neg_quarter_lll_add_linear_lt (B C : ℝ) :
    ∀ᶠ k : ℕ in atTop,
      -(Real.log (k : ℝ)) ^ 2 / (4 * Real.log (Real.log (k : ℝ))) -
          (1 / 4 : ℝ) * ((Real.log (k : ℝ)) ^ 2 * Real.log (Real.log (Real.log (k : ℝ))) /
            (Real.log (Real.log (k : ℝ))) ^ 2) + B * Real.log (k : ℝ) <
        -(Real.log (k : ℝ)) ^ 2 / (4 * Real.log (Real.log (k : ℝ))) -
          C * (Real.log (k : ℝ)) ^ 2 / (Real.log (Real.log (k : ℝ))) ^ 2 := by
  have hdiff : Tendsto (fun k : ℕ ↦ (1 / 4 : ℝ) * Real.log (Real.log (Real.log (k : ℝ))) -
      |B| * ((Real.log (Real.log (k : ℝ))) ^ 2 / Real.log (k : ℝ))) atTop atTop :=
    (tendsto_lll_nat.const_mul_atTop (by norm_num)).atTop_add
      (tendsto_ll_sq_div_log_nat.const_mul |B|).neg
  filter_upwards [tendsto_log_nat.eventually_gt_atTop 0, tendsto_ll_nat.eventually_gt_atTop 0,
    hdiff.eventually_gt_atTop C] with k hL_pos hLL_pos hgt
  let L := Real.log (k : ℝ); let LL := Real.log L; let LLL := Real.log LL
  have hmul := mul_lt_mul_of_pos_right hgt
    (div_pos (sq_pos_of_pos hL_pos) (sq_pos_of_pos hLL_pos))
  have hid1 : ((1 / 4 : ℝ) * LLL - |B| * (LL ^ 2 / L)) * (L ^ 2 / LL ^ 2) =
      (1 / 4 : ℝ) * (L ^ 2 * LLL / LL ^ 2) - |B| * L := by
    rw [sub_mul, mul_assoc |B|, div_mul_div_comm, mul_comm (LL ^ 2) (L ^ 2),
      mul_div_mul_right _ _ (sq_pos_of_pos hLL_pos).ne', sq L,
      mul_div_cancel_right₀ _ hL_pos.ne']
    ring
  dsimp only [L, LL, LLL] at hid1
  linarith [hid1, mul_le_mul_of_nonneg_right (le_abs_self B) hL_pos.le,
    show C * (Real.log (k : ℝ) ^ 2 / Real.log (Real.log (k : ℝ)) ^ 2) =
      C * Real.log (k : ℝ) ^ 2 / Real.log (Real.log (k : ℝ)) ^ 2 by ring]

/-- Disproof of the `O((log k)^2 / (log log k)^2)` error term on the head product over
`j < jCutPaper k`: for every `C : ℝ`, the head product is eventually strictly smaller than
`exp(-(log k)^2 / (4 log log k) - C (log k)^2 / (log log k)^2)`. -/
theorem erratum_eq_3_09_false :
    ∀ C : ℝ, ∀ᶠ k : ℕ in atTop,
      (∏ j ∈ Finset.range (jCutPaper k), Real.pi / Real.sqrt (4 * Real.pi * XSqrt k j)) <
        Real.exp (-(Real.log (k : ℝ)) ^ 2 / (4 * Real.log (Real.log (k : ℝ))) -
          C * (Real.log (k : ℝ)) ^ 2 / (Real.log (Real.log (k : ℝ))) ^ 2) := by
  intro C
  filter_upwards [eventually_ge_atTop 2, prod_rpow_neg_half_XSqrt_le,
    eventually_neg_quarter_lll_add_linear_lt (3 / 2) C] with k hk2 hprod hlt
  have hterm : ∀ j : ℕ, Real.pi / Real.sqrt (4 * Real.pi * XSqrt k j) =
      (Real.sqrt Real.pi / 2) * (XSqrt k j) ^ (-(1 / 2 : ℝ)) := fun j ↦ by
    have hx := XSqrt_pos hk2 j
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
      Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
    nth_rw 1 [← Real.mul_self_sqrt Real.pi_pos.le]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hx).ne']
  have hle1 : (∏ j ∈ Finset.range (jCutPaper k), Real.pi / Real.sqrt (4 * Real.pi * XSqrt k j)) ≤
      ∏ j ∈ Finset.range (jCutPaper k), (XSqrt k j) ^ (-(1 / 2 : ℝ)) := by
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    refine mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ ↦
      Real.rpow_nonneg (XSqrt_nonneg _ _) _) (pow_le_one₀ (by positivity) ?_)
    exact (div_le_one zero_lt_two).mpr
      ((Real.sqrt_lt' zero_lt_two).mpr (by linarith [Real.pi_lt_four])).le
  exact (hle1.trans hprod).trans_lt (Real.exp_lt_exp.mpr hlt)

/-- Disproof of the `O((log k)^2 / (log log k)^2)` error term on the full Laplace product over
`j < dCutB k` at `ξ₁ = ξ₂ = 0`. -/
theorem erratum_eq_3_11_false :
    ∀ C : ℝ, ∀ᶠ k : ℕ in atTop,
      ‖∏ j ∈ Finset.range (dCutB k), GLaplace (ZTerm k 0 0 j)‖ <
        Real.exp (-(Real.log (k : ℝ)) ^ 2 / (4 * Real.log (Real.log (k : ℝ))) -
          C * (Real.log (k : ℝ)) ^ 2 / (Real.log (Real.log (k : ℝ))) ^ 2) := by
  intro C
  let cG : ℝ := 2 ^ (5 / 4 : ℝ) * Real.sqrt Real.pi
  let B : ℝ := 3 / 2 + Real.log (max 1 cG) + 4
  filter_upwards [eventually_ge_atTop 3, tendsto_log_nat.eventually_gt_atTop 1,
    tendsto_ll_nat.eventually_ge_atTop 1, prod_rpow_neg_half_XSqrt_le,
    eventually_neg_quarter_lll_add_linear_lt B C] with k hk3 hL1 hLL1 hprod hlt
  have hk2 : 2 ≤ k := by omega
  have hJ_le_d : jCutPaper k ≤ dCutB k := by
    rw [jCutPaper_def, dCutB_def, mul_div_assoc]
    exact Nat.floor_mono
      (le_mul_of_one_le_left (div_nonneg (by linarith) (by linarith)) one_le_two)
  have hd_le_2L : (dCutB k : ℝ) ≤ 2 * Real.log (k : ℝ) :=
    (dCutB_le_of_three_le hk3).trans (div_le_self (by linarith) hLL1)
  rw [norm_prod, ← Finset.prod_range_mul_prod_Ico _ hJ_le_d]
  have hprod_nn : 0 ≤ ∏ j ∈ Finset.range (jCutPaper k), (XSqrt k j) ^ (-(1 / 2 : ℝ)) :=
    Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (XSqrt_nonneg _ _) _
  have hhead : ∏ j ∈ Finset.range (jCutPaper k), ‖GLaplace (ZTerm k 0 0 j)‖ ≤
      cG ^ (jCutPaper k) * ∏ j ∈ Finset.range (jCutPaper k), (XSqrt k j) ^ (-(1 / 2 : ℝ)) :=
    (Finset.prod_le_prod₀ (g := fun j ↦ cG * (XSqrt k j) ^ (-(1 / 2 : ℝ)))
      (fun _ _ ↦ norm_nonneg _) fun j _ ↦ by
        rw [ZTerm_zero_ang]; have hx := XSqrt_pos hk2 j
        simpa [cG, Complex.norm_real, Real.norm_of_nonneg hx.le] using norm_GLaplace_le_of_rhp
          (z := (XSqrt k j : ℂ)) (by simp [XSqrt_nonneg]) (Complex.ofReal_ne_zero.mpr hx.ne')
      ).trans_eq (by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range])
  have htail : ∏ j ∈ Finset.Ico (jCutPaper k) (dCutB k), ‖GLaplace (ZTerm k 0 0 j)‖ ≤
      Real.exp (4 * Real.log (k : ℝ)) := by
    have h1 : ∏ j ∈ Finset.Ico (jCutPaper k) (dCutB k), ‖GLaplace (ZTerm k 0 0 j)‖ ≤
        Real.pi ^ (dCutB k) :=
      ((Finset.prod_le_prod₀ (g := fun _ ↦ Real.pi) (fun _ _ ↦ norm_nonneg _) fun j _ ↦ by
        rw [ZTerm_zero_ang]; exact norm_GLaplace_le_pi (by simp [XSqrt_nonneg])).trans_eq
        (by rw [Finset.prod_const, Nat.card_Ico])).trans
        (pow_le_pow_right₀ (by linarith [Real.pi_gt_three]) (Nat.sub_le _ _))
    have hpi_e2 : Real.pi ≤ Real.exp 2 := Real.pi_lt_four.le.trans (by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_one_gt_d9])
    exact h1.trans (((pow_le_pow_left₀ Real.pi_pos.le hpi_e2 (dCutB k)).trans_eq
      (Real.exp_nat_mul 2 (dCutB k)).symm).trans (Real.exp_le_exp.mpr (by nlinarith)))
  have hmul_tot := mul_le_mul (hhead.trans (mul_le_mul_of_nonneg_right
      (c_pow_jCutPaper_le_exp (by positivity) hL1.le hLL1 (c := cG)) hprod_nn))
    htail (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (mul_nonneg (Real.exp_pos _).le hprod_nn)
  refine (hmul_tot.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod
    (Real.exp_pos _).le) (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add, ← Real.exp_add]))).trans_lt (Real.exp_lt_exp.mpr ?_)
  linarith [hlt, show Real.log (max 1 cG) * Real.log (k : ℝ) + (3 / 2 : ℝ) * Real.log (k : ℝ) +
    4 * Real.log (k : ℝ) = B * Real.log (k : ℝ) by dsimp [B]; ring]

private lemma gaussian_disk_integral_le {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 6))
    (Q : ℕ → ℝ → ℝ → ℝ) (hQ_cont : ∀ k : ℕ, Continuous (fun p : ℝ × ℝ ↦ Q k p.1 p.2))
    (hQ_ge : ∀ k : ℕ, 2 ≤ k → ∀ ξ₁ ξ₂ : ℝ, (1 / 4 : ℝ) * (ξ₁ ^ 2 + ξ₂ ^ 2) ≤ Q k ξ₁ ξ₂) :
    (∀ᶠ k : ℕ in atTop, ∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ (rCut k ε) ^ 2},
      Real.exp (-(k : ℝ) / 4 * Q k p.1 p.2) ≤ 16 * Real.pi / (k : ℝ)) ∧
    Tendsto (fun k : ℕ ↦ ∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ (rCut k ε) ^ 2},
      Real.exp (-(k : ℝ) / 4 * Q k p.1 p.2)) atTop (nhds 0) := by
  have hev_le : ∀ᶠ k : ℕ in atTop,
      ∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ (rCut k ε) ^ 2},
        Real.exp (-(k : ℝ) / 4 * Q k p.1 p.2) ≤ 16 * Real.pi / (k : ℝ) := by
    filter_upwards [eventually_ge_atTop 2,
      (tendsto_order.mp (tendsto_rCut_zero (by linarith [hε.2] : ε < 1 / 2))).2
        Real.pi Real.pi_pos] with k hk2 hr_lt
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    let D : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ (rCut k ε) ^ 2}
    let B_ioc : Set (ℝ × ℝ) := Set.Ioc (-Real.pi) Real.pi ×ˢ Set.Ioc (-Real.pi) Real.pi
    have hD_sub : D ⊆ B_ioc := fun p hp ↦ by
      obtain ⟨h1, h2⟩ := inner_coords_abs_le_rCut hp
      exact ⟨⟨(abs_lt.mp (h1.trans_lt hr_lt)).1, (abs_lt.mp (h1.trans_lt hr_lt)).2.le⟩,
        ⟨(abs_lt.mp (h2.trans_lt hr_lt)).1, (abs_lt.mp (h2.trans_lt hr_lt)).2.le⟩⟩
    have hB_sub : B_ioc ⊆ Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi :=
      Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
    let f₁ : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-(k : ℝ) / 4 * Q k p.1 p.2)
    let f₂ : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-((k : ℝ) / 16) * (p.1 ^ 2 + p.2 ^ 2))
    have hK := isCompact_Icc.prod isCompact_Icc (s := Set.Icc (-Real.pi) Real.pi)
      (t := Set.Icc (-Real.pi) Real.pi)
    have hf₁_int : IntegrableOn f₁ D volume := ((Real.continuous_exp.comp
      (continuous_const.mul (hQ_cont k))).continuousOn.integrableOn_compact hK).mono_set
      (hD_sub.trans hB_sub)
    have hf₂_int : IntegrableOn f₂ B_ioc volume := ((by dsimp [f₂]; fun_prop :
      Continuous f₂).continuousOn.integrableOn_compact hK).mono_set hB_sub
    have hD_meas : MeasurableSet D := (isClosed_le
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2)
      continuous_const).measurableSet
    have hpt := setIntegral_mono_on hf₁_int (hf₂_int.mono_set hD_sub) hD_meas fun p _ ↦
      Real.exp_le_exp.mpr (by have := hQ_ge k hk2 p.1 p.2; nlinarith [hk_pos])
    have hset := setIntegral_mono_set hf₂_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      (Eventually.of_forall hD_sub)
    have hprod_eq : ∫ p in B_ioc, f₂ p = ∫ ξ₁ in (-Real.pi)..Real.pi,
        ∫ ξ₂ in (-Real.pi)..Real.pi, Real.exp (-((k : ℝ) / 16) * (ξ₁ ^ 2 + ξ₂ ^ 2)) := by
      rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod f₂
        (by simpa only [← Measure.volume_eq_prod] using hf₂_int)]
      dsimp only [f₂]
      simp_rw [intervalIntegral.integral_of_le (a := -Real.pi) (b := Real.pi)
        (by linarith [Real.pi_pos])]
    exact (hpt.trans hset).trans ((hprod_eq ▸
      integral_exp_neg_mul_sq_box (c := (k : ℝ) / 16) (by positivity)).trans_eq (by ring))
  refine ⟨hev_le, squeeze_zero' (Eventually.of_forall fun _ ↦
    MeasureTheory.integral_nonneg fun _ ↦ (Real.exp_pos _).le) hev_le ?_⟩
  simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (16 * Real.pi)

/-- Refutation of the omission of the `1/k` Gaussian integral factor: for `ε ∈ (0, 1 / 6)`, the
inner-disk Gaussian integral with either `quadFormB` or `quadFormWrong` is bounded by `16π / k`
eventually and converges to `0`. -/
theorem erratum_line626_gaussian_integral_tendsto_zero {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 6)) :
    (∀ᶠ k : ℕ in atTop, ∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ (rCut k ε) ^ 2},
      Real.exp (-(k : ℝ) / 4 * quadFormB k p.1 p.2) ≤ 16 * Real.pi / (k : ℝ)) ∧
    (∀ᶠ k : ℕ in atTop, ∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ (rCut k ε) ^ 2},
      Real.exp (-(k : ℝ) / 4 * quadFormWrong k p.1 p.2) ≤ 16 * Real.pi / (k : ℝ)) ∧
    Tendsto (fun k : ℕ ↦ ∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ (rCut k ε) ^ 2},
      Real.exp (-(k : ℝ) / 4 * quadFormB k p.1 p.2)) atTop (nhds 0) ∧
    Tendsto (fun k : ℕ ↦ ∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ (rCut k ε) ^ 2},
      Real.exp (-(k : ℝ) / 4 * quadFormWrong k p.1 p.2)) atTop (nhds 0) := by
  have hB := gaussian_disk_integral_le hε quadFormB
    (fun k ↦ by simp_rw [quadFormB_def]; fun_prop) fun k hk2 ↦ quadFormB_ge hk2
  have hW := gaussian_disk_integral_le hε quadFormWrong
    (fun k ↦ by simp_rw [quadFormWrong_def]; fun_prop) fun k hk2 ξ₁ ξ₂ ↦ by
      rw [quadFormWrong_eq_quadFormB_neg]; simpa [neg_sq] using quadFormB_ge hk2 ξ₁ (-ξ₂)
  exact ⟨hB.1, hW.1, hB.2, hW.2⟩

private lemma twinCount_le_of_bessel_box {k : ℕ} (hk2 : 2 ≤ k) {α M d' : ℝ}
    (hM_nn : 0 ≤ M) (hd'_pos : 0 < d')
    (hlem1 : ∀ z : ℂ, ‖H z‖ ≤ ‖Complex.exp (2 * z ^ ((1 / 2 : ℝ) : ℂ))‖ /
      max 1 (α * ‖z‖ ^ (1 / 4 : ℝ)))
    (hquad : ∀ ξ₁ ∈ Set.Icc (-Real.pi) Real.pi, ∀ ξ₂ ∈ Set.Icc (-Real.pi) Real.pi,
      2 * Real.sqrt (XTerm k 0) * (phaseHalfCos ξ₁ - 1) +
        2 * Real.sqrt (XTerm k 1) * (phaseHalfCos (ξ₁ + ξ₂) - 1) ≤
        -d' * (k : ℝ) * (ξ₁ ^ 2 + ξ₂ ^ 2))
    (hbessel : ∏ j ∈ Finset.range k,
      (Real.exp (2 * Real.sqrt (XTerm k j)) / max 1 (α * (XTerm k j) ^ (1 / 4 : ℝ))) ≤ M) :
    (twinCount k : ℝ) ≤
      ((k ! : ℝ) ^ 4 * Real.exp (2 * (k : ℝ)) / (k : ℝ) ^ (2 * k + 3)) *
        (M / (4 * Real.pi * d')) := by
  have hk1 : 1 ≤ k := (by omega); have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let F : ℝ → ℝ → ℝ := fun ξ₁ ξ₂ ↦
    ∏ j ∈ Finset.range k, ‖H (z1Ang k ξ₁ * z2Ang k ξ₂ ^ j / ((j ! : ℂ) ^ 2))‖
  let G : ℝ → ℝ → ℝ := fun ξ₁ ξ₂ ↦ M * Real.exp (-(d' * (k : ℝ)) * (ξ₁ ^ 2 + ξ₂ ^ 2))
  have hpoint : ∀ ξ₁ ∈ Set.Icc (-Real.pi) Real.pi, ∀ ξ₂ ∈ Set.Icc (-Real.pi) Real.pi,
      F ξ₁ ξ₂ ≤ G ξ₁ ξ₂ := fun ξ₁ hξ₁ ξ₂ hξ₂ ↦ by
    have hfac : ∀ j : ℕ, ‖H (z1Ang k ξ₁ * z2Ang k ξ₂ ^ j / ((j ! : ℂ) ^ 2))‖ ≤
        (Real.exp (2 * Real.sqrt (XTerm k j)) / max 1 (α * (XTerm k j) ^ (1 / 4 : ℝ))) *
          Real.exp (2 * Real.sqrt (XTerm k j) * (phaseHalfCos (ξ₁ + (j : ℝ) * ξ₂) - 1)) :=
      fun j ↦ by
        let z : ℂ := z1Ang k ξ₁ * z2Ang k ξ₂ ^ j / ((j ! : ℂ) ^ 2)
        have hz_exp : ‖Complex.exp (2 * z ^ ((1 / 2 : ℝ) : ℂ))‖ =
            Real.exp (2 * Real.sqrt (XTerm k j)) * Real.exp (2 * Real.sqrt (XTerm k j) *
              (phaseHalfCos (ξ₁ + (j : ℝ) * ξ₂) - 1)) := by
          rw [Complex.norm_exp, ← Real.exp_add]; congr 1
          have hre : (2 * z ^ ((1 / 2 : ℝ) : ℂ)).re = 2 * (z ^ ((1 / 2 : ℝ) : ℂ)).re := by simp
          dsimp only [z] at hre ⊢; rw [hre, cpow_half_z1Ang_mul_z2Ang_pow_re, XSqrt_def]; ring
        refine (hlem1 z).trans ?_
        rw [show ‖z‖ = XTerm k j from norm_zAng_term k j ξ₁ ξ₂, hz_exp, div_mul_eq_mul_div]
    have hprod_split := (Finset.prod_le_prod₀ (s := Finset.range k) (fun _ _ ↦ norm_nonneg _)
      (fun j _ ↦ hfac j)).trans_eq Finset.prod_mul_distrib
    have hphase_exp : ∏ j ∈ Finset.range k, Real.exp (2 * Real.sqrt (XTerm k j) *
          (phaseHalfCos (ξ₁ + (j : ℝ) * ξ₂) - 1)) ≤
        Real.exp (-(d' * (k : ℝ)) * (ξ₁ ^ 2 + ξ₂ ^ 2)) := by
      rw [← Real.exp_sum, Real.exp_le_exp, ← Finset.sum_range_add_sum_Ico _ hk2,
        Finset.sum_range_succ, Finset.sum_range_one]
      have htail : ∑ j ∈ Finset.Ico 2 k, 2 * Real.sqrt (XTerm k j) *
          (phaseHalfCos (ξ₁ + (j : ℝ) * ξ₂) - 1) ≤ 0 := Finset.sum_nonpos fun j _ ↦
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
          (sub_nonpos.mpr (phaseHalfCos_le_one _))
      have h01 := hquad ξ₁ hξ₁ ξ₂ hξ₂
      simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at h01 ⊢; linarith
    exact hprod_split.trans (mul_le_mul hbessel hphase_exp
      (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) hM_nn)
  have hF_cont : Continuous (Function.uncurry F) := by
    have hH := continuous_H; dsimp only [Function.uncurry, F]; simp_rw [z1Ang_def, z2Ang_def]
    fun_prop
  have hG_cont : Continuous (Function.uncurry G) := by dsimp only [Function.uncurry, G]; fun_prop
  have hmono_int : ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi, F ξ₁ ξ₂ ≤
      M * (Real.pi / (d' * (k : ℝ))) := by
    have h1 := intervalIntegral.integral_mono_on hpi_le
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) hF_cont (-Real.pi) Real.pi).intervalIntegrable (μ := volume) _ _)
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) hG_cont (-Real.pi) Real.pi).intervalIntegrable (μ := volume) _ _)
      fun ξ₁ hξ₁ ↦ intervalIntegral.integral_mono_on hpi_le
        ((hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
        ((hG_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
        (hpoint ξ₁ hξ₁)
    have h2 : ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi, G ξ₁ ξ₂ =
        M * ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi,
          Real.exp (-(d' * (k : ℝ)) * (ξ₁ ^ 2 + ξ₂ ^ 2)) := by
      dsimp only [G]; simp_rw [intervalIntegral.integral_const_mul]
    exact (h1.trans_eq h2).trans
      (mul_le_mul_of_nonneg_left (integral_exp_neg_mul_sq_box (by positivity)) hM_nn)
  have hpre_le : ((k ! * (k - 1)! : ℝ) ^ 2) / ((2 * Real.pi) ^ 2 * x1Opt k ^ k *
      x2Opt k ^ (k - 1)) ≤
      ((k ! : ℝ) ^ 4 * Real.exp (2 * (k : ℝ))) / (4 * Real.pi ^ 2 * (k : ℝ) ^ (2 * k + 2)) := by
    have hkm1_fac : ((k - 1)! : ℝ) = (k ! : ℝ) / (k : ℝ) := eq_div_of_mul_eq hk_pos.ne'
      (by exact_mod_cast (mul_comm _ k).trans (Nat.mul_factorial_pred (by omega : k ≠ 0)))
    have hmul_le : (2 * Real.pi) ^ 2 * ((k : ℝ) ^ (2 * k) * Real.exp (-2 * (k : ℝ))) ≤
        (2 * Real.pi) ^ 2 * x1Opt k ^ k * x2Opt k ^ (k - 1) := by
      rw [mul_assoc ((2 * Real.pi) ^ 2)]
      exact mul_le_mul_of_nonneg_left (le_x1Opt_pow_mul_x2Opt_pow hk2) (sq_nonneg _)
    refine (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hmul_le).trans_eq ?_
    rw [hkm1_fac, pow_add, show Real.exp (-2 * (k : ℝ)) = (Real.exp (2 * (k : ℝ)))⁻¹ by
      rw [← Real.exp_neg]; congr 1; ring]
    field_simp [hk_pos.ne', Real.pi_ne_zero, (Real.exp_pos (2 * (k : ℝ))).ne']; ring
  have hint_nn : 0 ≤ ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi, F ξ₁ ξ₂ :=
    intervalIntegral.integral_nonneg hpi_le fun _ _ ↦
      intervalIntegral.integral_nonneg hpi_le fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  have htw := twinCount_le_integral_norm hk1 (x1Opt_pos hk1) (x2Opt_pos hk2)
  simp_rw [← z1Ang_def, ← z2Ang_def] at htw
  refine (htw.trans (mul_le_mul hpre_le hmono_int hint_nn (by positivity))).trans_eq ?_
  rw [show (k : ℝ) ^ (2 * k + 3) = (k : ℝ) ^ (2 * k + 2) * (k : ℝ) from pow_succ _ _]
  field_simp [Real.pi_ne_zero, hd'_pos.ne', hk_pos.ne']

/-- Disproof of the `O((log k)^2 / (log log k)^2)` asymptotic claim for `twinCount k`: for every
`C : ℝ`, `twinCount k` is eventually strictly smaller than
`((k!)^4 * e^(4k) / k^(2k)) * exp(-(log k)^2 / (4 log log k) - C (log k)^2 / (log log k)^2)`. -/
theorem erratum_line636_twinCount_false :
    ∀ C : ℝ, ∀ᶠ k : ℕ in atTop,
      (twinCount k : ℝ) <
        ((k ! : ℝ) ^ 4 * Real.exp (4 * (k : ℝ)) / (k : ℝ) ^ (2 * k)) *
          Real.exp (-(Real.log (k : ℝ)) ^ 2 / (4 * Real.log (Real.log (k : ℝ))) -
            C * (Real.log (k : ℝ)) ^ 2 / (Real.log (Real.log (k : ℝ))) ^ 2) := by
  intro C
  obtain ⟨α, hα, hlem1⟩ := lemma_one
  obtain ⟨d', hd'_pos, hquad⟩ := exists_quad_bound_phaseHalfCos
  let B : ℝ := 3 / 2 + |Real.log (1 / (4 * Real.pi * d'))| + Real.log (max 1 α⁻¹)
  filter_upwards [eventually_ge_atTop 2, tendsto_log_nat.eventually_gt_atTop 1,
    tendsto_ll_nat.eventually_ge_atTop 1, eventually_log_le_half_nat,
    prod_rpow_neg_half_XSqrt_le, eventually_neg_quarter_lll_add_linear_lt B C]
    with k hk2 hL1 hLL1 hL_le hprod hlt
  have hk1 : 1 ≤ k := (by omega); have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  let J : ℕ := jCutPaper k
  have hJ_le_k : J ≤ k := by exact_mod_cast ((jCutPaper_le (by linarith) (by linarith)).trans
    (div_le_self (by linarith) hLL1)).trans (by linarith : Real.log (k : ℝ) ≤ (k : ℝ))
  let M : ℝ := Real.exp (2 * (k : ℝ)) * α⁻¹ ^ J *
    ∏ j ∈ Finset.range J, (XSqrt k j) ^ (-(1 / 2 : ℝ))
  have hprod_nn : 0 ≤ ∏ j ∈ Finset.range J, (XSqrt k j) ^ (-(1 / 2 : ℝ)) :=
    Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (XSqrt_nonneg _ _) _
  have hM_nn : 0 ≤ M :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (inv_nonneg.mpr hα.le) J)) hprod_nn
  have hbessel : ∏ j ∈ Finset.range k,
      (Real.exp (2 * Real.sqrt (XTerm k j)) / max 1 (α * (XTerm k j) ^ (1 / 4 : ℝ))) ≤ M := by
    rw [Finset.prod_div_distrib]
    have hnum_le : ∏ j ∈ Finset.range k, Real.exp (2 * Real.sqrt (XTerm k j)) ≤
        Real.exp (2 * (k : ℝ)) := by
      rw [← Real.exp_sum, ← Finset.mul_sum]; refine Real.exp_le_exp.mpr ?_
      have hs := hasSum_sqrt_XTerm hk1
      linarith [(hs.summable.sum_le_tsum (Finset.range k)
        fun _ _ ↦ Real.sqrt_nonneg _).trans_eq hs.tsum_eq]
    have hden_ge : α ^ J * ∏ j ∈ Finset.range J, (XSqrt k j) ^ (1 / 2 : ℝ) ≤
        ∏ j ∈ Finset.range k, max 1 (α * (XTerm k j) ^ (1 / 4 : ℝ)) := by
      rw [← Finset.prod_range_mul_prod_Ico _ hJ_le_k]
      have htail_ge : 1 ≤ ∏ j ∈ Finset.Ico J k, max 1 (α * (XTerm k j) ^ (1 / 4 : ℝ)) :=
        (Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun _ _ ↦ le_max_left _ _).trans_eq'
          (by simp)
      have heq : α ^ J * ∏ j ∈ Finset.range J, (XSqrt k j) ^ (1 / 2 : ℝ) =
          ∏ j ∈ Finset.range J, (α * (XTerm k j) ^ (1 / 4 : ℝ)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]; congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [← XSqrt_sq, ← Real.rpow_natCast (XSqrt k j) 2, ← Real.rpow_mul (XSqrt_nonneg k j)]
        congr 1; norm_num
      have hhead_ge : α ^ J * ∏ j ∈ Finset.range J, (XSqrt k j) ^ (1 / 2 : ℝ) ≤
          ∏ j ∈ Finset.range J, max 1 (α * (XTerm k j) ^ (1 / 4 : ℝ)) :=
        heq.trans_le (Finset.prod_le_prod₀ (fun j _ ↦ mul_nonneg hα.le
          (Real.rpow_nonneg (XTerm_nonneg k j) _)) fun _ _ ↦ le_max_right _ _)
      exact hhead_ge.trans (le_mul_of_one_le_right
        (Finset.prod_nonneg fun _ _ ↦ zero_le_one.trans (le_max_left _ _)) htail_ge)
    have hden_pos : 0 < α ^ J * ∏ j ∈ Finset.range J, (XSqrt k j) ^ (1 / 2 : ℝ) :=
      mul_pos (pow_pos hα J) (Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (XSqrt_pos hk2 j) _)
    refine (div_le_div₀ (by positivity) hnum_le hden_pos hden_ge).trans_eq ?_
    have hinv_prod : (∏ j ∈ Finset.range J, (XSqrt k j) ^ (1 / 2 : ℝ))⁻¹ =
        ∏ j ∈ Finset.range J, (XSqrt k j) ^ (-(1 / 2 : ℝ)) := by
      rw [← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ (Real.rpow_neg (XSqrt_nonneg k j) (1 / 2)).symm
    dsimp [M]; rw [div_eq_mul_inv, mul_inv, ← inv_pow, hinv_prod]; ring
  have htw_le : (twinCount k : ℝ) ≤ ((k ! : ℝ) ^ 4 * Real.exp (4 * (k : ℝ)) / (k : ℝ) ^ (2 * k)) *
      ((1 / (4 * Real.pi * d')) * α⁻¹ ^ J *
        ∏ j ∈ Finset.range J, (XSqrt k j) ^ (-(1 / 2 : ℝ))) := by
    have hk_pow_le : (k : ℝ) ^ (2 * k) ≤ (k : ℝ) ^ (2 * k + 3) :=
      pow_le_pow_right₀ (by exact_mod_cast hk1) (by omega)
    have hbox : (twinCount k : ℝ) ≤
        ((k ! : ℝ) ^ 4 * Real.exp (4 * (k : ℝ)) / (k : ℝ) ^ (2 * k + 3)) *
          ((1 / (4 * Real.pi * d')) * α⁻¹ ^ J *
            ∏ j ∈ Finset.range J, (XSqrt k j) ^ (-(1 / 2 : ℝ))) :=
      (twinCount_le_of_bessel_box hk2 hM_nn hd'_pos hlem1 (hquad k hk2) hbessel).trans_eq (by
        dsimp only [M]; rw [show Real.exp (4 * (k : ℝ)) = Real.exp (2 * (k : ℝ)) *
          Real.exp (2 * (k : ℝ)) by rw [← Real.exp_add]; congr 1; ring]; ring)
    exact hbox.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hk_pow_le)
      (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (inv_nonneg.mpr hα.le) J)) hprod_nn))
  have hc1 : 1 / (4 * Real.pi * d') ≤
      Real.exp (|Real.log (1 / (4 * Real.pi * d'))| * Real.log (k : ℝ)) :=
    (Real.exp_log (by positivity)).symm.le.trans (Real.exp_le_exp.mpr ((le_abs_self _).trans
      (le_mul_of_one_le_right (abs_nonneg _) hL1.le)))
  have hconst_exp : (1 / (4 * Real.pi * d')) * α⁻¹ ^ J ≤ Real.exp
      ((|Real.log (1 / (4 * Real.pi * d'))| + Real.log (max 1 α⁻¹)) * Real.log (k : ℝ)) :=
    (mul_le_mul hc1 (c_pow_jCutPaper_le_exp (inv_nonneg.mpr hα.le) hL1.le hLL1)
      (pow_nonneg (inv_nonneg.mpr hα.le) J) (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; congr 1; ring)
  have herr_lt :
      (1 / (4 * Real.pi * d')) * α⁻¹ ^ J * ∏ j ∈ Finset.range J, (XSqrt k j) ^ (-(1 / 2 : ℝ)) <
        Real.exp (-(Real.log (k : ℝ)) ^ 2 / (4 * Real.log (Real.log (k : ℝ))) -
          C * (Real.log (k : ℝ)) ^ 2 / (Real.log (Real.log (k : ℝ))) ^ 2) := by
    refine ((mul_le_mul hconst_exp hprod hprod_nn (Real.exp_pos _).le).trans_eq
      (Real.exp_add _ _).symm).trans_lt (Real.exp_lt_exp.mpr ?_)
    linarith [hlt, show (|Real.log (1 / (4 * Real.pi * d'))| + Real.log (max 1 α⁻¹)) *
      Real.log (k : ℝ) + (3 / 2 : ℝ) * Real.log (k : ℝ) = B * Real.log (k : ℝ) by
      dsimp only [B]; ring]
  exact htw_le.trans_lt (mul_lt_mul_of_pos_left herr_lt (by positivity))

/-- Disproof of the `O((log k)^2 / (log log k)^2)` asymptotic claim for
`twinCountDegLT (dCutB k) k`. -/
theorem erratum_line636_twinCountDegLT_false :
    ∀ C : ℝ, ∀ᶠ k : ℕ in atTop,
      (twinCountDegLT (dCutB k) k : ℝ) <
        ((k ! : ℝ) ^ 4 * Real.exp (4 * (k : ℝ)) / (k : ℝ) ^ (2 * k)) *
          Real.exp (-(Real.log (k : ℝ)) ^ 2 / (4 * Real.log (Real.log (k : ℝ))) -
            C * (Real.log (k : ℝ)) ^ 2 / (Real.log (Real.log (k : ℝ))) ^ 2) := fun C ↦
  (erratum_line636_twinCount_false C).mono fun k hk ↦
    (Nat.cast_le.mpr (twinCountDegLT_le_twinCount (dCutB k) k)).trans_lt hk

end Papers.arxiv_2312_01190
