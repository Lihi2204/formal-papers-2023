module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Chandrasekran, D. J. Prabhakaran,
   "Univalent Functions involving Generalized Hypergeometric Series", arXiv:2308.04165 (v1),
   https://arxiv.org/abs/2308.04165. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04165.EulerCoffeyIntegrals

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Conditional Coffey–Johnston Summation on `-1 < Re(c - 2a - b)` for `arxiv-2308.04165`

Extension of the Coffey–Johnston `₅F₄(1)` summation formula (`chp5inteq6`) from the unconditional
`tsum` region `0 < (c - 2 * a - b).re` to the full partial-sum convergence half-plane
`-1 < (c - 2 * a - b).re`, using the analytic-continuation term `coffeyJohnstonTermCut` and
Taylor's integral remainder formula for `(1 + t^2)^(-a)`.

## Main declarations

* `coffeyJohnstonTermCut_eq_integral`, `coffeyJohnstonTermCut_eq_coffeyJohnstonTerm`.
* `tendsto_ordinaryHypergeometric_neg_one_coffeyJohnston`.
* `tendsto_sum_coffeyJohnstonTermCut`, `seriesFiveFour_one_eq_coffeyJohnston_lim`.
* `coffeyJohnstonTermCut_im_eq_zero`, `tendsto_sum_coffeyJohnstonTermCut_real`,
  `seriesFiveFour_one_eq_coffeyJohnston_lim_real`, `coffeyJohnston_lim_re_pos`.

## Source correspondence

* `main.tex` (`arXiv:2308.04165v1`, `2023-08-08`), Section 3.1 (`L844-L852`, Theorem 19
  `chp5inteq6`): covers the conditionally convergent strip `-1 < (c - 2 * a - b).re ≤ 0` via
  ordered partial sums of `coffeyJohnstonTermCut`.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_04165

open Complex Filter Finset MeasureTheory Metric Set Topology
open scoped Asymptotics ENNReal NNReal Nat

private lemma ne_neg_natCast_of_re_pos' {w : ℂ} (hw : 0 < w.re) (k : ℕ) : w ≠ -(k : ℂ) := by
  intro h
  have hre : w.re = -(k : ℝ) := by simpa using congrArg Complex.re h
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma add_natCast_ne_zero_of_re_pos' {w : ℂ} (hw : 0 < w.re) (k : ℕ) :
    w + (k : ℂ) ≠ 0 := by
  intro h
  have hre : w.re + (k : ℝ) = 0 := by simpa using congrArg Complex.re h
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma gamma_ne_zero_of_re_pos' {w : ℂ} (hw : 0 < w.re) : Gamma w ≠ 0 :=
  Gamma_ne_zero (ne_neg_natCast_of_re_pos' hw)

private lemma neg_one_pow_mul_ringChoose_neg' (a : ℂ) (n : ℕ) :
    (-1 : ℂ) ^ n * Ring.choose (-a) n = (ascPochhammer ℂ n).eval a / (n ! : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev : (-1 : ℂ) ^ n * Ring.choose (-a) n * (n ! : ℂ) = (ascPochhammer ℂ n).eval a :=
      (eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero)).mp ih
    have hchoose : ((n + 1 : ℕ) : ℂ) * Ring.choose (-a) (n + 1) =
        Ring.choose (-a) n * (-a - n) := by
      simpa only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
        nsmul_eq_mul] using Ring.choose_smul_choose (-a) (Nat.le_add_right n 1)
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), pow_succ,
      ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    linear_combination (-1 : ℂ) ^ n * (n ! : ℂ) * (-hchoose) + (a + (n : ℂ)) * hprev

private lemma norm_one_add_cpow_le' (a : ℂ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ‖(1 + (u : ℂ)) ^ (-a)‖ ≤ max 1 ((2 : ℝ) ^ (-a.re)) := by
  have hpos : (0 : ℝ) < 1 + u := by linarith
  rw [show (1 + (u : ℂ)) = ((1 + u : ℝ) : ℂ) by push_cast; rfl,
    norm_cpow_eq_rpow_re_of_pos hpos, neg_re]
  rcases le_total 0 (-a.re) with ha | ha
  · exact (Real.rpow_le_rpow hpos.le (by linarith) ha).trans (le_max_right _ _)
  · exact (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) ha).trans (le_max_left _ _)

private lemma integrableOn_real_beta' {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntegrableOn (fun t : ℝ ↦ t ^ (u - 1) * (1 - t) ^ (v - 1)) (Set.Ioo (0 : ℝ) 1) volume :=
  (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff).mpr ⟨hu, hv⟩

private lemma continuousOn_one_add_ofReal_cpow' (s : ℂ) :
    ContinuousOn (fun t : ℝ ↦ (1 + (t : ℂ)) ^ s) (Set.uIcc 0 1) := by
  refine continuousOn_of_forall_continuousAt fun t ht ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  refine ContinuousAt.cpow (by fun_prop) (by fun_prop) ?_
  rw [← ofReal_one, ← ofReal_add]
  exact ofReal_mem_slitPlane.mpr (by linarith [ht.1])

private lemma integrableOn_beta_mul_continuousOn' {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re)
    {g : ℝ → ℂ} (hg : ContinuousOn g (Set.uIcc 0 1)) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (u - 1) * ((1 - t : ℝ) : ℂ) ^ (v - 1) * g t)
      (Set.Ioo (0 : ℝ) 1) volume := by
  have hint := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    ((betaIntegral_convergent hu hv).mul_continuousOn hg)
  exact hint.congr_fun (fun t _ ↦ by push_cast; rfl) measurableSet_Ioo

private lemma integral_beta_real_Ioo' {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (u - 1) * (1 - t) ^ (v - 1) =
      Real.Gamma u * Real.Gamma v / Real.Gamma (u + v) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow hu hv, ProbabilityTheory.beta]

private lemma isBigO_norm_ringChoose_neg' (a : ℂ) (ha : ∀ m : ℕ, a ≠ -(m : ℂ)) :
    (fun n : ℕ ↦ ‖Ring.choose (-a) n‖) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (a.re - 1) := by
  have h1 : ∀ m : ℕ, (1 : ℂ) ≠ -(m : ℂ) := ne_neg_natCast_of_re_pos' (by simp)
  have h1' : ∀ m : ℕ, (1 : ℂ) + (m : ℂ) ≠ 0 := add_natCast_ne_zero_of_re_pos' (by simp)
  have hequiv : (fun n : ℕ ↦ (ascPochhammer ℂ n).eval a / (n ! : ℂ)) ~[atTop]
      fun n : ℕ ↦ (Gamma a)⁻¹ * (n : ℂ) ^ (a - 1) := by
    have heq := Complex.isEquivalent_ascPochhammer_mul_div (k := 1) (by norm_num) ha h1 h1'
    refine (heq.congr_left ?_).congr_right ?_
    · refine Eventually.of_forall fun n ↦ ?_
      have hn1 : (ascPochhammer ℂ (1 * n)).eval (1 : ℂ) ≠ 0 := by
        rw [one_mul, ascPochhammer_eval_one]
        exact Nat.cast_ne_zero.mpr n.factorial_ne_zero
      exact mul_div_mul_right _ _ hn1
    · refine Eventually.of_forall fun n ↦ ?_
      rw [Gamma_one, mul_one, one_div, sub_self, cpow_zero, mul_one,
        show a + 1 - 1 - 1 = a - 1 by ring]
  have hnorm : (fun n : ℕ ↦ ‖Ring.choose (-a) n‖) =
      fun n : ℕ ↦ ‖(ascPochhammer ℂ n).eval a / (n ! : ℂ)‖ := by
    ext n
    rw [← neg_one_pow_mul_ringChoose_neg' a n, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul]
  rw [hnorm]
  refine hequiv.isBigO.norm_left.trans (Asymptotics.IsBigO.of_bound ‖(Gamma a)⁻¹‖ ?_)
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [norm_mul, ← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hn_pos, sub_re, one_re,
    Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)]

private lemma isBigO_gamma_two_mul_div' (u v : ℝ) :
    (fun n : ℕ ↦ Real.Gamma (u + 2 * (n : ℝ)) / Real.Gamma (u + v + 2 * (n : ℝ))) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-v) := by
  have h2n : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by omega⟩
  have heq := ((Real.isEquivalent_Gamma_natCast_add_one_add (u - 1)).comp_tendsto h2n).div
    ((Real.isEquivalent_Gamma_natCast_add_one_add (u + v - 1)).comp_tendsto h2n)
  have heq' : (fun n : ℕ ↦ Real.Gamma (u + 2 * (n : ℝ)) / Real.Gamma (u + v + 2 * (n : ℝ)))
      ~[atTop] fun n : ℕ ↦ (2 : ℝ) ^ (-v) * (n : ℝ) ^ (-v) := by
    refine (heq.congr_left ?_).congr_right ?_
    · refine Eventually.of_forall fun n ↦ ?_
      simp only [Pi.div_apply, Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat]
      congr 2 <;> ring
    · filter_upwards [eventually_ne_atTop 0] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hfac : (((2 * n)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * n).factorial_ne_zero
      simp only [Pi.div_apply, Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat]
      rw [Real.mul_rpow (by norm_num) hn_pos.le, Real.mul_rpow (by norm_num) hn_pos.le]
      have hpow2 : (2 : ℝ) ^ (u - 1) / (2 : ℝ) ^ (u + v - 1) = (2 : ℝ) ^ (-v) := by
        rw [← Real.rpow_sub (by norm_num)]; congr 1; ring
      have hpown : (n : ℝ) ^ (u - 1) / (n : ℝ) ^ (u + v - 1) = (n : ℝ) ^ (-v) := by
        rw [← Real.rpow_sub hn_pos]; congr 1; ring
      calc (2 : ℝ) ^ (u - 1) * (n : ℝ) ^ (u - 1) * (((2 * n)! : ℕ) : ℝ) /
            ((2 : ℝ) ^ (u + v - 1) * (n : ℝ) ^ (u + v - 1) * (((2 * n)! : ℕ) : ℝ))
          = ((2 : ℝ) ^ (u - 1) / (2 : ℝ) ^ (u + v - 1)) *
              ((n : ℝ) ^ (u - 1) / (n : ℝ) ^ (u + v - 1)) := by field_simp [hfac]
        _ = (2 : ℝ) ^ (-v) * (n : ℝ) ^ (-v) := by rw [hpow2, hpown]
  refine heq'.isBigO.trans (Asymptotics.IsBigO.of_bound ((2 : ℝ) ^ (-v)) ?_)
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg hn_pos.le _)),
    Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)]

private lemma coffeyJohnstonTerm_eq_integral' {a b c : ℂ} (hb : 0 < b.re)
    (hcab : 0 < (c - a - b).re) (hc2ab : 0 < (c - 2 * a - b).re) (n : ℕ) :
    coffeyJohnstonTerm a b c n =
      (Ring.choose (-a) n / Gamma (c - a - b)) *
        ∫ t in Set.Ioo (0 : ℝ) 1,
          (t : ℂ) ^ (b + 2 * (n : ℂ) - 1) * ((1 - t : ℝ) : ℂ) ^ (c - a - b - 1) *
            (1 + (t : ℂ)) ^ (-a) := by
  have hbn : 0 < (b + 2 * (n : ℂ)).re := by
    simp only [add_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im, mul_zero, sub_zero]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hc2n : 0 < ((c - a + 2 * (n : ℂ)) - (b + 2 * (n : ℂ))).re := by
    rw [show (c - a + 2 * (n : ℂ)) - (b + 2 * (n : ℂ)) = c - a - b by ring]; exact hcab
  have hc2an : 0 < ((c - a + 2 * (n : ℂ)) - a - (b + 2 * (n : ℂ))).re := by
    rw [show (c - a + 2 * (n : ℂ)) - a - (b + 2 * (n : ℂ)) = c - 2 * a - b by ring]; exact hc2ab
  have hca2n : 0 < (c - a + 2 * (n : ℂ)).re := by linarith [sub_re (c - a + 2 * n) (b + 2 * n)]
  rw [coffeyJohnstonTerm_eq,
    ordinaryHypergeometric_neg_one_eq_gamma_mul_betaIntegral hbn hc2n hc2an,
    show (c - a + 2 * (n : ℂ)) - (b + 2 * (n : ℂ)) = c - a - b by ring]
  have hGbn := gamma_ne_zero_of_re_pos' hbn
  have hGca2n := gamma_ne_zero_of_re_pos' hca2n
  have hGcab := gamma_ne_zero_of_re_pos' hcab
  field_simp [hGbn, hGca2n, hGcab]

/-- Integral representation of `coffeyJohnstonTermCut a b c n` valid for all `0 < b.re` and
`0 < (c - a - b).re` (including `-1 < (c - 2 * a - b).re ≤ 0`). -/
theorem coffeyJohnstonTermCut_eq_integral {a b c : ℂ} (hb : 0 < b.re)
    (hcab : 0 < (c - a - b).re) (n : ℕ) :
    coffeyJohnstonTermCut a b c n =
      (Ring.choose (-a) n / Gamma (c - a - b)) *
        ∫ t in Set.Ioo (0 : ℝ) 1,
          (t : ℂ) ^ (b + 2 * (n : ℂ) - 1) * ((1 - t : ℝ) : ℂ) ^ (c - a - b - 1) *
            (1 + (t : ℂ)) ^ (-a) := by
  have hbn : 0 < (b + 2 * (n : ℂ)).re := by
    simp only [add_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im, mul_zero, sub_zero]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hcn : 0 < (c - a + 2 * (n : ℂ)).re := by
    have heq : (c - a + 2 * (n : ℂ)).re = (c - a - b).re + (b + 2 * (n : ℂ)).re := by
      simp only [sub_re, add_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im, mul_zero,
        sub_zero]; ring
    linarith
  have hdiff : c - a + 2 * (n : ℂ) - (b + 2 * (n : ℂ)) = c - a - b := by ring
  have hcbn : 0 < (c - a + 2 * (n : ℂ) - (b + 2 * (n : ℂ))).re := by rwa [hdiff]
  have hGbn := gamma_ne_zero_of_re_pos' hbn
  have hGcn := gamma_ne_zero_of_re_pos' hcn
  rw [coffeyJohnstonTermCut_eq, PaperLib.Complex.ordinaryHypergeometricCut_def,
    PaperLib.Complex.regularizedGaussHGFunCut_eq_betaIntegral a hbn hcbn
      (PaperLib.Complex.mem_cutPlane_iff.mpr (by norm_num)),
    hdiff]
  have hint_eq :
      (∫ t in Set.Ioo (0 : ℝ) 1,
        (t : ℂ) ^ (b + 2 * (n : ℂ) - 1) * (1 - (t : ℂ)) ^ (c - a - b - 1) *
          (1 - (t : ℂ) * (-1 : ℂ)) ^ (-a)) =
        ∫ t in Set.Ioo (0 : ℝ) 1,
          (t : ℂ) ^ (b + 2 * (n : ℂ) - 1) * ((1 - t : ℝ) : ℂ) ^ (c - a - b - 1) *
            (1 + (t : ℂ)) ^ (-a) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    simp [sub_eq_add_neg]
  rw [hint_eq]
  field_simp [hGbn, hGcn]

/-- Under `0 < b.re`, `0 < (c - a - b).re`, and `0 < (c - 2 * a - b).re`,
`coffeyJohnstonTermCut` coincides with `coffeyJohnstonTerm`. -/
theorem coffeyJohnstonTermCut_eq_coffeyJohnstonTerm {a b c : ℂ} (hb : 0 < b.re)
    (hcab : 0 < (c - a - b).re) (hc2ab : 0 < (c - 2 * a - b).re) (n : ℕ) :
    coffeyJohnstonTermCut a b c n = coffeyJohnstonTerm a b c n := by
  rw [coffeyJohnstonTermCut_eq_integral hb hcab n,
    coffeyJohnstonTerm_eq_integral' hb hcab hc2ab n]

/-- Inner hypergeometric partial sums for `coffeyJohnstonTermCut` converge on
`-1 < (c - 2 * a - b).re`. -/
theorem tendsto_ordinaryHypergeometric_neg_one_coffeyJohnston {a b c : ℂ} (hb : 0 < b.re)
    (hcab : 0 < (c - a - b).re) (hc2ab : -1 < (c - 2 * a - b).re) (n : ℕ) :
    Tendsto
      (fun K : ℕ ↦
        ∑ k ∈ Finset.range K,
          (ordinaryHypergeometricSeries ℂ a (b + 2 * (n : ℂ))
            (c - a + 2 * (n : ℂ))).coeff k * (-1 : ℂ) ^ k)
      atTop
      (𝓝 (PaperLib.Complex.ordinaryHypergeometricCut a
        (b + 2 * (n : ℂ)) (c - a + 2 * (n : ℂ)) (-1))) := by
  have hcn_re : 0 < (c - a + 2 * (n : ℂ)).re := by
    have heq : (c - a + 2 * (n : ℂ)).re = (c - a - b).re + b.re + 2 * (n : ℝ) := by
      simp only [sub_re, add_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im, mul_zero,
        sub_zero]; ring
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hre : -1 < ((c - a + 2 * (n : ℂ)) - a - (b + 2 * (n : ℂ))).re := by
    simpa [show (c - a + 2 * (n : ℂ)) - a - (b + 2 * (n : ℂ)) = c - 2 * a - b by ring]
      using hc2ab
  exact PaperLib.Complex.tendsto_sum_ordinaryHypergeometricCut_of_unit_circle
    (fun k ↦ ne_neg_natCast_of_re_pos' hcn_re k) (by norm_num) (by norm_num) hre

private lemma ringChoose_neg_mul_sub (a : ℂ) (N : ℕ) :
    Ring.choose (-a) (N + 1) * (-a - ((N + 1 : ℕ) : ℂ)) =
      ((N + 2 : ℕ) : ℂ) * Ring.choose (-a) (N + 2) := by
  have h1 : Ring.choose (-a) (N + 1) =
      (-1 : ℂ) ^ (N + 1) * ((ascPochhammer ℂ (N + 1)).eval a / ((N + 1)! : ℂ)) := by
    rw [← neg_one_pow_mul_ringChoose_neg', ← mul_assoc, ← pow_add,
      show N + 1 + (N + 1) = 2 * (N + 1) by omega, pow_mul]; norm_num
  have h2 : Ring.choose (-a) (N + 2) =
      (-1 : ℂ) ^ (N + 2) * ((ascPochhammer ℂ (N + 2)).eval a / ((N + 2)! : ℂ)) := by
    rw [← neg_one_pow_mul_ringChoose_neg', ← mul_assoc, ← pow_add,
      show N + 2 + (N + 2) = 2 * (N + 2) by omega, pow_mul]; norm_num
  rw [h1, h2]
  conv_rhs => rw [ascPochhammer_succ_eval, Nat.factorial_succ]
  have hfac1 : (((N + 1)! : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hN2 : ((N : ℂ) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (N + 1)
  rw [Nat.cast_mul, show ((N + 2 : ℕ) : ℂ) = (N : ℂ) + 2 by push_cast; ring, pow_succ]
  field_simp [hfac1, hN2]
  ring

private lemma hasDerivAt_one_add_ofReal_cpow (s : ℂ) {r : ℝ} (hr : -1 < r) :
    HasDerivAt (fun u : ℝ ↦ (1 + (u : ℂ)) ^ s) (s * (1 + (r : ℂ)) ^ (s - 1)) r := by
  have hslit : (1 + (r : ℂ)) ∈ slitPlane := by
    rw [← ofReal_one, ← ofReal_add]
    exact ofReal_mem_slitPlane.mpr (by linarith)
  have h1 : HasDerivAt (fun z : ℂ ↦ (1 : ℂ) + z) 1 (r : ℂ) := by
    simpa using (hasDerivAt_const (r : ℂ) (1 : ℂ)).fun_add (hasDerivAt_id (r : ℂ))
  simpa using (h1.cpow_const hslit).comp_ofReal

private lemma cpow_one_add_sub_binomial_sum (a : ℂ) (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (1 + (x : ℂ)) ^ (-a) -
        ∑ n ∈ Finset.range (N + 1), Ring.choose (-a) n * (x : ℂ) ^ n =
      (((N + 1 : ℕ) : ℂ) * Ring.choose (-a) (N + 1)) *
        ∫ u in (0 : ℝ)..x, ((x - u : ℝ) : ℂ) ^ N * (1 + (u : ℂ)) ^ (-a - ((N + 1 : ℕ) : ℂ)) := by
  have hcont_pow : ∀ s : ℂ, ContinuousOn (fun u : ℝ ↦ (1 + (u : ℂ)) ^ s) (Set.uIcc 0 x) := by
    intro s
    rw [Set.uIcc_of_le hx]
    refine ContinuousOn.cpow (by fun_prop) continuousOn_const fun u hu ↦ ?_
    rw [← ofReal_one, ← ofReal_add]
    exact ofReal_mem_slitPlane.mpr (by linarith [hu.1])
  induction N with
  | zero =>
    simp only [Finset.sum_range_one, Ring.choose_zero_right, pow_zero, mul_one, Nat.cast_one,
      one_mul, Ring.choose_one_right, zero_add]
    rw [← intervalIntegral.integral_const_mul]
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) x,
        HasDerivAt (fun r : ℝ ↦ (1 + (r : ℂ)) ^ (-a))
          (-a * ((1 + (u : ℂ)) ^ (-a - 1))) u := by
      intro u hu
      rw [Set.uIcc_of_le hx] at hu
      exact hasDerivAt_one_add_ofReal_cpow (-a) (by linarith [hu.1])
    have hint : IntervalIntegrable (fun u : ℝ ↦ -a * (1 + (u : ℂ)) ^ (-a - 1)) volume 0 x :=
      (continuousOn_const.mul (hcont_pow (-a - 1))).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp
  | succ N ih =>
    let u : ℝ → ℂ := fun r ↦ -((x - r : ℝ) : ℂ) ^ (N + 1) / ((N + 1 : ℕ) : ℂ)
    let u' : ℝ → ℂ := fun r ↦ ((x - r : ℝ) : ℂ) ^ N
    let v : ℝ → ℂ := fun r ↦ (1 + (r : ℂ)) ^ (-a - ((N + 1 : ℕ) : ℂ))
    let v' : ℝ → ℂ := fun r ↦
      (-a - ((N + 1 : ℕ) : ℂ)) * (1 + (r : ℂ)) ^ (-a - ((N + 2 : ℕ) : ℂ))
    have hN1 : (((N + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have hu_deriv : ∀ r ∈ Set.uIcc (0 : ℝ) x, HasDerivAt u (u' r) r := by
      intro r _
      have hlin : HasDerivAt (fun t : ℝ ↦ ((x - t : ℝ) : ℂ)) (-1 : ℂ) r := by
        simpa [ofReal_sub] using
          ((hasDerivAt_const r (x : ℂ)).fun_sub Complex.ofRealCLM.hasDerivAt).congr_deriv
            (by simp)
      have hpow := (hlin.pow (N + 1)).neg.div_const ((N + 1 : ℕ) : ℂ)
      refine hpow.congr_deriv ?_
      dsimp only [u']
      simp only [Nat.add_sub_cancel]
      field_simp [hN1]
    have hv_deriv : ∀ r ∈ Set.uIcc (0 : ℝ) x, HasDerivAt v (v' r) r := by
      intro r hr
      rw [Set.uIcc_of_le hx] at hr
      have hd := hasDerivAt_one_add_ofReal_cpow (-a - ((N + 1 : ℕ) : ℂ)) (r := r)
        (by linarith [hr.1])
      refine hd.congr_deriv ?_
      dsimp only [v']
      congr 2; push_cast; ring
    have hu'_int : IntervalIntegrable u' volume 0 x := by
      dsimp only [u']
      exact (Continuous.continuousOn (by fun_prop)).intervalIntegrable
    have hv'_int : IntervalIntegrable v' volume 0 x := by
      dsimp only [v']
      exact (continuousOn_const.mul (hcont_pow (-a - ((N + 2 : ℕ) : ℂ)))).intervalIntegrable
    have hparts := intervalIntegral.integral_deriv_mul_eq_sub hu_deriv hv_deriv hu'_int hv'_int
    have hu'_mul_v : IntervalIntegrable (fun r ↦ u' r * v r) volume 0 x := by
      dsimp only [u', v]
      exact ((Continuous.continuousOn (by fun_prop)).mul
        (hcont_pow (-a - ((N + 1 : ℕ) : ℂ)))).intervalIntegrable
    have hu_mul_v' : IntervalIntegrable (fun r ↦ u r * v' r) volume 0 x := by
      dsimp only [u, v']
      exact ((Continuous.continuousOn (by fun_prop)).mul
        (continuousOn_const.mul (hcont_pow (-a - ((N + 2 : ℕ) : ℂ))))).intervalIntegrable
    rw [intervalIntegral.integral_add hu'_mul_v hu_mul_v'] at hparts
    have hbdry : u x * v x - u 0 * v 0 = (x : ℂ) ^ (N + 1) / ((N + 1 : ℕ) : ℂ) := by
      simp [u, v]
      ring
    have huv_int :
        (∫ r in (0 : ℝ)..x, u r * v' r) =
          -((-a - ((N + 1 : ℕ) : ℂ)) / ((N + 1 : ℕ) : ℂ)) *
            ∫ r in (0 : ℝ)..x,
              ((x - r : ℝ) : ℂ) ^ (N + 1) * (1 + (r : ℂ)) ^ (-a - ((N + 2 : ℕ) : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      dsimp only [u, v']
      ring
    have hint_eq :
        (∫ r in (0 : ℝ)..x,
            ((x - r : ℝ) : ℂ) ^ N * (1 + (r : ℂ)) ^ (-a - ((N + 1 : ℕ) : ℂ))) =
          (x : ℂ) ^ (N + 1) / ((N + 1 : ℕ) : ℂ) +
            ((-a - ((N + 1 : ℕ) : ℂ)) / ((N + 1 : ℕ) : ℂ)) *
              ∫ r in (0 : ℝ)..x,
                ((x - r : ℝ) : ℂ) ^ (N + 1) * (1 + (r : ℂ)) ^ (-a - ((N + 2 : ℕ) : ℂ)) := by
      have h1 : (∫ r in (0 : ℝ)..x, u' r * v r) = u x * v x - u 0 * v 0 -
          ∫ r in (0 : ℝ)..x, u r * v' r := eq_sub_of_add_eq hparts
      rw [hbdry, huv_int, neg_mul, sub_neg_eq_add] at h1
      exact h1
    rw [Finset.sum_range_succ, sub_add_eq_sub_sub, ih, hint_eq, mul_add]
    have h1 : (((N + 1 : ℕ) : ℂ) * Ring.choose (-a) (N + 1)) *
        ((x : ℂ) ^ (N + 1) / ((N + 1 : ℕ) : ℂ)) =
        Ring.choose (-a) (N + 1) * (x : ℂ) ^ (N + 1) := by
      field_simp [hN1]
    have h2 : (((N + 1 : ℕ) : ℂ) * Ring.choose (-a) (N + 1)) *
        ((-a - ((N + 1 : ℕ) : ℂ)) / ((N + 1 : ℕ) : ℂ)) =
        ((N + 2 : ℕ) : ℂ) * Ring.choose (-a) (N + 2) := by
      calc (((N + 1 : ℕ) : ℂ) * Ring.choose (-a) (N + 1)) *
            ((-a - ((N + 1 : ℕ) : ℂ)) / ((N + 1 : ℕ) : ℂ))
          = Ring.choose (-a) (N + 1) * (-a - ((N + 1 : ℕ) : ℂ)) := by field_simp [hN1]
        _ = ((N + 2 : ℕ) : ℂ) * Ring.choose (-a) (N + 2) := ringChoose_neg_mul_sub a N
    rw [h1, ← mul_assoc, h2]
    ring

private lemma norm_cpow_one_add_sub_binomial_sum_le (a : ℂ) (N : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ‖(1 + (t : ℂ) ^ 2) ^ (-a) -
        ∑ n ∈ Finset.range (N + 1), Ring.choose (-a) n * ((t : ℂ) ^ 2) ^ n‖ ≤
      max 1 ((2 : ℝ) ^ (-a.re)) * ‖Ring.choose (-a) (N + 1)‖ * t ^ (2 * (N + 1)) := by
  have hx0 : 0 ≤ t ^ 2 := sq_nonneg t
  have hx1 : t ^ 2 ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
  have hrem := cpow_one_add_sub_binomial_sum a N hx0
  have hcast : ((t ^ 2 : ℝ) : ℂ) = (t : ℂ) ^ 2 := by push_cast; ring
  simp_rw [hcast] at hrem
  rw [hrem, norm_mul, norm_mul, Complex.norm_natCast]
  have hnorm_int :
      ‖∫ u in (0 : ℝ)..(t ^ 2),
          ((t ^ 2 - u : ℝ) : ℂ) ^ N * (1 + (u : ℂ)) ^ (-a - ((N + 1 : ℕ) : ℂ))‖ ≤
        max 1 ((2 : ℝ) ^ (-a.re)) * ((t ^ 2) ^ (N + 1) / ((N + 1 : ℕ) : ℝ)) := by
    calc ‖∫ u in (0 : ℝ)..(t ^ 2),
            ((t ^ 2 - u : ℝ) : ℂ) ^ N * (1 + (u : ℂ)) ^ (-a - ((N + 1 : ℕ) : ℂ))‖
        ≤ ∫ u in (0 : ℝ)..(t ^ 2),
            ‖((t ^ 2 - u : ℝ) : ℂ) ^ N * (1 + (u : ℂ)) ^ (-a - ((N + 1 : ℕ) : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hx0
      _ ≤ ∫ u in (0 : ℝ)..(t ^ 2), max 1 ((2 : ℝ) ^ (-a.re)) * (t ^ 2 - u) ^ N := by
          refine intervalIntegral.integral_mono_on hx0 ?_ ?_ fun u hu ↦ ?_
          · refine ContinuousOn.intervalIntegrable ?_
            rw [Set.uIcc_of_le hx0]
            refine ContinuousOn.norm ((Continuous.continuousOn (by fun_prop)).mul ?_)
            refine ContinuousOn.cpow (by fun_prop) continuousOn_const fun r hr ↦ ?_
            rw [← ofReal_one, ← ofReal_add]
            exact ofReal_mem_slitPlane.mpr (by linarith [hr.1])
          · exact (Continuous.continuousOn (by fun_prop)).intervalIntegrable
          · have hu0 : 0 ≤ u := hu.1
            have hu1 : u ≤ t ^ 2 := hu.2
            have h1u : 0 < 1 + u := by linarith
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hu1),
              show (1 + (u : ℂ)) = ((1 + u : ℝ) : ℂ) by push_cast; rfl,
              norm_cpow_eq_rpow_re_of_pos h1u]
            have hre : (-a - ((N + 1 : ℕ) : ℂ)).re = -a.re - ((N + 1 : ℕ) : ℝ) := by
              simp [sub_re]
            rw [hre, Real.rpow_sub h1u]
            have hdiv : (1 + u) ^ (-a.re) / (1 + u) ^ ((N + 1 : ℕ) : ℝ) ≤
                max 1 ((2 : ℝ) ^ (-a.re)) := by
              have hle1 : (1 : ℝ) ≤ (1 + u) ^ ((N + 1 : ℕ) : ℝ) :=
                Real.one_le_rpow (by linarith) (Nat.cast_nonneg _)
              have hle2 : (1 + u) ^ (-a.re) ≤ max 1 ((2 : ℝ) ^ (-a.re)) := by
                have h0 := norm_one_add_cpow_le' a hu0 (hu1.trans hx1)
                rwa [show (1 + (u : ℂ)) = ((1 + u : ℝ) : ℂ) by push_cast; rfl,
                  norm_cpow_eq_rpow_re_of_pos h1u, neg_re] at h0
              calc (1 + u) ^ (-a.re) / (1 + u) ^ ((N + 1 : ℕ) : ℝ)
                  ≤ (1 + u) ^ (-a.re) / 1 := by gcongr
                _ = (1 + u) ^ (-a.re) := div_one _
                _ ≤ max 1 ((2 : ℝ) ^ (-a.re)) := hle2
            calc (t ^ 2 - u) ^ N * ((1 + u) ^ (-a.re) / (1 + u) ^ ((N + 1 : ℕ) : ℝ))
                ≤ (t ^ 2 - u) ^ N * max 1 ((2 : ℝ) ^ (-a.re)) :=
                  mul_le_mul_of_nonneg_left hdiv (pow_nonneg (sub_nonneg.mpr hu1) _)
              _ = max 1 ((2 : ℝ) ^ (-a.re)) * (t ^ 2 - u) ^ N := mul_comm _ _
      _ = max 1 ((2 : ℝ) ^ (-a.re)) * ((t ^ 2) ^ (N + 1) / ((N + 1 : ℕ) : ℝ)) := by
          rw [intervalIntegral.integral_const_mul]
          congr 1
          have hsub : ∫ u in (0 : ℝ)..(t ^ 2), (t ^ 2 - u) ^ N =
              ∫ u in (0 : ℝ)..(t ^ 2), u ^ N := by
            have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := t ^ 2)
              (fun r : ℝ ↦ r ^ N) (t ^ 2)
            rwa [sub_self, sub_zero] at h
          rw [hsub, integral_pow, zero_pow (Nat.succ_ne_zero N), sub_zero]
          push_cast; rfl
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  calc ((N + 1 : ℕ) : ℝ) * ‖Ring.choose (-a) (N + 1)‖ *
        ‖∫ u in (0 : ℝ)..(t ^ 2),
            ((t ^ 2 - u : ℝ) : ℂ) ^ N * (1 + (u : ℂ)) ^ (-a - ((N + 1 : ℕ) : ℂ))‖
      ≤ ((N + 1 : ℕ) : ℝ) * ‖Ring.choose (-a) (N + 1)‖ *
          (max 1 ((2 : ℝ) ^ (-a.re)) * ((t ^ 2) ^ (N + 1) / ((N + 1 : ℕ) : ℝ))) := by
        gcongr
    _ = max 1 ((2 : ℝ) ^ (-a.re)) * ‖Ring.choose (-a) (N + 1)‖ * t ^ (2 * (N + 1)) := by
        rw [← pow_mul]
        field_simp [hN1_pos.ne']

private lemma integrableOn_sum_range' {f : ℕ → ℝ → ℂ} {s : Set ℝ}
    (hf : ∀ n : ℕ, IntegrableOn (f n) s volume) (M : ℕ) :
    IntegrableOn (fun t ↦ ∑ n ∈ Finset.range M, f n t) s volume := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hadd : IntegrableOn (fun t ↦ (∑ n ∈ Finset.range M, f n t) + f M t) s volume :=
      ih.add (hf M)
    simpa only [Finset.sum_range_succ] using hadd

private lemma setIntegral_sum_range' {f : ℕ → ℝ → ℂ} {s : Set ℝ}
    (hf : ∀ n : ℕ, IntegrableOn (f n) s volume) (M : ℕ) :
    (∫ t in s, ∑ n ∈ Finset.range M, f n t) = ∑ n ∈ Finset.range M, ∫ t in s, f n t := by
  induction M with
  | zero => simp
  | succ M ih =>
    simp_rw [Finset.sum_range_succ]
    rw [integral_add (integrableOn_sum_range' hf M) (hf M), ih]

/-- **Conditional Coffey–Johnston summation theorem (`chp5inteq6`) on the full convergence
half-plane `-1 < (c - 2 * a - b).re`**: under `0 < b.re`, `0 < (c - b).re`,
`0 < (c - a - b).re`, and `-1 < (c - 2 * a - b).re`, the partial sums of
`coffeyJohnstonPrefactor a b c * coffeyJohnstonTermCut a b c n` converge to
`seriesFiveFour a b c 1`.
-/
theorem tendsto_sum_coffeyJohnstonTermCut {a b c : ℂ} (hb : 0 < b.re) (hcb : 0 < (c - b).re)
    (hcab : 0 < (c - a - b).re) (hc2ab : -1 < (c - 2 * a - b).re) :
    Tendsto
      (fun N : ℕ ↦
        ∑ n ∈ Finset.range N, coffeyJohnstonPrefactor a b c * coffeyJohnstonTermCut a b c n)
      atTop (𝓝 (seriesFiveFour a b c 1)) := by
  rw [← tendsto_add_atTop_iff_nat 1, tendsto_iff_norm_sub_tendsto_zero]
  let C₀ : ℝ :=
    ‖coffeyJohnstonPrefactor a b c / Gamma (c - a - b)‖ * (max 1 ((2 : ℝ) ^ (-a.re))) ^ 2
  let bound : ℕ → ℝ := fun N ↦
    C₀ * ‖Ring.choose (-a) (N + 1)‖ *
      (Real.Gamma (b.re + 2 * ((N + 1 : ℕ) : ℝ)) * Real.Gamma (c - a - b).re /
        Real.Gamma (b.re + (c - a - b).re + 2 * ((N + 1 : ℕ) : ℝ)))
  have hnorm_le : ∀ N : ℕ,
      ‖(∑ n ∈ Finset.range (N + 1),
          coffeyJohnstonPrefactor a b c * coffeyJohnstonTermCut a b c n) -
        seriesFiveFour a b c 1‖ ≤ bound N := by
    intro N
    have hGcab := gamma_ne_zero_of_re_pos' hcab
    have hseries :
        seriesFiveFour a b c 1 =
          (coffeyJohnstonPrefactor a b c / Gamma (c - a - b)) *
            ∫ t in Set.Ioo (0 : ℝ) 1,
              (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - a - b - 1) *
                (1 + (t : ℂ)) ^ (-a) * (1 + (t : ℂ) ^ 2) ^ (-a) := by
      rw [seriesFiveFour_one_eq_eulerIntegral5F4 hb hcb hcab, eulerIntegral5F4_eq,
        coffeyJohnstonPrefactor_eq]
      congr 1; field_simp [hGcab]
    have hsum_int :
        (∑ n ∈ Finset.range (N + 1),
          coffeyJohnstonPrefactor a b c * coffeyJohnstonTermCut a b c n) =
          (coffeyJohnstonPrefactor a b c / Gamma (c - a - b)) *
            ∫ t in Set.Ioo (0 : ℝ) 1,
              (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - a - b - 1) *
                (1 + (t : ℂ)) ^ (-a) *
                (∑ n ∈ Finset.range (N + 1), Ring.choose (-a) n * ((t : ℂ) ^ 2) ^ n) := by
      have hint_n : ∀ n : ℕ,
          IntegrableOn
            (fun t : ℝ ↦
              Ring.choose (-a) n *
                ((t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - a - b - 1) *
                  (1 + (t : ℂ)) ^ (-a) * ((t : ℂ) ^ 2) ^ n))
            (Set.Ioo (0 : ℝ) 1) volume := by
        intro n
        have hbn : 0 < (b + 2 * (n : ℂ)).re := by
          simp only [add_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im, mul_zero,
            sub_zero]
          linarith [Nat.cast_nonneg (α := ℝ) n]
        refine IntegrableOn.congr_fun
          ((integrableOn_beta_mul_continuousOn' hbn hcab
            (continuousOn_one_add_ofReal_cpow' (-a))).const_mul (Ring.choose (-a) n))
          (fun t ht ↦ ?_) measurableSet_Ioo
        have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
        have hcpow : (t : ℂ) ^ (b - 1) * ((t : ℂ) ^ 2) ^ n = (t : ℂ) ^ (b + 2 * (n : ℂ) - 1) := by
          rw [← pow_mul, ← cpow_natCast (t : ℂ) (2 * n), ← cpow_add _ _ ht_ne]
          congr 1; push_cast; ring
        rw [← hcpow]; ring
      have hfin_int :
          (∫ t in Set.Ioo (0 : ℝ) 1,
            (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - a - b - 1) *
              (1 + (t : ℂ)) ^ (-a) *
              (∑ n ∈ Finset.range (N + 1), Ring.choose (-a) n * ((t : ℂ) ^ 2) ^ n)) =
            ∑ n ∈ Finset.range (N + 1),
              ∫ t in Set.Ioo (0 : ℝ) 1,
                Ring.choose (-a) n *
                  ((t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - a - b - 1) *
                    (1 + (t : ℂ)) ^ (-a) * ((t : ℂ) ^ 2) ^ n) := by
        rw [← setIntegral_sum_range' hint_n (N + 1)]
        refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        ring
      rw [hfin_int, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [coffeyJohnstonTermCut_eq_integral hb hcab n, integral_const_mul]
      have hcongr :
          (∫ t in Set.Ioo (0 : ℝ) 1,
            (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - a - b - 1) *
              (1 + (t : ℂ)) ^ (-a) * ((t : ℂ) ^ 2) ^ n) =
            ∫ t in Set.Ioo (0 : ℝ) 1,
              (t : ℂ) ^ (b + 2 * (n : ℂ) - 1) * ((1 - t : ℝ) : ℂ) ^ (c - a - b - 1) *
                (1 + (t : ℂ)) ^ (-a) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
        have hcpow : (t : ℂ) ^ (b - 1) * ((t : ℂ) ^ 2) ^ n = (t : ℂ) ^ (b + 2 * (n : ℂ) - 1) := by
          rw [← pow_mul, ← cpow_natCast (t : ℂ) (2 * n), ← cpow_add _ _ ht_ne]
          congr 1; push_cast; ring
        rw [← hcpow]; ring
      rw [hcongr]; ring
    have hint_diff :
        IntegrableOn
          (fun t : ℝ ↦
            (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - a - b - 1) * (1 + (t : ℂ)) ^ (-a) *
              ((∑ n ∈ Finset.range (N + 1), Ring.choose (-a) n * ((t : ℂ) ^ 2) ^ n) -
                (1 + (t : ℂ) ^ 2) ^ (-a)))
          (Set.Ioo (0 : ℝ) 1) volume := by
      have h1 : IntegrableOn
          (fun t : ℝ ↦
            ∑ n ∈ Finset.range (N + 1), Ring.choose (-a) n *
              ((t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - a - b - 1) *
                (1 + (t : ℂ)) ^ (-a) * ((t : ℂ) ^ 2) ^ n))
          (Set.Ioo (0 : ℝ) 1) volume := by
        refine integrableOn_sum_range' (fun n ↦ ?_) (N + 1)
        have hbn : 0 < (b + 2 * (n : ℂ)).re := by
          simp only [add_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im, mul_zero,
            sub_zero]
          linarith [Nat.cast_nonneg (α := ℝ) n]
        refine IntegrableOn.congr_fun
          ((integrableOn_beta_mul_continuousOn' hbn hcab
            (continuousOn_one_add_ofReal_cpow' (-a))).const_mul (Ring.choose (-a) n))
          (fun t ht ↦ ?_) measurableSet_Ioo
        have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
        have hcpow : (t : ℂ) ^ (b - 1) * ((t : ℂ) ^ 2) ^ n = (t : ℂ) ^ (b + 2 * (n : ℂ) - 1) := by
          rw [← pow_mul, ← cpow_natCast (t : ℂ) (2 * n), ← cpow_add _ _ ht_ne]
          congr 1; push_cast; ring
        rw [← hcpow]; ring
      have h2 := integrableOn_eulerIntegral5F4 a hb hcab
      have hsub := h1.sub h2
      refine hsub.congr_fun (fun t _ ↦ ?_) measurableSet_Ioo
      dsimp only [Pi.sub_apply]
      rw [mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    have hdiff_eq :
        (∑ n ∈ Finset.range (N + 1),
            coffeyJohnstonPrefactor a b c * coffeyJohnstonTermCut a b c n) -
          seriesFiveFour a b c 1 =
          (coffeyJohnstonPrefactor a b c / Gamma (c - a - b)) *
            ∫ t in Set.Ioo (0 : ℝ) 1,
              (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - a - b - 1) * (1 + (t : ℂ)) ^ (-a) *
                ((∑ n ∈ Finset.range (N + 1), Ring.choose (-a) n * ((t : ℂ) ^ 2) ^ n) -
                  (1 + (t : ℂ) ^ 2) ^ (-a)) := by
      rw [hsum_int, hseries, ← mul_sub]
      congr 1
      rw [← integral_sub]
      · refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_; ring
      · have hsum1 :
            IntegrableOn
              (fun t : ℝ ↦
                ∑ n ∈ Finset.range (N + 1),
                  Ring.choose (-a) n *
                    ((t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - a - b - 1) *
                      (1 + (t : ℂ)) ^ (-a) * ((t : ℂ) ^ 2) ^ n))
              (Set.Ioo (0 : ℝ) 1) volume := by
          refine integrableOn_sum_range' (fun n ↦ ?_) (N + 1)
          have hbn : 0 < (b + 2 * (n : ℂ)).re := by
            simp only [add_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im, mul_zero,
              sub_zero]
            linarith [Nat.cast_nonneg (α := ℝ) n]
          refine IntegrableOn.congr_fun
            ((integrableOn_beta_mul_continuousOn' hbn hcab
              (continuousOn_one_add_ofReal_cpow' (-a))).const_mul (Ring.choose (-a) n))
            (fun t ht ↦ ?_) measurableSet_Ioo
          have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
          have hcpow :
              (t : ℂ) ^ (b - 1) * ((t : ℂ) ^ 2) ^ n = (t : ℂ) ^ (b + 2 * (n : ℂ) - 1) := by
            rw [← pow_mul, ← cpow_natCast (t : ℂ) (2 * n), ← cpow_add _ _ ht_ne]
            congr 1; push_cast; ring
          rw [← hcpow]; ring
        refine hsum1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioo
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_; ring
      · refine (integrableOn_eulerIntegral5F4 a hb hcab).congr_fun (fun t _ ↦ ?_) measurableSet_Ioo
        ring
    rw [hdiff_eq, norm_mul]
    have hbn_pos : 0 < b.re + 2 * ((N + 1 : ℕ) : ℝ) := by positivity
    have hconst_int : IntegrableOn (fun t : ℝ ↦
        ((max 1 ((2 : ℝ) ^ (-a.re))) ^ 2 * ‖Ring.choose (-a) (N + 1)‖) *
          (t ^ (b.re + 2 * ((N + 1 : ℕ) : ℝ) - 1) * (1 - t) ^ ((c - a - b).re - 1)))
        (Set.Ioo (0 : ℝ) 1) volume :=
      (integrableOn_real_beta' hbn_pos hcab).const_mul _
    have hint_le :
        ‖∫ t in Set.Ioo (0 : ℝ) 1,
            (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - a - b - 1) * (1 + (t : ℂ)) ^ (-a) *
              ((∑ n ∈ Finset.range (N + 1), Ring.choose (-a) n * ((t : ℂ) ^ 2) ^ n) -
                (1 + (t : ℂ) ^ 2) ^ (-a))‖ ≤
          ((max 1 ((2 : ℝ) ^ (-a.re))) ^ 2 * ‖Ring.choose (-a) (N + 1)‖) *
            (Real.Gamma (b.re + 2 * ((N + 1 : ℕ) : ℝ)) * Real.Gamma (c - a - b).re /
              Real.Gamma (b.re + (c - a - b).re + 2 * ((N + 1 : ℕ) : ℝ))) := by
      calc ‖∫ t in Set.Ioo (0 : ℝ) 1,
              (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - a - b - 1) * (1 + (t : ℂ)) ^ (-a) *
                ((∑ n ∈ Finset.range (N + 1), Ring.choose (-a) n * ((t : ℂ) ^ 2) ^ n) -
                  (1 + (t : ℂ) ^ 2) ^ (-a))‖
          ≤ ∫ t in Set.Ioo (0 : ℝ) 1,
              ‖(t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - a - b - 1) * (1 + (t : ℂ)) ^ (-a) *
                ((∑ n ∈ Finset.range (N + 1), Ring.choose (-a) n * ((t : ℂ) ^ 2) ^ n) -
                  (1 + (t : ℂ) ^ 2) ^ (-a))‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ t in Set.Ioo (0 : ℝ) 1,
              ((max 1 ((2 : ℝ) ^ (-a.re))) ^ 2 * ‖Ring.choose (-a) (N + 1)‖) *
                (t ^ (b.re + 2 * ((N + 1 : ℕ) : ℝ) - 1) * (1 - t) ^ ((c - a - b).re - 1)) := by
            refine setIntegral_mono_on hint_diff.norm hconst_int measurableSet_Ioo fun t ht ↦ ?_
            have h1t : 0 < 1 - t := sub_pos.mpr ht.2
            have hcp1 := norm_one_add_cpow_le' a ht.1.le ht.2.le
            have hcp2 := norm_cpow_one_add_sub_binomial_sum_le a N ht
            rw [norm_sub_rev] at hcp2
            rw [norm_mul, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos ht.1,
              norm_cpow_eq_rpow_re_of_pos h1t]
            simp only [sub_re, one_re]
            have hpow_eq : t ^ (b.re - 1) * t ^ (2 * (N + 1)) =
                t ^ (b.re + 2 * ((N + 1 : ℕ) : ℝ) - 1) := by
              rw [← Real.rpow_natCast t (2 * (N + 1)), ← Real.rpow_add ht.1]
              congr 1; push_cast; ring
            calc t ^ (b.re - 1) * (1 - t) ^ ((c - a - b).re - 1) * ‖(1 + (t : ℂ)) ^ (-a)‖ *
                  ‖(∑ n ∈ Finset.range (N + 1), Ring.choose (-a) n * ((t : ℂ) ^ 2) ^ n) -
                    (1 + (t : ℂ) ^ 2) ^ (-a)‖
                ≤ t ^ (b.re - 1) * (1 - t) ^ ((c - a - b).re - 1) *
                    max 1 ((2 : ℝ) ^ (-a.re)) *
                    (max 1 ((2 : ℝ) ^ (-a.re)) * ‖Ring.choose (-a) (N + 1)‖ *
                      t ^ (2 * (N + 1))) := by
                  gcongr
                  · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _)
                      (Real.rpow_nonneg h1t.le _)) (le_trans zero_le_one (le_max_left _ _))
                  · exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg h1t.le _)
              _ = ((max 1 ((2 : ℝ) ^ (-a.re))) ^ 2 * ‖Ring.choose (-a) (N + 1)‖) *
                    (t ^ (b.re - 1) * t ^ (2 * (N + 1)) * (1 - t) ^ ((c - a - b).re - 1)) := by
                  ring
              _ = ((max 1 ((2 : ℝ) ^ (-a.re))) ^ 2 * ‖Ring.choose (-a) (N + 1)‖) *
                    (t ^ (b.re + 2 * ((N + 1 : ℕ) : ℝ) - 1) *
                      (1 - t) ^ ((c - a - b).re - 1)) := by
                  rw [hpow_eq]
        _ = ((max 1 ((2 : ℝ) ^ (-a.re))) ^ 2 * ‖Ring.choose (-a) (N + 1)‖) *
              (Real.Gamma (b.re + 2 * ((N + 1 : ℕ) : ℝ)) * Real.Gamma (c - a - b).re /
                Real.Gamma (b.re + (c - a - b).re + 2 * ((N + 1 : ℕ) : ℝ))) := by
            rw [integral_const_mul, integral_beta_real_Ioo' hbn_pos hcab,
              show b.re + 2 * ((N + 1 : ℕ) : ℝ) + (c - a - b).re =
                b.re + (c - a - b).re + 2 * ((N + 1 : ℕ) : ℝ) by ring]
    calc ‖coffeyJohnstonPrefactor a b c / Gamma (c - a - b)‖ *
          ‖∫ t in Set.Ioo (0 : ℝ) 1,
            (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - a - b - 1) * (1 + (t : ℂ)) ^ (-a) *
              ((∑ n ∈ Finset.range (N + 1), Ring.choose (-a) n * ((t : ℂ) ^ 2) ^ n) -
                (1 + (t : ℂ) ^ 2) ^ (-a))‖
        ≤ ‖coffeyJohnstonPrefactor a b c / Gamma (c - a - b)‖ *
            (((max 1 ((2 : ℝ) ^ (-a.re))) ^ 2 * ‖Ring.choose (-a) (N + 1)‖) *
              (Real.Gamma (b.re + 2 * ((N + 1 : ℕ) : ℝ)) * Real.Gamma (c - a - b).re /
                Real.Gamma (b.re + (c - a - b).re + 2 * ((N + 1 : ℕ) : ℝ)))) := by
          gcongr
      _ = bound N := by dsimp only [bound, C₀]; ring
  have hbound_zero : Tendsto bound atTop (𝓝 0) := by
    by_cases ha : ∃ m : ℕ, a = -(m : ℂ)
    · obtain ⟨m, rfl⟩ := ha
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop m] with N hNm
      have hm : m < N + 1 := by omega
      have h0 : Ring.choose (m : ℂ) (N + 1) = 0 := by
        rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt hm, Nat.cast_zero]
      simp [bound, h0]
    push Not at ha
    have hO_base :
        (fun k : ℕ ↦
            C₀ * ‖Ring.choose (-a) k‖ *
              (Real.Gamma (b.re + 2 * (k : ℝ)) * Real.Gamma (c - a - b).re /
                Real.Gamma (b.re + (c - a - b).re + 2 * (k : ℝ)))) =O[atTop]
          fun k : ℕ ↦ (k : ℝ) ^ (a.re - 1 - (c - a - b).re) := by
      have hO_all := ((isBigO_norm_ringChoose_neg' a ha).const_mul_left C₀).mul
        ((isBigO_gamma_two_mul_div' b.re (c - a - b).re).const_mul_left
          (Real.Gamma (c - a - b).re))
      refine (hO_all.congr_left fun k ↦ by ring).congr' EventuallyEq.rfl ?_
      filter_upwards [eventually_ne_atTop 0] with k hk
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      rw [← Real.rpow_add hk_pos, ← sub_eq_add_neg]
    have hO_shift :
        bound =O[atTop] fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) ^ (a.re - 1 - (c - a - b).re) :=
      hO_base.comp_tendsto (tendsto_add_atTop_nat 1)
    have hexp : a.re - 1 - (c - a - b).re < 0 := by
      simp only [sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero] at hc2ab ⊢; linarith
    have htend :
        Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) ^ (a.re - 1 - (c - a - b).re)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_neg] using
        (tendsto_rpow_neg_atTop (by linarith : 0 < -(a.re - 1 - (c - a - b).re))).comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
    exact hO_shift.trans_tendsto htend
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_le hbound_zero

/-- **Conditional Coffey–Johnston summation theorem (`Filter.limUnder` form)**: under `0 < b.re`,
`0 < (c - b).re`, `0 < (c - a - b).re`, and `-1 < (c - 2 * a - b).re` (including the
conditionally convergent strip `(-1, 0]`), `seriesFiveFour a b c 1` equals
`coffeyJohnstonPrefactor a b c` times
`Filter.limUnder atTop (fun N ↦ ∑ n ∈ range N, coffeyJohnstonTermCut a b c n)`.
-/
theorem seriesFiveFour_one_eq_coffeyJohnston_lim {a b c : ℂ} (hb : 0 < b.re)
    (hcb : 0 < (c - b).re) (hcab : 0 < (c - a - b).re) (hc2ab : -1 < (c - 2 * a - b).re) :
    seriesFiveFour a b c 1 =
      coffeyJohnstonPrefactor a b c *
        Filter.limUnder atTop
          (fun N : ℕ ↦ ∑ n ∈ Finset.range N, coffeyJohnstonTermCut a b c n) := by
  have hpre : coffeyJohnstonPrefactor a b c ≠ 0 := by
    have hc_re : 0 < c.re := by linarith [sub_re c b]
    rw [coffeyJohnstonPrefactor_eq]
    exact div_ne_zero (mul_ne_zero (gamma_ne_zero_of_re_pos' hc_re)
        (gamma_ne_zero_of_re_pos' hcab))
      (mul_ne_zero (gamma_ne_zero_of_re_pos' hb) (gamma_ne_zero_of_re_pos' hcb))
  have ht := (tendsto_sum_coffeyJohnstonTermCut hb hcb hcab hc2ab).const_mul
    (coffeyJohnstonPrefactor a b c)⁻¹
  have ht' :
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, coffeyJohnstonTermCut a b c n) atTop
        (𝓝 ((coffeyJohnstonPrefactor a b c)⁻¹ * seriesFiveFour a b c 1)) := by
    refine ht.congr fun N ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [inv_mul_cancel_left₀ hpre]
  rw [ht'.limUnder_eq, mul_inv_cancel_left₀ hpre]

/-- Imaginary part of `coffeyJohnstonTermCut (a : ℂ) (b : ℂ) (c : ℂ) n` vanishes for real
parameters with `0 < b` and `0 < c - a - b`. -/
theorem coffeyJohnstonTermCut_im_eq_zero {a b c : ℝ} (hb : 0 < b) (hcab : 0 < c - a - b)
    (n : ℕ) :
    (coffeyJohnstonTermCut (a : ℂ) (b : ℂ) (c : ℂ) n).im = 0 := by
  rw [coffeyJohnstonTermCut_eq_integral (by simpa using hb) (by simpa [sub_re] using hcab) n]
  have hpre : Ring.choose (-(a : ℂ)) n / Gamma ((c : ℂ) - (a : ℂ) - (b : ℂ)) =
      ((Ring.choose (-a) n / Real.Gamma (c - a - b) : ℝ) : ℂ) := by
    rw [show -(a : ℂ) = ((-a : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_choose,
      show (c : ℂ) - (a : ℂ) - (b : ℂ) = ((c - a - b : ℝ) : ℂ) by push_cast; rfl,
      Gamma_ofReal]
    push_cast; rfl
  have hint : (∫ t in Set.Ioo (0 : ℝ) 1,
        (t : ℂ) ^ ((b : ℂ) + 2 * (n : ℂ) - 1) *
          ((1 - t : ℝ) : ℂ) ^ ((c : ℂ) - (a : ℂ) - (b : ℂ) - 1) * (1 + (t : ℂ)) ^ (-(a : ℂ))) =
      ((∫ t in Set.Ioo (0 : ℝ) 1,
        t ^ (b + 2 * (n : ℝ) - 1) * (1 - t) ^ (c - a - b - 1) * (1 + t) ^ (-a) : ℝ) : ℂ) := by
    trans ∫ t in Set.Ioo (0 : ℝ) 1,
        ((t ^ (b + 2 * (n : ℝ) - 1) * (1 - t) ^ (c - a - b - 1) * (1 + t) ^ (-a) : ℝ) : ℂ)
    · refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [ofReal_mul, ofReal_mul, ofReal_cpow ht.1.le, ofReal_cpow (sub_pos.mpr ht.2).le,
        ofReal_cpow (by linarith [ht.1] : (0 : ℝ) ≤ 1 + t)]
      push_cast; rfl
    · exact integral_complex_ofReal
  rw [hpre, hint, ← ofReal_mul, ofReal_im]

private lemma coffeyJohnstonPrefactor_ofReal_pos_of_lt {a b c : ℝ} (hb : 0 < b) (hcb : 0 < c - b)
    (hcab : 0 < c - a - b) :
    coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ) =
      ((Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma b * Real.Gamma (c - b)) : ℝ) : ℂ) ∧
      0 < (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re := by
  have hc0 : 0 < c := by linarith
  have heq : coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ) =
      ((Real.Gamma c * Real.Gamma (c - a - b) /
        (Real.Gamma b * Real.Gamma (c - b)) : ℝ) : ℂ) := by
    rw [coffeyJohnstonPrefactor_eq,
      show (c : ℂ) - (a : ℂ) - (b : ℂ) = ((c - a - b : ℝ) : ℂ) by push_cast; rfl,
      show (c : ℂ) - (b : ℂ) = ((c - b : ℝ) : ℂ) by push_cast; rfl,
      Gamma_ofReal c, Gamma_ofReal (c - a - b), Gamma_ofReal b, Gamma_ofReal (c - b)]
    push_cast; rfl
  refine ⟨heq, ?_⟩
  rw [heq, ofReal_re]
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos hc0) (Real.Gamma_pos_of_pos hcab))
    (mul_pos (Real.Gamma_pos_of_pos hb) (Real.Gamma_pos_of_pos hcb))

/-- Real-parameter partial-sum convergence of `coffeyJohnstonTermCut` on the full convergence
half-plane `-1 < c - 2 * a - b` (including `(-1, 0]`). -/
theorem tendsto_sum_coffeyJohnstonTermCut_real {a b c : ℝ} (hb : 0 < b) (hcb : 0 < c - b)
    (hcab : 0 < c - a - b) (hc2ab : -1 < c - 2 * a - b) :
    Tendsto
      (fun N : ℕ ↦
        ∑ n ∈ Finset.range N, (coffeyJohnstonTermCut (a : ℂ) (b : ℂ) (c : ℂ) n).re)
      atTop
      (𝓝 ((seriesFiveFour (a : ℂ) (b : ℂ) (c : ℂ) 1).re /
        (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re)) := by
  have hb' : 0 < (b : ℂ).re := by simpa using hb
  have hcb' : 0 < ((c : ℂ) - (b : ℂ)).re := by simpa [sub_re] using hcb
  have hcab' : 0 < ((c : ℂ) - (a : ℂ) - (b : ℂ)).re := by simpa [sub_re] using hcab
  have hc2ab' : -1 < ((c : ℂ) - 2 * (a : ℂ) - (b : ℂ)).re := by
    rw [show (c : ℂ) - 2 * (a : ℂ) - (b : ℂ) = ((c - 2 * a - b : ℝ) : ℂ) by push_cast; rfl,
      ofReal_re]
    exact hc2ab
  have hpre := coffeyJohnstonPrefactor_ofReal_pos_of_lt hb hcb hcab
  have hpre_ne : coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ) ≠ 0 := by
    intro h0; rw [h0, zero_re] at hpre; exact lt_irrefl _ hpre.2
  have ht := (tendsto_sum_coffeyJohnstonTermCut hb' hcb' hcab' hc2ab').const_mul
    (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ))⁻¹
  have ht_re := Complex.continuous_re.continuousAt.tendsto.comp ht
  have hlim_re :
      ((coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ))⁻¹ *
          seriesFiveFour (a : ℂ) (b : ℂ) (c : ℂ) 1).re =
        (seriesFiveFour (a : ℂ) (b : ℂ) (c : ℂ) 1).re /
          (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re := by
    have him : ((coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ))⁻¹).im = 0 := by
      rw [hpre.1, ← ofReal_inv, ofReal_im]
    have hre_inv : ((coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ))⁻¹).re =
        ((coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re)⁻¹ := by
      rw [hpre.1, ← ofReal_inv, ofReal_re, ofReal_re]
    rw [mul_re, him, zero_mul, sub_zero, hre_inv, inv_mul_eq_div]
  rw [hlim_re] at ht_re
  refine ht_re.congr fun N ↦ ?_
  dsimp only [Function.comp_def]
  rw [Finset.mul_sum, re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [inv_mul_cancel_left₀ hpre_ne]

/-- Real-valued conditional Coffey–Johnston identity (`Filter.limUnder` form) for
`seriesFiveFour a b c 1` on `-1 < c - 2 * a - b`. -/
theorem seriesFiveFour_one_eq_coffeyJohnston_lim_real {a b c : ℝ} (hb : 0 < b) (hcb : 0 < c - b)
    (hcab : 0 < c - a - b) (hc2ab : -1 < c - 2 * a - b) :
    (seriesFiveFour (a : ℂ) (b : ℂ) (c : ℂ) 1).re =
      (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re *
        Filter.limUnder atTop
          (fun N : ℕ ↦
            ∑ n ∈ Finset.range N, (coffeyJohnstonTermCut (a : ℂ) (b : ℂ) (c : ℂ) n).re) := by
  have hpre := coffeyJohnstonPrefactor_ofReal_pos_of_lt hb hcb hcab
  rw [(tendsto_sum_coffeyJohnstonTermCut_real hb hcb hcab hc2ab).limUnder_eq,
    mul_div_cancel₀ _ hpre.2.ne']

/-- Strict positivity of the conditional Coffey–Johnston limit for real `a ≥ 0`, `b > 0`,
`c - b > 0`, `c - a - b > 0`, and `-1 < c - 2 * a - b`. -/
theorem coffeyJohnston_lim_re_pos {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hcb : 0 < c - b)
    (hcab : 0 < c - a - b) (hc2ab : -1 < c - 2 * a - b) :
    0 < Filter.limUnder atTop
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (coffeyJohnstonTermCut (a : ℂ) (b : ℂ) (c : ℂ) n).re) := by
  have hc0 : 0 < c := by linarith
  have hpre := coffeyJohnstonPrefactor_ofReal_pos_of_lt hb hcb hcab
  have hprod :
      0 < (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re *
        Filter.limUnder atTop
          (fun N : ℕ ↦
            ∑ n ∈ Finset.range N, (coffeyJohnstonTermCut (a : ℂ) (b : ℂ) (c : ℂ) n).re) := by
    rw [← seriesFiveFour_one_eq_coffeyJohnston_lim_real hb hcb hcab hc2ab]
    exact lt_of_lt_of_le zero_lt_one (one_le_seriesFiveFour_one_re ha hb.le hc0 hcab)
  exact pos_of_mul_pos_right hprod hpre.2.le

end Papers.arxiv_2308_04165

end
