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

public import Papers.arxiv_2308_04165.Defs

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Euler Beta Integrals, Driver–Johnston, and Coffey–Johnston Identities for `arxiv-2308.04165`

Integral representations, positivity and Gamma upper bounds, and repaired Driver–Johnston /
Coffey–Johnston summation identities for `seriesFourThree a b c 1` (`₄F₃(1)`) and
`seriesFiveFour a b c 1` (`₅F₄(1)`).

## Main declarations

* `tendsto_tsum_mul_pow_nhdsLT_one`: radial Abel limit for absolutely summable series.
* `integrableOn_eulerHypergeometric_neg_one`,
  `ordinaryHypergeometric_neg_one_eq_gamma_mul_betaIntegral`: Euler integral for
  `₂F₁(a, b; c; -1)`.
* `integrableOn_eulerIntegral4F3`, `seriesFourThree_one_eq_eulerIntegral4F3`,
  `integrableOn_eulerIntegral5F4`, `seriesFiveFour_one_eq_eulerIntegral5F4`: Euler Beta integral
  representations at `z = 1`.
* `one_le_seriesFourThree_one_re`, `one_le_seriesFiveFour_one_re`, `eulerIntegral4F3_re_pos`,
  `eulerIntegral5F4_re_pos`, `eulerIntegral4F3_re_le_gamma`, `eulerIntegral5F4_re_le_gamma`:
  real-parameter positivity and Gamma upper bounds.
* `seriesFourThree_one_neg_natCast_eq_driverJohnston`: repaired terminating Driver–Johnston
  identity (`a = -N`).
* `summable_norm_coffeyJohnstonTerm`, `hasSum_coffeyJohnstonTerm`,
  `seriesFiveFour_one_eq_coffeyJohnston`, `seriesFiveFour_one_eq_coffeyJohnston_real`,
  `eulerIntegral5F4_re_eq_coffeyJohnston_real`, `coffeyJohnston_tsum_re_pos`: repaired
  Coffey–Johnston summation theorem under `0 < (c - 2 * a - b).re`.

## Source correspondence

* `main.tex` (`arXiv:2308.04165v1`, `2023-08-08`):
  - Section 2.1 (`L353-L363`, `inteq6`): Driver–Johnston summation formula (repaired in
    the terminating case `a = -N`).
  - Section 3.1 (`L844-L852`, Theorem 19 `chp5inteq6`): Coffey–Johnston summation formula (repaired
    with `0 < (c - 2 * a - b).re` for unconditional `tsum`; extended to `-1 < (c - 2 * a - b).re`
    in `CoffeyJohnstonConditional.lean`).

## Formalization notes

See `Papers/arxiv-2308.04165/README.md#formalization-notes` for compiled statement discrepancies on
`inteq6` (non-terminating series divergence) and `chp5inteq6` (omitted `Re(c - 2a - b) > -1`
convergence condition).
-/

public section

noncomputable section

namespace Papers.arxiv_2308_04165

open Complex Filter Finset MeasureTheory Metric Set Topology
open scoped Asymptotics ENNReal NNReal Nat

/-! ### 1. Radial Abel Limit and Euler Integral for `₂F₁(a, b; c; -1)` -/

section AbelAndGauss

private lemma ne_neg_natCast_of_re_pos {w : ℂ} (hw : 0 < w.re) (k : ℕ) : w ≠ -(k : ℂ) := by
  intro h
  have hre : w.re = -(k : ℝ) := by simpa using congrArg Complex.re h
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma add_natCast_ne_zero_of_re_pos {w : ℂ} (hw : 0 < w.re) (k : ℕ) :
    w + (k : ℂ) ≠ 0 := by
  intro h
  have hre : w.re + (k : ℝ) = 0 := by simpa using congrArg Complex.re h
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma gamma_ne_zero_of_re_pos {w : ℂ} (hw : 0 < w.re) : Gamma w ≠ 0 :=
  Gamma_ne_zero (ne_neg_natCast_of_re_pos hw)

private lemma neg_one_pow_mul_ringChoose_neg (a : ℂ) (n : ℕ) :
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

private lemma hasSum_one_sub_cpow_neg (a : ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℂ n).eval a / (n ! : ℂ) * w ^ n) ((1 - w) ^ (-a)) := by
  have hw_ball : -w ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, norm_neg]
    exact ENNReal.ofReal_lt_one.mpr hw
  have h := (one_add_cpow_hasFPowerSeriesOnBall_zero (a := -a)).hasSum hw_ball
  rw [zero_add, ← sub_eq_add_neg] at h
  refine h.congr_fun fun n ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  rw [neg_eq_neg_one_mul w, mul_pow, ← mul_assoc, mul_comm (Ring.choose (-a) n),
    neg_one_pow_mul_ringChoose_neg]

private lemma summable_norm_ascPochhammer_div_factorial_mul_pow (a : ℂ) {w : ℂ}
    (hw : ‖w‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(ascPochhammer ℂ n).eval a / (n ! : ℂ) * w ^ n‖) := by
  have hrad := TauCeti.one_le_radius_ordinaryHypergeometricSeries ℂ a (1 : ℂ) (1 : ℂ)
  have hmem : w ∈ Metric.eball (0 : ℂ)
      (ordinaryHypergeometricSeries ℂ a (1 : ℂ) (1 : ℂ)).radius :=
    Metric.eball_subset_eball hrad (by
      rw [Metric.mem_eball, edist_dist, dist_zero_right]; exact ENNReal.ofReal_lt_one.mpr hw)
  refine ((ordinaryHypergeometricSeries ℂ a (1 : ℂ) (1 : ℂ)).summable_norm_apply hmem).congr
    fun n ↦ ?_
  have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul, ascPochhammer_eval_one]
  congr 1; field_simp [hn_ne]

private lemma norm_one_add_cpow_le (a : ℂ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ‖(1 + (u : ℂ)) ^ (-a)‖ ≤ max 1 ((2 : ℝ) ^ (-a.re)) := by
  have hpos : (0 : ℝ) < 1 + u := by linarith
  rw [show (1 + (u : ℂ)) = ((1 + u : ℝ) : ℂ) by push_cast; rfl,
    norm_cpow_eq_rpow_re_of_pos hpos, neg_re]
  rcases le_total 0 (-a.re) with ha | ha
  · exact (Real.rpow_le_rpow hpos.le (by linarith) ha).trans (le_max_right _ _)
  · exact (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) ha).trans (le_max_left _ _)

private lemma ioo_mem_nhdsLT_one : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
  inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)) self_mem_nhdsWithin

private lemma integrableOn_real_beta {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntegrableOn (fun t : ℝ ↦ t ^ (u - 1) * (1 - t) ^ (v - 1)) (Set.Ioo (0 : ℝ) 1) volume :=
  (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff).mpr ⟨hu, hv⟩

private lemma continuousOn_one_add_ofReal_cpow (s : ℂ) :
    ContinuousOn (fun t : ℝ ↦ (1 + (t : ℂ)) ^ s) (Set.uIcc 0 1) := by
  refine continuousOn_of_forall_continuousAt fun t ht ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  refine ContinuousAt.cpow (by fun_prop) (by fun_prop) ?_
  rw [← ofReal_one, ← ofReal_add]
  exact ofReal_mem_slitPlane.mpr (by linarith [ht.1])

private lemma integrableOn_beta_mul_continuousOn {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re)
    {g : ℝ → ℂ} (hg : ContinuousOn g (Set.uIcc 0 1)) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (u - 1) * ((1 - t : ℝ) : ℂ) ^ (v - 1) * g t)
      (Set.Ioo (0 : ℝ) 1) volume := by
  have hint := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    ((betaIntegral_convergent hu hv).mul_continuousOn hg)
  exact hint.congr_fun (fun t _ ↦ by push_cast; rfl) measurableSet_Ioo

/-- **Radial Abel limit**: if `∑ ‖f n‖` converges, then `r ↦ ∑' n, f n * r ^ n` converges to
`∑' n, f n` as `r → 1⁻`. -/
theorem tendsto_tsum_mul_pow_nhdsLT_one {f : ℕ → ℂ} (hf : Summable (fun n : ℕ ↦ ‖f n‖)) :
    Tendsto (fun r : ℝ ↦ ∑' n : ℕ, f n * (r : ℂ) ^ n) (𝓝[<] 1) (𝓝 (∑' n : ℕ, f n)) := by
  refine tendsto_tsum_of_dominated_convergence hf (fun n ↦ ?_) ?_
  · have ht : Continuous (fun r : ℝ ↦ f n * (r : ℂ) ^ n) := by fun_prop
    simpa using (ht.tendsto 1).mono_left nhdsWithin_le_nhds
  · filter_upwards [ioo_mem_nhdsLT_one] with r hr n
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr.1.le hr.2.le)

/-- Integrability of `t ↦ t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 + t) ^ (-a)` on `(0, 1)` when
`0 < b.re` and `0 < (c - b).re`. -/
theorem integrableOn_eulerHypergeometric_neg_one (a : ℂ) {b c : ℂ} (hb : 0 < b.re)
    (hcb : 0 < (c - b).re) :
    IntegrableOn
      (fun t : ℝ ↦
        (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1) * (1 + (t : ℂ)) ^ (-a))
      (Set.Ioo (0 : ℝ) 1) volume :=
  integrableOn_beta_mul_continuousOn hb hcb (continuousOn_one_add_ofReal_cpow (-a))

/-- **Euler integral representation for `₂F₁(a, b; c; -1)`** under `0 < b.re`, `0 < (c - b).re`,
and `0 < (c - a - b).re`. -/
theorem ordinaryHypergeometric_neg_one_eq_gamma_mul_betaIntegral {a b c : ℂ}
    (hb : 0 < b.re) (hcb : 0 < (c - b).re) (hcab : 0 < (c - a - b).re) :
    ordinaryHypergeometric a b c (-1) =
      (Gamma c / (Gamma b * Gamma (c - b))) *
        ∫ t in Set.Ioo (0 : ℝ) 1,
          (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1) * (1 + (t : ℂ)) ^ (-a) := by
  have hc_re : 0 < c.re := by linarith [sub_re c b]
  have hsum_abs :
      Summable (fun n : ℕ ↦ ‖ordinaryHypergeometricCoefficient a b c n * (-1 : ℂ) ^ n‖) := by
    simpa [norm_mul, norm_pow] using
      summable_norm_ordinaryHypergeometricCoefficient (add_natCast_ne_zero_of_re_pos hc_re) hcab
  have h_lhs : Tendsto (fun r : ℝ ↦ ordinaryHypergeometric a b c ((-r : ℝ) : ℂ)) (𝓝[<] 1)
      (𝓝 (ordinaryHypergeometric a b c (-1))) := by
    have heq : (fun r : ℝ ↦ ordinaryHypergeometric a b c ((-r : ℝ) : ℂ)) =
        fun r : ℝ ↦
          ∑' n : ℕ, (ordinaryHypergeometricCoefficient a b c n * (-1 : ℂ) ^ n) * (r : ℂ) ^ n := by
      ext r
      rw [ordinaryHypergeometric_eq_tsum]
      refine tsum_congr fun n ↦ ?_
      rw [smul_eq_mul, ofReal_neg, neg_eq_neg_one_mul (r : ℂ), mul_pow]; ring
    rw [heq, ordinaryHypergeometric_eq_tsum]
    simpa [smul_eq_mul] using tendsto_tsum_mul_pow_nhdsLT_one hsum_abs
  let F : ℝ → ℝ → ℂ := fun r t ↦
    (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1) *
      (1 - (t : ℂ) * ((-r : ℝ) : ℂ)) ^ (-a)
  let bound : ℝ → ℝ := fun t ↦
    max 1 ((2 : ℝ) ^ (-a.re)) * (t ^ (b.re - 1) * (1 - t) ^ ((c - b).re - 1))
  have hF_int : Tendsto (fun r : ℝ ↦ ∫ t in Set.Ioo (0 : ℝ) 1, F r t) (𝓝[<] 1)
      (𝓝 (∫ t in Set.Ioo (0 : ℝ) 1,
        (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1) * (1 + (t : ℂ)) ^ (-a))) := by
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ ?_ ?_
    · filter_upwards [ioo_mem_nhdsLT_one] with r hr
      have hr_norm : ‖((-r : ℝ) : ℂ)‖ < 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hr.1]; exact hr.2
      exact (integrableOn_eulerHypergeometricIntegrand hr_norm hb hcb).aestronglyMeasurable
    · filter_upwards [ioo_mem_nhdsLT_one] with r hr
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      have hsub : 1 - (t : ℂ) * ((-r : ℝ) : ℂ) = 1 + ((r * t : ℝ) : ℂ) := by push_cast; ring
      have hcp := norm_one_add_cpow_le a (mul_nonneg hr.1.le ht.1.le)
        ((mul_le_of_le_one_left ht.1.le hr.2.le).trans ht.2.le)
      dsimp only [F, bound]
      rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos ht.1,
        norm_cpow_eq_rpow_re_of_pos h1t, hsub, mul_comm (max 1 ((2 : ℝ) ^ (-a.re)))]
      exact mul_le_mul_of_nonneg_left hcp
        (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg h1t.le _))
    · exact (integrableOn_real_beta hb hcb).const_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hcont : ContinuousAt (fun r : ℝ ↦ (1 - (t : ℂ) * ((-r : ℝ) : ℂ)) ^ (-a)) 1 := by
        refine ContinuousAt.cpow (by fun_prop) (by fun_prop) ?_
        rw [show 1 - (t : ℂ) * ((-(1 : ℝ) : ℝ) : ℂ) = ((1 + t : ℝ) : ℂ) by push_cast; ring]
        exact ofReal_mem_slitPlane.mpr (by linarith [ht.1])
      exact tendsto_const_nhds.mul (by simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds)
  have h_rhs : Tendsto (fun r : ℝ ↦ ordinaryHypergeometric a b c ((-r : ℝ) : ℂ)) (𝓝[<] 1)
      (𝓝 ((Gamma c / (Gamma b * Gamma (c - b))) * ∫ t in Set.Ioo (0 : ℝ) 1,
        (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1) * (1 + (t : ℂ)) ^ (-a))) := by
    refine (hF_int.const_mul (Gamma c / (Gamma b * Gamma (c - b)))).congr' ?_
    filter_upwards [ioo_mem_nhdsLT_one] with r hr
    have hr_norm : ‖((-r : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hr.1]; exact hr.2
    exact (ordinaryHypergeometric_eq_gamma_mul_betaIntegral hr_norm hb hcb).symm
  exact tendsto_nhds_unique h_lhs h_rhs

end AbelAndGauss

/-! ### 2. Euler Beta Integral Representations for `seriesFourThree` and `seriesFiveFour` -/

section EulerBetaRepresentations

private lemma tsum_pochhammer_mul_pow_eq_gamma_mul_integral {k : ℕ} (hk : 1 ≤ k) (a : ℂ)
    {b c : ℂ} (hb : 0 < b.re) (hcb : 0 < (c - b).re) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' n : ℕ, ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ (k * n)).eval b) /
        ((n ! : ℂ) * (ascPochhammer ℂ (k * n)).eval c) * ((r : ℂ) ^ k) ^ n) =
      (Gamma c / (Gamma b * Gamma (c - b))) *
        ∫ t in Set.Ioo (0 : ℝ) 1,
          (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1) *
            (1 - ((r * t : ℝ) : ℂ) ^ k) ^ (-a) := by
  have hc_re : 0 < c.re := by linarith [sub_re c b]
  have hB_ne : betaIntegral b (c - b) ≠ 0 := by
    rw [betaIntegral_eq_Gamma_mul_div b (c - b) hb hcb, show b + (c - b) = c by ring]
    exact div_ne_zero
      (mul_ne_zero (gamma_ne_zero_of_re_pos hb) (gamma_ne_zero_of_re_pos hcb))
      (gamma_ne_zero_of_re_pos hc_re)
  let F : ℕ → ℝ → ℂ := fun n t ↦
    ((ascPochhammer ℂ n).eval a / (n ! : ℂ) * ((r : ℂ) ^ k) ^ n) *
      ((t : ℂ) ^ (b + ((k * n : ℕ) : ℂ) - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1))
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    intro n
    have hbn : 0 < (b + ((k * n : ℕ) : ℂ)).re := by
      rw [add_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) (k * n)]
    exact (integrableOn_beta_mul_continuousOn hbn hcb
        (continuousOn_const (c := (ascPochhammer ℂ n).eval a / (n ! : ℂ) *
          ((r : ℂ) ^ k) ^ n))).congr_fun
      (fun t _ ↦ by dsimp only [F]; ring) measurableSet_Ioo
  have hrk_norm : ‖(r : ℂ) ^ k‖ < 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
    exact pow_lt_one₀ hr0 hr1 (by omega)
  have hF_sum : Summable (fun n : ℕ ↦ ∫ t in Set.Ioo (0 : ℝ) 1, ‖F n t‖) := by
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_)
      ((summable_norm_ascPochhammer_div_factorial_mul_pow a hrk_norm).mul_right
        (∫ t in Set.Ioo (0 : ℝ) 1, t ^ (b.re - 1) * (1 - t) ^ ((c - b).re - 1)))
    have hnorm_le : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        ‖F n t‖ ≤ ‖(ascPochhammer ℂ n).eval a / (n ! : ℂ) * ((r : ℂ) ^ k) ^ n‖ *
          (t ^ (b.re - 1) * (1 - t) ^ ((c - b).re - 1)) := by
      intro t ht
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      simp only [F, norm_mul, norm_cpow_eq_rpow_re_of_pos ht.1, norm_cpow_eq_rpow_re_of_pos h1t,
        sub_re, add_re, natCast_re, one_re]
      have ht_pow : t ^ (b.re + ((k * n : ℕ) : ℝ) - 1) ≤ t ^ (b.re - 1) := by
        rw [show b.re + ((k * n : ℕ) : ℝ) - 1 = (b.re - 1) + ((k * n : ℕ) : ℝ) by ring,
          Real.rpow_add ht.1, Real.rpow_natCast]
        exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1.le _) (pow_le_one₀ ht.1.le ht.2.le)
      have h1t_nn : 0 ≤ (1 - t) ^ ((c - b).re - 1) := Real.rpow_nonneg h1t.le _
      gcongr
    calc ∫ t in Set.Ioo (0 : ℝ) 1, ‖F n t‖
        ≤ ∫ t in Set.Ioo (0 : ℝ) 1,
            ‖(ascPochhammer ℂ n).eval a / (n ! : ℂ) * ((r : ℂ) ^ k) ^ n‖ *
              (t ^ (b.re - 1) * (1 - t) ^ ((c - b).re - 1)) :=
          setIntegral_mono_on (hF_int n).norm ((integrableOn_real_beta hb hcb).const_mul _)
            measurableSet_Ioo hnorm_le
      _ = ‖(ascPochhammer ℂ n).eval a / (n ! : ℂ) * ((r : ℂ) ^ k) ^ n‖ *
            ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (b.re - 1) * (1 - t) ^ ((c - b).re - 1) :=
          integral_const_mul _ _
  have htsum_int := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hpointwise : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (∑' n : ℕ, F n t) =
        (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1) *
          (1 - ((r * t : ℝ) : ℂ) ^ k) ^ (-a) := by
    intro t ht
    have hrt_norm : ‖((r * t : ℝ) : ℂ) ^ k‖ < 1 := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr0 ht.1.le)]
      exact pow_lt_one₀ (mul_nonneg hr0 ht.1.le)
        ((mul_le_of_le_one_right hr0 ht.2.le).trans_lt hr1) (by omega)
    have hs := (hasSum_one_sub_cpow_neg a hrt_norm).mul_left
      ((t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1))
    refine (hs.congr_fun fun n ↦ ?_).tsum_eq
    have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
    have hcpow : (t : ℂ) ^ (b - 1) * (t : ℂ) ^ (k * n) =
        (t : ℂ) ^ (b + ((k * n : ℕ) : ℂ) - 1) := by
      rw [← cpow_natCast (t : ℂ) (k * n), ← cpow_add _ _ ht_ne]; congr 1; push_cast; ring
    dsimp only [F]
    rw [ofReal_mul, mul_pow, mul_pow, ← pow_mul (t : ℂ) k n, ← hcpow]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hpointwise] at htsum_int
  have hmain : HasSum (fun n : ℕ ↦
      ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ (k * n)).eval b) /
        ((n ! : ℂ) * (ascPochhammer ℂ (k * n)).eval c) * ((r : ℂ) ^ k) ^ n)
      ((Gamma c / (Gamma b * Gamma (c - b))) *
        ∫ t in Set.Ioo (0 : ℝ) 1,
          (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1) *
            (1 - ((r * t : ℝ) : ℂ) ^ k) ^ (-a)) := by
    refine (htsum_int.mul_left (Gamma c / (Gamma b * Gamma (c - b)))).congr_fun fun n ↦ ?_
    have hFn_int : (∫ t in Set.Ioo (0 : ℝ) 1, F n t) =
        ((ascPochhammer ℂ n).eval a / (n ! : ℂ) * ((r : ℂ) ^ k) ^ n) *
          betaIntegral (b + ((k * n : ℕ) : ℂ)) (c - b) := by
      dsimp only [F]
      rw [integral_const_mul]
      congr 1
      rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by push_cast; rfl
    have hpc : (ascPochhammer ℂ (k * n)).eval c ≠ 0 := by
      rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨j, _, hj⟩
      exact add_natCast_ne_zero_of_re_pos hc_re j (by linear_combination hj)
    have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [hFn_int, betaIntegral_add_nat_left hb hcb (k * n),
      betaIntegral_eq_Gamma_mul_div b (c - b) hb hcb, show b + (c - b) = c by ring]
    have hGb_ne := gamma_ne_zero_of_re_pos hb
    have hGcb_ne := gamma_ne_zero_of_re_pos hcb
    have hGc_ne := gamma_ne_zero_of_re_pos hc_re
    field_simp [hB_ne, hpc, hn_ne, hGb_ne, hGcb_ne, hGc_ne]
  exact hmain.tsum_eq

private lemma tendsto_euler_kernel_integral_nhdsLT_one {k : ℕ} (hk : 1 ≤ k) (a : ℂ)
    {b c : ℂ} (hb : 0 < b.re) (hcb : 0 < (c - b).re) (hcab : 0 < (c - a - b).re) :
    Tendsto
      (fun r : ℝ ↦ ∫ t in Set.Ioo (0 : ℝ) 1,
        (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1) *
          (1 - ((r * t : ℝ) : ℂ) ^ k) ^ (-a))
      (𝓝[<] 1)
      (𝓝 (∫ t in Set.Ioo (0 : ℝ) 1,
        (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1) * (1 - (t : ℂ) ^ k) ^ (-a))) := by
  let F : ℝ → ℝ → ℂ := fun r t ↦
    (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1) *
      (1 - ((r * t : ℝ) : ℂ) ^ k) ^ (-a)
  let bound : ℝ → ℝ := fun t ↦
    t ^ (b.re - 1) * (1 - t) ^ ((c - b).re - 1) +
      t ^ (b.re - 1) * (1 - t) ^ ((c - a - b).re - 1)
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ ?_ ?_
  · filter_upwards [ioo_mem_nhdsLT_one] with r hr
    have hcont : ContinuousOn (fun t : ℝ ↦ (1 - ((r * t : ℝ) : ℂ) ^ k) ^ (-a))
        (Set.uIcc 0 1) := by
      refine continuousOn_of_forall_continuousAt fun t ht ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      refine ContinuousAt.cpow (by fun_prop) (by fun_prop) ?_
      have hpos : (0 : ℝ) < 1 - (r * t) ^ k := sub_pos.mpr (pow_lt_one₀
        (mul_nonneg hr.1.le ht.1) ((mul_le_of_le_one_right hr.1.le ht.2).trans_lt hr.2)
        (by omega))
      rw [show 1 - ((r * t : ℝ) : ℂ) ^ k = ((1 - (r * t) ^ k : ℝ) : ℂ) by push_cast; rfl]
      exact ofReal_mem_slitPlane.mpr hpos
    exact (integrableOn_beta_mul_continuousOn hb hcb hcont).aestronglyMeasurable
  · filter_upwards [ioo_mem_nhdsLT_one] with r hr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hrt0 : 0 ≤ r * t := mul_nonneg hr.1.le ht.1.le
    have hrt1 : r * t < 1 := (mul_le_of_le_one_right hr.1.le ht.2.le).trans_lt hr.2
    have hrt_le : (r * t) ^ k ≤ t :=
      (pow_le_of_le_one hrt0 hrt1.le (by omega : k ≠ 0)).trans
        (mul_le_of_le_one_left ht.1.le hr.2.le)
    have hsub_pos : (0 : ℝ) < 1 - (r * t) ^ k := sub_pos.mpr (pow_lt_one₀ hrt0 hrt1 (by omega))
    have hcp : (1 - (r * t) ^ k) ^ (-a.re) ≤ 1 + (1 - t) ^ (-a.re) := by
      rcases le_total 0 (-a.re) with ha | ha
      · exact (Real.rpow_le_one hsub_pos.le (sub_le_self 1 (pow_nonneg hrt0 k)) ha).trans
          (le_add_of_nonneg_right (Real.rpow_nonneg h1t.le _))
      · exact (Real.rpow_le_rpow_of_nonpos h1t (by linarith) ha).trans
          (le_add_of_nonneg_left zero_le_one)
    have hcp_norm : ‖(1 - ((r * t : ℝ) : ℂ) ^ k) ^ (-a)‖ = (1 - (r * t) ^ k) ^ (-a.re) := by
      rw [show 1 - ((r * t : ℝ) : ℂ) ^ k = ((1 - (r * t) ^ k : ℝ) : ℂ) by push_cast; rfl,
        norm_cpow_eq_rpow_re_of_pos hsub_pos, neg_re]
    have hre_exp : ((c - b).re - 1) + (-a.re) = (c - a - b).re - 1 := by
      simp only [sub_re]; ring
    dsimp only [F, bound]
    rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos ht.1,
      norm_cpow_eq_rpow_re_of_pos h1t, hcp_norm]
    calc t ^ (b.re - 1) * (1 - t) ^ ((c - b).re - 1) * (1 - (r * t) ^ k) ^ (-a.re)
        ≤ t ^ (b.re - 1) * (1 - t) ^ ((c - b).re - 1) * (1 + (1 - t) ^ (-a.re)) :=
          mul_le_mul_of_nonneg_left hcp
            (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg h1t.le _))
      _ = t ^ (b.re - 1) * (1 - t) ^ ((c - b).re - 1) +
            t ^ (b.re - 1) * (1 - t) ^ ((c - a - b).re - 1) := by
          rw [mul_add, mul_one, mul_assoc (t ^ (b.re - 1)), ← Real.rpow_add h1t, hre_exp]
  · exact (integrableOn_real_beta hb hcb).add (integrableOn_real_beta hb hcab)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hcont : ContinuousAt (fun r : ℝ ↦ (1 - ((r * t : ℝ) : ℂ) ^ k) ^ (-a)) 1 := by
      have hbase : ContinuousAt (fun r : ℝ ↦ 1 - ((r * t : ℝ) : ℂ) ^ k) 1 := by
        rw [show (fun r : ℝ ↦ 1 - ((r * t : ℝ) : ℂ) ^ k) =
            fun r : ℝ ↦ 1 - ((r : ℂ) * (t : ℂ)) ^ k by ext r; push_cast; rfl]
        exact continuousAt_const.sub ((continuous_ofReal.mul continuous_const).pow k).continuousAt
      refine hbase.cpow continuousAt_const ?_
      have hpos : (0 : ℝ) < 1 - t ^ k := sub_pos.mpr (pow_lt_one₀ ht.1.le ht.2 (by omega))
      rw [show 1 - (((1 : ℝ) * t : ℝ) : ℂ) ^ k = ((1 - t ^ k : ℝ) : ℂ) by push_cast; ring]
      exact ofReal_mem_slitPlane.mpr hpos
    exact tendsto_const_nhds.mul (by simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds)

private lemma tsum_pochhammer_mul_one_eq_gamma_mul_integral {k : ℕ} (hk : 1 ≤ k) {a b c : ℂ}
    (hb : 0 < b.re) (hcb : 0 < (c - b).re) (hcab : 0 < (c - a - b).re) :
    (∑' n : ℕ, ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ (k * n)).eval b) /
        ((n ! : ℂ) * (ascPochhammer ℂ (k * n)).eval c)) =
      (Gamma c / (Gamma b * Gamma (c - b))) *
        ∫ t in Set.Ioo (0 : ℝ) 1,
          (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1) * (1 - (t : ℂ) ^ k) ^ (-a) := by
  have hc_re : 0 < c.re := by linarith [sub_re c b]
  have hsum_abs : Summable (fun n : ℕ ↦
      ‖((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ (k * n)).eval b) /
        ((n ! : ℂ) * (ascPochhammer ℂ (k * n)).eval c)‖) := by
    simpa using Complex.summable_norm_rpow_mul_ascPochhammer_mul_div (k := k) hk (m := 0)
      (add_natCast_ne_zero_of_re_pos hc_re) hcab
  have hr_pow : Tendsto (fun r : ℝ ↦ r ^ k) (𝓝[<] 1) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using ((continuous_pow k : Continuous (fun r : ℝ ↦ r ^ k)).tendsto 1).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [ioo_mem_nhdsLT_one] with r hr
      exact pow_lt_one₀ hr.1.le hr.2 (by omega)
  have h_lhs : Tendsto (fun r : ℝ ↦ ∑' n : ℕ,
      ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ (k * n)).eval b) /
        ((n ! : ℂ) * (ascPochhammer ℂ (k * n)).eval c) * ((r ^ k : ℝ) : ℂ) ^ n) (𝓝[<] 1)
      (𝓝 (∑' n : ℕ, ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ (k * n)).eval b) /
        ((n ! : ℂ) * (ascPochhammer ℂ (k * n)).eval c))) :=
    (tendsto_tsum_mul_pow_nhdsLT_one hsum_abs).comp hr_pow
  have h_rhs : Tendsto (fun r : ℝ ↦ ∑' n : ℕ,
      ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ (k * n)).eval b) /
        ((n ! : ℂ) * (ascPochhammer ℂ (k * n)).eval c) * ((r ^ k : ℝ) : ℂ) ^ n) (𝓝[<] 1)
      (𝓝 ((Gamma c / (Gamma b * Gamma (c - b))) * ∫ t in Set.Ioo (0 : ℝ) 1,
        (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1) * (1 - (t : ℂ) ^ k) ^ (-a))) := by
    refine ((tendsto_euler_kernel_integral_nhdsLT_one hk a hb hcb hcab).const_mul _).congr' ?_
    filter_upwards [ioo_mem_nhdsLT_one] with r hr
    rw [ofReal_pow]
    exact (tsum_pochhammer_mul_pow_eq_gamma_mul_integral hk a hb hcb hr.1.le hr.2).symm
  exact tendsto_nhds_unique h_lhs h_rhs

/-- Integrability of the `eulerIntegral4F3` integrand on `(0, 1)` when `0 < b.re` and
`0 < (c - a - b).re`. -/
theorem integrableOn_eulerIntegral4F3 (a : ℂ) {b c : ℂ} (hb : 0 < b.re)
    (hcab : 0 < (c - a - b).re) :
    IntegrableOn
      (fun t : ℝ ↦
        (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - a - b - 1) *
          (1 + (t : ℂ) + (t : ℂ) ^ 2) ^ (-a))
      (Set.Ioo (0 : ℝ) 1) volume := by
  refine integrableOn_beta_mul_continuousOn hb hcab ?_
  refine continuousOn_of_forall_continuousAt fun t ht ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  refine ContinuousAt.cpow (by fun_prop) (by fun_prop) ?_
  rw [show 1 + (t : ℂ) + (t : ℂ) ^ 2 = ((1 + t + t ^ 2 : ℝ) : ℂ) by push_cast; rfl]
  exact ofReal_mem_slitPlane.mpr (by nlinarith [ht.1])

/-- **Euler Beta integral representation for `seriesFourThree a b c 1`** under `0 < b.re`,
`0 < (c - b).re`, and `0 < (c - a - b).re`. -/
theorem seriesFourThree_one_eq_eulerIntegral4F3 {a b c : ℂ} (hb : 0 < b.re)
    (hcb : 0 < (c - b).re) (hcab : 0 < (c - a - b).re) :
    seriesFourThree a b c 1 = eulerIntegral4F3 a b c := by
  rw [seriesFourThree_eq_tsum]
  simp only [one_pow, mul_one]
  rw [tsum_pochhammer_mul_one_eq_gamma_mul_integral (k := 3) (by norm_num) hb hcb hcab,
    eulerIntegral4F3_eq]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
  have hq : 0 ≤ 1 + t + t ^ 2 := by nlinarith [ht.1]
  have h1t_ne : ((1 - t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sub_pos.mpr ht.2).ne'
  rw [show 1 - (t : ℂ) ^ 3 = (((1 - t) * (1 + t + t ^ 2) : ℝ) : ℂ) by push_cast; ring,
    ofReal_mul, mul_cpow_ofReal_nonneg h1t hq, ← mul_assoc,
    mul_assoc ((t : ℂ) ^ (b - 1)), ← cpow_add _ _ h1t_ne]
  congr 2
  · congr 1; ring
  · push_cast; ring

/-- Integrability of the `eulerIntegral5F4` integrand on `(0, 1)` when `0 < b.re` and
`0 < (c - a - b).re`. -/
theorem integrableOn_eulerIntegral5F4 (a : ℂ) {b c : ℂ} (hb : 0 < b.re)
    (hcab : 0 < (c - a - b).re) :
    IntegrableOn
      (fun t : ℝ ↦
        (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - a - b - 1) *
          (1 + (t : ℂ)) ^ (-a) * (1 + (t : ℂ) ^ 2) ^ (-a))
      (Set.Ioo (0 : ℝ) 1) volume := by
  have hcont2 : ContinuousOn (fun t : ℝ ↦ (1 + (t : ℂ) ^ 2) ^ (-a)) (Set.uIcc 0 1) := by
    refine continuousOn_of_forall_continuousAt fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    refine ContinuousAt.cpow (by fun_prop) (by fun_prop) ?_
    rw [show 1 + (t : ℂ) ^ 2 = ((1 + t ^ 2 : ℝ) : ℂ) by push_cast; rfl]
    exact ofReal_mem_slitPlane.mpr (by positivity)
  exact (integrableOn_beta_mul_continuousOn hb hcab
    ((continuousOn_one_add_ofReal_cpow (-a)).mul hcont2)).congr_fun
    (fun t _ ↦ by dsimp only [Pi.mul_apply]; ring) measurableSet_Ioo

/-- **Euler Beta integral representation for `seriesFiveFour a b c 1`** under `0 < b.re`,
`0 < (c - b).re`, and `0 < (c - a - b).re`. -/
theorem seriesFiveFour_one_eq_eulerIntegral5F4 {a b c : ℂ} (hb : 0 < b.re)
    (hcb : 0 < (c - b).re) (hcab : 0 < (c - a - b).re) :
    seriesFiveFour a b c 1 = eulerIntegral5F4 a b c := by
  rw [seriesFiveFour_eq_tsum]
  simp only [one_pow, mul_one]
  rw [tsum_pochhammer_mul_one_eq_gamma_mul_integral (k := 4) (by norm_num) hb hcb hcab,
    eulerIntegral5F4_eq]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
  have h1pt : 0 ≤ 1 + t := by linarith [ht.1]
  have h1t2 : 0 ≤ 1 + t ^ 2 := by positivity
  have h1t_ne : ((1 - t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sub_pos.mpr ht.2).ne'
  rw [show 1 - (t : ℂ) ^ 4 = (((1 - t) * ((1 + t) * (1 + t ^ 2)) : ℝ) : ℂ) by push_cast; ring,
    ofReal_mul, mul_cpow_ofReal_nonneg h1t (mul_nonneg h1pt h1t2),
    ofReal_mul, mul_cpow_ofReal_nonneg h1pt h1t2,
    ← mul_assoc, ← mul_assoc, mul_assoc ((t : ℂ) ^ (b - 1)), ← cpow_add _ _ h1t_ne]
  congr 3
  · congr 1; ring
  · push_cast; ring
  · push_cast; ring

end EulerBetaRepresentations

/-! ### 3. Real-Parameter Positivity and Gamma Upper Bounds -/

section RealBounds

private lemma ofReal_ascPochhammer_eval (n : ℕ) (x : ℝ) :
    (((ascPochhammer ℝ n).eval x : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (x : ℂ) := by
  induction n with
  | zero => simp
  | succ k ih => simp [ascPochhammer_succ_eval, ih]

private lemma re_tsum_ofReal {f : ℕ → ℝ} (hf : Summable f) :
    (∑' n : ℕ, (f n : ℂ)).re = ∑' n : ℕ, f n := by
  have h : ((∑' n : ℕ, f n : ℝ) : ℂ) = ∑' n : ℕ, (f n : ℂ) := Complex.ofRealCLM.map_tsum hf
  rw [← h, Complex.ofReal_re]

private lemma one_le_pochhammer_series_re {k : ℕ} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 < c)
    (hsum : Summable (fun n : ℕ ↦
      ((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ (k * n)).eval b) /
        ((n ! : ℝ) * (ascPochhammer ℝ (k * n)).eval c))) :
    1 ≤ (∑' n : ℕ, ((ascPochhammer ℂ n).eval (a : ℂ) *
        (ascPochhammer ℂ (k * n)).eval (b : ℂ)) /
      ((n ! : ℂ) * (ascPochhammer ℂ (k * n)).eval (c : ℂ)) * 1 ^ n).re := by
  let f : ℕ → ℝ := fun n ↦
    ((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ (k * n)).eval b) /
      ((n ! : ℝ) * (ascPochhammer ℝ (k * n)).eval c)
  have hcast : (fun n : ℕ ↦ ((ascPochhammer ℂ n).eval (a : ℂ) *
        (ascPochhammer ℂ (k * n)).eval (b : ℂ)) /
      ((n ! : ℂ) * (ascPochhammer ℂ (k * n)).eval (c : ℂ)) * (1 : ℂ) ^ n) =
      fun n ↦ (f n : ℂ) := by
    ext n; simp only [f, one_pow, mul_one, ← ofReal_ascPochhammer_eval]; push_cast; rfl
  rw [hcast, re_tsum_ofReal hsum]
  exact (show f 0 = 1 by simp [f]) ▸ hsum.le_tsum 0 fun n _ ↦
    div_nonneg (mul_nonneg (Complex.ascPochhammer_eval_nonneg_of_nonneg n ha)
        (Complex.ascPochhammer_eval_nonneg_of_nonneg (k * n) hb))
      (mul_nonneg (Nat.cast_nonneg _) (Complex.ascPochhammer_eval_pos_of_pos (k * n) hc).le)

/-- For real `a ≥ 0`, `b ≥ 0`, `c > 0`, `c - a - b > 0`, `1 ≤ (seriesFourThree a b c 1).re`. -/
theorem one_le_seriesFourThree_one_re {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (hcab : 0 < c - a - b) :
    1 ≤ (seriesFourThree (a : ℂ) (b : ℂ) (c : ℂ) 1).re := by
  rw [seriesFourThree_eq_tsum]
  have hsum := Complex.summable_generalizedCoeff_four_three_one_real hc hcab
  simp_rw [Hypergeometric.generalizedCoeff_four_three_mul_three, one_pow, mul_one] at hsum
  exact one_le_pochhammer_series_re ha hb hc hsum

/-- For real `a ≥ 0`, `b ≥ 0`, `c > 0`, `c - a - b > 0`, `1 ≤ (seriesFiveFour a b c 1).re`. -/
theorem one_le_seriesFiveFour_one_re {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (hcab : 0 < c - a - b) :
    1 ≤ (seriesFiveFour (a : ℂ) (b : ℂ) (c : ℂ) 1).re := by
  rw [seriesFiveFour_eq_tsum]
  have hsum := Complex.summable_generalizedCoeff_five_four_one_real hc hcab
  simp_rw [Hypergeometric.generalizedCoeff_five_four_mul_four, one_pow, mul_one] at hsum
  exact one_le_pochhammer_series_re ha hb hc hsum

private lemma re_gamma_prefactor_mul_real_integral {b c : ℝ} {g : ℝ → ℝ} :
    ((Gamma (c : ℂ) / (Gamma (b : ℂ) * Gamma ((c - b : ℝ) : ℂ))) *
        ∫ t in Set.Ioo (0 : ℝ) 1, (g t : ℂ)).re =
      (Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b))) *
        ∫ t in Set.Ioo (0 : ℝ) 1, g t := by
  have hint_c : (∫ t in Set.Ioo (0 : ℝ) 1, (g t : ℂ)) =
      ((∫ t in Set.Ioo (0 : ℝ) 1, g t : ℝ) : ℂ) :=
    integral_ofReal (𝕜 := ℂ) (f := g) (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
  have hgamma : Gamma (c : ℂ) / (Gamma (b : ℂ) * Gamma ((c - b : ℝ) : ℂ)) =
      ((Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b)) : ℝ) : ℂ) := by
    rw [Gamma_ofReal c, Gamma_ofReal b, Gamma_ofReal (c - b)]; push_cast; rfl
  rw [hint_c, hgamma, ← ofReal_mul, ofReal_re]

private lemma euler4F3_integrand_ofReal (a b c : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ((t ^ (b - 1) * (1 - t) ^ (c - a - b - 1) * (1 + t + t ^ 2) ^ (-a) : ℝ) : ℂ) =
      (t : ℂ) ^ ((b : ℂ) - 1) * ((1 - t : ℝ) : ℂ) ^ ((c : ℂ) - (a : ℂ) - (b : ℂ) - 1) *
        (1 + (t : ℂ) + (t : ℂ) ^ 2) ^ (-(a : ℂ)) := by
  rw [ofReal_mul, ofReal_mul, ofReal_cpow ht.1.le, ofReal_cpow (sub_pos.mpr ht.2).le,
    ofReal_cpow (by nlinarith [ht.1] : (0 : ℝ) ≤ 1 + t + t ^ 2)]
  push_cast; rfl

private lemma euler5F4_integrand_ofReal (a b c : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ((t ^ (b - 1) * (1 - t) ^ (c - a - b - 1) * (1 + t) ^ (-a) *
        (1 + t ^ 2) ^ (-a) : ℝ) : ℂ) =
      (t : ℂ) ^ ((b : ℂ) - 1) * ((1 - t : ℝ) : ℂ) ^ ((c : ℂ) - (a : ℂ) - (b : ℂ) - 1) *
        (1 + (t : ℂ)) ^ (-(a : ℂ)) * (1 + (t : ℂ) ^ 2) ^ (-(a : ℂ)) := by
  rw [ofReal_mul, ofReal_mul, ofReal_mul, ofReal_cpow ht.1.le,
    ofReal_cpow (sub_pos.mpr ht.2).le, ofReal_cpow (by linarith [ht.1] : (0 : ℝ) ≤ 1 + t),
    ofReal_cpow (by positivity : (0 : ℝ) ≤ 1 + t ^ 2)]
  push_cast; rfl

private lemma integrableOn_eulerIntegral4F3_real (a : ℝ) {b c : ℝ} (hb : 0 < b)
    (hcab : 0 < c - a - b) :
    IntegrableOn
      (fun t : ℝ ↦ t ^ (b - 1) * (1 - t) ^ (c - a - b - 1) * (1 + t + t ^ 2) ^ (-a))
      (Set.Ioo (0 : ℝ) 1) volume := by
  refine ((integrableOn_eulerIntegral4F3 (a : ℂ) (b := (b : ℂ)) (c := (c : ℂ))
    (by simpa using hb) (by simpa [sub_re] using hcab)).re).congr_fun
    (fun t ht ↦ ?_) measurableSet_Ioo
  dsimp only
  rw [RCLike.re_to_complex, ← euler4F3_integrand_ofReal a b c ht, ofReal_re]

private lemma integrableOn_eulerIntegral5F4_real (a : ℝ) {b c : ℝ} (hb : 0 < b)
    (hcab : 0 < c - a - b) :
    IntegrableOn
      (fun t : ℝ ↦ t ^ (b - 1) * (1 - t) ^ (c - a - b - 1) * (1 + t) ^ (-a) * (1 + t ^ 2) ^ (-a))
      (Set.Ioo (0 : ℝ) 1) volume := by
  refine ((integrableOn_eulerIntegral5F4 (a : ℂ) (b := (b : ℂ)) (c := (c : ℂ))
    (by simpa using hb) (by simpa [sub_re] using hcab)).re).congr_fun
    (fun t ht ↦ ?_) measurableSet_Ioo
  dsimp only
  rw [RCLike.re_to_complex, ← euler5F4_integrand_ofReal a b c ht, ofReal_re]

private lemma eulerIntegral4F3_re_eq (a b c : ℝ) :
    (eulerIntegral4F3 (a : ℂ) (b : ℂ) (c : ℂ)).re =
      (Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b))) *
        ∫ t in Set.Ioo (0 : ℝ) 1,
          t ^ (b - 1) * (1 - t) ^ (c - a - b - 1) * (1 + t + t ^ 2) ^ (-a) := by
  rw [eulerIntegral4F3_eq, setIntegral_congr_fun measurableSet_Ioo
      (fun t ht ↦ (euler4F3_integrand_ofReal a b c ht).symm),
    show (c : ℂ) - (b : ℂ) = ((c - b : ℝ) : ℂ) by push_cast; rfl]
  exact re_gamma_prefactor_mul_real_integral

private lemma eulerIntegral5F4_re_eq (a b c : ℝ) :
    (eulerIntegral5F4 (a : ℂ) (b : ℂ) (c : ℂ)).re =
      (Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b))) *
        ∫ t in Set.Ioo (0 : ℝ) 1,
          t ^ (b - 1) * (1 - t) ^ (c - a - b - 1) * (1 + t) ^ (-a) * (1 + t ^ 2) ^ (-a) := by
  rw [eulerIntegral5F4_eq, setIntegral_congr_fun measurableSet_Ioo
      (fun t ht ↦ (euler5F4_integrand_ofReal a b c ht).symm),
    show (c : ℂ) - (b : ℂ) = ((c - b : ℝ) : ℂ) by push_cast; rfl]
  exact re_gamma_prefactor_mul_real_integral

private lemma setIntegral_Ioo_pos_of_pos_on {g : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < g t) (hg_int : IntegrableOn g (Set.Ioo (0 : ℝ) 1) volume) :
    0 < ∫ t in Set.Ioo (0 : ℝ) 1, g t := by
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hg_int).mpr ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (hg t ht).le
  · calc (0 : ℝ≥0∞) < volume (Set.Ioo (0 : ℝ) 1) := by simp
      _ ≤ volume (Function.support g ∩ Set.Ioo (0 : ℝ) 1) :=
        measure_mono fun t ht ↦ ⟨(hg t ht).ne', ht⟩

/-- Strict positivity of `(eulerIntegral4F3 a b c).re` for real `a, b, c` with `0 < b`,
`0 < c - b`, and `0 < c - a - b`. -/
theorem eulerIntegral4F3_re_pos {a b c : ℝ} (hb : 0 < b) (hcb : 0 < c - b)
    (hcab : 0 < c - a - b) :
    0 < (eulerIntegral4F3 (a : ℂ) (b : ℂ) (c : ℂ)).re := by
  rw [eulerIntegral4F3_re_eq]
  have hpre : 0 < Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b)) :=
    div_pos (Real.Gamma_pos_of_pos (by linarith))
      (mul_pos (Real.Gamma_pos_of_pos hb) (Real.Gamma_pos_of_pos hcb))
  refine mul_pos hpre (setIntegral_Ioo_pos_of_pos_on (fun t ht ↦ ?_)
    (integrableOn_eulerIntegral4F3_real a hb hcab))
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos ht.1 _)
    (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _)) (Real.rpow_pos_of_pos (by nlinarith [ht.1]) _)

/-- Strict positivity of `(eulerIntegral5F4 a b c).re` for real `a, b, c` with `0 < b`,
`0 < c - b`, and `0 < c - a - b`. -/
theorem eulerIntegral5F4_re_pos {a b c : ℝ} (hb : 0 < b) (hcb : 0 < c - b)
    (hcab : 0 < c - a - b) :
    0 < (eulerIntegral5F4 (a : ℂ) (b : ℂ) (c : ℂ)).re := by
  rw [eulerIntegral5F4_re_eq]
  have hpre : 0 < Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b)) :=
    div_pos (Real.Gamma_pos_of_pos (by linarith))
      (mul_pos (Real.Gamma_pos_of_pos hb) (Real.Gamma_pos_of_pos hcb))
  refine mul_pos hpre (setIntegral_Ioo_pos_of_pos_on (fun t ht ↦ ?_)
    (integrableOn_eulerIntegral5F4_real a hb hcab))
  exact mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos ht.1 _)
      (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _))
    (Real.rpow_pos_of_pos (by linarith [ht.1]) _)) (Real.rpow_pos_of_pos (by positivity) _)

private lemma integral_beta_real_Ioo {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (u - 1) * (1 - t) ^ (v - 1) =
      Real.Gamma u * Real.Gamma v / Real.Gamma (u + v) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow hu hv, ProbabilityTheory.beta]

private lemma gamma_prefactor_mul_integral_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hcab : 0 < c - a - b) {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume)
    (hf_le : ∀ t ∈ Set.Ioo (0 : ℝ) 1, f t ≤ t ^ (b - 1) * (1 - t) ^ (c - a - b - 1)) :
    (Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b))) * ∫ t in Set.Ioo (0 : ℝ) 1, f t ≤
      Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b)) := by
  have hcb : 0 < c - b := by linarith
  have hca : 0 < c - a := by linarith
  have hc : 0 < c := by linarith
  have hpre_nn : 0 ≤ Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b)) :=
    div_nonneg (Real.Gamma_pos_of_pos hc).le
      (mul_pos (Real.Gamma_pos_of_pos hb) (Real.Gamma_pos_of_pos hcb)).le
  have hint_le := setIntegral_mono_on hf_int (integrableOn_real_beta hb hcab)
    measurableSet_Ioo hf_le
  have hstep := mul_le_mul_of_nonneg_left hint_le hpre_nn
  rw [integral_beta_real_Ioo hb hcab, show b + (c - a - b) = c - a by ring] at hstep
  refine hstep.trans_eq ?_
  have hGb := (Real.Gamma_pos_of_pos hb).ne'
  have hGcb := (Real.Gamma_pos_of_pos hcb).ne'
  have hGca := (Real.Gamma_pos_of_pos hca).ne'
  field_simp [hGb, hGcb, hGca]

/-- Gamma ratio upper bound for `(eulerIntegral4F3 a b c).re` when `0 ≤ a`, `0 < b`, and
`0 < c - a - b`. -/
theorem eulerIntegral4F3_re_le_gamma {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hcab : 0 < c - a - b) :
    (eulerIntegral4F3 (a : ℂ) (b : ℂ) (c : ℂ)).re ≤
      Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b)) := by
  rw [eulerIntegral4F3_re_eq]
  refine gamma_prefactor_mul_integral_le ha hb hcab (integrableOn_eulerIntegral4F3_real a hb hcab)
    fun t ht ↦ ?_
  have hpow_le : (1 + t + t ^ 2) ^ (-a) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [ht.1]) (by linarith)
  exact mul_le_of_le_one_right
    (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)) hpow_le

/-- Gamma ratio upper bound for `(eulerIntegral5F4 a b c).re` when `0 ≤ a`, `0 < b`, and
`0 < c - a - b`. -/
theorem eulerIntegral5F4_re_le_gamma {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hcab : 0 < c - a - b) :
    (eulerIntegral5F4 (a : ℂ) (b : ℂ) (c : ℂ)).re ≤
      Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b)) := by
  rw [eulerIntegral5F4_re_eq]
  refine gamma_prefactor_mul_integral_le ha hb hcab (integrableOn_eulerIntegral5F4_real a hb hcab)
    fun t ht ↦ ?_
  have hprod_le : (1 + t) ^ (-a) * (1 + t ^ 2) ^ (-a) ≤ 1 :=
    (mul_le_of_le_one_right (Real.rpow_nonneg (by linarith [ht.1]) _)
      (Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by linarith))).trans
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [ht.1]) (by linarith))
  rw [mul_assoc (t ^ (b - 1) * (1 - t) ^ (c - a - b - 1))]
  exact mul_le_of_le_one_right
    (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)) hprod_le

end RealBounds

/-! ### 4. Repaired Terminating Driver–Johnston Theorem (`inteq6`) -/

section DriverJohnston

/-- **Repaired terminating Driver–Johnston theorem (`inteq6`)**: for `N : ℕ`, `0 < b.re`, and
`0 < (c - b).re`, `seriesFourThree (-N) b c 1` equals the terminating Driver–Johnston sum. -/
theorem seriesFourThree_one_neg_natCast_eq_driverJohnston (N : ℕ) {b c : ℂ}
    (hb : 0 < b.re) (hcb : 0 < (c - b).re) :
    seriesFourThree (-(N : ℂ)) b c 1 =
      driverJohnstonPrefactor (-(N : ℂ)) b c *
        ∑ n ∈ Finset.range (N + 1), driverJohnstonTerm (-(N : ℂ)) b c n := by
  have hcb_re : 0 < c.re - b.re := by simpa [sub_re] using hcb
  have hcab : 0 < (c - -(N : ℂ) - b).re := by
    simp only [sub_neg_eq_add, add_re, sub_re, natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) N]
  rw [seriesFourThree_one_eq_eulerIntegral4F3 hb hcb hcab, eulerIntegral4F3_eq]
  have hint_eq : (∫ t in Set.Ioo (0 : ℝ) 1,
        (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - -(N : ℂ) - b - 1) *
          (1 + (t : ℂ) + (t : ℂ) ^ 2) ^ (-(-(N : ℂ)))) =
      ∫ t in Set.Ioo (0 : ℝ) 1, ∑ n ∈ Finset.range (N + 1), (N.choose n : ℂ) *
        ((t : ℂ) ^ (b + (n : ℂ) - 1) *
          ((1 - t : ℝ) : ℂ) ^ (c + (N : ℂ) + (n : ℂ) - (b + (n : ℂ)) - 1) *
          (1 + (t : ℂ)) ^ (-(-(n : ℂ)))) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
    have hexp : 1 + (t : ℂ) + (t : ℂ) ^ 2 = (t : ℂ) * (1 + (t : ℂ)) + 1 := by ring
    rw [neg_neg, cpow_natCast, hexp, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have ht_pow : (t : ℂ) ^ (b - 1) * (t : ℂ) ^ n = (t : ℂ) ^ (b + (n : ℂ) - 1) := by
      rw [← cpow_natCast (t : ℂ) n, ← cpow_add _ _ ht_ne]; congr 1; ring
    rw [one_pow, mul_one, mul_pow, neg_neg, cpow_natCast,
      show c - -(N : ℂ) - b - 1 = (c + (N : ℂ) + (n : ℂ)) - (b + (n : ℂ)) - 1 by ring]
    linear_combination (N.choose n : ℂ) * ((1 - t : ℝ) : ℂ) ^ (c + N + n - (b + n) - 1) *
      (1 + (t : ℂ)) ^ n * ht_pow
  have hint_term : ∀ n ∈ Finset.range (N + 1),
      IntegrableOn (fun t : ℝ ↦ (N.choose n : ℂ) *
        ((t : ℂ) ^ (b + (n : ℂ) - 1) *
          ((1 - t : ℝ) : ℂ) ^ (c + (N : ℂ) + (n : ℂ) - (b + (n : ℂ)) - 1) *
          (1 + (t : ℂ)) ^ (-(-(n : ℂ)))))
        (Set.Ioo (0 : ℝ) 1) volume := by
    intro n _
    have hbn : 0 < (b + (n : ℂ)).re := by
      rw [add_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hcbn : 0 < (c + (N : ℂ) + (n : ℂ) - (b + (n : ℂ))).re := by
      simp only [add_re, sub_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) N]
    exact (integrableOn_eulerHypergeometric_neg_one (-(n : ℂ)) hbn hcbn).const_mul _
  rw [hint_eq, integral_finsetSum _ hint_term, Finset.mul_sum, driverJohnstonPrefactor_eq,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hbn : 0 < (b + (n : ℂ)).re := by
    rw [add_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hcbn : 0 < (c + (N : ℂ) + (n : ℂ) - (b + (n : ℂ))).re := by
    simp only [add_re, sub_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hcabn : 0 < (c + (N : ℂ) + (n : ℂ) - -(n : ℂ) - (b + (n : ℂ))).re := by
    simp only [sub_neg_eq_add, add_re, sub_re, natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) n]
  have hcN_re : 0 < (c + (N : ℂ)).re := by
    rw [add_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hcNn_re : 0 < (c + (N : ℂ) + (n : ℂ)).re := by
    rw [add_re, add_re, natCast_re, natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) n]
  have hGb_ne := gamma_ne_zero_of_re_pos hb
  have hGbn_ne := gamma_ne_zero_of_re_pos hbn
  have hGcN_ne := gamma_ne_zero_of_re_pos hcN_re
  have hGcNn_ne := gamma_ne_zero_of_re_pos hcNn_re
  have hGcb_ne := gamma_ne_zero_of_re_pos hcb
  have hGcNb_ne : Gamma (c + (N : ℂ) - b) ≠ 0 :=
    gamma_ne_zero_of_re_pos (by simpa [add_re, sub_re, natCast_re] using hcbn)
  have hint_val : (∫ t in Set.Ioo (0 : ℝ) 1,
        (t : ℂ) ^ (b + (n : ℂ) - 1) *
          ((1 - t : ℝ) : ℂ) ^ (c + (N : ℂ) + (n : ℂ) - (b + (n : ℂ)) - 1) *
          (1 + (t : ℂ)) ^ (-(-(n : ℂ)))) =
      (Gamma (b + (n : ℂ)) * Gamma (c + (N : ℂ) - b) / Gamma (c + (N : ℂ) + (n : ℂ))) *
        ordinaryHypergeometric (-(n : ℂ)) (b + (n : ℂ)) (c + (N : ℂ) + (n : ℂ)) (-1) := by
    rw [ordinaryHypergeometric_neg_one_eq_gamma_mul_betaIntegral hbn hcbn hcabn,
      show (c + (N : ℂ) + (n : ℂ) - (b + (n : ℂ))) = c + (N : ℂ) - b by ring]
    field_simp [hGbn_ne, hGcNb_ne, hGcNn_ne]
  rw [integral_const_mul, hint_val, driverJohnstonTerm_eq]
  have hpoch_N : (ascPochhammer ℂ n).eval (-(N : ℂ)) * (-1 : ℂ) ^ n =
      (N.choose n : ℂ) * (n ! : ℂ) := by
    have hch := neg_one_pow_mul_ringChoose_neg (-(N : ℂ)) n
    rw [neg_neg, Ring.choose_natCast] at hch
    have hfac : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc (ascPochhammer ℂ n).eval (-(N : ℂ)) * (-1 : ℂ) ^ n
        = ((-1 : ℂ) ^ n * (N.choose n : ℂ) * (n ! : ℂ)) * (-1 : ℂ) ^ n := by
            rw [hch]; field_simp [hfac]
      _ = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * ((N.choose n : ℂ) * (n ! : ℂ)) := by ring
      _ = (N.choose n : ℂ) * (n ! : ℂ) := by rw [hsq, one_mul]
  have hpoch_b : (ascPochhammer ℂ n).eval b = Gamma (b + (n : ℂ)) / Gamma b :=
    (Complex.Gamma_add_nat_div_Gamma_eq b (ne_neg_natCast_of_re_pos hb)).symm
  have hpoch_cN : (ascPochhammer ℂ n).eval (c + (N : ℂ)) =
      Gamma (c + (N : ℂ) + (n : ℂ)) / Gamma (c + (N : ℂ)) :=
    (Complex.Gamma_add_nat_div_Gamma_eq (c + (N : ℂ)) (ne_neg_natCast_of_re_pos hcN_re)).symm
  have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [show c - -(N : ℂ) = c + (N : ℂ) by ring, hpoch_N, hpoch_b, hpoch_cN]
  field_simp [hGb_ne, hGcb_ne, hGcN_ne, hGcNn_ne, hn_ne]

end DriverJohnston

/-! ### 5. Repaired Coffey–Johnston Summation Theorem (`chp5inteq6`) -/

section CoffeyJohnston

private lemma coffeyJohnstonTerm_eq_integral {a b c : ℂ} (hb : 0 < b.re)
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
  have hGbn := gamma_ne_zero_of_re_pos hbn
  have hGca2n := gamma_ne_zero_of_re_pos hca2n
  have hGcab := gamma_ne_zero_of_re_pos hcab
  field_simp [hGbn, hGca2n, hGcab]

private lemma isBigO_norm_ringChoose_neg (a : ℂ) (ha : ∀ m : ℕ, a ≠ -(m : ℂ)) :
    (fun n : ℕ ↦ ‖Ring.choose (-a) n‖) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (a.re - 1) := by
  have h1 : ∀ m : ℕ, (1 : ℂ) ≠ -(m : ℂ) := ne_neg_natCast_of_re_pos (by simp)
  have h1' : ∀ m : ℕ, (1 : ℂ) + (m : ℂ) ≠ 0 := add_natCast_ne_zero_of_re_pos (by simp)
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
    rw [← neg_one_pow_mul_ringChoose_neg a n, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul]
  rw [hnorm]
  refine hequiv.isBigO.norm_left.trans (Asymptotics.IsBigO.of_bound ‖(Gamma a)⁻¹‖ ?_)
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [norm_mul, ← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hn_pos, sub_re, one_re,
    Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)]

private lemma isBigO_gamma_two_mul_div (u v : ℝ) :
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

private lemma summable_integral_norm_coffeyJohnston {a b c : ℂ} (hb : 0 < b.re)
    (hcab : 0 < (c - a - b).re) (hc2ab : 0 < (c - 2 * a - b).re) :
    Summable (fun n : ℕ ↦ ∫ t in Set.Ioo (0 : ℝ) 1,
      ‖(Ring.choose (-a) n / Gamma (c - a - b)) *
        ((t : ℂ) ^ (b + 2 * (n : ℂ) - 1) * ((1 - t : ℝ) : ℂ) ^ (c - a - b - 1) *
          (1 + (t : ℂ)) ^ (-a))‖) := by
  let C₁ : ℝ := max 1 ((2 : ℝ) ^ (-a.re)) / ‖Gamma (c - a - b)‖
  let upper : ℕ → ℝ := fun n ↦
    C₁ * ‖Ring.choose (-a) n‖ *
      (Real.Gamma (b.re + 2 * (n : ℝ)) * Real.Gamma (c - a - b).re /
        Real.Gamma (b.re + (c - a - b).re + 2 * (n : ℝ)))
  have hle : ∀ n : ℕ, (∫ t in Set.Ioo (0 : ℝ) 1,
      ‖(Ring.choose (-a) n / Gamma (c - a - b)) *
        ((t : ℂ) ^ (b + 2 * (n : ℂ) - 1) * ((1 - t : ℝ) : ℂ) ^ (c - a - b - 1) *
          (1 + (t : ℂ)) ^ (-a))‖) ≤ upper n := by
    intro n
    have hbn : 0 < (b + 2 * (n : ℂ)).re := by
      simp only [add_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im, mul_zero, sub_zero]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hbn_real : 0 < b.re + 2 * (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hint := integrableOn_beta_mul_continuousOn hbn hcab
      (continuousOn_one_add_ofReal_cpow (-a))
    have hconst_int : IntegrableOn (fun t : ℝ ↦
        (‖Ring.choose (-a) n / Gamma (c - a - b)‖ * max 1 ((2 : ℝ) ^ (-a.re))) *
          (t ^ (b.re + 2 * (n : ℝ) - 1) * (1 - t) ^ ((c - a - b).re - 1)))
        (Set.Ioo (0 : ℝ) 1) volume :=
      (integrableOn_real_beta hbn_real hcab).const_mul _
    have hpt : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        ‖(Ring.choose (-a) n / Gamma (c - a - b)) *
          ((t : ℂ) ^ (b + 2 * (n : ℂ) - 1) * ((1 - t : ℝ) : ℂ) ^ (c - a - b - 1) *
            (1 + (t : ℂ)) ^ (-a))‖ ≤
          (‖Ring.choose (-a) n / Gamma (c - a - b)‖ * max 1 ((2 : ℝ) ^ (-a.re))) *
            (t ^ (b.re + 2 * (n : ℝ) - 1) * (1 - t) ^ ((c - a - b).re - 1)) := by
      intro t ht
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      have hcp := norm_one_add_cpow_le a ht.1.le ht.2.le
      rw [norm_mul, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos ht.1,
        norm_cpow_eq_rpow_re_of_pos h1t]
      simp only [sub_re, add_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im, mul_zero,
        sub_zero, one_re]
      calc ‖Ring.choose (-a) n / Gamma (c - a - b)‖ *
            (t ^ (b.re + 2 * (n : ℝ) - 1) * (1 - t) ^ ((c - a - b).re - 1) *
              ‖(1 + (t : ℂ)) ^ (-a)‖)
          ≤ ‖Ring.choose (-a) n / Gamma (c - a - b)‖ *
              (t ^ (b.re + 2 * (n : ℝ) - 1) * (1 - t) ^ ((c - a - b).re - 1) *
                max 1 ((2 : ℝ) ^ (-a.re))) := by
            gcongr
            exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg h1t.le _)
        _ = (‖Ring.choose (-a) n / Gamma (c - a - b)‖ * max 1 ((2 : ℝ) ^ (-a.re))) *
              (t ^ (b.re + 2 * (n : ℝ) - 1) * (1 - t) ^ ((c - a - b).re - 1)) := by ring
    calc (∫ t in Set.Ioo (0 : ℝ) 1,
          ‖(Ring.choose (-a) n / Gamma (c - a - b)) *
            ((t : ℂ) ^ (b + 2 * (n : ℂ) - 1) * ((1 - t : ℝ) : ℂ) ^ (c - a - b - 1) *
              (1 + (t : ℂ)) ^ (-a))‖)
        ≤ ∫ t in Set.Ioo (0 : ℝ) 1,
            (‖Ring.choose (-a) n / Gamma (c - a - b)‖ * max 1 ((2 : ℝ) ^ (-a.re))) *
              (t ^ (b.re + 2 * (n : ℝ) - 1) * (1 - t) ^ ((c - a - b).re - 1)) :=
          setIntegral_mono_on (hint.const_mul _).norm hconst_int measurableSet_Ioo hpt
      _ = (‖Ring.choose (-a) n / Gamma (c - a - b)‖ * max 1 ((2 : ℝ) ^ (-a.re))) *
            (Real.Gamma (b.re + 2 * (n : ℝ)) * Real.Gamma (c - a - b).re /
              Real.Gamma (b.re + (c - a - b).re + 2 * (n : ℝ))) := by
          rw [integral_const_mul, integral_beta_real_Ioo hbn_real hcab,
            show b.re + 2 * (n : ℝ) + (c - a - b).re =
              b.re + (c - a - b).re + 2 * (n : ℝ) by ring]
      _ = upper n := by simp only [upper, C₁, norm_div]; ring
  refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hle ?_
  by_cases ha : ∃ m : ℕ, a = -(m : ℂ)
  · obtain ⟨m, rfl⟩ := ha
    refine summable_of_ne_finset_zero (s := Finset.range (m + 1)) fun n hn ↦ ?_
    have hm : m < n := by rw [Finset.mem_range, not_lt] at hn; omega
    have h0 : Ring.choose (m : ℂ) n = 0 := by
      rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt hm, Nat.cast_zero]
    simp [upper, h0]
  push Not at ha
  have hO_all := ((isBigO_norm_ringChoose_neg a ha).const_mul_left C₁).mul
    ((isBigO_gamma_two_mul_div b.re (c - a - b).re).const_mul_left
      (Real.Gamma (c - a - b).re))
  have hexp : a.re - 1 - (c - a - b).re < -1 := by
    simp only [sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero] at hc2ab ⊢; linarith
  have hO_upper : upper =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (a.re - 1 - (c - a - b).re) := by
    refine (hO_all.congr_left fun n ↦ by dsimp only [upper]; ring).congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [← Real.rpow_add hn_pos, ← sub_eq_add_neg]
  exact summable_of_isBigO_nat (Real.summable_nat_rpow.mpr hexp) hO_upper

/-- Absolute summability of `coffeyJohnstonTerm a b c` under `0 < b.re`, `0 < (c - a - b).re`,
and `0 < (c - 2 * a - b).re`. -/
theorem summable_norm_coffeyJohnstonTerm {a b c : ℂ} (hb : 0 < b.re)
    (hcab : 0 < (c - a - b).re) (hc2ab : 0 < (c - 2 * a - b).re) :
    Summable (fun n : ℕ ↦ ‖coffeyJohnstonTerm a b c n‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_integral_norm_coffeyJohnston hb hcab hc2ab)
  rw [coffeyJohnstonTerm_eq_integral hb hcab hc2ab n, ← integral_const_mul]
  exact norm_integral_le_integral_norm _

/-- **Repaired Coffey–Johnston summation theorem (`HasSum` form)**: under `0 < b.re`,
`0 < (c - b).re`, `0 < (c - a - b).re`, and `0 < (c - 2 * a - b).re`,
`HasSum (fun n ↦ coffeyJohnstonPrefactor a b c * coffeyJohnstonTerm a b c n)` converges to
`seriesFiveFour a b c 1`. -/
theorem hasSum_coffeyJohnstonTerm {a b c : ℂ} (hb : 0 < b.re) (hcb : 0 < (c - b).re)
    (hcab : 0 < (c - a - b).re) (hc2ab : 0 < (c - 2 * a - b).re) :
    HasSum (fun n : ℕ ↦ coffeyJohnstonPrefactor a b c * coffeyJohnstonTerm a b c n)
      (seriesFiveFour a b c 1) := by
  let G : ℕ → ℝ → ℂ := fun n t ↦
    (Ring.choose (-a) n / Gamma (c - a - b)) *
      ((t : ℂ) ^ (b + 2 * (n : ℂ) - 1) * ((1 - t : ℝ) : ℂ) ^ (c - a - b - 1) *
        (1 + (t : ℂ)) ^ (-a))
  have hG_int : ∀ n : ℕ, Integrable (G n) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    intro n
    have hbn : 0 < (b + 2 * (n : ℂ)).re := by
      simp only [add_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im, mul_zero, sub_zero]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact (integrableOn_beta_mul_continuousOn hbn hcab
      (continuousOn_one_add_ofReal_cpow (-a))).const_mul _
  have htsum_int := hasSum_integral_of_summable_integral_norm hG_int
    (summable_integral_norm_coffeyJohnston hb hcab hc2ab)
  have hpointwise : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (∑' n : ℕ, G n t) =
        (Gamma (c - a - b))⁻¹ *
          ((t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - a - b - 1) *
            (1 + (t : ℂ)) ^ (-a) * (1 + (t : ℂ) ^ 2) ^ (-a)) := by
    intro t ht
    have ht2_ball : (t : ℂ) ^ 2 ∈ Metric.eball (0 : ℂ) 1 := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos ht.1]
      exact ENNReal.ofReal_lt_one.mpr (pow_lt_one₀ ht.1.le ht.2 (by norm_num))
    have hbin := ((one_add_cpow_hasFPowerSeriesOnBall_zero (a := -a)).hasSum ht2_ball).mul_left
      ((Gamma (c - a - b))⁻¹ * ((t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - a - b - 1) *
        (1 + (t : ℂ)) ^ (-a)))
    rw [zero_add] at hbin
    have hsum_t : HasSum (fun n : ℕ ↦ G n t)
        ((Gamma (c - a - b))⁻¹ *
          ((t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - a - b - 1) *
            (1 + (t : ℂ)) ^ (-a) * (1 + (t : ℂ) ^ 2) ^ (-a))) := by
      rw [← mul_assoc ((Gamma (c - a - b))⁻¹)]
      refine hbin.congr_fun fun n ↦ ?_
      have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
      have hcpow : (t : ℂ) ^ (b - 1) * ((t : ℂ) ^ 2) ^ n = (t : ℂ) ^ (b + 2 * (n : ℂ) - 1) := by
        rw [← pow_mul, ← cpow_natCast (t : ℂ) (2 * n), ← cpow_add _ _ ht_ne]
        congr 1; push_cast; ring
      simp only [G, binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul,
        div_eq_mul_inv]
      rw [← hcpow]
      ring
    exact hsum_t.tsum_eq
  rw [setIntegral_congr_fun measurableSet_Ioo hpointwise, integral_const_mul] at htsum_int
  have hscaled := htsum_int.mul_left (coffeyJohnstonPrefactor a b c)
  have hGcab := gamma_ne_zero_of_re_pos hcab
  have hval : coffeyJohnstonPrefactor a b c *
      ((Gamma (c - a - b))⁻¹ * ∫ t in Set.Ioo (0 : ℝ) 1,
        (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - a - b - 1) *
          (1 + (t : ℂ)) ^ (-a) * (1 + (t : ℂ) ^ 2) ^ (-a)) =
      seriesFiveFour a b c 1 := by
    rw [seriesFiveFour_one_eq_eulerIntegral5F4 hb hcb hcab, eulerIntegral5F4_eq,
      coffeyJohnstonPrefactor_eq, ← mul_assoc]
    congr 1
    field_simp [hGcab]
  rw [hval] at hscaled
  refine hscaled.congr_fun fun n ↦ ?_
  dsimp only [G]
  rw [coffeyJohnstonTerm_eq_integral hb hcab hc2ab n, integral_const_mul]

/-- **Repaired Coffey–Johnston summation theorem (`chp5inteq6`)**: under `0 < b.re`,
`0 < (c - b).re`, `0 < (c - a - b).re`, and `0 < (c - 2 * a - b).re`,
`seriesFiveFour a b c 1 = coffeyJohnstonPrefactor a b c * ∑' n, coffeyJohnstonTerm a b c n`. -/
theorem seriesFiveFour_one_eq_coffeyJohnston {a b c : ℂ} (hb : 0 < b.re)
    (hcb : 0 < (c - b).re) (hcab : 0 < (c - a - b).re) (hc2ab : 0 < (c - 2 * a - b).re) :
    seriesFiveFour a b c 1 =
      coffeyJohnstonPrefactor a b c * ∑' n : ℕ, coffeyJohnstonTerm a b c n := by
  rw [(hasSum_coffeyJohnstonTerm hb hcb hcab hc2ab).tsum_eq.symm, tsum_mul_left]

private lemma ofReal_sub_two_mul_re {a b c : ℝ} (hc2ab : 0 < c - 2 * a - b) :
    0 < ((c : ℂ) - 2 * (a : ℂ) - (b : ℂ)).re := by
  rw [show (c : ℂ) - 2 * (a : ℂ) - (b : ℂ) = ((c - 2 * a - b : ℝ) : ℂ) by push_cast; rfl,
    ofReal_re]
  exact hc2ab

private lemma coffeyJohnstonPrefactor_ofReal_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 2 * a + b < c) :
    coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ) =
      ((Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma b * Real.Gamma (c - b)) : ℝ) : ℂ) ∧
      0 < (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re := by
  have hcb : 0 < c - b := by linarith
  have hcab : 0 < c - a - b := by linarith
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
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos hcab))
    (mul_pos (Real.Gamma_pos_of_pos hb) (Real.Gamma_pos_of_pos hcb))

private lemma coffeyJohnstonTerm_im_eq_zero {a b c : ℝ} (hb : 0 < b) (hcab : 0 < c - a - b)
    (hc2ab : 0 < c - 2 * a - b) (n : ℕ) :
    (coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n).im = 0 := by
  rw [coffeyJohnstonTerm_eq_integral (by simpa using hb) (by simpa [sub_re] using hcab)
    (ofReal_sub_two_mul_re hc2ab) n]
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

/-- Real-valued Coffey–Johnston identity for `seriesFiveFour a b c 1` when `0 < a`, `0 < b`,
and `2 * a + b < c`. -/
theorem seriesFiveFour_one_eq_coffeyJohnston_real {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 2 * a + b < c) :
    (seriesFiveFour (a : ℂ) (b : ℂ) (c : ℂ) 1).re =
      (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re *
        ∑' n : ℕ, (coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n).re := by
  have hcb : 0 < c - b := by linarith
  have hcab : 0 < c - a - b := by linarith
  have hc2ab : 0 < c - 2 * a - b := by linarith
  have hb' : 0 < (b : ℂ).re := by simpa using hb
  have hcb' : 0 < ((c : ℂ) - (b : ℂ)).re := by simpa [sub_re] using hcb
  have hcab' : 0 < ((c : ℂ) - (a : ℂ) - (b : ℂ)).re := by simpa [sub_re] using hcab
  have hsum : Summable (fun n : ℕ ↦ coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n) :=
    (summable_norm_coffeyJohnstonTerm hb' hcab' (ofReal_sub_two_mul_re hc2ab)).of_norm
  have hre_tsum : (∑' n : ℕ, coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n).re =
      ∑' n : ℕ, (coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n).re := by
    simpa using Complex.reCLM.map_tsum hsum
  have him_tsum : (∑' n : ℕ, coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n).im = 0 := by
    have h := Complex.imCLM.map_tsum hsum
    simp only [imCLM_apply] at h
    rw [h, tsum_congr (coffeyJohnstonTerm_im_eq_zero hb hcab hc2ab), tsum_zero]
  have hpre_im : (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).im = 0 := by
    rw [(coffeyJohnstonPrefactor_ofReal_pos ha hb hc).1, ofReal_im]
  rw [seriesFiveFour_one_eq_coffeyJohnston hb' hcb' hcab' (ofReal_sub_two_mul_re hc2ab), mul_re,
    hpre_im, him_tsum, mul_zero, sub_zero, hre_tsum]

/-- Real-valued Coffey–Johnston identity for `eulerIntegral5F4` when `0 < a`, `0 < b`, and
`2 * a + b < c`. -/
theorem eulerIntegral5F4_re_eq_coffeyJohnston_real {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 2 * a + b < c) :
    (eulerIntegral5F4 (a : ℂ) (b : ℂ) (c : ℂ)).re =
      (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re *
        ∑' n : ℕ, (coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n).re := by
  rw [← seriesFiveFour_one_eq_eulerIntegral5F4 (by simpa using hb)
    (by simpa [sub_re] using (by linarith : 0 < c - b))
    (by simpa [sub_re] using (by linarith : 0 < c - a - b))]
  exact seriesFiveFour_one_eq_coffeyJohnston_real ha hb hc

/-- Strict positivity of `(∑' n, coffeyJohnstonTerm a b c n).re` for real `a, b > 0` and
`2 * a + b < c`. -/
theorem coffeyJohnston_tsum_re_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 2 * a + b < c) :
    0 < (∑' n : ℕ, coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n).re := by
  have hc0 : 0 < c := by linarith
  have hcab : 0 < c - a - b := by linarith
  have hsum : Summable (fun n : ℕ ↦ coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n) :=
    (summable_norm_coffeyJohnstonTerm (by simpa using hb) (by simpa [sub_re] using hcab)
      (ofReal_sub_two_mul_re (by linarith))).of_norm
  have hre_tsum : (∑' n : ℕ, coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n).re =
      ∑' n : ℕ, (coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n).re := by
    simpa using Complex.reCLM.map_tsum hsum
  have hprod : 0 < (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re *
      (∑' n : ℕ, coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n).re := by
    rw [hre_tsum, ← seriesFiveFour_one_eq_coffeyJohnston_real ha hb hc]
    exact lt_of_lt_of_le zero_lt_one (one_le_seriesFiveFour_one_re ha.le hb.le hc0 hcab)
  exact pos_of_mul_pos_right hprod (coffeyJohnstonPrefactor_ofReal_pos ha hb hc).2.le

end CoffeyJohnston

end Papers.arxiv_2308_04165

end
