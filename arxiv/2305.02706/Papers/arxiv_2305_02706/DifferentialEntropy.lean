module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun-Feng Lo, Yen-Chi Lee, Min-Hsiu Hsieh,
   "Capacity Bounds for Vertically-Drifted First Arrival Position Channels under a Covariance
   Constraint", arXiv:2305.02706 (v4), https://arxiv.org/abs/2305.02706v4. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.MultivariateGaussian
public import Papers.arxiv_2305_02706.ExpIntegralBounds
public import Papers.arxiv_2305_02706.SystemModel

import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Closed-Form Differential Entropy of 3D VDFAP Distributions

Formalization of the 3D ($d = 2$) VDFAP differential entropy formula of Section 4 and its
polar-coordinate and modified-Bessel derivation in
Appendix B of:
Yun-Feng Lo, Yen-Chi Lee, and Min-Hsiu Hsieh, *"Capacity Bounds for Vertically-Drifted First
Arrival Position Channels under a Covariance Constraint"*, `arXiv:2305.02706v4`.

## Main declarations

- `Papers.arxiv_2305_02706.vdfap3DDiffEntropyFormula`,
  `Papers.arxiv_2305_02706.vdfap3DDiffEntropyFormula_def`,
  `Papers.arxiv_2305_02706.vdfap3DDiffEntropyFormula_eq_vdfapAuxH0`: closed-form 3D VDFAP
  differential entropy expression and its representation in terms
  of $h_0(|u|\lambda)$.
- `Papers.arxiv_2305_02706.integral_Ioi_besselK_three_halves_div_sqrt_mul_log`,
  `integral_Ioi_mul_vdfap3DRadial_mul_log`: Appendix B integral evaluation and radial change of
  variables.
- `Papers.arxiv_2305_02706.integral_Ioi_mul_vdfap3DRadial`,
  `Papers.arxiv_2305_02706.integral_vdfapDensity_two_eq_one`,
  `Papers.arxiv_2305_02706.isProbabilityMeasure_vdfapMeasure_two`,
  `Papers.arxiv_2305_02706.integrable_vdfapDensity_two_mul_log`,
  `Papers.arxiv_2305_02706.neg_integral_vdfapDensity_two_mul_log_eq_sub`,
  `Papers.arxiv_2305_02706.neg_integral_vdfapDensity_two_mul_log`,
  `Papers.arxiv_2305_02706.multivariateDiffEntropy_vdfapMeasure_two`: unit normalization,
  polar-coordinate entropy decomposition, and closed-form differential
  entropy of $\mathrm{VDFAP}^{(2)}(u, \lambda)$.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2305_02706

/-! ### Section 4 and Appendix B:
Closed-form 3D VDFAP differential entropy -/

/-- Closed-form differential entropy expression for $\mathrm{VDFAP}^{(2)}(u, \lambda)$ from
Section 4:
$$h(\boldsymbol{N}) = \log(2\pi e^3) + 2\log\lambda - \log(1 + \lambda|u|) -
\lambda|u|e^{\lambda|u|}\left(e\,\mathrm{Ei}(-1-\lambda|u|) - 3\,\mathrm{Ei}(-\lambda|u|)\right).$$
-/
def vdfap3DDiffEntropyFormula (u lam : ℝ) : ℝ :=
  Real.log (2 * Real.pi * Real.exp 3) + 2 * Real.log lam - Real.log (1 + lam * |u|) -
    lam * |u| * Real.exp (lam * |u|) *
      (Real.exp 1 * Real.cauchyExpIntegral (-1 - lam * |u|) -
        3 * Real.cauchyExpIntegral (-lam * |u|))

/-- Definitional unfolding of `vdfap3DDiffEntropyFormula`. -/
theorem vdfap3DDiffEntropyFormula_def (u lam : ℝ) :
    vdfap3DDiffEntropyFormula u lam =
      Real.log (2 * Real.pi * Real.exp 3) + 2 * Real.log lam - Real.log (1 + lam * |u|) -
        lam * |u| * Real.exp (lam * |u|) *
          (Real.exp 1 * Real.cauchyExpIntegral (-1 - lam * |u|) -
            3 * Real.cauchyExpIntegral (-lam * |u|)) := by
  rfl

/-- Representation of `vdfap3DDiffEntropyFormula u lam` via the ancillary function $h_0(|u|\lambda)$
from Section 4.A: for $u \ne 0$ and $\lambda > 0$,
$$h(\boldsymbol{N}) = h_0(|u|\lambda) + \log(2\pi e^3) - 2\log|u|.$$ -/
theorem vdfap3DDiffEntropyFormula_eq_vdfapAuxH0 {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    vdfap3DDiffEntropyFormula u lam =
      vdfapAuxH0 (|u| * lam) + Real.log (2 * Real.pi * Real.exp 3) - 2 * Real.log |u| := by
  rw [vdfap3DDiffEntropyFormula_def, vdfapAuxH0_def,
    Real.log_mul (abs_pos.mpr hu).ne' hlam.ne',
    show -lam * |u| = -(|u| * lam) by ring, show lam * |u| = |u| * lam by ring]
  ring

private lemma hasDerivAt_cauchyExpIntegral_neg {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ Real.cauchyExpIntegral (-u)) (Real.exp (-t) / t) t := by
  refine ((Real.hasDerivAt_cauchyExpIntegral (neg_ne_zero.mpr ht.ne')).comp t
    (hasDerivAt_neg t)).congr_deriv ?_
  field_simp [ht.ne']

private lemma tendsto_cauchyExpIntegral_neg_atTop :
    Tendsto (fun t : ℝ ↦ Real.cauchyExpIntegral (-t)) atTop (𝓝 0) := by
  have hmaj : Tendsto (fun t : ℝ ↦ Real.exp (-t) / t) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      Real.tendsto_exp_neg_atTop_nhds_zero.mul tendsto_inv_atTop_zero
  refine squeeze_zero_norm' ?_ hmaj
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 ht, norm_neg,
    Real.norm_of_nonneg (Real.expIntegralE1_pos ht).le]
  exact Real.expIntegralE1_le_exp_neg_div ht

private lemma besselK_three_halves_div_sqrt {ρ : ℝ} (hρ : 0 < ρ) :
    Real.besselK (3 / 2) ρ / Real.sqrt ρ =
      Real.sqrt (Real.pi / 2) * Real.exp (-ρ) * (1 + ρ) / ρ ^ 2 := by
  rw [Real.besselK_three_halves hρ]
  have hsqrt : Real.sqrt (Real.pi / (2 * ρ)) = Real.sqrt (Real.pi / 2) / Real.sqrt ρ := by
    rw [show Real.pi / (2 * ρ) = (Real.pi / 2) / ρ by ring, Real.sqrt_div (by positivity)]
  rw [hsqrt]
  have hsq : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hρ.le
  have hsqrt_ne : Real.sqrt ρ ≠ 0 := (Real.sqrt_pos.mpr hρ).ne'
  field_simp [hρ.ne', hsqrt_ne]
  rw [hsq]
  ring

private lemma log_besselK_three_halves_div_rpow {ρ : ℝ} (hρ : 0 < ρ) :
    Real.log (Real.besselK (3 / 2) ρ / ρ ^ (3 / 2 : ℝ)) =
      -(ρ + 3 * Real.log ρ - Real.log (1 + ρ) + 2⁻¹ * Real.log (2 / Real.pi)) := by
  rw [besselK_three_halves_div_rpow hρ]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : Real.log (Real.sqrt (Real.pi / 2) * Real.exp (-ρ) * (1 + ρ) / ρ ^ 3) =
      Real.log (Real.sqrt (Real.pi / 2)) + Real.log (Real.exp (-ρ)) +
        Real.log (1 + ρ) - Real.log (ρ ^ 3) := by
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
  have h2 : Real.log (Real.sqrt (Real.pi / 2)) = -2⁻¹ * Real.log (2 / Real.pi) := by
    rw [Real.log_sqrt (by positivity), show Real.pi / 2 = (2 / Real.pi)⁻¹ by field_simp,
      Real.log_inv]
    ring
  rw [h1, h2, Real.log_exp, Real.log_pow]
  ring

private def besselKLogPrimitive (ρ : ℝ) : ℝ :=
  -Real.sqrt (Real.pi / 2) *
    (Real.exp 1 * Real.cauchyExpIntegral (-1 - ρ) -
      3 * Real.cauchyExpIntegral (-ρ) - Real.exp (-ρ) -
      (2 * ρ)⁻¹ * Real.exp (-ρ) *
        (6 * Real.log ρ - 2 * Real.log (1 + ρ) + 6 + Real.log (2 / Real.pi)))

private lemma hasDerivAt_besselKLogPrimitive {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt besselKLogPrimitive
      ((Real.besselK (3 / 2) ρ / Real.sqrt ρ) *
        Real.log (Real.besselK (3 / 2) ρ / ρ ^ (3 / 2 : ℝ))) ρ := by
  have h1ρ : 0 < 1 + ρ := by linarith
  have hd1 : HasDerivAt (fun x : ℝ ↦ Real.cauchyExpIntegral (-1 - x))
      (Real.exp (-(1 + ρ)) / (1 + ρ)) ρ := by
    have h := (hasDerivAt_cauchyExpIntegral_neg h1ρ).comp ρ ((hasDerivAt_id ρ).const_add 1)
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv (by ring)
    dsimp
    congr 1
    ring
  have hd2 := hasDerivAt_cauchyExpIntegral_neg hρ
  have hd3 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-ρ)) ρ := by
    simpa using (hasDerivAt_neg ρ).exp
  have hd4 : HasDerivAt (fun x : ℝ ↦ (2 * x)⁻¹ * Real.exp (-x))
      (-(1 + ρ) * Real.exp (-ρ) / (2 * ρ ^ 2)) ρ := by
    have h2ρ : 2 * id ρ ≠ 0 := by dsimp; positivity
    refine ((((hasDerivAt_id ρ).const_mul 2).inv h2ρ).mul hd3).congr_deriv ?_
    dsimp
    field_simp [hρ.ne']
    ring
  have hd5 : HasDerivAt
      (fun x : ℝ ↦ 6 * Real.log x - 2 * Real.log (1 + x) + 6 + Real.log (2 / Real.pi))
      (6 * ρ⁻¹ - 2 * (1 + ρ)⁻¹) ρ := by
    have hlog1 : HasDerivAt (fun x : ℝ ↦ 6 * Real.log x) (6 * ρ⁻¹) ρ := by
      simpa using (Real.hasDerivAt_log hρ.ne').const_mul 6
    have hlog2 : HasDerivAt (fun x : ℝ ↦ 2 * Real.log (1 + x)) (2 * (1 + ρ)⁻¹) ρ := by
      have h1ρ' : 1 + id ρ ≠ 0 := by dsimp; linarith
      simpa using (((hasDerivAt_id ρ).const_add 1).log h1ρ').const_mul 2
    simpa using ((hlog1.sub hlog2).add_const 6).add_const (Real.log (2 / Real.pi))
  unfold besselKLogPrimitive
  refine (((((hd1.const_mul (Real.exp 1)).sub (hd2.const_mul 3)).sub hd3).sub
    (hd4.mul hd5)).const_mul (-Real.sqrt (Real.pi / 2))).congr_deriv ?_
  rw [besselK_three_halves_div_sqrt hρ, log_besselK_three_halves_div_rpow hρ,
    Real.exp_neg (1 + ρ), Real.exp_add 1 ρ, Real.exp_neg ρ]
  have hexp1 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  have hexpρ : Real.exp ρ ≠ 0 := (Real.exp_pos ρ).ne'
  field_simp [hρ.ne', h1ρ.ne', hexp1, hexpρ]
  ring

private lemma tendsto_besselKLogPrimitive_atTop :
    Tendsto besselKLogPrimitive atTop (𝓝 0) := by
  have h1 : Tendsto (fun ρ : ℝ ↦ Real.cauchyExpIntegral (-1 - ρ)) atTop (𝓝 0) := by
    have hcomp := tendsto_cauchyExpIntegral_neg_atTop.comp
      (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)
    refine hcomp.congr fun ρ ↦ ?_
    dsimp
    congr 1
    ring
  have h2 := tendsto_cauchyExpIntegral_neg_atTop
  have h3 := Real.tendsto_exp_neg_atTop_nhds_zero
  have h4 : Tendsto
      (fun ρ : ℝ ↦ (2 * ρ)⁻¹ * Real.exp (-ρ) *
        (6 * Real.log ρ - 2 * Real.log (1 + ρ) + 6 + Real.log (2 / Real.pi)))
      atTop (𝓝 0) := by
    set C : ℝ := (14 + |Real.log (2 / Real.pi)|) / 2
    have hmaj : Tendsto (fun ρ : ℝ ↦ C * Real.exp (-ρ)) atTop (𝓝 0) := by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with ρ hρ
    have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
    have hlog_ρ : |Real.log ρ| ≤ ρ := by
      rw [abs_of_nonneg (Real.log_nonneg hρ)]
      have hle := Real.log_le_sub_one_of_pos hρ_pos
      linarith
    have hlog_1ρ : |Real.log (1 + ρ)| ≤ ρ := by
      rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
      have hle := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + ρ)
      linarith
    have hpoly : |6 * Real.log ρ - 2 * Real.log (1 + ρ) + 6 + Real.log (2 / Real.pi)| ≤
        (14 + |Real.log (2 / Real.pi)|) * ρ := by
      have htri1 := abs_add_le
        (6 * Real.log ρ - 2 * Real.log (1 + ρ) + 6) (Real.log (2 / Real.pi))
      have htri2 := abs_add_le (6 * Real.log ρ - 2 * Real.log (1 + ρ)) 6
      have htri3 := abs_sub (6 * Real.log ρ) (2 * Real.log (1 + ρ))
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
        abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri3
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 6)] at htri2
      nlinarith [abs_nonneg (Real.log (2 / Real.pi))]
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * ρ)),
      abs_of_pos (Real.exp_pos (-ρ))]
    calc
      (2 * ρ)⁻¹ * Real.exp (-ρ) *
          |6 * Real.log ρ - 2 * Real.log (1 + ρ) + 6 + Real.log (2 / Real.pi)|
          ≤ (2 * ρ)⁻¹ * Real.exp (-ρ) * ((14 + |Real.log (2 / Real.pi)|) * ρ) :=
        mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ = C * Real.exp (-ρ) := by
        dsimp [C]
        field_simp [hρ_pos.ne']
  unfold besselKLogPrimitive
  simpa using ((((h1.const_mul (Real.exp 1)).sub (h2.const_mul 3)).sub h3).sub h4).const_mul
    (-Real.sqrt (Real.pi / 2))

private lemma norm_besselK_three_halves_div_sqrt_mul_log_le {a ρ : ℝ} (ha : 0 < a) (hρ : a ≤ ρ) :
    ‖(Real.besselK (3 / 2) ρ / Real.sqrt ρ) *
        Real.log (Real.besselK (3 / 2) ρ / ρ ^ (3 / 2 : ℝ))‖ ≤
      (Real.sqrt (Real.pi / 2) * ((1 + a) / a ^ 2) *
        (3 * |Real.log a| + 2⁻¹ * |Real.log (2 / Real.pi)| + 10)) *
        Real.exp ((-1 / 2) * ρ) := by
  have hρ_pos : 0 < ρ := ha.trans_le hρ
  rw [besselK_three_halves_div_sqrt hρ_pos, log_besselK_three_halves_div_rpow hρ_pos]
  have hrat : (1 + ρ) / ρ ^ 2 ≤ (1 + a) / a ^ 2 := by
    have h1 : (1 + ρ) / ρ ^ 2 = 1 / ρ ^ 2 + 1 / ρ := by
      field_simp [hρ_pos.ne']
    have h2 : (1 + a) / a ^ 2 = 1 / a ^ 2 + 1 / a := by
      field_simp [ha.ne']
    rw [h1, h2]
    exact add_le_add
      (one_div_le_one_div_of_le (sq_pos_of_pos ha)
        (pow_le_pow_left₀ ha.le hρ 2))
      (one_div_le_one_div_of_le ha hρ)
  have hlog_ρ : |Real.log ρ| ≤ |Real.log a| + ρ := by
    rcases le_or_gt 1 ρ with h1 | h1
    · rw [abs_of_nonneg (Real.log_nonneg h1)]
      have hle := Real.log_le_sub_one_of_pos hρ_pos
      linarith [abs_nonneg (Real.log a)]
    · have hlog_neg : Real.log ρ < 0 := Real.log_neg hρ_pos h1
      have hloga_neg : Real.log a ≤ Real.log ρ := Real.log_le_log ha hρ
      rw [abs_of_neg hlog_neg, abs_of_neg (hloga_neg.trans_lt hlog_neg)]
      linarith
  have hlog_1ρ : |Real.log (1 + ρ)| ≤ ρ := by
    rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
    have hle := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + ρ)
    linarith
  have hlog_tot :
      |-(ρ + 3 * Real.log ρ - Real.log (1 + ρ) + 2⁻¹ * Real.log (2 / Real.pi))| ≤
        (3 * |Real.log a| + 2⁻¹ * |Real.log (2 / Real.pi)|) + 5 * ρ := by
    rw [abs_neg]
    have htri1 := abs_add_le
      (ρ + 3 * Real.log ρ - Real.log (1 + ρ)) (2⁻¹ * Real.log (2 / Real.pi))
    have htri2 := abs_sub (ρ + 3 * Real.log ρ) (Real.log (1 + ρ))
    have htri3 := abs_add_le ρ (3 * Real.log ρ)
    rw [abs_of_pos hρ_pos, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at htri3
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)] at htri1
    linarith
  have hexp1 : Real.exp (-ρ) ≤ Real.exp ((-1 / 2) * ρ) :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp2 : ρ * Real.exp (-ρ) ≤ 2 * Real.exp ((-1 / 2) * ρ) := by
    have hle : ρ / 2 ≤ Real.exp (ρ / 2) :=
      (by linarith : ρ / 2 ≤ ρ / 2 + 1).trans (Real.add_one_le_exp (ρ / 2))
    calc
      ρ * Real.exp (-ρ) = 2 * (ρ / 2) * Real.exp (-ρ) := by ring
      _ ≤ 2 * Real.exp (ρ / 2) * Real.exp (-ρ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
      _ = 2 * Real.exp ((-1 / 2) * ρ) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : 0 < Real.sqrt (Real.pi / 2) * Real.exp (-ρ) * (1 + ρ) / ρ ^ 2)]
  calc
    (Real.sqrt (Real.pi / 2) * Real.exp (-ρ) * (1 + ρ) / ρ ^ 2) *
        |-(ρ + 3 * Real.log ρ - Real.log (1 + ρ) + 2⁻¹ * Real.log (2 / Real.pi))|
        = Real.sqrt (Real.pi / 2) * ((1 + ρ) / ρ ^ 2) * Real.exp (-ρ) *
            |-(ρ + 3 * Real.log ρ - Real.log (1 + ρ) + 2⁻¹ * Real.log (2 / Real.pi))| := by ring
    _ ≤ Real.sqrt (Real.pi / 2) * ((1 + a) / a ^ 2) * Real.exp (-ρ) *
          ((3 * |Real.log a| + 2⁻¹ * |Real.log (2 / Real.pi)|) + 5 * ρ) := by
      refine mul_le_mul ?_ hlog_tot (abs_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrat (by positivity)) (Real.exp_nonneg _)
    _ = Real.sqrt (Real.pi / 2) * ((1 + a) / a ^ 2) *
          ((3 * |Real.log a| + 2⁻¹ * |Real.log (2 / Real.pi)|) * Real.exp (-ρ) +
            5 * (ρ * Real.exp (-ρ))) := by ring
    _ ≤ Real.sqrt (Real.pi / 2) * ((1 + a) / a ^ 2) *
          ((3 * |Real.log a| + 2⁻¹ * |Real.log (2 / Real.pi)|) * Real.exp ((-1 / 2) * ρ) +
            5 * (2 * Real.exp ((-1 / 2) * ρ))) := by
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ (by linarith)) (by positivity)
      exact mul_le_mul_of_nonneg_left hexp1 (by positivity)
    _ = (Real.sqrt (Real.pi / 2) * ((1 + a) / a ^ 2) *
          (3 * |Real.log a| + 2⁻¹ * |Real.log (2 / Real.pi)| + 10)) *
          Real.exp ((-1 / 2) * ρ) := by ring

private lemma integrableOn_besselK_three_halves_div_sqrt_mul_log {a : ℝ} (ha : 0 < a) :
    IntegrableOn
      (fun ρ : ℝ ↦
        (Real.besselK (3 / 2) ρ / Real.sqrt ρ) *
          Real.log (Real.besselK (3 / 2) ρ / ρ ^ (3 / 2 : ℝ)))
      (Ioi a) := by
  set C : ℝ := Real.sqrt (Real.pi / 2) * ((1 + a) / a ^ 2) *
    (3 * |Real.log a| + 2⁻¹ * |Real.log (2 / Real.pi)| + 10)
  have hcont : ContinuousOn
      (fun ρ : ℝ ↦
        (Real.besselK (3 / 2) ρ / Real.sqrt ρ) *
          Real.log (Real.besselK (3 / 2) ρ / ρ ^ (3 / 2 : ℝ)))
      (Ioi a) := by
    refine ContinuousOn.congr (f := fun ρ : ℝ ↦
      (Real.sqrt (Real.pi / 2) * Real.exp (-ρ) * (1 + ρ) / ρ ^ 2) *
        (-(ρ + 3 * Real.log ρ - Real.log (1 + ρ) + 2⁻¹ * Real.log (2 / Real.pi)))) ?_
      fun ρ (hρ : a < ρ) ↦ by
        dsimp
        rw [besselK_three_halves_div_sqrt (ha.trans hρ),
          log_besselK_three_halves_div_rpow (ha.trans hρ)]
    have h1 : ∀ ρ ∈ Ioi a, ρ ^ 2 ≠ 0 := fun ρ (hρ : a < ρ) ↦ pow_ne_zero 2 (ha.trans hρ).ne'
    have h2 : ∀ ρ ∈ Ioi a, ρ ≠ 0 := fun ρ (hρ : a < ρ) ↦ (ha.trans hρ).ne'
    have h3 : ∀ ρ ∈ Ioi a, 1 + ρ ≠ 0 := fun ρ (hρ : a < ρ) ↦ by linarith [ha.trans hρ]
    fun_prop (disch := assumption)
  refine ((integrableOn_exp_mul_Ioi (by norm_num : (-1 / 2 : ℝ) < 0) a).const_mul C).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ (hρ : a < ρ)
  exact norm_besselK_three_halves_div_sqrt_mul_log_le ha hρ.le

/-- Appendix B modified-Bessel logarithmic integral formula: for
every $a > 0$,
$$\int_a^\infty \frac{K_{3/2}(\rho)}{\rho^{1/2}}
\log\left(\frac{K_{3/2}(\rho)}{\rho^{3/2}}\right)\mathrm{d}\rho =
\sqrt{\frac{\pi}{2}}\left(e\,\mathrm{Ei}(-1-a) - 3\,\mathrm{Ei}(-a) - e^{-a} -
(2a)^{-1} e^{-a}\left(6\log a - 2\log(1+a) + 6 + \log\frac{2}{\pi}\right)\right).$$ -/
theorem integral_Ioi_besselK_three_halves_div_sqrt_mul_log {a : ℝ} (ha : 0 < a) :
    ∫ ρ in Ioi a,
        (Real.besselK (3 / 2) ρ / Real.sqrt ρ) *
          Real.log (Real.besselK (3 / 2) ρ / ρ ^ (3 / 2 : ℝ)) =
      Real.sqrt (Real.pi / 2) *
        (Real.exp 1 * Real.cauchyExpIntegral (-1 - a) -
          3 * Real.cauchyExpIntegral (-a) - Real.exp (-a) -
          (2 * a)⁻¹ * Real.exp (-a) *
            (6 * Real.log a - 2 * Real.log (1 + a) + 6 + Real.log (2 / Real.pi))) := by
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun ρ (hρ : a ≤ ρ) ↦ hasDerivAt_besselKLogPrimitive (ha.trans_le hρ))
    (integrableOn_besselK_three_halves_div_sqrt_mul_log ha)
    tendsto_besselKLogPrimitive_atTop
  rw [hftc, zero_sub, besselKLogPrimitive]
  ring

private lemma integrableOn_mul_vdfap3DRadial_mul_log {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    IntegrableOn
      (fun r : ℝ ↦ r * vdfap3DRadial u lam r * Real.log (vdfap3DRadial u lam r))
      (Ioi 0) := by
  set a : ℝ := |u| * lam
  have hu_pos : 0 < |u| := abs_pos.mpr hu
  have ha : 0 < a := mul_pos hu_pos hlam
  set C : ℝ := Real.sqrt (Real.pi / 2) * ((1 + a) / a ^ 2) *
    (3 * |Real.log a| + 2⁻¹ * |Real.log (2 / Real.pi)| + 10)
  have hcont : Continuous
      (fun r : ℝ ↦ r * vdfap3DRadial u lam r * Real.log (vdfap3DRadial u lam r)) := by
    have hrad_cont : Continuous (vdfap3DRadial u lam) := by
      have heq : vdfap3DRadial u lam = fun r : ℝ ↦
          Real.sqrt (Real.pi / 2) * Real.exp (-(|u| * Real.sqrt (r ^ 2 + lam ^ 2))) *
            (1 + |u| * Real.sqrt (r ^ 2 + lam ^ 2)) /
            (|u| * Real.sqrt (r ^ 2 + lam ^ 2)) ^ 3 :=
        funext (vdfap3DRadial_eq_exp hu hlam)
      rw [heq]
      have harg_ne : ∀ r : ℝ, (|u| * Real.sqrt (r ^ 2 + lam ^ 2)) ^ 3 ≠ 0 := fun r ↦ by
        positivity
      fun_prop (disch := assumption)
    exact (continuous_id.mul hrad_cont).mul
      (hrad_cont.log fun r ↦ (vdfap3DRadial_pos hu hlam r).ne')
  have hrate : (-1 / 2) * |u| < 0 := by linarith
  refine ((integrableOn_exp_mul_Ioi hrate 0).const_mul (|u|⁻¹ * C)).mono'
    hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  set ρ : ℝ := |u| * Real.sqrt (r ^ 2 + lam ^ 2)
  have hρ_ge_a : a ≤ ρ := by
    dsimp [a, ρ]
    refine mul_le_mul_of_nonneg_left ?_ hu_pos.le
    conv_lhs => rw [← Real.sqrt_sq hlam.le]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg r])
  have hρ_ge_ur : |u| * r ≤ ρ := by
    dsimp [ρ]
    refine mul_le_mul_of_nonneg_left ?_ hu_pos.le
    conv_lhs => rw [← Real.sqrt_sq hr.le]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg lam])
  have hρ_pos : 0 < ρ := ha.trans_le hρ_ge_a
  have h32 : ρ ^ (3 / 2 : ℝ) = ρ * Real.sqrt ρ := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add hρ_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hdiv : Real.besselK (3 / 2) ρ / ρ ^ (3 / 2 : ℝ) =
      (Real.besselK (3 / 2) ρ / Real.sqrt ρ) / ρ := by
    rw [h32, div_div, mul_comm]
  have hrewrite : r * vdfap3DRadial u lam r * Real.log (vdfap3DRadial u lam r) =
      (|u| * r / ρ) * |u|⁻¹ *
        ((Real.besselK (3 / 2) ρ / Real.sqrt ρ) *
          Real.log (Real.besselK (3 / 2) ρ / ρ ^ (3 / 2 : ℝ))) := by
    rw [vdfap3DRadial_def]
    change r * (Real.besselK (3 / 2) ρ / ρ ^ (3 / 2 : ℝ)) *
        Real.log (Real.besselK (3 / 2) ρ / ρ ^ (3 / 2 : ℝ)) = _
    nth_rw 1 [hdiv]
    field_simp [hu_pos.ne', hρ_pos.ne', (Real.sqrt_pos.mpr hρ_pos).ne']
  rw [hrewrite, norm_mul, norm_mul,
    Real.norm_of_nonneg (by positivity : 0 ≤ |u| * r / ρ),
    Real.norm_of_nonneg (by positivity : 0 ≤ |u|⁻¹)]
  have hrat_le : |u| * r / ρ ≤ 1 := (div_le_one hρ_pos).mpr hρ_ge_ur
  have hexp_le : Real.exp ((-1 / 2) * ρ) ≤ Real.exp (((-1 / 2) * |u|) * r) :=
    Real.exp_le_exp.mpr (by linarith)
  calc
    (|u| * r / ρ) * |u|⁻¹ *
        ‖(Real.besselK (3 / 2) ρ / Real.sqrt ρ) *
          Real.log (Real.besselK (3 / 2) ρ / ρ ^ (3 / 2 : ℝ))‖
        ≤ 1 * |u|⁻¹ * (C * Real.exp ((-1 / 2) * ρ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hrat_le (by positivity))
        (norm_besselK_three_halves_div_sqrt_mul_log_le ha hρ_ge_a)
        (norm_nonneg _) (by positivity)
    _ ≤ (|u|⁻¹ * C) * Real.exp (((-1 / 2) * |u|) * r) := by
      rw [one_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hexp_le (by positivity)

private lemma hasDerivAt_vdfapArg_radial {u lam : ℝ} (hlam : 0 < lam) (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ |u| * Real.sqrt (x ^ 2 + lam ^ 2))
      (|u| * r / Real.sqrt (r ^ 2 + lam ^ 2)) r := by
  have hpos : 0 < r ^ 2 + lam ^ 2 := by positivity
  have hd_sq : HasDerivAt (fun x : ℝ ↦ x ^ 2 + lam ^ 2) (2 * r) r := by
    simpa using ((hasDerivAt_pow 2 r).add_const (lam ^ 2)).congr_deriv (by ring)
  refine ((hd_sq.sqrt hpos.ne').const_mul |u|).congr_deriv ?_
  field_simp [(Real.sqrt_pos.mpr hpos).ne']

private lemma tendsto_vdfapArg_radial_atTop {u : ℝ} (hu : u ≠ 0) (lam : ℝ) :
    Tendsto (fun r : ℝ ↦ |u| * Real.sqrt (r ^ 2 + lam ^ 2)) atTop atTop := by
  have hu_pos : 0 < |u| := abs_pos.mpr hu
  refine Tendsto.const_mul_atTop hu_pos ?_
  refine Filter.tendsto_atTop_mono (f := id) (fun r ↦ ?_) tendsto_id
  calc
    r ≤ |r| := le_abs_self r
    _ = Real.sqrt (r ^ 2) := (Real.sqrt_sq_eq_abs r).symm
    _ ≤ Real.sqrt (r ^ 2 + lam ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg lam])

/-- Appendix B change-of-variables formula: for $u \ne 0$ and
$\lambda > 0$, substituting $\rho = |u|\sqrt{r^2 + \lambda^2}$ transforms the radial entropy
integral into the modified-Bessel integral on $(|u|\lambda, \infty)$:
$$\int_0^\infty r\,f(r)\log f(r)\,\mathrm{d}r =
\int_{|u|\lambda}^\infty \frac{K_{3/2}(\rho)}{|u|^2 \rho^{1/2}}
\log\left(\frac{K_{3/2}(\rho)}{\rho^{3/2}}\right)\mathrm{d}\rho.$$ -/
theorem integral_Ioi_mul_vdfap3DRadial_mul_log {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    ∫ r in Ioi (0 : ℝ), r * vdfap3DRadial u lam r * Real.log (vdfap3DRadial u lam r) =
      ∫ ρ in Ioi (|u| * lam),
        (Real.besselK (3 / 2) ρ / (|u| ^ 2 * Real.sqrt ρ)) *
          Real.log (Real.besselK (3 / 2) ρ / ρ ^ (3 / 2 : ℝ)) := by
  have hu_pos : 0 < |u| := abs_pos.mpr hu
  have ha : 0 < |u| * lam := mul_pos hu_pos hlam
  let F : ℝ → ℝ := fun r ↦
    (|u| ^ 2)⁻¹ * besselKLogPrimitive (|u| * Real.sqrt (r ^ 2 + lam ^ 2))
  have hF_deriv : ∀ r ∈ Ici (0 : ℝ),
      HasDerivAt F (r * vdfap3DRadial u lam r * Real.log (vdfap3DRadial u lam r)) r := by
    intro r _
    set ρ : ℝ := |u| * Real.sqrt (r ^ 2 + lam ^ 2)
    have hρ : 0 < ρ := mul_pos hu_pos (Real.sqrt_pos.mpr (by positivity))
    have hcomp := (hasDerivAt_besselKLogPrimitive hρ).comp r (hasDerivAt_vdfapArg_radial hlam r)
    refine (hcomp.const_mul (|u| ^ 2)⁻¹).congr_deriv ?_
    have h32 : ρ ^ (3 / 2 : ℝ) = ρ * Real.sqrt ρ := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add hρ, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have hdiv : Real.besselK (3 / 2) ρ / ρ ^ (3 / 2 : ℝ) =
        (Real.besselK (3 / 2) ρ / Real.sqrt ρ) / ρ := by
      rw [h32, div_div, mul_comm]
    have harg_div : |u| * r / Real.sqrt (r ^ 2 + lam ^ 2) = |u| ^ 2 * r / ρ := by
      dsimp [ρ]
      field_simp [hu_pos.ne', (Real.sqrt_pos.mpr (by positivity : 0 < r ^ 2 + lam ^ 2)).ne']
    rw [vdfap3DRadial_def]
    change (|u| ^ 2)⁻¹ *
        ((Real.besselK (3 / 2) ρ / Real.sqrt ρ) *
          Real.log (Real.besselK (3 / 2) ρ / ρ ^ (3 / 2 : ℝ)) *
          (|u| * r / Real.sqrt (r ^ 2 + lam ^ 2))) =
      r * (Real.besselK (3 / 2) ρ / ρ ^ (3 / 2 : ℝ)) *
        Real.log (Real.besselK (3 / 2) ρ / ρ ^ (3 / 2 : ℝ))
    rw [harg_div]
    nth_rw 2 [hdiv]
    field_simp [hu_pos.ne', hρ.ne', (Real.sqrt_pos.mpr hρ).ne']
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    have h := (tendsto_besselKLogPrimitive_atTop.comp
      (tendsto_vdfapArg_radial_atTop hu lam)).const_mul (|u| ^ 2)⁻¹
    rw [mul_zero] at h
    exact h
  have hlhs := integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv
    (integrableOn_mul_vdfap3DRadial_mul_log hu hlam) hF_lim
  have hF0 : F 0 = (|u| ^ 2)⁻¹ * besselKLogPrimitive (|u| * lam) := by
    dsimp [F]
    have h0 : (0 : ℝ) ^ 2 + lam ^ 2 = lam ^ 2 := by ring
    rw [h0, Real.sqrt_sq hlam.le]
  have hrhs_pull :
      ∫ ρ in Ioi (|u| * lam),
        (Real.besselK (3 / 2) ρ / (|u| ^ 2 * Real.sqrt ρ)) *
          Real.log (Real.besselK (3 / 2) ρ / ρ ^ (3 / 2 : ℝ)) =
      (|u| ^ 2)⁻¹ * ∫ ρ in Ioi (|u| * lam),
        (Real.besselK (3 / 2) ρ / Real.sqrt ρ) *
          Real.log (Real.besselK (3 / 2) ρ / ρ ^ (3 / 2 : ℝ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ ?_
    ring
  have hrhs_ftc := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun ρ (hρ : |u| * lam ≤ ρ) ↦ hasDerivAt_besselKLogPrimitive (ha.trans_le hρ))
    (integrableOn_besselK_three_halves_div_sqrt_mul_log ha)
    tendsto_besselKLogPrimitive_atTop
  rw [hlhs, hF0, hrhs_pull, hrhs_ftc]
  ring

/-! ### Unit mass of `vdfapDensity 2 u lam` and Appendix B entropy decomposition -/

/-- Exact polar radial integral of `vdfap3DRadial u lam`: for $u \ne 0$ and $\lambda > 0$,
$$\int_0^\infty r\,f(r)\,\mathrm{d}r = \frac{1}{2\pi c}.$$ -/
theorem integral_Ioi_mul_vdfap3DRadial {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    ∫ r in Ioi (0 : ℝ), r * vdfap3DRadial u lam r =
      (2 * Real.pi * vdfap3DConst u lam)⁻¹ := by
  have hu_pos : 0 < |u| := abs_pos.mpr hu
  let G : ℝ → ℝ := fun r ↦
    -Real.sqrt (Real.pi / 2) * Real.exp (-(|u| * Real.sqrt (r ^ 2 + lam ^ 2))) /
      (|u| ^ 2 * (|u| * Real.sqrt (r ^ 2 + lam ^ 2)))
  have hG_deriv : ∀ r ∈ Ici (0 : ℝ), HasDerivAt G (r * vdfap3DRadial u lam r) r := by
    intro r _
    set ρ : ℝ := |u| * Real.sqrt (r ^ 2 + lam ^ 2)
    have hρ : 0 < ρ := mul_pos hu_pos (Real.sqrt_pos.mpr (by positivity))
    have hd_inner : HasDerivAt
        (fun x : ℝ ↦ -Real.sqrt (Real.pi / 2) * Real.exp (-x) / (|u| ^ 2 * x))
        (Real.sqrt (Real.pi / 2) * Real.exp (-ρ) * (1 + ρ) / (|u| ^ 2 * ρ ^ 2)) ρ := by
      have hd_num : HasDerivAt (fun x : ℝ ↦ -Real.sqrt (Real.pi / 2) * Real.exp (-x))
          (Real.sqrt (Real.pi / 2) * Real.exp (-ρ)) ρ := by
        refine (((hasDerivAt_neg ρ).exp).const_mul (-Real.sqrt (Real.pi / 2))).congr_deriv ?_
        ring
      have hd_den : HasDerivAt (fun x : ℝ ↦ |u| ^ 2 * x) (|u| ^ 2) ρ := by
        simpa only [mul_one, id_eq] using (hasDerivAt_id ρ).const_mul (|u| ^ 2)
      refine (hd_num.div hd_den (by positivity)).congr_deriv ?_
      field_simp [hu_pos.ne', hρ.ne']
      ring
    refine (hd_inner.comp r (hasDerivAt_vdfapArg_radial hlam r)).congr_deriv ?_
    rw [vdfap3DRadial_eq_exp hu hlam r]
    have hρ_def : |u| * Real.sqrt (r ^ 2 + lam ^ 2) = ρ := rfl
    rw [hρ_def]
    field_simp [hu_pos.ne', hρ.ne',
      (Real.sqrt_pos.mpr (by positivity : 0 < r ^ 2 + lam ^ 2)).ne']
    rw [← hρ_def]
    ring
  have hG_nonneg : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ r * vdfap3DRadial u lam r := fun r hr ↦
    mul_nonneg hr.le (vdfap3DRadial_pos hu hlam r).le
  have hG_lim : Tendsto G atTop (𝓝 0) := by
    have hinner : Tendsto
        (fun ρ : ℝ ↦ -Real.sqrt (Real.pi / 2) * Real.exp (-ρ) / (|u| ^ 2 * ρ))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun ρ : ℝ ↦ Real.exp (-ρ) * (|u| ^ 2 * ρ)⁻¹) atTop (𝓝 0) := by
        simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul
          (tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop (sq_pos_of_pos hu_pos) tendsto_id))
      have h2 := h1.const_mul (-Real.sqrt (Real.pi / 2))
      rw [mul_zero] at h2
      exact h2.congr fun ρ ↦ by ring
    exact hinner.comp (tendsto_vdfapArg_radial_atTop hu lam)
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hG_deriv hG_nonneg hG_lim, zero_sub]
  dsimp [G]
  have h0 : (0 : ℝ) ^ 2 + lam ^ 2 = lam ^ 2 := by ring
  rw [h0, Real.sqrt_sq hlam.le, vdfap3DConst_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt : Real.sqrt (Real.pi / 2) = Real.sqrt (2 * Real.pi ^ 3) / (2 * Real.pi) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.pi),
      ← Real.sqrt_div (by positivity : 0 ≤ 2 * Real.pi ^ 3)]
    congr 1
    field_simp [hpi.ne']
  rw [hsqrt, show |u| * lam = lam * |u| by ring, Real.exp_neg]
  field_simp [hu_pos.ne', hlam.ne', hpi.ne', (Real.exp_pos (lam * |u|)).ne',
    (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi ^ 3)).ne']

/-- Unit total mass of the 3D ($d = 2$) VDFAP probability density function on
`EuclideanSpace ℝ (Fin 2)` for $u \ne 0$ and $\lambda > 0$:
$$\int_{\mathbb{R}^2} f^{(2)}_{\boldsymbol{N}}(\boldsymbol{n})\,\mathrm{d}\boldsymbol{n} = 1.$$ -/
theorem integral_vdfapDensity_two_eq_one {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    ∫ n : EuclideanSpace ℝ (Fin 2), vdfapDensity 2 u lam n = 1 := by
  have heq : (fun n : EuclideanSpace ℝ (Fin 2) ↦ vdfapDensity 2 u lam n) =
      fun n ↦ vdfap3DConst u lam * vdfap3DRadial u lam ‖n‖ :=
    funext (vdfapDensity_two_eq_mul u lam)
  rw [heq, integral_radial_fin_two (fun r ↦ vdfap3DConst u lam * vdfap3DRadial u lam r)]
  have hpull :
      ∫ r in Ioi (0 : ℝ), r * (vdfap3DConst u lam * vdfap3DRadial u lam r) =
        vdfap3DConst u lam * ∫ r in Ioi (0 : ℝ), r * vdfap3DRadial u lam r := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by ring
  rw [hpull, integral_Ioi_mul_vdfap3DRadial hu hlam]
  have hc : vdfap3DConst u lam ≠ 0 := (vdfap3DConst_pos hu hlam).ne'
  field_simp [Real.pi_pos.ne', hc]

/-- For $u \ne 0$ and $\lambda > 0$, `vdfapMeasure 2 u lam` is a Borel probability measure on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isProbabilityMeasure_vdfapMeasure_two {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    IsProbabilityMeasure (vdfapMeasure 2 u lam) := by
  constructor
  rw [vdfapMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_vdfapDensity 2 hu hlam)
      (Eventually.of_forall (vdfapDensity_nonneg 2 hu hlam)),
    integral_vdfapDensity_two_eq_one hu hlam, ENNReal.ofReal_one]

private lemma integrableOn_mul_vdfap3DRadial {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    IntegrableOn (fun r : ℝ ↦ r * vdfap3DRadial u lam r) (Ioi 0) := by
  rw [← integrable_radial_fin_two_iff]
  have h := (integrable_vdfapDensity 2 hu hlam).const_mul (vdfap3DConst u lam)⁻¹
  refine h.congr (Eventually.of_forall fun n ↦ ?_)
  dsimp
  rw [vdfapDensity_two_eq_mul, inv_mul_cancel_left₀ (vdfap3DConst_pos hu hlam).ne']

/-- Lebesgue integrability of the differential-entropy integrand
$\boldsymbol{n} \mapsto f^{(2)}_{\boldsymbol{N}}(\boldsymbol{n})
\log f^{(2)}_{\boldsymbol{N}}(\boldsymbol{n})$ on `EuclideanSpace ℝ (Fin 2)` for $u \ne 0$ and
$\lambda > 0$. -/
theorem integrable_vdfapDensity_two_mul_log {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    Integrable
      (fun n : EuclideanSpace ℝ (Fin 2) ↦
        vdfapDensity 2 u lam n * Real.log (vdfapDensity 2 u lam n))
      volume := by
  let g : ℝ → ℝ := fun r ↦
    (vdfap3DConst u lam * vdfap3DRadial u lam r) *
      Real.log (vdfap3DConst u lam * vdfap3DRadial u lam r)
  have heq :
      (fun n : EuclideanSpace ℝ (Fin 2) ↦
        vdfapDensity 2 u lam n * Real.log (vdfapDensity 2 u lam n)) =
      fun n ↦ g ‖n‖ := funext fun n ↦ by
    dsimp [g]
    rw [vdfapDensity_two_eq_mul]
  rw [heq, integrable_radial_fin_two_iff]
  have h1 := integrableOn_mul_vdfap3DRadial hu hlam
  have h2 := integrableOn_mul_vdfap3DRadial_mul_log hu hlam
  have hcomb : IntegrableOn
      (fun r : ℝ ↦
        (vdfap3DConst u lam * Real.log (vdfap3DConst u lam)) * (r * vdfap3DRadial u lam r) +
          vdfap3DConst u lam *
            (r * vdfap3DRadial u lam r * Real.log (vdfap3DRadial u lam r)))
      (Ioi 0) :=
    (h1.const_mul (vdfap3DConst u lam * Real.log (vdfap3DConst u lam))).add
      (h2.const_mul (vdfap3DConst u lam))
  refine hcomb.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
  dsimp [g]
  rw [Real.log_mul (vdfap3DConst_pos hu hlam).ne' (vdfap3DRadial_pos hu hlam r).ne']
  ring

/-- Appendix B polar-coordinate decomposition of the 3D VDFAP differential entropy: for $u \ne
0$ and $\lambda > 0$,
$$-\int_{\mathbb{R}^2} f^{(2)}_{\boldsymbol{N}}(\boldsymbol{n})
\log f^{(2)}_{\boldsymbol{N}}(\boldsymbol{n})\,\mathrm{d}\boldsymbol{n} =
-\log c - 2\pi c \int_0^\infty r\,f(r)\log f(r)\,\mathrm{d}r.$$ -/
theorem neg_integral_vdfapDensity_two_mul_log_eq_sub {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    -∫ n : EuclideanSpace ℝ (Fin 2),
        vdfapDensity 2 u lam n * Real.log (vdfapDensity 2 u lam n) =
      -Real.log (vdfap3DConst u lam) -
        2 * Real.pi * vdfap3DConst u lam *
          ∫ r in Ioi (0 : ℝ), r * vdfap3DRadial u lam r * Real.log (vdfap3DRadial u lam r) := by
  let g : ℝ → ℝ := fun r ↦
    (vdfap3DConst u lam * vdfap3DRadial u lam r) *
      Real.log (vdfap3DConst u lam * vdfap3DRadial u lam r)
  have heq :
      (fun n : EuclideanSpace ℝ (Fin 2) ↦
        vdfapDensity 2 u lam n * Real.log (vdfapDensity 2 u lam n)) =
      fun n ↦ g ‖n‖ := funext fun n ↦ by
    dsimp [g]
    rw [vdfapDensity_two_eq_mul]
  rw [heq, integral_radial_fin_two g]
  have h1 := integrableOn_mul_vdfap3DRadial hu hlam
  have h2 := integrableOn_mul_vdfap3DRadial_mul_log hu hlam
  have hsplit :
      ∫ r in Ioi (0 : ℝ), r * g r =
        (vdfap3DConst u lam * Real.log (vdfap3DConst u lam)) *
          (∫ r in Ioi (0 : ℝ), r * vdfap3DRadial u lam r) +
        vdfap3DConst u lam *
          ∫ r in Ioi (0 : ℝ), r * vdfap3DRadial u lam r * Real.log (vdfap3DRadial u lam r) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (h1.const_mul _) (h2.const_mul _)]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    dsimp [g]
    rw [Real.log_mul (vdfap3DConst_pos hu hlam).ne' (vdfap3DRadial_pos hu hlam r).ne']
    ring
  rw [hsplit, integral_Ioi_mul_vdfap3DRadial hu hlam]
  have hc : vdfap3DConst u lam ≠ 0 := (vdfap3DConst_pos hu hlam).ne'
  field_simp [Real.pi_pos.ne', hc]
  ring

/-- Closed-form integral evaluation of the 3D ($d = 2$) VDFAP differential entropy
(`\label{eq:diff-ent-3D-VDFAP}`, Appendix B `\label{sec:appen-DE}`): for $u \ne 0$ and
$\lambda > 0$,
$$-\int_{\mathbb{R}^2} f^{(2)}_{\boldsymbol{N}}(\boldsymbol{n})
\log f^{(2)}_{\boldsymbol{N}}(\boldsymbol{n})\,\mathrm{d}\boldsymbol{n} =
\mathrm{vdfap3DDiffEntropyFormula}(u, \lambda).$$ -/
theorem neg_integral_vdfapDensity_two_mul_log {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    -∫ n : EuclideanSpace ℝ (Fin 2),
        vdfapDensity 2 u lam n * Real.log (vdfapDensity 2 u lam n) =
      vdfap3DDiffEntropyFormula u lam := by
  have hu_pos : 0 < |u| := abs_pos.mpr hu
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha : 0 < |u| * lam := mul_pos hu_pos hlam
  rw [neg_integral_vdfapDensity_two_mul_log_eq_sub hu hlam,
    integral_Ioi_mul_vdfap3DRadial_mul_log hu hlam]
  have hpull :
      ∫ ρ in Ioi (|u| * lam),
        (Real.besselK (3 / 2) ρ / (|u| ^ 2 * Real.sqrt ρ)) *
          Real.log (Real.besselK (3 / 2) ρ / ρ ^ (3 / 2 : ℝ)) =
      (|u| ^ 2)⁻¹ * ∫ ρ in Ioi (|u| * lam),
        (Real.besselK (3 / 2) ρ / Real.sqrt ρ) *
          Real.log (Real.besselK (3 / 2) ρ / ρ ^ (3 / 2 : ℝ)) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ by ring
  rw [hpull, integral_Ioi_besselK_three_halves_div_sqrt_mul_log ha]
  have hlogc :
      Real.log (vdfap3DConst u lam) =
        Real.log lam - 2⁻¹ * Real.log (2 * Real.pi ^ 3) + 3 * Real.log |u| + lam * |u| := by
    rw [vdfap3DConst_def, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_div hlam.ne' (by positivity),
      Real.log_sqrt (by positivity), Real.log_pow, Real.log_exp]
    ring
  have h2pic :
      2 * Real.pi * vdfap3DConst u lam * (|u| ^ 2)⁻¹ * Real.sqrt (Real.pi / 2) =
        lam * |u| * Real.exp (lam * |u|) := by
    rw [vdfap3DConst_def]
    have hsqrt : Real.sqrt (Real.pi / 2) = Real.sqrt (2 * Real.pi ^ 3) / (2 * Real.pi) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.pi),
        ← Real.sqrt_div (by positivity : 0 ≤ 2 * Real.pi ^ 3)]
      congr 1
      field_simp [hpi.ne']
    rw [hsqrt]
    field_simp [hu_pos.ne', hpi.ne',
      (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi ^ 3)).ne']
  rw [hlogc, show 2 * Real.pi * vdfap3DConst u lam *
      ((|u| ^ 2)⁻¹ * (Real.sqrt (Real.pi / 2) *
        (Real.exp 1 * Real.cauchyExpIntegral (-1 - |u| * lam) -
          3 * Real.cauchyExpIntegral (-(|u| * lam)) - Real.exp (-(|u| * lam)) -
          (2 * (|u| * lam))⁻¹ * Real.exp (-(|u| * lam)) *
            (6 * Real.log (|u| * lam) - 2 * Real.log (1 + |u| * lam) + 6 +
              Real.log (2 / Real.pi))))) =
      (2 * Real.pi * vdfap3DConst u lam * (|u| ^ 2)⁻¹ * Real.sqrt (Real.pi / 2)) *
        (Real.exp 1 * Real.cauchyExpIntegral (-1 - |u| * lam) -
          3 * Real.cauchyExpIntegral (-(|u| * lam)) - Real.exp (-(|u| * lam)) -
          (2 * (|u| * lam))⁻¹ * Real.exp (-(|u| * lam)) *
            (6 * Real.log (|u| * lam) - 2 * Real.log (1 + |u| * lam) + 6 +
              Real.log (2 / Real.pi))) by ring,
    h2pic, vdfap3DDiffEntropyFormula_def]
  have hlog_pi3 : Real.log (2 * Real.pi ^ 3) = Real.log 2 + 3 * Real.log Real.pi := by
    rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]
    ring
  have hlog_2pi : Real.log (2 / Real.pi) = Real.log 2 - Real.log Real.pi :=
    Real.log_div two_ne_zero hpi.ne'
  have hlog_2pie3 : Real.log (2 * Real.pi * Real.exp 3) =
      Real.log 2 + Real.log Real.pi + 3 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul two_ne_zero hpi.ne',
      Real.log_exp]
  have hlog_ulam : Real.log (|u| * lam) = Real.log |u| + Real.log lam :=
    Real.log_mul hu_pos.ne' hlam.ne'
  rw [hlog_pi3, hlog_2pi, hlog_2pie3, hlog_ulam,
    show |u| * lam = lam * |u| by ring, show -(lam * |u|) = -lam * |u| by ring,
    show Real.exp (-lam * |u|) = (Real.exp (lam * |u|))⁻¹ by
      rw [show -lam * |u| = -(lam * |u|) by ring, Real.exp_neg]]
  field_simp [hu_pos.ne', hlam.ne', (Real.exp_pos (lam * |u|)).ne']
  ring

/-- Closed-form Lebesgue differential entropy `InformationTheory.multivariateDiffEntropy` of the
3D ($d = 2$) VDFAP probability measure `vdfapMeasure 2 u lam`:
for $u \ne 0$ and $\lambda > 0$,
$$h\left(\mathrm{VDFAP}^{(2)}(u, \lambda)\right) =
\log(2\pi e^3) + 2\log\lambda - \log(1 + \lambda|u|) -
\lambda|u|e^{\lambda|u|}\left(e\,\mathrm{Ei}(-1-\lambda|u|) -
3\,\mathrm{Ei}(-\lambda|u|)\right).$$ -/
theorem multivariateDiffEntropy_vdfapMeasure_two {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    InformationTheory.multivariateDiffEntropy (vdfapMeasure 2 u lam) =
      (vdfap3DDiffEntropyFormula u lam : EReal) := by
  have hae :
      (fun n : EuclideanSpace ℝ (Fin 2) ↦
        ((vdfapMeasure 2 u lam).rnDeriv volume n).toReal *
          Real.log ((vdfapMeasure 2 u lam).rnDeriv volume n).toReal) =ᵐ[volume]
      fun n ↦ vdfapDensity 2 u lam n * Real.log (vdfapDensity 2 u lam n) := by
    filter_upwards [toReal_rnDeriv_vdfapMeasure 2 hu hlam] with n hn
    rw [hn]
  have hint :
      Integrable
        (fun n : EuclideanSpace ℝ (Fin 2) ↦
          ((vdfapMeasure 2 u lam).rnDeriv volume n).toReal *
            Real.log ((vdfapMeasure 2 u lam).rnDeriv volume n).toReal)
        volume :=
    (integrable_vdfapDensity_two_mul_log hu hlam).congr hae.symm
  rw [InformationTheory.multivariateDiffEntropy_def,
    InformationTheory.relDiffEntropy_of_integrable (absolutelyContinuous_vdfapMeasure 2 u lam) hint,
    integral_congr_ae hae, neg_integral_vdfapDensity_two_mul_log hu hlam]

end Papers.arxiv_2305_02706

end
