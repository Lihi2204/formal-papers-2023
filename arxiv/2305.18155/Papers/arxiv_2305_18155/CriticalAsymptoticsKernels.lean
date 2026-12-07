module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malte Henkel, Stoimen Stoimenov, "Dynamical
   symmetries in the non-equilibrium dynamics of the directed spherical model", arXiv:2305.18155
   (v2), https://arxiv.org/abs/2305.18155v2, DOI: https://doi.org/10.1016/j.nuclphysb.2023.116379.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18155.SmallPLaplace
import PaperLib.Analysis.LaplaceTransform.Quadrant.Monomial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Critical-Temperature Beta-Laplace Kernels (`arXiv:2305.18155v2`)

Unified Beta-Laplace kernel infrastructure for the $T = T_c(d)$ asymptotics of Henkel and
Stoimenov, *Dynamical symmetries in the non-equilibrium dynamics of the directed spherical model*
(`arXiv:2305.18155v2`, *Nucl. Phys. B* **997**, 116379 (2023)):

- `betaLaplaceKernel` (`betaLaplaceKernel_def`): unified representation
  $J(c, t) = \mathrm{B}(c, 1/2)^{-1} \int_0^1 e^{-8 t u} u^{c - 1} (1 - u)^{-1/2}\,du$ of
  `auxF` ($e^{-4t} I_0(4t)$) and `auxA` (${}_1F_1((1+\alpha)/2, (2+\alpha)/2; -8t)$), with
  positivity (`betaLaplaceKernel_pos`), value at zero (`betaLaplaceKernel_zero`), upper bound
  (`betaLaplaceKernel_le_one`), exact derivative (`hasDerivAt_betaLaplaceKernel`), and two-sided
  $(1 + t)^{-c}$ bounds (`betaLaplaceKernel_bounds`).
- `betaAsympConst` (`betaAsympConst_def`, `betaAsympConst_pos`, `betaAsympConst_add_one`,
  `betaAsympConst_one_half`) and `betaLaplaceKernel_asymptotic`: 1st-order large-$t$ asymptotic
  $J(c, t) = \beta_{\infty}(c) t^{-c} + O(t^{-c - 1})$.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_18155

open Filter MeasureTheory Set
open scoped Topology

/-- Unified Beta-Laplace kernel
$J(c, t) = \mathrm{B}(c, 1/2)^{-1} \int_0^1 e^{-8 t u} u^{c - 1} (1 - u)^{-1/2}\,du$. -/
def betaLaplaceKernel (c t : ℝ) : ℝ :=
  (ProbabilityTheory.beta c (1 / 2))⁻¹ *
    ∫ u in (0 : ℝ)..1, Real.exp (-8 * t * u) * u ^ (c - 1) * (1 - u) ^ (-1 / 2 : ℝ)

theorem betaLaplaceKernel_def (c t : ℝ) :
    betaLaplaceKernel c t = (ProbabilityTheory.beta c (1 / 2))⁻¹ *
      ∫ u in (0 : ℝ)..1, Real.exp (-8 * t * u) * u ^ (c - 1) * (1 - u) ^ (-1 / 2 : ℝ) := by
  unfold betaLaplaceKernel; rfl

private lemma intervalIntegrable_betaLaplace {c : ℝ} (hc : 0 < c) (t : ℝ) :
    IntervalIntegrable
      (fun u : ℝ => Real.exp (-8 * t * u) * u ^ (c - 1) * (1 - u) ^ (-1 / 2 : ℝ))
      volume 0 1 :=
  ((TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hc (by norm_num : (0 : ℝ) < 1 / 2)
    (u := 0) (v := 1) (by simp) (by simp)).continuousOn_mul (by fun_prop : ContinuousOn
      (fun u : ℝ => Real.exp (-8 * t * u)) (Set.uIcc 0 1))).congr
    fun _ _ => by ring_nf

/-- Positivity of `betaLaplaceKernel c t` for `0 < c`. -/
theorem betaLaplaceKernel_pos {c : ℝ} (hc : 0 < c) (t : ℝ) :
    0 < betaLaplaceKernel c t := by
  rw [betaLaplaceKernel_def]
  exact mul_pos (inv_pos.mpr (ProbabilityTheory.beta_pos hc (by norm_num)))
    (intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_betaLaplace hc t)
      (fun u hu => mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hu.1 _))
        (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _)) zero_lt_one)

/-- Value of `betaLaplaceKernel c 0` for `0 < c`. -/
theorem betaLaplaceKernel_zero {c : ℝ} (hc : 0 < c) : betaLaplaceKernel c 0 = 1 := by
  rw [betaLaplaceKernel_def]
  have h1 : ∫ u in (0 : ℝ)..1,
      Real.exp (-8 * 0 * u) * u ^ (c - 1) * (1 - u) ^ (-1 / 2 : ℝ) =
      ProbabilityTheory.beta c (1 / 2) := by
    have h := TauCeti.integral_rpow_mul_one_sub_rpow hc (by norm_num : (0 : ℝ) < 1 / 2)
    simpa [show (-1 / 2 : ℝ) = 1 / 2 - 1 by norm_num] using h
  rw [h1, inv_mul_cancel₀ (ProbabilityTheory.beta_pos hc (by norm_num)).ne']

/-- Upper bound `betaLaplaceKernel c t ≤ 1` for `0 < c` and `0 ≤ t`. -/
theorem betaLaplaceKernel_le_one {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) :
    betaLaplaceKernel c t ≤ 1 := by
  rw [betaLaplaceKernel_def]
  have hb := ProbabilityTheory.beta_pos hc (by norm_num : (0 : ℝ) < 1 / 2)
  refine (mul_le_mul_of_nonneg_left ((intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_betaLaplace hc t) (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hc
      (by norm_num : (0 : ℝ) < 1 / 2) (u := 0) (v := 1) (by simp) (by simp)) fun u hu => by
      rw [mul_assoc, show (-1 / 2 : ℝ) = 1 / 2 - 1 by norm_num]
      exact mul_le_of_le_one_left (mul_nonneg (Real.rpow_nonneg hu.1 _)
        (Real.rpow_nonneg (sub_nonneg.mpr hu.2) _))
        (Real.exp_le_one_iff.mpr (by nlinarith [hu.1, ht]))).trans_eq
    (TauCeti.integral_rpow_mul_one_sub_rpow hc (by norm_num)))
    (inv_nonneg.mpr hb.le)).trans_eq (inv_mul_cancel₀ hb.ne')

private lemma hasDerivWithinAt_sin_half_sq' (q : ℝ) :
    HasDerivWithinAt (fun x : ℝ => Real.sin (x / 2) ^ 2)
      (Real.sin (q / 2) * Real.cos (q / 2)) (Set.Ioo 0 Real.pi) q :=
  ((((hasDerivAt_id q).div_const 2).sin.pow 2).congr_deriv (by simp; ring)).hasDerivWithinAt

private lemma cos_eq_one_sub_two_sin_half_sq (x : ℝ) :
    Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
  have h := Real.cos_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h
  linarith [Real.sin_sq_add_cos_sq (x / 2)]

private lemma exp_neg_four_mul_besselI_eq_betaLaplaceKernel (t : ℝ) :
    Real.exp (-4 * t) * Real.besselI 0 (4 * t) = betaLaplaceKernel (1 / 2) t := by
  have hpi := integral_Icc_pi_exp_mul_cos t
  have heq : ∫ x in Set.Icc (-Real.pi) Real.pi,
      Real.exp (-4 * t) * Real.exp (4 * t * Real.cos x) =
      2 * ∫ x in (0 : ℝ)..Real.pi, Real.exp (-8 * t * Real.sin (x / 2) ^ 2) := by
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have h0 : (0 : ℝ) ∈ Set.uIcc (-Real.pi) Real.pi :=
      Set.mem_uIcc.mpr (Or.inl ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
    have hint : IntervalIntegrable
        (fun x => Real.exp (-4 * t) * Real.exp (4 * t * Real.cos x))
        volume (-Real.pi) Real.pi :=
      ((by fun_prop : Continuous fun x : ℝ =>
        Real.exp (-4 * t) * Real.exp (4 * t * Real.cos x))).intervalIntegrable _ _
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (Set.uIcc_subset_uIcc_left h0))
      (hint.mono_set (Set.uIcc_subset_uIcc_right h0))
    have hc := intervalIntegral.integral_comp_neg
      (fun x => Real.exp (-4 * t) * Real.exp (4 * t * Real.cos x)) (a := 0) (b := Real.pi)
    simp_rw [neg_zero, Real.cos_neg] at hc
    rw [← hsp, ← hc, ← two_mul]
    congr 1; refine intervalIntegral.integral_congr fun x _ => ?_
    rw [← Real.exp_add, cos_eq_one_sub_two_sin_half_sq x]; congr 1; ring
  have hsub : ∫ x in (0 : ℝ)..Real.pi, Real.exp (-8 * t * Real.sin (x / 2) ^ 2) =
      ∫ u in (0 : ℝ)..1, Real.exp (-8 * t * u) * u ^ ((1 / 2 : ℝ) - 1) *
        (1 - u) ^ (-1 / 2 : ℝ) := by
    have himg : (fun q : ℝ => Real.sin (q / 2) ^ 2) '' Set.Ioo 0 Real.pi = Set.Ioo 0 1 := by
      ext s; refine ⟨fun ⟨q, hq, h⟩ => h ▸ ⟨sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi
        (div_pos hq.1 two_pos) (by linarith [hq.2, Real.pi_pos])), by
        have hlt := Real.strictMonoOn_sin
          ⟨by linarith [hq.1, Real.pi_pos], by linarith [hq.2]⟩
          ⟨by linarith [Real.pi_pos], le_rfl⟩ (by linarith [hq.2] : q / 2 < Real.pi / 2)
        rw [Real.sin_pi_div_two] at hlt
        nlinarith [Real.sin_pos_of_pos_of_lt_pi (div_pos hq.1 two_pos)
          (by linarith [hq.2, Real.pi_pos])]⟩, fun ⟨hs0, hs1⟩ => ?_⟩
      have hrt1 : Real.sqrt s < 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hs0.le hs1
      have harc := Real.arcsin_lt_arcsin (by linarith [Real.sqrt_nonneg s]) hrt1 le_rfl
      rw [Real.arcsin_one] at harc
      exact ⟨2 * Real.arcsin (Real.sqrt s),
        ⟨by linarith [Real.arcsin_pos.mpr (Real.sqrt_pos.mpr hs0)], by linarith⟩, by
        dsimp only; rw [mul_div_cancel_left₀ _ two_ne_zero,
          Real.sin_arcsin (by linarith [Real.sqrt_nonneg s]) hrt1.le, Real.sq_sqrt hs0.le]⟩
    have hinj : Set.InjOn (fun q : ℝ => Real.sin (q / 2) ^ 2) (Set.Ioo 0 Real.pi) :=
      fun q₁ h₁ q₂ h₂ h => by
        have hs1 := Real.sin_pos_of_pos_of_lt_pi (div_pos h₁.1 two_pos)
          (by linarith [h₁.2, Real.pi_pos])
        have hs2 := Real.sin_pos_of_pos_of_lt_pi (div_pos h₂.1 two_pos)
          (by linarith [h₂.2, Real.pi_pos])
        have hsin : Real.sin (q₁ / 2) = Real.sin (q₂ / 2) := by nlinarith
        linarith [Real.strictMonoOn_sin.injOn
          ⟨by linarith [h₁.1, Real.pi_pos], by linarith [h₁.2]⟩
          ⟨by linarith [h₂.1, Real.pi_pos], by linarith [h₂.2]⟩ hsin]
    have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun q _ => hasDerivWithinAt_sin_half_sq' q) hinj
      (fun u : ℝ => Real.exp (-8 * t * u) * u ^ ((1 / 2 : ℝ) - 1) * (1 - u) ^ (-1 / 2 : ℝ))
    rw [himg] at hcov
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, hcov]
    refine setIntegral_congr_fun measurableSet_Ioo fun q hq => ?_
    have hs := Real.sin_pos_of_pos_of_lt_pi (div_pos hq.1 two_pos)
      (by linarith [hq.2, Real.pi_pos])
    have hc := Real.cos_pos_of_mem_Ioo (x := q / 2)
      ⟨by linarith [hq.1, Real.pi_pos], by linarith [hq.2]⟩
    rw [smul_eq_mul, abs_of_pos (mul_pos hs hc), show 1 - Real.sin (q / 2) ^ 2 =
        Real.cos (q / 2) ^ 2 by linarith [Real.sin_sq_add_cos_sq (q / 2)],
      ← Real.rpow_two (Real.sin (q / 2)), ← Real.rpow_mul hs.le,
      ← Real.rpow_two (Real.cos (q / 2)), ← Real.rpow_mul hc.le,
      show (2 : ℝ) * ((1 / 2 : ℝ) - 1) = -1 by norm_num,
      show (2 : ℝ) * (-1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one]
    field_simp [hs.ne', hc.ne']
  have hbeta : ProbabilityTheory.beta (1 / 2) (1 / 2) = Real.pi := by
    rw [ProbabilityTheory.beta, Real.Gamma_one_half_eq,
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
      Real.Gamma_one, div_one, Real.mul_self_sqrt Real.pi_pos.le]
  rw [heq, hsub] at hpi
  rw [betaLaplaceKernel_def, hbeta]
  have hpi' : 2 * Real.pi * (Real.exp (-4 * t) * Real.besselI 0 (4 * t)) =
      2 * ∫ u in (0 : ℝ)..1, Real.exp (-8 * t * u) * u ^ ((1 / 2 : ℝ) - 1) *
        (1 - u) ^ (-1 / 2 : ℝ) := hpi.symm
  have hpi'' := congrArg ((2 * Real.pi)⁻¹ * ·) hpi'
  simpa [mul_assoc, inv_mul_cancel_left₀ (by positivity : 2 * Real.pi ≠ 0),
    show (2 : ℝ) * Real.pi ≠ 0 by positivity, div_eq_mul_inv] using hpi''

/-- Representation of `auxF d t` via `betaLaplaceKernel (1 / 2) t`. -/
theorem auxF_eq_betaLaplaceKernel (d t : ℝ) :
    auxF d t = betaLaplaceKernel (1 / 2) t ^ d := by
  rw [auxF_def, exp_neg_four_mul_besselI_eq_betaLaplaceKernel]

/-- Representation of `auxA d α t` via `betaLaplaceKernel` for `-1 < α`. -/
theorem auxA_eq_betaLaplaceKernel (d : ℝ) {α : ℝ} (hα : -1 < α) (t : ℝ) :
    auxA d α t =
      betaLaplaceKernel (1 / 2) t ^ (d - 1) * betaLaplaceKernel ((1 + α) / 2) t := by
  rw [auxA_def, exp_neg_four_mul_besselI_eq_betaLaplaceKernel,
    confluentHypergeometric_eq_beta_integral (by linarith) (by linarith) (-8 * t),
    betaLaplaceKernel_def]
  congr 1; congr 1
  · simp [show (2 + α) / 2 - (1 + α) / 2 = (1 / 2 : ℝ) by ring]
  · refine intervalIntegral.integral_congr fun u _ => ?_
    rw [show (2 + α) / 2 - (1 + α) / 2 - 1 = (-1 / 2 : ℝ) by ring]

/-- Derivative of `betaLaplaceKernel c` with respect to `t` for `0 < c`. -/
theorem hasDerivAt_betaLaplaceKernel {c : ℝ} (hc : 0 < c) (t : ℝ) :
    HasDerivAt (betaLaplaceKernel c)
      (-(8 * c / (c + 1 / 2)) * betaLaplaceKernel (c + 1) t) t := by
  let F : ℝ → ℝ → ℝ := fun x u =>
    Real.exp (-8 * x * u) * u ^ (c - 1) * (1 - u) ^ (-1 / 2 : ℝ)
  let F' : ℝ → ℝ → ℝ := fun x u =>
    -8 * (Real.exp (-8 * x * u) * u ^ c * (1 - u) ^ (-1 / 2 : ℝ))
  let bound : ℝ → ℝ := fun u =>
    8 * Real.exp (8 * (|t| + 1)) * u ^ c * (1 - u) ^ (-1 / 2 : ℝ)
  have hF_meas : ∀ x, AEStronglyMeasurable (F x) (volume.restrict (Set.Ioo 0 1)) := fun x =>
    (((((by fun_prop : Continuous fun u => Real.exp (-8 * x * u)).continuousOn).mul
      (ContinuousOn.rpow_const continuousOn_id (s := Set.Ioo 0 1)
        fun u hu => Or.inl hu.1.ne')).mul
      ((continuousOn_const.sub continuousOn_id).rpow_const (s := Set.Ioo 0 1) fun u hu =>
        Or.inl (sub_pos.mpr hu.2).ne')).aestronglyMeasurable measurableSet_Ioo)
  have hF'_meas : AEStronglyMeasurable (F' t) (volume.restrict (Set.Ioo 0 1)) :=
    ((((by fun_prop : Continuous fun u => Real.exp (-8 * t * u)).continuousOn).mul
      (ContinuousOn.rpow_const continuousOn_id (s := Set.Ioo 0 1) fun u hu => Or.inl hu.1.ne')
      |>.mul ((continuousOn_const.sub continuousOn_id).rpow_const (s := Set.Ioo 0 1)
        fun u hu => Or.inl (sub_pos.mpr hu.2).ne') |>.const_mul (-8)).aestronglyMeasurable
      measurableSet_Ioo)
  have h_bd_int : IntegrableOn bound (Set.Ioo 0 1) := by
    have hi : IntegrableOn (fun u : ℝ => u ^ (c + 1 - 1) * (1 - u) ^ (1 / 2 - 1 : ℝ))
        (Set.Ioo 0 1) :=
      (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := c + 1) (b := 1 / 2)).mpr
        ⟨by linarith, by norm_num⟩
    exact IntegrableOn.congr_fun (hi.const_mul (8 * Real.exp (8 * (|t| + 1)))) (fun u _ => by
      dsimp only [bound]; rw [add_sub_cancel_right, show (-1 / 2 : ℝ) = 1 / 2 - 1 by norm_num]
      ring) measurableSet_Ioo
  have h_dom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t one_pos)
    (Eventually.of_forall hF_meas)
    (by rw [← IntegrableOn, ← integrableOn_Ioc_iff_integrableOn_Ioo,
          ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        exact intervalIntegrable_betaLaplace hc t)
    hF'_meas
    (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu x hx => by
      have hx_bd : |x| ≤ |t| + 1 := by
        have hdist : |x - t| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hx
        calc |x| = |(x - t) + t| := by ring_nf
          _ ≤ |x - t| + |t| := abs_add_le _ _
          _ ≤ |t| + 1 := by linarith
      dsimp only [F', bound]
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 8),
        abs_of_pos (mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hu.1 _))
          (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _))]
      have hexp : Real.exp (-8 * x * u) ≤ Real.exp (8 * (|t| + 1)) :=
        Real.exp_le_exp.mpr (by
          have h1 : -8 * x * u ≤ 8 * |x| * u := by
            have hle : -x ≤ |x| := neg_le_abs x; nlinarith [hu.1]
          have h2 : 8 * |x| * u ≤ 8 * (|t| + 1) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hx_bd (by norm_num)) hu.2.le hu.1.le
              (by positivity)
          linarith)
      have h1u : 0 ≤ (1 - u) ^ (-1 / 2 : ℝ) := Real.rpow_nonneg (sub_pos.mpr hu.2).le _
      have huc : 0 ≤ u ^ c := Real.rpow_nonneg hu.1.le _
      calc 8 * (Real.exp (-8 * x * u) * u ^ c * (1 - u) ^ (-1 / 2 : ℝ))
          ≤ 8 * (Real.exp (8 * (|t| + 1)) * u ^ c * (1 - u) ^ (-1 / 2 : ℝ)) := by gcongr
        _ = 8 * Real.exp (8 * (|t| + 1)) * u ^ c * (1 - u) ^ (-1 / 2 : ℝ) := by ring)
    h_bd_int
    (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu x _ => by
      have hd : HasDerivAt (fun s => Real.exp (-8 * s * u))
          (-8 * u * Real.exp (-8 * x * u)) x :=
        ((hasDerivAt_id x).const_mul (-8) |>.mul_const u).exp.congr_deriv (by simp; ring)
      refine ((hd.mul_const (u ^ (c - 1))).mul_const ((1 - u) ^ (-1 / 2 : ℝ))).congr_deriv ?_
      dsimp only [F']
      have hu1 : u * u ^ (c - 1) = u ^ c := by
        rw [← Real.rpow_one_add' hu.1.le (by linarith : (1 : ℝ) + (c - 1) ≠ 0),
          add_sub_cancel]
      linear_combination -8 * Real.exp (-8 * x * u) * (1 - u) ^ (-1 / 2 : ℝ) * hu1)
  have hderiv : HasDerivAt (betaLaplaceKernel c)
      ((ProbabilityTheory.beta c (1 / 2))⁻¹ * ∫ u in Set.Ioo (0 : ℝ) 1, F' t u) t := by
    have hfun : betaLaplaceKernel c = fun x =>
        (ProbabilityTheory.beta c (1 / 2))⁻¹ * ∫ u in Set.Ioo (0 : ℝ) 1, F x u := by
      ext x; rw [betaLaplaceKernel_def, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo]
    rw [hfun]; exact h_dom.2.const_mul _
  refine hderiv.congr_deriv ?_
  have hbeta_ratio : ProbabilityTheory.beta (c + 1) (1 / 2) =
      c / (c + 1 / 2) * ProbabilityTheory.beta c (1 / 2) := by
    rw [ProbabilityTheory.beta, ProbabilityTheory.beta, Real.Gamma_add_one hc.ne',
      show c + 1 + 1 / 2 = (c + 1 / 2) + 1 by ring, Real.Gamma_add_one (by linarith)]
    field_simp [(by linarith : c + 1 / 2 ≠ 0),
      (Real.Gamma_pos_of_pos (by linarith : 0 < c + 1 / 2)).ne']
  rw [betaLaplaceKernel_def, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo,
    show (∫ u in Set.Ioo (0 : ℝ) 1, F' t u) = -8 * ∫ u in Set.Ioo (0 : ℝ) 1,
      Real.exp (-8 * t * u) * u ^ ((c + 1) - 1) * (1 - u) ^ (-1 / 2 : ℝ) by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
      dsimp only [F']; rw [add_sub_cancel_right], hbeta_ratio]
  have hb1 : ProbabilityTheory.beta c (1 / 2) ≠ 0 :=
    (ProbabilityTheory.beta_pos hc (by norm_num : (0 : ℝ) < 1 / 2)).ne'
  have hc12 : c + 1 / 2 ≠ 0 := by linarith
  field_simp [hb1, hc12]

private lemma rpow_mul_exp_neg_le_const {p a : ℝ} (hp : 0 ≤ p) (ha : 0 < a) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → t ^ p * Real.exp (-a * t) ≤ C := by
  let n : ℕ := Nat.ceil p
  have hn : p ≤ n := Nat.le_ceil p
  refine ⟨max 1 ((n.factorial : ℝ) / a ^ n), by positivity, fun t ht => ?_⟩
  by_cases ht1 : t ≤ 1
  · exact (mul_le_of_le_one_left (Real.exp_pos _).le (Real.rpow_le_one ht ht1 hp)).trans
      ((Real.exp_le_one_iff.mpr (by nlinarith)).trans (le_max_left _ _))
  · push Not at ht1
    have hpow : t ^ p ≤ t ^ n := by
      rw [← Real.rpow_natCast t n]; exact Real.rpow_le_rpow_of_exponent_le ht1.le hn
    have hexp : (a * t) ^ n ≤ Real.exp (a * t) * (n.factorial : ℝ) :=
      (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp (a * t) (by positivity) n)
    have hbd : t ^ n * Real.exp (-a * t) ≤ (n.factorial : ℝ) / a ^ n := by
      rw [show -a * t = -(a * t) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      linarith [show t ^ n * a ^ n = (a * t) ^ n by ring]
    exact ((mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans hbd).trans
      (le_max_right _ _)

private lemma integral_one_half_one_betaLaplace_le {c : ℝ} (hc : 0 < c) {k t : ℝ}
    (hk : 0 < k) (hkt : k ≤ 4 * t) :
    ∫ u in (1 / 2 : ℝ)..1, Real.exp (-8 * t * u) * u ^ (c - 1) * (1 - u) ^ (-1 / 2 : ℝ) ≤
      Real.exp (-k) * ProbabilityTheory.beta c (1 / 2) := by
  let φ₀ : ℝ → ℝ := fun u => u ^ (c - 1) * (1 - u) ^ (-1 / 2 : ℝ)
  have hmem : (1 / 2 : ℝ) ∈ Set.uIcc 0 1 := Set.mem_uIcc.mpr (Or.inl ⟨by norm_num, by norm_num⟩)
  have hφ₀_int : IntervalIntegrable φ₀ volume 0 1 :=
    (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hc (by norm_num : (0 : ℝ) < 1 / 2)
      (u := 0) (v := 1) (by simp) (by simp)).congr fun _ _ => by
      dsimp only [φ₀]; rw [show (-1 / 2 : ℝ) = 1 / 2 - 1 by norm_num]
  have hφ₀_nn : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ φ₀ u := fun u hu =>
    mul_nonneg (Real.rpow_nonneg hu.1 _) (Real.rpow_nonneg (sub_nonneg.mpr hu.2) _)
  have hle_exp : ∫ u in (1 / 2 : ℝ)..1,
      Real.exp (-8 * t * u) * u ^ (c - 1) * (1 - u) ^ (-1 / 2 : ℝ) ≤
      ∫ u in (1 / 2 : ℝ)..1, Real.exp (-k) * φ₀ u :=
    intervalIntegral.integral_mono_on (by norm_num)
      ((intervalIntegrable_betaLaplace hc t).mono_set (Set.uIcc_subset_uIcc_right hmem))
      ((hφ₀_int.mono_set (Set.uIcc_subset_uIcc_right hmem)).const_mul _) fun u hu => by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hu.1, hk, hkt]))
          (hφ₀_nn u ⟨by linarith [hu.1], hu.2⟩)
  have hsub_le : ∫ u in (1 / 2 : ℝ)..1, φ₀ u ≤ ProbabilityTheory.beta c (1 / 2) := by
    have hs := intervalIntegral.integral_add_adjacent_intervals
      (hφ₀_int.mono_set (Set.uIcc_subset_uIcc_left hmem))
      (hφ₀_int.mono_set (Set.uIcc_subset_uIcc_right hmem))
    have hnn0 : 0 ≤ ∫ u in (0 : ℝ)..(1 / 2), φ₀ u :=
      intervalIntegral.integral_nonneg (by norm_num) fun u hu =>
        hφ₀_nn u ⟨hu.1, by linarith [hu.2]⟩
    have hhb : ∫ u in (0 : ℝ)..1, φ₀ u = ProbabilityTheory.beta c (1 / 2) := by
      have h := TauCeti.integral_rpow_mul_one_sub_rpow hc (by norm_num : (0 : ℝ) < 1 / 2)
      dsimp only [φ₀]; rw [show (-1 / 2 : ℝ) = 1 / 2 - 1 by norm_num]; exact h
    linarith
  rw [intervalIntegral.integral_const_mul] at hle_exp
  exact hle_exp.trans (mul_le_mul_of_nonneg_left hsub_le (Real.exp_pos _).le)

/-- Two-sided `(1 + t) ^ (-c)` bounds for `betaLaplaceKernel c t` on `0 ≤ t`. -/
theorem betaLaplaceKernel_bounds {c : ℝ} (hc : 0 < c) :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧
      ∀ t : ℝ, 0 ≤ t → c₁ * (1 + t) ^ (-c) ≤ betaLaplaceKernel c t ∧
        betaLaplaceKernel c t ≤ C₁ * (1 + t) ^ (-c) := by
  let hb := ProbabilityTheory.beta c (1 / 2)
  have hb_pos : 0 < hb := ProbabilityTheory.beta_pos hc (by norm_num)
  have h_low : ∀ t : ℝ, 0 ≤ t →
      (hb⁻¹ * Real.exp (-1) / (c * 8 ^ c)) * (1 + t) ^ (-c) ≤ betaLaplaceKernel c t := by
    intro t ht
    let a : ℝ := (8 * (t + 1))⁻¹
    have ha0 : 0 < a := inv_pos.mpr (by linarith)
    have ha12 : a ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have hint1 : IntervalIntegrable (fun u : ℝ => Real.exp (-1) * u ^ (c - 1)) volume 0 a :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < c - 1)).const_mul _
    have ha_mem : a ∈ Set.uIcc (0 : ℝ) 1 :=
      Set.mem_uIcc.mpr (Or.inl ⟨ha0.le, ha12.trans (by norm_num)⟩)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_betaLaplace hc t).mono_set (Set.uIcc_subset_uIcc_left ha_mem))
      ((intervalIntegrable_betaLaplace hc t).mono_set (Set.uIcc_subset_uIcc_right ha_mem))
    have h_nn2 : 0 ≤ ∫ u in a..1,
        Real.exp (-8 * t * u) * u ^ (c - 1) * (1 - u) ^ (-1 / 2 : ℝ) :=
      intervalIntegral.integral_nonneg (ha12.trans (by norm_num)) fun u hu =>
        mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (ha0.le.trans hu.1) _))
          (Real.rpow_nonneg (sub_nonneg.mpr hu.2) _)
    have h_mono : ∫ u in (0 : ℝ)..a, Real.exp (-1) * u ^ (c - 1) ≤
        ∫ u in (0 : ℝ)..a, Real.exp (-8 * t * u) * u ^ (c - 1) * (1 - u) ^ (-1 / 2 : ℝ) :=
      intervalIntegral.integral_mono_on ha0.le hint1
        ((intervalIntegrable_betaLaplace hc t).mono_set (Set.uIcc_subset_uIcc_left ha_mem))
        fun u hu => by
          have hexp : Real.exp (-1) ≤ Real.exp (-8 * t * u) := Real.exp_le_exp.mpr (by
            have h1 : 8 * (t + 1) * u ≤ 8 * (t + 1) * a := by gcongr; exact hu.2
            rw [mul_inv_cancel₀ (by linarith : 8 * (t + 1) ≠ 0)] at h1; nlinarith [hu.1])
          have h1u : 1 ≤ (1 - u) ^ (-1 / 2 : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos
            (by linarith [hu.2]) (by linarith [hu.1]) (by norm_num)
          calc Real.exp (-1) * u ^ (c - 1)
              ≤ Real.exp (-8 * t * u) * u ^ (c - 1) :=
                mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hu.1 _)
            _ ≤ Real.exp (-8 * t * u) * u ^ (c - 1) * (1 - u) ^ (-1 / 2 : ℝ) :=
              le_mul_of_one_le_right
                (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.1 _)) h1u
    have hint_val : ∫ u in (0 : ℝ)..a, Real.exp (-1) * u ^ (c - 1) =
        Real.exp (-1) * (a ^ c / c) := by
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith : -1 < c - 1)),
        Real.zero_rpow (by linarith), sub_zero, sub_add_cancel]
    rw [betaLaplaceKernel_def, ← hsplit]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg h_mono h_nn2)
      (inv_nonneg.mpr hb_pos.le))
    rw [hint_val]; dsimp only [a]
    rw [Real.inv_rpow (by linarith), Real.mul_rpow (by norm_num) (by linarith),
      Real.rpow_neg (by linarith), add_comm 1 t]
    exact le_of_eq (by ring)
  obtain ⟨Ce, hCe, hCe_bd⟩ := rpow_mul_exp_neg_le_const hc.le (by norm_num : (0 : ℝ) < 4)
  let C_hi : ℝ := hb⁻¹ * (Real.sqrt 2 * Real.Gamma c / 8 ^ c) + Ce
  refine ⟨hb⁻¹ * Real.exp (-1) / (c * 8 ^ c), max (2 ^ c) (2 ^ c * C_hi),
    by positivity, by positivity, fun t ht => ⟨h_low t ht, ?_⟩⟩
  by_cases ht1 : t ≤ 1
  · have hpow : (1 : ℝ) ≤ 2 ^ c * (1 + t) ^ (-c) := by
      rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv,
        one_le_div (Real.rpow_pos_of_pos (by linarith) _)]
      exact Real.rpow_le_rpow (by linarith) (by linarith) hc.le
    exact (betaLaplaceKernel_le_one hc ht).trans
      (hpow.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (by linarith) _)))
  · push Not at ht1; have ht0 : 0 < t := by linarith
    have hmem : (1 / 2 : ℝ) ∈ Set.uIcc 0 1 :=
      Set.mem_uIcc.mpr (Or.inl ⟨by norm_num, by norm_num⟩)
    have hint_t := intervalIntegrable_betaLaplace hc t
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint_t.mono_set (Set.uIcc_subset_uIcc_left hmem))
      (hint_t.mono_set (Set.uIcc_subset_uIcc_right hmem))
    have h1 : ∫ u in (0 : ℝ)..(1 / 2),
        Real.exp (-8 * t * u) * u ^ (c - 1) * (1 - u) ^ (-1 / 2 : ℝ) ≤
        Real.sqrt 2 * (Real.Gamma c / (8 * t) ^ c) := by
      rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
      have hbd : ∫ u in Set.Ioo (0 : ℝ) (1 / 2),
          Real.exp (-8 * t * u) * u ^ (c - 1) * (1 - u) ^ (-1 / 2 : ℝ) ≤
          ∫ u in Set.Ioo (0 : ℝ) (1 / 2),
            Real.sqrt 2 * (Real.exp (-(8 * t * u)) * u ^ (c - 1)) := by
        refine setIntegral_mono_on
          ((hint_t.mono_set (Set.uIcc_subset_uIcc_left hmem)).1.mono_set Set.Ioo_subset_Ioc_self)
          (IntegrableOn.mono_set ((integrableOn_exp_neg_mul_rpow_Ioi (α := c - 1) (by linarith)
            (by linarith : 0 < 8 * t)).const_mul (Real.sqrt 2)) Set.Ioo_subset_Ioi_self)
          measurableSet_Ioo fun u hu => ?_
        have h1u : (1 - u) ^ (-1 / 2 : ℝ) ≤ Real.sqrt 2 := by
          calc (1 - u) ^ (-1 / 2 : ℝ)
              ≤ (1 / 2 : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_le_rpow_of_nonpos
                (by linarith [hu.2]) (by linarith [hu.2]) (by norm_num)
            _ = Real.sqrt 2 := by
                rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
                  show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
                  inv_inv, ← Real.sqrt_eq_rpow]
        calc Real.exp (-8 * t * u) * u ^ (c - 1) * (1 - u) ^ (-1 / 2 : ℝ)
            ≤ Real.exp (-8 * t * u) * u ^ (c - 1) * Real.sqrt 2 :=
              mul_le_mul_of_nonneg_left h1u (mul_nonneg (Real.exp_pos _).le
                (Real.rpow_nonneg hu.1.le _))
          _ = Real.sqrt 2 * (Real.exp (-(8 * t * u)) * u ^ (c - 1)) := by
            rw [show -8 * t * u = -(8 * t * u) by ring]; ring
      have hIoi : ∫ u in Set.Ioo (0 : ℝ) (1 / 2), Real.sqrt 2 *
          (Real.exp (-(8 * t * u)) * u ^ (c - 1)) ≤
          Real.sqrt 2 * (Real.Gamma c / (8 * t) ^ c) := by
        rw [← show Real.sqrt 2 *
            ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(8 * t * u)) * u ^ (c - 1) =
            Real.sqrt 2 * (Real.Gamma c / (8 * t) ^ c) by
          congr 1; simpa [sub_add_cancel] using integral_exp_neg_mul_rpow_Ioi
            (α := c - 1) (x := 8 * t) (by linarith) (by linarith), ← integral_const_mul]
        exact setIntegral_mono_set ((integrableOn_exp_neg_mul_rpow_Ioi (α := c - 1) (by linarith)
          (by linarith : 0 < 8 * t)).const_mul _) (ae_restrict_of_forall_mem measurableSet_Ioi
          fun u hu => mul_nonneg (Real.sqrt_nonneg 2) (mul_nonneg (Real.exp_pos _).le
            (Real.rpow_nonneg hu.le _))) (ae_of_all _ fun _ hx => Set.Ioo_subset_Ioi_self hx)
      exact hbd.trans hIoi
    have h2 : ∫ u in (1 / 2 : ℝ)..1,
        Real.exp (-8 * t * u) * u ^ (c - 1) * (1 - u) ^ (-1 / 2 : ℝ) ≤
        Real.exp (-4 * t) * hb := by
      have h := integral_one_half_one_betaLaplace_le hc (k := 4 * t) (by linarith) le_rfl
      rwa [show -(4 * t) = -4 * t by ring] at h
    have htc : hb⁻¹ * (Real.sqrt 2 * (Real.Gamma c / (8 * t) ^ c)) +
        hb⁻¹ * (Real.exp (-4 * t) * hb) ≤ C_hi * t ^ (-c) := by
      have h8t : (8 * t) ^ c = 8 ^ c * t ^ c := Real.mul_rpow (by norm_num) ht0.le
      have hexp_le : Real.exp (-4 * t) ≤ Ce * (t ^ c)⁻¹ := by
        have hce := hCe_bd t ht
        rw [← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos ht0 c)]
        linarith [mul_comm (t ^ c) (Real.exp (-4 * t))]
      rw [h8t, Real.rpow_neg ht0.le]
      calc hb⁻¹ * (Real.sqrt 2 * (Real.Gamma c / (8 ^ c * t ^ c))) +
            hb⁻¹ * (Real.exp (-4 * t) * hb)
          = (hb⁻¹ * (Real.sqrt 2 * Real.Gamma c / 8 ^ c)) * (t ^ c)⁻¹ + Real.exp (-4 * t) := by
            rw [mul_comm (Real.exp (-4 * t)) hb, inv_mul_cancel_left₀ hb_pos.ne']; ring
        _ ≤ (hb⁻¹ * (Real.sqrt 2 * Real.Gamma c / 8 ^ c)) * (t ^ c)⁻¹ + Ce * (t ^ c)⁻¹ := by
            gcongr
        _ = C_hi * (t ^ c)⁻¹ := by dsimp only [C_hi]; ring
    have h1t : t ^ (-c) ≤ 2 ^ c * (1 + t) ^ (-c) := by
      have hle : (1 + t) ^ c ≤ 2 ^ c * t ^ c := by
        rw [← Real.mul_rpow (by norm_num) ht0.le]
        exact Real.rpow_le_rpow (by linarith) (by linarith) hc.le
      rw [Real.rpow_neg ht0.le, Real.rpow_neg (by linarith), ← div_eq_mul_inv, inv_eq_one_div,
        div_le_div_iff₀ (Real.rpow_pos_of_pos ht0 c) (Real.rpow_pos_of_pos (by linarith) c),
        one_mul]
      linarith [mul_comm (2 ^ c) (t ^ c)]
    calc betaLaplaceKernel c t
        = hb⁻¹ * (∫ u in (0 : ℝ)..(1 / 2),
            Real.exp (-8 * t * u) * u ^ (c - 1) * (1 - u) ^ (-1 / 2 : ℝ)) +
          hb⁻¹ * (∫ u in (1 / 2 : ℝ)..1,
            Real.exp (-8 * t * u) * u ^ (c - 1) * (1 - u) ^ (-1 / 2 : ℝ)) := by
            rw [betaLaplaceKernel_def, ← hsplit, mul_add]
      _ ≤ hb⁻¹ * (Real.sqrt 2 * (Real.Gamma c / (8 * t) ^ c)) +
          hb⁻¹ * (Real.exp (-4 * t) * hb) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hb_pos.le))
              (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hb_pos.le))
      _ ≤ C_hi * t ^ (-c) := htc
      _ ≤ (2 ^ c * C_hi) * (1 + t) ^ (-c) := by
            calc C_hi * t ^ (-c) ≤ C_hi * (2 ^ c * (1 + t) ^ (-c)) :=
                  mul_le_mul_of_nonneg_left h1t (by positivity)
              _ = (2 ^ c * C_hi) * (1 + t) ^ (-c) := by ring
      _ ≤ max (2 ^ c) (2 ^ c * C_hi) * (1 + t) ^ (-c) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by linarith) _)

/-- Leading large-$t$ asymptotic prefactor $\Gamma(c + 1/2) / (\sqrt{\pi}\, 8^c)$ for
`betaLaplaceKernel c`. -/
def betaAsympConst (c : ℝ) : ℝ :=
  Real.Gamma (c + 1 / 2) / (Real.sqrt Real.pi * 8 ^ c)

theorem betaAsympConst_def (c : ℝ) :
    betaAsympConst c = Real.Gamma (c + 1 / 2) / (Real.sqrt Real.pi * 8 ^ c) := by
  unfold betaAsympConst; rfl

/-- Positivity of `betaAsympConst c` for `0 < c`. -/
theorem betaAsympConst_pos {c : ℝ} (hc : 0 < c) : 0 < betaAsympConst c := by
  have hg := Real.Gamma_pos_of_pos (by linarith : 0 < c + 1 / 2)
  have hpi := Real.sqrt_pos.mpr Real.pi_pos
  have h8 : (0 : ℝ) < 8 ^ c := Real.rpow_pos_of_pos (by norm_num) c
  rw [betaAsympConst_def]; positivity

/-- Recurrence identity for `betaAsympConst (c + 1)`. -/
theorem betaAsympConst_add_one {c : ℝ} (hc : 0 < c) :
    betaAsympConst (c + 1) = ((c + 1 / 2) / 8) * betaAsympConst c := by
  rw [betaAsympConst_def, betaAsympConst_def,
    show c + 1 + 1 / 2 = (c + 1 / 2) + 1 by ring, Real.Gamma_add_one (by linarith),
    Real.rpow_add (by norm_num : (0 : ℝ) < 8), Real.rpow_one]
  ring

/-- Value `betaAsympConst (1 / 2) = (8 * π) ^ (-1 / 2)`. -/
theorem betaAsympConst_one_half :
    betaAsympConst (1 / 2) = (8 * Real.pi) ^ (-1 / 2 : ℝ) := by
  rw [betaAsympConst_def, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.Gamma_one,
    Real.sqrt_eq_rpow, Real.mul_rpow (by norm_num) Real.pi_pos.le,
    show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
    Real.rpow_neg (by norm_num), Real.rpow_neg Real.pi_pos.le]
  ring

private lemma one_sub_rpow_neg_half_sub_one_le {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    0 ≤ (1 - u) ^ (-1 / 2 : ℝ) - 1 ∧ (1 - u) ^ (-1 / 2 : ℝ) - 1 ≤ 2 * u := by
  have h1 : 1 ≤ (1 - u) ^ (-1 / 2 : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith [hu.2]) (by linarith [hu.1])
      (by norm_num)
  refine ⟨sub_nonneg.mpr h1, ?_⟩
  let s : ℝ := Real.sqrt (1 - u)
  have hs_gt : 1 / 2 < s := by
    have h4 : ((1 / 2 : ℝ) ^ 2) < 1 - u := by norm_num; linarith [hu.2]
    calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt (1 - u) := Real.sqrt_lt_sqrt (by norm_num) h4
  have hsr : (1 - u) ^ (-1 / 2 : ℝ) = s⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by linarith [hu.2]),
      ← Real.sqrt_eq_rpow]
  have hid : (s⁻¹ - 1) * (s * (1 + s)) = u := by
    have hs2 : s ^ 2 = 1 - u := Real.sq_sqrt (by linarith [hu.2])
    field_simp [hs_gt.ne']
    nlinarith [hs2]
  have hden : 1 / 2 ≤ s * (1 + s) := by nlinarith [hs_gt]
  rw [hsr]
  calc s⁻¹ - 1 = u / (s * (1 + s)) := eq_div_of_mul_eq (by positivity) hid
    _ ≤ u / (1 / 2) := div_le_div_of_nonneg_left hu.1 (by norm_num) hden
    _ = 2 * u := by ring

/-- First-order large-`t` asymptotic for `betaLaplaceKernel c t`. -/
theorem betaLaplaceKernel_asymptotic {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ t : ℝ, 1 ≤ t →
      |betaLaplaceKernel c t - betaAsympConst c * t ^ (-c)| ≤ C * t ^ (-c - 1) := by
  let hb := ProbabilityTheory.beta c (1 / 2)
  have hb_pos : 0 < hb := ProbabilityTheory.beta_pos hc (by norm_num)
  obtain ⟨Ce, hCe, hCe_bd⟩ := rpow_mul_exp_neg_le_const (p := c + 1) (a := 2)
    (by linarith) (by norm_num)
  let C := hb⁻¹ * (2 * Real.Gamma (c + 1) / 8 ^ (c + 1) +
    (hb + Real.Gamma c / 4 ^ c) * Ce)
  refine ⟨C, by positivity, fun t ht1 => ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hL_eq : betaAsympConst c * t ^ (-c) =
      hb⁻¹ * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(8 * t * u)) * u ^ (c - 1) := by
    have hgamma := integral_exp_neg_mul_rpow_Ioi (α := c - 1) (x := 8 * t)
      (by linarith) (by linarith)
    rw [sub_add_cancel] at hgamma
    rw [hgamma, Real.mul_rpow (by norm_num) ht0.le, Real.rpow_neg ht0.le, betaAsympConst_def]
    dsimp only [hb]
    rw [ProbabilityTheory.beta, Real.Gamma_one_half_eq]
    field_simp [(Real.Gamma_pos_of_pos hc).ne',
      (Real.Gamma_pos_of_pos (by linarith : 0 < c + 1 / 2)).ne',
      (Real.sqrt_pos.mpr Real.pi_pos).ne',
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 8) c).ne',
      (Real.rpow_pos_of_pos ht0 c).ne']
  have hint_t := intervalIntegrable_betaLaplace hc t
  have hmem : (1 / 2 : ℝ) ∈ Set.uIcc 0 1 :=
    Set.mem_uIcc.mpr (Or.inl ⟨by norm_num, by norm_num⟩)
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hint_t.mono_set (Set.uIcc_subset_uIcc_left hmem))
    (hint_t.mono_set (Set.uIcc_subset_uIcc_right hmem))
  have hint_ioi := integrableOn_exp_neg_mul_rpow_Ioi (α := c - 1) (x := 8 * t)
    (by linarith) (by linarith)
  have hi1 : IntegrableOn
      (fun u => Real.exp (-(8 * t * u)) * u ^ (c - 1) * (1 - u) ^ (-1 / 2 : ℝ))
      (Set.Ioc 0 (1 / 2)) :=
    (hint_t.mono_set (Set.uIcc_subset_uIcc_left hmem)).1.congr_fun
      (fun u _ => by dsimp only; rw [show -8 * t * u = -(8 * t * u) by ring]) measurableSet_Ioc
  have hsplit2 : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(8 * t * u)) * u ^ (c - 1) =
      (∫ u in Set.Ioc (0 : ℝ) (1 / 2), Real.exp (-(8 * t * u)) * u ^ (c - 1)) +
        (∫ u in Set.Ioi (1 / 2 : ℝ), Real.exp (-(8 * t * u)) * u ^ (c - 1)) := by
    rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_ioi.mono_set Set.Ioc_subset_Ioi_self)
      (hint_ioi.mono_set (Set.Ioi_subset_Ioi (by norm_num))),
      Set.Ioc_union_Ioi_eq_Ioi (by norm_num)]
  let I1 := ∫ u in Set.Ioc (0 : ℝ) (1 / 2),
    Real.exp (-(8 * t * u)) * u ^ (c - 1) * ((1 - u) ^ (-1 / 2 : ℝ) - 1)
  let I2 := ∫ u in (1 / 2 : ℝ)..1,
    Real.exp (-8 * t * u) * u ^ (c - 1) * (1 - u) ^ (-1 / 2 : ℝ)
  let I3 := ∫ u in Set.Ioi (1 / 2 : ℝ), Real.exp (-(8 * t * u)) * u ^ (c - 1)
  have hdiff_eq : betaLaplaceKernel c t - betaAsympConst c * t ^ (-c) =
      hb⁻¹ * (I1 + (I2 - I3)) := by
    have h12_eq : ∫ u in (0 : ℝ)..(1 / 2),
        Real.exp (-8 * t * u) * u ^ (c - 1) * (1 - u) ^ (-1 / 2 : ℝ) =
        ∫ u in Set.Ioc (0 : ℝ) (1 / 2),
          Real.exp (-(8 * t * u)) * u ^ (c - 1) * (1 - u) ^ (-1 / 2 : ℝ) := by
      rw [intervalIntegral.integral_of_le (by norm_num)]
      exact setIntegral_congr_fun measurableSet_Ioc fun u _ => by
        rw [show -8 * t * u = -(8 * t * u) by ring]
    have hsub12 : (∫ u in Set.Ioc (0 : ℝ) (1 / 2),
          Real.exp (-(8 * t * u)) * u ^ (c - 1) * (1 - u) ^ (-1 / 2 : ℝ)) -
        (∫ u in Set.Ioc (0 : ℝ) (1 / 2), Real.exp (-(8 * t * u)) * u ^ (c - 1)) = I1 := by
      rw [← integral_sub hi1 (hint_ioi.mono_set Set.Ioc_subset_Ioi_self)]
      exact setIntegral_congr_fun measurableSet_Ioc fun u _ => by ring
    rw [betaLaplaceKernel_def, hL_eq, ← mul_sub, ← hsplit1, hsplit2, h12_eq]
    dsimp only [I1, I2, I3] at hsub12 ⊢
    linear_combination hb⁻¹ * hsub12
  have hpart1 : |I1| ≤ 2 * Real.Gamma (c + 1) / 8 ^ (c + 1) * t ^ (-c - 1) := by
    have hpos_int : 0 ≤ I1 := setIntegral_nonneg measurableSet_Ioc fun u hu => mul_nonneg
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.1.le _))
      (one_sub_rpow_neg_half_sub_one_le ⟨hu.1.le, hu.2⟩).1
    have hbd_int : I1 ≤
        ∫ u in Set.Ioc (0 : ℝ) (1 / 2), 2 * (Real.exp (-(8 * t * u)) * u ^ c) := by
      refine setIntegral_mono_on
        ((hi1.sub (hint_ioi.mono_set Set.Ioc_subset_Ioi_self)).congr_fun
          (fun u _ => by rw [Pi.sub_apply]; ring) measurableSet_Ioc)
        (IntegrableOn.mono_set ((integrableOn_exp_neg_mul_rpow_Ioi (α := c) (x := 8 * t)
          (by linarith) (by linarith)).const_mul 2) Set.Ioc_subset_Ioi_self)
        measurableSet_Ioc fun u hu => ?_
      have h2u := (one_sub_rpow_neg_half_sub_one_le ⟨hu.1.le, hu.2⟩).2
      have huc : u ^ (c - 1) * u = u ^ c := by
        rw [← Real.rpow_add_one hu.1.ne', sub_add_cancel]
      calc Real.exp (-(8 * t * u)) * u ^ (c - 1) * ((1 - u) ^ (-1 / 2 : ℝ) - 1)
          ≤ Real.exp (-(8 * t * u)) * u ^ (c - 1) * (2 * u) :=
            mul_le_mul_of_nonneg_left h2u (mul_nonneg (Real.exp_pos _).le
              (Real.rpow_nonneg hu.1.le _))
        _ = 2 * (Real.exp (-(8 * t * u)) * (u ^ (c - 1) * u)) := by ring
        _ = 2 * (Real.exp (-(8 * t * u)) * u ^ c) := by rw [huc]
    have hIoi : ∫ u in Set.Ioc (0 : ℝ) (1 / 2), 2 * (Real.exp (-(8 * t * u)) * u ^ c) ≤
        2 * Real.Gamma (c + 1) / 8 ^ (c + 1) * t ^ (-c - 1) := by
      have hgam : 2 * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(8 * t * u)) * u ^ c =
          2 * Real.Gamma (c + 1) / 8 ^ (c + 1) * t ^ (-c - 1) := by
        rw [integral_exp_neg_mul_rpow_Ioi (α := c) (x := 8 * t) (by linarith) (by linarith),
          Real.mul_rpow (by norm_num) ht0.le, show -c - 1 = -(c + 1) by ring,
          Real.rpow_neg ht0.le]
        ring
      rw [← hgam, ← integral_const_mul]
      exact setIntegral_mono_set ((integrableOn_exp_neg_mul_rpow_Ioi (α := c) (x := 8 * t)
        (by linarith) (by linarith)).const_mul 2) (ae_restrict_of_forall_mem measurableSet_Ioi
        fun u hu => mul_nonneg zero_le_two (mul_nonneg (Real.exp_pos _).le
          (Real.rpow_nonneg hu.le _))) (ae_of_all _ fun _ hx => Set.Ioc_subset_Ioi_self hx)
    rw [abs_of_nonneg hpos_int]
    exact hbd_int.trans hIoi
  have hexp_le : Real.exp (-2 * t) ≤ Ce * t ^ (-c - 1) := by
    have hce := hCe_bd t ht0.le
    rw [show -c - 1 = -(c + 1) by ring, Real.rpow_neg ht0.le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos ht0 (c + 1))]
    linarith [mul_comm (t ^ (c + 1)) (Real.exp (-2 * t))]
  have hpart2 : |I2| ≤ hb * Ce * t ^ (-c - 1) := by
    have hnn : 0 ≤ I2 := intervalIntegral.integral_nonneg (by norm_num) fun u hu =>
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by linarith [hu.1]) _))
        (Real.rpow_nonneg (sub_nonneg.mpr hu.2) _)
    have hle_exp := integral_one_half_one_betaLaplace_le hc (k := 2 * t) (t := t)
      (by linarith) (by linarith)
    rw [abs_of_nonneg hnn]
    calc I2 ≤ Real.exp (-(2 * t)) * hb := hle_exp
      _ = Real.exp (-2 * t) * hb := by rw [show -(2 * t) = -2 * t by ring]
      _ ≤ (Ce * t ^ (-c - 1)) * hb := mul_le_mul_of_nonneg_right hexp_le hb_pos.le
      _ = hb * Ce * t ^ (-c - 1) := by ring
  have hpart3 : |I3| ≤ (Real.Gamma c / 4 ^ c) * Ce * t ^ (-c - 1) := by
    have hnn : 0 ≤ I3 := setIntegral_nonneg measurableSet_Ioi fun u hu => mul_nonneg
      (Real.exp_pos _).le (Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hu]) _)
    have hbd1 : I3 ≤ ∫ u in Set.Ioi (1 / 2 : ℝ),
        Real.exp (-2 * t) * (Real.exp (-(4 * u)) * u ^ (c - 1)) := by
      refine setIntegral_mono_on (hint_ioi.mono_set (Set.Ioi_subset_Ioi (by norm_num)))
        (IntegrableOn.mono_set ((integrableOn_exp_neg_mul_rpow_Ioi (α := c - 1) (x := 4)
          (by linarith) (by norm_num)).const_mul _) (Set.Ioi_subset_Ioi (by norm_num)))
        measurableSet_Ioi fun u hu => ?_
      have hu12 : 1 / 2 < u := Set.mem_Ioi.mp hu
      have hexp : Real.exp (-(8 * t * u)) ≤ Real.exp (-2 * t) * Real.exp (-(4 * u)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      exact (mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg (by linarith) _)).trans_eq
        (by ring)
    have hbd2 : ∫ u in Set.Ioi (1 / 2 : ℝ), Real.exp (-2 * t) *
          (Real.exp (-(4 * u)) * u ^ (c - 1)) ≤
        Real.exp (-2 * t) * (Real.Gamma c / 4 ^ c) := by
      rw [← show Real.exp (-2 * t) *
          ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(4 * u)) * u ^ (c - 1) =
          Real.exp (-2 * t) * (Real.Gamma c / 4 ^ c) by
        congr 1; simpa [sub_add_cancel] using integral_exp_neg_mul_rpow_Ioi
          (α := c - 1) (x := 4) (by linarith) (by norm_num), ← integral_const_mul]
      exact setIntegral_mono_set ((integrableOn_exp_neg_mul_rpow_Ioi (α := c - 1) (x := 4)
        (by linarith) (by norm_num)).const_mul _) (ae_restrict_of_forall_mem measurableSet_Ioi
        fun u hu => mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le
          (Real.rpow_nonneg hu.le _)))
        (ae_of_all _ fun _ hx => Set.Ioi_subset_Ioi (by norm_num) hx)
    rw [abs_of_nonneg hnn]
    calc I3 ≤ Real.exp (-2 * t) * (Real.Gamma c / 4 ^ c) := hbd1.trans hbd2
      _ ≤ (Ce * t ^ (-c - 1)) * (Real.Gamma c / 4 ^ c) :=
          mul_le_mul_of_nonneg_right hexp_le (by positivity)
      _ = (Real.Gamma c / 4 ^ c) * Ce * t ^ (-c - 1) := by ring
  rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hb_pos)]
  calc hb⁻¹ * |I1 + (I2 - I3)|
      ≤ hb⁻¹ * (|I1| + (|I2| + |I3|)) :=
        mul_le_mul_of_nonneg_left
          ((abs_add_le I1 (I2 - I3)).trans (add_le_add le_rfl (abs_sub I2 I3)))
          (inv_nonneg.mpr hb_pos.le)
    _ ≤ hb⁻¹ * (2 * Real.Gamma (c + 1) / 8 ^ (c + 1) * t ^ (-c - 1) +
        (hb * Ce * t ^ (-c - 1) + (Real.Gamma c / 4 ^ c) * Ce * t ^ (-c - 1))) := by gcongr
    _ = C * t ^ (-c - 1) := by dsimp only [C]; ring

end Papers.arxiv_2305_18155

end
