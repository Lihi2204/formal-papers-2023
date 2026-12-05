module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malte Henkel, Stoimen Stoimenov, "Dynamical
   symmetries in the non-equilibrium dynamics of the directed spherical model", arXiv:2305.18155
   (v1), https://arxiv.org/abs/2305.18155v1, DOI: https://doi.org/10.1016/j.nuclphysb.2023.116379.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18155.CriticalAsymptoticsDerivs
public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
import PaperLib.Analysis.LaplaceTransform.Quadrant.Monomial
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Right-Half-Plane Complex Laplace Analysis (`arXiv:2305.18155v1`)

Complex right half-plane $\{z \in \mathbb{C} : \mathrm{Re}(z) > 0\}$ Laplace transform
differentiation, integration by parts, analytic continuation of Gamma integrals, and singular
expansion bounds supporting the critical-temperature asymptotics of `auxF`, `auxA`, and Volterra
solutions in `arXiv:2305.18155v1`:

- `isOpen_rightHalfPlane`, `isPreconnected_rightHalfPlane`, `mem_rightHalfPlane_frequently_ofReal`
- `norm_cexp_neg_mul_ofReal`, `norm_cexp_neg_mul_le_one`, `norm_cexp_neg_mul_sub_one_le`
- `integrableOn_one_add_mul_exp_neg`, `integrableOn_cexp_neg_mul_of_integrableOn`
- `hasDerivAt_integral_cexp_neg_mul`, `differentiableOn_laplaceTransform_of_bdd`
- `ibp_laplace_first`, `integral_cexp_neg_mul_rpow_eq_gamma`
- `integrableOn_cexp_sub_one_mul_rpow`, `integral_cexp_sub_one_mul_rpow_eq_gamma`
- `laplaceTransform_sub_moment_gamma_two_four`
-/

public section

noncomputable section

namespace Papers.arxiv_2305_18155

open Filter MeasureTheory Set
open scoped Topology

/-- Openness of the right half-plane $\{z \in \mathbb{C} : \mathrm{Re}(z) > 0\}$. -/
theorem isOpen_rightHalfPlane : IsOpen {z : ℂ | 0 < z.re} :=
  isOpen_lt continuous_const Complex.continuous_re

/-- Preconnectedness of $\{z \in \mathbb{C} : \mathrm{Re}(z) > 0\}$. -/
theorem isPreconnected_rightHalfPlane : IsPreconnected {z : ℂ | 0 < z.re} :=
  Convex.isPreconnected fun x hx y hy a b ha hb hab => by
    simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.smul_re] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; subst hab; simpa using hy
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb hy.le)

/-- Positive real numbers accumulate at $1$ within $\mathbb{C} \setminus \{1\}$. -/
theorem mem_rightHalfPlane_frequently_ofReal :
    ∃ᶠ z : ℂ in 𝓝[≠] (1 : ℂ), (∃ x : ℝ, 0 < x ∧ z = (x : ℂ)) := by
  rw [Filter.frequently_iff]
  intro U hU
  rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU with ⟨V, hV, hVU⟩
  rcases Metric.mem_nhds_iff.mp hV with ⟨ε, hε, hball⟩
  let δ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  refine ⟨((1 + δ : ℝ) : ℂ), hVU ⟨hball ?_, ?_⟩, ⟨1 + δ, by linarith, rfl⟩⟩
  · rw [Metric.mem_ball, dist_eq_norm, show ((1 + δ : ℝ) : ℂ) - 1 = (δ : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg hδ.le]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  · simp [hδ.ne']

/-- Modulus identity $\|e^{-z t}\| = e^{-\mathrm{Re}(z) t}$ for $t \in \mathbb{R}$. -/
theorem norm_cexp_neg_mul_ofReal {z : ℂ} (t : ℝ) :
    ‖Complex.exp (-z * (t : ℂ))‖ = Real.exp (-z.re * t) := by
  rw [Complex.norm_exp, show (-z * (t : ℂ)).re = -z.re * t by simp]

/-- Unit upper bound $\|e^{-z t}\| \le 1$ when $\mathrm{Re}(z) \ge 0$ and $t \ge 0$. -/
theorem norm_cexp_neg_mul_le_one {z : ℂ} (hz : 0 ≤ z.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖Complex.exp (-z * (t : ℂ))‖ ≤ 1 := by
  rw [norm_cexp_neg_mul_ofReal]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) ht)

/-- Linear difference bound $\|e^{-z t} - 1\| \le \|z\| t$ for $\mathrm{Re}(z) \ge 0$,
$t \ge 0$. -/
theorem norm_cexp_neg_mul_sub_one_le {z : ℂ} (hz : 0 ≤ z.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖Complex.exp (-z * (t : ℂ)) - 1‖ ≤ ‖z‖ * t := by
  let g : ℝ → ℂ := fun u => Complex.exp (-((u : ℂ) * z * (t : ℂ)))
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt g (-z * (t : ℂ) * g u) (Set.Icc 0 1) u := fun u _ => by
    have hu : HasDerivAt (fun x : ℝ => -((x : ℂ) * z * (t : ℂ))) (-z * (t : ℂ)) u := by
      simpa [Complex.ofRealCLM_apply] using
        (((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const z).mul_const (t : ℂ)).fun_neg
    exact (hu.cexp.congr_deriv (by simp [g]; ring)).hasDerivWithinAt
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv (fun u hu => by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht,
        Complex.norm_exp, show (-((u : ℂ) * z * (t : ℂ))).re = -(u * z.re * t) by simp]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg hu.1 hz) ht))))
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa [g] using hmvt

/-- Integrability of $(1 + t) e^{-\delta t}$ on $(0, \infty)$ for $\delta > 0$. -/
theorem integrableOn_one_add_mul_exp_neg {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun t : ℝ => (1 + t) * Real.exp (-δ * t)) (Set.Ioi 0) := by
  have h0 : IntegrableOn (fun t : ℝ => Real.exp (-δ * t)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_neg_iff_pos.mpr hδ) 0
  have h1 : IntegrableOn (fun t : ℝ => t * Real.exp (-δ * t)) (Set.Ioi 0) := by
    refine (integrableOn_exp_neg_mul_rpow_Ioi (α := (1 : ℝ)) (x := δ)
      (by norm_num) hδ).congr_fun (fun t _ => ?_) measurableSet_Ioi
    dsimp only; rw [Real.rpow_one, neg_mul, mul_comm]
  exact (h0.add h1).congr_fun (fun _ _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi

/-- Damped complex Laplace integrability on $(0, \infty)$ from `IntegrableOn ψ (Set.Ioi 0)`. -/
theorem integrableOn_cexp_neg_mul_of_integrableOn {ψ : ℝ → ℝ} {z : ℂ} (hz : 0 ≤ z.re)
    (hψ_int : IntegrableOn ψ (Set.Ioi 0)) :
    IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ)) * (ψ t : ℂ)) (Set.Ioi 0) :=
  hψ_int.norm.mono'
    (((Continuous.cexp (continuous_const.mul
      Complex.continuous_ofReal)).continuousOn.aestronglyMeasurable
      measurableSet_Ioi).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hψ_int.aestronglyMeasurable))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (norm_cexp_neg_mul_le_one hz ht.le))

/-- Complex differentiation under the Laplace integral on $\{\mathrm{Re}(z) > 0\}$. -/
theorem hasDerivAt_integral_cexp_neg_mul {ψ : ℝ → ℝ}
    (hψ_meas : AEStronglyMeasurable ψ (volume.restrict (Set.Ioi 0)))
    (hψ_int : ∀ δ : ℝ, 0 < δ →
      IntegrableOn (fun t : ℝ => Real.exp (-δ * t) * (1 + t) * |ψ t|) (Set.Ioi 0))
    {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt
      (fun w : ℂ => ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-w * (t : ℂ)) * (ψ t : ℂ))
      (- ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * ((t * ψ t : ℝ) : ℂ)) z := by
  let δ := z.re / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδ_le : δ ≤ z.re := by dsimp [δ]; linarith
  let s := Metric.ball z δ
  let F : ℂ → ℝ → ℂ := fun w t => Complex.exp (-w * (t : ℂ)) * (ψ t : ℂ)
  let F' : ℂ → ℝ → ℂ := fun w t => Complex.exp (-w * (t : ℂ)) * (-((t : ℂ) * (ψ t : ℂ)))
  have hF_meas : ∀ w : ℂ, AEStronglyMeasurable (F w) (volume.restrict (Set.Ioi 0)) := fun w =>
    ((Continuous.cexp (continuous_const.mul
      Complex.continuous_ofReal)).continuousOn.aestronglyMeasurable
      measurableSet_Ioi).mul (Complex.continuous_ofReal.comp_aestronglyMeasurable hψ_meas)
  have hF_int : Integrable (F z) (volume.restrict (Set.Ioi 0)) :=
    (hψ_int δ hδ).mono' (hF_meas z)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => by
        dsimp only [F]; rw [norm_mul, norm_cexp_neg_mul_ofReal, Complex.norm_real, Real.norm_eq_abs]
        calc Real.exp (-z.re * t) * |ψ t| ≤ Real.exp (-δ * t) * |ψ t| :=
              mul_le_mul_of_nonneg_right
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hδ_le) ht.le))
                (abs_nonneg _)
          _ ≤ Real.exp (-δ * t) * (1 + t) * |ψ t| := by
              rw [mul_assoc (Real.exp (-δ * t))]; refine mul_le_mul_of_nonneg_left ?_
                (Real.exp_pos _).le; nlinarith [ht, abs_nonneg (ψ t)])
  have hF'_meas : AEStronglyMeasurable (F' z) (volume.restrict (Set.Ioi 0)) :=
    ((Continuous.cexp (continuous_const.mul
      Complex.continuous_ofReal)).continuousOn.aestronglyMeasurable
      measurableSet_Ioi).mul
      ((Complex.continuous_ofReal.continuousOn.aestronglyMeasurable measurableSet_Ioi).mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hψ_meas)).neg
  have hbound : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ w ∈ s,
      ‖F' w t‖ ≤ Real.exp (-δ * t) * (1 + t) * |ψ t| :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) w hw => by
      rw [Metric.mem_ball, Complex.dist_eq] at hw
      have hre := abs_le.mp (le_trans (Complex.abs_re_le_norm (w - z)) hw.le)
      simp only [Complex.sub_re] at hre
      have hw_re : δ ≤ w.re := by dsimp [δ] at hre ⊢; linarith
      dsimp only [F']
      rw [norm_mul, norm_cexp_neg_mul_ofReal, norm_neg, norm_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg ht.le, Real.norm_eq_abs]
      calc Real.exp (-w.re * t) * (t * |ψ t|) ≤ Real.exp (-δ * t) * (t * |ψ t|) :=
            mul_le_mul_of_nonneg_right
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hw_re) ht.le))
              (by positivity)
        _ ≤ Real.exp (-δ * t) * (1 + t) * |ψ t| := by
            rw [mul_assoc (Real.exp (-δ * t))]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith)
              (abs_nonneg _)) (Real.exp_pos _).le
  have hdiff : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ w ∈ s,
      HasDerivAt (fun u : ℂ => F u t) (F' w t) w :=
    ae_of_all _ fun t w _ => by
      have hid := (((hasDerivAt_id w).fun_neg.mul_const (t : ℂ)).cexp.mul_const (ψ t : ℂ))
      exact hid.congr_deriv (by dsimp only [F', id_eq]; ring)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z hδ)
    (Eventually.of_forall hF_meas) hF_int hF'_meas hbound (hψ_int δ hδ) hdiff).2.congr_deriv ?_
  rw [← integral_neg]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by
    dsimp only [F']; push_cast; ring

/-- Holomorphicity on $\{\mathrm{Re}(z) > 0\}$ of the Laplace transform of a continuous
bounded function. -/
theorem differentiableOn_laplaceTransform_of_bdd {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    (hφ_bd : ∃ C > 0, ∀ t : ℝ, 0 ≤ t → |φ t| ≤ C) :
    DifferentiableOn ℂ (LaplaceTransform.laplaceTransform φ) {z : ℂ | 0 < z.re} := fun z hz => by
  obtain ⟨C, hC, hbd⟩ := hφ_bd
  have hψ_int : ∀ δ : ℝ, 0 < δ →
      IntegrableOn (fun t : ℝ => Real.exp (-δ * t) * (1 + t) * |φ t|) (Set.Ioi 0) := fun δ hδ =>
    ((integrableOn_one_add_mul_exp_neg hδ).const_mul C).mono'
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_const.add continuous_id)).mul hφ_cont.abs |>.continuousOn.aestronglyMeasurable
        measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_pos (by linarith : 0 < 1 + t), abs_abs]
        exact (mul_le_mul_of_nonneg_left (hbd t ht.le) (by positivity)).trans_eq (by ring))
  have hd := hasDerivAt_integral_cexp_neg_mul
    (hφ_cont.continuousOn.aestronglyMeasurable measurableSet_Ioi) hψ_int hz
  exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun w =>
    (LaplaceTransform.laplaceTransform_def φ w).symm)).differentiableAt.differentiableWithinAt

/-- Complex integration by parts on $(0, \infty)$ for the Laplace transform. -/
theorem ibp_laplace_first {ψ ψ' : ℝ → ℝ}
    (hcont0 : ContinuousWithinAt ψ (Set.Ici 0) 0)
    (hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt ψ (ψ' t) t)
    (hψ'_int : IntegrableOn ψ' (Set.Ioi 0))
    (hψ_bd : ∃ C > 0, ∀ t : ℝ, 0 ≤ t → |ψ t| ≤ C * (1 + t))
    {z : ℂ} (hz : 0 < z.re) :
    z * ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (ψ t : ℂ) =
      (ψ 0 : ℂ) + ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (ψ' t : ℂ) := by
  obtain ⟨C, hC, hbd⟩ := hψ_bd
  have hψ_meas : AEStronglyMeasurable ψ (volume.restrict (Set.Ioi 0)) :=
    (continuousOn_of_forall_continuousAt fun t ht =>
      (hderiv t ht).continuousAt).aestronglyMeasurable measurableSet_Ioi
  have hψ_exp_int : IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ)) * (ψ t : ℂ))
      (Set.Ioi 0) :=
    ((integrableOn_one_add_mul_exp_neg hz).const_mul C).mono'
      (((Continuous.cexp (continuous_const.mul
        Complex.continuous_ofReal)).continuousOn.aestronglyMeasurable
        measurableSet_Ioi).mul (Complex.continuous_ofReal.comp_aestronglyMeasurable hψ_meas))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => by
        rw [norm_mul, norm_cexp_neg_mul_ofReal, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (hbd t ht.le) (Real.exp_pos _).le).trans_eq (by ring))
  have hψ'_exp_int := integrableOn_cexp_neg_mul_of_integrableOn hz.le hψ'_int
  have htend : Tendsto (fun t : ℝ => Complex.exp (-z * (t : ℂ)) * (ψ t : ℂ)) atTop (𝓝 0) := by
    have h_ub : Tendsto (fun t : ℝ =>
        C * (1 * Real.exp (-(z.re * t))) + C * (t * Real.exp (-(z.re * t)))) atTop (𝓝 0) := by
      have h0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 z.re hz).const_mul C
      have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 z.re hz).const_mul C
      simpa using h0.add h1
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds h_ub (Eventually.of_forall fun _ => norm_nonneg _) ?_)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [norm_mul, norm_cexp_neg_mul_ofReal, Complex.norm_real, Real.norm_eq_abs]
    calc Real.exp (-z.re * t) * |ψ t|
        ≤ Real.exp (-z.re * t) * (C * (1 + t)) :=
          mul_le_mul_of_nonneg_left (hbd t ht) (Real.exp_pos _).le
      _ = C * (1 * Real.exp (-(z.re * t))) + C * (t * Real.exp (-(z.re * t))) := by ring
  have hcont_prod : ContinuousWithinAt (fun t : ℝ => Complex.exp (-z * (t : ℂ)) * (ψ t : ℂ))
      (Set.Ici 0) 0 :=
    ((Continuous.cexp (continuous_const.mul Complex.continuous_ofReal)).continuousWithinAt).mul
      (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt hcont0)
  have hderiv_prod : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt
      (fun s : ℝ => Complex.exp (-z * (s : ℂ)) * (ψ s : ℂ))
      (-z * (Complex.exp (-z * (t : ℂ)) * (ψ t : ℂ)) +
        Complex.exp (-z * (t : ℂ)) * (ψ' t : ℂ)) t := fun t ht => by
    have he : HasDerivAt (fun s : ℝ => Complex.exp (-z * (s : ℂ)))
        (-z * Complex.exp (-z * (t : ℂ))) t := by
      have hlin : HasDerivAt (fun s : ℝ => -z * (s : ℂ)) (-z) t := by
        simpa [Complex.ofRealCLM_apply] using
          (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-z)
      exact hlin.cexp.congr_deriv (by ring)
    exact (he.mul (hderiv t ht).ofReal_comp).congr_deriv (by simp; ring)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont_prod hderiv_prod
    ((hψ_exp_int.const_mul (-z)).add hψ'_exp_int) htend
  have hadd : ∫ t in Set.Ioi (0 : ℝ), (-z * (Complex.exp (-z * (t : ℂ)) * (ψ t : ℂ)) +
        Complex.exp (-z * (t : ℂ)) * (ψ' t : ℂ)) =
      -(z * ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (ψ t : ℂ)) +
        ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (ψ' t : ℂ) := by
    rw [integral_add (hψ_exp_int.const_mul (-z)) hψ'_exp_int, integral_const_mul]
    simp only [neg_mul]
  rw [hadd, show Complex.exp (-z * ((0 : ℝ) : ℂ)) * (ψ 0 : ℂ) = (ψ 0 : ℂ) by simp] at hftc
  linear_combination -hftc

/-- Complex Gamma Laplace transform $\int_0^\infty e^{-z t} t^{s - 1}\,dt = \Gamma(s) z^{-s}$
and its $z$-derivative on $\{\mathrm{Re}(z) > 0\}$ for $0 < s < 1$. -/
theorem integral_cexp_neg_mul_rpow_eq_gamma {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {z : ℂ} (hz : 0 < z.re) :
    (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * ((t ^ (s - 1) : ℝ) : ℂ) =
      (Real.Gamma s : ℂ) * z ^ (-s : ℂ)) ∧
    HasDerivAt
      (fun w : ℂ =>
        ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-w * (t : ℂ)) * ((t ^ (s - 1) : ℝ) : ℂ))
      (((Real.Gamma s * (-s) : ℝ) : ℂ) * z ^ ((-s - 1 : ℝ) : ℂ)) z := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  let f : ℂ → ℂ := fun w =>
    ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-w * (t : ℂ)) * ((t ^ (s - 1) : ℝ) : ℂ)
  let g : ℂ → ℂ := fun w => (Real.Gamma s : ℂ) * w ^ (-s : ℂ)
  have hψ_meas : AEStronglyMeasurable (fun t : ℝ => t ^ (s - 1))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (ContinuousOn.rpow_const continuousOn_id fun _ ht =>
      Or.inl (Set.mem_Ioi.mp ht).ne').aestronglyMeasurable measurableSet_Ioi
  have hψ_int : ∀ δ : ℝ, 0 < δ → IntegrableOn
      (fun t : ℝ => Real.exp (-δ * t) * (1 + t) * |t ^ (s - 1)|) (Set.Ioi 0) := fun δ hδ => by
    have h0 : IntegrableOn (fun t : ℝ => Real.exp (-δ * t) * t ^ (s - 1)) (Set.Ioi 0) :=
      (integrableOn_exp_neg_mul_rpow_Ioi (α := s - 1) (x := δ) (by linarith) hδ).congr_fun
        (fun _ _ => by rw [neg_mul]) measurableSet_Ioi
    have h1 : IntegrableOn (fun t : ℝ => Real.exp (-δ * t) * t ^ s) (Set.Ioi 0) :=
      (integrableOn_exp_neg_mul_rpow_Ioi (α := s) (x := δ) (by linarith) hδ).congr_fun
        (fun _ _ => by rw [neg_mul]) measurableSet_Ioi
    exact (h0.add h1).congr_fun (fun t (ht : 0 < t) => by
      simp only [Pi.add_apply]
      rw [abs_of_pos (Real.rpow_pos_of_pos ht _), show s = (s - 1) + 1 by ring,
        Real.rpow_add ht, Real.rpow_one]; ring) measurableSet_Ioi
  have hf_diff : DifferentiableOn ℂ f U := fun w hw =>
    (hasDerivAt_integral_cexp_neg_mul hψ_meas hψ_int hw).differentiableAt.differentiableWithinAt
  have hg_hasDeriv : ∀ w ∈ U, HasDerivAt g
      (((Real.Gamma s * (-s) : ℝ) : ℂ) * w ^ ((-s - 1 : ℝ) : ℂ)) w := fun w (hw : 0 < w.re) => by
    have hd := (Complex.hasStrictDerivAt_cpow_const (c := (-s : ℂ))
      (Complex.mem_slitPlane_iff.mpr (Or.inl hw))).hasDerivAt.const_mul (Real.Gamma s : ℂ)
    refine hd.congr_deriv ?_
    push_cast; rw [show ((-s : ℂ) - 1) = (((-s - 1 : ℝ) : ℂ)) by push_cast; ring]; ring
  have hg_diff : DifferentiableOn ℂ g U := fun w hw =>
    (hg_hasDeriv w hw).differentiableAt.differentiableWithinAt
  have heq_real : ∀ x : ℝ, 0 < x → f (x : ℂ) = g (x : ℂ) := fun x hx => by
    have hgam := integral_exp_neg_mul_rpow_Ioi (α := s - 1) (x := x) (by linarith) hx
    rw [sub_add_cancel] at hgam
    have hfg : f (x : ℂ) =
        ((∫ t in Set.Ioi (0 : ℝ), Real.exp (-x * t) * t ^ (s - 1) : ℝ) : ℂ) := by
      dsimp only [f]; rw [← integral_complex_ofReal]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by
        rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, neg_mul]
    have hcongr : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-x * t) * t ^ (s - 1) =
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(x * u)) * u ^ (s - 1) :=
      setIntegral_congr_fun measurableSet_Ioi fun _ _ => by rw [neg_mul]
    rw [hfg, hcongr, hgam, div_eq_mul_inv, ← Real.rpow_neg hx.le, Complex.ofReal_mul,
      Complex.ofReal_cpow hx.le, Complex.ofReal_neg]
  have heqOn : Set.EqOn f g U :=
    ((Complex.analyticOnNhd_iff_differentiableOn isOpen_rightHalfPlane).mpr
      hf_diff).eqOn_of_preconnected_of_frequently_eq
      ((Complex.analyticOnNhd_iff_differentiableOn isOpen_rightHalfPlane).mpr hg_diff)
      isPreconnected_rightHalfPlane (by simp)
      (mem_rightHalfPlane_frequently_ofReal.mono fun w ⟨x, hx, hwx⟩ => hwx ▸ heq_real x hx)
  refine ⟨heqOn hz, (hg_hasDeriv z hz).congr_of_eventuallyEq
    ((isOpen_rightHalfPlane.eventually_mem hz).mono fun w hw => heqOn hw)⟩

/-- Integrability of $(e^{-z t} - 1) t^{-\gamma/2}$ on $(0, \infty)$ for $2 < \gamma < 4$ and
$\mathrm{Re}(z) \ge 0$. -/
theorem integrableOn_cexp_sub_one_mul_rpow {γ : ℝ} (hγ2 : 2 < γ) (hγ4 : γ < 4)
    {z : ℂ} (hz : 0 ≤ z.re) :
    IntegrableOn (fun t : ℝ => (Complex.exp (-z * (t : ℂ)) - 1) * ((t ^ (-γ / 2) : ℝ) : ℂ))
      (Set.Ioi 0) := by
  have hm : AEStronglyMeasurable
      (fun t : ℝ => (Complex.exp (-z * (t : ℂ)) - 1) * ((t ^ (-γ / 2) : ℝ) : ℂ))
      (volume.restrict (Set.Ioi 0)) :=
    (((Continuous.cexp (continuous_const.mul Complex.continuous_ofReal)).sub
      continuous_const).continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn
        (ContinuousOn.rpow_const continuousOn_id fun _ ht =>
          Or.inl (Set.mem_Ioi.mp ht).ne'))).aestronglyMeasurable measurableSet_Ioi
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  refine IntegrableOn.union
    (((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 1 - γ / 2)).1.const_mul
      ‖z‖).mono' (hm.mono_set Set.Ioc_subset_Ioi_self)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
        calc ‖Complex.exp (-z * (t : ℂ)) - 1‖ * t ^ (-γ / 2)
            ≤ (‖z‖ * t) * t ^ (-γ / 2) :=
              mul_le_mul_of_nonneg_right (norm_cexp_neg_mul_sub_one_le hz ht.1.le)
                (Real.rpow_nonneg ht.1.le _)
          _ = ‖z‖ * t ^ (1 - γ / 2) := by
              rw [mul_assoc, ← Real.rpow_one_add' ht.1.le (by linarith : 1 + -γ / 2 ≠ 0)]
              congr 2; ring))
    (((integrableOn_Ioi_rpow_of_lt (a := -γ / 2) (c := 1) (by linarith) one_pos).const_mul
      2).mono' (hm.mono_set (Set.Ioi_subset_Ioi zero_le_one))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 1 < t) => by
        have ht0 : 0 < t := zero_lt_one.trans ht
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
        calc ‖Complex.exp (-z * (t : ℂ)) - 1‖ * t ^ (-γ / 2)
            ≤ (‖Complex.exp (-z * (t : ℂ))‖ + 1) * t ^ (-γ / 2) :=
              mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans_eq (by simp))
                (Real.rpow_nonneg ht0.le _)
          _ ≤ 2 * t ^ (-γ / 2) :=
              mul_le_mul_of_nonneg_right
                (by linarith [norm_cexp_neg_mul_le_one hz ht0.le])
                (Real.rpow_nonneg ht0.le _)))

/-- Analytically continued complex Gamma integral $\int_0^\infty (e^{-z t} - 1) t^{-\gamma/2}\,dt$
and its $z$-derivative on $\{\mathrm{Re}(z) > 0\}$ for $2 < \gamma < 4$. -/
theorem integral_cexp_sub_one_mul_rpow_eq_gamma {γ : ℝ} (hγ2 : 2 < γ) (hγ4 : γ < 4)
    {z : ℂ} (hz : 0 < z.re) :
    (∫ t in Set.Ioi (0 : ℝ), (Complex.exp (-z * (t : ℂ)) - 1) * ((t ^ (-γ / 2) : ℝ) : ℂ) =
      (Real.Gamma (1 - γ / 2) : ℂ) * z ^ ((γ / 2 - 1 : ℝ) : ℂ)) ∧
    HasDerivAt
      (fun w : ℂ =>
        ∫ t in Set.Ioi (0 : ℝ), (Complex.exp (-w * (t : ℂ)) - 1) * ((t ^ (-γ / 2) : ℝ) : ℂ))
      (((Real.Gamma (1 - γ / 2) * (γ / 2 - 1) : ℝ) : ℂ) * z ^ ((γ / 2 - 2 : ℝ) : ℂ)) z := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  let f : ℂ → ℂ := fun w =>
    ∫ t in Set.Ioi (0 : ℝ), (Complex.exp (-w * (t : ℂ)) - 1) * ((t ^ (-γ / 2) : ℝ) : ℂ)
  let g : ℂ → ℂ := fun w => (Real.Gamma (1 - γ / 2) : ℂ) * w ^ ((γ / 2 - 1 : ℝ) : ℂ)
  have hf_diff : DifferentiableOn ℂ f U := fun w (hw : 0 < w.re) => by
    let δ := w.re / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hδ_le : δ ≤ w.re := by dsimp [δ]; linarith
    let s := Metric.ball w δ
    let F : ℂ → ℝ → ℂ := fun u t => (Complex.exp (-u * (t : ℂ)) - 1) * ((t ^ (-γ / 2) : ℝ) : ℂ)
    let F' : ℂ → ℝ → ℂ := fun u t =>
      Complex.exp (-u * (t : ℂ)) * (-((t ^ (1 - γ / 2) : ℝ) : ℂ))
    have hF_meas : ∀ u : ℂ, AEStronglyMeasurable (F u) (volume.restrict (Set.Ioi 0)) := fun u =>
      (((Continuous.cexp (continuous_const.mul Complex.continuous_ofReal)).sub
        continuous_const).continuousOn.mul
        (Complex.continuous_ofReal.comp_continuousOn
          (ContinuousOn.rpow_const continuousOn_id fun _ ht =>
            Or.inl (Set.mem_Ioi.mp ht).ne'))).aestronglyMeasurable measurableSet_Ioi
    have hF'_meas : AEStronglyMeasurable (F' w) (volume.restrict (Set.Ioi 0)) :=
      ((Continuous.cexp (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul
        (Complex.continuous_ofReal.comp_continuousOn
          (ContinuousOn.rpow_const continuousOn_id fun _ ht =>
            Or.inl (Set.mem_Ioi.mp ht).ne')).neg).aestronglyMeasurable measurableSet_Ioi
    have hbound_int : IntegrableOn (fun t : ℝ => Real.exp (-δ * t) * t ^ (1 - γ / 2))
        (Set.Ioi 0) :=
      (integrableOn_exp_neg_mul_rpow_Ioi (by linarith : -1 < 1 - γ / 2)
        hδ).congr_fun (fun _ _ => by rw [neg_mul]) measurableSet_Ioi
    have hbound : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ u ∈ s,
        ‖F' u t‖ ≤ Real.exp (-δ * t) * t ^ (1 - γ / 2) :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) u hu => by
        rw [Metric.mem_ball, Complex.dist_eq] at hu
        have hu_re := abs_le.mp (le_trans (Complex.abs_re_le_norm (u - w)) hu.le)
        simp only [Complex.sub_re] at hu_re
        have hu_ge : δ ≤ u.re := by dsimp [δ] at hu_re ⊢; linarith
        dsimp only [F']
        rw [norm_mul, norm_cexp_neg_mul_ofReal, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hu_ge) ht.le))
          (Real.rpow_nonneg ht.le _)
    have hdiff : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ u ∈ s,
        HasDerivAt (fun v : ℂ => F v t) (F' u t) u :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) u _ => by
        have hid := (((hasDerivAt_id u).fun_neg.mul_const (t : ℂ)).cexp.sub_const 1).mul_const
          ((t ^ (-γ / 2) : ℝ) : ℂ)
        refine hid.congr_deriv ?_
        have htp : t * t ^ (-γ / 2) = t ^ (1 - γ / 2) := by
          rw [← Real.rpow_one_add' ht.le (by linarith : 1 + -γ / 2 ≠ 0)]; congr 1; ring
        simp [F', ← htp]; ring
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w hδ)
      (Eventually.of_forall hF_meas) (integrableOn_cexp_sub_one_mul_rpow hγ2 hγ4 hw.le)
      hF'_meas hbound hbound_int hdiff).2.differentiableAt.differentiableWithinAt
  have hg_hasDeriv : ∀ w ∈ U, HasDerivAt g
      (((Real.Gamma (1 - γ / 2) * (γ / 2 - 1) : ℝ) : ℂ) * w ^ ((γ / 2 - 2 : ℝ) : ℂ)) w :=
    fun w (hw : 0 < w.re) => by
      have hd := (Complex.hasStrictDerivAt_cpow_const (c := ((γ / 2 - 1 : ℝ) : ℂ))
        (Complex.mem_slitPlane_iff.mpr (Or.inl hw))).hasDerivAt.const_mul
        (Real.Gamma (1 - γ / 2) : ℂ)
      refine hd.congr_deriv ?_
      rw [show (((γ / 2 - 1 : ℝ) : ℂ) - 1) = ((γ / 2 - 2 : ℝ) : ℂ) by push_cast; ring]
      push_cast; ring
  have hg_diff : DifferentiableOn ℂ g U := fun w hw =>
    (hg_hasDeriv w hw).differentiableAt.differentiableWithinAt
  have heq_real : ∀ x : ℝ, 0 < x → f (x : ℂ) = g (x : ℂ) := fun x hx => by
    have hcomp := integral_comp_mul_left_Ioi
      (fun u => (Real.exp (-u) - 1) * (u / x) ^ (-γ / 2)) 0 hx
    simp only [mul_zero, smul_eq_mul] at hcomp
    have h1 : ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-x * t) - 1) * t ^ (-γ / 2) =
        x ^ (γ / 2 - 1) * Real.Gamma (1 - γ / 2) := by
      rw [(setIntegral_congr_fun measurableSet_Ioi fun t _ => by
        rw [mul_div_cancel_left₀ t hx.ne', neg_mul]).symm.trans hcomp,
        ← integral_exp_sub_one_mul_rpow_eq_gamma (r := 1 - γ / 2) (by linarith) (by linarith)]
      have hexp : x⁻¹ * (x ^ (-γ / 2))⁻¹ = x ^ (γ / 2 - 1) := by
        rw [← Real.rpow_neg_one x, ← Real.rpow_neg hx.le, ← Real.rpow_add hx]; congr 1; ring
      have hcongr : ∫ u in Set.Ioi (0 : ℝ), (Real.exp (-u) - 1) * (u / x) ^ (-γ / 2) =
          ∫ u in Set.Ioi (0 : ℝ),
            (x ^ (-γ / 2))⁻¹ * ((Real.exp (-u) - 1) * u ^ ((1 - γ / 2) - 1)) :=
        setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) => by
          rw [Real.div_rpow hu.le hx.le, show (1 - γ / 2 : ℝ) - 1 = -γ / 2 by ring, div_eq_mul_inv]
          ring
      rw [hcongr, integral_const_mul, ← mul_assoc, hexp]
    have hf_real : f (x : ℂ) =
        ((∫ t in Set.Ioi (0 : ℝ), (Real.exp (-x * t) - 1) * t ^ (-γ / 2) : ℝ) : ℂ) := by
      dsimp only [f]; rw [← integral_complex_ofReal]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by
        rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp,
          Complex.ofReal_mul, Complex.ofReal_neg, neg_mul]
    rw [hf_real, h1, mul_comm, Complex.ofReal_mul, Complex.ofReal_cpow hx.le]
  have heqOn : Set.EqOn f g U :=
    ((Complex.analyticOnNhd_iff_differentiableOn isOpen_rightHalfPlane).mpr
      hf_diff).eqOn_of_preconnected_of_frequently_eq
      ((Complex.analyticOnNhd_iff_differentiableOn isOpen_rightHalfPlane).mpr hg_diff)
      isPreconnected_rightHalfPlane (by simp)
      (mem_rightHalfPlane_frequently_ofReal.mono fun w ⟨x, hx, hwx⟩ => hwx ▸ heq_real x hx)
  refine ⟨heqOn hz, (hg_hasDeriv z hz).congr_of_eventuallyEq
    ((isOpen_rightHalfPlane.eventually_mem hz).mono fun w hw => heqOn hw)⟩

/-- Singular small-`z` expansion and derivative bound for $\mathcal{L}\{\varphi\}(z)$ when
$2 < \gamma < 4$. -/
theorem laplaceTransform_sub_moment_gamma_two_four {φ : ℝ → ℝ} {γ L C : ℝ}
    (hγ2 : 2 < γ) (hγ4 : γ < 4) (hφ_cont : Continuous φ) (hφ_le : ∀ t : ℝ, 0 ≤ t → |φ t| ≤ 1)
    (hφ_int : IntegrableOn φ (Set.Ioi 0))
    (hφ_as : ∀ t : ℝ, 1 ≤ t → |φ t - L * t ^ (-γ / 2)| ≤ C * t ^ (-γ / 2 - 1)) :
    ∃ C₁ > 0, ∀ z : ℂ, 0 < z.re →
      ‖LaplaceTransform.laplaceTransform φ z -
        (((∫ t in Set.Ioi (0 : ℝ), φ t : ℝ) : ℂ) +
          (L * Real.Gamma (1 - γ / 2) : ℂ) * z ^ ((γ / 2 - 1 : ℝ) : ℂ))‖ ≤ C₁ * ‖z‖ ∧
      ‖deriv (LaplaceTransform.laplaceTransform φ) z -
        ((L * Real.Gamma (1 - γ / 2) * (γ / 2 - 1) : ℝ) : ℂ) *
          z ^ ((γ / 2 - 2 : ℝ) : ℂ)‖ ≤ C₁ := by
  let h : ℝ → ℝ := fun t => φ t - L * t ^ (-γ / 2)
  have hh_meas : AEStronglyMeasurable h (volume.restrict (Set.Ioi 0)) :=
    (hφ_cont.continuousOn.aestronglyMeasurable measurableSet_Ioi).sub
      ((ContinuousOn.rpow_const continuousOn_id fun _ ht =>
        Or.inl (Set.mem_Ioi.mp ht).ne').const_mul L |>.aestronglyMeasurable measurableSet_Ioi)
  have hh_int : IntegrableOn (fun t : ℝ => t * |h t|) (Set.Ioi 0) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
    refine IntegrableOn.union ?_ ?_
    · have hb1 : IntegrableOn (fun t : ℝ => 1 + |L| * t ^ (1 - γ / 2)) (Set.Ioc 0 1) :=
        intervalIntegrable_const.1.add
          ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 1 - γ / 2)).1.const_mul
            |L|)
      refine hb1.mono' ((continuousOn_id.aestronglyMeasurable measurableSet_Ioc).mul
          (hh_meas.mono_set Set.Ioc_subset_Ioi_self).norm)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht.1, abs_abs]
          calc t * |φ t - L * t ^ (-γ / 2)|
              ≤ t * (|φ t| + |L * t ^ (-γ / 2)|) :=
                mul_le_mul_of_nonneg_left (abs_sub _ _) ht.1.le
            _ = t * |φ t| + |L| * (t * t ^ (-γ / 2)) := by
                rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht.1 _)]; ring
            _ ≤ 1 + |L| * t ^ (1 - γ / 2) := by
                have htp : t * t ^ (-γ / 2) = t ^ (1 - γ / 2) := by
                  rw [← Real.rpow_one_add' ht.1.le (by linarith : 1 + -γ / 2 ≠ 0)]; congr 1; ring
                rw [htp]
                exact add_le_add
                  (mul_le_mul ht.2 (hφ_le t ht.1.le) (abs_nonneg _) zero_le_one |>.trans_eq
                    (one_mul 1)) le_rfl)
    · have hb2 : IntegrableOn (fun t : ℝ => C * t ^ (-γ / 2)) (Set.Ioi 1) :=
        (integrableOn_Ioi_rpow_of_lt (a := -γ / 2) (c := 1) (by linarith) one_pos).const_mul C
      refine hb2.mono' ((continuousOn_id.aestronglyMeasurable measurableSet_Ioi).mul
          (hh_meas.mono_set (Set.Ioi_subset_Ioi zero_le_one)).norm)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 1 < t) => by
          have ht0 : 0 < t := zero_lt_one.trans ht
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht0, abs_abs]
          calc t * |φ t - L * t ^ (-γ / 2)| ≤ t * (C * t ^ (-γ / 2 - 1)) :=
                mul_le_mul_of_nonneg_left (hφ_as t ht.le) ht0.le
            _ = C * (t * t ^ (-γ / 2 - 1)) := by ring
            _ = C * t ^ (-γ / 2) := by
                rw [← Real.rpow_one_add' ht0.le (by linarith : 1 + (-γ / 2 - 1) ≠ 0)]
                congr 2; ring)
  let I : ℂ → ℂ := fun w =>
    ∫ t in Set.Ioi (0 : ℝ), (Complex.exp (-w * (t : ℂ)) - 1) * (h t : ℂ)
  let K : ℝ := (∫ t in Set.Ioi (0 : ℝ), t * |h t|) + 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_left
    (setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (le_of_lt (Set.mem_Ioi.mp ht)) (abs_nonneg _)))
  refine ⟨K, hK, fun z hz => ?_⟩
  have hφ_cexp_int : ∀ w : ℂ, 0 ≤ w.re →
      IntegrableOn (fun t : ℝ => (Complex.exp (-w * (t : ℂ)) - 1) * (φ t : ℂ)) (Set.Ioi 0) :=
    fun w hw => (hφ_int.norm.const_mul 2).mono'
      ((((Continuous.cexp (continuous_const.mul Complex.continuous_ofReal)).sub
        continuous_const).continuousOn.aestronglyMeasurable measurableSet_Ioi).mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable
          (hφ_cont.continuousOn.aestronglyMeasurable measurableSet_Ioi)))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hexp : ‖Complex.exp (-w * (t : ℂ)) - 1‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by
            rw [norm_one]; linarith [norm_cexp_neg_mul_le_one hw ht.le])
        exact mul_le_mul_of_nonneg_right hexp (abs_nonneg _))
  have hsplit : ∀ w : ℂ, 0 < w.re →
      LaplaceTransform.laplaceTransform φ w -
        (((∫ t in Set.Ioi (0 : ℝ), φ t : ℝ) : ℂ) +
          (L * Real.Gamma (1 - γ / 2) : ℂ) * w ^ ((γ / 2 - 1 : ℝ) : ℂ)) = I w := fun w hw => by
    have hL_int : IntegrableOn (fun t : ℝ =>
        (L : ℂ) * ((Complex.exp (-w * (t : ℂ)) - 1) * ((t ^ (-γ / 2) : ℝ) : ℂ))) (Set.Ioi 0) :=
      (integrableOn_cexp_sub_one_mul_rpow hγ2 hγ4 hw.le).const_mul (L : ℂ)
    have hw_int := integrableOn_cexp_neg_mul_of_integrableOn hw.le hφ_int
    have h1 : LaplaceTransform.laplaceTransform φ w -
        ((∫ t in Set.Ioi (0 : ℝ), φ t : ℝ) : ℂ) =
        ∫ t in Set.Ioi (0 : ℝ), (Complex.exp (-w * (t : ℂ)) - 1) * (φ t : ℂ) := by
      have hφ_c : IntegrableOn (fun t : ℝ => (φ t : ℂ)) (Set.Ioi 0) :=
        Complex.ofRealCLM.integrable_comp hφ_int
      rw [LaplaceTransform.laplaceTransform_def, ← integral_complex_ofReal,
        ← integral_sub hw_int hφ_c]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
    have h2 : (L * Real.Gamma (1 - γ / 2) : ℂ) * w ^ ((γ / 2 - 1 : ℝ) : ℂ) =
        ∫ t in Set.Ioi (0 : ℝ),
          (L : ℂ) * ((Complex.exp (-w * (t : ℂ)) - 1) * ((t ^ (-γ / 2) : ℝ) : ℂ)) := by
      rw [integral_const_mul, (integral_cexp_sub_one_mul_rpow_eq_gamma hγ2 hγ4 hw).1]
      push_cast; ring
    rw [sub_add_eq_sub_sub, h1, h2, ← integral_sub (hφ_cexp_int w hw.le) hL_int]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by
      dsimp only [I, h]; push_cast; ring
  have hI_bd : ∀ w : ℂ, 0 < w.re → ‖I w‖ ≤ (∫ t in Set.Ioi (0 : ℝ), t * |h t|) * ‖w‖ :=
    fun w hw => by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hint_diff : IntegrableOn
          (fun t : ℝ => (Complex.exp (-w * (t : ℂ)) - 1) * (h t : ℂ)) (Set.Ioi 0) :=
        ((hφ_cexp_int w hw.le).sub ((integrableOn_cexp_sub_one_mul_rpow hγ2 hγ4 hw.le).const_mul
          (L : ℂ))).congr_fun (fun t _ => by simp only [Pi.sub_apply, h]; push_cast; ring)
            measurableSet_Ioi
      have hle : ∫ t in Set.Ioi (0 : ℝ),
            ‖(Complex.exp (-w * (t : ℂ)) - 1) * (h t : ℂ)‖ ≤
          ∫ t in Set.Ioi (0 : ℝ), ‖w‖ * (t * |h t|) :=
        setIntegral_mono_on hint_diff.norm (hh_int.const_mul ‖w‖) measurableSet_Ioi
          fun t (ht : 0 < t) => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact (mul_le_mul_of_nonneg_right (norm_cexp_neg_mul_sub_one_le hw.le ht.le)
              (abs_nonneg _)).trans_eq (by ring)
      rw [integral_const_mul, mul_comm ‖w‖] at hle
      exact hle
  have hI_hasDeriv : HasDerivAt I
      (- ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * ((t * h t : ℝ) : ℂ)) z := by
    let δ := z.re / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    let s := Metric.ball z δ
    let F : ℂ → ℝ → ℂ := fun w t => (Complex.exp (-w * (t : ℂ)) - 1) * (h t : ℂ)
    let F' : ℂ → ℝ → ℂ := fun w t => Complex.exp (-w * (t : ℂ)) * (-((t * h t : ℝ) : ℂ))
    have hF_meas : ∀ w : ℂ, AEStronglyMeasurable (F w) (volume.restrict (Set.Ioi 0)) := fun w =>
      (((Continuous.cexp (continuous_const.mul Complex.continuous_ofReal)).sub
        continuous_const).continuousOn.aestronglyMeasurable measurableSet_Ioi).mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hh_meas)
    have hF_int : Integrable (F z) (volume.restrict (Set.Ioi 0)) :=
      ((hφ_cexp_int z hz.le).sub ((integrableOn_cexp_sub_one_mul_rpow hγ2 hγ4 hz.le).const_mul
        (L : ℂ))).congr_fun (fun t _ => by simp only [Pi.sub_apply, F, h]; push_cast; ring)
          measurableSet_Ioi
    have hF'_meas : AEStronglyMeasurable (F' z) (volume.restrict (Set.Ioi 0)) :=
      ((Continuous.cexp (continuous_const.mul
        Complex.continuous_ofReal)).continuousOn.aestronglyMeasurable measurableSet_Ioi).mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable
          ((continuousOn_id.aestronglyMeasurable measurableSet_Ioi).mul hh_meas)).neg
    have hbound : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ w ∈ s, ‖F' w t‖ ≤ t * |h t| :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) w hw => by
        rw [Metric.mem_ball, Complex.dist_eq] at hw
        have hre := abs_le.mp (le_trans (Complex.abs_re_le_norm (w - z)) hw.le)
        simp only [Complex.sub_re] at hre
        have hw_nn : 0 ≤ w.re := by dsimp [δ] at hre; linarith
        dsimp only [F']
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos ht]
        exact mul_le_of_le_one_left (by positivity) (norm_cexp_neg_mul_le_one hw_nn ht.le)
    have hdiff : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ w ∈ s,
        HasDerivAt (fun u : ℂ => F u t) (F' w t) w :=
      ae_of_all _ fun t w _ => by
        have hid := (((hasDerivAt_id w).fun_neg.mul_const (t : ℂ)).cexp.sub_const 1).mul_const
          (h t : ℂ)
        exact hid.congr_deriv (by dsimp only [F', id_eq]; push_cast; ring)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z hδ)
      (Eventually.of_forall hF_meas) hF_int hF'_meas hbound hh_int hdiff).2.congr_deriv ?_
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by
      dsimp only [F']; push_cast; ring
  have hI_deriv_bd : ‖deriv I z‖ ≤ K := by
    rw [hI_hasDeriv.deriv, norm_neg]
    have hmeas_th : AEStronglyMeasurable (fun t : ℝ => t * h t) (volume.restrict (Set.Ioi 0)) :=
      (continuousOn_id.aestronglyMeasurable measurableSet_Ioi).mul hh_meas
    have hth_exp_int : IntegrableOn
        (fun t : ℝ => Complex.exp (-z * (t : ℂ)) * ((t * h t : ℝ) : ℂ)) (Set.Ioi 0) :=
      hh_int.mono'
        (((Continuous.cexp (continuous_const.mul
          Complex.continuous_ofReal)).continuousOn.aestronglyMeasurable
          measurableSet_Ioi).mul (Complex.continuous_ofReal.comp_aestronglyMeasurable hmeas_th))
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos ht]
          exact mul_le_of_le_one_left (by positivity) (norm_cexp_neg_mul_le_one hz.le ht.le))
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (setIntegral_mono_on hth_exp_int.norm hh_int measurableSet_Ioi
      fun t (ht : 0 < t) => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos ht]
        exact mul_le_of_le_one_left (by positivity) (norm_cexp_neg_mul_le_one hz.le ht.le)).trans
      (le_add_of_le_of_nonneg le_rfl zero_le_one)
  have hd_gam : HasDerivAt (fun w : ℂ => ((∫ t in Set.Ioi (0 : ℝ), φ t : ℝ) : ℂ) +
        (L * Real.Gamma (1 - γ / 2) : ℂ) * w ^ ((γ / 2 - 1 : ℝ) : ℂ))
      (((L * Real.Gamma (1 - γ / 2) * (γ / 2 - 1) : ℝ) : ℂ) *
        z ^ ((γ / 2 - 2 : ℝ) : ℂ)) z := by
    have hd := ((Complex.hasStrictDerivAt_cpow_const (c := ((γ / 2 - 1 : ℝ) : ℂ))
      (Complex.mem_slitPlane_iff.mpr (Or.inl hz))).hasDerivAt.const_mul
      (L * Real.Gamma (1 - γ / 2) : ℂ)).const_add
      ((∫ t in Set.Ioi (0 : ℝ), φ t : ℝ) : ℂ)
    refine hd.congr_deriv ?_
    have hexp : (((γ / 2 - 1 : ℝ) : ℂ) - 1) = ((γ / 2 - 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hexp]; push_cast; ring
  have hsum_eq : LaplaceTransform.laplaceTransform φ =ᶠ[𝓝 z]
      fun w => I w + (((∫ t in Set.Ioi (0 : ℝ), φ t : ℝ) : ℂ) +
        (L * Real.Gamma (1 - γ / 2) : ℂ) * w ^ ((γ / 2 - 1 : ℝ) : ℂ)) :=
    (isOpen_rightHalfPlane.eventually_mem hz).mono fun w hw => by
      dsimp only; rw [← hsplit w hw]; ring
  refine ⟨?_, ?_⟩
  · rw [hsplit z hz]
    exact (hI_bd z hz).trans (mul_le_mul_of_nonneg_right (le_add_of_le_of_nonneg le_rfl zero_le_one)
      (norm_nonneg _))
  · have hadd := hI_hasDeriv.fun_add hd_gam
    rw [Filter.EventuallyEq.deriv_eq hsum_eq, hadd.deriv, add_sub_cancel_right,
      ← hI_hasDeriv.deriv]
    exact hI_deriv_bd

end Papers.arxiv_2305_18155

end
