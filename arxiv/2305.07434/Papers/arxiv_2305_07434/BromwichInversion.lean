module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfred Kume, Tomonari Sei, Andrew T. A.
   Wood, "A branch cut approach to the probability density and distribution functions of a
   linear combination of central and non-central Chi-square random variables", arXiv:2305.07434
   (v1), https://arxiv.org/abs/2305.07434. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07434.ComplexLaplace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Symmetric Principal-Value Bromwich Inversion (`Eq. (2)`)

Formalizes the symmetric principal-value Bromwich inversion limit
`tendsto_bromwich_integral_chiSquaredLinCombPDFReal` for **all** positive integer degrees of
freedom `∀ i, 0 < n i` (including `∑ i, n i ∈ {1, 2}` where the vertical integrand is not
Lebesgue integrable) using Gaussian-damped Fourier inversion and integration by parts
(`Univariate_integral_reduced.tex:296-302`).

## Main declarations

* `Papers.«arxiv-2305.07434».norm_intervalIntegral_gaussian_damped_tail_le`
* `Papers.«arxiv-2305.07434».tendsto_bromwich_integral_chiSquaredLinCombPDFReal`

## Source correspondence

* `Univariate_integral_reduced.tex:296-302` (`eqn:dens`): symmetric Bromwich cutoff convergence
  for all `n i ≥ 1`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Metric Real Set
open scoped ENNReal NNReal Topology FourierTransform InnerProductSpace

namespace Papers.arxiv_2305_07434

/-- Uniform tail estimate for Gaussian-damped oscillatory integrals via integration by parts,
used for conditional convergence of the symmetric Bromwich integral (`∑ n_i ∈ {1, 2}`) and its
difference analogue. -/
theorem norm_intervalIntegral_gaussian_damped_tail_le
    {F F' : ℝ → ℂ} {A₀ A₁ σ R T d : ℝ}
    (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hσ : σ ≠ 0) (hR : 1 ≤ R) (hRT : R ≤ T) (hd : 0 < d)
    (hF_deriv : ∀ y ∈ Ici (1 : ℝ), HasDerivAt F (F' y) y)
    (hF'_cont : ContinuousOn F' (Ici (1 : ℝ)))
    (hF_bd : ∀ y ∈ Ici (1 : ℝ), ‖F y‖ ≤ A₀ * y ^ (-(1 / 2 : ℝ)))
    (hF'_bd : ∀ y ∈ Ici (1 : ℝ), ‖F' y‖ ≤ A₁ * y ^ (-(3 / 2 : ℝ))) :
    ‖∫ y in R..T, Complex.exp (-((d⁻¹ : ℝ) : ℂ) * (y : ℂ) ^ 2 + Complex.I * σ * y) * F y‖ ≤
      ((3 * A₀ + 2 * A₁) / |σ|) * R ^ (-(1 / 2 : ℝ)) := by
  let e_d : ℝ → ℂ := fun y ↦ Complex.exp (-((d⁻¹ : ℝ) : ℂ) * (y : ℂ) ^ 2)
  let u : ℝ → ℂ := fun y ↦ e_d y * F y
  let u' : ℝ → ℂ := fun y ↦ (-(2 * d⁻¹ * y : ℝ) : ℂ) * e_d y * F y + e_d y * F' y
  let v : ℝ → ℂ := fun y ↦ Complex.exp (Complex.I * σ * y) / (Complex.I * σ)
  have he_cont : Continuous e_d := by dsimp [e_d]; fun_prop
  have hv_cont : Continuous v := by dsimp [v]; fun_prop
  have hsub : Icc R T ⊆ Ici (1 : ℝ) := fun y hy ↦ hR.trans hy.1
  have hF_cont : ContinuousOn F (Ici (1 : ℝ)) :=
    fun y hy ↦ (hF_deriv y hy).continuousAt.continuousWithinAt
  have hu : ∀ y ∈ uIcc R T, HasDerivAt u (u' y) y := fun y hy ↦
    (((((hasDerivAt_id y).ofReal_comp.fun_pow 2).const_mul (-((d⁻¹ : ℝ) : ℂ))).cexp).congr_deriv
      (by simp [e_d]; ring)).fun_mul (hF_deriv y (hR.trans (uIcc_of_le hRT ▸ hy).1))
  have hv : ∀ y ∈ uIcc R T, HasDerivAt v (Complex.exp (Complex.I * σ * y)) y := fun y _ ↦
    ((by simpa using ((hasDerivAt_id y).ofReal_comp).const_mul (Complex.I * (σ : ℂ)) :
      HasDerivAt (fun x : ℝ ↦ Complex.I * (σ : ℂ) * (x : ℂ)) (Complex.I * σ) y).cexp.div_const
      (Complex.I * (σ : ℂ))).congr_deriv (by
      have hσC : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ
      field_simp [Complex.I_ne_zero, hσC])
  have hc_lin : Continuous fun y : ℝ ↦ (-(2 * d⁻¹ * y : ℝ) : ℂ) := by fun_prop
  have hu'_cont : ContinuousOn u' (Icc R T) :=
    ((hc_lin.continuousOn.mul he_cont.continuousOn).mul (hF_cont.mono hsub)).add
      (he_cont.continuousOn.mul (hF'_cont.mono hsub))
  rw [show (fun y : ℝ ↦ Complex.exp (-((d⁻¹ : ℝ) : ℂ) * (y : ℂ) ^ 2 + Complex.I * σ * y) * F y) =
      fun y ↦ u y * Complex.exp (Complex.I * σ * y) from funext fun y ↦ by
        simp only [u, e_d, Complex.exp_add]; ring,
    intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv (hu'_cont.intervalIntegrable_of_Icc hRT)
      ((by fun_prop : Continuous fun y : ℝ ↦ Complex.exp (Complex.I * σ * y)).intervalIntegrable
        R T)]
  have hv_norm : ∀ y : ℝ, ‖v y‖ = |σ|⁻¹ := fun y ↦ by
    rw [norm_div, Complex.norm_exp, show (Complex.I * (σ : ℂ) * (y : ℂ)).re = 0 by simp,
      Real.exp_zero, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      one_div]
  have he_norm : ∀ y : ℝ, ‖e_d y‖ = Real.exp (-d⁻¹ * y ^ 2) := fun y ↦ by
    rw [Complex.norm_exp, show (-((d⁻¹ : ℝ) : ℂ) * (y : ℂ) ^ 2).re = -d⁻¹ * y ^ 2 by norm_cast]
  have he_le : ∀ y : ℝ, ‖e_d y‖ ≤ 1 := fun y ↦ he_norm y ▸ Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr hd.le)) (sq_nonneg y))
  have hu_bd : ∀ y ∈ Ici R, ‖u y * v y‖ ≤ (A₀ / |σ|) * R ^ (-(1 / 2 : ℝ)) := fun y hy ↦ by
    have hpow := Real.rpow_le_rpow_of_nonpos (by linarith) hy (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    rw [norm_mul, norm_mul, hv_norm]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul (he_le y) ((hF_bd y (hR.trans hy)).trans
      (mul_le_mul_of_nonneg_left hpow hA₀)) (norm_nonneg _) zero_le_one)
      (inv_nonneg.mpr (abs_nonneg _))).trans_eq (by ring)
  let t1 : ℝ → ℂ := fun y ↦ (-(2 * d⁻¹ * y : ℝ) : ℂ) * e_d y * F y * v y
  let t2 : ℝ → ℂ := fun y ↦ e_d y * F' y * v y
  have ht1_cont : ContinuousOn t1 (Icc R T) :=
    (((hc_lin.continuousOn.mul he_cont.continuousOn).mul (hF_cont.mono hsub)).mul
      hv_cont.continuousOn)
  have ht2_cont : ContinuousOn t2 (Icc R T) :=
    (he_cont.continuousOn.mul (hF'_cont.mono hsub)).mul hv_cont.continuousOn
  have hsplit : (∫ y in R..T, u' y * v y) = (∫ y in R..T, t1 y) + ∫ y in R..T, t2 y := by
    rw [show (fun y : ℝ ↦ u' y * v y) = fun y ↦ t1 y + t2 y from funext fun y ↦ by
      simp only [u', t1, t2]; ring]
    exact intervalIntegral.integral_add (ht1_cont.intervalIntegrable_of_Icc hRT)
      (ht2_cont.intervalIntegrable_of_Icc hRT)
  have ht1_norm : ‖∫ y in R..T, t1 y‖ ≤ (A₀ / |σ|) * R ^ (-(1 / 2 : ℝ)) := by
    let c₀ : ℝ := A₀ / |σ| * R ^ (-(1 / 2 : ℝ))
    have hnorm_le := (intervalIntegral.norm_integral_le_integral_norm hRT).trans
      (intervalIntegral.integral_mono_on hRT
        (ht1_cont.intervalIntegrable_of_Icc (μ := volume) hRT).norm
        ((by fun_prop : Continuous fun y : ℝ ↦
          c₀ * (2 * d⁻¹ * y * Real.exp (-d⁻¹ * y ^ 2))).intervalIntegrable R T) fun y hy ↦ by
          have hy_nn : 0 ≤ y := by linarith [hy.1]
          have hpow :=
            Real.rpow_le_rpow_of_nonpos (by linarith) hy.1 (by norm_num : -(1 / 2 : ℝ) ≤ 0)
          simp only [t1, norm_mul, norm_neg, Complex.norm_real,
            Real.norm_of_nonneg (by positivity : 0 ≤ 2 * d⁻¹ * y), he_norm, hv_norm]
          have hFy := (hF_bd y (hR.trans hy.1)).trans (mul_le_mul_of_nonneg_left hpow hA₀)
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFy (by positivity))
            (by positivity)).trans_eq (by simp only [c₀]; ring))
    have hftc : ∫ y in R..T, 2 * d⁻¹ * y * Real.exp (-d⁻¹ * y ^ 2) =
        Real.exp (-d⁻¹ * R ^ 2) - Real.exp (-d⁻¹ * T ^ 2) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦
        ((((hasDerivAt_id y).fun_pow 2).const_mul (-d⁻¹)).exp.neg).congr_deriv (by simp; ring))
        ((by fun_prop : Continuous fun y : ℝ ↦
          2 * d⁻¹ * y * Real.exp (-d⁻¹ * y ^ 2)).intervalIntegrable R T)]
      simp; ring
    rw [intervalIntegral.integral_const_mul, hftc] at hnorm_le
    exact hnorm_le.trans (mul_le_of_le_one_right (by positivity) (by
      linarith [Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (inv_nonneg.mpr hd.le)) (sq_nonneg R)), Real.exp_pos (-d⁻¹ * T ^ 2)]))
  have ht2_norm : ‖∫ y in R..T, t2 y‖ ≤ (2 * A₁ / |σ|) * R ^ (-(1 / 2 : ℝ)) := by
    have hg_cont : ContinuousOn (fun y : ℝ ↦ (A₁ / |σ|) * y ^ (-(3 / 2 : ℝ))) (Icc R T) :=
      ContinuousOn.mul continuousOn_const
        (ContinuousOn.rpow_const continuousOn_id fun y hy ↦ Or.inl (by linarith [hy.1]))
    have hnorm_le := (intervalIntegral.norm_integral_le_integral_norm hRT).trans
      (intervalIntegral.integral_mono_on hRT
        (ht2_cont.intervalIntegrable_of_Icc (μ := volume) hRT).norm
        (hg_cont.intervalIntegrable_of_Icc (μ := volume) hRT) fun y hy ↦ by
          simp only [t2, norm_mul, hv_norm]
          exact (mul_le_mul_of_nonneg_right (mul_le_mul (he_le y) (hF'_bd y (hR.trans hy.1))
            (norm_nonneg _) zero_le_one) (inv_nonneg.mpr (abs_nonneg _))).trans_eq (by ring))
    have hset_le : ∫ y in R..T, y ^ (-(3 / 2 : ℝ)) ≤ 2 * R ^ (-(1 / 2 : ℝ)) := by
      rw [intervalIntegral.integral_of_le hRT, ← show ∫ y in Ioi R, y ^ (-(3 / 2 : ℝ)) =
          2 * R ^ (-(1 / 2 : ℝ)) from by
        rw [integral_Ioi_rpow_of_lt (by norm_num) (by linarith),
          show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num]; ring]
      exact setIntegral_mono_set (integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith))
        (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦
          Real.rpow_nonneg (by linarith [mem_Ioi.mp hy]) _) Ioc_subset_Ioi_self.eventuallySubset
    rw [intervalIntegral.integral_const_mul] at hnorm_le
    exact hnorm_le.trans ((mul_le_mul_of_nonneg_left hset_le (by positivity)).trans_eq (by ring))
  calc ‖u T * v T - u R * v R - ∫ y in R..T, u' y * v y‖
      ≤ (‖u T * v T‖ + ‖u R * v R‖) + (‖∫ y in R..T, t1 y‖ + ‖∫ y in R..T, t2 y‖) := by
        rw [hsplit]; exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_add_le _ _))
    _ ≤ ((A₀ / |σ|) * R ^ (-(1 / 2 : ℝ)) + (A₀ / |σ|) * R ^ (-(1 / 2 : ℝ))) +
          ((A₀ / |σ|) * R ^ (-(1 / 2 : ℝ)) + (2 * A₁ / |σ|) * R ^ (-(1 / 2 : ℝ))) :=
        add_le_add (add_le_add (hu_bd T hRT) (hu_bd R le_rfl)) (add_le_add ht1_norm ht2_norm)
    _ = ((3 * A₀ + 2 * A₁) / |σ|) * R ^ (-(1 / 2 : ℝ)) := by ring

/-- **Equation (2) (`eqn:dens`), symmetric Bromwich cutoff convergence**: for **all** positive
integer degrees of freedom `∀ i, 0 < n i` (including `∑ i, n i ∈ {1, 2}`), the symmetric
principal-value Bromwich integral converges to `chiSquaredLinCombPDFReal θ n γ s` as `R → ∞`
(`Univariate_integral_reduced.tex:299-302`). -/
theorem tendsto_bromwich_integral_chiSquaredLinCombPDFReal {ι : Type*} [Fintype ι] [Nonempty ι]
    {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) {n : ι → ℕ} (hn : ∀ i, 0 < n i) (γ : ι → ℝ)
    {t₀ : ℝ} (ht₀ : ∀ i, -(θ i) < t₀) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun R : ℝ ↦ ((kappa θ n γ : ℂ) / (2 * Real.pi * Complex.I)) *
      ∫ y in (-R)..R, naiveIntegrand θ n γ (t₀ + Complex.I * y) *
        Complex.exp (s * (t₀ + Complex.I * y)) * Complex.I)
      atTop (𝓝 (chiSquaredLinCombPDFReal θ n γ s : ℂ)) := by
  let G : ℝ → ℂ := fun y ↦ (kappa θ n γ : ℂ) * naiveIntegrand θ n γ (t₀ + Complex.I * y)
  let G' : ℝ → ℂ := fun y ↦ (kappa θ n γ : ℂ) *
    (Complex.I * naiveIntegrand θ n γ (t₀ + Complex.I * y) *
      (-∑ i : ι, (((γ i : ℂ) ^ 2) / (4 * ((θ i : ℂ) + (t₀ + Complex.I * y)) ^ 2) +
        ((n i : ℂ) / (2 * ((θ i : ℂ) + (t₀ + Complex.I * y)))))))
  let f_t0 : ℝ → ℂ := fun x ↦ ((Real.exp (-t₀ * x) * chiSquaredLinCombPDFReal θ n γ x : ℝ) : ℂ)
  have hf_int : Integrable f_t0 :=
    Complex.ofRealCLM.integrable_comp (integrable_exp_neg_mul_chiSquaredLinCombPDFReal hθ hn γ ht₀)
  have hcont_f : ContinuousAt f_t0 s := Complex.continuous_ofReal.continuousAt.comp
    (((Real.continuous_exp.comp (continuous_const_mul (-t₀))).continuousAt).mul
      ((continuousOn_chiSquaredLinCombPDFReal_Ioi θ n γ).continuousAt (Ioi_mem_nhds hs)))
  rcases norm_naiveIntegrand_le θ n γ ht₀ with ⟨C_flat, C_tail, _, hC_tail, hflat, htail⟩
  have hG_deriv : ∀ y : ℝ, HasDerivAt G (G' y) y := fun y ↦
    (hasDerivAt_naiveIntegrand_vertical n γ ht₀ y).const_mul (kappa θ n γ : ℂ)
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun y ↦ (hG_deriv y).continuousAt
  have hG'_cont : Continuous G' := by
    have hne : ∀ i : ι, ∀ y : ℝ, (θ i : ℂ) + (t₀ + Complex.I * y) ≠ 0 := fun i y ↦
      Complex.slitPlane_ne_zero (Or.inl (by simp; linarith [ht₀ i]))
    have hnai : (fun y : ℝ ↦ naiveIntegrand θ n γ (t₀ + Complex.I * y)) =
        fun y ↦ (kappa θ n γ : ℂ)⁻¹ * G y := funext fun y ↦ by
      simp only [G, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr
        (kappa_pos hθ n γ).ne'), one_mul]
    exact Continuous.mul continuous_const ((Continuous.mul continuous_const
      (by rw [hnai]; exact continuous_const.mul hG_cont)).mul (Continuous.neg
        (continuous_finsetSum _ fun i _ ↦
          (continuous_const.div (by fun_prop) fun y ↦ mul_ne_zero (by norm_num)
            (pow_ne_zero 2 (hne i y))).add (continuous_const.div (by fun_prop)
            fun y ↦ mul_ne_zero (by norm_num) (hne i y)))))
  let A₀ : ℝ := kappa θ n γ * C_tail
  let A₁ : ℝ := A₀ * ∑ i : ι, (γ i ^ 2 / 4 + (n i : ℝ) / 2)
  have hA₀ : 0 ≤ A₀ := mul_nonneg (kappa_pos hθ n γ).le (by positivity)
  have hA₁ : 0 ≤ A₁ := mul_nonneg hA₀ (Finset.sum_nonneg fun i _ ↦ by positivity)
  have hG_le : ∀ y : ℝ, ‖G y‖ ≤ kappa θ n γ * C_flat := fun y ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (kappa_pos hθ n γ).le]
    exact mul_le_mul_of_nonneg_left (hflat y) (kappa_pos hθ n γ).le
  have hG_bd : ∀ y : ℝ, 1 ≤ |y| → ‖G y‖ ≤ A₀ * |y| ^ (-(1 / 2 : ℝ)) := fun y hy ↦ by
    let i₀ := Classical.arbitrary ι
    have hsum_ge : (1 : ℝ) ≤ ∑ i : ι, (n i : ℝ) := by
      exact_mod_cast le_trans (Nat.succ_le_of_lt (hn i₀))
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (kappa_pos hθ n γ).le]
    exact (mul_le_mul_of_nonneg_left (htail y hy) (kappa_pos hθ n γ).le).trans
      (by simpa [A₀, mul_assoc] using mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hy (by linarith)) hC_tail.le) (kappa_pos hθ n γ).le)
  have hG'_bd : ∀ y : ℝ, 1 ≤ |y| → ‖G' y‖ ≤ A₁ * |y| ^ (-(3 / 2 : ℝ)) := fun y hy ↦ by
    have hypos : 0 < |y| := lt_of_lt_of_le zero_lt_one hy
    have hsum_bd : ‖-∑ i : ι, (((γ i : ℂ) ^ 2) / (4 * ((θ i : ℂ) + (t₀ + Complex.I * y)) ^ 2) +
        ((n i : ℂ) / (2 * ((θ i : ℂ) + (t₀ + Complex.I * y)))))‖ ≤
        (∑ i : ι, (γ i ^ 2 / 4 + (n i : ℝ) / 2)) * |y| ^ (-1 : ℝ) := by
      rw [norm_neg, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      have hw : |y| ≤ ‖(θ i : ℂ) + (t₀ + Complex.I * y)‖ := by
        simpa using Complex.abs_im_le_norm ((θ i : ℂ) + (t₀ + Complex.I * y))
      have hw2 : |y| ≤ ‖(θ i : ℂ) + (t₀ + Complex.I * y)‖ ^ 2 :=
        (le_mul_of_one_le_right hypos.le hy).trans_eq (sq |y|).symm |>.trans (by gcongr)
      rw [add_mul]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_div, norm_pow, norm_mul, norm_pow, Complex.norm_real, Complex.norm_ofNat,
          Real.norm_eq_abs, sq_abs]
        exact (by gcongr : γ i ^ 2 / (4 * ‖(θ i : ℂ) + (t₀ + Complex.I * y)‖ ^ 2) ≤
          γ i ^ 2 / (4 * |y|)).trans_eq (by rw [Real.rpow_neg_one]; ring)
      · rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_ofNat]
        exact (by gcongr : (n i : ℝ) / (2 * ‖(θ i : ℂ) + (t₀ + Complex.I * y)‖) ≤
          (n i : ℝ) / (2 * |y|)).trans_eq (by rw [Real.rpow_neg_one]; ring)
    rw [show G' y = Complex.I * G y * (-∑ i : ι, (((γ i : ℂ) ^ 2) /
        (4 * ((θ i : ℂ) + (t₀ + Complex.I * y)) ^ 2) +
        ((n i : ℂ) / (2 * ((θ i : ℂ) + (t₀ + Complex.I * y)))))) from by simp only [G', G]; ring,
      norm_mul, norm_mul, Complex.norm_I, one_mul]
    refine (mul_le_mul (hG_bd y hy) hsum_bd (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [mul_assoc, mul_left_comm (|y| ^ _), ← Real.rpow_add hypos]
    norm_num [A₁, mul_assoc]
  let C_tail_tot : ℝ := 2 * ((3 * A₀ + 2 * A₁) / s)
  let K : ℝ → ℝ → ℂ := fun d y ↦
    Complex.exp (-((d⁻¹ : ℝ) : ℂ) * (y : ℂ) ^ 2 + Complex.I * s * y) * G y
  have hK_cont : ∀ d : ℝ, Continuous (K d) := fun d ↦
    (by fun_prop : Continuous fun y : ℝ ↦
      Complex.exp (-((d⁻¹ : ℝ) : ℂ) * (y : ℂ) ^ 2 + Complex.I * s * y)).mul hG_cont
  have hK_int : ∀ d > 0, Integrable (K d) := fun d hd ↦ by
    have hre : (0 : ℝ) < ((d⁻¹ : ℝ) : ℂ).re := by simpa using inv_pos.mpr hd
    have hg : Integrable fun y : ℝ ↦
        Complex.exp (-((d⁻¹ : ℝ) : ℂ) * (y : ℂ) ^ 2 + Complex.I * s * y) := by
      rw [show (fun y : ℝ ↦ Complex.exp (-((d⁻¹ : ℝ) : ℂ) * (y : ℂ) ^ 2 + Complex.I * s * y)) =
        fun v : ℝ ↦ Complex.exp (-((d⁻¹ : ℝ) : ℂ) * ‖v‖ ^ 2 + (Complex.I * s) * ⟪(1 : ℝ), v⟫_ℝ) from
        funext fun v ↦ by
          simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, mul_one]; congr 2
          rw [← Complex.ofReal_pow v 2, ← Complex.ofReal_pow |v| 2, sq_abs]]
      exact GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hre (Complex.I * s) (1 : ℝ)
    refine (hg.norm.const_mul (kappa θ n γ * C_flat)).mono' (hK_cont d).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hG_le y) (norm_nonneg _)
  have htail_unif : ∀ R ≥ 1, ∀ d > 0,
      ‖(∫ y : ℝ, K d y) - ∫ y in (-R)..R, K d y‖ ≤ C_tail_tot * R ^ (-(1 / 2 : ℝ)) := by
    intro R hR d hd
    refine le_of_tendsto ((intervalIntegral_tendsto_integral (hK_int d hd)
      tendsto_neg_atTop_atBot tendsto_id).sub_const _).norm ?_
    filter_upwards [Ici_mem_atTop R] with T (hRT : R ≤ T)
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      ((hK_cont d).intervalIntegrable (μ := volume) (-T) (-R))
      ((hK_cont d).intervalIntegrable (μ := volume) (-R) R)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      ((hK_cont d).intervalIntegrable (μ := volume) (-T) R)
      ((hK_cont d).intervalIntegrable (μ := volume) R T)
    dsimp only [id_eq]
    rw [show (∫ y in (-T)..T, K d y) - ∫ y in (-R)..R, K d y =
      (∫ y in (-T)..(-R), K d y) + ∫ y in R..T, K d y from by rw [← h2, ← h1]; ring]
    have hpos_tail : ‖∫ y in R..T, K d y‖ ≤ (3 * A₀ + 2 * A₁) / s * R ^ (-(1 / 2 : ℝ)) := by
      change ‖∫ y in R..T,
        Complex.exp (-((d⁻¹ : ℝ) : ℂ) * (y : ℂ) ^ 2 + Complex.I * s * y) * G y‖ ≤ _
      simpa [abs_of_pos hs] using norm_intervalIntegral_gaussian_damped_tail_le hA₀ hA₁ hs.ne' hR
        hRT hd (fun y _ ↦ hG_deriv y) hG'_cont.continuousOn
        (fun y hy ↦ by have hy0 : 0 ≤ y := by linarith [mem_Ici.mp hy]
                       simpa [abs_of_nonneg hy0] using hG_bd y (by rwa [abs_of_nonneg hy0]))
        (fun y hy ↦ by have hy0 : 0 ≤ y := by linarith [mem_Ici.mp hy]
                       simpa [abs_of_nonneg hy0] using hG'_bd y (by rwa [abs_of_nonneg hy0]))
    have hneg_rew : ∫ y in (-T)..(-R), K d y = ∫ y in R..T,
        Complex.exp (-((d⁻¹ : ℝ) : ℂ) * (y : ℂ) ^ 2 +
          Complex.I * ((-s : ℝ) : ℂ) * y) * G (-y) := by
      rw [← intervalIntegral.integral_comp_neg]
      exact intervalIntegral.integral_congr fun y _ ↦ by
        simp only [K, Complex.ofReal_neg]; congr 2; ring
    have hneg_tail : ‖∫ y in (-T)..(-R), K d y‖ ≤ (3 * A₀ + 2 * A₁) / s * R ^ (-(1 / 2 : ℝ)) := by
      have hn := norm_intervalIntegral_gaussian_damped_tail_le
        (F := fun y : ℝ ↦ G (-y)) (F' := fun y : ℝ ↦ -(G' (-y))) hA₀ hA₁
        (neg_ne_zero.mpr hs.ne') hR hRT hd
        (fun y _ ↦ by simpa [Function.comp_def] using
          HasDerivAt.scomp (g₁ := G) y (hG_deriv (-y)) (hasDerivAt_neg y))
        ((hG'_cont.comp continuous_neg).neg).continuousOn
        (fun y hy ↦ by have hy0 : 0 ≤ y := by linarith [mem_Ici.mp hy]
                       simpa [abs_neg, abs_of_nonneg hy0] using
                         hG_bd (-y) (by simpa [abs_of_nonneg hy0]))
        (fun y hy ↦ by have hy0 : 0 ≤ y := by linarith [mem_Ici.mp hy]
                       simpa [norm_neg, abs_neg, abs_of_nonneg hy0] using
                         hG'_bd (-y) (by simpa [abs_of_nonneg hy0]))
      rwa [← hneg_rew, abs_neg, abs_of_pos hs] at hn
    exact (norm_add_le _ _).trans ((add_le_add hneg_tail hpos_tail).trans_eq
      (by simp only [C_tail_tot]; ring))
  have hfull_lim : Tendsto (fun d : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ y : ℝ, K d y)
      atTop (𝓝 (f_t0 s)) := by
    refine ((Real.tendsto_integral_gaussian_smul' hf_int hcont_f).comp
      (tendsto_id.atTop_div_const (by positivity : 0 < 4 * Real.pi ^ 2))).congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with d (hd : 0 < d)
    let c : ℝ := d / (4 * Real.pi ^ 2)
    have hc : 0 < c := div_pos hd (by positivity)
    have hre : (0 : ℝ) < ((c⁻¹ : ℝ) : ℂ).re := by simpa using inv_pos.mpr hc
    have hJ : Integrable fun w : ℝ ↦ Complex.exp (-((c⁻¹ : ℝ) : ℂ) * ‖w‖ ^ 2 +
        2 * Real.pi * Complex.I * ⟪s, w⟫_ℝ) := by
      simpa [mul_assoc] using
        GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hre (2 * Real.pi * Complex.I) s
    have hflip := (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner hJ hf_int).symm
    rw [show (innerₗ ℝ).flip = innerₗ ℝ from
      LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ real_inner_comm x y] at hflip
    simp_rw [show ∀ (g : ℝ → ℂ) (w : ℝ),
      VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ) g w = 𝓕 g w from fun _ _ ↦ rfl] at hflip
    have hfg : ∀ w : ℝ, 𝓕 (fun x : ℝ ↦ Complex.exp (-((c⁻¹ : ℝ) : ℂ) * ‖x‖ ^ 2 +
        2 * Real.pi * Complex.I * ⟪s, x⟫_ℝ)) w =
        (Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
          Complex.exp (-Real.pi ^ 2 * c * ‖s - w‖ ^ 2) := fun w ↦ by
      rw [fourier_gaussian_innerProductSpace' hre s w]
      congr 2 <;> [simp; (push_cast; field_simp [Real.pi_ne_zero, hc.ne'])]
    have hrew_comp : (fun ξ : ℝ ↦ Complex.exp (-((c⁻¹ : ℝ) : ℂ) * ‖ξ‖ ^ 2 +
        2 * Real.pi * Complex.I * ⟪s, ξ⟫_ℝ) • 𝓕 f_t0 ξ) =
        fun ξ : ℝ ↦ K d (2 * Real.pi * ξ) := funext fun ξ ↦ by
      rw [smul_eq_mul, show 𝓕 f_t0 ξ = G (2 * Real.pi * ξ) from by
        simpa [f_t0, G] using fourier_tilted_chiSquaredLinCombPDFReal hθ hn γ ht₀ ξ]
      have hnorm_sq : ((‖ξ‖ : ℂ) ^ 2) = (ξ : ℂ) ^ 2 := by
        rw [Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]; push_cast; rfl
      have hc_eq : c⁻¹ = d⁻¹ * (4 * Real.pi ^ 2) := by
        simp only [c]; field_simp [Real.pi_ne_zero, hd.ne']
      simp only [K, RCLike.inner_apply, conj_trivial]
      rw [hnorm_sq, hc_eq]; congr 2; push_cast; ring
    have hlhs_eq := hflip.symm
    simp_rw [hfg] at hlhs_eq
    simp only [Function.comp_apply, id_eq]
    change ∫ w : ℝ, _ = (2 * Real.pi : ℂ)⁻¹ * ∫ y : ℝ, K d y
    rw [hlhs_eq, hrew_comp, Measure.integral_comp_mul_left (K d) (2 * Real.pi),
      abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi)⁻¹),
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hinner_lim : Tendsto (fun R : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ *
      ∫ y in (-R)..R, Complex.exp (Complex.I * s * y) * G y) atTop (𝓝 (f_t0 s)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    let K_const : ℝ := (2 * Real.pi)⁻¹ * C_tail_tot
    have hK_nn : 0 ≤ K_const := by positivity
    obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp
      (((show Tendsto (fun R : ℝ ↦ K_const * R ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) from by
        simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
          K_const).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3))).and
        (Ici_mem_atTop (1 : ℝ)))
    refine ⟨R₀, fun R hR ↦ ?_⟩
    have hR1 : 1 ≤ R := (hR₀ R₀ le_rfl).2.trans hR
    have htrunc_lim : Tendsto (fun d : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ y in (-R)..R, K d y)
        atTop (𝓝 ((2 * Real.pi : ℂ)⁻¹ *
          ∫ y in (-R)..R, Complex.exp (Complex.I * s * y) * G y)) := by
      refine Tendsto.const_mul _ ?_
      simp_rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (bound := fun _ ↦ kappa θ n γ * C_flat)
        (Filter.Eventually.of_forall fun d ↦ (hK_cont d).aestronglyMeasurable.restrict)
        ?_ (integrableOn_const (by simp)) ?_
      · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with d (hd : 0 < d)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y _
        have hexp1 : ‖Complex.exp (-((d⁻¹ : ℝ) : ℂ) * (y : ℂ) ^ 2 + Complex.I * s * y)‖ ≤ 1 := by
          rw [Complex.norm_exp, show (-((d⁻¹ : ℝ) : ℂ) * (y : ℂ) ^ 2 + Complex.I * s * y).re =
            -d⁻¹ * y ^ 2 by norm_cast; simp [sq], Real.exp_le_one_iff]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr hd.le)) (sq_nonneg y)
        rw [norm_mul]
        exact (mul_le_mul hexp1 (hG_le y) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y _
        have harg0 : Tendsto (fun d : ℝ ↦ -((d⁻¹ : ℝ) : ℂ) * (y : ℂ) ^ 2) atTop (𝓝 0) := by
          simpa using (tendsto_inv_atTop_zero.ofReal.neg).mul_const ((y : ℂ) ^ 2)
        simpa [K] using ((Complex.continuous_exp.tendsto _).comp
          (harg0.add (tendsto_const_nhds (x := Complex.I * s * y)))).mul_const (G y)
    obtain ⟨d, hd, h1d, h2d⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      ((htrunc_lim.eventually (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < ε / 3))).and
        (hfull_lim.eventually (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < ε / 3))))).exists
    have h3d : dist ((2 * Real.pi : ℂ)⁻¹ * ∫ y : ℝ, K d y)
        ((2 * Real.pi : ℂ)⁻¹ * ∫ y in (-R)..R, K d y) < ε / 3 := by
      rw [dist_eq_norm, ← mul_sub, norm_mul, norm_inv, Complex.norm_mul,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      have hle := (mul_le_mul_of_nonneg_left (htail_unif R hR1 d hd) (by positivity)).trans
        (show (2 * Real.pi)⁻¹ * (C_tail_tot * R ^ (-(1 / 2 : ℝ))) ≤
          K_const * R₀ ^ (-(1 / 2 : ℝ)) by
          simpa [K_const, mul_assoc] using mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (hR₀ R₀ le_rfl).2) hR
              (by norm_num)) hK_nn)
      have hR₀_lt : K_const * R₀ ^ (-(1 / 2 : ℝ)) < ε / 3 := by
        simpa using (hR₀ R₀ le_rfl).1
      linarith
    rw [dist_comm] at h1d
    linarith [dist_triangle4 ((2 * Real.pi : ℂ)⁻¹ * ∫ y in (-R)..R,
      Complex.exp (Complex.I * s * y) * G y) ((2 * Real.pi : ℂ)⁻¹ * ∫ y in (-R)..R, K d y)
      ((2 * Real.pi : ℂ)⁻¹ * ∫ y : ℝ, K d y) (f_t0 s),
      show dist ((2 * Real.pi : ℂ)⁻¹ * ∫ y in (-R)..R, K d y)
        ((2 * Real.pi : ℂ)⁻¹ * ∫ y : ℝ, K d y) < ε / 3 by rwa [dist_comm]]
  have houter := hinner_lim.const_mul (Complex.exp ((t₀ * s : ℝ) : ℂ))
  rw [exp_mul_tilted_pdf] at houter
  refine houter.congr fun R ↦ ?_
  rw [intervalIntegral.integral_mul_const Complex.I]
  have hkap : (kappa θ n γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (kappa_pos hθ n γ).ne'
  have hpull : (∫ y in (-R)..R, naiveIntegrand θ n γ (t₀ + Complex.I * y) *
      Complex.exp (s * (t₀ + Complex.I * y))) =
      Complex.exp ((t₀ * s : ℝ) : ℂ) * (kappa θ n γ : ℂ)⁻¹ *
        ∫ y in (-R)..R, Complex.exp (Complex.I * s * y) * G y := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    simp only [G]
    rw [show Complex.exp ((s : ℂ) * ((t₀ : ℂ) + Complex.I * (y : ℂ))) =
      Complex.exp ((t₀ * s : ℝ) : ℂ) * Complex.exp (Complex.I * s * y) by
      rw [← Complex.exp_add]; congr 1; push_cast; ring]
    field_simp [hkap]
  rw [hpull]; field_simp [Complex.I_ne_zero, hkap]

end Papers.arxiv_2305_07434
