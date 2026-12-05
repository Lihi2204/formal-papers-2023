module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Michał Bies, Tomasz Cieślak,
   "Global-in-time regular unique solutions with positive temperature to the 1d
   thermoelasticity", arXiv:2303.12522, https://arxiv.org/abs/2303.12522. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_12522.LogHeatEquation
public import TauCeti.Analysis.InnerProductSpace.GelfandTriple

import PaperLib.Analysis.Sobolev.IntervalEmbedding
import Papers.arxiv_2303_12522.UniformBounds
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Uniform Logarithmic Temperature Bounds for Approximations (`arXiv:2303.12522`)

This module formalizes Lemma 4.7 (`\label{logarytmy}`) of Bies and Cieślak (`arXiv:2303.12522`),
proving uniform `n`-independent bounds on the logarithmic approximate temperatures
`τ_n = log θ_n ∈ L^∞(0, T; H¹(a, b))` and their dual time derivatives
`τ_{n,t} ∈ L^∞(0, T; (H¹(a, b))^*)` via the `W^{2,2}` Neumann cubic cancellation
`∫_a^b Φ_s'' (Φ_s')² dx = 0`.

## Main declarations

* `Papers.«arxiv-2303.12522».log_approx_bounds_of_data`: uniform bounds for `τ_n` in
  `L^∞(0, T; H¹(a, b))` and `(W1p.valueL).gelfandDual ∘ τ_nt` a.e. in `(H¹(a, b))^*` from
  a given `C_unif` bound on `u_{n,t}` and initial energy `E₀`.
* `Papers.«arxiv-2303.12522».log_approx_uniform_bounds`: self-contained uniform `n`-independent
  existence of `C_log ≥ 0` bounding `‖τ_n t‖` (`∀ t ∈ [0, T]`) and
  `‖W1p.valueL.gelfandDual (τ_nt s)‖` (a.e. `s ∈ (0, T)`) for every `IsApproxSolution1D`.

## Source correspondence

* `main.tex`:
  * Section 4.3, Lemma 4.7 (`\label{logarytmy}`): uniform estimates on `log θ_n` and
    `(log θ_n)_t`.

-/

public section

noncomputable section

namespace Papers.arxiv_2303_12522

open Filter MeasureTheory Set TopologicalSpace intervalIntegral TauCeti TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace Interval Real Topology

private lemma isFiniteMeasure_Ioo_lbd (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  isFiniteMeasure_restrict.2 (by simp)

private lemma intervalIntegral_eq_setIntegral_Ioo_lbd {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ x in a..b, f x = ∫ x in Ioo a b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

private lemma inner_lp_eq_intervalIntegral_lbd {a b : ℝ} (hab : a ≤ b)
    (f g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ⟪f, g⟫_ℝ = ∫ x in a..b, (f : ℝ → ℝ) x * (g : ℝ → ℝ) x := by
  rw [L2.inner_def, intervalIntegral_eq_setIntegral_Ioo_lbd hab]
  exact integral_congr_ae (.of_forall fun x ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])

private lemma abs_log_le_two_mul_sub_log_lbd {y : ℝ} (hy : 0 < y) :
    |Real.log y| ≤ 2 * y - Real.log y := by
  by_cases h1 : 1 ≤ y
  · rw [abs_of_nonneg (Real.log_nonneg h1)]
    linarith [Real.log_le_sub_one_of_pos hy]
  · rw [abs_of_nonpos (Real.log_nonpos hy.le (not_le.mp h1).le)]
    linarith

private lemma log_le_self_lbd {y : ℝ} (hy : 0 < y) : Real.log y ≤ y := by
  linarith [Real.log_le_sub_one_of_pos hy]

private lemma interval_galerkin_deriv_integral_zero_lbd {a b : ℝ} (hab : a < b) {n : ℕ}
    (d : Fin n → ℝ) :
    ∫ x in a..b, deriv (intervalSineGalerkinFun a b d) x = 0 := by
  let g : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
    (intervalSineGalerkinW1p0 hab d : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
  have htr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab (intervalSineGalerkinW1p0 hab d).2
  have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub hab g
    ⟨a, left_mem_Icc.2 hab.le⟩ ⟨b, right_mem_Icc.2 hab.le⟩
  have ha : W1p.intervalRepresentativeL hab g ⟨a, left_mem_Icc.2 hab.le⟩ = 0 := by
    have h1 := congrArg Prod.fst htr
    rwa [W1p.intervalTraceL_apply] at h1
  have hb : W1p.intervalRepresentativeL hab g ⟨b, right_mem_Icc.2 hab.le⟩ = 0 := by
    have h2 := congrArg Prod.snd htr
    rwa [W1p.intervalTraceL_apply] at h2
  rw [ha, hb, sub_self] at hftc
  rw [← hftc, intervalIntegral_eq_setIntegral_Ioo_lbd hab.le,
    intervalIntegral_eq_setIntegral_Ioo_lbd hab.le]
  exact integral_congr_ae ((gradient_intervalSineGalerkinW1p0_ae hab d).symm.mono fun _ h ↦ h)

private lemma tau_l1_and_grad_int_bound_lbd {a b T μ θ_hat E₀ : ℝ} (hab : a < b)
    {n : ℕ} {c : ℝ → Fin n → ℝ}
    {θ_n : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hθ : 0 < θ_hat)
    (hpos : ∀ t ∈ Icc 0 T, ∀ x : Icc a b, θ_hat ≤ W1p.intervalRepresentativeL hab (θ_n t) x)
    (hθ_int_le : ∀ t ∈ Icc 0 T, ∫ x in a..b, (W1p.value (θ_n t) : ℝ → ℝ) x ≤ E₀)
    {τ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {τ_n : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {τ_nt f_τ : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hτ0_eq : τ_n 0 = τ₀)
    (hτ_rep : ∀ t ∈ Icc 0 T, ∀ x : Icc a b,
      W1p.intervalRepresentativeL hab (τ_n t) x =
        Real.log (W1p.intervalRepresentativeL hab (θ_n t) x))
    (hτ_ftc : ∀ t ∈ Icc 0 T,
      W1p.value (τ_n t) = W1p.value (τ_n 0) + ∫ s in (0 : ℝ)..t, τ_nt s)
    (hheat : IsIntervalNeumannHeatSol a b T 1 (τ_n 0) f_τ τ_n τ_nt)
    (hf_τ_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      (f_τ s : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        (fun x ↦ (W1p.gradient (τ_n s) : ℝ → ℝ) x ^ 2 +
          μ * deriv (intervalSineGalerkinFun a b (fun k ↦ deriv (fun r ↦ c r k) s)) x))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ x in a..b, |(W1p.value (τ_n t) : ℝ → ℝ) x|) ≤
      2 * E₀ - ∫ x in a..b, (W1p.value τ₀ : ℝ → ℝ) x := by
  have := isFiniteMeasure_Ioo_lbd a b
  have := isFiniteMeasure_Ioo_lbd 0 T
  let oneW : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := W1p.const 1
  let oneLp : Lp ℝ 2 (volume.restrict (Ioo a b)) := W1p.value oneW
  have h1_ae : (oneLp : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] fun _ ↦ (1 : ℝ) := by
    dsimp only [oneLp, oneW]; rw [W1p.value_const]; exact Lp.coeFn_const _ _ _
  have hL_eq : ∀ w : Lp ℝ 2 (volume.restrict (Ioo a b)),
      ⟪oneLp, w⟫_ℝ = ∫ x in a..b, (w : ℝ → ℝ) x := fun w ↦ by
    rw [inner_lp_eq_intervalIntegral_lbd hab.le, intervalIntegral_eq_setIntegral_Ioo_lbd hab.le,
      intervalIntegral_eq_setIntegral_Ioo_lbd hab.le]
    refine integral_congr_ae ?_
    filter_upwards [h1_ae] with x hx
    rw [hx, one_mul]
  have hint_τnt : IntervalIntegrable τ_nt volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
      ((hheat.2.2.1.integrable one_le_two).mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))
  have hcomm := ((innerSL ℝ oneLp).intervalIntegral_comp_comm hint_τnt).symm
  simp_rw [innerSL_apply_apply] at hcomm
  have hQ_eq : ∫ x in a..b, (W1p.value (τ_n t) : ℝ → ℝ) x =
      (∫ x in a..b, (W1p.value τ₀ : ℝ → ℝ) x) + ∫ s in (0 : ℝ)..t, ⟪oneLp, τ_nt s⟫_ℝ := by
    rw [← hL_eq (W1p.value (τ_n t)), ← hL_eq (W1p.value τ₀), ← hτ0_eq, hτ_ftc t ht,
      inner_add_right]
    exact congrArg (⟪oneLp, W1p.value (τ_n 0)⟫_ℝ + ·) hcomm
  have h_ae_s : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      ⟪oneLp, τ_nt s⟫_ℝ = ‖W1p.gradient (τ_n s)‖ ^ 2 := by
    filter_upwards [hheat.2.2.2.2, hf_τ_ae] with s hs_pde hs_f
    have htest := hs_pde oneW
    have hlhs : 1 * ⟪τ_nt s, W1p.value oneW⟫_ℝ +
        ⟪W1p.gradient (τ_n s), W1p.gradient oneW⟫_ℝ = ⟪oneLp, τ_nt s⟫_ℝ := by
      have hg0 : W1p.gradient oneW = 0 := W1p.gradient_const 1
      rw [one_mul, hg0, inner_zero_right, add_zero, real_inner_comm]
    have hrhs : ⟪f_τ s, W1p.value oneW⟫_ℝ = ‖W1p.gradient (τ_n s)‖ ^ 2 := by
      change ⟪f_τ s, oneLp⟫_ℝ = _
      rw [real_inner_comm, hL_eq (f_τ s), intervalIntegral_eq_setIntegral_Ioo_lbd hab.le]
      let g_s : Lp ℝ 2 (volume.restrict (Ioo a b)) := W1p.gradient (τ_n s)
      have hi1 : Integrable (fun x ↦ (W1p.gradient (τ_n s) : ℝ → ℝ) x ^ 2)
          (volume.restrict (Ioo a b)) :=
        (Lp.memLp g_s).integrable_sq
      have hi2 : Integrable (fun x ↦
          μ * deriv (intervalSineGalerkinFun a b (fun k ↦ deriv (fun r ↦ c r k) s)) x)
          (volume.restrict (Ioo a b)) := by
        have hc_d : Continuous (fun x ↦
            μ * deriv (intervalSineGalerkinFun a b (fun k ↦ deriv (fun r ↦ c r k) s)) x) :=
          continuous_const.mul ((contDiff_intervalSineGalerkinFun a b _).continuous_deriv (by simp))
        have := isFiniteMeasure_Ioo_lbd a b
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc_d.continuousOn
        exact (integrable_const M).mono' hc_d.aestronglyMeasurable
          ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦
            hM x (Ioo_subset_Icc_self hx))
      have hdz : ∫ x in Ioo a b,
          deriv (intervalSineGalerkinFun a b (fun k ↦ deriv (fun r ↦ c r k) s)) x = 0 := by
        rw [← intervalIntegral_eq_setIntegral_Ioo_lbd hab.le]
        exact interval_galerkin_deriv_integral_zero_lbd hab _
      have hsq_eq : ‖W1p.gradient (τ_n s)‖ ^ 2 =
          ∫ x in Ioo a b, (W1p.gradient (τ_n s) : ℝ → ℝ) x ^ 2 := by
        calc ‖W1p.gradient (τ_n s)‖ ^ 2
            = ∫ x in (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ),
                ‖(W1p.gradient (τ_n s) : ℝ → ℝ) x‖ ^ 2 :=
              (Lp.integral_norm_sq_eq_norm_sq (W1p.gradient (τ_n s))).symm
          _ = ∫ x in Ioo a b, (W1p.gradient (τ_n s) : ℝ → ℝ) x ^ 2 :=
              integral_congr_ae (.of_forall fun _ ↦ by
                dsimp only; rw [Real.norm_eq_abs, sq_abs])
      rw [integral_congr_ae hs_f, integral_add hi1 hi2, MeasureTheory.integral_const_mul,
        hdz, mul_zero, add_zero, hsq_eq]
    linarith
  have hQ_ge : ∫ x in a..b, (W1p.value τ₀ : ℝ → ℝ) x ≤
      ∫ x in a..b, (W1p.value (τ_n t) : ℝ → ℝ) x := by
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, ⟪oneLp, τ_nt s⟫_ℝ := by
      rw [intervalIntegral_eq_setIntegral_Ioo_lbd ht.1]
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) h_ae_s]
        with s hs
      rw [hs]; exact sq_nonneg _
    linarith
  have hi_abs : Integrable (fun x ↦ |(W1p.value (τ_n t) : ℝ → ℝ) x|)
      (volume.restrict (Ioo a b)) :=
    ((Lp.memLp (W1p.value (τ_n t))).integrable one_le_two).abs
  have hi_th : Integrable (fun x ↦ 2 * (W1p.value (θ_n t) : ℝ → ℝ) x)
      (volume.restrict (Ioo a b)) :=
    ((Lp.memLp (W1p.value (θ_n t))).integrable one_le_two).const_mul 2
  have hi_tau : Integrable (fun x ↦ (W1p.value (τ_n t) : ℝ → ℝ) x)
      (volume.restrict (Ioo a b)) :=
    (Lp.memLp (W1p.value (τ_n t))).integrable one_le_two
  have hi_bd : Integrable (fun x ↦ 2 * (W1p.value (θ_n t) : ℝ → ℝ) x -
      (W1p.value (τ_n t) : ℝ → ℝ) x) (volume.restrict (Ioo a b)) :=
    hi_th.sub hi_tau
  have hmono : ∫ x in Ioo a b, |(W1p.value (τ_n t) : ℝ → ℝ) x| ≤
      ∫ x in Ioo a b, (2 * (W1p.value (θ_n t) : ℝ → ℝ) x -
        (W1p.value (τ_n t) : ℝ → ℝ) x) := by
    refine integral_mono_ae hi_abs hi_bd ?_
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab (τ_n t),
      W1p.value_ae_eq_intervalRepresentativeL hab (θ_n t)] with x hτx hθx
    rw [hτx, hθx, hτ_rep t ht (projIcc a b hab.le x)]
    exact abs_log_le_two_mul_sub_log_lbd (hθ.trans_le (hpos t ht (projIcc a b hab.le x)))
  rw [integral_sub hi_th hi_tau, MeasureTheory.integral_const_mul,
    ← intervalIntegral_eq_setIntegral_Ioo_lbd hab.le,
    ← intervalIntegral_eq_setIntegral_Ioo_lbd hab.le,
    ← intervalIntegral_eq_setIntegral_Ioo_lbd hab.le] at hmono
  linarith [hθ_int_le t ht]

private lemma tau_cubic_integral_zero_lbd {a b : ℝ} (hab : a < b)
    {Φ_s : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {τ_n : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {g : Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hlo : Wkp.lowerOrder 1 Φ_s = τ_n)
    (hd2 : (fun x ↦ Wkp.iteratedGradient 1 Φ_s x 1) =ᵐ[volume.restrict (Ioo a b)]
      (fun x ↦ -g x))
    (hha : Wkp.derivIntervalRepresentativeL hab Φ_s ⟨a, left_mem_Icc.2 hab.le⟩ = 0)
    (hhb : Wkp.derivIntervalRepresentativeL hab Φ_s ⟨b, right_mem_Icc.2 hab.le⟩ = 0) :
    ∫ x in Ioo a b, (g : ℝ → ℝ) x * (W1p.gradient τ_n : ℝ → ℝ) x ^ 2 = 0 := by
  let dΦ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := Wkp.derivW1pL a b 2 Φ_s
  let γ : ℝ → ℝ := fun x ↦ W1p.intervalRepresentativeL hab dΦ (projIcc a b hab.le x)
  have hγ_ac : AbsolutelyContinuousOnInterval γ a b :=
    W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab dΦ
  have hγ_der : ∀ᵐ x, x ∈ uIoc a b → HasDerivAt γ (W1p.gradient dΦ x) x :=
    W1p.ae_hasDerivAt_intervalRepresentativeL hab dΦ
  let φ : ℝ → ℝ := fun z ↦ z ^ 3 / 3
  have hφ : ContDiff ℝ 1 φ := by fun_prop
  have hftc := hγ_ac.integral_fderiv_apply_eq_sub hγ_der hφ
  have hγa : γ a = 0 := by
    dsimp only [γ, dΦ]
    rw [projIcc_of_mem hab.le (left_mem_Icc.2 hab.le), ← Wkp.derivIntervalRepresentativeL_def]
    exact hha
  have hγb : γ b = 0 := by
    dsimp only [γ, dΦ]
    rw [projIcc_of_mem hab.le (right_mem_Icc.2 hab.le), ← Wkp.derivIntervalRepresentativeL_def]
    exact hhb
  rw [hγa, hγb, sub_self] at hftc
  have hfderiv : ∀ z v : ℝ, fderiv ℝ φ z v = v * z ^ 2 := fun z v ↦ by
    have hd : HasDerivAt φ (z ^ 2) z := by
      convert (hasDerivAt_pow 3 z).div_const 3 using 1; ring
    rw [hd.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  simp_rw [hfderiv] at hftc
  rw [intervalIntegral_eq_setIntegral_Ioo_lbd hab.le] at hftc
  have hneg : -∫ x in Ioo a b, (g : ℝ → ℝ) x * (W1p.gradient τ_n : ℝ → ℝ) x ^ 2 = 0 := by
    rw [← MeasureTheory.integral_neg, ← hftc]
    refine integral_congr_ae ?_
    have hdΦ_val : (W1p.value dΦ : ℝ → ℝ) = W1p.gradient τ_n := by
      dsimp only [dΦ]; rw [Wkp.value_derivW1pL, hlo]
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab dΦ,
      Wkp.gradient_derivW1pL_ae Φ_s, hd2] with x hv hg1 hg2
    dsimp only [γ, dΦ] at hv ⊢
    rw [← hv, hdΦ_val] at *
    rw [hg1, hg2]; ring
  linarith

private lemma tau_grad_norm_sq_bound_lbd {a b T μ C_unif : ℝ} (hab : a < b) (hT : 0 < T)
    {n : ℕ} {c : ℝ → Fin n → ℝ}
    (hutx_bd : ∀ s ∈ Icc 0 T,
      ‖W1p.gradient (intervalSineGalerkinW1p0 hab (fun k ↦ deriv (fun r ↦ c r k) s) :
        W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ≤ C_unif)
    {τ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {τ_n : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {τ_nt f_τ : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    {Φ : ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    (hτ0_eq : τ_n 0 = τ₀)
    (hf_τ_mem : MemLp f_τ 2 (volume.restrict (Ioo 0 T)))
    (hheat : IsIntervalNeumannHeatSol a b T 1 (τ_n 0) f_τ τ_n τ_nt)
    (hf_τ_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      (f_τ s : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        (fun x ↦ (W1p.gradient (τ_n s) : ℝ → ℝ) x ^ 2 +
          μ * deriv (intervalSineGalerkinFun a b (fun k ↦ deriv (fun r ↦ c r k) s)) x))
    (hΦ_spec : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      Wkp.lowerOrder 1 (Φ s) = τ_n s ∧
      (fun x ↦ Wkp.iteratedGradient 1 (Φ s) x 1) =ᵐ[volume.restrict (Ioo a b)]
        (fun x ↦ -(f_τ s - τ_nt s) x) ∧
      Wkp.derivIntervalRepresentativeL hab (Φ s) ⟨a, left_mem_Icc.2 hab.le⟩ = 0 ∧
      Wkp.derivIntervalRepresentativeL hab (Φ s) ⟨b, right_mem_Icc.2 hab.le⟩ = 0)
    (hc_cont : Continuous (fun t (k : Fin n) ↦ deriv (fun r ↦ c r k) t))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖W1p.gradient (τ_n t)‖ ^ 2 ≤ ‖W1p.gradient τ₀‖ ^ 2 + T * μ ^ 2 * C_unif ^ 2 := by
  have := isFiniteMeasure_Ioo_lbd a b
  have := isFiniteMeasure_Ioo_lbd 0 T
  have hen := intervalNeumannHeat_h1_energy_identity hab hT one_pos hf_τ_mem hheat ht
  rw [one_mul, hτ0_eq] at hen
  let u_tx : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)) := fun s ↦
    W1p.gradient (intervalSineGalerkinW1p0 hab (fun k ↦ deriv (fun r ↦ c r k) s) :
      W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
  have hutx_cont : Continuous u_tx := by
    have hgal : Continuous (fun s ↦ (intervalSineGalerkinW1p0 hab
        (fun k ↦ deriv (fun r ↦ c r k) s) : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)) := by
      simp_rw [intervalSineGalerkinW1p0_def]; push_cast
      exact continuous_finsetSum Finset.univ fun k _ ↦
        ((continuous_apply k).comp hc_cont).smul continuous_const
    exact ((W1p.gradientL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
      (p := 2)).continuous.comp hgal).congr fun _ ↦ W1p.gradientL_apply _
  have hutx_mem : MemLp (fun s ↦ μ • u_tx s) 2 (volume.restrict (Ioo 0 T)) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hutx_cont.continuousOn
    refine (MemLp.of_bound ((hutx_cont.continuousOn.aestronglyMeasurable
      measurableSet_Icc).mono_set Ioo_subset_Icc_self) M
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
        hM s (Ioo_subset_Icc_self hs))).const_smul μ
  have hsub_mem : MemLp (fun s ↦ f_τ s - τ_nt s) 2 (volume.restrict (Ioo 0 T)) :=
    hf_τ_mem.sub hheat.2.2.1
  have hint_diff : IntervalIntegrable (fun s ↦ ‖f_τ s - τ_nt s‖ ^ 2) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
      ((hsub_mem.norm.integrable_sq).mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))
  have hint_in1 : IntervalIntegrable (fun s ↦ ⟪f_τ s, τ_nt s⟫_ℝ) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
      ((hf_τ_mem.integrable_inner hheat.2.2.1).mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))
  have hint_t2 : IntervalIntegrable (fun s ↦ ‖τ_nt s‖ ^ 2) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
      ((hheat.2.2.1.norm.integrable_sq).mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))
  have hint_in2 : IntervalIntegrable (fun s ↦ ⟪f_τ s - τ_nt s, f_τ s⟫_ℝ) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
      ((hsub_mem.integrable_inner hf_τ_mem).mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))
  have hid_eq : (∫ s in (0 : ℝ)..t, ⟪f_τ s, τ_nt s⟫_ℝ) - ∫ s in (0 : ℝ)..t, ‖τ_nt s‖ ^ 2 =
      (∫ s in (0 : ℝ)..t, ⟪f_τ s - τ_nt s, f_τ s⟫_ℝ) -
        ∫ s in (0 : ℝ)..t, ‖f_τ s - τ_nt s‖ ^ 2 := by
    rw [← intervalIntegral.integral_sub hint_in1 hint_t2,
      ← intervalIntegral.integral_sub hint_in2 hint_diff]
    refine intervalIntegral.integral_congr_ae (.of_forall fun s _ ↦ ?_)
    rw [inner_sub_left, real_inner_self_eq_norm_sq, norm_sub_sq_real,
      real_inner_comm (τ_nt s) (f_τ s)]
    ring
  have hcancel_int : ∫ s in (0 : ℝ)..t, ⟪f_τ s - τ_nt s, f_τ s⟫_ℝ =
      ∫ s in (0 : ℝ)..t, ⟪f_τ s - τ_nt s, μ • u_tx s⟫_ℝ := by
    rw [intervalIntegral_eq_setIntegral_Ioo_lbd ht.1,
      intervalIntegral_eq_setIntegral_Ioo_lbd ht.1]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2)
        (hf_τ_ae.and hΦ_spec)] with s ⟨hf_s, hlo_s, hd2_s, ha_s, hb_s⟩
    let g₁ : Lp ℝ 2 (volume.restrict (Ioo a b)) := f_τ s - μ • u_tx s
    have hsplit : f_τ s = g₁ + μ • u_tx s := (sub_add_cancel (f_τ s) (μ • u_tx s)).symm
    have hg1_zero : ⟪f_τ s - τ_nt s, g₁⟫_ℝ = 0 := by
      rw [inner_lp_eq_intervalIntegral_lbd hab.le, intervalIntegral_eq_setIntegral_Ioo_lbd hab.le]
      have hcon : ∫ x in Ioo a b,
            ((f_τ s - τ_nt s : Lp ℝ 2 (volume.restrict (Ioo a b))) : ℝ → ℝ) x * (g₁ : ℝ → ℝ) x =
          ∫ x in Ioo a b,
            ((f_τ s - τ_nt s : Lp ℝ 2 (volume.restrict (Ioo a b))) : ℝ → ℝ) x *
              (W1p.gradient (τ_n s) : ℝ → ℝ) x ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (f_τ s) (μ • u_tx s), hf_s, Lp.coeFn_smul μ (u_tx s),
          gradient_intervalSineGalerkinW1p0_ae hab (fun k ↦ deriv (fun r ↦ c r k) s)] with
          x hsub hfx hsm hgx
        dsimp only [g₁] at hsub ⊢
        rw [hsub, Pi.sub_apply, hfx, hsm, Pi.smul_apply, smul_eq_mul]
        dsimp only [u_tx] at hgx ⊢
        rw [hgx]; ring
      rw [hcon]
      exact tau_cubic_integral_zero_lbd hab hlo_s hd2_s ha_s hb_s
    calc ⟪f_τ s - τ_nt s, f_τ s⟫_ℝ
        = ⟪f_τ s - τ_nt s, g₁ + μ • u_tx s⟫_ℝ := by rw [hsplit]
      _ = ⟪f_τ s - τ_nt s, g₁⟫_ℝ + ⟪f_τ s - τ_nt s, μ • u_tx s⟫_ℝ := inner_add_right _ _ _
      _ = ⟪f_τ s - τ_nt s, μ • u_tx s⟫_ℝ := by rw [hg1_zero, zero_add]
  have hyoung : ∫ s in (0 : ℝ)..t, ⟪f_τ s - τ_nt s, μ • u_tx s⟫_ℝ ≤
      (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..t, ‖f_τ s - τ_nt s‖ ^ 2) +
        (1 / 2 : ℝ) * (T * μ ^ 2 * C_unif ^ 2) := by
    have hi_in : Integrable (fun s ↦ ⟪f_τ s - τ_nt s, μ • u_tx s⟫_ℝ)
        (volume.restrict (Ioo 0 t)) :=
      (hsub_mem.integrable_inner hutx_mem).mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl)
    have hi_a : Integrable (fun s ↦ (1 / 2 : ℝ) * ‖f_τ s - τ_nt s‖ ^ 2)
        (volume.restrict (Ioo 0 t)) :=
      ((hsub_mem.norm.integrable_sq).const_mul _).mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl)
    have hi_b : Integrable (fun s ↦ (1 / 2 : ℝ) * ‖μ • u_tx s‖ ^ 2)
        (volume.restrict (Ioo 0 t)) :=
      ((hutx_mem.norm.integrable_sq).const_mul _).mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl)
    rw [intervalIntegral_eq_setIntegral_Ioo_lbd ht.1,
      intervalIntegral_eq_setIntegral_Ioo_lbd ht.1]
    have h1 := integral_mono hi_in (hi_a.add hi_b) fun s ↦ by
      simp only [Pi.add_apply]
      nlinarith only [real_inner_le_norm (f_τ s - τ_nt s) (μ • u_tx s),
        sq_nonneg (‖f_τ s - τ_nt s‖ - ‖μ • u_tx s‖)]
    rw [Pi.add_def, integral_add hi_a hi_b, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul] at h1
    have h2 : ∫ s in Ioo 0 t, ‖μ • u_tx s‖ ^ 2 ≤ T * μ ^ 2 * C_unif ^ 2 := by
      have hi_c : Integrable (fun _ : ℝ ↦ μ ^ 2 * C_unif ^ 2) (volume.restrict (Ioo 0 t)) :=
        integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
      have h3 := setIntegral_mono_on (hutx_mem.norm.integrable_sq.mono_measure
          (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))
        hi_c measurableSet_Ioo fun s hs ↦ by
        have hst : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hutx_bd s hst) 2) (sq_nonneg _)
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal ht.1] at h3
      exact h3.trans ((mul_le_mul_of_nonneg_right ht.2
        (mul_nonneg (sq_nonneg μ) (sq_nonneg C_unif))).trans_eq (by ring))
    linarith only [h1, h2]
  have hdiff_nn : 0 ≤ (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..t, ‖f_τ s - τ_nt s‖ ^ 2) :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _)
  linarith only [hen, hid_eq, hcancel_int, hyoung, hdiff_nn]

private lemma w1p_norm_le_of_l1_and_grad_lbd {a b M₁ M₂ : ℝ} (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (hl1 : ∫ x in a..b, |(W1p.value u : ℝ → ℝ) x| ≤ M₁)
    (hgrad : ‖W1p.gradient u‖ ≤ M₂) :
    ‖u‖ ≤ Real.sqrt (b - a) * ((b - a)⁻¹ * M₁ + Real.sqrt (b - a) * M₂) + M₂ := by
  have := isFiniteMeasure_Ioo_lbd a b
  have hba : 0 < b - a := sub_pos.2 hab
  let oneW : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := W1p.const 1
  let oneLp : Lp ℝ 2 (volume.restrict (Ioo a b)) := W1p.value oneW
  have h1_ae : (oneLp : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] fun _ ↦ (1 : ℝ) := by
    dsimp only [oneLp, oneW]; rw [W1p.value_const]; exact Lp.coeFn_const _ _ _
  have h1norm : ‖oneLp‖ = Real.sqrt (b - a) := by
    have hsq : ‖oneLp‖ ^ 2 = b - a := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      calc ∫ x in Ioo a b, ‖(oneLp : ℝ → ℝ) x‖ ^ 2
          = ∫ _ in Ioo a b, (1 : ℝ) :=
            integral_congr_ae (h1_ae.mono fun x hx ↦ by dsimp only; rw [hx]; norm_num)
        _ = b - a := by
            rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioo,
              ENNReal.toReal_ofReal hba.le]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hgrad_l1 : ∫ r in Ioo a b, |(W1p.gradient u : ℝ → ℝ) r| ≤ Real.sqrt (b - a) * M₂ := by
    let ag : Lp ℝ 2 (volume.restrict (Ioo a b)) := (Lp.memLp (W1p.gradient u)).abs.toLp _
    have hag_norm : ‖ag‖ = ‖W1p.gradient u‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
      exact integral_congr_ae ((Lp.memLp (W1p.gradient u)).abs.coeFn_toLp.mono fun x hx ↦ by
        dsimp only [ag]; rw [hx, Pi.abs_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs])
    have hin : ⟪oneLp, ag⟫_ℝ = ∫ r in Ioo a b, |(W1p.gradient u : ℝ → ℝ) r| := by
      rw [inner_lp_eq_intervalIntegral_lbd hab.le, intervalIntegral_eq_setIntegral_Ioo_lbd hab.le]
      refine integral_congr_ae ?_
      filter_upwards [h1_ae, (Lp.memLp (W1p.gradient u)).abs.coeFn_toLp] with r h1 h2
      dsimp only [ag]; rw [h1, h2, one_mul, Pi.abs_apply]
    have hcs := real_inner_le_norm oneLp ag
    rw [hin, h1norm, hag_norm] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left hgrad (Real.sqrt_nonneg _))
  let M_inf : ℝ := (b - a)⁻¹ * M₁ + Real.sqrt (b - a) * M₂
  have hrep_le : ∀ x : Icc a b, |W1p.intervalRepresentativeL hab u x| ≤ M_inf := by
    intro x
    have hpt : ∀ y (hy : y ∈ Ioo a b), |W1p.intervalRepresentativeL hab u x| ≤
        |W1p.intervalRepresentativeL hab u ⟨y, Ioo_subset_Icc_self hy⟩| +
          ∫ r in Ioo a b, |(W1p.gradient u : ℝ → ℝ) r| := by
      intro y hy
      have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub hab u
        ⟨y, Ioo_subset_Icc_self hy⟩ x
      dsimp only at hftc
      have hint_abs : |∫ r in y..x.1, (W1p.gradient u : ℝ → ℝ) r| ≤
          ∫ r in Ioo a b, |(W1p.gradient u : ℝ → ℝ) r| := by
        have h1 : |∫ r in y..x.1, (W1p.gradient u : ℝ → ℝ) r| ≤
            ∫ r in uIoc y x.1, |(W1p.gradient u : ℝ → ℝ) r| := by
          simpa only [Real.norm_eq_abs] using
            (intervalIntegral.norm_integral_le_integral_norm_uIoc
              (f := fun r ↦ (W1p.gradient u : ℝ → ℝ) r) (a := y) (b := x.1) (μ := volume))
        have hsub : uIoc y x.1 ⊆ Ioc a b := by
          rcases le_total y x.1 with hyx | hxy
          · rw [uIoc_of_le hyx]; exact Ioc_subset_Ioc hy.1.le x.2.2
          · rw [uIoc_of_ge hxy]; exact Ioc_subset_Ioc x.2.1 hy.2.le
        have hi_g : IntegrableOn (fun r ↦ |(W1p.gradient u : ℝ → ℝ) r|) (Ioc a b) volume := by
          rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
          exact ((Lp.memLp (W1p.gradient u)).integrable one_le_two).abs
        exact h1.trans ((setIntegral_mono_set hi_g (.of_forall fun _ ↦ abs_nonneg _)
          hsub.eventuallySubset).trans_eq integral_Ioc_eq_integral_Ioo)
      have hlin := eq_add_of_sub_eq' hftc.symm
      rw [hlin]
      exact (abs_add_le _ _).trans (add_le_add (le_refl _) hint_abs)
    have hi_rep1 : Integrable (fun y ↦
        |W1p.intervalRepresentativeL hab u (projIcc a b hab.le y)|)
        (volume.restrict (Ioo a b)) :=
      ((((W1p.intervalRepresentativeL hab u).continuous.comp
        continuous_projIcc).abs.continuousOn).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    have hi_rep : Integrable (fun y ↦
        |W1p.intervalRepresentativeL hab u (projIcc a b hab.le y)| +
          ∫ r in Ioo a b, |(W1p.gradient u : ℝ → ℝ) r|) (volume.restrict (Ioo a b)) :=
      hi_rep1.add (integrable_const _)
    have havg := integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) hi_rep
      ((ae_restrict_mem measurableSet_Ioo).mono fun y hy ↦ by
        have h0 := hpt y hy
        simpa only [projIcc_of_mem hab.le (Ioo_subset_Icc_self hy)] using h0)
    have hrep_eq : ∫ y in Ioo a b, |W1p.intervalRepresentativeL hab u (projIcc a b hab.le y)| =
        ∫ y in a..b, |(W1p.value u : ℝ → ℝ) y| := by
      rw [intervalIntegral_eq_setIntegral_Ioo_lbd hab.le]
      refine integral_congr_ae ?_
      filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab u] with y hy
      rw [hy]
    rw [integral_add hi_rep1 (integrable_const _),
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, Measure.real_def,
      Real.volume_Ioo, ENNReal.toReal_ofReal hba.le, hrep_eq] at havg
    have havg2 : (b - a) * |W1p.intervalRepresentativeL hab u x| ≤
        M₁ + (b - a) * (Real.sqrt (b - a) * M₂) := by
      nlinarith only [havg, hl1, hgrad_l1, hba]
    have hmul := mul_le_mul_of_nonneg_left havg2 (inv_nonneg.2 hba.le)
    rw [← mul_assoc, inv_mul_cancel₀ hba.ne', one_mul, mul_add, ← mul_assoc,
      inv_mul_cancel₀ hba.ne', one_mul] at hmul
    exact hmul
  have hMinf_nn : 0 ≤ M_inf := (abs_nonneg _).trans (hrep_le ⟨a, left_mem_Icc.2 hab.le⟩)
  have hval_le : ‖W1p.value u‖ ≤ Real.sqrt (b - a) * M_inf := by
    have hsq : ‖W1p.value u‖ ^ 2 ≤ (Real.sqrt (b - a) * M_inf) ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq, mul_pow, Real.sq_sqrt hba.le]
      have h1 : ∫ x in Ioo a b, ‖(W1p.value u : ℝ → ℝ) x‖ ^ 2 ≤ ∫ _ in Ioo a b, M_inf ^ 2 := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
          (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)) ?_
        filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab u] with x hx
        rw [hx, Real.norm_eq_abs, sq_abs]
        exact (sq_abs _).symm.trans_le
          (pow_le_pow_left₀ (abs_nonneg _) (hrep_le (projIcc a b hab.le x)) 2)
      rwa [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal hba.le] at h1
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hMinf_nn)
  exact (W1p.norm_le_norm_value_add_norm_gradient u).trans (add_le_add hval_le hgrad)

/-- **Lemma 4.7 (`\label{logarytmy}`), data-parameterized form:**
Given uniform bounds `E₀` on `∫_a^b θ_n(t)` and `C_unif` on `‖u_{n,t}(t)‖_{H¹₀}`, any
logarithmic heat data `(τ_n, τ_nt)` satisfies uniform bounds `‖τ_n t‖ ≤ C_log` for all
`t ∈ [0, T]` and `‖W1p.valueL.gelfandDual (τ_nt s)‖ ≤ C_log` for a.e. `s ∈ (0, T)`. -/
theorem log_approx_bounds_of_data {a b T μ θ_hat E₀ C_unif : ℝ} (hab : a < b) (hT : 0 < T)
    (hθ : 0 < θ_hat) (hCu : 0 ≤ C_unif)
    {u₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {v₀ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {n : ℕ} {c : ℝ → Fin n → ℝ}
    {θ_n : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ_nt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (happrox : IsApproxSolution1D a b T μ hab n u₀ v₀ θ₀ c θ_n θ_nt)
    (hpos : ∀ t ∈ Icc 0 T, ∀ x : Icc a b, θ_hat ≤ W1p.intervalRepresentativeL hab (θ_n t) x)
    (hθ_int_le : ∀ t ∈ Icc 0 T, ∫ x in a..b, (W1p.value (θ_n t) : ℝ → ℝ) x ≤ E₀)
    (hutx_bd : ∀ s ∈ Icc 0 T,
      ‖W1p.gradient (intervalSineGalerkinW1p0 hab (fun k ↦ deriv (fun r ↦ c r k) s) :
        W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ≤ C_unif)
    {τ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hτ₀_rep : ∀ x : Icc a b,
      W1p.intervalRepresentativeL hab τ₀ x =
        Real.log (W1p.intervalRepresentativeL hab θ₀ x)) :
    ∃ (τ_n : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
      (τ_nt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))),
      ContinuousOn τ_n (Icc 0 T) ∧
      MemLp τ_nt 2 (volume.restrict (Ioo 0 T)) ∧
      (∀ t ∈ Icc 0 T,
        W1p.value (τ_n t) = W1p.value (τ_n 0) + ∫ s in (0 : ℝ)..t, τ_nt s) ∧
      (∀ t ∈ Icc 0 T, ∀ x : Icc a b,
        W1p.intervalRepresentativeL hab (τ_n t) x =
          Real.log (W1p.intervalRepresentativeL hab (θ_n t) x)) ∧
      (let M₁ : ℝ := 2 * E₀ - ∫ x in a..b, (W1p.value τ₀ : ℝ → ℝ) x
       let G_max : ℝ := Real.sqrt (‖W1p.gradient τ₀‖ ^ 2 + T * μ ^ 2 * C_unif ^ 2)
       let C_h1 : ℝ := Real.sqrt (b - a) * ((b - a)⁻¹ * M₁ + Real.sqrt (b - a) * G_max) + G_max
       let C_dual : ℝ := G_max + sobolevIntervalConst (b - a) * G_max ^ 2 + |μ| * C_unif
       let C_log : ℝ := max C_h1 C_dual
       0 ≤ C_log ∧
       (∀ t ∈ Icc 0 T, ‖τ_n t‖ ≤ C_log) ∧
       (∀ᵐ s ∂volume.restrict (Ioo 0 T),
         ‖(W1p.valueL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2)).gelfandDual
           (τ_nt s)‖ ≤ C_log)) := by
  have := isFiniteMeasure_Ioo_lbd a b
  have := isFiniteMeasure_Ioo_lbd 0 T
  obtain ⟨τ_n, τ_nt, f_τ, Φ, hτ_cont, hτnt_mem, hf_τ_mem, hτ_ftc, hτ_rep, _, hheat,
      hf_τ_ae, hΦ_spec⟩ :=
    log_approx_heat_data hab hT hθ happrox hpos
  have hτ0_eq : τ_n 0 = τ₀ :=
    W1p.intervalRepresentativeL_injective hab <| ContinuousMap.ext fun x ↦ by
      rw [hτ_rep 0 (left_mem_Icc.2 hT.le) x, happrox.2.2.2.2.1, hτ₀_rep x]
  have hc_cont : Continuous (fun t (k : Fin n) ↦ deriv (fun r ↦ c r k) t) :=
    continuous_pi fun k ↦ (coeff_contDiff_deriv happrox.1 k).continuous
  let M₁ : ℝ := 2 * E₀ - ∫ x in a..b, (W1p.value τ₀ : ℝ → ℝ) x
  let G_max : ℝ := Real.sqrt (‖W1p.gradient τ₀‖ ^ 2 + T * μ ^ 2 * C_unif ^ 2)
  have hG_nn : 0 ≤ G_max := Real.sqrt_nonneg _
  let C_h1 : ℝ := Real.sqrt (b - a) * ((b - a)⁻¹ * M₁ + Real.sqrt (b - a) * G_max) + G_max
  let C_dual : ℝ := G_max + sobolevIntervalConst (b - a) * G_max ^ 2 + |μ| * C_unif
  let C_log : ℝ := max C_h1 C_dual
  have hCdual_nn : 0 ≤ C_dual := by have := sobolevIntervalConst_nonneg (b - a); positivity
  have hClog_nn : 0 ≤ C_log := hCdual_nn.trans (le_max_right _ _)
  have hgrad_bd : ∀ t ∈ Icc 0 T, ‖W1p.gradient (τ_n t)‖ ≤ G_max := fun t ht ↦ by
    have hsq := tau_grad_norm_sq_bound_lbd hab hT hutx_bd hτ0_eq hf_τ_mem hheat hf_τ_ae hΦ_spec
      hc_cont ht
    rw [← Real.sq_sqrt (by positivity : 0 ≤ ‖W1p.gradient τ₀‖ ^ 2 + T * μ ^ 2 * C_unif ^ 2)]
      at hsq
    exact le_of_sq_le_sq hsq hG_nn
  have hh1_bd : ∀ t ∈ Icc 0 T, ‖τ_n t‖ ≤ C_log := fun t ht ↦ by
    have hl1 := tau_l1_and_grad_int_bound_lbd hab hθ hpos hθ_int_le hτ0_eq hτ_rep hτ_ftc
      hheat hf_τ_ae ht
    exact (w1p_norm_le_of_l1_and_grad_lbd hab (τ_n t) hl1 (hgrad_bd t ht)).trans
      (le_max_left _ _)
  have hdual_bd : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      ‖(W1p.valueL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2)).gelfandDual
        (τ_nt s)‖ ≤ C_log := by
    filter_upwards [hheat.2.2.2.2, hf_τ_ae, ae_restrict_mem measurableSet_Ioo] with
      s hs_pde hs_f hs_oo
    have hs : s ∈ Icc 0 T := Ioo_subset_Icc_self hs_oo
    refine (ContinuousLinearMap.opNorm_le_bound _ hClog_nn fun v ↦ ?_)
    rw [ContinuousLinearMap.gelfandDual_apply, W1p.valueL_apply, Real.norm_eq_abs]
    have hpde := hs_pde v
    rw [one_mul] at hpde
    have hval_dual : ⟪τ_nt s, W1p.value v⟫_ℝ =
        ⟪f_τ s, W1p.value v⟫_ℝ - ⟪W1p.gradient (τ_n s), W1p.gradient v⟫_ℝ := by linarith
    rw [hval_dual]
    have ht1 : |⟪W1p.gradient (τ_n s), W1p.gradient v⟫_ℝ| ≤ G_max * ‖v‖ :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hgrad_bd s hs) (W1p.norm_gradient_le v) (norm_nonneg _) hG_nn)
    have ht2 : |⟪f_τ s, W1p.value v⟫_ℝ| ≤
        (sobolevIntervalConst (b - a) * G_max ^ 2 + |μ| * C_unif) * ‖v‖ := by
      let u_tx_s : Lp ℝ 2 (volume.restrict (Ioo a b)) :=
        W1p.gradient (intervalSineGalerkinW1p0 hab (fun k ↦ deriv (fun r ↦ c r k) s) :
          W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
      let g₁ : Lp ℝ 2 (volume.restrict (Ioo a b)) := f_τ s - μ • u_tx_s
      have hsplit : f_τ s = g₁ + μ • u_tx_s := (sub_add_cancel (f_τ s) (μ • u_tx_s)).symm
      rw [hsplit, inner_add_left]
      have hlin_bd : |⟪μ • u_tx_s, W1p.value v⟫_ℝ| ≤ (|μ| * C_unif) * ‖v‖ := by
        have h1 : |⟪μ • u_tx_s, W1p.value v⟫_ℝ| ≤ ‖μ • u_tx_s‖ * ‖W1p.value v‖ :=
          abs_real_inner_le_norm _ _
        have h2 : ‖μ • u_tx_s‖ ≤ |μ| * C_unif := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hutx_bd s hs) (abs_nonneg _)
        exact h1.trans (mul_le_mul h2 (W1p.norm_value_le v) (norm_nonneg _) (by positivity))
      have hquad_bd : |⟪g₁, W1p.value v⟫_ℝ| ≤ (sobolevIntervalConst (b - a) * G_max ^ 2) * ‖v‖ := by
        rw [inner_lp_eq_intervalIntegral_lbd hab.le, intervalIntegral_eq_setIntegral_Ioo_lbd hab.le]
        let g_s : Lp ℝ 2 (volume.restrict (Ioo a b)) := W1p.gradient (τ_n s)
        have hi_sq : Integrable (fun x ↦
            (sobolevIntervalConst (b - a) * ‖v‖) * (W1p.gradient (τ_n s) : ℝ → ℝ) x ^ 2)
            (volume.restrict (Ioo a b)) :=
          ((Lp.memLp g_s).integrable_sq).const_mul (sobolevIntervalConst (b - a) * ‖v‖)
        have hi_g1 : Integrable (fun x ↦ (g₁ : ℝ → ℝ) x * (W1p.value v : ℝ → ℝ) x)
            (volume.restrict (Ioo a b)) :=
          (Lp.memLp g₁).integrable_mul (Lp.memLp (W1p.value v))
        have h_ae : (fun x ↦ (g₁ : ℝ → ℝ) x * (W1p.value v : ℝ → ℝ) x)
            =ᵐ[volume.restrict (Ioo a b)]
            fun x ↦ (W1p.gradient (τ_n s) : ℝ → ℝ) x ^ 2 *
              W1p.intervalRepresentativeL hab v (projIcc a b hab.le x) := by
          filter_upwards [Lp.coeFn_sub (f_τ s) (μ • u_tx_s), hs_f, Lp.coeFn_smul μ u_tx_s,
            gradient_intervalSineGalerkinW1p0_ae hab (fun k ↦ deriv (fun r ↦ c r k) s),
            W1p.value_ae_eq_intervalRepresentativeL hab v] with x h1 h2 h3 h4 h5
          dsimp only [g₁, u_tx_s] at h1 h4 ⊢
          rw [h1, Pi.sub_apply, h2, h3, Pi.smul_apply, smul_eq_mul, h4, h5]; ring
        have hmono : |∫ x in Ioo a b, (g₁ : ℝ → ℝ) x * (W1p.value v : ℝ → ℝ) x| ≤
            ∫ x in Ioo a b,
              (sobolevIntervalConst (b - a) * ‖v‖) * (W1p.gradient (τ_n s) : ℝ → ℝ) x ^ 2 := by
          refine abs_integral_le_integral_abs.trans (integral_mono_ae hi_g1.abs hi_sq ?_)
          filter_upwards [h_ae] with x hx
          rw [hx, abs_mul]
          have hv_bd := W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst hab v
            (projIcc a b hab.le x)
          rw [abs_of_nonneg (sq_nonneg _), mul_comm]
          exact mul_le_mul_of_nonneg_right hv_bd (sq_nonneg _)
        rw [MeasureTheory.integral_const_mul] at hmono
        have hgsq : ∫ x in Ioo a b, (W1p.gradient (τ_n s) : ℝ → ℝ) x ^ 2 =
            ‖W1p.gradient (τ_n s)‖ ^ 2 := by
          rw [← Lp.integral_norm_sq_eq_norm_sq]
          exact integral_congr_ae (.of_forall fun _ ↦ by
            dsimp only; rw [Real.norm_eq_abs, sq_abs])
        rw [hgsq] at hmono
        have hsq_le : ‖W1p.gradient (τ_n s)‖ ^ 2 ≤ G_max ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hgrad_bd s hs) 2
        refine hmono.trans ?_
        calc (sobolevIntervalConst (b - a) * ‖v‖) * ‖W1p.gradient (τ_n s)‖ ^ 2
            ≤ (sobolevIntervalConst (b - a) * ‖v‖) * G_max ^ 2 :=
              mul_le_mul_of_nonneg_left hsq_le
                (mul_nonneg (sobolevIntervalConst_nonneg _) (norm_nonneg _))
          _ = (sobolevIntervalConst (b - a) * G_max ^ 2) * ‖v‖ := by ring
      exact (abs_add_le _ _).trans ((add_le_add hquad_bd hlin_bd).trans_eq (by ring))
    have hsum := (abs_sub _ _).trans (add_le_add ht2 ht1)
    exact hsum.trans ((le_of_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (le_max_right C_h1 C_dual) (norm_nonneg _)))
  exact ⟨τ_n, τ_nt, hτ_cont, hτnt_mem, hτ_ftc, hτ_rep, hClog_nn, hh1_bd, hdual_bd⟩

/-- **Lemma 4.7 (`\label{logarytmy}`): Uniform `n`-independent logarithmic temperature bounds.**
For fixed regular positive initial data `(u₀, v₀, θ₀)`, there exists a constant `C_log ≥ 0`
independent of `n` such that every `IsApproxSolution1D` admits logarithmic trajectory
`(τ_n, τ_nt)` with `τ_n(t, x) = log θ_n(t, x)`, `‖τ_n t‖_{H¹} ≤ C_log` for all `t ∈ [0, T]`,
and `‖W1p.valueL.gelfandDual (τ_nt s)‖_{(H¹)^*} ≤ C_log` for a.e. `s ∈ (0, T)`. -/
theorem log_approx_uniform_bounds {a b T μ : ℝ} (hab : a < b) (hT : 0 < T)
    {u₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {v₀ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hdata : IsInitialDataRegular1D a b hab u₀ θ₀) :
    ∃ C_log ≥ 0,
      ∀ {n : ℕ} {c : ℝ → Fin n → ℝ}
        {θ_n : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
        {θ_nt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))},
        IsApproxSolution1D a b T μ hab n u₀ v₀ θ₀ c θ_n θ_nt →
        ∃ (τ_n : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
          (τ_nt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))),
          ContinuousOn τ_n (Icc 0 T) ∧
          MemLp τ_nt 2 (volume.restrict (Ioo 0 T)) ∧
          (∀ t ∈ Icc 0 T,
            W1p.value (τ_n t) = W1p.value (τ_n 0) + ∫ s in (0 : ℝ)..t, τ_nt s) ∧
          (∀ t ∈ Icc 0 T, ∀ x : Icc a b,
            W1p.intervalRepresentativeL hab (τ_n t) x =
              Real.log (W1p.intervalRepresentativeL hab (θ_n t) x)) ∧
          (∀ t ∈ Icc 0 T, ‖τ_n t‖ ≤ C_log) ∧
          (∀ᵐ s ∂volume.restrict (Ioo 0 T),
            ‖(W1p.valueL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2)).gelfandDual
              (τ_nt s)‖ ≤ C_log) := by
  have := isFiniteMeasure_Ioo_lbd a b
  obtain ⟨C_unif, hCu_nn, hCu_bd⟩ := uniform_bounds_approx_1d (μ := μ) hab hT hdata
  rcases hdata with ⟨hu₀, θ_tilde, hθ_tilde_pos, hθ_tilde_le⟩
  let τ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
    logW1p hab hθ_tilde_pos θ₀ hθ_tilde_le
  let E₀ : ℝ :=
    (1 / 2 : ℝ) * ‖v₀‖ ^ 2 + (1 / 2 : ℝ) * ‖Wkp.firstOrder 1 u₀‖ ^ 2 +
      ∫ x in a..b, (W1p.value θ₀ : ℝ → ℝ) x
  let M₁ : ℝ := 2 * E₀ - ∫ x in a..b, (W1p.value τ₀ : ℝ → ℝ) x
  let G_max : ℝ := Real.sqrt (‖W1p.gradient τ₀‖ ^ 2 + T * μ ^ 2 * C_unif ^ 2)
  let C_h1 : ℝ := Real.sqrt (b - a) * ((b - a)⁻¹ * M₁ + Real.sqrt (b - a) * G_max) + G_max
  let C_dual : ℝ := G_max + sobolevIntervalConst (b - a) * G_max ^ 2 + |μ| * C_unif
  let C_log : ℝ := max C_h1 C_dual
  have hClog_nn : 0 ≤ C_log := by
    have := sobolevIntervalConst_nonneg (b - a)
    exact (by positivity : 0 ≤ C_dual).trans (le_max_right _ _)
  refine ⟨C_log, hClog_nn, fun {n c θ_n θ_nt} happrox ↦ ?_⟩
  obtain ⟨θ_hat, hθ_hat_pos, hpos⟩ :=
    approx_positivity_of_isApproxSolution1D hab hT ⟨hu₀, θ_tilde, hθ_tilde_pos, hθ_tilde_le⟩
      happrox
  have hθ_int_le : ∀ t ∈ Icc 0 T, ∫ x in a..b, (W1p.value (θ_n t) : ℝ → ℝ) x ≤ E₀ := fun t ht ↦ by
    have hen := (approx_total_energy_conservation hab hu₀ happrox ht).2
    have hv_nn : 0 ≤ (1 / 2 : ℝ) * ‖W1p0.valueL (intervalSineGalerkinW1p0 hab
        (fun k ↦ deriv (fun s ↦ c s k) t))‖ ^ 2 := by positivity
    have hu_nn : 0 ≤ (1 / 2 : ℝ) * ‖W1p.gradient
        (intervalSineGalerkinW1p0 hab (c t) : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 := by
      positivity
    dsimp only [E₀]; linarith only [hen, hv_nn, hu_nn]
  have hutx_bd : ∀ s ∈ Icc 0 T,
      ‖W1p.gradient (intervalSineGalerkinW1p0 hab (fun k ↦ deriv (fun r ↦ c r k) s) :
        W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ≤ C_unif := fun s hs ↦
    (W1p.norm_gradient_le _).trans ((hCu_bd happrox).1 s hs).2.1
  obtain ⟨τ_n, τ_nt, hτ_cont, hτnt_mem, hτ_ftc, hτ_rep, _, hh1, hdual⟩ :=
    log_approx_bounds_of_data hab hT hθ_hat_pos hCu_nn happrox hpos hθ_int_le hutx_bd
      (logW1p_rep hab hθ_tilde_pos θ₀ hθ_tilde_le)
  exact ⟨τ_n, τ_nt, hτ_cont, hτnt_mem, hτ_ftc, hτ_rep, hh1, hdual⟩

end Papers.arxiv_2303_12522
