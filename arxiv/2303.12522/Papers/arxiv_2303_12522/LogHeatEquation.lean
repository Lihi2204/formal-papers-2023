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

public import Papers.arxiv_2303_12522.LogBochnerFtc
public import Papers.arxiv_2303_12522.WeakLimitHelpers

import PaperLib.Analysis.Sobolev.IntervalEmbedding
import PaperLib.Analysis.Sobolev.LogHessian
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Neumann Heat Equation for Logarithmic Approximate Temperature (`arXiv:2303.12522`)

This module derives the Neumann heat equation
`IsIntervalNeumannHeatSol a b T 1 (τ_n 0) f_τ τ_n τ_nt` along `τ_n = log θ_n` with
`f_τ = (τ_{n,x})² + μ u_{n,tx}`, together with its a.e.-`t` `W^{2,2}(a, b)` homogeneous Neumann
lift `Φ(t) = log U(t)`.

## Main declarations

* `Papers.«arxiv-2303.12522».log_approx_heat_data`: packages continuity, `L²` time derivative,
  Bochner FTC, `IsIntervalNeumannHeatSol`, and `W^{2,2}(a, b)` Neumann lift `Φ` for `(τ_n, τ_nt)`.

## Source correspondence

* `main.tex`:
  * Section 4.3, proof of Lemma 4.7 (`\label{logarytmy}`, equation `\label{taueq}`): rigorous
    Sobolev/parabolic justification of the equation for `τ_n = log θ_n`.

-/

public section

noncomputable section

namespace Papers.arxiv_2303_12522

open Filter MeasureTheory Set TopologicalSpace intervalIntegral TauCeti TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace Interval Real Topology

private lemma isFiniteMeasure_Ioo_lh (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  isFiniteMeasure_restrict.2 (by simp)

private lemma intervalIntegral_eq_setIntegral_Ioo_wl {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ x in a..b, f x = ∫ x in Ioo a b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

private lemma tau_grad_sq_bound_at_t {a b θ_hat M_g : ℝ} (hab : a < b) (hθ : 0 < θ_hat)
    {θ_n : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {τ_n : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {rhs_Lp : Lp ℝ 2 (volume.restrict (Ioo a b))}
    {U : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    (hMg : ‖W1p.gradient θ_n‖ ≤ M_g)
    (hpos : ∀ x : Icc a b, θ_hat ≤ W1p.intervalRepresentativeL hab θ_n x)
    (hτ_grad : (W1p.gradient τ_n : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ (W1p.gradient θ_n : ℝ → ℝ) x /
        W1p.intervalRepresentativeL hab θ_n (projIcc a b hab.le x))
    (hlo : Wkp.lowerOrder 1 U = θ_n)
    (hnorm : ‖Wkp.iteratedGradient 1 U‖ = ‖rhs_Lp‖) :
    ∃ hm : MemLp (fun x ↦ (W1p.gradient τ_n : ℝ → ℝ) x ^ 2) 2 (volume.restrict (Ioo a b)),
      ‖hm.toLp _‖ ≤
        (sobolevIntervalConst (b - a) * (M_g + ‖rhs_Lp‖) / θ_hat ^ 2) * M_g := by
  have hMg_nn : 0 ≤ M_g := (norm_nonneg _).trans hMg
  let dU : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := Wkp.derivW1pL a b 2 U
  have hdU_norm : ‖dU‖ ≤ M_g + ‖rhs_Lp‖ := by
    have hsq : ‖dU‖ ^ 2 = ‖W1p.gradient θ_n‖ ^ 2 + ‖Wkp.iteratedGradient 1 U‖ ^ 2 := by
      have hgrad_eq : W1p.gradient (Wkp.lowerOrder 1 U) = W1p.gradient θ_n :=
        congrArg W1p.gradient hlo
      rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, Wkp.value_derivW1pL, hgrad_eq]
      congr 1
      rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ((Wkp.gradient_derivW1pL_ae U).mono fun x hx ↦ ?_)
      dsimp only; rw [hx, Real.norm_eq_abs]
      have hclm : ‖(U |> Wkp.iteratedGradient 1) x‖ = |Wkp.iteratedGradient 1 U x 1| := by
        refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun y ↦ ?_)
          (by simpa only [Real.norm_eq_abs, norm_one, mul_one] using
            (Wkp.iteratedGradient 1 U x).le_opNorm (1 : ℝ))
        have hy : Wkp.iteratedGradient 1 U x y = y • Wkp.iteratedGradient 1 U x 1 := by
          simpa only [smul_eq_mul, mul_one] using map_smul (Wkp.iteratedGradient 1 U x) y (1 : ℝ)
        rw [hy, smul_eq_mul, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
      rw [hclm]
    rw [hnorm] at hsq
    have h1 : ‖W1p.gradient θ_n‖ ^ 2 ≤ M_g ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hMg 2
    have h2 : 0 ≤ 2 * M_g * ‖rhs_Lp‖ := by positivity
    exact (abs_le_of_sq_le_sq' (by linarith) (by positivity)).2
  let M_dU : ℝ := sobolevIntervalConst (b - a) * (M_g + ‖rhs_Lp‖)
  have hMdU_nn : 0 ≤ M_dU := by have := sobolevIntervalConst_nonneg (b - a); positivity
  have hG_sup : ∀ x : Icc a b, |Wkp.derivIntervalRepresentativeL hab U x| ≤ M_dU := fun x ↦ by
    rw [Wkp.derivIntervalRepresentativeL_def]
    exact (W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst hab dU x).trans
      (mul_le_mul_of_nonneg_left hdU_norm (sobolevIntervalConst_nonneg _))
  have hG_ae : (W1p.gradient θ_n : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ Wkp.derivIntervalRepresentativeL hab U (projIcc a b hab.le x) := by
    have h1 := W1p.value_ae_eq_intervalRepresentativeL hab dU
    dsimp only [dU] at h1
    rw [Wkp.value_derivW1pL, hlo] at h1
    exact h1.mono fun x hx ↦ by rw [hx, Wkp.derivIntervalRepresentativeL_def]
  have hpt_bd : ∀ᵐ x ∂volume.restrict (Ioo a b),
      |(W1p.gradient τ_n : ℝ → ℝ) x ^ 2| ≤
        (M_dU / θ_hat ^ 2) * |(W1p.gradient θ_n : ℝ → ℝ) x| := by
    filter_upwards [hτ_grad, hG_ae] with x hx1 hx2
    set p := projIcc a b hab.le x
    have hx_pos := hθ.trans_le (hpos p)
    have hG_le : |(W1p.gradient θ_n : ℝ → ℝ) x| ≤ M_dU := by rw [hx2]; exact hG_sup p
    rw [abs_of_nonneg (sq_nonneg _), hx1, div_pow, ← sq_abs ((W1p.gradient θ_n : ℝ → ℝ) x), sq]
    calc (|(W1p.gradient θ_n : ℝ → ℝ) x| * |(W1p.gradient θ_n : ℝ → ℝ) x|) /
          (W1p.intervalRepresentativeL hab θ_n p ^ 2)
        ≤ (M_dU * |(W1p.gradient θ_n : ℝ → ℝ) x|) / θ_hat ^ 2 :=
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hG_le (abs_nonneg _))
            (sq_nonneg _)).trans
            (div_le_div_of_nonneg_left (by positivity) (pow_pos hθ 2)
              (pow_le_pow_left₀ hθ.le (hpos p) 2))
      _ = (M_dU / θ_hat ^ 2) * |(W1p.gradient θ_n : ℝ → ℝ) x| := by ring
  let g_bd : ℝ → ℝ := fun x ↦ (M_dU / θ_hat ^ 2) * |(W1p.gradient θ_n : ℝ → ℝ) x|
  have hg_bd_mem : MemLp g_bd 2 (volume.restrict (Ioo a b)) :=
    (Lp.memLp (W1p.gradient θ_n)).abs.const_mul (M_dU / θ_hat ^ 2)
  have hmeas : AEStronglyMeasurable (fun x ↦ (W1p.gradient τ_n : ℝ → ℝ) x ^ 2)
      (volume.restrict (Ioo a b)) :=
    (Lp.memLp (W1p.gradient τ_n)).aestronglyMeasurable.pow 2
  have hτsq_mem : MemLp (fun x ↦ (W1p.gradient τ_n : ℝ → ℝ) x ^ 2) 2
      (volume.restrict (Ioo a b)) := by
    refine hg_bd_mem.mono' hmeas ?_
    filter_upwards [hpt_bd] with x hx
    rw [Real.norm_eq_abs]; exact hx
  refine ⟨hτsq_mem, ?_⟩
  have hnorm_le : ‖hτsq_mem.toLp _‖ ≤
      ‖(M_dU / θ_hat ^ 2) • (Lp.memLp (W1p.gradient θ_n)).abs.toLp _‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hτsq_mem.coeFn_toLp,
      Lp.coeFn_smul (M_dU / θ_hat ^ 2) ((Lp.memLp (W1p.gradient θ_n)).abs.toLp _),
      (Lp.memLp (W1p.gradient θ_n)).abs.coeFn_toLp, hpt_bd] with x h1 h2 h3 hx
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.abs_apply, Real.norm_eq_abs, Real.norm_eq_abs]
    exact hx.trans (le_abs_self _)
  have ha_norm : ‖(Lp.memLp (W1p.gradient θ_n)).abs.toLp _‖ = ‖W1p.gradient θ_n‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae ((Lp.memLp (W1p.gradient θ_n)).abs.coeFn_toLp.mono
      fun x hx ↦ by dsimp only; rw [hx, Pi.abs_apply, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_abs])
  refine hnorm_le.trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), ha_norm]
  exact mul_le_mul_of_nonneg_left hMg (by positivity)

private lemma tau_grad_sq_memLp_traj {a b T μ θ_hat M_g : ℝ} (hab : a < b) (hT : 0 < T)
    (hθ : 0 < θ_hat) {n : ℕ} {c : ℝ → Fin n → ℝ}
    {θ_n : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ_nt f : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    {U : ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    (hf_mem : MemLp f 2 (volume.restrict (Ioo 0 T)))
    (hθn_cont : ContinuousOn θ_n (Icc 0 T))
    (hθnt_mem : MemLp θ_nt 2 (volume.restrict (Ioo 0 T)))
    (hpos : ∀ t ∈ Icc 0 T, ∀ x : Icc a b, θ_hat ≤ W1p.intervalRepresentativeL hab (θ_n t) x)
    (hMg : ∀ t ∈ Icc 0 T, ‖W1p.gradient (θ_n t)‖ ≤ M_g)
    (hU_spec : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Wkp.lowerOrder 1 (U t) = θ_n t ∧
      (fun x ↦ Wkp.iteratedGradient 1 (U t) x 1) =ᵐ[volume.restrict (Ioo a b)]
        (fun x ↦ -(f t - (1 : ℝ) • θ_nt t) x) ∧
      Wkp.derivIntervalRepresentativeL hab (U t) ⟨a, left_mem_Icc.2 hab.le⟩ = 0 ∧
      Wkp.derivIntervalRepresentativeL hab (U t) ⟨b, right_mem_Icc.2 hab.le⟩ = 0 ∧
      ‖Wkp.iteratedGradient 1 (U t)‖ = ‖f t - (1 : ℝ) • θ_nt t‖)
    (τ_n : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (hτ_cont : ContinuousOn τ_n (Icc 0 T))
    (hτ_grad : ∀ t ∈ Icc 0 T,
      (W1p.gradient (τ_n t) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        fun x ↦ (W1p.gradient (θ_n t) : ℝ → ℝ) x /
          W1p.intervalRepresentativeL hab (θ_n t) (projIcc a b hab.le x))
    (τ_grad_sq : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)))
    (hτ_sq_def : ∀ (t : ℝ) (hm : MemLp (fun x ↦ (W1p.gradient (τ_n t) : ℝ → ℝ) x ^ 2) 2
        (volume.restrict (Ioo a b))), τ_grad_sq t = hm.toLp _)
    (u_tx : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)))
    (hutx_mem : MemLp (fun t ↦ μ • u_tx t) 2 (volume.restrict (Ioo 0 T)))
    (f_τ : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)))
    (hf_τ_def : ∀ t, f_τ t = τ_grad_sq t + μ • u_tx t)
    (hc_cont : Continuous (fun t (k : Fin n) ↦ deriv (fun r ↦ c r k) t)) :
    MemLp f_τ 2 (volume.restrict (Ioo 0 T)) ∧
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      MemLp (fun x ↦ (W1p.gradient (τ_n t) : ℝ → ℝ) x ^ 2) 2 (volume.restrict (Ioo a b)) := by
  have := isFiniteMeasure_Ioo_lh a b
  have := isFiniteMeasure_Ioo_lh 0 T
  let _ := hc_cont
  let _ := hθn_cont
  have hMg_nn : 0 ≤ M_g := (norm_nonneg _).trans (hMg 0 (left_mem_Icc.2 hT.le))
  have hτ_sq_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      MemLp (fun x ↦ (W1p.gradient (τ_n t) : ℝ → ℝ) x ^ 2) 2 (volume.restrict (Ioo a b)) ∧
      ‖τ_grad_sq t‖ ≤
        (sobolevIntervalConst (b - a) * (M_g + ‖f t - θ_nt t‖) / θ_hat ^ 2) * M_g := by
    filter_upwards [hU_spec, ae_restrict_mem measurableSet_Ioo] with
      t ⟨hlo, _, _, _, hnorm⟩ ht_oo
    have ht : t ∈ Icc 0 T := Ioo_subset_Icc_self ht_oo
    rw [one_smul] at hnorm
    obtain ⟨hm, hle⟩ := tau_grad_sq_bound_at_t hab hθ (hMg t ht) (hpos t ht) (hτ_grad t ht)
      hlo hnorm
    refine ⟨hm, ?_⟩
    rw [hτ_sq_def t hm]
    exact hle
  let B := intervalSineHilbertBasis hab
  have hτ_sq_meas : AEStronglyMeasurable τ_grad_sq (volume.restrict (Ioo 0 T)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun N ↦ ?_)
      (.of_forall fun t ↦ ((B.hasSum_repr (τ_grad_sq t)).congr_fun fun k ↦ by
        rw [B.repr_apply_apply, real_inner_comm]).tendsto_sum_nat)
    refine Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun k _ ↦ ?_
    refine AEStronglyMeasurable.smul_const ?_ (B k)
    let mul_k : Lp ℝ 2 (volume.restrict (Ioo a b)) →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo a b)) :=
      mulContCLM (a := a) (b := b) (intervalSineMode a b k)
        (contDiff_intervalSineMode a b k).continuous
    let G_k : ℝ → ℝ := fun t ↦ ⟪mul_k (W1p.gradient (τ_n t)), W1p.gradient (τ_n t)⟫_ℝ
    have hgrad_cont : ContinuousOn (fun t ↦ W1p.gradient (τ_n t)) (Icc 0 T) :=
      ((W1p.gradientL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
        (p := 2)).continuous.comp_continuousOn hτ_cont).congr fun _ _ ↦
          (W1p.gradientL_apply _).symm
    have hGk_cont : ContinuousOn G_k (Icc 0 T) :=
      (mul_k.continuous.comp_continuousOn hgrad_cont).inner hgrad_cont
    refine ((hGk_cont.aestronglyMeasurable measurableSet_Icc).mono_set Ioo_subset_Icc_self).congr ?_
    filter_upwards [hτ_sq_ae] with t ⟨hm_t, _⟩
    dsimp only [G_k, B]
    rw [hτ_sq_def t hm_t, inner_lp_eq_intervalIntegral_wl hab.le,
      inner_lp_eq_intervalIntegral_wl hab.le,
      intervalIntegral_eq_setIntegral_Ioo_wl hab.le,
      intervalIntegral_eq_setIntegral_Ioo_wl hab.le]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulContCLM (a := a) (b := b) (intervalSineMode a b k)
        (contDiff_intervalSineMode a b k).continuous (W1p.gradient (τ_n t)),
      hm_t.coeFn_toLp, coeFn_intervalSineHilbertBasis hab k] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3]; ring
  have hτ_sq_mem : MemLp τ_grad_sq 2 (volume.restrict (Ioo 0 T)) := by
    have hbd_mem : MemLp (fun t ↦
        (sobolevIntervalConst (b - a) * (M_g + ‖f t - θ_nt t‖) / θ_hat ^ 2) * M_g)
        2 (volume.restrict (Ioo 0 T)) := by
      have h_lin : (fun t ↦ (sobolevIntervalConst (b - a) * (M_g + ‖f t - θ_nt t‖) / θ_hat ^ 2) *
          M_g) =
          fun t ↦ (sobolevIntervalConst (b - a) * M_g ^ 2 / θ_hat ^ 2) +
            (sobolevIntervalConst (b - a) * M_g / θ_hat ^ 2) * ‖f t - θ_nt t‖ := by
        ext t; ring
      rw [h_lin]
      exact (memLp_const _).add ((hf_mem.sub hθnt_mem).norm.const_mul _)
    refine hbd_mem.mono' hτ_sq_meas ?_
    filter_upwards [hτ_sq_ae] with t ⟨_, hle⟩
    exact hle
  have hf_τ_mem : MemLp f_τ 2 (volume.restrict (Ioo 0 T)) := by
    have hf_eq : f_τ = fun t ↦ τ_grad_sq t + μ • u_tx t := funext hf_τ_def
    rw [hf_eq]
    exact hτ_sq_mem.add hutx_mem
  exact ⟨hf_τ_mem, hτ_sq_ae.mono fun _ h ↦ h.1⟩

private lemma tau_phi_at_s {a b T μ θ_hat : ℝ} (hab : a < b) (hθ : 0 < θ_hat)
    {n : ℕ} {c : ℝ → Fin n → ℝ}
    {θ_n : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ_nt f : Lp ℝ 2 (volume.restrict (Ioo a b))}
    {U : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    (s : ℝ) (hs : s ∈ Icc 0 T)
    (hpos : ∀ x : Icc a b, θ_hat ≤ W1p.intervalRepresentativeL hab θ_n x)
    (hf_ae : (f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] fun x ↦
      μ * deriv (intervalSineGalerkinFun a b (fun k ↦ deriv (fun r ↦ c r k) s)) x *
        (W1p.value θ_n : ℝ → ℝ) x)
    (hlo : Wkp.lowerOrder 1 U = θ_n)
    (hUd2 : (fun x ↦ Wkp.iteratedGradient 1 U x 1) =ᵐ[volume.restrict (Ioo a b)]
      (fun x ↦ -(f - (1 : ℝ) • θ_nt) x))
    (hha : Wkp.derivIntervalRepresentativeL hab U ⟨a, left_mem_Icc.2 hab.le⟩ = 0)
    (hhb : Wkp.derivIntervalRepresentativeL hab U ⟨b, right_mem_Icc.2 hab.le⟩ = 0)
    {τ_n : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {τ_nt f_τ : Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hτ_val : (W1p.value τ_n : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ Real.log (W1p.intervalRepresentativeL hab θ_n (projIcc a b hab.le x)))
    (hτ_grad : (W1p.gradient τ_n : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ (W1p.gradient θ_n : ℝ → ℝ) x /
        W1p.intervalRepresentativeL hab θ_n (projIcc a b hab.le x))
    (hτnt_eq : τ_nt = divRepLp hab hθ θ_nt θ_n hpos)
    (hf_τ_s : (f_τ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      (fun x ↦ (W1p.gradient τ_n : ℝ → ℝ) x ^ 2 +
        μ * deriv (intervalSineGalerkinFun a b (fun k ↦ deriv (fun r ↦ c r k) s)) x)) :
    ∃ Φ_s : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2,
      Wkp.lowerOrder 1 Φ_s = τ_n ∧
      (fun x ↦ Wkp.iteratedGradient 1 Φ_s x 1) =ᵐ[volume.restrict (Ioo a b)]
        (fun x ↦ -(f_τ - τ_nt) x) ∧
      Wkp.derivIntervalRepresentativeL hab Φ_s ⟨a, left_mem_Icc.2 hab.le⟩ = 0 ∧
      Wkp.derivIntervalRepresentativeL hab Φ_s ⟨b, right_mem_Icc.2 hab.le⟩ = 0 := by
  let _ := hs
  have hpos_U : ∀ x : Icc a b, 0 < W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 U) x :=
    fun x ↦ by rw [hlo]; exact hθ.trans_le (hpos x)
  obtain ⟨Φ_s, hΦ0, hΦ1, hΦ2⟩ := Wkp.exists_two_log_of_wkp hab U hpos_U
  have hΦ_lo : Wkp.lowerOrder 1 Φ_s = τ_n := by
    apply W1p.ext_value; apply Lp.ext
    rw [Wkp.value_lowerOrder_one Φ_s]
    have hlog_eq : (fun x ↦ Real.log (W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 U)
        (projIcc a b hab.le x))) =ᵐ[volume.restrict (Ioo a b)]
        fun x ↦ Real.log (W1p.intervalRepresentativeL hab θ_n (projIcc a b hab.le x)) :=
      .of_forall fun _ ↦ by rw [hlo]
    exact hΦ0.trans (hlog_eq.trans hτ_val.symm)
  have hΦ_d2 : (fun x ↦ Wkp.iteratedGradient 1 Φ_s x 1) =ᵐ[volume.restrict (Ioo a b)]
      (fun x ↦ -(f_τ - τ_nt) x) := by
    filter_upwards [hΦ2, hUd2, hf_ae,
      W1p.value_ae_eq_intervalRepresentativeL hab θ_n,
      hf_τ_s, coeFn_divRepLp hab hθ θ_nt θ_n hpos,
      Lp.coeFn_sub f θ_nt, Lp.coeFn_sub f_τ τ_nt,
      W1p.value_ae_eq_intervalRepresentativeL hab (Wkp.derivW1pL a b 2 U),
      hτ_grad] with
      x hx2 hU2x hf_s hθvx hfτx hτnt_x hsub1 hsub2 hdUx hτgx
    have hGx_eq : (W1p.gradient θ_n : ℝ → ℝ) x =
        Wkp.derivIntervalRepresentativeL hab U (projIcc a b hab.le x) := by
      rw [← hlo, ← Wkp.value_derivW1pL U, hdUx, Wkp.derivIntervalRepresentativeL_def]
    have hθx_ne : W1p.intervalRepresentativeL hab θ_n (projIcc a b hab.le x) ≠ 0 :=
      (hθ.trans_le (hpos (projIcc a b hab.le x))).ne'
    rw [one_smul] at hU2x
    rw [hx2, hlo, hU2x, hsub1, Pi.sub_apply, hf_s, hθvx, hsub2, Pi.sub_apply, hfτx, hτnt_eq,
      hτnt_x, hτgx, hGx_eq]
    field_simp [hθx_ne]
    ring
  have hΦ_der_eq : ∀ x : Icc a b,
      Wkp.derivIntervalRepresentativeL hab Φ_s x =
        Wkp.derivIntervalRepresentativeL hab U x / W1p.intervalRepresentativeL hab θ_n x := by
    have hae : (fun x : ℝ ↦ Wkp.derivIntervalRepresentativeL hab Φ_s (projIcc a b hab.le x))
        =ᵐ[volume.restrict (Icc a b)]
        fun x ↦ Wkp.derivIntervalRepresentativeL hab U (projIcc a b hab.le x) /
          W1p.intervalRepresentativeL hab θ_n (projIcc a b hab.le x) := by
      rw [← restrict_Ioo_eq_restrict_Icc]
      filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab (Wkp.derivW1pL a b 2 Φ_s),
        hΦ1] with x hx1 hx2
      rw [Wkp.derivIntervalRepresentativeL_def hab Φ_s, ← hx1, Wkp.value_derivW1pL, hx2, hlo]
    have hcont1 : ContinuousOn
        (fun x ↦ Wkp.derivIntervalRepresentativeL hab Φ_s (projIcc a b hab.le x)) (Icc a b) :=
      ((Wkp.derivIntervalRepresentativeL hab Φ_s).continuous.comp continuous_projIcc).continuousOn
    have hcont2 : ContinuousOn
        (fun x ↦ Wkp.derivIntervalRepresentativeL hab U (projIcc a b hab.le x) /
          W1p.intervalRepresentativeL hab θ_n (projIcc a b hab.le x)) (Icc a b) :=
      (((Wkp.derivIntervalRepresentativeL hab U).continuous.comp continuous_projIcc).div
        ((W1p.intervalRepresentativeL hab θ_n).continuous.comp continuous_projIcc)
        fun x ↦ (hθ.trans_le (hpos (projIcc a b hab.le x))).ne').continuousOn
    have heqOn := Measure.eqOn_Icc_of_ae_eq volume hab.ne hae hcont1 hcont2
    intro x
    simpa only [projIcc_of_mem hab.le x.2] using heqOn x.2
  refine ⟨Φ_s, hΦ_lo, hΦ_d2, ?_, ?_⟩
  · rw [hΦ_der_eq ⟨a, left_mem_Icc.2 hab.le⟩, hha, zero_div]
  · rw [hΦ_der_eq ⟨b, right_mem_Icc.2 hab.le⟩, hhb, zero_div]

private lemma tau_neumann_pde_at {a : ℝ} {b : ℝ} (hab : a < b)
    {Φ_s : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {τ_n : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {f_τ τ_nt : Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hlo : Wkp.lowerOrder 1 Φ_s = τ_n)
    (hd2 : (fun x ↦ Wkp.iteratedGradient 1 Φ_s x 1) =ᵐ[volume.restrict (Ioo a b)]
      (fun x ↦ -(f_τ - τ_nt) x))
    (hha : Wkp.derivIntervalRepresentativeL hab Φ_s ⟨a, left_mem_Icc.2 hab.le⟩ = 0)
    (hhb : Wkp.derivIntervalRepresentativeL hab Φ_s ⟨b, right_mem_Icc.2 hab.le⟩ = 0)
    (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    1 * ⟪τ_nt, W1p.value v⟫_ℝ + ⟪W1p.gradient τ_n, W1p.gradient v⟫_ℝ = ⟪f_τ, W1p.value v⟫_ℝ := by
  let dΦ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := Wkp.derivW1pL a b 2 Φ_s
  have hibp := W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hab dΦ v
  have htr1 : (W1p.intervalTraceL hab dΦ).1 = 0 := by
    rw [W1p.intervalTraceL_apply, ← Wkp.derivIntervalRepresentativeL_def]; exact hha
  have htr2 : (W1p.intervalTraceL hab dΦ).2 = 0 := by
    rw [W1p.intervalTraceL_apply, ← Wkp.derivIntervalRepresentativeL_def]; exact hhb
  rw [htr1, htr2, zero_mul, zero_mul, sub_self, zero_sub] at hibp
  have h1 : ∫ x in a..b, W1p.intervalRepresentativeL hab dΦ (projIcc a b hab.le x) *
      (W1p.gradient v : ℝ → ℝ) x = ⟪W1p.gradient τ_n, W1p.gradient v⟫_ℝ := by
    rw [inner_lp_eq_intervalIntegral_wl hab.le,
      intervalIntegral_eq_setIntegral_Ioo_wl hab.le,
      intervalIntegral_eq_setIntegral_Ioo_wl hab.le]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab dΦ] with x hx
    dsimp only [dΦ] at hx
    rw [← hx, Wkp.value_derivW1pL, hlo]
  have h2 : ∫ x in a..b, (W1p.gradient dΦ : ℝ → ℝ) x *
      W1p.intervalRepresentativeL hab v (projIcc a b hab.le x) =
      -⟪f_τ - τ_nt, W1p.value v⟫_ℝ := by
    rw [inner_lp_eq_intervalIntegral_wl hab.le, ← intervalIntegral.integral_neg,
      intervalIntegral_eq_setIntegral_Ioo_wl hab.le,
      intervalIntegral_eq_setIntegral_Ioo_wl hab.le]
    refine integral_congr_ae ?_
    filter_upwards [Wkp.gradient_derivW1pL_ae Φ_s, hd2,
      W1p.value_ae_eq_intervalRepresentativeL hab v] with x h1 h2 h3
    dsimp only [dΦ]
    rw [h1, h2, ← h3]; ring
  rw [h1, h2] at hibp
  rw [one_mul, inner_sub_left] at *
  linarith

/-- Bundled logarithmic heat trajectory data `(τ_n, τ_nt, Φ, f_τ)` associated with any
approximate solution `(c, θ_n, θ_nt)` satisfying `θ_n ≥ θ_hat > 0`. -/
theorem log_approx_heat_data {a b T μ θ_hat : ℝ} (hab : a < b) (hT : 0 < T) (hθ : 0 < θ_hat)
    {u₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {v₀ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {n : ℕ} {c : ℝ → Fin n → ℝ}
    {θ_n : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ_nt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (happrox : IsApproxSolution1D a b T μ hab n u₀ v₀ θ₀ c θ_n θ_nt)
    (hpos : ∀ t ∈ Icc 0 T, ∀ x : Icc a b, θ_hat ≤ W1p.intervalRepresentativeL hab (θ_n t) x) :
    ∃ (τ_n : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
      (τ_nt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)))
      (f_τ : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)))
      (Φ : ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2),
      ContinuousOn τ_n (Icc 0 T) ∧
      MemLp τ_nt 2 (volume.restrict (Ioo 0 T)) ∧
      MemLp f_τ 2 (volume.restrict (Ioo 0 T)) ∧
      (∀ t ∈ Icc 0 T,
        W1p.value (τ_n t) = W1p.value (τ_n 0) + ∫ s in (0 : ℝ)..t, τ_nt s) ∧
      (∀ t ∈ Icc 0 T, ∀ x : Icc a b,
        W1p.intervalRepresentativeL hab (τ_n t) x =
          Real.log (W1p.intervalRepresentativeL hab (θ_n t) x)) ∧
      (∀ t ∈ Icc 0 T,
        (W1p.gradient (τ_n t) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
          fun x ↦ (W1p.gradient (θ_n t) : ℝ → ℝ) x /
            W1p.intervalRepresentativeL hab (θ_n t) (projIcc a b hab.le x)) ∧
      IsIntervalNeumannHeatSol a b T 1 (τ_n 0) f_τ τ_n τ_nt ∧
      (∀ᵐ s ∂volume.restrict (Ioo 0 T),
        (f_τ s : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
          (fun x ↦ (W1p.gradient (τ_n s) : ℝ → ℝ) x ^ 2 +
            μ * deriv (intervalSineGalerkinFun a b (fun k ↦ deriv (fun r ↦ c r k) s)) x)) ∧
      (∀ᵐ s ∂volume.restrict (Ioo 0 T),
        Wkp.lowerOrder 1 (Φ s) = τ_n s ∧
        (fun x ↦ Wkp.iteratedGradient 1 (Φ s) x 1) =ᵐ[volume.restrict (Ioo a b)]
          (fun x ↦ -(f_τ s - τ_nt s) x) ∧
        Wkp.derivIntervalRepresentativeL hab (Φ s) ⟨a, left_mem_Icc.2 hab.le⟩ = 0 ∧
        Wkp.derivIntervalRepresentativeL hab (Φ s) ⟨b, right_mem_Icc.2 hab.le⟩ = 0) := by
  have := isFiniteMeasure_Ioo_lh a b
  have := isFiniteMeasure_Ioo_lh 0 T
  classical
  obtain ⟨f, _, hf_mem, hheat, hf_ae⟩ :=
    isIntervalNeumannHeatSol_of_isApproxSolution1D hab happrox
  obtain ⟨U, hU_spec⟩ := intervalNeumannHeat_ae_wkpTwo hab hheat
  let τ_n : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := fun t ↦
    if ht : t ∈ Icc 0 T then logW1p hab hθ (θ_n t) (hpos t ht) else 0
  let τ_nt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)) := fun t ↦
    if ht : t ∈ Icc 0 T then divRepLp hab hθ (θ_nt t) (θ_n t) (hpos t ht) else 0
  have hτ_cont : ContinuousOn τ_n (Icc 0 T) := continuousOn_logW1p hab hθ hheat.1 hpos
  have hτnt_mem : MemLp τ_nt 2 (volume.restrict (Ioo 0 T)) :=
    memLp_divRepLp_traj hab hθ hheat.1 hheat.2.2.1 hpos
  have hτ_eq : ∀ (t : ℝ) (ht : t ∈ Icc 0 T), τ_n t = logW1p hab hθ (θ_n t) (hpos t ht) :=
    fun t ht ↦ dite_eq_left ht
  have hτnt_eq : ∀ (t : ℝ) (ht : t ∈ Icc 0 T),
      τ_nt t = divRepLp hab hθ (θ_nt t) (θ_n t) (hpos t ht) :=
    fun t ht ↦ dite_eq_left ht
  have hτ_ftc : ∀ t ∈ Icc 0 T,
      W1p.value (τ_n t) = W1p.value (τ_n 0) + ∫ s in (0 : ℝ)..t, τ_nt s := fun t ht ↦
    log_bochner_ftc hab hT hθ hheat.1 hheat.2.2.1 hheat.2.2.2.1 hpos τ_n hτ_cont hτ_eq τ_nt
      hτnt_mem hτnt_eq ht
  have hτ_rep : ∀ t ∈ Icc 0 T, ∀ x : Icc a b,
      W1p.intervalRepresentativeL hab (τ_n t) x =
        Real.log (W1p.intervalRepresentativeL hab (θ_n t) x) := fun t ht x ↦ by
    rw [hτ_eq t ht, logW1p_rep]
  have hτ_grad : ∀ t ∈ Icc 0 T,
      (W1p.gradient (τ_n t) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        fun x ↦ (W1p.gradient (θ_n t) : ℝ → ℝ) x /
          W1p.intervalRepresentativeL hab (θ_n t) (projIcc a b hab.le x) := fun t ht ↦ by
    rw [hτ_eq t ht]; exact logW1p_grad hab hθ (θ_n t) (hpos t ht)
  let τ_grad_sq : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)) := fun t ↦
    if hm : MemLp (fun x ↦ (W1p.gradient (τ_n t) : ℝ → ℝ) x ^ 2) 2
        (volume.restrict (Ioo a b)) then
      hm.toLp _
    else 0
  have hτ_sq_def : ∀ (t : ℝ) (hm : MemLp (fun x ↦ (W1p.gradient (τ_n t) : ℝ → ℝ) x ^ 2) 2
      (volume.restrict (Ioo a b))), τ_grad_sq t = hm.toLp _ := fun t hm ↦ dite_eq_left hm
  let u_tx : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)) := fun t ↦
    W1p.gradient (intervalSineGalerkinW1p0 hab (fun k ↦ deriv (fun r ↦ c r k) t) :
      W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
  have hc1 : Continuous (fun t (k : Fin n) ↦ deriv (fun r ↦ c r k) t) :=
    continuous_pi fun k ↦ (coeff_contDiff_deriv happrox.1 k).continuous
  have hutx_cont : Continuous u_tx := by
    have hgal : Continuous (fun t ↦ (intervalSineGalerkinW1p0 hab
        (fun k ↦ deriv (fun r ↦ c r k) t) : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)) := by
      simp_rw [intervalSineGalerkinW1p0_def]; push_cast
      exact continuous_finsetSum Finset.univ fun k _ ↦
        ((continuous_apply k).comp hc1).smul continuous_const
    exact ((W1p.gradientL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
      (p := 2)).continuous.comp hgal).congr fun _ ↦ W1p.gradientL_apply _
  have hutx_mem : MemLp (fun t ↦ μ • u_tx t) 2 (volume.restrict (Ioo 0 T)) :=
    (memLp_two_Ioo_of_continuousOn_lt hutx_cont.continuousOn).const_smul μ
  obtain ⟨M_g, hMg⟩ : ∃ M_g : ℝ, ∀ t ∈ Icc 0 T, ‖W1p.gradient (θ_n t)‖ ≤ M_g := by
    have hg_cont : ContinuousOn (fun t ↦ ‖W1p.gradient (θ_n t)‖) (Icc 0 T) :=
      ((W1p.gradientL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
        (p := 2)).continuous.norm.comp_continuousOn hheat.1).congr fun _ _ ↦
        (congrArg norm (W1p.gradientL_apply _)).symm
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
    exact ⟨M, fun t ht ↦ (le_abs_self _).trans (hM t ht)⟩
  let f_τ : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)) := fun t ↦ τ_grad_sq t + μ • u_tx t
  obtain ⟨hf_τ_mem, hτ_sq_ae⟩ :=
    tau_grad_sq_memLp_traj (c := c) hab hT hθ hf_mem hheat.1 hheat.2.2.1 hpos hMg hU_spec
      τ_n hτ_cont hτ_grad τ_grad_sq hτ_sq_def u_tx hutx_mem f_τ (fun _ ↦ rfl) hc1
  have hf_τ_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      (f_τ s : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        (fun x ↦ (W1p.gradient (τ_n s) : ℝ → ℝ) x ^ 2 +
          μ * deriv (intervalSineGalerkinFun a b (fun k ↦ deriv (fun r ↦ c r k) s)) x) := by
    filter_upwards [hτ_sq_ae] with s hm_s
    filter_upwards [Lp.coeFn_add (τ_grad_sq s) (μ • u_tx s), hm_s.coeFn_toLp,
      Lp.coeFn_smul μ (u_tx s),
      gradient_intervalSineGalerkinW1p0_ae hab (fun k ↦ deriv (fun r ↦ c r k) s)] with
      x hadd h1 h2 h3
    dsimp only [f_τ, u_tx] at hadd ⊢
    rw [hadd, Pi.add_apply, hτ_sq_def s hm_s, h1, h2, Pi.smul_apply, smul_eq_mul, h3]
  have hΦ_ex : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      ∃ Φ_s : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2,
        Wkp.lowerOrder 1 Φ_s = τ_n s ∧
        (fun x ↦ Wkp.iteratedGradient 1 Φ_s x 1) =ᵐ[volume.restrict (Ioo a b)]
          (fun x ↦ -(f_τ s - τ_nt s) x) ∧
        Wkp.derivIntervalRepresentativeL hab Φ_s ⟨a, left_mem_Icc.2 hab.le⟩ = 0 ∧
        Wkp.derivIntervalRepresentativeL hab Φ_s ⟨b, right_mem_Icc.2 hab.le⟩ = 0 := by
    filter_upwards [hU_spec, hf_τ_ae, ae_restrict_mem measurableSet_Ioo] with
      s ⟨hlo, hUd2, hha, hhb, _⟩ hfτs hs_oo
    have hs : s ∈ Icc 0 T := Ioo_subset_Icc_self hs_oo
    have hτ_val : (W1p.value (τ_n s) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        fun x ↦ Real.log (W1p.intervalRepresentativeL hab (θ_n s) (projIcc a b hab.le x)) := by
      rw [hτ_eq s hs]; exact logW1p_value hab hθ (θ_n s) (hpos s hs)
    exact tau_phi_at_s hab hθ s hs (hpos s hs) (hf_ae s) hlo hUd2 hha hhb
      hτ_val (hτ_grad s hs) (hτnt_eq s hs) hfτs
  let Φ : ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2 := fun s ↦
    if hs : ∃ Φ_s : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2,
        Wkp.lowerOrder 1 Φ_s = τ_n s ∧
        (fun x ↦ Wkp.iteratedGradient 1 Φ_s x 1) =ᵐ[volume.restrict (Ioo a b)]
          (fun x ↦ -(f_τ s - τ_nt s) x) ∧
        Wkp.derivIntervalRepresentativeL hab Φ_s ⟨a, left_mem_Icc.2 hab.le⟩ = 0 ∧
        Wkp.derivIntervalRepresentativeL hab Φ_s ⟨b, right_mem_Icc.2 hab.le⟩ = 0 then
      hs.choose
    else 0
  have hΦ_spec : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      Wkp.lowerOrder 1 (Φ s) = τ_n s ∧
      (fun x ↦ Wkp.iteratedGradient 1 (Φ s) x 1) =ᵐ[volume.restrict (Ioo a b)]
        (fun x ↦ -(f_τ s - τ_nt s) x) ∧
      Wkp.derivIntervalRepresentativeL hab (Φ s) ⟨a, left_mem_Icc.2 hab.le⟩ = 0 ∧
      Wkp.derivIntervalRepresentativeL hab (Φ s) ⟨b, right_mem_Icc.2 hab.le⟩ = 0 := by
    filter_upwards [hΦ_ex] with s hs
    dsimp only [Φ]
    rw [dite_eq_left hs]
    exact hs.choose_spec
  have hτ_pde : ∀ᵐ s ∂volume.restrict (Ioo 0 T), ∀ v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      1 * ⟪τ_nt s, W1p.value v⟫_ℝ + ⟪W1p.gradient (τ_n s), W1p.gradient v⟫_ℝ =
        ⟪f_τ s, W1p.value v⟫_ℝ := by
    filter_upwards [hΦ_spec] with s ⟨hlo, hd2, hha, hhb⟩ v
    exact tau_neumann_pde_at hab hlo hd2 hha hhb v
  exact ⟨τ_n, τ_nt, f_τ, Φ, hτ_cont, hτnt_mem, hf_τ_mem, hτ_ftc, hτ_rep, hτ_grad,
    ⟨hτ_cont, rfl, hτnt_mem, hτ_ftc, hτ_pde⟩, hf_τ_ae, hΦ_spec⟩

end Papers.arxiv_2303_12522
