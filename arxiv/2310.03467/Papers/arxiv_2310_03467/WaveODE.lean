module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Natali, Gabriel E. Bittencourt
   Moraes, "Transverse instability of periodic standing waves for the generalized nonlinear
   Schrodinger equation", arXiv:2310.03467, https://arxiv.org/abs/2310.03467. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03467.Defs
public import Papers.arxiv_2310_03467.Existence
public import Papers.arxiv_2310_03467.PeriodMonotonicity
public import Papers.arxiv_2310_03467.Regularity
public import Papers.arxiv_2310_03467.SobolevEmbedding

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Standing-Wave ODE Uniqueness, Reflection Symmetry, and Real-Wave Bridges (arXiv:2310.03467)

This module proves autonomous ODE uniqueness and reflection symmetry for
$-\varphi'' + \omega \varphi = c_2 |\varphi|^\alpha \varphi$, establishes reflection symmetry and
minimal period $L$ for odd solutions positive on $(0, L/2)$, and provides real-component Sobolev,
energy, and ODE bridges used across the qualitative wave-property proofs.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2310_03467

/-! ### 1. Shared Real-Analysis and Sobolev Evaluation Bridges -/

/-- Constant functions are periodic with any period. -/
theorem periodic_const (c L : ℝ) : Function.Periodic (fun _ : ℝ ↦ c) L :=
  fun _ ↦ rfl

/-- The derivative of an $L$-periodic function is $L$-periodic. -/
theorem periodic_deriv_real {f : ℝ → ℝ} {L : ℝ} (hper : Function.Periodic f L) :
    Function.Periodic (deriv f) L := fun x ↦ by
  have h : deriv (fun t ↦ f (t + L)) x = deriv f (x + L) := by
    simpa using deriv_comp_add_const f L x
  rw [show (fun t ↦ f (t + L)) = f from funext hper] at h
  exact h.symm

/-- Derivative of $s \mapsto |s|^\alpha s$ for $\alpha > 0$. -/
theorem hasDerivAt_abs_rpow_mul_real {α : ℝ} (hα : 0 < α) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ α * s) ((α + 1) * |t| ^ α) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hEq : (fun s : ℝ ↦ |s| ^ α * s) =ᶠ[𝓝 t] fun s : ℝ ↦ -((-s) ^ (α + 1)) := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      have hpos : 0 < -s := neg_pos.2 hs
      rw [abs_of_neg hs, Real.rpow_add hpos, Real.rpow_one]; ring
    have hd : HasDerivAt (fun s : ℝ ↦ -((-s) ^ (α + 1))) ((α + 1) * (-t) ^ α) t := by
      have h1 := ((hasDerivAt_neg t).rpow_const (p := α + 1) (Or.inl (neg_pos.2 ht).ne')).fun_neg
      refine h1.congr_deriv ?_; rw [add_sub_cancel_right]; ring
    rw [abs_of_neg ht]; exact hd.congr_of_eventuallyEq hEq
  · rw [abs_zero, Real.zero_rpow hα.ne', mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hcont : Tendsto (fun h : ℝ ↦ |h| ^ α) (𝓝[≠] (0 : ℝ)) (𝓝 (|0| ^ α)) :=
      ((Real.continuous_rpow_const hα.le).comp continuous_abs).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    rw [abs_zero, Real.zero_rpow hα.ne'] at hcont
    refine hcont.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    simp only [zero_add, abs_zero, Real.zero_rpow hα.ne', mul_zero, sub_zero, smul_eq_mul]
    rw [inv_mul_eq_div, mul_div_cancel_right₀ _ hh]
  · have hEq : (fun s : ℝ ↦ |s| ^ α * s) =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ (α + 1) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [abs_of_pos hs, Real.rpow_add hs, Real.rpow_one]
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ (α + 1)) ((α + 1) * t ^ α) t := by
      simpa [add_sub_cancel_right] using
        (hasDerivAt_id t).rpow_const (p := α + 1) (Or.inl ht.ne')
    rw [abs_of_pos ht]; exact hd.congr_of_eventuallyEq hEq

/-- Every continuous $L$-periodic function ($L > 0$) is globally bounded on `ℝ`. -/
theorem exists_bound_periodic {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f L) :
    ∃ R ≥ 0, ∀ x, |f x| ≤ R := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn
    hf_cont.continuousOn
  refine ⟨max M 0, le_max_right M 0, fun x ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := hf_per.exists_mem_Ico₀ hL x
  rw [hxy, ← Real.norm_eq_abs]
  exact (hM y ⟨hy.1, hy.2.le⟩).trans (le_max_left M 0)

/-- Mean-value Lipschitz bound on `[min a b, max a b]`. -/
theorem mvt_abs_sub_le {f f' : ℝ → ℝ} {a b M : ℝ}
    (hf : ∀ t ∈ Set.Icc (min a b) (max a b), HasDerivAt f (f' t) t)
    (hbd : ∀ t ∈ Set.Icc (min a b) (max a b), |f' t| ≤ M) :
    |f b - f a| ≤ M * |b - a| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f')
    (s := Set.Icc (min a b) (max a b)) (x := a) (y := b) (C := M)
    (fun t ht ↦ (hf t ht).hasDerivWithinAt)
    (fun t ht ↦ by simpa only [Real.norm_eq_abs] using hbd t ht)
    (convex_Icc _ _) ⟨min_le_left a b, le_max_left a b⟩ ⟨min_le_right a b, le_max_right a b⟩
  simpa only [Real.norm_eq_abs] using h

/-- A continuous nowhere-vanishing function on `[a, b]` has strict constant sign. -/
theorem sign_of_nonzero_on_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hne : ∀ x ∈ Set.Icc a b, f x ≠ 0) :
    (∀ x ∈ Set.Icc a b, 0 < f x) ∨ (∀ x ∈ Set.Icc a b, f x < 0) := by
  rcases lt_or_gt_of_ne (hne a ⟨le_rfl, hab⟩) with ha | ha
  · right; intro x hx; by_contra hnx; push Not at hnx
    have hx' : 0 < f x := lt_of_le_of_ne hnx (hne x hx).symm
    obtain ⟨c, hcI, hc⟩ := intermediate_value_Icc hx.1 (hf.mono (Set.Icc_subset_Icc_right hx.2))
      ⟨ha.le, hx'.le⟩
    exact hne c ⟨hcI.1, hcI.2.trans hx.2⟩ hc
  · left; intro x hx; by_contra hnx; push Not at hnx
    have hx' : f x < 0 := lt_of_le_of_ne hnx (hne x hx)
    obtain ⟨c, hcI, hc⟩ := intermediate_value_Icc' hx.1 (hf.mono (Set.Icc_subset_Icc_right hx.2))
      ⟨hx'.le, ha.le⟩
    exact hne c ⟨hcI.1, hcI.2.trans hx.2⟩ hc

/-- A continuous nowhere-vanishing function on `(a, b)` has strict constant sign. -/
theorem sign_of_nonzero_on_Ioo {f : ℝ → ℝ} {a b c₀ : ℝ} (hc₀ : c₀ ∈ Set.Ioo a b)
    (hf : Continuous f) (hne : ∀ x ∈ Set.Ioo a b, f x ≠ 0) :
    (∀ x ∈ Set.Ioo a b, 0 < f x) ∨ (∀ x ∈ Set.Ioo a b, f x < 0) := by
  rcases lt_or_gt_of_ne (hne c₀ hc₀) with h0 | h0
  · right; intro x hx; by_contra hnx; push Not at hnx
    have hx' : 0 < f x := lt_of_le_of_ne hnx (hne x hx).symm
    rcases le_total c₀ x with hle | hle
    · obtain ⟨c, hcI, hc⟩ := intermediate_value_Icc hle hf.continuousOn ⟨h0.le, hx'.le⟩
      exact hne c ⟨lt_of_lt_of_le hc₀.1 hcI.1, lt_of_le_of_lt hcI.2 hx.2⟩ hc
    · obtain ⟨c, hcI, hc⟩ := intermediate_value_Icc' hle hf.continuousOn ⟨h0.le, hx'.le⟩
      exact hne c ⟨lt_of_lt_of_le hx.1 hcI.1, lt_of_le_of_lt hcI.2 hc₀.2⟩ hc
  · left; intro x hx; by_contra hnx; push Not at hnx
    have hx' : f x < 0 := lt_of_le_of_ne hnx (hne x hx)
    rcases le_total c₀ x with hle | hle
    · obtain ⟨c, hcI, hc⟩ := intermediate_value_Icc' hle hf.continuousOn ⟨hx'.le, h0.le⟩
      exact hne c ⟨lt_of_lt_of_le hc₀.1 hcI.1, lt_of_le_of_lt hcI.2 hx.2⟩ hc
    · obtain ⟨c, hcI, hc⟩ := intermediate_value_Icc hle hf.continuousOn ⟨hx'.le, h0.le⟩
      exact hne c ⟨lt_of_lt_of_le hx.1 hcI.1, lt_of_le_of_lt hcI.2 hc₀.2⟩ hc

/-- Strict positivity of $\int_0^L g(x)^2\,dx$ when a continuous function $g$ is nonzero on
$[0, L]$. -/
theorem intervalIntegral_sq_pos_of_ne {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_pos : ∃ x₀ ∈ Set.Icc (0 : ℝ) L, g x₀ ≠ 0) :
    0 < ∫ x in (0 : ℝ)..L, (g x) ^ 2 := by
  obtain ⟨x₀, hx₀, hne⟩ := hg_pos
  exact intervalIntegral.integral_pos hL (hg_cont.pow 2).continuousOn
    (fun x _ ↦ sq_nonneg (g x)) ⟨x₀, hx₀, sq_pos_of_ne_zero hne⟩

/-- Identity $(y^2)^{\alpha/2} = |y|^\alpha$ for real $y, \alpha$. -/
theorem sq_rpow_half_eq_abs_rpow_real (y α : ℝ) : (y ^ 2) ^ (α / 2) = |y| ^ α := by
  rw [← sq_abs y, ← Real.rpow_natCast |y| 2, ← Real.rpow_mul (abs_nonneg _)]
  congr 1; norm_num; ring

/-- Injectivity of `eval1D` on `H1Per L`. -/
theorem h1_eq_zero_of_eval1D_eq_zero {L : ℝ} [hL : Fact (0 < L)] {u : H1Per L}
    (h : ∀ x, eval1D u x = 0) : u = 0 := by
  have hsq : ‖u.val‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, ← PeriodicSobolev.toL2_apply,
      inner_toL2_eq_intervalIntegral]
    simp [h]
  exact PeriodicSobolev.ext (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq))

/-- Squared $L^2_{\mathrm{per}}$ norm of `ofContDiffPeriodicH1 f`. -/
theorem norm_sq_ofContDiffPeriodicH1 {L : ℝ} [hL : Fact (0 < L)] (f : ℝ → ℝ)
    (hf_c1 : ContDiff ℝ 1 f) (hf_per : Function.Periodic f L) :
    ‖(ofContDiffPeriodicH1 f hf_c1 hf_per).val‖ ^ 2 = ∫ x in (0 : ℝ)..L, (f x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← PeriodicSobolev.toL2_apply,
    inner_toL2_eq_intervalIntegral, eval1D_ofContDiffPeriodicH1]
  exact intervalIntegral.integral_congr fun x _ ↦ (sq (f x)).symm

/-- Recovery of `u : H1Per L` as `ofContDiffPeriodicH1 (eval1D u)` when `eval1D u` is $C^1$. -/
theorem eq_ofContDiffPeriodicH1_of_contDiff {L : ℝ} [hL : Fact (0 < L)] {u : H1Per L}
    (hc1 : ContDiff ℝ 1 (eval1D u)) :
    u = ofContDiffPeriodicH1 (eval1D u) hc1 (eval1D_periodic hL.out.ne' u) :=
  sub_eq_zero.1 (h1_eq_zero_of_eval1D_eq_zero fun x ↦ by
    rw [eval1D_sub, eval1D_ofContDiffPeriodicH1, sub_self])

/-- Integral formula for `energyB` on real $C^1$ states `(u, 0)`. -/
theorem energyB_real_eq_integral {L ω : ℝ} [hL : Fact (0 < L)] {u : H1Per L}
    (hc1 : ContDiff ℝ 1 (eval1D u)) :
    energyB L ω (WithLp.toLp 2 (u, (0 : H1Per L))) =
      (1 / 2 : ℝ) * ((∫ x in (0 : ℝ)..L, (deriv (eval1D u) x) ^ 2) +
        ω * (∫ x in (0 : ℝ)..L, (eval1D u x) ^ 2)) := by
  have hu := eq_ofContDiffPeriodicH1_of_contDiff hc1
  rw [energyB_def]
  have hz_grad : periodicGradEnergy 1 L (0 : H1Per L) = 0 := by
    rw [periodicGradEnergy_def]
    refine (tsum_congr fun k ↦ ?_).trans tsum_zero
    rw [PeriodicSobolev.val_zero, torusCosCoeff_zero_periodic hL.out,
      torusSinCoeff_zero_periodic hL.out]
    ring
  have hz_norm : ‖(0 : H1Per L).val‖ ^ 2 = 0 := by simp
  conv_lhs => rw [hu]
  rw [periodicGradEnergy_ofContDiffPeriodicH1, norm_sq_ofContDiffPeriodicH1, hz_grad, hz_norm]
  ring

/-- Integral formula for `lpPowerIntegral` on real states `(u, 0)`. -/
theorem lpPowerIntegral_real_eq_integral {L α : ℝ} [Fact (0 < L)] (u : H1Per L) :
    lpPowerIntegral L α (WithLp.toLp 2 (u, (0 : H1Per L))) =
      ∫ x in (0 : ℝ)..L, |eval1D u x| ^ (α + 2) := by
  rw [lpPowerIntegral_def]
  exact intervalIntegral.integral_congr fun x _ ↦ by
    simp only [eval1D_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
    exact sq_rpow_half_eq_abs_rpow_real (eval1D u x) (α + 2)

/-- Extraction of the classical real $C^2$ ODE for `(u, 0)` from `IsComplexWaveSolWithMult`. -/
theorem real_wave_ode_of_complex_real {L α ω c₂ : ℝ} [Fact (0 < L)] {u : H1Per L}
    (hsol : IsComplexWaveSolWithMult L α ω c₂ (evalC (WithLp.toLp 2 (u, (0 : H1Per L))))) :
    ContDiff ℝ 2 (eval1D u) ∧ Function.Periodic (eval1D u) L ∧
      ∀ x, -(deriv (deriv (eval1D u)) x) + ω * eval1D u x =
        c₂ * |eval1D u x| ^ α * eval1D u x := by
  have hs := (isComplexWaveSolWithMult_iff L α ω c₂ _).1 hsol
  have heq : evalC (WithLp.toLp 2 (u, (0 : H1Per L))) = fun x ↦ (eval1D u x : ℂ) :=
    funext fun x ↦ by rw [evalC_def]; simp [eval1D_zero]
  rw [heq] at hs
  have hc2 : ContDiff ℝ 2 (eval1D u) := by
    convert Complex.reCLM.contDiff.comp hs.1 using 1; funext x; simp
  have hper : Function.Periodic (eval1D u) L := fun x ↦ by
    simpa using congrArg Complex.re (hs.2.1 x)
  have hd1 : deriv (fun t : ℝ ↦ (eval1D u t : ℂ)) =
      fun t ↦ ((deriv (eval1D u) t : ℝ) : ℂ) :=
    funext fun t ↦ by
      have h : HasDerivAt (fun y : ℝ ↦ (eval1D u y : ℂ))
          ((deriv (eval1D u) t : ℝ) : ℂ) t :=
        ((hc2.differentiable (by norm_num) t).hasDerivAt).ofReal_comp
      exact h.deriv
  have hd2 (x : ℝ) : deriv (deriv (fun t : ℝ ↦ (eval1D u t : ℂ))) x =
      ((deriv (deriv (eval1D u)) x : ℝ) : ℂ) := by
    rw [hd1]
    have h : HasDerivAt (fun y : ℝ ↦ ((deriv (eval1D u) y : ℝ) : ℂ))
        ((deriv (deriv (eval1D u)) x : ℝ) : ℂ) x :=
      ((((contDiff_succ_iff_deriv.1 hc2).2.2).differentiable one_ne_zero x).hasDerivAt).ofReal_comp
    exact h.deriv
  refine ⟨hc2, hper, fun x ↦ ?_⟩
  have h := congrArg Complex.re (hs.2.2 x)
  rw [hd2 x, Complex.norm_real, Real.norm_eq_abs] at h
  simpa using h

/-! ### 2. Nonlinear Autonomous ODE Uniqueness and Reflection Symmetry -/

/-- Uniqueness for the autonomous standing-wave ODE
$-\varphi'' + \omega \varphi = c_2 |\varphi|^\alpha \varphi$ among $C^2$ $L$-periodic functions
with matching initial position and velocity. -/
theorem wave_ode_unique_of_eq_init {L α ω c₂ x₀ : ℝ} (hL : 0 < L) (hα : 0 < α)
    {φ ψ : ℝ → ℝ} (hφ_c2 : ContDiff ℝ 2 φ) (hψ_c2 : ContDiff ℝ 2 ψ)
    (hφ_per : Function.Periodic φ L) (hψ_per : Function.Periodic ψ L)
    (hφ_ode : ∀ x, -(deriv (deriv φ) x) + ω * φ x = c₂ * |φ x| ^ α * φ x)
    (hψ_ode : ∀ x, -(deriv (deriv ψ) x) + ω * ψ x = c₂ * |ψ x| ^ α * ψ x)
    (h0 : φ x₀ = ψ x₀) (h0' : deriv φ x₀ = deriv ψ x₀) :
    ∀ x, φ x = ψ x := by
  obtain ⟨R₁, hR₁, hbd₁⟩ := exists_bound_periodic hL hφ_c2.continuous hφ_per
  obtain ⟨R₂, hR₂, hbd₂⟩ := exists_bound_periodic hL hψ_c2.continuous hψ_per
  let R : ℝ := max R₁ R₂
  have hR_nn : 0 ≤ R := le_trans hR₁ (le_max_left R₁ R₂)
  let K : ℝ := (α + 1) * R ^ α
  let F : ℝ → ℝ := fun s ↦ |s| ^ α * s
  have hF_lip (a b : ℝ) (ha : |a| ≤ R) (hb : |b| ≤ R) : |F a - F b| ≤ K * |a - b| := by
    refine mvt_abs_sub_le (f := F) (f' := fun s ↦ (α + 1) * |s| ^ α)
      (fun s _ ↦ hasDerivAt_abs_rpow_mul_real hα s) fun s hs ↦ ?_
    have hlo : -R ≤ s :=
      le_trans (le_min (abs_le.1 hb).1 (abs_le.1 ha).1) hs.1
    have hhi : s ≤ R :=
      le_trans hs.2 (max_le (abs_le.1 hb).2 (abs_le.1 ha).2)
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg s) (abs_le.2 ⟨hlo, hhi⟩) hα.le) (by linarith)
  let w : ℝ → ℝ := fun x ↦ φ x - ψ x
  have hφ_d : Differentiable ℝ φ := hφ_c2.differentiable (by norm_num)
  have hψ_d : Differentiable ℝ ψ := hψ_c2.differentiable (by norm_num)
  have hφ'_d : Differentiable ℝ (deriv φ) :=
    ((contDiff_succ_iff_deriv.1 hφ_c2).2.2).differentiable one_ne_zero
  have hψ'_d : Differentiable ℝ (deriv ψ) :=
    ((contDiff_succ_iff_deriv.1 hψ_c2).2.2).differentiable one_ne_zero
  have hw_deriv : deriv w = fun x ↦ deriv φ x - deriv ψ x :=
    funext fun x ↦ deriv_sub (hφ_d x) (hψ_d x)
  have hw_zero : ∀ x, w x = 0 := secondOrder_ode_unique_zero (hφ_d.sub hψ_d)
    (by rw [hw_deriv]; exact hφ'_d.sub hψ'_d) (M := |ω| + |c₂| * K) (by positivity)
    (fun x ↦ by
      have hd2 : deriv (deriv w) x = ω * w x - c₂ * (F (φ x) - F (ψ x)) := by
        rw [hw_deriv, show deriv (fun t ↦ deriv φ t - deriv ψ t) x =
          deriv (deriv φ) x - deriv (deriv ψ) x from deriv_sub (hφ'_d x) (hψ'_d x)]
        dsimp [w, F]; linarith [hφ_ode x, hψ_ode x]
      rw [hd2]
      have hlip := hF_lip (ψ x) (φ x) ((hbd₂ x).trans (le_max_right _ _))
        ((hbd₁ x).trans (le_max_left _ _))
      rw [abs_sub_comm (F (ψ x)), abs_sub_comm (ψ x)] at hlip
      calc |ω * w x - c₂ * (F (φ x) - F (ψ x))|
          ≤ |ω * w x| + |c₂ * (F (φ x) - F (ψ x))| := abs_sub _ _
        _ = |ω| * |w x| + |c₂| * |F (φ x) - F (ψ x)| := by rw [abs_mul, abs_mul]
        _ ≤ |ω| * |w x| + |c₂| * (K * |w x|) := by gcongr
        _ = (|ω| + |c₂| * K) * |w x| := by ring)
    (by dsimp [w]; linarith) (by rw [hw_deriv]; linarith)
  intro x; linarith [hw_zero x]

/-- A $C^2$ $L$-periodic solution of $-\varphi'' + \omega \varphi = c_2 |\varphi|^\alpha \varphi$
vanishing to first order at some point $x_0$ vanishes identically. -/
theorem wave_ode_eq_zero_of_zero_init {L α ω c₂ x₀ : ℝ} (hL : 0 < L) (hα : 0 < α)
    {φ : ℝ → ℝ} (hφ_c2 : ContDiff ℝ 2 φ) (hφ_per : Function.Periodic φ L)
    (hφ_ode : ∀ x, -(deriv (deriv φ) x) + ω * φ x = c₂ * |φ x| ^ α * φ x)
    (h0 : φ x₀ = 0) (h0' : deriv φ x₀ = 0) :
    ∀ x, φ x = 0 :=
  wave_ode_unique_of_eq_init hL hα hφ_c2 contDiff_const hφ_per (periodic_const 0 L)
    hφ_ode (fun x ↦ by simp [deriv_const]) h0 (by simpa [deriv_const] using h0')

/-- Reflection symmetry of any $C^2$ $L$-periodic solution of
$-\varphi'' + \omega \varphi = c_2 |\varphi|^\alpha \varphi$ about a critical point $x_1$. -/
theorem wave_ode_reflect_of_deriv_zero {L α ω c₂ x₁ : ℝ} (hL : 0 < L) (hα : 0 < α)
    {φ : ℝ → ℝ} (hφ_c2 : ContDiff ℝ 2 φ) (hφ_per : Function.Periodic φ L)
    (hφ_ode : ∀ x, -(deriv (deriv φ) x) + ω * φ x = c₂ * |φ x| ^ α * φ x)
    (h1' : deriv φ x₁ = 0) :
    ∀ x, φ (2 * x₁ - x) = φ x := by
  let ψ : ℝ → ℝ := fun x ↦ φ (2 * x₁ - x)
  have hφ_d : Differentiable ℝ φ := hφ_c2.differentiable (by norm_num)
  have hφ'_d : Differentiable ℝ (deriv φ) :=
    ((contDiff_succ_iff_deriv.1 hφ_c2).2.2).differentiable one_ne_zero
  have hlin : ∀ t, HasDerivAt (fun s ↦ 2 * x₁ - s) (-1) t := fun t ↦ by
    simpa using (hasDerivAt_const t (2 * x₁)).fun_sub (hasDerivAt_id t)
  have hψ_deriv : deriv ψ = fun t ↦ -deriv φ (2 * x₁ - t) := funext fun t ↦ by
    simpa [ψ, Function.comp_def] using ((hφ_d (2 * x₁ - t)).hasDerivAt.comp t (hlin t)).deriv
  have hψ_deriv2 (t : ℝ) : deriv (deriv ψ) t = deriv (deriv φ) (2 * x₁ - t) := by
    rw [hψ_deriv]
    simpa [Function.comp_def] using
      (((hφ'_d (2 * x₁ - t)).hasDerivAt.comp t (hlin t)).fun_neg).deriv
  have hψ_c2 : ContDiff ℝ 2 ψ := hφ_c2.comp (contDiff_const.sub contDiff_id)
  have hψ_per : Function.Periodic ψ L := fun x ↦ by
    dsimp [ψ]; rw [show 2 * x₁ - (x + L) = (2 * x₁ - x) - L by ring, hφ_per.sub_eq]
  exact wave_ode_unique_of_eq_init hL hα hψ_c2 hφ_c2 hψ_per hφ_per
    (fun x ↦ by rw [hψ_deriv2 x]; exact hφ_ode (2 * x₁ - x)) hφ_ode
    (show φ (2 * x₁ - x₁) = φ x₁ by ring_nf)
    (by rw [hψ_deriv]; dsimp only; rw [show 2 * x₁ - x₁ = x₁ by ring, h1', neg_zero])

/-- Any $C^2$ $L$-periodic odd solution of $-\psi'' + \omega \psi = c_2 |\psi|^\alpha \psi$ that
is strictly positive on $(0, L/2)$ has minimal period $L$, is symmetric about $L/4$, has unique
critical point $L/4$ in $(0, L/2)$, and is strictly increasing on $[0, L/4)$. -/
theorem odd_minimizer_reflection_and_minimal_period {L α ω c₂ : ℝ} (hL : 0 < L) (hα : 0 < α)
    {ψ : ℝ → ℝ} (hψ_c2 : ContDiff ℝ 2 ψ) (hψ_per : Function.Periodic ψ L)
    (hψ_odd : ∀ x, ψ (-x) = -ψ x)
    (hψ_ode : ∀ x, -(deriv (deriv ψ) x) + ω * ψ x = c₂ * |ψ x| ^ α * ψ x)
    (hψ_pos : ∀ x ∈ Set.Ioo 0 (L / 2), 0 < ψ x) :
    HasMinimalPeriod ψ L ∧
    (∀ x, ψ (L / 2 - x) = ψ x) ∧
    (∀ x ∈ Set.Ioo 0 (L / 2), deriv ψ x = 0 ↔ x = L / 4) ∧
    0 < deriv ψ 0 ∧
    (∀ x ∈ Set.Ico 0 (L / 4), 0 < deriv ψ x) := by
  have hψ0 : ψ 0 = 0 := by have h := hψ_odd 0; rw [neg_zero] at h; linarith
  have hψhalf : ψ (L / 2) = 0 := by
    have h1 := hψ_per (-L / 2); have h2 := hψ_odd (L / 2)
    rw [show -L / 2 + L = L / 2 by ring] at h1
    linarith [show ψ (-L / 2) = ψ (-(L / 2)) by congr 1; ring]
  have hψ_neg_upper : ∀ x ∈ Set.Ioo (L / 2) L, ψ x < 0 := fun x hx ↦ by
    have hsub : L - x ∈ Set.Ioo 0 (L / 2) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h1 : ψ x = -ψ (L - x) := by
      have hp := hψ_per (x - L); rw [sub_add_cancel] at hp
      rw [hp, show x - L = -(L - x) by ring, hψ_odd]
    linarith [hψ_pos (L - x) hsub]
  have hzero_Ioo : ∀ x ∈ Set.Ioo 0 L, ψ x = 0 → x = L / 2 := fun x hx hzx ↦ by
    rcases lt_trichotomy x (L / 2) with hlt | heq | hgt
    · linarith [hψ_pos x ⟨hx.1, hlt⟩]
    · exact heq
    · linarith [hψ_neg_upper x ⟨hgt, hx.2⟩]
  have hmin_per : HasMinimalPeriod ψ L := by
    rw [hasMinimalPeriod_iff]
    refine ⟨hL, hψ_per, fun T hT0 hTL hTper ↦ ?_⟩
    have hψT : ψ T = 0 := by have := hTper 0; rw [zero_add] at this; linarith [hψ0]
    have hT_half : T = L / 2 := hzero_Ioo T ⟨hT0, hTL⟩ hψT
    have h34_pos : 0 < ψ (3 * L / 4) := by
      rw [show 3 * L / 4 = L / 4 + T by rw [hT_half]; ring, hTper]
      exact hψ_pos (L / 4) ⟨by linarith, by linarith⟩
    have h34_neg : ψ (3 * L / 4) < 0 := hψ_neg_upper (3 * L / 4) ⟨by linarith, by linarith⟩
    linarith
  have hrefl : ∀ x, ψ (L / 2 - x) = ψ x := by
    obtain ⟨xstar, hxstar_mem, hxstar_max⟩ :=
      isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 (by linarith : (0 : ℝ) ≤ L / 2))
        hψ_c2.continuous.continuousOn
    have hxstar_pos : 0 < ψ xstar :=
      lt_of_lt_of_le (hψ_pos (L / 4) ⟨by linarith, by linarith⟩)
        (hxstar_max ⟨by linarith, by linarith⟩)
    have hxstar_Ioo : xstar ∈ Set.Ioo 0 (L / 2) :=
      ⟨lt_of_le_of_ne hxstar_mem.1 (fun h ↦ by linarith [h ▸ hψ0]),
       lt_of_le_of_ne hxstar_mem.2 (fun h ↦ by linarith [h ▸ hψhalf])⟩
    have hloc_max : IsLocalMax ψ xstar :=
      hxstar_max.isLocalMax (Icc_mem_nhds hxstar_Ioo.1 hxstar_Ioo.2)
    have hr := wave_ode_reflect_of_deriv_zero hL hα hψ_c2 hψ_per hψ_ode hloc_max.deriv_eq_zero
    have h2x_zero : ψ (2 * xstar) = 0 := by
      have := hr 0; rwa [sub_zero, hψ0] at this
    have h2x : 2 * xstar = L / 2 :=
      hzero_Ioo (2 * xstar) ⟨by linarith [hxstar_Ioo.1], by linarith [hxstar_Ioo.2]⟩ h2x_zero
    intro x; rw [← h2x]; exact hr x
  have hcrit : ∀ x ∈ Set.Ioo 0 (L / 2), deriv ψ x = 0 ↔ x = L / 4 := by
    intro x hx; constructor
    · intro hdx
      have hr := wave_ode_reflect_of_deriv_zero hL hα hψ_c2 hψ_per hψ_ode hdx
      have h2x_zero : ψ (2 * x) = 0 := by have := hr 0; rwa [sub_zero, hψ0] at this
      have h2x : 2 * x = L / 2 :=
        hzero_Ioo (2 * x) ⟨by linarith [hx.1], by linarith [hx.2]⟩ h2x_zero
      linarith
    · intro hx_eq; subst hx_eq
      have hlin : HasDerivAt (fun t ↦ L / 2 - t) (-1) (L / 4) := by
        simpa using (hasDerivAt_const (L / 4) (L / 2)).fun_sub (hasDerivAt_id (L / 4))
      have hd_refl : HasDerivAt (fun t ↦ ψ (L / 2 - t)) (-deriv ψ (L / 4)) (L / 4) := by
        have h := (hψ_c2.differentiable (by norm_num) (L / 2 - L / 4)).hasDerivAt.comp (L / 4) hlin
        simpa [Function.comp_def, show L / 2 - L / 4 = L / 4 by ring] using h
      rw [show (fun t ↦ ψ (L / 2 - t)) = ψ from funext hrefl] at hd_refl
      linarith [hd_refl.deriv]
  have hd0_pos : 0 < deriv ψ 0 := by
    have hd0_nn : 0 ≤ deriv ψ 0 := by
      have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (ψ (0 + t) - ψ 0)) (𝓝[>] (0 : ℝ))
          (𝓝 (deriv ψ 0)) := by
        have h := (hasDerivAt_iff_tendsto_slope_zero.1
          ((hψ_c2.differentiable (by norm_num) 0).hasDerivAt)).mono_left
          (nhdsWithin_mono 0 (Set.subset_compl_singleton_iff.2 (by simp : (0 : ℝ) ∉ Set.Ioi 0)))
        simpa [smul_eq_mul] using h
      refine ge_of_tendsto hslope ?_
      filter_upwards [Ioo_mem_nhdsGT (half_pos hL)] with t ht
      rw [zero_add, hψ0, sub_zero]
      exact mul_nonneg (inv_nonneg.2 ht.1.le) (hψ_pos t ht).le
    refine lt_of_le_of_ne hd0_nn fun heq ↦ ?_
    have hzero := wave_ode_eq_zero_of_zero_init hL hα hψ_c2 hψ_per hψ_ode hψ0 heq.symm
    linarith [hψ_pos (L / 4) ⟨by linarith, by linarith⟩, hzero (L / 4)]
  have hinc : ∀ x ∈ Set.Ico 0 (L / 4), 0 < deriv ψ x := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · exact hd0_pos
    · by_contra hle; push Not at hle
      have hne_x : deriv ψ x ≠ 0 := fun hz ↦ by
        have := (hcrit x ⟨hx_pos, by linarith [hx.2]⟩).1 hz; linarith [hx.2]
      have hx_neg : deriv ψ x < 0 := lt_of_le_of_ne hle hne_x
      obtain ⟨c, hcI, hcz⟩ := intermediate_value_Icc' hx_pos.le
        (hψ_c2.continuous_deriv (by norm_num)).continuousOn ⟨hx_neg.le, hd0_pos.le⟩
      have hc_ne0 : c ≠ 0 := fun h ↦ by linarith [h ▸ hcz]
      have hc_pos : 0 < c := lt_of_le_of_ne hcI.1 hc_ne0.symm
      have hc_lt : c < L / 4 := lt_of_le_of_lt hcI.2 hx.2
      have := (hcrit c ⟨hc_pos, by linarith⟩).1 hcz
      linarith
  exact ⟨hmin_per, hrefl, hcrit, hd0_pos, hinc⟩

end Papers.arxiv_2310_03467

end
