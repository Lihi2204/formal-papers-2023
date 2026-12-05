module

/- Source paper attribution (adapted work): Tristram de Piro, "Non Oscillatory Functions and A
Fourier Inversion Theorem for Some Functions of Very Moderate Decrease", arXiv:2301.07106
(https://arxiv.org/abs/2301.07106), Copyright © 2023 Tristram de Piro, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5);
this Lean 4 formalization is an AI-generated adaptation without endorsement by the author. -/

public import Papers.arxiv_2301_07106.Defs

import PaperLib.Analysis.Fourier.OscillatoryMonotone

/-!
# Oscillatory Integral Bounds for Monotone Weights

This module establishes pure-phase and monotone-weight oscillatory integral bounds for Fourier
phase kernels `e^{-iyk}`, used to prove improper Fourier convergence and decay in
`Papers.arxiv_2301_07106.RiemannLebesgue`.

## Main declarations

* `norm_integral_exp_neg_mul_I_le`: exact `(2 / |k|)` bound for `∫_a^b e^{-iyk} dy` (`k ≠ 0`).
* `norm_integral_mul_exp_neg_mul_I_le_of_nonneg_antitoneOn`,
  `norm_integral_mul_exp_neg_mul_I_le_of_nonneg_monotoneOn`,
  `norm_integral_mul_exp_neg_mul_I_le_of_isPiecewiseMonotoneOn`,
  `norm_integral_mul_exp_neg_mul_I_le_of_tendsto_atTop`,
  `norm_integral_mul_exp_neg_mul_I_le_of_tendsto_atBot`: second-mean-value-style oscillatory
  bounds for monotone weights against `e^{-iyk}`.

## Source correspondence

* Supporting oscillatory estimates for `\label{riemannlebesgue5}` and
  `\label{riemannlebesgue5new}` in `main.tex`
  (`arXiv:2301.07106`).
-/

public section
noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace Papers.arxiv_2301_07106

/-- Exact pure-phase oscillatory bound `‖∫_a^b e^{-i y k} dy‖ ≤ 2 / |k|` for `k ≠ 0`. -/
theorem norm_integral_exp_neg_mul_I_le (a b : ℝ) {k : ℝ} (hk : k ≠ 0) :
    ‖∫ y in a..b, Complex.exp (-(y * k : ℂ) * Complex.I)‖ ≤ 2 / |k| := by
  let F : ℝ → ℂ := fun y ↦ (Complex.I / (k : ℂ)) * Complex.exp (-(y * k : ℂ) * Complex.I)
  have hderiv : ∀ y ∈ Set.uIcc a b,
      HasDerivAt F (Complex.exp (-(y * k : ℂ) * Complex.I)) y := by
    intro y _
    have h1 : HasDerivAt (fun x : ℝ ↦ -((x : ℂ) * (k : ℂ)) * Complex.I)
        (-(1 : ℂ) * (k : ℂ) * Complex.I) y := by
      have hid := Complex.ofRealCLM.hasDerivAt (x := y)
      simpa [Complex.ofRealCLM_apply] using ((hid.mul_const (k : ℂ)).neg).mul_const Complex.I
    have h2 : HasDerivAt F
        ((Complex.I / (k : ℂ)) * (Complex.exp (-(y * k : ℂ) * Complex.I) *
          (-(1 : ℂ) * (k : ℂ) * Complex.I))) y :=
      h1.cexp.const_mul (Complex.I / (k : ℂ))
    convert h2 using 1
    have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
    calc
      Complex.exp (-(y * k : ℂ) * Complex.I) =
          Complex.exp (-(y * k : ℂ) * Complex.I) * (-(Complex.I * Complex.I)) := by
        simp
      _ = (Complex.I / (k : ℂ)) * (Complex.exp (-(y * k : ℂ) * Complex.I) *
          (-(1 : ℂ) * (k : ℂ) * Complex.I)) := by
        field_simp [hkc]
  have hcont : Continuous (fun y : ℝ ↦ Complex.exp (-(y * k : ℂ) * Complex.I)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)]
  have hsub : F b - F a = (Complex.I / (k : ℂ)) *
      (Complex.exp (-(b * k : ℂ) * Complex.I) - Complex.exp (-(a * k : ℂ) * Complex.I)) := by
    dsimp [F]
    ring
  rw [hsub, norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
  have hnorm_exp : ∀ x : ℝ, ‖Complex.exp (-(x * k : ℂ) * Complex.I)‖ = 1 := fun x ↦ by
    rw [show -(x * k : ℂ) * Complex.I = (((-(x * k) : ℝ) : ℂ) * Complex.I) by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hdiff : ‖Complex.exp (-(b * k : ℂ) * Complex.I) -
      Complex.exp (-(a * k : ℂ) * Complex.I)‖ ≤ 2 := by
    calc
      ‖_‖ ≤ ‖Complex.exp (-(b * k : ℂ) * Complex.I)‖ +
          ‖Complex.exp (-(a * k : ℂ) * Complex.I)‖ := norm_sub_le _ _
      _ = 2 := by rw [hnorm_exp b, hnorm_exp a]; norm_num
  calc
    1 / |k| * ‖Complex.exp (-(b * k : ℂ) * Complex.I) -
        Complex.exp (-(a * k : ℂ) * Complex.I)‖ ≤ (1 / |k|) * 2 := by
      gcongr
    _ = 2 / |k| := by ring

/-- Monotone-weight oscillatory bound for nonnegative antitone weights on `[a, b]`. -/
theorem norm_integral_mul_exp_neg_mul_I_le_of_nonneg_antitoneOn {g : ℝ → ℝ} {a b k : ℝ}
    (hab : a ≤ b) (hk : k ≠ 0) (hg_nn : ∀ x ∈ Set.Icc a b, 0 ≤ g x)
    (hg_anti : AntitoneOn g (Set.Icc a b)) :
    ‖∫ x in a..b, (g x : ℂ) * Complex.exp (-(x * k : ℂ) * Complex.I)‖ ≤ (2 / |k|) * g a := by
  have hB : 0 ≤ 2 / |k| := by positivity
  have hM : 0 ≤ g a := hg_nn a ⟨le_rfl, hab⟩
  have hexp : ∀ t : ℝ, Complex.exp (Complex.I * ((-(t * k) : ℝ) : ℂ)) =
      Complex.exp (-(t * k : ℂ) * Complex.I) := fun t ↦ by
    congr 1; push_cast; ring
  have hleft : ∀ x ∈ Set.Icc a b,
      ‖∫ t in a..x, Complex.exp (Complex.I * ((-(t * k) : ℝ) : ℂ))‖ ≤ 2 / |k| := by
    intro x _
    simp_rw [hexp]
    exact norm_integral_exp_neg_mul_I_le a x hk
  have hright : ∀ x ∈ Set.Icc a b,
      ‖∫ t in x..b, Complex.exp (Complex.I * ((-(t * k) : ℝ) : ℂ))‖ ≤ 2 / |k| := by
    intro x _
    simp_rw [hexp]
    exact norm_integral_exp_neg_mul_I_le x b hk
  have hF_cont : ContinuousOn (fun t : ℝ ↦ -(t * k)) (Set.Icc a b) := by fun_prop
  have hbd := MeasureTheory.norm_integral_mul_exp_I_le_of_bound_monotoneOn
    (F := fun t : ℝ ↦ -(t * k)) (G := g) hab hB hM hF_cont hleft hright hg_nn
    (fun x hx ↦ hg_anti ⟨le_rfl, hab⟩ hx hx.1) (Or.inr hg_anti)
  simpa only [hexp] using hbd

/-- Monotone-weight oscillatory bound for nonnegative monotone weights on `[a, b]`. -/
theorem norm_integral_mul_exp_neg_mul_I_le_of_nonneg_monotoneOn {g : ℝ → ℝ} {a b k : ℝ}
    (hab : a ≤ b) (hk : k ≠ 0) (hg_nn : ∀ x ∈ Set.Icc a b, 0 ≤ g x)
    (hg_mono : MonotoneOn g (Set.Icc a b)) :
    ‖∫ x in a..b, (g x : ℂ) * Complex.exp (-(x * k : ℂ) * Complex.I)‖ ≤ (2 / |k|) * g b := by
  have hB : 0 ≤ 2 / |k| := by positivity
  have hM : 0 ≤ g b := hg_nn b ⟨hab, le_rfl⟩
  have hexp : ∀ t : ℝ, Complex.exp (Complex.I * ((-(t * k) : ℝ) : ℂ)) =
      Complex.exp (-(t * k : ℂ) * Complex.I) := fun t ↦ by
    congr 1; push_cast; ring
  have hleft : ∀ x ∈ Set.Icc a b,
      ‖∫ t in a..x, Complex.exp (Complex.I * ((-(t * k) : ℝ) : ℂ))‖ ≤ 2 / |k| := by
    intro x _
    simp_rw [hexp]
    exact norm_integral_exp_neg_mul_I_le a x hk
  have hright : ∀ x ∈ Set.Icc a b,
      ‖∫ t in x..b, Complex.exp (Complex.I * ((-(t * k) : ℝ) : ℂ))‖ ≤ 2 / |k| := by
    intro x _
    simp_rw [hexp]
    exact norm_integral_exp_neg_mul_I_le x b hk
  have hF_cont : ContinuousOn (fun t : ℝ ↦ -(t * k)) (Set.Icc a b) := by fun_prop
  have hbd := MeasureTheory.norm_integral_mul_exp_I_le_of_bound_monotoneOn
    (F := fun t : ℝ ↦ -(t * k)) (G := g) hab hB hM hF_cont hleft hright hg_nn
    (fun x hx ↦ hg_mono hx ⟨hab, le_rfl⟩ hx.2) (Or.inl hg_mono)
  simpa only [hexp] using hbd

private lemma intervalIntegrable_ofReal_mul_exp_neg_mul_I {g : ℝ → ℝ} {a b k : ℝ}
    (hab : a ≤ b) (hg_cont : ContinuousOn g (Set.Icc a b)) :
    IntervalIntegrable (fun x : ℝ ↦ (g x : ℂ) * Complex.exp (-(x * k : ℂ) * Complex.I))
      volume a b := by
  have hcont : ContinuousOn (fun x : ℝ ↦ (g x : ℂ) * Complex.exp (-(x * k : ℂ) * Complex.I))
      (Set.Icc a b) :=
    (Complex.continuous_ofReal.comp_continuousOn hg_cont).mul (by fun_prop)
  exact hcont.intervalIntegrable_of_Icc hab

/-- General monotone-weight oscillatory bound on `[a, b]` for continuous piecewise-monotone
functions (without sign assumptions). -/
theorem norm_integral_mul_exp_neg_mul_I_le_of_isPiecewiseMonotoneOn {g : ℝ → ℝ} {a b k : ℝ}
    (hab : a ≤ b) (hk : k ≠ 0) (hg_cont : ContinuousOn g (Set.Icc a b))
    (hg_pm : IsPiecewiseMonotoneOn g (Set.Icc a b)) :
    ‖∫ x in a..b, (g x : ℂ) * Complex.exp (-(x * k : ℂ) * Complex.I)‖ ≤
      (2 / |k|) * (max |g a| |g b| + |g b - g a|) := by
  have hint_exp : IntervalIntegrable (fun x : ℝ ↦ Complex.exp (-(x * k : ℂ) * Complex.I))
      volume a b :=
    (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-(x * k : ℂ) * Complex.I)).intervalIntegrable
      a b
  rcases hg_pm with hmono | hanti
  · let h : ℝ → ℝ := fun x ↦ g x - g a
    have hh_cont : ContinuousOn h (Set.Icc a b) := hg_cont.sub continuousOn_const
    have hh_nn : ∀ x ∈ Set.Icc a b, 0 ≤ h x := fun x hx ↦
      sub_nonneg.mpr (hmono ⟨le_rfl, hab⟩ hx hx.1)
    have hh_mono : MonotoneOn h (Set.Icc a b) := fun x hx y hy hxy ↦
      sub_le_sub_right (hmono hx hy hxy) (g a)
    have hsplit : ∫ x in a..b, (g x : ℂ) * Complex.exp (-(x * k : ℂ) * Complex.I) =
        (∫ x in a..b, (h x : ℂ) * Complex.exp (-(x * k : ℂ) * Complex.I)) +
        (g a : ℂ) * ∫ x in a..b, Complex.exp (-(x * k : ℂ) * Complex.I) := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (intervalIntegrable_ofReal_mul_exp_neg_mul_I hab hh_cont)
          (hint_exp.const_mul (g a : ℂ))]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp [h, sub_mul]
    have h1 := norm_integral_mul_exp_neg_mul_I_le_of_nonneg_monotoneOn hab hk hh_nn hh_mono
    have h2 : ‖(g a : ℂ) * ∫ x in a..b, Complex.exp (-(x * k : ℂ) * Complex.I)‖ ≤
        (2 / |k|) * |g a| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_integral_exp_neg_mul_I_le a b hk) (abs_nonneg _)
    have hga_le : h b ≤ |g b - g a| := le_abs_self (g b - g a)
    have hmax : |g a| ≤ max |g a| |g b| := le_max_left _ _
    calc
      ‖∫ x in a..b, (g x : ℂ) * Complex.exp (-(x * k : ℂ) * Complex.I)‖
          ≤ ‖∫ x in a..b, (h x : ℂ) * Complex.exp (-(x * k : ℂ) * Complex.I)‖ +
            ‖(g a : ℂ) * ∫ x in a..b, Complex.exp (-(x * k : ℂ) * Complex.I)‖ := by
        rw [hsplit]
        exact norm_add_le _ _
      _ ≤ (2 / |k|) * h b + (2 / |k|) * |g a| := add_le_add h1 h2
      _ ≤ (2 / |k|) * |g b - g a| + (2 / |k|) * max |g a| |g b| := by
        gcongr
      _ = (2 / |k|) * (max |g a| |g b| + |g b - g a|) := by ring
  · let h : ℝ → ℝ := fun x ↦ g x - g b
    have hh_cont : ContinuousOn h (Set.Icc a b) := hg_cont.sub continuousOn_const
    have hh_nn : ∀ x ∈ Set.Icc a b, 0 ≤ h x := fun x hx ↦
      sub_nonneg.mpr (hanti hx ⟨hab, le_rfl⟩ hx.2)
    have hh_anti : AntitoneOn h (Set.Icc a b) := fun x hx y hy hxy ↦
      sub_le_sub_right (hanti hx hy hxy) (g b)
    have hsplit : ∫ x in a..b, (g x : ℂ) * Complex.exp (-(x * k : ℂ) * Complex.I) =
        (∫ x in a..b, (h x : ℂ) * Complex.exp (-(x * k : ℂ) * Complex.I)) +
        (g b : ℂ) * ∫ x in a..b, Complex.exp (-(x * k : ℂ) * Complex.I) := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (intervalIntegrable_ofReal_mul_exp_neg_mul_I hab hh_cont)
          (hint_exp.const_mul (g b : ℂ))]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp [h, sub_mul]
    have h1 := norm_integral_mul_exp_neg_mul_I_le_of_nonneg_antitoneOn hab hk hh_nn hh_anti
    have h2 : ‖(g b : ℂ) * ∫ x in a..b, Complex.exp (-(x * k : ℂ) * Complex.I)‖ ≤
        (2 / |k|) * |g b| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_integral_exp_neg_mul_I_le a b hk) (abs_nonneg _)
    have hga_le : h a ≤ |g b - g a| := by
      rw [abs_sub_comm]
      exact le_abs_self (g a - g b)
    have hmax : |g b| ≤ max |g a| |g b| := le_max_right _ _
    calc
      ‖∫ x in a..b, (g x : ℂ) * Complex.exp (-(x * k : ℂ) * Complex.I)‖
          ≤ ‖∫ x in a..b, (h x : ℂ) * Complex.exp (-(x * k : ℂ) * Complex.I)‖ +
            ‖(g b : ℂ) * ∫ x in a..b, Complex.exp (-(x * k : ℂ) * Complex.I)‖ := by
        rw [hsplit]
        exact norm_add_le _ _
      _ ≤ (2 / |k|) * h a + (2 / |k|) * |g b| := add_le_add h1 h2
      _ ≤ (2 / |k|) * |g b - g a| + (2 / |k|) * max |g a| |g b| := by
        gcongr
      _ = (2 / |k|) * (max |g a| |g b| + |g b - g a|) := by ring

/-- Tail oscillatory bound on `[a, b] ⊆ [E, ∞)` for a function piecewise monotone on `[E, ∞)`
that tends to `0` at `+∞`. -/
theorem norm_integral_mul_exp_neg_mul_I_le_of_tendsto_atTop {g : ℝ → ℝ} {E a b k : ℝ}
    (hEa : E ≤ a) (hab : a ≤ b) (hk : k ≠ 0)
    (hg_pm : IsPiecewiseMonotoneOn g (Set.Ici E)) (hg_lim : Tendsto g atTop (𝓝 0)) :
    ‖∫ x in a..b, (g x : ℂ) * Complex.exp (-(x * k : ℂ) * Complex.I)‖ ≤ (2 / |k|) * |g a| := by
  have hsub : Set.Icc a b ⊆ Set.Ici E := fun _ hx ↦ hEa.trans hx.1
  rcases hg_pm with hmono | hanti
  · have hnonpos : ∀ x ∈ Set.Ici E, g x ≤ 0 := fun x hx ↦
      ge_of_tendsto hg_lim (eventually_atTop.mpr ⟨x, fun y hy ↦ hmono hx (hx.trans hy) hy⟩)
    have hnn : ∀ x ∈ Set.Icc a b, 0 ≤ -g x := fun x hx ↦ neg_nonneg.mpr (hnonpos x (hsub hx))
    have hanti_neg : AntitoneOn (-g) (Set.Icc a b) := (hmono.mono hsub).neg
    have hneg_eq : ‖∫ x in a..b, (g x : ℂ) * Complex.exp (-(x * k : ℂ) * Complex.I)‖ =
        ‖∫ x in a..b, ((-g x : ℝ) : ℂ) * Complex.exp (-(x * k : ℂ) * Complex.I)‖ := by
      have heq : (∫ x in a..b, ((-g x : ℝ) : ℂ) * Complex.exp (-(x * k : ℂ) * Complex.I)) =
          -∫ x in a..b, (g x : ℂ) * Complex.exp (-(x * k : ℂ) * Complex.I) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        simp [neg_mul]
      rw [heq, norm_neg]
    rw [hneg_eq]
    have hbd := norm_integral_mul_exp_neg_mul_I_le_of_nonneg_antitoneOn hab hk hnn hanti_neg
    rwa [show -g a = |g a| from (abs_of_nonpos (hnonpos a hEa)).symm] at hbd
  · have hnonneg : ∀ x ∈ Set.Ici E, 0 ≤ g x := fun x hx ↦
      le_of_tendsto hg_lim (eventually_atTop.mpr ⟨x, fun y hy ↦ hanti hx (hx.trans hy) hy⟩)
    have hbd := norm_integral_mul_exp_neg_mul_I_le_of_nonneg_antitoneOn hab hk
      (fun x hx ↦ hnonneg x (hsub hx)) (hanti.mono hsub)
    rwa [show g a = |g a| from (abs_of_nonneg (hnonneg a hEa)).symm] at hbd

/-- Tail oscillatory bound on `[a, b] ⊆ (-∞, -E]` for a function piecewise monotone on `(-∞, -E]`
that tends to `0` at `-∞`. -/
theorem norm_integral_mul_exp_neg_mul_I_le_of_tendsto_atBot {g : ℝ → ℝ} {E a b k : ℝ}
    (hab : a ≤ b) (hbE : b ≤ -E) (hk : k ≠ 0)
    (hg_pm : IsPiecewiseMonotoneOn g (Set.Iic (-E))) (hg_lim : Tendsto g atBot (𝓝 0)) :
    ‖∫ x in a..b, (g x : ℂ) * Complex.exp (-(x * k : ℂ) * Complex.I)‖ ≤ (2 / |k|) * |g b| := by
  have hsub : Set.Icc a b ⊆ Set.Iic (-E) := fun _ hx ↦ hx.2.trans hbE
  rcases hg_pm with hmono | hanti
  · have hnonneg : ∀ x ∈ Set.Iic (-E), 0 ≤ g x := fun x hx ↦
      le_of_tendsto hg_lim (eventually_atBot.mpr ⟨x, fun y hy ↦ hmono (hy.trans hx) hx hy⟩)
    have hbd := norm_integral_mul_exp_neg_mul_I_le_of_nonneg_monotoneOn hab hk
      (fun x hx ↦ hnonneg x (hsub hx)) (hmono.mono hsub)
    rwa [show g b = |g b| from (abs_of_nonneg (hnonneg b hbE)).symm] at hbd
  · have hnonpos : ∀ x ∈ Set.Iic (-E), g x ≤ 0 := fun x hx ↦
      ge_of_tendsto hg_lim (eventually_atBot.mpr ⟨x, fun y hy ↦ hanti (hy.trans hx) hx hy⟩)
    have hnn : ∀ x ∈ Set.Icc a b, 0 ≤ -g x := fun x hx ↦ neg_nonneg.mpr (hnonpos x (hsub hx))
    have hmono_neg : MonotoneOn (-g) (Set.Icc a b) := (hanti.mono hsub).neg
    have hneg_eq : ‖∫ x in a..b, (g x : ℂ) * Complex.exp (-(x * k : ℂ) * Complex.I)‖ =
        ‖∫ x in a..b, ((-g x : ℝ) : ℂ) * Complex.exp (-(x * k : ℂ) * Complex.I)‖ := by
      have heq : (∫ x in a..b, ((-g x : ℝ) : ℂ) * Complex.exp (-(x * k : ℂ) * Complex.I)) =
          -∫ x in a..b, (g x : ℂ) * Complex.exp (-(x * k : ℂ) * Complex.I) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        simp [neg_mul]
      rw [heq, norm_neg]
    rw [hneg_eq]
    have hbd := norm_integral_mul_exp_neg_mul_I_le_of_nonneg_monotoneOn hab hk hnn hmono_neg
    rwa [show -g b = |g b| from (abs_of_nonpos (hnonpos b hbE)).symm] at hbd

end Papers.arxiv_2301_07106
