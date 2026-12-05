module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Constantinou, C. Xenophontos, "Analytic
   regularity for a singularly perturbed fourth order reaction-diffusion boundary value
   problem", arXiv:2311.06849, https://arxiv.org/abs/2311.06849. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06849.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Appendix Green's Function Integral Representation

This module formalizes the Green's function integral operators $I_1, I_2, I_3, I_4$ and solution
operator $w(z)$ from the Appendix (Section 4) of Constantinou and Xenophontos for the inhomogeneous
fourth-order boundary-layer ODE $w^{(4)} - \kappa^2 w^{(2)} = F$, $w'(0) = g_1$,
$\lim_{x \to \infty} w(x) = 0$.

## Main declarations

- `boundaryLayerGreenI₁`, `boundaryLayerGreenI₂`, `boundaryLayerGreenI₃`,
  `boundaryLayerGreenI₄`, `boundaryLayerGreenSol`: Green's function integral operators and
  explicit integral solution on $\mathbb{C}$.
- `boundaryLayerGreenSol_differentiable`, `boundaryLayerGreenSol_ode`,
  `boundaryLayerGreenSol_deriv_zero`, `boundaryLayerGreenSol_tendsto`,
  `boundaryLayerGreenSol_bound`: entireness on $\mathbb{C}$, ODE satisfaction, boundary
  conditions at $0$ and $\infty$, and exponential-polynomial estimate with constant depending
  only on $\kappa$.

## Source correspondence

- Section 4 (Appendix): integral representation and quantitative estimates for Proposition
  `\label{prop:lem_aux2}`.
-/

namespace Papers.arxiv_2311_06849

open scoped BigOperators
open Filter MeasureTheory Set Topology

public section

/-! ### Appendix Green's Function Integral Operators -/

/-- First improper integral $I_1(z) = \int_0^\infty F(z + t/\kappa)\,dt$. -/
noncomputable def boundaryLayerGreenI₁ (κ : ℂ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), F (z + (t : ℂ) / κ)

/-- Second improper integral $I_2(z) = \int_0^\infty t\,F(z + t/\kappa)\,dt$. -/
noncomputable def boundaryLayerGreenI₂ (κ : ℂ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), (t : ℂ) * F (z + (t : ℂ) / κ)

/-- Third improper integral $I_3(z) = \int_0^\infty e^{-t} F(z + t/\kappa)\,dt$. -/
noncomputable def boundaryLayerGreenI₃ (κ : ℂ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), Complex.exp (-(t : ℂ)) * F (z + (t : ℂ) / κ)

/-- Fourth interval integral $I_4(z) = \int_0^1 e^{s\kappa z} F(s z)\,ds$. -/
noncomputable def boundaryLayerGreenI₄ (κ : ℂ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..1, Complex.exp ((s : ℂ) * κ * z) * F ((s : ℂ) * z)

/-- Appendix Green's function solution on $\mathbb{C}$ for
$w^{(4)} - \kappa^2 w^{(2)} = F$, $w'(0) = g_1$, $\lim_{x \to \infty} w(x) = 0$. -/
noncomputable def boundaryLayerGreenSol (κ : ℂ) (F : ℂ → ℂ) (g₁ z : ℂ) : ℂ :=
  ((boundaryLayerGreenI₁ κ F 0 / κ ^ 4 - boundaryLayerGreenI₃ κ F 0 / (2 * κ ^ 4) - g₁ / κ) *
    Complex.exp (-κ * z)) -
    (κ * z * Complex.exp (-κ * z) / (2 * κ ^ 4)) * boundaryLayerGreenI₄ κ F z -
    boundaryLayerGreenI₂ κ F z / κ ^ 4 -
    boundaryLayerGreenI₃ κ F z / (2 * κ ^ 4)

/-- Definition lemma for `boundaryLayerGreenI₁`. -/
theorem boundaryLayerGreenI₁_def (κ : ℂ) (F : ℂ → ℂ) (z : ℂ) :
    boundaryLayerGreenI₁ κ F z = ∫ t in Ioi (0 : ℝ), F (z + (t : ℂ) / κ) := by
  unfold boundaryLayerGreenI₁; rfl

/-- Definition lemma for `boundaryLayerGreenI₂`. -/
theorem boundaryLayerGreenI₂_def (κ : ℂ) (F : ℂ → ℂ) (z : ℂ) :
    boundaryLayerGreenI₂ κ F z = ∫ t in Ioi (0 : ℝ), (t : ℂ) * F (z + (t : ℂ) / κ) := by
  unfold boundaryLayerGreenI₂; rfl

/-- Definition lemma for `boundaryLayerGreenI₃`. -/
theorem boundaryLayerGreenI₃_def (κ : ℂ) (F : ℂ → ℂ) (z : ℂ) :
    boundaryLayerGreenI₃ κ F z =
      ∫ t in Ioi (0 : ℝ), Complex.exp (-(t : ℂ)) * F (z + (t : ℂ) / κ) := by
  unfold boundaryLayerGreenI₃; rfl

/-- Definition lemma for `boundaryLayerGreenI₄`. -/
theorem boundaryLayerGreenI₄_def (κ : ℂ) (F : ℂ → ℂ) (z : ℂ) :
    boundaryLayerGreenI₄ κ F z =
      ∫ s in (0 : ℝ)..1, Complex.exp ((s : ℂ) * κ * z) * F ((s : ℂ) * z) := by
  unfold boundaryLayerGreenI₄; rfl

/-- Definition lemma for `boundaryLayerGreenSol`. -/
theorem boundaryLayerGreenSol_def (κ : ℂ) (F : ℂ → ℂ) (g₁ z : ℂ) :
    boundaryLayerGreenSol κ F g₁ z =
      ((boundaryLayerGreenI₁ κ F 0 / κ ^ 4 - boundaryLayerGreenI₃ κ F 0 / (2 * κ ^ 4) - g₁ / κ) *
        Complex.exp (-κ * z)) -
        (κ * z * Complex.exp (-κ * z) / (2 * κ ^ 4)) * boundaryLayerGreenI₄ κ F z -
        boundaryLayerGreenI₂ κ F z / κ ^ 4 -
        boundaryLayerGreenI₃ κ F z / (2 * κ ^ 4) := by
  unfold boundaryLayerGreenSol; rfl

/-! ### Complex Calculus and Gamma Moment Helpers -/

private theorem differentiable_deriv_complex {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    Differentiable ℂ (deriv F) :=
  (hF.contDiff.of_le le_top).differentiable_deriv_two

private theorem iteratedDeriv_sub_fun {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (n : ℕ) (z : ℂ) :
    iteratedDeriv n (fun w ↦ f w - g w) z = iteratedDeriv n f z - iteratedDeriv n g z :=
  iteratedDeriv_sub hf.contDiff.contDiffAt hg.contDiff.contDiffAt

private theorem hasDerivAt_exp_neg_mul (κ z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ Complex.exp (-κ * w)) (-κ * Complex.exp (-κ * z)) z := by
  have hd : HasDerivAt (fun w : ℂ ↦ -κ * w) (-κ) z := by
    simpa using (hasDerivAt_id z).const_mul (-κ)
  simpa [Function.comp_def, mul_comm] using (Complex.hasDerivAt_exp (-κ * z)).comp z hd

private theorem iteratedDeriv_exp_neg_mul (n : ℕ) (κ z : ℂ) :
    iteratedDeriv n (fun w : ℂ ↦ Complex.exp (-κ * w)) z = (-κ) ^ n * Complex.exp (-κ * z) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv n (fun w : ℂ ↦ Complex.exp (-κ * w)) =
      fun w : ℂ ↦ (-κ) ^ n * Complex.exp (-κ * w) from funext (ih ·),
      ((hasDerivAt_exp_neg_mul κ z).const_mul ((-κ) ^ n)).deriv]
    ring

private theorem norm_exp_neg_ofReal_le (t : ℝ) (ht : 0 ≤ t) :
    ‖Complex.exp (-(t : ℂ))‖ ≤ t ^ 0 := by
  rw [Complex.norm_exp]; simp only [Complex.neg_re, Complex.ofReal_re, pow_zero]
  exact Real.exp_le_one_iff.mpr (by linarith)

private theorem tendsto_const_mul_exp_neg_mul_atTop {r : ℝ} (hr : 0 < r) (c : ℝ) :
    Tendsto (fun x : ℝ ↦ c * Real.exp (-r * x)) atTop (nhds 0) := by
  simpa using (Real.tendsto_exp_atBot.comp
    (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hr) tendsto_id)).const_mul c

private theorem integral_pow_mul_exp_neg_Ioi (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), t ^ n * Real.exp (-t) = (n.factorial : ℝ) := by
  simpa [add_sub_cancel_right, Real.rpow_natCast, one_mul, div_one, Real.one_rpow,
    Real.Gamma_nat_eq_factorial] using
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity : (0 : ℝ) < (n : ℝ) + 1) zero_lt_one

private theorem integrableOn_pow_mul_exp_neg_Ioi (n : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ n * Real.exp (-t)) (Ioi (0 : ℝ)) := by
  refine (Real.GammaIntegral_convergent (by positivity : (0 : ℝ) < (n : ℝ) + 1)).congr_fun
    (fun t _ ↦ ?_) measurableSet_Ioi
  simp [add_sub_cancel_right, Real.rpow_natCast, mul_comm]

private theorem norm_F_shift_le {j : ℕ} {κ : ℂ} (hκ_ne : κ ≠ 0) {C_F q : ℝ} (hCF : 0 < C_F)
    (hq : 0 < q) {F : ℂ → ℂ}
    (hF_bound : ∀ z : ℂ, ‖F z‖ ≤ C_F * Real.exp (-(κ * z).re) * (q + ‖z‖) ^ (2 * j - 1))
    (z : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖F (z + (t : ℂ) / κ)‖ ≤
      C_F * Real.exp (-(κ * z).re) * Real.exp (-t) * (q + ‖z‖ + t / ‖κ‖) ^ (2 * j - 1) := by
  have hre : -(κ * (z + (t : ℂ) / κ)).re = -(κ * z).re + (-t) := by
    rw [show κ * (z + (t : ℂ) / κ) = κ * z + (t : ℂ) by rw [mul_add, mul_div_cancel₀ _ hκ_ne],
      Complex.add_re, Complex.ofReal_re]; ring
  have hnorm : q + ‖z + (t : ℂ) / κ‖ ≤ q + ‖z‖ + t / ‖κ‖ := by
    have := norm_add_le z ((t : ℂ) / κ)
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht] at this; linarith
  calc ‖F (z + (t : ℂ) / κ)‖
      ≤ C_F * Real.exp (-(κ * z).re) * Real.exp (-t) *
          (q + ‖z + (t : ℂ) / κ‖) ^ (2 * j - 1) := by
        have := hF_bound (z + (t : ℂ) / κ)
        rw [hre, Real.exp_add] at this; exact this.trans_eq (by ring)
    _ ≤ C_F * Real.exp (-(κ * z).re) * Real.exp (-t) *
          (q + ‖z‖ + t / ‖κ‖) ^ (2 * j - 1) := by gcongr

private theorem norm_deriv_F_le {j : ℕ} {κ : ℂ} {C_F q : ℝ} (hCF : 0 < C_F) (hq : 0 < q)
    {F : ℂ → ℂ} (hF_diff : Differentiable ℂ F)
    (hF_bound : ∀ z : ℂ, ‖F z‖ ≤ C_F * Real.exp (-(κ * z).re) * (q + ‖z‖) ^ (2 * j - 1))
    (ζ : ℂ) :
    ‖deriv F ζ‖ ≤
      (C_F * Real.exp ‖κ‖) * Real.exp (-(κ * ζ).re) * (q + 1 + ‖ζ‖) ^ (2 * j - 1) := by
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one
    hF_diff.diffContOnCl (fun η hη ↦ ?_) |>.trans_eq (div_one _)
  rw [Metric.mem_sphere, dist_eq_norm] at hη
  have hre : -(κ * η).re ≤ -(κ * ζ).re + ‖κ‖ := by
    have hle : (κ * (ζ - η)).re ≤ ‖κ‖ :=
      (Complex.re_le_norm _).trans_eq (by rw [norm_mul, norm_sub_rev, hη, mul_one])
    linarith [show -(κ * η).re - -(κ * ζ).re = (κ * (ζ - η)).re by
      rw [← Complex.neg_re, ← Complex.neg_re, ← Complex.sub_re]; congr 1; ring]
  have hnorm : q + ‖η‖ ≤ q + 1 + ‖ζ‖ := by
    have : ‖η‖ ≤ 1 + ‖ζ‖ := by
      simpa [hη, show η - ζ + ζ = η by ring] using norm_add_le (η - ζ) ζ
    linarith
  calc ‖F η‖ ≤ C_F * Real.exp (-(κ * ζ).re + ‖κ‖) * (q + 1 + ‖ζ‖) ^ (2 * j - 1) :=
        (hF_bound η).trans (by gcongr)
    _ = (C_F * Real.exp ‖κ‖) * Real.exp (-(κ * ζ).re) * (q + 1 + ‖ζ‖) ^ (2 * j - 1) := by
        rw [Real.exp_add]; ring

private theorem pow_add_le_two_pow_mul {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (m : ℕ) :
    (A + B) ^ m ≤ (2 : ℝ) ^ m * (A ^ m + B ^ m) := by
  have hmax_m : (max A B) ^ m ≤ A ^ m + B ^ m := by
    rcases le_total A B with h | h
    · rw [max_eq_right h]; linarith [pow_nonneg hA m]
    · rw [max_eq_left h]; linarith [pow_nonneg hB m]
  calc (A + B) ^ m ≤ (2 * max A B) ^ m := by
        gcongr; linarith [le_max_left A B, le_max_right A B]
    _ ≤ (2 : ℝ) ^ m * (A ^ m + B ^ m) := by rw [mul_pow]; gcongr

private theorem integrableOn_exp_neg_mul_pow_shift_Ioi {A r : ℝ} (hA : 0 ≤ A) (hr : 0 < r)
    (m k : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ k * Real.exp (-t) * (A + t / r) ^ m) (Ioi (0 : ℝ)) := by
  let dom : ℝ → ℝ := fun t ↦
    (2 : ℝ) ^ m * A ^ m * (t ^ k * Real.exp (-t)) +
      ((2 : ℝ) ^ m / r ^ m) * (t ^ (k + m) * Real.exp (-t))
  have h1 := (integrableOn_pow_mul_exp_neg_Ioi k).const_mul ((2 : ℝ) ^ m * A ^ m)
  have h2 := (integrableOn_pow_mul_exp_neg_Ioi (k + m)).const_mul ((2 : ℝ) ^ m / r ^ m)
  refine (h1.add h2).mono' (by fun_prop : Continuous
      (fun t : ℝ ↦ t ^ k * Real.exp (-t) * (A + t / r) ^ m)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg ht.out.le k) (Real.exp_nonneg _))
    (pow_nonneg (add_nonneg hA (div_nonneg ht.out.le hr.le)) m))]
  have hpow := pow_add_le_two_pow_mul hA (div_nonneg ht.out.le hr.le) m
  calc t ^ k * Real.exp (-t) * (A + t / r) ^ m
      ≤ t ^ k * Real.exp (-t) * ((2 : ℝ) ^ m * (A ^ m + (t / r) ^ m)) :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg (pow_nonneg ht.out.le k) (Real.exp_nonneg (-t)))
    _ = dom t := by dsimp [dom]; rw [div_pow, pow_add]; ring

private theorem integrableOn_weight_F_shift_Ioi {j : ℕ} {κ : ℂ} (hκ : 0 < κ.re) {C_F q : ℝ}
    (hCF : 0 < C_F) (hq : 0 < q) {F : ℂ → ℂ} (hF_cont : Continuous F)
    (hF_bound : ∀ z : ℂ, ‖F z‖ ≤ C_F * Real.exp (-(κ * z).re) * (q + ‖z‖) ^ (2 * j - 1))
    {w : ℝ → ℂ} (hw_cont : Continuous w) {k : ℕ}
    (hw_le : ∀ t : ℝ, 0 ≤ t → ‖w t‖ ≤ t ^ k) (z : ℂ) :
    IntegrableOn (fun t : ℝ ↦ w t * F (z + (t : ℂ) / κ)) (Ioi (0 : ℝ)) := by
  have hκ_norm : 0 < ‖κ‖ := lt_of_lt_of_le hκ (Complex.re_le_norm κ)
  have hκ_ne : κ ≠ 0 := norm_pos_iff.mp hκ_norm
  let dom : ℝ → ℝ := fun t ↦
    (C_F * Real.exp (-(κ * z).re)) * (t ^ k * Real.exp (-t) * (q + ‖z‖ + t / ‖κ‖) ^ (2 * j - 1))
  have hdom : IntegrableOn dom (Ioi (0 : ℝ)) :=
    (integrableOn_exp_neg_mul_pow_shift_Ioi (by positivity) hκ_norm (2 * j - 1) k).const_mul _
  refine hdom.mono'
    (by fun_prop : Continuous (fun t : ℝ ↦ w t * F (z + (t : ℂ) / κ))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul]
  exact (mul_le_mul (hw_le t ht.out.le) (norm_F_shift_le hκ_ne hCF hq hF_bound z ht.out.le)
    (norm_nonneg _) (pow_nonneg ht.out.le k)).trans_eq (by dsimp [dom]; ring)

/-! ### Differentiation of $I_1, I_2, I_3, I_4$ and `boundaryLayerGreenSol` -/

private theorem hasDerivAt_Ioi_weight_mul_F {j : ℕ} {κ : ℂ} (hκ : 0 < κ.re) {C_F q : ℝ}
    (hCF : 0 < C_F) (hq : 0 < q) {F : ℂ → ℂ} (hF_diff : Differentiable ℂ F)
    (hF_bound : ∀ z : ℂ, ‖F z‖ ≤ C_F * Real.exp (-(κ * z).re) * (q + ‖z‖) ^ (2 * j - 1))
    {w : ℝ → ℂ} (hw_cont : Continuous w) {k : ℕ}
    (hw_le : ∀ t : ℝ, 0 ≤ t → ‖w t‖ ≤ t ^ k) (z₀ : ℂ) :
    HasDerivAt (fun z : ℂ ↦ ∫ t in Ioi (0 : ℝ), w t * F (z + (t : ℂ) / κ))
      (∫ t in Ioi (0 : ℝ), w t * deriv F (z₀ + (t : ℂ) / κ)) z₀ := by
  have hκ_norm : 0 < ‖κ‖ := lt_of_lt_of_le hκ (Complex.re_le_norm κ)
  have hκ_ne : κ ≠ 0 := norm_pos_iff.mp hκ_norm
  have hF_cont : Continuous F := hF_diff.continuous
  have hd_cont : Continuous (deriv F) := (differentiable_deriv_complex hF_diff).continuous
  let bound : ℝ → ℝ := fun t ↦
    (C_F * Real.exp (2 * ‖κ‖) * Real.exp (-(κ * z₀).re)) *
      (t ^ k * Real.exp (-t) * (q + 2 + ‖z₀‖ + t / ‖κ‖) ^ (2 * j - 1))
  have h_le : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ z ∈ Metric.ball z₀ 1,
      ‖w t * deriv F (z + (t : ℂ) / κ)‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    have ht0 : 0 ≤ t := ht.out.le
    rw [Metric.mem_ball, dist_eq_norm] at hz; rw [norm_mul]
    have hd1 := norm_deriv_F_le hCF hq hF_diff hF_bound (z + (t : ℂ) / κ)
    have hre : -(κ * (z + (t : ℂ) / κ)).re ≤ -(κ * z₀).re + ‖κ‖ + (-t) := by
      have hmul : κ * (z + (t : ℂ) / κ) = κ * z₀ + κ * (z - z₀) + (t : ℂ) := by
        rw [mul_add, mul_div_cancel₀ _ hκ_ne]; ring
      have hle : -(κ * (z - z₀)).re ≤ ‖κ‖ := by
        have := (Complex.re_le_norm (κ * (z₀ - z))).trans_eq (by rw [norm_mul, norm_sub_rev])
        rw [show -(κ * (z - z₀)).re = (κ * (z₀ - z)).re by rw [← Complex.neg_re]; congr 1; ring]
        nlinarith [hz.le, hκ_norm.le]
      rw [hmul, Complex.add_re, Complex.add_re, Complex.ofReal_re]; linarith
    have hnorm : q + 1 + ‖z + (t : ℂ) / κ‖ ≤ q + 2 + ‖z₀‖ + t / ‖κ‖ := by
      have hz_le : ‖z‖ ≤ ‖z₀‖ + 1 := by
        have := norm_add_le (z - z₀) z₀
        rw [show z - z₀ + z₀ = z by ring] at this; linarith [hz.le]
      have hdiv : ‖(t : ℂ) / κ‖ = t / ‖κ‖ := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht0]
      linarith [norm_add_le z ((t : ℂ) / κ)]
    calc ‖w t‖ * ‖deriv F (z + (t : ℂ) / κ)‖
        ≤ t ^ k * ((C_F * Real.exp ‖κ‖) * Real.exp (-(κ * z₀).re + ‖κ‖ + (-t)) *
            (q + 2 + ‖z₀‖ + t / ‖κ‖) ^ (2 * j - 1)) :=
          mul_le_mul (hw_le t ht0) (hd1.trans (by gcongr)) (norm_nonneg _) (pow_nonneg ht0 k)
      _ = bound t := by
          dsimp [bound]
          rw [Real.exp_add, Real.exp_add, show (2 : ℝ) * ‖κ‖ = ‖κ‖ + ‖κ‖ by ring, Real.exp_add]
          ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun (z : ℂ) (t : ℝ) ↦ w t * deriv F (z + (t : ℂ) / κ))
    (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Filter.Eventually.of_forall fun z ↦
      (by fun_prop : Continuous (fun t : ℝ ↦ w t * F (z + (t : ℂ) / κ))).aestronglyMeasurable)
    (integrableOn_weight_F_shift_Ioi hκ hCF hq hF_cont hF_bound hw_cont hw_le z₀)
    (by fun_prop : Continuous (fun t : ℝ ↦ w t * deriv F (z₀ + (t : ℂ) / κ))).aestronglyMeasurable
    h_le
    ((integrableOn_exp_neg_mul_pow_shift_Ioi (by positivity) hκ_norm (2 * j - 1) k).const_mul _)
    (Filter.Eventually.of_forall fun t z _ ↦ by
      have hadd : HasDerivAt (fun u : ℂ ↦ u + (t : ℂ) / κ) 1 z := (hasDerivAt_id z).add_const _
      simpa [Function.comp_def] using
        ((hF_diff (z + (t : ℂ) / κ)).hasDerivAt.comp z hadd).const_mul (w t))).2

private theorem tendsto_F_shift_atTop {j : ℕ} {κ : ℂ} (hκ : 0 < κ.re) {C_F q : ℝ}
    (hCF : 0 < C_F) (hq : 0 < q) {F : ℂ → ℂ}
    (hF_bound : ∀ z : ℂ, ‖F z‖ ≤ C_F * Real.exp (-(κ * z).re) * (q + ‖z‖) ^ (2 * j - 1))
    (z : ℂ) (k : ℕ) :
    Tendsto (fun t : ℝ ↦ ((t : ℂ) ^ k) * F (z + (t : ℂ) / κ)) atTop (nhds 0) := by
  have hκ_norm : 0 < ‖κ‖ := lt_of_lt_of_le hκ (Complex.re_le_norm κ)
  have hκ_ne : κ ≠ 0 := norm_pos_iff.mp hκ_norm
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let A := q + ‖z‖; let m := 2 * j - 1
  let dom : ℝ → ℝ := fun t ↦
    (C_F * Real.exp (-(κ * z).re) * (2 : ℝ) ^ m * A ^ m) * (t ^ k * Real.exp (-t)) +
      (C_F * Real.exp (-(κ * z).re) * ((2 : ℝ) ^ m / ‖κ‖ ^ m)) * (t ^ (k + m) * Real.exp (-t))
  have ht1 := Tendsto.const_mul (C_F * Real.exp (-(κ * z).re) * (2 : ℝ) ^ m * A ^ m)
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k)
  have ht2 := Tendsto.const_mul (C_F * Real.exp (-(κ * z).re) * ((2 : ℝ) ^ m / ‖κ‖ ^ m))
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + m))
  refine squeeze_zero_norm' ?_ (by simpa only [mul_zero, add_zero] using ht1.add ht2)
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht
  have ht0 : 0 ≤ t := ht.out.le
  rw [norm_norm, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0]
  have hF := norm_F_shift_le hκ_ne hCF hq hF_bound z ht0
  have hpow := pow_add_le_two_pow_mul (by positivity : 0 ≤ A) (div_nonneg ht0 hκ_norm.le) m
  calc t ^ k * ‖F (z + (t : ℂ) / κ)‖
      ≤ t ^ k * (C_F * Real.exp (-(κ * z).re) * Real.exp (-t) *
          ((2 : ℝ) ^ m * (A ^ m + (t / ‖κ‖) ^ m))) :=
        mul_le_mul_of_nonneg_left (hF.trans (by gcongr)) (pow_nonneg ht0 k)
    _ = dom t := by dsimp [dom]; rw [div_pow, pow_add]; ring

private theorem hasDerivAt_I₁_eq {j : ℕ} {κ : ℂ} (hκ : 0 < κ.re) {C_F q : ℝ}
    (hCF : 0 < C_F) (hq : 0 < q) {F : ℂ → ℂ} (hF_diff : Differentiable ℂ F)
    (hF_bound : ∀ z : ℂ, ‖F z‖ ≤ C_F * Real.exp (-(κ * z).re) * (q + ‖z‖) ^ (2 * j - 1))
    (z : ℂ) :
    HasDerivAt (boundaryLayerGreenI₁ κ F) (-κ * F z) z := by
  have hκ_ne : κ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hκ (Complex.re_le_norm κ))
  have hd : HasDerivAt (boundaryLayerGreenI₁ κ F)
      (∫ t in Ioi (0 : ℝ), deriv F (z + (t : ℂ) / κ)) z := by
    rw [show boundaryLayerGreenI₁ κ F =
        fun w : ℂ ↦ ∫ t in Ioi (0 : ℝ), (1 : ℂ) * F (w + (t : ℂ) / κ)
      from funext fun w ↦ by simp [boundaryLayerGreenI₁_def]]
    simpa using hasDerivAt_Ioi_weight_mul_F hκ hCF hq hF_diff hF_bound
      (w := fun _ : ℝ ↦ (1 : ℂ)) continuous_const (k := 0) (fun _ _ ↦ by simp) z
  have hi_deriv : IntegrableOn (fun t : ℝ ↦ κ⁻¹ * deriv F (z + (t : ℂ) / κ)) (Ioi (0 : ℝ)) := by
    have hi_d := integrableOn_weight_F_shift_Ioi hκ (by positivity : 0 < C_F * Real.exp ‖κ‖)
      (by linarith : 0 < q + 1) (differentiable_deriv_complex hF_diff).continuous
      (norm_deriv_F_le hCF hq hF_diff hF_bound) (w := fun _ : ℝ ↦ (1 : ℂ)) continuous_const
      (k := 0) (fun _ _ ↦ by simp) z
    have hi1 : IntegrableOn (fun t : ℝ ↦ deriv F (z + (t : ℂ) / κ)) (Ioi (0 : ℝ)) := by
      simpa only [one_mul] using hi_d
    exact hi1.const_mul κ⁻¹
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := (0 : ℝ)) (f := fun t : ℝ ↦ F (z + (t : ℂ) / κ))
    (f' := fun t : ℝ ↦ κ⁻¹ * deriv F (z + (t : ℂ) / κ)) (m := 0)
    (fun t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ z + (s : ℂ) / κ) κ⁻¹ t := by
        simpa using (Complex.ofRealCLM.hasDerivAt.div_const κ).const_add z
      simpa [Function.comp_def, mul_comm] using (hF_diff (z + (t : ℂ) / κ)).hasDerivAt.comp t hlin)
    hi_deriv (by simpa using tendsto_F_shift_atTop hκ hCF hq hF_bound z 0)
  simp only [Complex.ofReal_zero, zero_div, add_zero, zero_sub, integral_const_mul] at hftc
  have hval : ∫ t in Ioi (0 : ℝ), deriv F (z + (t : ℂ) / κ) = -κ * F z := by
    rw [show ∫ t in Ioi (0 : ℝ), deriv F (z + (t : ℂ) / κ) =
      κ * (κ⁻¹ * ∫ t in Ioi (0 : ℝ), deriv F (z + (t : ℂ) / κ)) by
        rw [← mul_assoc, mul_inv_cancel₀ hκ_ne, one_mul], hftc]; ring
  rwa [hval] at hd

private theorem hasDerivAt_I₂_eq {j : ℕ} {κ : ℂ} (hκ : 0 < κ.re) {C_F q : ℝ}
    (hCF : 0 < C_F) (hq : 0 < q) {F : ℂ → ℂ} (hF_diff : Differentiable ℂ F)
    (hF_bound : ∀ z : ℂ, ‖F z‖ ≤ C_F * Real.exp (-(κ * z).re) * (q + ‖z‖) ^ (2 * j - 1))
    (z₀ : ℂ) :
    HasDerivAt (boundaryLayerGreenI₂ κ F) (-κ * boundaryLayerGreenI₁ κ F z₀) z₀ := by
  have hκ_ne : κ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hκ (Complex.re_le_norm κ))
  have hd : HasDerivAt (boundaryLayerGreenI₂ κ F)
      (∫ t in Ioi (0 : ℝ), (t : ℂ) * deriv F (z₀ + (t : ℂ) / κ)) z₀ := by
    rw [show boundaryLayerGreenI₂ κ F =
        fun w : ℂ ↦ ∫ t in Ioi (0 : ℝ), (t : ℂ) * F (w + (t : ℂ) / κ)
      from funext (boundaryLayerGreenI₂_def κ F ·)]
    exact hasDerivAt_Ioi_weight_mul_F hκ hCF hq hF_diff hF_bound
      (w := fun t : ℝ ↦ (t : ℂ)) Complex.continuous_ofReal (k := 1)
      (fun t ht ↦ by simp [Real.norm_of_nonneg ht]) z₀
  have hi1 : IntegrableOn (fun t : ℝ ↦ F (z₀ + (t : ℂ) / κ)) (Ioi (0 : ℝ)) := by
    simpa using integrableOn_weight_F_shift_Ioi hκ hCF hq hF_diff.continuous hF_bound
      (w := fun _ : ℝ ↦ (1 : ℂ)) continuous_const (k := 0) (fun _ _ ↦ by simp) z₀
  have hi2 : IntegrableOn
      (fun t : ℝ ↦ κ⁻¹ * ((t : ℂ) * deriv F (z₀ + (t : ℂ) / κ))) (Ioi (0 : ℝ)) :=
    (integrableOn_weight_F_shift_Ioi hκ (by positivity) (by linarith)
      (differentiable_deriv_complex hF_diff).continuous
      (norm_deriv_F_le hCF hq hF_diff hF_bound) (w := fun t : ℝ ↦ (t : ℂ))
      Complex.continuous_ofReal (k := 1)
      (fun t ht ↦ by simp [Real.norm_of_nonneg ht]) z₀).const_mul κ⁻¹
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := (0 : ℝ)) (f := fun t : ℝ ↦ (t : ℂ) * F (z₀ + (t : ℂ) / κ))
    (f' := fun t : ℝ ↦ F (z₀ + (t : ℂ) / κ) + κ⁻¹ * ((t : ℂ) * deriv F (z₀ + (t : ℂ) / κ)))
    (m := 0) (fun t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ z₀ + (s : ℂ) / κ) κ⁻¹ t := by
        simpa using (Complex.ofRealCLM.hasDerivAt.div_const κ).const_add z₀
      have hmul : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * F (z₀ + (s : ℂ) / κ))
          (1 * F (z₀ + (t : ℂ) / κ) + (t : ℂ) * (deriv F (z₀ + (t : ℂ) / κ) * κ⁻¹)) t :=
        Complex.ofRealCLM.hasDerivAt.mul ((hF_diff (z₀ + (t : ℂ) / κ)).hasDerivAt.comp t hlin)
      convert hmul using 1; ring)
    (hi1.add hi2) (by simpa using tendsto_F_shift_atTop hκ hCF hq hF_bound z₀ 1)
  simp only [Complex.ofReal_zero, zero_mul, zero_div, add_zero, zero_sub] at hftc
  rw [integral_add hi1 hi2, integral_const_mul] at hftc
  have hval : ∫ t in Ioi (0 : ℝ), (t : ℂ) * deriv F (z₀ + (t : ℂ) / κ) =
      -κ * boundaryLayerGreenI₁ κ F z₀ := by
    rw [boundaryLayerGreenI₁_def,
      show ∫ t in Ioi (0 : ℝ), (t : ℂ) * deriv F (z₀ + (t : ℂ) / κ) =
        κ * (κ⁻¹ * ∫ t in Ioi (0 : ℝ), (t : ℂ) * deriv F (z₀ + (t : ℂ) / κ)) by
        rw [← mul_assoc, mul_inv_cancel₀ hκ_ne, one_mul]]
    linear_combination κ * hftc
  rwa [hval] at hd

private theorem hasDerivAt_I₃_eq {j : ℕ} {κ : ℂ} (hκ : 0 < κ.re) {C_F q : ℝ}
    (hCF : 0 < C_F) (hq : 0 < q) {F : ℂ → ℂ} (hF_diff : Differentiable ℂ F)
    (hF_bound : ∀ z : ℂ, ‖F z‖ ≤ C_F * Real.exp (-(κ * z).re) * (q + ‖z‖) ^ (2 * j - 1))
    (z₀ : ℂ) :
    HasDerivAt (boundaryLayerGreenI₃ κ F) (κ * boundaryLayerGreenI₃ κ F z₀ - κ * F z₀) z₀ := by
  have hκ_ne : κ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hκ (Complex.re_le_norm κ))
  have hd : HasDerivAt (boundaryLayerGreenI₃ κ F)
      (∫ t in Ioi (0 : ℝ), Complex.exp (-(t : ℂ)) * deriv F (z₀ + (t : ℂ) / κ)) z₀ := by
    rw [show boundaryLayerGreenI₃ κ F =
        fun w : ℂ ↦ ∫ t in Ioi (0 : ℝ), Complex.exp (-(t : ℂ)) * F (w + (t : ℂ) / κ) from
      funext (boundaryLayerGreenI₃_def κ F ·)]
    exact hasDerivAt_Ioi_weight_mul_F hκ hCF hq hF_diff hF_bound
      (w := fun t : ℝ ↦ Complex.exp (-(t : ℂ))) (by fun_prop) (k := 0)
      norm_exp_neg_ofReal_le z₀
  have hi1 : IntegrableOn
      (fun t : ℝ ↦ -(Complex.exp (-(t : ℂ)) * F (z₀ + (t : ℂ) / κ))) (Ioi (0 : ℝ)) :=
    (integrableOn_weight_F_shift_Ioi hκ hCF hq hF_diff.continuous hF_bound
      (w := fun t : ℝ ↦ Complex.exp (-(t : ℂ))) (by fun_prop) (k := 0)
      norm_exp_neg_ofReal_le z₀).neg
  have hi2 : IntegrableOn
      (fun t : ℝ ↦ κ⁻¹ * (Complex.exp (-(t : ℂ)) * deriv F (z₀ + (t : ℂ) / κ))) (Ioi (0 : ℝ)) :=
    (integrableOn_weight_F_shift_Ioi hκ (by positivity) (by linarith)
      (differentiable_deriv_complex hF_diff).continuous
      (norm_deriv_F_le hCF hq hF_diff hF_bound) (w := fun t : ℝ ↦ Complex.exp (-(t : ℂ)))
      (by fun_prop) (k := 0) norm_exp_neg_ofReal_le z₀).const_mul κ⁻¹
  have ht0_lim : Tendsto
      (fun t : ℝ ↦ Complex.exp (-(t : ℂ)) * F (z₀ + (t : ℂ) / κ)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' ?_
      (by simpa using (tendsto_F_shift_atTop hκ hCF hq hF_bound z₀ 0).norm)
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht
    rw [norm_norm, norm_mul]
    exact (mul_le_mul_of_nonneg_right (by simpa using norm_exp_neg_ofReal_le t ht.out.le)
      (norm_nonneg _)).trans_eq (one_mul _)
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := (0 : ℝ)) (f := fun t : ℝ ↦ Complex.exp (-(t : ℂ)) * F (z₀ + (t : ℂ) / κ))
    (f' := fun t : ℝ ↦ -(Complex.exp (-(t : ℂ)) * F (z₀ + (t : ℂ) / κ)) +
      κ⁻¹ * (Complex.exp (-(t : ℂ)) * deriv F (z₀ + (t : ℂ) / κ))) (m := 0)
    (fun t _ ↦ by
      have he_d : HasDerivAt (fun s : ℝ ↦ Complex.exp (-(s : ℂ))) (-Complex.exp (-(t : ℂ))) t := by
        simpa [Function.comp_def] using
          (Complex.hasDerivAt_exp (-(t : ℂ))).comp t Complex.ofRealCLM.hasDerivAt.neg
      have hlin : HasDerivAt (fun s : ℝ ↦ z₀ + (s : ℂ) / κ) κ⁻¹ t := by
        simpa using (Complex.ofRealCLM.hasDerivAt.div_const κ).const_add z₀
      have hmul : HasDerivAt (fun s : ℝ ↦ Complex.exp (-(s : ℂ)) * F (z₀ + (s : ℂ) / κ))
          (-Complex.exp (-(t : ℂ)) * F (z₀ + (t : ℂ) / κ) +
            Complex.exp (-(t : ℂ)) * (deriv F (z₀ + (t : ℂ) / κ) * κ⁻¹)) t :=
        he_d.mul ((hF_diff (z₀ + (t : ℂ) / κ)).hasDerivAt.comp t hlin)
      convert hmul using 1; ring)
    (hi1.add hi2) ht0_lim
  simp only [Complex.ofReal_zero, neg_zero, Complex.exp_zero, one_mul, zero_div, add_zero,
    zero_sub] at hftc
  rw [integral_add hi1 hi2, integral_neg, integral_const_mul] at hftc
  have hval : ∫ t in Ioi (0 : ℝ), Complex.exp (-(t : ℂ)) * deriv F (z₀ + (t : ℂ) / κ) =
      κ * boundaryLayerGreenI₃ κ F z₀ - κ * F z₀ := by
    rw [boundaryLayerGreenI₃_def,
      show ∫ t in Ioi (0 : ℝ), Complex.exp (-(t : ℂ)) * deriv F (z₀ + (t : ℂ) / κ) =
        κ * (κ⁻¹ * ∫ t in Ioi (0 : ℝ),
          Complex.exp (-(t : ℂ)) * deriv F (z₀ + (t : ℂ) / κ)) by
        rw [← mul_assoc, mul_inv_cancel₀ hκ_ne, one_mul]]
    linear_combination κ * hftc
  rwa [hval] at hd

private theorem hasDerivAt_J₄_eq {κ : ℂ} {F : ℂ → ℂ} (hF_diff : Differentiable ℂ F) (z₀ : ℂ) :
    HasDerivAt (fun z : ℂ ↦ z * Complex.exp (-κ * z) * boundaryLayerGreenI₄ κ F z)
      (-κ * (z₀ * Complex.exp (-κ * z₀) * boundaryLayerGreenI₄ κ F z₀) + F z₀) z₀ := by
  have hF_cont : Continuous F := hF_diff.continuous
  have hd_cont : Continuous (deriv F) := (differentiable_deriv_complex hF_diff).continuous
  let g : ℂ → ℝ → ℂ := fun z s ↦ Complex.exp ((s : ℂ) * κ * z) * F ((s : ℂ) * z)
  let g' : ℂ → ℝ → ℂ := fun z s ↦
    (s : ℂ) * κ * Complex.exp ((s : ℂ) * κ * z) * F ((s : ℂ) * z) +
      Complex.exp ((s : ℂ) * κ * z) * ((s : ℂ) * deriv F ((s : ℂ) * z))
  obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ 1 |>.prod isCompact_Icc).exists_bound_of_continuousOn
    (by dsimp [g']; fun_prop : Continuous (fun p : ℂ × ℝ ↦ g' p.1 p.2)).continuousOn
  have hd_I₄ : HasDerivAt (boundaryLayerGreenI₄ κ F) (∫ s in (0 : ℝ)..1, g' z₀ s) z₀ := by
    rw [show boundaryLayerGreenI₄ κ F = fun z : ℂ ↦ ∫ s in Ioc (0 : ℝ) 1, g z s from funext
        fun z ↦ by rw [boundaryLayerGreenI₄_def, intervalIntegral.integral_of_le zero_le_one],
      intervalIntegral.integral_of_le zero_le_one]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := g')
      (Metric.ball_mem_nhds z₀ zero_lt_one)
      (Filter.Eventually.of_forall fun z ↦ (by fun_prop : Continuous (g z)).aestronglyMeasurable)
      (by fun_prop : Continuous (g z₀)).integrableOn_Ioc
      (by fun_prop : Continuous (g' z₀)).aestronglyMeasurable
      ?_ (integrable_const M) ?_).2
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs z hz
      exact hM (z, s) ⟨Metric.ball_subset_closedBall hz, Ioc_subset_Icc_self hs⟩
    · refine Filter.Eventually.of_forall (fun s z _ ↦ ?_)
      have he : HasDerivAt (fun w : ℂ ↦ Complex.exp ((s : ℂ) * κ * w))
          (Complex.exp ((s : ℂ) * κ * z) * ((s : ℂ) * κ)) z :=
        (Complex.hasDerivAt_exp ((s : ℂ) * κ * z)).comp z
          (by simpa using (hasDerivAt_id z).const_mul ((s : ℂ) * κ))
      have hF_d : HasDerivAt (fun w : ℂ ↦ F ((s : ℂ) * w)) (deriv F ((s : ℂ) * z) * (s : ℂ)) z :=
        (hF_diff ((s : ℂ) * z)).hasDerivAt.comp z
          (by simpa using (hasDerivAt_id z).const_mul (s : ℂ))
      convert he.mul hF_d using 1; dsimp [g']; ring
  have hint_g : IntervalIntegrable (g z₀) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hint_zg' : IntervalIntegrable (fun s : ℝ ↦ z₀ * g' z₀ s) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ ↦ (s : ℂ) * Complex.exp ((s : ℂ) * κ * z₀) * F ((s : ℂ) * z₀))
    (f' := fun s : ℝ ↦ g z₀ s + z₀ * g' z₀ s) (a := (0 : ℝ)) (b := 1)
    (fun s _ ↦ by
      have he1 : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * κ * z₀))
          (Complex.exp ((s : ℂ) * κ * z₀) * (κ * z₀)) s :=
        (Complex.hasDerivAt_exp ((s : ℂ) * κ * z₀)).comp s
          (by simpa [mul_assoc] using Complex.ofRealCLM.hasDerivAt.mul_const (κ * z₀))
      have hF1 : HasDerivAt (fun t : ℝ ↦ F ((t : ℂ) * z₀)) (deriv F ((s : ℂ) * z₀) * z₀) s :=
        (hF_diff ((s : ℂ) * z₀)).hasDerivAt.comp s
          (by simpa using Complex.ofRealCLM.hasDerivAt.mul_const z₀)
      have hmul : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.exp ((t : ℂ) * κ * z₀) *
          F ((t : ℂ) * z₀)) _ s := (Complex.ofRealCLM.hasDerivAt.mul he1).mul hF1
      convert hmul using 1; dsimp [g, g']; ring)
    (hint_g.add hint_zg')
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, sub_zero] at hftc
  rw [intervalIntegral.integral_add hint_g hint_zg', intervalIntegral.integral_const_mul] at hftc
  have hprod : HasDerivAt (fun z : ℂ ↦ z * Complex.exp (-κ * z) * boundaryLayerGreenI₄ κ F z)
      ((1 * Complex.exp (-κ * z₀) + z₀ * (-κ * Complex.exp (-κ * z₀))) *
        boundaryLayerGreenI₄ κ F z₀ +
        z₀ * Complex.exp (-κ * z₀) * ∫ s in (0 : ℝ)..1, g' z₀ s) z₀ :=
    ((hasDerivAt_id z₀).mul (hasDerivAt_exp_neg_mul κ z₀)).mul hd_I₄
  have hval : (1 * Complex.exp (-κ * z₀) + z₀ * (-κ * Complex.exp (-κ * z₀))) *
      boundaryLayerGreenI₄ κ F z₀ +
      z₀ * Complex.exp (-κ * z₀) * ∫ s in (0 : ℝ)..1, g' z₀ s =
      -κ * (z₀ * Complex.exp (-κ * z₀) * boundaryLayerGreenI₄ κ F z₀) + F z₀ := by
    calc _ = -κ * (z₀ * Complex.exp (-κ * z₀) * boundaryLayerGreenI₄ κ F z₀) +
            Complex.exp (-κ * z₀) * ((∫ s in (0 : ℝ)..1, g z₀ s) +
              z₀ * ∫ s in (0 : ℝ)..1, g' z₀ s) := by rw [boundaryLayerGreenI₄_def]; ring
      _ = -κ * (z₀ * Complex.exp (-κ * z₀) * boundaryLayerGreenI₄ κ F z₀) + F z₀ := by
          rw [hftc, ← mul_assoc (Complex.exp (-κ * z₀)), ← Complex.exp_add]; simp
  rwa [hval] at hprod

/-- The Green's function solution `boundaryLayerGreenSol κ F g₁` is entire on $\mathbb{C}$. -/
theorem boundaryLayerGreenSol_differentiable {j : ℕ} (_hj : 1 ≤ j) {κ : ℂ} (hκ : 0 < κ.re)
    {C_F q : ℝ} (hCF : 0 < C_F) (hq : 4 * (j : ℝ) / ‖κ‖ < q)
    {F : ℂ → ℂ} (hF_diff : Differentiable ℂ F)
    (hF_bound : ∀ z : ℂ, ‖F z‖ ≤ C_F * Real.exp (-(κ * z).re) * (q + ‖z‖) ^ (2 * j - 1))
    (g₁ : ℂ) :
    Differentiable ℂ (boundaryLayerGreenSol κ F g₁) := fun z ↦ by
  have hq_pos : 0 < q := lt_of_le_of_lt (by positivity) hq
  rw [show boundaryLayerGreenSol κ F g₁ = fun w : ℂ ↦
      ((boundaryLayerGreenI₁ κ F 0 / κ ^ 4 - boundaryLayerGreenI₃ κ F 0 / (2 * κ ^ 4) - g₁ / κ) *
        Complex.exp (-κ * w)) -
        (κ / (2 * κ ^ 4)) * (w * Complex.exp (-κ * w) * boundaryLayerGreenI₄ κ F w) -
        boundaryLayerGreenI₂ κ F w / κ ^ 4 -
        boundaryLayerGreenI₃ κ F w / (2 * κ ^ 4) from
      funext fun w ↦ by rw [boundaryLayerGreenSol_def]; ring]
  exact (((((hasDerivAt_exp_neg_mul κ z).const_mul _).differentiableAt).sub
    (((hasDerivAt_J₄_eq hF_diff z).const_mul _).differentiableAt)).sub
    (((hasDerivAt_I₂_eq hκ hCF hq_pos hF_diff hF_bound z).div_const _).differentiableAt)).sub
    (((hasDerivAt_I₃_eq hκ hCF hq_pos hF_diff hF_bound z).div_const _).differentiableAt)

/-- The Green's function solution satisfies $w^{(4)}(z) - \kappa^2 w^{(2)}(z) = F(z)$ on
$\mathbb{C}$. -/
theorem boundaryLayerGreenSol_ode {j : ℕ} (_hj : 1 ≤ j) {κ : ℂ} (hκ : 0 < κ.re)
    {C_F q : ℝ} (hCF : 0 < C_F) (hq : 4 * (j : ℝ) / ‖κ‖ < q)
    {F : ℂ → ℂ} (hF_diff : Differentiable ℂ F)
    (hF_bound : ∀ z : ℂ, ‖F z‖ ≤ C_F * Real.exp (-(κ * z).re) * (q + ‖z‖) ^ (2 * j - 1))
    (g₁ z : ℂ) :
    iteratedDeriv 4 (boundaryLayerGreenSol κ F g₁) z -
      κ ^ 2 * iteratedDeriv 2 (boundaryLayerGreenSol κ F g₁) z = F z := by
  have hκ_ne : κ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hκ (Complex.re_le_norm κ))
  have hq_pos : 0 < q := lt_trans (by positivity) hq
  have hF1 := differentiable_deriv_complex hF_diff
  have hF2 := differentiable_deriv_complex hF1
  let J₄ : ℂ → ℂ := fun w ↦ w * Complex.exp (-κ * w) * boundaryLayerGreenI₄ κ F w
  have hdJ₄ : ∀ w : ℂ, deriv J₄ w = -κ * J₄ w + F w := fun w ↦ (hasDerivAt_J₄_eq hF_diff w).deriv
  have hd2J₄ : ∀ w : ℂ, iteratedDeriv 2 J₄ w = κ ^ 2 * J₄ w - κ * F w + deriv F w := fun w ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hdJ₄,
      (((hasDerivAt_J₄_eq hF_diff w).const_mul (-κ)).fun_add (hF_diff w).hasDerivAt).deriv]; ring
  have hd3J₄ : ∀ w : ℂ, iteratedDeriv 3 J₄ w =
      -κ ^ 3 * J₄ w + κ ^ 2 * F w - κ * deriv F w + deriv (deriv F) w := fun w ↦ by
    rw [iteratedDeriv_succ, funext hd2J₄, ((((hasDerivAt_J₄_eq hF_diff w).const_mul
      (κ ^ 2)).fun_sub ((hF_diff w).hasDerivAt.const_mul κ)).fun_add (hF1 w).hasDerivAt).deriv]
    ring
  have hd4J₄ : ∀ w : ℂ, iteratedDeriv 4 J₄ w = κ ^ 4 * J₄ w - κ ^ 3 * F w +
      κ ^ 2 * deriv F w - κ * deriv (deriv F) w + deriv (deriv (deriv F)) w := fun w ↦ by
    rw [iteratedDeriv_succ, funext hd3J₄, (((((hasDerivAt_J₄_eq hF_diff w).const_mul
      (-κ ^ 3)).fun_add ((hF_diff w).hasDerivAt.const_mul (κ ^ 2))).fun_sub
      ((hF1 w).hasDerivAt.const_mul κ)).fun_add (hF2 w).hasDerivAt).deriv]; ring
  have hdI₂ : ∀ w : ℂ, deriv (boundaryLayerGreenI₂ κ F) w = -κ * boundaryLayerGreenI₁ κ F w :=
    fun w ↦ (hasDerivAt_I₂_eq hκ hCF hq_pos hF_diff hF_bound w).deriv
  have hd2I₂ : ∀ w : ℂ, iteratedDeriv 2 (boundaryLayerGreenI₂ κ F) w = κ ^ 2 * F w := fun w ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hdI₂,
      ((hasDerivAt_I₁_eq hκ hCF hq_pos hF_diff hF_bound w).const_mul (-κ)).deriv]; ring
  have hd3I₂ : ∀ w : ℂ, iteratedDeriv 3 (boundaryLayerGreenI₂ κ F) w = κ ^ 2 * deriv F w :=
    fun w ↦ by rw [iteratedDeriv_succ, funext hd2I₂, ((hF_diff w).hasDerivAt.const_mul _).deriv]
  have hd4I₂ : ∀ w : ℂ, iteratedDeriv 4 (boundaryLayerGreenI₂ κ F) w =
      κ ^ 2 * deriv (deriv F) w := fun w ↦ by
    rw [iteratedDeriv_succ, funext hd3I₂, ((hF1 w).hasDerivAt.const_mul _).deriv]
  have hdI₃ : ∀ w : ℂ, deriv (boundaryLayerGreenI₃ κ F) w =
      κ * boundaryLayerGreenI₃ κ F w - κ * F w :=
    fun w ↦ (hasDerivAt_I₃_eq hκ hCF hq_pos hF_diff hF_bound w).deriv
  have hd2I₃ : ∀ w : ℂ, iteratedDeriv 2 (boundaryLayerGreenI₃ κ F) w =
      κ ^ 2 * boundaryLayerGreenI₃ κ F w - κ ^ 2 * F w - κ * deriv F w := fun w ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hdI₃, (((hasDerivAt_I₃_eq hκ hCF hq_pos
      hF_diff hF_bound w).const_mul κ).fun_sub ((hF_diff w).hasDerivAt.const_mul κ)).deriv]; ring
  have hd3I₃ : ∀ w : ℂ, iteratedDeriv 3 (boundaryLayerGreenI₃ κ F) w =
      κ ^ 3 * boundaryLayerGreenI₃ κ F w - κ ^ 3 * F w - κ ^ 2 * deriv F w -
        κ * deriv (deriv F) w := fun w ↦ by
    rw [iteratedDeriv_succ, funext hd2I₃, ((((hasDerivAt_I₃_eq hκ hCF hq_pos hF_diff hF_bound
      w).const_mul (κ ^ 2)).fun_sub ((hF_diff w).hasDerivAt.const_mul (κ ^ 2))).fun_sub
      ((hF1 w).hasDerivAt.const_mul κ)).deriv]; ring
  have hd4I₃ : ∀ w : ℂ, iteratedDeriv 4 (boundaryLayerGreenI₃ κ F) w =
      κ ^ 4 * boundaryLayerGreenI₃ κ F w - κ ^ 4 * F w - κ ^ 3 * deriv F w -
        κ ^ 2 * deriv (deriv F) w - κ * deriv (deriv (deriv F)) w := fun w ↦ by
    rw [iteratedDeriv_succ, funext hd3I₃, (((((hasDerivAt_I₃_eq hκ hCF hq_pos hF_diff hF_bound
      w).const_mul (κ ^ 3)).fun_sub ((hF_diff w).hasDerivAt.const_mul (κ ^ 3))).fun_sub
      ((hF1 w).hasDerivAt.const_mul (κ ^ 2))).fun_sub ((hF2 w).hasDerivAt.const_mul κ)).deriv]
    ring
  let c₀ : ℂ :=
    boundaryLayerGreenI₁ κ F 0 / κ ^ 4 - boundaryLayerGreenI₃ κ F 0 / (2 * κ ^ 4) - g₁ / κ
  have hdiff_exp : Differentiable ℂ (fun w : ℂ ↦ c₀ * Complex.exp (-κ * w)) :=
    fun w ↦ ((hasDerivAt_exp_neg_mul κ w).const_mul c₀).differentiableAt
  have hdiff_J₄ : Differentiable ℂ (fun w : ℂ ↦ (κ / (2 * κ ^ 4)) * J₄ w) :=
    fun w ↦ ((hasDerivAt_J₄_eq hF_diff w).const_mul _).differentiableAt
  have hdiff_I₂ : Differentiable ℂ (fun w : ℂ ↦ (1 / κ ^ 4) * boundaryLayerGreenI₂ κ F w) :=
    fun w ↦ ((hasDerivAt_I₂_eq hκ hCF hq_pos hF_diff hF_bound w).const_mul _).differentiableAt
  have hdiff_I₃ : Differentiable ℂ (fun w : ℂ ↦ (1 / (2 * κ ^ 4)) * boundaryLayerGreenI₃ κ F w) :=
    fun w ↦ ((hasDerivAt_I₃_eq hκ hCF hq_pos hF_diff hF_bound w).const_mul _).differentiableAt
  have hdiff_12 : Differentiable ℂ (fun w : ℂ ↦
      c₀ * Complex.exp (-κ * w) - (κ / (2 * κ ^ 4)) * J₄ w) := hdiff_exp.sub hdiff_J₄
  have hdiff_123 : Differentiable ℂ (fun w : ℂ ↦
      c₀ * Complex.exp (-κ * w) - (κ / (2 * κ ^ 4)) * J₄ w -
        (1 / κ ^ 4) * boundaryLayerGreenI₂ κ F w) := hdiff_12.sub hdiff_I₂
  have hiter_lin : ∀ n : ℕ,
      iteratedDeriv n (boundaryLayerGreenSol κ F g₁) z =
        c₀ * iteratedDeriv n (fun w : ℂ ↦ Complex.exp (-κ * w)) z -
          (κ / (2 * κ ^ 4)) * iteratedDeriv n J₄ z -
          (1 / κ ^ 4) * iteratedDeriv n (boundaryLayerGreenI₂ κ F) z -
          (1 / (2 * κ ^ 4)) * iteratedDeriv n (boundaryLayerGreenI₃ κ F) z := fun n ↦ by
    rw [show boundaryLayerGreenSol κ F g₁ = fun w : ℂ ↦
        (c₀ * Complex.exp (-κ * w) - (κ / (2 * κ ^ 4)) * J₄ w -
          (1 / κ ^ 4) * boundaryLayerGreenI₂ κ F w) -
          (1 / (2 * κ ^ 4)) * boundaryLayerGreenI₃ κ F w from
        funext fun w ↦ by rw [boundaryLayerGreenSol_def]; dsimp [c₀, J₄]; ring,
      iteratedDeriv_sub_fun hdiff_123 hdiff_I₃, iteratedDeriv_sub_fun hdiff_12 hdiff_I₂,
      iteratedDeriv_sub_fun hdiff_exp hdiff_J₄,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
  rw [hiter_lin 4, hiter_lin 2, iteratedDeriv_exp_neg_mul, iteratedDeriv_exp_neg_mul,
    hd4J₄, hd2J₄, hd4I₂, hd2I₂, hd4I₃, hd2I₃]
  field_simp [hκ_ne]; ring

/-- The Green's function solution satisfies $w'(0) = g_1$. -/
theorem boundaryLayerGreenSol_deriv_zero {j : ℕ} (_hj : 1 ≤ j) {κ : ℂ} (hκ : 0 < κ.re)
    {C_F q : ℝ} (hCF : 0 < C_F) (hq : 4 * (j : ℝ) / ‖κ‖ < q)
    {F : ℂ → ℂ} (hF_diff : Differentiable ℂ F)
    (hF_bound : ∀ z : ℂ, ‖F z‖ ≤ C_F * Real.exp (-(κ * z).re) * (q + ‖z‖) ^ (2 * j - 1))
    (g₁ : ℂ) :
    deriv (boundaryLayerGreenSol κ F g₁) 0 = g₁ := by
  have hκ_ne : κ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hκ (Complex.re_le_norm κ))
  have hq_pos : 0 < q := lt_trans (by positivity) hq
  let c₀ : ℂ :=
    boundaryLayerGreenI₁ κ F 0 / κ ^ 4 - boundaryLayerGreenI₃ κ F 0 / (2 * κ ^ 4) - g₁ / κ
  have hd : HasDerivAt (boundaryLayerGreenSol κ F g₁)
      (c₀ * (-κ * Complex.exp (-κ * 0)) -
        (κ / (2 * κ ^ 4)) * (-κ * (0 * Complex.exp (-κ * 0) * boundaryLayerGreenI₄ κ F 0) + F 0) -
        (-κ * boundaryLayerGreenI₁ κ F 0) / κ ^ 4 -
        (κ * boundaryLayerGreenI₃ κ F 0 - κ * F 0) / (2 * κ ^ 4)) 0 := by
    rw [show boundaryLayerGreenSol κ F g₁ = fun w : ℂ ↦
        c₀ * Complex.exp (-κ * w) -
          (κ / (2 * κ ^ 4)) * (w * Complex.exp (-κ * w) * boundaryLayerGreenI₄ κ F w) -
          boundaryLayerGreenI₂ κ F w / κ ^ 4 -
          boundaryLayerGreenI₃ κ F w / (2 * κ ^ 4) from
        funext fun w ↦ by rw [boundaryLayerGreenSol_def]; dsimp [c₀]; ring]
    exact ((((hasDerivAt_exp_neg_mul κ 0).const_mul c₀).sub
      ((hasDerivAt_J₄_eq hF_diff 0).const_mul (κ / (2 * κ ^ 4)))).sub
      ((hasDerivAt_I₂_eq hκ hCF hq_pos hF_diff hF_bound 0).div_const (κ ^ 4))).sub
      ((hasDerivAt_I₃_eq hκ hCF hq_pos hF_diff hF_bound 0).div_const (2 * κ ^ 4))
  rw [hd.deriv]; simp only [mul_zero, Complex.exp_zero, mul_one, zero_mul, zero_add]
  dsimp [c₀]; field_simp [hκ_ne]; ring

/-! ### Quantitative Bound and Decay at Infinity -/

private theorem sum_geom_half_le (N : ℕ) : ∑ n ∈ Finset.range N, ((1 / 2 : ℝ) ^ n) ≤ 2 := by
  rcases N with _ | N
  · simp
  · have hgeom : ∀ k : ℕ, ∑ n ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ n = 2 - (1 / 2 : ℝ) ^ k := by
      intro k; induction k with
      | zero => norm_num
      | succ k ihk => rw [Finset.sum_range_succ, ihk]; ring
    rw [hgeom N]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]

private theorem sum_arith_geom_half_le (N : ℕ) :
    ∑ n ∈ Finset.range N, ((n + 1 : ℝ) * (1 / 2 : ℝ) ^ n) ≤ 4 := by
  rcases N with _ | N
  · simp
  · have hclosed : ∀ k : ℕ, ∑ n ∈ Finset.range (k + 1), ((n + 1 : ℝ) * (1 / 2 : ℝ) ^ n) =
        4 - (k + 3 : ℝ) * (1 / 2 : ℝ) ^ k := by
      intro k; induction k with
      | zero => norm_num
      | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ (1 / 2 : ℝ) k]; push_cast; ring
    rw [hclosed N]; linarith [show 0 ≤ (N + 3 : ℝ) * (1 / 2 : ℝ) ^ N by positivity]

private theorem integral_sum_range_Ioi {f : ℕ → ℝ → ℝ} (N : ℕ)
    (hf : ∀ n < N, IntegrableOn (f n) (Ioi (0 : ℝ))) :
    ∫ t in Ioi (0 : ℝ), ∑ n ∈ Finset.range N, f n t =
      ∑ n ∈ Finset.range N, ∫ t in Ioi (0 : ℝ), f n t := by
  have hsum_int : ∀ M, (∀ n < M, IntegrableOn (f n) (Ioi (0 : ℝ))) →
      IntegrableOn (fun t ↦ ∑ n ∈ Finset.range M, f n t) (Ioi (0 : ℝ)) := fun M ↦ by
    induction M with
    | zero => intro _; simp
    | succ m ihm =>
      intro hfm; simp_rw [Finset.sum_range_succ]
      exact (ihm fun k hk ↦ hfm k (by omega)).add (hfm m (by omega))
  induction N with
  | zero => simp
  | succ N ih =>
    simp_rw [Finset.sum_range_succ]
    rw [integral_add (hsum_int N fun n hn ↦ hf n (by omega)) (hf N (Nat.lt_succ_self N)),
      ih fun n hn ↦ hf n (by omega)]

private theorem integral_Ioi_pow_mul_exp_neg_mul_pow_le {m k : ℕ} (hk : k ≤ 1) {r Q : ℝ}
    (hr : 0 < r) (hQ_pos : 0 < Q) (hQ : 2 * (m : ℝ) / r ≤ Q)
    {C_k : ℝ} (hsum : ∑ n ∈ Finset.range (m + 1), ((n + 1 : ℝ) ^ k * (1 / 2 : ℝ) ^ n) ≤ C_k) :
    ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-t) * (Q + t / r) ^ m ≤ C_k * Q ^ m := by
  have hexp : ∀ t : ℝ, t ^ k * Real.exp (-t) * (Q + t / r) ^ m =
      ∑ n ∈ Finset.range (m + 1),
        ((m.choose n : ℝ) * Q ^ (m - n) / r ^ n) * (t ^ (n + k) * Real.exp (-t)) := fun t ↦ by
    rw [add_comm Q (t / r), add_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [div_pow, pow_add]; ring
  simp_rw [hexp]
  rw [integral_sum_range_Ioi (m + 1) fun n _ ↦
    (integrableOn_pow_mul_exp_neg_Ioi (n + k)).const_mul _]
  have hterm_le : ∀ n ∈ Finset.range (m + 1),
      (∫ t in Ioi (0 : ℝ),
          ((m.choose n : ℝ) * Q ^ (m - n) / r ^ n) * (t ^ (n + k) * Real.exp (-t))) ≤
        Q ^ m * ((n + 1 : ℝ) ^ k * (1 / 2 : ℝ) ^ n) := by
    intro n hn; rw [Finset.mem_range, Nat.lt_succ_iff] at hn
    rw [integral_const_mul, integral_pow_mul_exp_neg_Ioi]
    have hfact : ((n + k).factorial : ℝ) ≤ (n + 1 : ℝ) ^ k * (n.factorial : ℝ) := by
      exact_mod_cast (by
        rcases k with _ | _ | k
        · simp
        · rw [Nat.factorial_succ]; exact Nat.le_of_eq (by ring)
        · omega : (n + k).factorial ≤ (n + 1) ^ k * n.factorial)
    have hchoose : (m.choose n : ℝ) * (n.factorial : ℝ) ≤ (m : ℝ) ^ n := by
      exact_mod_cast (show m.choose n * n.factorial ≤ m ^ n by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow m n)
    have hQm : Q ^ (m - n) * Q ^ n = Q ^ m := by rw [← pow_add, Nat.sub_add_cancel hn]
    have hratio : (m : ℝ) / (r * Q) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (mul_pos hr hQ_pos) zero_lt_two]; rw [div_le_iff₀ hr] at hQ; linarith
    calc ((m.choose n : ℝ) * Q ^ (m - n) / r ^ n) * ((n + k).factorial : ℝ)
        ≤ ((m.choose n : ℝ) * Q ^ (m - n) / r ^ n) * ((n + 1 : ℝ) ^ k * (n.factorial : ℝ)) := by
          gcongr
      _ ≤ (n + 1 : ℝ) ^ k * ((m : ℝ) ^ n * Q ^ (m - n) / r ^ n) := by
          rw [show ((m.choose n : ℝ) * Q ^ (m - n) / r ^ n) *
            ((n + 1 : ℝ) ^ k * (n.factorial : ℝ)) = (n + 1 : ℝ) ^ k *
            (((m.choose n : ℝ) * (n.factorial : ℝ)) * Q ^ (m - n) / r ^ n) from by ring]
          gcongr
      _ = Q ^ m * ((n + 1 : ℝ) ^ k * ((m : ℝ) / (r * Q)) ^ n) := by
          rw [← hQm, div_pow, mul_pow]; field_simp [hr.ne', hQ_pos.ne']
      _ ≤ Q ^ m * ((n + 1 : ℝ) ^ k * (1 / 2 : ℝ) ^ n) := by gcongr
  calc ∑ n ∈ Finset.range (m + 1),
        ∫ t in Ioi (0 : ℝ), ((m.choose n : ℝ) * Q ^ (m - n) / r ^ n) * (t ^ (n + k) * Real.exp (-t))
      ≤ Q ^ m * ∑ n ∈ Finset.range (m + 1), ((n + 1 : ℝ) ^ k * (1 / 2 : ℝ) ^ n) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_le
    _ ≤ C_k * Q ^ m := by rw [mul_comm C_k]; gcongr

private theorem integral_Ioi_weight_mul_F_le {j : ℕ} {κ : ℂ} (hκ : 0 < κ.re) {C_F q : ℝ}
    (hCF : 0 < C_F) (hq : 0 < q) {F : ℂ → ℂ}
    (hF_bound : ∀ z : ℂ, ‖F z‖ ≤ C_F * Real.exp (-(κ * z).re) * (q + ‖z‖) ^ (2 * j - 1))
    {w : ℝ → ℂ} {k : ℕ} (hw_le : ∀ t : ℝ, 0 ≤ t → ‖w t‖ ≤ t ^ k) (z : ℂ) :
    ‖∫ t in Ioi (0 : ℝ), w t * F (z + (t : ℂ) / κ)‖ ≤
      C_F * Real.exp (-(κ * z).re) *
        ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-t) * (q + ‖z‖ + t / ‖κ‖) ^ (2 * j - 1) := by
  have hκ_norm : 0 < ‖κ‖ := lt_of_lt_of_le hκ (Complex.re_le_norm κ)
  have hκ_ne : κ ≠ 0 := norm_pos_iff.mp hκ_norm
  have hdom : IntegrableOn (fun t : ℝ ↦ (C_F * Real.exp (-(κ * z).re)) *
      (t ^ k * Real.exp (-t) * (q + ‖z‖ + t / ‖κ‖) ^ (2 * j - 1))) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_neg_mul_pow_shift_Ioi (by positivity) hκ_norm (2 * j - 1) k).const_mul _
  calc ‖∫ t in Ioi (0 : ℝ), w t * F (z + (t : ℂ) / κ)‖
      ≤ ∫ t in Ioi (0 : ℝ), (C_F * Real.exp (-(κ * z).re)) *
          (t ^ k * Real.exp (-t) * (q + ‖z‖ + t / ‖κ‖) ^ (2 * j - 1)) := by
        refine norm_integral_le_of_norm_le hdom ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [norm_mul]
        exact (mul_le_mul (hw_le t ht.out.le)
          (norm_F_shift_le hκ_ne hCF hq hF_bound z ht.out.le)
          (norm_nonneg _) (pow_nonneg ht.out.le k)).trans_eq (by ring)
    _ = C_F * Real.exp (-(κ * z).re) *
          ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-t) * (q + ‖z‖ + t / ‖κ‖) ^ (2 * j - 1) :=
        integral_const_mul _ _

/-- Explicit exponential-polynomial bound on `boundaryLayerGreenSol` with constant
`max (9 / (2 * ‖κ‖ ^ 3)) 1` depending only on $\kappa$ (independent of $j, C_F, q, g_1, F$). -/
theorem boundaryLayerGreenSol_norm_le {j : ℕ} (hj : 1 ≤ j) {κ : ℂ} (hκ : 0 < κ.re)
    {C_F q : ℝ} (hCF : 0 < C_F) (hq : 4 * (j : ℝ) / ‖κ‖ < q)
    {F : ℂ → ℂ}
    (hF_bound : ∀ z : ℂ, ‖F z‖ ≤ C_F * Real.exp (-(κ * z).re) * (q + ‖z‖) ^ (2 * j - 1))
    (g₁ z : ℂ) :
    ‖boundaryLayerGreenSol κ F g₁ z‖ ≤
      max (9 / (2 * ‖κ‖ ^ 3)) 1 *
        (C_F / (2 * (j : ℝ)) * (q + ‖z‖) ^ (2 * j) + ‖g₁‖ / ‖κ‖) * Real.exp (-(κ * z).re) := by
  have hκ_norm : 0 < ‖κ‖ := lt_of_lt_of_le hκ (Complex.re_le_norm κ)
  have hq_pos : 0 < q := lt_trans (by positivity) hq
  have h2j_sub : (2 * j - 1) + 1 = 2 * j := by omega
  have h2jm_le : 2 * ((2 * j - 1 : ℕ) : ℝ) ≤ 4 * (j : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; linarith
  let Q := q + ‖z‖
  have hQ_gt : 4 * (j : ℝ) / ‖κ‖ < Q := by dsimp [Q]; linarith [norm_nonneg z]
  have hQ_pos : 0 < Q := by dsimp [Q]; linarith [norm_nonneg z]
  have hQ_m : 2 * ((2 * j - 1 : ℕ) : ℝ) / ‖κ‖ ≤ Q :=
    (div_le_div_of_nonneg_right h2jm_le hκ_norm.le).trans hQ_gt.le
  have hQ_pow : Q ^ (2 * j - 1) ≤ (‖κ‖ / 2) * (Q ^ (2 * j) / (2 * (j : ℝ))) := by
    have h4j : 4 * (j : ℝ) ≤ ‖κ‖ * Q := by
      have := (div_le_iff₀ hκ_norm).mp hQ_gt.le; linarith [mul_comm Q ‖κ‖]
    have h1 : 1 ≤ (‖κ‖ / 2) * (Q / (2 * (j : ℝ))) := by
      rw [div_mul_div_comm, one_le_div (by positivity)]; linarith
    have hmul : Q ^ (2 * j) = Q * Q ^ (2 * j - 1) := by conv_lhs => rw [← h2j_sub, pow_succ']
    calc Q ^ (2 * j - 1) ≤ ((‖κ‖ / 2) * (Q / (2 * (j : ℝ)))) * Q ^ (2 * j - 1) := by
          simpa using mul_le_mul_of_nonneg_right h1 (pow_nonneg hQ_pos.le _)
      _ = (‖κ‖ / 2) * (Q ^ (2 * j) / (2 * (j : ℝ))) := by rw [hmul]; ring
  have hIz_bound : ∀ {w : ℝ → ℂ} {k : ℕ} {Ck : ℝ}, k ≤ 1 →
      (∀ t : ℝ, 0 ≤ t → ‖w t‖ ≤ t ^ k) →
      ∑ n ∈ Finset.range (2 * j), ((n + 1 : ℝ) ^ k * (1 / 2 : ℝ) ^ n) ≤ Ck →
      ‖∫ t in Ioi (0 : ℝ), w t * F (z + (t : ℂ) / κ)‖ ≤
        (Ck / 2) * C_F * ‖κ‖ * (Q ^ (2 * j) / (2 * (j : ℝ))) * Real.exp (-(κ * z).re) := by
    intro w k Ck hk hw hsum
    have h1 := integral_Ioi_weight_mul_F_le hκ hCF hq_pos hF_bound hw z
    have h2 := integral_Ioi_pow_mul_exp_neg_mul_pow_le (m := 2 * j - 1) hk hκ_norm hQ_pos hQ_m
      (C_k := Ck) (by rw [h2j_sub]; exact hsum)
    have hCk_nn : 0 ≤ Ck := le_trans (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum
    calc _ ≤ C_F * Real.exp (-(κ * z).re) * (Ck * Q ^ (2 * j - 1)) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ ≤ (Ck / 2) * C_F * ‖κ‖ * (Q ^ (2 * j) / (2 * (j : ℝ))) * Real.exp (-(κ * z).re) := by
          have : C_F * Real.exp (-(κ * z).re) * (Ck * Q ^ (2 * j - 1)) ≤
            C_F * Real.exp (-(κ * z).re) * (Ck * ((‖κ‖ / 2) * (Q ^ (2 * j) / (2 * (j : ℝ))))) :=
            by gcongr
          exact this.trans_eq (by ring)
  have hI₀_bound : ∀ {w : ℝ → ℂ}, (∀ t : ℝ, 0 ≤ t → ‖w t‖ ≤ t ^ 0) →
      ‖∫ t in Ioi (0 : ℝ), w t * F (0 + (t : ℂ) / κ)‖ ≤
        C_F * ‖κ‖ * (Q ^ (2 * j) / (2 * (j : ℝ))) := by
    intro w hw
    have h1 := integral_Ioi_weight_mul_F_le hκ hCF hq_pos hF_bound (k := 0) hw 0
    simp only [norm_zero, add_zero, mul_zero, Complex.zero_re, neg_zero, Real.exp_zero,
      mul_one] at h1
    have h2 := integral_Ioi_pow_mul_exp_neg_mul_pow_le (m := 2 * j - 1) (k := 0) zero_le_one
      hκ_norm hq_pos ((div_le_div_of_nonneg_right h2jm_le hκ_norm.le).trans hq.le) (C_k := 2)
      (by rw [h2j_sub]; simpa using sum_geom_half_le (2 * j))
    have hq_le : q ≤ Q := by dsimp [Q]; linarith [norm_nonneg z]
    calc _ ≤ C_F * (2 * Q ^ (2 * j - 1)) :=
          h1.trans ((mul_le_mul_of_nonneg_left h2 hCF.le).trans (by gcongr))
      _ ≤ C_F * ‖κ‖ * (Q ^ (2 * j) / (2 * (j : ℝ))) := by nlinarith
  have hI₁_0 : ‖boundaryLayerGreenI₁ κ F 0‖ ≤ C_F * ‖κ‖ * (Q ^ (2 * j) / (2 * (j : ℝ))) := by
    simpa [boundaryLayerGreenI₁_def] using hI₀_bound (w := fun _ : ℝ ↦ (1 : ℂ)) (fun _ _ ↦ by simp)
  have hI₃_0 : ‖boundaryLayerGreenI₃ κ F 0‖ ≤ C_F * ‖κ‖ * (Q ^ (2 * j) / (2 * (j : ℝ))) := by
    simpa [boundaryLayerGreenI₃_def] using hI₀_bound norm_exp_neg_ofReal_le
  have hI₂_z : ‖boundaryLayerGreenI₂ κ F z‖ ≤
      2 * C_F * ‖κ‖ * (Q ^ (2 * j) / (2 * (j : ℝ))) * Real.exp (-(κ * z).re) := by
    rw [boundaryLayerGreenI₂_def]
    simpa [show (4 : ℝ) / 2 = 2 by norm_num] using hIz_bound (w := fun t : ℝ ↦ (t : ℂ))
      (k := 1) (Ck := 4) le_rfl (fun t ht ↦ by simp [Real.norm_of_nonneg ht])
      (by simpa using sum_arith_geom_half_le (2 * j))
  have hI₃_z : ‖boundaryLayerGreenI₃ κ F z‖ ≤
      C_F * ‖κ‖ * (Q ^ (2 * j) / (2 * (j : ℝ))) * Real.exp (-(κ * z).re) := by
    rw [boundaryLayerGreenI₃_def]
    simpa using hIz_bound (k := 0) (Ck := 2) zero_le_one norm_exp_neg_ofReal_le
      (by simpa using sum_geom_half_le (2 * j))
  have hI₄_z : ‖z‖ * ‖boundaryLayerGreenI₄ κ F z‖ ≤ C_F * (Q ^ (2 * j) / (2 * (j : ℝ))) := by
    rw [boundaryLayerGreenI₄_def]
    have hint_dom : IntervalIntegrable
        (fun s : ℝ ↦ C_F * (‖z‖ * (q + s * ‖z‖) ^ (2 * j - 1))) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    have hftc_I₄ := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ ↦ C_F * ((q + s * ‖z‖) ^ (2 * j) / (2 * (j : ℝ))))
      (f' := fun s : ℝ ↦ C_F * (‖z‖ * (q + s * ‖z‖) ^ (2 * j - 1))) (a := (0 : ℝ)) (b := 1)
      (fun s _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ q + t * ‖z‖) ‖z‖ s := by
          simpa using ((hasDerivAt_id s).mul_const ‖z‖).const_add q
        convert ((h1.pow (2 * j)).div_const (2 * (j : ℝ))).const_mul C_F using 1
        have hj_ne : (2 * (j : ℝ)) ≠ 0 := by positivity
        push_cast; field_simp [hj_ne]) hint_dom
    calc ‖z‖ * ‖∫ s in (0 : ℝ)..1, Complex.exp ((s : ℂ) * κ * z) * F ((s : ℂ) * z)‖
        = ‖∫ s in (0 : ℝ)..1, (‖z‖ : ℂ) * (Complex.exp ((s : ℂ) * κ * z) * F ((s : ℂ) * z))‖ := by
          rw [intervalIntegral.integral_const_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg z)]
      _ ≤ ∫ s in (0 : ℝ)..1, C_F * (‖z‖ * (q + s * ‖z‖) ^ (2 * j - 1)) := by
          refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
            (Filter.Eventually.of_forall fun s hs ↦ ?_) hint_dom
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z), norm_mul,
            Complex.norm_exp, show ((s : ℂ) * κ * z).re = s * (κ * z).re by simp [mul_assoc]]
          have hFs := hF_bound ((s : ℂ) * z)
          have hre2 : -(κ * ((s : ℂ) * z)).re = -s * (κ * z).re := by
            rw [show κ * ((s : ℂ) * z) = (s : ℂ) * (κ * z) by ring]; simp
          have hnorm_sz : ‖(s : ℂ) * z‖ = s * ‖z‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
          have hmul := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hFs (Real.exp_nonneg (s * (κ * z).re))) (norm_nonneg z)
          rw [hre2, hnorm_sz] at hmul
          calc ‖z‖ * (Real.exp (s * (κ * z).re) * ‖F ((s : ℂ) * z)‖)
              ≤ C_F * (‖z‖ * (q + s * ‖z‖) ^ (2 * j - 1)) *
                  (Real.exp (s * (κ * z).re) * Real.exp (-s * (κ * z).re)) :=
                hmul.trans_eq (by ring)
            _ = C_F * (‖z‖ * (q + s * ‖z‖) ^ (2 * j - 1)) := by rw [← Real.exp_add]; simp
      _ = C_F * ((Q ^ (2 * j) - q ^ (2 * j)) / (2 * (j : ℝ))) := by
          rw [hftc_I₄]; dsimp [Q]; simp only [one_mul, zero_mul, add_zero]; ring
      _ ≤ C_F * (Q ^ (2 * j) / (2 * (j : ℝ))) := by gcongr; linarith [pow_nonneg hq_pos.le (2 * j)]
  have hexp_norm : ‖Complex.exp (-κ * z)‖ = Real.exp (-(κ * z).re) := by rw [Complex.norm_exp]; simp
  rw [boundaryLayerGreenSol_def]
  have ht1 : ‖(boundaryLayerGreenI₁ κ F 0 / κ ^ 4 - boundaryLayerGreenI₃ κ F 0 / (2 * κ ^ 4) -
      g₁ / κ) * Complex.exp (-κ * z)‖ ≤ ((3 / (2 * ‖κ‖ ^ 3)) *
      (C_F / (2 * (j : ℝ)) * Q ^ (2 * j)) + ‖g₁‖ / ‖κ‖) * Real.exp (-(κ * z).re) := by
    rw [norm_mul, hexp_norm]; gcongr
    have hsub : ‖boundaryLayerGreenI₁ κ F 0 / κ ^ 4 - boundaryLayerGreenI₃ κ F 0 / (2 * κ ^ 4) -
        g₁ / κ‖ ≤ ‖boundaryLayerGreenI₁ κ F 0‖ / ‖κ‖ ^ 4 +
        ‖boundaryLayerGreenI₃ κ F 0‖ / (2 * ‖κ‖ ^ 4) + ‖g₁‖ / ‖κ‖ := by
      have htri1 := norm_sub_le (boundaryLayerGreenI₁ κ F 0 / κ ^ 4 -
        boundaryLayerGreenI₃ κ F 0 / (2 * κ ^ 4)) (g₁ / κ)
      have htri2 := norm_sub_le (boundaryLayerGreenI₁ κ F 0 / κ ^ 4)
        (boundaryLayerGreenI₃ κ F 0 / (2 * κ ^ 4))
      rw [norm_div] at htri1
      rw [norm_div, norm_pow, norm_div, norm_mul, Complex.norm_ofNat, norm_pow] at htri2
      linarith
    calc _ ≤ (C_F * ‖κ‖ * (Q ^ (2 * j) / (2 * (j : ℝ)))) / ‖κ‖ ^ 4 +
            (C_F * ‖κ‖ * (Q ^ (2 * j) / (2 * (j : ℝ)))) / (2 * ‖κ‖ ^ 4) + ‖g₁‖ / ‖κ‖ := by
          exact hsub.trans (by gcongr)
      _ = (3 / (2 * ‖κ‖ ^ 3)) * (C_F / (2 * (j : ℝ)) * Q ^ (2 * j)) + ‖g₁‖ / ‖κ‖ := by
          field_simp [hκ_norm.ne']; ring
  have ht2 : ‖(κ * z * Complex.exp (-κ * z) / (2 * κ ^ 4)) * boundaryLayerGreenI₄ κ F z‖ ≤
      (1 / (2 * ‖κ‖ ^ 3)) * (C_F / (2 * (j : ℝ)) * Q ^ (2 * j)) * Real.exp (-(κ * z).re) := by
    have hmul := mul_le_mul_of_nonneg_left hI₄_z
      (by positivity : 0 ≤ ‖κ‖ * Real.exp (-(κ * z).re) / (2 * ‖κ‖ ^ 4))
    rw [norm_mul, norm_div, norm_mul, norm_mul, hexp_norm, norm_mul, Complex.norm_ofNat, norm_pow]
    calc _ = (‖κ‖ * Real.exp (-(κ * z).re) / (2 * ‖κ‖ ^ 4)) *
            (‖z‖ * ‖boundaryLayerGreenI₄ κ F z‖) := by ring
      _ ≤ _ := hmul.trans_eq (by field_simp [hκ_norm.ne'])
  have ht3 : ‖boundaryLayerGreenI₂ κ F z / κ ^ 4‖ ≤
      (2 / ‖κ‖ ^ 3) * (C_F / (2 * (j : ℝ)) * Q ^ (2 * j)) * Real.exp (-(κ * z).re) := by
    rw [norm_div, norm_pow]
    exact (div_le_div_of_nonneg_right hI₂_z (by positivity)).trans_eq (by field_simp [hκ_norm.ne'])
  have ht4 : ‖boundaryLayerGreenI₃ κ F z / (2 * κ ^ 4)‖ ≤
      (1 / (2 * ‖κ‖ ^ 3)) * (C_F / (2 * (j : ℝ)) * Q ^ (2 * j)) * Real.exp (-(κ * z).re) := by
    rw [norm_div, norm_mul, Complex.norm_ofNat, norm_pow]
    exact (div_le_div_of_nonneg_right hI₃_z (by positivity)).trans_eq (by field_simp [hκ_norm.ne'])
  have hmax : ((9 / (2 * ‖κ‖ ^ 3)) * (C_F / (2 * (j : ℝ)) * Q ^ (2 * j)) + ‖g₁‖ / ‖κ‖) *
      Real.exp (-(κ * z).re) ≤ max (9 / (2 * ‖κ‖ ^ 3)) 1 *
      (C_F / (2 * (j : ℝ)) * Q ^ (2 * j) + ‖g₁‖ / ‖κ‖) * Real.exp (-(κ * z).re) := by
    have hA : 0 ≤ C_F / (2 * (j : ℝ)) * Q ^ (2 * j) := by positivity
    have hB : 0 ≤ ‖g₁‖ / ‖κ‖ := by positivity
    gcongr; nlinarith [le_max_left (9 / (2 * ‖κ‖ ^ 3)) 1, le_max_right (9 / (2 * ‖κ‖ ^ 3)) 1]
  have htri : ∀ a b c d : ℂ, ‖a - b - c - d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := fun a b c d ↦ by
    linarith [norm_sub_le (a - b - c) d, norm_sub_le (a - b) c, norm_sub_le a b]
  exact (htri _ _ _ _).trans (((add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4).trans_eq
    (by ring)).trans hmax)

/-- Quantitative exponential-polynomial bound on `boundaryLayerGreenSol` with constant $C > 0$
depending only on $\kappa$ (independent of $j, C_F, q, g_1, F$). -/
theorem boundaryLayerGreenSol_bound {j : ℕ} (hj : 1 ≤ j) {κ : ℂ} (hκ : 0 < κ.re)
    {C_F q : ℝ} (hCF : 0 < C_F) (hq : 4 * (j : ℝ) / ‖κ‖ < q)
    {F : ℂ → ℂ}
    (hF_bound : ∀ z : ℂ, ‖F z‖ ≤ C_F * Real.exp (-(κ * z).re) * (q + ‖z‖) ^ (2 * j - 1))
    (g₁ : ℂ) :
    ∃ C > 0, ∀ z : ℂ,
      ‖boundaryLayerGreenSol κ F g₁ z‖ ≤
        C * (C_F / (2 * (j : ℝ)) * (q + ‖z‖) ^ (2 * j) + ‖g₁‖ / ‖κ‖) * Real.exp (-(κ * z).re) :=
  ⟨max (9 / (2 * ‖κ‖ ^ 3)) 1, by positivity, fun z ↦
    boundaryLayerGreenSol_norm_le hj hκ hCF hq hF_bound g₁ z⟩

/-- Decay $\lim_{x \to \infty} w(x) = 0$ along the positive real axis. -/
theorem boundaryLayerGreenSol_tendsto {j : ℕ} (hj : 1 ≤ j) {κ : ℂ} (hκ : 0 < κ.re)
    {C_F q : ℝ} (hCF : 0 < C_F) (hq : 4 * (j : ℝ) / ‖κ‖ < q)
    {F : ℂ → ℂ}
    (hF_bound : ∀ z : ℂ, ‖F z‖ ≤ C_F * Real.exp (-(κ * z).re) * (q + ‖z‖) ^ (2 * j - 1))
    (g₁ : ℂ) :
    Tendsto (fun x : ℝ ↦ boundaryLayerGreenSol κ F g₁ x) atTop (nhds 0) := by
  obtain ⟨C, hC, hbound⟩ := boundaryLayerGreenSol_bound hj hκ hCF hq hF_bound g₁
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hκ_norm : 0 < ‖κ‖ := lt_of_lt_of_le hκ (Complex.re_le_norm κ)
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
  have hq_pos : 0 < q := lt_trans (by positivity : (0 : ℝ) < 4 * (j : ℝ) / ‖κ‖) hq
  let m := 2 * j
  let dom : ℝ → ℝ := fun x ↦
    (C * (C_F / (2 * (j : ℝ))) * (2 : ℝ) ^ m * q ^ m) * Real.exp (-κ.re * x) +
      (C * (C_F / (2 * (j : ℝ))) * ((2 : ℝ) ^ m / κ.re ^ m)) *
        ((κ.re * x) ^ m * Real.exp (-(κ.re * x))) +
      (C * (‖g₁‖ / ‖κ‖)) * Real.exp (-κ.re * x)
  have ht_mid : Tendsto (fun x : ℝ ↦
      (C * (C_F / (2 * (j : ℝ))) * ((2 : ℝ) ^ m / κ.re ^ m)) *
        ((κ.re * x) ^ m * Real.exp (-(κ.re * x)))) atTop (nhds 0) := by
    simpa using Tendsto.const_mul (C * (C_F / (2 * (j : ℝ))) * ((2 : ℝ) ^ m / κ.re ^ m))
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
        (Tendsto.const_mul_atTop hκ tendsto_id))
  have hdom0 : Tendsto dom atTop (nhds 0) := by
    simpa [dom] using ((tendsto_const_mul_exp_neg_mul_atTop hκ _).add ht_mid).add
      (tendsto_const_mul_exp_neg_mul_atTop hκ _)
  refine squeeze_zero_norm' ?_ hdom0
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x hx
  rw [norm_norm]
  have hb := hbound (x : ℂ)
  rw [show -(κ * (x : ℂ)).re = -κ.re * x by simp [neg_mul],
    show ‖(x : ℂ)‖ = x by rw [Complex.norm_real, Real.norm_of_nonneg hx.out.le]] at hb
  have hpow := pow_add_le_two_pow_mul hq_pos.le hx.out.le m
  calc ‖boundaryLayerGreenSol κ F g₁ x‖
      ≤ C * (C_F / (2 * (j : ℝ)) * ((2 : ℝ) ^ m * (q ^ m + x ^ m)) + ‖g₁‖ / ‖κ‖) *
          Real.exp (-κ.re * x) := by
        have := (Real.exp_pos (-κ.re * x)).le; have := hC.le
        have : 0 ≤ C_F / (2 * (j : ℝ)) := div_nonneg hCF.le (mul_nonneg zero_le_two hj_pos.le)
        exact hb.trans (by gcongr)
    _ = dom x := by dsimp [dom]; have := hκ.ne'; field_simp [this]; ring

end

end Papers.arxiv_2311_06849
