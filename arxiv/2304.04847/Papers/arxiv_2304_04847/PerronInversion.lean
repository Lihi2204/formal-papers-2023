module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Barker, "Existence of Traveling in
   a Nicholson Blowfies Model with Delayed Diffusion Term", arXiv:2304.04847,
   https://arxiv.org/abs/2304.04847v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04847.Defs
public import Papers.arxiv_2304_04847.CharacteristicRoots
public import Papers.arxiv_2304_04847.GreenZero
public import Papers.arxiv_2304_04847.GreenBounds
public import Papers.arxiv_2304_04847.GreenPositivity
public import Papers.arxiv_2304_04847.GreenFunction

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Perron Integral Operator, Forward ODE Inversion, and Weak Integration by Parts

Formalizes the delayed Perron convolution operator Eq. `(Solution)` from `arXiv:2304.04847`:
$$
F(\phi)(t) = \int_{-\infty}^\infty G(t - s, r_1)\,H(\phi(s))\,ds
$$
under standard Lean axioms, establishing:

1. Exponential-decay convolution regularity (`continuous_conv_of_exp_decay`,
   `hasDerivAt_conv_of_exp_decay`, `integral_conv_mul_deriv_of_exp_decay`,
   `integral_conv_mul_weakSecondDeriv_of_exp_decay`).
2. `perronOp`: continuity, boundedness, and monotonicity for nonnegative kernels.
3. `perronOp_isBC2_and_ode`: for bounded continuous `h`, `u = perronOp c d r₁ h` lies in
   `IsBC2` and solves `u''(t) - c u'(t + r₁) - d u(t + r₁) = -h(t)`.
4. `perronOp_ibp_identity`: for `HasWeakSecondDeriv ψ ψ''`,
   `perronOp c d r₁ (fun s ↦ -ψ'' s + c deriv ψ (s + r₁) + d ψ (s + r₁)) t = ψ t`.
5. `integral_greenKernel` (`∫ u, greenKernel c d r₁ u = d⁻¹`) and uniqueness of bounded `BC²`
   solutions to the linear delayed equation.

## Source correspondence

- Eq. `(Solution)` and Perron theorem conclusions: `main.tex`,
  Section 3, lines 228–233.
-/

namespace Papers.arxiv_2304_04847

open Filter MeasureTheory Metric Set
open scoped Topology Interval

public section

/-- Delayed Perron convolution operator `(G(·, r₁) * h)(t) = ∫ s, G(t - s, r₁) h(s) ds`. -/
noncomputable def perronOp (c d r₁ : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s : ℝ, greenKernel c d r₁ (t - s) * h s

theorem perronOp_def (c d r₁ : ℝ) (h : ℝ → ℝ) :
    perronOp c d r₁ h = fun t : ℝ ↦ ∫ s : ℝ, greenKernel c d r₁ (t - s) * h s := by rfl

@[simp]
theorem perronOp_apply (c d r₁ : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    perronOp c d r₁ h t = ∫ s : ℝ, greenKernel c d r₁ (t - s) * h s := by rfl

/-! ### 1. General Convolution and IBP Lemmas for Exponentially Decaying Kernels -/

private lemma integrable_exp_neg_mul_abs_sub (t : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun s : ℝ ↦ Real.exp (-σ * |t - s|)) volume := by
  refine integrable_of_exp_decay (K := Real.exp (σ * |t|)) hσ
    (by fun_prop : Continuous fun s : ℝ ↦
      Real.exp (-σ * |t - s|)).aestronglyMeasurable fun s ↦ ?_
  rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have htri : |s| ≤ |t - s| + |t| := by
    calc |s| = |t - (t - s)| := by ring_nf
      _ ≤ |t| + |t - s| := abs_sub _ _
      _ = |t - s| + |t| := add_comm _ _
  nlinarith

private lemma integrable_conv_of_exp_decay {k h : ℝ → ℝ} {σ K M : ℝ}
    (hσ : 0 < σ) (hk_cont : Continuous k) (hk_dec : ∀ u : ℝ, |k u| ≤ K * Real.exp (-σ * |u|))
    (hm : AEStronglyMeasurable h volume) (hM : ∀ᵐ s ∂volume, |h s| ≤ M) (t : ℝ) :
    Integrable (fun s : ℝ ↦ k (t - s) * h s) volume := by
  have hk_shift : Integrable (fun s : ℝ ↦ k (t - s)) volume := by
    have hk_int : Integrable k volume :=
      integrable_of_exp_decay hσ hk_cont.aestronglyMeasurable hk_dec
    simpa [sub_eq_add_neg] using (hk_int.comp_add_left t).comp_neg
  have hae : AEStronglyMeasurable (fun s : ℝ ↦ k (t - s) * h s) volume :=
    hk_shift.aestronglyMeasurable.mul hm
  refine (hk_shift.norm.const_mul (max M 0)).mono' hae ?_
  filter_upwards [hM] with s hs
  rw [Real.norm_eq_abs, abs_mul, mul_comm (max M 0)]
  exact mul_le_mul_of_nonneg_left (hs.trans (le_max_left M 0)) (abs_nonneg _)

private lemma abs_conv_le_of_integrable {k h : ℝ → ℝ} (hk_int : Integrable k volume)
    {M : ℝ} (hM : ∀ᵐ s ∂volume, |h s| ≤ M) (t : ℝ) :
    |∫ s : ℝ, k (t - s) * h s| ≤ max M 0 * ∫ u : ℝ, |k u| := by
  have hk_shift : Integrable (fun s : ℝ ↦ k (t - s)) volume := by
    simpa [sub_eq_add_neg] using (hk_int.comp_add_left t).comp_neg
  calc |∫ s : ℝ, k (t - s) * h s|
      = ‖∫ s : ℝ, k (t - s) * h s‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ s : ℝ, ‖k (t - s) * h s‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ s : ℝ, max M 0 * |k (t - s)| := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hk_shift.norm.const_mul (max M 0)) ?_
        filter_upwards [hM] with s hs
        rw [Real.norm_eq_abs, abs_mul, mul_comm (max M 0)]
        exact mul_le_mul_of_nonneg_left (hs.trans (le_max_left M 0)) (abs_nonneg _)
    _ = max M 0 * ∫ u : ℝ, |k u| := by
        rw [integral_const_mul]
        congr 1
        simpa [Real.norm_eq_abs] using integral_sub_left_eq_self (fun u : ℝ ↦ |k u|) volume t

private lemma continuous_conv_of_exp_decay {k h : ℝ → ℝ} {σ K M : ℝ}
    (hσ : 0 < σ) (hk_cont : Continuous k) (hk_dec : ∀ u : ℝ, |k u| ≤ K * Real.exp (-σ * |u|))
    (hm : AEStronglyMeasurable h volume) (hM : ∀ᵐ s ∂volume, |h s| ≤ M) :
    Continuous (fun t : ℝ ↦ ∫ s : ℝ, k (t - s) * h s) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have hcont_on : ContinuousOn (fun t : ℝ ↦ ∫ s : ℝ, k (t - s) * h s) (Icc (t₀ - 1) (t₀ + 1)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_of_dominated
      (bound := fun s : ℝ ↦ (max K 0 * Real.exp σ * max M 0) * Real.exp (-σ * |t₀ - s|))
      ?_ ?_ ((integrable_exp_neg_mul_abs_sub t₀ hσ).const_mul _) ?_
    · intro x
      exact ((hk_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul hm
    · intro x
      filter_upwards [hM] with s hs
      have hxt : |t₀ - s| ≤ |x.1 - s| + 1 := by
        have h1 : |t₀ - x.1| ≤ 1 := abs_le.mpr ⟨by linarith [x.2.2], by linarith [x.2.1]⟩
        calc |t₀ - s| = |(t₀ - x.1) + (x.1 - s)| := by ring_nf
          _ ≤ |t₀ - x.1| + |x.1 - s| := abs_add_le _ _
          _ ≤ |x.1 - s| + 1 := by linarith
      have hexp_le : Real.exp (-σ * |x.1 - s|) ≤ Real.exp σ * Real.exp (-σ * |t₀ - s|) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      rw [Real.norm_eq_abs, abs_mul]
      calc |k (x.1 - s)| * |h s|
          ≤ (max K 0 * Real.exp (-σ * |x.1 - s|)) * max M 0 :=
            mul_le_mul ((hk_dec _).trans (mul_le_mul_of_nonneg_right (le_max_left K 0)
              (Real.exp_pos _).le)) (hs.trans (le_max_left M 0)) (abs_nonneg _) (by positivity)
        _ ≤ (max K 0 * (Real.exp σ * Real.exp (-σ * |t₀ - s|))) * max M 0 := by gcongr
        _ = (max K 0 * Real.exp σ * max M 0) * Real.exp (-σ * |t₀ - s|) := by ring
    · exact Eventually.of_forall fun s ↦
        (hk_cont.comp (continuous_subtype_val.sub continuous_const)).mul continuous_const
  exact hcont_on.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

private lemma hasDerivAt_conv_of_exp_decay {k k' h : ℝ → ℝ} {σ K σ' K' M : ℝ}
    (hσ : 0 < σ) (hσ' : 0 < σ')
    (hk_cont : Continuous k) (hk'_cont : Continuous k')
    (hk_deriv : ∀ u : ℝ, HasDerivAt k (k' u) u)
    (hk_dec : ∀ u : ℝ, |k u| ≤ K * Real.exp (-σ * |u|))
    (hk'_dec : ∀ u : ℝ, |k' u| ≤ K' * Real.exp (-σ' * |u|))
    (hm : AEStronglyMeasurable h volume) (hM : ∀ᵐ s ∂volume, |h s| ≤ M) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ∫ s : ℝ, k (x - s) * h s)
      (∫ s : ℝ, k' (t - s) * h s) t := by
  set F : ℝ → ℝ → ℝ := fun x s ↦ k (x - s) * h s
  set F' : ℝ → ℝ → ℝ := fun x s ↦ k' (x - s) * h s
  set C_bd : ℝ := max K' 0 * Real.exp σ' * max M 0
  have hF_meas : ∀ᶠ x in 𝓝 t, AEStronglyMeasurable (F x) volume :=
    Eventually.of_forall fun x ↦
      ((hk_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul hm
  have hF_int : Integrable (F t) volume :=
    integrable_conv_of_exp_decay hσ hk_cont hk_dec hm hM t
  have hF'_meas : AEStronglyMeasurable (F' t) volume :=
    ((hk'_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul hm
  have h_bound : ∀ᵐ s ∂volume, ∀ x ∈ ball t 1,
      ‖F' x s‖ ≤ C_bd * Real.exp (-σ' * |t - s|) := by
    filter_upwards [hM] with s hs x hx
    rw [mem_ball, Real.dist_eq] at hx
    have hxt : |t - s| ≤ |x - s| + 1 := by
      calc |t - s| = |-(x - t) + (x - s)| := by ring_nf
        _ ≤ |-(x - t)| + |x - s| := abs_add_le _ _
        _ ≤ |x - s| + 1 := by rw [abs_neg]; linarith [hx.le]
    have hexp_le : Real.exp (-σ' * |x - s|) ≤ Real.exp σ' * Real.exp (-σ' * |t - s|) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    rw [Real.norm_eq_abs, abs_mul]
    calc |k' (x - s)| * |h s|
        ≤ (max K' 0 * Real.exp (-σ' * |x - s|)) * max M 0 :=
          mul_le_mul ((hk'_dec _).trans (mul_le_mul_of_nonneg_right (le_max_left K' 0)
            (Real.exp_pos _).le)) (hs.trans (le_max_left M 0)) (abs_nonneg _) (by positivity)
      _ ≤ (max K' 0 * (Real.exp σ' * Real.exp (-σ' * |t - s|))) * max M 0 := by gcongr
      _ = C_bd * Real.exp (-σ' * |t - s|) := by dsimp [C_bd]; ring
  have h_diff : ∀ᵐ s ∂volume, ∀ x ∈ ball t 1, HasDerivAt (F · s) (F' x s) x :=
    Eventually.of_forall fun s x _ ↦
      ((hk_deriv (x - s)).comp x ((hasDerivAt_id x).sub_const s)).congr_deriv (by simp) |>.mul_const
        (h s)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds t one_pos)
    hF_meas hF_int hF'_meas h_bound ((integrable_exp_neg_mul_abs_sub t hσ').const_mul C_bd)
    h_diff).2

private lemma tendsto_exp_decay_mul_bounded {k f : ℝ → ℝ} {σ K C : ℝ} (hσ : 0 < σ)
    (hk_dec : ∀ u : ℝ, |k u| ≤ K * Real.exp (-σ * |u|)) (hf : ∀ s : ℝ, |f s| ≤ C)
    (t : ℝ) :
    Tendsto (fun A : ℝ ↦ k (t - A) * f A) atTop (𝓝 0) ∧
      Tendsto (fun A : ℝ ↦ k (t + A) * f (-A)) atTop (𝓝 0) := by
  have hexp_lim : ∀ c0 : ℝ, Tendsto (fun A : ℝ ↦ Real.exp (-σ * |c0 - A|)) atTop (𝓝 0) := by
    intro c0
    refine Real.tendsto_exp_atBot.comp ?_
    have hsub : Tendsto (fun A : ℝ ↦ c0 - A) atTop atBot :=
      (tendsto_neg_atTop_atBot.atBot_add (tendsto_const_nhds (x := c0))).congr fun A ↦ by ring
    exact (tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hσ)).mpr
      (tendsto_abs_atBot_atTop.comp hsub)
  constructor
  · refine squeeze_zero_norm (fun A ↦ ?_)
      (by simpa using (hexp_lim t).const_mul (max K 0 * max C 0))
    rw [Real.norm_eq_abs, abs_mul]
    calc |k (t - A)| * |f A|
        ≤ (max K 0 * Real.exp (-σ * |t - A|)) * max C 0 :=
          mul_le_mul ((hk_dec _).trans (mul_le_mul_of_nonneg_right (le_max_left K 0)
            (Real.exp_pos _).le)) (le_trans (hf A) (le_max_left C 0)) (abs_nonneg _)
            (by positivity)
      _ = max K 0 * max C 0 * Real.exp (-(σ * |t - A|)) := by rw [neg_mul]; ring
  · refine squeeze_zero_norm (fun A ↦ ?_)
      (by simpa using (hexp_lim (-t)).const_mul (max K 0 * max C 0))
    rw [Real.norm_eq_abs, abs_mul]
    have heq : |t + A| = |-t - A| := by rw [show t + A = -(-t - A) by ring, abs_neg]
    calc |k (t + A)| * |f (-A)|
        ≤ (max K 0 * Real.exp (-σ * |t + A|)) * max C 0 :=
          mul_le_mul ((hk_dec _).trans (mul_le_mul_of_nonneg_right (le_max_left K 0)
            (Real.exp_pos _).le)) (le_trans (hf (-A)) (le_max_left C 0)) (abs_nonneg _)
            (by positivity)
      _ = max K 0 * max C 0 * Real.exp (-(σ * |-t - A|)) := by rw [heq, neg_mul]; ring

private lemma intervalIntegral_mul_weakSecondDeriv_eq {ψ ψ'' u : ℝ → ℝ}
    (hw : HasWeakSecondDeriv ψ ψ'') (hu : ContDiff ℝ 1 u) {a b : ℝ} (hab : a ≤ b) :
    ∫ s in a..b, u s * ψ'' s =
      u b * deriv ψ b - u a * deriv ψ a - ∫ s in a..b, deriv u s * deriv ψ s := by
  rcases hw with ⟨_, _, _, hloc, _, hftc⟩
  have hint_iv : IntervalIntegrable ψ'' volume a b :=
    intervalIntegrable_iff.mpr <| (hloc.integrableOn_isCompact isCompact_uIcc).mono_set
      uIoc_subset_uIcc
  let g : ℝ → ℝ := fun x ↦ deriv ψ a + ∫ s in a..x, ψ'' s
  have hg_eq : Set.EqOn g (deriv ψ) (uIcc a b) := by
    intro x hx; rw [uIcc_of_le hab] at hx; dsimp [g]; linarith [hftc a x hx.1]
  have hdψ_ac : AbsolutelyContinuousOnInterval (deriv ψ) a b :=
    ((contDiffOn_const.absolutelyContinuousOnInterval).add
      (hint_iv.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)).congr hg_eq
  have hibp := (hu.contDiffOn.absolutelyContinuousOnInterval).integral_mul_deriv_eq_deriv_mul hdψ_ac
  have hcongr : ∫ s in a..b, u s * ψ'' s = ∫ s in a..b, u s * deriv (deriv ψ) s := by
    refine intervalIntegral.integral_congr_ae ?_
    have hna : ∀ᵐ s ∂volume, s ≠ a := by simp [ae_iff, measure_singleton]
    have hnb : ∀ᵐ s ∂volume, s ≠ b := by simp [ae_iff, measure_singleton]
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hloc, hna, hnb] with s hs _ hsb hmem
    rw [uIoc_of_le hab] at hmem
    have hs_oo : s ∈ Ioo a b := ⟨hmem.1, lt_of_le_of_ne hmem.2 hsb⟩
    have hg_der : HasDerivAt g (ψ'' s) s := (hs a).const_add (deriv ψ a)
    have hder_eq : deriv g s = deriv (deriv ψ) s := by
      have hev : g =ᶠ[𝓝 s] deriv ψ := by
        filter_upwards [Ioo_mem_nhds hs_oo.1 hs_oo.2] with y hy
        exact hg_eq (by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self hy)
      exact hev.deriv_eq
    rw [← hder_eq, hg_der.deriv]
  rw [hcongr, hibp]

private lemma integral_conv_mul_deriv_of_exp_decay {k k' ψ : ℝ → ℝ} {σ K σ' K' C₀ C₁ : ℝ}
    (hσ : 0 < σ) (hσ' : 0 < σ')
    (hk_cont : Continuous k) (hk'_cont : Continuous k')
    (hk_deriv : ∀ u : ℝ, HasDerivAt k (k' u) u)
    (hk_dec : ∀ u : ℝ, |k u| ≤ K * Real.exp (-σ * |u|))
    (hk'_dec : ∀ u : ℝ, |k' u| ≤ K' * Real.exp (-σ' * |u|))
    (hc1 : ContDiff ℝ 1 ψ) (hC₀ : ∀ s : ℝ, |ψ s| ≤ C₀) (hC₁ : ∀ s : ℝ, |deriv ψ s| ≤ C₁)
    (t : ℝ) :
    ∫ s : ℝ, k (t - s) * deriv ψ s = ∫ s : ℝ, k' (t - s) * ψ s := by
  have hint_l : Integrable (fun s : ℝ ↦ k (t - s) * deriv ψ s) volume :=
    integrable_conv_of_exp_decay hσ hk_cont hk_dec
      (hc1.continuous_deriv le_rfl).aestronglyMeasurable (Eventually.of_forall hC₁) t
  have hint_r : Integrable (fun s : ℝ ↦ k' (t - s) * ψ s) volume :=
    integrable_conv_of_exp_decay hσ' hk'_cont hk'_dec
      hc1.continuous.aestronglyMeasurable (Eventually.of_forall hC₀) t
  have hlim_l := intervalIntegral_tendsto_integral hint_l tendsto_neg_atTop_atBot tendsto_id
  have hlim_r := intervalIntegral_tendsto_integral hint_r tendsto_neg_atTop_atBot tendsto_id
  obtain ⟨hb1, hb2⟩ := tendsto_exp_decay_mul_bounded hσ hk_dec hC₀ t
  have hlim_rhs : Tendsto (fun A : ℝ ↦
      k (t - A) * ψ A - k (t + A) * ψ (-A) + ∫ s in -A..A, k' (t - s) * ψ s)
      atTop (𝓝 (0 - 0 + ∫ s : ℝ, k' (t - s) * ψ s)) :=
    ((hb1.sub hb2).add hlim_r)
  have hev : ∀ᶠ A in atTop,
      ∫ s in -A..A, k (t - s) * deriv ψ s =
        k (t - A) * ψ A - k (t + A) * ψ (-A) + ∫ s in -A..A, k' (t - s) * ψ s := by
    refine eventually_atTop.mpr ⟨0, fun A _ ↦ ?_⟩
    set u : ℝ → ℝ := fun s ↦ k (t - s)
    have hu_deriv : ∀ s : ℝ, HasDerivAt u (-k' (t - s)) s := fun s ↦ by
      have hs := ((hk_deriv (t - s)).comp s ((hasDerivAt_const s t).sub (hasDerivAt_id s)))
      exact hs.congr_deriv (by ring)
    have hu_ac : AbsolutelyContinuousOnInterval u (-A) A :=
      (contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hu_deriv s).differentiableAt, by
        rw [show deriv u = fun s ↦ -k' (t - s) from funext fun s ↦ (hu_deriv s).deriv]
        exact (hk'_cont.comp (continuous_const.sub continuous_id)).neg⟩
      ).contDiffOn.absolutelyContinuousOnInterval
    have hψ_ac : AbsolutelyContinuousOnInterval ψ (-A) A :=
      hc1.contDiffOn.absolutelyContinuousOnInterval
    have hibp := hu_ac.integral_mul_deriv_eq_deriv_mul hψ_ac
    have hcongr_rhs : ∫ s in -A..A, deriv u s * ψ s = -(∫ s in -A..A, k' (t - s) * ψ s) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [(hu_deriv s).deriv]; ring
    rw [hibp, hcongr_rhs]
    dsimp [u]
    rw [show t - (-A) = t + A by ring]
    ring
  simpa using tendsto_nhds_unique_of_eventuallyEq hlim_l hlim_rhs hev

private lemma integral_conv_mul_weakSecondDeriv_of_exp_decay {k k' ψ ψ'' : ℝ → ℝ}
    {σ K σ' K' : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ')
    (hk_cont : Continuous k) (hk'_cont : Continuous k')
    (hk_deriv : ∀ u : ℝ, HasDerivAt k (k' u) u)
    (hk_dec : ∀ u : ℝ, |k u| ≤ K * Real.exp (-σ * |u|))
    (hk'_dec : ∀ u : ℝ, |k' u| ≤ K' * Real.exp (-σ' * |u|))
    (hw : HasWeakSecondDeriv ψ ψ'') (t : ℝ) :
    ∫ s : ℝ, k (t - s) * ψ'' s = ∫ s : ℝ, k' (t - s) * deriv ψ s := by
  have hw0 := hw
  rcases hw with ⟨hc1, _, ⟨C₁, hC₁⟩, hloc, ⟨M, hM⟩, _⟩
  have hint_l : Integrable (fun s : ℝ ↦ k (t - s) * ψ'' s) volume :=
    integrable_conv_of_exp_decay hσ hk_cont hk_dec hloc.aestronglyMeasurable hM t
  have hint_r : Integrable (fun s : ℝ ↦ k' (t - s) * deriv ψ s) volume :=
    integrable_conv_of_exp_decay hσ' hk'_cont hk'_dec
      (hc1.continuous_deriv le_rfl).aestronglyMeasurable (Eventually.of_forall hC₁) t
  have hlim_l := intervalIntegral_tendsto_integral hint_l tendsto_neg_atTop_atBot tendsto_id
  have hlim_r := intervalIntegral_tendsto_integral hint_r tendsto_neg_atTop_atBot tendsto_id
  obtain ⟨hb1, hb2⟩ := tendsto_exp_decay_mul_bounded hσ hk_dec hC₁ t
  have hlim_rhs : Tendsto (fun A : ℝ ↦
      k (t - A) * deriv ψ A - k (t + A) * deriv ψ (-A) +
        ∫ s in -A..A, k' (t - s) * deriv ψ s)
      atTop (𝓝 (0 - 0 + ∫ s : ℝ, k' (t - s) * deriv ψ s)) :=
    ((hb1.sub hb2).add hlim_r)
  have hev : ∀ᶠ A in atTop,
      ∫ s in -A..A, k (t - s) * ψ'' s =
        k (t - A) * deriv ψ A - k (t + A) * deriv ψ (-A) +
          ∫ s in -A..A, k' (t - s) * deriv ψ s := by
    refine eventually_atTop.mpr ⟨0, fun A hA ↦ ?_⟩
    set u : ℝ → ℝ := fun s ↦ k (t - s)
    have hu_deriv : ∀ s : ℝ, HasDerivAt u (-k' (t - s)) s := fun s ↦ by
      have hs := ((hk_deriv (t - s)).comp s ((hasDerivAt_const s t).sub (hasDerivAt_id s)))
      exact hs.congr_deriv (by ring)
    have hu_c1 : ContDiff ℝ 1 u := contDiff_one_iff_deriv.mpr
      ⟨fun s ↦ (hu_deriv s).differentiableAt, by
        rw [show deriv u = fun s ↦ -k' (t - s) from funext fun s ↦ (hu_deriv s).deriv]
        exact (hk'_cont.comp (continuous_const.sub continuous_id)).neg⟩
    have hibp := intervalIntegral_mul_weakSecondDeriv_eq hw0 hu_c1 (a := -A) (b := A) (by linarith)
    have hcongr_rhs : ∫ s in -A..A, deriv u s * deriv ψ s =
        -(∫ s in -A..A, k' (t - s) * deriv ψ s) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [(hu_deriv s).deriv]; ring
    rw [hibp, hcongr_rhs]
    dsimp [u]
    rw [show t - (-A) = t + A by ring]
    ring
  simpa using tendsto_nhds_unique_of_eventuallyEq hlim_l hlim_rhs hev

/-! ### 2. Continuity, Bounds, Monotonicity, ODE Inversion, and Weak IBP for `perronOp` -/

/-- Monotonicity of `perronOp c d r₁` when `greenKernel c d r₁ ≥ 0` and inputs are integrable. -/
theorem perronOp_mono {c d r₁ : ℝ} (hpos : ∀ u : ℝ, 0 ≤ greenKernel c d r₁ u)
    (hG_int : Integrable (greenKernel c d r₁) volume) {h₁ h₂ : ℝ → ℝ}
    (hm₁ : AEStronglyMeasurable h₁ volume) (hm₂ : AEStronglyMeasurable h₂ volume)
    {M₁ M₂ : ℝ} (hM₁ : ∀ᵐ s ∂volume, |h₁ s| ≤ M₁) (hM₂ : ∀ᵐ s ∂volume, |h₂ s| ≤ M₂)
    (hle : ∀ᵐ s ∂volume, h₁ s ≤ h₂ s) (t : ℝ) :
    perronOp c d r₁ h₁ t ≤ perronOp c d r₁ h₂ t := by
  have hint_g : Integrable (fun s : ℝ ↦ greenKernel c d r₁ (t - s)) volume := by
    simpa [sub_eq_add_neg] using (hG_int.comp_add_left t).comp_neg
  have hint1 : Integrable (fun s : ℝ ↦ greenKernel c d r₁ (t - s) * h₁ s) volume :=
    (hint_g.norm.const_mul (max M₁ 0)).mono' (hint_g.aestronglyMeasurable.mul hm₁)
      (by filter_upwards [hM₁] with s hs; rw [Real.norm_eq_abs, abs_mul, mul_comm (max M₁ 0)]
          exact mul_le_mul_of_nonneg_left (hs.trans (le_max_left M₁ 0)) (abs_nonneg _))
  have hint2 : Integrable (fun s : ℝ ↦ greenKernel c d r₁ (t - s) * h₂ s) volume :=
    (hint_g.norm.const_mul (max M₂ 0)).mono' (hint_g.aestronglyMeasurable.mul hm₂)
      (by filter_upwards [hM₂] with s hs; rw [Real.norm_eq_abs, abs_mul, mul_comm (max M₂ 0)]
          exact mul_le_mul_of_nonneg_left (hs.trans (le_max_left M₂ 0)) (abs_nonneg _))
  refine integral_mono_ae hint1 hint2 ?_
  filter_upwards [hle] with s hs
  exact mul_le_mul_of_nonneg_left hs (hpos (t - s))

/-- Continuity and global bound for `perronOp c d r₁ h` given exponential decay of `G` and
bounded measurable `h`. -/
theorem perronOp_continuous_of_decay {c d r₁ σ K M : ℝ} (hσ : 0 < σ)
    (hG_cont : Continuous (greenKernel c d r₁))
    (hG_dec : ∀ u : ℝ, |greenKernel c d r₁ u| ≤ K * Real.exp (-σ * |u|))
    {h : ℝ → ℝ} (hm : AEStronglyMeasurable h volume) (hM : ∀ᵐ s ∂volume, |h s| ≤ M) :
    Continuous (perronOp c d r₁ h) ∧
      ∀ t : ℝ, |perronOp c d r₁ h t| ≤ max M 0 * ∫ u : ℝ, |greenKernel c d r₁ u| := by
  have hG_int : Integrable (greenKernel c d r₁) volume :=
    integrable_of_exp_decay hσ hG_cont.aestronglyMeasurable hG_dec
  exact ⟨continuous_conv_of_exp_decay hσ hG_cont hG_dec hm hM,
    fun t ↦ abs_conv_le_of_integrable hG_int hM t⟩

private lemma greenDiff_exp_decay_of {c d r₁ σG KG σ₀ : ℝ} (hd : 0 < d)
    (hG_dec : ∀ u : ℝ, |greenKernel c d r₁ u| ≤ KG * Real.exp (-σG * |u|))
    (hG0_dec : ∀ u : ℝ, greenZeroKernel c d u ≤
      (g0Lambda2 c d - g0Lambda1 c d)⁻¹ * Real.exp (-σ₀ * |u|)) (u : ℝ) :
    |greenDiff c d r₁ u| ≤
      (max KG 0 + (g0Lambda2 c d - g0Lambda1 c d)⁻¹) * Real.exp (-(min σG σ₀) * |u|) := by
  set K₀ := (g0Lambda2 c d - g0Lambda1 c d)⁻¹
  have heG : Real.exp (-σG * |u|) ≤ Real.exp (-(min σG σ₀) * |u|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (abs_nonneg u))
  have he0 : Real.exp (-σ₀ * |u|) ≤ Real.exp (-(min σG σ₀) * |u|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (abs_nonneg u))
  rw [greenDiff_apply]
  calc |greenKernel c d r₁ u - greenZeroKernel c d u|
      ≤ |greenKernel c d r₁ u| + greenZeroKernel c d u :=
        (abs_sub (greenKernel c d r₁ u) (greenZeroKernel c d u)).trans
          (by rw [abs_of_nonneg (greenZeroKernel_nonneg c d u)])
    _ ≤ max KG 0 * Real.exp (-σG * |u|) + K₀ * Real.exp (-σ₀ * |u|) :=
        add_le_add ((hG_dec u).trans (mul_le_mul_of_nonneg_right (le_max_left KG 0)
          (Real.exp_pos _).le)) (hG0_dec u)
    _ ≤ (max KG 0 + K₀) * Real.exp (-(min σG σ₀) * |u|) := by
        have hK₀_nn : 0 ≤ K₀ := inv_nonneg.mpr (g0Lambda2_sub_g0Lambda1_pos c d hd).le
        nlinarith [mul_le_mul_of_nonneg_left heG (le_max_right KG 0),
          mul_le_mul_of_nonneg_left he0 hK₀_nn]

private lemma greenRem_exp_decay_of {c d r₁ σD KD σ₀ : ℝ} (hd : 0 < d) (hσD : 0 < σD)
    (hσ₀ : 0 < σ₀) (hDD_dec : ∀ u : ℝ, |greenDiffDeriv c d r₁ u| ≤ KD * Real.exp (-σD * |u|))
    (hG0_dec : ∀ u : ℝ, greenZeroKernel c d u ≤
      (g0Lambda2 c d - g0Lambda1 c d)⁻¹ * Real.exp (-σ₀ * |u|)) (u : ℝ) :
    |greenRem c d r₁ u| ≤
      (max KD 0 + |c| * (g0Lambda2 c d - g0Lambda1 c d)⁻¹ * (Real.exp (min σD σ₀ * |r₁|) + 1)) *
        Real.exp (-(min σD σ₀) * |u|) := by
  set K₀ := (g0Lambda2 c d - g0Lambda1 c d)⁻¹
  set σr := min σD σ₀
  have heD : Real.exp (-σD * |u|) ≤ Real.exp (-σr * |u|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (abs_nonneg u))
  have he0 : ∀ v : ℝ, Real.exp (-σ₀ * |v|) ≤ Real.exp (-σr * |v|) := fun v ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (abs_nonneg v))
  have he_sh : Real.exp (-σr * |u + r₁|) ≤ Real.exp (σr * |r₁|) * Real.exp (-σr * |u|) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have htri : |u| ≤ |u + r₁| + |r₁| := by simpa [abs_neg] using abs_add_le (u + r₁) (-r₁)
    nlinarith [(lt_min hσD hσ₀).le]
  have hK₀_nn : 0 ≤ K₀ := inv_nonneg.mpr (g0Lambda2_sub_g0Lambda1_pos c d hd).le
  have h0_s : greenZeroKernel c d (u + r₁) ≤ K₀ * Real.exp (σr * |r₁|) * Real.exp (-σr * |u|) :=
    (hG0_dec (u + r₁)).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((he0 (u + r₁)).trans he_sh) hK₀_nn)
  have h0_u : greenZeroKernel c d u ≤ K₀ * Real.exp (-σr * |u|) :=
    (hG0_dec u).trans (mul_le_mul_of_nonneg_left (he0 u) hK₀_nn)
  have h1_u : |greenDiffDeriv c d r₁ u| ≤ max KD 0 * Real.exp (-σr * |u|) :=
    (hDD_dec u).trans ((mul_le_mul_of_nonneg_right (le_max_left KD 0) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left heD (le_max_right KD 0)))
  have hsub : |greenZeroKernel c d (u + r₁) - greenZeroKernel c d u| ≤
      greenZeroKernel c d (u + r₁) + greenZeroKernel c d u :=
    (abs_sub (greenZeroKernel c d (u + r₁)) (greenZeroKernel c d u)).trans (by
      rw [abs_of_nonneg (greenZeroKernel_nonneg c d (u + r₁)),
        abs_of_nonneg (greenZeroKernel_nonneg c d u)])
  rw [greenRem_apply]
  calc |greenDiffDeriv c d r₁ u - c * (greenZeroKernel c d (u + r₁) - greenZeroKernel c d u)|
      ≤ |greenDiffDeriv c d r₁ u| +
          |c| * |greenZeroKernel c d (u + r₁) - greenZeroKernel c d u| := by
        rw [← abs_mul]; exact abs_sub _ _
    _ ≤ max KD 0 * Real.exp (-σr * |u|) +
          |c| * (K₀ * Real.exp (σr * |r₁|) * Real.exp (-σr * |u|) + K₀ * Real.exp (-σr * |u|)) :=
        add_le_add h1_u (mul_le_mul_of_nonneg_left (hsub.trans (add_le_add h0_s h0_u))
          (abs_nonneg c))
    _ = (max KD 0 + |c| * K₀ * (Real.exp (σr * |r₁|) + 1)) * Real.exp (-σr * |u|) := by ring

/-- Forward $BC^2$ regularity and ODE inversion `u''(t) - c u'(t + r₁) - d u(t + r₁) = -h(t)`
for `u = perronOp c d r₁ h` with bounded continuous `h`. -/
theorem perronOp_isBC2_and_ode {c d r₁ : ℝ} (hd : 0 < d)
    (hne : ∀ ξ : ℝ, greenDenom c d r₁ (ξ : ℂ) ≠ 0)
    (hdecG : ∃ σ > 0, ∃ K : ℝ, ∀ u : ℝ, |greenKernel c d r₁ u| ≤ K * Real.exp (-σ * |u|))
    (hdecDD : ∃ σ > 0, ∃ K : ℝ, ∀ u : ℝ, |greenDiffDeriv c d r₁ u| ≤ K * Real.exp (-σ * |u|))
    (hdecRD : ∃ σ > 0, ∃ K : ℝ, ∀ u : ℝ, |greenRemDeriv c d r₁ u| ≤ K * Real.exp (-σ * |u|))
    {h : ℝ → ℝ} (hc_h : Continuous h) (hb_h : ∃ M : ℝ, ∀ s : ℝ, |h s| ≤ M) :
    IsBC2 (perronOp c d r₁ h) ∧
      ∀ t : ℝ, deriv (deriv (perronOp c d r₁ h)) t -
        c * deriv (perronOp c d r₁ h) (t + r₁) - d * perronOp c d r₁ h (t + r₁) = -h t := by
  rcases hdecG with ⟨σG, hσG, KG, hG_dec⟩
  rcases hdecDD with ⟨σD, hσD, KD, hDD_dec⟩
  rcases hdecRD with ⟨σR, hσR, KR, hRD_dec⟩
  rcases hb_h with ⟨M, hM⟩
  obtain ⟨σ₀, hσ₀, hG0_dec⟩ := greenZeroKernel_exp_bound c d hd
  have hG_cont := greenKernel_continuous_of_ne_zero hne
  have hG0_cont := greenZeroKernel_continuous c d
  have hGD_cont := greenDiff_continuous_of_ne_zero hd hne
  have hGDD_cont := greenDiffDeriv_continuous_of_ne_zero hd hne
  have hGR_cont := greenRem_continuous_of_ne_zero hd hne
  have hGRD_cont := greenRemDeriv_continuous_of_ne_zero hd hne
  have hGD_dec := greenDiff_exp_decay_of hd hG_dec hG0_dec
  have hGR_dec := greenRem_exp_decay_of hd hσD hσ₀ hDD_dec hG0_dec
  set u : ℝ → ℝ := perronOp c d r₁ h
  set u₀ : ℝ → ℝ := fun t ↦ ∫ s : ℝ, greenZeroKernel c d (t - s) * h s
  set u₀' : ℝ → ℝ := fun t ↦ ∫ s : ℝ, greenZeroDeriv c d (t - s) * h s
  set u_diff : ℝ → ℝ := fun t ↦ ∫ s : ℝ, greenDiff c d r₁ (t - s) * h s
  set u_diff' : ℝ → ℝ := fun t ↦ ∫ s : ℝ, greenDiffDeriv c d r₁ (t - s) * h s
  set u_rem : ℝ → ℝ := fun t ↦ ∫ s : ℝ, greenRem c d r₁ (t - s) * h s
  set u_rem' : ℝ → ℝ := fun t ↦ ∫ s : ℝ, greenRemDeriv c d r₁ (t - s) * h s
  have hm_h : AEStronglyMeasurable h volume := hc_h.aestronglyMeasurable
  have hM_ae : ∀ᵐ s ∂volume, |h s| ≤ M := Eventually.of_forall hM
  have hu_split : ∀ t : ℝ, u t = u₀ t + u_diff t := fun t ↦ by
    have hi0 := integrable_greenZeroKernel_comp_sub_mul c d hd hm_h hM_ae t
    have hid := integrable_conv_of_exp_decay (lt_min hσG hσ₀) hGD_cont hGD_dec hm_h hM_ae t
    have heq : (fun s : ℝ ↦ greenKernel c d r₁ (t - s) * h s) =
        fun s : ℝ ↦ greenZeroKernel c d (t - s) * h s + greenDiff c d r₁ (t - s) * h s := by
      ext s; rw [greenDiff_apply]; ring
    dsimp [u, u₀, u_diff]; rw [perronOp_apply, heq, integral_add hi0 hid]
  have hu0_conv := greenZero_conv_deriv c d hd hc_h ⟨M, hM⟩
  have hud_deriv : ∀ t : ℝ, HasDerivAt u_diff (u_diff' t) t := fun t ↦
    hasDerivAt_conv_of_exp_decay (lt_min hσG hσ₀) hσD hGD_cont hGDD_cont
      (hasDerivAt_greenDiff hd hne) hGD_dec hDD_dec hm_h hM_ae t
  have hu0_deriv : ∀ t : ℝ, HasDerivAt u₀ (u₀' t) t :=
    hasDerivAt_integral_greenZeroKernel c d hd hc_h hM
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (u₀' t + u_diff' t) t := fun t ↦
    ((hu0_deriv t).add (hud_deriv t)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simpa [Pi.add_apply] using hu_split x)
  have hderiv_u_eq : ∀ t : ℝ, deriv u t = u₀' t + u_diff' t := fun t ↦ (hu_deriv t).deriv
  have hdiff_split : ∀ t : ℝ, u_diff' t = u_rem t + c * u₀ (t + r₁) - c * u₀ t := fun t ↦ by
    have hi_r := integrable_conv_of_exp_decay (lt_min hσD hσ₀) hGR_cont hGR_dec hm_h hM_ae t
    have hi_0s := (integrable_greenZeroKernel_comp_sub_mul c d hd hm_h hM_ae (t + r₁)).const_mul c
    have hi_0t := (integrable_greenZeroKernel_comp_sub_mul c d hd hm_h hM_ae t).const_mul c
    have hi_sub : Integrable (fun s : ℝ ↦
        c * (greenZeroKernel c d ((t + r₁) - s) * h s) -
          c * (greenZeroKernel c d (t - s) * h s)) volume := hi_0s.sub hi_0t
    have heq : (fun s : ℝ ↦ greenDiffDeriv c d r₁ (t - s) * h s) =
        fun s : ℝ ↦ greenRem c d r₁ (t - s) * h s +
          (c * (greenZeroKernel c d ((t + r₁) - s) * h s) -
            c * (greenZeroKernel c d (t - s) * h s)) := by
      ext s; rw [greenRem_apply, show t - s + r₁ = (t + r₁) - s by ring]; ring
    dsimp [u_diff', u_rem, u₀]
    rw [heq, integral_add hi_r hi_sub, integral_sub hi_0s hi_0t,
      integral_const_mul, integral_const_mul]
    ring
  have hur_deriv : ∀ t : ℝ, HasDerivAt u_rem (u_rem' t) t := fun t ↦
    hasDerivAt_conv_of_exp_decay (lt_min hσD hσ₀) hσR hGR_cont hGRD_cont
      (hasDerivAt_greenRem hd hne) hGR_dec hRD_dec hm_h hM_ae t
  have hu0'_deriv : ∀ t : ℝ, HasDerivAt u₀' (c * u₀' t + d * u₀ t - h t) t :=
    hasDerivAt_integral_greenZeroDeriv c d hd hc_h hM
  have hrem'_eq : ∀ t : ℝ, u_rem' t = c * u_diff' (t + r₁) + d * u (t + r₁) - d * u₀ t := fun t ↦ by
    have hi_c :=
      (integrable_conv_of_exp_decay hσD hGDD_cont hDD_dec hm_h hM_ae (t + r₁)).const_mul c
    have hi_d := (integrable_conv_of_exp_decay hσG hG_cont hG_dec hm_h hM_ae (t + r₁)).const_mul d
    have hi_add : Integrable (fun s : ℝ ↦
        c * (greenDiffDeriv c d r₁ ((t + r₁) - s) * h s) +
          d * (greenKernel c d r₁ ((t + r₁) - s) * h s)) volume := hi_c.add hi_d
    have hi_0 := (integrable_greenZeroKernel_comp_sub_mul c d hd hm_h hM_ae t).const_mul d
    have heq : (fun s : ℝ ↦ greenRemDeriv c d r₁ (t - s) * h s) =
        fun s : ℝ ↦ (c * (greenDiffDeriv c d r₁ ((t + r₁) - s) * h s) +
          d * (greenKernel c d r₁ ((t + r₁) - s) * h s)) -
          d * (greenZeroKernel c d (t - s) * h s) := by
      ext s; rw [greenRemDeriv_apply, show t - s + r₁ = (t + r₁) - s by ring]; ring
    dsimp [u_rem', u_diff', u, perronOp, u₀]
    rw [heq, integral_sub hi_add hi_0, integral_add hi_c hi_d,
      integral_const_mul, integral_const_mul, integral_const_mul]
  have hd2_deriv : ∀ t : ℝ,
      HasDerivAt (deriv u) (c * deriv u (t + r₁) + d * u (t + r₁) - h t) t := fun t ↦ by
    have hu_shift : HasDerivAt (fun x : ℝ ↦ u₀ (x + r₁)) (u₀' (t + r₁)) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ x + r₁) 1 t := (hasDerivAt_id t).add_const r₁
      have h2 := (hu0_deriv (t + r₁)).comp t h1
      simpa only [Function.comp_def, mul_one] using h2
    have hsum := (((hu0'_deriv t).add (hur_deriv t)).add (hu_shift.const_mul c)).sub
      ((hu0_deriv t).const_mul c)
    have hsum' : HasDerivAt (deriv u)
        (c * u₀' t + d * u₀ t - h t + u_rem' t + c * u₀' (t + r₁) - c * u₀' t) t :=
      hsum.congr_of_eventuallyEq <| Eventually.of_forall fun x ↦ by
        simp only [Pi.add_apply, Pi.sub_apply, hderiv_u_eq x, hdiff_split x]
        ring
    convert hsum' using 1
    rw [hrem'_eq t, hderiv_u_eq (t + r₁)]; ring
  have hode : ∀ t : ℝ,
      deriv (deriv u) t - c * deriv u (t + r₁) - d * u (t + r₁) = -h t := fun t ↦ by
    rw [(hd2_deriv t).deriv]; ring
  have hG_int : Integrable (greenKernel c d r₁) volume :=
    integrable_of_exp_decay hσG hG_cont.aestronglyMeasurable hG_dec
  have hGDD_int : Integrable (greenDiffDeriv c d r₁) volume :=
    integrable_of_exp_decay hσD hGDD_cont.aestronglyMeasurable hDD_dec
  have hu_cont : Continuous u := continuous_conv_of_exp_decay hσG hG_cont hG_dec hm_h hM_ae
  have hu'_cont : Continuous (deriv u) := by
    rw [show deriv u = fun t ↦ u₀' t + u_diff' t from funext hderiv_u_eq]
    have hu0'_cont : Continuous u₀' := by
      rw [show u₀' = deriv u₀ from funext fun t ↦ (hu0_conv.2.2.2 t).symm]
      exact (hu0_conv.1.of_le (by norm_num)).continuous_deriv le_rfl
    exact hu0'_cont.add (continuous_conv_of_exp_decay hσD hGDD_cont hDD_dec hm_h hM_ae)
  have hb0 : ∃ C₀ : ℝ, ∀ t : ℝ, |u t| ≤ C₀ :=
    ⟨max M 0 * ∫ v : ℝ, |greenKernel c d r₁ v|, fun t ↦ abs_conv_le_of_integrable hG_int hM_ae t⟩
  have hb1 : ∃ C₁ : ℝ, ∀ t : ℝ, |deriv u t| ≤ C₁ := by
    rcases hu0_conv.2.2.1 with ⟨C0', hC0'⟩
    refine ⟨C0' + max M 0 * ∫ v : ℝ, |greenDiffDeriv c d r₁ v|, fun t ↦ ?_⟩
    rw [hderiv_u_eq t]
    have h0t : |u₀' t| ≤ C0' := by
      dsimp only [u₀']
      rw [← hu0_conv.2.2.2 t]
      exact hC0' t
    exact (abs_add_le _ _).trans (add_le_add h0t
      (abs_conv_le_of_integrable hGDD_int hM_ae t))
  have hb2 : ∃ C₂ : ℝ, ∀ t : ℝ, |deriv (deriv u) t| ≤ C₂ := by
    rcases hb0 with ⟨C₀, hC₀⟩; rcases hb1 with ⟨C₁, hC₁⟩
    refine ⟨|c| * C₁ + d * C₀ + M, fun t ↦ ?_⟩
    have heq : deriv (deriv u) t = c * deriv u (t + r₁) + d * u (t + r₁) - h t := by
      linarith [hode t]
    rw [heq]
    calc |c * deriv u (t + r₁) + d * u (t + r₁) - h t|
        ≤ |c * deriv u (t + r₁)| + |d * u (t + r₁)| + |h t| :=
          (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ |c| * C₁ + d * C₀ + M := by
          rw [abs_mul, abs_mul, abs_of_pos hd]
          exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hC₁ _) (abs_nonneg c))
            (mul_le_mul_of_nonneg_left (hC₀ _) hd.le)) (hM t)
  have hc2 : ContDiff ℝ 2 u := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hu_deriv t).differentiableAt, fun hω ↦ by simp at hω, ?_⟩
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hd2_deriv t).differentiableAt, ?_⟩
    have hd2_eq : deriv (deriv u) = fun t ↦ c * deriv u (t + r₁) + d * u (t + r₁) - h t :=
      funext fun t ↦ by linarith [hode t]
    rw [hd2_eq]
    exact ((continuous_const.mul (hu'_cont.comp (continuous_id.add continuous_const))).add
      (continuous_const.mul (hu_cont.comp (continuous_id.add continuous_const)))).sub hc_h
  exact ⟨⟨hc2, hb0, hb1, hb2⟩, hode⟩

/-- Uniform derivative bound for `perronOp c d r₁ h` depending only on `c, d, r₁` and a
pointwise sup-bound `M` for `|h|`. -/
theorem perronOp_abs_deriv_le {c d r₁ : ℝ} (hd : 0 < d)
    (hne : ∀ ξ : ℝ, greenDenom c d r₁ (ξ : ℂ) ≠ 0)
    (hdecG : ∃ σ > 0, ∃ K : ℝ, ∀ u : ℝ, |greenKernel c d r₁ u| ≤ K * Real.exp (-σ * |u|))
    (hdecDD : ∃ σ > 0, ∃ K : ℝ, ∀ u : ℝ, |greenDiffDeriv c d r₁ u| ≤ K * Real.exp (-σ * |u|))
    {h : ℝ → ℝ} (hc_h : Continuous h) {M : ℝ} (hM : ∀ s : ℝ, |h s| ≤ M) (t : ℝ) :
    |deriv (perronOp c d r₁ h) t| ≤
      M * ((∫ s : ℝ, |greenZeroDeriv c d s|) + (∫ v : ℝ, |greenDiffDeriv c d r₁ v|)) := by
  rcases hdecG with ⟨σG, hσG, KG, hG_dec⟩
  rcases hdecDD with ⟨σD, hσD, KD, hDD_dec⟩
  obtain ⟨σ₀, hσ₀, hG0_dec⟩ := greenZeroKernel_exp_bound c d hd
  have hGD_cont := greenDiff_continuous_of_ne_zero hd hne
  have hGDD_cont := greenDiffDeriv_continuous_of_ne_zero hd hne
  have hGD_dec := greenDiff_exp_decay_of hd hG_dec hG0_dec
  have hm_h : AEStronglyMeasurable h volume := hc_h.aestronglyMeasurable
  have hM_ae : ∀ᵐ s ∂volume, |h s| ≤ M := Eventually.of_forall hM
  have hu_split : ∀ x : ℝ, perronOp c d r₁ h x =
      (∫ s : ℝ, greenZeroKernel c d (x - s) * h s) +
        (∫ s : ℝ, greenDiff c d r₁ (x - s) * h s) := fun x ↦ by
    have hi0 := integrable_greenZeroKernel_comp_sub_mul c d hd hm_h hM_ae x
    have hid := integrable_conv_of_exp_decay (lt_min hσG hσ₀) hGD_cont hGD_dec hm_h hM_ae x
    have heq : (fun s : ℝ ↦ greenKernel c d r₁ (x - s) * h s) =
        fun s : ℝ ↦ greenZeroKernel c d (x - s) * h s + greenDiff c d r₁ (x - s) * h s := by
      ext s; rw [greenDiff_apply]; ring
    rw [perronOp_apply, heq, integral_add hi0 hid]
  have hud_deriv : HasDerivAt (fun x : ℝ ↦ ∫ s : ℝ, greenDiff c d r₁ (x - s) * h s)
      (∫ s : ℝ, greenDiffDeriv c d r₁ (t - s) * h s) t :=
    hasDerivAt_conv_of_exp_decay (lt_min hσG hσ₀) hσD hGD_cont hGDD_cont
      (hasDerivAt_greenDiff hd hne) hGD_dec hDD_dec hm_h hM_ae t
  have hu0_deriv : HasDerivAt (fun x : ℝ ↦ ∫ s : ℝ, greenZeroKernel c d (x - s) * h s)
      (∫ s : ℝ, greenZeroDeriv c d (t - s) * h s) t :=
    hasDerivAt_integral_greenZeroKernel c d hd hc_h hM t
  have hderiv_eq : deriv (perronOp c d r₁ h) t =
      (∫ s : ℝ, greenZeroDeriv c d (t - s) * h s) +
        (∫ s : ℝ, greenDiffDeriv c d r₁ (t - s) * h s) :=
    ((hu0_deriv.add hud_deriv).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simpa [Pi.add_apply] using hu_split x)).deriv
  have hGDD_int : Integrable (greenDiffDeriv c d r₁) volume :=
    integrable_of_exp_decay hσD hGDD_cont.aestronglyMeasurable hDD_dec
  have hM_nn : 0 ≤ M := (abs_nonneg (h 0)).trans (hM 0)
  have h1 := abs_conv_le_of_integrable (greenZeroDeriv_integrable c d hd) hM_ae t
  have h2 := abs_conv_le_of_integrable hGDD_int hM_ae t
  rw [max_eq_left hM_nn] at h1 h2
  rw [hderiv_eq]
  exact (abs_add_le _ _).trans (by linarith)

/-- Weak-second-derivative integration-by-parts identity for the delayed operator:
`perronOp c d r₁ (fun s ↦ -ψ'' s + c deriv ψ (s + r₁) + d ψ (s + r₁)) t = ψ t`. -/
theorem perronOp_ibp_identity {c d r₁ : ℝ} (hd : 0 < d)
    (hne : ∀ ξ : ℝ, greenDenom c d r₁ (ξ : ℂ) ≠ 0)
    (hdecG : ∃ σ > 0, ∃ K : ℝ, ∀ u : ℝ, |greenKernel c d r₁ u| ≤ K * Real.exp (-σ * |u|))
    (hdecDD : ∃ σ > 0, ∃ K : ℝ, ∀ u : ℝ, |greenDiffDeriv c d r₁ u| ≤ K * Real.exp (-σ * |u|))
    (hdecRD : ∃ σ > 0, ∃ K : ℝ, ∀ u : ℝ, |greenRemDeriv c d r₁ u| ≤ K * Real.exp (-σ * |u|))
    {ψ ψ'' : ℝ → ℝ} (hw : HasWeakSecondDeriv ψ ψ'') (t : ℝ) :
    perronOp c d r₁ (fun s : ℝ ↦ -ψ'' s + c * deriv ψ (s + r₁) + d * ψ (s + r₁)) t = ψ t := by
  have hw0 := hw
  rcases hw with ⟨hc1, ⟨C₀, hC₀⟩, ⟨C₁, hC₁⟩, hloc, ⟨M, hM⟩, _⟩
  rcases hdecG with ⟨σG, hσG, KG, hG_dec⟩
  rcases hdecDD with ⟨σD, hσD, KD, hDD_dec⟩
  rcases hdecRD with ⟨σR, hσR, KR, hRD_dec⟩
  obtain ⟨σ₀, hσ₀, hG0_dec⟩ := greenZeroKernel_exp_bound c d hd
  have hG_cont := greenKernel_continuous_of_ne_zero hne
  have hG0_cont := greenZeroKernel_continuous c d
  have hGD_cont := greenDiff_continuous_of_ne_zero hd hne
  have hGDD_cont := greenDiffDeriv_continuous_of_ne_zero hd hne
  have hGR_cont := greenRem_continuous_of_ne_zero hd hne
  have hGRD_cont := greenRemDeriv_continuous_of_ne_zero hd hne
  have hGD_dec := greenDiff_exp_decay_of hd hG_dec hG0_dec
  have hGR_dec := greenRem_exp_decay_of hd hσD hσ₀ hDD_dec hG0_dec
  have hm_ψ' : AEStronglyMeasurable (deriv ψ) volume :=
    (hc1.continuous_deriv le_rfl).aestronglyMeasurable
  have hm_ψ : AEStronglyMeasurable ψ volume := hc1.continuous.aestronglyMeasurable
  have hm_ψ'' : AEStronglyMeasurable ψ'' volume := hloc.aestronglyMeasurable
  have h_sh1 : AEStronglyMeasurable (fun s : ℝ ↦ deriv ψ (s + r₁)) volume :=
    ((hc1.continuous_deriv le_rfl).comp (continuous_id.add continuous_const)).aestronglyMeasurable
  have h_sh0 : AEStronglyMeasurable (fun s : ℝ ↦ ψ (s + r₁)) volume :=
    (hc1.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
  have hi_1 : Integrable (fun s : ℝ ↦ -(greenKernel c d r₁ (t - s) * ψ'' s)) volume :=
    (integrable_conv_of_exp_decay hσG hG_cont hG_dec hm_ψ'' hM t).neg
  have hi_2 : Integrable (fun s : ℝ ↦ c * (greenKernel c d r₁ (t - s) * deriv ψ (s + r₁))) volume :=
    (integrable_conv_of_exp_decay hσG hG_cont hG_dec h_sh1
      (Eventually.of_forall fun s ↦ hC₁ (s + r₁)) t).const_mul c
  have hi_12 : Integrable (fun s : ℝ ↦
      -(greenKernel c d r₁ (t - s) * ψ'' s) +
        c * (greenKernel c d r₁ (t - s) * deriv ψ (s + r₁))) volume := hi_1.add hi_2
  have hi_3 : Integrable (fun s : ℝ ↦ d * (greenKernel c d r₁ (t - s) * ψ (s + r₁))) volume :=
    (integrable_conv_of_exp_decay hσG hG_cont hG_dec h_sh0
      (Eventually.of_forall fun s ↦ hC₀ (s + r₁)) t).const_mul d
  have h_top : perronOp c d r₁
      (fun s : ℝ ↦ -ψ'' s + c * deriv ψ (s + r₁) + d * ψ (s + r₁)) t =
      -(∫ s : ℝ, greenKernel c d r₁ (t - s) * ψ'' s) +
        c * (∫ u : ℝ, greenKernel c d r₁ ((t + r₁) - u) * deriv ψ u) +
        d * (∫ u : ℝ, greenKernel c d r₁ ((t + r₁) - u) * ψ u) := by
    have hsplit : (fun s : ℝ ↦ greenKernel c d r₁ (t - s) *
        (-ψ'' s + c * deriv ψ (s + r₁) + d * ψ (s + r₁))) =
        fun s : ℝ ↦ (-(greenKernel c d r₁ (t - s) * ψ'' s) +
          c * (greenKernel c d r₁ (t - s) * deriv ψ (s + r₁))) +
          d * (greenKernel c d r₁ (t - s) * ψ (s + r₁)) := by ext s; ring
    have hsh_deriv : ∫ s : ℝ, greenKernel c d r₁ (t - s) * deriv ψ (s + r₁) =
        ∫ u : ℝ, greenKernel c d r₁ ((t + r₁) - u) * deriv ψ u := by
      have heq : (fun s : ℝ ↦ greenKernel c d r₁ (t - s) * deriv ψ (s + r₁)) =
          fun s : ℝ ↦ greenKernel c d r₁ ((t + r₁) - (s + r₁)) * deriv ψ (s + r₁) := by
        ext s; ring_nf
      rw [heq]
      exact integral_add_right_eq_self
        (fun u : ℝ ↦ greenKernel c d r₁ ((t + r₁) - u) * deriv ψ u) r₁
    have hsh_val : ∫ s : ℝ, greenKernel c d r₁ (t - s) * ψ (s + r₁) =
        ∫ u : ℝ, greenKernel c d r₁ ((t + r₁) - u) * ψ u := by
      have heq : (fun s : ℝ ↦ greenKernel c d r₁ (t - s) * ψ (s + r₁)) =
          fun s : ℝ ↦ greenKernel c d r₁ ((t + r₁) - (s + r₁)) * ψ (s + r₁) := by
        ext s; ring_nf
      rw [heq]
      exact integral_add_right_eq_self
        (fun u : ℝ ↦ greenKernel c d r₁ ((t + r₁) - u) * ψ u) r₁
    rw [perronOp_apply, hsplit, integral_add hi_12 hi_3, integral_add hi_1 hi_2,
      integral_neg, integral_const_mul, integral_const_mul, hsh_deriv, hsh_val]
  have hG_split : ∀ x : ℝ, ∀ {f : ℝ → ℝ}, AEStronglyMeasurable f volume →
      (∃ Cf, ∀ᵐ s ∂volume, |f s| ≤ Cf) →
      ∫ s : ℝ, greenKernel c d r₁ (x - s) * f s =
        (∫ s : ℝ, greenZeroKernel c d (x - s) * f s) +
          (∫ s : ℝ, greenDiff c d r₁ (x - s) * f s) := fun x {f} hf ⟨Cf, hCf⟩ ↦ by
    have i0 := integrable_greenZeroKernel_comp_sub_mul c d hd hf hCf x
    have idiff := integrable_conv_of_exp_decay (lt_min hσG hσ₀) hGD_cont hGD_dec hf hCf x
    have heq : (fun s : ℝ ↦ greenKernel c d r₁ (x - s) * f s) =
        fun s : ℝ ↦ greenZeroKernel c d (x - s) * f s + greenDiff c d r₁ (x - s) * f s := by
      ext s; rw [greenDiff_apply]; ring
    rw [heq, integral_add i0 idiff]
  have hibp_GD_ψ' : ∀ x : ℝ, ∫ s : ℝ, greenDiff c d r₁ (x - s) * deriv ψ s =
      ∫ s : ℝ, greenDiffDeriv c d r₁ (x - s) * ψ s := fun x ↦
    integral_conv_mul_deriv_of_exp_decay (lt_min hσG hσ₀) hσD hGD_cont hGDD_cont
      (hasDerivAt_greenDiff hd hne) hGD_dec hDD_dec hc1 hC₀ hC₁ x
  have hibp_GD_ψ'' : ∫ s : ℝ, greenDiff c d r₁ (t - s) * ψ'' s =
      ∫ s : ℝ, greenDiffDeriv c d r₁ (t - s) * deriv ψ s :=
    integral_conv_mul_weakSecondDeriv_of_exp_decay (lt_min hσG hσ₀) hσD hGD_cont hGDD_cont
      (hasDerivAt_greenDiff hd hne) hGD_dec hDD_dec hw0 t
  have hibp_GR_ψ' : ∫ s : ℝ, greenRem c d r₁ (t - s) * deriv ψ s =
      ∫ s : ℝ, greenRemDeriv c d r₁ (t - s) * ψ s :=
    integral_conv_mul_deriv_of_exp_decay (lt_min hσD hσ₀) hσR hGR_cont hGRD_cont
      (hasDerivAt_greenRem hd hne) hGR_dec hRD_dec hc1 hC₀ hC₁ t
  have hDD_split : ∫ s : ℝ, greenDiffDeriv c d r₁ (t - s) * deriv ψ s =
      (∫ s : ℝ, greenRem c d r₁ (t - s) * deriv ψ s) +
        c * (∫ s : ℝ, greenZeroKernel c d ((t + r₁) - s) * deriv ψ s) -
        c * (∫ s : ℝ, greenZeroKernel c d (t - s) * deriv ψ s) := by
    have i1 := integrable_conv_of_exp_decay (lt_min hσD hσ₀) hGR_cont hGR_dec hm_ψ'
      (Eventually.of_forall hC₁) t
    have i2 := (integrable_greenZeroKernel_comp_sub_mul c d hd hm_ψ'
      (Eventually.of_forall hC₁) (t + r₁)).const_mul c
    have i3 := (integrable_greenZeroKernel_comp_sub_mul c d hd hm_ψ'
      (Eventually.of_forall hC₁) t).const_mul c
    have i23 : Integrable (fun s : ℝ ↦
        c * (greenZeroKernel c d ((t + r₁) - s) * deriv ψ s) -
          c * (greenZeroKernel c d (t - s) * deriv ψ s)) volume := i2.sub i3
    have heq : (fun s : ℝ ↦ greenDiffDeriv c d r₁ (t - s) * deriv ψ s) =
        fun s : ℝ ↦ greenRem c d r₁ (t - s) * deriv ψ s +
          (c * (greenZeroKernel c d ((t + r₁) - s) * deriv ψ s) -
            c * (greenZeroKernel c d (t - s) * deriv ψ s)) := by
      ext s; rw [greenRem_apply, show t - s + r₁ = (t + r₁) - s by ring]; ring
    rw [heq, integral_add i1 i23, integral_sub i2 i3, integral_const_mul,
      integral_const_mul]; ring
  have hRD_split : ∫ s : ℝ, greenRemDeriv c d r₁ (t - s) * ψ s =
      c * (∫ s : ℝ, greenDiffDeriv c d r₁ ((t + r₁) - s) * ψ s) +
        d * (∫ s : ℝ, greenKernel c d r₁ ((t + r₁) - s) * ψ s) -
        d * (∫ s : ℝ, greenZeroKernel c d (t - s) * ψ s) := by
    have i1 := (integrable_conv_of_exp_decay hσD hGDD_cont hDD_dec hm_ψ
      (Eventually.of_forall hC₀) (t + r₁)).const_mul c
    have i2 := (integrable_conv_of_exp_decay hσG hG_cont hG_dec hm_ψ
      (Eventually.of_forall hC₀) (t + r₁)).const_mul d
    have i12 : Integrable (fun s : ℝ ↦
        c * (greenDiffDeriv c d r₁ ((t + r₁) - s) * ψ s) +
          d * (greenKernel c d r₁ ((t + r₁) - s) * ψ s)) volume := i1.add i2
    have i3 := (integrable_greenZeroKernel_comp_sub_mul c d hd hm_ψ
      (Eventually.of_forall hC₀) t).const_mul d
    have heq : (fun s : ℝ ↦ greenRemDeriv c d r₁ (t - s) * ψ s) =
        fun s : ℝ ↦ (c * (greenDiffDeriv c d r₁ ((t + r₁) - s) * ψ s) +
          d * (greenKernel c d r₁ ((t + r₁) - s) * ψ s)) -
          d * (greenZeroKernel c d (t - s) * ψ s) := by
      ext s; rw [greenRemDeriv_apply, show t - s + r₁ = (t + r₁) - s by ring]; ring
    rw [heq, integral_sub i12 i3, integral_add i1 i2,
      integral_const_mul, integral_const_mul, integral_const_mul]
  have h0_2 := integral_greenZeroKernel_mul_secondDeriv c d hd hw0 t
  rw [h_top, hG_split t hm_ψ'' ⟨M, hM⟩, hG_split (t + r₁) hm_ψ' ⟨C₁, Eventually.of_forall hC₁⟩,
    h0_2, hibp_GD_ψ'', hibp_GD_ψ' (t + r₁), hDD_split, hibp_GR_ψ', hRD_split]
  ring

/-- Total mass identity `∫ u, greenKernel c d r₁ u = d⁻¹` derived by applying
`perronOp_ibp_identity` to the constant function `ψ ≡ 1`. -/
theorem integral_greenKernel_of_decay {c d r₁ : ℝ} (hd : 0 < d)
    (hne : ∀ ξ : ℝ, greenDenom c d r₁ (ξ : ℂ) ≠ 0)
    (hdecG : ∃ σ > 0, ∃ K : ℝ, ∀ u : ℝ, |greenKernel c d r₁ u| ≤ K * Real.exp (-σ * |u|))
    (hdecDD : ∃ σ > 0, ∃ K : ℝ, ∀ u : ℝ, |greenDiffDeriv c d r₁ u| ≤ K * Real.exp (-σ * |u|))
    (hdecRD : ∃ σ > 0, ∃ K : ℝ, ∀ u : ℝ, |greenRemDeriv c d r₁ u| ≤ K * Real.exp (-σ * |u|)) :
    ∫ u : ℝ, greenKernel c d r₁ u = d⁻¹ := by
  have hw1 : HasWeakSecondDeriv (fun _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (0 : ℝ)) := by
    refine ⟨contDiff_const, ⟨1, fun _ ↦ by norm_num⟩,
      ⟨0, fun _ ↦ by simp⟩, locallyIntegrable_const 0, ⟨0, Eventually.of_forall fun _ ↦ by simp⟩,
      fun a b _ ↦ by simp⟩
  have hibp := perronOp_ibp_identity hd hne hdecG hdecDD hdecRD hw1 0
  have hderiv1 : ∀ s : ℝ, deriv (fun _ : ℝ ↦ (1 : ℝ)) s = 0 := fun s ↦ by simp
  have hG_int : Integrable (greenKernel c d r₁) volume := by
    rcases hdecG with ⟨σ, hσ, K, hdec⟩
    exact greenKernel_integrable_of_exp_decay hσ hne hdec
  have heq : perronOp c d r₁
      (fun s : ℝ ↦ -(0 : ℝ) + c * deriv (fun _ : ℝ ↦ (1 : ℝ)) (s + r₁) + d * 1) 0 =
      d * ∫ u : ℝ, greenKernel c d r₁ u := by
    rw [perronOp_apply]
    simp only [hderiv1, neg_zero, mul_zero, add_zero, zero_add, mul_one, zero_sub]
    rw [← integral_neg_eq_self (fun u : ℝ ↦ greenKernel c d r₁ u) volume,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ by ring)
  rw [heq] at hibp
  have hd0 : d ≠ 0 := hd.ne'
  calc ∫ u : ℝ, greenKernel c d r₁ u = d⁻¹ * (d * ∫ u : ℝ, greenKernel c d r₁ u) := by
        field_simp [hd0]
    _ = d⁻¹ * 1 := by rw [hibp]
    _ = d⁻¹ := mul_one _

/-- Uniqueness of bounded $BC^2$ solutions to `ψ''(t) - c ψ'(t + r₁) - d ψ(t + r₁) = -h(t)`:
any such `ψ` equals `perronOp c d r₁ h`. -/
theorem perronOp_unique_bounded {c d r₁ : ℝ} (hd : 0 < d)
    (hne : ∀ ξ : ℝ, greenDenom c d r₁ (ξ : ℂ) ≠ 0)
    (hdecG : ∃ σ > 0, ∃ K : ℝ, ∀ u : ℝ, |greenKernel c d r₁ u| ≤ K * Real.exp (-σ * |u|))
    (hdecDD : ∃ σ > 0, ∃ K : ℝ, ∀ u : ℝ, |greenDiffDeriv c d r₁ u| ≤ K * Real.exp (-σ * |u|))
    (hdecRD : ∃ σ > 0, ∃ K : ℝ, ∀ u : ℝ, |greenRemDeriv c d r₁ u| ≤ K * Real.exp (-σ * |u|))
    {ψ h : ℝ → ℝ} (hbc : IsBC2 ψ)
    (hode : ∀ t : ℝ, deriv (deriv ψ) t - c * deriv ψ (t + r₁) - d * ψ (t + r₁) = -h t)
    (t : ℝ) : ψ t = perronOp c d r₁ h t := by
  have hibp := perronOp_ibp_identity hd hne hdecG hdecDD hdecRD hbc.hasWeakSecondDeriv t
  have hfun : (fun s : ℝ ↦ -deriv (deriv ψ) s + c * deriv ψ (s + r₁) + d * ψ (s + r₁)) = h := by
    ext s; linarith [hode s]
  rw [hfun] at hibp
  exact hibp.symm

/-- Combined small-delay regime for `0 < c` and `0 < d`: yields `R₀ > 0` such that for all
`r₁ ∈ Ico 0 R₀`, `greenKernel c d r₁` is strictly positive, continuous, integrable with total
mass `d⁻¹`, satisfies exponential decay together with `greenDiffDeriv` and `greenRemDeriv`, and
yields the forward ODE inversion and weak-second-derivative IBP identity for `perronOp c d r₁`.
-/
theorem perron_small_delay_regime (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    ∃ R₀ > 0, ∀ r₁ ∈ Ico 0 R₀,
      (∀ t : ℝ, 0 < greenKernel c d r₁ t) ∧
      Continuous (greenKernel c d r₁) ∧
      Integrable (greenKernel c d r₁) volume ∧
      (∫ u : ℝ, greenKernel c d r₁ u = d⁻¹) ∧
      (∀ ξ : ℝ, greenDenom c d r₁ (ξ : ℂ) ≠ 0) ∧
      (∃ σ > 0, ∃ K > 0, ∀ u : ℝ, |greenKernel c d r₁ u| ≤ K * Real.exp (-σ * |u|)) ∧
      (∃ σ > 0, ∃ K > 0, ∀ u : ℝ, |greenDiffDeriv c d r₁ u| ≤ K * Real.exp (-σ * |u|)) ∧
      (∃ σ > 0, ∃ K > 0, ∀ u : ℝ, |greenRemDeriv c d r₁ u| ≤ K * Real.exp (-σ * |u|)) := by
  obtain ⟨R₁, hR₁, hpos⟩ := greenKernel_pos c d hc hd
  obtain ⟨R₂, hR₂, hne⟩ := greenDenom_real_ne_zero c d hd
  obtain ⟨R₃, hR₃, σG, hσG, KG, hKG, hdecG⟩ := greenKernel_exp_decay c d hc hd
  obtain ⟨R₄, hR₄, σD, hσD, KD, hKD, hdecDD⟩ := greenDiffDeriv_exp_decay c d hc hd
  obtain ⟨R₅, hR₅, σR, hσR, KR, hKR, hdecRD⟩ := greenRemDeriv_exp_decay c d hc hd
  set R₀ := min R₁ (min R₂ (min R₃ (min R₄ R₅)))
  have hR₀ : 0 < R₀ := lt_min hR₁ (lt_min hR₂ (lt_min hR₃ (lt_min hR₄ hR₅)))
  refine ⟨R₀, hR₀, fun r₁ hr₁ ↦ ?_⟩
  have hr₁_1 : r₁ ∈ Ico 0 R₁ := ⟨hr₁.1, lt_of_lt_of_le hr₁.2 (min_le_left _ _)⟩
  have hr₁_2 : r₁ ∈ Ico 0 R₂ :=
    ⟨hr₁.1, lt_of_lt_of_le hr₁.2 ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hr₁_3 : r₁ ∈ Ico 0 R₃ :=
    ⟨hr₁.1, lt_of_lt_of_le hr₁.2 ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))⟩
  have hr₁_4 : r₁ ∈ Ico 0 R₄ :=
    ⟨hr₁.1, lt_of_lt_of_le hr₁.2 ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))⟩
  have hr₁_5 : r₁ ∈ Ico 0 R₅ :=
    ⟨hr₁.1, lt_of_lt_of_le hr₁.2 ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))⟩
  refine ⟨hpos r₁ hr₁_1, greenKernel_continuous_of_ne_zero (hne r₁ hr₁_2),
    greenKernel_integrable_of_exp_decay hσG (hne r₁ hr₁_2) (hdecG r₁ hr₁_3),
    integral_greenKernel_of_decay hd (hne r₁ hr₁_2) ⟨σG, hσG, KG, hdecG r₁ hr₁_3⟩
      ⟨σD, hσD, KD, hdecDD r₁ hr₁_4⟩ ⟨σR, hσR, KR, hdecRD r₁ hr₁_5⟩,
    hne r₁ hr₁_2, ⟨σG, hσG, KG, hKG, hdecG r₁ hr₁_3⟩,
    ⟨σD, hσD, KD, hKD, hdecDD r₁ hr₁_4⟩, ⟨σR, hσR, KR, hKR, hdecRD r₁ hr₁_5⟩⟩

end

end Papers.arxiv_2304_04847
