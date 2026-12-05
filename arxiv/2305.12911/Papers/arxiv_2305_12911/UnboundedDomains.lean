module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anani Kwassi, "Analytical approximations in
   short times of exact operational solutions to reaction diffusion problems on bounded
   intervals", arXiv:2305.12911, https://arxiv.org/abs/2305.12911. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.DiffusionKernels
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.Basic
public import Papers.arxiv_2305_12911.DuhamelPrinciple
public import Papers.arxiv_2305_12911.FourierKernelTerms
public import Papers.arxiv_2305_12911.FourierRepresentation
public import Papers.arxiv_2305_12911.LaplaceDomain
public import Papers.arxiv_2305_12911.ShortTimeLaplace

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extensions to Whole-Line and Semi-Infinite Domains

Formalization under standard Lean axioms of the unbounded-domain extensions in Section 6.2
(`\label{sec:6}`, eqs. 56--57) of Kwassi Anani (2023):

1. **Whole-line extension ($l_1 = -\infty, l_2 = +\infty$)**: whole-line remainder and solution
   `wholeLineRemainder`, reduction of the Laplace operational solution `laplaceOperationalSol` to
   `R(x, p)` as $l_1 \to -\infty, l_2 \to +\infty$, convergence of the finite-interval remainder
   `remainderTerm` and full representation `fullIntegralRep` to `wholeLineRemainder`, and initial
   trace convergence $\lim_{t \to 0^+} r(x, t) = \varphi(x)$.
2. **Semi-infinite half-line extension ($l_1 = 0, l_2 = +\infty$, eqs. 56--57)**: semi-infinite
   Laplace solution `semiInfLaplaceSol` (eq. 56) as the $l_2 \to +\infty$ limit of
   `laplaceOperationalSol`, semi-infinite time-domain remainder `semiInfRemainder` (eq. 57) as the
   $l_2 \to +\infty$ limit of `remainderTerm`, and initial trace convergence for $x > 0$.

## Source correspondence

* Compiled `template.tex`, Section 6 (`\label{sec:6}`, eqs. 56--57
  and whole-line limit), `arXiv:2305.12911`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_12911

open Asymptotics Filter MeasureTheory Set Topology
open scoped ENNReal Interval

/-! ### Section 1: Whole-Line Reaction--Diffusion Extension ($l_1 = -\infty, l_2 = +\infty$) -/

/-- Whole-line remainder and solution $u(x, t) = r(x, t)$ obtained from the bounded-interval
representation when $l_1 = -\infty$ and $l_2 = +\infty$. -/
def wholeLineRemainder (a b : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (Real.exp (-b * t) / (2 * a * Real.sqrt (Real.pi * t))) *
      (∫ xi : ℝ, φ xi * Real.exp (-((xi - x) ^ 2) / (4 * a ^ 2 * t))) +
    (1 / (2 * a * Real.sqrt Real.pi)) *
      ∫ theta in (0 : ℝ)..t, ∫ xi : ℝ,
        (Real.exp (-b * (t - theta)) / Real.sqrt (t - theta)) *
          Real.exp (-((xi - x) ^ 2) / (4 * a ^ 2 * (t - theta))) * f xi theta

/-- Unfolding lemma for `wholeLineRemainder`. -/
theorem wholeLineRemainder_def (a b : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    wholeLineRemainder a b φ f x t =
      (Real.exp (-b * t) / (2 * a * Real.sqrt (Real.pi * t))) *
          (∫ xi : ℝ, φ xi * Real.exp (-((xi - x) ^ 2) / (4 * a ^ 2 * t))) +
        (1 / (2 * a * Real.sqrt Real.pi)) *
          ∫ theta in (0 : ℝ)..t, ∫ xi : ℝ,
            (Real.exp (-b * (t - theta)) / Real.sqrt (t - theta)) *
              Real.exp (-((xi - x) ^ 2) / (4 * a ^ 2 * (t - theta))) * f xi theta :=
  rfl

@[simp]
theorem wholeLineRemainder_zero_left (b : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    wholeLineRemainder 0 b φ f x t = 0 := by
  simp [wholeLineRemainder_def]

@[simp]
theorem wholeLineRemainder_zero_data (a b x t : ℝ) :
    wholeLineRemainder a b (fun _ ↦ 0) (fun _ _ ↦ 0) x t = 0 := by
  simp [wholeLineRemainder_def]

@[simp]
theorem wholeLineRemainder_zero_time (a b : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x : ℝ) :
    wholeLineRemainder a b φ f x 0 = 0 := by
  simp [wholeLineRemainder_def]

/-- Rewriting `wholeLineRemainder` in terms of `heatGreenKernel`. -/
theorem wholeLineRemainder_eq_heatGreenKernel (a b : ℝ) (φ : ℝ → ℝ)
    (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    wholeLineRemainder a b φ f x t =
      (∫ xi : ℝ, heatGreenKernel a b x xi t * φ xi) +
        ∫ theta in (0 : ℝ)..t, ∫ xi : ℝ, heatGreenKernel a b x xi (t - theta) * f xi theta := by
  rw [wholeLineRemainder_def, ← integral_const_mul]
  congr 1
  · refine integral_congr_ae (Eventually.of_forall fun xi ↦ ?_)
    dsimp only
    rw [heatGreenKernel_def]
    ring
  · rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun theta _ ↦ ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun xi ↦ ?_)
    dsimp only
    rw [heatGreenKernel_def, Real.sqrt_mul Real.pi_pos.le (t - theta)]
    ring

private lemma tendsto_chi_sub_left_atTop {a b x p : ℝ} (ha : 0 < a) (hbp : 0 < b + p) :
    Tendsto (fun l₂ : ℝ ↦ chi a b (l₂ - x) p) atTop (𝓝 0) := by
  have hc : 0 < Real.sqrt (b + p) / a := div_pos (Real.sqrt_pos.mpr hbp) ha
  have harg : Tendsto (fun l₂ : ℝ ↦ -(l₂ - x) * Real.sqrt (b + p) / a) atTop atBot := by
    have hsub : Tendsto (fun l₂ : ℝ ↦ l₂ - x) atTop atTop :=
      tendsto_atTop.mpr fun B ↦ (eventually_ge_atTop (B + x)).mono fun l₂ hl₂ ↦ by linarith
    have hmul : Tendsto (fun l₂ : ℝ ↦ (l₂ - x) * (Real.sqrt (b + p) / a)) atTop atTop :=
      hsub.atTop_mul_const hc
    exact (tendsto_neg_atBot_iff.mpr hmul).congr fun l₂ ↦ by ring
  exact (Real.tendsto_exp_atBot.comp harg).congr fun l₂ ↦ (chi_def a b (l₂ - x) p).symm

private lemma tendsto_chi_left_sub_atBot {a b x p : ℝ} (ha : 0 < a) (hbp : 0 < b + p) :
    Tendsto (fun l₁ : ℝ ↦ chi a b (x - l₁) p) atBot (𝓝 0) := by
  have hc : 0 < Real.sqrt (b + p) / a := div_pos (Real.sqrt_pos.mpr hbp) ha
  have harg : Tendsto (fun l₁ : ℝ ↦ -(x - l₁) * Real.sqrt (b + p) / a) atBot atBot := by
    have htop : Tendsto (fun l₁ : ℝ ↦ x - l₁) atBot atTop :=
      tendsto_atTop.mpr fun B ↦ (eventually_le_atBot (x - B)).mono fun l₁ hl₁ ↦ by linarith
    have hmul : Tendsto (fun l₁ : ℝ ↦ (x - l₁) * (Real.sqrt (b + p) / a)) atBot atTop :=
      htop.atTop_mul_const hc
    exact (tendsto_neg_atBot_iff.mpr hmul).congr fun l₁ ↦ by ring
  exact (Real.tendsto_exp_atBot.comp harg).congr fun l₁ ↦ (chi_def a b (x - l₁) p).symm

private lemma tendsto_bdd_mul_nhds_zero {α : Type*} {F : Filter α} {f g : α → ℝ}
    (hf : ∃ M, ∀ᶠ z in F, |f z| ≤ M) (hg : Tendsto g F (𝓝 0)) :
    Tendsto (fun z ↦ f z * g z) F (𝓝 0) := by
  obtain ⟨M, hM⟩ := hf
  have h0 : Tendsto (fun z ↦ max M 0 * |g z|) F (𝓝 0) := by
    simpa only [mul_zero, abs_zero] using hg.abs.const_mul (max M 0)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0)
  filter_upwards [hM] with z hz
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hz.trans (le_max_left M 0)) (abs_nonneg _)

/-- Whole-line Laplace-domain reduction: as $l_1 \to -\infty$ and $l_2 \to +\infty$ with bounded
boundary traces and fluxes, `laplaceOperationalSol` (eq. 27) converges to $R(x, p)$. -/
theorem tendsto_laplaceOperationalSol_wholeLine {a b α₁ β₁ α₂ β₂ x p : ℝ}
    (ha : 0 < a) (hbp : 0 < b + p) (R : ℝ → ℝ → ℝ)
    (U₁ U₂ Ux₁ Ux₂ : ℝ → ℝ)
    (hU₁ : ∃ M, ∀ᶠ l₁ in atBot, |U₁ l₁| ≤ M)
    (hU₂ : ∃ M, ∀ᶠ l₂ in atTop, |U₂ l₂| ≤ M)
    (hUx₁ : ∃ M, ∀ᶠ l₁ in atBot, |Ux₁ l₁| ≤ M)
    (hUx₂ : ∃ M, ∀ᶠ l₂ in atTop, |Ux₂ l₂| ≤ M) :
    Tendsto
      (fun l : ℝ × ℝ ↦
        laplaceOperationalSol ⟨a, b, l.1, l.2, α₁, β₁, α₂, β₂⟩ R
          (fun _ ↦ U₁ l.1) (fun _ ↦ U₂ l.2) (fun _ ↦ Ux₁ l.1) (fun _ ↦ Ux₂ l.2) x p)
      (atBot ×ˢ atTop) (𝓝 (R x p)) := by
  have hchi2 : Tendsto (fun l : ℝ × ℝ ↦ chi a b (l.2 - x) p) (atBot ×ˢ atTop) (𝓝 0) :=
    (tendsto_chi_sub_left_atTop ha hbp).comp tendsto_snd
  have hchi1 : Tendsto (fun l : ℝ × ℝ ↦ chi a b (x - l.1) p) (atBot ×ˢ atTop) (𝓝 0) :=
    (tendsto_chi_left_sub_atBot ha hbp).comp tendsto_fst
  have h1 : Tendsto (fun l : ℝ × ℝ ↦ Ux₂ l.2 * chi a b (l.2 - x) p) (atBot ×ˢ atTop) (𝓝 0) :=
    tendsto_bdd_mul_nhds_zero ⟨hUx₂.choose, tendsto_snd.eventually hUx₂.choose_spec⟩ hchi2
  have h2 : Tendsto (fun l : ℝ × ℝ ↦ Ux₁ l.1 * chi a b (x - l.1) p) (atBot ×ˢ atTop) (𝓝 0) :=
    tendsto_bdd_mul_nhds_zero ⟨hUx₁.choose, tendsto_fst.eventually hUx₁.choose_spec⟩ hchi1
  have h3 : Tendsto (fun l : ℝ × ℝ ↦ U₂ l.2 * chi a b (l.2 - x) p) (atBot ×ˢ atTop) (𝓝 0) :=
    tendsto_bdd_mul_nhds_zero ⟨hU₂.choose, tendsto_snd.eventually hU₂.choose_spec⟩ hchi2
  have h4 : Tendsto (fun l : ℝ × ℝ ↦ U₁ l.1 * chi a b (x - l.1) p) (atBot ×ˢ atTop) (𝓝 0) :=
    tendsto_bdd_mul_nhds_zero ⟨hU₁.choose, tendsto_fst.eventually hU₁.choose_spec⟩ hchi1
  have hsum := (((h1.sub h2).const_mul (a / (2 * Real.sqrt (b + p)))).add
    ((h3.add h4).const_mul (1 / 2 : ℝ))).add (tendsto_const_nhds (x := R x p))
  simp only [sub_zero, add_zero, mul_zero, zero_add] at hsum
  refine hsum.congr' (Eventually.of_forall fun l ↦ ?_)
  dsimp only
  rw [laplaceOperationalSol_def]

private lemma integrable_heatGreenKernel_mul_of_integrable {a b x t : ℝ}
    (ha : 0 < a) (_ht : 0 < t) {φ : ℝ → ℝ} (hφ : Integrable φ) :
    Integrable (fun xi : ℝ ↦ heatGreenKernel a b x xi t * φ xi) := by
  have hker_cont : Continuous fun xi : ℝ ↦ heatGreenKernel a b x xi t := by
    simp_rw [heatGreenKernel_def]
    fun_prop
  refine (hφ.norm.const_mul (Real.exp (-b * t) / (2 * a * Real.sqrt (Real.pi * t)))).mono'
    (hker_cont.aestronglyMeasurable.mul hφ.1) ?_
  filter_upwards with xi
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatGreenKernel_nonneg ha.le b x xi t),
    Real.norm_eq_abs, heatGreenKernel_def]
  have hexp1 : Real.exp (-((xi - x) ^ 2) / (4 * a ^ 2 * t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hpre : 0 ≤ Real.exp (-b * t) / (2 * a * Real.sqrt (Real.pi * t)) := by positivity
  calc (Real.exp (-b * t) / (2 * a * Real.sqrt (Real.pi * t))) *
        Real.exp (-((xi - x) ^ 2) / (4 * a ^ 2 * t)) * |φ xi|
      ≤ (Real.exp (-b * t) / (2 * a * Real.sqrt (Real.pi * t))) * 1 * |φ xi| := by gcongr
    _ = (Real.exp (-b * t) / (2 * a * Real.sqrt (Real.pi * t))) * |φ xi| := by ring

private lemma integrable_prod_heatGreenKernel_mul {a b x t M : ℝ}
    (ha : 0 < a) (_ht : 0 < t) (hM : 0 ≤ M) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hf_bdd : ∀ xi theta : ℝ, |f xi theta| ≤ M) :
    Integrable (fun p : ℝ × ℝ ↦ heatGreenKernel a b x p.2 (t - p.1) * f p.2 p.1)
      ((volume.restrict (Set.Ioo 0 t)).prod volume) := by
  let μt : Measure ℝ := volume.restrict (Set.Ioo 0 t)
  let ν₀ : Measure (ℝ × ℝ) := μt.prod volume
  let G : ℝ × ℝ → ℝ := fun p ↦ heatGreenKernel a b x p.2 (t - p.1) * f p.2 p.1
  have hG_meas : AEStronglyMeasurable G ν₀ := by
    have h1 : Measurable (fun p : ℝ × ℝ ↦ heatGreenKernel a b x p.2 (t - p.1)) := by
      simp_rw [heatGreenKernel_def]
      fun_prop
    have h2 : Measurable (fun p : ℝ × ℝ ↦ f p.2 p.1) := hf_meas.comp measurable_swap
    exact (h1.mul h2).aestronglyMeasurable
  refine ⟨hG_meas, ?_⟩
  have h_lint_eq : (∫⁻ p : ℝ × ℝ, ‖G p‖ₑ ∂ν₀) =
      ∫⁻ theta : ℝ, ∫⁻ xi : ℝ, ‖G (theta, xi)‖ₑ ∂volume ∂μt :=
    lintegral_prod _ hG_meas.aemeasurable.eNorm
  have h_inner : ∀ theta ∈ Set.Ioo (0 : ℝ) t,
      (∫⁻ xi : ℝ, ‖G (theta, xi)‖ₑ ∂volume) ≤ ENNReal.ofReal (M * Real.exp (|b| * t)) := by
    intro theta htheta
    have hτ : 0 < t - theta := sub_pos.mpr htheta.2
    have hle1 : (∫⁻ xi : ℝ, ‖G (theta, xi)‖ₑ ∂volume) ≤
        ∫⁻ xi : ℝ, ENNReal.ofReal (M * heatGreenKernel a b x xi (t - theta)) ∂volume := by
      refine lintegral_mono fun xi ↦ ?_
      dsimp only [G]
      rw [Real.eNorm_eq_ofReal_abs, abs_mul,
        abs_of_nonneg (heatGreenKernel_nonneg ha.le b x xi (t - theta)), mul_comm]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hf_bdd xi theta)
        (heatGreenKernel_nonneg ha.le b x xi (t - theta)))
    have hker_int := (integrable_heatGreenKernel ha hτ b x).const_mul M
    have hker_nn : ∀ xi : ℝ, 0 ≤ M * heatGreenKernel a b x xi (t - theta) := fun xi ↦
      mul_nonneg hM (heatGreenKernel_nonneg ha.le b x xi (t - theta))
    have hofreal : (∫⁻ xi : ℝ, ENNReal.ofReal (M * heatGreenKernel a b x xi (t - theta)) ∂volume) =
        ENNReal.ofReal (M * Real.exp (-b * (t - theta))) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hker_int (Eventually.of_forall hker_nn),
        integral_const_mul, integral_heatGreenKernel_univ ha hτ b x]
    have hexp_le : M * Real.exp (-b * (t - theta)) ≤ M * Real.exp (|b| * t) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM
      calc -b * (t - theta) ≤ |-b * (t - theta)| := le_abs_self _
        _ = |b| * (t - theta) := by rw [abs_mul, abs_neg, abs_of_pos hτ]
        _ ≤ |b| * t := mul_le_mul_of_nonneg_left (by linarith [htheta.1]) (abs_nonneg b)
    exact hle1.trans (hofreal.le.trans (ENNReal.ofReal_le_ofReal hexp_le))
  have h_outer : (∫⁻ theta : ℝ, ∫⁻ xi : ℝ, ‖G (theta, xi)‖ₑ ∂volume ∂μt) ≤
      ENNReal.ofReal t * ENNReal.ofReal (M * Real.exp (|b| * t)) := by
    calc (∫⁻ theta : ℝ, ∫⁻ xi : ℝ, ‖G (theta, xi)‖ₑ ∂volume ∂μt)
        ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (M * Real.exp (|b| * t)) ∂μt :=
          lintegral_mono_ae
            ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall h_inner))
      _ = ENNReal.ofReal (M * Real.exp (|b| * t)) * μt Set.univ := lintegral_const _
      _ = ENNReal.ofReal t * ENNReal.ofReal (M * Real.exp (|b| * t)) := by
          dsimp only [μt]
          rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, mul_comm]
  rw [HasFiniteIntegral, h_lint_eq]
  exact h_outer.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

/-- Whole-line limit of `remainderTerm a b l₁ l₂ φ f x t` as $l_1 \to -\infty$ and
$l_2 \to +\infty$. -/
theorem tendsto_remainderTerm_wholeLine {a b x t M : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hM : 0 ≤ M)
    {φ : ℝ → ℝ} (hφ : Integrable φ)
    {f : ℝ → ℝ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_bdd : ∀ xi theta : ℝ, |f xi theta| ≤ M) :
    Tendsto (fun l : ℝ × ℝ ↦ remainderTerm a b l.1 l.2 φ f x t)
      (atBot ×ˢ atTop) (𝓝 (wholeLineRemainder a b φ f x t)) := by
  let g : ℝ → ℝ := fun xi ↦ heatGreenKernel a b x xi t * φ xi
  have hg_int : Integrable g := integrable_heatGreenKernel_mul_of_integrable ha ht hφ
  have h_init_eq : ∀ {l₁ l₂ : ℝ}, l₁ ≤ l₂ →
      fitInitialTerm a b l₁ l₂ φ x t = ∫ xi : ℝ, (Set.Ioc l₁ l₂).indicator g xi := by
    intro l₁ l₂ hl
    rw [fitInitialTerm_eq_integral_heatGreenKernel, intervalIntegral.integral_of_le hl,
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun xi ↦ ?_)
    by_cases hxi : xi ∈ Set.Ioc l₁ l₂ <;> simp [g, hxi, mul_comm]
  have h_init_lim : Tendsto (fun l : ℝ × ℝ ↦ fitInitialTerm a b l.1 l.2 φ x t)
      (atBot ×ˢ atTop) (𝓝 (∫ xi : ℝ, g xi)) := by
    have hdom : Tendsto (fun l : ℝ × ℝ ↦ ∫ xi : ℝ, (Set.Ioc l.1 l.2).indicator g xi)
        (atBot ×ˢ atTop) (𝓝 (∫ xi : ℝ, g xi)) := by
      refine tendsto_integral_filter_of_dominated_convergence (bound := fun xi ↦ ‖g xi‖)
        ?_ ?_ hg_int.norm ?_
      · exact Eventually.of_forall fun l ↦ hg_int.1.indicator measurableSet_Ioc
      · exact Eventually.of_forall fun l ↦ Eventually.of_forall fun xi ↦
          norm_indicator_le_norm_self g xi
      · filter_upwards with xi
        have hev : ∀ᶠ l : ℝ × ℝ in atBot ×ˢ atTop, l.1 < xi ∧ xi ≤ l.2 :=
          (eventually_lt_atBot xi).prod_mk (eventually_ge_atTop xi)
        refine tendsto_const_nhds.congr' (hev.mono fun l hl ↦ ?_)
        dsimp only
        rw [Set.indicator_of_mem hl]
    refine hdom.congr' ?_
    have hle : ∀ᶠ l : ℝ × ℝ in atBot ×ˢ atTop, l.1 ≤ l.2 :=
      ((eventually_le_atBot (0 : ℝ)).prod_mk (eventually_ge_atTop (0 : ℝ))).mono
        fun l hl ↦ hl.1.trans hl.2
    exact hle.mono fun l hl ↦ (h_init_eq hl).symm
  let μt : Measure ℝ := volume.restrict (Set.Ioo 0 t)
  let ν₀ : Measure (ℝ × ℝ) := μt.prod volume
  let G : ℝ × ℝ → ℝ := fun p ↦ heatGreenKernel a b x p.2 (t - p.1) * f p.2 p.1
  have hG_int : Integrable G ν₀ := integrable_prod_heatGreenKernel_mul ha ht hM hf_meas hf_bdd
  have h_duh_eq : ∀ {l₁ l₂ : ℝ}, l₁ ≤ l₂ →
      duhamelTerm a b l₁ l₂ f x t =
        ∫ p : ℝ × ℝ, (Set.univ ×ˢ Set.Ioc l₁ l₂).indicator G p ∂ν₀ := by
    intro l₁ l₂ hl
    let μx : Measure ℝ := volume.restrict (Set.Ioc l₁ l₂)
    have hG_sub : Integrable G (μt.prod μx) :=
      hG_int.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
    have hinter : (Set.univ ×ˢ Set.Ioc l₁ l₂) ∩ (Set.Ioo 0 t ×ˢ Set.univ) =
        Set.Ioo 0 t ×ˢ Set.Ioc l₁ l₂ := by
      ext p; simp [and_comm]
    have hrest : (μt.prod μx) = ν₀.restrict (Set.univ ×ˢ Set.Ioc l₁ l₂) := by
      dsimp only [ν₀, μt, μx]
      rw [Measure.prod_restrict (Set.Ioo 0 t) (Set.Ioc l₁ l₂)]
      symm
      calc ((volume.restrict (Set.Ioo 0 t)).prod volume).restrict (Set.univ ×ˢ Set.Ioc l₁ l₂)
          = ((volume.restrict (Set.Ioo 0 t)).prod (volume.restrict Set.univ)).restrict
              (Set.univ ×ˢ Set.Ioc l₁ l₂) := by rw [Measure.restrict_univ]
        _ = ((volume.prod volume).restrict (Set.Ioo 0 t ×ˢ Set.univ)).restrict
              (Set.univ ×ˢ Set.Ioc l₁ l₂) := by rw [Measure.prod_restrict]
        _ = (volume.prod volume).restrict (Set.Ioo 0 t ×ˢ Set.Ioc l₁ l₂) := by
              rw [Measure.restrict_restrict (MeasurableSet.univ.prod measurableSet_Ioc), hinter]
    rw [integral_indicator (MeasurableSet.univ.prod measurableSet_Ioc), ← hrest,
      integral_prod _ hG_sub]
    dsimp only [μt, μx, G]
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ht.le,
      duhamelTerm_def]
    refine intervalIntegral.integral_congr fun theta _ ↦ ?_
    exact intervalIntegral.integral_of_le hl
  have h_duh_lim : Tendsto (fun l : ℝ × ℝ ↦ duhamelTerm a b l.1 l.2 f x t)
      (atBot ×ˢ atTop) (𝓝 (∫ theta in (0 : ℝ)..t, ∫ xi : ℝ, G (theta, xi))) := by
    have hprod_eq : (∫ p : ℝ × ℝ, G p ∂ν₀) =
        ∫ theta in (0 : ℝ)..t, ∫ xi : ℝ, G (theta, xi) := by
      rw [integral_prod _ hG_int]
      dsimp only [μt]
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ht.le]
    rw [← hprod_eq]
    have hdom : Tendsto
        (fun l : ℝ × ℝ ↦ ∫ p : ℝ × ℝ, (Set.univ ×ˢ Set.Ioc l.1 l.2).indicator G p ∂ν₀)
        (atBot ×ˢ atTop) (𝓝 (∫ p : ℝ × ℝ, G p ∂ν₀)) := by
      refine tendsto_integral_filter_of_dominated_convergence (bound := fun p ↦ ‖G p‖)
        ?_ ?_ hG_int.norm ?_
      · exact Eventually.of_forall fun l ↦
          hG_int.1.indicator (MeasurableSet.univ.prod measurableSet_Ioc)
      · exact Eventually.of_forall fun l ↦ Eventually.of_forall fun p ↦
          norm_indicator_le_norm_self G p
      · filter_upwards with p
        have hev : ∀ᶠ l : ℝ × ℝ in atBot ×ˢ atTop, l.1 < p.2 ∧ p.2 ≤ l.2 :=
          (eventually_lt_atBot p.2).prod_mk (eventually_ge_atTop p.2)
        refine tendsto_const_nhds.congr' (hev.mono fun l hl ↦ ?_)
        dsimp only
        rw [Set.indicator_of_mem (Set.mem_prod.mpr ⟨Set.mem_univ _, hl⟩)]
    refine hdom.congr' ?_
    have hle : ∀ᶠ l : ℝ × ℝ in atBot ×ˢ atTop, l.1 ≤ l.2 :=
      ((eventually_le_atBot (0 : ℝ)).prod_mk (eventually_ge_atTop (0 : ℝ))).mono
        fun l hl ↦ hl.1.trans hl.2
    exact hle.mono fun l hl ↦ (h_duh_eq hl).symm
  have hsum := h_init_lim.add h_duh_lim
  have hlim_eq : (∫ xi : ℝ, g xi) + ∫ theta in (0 : ℝ)..t, ∫ xi : ℝ, G (theta, xi) =
      wholeLineRemainder a b φ f x t := by
    rw [wholeLineRemainder_eq_heatGreenKernel]
  rw [hlim_eq] at hsum
  refine hsum.congr' (Eventually.of_forall fun l ↦ ?_)
  dsimp only
  rw [remainderTerm_def]

private lemma intervalIntegrable_mul_heatSingleLayerKernel_of_bdd {a b t M : ℝ}
    (ha : 0 < a) (ht : 0 ≤ t) (hM : 0 ≤ M) (c : ℝ)
    {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable (fun eta ↦ g (t - eta))
      (volume.restrict (Set.Ioc 0 t)))
    (hg_bdd : ∀ eta ∈ Set.Ioc 0 t, |g (t - eta)| ≤ M) :
    IntervalIntegrable
      (fun eta ↦ g (t - eta) * LaplaceTransform.heatSingleLayerKernel a b c eta)
      volume 0 t := by
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr ?_
  let bound : ℝ → ℝ := fun eta ↦
    M * ((a / (2 * Real.sqrt Real.pi)) * Real.exp (|b| * t) * eta ^ (-1 / 2 : ℝ))
  have hbound_int : IntegrableOn bound (Set.Ioc 0 t) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    exact ((intervalIntegral.intervalIntegrable_rpow' (r := -1 / 2) (by norm_num)).const_mul
      ((a / (2 * Real.sqrt Real.pi)) * Real.exp (|b| * t))).const_mul M
  have hk_meas : AEStronglyMeasurable (fun eta ↦ LaplaceTransform.heatSingleLayerKernel a b c eta)
      (volume.restrict (Set.Ioc 0 t)) :=
    ((continuousOn_heatSingleLayerKernel ha).aestronglyMeasurable measurableSet_Ioi).mono_set
      fun eta heta ↦ heta.1
  refine hbound_int.mono' (hg_meas.mul hk_meas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with eta heta
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hg_bdd eta heta)
    (abs_heatSingleLayerKernel_le (a := a) (b := b) (c := c) ha heta.1 heta.2)
    (abs_nonneg _) hM

private lemma intervalIntegrable_mul_heatDoubleLayerKernel_of_bdd {a b t M : ℝ}
    (ha : 0 < a) (ht : 0 ≤ t) (hM : 0 ≤ M) {c : ℝ} (hc : c ≠ 0)
    {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable (fun eta ↦ g (t - eta))
      (volume.restrict (Set.Ioc 0 t)))
    (hg_bdd : ∀ eta ∈ Set.Ioc 0 t, |g (t - eta)| ≤ M) :
    IntervalIntegrable
      (fun eta ↦ g (t - eta) * LaplaceTransform.heatDoubleLayerKernel a b c eta)
      volume 0 t := by
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr ?_
  let bound : ℝ → ℝ := fun _ ↦
    M * ((8 * a ^ 2 / (Real.sqrt Real.pi * c ^ 2)) * Real.exp (|b| * t))
  have hbound_int : IntegrableOn bound (Set.Ioc 0 t) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hk_meas : AEStronglyMeasurable (fun eta ↦ LaplaceTransform.heatDoubleLayerKernel a b c eta)
      (volume.restrict (Set.Ioc 0 t)) :=
    ((continuousOn_heatDoubleLayerKernel ha).aestronglyMeasurable measurableSet_Ioi).mono_set
      fun eta heta ↦ heta.1
  refine hbound_int.mono' (hg_meas.mul hk_meas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with eta heta
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hg_bdd eta heta)
    (abs_heatDoubleLayerKernel_le (a := a) (b := b) (c := c) ha hc heta.1 heta.2)
    (abs_nonneg _) hM

private lemma tendsto_singleLayer_right_atTop {a b x t M : ℝ}
    (ha : 0 < a) (ht : 0 ≤ t) (hM : 0 ≤ M)
    (g : ℝ → ℝ → ℝ) (hg_meas : ∀ l₂, AEStronglyMeasurable (fun eta ↦ g l₂ (t - eta))
      (volume.restrict (Set.Ioc 0 t)))
    (hg_bdd : ∀ l₂, ∀ eta ∈ Set.Ioc 0 t, |g l₂ (t - eta)| ≤ M) :
    Tendsto (fun l₂ : ℝ ↦
        ∫ eta in (0 : ℝ)..t,
          g l₂ (t - eta) * LaplaceTransform.heatSingleLayerKernel a b (l₂ - x) eta)
      atTop (𝓝 0) := by
  let bound : ℝ → ℝ := fun eta ↦
    M * ((a / (2 * Real.sqrt Real.pi)) * Real.exp (|b| * t) * eta ^ (-1 / 2 : ℝ))
  have hbound_int : IntegrableOn bound (Set.Ioc 0 t) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    exact ((intervalIntegral.intervalIntegrable_rpow' (r := -1 / 2) (by norm_num)).const_mul
      ((a / (2 * Real.sqrt Real.pi)) * Real.exp (|b| * t))).const_mul M
  have hdom : Tendsto (fun l₂ : ℝ ↦
      ∫ eta in Set.Ioc 0 t,
        g l₂ (t - eta) * LaplaceTransform.heatSingleLayerKernel a b (l₂ - x) eta)
      atTop (𝓝 (∫ _ : ℝ in Set.Ioc 0 t, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (bound := bound) ?_ ?_ hbound_int ?_
    · refine Eventually.of_forall fun l₂ ↦ (hg_meas l₂).mul ?_
      exact ((continuousOn_heatSingleLayerKernel ha).aestronglyMeasurable
        measurableSet_Ioi).mono_set
        fun eta heta ↦ heta.1
    · refine Eventually.of_forall fun l₂ ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with eta heta
      rw [Real.norm_eq_abs, abs_mul]
      have hk := abs_heatSingleLayerKernel_le (a := a) (b := b) (c := l₂ - x) ha heta.1 heta.2
      exact mul_le_mul (hg_bdd l₂ eta heta) hk (abs_nonneg _) hM
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with eta heta
      have heta_pos : 0 < eta := heta.1
      have harg : Tendsto (fun l₂ : ℝ ↦ -((l₂ - x) ^ 2) / (4 * a ^ 2 * eta)) atTop atBot := by
        have hsub : Tendsto (fun l₂ : ℝ ↦ l₂ - x) atTop atTop :=
          tendsto_atTop.mpr fun B ↦ (eventually_ge_atTop (B + x)).mono fun l₂ hl₂ ↦ by linarith
        have hsq : Tendsto (fun l₂ : ℝ ↦ (l₂ - x) ^ 2) atTop atTop :=
          (tendsto_pow_atTop two_ne_zero).comp hsub
        have hdiv := hsq.atTop_mul_const
          (inv_pos.mpr (mul_pos (by norm_num : (0 : ℝ) < 4)
            (mul_pos (sq_pos_of_pos ha) heta_pos)))
        exact (tendsto_neg_atBot_iff.mpr hdiv).congr fun l₂ ↦ by ring
      have hbase : Tendsto (fun l₂ : ℝ ↦
          (a * Real.exp (-b * eta) / (2 * Real.sqrt (Real.pi * eta))) *
            Real.exp (-((l₂ - x) ^ 2) / (4 * a ^ 2 * eta))) atTop (𝓝 0) := by
        simpa only [Function.comp_apply, mul_zero] using
          (Real.tendsto_exp_atBot.comp harg).const_mul _
      refine tendsto_bdd_mul_nhds_zero
        ⟨M, Eventually.of_forall fun l₂ ↦ hg_bdd l₂ eta heta⟩ ?_
      refine hbase.congr' (Eventually.of_forall fun l₂ ↦ ?_)
      dsimp only
      rw [LaplaceTransform.heatSingleLayerKernel_def,
        show -b * eta - (l₂ - x) ^ 2 / (4 * a ^ 2 * eta) =
          -b * eta + -((l₂ - x) ^ 2) / (4 * a ^ 2 * eta) from by ring, Real.exp_add]
      ring
  rw [integral_zero] at hdom
  exact hdom.congr' (Eventually.of_forall fun l₂ ↦ (intervalIntegral.integral_of_le ht).symm)

private lemma tendsto_doubleLayer_right_atTop {a b x t M : ℝ}
    (ha : 0 < a) (ht : 0 ≤ t) (hM : 0 ≤ M)
    (g : ℝ → ℝ → ℝ) (hg_meas : ∀ l₂, AEStronglyMeasurable (fun eta ↦ g l₂ (t - eta))
      (volume.restrict (Set.Ioc 0 t)))
    (hg_bdd : ∀ l₂, ∀ eta ∈ Set.Ioc 0 t, |g l₂ (t - eta)| ≤ M) :
    Tendsto (fun l₂ : ℝ ↦
        ∫ eta in (0 : ℝ)..t,
          g l₂ (t - eta) * LaplaceTransform.heatDoubleLayerKernel a b (l₂ - x) eta)
      atTop (𝓝 0) := by
  let bound : ℝ → ℝ := fun _ ↦ M * ((8 * a ^ 2 / Real.sqrt Real.pi) * Real.exp (|b| * t))
  have hbound_int : IntegrableOn bound (Set.Ioc 0 t) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hdom : Tendsto (fun l₂ : ℝ ↦
      ∫ eta in Set.Ioc 0 t,
        g l₂ (t - eta) * LaplaceTransform.heatDoubleLayerKernel a b (l₂ - x) eta)
      atTop (𝓝 (∫ _ : ℝ in Set.Ioc 0 t, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (bound := bound) ?_ ?_ hbound_int ?_
    · refine Eventually.of_forall fun l₂ ↦ (hg_meas l₂).mul ?_
      exact ((continuousOn_heatDoubleLayerKernel ha).aestronglyMeasurable
        measurableSet_Ioi).mono_set
        fun eta heta ↦ heta.1
    · filter_upwards [eventually_ge_atTop (x + 1)] with l₂ hl₂
      have h1 : 1 ≤ l₂ - x := by linarith
      have hc0 : l₂ - x ≠ 0 := by linarith
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with eta heta
      rw [Real.norm_eq_abs, abs_mul]
      have hk := abs_heatDoubleLayerKernel_le (a := a) (b := b) (c := l₂ - x) ha hc0 heta.1 heta.2
      have hsq1 : 1 ≤ (l₂ - x) ^ 2 := one_le_pow₀ h1
      have hk' : |LaplaceTransform.heatDoubleLayerKernel a b (l₂ - x) eta| ≤
          (8 * a ^ 2 / Real.sqrt Real.pi) * Real.exp (|b| * t) := by
        refine hk.trans ?_
        have hdiv :
            8 * a ^ 2 / (Real.sqrt Real.pi * (l₂ - x) ^ 2) ≤ 8 * a ^ 2 / Real.sqrt Real.pi := by
          have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
          exact div_le_div_of_nonneg_left (by positivity) hpi (le_mul_of_one_le_right hpi.le hsq1)
        exact mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le
      exact mul_le_mul (hg_bdd l₂ eta heta) hk' (abs_nonneg _) hM
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with eta heta
      have heta_pos : 0 < eta := heta.1
      have hlin_exp : Tendsto
          (fun l₂ : ℝ ↦ (l₂ - x) * Real.exp (-((l₂ - x) ^ 2) / (4 * a ^ 2 * eta)))
          atTop (𝓝 0) := by
        have hsub : Tendsto (fun l₂ : ℝ ↦ l₂ - x) atTop atTop :=
          tendsto_atTop.mpr fun B ↦ (eventually_ge_atTop (B + x)).mono fun l₂ hl₂ ↦ by linarith
        have hsc : Tendsto (fun l₂ : ℝ ↦ (l₂ - x) / (2 * a * Real.sqrt eta)) atTop atTop :=
          hsub.atTop_mul_const
            (inv_pos.mpr (mul_pos (mul_pos two_pos ha) (Real.sqrt_pos.mpr heta_pos)))
        have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hsc
        have hlim : Tendsto (fun l₂ : ℝ ↦
            (2 * a * Real.sqrt eta) *
              (((l₂ - x) / (2 * a * Real.sqrt eta)) *
                Real.exp (-((l₂ - x) / (2 * a * Real.sqrt eta)))))
            atTop (𝓝 0) := by
          simpa only [Function.comp_apply, pow_one, mul_zero] using
            h0.const_mul (2 * a * Real.sqrt eta)
        refine squeeze_zero' ?_ ?_ hlim
        · filter_upwards [hsc (Ici_mem_atTop (0 : ℝ))] with l₂ hl₂
          simp only [Set.mem_preimage, Set.mem_Ici] at hl₂
          have hnn : 0 ≤ l₂ - x := by
            by_contra hlt
            have hneg : (l₂ - x) / (2 * a * Real.sqrt eta) < 0 :=
              div_neg_of_neg_of_pos (by linarith) (by positivity)
            linarith
          exact mul_nonneg hnn (Real.exp_pos _).le
        · filter_upwards [hsc (Ici_mem_atTop (1 : ℝ))] with l₂ hge
          simp only [Set.mem_preimage, Set.mem_Ici] at hge
          set y := (l₂ - x) / (2 * a * Real.sqrt eta)
          have hne : 2 * a * Real.sqrt eta ≠ 0 :=
            mul_ne_zero (mul_ne_zero two_ne_zero ha.ne') (Real.sqrt_pos.mpr heta_pos).ne'
          have hsq_eq : (-((l₂ - x) ^ 2) / (4 * a ^ 2 * eta)) = -y ^ 2 := by
            dsimp only [y]
            rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt heta_pos.le]
            ring
          have hl_eq : l₂ - x = (2 * a * Real.sqrt eta) * y := by
            dsimp only [y]
            field_simp [hne]
          rw [hsq_eq, hl_eq, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith)
          nlinarith
      have hker0 : Tendsto (fun l₂ : ℝ ↦ LaplaceTransform.heatDoubleLayerKernel a b (l₂ - x) eta)
          atTop (𝓝 0) := by
        have hpref := hlin_exp.const_mul
          (Real.exp (-b * eta) / (4 * a * Real.sqrt Real.pi * eta ^ (3 / 2 : ℝ)))
        rw [mul_zero] at hpref
        refine hpref.congr' (Eventually.of_forall fun l₂ ↦ ?_)
        dsimp only
        rw [LaplaceTransform.heatDoubleLayerKernel_def,
          show -b * eta - (l₂ - x) ^ 2 / (4 * a ^ 2 * eta) =
            -b * eta + -((l₂ - x) ^ 2) / (4 * a ^ 2 * eta) from by ring, Real.exp_add]
        ring
      exact tendsto_bdd_mul_nhds_zero ⟨M, Eventually.of_forall fun l₂ ↦ hg_bdd l₂ eta heta⟩ hker0
  rw [integral_zero] at hdom
  exact hdom.congr' (Eventually.of_forall fun l₂ ↦ (intervalIntegral.integral_of_le ht).symm)

/-- Whole-line limit of `fullIntegralRep a b l₁ l₂ φ f u_l1 u_l2 ux_l1 ux_l2 x t` as
$l_1 \to -\infty$ and $l_2 \to +\infty$ when boundary traces and fluxes are uniformly bounded on
$[0, t]$. -/
theorem tendsto_fullIntegralRep_wholeLine {a b x t M : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hM : 0 ≤ M)
    {φ : ℝ → ℝ} (hφ : Integrable φ)
    {f : ℝ → ℝ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_bdd : ∀ xi theta : ℝ, |f xi theta| ≤ M)
    (u_l1 u_l2 ux_l1 ux_l2 : ℝ → ℝ → ℝ)
    (hu1_meas : ∀ l₁, AEStronglyMeasurable (fun eta ↦ u_l1 l₁ (t - eta))
      (volume.restrict (Set.Ioc 0 t)))
    (hu2_meas : ∀ l₂, AEStronglyMeasurable (fun eta ↦ u_l2 l₂ (t - eta))
      (volume.restrict (Set.Ioc 0 t)))
    (hux1_meas : ∀ l₁, AEStronglyMeasurable (fun eta ↦ ux_l1 l₁ (t - eta))
      (volume.restrict (Set.Ioc 0 t)))
    (hux2_meas : ∀ l₂, AEStronglyMeasurable (fun eta ↦ ux_l2 l₂ (t - eta))
      (volume.restrict (Set.Ioc 0 t)))
    (hu1_bdd : ∀ l₁, ∀ eta ∈ Set.Ioc 0 t, |u_l1 l₁ (t - eta)| ≤ M)
    (hu2_bdd : ∀ l₂, ∀ eta ∈ Set.Ioc 0 t, |u_l2 l₂ (t - eta)| ≤ M)
    (hux1_bdd : ∀ l₁, ∀ eta ∈ Set.Ioc 0 t, |ux_l1 l₁ (t - eta)| ≤ M)
    (hux2_bdd : ∀ l₂, ∀ eta ∈ Set.Ioc 0 t, |ux_l2 l₂ (t - eta)| ≤ M) :
    Tendsto (fun l : ℝ × ℝ ↦
        fullIntegralRep a b l.1 l.2 φ f (u_l1 l.1) (u_l2 l.2) (ux_l1 l.1) (ux_l2 l.2) x t)
      (atBot ×ˢ atTop) (𝓝 (wholeLineRemainder a b φ f x t)) := by
  have hs_r := tendsto_singleLayer_right_atTop (b := b) ha ht.le hM (x := x) ux_l2 hux2_meas
    hux2_bdd
  have hs_l_base := tendsto_singleLayer_right_atTop (b := b) ha ht.le hM (x := -x)
    (fun m eta ↦ ux_l1 (-m) eta)
    (fun m ↦ hux1_meas (-m)) (fun m eta heta ↦ hux1_bdd (-m) eta heta)
  have hs_l : Tendsto (fun l₁ : ℝ ↦
      ∫ eta in (0 : ℝ)..t,
        ux_l1 l₁ (t - eta) * LaplaceTransform.heatSingleLayerKernel a b (x - l₁) eta)
      atBot (𝓝 0) := by
    refine (hs_l_base.comp tendsto_neg_atBot_atTop).congr' (Eventually.of_forall fun l₁ ↦ ?_)
    refine intervalIntegral.integral_congr fun eta _ ↦ ?_
    simp only [neg_neg, LaplaceTransform.heatSingleLayerKernel_def]
    ring_nf
  have hd_r := tendsto_doubleLayer_right_atTop (b := b) ha ht.le hM (x := x) u_l2 hu2_meas hu2_bdd
  have hd_l_base := tendsto_doubleLayer_right_atTop (b := b) ha ht.le hM (x := -x)
    (fun m eta ↦ u_l1 (-m) eta)
    (fun m ↦ hu1_meas (-m)) (fun m eta heta ↦ hu1_bdd (-m) eta heta)
  have hd_l : Tendsto (fun l₁ : ℝ ↦
      ∫ eta in (0 : ℝ)..t,
        u_l1 l₁ (t - eta) * LaplaceTransform.heatDoubleLayerKernel a b (x - l₁) eta)
      atBot (𝓝 0) := by
    refine (hd_l_base.comp tendsto_neg_atBot_atTop).congr' (Eventually.of_forall fun l₁ ↦ ?_)
    refine intervalIntegral.integral_congr fun eta _ ↦ ?_
    simp only [neg_neg, LaplaceTransform.heatDoubleLayerKernel_def]
    ring_nf
  have h1 : Tendsto (fun l : ℝ × ℝ ↦
      fitSingleLayerTerm a b l.1 l.2 (ux_l1 l.1) (ux_l2 l.2) x t) (atBot ×ˢ atTop) (𝓝 0) := by
    have hsub : Tendsto (fun l : ℝ × ℝ ↦
        (∫ eta in (0 : ℝ)..t,
          ux_l2 l.2 (t - eta) * LaplaceTransform.heatSingleLayerKernel a b (l.2 - x) eta) -
        (∫ eta in (0 : ℝ)..t,
          ux_l1 l.1 (t - eta) * LaplaceTransform.heatSingleLayerKernel a b (x - l.1) eta))
        (atBot ×ˢ atTop) (𝓝 0) := by
      simpa only [sub_self, Function.comp_apply] using
        (hs_r.comp tendsto_snd).sub (hs_l.comp tendsto_fst)
    refine hsub.congr' (Eventually.of_forall fun l ↦ ?_)
    have hi2 := intervalIntegrable_mul_heatSingleLayerKernel_of_bdd (a := a) (b := b) ha ht.le hM
      (l.2 - x) (hux2_meas l.2) (hux2_bdd l.2)
    have hi1 := intervalIntegrable_mul_heatSingleLayerKernel_of_bdd (a := a) (b := b) ha ht.le hM
      (x - l.1) (hux1_meas l.1) (hux1_bdd l.1)
    dsimp only
    rw [fitSingleLayerTerm_def, intervalIntegral.integral_sub hi2 hi1]
  have h2 : Tendsto (fun l : ℝ × ℝ ↦
      fitDoubleLayerTerm a b l.1 l.2 (u_l1 l.1) (u_l2 l.2) x t) (atBot ×ˢ atTop) (𝓝 0) := by
    have hadd : Tendsto (fun l : ℝ × ℝ ↦
        (∫ eta in (0 : ℝ)..t,
          u_l2 l.2 (t - eta) * LaplaceTransform.heatDoubleLayerKernel a b (l.2 - x) eta) +
        (∫ eta in (0 : ℝ)..t,
          u_l1 l.1 (t - eta) * LaplaceTransform.heatDoubleLayerKernel a b (x - l.1) eta))
        (atBot ×ˢ atTop) (𝓝 0) := by
      simpa only [add_zero, Function.comp_apply] using
        (hd_r.comp tendsto_snd).add (hd_l.comp tendsto_fst)
    have hev : ∀ᶠ l : ℝ × ℝ in atBot ×ˢ atTop, l.1 ≤ x - 1 ∧ x + 1 ≤ l.2 :=
      (eventually_le_atBot (x - 1)).prod_mk (eventually_ge_atTop (x + 1))
    refine hadd.congr' (hev.mono fun l hl ↦ ?_)
    have hc2 : l.2 - x ≠ 0 := by linarith
    have hc1 : x - l.1 ≠ 0 := by linarith
    have hi2 := intervalIntegrable_mul_heatDoubleLayerKernel_of_bdd (a := a) (b := b) ha ht.le hM
      hc2 (hu2_meas l.2) (hu2_bdd l.2)
    have hi1 := intervalIntegrable_mul_heatDoubleLayerKernel_of_bdd (a := a) (b := b) ha ht.le hM
      hc1 (hu1_meas l.1) (hu1_bdd l.1)
    dsimp only
    rw [fitDoubleLayerTerm_def, intervalIntegral.integral_add hi2 hi1]
  have hr := tendsto_remainderTerm_wholeLine (b := b) ha ht hM hφ hf_meas hf_bdd (x := x)
  simpa only [fullIntegralRep_def, zero_add] using (h1.add h2).add hr

private lemma tendsto_inv_sqrt_mul_exp_nhdsGT {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ (Real.sqrt t)⁻¹ * Real.exp (-c / t)) (𝓝[>] 0) (𝓝 0) := by
  have hs : Tendsto (fun t : ℝ ↦ c * t⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop hc
  have hpow := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hs
  have hlim : Tendsto (fun t : ℝ ↦ (Real.sqrt c)⁻¹ * (c * t⁻¹ * Real.exp (-(c * t⁻¹))))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_apply, pow_one, mul_zero] using hpow.const_mul (Real.sqrt c)⁻¹
  refine squeeze_zero' (Eventually.of_forall fun t ↦ by positivity) ?_ hlim
  filter_upwards [hs (Ici_mem_atTop (1 : ℝ))] with t hge
  simp only [Set.mem_preimage, Set.mem_Ici] at hge
  have hsc_ne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hsq_le : Real.sqrt (c * t⁻¹) ≤ c * t⁻¹ :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hinv_eq : (Real.sqrt t)⁻¹ = (Real.sqrt c)⁻¹ * Real.sqrt (c * t⁻¹) := by
    rw [← div_eq_mul_inv c t, Real.sqrt_div hc.le t, ← mul_div_assoc,
      inv_mul_cancel₀ hsc_ne, one_div]
  rw [hinv_eq, neg_div, div_eq_mul_inv, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hsq_le (Real.exp_pos _).le) (by positivity)

private lemma tendsto_integral_heatGreenKernel_mul_nhdsGT {a x : ℝ}
    (ha : 0 < a) (b : ℝ) {φ : ℝ → ℝ} (hφ_cont : ContinuousAt φ x) (hφ_int : Integrable φ) :
    Tendsto (fun t : ℝ ↦ ∫ xi : ℝ, heatGreenKernel a b x xi t * φ xi) (𝓝[>] 0) (𝓝 (φ x)) := by
  have hnorm : Tendsto (fun t : ℝ ↦ (∫ xi : ℝ, heatGreenKernel a b x xi t) * φ x)
      (𝓝[>] 0) (𝓝 (φ x)) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-b * t) * φ x) (𝓝[>] 0) (𝓝 (φ x)) := by
      simpa using tendsto_nhdsGT_zero_of_continuousAt
        (by fun_prop : ContinuousAt (fun t : ℝ ↦ Real.exp (-b * t) * φ x) 0)
    refine hexp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [integral_heatGreenKernel_univ ha (Set.mem_Ioi.mp ht) b x]
  suffices hdiff : Tendsto
      (fun t : ℝ ↦ ∫ xi : ℝ, heatGreenKernel a b x xi t * (φ xi - φ x)) (𝓝[>] 0) (𝓝 0) by
    have hsum := hdiff.add hnorm
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    have hi1 : Integrable (fun xi : ℝ ↦ heatGreenKernel a b x xi t * φ xi) :=
      integrable_heatGreenKernel_mul_of_integrable ha ht_pos hφ_int
    have hi2 : Integrable (fun xi : ℝ ↦ heatGreenKernel a b x xi t * φ x) :=
      (integrable_heatGreenKernel ha ht_pos b x).mul_const (φ x)
    have hi_sub : Integrable (fun xi : ℝ ↦ heatGreenKernel a b x xi t * (φ xi - φ x)) :=
      (hi1.sub hi2).congr (Eventually.of_forall fun xi ↦ by dsimp only [Pi.sub_apply]; ring)
    rw [← integral_mul_const, ← integral_add hi_sub hi2]
    exact integral_congr_ae (Eventually.of_forall fun xi ↦ by dsimp only [Pi.add_apply]; ring)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hφ_δ₀⟩ := Metric.continuousAt_iff.mp hφ_cont (ε / 4) (by positivity)
  let δ : ℝ := δ₀ / 2
  have hδ : 0 < δ := half_pos hδ₀
  let B : Set ℝ := Set.Ioc (x - δ) (x + δ)
  have hB_meas : MeasurableSet B := measurableSet_Ioc
  have hB_lim : Tendsto (fun t : ℝ ↦ ∫ xi in B, heatGreenKernel a b x xi t) (𝓝[>] 0) (𝓝 1) := by
    have hinit := tendsto_fitInitialTerm_nhdsGT ha (by linarith : x - δ < x + δ)
      (by constructor <;> linarith : x ∈ Set.Ioo (x - δ) (x + δ)) b
      (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (1 : ℝ)) x) intervalIntegrable_const
    refine hinit.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    rw [fitInitialTerm_eq_integral_heatGreenKernel, intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_congr_fun measurableSet_Ioc fun xi _ ↦ one_mul _
  have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-b * t)) (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_nhdsGT_zero_of_continuousAt
      (by fun_prop : ContinuousAt (fun t : ℝ ↦ Real.exp (-b * t)) 0)
  have htail_mass :
      Tendsto (fun t : ℝ ↦ |φ x| * (Real.exp (-b * t) - ∫ xi in B, heatGreenKernel a b x xi t))
        (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_self, mul_zero] using (hexp_lim.sub hB_lim).const_mul |φ x|
  let c : ℝ := δ ^ 2 / (4 * a ^ 2)
  have hc : 0 < c := by positivity
  let Iφ : ℝ := ∫ xi : ℝ, |φ xi|
  have htail_phi : Tendsto (fun t : ℝ ↦
      ((Real.exp (-b * t) / (2 * a * Real.sqrt Real.pi)) *
        ((Real.sqrt t)⁻¹ * Real.exp (-c / t))) * Iφ) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-b * t) / (2 * a * Real.sqrt Real.pi))
        (𝓝[>] 0) (𝓝 (1 / (2 * a * Real.sqrt Real.pi))) :=
      hexp_lim.div_const _
    simpa only [mul_zero, zero_mul] using
      (h1.mul (tendsto_inv_sqrt_mul_exp_nhdsGT hc)).mul_const Iφ
  have hbound_lim : Tendsto (fun t : ℝ ↦
      (ε / 4) * Real.exp (-b * t) +
        |φ x| * (Real.exp (-b * t) - ∫ xi in B, heatGreenKernel a b x xi t) +
        ((Real.exp (-b * t) / (2 * a * Real.sqrt Real.pi)) *
          ((Real.sqrt t)⁻¹ * Real.exp (-c / t))) * Iφ)
      (𝓝[>] 0) (𝓝 (ε / 4)) := by
    have h := (((tendsto_const_nhds (x := ε / 4)).mul hexp_lim).add htail_mass).add htail_phi
    simpa only [mul_one, add_zero] using h
  have hev_lt : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (ε / 4) * Real.exp (-b * t) +
        |φ x| * (Real.exp (-b * t) - ∫ xi in B, heatGreenKernel a b x xi t) +
        ((Real.exp (-b * t) / (2 * a * Real.sqrt Real.pi)) *
          ((Real.sqrt t)⁻¹ * Real.exp (-c / t))) * Iφ < ε :=
    hbound_lim (Iio_mem_nhds (by linarith))
  obtain ⟨η, hη, hη_sub⟩ := Metric.mem_nhdsWithin_iff.mp (hev_lt.and self_mem_nhdsWithin)
  refine ⟨η, hη, fun {t} ht_mem ht_dist ↦ ?_⟩
  obtain ⟨ht_lt, ht_pos⟩ := hη_sub ⟨ht_dist, ht_mem⟩
  have ht_pos' : 0 < t := Set.mem_Ioi.mp ht_pos
  have hker_int := integrable_heatGreenKernel ha ht_pos' b x
  have hi_diff : Integrable (fun xi : ℝ ↦ heatGreenKernel a b x xi t * (φ xi - φ x)) :=
    ((integrable_heatGreenKernel_mul_of_integrable ha ht_pos' hφ_int).sub
      (hker_int.mul_const (φ x))).congr
      (Eventually.of_forall fun xi ↦ by dsimp only [Pi.sub_apply]; ring)
  have hi_abs : Integrable (fun xi : ℝ ↦ heatGreenKernel a b x xi t * |φ xi - φ x|) := by
    refine hi_diff.norm.congr (Eventually.of_forall fun xi ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatGreenKernel_nonneg ha.le b x xi t)]
  have hsplit : (∫ xi : ℝ, heatGreenKernel a b x xi t * |φ xi - φ x|) =
      (∫ xi in B, heatGreenKernel a b x xi t * |φ xi - φ x|) +
        (∫ xi in Bᶜ, heatGreenKernel a b x xi t * |φ xi - φ x|) :=
    (integral_add_compl hB_meas hi_abs).symm
  have hnear : (∫ xi in B, heatGreenKernel a b x xi t * |φ xi - φ x|) ≤
      (ε / 4) * Real.exp (-b * t) := by
    have h1 : (∫ xi in B, heatGreenKernel a b x xi t * |φ xi - φ x|) ≤
        ∫ xi in B, (ε / 4) * heatGreenKernel a b x xi t := by
      refine setIntegral_mono_on hi_abs.integrableOn (hker_int.integrableOn.const_mul _) hB_meas
        fun xi hxi ↦ ?_
      have hdist : dist xi x < δ₀ := by
        dsimp only [B, δ] at hxi
        rw [Real.dist_eq, abs_sub_lt_iff]
        constructor <;> linarith [hxi.1, hxi.2, hδ₀]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hφ_δ₀ hdist).le
        (heatGreenKernel_nonneg ha.le b x xi t)
    have h2 : (∫ xi in B, (ε / 4) * heatGreenKernel a b x xi t) ≤
        (ε / 4) * Real.exp (-b * t) := by
      rw [integral_const_mul, ← integral_heatGreenKernel_univ ha ht_pos' b x]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hker_int
          (Eventually.of_forall fun xi ↦ heatGreenKernel_nonneg ha.le b x xi t))
        (by positivity)
    exact h1.trans h2
  have hfar : (∫ xi in Bᶜ, heatGreenKernel a b x xi t * |φ xi - φ x|) ≤
      |φ x| * (Real.exp (-b * t) - ∫ xi in B, heatGreenKernel a b x xi t) +
        ((Real.exp (-b * t) / (2 * a * Real.sqrt Real.pi)) *
          ((Real.sqrt t)⁻¹ * Real.exp (-c / t))) * Iφ := by
    have hi_c1 : IntegrableOn (fun xi : ℝ ↦ heatGreenKernel a b x xi t * |φ xi|) Bᶜ :=
      (integrable_heatGreenKernel_mul_of_integrable ha ht_pos' hφ_int.norm).integrableOn
    have hi_c2 : IntegrableOn (fun xi : ℝ ↦ heatGreenKernel a b x xi t * |φ x|) Bᶜ :=
      (hker_int.mul_const |φ x|).integrableOn
    have htri : (∫ xi in Bᶜ, heatGreenKernel a b x xi t * |φ xi - φ x|) ≤
        (∫ xi in Bᶜ, heatGreenKernel a b x xi t * |φ xi|) +
          (∫ xi in Bᶜ, heatGreenKernel a b x xi t * |φ x|) := by
      rw [← integral_add hi_c1 hi_c2]
      refine setIntegral_mono_on hi_abs.integrableOn (hi_c1.add hi_c2) hB_meas.compl fun xi _ ↦ ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (abs_sub _ _) (heatGreenKernel_nonneg ha.le b x xi t)
    have hc2_eq : (∫ xi in Bᶜ, heatGreenKernel a b x xi t * |φ x|) =
        |φ x| * (Real.exp (-b * t) - ∫ xi in B, heatGreenKernel a b x xi t) := by
      rw [integral_mul_const, ← integral_heatGreenKernel_univ ha ht_pos' b x,
        ← integral_add_compl hB_meas hker_int]
      ring
    have hc1_le : (∫ xi in Bᶜ, heatGreenKernel a b x xi t * |φ xi|) ≤
        ((Real.exp (-b * t) / (2 * a * Real.sqrt Real.pi)) *
          ((Real.sqrt t)⁻¹ * Real.exp (-c / t))) * Iφ := by
      let Mker : ℝ := (Real.exp (-b * t) / (2 * a * Real.sqrt Real.pi)) *
        ((Real.sqrt t)⁻¹ * Real.exp (-c / t))
      have hker_pt : ∀ xi ∈ Bᶜ, heatGreenKernel a b x xi t ≤ Mker := by
        intro xi hxi
        have hnot : ¬ (x - δ < xi ∧ xi ≤ x + δ) := hxi
        have hδ_le : δ ≤ |xi - x| := by
          by_cases h1 : xi ≤ x - δ
          · rw [abs_of_nonpos (by linarith)]
            linarith
          · have h2 : x + δ < xi := by
              by_contra hle
              exact hnot ⟨by linarith, by linarith⟩
            rw [abs_of_pos (by linarith)]
            linarith
        have hsq : δ ^ 2 ≤ (xi - x) ^ 2 := by
          simpa only [sq_abs] using sq_le_sq' (by linarith) hδ_le
        have hdiv : -((xi - x) ^ 2) / (4 * a ^ 2 * t) ≤ -c / t := by
          dsimp only [c]
          rw [neg_div, neg_div, div_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_right hsq (by positivity)
        rw [heatGreenKernel_def]
        have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        have hst_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos').ne'
        have hpre_eq : Real.exp (-b * t) / (2 * a * Real.sqrt (Real.pi * t)) =
            (Real.exp (-b * t) / (2 * a * Real.sqrt Real.pi)) * (Real.sqrt t)⁻¹ := by
          rw [Real.sqrt_mul Real.pi_pos.le t]
          field_simp [ha.ne', hpi_ne, hst_ne]
        rw [hpre_eq, mul_assoc]
        dsimp only [Mker]
        gcongr
      have hmono : (∫ xi in Bᶜ, heatGreenKernel a b x xi t * |φ xi|) ≤
          ∫ xi in Bᶜ, Mker * |φ xi| :=
        setIntegral_mono_on hi_c1 (hφ_int.norm.integrableOn.const_mul Mker) hB_meas.compl
          fun xi hxi ↦ mul_le_mul_of_nonneg_right (hker_pt xi hxi) (abs_nonneg _)
      rw [integral_const_mul] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hφ_int.norm (Eventually.of_forall fun _ ↦ abs_nonneg _))
        (by positivity))
    linarith
  rw [Real.dist_eq, sub_zero]
  calc ‖∫ xi : ℝ, heatGreenKernel a b x xi t * (φ xi - φ x)‖
      ≤ ∫ xi : ℝ, ‖heatGreenKernel a b x xi t * (φ xi - φ x)‖ := norm_integral_le_integral_norm _
    _ = ∫ xi : ℝ, heatGreenKernel a b x xi t * |φ xi - φ x| :=
        integral_congr_ae (Eventually.of_forall fun xi ↦ by
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatGreenKernel_nonneg ha.le b x xi t)])
    _ ≤ _ := by linarith
    _ < ε := ht_lt

private lemma tendsto_wholeLine_duhamel_nhdsGT {a x M : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (b : ℝ)
    {f : ℝ → ℝ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_bdd : ∀ xi theta : ℝ, |f xi theta| ≤ M) :
    Tendsto (fun t : ℝ ↦
        ∫ theta in (0 : ℝ)..t, ∫ xi : ℝ, heatGreenKernel a b x xi (t - theta) * f xi theta)
      (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ ↦ (M * Real.exp (|b| * 1)) * t) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_nhdsGT_zero_of_continuousAt
      (by fun_prop : ContinuousAt (fun t : ℝ ↦ (M * Real.exp (|b| * 1)) * t) 0)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have h_le : ‖∫ theta in (0 : ℝ)..t,
      ∫ xi : ℝ, heatGreenKernel a b x xi (t - theta) * f xi theta‖ ≤
      (M * Real.exp (|b| * 1)) * |t - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun theta heta ↦ ?_
    rw [Set.uIoc_of_le ht.1.le] at heta
    rcases eq_or_lt_of_le heta.2 with rfl | htheta_lt
    · simp only [sub_self, heatGreenKernel_zero_right, zero_mul, integral_zero, norm_zero]
      positivity
    have hτ : 0 < t - theta := sub_pos.mpr htheta_lt
    have hf_slice : Measurable (fun xi : ℝ ↦ f xi theta) :=
      hf_meas.comp (measurable_id.prodMk measurable_const)
    have hker_cont : Continuous fun xi : ℝ ↦ heatGreenKernel a b x xi (t - theta) := by
      simp_rw [heatGreenKernel_def]
      fun_prop
    have hint_g : Integrable (fun xi : ℝ ↦ heatGreenKernel a b x xi (t - theta) * f xi theta) := by
      refine ((integrable_heatGreenKernel ha hτ b x).const_mul M).mono'
        (hker_cont.aestronglyMeasurable.mul hf_slice.aestronglyMeasurable) ?_
      filter_upwards with xi
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (heatGreenKernel_nonneg ha.le b x xi (t - theta)),
        mul_comm]
      exact mul_le_mul_of_nonneg_right (hf_bdd xi theta)
        (heatGreenKernel_nonneg ha.le b x xi (t - theta))
    have hexp_le : Real.exp (-b * (t - theta)) ≤ Real.exp (|b| * 1) := by
      refine Real.exp_le_exp.mpr ?_
      calc -b * (t - theta) ≤ |-b * (t - theta)| := le_abs_self _
        _ = |b| * (t - theta) := by rw [abs_mul, abs_neg, abs_of_pos hτ]
        _ ≤ |b| * 1 := mul_le_mul_of_nonneg_left (by linarith [heta.1, ht.2]) (abs_nonneg b)
    calc ‖∫ xi : ℝ, heatGreenKernel a b x xi (t - theta) * f xi theta‖
        ≤ ∫ xi : ℝ, ‖heatGreenKernel a b x xi (t - theta) * f xi theta‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ xi : ℝ, M * heatGreenKernel a b x xi (t - theta) := by
          refine integral_mono hint_g.norm ((integrable_heatGreenKernel ha hτ b x).const_mul M)
            fun xi ↦ ?_
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (heatGreenKernel_nonneg ha.le b x xi (t - theta)), mul_comm]
          exact mul_le_mul_of_nonneg_right (hf_bdd xi theta)
            (heatGreenKernel_nonneg ha.le b x xi (t - theta))
      _ = M * Real.exp (-b * (t - theta)) := by
          rw [integral_const_mul, integral_heatGreenKernel_univ ha hτ b x]
      _ ≤ M * Real.exp (|b| * 1) := mul_le_mul_of_nonneg_left hexp_le hM
  rwa [sub_zero, abs_of_pos ht.1] at h_le

/-- Initial trace convergence of `wholeLineRemainder a b φ f x t` to `φ x` as $t \to 0^+$ when
$\varphi \in L^1(\mathbb{R})$ is continuous at $x$ and $f$ is bounded measurable. -/
theorem tendsto_wholeLineRemainder_nhdsGT {a x M : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (b : ℝ)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousAt φ x) (hφ_int : Integrable φ)
    {f : ℝ → ℝ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_bdd : ∀ xi theta : ℝ, |f xi theta| ≤ M) :
    Tendsto (fun t : ℝ ↦ wholeLineRemainder a b φ f x t) (𝓝[>] 0) (𝓝 (φ x)) := by
  have h1 := tendsto_integral_heatGreenKernel_mul_nhdsGT ha b hφ_cont hφ_int
  have h2 := tendsto_wholeLine_duhamel_nhdsGT (x := x) ha hM b hf_meas hf_bdd
  have hsum := h1.add h2
  rw [add_zero] at hsum
  exact hsum.congr'
    (Eventually.of_forall fun t ↦ (wholeLineRemainder_eq_heatGreenKernel a b φ f x t).symm)

/-! ### Section 2: Semi-Infinite Half-Line Extension ($l_1 = 0, l_2 = +\infty$, Eqs. 56--57) -/

/-- Semi-infinite half-line operational solution $U(x, p)$ on $[0, \infty)$ in eq. (56):
`U(x, p) = (1 / 2) * U(0, p) * exp(-x * √(b + p) / a) -
(a * U_x(0, p) / (2 * √(b + p))) * exp(-x * √(b + p) / a) + R(x, p)`. -/
def semiInfLaplaceSol (a b U0 Ux0 R : ℝ) (x p : ℝ) : ℝ :=
  (1 / 2 : ℝ) * U0 * Real.exp (-x * Real.sqrt (b + p) / a) -
    (a * Ux0 / (2 * Real.sqrt (b + p))) * Real.exp (-x * Real.sqrt (b + p) / a) + R

/-- Unfolding lemma for `semiInfLaplaceSol`. -/
theorem semiInfLaplaceSol_def (a b U0 Ux0 R : ℝ) (x p : ℝ) :
    semiInfLaplaceSol a b U0 Ux0 R x p =
      (1 / 2 : ℝ) * U0 * Real.exp (-x * Real.sqrt (b + p) / a) -
        (a * Ux0 / (2 * Real.sqrt (b + p))) * Real.exp (-x * Real.sqrt (b + p) / a) + R :=
  rfl

@[simp]
theorem semiInfLaplaceSol_zero_x (a b U0 Ux0 R p : ℝ) :
    semiInfLaplaceSol a b U0 Ux0 R 0 p =
      (1 / 2 : ℝ) * U0 - a * Ux0 / (2 * Real.sqrt (b + p)) + R := by
  simp [semiInfLaplaceSol_def]

/-- Rewriting `semiInfLaplaceSol` in terms of `chi a b x p`. -/
theorem semiInfLaplaceSol_eq_chi (a b U0 Ux0 R : ℝ) (x p : ℝ) :
    semiInfLaplaceSol a b U0 Ux0 R x p =
      ((1 / 2 : ℝ) * U0 - a * Ux0 / (2 * Real.sqrt (b + p))) * chi a b x p + R := by
  rw [semiInfLaplaceSol_def, chi_def]
  ring

/-- Semi-infinite Laplace-domain reduction: for $l_1 = 0$ and bounded right-boundary trace and
flux as $l_2 \to +\infty$, `laplaceOperationalSol` (eq. 27) converges to eq. (56). -/
theorem tendsto_laplaceOperationalSol_semiInf {a b α₁ β₁ α₂ β₂ x p : ℝ}
    (ha : 0 < a) (hbp : 0 < b + p) (R : ℝ → ℝ → ℝ)
    (U₁ U₂ Ux₁ Ux₂ : ℝ → ℝ)
    (hU₂ : ∃ M, ∀ᶠ l₂ in atTop, |U₂ l₂| ≤ M)
    (hUx₂ : ∃ M, ∀ᶠ l₂ in atTop, |Ux₂ l₂| ≤ M) :
    Tendsto
      (fun l₂ : ℝ ↦
        laplaceOperationalSol ⟨a, b, 0, l₂, α₁, β₁, α₂, β₂⟩ R
          U₁ (fun _ ↦ U₂ l₂) Ux₁ (fun _ ↦ Ux₂ l₂) x p)
      atTop (𝓝 (semiInfLaplaceSol a b (U₁ p) (Ux₁ p) (R x p) x p)) := by
  have hchi2 := tendsto_chi_sub_left_atTop (x := x) ha hbp
  have h1 := tendsto_bdd_mul_nhds_zero hUx₂ hchi2
  have h2 := tendsto_bdd_mul_nhds_zero hU₂ hchi2
  have h1' : Tendsto
      (fun l₂ : ℝ ↦ (a / (2 * Real.sqrt (b + p))) *
        (Ux₂ l₂ * chi a b (l₂ - x) p - Ux₁ p * chi a b (x - 0) p))
      atTop (𝓝 ((a / (2 * Real.sqrt (b + p))) * (0 - Ux₁ p * chi a b x p))) := by
    simpa only [sub_zero] using (h1.sub tendsto_const_nhds).const_mul (a / (2 * Real.sqrt (b + p)))
  have h2' : Tendsto
      (fun l₂ : ℝ ↦ (1 / 2 : ℝ) *
        (U₂ l₂ * chi a b (l₂ - x) p + U₁ p * chi a b (x - 0) p))
      atTop (𝓝 ((1 / 2 : ℝ) * (0 + U₁ p * chi a b x p))) := by
    simpa only [sub_zero] using (h2.add tendsto_const_nhds).const_mul (1 / 2 : ℝ)
  have hsum := (h1'.add h2').add (tendsto_const_nhds (x := R x p))
  have hlim_eq : (a / (2 * Real.sqrt (b + p))) * (0 - Ux₁ p * chi a b x p) +
      (1 / 2 : ℝ) * (0 + U₁ p * chi a b x p) + R x p =
      semiInfLaplaceSol a b (U₁ p) (Ux₁ p) (R x p) x p := by
    rw [semiInfLaplaceSol_eq_chi]
    ring
  rw [hlim_eq] at hsum
  refine hsum.congr' (Eventually.of_forall fun l₂ ↦ ?_)
  dsimp only
  rw [laplaceOperationalSol_def]

/-- Semi-infinite half-line remainder $r(x, t)$ on $[0, \infty)$ in eq. (57). -/
def semiInfRemainder (a b : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (Real.exp (-b * t) / (2 * a * Real.sqrt (Real.pi * t))) *
      (∫ xi in Set.Ioi (0 : ℝ), φ xi * Real.exp (-((xi - x) ^ 2) / (4 * a ^ 2 * t))) +
    (1 / (2 * a * Real.sqrt Real.pi)) *
      ∫ theta in (0 : ℝ)..t, ∫ xi in Set.Ioi (0 : ℝ),
        (Real.exp (-b * (t - theta)) / Real.sqrt (t - theta)) *
          Real.exp (-((xi - x) ^ 2) / (4 * a ^ 2 * (t - theta))) * f xi theta

/-- Unfolding lemma for `semiInfRemainder`. -/
theorem semiInfRemainder_def (a b : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    semiInfRemainder a b φ f x t =
      (Real.exp (-b * t) / (2 * a * Real.sqrt (Real.pi * t))) *
          (∫ xi in Set.Ioi (0 : ℝ), φ xi * Real.exp (-((xi - x) ^ 2) / (4 * a ^ 2 * t))) +
        (1 / (2 * a * Real.sqrt Real.pi)) *
          ∫ theta in (0 : ℝ)..t, ∫ xi in Set.Ioi (0 : ℝ),
            (Real.exp (-b * (t - theta)) / Real.sqrt (t - theta)) *
              Real.exp (-((xi - x) ^ 2) / (4 * a ^ 2 * (t - theta))) * f xi theta :=
  rfl

@[simp]
theorem semiInfRemainder_zero_left (b : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    semiInfRemainder 0 b φ f x t = 0 := by
  simp [semiInfRemainder_def]

@[simp]
theorem semiInfRemainder_zero_data (a b x t : ℝ) :
    semiInfRemainder a b (fun _ ↦ 0) (fun _ _ ↦ 0) x t = 0 := by
  simp [semiInfRemainder_def]

@[simp]
theorem semiInfRemainder_zero_time (a b : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x : ℝ) :
    semiInfRemainder a b φ f x 0 = 0 := by
  simp [semiInfRemainder_def]

/-- Rewriting `semiInfRemainder` in terms of `heatGreenKernel`. -/
theorem semiInfRemainder_eq_heatGreenKernel (a b : ℝ) (φ : ℝ → ℝ)
    (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    semiInfRemainder a b φ f x t =
      (∫ xi in Set.Ioi (0 : ℝ), heatGreenKernel a b x xi t * φ xi) +
        ∫ theta in (0 : ℝ)..t,
          ∫ xi in Set.Ioi (0 : ℝ), heatGreenKernel a b x xi (t - theta) * f xi theta := by
  rw [semiInfRemainder_def, ← integral_const_mul]
  congr 1
  · refine setIntegral_congr_fun measurableSet_Ioi fun xi _ ↦ ?_
    rw [heatGreenKernel_def]
    ring
  · rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun theta _ ↦ ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun xi _ ↦ ?_
    rw [heatGreenKernel_def, Real.sqrt_mul Real.pi_pos.le (t - theta)]
    ring

/-- Semi-infinite limit of `remainderTerm a b 0 l₂ φ f x t` as $l_2 \to +\infty$ (eq. 57). -/
theorem tendsto_remainderTerm_semiInf {a b x t M : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hM : 0 ≤ M)
    {φ : ℝ → ℝ} (hφ : IntegrableOn φ (Set.Ioi 0))
    {f : ℝ → ℝ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_bdd : ∀ xi theta : ℝ, |f xi theta| ≤ M) :
    Tendsto (fun l₂ : ℝ ↦ remainderTerm a b 0 l₂ φ f x t)
      atTop (𝓝 (semiInfRemainder a b φ f x t)) := by
  let g : ℝ → ℝ := fun xi ↦ heatGreenKernel a b x xi t * φ xi
  have hg_int : IntegrableOn g (Set.Ioi 0) := by
    have hker_cont : Continuous fun xi : ℝ ↦ heatGreenKernel a b x xi t := by
      simp_rw [heatGreenKernel_def]
      fun_prop
    refine (hφ.norm.const_mul (Real.exp (-b * t) / (2 * a * Real.sqrt (Real.pi * t)))).mono'
      (hker_cont.aestronglyMeasurable.mul hφ.1) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with xi _
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatGreenKernel_nonneg ha.le b x xi t),
      Real.norm_eq_abs, heatGreenKernel_def]
    have hexp1 : Real.exp (-((xi - x) ^ 2) / (4 * a ^ 2 * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    calc (Real.exp (-b * t) / (2 * a * Real.sqrt (Real.pi * t))) *
          Real.exp (-((xi - x) ^ 2) / (4 * a ^ 2 * t)) * |φ xi|
        ≤ (Real.exp (-b * t) / (2 * a * Real.sqrt (Real.pi * t))) * 1 * |φ xi| := by gcongr
      _ = (Real.exp (-b * t) / (2 * a * Real.sqrt (Real.pi * t))) * |φ xi| := by ring
  have h_init_lim : Tendsto (fun l₂ : ℝ ↦ fitInitialTerm a b 0 l₂ φ x t)
      atTop (𝓝 (∫ xi in Set.Ioi (0 : ℝ), g xi)) := by
    have hdom : Tendsto (fun l₂ : ℝ ↦
        ∫ xi in Set.Ioi (0 : ℝ), (Set.Iic l₂).indicator g xi)
        atTop (𝓝 (∫ xi in Set.Ioi (0 : ℝ), g xi)) := by
      refine tendsto_integral_filter_of_dominated_convergence (bound := fun xi ↦ ‖g xi‖)
        ?_ ?_ hg_int.norm ?_
      · exact Eventually.of_forall fun l₂ ↦ hg_int.1.indicator measurableSet_Iic
      · exact Eventually.of_forall fun l₂ ↦ Eventually.of_forall fun xi ↦
          norm_indicator_le_norm_self g xi
      · filter_upwards with xi
        refine tendsto_const_nhds.congr' ((eventually_ge_atTop xi).mono fun l₂ hl₂ ↦ ?_)
        dsimp only
        rw [Set.indicator_of_mem hl₂]
    refine hdom.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun l₂ hl₂ ↦ ?_)
    dsimp only
    rw [fitInitialTerm_eq_integral_heatGreenKernel, intervalIntegral.integral_of_le hl₂,
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun xi ↦ ?_)
    dsimp only [g]
    by_cases h0 : 0 < xi <;> by_cases h2 : xi ≤ l₂ <;> simp [h0, h2, mul_comm]
  let μt : Measure ℝ := volume.restrict (Set.Ioo 0 t)
  let μx₀ : Measure ℝ := volume.restrict (Set.Ioi 0)
  let ν₁ : Measure (ℝ × ℝ) := μt.prod μx₀
  let G : ℝ × ℝ → ℝ := fun p ↦ heatGreenKernel a b x p.2 (t - p.1) * f p.2 p.1
  have hG_int : Integrable G ν₁ :=
    (integrable_prod_heatGreenKernel_mul ha ht hM hf_meas hf_bdd).mono_measure
      (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have h_duh_lim : Tendsto (fun l₂ : ℝ ↦ duhamelTerm a b 0 l₂ f x t)
      atTop (𝓝 (∫ theta in (0 : ℝ)..t, ∫ xi in Set.Ioi (0 : ℝ), G (theta, xi))) := by
    have hprod_eq : (∫ p : ℝ × ℝ, G p ∂ν₁) =
        ∫ theta in (0 : ℝ)..t, ∫ xi in Set.Ioi (0 : ℝ), G (theta, xi) := by
      rw [integral_prod _ hG_int]
      dsimp only [μt, μx₀]
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ht.le]
    rw [← hprod_eq]
    have hdom : Tendsto (fun l₂ : ℝ ↦
        ∫ p : ℝ × ℝ, (Set.univ ×ˢ Set.Iic l₂).indicator G p ∂ν₁)
        atTop (𝓝 (∫ p : ℝ × ℝ, G p ∂ν₁)) := by
      refine tendsto_integral_filter_of_dominated_convergence (bound := fun p ↦ ‖G p‖)
        ?_ ?_ hG_int.norm ?_
      · exact Eventually.of_forall fun l₂ ↦
          hG_int.1.indicator (MeasurableSet.univ.prod measurableSet_Iic)
      · exact Eventually.of_forall fun l₂ ↦ Eventually.of_forall fun p ↦
          norm_indicator_le_norm_self G p
      · filter_upwards with p
        refine tendsto_const_nhds.congr' ((eventually_ge_atTop p.2).mono fun l₂ hl₂ ↦ ?_)
        dsimp only
        rw [Set.indicator_of_mem (Set.mem_prod.mpr ⟨Set.mem_univ p.1, hl₂⟩)]
    refine hdom.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun l₂ hl₂ ↦ ?_)
    let μx : Measure ℝ := volume.restrict (Set.Ioc 0 l₂)
    have hG_sub : Integrable G (μt.prod μx) :=
      (integrable_prod_heatGreenKernel_mul ha ht hM hf_meas hf_bdd).mono_measure
        (Measure.prod_mono le_rfl Measure.restrict_le_self)
    have hsub_eq : duhamelTerm a b 0 l₂ f x t = ∫ p : ℝ × ℝ, G p ∂(μt.prod μx) := by
      rw [integral_prod _ hG_sub]
      dsimp only [μt, μx, G]
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ht.le,
        duhamelTerm_def]
      refine intervalIntegral.integral_congr fun theta _ ↦ ?_
      exact intervalIntegral.integral_of_le hl₂
    have hrest1 : (μt.prod μx) = ((volume.prod volume).restrict (Set.Ioo 0 t ×ˢ Set.Ioc 0 l₂)) := by
      dsimp only [μt, μx]
      rw [Measure.prod_restrict (Set.Ioo 0 t) (Set.Ioc 0 l₂)]
    have hinter : (Set.univ ×ˢ Set.Iic l₂) ∩ (Set.Ioo 0 t ×ˢ Set.Ioi (0 : ℝ)) =
        Set.Ioo 0 t ×ˢ Set.Ioc 0 l₂ := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Iic,
        Set.mem_Ioi, Set.mem_Ioo, Set.mem_Ioc]
      tauto
    have hrest2 : (ν₁.restrict (Set.univ ×ˢ Set.Iic l₂)) =
        ((volume.prod volume).restrict (Set.Ioo 0 t ×ˢ Set.Ioc 0 l₂)) := by
      dsimp only [ν₁, μt, μx₀]
      rw [Measure.prod_restrict (Set.Ioo 0 t) (Set.Ioi 0),
        Measure.restrict_restrict (MeasurableSet.univ.prod measurableSet_Iic), hinter]
    dsimp only
    rw [hsub_eq, integral_indicator (MeasurableSet.univ.prod measurableSet_Iic), hrest1, ← hrest2]
  have hsum := h_init_lim.add h_duh_lim
  have hlim_eq : (∫ xi in Set.Ioi (0 : ℝ), g xi) +
      ∫ theta in (0 : ℝ)..t, ∫ xi in Set.Ioi (0 : ℝ), G (theta, xi) =
      semiInfRemainder a b φ f x t := by
    rw [semiInfRemainder_eq_heatGreenKernel]
  rw [hlim_eq] at hsum
  refine hsum.congr' (Eventually.of_forall fun l₂ ↦ ?_)
  dsimp only
  rw [remainderTerm_def]

/-- Initial trace convergence of `semiInfRemainder a b φ f x t` to `φ x` as $t \to 0^+$ for
any interior point $x > 0$ where $\varphi \in L^1(0, \infty)$ is continuous and $f$ is bounded
measurable. -/
theorem tendsto_semiInfRemainder_nhdsGT {a x M : ℝ}
    (ha : 0 < a) (hx : 0 < x) (hM : 0 ≤ M) (b : ℝ)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousAt φ x) (hφ_int : IntegrableOn φ (Set.Ioi 0))
    {f : ℝ → ℝ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_bdd : ∀ xi theta : ℝ, |f xi theta| ≤ M) :
    Tendsto (fun t : ℝ ↦ semiInfRemainder a b φ f x t) (𝓝[>] 0) (𝓝 (φ x)) := by
  let φ₀ : ℝ → ℝ := (Set.Ioi (0 : ℝ)).indicator φ
  have hφ₀_int : Integrable φ₀ :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hφ_int
  have hfx : φ₀ x = φ x := Set.indicator_of_mem hx φ
  have hφ₀_cont : ContinuousAt φ₀ x := by
    have hev : φ₀ =ᶠ[𝓝 x] φ :=
      eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) fun xi hxi ↦ Set.indicator_of_mem hxi φ
    rw [ContinuousAt, hfx]
    exact hφ_cont.tendsto.congr' hev.symm
  let f₀ : ℝ → ℝ → ℝ := fun xi theta ↦ if 0 < xi then f xi theta else 0
  have hf₀_meas : Measurable (Function.uncurry f₀) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_fst) hf_meas measurable_const
  have hf₀_bdd : ∀ xi theta : ℝ, |f₀ xi theta| ≤ M := fun xi theta ↦ by
    dsimp only [f₀]
    split_ifs
    · exact hf_bdd xi theta
    · simpa only [abs_zero] using hM
  have hwhole := tendsto_wholeLineRemainder_nhdsGT ha hM b hφ₀_cont hφ₀_int hf₀_meas hf₀_bdd
  rw [hfx] at hwhole
  refine hwhole.congr' (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [wholeLineRemainder_eq_heatGreenKernel, semiInfRemainder_eq_heatGreenKernel]
  congr 1
  · rw [← integral_indicator measurableSet_Ioi]
    exact integral_congr_ae (Eventually.of_forall fun xi ↦ by
      by_cases hxi : xi ∈ Set.Ioi (0 : ℝ) <;> simp [φ₀, hxi])
  · refine intervalIntegral.integral_congr fun theta _ ↦ ?_
    rw [← integral_indicator measurableSet_Ioi]
    exact integral_congr_ae (Eventually.of_forall fun xi ↦ by
      by_cases hxi : 0 < xi <;> simp [f₀, hxi])

end Papers.arxiv_2305_12911
