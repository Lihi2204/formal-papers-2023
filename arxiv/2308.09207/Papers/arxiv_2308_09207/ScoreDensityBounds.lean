module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harvey Klyne, Rajen D. Shah, "Average
   partial effect estimation using double machine learning", arXiv:2308.09207,
   https://arxiv.org/abs/2308.09207, DOI: https://doi.org/10.1214/25-aos2563. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.SubGaussianMoments

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Univariate Score Identities, Density Bounds, and Sub-Gaussian Moments

Univariate location score calculus and Appendix D auxiliary lemmas from Harvey Klyne and
Rajen D. Shah, *Average partial effect estimation using double machine learning*
(`main_aos.tex`).

## Main declarations

- **Univariate score function & differential identities**:
  - `univariateScore`, `univariateScore_def`, `univariateScore_apply`,
    `univariateScore_eq_deriv_log`, `differentiable_univariateScore`,
    `continuous_univariateScore`, `deriv_univariateScore`, `deriv_deriv_eq_univariateScore`,
    `abs_univariateScore_sub_le`, `univariateScore_comp_neg`.
- **Appendix D auxiliary lemmas**:
  - `le_two_mul_sqrt_two_mul_of_abs_deriv_univariateScore_le`,
    `pos_of_abs_deriv_univariateScore_le`.
  - `neg_two_mul_sqrt_two_mul_rpow_le_deriv_deriv_of_univariateScore`.
  - `tendsto_atTop_and_atBot_nhds_zero_of_abs_deriv_univariateScore_le`.
  - `exists_tendsto_zero_or_lintegral_Ici_eq_top_of_continuous`,
    `exists_tendsto_atBot_atTop_nhds_zero_of_continuous_of_integrable`.
  - `exists_tendsto_univariateScore_pow_odd_mul_nhds_zero`.
  - `hasSubgaussianMGF_integral_abs_rpow_le_mul_Gamma`.
  - `hasSubgaussianMGF_integrable_and_integral_exp_sq_div_le`,
    `hasSubgaussianMGF_integrable_exp_sq_div`, `hasSubgaussianMGF_integral_exp_sq_div_le`,
    `hasSubgaussianMGF_integral_sq_le`.
  - `one_add_sq_div_two_le_cosh`.

## Source correspondence

- `main_aos.tex`:
  - Section 2.1: `univariateScore`, `univariateScore_eq_deriv_log`.
  - Section 4.2.2: `hasSubgaussianMGF_integral_sq_le`.
  - Appendix D:
    - `\label{lem:pbounded}`: `le_two_mul_sqrt_two_mul_of_abs_deriv_univariateScore_le`,
      `pos_of_abs_deriv_univariateScore_le`.
    - `\label{lem:p''bounded}`:
      `neg_two_mul_sqrt_two_mul_rpow_le_deriv_deriv_of_univariateScore`.
    - `\label{lem:pconvergent}`:
      `tendsto_atTop_and_atBot_nhds_zero_of_abs_deriv_univariateScore_le`.
    - `\label{lem:boundaryconvergent}`:
      `exists_tendsto_zero_or_lintegral_Ici_eq_top_of_continuous`,
      `exists_tendsto_atBot_atTop_nhds_zero_of_continuous_of_integrable`.
    - `\label{lem:scoreboundaryconvergent}`:
      `exists_tendsto_univariateScore_pow_odd_mul_nhds_zero`.
    - `\label{lem:subgmoment}`: `hasSubgaussianMGF_integral_abs_rpow_le_mul_Gamma`.
    - `\label{lem:subgsquaremgf}`: `hasSubgaussianMGF_integrable_and_integral_exp_sq_div_le`,
      `hasSubgaussianMGF_integrable_exp_sq_div`, `hasSubgaussianMGF_integral_exp_sq_div_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_09207

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal MeasureTheory Nat NNReal ProbabilityTheory Topology

/-! ### 1. Univariate Score Function and Basic Differential Identities -/

section UnivariateScore

/-- The univariate location score function `ρ(x) = p'(x) / p(x)` of a real-valued density
`p : ℝ → ℝ`. -/
noncomputable def univariateScore (p : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv p x / p x

/-- Definitional unfolding of `univariateScore`. -/
theorem univariateScore_def (p : ℝ → ℝ) :
    univariateScore p = fun x ↦ deriv p x / p x := by
  rfl

/-- Pointwise evaluation of `univariateScore`. -/
@[simp, grind =]
theorem univariateScore_apply (p : ℝ → ℝ) (x : ℝ) :
    univariateScore p x = deriv p x / p x := by
  rfl

/-- At any point `x` where `p x > 0` and `p` is differentiable, `univariateScore p x` agrees with
the logarithmic derivative `deriv (fun y ↦ Real.log (p y)) x`. -/
theorem univariateScore_eq_deriv_log {p : ℝ → ℝ} {x : ℝ} (hp_pos : 0 < p x)
    (hp_diff : DifferentiableAt ℝ p x) :
    univariateScore p x = deriv (fun y ↦ Real.log (p y)) x := by
  rw [univariateScore_apply, ((hp_diff.hasDerivAt.log hp_pos.ne').deriv)]

/-- If `p` and `deriv p` are differentiable on `ℝ` and `p` is strictly positive everywhere, then
`univariateScore p` is differentiable on `ℝ`. -/
theorem differentiable_univariateScore {p : ℝ → ℝ} (hp : Differentiable ℝ p)
    (hp' : Differentiable ℝ (deriv p)) (hpos : ∀ x, 0 < p x) :
    Differentiable ℝ (univariateScore p) := by
  rw [univariateScore_def]
  exact hp'.div hp fun x ↦ (hpos x).ne'

/-- If `p` and `deriv p` are differentiable on `ℝ` and `p` is strictly positive everywhere, then
`univariateScore p` is continuous on `ℝ`. -/
theorem continuous_univariateScore {p : ℝ → ℝ} (hp : Differentiable ℝ p)
    (hp' : Differentiable ℝ (deriv p)) (hpos : ∀ x, 0 < p x) :
    Continuous (univariateScore p) :=
  (differentiable_univariateScore hp hp' hpos).continuous

/-- Second-derivative identity for the univariate score of a strictly positive twice-differentiable
function `p`: `deriv (univariateScore p) x = deriv (deriv p) x / p x - (univariateScore p x) ^ 2`.
-/
theorem deriv_univariateScore {p : ℝ → ℝ} (hp : Differentiable ℝ p)
    (hp' : Differentiable ℝ (deriv p)) (hpos : ∀ x, 0 < p x) (x : ℝ) :
    deriv (univariateScore p) x = deriv (deriv p) x / p x - (univariateScore p x) ^ 2 := by
  have hne : p x ≠ 0 := (hpos x).ne'
  have hd : HasDerivAt (univariateScore p)
      ((deriv (deriv p) x * p x - deriv p x * deriv p x) / (p x) ^ 2) x := by
    rw [univariateScore_def]
    exact (hp' x).hasDerivAt.div (hp x).hasDerivAt hne
  rw [hd.deriv, univariateScore_apply]
  field_simp [hne]

/-- Representation of the second derivative `deriv (deriv p) x` in terms of `univariateScore p`:
`deriv (deriv p) x = (deriv (univariateScore p) x + (univariateScore p x) ^ 2) * p x`. -/
theorem deriv_deriv_eq_univariateScore {p : ℝ → ℝ} (hp : Differentiable ℝ p)
    (hp' : Differentiable ℝ (deriv p)) (hpos : ∀ x, 0 < p x) (x : ℝ) :
    deriv (deriv p) x = (deriv (univariateScore p) x + (univariateScore p x) ^ 2) * p x := by
  have hne : p x ≠ 0 := (hpos x).ne'
  rw [deriv_univariateScore hp hp' hpos x]
  field_simp [hne]
  ring

/-- Global Lipschitz bound for `univariateScore p` when `|deriv (univariateScore p) x| ≤ C`
everywhere on `ℝ`. -/
theorem abs_univariateScore_sub_le {p : ℝ → ℝ} {C : ℝ} (hp : Differentiable ℝ p)
    (hp' : Differentiable ℝ (deriv p)) (hpos : ∀ x, 0 < p x)
    (hC : ∀ x, |deriv (univariateScore p) x| ≤ C) (x y : ℝ) :
    |univariateScore p x - univariateScore p y| ≤ C * |x - y| := by
  have hdiff := differentiable_univariateScore hp hp' hpos
  simpa only [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ hdiff z)
      (fun z _ ↦ by simpa only [Real.norm_eq_abs] using hC z) (mem_univ y) (mem_univ x)

private lemma integrable_of_integral_eq_one {p : ℝ → ℝ} (hint : ∫ x, p x = 1) :
    Integrable p volume := by
  by_contra h
  rw [integral_undef h] at hint
  exact zero_ne_one hint

private lemma deriv_comp_neg_eq {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x : ℝ) :
    deriv (fun y ↦ f (-y)) x = -deriv f (-x) := by
  have hd : HasDerivAt (f ∘ Neg.neg) (deriv f (-x) * -1) x :=
    (hf (-x)).hasDerivAt.comp x (hasDerivAt_neg x)
  have heq : (f ∘ Neg.neg) = fun y ↦ f (-y) := rfl
  rw [← heq, hd.deriv]
  ring

/-- Reflection identity for `univariateScore`:
`univariateScore (fun y ↦ p (-y)) x = -univariateScore p (-x)`. -/
theorem univariateScore_comp_neg {p : ℝ → ℝ} (hp : Differentiable ℝ p) (x : ℝ) :
    univariateScore (fun y ↦ p (-y)) x = -univariateScore p (-x) := by
  rw [univariateScore_apply, univariateScore_apply, deriv_comp_neg_eq hp x, neg_div]

private lemma deriv_univariateScore_comp_neg {p : ℝ → ℝ} (hp : Differentiable ℝ p)
    (hp' : Differentiable ℝ (deriv p)) (hpos : ∀ x, 0 < p x) (x : ℝ) :
    deriv (univariateScore (fun y ↦ p (-y))) x = deriv (univariateScore p) (-x) := by
  have hfn : univariateScore (fun y ↦ p (-y)) = fun y ↦ -univariateScore p (-y) :=
    funext (univariateScore_comp_neg hp)
  have hdiff := differentiable_univariateScore hp hp' hpos
  rw [hfn, show (fun y ↦ -univariateScore p (-y)) = -fun y ↦ univariateScore p (-y) from rfl,
    deriv.neg, deriv_comp_neg_eq hdiff x, neg_neg]

end UnivariateScore

/-! ### 2. Appendix D Lemmas: Density Bounds, Vanishing Tails, and Sub-Gaussian Moments -/

section AppendixD

/-- Uniform upper bound on a twice-differentiable positive unit-integral density with `C`-Lipschitz
score: `p x ≤ 2 * √(2 * C)` for all `x : ℝ`. -/
theorem le_two_mul_sqrt_two_mul_of_abs_deriv_univariateScore_le {p : ℝ → ℝ} {C : ℝ}
    (hp : Differentiable ℝ p) (hp' : Differentiable ℝ (deriv p)) (hpos : ∀ x, 0 < p x)
    (hint : ∫ x, p x = 1) (hC : ∀ x, |deriv (univariateScore p) x| ≤ C) (x₀ : ℝ) :
    p x₀ ≤ 2 * Real.sqrt (2 * C) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hint_p : Integrable p volume := integrable_of_integral_eq_one hint
  by_contra! hgt
  set m : ℝ := p x₀
  have hm_pos : 0 < m := hpos x₀
  have ha_ex : ∃ a ∈ Icc (x₀ - 3 / m) x₀, p a < m / 2 := by
    by_contra! hge
    have h1 : ∫ _ in Icc (x₀ - 3 / m) x₀, (m / 2 : ℝ) ≤ ∫ x in Icc (x₀ - 3 / m) x₀, p x :=
      setIntegral_mono_on (integrableOn_const (by simp)) hint_p.integrableOn measurableSet_Icc hge
    have h2 : ∫ x in Icc (x₀ - 3 / m) x₀, p x ≤ ∫ x, p x :=
      setIntegral_le_integral hint_p (.of_forall fun x ↦ (hpos x).le)
    have hlen : x₀ - 3 / m ≤ x₀ := by linarith [div_pos (zero_lt_three' ℝ) hm_pos]
    rw [setIntegral_const, Real.volume_real_Icc_of_le hlen, smul_eq_mul] at h1
    rw [hint] at h2
    have hval : (x₀ - (x₀ - 3 / m)) * (m / 2) = 3 / 2 := by field_simp [hm_pos.ne']; ring
    linarith
  have hb_ex : ∃ b ∈ Icc x₀ (x₀ + 3 / m), p b < m / 2 := by
    by_contra! hge
    have h1 : ∫ _ in Icc x₀ (x₀ + 3 / m), (m / 2 : ℝ) ≤ ∫ x in Icc x₀ (x₀ + 3 / m), p x :=
      setIntegral_mono_on (integrableOn_const (by simp)) hint_p.integrableOn measurableSet_Icc hge
    have h2 : ∫ x in Icc x₀ (x₀ + 3 / m), p x ≤ ∫ x, p x :=
      setIntegral_le_integral hint_p (.of_forall fun x ↦ (hpos x).le)
    have hlen : x₀ ≤ x₀ + 3 / m := by linarith [div_pos (zero_lt_three' ℝ) hm_pos]
    rw [setIntegral_const, Real.volume_real_Icc_of_le hlen, smul_eq_mul] at h1
    rw [hint] at h2
    have hval : (x₀ + 3 / m - x₀) * (m / 2) = 3 / 2 := by field_simp [hm_pos.ne']; ring
    linarith
  rcases ha_ex with ⟨a, ⟨_, hax₀⟩, hpa⟩
  rcases hb_ex with ⟨b, ⟨hx₀b, _⟩, hpb⟩
  obtain ⟨x₁, hx₁_mem, hx₁_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨x₀, hax₀, hx₀b⟩ hp.continuous.continuousOn
  set M : ℝ := p x₁
  have hmM : m ≤ M := hx₁_max ⟨hax₀, hx₀b⟩
  have hM_gt : 2 * Real.sqrt (2 * C) < M := hgt.trans_le hmM
  have hM_pos : 0 < M := hm_pos.trans_le hmM
  have hx₁_ne_a : x₁ ≠ a := fun h ↦ by have heq : M = p a := congrArg p h; linarith
  have hx₁_ne_b : x₁ ≠ b := fun h ↦ by have heq : M = p b := congrArg p h; linarith
  have hx₁_ioo : x₁ ∈ Ioo a b :=
    ⟨lt_of_le_of_ne hx₁_mem.1 hx₁_ne_a.symm, lt_of_le_of_ne hx₁_mem.2 hx₁_ne_b⟩
  have hp'x₁ : deriv p x₁ = 0 :=
    (hx₁_max.isLocalMax (Icc_mem_nhds hx₁_ioo.1 hx₁_ioo.2)).deriv_eq_zero
  set S : Set ℝ := Icc a x₁ ∩ {x | p x ≤ M / 2}
  have haS : a ∈ S := ⟨⟨le_rfl, hx₁_ioo.1.le⟩, show p a ≤ M / 2 by linarith⟩
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_le hp.continuous continuous_const)
  have hS_bdd : BddAbove S := ⟨x₁, fun x hx ↦ hx.1.2⟩
  set x_minus : ℝ := sSup S
  have hxm_mem : x_minus ∈ S := hS_closed.csSup_mem ⟨a, haS⟩ hS_bdd
  have hpxm : p x_minus ≤ M / 2 := hxm_mem.2
  have hxm_lt : x_minus < x₁ := lt_of_le_of_ne hxm_mem.1.2 fun h ↦ by
    have : M ≤ M / 2 := by simpa [M, h] using hpxm
    linarith
  have hge_half : ∀ x ∈ Ioc x_minus x₁, M / 2 ≤ p x := fun x hx ↦ by
    by_contra! hlt
    exact hx.1.not_ge (le_csSup hS_bdd ⟨⟨hxm_mem.1.1.trans hx.1.le, hx.2⟩, hlt.le⟩)
  have hint_len : (x₁ - x_minus) * (M / 2) ≤ 1 := by
    calc (x₁ - x_minus) * (M / 2)
        = ∫ _ in Ioc x_minus x₁, (M / 2 : ℝ) := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le hxm_lt.le, smul_eq_mul]
      _ ≤ ∫ x in Ioc x_minus x₁, p x :=
          setIntegral_mono_on (integrableOn_const (by simp)) hint_p.integrableOn measurableSet_Ioc
            hge_half
      _ ≤ ∫ x, p x := setIntegral_le_integral hint_p (.of_forall fun x ↦ (hpos x).le)
      _ = 1 := hint
  have hlen_le : x₁ - x_minus ≤ 2 / M := by rw [le_div_iff₀ hM_pos]; linarith
  obtain ⟨c, hc_mem, hc_eq⟩ :=
    exists_deriv_eq_slope p hxm_lt hp.continuous.continuousOn hp.differentiableOn
  have hc_pos : 0 < x₁ - c := sub_pos.mpr hc_mem.2
  have hxm_pos : 0 < x₁ - x_minus := sub_pos.mpr hxm_lt
  have hpc_ge : M ^ 2 / 4 ≤ deriv p c := by
    rw [hc_eq]
    calc M ^ 2 / 4 = (M / 2) / (2 / M) := by field_simp [hM_pos.ne']; ring
      _ ≤ (M / 2) / (x₁ - x_minus) :=
          div_le_div_of_nonneg_left (by positivity) hxm_pos hlen_le
      _ ≤ (M - p x_minus) / (x₁ - x_minus) :=
          div_le_div_of_nonneg_right (by linarith) hxm_pos.le
  obtain ⟨xs, hxs_mem, hxs_eq⟩ :=
    exists_deriv_eq_slope (deriv p) hc_mem.2 hp'.continuous.continuousOn hp'.differentiableOn
  have hc_len : x₁ - c ≤ 2 / M := by linarith [hc_mem.1]
  have hp''_le : deriv (deriv p) xs ≤ -M ^ 3 / 8 := by
    rw [hxs_eq, hp'x₁, zero_sub, neg_div]
    have hdiv : M ^ 3 / 8 ≤ deriv p c / (x₁ - c) := by
      calc M ^ 3 / 8 = (M ^ 2 / 4) / (2 / M) := by field_simp [hM_pos.ne']; ring
        _ ≤ (M ^ 2 / 4) / (x₁ - c) :=
            div_le_div_of_nonneg_left (by positivity) hc_pos hc_len
        _ ≤ deriv p c / (x₁ - c) :=
            div_le_div_of_nonneg_right hpc_ge hc_pos.le
    linarith
  have hpxs_le : p xs ≤ M :=
    hx₁_max ⟨hxm_mem.1.1.trans (hc_mem.1.le.trans hxs_mem.1.le), hxs_mem.2.le.trans hx₁_ioo.2.le⟩
  have hp''_ge : -C * M ≤ deriv (deriv p) xs := by
    rw [deriv_deriv_eq_univariateScore hp hp' hpos xs]
    have h2 : -C ≤ deriv (univariateScore p) xs + (univariateScore p xs) ^ 2 := by
      linarith [neg_le_of_abs_le (hC xs), sq_nonneg (univariateScore p xs)]
    calc -C * M ≤ -C * p xs := by nlinarith
      _ ≤ (deriv (univariateScore p) xs + (univariateScore p xs) ^ 2) * p xs :=
          mul_le_mul_of_nonneg_right h2 (hpos xs).le
  have hM2 : M ^ 2 ≤ 8 * C := by nlinarith
  have hsq : (2 * Real.sqrt (2 * C)) ^ 2 = 8 * C := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  nlinarith [Real.sqrt_nonneg (2 * C)]

/-- Strict positivity `0 < C` of any uniform derivative bound `|deriv (univariateScore p) x| ≤ C`
for a strictly positive twice-differentiable unit-integral density `p`. -/
theorem pos_of_abs_deriv_univariateScore_le {p : ℝ → ℝ} {C : ℝ} (hp : Differentiable ℝ p)
    (hp' : Differentiable ℝ (deriv p)) (hpos : ∀ x, 0 < p x) (hint : ∫ x, p x = 1)
    (hC : ∀ x, |deriv (univariateScore p) x| ≤ C) : 0 < C := by
  by_contra! hle
  have h0 := le_two_mul_sqrt_two_mul_of_abs_deriv_univariateScore_le hp hp' hpos hint hC 0
  rw [Real.sqrt_eq_zero_of_nonpos (by linarith), mul_zero] at h0
  linarith [hpos 0]

/-- Uniform lower bound `-2 * √2 * C ^ (3 / 2) ≤ deriv (deriv p) x` for a twice-differentiable
positive unit-integral density with `C`-Lipschitz score. -/
theorem neg_two_mul_sqrt_two_mul_rpow_le_deriv_deriv_of_univariateScore {p : ℝ → ℝ} {C : ℝ}
    (hp : Differentiable ℝ p) (hp' : Differentiable ℝ (deriv p)) (hpos : ∀ x, 0 < p x)
    (hint : ∫ x, p x = 1) (hC : ∀ x, |deriv (univariateScore p) x| ≤ C) (x : ℝ) :
    -2 * Real.sqrt 2 * C ^ ((3 : ℝ) / 2) ≤ deriv (deriv p) x := by
  have hC_pos : 0 < C := pos_of_abs_deriv_univariateScore_le hp hp' hpos hint hC
  have hp_le := le_two_mul_sqrt_two_mul_of_abs_deriv_univariateScore_le hp hp' hpos hint hC x
  have h_alg : C * (2 * Real.sqrt (2 * C)) = 2 * Real.sqrt 2 * C ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_eq_rpow C]
    have hpow : C * C ^ ((1 : ℝ) / 2) = C ^ ((3 : ℝ) / 2) := by
      calc C * C ^ ((1 : ℝ) / 2)
          = C ^ (1 : ℝ) * C ^ ((1 : ℝ) / 2) := by rw [Real.rpow_one]
        _ = C ^ ((3 : ℝ) / 2) := by rw [← Real.rpow_add hC_pos]; norm_num
    calc C * (2 * (Real.sqrt 2 * C ^ ((1 : ℝ) / 2)))
        = 2 * Real.sqrt 2 * (C * C ^ ((1 : ℝ) / 2)) := by ring
      _ = 2 * Real.sqrt 2 * C ^ ((3 : ℝ) / 2) := by rw [hpow]
  rw [deriv_deriv_eq_univariateScore hp hp' hpos x]
  have h1 : -C ≤ deriv (univariateScore p) x + (univariateScore p x) ^ 2 := by
    linarith [neg_le_of_abs_le (hC x), sq_nonneg (univariateScore p x)]
  calc -2 * Real.sqrt 2 * C ^ ((3 : ℝ) / 2)
      = -(C * (2 * Real.sqrt (2 * C))) := by rw [h_alg]; ring
    _ ≤ -C * p x := by nlinarith
    _ ≤ (deriv (univariateScore p) x + (univariateScore p x) ^ 2) * p x :=
        mul_le_mul_of_nonneg_right h1 (hpos x).le

private lemma tendsto_atTop_nhds_zero_of_abs_deriv_univariateScore_le {p : ℝ → ℝ} {C : ℝ}
    (hp : Differentiable ℝ p) (hp' : Differentiable ℝ (deriv p)) (hpos : ∀ x, 0 < p x)
    (hint : ∫ x, p x = 1) (hC : ∀ x, |deriv (univariateScore p) x| ≤ C) :
    Tendsto p atTop (𝓝 0) := by
  have hC_pos : 0 < C := pos_of_abs_deriv_univariateScore_le hp hp' hpos hint hC
  have hint_p : Integrable p volume := integrable_of_integral_eq_one hint
  set K : ℝ := Real.sqrt 2 * C ^ ((3 : ℝ) / 2)
  have hK_pos : 0 < K := by positivity
  have hquad : ∀ x₀ x : ℝ, p x₀ + (x - x₀) * deriv p x₀ - K * (x - x₀) ^ 2 ≤ p x := by
    intro x₀ x
    set q : ℝ → ℝ := fun y ↦ p y - (p x₀ + (y - x₀) * deriv p x₀ - K * (y - x₀) ^ 2)
    have hq_deriv : ∀ y, HasDerivAt q (deriv p y - deriv p x₀ + 2 * K * (y - x₀)) y := fun y ↦ by
      have hlin : HasDerivAt (fun z ↦ p x₀ + (z - x₀) * deriv p x₀) (deriv p x₀) y := by
        simpa using ((hasDerivAt_id y).sub_const x₀).mul_const (deriv p x₀) |>.const_add (p x₀)
      have h0 : HasDerivAt (fun z ↦ z - x₀) 1 y := by simpa using (hasDerivAt_id y).sub_const x₀
      have hsq : HasDerivAt (fun z ↦ K * (z - x₀) ^ 2) (2 * K * (y - x₀)) y :=
        ((h0.pow 2).const_mul K).congr_deriv (by push_cast; ring)
      exact ((hp y).hasDerivAt.sub (hlin.sub hsq)).congr_deriv (by ring)
    have hq'_eq : deriv q = fun y ↦ deriv p y - deriv p x₀ + 2 * K * (y - x₀) :=
      funext fun y ↦ (hq_deriv y).deriv
    have hq''_deriv : ∀ y, HasDerivAt (deriv q) (deriv (deriv p) y + 2 * K) y := fun y ↦ by
      rw [hq'_eq]
      have hlin : HasDerivAt (fun z ↦ 2 * K * (z - x₀)) (2 * K) y := by
        simpa using ((hasDerivAt_id y).sub_const x₀).const_mul (2 * K)
      exact ((hp' y).hasDerivAt.sub_const (deriv p x₀)).add hlin
    have hq'_mono : Monotone (deriv q) := by
      refine monotone_of_deriv_nonneg (fun y ↦ (hq''_deriv y).differentiableAt) fun y ↦ ?_
      rw [(hq''_deriv y).deriv]
      have hb := neg_two_mul_sqrt_two_mul_rpow_le_deriv_deriv_of_univariateScore hp hp' hpos hint
        hC y
      dsimp [K]; linarith
    have hq'0 : deriv q x₀ = 0 := by rw [hq'_eq]; ring
    have hq_diff : Differentiable ℝ q := fun y ↦ (hq_deriv y).differentiableAt
    have hq0 : q x₀ = 0 := by dsimp [q]; ring
    have hq_nonneg : 0 ≤ q x := by
      rcases le_total x₀ x with hle | hle
      · have hmono : MonotoneOn q (Ici x₀) :=
          monotoneOn_of_deriv_nonneg (convex_Ici x₀) hq_diff.continuous.continuousOn
            hq_diff.differentiableOn fun y hy ↦ by
              rw [interior_Ici] at hy; exact hq'0 ▸ hq'_mono hy.le
        exact hq0 ▸ hmono self_mem_Ici hle hle
      · have hanti : AntitoneOn q (Iic x₀) :=
          antitoneOn_of_deriv_nonpos (convex_Iic x₀) hq_diff.continuous.continuousOn
            hq_diff.differentiableOn fun y hy ↦ by
              rw [interior_Iic] at hy; exact hq'0 ▸ hq'_mono hy.le
        exact hq0 ▸ hanti hle self_mem_Iic hle
    dsimp [q] at hq_nonneg; linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  set r : ℝ := Real.sqrt (ε / (2 * K))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : K * r ^ 2 = ε / 2 := by
    rw [Real.sq_sqrt (by positivity : 0 ≤ ε / (2 * K))]; field_simp [hK_pos.ne']
  have htail : Tendsto (fun n : ℕ ↦ ∫ x in Ici (n : ℝ), p x) atTop (𝓝 0) :=
    tendsto_integral_Ici_zero tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htail) (r * (ε / 2)) (by positivity)
  refine ⟨(N : ℝ) + r, fun x₀ hx₀ ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (hpos x₀)]
  by_contra! hge
  obtain ⟨u, hu_ge, hu_int⟩ : ∃ u : ℝ, (N : ℝ) ≤ u ∧
      r * (ε / 2) ≤ ∫ x in Icc u (u + r), p x := by
    rcases le_or_gt 0 (deriv p x₀) with hd | hd
    · refine ⟨x₀, by linarith, ?_⟩
      have hsub : ∀ x ∈ Icc x₀ (x₀ + r), ε / 2 ≤ p x := fun x hx ↦ by
        have hdx : 0 ≤ (x - x₀) * deriv p x₀ := mul_nonneg (sub_nonneg.mpr hx.1) hd
        have hsq : (x - x₀) ^ 2 ≤ r ^ 2 := by nlinarith [hx.1, hx.2]
        have hKsq : K * (x - x₀) ^ 2 ≤ ε / 2 := by nlinarith [hK_pos]
        linarith [hquad x₀ x]
      calc r * (ε / 2) = ∫ _ in Icc x₀ (x₀ + r), (ε / 2 : ℝ) := by
            rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]; ring
        _ ≤ ∫ x in Icc x₀ (x₀ + r), p x :=
            setIntegral_mono_on (integrableOn_const (by simp)) hint_p.integrableOn
              measurableSet_Icc hsub
    · refine ⟨x₀ - r, by linarith, ?_⟩
      have hsub : ∀ x ∈ Icc (x₀ - r) x₀, ε / 2 ≤ p x := fun x hx ↦ by
        have hdx : 0 ≤ (x - x₀) * deriv p x₀ :=
          mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx.2) hd.le
        have hsq : (x - x₀) ^ 2 ≤ r ^ 2 := by nlinarith [hx.1, hx.2]
        have hKsq : K * (x - x₀) ^ 2 ≤ ε / 2 := by nlinarith [hK_pos]
        linarith [hquad x₀ x]
      rw [show x₀ - r + r = x₀ by ring]
      calc r * (ε / 2) = ∫ _ in Icc (x₀ - r) x₀, (ε / 2 : ℝ) := by
            rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]; ring
        _ ≤ ∫ x in Icc (x₀ - r) x₀, p x :=
            setIntegral_mono_on (integrableOn_const (by simp)) hint_p.integrableOn
              measurableSet_Icc hsub
  have hle_tail : ∫ x in Icc u (u + r), p x ≤ ∫ x in Ici (N : ℝ), p x :=
    setIntegral_mono_set hint_p.integrableOn (.of_forall fun x ↦ (hpos x).le)
      (Eventually.of_forall fun x hx ↦ hu_ge.trans hx.1)
  have hlt_tail : ∫ x in Ici (N : ℝ), p x < r * (ε / 2) := by
    have hdist := hN N le_rfl
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (setIntegral_nonneg measurableSet_Ici fun x _ ↦ (hpos x).le)] at hdist
    exact hdist
  linarith

/-- Both tails of a twice-differentiable positive unit-integral density with `C`-Lipschitz score
vanish at infinity: `Tendsto p atTop (𝓝 0) ∧ Tendsto p atBot (𝓝 0)`. -/
theorem tendsto_atTop_and_atBot_nhds_zero_of_abs_deriv_univariateScore_le {p : ℝ → ℝ} {C : ℝ}
    (hp : Differentiable ℝ p) (hp' : Differentiable ℝ (deriv p)) (hpos : ∀ x, 0 < p x)
    (hint : ∫ x, p x = 1) (hC : ∀ x, |deriv (univariateScore p) x| ≤ C) :
    Tendsto p atTop (𝓝 0) ∧ Tendsto p atBot (𝓝 0) := by
  refine ⟨tendsto_atTop_nhds_zero_of_abs_deriv_univariateScore_le hp hp' hpos hint hC, ?_⟩
  set q : ℝ → ℝ := fun x ↦ p (-x)
  have hq : Differentiable ℝ q := hp.comp differentiable_neg
  have hq' : Differentiable ℝ (deriv q) := by
    rw [show deriv q = fun x ↦ -deriv p (-x) from funext (deriv_comp_neg_eq hp)]
    exact (hp'.comp differentiable_neg).neg
  have hq_int : ∫ x, q x = 1 := by simpa only [q, integral_neg_eq_self] using hint
  have hq_C : ∀ x, |deriv (univariateScore q) x| ≤ C := fun x ↦ by
    rw [deriv_univariateScore_comp_neg hp hp' hpos x]; exact hC (-x)
  have htop := tendsto_atTop_nhds_zero_of_abs_deriv_univariateScore_le hq hq'
    (fun x ↦ hpos (-x)) hq_int hq_C
  simpa only [q, Function.comp_def, neg_neg] using htop.comp tendsto_neg_atBot_atTop

/-- Boundary-convergence trichotomy on `[A, ∞)` for any continuous function `f : ℝ → ℝ`: either
`f (a n) → 0` along some sequence `a n → +∞`, or `f` is bounded strictly above some `ε > 0` on a
half-line `[A, ∞)` (forcing infinite upper Lebesgue integral), or `f < -ε` on some `[A, ∞)`
(forcing infinite upper Lebesgue integral of `-f`). -/
theorem exists_tendsto_zero_or_lintegral_Ici_eq_top_of_continuous {f : ℝ → ℝ}
    (hf : Continuous f) :
    (∃ a : ℕ → ℝ, Tendsto a atTop atTop ∧ Tendsto (f ∘ a) atTop (𝓝 0)) ∨
      (∃ A : ℝ, ∃ ε > 0, (∀ x ≥ A, ε < f x) ∧
        ∫⁻ x in Ici A, ENNReal.ofReal (f x) = ⊤) ∨
      (∃ A : ℝ, ∃ ε > 0, (∀ x ≥ A, f x < -ε) ∧
        ∫⁻ x in Ici A, ENNReal.ofReal (-f x) = ⊤) := by
  have h_inf : ∀ (g : ℝ → ℝ) (A ε : ℝ), 0 < ε → (∀ x ≥ A, ε < g x) →
      ∫⁻ x in Ici A, ENNReal.ofReal (g x) = ⊤ := fun g A ε hε hg ↦ by
    rw [← top_le_iff]
    calc (⊤ : ℝ≥0∞) = ENNReal.ofReal ε * volume (Ici A) := by
          rw [Real.volume_Ici, ENNReal.mul_top ((ENNReal.ofReal_pos.mpr hε).ne')]
      _ = ∫⁻ _ in Ici A, ENNReal.ofReal ε := (setLIntegral_const (Ici A) _).symm
      _ ≤ ∫⁻ x in Ici A, ENNReal.ofReal (g x) :=
          setLIntegral_mono' measurableSet_Ici fun x hx ↦ ENNReal.ofReal_le_ofReal (hg x hx).le
  by_cases hb : ∃ A : ℝ, ∃ ε > 0, ∀ x ≥ A, ε < f x
  · rcases hb with ⟨A, ε, hε, hA⟩
    exact Or.inr (Or.inl ⟨A, ε, hε, hA, h_inf f A ε hε hA⟩)
  by_cases hc : ∃ A : ℝ, ∃ ε > 0, ∀ x ≥ A, f x < -ε
  · rcases hc with ⟨A, ε, hε, hA⟩
    refine Or.inr (Or.inr ⟨A, ε, hε, hA, h_inf (-f) A ε hε fun x hx ↦ ?_⟩)
    simp only [Pi.neg_apply]; linarith [hA x hx]
  push Not at hb hc
  left
  have hex : ∀ n : ℕ, ∃ z : ℝ, (n : ℝ) ≤ z ∧ |f z| ≤ 1 / ((n : ℝ) + 1) := fun n ↦ by
    set δ : ℝ := 1 / ((n : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    obtain ⟨x, hx_ge, hfx⟩ := hb (n : ℝ) δ hδ
    obtain ⟨y, hy_ge, hfy⟩ := hc (n : ℝ) δ hδ
    by_cases hx_low : -δ ≤ f x
    · exact ⟨x, hx_ge, abs_le.mpr ⟨hx_low, hfx⟩⟩
    by_cases hy_up : f y ≤ δ
    · exact ⟨y, hy_ge, abs_le.mpr ⟨hfy, hy_up⟩⟩
    push Not at hx_low hy_up
    have h0_mem : (0 : ℝ) ∈ uIcc (f x) (f y) := by
      rw [uIcc_of_le (by linarith : f x ≤ f y)]; exact ⟨by linarith, by linarith⟩
    obtain ⟨z, hz_mem, hfz⟩ := intermediate_value_uIcc (a := x) (b := y) hf.continuousOn h0_mem
    have hz_ge : (n : ℝ) ≤ z := by
      rcases le_total x y with hxy | hyx
      · rw [uIcc_of_le hxy] at hz_mem; exact hx_ge.trans hz_mem.1
      · rw [uIcc_of_ge hyx] at hz_mem; exact hy_ge.trans hz_mem.1
    refine ⟨z, hz_ge, ?_⟩
    rw [hfz, abs_zero]; exact hδ.le
  choose a ha using hex
  refine ⟨a, tendsto_atTop_mono (fun n ↦ (ha n).1) tendsto_natCast_atTop_atTop, ?_⟩
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [Function.comp_apply, Real.norm_eq_abs] using (ha n).2

private lemma exists_tendsto_atTop_nhds_zero_of_continuous_of_integrable {f : ℝ → ℝ}
    (hf : Continuous f) (hint : Integrable f volume) :
    ∃ b : ℕ → ℝ, Tendsto b atTop atTop ∧ Tendsto (f ∘ b) atTop (𝓝 0) := by
  rcases exists_tendsto_zero_or_lintegral_Ici_eq_top_of_continuous hf with h | h | h
  · exact h
  · rcases h with ⟨A, _, _, _, htop⟩
    exfalso
    have hle : ∫⁻ x in Ici A, ENNReal.ofReal (f x) ≤ ∫⁻ x in Ici A, ‖f x‖ₑ :=
      setLIntegral_mono' measurableSet_Ici fun x _ ↦
        (Real.eNorm_eq_ofReal_abs (f x)) ▸ ENNReal.ofReal_le_ofReal (le_abs_self _)
    exact (htop ▸ hle).not_gt hint.integrableOn.2
  · rcases h with ⟨A, _, _, _, htop⟩
    exfalso
    have hle : ∫⁻ x in Ici A, ENNReal.ofReal (-f x) ≤ ∫⁻ x in Ici A, ‖f x‖ₑ :=
      setLIntegral_mono' measurableSet_Ici fun x _ ↦
        (Real.eNorm_eq_ofReal_abs (f x)) ▸ ENNReal.ofReal_le_ofReal (neg_le_abs _)
    exact (htop ▸ hle).not_gt hint.integrableOn.2

/-- Two-sided integrable corollary of the boundary-convergence trichotomy: any continuous Lebesgue
integrable function `f : ℝ → ℝ` admits sequences `a n → -∞` and `b n → +∞` along which
`f (a n) → 0` and `f (b n) → 0`. -/
theorem exists_tendsto_atBot_atTop_nhds_zero_of_continuous_of_integrable {f : ℝ → ℝ}
    (hf : Continuous f) (hint : Integrable f volume) :
    ∃ a b : ℕ → ℝ, Tendsto a atTop atBot ∧ Tendsto b atTop atTop ∧
      Tendsto (f ∘ a) atTop (𝓝 0) ∧ Tendsto (f ∘ b) atTop (𝓝 0) := by
  obtain ⟨b, hb_top, hfb⟩ := exists_tendsto_atTop_nhds_zero_of_continuous_of_integrable hf hint
  obtain ⟨a', ha'_top, hfa'⟩ := exists_tendsto_atTop_nhds_zero_of_continuous_of_integrable
    (hf.comp continuous_neg) hint.comp_neg
  exact ⟨fun n ↦ -a' n, b, tendsto_neg_atTop_atBot.comp ha'_top, hb_top, hfa', hfb⟩

private lemma exists_tendsto_atTop_univariateScore_pow_odd_mul_nhds_zero {p : ℝ → ℝ} {C : ℝ}
    (hp : Differentiable ℝ p) (hp' : Differentiable ℝ (deriv p)) (hpos : ∀ x, 0 < p x)
    (hint : ∫ x, p x = 1) (hC : ∀ x, |deriv (univariateScore p) x| ≤ C) (k : ℕ)
    (hk_int : Integrable (fun x ↦ (univariateScore p x) ^ (2 * k) * p x) volume) :
    ∃ b : ℕ → ℝ, Tendsto b atTop atTop ∧
      Tendsto (fun n ↦ (univariateScore p (b n)) ^ (2 * k + 1) * p (b n)) atTop (𝓝 0) := by
  have hC_pos : 0 < C := pos_of_abs_deriv_univariateScore_le hp hp' hpos hint hC
  have hint_p : Integrable p volume := integrable_of_integral_eq_one hint
  set f : ℝ → ℝ := fun x ↦ (univariateScore p x) ^ (2 * k + 1) * p x
  have hf_cont : Continuous f :=
    ((continuous_univariateScore hp hp' hpos).pow (2 * k + 1)).mul hp.continuous
  suffices h_bdd : ∀ B : ℝ, ∃ M ≥ 0, ∃ b : ℕ → ℝ, Tendsto b atTop atTop ∧
      ∀ n, B ≤ b n → |∫ x in Ioc B (b n), f x| ≤ M by
    rcases exists_tendsto_zero_or_lintegral_Ici_eq_top_of_continuous hf_cont with h | h | h
    · exact h
    · rcases h with ⟨B, ε, hε, hfB, _⟩
      obtain ⟨M, hM0, b, hb_top, hbM⟩ := h_bdd B
      obtain ⟨n, hn⟩ := (hb_top.eventually_ge_atTop (B + (M + 1) / ε)).exists
      have hM1_pos : 0 < (M + 1) / ε := div_pos (by linarith) hε
      have hBn : B ≤ b n := by linarith
      have hlow : (b n - B) * ε ≤ ∫ x in Ioc B (b n), f x := by
        calc (b n - B) * ε = ∫ _ in Ioc B (b n), ε := by
              rw [setIntegral_const, Real.volume_real_Ioc_of_le hBn, smul_eq_mul]
          _ ≤ ∫ x in Ioc B (b n), f x :=
              setIntegral_mono_on (integrableOn_const (by simp)) hf_cont.integrableOn_Ioc
                measurableSet_Ioc fun x hx ↦ (hfB x hx.1.le).le
      have hgt : M + 1 ≤ (b n - B) * ε := (div_le_iff₀ hε).mp (by linarith)
      have hup : ∫ x in Ioc B (b n), f x ≤ M := (le_abs_self _).trans (hbM n hBn)
      linarith
    · rcases h with ⟨B, ε, hε, hfB, _⟩
      obtain ⟨M, hM0, b, hb_top, hbM⟩ := h_bdd B
      obtain ⟨n, hn⟩ := (hb_top.eventually_ge_atTop (B + (M + 1) / ε)).exists
      have hM1_pos : 0 < (M + 1) / ε := div_pos (by linarith) hε
      have hBn : B ≤ b n := by linarith
      have hlow : (b n - B) * ε ≤ ∫ x in Ioc B (b n), (-f x) := by
        calc (b n - B) * ε = ∫ _ in Ioc B (b n), ε := by
              rw [setIntegral_const, Real.volume_real_Ioc_of_le hBn, smul_eq_mul]
          _ ≤ ∫ x in Ioc B (b n), (-f x) :=
              setIntegral_mono_on (integrableOn_const (by simp)) hf_cont.neg.integrableOn_Ioc
                measurableSet_Ioc fun x hx ↦ by linarith [hfB x hx.1.le]
      have hgt : M + 1 ≤ (b n - B) * ε := (div_le_iff₀ hε).mp (by linarith)
      have hup : ∫ x in Ioc B (b n), (-f x) ≤ M := by
        rw [integral_neg]; exact (neg_le_abs _).trans (hbM n hBn)
      linarith
  intro B
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hf_eq : f = deriv p := funext fun x ↦ by
      dsimp only [f]
      rw [mul_zero, zero_add, pow_one, univariateScore_apply, div_mul_cancel₀ _ (hpos x).ne']
    have hpB_pos : 0 < p B := hpos B
    refine ⟨2 * Real.sqrt (2 * C) + p B, by positivity, fun n ↦ (n : ℝ),
      tendsto_natCast_atTop_atTop, fun n hBn ↦ ?_⟩
    rw [hf_eq, ← intervalIntegral.integral_of_le hBn,
      intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hp x)
        (hp'.continuous.intervalIntegrable _ _)]
    have hpb := le_two_mul_sqrt_two_mul_of_abs_deriv_univariateScore_le hp hp' hpos hint hC (n : ℝ)
    rw [abs_le]
    constructor <;> linarith [hpos (n : ℝ), hpos B]
  · set g : ℝ → ℝ := fun x ↦ (univariateScore p x) ^ (2 * k) * p x
    have hg_cont : Continuous g :=
      ((continuous_univariateScore hp hp' hpos).pow (2 * k)).mul hp.continuous
    have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦
      mul_nonneg ((even_two_mul k).pow_nonneg _) (hpos x).le
    set h : ℝ → ℝ := fun x ↦
      2 * (k : ℝ) * deriv (univariateScore p) x * (univariateScore p x) ^ (2 * k - 1) * p x
    have hh_int : Integrable h volume := by
      have hmeas : AEStronglyMeasurable h volume :=
        (((aestronglyMeasurable_deriv (univariateScore p) volume).const_mul (2 * (k : ℝ))).mul
          (((continuous_univariateScore hp hp' hpos).pow _).aestronglyMeasurable)).mul
          hp.continuous.aestronglyMeasurable
      refine Integrable.mono' ((hint_p.add hk_int).const_mul (2 * (k : ℝ) * C)) hmeas
        (.of_forall fun x ↦ ?_)
      have hpow_le : |univariateScore p x| ^ (2 * k - 1) ≤ 1 + (univariateScore p x) ^ (2 * k) := by
        set u : ℝ := |univariateScore p x|
        have hu2k : u ^ (2 * k) = (univariateScore p x) ^ (2 * k) := (even_two_mul k).pow_abs _
        rcases le_or_gt u 1 with hu1 | hu1
        · linarith [pow_le_one₀ (abs_nonneg (univariateScore p x)) hu1 (n := 2 * k - 1),
            pow_nonneg (abs_nonneg (univariateScore p x)) (2 * k)]
        · linarith [pow_le_pow_right₀ hu1.le (Nat.sub_le (2 * k) 1)]
      rw [Real.norm_eq_abs]; dsimp only [h]
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * k),
        abs_pow, abs_of_pos (hpos x)]
      calc 2 * (k : ℝ) * |deriv (univariateScore p) x| *
            |univariateScore p x| ^ (2 * k - 1) * p x
          ≤ 2 * (k : ℝ) * C * (1 + (univariateScore p x) ^ (2 * k)) * p x := by
            have hpx : 0 ≤ p x := (hpos x).le
            gcongr; exact hC x
        _ = 2 * (k : ℝ) * C * (p x + (univariateScore p x) ^ (2 * k) * p x) := by ring
    have hg_deriv : ∀ x, HasDerivAt g (f x + h x) x := fun x ↦ by
      have hd_pow := ((differentiable_univariateScore hp hp' hpos x).hasDerivAt).pow (2 * k)
      refine (hd_pow.fun_mul (hp x).hasDerivAt).congr_deriv ?_
      dsimp only [f, h]
      have hdp : deriv p x = univariateScore p x * p x := by
        rw [univariateScore_apply, div_mul_cancel₀ _ (hpos x).ne']
      simp only [Pi.pow_apply, hdp, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
      ring
    obtain ⟨_, b, _, hb_top, _, hgb⟩ :=
      exists_tendsto_atBot_atTop_nhds_zero_of_continuous_of_integrable hg_cont hk_int
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hgb 1 zero_lt_one
    have hgB0 : 0 ≤ g B := hg_nonneg B
    have hh0 : 0 ≤ ∫ x, ‖h x‖ := integral_nonneg fun _ ↦ norm_nonneg _
    refine ⟨1 + g B + ∫ x, ‖h x‖, by positivity, fun n ↦ b (n + N),
      hb_top.comp (tendsto_add_atTop_nat N), fun n hBn ↦ ?_⟩
    have hgb_le : g (b (n + N)) ≤ 1 := by
      have hdist := hN (n + N) (Nat.le_add_left N n)
      rw [Function.comp_apply, Real.dist_eq, sub_zero, abs_of_nonneg (hg_nonneg _)] at hdist
      exact hdist.le
    have hftc : g (b (n + N)) - g B =
        (∫ x in Ioc B (b (n + N)), f x) + ∫ x in Ioc B (b (n + N)), h x := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := B) (b := b (n + N)) (fun x _ ↦ hg_deriv x)
        ((hf_cont.intervalIntegrable _ _).add hh_int.intervalIntegrable)
      rw [intervalIntegral.integral_add (hf_cont.intervalIntegrable _ _)
        hh_int.intervalIntegrable, intervalIntegral.integral_of_le hBn,
        intervalIntegral.integral_of_le hBn] at h1
      exact h1.symm
    have hh_le : |∫ x in Ioc B (b (n + N)), h x| ≤ ∫ x, ‖h x‖ := by
      calc |∫ x in Ioc B (b (n + N)), h x|
          = ‖∫ x in Ioc B (b (n + N)), h x‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ x in Ioc B (b (n + N)), ‖h x‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x, ‖h x‖ := setIntegral_le_integral hh_int.norm (.of_forall fun _ ↦ norm_nonneg _)
    rw [show ∫ x in Ioc B (b (n + N)), f x =
      g (b (n + N)) - g B - ∫ x in Ioc B (b (n + N)), h x by linarith]
    calc |g (b (n + N)) - g B - ∫ x in Ioc B (b (n + N)), h x|
        ≤ |g (b (n + N))| + |g B| + |∫ x in Ioc B (b (n + N)), h x| := by
          linarith [abs_sub (g (b (n + N)) - g B) (∫ x in Ioc B (b (n + N)), h x),
            abs_sub (g (b (n + N))) (g B)]
      _ ≤ 1 + g B + ∫ x, ‖h x‖ := by
          rw [abs_of_nonneg (hg_nonneg _), abs_of_nonneg (hg_nonneg _)]; linarith

/-- If the `2 * k`-th score moment `∫ (univariateScore p x) ^ (2 * k) * p x` is finite for a
twice-differentiable positive unit-integral density `p` with `C`-Lipschitz score, then there exist
sequences `a n → -∞` and `b n → +∞` along which `(univariateScore p) ^ (2 * k + 1) * p` vanishes.
-/
theorem exists_tendsto_univariateScore_pow_odd_mul_nhds_zero {p : ℝ → ℝ} {C : ℝ}
    (hp : Differentiable ℝ p) (hp' : Differentiable ℝ (deriv p)) (hpos : ∀ x, 0 < p x)
    (hint : ∫ x, p x = 1) (hC : ∀ x, |deriv (univariateScore p) x| ≤ C) (k : ℕ)
    (hk_int : Integrable (fun x ↦ (univariateScore p x) ^ (2 * k) * p x) volume) :
    ∃ a b : ℕ → ℝ, Tendsto a atTop atBot ∧ Tendsto b atTop atTop ∧
      Tendsto (fun n ↦ (univariateScore p (a n)) ^ (2 * k + 1) * p (a n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (univariateScore p (b n)) ^ (2 * k + 1) * p (b n)) atTop (𝓝 0) := by
  obtain ⟨b, hb_top, hfb⟩ :=
    exists_tendsto_atTop_univariateScore_pow_odd_mul_nhds_zero hp hp' hpos hint hC k hk_int
  set q : ℝ → ℝ := fun x ↦ p (-x)
  have hq : Differentiable ℝ q := hp.comp differentiable_neg
  have hq' : Differentiable ℝ (deriv q) := by
    rw [show deriv q = fun x ↦ -deriv p (-x) from funext (deriv_comp_neg_eq hp)]
    exact (hp'.comp differentiable_neg).neg
  have hq_int : ∫ x, q x = 1 := by simpa only [q, integral_neg_eq_self] using hint
  have hq_C : ∀ x, |deriv (univariateScore q) x| ≤ C := fun x ↦ by
    rw [deriv_univariateScore_comp_neg hp hp' hpos x]; exact hC (-x)
  have hq_k : Integrable (fun x ↦ (univariateScore q x) ^ (2 * k) * q x) volume := by
    refine hk_int.comp_neg.congr (.of_forall fun x ↦ ?_)
    dsimp only [q]; rw [univariateScore_comp_neg hp x, (even_two_mul k).neg_pow]
  obtain ⟨a', ha'_top, hfa'⟩ := exists_tendsto_atTop_univariateScore_pow_odd_mul_nhds_zero
    hq hq' (fun x ↦ hpos (-x)) hq_int hq_C k hq_k
  refine ⟨fun n ↦ -a' n, b, tendsto_neg_atTop_atBot.comp ha'_top, hb_top, ?_, hfb⟩
  have hneg_eq : (fun n ↦ (univariateScore p (-a' n)) ^ (2 * k + 1) * p (-a' n)) =
      fun n ↦ -((univariateScore q (a' n)) ^ (2 * k + 1) * q (a' n)) := by
    ext n; dsimp only [q]
    rw [univariateScore_comp_neg hp (a' n), Odd.neg_pow ⟨k, rfl⟩, neg_mul, neg_neg]
  rw [hneg_eq]; simpa using hfa'.neg

/-- Gamma-function absolute `q`-th moment bound for a sub-Gaussian random variable with scale
parameter `σ > 0` (`HasSubgaussianMGF X ⟨σ ^ 2, sq_nonneg σ⟩ μ`) and any `q > 0`:
`∫ ω, |X ω| ^ q ∂μ ≤ q * 2 ^ (q / 2) * σ ^ q * Real.Gamma (q / 2)`. -/
theorem hasSubgaussianMGF_integral_abs_rpow_le_mul_Gamma {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {σ q : ℝ}
    (hX : HasSubgaussianMGF X ⟨σ ^ 2, sq_nonneg σ⟩ μ) (hσ : 0 < σ) (hq : 0 < q) :
    ∫ ω, |X ω| ^ q ∂μ ≤ q * 2 ^ (q / 2) * σ ^ q * Real.Gamma (q / 2) := by
  refine (hX.integral_abs_rpow_le_mul_gamma hq).trans_eq ?_
  change 2 * (2 * σ ^ 2) ^ (q / 2) * Real.Gamma (q / 2 + 1) = _
  rw [Real.mul_rpow zero_le_two (sq_nonneg σ), ← Real.rpow_two σ, ← Real.rpow_mul hσ.le,
    show (2 : ℝ) * (q / 2) = q by ring, Real.Gamma_add_one (half_pos hq).ne']
  ring

/-- Square-exponential moment integrability and MGF bound for a sub-Gaussian random variable with
scale parameter `σ > 0` on a probability space: for every `lam ∈ Set.Ico 0 1`,
`ω ↦ Real.exp (lam * (X ω) ^ 2 / (2 * σ ^ 2))` is `μ`-integrable and its integral is at most
`1 / Real.sqrt (1 - lam)`. -/
theorem hasSubgaussianMGF_integrable_and_integral_exp_sq_div_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {σ lam : ℝ}
    (hX : HasSubgaussianMGF X ⟨σ ^ 2, sq_nonneg σ⟩ μ) (hσ : 0 < σ) (hlam : lam ∈ Ico (0 : ℝ) 1) :
    Integrable (fun ω ↦ Real.exp (lam * (X ω) ^ 2 / (2 * σ ^ 2))) μ ∧
      ∫ ω, Real.exp (lam * (X ω) ^ 2 / (2 * σ ^ 2)) ∂μ ≤ 1 / Real.sqrt (1 - lam) := by
  rcases hlam with ⟨hlam0, hlam1⟩
  set γ : Measure ℝ := gaussianReal 0 1
  set α : ℝ := Real.sqrt lam / σ
  have hα_sq : α ^ 2 = lam / σ ^ 2 := by dsimp [α]; rw [div_pow, Real.sq_sqrt hlam0]
  have hlin (ω : Ω) : ENNReal.ofReal (Real.exp (lam * (X ω) ^ 2 / (2 * σ ^ 2))) =
      ∫⁻ z, ENNReal.ofReal (Real.exp ((α * z) * X ω)) ∂γ := by
    have hmgf := congr_fun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (α * X ω)
    simp only [zero_mul, zero_add, NNReal.coe_one, one_mul, mul_pow, hα_sq] at hmgf
    have hexp : lam / σ ^ 2 * (X ω) ^ 2 / 2 = lam * (X ω) ^ 2 / (2 * σ ^ 2) := by
      field_simp [hσ.ne']
    rw [← hexp, ← hmgf, mgf,
      ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal _)
        (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact lintegral_congr fun z ↦ by congr 2; ring
  have hswap : ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * (X ω) ^ 2 / (2 * σ ^ 2))) ∂μ =
      ∫⁻ z, ∫⁻ ω, ENNReal.ofReal (Real.exp ((α * z) * X ω)) ∂μ ∂γ :=
    (lintegral_congr hlin).trans <| lintegral_lintegral_swap
      ((((measurable_const.mul measurable_snd).aemeasurable.mul
        (hX.aemeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst)).exp).ennreal_ofReal)
  have hinner (z : ℝ) : ∫⁻ ω, ENNReal.ofReal (Real.exp ((α * z) * X ω)) ∂μ ≤
      ENNReal.ofReal (Real.exp ((lam / 2) * z ^ 2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hX.integrable_exp_mul (α * z))
      (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ((hX.mgf_le (α * z)).trans_eq ?_)
    congr 1; change σ ^ 2 * (α * z) ^ 2 / 2 = lam / 2 * z ^ 2
    rw [mul_pow, hα_sq]; field_simp [hσ.ne']
  have h_outer_int : Integrable (fun z : ℝ ↦ Real.exp (1 * (lam / 2 * z ^ 2))) γ :=
    (TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff (lam / 2) 1).mpr (by linarith)
  have h_outer_eq : ∫⁻ z, ENNReal.ofReal (Real.exp ((lam / 2) * z ^ 2)) ∂γ =
      ENNReal.ofReal (1 / Real.sqrt (1 - lam)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (by simpa only [one_mul] using h_outer_int)
      (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    congr 1
    have hval := TauCeti.Probability.mgf_mul_sq_gaussianReal (w := lam / 2) (t := 1) (by linarith)
    simp only [mgf, one_mul, mul_one] at hval
    have hrpow : (1 - 2 * (lam / 2)) ^ (-1 / 2 : ℝ) = 1 / Real.sqrt (1 - lam) := by
      rw [show 1 - 2 * (lam / 2) = 1 - lam by ring, show (-1 / 2 : ℝ) = -(1 / 2) by ring,
        Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow, one_div]
    exact hval.trans hrpow
  have hle : ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * (X ω) ^ 2 / (2 * σ ^ 2))) ∂μ ≤
      ENNReal.ofReal (1 / Real.sqrt (1 - lam)) :=
    hswap.trans_le ((lintegral_mono hinner).trans_eq h_outer_eq)
  have hint_sq : Integrable (fun ω ↦ Real.exp (lam * (X ω) ^ 2 / (2 * σ ^ 2))) μ := by
    refine ⟨(((hX.aemeasurable.pow_const 2).const_mul lam).div_const
      (2 * σ ^ 2)).exp.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact hle.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint_sq, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint_sq (.of_forall fun _ ↦ (Real.exp_pos _).le)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle

/-- Integrability projection of `hasSubgaussianMGF_integrable_and_integral_exp_sq_div_le`. -/
theorem hasSubgaussianMGF_integrable_exp_sq_div {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {σ lam : ℝ}
    (hX : HasSubgaussianMGF X ⟨σ ^ 2, sq_nonneg σ⟩ μ) (hσ : 0 < σ) (hlam : lam ∈ Ico (0 : ℝ) 1) :
    Integrable (fun ω ↦ Real.exp (lam * (X ω) ^ 2 / (2 * σ ^ 2))) μ :=
  (hasSubgaussianMGF_integrable_and_integral_exp_sq_div_le hX hσ hlam).1

/-- Expectation-bound projection of `hasSubgaussianMGF_integrable_and_integral_exp_sq_div_le`. -/
theorem hasSubgaussianMGF_integral_exp_sq_div_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {σ lam : ℝ}
    (hX : HasSubgaussianMGF X ⟨σ ^ 2, sq_nonneg σ⟩ μ) (hσ : 0 < σ) (hlam : lam ∈ Ico (0 : ℝ) 1) :
    ∫ ω, Real.exp (lam * (X ω) ^ 2 / (2 * σ ^ 2)) ∂μ ≤ 1 / Real.sqrt (1 - lam) :=
  (hasSubgaussianMGF_integrable_and_integral_exp_sq_div_le hX hσ hlam).2

/-- Quadratic lower bound for hyperbolic cosine: `1 + u ^ 2 / 2 ≤ Real.cosh u` for all `u : ℝ`. -/
theorem one_add_sq_div_two_le_cosh (u : ℝ) : 1 + u ^ 2 / 2 ≤ Real.cosh u := by
  have hcosh_ge : ∀ z : ℝ, 1 ≤ Real.cosh z := fun z ↦ by
    rw [Real.cosh_eq]
    have hsq : 0 ≤ (Real.exp (z / 2) - Real.exp (-(z / 2))) ^ 2 := sq_nonneg _
    have hexp1 : Real.exp (z / 2) ^ 2 = Real.exp z := by rw [← Real.exp_nat_mul]; ring_nf
    have hexp2 : Real.exp (-(z / 2)) ^ 2 = Real.exp (-z) := by rw [← Real.exp_nat_mul]; ring_nf
    have hexp3 : Real.exp (z / 2) * Real.exp (-(z / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith
  set g₁ : ℝ → ℝ := fun z ↦ Real.sinh z - z
  have hg₁_deriv : ∀ z, HasDerivAt g₁ (Real.cosh z - 1) z := fun z ↦
    (Real.hasDerivAt_sinh z).sub (hasDerivAt_id z)
  have hg₁_mono : Monotone g₁ := monotone_of_deriv_nonneg
    (fun z ↦ (hg₁_deriv z).differentiableAt)
    fun z ↦ by rw [(hg₁_deriv z).deriv]; linarith [hcosh_ge z]
  have hg₁0 : g₁ 0 = 0 := by simp [g₁]
  set g₂ : ℝ → ℝ := fun z ↦ Real.cosh z - (1 + z ^ 2 / 2)
  have hg₂_deriv : ∀ z, HasDerivAt g₂ (g₁ z) z := fun z ↦ by
    have hq : HasDerivAt (fun w : ℝ ↦ 1 + w ^ 2 / 2) z z := by
      have h1 : HasDerivAt (fun w : ℝ ↦ (w ^ 2) / 2) ((2 : ℕ) * z ^ (2 - 1) * 1 / 2) z := by
        simpa only [id_eq, Pi.pow_apply] using ((hasDerivAt_id z).pow 2).div_const 2
      have h2 := (hasDerivAt_const z (1 : ℝ)).add h1
      exact h2.congr_deriv (by ring)
    exact (Real.hasDerivAt_cosh z).sub hq
  have hg₂_diff : Differentiable ℝ g₂ := fun z ↦ (hg₂_deriv z).differentiableAt
  have hg₂0 : g₂ 0 = 0 := by simp [g₂]
  have hg₂_nonneg : 0 ≤ g₂ u := by
    rcases le_total 0 u with hu | hu
    · have hm : MonotoneOn g₂ (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
        hg₂_diff.continuous.continuousOn hg₂_diff.differentiableOn fun z hz ↦ by
          rw [interior_Ici] at hz; rw [(hg₂_deriv z).deriv]; exact hg₁0 ▸ hg₁_mono hz.le
      exact hg₂0 ▸ hm self_mem_Ici hu hu
    · have ha : AntitoneOn g₂ (Iic 0) := antitoneOn_of_deriv_nonpos (convex_Iic 0)
        hg₂_diff.continuous.continuousOn hg₂_diff.differentiableOn fun z hz ↦ by
          rw [interior_Iic] at hz; rw [(hg₂_deriv z).deriv]; exact hg₁0 ▸ hg₁_mono hz.le
      exact hg₂0 ▸ ha hu self_mem_Iic hu
  dsimp [g₂] at hg₂_nonneg; linarith

/-- Sharp second-moment bound for a sub-Gaussian random variable on a probability space: if
`HasSubgaussianMGF X c μ`, then `∫ ω, (X ω) ^ 2 ∂μ ≤ c`. -/
theorem hasSubgaussianMGF_integral_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (hX : HasSubgaussianMGF X c μ) : ∫ ω, (X ω) ^ 2 ∂μ ≤ (c : ℝ) := by
  have hsq_int : Integrable (fun ω ↦ (X ω) ^ 2) μ := (hX.memLp 2).integrable_sq
  have hbound : ∀ t : ℝ, 0 < t →
      ∫ ω, (X ω) ^ 2 ∂μ ≤ 2 * ((Real.exp ((c : ℝ) * t ^ 2 / 2) - 1) / t ^ 2) := fun t ht ↦ by
    have hcosh_int : Integrable (fun ω ↦ Real.cosh (t * X ω)) μ := by
      simp only [Real.cosh_eq]
      have hneg : Integrable (fun ω ↦ Real.exp (-(t * X ω))) μ := by
        simpa [neg_mul] using hX.integrable_exp_mul (-t)
      exact ((hX.integrable_exp_mul t).add hneg).div_const 2
    have hmono : ∫ ω, (1 + (t * X ω) ^ 2 / 2) ∂μ ≤ ∫ ω, Real.cosh (t * X ω) ∂μ :=
      integral_mono ((integrable_const (1 : ℝ)).add ((hsq_int.const_mul (t ^ 2)).div_const 2)
        |>.congr (.of_forall fun ω ↦ by dsimp; ring)) hcosh_int fun ω ↦ one_add_sq_div_two_le_cosh _
    have hlhs : ∫ ω, (1 + (t * X ω) ^ 2 / 2) ∂μ = 1 + t ^ 2 / 2 * ∫ ω, (X ω) ^ 2 ∂μ := by
      have heq : (fun ω ↦ 1 + (t * X ω) ^ 2 / 2) = fun ω ↦ 1 + t ^ 2 / 2 * (X ω) ^ 2 := by
        ext ω; ring
      rw [heq, integral_add (integrable_const _) (hsq_int.const_mul _), integral_const,
        probReal_univ, one_smul, integral_const_mul]
    have hrhs : ∫ ω, Real.cosh (t * X ω) ∂μ ≤ Real.exp ((c : ℝ) * t ^ 2 / 2) := by
      have heq : (fun ω ↦ Real.cosh (t * X ω)) =
          fun ω ↦ (Real.exp (t * X ω) + Real.exp ((-t) * X ω)) / 2 := by
        ext ω; simp [Real.cosh_eq, neg_mul]
      rw [heq, integral_div, integral_add (hX.integrable_exp_mul t) (hX.integrable_exp_mul (-t))]
      have h1 := hX.mgf_le t
      have h2 := hX.mgf_le (-t)
      simp only [mgf, neg_sq] at h1 h2
      linarith
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
    have hmul_le : (∫ ω, (X ω) ^ 2 ∂μ) * t ^ 2 ≤ 2 * (Real.exp ((c : ℝ) * t ^ 2 / 2) - 1) := by
      linarith
    calc ∫ ω, (X ω) ^ 2 ∂μ
        ≤ 2 * (Real.exp ((c : ℝ) * t ^ 2 / 2) - 1) / t ^ 2 := (le_div_iff₀ ht2).mpr hmul_le
      _ = 2 * ((Real.exp ((c : ℝ) * t ^ 2 / 2) - 1) / t ^ 2) := by ring
  set s : ℕ → ℝ := fun n ↦ (1 / ((n : ℝ) + 1)) ^ 2
  have hs_pos : ∀ n, 0 < s n := fun n ↦ sq_pos_of_pos (by positivity)
  have hs_tendsto : Tendsto s atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hs_pos⟩
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [s, zero_pow (by norm_num : 2 ≠ 0)] using h0.pow 2
  have hderiv : HasDerivAt (fun x : ℝ ↦ Real.exp ((c : ℝ) * x / 2)) ((c : ℝ) / 2) 0 := by
    have hlin : HasDerivAt (fun x : ℝ ↦ (c : ℝ) * x / 2) ((c : ℝ) / 2) 0 := by
      have h0 : HasDerivAt (fun x : ℝ ↦ (c : ℝ) * x) ((c : ℝ) * 1) 0 :=
        (hasDerivAt_id (0 : ℝ)).const_mul (c : ℝ)
      exact (h0.div_const 2).congr_deriv (by ring)
    exact (hlin.exp).congr_deriv (by simp)
  have hslope :=
    Tendsto.const_mul (2 : ℝ) (hderiv.tendsto_slope_zero_right.comp hs_tendsto)
  simp only [Function.comp_def, zero_add, mul_zero, zero_div, Real.exp_zero, smul_eq_mul]
    at hslope
  have hlim :
      Tendsto (fun n ↦ 2 * ((Real.exp ((c : ℝ) * s n / 2) - 1) / s n)) atTop (𝓝 (c : ℝ)) := by
    have hEq : (fun n ↦ 2 * ((Real.exp ((c : ℝ) * s n / 2) - 1) / s n)) =
        fun n ↦ 2 * ((s n)⁻¹ * (Real.exp ((c : ℝ) * s n / 2) - 1)) := funext fun n ↦ by
      rw [div_eq_inv_mul]
    rw [hEq]
    simpa only [show (2 : ℝ) * ((c : ℝ) / 2) = (c : ℝ) by ring] using hslope
  have hbound_n : ∀ n : ℕ,
      ∫ ω, (X ω) ^ 2 ∂μ ≤ 2 * ((Real.exp ((c : ℝ) * s n / 2) - 1) / s n) := fun n ↦ by
    have hpos_n : 0 < 1 / ((n : ℝ) + 1) := by positivity
    simpa only [s] using hbound (1 / ((n : ℝ) + 1)) hpos_n
  exact ge_of_tendsto hlim (Eventually.of_forall hbound_n)

end AppendixD

end Papers.arxiv_2308_09207
