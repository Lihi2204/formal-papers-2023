module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nomvelo Karabo Sibisi, "A Probabilistic Perspective on Feller, Pollard and the Complete
Monotonicity of the Mittag-Leffler Function", arXiv:2301.01466v2,
https://arxiv.org/abs/2301.01466. Original paper copyright (c) 2023 Nomvelo Karabo Sibisi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Stieltjes Spectral Kernels and Branch-Cut Estimates

This module formalizes the spectral densities and analytic branch-cut estimates for Section 6 of
Nomvelo Karabo Sibisi, *A Probabilistic Perspective on Feller, Pollard and the Complete
Monotonicity of the Mittag-Leffler Function* (`arXiv:2301.01466v2`).

It defines the Stieltjes inversion spectral densities $r_{\alpha, \beta}^\gamma(u \mid \lambda)$,
$r_\alpha(u \mid \lambda)$, and $s_{\alpha, \beta}^\gamma(u \mid t)$ along the lower lip
$s = u e^{-i\pi}$ ($u > 0$) of the negative real branch cut, proves measurability and the
one-parameter reduction $r_{\alpha, 1}^1(u \mid \lambda) = r_\alpha(u \mid \lambda)$, establishes
slit-plane membership and lower norm bounds for $\lambda + e^{\alpha w}$ on the strip
$|\mathrm{Im}\,w| \le \pi$, proves strict positivity of $r_{\alpha, \beta}^\gamma$ on
$(0, \infty)$ for $\alpha\gamma \le \beta \le 1$, and establishes pointwise upper bounds,
continuity on $(0, \infty)$, and Stieltjes/Laplace/$L^1$ integrability on $(0, \infty)$.

## Main declarations

All declarations below are in `Papers.arxiv_2301_01466`:

* `spectralDensityR`, `spectralDensityR_def`, `spectralDensityR_of_pos`,
  `spectralDensityR_of_nonpos`, `spectralDensityR_zero`, `measurable_spectralDensityR`:
  the three-parameter Stieltjes spectral density $r_{\alpha, \beta}^\gamma(u \mid \lambda)$ and
  its basic evaluation and measurability lemmas.
* `spectralDensityROne`, `spectralDensityROne_def`, `spectralDensityROne_of_pos`,
  `spectralDensityROne_of_nonpos`, `spectralDensityROne_zero`, `measurable_spectralDensityROne`,
  `spectralDensityR_one_one`: the one-parameter Stieltjes spectral density
  $r_\alpha(u \mid \lambda)$, its evaluation and measurability lemmas, and the specialization
  $r_{\alpha, 1}^1(u \mid \lambda) = r_\alpha(u \mid \lambda)$.
* `spectralDensityS`, `spectralDensityS_def`, `spectralDensityS_of_pos`,
  `spectralDensityS_of_nonpos`, `spectralDensityS_zero`, `measurable_uncurry_spectralDensityS`,
  `measurable_spectralDensityS`, `spectralDensityS_eq_real`: the hybrid spectral density
  $s_{\alpha, \beta}^\gamma(u \mid t)$, its evaluation and joint measurability lemmas, and its
  explicit real trigonometric formula on $(0, \infty)$.
* `one_add_cos_pi_mul_pos`, `lam_add_cexp_mem_slitPlane`, `lam_add_cexp_norm_ge`:
  branch-cut trigonometric positivity, slit-plane membership of $\lambda + e^{\alpha w}$, and the
  strip lower norm bound for $|\mathrm{Im}\,w| \le \pi$.
* `spectralDensityR_pos`, `spectralDensityR_nonneg`: strict positivity on $(0, \infty)$ and
  global nonnegativity of $r_{\alpha, \beta}^\gamma(\cdot \mid \lambda)$ for
  $0 < \alpha < 1$, $\gamma > 0$, $\alpha\gamma \le \beta \le 1$, and $\lambda > 0$.
* `abs_spectralDensityR_le`, `continuousOn_spectralDensityR`: pointwise upper bound and
  continuity of $r_{\alpha, \beta}^\gamma(\cdot \mid \lambda)$ on $(0, \infty)$.
* `integrableOn_inv_add_mul_spectralDensityR`, `integrableOn_exp_neg_mul_spectralDensityR`,
  `integrableOn_spectralDensityR_beta_one`: integrability on $(0, \infty)$ against the Stieltjes
  kernel $(s + u)^{-1}$, the Laplace kernel $e^{-x u}$, and in total mass at $\beta = 1$.

## Source correspondence

In `MittagLeffler.tex` (`arXiv:2301.01466v2`, Section 6):
* `\label{eq:Rabg}`: `spectralDensityR`, `spectralDensityR_def`, `spectralDensityR_of_pos`,
  `spectralDensityR_of_nonpos`, `spectralDensityR_zero`, `measurable_spectralDensityR`,
  `one_add_cos_pi_mul_pos`, `lam_add_cexp_mem_slitPlane`, `lam_add_cexp_norm_ge`,
  `spectralDensityR_pos`, `spectralDensityR_nonneg`, `abs_spectralDensityR_le`,
  `continuousOn_spectralDensityR`, `integrableOn_inv_add_mul_spectralDensityR`,
  `integrableOn_exp_neg_mul_spectralDensityR`, `integrableOn_spectralDensityR_beta_one`.
* `\label{eq:Ra}`: `spectralDensityROne`, `spectralDensityROne_def`, `spectralDensityROne_of_pos`,
  `spectralDensityROne_of_nonpos`, `spectralDensityROne_zero`, `measurable_spectralDensityROne`,
  `spectralDensityR_one_one`.
* Lines 1313–1318 (`dS_{\alpha,\beta}^\gamma`): `spectralDensityS`, `spectralDensityS_def`,
  `spectralDensityS_of_pos`, `spectralDensityS_of_nonpos`, `spectralDensityS_zero`,
  `measurable_uncurry_spectralDensityS`, `measurable_spectralDensityS`, `spectralDensityS_eq_real`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set

namespace Papers.arxiv_2301_01466

/-! ### Spectral Densities $R_{\alpha,\beta}^\gamma$, $R_\alpha$,
and $S_{\alpha,\beta}^\gamma$ -/

/-- Spectral density $r_{\alpha, \beta}^\gamma(u \mid \lambda)$ obtained by Stieltjes inversion
along the lower branch-cut lip $s = u e^{-i \pi}$ ($u > 0$), extended by $0$ for $u \le 0$. -/
noncomputable def spectralDensityR (α β γ lam u : ℝ) : ℝ :=
  if 0 < u then
    Real.pi⁻¹ *
      (((u ^ (α * γ - β) : ℝ) : ℂ) *
        Complex.exp (-((Real.pi * (α * γ - β) : ℝ) : ℂ) * Complex.I) /
        ((lam : ℂ) + ((u ^ α : ℝ) : ℂ) *
          Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I)) ^ (γ : ℂ)).im
  else 0

/-- Definitional unfolding of `spectralDensityR`. -/
lemma spectralDensityR_def (α β γ lam u : ℝ) :
    spectralDensityR α β γ lam u =
      if 0 < u then
        Real.pi⁻¹ *
          (((u ^ (α * γ - β) : ℝ) : ℂ) *
            Complex.exp (-((Real.pi * (α * γ - β) : ℝ) : ℂ) * Complex.I) /
            ((lam : ℂ) + ((u ^ α : ℝ) : ℂ) *
              Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I)) ^ (γ : ℂ)).im
      else 0 := rfl

/-- Evaluation of `spectralDensityR` at a positive point $u > 0$. -/
lemma spectralDensityR_of_pos (α β γ lam : ℝ) {u : ℝ} (hu : 0 < u) :
    spectralDensityR α β γ lam u =
      Real.pi⁻¹ *
        (((u ^ (α * γ - β) : ℝ) : ℂ) *
          Complex.exp (-((Real.pi * (α * γ - β) : ℝ) : ℂ) * Complex.I) /
          ((lam : ℂ) + ((u ^ α : ℝ) : ℂ) *
            Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I)) ^ (γ : ℂ)).im := by
  simp [spectralDensityR_def, hu]

/-- Vanishing of `spectralDensityR` for $u \le 0$. -/
lemma spectralDensityR_of_nonpos (α β γ lam : ℝ) {u : ℝ} (hu : u ≤ 0) :
    spectralDensityR α β γ lam u = 0 := by
  simp [spectralDensityR_def, not_lt.mpr hu]

/-- Vanishing of `spectralDensityR` at $0$. -/
@[simp]
lemma spectralDensityR_zero (α β γ lam : ℝ) :
    spectralDensityR α β γ lam 0 = 0 :=
  spectralDensityR_of_nonpos α β γ lam le_rfl

/-- Measurability of $u \mapsto r_{\alpha, \beta}^\gamma(u \mid \lambda)$. -/
theorem measurable_spectralDensityR (α β γ lam : ℝ) :
    Measurable (spectralDensityR α β γ lam) := by
  have h : spectralDensityR α β γ lam = fun u : ℝ ↦
      if 0 < u then
        Real.pi⁻¹ *
          (((u ^ (α * γ - β) : ℝ) : ℂ) *
            Complex.exp (-((Real.pi * (α * γ - β) : ℝ) : ℂ) * Complex.I) /
            ((lam : ℂ) + ((u ^ α : ℝ) : ℂ) *
              Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I)) ^ (γ : ℂ)).im
      else 0 := funext (spectralDensityR_def α β γ lam)
  rw [h]
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  have hm_num : Measurable fun u : ℝ ↦
      ((u ^ (α * γ - β) : ℝ) : ℂ) *
        Complex.exp (-((Real.pi * (α * γ - β) : ℝ) : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.measurable.comp (measurable_id.pow_const _)).mul_const _
  have hm_base : Measurable fun u : ℝ ↦
      (lam : ℂ) + ((u ^ α : ℝ) : ℂ) *
        Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I) :=
    measurable_const.add
      ((Complex.continuous_ofReal.measurable.comp (measurable_id.pow_const _)).mul_const _)
  have hm_den : Measurable fun u : ℝ ↦
      ((lam : ℂ) + ((u ^ α : ℝ) : ℂ) *
        Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I)) ^ (γ : ℂ) :=
    hm_base.pow_const (γ : ℂ)
  exact measurable_const.mul (Complex.continuous_im.measurable.comp (hm_num.div hm_den))

/-- One-parameter specialization $r_\alpha(u \mid \lambda) =
\frac{1}{\pi} \frac{\lambda u^{\alpha - 1} \sin(\pi \alpha)}
{\lambda^2 + 2\lambda u^\alpha \cos(\pi \alpha) + u^{2\alpha}}$ for $u > 0$, extended by $0$
for $u \le 0$. -/
noncomputable def spectralDensityROne (α lam u : ℝ) : ℝ :=
  if 0 < u then
    Real.pi⁻¹ *
      (lam * u ^ (α - 1) * Real.sin (Real.pi * α) /
        (lam ^ 2 + 2 * lam * u ^ α * Real.cos (Real.pi * α) + u ^ (2 * α)))
  else 0

/-- Definitional unfolding of `spectralDensityROne`. -/
lemma spectralDensityROne_def (α lam u : ℝ) :
    spectralDensityROne α lam u =
      if 0 < u then
        Real.pi⁻¹ *
          (lam * u ^ (α - 1) * Real.sin (Real.pi * α) /
            (lam ^ 2 + 2 * lam * u ^ α * Real.cos (Real.pi * α) + u ^ (2 * α)))
      else 0 := rfl

/-- Evaluation of `spectralDensityROne` at a positive point $u > 0$. -/
lemma spectralDensityROne_of_pos (α lam : ℝ) {u : ℝ} (hu : 0 < u) :
    spectralDensityROne α lam u =
      Real.pi⁻¹ *
        (lam * u ^ (α - 1) * Real.sin (Real.pi * α) /
          (lam ^ 2 + 2 * lam * u ^ α * Real.cos (Real.pi * α) + u ^ (2 * α))) := by
  simp [spectralDensityROne_def, hu]

/-- Vanishing of `spectralDensityROne` for $u \le 0$. -/
lemma spectralDensityROne_of_nonpos (α lam : ℝ) {u : ℝ} (hu : u ≤ 0) :
    spectralDensityROne α lam u = 0 := by
  simp [spectralDensityROne_def, not_lt.mpr hu]

/-- Vanishing of `spectralDensityROne` at $0$. -/
@[simp]
lemma spectralDensityROne_zero (α lam : ℝ) :
    spectralDensityROne α lam 0 = 0 :=
  spectralDensityROne_of_nonpos α lam le_rfl

/-- Measurability of $u \mapsto r_\alpha(u \mid \lambda)$. -/
theorem measurable_spectralDensityROne (α lam : ℝ) :
    Measurable (spectralDensityROne α lam) := by
  have h : spectralDensityROne α lam = fun u : ℝ ↦
      if 0 < u then
        Real.pi⁻¹ *
          (lam * u ^ (α - 1) * Real.sin (Real.pi * α) /
            (lam ^ 2 + 2 * lam * u ^ α * Real.cos (Real.pi * α) + u ^ (2 * α)))
      else 0 := funext (spectralDensityROne_def α lam)
  rw [h]
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact measurable_const.mul
    (((measurable_const.mul (measurable_id.pow_const _)).mul_const _).div
      ((measurable_const.add
        ((measurable_const.mul (measurable_id.pow_const _)).mul_const _)).add
        (measurable_id.pow_const _)))

private lemma branchCutDenom_lower (α a b : ℝ) :
    (1 + Real.cos (Real.pi * α)) / 2 * (a + b) ^ 2 ≤
      a ^ 2 + 2 * a * b * Real.cos (Real.pi * α) + b ^ 2 := by
  have hsq : 0 ≤ (1 - Real.cos (Real.pi * α)) / 2 * (a - b) ^ 2 :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) zero_le_two) (sq_nonneg _)
  have hid : a ^ 2 + 2 * a * b * Real.cos (Real.pi * α) + b ^ 2 =
      (1 + Real.cos (Real.pi * α)) / 2 * (a + b) ^ 2 +
        (1 - Real.cos (Real.pi * α)) / 2 * (a - b) ^ 2 := by ring
  linarith

/-- Strict positivity of $1 + \cos(\pi \alpha)$ for $0 < \alpha < 1$. -/
lemma one_add_cos_pi_mul_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < 1 + Real.cos (Real.pi * α) := by
  have hlt : Real.cos Real.pi < Real.cos (Real.pi * α) :=
    Real.strictAntiOn_cos ⟨by positivity, by nlinarith [Real.pi_pos]⟩
      ⟨Real.pi_pos.le, le_rfl⟩ (by nlinarith [Real.pi_pos])
  rw [Real.cos_pi] at hlt
  linarith

private lemma branchCutDenom_lam_pos {α u lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hu : 0 < u) (hlam : 0 < lam) :
    0 < lam ^ 2 + 2 * lam * u ^ α * Real.cos (Real.pi * α) + u ^ (2 * α) := by
  have hc := one_add_cos_pi_mul_pos hα0 hα1
  have h2 : u ^ (2 * α) = (u ^ α) ^ 2 := by
    rw [← Real.rpow_natCast (u ^ α), ← Real.rpow_mul hu.le]
    congr 1; ring
  have hlow := branchCutDenom_lower α lam (u ^ α)
  have hpos : 0 < (1 + Real.cos (Real.pi * α)) / 2 * (lam + u ^ α) ^ 2 := by
    have := Real.rpow_pos_of_pos hu α
    positivity
  rw [h2]
  linarith

/-- One-parameter specialization: for $0 < \alpha < 1$, $\lambda > 0$, and $u \in \mathbb{R}$,
$r_{\alpha, 1}^1(u \mid \lambda) = r_\alpha(u \mid \lambda)$. -/
theorem spectralDensityR_one_one {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam)
    (u : ℝ) :
    spectralDensityR α 1 1 lam u = spectralDensityROne α lam u := by
  by_cases hu : 0 < u
  · rw [spectralDensityR_of_pos α 1 1 lam hu, spectralDensityROne_of_pos α lam hu]
    congr 1
    simp only [mul_one, Complex.ofReal_one, Complex.cpow_one]
    have hexp_num :
        Complex.exp (-((Real.pi * (α - 1) : ℝ) : ℂ) * Complex.I) =
          -Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I) := by
      have harg : -((Real.pi * (α - 1) : ℝ) : ℂ) * Complex.I =
          (Real.pi : ℂ) * Complex.I + (-((Real.pi * α : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    rw [hexp_num]
    set a : ℂ := -(((u ^ (α - 1) : ℝ) : ℂ) * Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I))
    set b : ℂ := (lam : ℂ) + ((u ^ α : ℝ) : ℂ) * Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I)
    have ha_eq : ((u ^ (α - 1) : ℝ) : ℂ) *
        (-Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I)) = a := by
      dsimp [a]; ring
    rw [ha_eq, Complex.div_im]
    have ha_re : a.re = -(u ^ (α - 1) * Real.cos (Real.pi * α)) := by
      simp [a, Complex.exp_re]
    have ha_im : a.im = u ^ (α - 1) * Real.sin (Real.pi * α) := by
      simp [a, Complex.exp_im]
    have hb_re : b.re = lam + u ^ α * Real.cos (Real.pi * α) := by
      simp [b, Complex.exp_re]
    have hb_im : b.im = -(u ^ α * Real.sin (Real.pi * α)) := by
      simp [b, Complex.exp_im]
    have hnum : a.im * b.re - a.re * b.im =
        lam * u ^ (α - 1) * Real.sin (Real.pi * α) := by
      rw [ha_re, ha_im, hb_re, hb_im]
      ring
    have hden : Complex.normSq b =
        lam ^ 2 + 2 * lam * u ^ α * Real.cos (Real.pi * α) + u ^ (2 * α) := by
      rw [Complex.normSq_apply, hb_re, hb_im]
      have hsc := Real.sin_sq_add_cos_sq (Real.pi * α)
      have h2α : u ^ (2 * α) = (u ^ α) ^ 2 := by
        rw [← Real.rpow_natCast (u ^ α), ← Real.rpow_mul hu.le]; congr 1; ring
      rw [h2α]
      linear_combination (u ^ α) ^ 2 * hsc
    have hden_pos :
        0 < lam ^ 2 + 2 * lam * u ^ α * Real.cos (Real.pi * α) + u ^ (2 * α) :=
      branchCutDenom_lam_pos hα0 hα1 hu hlam
    rw [hden]
    field_simp [hden_pos.ne']
    rw [hnum]
  · have hu' : u ≤ 0 := not_lt.mp hu
    rw [spectralDensityR_of_nonpos α 1 1 lam hu', spectralDensityROne_of_nonpos α lam hu']

/-- Spectral density $s_{\alpha, \beta}^\gamma(u \mid t)$ obtained by Stieltjes inversion of
$s^{\alpha\gamma - \beta} e^{-t s^\alpha}$ along $s = u e^{-i\pi}$ ($u > 0$), extended by $0$
for $u \le 0$. -/
noncomputable def spectralDensityS (α β γ t u : ℝ) : ℝ :=
  if 0 < u then
    Real.pi⁻¹ *
      (((u ^ (α * γ - β) : ℝ) : ℂ) *
        Complex.exp (-((Real.pi * (α * γ - β) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(t : ℂ) * (((u ^ α : ℝ) : ℂ) *
          Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I)))).im
  else 0

/-- Definitional unfolding of `spectralDensityS`. -/
lemma spectralDensityS_def (α β γ t u : ℝ) :
    spectralDensityS α β γ t u =
      if 0 < u then
        Real.pi⁻¹ *
          (((u ^ (α * γ - β) : ℝ) : ℂ) *
            Complex.exp (-((Real.pi * (α * γ - β) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-(t : ℂ) * (((u ^ α : ℝ) : ℂ) *
              Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I)))).im
      else 0 := rfl

/-- Evaluation of `spectralDensityS` at a positive point $u > 0$. -/
lemma spectralDensityS_of_pos (α β γ t : ℝ) {u : ℝ} (hu : 0 < u) :
    spectralDensityS α β γ t u =
      Real.pi⁻¹ *
        (((u ^ (α * γ - β) : ℝ) : ℂ) *
          Complex.exp (-((Real.pi * (α * γ - β) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(t : ℂ) * (((u ^ α : ℝ) : ℂ) *
            Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I)))).im := by
  simp [spectralDensityS_def, hu]

/-- Vanishing of `spectralDensityS` for $u \le 0$. -/
lemma spectralDensityS_of_nonpos (α β γ t : ℝ) {u : ℝ} (hu : u ≤ 0) :
    spectralDensityS α β γ t u = 0 := by
  simp [spectralDensityS_def, not_lt.mpr hu]

/-- Vanishing of `spectralDensityS` at $0$. -/
@[simp]
lemma spectralDensityS_zero (α β γ t : ℝ) :
    spectralDensityS α β γ t 0 = 0 :=
  spectralDensityS_of_nonpos α β γ t le_rfl

/-- Joint measurability of $(t, u) \mapsto s_{\alpha, \beta}^\gamma(u \mid t)$. -/
theorem measurable_uncurry_spectralDensityS (α β γ : ℝ) :
    Measurable (Function.uncurry (spectralDensityS α β γ)) := by
  have h : Function.uncurry (spectralDensityS α β γ) = fun p : ℝ × ℝ ↦
      if 0 < p.2 then
        Real.pi⁻¹ *
          (((p.2 ^ (α * γ - β) : ℝ) : ℂ) *
            Complex.exp (-((Real.pi * (α * γ - β) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-(p.1 : ℂ) * (((p.2 ^ α : ℝ) : ℂ) *
              Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I)))).im
      else 0 := by
    ext ⟨t, u⟩; exact spectralDensityS_def α β γ t u
  rw [h]
  refine Measurable.ite (measurableSet_Ioi.preimage measurable_snd) ?_ measurable_const
  have hm1 : Measurable fun p : ℝ × ℝ ↦
      ((p.2 ^ (α * γ - β) : ℝ) : ℂ) *
        Complex.exp (-((Real.pi * (α * γ - β) : ℝ) : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.measurable.comp (measurable_snd.pow_const _)).mul_const _
  have hm2 : Measurable fun p : ℝ × ℝ ↦
      Complex.exp (-(p.1 : ℂ) * (((p.2 ^ α : ℝ) : ℂ) *
        Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I))) :=
    Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp measurable_fst).neg.mul
        ((Complex.continuous_ofReal.measurable.comp (measurable_snd.pow_const _)).mul_const _))
  exact measurable_const.mul (Complex.continuous_im.measurable.comp (hm1.mul hm2))

/-- Measurability of $u \mapsto s_{\alpha, \beta}^\gamma(u \mid t)$. -/
theorem measurable_spectralDensityS (α β γ t : ℝ) :
    Measurable (spectralDensityS α β γ t) :=
  (measurable_uncurry_spectralDensityS α β γ).comp (measurable_const.prodMk measurable_id)

/-- Explicit real trigonometric formula for $s_{\alpha, \beta}^\gamma(u \mid t)$ at $u > 0$:
$s_{\alpha, \beta}^\gamma(u \mid t) = \pi^{-1} u^{\alpha \gamma - \beta}
\exp(-t u^\alpha \cos(\pi \alpha)) \sin(t u^\alpha \sin(\pi \alpha) -
\pi (\alpha \gamma - \beta))$. -/
lemma spectralDensityS_eq_real (α β γ t : ℝ) {u : ℝ} (hu : 0 < u) :
    spectralDensityS α β γ t u =
      Real.pi⁻¹ * (u ^ (α * γ - β) *
        Real.exp (-(t * u ^ α * Real.cos (Real.pi * α))) *
        Real.sin (t * u ^ α * Real.sin (Real.pi * α) - Real.pi * (α * γ - β))) := by
  rw [spectralDensityS_of_pos α β γ t hu]
  congr 1
  have hcos_sin :
      Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I) =
        (Real.cos (Real.pi * α) : ℂ) - (Real.sin (Real.pi * α) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im,
      -Complex.ofReal_cos, -Complex.ofReal_sin]
  have hexp :
      Complex.exp (-((Real.pi * (α * γ - β) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(t : ℂ) * (((u ^ α : ℝ) : ℂ) *
          Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I))) =
        ((Real.exp (-(t * u ^ α * Real.cos (Real.pi * α))) : ℝ) : ℂ) *
          Complex.exp (((t * u ^ α * Real.sin (Real.pi * α) -
            Real.pi * (α * γ - β) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, hcos_sin]
    congr 1
    push_cast; ring
  rw [mul_assoc, hexp, ← mul_assoc, ← Complex.ofReal_mul, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im]

/-! ### Positivity, Bounds, Continuity, and Integrability of
$R_{\alpha,\beta}^\gamma$ -/

private lemma sin_pi_mul_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < Real.sin (Real.pi * α) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])

private lemma cexp_alpha_log_sub_pi_I {α u : ℝ} (hu : 0 < u) :
    Complex.exp ((α : ℂ) * ((Real.log u : ℂ) + (-Real.pi : ℝ) * Complex.I)) =
      ((u ^ α : ℝ) : ℂ) * Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I) := by
  rw [mul_add, Complex.exp_add, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    mul_comm α (Real.log u), ← Real.rpow_def_of_pos hu]
  congr 2; push_cast; ring

/-- Slit-plane membership of $\lambda + e^{\alpha w}$ on the strip $|\mathrm{Im}\,w| \le \pi$
for $0 < \alpha < 1$ and $\lambda > 0$. -/
lemma lam_add_cexp_mem_slitPlane {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) {w : ℂ} (hw : |w.im| ≤ Real.pi) :
    (lam : ℂ) + Complex.exp ((α : ℂ) * w) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  have hre : ((lam : ℂ) + Complex.exp ((α : ℂ) * w)).re =
      lam + Real.exp (α * w.re) * Real.cos (α * w.im) := by
    simp [Complex.exp_re]
  have him : ((lam : ℂ) + Complex.exp ((α : ℂ) * w)).im =
      Real.exp (α * w.re) * Real.sin (α * w.im) := by
    simp [Complex.exp_im]
  rcases lt_trichotomy w.im 0 with hneg | hzero | hpos
  · right
    rw [him]
    have hsin : Real.sin (α * w.im) < 0 := by
      have hpos' : 0 < -(α * w.im) := by nlinarith
      have hlt' : -(α * w.im) < Real.pi := by
        have hle := (abs_le.mp hw).1
        nlinarith [Real.pi_pos]
      simpa [Real.sin_neg] using Real.sin_pos_of_pos_of_lt_pi hpos' hlt'
    exact (mul_neg_of_pos_of_neg (Real.exp_pos _) hsin).ne
  · left
    rw [hre, hzero, mul_zero, Real.cos_zero, mul_one]
    positivity
  · right
    rw [him]
    have hsin : 0 < Real.sin (α * w.im) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [(abs_le.mp hw).2, Real.pi_pos])
    exact (mul_pos (Real.exp_pos _) hsin).ne'

/-- Lower norm bound on $\lambda + e^{\alpha w}$ along the strip $|\mathrm{Im}\,w| \le \pi$ for
$0 < \alpha < 1$ and $\lambda > 0$:
$\sqrt{(1 + \cos(\pi \alpha)) / 2}\,(\lambda + e^{\alpha\,\mathrm{Re}\,w}) \le
\|\lambda + e^{\alpha w}\|$. -/
lemma lam_add_cexp_norm_ge {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) {w : ℂ} (hw : |w.im| ≤ Real.pi) :
    Real.sqrt ((1 + Real.cos (Real.pi * α)) / 2) * (lam + Real.exp (α * w.re)) ≤
      ‖(lam : ℂ) + Complex.exp ((α : ℂ) * w)‖ := by
  set z : ℂ := (lam : ℂ) + Complex.exp ((α : ℂ) * w)
  have hc : 0 < (1 + Real.cos (Real.pi * α)) / 2 :=
    half_pos (one_add_cos_pi_mul_pos hα0 hα1)
  have hcos : Real.cos (Real.pi * α) ≤ Real.cos (α * w.im) := by
    rw [← Real.cos_abs (α * w.im)]
    refine Real.antitoneOn_cos ⟨abs_nonneg _, ?_⟩
      ⟨by positivity, by nlinarith [Real.pi_pos]⟩ ?_
    · rw [abs_mul, abs_of_pos hα0]; nlinarith [Real.pi_pos]
    · rw [abs_mul, abs_of_pos hα0]; nlinarith [Real.pi_pos]
  have hre : z.re = lam + Real.exp (α * w.re) * Real.cos (α * w.im) := by
    simp [z, Complex.exp_re]
  have him : z.im = Real.exp (α * w.re) * Real.sin (α * w.im) := by
    simp [z, Complex.exp_im]
  have hsq : ‖z‖ ^ 2 =
      lam ^ 2 + 2 * lam * Real.exp (α * w.re) * Real.cos (α * w.im) +
        (Real.exp (α * w.re)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    have hsc := Real.sin_sq_add_cos_sq (α * w.im)
    linear_combination (Real.exp (α * w.re)) ^ 2 * hsc
  have hlow := branchCutDenom_lower α lam (Real.exp (α * w.re))
  have hle_sq :
      (Real.sqrt ((1 + Real.cos (Real.pi * α)) / 2) * (lam + Real.exp (α * w.re))) ^ 2 ≤
        ‖z‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hc.le, hsq]
    have hmul : 2 * lam * Real.exp (α * w.re) * Real.cos (Real.pi * α) ≤
        2 * lam * Real.exp (α * w.re) * Real.cos (α * w.im) :=
      mul_le_mul_of_nonneg_left hcos (by positivity)
    linarith
  exact le_of_sq_le_sq hle_sq (norm_nonneg z)

private lemma neg_arg_lam_add_cexp_mem_Ioo {α lam u : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) (hu : 0 < u) :
    -(((lam : ℂ) + ((u ^ α : ℝ) : ℂ) *
      Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I)).arg) ∈ Ioo 0 (Real.pi * α) := by
  set z : ℂ := (lam : ℂ) + ((u ^ α : ℝ) : ℂ) *
    Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I)
  have him_z : z.im = -(u ^ α * Real.sin (Real.pi * α)) := by
    dsimp [z]
    simp [Complex.exp_im]
  have hz_im_neg : z.im < 0 := by
    rw [him_z]
    exact neg_neg_of_pos (mul_pos (Real.rpow_pos_of_pos hu α) (sin_pi_mul_pos hα0 hα1))
  have hz_neg_arg : z.arg < 0 := Complex.arg_neg_iff.mpr hz_im_neg
  let e : ℂ := Complex.exp (((Real.pi * α : ℝ) : ℂ) * Complex.I)
  let e' : ℂ := Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I)
  have he_inv : e' * e = 1 := by
    dsimp [e, e']; rw [← Complex.exp_add]; simp
  let z₁ : ℂ := z * e
  have hz₁_eq : z₁ = (lam : ℂ) * e + ((u ^ α : ℝ) : ℂ) := by
    dsimp [z₁, z]
    calc ((lam : ℂ) + ((u ^ α : ℝ) : ℂ) * e') * e
        = (lam : ℂ) * e + ((u ^ α : ℝ) : ℂ) * (e' * e) := by ring
      _ = (lam : ℂ) * e + ((u ^ α : ℝ) : ℂ) := by rw [he_inv, mul_one]
  have him_z₁ : z₁.im = lam * Real.sin (Real.pi * α) := by
    rw [hz₁_eq]; dsimp [e]; simp [Complex.exp_im]
  have hz₁_im_pos : 0 < z₁.im := by
    rw [him_z₁]
    exact mul_pos hlam (sin_pi_mul_pos hα0 hα1)
  have hz₁_arg_pos : 0 < z₁.arg :=
    lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hz₁_im_pos.le)
      (fun h ↦ hz₁_im_pos.ne' (Complex.arg_eq_zero_iff.mp h.symm).2)
  have hz₁_arg_lt : z₁.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hz₁_im_pos.ne')
  have hz₁_ne : z₁ ≠ 0 := fun h ↦ by simp [h] at hz₁_im_pos
  have he'_ne : e' ≠ 0 := Complex.exp_ne_zero _
  have he'_arg : e'.arg = -(Real.pi * α) := by
    dsimp [e']
    rw [show -((Real.pi * α : ℝ) : ℂ) * Complex.I =
        ((-(Real.pi * α) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
    exact Complex.arg_cos_add_sin_mul_I
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hsum_mem : z₁.arg + e'.arg ∈ Ioc (-Real.pi) Real.pi := by
    rw [he'_arg]
    refine ⟨?_, ?_⟩ <;> nlinarith [Real.pi_pos]
  have hz_eq : z = z₁ * e' := by
    dsimp [z₁]
    rw [mul_assoc, mul_comm e e', he_inv, mul_one]
  have harg_mul : z.arg = z₁.arg + e'.arg := by
    rw [hz_eq]
    exact Complex.arg_mul hz₁_ne he'_ne hsum_mem
  rw [he'_arg] at harg_mul
  refine ⟨neg_pos.mpr hz_neg_arg, ?_⟩
  linarith

/-- Strict positivity of $r_{\alpha, \beta}^\gamma(u \mid \lambda)$ on $(0, \infty)$ for
$0 < \alpha < 1$, $\gamma > 0$, $\alpha \gamma \le \beta \le 1$, and $\lambda > 0$. -/
theorem spectralDensityR_pos {α β γ lam u : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ)
    (hβ_low : α * γ ≤ β) (hβ_high : β ≤ 1) (hlam : 0 < lam) (hu : 0 < u) :
    0 < spectralDensityR α β γ lam u := by
  rw [spectralDensityR_of_pos α β γ lam hu]
  set z : ℂ := (lam : ℂ) + ((u ^ α : ℝ) : ℂ) *
    Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I)
  have hφ := neg_arg_lam_add_cexp_mem_Ioo hα0 hα1 hlam hu
  have hz_im : z.im = -(u ^ α * Real.sin (Real.pi * α)) := by
    dsimp [z]
    simp [Complex.exp_im]
  have hz_ne : z ≠ 0 := fun h ↦ by
    have := mul_pos (Real.rpow_pos_of_pos hu α) (sin_pi_mul_pos hα0 hα1)
    rw [h, Complex.zero_im] at hz_im
    linarith
  have hznorm : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  have hcpow : (z ^ (γ : ℂ))⁻¹ =
      ((‖z‖ ^ (-γ) : ℝ) : ℂ) * Complex.exp (((γ * (-z.arg) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero hz_ne, ← Complex.exp_neg, Complex.log,
      Real.rpow_def_of_pos hznorm, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast; ring
  have hquot :
      ((u ^ (α * γ - β) : ℝ) : ℂ) *
          Complex.exp (-((Real.pi * (α * γ - β) : ℝ) : ℂ) * Complex.I) /
          z ^ (γ : ℂ) =
        ((u ^ (α * γ - β) * ‖z‖ ^ (-γ) : ℝ) : ℂ) *
          Complex.exp (((Real.pi * (β - α * γ) + γ * (-z.arg) : ℝ) : ℂ) * Complex.I) := by
    rw [div_eq_mul_inv, hcpow]
    calc ((u ^ (α * γ - β) : ℝ) : ℂ) *
          Complex.exp (-((Real.pi * (α * γ - β) : ℝ) : ℂ) * Complex.I) *
          (((‖z‖ ^ (-γ) : ℝ) : ℂ) * Complex.exp (((γ * (-z.arg) : ℝ) : ℂ) * Complex.I))
        = (((u ^ (α * γ - β) : ℝ) : ℂ) * ((‖z‖ ^ (-γ) : ℝ) : ℂ)) *
            (Complex.exp (-((Real.pi * (α * γ - β) : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((γ * (-z.arg) : ℝ) : ℂ) * Complex.I)) := by ring
      _ = ((u ^ (α * γ - β) * ‖z‖ ^ (-γ) : ℝ) : ℂ) *
            Complex.exp (((Real.pi * (β - α * γ) + γ * (-z.arg) : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.ofReal_mul, ← Complex.exp_add]
          congr 2; push_cast; ring
  rw [hquot, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hΘ_pos : 0 < Real.pi * (β - α * γ) + γ * (-z.arg) := by
    have h1 : 0 ≤ Real.pi * (β - α * γ) := mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hβ_low)
    have h2 : 0 < γ * (-z.arg) := mul_pos hγ hφ.1
    linarith
  have hΘ_lt : Real.pi * (β - α * γ) + γ * (-z.arg) < Real.pi := by
    have h1 : γ * (-z.arg) < γ * (Real.pi * α) := mul_lt_mul_of_pos_left hφ.2 hγ
    have h2 : Real.pi * (β - α * γ) + γ * (Real.pi * α) = Real.pi * β := by ring
    have h3 : Real.pi * β ≤ Real.pi := by nlinarith [Real.pi_pos]
    linarith
  have hsin : 0 < Real.sin (Real.pi * (β - α * γ) + γ * (-z.arg)) :=
    Real.sin_pos_of_pos_of_lt_pi hΘ_pos hΘ_lt
  have hpow1 : 0 < u ^ (α * γ - β) := Real.rpow_pos_of_pos hu _
  have hpow2 : 0 < ‖z‖ ^ (-γ) := Real.rpow_pos_of_pos hznorm _
  exact mul_pos (inv_pos.mpr Real.pi_pos) (mul_pos (mul_pos hpow1 hpow2) hsin)

/-- Global nonnegativity of $r_{\alpha, \beta}^\gamma(u \mid \lambda)$ for $0 < \alpha < 1$,
$\gamma > 0$, $\alpha \gamma \le \beta \le 1$, and $\lambda > 0$. -/
lemma spectralDensityR_nonneg {α β γ lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ)
    (hβ_low : α * γ ≤ β) (hβ_high : β ≤ 1) (hlam : 0 < lam) (u : ℝ) :
    0 ≤ spectralDensityR α β γ lam u := by
  by_cases hu : 0 < u
  · exact (spectralDensityR_pos hα0 hα1 hγ hβ_low hβ_high hlam hu).le
  · rw [spectralDensityR_of_nonpos α β γ lam (not_lt.mp hu)]

/-- Pointwise upper bound on $|r_{\alpha, \beta}^\gamma(u \mid \lambda)|$ for $u > 0$,
$0 < \alpha < 1$, $\gamma > 0$, and $\lambda > 0$:
$|r_{\alpha, \beta}^\gamma(u \mid \lambda)| \le
\pi^{-1} ((1 + \cos(\pi \alpha)) / 2)^{-\gamma / 2} u^{\alpha \gamma - \beta} /
(\lambda + u^\alpha)^\gamma$. -/
lemma abs_spectralDensityR_le {α β γ lam u : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hlam : 0 < lam) (hu : 0 < u) :
    |spectralDensityR α β γ lam u| ≤
      Real.pi⁻¹ * (Real.sqrt ((1 + Real.cos (Real.pi * α)) / 2)) ^ (-γ) *
        u ^ (α * γ - β) / (lam + u ^ α) ^ γ := by
  rw [spectralDensityR_of_pos α β γ lam hu, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
  set q : ℂ := ((u ^ (α * γ - β) : ℝ) : ℂ) *
      Complex.exp (-((Real.pi * (α * γ - β) : ℝ) : ℂ) * Complex.I) /
      ((lam : ℂ) + ((u ^ α : ℝ) : ℂ) *
        Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I)) ^ (γ : ℂ)
  have hle_norm : |q.im| ≤ ‖q‖ := Complex.abs_im_le_norm q
  have hnorm_num :
      ‖((u ^ (α * γ - β) : ℝ) : ℂ) *
          Complex.exp (-((Real.pi * (α * γ - β) : ℝ) : ℂ) * Complex.I)‖ =
        u ^ (α * γ - β) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hu.le _),
      show -((Real.pi * (α * γ - β) : ℝ) : ℂ) * Complex.I =
        ((-(Real.pi * (α * γ - β)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hden_ge := lam_add_cexp_norm_ge (w := (Real.log u : ℂ) + (-Real.pi : ℝ) * Complex.I)
    hα0 hα1 hlam (by simp [abs_of_pos Real.pi_pos])
  have hre_log : ((Real.log u : ℂ) + (-Real.pi : ℝ) * Complex.I).re = Real.log u := by simp
  rw [cexp_alpha_log_sub_pi_I hu, hre_log, mul_comm α (Real.log u),
    ← Real.rpow_def_of_pos hu] at hden_ge
  set cα : ℝ := Real.sqrt ((1 + Real.cos (Real.pi * α)) / 2)
  have hcα : 0 < cα := Real.sqrt_pos.mpr (half_pos (one_add_cos_pi_mul_pos hα0 hα1))
  have hden_rpow :
      (cα * (lam + u ^ α)) ^ γ ≤
        ‖((lam : ℂ) + ((u ^ α : ℝ) : ℂ) *
          Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I)) ^ (γ : ℂ)‖ := by
    rw [Complex.norm_cpow_real]
    exact Real.rpow_le_rpow (by positivity) hden_ge hγ.le
  have hpow_pos : 0 < (cα * (lam + u ^ α)) ^ γ :=
    Real.rpow_pos_of_pos (by have := Real.rpow_pos_of_pos hu α; positivity) γ
  calc Real.pi⁻¹ * |q.im|
      ≤ Real.pi⁻¹ * ‖q‖ := mul_le_mul_of_nonneg_left hle_norm (by positivity)
    _ = Real.pi⁻¹ * (u ^ (α * γ - β) /
          ‖((lam : ℂ) + ((u ^ α : ℝ) : ℂ) *
            Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I)) ^ (γ : ℂ)‖) := by
        dsimp [q]; rw [norm_div, hnorm_num]
    _ ≤ Real.pi⁻¹ * (u ^ (α * γ - β) / (cα * (lam + u ^ α)) ^ γ) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (Real.rpow_nonneg hu.le _) hpow_pos hden_rpow)
          (by positivity)
    _ = Real.pi⁻¹ * cα ^ (-γ) * u ^ (α * γ - β) / (lam + u ^ α) ^ γ := by
        rw [Real.mul_rpow hcα.le (by have := Real.rpow_pos_of_pos hu α; positivity),
          div_eq_mul_inv, mul_inv, ← Real.rpow_neg hcα.le]
        ring

private lemma lam_add_u_rpow_cexp_mem_slitPlane {α lam u : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) (hu : 0 < u) :
    (lam : ℂ) + ((u ^ α : ℝ) : ℂ) *
      Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I) ∈ Complex.slitPlane := by
  rw [← cexp_alpha_log_sub_pi_I hu]
  exact lam_add_cexp_mem_slitPlane hα0 hα1 hlam (by simp [abs_of_pos Real.pi_pos])

/-- Continuity of $u \mapsto r_{\alpha, \beta}^\gamma(u \mid \lambda)$ on $(0, \infty)$ for
$0 < \alpha < 1$, $\lambda > 0$, and $\beta, \gamma \in \mathbb{R}$. -/
lemma continuousOn_spectralDensityR {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) (β γ : ℝ) :
    ContinuousOn (spectralDensityR α β γ lam) (Ioi 0) := by
  refine ContinuousOn.congr ?_ (fun u hu ↦ spectralDensityR_of_pos α β γ lam (mem_Ioi.mp hu))
  refine continuousOn_const.mul
    (Complex.continuous_im.comp_continuousOn ?_)
  refine ContinuousOn.div ?_ ?_ ?_
  · exact (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_id.rpow_const fun u hu ↦ Or.inl (mem_Ioi.mp hu).ne')).mul continuousOn_const
  · refine ContinuousOn.cpow_const ?_ fun u hu ↦
      lam_add_u_rpow_cexp_mem_slitPlane hα0 hα1 hlam (mem_Ioi.mp hu)
    exact continuousOn_const.add
      ((Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_id.rpow_const fun u hu ↦ Or.inl (mem_Ioi.mp hu).ne')).mul continuousOn_const)
  · intro u hu
    exact Complex.cpow_ne_zero_iff.mpr
      (Or.inl (Complex.slitPlane_ne_zero
        (lam_add_u_rpow_cexp_mem_slitPlane hα0 hα1 hlam (mem_Ioi.mp hu))))

private lemma abs_spectralDensityR_le_Ioc {α β γ lam u : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hlam : 0 < lam) (hu : 0 < u) :
    |spectralDensityR α β γ lam u| ≤
      Real.pi⁻¹ * (Real.sqrt ((1 + Real.cos (Real.pi * α)) / 2)) ^ (-γ) *
        lam ^ (-γ) * u ^ (α * γ - β) := by
  set cα : ℝ := Real.sqrt ((1 + Real.cos (Real.pi * α)) / 2)
  set C : ℝ := Real.pi⁻¹ * cα ^ (-γ)
  have hcα : 0 < cα := Real.sqrt_pos.mpr (half_pos (one_add_cos_pi_mul_pos hα0 hα1))
  have hr := abs_spectralDensityR_le (β := β) (γ := γ) hα0 hα1 hγ hlam hu
  have hden : lam ^ γ ≤ (lam + u ^ α) ^ γ :=
    Real.rpow_le_rpow hlam.le (by linarith [Real.rpow_pos_of_pos hu α]) hγ.le
  have hdiv : u ^ (α * γ - β) / (lam + u ^ α) ^ γ ≤ lam ^ (-γ) * u ^ (α * γ - β) := by
    rw [Real.rpow_neg hlam.le, div_eq_mul_inv, mul_comm (lam ^ γ)⁻¹]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (Real.rpow_pos_of_pos hlam γ) hden)
      (Real.rpow_nonneg hu.le _)
  calc |spectralDensityR α β γ lam u|
      ≤ C * u ^ (α * γ - β) / (lam + u ^ α) ^ γ := hr
    _ = C * (u ^ (α * γ - β) / (lam + u ^ α) ^ γ) := by ring
    _ ≤ C * (lam ^ (-γ) * u ^ (α * γ - β)) :=
        mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ = C * lam ^ (-γ) * u ^ (α * γ - β) := by ring

private lemma abs_spectralDensityR_le_Ioi {α β γ lam u : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hlam : 0 < lam) (hu : 0 < u) :
    |spectralDensityR α β γ lam u| ≤
      Real.pi⁻¹ * (Real.sqrt ((1 + Real.cos (Real.pi * α)) / 2)) ^ (-γ) * u ^ (-β) := by
  set cα : ℝ := Real.sqrt ((1 + Real.cos (Real.pi * α)) / 2)
  set C : ℝ := Real.pi⁻¹ * cα ^ (-γ)
  have hcα : 0 < cα := Real.sqrt_pos.mpr (half_pos (one_add_cos_pi_mul_pos hα0 hα1))
  have hr := abs_spectralDensityR_le (β := β) (γ := γ) hα0 hα1 hγ hlam hu
  have hden : (u ^ α) ^ γ ≤ (lam + u ^ α) ^ γ :=
    Real.rpow_le_rpow (Real.rpow_nonneg hu.le α) (by linarith) hγ.le
  have hpow_den : (u ^ α) ^ γ = u ^ (α * γ) := by rw [← Real.rpow_mul hu.le]
  calc |spectralDensityR α β γ lam u|
      ≤ C * u ^ (α * γ - β) / (lam + u ^ α) ^ γ := hr
    _ ≤ C * u ^ (α * γ - β) / u ^ (α * γ) :=
        div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hu _)
          (hpow_den ▸ hden)
    _ = C * u ^ (-β) := by
        rw [mul_div_assoc, ← Real.rpow_sub hu]; congr 2; ring

/-- Stieltjes-kernel integrability of $u \mapsto (s + u)^{-1} r_{\alpha, \beta}^\gamma(u \mid
\lambda)$ on $(0, \infty)$ for $0 < \alpha < 1$, $\gamma > 0$, $0 < \beta < \alpha \gamma + 1$,
$\lambda > 0$, and $s > 0$. -/
lemma integrableOn_inv_add_mul_spectralDensityR {α β γ lam s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hβ0 : 0 < β) (hβ1 : β < α * γ + 1)
    (hlam : 0 < lam) (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦ (s + u)⁻¹ * spectralDensityR α β γ lam u) (Ioi 0) := by
  set cα : ℝ := Real.sqrt ((1 + Real.cos (Real.pi * α)) / 2)
  set C : ℝ := Real.pi⁻¹ * cα ^ (-γ)
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ (s + u)⁻¹ * spectralDensityR α β γ lam u)
      (volume.restrict (Ioi 0)) :=
    ((measurable_const.add measurable_id).inv.mul
      (measurable_spectralDensityR α β γ lam)).aestronglyMeasurable
  have h1 : IntegrableOn (fun u : ℝ ↦ (s + u)⁻¹ * spectralDensityR α β γ lam u) (Ioc 0 1) := by
    have hpow : IntegrableOn (fun u : ℝ ↦ (s⁻¹ * (C * lam ^ (-γ))) * u ^ (α * γ - β))
        (Ioc 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α * γ - β))).const_mul _
    refine hpow.mono' (hmeas.mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (by linarith [hu.1]))]
    have hinv : (s + u)⁻¹ ≤ s⁻¹ := inv_anti₀ hs (by linarith [hu.1])
    have hr' := abs_spectralDensityR_le_Ioc (β := β) hα0 hα1 hγ hlam hu.1
    exact (mul_le_mul hinv hr' (abs_nonneg _) (inv_nonneg.mpr hs.le)).trans_eq (by ring)
  have h2 : IntegrableOn (fun u : ℝ ↦ (s + u)⁻¹ * spectralDensityR α β γ lam u) (Ioi 1) := by
    have hpow : IntegrableOn (fun u : ℝ ↦ C * u ^ (-β - 1)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -β - 1 < -1) zero_lt_one).const_mul C
    refine hpow.mono' (hmeas.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := zero_lt_one.trans hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (by linarith))]
    have hinv : (s + u)⁻¹ ≤ u⁻¹ := inv_anti₀ hu0 (by linarith)
    have hr' := abs_spectralDensityR_le_Ioi (β := β) hα0 hα1 hγ hlam hu0
    calc (s + u)⁻¹ * |spectralDensityR α β γ lam u|
        ≤ u⁻¹ * (C * u ^ (-β)) :=
          mul_le_mul hinv hr' (abs_nonneg _) (inv_nonneg.mpr hu0.le)
      _ = C * u ^ (-β - 1) := by
          rw [← Real.rpow_neg_one, mul_left_comm, ← Real.rpow_add hu0]; congr 2; ring
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact h1.union h2

/-- Laplace-kernel integrability of $u \mapsto e^{-x u} r_{\alpha, \beta}^\gamma(u \mid \lambda)$
on $(0, \infty)$ for $0 < \alpha < 1$, $\gamma > 0$, $0 < \beta < \alpha \gamma + 1$,
$\lambda > 0$, and $x > 0$. -/
lemma integrableOn_exp_neg_mul_spectralDensityR {α β γ lam x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hβ0 : 0 < β) (hβ1 : β < α * γ + 1)
    (hlam : 0 < lam) (hx : 0 < x) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-(x * u)) * spectralDensityR α β γ lam u) (Ioi 0) := by
  set cα : ℝ := Real.sqrt ((1 + Real.cos (Real.pi * α)) / 2)
  set C : ℝ := Real.pi⁻¹ * cα ^ (-γ)
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ Real.exp (-(x * u)) * spectralDensityR α β γ lam u)
      (volume.restrict (Ioi 0)) :=
    ((Real.measurable_exp.comp (measurable_const.mul measurable_id).neg).mul
      (measurable_spectralDensityR α β γ lam)).aestronglyMeasurable
  have h1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-(x * u)) * spectralDensityR α β γ lam u)
      (Ioc 0 1) := by
    have hpow : IntegrableOn (fun u : ℝ ↦ (C * lam ^ (-γ)) * u ^ (α * γ - β)) (Ioc 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α * γ - β))).const_mul _
    refine hpow.mono' (hmeas.mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-(x * u)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hx.le, hu.1.le])
    have hr' := abs_spectralDensityR_le_Ioc (β := β) hα0 hα1 hγ hlam hu.1
    exact (mul_le_mul hexp hr' (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h2 : IntegrableOn (fun u : ℝ ↦ Real.exp (-(x * u)) * spectralDensityR α β γ lam u)
      (Ioi 1) := by
    have hexp_int : IntegrableOn (fun u : ℝ ↦ C * Real.exp (-(x * u))) (Ioi 1) := by
      have h0 : IntegrableOn (fun u : ℝ ↦ Real.exp (-(x * u))) (Ioi 0) := by
        simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hx) 0
      exact (h0.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul C
    refine hexp_int.mono' (hmeas.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := zero_lt_one.trans hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hcα : 0 < cα := Real.sqrt_pos.mpr (half_pos (one_add_cos_pi_mul_pos hα0 hα1))
    have hubeta : u ^ (-β) ≤ 1 := by
      rw [Real.rpow_neg hu0.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hu.le hβ0.le)
    have hr_ioi := abs_spectralDensityR_le_Ioi (β := β) hα0 hα1 hγ hlam hu0
    have hr' : |spectralDensityR α β γ lam u| ≤ C := by
      calc |spectralDensityR α β γ lam u|
          ≤ C * u ^ (-β) := hr_ioi
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left hubeta (by positivity)
        _ = C := mul_one C
    exact (mul_le_mul_of_nonneg_left hr' (Real.exp_pos _).le).trans_eq (mul_comm _ C)
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact h1.union h2

/-- Global $L^1$ integrability on $(0, \infty)$ of $r_{\alpha, 1}^\gamma(\cdot \mid \lambda)$ for
$0 < \alpha < 1$, $\gamma > 0$, and $\lambda > 0$. -/
lemma integrableOn_spectralDensityR_beta_one {α γ lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hlam : 0 < lam) :
    IntegrableOn (spectralDensityR α 1 γ lam) (Ioi 0) := by
  set cα : ℝ := Real.sqrt ((1 + Real.cos (Real.pi * α)) / 2)
  have hcα : 0 < cα := Real.sqrt_pos.mpr (half_pos (one_add_cos_pi_mul_pos hα0 hα1))
  have hmeas : AEStronglyMeasurable (spectralDensityR α 1 γ lam) (volume.restrict (Ioi 0)) :=
    (measurable_spectralDensityR α 1 γ lam).aestronglyMeasurable
  have h1 : IntegrableOn (spectralDensityR α 1 γ lam) (Ioc 0 1) := by
    set C₁ : ℝ := Real.pi⁻¹ * cα ^ (-γ) * lam ^ (-γ)
    have hpow : IntegrableOn (fun u : ℝ ↦ C₁ * u ^ (α * γ - 1)) (Ioc 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mp
        (intervalIntegral.intervalIntegrable_rpow'
          (by have hαγ := mul_pos hα0 hγ; linarith))).const_mul C₁
    refine hpow.mono' (hmeas.mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs]
    have hr := abs_spectralDensityR_le_Ioc (β := 1) hα0 hα1 hγ hlam hu.1
    dsimp only [C₁, cα]
    exact hr
  have h2 : IntegrableOn (spectralDensityR α 1 γ lam) (Ioi 1) := by
    set C₂ : ℝ := Real.pi⁻¹ * lam * γ * cα ^ (-γ - 1)
    have hpow : IntegrableOn (fun u : ℝ ↦ C₂ * u ^ (-1 - α)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - α < -1) zero_lt_one).const_mul C₂
    refine hpow.mono' (hmeas.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := zero_lt_one.trans hu
    rw [Real.norm_eq_abs, spectralDensityR_of_pos α 1 γ lam hu0]
    set eα : ℂ := Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I)
    set z₀ : ℂ := ((u ^ α : ℝ) : ℂ) * eα
    have hlog_u := cexp_alpha_log_sub_pi_I (α := α) hu0
    have hz₀_cpow : z₀ ^ (γ : ℂ) =
        ((u ^ (α * γ) : ℝ) : ℂ) *
          Complex.exp (-((Real.pi * (α * γ) : ℝ) : ℂ) * Complex.I) := by
      dsimp [z₀, eα]
      have hz₀_eq : ((u ^ α : ℝ) : ℂ) * Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((α * Real.log u : ℝ) : ℂ) +
            ((-(Real.pi * α) : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.exp_add, ← Complex.ofReal_exp, mul_comm α (Real.log u),
          ← Real.rpow_def_of_pos hu0]
        congr 2; push_cast; ring
      have hz₀_ne : ((u ^ α : ℝ) : ℂ) *
          Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I) ≠ 0 :=
        hz₀_eq ▸ Complex.exp_ne_zero _
      rw [Complex.cpow_def_of_ne_zero hz₀_ne, hz₀_eq, Complex.log_exp
        (by simp; nlinarith [Real.pi_pos]) (by simp; nlinarith [Real.pi_pos]),
        Real.rpow_def_of_pos hu0, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hexp_sub :
        Complex.exp (-((Real.pi * (α * γ - 1) : ℝ) : ℂ) * Complex.I) =
          -Complex.exp (-((Real.pi * (α * γ) : ℝ) : ℂ) * Complex.I) := by
      have harg : -((Real.pi * (α * γ - 1) : ℝ) : ℂ) * Complex.I =
          (Real.pi : ℂ) * Complex.I + (-((Real.pi * (α * γ) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    set num₀ : ℂ := ((u ^ (α * γ - 1) : ℝ) : ℂ) *
      Complex.exp (-((Real.pi * (α * γ - 1) : ℝ) : ℂ) * Complex.I)
    have hreal_term : num₀ / z₀ ^ (γ : ℂ) = ((-u⁻¹ : ℝ) : ℂ) := by
      dsimp [num₀]
      rw [hexp_sub, hz₀_cpow]
      have hne_exp : Complex.exp (-((Real.pi * (α * γ) : ℝ) : ℂ) * Complex.I) ≠ 0 :=
        Complex.exp_ne_zero _
      have hne_pow : ((u ^ (α * γ) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hu0 _).ne'
      have hu_sub : u ^ (α * γ - 1) / u ^ (α * γ) = u⁻¹ := by
        rw [← Real.rpow_sub hu0, show α * γ - 1 - α * γ = -1 by ring, Real.rpow_neg_one]
      calc ((u ^ (α * γ - 1) : ℝ) : ℂ) *
              (-Complex.exp (-((Real.pi * (α * γ) : ℝ) : ℂ) * Complex.I)) /
              (((u ^ (α * γ) : ℝ) : ℂ) *
                Complex.exp (-((Real.pi * (α * γ) : ℝ) : ℂ) * Complex.I))
          = -(((u ^ (α * γ - 1) : ℝ) : ℂ) / ((u ^ (α * γ) : ℝ) : ℂ)) := by
            field_simp [hne_exp, hne_pow]
        _ = ((-u⁻¹ : ℝ) : ℂ) := by
            rw [← Complex.ofReal_div, hu_sub, Complex.ofReal_neg]
    have him_eq :
        (num₀ / ((lam : ℂ) + z₀) ^ (γ : ℂ)).im =
          (num₀ * (((lam : ℂ) + z₀) ^ (-(γ : ℂ)) - z₀ ^ (-(γ : ℂ)))).im := by
      have hdiff :
          num₀ * (((lam : ℂ) + z₀) ^ (-(γ : ℂ)) - z₀ ^ (-(γ : ℂ))) =
            num₀ / ((lam : ℂ) + z₀) ^ (γ : ℂ) - (-u⁻¹ : ℂ) := by
        rw [mul_sub, Complex.cpow_neg, Complex.cpow_neg, ← div_eq_mul_inv, ← div_eq_mul_inv,
          hreal_term]
        push_cast; rfl
      rw [hdiff, Complex.sub_im]
      simp
    let φ : ℝ → ℂ := fun τ ↦ ((τ : ℂ) + z₀) ^ (-(γ : ℂ))
    have hderiv : ∀ τ ∈ Icc (0 : ℝ) lam,
        HasDerivAt φ (-((γ : ℂ)) * ((τ : ℂ) + z₀) ^ (-((γ + 1 : ℝ) : ℂ))) τ := by
      intro τ _
      have him_τ : ((τ : ℂ) + z₀).im = -(u ^ α * Real.sin (Real.pi * α)) := by
        dsimp [z₀, eα]
        simp [Complex.exp_im]
      have hslit : (τ : ℂ) + z₀ ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inr (by
          rw [him_τ]
          exact (neg_neg_of_pos
            (mul_pos (Real.rpow_pos_of_pos hu0 α) (sin_pi_mul_pos hα0 hα1))).ne))
      have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + z₀) 1 τ := by
        simpa using Complex.ofRealCLM.hasDerivAt.add_const z₀
      have h2 := (Complex.hasStrictDerivAt_cpow_const hslit (c := -(γ : ℂ))).hasDerivAt.comp τ h1
      refine h2.congr_deriv ?_
      have hexp : -(γ : ℂ) - 1 = -((γ + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [mul_one, hexp]
    have hbound_deriv : ∀ τ ∈ Ico (0 : ℝ) lam,
        ‖-((γ : ℂ)) * ((τ : ℂ) + z₀) ^ (-((γ + 1 : ℝ) : ℂ))‖ ≤
          γ * (cα * u ^ α) ^ (-γ - 1) := by
      intro τ hτ
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hγ.le,
        show (-((γ + 1 : ℝ) : ℂ)) = ((-(γ + 1) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_real]
      have hnorm_ge : cα * u ^ α ≤ ‖(τ : ℂ) + z₀‖ := by
        rcases hτ.1.eq_or_lt with rfl | hτpos
        · rw [Complex.ofReal_zero, zero_add]
          dsimp [z₀, eα]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hu0.le α),
            show -((Real.pi * α : ℝ) : ℂ) * Complex.I =
              ((-(Real.pi * α) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          have hcα_le : cα ≤ 1 := by
            rw [Real.sqrt_le_one]
            linarith [Real.cos_le_one (Real.pi * α)]
          exact mul_le_of_le_one_left (Real.rpow_nonneg hu0.le α) hcα_le
        · have hge := lam_add_cexp_norm_ge (w := (Real.log u : ℂ) + (-Real.pi : ℝ) * Complex.I)
            hα0 hα1 hτpos (by simp [abs_of_pos Real.pi_pos])
          have hre_log : ((Real.log u : ℂ) + (-Real.pi : ℝ) * Complex.I).re = Real.log u := by simp
          rw [hlog_u, hre_log, mul_comm α (Real.log u), ← Real.rpow_def_of_pos hu0] at hge
          refine le_trans ?_ hge
          exact mul_le_mul_of_nonneg_left (by linarith) hcα.le
      refine mul_le_mul_of_nonneg_left ?_ hγ.le
      have hpow_ge : 0 < cα * u ^ α := mul_pos hcα (Real.rpow_pos_of_pos hu0 α)
      have hle_neg : -(γ + 1) = -γ - 1 := by ring
      rw [hle_neg]
      exact Real.rpow_le_rpow_of_nonpos hpow_ge hnorm_ge (by linarith)
    have hmvt : ‖φ lam - φ 0‖ ≤ (γ * (cα * u ^ α) ^ (-γ - 1)) * (lam - 0) :=
      norm_image_sub_le_of_norm_deriv_le_segment'
        (fun τ hτ ↦ (hderiv τ hτ).hasDerivWithinAt) hbound_deriv lam (right_mem_Icc.mpr hlam.le)
    have hφ_diff :
        ‖((lam : ℂ) + z₀) ^ (-(γ : ℂ)) - z₀ ^ (-(γ : ℂ))‖ ≤
          lam * γ * cα ^ (-γ - 1) * u ^ (-α * γ - α) := by
      have h0 : φ 0 = z₀ ^ (-(γ : ℂ)) := by simp [φ]
      have hlam' : φ lam = ((lam : ℂ) + z₀) ^ (-(γ : ℂ)) := rfl
      rw [← h0, ← hlam']
      refine hmvt.trans_eq ?_
      rw [sub_zero, Real.mul_rpow hcα.le (Real.rpow_nonneg hu0.le α), ← Real.rpow_mul hu0.le,
        show α * (-γ - 1) = -α * γ - α by ring]
      ring
    have hnum_norm : ‖num₀‖ = u ^ (α * γ - 1) := by
      dsimp [num₀]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _),
        show -((Real.pi * (α * γ - 1) : ℝ) : ℂ) * Complex.I =
          ((-(Real.pi * (α * γ - 1)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have him_bound :
        |Real.pi⁻¹ * (num₀ / ((lam : ℂ) + z₀) ^ (γ : ℂ)).im| ≤ C₂ * u ^ (-1 - α) := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos), him_eq]
      calc Real.pi⁻¹ * |(num₀ * (((lam : ℂ) + z₀) ^ (-(γ : ℂ)) - z₀ ^ (-(γ : ℂ)))).im|
          ≤ Real.pi⁻¹ * ‖num₀ * (((lam : ℂ) + z₀) ^ (-(γ : ℂ)) - z₀ ^ (-(γ : ℂ)))‖ :=
            mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (by positivity)
        _ = Real.pi⁻¹ * (u ^ (α * γ - 1) * ‖((lam : ℂ) + z₀) ^ (-(γ : ℂ)) - z₀ ^ (-(γ : ℂ))‖) := by
            rw [norm_mul, hnum_norm]
        _ ≤ Real.pi⁻¹ * (u ^ (α * γ - 1) * (lam * γ * cα ^ (-γ - 1) * u ^ (-α * γ - α))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hφ_diff (Real.rpow_nonneg hu0.le _)) (by positivity)
        _ = C₂ * (u ^ (α * γ - 1) * u ^ (-α * γ - α)) := by dsimp [C₂]; ring
        _ = C₂ * u ^ (-1 - α) := by
            rw [← Real.rpow_add hu0]; congr 2; ring
    simpa [num₀, z₀, eα] using him_bound
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact h1.union h2

end Papers.arxiv_2301_01466
