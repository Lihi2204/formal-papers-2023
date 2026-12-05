module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carina Geldhauser, Michael Herrmann, Dirk
   Janßen, "Traveling phase interfaces in viscous forward-backward diffusion equations",
   arXiv:2311.11573, https://arxiv.org/abs/2311.11573, DOI:
   https://doi.org/10.1007/s10884-024-10382-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Viscous Forward-Backward Diffusion Model and Sharp-Interface Limit

This module formalizes the trilinear constitutive law $\Phi'(u) = u - \mathrm{sgn}_\kappa(u)$ and
its double-well potential $\Phi$, the 2D distributional viscous forward-backward diffusion PDE
$$\partial_t u(t, x) - \nu^2 \partial_x^2 \partial_t u(t, x) = \partial_x^2 \Phi'(u(t, x))$$
with its Klein-four reflection and space-time translation symmetries, the single-interface condition
and traveling-wave reduction $u(t, x) = U(x + S t)$ to the 1D profile equation, and the
sharp-interface free boundary model with Stefan condition, hysteretic flow rule, and
piecewise-affine initial data for Carina Geldhauser, Michael Herrmann, and Dirk Janßen,
*Traveling phase interfaces in viscous forward-backward diffusion equations*
(`arXiv:2311.11573v1`, `paper.tex`).

## Main declarations

* `sgnKappa`, `trilinPhiPrime`, `trilinPhi`: Modified sign $\mathrm{sgn}_\kappa$, trilinear
  constitutive law $\Phi'$, and double-well potential $\Phi$.
* `testTimeDeriv`, `testSpaceDeriv`, `testSpaceSecondDeriv`, `testSpaceSecondTimeDeriv`,
  `IsViscousDiffusionSol`: Test-function partial derivatives, distributional PDE,
  and symmetries `reflectSpace`, `negValue`, `reflectBoth`, `shift`.
* `IsSingleInterface`, `travelingWave`, `SatisfiesProfileConstraints`, `IsTravelingWaveProfileSol`,
  `isViscousDiffusionSol_travelingWave_iff`: Single-interface condition,
  traveling-wave ansatz, profile constraints, and exact
  2D-to-1D distributional reduction.
* `HasSpatialJump`, `IsSharpSingleInterface`, `IsBulkDiffusionSol`, `SatisfiesStefanCondition`,
  `SatisfiesHystereticFlowRule`, `IsHystereticSharpInterfaceSol`, `piecewiseAffineIni`:
  Sharp-interface free boundary model with `reflectBoth` and piecewise-affine initial data.

## Source correspondence

* Lines 215–218: `IsViscousDiffusionSol`.
* Lines 253–262: `sgnKappa`, `trilinPhiPrime`, `trilinPhi`,
  `hasDerivAt_trilinPhi`, `tendsto_sgnKappa_kappa`, `tendsto_trilinPhiPrime_kappa`.
* Lines 283–289: `IsSingleInterface`.
* Lines 302–352:
  `HasSpatialJump`, `IsSharpSingleInterface`,
  `trilinPhiPrime_eq_sub_sign_of_isSharpSingleInterface`, `IsBulkDiffusionSol`,
  `SatisfiesStefanCondition`, `SatisfiesHystereticFlowRule`, `IsHystereticSharpInterfaceSol`.
* Lines 475–489: `piecewiseAffineIni`, `piecewiseAffineIni_initial_conditions`,
  `hasSpatialJump_deriv_piecewiseAffineIni`.
* Lines 558–560 & Figure 6: `IsViscousDiffusionSol.reflectSpace`,
  `IsViscousDiffusionSol.negValue`, `IsViscousDiffusionSol.reflectBoth`,
  `IsHystereticSharpInterfaceSol.reflectBoth`.
* Lines 576–620: `travelingWave`,
  `SatisfiesProfileConstraints`, `IsTravelingWaveProfileSol`,
  `isViscousDiffusionSol_travelingWave_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2311_11573

/-! ### Modified sign function, trilinear constitutive law, and double-well potential -/

/-- Modified sign function $\mathrm{sgn}_\kappa(u)$, equal to $\pm 1$ outside $[-\kappa, \kappa]$,
linear with slope $1 / \kappa$ on $[-\kappa, \kappa]$ when $\kappa > 0$, and `Real.sign` for
$\kappa \le 0$. -/
noncomputable def sgnKappa (κ u : ℝ) : ℝ :=
  if κ ≤ 0 then Real.sign u else if u < -κ then -1 else if κ < u then 1 else u / κ

lemma sgnKappa_def (κ u : ℝ) : sgnKappa κ u =
    if κ ≤ 0 then Real.sign u else if u < -κ then -1 else if κ < u then 1 else u / κ := rfl

@[simp, grind =] lemma sgnKappa_zero_left (u : ℝ) : sgnKappa 0 u = Real.sign u := by simp [sgnKappa]

@[simp, grind =] lemma sgnKappa_zero_right (κ : ℝ) : sgnKappa κ 0 = 0 := by
  by_cases hκ : κ ≤ 0
  · simp [sgnKappa, hκ]
  · simp [sgnKappa, hκ, show ¬((0 : ℝ) < -κ) by linarith, show ¬(κ < 0) by linarith]

@[simp] lemma sgnKappa_neg (κ u : ℝ) : sgnKappa κ (-u) = -sgnKappa κ u := by
  by_cases hκ : κ ≤ 0
  · simp [sgnKappa, hκ, Real.sign_neg]
  · simp only [sgnKappa, ite_eq_right hκ]
    by_cases h1 : u < -κ
    · simp [h1, show ¬(-u < -κ) by linarith, show κ < -u by linarith]
    · by_cases h2 : κ < u
      · simp [h1, h2, show -u < -κ by linarith]
      · simp [h1, h2, show ¬(-u < -κ) by linarith, show ¬(κ < -u) by linarith, neg_div]

/-- Below $-\kappa$ (for $\kappa > 0$), $\mathrm{sgn}_\kappa(u) = -1$. -/
lemma sgnKappa_of_le_neg {κ u : ℝ} (hκ : 0 < κ) (hu : u ≤ -κ) : sgnKappa κ u = -1 := by
  rcases hu.lt_or_eq with hlt | rfl
  · simp [sgnKappa, not_le.mpr hκ, hlt]
  · simp [sgnKappa, not_le.mpr hκ, show ¬(κ < -κ) by linarith, neg_div, div_self hκ.ne']

/-- Inside $[-\kappa, \kappa]$ (for $\kappa > 0$), $\mathrm{sgn}_\kappa(u) = u / \kappa$. -/
lemma sgnKappa_of_mem_Icc {κ u : ℝ} (hκ : 0 < κ) (hu : u ∈ Set.Icc (-κ) κ) :
    sgnKappa κ u = u / κ := by simp [sgnKappa, not_le.mpr hκ, not_lt.mpr hu.1, not_lt.mpr hu.2]

/-- Above $\kappa$ (for $\kappa > 0$), $\mathrm{sgn}_\kappa(u) = 1$. -/
lemma sgnKappa_of_le {κ u : ℝ} (hκ : 0 < κ) (hu : κ ≤ u) : sgnKappa κ u = 1 := by
  have h1 : ¬(u < -κ) := by linarith
  rcases hu.lt_or_eq with hlt | rfl
  · simp [sgnKappa, not_le.mpr hκ, h1, hlt]
  · simp [sgnKappa, not_le.mpr hκ, h1, div_self hκ.ne']

private lemma sgnKappa_eq_max_min {κ : ℝ} (hκ : 0 < κ) (u : ℝ) :
    sgnKappa κ u = max (-1) (min 1 (u / κ)) := by
  by_cases h1 : u ≤ -κ
  · have hdiv : u / κ ≤ -1 := (div_le_iff₀ hκ).mpr (by linarith)
    rw [sgnKappa_of_le_neg hκ h1, min_eq_right (by linarith), max_eq_left hdiv]
  · push Not at h1; by_cases h2 : κ ≤ u
    · rw [sgnKappa_of_le hκ h2, min_eq_left ((le_div_iff₀ hκ).mpr (by linarith)),
        max_eq_right (by norm_num)]
    · push Not at h2; rw [sgnKappa_of_mem_Icc hκ ⟨h1.le, h2.le⟩,
        min_eq_right ((div_le_iff₀ hκ).mpr (by linarith)),
        max_eq_right ((le_div_iff₀ hκ).mpr (by linarith))]

/-- For $\kappa \ge 0$, $|\mathrm{sgn}_\kappa(u)| \le 1$ for all $u \in \mathbb{R}$. -/
lemma abs_sgnKappa_le_one {κ : ℝ} (hκ : 0 ≤ κ) (u : ℝ) : |sgnKappa κ u| ≤ 1 := by
  rcases hκ.eq_or_lt with rfl | hκ_pos
  · rw [sgnKappa_zero_left]; rcases Real.sign_apply_eq u with h | h | h <;> simp [h]
  · rw [sgnKappa_eq_max_min hκ_pos, abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- For $\kappa > 0$, $\mathrm{sgn}_\kappa$ is continuous on $\mathbb{R}$. -/
lemma continuous_sgnKappa {κ : ℝ} (hκ : 0 < κ) : Continuous (sgnKappa κ) := by
  rw [show sgnKappa κ = fun u ↦ max (-1) (min 1 (u / κ)) from funext (sgnKappa_eq_max_min hκ)]
  exact continuous_const.max (continuous_const.min (continuous_id.div_const κ))

/-- For $\kappa \ge 0$, $\mathrm{sgn}_\kappa$ is monotone on $\mathbb{R}$. -/
lemma monotone_sgnKappa {κ : ℝ} (hκ : 0 ≤ κ) : Monotone (sgnKappa κ) := by
  rcases hκ.eq_or_lt with rfl | hκ_pos
  · intro a b hab; simp only [sgnKappa_zero_left]
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · rw [Real.sign_of_neg ha]; rcases Real.sign_apply_eq b with hb | hb | hb <;> linarith
    · rw [Real.sign_zero]; rcases hab.eq_or_lt with rfl | hb <;> simp [*, Real.sign_of_pos]
    · rw [Real.sign_of_pos ha, Real.sign_of_pos (ha.trans_le hab)]
  · intro a b hab; rw [sgnKappa_eq_max_min hκ_pos, sgnKappa_eq_max_min hκ_pos]
    exact max_le_max_left (-1) (min_le_min_left 1 (div_le_div_of_nonneg_right hab hκ_pos.le))

/-- Pointwise convergence $\mathrm{sgn}_\kappa(u) \to \mathrm{sgn}(u)$ as $\kappa \to 0^+$. -/
theorem tendsto_sgnKappa_kappa (u : ℝ) :
    Tendsto (fun κ ↦ sgnKappa κ u) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sign u)) := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [Real.sign_of_neg hu]; refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (neg_pos.mpr hu)] with κ hκ
    exact (sgnKappa_of_le_neg hκ.1 (by linarith [hκ.2])).symm
  · simp
  · rw [Real.sign_of_pos hu]; refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hu] with κ hκ
    exact (sgnKappa_of_le hκ.1 hκ.2.le).symm

/-- Trilinear constitutive relation $\Phi'(u) = u - \mathrm{sgn}_\kappa(u)$. -/
noncomputable def trilinPhiPrime (κ u : ℝ) : ℝ := u - sgnKappa κ u

lemma trilinPhiPrime_def (κ u : ℝ) : trilinPhiPrime κ u = u - sgnKappa κ u := rfl

@[simp] lemma trilinPhiPrime_zero_left (u : ℝ) : trilinPhiPrime 0 u = u - Real.sign u := by
  simp [trilinPhiPrime]

@[simp] lemma trilinPhiPrime_zero_right (κ : ℝ) : trilinPhiPrime κ 0 = 0 := by simp [trilinPhiPrime]

@[simp] lemma trilinPhiPrime_neg (κ u : ℝ) : trilinPhiPrime κ (-u) = -trilinPhiPrime κ u := by
  simp only [trilinPhiPrime, sgnKappa_neg]; ring

/-- Left phase formula $\Phi'(u) = u + 1$ for $u \le -\kappa$ ($\kappa > 0$). -/
lemma trilinPhiPrime_of_le_neg {κ u : ℝ} (hκ : 0 < κ) (hu : u ≤ -κ) :
    trilinPhiPrime κ u = u + 1 := by rw [trilinPhiPrime_def, sgnKappa_of_le_neg hκ hu]; ring

/-- Spinodal formula $\Phi'(u) = -((1 - \kappa) / \kappa) u$ for $u \in [-\kappa, \kappa]$
($\kappa > 0$). -/
lemma trilinPhiPrime_of_mem_Icc {κ u : ℝ} (hκ : 0 < κ) (hu : u ∈ Set.Icc (-κ) κ) :
    trilinPhiPrime κ u = -((1 - κ) / κ) * u := by
  rw [trilinPhiPrime_def, sgnKappa_of_mem_Icc hκ hu]
  have : κ ≠ 0 := hκ.ne'; field_simp; ring

/-- Right phase formula $\Phi'(u) = u - 1$ for $\kappa \le u$ ($\kappa > 0$). -/
lemma trilinPhiPrime_of_le {κ u : ℝ} (hκ : 0 < κ) (hu : κ ≤ u) :
    trilinPhiPrime κ u = u - 1 := by rw [trilinPhiPrime_def, sgnKappa_of_le hκ hu]

/-- Critical value $\Phi'(-\kappa) = 1 - \kappa$ at the lower spinodal threshold ($\kappa > 0$). -/
lemma trilinPhiPrime_neg_self {κ : ℝ} (hκ : 0 < κ) : trilinPhiPrime κ (-κ) = 1 - κ := by
  rw [trilinPhiPrime_of_le_neg hκ le_rfl]; ring

/-- Critical value $\Phi'(\kappa) = -1 + \kappa$ at the upper spinodal threshold ($\kappa > 0$). -/
lemma trilinPhiPrime_self {κ : ℝ} (hκ : 0 < κ) : trilinPhiPrime κ κ = -1 + κ := by
  rw [trilinPhiPrime_of_le hκ le_rfl]; ring

/-- For $\kappa > 0$, $\Phi'$ is continuous on $\mathbb{R}$. -/
lemma continuous_trilinPhiPrime {κ : ℝ} (hκ : 0 < κ) : Continuous (trilinPhiPrime κ) :=
  continuous_id.sub (continuous_sgnKappa hκ)

/-- Linear growth bound $|\Phi'(u)| \le |u| + 1$ for $\kappa \ge 0$. -/
lemma abs_trilinPhiPrime_le {κ : ℝ} (hκ : 0 ≤ κ) (u : ℝ) : |trilinPhiPrime κ u| ≤ |u| + 1 :=
  (abs_sub u (sgnKappa κ u)).trans (add_le_add_right (abs_sgnKappa_le_one hκ u) |u|)

/-- $\Phi'$ is strictly increasing on $(-\infty, -\kappa]$ for $\kappa > 0$. -/
lemma strictMonoOn_trilinPhiPrime_Iic {κ : ℝ} (hκ : 0 < κ) :
    StrictMonoOn (trilinPhiPrime κ) (Set.Iic (-κ)) := fun _ ha _ hb hab ↦ by
  rw [trilinPhiPrime_of_le_neg hκ ha, trilinPhiPrime_of_le_neg hκ hb]; linarith

/-- $\Phi'$ is strictly decreasing on $[-\kappa, \kappa]$ for $0 < \kappa < 1$. -/
lemma strictAntiOn_trilinPhiPrime_Icc {κ : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1) :
    StrictAntiOn (trilinPhiPrime κ) (Set.Icc (-κ) κ) := fun _ ha _ hb hab ↦ by
  rw [trilinPhiPrime_of_mem_Icc hκ₀ ha, trilinPhiPrime_of_mem_Icc hκ₀ hb]
  exact mul_lt_mul_of_neg_left hab (neg_neg_of_pos (div_pos (sub_pos.mpr hκ₁) hκ₀))

/-- $\Phi'$ is strictly increasing on $[\kappa, \infty)$ for $\kappa > 0$. -/
lemma strictMonoOn_trilinPhiPrime_Ici {κ : ℝ} (hκ : 0 < κ) :
    StrictMonoOn (trilinPhiPrime κ) (Set.Ici κ) := fun _ ha _ hb hab ↦ by
  rw [trilinPhiPrime_of_le hκ ha, trilinPhiPrime_of_le hκ hb]; linarith

/-- Pointwise convergence $\Phi'(u) \to u - \mathrm{sgn}(u)$ as $\kappa \to 0^+$. -/
theorem tendsto_trilinPhiPrime_kappa (u : ℝ) :
    Tendsto (fun κ ↦ trilinPhiPrime κ u) (nhdsWithin 0 (Set.Ioi 0)) (nhds (u - Real.sign u)) :=
  tendsto_const_nhds.sub (tendsto_sgnKappa_kappa u)

/-- Piecewise-quadratic double-well potential $\Phi$ whose derivative for $\kappa > 0$ is
`trilinPhiPrime κ`. -/
noncomputable def trilinPhi (κ u : ℝ) : ℝ :=
  if κ ≤ 0 then (|u| - 1) ^ 2 / 2 else if u < -κ then (u + 1) ^ 2 / 2
  else if κ < u then (u - 1) ^ 2 / 2 else (1 - κ) / 2 - (1 - κ) / (2 * κ) * u ^ 2

lemma trilinPhi_def (κ u : ℝ) : trilinPhi κ u =
    if κ ≤ 0 then (|u| - 1) ^ 2 / 2 else if u < -κ then (u + 1) ^ 2 / 2
    else if κ < u then (u - 1) ^ 2 / 2 else (1 - κ) / 2 - (1 - κ) / (2 * κ) * u ^ 2 := rfl

lemma trilinPhi_of_le_neg {κ u : ℝ} (hκ : 0 < κ) (hu : u ≤ -κ) :
    trilinPhi κ u = (u + 1) ^ 2 / 2 := by
  rcases hu.lt_or_eq with hlt | rfl
  · simp [trilinPhi, not_le.mpr hκ, hlt]
  · simp only [trilinPhi, ite_eq_right (not_le.mpr hκ), lt_irrefl, ite_false,
      ite_eq_right (show ¬(κ < -κ) by linarith)]
    have : κ ≠ 0 := hκ.ne'; field_simp; ring

lemma trilinPhi_of_mem_Icc {κ u : ℝ} (hκ : 0 < κ) (hu : u ∈ Set.Icc (-κ) κ) :
    trilinPhi κ u = (1 - κ) / 2 - (1 - κ) / (2 * κ) * u ^ 2 := by
  simp [trilinPhi, not_le.mpr hκ, not_lt.mpr hu.1, not_lt.mpr hu.2]

lemma trilinPhi_of_le {κ u : ℝ} (hκ : 0 < κ) (hu : κ ≤ u) :
    trilinPhi κ u = (u - 1) ^ 2 / 2 := by
  have h1 : ¬(u < -κ) := by linarith
  rcases hu.lt_or_eq with hlt | rfl
  · simp [trilinPhi, not_le.mpr hκ, h1, hlt]
  · simp only [trilinPhi, ite_eq_right (not_le.mpr hκ), ite_eq_right h1, lt_irrefl, ite_false]
    have : κ ≠ 0 := hκ.ne'; field_simp; ring

/-- The double-well potential $\Phi$ is an even function of $u$. -/
@[simp] theorem trilinPhi_neg (κ u : ℝ) : trilinPhi κ (-u) = trilinPhi κ u := by
  by_cases hκ : κ ≤ 0
  · simp [trilinPhi, hκ, abs_neg]
  · have hκ_pos : 0 < κ := not_le.mp hκ
    by_cases h1 : u ≤ -κ
    · rw [trilinPhi_of_le_neg hκ_pos h1, trilinPhi_of_le hκ_pos (by linarith)]; ring
    · push Not at h1; by_cases h2 : κ ≤ u
      · rw [trilinPhi_of_le hκ_pos h2, trilinPhi_of_le_neg hκ_pos (by linarith)]; ring
      · push Not at h2; rw [trilinPhi_of_mem_Icc hκ_pos ⟨h1.le, h2.le⟩,
          trilinPhi_of_mem_Icc hκ_pos ⟨by linarith, by linarith⟩]; ring

private lemma hasDerivAt_quad_left (u : ℝ) :
    HasDerivAt (fun v : ℝ ↦ (v + 1) ^ 2 / 2) (u + 1) u :=
  ((((hasDerivAt_id' u).add_const 1).pow 2).div_const 2).congr_deriv (by ring)

private lemma hasDerivAt_quad_mid {κ : ℝ} (hκ : 0 < κ) (u : ℝ) :
    HasDerivAt (fun v : ℝ ↦ (1 - κ) / 2 - (1 - κ) / (2 * κ) * v ^ 2) (-((1 - κ) / κ) * u) u :=
  ((hasDerivAt_const u ((1 - κ) / 2)).sub
    (((hasDerivAt_id' u).pow 2).const_mul ((1 - κ) / (2 * κ)))).congr_deriv
      (by have : κ ≠ 0 := hκ.ne'; field_simp; ring)

private lemma hasDerivAt_quad_right (u : ℝ) :
    HasDerivAt (fun v : ℝ ↦ (v - 1) ^ 2 / 2) (u - 1) u :=
  ((((hasDerivAt_id' u).sub_const 1).pow 2).div_const 2).congr_deriv (by ring)

/-- For $\kappa > 0$, $\Phi$ is everywhere differentiable on $\mathbb{R}$ with derivative
$\Phi' = \mathrm{trilinPhiPrime}\,\kappa$. -/
theorem hasDerivAt_trilinPhi {κ : ℝ} (hκ : 0 < κ) (u : ℝ) :
    HasDerivAt (trilinPhi κ) (trilinPhiPrime κ u) u := by
  rcases lt_trichotomy u (-κ) with huL | huEqL | huM
  · rw [trilinPhiPrime_of_le_neg hκ huL.le]
    refine (hasDerivAt_quad_left u).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds huL] with v hv using trilinPhi_of_le_neg hκ hv.le
  · rw [huEqL, trilinPhiPrime_neg_self hκ, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := -κ)]
    refine HasDerivWithinAt.union
      (((hasDerivAt_quad_left (-κ)).hasDerivWithinAt.congr_deriv (by ring)).congr
        (fun v hv ↦ trilinPhi_of_le_neg hκ hv) (trilinPhi_of_le_neg hκ le_rfl)) ?_
    refine ((hasDerivAt_quad_mid hκ (-κ)).hasDerivWithinAt.congr_deriv
      (by have : κ ≠ 0 := hκ.ne'; field_simp)).congr_of_eventuallyEq ?_
        (trilinPhi_of_mem_Icc hκ ⟨le_rfl, by linarith⟩)
    filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (show -κ < κ by linarith)),
      self_mem_nhdsWithin] with v hv1 hv2 using trilinPhi_of_mem_Icc hκ ⟨hv2, hv1.le⟩
  · rcases lt_trichotomy u κ with huI | huEqR | huR
    · rw [trilinPhiPrime_of_mem_Icc hκ ⟨huM.le, huI.le⟩]
      refine (hasDerivAt_quad_mid hκ u).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ⟨huM, huI⟩] with v hv
      exact trilinPhi_of_mem_Icc hκ ⟨hv.1.le, hv.2.le⟩
    · rw [huEqR, trilinPhiPrime_self hκ, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := κ)]
      refine HasDerivWithinAt.union ?_
        (((hasDerivAt_quad_right κ).hasDerivWithinAt.congr_deriv (by ring)).congr
          (fun v hv ↦ trilinPhi_of_le hκ hv) (trilinPhi_of_le hκ le_rfl))
      refine ((hasDerivAt_quad_mid hκ κ).hasDerivWithinAt.congr_deriv
        (by have : κ ≠ 0 := hκ.ne'; field_simp; ring)).congr_of_eventuallyEq ?_
          (trilinPhi_of_mem_Icc hκ ⟨by linarith, le_rfl⟩)
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (show -κ < κ by linarith)),
        self_mem_nhdsWithin] with v hv1 hv2 using trilinPhi_of_mem_Icc hκ ⟨hv1.le, hv2⟩
    · rw [trilinPhiPrime_of_le hκ huR.le]; refine (hasDerivAt_quad_right u).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds huR] with v hv using trilinPhi_of_le hκ hv.le

private lemma trilinPhi_Icc_ge_sq {κ u : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hu : u ∈ Set.Icc (-κ) κ) : (1 - κ) ^ 2 / 2 ≤ trilinPhi κ u := by
  rw [trilinPhi_of_mem_Icc hκ₀ hu]
  have hu2 : u ^ 2 ≤ κ ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hκ₀]; exact abs_le.mpr hu)
  have hmul : (1 - κ) / (2 * κ) * u ^ 2 ≤ (1 - κ) / (2 * κ) * κ ^ 2 :=
    mul_le_mul_of_nonneg_left hu2 (div_nonneg (by linarith) (by positivity))
  have hval : (1 - κ) / 2 - (1 - κ) / (2 * κ) * κ ^ 2 = (1 - κ) ^ 2 / 2 := by
    have : κ ≠ 0 := hκ₀.ne'; field_simp
  linarith

/-- For $0 < \kappa < 1$, the double-well potential $\Phi$ is everywhere non-negative. -/
theorem trilinPhi_nonneg {κ : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (u : ℝ) : 0 ≤ trilinPhi κ u := by
  by_cases h1 : u ≤ -κ
  · rw [trilinPhi_of_le_neg hκ₀ h1]; positivity
  · push Not at h1; by_cases h2 : κ ≤ u
    · rw [trilinPhi_of_le hκ₀ h2]; positivity
    · push Not at h2
      exact (by positivity : 0 ≤ (1 - κ) ^ 2 / 2).trans
        (trilinPhi_Icc_ge_sq hκ₀ hκ₁ ⟨h1.le, h2.le⟩)

/-- For $0 < \kappa < 1$, $\Phi(u) = 0$ holds if and only if $u \in \{-1, 1\}$. -/
theorem trilinPhi_eq_zero_iff {κ : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1) {u : ℝ} :
    trilinPhi κ u = 0 ↔ u = -1 ∨ u = 1 := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · by_cases h1 : u ≤ -κ
    · rw [trilinPhi_of_le_neg hκ₀ h1] at h0
      exact Or.inl (by linarith [sq_eq_zero_iff.mp (show (u + 1) ^ 2 = 0 by linarith)])
    · push Not at h1; by_cases h2 : κ ≤ u
      · rw [trilinPhi_of_le hκ₀ h2] at h0
        exact Or.inr (by linarith [sq_eq_zero_iff.mp (show (u - 1) ^ 2 = 0 by linarith)])
      · push Not at h2
        have hpos : 0 < (1 - κ) ^ 2 / 2 := by positivity
        linarith [trilinPhi_Icc_ge_sq hκ₀ hκ₁ ⟨h1.le, h2.le⟩]
  · rintro (rfl | rfl)
    · rw [trilinPhi_of_le_neg hκ₀ (by linarith)]; ring
    · rw [trilinPhi_of_le hκ₀ hκ₁.le]; ring

/-! ### 2D distributional viscous diffusion PDE and Klein-four symmetries -/

/-- Partial time derivative $\partial_t \varphi(p_1, p_2)$ of a bivariate test function. -/
noncomputable def testTimeDeriv (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun t ↦ φ (t, p.2)) p.1

lemma testTimeDeriv_def (φ : ℝ × ℝ → ℝ) :
    testTimeDeriv φ = fun p ↦ deriv (fun t ↦ φ (t, p.2)) p.1 := rfl

@[simp, grind =] lemma testTimeDeriv_apply (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    testTimeDeriv φ p = deriv (fun t ↦ φ (t, p.2)) p.1 := rfl

/-- Partial spatial derivative $\partial_x \varphi(p_1, p_2)$ of a bivariate test function. -/
noncomputable def testSpaceDeriv (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun x ↦ φ (p.1, x)) p.2

lemma testSpaceDeriv_def (φ : ℝ × ℝ → ℝ) :
    testSpaceDeriv φ = fun p ↦ deriv (fun x ↦ φ (p.1, x)) p.2 := rfl

@[simp, grind =] lemma testSpaceDeriv_apply (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    testSpaceDeriv φ p = deriv (fun x ↦ φ (p.1, x)) p.2 := rfl

/-- Second partial spatial derivative $\partial_x^2 \varphi(p_1, p_2)$ of a bivariate test
function. -/
noncomputable def testSpaceSecondDeriv (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  iteratedDeriv 2 (fun x ↦ φ (p.1, x)) p.2

lemma testSpaceSecondDeriv_def (φ : ℝ × ℝ → ℝ) :
    testSpaceSecondDeriv φ = fun p ↦ iteratedDeriv 2 (fun x ↦ φ (p.1, x)) p.2 := rfl

@[simp, grind =] lemma testSpaceSecondDeriv_apply (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    testSpaceSecondDeriv φ p = iteratedDeriv 2 (fun x ↦ φ (p.1, x)) p.2 := rfl

/-- Mixed third partial derivative $\partial_x^2 \partial_t \varphi(p_1, p_2)$ of a bivariate test
function. -/
noncomputable def testSpaceSecondTimeDeriv (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  iteratedDeriv 2 (fun x ↦ testTimeDeriv φ (p.1, x)) p.2

lemma testSpaceSecondTimeDeriv_def (φ : ℝ × ℝ → ℝ) :
    testSpaceSecondTimeDeriv φ =
      fun p ↦ iteratedDeriv 2 (fun x ↦ testTimeDeriv φ (p.1, x)) p.2 := rfl

@[simp, grind =] lemma testSpaceSecondTimeDeriv_apply (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    testSpaceSecondTimeDeriv φ p = iteratedDeriv 2 (fun x ↦ testTimeDeriv φ (p.1, x)) p.2 := rfl

/-- Distributional solution predicate on $\mathbb{R} \times \mathbb{R}$ for
$\partial_t u - \nu^2 \partial_x^2 \partial_t u = \partial_x^2 \Phi'(u)$. -/
def IsViscousDiffusionSol (ν : ℝ) (Φ' : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  LocallyIntegrable (Function.uncurry u) volume ∧
    LocallyIntegrable (fun p : ℝ × ℝ ↦ Φ' (u p.1 p.2)) volume ∧
    ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ p : ℝ × ℝ, u p.1 p.2 * (-testTimeDeriv φ p + ν ^ 2 * testSpaceSecondTimeDeriv φ p)
          ∂volume =
        ∫ p : ℝ × ℝ, Φ' (u p.1 p.2) * testSpaceSecondDeriv φ p ∂volume

lemma isViscousDiffusionSol_def (ν : ℝ) (Φ' : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsViscousDiffusionSol ν Φ' u = (LocallyIntegrable (Function.uncurry u) volume ∧
      LocallyIntegrable (fun p : ℝ × ℝ ↦ Φ' (u p.1 p.2)) volume ∧
      ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∫ p : ℝ × ℝ, u p.1 p.2 * (-testTimeDeriv φ p + ν ^ 2 * testSpaceSecondTimeDeriv φ p)
            ∂volume = ∫ p : ℝ × ℝ, Φ' (u p.1 p.2) * testSpaceSecondDeriv φ p ∂volume) := rfl

@[simp, grind =] lemma isViscousDiffusionSol_iff {ν : ℝ} {Φ' : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsViscousDiffusionSol ν Φ' u ↔ LocallyIntegrable (Function.uncurry u) volume ∧
      LocallyIntegrable (fun p : ℝ × ℝ ↦ Φ' (u p.1 p.2)) volume ∧
      ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∫ p : ℝ × ℝ, u p.1 p.2 * (-testTimeDeriv φ p + ν ^ 2 * testSpaceSecondTimeDeriv φ p)
            ∂volume = ∫ p : ℝ × ℝ, Φ' (u p.1 p.2) * testSpaceSecondDeriv φ p ∂volume := Iff.rfl

private lemma locallyIntegrable_comp_homeomorph {f : ℝ × ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (e : ℝ × ℝ ≃ₜ ℝ × ℝ)
    (hmp : MeasurePreserving e volume volume) : LocallyIntegrable (f ∘ e) volume := fun p ↦ by
  obtain ⟨s, hs, hsi⟩ := hf (e p)
  exact ⟨e ⁻¹' s, e.continuous.continuousAt.preimage_mem_nhds hs,
    (hmp.integrableOn_comp_preimage e.toMeasurableEquiv.measurableEmbedding).mpr hsi⟩

private lemma integral_comp_homeomorph (e : ℝ × ℝ ≃ₜ ℝ × ℝ)
    (hmp : MeasurePreserving e volume volume) (g : ℝ × ℝ → ℝ) :
    (∫ p, g (e p) ∂volume) = ∫ q, g q ∂volume :=
  hmp.integral_comp' (f := e.toMeasurableEquiv) g

private lemma IsViscousDiffusionSol.comp_homeomorph {ν : ℝ} {Φ' : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsViscousDiffusionSol ν Φ' u) (e : ℝ × ℝ ≃ₜ ℝ × ℝ)
    (hmp : MeasurePreserving e volume volume) (he_inv : ContDiff ℝ ∞ e.symm)
    (hdt : ∀ φ, ContDiff ℝ ∞ φ → ∀ p, testTimeDeriv (φ ∘ e.symm) (e p) = testTimeDeriv φ p)
    (hdxx : ∀ φ, ContDiff ℝ ∞ φ → ∀ p,
      testSpaceSecondDeriv (φ ∘ e.symm) (e p) = testSpaceSecondDeriv φ p)
    (hdxxt : ∀ φ, ContDiff ℝ ∞ φ → ∀ p,
      testSpaceSecondTimeDeriv (φ ∘ e.symm) (e p) = testSpaceSecondTimeDeriv φ p) :
    IsViscousDiffusionSol ν Φ' (fun t x ↦ u (e (t, x)).1 (e (t, x)).2) := by
  refine ⟨locallyIntegrable_comp_homeomorph hu.1 e hmp,
    locallyIntegrable_comp_homeomorph hu.2.1 e hmp, fun φ hφ hcs ↦ ?_⟩
  let ψ : ℝ × ℝ → ℝ := φ ∘ e.symm
  have hmp_symm := hmp.symm e.toMeasurableEquiv
  have hL : (∫ p : ℝ × ℝ, u (e p).1 (e p).2 *
        (-testTimeDeriv φ p + ν ^ 2 * testSpaceSecondTimeDeriv φ p) ∂volume) =
      ∫ q : ℝ × ℝ, u q.1 q.2 *
        (-testTimeDeriv ψ q + ν ^ 2 * testSpaceSecondTimeDeriv ψ q) ∂volume := by
    rw [← integral_comp_homeomorph e.symm hmp_symm]
    exact integral_congr_ae (ae_of_all _ fun q ↦ by
      dsimp only [ψ]; rw [e.apply_symm_apply q, ← hdt φ hφ (e.symm q),
        ← hdxxt φ hφ (e.symm q), e.apply_symm_apply q])
  have hR : (∫ p : ℝ × ℝ, Φ' (u (e p).1 (e p).2) * testSpaceSecondDeriv φ p ∂volume) =
      ∫ q : ℝ × ℝ, Φ' (u q.1 q.2) * testSpaceSecondDeriv ψ q ∂volume := by
    rw [← integral_comp_homeomorph e.symm hmp_symm]
    exact integral_congr_ae (ae_of_all _ fun q ↦ by
      dsimp only [ψ]; rw [e.apply_symm_apply q, ← hdxx φ hφ (e.symm q), e.apply_symm_apply q])
  rw [hL, hR]; exact hu.2.2 ψ (hφ.comp he_inv) (hcs.comp_homeomorph e.symm)

private def spaceReflectHomeo : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun p := (p.1, -p.2)
  invFun p := (p.1, -p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := continuous_fst.prodMk continuous_snd.neg
  continuous_invFun := continuous_fst.prodMk continuous_snd.neg

private lemma measurePreserving_spaceReflectHomeo :
    MeasurePreserving spaceReflectHomeo volume volume :=
  (MeasurePreserving.id volume).prod ⟨measurable_neg, by
    simpa only [abs_neg, abs_one, ENNReal.ofReal_one, one_smul, neg_one_mul] using
      Real.smul_map_volume_mul_left (a := -1) (by norm_num)⟩

private lemma iteratedDeriv_two_comp_neg (g : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv 2 (fun y ↦ g (-y)) x = iteratedDeriv 2 g (-x) := by
  simpa using iteratedDeriv_comp_neg 2 g x

/-- Spatial reflection symmetry $(t, x) \mapsto u(t, -x)$ for `IsViscousDiffusionSol`. -/
theorem IsViscousDiffusionSol.reflectSpace {ν : ℝ} {Φ' : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsViscousDiffusionSol ν Φ' u) : IsViscousDiffusionSol ν Φ' (fun t x ↦ u t (-x)) :=
  hu.comp_homeomorph spaceReflectHomeo measurePreserving_spaceReflectHomeo
    (contDiff_fst.prodMk contDiff_snd.neg)
    (fun φ _ p ↦ by
      change deriv (fun t ↦ φ (t, -(-p.2))) p.1 = deriv (fun t ↦ φ (t, p.2)) p.1
      simp only [neg_neg])
    (fun φ _ p ↦ by
      change iteratedDeriv 2 (fun y ↦ φ (p.1, -y)) (-p.2) = _
      rw [iteratedDeriv_two_comp_neg (fun y ↦ φ (p.1, y)) (-p.2), neg_neg]; rfl)
    (fun φ _ p ↦ by
      change iteratedDeriv 2 (fun y ↦ testTimeDeriv φ (p.1, -y)) (-p.2) = _
      rw [iteratedDeriv_two_comp_neg (fun y ↦ testTimeDeriv φ (p.1, y)) (-p.2), neg_neg]; rfl)

/-- Value negation symmetry $(t, x) \mapsto -u(t, x)$ for `IsViscousDiffusionSol` with
`trilinPhiPrime κ`. -/
theorem IsViscousDiffusionSol.negValue {ν κ : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsViscousDiffusionSol ν (trilinPhiPrime κ) u) :
    IsViscousDiffusionSol ν (trilinPhiPrime κ) (fun t x ↦ -u t x) := by
  have hΦ_neg : LocallyIntegrable (fun p : ℝ × ℝ ↦ trilinPhiPrime κ (-u p.1 p.2)) volume := by
    rw [show (fun p : ℝ × ℝ ↦ trilinPhiPrime κ (-u p.1 p.2)) =
      fun p ↦ -trilinPhiPrime κ (u p.1 p.2) from funext fun p ↦ trilinPhiPrime_neg κ (u p.1 p.2)]
    exact hu.2.1.neg
  refine ⟨hu.1.neg, hΦ_neg, fun φ hφ hcs ↦ ?_⟩
  simp_rw [neg_mul, trilinPhiPrime_neg, neg_mul, integral_neg, hu.2.2 φ hφ hcs]

/-- Combined space-and-value reflection symmetry $(t, x) \mapsto -u(t, -x)$ for
`IsViscousDiffusionSol` with `trilinPhiPrime κ`. -/
theorem IsViscousDiffusionSol.reflectBoth {ν κ : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsViscousDiffusionSol ν (trilinPhiPrime κ) u) :
    IsViscousDiffusionSol ν (trilinPhiPrime κ) (fun t x ↦ -u t (-x)) := hu.reflectSpace.negValue

private def shiftHomeo (t₀ x₀ : ℝ) : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun p := (p.1 + t₀, p.2 + x₀)
  invFun p := (p.1 - t₀, p.2 - x₀)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := (continuous_fst.add continuous_const).prodMk
    (continuous_snd.add continuous_const)
  continuous_invFun := (continuous_fst.sub continuous_const).prodMk
    (continuous_snd.sub continuous_const)

/-- Space-time translation invariance $(t, x) \mapsto u(t + t_0, x + x_0)$ for
`IsViscousDiffusionSol`. -/
theorem IsViscousDiffusionSol.shift {ν : ℝ} {Φ' : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsViscousDiffusionSol ν Φ' u) (t₀ x₀ : ℝ) :
    IsViscousDiffusionSol ν Φ' (fun t x ↦ u (t + t₀) (x + x₀)) := by
  have hdt : ∀ (φ : ℝ × ℝ → ℝ) (t y : ℝ),
      deriv (fun s ↦ φ (s - t₀, y - x₀)) (t + t₀) = deriv (fun s ↦ φ (s, y - x₀)) t := fun φ t y ↦
    by rw [deriv_comp_sub_const (fun s ↦ φ (s, y - x₀)) t₀ (t + t₀), add_sub_cancel_right]
  exact hu.comp_homeomorph (shiftHomeo t₀ x₀)
    ((measurePreserving_add_right volume t₀).prod (measurePreserving_add_right volume x₀))
    ((contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.sub contDiff_const))
    (fun φ _ p ↦ by
      change deriv (fun s ↦ φ (s - t₀, p.2 + x₀ - x₀)) (p.1 + t₀) = _
      simpa [add_sub_cancel_right] using hdt φ p.1 (p.2 + x₀))
    (fun φ _ p ↦ by
      change iteratedDeriv 2 (fun y ↦ φ (p.1 + t₀ - t₀, y - x₀)) (p.2 + x₀) = _
      simp only [add_sub_cancel_right]
      rw [congrFun (iteratedDeriv_comp_sub_const 2 (fun y ↦ φ (p.1, y)) x₀) (p.2 + x₀),
        add_sub_cancel_right]; rfl)
    (fun φ _ p ↦ by
      change iteratedDeriv 2 (fun y ↦ deriv (fun s ↦ φ (s - t₀, y - x₀)) (p.1 + t₀)) (p.2 + x₀) = _
      simp_rw [hdt φ p.1]
      rw [congrFun (iteratedDeriv_comp_sub_const 2 (fun y ↦ deriv (fun s ↦ φ (s, y)) p.1) x₀)
        (p.2 + x₀), add_sub_cancel_right]; rfl)

/-! ### Single-interface condition, traveling-wave ansatz, and 2D-to-1D reduction -/

/-- Single-interface (two-phase) state predicate with interface boundaries
$\xi_-(t) \le \xi_+(t)$ separating $(-\infty, -\kappa]$, $[-\kappa, \kappa]$, and
$[\kappa, \infty)$. -/
def IsSingleInterface (κ : ℝ) (ξMinus ξPlus : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ t, ξMinus t ≤ ξPlus t) ∧ (∀ t x, x ≤ ξMinus t → u t x ≤ -κ) ∧
    (∀ t x, x ∈ Set.Icc (ξMinus t) (ξPlus t) → u t x ∈ Set.Icc (-κ) κ) ∧
    (∀ t x, ξPlus t ≤ x → κ ≤ u t x)

lemma isSingleInterface_def (κ : ℝ) (ξMinus ξPlus : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsSingleInterface κ ξMinus ξPlus u = ((∀ t, ξMinus t ≤ ξPlus t) ∧
      (∀ t x, x ≤ ξMinus t → u t x ≤ -κ) ∧
      (∀ t x, x ∈ Set.Icc (ξMinus t) (ξPlus t) → u t x ∈ Set.Icc (-κ) κ) ∧
      (∀ t x, ξPlus t ≤ x → κ ≤ u t x)) := rfl

@[simp, grind =] lemma isSingleInterface_iff {κ : ℝ} {ξMinus ξPlus : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsSingleInterface κ ξMinus ξPlus u ↔ (∀ t, ξMinus t ≤ ξPlus t) ∧
      (∀ t x, x ≤ ξMinus t → u t x ≤ -κ) ∧
      (∀ t x, x ∈ Set.Icc (ξMinus t) (ξPlus t) → u t x ∈ Set.Icc (-κ) κ) ∧
      (∀ t x, ξPlus t ≤ x → κ ≤ u t x) := Iff.rfl

/-- Left-moving traveling-wave ansatz $u(t, x) = U(x + S t)$ with negative wave speed $-S$. -/
def travelingWave (S : ℝ) (U : ℝ → ℝ) : ℝ → ℝ → ℝ := fun t x ↦ U (x + S * t)

lemma travelingWave_def (S : ℝ) (U : ℝ → ℝ) : travelingWave S U = fun t x ↦ U (x + S * t) := rfl

@[simp, grind =] lemma travelingWave_apply (S : ℝ) (U : ℝ → ℝ) (t x : ℝ) :
    travelingWave S U t x = U (x + S * t) := rfl

/-- $C^1$ regularity, monotonicity, and single-interface shape constraints on a centered profile
$U$ with interface half-width $\Xi$ (`\label{TWConstr1}`, lines 580 and 598–608). -/
def SatisfiesProfileConstraints (κ Ξ : ℝ) (U : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 U ∧ (∀ X, 0 ≤ deriv U X) ∧ (∀ X, X ≤ -Ξ → U X ≤ -κ) ∧
    (∀ X, X ∈ Set.Icc (-Ξ) Ξ → U X ∈ Set.Icc (-κ) κ) ∧ (∀ X, Ξ ≤ X → κ ≤ U X)

lemma satisfiesProfileConstraints_def (κ Ξ : ℝ) (U : ℝ → ℝ) :
    SatisfiesProfileConstraints κ Ξ U = (ContDiff ℝ 1 U ∧ (∀ X, 0 ≤ deriv U X) ∧
      (∀ X, X ≤ -Ξ → U X ≤ -κ) ∧ (∀ X, X ∈ Set.Icc (-Ξ) Ξ → U X ∈ Set.Icc (-κ) κ) ∧
      (∀ X, Ξ ≤ X → κ ≤ U X)) := rfl

@[simp, grind =] lemma satisfiesProfileConstraints_iff {κ Ξ : ℝ} {U : ℝ → ℝ} :
    SatisfiesProfileConstraints κ Ξ U ↔ ContDiff ℝ 1 U ∧ (∀ X, 0 ≤ deriv U X) ∧
      (∀ X, X ≤ -Ξ → U X ≤ -κ) ∧ (∀ X, X ∈ Set.Icc (-Ξ) Ξ → U X ∈ Set.Icc (-κ) κ) ∧
      (∀ X, Ξ ≤ X → κ ≤ U X) := Iff.rfl

/-- Any profile satisfying `SatisfiesProfileConstraints κ Ξ U` with $\Xi \ge 0$ attains
$U(-\Xi) = -\kappa$ at the left interface endpoint. -/
theorem SatisfiesProfileConstraints.eval_neg_eq {κ Ξ : ℝ} {U : ℝ → ℝ}
    (hU : SatisfiesProfileConstraints κ Ξ U) (hΞ : 0 ≤ Ξ) : U (-Ξ) = -κ :=
  le_antisymm (hU.2.2.1 (-Ξ) le_rfl) (hU.2.2.2.1 (-Ξ) ⟨le_rfl, by linarith⟩).1

/-- Any profile satisfying `SatisfiesProfileConstraints κ Ξ U` with $\Xi \ge 0$ attains
$U(\Xi) = \kappa$ at the right interface endpoint. -/
theorem SatisfiesProfileConstraints.eval_pos_eq {κ Ξ : ℝ} {U : ℝ → ℝ}
    (hU : SatisfiesProfileConstraints κ Ξ U) (hΞ : 0 ≤ Ξ) : U Ξ = κ :=
  le_antisymm (hU.2.2.2.1 Ξ ⟨by linarith, le_rfl⟩).2 (hU.2.2.2.2 Ξ le_rfl)

/-- Every profile satisfying `SatisfiesProfileConstraints κ Ξ U` with $\Xi \ge 0$ generates a
single-interface traveling wave with moving boundaries $\xi_\pm(t) = -S t \pm \Xi$. -/
theorem SatisfiesProfileConstraints.isSingleInterface_travelingWave {κ Ξ : ℝ} {U : ℝ → ℝ}
    (hU : SatisfiesProfileConstraints κ Ξ U) (hΞ : 0 ≤ Ξ) (S : ℝ) :
    IsSingleInterface κ (fun t ↦ -S * t - Ξ) (fun t ↦ -S * t + Ξ) (travelingWave S U) :=
  ⟨fun _ ↦ by linarith, fun t x hx ↦ hU.2.2.1 (x + S * t) (by linarith),
    fun t x hx ↦ hU.2.2.2.1 (x + S * t) ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    fun t x hx ↦ hU.2.2.2.2 (x + S * t) (by linarith)⟩

/-- One-dimensional distributional profile equation for a $C^1$ traveling-wave profile $U$ solving
$S U' - \nu^2 S U''' = (\Phi'(U))''$ on $\mathbb{R}$. -/
def IsTravelingWaveProfileSol (ν κ S : ℝ) (U : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 U ∧ ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    ∫ X, U X * (-S * deriv ψ X + ν ^ 2 * S * iteratedDeriv 3 ψ X) ∂volume =
      ∫ X, trilinPhiPrime κ (U X) * iteratedDeriv 2 ψ X ∂volume

lemma isTravelingWaveProfileSol_def (ν κ S : ℝ) (U : ℝ → ℝ) :
    IsTravelingWaveProfileSol ν κ S U = (ContDiff ℝ 1 U ∧ ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ →
      HasCompactSupport ψ → ∫ X, U X * (-S * deriv ψ X + ν ^ 2 * S * iteratedDeriv 3 ψ X) ∂volume =
        ∫ X, trilinPhiPrime κ (U X) * iteratedDeriv 2 ψ X ∂volume) := rfl

@[simp, grind =] lemma isTravelingWaveProfileSol_iff {ν κ S : ℝ} {U : ℝ → ℝ} :
    IsTravelingWaveProfileSol ν κ S U ↔ ContDiff ℝ 1 U ∧ ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ →
      HasCompactSupport ψ → ∫ X, U X * (-S * deriv ψ X + ν ^ 2 * S * iteratedDeriv 3 ψ X) ∂volume =
        ∫ X, trilinPhiPrime κ (U X) * iteratedDeriv 2 ψ X ∂volume := Iff.rfl

private def movShearHomeo (S : ℝ) : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun q := (q.1, q.2 - S * q.1)
  invFun p := (p.1, p.2 + S * p.1)
  left_inv q := by ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := continuous_fst.prodMk
    (continuous_snd.sub (continuous_const.mul continuous_fst))
  continuous_invFun := continuous_fst.prodMk
    (continuous_snd.add (continuous_const.mul continuous_fst))

private lemma measurePreserving_movShearHomeo (S : ℝ) :
    MeasurePreserving (movShearHomeo S) volume volume :=
  (MeasurePreserving.id volume).skew_product
    (measurable_snd.sub (measurable_const.mul measurable_fst))
    (ae_of_all _ fun t ↦ by
      simpa only [sub_eq_add_neg] using (measurePreserving_add_right volume (-(S * t))).map_eq)

private lemma contDiff_testTimeDeriv {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (testTimeDeriv G) := by
  rw [show testTimeDeriv G = fun p : ℝ × ℝ ↦ fderiv ℝ G p (1, 0) from funext fun p ↦
    (TauCeti.hasDerivAt_parameterCurve_uncurry (u := Function.curry G)
      (hG.differentiable (by simp) p)).deriv]
  exact (ContinuousLinearMap.apply ℝ ℝ (1, 0)).contDiff.comp (hG.fderiv_right (m := ∞) (by simp))

private lemma contDiff_testSpaceDeriv {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (testSpaceDeriv G) := by
  rw [show testSpaceDeriv G = fun p : ℝ × ℝ ↦ fderiv ℝ G p (0, 1) from funext fun p ↦
    (TauCeti.hasDerivAt_timeSlice_uncurry (u := Function.curry G)
      (hG.differentiable (by simp) p)).deriv]
  exact (ContinuousLinearMap.apply ℝ ℝ (0, 1)).contDiff.comp (hG.fderiv_right (m := ∞) (by simp))

private lemma contDiff_iteratedSpaceDeriv {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (k : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun y ↦ G (p.1, y)) p.2) := by
  induction k with
  | zero =>
    have heq : (fun p : ℝ × ℝ ↦ iteratedDeriv 0 (fun y ↦ G (p.1, y)) p.2) = G :=
      funext fun ⟨_, _⟩ ↦ by simp [iteratedDeriv_zero]
    rwa [heq]
  | succ k ih =>
    have heq : (fun p : ℝ × ℝ ↦ iteratedDeriv (k + 1) (fun y ↦ G (p.1, y)) p.2) =
        testSpaceDeriv (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun y ↦ G (p.1, y)) p.2) :=
      funext fun p ↦ by rw [iteratedDeriv_succ]; rfl
    rw [heq]; exact contDiff_testSpaceDeriv ih

private lemma iteratedSpaceDeriv_eq_zero_of_notMem_tsupport {G : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∉ tsupport G) (k : ℕ) : iteratedDeriv k (fun y ↦ G (p.1, y)) p.2 = 0 := by
  have hev : (fun y ↦ G (p.1, y)) =ᶠ[𝓝 p.2] 0 := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      ((isClosed_tsupport G).isOpen_compl.mem_nhds hp)] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  simpa using hev.iteratedDeriv_eq k

private lemma testTimeDeriv_eq_zero_of_notMem_tsupport {G : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∉ tsupport G) : testTimeDeriv G p = 0 := by
  have hev : (fun t ↦ G (t, p.2)) =ᶠ[𝓝 p.1] 0 := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      ((isClosed_tsupport G).isOpen_compl.mem_nhds hp)] with t ht
    exact image_eq_zero_of_notMem_tsupport ht
  change deriv (fun t ↦ G (t, p.2)) p.1 = 0; rw [hev.deriv_eq]; simp

private lemma tsupport_testTimeDeriv_subset (G : ℝ × ℝ → ℝ) :
    tsupport (testTimeDeriv G) ⊆ tsupport G :=
  closure_minimal
    (fun _ (hp : testTimeDeriv G _ ≠ 0) ↦ by
      by_contra hnot; exact hp (testTimeDeriv_eq_zero_of_notMem_tsupport hnot))
    (isClosed_tsupport G)

private lemma exists_symm_box_of_hasCompactSupport {G : ℝ × ℝ → ℝ} (hcs : HasCompactSupport G) :
    ∃ B : ℝ, 0 < B ∧ tsupport G ⊆ Ioo (-B) B ×ˢ Ioo (-B) B := by
  obtain ⟨C, hC⟩ := hcs.isBounded.subset_closedBall (0 : ℝ × ℝ)
  refine ⟨max C 0 + 1, by positivity, fun p hp ↦ ?_⟩
  have hnorm : ‖p‖ ≤ C := by simpa [Metric.mem_closedBall, dist_zero_right] using hC hp
  exact ⟨abs_lt.mp (by linarith [(le_max_left |p.1| |p.2|).trans hnorm, le_max_left C 0]),
    abs_lt.mp (by linarith [(le_max_right |p.1| |p.2|).trans hnorm, le_max_left C 0])⟩

private lemma timeIntegral_eq_intervalIntegral {G : ℝ × ℝ → ℝ} {B : ℝ} (hB : 0 < B)
    (hsupp : ∀ p ∉ Ioo (-B) B ×ˢ Ioo (-B) B, G p = 0) (X : ℝ) :
    (∫ t, G (t, X) ∂volume) = ∫ t in (-B)..B, G (t, X) := by
  rw [intervalIntegral.integral_of_le (by linarith : -B ≤ B)]; symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
  exact hsupp (t, X) fun h ↦ ht ⟨h.1.1, h.1.2.le⟩

private lemma deriv_intervalIntegral_space {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (a b X : ℝ) :
    deriv (fun Z ↦ ∫ t in a..b, G (t, Z)) X = ∫ t in a..b, testSpaceDeriv G (t, X) := by
  have hG_sw : ContDiff ℝ ∞ (G ∘ Prod.swap) := hG.comp (contDiff_snd.prodMk contDiff_fst)
  have hd := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn (G := G ∘ Prod.swap) isOpen_univ
    (hG_sw.of_le (by simp)).contDiffOn (subset_univ ({X} ×ˢ uIcc a b))).2.deriv
  rw [show (fun Z ↦ ∫ t in a..b, (G ∘ Prod.swap) (Z, t)) = fun Z ↦ ∫ t in a..b, G (t, Z) from rfl]
    at hd
  exact hd.trans (intervalIntegral.integral_congr fun t _ ↦
    (TauCeti.hasDerivAt_parameterCurve_uncurry (u := fun z s ↦ G (s, z))
      (hG_sw.differentiable (by simp) (X, t))).deriv.symm)

private lemma contDiff_and_iteratedDeriv_timeIntegral {G : ℝ × ℝ → ℝ} {B : ℝ}
    (hG : ContDiff ℝ ∞ G) (hB : 0 < B) (hsupp : tsupport G ⊆ Ioo (-B) B ×ˢ Ioo (-B) B)
    (g : ℝ → ℝ) (hg : g = fun X ↦ ∫ t in (-B)..B, G (t, X)) :
    ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ ∀ (k : ℕ) (X : ℝ),
      iteratedDeriv k g X = ∫ t in (-B)..B, iteratedDeriv k (fun Y ↦ G (t, Y)) X := by
  have hB_le : -B ≤ B := by linarith [hB]
  have hcs_g : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    fun X hX ↦ by
      by_contra hnot; rw [hg] at hX
      refine hX ((intervalIntegral.integral_congr fun t ht ↦ ?_).trans
        intervalIntegral.integral_zero)
      rw [uIcc_of_le hB_le] at ht
      exact image_eq_zero_of_notMem_tsupport (f := G) (x := (t, X))
        fun hm ↦ hnot ⟨(hsupp hm).2.1.le, (hsupp hm).2.2.le⟩
  have hiter : ∀ k : ℕ, iteratedDeriv k g =
      fun X ↦ ∫ t in (-B)..B, iteratedDeriv k (fun Y ↦ G (t, Y)) X := by
    intro k; induction k with
    | zero => ext X; simp [iteratedDeriv_zero, hg]
    | succ k ih =>
      ext X; rw [iteratedDeriv_succ, ih,
        deriv_intervalIntegral_space (contDiff_iteratedSpaceDeriv hG k) (-B) B X]
      exact intervalIntegral.integral_congr fun t _ ↦ by rw [iteratedDeriv_succ]; rfl
  have hdiff_iter : ∀ k : ℕ, Differentiable ℝ (iteratedDeriv k g) := fun k X ↦ by
    rw [hiter k]
    exact (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn
      (G := (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun Y ↦ G (p.1, Y)) p.2) ∘ Prod.swap) isOpen_univ
      (((contDiff_iteratedSpaceDeriv hG k).comp (contDiff_snd.prodMk contDiff_fst)).of_le
        (by simp)).contDiffOn (subset_univ _)).2.differentiableAt
  exact ⟨contDiff_of_differentiable_iteratedDeriv fun k _ ↦ hdiff_iter k,
    hcs_g, fun k X ↦ congrFun (hiter k) X⟩

private lemma movShear_deriv_identities {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (S : ℝ)
    (q : ℝ × ℝ) :
    let Φ : ℝ × ℝ → ℝ := φ ∘ movShearHomeo S
    testSpaceSecondDeriv φ (movShearHomeo S q) = iteratedDeriv 2 (fun Y ↦ Φ (q.1, Y)) q.2 ∧
    testTimeDeriv φ (movShearHomeo S q) = testTimeDeriv Φ q + S * testSpaceDeriv Φ q ∧
    testSpaceSecondTimeDeriv φ (movShearHomeo S q) =
      testSpaceSecondTimeDeriv Φ q + S * iteratedDeriv 3 (fun Y ↦ Φ (q.1, Y)) q.2 := by
  intro Φ
  have hΦ : ContDiff ℝ ∞ Φ := hφ.comp
    (contDiff_fst.prodMk (contDiff_snd.sub (contDiff_const.mul contDiff_fst)))
  have hφ_eq : ∀ s x, φ (s, x) = Φ (s, x + S * s) := fun s x ↦ by simp [Φ, movShearHomeo]
  have hdxx : testSpaceSecondDeriv φ (movShearHomeo S q) =
      iteratedDeriv 2 (fun Y ↦ Φ (q.1, Y)) q.2 := by
    change iteratedDeriv 2 (fun x ↦ φ (q.1, x)) (q.2 - S * q.1) = _; simp_rw [hφ_eq q.1]
    rw [congrFun (iteratedDeriv_comp_add_const 2 (fun Y ↦ Φ (q.1, Y)) (S * q.1)) (q.2 - S * q.1),
      sub_add_cancel]
  have hdt_pt : ∀ t x, testTimeDeriv φ (t, x) =
      testTimeDeriv Φ (t, x + S * t) + S * testSpaceDeriv Φ (t, x + S * t) := fun t x ↦ by
    have hdiff := hΦ.differentiable (by simp) (t, x + S * t)
    have hγ : HasDerivAt (fun s ↦ x + S * s) S t := by
      simpa using ((hasDerivAt_id' t).const_mul S).const_add x
    have hc := TauCeti.hasDerivAt_comp_prodMk (F := Φ) hdiff hγ
    have hd_t : testTimeDeriv Φ (t, x + S * t) = fderiv ℝ Φ (t, x + S * t) (1, 0) :=
      (TauCeti.hasDerivAt_parameterCurve_uncurry (u := Function.curry Φ) hdiff).deriv
    have hd_x : testSpaceDeriv Φ (t, x + S * t) = fderiv ℝ Φ (t, x + S * t) (0, 1) :=
      (TauCeti.hasDerivAt_timeSlice_uncurry (u := Function.curry Φ) hdiff).deriv
    change deriv (fun s ↦ φ (s, x)) t = _
    rw [show (fun s ↦ φ (s, x)) = fun s ↦ Φ (s, x + S * s) from funext fun s ↦ hφ_eq s x,
      hc.deriv, hd_t, hd_x]
    simp only [timeFDeriv_apply, spatialFDeriv_apply]
    rw [show ((0 : ℝ), S) = S • ((0 : ℝ), (1 : ℝ)) by ext <;> simp, map_smul, smul_eq_mul]
  have hdt_q : testTimeDeriv φ (movShearHomeo S q) =
      testTimeDeriv Φ q + S * testSpaceDeriv Φ q := by
    simpa [movShearHomeo, sub_add_cancel] using hdt_pt q.1 (q.2 - S * q.1)
  have hdxxt : testSpaceSecondTimeDeriv φ (movShearHomeo S q) =
      testSpaceSecondTimeDeriv Φ q + S * iteratedDeriv 3 (fun Y ↦ Φ (q.1, Y)) q.2 := by
    change iteratedDeriv 2 (fun x ↦ testTimeDeriv φ (q.1, x)) (q.2 - S * q.1) = _
    simp_rw [hdt_pt q.1]
    rw [congrFun (iteratedDeriv_comp_add_const 2
      (fun Y ↦ testTimeDeriv Φ (q.1, Y) + S * testSpaceDeriv Φ (q.1, Y)) (S * q.1))
      (q.2 - S * q.1), sub_add_cancel]
    have hcd1 : ContDiffAt ℝ 2 (fun Y ↦ testTimeDeriv Φ (q.1, Y)) q.2 :=
      ((contDiff_testTimeDeriv hΦ).comp
        (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le (by simp)
    have hcd2 : ContDiffAt ℝ 2 (fun Y ↦ S * testSpaceDeriv Φ (q.1, Y)) q.2 :=
      (contDiff_const.mul ((contDiff_testSpaceDeriv hΦ).comp
        (contDiff_const.prodMk contDiff_id))).contDiffAt.of_le (by simp)
    change iteratedDeriv 2 ((fun Y ↦ testTimeDeriv Φ (q.1, Y)) +
      fun Y ↦ S * testSpaceDeriv Φ (q.1, Y)) q.2 = _
    have hd3 : iteratedDeriv 2 (fun Y ↦ testSpaceDeriv Φ (q.1, Y)) q.2 =
        iteratedDeriv 3 (fun Y ↦ Φ (q.1, Y)) q.2 :=
      congrFun (iteratedDeriv_succ' (n := 2) (f := fun Y ↦ Φ (q.1, Y))).symm q.2
    rw [iteratedDeriv_add hcd1 hcd2, iteratedDeriv_const_mul_field, hd3,
      testSpaceSecondTimeDeriv_apply]
  exact ⟨hdxx, hdt_q, hdxxt⟩

private lemma locallyIntegrable_comp_snd {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) :
    LocallyIntegrable (fun q : ℝ × ℝ ↦ f q.2) volume := fun q ↦ by
  obtain ⟨s, hs, hsi⟩ := hf q.2
  refine ⟨Icc (q.1 - 1) (q.1 + 1) ×ˢ s,
    prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)) hs, ?_⟩
  change Integrable (fun p : ℝ × ℝ ↦ f p.2)
    ((volume.prod volume).restrict (Icc (q.1 - 1) (q.1 + 1) ×ˢ s))
  rw [← Measure.prod_restrict]
  exact ((integrable_const (1 : ℝ)).mul_prod hsi).congr (ae_of_all _ fun _ ↦ by simp)

private lemma integral_snd_mul_of_hasCompactSupport {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) {K : ℝ × ℝ → ℝ} (hK : Continuous K)
    (hcs : HasCompactSupport K) :
    (∫ q : ℝ × ℝ, f q.2 * K q ∂volume) = ∫ X, f X * (∫ t, K (t, X) ∂volume) ∂volume :=
  (integral_prod_symm _
    ((locallyIntegrable_comp_snd hf).integrable_smul_right_of_hasCompactSupport hK hcs)).trans
    (integral_congr_ae (ae_of_all _ fun X ↦ integral_const_mul (f X) _))

private lemma locallyIntegrable_trilinPhiPrime_comp {κ : ℝ} (hκ : 0 ≤ κ) {U : ℝ → ℝ}
    (hU : Continuous U) : LocallyIntegrable (fun X ↦ trilinPhiPrime κ (U X)) volume := by
  have hm : Measurable (trilinPhiPrime κ) := measurable_id.sub (monotone_sgnKappa hκ).measurable
  have hbound : LocallyIntegrable (fun X : ℝ ↦ |U X| + 1) volume :=
    (hU.abs.add (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ))).locallyIntegrable
  refine hbound.mono (hm.comp hU.measurable).aestronglyMeasurable (ae_of_all _ fun X ↦ ?_)
  simpa [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ |U X| + 1)] using
    abs_trilinPhiPrime_le hκ (U X)

private lemma movingFrame_integral_reduction {ν κ S : ℝ} (hκ : 0 ≤ κ) {U : ℝ → ℝ}
    (hU : Continuous U) {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) :
    let ψ : ℝ → ℝ := fun X ↦ ∫ t, φ (t, X - S * t) ∂volume
    ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      (∫ p : ℝ × ℝ, U (p.2 + S * p.1) *
          (-testTimeDeriv φ p + ν ^ 2 * testSpaceSecondTimeDeriv φ p) ∂volume =
        ∫ X, U X * (-S * deriv ψ X + ν ^ 2 * S * iteratedDeriv 3 ψ X) ∂volume) ∧
      (∫ p : ℝ × ℝ, trilinPhiPrime κ (U (p.2 + S * p.1)) * testSpaceSecondDeriv φ p ∂volume =
        ∫ X, trilinPhiPrime κ (U X) * iteratedDeriv 2 ψ X ∂volume) := by
  intro ψ
  let Φ : ℝ × ℝ → ℝ := φ ∘ movShearHomeo S
  have hΦ : ContDiff ℝ ∞ Φ := hφ.comp
    (contDiff_fst.prodMk (contDiff_snd.sub (contDiff_const.mul contDiff_fst)))
  have hcs_Φ : HasCompactSupport Φ := hcs.comp_homeomorph (movShearHomeo S)
  obtain ⟨B, hB, hsupp_Φ⟩ := exists_symm_box_of_hasCompactSupport hcs_Φ
  obtain ⟨hψ_cd, hψ_cs, hψ_iter⟩ := contDiff_and_iteratedDeriv_timeIntegral hΦ hB hsupp_Φ ψ
    (funext (timeIntegral_eq_intervalIntegral hB
      fun p hp ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hp (hsupp_Φ h)))
  have hftc_dt : ∀ Y : ℝ, ∫ t in (-B)..B, testTimeDeriv Φ (t, Y) = 0 := fun Y ↦ by
    have hd : ∀ t ∈ uIcc (-B) B, HasDerivAt (fun s ↦ Φ (s, Y)) (testTimeDeriv Φ (t, Y)) t :=
      fun t _ ↦ (TauCeti.hasDerivAt_parameterCurve_uncurry (u := Function.curry Φ)
        (hΦ.differentiable (by simp) (t, Y))).differentiableAt.hasDerivAt
    have hint : IntervalIntegrable (fun t ↦ testTimeDeriv Φ (t, Y)) volume (-B) B :=
      ((contDiff_testTimeDeriv hΦ).continuous.comp
        (continuous_id.prodMk continuous_const)).intervalIntegrable (-B) B
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint,
      image_eq_zero_of_notMem_tsupport (fun h ↦ (hsupp_Φ h).1.2.ne rfl),
      image_eq_zero_of_notMem_tsupport (fun h ↦ (hsupp_Φ h).1.1.ne rfl), sub_self]
  obtain ⟨_, _, hdt_iter⟩ := contDiff_and_iteratedDeriv_timeIntegral (contDiff_testTimeDeriv hΦ)
    hB ((tsupport_testTimeDeriv_subset Φ).trans hsupp_Φ) (fun _ ↦ 0)
    (funext fun Y ↦ (hftc_dt Y).symm)
  have hftc_dxxt : ∀ X : ℝ, ∫ t in (-B)..B, testSpaceSecondTimeDeriv Φ (t, X) = 0 := fun X ↦ by
    simpa only [iteratedDeriv_fun_const_zero, testSpaceSecondTimeDeriv_apply]
      using (hdt_iter 2 X).symm
  let KΦ : ℝ × ℝ → ℝ := fun q ↦ -testTimeDeriv Φ q - S * testSpaceDeriv Φ q +
    ν ^ 2 * (testSpaceSecondTimeDeriv Φ q + S * iteratedDeriv 3 (fun Y ↦ Φ (q.1, Y)) q.2)
  have hKΦ_zero_of_notMem : ∀ q ∉ tsupport Φ, KΦ q = 0 := fun q hq ↦ by
    have h1 := testTimeDeriv_eq_zero_of_notMem_tsupport hq
    have h2 : testSpaceDeriv Φ q = 0 := by
      simpa [iteratedDeriv_one] using iteratedSpaceDeriv_eq_zero_of_notMem_tsupport hq 1
    have h3 : testSpaceSecondTimeDeriv Φ q = 0 := iteratedSpaceDeriv_eq_zero_of_notMem_tsupport
      (fun h ↦ hq (tsupport_testTimeDeriv_subset Φ h)) 2
    have h4 := iteratedSpaceDeriv_eq_zero_of_notMem_tsupport hq 3
    dsimp only [KΦ]; rw [h1, h2, h3, h4]; ring
  have hKΦ_cont : Continuous KΦ :=
    (((contDiff_testTimeDeriv hΦ).continuous.neg.sub
      (continuous_const.mul (contDiff_testSpaceDeriv hΦ).continuous)).add
      (continuous_const.mul
        ((contDiff_iteratedSpaceDeriv (contDiff_testTimeDeriv hΦ) 2).continuous.add
          (continuous_const.mul (contDiff_iteratedSpaceDeriv hΦ 3).continuous))))
  have hKΦ_cs : HasCompactSupport KΦ := HasCompactSupport.of_support_subset_isCompact
    hcs_Φ.isCompact fun q hq ↦ by by_contra hnot; exact hq (hKΦ_zero_of_notMem q hnot)
  have hdxx_cs : HasCompactSupport (fun q : ℝ × ℝ ↦ iteratedDeriv 2 (fun Y ↦ Φ (q.1, Y)) q.2) :=
    HasCompactSupport.of_support_subset_isCompact hcs_Φ.isCompact fun q hq ↦ by
      by_contra hnot; exact hq (iteratedSpaceDeriv_eq_zero_of_notMem_tsupport hnot 2)
  have hmp := measurePreserving_movShearHomeo S
  have hL_eq : (∫ p : ℝ × ℝ, U (p.2 + S * p.1) *
        (-testTimeDeriv φ p + ν ^ 2 * testSpaceSecondTimeDeriv φ p) ∂volume) =
      ∫ X, U X * (-S * deriv ψ X + ν ^ 2 * S * iteratedDeriv 3 ψ X) ∂volume := by
    rw [← integral_comp_homeomorph (movShearHomeo S) hmp]
    have hcongr : (∫ q : ℝ × ℝ, U ((movShearHomeo S q).2 + S * (movShearHomeo S q).1) *
          (-testTimeDeriv φ (movShearHomeo S q) +
            ν ^ 2 * testSpaceSecondTimeDeriv φ (movShearHomeo S q)) ∂volume) =
        ∫ q : ℝ × ℝ, U q.2 * KΦ q ∂volume :=
      integral_congr_ae (ae_of_all _ fun q ↦ by
        dsimp only; obtain ⟨_, hdt_q, hdxxt_q⟩ := movShear_deriv_identities hφ S q
        have hX : (movShearHomeo S q).2 + S * (movShearHomeo S q).1 = q.2 := by simp [movShearHomeo]
        rw [hX, hdt_q, hdxxt_q]; dsimp only [KΦ]; ring)
    rw [hcongr, integral_snd_mul_of_hasCompactSupport hU.locallyIntegrable hKΦ_cont hKΦ_cs]
    refine integral_congr_ae (ae_of_all _ fun X ↦ ?_)
    dsimp only
    rw [timeIntegral_eq_intervalIntegral hB
      (fun q hq ↦ hKΦ_zero_of_notMem q fun h ↦ hq (hsupp_Φ h)) X]
    congr 1
    have hi1 : IntervalIntegrable (fun t ↦ -testTimeDeriv Φ (t, X)) volume (-B) B :=
      ((contDiff_testTimeDeriv hΦ).continuous.neg.comp
        (continuous_id.prodMk continuous_const)).intervalIntegrable (-B) B
    have hi2 : IntervalIntegrable (fun t ↦ S * testSpaceDeriv Φ (t, X)) volume (-B) B :=
      (continuous_const.mul ((contDiff_testSpaceDeriv hΦ).continuous.comp
        (continuous_id.prodMk continuous_const))).intervalIntegrable (-B) B
    have hi3a : IntervalIntegrable (fun t ↦ testSpaceSecondTimeDeriv Φ (t, X)) volume (-B) B :=
      ((contDiff_iteratedSpaceDeriv (contDiff_testTimeDeriv hΦ) 2).continuous.comp
        (continuous_id.prodMk continuous_const)).intervalIntegrable (-B) B
    have hi3b : IntervalIntegrable
        (fun t ↦ S * iteratedDeriv 3 (fun Y ↦ Φ (t, Y)) X) volume (-B) B :=
      (continuous_const.mul ((contDiff_iteratedSpaceDeriv hΦ 3).continuous.comp
        (continuous_id.prodMk continuous_const))).intervalIntegrable (-B) B
    change ∫ t in (-B)..B, (-testTimeDeriv Φ (t, X) - S * testSpaceDeriv Φ (t, X) +
        ν ^ 2 * (testSpaceSecondTimeDeriv Φ (t, X) +
          S * iteratedDeriv 3 (fun Y ↦ Φ (t, Y)) X)) = _
    rw [intervalIntegral.integral_add (hi1.sub hi2) ((hi3a.add hi3b).const_mul (ν ^ 2)),
      intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_neg, hftc_dt X,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hi3a hi3b, hftc_dxxt X, intervalIntegral.integral_const_mul]
    have hd1_eq : (∫ t in (-B)..B, testSpaceDeriv Φ (t, X)) = deriv ψ X := by
      simpa [iteratedDeriv_one, testSpaceDeriv_apply] using (hψ_iter 1 X).symm
    rw [hd1_eq, ← hψ_iter 3 X]; ring
  have hR_eq : (∫ p : ℝ × ℝ,
        trilinPhiPrime κ (U (p.2 + S * p.1)) * testSpaceSecondDeriv φ p ∂volume) =
      ∫ X, trilinPhiPrime κ (U X) * iteratedDeriv 2 ψ X ∂volume := by
    rw [← integral_comp_homeomorph (movShearHomeo S) hmp]
    have hcongr : (∫ q : ℝ × ℝ,
          trilinPhiPrime κ (U ((movShearHomeo S q).2 + S * (movShearHomeo S q).1)) *
            testSpaceSecondDeriv φ (movShearHomeo S q) ∂volume) =
        ∫ q : ℝ × ℝ,
          trilinPhiPrime κ (U q.2) * iteratedDeriv 2 (fun Y ↦ Φ (q.1, Y)) q.2 ∂volume :=
      integral_congr_ae (ae_of_all _ fun q ↦ by
        dsimp only; obtain ⟨hdxx_q, _, _⟩ := movShear_deriv_identities hφ S q
        have hX : (movShearHomeo S q).2 + S * (movShearHomeo S q).1 = q.2 := by simp [movShearHomeo]
        rw [hX, hdxx_q])
    rw [hcongr, integral_snd_mul_of_hasCompactSupport
      (locallyIntegrable_trilinPhiPrime_comp hκ hU)
      (contDiff_iteratedSpaceDeriv hΦ 2).continuous hdxx_cs]
    refine integral_congr_ae (ae_of_all _ fun X ↦ ?_)
    dsimp only
    rw [timeIntegral_eq_intervalIntegral (G := fun q ↦ iteratedDeriv 2 (fun Y ↦ Φ (q.1, Y)) q.2)
      hB (fun q hq ↦ iteratedSpaceDeriv_eq_zero_of_notMem_tsupport (fun h ↦ hq (hsupp_Φ h)) 2) X,
      ← hψ_iter 2 X]
  exact ⟨hψ_cd, hψ_cs, hL_eq, hR_eq⟩

/-- Exact equivalence between 2D distributional solutions of the viscous diffusion PDE of
traveling-wave form $u(t, x) = U(x + S t)$ (with $U \in C^1(\mathbb{R})$ and $\kappa \ge 0$) and
1D distributional solutions of the traveling-wave profile equation. -/
theorem isViscousDiffusionSol_travelingWave_iff {ν κ S : ℝ} (hκ : 0 ≤ κ) {U : ℝ → ℝ}
    (hU : ContDiff ℝ 1 U) :
    IsViscousDiffusionSol ν (trilinPhiPrime κ) (travelingWave S U) ↔
      IsTravelingWaveProfileSol ν κ S U := by
  constructor
  · intro hPDE
    refine ⟨hU, fun ψ hψ hcs ↦ ?_⟩
    let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
    let ρ : ℝ → ℝ := b.normed volume
    let φ : ℝ × ℝ → ℝ := fun p ↦ ρ p.1 * ψ (p.2 + S * p.1)
    have hφ_cd : ContDiff ℝ ∞ φ := (b.contDiff_normed.comp contDiff_fst).mul
      (hψ.comp (contDiff_snd.add (contDiff_const.mul contDiff_fst)))
    have hφ_cs : HasCompactSupport φ :=
      (HasCompactSupport.of_support_subset_isCompact
        (b.hasCompactSupport_normed.isCompact.prod hcs.isCompact)
        fun (q : ℝ × ℝ) (hq : ρ q.1 * ψ q.2 ≠ 0) ↦
          ⟨subset_tsupport ρ (left_ne_zero_of_mul hq),
            subset_tsupport ψ (right_ne_zero_of_mul hq)⟩).comp_homeomorph (movShearHomeo S).symm
    obtain ⟨_, _, hL, hR⟩ := movingFrame_integral_reduction hκ hU.continuous hφ_cd hφ_cs
    have hψ_rec : (fun X ↦ ∫ t, φ (t, X - S * t) ∂volume) = ψ := funext fun X ↦ by
      rw [show (fun t ↦ φ (t, X - S * t)) = fun t ↦ ρ t * ψ X from funext fun _ ↦ by simp [φ],
        integral_mul_const, b.integral_normed, one_mul]
    rw [hψ_rec] at hL hR
    exact (hL.symm.trans (hPDE.2.2 φ hφ_cd hφ_cs)).trans hR
  · intro hTW
    have hu_cont : Continuous (Function.uncurry (travelingWave S U)) :=
      hU.continuous.comp (continuous_snd.add (continuous_const.mul continuous_fst))
    have hmp_symm := (measurePreserving_movShearHomeo S).symm (movShearHomeo S).toMeasurableEquiv
    have hΦ_loc : LocallyIntegrable
        (fun p : ℝ × ℝ ↦ trilinPhiPrime κ (travelingWave S U p.1 p.2)) volume :=
      locallyIntegrable_comp_homeomorph
        (locallyIntegrable_comp_snd (locallyIntegrable_trilinPhiPrime_comp hκ hU.continuous))
        (movShearHomeo S).symm hmp_symm
    refine ⟨hu_cont.locallyIntegrable, hΦ_loc, fun φ hφ hcs ↦ ?_⟩
    obtain ⟨hψ_cd, hψ_cs, hL, hR⟩ := movingFrame_integral_reduction hκ hU.continuous hφ hcs
    rw [travelingWave_def]; exact (hL.trans (hTW.2 _ hψ_cd hψ_cs)).trans hR.symm

/-! ### Sharp-interface free boundary model and piecewise-affine initial data -/

/-- Junk-free spatial jump predicate $\llbracket f \rrbracket_{x = x_0} = j$: both one-sided limits
$\lim_{x \nearrow x_0} f(x) = l_L$ and $\lim_{x \searrow x_0} f(x) = l_R$ exist in $\mathbb{R}$ and
satisfy $l_R - l_L = j$. -/
def HasSpatialJump (f : ℝ → ℝ) (x₀ j : ℝ) : Prop :=
  ∃ lL lR : ℝ, Tendsto f (nhdsWithin x₀ (Set.Iio x₀)) (nhds lL) ∧
    Tendsto f (nhdsWithin x₀ (Set.Ioi x₀)) (nhds lR) ∧ lR - lL = j

lemma hasSpatialJump_def (f : ℝ → ℝ) (x₀ j : ℝ) : HasSpatialJump f x₀ j =
    (∃ lL lR : ℝ, Tendsto f (nhdsWithin x₀ (Set.Iio x₀)) (nhds lL) ∧
      Tendsto f (nhdsWithin x₀ (Set.Ioi x₀)) (nhds lR) ∧ lR - lL = j) := rfl

@[simp, grind =] lemma hasSpatialJump_iff {f : ℝ → ℝ} {x₀ j : ℝ} : HasSpatialJump f x₀ j ↔
    ∃ lL lR : ℝ, Tendsto f (nhdsWithin x₀ (Set.Iio x₀)) (nhds lL) ∧
      Tendsto f (nhdsWithin x₀ (Set.Ioi x₀)) (nhds lR) ∧ lR - lL = j := Iff.rfl

/-- Uniqueness of the spatial jump of $f$ at $x_0$. -/
theorem HasSpatialJump.unique {f : ℝ → ℝ} {x₀ j₁ j₂ : ℝ}
    (h₁ : HasSpatialJump f x₀ j₁) (h₂ : HasSpatialJump f x₀ j₂) : j₁ = j₂ := by
  obtain ⟨lL₁, lR₁, hL₁, hR₁, rfl⟩ := h₁; obtain ⟨lL₂, lR₂, hL₂, hR₂, rfl⟩ := h₂
  rw [tendsto_nhds_unique hL₁ hL₂, tendsto_nhds_unique hR₁ hR₂]

/-- Every function continuous at $x_0$ has spatial jump $0$ at $x_0$. -/
theorem hasSpatialJump_of_continuousAt {f : ℝ → ℝ} {x₀ : ℝ} (hf : ContinuousAt f x₀) :
    HasSpatialJump f x₀ 0 :=
  ⟨f x₀, f x₀, hf.tendsto.mono_left nhdsWithin_le_nhds,
    hf.tendsto.mono_left nhdsWithin_le_nhds, sub_self _⟩

/-- Linearity of `HasSpatialJump` under pointwise addition. -/
theorem HasSpatialJump.add {f g : ℝ → ℝ} {x₀ jf jg : ℝ}
    (hf : HasSpatialJump f x₀ jf) (hg : HasSpatialJump g x₀ jg) :
    HasSpatialJump (fun x ↦ f x + g x) x₀ (jf + jg) := by
  obtain ⟨lLf, lRf, hLf, hRf, rfl⟩ := hf; obtain ⟨lLg, lRg, hLg, hRg, rfl⟩ := hg
  exact ⟨lLf + lLg, lRf + lRg, hLf.add hLg, hRf.add hRg, by ring⟩

/-- Linearity of `HasSpatialJump` under pointwise subtraction. -/
theorem HasSpatialJump.sub {f g : ℝ → ℝ} {x₀ jf jg : ℝ}
    (hf : HasSpatialJump f x₀ jf) (hg : HasSpatialJump g x₀ jg) :
    HasSpatialJump (fun x ↦ f x - g x) x₀ (jf - jg) := by
  obtain ⟨lLf, lRf, hLf, hRf, rfl⟩ := hf; obtain ⟨lLg, lRg, hLg, hRg, rfl⟩ := hg
  exact ⟨lLf - lLg, lRf - lRg, hLf.sub hLg, hRf.sub hRg, by ring⟩

/-- Linearity of `HasSpatialJump` under pointwise negation. -/
theorem HasSpatialJump.neg {f : ℝ → ℝ} {x₀ j : ℝ} (hf : HasSpatialJump f x₀ j) :
    HasSpatialJump (fun x ↦ -f x) x₀ (-j) := by
  obtain ⟨lL, lR, hL, hR, rfl⟩ := hf; exact ⟨-lL, -lR, hL.neg, hR.neg, by ring⟩

/-- Linearity of `HasSpatialJump` under left scalar multiplication. -/
theorem HasSpatialJump.const_mul {f : ℝ → ℝ} {x₀ j : ℝ} (c : ℝ) (hf : HasSpatialJump f x₀ j) :
    HasSpatialJump (fun x ↦ c * f x) x₀ (c * j) := by
  obtain ⟨lL, lR, hL, hR, rfl⟩ := hf
  exact ⟨c * lL, c * lR, hL.const_mul c, hR.const_mul c, by ring⟩

private lemma tendsto_neg_nhdsWithin_Iio (x₀ : ℝ) :
    Tendsto Neg.neg (nhdsWithin (-x₀) (Set.Iio (-x₀))) (nhdsWithin x₀ (Set.Ioi x₀)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Neg.neg
    (by simpa using (continuous_neg.tendsto (-x₀)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun x (hx : x < -x₀) ↦ show x₀ < -x by linarith)

private lemma tendsto_neg_nhdsWithin_Ioi (x₀ : ℝ) :
    Tendsto Neg.neg (nhdsWithin (-x₀) (Set.Ioi (-x₀))) (nhdsWithin x₀ (Set.Iio x₀)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Neg.neg
    (by simpa using (continuous_neg.tendsto (-x₀)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun x (hx : -x₀ < x) ↦ show -x < x₀ by linarith)

/-- Spatial reflection flips both the jump location and the jump sign:
$\llbracket x \mapsto f(-x) \rrbracket_{x = -x_0} = -\llbracket f \rrbracket_{x = x_0}$. -/
theorem HasSpatialJump.comp_neg {f : ℝ → ℝ} {x₀ j : ℝ} (hf : HasSpatialJump f x₀ j) :
    HasSpatialJump (fun x ↦ f (-x)) (-x₀) (-j) := by
  obtain ⟨lL, lR, hL, hR, rfl⟩ := hf
  exact ⟨lR, lL, hR.comp (tendsto_neg_nhdsWithin_Iio x₀),
    hL.comp (tendsto_neg_nhdsWithin_Ioi x₀), by ring⟩

/-- Sharp single-interface condition: $u(t, x) < -\kappa$ for $x < \xi(t)$ and $u(t, x) > \kappa$
for $x > \xi(t)$. -/
def IsSharpSingleInterface (κ : ℝ) (ξ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ t x, x < ξ t → u t x < -κ) ∧ (∀ t x, ξ t < x → κ < u t x)

lemma isSharpSingleInterface_def (κ : ℝ) (ξ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsSharpSingleInterface κ ξ u =
      ((∀ t x, x < ξ t → u t x < -κ) ∧ (∀ t x, ξ t < x → κ < u t x)) := rfl

@[simp, grind =] lemma isSharpSingleInterface_iff {κ : ℝ} {ξ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsSharpSingleInterface κ ξ u ↔
      (∀ t x, x < ξ t → u t x < -κ) ∧ (∀ t x, ξ t < x → κ < u t x) := Iff.rfl

/-- Outside $x = \xi(t)$ (for $\kappa > 0$), a sharp single-interface state simplifies the
trilinear constitutive law to $\Phi'(u(t, x)) = u(t, x) - \mathrm{sgn}(x - \xi(t))$. -/
theorem trilinPhiPrime_eq_sub_sign_of_isSharpSingleInterface {κ : ℝ} (hκ : 0 < κ)
    {ξ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : IsSharpSingleInterface κ ξ u) {t x : ℝ} (hx : x ≠ ξ t) :
    trilinPhiPrime κ (u t x) = u t x - Real.sign (x - ξ t) := by
  rcases lt_trichotomy x (ξ t) with hlt | heq | hgt
  · rw [trilinPhiPrime_of_le_neg hκ (hu.1 t x hlt).le, Real.sign_of_neg (sub_neg.mpr hlt)]; ring
  · exact absurd heq hx
  · rw [trilinPhiPrime_of_le hκ (hu.2 t x hgt).le, Real.sign_of_pos (sub_pos.mpr hgt)]

/-- Classical bulk diffusion equation $\partial_t u(t, x) = \partial_x^2 \Phi'(u(t, x))$ outside
$x = \xi(t)$. -/
def IsBulkDiffusionSol (κ : ℝ) (ξ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t x, x ≠ ξ t → DifferentiableAt ℝ (fun s ↦ u s x) t ∧
    ContDiffAt ℝ 2 (fun y ↦ trilinPhiPrime κ (u t y)) x ∧
    deriv (fun s ↦ u s x) t = iteratedDeriv 2 (fun y ↦ trilinPhiPrime κ (u t y)) x

lemma isBulkDiffusionSol_def (κ : ℝ) (ξ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsBulkDiffusionSol κ ξ u = (∀ t x, x ≠ ξ t → DifferentiableAt ℝ (fun s ↦ u s x) t ∧
      ContDiffAt ℝ 2 (fun y ↦ trilinPhiPrime κ (u t y)) x ∧
      deriv (fun s ↦ u s x) t = iteratedDeriv 2 (fun y ↦ trilinPhiPrime κ (u t y)) x) := rfl

@[simp, grind =] lemma isBulkDiffusionSol_iff {κ : ℝ} {ξ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsBulkDiffusionSol κ ξ u ↔ ∀ t x, x ≠ ξ t → DifferentiableAt ℝ (fun s ↦ u s x) t ∧
      ContDiffAt ℝ 2 (fun y ↦ trilinPhiPrime κ (u t y)) x ∧
      deriv (fun s ↦ u s x) t = iteratedDeriv 2 (fun y ↦ trilinPhiPrime κ (u t y)) x := Iff.rfl

/-- Stefan free-boundary condition at $x = \xi(t)$: $\llbracket p(t, \cdot) \rrbracket = 0$,
$\llbracket u(t, \cdot) \rrbracket = 2$, and $2 \dot{\xi}(t) + \llbracket \partial_x p(t, \cdot)
\rrbracket = 0$ where $p = \Phi'(u)$ is differentiable on a punctured neighborhood of $\xi(t)$. -/
def SatisfiesStefanCondition (κ : ℝ) (ξ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t, DifferentiableAt ℝ ξ t ∧
    (∀ᶠ x in nhdsWithin (ξ t) {ξ t}ᶜ, DifferentiableAt ℝ (fun y ↦ trilinPhiPrime κ (u t y)) x) ∧
    HasSpatialJump (fun x ↦ trilinPhiPrime κ (u t x)) (ξ t) 0 ∧
    HasSpatialJump (u t) (ξ t) 2 ∧ ∃ jpx : ℝ,
      HasSpatialJump (deriv (fun x ↦ trilinPhiPrime κ (u t x))) (ξ t) jpx ∧ 2 * deriv ξ t + jpx = 0

lemma satisfiesStefanCondition_def (κ : ℝ) (ξ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    SatisfiesStefanCondition κ ξ u = (∀ t, DifferentiableAt ℝ ξ t ∧
      (∀ᶠ x in nhdsWithin (ξ t) {ξ t}ᶜ, DifferentiableAt ℝ (fun y ↦ trilinPhiPrime κ (u t y)) x) ∧
      HasSpatialJump (fun x ↦ trilinPhiPrime κ (u t x)) (ξ t) 0 ∧ HasSpatialJump (u t) (ξ t) 2 ∧
      ∃ jpx : ℝ, HasSpatialJump (deriv (fun x ↦ trilinPhiPrime κ (u t x))) (ξ t) jpx ∧
        2 * deriv ξ t + jpx = 0) := rfl

@[simp, grind =] lemma satisfiesStefanCondition_iff {κ : ℝ} {ξ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    SatisfiesStefanCondition κ ξ u ↔ ∀ t, DifferentiableAt ℝ ξ t ∧
      (∀ᶠ x in nhdsWithin (ξ t) {ξ t}ᶜ, DifferentiableAt ℝ (fun y ↦ trilinPhiPrime κ (u t y)) x) ∧
      HasSpatialJump (fun x ↦ trilinPhiPrime κ (u t x)) (ξ t) 0 ∧ HasSpatialJump (u t) (ξ t) 2 ∧
      ∃ jpx : ℝ, HasSpatialJump (deriv (fun x ↦ trilinPhiPrime κ (u t x))) (ξ t) jpx ∧
        2 * deriv ξ t + jpx = 0 := Iff.rfl

/-- Hysteretic flow rule coupling the common interface value $p(t, \xi(t))$ of $p = \Phi'(u)$ to
the propagation speed $\dot{\xi}(t)$ across left-moving, right-moving, and standing regimes. -/
def SatisfiesHystereticFlowRule (κ : ℝ) (ξ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t, DifferentiableAt ℝ ξ t ∧ ∃ pInt : ℝ,
    Tendsto (fun x ↦ trilinPhiPrime κ (u t x)) (nhdsWithin (ξ t) (Set.Iio (ξ t))) (nhds pInt) ∧
      Tendsto (fun x ↦ trilinPhiPrime κ (u t x)) (nhdsWithin (ξ t) (Set.Ioi (ξ t))) (nhds pInt) ∧
      (deriv ξ t < 0 → pInt = 1 - κ) ∧ (0 < deriv ξ t → pInt = -1 + κ) ∧
      (pInt ∈ Set.Ioo (-1 + κ) (1 - κ) → deriv ξ t = 0)

lemma satisfiesHystereticFlowRule_def (κ : ℝ) (ξ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    SatisfiesHystereticFlowRule κ ξ u = (∀ t, DifferentiableAt ℝ ξ t ∧ ∃ pInt : ℝ,
      Tendsto (fun x ↦ trilinPhiPrime κ (u t x)) (nhdsWithin (ξ t) (Set.Iio (ξ t))) (nhds pInt) ∧
      Tendsto (fun x ↦ trilinPhiPrime κ (u t x)) (nhdsWithin (ξ t) (Set.Ioi (ξ t))) (nhds pInt) ∧
      (deriv ξ t < 0 → pInt = 1 - κ) ∧ (0 < deriv ξ t → pInt = -1 + κ) ∧
      (pInt ∈ Set.Ioo (-1 + κ) (1 - κ) → deriv ξ t = 0)) := rfl

@[simp, grind =] lemma satisfiesHystereticFlowRule_iff {κ : ℝ} {ξ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    SatisfiesHystereticFlowRule κ ξ u ↔ ∀ t, DifferentiableAt ℝ ξ t ∧ ∃ pInt : ℝ,
      Tendsto (fun x ↦ trilinPhiPrime κ (u t x)) (nhdsWithin (ξ t) (Set.Iio (ξ t))) (nhds pInt) ∧
      Tendsto (fun x ↦ trilinPhiPrime κ (u t x)) (nhdsWithin (ξ t) (Set.Ioi (ξ t))) (nhds pInt) ∧
      (deriv ξ t < 0 → pInt = 1 - κ) ∧ (0 < deriv ξ t → pInt = -1 + κ) ∧
      (pInt ∈ Set.Ioo (-1 + κ) (1 - κ) → deriv ξ t = 0) := Iff.rfl

/-- Full sharp-interface free-boundary solution predicate combining `IsSharpSingleInterface`,
`IsBulkDiffusionSol`, `SatisfiesStefanCondition`, and `SatisfiesHystereticFlowRule`. -/
def IsHystereticSharpInterfaceSol (κ : ℝ) (ξ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  IsSharpSingleInterface κ ξ u ∧ IsBulkDiffusionSol κ ξ u ∧
    SatisfiesStefanCondition κ ξ u ∧ SatisfiesHystereticFlowRule κ ξ u

lemma isHystereticSharpInterfaceSol_def (κ : ℝ) (ξ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsHystereticSharpInterfaceSol κ ξ u = (IsSharpSingleInterface κ ξ u ∧
      IsBulkDiffusionSol κ ξ u ∧ SatisfiesStefanCondition κ ξ u ∧
      SatisfiesHystereticFlowRule κ ξ u) := rfl

@[simp, grind =] lemma isHystereticSharpInterfaceSol_iff {κ : ℝ} {ξ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsHystereticSharpInterfaceSol κ ξ u ↔ IsSharpSingleInterface κ ξ u ∧
      IsBulkDiffusionSol κ ξ u ∧ SatisfiesStefanCondition κ ξ u ∧
      SatisfiesHystereticFlowRule κ ξ u := Iff.rfl

/-- Combined space-and-value reflection symmetry $(\xi, u) \mapsto (-\xi, (t, x) \mapsto
-u(t, -x))$ of the hysteretic sharp-interface free boundary problem. -/
theorem IsHystereticSharpInterfaceSol.reflectBoth {κ : ℝ} {ξ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsHystereticSharpInterfaceSol κ ξ u) :
    IsHystereticSharpInterfaceSol κ (fun t ↦ -ξ t) (fun t x ↦ -u t (-x)) := by
  obtain ⟨hSI, hBD, hSC, hFR⟩ := h
  have hp_eq : ∀ t, (fun y ↦ trilinPhiPrime κ (-u t (-y))) =
      fun y ↦ -trilinPhiPrime κ (u t (-y)) :=
    fun t ↦ funext fun y ↦ trilinPhiPrime_neg κ (u t (-y))
  have hp_neg : ∀ t, (fun y ↦ trilinPhiPrime κ (-u t (-y))) =
      -(fun y ↦ trilinPhiPrime κ (u t (-y))) := hp_eq
  have hdξ : ∀ t, deriv (fun s ↦ -ξ s) t = -deriv ξ t := fun _ ↦ deriv.neg
  refine ⟨⟨fun t x hx ↦ by linarith [hSI.2 t (-x) (by linarith)],
      fun t x hx ↦ by linarith [hSI.1 t (-x) (by linarith)]⟩,
    fun t x hx ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨hdt, hcd, hpde⟩ := hBD t (-x) (fun heq ↦ hx (by linarith))
    refine ⟨hdt.neg, by rw [hp_neg t]; exact (hcd.comp x contDiffAt_id.neg).neg, ?_⟩
    change deriv (-(fun s ↦ u s (-x))) t = _
    rw [deriv.neg, hpde, hp_neg t,
      iteratedDeriv_neg 2 (fun y ↦ trilinPhiPrime κ (u t (-y))) x,
      iteratedDeriv_two_comp_neg (fun y ↦ trilinPhiPrime κ (u t y)) x]
  · obtain ⟨hξ, _, hjp, hju, jpx, hjpx, hbal⟩ := hSC t
    have hdp_diff : ∀ᶠ x in nhdsWithin (-ξ t) {-ξ t}ᶜ,
        DifferentiableAt ℝ (fun y ↦ trilinPhiPrime κ (-u t (-y))) x := by
      filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ -ξ t)
      rw [hp_neg t]
      exact (((hBD t (-x) (fun heq ↦ hx (by linarith))).2.1.differentiableAt
        (by simp)).comp x differentiableAt_id.neg).neg
    have hdp_eq : deriv (fun x ↦ trilinPhiPrime κ (-u t (-x))) =
        fun x ↦ deriv (fun y ↦ trilinPhiPrime κ (u t y)) (-x) := funext fun x ↦ by
      rw [hp_neg t, deriv.neg, deriv_comp_neg (fun y ↦ trilinPhiPrime κ (u t y)) x, neg_neg]
    refine ⟨hξ.neg, hdp_diff, ?_, by simpa using hju.comp_neg.neg, -jpx,
      hdp_eq ▸ hjpx.comp_neg, by rw [hdξ t]; linarith⟩
    rw [hp_eq t]; simpa using hjp.comp_neg.neg
  · obtain ⟨hξ, pInt, hL, hR, hleft, hright, hstand⟩ := hFR t
    refine ⟨hξ.neg, -pInt, ?_, ?_,
      fun hlt ↦ by rw [hdξ t] at hlt; linarith [hright (by linarith)],
      fun hgt ↦ by rw [hdξ t] at hgt; linarith [hleft (by linarith)],
      fun hmem ↦ by rw [hdξ t, hstand ⟨by linarith [hmem.2], by linarith [hmem.1]⟩, neg_zero]⟩
    · rw [hp_eq t]; exact (hR.comp (tendsto_neg_nhdsWithin_Iio (ξ t))).neg
    · rw [hp_eq t]; exact (hL.comp (tendsto_neg_nhdsWithin_Ioi (ξ t))).neg

/-- Piecewise-affine single-interface initial datum $u_{\mathrm{ini}}(x)$, equal to
$-1 + \alpha + \beta_- x$ for $x < 0$, $1 + \alpha + \beta_+ x$ for $x > 0$, and $0$ at $x = 0$. -/
noncomputable def piecewiseAffineIni (α βMinus βPlus x : ℝ) : ℝ :=
  if x < 0 then -1 + α + βMinus * x else if 0 < x then 1 + α + βPlus * x else 0

lemma piecewiseAffineIni_def (α βMinus βPlus x : ℝ) : piecewiseAffineIni α βMinus βPlus x =
    if x < 0 then -1 + α + βMinus * x else if 0 < x then 1 + α + βPlus * x else 0 := rfl

@[simp, grind =] lemma piecewiseAffineIni_zero (α βMinus βPlus : ℝ) :
    piecewiseAffineIni α βMinus βPlus 0 = 0 := by simp [piecewiseAffineIni]

lemma piecewiseAffineIni_of_neg {α βMinus βPlus x : ℝ} (hx : x < 0) :
    piecewiseAffineIni α βMinus βPlus x = -1 + α + βMinus * x := by simp [piecewiseAffineIni, hx]

lemma piecewiseAffineIni_of_pos {α βMinus βPlus x : ℝ} (hx : 0 < x) :
    piecewiseAffineIni α βMinus βPlus x = 1 + α + βPlus * x := by
  simp [piecewiseAffineIni, not_lt.mpr hx.le, hx]

/-- `piecewiseAffineIni` always has spatial jump $+2$ across $x = 0$. -/
theorem hasSpatialJump_piecewiseAffineIni (α βMinus βPlus : ℝ) :
    HasSpatialJump (piecewiseAffineIni α βMinus βPlus) 0 2 := by
  refine ⟨-1 + α, 1 + α, ?_, ?_, by ring⟩
  · have hc : Continuous (fun x : ℝ ↦ -1 + α + βMinus * x) :=
      (continuous_const : Continuous fun _ : ℝ ↦ -1 + α).add
        ((continuous_const : Continuous fun _ : ℝ ↦ βMinus).mul continuous_id)
    have hlim : Tendsto (fun x : ℝ ↦ -1 + α + βMinus * x) (nhdsWithin 0 (Set.Iio 0))
        (nhds (-1 + α)) := by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact hlim.congr'
      (eventually_nhdsWithin_of_forall fun _ hx ↦ (piecewiseAffineIni_of_neg hx).symm)
  · have hc : Continuous (fun x : ℝ ↦ 1 + α + βPlus * x) :=
      (continuous_const : Continuous fun _ : ℝ ↦ 1 + α).add
        ((continuous_const : Continuous fun _ : ℝ ↦ βPlus).mul continuous_id)
    have hlim : Tendsto (fun x : ℝ ↦ 1 + α + βPlus * x) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (1 + α)) := by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact hlim.congr'
      (eventually_nhdsWithin_of_forall fun _ hx ↦ (piecewiseAffineIni_of_pos hx).symm)

/-- For $\alpha \in (-1 + \kappa, 1 - \kappa)$ and $0 < \beta_- < \beta_+$, `piecewiseAffineIni`
lies strictly below $-\kappa$ on $(-\infty, 0)$, strictly above $\kappa$ on $(0, \infty)$, and has
spatial jump $+2$ at $x = 0$. -/
theorem piecewiseAffineIni_initial_conditions {κ α βMinus βPlus : ℝ}
    (hα : α ∈ Set.Ioo (-1 + κ) (1 - κ)) (hβM : 0 < βMinus) (hβ : βMinus < βPlus) :
    (∀ x < 0, piecewiseAffineIni α βMinus βPlus x < -κ) ∧
      (∀ x > 0, κ < piecewiseAffineIni α βMinus βPlus x) ∧
      HasSpatialJump (piecewiseAffineIni α βMinus βPlus) 0 2 :=
  ⟨fun x hx ↦ by rw [piecewiseAffineIni_of_neg hx]; linarith [mul_neg_of_pos_of_neg hβM hx, hα.2],
    fun x hx ↦ by
      rw [piecewiseAffineIni_of_pos hx]; linarith [mul_pos (hβM.trans hβ) hx, hα.1],
    hasSpatialJump_piecewiseAffineIni α βMinus βPlus⟩

/-- Spatial derivative jump $\llbracket \partial_x u_{\mathrm{ini}} \rrbracket_{x = 0} =
\beta_+ - \beta_-$ of `piecewiseAffineIni` across $x = 0$. -/
theorem hasSpatialJump_deriv_piecewiseAffineIni (α βMinus βPlus : ℝ) :
    HasSpatialJump (deriv (piecewiseAffineIni α βMinus βPlus)) 0 (βPlus - βMinus) := by
  refine ⟨βMinus, βPlus, ?_, ?_, rfl⟩
  · refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x (hx : x < 0) ↦ ?_)
    have hev : piecewiseAffineIni α βMinus βPlus =ᶠ[𝓝 x] fun y ↦ -1 + α + βMinus * y := by
      filter_upwards [isOpen_Iio.mem_nhds hx] with y hy using piecewiseAffineIni_of_neg hy
    have hd : HasDerivAt (fun y : ℝ ↦ -1 + α + βMinus * y) βMinus x :=
      (((hasDerivAt_id' x).const_mul βMinus).const_add (-1 + α)).congr_deriv (mul_one βMinus)
    exact (hd.congr_of_eventuallyEq hev).deriv.symm
  · refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ ?_)
    have hev : piecewiseAffineIni α βMinus βPlus =ᶠ[𝓝 x] fun y ↦ 1 + α + βPlus * y := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy using piecewiseAffineIni_of_pos hy
    have hd : HasDerivAt (fun y : ℝ ↦ 1 + α + βPlus * y) βPlus x :=
      (((hasDerivAt_id' x).const_mul βPlus).const_add (1 + α)).congr_deriv (mul_one βPlus)
    exact (hd.congr_of_eventuallyEq hev).deriv.symm

end Papers.arxiv_2311_11573
