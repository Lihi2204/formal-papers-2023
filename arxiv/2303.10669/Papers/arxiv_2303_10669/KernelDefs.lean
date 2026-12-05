module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ravshan Ashurov and Oqila Mukhiddinova, "Inverse problem of determining the order of the
fractional derivative in the Rayleigh-Stokes equation", arXiv:2303.10669 (v1),
https://arxiv.org/abs/2303.10669. Original paper copyright (c) 2023 Ravshan Ashurov and Oqila
Mukhiddinova, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Propagator Kernel and Auxiliary Estimates for the Fractional Rayleigh-Stokes Problem

This module formalizes the Laplace-integral propagator kernel $B_\alpha(\lambda, t)$ of the
one-dimensional fractional Rayleigh-Stokes mode equation, its rescaled representation under the
change of variables $\xi = r t_0$, Gamma-tail asymptotic bounds, the two-branch cutoff constant
condition, and the short-range and tail kernel estimates needed to analyze $\partial_\alpha
B_\alpha(\lambda, t_0)$ for large observation times $t_0$.

## Main declarations

* `spectralDensity`: the spectral density $b_\alpha(\lambda, r)$ in the Laplace
  integral representation of the mode propagator.
* `propagator`: the mode propagator $B_\alpha(\lambda, t) = \int_0^\infty e^{-r t}
  b_\alpha(\lambda, r)\,dr$.
* `rescaledNum`, `rescaledShift`, `rescaledDensity`:
  the rescaled components $g(\xi, \alpha)$, $f(\xi, t_0, \alpha)$, and $b_{\alpha,1}(\lambda, t_0,
  \xi)$ under $\xi = r t_0$.
* `principalNumer`: the numerator $F(\xi, t_0, \alpha)$ governing the logarithmic
  principal part of $\partial_\alpha B_\alpha(\lambda, t_0)$.
* `integrableOn_exp_neg_mul_spectralDensity` and
  `integrableOn_exp_neg_mul_rescaledDensity`: Bochner integrability of the
  propagator and rescaled propagator integrands on $(0, \infty)$.
* `propagator_eq_inv_mul_integral` and
  `propagator_eq_rpow_mul_integral`: the rescaled integral identities for
  $B_\alpha(\lambda, t_0)$.
* `IsCutoffConst` and `cutoffConst`: the two-branch cutoff constant
  relation and a canonical witness uniform on $[\alpha_0, 1)$.
* `rescaledShift_ge`, `rescaledShift_le`,
  `principalNumer_le`, `rescaledDensity_ge`,
  `rescaledDensity_le`, `rescaledDensity_le_of_gt`,
  `abs_principalNumer_le_of_gt`: short-range ($\xi \le c_0 t_0$) and tail
  ($\xi > c_0 t_0$) kernel bounds.

## Source correspondence

Formalizes definitions and auxiliary estimates from Sections 3 and 4 of `arXiv:2303.10669v1`:
* Equation `\label{BInt}`: `spectralDensity`, `propagator`,
  `integrableOn_exp_neg_mul_spectralDensity`.
* Equation `\label{BIntNew}`: `rescaledNum`, `rescaledShift`,
  `rescaledDensity`, `one_div_mul_spectralDensity_eq`,
  `propagator_eq_inv_mul_integral`,
  `propagator_eq_rpow_mul_integral`.
* Equation `\label{Gamma}`: `gamma_add_one_eq_integral`.
* Lemma `\label{gamma}`: `integrableOn_exp_neg_mul_rpow`,
  `exists_integral_exp_neg_mul_rpow_le`,
  `isBigO_integral_exp_neg_mul_rpow`.
* Equation `\label{c0}`: `IsCutoffConst`, `cutoffConst`,
  `isCutoffConst_cutoffConst`.
* Lemma `\label{festimate}`: `rescaledShift_ge`, `rescaledShift_le`.
* Lemma `\label{Festimate}`: `principalNumer_eq_sq_sub_sq`,
  `principalNumer_le`, `exists_principalNumer_gt_neg_three_fourths`.
* Equation `\label{fg}` and Lemma `\label{b0estimate}`: `rescaledDenom_ge`,
  `rescaledDenom_le`, `rescaledDensity_ge`,
  `rescaledDensity_le`.
* Lemma `\label{binftyestimate}`: `rescaledDensity_le_inv_rpow`,
  `rescaledDensity_le_of_gt`.
* Lemma `\label{Finftyestimate}`: `abs_principalNumer_le_of_gt`,
  `abs_principalNumer_le_of_one_le_cutoff`,
  `exists_abs_principalNumer_gt_two_mul_gamma_add_one_sq`.

## Formalization Notes

Two numerical constants in Section 4 of `arXiv:2303.10669v1` require adjustment under the paper's
standing assumptions (neither affects the qualitative sign or asymptotic order in Section 5):
* In `\label{Festimate}`, writing $F = (\lambda\gamma\xi^\alpha + \lambda t_0^\alpha -
  \xi t_0^{\alpha-1})(\lambda\gamma\xi^\alpha + \xi t_0^{\alpha-1} - \lambda t_0^\alpha)$ pairs a
  positive first factor bounded below by $\frac{1}{2}\lambda t_0^\alpha$ with a negative second
  factor bounded above by $-\frac{1}{2}\lambda t_0^\alpha$. Using the upper bound $\frac{3}{2}$ on
  the positive factor reverses the inequality; the sharp uniform upper bound is
  $-\frac{1}{4}\lambda^2 t_0^{2\alpha}$ (`principalNumer_le`), while
  `exists_principalNumer_gt_neg_three_fourths` exhibits admissible parameters where
  $F(\xi, t_0, \alpha) > -\frac{3}{4}\lambda^2 t_0^{2\alpha}$.
* In `\label{Finftyestimate}`, in the second branch of `\label{c0}` where $c_0 < 1$, the estimate
  $\lambda t_0^\alpha < \lambda c_0^{-\alpha}\xi^\alpha$ for $\xi > c_0 t_0$ introduces the factor
  $c_0^{-\alpha} > 1$. Replacing $(\gamma + 1)^2$ by $(\gamma + \max(1, c_0^{-\alpha}))^2$ yields a
  valid bound across both branches (`abs_principalNumer_le_of_gt`), specializing to
  $(\gamma + 1)^2$ whenever $1 \le c_0$ (`abs_principalNumer_le_of_one_le_cutoff`),
  while `exists_abs_principalNumer_gt_two_mul_gamma_add_one_sq` shows that
  $2(\gamma + 1)^2(\lambda^2\xi^{2\alpha} + \xi^2)$ can be exceeded when $c_0 < 1$.
-/

@[expose] public section

open MeasureTheory Filter Set Asymptotics
open scoped Topology

namespace Papers.arxiv_2303_10669

/-! ### Propagator and rescaled kernel definitions -/

/-- Spectral density $b_\alpha(\lambda, r)$ in the Laplace integral representation of the
fractional Rayleigh-Stokes mode propagator. -/
noncomputable def spectralDensity (γ α lam r : ℝ) : ℝ :=
  (γ / Real.pi) * (lam * r ^ α * Real.sin (α * Real.pi)) /
    ((-r + lam * γ * r ^ α * Real.cos (α * Real.pi) + lam) ^ 2 +
      (lam * γ * r ^ α * Real.sin (α * Real.pi)) ^ 2)

theorem spectralDensity_def (γ α lam r : ℝ) :
    spectralDensity γ α lam r =
      (γ / Real.pi) * (lam * r ^ α * Real.sin (α * Real.pi)) /
        ((-r + lam * γ * r ^ α * Real.cos (α * Real.pi) + lam) ^ 2 +
          (lam * γ * r ^ α * Real.sin (α * Real.pi)) ^ 2) :=
  rfl

/-- Mode propagator $B_\alpha(\lambda, t) = \int_0^\infty e^{-r t} b_\alpha(\lambda, r)\,dr$ for
the fractional Rayleigh-Stokes equation. -/
noncomputable def propagator (γ α lam t : ℝ) : ℝ :=
  ∫ r in Set.Ioi (0 : ℝ), Real.exp (-r * t) * spectralDensity γ α lam r

theorem propagator_def (γ α lam t : ℝ) :
    propagator γ α lam t =
      ∫ r in Set.Ioi (0 : ℝ), Real.exp (-r * t) * spectralDensity γ α lam r :=
  rfl

/-- Rescaled numerator component $g(\xi, \alpha) = \lambda \gamma \xi^\alpha \sin(\alpha \pi)$
obtained after the substitution $\xi = r t_0$. -/
noncomputable def rescaledNum (γ α lam ξ : ℝ) : ℝ :=
  lam * γ * ξ ^ α * Real.sin (α * Real.pi)

theorem rescaledNum_def (γ α lam ξ : ℝ) :
    rescaledNum γ α lam ξ = lam * γ * ξ ^ α * Real.sin (α * Real.pi) :=
  rfl

/-- Rescaled shift component $f(\xi, t_0, \alpha) = -\xi t_0^{\alpha - 1} + \lambda \gamma
\xi^\alpha \cos(\alpha \pi) + \lambda t_0^\alpha$ obtained after $\xi = r t_0$. -/
noncomputable def rescaledShift (γ α lam t₀ ξ : ℝ) : ℝ :=
  -ξ * t₀ ^ (α - 1) + lam * γ * ξ ^ α * Real.cos (α * Real.pi) + lam * t₀ ^ α

theorem rescaledShift_def (γ α lam t₀ ξ : ℝ) :
    rescaledShift γ α lam t₀ ξ =
      -ξ * t₀ ^ (α - 1) + lam * γ * ξ ^ α * Real.cos (α * Real.pi) + lam * t₀ ^ α :=
  rfl

/-- Rescaled spectral density $b_{\alpha, 1}(\lambda, t_0, \xi) = \frac{1}{\pi} \frac{g(\xi,
\alpha)}{f(\xi, t_0, \alpha)^2 + g(\xi, \alpha)^2}$. -/
noncomputable def rescaledDensity (γ α lam t₀ ξ : ℝ) : ℝ :=
  (1 / Real.pi) *
    (rescaledNum γ α lam ξ / (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2))

theorem rescaledDensity_def (γ α lam t₀ ξ : ℝ) :
    rescaledDensity γ α lam t₀ ξ =
      (1 / Real.pi) *
        (rescaledNum γ α lam ξ / (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2)) :=
  rfl

/-- Principal numerator $F(\xi, t_0, \alpha) = f^2 + g^2 - 2 f (-\xi t_0^{\alpha - 1} + \lambda
t_0^\alpha)$ governing the $\ln t_0$ terms of $\partial_\alpha B_\alpha(\lambda, t_0)$. -/
noncomputable def principalNumer (γ α lam t₀ ξ : ℝ) : ℝ :=
  rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2 -
    2 * rescaledShift γ α lam t₀ ξ * (-ξ * t₀ ^ (α - 1) + lam * t₀ ^ α)

theorem principalNumer_def (γ α lam t₀ ξ : ℝ) :
    principalNumer γ α lam t₀ ξ =
      rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2 -
        2 * rescaledShift γ α lam t₀ ξ * (-ξ * t₀ ^ (α - 1) + lam * t₀ ^ α) :=
  rfl

/-! ### Positivity, integrability, and rescaling identities -/

private lemma sin_mul_pi_pos {α : ℝ} (hα : α ∈ Set.Ioo 0 1) : 0 < Real.sin (α * Real.pi) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos hα.1 Real.pi_pos) (mul_lt_of_lt_one_left Real.pi_pos hα.2)

/-- For $\gamma > 0$, $\alpha \in (0, 1)$, $\lambda > 0$, and $r > 0$, the spectral density
$b_\alpha(\lambda, r)$ is strictly positive. -/
theorem spectralDensity_pos {γ α lam r : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1)
    (hlam : 0 < lam) (hr : 0 < r) :
    0 < spectralDensity γ α lam r := by
  have hsin : 0 < Real.sin (α * Real.pi) := sin_mul_pi_pos hα
  have hrα : 0 < r ^ α := Real.rpow_pos_of_pos hr α
  have hpi : 0 < Real.pi := Real.pi_pos
  have hterm : 0 < lam * γ * r ^ α * Real.sin (α * Real.pi) := by positivity
  rw [spectralDensity_def]
  positivity

/-- For $\gamma > 0$, $\alpha \in (0, 1)$, $\lambda > 0$, and $r \ge 0$, the spectral density
$b_\alpha(\lambda, r)$ is nonnegative. -/
theorem spectralDensity_nonneg {γ α lam r : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1)
    (hlam : 0 < lam) (hr : 0 ≤ r) :
    0 ≤ spectralDensity γ α lam r := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [spectralDensity_def, Real.zero_rpow hα.1.ne']
  · exact (spectralDensity_pos hγ hα hlam hr_pos).le

/-- For $\gamma > 0$, $\alpha \in (0, 1)$, $\lambda > 0$, and $\xi > 0$, the rescaled numerator
$g(\xi, \alpha)$ is strictly positive. -/
theorem rescaledNum_pos {γ α lam ξ : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1)
    (hlam : 0 < lam) (hξ : 0 < ξ) :
    0 < rescaledNum γ α lam ξ := by
  have hsin : 0 < Real.sin (α * Real.pi) := sin_mul_pi_pos hα
  have hξα : 0 < ξ ^ α := Real.rpow_pos_of_pos hξ α
  rw [rescaledNum_def]
  positivity

/-- Pointwise rescaling identity relating $b_\alpha(\lambda, \xi / t_0)$ and $b_{\alpha, 1}(\lambda,
t_0, \xi)$ for $t_0 > 0$ and $\xi \ge 0$. -/
theorem one_div_mul_spectralDensity_eq {γ α lam t₀ ξ : ℝ} (ht₀ : 0 < t₀) (hξ : 0 ≤ ξ) :
    (1 / t₀) * spectralDensity γ α lam ((1 / t₀) * ξ) =
      t₀ ^ (α - 1) * rescaledDensity γ α lam t₀ ξ := by
  have ht₀_ne : t₀ ≠ 0 := ht₀.ne'
  have hc_pos : 0 < t₀ ^ α := Real.rpow_pos_of_pos ht₀ α
  have hc_ne : t₀ ^ α ≠ 0 := hc_pos.ne'
  have hrpow_mul : ((1 / t₀) * ξ) ^ α = (t₀ ^ α)⁻¹ * ξ ^ α := by
    rw [Real.mul_rpow (one_div_nonneg.mpr ht₀.le) hξ, one_div, Real.inv_rpow ht₀.le]
  have hrpow_sub : t₀ ^ (α - 1) = t₀ ^ α * t₀⁻¹ := Real.rpow_sub_one ht₀_ne α
  have hshift : -((1 / t₀) * ξ) + lam * γ * ((1 / t₀) * ξ) ^ α * Real.cos (α * Real.pi) + lam =
      (t₀ ^ α)⁻¹ * rescaledShift γ α lam t₀ ξ := by
    rw [hrpow_mul, rescaledShift_def, hrpow_sub]; field_simp
  have hnum : lam * γ * ((1 / t₀) * ξ) ^ α * Real.sin (α * Real.pi) =
      (t₀ ^ α)⁻¹ * rescaledNum γ α lam ξ := by
    rw [hrpow_mul, rescaledNum_def]; ring
  have hnum' : lam * ((1 / t₀) * ξ) ^ α * Real.sin (α * Real.pi) =
      (t₀ ^ α)⁻¹ * (lam * ξ ^ α * Real.sin (α * Real.pi)) := by
    rw [hrpow_mul]; ring
  rw [spectralDensity_def, hshift, rescaledDensity_def, hrpow_sub, hnum', hnum, rescaledNum_def]
  set D := rescaledShift γ α lam t₀ ξ ^ 2 + (lam * γ * ξ ^ α * Real.sin (α * Real.pi)) ^ 2
  have hD : ((t₀ ^ α)⁻¹ * rescaledShift γ α lam t₀ ξ) ^ 2 +
      ((t₀ ^ α)⁻¹ * (lam * γ * ξ ^ α * Real.sin (α * Real.pi))) ^ 2 = ((t₀ ^ α)⁻¹) ^ 2 * D := by
    dsimp [D]; ring
  rw [hD]
  rcases eq_or_ne D 0 with hD0 | hD0
  · simp [hD0]
  · have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp

/-- For $\gamma > 0$, $\alpha \in (0, 1)$, $\lambda > 0$, $t_0 > 0$, and $\xi > 0$, the rescaled
density $b_{\alpha, 1}(\lambda, t_0, \xi)$ is strictly positive. -/
theorem rescaledDensity_pos {γ α lam t₀ ξ : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1)
    (hlam : 0 < lam) (ht₀ : 0 < t₀) (hξ : 0 < ξ) :
    0 < rescaledDensity γ α lam t₀ ξ := by
  have hscale := one_div_mul_spectralDensity_eq (γ := γ) (α := α) (lam := lam) ht₀ hξ.le
  have hlhs : 0 < (1 / t₀) * spectralDensity γ α lam ((1 / t₀) * ξ) :=
    mul_pos (one_div_pos.mpr ht₀)
      (spectralDensity_pos hγ hα hlam (mul_pos (one_div_pos.mpr ht₀) hξ))
  rw [hscale] at hlhs
  exact pos_of_mul_pos_right hlhs (Real.rpow_pos_of_pos ht₀ (α - 1)).le

/-- For $\gamma > 0$, $\alpha \in (0, 1)$, $\lambda > 0$, $t_0 > 0$, and $\xi \ge 0$, the rescaled
density $b_{\alpha, 1}(\lambda, t_0, \xi)$ is nonnegative. -/
theorem rescaledDensity_nonneg {γ α lam t₀ ξ : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1)
    (hlam : 0 < lam) (ht₀ : 0 < t₀) (hξ : 0 ≤ ξ) :
    0 ≤ rescaledDensity γ α lam t₀ ξ := by
  rcases hξ.eq_or_lt with rfl | hξ_pos
  · simp [rescaledDensity_def, rescaledNum_def, Real.zero_rpow hα.1.ne']
  · exact (rescaledDensity_pos hγ hα hlam ht₀ hξ_pos).le

private lemma spectralDensity_denom_pos_of_nonneg {γ α lam r : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo 0 1) (hlam : 0 < lam) (hr : 0 ≤ r) :
    0 < (-r + lam * γ * r ^ α * Real.cos (α * Real.pi) + lam) ^ 2 +
      (lam * γ * r ^ α * Real.sin (α * Real.pi)) ^ 2 := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [Real.zero_rpow hα.1.ne', sq_pos_of_pos hlam]
  · have hsin : 0 < Real.sin (α * Real.pi) := sin_mul_pi_pos hα
    have hrα : 0 < r ^ α := Real.rpow_pos_of_pos hr_pos α
    have hterm : 0 < lam * γ * r ^ α * Real.sin (α * Real.pi) := by positivity
    positivity

private lemma continuousOn_spectralDensity_Ici {γ α lam : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo 0 1) (hlam : 0 < lam) :
    ContinuousOn (spectralDensity γ α lam) (Set.Ici 0) := by
  have hrpow : Continuous (fun r : ℝ ↦ r ^ α) := Real.continuous_rpow_const hα.1.le
  have hnum : ContinuousOn (fun r : ℝ ↦ (γ / Real.pi) * (lam * r ^ α * Real.sin (α * Real.pi)))
      (Set.Ici 0) := by fun_prop
  have hden : ContinuousOn (fun r : ℝ ↦
      (-r + lam * γ * r ^ α * Real.cos (α * Real.pi) + lam) ^ 2 +
        (lam * γ * r ^ α * Real.sin (α * Real.pi)) ^ 2) (Set.Ici 0) := by fun_prop
  exact hnum.div hden fun r hr ↦ (spectralDensity_denom_pos_of_nonneg hγ hα hlam hr).ne'

/-- For $\gamma > 0$, $\alpha \in (0, 1)$, $\lambda > 0$, and $t \ge 0$, the propagator integrand
$r \mapsto e^{-r t} b_\alpha(\lambda, r)$ is Bochner integrable on $(0, \infty)$. -/
theorem integrableOn_exp_neg_mul_spectralDensity {γ α lam t : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo 0 1) (hlam : 0 < lam) (ht : 0 ≤ t) :
    IntegrableOn (fun r ↦ Real.exp (-r * t) * spectralDensity γ α lam r) (Set.Ioi (0 : ℝ)) := by
  let R : ℝ := max 1 (max (4 * lam) ((4 * lam * γ) ^ (1 - α)⁻¹))
  have hR_one : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_one
  have hcont : ContinuousOn (fun r ↦ Real.exp (-r * t) * spectralDensity γ α lam r)
      (Set.Ici 0) :=
    (Continuous.continuousOn (by fun_prop)).mul (continuousOn_spectralDensity_Ici hγ hα hlam)
  rw [← Set.Ioc_union_Ioi_eq_Ioi hR_pos.le, integrableOn_union]
  constructor
  · rw [← integrableOn_Icc_iff_integrableOn_Ioc]
    exact (hcont.mono Set.Icc_subset_Ici_self).integrableOn_Icc
  · let C₂ : ℝ := 4 * γ * lam * Real.sin (α * Real.pi) / Real.pi
    have hdom : IntegrableOn (fun r : ℝ ↦ C₂ * r ^ (α - 2)) (Set.Ioi R) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith [hα.2]) hR_pos).const_mul C₂
    refine hdom.mono' ((hcont.mono (Set.Ioi_subset_Ici hR_pos.le)).aestronglyMeasurable
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr_gt_R : R < r := Set.mem_Ioi.mp hr
    have hr_pos : 0 < r := hR_pos.trans hr_gt_R
    have hlam_bound : 4 * lam ≤ r :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hr_gt_R.le
    have hγ_bound : (4 * lam * γ) ^ (1 - α)⁻¹ ≤ r :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hr_gt_R.le
    have h1α_pos : 0 < 1 - α := sub_pos.mpr hα.2
    have h4lγ_pos : 0 < 4 * lam * γ := by positivity
    have hrpow_bound : 4 * lam * γ ≤ r ^ (1 - α) := by
      calc 4 * lam * γ
          = ((4 * lam * γ) ^ (1 - α)⁻¹) ^ (1 - α) := by
            rw [← Real.rpow_mul h4lγ_pos.le, inv_mul_cancel₀ h1α_pos.ne', Real.rpow_one]
        _ ≤ r ^ (1 - α) := Real.rpow_le_rpow (by positivity) hγ_bound h1α_pos.le
    have hterm_bound : 4 * (lam * γ * r ^ α) ≤ r := by
      have hrα_pos : 0 < r ^ α := Real.rpow_pos_of_pos hr_pos α
      calc 4 * (lam * γ * r ^ α)
          = (4 * lam * γ) * r ^ α := by ring
        _ ≤ r ^ (1 - α) * r ^ α := mul_le_mul_of_nonneg_right hrpow_bound hrα_pos.le
        _ = r := by rw [← Real.rpow_add hr_pos, sub_add_cancel, Real.rpow_one]
    have hcos_le : lam * γ * r ^ α * Real.cos (α * Real.pi) ≤ r / 4 := by
      have h1 : lam * γ * r ^ α * Real.cos (α * Real.pi) ≤ lam * γ * r ^ α * 1 :=
        mul_le_mul_of_nonneg_left (Real.cos_le_one _) (by positivity)
      linarith
    have hshift_le : -r + lam * γ * r ^ α * Real.cos (α * Real.pi) + lam ≤ -(r / 2) := by
      linarith
    have hden_ge :
        (r / 2) ^ 2 ≤ (-r + lam * γ * r ^ α * Real.cos (α * Real.pi) + lam) ^ 2 +
          (lam * γ * r ^ α * Real.sin (α * Real.pi)) ^ 2 := by
      have hsq : (r / 2) ^ 2 ≤ (-r + lam * γ * r ^ α * Real.cos (α * Real.pi) + lam) ^ 2 := by
        nlinarith
      linarith [sq_nonneg (lam * γ * r ^ α * Real.sin (α * Real.pi))]
    have hexp_le : Real.exp (-r * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have hnonneg : 0 ≤ Real.exp (-r * t) * spectralDensity γ α lam r :=
      mul_nonneg (Real.exp_pos _).le (spectralDensity_nonneg hγ hα hlam hr_pos.le)
    rw [Real.norm_of_nonneg hnonneg]
    have hsin : 0 < Real.sin (α * Real.pi) := sin_mul_pi_pos hα
    have hspec_le : spectralDensity γ α lam r ≤ C₂ * r ^ (α - 2) := by
      rw [spectralDensity_def]
      calc (γ / Real.pi) * (lam * r ^ α * Real.sin (α * Real.pi)) /
            ((-r + lam * γ * r ^ α * Real.cos (α * Real.pi) + lam) ^ 2 +
              (lam * γ * r ^ α * Real.sin (α * Real.pi)) ^ 2)
          ≤ (γ / Real.pi) * (lam * r ^ α * Real.sin (α * Real.pi)) / (r / 2) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
        _ = C₂ * (r ^ α / r ^ (2 : ℝ)) := by dsimp [C₂]; rw [Real.rpow_two]; field_simp; ring
        _ = C₂ * r ^ (α - 2) := by rw [← Real.rpow_sub hr_pos]
    calc Real.exp (-r * t) * spectralDensity γ α lam r
        ≤ 1 * (C₂ * r ^ (α - 2)) :=
          mul_le_mul hexp_le hspec_le (spectralDensity_nonneg hγ hα hlam hr_pos.le) zero_le_one
      _ = C₂ * r ^ (α - 2) := one_mul _

/-- For $\gamma > 0$, $\alpha \in (0, 1)$, $\lambda > 0$, and $t_0 > 0$, the rescaled integrand
$\xi \mapsto e^{-\xi} b_{\alpha, 1}(\lambda, t_0, \xi)$ is Bochner integrable on $(0, \infty)$. -/
theorem integrableOn_exp_neg_mul_rescaledDensity {γ α lam t₀ : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo 0 1) (hlam : 0 < lam) (ht₀ : 0 < t₀) :
    IntegrableOn (fun ξ ↦ Real.exp (-ξ) * rescaledDensity γ α lam t₀ ξ) (Set.Ioi (0 : ℝ)) := by
  have hint := integrableOn_exp_neg_mul_spectralDensity hγ hα hlam ht₀.le
  have hcomp : IntegrableOn
      (fun ξ ↦ Real.exp (-((1 / t₀) * ξ) * t₀) * spectralDensity γ α lam ((1 / t₀) * ξ))
      (Set.Ioi (0 : ℝ)) := by
    rw [integrableOn_Ioi_comp_mul_left_iff
      (fun r ↦ Real.exp (-r * t₀) * spectralDensity γ α lam r) 0 (one_div_pos.mpr ht₀), mul_zero]
    exact hint
  have hmul : IntegrableOn
      (fun ξ ↦ (t₀ ^ (α - 1))⁻¹ * ((1 / t₀) *
        (Real.exp (-((1 / t₀) * ξ) * t₀) * spectralDensity γ α lam ((1 / t₀) * ξ))))
      (Set.Ioi (0 : ℝ)) :=
    (hcomp.const_mul (1 / t₀)).const_mul (t₀ ^ (α - 1))⁻¹
  refine hmul.congr_fun (fun ξ hξ ↦ ?_) measurableSet_Ioi
  have hξ_pos : 0 < ξ := Set.mem_Ioi.mp hξ
  have ht₀_ne : t₀ ≠ 0 := ht₀.ne'
  have hrpow_ne : t₀ ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos ht₀ (α - 1)).ne'
  have hexp : -((1 / t₀) * ξ) * t₀ = -ξ := by field_simp
  have hscale := one_div_mul_spectralDensity_eq (γ := γ) (α := α) (lam := lam) ht₀ hξ_pos.le
  calc (t₀ ^ (α - 1))⁻¹ * ((1 / t₀) *
        (Real.exp (-((1 / t₀) * ξ) * t₀) * spectralDensity γ α lam ((1 / t₀) * ξ)))
      = Real.exp (-ξ) * ((t₀ ^ (α - 1))⁻¹ *
          ((1 / t₀) * spectralDensity γ α lam ((1 / t₀) * ξ))) := by
        rw [hexp]; ring
    _ = Real.exp (-ξ) * ((t₀ ^ (α - 1))⁻¹ * (t₀ ^ (α - 1) * rescaledDensity γ α lam t₀ ξ)) := by
        rw [hscale]
    _ = Real.exp (-ξ) * rescaledDensity γ α lam t₀ ξ := by
        rw [inv_mul_cancel_left₀ hrpow_ne]

/-- Change-of-variables representation $B_\alpha(\lambda, t_0) = \frac{1}{t_0} \int_0^\infty
e^{-\xi} b_\alpha(\lambda, \xi / t_0)\,d\xi$ for $\gamma > 0$, $\alpha \in (0, 1)$, $\lambda > 0$,
and $t_0 > 0$. -/
theorem propagator_eq_inv_mul_integral {γ α lam t₀ : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1)
    (hlam : 0 < lam) (ht₀ : 0 < t₀) :
    propagator γ α lam t₀ =
      (1 / t₀) *
        ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * spectralDensity γ α lam ((1 / t₀) * ξ) := by
  have hint := integrableOn_exp_neg_mul_spectralDensity hγ hα hlam ht₀.le
  have ht₀_inv : 0 < 1 / t₀ := one_div_pos.mpr ht₀
  have hcomp_int : IntegrableOn
      (fun ξ ↦ Real.exp (-((1 / t₀) * ξ) * t₀) * spectralDensity γ α lam ((1 / t₀) * ξ))
      (Set.Ioi (0 : ℝ)) := by
    rw [integrableOn_Ioi_comp_mul_left_iff
      (fun r ↦ Real.exp (-r * t₀) * spectralDensity γ α lam r) 0 ht₀_inv, mul_zero]
    exact hint
  have htend₁ := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have htend₂ : Tendsto
      (fun R : ℝ ↦ (1 / t₀) * ∫ ξ in (0 : ℝ)..R,
        Real.exp (-((1 / t₀) * ξ) * t₀) * spectralDensity γ α lam ((1 / t₀) * ξ))
      atTop
      (𝓝 ((1 / t₀) * ∫ ξ in Set.Ioi (0 : ℝ),
        Real.exp (-((1 / t₀) * ξ) * t₀) * spectralDensity γ α lam ((1 / t₀) * ξ))) := by
    simpa only [id_eq] using
      (intervalIntegral_tendsto_integral_Ioi 0 hcomp_int tendsto_id).const_mul (1 / t₀)
  have htend₁' : Tendsto
      (fun R : ℝ ↦ ∫ r in (0 : ℝ)..(1 / t₀) * R,
        Real.exp (-r * t₀) * spectralDensity γ α lam r)
      atTop (𝓝 (propagator γ α lam t₀)) := by
    rw [propagator_def]
    exact htend₁.comp (tendsto_id.const_mul_atTop ht₀_inv)
  have heq : (fun R : ℝ ↦ (1 / t₀) * ∫ ξ in (0 : ℝ)..R,
      Real.exp (-((1 / t₀) * ξ) * t₀) * spectralDensity γ α lam ((1 / t₀) * ξ)) =
      (fun R : ℝ ↦ ∫ r in (0 : ℝ)..(1 / t₀) * R,
        Real.exp (-r * t₀) * spectralDensity γ α lam r) := by
    ext R
    have hsub := intervalIntegral.integral_comp_mul_left
      (fun r ↦ Real.exp (-r * t₀) * spectralDensity γ α lam r) ht₀_inv.ne' (a := 0) (b := R)
    simp only [mul_zero, smul_eq_mul, one_div, inv_inv] at hsub ⊢
    rw [hsub, inv_mul_cancel_left₀ ht₀.ne']
  rw [heq] at htend₂
  rw [tendsto_nhds_unique htend₁' htend₂]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ ↦ ?_
  have ht₀_ne : t₀ ≠ 0 := ht₀.ne'
  have hexp : -((1 / t₀) * ξ) * t₀ = -ξ := by field_simp
  rw [hexp]

/-- Rescaled integral representation $B_\alpha(\lambda, t_0) = t_0^{\alpha - 1} \int_0^\infty
e^{-\xi} b_{\alpha, 1}(\lambda, t_0, \xi)\,d\xi$ for $\gamma > 0$, $\alpha \in (0, 1)$,
$\lambda > 0$, and $t_0 > 0$. -/
theorem propagator_eq_rpow_mul_integral {γ α lam t₀ : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1)
    (hlam : 0 < lam) (ht₀ : 0 < t₀) :
    propagator γ α lam t₀ =
      t₀ ^ (α - 1) * ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * rescaledDensity γ α lam t₀ ξ := by
  rw [propagator_eq_inv_mul_integral hγ hα hlam ht₀, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ ↦ ?_
  have hscale := one_div_mul_spectralDensity_eq (γ := γ) (α := α) (lam := lam) ht₀ hξ.le
  calc (1 / t₀) * (Real.exp (-ξ) * spectralDensity γ α lam ((1 / t₀) * ξ))
      = Real.exp (-ξ) * ((1 / t₀) * spectralDensity γ α lam ((1 / t₀) * ξ)) := by ring
    _ = Real.exp (-ξ) * (t₀ ^ (α - 1) * rescaledDensity γ α lam t₀ ξ) := by rw [hscale]
    _ = t₀ ^ (α - 1) * (Real.exp (-ξ) * rescaledDensity γ α lam t₀ ξ) := by ring

/-! ### Gamma integral and tail asymptotic bounds -/

/-- Euler's integral identity $\Gamma(a + 1) = \int_0^\infty e^{-r} r^a\,dr$ for $a > -1$. -/
theorem gamma_add_one_eq_integral {a : ℝ} (ha : -1 < a) :
    Real.Gamma (a + 1) = ∫ r in Set.Ioi (0 : ℝ), Real.exp (-r) * r ^ a := by
  have ha1 : 0 < a + 1 := by linarith
  simpa only [add_sub_cancel_right] using Real.Gamma_eq_integral ha1

/-- For every $a \in \mathbb{R}$ and $R > 0$, the function $r \mapsto e^{-r} r^a$ is Bochner
integrable on $(R, \infty)$. -/
theorem integrableOn_exp_neg_mul_rpow (a : ℝ) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun r ↦ Real.exp (-r) * r ^ a) (Set.Ioi R) := by
  have hcont : ContinuousOn (fun r : ℝ ↦ Real.exp (-r) * r ^ a) (Set.Ici R) :=
    continuousOn_id.neg.rexp.mul
      (continuousOn_id.rpow_const fun r hr ↦ Or.inl (hR.trans_le hr).ne')
  exact integrable_of_isBigO_exp_neg one_half_pos hcont (Real.Gamma_integrand_isLittleO a).isBigO

/-- For every $a \in \mathbb{R}$ and $\varepsilon > 0$, there exist $R_0 > 0$ and $C > 0$ such
that $\left|\int_R^\infty e^{-r} r^a\,dr\right| \le C R^{-\varepsilon}$ for all $R > R_0$. -/
theorem exists_integral_exp_neg_mul_rpow_le (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ > 0, ∃ C > 0, ∀ R > R₀,
      |∫ r in Set.Ioi R, Real.exp (-r) * r ^ a| ≤ C * R ^ (-ε) := by
  let I₁ : ℝ := ∫ r in Set.Ioi (1 : ℝ), Real.exp (-r) * r ^ (a + ε)
  have hI₁_nonneg : 0 ≤ I₁ :=
    setIntegral_nonneg measurableSet_Ioi fun r hr ↦
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (zero_lt_one.trans hr).le _)
  refine ⟨1, zero_lt_one, I₁ + 1, by positivity, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := zero_lt_one.trans hR
  have hint_lhs : IntegrableOn (fun r ↦ Real.exp (-r) * r ^ a) (Set.Ioi R) :=
    integrableOn_exp_neg_mul_rpow a hR_pos
  have hint_shift : IntegrableOn (fun r ↦ Real.exp (-r) * r ^ (a + ε)) (Set.Ioi (1 : ℝ)) :=
    integrableOn_exp_neg_mul_rpow (a + ε) zero_lt_one
  have hint_rhs : IntegrableOn (fun r ↦ (Real.exp (-r) * r ^ (a + ε)) * R ^ (-ε)) (Set.Ioi R) :=
    (hint_shift.mono_set (Set.Ioi_subset_Ioi hR.le)).mul_const (R ^ (-ε))
  have hnonneg : ∀ r ∈ Set.Ioi R, 0 ≤ Real.exp (-r) * r ^ a := fun r hr ↦
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hR_pos.trans hr).le a)
  rw [abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi hnonneg)]
  have hmono₁ : ∫ r in Set.Ioi R, Real.exp (-r) * r ^ a ≤
      (∫ r in Set.Ioi R, Real.exp (-r) * r ^ (a + ε)) * R ^ (-ε) := by
    rw [← integral_mul_const]
    refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi fun r hr ↦ ?_
    have hr_gt : R < r := Set.mem_Ioi.mp hr
    have hr_pos : 0 < r := hR_pos.trans hr_gt
    have hRε_le : R ^ ε ≤ r ^ ε := Real.rpow_le_rpow hR_pos.le hr_gt.le hε.le
    have hRneg_pos : 0 < R ^ (-ε) := Real.rpow_pos_of_pos hR_pos (-ε)
    calc Real.exp (-r) * r ^ a
        = Real.exp (-r) * r ^ a * (R ^ ε * R ^ (-ε)) := by
            rw [← Real.rpow_add hR_pos, add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ Real.exp (-r) * r ^ a * (r ^ ε * R ^ (-ε)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hRε_le hRneg_pos.le) (hnonneg r hr)
      _ = (Real.exp (-r) * r ^ (a + ε)) * R ^ (-ε) := by
            rw [Real.rpow_add hr_pos]
            ring
  have hmono₂ : ∫ r in Set.Ioi R, Real.exp (-r) * r ^ (a + ε) ≤ I₁ := by
    refine setIntegral_mono_set hint_shift ?_ (Eventually.of_forall (Set.Ioi_subset_Ioi hR.le))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (zero_lt_one.trans hr).le _)
  have hRneg_nonneg : 0 ≤ R ^ (-ε) := Real.rpow_nonneg hR_pos.le (-ε)
  calc ∫ r in Set.Ioi R, Real.exp (-r) * r ^ a
      ≤ (∫ r in Set.Ioi R, Real.exp (-r) * r ^ (a + ε)) * R ^ (-ε) := hmono₁
    _ ≤ (I₁ + 1) * R ^ (-ε) :=
        mul_le_mul_of_nonneg_right (hmono₂.trans (by linarith)) hRneg_nonneg

/-- For every $a \in \mathbb{R}$ and $\varepsilon > 0$, the Gamma tail integral satisfies
$\int_R^\infty e^{-r} r^a\,dr = O(R^{-\varepsilon})$ as $R \to \infty$. -/
theorem isBigO_integral_exp_neg_mul_rpow (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (fun R ↦ ∫ r in Set.Ioi R, Real.exp (-r) * r ^ a) =O[Filter.atTop]
      (fun R ↦ R ^ (-ε)) := by
  obtain ⟨R₀, hR₀, C, _, hC⟩ := exists_integral_exp_neg_mul_rpow_le a hε
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨R₀ + 1, fun R hR ↦ ?_⟩⟩
  have hR_gt : R₀ < R := by linarith
  have hR_pos : 0 < R := by linarith
  simpa only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hR_pos (-ε))] using hC R hR_gt

/-! ### Two-branch cutoff constant condition -/

/-- Two-branch admissibility condition on the cutoff constant $c_0$ associated with fluid parameter
$\gamma$, fractional order $\alpha$, and first eigenvalue $\lambda_1$: either
$\gamma + 1 / \lambda_1 < 1 / 2$ with $1 < c_0 < \frac{1}{2}(\gamma + 1 / \lambda_1)^{-1}$, or
$\gamma + 1 / \lambda_1 \ge 1 / 2$ with $0 < c_0$ and
$c_0^\alpha < \frac{1}{2}(\gamma + 1 / \lambda_1)^{-1}$. -/
def IsCutoffConst (γ α lam₁ c₀ : ℝ) : Prop :=
  (γ + 1 / lam₁ < 1 / 2 ∧ 1 < c₀ ∧ c₀ < (1 / 2) * (γ + 1 / lam₁)⁻¹) ∨
    (1 / 2 ≤ γ + 1 / lam₁ ∧ 0 < c₀ ∧ c₀ ^ α < (1 / 2) * (γ + 1 / lam₁)⁻¹)

theorem isCutoffConst_def (γ α lam₁ c₀ : ℝ) :
    IsCutoffConst γ α lam₁ c₀ =
      ((γ + 1 / lam₁ < 1 / 2 ∧ 1 < c₀ ∧ c₀ < (1 / 2) * (γ + 1 / lam₁)⁻¹) ∨
        (1 / 2 ≤ γ + 1 / lam₁ ∧ 0 < c₀ ∧ c₀ ^ α < (1 / 2) * (γ + 1 / lam₁)⁻¹)) :=
  rfl

@[simp, grind =]
theorem isCutoffConst_iff {γ α lam₁ c₀ : ℝ} :
    IsCutoffConst γ α lam₁ c₀ ↔
      (γ + 1 / lam₁ < 1 / 2 ∧ 1 < c₀ ∧ c₀ < (1 / 2) * (γ + 1 / lam₁)⁻¹) ∨
        (1 / 2 ≤ γ + 1 / lam₁ ∧ 0 < c₀ ∧ c₀ ^ α < (1 / 2) * (γ + 1 / lam₁)⁻¹) :=
  Iff.rfl

/-- Any admissible cutoff constant $c_0$ is strictly positive. -/
theorem IsCutoffConst.pos {γ α lam₁ c₀ : ℝ} (h : IsCutoffConst γ α lam₁ c₀) : 0 < c₀ := by
  rcases h with ⟨_, hc, _⟩ | ⟨_, hc, _⟩ <;> linarith

/-- In the second branch $\gamma + 1 / \lambda_1 \ge 1 / 2$ with $\alpha > 0$, any admissible
cutoff constant satisfies $c_0 < 1$. -/
theorem IsCutoffConst.lt_one_of_le {γ α lam₁ c₀ : ℝ} (h : IsCutoffConst γ α lam₁ c₀)
    (hα : 0 < α) (hle : 1 / 2 ≤ γ + 1 / lam₁) : c₀ < 1 := by
  rcases h with ⟨hlt, _, _⟩ | ⟨_, _, hpow⟩
  · linarith
  · by_contra! hc₁
    have h1 : 1 ≤ c₀ ^ α := Real.one_le_rpow hc₁ hα.le
    have hinv : (γ + 1 / lam₁)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    linarith

/-- Canonical cutoff constant $c_0(\gamma, \alpha_0, \lambda_1)$ depending only on $\gamma$, a
lower bound $\alpha_0 > 0$, and $\lambda_1$. -/
noncomputable def cutoffConst (γ α₀ lam₁ : ℝ) : ℝ :=
  if γ + 1 / lam₁ < 1 / 2 then (1 + (1 / 2) * (γ + 1 / lam₁)⁻¹) / 2
  else ((1 / 4) * (γ + 1 / lam₁)⁻¹) ^ (1 / α₀)

theorem cutoffConst_def (γ α₀ lam₁ : ℝ) :
    cutoffConst γ α₀ lam₁ =
      if γ + 1 / lam₁ < 1 / 2 then (1 + (1 / 2) * (γ + 1 / lam₁)⁻¹) / 2
      else ((1 / 4) * (γ + 1 / lam₁)⁻¹) ^ (1 / α₀) := rfl

/-- For $\gamma > 0$ and $\lambda_1 > 0$, the canonical cutoff constant is strictly positive. -/
theorem cutoffConst_pos {γ α₀ lam₁ : ℝ} (hγ : 0 < γ) (hlam₁ : 0 < lam₁) :
    0 < cutoffConst γ α₀ lam₁ := by
  have hsum : 0 < γ + 1 / lam₁ := add_pos hγ (one_div_pos.mpr hlam₁)
  rw [cutoffConst_def]; split_ifs
  · positivity
  · exact Real.rpow_pos_of_pos (by positivity) (1 / α₀)

/-- For $\gamma > 0$, $\lambda_1 > 0$, and $0 < \alpha_0 \le \alpha$, the canonical constant
`cutoffConst γ α₀ lam₁` satisfies `IsCutoffConst γ α lam₁` uniformly in $\alpha$. -/
theorem isCutoffConst_cutoffConst {γ α₀ α lam₁ : ℝ} (hγ : 0 < γ) (hlam₁ : 0 < lam₁)
    (hα₀ : 0 < α₀) (hα₀α : α₀ ≤ α) :
    IsCutoffConst γ α lam₁ (cutoffConst γ α₀ lam₁) := by
  have hsum : 0 < γ + 1 / lam₁ := add_pos hγ (one_div_pos.mpr hlam₁)
  rw [isCutoffConst_iff, cutoffConst_def]
  split_ifs with hlt
  · left
    have hinv : 2 < (γ + 1 / lam₁)⁻¹ := by rw [lt_inv_comm₀ two_pos hsum]; linarith
    exact ⟨hlt, by linarith, by linarith⟩
  · right
    have hge : 1 / 2 ≤ γ + 1 / lam₁ := le_of_not_gt hlt
    let u : ℝ := (1 / 4) * (γ + 1 / lam₁)⁻¹
    have hu_pos : 0 < u := by positivity
    have hinv_le : (γ + 1 / lam₁)⁻¹ ≤ 2 := by rw [inv_le_comm₀ hsum two_pos]; linarith
    have hu_le : u ≤ 1 / 2 := by dsimp [u]; linarith
    have hc_pos : 0 < u ^ (1 / α₀) := Real.rpow_pos_of_pos hu_pos _
    have hc_le_one : u ^ (1 / α₀) ≤ 1 := Real.rpow_le_one hu_pos.le (by linarith) (by positivity)
    refine ⟨hge, hc_pos, ?_⟩
    calc (u ^ (1 / α₀)) ^ α ≤ (u ^ (1 / α₀)) ^ α₀ :=
          Real.rpow_le_rpow_of_exponent_ge hc_pos hc_le_one hα₀α
      _ = u := by rw [← Real.rpow_mul hu_pos.le, one_div_mul_cancel hα₀.ne', Real.rpow_one]
      _ < (1 / 2) * (γ + 1 / lam₁)⁻¹ := by dsimp [u]; linarith [inv_pos.mpr hsum]

/-! ### Short-range kernel bounds ($\xi \le c_0 t_0$) -/

private lemma shift_perturbation_bound {γ α lam₁ lam t₀ c₀ ξ : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo 0 1) (hlam₁ : 0 < lam₁) (hlam : lam₁ ≤ lam) (ht₀ : 0 < t₀)
    (hc₀ : IsCutoffConst γ α lam₁ c₀) (hξ₀ : 0 ≤ ξ) (hξ : ξ ≤ c₀ * t₀) :
    ξ * t₀ ^ (α - 1) + lam * γ * ξ ^ α ≤ (1 / 2) * lam * t₀ ^ α := by
  have hc₀_pos : 0 < c₀ := hc₀.pos
  have hlam_pos : 0 < lam := hlam₁.trans_le hlam
  have ht₀α_pos : 0 < t₀ ^ α := Real.rpow_pos_of_pos ht₀ α
  have h1 : ξ * t₀ ^ (α - 1) ≤ c₀ * t₀ ^ α := by
    calc ξ * t₀ ^ (α - 1) ≤ (c₀ * t₀) * t₀ ^ (α - 1) :=
          mul_le_mul_of_nonneg_right hξ (Real.rpow_nonneg ht₀.le _)
      _ = c₀ * (t₀ ^ (1 : ℝ) * t₀ ^ (α - 1)) := by rw [Real.rpow_one]; ring
      _ = c₀ * t₀ ^ α := by rw [← Real.rpow_add ht₀, add_sub_cancel]
  have h2 : ξ ^ α ≤ c₀ ^ α * t₀ ^ α :=
    (Real.rpow_le_rpow hξ₀ hξ hα.1.le).trans_eq (Real.mul_rpow hc₀_pos.le ht₀.le)
  have hlam_div : 1 ≤ lam * (1 / lam₁) := by rwa [mul_one_div, one_le_div hlam₁]
  have h1' : c₀ * t₀ ^ α ≤ lam * t₀ ^ α * (c₀ * (1 / lam₁)) := by
    nlinarith [mul_le_mul_of_nonneg_left hlam_div (by positivity : 0 ≤ c₀ * t₀ ^ α)]
  have hsum_pos : 0 < γ + 1 / lam₁ := add_pos hγ (one_div_pos.mpr hlam₁)
  have hfactor : c₀ * (1 / lam₁) + c₀ ^ α * γ ≤ 1 / 2 := by
    rcases hc₀ with ⟨_, hc1, hcub⟩ | ⟨hle, _, hcub⟩
    · have hcα_le : c₀ ^ α ≤ c₀ :=
        (Real.rpow_le_rpow_of_exponent_le hc1.le hα.2.le).trans_eq (Real.rpow_one c₀)
      calc c₀ * (1 / lam₁) + c₀ ^ α * γ ≤ c₀ * (1 / lam₁) + c₀ * γ := by gcongr
        _ = c₀ * (γ + 1 / lam₁) := by ring
        _ ≤ ((1 / 2) * (γ + 1 / lam₁)⁻¹) * (γ + 1 / lam₁) :=
            mul_le_mul_of_nonneg_right hcub.le hsum_pos.le
        _ = 1 / 2 := by rw [mul_assoc, inv_mul_cancel₀ hsum_pos.ne', mul_one]
    · have hclt1 : c₀ < 1 :=
        (isCutoffConst_iff.mpr (Or.inr ⟨hle, hc₀_pos, hcub⟩)).lt_one_of_le hα.1 hle
      have hc_le_α : c₀ ≤ c₀ ^ α :=
        (Real.rpow_one c₀).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge hc₀_pos hclt1.le hα.2.le)
      calc c₀ * (1 / lam₁) + c₀ ^ α * γ ≤ c₀ ^ α * (1 / lam₁) + c₀ ^ α * γ := by gcongr
        _ = c₀ ^ α * (γ + 1 / lam₁) := by ring
        _ ≤ ((1 / 2) * (γ + 1 / lam₁)⁻¹) * (γ + 1 / lam₁) :=
            mul_le_mul_of_nonneg_right hcub.le hsum_pos.le
        _ = 1 / 2 := by rw [mul_assoc, inv_mul_cancel₀ hsum_pos.ne', mul_one]
  calc ξ * t₀ ^ (α - 1) + lam * γ * ξ ^ α
      ≤ lam * t₀ ^ α * (c₀ * (1 / lam₁)) + lam * γ * (c₀ ^ α * t₀ ^ α) :=
        add_le_add (h1.trans h1') (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = lam * t₀ ^ α * (c₀ * (1 / lam₁) + c₀ ^ α * γ) := by ring
    _ ≤ lam * t₀ ^ α * (1 / 2) := mul_le_mul_of_nonneg_left hfactor (by positivity)
    _ = (1 / 2) * lam * t₀ ^ α := by ring

/-- Lower bound $\frac{1}{2} \lambda t_0^\alpha \le f(\xi, t_0, \alpha)$ on the short-range
interval $0 \le \xi \le c_0 t_0$. -/
theorem rescaledShift_ge {γ α lam₁ lam t₀ c₀ ξ : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1)
    (hlam₁ : 0 < lam₁) (hlam : lam₁ ≤ lam) (ht₀ : 0 < t₀) (hc₀ : IsCutoffConst γ α lam₁ c₀)
    (hξ₀ : 0 ≤ ξ) (hξ : ξ ≤ c₀ * t₀) :
    (1 / 2) * lam * t₀ ^ α ≤ rescaledShift γ α lam t₀ ξ := by
  have hbound := shift_perturbation_bound hγ hα hlam₁ hlam ht₀ hc₀ hξ₀ hξ
  have hlam_pos : 0 < lam := hlam₁.trans_le hlam
  have hξα_nonneg : 0 ≤ ξ ^ α := Real.rpow_nonneg hξ₀ α
  have hcos : -(lam * γ * ξ ^ α) ≤ lam * γ * ξ ^ α * Real.cos (α * Real.pi) := by
    have h1 := Real.neg_one_le_cos (α * Real.pi)
    have hprod_nonneg : 0 ≤ lam * γ * ξ ^ α := by positivity
    nlinarith
  rw [rescaledShift_def]
  linarith

/-- Upper bound $f(\xi, t_0, \alpha) \le \frac{3}{2} \lambda t_0^\alpha$ on the short-range
interval $0 \le \xi \le c_0 t_0$. -/
theorem rescaledShift_le {γ α lam₁ lam t₀ c₀ ξ : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1)
    (hlam₁ : 0 < lam₁) (hlam : lam₁ ≤ lam) (ht₀ : 0 < t₀) (hc₀ : IsCutoffConst γ α lam₁ c₀)
    (hξ₀ : 0 ≤ ξ) (hξ : ξ ≤ c₀ * t₀) :
    rescaledShift γ α lam t₀ ξ ≤ (3 / 2) * lam * t₀ ^ α := by
  have hbound := shift_perturbation_bound hγ hα hlam₁ hlam ht₀ hc₀ hξ₀ hξ
  have hlam_pos : 0 < lam := hlam₁.trans_le hlam
  have hξα_nonneg : 0 ≤ ξ ^ α := Real.rpow_nonneg hξ₀ α
  have hcos : lam * γ * ξ ^ α * Real.cos (α * Real.pi) ≤ lam * γ * ξ ^ α :=
    mul_le_of_le_one_right (by positivity) (Real.cos_le_one _)
  have hξt_nonneg : 0 ≤ ξ * t₀ ^ (α - 1) := mul_nonneg hξ₀ (Real.rpow_nonneg ht₀.le _)
  rw [rescaledShift_def]
  linarith

/-- Algebraic difference-of-squares identity $F(\xi, t_0, \alpha) = (\lambda \gamma \xi^\alpha)^2 -
(\lambda t_0^\alpha - \xi t_0^{\alpha - 1})^2$. -/
theorem principalNumer_eq_sq_sub_sq (γ α lam t₀ ξ : ℝ) :
    principalNumer γ α lam t₀ ξ =
      (lam * γ * ξ ^ α) ^ 2 - (lam * t₀ ^ α - ξ * t₀ ^ (α - 1)) ^ 2 := by
  rw [principalNumer_def, rescaledShift_def, rescaledNum_def]
  have hsc : Real.cos (α * Real.pi) ^ 2 + Real.sin (α * Real.pi) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (α * Real.pi)
  calc (-ξ * t₀ ^ (α - 1) + lam * γ * ξ ^ α * Real.cos (α * Real.pi) + lam * t₀ ^ α) ^ 2 +
        (lam * γ * ξ ^ α * Real.sin (α * Real.pi)) ^ 2 -
        2 * (-ξ * t₀ ^ (α - 1) + lam * γ * ξ ^ α * Real.cos (α * Real.pi) + lam * t₀ ^ α) *
          (-ξ * t₀ ^ (α - 1) + lam * t₀ ^ α)
      = (lam * γ * ξ ^ α) ^ 2 * (Real.cos (α * Real.pi) ^ 2 + Real.sin (α * Real.pi) ^ 2) -
          (lam * t₀ ^ α - ξ * t₀ ^ (α - 1)) ^ 2 := by ring
    _ = (lam * γ * ξ ^ α) ^ 2 - (lam * t₀ ^ α - ξ * t₀ ^ (α - 1)) ^ 2 := by rw [hsc, mul_one]

private lemma sq_rpow_two_mul {x : ℝ} (hx : 0 ≤ x) (α : ℝ) : (x ^ α) ^ 2 = x ^ (2 * α) := by
  rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hx, mul_comm]

/-- Sharp short-range negativity bound $F(\xi, t_0, \alpha) \le -\frac{1}{4} \lambda^2
t_0^{2\alpha}$ for $0 \le \xi \le c_0 t_0$. -/
theorem principalNumer_le {γ α lam₁ lam t₀ c₀ ξ : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1)
    (hlam₁ : 0 < lam₁) (hlam : lam₁ ≤ lam) (ht₀ : 0 < t₀) (hc₀ : IsCutoffConst γ α lam₁ c₀)
    (hξ₀ : 0 ≤ ξ) (hξ : ξ ≤ c₀ * t₀) :
    principalNumer γ α lam t₀ ξ ≤ -(1 / 4) * lam ^ 2 * t₀ ^ (2 * α) := by
  have hbound := shift_perturbation_bound hγ hα hlam₁ hlam ht₀ hc₀ hξ₀ hξ
  have hlam_pos : 0 < lam := hlam₁.trans_le hlam
  have ht₀α_pos : 0 < t₀ ^ α := Real.rpow_pos_of_pos ht₀ α
  have hB_nonneg : 0 ≤ lam * γ * ξ ^ α := by
    have : 0 ≤ ξ ^ α := Real.rpow_nonneg hξ₀ α
    positivity
  let B : ℝ := lam * γ * ξ ^ α
  let A : ℝ := lam * t₀ ^ α - ξ * t₀ ^ (α - 1)
  have hfac₁ : (1 / 2) * lam * t₀ ^ α ≤ B + A := by dsimp [B, A]; linarith
  have hfac₂ : (1 / 2) * lam * t₀ ^ α ≤ A - B := by dsimp [B, A]; linarith
  have hc_pos : 0 < (1 / 2) * lam * t₀ ^ α := by positivity
  have hprod : ((1 / 2) * lam * t₀ ^ α) * ((1 / 2) * lam * t₀ ^ α) ≤ (B + A) * (A - B) :=
    mul_le_mul hfac₁ hfac₂ hc_pos.le (hc_pos.le.trans hfac₁)
  rw [principalNumer_eq_sq_sub_sq]
  change B ^ 2 - A ^ 2 ≤ -(1 / 4) * lam ^ 2 * t₀ ^ (2 * α)
  rw [← sq_rpow_two_mul ht₀.le α]
  nlinarith

/-- Concrete admissible parameters ($\gamma = 1 / 100$, $\alpha = 1 / 2$, $\lambda_1 = \lambda =
10$, $c_0 = 9 / 2$, $t_0 = 10$, $\xi = 45$) showing that $F(\xi, t_0, \alpha)$ can strictly exceed
$-\frac{3}{4} \lambda^2 t_0^{2\alpha}$. -/
theorem exists_principalNumer_gt_neg_three_fourths :
    ∃ γ α lam₁ lam c₀ t₀ ξ : ℝ,
      0 < γ ∧ α ∈ Set.Ioo 0 1 ∧ 0 < lam₁ ∧ lam₁ ≤ lam ∧ 1 ≤ t₀ ∧
        IsCutoffConst γ α lam₁ c₀ ∧ 0 ≤ ξ ∧ ξ ≤ c₀ * t₀ ∧
        -(3 / 4) * lam ^ 2 * t₀ ^ (2 * α) < principalNumer γ α lam t₀ ξ := by
  refine ⟨1 / 100, 1 / 2, 10, 10, 9 / 2, 10, 45, by norm_num, ⟨by norm_num, by norm_num⟩,
    by norm_num, le_rfl, by norm_num, ?_, by norm_num, by norm_num, ?_⟩
  · rw [isCutoffConst_iff]; left; norm_num
  · rw [principalNumer_eq_sq_sub_sq]
    have h45 : ((45 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 45 := by
      rw [sq_rpow_two_mul (by positivity)]; norm_num
    have h10_sq : ((10 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 10 := by
      rw [sq_rpow_two_mul (by positivity)]; norm_num
    have h10_inv_sq : ((10 : ℝ) ^ (1 / 2 - 1 : ℝ)) ^ 2 = 1 / 10 := by
      rw [sq_rpow_two_mul (by positivity)]; norm_num
    have h10_mul : (10 : ℝ) ^ (1 / 2 : ℝ) * (10 : ℝ) ^ (1 / 2 - 1 : ℝ) = 1 := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    have h1 : (10 * (1 / 100 : ℝ) * (45 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 9 / 20 := by
      calc (10 * (1 / 100 : ℝ) * (45 : ℝ) ^ (1 / 2 : ℝ)) ^ 2
          = (1 / 100 : ℝ) * ((45 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by ring
        _ = 9 / 20 := by rw [h45]; norm_num
    have h2 : (10 * (10 : ℝ) ^ (1 / 2 : ℝ) - 45 * (10 : ℝ) ^ (1 / 2 - 1 : ℝ)) ^ 2 = 605 / 2 := by
      calc (10 * (10 : ℝ) ^ (1 / 2 : ℝ) - 45 * (10 : ℝ) ^ (1 / 2 - 1 : ℝ)) ^ 2
          = 100 * ((10 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 -
              900 * ((10 : ℝ) ^ (1 / 2 : ℝ) * (10 : ℝ) ^ (1 / 2 - 1 : ℝ)) +
              2025 * ((10 : ℝ) ^ (1 / 2 - 1 : ℝ)) ^ 2 := by ring
        _ = 605 / 2 := by rw [h10_sq, h10_mul, h10_inv_sq]; norm_num
    have h3 : -(3 / 4 : ℝ) * 10 ^ 2 * (10 : ℝ) ^ (2 * (1 / 2 : ℝ)) = -750 := by norm_num
    linarith

/-- Lower bound $\frac{1}{4}(\lambda t_0^\alpha)^2 \le f(\xi, t_0, \alpha)^2 + g(\xi, \alpha)^2$ on
the short-range interval $0 \le \xi \le c_0 t_0$. -/
theorem rescaledDenom_ge {γ α lam₁ lam t₀ c₀ ξ : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1)
    (hlam₁ : 0 < lam₁) (hlam : lam₁ ≤ lam) (ht₀ : 0 < t₀) (hc₀ : IsCutoffConst γ α lam₁ c₀)
    (hξ₀ : 0 ≤ ξ) (hξ : ξ ≤ c₀ * t₀) :
    (1 / 4) * (lam * t₀ ^ α) ^ 2 ≤
      rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2 := by
  have hf_ge := rescaledShift_ge hγ hα hlam₁ hlam ht₀ hc₀ hξ₀ hξ
  have hlam_pos : 0 < lam := hlam₁.trans_le hlam
  have ht₀α_pos : 0 < t₀ ^ α := Real.rpow_pos_of_pos ht₀ α
  have hpos : 0 ≤ (1 / 2) * lam * t₀ ^ α := by positivity
  have hsq : ((1 / 2) * lam * t₀ ^ α) ^ 2 ≤ rescaledShift γ α lam t₀ ξ ^ 2 :=
    sq_le_sq' (by linarith) hf_ge
  linarith [sq_nonneg (rescaledNum γ α lam ξ)]

/-- Upper bound $f(\xi, t_0, \alpha)^2 + g(\xi, \alpha)^2 \le \frac{10}{4}(\lambda t_0^\alpha)^2$
on the short-range interval $0 \le \xi \le c_0 t_0$. -/
theorem rescaledDenom_le {γ α lam₁ lam t₀ c₀ ξ : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1)
    (hlam₁ : 0 < lam₁) (hlam : lam₁ ≤ lam) (ht₀ : 0 < t₀) (hc₀ : IsCutoffConst γ α lam₁ c₀)
    (hξ₀ : 0 ≤ ξ) (hξ : ξ ≤ c₀ * t₀) :
    rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2 ≤
      (10 / 4) * (lam * t₀ ^ α) ^ 2 := by
  have hf_ge := rescaledShift_ge hγ hα hlam₁ hlam ht₀ hc₀ hξ₀ hξ
  have hf_le := rescaledShift_le hγ hα hlam₁ hlam ht₀ hc₀ hξ₀ hξ
  have hbound := shift_perturbation_bound hγ hα hlam₁ hlam ht₀ hc₀ hξ₀ hξ
  have hlam_pos : 0 < lam := hlam₁.trans_le hlam
  have ht₀α_pos : 0 < t₀ ^ α := Real.rpow_pos_of_pos ht₀ α
  have hf_nonneg : 0 ≤ rescaledShift γ α lam t₀ ξ :=
    (by positivity : 0 ≤ (1 / 2) * lam * t₀ ^ α).trans hf_ge
  have hf_sq : rescaledShift γ α lam t₀ ξ ^ 2 ≤ ((3 / 2) * lam * t₀ ^ α) ^ 2 :=
    sq_le_sq' (by linarith) hf_le
  have hsin_pos : 0 < Real.sin (α * Real.pi) := sin_mul_pi_pos hα
  have hξα_nonneg : 0 ≤ ξ ^ α := Real.rpow_nonneg hξ₀ α
  have hg_nonneg : 0 ≤ rescaledNum γ α lam ξ := by
    rw [rescaledNum_def]
    positivity
  have hg_le : rescaledNum γ α lam ξ ≤ (1 / 2) * lam * t₀ ^ α := by
    have hξt_nonneg : 0 ≤ ξ * t₀ ^ (α - 1) := mul_nonneg hξ₀ (Real.rpow_nonneg ht₀.le _)
    have h1 : rescaledNum γ α lam ξ ≤ lam * γ * ξ ^ α := by
      rw [rescaledNum_def]
      exact mul_le_of_le_one_right (by positivity) (Real.sin_le_one _)
    linarith
  have hg_sq : rescaledNum γ α lam ξ ^ 2 ≤ ((1 / 2) * lam * t₀ ^ α) ^ 2 :=
    sq_le_sq' (by linarith) hg_le
  nlinarith

/-- Lower bound $\frac{4 \gamma \sin(\alpha \pi)}{10 \pi} \frac{\xi^\alpha}{\lambda t_0^{2\alpha}}
\le b_{\alpha, 1}(\lambda, t_0, \xi)$ on the short-range interval $0 \le \xi \le c_0 t_0$. -/
theorem rescaledDensity_ge {γ α lam₁ lam t₀ c₀ ξ : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1)
    (hlam₁ : 0 < lam₁) (hlam : lam₁ ≤ lam) (ht₀ : 0 < t₀) (hc₀ : IsCutoffConst γ α lam₁ c₀)
    (hξ₀ : 0 ≤ ξ) (hξ : ξ ≤ c₀ * t₀) :
    (4 * γ * Real.sin (α * Real.pi)) / (10 * Real.pi) * (ξ ^ α / (lam * t₀ ^ (2 * α))) ≤
      rescaledDensity γ α lam t₀ ξ := by
  have hd_ge := rescaledDenom_ge hγ hα hlam₁ hlam ht₀ hc₀ hξ₀ hξ
  have hd_le := rescaledDenom_le hγ hα hlam₁ hlam ht₀ hc₀ hξ₀ hξ
  have hlam_pos : 0 < lam := hlam₁.trans_le hlam
  have ht₀α_pos : 0 < t₀ ^ α := Real.rpow_pos_of_pos ht₀ α
  have hsin_pos : 0 < Real.sin (α * Real.pi) := sin_mul_pi_pos hα
  have hξα_nonneg : 0 ≤ ξ ^ α := Real.rpow_nonneg hξ₀ α
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hg_nonneg : 0 ≤ rescaledNum γ α lam ξ := by rw [rescaledNum_def]; positivity
  have hd_pos : 0 < rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2 :=
    (by positivity : 0 < (1 / 4) * (lam * t₀ ^ α) ^ 2).trans_le hd_ge
  have ht₀2α := sq_rpow_two_mul ht₀.le α
  rw [rescaledDensity_def]
  calc (4 * γ * Real.sin (α * Real.pi)) / (10 * Real.pi) * (ξ ^ α / (lam * t₀ ^ (2 * α)))
      = (1 / Real.pi) * (rescaledNum γ α lam ξ / ((10 / 4) * (lam * t₀ ^ α) ^ 2)) := by
          rw [rescaledNum_def]
          have ht₀2α_ne : t₀ ^ (2 * α) ≠ 0 := (Real.rpow_pos_of_pos ht₀ (2 * α)).ne'
          rw [← ht₀2α] at ht₀2α_ne ⊢
          field_simp
    _ ≤ (1 / Real.pi) *
          (rescaledNum γ α lam ξ /
            (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hg_nonneg hd_pos hd_le) (by positivity)

/-- Upper bound $b_{\alpha, 1}(\lambda, t_0, \xi) \le \frac{4 \gamma}{\pi}
\frac{\xi^\alpha}{\lambda t_0^{2\alpha}}$ on the short-range interval $0 \le \xi \le c_0 t_0$. -/
theorem rescaledDensity_le {γ α lam₁ lam t₀ c₀ ξ : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1)
    (hlam₁ : 0 < lam₁) (hlam : lam₁ ≤ lam) (ht₀ : 0 < t₀) (hc₀ : IsCutoffConst γ α lam₁ c₀)
    (hξ₀ : 0 ≤ ξ) (hξ : ξ ≤ c₀ * t₀) :
    rescaledDensity γ α lam t₀ ξ ≤
      (4 * γ / Real.pi) * (ξ ^ α / (lam * t₀ ^ (2 * α))) := by
  have hd_ge := rescaledDenom_ge hγ hα hlam₁ hlam ht₀ hc₀ hξ₀ hξ
  have hlam_pos : 0 < lam := hlam₁.trans_le hlam
  have ht₀α_pos : 0 < t₀ ^ α := Real.rpow_pos_of_pos ht₀ α
  have hsin_pos : 0 < Real.sin (α * Real.pi) := sin_mul_pi_pos hα
  have hξα_nonneg : 0 ≤ ξ ^ α := Real.rpow_nonneg hξ₀ α
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hg_nonneg : 0 ≤ rescaledNum γ α lam ξ := by rw [rescaledNum_def]; positivity
  have hg_le : rescaledNum γ α lam ξ ≤ lam * γ * ξ ^ α := by
    rw [rescaledNum_def]; exact mul_le_of_le_one_right (by positivity) (Real.sin_le_one _)
  rw [rescaledDensity_def]
  calc (1 / Real.pi) *
        (rescaledNum γ α lam ξ /
          (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2))
      ≤ (1 / Real.pi) * (rescaledNum γ α lam ξ / ((1 / 4) * (lam * t₀ ^ α) ^ 2)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hg_nonneg (by positivity) hd_ge)
          (by positivity)
    _ ≤ (1 / Real.pi) * ((lam * γ * ξ ^ α) / ((1 / 4) * (lam * t₀ ^ α) ^ 2)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg_le (by positivity))
          (by positivity)
    _ = (4 * γ / Real.pi) * (ξ ^ α / (lam * t₀ ^ (2 * α))) := by
        rw [← sq_rpow_two_mul ht₀.le α]; field_simp

/-! ### Tail kernel bounds ($\xi > c_0 t_0$) -/

/-- Pointwise upper bound $b_{\alpha, 1}(\lambda, t_0, \xi) \le \frac{1}{\pi \gamma \lambda
\sin(\alpha \pi)} \xi^{-\alpha}$ valid for all $\xi > 0$. -/
theorem rescaledDensity_le_inv_rpow {γ α lam t₀ ξ : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo 0 1) (hlam : 0 < lam) (hξ : 0 < ξ) :
    rescaledDensity γ α lam t₀ ξ ≤
      1 / (Real.pi * γ * lam * Real.sin (α * Real.pi)) * (1 / ξ ^ α) := by
  have hg_pos : 0 < rescaledNum γ α lam ξ := rescaledNum_pos hγ hα hlam hξ
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hd_ge : rescaledNum γ α lam ξ ^ 2 ≤
      rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2 :=
    le_add_of_nonneg_left (sq_nonneg _)
  rw [rescaledDensity_def]
  calc (1 / Real.pi) *
        (rescaledNum γ α lam ξ /
          (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2))
      ≤ (1 / Real.pi) * (rescaledNum γ α lam ξ / rescaledNum γ α lam ξ ^ 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hg_pos.le (sq_pos_of_pos hg_pos) hd_ge)
          (by positivity)
    _ = 1 / (Real.pi * γ * lam * Real.sin (α * Real.pi)) * (1 / ξ ^ α) := by
        have hsin : 0 < Real.sin (α * Real.pi) := sin_mul_pi_pos hα
        have hξα : 0 < ξ ^ α := Real.rpow_pos_of_pos hξ α
        rw [rescaledNum_def]
        field_simp

/-- Tail upper bound $b_{\alpha, 1}(\lambda, t_0, \xi) \le \frac{1}{\pi \gamma \lambda
\sin(\alpha \pi)} \xi^{-\alpha}$ on the interval $\xi > c_0 t_0$. -/
theorem rescaledDensity_le_of_gt {γ α lam₁ lam t₀ c₀ ξ : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo 0 1) (hlam : 0 < lam) (ht₀ : 0 < t₀)
    (hc₀ : IsCutoffConst γ α lam₁ c₀) (hξ : c₀ * t₀ < ξ) :
    rescaledDensity γ α lam t₀ ξ ≤
      1 / (Real.pi * γ * lam * Real.sin (α * Real.pi)) * (1 / ξ ^ α) :=
  rescaledDensity_le_inv_rpow hγ hα hlam ((mul_pos hc₀.pos ht₀).trans hξ)

/-- Repaired tail upper bound $|F(\xi, t_0, \alpha)| \le 2(\gamma + \max(1, c_0^{-\alpha}))^2
(\lambda^2 \xi^{2\alpha} + \xi^2)$ valid across both cutoff branches for $t_0 \ge 1$ and
$\xi > c_0 t_0$. -/
theorem abs_principalNumer_le_of_gt {γ α lam₁ lam t₀ c₀ ξ : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo 0 1) (hlam₁ : 0 < lam₁) (hlam : lam₁ ≤ lam) (ht₀ : 1 ≤ t₀)
    (hc₀ : IsCutoffConst γ α lam₁ c₀) (hξ : c₀ * t₀ < ξ) :
    |principalNumer γ α lam t₀ ξ| ≤
      2 * (γ + max 1 (c₀ ^ (-α))) ^ 2 * (lam ^ 2 * ξ ^ (2 * α) + ξ ^ 2) := by
  have hc₀_pos : 0 < c₀ := hc₀.pos
  have ht₀_pos : 0 < t₀ := zero_lt_one.trans_le ht₀
  have hξ_pos : 0 < ξ := (mul_pos hc₀_pos ht₀_pos).trans hξ
  have hlam_pos : 0 < lam := hlam₁.trans_le hlam
  let M : ℝ := max 1 (c₀ ^ (-α))
  have hM_one : 1 ≤ M := le_max_left _ _
  have hM_c : c₀ ^ (-α) ≤ M := le_max_right _ _
  have ht₀_lt : t₀ ≤ c₀⁻¹ * ξ := by
    have : t₀ < c₀⁻¹ * ξ := by rwa [← div_eq_inv_mul, lt_div_iff₀' hc₀_pos]
    exact this.le
  have ht₀α_le : t₀ ^ α ≤ M * ξ ^ α := by
    calc t₀ ^ α
        ≤ (c₀⁻¹ * ξ) ^ α := Real.rpow_le_rpow ht₀_pos.le ht₀_lt hα.1.le
      _ = (c₀⁻¹) ^ α * ξ ^ α := Real.mul_rpow (inv_nonneg.mpr hc₀_pos.le) hξ_pos.le
      _ = c₀ ^ (-α) * ξ ^ α := by rw [Real.inv_rpow hc₀_pos.le, Real.rpow_neg hc₀_pos.le]
      _ ≤ M * ξ ^ α := mul_le_mul_of_nonneg_right hM_c (Real.rpow_nonneg hξ_pos.le α)
  have ht₀_sub_le : t₀ ^ (α - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos ht₀ (by linarith [hα.2])
  let u : ℝ := lam * γ * ξ ^ α
  let v : ℝ := lam * t₀ ^ α - ξ * t₀ ^ (α - 1)
  have hu_nonneg : 0 ≤ u := by
    dsimp [u]
    have : 0 ≤ ξ ^ α := Real.rpow_nonneg hξ_pos.le α
    positivity
  have hv_abs : |v| ≤ lam * (M * ξ ^ α) + ξ := by
    have h1 : 0 ≤ lam * t₀ ^ α := by positivity
    have h2 : 0 ≤ ξ * t₀ ^ (α - 1) := by positivity
    have h3 : |v| ≤ lam * t₀ ^ α + ξ * t₀ ^ (α - 1) := by
      dsimp [v]
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg h1, abs_of_nonneg h2])
    have h4 : ξ * t₀ ^ (α - 1) ≤ ξ * 1 := mul_le_mul_of_nonneg_left ht₀_sub_le hξ_pos.le
    linarith [mul_le_mul_of_nonneg_left ht₀α_le hlam_pos.le]
  have huv_sum : u + |v| ≤ (γ + M) * (lam * ξ ^ α + ξ) := by
    have hξ_le : ξ ≤ (γ + M) * ξ := by nlinarith
    dsimp [u]
    nlinarith
  have habs_sq : |u ^ 2 - v ^ 2| ≤ (u + |v|) ^ 2 := by
    have h1 : |u ^ 2 - v ^ 2| ≤ u ^ 2 + |v| ^ 2 := by
      rw [← sq_abs v]
      exact (abs_sub _ _).trans
        (by rw [abs_of_nonneg (sq_nonneg u), abs_of_nonneg (sq_nonneg |v|)])
    exact h1.trans (by nlinarith [abs_nonneg v])
  rw [principalNumer_eq_sq_sub_sq]
  change |u ^ 2 - v ^ 2| ≤ 2 * (γ + M) ^ 2 * (lam ^ 2 * ξ ^ (2 * α) + ξ ^ 2)
  calc |u ^ 2 - v ^ 2|
      ≤ (u + |v|) ^ 2 := habs_sq
    _ ≤ ((γ + M) * (lam * ξ ^ α + ξ)) ^ 2 :=
        sq_le_sq' (by nlinarith [abs_nonneg v]) huv_sum
    _ = (γ + M) ^ 2 * (lam * ξ ^ α + ξ) ^ 2 := by ring
    _ ≤ (γ + M) ^ 2 * (2 * ((lam * ξ ^ α) ^ 2 + ξ ^ 2)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (lam * ξ ^ α - ξ)]) (sq_nonneg _)
    _ = 2 * (γ + M) ^ 2 * (lam ^ 2 * ξ ^ (2 * α) + ξ ^ 2) := by
        rw [← sq_rpow_two_mul hξ_pos.le α]; ring

/-- Tail upper bound $|F(\xi, t_0, \alpha)| \le 2(\gamma + 1)^2(\lambda^2 \xi^{2\alpha} + \xi^2)$
when $1 \le c_0$ (including the first cutoff branch $\gamma + 1 / \lambda_1 < 1 / 2$). -/
theorem abs_principalNumer_le_of_one_le_cutoff {γ α lam₁ lam t₀ c₀ ξ : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo 0 1) (hlam₁ : 0 < lam₁) (hlam : lam₁ ≤ lam) (ht₀ : 1 ≤ t₀)
    (hc₀ : IsCutoffConst γ α lam₁ c₀) (hc₀₁ : 1 ≤ c₀) (hξ : c₀ * t₀ < ξ) :
    |principalNumer γ α lam t₀ ξ| ≤
      2 * (γ + 1) ^ 2 * (lam ^ 2 * ξ ^ (2 * α) + ξ ^ 2) := by
  have hc_le : c₀ ^ (-α) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hc₀₁ (by linarith [hα.1])
  simpa only [max_eq_left hc_le] using abs_principalNumer_le_of_gt hγ hα hlam₁ hlam ht₀ hc₀ hξ

/-- Concrete admissible parameters in the second cutoff branch ($\gamma = 1$, $\alpha = 1 / 2$,
$\lambda_1 = \lambda = 100$, $c_0 = 1 / 100$, $t_0 = 100$, $\xi = 2$) showing that
$|F(\xi, t_0, \alpha)|$ can strictly exceed $2(\gamma + 1)^2(\lambda^2 \xi^{2\alpha} + \xi^2)$ when
$c_0 < 1$. -/
theorem exists_abs_principalNumer_gt_two_mul_gamma_add_one_sq :
    ∃ γ α lam₁ lam c₀ t₀ ξ : ℝ,
      0 < γ ∧ α ∈ Set.Ioo 0 1 ∧ 0 < lam₁ ∧ lam₁ ≤ lam ∧ 1 < t₀ ∧
        IsCutoffConst γ α lam₁ c₀ ∧ c₀ * t₀ < ξ ∧
        2 * (γ + 1) ^ 2 * (lam ^ 2 * ξ ^ (2 * α) + ξ ^ 2) <
          |principalNumer γ α lam t₀ ξ| := by
  refine ⟨1, 1 / 2, 100, 100, 1 / 100, 100, 2, by norm_num, ⟨by norm_num, by norm_num⟩,
    by norm_num, le_rfl, by norm_num, ?_, by norm_num, ?_⟩
  · rw [isCutoffConst_iff]; right; refine ⟨by norm_num, by norm_num, ?_⟩
    have h100 : (1 / 100 : ℝ) ^ (1 / 2 : ℝ) = 1 / 10 := by
      have hsq : (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [hsq, ← Real.rpow_mul (by positivity)]; norm_num
    rw [h100]; norm_num
  · rw [principalNumer_eq_sq_sub_sq]
    have h1 : (100 * 1 * (2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 20000 := by
      rw [mul_one, mul_pow, sq_rpow_two_mul (by positivity)]; norm_num
    have h100_sqrt : (100 : ℝ) ^ (1 / 2 : ℝ) = 10 := by
      have hsq : (100 : ℝ) = (10 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [hsq, ← Real.rpow_mul (by positivity)]; norm_num
    have h100_inv : (100 : ℝ) ^ (1 / 2 - 1 : ℝ) = 1 / 10 := by
      have hsq : (100 : ℝ) = (10 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [hsq, ← Real.rpow_mul (by positivity)]; norm_num
    rw [h1, h100_sqrt, h100_inv]; norm_num

end Papers.arxiv_2303_10669
