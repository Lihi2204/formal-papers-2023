module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Calvetti, Erkki Somersalo,
   "Computationally efficient sampling methods for sparsity promoting hierarchical Bayesian
   models", arXiv:2303.16988, https://arxiv.org/abs/2303.16988. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.Distributions.GeneralizedGamma.Moments

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Hybrid IAS Hypermodel Compatibility, Closed-Form Parameters, and Stopping Criterion

This module formalizes under standard Lean axioms the hybrid iterative alternating sequential
(IAS) parameter-matching theory, closed-form Phase II hyperparameter formulas, stopping criterion,
and numerical parameter verification from Sections 3.1 and 4.2 of Calvetti and Somersalo
(`arXiv:2303.16988`).

## Main declarations

* `Papers.arxiv_2303_16988.hybridBaselineTheta` (`_def`, `_apply`, `_pos`),
  `Papers.arxiv_2303_16988.zeroSignalIASPenalty` (`_def`, `_apply`),
  `Papers.arxiv_2303_16988.hasDerivAt_zeroSignalIASPenalty`,
  `Papers.arxiv_2303_16988.deriv_zeroSignalIASPenalty_eq_zero_iff`,
  `Papers.arxiv_2303_16988.isMinOn_zeroSignalIASPenalty_iff`: zero-signal baseline variance
  $\vartheta (\beta - 3 / (2 r))^{1 / r}$ and justification that it is the unique stationary point
  and unique strict global minimizer of the 1D zero-signal IAS penalty on $(0, \infty)$.
* `Papers.arxiv_2303_16988.IsHybridCompatible` (`_def`, `_iff`, `_symm`, `_comm`, `_trans`,
  `_self_iff`, `isHybridCompatible_iff_gamma`): compatibility relation equating zero-signal
  baseline variances and finite marginal generalized-gamma expectations, its partial equivalence
  properties, and exact reduction to the Gamma-function system.
* `Papers.arxiv_2303_16988.hybridMeanToBaselineRatio`,
  `Papers.arxiv_2303_16988.hybridBetaHalf`, `Papers.arxiv_2303_16988.hybridVarthetaHalf`,
  `Papers.arxiv_2303_16988.isHybridCompatible_half_iff`,
  `Papers.arxiv_2303_16988.hybridBetaNegHalf`, `Papers.arxiv_2303_16988.hybridVarthetaNegHalf`,
  `Papers.arxiv_2303_16988.isHybridCompatible_negHalf_iff`,
  `Papers.arxiv_2303_16988.hybridBetaNegOne`, `Papers.arxiv_2303_16988.hybridVarthetaNegOne`,
  `Papers.arxiv_2303_16988.isHybridCompatible_negOne_iff`: closed-form existence and uniqueness of
  Phase II parameters $(r_j, \beta_j, \vartheta_j)$ for $r_2 = 1/2$, $r_3 = -1/2$, and $r_4 = -1$
  matched to Phase I $(r_1 = 1, \beta_1 = 3/2 + \eta, \vartheta_1)$.
* `Papers.arxiv_2303_16988.iasRelativeStepChange`,
  `Papers.arxiv_2303_16988.IsBelowIASStoppingTol`, `Papers.arxiv_2303_16988.tableOne_bounds`:
  relative-change stopping criterion and verified tight numerical enclosures for Table 1.

## Source correspondence

* Section 3.1 (`UQ_hypermodels_final_Submission_Arxiv2.tex`, lines 271–291), Eqs.
  `\label{compatibility}` and `\label{compatibility2}`: `hybridBaselineTheta`,
  `zeroSignalIASPenalty`, `IsHybridCompatible`, `isHybridCompatible_iff_gamma`.
* Section 4.2 (lines 414–456): `hybridMeanToBaselineRatio`, `phaseOne_baselineTheta`,
  `phaseOne_integral_id`, `hybridBetaHalf`, `hybridVarthetaHalf`, `isHybridCompatible_half_iff`,
  `hybridBetaNegHalf`, `hybridVarthetaNegHalf`, `isHybridCompatible_negHalf_iff`,
  `hybridBetaNegOne`, `hybridVarthetaNegOne`, `isHybridCompatible_negOne_iff`.
* Section 4.2 stopping criterion and Table `\label{tab:params}` (lines 458–474):
  `iasRelativeStepChange`, `IsBelowIASStoppingTol`, `tableOne_bounds`.

## Formalization Notes

* **Subscript typo in $\vartheta_3$** (`arXiv:2303.16988`, Section 4.2, line 445): the displayed
  equation writes $\vartheta_3 = \vartheta_1 \eta (\beta_2 + 3)^2$ using $\beta_2$ instead of
  $\beta_3$. This agrees with the compatibility requirement if and only if
  $\beta_2(\eta) = \beta_3(\eta)$ (`isHybridCompatible_negHalf_displayed_iff`). While there is an
  isolated crossing $\eta_* \in (3/5, 75/94)$ where $\beta_2(\eta_*) = \beta_3(\eta_*)$
  (`exists_hybridBetaHalf_eq_hybridBetaNegHalf`), for all $0 < \eta \le 3/5$ (and specifically at
  Table 1's $\eta = 10^{-3}$, $\vartheta_1 = 5 \times 10^{-2}$) one has $\beta_3 < \beta_2$, so the
  displayed $\vartheta_3$ fails both baseline matching and `IsHybridCompatible`
  (`erratum_negHalf_displayed_vartheta_of_le`, `erratum_negHalf_displayed_vartheta_tableOne`).
* **Spurious minus branch for $\beta_3$** (`arXiv:2303.16988`, Section 4.2, line 441): the text
  writes $\pm$ in the quadratic formula for $\beta_3$ at $r_3 = -1/2$. For all $\eta > 0$, the
  minus root `hybridBetaNegHalfMinus η` satisfies $\beta_{3,-} < 1$
  (`hybridBetaNegHalfMinus_lt_one`), violating the finite-expectation bound $\beta_3 + r_3^{-1} > 0$
  ($\beta_3 > 2$). At Table 1's $\eta = 10^{-3}$, $\beta_{3,-} \in (0, 1)$ is a valid
  generalized-gamma shape parameter satisfying the formal Gamma-ratio compatibility equation yet
  having infinite marginal expectation (`erratum_negHalf_minusBranch_tableOne`).
* **Table 1 digit typo for $\vartheta_4$** (`arXiv:2303.16988`, Section 4.2, line 469): Table
  `\label{tab:params}` prints $\vartheta_4 = 1.2308 \times 10^{-4}$, whereas substituting
  $\eta = 10^{-3}$, $\vartheta_1 = 5 \times 10^{-2}$, and $\beta_4 = 1 + (5/3)\eta = 601/600$ into
  $\vartheta_4 = \vartheta_1 \eta (\beta_4 + 3/2)$ yields $1501 / 12000000 \approx
  1.2508 \times 10^{-4}$ (`tableOne_varthetaNegOne_ne_printed`).
-/

public section

noncomputable section

open MeasureTheory Real Set

namespace Papers.arxiv_2303_16988

/-! ### Section 3.1: Zero-signal IAS penalty, baseline variance, and compatibility -/

/-- Zero-signal baseline IAS variance parameter $\vartheta (\beta - 3 / (2 r))^{1 / r}$. -/
def hybridBaselineTheta (r β ϑ : ℝ) : ℝ :=
  ϑ * (β - 3 / (2 * r)) ^ (1 / r)

/-- Defining formula for `hybridBaselineTheta`. -/
theorem hybridBaselineTheta_def :
    hybridBaselineTheta = fun r β ϑ ↦ ϑ * (β - 3 / (2 * r)) ^ (1 / r) := by rfl

/-- Pointwise evaluation of `hybridBaselineTheta`. -/
@[simp, grind =]
theorem hybridBaselineTheta_apply (r β ϑ : ℝ) :
    hybridBaselineTheta r β ϑ = ϑ * (β - 3 / (2 * r)) ^ (1 / r) := by rfl

/-- Strict positivity of `hybridBaselineTheta` for $\vartheta > 0$ and $\beta - 3/(2r) > 0$. -/
theorem hybridBaselineTheta_pos {r β ϑ : ℝ} (hϑ : 0 < ϑ) (hroot : 0 < β - 3 / (2 * r)) :
    0 < hybridBaselineTheta r β ϑ :=
  mul_pos hϑ (Real.rpow_pos_of_pos hroot _)

/-- One-dimensional zero-signal IAS prior penalty
$\theta \mapsto (\theta / \vartheta)^r - (r \beta - 3 / 2) \log(\theta / \vartheta)$. -/
def zeroSignalIASPenalty (r β ϑ θ : ℝ) : ℝ :=
  (θ / ϑ) ^ r - (r * β - 3 / 2) * Real.log (θ / ϑ)

/-- Defining formula for `zeroSignalIASPenalty`. -/
theorem zeroSignalIASPenalty_def (r β ϑ : ℝ) :
    zeroSignalIASPenalty r β ϑ =
      fun θ ↦ (θ / ϑ) ^ r - (r * β - 3 / 2) * Real.log (θ / ϑ) := by rfl

/-- Pointwise evaluation of `zeroSignalIASPenalty`. -/
@[simp, grind =]
theorem zeroSignalIASPenalty_apply (r β ϑ θ : ℝ) :
    zeroSignalIASPenalty r β ϑ θ = (θ / ϑ) ^ r - (r * β - 3 / 2) * Real.log (θ / ϑ) := by rfl

/-- Derivative of `zeroSignalIASPenalty r β ϑ` at any $\theta > 0$ when $r \neq 0$ and
$\vartheta > 0$. -/
theorem hasDerivAt_zeroSignalIASPenalty {r β ϑ θ : ℝ}
    (hr : r ≠ 0) (hϑ : 0 < ϑ) (hθ : 0 < θ) :
    HasDerivAt (zeroSignalIASPenalty r β ϑ)
      (r * ((θ / ϑ) ^ r - (β - 3 / (2 * r))) / θ) θ := by
  have hdiv_pos : 0 < θ / ϑ := div_pos hθ hϑ
  have hq : HasDerivAt (fun x : ℝ ↦ x / ϑ) (1 / ϑ) θ := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id θ).mul_const ϑ⁻¹
  have hp : HasDerivAt (fun x : ℝ ↦ (x / ϑ) ^ r) ((1 / ϑ) * r * (θ / ϑ) ^ (r - 1)) θ :=
    hq.rpow_const (Or.inl hdiv_pos.ne')
  have hl : HasDerivAt (fun x : ℝ ↦ (r * β - 3 / 2) * Real.log (x / ϑ))
      ((r * β - 3 / 2) * ((1 / ϑ) / (θ / ϑ))) θ :=
    (hq.log hdiv_pos.ne').const_mul (r * β - 3 / 2)
  have hder : (1 / ϑ) * r * (θ / ϑ) ^ (r - 1) - (r * β - 3 / 2) * ((1 / ϑ) / (θ / ϑ)) =
      r * ((θ / ϑ) ^ r - (β - 3 / (2 * r))) / θ := by
    rw [Real.rpow_sub hdiv_pos, Real.rpow_one]
    field_simp [hr, hϑ.ne', hθ.ne']
  rw [zeroSignalIASPenalty_def, ← hder]
  exact hp.sub hl

/-- Exact formula for `deriv (zeroSignalIASPenalty r β ϑ) θ` on $\theta \in (0, \infty)$. -/
theorem deriv_zeroSignalIASPenalty_eq {r β ϑ θ : ℝ}
    (hr : r ≠ 0) (hϑ : 0 < ϑ) (hθ : 0 < θ) :
    deriv (zeroSignalIASPenalty r β ϑ) θ = r * ((θ / ϑ) ^ r - (β - 3 / (2 * r))) / θ :=
  (hasDerivAt_zeroSignalIASPenalty hr hϑ hθ).deriv

/-- On $(0, \infty)$, `hybridBaselineTheta r β ϑ` is the unique stationary point of
`zeroSignalIASPenalty r β ϑ`. -/
theorem deriv_zeroSignalIASPenalty_eq_zero_iff {r β ϑ θ : ℝ}
    (hr : r ≠ 0) (hϑ : 0 < ϑ) (hroot : 0 < β - 3 / (2 * r)) (hθ : θ ∈ Ioi (0 : ℝ)) :
    deriv (zeroSignalIASPenalty r β ϑ) θ = 0 ↔ θ = hybridBaselineTheta r β ϑ := by
  have hθ_pos : 0 < θ := hθ
  have hdiv_pos : 0 < θ / ϑ := div_pos hθ_pos hϑ
  rw [deriv_zeroSignalIASPenalty_eq hr hϑ hθ_pos, div_eq_zero_iff]
  simp only [hθ_pos.ne', or_false, mul_eq_zero, hr, false_or, sub_eq_zero]
  constructor
  · intro hpow
    have hinv : θ / ϑ = (β - 3 / (2 * r)) ^ (1 / r) := by
      have h1 := congrArg (fun t : ℝ ↦ t ^ (1 / r)) hpow
      simpa [one_div, Real.rpow_rpow_inv hdiv_pos.le hr] using h1
    rw [hybridBaselineTheta_apply, ← hinv, mul_div_cancel₀ _ hϑ.ne']
  · intro hEq
    rw [hEq, hybridBaselineTheta_apply, mul_div_cancel_left₀ _ hϑ.ne', one_div,
      Real.rpow_inv_rpow hroot.le hr]

/-- Existence and uniqueness of the stationary point of `zeroSignalIASPenalty r β ϑ` on
$(0, \infty)$. -/
theorem existsUnique_deriv_zeroSignalIASPenalty_eq_zero {r β ϑ : ℝ}
    (hr : r ≠ 0) (hϑ : 0 < ϑ) (hroot : 0 < β - 3 / (2 * r)) :
    ∃! θ, θ ∈ Ioi (0 : ℝ) ∧ deriv (zeroSignalIASPenalty r β ϑ) θ = 0 :=
  ⟨hybridBaselineTheta r β ϑ,
    ⟨hybridBaselineTheta_pos hϑ hroot,
      (deriv_zeroSignalIASPenalty_eq_zero_iff hr hϑ hroot
        (hybridBaselineTheta_pos hϑ hroot)).mpr rfl⟩,
    fun _ ⟨hθ, hd⟩ ↦ (deriv_zeroSignalIASPenalty_eq_zero_iff hr hϑ hroot hθ).mp hd⟩

/-- Strict global minimality of `hybridBaselineTheta r β ϑ` for `zeroSignalIASPenalty r β ϑ` on
$(0, \infty)$. -/
theorem zeroSignalIASPenalty_strict_lt_of_ne {r β ϑ θ : ℝ}
    (hr : r ≠ 0) (hϑ : 0 < ϑ) (hroot : 0 < β - 3 / (2 * r)) (hθ : θ ∈ Ioi (0 : ℝ))
    (hne : θ ≠ hybridBaselineTheta r β ϑ) :
    zeroSignalIASPenalty r β ϑ (hybridBaselineTheta r β ϑ) < zeroSignalIASPenalty r β ϑ θ := by
  set c := β - 3 / (2 * r)
  set θ₀ := hybridBaselineTheta r β ϑ
  have hθ_pos : 0 < θ := hθ
  have hθ₀_pos : 0 < θ₀ := hybridBaselineTheta_pos hϑ hroot
  have hu_pos : 0 < θ / ϑ := div_pos hθ_pos hϑ
  have hu₀_pos : 0 < θ₀ / ϑ := div_pos hθ₀_pos hϑ
  have hu₀_pow : (θ₀ / ϑ) ^ r = c := by
    simp only [θ₀, hybridBaselineTheta_apply, mul_div_cancel_left₀ _ hϑ.ne', one_div,
      Real.rpow_inv_rpow hroot.le hr, c]
  have hpow_ne : (θ / ϑ) ^ r ≠ c := by
    intro hEq
    have hdiv_eq : θ / ϑ = θ₀ / ϑ :=
      (Real.rpow_left_inj hu_pos.le hu₀_pos.le hr).mp (hEq.trans hu₀_pow.symm)
    exact hne (mul_right_cancel₀ hϑ.ne' ((div_eq_div_iff hϑ.ne' hϑ.ne').mp hdiv_eq))
  set y := (θ / ϑ) ^ r / c
  have hy_pos : 0 < y := div_pos (Real.rpow_pos_of_pos hu_pos r) hroot
  have hy_ne : y ≠ 1 := fun h1 ↦ hpow_ne (by linarith [(div_eq_one_iff_eq hroot.ne').mp h1])
  have hlog_ne : Real.log y ≠ 0 := fun hlog ↦ hy_ne (by
    have h := congrArg Real.exp hlog
    rwa [Real.exp_log hy_pos, Real.exp_zero] at h)
  have hgap : 0 < y - 1 - Real.log y := by
    have hexp := Real.add_one_lt_exp hlog_ne
    rw [Real.exp_log hy_pos] at hexp
    linarith
  have hcoef : r * β - 3 / 2 = r * c := by
    simp only [c]; field_simp [hr]
  have hlog_sub : Real.log (θ / ϑ) - Real.log (θ₀ / ϑ) = Real.log y / r := by
    have hrpow_eq : r * (Real.log (θ / ϑ) - Real.log (θ₀ / ϑ)) = Real.log y := by
      rw [mul_sub, ← Real.log_rpow hu_pos, ← Real.log_rpow hu₀_pos, hu₀_pow,
        ← Real.log_div (Real.rpow_pos_of_pos hu_pos r).ne' hroot.ne']
    field_simp [hr]; linarith
  have hdiff : zeroSignalIASPenalty r β ϑ θ - zeroSignalIASPenalty r β ϑ θ₀ =
      c * (y - 1 - Real.log y) := by
    simp only [zeroSignalIASPenalty_apply]
    have hsub : (θ / ϑ) ^ r - (r * β - 3 / 2) * Real.log (θ / ϑ) -
        ((θ₀ / ϑ) ^ r - (r * β - 3 / 2) * Real.log (θ₀ / ϑ)) =
        ((θ / ϑ) ^ r - c) - (r * c) * (Real.log (θ / ϑ) - Real.log (θ₀ / ϑ)) := by
      rw [hu₀_pow, hcoef]; ring
    rw [hsub, hlog_sub]
    have hrc : r * c * (Real.log y / r) = c * Real.log y := by field_simp [hr]
    have hyc : c * y = (θ / ϑ) ^ r := mul_div_cancel₀ _ hroot.ne'
    linarith
  linarith [mul_pos hroot hgap]

/-- `hybridBaselineTheta r β ϑ` is a global minimizer of `zeroSignalIASPenalty r β ϑ` on
$(0, \infty)$. -/
theorem isMinOn_zeroSignalIASPenalty {r β ϑ : ℝ}
    (hr : r ≠ 0) (hϑ : 0 < ϑ) (hroot : 0 < β - 3 / (2 * r)) :
    IsMinOn (zeroSignalIASPenalty r β ϑ) (Ioi 0) (hybridBaselineTheta r β ϑ) := by
  intro θ hθ
  by_cases hne : θ = hybridBaselineTheta r β ϑ
  · rw [hne]; exact le_rfl
  · exact (zeroSignalIASPenalty_strict_lt_of_ne hr hϑ hroot hθ hne).le

/-- On $(0, \infty)$, $\theta$ minimizes `zeroSignalIASPenalty r β ϑ` if and only if
$\theta = \mathrm{hybridBaselineTheta}\ r\ \beta\ \vartheta$. -/
theorem isMinOn_zeroSignalIASPenalty_iff {r β ϑ θ : ℝ}
    (hr : r ≠ 0) (hϑ : 0 < ϑ) (hroot : 0 < β - 3 / (2 * r)) (hθ : θ ∈ Ioi (0 : ℝ)) :
    IsMinOn (zeroSignalIASPenalty r β ϑ) (Ioi 0) θ ↔ θ = hybridBaselineTheta r β ϑ := by
  constructor
  · intro hmin
    by_contra hne
    have hlt := zeroSignalIASPenalty_strict_lt_of_ne hr hϑ hroot hθ hne
    have hle : zeroSignalIASPenalty r β ϑ θ ≤
        zeroSignalIASPenalty r β ϑ (hybridBaselineTheta r β ϑ) :=
      hmin (hybridBaselineTheta_pos hϑ hroot)
    linarith
  · intro hEq
    rw [hEq]
    exact isMinOn_zeroSignalIASPenalty hr hϑ hroot

/-- Existence and uniqueness of the global minimizer of `zeroSignalIASPenalty r β ϑ` on
$(0, \infty)$. -/
theorem existsUnique_isMinOn_zeroSignalIASPenalty {r β ϑ : ℝ}
    (hr : r ≠ 0) (hϑ : 0 < ϑ) (hroot : 0 < β - 3 / (2 * r)) :
    ∃! θ, θ ∈ Ioi (0 : ℝ) ∧ IsMinOn (zeroSignalIASPenalty r β ϑ) (Ioi 0) θ :=
  ⟨hybridBaselineTheta r β ϑ,
    ⟨hybridBaselineTheta_pos hϑ hroot, isMinOn_zeroSignalIASPenalty hr hϑ hroot⟩,
    fun _ ⟨hθ, hm⟩ ↦ (isMinOn_zeroSignalIASPenalty_iff hr hϑ hroot hθ).mp hm⟩

/-- Hybrid IAS hypermodel compatibility between generalized-gamma hypermodels $(r_1, \beta_1,
\vartheta_1)$ and $(r_2, \beta_2, \vartheta_2)$: valid generalized-gamma parameters, positive
zero-signal baseline roots, finite marginal generalized-gamma expectations, coinciding zero-signal
baseline variances, and coinciding marginal expectations. -/
def IsHybridCompatible (r₁ β₁ ϑ₁ r₂ β₂ ϑ₂ : ℝ) : Prop :=
  0 < β₁ ∧ r₁ ≠ 0 ∧ 0 < ϑ₁ ∧ 0 < β₁ - 3 / (2 * r₁) ∧
  0 < β₂ ∧ r₂ ≠ 0 ∧ 0 < ϑ₂ ∧ 0 < β₂ - 3 / (2 * r₂) ∧
  Integrable id (TauCeti.Probability.generalizedGammaMeasure β₁ r₁ ϑ₁) ∧
  Integrable id (TauCeti.Probability.generalizedGammaMeasure β₂ r₂ ϑ₂) ∧
  hybridBaselineTheta r₁ β₁ ϑ₁ = hybridBaselineTheta r₂ β₂ ϑ₂ ∧
  ∫ θ, θ ∂TauCeti.Probability.generalizedGammaMeasure β₁ r₁ ϑ₁ =
    ∫ θ, θ ∂TauCeti.Probability.generalizedGammaMeasure β₂ r₂ ϑ₂

/-- Defining equivalence for `IsHybridCompatible`. -/
theorem isHybridCompatible_def (r₁ β₁ ϑ₁ r₂ β₂ ϑ₂ : ℝ) :
    IsHybridCompatible r₁ β₁ ϑ₁ r₂ β₂ ϑ₂ ↔
      0 < β₁ ∧ r₁ ≠ 0 ∧ 0 < ϑ₁ ∧ 0 < β₁ - 3 / (2 * r₁) ∧
      0 < β₂ ∧ r₂ ≠ 0 ∧ 0 < ϑ₂ ∧ 0 < β₂ - 3 / (2 * r₂) ∧
      Integrable id (TauCeti.Probability.generalizedGammaMeasure β₁ r₁ ϑ₁) ∧
      Integrable id (TauCeti.Probability.generalizedGammaMeasure β₂ r₂ ϑ₂) ∧
      hybridBaselineTheta r₁ β₁ ϑ₁ = hybridBaselineTheta r₂ β₂ ϑ₂ ∧
      ∫ θ, θ ∂TauCeti.Probability.generalizedGammaMeasure β₁ r₁ ϑ₁ =
        ∫ θ, θ ∂TauCeti.Probability.generalizedGammaMeasure β₂ r₂ ϑ₂ := by rfl

/-- Unfolding simp/grind equivalence for `IsHybridCompatible`. -/
@[simp, grind =]
theorem isHybridCompatible_iff (r₁ β₁ ϑ₁ r₂ β₂ ϑ₂ : ℝ) :
    IsHybridCompatible r₁ β₁ ϑ₁ r₂ β₂ ϑ₂ ↔
      0 < β₁ ∧ r₁ ≠ 0 ∧ 0 < ϑ₁ ∧ 0 < β₁ - 3 / (2 * r₁) ∧
      0 < β₂ ∧ r₂ ≠ 0 ∧ 0 < ϑ₂ ∧ 0 < β₂ - 3 / (2 * r₂) ∧
      Integrable id (TauCeti.Probability.generalizedGammaMeasure β₁ r₁ ϑ₁) ∧
      Integrable id (TauCeti.Probability.generalizedGammaMeasure β₂ r₂ ϑ₂) ∧
      hybridBaselineTheta r₁ β₁ ϑ₁ = hybridBaselineTheta r₂ β₂ ϑ₂ ∧
      ∫ θ, θ ∂TauCeti.Probability.generalizedGammaMeasure β₁ r₁ ϑ₁ =
        ∫ θ, θ ∂TauCeti.Probability.generalizedGammaMeasure β₂ r₂ ϑ₂ := by rfl

/-- Symmetry of `IsHybridCompatible`. -/
theorem isHybridCompatible_symm {r₁ β₁ ϑ₁ r₂ β₂ ϑ₂ : ℝ}
    (h : IsHybridCompatible r₁ β₁ ϑ₁ r₂ β₂ ϑ₂) :
    IsHybridCompatible r₂ β₂ ϑ₂ r₁ β₁ ϑ₁ := by
  rcases h with ⟨hb1, hr1, ht1, hrt1, hb2, hr2, ht2, hrt2, hi1, hi2, hbase, hint⟩
  exact ⟨hb2, hr2, ht2, hrt2, hb1, hr1, ht1, hrt1, hi2, hi1, hbase.symm, hint.symm⟩

/-- Commutativity equivalence for `IsHybridCompatible`. -/
theorem isHybridCompatible_comm (r₁ β₁ ϑ₁ r₂ β₂ ϑ₂ : ℝ) :
    IsHybridCompatible r₁ β₁ ϑ₁ r₂ β₂ ϑ₂ ↔ IsHybridCompatible r₂ β₂ ϑ₂ r₁ β₁ ϑ₁ :=
  ⟨isHybridCompatible_symm, isHybridCompatible_symm⟩

/-- Transitivity of `IsHybridCompatible`. -/
theorem isHybridCompatible_trans {r₁ β₁ ϑ₁ r₂ β₂ ϑ₂ r₃ β₃ ϑ₃ : ℝ}
    (h₁₂ : IsHybridCompatible r₁ β₁ ϑ₁ r₂ β₂ ϑ₂)
    (h₂₃ : IsHybridCompatible r₂ β₂ ϑ₂ r₃ β₃ ϑ₃) :
    IsHybridCompatible r₁ β₁ ϑ₁ r₃ β₃ ϑ₃ := by
  rcases h₁₂ with ⟨hb1, hr1, ht1, hrt1, _, _, _, _, hi1, _, hbase12, hint12⟩
  rcases h₂₃ with ⟨_, _, _, _, hb3, hr3, ht3, hrt3, _, hi3, hbase23, hint23⟩
  exact ⟨hb1, hr1, ht1, hrt1, hb3, hr3, ht3, hrt3, hi1, hi3,
    hbase12.trans hbase23, hint12.trans hint23⟩

/-- Reflexivity characterization for `IsHybridCompatible`. -/
theorem isHybridCompatible_self_iff (r β ϑ : ℝ) :
    IsHybridCompatible r β ϑ r β ϑ ↔
      0 < β ∧ r ≠ 0 ∧ 0 < ϑ ∧ 0 < β - 3 / (2 * r) ∧ 0 < β + r⁻¹ := by
  rw [isHybridCompatible_iff]
  constructor
  · rintro ⟨hβ, hr, hϑ, hroot, _, _, _, _, hint, -⟩
    exact ⟨hβ, hr, hϑ, hroot,
      (TauCeti.Probability.integrable_id_generalizedGammaMeasure_iff hβ hϑ).mp hint⟩
  · rintro ⟨hβ, hr, hϑ, hroot, hmean⟩
    have hint := (TauCeti.Probability.integrable_id_generalizedGammaMeasure_iff hβ hϑ).mpr hmean
    exact ⟨hβ, hr, hϑ, hroot, hβ, hr, hϑ, hroot, hint, hint, rfl, rfl⟩

/-- Reflexivity of `IsHybridCompatible` on valid finite-mean parameters. -/
theorem isHybridCompatible_refl {r β ϑ : ℝ} (hβ : 0 < β) (hr : r ≠ 0) (hϑ : 0 < ϑ)
    (hroot : 0 < β - 3 / (2 * r)) (hmean : 0 < β + r⁻¹) :
    IsHybridCompatible r β ϑ r β ϑ :=
  (isHybridCompatible_self_iff r β ϑ).mpr ⟨hβ, hr, hϑ, hroot, hmean⟩

/-- Explicit Gamma-function equivalence for `IsHybridCompatible`. -/
theorem isHybridCompatible_iff_gamma (r₁ β₁ ϑ₁ r₂ β₂ ϑ₂ : ℝ) :
    IsHybridCompatible r₁ β₁ ϑ₁ r₂ β₂ ϑ₂ ↔
      0 < β₁ ∧ r₁ ≠ 0 ∧ 0 < ϑ₁ ∧ 0 < β₁ - 3 / (2 * r₁) ∧ 0 < β₁ + r₁⁻¹ ∧
      0 < β₂ ∧ r₂ ≠ 0 ∧ 0 < ϑ₂ ∧ 0 < β₂ - 3 / (2 * r₂) ∧ 0 < β₂ + r₂⁻¹ ∧
      ϑ₁ * (β₁ - 3 / (2 * r₁)) ^ (1 / r₁) = ϑ₂ * (β₂ - 3 / (2 * r₂)) ^ (1 / r₂) ∧
      ϑ₁ * Real.Gamma (β₁ + 1 / r₁) / Real.Gamma β₁ =
        ϑ₂ * Real.Gamma (β₂ + 1 / r₂) / Real.Gamma β₂ := by
  rw [isHybridCompatible_iff]
  constructor
  · rintro ⟨hb1, hr1, ht1, hrt1, hb2, hr2, ht2, hrt2, hi1, hi2, hbase, hint⟩
    have hm1 := (TauCeti.Probability.integrable_id_generalizedGammaMeasure_iff hb1 ht1).mp hi1
    have hm2 := (TauCeti.Probability.integrable_id_generalizedGammaMeasure_iff hb2 ht2).mp hi2
    rw [TauCeti.Probability.integral_id_generalizedGammaMeasure hb1 hr1 ht1 hm1,
      TauCeti.Probability.integral_id_generalizedGammaMeasure hb2 hr2 ht2 hm2] at hint
    simp only [hybridBaselineTheta_apply] at hbase
    simp only [one_div] at hbase ⊢
    exact ⟨hb1, hr1, ht1, hrt1, hm1, hb2, hr2, ht2, hrt2, hm2, hbase, hint⟩
  · rintro ⟨hb1, hr1, ht1, hrt1, hm1, hb2, hr2, ht2, hrt2, hm2, hbase, hint⟩
    have hi1 := (TauCeti.Probability.integrable_id_generalizedGammaMeasure_iff hb1 ht1).mpr hm1
    have hi2 := (TauCeti.Probability.integrable_id_generalizedGammaMeasure_iff hb2 ht2).mpr hm2
    refine ⟨hb1, hr1, ht1, hrt1, hb2, hr2, ht2, hrt2, hi1, hi2, hbase, ?_⟩
    rw [TauCeti.Probability.integral_id_generalizedGammaMeasure hb1 hr1 ht1 hm1,
      TauCeti.Probability.integral_id_generalizedGammaMeasure hb2 hr2 ht2 hm2]
    simpa only [one_div] using hint

/-! ### Section 4.2: Phase I Gamma reference and closed-form hybrid parameter formulas -/

/-- Auxiliary ratio $m = 1 + 3 / (2 \eta)$ relating the Phase I marginal mean to the baseline
variance. -/
def hybridMeanToBaselineRatio (η : ℝ) : ℝ :=
  1 + 3 / (2 * η)

/-- Defining formula for `hybridMeanToBaselineRatio`. -/
theorem hybridMeanToBaselineRatio_def :
    hybridMeanToBaselineRatio = fun η ↦ 1 + 3 / (2 * η) := by rfl

/-- Pointwise evaluation of `hybridMeanToBaselineRatio`. -/
@[simp, grind =]
theorem hybridMeanToBaselineRatio_apply (η : ℝ) :
    hybridMeanToBaselineRatio η = 1 + 3 / (2 * η) := by rfl

/-- For $\eta > 0$, `hybridMeanToBaselineRatio η` is strictly greater than $1$. -/
theorem one_lt_hybridMeanToBaselineRatio {η : ℝ} (hη : 0 < η) :
    1 < hybridMeanToBaselineRatio η := by
  rw [hybridMeanToBaselineRatio_apply]
  linarith [div_pos (by norm_num : (0 : ℝ) < 3) (mul_pos two_pos hη)]

private lemma hybridMeanToBaselineRatio_sub_one (η : ℝ) :
    hybridMeanToBaselineRatio η - 1 = 3 / (2 * η) := by
  rw [hybridMeanToBaselineRatio_apply]; ring

private lemma mul_hybridMeanToBaselineRatio {η : ℝ} (hη : η ≠ 0) :
    η * hybridMeanToBaselineRatio η = η + 3 / 2 := by
  rw [hybridMeanToBaselineRatio_apply]; field_simp [hη]

/-- Phase I Gamma baseline variance at $r_1 = 1$, $\beta_1 = 3/2 + \eta$ equals
$\vartheta_1 \eta$. -/
theorem phaseOne_baselineTheta (η ϑ₁ : ℝ) :
    hybridBaselineTheta 1 (3 / 2 + η) ϑ₁ = ϑ₁ * η := by
  simp [hybridBaselineTheta_apply]

/-- Integrability of the Phase I Gamma identity map for $\eta > 0$ and $\vartheta_1 > 0$. -/
theorem phaseOne_integrable_id {η ϑ₁ : ℝ} (hη : 0 < η) (hϑ₁ : 0 < ϑ₁) :
    Integrable id (TauCeti.Probability.generalizedGammaMeasure (3 / 2 + η) 1 ϑ₁) :=
  (TauCeti.Probability.integrable_id_generalizedGammaMeasure_iff (by linarith) hϑ₁).mpr
    (by norm_num; linarith)

/-- Phase I Gamma marginal expectation at $r_1 = 1$, $\beta_1 = 3/2 + \eta$, $\vartheta_1 > 0$
equals $\vartheta_1 (\eta + 3 / 2)$. -/
theorem phaseOne_integral_id {η ϑ₁ : ℝ} (hη : 0 < η) (hϑ₁ : 0 < ϑ₁) :
    ∫ θ, θ ∂TauCeti.Probability.generalizedGammaMeasure (3 / 2 + η) 1 ϑ₁ =
      ϑ₁ * (η + 3 / 2) := by
  have hb : (0 : ℝ) < 3 / 2 + η := by linarith
  have hm : (0 : ℝ) < 3 / 2 + η + (1 : ℝ)⁻¹ := by norm_num; linarith
  rw [TauCeti.Probability.integral_id_generalizedGammaMeasure hb one_ne_zero hϑ₁ hm, inv_one,
    Real.Gamma_add_one hb.ne']
  have hG : Real.Gamma (3 / 2 + η) ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
  field_simp [hG]; ring

private theorem isHybridCompatible_phaseOne_iff {η ϑ₁ r β ϑ : ℝ}
    (hη : 0 < η) (hϑ₁ : 0 < ϑ₁) :
    IsHybridCompatible 1 (3 / 2 + η) ϑ₁ r β ϑ ↔
      0 < β ∧ r ≠ 0 ∧ 0 < ϑ ∧ 0 < β - 3 / (2 * r) ∧ 0 < β + r⁻¹ ∧
      ϑ * (β - 3 / (2 * r)) ^ (1 / r) = ϑ₁ * η ∧
      ϑ * Real.Gamma (β + 1 / r) / Real.Gamma β = ϑ₁ * (η + 3 / 2) := by
  have hb1 : (0 : ℝ) < 3 / 2 + η := by linarith
  have hrt1 : (0 : ℝ) < 3 / 2 + η - 3 / (2 * 1) := by linarith
  have hm1 : (0 : ℝ) < 3 / 2 + η + (1 : ℝ)⁻¹ := by norm_num; linarith
  have hG1 : Real.Gamma (3 / 2 + η) ≠ 0 := (Real.Gamma_pos_of_pos hb1).ne'
  have hphase_mean :
      ϑ₁ * Real.Gamma (3 / 2 + η + 1 / 1) / Real.Gamma (3 / 2 + η) = ϑ₁ * (η + 3 / 2) := by
    rw [div_one, Real.Gamma_add_one hb1.ne']
    field_simp [hG1]; ring
  rw [isHybridCompatible_iff_gamma]
  constructor
  · rintro ⟨_, _, _, _, _, hb2, hr2, ht2, hrt2, hm2, hbase, hint⟩
    refine ⟨hb2, hr2, ht2, hrt2, hm2, ?_, ?_⟩
    · simpa [phaseOne_baselineTheta] using hbase.symm
    · rw [← hint, hphase_mean]
  · rintro ⟨hb2, hr2, ht2, hrt2, hm2, hbase, hint⟩
    refine ⟨hb1, one_ne_zero, hϑ₁, hrt1, hm1, hb2, hr2, ht2, hrt2, hm2, ?_, ?_⟩
    · simpa [phaseOne_baselineTheta] using hbase.symm
    · rw [hphase_mean, hint]

/-! #### Case $r_2 = 1 / 2$ -/

/-- Closed-form Phase II shape parameter $\beta_2$ for $r_2 = 1 / 2$. -/
def hybridBetaHalf (η : ℝ) : ℝ :=
  (6 * hybridMeanToBaselineRatio η + 1 + √(48 * hybridMeanToBaselineRatio η + 1)) /
    (2 * (hybridMeanToBaselineRatio η - 1))

/-- Defining formula for `hybridBetaHalf`. -/
theorem hybridBetaHalf_def :
    hybridBetaHalf = fun η ↦
      (6 * hybridMeanToBaselineRatio η + 1 + √(48 * hybridMeanToBaselineRatio η + 1)) /
        (2 * (hybridMeanToBaselineRatio η - 1)) := by rfl

/-- Pointwise evaluation of `hybridBetaHalf`. -/
@[simp, grind =]
theorem hybridBetaHalf_apply (η : ℝ) :
    hybridBetaHalf η =
      (6 * hybridMeanToBaselineRatio η + 1 + √(48 * hybridMeanToBaselineRatio η + 1)) /
        (2 * (hybridMeanToBaselineRatio η - 1)) := by rfl

/-- Closed-form Phase II scale parameter $\vartheta_2$ for $r_2 = 1 / 2$. -/
def hybridVarthetaHalf (ϑ₁ η : ℝ) : ℝ :=
  ϑ₁ * (η / (hybridBetaHalf η - 3) ^ 2)

/-- Defining formula for `hybridVarthetaHalf`. -/
theorem hybridVarthetaHalf_def :
    hybridVarthetaHalf = fun ϑ₁ η ↦ ϑ₁ * (η / (hybridBetaHalf η - 3) ^ 2) := by rfl

/-- Pointwise evaluation of `hybridVarthetaHalf`. -/
@[simp, grind =]
theorem hybridVarthetaHalf_apply (ϑ₁ η : ℝ) :
    hybridVarthetaHalf ϑ₁ η = ϑ₁ * (η / (hybridBetaHalf η - 3) ^ 2) := by rfl

/-- For $\eta > 0$, `hybridBetaHalf η > 3` so its baseline root is positive. -/
theorem three_lt_hybridBetaHalf {η : ℝ} (hη : 0 < η) : 3 < hybridBetaHalf η := by
  set m := hybridMeanToBaselineRatio η
  have hm : 1 < m := one_lt_hybridMeanToBaselineRatio hη
  have hden : 0 < 2 * (m - 1) := by linarith
  have hsq : (0 : ℝ) < √(48 * m + 1) := Real.sqrt_pos.mpr (by linarith)
  rw [hybridBetaHalf_apply, lt_div_iff₀ hden]
  linarith

/-- For $\vartheta_1 > 0$ and $\eta > 0$, `hybridVarthetaHalf ϑ₁ η > 0`. -/
theorem hybridVarthetaHalf_pos {ϑ₁ η : ℝ} (hϑ₁ : 0 < ϑ₁) (hη : 0 < η) :
    0 < hybridVarthetaHalf ϑ₁ η := by
  have hβ : 0 < (hybridBetaHalf η - 3) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr (three_lt_hybridBetaHalf hη))
  rw [hybridVarthetaHalf_apply]
  exact mul_pos hϑ₁ (div_pos hη hβ)

private lemma gamma_add_two_div {β : ℝ} (hβ : 0 < β) :
    Real.Gamma (β + 2) / Real.Gamma β = β * (β + 1) := by
  have hβ1 : β + 1 ≠ 0 := by linarith
  have hG : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  rw [show β + 2 = (β + 1) + 1 by ring, Real.Gamma_add_one hβ1, Real.Gamma_add_one hβ.ne']
  field_simp [hG]

private lemma hybridBetaHalf_sq_eq {η : ℝ} (hη : 0 < η) :
    hybridBetaHalf η * (hybridBetaHalf η + 1) =
      hybridMeanToBaselineRatio η * (hybridBetaHalf η - 3) ^ 2 := by
  set m := hybridMeanToBaselineRatio η
  have hm : 1 < m := one_lt_hybridMeanToBaselineRatio hη
  have hm1_ne : m - 1 ≠ 0 := by linarith
  set s := √(48 * m + 1)
  have hs_sq : s ^ 2 = 48 * m + 1 := Real.sq_sqrt (by linarith)
  have hlin : 2 * (m - 1) * hybridBetaHalf η - (6 * m + 1) = s := by
    rw [hybridBetaHalf_apply]
    change 2 * (m - 1) * ((6 * m + 1 + s) / (2 * (m - 1))) - (6 * m + 1) = s
    field_simp [hm1_ne]; ring
  have hquad : (2 * (m - 1) * hybridBetaHalf η - (6 * m + 1)) ^ 2 = 48 * m + 1 := by
    rw [hlin, hs_sq]
  have hfac : 4 * (m - 1) *
      (m * (hybridBetaHalf η - 3) ^ 2 - hybridBetaHalf η * (hybridBetaHalf η + 1)) = 0 := by
    linarith
  rcases mul_eq_zero.mp hfac with hm0 | hEq
  · linarith
  · linarith

/-- **Existence and uniqueness for $r_2 = 1 / 2$**: a generalized-gamma hypermodel with
$r_2 = 1 / 2$ is hybrid-compatible with Phase I $(1, 3 / 2 + \eta, \vartheta_1)$ if and only if
$\beta_2 = \mathrm{hybridBetaHalf}\ \eta$ and $\vartheta_2 = \mathrm{hybridVarthetaHalf}\
\vartheta_1\ \eta$. -/
theorem isHybridCompatible_half_iff {η ϑ₁ β₂ ϑ₂ : ℝ} (hη : 0 < η) (hϑ₁ : 0 < ϑ₁) :
    IsHybridCompatible 1 (3 / 2 + η) ϑ₁ (1 / 2) β₂ ϑ₂ ↔
      β₂ = hybridBetaHalf η ∧ ϑ₂ = hybridVarthetaHalf ϑ₁ η := by
  rw [isHybridCompatible_phaseOne_iff hη hϑ₁]
  set m := hybridMeanToBaselineRatio η
  have hm : 1 < m := one_lt_hybridMeanToBaselineRatio hη
  have hmr : η * m = η + 3 / 2 := mul_hybridMeanToBaselineRatio hη.ne'
  constructor
  · rintro ⟨hb2, _, ht2, hrt2, _, hbase, hint⟩
    have h3 : 3 < β₂ := by linarith
    have hdiv1 : β₂ - 3 / (2 * (1 / 2 : ℝ)) = β₂ - 3 := by ring
    have hdiv2 : 1 / (1 / 2 : ℝ) = 2 := by norm_num
    rw [hdiv1, hdiv2, Real.rpow_two] at hbase
    rw [hdiv2, mul_div_assoc, gamma_add_two_div hb2] at hint
    have hsub_pos : 0 < (β₂ - 3) ^ 2 := sq_pos_of_pos (sub_pos.mpr h3)
    have hϑ₂_eq : ϑ₂ = ϑ₁ * (η / (β₂ - 3) ^ 2) := by
      have h1 := congrArg (· / (β₂ - 3) ^ 2) hbase
      simpa [mul_div_assoc, mul_div_cancel_right₀ _ hsub_pos.ne'] using h1
    have hquad_div : (β₂ * (β₂ + 1)) * (ϑ₁ * η) = (ϑ₁ * (η + 3 / 2)) * (β₂ - 3) ^ 2 := by
      rw [hϑ₂_eq] at hint
      have h2 := congrArg (· * (β₂ - 3) ^ 2) hint
      have h3' : ϑ₁ * (η / (β₂ - 3) ^ 2) * (β₂ * (β₂ + 1)) * (β₂ - 3) ^ 2 =
          β₂ * (β₂ + 1) * (ϑ₁ * η) := by field_simp [hsub_pos.ne']
      linarith
    have hprod_pos : 0 < ϑ₁ * η := mul_pos hϑ₁ hη
    have hquad_eq : β₂ * (β₂ + 1) = m * (β₂ - 3) ^ 2 := by
      apply mul_right_cancel₀ hprod_pos.ne'
      calc
        β₂ * (β₂ + 1) * (ϑ₁ * η) = ϑ₁ * (η + 3 / 2) * (β₂ - 3) ^ 2 := hquad_div
        _ = ϑ₁ * (η * m) * (β₂ - 3) ^ 2 := by rw [hmr]
        _ = m * (β₂ - 3) ^ 2 * (ϑ₁ * η) := by ring
    set s := √(48 * m + 1)
    have hs_sq : s ^ 2 = 48 * m + 1 := Real.sq_sqrt (by linarith)
    have hs_gt : 7 < s := by
      have h49 : (7 : ℝ) ^ 2 < 48 * m + 1 := by linarith
      exact Real.lt_sqrt_of_sq_lt h49
    have hsq_id : (2 * (m - 1) * β₂ - (6 * m + 1)) ^ 2 = s ^ 2 := by
      rw [hs_sq]; nlinarith [hquad_eq]
    have hcases := sq_eq_sq_iff_eq_or_eq_neg.mp hsq_id
    have hβ₂_eq : β₂ = hybridBetaHalf η := by
      rcases hcases with hpos | hneg
      · rw [hybridBetaHalf_apply]
        have hm1_ne : 2 * (m - 1) ≠ 0 := by linarith
        change β₂ = (6 * m + 1 + s) / (2 * (m - 1))
        rw [eq_div_iff hm1_ne]; linarith
      · exfalso
        have hgt : -7 < 2 * (m - 1) * β₂ - (6 * m + 1) := by nlinarith [hm, h3]
        linarith
    refine ⟨hβ₂_eq, ?_⟩
    rw [hϑ₂_eq, hβ₂_eq, hybridVarthetaHalf_apply]
  · rintro ⟨rfl, rfl⟩
    have h3 : 3 < hybridBetaHalf η := three_lt_hybridBetaHalf hη
    have hb2 : 0 < hybridBetaHalf η := by linarith
    have ht2 : 0 < hybridVarthetaHalf ϑ₁ η := hybridVarthetaHalf_pos hϑ₁ hη
    have hrt2 : 0 < hybridBetaHalf η - 3 / (2 * (1 / 2 : ℝ)) := by linarith
    have hm2 : 0 < hybridBetaHalf η + (1 / 2 : ℝ)⁻¹ := by
      rw [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num]; linarith
    refine ⟨hb2, by norm_num, ht2, hrt2, hm2, ?_, ?_⟩
    · have hsub_ne : (hybridBetaHalf η - 3) ^ 2 ≠ 0 :=
        (sq_pos_of_pos (sub_pos.mpr h3)).ne'
      rw [show hybridBetaHalf η - 3 / (2 * (1 / 2 : ℝ)) = hybridBetaHalf η - 3 by ring,
        show (1 / (1 / 2 : ℝ)) = 2 by norm_num, Real.rpow_two, hybridVarthetaHalf_apply]
      field_simp [hsub_ne]
    · have hsub_ne : (hybridBetaHalf η - 3) ^ 2 ≠ 0 :=
        (sq_pos_of_pos (sub_pos.mpr h3)).ne'
      rw [show (1 / (1 / 2 : ℝ)) = 2 by norm_num, mul_div_assoc, gamma_add_two_div hb2,
        hybridVarthetaHalf_apply, hybridBetaHalf_sq_eq hη]
      calc
        ϑ₁ * (η / (hybridBetaHalf η - 3) ^ 2) * (m * (hybridBetaHalf η - 3) ^ 2) =
            ϑ₁ * (η * m) := by field_simp [hsub_ne]
        _ = ϑ₁ * (η + 3 / 2) := by rw [hmr]

/-! #### Case $r_3 = -1 / 2$ and source discrepancies -/

/-- Closed-form Phase II shape parameter $\beta_3$ for $r_3 = -1 / 2$ (positive branch). -/
def hybridBetaNegHalf (η : ℝ) : ℝ :=
  (6 + 3 * hybridMeanToBaselineRatio η +
      √(hybridMeanToBaselineRatio η ^ 2 + 80 * hybridMeanToBaselineRatio η)) /
    (2 * (hybridMeanToBaselineRatio η - 1))

/-- Defining formula for `hybridBetaNegHalf`. -/
theorem hybridBetaNegHalf_def :
    hybridBetaNegHalf = fun η ↦
      (6 + 3 * hybridMeanToBaselineRatio η +
          √(hybridMeanToBaselineRatio η ^ 2 + 80 * hybridMeanToBaselineRatio η)) /
        (2 * (hybridMeanToBaselineRatio η - 1)) := by rfl

/-- Pointwise evaluation of `hybridBetaNegHalf`. -/
@[simp, grind =]
theorem hybridBetaNegHalf_apply (η : ℝ) :
    hybridBetaNegHalf η =
      (6 + 3 * hybridMeanToBaselineRatio η +
          √(hybridMeanToBaselineRatio η ^ 2 + 80 * hybridMeanToBaselineRatio η)) /
        (2 * (hybridMeanToBaselineRatio η - 1)) := by rfl

/-- Closed-form Phase II scale parameter $\vartheta_3$ for $r_3 = -1 / 2$. -/
def hybridVarthetaNegHalf (ϑ₁ η : ℝ) : ℝ :=
  ϑ₁ * η * (hybridBetaNegHalf η + 3) ^ 2

/-- Defining formula for `hybridVarthetaNegHalf`. -/
theorem hybridVarthetaNegHalf_def :
    hybridVarthetaNegHalf = fun ϑ₁ η ↦ ϑ₁ * η * (hybridBetaNegHalf η + 3) ^ 2 := by rfl

/-- Pointwise evaluation of `hybridVarthetaNegHalf`. -/
@[simp, grind =]
theorem hybridVarthetaNegHalf_apply (ϑ₁ η : ℝ) :
    hybridVarthetaNegHalf ϑ₁ η = ϑ₁ * η * (hybridBetaNegHalf η + 3) ^ 2 := by rfl

/-- For $\eta > 0$, `hybridBetaNegHalf η > 2` so the generalized-gamma expectation is finite. -/
theorem two_lt_hybridBetaNegHalf {η : ℝ} (hη : 0 < η) : 2 < hybridBetaNegHalf η := by
  set m := hybridMeanToBaselineRatio η
  have hm : 1 < m := one_lt_hybridMeanToBaselineRatio hη
  have hden : 0 < 2 * (m - 1) := by linarith
  have hsq_lt : (m - 10) ^ 2 < m ^ 2 + 80 * m := by nlinarith
  have hlt2 : m - 10 < √(m ^ 2 + 80 * m) := by
    rcases le_or_gt (m - 10) 0 with hle | hpos
    · exact lt_of_le_of_lt hle (Real.sqrt_pos.mpr (by nlinarith))
    · exact Real.lt_sqrt_of_sq_lt hsq_lt
  rw [hybridBetaNegHalf_apply, lt_div_iff₀ hden]
  change 2 * (2 * (m - 1)) < 6 + 3 * m + √(m ^ 2 + 80 * m)
  linarith

/-- For $\vartheta_1 > 0$ and $\eta > 0$, `hybridVarthetaNegHalf ϑ₁ η > 0`. -/
theorem hybridVarthetaNegHalf_pos {ϑ₁ η : ℝ} (hϑ₁ : 0 < ϑ₁) (hη : 0 < η) :
    0 < hybridVarthetaNegHalf ϑ₁ η := by
  have hβ := two_lt_hybridBetaNegHalf hη
  rw [hybridVarthetaNegHalf_apply]
  exact mul_pos (mul_pos hϑ₁ hη) (sq_pos_of_pos (by linarith))

private lemma gamma_sub_two_div {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≠ 1) (hβ₂ : β ≠ 2) :
    Real.Gamma (β - 2) / Real.Gamma β = 1 / ((β - 1) * (β - 2)) := by
  have hm1 : β - 1 ≠ 0 := sub_ne_zero.mpr hβ₁
  have hm2 : β - 2 ≠ 0 := sub_ne_zero.mpr hβ₂
  have h1 : Real.Gamma β = (β - 1) * Real.Gamma (β - 1) := by
    conv_lhs => rw [show β = (β - 1) + 1 by ring]
    exact Real.Gamma_add_one hm1
  have h2 : Real.Gamma (β - 1) = (β - 2) * Real.Gamma (β - 2) := by
    conv_lhs => rw [show β - 1 = (β - 2) + 1 by ring]
    exact Real.Gamma_add_one hm2
  have hrec : Real.Gamma β = (β - 1) * (β - 2) * Real.Gamma (β - 2) := by
    rw [h1, h2]; ring
  have hGpos : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ₀).ne'
  have hGm2 : Real.Gamma (β - 2) ≠ 0 := fun hz ↦ hGpos (by rw [hrec, hz, mul_zero])
  rw [hrec]
  field_simp [hm1, hm2, hGm2]

private lemma hybridBetaNegHalf_sq_eq {η : ℝ} (hη : 0 < η) :
    (hybridBetaNegHalf η + 3) ^ 2 =
      hybridMeanToBaselineRatio η * ((hybridBetaNegHalf η - 1) * (hybridBetaNegHalf η - 2)) := by
  set m := hybridMeanToBaselineRatio η
  have hm : 1 < m := one_lt_hybridMeanToBaselineRatio hη
  have hm1_ne : m - 1 ≠ 0 := by linarith
  set s := √(m ^ 2 + 80 * m)
  have hs_sq : s ^ 2 = m ^ 2 + 80 * m := Real.sq_sqrt (by nlinarith)
  have hlin : 2 * (m - 1) * hybridBetaNegHalf η - (6 + 3 * m) = s := by
    rw [hybridBetaNegHalf_apply]
    change 2 * (m - 1) * ((6 + 3 * m + s) / (2 * (m - 1))) - (6 + 3 * m) = s
    field_simp [hm1_ne]; ring
  have hquad : (2 * (m - 1) * hybridBetaNegHalf η - (6 + 3 * m)) ^ 2 = m ^ 2 + 80 * m := by
    rw [hlin, hs_sq]
  have hfac : 4 * (m - 1) * (m * ((hybridBetaNegHalf η - 1) * (hybridBetaNegHalf η - 2)) -
      (hybridBetaNegHalf η + 3) ^ 2) = 0 := by
    linarith
  rcases mul_eq_zero.mp hfac with hm0 | hEq
  · linarith
  · linarith

/-- **Existence and uniqueness for $r_3 = -1 / 2$**: a generalized-gamma hypermodel with
$r_3 = -1 / 2$ is hybrid-compatible with Phase I $(1, 3 / 2 + \eta, \vartheta_1)$ if and only if
$\beta_3 = \mathrm{hybridBetaNegHalf}\ \eta$ and $\vartheta_3 = \mathrm{hybridVarthetaNegHalf}\
\vartheta_1\ \eta$. -/
theorem isHybridCompatible_negHalf_iff {η ϑ₁ β₃ ϑ₃ : ℝ} (hη : 0 < η) (hϑ₁ : 0 < ϑ₁) :
    IsHybridCompatible 1 (3 / 2 + η) ϑ₁ (-1 / 2) β₃ ϑ₃ ↔
      β₃ = hybridBetaNegHalf η ∧ ϑ₃ = hybridVarthetaNegHalf ϑ₁ η := by
  rw [isHybridCompatible_phaseOne_iff hη hϑ₁]
  set m := hybridMeanToBaselineRatio η
  have hm : 1 < m := one_lt_hybridMeanToBaselineRatio hη
  have hmr : η * m = η + 3 / 2 := mul_hybridMeanToBaselineRatio hη.ne'
  constructor
  · rintro ⟨hb3, _, ht3, _, hm3, hbase, hint⟩
    have h2 : 2 < β₃ := by
      have hinv : (-1 / 2 : ℝ)⁻¹ = -2 := by norm_num
      linarith
    have hpos3 : 0 < β₃ + 3 := by linarith
    have hdiv1 : β₃ - 3 / (2 * (-1 / 2 : ℝ)) = β₃ + 3 := by ring
    have hdiv2 : 1 / (-1 / 2 : ℝ) = -2 := by norm_num
    rw [hdiv1, hdiv2, Real.rpow_neg hpos3.le, Real.rpow_two] at hbase
    rw [hdiv2, show β₃ + (-2 : ℝ) = β₃ - 2 by ring, mul_div_assoc,
      gamma_sub_two_div hb3 (by linarith) (by linarith)] at hint
    have hϑ₃_eq : ϑ₃ = ϑ₁ * η * (β₃ + 3) ^ 2 := by
      have hsq_ne : (β₃ + 3) ^ 2 ≠ 0 := (sq_pos_of_pos hpos3).ne'
      have h1 := congrArg (· * (β₃ + 3) ^ 2) hbase
      simpa [inv_mul_cancel_right₀ hsq_ne] using h1
    have hden_pos : 0 < (β₃ - 1) * (β₃ - 2) := mul_pos (by linarith) (by linarith)
    have hquad_div : (β₃ + 3) ^ 2 * (ϑ₁ * η) = ϑ₁ * (η + 3 / 2) * ((β₃ - 1) * (β₃ - 2)) := by
      rw [hϑ₃_eq] at hint
      have h2' := congrArg (· * ((β₃ - 1) * (β₃ - 2))) hint
      have h3' : ϑ₁ * η * (β₃ + 3) ^ 2 * (1 / ((β₃ - 1) * (β₃ - 2))) *
          ((β₃ - 1) * (β₃ - 2)) = (β₃ + 3) ^ 2 * (ϑ₁ * η) := by
        rw [one_div, inv_mul_cancel_right₀ hden_pos.ne']; ring
      linarith
    have hprod_pos : 0 < ϑ₁ * η := mul_pos hϑ₁ hη
    have hquad_eq : (β₃ + 3) ^ 2 = m * ((β₃ - 1) * (β₃ - 2)) := by
      apply mul_right_cancel₀ hprod_pos.ne'
      calc
        (β₃ + 3) ^ 2 * (ϑ₁ * η) = ϑ₁ * (η + 3 / 2) * ((β₃ - 1) * (β₃ - 2)) := hquad_div
        _ = ϑ₁ * (η * m) * ((β₃ - 1) * (β₃ - 2)) := by rw [hmr]
        _ = m * ((β₃ - 1) * (β₃ - 2)) * (ϑ₁ * η) := by ring
    set s := √(m ^ 2 + 80 * m)
    have hs_sq : s ^ 2 = m ^ 2 + 80 * m := Real.sq_sqrt (by nlinarith)
    have hs_gt : m + 8 < s := Real.lt_sqrt_of_sq_lt (by nlinarith)
    have hsq_id : (2 * (m - 1) * β₃ - (6 + 3 * m)) ^ 2 = s ^ 2 := by
      rw [hs_sq]; nlinarith [hquad_eq]
    have hβ₃_eq : β₃ = hybridBetaNegHalf η := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_id with hpos | hneg
      · rw [hybridBetaNegHalf_apply]
        have hm1_ne : 2 * (m - 1) ≠ 0 := by linarith
        change β₃ = (6 + 3 * m + s) / (2 * (m - 1))
        rw [eq_div_iff hm1_ne]; linarith
      · exfalso
        have hgt : -(m + 8) < 2 * (m - 1) * β₃ - (6 + 3 * m) := by nlinarith [hm, h2]
        linarith
    refine ⟨hβ₃_eq, ?_⟩
    rw [hϑ₃_eq, hβ₃_eq, hybridVarthetaNegHalf_apply]
  · rintro ⟨rfl, rfl⟩
    have h2 : 2 < hybridBetaNegHalf η := two_lt_hybridBetaNegHalf hη
    have hb3 : 0 < hybridBetaNegHalf η := by linarith
    have ht3 : 0 < hybridVarthetaNegHalf ϑ₁ η := hybridVarthetaNegHalf_pos hϑ₁ hη
    have hrt3 : 0 < hybridBetaNegHalf η - 3 / (2 * (-1 / 2 : ℝ)) := by linarith
    have hm3 : 0 < hybridBetaNegHalf η + (-1 / 2 : ℝ)⁻¹ := by
      rw [show (-1 / 2 : ℝ)⁻¹ = -2 by norm_num]; linarith
    have hpos3 : 0 < hybridBetaNegHalf η + 3 := by linarith
    refine ⟨hb3, by norm_num, ht3, hrt3, hm3, ?_, ?_⟩
    · rw [show hybridBetaNegHalf η - 3 / (2 * (-1 / 2 : ℝ)) = hybridBetaNegHalf η + 3 by ring,
        show (1 / (-1 / 2 : ℝ)) = -2 by norm_num, Real.rpow_neg hpos3.le, Real.rpow_two,
        hybridVarthetaNegHalf_apply]
      field_simp [(sq_pos_of_pos hpos3).ne']
    · have hden_ne : (hybridBetaNegHalf η - 1) * (hybridBetaNegHalf η - 2) ≠ 0 :=
        (mul_pos (by linarith) (by linarith)).ne'
      rw [show (1 / (-1 / 2 : ℝ)) = -2 by norm_num,
        show hybridBetaNegHalf η + (-2 : ℝ) = hybridBetaNegHalf η - 2 by ring, mul_div_assoc,
        gamma_sub_two_div hb3 (by linarith) (by linarith), hybridVarthetaNegHalf_apply,
        hybridBetaNegHalf_sq_eq hη]
      calc
        ϑ₁ * η * (m * ((hybridBetaNegHalf η - 1) * (hybridBetaNegHalf η - 2))) *
            (1 / ((hybridBetaNegHalf η - 1) * (hybridBetaNegHalf η - 2))) = ϑ₁ * (η * m) := by
          rw [mul_assoc (ϑ₁ * η), mul_assoc m, one_div, mul_inv_cancel₀ hden_ne, mul_one,
            mul_assoc]
        _ = ϑ₁ * (η + 3 / 2) := by rw [hmr]

/-- Exact equivalence characterizing when the displayed formula $\vartheta_3 = \vartheta_1 \eta
(\beta_2 + 3)^2$ (with subscript $\beta_2$ in place of $\beta_3$) satisfies hybrid baseline matching
and compatibility. -/
theorem isHybridCompatible_negHalf_displayed_iff {η ϑ₁ : ℝ} (hη : 0 < η) (hϑ₁ : 0 < ϑ₁) :
    IsHybridCompatible 1 (3 / 2 + η) ϑ₁ (-1 / 2) (hybridBetaNegHalf η)
        (ϑ₁ * η * (hybridBetaHalf η + 3) ^ 2) ↔
      hybridBetaHalf η = hybridBetaNegHalf η := by
  rw [isHybridCompatible_negHalf_iff hη hϑ₁]
  have h2 := two_lt_hybridBetaNegHalf hη
  have h3 := three_lt_hybridBetaHalf hη
  have hprod : 0 < ϑ₁ * η := mul_pos hϑ₁ hη
  simp only [true_and, hybridVarthetaNegHalf_apply]
  rw [mul_right_inj' hprod.ne', sq_eq_sq₀ (by linarith) (by linarith)]
  constructor <;> intro h <;> linarith

/-- For all $0 < \eta \le 3 / 5$ (the sparsity-promoting small-$\eta$ regime),
$\mathrm{hybridBetaNegHalf}\ \eta < \mathrm{hybridBetaHalf}\ \eta$. -/
theorem hybridBetaNegHalf_lt_hybridBetaHalf_of_le {η : ℝ} (hη : 0 < η) (hle : η ≤ 3 / 5) :
    hybridBetaNegHalf η < hybridBetaHalf η := by
  set m := hybridMeanToBaselineRatio η
  set β₂ := hybridBetaHalf η
  set β₃ := hybridBetaNegHalf η
  have hm : 1 < m := one_lt_hybridMeanToBaselineRatio hη
  have hm_ge : (7 : ℝ) / 2 ≤ m := by
    have hdiv : (5 : ℝ) / 3 ≤ 1 / η := by rw [le_div_iff₀ hη]; linarith
    rw [show m = 1 + 3 / 2 * (1 / η) by
      change hybridMeanToBaselineRatio η = 1 + 3 / 2 * (1 / η)
      rw [hybridMeanToBaselineRatio_apply]; ring]
    linarith
  have h3 : 3 < β₂ := three_lt_hybridBetaHalf hη
  have h2 : 2 < β₃ := two_lt_hybridBetaNegHalf hη
  have hhalf_eq : β₂ * (β₂ + 1) = m * (β₂ - 3) ^ 2 := hybridBetaHalf_sq_eq hη
  have hneg_eq : (β₃ + 3) ^ 2 = m * ((β₃ - 1) * (β₃ - 2)) := hybridBetaNegHalf_sq_eq hη
  have hsub_pos : 0 < (β₂ - 3) ^ 2 := sq_pos_of_pos (sub_pos.mpr h3)
  have hβ₂_le : β₂ ≤ 7 := by
    have hquad_le : (5 * β₂ - 9) * (β₂ - 7) ≤ 0 := by
      have : 2 * (β₂ * (β₂ + 1)) ≥ 7 * (β₂ - 3) ^ 2 := by nlinarith [hm_ge, hsub_pos]
      linarith
    have h5 : 0 < 5 * β₂ - 9 := by linarith
    nlinarith
  have hcubic : 0 < -2 * β₂ ^ 3 + 17 * β₂ ^ 2 + 2 * β₂ - 81 := by
    have hquad : 0 < 2 * (7 - β₂) * (β₂ - 3) + (77 - 9 * β₂) := by
      have hp1 : 0 ≤ (7 - β₂) * (β₂ - 3) := mul_nonneg (by linarith) (by linarith)
      linarith
    have hid : -2 * β₂ ^ 3 + 17 * β₂ ^ 2 + 2 * β₂ - 81 =
        (β₂ - 3) * (2 * (7 - β₂) * (β₂ - 3) + (77 - 9 * β₂)) + 24 := by ring
    rw [hid]
    linarith [mul_pos (sub_pos.mpr h3) hquad]
  have hq_pos : 0 < m * ((β₂ - 1) * (β₂ - 2)) - (β₂ + 3) ^ 2 := by
    have hid : (β₂ - 3) ^ 2 * (m * ((β₂ - 1) * (β₂ - 2)) - (β₂ + 3) ^ 2) =
        -2 * β₂ ^ 3 + 17 * β₂ ^ 2 + 2 * β₂ - 81 := by
      have hmul : m * (β₂ - 3) ^ 2 = β₂ * (β₂ + 1) := hhalf_eq.symm
      nlinarith [hmul]
    nlinarith [hid, hcubic, hsub_pos]
  have hfactor : (m - 1) * (β₂ - β₃) * (β₂ + β₃ - (3 * m + 6) / (m - 1)) =
      m * ((β₂ - 1) * (β₂ - 2)) - (β₂ + 3) ^ 2 := by
    have hm1 : m - 1 ≠ 0 := by linarith
    field_simp [hm1]
    linarith [hneg_eq]
  have hsum_pos : 0 < β₂ + β₃ - (3 * m + 6) / (m - 1) := by
    have hsum_eq : (m - 1) * (β₂ + β₃ - (3 * m + 6) / (m - 1)) =
        (m - 1) * β₂ + (m - 1) * β₃ - (3 * m + 6) := by
      have hm1 : m - 1 ≠ 0 := by linarith
      field_simp [hm1]
    have hlhs : 0 < (m - 1) * β₂ + (m - 1) * β₃ - (3 * m + 6) := by nlinarith [hm, h3, h2]
    nlinarith [hsum_eq, hlhs]
  have hprod : 0 < (m - 1) * (β₂ + β₃ - (3 * m + 6) / (m - 1)) := mul_pos (by linarith) hsum_pos
  nlinarith

/-- **Erratum counterexample (a), universal small-$\eta$ form**: for all $0 < \eta \le 3 / 5$ and
$\vartheta_1 > 0$, substituting $\beta_2$ into $\vartheta_3 = \vartheta_1 \eta (\beta_2 + 3)^2$
strictly exceeds `hybridVarthetaNegHalf ϑ₁ η`, violates baseline matching, and fails
`IsHybridCompatible`. -/
theorem erratum_negHalf_displayed_vartheta_of_le {η ϑ₁ : ℝ}
    (hη : 0 < η) (hle : η ≤ 3 / 5) (hϑ₁ : 0 < ϑ₁) :
    let ϑ₃d := ϑ₁ * η * (hybridBetaHalf η + 3) ^ 2
    hybridVarthetaNegHalf ϑ₁ η < ϑ₃d ∧
      hybridBaselineTheta (-1 / 2) (hybridBetaNegHalf η) ϑ₃d ≠ ϑ₁ * η ∧
      ¬ IsHybridCompatible 1 (3 / 2 + η) ϑ₁ (-1 / 2) (hybridBetaNegHalf η) ϑ₃d := by
  have hlt := hybridBetaNegHalf_lt_hybridBetaHalf_of_le hη hle
  have h2 := two_lt_hybridBetaNegHalf hη
  have hprod : 0 < ϑ₁ * η := mul_pos hϑ₁ hη
  have hpos3 : 0 < hybridBetaNegHalf η + 3 := by linarith
  have hsq : (hybridBetaNegHalf η + 3) ^ 2 < (hybridBetaHalf η + 3) ^ 2 := by nlinarith
  have hbase_gt : ϑ₁ * η < hybridBaselineTheta (-1 / 2) (hybridBetaNegHalf η)
      (ϑ₁ * η * (hybridBetaHalf η + 3) ^ 2) := by
    rw [hybridBaselineTheta_apply,
      show hybridBetaNegHalf η - 3 / (2 * (-1 / 2 : ℝ)) = hybridBetaNegHalf η + 3 by ring,
      show (1 / (-1 / 2 : ℝ)) = -2 by norm_num, Real.rpow_neg hpos3.le, Real.rpow_two]
    have hden_pos : 0 < (hybridBetaNegHalf η + 3) ^ 2 := sq_pos_of_pos hpos3
    rw [← div_eq_mul_inv, lt_div_iff₀ hden_pos]
    nlinarith
  refine ⟨by rw [hybridVarthetaNegHalf_apply]; nlinarith, hbase_gt.ne', ?_⟩
  rw [isHybridCompatible_negHalf_displayed_iff hη hϑ₁]
  exact hlt.ne'

/-- **Erratum counterexample (a), Table 1 instance**: at $\eta = 1/1000$, $\vartheta_1 = 5/100$,
$\beta_3 < 3 < \beta_2$, so the displayed formula $\vartheta_3 = \vartheta_1 \eta (\beta_2 + 3)^2$
fails baseline matching and fails `IsHybridCompatible`. -/
theorem erratum_negHalf_displayed_vartheta_tableOne :
    let η : ℝ := 1 / 1000
    let ϑ₁ : ℝ := 5 / 100
    let ϑ₃d := ϑ₁ * η * (hybridBetaHalf η + 3) ^ 2
    hybridBetaNegHalf η < 3 ∧ 3 < hybridBetaHalf η ∧
      hybridBaselineTheta (-1 / 2) (hybridBetaNegHalf η) ϑ₃d ≠ ϑ₁ * η ∧
      ¬ IsHybridCompatible 1 (3 / 2 + η) ϑ₁ (-1 / 2) (hybridBetaNegHalf η) ϑ₃d := by
  have hm : hybridMeanToBaselineRatio (1 / 1000) = 1501 := by
    rw [hybridMeanToBaselineRatio_apply]; norm_num
  have hrad_lt : √(1501 ^ 2 + 80 * 1501) < 1541 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hβ₃_lt : hybridBetaNegHalf (1 / 1000) < 3 := by
    rw [hybridBetaNegHalf_apply, hm, div_lt_iff₀ (by norm_num)]; linarith
  have h3 := three_lt_hybridBetaHalf (by norm_num : (0 : ℝ) < 1 / 1000)
  have herr := erratum_negHalf_displayed_vartheta_of_le
    (by norm_num : (0 : ℝ) < 1 / 1000) (by norm_num) (by norm_num : (0 : ℝ) < 5 / 100)
  exact ⟨hβ₃_lt, h3, herr.2.1, herr.2.2⟩

/-- Isolated accidental crossing where $\beta_2(\eta) = \beta_3(\eta)$ for some
$\eta \in (3/5, 75/94)$, showing why $\beta_2(\eta) \neq \beta_3(\eta)$ does not hold
universally for all $\eta > 0$. -/
theorem exists_hybridBetaHalf_eq_hybridBetaNegHalf :
    ∃ η ∈ Ioo (3 / 5 : ℝ) (75 / 94), hybridBetaHalf η = hybridBetaNegHalf η := by
  let f (η : ℝ) : ℝ := hybridBetaHalf η - hybridBetaNegHalf η
  have hm_35 : hybridMeanToBaselineRatio (3 / 5) = 7 / 2 := by
    rw [hybridMeanToBaselineRatio_apply]; norm_num
  have hm_75 : hybridMeanToBaselineRatio (75 / 94) = 72 / 25 := by
    rw [hybridMeanToBaselineRatio_apply]; norm_num
  have hf_pos : 0 < f (3 / 5) := by
    have h2 : hybridBetaHalf (3 / 5) = 7 := by
      rw [hybridBetaHalf_apply, hm_35, show (48 * (7 / 2) + 1 : ℝ) = 13 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      norm_num
    have h3 : hybridBetaNegHalf (3 / 5) < 7 := by
      have hrad : √((7 / 2 : ℝ) ^ 2 + 80 * (7 / 2)) < 35 / 2 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      rw [hybridBetaNegHalf_apply, hm_35, div_lt_iff₀ (by norm_num)]; linarith
    dsimp [f]; linarith
  have hf_neg : f (75 / 94) < 0 := by
    have h2 : hybridBetaHalf (75 / 94) = 8 := by
      rw [hybridBetaHalf_apply, hm_75, show (48 * (72 / 25) + 1 : ℝ) = (59 / 5) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      norm_num
    have h3 : 8 < hybridBetaNegHalf (75 / 94) := by
      have hrad : 386 / 25 < √((72 / 25 : ℝ) ^ 2 + 80 * (72 / 25)) :=
        Real.lt_sqrt_of_sq_lt (by norm_num)
      rw [hybridBetaNegHalf_apply, hm_75, lt_div_iff₀ (by norm_num)]; linarith
    dsimp [f]; linarith
  have hcont_m : ContinuousOn hybridMeanToBaselineRatio (Icc (3 / 5 : ℝ) (75 / 94)) := by
    refine ContinuousOn.add continuousOn_const (ContinuousOn.div continuousOn_const
      (continuousOn_const.mul continuousOn_id) fun x hx ↦ ?_)
    linarith [hx.1]
  have hne_m : ∀ x ∈ Icc (3 / 5 : ℝ) (75 / 94), 2 * (hybridMeanToBaselineRatio x - 1) ≠ 0 :=
    fun x hx ↦ by linarith [one_lt_hybridMeanToBaselineRatio (by linarith [hx.1] : 0 < x)]
  have hcont_2 : ContinuousOn hybridBetaHalf (Icc (3 / 5 : ℝ) (75 / 94)) := by
    refine ContinuousOn.div ?_ (continuousOn_const.mul (hcont_m.sub continuousOn_const)) hne_m
    exact ((continuousOn_const.mul hcont_m).add continuousOn_const).add
      (((continuousOn_const.mul hcont_m).add continuousOn_const).sqrt)
  have hcont_3 : ContinuousOn hybridBetaNegHalf (Icc (3 / 5 : ℝ) (75 / 94)) := by
    refine ContinuousOn.div ?_ (continuousOn_const.mul (hcont_m.sub continuousOn_const)) hne_m
    exact (continuousOn_const.add (continuousOn_const.mul hcont_m)).add
      (((hcont_m.pow 2).add (continuousOn_const.mul hcont_m)).sqrt)
  have hcont : ContinuousOn f (Icc (3 / 5 : ℝ) (75 / 94)) := hcont_2.sub hcont_3
  have hivt := intermediate_value_Icc' (by norm_num : (3 / 5 : ℝ) ≤ 75 / 94) hcont
    ⟨hf_neg.le, hf_pos.le⟩
  rcases hivt with ⟨η, hmem, hf0⟩
  have hη1 : η ≠ 3 / 5 := fun h ↦ by rw [h] at hf0; linarith
  have hη2 : η ≠ 75 / 94 := fun h ↦ by rw [h] at hf0; linarith
  exact ⟨η, ⟨lt_of_le_of_ne hmem.1 hη1.symm, lt_of_le_of_ne hmem.2 hη2⟩, sub_eq_zero.mp hf0⟩

/-- Minus branch of the quadratic formula for $\beta_3$ at $r_3 = -1 / 2$. -/
def hybridBetaNegHalfMinus (η : ℝ) : ℝ :=
  (6 + 3 * hybridMeanToBaselineRatio η -
      √(hybridMeanToBaselineRatio η ^ 2 + 80 * hybridMeanToBaselineRatio η)) /
    (2 * (hybridMeanToBaselineRatio η - 1))

/-- Defining formula for `hybridBetaNegHalfMinus`. -/
theorem hybridBetaNegHalfMinus_def :
    hybridBetaNegHalfMinus = fun η ↦
      (6 + 3 * hybridMeanToBaselineRatio η -
          √(hybridMeanToBaselineRatio η ^ 2 + 80 * hybridMeanToBaselineRatio η)) /
        (2 * (hybridMeanToBaselineRatio η - 1)) := by rfl

/-- Pointwise evaluation of `hybridBetaNegHalfMinus`. -/
@[simp, grind =]
theorem hybridBetaNegHalfMinus_apply (η : ℝ) :
    hybridBetaNegHalfMinus η =
      (6 + 3 * hybridMeanToBaselineRatio η -
          √(hybridMeanToBaselineRatio η ^ 2 + 80 * hybridMeanToBaselineRatio η)) /
        (2 * (hybridMeanToBaselineRatio η - 1)) := by rfl

/-- For every $\eta > 0$, the minus branch `hybridBetaNegHalfMinus η` is strictly less than $1$. -/
theorem hybridBetaNegHalfMinus_lt_one {η : ℝ} (hη : 0 < η) :
    hybridBetaNegHalfMinus η < 1 := by
  set m := hybridMeanToBaselineRatio η
  have hm : 1 < m := one_lt_hybridMeanToBaselineRatio hη
  have hden : 0 < 2 * (m - 1) := by linarith
  have hrad : m + 8 < √(m ^ 2 + 80 * m) := Real.lt_sqrt_of_sq_lt (by nlinarith)
  rw [hybridBetaNegHalfMinus_apply, div_lt_one hden]
  linarith

/-- Whenever `0 < hybridBetaNegHalfMinus η` and `0 < ϑ₃`, the generalized-gamma law has
infinite expectation. -/
theorem not_integrable_id_generalizedGammaMeasure_hybridBetaNegHalfMinus {η ϑ₃ : ℝ}
    (hη : 0 < η) (hpos : 0 < hybridBetaNegHalfMinus η) (hϑ₃ : 0 < ϑ₃) :
    ¬ Integrable id
      (TauCeti.Probability.generalizedGammaMeasure (hybridBetaNegHalfMinus η) (-1 / 2) ϑ₃) := by
  rw [TauCeti.Probability.integrable_id_generalizedGammaMeasure_iff hpos hϑ₃]
  have hlt := hybridBetaNegHalfMinus_lt_one hη
  have hinv : (-1 / 2 : ℝ)⁻¹ = -2 := by norm_num
  linarith

/-- For all $\eta > 0$ and all $\vartheta_1, \vartheta_3$, the minus branch
`hybridBetaNegHalfMinus η` is never hybrid-compatible with Phase I. -/
theorem not_isHybridCompatible_hybridBetaNegHalfMinus {η : ℝ} (hη : 0 < η) (ϑ₁ ϑ₃ : ℝ) :
    ¬ IsHybridCompatible 1 (3 / 2 + η) ϑ₁ (-1 / 2) (hybridBetaNegHalfMinus η) ϑ₃ := by
  intro h
  rcases (isHybridCompatible_iff _ _ _ _ _ _).mp h with ⟨_, _, _, _, hβ, _, hϑ₃, _, _, hi2, _⟩
  exact not_integrable_id_generalizedGammaMeasure_hybridBetaNegHalfMinus hη hβ hϑ₃ hi2

/-- **Erratum counterexample (b), Table 1 instance**: at $\eta = 1 / 1000$, the minus branch
$\beta_{3,-} \in (0, 1)$ is a valid generalized-gamma shape parameter that formally satisfies the
algebraic Gamma-ratio compatibility equation yet has infinite expectation and fails
`IsHybridCompatible`. -/
theorem erratum_negHalf_minusBranch_tableOne :
    let η : ℝ := 1 / 1000
    let β₃ := hybridBetaNegHalfMinus η
    0 < β₃ ∧ β₃ < 1 ∧ 0 < β₃ - 3 / (2 * (-1 / 2 : ℝ)) ∧
      Real.Gamma (β₃ - 2) / Real.Gamma β₃ =
        hybridMeanToBaselineRatio η * (β₃ + 3) ^ (-2 : ℤ) ∧
      (∀ ϑ₃, 0 < ϑ₃ → ¬ Integrable id
        (TauCeti.Probability.generalizedGammaMeasure β₃ (-1 / 2) ϑ₃)) ∧
      (∀ ϑ₁ ϑ₃, ¬ IsHybridCompatible 1 (3 / 2 + η) ϑ₁ (-1 / 2) β₃ ϑ₃) := by
  have hη : (0 : ℝ) < 1 / 1000 := by norm_num
  have hm : hybridMeanToBaselineRatio (1 / 1000) = 1501 := by
    rw [hybridMeanToBaselineRatio_apply]; norm_num
  have hrad_lt : √(1501 ^ 2 + 80 * 1501) < 1541 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  set β₃ := hybridBetaNegHalfMinus (1 / 1000)
  have hβ₃_pos : 0 < β₃ := by
    rw [show β₃ = hybridBetaNegHalfMinus (1 / 1000) from rfl, hybridBetaNegHalfMinus_apply, hm,
      lt_div_iff₀ (by norm_num)]
    linarith
  have hβ₃_lt : β₃ < 1 := hybridBetaNegHalfMinus_lt_one hη
  have hroot : 0 < β₃ - 3 / (2 * (-1 / 2 : ℝ)) := by linarith
  have hquad : (β₃ + 3) ^ 2 = 1501 * ((β₃ - 1) * (β₃ - 2)) := by
    have hs_sq : (√(1501 ^ 2 + 80 * 1501)) ^ 2 = 1501 ^ 2 + 80 * 1501 := Real.sq_sqrt (by norm_num)
    have hlin : 3000 * β₃ - 4509 = -√(1501 ^ 2 + 80 * 1501) := by
      rw [show β₃ = hybridBetaNegHalfMinus (1 / 1000) from rfl, hybridBetaNegHalfMinus_apply, hm]
      ring
    have hsq : (3000 * β₃ - 4509) ^ 2 = 1501 ^ 2 + 80 * 1501 := by rw [hlin, neg_sq, hs_sq]
    linarith
  have hgamma : Real.Gamma (β₃ - 2) / Real.Gamma β₃ =
      hybridMeanToBaselineRatio (1 / 1000) * (β₃ + 3) ^ (-2 : ℤ) := by
    rw [hm, gamma_sub_two_div hβ₃_pos hβ₃_lt.ne (by linarith), zpow_neg,
      show (β₃ + 3) ^ (2 : ℤ) = (β₃ + 3) ^ 2 by norm_cast, hquad]
    have hden_ne : (β₃ - 1) * (β₃ - 2) ≠ 0 :=
      (mul_pos_of_neg_of_neg (by linarith) (by linarith)).ne'
    field_simp [hden_ne]
  exact ⟨hβ₃_pos, hβ₃_lt, hroot, hgamma,
    fun ϑ₃ hϑ₃ ↦ not_integrable_id_generalizedGammaMeasure_hybridBetaNegHalfMinus hη hβ₃_pos hϑ₃,
    fun ϑ₁ ϑ₃ ↦ not_isHybridCompatible_hybridBetaNegHalfMinus hη ϑ₁ ϑ₃⟩

/-! #### Case $r_4 = -1$ -/

/-- Closed-form Phase II shape parameter $\beta_4$ for $r_4 = -1$. -/
def hybridBetaNegOne (η : ℝ) : ℝ :=
  1 + (5 / 3) * η

/-- Defining formula for `hybridBetaNegOne`. -/
theorem hybridBetaNegOne_def : hybridBetaNegOne = fun η ↦ 1 + (5 / 3) * η := by rfl

/-- Pointwise evaluation of `hybridBetaNegOne`. -/
@[simp, grind =]
theorem hybridBetaNegOne_apply (η : ℝ) : hybridBetaNegOne η = 1 + (5 / 3) * η := by rfl

/-- Closed-form Phase II scale parameter $\vartheta_4$ for $r_4 = -1$. -/
def hybridVarthetaNegOne (ϑ₁ η : ℝ) : ℝ :=
  ϑ₁ * η * (hybridBetaNegOne η + 3 / 2)

/-- Defining formula for `hybridVarthetaNegOne`. -/
theorem hybridVarthetaNegOne_def :
    hybridVarthetaNegOne = fun ϑ₁ η ↦ ϑ₁ * η * (hybridBetaNegOne η + 3 / 2) := by rfl

/-- Pointwise evaluation of `hybridVarthetaNegOne`. -/
@[simp, grind =]
theorem hybridVarthetaNegOne_apply (ϑ₁ η : ℝ) :
    hybridVarthetaNegOne ϑ₁ η = ϑ₁ * η * (hybridBetaNegOne η + 3 / 2) := by rfl

/-- For $\eta > 0$, `hybridBetaNegOne η > 1` so the inverse-gamma expectation is finite. -/
theorem one_lt_hybridBetaNegOne {η : ℝ} (hη : 0 < η) : 1 < hybridBetaNegOne η := by
  rw [hybridBetaNegOne_apply]; linarith

/-- For $\vartheta_1 > 0$ and $\eta > 0$, `hybridVarthetaNegOne ϑ₁ η > 0`. -/
theorem hybridVarthetaNegOne_pos {ϑ₁ η : ℝ} (hϑ₁ : 0 < ϑ₁) (hη : 0 < η) :
    0 < hybridVarthetaNegOne ϑ₁ η := by
  have hβ := one_lt_hybridBetaNegOne hη
  rw [hybridVarthetaNegOne_apply]
  exact mul_pos (mul_pos hϑ₁ hη) (by linarith)

private lemma gamma_sub_one_div {β : ℝ} (hβ : 1 < β) :
    Real.Gamma (β - 1) / Real.Gamma β = 1 / (β - 1) := by
  have hm1 : β - 1 ≠ 0 := by linarith
  have hGpos : Real.Gamma (β - 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  conv_lhs => rhs; rw [show β = (β - 1) + 1 by ring, Real.Gamma_add_one hm1]
  field_simp [hm1, hGpos]

/-- **Existence and uniqueness for $r_4 = -1$**: a generalized-gamma hypermodel with
$r_4 = -1$ is hybrid-compatible with Phase I $(1, 3 / 2 + \eta, \vartheta_1)$ if and only if
$\beta_4 = \mathrm{hybridBetaNegOne}\ \eta$ and $\vartheta_4 = \mathrm{hybridVarthetaNegOne}\
\vartheta_1\ \eta$. -/
theorem isHybridCompatible_negOne_iff {η ϑ₁ β₄ ϑ₄ : ℝ} (hη : 0 < η) (hϑ₁ : 0 < ϑ₁) :
    IsHybridCompatible 1 (3 / 2 + η) ϑ₁ (-1) β₄ ϑ₄ ↔
      β₄ = hybridBetaNegOne η ∧ ϑ₄ = hybridVarthetaNegOne ϑ₁ η := by
  rw [isHybridCompatible_phaseOne_iff hη hϑ₁]
  constructor
  · rintro ⟨_, _, _, _, hm4, hbase, hint⟩
    have h1 : 1 < β₄ := by
      have hinv : (-1 : ℝ)⁻¹ = -1 := by norm_num
      linarith
    have hpos4 : 0 < β₄ + 3 / 2 := by linarith
    have hdiv1 : β₄ - 3 / (2 * (-1 : ℝ)) = β₄ + 3 / 2 := by ring
    have hdiv2 : 1 / (-1 : ℝ) = -1 := by norm_num
    rw [hdiv1, hdiv2, Real.rpow_neg_one] at hbase
    rw [hdiv2, show β₄ + (-1 : ℝ) = β₄ - 1 by ring, mul_div_assoc,
      gamma_sub_one_div h1] at hint
    have hϑ₄_eq : ϑ₄ = ϑ₁ * η * (β₄ + 3 / 2) := by
      have h1' := congrArg (· * (β₄ + 3 / 2)) hbase
      simpa [mul_assoc, inv_mul_cancel_right₀ hpos4.ne'] using h1'
    have hlin_div : (β₄ + 3 / 2) * (ϑ₁ * η) = ϑ₁ * (η + 3 / 2) * (β₄ - 1) := by
      rw [hϑ₄_eq] at hint
      have h2' := congrArg (· * (β₄ - 1)) hint
      have h3' : ϑ₁ * η * (β₄ + 3 / 2) * (1 / (β₄ - 1)) * (β₄ - 1) =
          (β₄ + 3 / 2) * (ϑ₁ * η) := by field_simp [(sub_pos.mpr h1).ne']
      linarith
    have hprod_pos : 0 < ϑ₁ * η := mul_pos hϑ₁ hη
    have hlin : (β₄ + 3 / 2) * η = (η + 3 / 2) * (β₄ - 1) := by
      apply mul_right_cancel₀ hϑ₁.ne'
      linarith
    have hβ₄_eq : β₄ = hybridBetaNegOne η := by
      rw [hybridBetaNegOne_apply]; linarith
    refine ⟨hβ₄_eq, ?_⟩
    rw [hϑ₄_eq, hβ₄_eq, hybridVarthetaNegOne_apply]
  · rintro ⟨rfl, rfl⟩
    have h1 : 1 < hybridBetaNegOne η := one_lt_hybridBetaNegOne hη
    have hb4 : 0 < hybridBetaNegOne η := by linarith
    have ht4 : 0 < hybridVarthetaNegOne ϑ₁ η := hybridVarthetaNegOne_pos hϑ₁ hη
    have hrt4 : 0 < hybridBetaNegOne η - 3 / (2 * (-1 : ℝ)) := by linarith
    have hm4 : 0 < hybridBetaNegOne η + (-1 : ℝ)⁻¹ := by
      rw [show (-1 : ℝ)⁻¹ = -1 by norm_num]; linarith
    have hpos4 : 0 < hybridBetaNegOne η + 3 / 2 := by linarith
    refine ⟨hb4, by norm_num, ht4, hrt4, hm4, ?_, ?_⟩
    · rw [show hybridBetaNegOne η - 3 / (2 * (-1 : ℝ)) = hybridBetaNegOne η + 3 / 2 by ring,
        show (1 / (-1 : ℝ)) = -1 by norm_num, Real.rpow_neg_one, hybridVarthetaNegOne_apply]
      field_simp [hpos4.ne']
    · rw [show (1 / (-1 : ℝ)) = -1 by norm_num,
        show hybridBetaNegOne η + (-1 : ℝ) = hybridBetaNegOne η - 1 by ring,
        mul_div_assoc, gamma_sub_one_div h1, hybridVarthetaNegOne_apply, hybridBetaNegOne_apply]
      field_simp [hη.ne']; ring

/-! ### Section 4.2: IAS stopping criterion and Table 1 numerical verification -/

/-- Relative Euclidean change $\|\theta^{t-1} - \theta^t\| / \|\theta^{t-1}\|$ between consecutive
IAS variance iterates. -/
def iasRelativeStepChange {n : ℕ} (θPrev θCurr : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖θPrev - θCurr‖ / ‖θPrev‖

/-- Defining formula for `iasRelativeStepChange`. -/
theorem iasRelativeStepChange_def {n : ℕ} :
    (iasRelativeStepChange (n := n)) = fun θPrev θCurr ↦ ‖θPrev - θCurr‖ / ‖θPrev‖ := by rfl

/-- Pointwise evaluation of `iasRelativeStepChange`. -/
@[simp, grind =]
theorem iasRelativeStepChange_apply {n : ℕ} (θPrev θCurr : EuclideanSpace ℝ (Fin n)) :
    iasRelativeStepChange θPrev θCurr = ‖θPrev - θCurr‖ / ‖θPrev‖ := by rfl

/-- Nonnegativity of `iasRelativeStepChange`. -/
theorem iasRelativeStepChange_nonneg {n : ℕ} (θPrev θCurr : EuclideanSpace ℝ (Fin n)) :
    0 ≤ iasRelativeStepChange θPrev θCurr :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Zero step change at identical nonzero iterates. -/
theorem iasRelativeStepChange_self {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    iasRelativeStepChange θ θ = 0 := by
  simp [iasRelativeStepChange_apply]

/-- Positive homogeneity of `iasRelativeStepChange` under nonzero scalar multiplication. -/
theorem iasRelativeStepChange_smul {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (θPrev θCurr : EuclideanSpace ℝ (Fin n)) :
    iasRelativeStepChange (c • θPrev) (c • θCurr) = iasRelativeStepChange θPrev θCurr := by
  simp only [iasRelativeStepChange_apply, ← smul_sub, norm_smul, Real.norm_eq_abs]
  rw [mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]

/-- Guarded IAS convergence stopping criterion: $\theta^{t-1} \neq 0$ and
$\|\theta^{t-1} - \theta^t\| / \|\theta^{t-1}\| < \mathrm{tol}$. -/
def IsBelowIASStoppingTol {n : ℕ} (tol : ℝ) (θPrev θCurr : EuclideanSpace ℝ (Fin n)) : Prop :=
  θPrev ≠ 0 ∧ iasRelativeStepChange θPrev θCurr < tol

/-- Defining equivalence for `IsBelowIASStoppingTol`. -/
theorem isBelowIASStoppingTol_def {n : ℕ} (tol : ℝ) (θPrev θCurr : EuclideanSpace ℝ (Fin n)) :
    IsBelowIASStoppingTol tol θPrev θCurr ↔
      θPrev ≠ 0 ∧ iasRelativeStepChange θPrev θCurr < tol := by rfl

/-- Unfolding simp/grind equivalence for `IsBelowIASStoppingTol`. -/
@[simp, grind =]
theorem isBelowIASStoppingTol_iff {n : ℕ} (tol : ℝ) (θPrev θCurr : EuclideanSpace ℝ (Fin n)) :
    IsBelowIASStoppingTol tol θPrev θCurr ↔
      θPrev ≠ 0 ∧ iasRelativeStepChange θPrev θCurr < tol := by rfl

/-- Equivalent norm-product form of `IsBelowIASStoppingTol`. -/
theorem isBelowIASStoppingTol_iff_norm_sub_lt {n : ℕ} (tol : ℝ)
    (θPrev θCurr : EuclideanSpace ℝ (Fin n)) :
    IsBelowIASStoppingTol tol θPrev θCurr ↔ θPrev ≠ 0 ∧ ‖θPrev - θCurr‖ < tol * ‖θPrev‖ := by
  rw [isBelowIASStoppingTol_iff, iasRelativeStepChange_apply]
  exact and_congr_right fun hne ↦ div_lt_iff₀ (norm_pos_iff.mpr hne)

/-- Fixed points satisfy `IsBelowIASStoppingTol` for any positive tolerance. -/
theorem isBelowIASStoppingTol_self {n : ℕ} {tol : ℝ} (htol : 0 < tol)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ≠ 0) :
    IsBelowIASStoppingTol tol θ θ :=
  ⟨hθ, by simpa using htol⟩

/-- Verified tight enclosure bounds for Table 1 at $\eta = 1 / 1000$ and $\vartheta_1 = 5 / 100$,
together with pairwise hybrid compatibility across all four hypermodels. -/
theorem tableOne_bounds :
    let η : ℝ := 1 / 1000
    let ϑ₁ : ℝ := 5 / 100
    3 / 2 + η = 1.501 ∧
      (3.0918 < hybridBetaHalf η ∧ hybridBetaHalf η < 3.0919) ∧
      (2.0164 < hybridBetaNegHalf η ∧ hybridBetaNegHalf η < 2.0166) ∧
      (1.0016 < hybridBetaNegOne η ∧ hybridBetaNegOne η < 1.0017) ∧
      (5.93e-3 < hybridVarthetaHalf ϑ₁ η ∧ hybridVarthetaHalf ϑ₁ η < 5.94e-3) ∧
      (1.258e-3 < hybridVarthetaNegHalf ϑ₁ η ∧ hybridVarthetaNegHalf ϑ₁ η < 1.259e-3) ∧
      (1.250e-4 < hybridVarthetaNegOne ϑ₁ η ∧ hybridVarthetaNegOne ϑ₁ η < 1.251e-4) ∧
      IsHybridCompatible 1 (3 / 2 + η) ϑ₁ (1 / 2)
        (hybridBetaHalf η) (hybridVarthetaHalf ϑ₁ η) ∧
      IsHybridCompatible 1 (3 / 2 + η) ϑ₁ (-1 / 2)
        (hybridBetaNegHalf η) (hybridVarthetaNegHalf ϑ₁ η) ∧
      IsHybridCompatible 1 (3 / 2 + η) ϑ₁ (-1)
        (hybridBetaNegOne η) (hybridVarthetaNegOne ϑ₁ η) := by
  have hη : (0 : ℝ) < 1 / 1000 := by norm_num
  have hϑ₁ : (0 : ℝ) < 5 / 100 := by norm_num
  have hm : hybridMeanToBaselineRatio (1 / 1000) = 1501 := by
    rw [hybridMeanToBaselineRatio_apply]; norm_num
  have hs2_lo : (268.41 : ℝ) < √72049 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs2_hi : √72049 < (268.43 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hβ₂_eq : hybridBetaHalf (1 / 1000) = (9007 + √72049) / 3000 := by
    rw [hybridBetaHalf_apply, hm]; norm_num
  have hβ₂_lo : 3.0918 < hybridBetaHalf (1 / 1000) := by rw [hβ₂_eq]; linarith
  have hβ₂_hi : hybridBetaHalf (1 / 1000) < 3.0919 := by rw [hβ₂_eq]; linarith
  have hβ₂_sub : hybridBetaHalf (1 / 1000) - 3 = (7 + √72049) / 3000 := by
    rw [hβ₂_eq]; ring
  have hϑ₂_eq : hybridVarthetaHalf (5 / 100) (1 / 1000) = 450 / (7 + √72049) ^ 2 := by
    rw [hybridVarthetaHalf_apply, hβ₂_sub]
    have hden_ne : 7 + √72049 ≠ 0 := by positivity
    field_simp [hden_ne]; ring
  have hden2_pos : 0 < (7 + √72049) ^ 2 := by positivity
  have hϑ₂_lo : 5.93e-3 < hybridVarthetaHalf (5 / 100) (1 / 1000) := by
    rw [hϑ₂_eq, lt_div_iff₀ hden2_pos]
    have hsq : (7 + √72049) ^ 2 < (7 + 268.43 : ℝ) ^ 2 := by nlinarith
    linarith
  have hϑ₂_hi : hybridVarthetaHalf (5 / 100) (1 / 1000) < 5.94e-3 := by
    rw [hϑ₂_eq, div_lt_iff₀ hden2_pos]
    have hsq : (7 + 268.41 : ℝ) ^ 2 < (7 + √72049) ^ 2 := by nlinarith
    linarith
  have hs3_lo : (1540.48 : ℝ) < √2373081 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs3_hi : √2373081 < (1540.49 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hβ₃_eq : hybridBetaNegHalf (1 / 1000) = (4509 + √2373081) / 3000 := by
    rw [hybridBetaNegHalf_apply, hm]; norm_num
  have hβ₃_lo : 2.0164 < hybridBetaNegHalf (1 / 1000) := by rw [hβ₃_eq]; linarith
  have hβ₃_hi : hybridBetaNegHalf (1 / 1000) < 2.0166 := by rw [hβ₃_eq]; linarith
  have hϑ₃_eq : hybridVarthetaNegHalf (5 / 100) (1 / 1000) =
      (5 / 100000) * (hybridBetaNegHalf (1 / 1000) + 3) ^ 2 := by
    rw [hybridVarthetaNegHalf_apply]; ring
  have hϑ₃_lo : 1.258e-3 < hybridVarthetaNegHalf (5 / 100) (1 / 1000) := by
    rw [hϑ₃_eq]; nlinarith
  have hϑ₃_hi : hybridVarthetaNegHalf (5 / 100) (1 / 1000) < 1.259e-3 := by
    rw [hϑ₃_eq]; nlinarith
  have hβ₄ : hybridBetaNegOne (1 / 1000) = 601 / 600 := by
    rw [hybridBetaNegOne_apply]; norm_num
  have hϑ₄ : hybridVarthetaNegOne (5 / 100) (1 / 1000) = 1501 / 12000000 := by
    rw [hybridVarthetaNegOne_apply, hβ₄]; norm_num
  exact ⟨by norm_num, ⟨hβ₂_lo, hβ₂_hi⟩, ⟨hβ₃_lo, hβ₃_hi⟩,
    ⟨by rw [hβ₄]; norm_num, by rw [hβ₄]; norm_num⟩,
    ⟨hϑ₂_lo, hϑ₂_hi⟩, ⟨hϑ₃_lo, hϑ₃_hi⟩,
    ⟨by rw [hϑ₄]; norm_num, by rw [hϑ₄]; norm_num⟩,
    (isHybridCompatible_half_iff hη hϑ₁).mpr ⟨rfl, rfl⟩,
    (isHybridCompatible_negHalf_iff hη hϑ₁).mpr ⟨rfl, rfl⟩,
    (isHybridCompatible_negOne_iff hη hϑ₁).mpr ⟨rfl, rfl⟩⟩

/-- Exact rational value of `hybridVarthetaNegOne` at Table 1's parameters, showing that Table 1's
printed value $1.2308 \times 10^{-4}$ differs from the compatibility value
$1501 / 12000000 \approx 1.2508 \times 10^{-4}$. -/
theorem tableOne_varthetaNegOne_ne_printed :
    hybridVarthetaNegOne (5 / 100) (1 / 1000) = 1501 / 12000000 ∧
      (1.2308e-4 : ℝ) ≠ hybridVarthetaNegOne (5 / 100) (1 / 1000) := by
  have hval : hybridVarthetaNegOne (5 / 100) (1 / 1000) = 1501 / 12000000 := by
    rw [hybridVarthetaNegOne_apply, hybridBetaNegOne_apply]; norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

end Papers.arxiv_2303_16988
