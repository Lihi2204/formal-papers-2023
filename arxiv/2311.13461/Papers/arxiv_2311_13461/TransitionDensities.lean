module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max-Olivier Hongler, Renaud Rivier, "An
   exact bandit model for the risk-volatility tradeoff", arXiv:2311.13461,
   https://arxiv.org/abs/2311.13461. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.StationaryFokkerPlanck
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2311_13461.Defs
public import Papers.arxiv_2311_13461.MeasureChangeODE
public import Papers.arxiv_2311_13461.OptimalAllocation

import PaperLib.Probability.StochasticCalculus.Girsanov
import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
import PaperLib.Probability.StochasticCalculus.ItoProcess
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket
import PaperLib.Probability.StochasticCalculus.StochasticExponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2311_13461.KaratzasDynkin
import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Transition Densities, Girsanov Law, and Laplace Formulas for the DMPS Diffusion

This module formalizes the transition probability densities, moments, Doob Radon–Nikodym
derivatives, forward Fokker–Planck PDEs, Girsanov–Itô stochastic law identification, and Section 5
Laplace/Karatzas-condition formulas of Max-Olivier Hongler and Renaud Rivier, *An exact bandit
model for the risk-volatility tradeoff* (`arXiv:2311.13461v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers.

## Main declarations

* `Papers.«arxiv-2311.13461».bmTransitionDensity`,
  `Papers.«arxiv-2311.13461».dmpsTransitionDensity`,
  `Papers.«arxiv-2311.13461».paperPrintedDmpsTransitionDensity`,
  `Papers.«arxiv-2311.13461».doobRadonNikodym`: transition probability densities of the pure
  Brownian and DMPS diffusions, printed DMPS density candidate, and Doob measure-change
  Radon–Nikodym ratio.
* `Papers.«arxiv-2311.13461».integral_bmTransitionDensity_eq_one`,
  `Papers.«arxiv-2311.13461».integral_mul_bmTransitionDensity_eq_zero`,
  `Papers.«arxiv-2311.13461».integral_sq_mul_bmTransitionDensity_eq`,
  `Papers.«arxiv-2311.13461».integral_dmpsTransitionDensity_eq_one`,
  `Papers.«arxiv-2311.13461».integral_mul_dmpsTransitionDensity_eq_zero`,
  `Papers.«arxiv-2311.13461».integral_sq_mul_dmpsTransitionDensity_eq`: probability
  normalization, zero mean, and exact second moments $t \sigma_1^2$ and
  $\sigma_2^2(t + 2\Gamma t^2)$.
* `Papers.«arxiv-2311.13461».dmpsTransitionDensity_div_bmTransitionDensity_eq`,
  `Papers.«arxiv-2311.13461».hasDerivAt_bmTransitionDensity_fokkerPlanck`,
  `Papers.«arxiv-2311.13461».hasDerivAt_dmpsTransitionDensity_fokkerPlanck`: Doob Radon–Nikodym
  density ratio and forward Fokker–Planck equations.
* `Papers.«arxiv-2311.13461».errata_paperPrintedDmpsTransitionDensity_sq_moment`,
  `Papers.«arxiv-2311.13461».errata_paperPrintedDmpsTransitionDensity_ne`,
  `Papers.«arxiv-2311.13461».errata_paperPrintedDmpsTransitionDensity_not_fokkerPlanck`: explicit
  refutation of the printed $\sigma_2^2 \sqrt{2\Gamma}\,t$ Gaussian mean shift.
* `Papers.«arxiv-2311.13461».hasLaw_bmArmProcess`,
  `Papers.«arxiv-2311.13461».hasLaw_bmArmProcess_withDensity`,
  `Papers.«arxiv-2311.13461».hasLaw_dmpsArmProcess`: marginal distributions of the Brownian and
  DMPS SDE solutions derived via Girsanov's theorem and Itô's formula on
  $\ln \cosh(A X_t)$.
* `Papers.«arxiv-2311.13461».laplaceTransform`,
  `Papers.«arxiv-2311.13461».paperPrintedLaplaceDiffAtZero`,
  `Papers.«arxiv-2311.13461».gittinsIndexDiff_at_zero_laplace`,
  `Papers.«arxiv-2311.13461».errata_laplaceDiffAtZero_ne`,
  `Papers.«arxiv-2311.13461».dmps_not_satisfiesKaratzasDriftCondition_of_half_le`,
  `Papers.«arxiv-2311.13461».dmps_satisfiesLocalKaratzasCondition`: exact Section 5 Laplace
  representation at $x = 0$, erratum counterexample for the omitted reciprocal-rate factors,
  counterexample to the global Karatzas condition for $\Gamma \ge \alpha / 2$, and proof of the
  local Karatzas condition for all $\alpha, \Gamma > 0$.

## Source correspondence

* `BAND_MR.tex:225-290` (`\label{TPD-BM}`, `\label{TPD-DMPS}`, `\label{TWOMOM}`):
  `bmTransitionDensity`, `dmpsTransitionDensity`, `doobRadonNikodym`, moment identities,
  `dmpsTransitionDensity_div_bmTransitionDensity_eq`, and forward Fokker–Planck PDEs.
* `BAND_MR.tex:233, 245`: `paperPrintedDmpsTransitionDensity` and errata counterexamples.
* `BAND_MR.tex:1088-1121` (`\label{equ:KARACONDI_local}`): `laplaceTransform`,
  `paperPrintedLaplaceDiffAtZero`, `gittinsIndexDiff_at_zero_laplace`,
  `errata_laplaceDiffAtZero_ne`, `dmps_not_satisfiesKaratzasDriftCondition_of_half_le`,
  `dmps_satisfiesLocalKaratzasCondition`.

## Formalization notes

1. In `arXiv:2311.13461v1` (`BAND_MR.tex:233, 245`), the shifted Gaussian means in the DMPS
   transition density are printed as $\pm \sigma_2^2 \sqrt{2\Gamma}\,t$ instead of
   $\pm \sigma_2 \sqrt{2\Gamma}\,t$, giving second moment $\sigma_2^2(t + 2\sigma_2^2\Gamma t^2)$
   and failing the forward Fokker–Planck equation.
2. In `arXiv:2311.13461v1` (`BAND_MR.tex:1088-1090`), the Laplace representation of $\Delta(0)$
   prints prefactors $\frac{2}{\sigma_2^2}$ and $\frac{2}{\sigma_1^2}$ instead of
   $\frac{1}{\sigma_2^2 B}$ and $\frac{2}{\sigma_1^2 B_0}$.
3. In `arXiv:2311.13461v1` (`BAND_MR.tex:1116`), the global Karatzas condition is stated for
   $\Gamma / \alpha < 2$ instead of $\Gamma / \alpha < 1 / 2$; at $x = 0$,
   $\alpha - m'(0) = \alpha - 2\Gamma \le 0$ whenever $\alpha / 2 \le \Gamma$.
-/

public section

namespace Papers.arxiv_2311_13461

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 1. Transition densities, moments, Radon–Nikodym ratio, and Fokker–Planck PDEs -/

/-- Transition probability density $p_{\mathrm{BM}}(t, x \mid 0) =
\frac{1}{\sqrt{2\pi\sigma_1^2 t}} \exp\!\left(-\frac{x^2}{2\sigma_1^2 t}\right)$ of driftless
Brownian motion $\mathrm{d}X_t = \sigma_1\,\mathrm{d}W_t$ starting at $0$. -/
noncomputable def bmTransitionDensity (σ₁ t x : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal 0 (σ₁ ^ 2 * t).toNNReal x

theorem bmTransitionDensity_def (σ₁ t : ℝ) :
    bmTransitionDensity σ₁ t =
      fun x ↦ ProbabilityTheory.gaussianPDFReal 0 (σ₁ ^ 2 * t).toNNReal x := by rfl

@[simp, grind =]
theorem bmTransitionDensity_apply (σ₁ t x : ℝ) :
    bmTransitionDensity σ₁ t x =
      ProbabilityTheory.gaussianPDFReal 0 (σ₁ ^ 2 * t).toNNReal x := by rfl

/-- Transition probability density of the non-Gaussian DMPS diffusion starting at $0$:
the equal-weight symmetric Gaussian mixture $\frac{1}{2}\bigl(\mathcal{N}(\sigma_2\sqrt{2\Gamma}t,
\sigma_2^2 t) + \mathcal{N}(-\sigma_2\sqrt{2\Gamma}t, \sigma_2^2 t)\bigr)$. -/
noncomputable def dmpsTransitionDensity (σ₂ Γ t x : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (ProbabilityTheory.gaussianPDFReal (σ₂ * Real.sqrt (2 * Γ) * t) (σ₂ ^ 2 * t).toNNReal x +
      ProbabilityTheory.gaussianPDFReal
        (-(σ₂ * Real.sqrt (2 * Γ) * t)) (σ₂ ^ 2 * t).toNNReal x)

theorem dmpsTransitionDensity_def (σ₂ Γ t : ℝ) :
    dmpsTransitionDensity σ₂ Γ t = fun x ↦ (1 / 2 : ℝ) *
      (ProbabilityTheory.gaussianPDFReal (σ₂ * Real.sqrt (2 * Γ) * t) (σ₂ ^ 2 * t).toNNReal x +
        ProbabilityTheory.gaussianPDFReal
          (-(σ₂ * Real.sqrt (2 * Γ) * t)) (σ₂ ^ 2 * t).toNNReal x) := by rfl

@[simp, grind =]
theorem dmpsTransitionDensity_apply (σ₂ Γ t x : ℝ) :
    dmpsTransitionDensity σ₂ Γ t x = (1 / 2 : ℝ) *
      (ProbabilityTheory.gaussianPDFReal (σ₂ * Real.sqrt (2 * Γ) * t) (σ₂ ^ 2 * t).toNNReal x +
        ProbabilityTheory.gaussianPDFReal
          (-(σ₂ * Real.sqrt (2 * Γ) * t)) (σ₂ ^ 2 * t).toNNReal x) := by rfl

/-- Transition density formula with shifted means $\pm \sigma_2^2 \sqrt{2\Gamma}\,t$ as printed in
the source preprint, retained for explicit counterexample verification. -/
noncomputable def paperPrintedDmpsTransitionDensity (σ₂ Γ t x : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (ProbabilityTheory.gaussianPDFReal
        (σ₂ ^ 2 * Real.sqrt (2 * Γ) * t) (σ₂ ^ 2 * t).toNNReal x +
      ProbabilityTheory.gaussianPDFReal
        (-(σ₂ ^ 2 * Real.sqrt (2 * Γ) * t)) (σ₂ ^ 2 * t).toNNReal x)

theorem paperPrintedDmpsTransitionDensity_def (σ₂ Γ t : ℝ) :
    paperPrintedDmpsTransitionDensity σ₂ Γ t = fun x ↦ (1 / 2 : ℝ) *
      (ProbabilityTheory.gaussianPDFReal
          (σ₂ ^ 2 * Real.sqrt (2 * Γ) * t) (σ₂ ^ 2 * t).toNNReal x +
        ProbabilityTheory.gaussianPDFReal
          (-(σ₂ ^ 2 * Real.sqrt (2 * Γ) * t)) (σ₂ ^ 2 * t).toNNReal x) := by rfl

@[simp, grind =]
theorem paperPrintedDmpsTransitionDensity_apply (σ₂ Γ t x : ℝ) :
    paperPrintedDmpsTransitionDensity σ₂ Γ t x = (1 / 2 : ℝ) *
      (ProbabilityTheory.gaussianPDFReal
          (σ₂ ^ 2 * Real.sqrt (2 * Γ) * t) (σ₂ ^ 2 * t).toNNReal x +
        ProbabilityTheory.gaussianPDFReal
          (-(σ₂ ^ 2 * Real.sqrt (2 * Γ) * t)) (σ₂ ^ 2 * t).toNNReal x) := by rfl

/-- Doob $h$-transform Radon–Nikodym ratio $e^{-\Gamma t}\frac{F(x)}{F(x_0)}$ relating the
transition density of the modified diffusion to that of the underlying diffusion. -/
noncomputable def doobRadonNikodym (Γ t : ℝ) (F : ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  Real.exp (-Γ * t) * (F x / F x₀)

theorem doobRadonNikodym_def (Γ t : ℝ) (F : ℝ → ℝ) (x₀ : ℝ) :
    doobRadonNikodym Γ t F x₀ = fun x ↦ Real.exp (-Γ * t) * (F x / F x₀) := by rfl

@[simp, grind =]
theorem doobRadonNikodym_apply (Γ t : ℝ) (F : ℝ → ℝ) (x₀ x : ℝ) :
    doobRadonNikodym Γ t F x₀ x = Real.exp (-Γ * t) * (F x / F x₀) := by rfl

private lemma toNNReal_sq_mul_ne_zero {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    (σ ^ 2 * t).toNNReal ≠ 0 := by
  have hpos : 0 < σ ^ 2 * t := by positivity
  exact (Real.toNNReal_pos.mpr hpos).ne'

private lemma coe_toNNReal_sq_mul {σ t : ℝ} (ht : 0 ≤ t) :
    ((σ ^ 2 * t).toNNReal : ℝ) = σ ^ 2 * t :=
  Real.coe_toNNReal _ (mul_nonneg (sq_nonneg σ) ht)

/-- Explicit Gaussian formula for `bmTransitionDensity` when $t > 0$. -/
theorem bmTransitionDensity_eq {σ₁ t : ℝ} (ht : 0 < t) (x : ℝ) :
    bmTransitionDensity σ₁ t x =
      (Real.sqrt (2 * Real.pi * σ₁ ^ 2 * t))⁻¹ * Real.exp (-x ^ 2 / (2 * σ₁ ^ 2 * t)) := by
  rw [bmTransitionDensity_apply, gaussianPDFReal_def, coe_toNNReal_sq_mul ht.le]
  simp only [sub_zero]
  ring_nf

/-- Strict positivity of `bmTransitionDensity` for $\sigma_1 > 0$ and $t > 0$. -/
theorem bmTransitionDensity_pos {σ₁ t : ℝ} (hσ₁ : 0 < σ₁) (ht : 0 < t) (x : ℝ) :
    0 < bmTransitionDensity σ₁ t x :=
  gaussianPDFReal_pos 0 (σ₁ ^ 2 * t).toNNReal x (toNNReal_sq_mul_ne_zero hσ₁ ht)

/-- Strict positivity of `dmpsTransitionDensity` for $\sigma_2 > 0$ and $t > 0$. -/
theorem dmpsTransitionDensity_pos {σ₂ : ℝ} (hσ₂ : 0 < σ₂) (Γ : ℝ) {t : ℝ} (ht : 0 < t)
    (x : ℝ) : 0 < dmpsTransitionDensity σ₂ Γ t x := by
  have hv := toNNReal_sq_mul_ne_zero hσ₂ ht
  rw [dmpsTransitionDensity_apply]
  exact mul_pos (by norm_num) (add_pos (gaussianPDFReal_pos _ _ x hv)
    (gaussianPDFReal_pos _ _ x hv))

/-- Explicit hyperbolic-cosine product formula for `dmpsTransitionDensity` when $\sigma_2 > 0$,
$\Gamma \ge 0$, and $t > 0$. -/
theorem dmpsTransitionDensity_eq {σ₂ Γ t : ℝ} (hσ₂ : 0 < σ₂) (hΓ : 0 ≤ Γ) (ht : 0 < t)
    (x : ℝ) :
    dmpsTransitionDensity σ₂ Γ t x =
      (Real.sqrt (2 * Real.pi * σ₂ ^ 2 * t))⁻¹ *
        Real.exp (-Γ * t - x ^ 2 / (2 * σ₂ ^ 2 * t)) * Real.cosh (dmpsRateA σ₂ Γ * x) := by
  have hsq : Real.sqrt (2 * Γ) ^ 2 = 2 * Γ := Real.sq_sqrt (by positivity)
  have hsplit1 : -(x - σ₂ * Real.sqrt (2 * Γ) * t) ^ 2 / (2 * (σ₂ ^ 2 * t)) =
      (-Γ * t - x ^ 2 / (2 * σ₂ ^ 2 * t)) + dmpsRateA σ₂ Γ * x := by
    rw [dmpsRateA_apply]
    field_simp [hσ₂.ne', ht.ne']
    linear_combination -t ^ 2 * σ₂ ^ 2 * hsq
  have hsplit2 : -(x - -(σ₂ * Real.sqrt (2 * Γ) * t)) ^ 2 / (2 * (σ₂ ^ 2 * t)) =
      (-Γ * t - x ^ 2 / (2 * σ₂ ^ 2 * t)) + -(dmpsRateA σ₂ Γ * x) := by
    rw [dmpsRateA_apply]
    field_simp [hσ₂.ne', ht.ne']
    linear_combination -t ^ 2 * σ₂ ^ 2 * hsq
  simp only [dmpsTransitionDensity_apply, gaussianPDFReal_def, coe_toNNReal_sq_mul ht.le]
  rw [hsplit1, hsplit2, Real.exp_add, Real.exp_add, Real.cosh_eq]
  rw [show 2 * Real.pi * (σ₂ ^ 2 * t) = 2 * Real.pi * σ₂ ^ 2 * t by ring]
  ring

/-- Radon–Nikodym ratio `dmpsTransitionDensity / bmTransitionDensity` equals `doobRadonNikodym`
with harmonic profile `dmpsDoobF σ₂ Γ` starting from $x_0 = 0$. -/
theorem dmpsTransitionDensity_div_bmTransitionDensity_eq {σ₂ Γ t : ℝ}
    (hσ₂ : 0 < σ₂) (hΓ : 0 ≤ Γ) (ht : 0 < t) (x : ℝ) :
    dmpsTransitionDensity σ₂ Γ t x / bmTransitionDensity σ₂ t x =
      doobRadonNikodym Γ t (dmpsDoobF σ₂ Γ) 0 x := by
  rw [dmpsTransitionDensity_eq hσ₂ hΓ ht x, bmTransitionDensity_eq ht x,
    doobRadonNikodym_apply, dmpsDoobF_apply, dmpsDoobF_apply, mul_zero, Real.cosh_zero, div_one]
  have hexp : Real.exp (-Γ * t - x ^ 2 / (2 * σ₂ ^ 2 * t)) =
      Real.exp (-Γ * t) * Real.exp (-x ^ 2 / (2 * σ₂ ^ 2 * t)) := by
    rw [sub_eq_add_neg, Real.exp_add, neg_div]
  have hsqrt_ne : (Real.sqrt (2 * Real.pi * σ₂ ^ 2 * t))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [hexp]
  field_simp [hsqrt_ne, (Real.exp_pos (-x ^ 2 / (2 * σ₂ ^ 2 * t))).ne']

private lemma integrable_mul_gaussianPDFReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun x : ℝ ↦ x * gaussianPDFReal μ v x) volume := by
  have hid : Integrable (fun x : ℝ ↦ x) (gaussianReal μ v) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  rw [gaussianReal_of_var_ne_zero _ hv,
    integrable_withDensity_iff (measurable_gaussianPDF μ v)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hid
  refine hid.congr (.of_forall fun x ↦ ?_)
  simp

private lemma integrable_sq_mul_gaussianPDFReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun x : ℝ ↦ x ^ 2 * gaussianPDFReal μ v x) volume := by
  have hid2 : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal μ v) := memLp_id_gaussianReal 2
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal μ v) :=
    (memLp_two_iff_integrable_sq measurable_id'.aestronglyMeasurable).mp hid2
  rw [gaussianReal_of_var_ne_zero _ hv,
    integrable_withDensity_iff (measurable_gaussianPDF μ v)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hsq
  refine hsq.congr (.of_forall fun x ↦ ?_)
  simp

private lemma integral_mul_gaussianPDFReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, x * gaussianPDFReal μ v x = μ := by
  have h := integral_gaussianReal_eq_integral_smul (μ := μ) (v := v) (f := id) hv
  simp only [integral_id_gaussianReal, id_eq, smul_eq_mul] at h
  rw [integral_congr_ae (.of_forall fun x ↦ mul_comm x _), ← h]

private lemma integral_sq_mul_gaussianPDFReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, x ^ 2 * gaussianPDFReal μ v x = μ ^ 2 + v := by
  have hmem : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal μ v) := memLp_id_gaussianReal 2
  have hvar := variance_eq_sub hmem
  rw [variance_fun_id_gaussianReal, integral_id_gaussianReal] at hvar
  have h2 : ∫ x, x ^ 2 ∂(gaussianReal μ v) = μ ^ 2 + v := by
    have hpow : (∫ x, ((fun y : ℝ ↦ y) ^ 2) x ∂gaussianReal μ v) =
        ∫ x, x ^ 2 ∂gaussianReal μ v := rfl
    rw [hpow] at hvar
    linarith
  have hsmul :=
    integral_gaussianReal_eq_integral_smul (μ := μ) (v := v) (f := fun x : ℝ ↦ x ^ 2) hv
  simp only [smul_eq_mul] at hsmul
  rw [hsmul] at h2
  rw [← h2]
  exact integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)

private lemma integral_symm_gaussian_mixture_eq_one (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, (1 / 2 : ℝ) * (gaussianPDFReal m v x + gaussianPDFReal (-m) v x) = 1 := by
  rw [integral_const_mul,
    integral_add (integrable_gaussianPDFReal m v) (integrable_gaussianPDFReal (-m) v),
    integral_gaussianPDFReal_eq_one m hv, integral_gaussianPDFReal_eq_one (-m) hv]
  norm_num

private lemma integral_mul_symm_gaussian_mixture_eq_zero (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, x * ((1 / 2 : ℝ) * (gaussianPDFReal m v x + gaussianPDFReal (-m) v x)) = 0 := by
  have heq :
      (fun x : ℝ ↦ x * ((1 / 2 : ℝ) * (gaussianPDFReal m v x + gaussianPDFReal (-m) v x))) =
      fun x ↦ (1 / 2 : ℝ) * (x * gaussianPDFReal m v x + x * gaussianPDFReal (-m) v x) :=
    funext fun x ↦ by ring
  rw [heq, integral_const_mul,
    integral_add (integrable_mul_gaussianPDFReal m hv) (integrable_mul_gaussianPDFReal (-m) hv),
    integral_mul_gaussianPDFReal m hv, integral_mul_gaussianPDFReal (-m) hv]
  ring

private lemma integral_sq_mul_symm_gaussian_mixture_eq (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, x ^ 2 * ((1 / 2 : ℝ) * (gaussianPDFReal m v x + gaussianPDFReal (-m) v x)) =
      m ^ 2 + v := by
  have heq : (fun x : ℝ ↦
        x ^ 2 * ((1 / 2 : ℝ) * (gaussianPDFReal m v x + gaussianPDFReal (-m) v x))) =
      fun x ↦ (1 / 2 : ℝ) * (x ^ 2 * gaussianPDFReal m v x + x ^ 2 * gaussianPDFReal (-m) v x) :=
    funext fun x ↦ by ring
  rw [heq, integral_const_mul,
    integral_add (integrable_sq_mul_gaussianPDFReal m hv)
      (integrable_sq_mul_gaussianPDFReal (-m) hv),
    integral_sq_mul_gaussianPDFReal m hv, integral_sq_mul_gaussianPDFReal (-m) hv]
  ring

/-- `bmTransitionDensity σ₁ t` integrates to $1$ over $\mathbb{R}$ when $\sigma_1 > 0$ and
$t > 0$. -/
theorem integral_bmTransitionDensity_eq_one {σ₁ t : ℝ} (hσ₁ : 0 < σ₁) (ht : 0 < t) :
    ∫ x, bmTransitionDensity σ₁ t x = 1 := by
  simpa [bmTransitionDensity_def] using
    integral_gaussianPDFReal_eq_one 0 (toNNReal_sq_mul_ne_zero hσ₁ ht)

/-- First moment $\int_{\mathbb{R}} x\,p_{\mathrm{BM}}(t, x \mid 0)\,\mathrm{d}x = 0$ of the
Brownian transition density. -/
theorem integral_mul_bmTransitionDensity_eq_zero {σ₁ t : ℝ} (hσ₁ : 0 < σ₁) (ht : 0 < t) :
    ∫ x, x * bmTransitionDensity σ₁ t x = 0 := by
  simpa [bmTransitionDensity_def] using
    integral_mul_gaussianPDFReal 0 (toNNReal_sq_mul_ne_zero hσ₁ ht)

/-- Second moment $\int_{\mathbb{R}} x^2 p_{\mathrm{BM}}(t, x \mid 0)\,\mathrm{d}x = \sigma_1^2 t$
of the Brownian transition density. -/
theorem integral_sq_mul_bmTransitionDensity_eq {σ₁ t : ℝ} (hσ₁ : 0 < σ₁) (ht : 0 < t) :
    ∫ x, x ^ 2 * bmTransitionDensity σ₁ t x = σ₁ ^ 2 * t := by
  rw [bmTransitionDensity_def,
    integral_sq_mul_gaussianPDFReal 0 (toNNReal_sq_mul_ne_zero hσ₁ ht),
    coe_toNNReal_sq_mul ht.le]
  ring

/-- `dmpsTransitionDensity σ₂ Γ t` integrates to $1$ over $\mathbb{R}$ when $\sigma_2 > 0$ and
$t > 0$. -/
theorem integral_dmpsTransitionDensity_eq_one {σ₂ t : ℝ} (hσ₂ : 0 < σ₂) (Γ : ℝ) (ht : 0 < t) :
    ∫ x, dmpsTransitionDensity σ₂ Γ t x = 1 := by
  simpa [dmpsTransitionDensity_def] using
    integral_symm_gaussian_mixture_eq_one (σ₂ * Real.sqrt (2 * Γ) * t)
      (toNNReal_sq_mul_ne_zero hσ₂ ht)

/-- First moment $\int_{\mathbb{R}} x\,p_{\mathrm{DMPS}}(t, x \mid 0)\,\mathrm{d}x = 0$ of the
DMPS transition density. -/
theorem integral_mul_dmpsTransitionDensity_eq_zero {σ₂ t : ℝ} (hσ₂ : 0 < σ₂) (Γ : ℝ)
    (ht : 0 < t) :
    ∫ x, x * dmpsTransitionDensity σ₂ Γ t x = 0 := by
  simpa [dmpsTransitionDensity_def] using
    integral_mul_symm_gaussian_mixture_eq_zero (σ₂ * Real.sqrt (2 * Γ) * t)
      (toNNReal_sq_mul_ne_zero hσ₂ ht)

/-- Exact second moment $\int_{\mathbb{R}} x^2 p_{\mathrm{DMPS}}(t, x \mid 0)\,\mathrm{d}x =
\sigma_2^2(t + 2\Gamma t^2)$ of the DMPS transition density. -/
theorem integral_sq_mul_dmpsTransitionDensity_eq {σ₂ Γ t : ℝ}
    (hσ₂ : 0 < σ₂) (hΓ : 0 ≤ Γ) (ht : 0 < t) :
    ∫ x, x ^ 2 * dmpsTransitionDensity σ₂ Γ t x = σ₂ ^ 2 * (t + 2 * Γ * t ^ 2) := by
  rw [dmpsTransitionDensity_def,
    integral_sq_mul_symm_gaussian_mixture_eq (σ₂ * Real.sqrt (2 * Γ) * t)
      (toNNReal_sq_mul_ne_zero hσ₂ ht),
    coe_toNNReal_sq_mul ht.le]
  have hsq : Real.sqrt (2 * Γ) ^ 2 = 2 * Γ := Real.sq_sqrt (by positivity)
  linear_combination (σ₂ * t) ^ 2 * hsq

private noncomputable def smoothGaussianKernel (μ₀ σ s x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * σ ^ 2 * s))⁻¹ * Real.exp (-(x - μ₀ * s) ^ 2 / (2 * σ ^ 2 * s))

private lemma smoothGaussianKernel_eq_gaussianPDFReal {μ₀ σ s x : ℝ} (hs : 0 ≤ s) :
    smoothGaussianKernel μ₀ σ s x =
      ProbabilityTheory.gaussianPDFReal (μ₀ * s) (σ ^ 2 * s).toNNReal x := by
  rw [smoothGaussianKernel, gaussianPDFReal_def, coe_toNNReal_sq_mul hs]
  ring_nf

private lemma hasDerivAt_smoothGaussianKernel_t {μ₀ σ : ℝ} (hσ : 0 < σ) {t : ℝ} (ht : 0 < t)
    (x : ℝ) :
    HasDerivAt (fun s ↦ smoothGaussianKernel μ₀ σ s x)
      (smoothGaussianKernel μ₀ σ t x *
        (-(1 / (2 * t)) + μ₀ * (x - μ₀ * t) / (σ ^ 2 * t) +
          (x - μ₀ * t) ^ 2 / (2 * σ ^ 2 * t ^ 2))) t := by
  let c := 2 * Real.pi * σ ^ 2
  have hc_pos : 0 < c := by positivity
  have hlin : HasDerivAt (fun s : ℝ ↦ c * s) c t :=
    ((hasDerivAt_id t).const_mul c).congr_deriv (mul_one c)
  have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (c * s)) (c / (2 * Real.sqrt (c * t))) t :=
    hlin.sqrt (by positivity)
  have hinv : HasDerivAt (fun s : ℝ ↦ (Real.sqrt (c * s))⁻¹)
      (-(c / (2 * Real.sqrt (c * t))) / (Real.sqrt (c * t)) ^ 2) t :=
    hsqrt.inv (Real.sqrt_pos.mpr (by positivity)).ne'
  have hr_sq : (Real.sqrt (c * t)) ^ 2 = c * t := Real.sq_sqrt (by positivity)
  have hinv_sim : -(c / (2 * Real.sqrt (c * t))) / (Real.sqrt (c * t)) ^ 2 =
      (Real.sqrt (c * t))⁻¹ * -(1 / (2 * t)) := by
    rw [hr_sq]
    field_simp [hc_pos.ne', ht.ne', (Real.sqrt_pos.mpr (by positivity)).ne']
  have hinv' := hinv.congr_deriv hinv_sim
  have hu : HasDerivAt (fun s : ℝ ↦ x - μ₀ * s) (-μ₀) t :=
    (((hasDerivAt_id t).const_mul μ₀).const_sub x).congr_deriv (by ring)
  have hu2 : HasDerivAt (fun s : ℝ ↦ -(x - μ₀ * s) ^ 2)
      (-(2 * (x - μ₀ * t) * (-μ₀))) t :=
    ((hu.fun_pow 2).fun_neg).congr_deriv (by
      simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat])
  have hv : HasDerivAt (fun s : ℝ ↦ 2 * σ ^ 2 * s) (2 * σ ^ 2) t :=
    ((hasDerivAt_id t).const_mul (2 * σ ^ 2)).congr_deriv (mul_one _)
  have hq := hu2.fun_div hv (by positivity : 2 * σ ^ 2 * t ≠ 0)
  have hq_sim : (-(2 * (x - μ₀ * t) * -μ₀) * (2 * σ ^ 2 * t) -
        -(x - μ₀ * t) ^ 2 * (2 * σ ^ 2)) / (2 * σ ^ 2 * t) ^ 2 =
      μ₀ * (x - μ₀ * t) / (σ ^ 2 * t) + (x - μ₀ * t) ^ 2 / (2 * σ ^ 2 * t ^ 2) := by
    field_simp [hσ.ne', ht.ne']
    ring
  have hexp := (hq.congr_deriv hq_sim).exp
  have hprod := hinv'.fun_mul hexp
  refine hprod.congr_of_eventuallyEq (.of_forall fun s ↦ ?_) |>.congr_deriv ?_
  · dsimp only [smoothGaussianKernel, c]
  · dsimp only [smoothGaussianKernel, c]
    ring

private lemma hasDerivAt_smoothGaussianKernel_x {μ₀ σ s : ℝ} (y : ℝ) :
    HasDerivAt (fun z ↦ smoothGaussianKernel μ₀ σ s z)
      (smoothGaussianKernel μ₀ σ s y * (-(y - μ₀ * s) / (σ ^ 2 * s))) y := by
  have hu : HasDerivAt (fun z : ℝ ↦ z - μ₀ * s) 1 y :=
    (hasDerivAt_id y).sub_const (μ₀ * s)
  have hexp_arg : HasDerivAt (fun z : ℝ ↦ -(z - μ₀ * s) ^ 2 / (2 * σ ^ 2 * s))
      (-(2 * (y - μ₀ * s) * 1) / (2 * σ ^ 2 * s)) y :=
    (((hu.fun_pow 2).fun_neg).div_const (2 * σ ^ 2 * s)).congr_deriv (by
      simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat])
  have harg_sim : -(2 * (y - μ₀ * s) * 1) / (2 * σ ^ 2 * s) = -(y - μ₀ * s) / (σ ^ 2 * s) := by
    ring
  have hexp := (hexp_arg.congr_deriv harg_sim).exp
  exact (hexp.const_mul (Real.sqrt (2 * Real.pi * σ ^ 2 * s))⁻¹).congr_deriv (by
    simp only [smoothGaussianKernel]; ring)

private lemma hasDerivAt_deriv_smoothGaussianKernel_x {μ₀ σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s)
    (x : ℝ) :
    HasDerivAt (deriv (fun z ↦ smoothGaussianKernel μ₀ σ s z))
      (smoothGaussianKernel μ₀ σ s x *
        ((x - μ₀ * s) ^ 2 / (σ ^ 4 * s ^ 2) - 1 / (σ ^ 2 * s))) x := by
  have heq : deriv (fun z ↦ smoothGaussianKernel μ₀ σ s z) =
      fun y ↦ smoothGaussianKernel μ₀ σ s y * (-(y - μ₀ * s) / (σ ^ 2 * s)) :=
    funext fun y ↦ (hasDerivAt_smoothGaussianKernel_x (μ₀ := μ₀) y).deriv
  have hfac : HasDerivAt (fun y : ℝ ↦ -(y - μ₀ * s) / (σ ^ 2 * s)) (-(1 / (σ ^ 2 * s))) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ -(y - μ₀ * s)) (-1) x :=
      ((hasDerivAt_id x).sub_const (μ₀ * s)).fun_neg
    exact (h1.div_const (σ ^ 2 * s)).congr_deriv (by ring)
  have hprod := (hasDerivAt_smoothGaussianKernel_x (μ₀ := μ₀) (σ := σ) (s := s) x).fun_mul hfac
  rw [heq]
  refine hprod.congr_deriv ?_
  field_simp [hσ.ne', hs.ne']
  ring

private lemma fokkerPlanckAdjoint_smoothGaussianKernel {μ₀ σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s)
    (x : ℝ) :
    fokkerPlanckAdjoint (fun _ ↦ μ₀) (fun _ ↦ σ ^ 2) (smoothGaussianKernel μ₀ σ s) x =
      smoothGaussianKernel μ₀ σ s x *
        (-(1 / (2 * s)) + μ₀ * (x - μ₀ * s) / (σ ^ 2 * s) +
          (x - μ₀ * s) ^ 2 / (2 * σ ^ 2 * s ^ 2)) := by
  have h1 : deriv (fun y ↦ μ₀ * smoothGaussianKernel μ₀ σ s y) x =
      μ₀ * (smoothGaussianKernel μ₀ σ s x * (-(x - μ₀ * s) / (σ ^ 2 * s))) := by
    rw [deriv_const_mul_field μ₀,
      (hasDerivAt_smoothGaussianKernel_x (μ₀ := μ₀) (σ := σ) (s := s) x).deriv]
  have h2_eq : deriv (fun y ↦ σ ^ 2 * smoothGaussianKernel μ₀ σ s y) =
      fun y ↦ σ ^ 2 * deriv (fun z ↦ smoothGaussianKernel μ₀ σ s z) y :=
    funext fun y ↦ deriv_const_mul_field (σ ^ 2)
  have h2 : deriv (deriv (fun y ↦ σ ^ 2 * smoothGaussianKernel μ₀ σ s y)) x =
      σ ^ 2 * (smoothGaussianKernel μ₀ σ s x *
        ((x - μ₀ * s) ^ 2 / (σ ^ 4 * s ^ 2) - 1 / (σ ^ 2 * s))) := by
    rw [h2_eq, deriv_const_mul_field (σ ^ 2),
      (hasDerivAt_deriv_smoothGaussianKernel_x hσ hs x).deriv]
  rw [fokkerPlanckAdjoint_apply, h1, h2]
  field_simp [hσ.ne', hs.ne']
  ring

/-- Forward Fokker–Planck PDE $\partial_t p_{\mathrm{BM}} =
\frac{\sigma_1^2}{2}\partial_{xx} p_{\mathrm{BM}}$ for `bmTransitionDensity`. -/
theorem hasDerivAt_bmTransitionDensity_fokkerPlanck {σ₁ t : ℝ} (hσ₁ : 0 < σ₁) (ht : 0 < t)
    (x : ℝ) :
    HasDerivAt (fun s ↦ bmTransitionDensity σ₁ s x)
      (fokkerPlanckAdjoint 0 (fun _ ↦ σ₁ ^ 2) (bmTransitionDensity σ₁ t) x) t := by
  have hcongr_t : (fun s ↦ bmTransitionDensity σ₁ s x) =ᶠ[𝓝 t]
      (fun s ↦ smoothGaussianKernel 0 σ₁ s x) := by
    filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
    rw [bmTransitionDensity_apply, ← zero_mul s,
      ← smoothGaussianKernel_eq_gaussianPDFReal (μ₀ := 0) hs.le, zero_mul]
  have hcongr_x : bmTransitionDensity σ₁ t = smoothGaussianKernel 0 σ₁ t := by
    ext y
    rw [bmTransitionDensity_apply, ← zero_mul t,
      ← smoothGaussianKernel_eq_gaussianPDFReal (μ₀ := 0) ht.le, zero_mul]
  rw [hcongr_x]
  have hfp := fokkerPlanckAdjoint_smoothGaussianKernel (μ₀ := 0) hσ₁ ht x
  change fokkerPlanckAdjoint 0 _ _ _ = _ at hfp
  rw [hfp]
  exact (hasDerivAt_smoothGaussianKernel_t hσ₁ ht x).congr_of_eventuallyEq hcongr_t

private lemma hasDerivAt_cosh_mul (A y : ℝ) :
    HasDerivAt (fun z ↦ Real.cosh (A * z)) (A * Real.sinh (A * y)) y := by
  have h := (Real.hasDerivAt_cosh (A * y)).comp y ((hasDerivAt_id y).const_mul A)
  change HasDerivAt (fun z ↦ Real.cosh (A * z)) _ y at h
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_sinh_mul (A y : ℝ) :
    HasDerivAt (fun z ↦ Real.sinh (A * z)) (A * Real.cosh (A * y)) y := by
  have h := (Real.hasDerivAt_sinh (A * y)).comp y ((hasDerivAt_id y).const_mul A)
  change HasDerivAt (fun z ↦ Real.sinh (A * z)) _ y at h
  exact h.congr_deriv (by ring)

/-- Forward Fokker–Planck PDE $\partial_t p_{\mathrm{DMPS}} =
-\partial_x (m \, p_{\mathrm{DMPS}}) + \frac{\sigma_2^2}{2}\partial_{xx} p_{\mathrm{DMPS}}$ for
`dmpsTransitionDensity`. -/
theorem hasDerivAt_dmpsTransitionDensity_fokkerPlanck {σ₂ Γ t : ℝ}
    (hσ₂ : 0 < σ₂) (hΓ : 0 ≤ Γ) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s ↦ dmpsTransitionDensity σ₂ Γ s x)
      (fokkerPlanckAdjoint (dmpsDrift σ₂ Γ) (fun _ ↦ σ₂ ^ 2)
        (dmpsTransitionDensity σ₂ Γ t) x) t := by
  let A := dmpsRateA σ₂ Γ
  let F := dmpsDoobF σ₂ Γ
  let q := smoothGaussianKernel 0 σ₂ t
  have hσA2 : σ₂ ^ 2 * A ^ 2 = 2 * Γ := by
    dsimp only [A]
    rw [dmpsRateA_apply, div_pow, Real.sq_sqrt (by positivity)]
    field_simp [hσ₂.ne']
  have hcongr_s : (fun s ↦ dmpsTransitionDensity σ₂ Γ s x) =ᶠ[𝓝 t]
      (fun s ↦ Real.exp (-Γ * s) * F x * smoothGaussianKernel 0 σ₂ s x) := by
    filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
    rw [dmpsTransitionDensity_eq hσ₂ hΓ hs x, smoothGaussianKernel, zero_mul, sub_zero,
      sub_eq_add_neg, Real.exp_add, neg_div]
    dsimp only [F]
    rw [dmpsDoobF_apply]
    ring
  have hcongr_y : dmpsTransitionDensity σ₂ Γ t =
      fun y ↦ Real.exp (-Γ * t) * (F y * q y) := by
    ext y
    rw [dmpsTransitionDensity_eq hσ₂ hΓ ht y, sub_eq_add_neg, Real.exp_add]
    simp only [F, q, dmpsDoobF_apply, smoothGaussianKernel, zero_mul, sub_zero, neg_div]
    ring
  have hdt_bm : HasDerivAt (fun s ↦ smoothGaussianKernel 0 σ₂ s x)
      (smoothGaussianKernel 0 σ₂ t x * (-(1 / (2 * t)) + x ^ 2 / (2 * σ₂ ^ 2 * t ^ 2))) t := by
    simpa using hasDerivAt_smoothGaussianKernel_t (μ₀ := 0) hσ₂ ht x
  have hdt_exp : HasDerivAt (fun s ↦ Real.exp (-Γ * s) * F x)
      ((-Γ * Real.exp (-Γ * t)) * F x) t := by
    have h := (((hasDerivAt_id t).const_mul (-Γ)).exp).mul_const (F x)
    exact h.congr_deriv (by simp only [id_eq]; ring)
  have hdt := (hdt_exp.fun_mul hdt_bm).congr_of_eventuallyEq hcongr_s
  have hF_d1 : ∀ y, HasDerivAt F (A * Real.sinh (A * y)) y := fun y ↦
    hasDerivAt_cosh_mul A y
  have hF_d2 : HasDerivAt (fun y ↦ A * Real.sinh (A * y)) (A ^ 2 * F x) x := by
    have h := (hasDerivAt_sinh_mul A x).const_mul A
    exact h.congr_deriv (by simp only [F, A, dmpsDoobF_apply]; ring)
  have hdrift_mul : (fun y ↦ dmpsDrift σ₂ Γ y * (Real.exp (-Γ * t) * (F y * q y))) =
      fun y ↦ (Real.exp (-Γ * t) * σ₂ ^ 2) * ((A * Real.sinh (A * y)) * q y) := by
    ext y
    rw [dmpsDrift_apply]
    dsimp only [F]
    rw [dmpsDoobF_apply, Real.tanh_eq_sinh_div_cosh]
    have hc : Real.cosh (A * y) ≠ 0 := (Real.cosh_pos _).ne'
    change σ₂ ^ 2 * A * (Real.sinh (A * y) / Real.cosh (A * y)) *
        (Real.exp (-Γ * t) * (Real.cosh (A * y) * q y)) = _
    field_simp [hc]
  have hq_d1 : ∀ y, HasDerivAt q (q y * (-y / (σ₂ ^ 2 * t))) y := fun y ↦ by
    simpa [q] using hasDerivAt_smoothGaussianKernel_x (μ₀ := 0) (σ := σ₂) (s := t) y
  have hq_d2 : HasDerivAt (deriv q) (q x * (x ^ 2 / (σ₂ ^ 4 * t ^ 2) - 1 / (σ₂ ^ 2 * t))) x := by
    simpa [q] using hasDerivAt_deriv_smoothGaussianKernel_x (μ₀ := 0) hσ₂ ht x
  have hterm1 : deriv (fun y ↦ dmpsDrift σ₂ Γ y * (Real.exp (-Γ * t) * (F y * q y))) x =
      (Real.exp (-Γ * t) * σ₂ ^ 2) *
        (A ^ 2 * F x * q x + (A * Real.sinh (A * x)) * deriv q x) := by
    rw [hdrift_mul, deriv_const_mul_field]
    congr 1
    have h := (hF_d2.fun_mul (hq_d1 x)).deriv
    rw [(hq_d1 x).deriv]
    exact h
  have hFq_d1 : deriv (fun y ↦ σ₂ ^ 2 * (Real.exp (-Γ * t) * (F y * q y))) =
      fun y ↦ (Real.exp (-Γ * t) * σ₂ ^ 2) *
        ((A * Real.sinh (A * y)) * q y + F y * deriv q y) := by
    ext y
    rw [show (fun z ↦ σ₂ ^ 2 * (Real.exp (-Γ * t) * (F z * q z))) =
        fun z ↦ (Real.exp (-Γ * t) * σ₂ ^ 2) * (F z * q z) from funext fun _ ↦ by ring,
      deriv_const_mul_field]
    congr 1
    rw [((hF_d1 y).fun_mul (hq_d1 y)).deriv, (hq_d1 y).deriv]
  have hterm2 : deriv (deriv (fun y ↦ σ₂ ^ 2 * (Real.exp (-Γ * t) * (F y * q y)))) x =
      (Real.exp (-Γ * t) * σ₂ ^ 2) *
        (A ^ 2 * F x * q x + 2 * (A * Real.sinh (A * x)) * deriv q x +
          F x * deriv (deriv q) x) := by
    rw [hFq_d1, deriv_const_mul_field]
    congr 1
    have hda : HasDerivAt (fun y ↦ (A * Real.sinh (A * y)) * q y)
        (A ^ 2 * F x * q x + (A * Real.sinh (A * x)) * deriv q x) x := by
      rw [(hq_d1 x).deriv]
      exact hF_d2.fun_mul (hq_d1 x)
    have hdb : HasDerivAt (fun y ↦ F y * deriv q y)
        ((A * Real.sinh (A * x)) * deriv q x + F x * deriv (deriv q) x) x := by
      have hqd : HasDerivAt (deriv q) (deriv (deriv q) x) x := by
        rw [hq_d2.deriv]
        exact hq_d2
      exact (hF_d1 x).fun_mul hqd
    rw [(hda.fun_add hdb).deriv]
    ring
  refine hdt.congr_deriv ?_
  rw [hcongr_y, fokkerPlanckAdjoint_apply, hterm1, hterm2, hq_d2.deriv]
  have hkey : -(σ₂ ^ 2 * A ^ 2 * F x * q x) / 2 = -Γ * F x * q x := by
    linear_combination -(F x * q x / 2) * hσA2
  have hbm_val : σ₂ ^ 2 * (x ^ 2 / (σ₂ ^ 4 * t ^ 2) - 1 / (σ₂ ^ 2 * t)) / 2 =
      -(1 / (2 * t)) + x ^ 2 / (2 * σ₂ ^ 2 * t ^ 2) := by
    field_simp [hσ₂.ne', ht.ne']
    ring
  calc (-Γ * Real.exp (-Γ * t)) * F x * q x +
        Real.exp (-Γ * t) * F x * (q x * (-(1 / (2 * t)) + x ^ 2 / (2 * σ₂ ^ 2 * t ^ 2)))
      = Real.exp (-Γ * t) * ((-Γ * F x * q x) + F x * q x *
          (-(1 / (2 * t)) + x ^ 2 / (2 * σ₂ ^ 2 * t ^ 2))) := by ring
    _ = Real.exp (-Γ * t) * (-(σ₂ ^ 2 * A ^ 2 * F x * q x) / 2 +
          F x * q x * (σ₂ ^ 2 * (x ^ 2 / (σ₂ ^ 4 * t ^ 2) - 1 / (σ₂ ^ 2 * t)) / 2)) := by
        rw [hkey, hbm_val]
    _ = _ := by ring

/-- Printed transition density second moment: the $\sigma_2^2\sqrt{2\Gamma}\,t$ mean shift yields
second moment $\sigma_2^2(t + 2\sigma_2^2\Gamma t^2)$ rather than $\sigma_2^2(t + 2\Gamma t^2)$.
-/
theorem errata_paperPrintedDmpsTransitionDensity_sq_moment {σ₂ Γ t : ℝ}
    (hσ₂ : 0 < σ₂) (hΓ : 0 ≤ Γ) (ht : 0 < t) :
    ∫ x, x ^ 2 * paperPrintedDmpsTransitionDensity σ₂ Γ t x =
      σ₂ ^ 2 * (t + 2 * σ₂ ^ 2 * Γ * t ^ 2) := by
  rw [paperPrintedDmpsTransitionDensity_def,
    integral_sq_mul_symm_gaussian_mixture_eq (σ₂ ^ 2 * Real.sqrt (2 * Γ) * t)
      (toNNReal_sq_mul_ne_zero hσ₂ ht),
    coe_toNNReal_sq_mul ht.le]
  have hsq : Real.sqrt (2 * Γ) ^ 2 = 2 * Γ := Real.sq_sqrt (by positivity)
  linear_combination (σ₂ ^ 2 * t) ^ 2 * hsq

/-- Explicit counterexample separating `paperPrintedDmpsTransitionDensity` from
`dmpsTransitionDensity` and its second moment at $(\sigma_2, \Gamma, t, x) = (2, 1/2, 1, 1)$. -/
theorem errata_paperPrintedDmpsTransitionDensity_ne :
    paperPrintedDmpsTransitionDensity 2 (1 / 2) 1 1 ≠ dmpsTransitionDensity 2 (1 / 2) 1 1 ∧
      ∫ x, x ^ 2 * paperPrintedDmpsTransitionDensity 2 (1 / 2) 1 x ≠
        2 ^ 2 * (1 + 2 * (1 / 2) * 1 ^ 2) := by
  constructor
  · have hlt : paperPrintedDmpsTransitionDensity 2 (1 / 2) 1 1 <
        dmpsTransitionDensity 2 (1 / 2) 1 1 := by
      rw [paperPrintedDmpsTransitionDensity_apply, dmpsTransitionDensity_apply]
      simp only [gaussianPDFReal_def]
      have hsqrt1 : Real.sqrt (2 * (1 / 2 : ℝ)) = 1 := by norm_num
      have hcoe : ((2 ^ 2 * (1 : ℝ)).toNNReal : ℝ) = 4 := by norm_num
      rw [hsqrt1, hcoe]
      have hexp : Real.exp (-(1 - 2 ^ 2 * 1 * 1) ^ 2 / (2 * 4)) =
          Real.exp (-(1 - -(2 * 1 * 1)) ^ 2 / (2 * 4)) := by norm_num
      have hexp_lt : Real.exp (-(1 - -(2 ^ 2 * 1 * 1)) ^ 2 / (2 * 4)) <
          Real.exp (-(1 - 2 * 1 * 1) ^ 2 / (2 * 4)) := by
        rw [Real.exp_lt_exp]
        norm_num
      have hcoef : 0 < (Real.sqrt (2 * Real.pi * 4))⁻¹ :=
        inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
      nlinarith
    exact hlt.ne
  · rw [errata_paperPrintedDmpsTransitionDensity_sq_moment (by norm_num) (by norm_num)
      (by norm_num)]
    norm_num

/-- Explicit counterexample showing `paperPrintedDmpsTransitionDensity 2 (1/2)` fails the
DMPS forward Fokker–Planck PDE at $(t, x) = (1, 1)$. -/
theorem errata_paperPrintedDmpsTransitionDensity_not_fokkerPlanck :
    deriv (fun s ↦ paperPrintedDmpsTransitionDensity 2 (1 / 2) s 1) 1 ≠
      fokkerPlanckAdjoint (dmpsDrift 2 (1 / 2)) (fun _ ↦ 2 ^ 2)
        (paperPrintedDmpsTransitionDensity 2 (1 / 2) 1) 1 := by
  have hsqrt1 : Real.sqrt (2 * (1 / 2 : ℝ)) = 1 := by norm_num
  have hcongr_t : (fun s ↦ paperPrintedDmpsTransitionDensity 2 (1 / 2) s 1) =ᶠ[𝓝 1]
      fun s ↦ (1 / 2 : ℝ) * (smoothGaussianKernel 4 2 s 1 + smoothGaussianKernel (-4) 2 s 1) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with s (hs : 0 < s)
    have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
    have hcoe : ((4 * s).toNNReal : ℝ) = 4 * s := Real.coe_toNNReal _ (by positivity)
    simp only [paperPrintedDmpsTransitionDensity_apply, hsqrt1, mul_one,
      gaussianPDFReal_def, smoothGaussianKernel, h4, hcoe, mul_assoc, neg_mul]
  have hcongr_x : paperPrintedDmpsTransitionDensity 2 (1 / 2) 1 =
      fun y ↦ (1 / 2 : ℝ) * (smoothGaussianKernel 4 2 1 y + smoothGaussianKernel (-4) 2 1 y) := by
    ext y
    have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
    have hcoe : ((4 : ℝ).toNNReal : ℝ) = 4 := by norm_num
    simp only [paperPrintedDmpsTransitionDensity_apply, hsqrt1, mul_one,
      gaussianPDFReal_def, smoothGaussianKernel, h4, hcoe, mul_assoc]
  have hdt_p := hasDerivAt_smoothGaussianKernel_t (μ₀ := 4) (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1) 1
  have hdt_m := hasDerivAt_smoothGaussianKernel_t (μ₀ := -4) (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1) 1
  have hdt_lhs : HasDerivAt (fun s ↦ paperPrintedDmpsTransitionDensity 2 (1 / 2) s 1)
      ((1 / 2 : ℝ) *
        (smoothGaussianKernel 4 2 1 1 *
          (-(1 / 2) + 4 * (1 - 4) / 4 + (1 - 4) ^ 2 / 8) +
        smoothGaussianKernel (-4) 2 1 1 *
          (-(1 / 2) + (-4) * (1 - -4) / 4 + (1 - -4) ^ 2 / 8))) 1 := by
    have hsum := ((hdt_p.fun_add hdt_m).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq hcongr_t
    convert hsum using 2; norm_num
  let kp := smoothGaussianKernel 4 2 1 1
  let km := smoothGaussianKernel (-4) 2 1 1
  have hkp_pos : 0 < kp := by
    dsimp [kp, smoothGaussianKernel]
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)
  have hkm_pos : 0 < km := by
    dsimp [km, smoothGaussianKernel]
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)
  let p := paperPrintedDmpsTransitionDensity 2 (1 / 2) 1
  have hp_d1 : ∀ y, HasDerivAt p
      ((1 / 2 : ℝ) *
        (smoothGaussianKernel 4 2 1 y * (-(y - 4) / 4) +
          smoothGaussianKernel (-4) 2 1 y * (-(y + 4) / 4))) y := by
    intro y
    dsimp only [p]
    rw [hcongr_x]
    have h1 := hasDerivAt_smoothGaussianKernel_x (μ₀ := 4) (σ := 2) (s := 1) y
    have h2 := hasDerivAt_smoothGaussianKernel_x (μ₀ := -4) (σ := 2) (s := 1) y
    convert ((h1.fun_add h2).const_mul (1 / 2 : ℝ)) using 2; norm_num
  have hp_d2 : HasDerivAt (deriv p)
      ((1 / 2 : ℝ) *
        (kp * ((1 - 4) ^ 2 / 16 - 1 / 4) + km * ((1 - -4) ^ 2 / 16 - 1 / 4))) 1 := by
    have h1 := hasDerivAt_deriv_smoothGaussianKernel_x (μ₀ := 4) (σ := 2) (s := 1)
      (by norm_num) (by norm_num) 1
    have h2 := hasDerivAt_deriv_smoothGaussianKernel_x (μ₀ := -4) (σ := 2) (s := 1)
      (by norm_num) (by norm_num) 1
    have hsum_eq : deriv p = fun y ↦ (1 / 2 : ℝ) *
        (deriv (fun z ↦ smoothGaussianKernel 4 2 1 z) y +
          deriv (fun z ↦ smoothGaussianKernel (-4) 2 1 z) y) := by
      ext y
      rw [(hp_d1 y).deriv,
        (hasDerivAt_smoothGaussianKernel_x (μ₀ := 4) (σ := 2) (s := 1) y).deriv,
        (hasDerivAt_smoothGaussianKernel_x (μ₀ := -4) (σ := 2) (s := 1) y).deriv]
      ring
    rw [hsum_eq]
    convert ((h1.fun_add h2).const_mul (1 / 2 : ℝ)) using 2
    dsimp [kp, km]
    norm_num
  have hder_b : HasDerivAt (dmpsDrift 2 (1 / 2)) (deriv (dmpsDrift 2 (1 / 2)) 1) 1 := by
    have hcont : ContDiff ℝ 1 (dmpsDrift 2 (1 / 2)) := by
      rw [← doobModifiedDrift_dmpsDoobF (by norm_num) (by norm_num)]
      exact (dmps_isPositiveDoobHarmonic (by norm_num)
        (by norm_num)).contDiff_one_doobModifiedDrift contDiff_const
    exact (hcont.differentiable one_ne_zero 1).hasDerivAt
  have hp1_d : HasDerivAt p (deriv p 1) 1 := (hp_d1 1).differentiableAt.hasDerivAt
  have hbp : deriv (fun y ↦ dmpsDrift 2 (1 / 2) y * p y) 1 =
      deriv (dmpsDrift 2 (1 / 2)) 1 * p 1 + dmpsDrift 2 (1 / 2) 1 * deriv p 1 :=
    (hder_b.fun_mul hp1_d).deriv
  have h2p : deriv (deriv (fun y ↦ (2 : ℝ) ^ 2 * p y)) 1 = 4 * deriv (deriv p) 1 := by
    have hmul : deriv (fun y ↦ (2 : ℝ) ^ 2 * p y) = fun y ↦ 4 * deriv p y := by
      ext y
      rw [deriv_const_mul_field]
      norm_num
    rw [hmul, deriv_const_mul_field]
  have hp1_val : p 1 = (1 / 2 : ℝ) * (kp + km) := by
    simp only [p, hcongr_x, kp, km]
  have hdp1_val : deriv p 1 = (1 / 2 : ℝ) * (kp * (3 / 4) - km * (5 / 4)) := by
    rw [(hp_d1 1).deriv]
    dsimp [kp, km]
    ring
  have hb1_pos : 0 < dmpsDrift 2 (1 / 2) 1 := by
    rw [dmpsDrift_apply, dmpsRateA_apply, hsqrt1, Real.tanh_eq_sinh_div_cosh]
    have hsh : 0 < Real.sinh ((1 / 2 : ℝ) * 1) := by
      rw [Real.sinh_pos_iff]
      norm_num
    exact mul_pos (by norm_num) (div_pos hsh (Real.cosh_pos _))
  have hb1_lt : dmpsDrift 2 (1 / 2) 1 < 2 := by
    rw [dmpsDrift_apply, dmpsRateA_apply, hsqrt1, Real.tanh_eq_sinh_div_cosh]
    have hlt1 : Real.sinh ((1 / 2 : ℝ) * 1) / Real.cosh ((1 / 2 : ℝ) * 1) < 1 := by
      rw [div_lt_one (Real.cosh_pos _)]
      have hsq := Real.cosh_sq_sub_sinh_sq ((1 / 2 : ℝ) * 1)
      nlinarith [Real.cosh_pos ((1 / 2 : ℝ) * 1)]
    nlinarith
  have hdb1_le : deriv (dmpsDrift 2 (1 / 2)) 1 ≤ 1 := by
    rw [deriv_dmpsDrift (by norm_num) (by norm_num) 1]
    have hc := Real.one_le_cosh (dmpsRateA 2 (1 / 2) * 1)
    have hinv : ((Real.cosh (dmpsRateA 2 (1 / 2) * 1)) ^ 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ hc)
    nlinarith
  have hdp1_le : deriv p 1 ≤ (3 / 8 : ℝ) * kp := by
    rw [hdp1_val]
    linarith
  have hbp_le : deriv (fun y ↦ dmpsDrift 2 (1 / 2) y * p y) 1 ≤
      (5 / 4 : ℝ) * kp + (1 / 2 : ℝ) * km := by
    rw [hbp, hp1_val]
    have h1 : deriv (dmpsDrift 2 (1 / 2)) 1 * ((1 / 2 : ℝ) * (kp + km)) ≤
        1 * ((1 / 2 : ℝ) * (kp + km)) :=
      mul_le_mul_of_nonneg_right hdb1_le (by positivity)
    have h2 : dmpsDrift 2 (1 / 2) 1 * deriv p 1 ≤ 2 * ((3 / 8 : ℝ) * kp) := by
      calc dmpsDrift 2 (1 / 2) 1 * deriv p 1
          ≤ dmpsDrift 2 (1 / 2) 1 * ((3 / 8 : ℝ) * kp) :=
            mul_le_mul_of_nonneg_left hdp1_le hb1_pos.le
        _ ≤ 2 * ((3 / 8 : ℝ) * kp) := mul_le_mul_of_nonneg_right hb1_lt.le (by positivity)
    linarith
  have hlhs_lt_rhs : deriv (fun s ↦ paperPrintedDmpsTransitionDensity 2 (1 / 2) s 1) 1 <
      fokkerPlanckAdjoint (dmpsDrift 2 (1 / 2)) (fun _ ↦ 2 ^ 2)
        (paperPrintedDmpsTransitionDensity 2 (1 / 2) 1) 1 := by
    change _ < fokkerPlanckAdjoint (dmpsDrift 2 (1 / 2)) (fun _ ↦ 2 ^ 2) p 1
    rw [hdt_lhs.deriv, fokkerPlanckAdjoint_apply, h2p, hp_d2.deriv]
    change (1 / 2 : ℝ) * (kp * (-(1 / 2) + 4 * (1 - 4) / 4 + (1 - 4) ^ 2 / 8) +
        km * (-(1 / 2) + -4 * (1 - -4) / 4 + (1 - -4) ^ 2 / 8)) <
      -deriv (fun y ↦ dmpsDrift 2 (1 / 2) y * p y) 1 +
        1 / 2 * (4 * ((1 / 2 : ℝ) *
          (kp * ((1 - 4) ^ 2 / 16 - 1 / 4) + km * ((1 - -4) ^ 2 / 16 - 1 / 4))))
    linarith
  exact hlhs_lt_rhs.ne

/-! ### 2. Stochastic law of BM and DMPS diffusions via Girsanov and Itô's formula -/

private lemma ae_zero_at_zero_of_isFilteredPreBrownianReal
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P) :
    W 0 =ᵐ[P] 0 := by
  have hlaw0 : HasLaw (W 0) (gaussianReal 0 0) P := hW.hasLaw_eval 0
  have hiff := hlaw0.ae_iff (p := fun x : ℝ ↦ x = 0)
    (measurable_id.eq measurable_const)
  rw [gaussianReal_zero_var, ae_dirac_iff (measurableSet_singleton 0)] at hiff
  exact hiff.mpr rfl

/-- Marginal law of the driftless Brownian arm `diffusionArmProcess 0 σ₁ W 0 t` as a centered
Gaussian distribution $\mathcal{N}(0, \sigma_1^2 t)$. -/
theorem hasLaw_bmArmProcess {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ ω, Continuous (fun t ↦ W t ω))
    (σ₁ : ℝ) (t : ℝ≥0) :
    HasLaw (diffusionArmProcess 0 σ₁ W 0 t) (gaussianReal 0 (σ₁ ^ 2 * (t : ℝ)).toNNReal) P := by
  have hmul : HasLaw (fun ω ↦ σ₁ * W t ω)
      (gaussianReal (σ₁ * 0) (.mk (σ₁ ^ 2) (sq_nonneg _) * t)) P :=
    gaussianReal_const_mul (hW.hasLaw_eval t) σ₁
  have hvar : (.mk (σ₁ ^ 2) (sq_nonneg _) * t : ℝ≥0) = (σ₁ ^ 2 * (t : ℝ)).toNNReal := by
    ext
    simp [coe_toNNReal_sq_mul t.coe_nonneg]
  rw [mul_zero, hvar] at hmul
  refine hmul.congr ?_
  filter_upwards [ae_zero_at_zero_of_isFilteredPreBrownianReal hW] with ω h0
  have hsol : diffusionArmProcess 0 σ₁ W 0 t ω = 0 + (σ₁ * W t ω - σ₁ * W 0 ω) := by
    have h0' := (solvesPathwiseAdditiveSDE_zero_drift (continuous_const.mul (hcW ω))
      (y₀ := 0) (Y := fun s ↦ diffusionArmProcess 0 σ₁ W 0 s ω)).mp
      (solvesPathwiseAdditiveSDE_diffusionArmProcess (LipschitzWith.const 0) σ₁ 0 hcW ω) t
    exact h0'
  rw [hsol, h0, Pi.zero_apply]
  ring

/-- Density-measure marginal law of the driftless Brownian arm `diffusionArmProcess 0 σ₁ W 0 t`
for $\sigma_1 > 0$ and $t > 0$. -/
theorem hasLaw_bmArmProcess_withDensity {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ ω, Continuous (fun t ↦ W t ω))
    {σ₁ : ℝ} (hσ₁ : 0 < σ₁) {t : ℝ≥0} (ht : 0 < t) :
    HasLaw (diffusionArmProcess 0 σ₁ W 0 t)
      (volume.withDensity (fun x ↦ ENNReal.ofReal (bmTransitionDensity σ₁ t x))) P := by
  have hlaw := hasLaw_bmArmProcess hW hcW σ₁ t
  have hv : (σ₁ ^ 2 * (t : ℝ)).toNNReal ≠ 0 := toNNReal_sq_mul_ne_zero hσ₁ ht
  rwa [gaussianReal_of_var_ne_zero 0 hv, gaussianPDF_def] at hlaw

private lemma abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x),
    div_le_one (Real.cosh_pos x)]
  have hsq : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  nlinarith [sq_abs (Real.sinh x), Real.cosh_pos x]

private lemma lipschitzWith_dmpsDrift {σ₂ Γ : ℝ} (hσ₂ : 0 < σ₂) (hΓ : 0 < Γ) :
    LipschitzWith (2 * Γ).toNNReal (dmpsDrift σ₂ Γ) := by
  have hdiff : Differentiable ℝ (dmpsDrift σ₂ Γ) := by
    rw [← doobModifiedDrift_dmpsDoobF hσ₂ hΓ]
    exact ((dmps_isPositiveDoobHarmonic hσ₂ hΓ).contDiff_one_doobModifiedDrift
      contDiff_const).differentiable one_ne_zero
  refine lipschitzWith_of_nnNorm_deriv_le hdiff fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, deriv_dmpsDrift hσ₂ hΓ x,
    Real.coe_toNNReal _ (by positivity)]
  have hpos : 0 < 2 * Γ * ((Real.cosh (dmpsRateA σ₂ Γ * x)) ^ 2)⁻¹ :=
    mul_pos (by positivity) (inv_pos.mpr (sq_pos_of_pos (Real.cosh_pos _)))
  rw [abs_of_pos hpos]
  exact mul_le_of_le_one_right (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (Real.one_le_cosh _)))

private lemma integral_Ioc_nnvolume_eq_intervalIntegral (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    ∫ s in Ioc 0 t, f s ∂nnvolume = ∫ s in (0 : ℝ)..(t : ℝ), f s.toNNReal := by
  have htm : timeMeasure t = nnvolume.restrict (Ioc 0 t) := by
    rw [timeMeasure_def, nnvolume_def]
  rw [← htm, integral_timeMeasure_eq_setIntegral,
    intervalIntegral.integral_of_le t.coe_nonneg]

/-- Marginal law of the DMPS diffusion `diffusionArmProcess (dmpsDrift σ₂ Γ) σ₂ W 0 t` for
$\sigma_2 > 0$, $\Gamma > 0$, and $t > 0$, established via Girsanov's change of measure and Itô's
formula applied to $\ln \cosh(A X_t)$. -/
theorem hasLaw_dmpsArmProcess {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ ω, Continuous (fun t ↦ W t ω))
    {σ₂ Γ : ℝ} (hσ₂ : 0 < σ₂) (hΓ : 0 < Γ) {t : ℝ≥0} (ht : 0 < t) :
    HasLaw (diffusionArmProcess (dmpsDrift σ₂ Γ) σ₂ W 0 t)
      (volume.withDensity (fun x ↦ ENNReal.ofReal (dmpsTransitionDensity σ₂ Γ t x))) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let μ := dmpsDrift σ₂ Γ
  let A := dmpsRateA σ₂ Γ
  let X := diffusionArmProcess μ σ₂ W 0
  let H_rev : ℝ≥0 → Ω → ℝ := fun s ω ↦ -(μ (X s ω) / σ₂)
  have hLip := lipschitzWith_dmpsDrift hσ₂ hΓ
  have hX_sa := stronglyAdapted_diffusionArmProcess hLip σ₂ 0 hW hcW
  have hX_meas : Measurable (X t) := ((hX_sa t).mono (ℱ.le t)).measurable
  have hX_ito := isItoProcess_diffusionArmProcess hLip σ₂ 0 hW hcW
  have hH_cont : Continuous (fun y : ℝ ↦ -(μ y / σ₂)) :=
    (hLip.continuous.div_const σ₂).neg
  have hH_pred : IsStronglyPredictable ℱ H_rev :=
    hH_cont.comp_stronglyMeasurable hX_ito.isStronglyPredictable_X
  have hH_bdd : ∀ s ω, |H_rev s ω| ≤ Real.sqrt (2 * Γ) := fun s ω ↦ by
    dsimp only [H_rev, μ]
    rw [abs_neg, abs_div, abs_of_pos hσ₂, dmpsDrift_apply, dmpsRateA_apply]
    have heq : σ₂ ^ 2 * (Real.sqrt (2 * Γ) / σ₂) *
          Real.tanh (Real.sqrt (2 * Γ) / σ₂ * X s ω) =
        σ₂ * (Real.sqrt (2 * Γ) * Real.tanh (Real.sqrt (2 * Γ) / σ₂ * X s ω)) := by
      field_simp [hσ₂.ne']
    rw [heq, abs_mul, abs_of_pos hσ₂, mul_div_cancel_left₀ _ hσ₂.ne', abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (abs_tanh_le_one _)
  have hH_bi : BrownianIntegrable ℱ P H_rev := brownianIntegrable_of_abs_le hH_pred hH_bdd
  have hH_loc : LocallyBrownianIntegrable ℱ P H_rev := hH_bi.locallyBrownianIntegrable
  obtain ⟨hQ_prob, hQP, _, hW₀_filt, _⟩ :=
    hW.isFilteredPreBrownianReal_girsanovDrift_of_bdd_on_Ioc (.of_forall hcW) hH_loc
      (T := t) (K := Real.sqrt (2 * Γ)) (fun s _ ω ↦ hH_bdd s ω)
  let Q := girsanovMeasure P (hW.stochasticExp H_rev) t
  let W₀ := girsanovDrift W H_rev t
  have hX_eq_W₀ : X t =ᵐ[P] fun ω ↦ σ₂ * W₀ t ω := by
    filter_upwards [ae_zero_at_zero_of_isFilteredPreBrownianReal hW] with ω hW0
    have hsol := (solvesPathwiseAdditiveSDE_diffusionArmProcess hLip σ₂ 0 hcW ω).eq_at t
    have hW₀_eval : W₀ t ω =
        W t ω + (∫ s in (0 : ℝ)..(t : ℝ), μ (X s.toNNReal ω)) / σ₂ := by
      dsimp only [W₀]
      rw [girsanovDrift_apply, min_self]
      have hH_int : ∫ s in Ioc 0 t, H_rev s ω ∂nnvolume =
          -(∫ s in (0 : ℝ)..(t : ℝ), μ (X s.toNNReal ω)) / σ₂ := by
        rw [integral_Ioc_nnvolume_eq_intervalIntegral]
        simp only [H_rev, intervalIntegral.integral_neg, intervalIntegral.integral_div]
        rw [neg_div]
      rw [hH_int]
      ring
    dsimp only [X, μ]
    rw [hW₀_eval, mul_add, mul_div_cancel₀ _ hσ₂.ne', hsol, hW0, Pi.zero_apply, mul_zero,
      sub_zero, zero_add]
    ring
  have hW₀_law : HasLaw (fun ω ↦ σ₂ * W₀ t ω) (gaussianReal 0 (σ₂ ^ 2 * (t : ℝ)).toNNReal) Q := by
    have hmul := gaussianReal_const_mul (hW₀_filt.hasLaw_eval t) σ₂
    have hvar : (.mk (σ₂ ^ 2) (sq_nonneg _) * t : ℝ≥0) = (σ₂ ^ 2 * (t : ℝ)).toNNReal := by
      ext
      simp [coe_toNNReal_sq_mul t.coe_nonneg]
    rwa [mul_zero, hvar] at hmul
  have hX_law_Q : HasLaw (X t) (gaussianReal 0 (σ₂ ^ 2 * (t : ℝ)).toNNReal) Q :=
    hW₀_law.congr (hQP hX_eq_W₀)
  let F : ℝ → ℝ := fun x ↦ Real.log (Real.cosh (A * x))
  have hcosh_c2 : ContDiff ℝ 2 (fun x ↦ Real.cosh (A * x)) := by
    have heq : (fun x ↦ Real.cosh (A * x)) =
        fun x ↦ (Real.exp (A * x) + Real.exp (-(A * x))) / 2 :=
      funext fun x ↦ Real.cosh_eq _
    rw [heq]
    exact (((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).add
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg)).div_const 2)
  have hF_c2 : ContDiff ℝ 2 F := hcosh_c2.log fun x ↦ (Real.cosh_pos (A * x)).ne'
  have hF_d1 : ∀ y, HasDerivAt F (A * Real.tanh (A * y)) y := fun y ↦ by
    have hd := (hasDerivAt_cosh_mul A y).log (Real.cosh_pos _).ne'
    refine hd.congr_deriv ?_
    rw [Real.tanh_eq_sinh_div_cosh]
    ring
  have hF_d2 : ∀ y, HasDerivAt (deriv F) (A ^ 2 * ((Real.cosh (A * y)) ^ 2)⁻¹) y := fun y ↦ by
    have heq : deriv F = fun z ↦ A * Real.tanh (A * z) := funext fun z ↦ (hF_d1 z).deriv
    rw [heq]
    have hc_pos : 0 < Real.cosh (A * y) := Real.cosh_pos _
    have htanh : HasDerivAt Real.tanh ((Real.cosh (A * y)) ^ 2)⁻¹ (A * y) := by
      convert (Real.hasDerivAt_sinh (A * y)).div (Real.hasDerivAt_cosh (A * y))
        hc_pos.ne' using 1
      · ext z; exact Real.tanh_eq_sinh_div_cosh z
      · have hsq := Real.cosh_sq_sub_sinh_sq (A * y)
        field_simp [hc_pos.ne']
        linarith
    have hcomp := (htanh.comp y ((hasDerivAt_id y).const_mul A)).const_mul A
    refine hcomp.congr_deriv ?_
    ring
  have hito := hX_ito.comp_contDiffOn_indist isOpen_univ hF_c2.contDiffOn
    (.of_forall fun _ _ ↦ mem_univ _)
  have hneg_ind : hW.localItoIntegral (fun s ω ↦ deriv F (X s ω) * σ₂) ≡ᵐ[P]
      -hW.localItoIntegral H_rev := by
    have hfn : (fun s ω ↦ deriv F (X s ω) * σ₂) = -H_rev := by
      ext s ω
      rw [(hF_d1 (X s ω)).deriv]
      dsimp only [Pi.neg_apply, H_rev, μ, A]
      rw [dmpsDrift_apply, dmpsRateA_apply]
      field_simp [hσ₂.ne']
    rw [hfn]
    exact hW.localItoIntegral_neg_indist (.of_forall hcW) hH_loc
  have hσA2 : σ₂ ^ 2 * A ^ 2 = 2 * Γ := by
    dsimp only [A]
    rw [dmpsRateA_apply, div_pow, Real.sq_sqrt (by positivity)]
    field_simp [hσ₂.ne']
  have hZ_eq_P : hW.stochasticExp H_rev t =ᵐ[P]
      fun ω ↦ Real.exp (Γ * (t : ℝ)) / Real.cosh (A * X t ω) := by
    filter_upwards [hito.ae_eq_eval t, hneg_ind.ae_eq_eval t] with ω hitoω hnegω
    have hF0 : F (X 0 ω) = 0 := by
      dsimp only [F, X]
      rw [diffusionArmProcess_zero, mul_zero, Real.cosh_zero, Real.log_one]
    have hdrift_pt : ∀ s : ℝ≥0,
        deriv F (X s ω) * μ (X s ω) + (1 / 2) * deriv (deriv F) (X s ω) * σ₂ ^ 2 =
          Γ + (1 / 2) * (H_rev s ω) ^ 2 := fun s ↦ by
      rw [(hF_d1 (X s ω)).deriv, (hF_d2 (X s ω)).deriv]
      dsimp only [μ, H_rev]
      rw [dmpsDrift_apply, show dmpsRateA σ₂ Γ = A from rfl, Real.tanh_eq_sinh_div_cosh]
      have hc : Real.cosh (A * X s ω) ≠ 0 := (Real.cosh_pos _).ne'
      have hch2 : Real.cosh (A * X s ω) ^ 2 = Real.sinh (A * X s ω) ^ 2 + 1 := by
        linarith [Real.cosh_sq_sub_sinh_sq (A * X s ω)]
      have hH_sq :
          (-(σ₂ ^ 2 * A * (Real.sinh (A * X s ω) / Real.cosh (A * X s ω)) / σ₂)) ^ 2 =
            2 * Γ * (Real.sinh (A * X s ω) ^ 2 / Real.cosh (A * X s ω) ^ 2) := by
        calc (-(σ₂ ^ 2 * A *
                (Real.sinh (A * X s ω) / Real.cosh (A * X s ω)) / σ₂)) ^ 2
            = (σ₂ ^ 2 * A ^ 2) *
                (Real.sinh (A * X s ω) ^ 2 / Real.cosh (A * X s ω) ^ 2) := by
              field_simp [hσ₂.ne']
          _ = 2 * Γ * (Real.sinh (A * X s ω) ^ 2 / Real.cosh (A * X s ω) ^ 2) := by
              rw [hσA2]
      rw [hH_sq]
      calc (A * (Real.sinh (A * X s ω) / Real.cosh (A * X s ω))) *
            (σ₂ ^ 2 * A * (Real.sinh (A * X s ω) / Real.cosh (A * X s ω))) +
            (1 / 2) * (A ^ 2 * (Real.cosh (A * X s ω) ^ 2)⁻¹) * σ₂ ^ 2
          = (σ₂ ^ 2 * A ^ 2) * (Real.sinh (A * X s ω) ^ 2 / Real.cosh (A * X s ω) ^ 2 +
              1 / (2 * Real.cosh (A * X s ω) ^ 2)) := by ring
        _ = 2 * Γ * (Real.sinh (A * X s ω) ^ 2 / Real.cosh (A * X s ω) ^ 2 +
              1 / (2 * Real.cosh (A * X s ω) ^ 2)) := by rw [hσA2]
        _ = Γ * ((Real.sinh (A * X s ω) ^ 2 + 1) / Real.cosh (A * X s ω) ^ 2) +
              Γ * (Real.sinh (A * X s ω) ^ 2 / Real.cosh (A * X s ω) ^ 2) := by ring
        _ = Γ * (Real.cosh (A * X s ω) ^ 2 / Real.cosh (A * X s ω) ^ 2) +
              (1 / 2) * (2 * Γ *
                (Real.sinh (A * X s ω) ^ 2 / Real.cosh (A * X s ω) ^ 2)) := by
            rw [← hch2]; ring
        _ = Γ + (1 / 2) * (2 * Γ *
              (Real.sinh (A * X s ω) ^ 2 / Real.cosh (A * X s ω) ^ 2)) := by
            rw [div_self (pow_ne_zero 2 hc), mul_one]
    have hdrift_int : ∫ s in Ioc 0 t,
          (deriv F (X s ω) * μ (X s ω) + (1 / 2) * deriv (deriv F) (X s ω) * σ₂ ^ 2)
          ∂nnvolume =
        Γ * (t : ℝ) + (1 / 2) * itoQuadVar H_rev t ω := by
      simp_rw [hdrift_pt, integral_Ioc_nnvolume_eq_intervalIntegral]
      have hcont_H : Continuous (fun s : ℝ ↦ (1 / 2 : ℝ) * (H_rev s.toNNReal ω) ^ 2) := by
        have hXc : Continuous (fun s : ℝ ↦ X s.toNNReal ω) :=
          (continuous_diffusionArmProcess hLip σ₂ 0 hcW ω).comp continuous_real_toNNReal
        exact continuous_const.mul ((hH_cont.comp hXc).pow 2)
      rw [intervalIntegral.integral_add intervalIntegrable_const (hcont_H.intervalIntegrable 0 t),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm (t : ℝ) Γ,
        intervalIntegral.integral_const_mul, itoQuadVar_apply,
        integral_Ioc_nnvolume_eq_intervalIntegral]
    rw [hF0, zero_add, hdrift_int, hnegω] at hitoω
    simp only [Pi.neg_apply, F] at hitoω
    rw [hW.stochasticExp_apply]
    have hexp_arg : hW.localItoIntegral H_rev t ω - (1 / 2) * itoQuadVar H_rev t ω =
        Γ * (t : ℝ) - Real.log (Real.cosh (A * X t ω)) := by
      dsimp only [X]
      linarith
    rw [hexp_arg, Real.exp_sub, Real.exp_log (Real.cosh_pos _)]
  have hZ_inv_Q : (fun ω ↦ (hW.stochasticExp H_rev t ω)⁻¹) =ᵐ[Q]
      fun ω ↦ doobRadonNikodym Γ (t : ℝ) (dmpsDoobF σ₂ Γ) 0 (X t ω) := by
    filter_upwards [hQP hZ_eq_P] with ω hω
    rw [hω, inv_div, div_eq_mul_inv, ← Real.exp_neg, ← neg_mul, doobRadonNikodym_apply,
      dmpsDoobF_apply, dmpsDoobF_apply, mul_zero, Real.cosh_zero, div_one]
    dsimp only [A]
    rw [mul_comm (dmpsRateA σ₂ Γ) (X t ω), mul_comm]
  have hZ_aem : AEMeasurable (hW.stochasticExp H_rev t) P :=
    (((hW.isStronglyPredictable_stochasticExp hH_pred).stronglyAdapted t).mono
      (ℱ.le t)).aemeasurable
  have hZ_nn : ∀ᵐ ω ∂P, 0 ≤ hW.stochasticExp H_rev t ω :=
    .of_forall fun ω ↦ hW.stochasticExp_nonneg H_rev t ω
  have ht_real : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht
  refine ⟨hX_meas.aemeasurable, ?_⟩
  ext S hS
  rw [Measure.map_apply hX_meas hS, withDensity_apply _ hS]
  have hP_real : P.real (X t ⁻¹' S) = ∫ x in S, dmpsTransitionDensity σ₂ Γ t x := by
    have hgir := setIntegral_girsanovMeasure_eq hZ_aem hZ_nn (hS.preimage hX_meas)
      (fun ω ↦ (hW.stochasticExp H_rev t ω)⁻¹)
    have hrhs_gir : ∫ ω in X t ⁻¹' S,
        hW.stochasticExp H_rev t ω • (hW.stochasticExp H_rev t ω)⁻¹ ∂P =
        P.real (X t ⁻¹' S) := by
      have hone : (fun ω ↦ hW.stochasticExp H_rev t ω • (hW.stochasticExp H_rev t ω)⁻¹) =
          fun _ ↦ (1 : ℝ) := funext fun ω ↦ by
        rw [smul_eq_mul, mul_inv_cancel₀ (hW.stochasticExp_pos H_rev t ω).ne']
      rw [hone, setIntegral_const, smul_eq_mul, mul_one]
    have hlhs_gir : ∫ ω in X t ⁻¹' S, (hW.stochasticExp H_rev t ω)⁻¹ ∂Q =
        ∫ ω in X t ⁻¹' S, doobRadonNikodym Γ (t : ℝ) (dmpsDoobF σ₂ Γ) 0 (X t ω) ∂Q :=
      setIntegral_congr_ae (hS.preimage hX_meas) (hZ_inv_Q.mono fun ω hω _ ↦ hω)
    let f : ℝ → ℝ := fun x ↦ doobRadonNikodym Γ (t : ℝ) (dmpsDoobF σ₂ Γ) 0 x
    have hQ_map : ∫ ω in X t ⁻¹' S, f (X t ω) ∂Q =
        ∫ x in S, f x ∂(gaussianReal 0 (σ₂ ^ 2 * (t : ℝ)).toNNReal) := by
      rw [← integral_indicator (hS.preimage hX_meas),
        show (X t ⁻¹' S).indicator (fun ω ↦ f (X t ω)) = fun ω ↦ (S.indicator f) (X t ω) from
          funext fun ω ↦ by
            by_cases hω : X t ω ∈ S <;> simp [hω],
        ← integral_indicator hS, ← hX_law_Q.map_eq, integral_map hX_meas.aemeasurable ?_]
      have hf_cont : Continuous f := by
        dsimp only [f, doobRadonNikodym]
        have hcosh : Continuous (fun x ↦ dmpsDoobF σ₂ Γ x) := by
          rw [dmpsDoobF_def]
          have heq : (fun x ↦ Real.cosh (dmpsRateA σ₂ Γ * x)) =
              fun x ↦ (Real.exp (dmpsRateA σ₂ Γ * x) + Real.exp (-(dmpsRateA σ₂ Γ * x))) / 2 :=
            funext fun x ↦ Real.cosh_eq _
          rw [heq]
          exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).add
            (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).div_const 2
        exact continuous_const.mul (hcosh.div_const _)
      exact (hf_cont.measurable.indicator hS).aestronglyMeasurable
    have hv : (σ₂ ^ 2 * (t : ℝ)).toNNReal ≠ 0 := toNNReal_sq_mul_ne_zero hσ₂ ht_real
    have hgauss : ∫ x in S, f x ∂(gaussianReal 0 (σ₂ ^ 2 * (t : ℝ)).toNNReal) =
        ∫ x in S, dmpsTransitionDensity σ₂ Γ t x := by
      rw [← integral_indicator hS, integral_gaussianReal_eq_integral_smul hv,
        ← integral_indicator hS]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ S
      · simp only [indicator_of_mem hx, smul_eq_mul, f]
        rw [← bmTransitionDensity_apply,
          ← dmpsTransitionDensity_div_bmTransitionDensity_eq hσ₂ hΓ.le ht_real x,
          mul_div_cancel₀ _ (bmTransitionDensity_pos hσ₂ ht_real x).ne']
      · simp [hx]
    change _ = _ at hgir
    rw [hrhs_gir, hlhs_gir] at hgir
    rw [← hgir, hQ_map, hgauss]
  have hint_dmps : IntegrableOn (dmpsTransitionDensity σ₂ Γ t) S := by
    have hint : Integrable (dmpsTransitionDensity σ₂ Γ t) volume := by
      rw [dmpsTransitionDensity_def]
      exact ((integrable_gaussianPDFReal _ _).add (integrable_gaussianPDFReal _ _)).const_mul _
    exact hint.integrableOn
  rw [← ofReal_measureReal (measure_ne_top _ _), hP_real,
    ofReal_integral_eq_lintegral_ofReal hint_dmps
      (.of_forall fun x ↦ (dmpsTransitionDensity_pos hσ₂ Γ ht_real x).le)]

/-! ### 3. Laplace transform representation at x = 0 and Karatzas condition erratum -/

/-- One-sided Laplace transform $\mathcal{L}[h](s) = \int_0^\infty h(u) e^{-s u}\,\mathrm{d}u$
on $(0, \infty)$. -/
noncomputable def laplaceTransform (h : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), h u * Real.exp (-s * u)

theorem laplaceTransform_def (h : ℝ → ℝ) :
    laplaceTransform h = fun s ↦ ∫ u in Ioi (0 : ℝ), h u * Real.exp (-s * u) := by rfl

@[simp, grind =]
theorem laplaceTransform_apply (h : ℝ → ℝ) (s : ℝ) :
    laplaceTransform h s = ∫ u in Ioi (0 : ℝ), h u * Real.exp (-s * u) := by rfl

/-- Printed $x = 0$ Laplace index-difference formula with prefactors $2 / \sigma_2^2$ and
$2 / \sigma_1^2$ as written in the source preprint, retained for counterexample verification. -/
noncomputable def paperPrintedLaplaceDiffAtZero (σ₁ σ₂ α Γ : ℝ) (h : ℝ → ℝ) : ℝ :=
  (2 / σ₂ ^ 2) *
      (laplaceTransform h (dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ) +
        laplaceTransform h (dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ)) -
    (2 / σ₁ ^ 2) * laplaceTransform h (bmRateB0 σ₁ α)

theorem paperPrintedLaplaceDiffAtZero_def (σ₁ σ₂ α Γ : ℝ) (h : ℝ → ℝ) :
    paperPrintedLaplaceDiffAtZero σ₁ σ₂ α Γ h =
      (2 / σ₂ ^ 2) *
          (laplaceTransform h (dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ) +
            laplaceTransform h (dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ)) -
        (2 / σ₁ ^ 2) * laplaceTransform h (bmRateB0 σ₁ α) := by rfl

@[simp, grind =]
theorem paperPrintedLaplaceDiffAtZero_apply (σ₁ σ₂ α Γ : ℝ) (h : ℝ → ℝ) :
    paperPrintedLaplaceDiffAtZero σ₁ σ₂ α Γ h =
      (2 / σ₂ ^ 2) *
          (laplaceTransform h (dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ) +
            laplaceTransform h (dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ)) -
        (2 / σ₁ ^ 2) * laplaceTransform h (bmRateB0 σ₁ α) := by rfl

/-- Exact Laplace transform representation of `gittinsIndexDiff σ₁ σ₂ α Γ h 0` with
reciprocal-rate coefficients $\frac{1}{\sigma_2^2 B}$ and $\frac{2}{\sigma_1^2 B_0}$. -/
theorem gittinsIndexDiff_at_zero_laplace {h : ℝ → ℝ} {σ₁ σ₂ α Γ k K : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hΓ : 0 < Γ)
    (hadm : IsAdmissibleRewardStructure h α k K) :
    gittinsIndexDiff σ₁ σ₂ α Γ h 0 =
      (1 / (σ₂ ^ 2 * dmpsRateB σ₂ α Γ)) *
          (laplaceTransform h (dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ) +
            laplaceTransform h (dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ)) -
        (2 / (σ₁ ^ 2 * bmRateB0 σ₁ α)) * laplaceTransform h (bmRateB0 σ₁ α) := by
  have hα : 0 < α := hadm.1
  let A := dmpsRateA σ₂ Γ
  let B := dmpsRateB σ₂ α Γ
  let B₀ := bmRateB0 σ₁ α
  have hA_pos : 0 < A := div_pos (Real.sqrt_pos.mpr (by positivity)) hσ₂
  have hB_pos : 0 < B := div_pos (Real.sqrt_pos.mpr (by positivity)) hσ₂
  have hB₀_pos : 0 < B₀ := div_pos (Real.sqrt_pos.mpr (by positivity)) hσ₁
  have hAB_lt : A < B :=
    div_lt_div_of_pos_right (Real.sqrt_lt_sqrt (by positivity) (by linarith)) hσ₂
  have hBmA_pos : 0 < B - A := sub_pos.mpr hAB_lt
  have hBpA_pos : 0 < B + A := add_pos hB_pos hA_pos
  have hprod_BA : σ₂ ^ 2 * (B - A) * (B + A) = 2 * α := by
    have hA2 : A ^ 2 = 2 * Γ / σ₂ ^ 2 := by
      dsimp only [A]; rw [dmpsRateA_apply, div_pow, Real.sq_sqrt (by positivity)]
    have hB2 : B ^ 2 = 2 * (α + Γ) / σ₂ ^ 2 := by
      dsimp only [B]; rw [dmpsRateB_apply, div_pow, Real.sq_sqrt (by positivity)]
    calc σ₂ ^ 2 * (B - A) * (B + A) = σ₂ ^ 2 * (B ^ 2 - A ^ 2) := by ring
      _ = σ₂ ^ 2 * (2 * α / σ₂ ^ 2) := by rw [hB2, hA2]; ring_nf
      _ = 2 * α := mul_div_cancel₀ _ (pow_ne_zero 2 hσ₂.ne')
  have hB0_sq : σ₁ ^ 2 * B₀ ^ 2 = 2 * α := by
    dsimp only [B₀]
    rw [bmRateB0_apply, div_pow, Real.sq_sqrt (by positivity)]
    field_simp [hσ₁.ne']
  have hrho_m : dmpsRhoMinus σ₂ α Γ 0 = 1 / (σ₂ ^ 2 * B * (B - A)) := by
    rw [dmpsRhoMinus_apply, mul_zero, Real.exp_zero, mul_one]
    change 2 / (2 * α + σ₂ ^ 2 * (B - A) ^ 2) = _
    have hden : 2 * α + σ₂ ^ 2 * (B - A) ^ 2 = 2 * σ₂ ^ 2 * B * (B - A) := by
      linear_combination -hprod_BA
    rw [hden]
    field_simp [hσ₂.ne', hB_pos.ne', hBmA_pos.ne']
  have hrho_p : dmpsRhoPlus σ₂ α Γ 0 = 1 / (σ₂ ^ 2 * B * (B + A)) := by
    rw [dmpsRhoPlus_apply, mul_zero, Real.exp_zero, mul_one]
    change 2 / (2 * α + σ₂ ^ 2 * (B + A) ^ 2) = _
    have hden : 2 * α + σ₂ ^ 2 * (B + A) ^ 2 = 2 * σ₂ ^ 2 * B * (B + A) := by
      linear_combination -hprod_BA
    rw [hden]
    field_simp [hσ₂.ne', hB_pos.ne', hBpA_pos.ne']
  have hqm : dmpsQuadMinus σ₂ α Γ h 0 = (B - A) * laplaceTransform h (B - A) := by
    simpa [B, A, zero_add, laplaceTransform_apply] using
      (dmpsQuadMinus_eq_add_deriv_integral hadm hσ₂ hΓ.le 0).1
  have hqp : dmpsQuadPlus σ₂ α Γ h 0 = (B + A) * laplaceTransform h (B + A) := by
    simpa [B, A, zero_add, laplaceTransform_apply] using
      (dmpsQuadPlus_eq_add_deriv_integral hadm hσ₂ hΓ.le 0).1
  have hbm0 : bmGittinsFormula σ₁ α h 0 = (2 / (σ₁ ^ 2 * B₀)) * laplaceTransform h B₀ := by
    have hbm := (mul_bmGittinsFormula_eq_add_deriv_integral hadm hσ₁ 0).1
    simp only [zero_add] at hbm
    rw [← laplaceTransform_apply] at hbm
    have hbm' : bmGittinsFormula σ₁ α h 0 = (B₀ / α) * laplaceTransform h B₀ := by
      field_simp [hα.ne'] at hbm ⊢
      linarith
    rw [hbm']
    congr 1
    field_simp [hα.ne', hσ₁.ne', hB₀_pos.ne']
    linarith [hB0_sq]
  rw [gittinsIndexDiff_apply, dmpsGittinsFormula_apply, hrho_m, hrho_p, hqm, hqp, hbm0]
  have h1 : (1 / (σ₂ ^ 2 * B * (B - A))) * ((B - A) * laplaceTransform h (B - A)) =
      (1 / (σ₂ ^ 2 * B)) * laplaceTransform h (B - A) := by
    field_simp [hσ₂.ne', hB_pos.ne', hBmA_pos.ne']
  have h2 : (1 / (σ₂ ^ 2 * B * (B + A))) * ((B + A) * laplaceTransform h (B + A)) =
      (1 / (σ₂ ^ 2 * B)) * laplaceTransform h (B + A) := by
    field_simp [hσ₂.ne', hB_pos.ne', hBpA_pos.ne']
  rw [h1, h2]
  change (1 / (σ₂ ^ 2 * B)) * laplaceTransform h (B - A) +
      (1 / (σ₂ ^ 2 * B)) * laplaceTransform h (B + A) - _ = _
  ring

private lemma laplaceTransform_tanhReward_pos {s : ℝ} (hs : 0 < s) :
    0 < laplaceTransform (tanhReward 2 0 1) s := by
  have hadm := isAdmissibleRewardStructure_tanhReward (α := 2) (k := 0) (K := 1)
    (by norm_num) (by norm_num)
  have hint : IntegrableOn (fun u ↦ tanhReward 2 0 1 u * Real.exp (-s * u)) (Ioi 0) volume := by
    refine ((integrableOn_exp_mul_Ioi (by linarith : -s < 0) 0).const_mul
      (max |(2 : ℝ) * 0| |(2 : ℝ) * 1|)).mono' ?_ ?_
    · exact (hadm.continuous.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (hadm.abs_le u) (Real.exp_pos _).le
  have hsub_le : Ioc (1 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun _ hu ↦ lt_trans zero_lt_one hu.1
  have hlow : (1 : ℝ) * Real.exp (-2 * s) ≤
      ∫ u in Ioc (1 : ℝ) 2, tanhReward 2 0 1 u * Real.exp (-s * u) := by
    have hconst : ∫ _ in Ioc (1 : ℝ) 2, Real.exp (-2 * s) = Real.exp (-2 * s) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num)]
      norm_num
    rw [one_mul, ← hconst]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hint.mono_set hsub_le) measurableSet_Ioc fun u hu ↦ ?_
    have hgt : 1 < tanhReward 2 0 1 u := by
      rw [tanhReward_apply, Real.tanh_eq_sinh_div_cosh]
      have hsh : 0 < Real.sinh u := Real.sinh_pos_iff.mpr (by linarith [hu.1])
      have hth : 0 < Real.sinh u / Real.cosh u := div_pos hsh (Real.cosh_pos u)
      linarith
    have hexp_le : Real.exp (-2 * s) ≤ Real.exp (-s * u) := by
      rw [Real.exp_le_exp]
      nlinarith [hu.2]
    calc Real.exp (-2 * s) ≤ 1 * Real.exp (-s * u) := by linarith
      _ ≤ tanhReward 2 0 1 u * Real.exp (-s * u) :=
        mul_le_mul_of_nonneg_right hgt.le (Real.exp_pos _).le
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun u ↦ tanhReward 2 0 1 u * Real.exp (-s * u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    have h0 : 0 < tanhReward 2 0 1 u := by
      simpa using (hadm.lt_of_mem u).1
    exact mul_nonneg h0.le (Real.exp_pos _).le
  have hmono := setIntegral_mono_set hint hnn hsub_le.eventuallySubset
  rw [laplaceTransform_apply]
  exact lt_of_lt_of_le (by positivity) (hlow.trans hmono)

/-- Explicit counterexample showing the printed Laplace formula at $x = 0$ differs strictly from
`gittinsIndexDiff` when $\sigma_1 = 2$, $\sigma_2 = 1$, $\alpha = 2$, $\Gamma = 6$, and
$h = \mathrm{tanhReward}\,2\,0\,1$. -/
theorem errata_laplaceDiffAtZero_ne :
    paperPrintedLaplaceDiffAtZero 2 1 2 6 (tanhReward 2 0 1) ≠
      gittinsIndexDiff 2 1 2 6 (tanhReward 2 0 1) 0 := by
  have hadm := isAdmissibleRewardStructure_tanhReward (α := 2) (k := 0) (K := 1)
    (by norm_num) (by norm_num)
  rw [gittinsIndexDiff_at_zero_laplace (by norm_num) (by norm_num) (by norm_num) hadm,
    paperPrintedLaplaceDiffAtZero_apply]
  have hB0 : bmRateB0 2 2 = 1 := by
    rw [bmRateB0_apply]
    have h4 : Real.sqrt (2 * 2) = 2 := by
      rw [show (2 * 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    norm_num
  have hB : dmpsRateB 1 2 6 = 4 := by
    rw [dmpsRateB_apply]
    have h16 : Real.sqrt (2 * (2 + 6)) = 4 := by
      rw [show (2 * (2 + 6) : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h16]
    norm_num
  have hA_lt : dmpsRateA 1 6 < dmpsRateB 1 2 6 := by
    rw [dmpsRateA_apply, dmpsRateB_apply]
    exact div_lt_div_of_pos_right (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)) (by norm_num)
  have hBp_pos : 0 < dmpsRateB 1 2 6 + dmpsRateA 1 6 := by
    rw [hB, dmpsRateA_apply]
    positivity
  have hBm_pos : 0 < dmpsRateB 1 2 6 - dmpsRateA 1 6 := sub_pos.mpr hA_lt
  have hLp := laplaceTransform_tanhReward_pos hBp_pos
  have hLm := laplaceTransform_tanhReward_pos hBm_pos
  have hlt : (1 / ((1 : ℝ) ^ 2 * dmpsRateB 1 2 6)) *
        (laplaceTransform (tanhReward 2 0 1) (dmpsRateB 1 2 6 + dmpsRateA 1 6) +
          laplaceTransform (tanhReward 2 0 1) (dmpsRateB 1 2 6 - dmpsRateA 1 6)) -
        (2 / ((2 : ℝ) ^ 2 * bmRateB0 2 2)) * laplaceTransform (tanhReward 2 0 1) (bmRateB0 2 2) <
      (2 / (1 : ℝ) ^ 2) *
        (laplaceTransform (tanhReward 2 0 1) (dmpsRateB 1 2 6 + dmpsRateA 1 6) +
          laplaceTransform (tanhReward 2 0 1) (dmpsRateB 1 2 6 - dmpsRateA 1 6)) -
        (2 / (2 : ℝ) ^ 2) * laplaceTransform (tanhReward 2 0 1) (bmRateB0 2 2) := by
    rw [hB] at hLp hLm
    rw [hB, hB0]
    linarith [hLp, hLm]
  exact hlt.ne'

/-- Counterexample refuting the global Karatzas condition for $\Gamma / \alpha < 2$: whenever
$\alpha / 2 \le \Gamma$, `dmpsDrift σ Γ` violates `SatisfiesKaratzasDriftCondition` at $x = 0$.
-/
theorem dmps_not_satisfiesKaratzasDriftCondition_of_half_le {σ α Γ : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (hΓα : α / 2 ≤ Γ) (α₀ β : ℝ) :
    ¬ SatisfiesKaratzasDriftCondition (dmpsDrift σ Γ) α α₀ β := by
  intro hkara
  rcases satisfiesKaratzasDriftCondition_iff.mp hkara with ⟨hα₀, -, hx⟩
  have hΓ : 0 < Γ := by linarith
  have h0 := (hx 0).1
  rw [deriv_dmpsDrift hσ hΓ 0, mul_zero, Real.cosh_zero, one_pow, inv_one, mul_one] at h0
  linarith

/-- Local Karatzas condition for the DMPS drift: for every $\sigma, \alpha, \Gamma > 0$ and any
$\alpha_0 \in (0, \alpha)$, there exists $x_+ \in \mathbb{R}$ such that
$\alpha_0 \le \alpha - m'(x) \le \alpha$ for all $x \ge x_+$. -/
theorem dmps_satisfiesLocalKaratzasCondition {σ α Γ : ℝ}
    (hσ : 0 < σ) (hΓ : 0 < Γ) {α₀ : ℝ} (hα₀ : α₀ ∈ Ioo 0 α) :
    ∃ x_plus : ℝ, ∀ x ≥ x_plus,
      α₀ ≤ α - deriv (dmpsDrift σ Γ) x ∧ α - deriv (dmpsDrift σ Γ) x ≤ α := by
  let A := dmpsRateA σ Γ
  have hA : 0 < A := div_pos (Real.sqrt_pos.mpr (by positivity)) hσ
  let R := Real.sqrt (2 * Γ / (α - α₀))
  have hα_diff : 0 < α - α₀ := sub_pos.mpr hα₀.2
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (div_pos (by positivity) hα_diff)
  refine ⟨Real.log (2 * R) / A, fun x hx ↦ ?_⟩
  have hAx : Real.log (2 * R) ≤ A * x := by
    calc Real.log (2 * R) = A * (Real.log (2 * R) / A) := by field_simp [hA.ne']
      _ ≤ A * x := mul_le_mul_of_nonneg_left hx hA.le
  have hexp : 2 * R ≤ Real.exp (A * x) := by
    calc 2 * R = Real.exp (Real.log (2 * R)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (A * x) := Real.exp_le_exp.mpr hAx
  have hcosh_ge : R ≤ Real.cosh (A * x) := by
    have h1 : Real.exp (A * x) / 2 ≤ Real.cosh (A * x) := by
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-(A * x))]
    linarith
  have hcosh_sq : 2 * Γ / (α - α₀) ≤ (Real.cosh (A * x)) ^ 2 := by
    have hsq : R ^ 2 = 2 * Γ / (α - α₀) := Real.sq_sqrt (div_nonneg (by positivity) hα_diff.le)
    rw [← hsq]
    exact pow_le_pow_left₀ hR_pos.le hcosh_ge 2
  have hsech : 2 * Γ * ((Real.cosh (A * x)) ^ 2)⁻¹ ≤ α - α₀ := by
    have hden_pos : 0 < (Real.cosh (A * x)) ^ 2 := sq_pos_of_pos (Real.cosh_pos _)
    rw [← div_eq_mul_inv, div_le_iff₀ hden_pos]
    have hmul := mul_le_mul_of_nonneg_left hcosh_sq hα_diff.le
    rwa [mul_div_cancel₀ _ hα_diff.ne'] at hmul
  rw [deriv_dmpsDrift hσ hΓ x]
  have hd_pos : 0 < 2 * Γ * ((Real.cosh (A * x)) ^ 2)⁻¹ :=
    mul_pos (by positivity) (inv_pos.mpr (sq_pos_of_pos (Real.cosh_pos _)))
  exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2311_13461
