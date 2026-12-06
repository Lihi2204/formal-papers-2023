module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Wang, Shuang Chen, Lianyong Qian,
   "Bell-INGARCH Model", arXiv:2311.11352, https://arxiv.org/abs/2311.11352. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.Bell.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Conditional Log-Likelihood, Score, Hessian, Observed Information, and Fisher Information

Formalizes the conditional density, conditional log-likelihood, Kullback–Leibler divergence
identifiability, first- and second-order Fréchet derivatives, observed information matrix `H_n(θ)`,
score unbiasedness, Bartlett's second identity, and conditional Fisher information matrix of
Section 4 of Ying Wang, Shuang Chen, and Lianyong Qian, *Bell-INGARCH Model* (`arXiv:2311.11352v1`),
built on `ProbabilityTheory.bellMeasure`.

## Main declarations

- **Conditional log-likelihood and Kullback–Leibler optimality**:
  `bellLogLikTerm`, `bellLogLikTerm_def`, `bellLogLikTerm_zero_left`,
  `log_bellMeasure_real_singleton_eq`, `exp_bellLogLikTerm_eq_bellMeasure_real_singleton`,
  `bellLogLikTerm_le_of_mul_exp_eq`, `bellLogLik`, `bellLogLik_def`, `bellLogLik_of_lt`,
  `bellLogLik_self`, `bellLogLik_succ`, `log_prod_bellMeasure_real_singleton_eq`,
  `bellKLDivergence`, `bellKLDivergence_def`, `bellKLDivergence_eq`,
  `bellKLDivergence_nonneg`, `bellKLDivergence_eq_zero_iff`.
- **Repaired score, optimality, Hessian, observed information, and conditional Fisher information**:
  `bellScoreCoeff`, `bellScoreCoeff_def`, `bellScoreCoeff_zero_left`, `bellHessianCoeff`,
  `bellHessianCoeff_def`, `bellHessianCoeff_zero_left`, `bellHessianCoeff_neg`, `bellFisherCoeff`,
  `bellFisherCoeff_def`, `bellFisherCoeff_pos`, `hasDerivAt_bellLogLikTerm`,
  `hasDerivAt_bellScoreCoeff`, `hasFDerivAt_bellScoreCoeff`, `hasFDerivAt_bellLogLikTerm`,
  `hasFDerivAt_bellLogLik`, `score_bellLogLik_eq_zero_of_isLocalMax`,
  `hasFDerivAt_bellScoreCoeff_comp`, `hasFDerivAt_fderiv_bellLogLikTerm`,
  `fderiv_fderiv_bellLogLikTerm_apply`, `fderiv_bellLogLikTerm_single_apply`,
  `fderiv_bellLogLik_single_apply`, `bellHessianMatrixTerm`, `bellHessianMatrixTerm_def`,
  `bellHessianMatrixTerm_apply`, `bellHessianMatrixTerm_eq`, `bellObservedInfoMatrix`,
  `bellObservedInfoMatrix_def`, `bellObservedInfoMatrix_apply`, `bellObservedInfoMatrix_of_lt`,
  `bellObservedInfoMatrix_eq_neg_hessian_bellLogLik`, `integral_bellScoreCoeff_bellMeasure`,
  `integral_neg_bellHessianCoeff_bellMeasure`, `variance_bellScoreCoeff_bellMeasure`,
  `bellFisherMatrix`, `bellFisherMatrix_def`, `bellFisherMatrix_apply`,
  `posSemidef_bellFisherMatrix`, `integral_neg_bellHessianMatrixTerm_bellMeasure`.

## Source correspondence

Corresponds to Section 4 (`main.tex`, lines 205–231):
- Kullback–Leibler divergence optimality, conditional density, and log-likelihood (`main.tex`,
  lines 207–216):
  `bellLogLikTerm`, `bellLogLikTerm_le_of_mul_exp_eq`, `bellLogLik`,
  `log_bellMeasure_real_singleton_eq`, `log_prod_bellMeasure_real_singleton_eq`,
  `bellKLDivergence`, `bellKLDivergence_eq`, `bellKLDivergence_nonneg`,
  `bellKLDivergence_eq_zero_iff`.
- Score vector, CML score optimality, second-derivative matrix, and observed information matrix
  $H_n(\theta)$ (`main.tex`, lines 218–230):
  `bellScoreCoeff`, `bellHessianCoeff`, `bellFisherCoeff`, `hasFDerivAt_bellLogLikTerm`,
  `hasFDerivAt_bellLogLik`, `score_bellLogLik_eq_zero_of_isLocalMax`, `hasFDerivAt_bellScoreCoeff`,
  `fderiv_fderiv_bellLogLikTerm_apply`, `bellHessianMatrixTerm`, `bellHessianMatrixTerm_eq`,
  `bellObservedInfoMatrix`, `bellObservedInfoMatrix_eq_neg_hessian_bellLogLik`,
  `integral_bellScoreCoeff_bellMeasure`, `integral_neg_bellHessianCoeff_bellMeasure`,
  `variance_bellScoreCoeff_bellMeasure`, `bellFisherMatrix`, `posSemidef_bellFisherMatrix`,
  `integral_neg_bellHessianMatrixTerm_bellMeasure`.

## Formalization notes

In `arXiv:2311.11352v1`, Section 4 (`main.tex`, lines 220 and 225):
- Line 220 prints the score factor of $l_t(\theta) = x_t \log \lambda_t + (-e^{\lambda_t} + 1)
  + \log B_{x_t} - \log(x_t!)$ as $x_t / \lambda_t - \lambda_t e^{\lambda_t}$, substituting the
  Bell mean $\lambda_t e^{\lambda_t}$ in place of $\frac{\mathrm{d}}{\mathrm{d}\lambda_t}
  e^{\lambda_t} = e^{\lambda_t}$. The true derivative with respect to $\lambda_t > 0$ is
  `bellScoreCoeff x lam = x / lam - exp lam` (`hasDerivAt_bellLogLikTerm`,
  `hasFDerivAt_bellLogLikTerm`).
- Line 225 prints the second-derivative prefactor as $-x_t / \lambda_t^2 - e^{\lambda_t} -
  \lambda_t^2 e^{\lambda_t}$ alongside the same score factor $x_t / \lambda_t - \lambda_t
  e^{\lambda_t}$. The true second derivative with respect to $\lambda_t > 0$ is
  `bellHessianCoeff x lam = -x / lam ^ 2 - exp lam` (`hasDerivAt_bellScoreCoeff`,
  `bellHessianMatrixTerm_eq`). See README.md (## Formalization Notes) and `Estimation.lean` for
  concrete disproofs on simulation scenario `(A1)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_11352

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Nat Topology ContDiff

/-! ### 1. Conditional log-likelihood of the Bell distribution -/

/-- Single-observation conditional log-likelihood contribution
`x * log lam + (-exp lam + 1) + log (B_x) - log (x!)` for an observation `x : ℕ` and positive
Bell intensity parameter `lam : ℝ`. -/
def bellLogLikTerm (x : ℕ) (lam : ℝ) : ℝ :=
  (x : ℝ) * Real.log lam + (-Real.exp lam + 1) + Real.log (x.bell : ℝ) -
    Real.log ((x ! : ℕ) : ℝ)

/-- Defining equation for `bellLogLikTerm`. -/
theorem bellLogLikTerm_def (x : ℕ) (lam : ℝ) :
    bellLogLikTerm x lam =
      (x : ℝ) * Real.log lam + (-Real.exp lam + 1) + Real.log (x.bell : ℝ) -
        Real.log ((x ! : ℕ) : ℝ) := by
  rfl

/-- For `0 < lam`, the logarithm of the singleton probability mass `(bellMeasure lam.toNNReal).real
{x}` equals `bellLogLikTerm x lam`. -/
theorem log_bellMeasure_real_singleton_eq {x : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    Real.log ((bellMeasure lam.toNNReal).real {x}) = bellLogLikTerm x lam := by
  have hcoe : ((lam.toNNReal : ℝ≥0) : ℝ) = lam := Real.coe_toNNReal lam hlam.le
  have hbell_pos : (0 : ℝ) < (x.bell : ℝ) := Nat.cast_pos.mpr (nat_bell_pos x)
  have hfac_pos : (0 : ℝ) < ((x ! : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos x)
  have hpow_ne : lam ^ x ≠ 0 := pow_ne_zero x hlam.ne'
  have hexp_ne : Real.exp (1 - Real.exp lam) ≠ 0 := (Real.exp_pos _).ne'
  rw [bellMeasure_real_singleton, hcoe,
    Real.log_div (mul_ne_zero (mul_ne_zero hpow_ne hexp_ne) hbell_pos.ne') hfac_pos.ne',
    Real.log_mul (mul_ne_zero hpow_ne hexp_ne) hbell_pos.ne',
    Real.log_mul hpow_ne hexp_ne, Real.log_pow, Real.log_exp, bellLogLikTerm_def]
  ring

/-- For `0 < lam`, the zero-observation log-likelihood term simplifies to `-exp lam + 1`. -/
theorem bellLogLikTerm_zero_left {lam : ℝ} (hlam : 0 < lam) :
    bellLogLikTerm 0 lam = -Real.exp lam + 1 := by
  rw [← log_bellMeasure_real_singleton_eq hlam, bellMeasure_real_singleton,
    Real.coe_toNNReal lam hlam.le]
  simp [sub_eq_neg_add]

/-- For `0 < lam`, exponentiating `bellLogLikTerm x lam` recovers the Bell singleton probability
mass `(bellMeasure lam.toNNReal).real {x}`. -/
theorem exp_bellLogLikTerm_eq_bellMeasure_real_singleton {x : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    Real.exp (bellLogLikTerm x lam) = (bellMeasure lam.toNNReal).real {x} := by
  rw [← log_bellMeasure_real_singleton_eq hlam]
  exact Real.exp_log (bellMeasure_real_singleton_pos (Real.toNNReal_pos.mpr hlam) x)

/-- Conditional log-likelihood `∑ t ∈ Finset.Icc pStar n, bellLogLikTerm (x t) (lam t)` over sample
indices `t ∈ [pStar, n]`. -/
def bellLogLik (x : ℕ → ℕ) (lam : ℕ → ℝ) (pStar n : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc pStar n, bellLogLikTerm (x t) (lam t)

/-- Defining equation for `bellLogLik`. -/
theorem bellLogLik_def (x : ℕ → ℕ) (lam : ℕ → ℝ) (pStar n : ℕ) :
    bellLogLik x lam pStar n = ∑ t ∈ Finset.Icc pStar n, bellLogLikTerm (x t) (lam t) := by
  rfl

@[simp]
theorem bellLogLik_of_lt {x : ℕ → ℕ} {lam : ℕ → ℝ} {pStar n : ℕ} (h : n < pStar) :
    bellLogLik x lam pStar n = 0 := by
  rw [bellLogLik_def, Finset.Icc_eq_empty (not_le.mpr h), Finset.sum_empty]

@[simp, grind =]
theorem bellLogLik_self (x : ℕ → ℕ) (lam : ℕ → ℝ) (t : ℕ) :
    bellLogLik x lam t t = bellLogLikTerm (x t) (lam t) := by simp [bellLogLik_def]

/-- One-step sample-extension identity for `bellLogLik` when `pStar ≤ n + 1`. -/
theorem bellLogLik_succ {x : ℕ → ℕ} {lam : ℕ → ℝ} {pStar n : ℕ} (h : pStar ≤ n + 1) :
    bellLogLik x lam pStar (n + 1) =
      bellLogLik x lam pStar n + bellLogLikTerm (x (n + 1)) (lam (n + 1)) := by
  rw [bellLogLik_def, bellLogLik_def, Finset.sum_Icc_succ_top h]

/-- When every intensity `lam t` on `Finset.Icc pStar n` is strictly positive, the logarithm of the
product of conditional Bell singleton probabilities equals `bellLogLik x lam pStar n`. -/
theorem log_prod_bellMeasure_real_singleton_eq {x : ℕ → ℕ} {lam : ℕ → ℝ} {pStar n : ℕ}
    (hlam : ∀ t ∈ Finset.Icc pStar n, 0 < lam t) :
    Real.log (∏ t ∈ Finset.Icc pStar n, (bellMeasure (lam t).toNNReal).real {x t}) =
      bellLogLik x lam pStar n := by
  rw [Real.log_prod fun t ht ↦
    (bellMeasure_real_singleton_pos (Real.toNNReal_pos.mpr (hlam t ht)) (x t)).ne', bellLogLik_def]
  exact Finset.sum_congr rfl fun t ht ↦ log_bellMeasure_real_singleton_eq (hlam t ht)

/-! ### 2. Repaired score, Hessian, observed information, and Fisher information -/

/-- Repaired scalar score coefficient `∂/∂lam (bellLogLikTerm x lam) = x / lam - exp lam`. -/
def bellScoreCoeff (x : ℕ) (lam : ℝ) : ℝ := (x : ℝ) / lam - Real.exp lam

/-- Defining equation for `bellScoreCoeff`. -/
theorem bellScoreCoeff_def (x : ℕ) (lam : ℝ) :
    bellScoreCoeff x lam = (x : ℝ) / lam - Real.exp lam := by
  rfl

/-- For `0 < lam`, the zero-observation scalar score coefficient equals `-exp lam`. -/
theorem bellScoreCoeff_zero_left {lam : ℝ} (hlam : 0 < lam) :
    bellScoreCoeff 0 lam = -Real.exp lam := by
  have hzero : (0 : ℝ) / lam = 0 := (div_eq_iff hlam.ne').mpr (zero_mul lam).symm
  rw [bellScoreCoeff_def, Nat.cast_zero, hzero, zero_sub]

/-- Repaired scalar second-derivative coefficient
`∂²/∂lam² (bellLogLikTerm x lam) = -x / lam ^ 2 - exp lam`. -/
def bellHessianCoeff (x : ℕ) (lam : ℝ) : ℝ := -(x : ℝ) / lam ^ 2 - Real.exp lam

/-- Defining equation for `bellHessianCoeff`. -/
theorem bellHessianCoeff_def (x : ℕ) (lam : ℝ) :
    bellHessianCoeff x lam = -(x : ℝ) / lam ^ 2 - Real.exp lam := by
  rfl

/-- For `0 < lam`, the zero-observation scalar Hessian coefficient equals `-exp lam`. -/
theorem bellHessianCoeff_zero_left {lam : ℝ} (hlam : 0 < lam) :
    bellHessianCoeff 0 lam = -Real.exp lam := by
  have hzero : -(0 : ℝ) / lam ^ 2 = 0 := (div_eq_iff (sq_pos_of_pos hlam).ne').mpr (by ring)
  rw [bellHessianCoeff_def, Nat.cast_zero, hzero, zero_sub]

/-- For `0 < lam`, every scalar Bell Hessian coefficient `bellHessianCoeff x lam` is strictly
negative, reflecting strict concavity of `bellLogLikTerm x` on `(0, ∞)`. -/
theorem bellHessianCoeff_neg (x : ℕ) {lam : ℝ} (hlam : 0 < lam) : bellHessianCoeff x lam < 0 := by
  rw [bellHessianCoeff_def]
  have hterm : -(x : ℝ) / lam ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg x)) (sq_pos_of_pos hlam).le
  linarith [Real.exp_pos lam]

/-- Scalar conditional Fisher information coefficient `exp lam / lam + exp lam` of the Bell family
at intensity `lam`. -/
def bellFisherCoeff (lam : ℝ) : ℝ := Real.exp lam / lam + Real.exp lam

/-- Defining equation for `bellFisherCoeff`. -/
theorem bellFisherCoeff_def (lam : ℝ) : bellFisherCoeff lam =
    Real.exp lam / lam + Real.exp lam := by
  rfl

/-- For `0 < lam`, the Bell Fisher information coefficient `bellFisherCoeff lam` is strictly
positive. -/
theorem bellFisherCoeff_pos {lam : ℝ} (hlam : 0 < lam) : 0 < bellFisherCoeff lam := by
  rw [bellFisherCoeff_def]; positivity

/-- Ordinary derivative of `lam ↦ bellLogLikTerm x lam` at `0 < lam`:
`∂_lam bellLogLikTerm x lam = bellScoreCoeff x lam`. -/
theorem hasDerivAt_bellLogLikTerm {x : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (bellLogLikTerm x) (bellScoreCoeff x lam) lam := by
  have hlog : HasDerivAt (fun u : ℝ ↦ (x : ℝ) * Real.log u) ((x : ℝ) * lam⁻¹) lam :=
    (Real.hasDerivAt_log hlam.ne').const_mul (x : ℝ)
  have hexp : HasDerivAt (fun u : ℝ ↦ -Real.exp u + 1) (-Real.exp lam) lam :=
    (Real.hasDerivAt_exp lam).neg.add_const 1
  have hsum := ((hlog.add hexp).add_const (Real.log (x.bell : ℝ))).sub_const
    (Real.log ((x ! : ℕ) : ℝ))
  convert hsum using 1
  · ext u
    simp [bellLogLikTerm_def]
  · rw [bellScoreCoeff_def, div_eq_mul_inv, sub_eq_add_neg]

/-- Ordinary derivative of `lam ↦ bellScoreCoeff x lam` at `0 < lam`:
`∂_lam bellScoreCoeff x lam = bellHessianCoeff x lam`. -/
theorem hasDerivAt_bellScoreCoeff {x : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (bellScoreCoeff x) (bellHessianCoeff x lam) lam := by
  have hdiv : HasDerivAt (fun u : ℝ ↦ (x : ℝ) / u) (-(x : ℝ) / lam ^ 2) lam := by
    simpa only [div_eq_mul_inv, mul_neg, neg_mul] using
      (hasDerivAt_inv hlam.ne').const_mul (x : ℝ)
  convert hdiv.sub (Real.hasDerivAt_exp lam) using 1
  · ext u; rfl
  · rfl

/-- Fréchet derivative of `bellScoreCoeff x` on `ℝ` at `0 < lam`. -/
theorem hasFDerivAt_bellScoreCoeff {x : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    HasFDerivAt (bellScoreCoeff x) (bellHessianCoeff x lam • ContinuousLinearMap.id ℝ ℝ) lam := by
  convert (hasDerivAt_bellScoreCoeff hlam).hasFDerivAt using 1
  ext
  simp [mul_comm]

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Chain-rule Fréchet derivative of `η ↦ bellLogLikTerm x (lam η)` at `θ` when `lam` has Fréchet
derivative `lam'` at `θ` and `0 < lam θ`. -/
theorem hasFDerivAt_bellLogLikTerm (x : ℕ) {lam : E → ℝ} {lam' : E →L[ℝ] ℝ} {θ : E}
    (hlam : HasFDerivAt lam lam' θ) (hpos : 0 < lam θ) :
    HasFDerivAt (fun η ↦ bellLogLikTerm x (lam η)) (bellScoreCoeff x (lam θ) • lam') θ := by
  convert (hasDerivAt_bellLogLikTerm hpos).comp_hasFDerivAt θ hlam using 1
  ext v
  simp

/-- Fréchet derivative of the conditional log-likelihood `η ↦ bellLogLik x (lam · η) pStar n` at `θ`
when each intensity map `lam t` (`t ∈ Finset.Icc pStar n`) has Fréchet derivative `lam' t` at `θ`
and satisfies `0 < lam t θ`. -/
theorem hasFDerivAt_bellLogLik (x : ℕ → ℕ) {lam : ℕ → E → ℝ} {lam' : ℕ → E →L[ℝ] ℝ} {θ : E}
    (pStar n : ℕ) (hlam : ∀ t ∈ Finset.Icc pStar n, HasFDerivAt (lam t) (lam' t) θ)
    (hpos : ∀ t ∈ Finset.Icc pStar n, 0 < lam t θ) :
    HasFDerivAt (fun η ↦ bellLogLik x (fun t ↦ lam t η) pStar n)
      (∑ t ∈ Finset.Icc pStar n, bellScoreCoeff (x t) (lam t θ) • lam' t) θ := by
  simpa only [bellLogLik_def] using
    HasFDerivAt.fun_sum fun t ht ↦ hasFDerivAt_bellLogLikTerm (x t) (hlam t ht) (hpos t ht)

/-- First-order score optimality for conditional maximum likelihood: at any local maximizer `θ` of
`η ↦ bellLogLik x (fun t ↦ lam t η) pStar n` where each `lam t` (`t ∈ Finset.Icc pStar n`) has
Fréchet derivative `lam' t` at `θ` and satisfies `0 < lam t θ`, the repaired score functional
vanishes. -/
theorem score_bellLogLik_eq_zero_of_isLocalMax {x : ℕ → ℕ} {lam : ℕ → E → ℝ}
    {lam' : ℕ → E →L[ℝ] ℝ} {θ : E} {pStar n : ℕ}
    (hmax : IsLocalMax (fun η ↦ bellLogLik x (fun t ↦ lam t η) pStar n) θ)
    (hlam : ∀ t ∈ Finset.Icc pStar n, HasFDerivAt (lam t) (lam' t) θ)
    (hpos : ∀ t ∈ Finset.Icc pStar n, 0 < lam t θ) :
    ∑ t ∈ Finset.Icc pStar n, bellScoreCoeff (x t) (lam t θ) • lam' t = 0 :=
  hmax.hasFDerivAt_eq_zero (hasFDerivAt_bellLogLik x pStar n hlam hpos)

/-- Chain-rule Fréchet derivative of the composite score factor `η ↦ bellScoreCoeff x (lam η)` at
`θ` when `lam` has Fréchet derivative `lam'` at `θ` and `0 < lam θ`. -/
theorem hasFDerivAt_bellScoreCoeff_comp (x : ℕ) {lam : E → ℝ} {lam' : E →L[ℝ] ℝ} {θ : E}
    (hlam : HasFDerivAt lam lam' θ) (hpos : 0 < lam θ) :
    HasFDerivAt (fun η ↦ bellScoreCoeff x (lam η)) (bellHessianCoeff x (lam θ) • lam') θ := by
  convert (hasDerivAt_bellScoreCoeff hpos).comp_hasFDerivAt θ hlam using 1
  ext v
  simp

/-- Second-order Fréchet derivative of `η ↦ bellLogLikTerm x (lam η)` at `θ` when `lam` has first
derivative `lam'` on a neighborhood of `θ`, `lam'` has Fréchet derivative `lam''` at `θ`, and
`0 < lam θ`. -/
theorem hasFDerivAt_fderiv_bellLogLikTerm (x : ℕ) {lam : E → ℝ} {lam' : E → E →L[ℝ] ℝ}
    {lam'' : E →L[ℝ] E →L[ℝ] ℝ} {θ : E}
    (hlam : ∀ᶠ η in 𝓝 θ, HasFDerivAt lam (lam' η) η)
    (hlam'' : HasFDerivAt lam' lam'' θ) (hpos : 0 < lam θ) :
    HasFDerivAt (fderiv ℝ fun η ↦ bellLogLikTerm x (lam η))
      (bellScoreCoeff x (lam θ) • lam'' +
        (bellHessianCoeff x (lam θ) • lam' θ).smulRight (lam' θ)) θ := by
  have hlam_θ : HasFDerivAt lam (lam' θ) θ := hlam.self_of_nhds
  have hpos_ev : ∀ᶠ η in 𝓝 θ, 0 < lam η :=
    hlam_θ.continuousAt.eventually (isOpen_Ioi.mem_nhds hpos)
  have heq : (fderiv ℝ fun η ↦ bellLogLikTerm x (lam η)) =ᶠ[𝓝 θ]
      fun η ↦ bellScoreCoeff x (lam η) • lam' η := by
    filter_upwards [hlam, hpos_ev] with η hη hpos_η
    exact (hasFDerivAt_bellLogLikTerm x hη hpos_η).fderiv
  have hscore : HasFDerivAt (fun η ↦ bellScoreCoeff x (lam η))
      (bellHessianCoeff x (lam θ) • lam' θ) θ :=
    hasFDerivAt_bellScoreCoeff_comp x hlam_θ hpos
  exact (hscore.smul hlam'').congr_of_eventuallyEq heq

/-- Bilinear evaluation of the second Fréchet derivative of `η ↦ bellLogLikTerm x (lam η)` at `θ` on
directions `u v : E`. -/
theorem fderiv_fderiv_bellLogLikTerm_apply (x : ℕ) {lam : E → ℝ} {lam' : E → E →L[ℝ] ℝ}
    {lam'' : E →L[ℝ] E →L[ℝ] ℝ} {θ : E}
    (hlam : ∀ᶠ η in 𝓝 θ, HasFDerivAt lam (lam' η) η)
    (hlam'' : HasFDerivAt lam' lam'' θ) (hpos : 0 < lam θ) (u v : E) :
    fderiv ℝ (fderiv ℝ fun η ↦ bellLogLikTerm x (lam η)) θ u v =
      bellHessianCoeff x (lam θ) * (lam' θ u * lam' θ v) +
        bellScoreCoeff x (lam θ) * lam'' u v := by
  rw [(hasFDerivAt_fderiv_bellLogLikTerm x hlam hlam'' hpos).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

end NormedSpace

section CoordinateCalculus

/-- Coordinate partial derivative of `η ↦ bellLogLikTerm x (lam η)` along basis vector
`Pi.single i 1` when `lam : (Fin d → ℝ) → ℝ` is differentiable at `θ` and `0 < lam θ`. -/
theorem fderiv_bellLogLikTerm_single_apply {d : ℕ} (x : ℕ) {lam : (Fin d → ℝ) → ℝ}
    {θ : Fin d → ℝ} (hlam : DifferentiableAt ℝ lam θ) (hpos : 0 < lam θ) (i : Fin d) :
    fderiv ℝ (fun η ↦ bellLogLikTerm x (lam η)) θ (Pi.single i 1) =
      bellScoreCoeff x (lam θ) * fderiv ℝ lam θ (Pi.single i 1) := by
  rw [(hasFDerivAt_bellLogLikTerm x hlam.hasFDerivAt hpos).fderiv]
  simp

/-- Coordinate partial derivative of `η ↦ bellLogLik x (lam · η) pStar n` along `Pi.single i 1`. -/
theorem fderiv_bellLogLik_single_apply {d : ℕ} (x : ℕ → ℕ) {lam : ℕ → (Fin d → ℝ) → ℝ}
    {θ : Fin d → ℝ} (pStar n : ℕ)
    (hlam : ∀ t ∈ Finset.Icc pStar n, DifferentiableAt ℝ (lam t) θ)
    (hpos : ∀ t ∈ Finset.Icc pStar n, 0 < lam t θ) (i : Fin d) :
    fderiv ℝ (fun η ↦ bellLogLik x (fun t ↦ lam t η) pStar n) θ (Pi.single i 1) =
      ∑ t ∈ Finset.Icc pStar n,
        bellScoreCoeff (x t) (lam t θ) * fderiv ℝ (lam t) θ (Pi.single i 1) := by
  rw [(hasFDerivAt_bellLogLik x pStar n (fun t ht ↦ (hlam t ht).hasFDerivAt) hpos).fderiv]
  simp

/-- Single-observation coordinate Hessian matrix of `η ↦ bellLogLikTerm x (lam η)` at
`θ : Fin d → ℝ`, with `(i, j)` entry given by the iterated Fréchet derivative along basis vectors
`Pi.single i 1` and `Pi.single j 1`. -/
def bellHessianMatrixTerm {d : ℕ} (x : ℕ) (lam : (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fderiv ℝ fun η ↦ bellLogLikTerm x (lam η)) θ (Pi.single i 1) (Pi.single j 1)

/-- Defining equation for `bellHessianMatrixTerm`. -/
theorem bellHessianMatrixTerm_def {d : ℕ} (x : ℕ) (lam : (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ) :
    bellHessianMatrixTerm x lam θ =
      Matrix.of fun i j ↦
        fderiv ℝ (fderiv ℝ fun η ↦ bellLogLikTerm x (lam η)) θ (Pi.single i 1) (Pi.single j 1) := by
  rfl

@[simp, grind =]
theorem bellHessianMatrixTerm_apply {d : ℕ} (x : ℕ) (lam : (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ)
    (i j : Fin d) :
    bellHessianMatrixTerm x lam θ i j =
      fderiv ℝ (fderiv ℝ fun η ↦ bellLogLikTerm x (lam η)) θ (Pi.single i 1) (Pi.single j 1) := by
  rfl

/-- Repaired second-derivative matrix decomposition for `bellHessianMatrixTerm`: when `lam` is `C²`
at `θ` and `0 < lam θ`, `∇²(bellLogLikTerm x ∘ lam)(θ)` equals
`bellHessianCoeff x (lam θ) • (∇lam(θ) ⊗ ∇lam(θ)) + bellScoreCoeff x (lam θ) • ∇²lam(θ)`. -/
theorem bellHessianMatrixTerm_eq {d : ℕ} (x : ℕ) {lam : (Fin d → ℝ) → ℝ} {θ : Fin d → ℝ}
    (hlam : ContDiffAt ℝ 2 lam θ) (hpos : 0 < lam θ) :
    bellHessianMatrixTerm x lam θ =
      bellHessianCoeff x (lam θ) •
          Matrix.vecMulVec (fun i ↦ fderiv ℝ lam θ (Pi.single i 1))
            (fun j ↦ fderiv ℝ lam θ (Pi.single j 1)) +
        bellScoreCoeff x (lam θ) •
          Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ lam) θ (Pi.single i 1) (Pi.single j 1) := by
  have hlam' : ∀ᶠ η in 𝓝 θ, HasFDerivAt lam (fderiv ℝ lam η) η :=
    (hlam.eventually_differentiableAt (by norm_num)).mono fun _ hη ↦ hη.hasFDerivAt
  have hlam'' : HasFDerivAt (fderiv ℝ lam) (fderiv ℝ (fderiv ℝ lam) θ) θ :=
    ((hlam.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  ext i j
  rw [bellHessianMatrixTerm_apply, fderiv_fderiv_bellLogLikTerm_apply x hlam' hlam'' hpos]
  simp [Matrix.vecMulVec_apply]

/-- Observed information matrix `H_n(θ) = -∑_{t ∈ Icc pStar n} ∇² l_t(θ)` of the conditional
Bell log-likelihood on `Fin d → ℝ`. -/
def bellObservedInfoMatrix {d : ℕ} (x : ℕ → ℕ) (lam : ℕ → (Fin d → ℝ) → ℝ)
    (pStar n : ℕ) (θ : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  -∑ t ∈ Finset.Icc pStar n, bellHessianMatrixTerm (x t) (lam t) θ

/-- Defining equation for `bellObservedInfoMatrix`. -/
theorem bellObservedInfoMatrix_def {d : ℕ} (x : ℕ → ℕ) (lam : ℕ → (Fin d → ℝ) → ℝ)
    (pStar n : ℕ) (θ : Fin d → ℝ) :
    bellObservedInfoMatrix x lam pStar n θ =
      -∑ t ∈ Finset.Icc pStar n, bellHessianMatrixTerm (x t) (lam t) θ := by
  rfl

@[simp, grind =]
theorem bellObservedInfoMatrix_apply {d : ℕ} (x : ℕ → ℕ) (lam : ℕ → (Fin d → ℝ) → ℝ)
    (pStar n : ℕ) (θ : Fin d → ℝ) (i j : Fin d) :
    bellObservedInfoMatrix x lam pStar n θ i j =
      -∑ t ∈ Finset.Icc pStar n, bellHessianMatrixTerm (x t) (lam t) θ i j := by
  simp [bellObservedInfoMatrix_def, Matrix.sum_apply]

@[simp]
theorem bellObservedInfoMatrix_of_lt {d : ℕ} {x : ℕ → ℕ} {lam : ℕ → (Fin d → ℝ) → ℝ}
    {pStar n : ℕ} (h : n < pStar) (θ : Fin d → ℝ) :
    bellObservedInfoMatrix x lam pStar n θ = 0 := by
  rw [bellObservedInfoMatrix_def, Finset.Icc_eq_empty (not_le.mpr h), Finset.sum_empty, neg_zero]

/-- When each intensity map `lam t` (`t ∈ Finset.Icc pStar n`) is `C²` at `θ` and strictly positive
at `θ`, `bellObservedInfoMatrix x lam pStar n θ` equals the negative coordinate Hessian matrix of
the total conditional log-likelihood `η ↦ bellLogLik x (lam · η) pStar n`. -/
theorem bellObservedInfoMatrix_eq_neg_hessian_bellLogLik {d : ℕ} (x : ℕ → ℕ)
    {lam : ℕ → (Fin d → ℝ) → ℝ} {θ : Fin d → ℝ} (pStar n : ℕ)
    (hlam : ∀ t ∈ Finset.Icc pStar n, ContDiffAt ℝ 2 (lam t) θ)
    (hpos : ∀ t ∈ Finset.Icc pStar n, 0 < lam t θ) :
    bellObservedInfoMatrix x lam pStar n θ =
      -Matrix.of fun i j ↦
        fderiv ℝ (fderiv ℝ fun η ↦ bellLogLik x (fun t ↦ lam t η) pStar n) θ
          (Pi.single i 1) (Pi.single j 1) := by
  have hev_t : ∀ t ∈ Finset.Icc pStar n,
      (∀ᶠ η in 𝓝 θ, HasFDerivAt (lam t) (fderiv ℝ (lam t) η) η) ∧
        (∀ᶠ η in 𝓝 θ, 0 < lam t η) := fun t ht ↦ by
    have hd : ∀ᶠ η in 𝓝 θ, HasFDerivAt (lam t) (fderiv ℝ (lam t) η) η :=
      ((hlam t ht).eventually_differentiableAt (by norm_num)).mono fun _ hη ↦ hη.hasFDerivAt
    exact ⟨hd, (hd.self_of_nhds).continuousAt.eventually (isOpen_Ioi.mem_nhds (hpos t ht))⟩
  have hsum_ev : ∀ᶠ η in 𝓝 θ, ∀ t ∈ Finset.Icc pStar n,
      HasFDerivAt (lam t) (fderiv ℝ (lam t) η) η ∧ 0 < lam t η :=
    (Filter.eventually_all_finset (Finset.Icc pStar n)).mpr fun t ht ↦
      (hev_t t ht).1.and (hev_t t ht).2
  have hfderiv_sum :
      (fderiv ℝ fun η ↦ bellLogLik x (fun t ↦ lam t η) pStar n) =ᶠ[𝓝 θ]
        fun η ↦ ∑ t ∈ Finset.Icc pStar n,
          fderiv ℝ (fun ψ ↦ bellLogLikTerm (x t) (lam t ψ)) η := by
    filter_upwards [hsum_ev] with η hη
    rw [(hasFDerivAt_bellLogLik x pStar n (fun t ht ↦ (hη t ht).1) (fun t ht ↦ (hη t ht).2)).fderiv]
    exact Finset.sum_congr rfl fun t ht ↦
      ((hasFDerivAt_bellLogLikTerm (x t) (hη t ht).1 (hη t ht).2).fderiv).symm
  have hterm_d2 : ∀ t ∈ Finset.Icc pStar n,
      HasFDerivAt (fderiv ℝ fun ψ ↦ bellLogLikTerm (x t) (lam t ψ))
        (fderiv ℝ (fderiv ℝ fun ψ ↦ bellLogLikTerm (x t) (lam t ψ)) θ) θ := fun t ht ↦ by
    have hd2 : HasFDerivAt (fderiv ℝ (lam t)) (fderiv ℝ (fderiv ℝ (lam t)) θ) θ :=
      (((hlam t ht).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    exact (hasFDerivAt_fderiv_bellLogLikTerm (x t) (hev_t t ht).1 hd2 (hpos t ht)
      ).differentiableAt.hasFDerivAt
  have hsum_d2 : HasFDerivAt (fderiv ℝ fun η ↦ bellLogLik x (fun t ↦ lam t η) pStar n)
      (∑ t ∈ Finset.Icc pStar n,
        fderiv ℝ (fderiv ℝ fun ψ ↦ bellLogLikTerm (x t) (lam t ψ)) θ) θ :=
    (HasFDerivAt.fun_sum hterm_d2).congr_of_eventuallyEq hfderiv_sum
  ext i j
  rw [bellObservedInfoMatrix_apply, Matrix.neg_apply, Matrix.of_apply, hsum_d2.fderiv]
  simp [bellHessianMatrixTerm_apply]

end CoordinateCalculus

/-! ### 3. Bell-measure score unbiasedness, Bartlett identity, and Fisher PSD -/

private lemma integrable_natCast_bellMeasure (θ : ℝ≥0) :
    Integrable (fun x : ℕ ↦ (x : ℝ)) (bellMeasure θ) :=
  memLp_one_iff_integrable.mp (memLp_natCast_bellMeasure θ 1)

private lemma integrable_bellScoreCoeff_bellMeasure (θ : ℝ≥0) (lam : ℝ) :
    Integrable (fun x : ℕ ↦ bellScoreCoeff x lam) (bellMeasure θ) := by
  have heq : (fun x : ℕ ↦ bellScoreCoeff x lam) = fun x : ℕ ↦ (x : ℝ) / lam - Real.exp lam := rfl
  rw [heq]
  exact Integrable.sub (Integrable.div_const (integrable_natCast_bellMeasure θ) lam)
    (integrable_const _)

private lemma integrable_neg_bellHessianCoeff_bellMeasure (θ : ℝ≥0) (lam : ℝ) :
    Integrable (fun x : ℕ ↦ -bellHessianCoeff x lam) (bellMeasure θ) := by
  have heq : (fun x : ℕ ↦ -bellHessianCoeff x lam) =
      fun x : ℕ ↦ (x : ℝ) / lam ^ 2 + Real.exp lam := by
    ext x; rw [bellHessianCoeff_def]; ring
  rw [heq]
  exact Integrable.add (Integrable.div_const (integrable_natCast_bellMeasure θ) (lam ^ 2))
    (integrable_const _)

/-- Score unbiasedness for the Bell distribution: for `0 < lam`, the expected repaired score
coefficient `bellScoreCoeff x lam` under `bellMeasure lam.toNNReal` is identically zero. -/
theorem integral_bellScoreCoeff_bellMeasure {lam : ℝ} (hlam : 0 < lam) :
    ∫ x : ℕ, bellScoreCoeff x lam ∂bellMeasure lam.toNNReal = 0 := by
  have hcoe : ((lam.toNNReal : ℝ≥0) : ℝ) = lam := Real.coe_toNNReal lam hlam.le
  simp only [bellScoreCoeff_def]
  rw [integral_sub ((integrable_natCast_bellMeasure lam.toNNReal).div_const lam)
      (integrable_const _),
    integral_div, integral_natCast_bellMeasure, integral_const, hcoe]
  simp only [probReal_univ, one_smul]
  have hne : lam ≠ 0 := hlam.ne'
  field_simp; ring

/-- Scalar Fisher information identity: for `0 < lam`, the expected negative second-derivative
coefficient `-bellHessianCoeff x lam` under `bellMeasure lam.toNNReal` equals
`bellFisherCoeff lam = exp lam / lam + exp lam`. -/
theorem integral_neg_bellHessianCoeff_bellMeasure {lam : ℝ} (hlam : 0 < lam) :
    ∫ x : ℕ, (-bellHessianCoeff x lam) ∂bellMeasure lam.toNNReal = bellFisherCoeff lam := by
  have hcoe : ((lam.toNNReal : ℝ≥0) : ℝ) = lam := Real.coe_toNNReal lam hlam.le
  have hcongr : (fun x : ℕ ↦ -bellHessianCoeff x lam) =
      fun x : ℕ ↦ (x : ℝ) / lam ^ 2 + Real.exp lam := by ext x; rw [bellHessianCoeff_def]; ring
  rw [hcongr, integral_add ((integrable_natCast_bellMeasure lam.toNNReal).div_const _)
      (integrable_const _),
    integral_div, integral_natCast_bellMeasure, integral_const, hcoe, bellFisherCoeff_def]
  simp only [probReal_univ, one_smul]
  have hne : lam ≠ 0 := hlam.ne'
  field_simp

/-- Bartlett's second identity for the Bell score: for `0 < lam`, the variance of
`x ↦ bellScoreCoeff x lam` under `bellMeasure lam.toNNReal` equals `bellFisherCoeff lam`. -/
theorem variance_bellScoreCoeff_bellMeasure {lam : ℝ} (hlam : 0 < lam) :
    variance (fun x : ℕ ↦ bellScoreCoeff x lam) (bellMeasure lam.toNNReal) =
      bellFisherCoeff lam := by
  have hcoe : ((lam.toNNReal : ℝ≥0) : ℝ) = lam := Real.coe_toNNReal lam hlam.le
  have hcongr : (fun x : ℕ ↦ bellScoreCoeff x lam) =
      fun x : ℕ ↦ lam⁻¹ * (x : ℝ) - Real.exp lam := by
    ext x; rw [bellScoreCoeff_def, div_eq_mul_inv, mul_comm]
  rw [hcongr, variance_sub_const (by fun_prop), variance_const_mul, variance_natCast_bellMeasure,
    hcoe, bellFisherCoeff_def]
  have hne : lam ≠ 0 := hlam.ne'
  field_simp

/-- Conditional Fisher information matrix `(bellFisherCoeff lam) • (gradLam ⊗ gradLam)` associated
with intensity `lam` and intensity gradient `gradLam : Fin d → ℝ`. -/
def bellFisherMatrix {d : ℕ} (lam : ℝ) (gradLam : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  bellFisherCoeff lam • Matrix.vecMulVec gradLam gradLam

/-- Defining equation for `bellFisherMatrix`. -/
theorem bellFisherMatrix_def {d : ℕ} (lam : ℝ) (gradLam : Fin d → ℝ) :
    bellFisherMatrix lam gradLam = bellFisherCoeff lam • Matrix.vecMulVec gradLam gradLam := by
  rfl

@[simp, grind =]
theorem bellFisherMatrix_apply {d : ℕ} (lam : ℝ) (gradLam : Fin d → ℝ) (i j : Fin d) :
    bellFisherMatrix lam gradLam i j = bellFisherCoeff lam * (gradLam i * gradLam j) := by
  simp [bellFisherMatrix_def, Matrix.vecMulVec_apply]

/-- For `0 < lam`, the conditional Bell Fisher information matrix `bellFisherMatrix lam gradLam` is
positive semidefinite. -/
theorem posSemidef_bellFisherMatrix {d : ℕ} {lam : ℝ} (hlam : 0 < lam) (gradLam : Fin d → ℝ) :
    (bellFisherMatrix lam gradLam).PosSemidef := by
  rw [bellFisherMatrix_def]
  have hvv : (Matrix.vecMulVec gradLam gradLam).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star gradLam
  exact hvv.smul (bellFisherCoeff_pos hlam).le

/-- Entrywise conditional Fisher identity for `bellHessianMatrixTerm`: when `lam` is `C²` at `θ`
with `0 < lam θ`, the expectation of `-bellHessianMatrixTerm x lam θ i j` under
`bellMeasure (lam θ).toNNReal` equals the `(i, j)` entry of `bellFisherMatrix (lam θ) (∇lam(θ))`. -/
theorem integral_neg_bellHessianMatrixTerm_bellMeasure {d : ℕ} {lam : (Fin d → ℝ) → ℝ}
    {θ : Fin d → ℝ} (hlam : ContDiffAt ℝ 2 lam θ) (hpos : 0 < lam θ) (i j : Fin d) :
    ∫ x : ℕ, (-bellHessianMatrixTerm x lam θ i j) ∂bellMeasure (lam θ).toNNReal =
      bellFisherMatrix (lam θ) (fun k ↦ fderiv ℝ lam θ (Pi.single k 1)) i j := by
  have hentry : (fun x : ℕ ↦ -bellHessianMatrixTerm x lam θ i j) =
      fun x : ℕ ↦ (-bellHessianCoeff x (lam θ)) *
          (fderiv ℝ lam θ (Pi.single i 1) * fderiv ℝ lam θ (Pi.single j 1)) -
        bellScoreCoeff x (lam θ) *
          fderiv ℝ (fderiv ℝ lam) θ (Pi.single i 1) (Pi.single j 1) := by
    ext x
    rw [bellHessianMatrixTerm_eq x hlam hpos]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.of_apply,
      smul_eq_mul]
    ring
  rw [hentry, integral_sub
      ((integrable_neg_bellHessianCoeff_bellMeasure _ _).mul_const _)
      ((integrable_bellScoreCoeff_bellMeasure _ _).mul_const _),
    integral_mul_const, integral_mul_const, integral_neg_bellHessianCoeff_bellMeasure hpos,
    integral_bellScoreCoeff_bellMeasure hpos, zero_mul, sub_zero, bellFisherMatrix_apply]

/-! ### 4. Global log-likelihood maximum and Kullback–Leibler divergence optimality -/

private lemma bellLogLikDivergenceAux_nonneg {u₀ u : ℝ} (hu₀ : 0 < u₀) (hu : 0 < u) :
    0 ≤ u₀ * Real.exp u₀ * (Real.log u₀ - Real.log u) + (Real.exp u - Real.exp u₀) := by
  have hr_pos : 0 < u / u₀ := div_pos hu hu₀
  have hlog : Real.log (u / u₀) + 1 ≤ u / u₀ := by
    simpa only [Real.exp_log hr_pos] using Real.add_one_le_exp (Real.log (u / u₀))
  have hlog_diff : (u₀ - u) / u₀ ≤ Real.log u₀ - Real.log u := by
    rw [Real.log_div hu.ne' hu₀.ne'] at hlog
    have h1 : 1 - u / u₀ = (u₀ - u) / u₀ := by field_simp [hu₀.ne']
    linarith
  have hpart1 : (u₀ - u) * Real.exp u₀ ≤ u₀ * Real.exp u₀ * (Real.log u₀ - Real.log u) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_diff (mul_pos hu₀ (Real.exp_pos u₀)).le
    have hcancel : u₀ * Real.exp u₀ * ((u₀ - u) / u₀) = (u₀ - u) * Real.exp u₀ := by
      field_simp [hu₀.ne']
    linarith
  have hpart2 : (u - u₀) * Real.exp u₀ ≤ Real.exp u - Real.exp u₀ := by
    have hexp := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (u - u₀)) (Real.exp_pos u₀).le
    have hadd : Real.exp (u - u₀) * Real.exp u₀ = Real.exp u := by
      rw [← Real.exp_add, sub_add_cancel]
    linarith
  linarith

private lemma bellLogLikDivergenceAux_pos_of_ne {u₀ u : ℝ} (hu₀ : 0 < u₀) (hu : 0 < u)
    (hne : u ≠ u₀) :
    0 < u₀ * Real.exp u₀ * (Real.log u₀ - Real.log u) + (Real.exp u - Real.exp u₀) := by
  have hr_pos : 0 < u / u₀ := div_pos hu hu₀
  have hlog : Real.log (u / u₀) + 1 ≤ u / u₀ := by
    simpa only [Real.exp_log hr_pos] using Real.add_one_le_exp (Real.log (u / u₀))
  have hlog_diff : (u₀ - u) / u₀ ≤ Real.log u₀ - Real.log u := by
    rw [Real.log_div hu.ne' hu₀.ne'] at hlog
    have h1 : 1 - u / u₀ = (u₀ - u) / u₀ := by field_simp [hu₀.ne']
    linarith
  have hpart1 : (u₀ - u) * Real.exp u₀ ≤ u₀ * Real.exp u₀ * (Real.log u₀ - Real.log u) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_diff (mul_pos hu₀ (Real.exp_pos u₀)).le
    have hcancel : u₀ * Real.exp u₀ * ((u₀ - u) / u₀) = (u₀ - u) * Real.exp u₀ := by
      field_simp [hu₀.ne']
    linarith
  have hpart2 : (u - u₀) * Real.exp u₀ < Real.exp u - Real.exp u₀ := by
    have hexp := mul_lt_mul_of_pos_right (Real.add_one_lt_exp (sub_ne_zero.mpr hne))
      (Real.exp_pos u₀)
    have hadd : Real.exp (u - u₀) * Real.exp u₀ = Real.exp u := by
      rw [← Real.exp_add, sub_add_cancel]
    linarith
  linarith

/-- Global maximization of `bellLogLikTerm x` on `(0, ∞)`: if `0 < lamStar`, `0 < lam`, and
`lamStar * exp lamStar = x`, then `bellLogLikTerm x lam ≤ bellLogLikTerm x lamStar`. -/
theorem bellLogLikTerm_le_of_mul_exp_eq {x : ℕ} {lamStar lam : ℝ}
    (hStar : 0 < lamStar) (hlam : 0 < lam) (heq : lamStar * Real.exp lamStar = (x : ℝ)) :
    bellLogLikTerm x lam ≤ bellLogLikTerm x lamStar := by
  have hnn := bellLogLikDivergenceAux_nonneg hStar hlam
  rw [heq] at hnn
  rw [bellLogLikTerm_def, bellLogLikTerm_def]
  linarith

/-- Kullback–Leibler divergence `E_{X ~ Bell(lam₀)}[log P_{lam₀}(X) - log P_{lam}(X)]` between the
true Bell distribution `bellMeasure lam₀.toNNReal` and a candidate Bell distribution at intensity
`lam`. -/
def bellKLDivergence (lam₀ lam : ℝ) : ℝ :=
  ∫ x : ℕ, (bellLogLikTerm x lam₀ - bellLogLikTerm x lam) ∂bellMeasure lam₀.toNNReal

/-- Defining equation for `bellKLDivergence`. -/
theorem bellKLDivergence_def (lam₀ lam : ℝ) :
    bellKLDivergence lam₀ lam =
      ∫ x : ℕ, (bellLogLikTerm x lam₀ - bellLogLikTerm x lam) ∂bellMeasure lam₀.toNNReal := by
  rfl

/-- Closed-form expression for `bellKLDivergence lam₀ lam` (`0 < lam₀`, `0 < lam`):
`lam₀ * exp lam₀ * (log lam₀ - log lam) + (exp lam - exp lam₀)`. -/
theorem bellKLDivergence_eq {lam₀ lam : ℝ} (hlam₀ : 0 < lam₀) (hlam : 0 < lam) :
    bellKLDivergence lam₀ lam =
      lam₀ * Real.exp lam₀ * (Real.log lam₀ - Real.log lam) + (Real.exp lam - Real.exp lam₀) := by
  have hcoe : ((lam₀.toNNReal : ℝ≥0) : ℝ) = lam₀ := Real.coe_toNNReal lam₀ hlam₀.le
  have hdiff : (fun x : ℕ ↦ bellLogLikTerm x lam₀ - bellLogLikTerm x lam) =
      fun x : ℕ ↦ (x : ℝ) * Real.log (lam₀ / lam) + (Real.exp lam - Real.exp lam₀) := by
    ext x
    rw [bellLogLikTerm_def, bellLogLikTerm_def, Real.log_div hlam₀.ne' hlam.ne']
    ring
  rw [bellKLDivergence_def, hdiff,
    integral_add ((integrable_natCast_bellMeasure lam₀.toNNReal).mul_const _)
      (integrable_const _),
    integral_mul_const, integral_natCast_bellMeasure, integral_const, hcoe,
    Real.log_div hlam₀.ne' hlam.ne']
  simp

/-- Gibbs' inequality for the Bell distribution family: for `0 < lam₀` and `0 < lam`,
`0 ≤ bellKLDivergence lam₀ lam`. -/
theorem bellKLDivergence_nonneg {lam₀ lam : ℝ} (hlam₀ : 0 < lam₀) (hlam : 0 < lam) :
    0 ≤ bellKLDivergence lam₀ lam := by
  rw [bellKLDivergence_eq hlam₀ hlam]
  exact bellLogLikDivergenceAux_nonneg hlam₀ hlam

/-- Strict Kullback–Leibler identifiability for the Bell family: for `0 < lam₀` and `0 < lam`,
`bellKLDivergence lam₀ lam = 0` if and only if `lam = lam₀`. -/
theorem bellKLDivergence_eq_zero_iff {lam₀ lam : ℝ} (hlam₀ : 0 < lam₀) (hlam : 0 < lam) :
    bellKLDivergence lam₀ lam = 0 ↔ lam = lam₀ := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; simp [bellKLDivergence_def]⟩
  by_contra hne
  have hpos := bellLogLikDivergenceAux_pos_of_ne hlam₀ hlam hne
  rw [← bellKLDivergence_eq hlam₀ hlam, h0] at hpos
  exact lt_irrefl 0 hpos

end Papers.arxiv_2311_11352
