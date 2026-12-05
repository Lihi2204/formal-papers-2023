module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aojun Li, Keying Ye, Min Wang, "Objective
   Bayesian analysis for the generalized exponential distribution", arXiv:2309.13432 (v1),
   https://arxiv.org/abs/2309.13432. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.LossFunctions
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Papers.arxiv_2309_13432.Basic
public import Papers.arxiv_2309_13432.LogRatioOfUniforms
public import Papers.arxiv_2309_13432.PosteriorPropriety
public import Papers.arxiv_2309_13432.PosteriorSampling

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Profile Log-Likelihood MLE, Estimator Metrics, and Lawless Ball-Bearings Witness

This module formalizes the mathematical components of Sections 4 and 5 of Aojun Li, Keying Ye, and
Min Wang, *Objective Bayesian analysis for the generalized exponential distribution*
(`arXiv:2309.13432v1`):

1. **Profile log-likelihood for MLE**: `geLogLik`, closed-form nuisance
   maximizer `profileAlphaHat` ($\hat{\alpha}(\lambda) = n / R(\lambda, \bm{X})$), profile
   log-likelihood `geProfileLogLik` via `ProbabilityTheory.profileLogLik`, global concavity/bound
   $\ell(\alpha, \lambda) \le \ell_p(\lambda)$ with uniqueness, and envelope theorem via
   `ProbabilityTheory.hasDerivAt_profileLogLik_scalar`.
2. **Finite-sample and measure-theoretic estimator metrics**:
   `scaledBias`, `scaledRMSE`, `scaledBiasOn`, `mseOn`, `scaledRMSEOn`, bias–variance
   decomposition with `ProbabilityTheory.variance`, and exact bridges to
   `Statistics.empiricalMSE` and `TauCeti.Probability.empiricalMeasureOfFintype`.
3. **Real-data Lawless (1982) ball-bearings witness and K-S statistic**:
   `ballBearingsData : Fin 23 → ℝ` (Table 1), verification of
   joint/marginal independence Jeffreys propriety, $r = 1$ log-RoU bounding rectangle finiteness
   ($1 \cdot (23 - 1) \ge 1$), Algorithm 1 joint recovery, and the Kolmogorov–Smirnov statistic
   `geKolmogorovSmirnovStat` via `ProbabilityTheory.kolmogorovSmirnovDist`,
   `ProbabilityTheory.empiricalCdfOfFintype`, and `cdf_geMeasure_eq`, plus the minimal $n = 2$
   witness `exampleSample`.

## Source correspondence

- `Version_1.tex` (`arXiv:2309.13432v1`, `\label{Section:04}`
  lines 243–257; `\label{sec:app}`,
  lines 288–335).

## Formalization Notes

- None.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_13432

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Section 1: Profile log-likelihood and closed-form $\hat{\alpha}(\lambda)$ -/

/-- Profile log-likelihood $\ell_p(\theta) = \ell(\theta, \hat{\psi}(\theta))$ obtained by plugging
a nuisance estimator $\hat{\psi}$ into a two-argument log-likelihood $\ell$. -/
def profileLogLik {Θ Ψ : Type*} (ℓ : Θ → Ψ → ℝ) (ψhat : Θ → Ψ) (θ : Θ) : ℝ :=
  ℓ θ (ψhat θ)

/-- Scalar nuisance score $\frac{\partial}{\partial \psi} \ell(\theta, \psi)$ for a real nuisance
parameter $\psi$. -/
def scalarNuisanceScore {Θ : Type*} (ℓ : Θ → ℝ → ℝ) (θ : Θ) (ψ : ℝ) : ℝ :=
  deriv (ℓ θ) ψ

private lemma scalarNuisanceScore_apply {Θ : Type*} (ℓ : Θ → ℝ → ℝ) (θ : Θ) (ψ : ℝ) :
    scalarNuisanceScore ℓ θ ψ = deriv (ℓ θ) ψ := rfl

/-- Profile score $\left.\frac{\partial}{\partial \theta'} \ell(\theta', \hat{\psi}(\theta))
\right|_{\theta' = \theta}$ evaluated at the profiled nuisance parameter $\hat{\psi}(\theta)$. -/
def profileScore (ℓ : ℝ → ℝ → ℝ) (ψhat : ℝ → ℝ) (θ : ℝ) : ℝ :=
  deriv (fun θ' : ℝ ↦ ℓ θ' (ψhat θ)) θ

private theorem hasDerivAt_profileLogLik_scalar {ℓ : ℝ → ℝ → ℝ} {ψhat : ℝ → ℝ} {θ : ℝ}
    (hℓ : DifferentiableAt ℝ (Function.uncurry ℓ) (θ, ψhat θ))
    (hψ : DifferentiableAt ℝ ψhat θ)
    (hstat : scalarNuisanceScore ℓ θ (ψhat θ) = 0) :
    HasDerivAt (profileLogLik ℓ ψhat) (profileScore ℓ ψhat θ) θ := by
  let f := fderiv ℝ (Function.uncurry ℓ) (θ, ψhat θ)
  have hf : HasFDerivAt (Function.uncurry ℓ) f (θ, ψhat θ) := hℓ.hasFDerivAt
  have hcomp : HasDerivAt (profileLogLik ℓ ψhat) (f (1, deriv ψhat θ)) θ := by
    change HasDerivAt (fun x ↦ ℓ x (ψhat x)) (f (1, deriv ψhat θ)) θ
    simpa [Function.comp_def] using
      hf.comp_hasDerivAt θ ((hasDerivAt_id' θ).prodMk hψ.hasDerivAt)
  have h1 : HasDerivAt (fun θ' : ℝ ↦ ℓ θ' (ψhat θ)) (f (1, 0)) θ := by
    simpa [Function.comp_def] using
      hf.comp_hasDerivAt θ ((hasDerivAt_id' θ).prodMk (hasDerivAt_const θ (ψhat θ)))
  have h2 : HasDerivAt (ℓ θ) (f (0, 1)) (ψhat θ) := by
    simpa [Function.comp_def] using
      hf.comp_hasDerivAt (ψhat θ)
        ((hasDerivAt_const (ψhat θ) θ).prodMk (hasDerivAt_id' (ψhat θ)))
  have hf1 : f (1, 0) = profileScore ℓ ψhat θ := h1.deriv.symm
  have hf2 : f (0, 1) = 0 := h2.deriv.symm.trans hstat
  have hvec : ((1 : ℝ), deriv ψhat θ) = ((1 : ℝ), (0 : ℝ)) + deriv ψhat θ • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  refine hcomp.congr_deriv ?_
  rw [hvec, map_add, map_smul, hf1, hf2, smul_zero, add_zero]

/-- Sample log-likelihood $\ell(\alpha, \lambda \mid \bm{X}) = \sum_{i=1}^n \ln f(x_i; \alpha,
\lambda)$ for the generalized exponential distribution. -/
def geLogLik {n : ℕ} (x : Fin n → ℝ) (α lam : ℝ) : ℝ :=
  ∑ i : Fin n, log (gePDFReal α lam (x i))

/-- Definitional unfolding of `geLogLik`. -/
theorem geLogLik_def {n : ℕ} (x : Fin n → ℝ) (α lam : ℝ) :
    geLogLik x α lam = ∑ i : Fin n, log (gePDFReal α lam (x i)) := (rfl)

/-- Closed-form profile nuisance estimator $\hat{\alpha}(\lambda) = n / R(\lambda, \bm{X}) =
-n / \sum_{i=1}^n \ln(1 - e^{-\lambda x_i})$. -/
def profileAlphaHat {n : ℕ} (x : Fin n → ℝ) (lam : ℝ) : ℝ :=
  (n : ℝ) / posteriorAlphaRate x lam

/-- Definitional unfolding of `profileAlphaHat`. -/
theorem profileAlphaHat_def {n : ℕ} (x : Fin n → ℝ) (lam : ℝ) :
    profileAlphaHat x lam = (n : ℝ) / posteriorAlphaRate x lam := (rfl)

/-- Profile log-likelihood $\ell_p(\lambda) = \ell(\hat{\alpha}(\lambda), \lambda \mid \bm{X})$
via `ProbabilityTheory.profileLogLik`. -/
def geProfileLogLik {n : ℕ} (x : Fin n → ℝ) : ℝ → ℝ :=
  profileLogLik (fun lam α ↦ geLogLik x α lam) (profileAlphaHat x)

/-- Definitional unfolding of `geProfileLogLik`. -/
theorem geProfileLogLik_def {n : ℕ} (x : Fin n → ℝ) :
    geProfileLogLik x =
      profileLogLik (fun lam α ↦ geLogLik x α lam) (profileAlphaHat x) := (rfl)

/-- Pointwise evaluation of `geProfileLogLik`. -/
@[simp, grind =]
theorem geProfileLogLik_apply {n : ℕ} (x : Fin n → ℝ) (lam : ℝ) :
    geProfileLogLik x lam = geLogLik x (profileAlphaHat x lam) lam := (rfl)

/-- Strict positivity of `profileAlphaHat x lam` on the intended domain ($n \ge 1$, $x_i > 0$,
$\lambda > 0$). -/
theorem profileAlphaHat_pos {n : ℕ} [NeZero n] {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    {lam : ℝ} (hlam : 0 < lam) :
    0 < profileAlphaHat x lam := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  exact div_pos hn (posteriorAlphaRate_pos hx hlam)

/-- Expanded formula for `geLogLik x α lam` when $x_i > 0$, $\alpha > 0$, and $\lambda > 0$:
$$\ell(\alpha, \lambda \mid \bm{X}) = n \ln \alpha + n \ln \lambda - (\alpha - 1) R(\lambda,
\bm{X}) - \lambda \sum_{i=1}^n x_i.$$ -/
theorem geLogLik_eq {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) :
    geLogLik x α lam =
      (n : ℝ) * log α + (n : ℝ) * log lam - (α - 1) * posteriorAlphaRate x lam -
        lam * ∑ i, x i := by
  rw [geLogLik_def]
  have h_term : ∀ i : Fin n, log (gePDFReal α lam (x i)) =
      (log α + log lam) + (α - 1) * log (1 - exp (-lam * x i)) - lam * x i := by
    intro i
    have h1 : 0 < 1 - exp (-lam * x i) := one_sub_exp_neg_mul_pos hlam (hx i)
    have h_rpow : 0 < (1 - exp (-lam * x i)) ^ (α - 1) := rpow_pos_of_pos h1 _
    rw [gePDFReal_of_pos (hx i), log_mul (by positivity) (exp_pos _).ne',
      log_mul (by positivity) h_rpow.ne', log_mul hα.ne' hlam.ne', log_rpow h1,
      log_exp]
    ring
  simp_rw [h_term, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, posteriorAlphaRate_def]
  ring

/-- Exponentiating `geLogLik x α lam` recovers the sample likelihood `geLikelihood x α lam`. -/
theorem exp_geLogLik_eq_geLikelihood {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) :
    exp (geLogLik x α lam) = geLikelihood x α lam := by
  rw [geLogLik_def, exp_sum, geLikelihood_def]
  exact Finset.prod_congr rfl fun i _ ↦ exp_log (gePDFReal_pos hα hlam (hx i))

/-- Exact $\alpha$-derivative of `geLogLik`:
$\frac{\partial}{\partial \alpha} \ell(\alpha, \lambda \mid \bm{X}) = \frac{n}{\alpha} -
R(\lambda, \bm{X})$. -/
theorem hasDerivAt_geLogLik_alpha {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    HasDerivAt (fun α' : ℝ ↦ geLogLik x α' lam) ((n : ℝ) / α - posteriorAlphaRate x lam) α := by
  have h_raw : HasDerivAt (fun α' : ℝ ↦
      (n : ℝ) * log α' + (n : ℝ) * log lam - (α' - 1) * posteriorAlphaRate x lam -
        lam * ∑ i, x i) ((n : ℝ) / α - posteriorAlphaRate x lam) α := by
    have h1 := ((hasDerivAt_log hα.ne').const_mul (n : ℝ)).add_const ((n : ℝ) * log lam)
    have h2 := ((hasDerivAt_id α).sub_const (1 : ℝ)).mul_const (posteriorAlphaRate x lam)
    exact ((h1.sub h2).sub_const (lam * ∑ i, x i)).congr_deriv (by rw [div_eq_mul_inv]; ring)
  refine h_raw.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hα] with α' hα'
  exact geLogLik_eq hx hα' hlam

/-- Stationarity of the nuisance score along $\alpha = \hat{\alpha}(\lambda)$:
`scalarNuisanceScore (fun lam α ↦ geLogLik x α lam) lam (profileAlphaHat x lam) = 0`. -/
theorem scalarNuisanceScore_geLogLik_profileAlphaHat {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {lam : ℝ} (hlam : 0 < lam) :
    scalarNuisanceScore (fun lam' α' ↦ geLogLik x α' lam') lam (profileAlphaHat x lam) = 0 := by
  rw [scalarNuisanceScore_apply,
    (hasDerivAt_geLogLik_alpha hx (profileAlphaHat_pos hx hlam) hlam).deriv,
    profileAlphaHat_def]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hrate : posteriorAlphaRate x lam ≠ 0 := (posteriorAlphaRate_pos hx hlam).ne'
  field_simp [hn_ne, hrate]
  ring

/-- Closed-form profile log-likelihood $\ell_p(\lambda)$ of Gupta and Kundu (2002):
$$\ell_p(\lambda) = n \ln \frac{n}{R(\lambda, \bm{X})} + n \ln \lambda + R(\lambda, \bm{X}) - n -
\lambda \sum_{i=1}^n x_i.$$ -/
theorem geProfileLogLik_eq {n : ℕ} [NeZero n] {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    {lam : ℝ} (hlam : 0 < lam) :
    geProfileLogLik x lam =
      (n : ℝ) * log ((n : ℝ) / posteriorAlphaRate x lam) + (n : ℝ) * log lam +
        posteriorAlphaRate x lam - (n : ℝ) - lam * ∑ i, x i := by
  rw [geProfileLogLik_apply, geLogLik_eq hx (profileAlphaHat_pos hx hlam) hlam,
    profileAlphaHat_def]
  have hrate : posteriorAlphaRate x lam ≠ 0 := (posteriorAlphaRate_pos hx hlam).ne'
  have h_prod : ((n : ℝ) / posteriorAlphaRate x lam - 1) * posteriorAlphaRate x lam =
      (n : ℝ) - posteriorAlphaRate x lam := by
    field_simp [hrate]
  rw [h_prod]; ring

/-- Global concavity optimality: for any fixed $\lambda > 0$ and all $\alpha > 0$,
$\ell(\alpha, \lambda \mid \bm{X}) \le \ell_p(\lambda)$. -/
theorem geLogLik_le_geProfileLogLik {n : ℕ} [NeZero n] {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    geLogLik x α lam ≤ geProfileLogLik x lam := by
  let α₀ := profileAlphaHat x lam
  have hα₀ : 0 < α₀ := profileAlphaHat_pos hx hlam
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hrate_eq : posteriorAlphaRate x lam = (n : ℝ) / α₀ := by
    dsimp [α₀]; rw [profileAlphaHat_def, div_div_cancel₀ hn.ne']
  have h_diff : geProfileLogLik x lam - geLogLik x α lam =
      (n : ℝ) * (α / α₀ - 1 - log (α / α₀)) := by
    rw [geProfileLogLik_apply, geLogLik_eq hx hα₀ hlam, geLogLik_eq hx hα hlam,
      log_div hα.ne' hα₀.ne', hrate_eq]
    field_simp [hα₀.ne']
    ring
  have h_log := log_le_sub_one_of_pos (div_pos hα hα₀)
  have h_nonneg : 0 ≤ (n : ℝ) * (α / α₀ - 1 - log (α / α₀)) :=
    mul_nonneg hn.le (by linarith)
  linarith

/-- Strict uniqueness of the profile maximizer $\hat{\alpha}(\lambda)$: equality
$\ell(\alpha, \lambda \mid \bm{X}) = \ell_p(\lambda)$ holds if and only if
$\alpha = \hat{\alpha}(\lambda)$. -/
theorem geLogLik_eq_geProfileLogLik_iff {n : ℕ} [NeZero n] {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    geLogLik x α lam = geProfileLogLik x lam ↔ α = profileAlphaHat x lam := by
  constructor
  · intro heq
    let α₀ := profileAlphaHat x lam
    have hα₀ : 0 < α₀ := profileAlphaHat_pos hx hlam
    have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have hrate_eq : posteriorAlphaRate x lam = (n : ℝ) / α₀ := by
      dsimp [α₀]; rw [profileAlphaHat_def, div_div_cancel₀ hn.ne']
    have h_diff : geProfileLogLik x lam - geLogLik x α lam =
        (n : ℝ) * (α / α₀ - 1 - log (α / α₀)) := by
      rw [geProfileLogLik_apply, geLogLik_eq hx hα₀ hlam, geLogLik_eq hx hα hlam,
        log_div hα.ne' hα₀.ne', hrate_eq]
      field_simp [hα₀.ne']
      ring
    have h_zero : α / α₀ - 1 - log (α / α₀) = 0 := by
      have h1 : (n : ℝ) * (α / α₀ - 1 - log (α / α₀)) = 0 := by linarith
      exact (mul_eq_zero.mp h1).resolve_left hn.ne'
    have h_ratio_one : α / α₀ = 1 := by
      by_contra hne
      have hlt := log_lt_sub_one_of_pos (div_pos hα hα₀) hne
      linarith
    exact (div_eq_one_iff_eq hα₀.ne').mp h_ratio_one
  · rintro rfl
    rfl

private theorem differentiableAt_geLogLik_uncurry {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) :
    DifferentiableAt ℝ (Function.uncurry fun lam' α' ↦ geLogLik x α' lam') (lam, α) := by
  let g : ℝ × ℝ → ℝ := fun p ↦
    (n : ℝ) * log p.2 + (n : ℝ) * log p.1 - (p.2 - 1) * (-∑ i, log (1 - exp (-p.1 * x i))) -
      p.1 * ∑ i, x i
  have h_open : IsOpen (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_Ioi.prod isOpen_Ioi
  have h_mem : (lam, α) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := ⟨hlam, hα⟩
  have h_eq : ∀ᶠ p in 𝓝 (lam, α), Function.uncurry (fun lam' α' ↦ geLogLik x α' lam') p = g p := by
    filter_upwards [h_open.mem_nhds h_mem] with p hp
    dsimp [g, Function.uncurry]
    rw [geLogLik_eq hx hp.2 hp.1, posteriorAlphaRate_def]
  have hg : DifferentiableAt ℝ g (lam, α) := by
    have h_p1 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ log p.1) (lam, α) :=
      differentiableAt_fst.log hlam.ne'
    have h_p2 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ log p.2) (lam, α) :=
      differentiableAt_snd.log hα.ne'
    have h_term : ∀ i : Fin n,
        DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ log (1 - exp (-p.1 * x i))) (lam, α) := by
      intro i
      refine DifferentiableAt.log ?_ (one_sub_exp_neg_mul_pos hlam (hx i)).ne'
      exact ((differentiableAt_fst.neg.mul_const (x i)).exp).const_sub 1
    have h_sum : DifferentiableAt ℝ
        (fun p : ℝ × ℝ ↦ -∑ i : Fin n, log (1 - exp (-p.1 * x i))) (lam, α) := by
      have h_fn : (fun p : ℝ × ℝ ↦ ∑ i : Fin n, log (1 - exp (-p.1 * x i))) =
          ∑ i : Fin n, fun p : ℝ × ℝ ↦ log (1 - exp (-p.1 * x i)) := by
        ext p; simp
      exact (DifferentiableAt.fun_sum fun i _ ↦ h_term i).neg
    exact (((h_p2.const_mul _).add (h_p1.const_mul _)).sub
      ((differentiableAt_snd.sub_const 1).mul h_sum)).sub (differentiableAt_fst.mul_const _)
  exact hg.congr_of_eventuallyEq h_eq

private theorem differentiableAt_profileAlphaHat {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {lam : ℝ} (hlam : 0 < lam) :
    DifferentiableAt ℝ (profileAlphaHat x) lam := by
  have h_term : ∀ i : Fin n, DifferentiableAt ℝ (fun lam' : ℝ ↦ log (1 - exp (-lam' * x i))) lam :=
    fun i ↦ ((differentiableAt_id.neg.mul_const (x i)).exp.const_sub 1).log
      (one_sub_exp_neg_mul_pos hlam (hx i)).ne'
  have h_rate : DifferentiableAt ℝ (posteriorAlphaRate x) lam := by
    rw [show posteriorAlphaRate x = fun lam' : ℝ ↦ -∑ i, log (1 - exp (-lam' * x i)) from
      funext (posteriorAlphaRate_def x)]
    exact (DifferentiableAt.fun_sum fun i _ ↦ h_term i).neg
  exact differentiableAt_const _ |>.div h_rate (posteriorAlphaRate_pos hx hlam).ne'

/-- Envelope theorem derivative of the GE profile log-likelihood via
`ProbabilityTheory.hasDerivAt_profileLogLik_scalar`. -/
theorem hasDerivAt_geProfileLogLik {n : ℕ} [NeZero n] {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (geProfileLogLik x)
      (profileScore (fun lam' α' ↦ geLogLik x α' lam') (profileAlphaHat x) lam) lam :=
  hasDerivAt_profileLogLik_scalar
    (differentiableAt_geLogLik_uncurry hx hlam (profileAlphaHat_pos hx hlam))
    (differentiableAt_profileAlphaHat hx hlam)
    (scalarNuisanceScore_geLogLik_profileAlphaHat hx hlam)

/-! ### Section 2: Finite-sample and measure-theoretic SBias, MSE, and SRMSE -/

/-- Scaled bias $\mathrm{SBias} = \frac{\bar{\hat{\theta}} - \theta}{\theta}$ of $N$ Monte Carlo
replications `est : Fin N → ℝ` targeting `θ : ℝ`. -/
def scaledBias {N : ℕ} (est : Fin N → ℝ) (θ : ℝ) : ℝ :=
  ((∑ j : Fin N, est j) / (N : ℝ) - θ) / θ

/-- Definitional unfolding of `scaledBias`. -/
theorem scaledBias_def {N : ℕ} (est : Fin N → ℝ) (θ : ℝ) :
    scaledBias est θ = ((∑ j : Fin N, est j) / (N : ℝ) - θ) / θ := (rfl)

/-- Scaled root mean squared error
$\mathrm{SRMSE} = \frac{1}{\theta} \sqrt{\frac{1}{N} \sum_{j=1}^N (\hat{\theta}^{(j)} -
\theta)^2}$ of $N$ Monte Carlo replications `est : Fin N → ℝ` targeting `θ : ℝ`. -/
def scaledRMSE {N : ℕ} (est : Fin N → ℝ) (θ : ℝ) : ℝ :=
  √((∑ j : Fin N, (est j - θ) ^ 2) / (N : ℝ)) / θ

/-- Definitional unfolding of `scaledRMSE`. -/
theorem scaledRMSE_def {N : ℕ} (est : Fin N → ℝ) (θ : ℝ) :
    scaledRMSE est θ = √((∑ j : Fin N, (est j - θ) ^ 2) / (N : ℝ)) / θ := (rfl)

/-- Bridge to `Statistics.empiricalMSE`:
`scaledRMSE est θ = √(Statistics.empiricalMSE est θ) / θ`. -/
theorem scaledRMSE_eq_sqrt_empiricalMSE_div {N : ℕ} (est : Fin N → ℝ) (θ : ℝ) :
    scaledRMSE est θ = √(Statistics.empiricalMSE est θ) / θ := by
  rw [scaledRMSE_def, Statistics.empiricalMSE_def]

/-- Characterization of unbiased finite-sample replications ($\theta \ne 0$). -/
theorem scaledBias_eq_zero_iff {N : ℕ} (est : Fin N → ℝ) {θ : ℝ} (hθ : θ ≠ 0) :
    scaledBias est θ = 0 ↔ (∑ j : Fin N, est j) / (N : ℝ) = θ := by
  rw [scaledBias_def, div_eq_zero_iff, or_iff_left hθ, sub_eq_zero]

/-- Nonnegativity of `scaledRMSE` for positive parameter `θ > 0`. -/
theorem scaledRMSE_nonneg {N : ℕ} (est : Fin N → ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    0 ≤ scaledRMSE est θ :=
  div_nonneg (sqrt_nonneg _) hθ

/-- Exact finite-sample bias–variance identity:
$$\mathrm{SRMSE}^2 = \mathrm{SBias}^2 + \frac{1}{N\theta^2}\sum_{j=1}^N (\hat{\theta}^{(j)} -
\bar{\hat{\theta}})^2.$$ -/
theorem scaledRMSE_sq_eq_scaledBias_sq_add {N : ℕ} [NeZero N] (est : Fin N → ℝ) {θ : ℝ}
    (hθ : θ ≠ 0) :
    let estBar := (∑ j : Fin N, est j) / (N : ℝ)
    scaledRMSE est θ ^ 2 =
      scaledBias est θ ^ 2 + (∑ j : Fin N, (est j - estBar) ^ 2) / ((N : ℝ) * θ ^ 2) := by
  intro estBar
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h_sum_zero : ∑ j : Fin N, (est j - estBar) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    dsimp [estBar]
    field_simp [hN]
    ring
  have h_expand : ∑ j : Fin N, (est j - θ) ^ 2 =
      ∑ j : Fin N, (est j - estBar) ^ 2 + (N : ℝ) * (estBar - θ) ^ 2 := by
    have h_term : ∀ j : Fin N, (est j - θ) ^ 2 =
        (est j - estBar) ^ 2 + 2 * (estBar - θ) * (est j - estBar) + (estBar - θ) ^ 2 :=
      fun j ↦ by ring
    simp_rw [h_term, Finset.sum_add_distrib, ← Finset.mul_sum, h_sum_zero, mul_zero, add_zero,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have h_bias_sq :
      ((∑ j : Fin N, est j) / (N : ℝ) - θ) ^ 2 / θ ^ 2 = (estBar - θ) ^ 2 / θ ^ 2 := rfl
  rw [scaledRMSE_def, scaledBias_def, div_pow, div_pow,
    sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg N)),
    h_expand, h_bias_sq]
  field_simp [hN, hθ]
  ring

/-- Measure-theoretic scaled bias $\frac{\mathbb{E}_\mu[\hat{\theta}] - \theta}{\theta}$ for a
real estimator `est : Ω → ℝ` under a probability measure `μ`. -/
def scaledBiasOn {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (est : Ω → ℝ) (θ : ℝ) : ℝ :=
  ((∫ ω, est ω ∂μ) - θ) / θ

/-- Definitional unfolding of `scaledBiasOn`. -/
theorem scaledBiasOn_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (est : Ω → ℝ) (θ : ℝ) :
    scaledBiasOn μ est θ = ((∫ ω, est ω ∂μ) - θ) / θ := (rfl)

/-- Measure-theoretic mean squared error $\mathbb{E}_\mu[(\hat{\theta} - \theta)^2]$. -/
def mseOn {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (est : Ω → ℝ) (θ : ℝ) : ℝ :=
  ∫ ω, (est ω - θ) ^ 2 ∂μ

/-- Definitional unfolding of `mseOn`. -/
theorem mseOn_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (est : Ω → ℝ) (θ : ℝ) :
    mseOn μ est θ = ∫ ω, (est ω - θ) ^ 2 ∂μ := (rfl)

/-- Measure-theoretic scaled root mean squared error
$\mathrm{SRMSE}_\mu(\hat{\theta}) = \sqrt{\mathrm{MSE}_\mu(\hat{\theta})} / \theta$. -/
def scaledRMSEOn {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (est : Ω → ℝ) (θ : ℝ) : ℝ :=
  √(mseOn μ est θ) / θ

/-- Definitional unfolding of `scaledRMSEOn`. -/
theorem scaledRMSEOn_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (est : Ω → ℝ) (θ : ℝ) :
    scaledRMSEOn μ est θ = √(mseOn μ est θ) / θ := (rfl)

/-- Measure-theoretic bias–variance decomposition for any $L^2(\mu)$ estimator under a probability
measure `μ`: $\mathrm{MSE}_\mu(\hat{\theta}) = (\mathbb{E}_\mu[\hat{\theta}] - \theta)^2 +
\mathrm{Var}_\mu(\hat{\theta})$. -/
theorem mseOn_eq_bias_sq_add_variance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {est : Ω → ℝ} (h_lp : MemLp est 2 μ) (θ : ℝ) :
    mseOn μ est θ = ((∫ ω, est ω ∂μ) - θ) ^ 2 + Var[est; μ] := by
  let m : ℝ := ∫ ω, est ω ∂μ
  have h_int : Integrable est μ := h_lp.integrable one_le_two
  have h_lp_m : MemLp (fun ω ↦ est ω - m) 2 μ := h_lp.sub (memLp_const m)
  have h_sq_m : Integrable (fun ω ↦ (est ω - m) ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using h_lp_m.integrable_sq
  have h_lin : Integrable (fun ω ↦ 2 * (m - θ) * (est ω - m)) μ :=
    (h_int.sub (integrable_const m)).const_mul (2 * (m - θ))
  have h_sum_int : Integrable (fun ω ↦ (est ω - m) ^ 2 + 2 * (m - θ) * (est ω - m)) μ :=
    h_sq_m.add h_lin
  have h_expand : (fun ω ↦ (est ω - θ) ^ 2) =
      fun ω ↦ (est ω - m) ^ 2 + 2 * (m - θ) * (est ω - m) + (m - θ) ^ 2 := by
    ext ω; ring
  have h_zero : ∫ ω, (est ω - m) ∂μ = 0 := by
    rw [integral_sub h_int (integrable_const m), integral_const, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_smul, sub_self]
  rw [mseOn_def, h_expand, integral_add h_sum_int (integrable_const _),
    integral_add h_sq_m h_lin, integral_const_mul, h_zero, mul_zero, add_zero,
    integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
    ← variance_eq_integral h_lp.aemeasurable, add_comm]

/-- Measure-theoretic scaled bias–variance identity via `ProbabilityTheory.variance`:
$\mathrm{SRMSE}_\mu(\hat{\theta})^2 = \mathrm{SBias}_\mu(\hat{\theta})^2 +
\mathrm{Var}_\mu(\hat{\theta}) / \theta^2$. -/
theorem scaledRMSEOn_sq_eq_scaledBiasOn_sq_add {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {est : Ω → ℝ} (h_lp : MemLp est 2 μ) {θ : ℝ} (hθ : θ ≠ 0) :
    scaledRMSEOn μ est θ ^ 2 = scaledBiasOn μ est θ ^ 2 + Var[est; μ] / θ ^ 2 := by
  have h_mse_nn : 0 ≤ mseOn μ est θ := integral_nonneg fun _ ↦ sq_nonneg _
  rw [scaledRMSEOn_def, scaledBiasOn_def, div_pow, sq_sqrt h_mse_nn,
    mseOn_eq_bias_sq_add_variance μ h_lp θ, div_pow]
  field_simp [hθ]

/-- Unconditional domination $| \mathrm{SBias}_\mu | \le \mathrm{SRMSE}_\mu$ for $\theta > 0$
and $L^2(\mu)$ estimators. -/
theorem abs_scaledBiasOn_le_scaledRMSEOn {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {est : Ω → ℝ} (h_lp : MemLp est 2 μ) {θ : ℝ} (hθ : 0 < θ) :
    |scaledBiasOn μ est θ| ≤ scaledRMSEOn μ est θ := by
  have h_sq : scaledBiasOn μ est θ ^ 2 ≤ scaledRMSEOn μ est θ ^ 2 := by
    rw [scaledRMSEOn_sq_eq_scaledBiasOn_sq_add μ h_lp hθ.ne']
    exact le_add_of_nonneg_right (div_nonneg (variance_nonneg est μ) (sq_nonneg θ))
  rw [← sq_abs] at h_sq
  exact le_of_pow_le_pow_left₀ two_ne_zero (div_nonneg (sqrt_nonneg _) hθ.le) h_sq

/-- Bridge identifying the empirical `Fin N` `scaledBias` with `scaledBiasOn` under
`TauCeti.Probability.empiricalMeasureOfFintype`. -/
theorem scaledBias_eq_scaledBiasOn_empiricalMeasure {N : ℕ} [NeZero N] (est : Fin N → ℝ)
    (θ : ℝ) :
    scaledBias est θ =
      scaledBiasOn (TauCeti.Probability.empiricalMeasureOfFintype est : Measure ℝ) id θ := by
  rw [scaledBias_def, scaledBiasOn_def,
    TauCeti.Probability.integral_empiricalMeasureOfFintype continuous_id.stronglyMeasurable,
    Fintype.card_fin, smul_eq_mul, inv_mul_eq_div]
  rfl

/-- Bridge identifying the empirical `Fin N` `scaledRMSE` with `scaledRMSEOn` under
`TauCeti.Probability.empiricalMeasureOfFintype`. -/
theorem scaledRMSE_eq_scaledRMSEOn_empiricalMeasure {N : ℕ} [NeZero N] (est : Fin N → ℝ)
    (θ : ℝ) :
    scaledRMSE est θ =
      scaledRMSEOn (TauCeti.Probability.empiricalMeasureOfFintype est : Measure ℝ) id θ := by
  have h_sm : StronglyMeasurable (fun ω : ℝ ↦ (id ω - θ) ^ 2) :=
    ((continuous_id.sub continuous_const).pow 2).stronglyMeasurable
  rw [scaledRMSE_def, scaledRMSEOn_def, mseOn_def,
    TauCeti.Probability.integral_empiricalMeasureOfFintype h_sm, Fintype.card_fin, smul_eq_mul,
    inv_mul_eq_div]
  rfl

/-- Exact bridge equating the finite-sample dispersion term to the variance of `id` under
`TauCeti.Probability.empiricalMeasureOfFintype`. -/
theorem scaledRMSE_sq_eq_scaledBias_sq_add_empiricalVariance {N : ℕ} [NeZero N] (est : Fin N → ℝ)
    {θ : ℝ} (hθ : θ ≠ 0) :
    scaledRMSE est θ ^ 2 =
      scaledBias est θ ^ 2 +
        Var[id; (TauCeti.Probability.empiricalMeasureOfFintype est : Measure ℝ)] / θ ^ 2 := by
  have h_lp : MemLp (id : ℝ → ℝ) 2
      (TauCeti.Probability.empiricalMeasureOfFintype est : Measure ℝ) := by
    refine MemLp.of_bound stronglyMeasurable_id.aestronglyMeasurable (∑ j : Fin N, |est j|) ?_
    rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, ae_finsetSum_measure_iff]
    intro i _
    have h_ms : MeasurableSet {ω : ℝ | ‖id ω‖ ≤ ∑ j : Fin N, |est j|} :=
      measurableSet_le continuous_id.norm.measurable measurable_const
    refine Measure.ae_smul_measure ((ae_dirac_iff h_ms).mpr ?_) _
    rw [id_eq, Real.norm_eq_abs]
    exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (est j)) (Finset.mem_univ i)
  rw [scaledRMSE_eq_scaledRMSEOn_empiricalMeasure, scaledBias_eq_scaledBiasOn_empiricalMeasure]
  exact scaledRMSEOn_sq_eq_scaledBiasOn_sq_add _ h_lp hθ

/-! ### Section 3: Section 5 Lawless (1982) ball-bearings witness and K-S statistic -/

/-- Minimal non-constant two-point sample witness $n = 2$, $x = (1, 2)$. -/
def exampleSample : Fin 2 → ℝ := ![(1 : ℝ), 2]

/-- The minimal witness `exampleSample` satisfies $x_i > 0$ and non-constancy. -/
theorem exampleSample_valid :
    (∀ i : Fin 2, 0 < exampleSample i) ∧ (∃ i j : Fin 2, exampleSample i ≠ exampleSample j) :=
  ⟨fun i ↦ by fin_cases i <;> norm_num [exampleSample], ⟨0, 1, by norm_num [exampleSample]⟩⟩

/-- Real-data sample from Lawless (1982), Section 5 Table 1:
million revolutions before failure for $n = 23$ deep groove ball bearings. -/
def ballBearingsData : Fin 23 → ℝ :=
  ![17.88, 28.92, 33.00, 41.52, 42.12, 45.60, 48.40, 51.84, 51.96, 54.12, 55.56, 67.80,
    68.64, 68.64, 68.88, 84.12, 93.12, 98.64, 105.12, 105.84, 127.92, 128.04, 173.40]

/-- All $23$ observations in `ballBearingsData` are strictly positive. -/
theorem ballBearingsData_pos : ∀ i : Fin 23, 0 < ballBearingsData i := by
  intro i
  fin_cases i <;> norm_num [ballBearingsData]

/-- `ballBearingsData` has non-constant observations ($x_0 \neq x_1$). -/
theorem ballBearingsData_not_all_eq :
    ∃ i j : Fin 23, ballBearingsData i ≠ ballBearingsData j :=
  ⟨0, 1, by norm_num [ballBearingsData]⟩

/-- Intended-domain non-vacuity and Algorithm 1 validity on the Section 5 Lawless (1982) Table 1
ball-bearings dataset under the independence Jeffreys prior ($a = 1, b = 1$) and $r = 1$:
posterior propriety, finite whole-line log-RoU bounding rectangle ($1 \cdot (23 - 1) \ge 1$), and
exact joint-posterior recovery. -/
theorem ballBearingsData_indepJeffreys_nonvacuous :
    IntegrableOn (marginalPosterior ballBearingsData 1 1) (Ioi 0) ∧
      IntegrableOn (fun p : ℝ × ℝ ↦ jointPosterior ballBearingsData 1 1 p.1 p.2)
        (Ioi 0 ×ˢ Ioi 0) ∧
      IsProbabilityMeasure (marginalPosteriorMeasure ballBearingsData 1 1) ∧
      IsProbabilityMeasure (jointPosteriorMeasure ballBearingsData 1 1) ∧
      IsProbabilityMeasure (logMarginalPosteriorMeasure ballBearingsData 1 1) ∧
      BddAbove (Set.range fun z : ℝ ↦
        (logMarginalPosterior ballBearingsData 1 1 z) ^ (1 / ((1 : ℝ) + 1))) ∧
      BddBelow (Set.range fun z : ℝ ↦
        z * (logMarginalPosterior ballBearingsData 1 1 z) ^ ((1 : ℝ) / (1 + 1))) ∧
      BddAbove (Set.range fun z : ℝ ↦
        z * (logMarginalPosterior ballBearingsData 1 1 z) ^ ((1 : ℝ) / (1 + 1))) ∧
      ((((rouUniformMeasureReal (logMarginalPosterior ballBearingsData 1 1) 1).map
            (fun p ↦ exp (rouRatio 1 p))) ⊗ₘ
          condPosteriorAlphaKernel ballBearingsData 1).map Prod.swap) =
        jointPosteriorMeasure ballBearingsData 1 1 := by
  have hx := ballBearingsData_pos
  have hne := ballBearingsData_not_all_eq
  have hn : (2 : ℕ) ≤ 23 := by omega
  have ha : (1 : ℝ) ≤ 1 := le_rfl
  have hna : (0 : ℝ) < (23 : ℕ) - 1 + 1 := by norm_num
  have h_cond_prop : ((1 : ℝ) < 1 ∧ (1 : ℝ) - 1 < (23 : ℕ)) ∨
      ((1 : ℝ) = 1 ∧ (1 : ℝ) < (23 : ℕ)) :=
    Or.inr ⟨rfl, by norm_num⟩
  have h_cond_rou : ((1 : ℝ) < 1 ∧ (0 : ℝ) < 1) ∨
      ((1 : ℝ) = 1 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 * ((23 : ℕ) - 1)) :=
    Or.inr ⟨rfl, zero_lt_one, by norm_num⟩
  have h_int := integrableOn_marginalPosterior_indepJeffreys hn hx hne
  refine ⟨h_int, integrableOn_jointPosterior_indepJeffreys hn hx hne,
    isProbabilityMeasure_marginalPosteriorMeasure hn hx hne ha h_cond_prop,
    isProbabilityMeasure_jointPosteriorMeasure hn hx hne ha h_cond_prop,
    isProbabilityMeasure_logMarginalPosteriorMeasure hn hx hne ha h_cond_prop,
    bddAbove_rouBoundAReal_logMarginalPosterior hn hx hne ha hna le_rfl (by norm_num),
    bddBelow_rouBoundBMinusReal_logMarginalPosterior hx hna h_cond_rou,
    bddAbove_rouBoundBPlusReal_logMarginalPosterior hn hx hne ha hna 1 zero_lt_one,
    algorithm1_log_rou_eq_jointPosteriorMeasure hx hna (by norm_num) h_int⟩

/-- Goodness-of-fit Kolmogorov–Smirnov statistic comparing the empirical distribution of sample
`x : Fin n → ℝ` against the fitted $\mathrm{GE}(\alpha, \lambda)$ distribution. -/
def geKolmogorovSmirnovStat {n : ℕ} [NeZero n] (x : Fin n → ℝ) (α lam : ℝ) : ℝ :=
  kolmogorovSmirnovDist
    (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) (geMeasure α lam)

/-- Definitional unfolding of `geKolmogorovSmirnovStat`. -/
theorem geKolmogorovSmirnovStat_def {n : ℕ} [NeZero n] (x : Fin n → ℝ) (α lam : ℝ) :
    geKolmogorovSmirnovStat x α lam =
      kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) (geMeasure α lam) := (rfl)

/-- Nonnegativity of `geKolmogorovSmirnovStat`. -/
theorem geKolmogorovSmirnovStat_nonneg {n : ℕ} [NeZero n] (x : Fin n → ℝ) (α lam : ℝ) :
    0 ≤ geKolmogorovSmirnovStat x α lam :=
  kolmogorovSmirnovDist_nonneg _ _

/-- Upper bound `geKolmogorovSmirnovStat x α lam ≤ 1`. -/
theorem geKolmogorovSmirnovStat_le_one {n : ℕ} [NeZero n] (x : Fin n → ℝ) (α lam : ℝ) :
    geKolmogorovSmirnovStat x α lam ≤ 1 :=
  kolmogorovSmirnovDist_le_one _ _

/-- Explicit supremum representation $\sup_{t \in \mathbb{R}} |\hat{F}_{\bm{X}}(t) - F(t; \alpha,
\lambda)|$ of `geKolmogorovSmirnovStat` for $\alpha > 0, \lambda > 0$. -/
theorem geKolmogorovSmirnovStat_eq_sSup {n : ℕ} [NeZero n] (x : Fin n → ℝ) {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) :
    geKolmogorovSmirnovStat x α lam =
      sSup (Set.range fun t : ℝ ↦ |empiricalCdfOfFintype x t - geCDF α lam t|) := by
  rw [geKolmogorovSmirnovStat_def, kolmogorovSmirnovDist_def]
  congr 1
  ext y
  simp [empiricalCdfOfFintype_def, cdf_geMeasure_eq hα hlam]

/-- Well-posedness and exact supremum identity for the Section 5 goodness-of-fit K-S statistic
evaluated on `ballBearingsData` (for any fitted parameters $\alpha > 0, \lambda > 0$, such as the
Table 2 estimates). -/
theorem ballBearings_ks_wellDefined {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    0 ≤ geKolmogorovSmirnovStat ballBearingsData α lam ∧
      geKolmogorovSmirnovStat ballBearingsData α lam ≤ 1 ∧
      geKolmogorovSmirnovStat ballBearingsData α lam =
        sSup (Set.range fun t : ℝ ↦
          |empiricalCdfOfFintype ballBearingsData t - geCDF α lam t|) :=
  ⟨geKolmogorovSmirnovStat_nonneg ballBearingsData α lam,
    geKolmogorovSmirnovStat_le_one ballBearingsData α lam,
    geKolmogorovSmirnovStat_eq_sSup ballBearingsData hα hlam⟩

end Papers.arxiv_2309_13432
