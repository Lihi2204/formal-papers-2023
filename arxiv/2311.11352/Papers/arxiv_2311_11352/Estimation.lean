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

public import PaperLib.Probability.Distributions.Bell.Properties
public import Papers.arxiv_2311_11352.Defs
public import Papers.arxiv_2311_11352.Likelihood

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Conditional Maximum Likelihood Estimation, Metrics, and Diagnostics for Bell-INGARCH

Formalizes the general `(p, q)` and `(1, 1)` linear and nonlinear BELL-INGARCH intensity
recursions, differentiability and interior conditional maximum likelihood (CML) optimality (with
an explicit non-vacuity maximizer witness), concrete disproofs of the printed Section 4 score and
Hessian derivative formulas on simulation scenario `(A1)`, simulation error metrics (`MADE`,
`MSE`), information criteria (`AIC`, `BIC`), and Pearson residual martingale-difference
uncorrelatedness of Sections 3–6 of Ying Wang, Shuang Chen, and Lianyong Qian, *Bell-INGARCH
Model* (`arXiv:2311.11352v1`).

## Main declarations

- **General `(p, q)` and `(1, 1)` linear/nonlinear intensity recursions and CML optimality**:
  `linearBellIntensityPQ`, `linearBellIntensityPQ_of_lt`, `linearBellIntensityPQ_of_le`,
  `linearBellIntensityPQ_nonneg`, `linearBellIntensityPQ_pos_of_le`,
  `contDiff_linearBellIntensityPQ`, `contDiffAt_bellLogLik_linearBellIntensityPQ`,
  `linearBellIntensity11`, `linearBellIntensity11_zero`, `linearBellIntensity11_succ`,
  `linearBellIntensity11_def`, `linearBellIntensity11_nonneg`, `le_linearBellIntensity11_of_one_le`,
  `linearBellIntensity11_pos_of_one_le`, `linearBellIntensity11_pos`,
  `contDiff_linearBellIntensity11`, `differentiableAt_linearBellIntensity11`,
  `differentiableAt_bellLogLik_linearBellIntensity11_of_one_le`,
  `differentiableAt_bellLogLik_linearBellIntensity11`,
  `contDiffAt_bellLogLik_linearBellIntensity11_of_one_le`, `linearBellParamSet11`,
  `linearBellParamSet11_def`, `mem_linearBellParamSet11`, `linearBellParamInterior11`,
  `linearBellParamInterior11_def`, `mem_linearBellParamInterior11`,
  `linearBellParamInterior11_subset`, `isOpen_linearBellParamInterior11`,
  `interior_linearBellParamSet11`, `score_linearBellIntensity11_eq_zero_of_isMaxOn`,
  `exists_isMaxOn_linearBellParamSet11`,
  `nonlinearBellIntensity11`, `nonlinearBellIntensity11_zero`, `nonlinearBellIntensity11_succ`,
  `nonlinearBellIntensity11_def`, `nonlinearBellIntensity11_gamma_zero`,
  `nonlinearBellIntensity11_nonneg`, `nonlinearBellIntensity11_pos_of_one_le`,
  `nonlinearBellIntensity11_pos`, `differentiableAt_nonlinearBellIntensity11`,
  `differentiableAt_bellLogLik_nonlinearBellIntensity11_of_one_le`.
- **Disproofs of printed Section 4 score and Hessian formulas**:
  `integral_printedBellScore_eq`, `not_hasFDerivAt_bellLogLikTerm_printedScore_scenarioA1`,
  `bellHessianMatrixTerm_ne_printedHessian_scenarioA1`.
- **Simulation error metrics, information criteria, and Pearson residuals**:
  `made`, `made_def`, `made_nonneg`, `made_self`, `made_comm`, `mse`, `mse_def`, `mse_nonneg`,
  `mse_self`, `mse_comm`, `made_sq_le_mse`, `aic`, `aic_def`, `aic_zero_left`,
  `aic_lt_aic_of_le_of_lt`, `bic`, `bic_def`, `bic_zero_left`, `bic_lt_bic_of_le_of_lt`,
  `bic_sub_aic`, `aic_le_bic_of_eight_le`, `aic_lt_bic_of_eight_le`, `bic_lt_aic_of_seven`,
  `pearsonResidualVal`, `pearsonResidualVal_def`, `integral_pearsonResidualVal_bellMeasure`,
  `variance_pearsonResidualVal_bellMeasure`, `condPearsonResidual`, `condPearsonResidual_def`,
  `IsCondBell.condExp_condPearsonResidual`, `IsCondBell.integral_condPearsonResidual`,
  `IsCondBell.cov_condPearsonResidual_of_lt`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2311.11352v1`):
- Sections 3 and 4, general `(p, q)` (`p* = max(p, q)`) and `(1, 1)` linear BELL-INGARCH intensity
  recursion `\label{e3.2}` and interior CML score optimality (`main.tex`, lines 135–138, 207–230):
  `linearBellIntensityPQ`, `linearBellIntensityPQ_pos_of_le`, `contDiff_linearBellIntensityPQ`,
  `contDiffAt_bellLogLik_linearBellIntensityPQ`, `linearBellIntensity11`,
  `linearBellIntensity11_pos_of_one_le`, `differentiableAt_linearBellIntensity11`,
  `differentiableAt_bellLogLik_linearBellIntensity11_of_one_le`, `linearBellParamSet11`,
  `linearBellParamInterior11`, `isOpen_linearBellParamInterior11`,
  `interior_linearBellParamSet11`, `score_linearBellIntensity11_eq_zero_of_isMaxOn`,
  `exists_isMaxOn_linearBellParamSet11`.
- Sections 3 and 5, nonlinear NBELL-INGARCH(1,1) intensity recursion `\label{e3.3}` and simulation
  error metrics MADE and MSE (`main.tex`, lines 140–145, 298–315):
  `nonlinearBellIntensity11`, `nonlinearBellIntensity11_gamma_zero`,
  `nonlinearBellIntensity11_nonneg`, `nonlinearBellIntensity11_pos_of_one_le`,
  `nonlinearBellIntensity11_pos`, `differentiableAt_nonlinearBellIntensity11`,
  `differentiableAt_bellLogLik_nonlinearBellIntensity11_of_one_le`, `made`, `mse`,
  `made_sq_le_mse`.
- Section 6, model-selection criteria AIC and BIC and Pearson residual diagnostics (`main.tex`,
  lines 422–440):
  `aic`, `aic_lt_aic_of_le_of_lt`, `bic`, `bic_lt_bic_of_le_of_lt`, `aic_le_bic_of_eight_le`,
  `aic_lt_bic_of_eight_le`, `bic_lt_aic_of_seven`, `pearsonResidualVal`,
  `integral_pearsonResidualVal_bellMeasure`, `variance_pearsonResidualVal_bellMeasure`,
  `condPearsonResidual`, `IsCondBell.condExp_condPearsonResidual`,
  `IsCondBell.integral_condPearsonResidual`, `IsCondBell.cov_condPearsonResidual_of_lt`.

## Formalization notes

In `arXiv:2311.11352v1`, Section 4 (`main.tex`, lines 220 and 225):
- The printed score coefficient $x_t / \lambda_t - \lambda_t e^{\lambda_t}$ has expectation
  $(1 - \lambda_t) e^{\lambda_t} \neq 0$ whenever $\lambda_t \neq 1$
  (`integral_printedBellScore_eq`) and fails as the derivative of `bellLogLikTerm` on scenario
  `(A1)` (`not_hasFDerivAt_bellLogLikTerm_printedScore_scenarioA1`).
- The printed second-derivative matrix formula disagrees with `bellHessianMatrixTerm` on scenario
  `(A1)` (`bellHessianMatrixTerm_ne_printedHessian_scenarioA1`).
  See README.md (## Formalization Notes).
-/

public section

noncomputable section

namespace Papers.arxiv_2311_11352

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Real
open scoped ENNReal NNReal Nat Topology ContDiff

/-! ### 1. Linear BELL-INGARCH(1,1) intensity recursion, positivity, smoothness, and optimality -/

/-- Recursive intensity trajectory `λ_t(θ)` of the linear BELL-INGARCH(1,1) specification
`λ_0 = lam₀`, `λ_{t+1} = θ_0 + θ_1 x_t + θ_2 λ_t` for `θ = (α_0, α_1, β_1) : Fin 3 → ℝ`. -/
def linearBellIntensity11 (x : ℕ → ℕ) (lam₀ : ℝ) (θ : Fin 3 → ℝ) : ℕ → ℝ
  | 0 => lam₀
  | t + 1 => θ 0 + θ 1 * (x t : ℝ) + θ 2 * linearBellIntensity11 x lam₀ θ t

@[simp, grind =]
theorem linearBellIntensity11_zero (x : ℕ → ℕ) (lam₀ : ℝ) (θ : Fin 3 → ℝ) :
    linearBellIntensity11 x lam₀ θ 0 = lam₀ := by
  rfl

@[simp, grind =]
theorem linearBellIntensity11_succ (x : ℕ → ℕ) (lam₀ : ℝ) (θ : Fin 3 → ℝ) (t : ℕ) :
    linearBellIntensity11 x lam₀ θ (t + 1) =
      θ 0 + θ 1 * (x t : ℝ) + θ 2 * linearBellIntensity11 x lam₀ θ t := by
  rfl

/-- Explicit structural unfolding for `linearBellIntensity11`. -/
theorem linearBellIntensity11_def (x : ℕ → ℕ) (lam₀ : ℝ) (θ : Fin 3 → ℝ) (t : ℕ) :
    linearBellIntensity11 x lam₀ θ t =
      match t with
      | 0 => lam₀
      | s + 1 => θ 0 + θ 1 * (x s : ℝ) + θ 2 * linearBellIntensity11 x lam₀ θ s := by
  cases t <;> rfl

/-- Under `0 ≤ lam₀` and nonnegative parameters `0 ≤ θ 0`, `0 ≤ θ 1`, `0 ≤ θ 2`, every intensity
`linearBellIntensity11 x lam₀ θ t` is nonnegative. -/
theorem linearBellIntensity11_nonneg {x : ℕ → ℕ} {lam₀ : ℝ} {θ : Fin 3 → ℝ}
    (hlam₀ : 0 ≤ lam₀) (hθ₀ : 0 ≤ θ 0) (hθ₁ : 0 ≤ θ 1) (hθ₂ : 0 ≤ θ 2) (t : ℕ) :
    0 ≤ linearBellIntensity11 x lam₀ θ t := by
  induction t with
  | zero => exact hlam₀
  | succ s ih => rw [linearBellIntensity11_succ]; positivity

/-- Under `0 ≤ lam₀`, `0 ≤ θ 0`, `0 ≤ θ 1`, and `0 ≤ θ 2`, every intensity from time `t ≥ 1` onward
is bounded below by the intercept `θ 0`. -/
theorem le_linearBellIntensity11_of_one_le {x : ℕ → ℕ} {lam₀ : ℝ} {θ : Fin 3 → ℝ}
    (hlam₀ : 0 ≤ lam₀) (hθ₀ : 0 ≤ θ 0) (hθ₁ : 0 ≤ θ 1) (hθ₂ : 0 ≤ θ 2) {t : ℕ} (ht : 1 ≤ t) :
    θ 0 ≤ linearBellIntensity11 x lam₀ θ t := by
  rcases t with _ | s
  · omega
  · rw [linearBellIntensity11_succ]
    have hprev : 0 ≤ linearBellIntensity11 x lam₀ θ s :=
      linearBellIntensity11_nonneg hlam₀ hθ₀ hθ₁ hθ₂ s
    linarith [show 0 ≤ θ 1 * (x s : ℝ) + θ 2 * linearBellIntensity11 x lam₀ θ s by positivity]

/-- For `0 < θ 0`, `0 ≤ θ 1`, `0 ≤ θ 2`, and `0 ≤ lam₀`, the linear BELL-INGARCH(1,1) intensity
`linearBellIntensity11 x lam₀ θ t` is strictly positive at every post-initial time `t ≥ 1`. -/
theorem linearBellIntensity11_pos_of_one_le {x : ℕ → ℕ} {lam₀ : ℝ} {θ : Fin 3 → ℝ}
    (hlam₀ : 0 ≤ lam₀) (hθ₀ : 0 < θ 0) (hθ₁ : 0 ≤ θ 1) (hθ₂ : 0 ≤ θ 2) {t : ℕ} (ht : 1 ≤ t) :
    0 < linearBellIntensity11 x lam₀ θ t :=
  lt_of_lt_of_le hθ₀ (le_linearBellIntensity11_of_one_le hlam₀ hθ₀.le hθ₁ hθ₂ ht)

/-- For `0 < lam₀`, `0 < θ 0`, `0 ≤ θ 1`, and `0 ≤ θ 2`, the linear BELL-INGARCH(1,1) intensity
`linearBellIntensity11 x lam₀ θ t` is strictly positive at every time `t : ℕ`. -/
theorem linearBellIntensity11_pos {x : ℕ → ℕ} {lam₀ : ℝ} {θ : Fin 3 → ℝ}
    (hlam₀ : 0 < lam₀) (hθ₀ : 0 < θ 0) (hθ₁ : 0 ≤ θ 1) (hθ₂ : 0 ≤ θ 2) (t : ℕ) :
    0 < linearBellIntensity11 x lam₀ θ t := by
  rcases t with _ | s
  · exact hlam₀
  · exact linearBellIntensity11_pos_of_one_le hlam₀.le hθ₀ hθ₁ hθ₂
      (Nat.succ_le_succ (Nat.zero_le s))

/-- At every time `t : ℕ`, the parameter map `θ ↦ linearBellIntensity11 x lam₀ θ t` is `C^∞` on
`Fin 3 → ℝ`. -/
theorem contDiff_linearBellIntensity11 (x : ℕ → ℕ) (lam₀ : ℝ) (t : ℕ) :
    ContDiff ℝ ∞ (fun θ : Fin 3 → ℝ ↦ linearBellIntensity11 x lam₀ θ t) := by
  induction t with
  | zero => simpa only [linearBellIntensity11_zero] using contDiff_const
  | succ _ ih => simp only [linearBellIntensity11_succ]; fun_prop

/-- At every time `t : ℕ` and every parameter vector `θ : Fin 3 → ℝ`, the intensity map
`η ↦ linearBellIntensity11 x lam₀ η t` is Fréchet-differentiable at `θ`. -/
theorem differentiableAt_linearBellIntensity11 (x : ℕ → ℕ) (lam₀ : ℝ) (θ : Fin 3 → ℝ) (t : ℕ) :
    DifferentiableAt ℝ (fun η ↦ linearBellIntensity11 x lam₀ η t) θ :=
  (contDiff_linearBellIntensity11 x lam₀ t).contDiffAt.differentiableAt (by simp)

/-- For `1 ≤ pStar`, `0 ≤ lam₀`, `0 < θ 0`, `0 ≤ θ 1`, and `0 ≤ θ 2`, the composite conditional
log-likelihood `η ↦ bellLogLik x (fun t ↦ linearBellIntensity11 x lam₀ η t) pStar n` is
Fréchet-differentiable at `θ`. -/
theorem differentiableAt_bellLogLik_linearBellIntensity11_of_one_le
    {x : ℕ → ℕ} {lam₀ : ℝ} {θ : Fin 3 → ℝ} {pStar n : ℕ}
    (hp : 1 ≤ pStar) (hlam₀ : 0 ≤ lam₀) (hθ₀ : 0 < θ 0) (hθ₁ : 0 ≤ θ 1) (hθ₂ : 0 ≤ θ 2) :
    DifferentiableAt ℝ
      (fun η ↦ bellLogLik x (fun t ↦ linearBellIntensity11 x lam₀ η t) pStar n) θ :=
  (hasFDerivAt_bellLogLik x pStar n
    (fun t _ ↦ (differentiableAt_linearBellIntensity11 x lam₀ θ t).hasFDerivAt)
    (fun _ ht ↦ linearBellIntensity11_pos_of_one_le hlam₀ hθ₀ hθ₁ hθ₂
      (hp.trans (Finset.mem_Icc.mp ht).1))).differentiableAt

/-- For `0 < lam₀`, `0 < θ 0`, `0 ≤ θ 1`, and `0 ≤ θ 2`, the composite conditional log-likelihood
`η ↦ bellLogLik x (fun t ↦ linearBellIntensity11 x lam₀ η t) pStar n` is Fréchet-differentiable at
`θ` for every `pStar n : ℕ`. -/
theorem differentiableAt_bellLogLik_linearBellIntensity11
    {x : ℕ → ℕ} {lam₀ : ℝ} {θ : Fin 3 → ℝ} (pStar n : ℕ)
    (hlam₀ : 0 < lam₀) (hθ₀ : 0 < θ 0) (hθ₁ : 0 ≤ θ 1) (hθ₂ : 0 ≤ θ 2) :
    DifferentiableAt ℝ
      (fun η ↦ bellLogLik x (fun t ↦ linearBellIntensity11 x lam₀ η t) pStar n) θ :=
  (hasFDerivAt_bellLogLik x pStar n
    (fun t _ ↦ (differentiableAt_linearBellIntensity11 x lam₀ θ t).hasFDerivAt)
    (fun t _ ↦ linearBellIntensity11_pos hlam₀ hθ₀ hθ₁ hθ₂ t)).differentiableAt

/-- For `1 ≤ pStar`, `0 ≤ lam₀`, `0 < θ 0`, `0 ≤ θ 1`, and `0 ≤ θ 2`, the composite conditional
log-likelihood `η ↦ bellLogLik x (fun t ↦ linearBellIntensity11 x lam₀ η t) pStar n` is `C^∞` at
`θ`. -/
theorem contDiffAt_bellLogLik_linearBellIntensity11_of_one_le
    {x : ℕ → ℕ} {lam₀ : ℝ} {θ : Fin 3 → ℝ} {pStar n : ℕ}
    (hp : 1 ≤ pStar) (hlam₀ : 0 ≤ lam₀) (hθ₀ : 0 < θ 0) (hθ₁ : 0 ≤ θ 1) (hθ₂ : 0 ≤ θ 2) :
    ContDiffAt ℝ ∞
      (fun η ↦ bellLogLik x (fun t ↦ linearBellIntensity11 x lam₀ η t) pStar n) θ := by
  simp only [bellLogLik_def]
  refine ContDiffAt.sum fun t ht ↦ ?_
  have hpos_t : 0 < linearBellIntensity11 x lam₀ θ t :=
    linearBellIntensity11_pos_of_one_le hlam₀ hθ₀ hθ₁ hθ₂ (hp.trans (Finset.mem_Icc.mp ht).1)
  have hlam_t : ContDiffAt ℝ ∞ (fun η ↦ linearBellIntensity11 x lam₀ η t) θ :=
    (contDiff_linearBellIntensity11 x lam₀ t).contDiffAt
  simpa only [bellLogLikTerm_def] using
    (((contDiffAt_const.mul (hlam_t.log hpos_t.ne')).add
      (hlam_t.exp.neg.add contDiffAt_const)).add contDiffAt_const).sub contDiffAt_const

/-- Stationary parameter constraint set
`{θ : Fin 3 → ℝ | 0 < θ 0 ∧ 0 ≤ θ 1 ∧ 0 ≤ θ 2 ∧ θ 1 + θ 2 < 1}` for linear BELL-INGARCH(1,1)
conditional maximum likelihood estimation. -/
def linearBellParamSet11 : Set (Fin 3 → ℝ) :=
  {θ | 0 < θ 0 ∧ 0 ≤ θ 1 ∧ 0 ≤ θ 2 ∧ θ 1 + θ 2 < 1}

/-- Defining equation for `linearBellParamSet11`. -/
theorem linearBellParamSet11_def :
    linearBellParamSet11 = {θ : Fin 3 → ℝ | 0 < θ 0 ∧ 0 ≤ θ 1 ∧ 0 ≤ θ 2 ∧ θ 1 + θ 2 < 1} := by
  rfl

@[grind =]
theorem mem_linearBellParamSet11 {θ : Fin 3 → ℝ} :
    θ ∈ linearBellParamSet11 ↔ 0 < θ 0 ∧ 0 ≤ θ 1 ∧ 0 ≤ θ 2 ∧ θ 1 + θ 2 < 1 := by
  rfl

/-- Strict open interior parameter set
`{θ : Fin 3 → ℝ | 0 < θ 0 ∧ 0 < θ 1 ∧ 0 < θ 2 ∧ θ 1 + θ 2 < 1}` of `linearBellParamSet11`. -/
def linearBellParamInterior11 : Set (Fin 3 → ℝ) :=
  {θ | 0 < θ 0 ∧ 0 < θ 1 ∧ 0 < θ 2 ∧ θ 1 + θ 2 < 1}

/-- Defining equation for `linearBellParamInterior11`. -/
theorem linearBellParamInterior11_def :
    linearBellParamInterior11 =
      {θ : Fin 3 → ℝ | 0 < θ 0 ∧ 0 < θ 1 ∧ 0 < θ 2 ∧ θ 1 + θ 2 < 1} := by
  rfl

@[grind =]
theorem mem_linearBellParamInterior11 {θ : Fin 3 → ℝ} :
    θ ∈ linearBellParamInterior11 ↔ 0 < θ 0 ∧ 0 < θ 1 ∧ 0 < θ 2 ∧ θ 1 + θ 2 < 1 := by
  rfl

/-- Inclusion of the strict interior `linearBellParamInterior11` in the full stationary parameter
set `linearBellParamSet11`. -/
theorem linearBellParamInterior11_subset :
    linearBellParamInterior11 ⊆ linearBellParamSet11 := by
  intro θ hθ
  obtain ⟨h0, h1, h2, h12⟩ := mem_linearBellParamInterior11.mp hθ
  exact mem_linearBellParamSet11.mpr ⟨h0, h1.le, h2.le, h12⟩

/-- The strict interior parameter set `linearBellParamInterior11` is open in `Fin 3 → ℝ`. -/
theorem isOpen_linearBellParamInterior11 : IsOpen linearBellParamInterior11 := by
  have h0 : IsOpen {θ : Fin 3 → ℝ | 0 < θ 0} := isOpen_lt continuous_const (continuous_apply 0)
  have h1 : IsOpen {θ : Fin 3 → ℝ | 0 < θ 1} := isOpen_lt continuous_const (continuous_apply 1)
  have h2 : IsOpen {θ : Fin 3 → ℝ | 0 < θ 2} := isOpen_lt continuous_const (continuous_apply 2)
  have h12 : IsOpen {θ : Fin 3 → ℝ | θ 1 + θ 2 < 1} :=
    isOpen_lt ((continuous_apply 1).add (continuous_apply 2)) continuous_const
  convert h0.inter (h1.inter (h2.inter h12)) using 1
  ext θ
  simp [mem_linearBellParamInterior11]

/-- Topological interior of the stationary parameter set `linearBellParamSet11` equals
`linearBellParamInterior11`. -/
theorem interior_linearBellParamSet11 :
    interior linearBellParamSet11 = linearBellParamInterior11 := by
  refine Set.Subset.antisymm ?_
    (interior_maximal linearBellParamInterior11_subset isOpen_linearBellParamInterior11)
  intro θ hθ
  obtain ⟨h0, h1, h2, h12⟩ := mem_linearBellParamSet11.mp (interior_subset hθ)
  have hcoord_pos : ∀ i : Fin 3, i = 1 ∨ i = 2 → 0 < θ i := by
    intro i hi
    by_contra hle
    have hzero : θ i = 0 :=
      le_antisymm (not_lt.mp hle) (by rcases hi with rfl | rfl <;> assumption)
    have hnhds : linearBellParamSet11 ∈ 𝓝 θ := mem_interior_iff_mem_nhds.mp hθ
    let e : Fin 3 → ℝ := Pi.single i (1 : ℝ)
    have hcont : ContinuousAt (fun t : ℝ ↦ θ - t • e) 0 :=
      (continuous_const.sub (continuous_id.smul continuous_const)).continuousAt
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), θ - t • e ∈ linearBellParamSet11 := by
      have h0' : θ - (0 : ℝ) • e = θ := by simp
      rw [← h0'] at hnhds
      exact hcont.eventually hnhds
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
    have hmem' : θ - (ε / 2) • e ∈ linearBellParamSet11 :=
      hball (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)
    have hnonneg : 0 ≤ (θ - (ε / 2) • e) i := by
      obtain ⟨-, h1', h2', -⟩ := mem_linearBellParamSet11.mp hmem'
      rcases hi with rfl | rfl
      · exact h1'
      · exact h2'
    simp only [e, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, hzero,
      zero_sub] at hnonneg
    linarith
  exact mem_linearBellParamInterior11.mpr ⟨h0, hcoord_pos 1 (Or.inl rfl),
    hcoord_pos 2 (Or.inr rfl), h12⟩

/-- Coordinate score optimality for linear BELL-INGARCH(1,1) conditional maximum likelihood: if
`θ ∈ linearBellParamInterior11` maximizes `η ↦ bellLogLik x (fun t ↦ linearBellIntensity11 x lam₀ η
t) pStar n` on the full parameter set `linearBellParamSet11`, with `1 ≤ pStar` and `0 ≤ lam₀`, then
every coordinate score sum vanishes at `θ`. -/
theorem score_linearBellIntensity11_eq_zero_of_isMaxOn {x : ℕ → ℕ} {lam₀ : ℝ} {θ : Fin 3 → ℝ}
    {pStar n : ℕ} (hθ : θ ∈ linearBellParamInterior11)
    (hmax : IsMaxOn
      (fun η ↦ bellLogLik x (fun t ↦ linearBellIntensity11 x lam₀ η t) pStar n)
      linearBellParamSet11 θ)
    (hp : 1 ≤ pStar) (hlam₀ : 0 ≤ lam₀) (i : Fin 3) :
    ∑ t ∈ Finset.Icc pStar n,
      bellScoreCoeff (x t) (linearBellIntensity11 x lam₀ θ t) *
        fderiv ℝ (fun η ↦ linearBellIntensity11 x lam₀ η t) θ (Pi.single i 1) = 0 := by
  obtain ⟨hθ₀, hθ₁, hθ₂, -⟩ := mem_linearBellParamInterior11.mp hθ
  have hloc : IsLocalMax
      (fun η ↦ bellLogLik x (fun t ↦ linearBellIntensity11 x lam₀ η t) pStar n) θ :=
    hmax.isLocalMax
      (Filter.mem_of_superset (isOpen_linearBellParamInterior11.mem_nhds hθ)
        linearBellParamInterior11_subset)
  have hzero := score_bellLogLik_eq_zero_of_isLocalMax hloc
    (fun t _ ↦ (differentiableAt_linearBellIntensity11 x lam₀ θ t).hasFDerivAt)
    (fun _ ht ↦ linearBellIntensity11_pos_of_one_le hlam₀ hθ₀ hθ₁.le hθ₂.le
      (hp.trans (Finset.mem_Icc.mp ht).1))
  simpa using DFunLike.congr_fun hzero (Pi.single i 1)

/-- Non-vacuity witness for `score_linearBellIntensity11_eq_zero_of_isMaxOn`: there exist an
observed sample `x : ℕ → ℕ`, positive initial intensity `lam₀ > 0`, sample range `1 ≤ pStar ≤ n`,
and interior parameter vector `θ ∈ linearBellParamInterior11` globally maximizing the linear
BELL-INGARCH(1,1) conditional log-likelihood on `linearBellParamSet11`. -/
theorem exists_isMaxOn_linearBellParamSet11 :
    ∃ (x : ℕ → ℕ) (lam₀ : ℝ) (θ : Fin 3 → ℝ) (pStar n : ℕ),
      0 < lam₀ ∧ 1 ≤ pStar ∧ pStar ≤ n ∧ θ ∈ linearBellParamInterior11 ∧
      IsMaxOn (fun η ↦ bellLogLik x (fun t ↦ linearBellIntensity11 x lam₀ η t) pStar n)
        linearBellParamSet11 θ := by
  let x : ℕ → ℕ := fun _ ↦ 1
  let uStar : ℝ := (bellMeanInv 1 : ℝ)
  have huStar_eq : uStar * Real.exp uStar = 1 := by
    simpa only [NNReal.coe_one] using bellMeanInv_spec 1
  have huStar_gt : 1 / 2 < uStar := by
    have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
        linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hlt_mean : ((1 / 2 : ℝ≥0) : ℝ) * Real.exp ((1 / 2 : ℝ≥0) : ℝ) <
        (bellMeanInv 1 : ℝ) * Real.exp (bellMeanInv 1 : ℝ) := by
      rw [huStar_eq]
      norm_num
      linarith
    have hlt_nn : (1 / 2 : ℝ≥0) < bellMeanInv 1 := by
      by_contra hge
      have hle := strictMono_bellMean.monotone (not_lt.mp hge)
      linarith
    exact_mod_cast hlt_nn
  let θ : Fin 3 → ℝ := ![uStar - 1 / 5, 1 / 10, 1 / 10]
  have hθ_mem : θ ∈ linearBellParamInterior11 := by
    rw [mem_linearBellParamInterior11]
    refine ⟨?_, by norm_num [θ], by norm_num [θ], by norm_num [θ]⟩
    change 0 < uStar - 1 / 5
    linarith
  refine ⟨x, 1, θ, 1, 1, zero_lt_one, le_rfl, le_rfl, hθ_mem, fun η hη ↦ ?_⟩
  obtain ⟨hη₀, hη₁, hη₂, -⟩ := mem_linearBellParamSet11.mp hη
  simp only [bellLogLik_self]
  have hlam_θ : linearBellIntensity11 x 1 θ 1 = uStar := by
    simp only [linearBellIntensity11_succ, linearBellIntensity11_zero, x, θ, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hlam_η_pos : 0 < linearBellIntensity11 x 1 η 1 :=
    linearBellIntensity11_pos zero_lt_one hη₀ hη₁ hη₂ 1
  rw [hlam_θ]
  exact bellLogLikTerm_le_of_mul_exp_eq (by linarith) hlam_η_pos (by simpa [x] using huStar_eq)

/-- General `(p, q)` linear BELL-INGARCH intensity trajectory `λ_t(θ)` with parameter vector
`θ = (α_0, α_1, …, α_p, β_1, …, β_q) : Fin (1 + p + q) → ℝ`, initial values `lamInit t` for
`t < max p q`, and recursion `λ_t = α_0 + ∑_{i=1}^p α_i x_{t-i} + ∑_{j=1}^q β_j λ_{t-j}` for
`t ≥ max p q`. -/
def linearBellIntensityPQ {p q : ℕ} (x : ℕ → ℕ) (lamInit : ℕ → ℝ)
    (θ : Fin (1 + p + q) → ℝ) (t : ℕ) : ℝ :=
  if _ht : t < max p q then lamInit t
  else
    θ ⟨0, by omega⟩ +
      (∑ i : Fin p, θ ⟨1 + i.1, by omega⟩ * (x (t - (i.1 + 1)) : ℝ)) +
      (∑ j : Fin q,
        θ ⟨1 + p + j.1, by omega⟩ * linearBellIntensityPQ x lamInit θ (t - (j.1 + 1)))
termination_by t
decreasing_by
  have hq : j.1 + 1 ≤ q := j.isLt
  have hmax : q ≤ max p q := le_max_right p q
  omega

/-- Below `max p q`, `linearBellIntensityPQ` agrees with `lamInit`. -/
theorem linearBellIntensityPQ_of_lt {p q : ℕ} (x : ℕ → ℕ) (lamInit : ℕ → ℝ)
    (θ : Fin (1 + p + q) → ℝ) {t : ℕ} (ht : t < max p q) :
    linearBellIntensityPQ x lamInit θ t = lamInit t := by
  rw [linearBellIntensityPQ, dite_eq_left ht]

/-- From `pStar = max p q` onward, `linearBellIntensityPQ` satisfies the `(p, q)` linear
recursion. -/
theorem linearBellIntensityPQ_of_le {p q : ℕ} (x : ℕ → ℕ) (lamInit : ℕ → ℝ)
    (θ : Fin (1 + p + q) → ℝ) {t : ℕ} (ht : max p q ≤ t) :
    linearBellIntensityPQ x lamInit θ t =
      θ ⟨0, by omega⟩ +
        (∑ i : Fin p, θ ⟨1 + i.1, by omega⟩ * (x (t - (i.1 + 1)) : ℝ)) +
        (∑ j : Fin q,
          θ ⟨1 + p + j.1, by omega⟩ * linearBellIntensityPQ x lamInit θ (t - (j.1 + 1))) := by
  rw [linearBellIntensityPQ, dite_eq_right (not_lt.mpr ht)]

/-- Nonnegativity of `linearBellIntensityPQ` under nonnegative initial values and parameters. -/
theorem linearBellIntensityPQ_nonneg {p q : ℕ} {x : ℕ → ℕ} {lamInit : ℕ → ℝ}
    {θ : Fin (1 + p + q) → ℝ} (hinit : ∀ s < max p q, 0 ≤ lamInit s)
    (hθ : ∀ k : Fin (1 + p + q), 0 ≤ θ k) (t : ℕ) :
    0 ≤ linearBellIntensityPQ x lamInit θ t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases ht : t < max p q
    · rw [linearBellIntensityPQ_of_lt x lamInit θ ht]
      exact hinit t ht
    · rw [linearBellIntensityPQ_of_le x lamInit θ (not_lt.mp ht)]
      have h0 : 0 ≤ θ ⟨0, by omega⟩ := hθ _
      have h1 : 0 ≤ ∑ i : Fin p, θ ⟨1 + i.1, by omega⟩ * (x (t - (i.1 + 1)) : ℝ) :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hθ _) (Nat.cast_nonneg _)
      have h2 : 0 ≤ ∑ j : Fin q,
          θ ⟨1 + p + j.1, by omega⟩ * linearBellIntensityPQ x lamInit θ (t - (j.1 + 1)) :=
        Finset.sum_nonneg fun j _ ↦ by
          have hlt : t - (j.1 + 1) < t := by
            have hq : j.1 + 1 ≤ q := j.isLt
            have hmax : q ≤ max p q := le_max_right p q
            omega
          exact mul_nonneg (hθ _) (ih _ hlt)
      linarith

/-- Strict positivity of `linearBellIntensityPQ` at every post-initial time `t ≥ max p q` when
`0 < θ 0`, all parameters are nonnegative, and initial values are nonnegative. -/
theorem linearBellIntensityPQ_pos_of_le {p q : ℕ} {x : ℕ → ℕ} {lamInit : ℕ → ℝ}
    {θ : Fin (1 + p + q) → ℝ} (hinit : ∀ s < max p q, 0 ≤ lamInit s)
    (hθ₀ : 0 < θ ⟨0, by omega⟩) (hθ : ∀ k : Fin (1 + p + q), 0 ≤ θ k)
    {t : ℕ} (ht : max p q ≤ t) :
    0 < linearBellIntensityPQ x lamInit θ t := by
  rw [linearBellIntensityPQ_of_le x lamInit θ ht]
  have h1 : 0 ≤ ∑ i : Fin p, θ ⟨1 + i.1, by omega⟩ * (x (t - (i.1 + 1)) : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hθ _) (Nat.cast_nonneg _)
  have h2 : 0 ≤ ∑ j : Fin q,
      θ ⟨1 + p + j.1, by omega⟩ * linearBellIntensityPQ x lamInit θ (t - (j.1 + 1)) :=
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hθ _) (linearBellIntensityPQ_nonneg hinit hθ _)
  linarith

/-- At every time `t : ℕ`, `θ ↦ linearBellIntensityPQ x lamInit θ t` is `C^∞` on
`Fin (1 + p + q) → ℝ`. -/
theorem contDiff_linearBellIntensityPQ {p q : ℕ} (x : ℕ → ℕ) (lamInit : ℕ → ℝ) (t : ℕ) :
    ContDiff ℝ ∞ (fun θ : Fin (1 + p + q) → ℝ ↦ linearBellIntensityPQ x lamInit θ t) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases ht : t < max p q
    · simp_rw [fun θ ↦ linearBellIntensityPQ_of_lt x lamInit θ ht]
      exact contDiff_const
    · simp_rw [fun θ ↦ linearBellIntensityPQ_of_le x lamInit θ (not_lt.mp ht)]
      refine ((by fun_prop : ContDiff ℝ ∞ (fun θ : Fin (1 + p + q) → ℝ ↦ θ ⟨0, by omega⟩)).add
        ?_).add ?_
      · exact ContDiff.sum fun i _ ↦ (by fun_prop)
      · refine ContDiff.sum fun j _ ↦
          (by fun_prop : ContDiff ℝ ∞ (fun θ : Fin (1 + p + q) → ℝ ↦
            θ ⟨1 + p + j.1, by omega⟩)).mul (ih _ ?_)
        have hq : j.1 + 1 ≤ q := j.isLt
        have hmax : q ≤ max p q := le_max_right p q
        omega

/-- Smoothness (`C^∞`) of the general `(p, q)` linear BELL-INGARCH conditional log-likelihood from
`pStar = max p q` to `n` at any parameter `θ` with `0 < θ 0` and nonnegative coordinates. -/
theorem contDiffAt_bellLogLik_linearBellIntensityPQ {p q : ℕ} {x : ℕ → ℕ} {lamInit : ℕ → ℝ}
    {θ : Fin (1 + p + q) → ℝ} (n : ℕ) (hinit : ∀ s < max p q, 0 ≤ lamInit s)
    (hθ₀ : 0 < θ ⟨0, by omega⟩) (hθ : ∀ k : Fin (1 + p + q), 0 ≤ θ k) :
    ContDiffAt ℝ ∞
      (fun η ↦ bellLogLik x (fun t ↦ linearBellIntensityPQ x lamInit η t) (max p q) n) θ := by
  simp only [bellLogLik_def]
  refine ContDiffAt.sum fun t ht ↦ ?_
  have hpos_t : 0 < linearBellIntensityPQ x lamInit θ t :=
    linearBellIntensityPQ_pos_of_le hinit hθ₀ hθ (Finset.mem_Icc.mp ht).1
  have hlam_t : ContDiffAt ℝ ∞ (fun η ↦ linearBellIntensityPQ x lamInit η t) θ :=
    (contDiff_linearBellIntensityPQ x lamInit t).contDiffAt
  simpa only [bellLogLikTerm_def] using
    (((contDiffAt_const.mul (hlam_t.log hpos_t.ne')).add
      (hlam_t.exp.neg.add contDiffAt_const)).add contDiffAt_const).sub contDiffAt_const

/-! ### 2. Nonlinear NBELL-INGARCH(1,1) intensity recursion and Section 4 errata -/

/-- Recursive intensity trajectory `λ_t(θ)` of the nonlinear NBELL-INGARCH(1,1) specification
`λ_0 = lam₀`, `λ_{t+1} = θ_0 / (1 + λ_t) ^ θ_3 + θ_1 x_t + θ_2 λ_t` for
`θ = (α_0, α_1, β_1, γ) : Fin 4 → ℝ`. -/
def nonlinearBellIntensity11 (x : ℕ → ℕ) (lam₀ : ℝ) (θ : Fin 4 → ℝ) : ℕ → ℝ
  | 0 => lam₀
  | t + 1 =>
    θ 0 / (1 + nonlinearBellIntensity11 x lam₀ θ t) ^ (θ 3) + θ 1 * (x t : ℝ) +
      θ 2 * nonlinearBellIntensity11 x lam₀ θ t

@[simp, grind =]
theorem nonlinearBellIntensity11_zero (x : ℕ → ℕ) (lam₀ : ℝ) (θ : Fin 4 → ℝ) :
    nonlinearBellIntensity11 x lam₀ θ 0 = lam₀ := by
  rfl

@[simp, grind =]
theorem nonlinearBellIntensity11_succ (x : ℕ → ℕ) (lam₀ : ℝ) (θ : Fin 4 → ℝ) (t : ℕ) :
    nonlinearBellIntensity11 x lam₀ θ (t + 1) =
      θ 0 / (1 + nonlinearBellIntensity11 x lam₀ θ t) ^ (θ 3) + θ 1 * (x t : ℝ) +
        θ 2 * nonlinearBellIntensity11 x lam₀ θ t := by
  rfl

/-- Explicit structural unfolding for `nonlinearBellIntensity11`. -/
theorem nonlinearBellIntensity11_def (x : ℕ → ℕ) (lam₀ : ℝ) (θ : Fin 4 → ℝ) (t : ℕ) :
    nonlinearBellIntensity11 x lam₀ θ t =
      match t with
      | 0 => lam₀
      | s + 1 =>
        θ 0 / (1 + nonlinearBellIntensity11 x lam₀ θ s) ^ (θ 3) + θ 1 * (x s : ℝ) +
          θ 2 * nonlinearBellIntensity11 x lam₀ θ s := by
  cases t <;> rfl

/-- When the nonlinearity exponent `θ 3` vanishes, `nonlinearBellIntensity11` reduces to the linear
BELL-INGARCH(1,1) intensity trajectory `linearBellIntensity11 x lam₀ ![θ 0, θ 1, θ 2]`. -/
theorem nonlinearBellIntensity11_gamma_zero (x : ℕ → ℕ) (lam₀ : ℝ) {θ : Fin 4 → ℝ}
    (hγ : θ 3 = 0) (t : ℕ) :
    nonlinearBellIntensity11 x lam₀ θ t = linearBellIntensity11 x lam₀ ![θ 0, θ 1, θ 2] t := by
  induction t with
  | zero => rfl
  | succ s ih =>
    simp [nonlinearBellIntensity11_succ, linearBellIntensity11_succ, hγ, ih]

/-- Under `0 ≤ lam₀` and `0 ≤ θ 0`, `0 ≤ θ 1`, `0 ≤ θ 2`, every nonlinear intensity
`nonlinearBellIntensity11 x lam₀ θ t` is nonnegative. -/
theorem nonlinearBellIntensity11_nonneg {x : ℕ → ℕ} {lam₀ : ℝ} {θ : Fin 4 → ℝ}
    (hlam₀ : 0 ≤ lam₀) (hθ₀ : 0 ≤ θ 0) (hθ₁ : 0 ≤ θ 1) (hθ₂ : 0 ≤ θ 2) (t : ℕ) :
    0 ≤ nonlinearBellIntensity11 x lam₀ θ t := by
  induction t with
  | zero => exact hlam₀
  | succ s ih =>
    rw [nonlinearBellIntensity11_succ]
    have hbase : 0 < 1 + nonlinearBellIntensity11 x lam₀ θ s := by linarith
    have hrpow : 0 < (1 + nonlinearBellIntensity11 x lam₀ θ s) ^ (θ 3) :=
      Real.rpow_pos_of_pos hbase (θ 3)
    positivity

/-- For `0 ≤ lam₀`, `0 < θ 0`, `0 ≤ θ 1`, and `0 ≤ θ 2`, the nonlinear intensity
`nonlinearBellIntensity11 x lam₀ θ t` is strictly positive at every post-initial time `t ≥ 1`. -/
theorem nonlinearBellIntensity11_pos_of_one_le {x : ℕ → ℕ} {lam₀ : ℝ} {θ : Fin 4 → ℝ}
    (hlam₀ : 0 ≤ lam₀) (hθ₀ : 0 < θ 0) (hθ₁ : 0 ≤ θ 1) (hθ₂ : 0 ≤ θ 2) {t : ℕ} (ht : 1 ≤ t) :
    0 < nonlinearBellIntensity11 x lam₀ θ t := by
  rcases t with _ | s
  · omega
  · rw [nonlinearBellIntensity11_succ]
    have hprev : 0 ≤ nonlinearBellIntensity11 x lam₀ θ s :=
      nonlinearBellIntensity11_nonneg hlam₀ hθ₀.le hθ₁ hθ₂ s
    have hbase : 0 < 1 + nonlinearBellIntensity11 x lam₀ θ s := by linarith
    have hrpow : 0 < (1 + nonlinearBellIntensity11 x lam₀ θ s) ^ (θ 3) :=
      Real.rpow_pos_of_pos hbase (θ 3)
    have hdiv : 0 < θ 0 / (1 + nonlinearBellIntensity11 x lam₀ θ s) ^ (θ 3) := div_pos hθ₀ hrpow
    have hrest : 0 ≤ θ 1 * (x s : ℝ) + θ 2 * nonlinearBellIntensity11 x lam₀ θ s := by positivity
    linarith

/-- For `0 < lam₀`, `0 < θ 0`, `0 ≤ θ 1`, and `0 ≤ θ 2`, the nonlinear intensity
`nonlinearBellIntensity11 x lam₀ θ t` is strictly positive at every time `t : ℕ`. -/
theorem nonlinearBellIntensity11_pos {x : ℕ → ℕ} {lam₀ : ℝ} {θ : Fin 4 → ℝ}
    (hlam₀ : 0 < lam₀) (hθ₀ : 0 < θ 0) (hθ₁ : 0 ≤ θ 1) (hθ₂ : 0 ≤ θ 2) (t : ℕ) :
    0 < nonlinearBellIntensity11 x lam₀ θ t := by
  rcases t with _ | s
  · exact hlam₀
  · exact nonlinearBellIntensity11_pos_of_one_le hlam₀.le hθ₀ hθ₁ hθ₂
      (Nat.succ_le_succ (Nat.zero_le s))

/-- Under `0 ≤ lam₀`, `0 ≤ θ 0`, `0 ≤ θ 1`, and `0 ≤ θ 2`, the nonlinear intensity map
`η ↦ nonlinearBellIntensity11 x lam₀ η t` is Fréchet-differentiable at `θ` for every `t : ℕ`. -/
theorem differentiableAt_nonlinearBellIntensity11 {x : ℕ → ℕ} {lam₀ : ℝ} {θ : Fin 4 → ℝ}
    (hlam₀ : 0 ≤ lam₀) (hθ₀ : 0 ≤ θ 0) (hθ₁ : 0 ≤ θ 1) (hθ₂ : 0 ≤ θ 2) (t : ℕ) :
    DifferentiableAt ℝ (fun η ↦ nonlinearBellIntensity11 x lam₀ η t) θ := by
  induction t with
  | zero => simpa only [nonlinearBellIntensity11_zero] using differentiableAt_const lam₀
  | succ s ih =>
    simp only [nonlinearBellIntensity11_succ, div_eq_mul_inv]
    have hprev : 0 ≤ nonlinearBellIntensity11 x lam₀ θ s :=
      nonlinearBellIntensity11_nonneg hlam₀ hθ₀ hθ₁ hθ₂ s
    have hbase : 0 < 1 + nonlinearBellIntensity11 x lam₀ θ s := by linarith
    have hrpow_pos : 0 < (1 + nonlinearBellIntensity11 x lam₀ θ s) ^ (θ 3) :=
      Real.rpow_pos_of_pos hbase (θ 3)
    have hd_rpow : DifferentiableAt ℝ
        (fun η : Fin 4 → ℝ ↦ (1 + nonlinearBellIntensity11 x lam₀ η s) ^ (η 3)) θ :=
      ((differentiableAt_const (1 : ℝ)).add ih).rpow (differentiableAt_apply 3 θ) hbase.ne'
    have hd_inv : DifferentiableAt ℝ
        (fun η : Fin 4 → ℝ ↦ ((1 + nonlinearBellIntensity11 x lam₀ η s) ^ (η 3))⁻¹) θ :=
      (hasDerivAt_inv hrpow_pos.ne').differentiableAt.comp θ hd_rpow
    have hd_div : DifferentiableAt ℝ
        (fun η : Fin 4 → ℝ ↦ η 0 * ((1 + nonlinearBellIntensity11 x lam₀ η s) ^ (η 3))⁻¹) θ :=
      (differentiableAt_apply 0 θ).mul hd_inv
    have hd_x : DifferentiableAt ℝ (fun η : Fin 4 → ℝ ↦ η 1 * (x s : ℝ)) θ :=
      (differentiableAt_apply 1 θ).mul_const (x s : ℝ)
    have hd_lam : DifferentiableAt ℝ
        (fun η : Fin 4 → ℝ ↦ η 2 * nonlinearBellIntensity11 x lam₀ η s) θ :=
      (differentiableAt_apply 2 θ).mul ih
    exact (hd_div.add hd_x).add hd_lam

/-- For `1 ≤ pStar`, `0 ≤ lam₀`, `0 < θ 0`, `0 ≤ θ 1`, and `0 ≤ θ 2`, the nonlinear
NBELL-INGARCH(1,1) conditional log-likelihood
`η ↦ bellLogLik x (fun t ↦ nonlinearBellIntensity11 x lam₀ η t) pStar n` is Fréchet-differentiable
at `θ`. -/
theorem differentiableAt_bellLogLik_nonlinearBellIntensity11_of_one_le
    {x : ℕ → ℕ} {lam₀ : ℝ} {θ : Fin 4 → ℝ} {pStar n : ℕ}
    (hp : 1 ≤ pStar) (hlam₀ : 0 ≤ lam₀) (hθ₀ : 0 < θ 0) (hθ₁ : 0 ≤ θ 1) (hθ₂ : 0 ≤ θ 2) :
    DifferentiableAt ℝ
      (fun η ↦ bellLogLik x (fun t ↦ nonlinearBellIntensity11 x lam₀ η t) pStar n) θ :=
  (hasFDerivAt_bellLogLik x pStar n
    (fun t _ ↦ (differentiableAt_nonlinearBellIntensity11 hlam₀ hθ₀.le hθ₁ hθ₂ t).hasFDerivAt)
    (fun _ ht ↦ nonlinearBellIntensity11_pos_of_one_le hlam₀ hθ₀ hθ₁ hθ₂
      (hp.trans (Finset.mem_Icc.mp ht).1))).differentiableAt

/-- Expectation of the score coefficient `x / lam - lam * exp lam` printed in `arXiv:2311.11352v1`
under `bellMeasure lam.toNNReal`: for `0 < lam`, the integral equals `(1 - lam) * exp lam`, which
is nonzero whenever `lam ≠ 1`. -/
theorem integral_printedBellScore_eq {lam : ℝ} (hlam : 0 < lam) :
    (∫ x : ℕ, ((x : ℝ) / lam - lam * Real.exp lam) ∂bellMeasure lam.toNNReal) =
      (1 - lam) * Real.exp lam := by
  have hcoe : ((lam.toNNReal : ℝ≥0) : ℝ) = lam := Real.coe_toNNReal lam hlam.le
  simp only [div_eq_mul_inv]
  rw [integral_sub ((memLp_one_iff_integrable.mp
        (memLp_natCast_bellMeasure lam.toNNReal 1)).mul_const lam⁻¹)
      (integrable_const _),
    integral_mul_const, integral_natCast_bellMeasure, integral_const, hcoe]
  simp only [probReal_univ, one_smul]
  have hne : lam ≠ 0 := hlam.ne'
  field_simp

private lemma hasFDerivAt_linearBellIntensity11_one (x : ℕ → ℕ) (lam₀ : ℝ) (θ : Fin 3 → ℝ) :
    HasFDerivAt (fun η ↦ linearBellIntensity11 x lam₀ η 1)
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3) +
        (x 0 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3) +
        lam₀ • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)) θ := by
  have h0 : HasFDerivAt (fun η : Fin 3 → ℝ ↦ η 0)
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)) θ := hasFDerivAt_apply 0 θ
  have h1 : HasFDerivAt (fun η : Fin 3 → ℝ ↦ η 1 * (x 0 : ℝ))
      ((x 0 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)) θ := by
    convert (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) θ).mul_const (x 0 : ℝ) using 1
  have h2 : HasFDerivAt (fun η : Fin 3 → ℝ ↦ η 2 * lam₀)
      (lam₀ • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)) θ := by
    convert (hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) θ).mul_const lam₀ using 1
  convert (h0.add h1).add h2 using 1
  ext η
  simp [linearBellIntensity11_succ, linearBellIntensity11_zero]

/-- Disproof of the printed first-derivative formula `(x_t / λ_t - λ_t e^{λ_t}) ∂λ_t/∂θ` on linear
BELL-INGARCH(1,1) simulation scenario `(A1)` (`θ = (0.6, 0.06, 0.10)`, `λ_0 = 0.6 > 0`, satisfying
`α_0 > 0`, `α_1 > 0`, `β_1 > 0`, `α_1 + β_1 < 1`) at `t = 1` for every count trajectory
`x : ℕ → ℕ`. -/
theorem not_hasFDerivAt_bellLogLikTerm_printedScore_scenarioA1 (x : ℕ → ℕ) :
    let θ : Fin 3 → ℝ := ![3 / 5, 3 / 50, 1 / 10]
    let lam₀ : ℝ := 3 / 5
    let lam₁ : (Fin 3 → ℝ) → ℝ := fun η ↦ linearBellIntensity11 x lam₀ η 1
    0 < θ 0 ∧ 0 < θ 1 ∧ 0 < θ 2 ∧ θ 1 + θ 2 < 1 ∧ 0 < lam₀ ∧
      ¬ HasFDerivAt (fun η ↦ bellLogLikTerm (x 1) (lam₁ η))
          (((x 1 : ℝ) / lam₁ θ - lam₁ θ * Real.exp (lam₁ θ)) • fderiv ℝ lam₁ θ) θ := by
  intro θ lam₀ lam₁
  have hθ0 : θ 0 = 3 / 5 := rfl
  have hθ1 : θ 1 = 3 / 50 := rfl
  have hθ2 : θ 2 = 1 / 10 := rfl
  refine ⟨by norm_num [hθ0], by norm_num [hθ1], by norm_num [hθ2], by norm_num [hθ1, hθ2],
    by norm_num [lam₀], fun hbad ↦ ?_⟩
  have hlam1_eq : lam₁ θ = (33 + 3 * (x 0 : ℝ)) / 50 := by
    simp only [lam₁, linearBellIntensity11_succ, linearBellIntensity11_zero, hθ0, hθ1, hθ2, lam₀]
    ring
  have hpos1 : 0 < lam₁ θ := by rw [hlam1_eq]; positivity
  have hne_one : lam₁ θ ≠ 1 := by
    rw [hlam1_eq]
    intro h1
    have hnat : 33 + 3 * x 0 = 50 := by exact_mod_cast (by linarith : (33 : ℝ) + 3 * (x 0 : ℝ) = 50)
    omega
  have hd_lam₁ := hasFDerivAt_linearBellIntensity11_one x lam₀ θ
  have hfderiv_e0 : fderiv ℝ lam₁ θ (Pi.single 0 1) = 1 := by rw [hd_lam₁.fderiv]; simp
  have htrue : HasFDerivAt (fun η ↦ bellLogLikTerm (x 1) (lam₁ η))
      (bellScoreCoeff (x 1) (lam₁ θ) • fderiv ℝ lam₁ θ) θ :=
    hasFDerivAt_bellLogLikTerm (x 1) hd_lam₁.differentiableAt.hasFDerivAt hpos1
  have heval := DFunLike.congr_fun (htrue.unique hbad) (Pi.single 0 1)
  simp only [smul_apply, hfderiv_e0, smul_eq_mul, mul_one, bellScoreCoeff_def] at heval
  have hexp_pos : 0 < Real.exp (lam₁ θ) := Real.exp_pos _
  rcases mul_eq_zero.mp (by linarith : (1 - lam₁ θ) * Real.exp (lam₁ θ) = 0) with hsub | hexp0
  · exact hne_one (by linarith)
  · exact hexp_pos.ne' hexp0

/-- Disproof of the printed second-derivative matrix formula
`(-x_t / λ_t^2 - e^{λ_t} - λ_t^2 e^{λ_t}) (∇λ_t)(∇λ_t)^T + (x_t / λ_t - λ_t e^{λ_t}) ∇²λ_t` on
linear BELL-INGARCH(1,1) simulation scenario `(A1)` (`θ = (0.6, 0.06, 0.10)`, `λ_0 = 0.6 > 0`) at
`t = 1` for every count trajectory `x : ℕ → ℕ`. -/
theorem bellHessianMatrixTerm_ne_printedHessian_scenarioA1 (x : ℕ → ℕ) :
    let θ : Fin 3 → ℝ := ![3 / 5, 3 / 50, 1 / 10]
    let lam₀ : ℝ := 3 / 5
    let lam₁ : (Fin 3 → ℝ) → ℝ := fun η ↦ linearBellIntensity11 x lam₀ η 1
    let gradLam₁ : Fin 3 → ℝ := fun i ↦ fderiv ℝ lam₁ θ (Pi.single i 1)
    let hessLam₁ : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ lam₁) θ (Pi.single i 1) (Pi.single j 1)
    0 < θ 0 ∧ 0 < θ 1 ∧ 0 < θ 2 ∧ θ 1 + θ 2 < 1 ∧ 0 < lam₀ ∧
      bellHessianMatrixTerm (x 1) lam₁ θ ≠
        (-(x 1 : ℝ) / lam₁ θ ^ 2 - Real.exp (lam₁ θ) - lam₁ θ ^ 2 * Real.exp (lam₁ θ)) •
            Matrix.vecMulVec gradLam₁ gradLam₁ +
          ((x 1 : ℝ) / lam₁ θ - lam₁ θ * Real.exp (lam₁ θ)) • hessLam₁ := by
  intro θ lam₀ lam₁ gradLam₁ hessLam₁
  have hθ0 : θ 0 = 3 / 5 := rfl
  have hθ1 : θ 1 = 3 / 50 := rfl
  have hθ2 : θ 2 = 1 / 10 := rfl
  refine ⟨by norm_num [hθ0], by norm_num [hθ1], by norm_num [hθ2], by norm_num [hθ1, hθ2],
    by norm_num [lam₀], fun hmat ↦ ?_⟩
  have hpos1 : 0 < lam₁ θ :=
    linearBellIntensity11_pos (by norm_num [lam₀]) (by norm_num [hθ0]) (by norm_num [hθ1])
      (by norm_num [hθ2]) 1
  have hc2 : ContDiffAt ℝ 2 lam₁ θ :=
    (contDiff_linearBellIntensity11 x lam₀ 1).contDiffAt.of_le (by simp)
  have hfderiv_const : fderiv ℝ lam₁ = fun _ ↦
      ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3) +
        (x 0 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3) +
        lam₀ • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3) :=
    funext fun η ↦ (hasFDerivAt_linearBellIntensity11_one x lam₀ η).fderiv
  have hfderiv_e0 : gradLam₁ 0 = 1 := by simp [gradLam₁, hfderiv_const]
  have hhess00 : hessLam₁ 0 0 = 0 := by simp [hessLam₁, hfderiv_const]
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) hmat
  rw [bellHessianMatrixTerm_eq (x 1) hc2 hpos1] at h00
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    gradLam₁, hessLam₁] at h00
  change bellHessianCoeff (x 1) (lam₁ θ) * (gradLam₁ 0 * gradLam₁ 0) +
      bellScoreCoeff (x 1) (lam₁ θ) * hessLam₁ 0 0 =
    (-(x 1 : ℝ) / lam₁ θ ^ 2 - Real.exp (lam₁ θ) - lam₁ θ ^ 2 * Real.exp (lam₁ θ)) *
        (gradLam₁ 0 * gradLam₁ 0) +
      ((x 1 : ℝ) / lam₁ θ - lam₁ θ * Real.exp (lam₁ θ)) * hessLam₁ 0 0 at h00
  rw [hfderiv_e0, hhess00, bellHessianCoeff_def] at h00
  have hextra_pos : 0 < lam₁ θ ^ 2 * Real.exp (lam₁ θ) := by positivity
  linarith

/-! ### 3. Simulation metrics, information criteria, and Pearson residuals -/

/-- Mean absolute deviation of estimates `MADE = (∑ i, |est i - truth i|) / n`. -/
def made {n : ℕ} (est truth : Fin n → ℝ) : ℝ := (∑ i, |est i - truth i|) / (n : ℝ)

/-- Defining equation for `made`. -/
theorem made_def {n : ℕ} (est truth : Fin n → ℝ) :
    made est truth = (∑ i, |est i - truth i|) / (n : ℝ) := by
  rfl

/-- `made est truth` is always nonnegative. -/
theorem made_nonneg {n : ℕ} (est truth : Fin n → ℝ) : 0 ≤ made est truth := by
  rw [made_def]; exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg n)

@[simp]
theorem made_self {n : ℕ} (est : Fin n → ℝ) : made est est = 0 := by simp [made_def]

/-- Symmetry of `made`. -/
theorem made_comm {n : ℕ} (est truth : Fin n → ℝ) : made est truth = made truth est := by
  simp only [made_def, abs_sub_comm]

/-- Mean squared error `MSE = (∑ i, (est i - truth i) ^ 2) / n`. -/
def mse {n : ℕ} (est truth : Fin n → ℝ) : ℝ := (∑ i, (est i - truth i) ^ 2) / (n : ℝ)

/-- Defining equation for `mse`. -/
theorem mse_def {n : ℕ} (est truth : Fin n → ℝ) :
    mse est truth = (∑ i, (est i - truth i) ^ 2) / (n : ℝ) := by
  rfl

/-- `mse est truth` is always nonnegative. -/
theorem mse_nonneg {n : ℕ} (est truth : Fin n → ℝ) : 0 ≤ mse est truth := by
  rw [mse_def]; exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg n)

@[simp]
theorem mse_self {n : ℕ} (est : Fin n → ℝ) : mse est est = 0 := by simp [mse_def]

/-- Symmetry of `mse`. -/
theorem mse_comm {n : ℕ} (est truth : Fin n → ℝ) : mse est truth = mse truth est := by
  simp only [mse_def]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Cauchy–Schwarz / Jensen comparison between `made` and `mse`: for `0 < n`,
`made est truth ^ 2 ≤ mse est truth`. -/
theorem made_sq_le_mse {n : ℕ} (hn : 0 < n) (est truth : Fin n → ℝ) :
    made est truth ^ 2 ≤ mse est truth := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [made_def, mse_def, div_pow, div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]
  have hcs : (∑ i : Fin n, |est i - truth i|) ^ 2 ≤
      ((Finset.univ : Finset (Fin n)).card : ℝ) * ∑ i : Fin n, |est i - truth i| ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at hcs
  calc
    (∑ i : Fin n, |est i - truth i|) ^ 2 * (n : ℝ)
      ≤ ((n : ℝ) * ∑ i : Fin n, (est i - truth i) ^ 2) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hcs hn_pos.le
    _ = (∑ i : Fin n, (est i - truth i) ^ 2) * (n : ℝ) ^ 2 := by ring

/-- Akaike Information Criterion `AIC = 2 * k - 2 * logL` for parameter count `k` and maximized
log-likelihood `logL`. -/
def aic (k : ℕ) (logL : ℝ) : ℝ := 2 * (k : ℝ) - 2 * logL

/-- Defining equation for `aic`. -/
theorem aic_def (k : ℕ) (logL : ℝ) : aic k logL = 2 * (k : ℝ) - 2 * logL := by
  rfl

@[simp, grind =]
theorem aic_zero_left (logL : ℝ) : aic 0 logL = -2 * logL := by simp [aic_def]

/-- Model-comparison dominance for `aic`: if a candidate model uses no more parameters (`k₁ ≤ k₂`)
and achieves a strictly higher log-likelihood (`logL₂ < logL₁`), then it achieves a strictly
smaller AIC (`aic k₁ logL₁ < aic k₂ logL₂`). -/
theorem aic_lt_aic_of_le_of_lt {k₁ k₂ : ℕ} {logL₁ logL₂ : ℝ} (hk : k₁ ≤ k₂)
    (hL : logL₂ < logL₁) :
    aic k₁ logL₁ < aic k₂ logL₂ := by
  have hk' : (k₁ : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr hk
  rw [aic_def, aic_def]
  linarith

/-- Bayesian Information Criterion `BIC = k * log n - 2 * logL` for parameter count `k`, sample size
`n`, and maximized log-likelihood `logL`. -/
def bic (k n : ℕ) (logL : ℝ) : ℝ := (k : ℝ) * Real.log (n : ℝ) - 2 * logL

/-- Defining equation for `bic`. -/
theorem bic_def (k n : ℕ) (logL : ℝ) : bic k n logL = (k : ℝ) * Real.log (n : ℝ) - 2 * logL := by
  rfl

@[simp, grind =]
theorem bic_zero_left (n : ℕ) (logL : ℝ) : bic 0 n logL = -2 * logL := by simp [bic_def]

/-- Model-comparison dominance for `bic`: for sample size `1 ≤ n`, if a candidate model uses no
more parameters (`k₁ ≤ k₂`) and achieves a strictly higher log-likelihood (`logL₂ < logL₁`), then
it achieves a strictly smaller BIC (`bic k₁ n logL₁ < bic k₂ n logL₂`). -/
theorem bic_lt_bic_of_le_of_lt {k₁ k₂ n : ℕ} {logL₁ logL₂ : ℝ} (hn : 1 ≤ n) (hk : k₁ ≤ k₂)
    (hL : logL₂ < logL₁) :
    bic k₁ n logL₁ < bic k₂ n logL₂ := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn'
  have hk' : (k₁ : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr hk
  have hmul : (k₁ : ℝ) * Real.log (n : ℝ) ≤ (k₂ : ℝ) * Real.log (n : ℝ) :=
    mul_le_mul_of_nonneg_right hk' hlog
  rw [bic_def, bic_def]
  linarith

/-- Penalty difference between `bic` and `aic`: `bic k n logL - aic k logL = k * (log n - 2)`. -/
theorem bic_sub_aic (k n : ℕ) (logL : ℝ) :
    bic k n logL - aic k logL = (k : ℝ) * (Real.log (n : ℝ) - 2) := by rw [bic_def, aic_def]; ring

private lemma two_lt_log_eight : (2 : ℝ) < Real.log 8 := by
  rw [Real.lt_log_iff_exp_lt (by positivity)]
  have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hexp1_nonneg : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith

/-- For every sample size `8 ≤ n`, `aic k logL ≤ bic k n logL` (`2 * k ≤ k * log n`). -/
theorem aic_le_bic_of_eight_le {k n : ℕ} (hn : 8 ≤ n) (logL : ℝ) :
    aic k logL ≤ bic k n logL := by
  have h8n : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : (2 : ℝ) ≤ Real.log (n : ℝ) :=
    two_lt_log_eight.le.trans (Real.log_le_log (by positivity) h8n)
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  rw [aic_def, bic_def]
  nlinarith

/-- For `0 < k` and `8 ≤ n`, `bic` imposes a strictly larger complexity penalty than `aic`:
`aic k logL < bic k n logL`. -/
theorem aic_lt_bic_of_eight_le {k n : ℕ} (hk : 0 < k) (hn : 8 ≤ n) (logL : ℝ) :
    aic k logL < bic k n logL := by
  have h8n : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : (2 : ℝ) < Real.log (n : ℝ) :=
    two_lt_log_eight.trans_le (Real.log_le_log (by positivity) h8n)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [aic_def, bic_def]
  nlinarith

/-- Sharpness of the threshold `8 ≤ n`: at `n = 7` with `0 < k`, `bic k 7 logL < aic k logL`
because `7 < e ^ 2`. -/
theorem bic_lt_aic_of_seven {k : ℕ} (hk : 0 < k) (logL : ℝ) :
    bic k 7 logL < aic k logL := by
  have hlog7 : Real.log (7 : ℝ) < 2 := by
    rw [Real.log_lt_iff_lt_exp (by positivity)]
    have hexp1 : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
    have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [bic_def, aic_def]
  norm_num at hlog7 ⊢
  nlinarith

/-- Standardized Pearson residual `(x - lam * exp lam) / √(lam * (1 + lam) * exp lam)` of a Bell
observation `x : ℕ` at intensity `lam : ℝ`. -/
def pearsonResidualVal (x : ℕ) (lam : ℝ) : ℝ :=
  ((x : ℝ) - lam * Real.exp lam) / Real.sqrt (lam * (1 + lam) * Real.exp lam)

/-- Defining equation for `pearsonResidualVal`. -/
theorem pearsonResidualVal_def (x : ℕ) (lam : ℝ) :
    pearsonResidualVal x lam =
      ((x : ℝ) - lam * Real.exp lam) / Real.sqrt (lam * (1 + lam) * Real.exp lam) := by
  rfl

/-- For `0 < lam`, the Pearson residual `x ↦ pearsonResidualVal x lam` has zero expectation under
`bellMeasure lam.toNNReal`. -/
theorem integral_pearsonResidualVal_bellMeasure {lam : ℝ} (hlam : 0 < lam) :
    ∫ x : ℕ, pearsonResidualVal x lam ∂bellMeasure lam.toNNReal = 0 := by
  have hcoe : ((lam.toNNReal : ℝ≥0) : ℝ) = lam := Real.coe_toNNReal lam hlam.le
  simp only [pearsonResidualVal_def, div_eq_mul_inv]
  rw [integral_mul_const,
    integral_sub (memLp_one_iff_integrable.mp (memLp_natCast_bellMeasure lam.toNNReal 1))
      (integrable_const _),
    integral_natCast_bellMeasure, integral_const, hcoe]
  simp

/-- For `0 < lam`, the Pearson residual `x ↦ pearsonResidualVal x lam` has unit variance under
`bellMeasure lam.toNNReal`. -/
theorem variance_pearsonResidualVal_bellMeasure {lam : ℝ} (hlam : 0 < lam) :
    variance (fun x : ℕ ↦ pearsonResidualVal x lam) (bellMeasure lam.toNNReal) = 1 := by
  have hcoe : ((lam.toNNReal : ℝ≥0) : ℝ) = lam := Real.coe_toNNReal lam hlam.le
  set v : ℝ := lam * (1 + lam) * Real.exp lam
  have hv_pos : 0 < v := by positivity
  have hcongr : (fun x : ℕ ↦ pearsonResidualVal x lam) =
      fun x : ℕ ↦ (Real.sqrt v)⁻¹ * ((x : ℝ) - lam * Real.exp lam) := by
    ext x
    rw [pearsonResidualVal_def, div_eq_mul_inv, mul_comm]
  rw [hcongr, variance_const_mul, variance_sub_const (by fun_prop),
    variance_natCast_bellMeasure, hcoe, inv_pow, Real.sq_sqrt hv_pos.le]
  exact inv_mul_cancel₀ hv_pos.ne'

/-- Filtered Pearson residual process `e_t(w) = pearsonResidualVal (X t w) (lam t w)` of a
conditional Bell time series `(X, lam)`. -/
def condPearsonResidual {Ω : Type*} (lam : ℤ → Ω → ℝ≥0) (X : ℤ → Ω → ℕ) (t : ℤ) (w : Ω) : ℝ :=
  pearsonResidualVal (X t w) (lam t w : ℝ)

/-- Defining equation for `condPearsonResidual`. -/
theorem condPearsonResidual_def {Ω : Type*} (lam : ℤ → Ω → ℝ≥0) (X : ℤ → Ω → ℕ) (t : ℤ)
    (w : Ω) :
    condPearsonResidual lam X t w = pearsonResidualVal (X t w) (lam t w : ℝ) := by
  rfl

section FilteredPearsonResiduals

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
variable {ℱ : Filtration ℤ mΩ} {X : ℤ → Ω → ℕ} {lam : ℤ → Ω → ℝ≥0} {μ : Measure[mΩ] Ω}

private lemma condPearsonResidual_eq_inv_sqrt_mul (lam : ℤ → Ω → ℝ≥0) (X : ℤ → Ω → ℕ) (t : ℤ)
    (w : Ω) :
    condPearsonResidual lam X t w =
      (Real.sqrt (condVarBell lam t w))⁻¹ * ((X t w : ℝ) - condMeanBell lam t w) := by
  rw [condPearsonResidual_def, pearsonResidualVal_def, condMeanBell_apply, condVarBell_apply,
    div_eq_mul_inv, mul_comm]

private lemma inv_sqrt_condVarBell_le_of_le {c : ℝ≥0} (hc : 0 < c) {θ : ℝ≥0} (hθ : c ≤ θ) :
    |(Real.sqrt ((θ : ℝ) * (1 + (θ : ℝ)) * Real.exp (θ : ℝ)))⁻¹| ≤
      (Real.sqrt ((c : ℝ) * (1 + (c : ℝ)) * Real.exp (c : ℝ)))⁻¹ := by
  have hc_real : 0 < (c : ℝ) := NNReal.coe_pos.mpr hc
  have hθ_ge : (c : ℝ) ≤ (θ : ℝ) := NNReal.coe_le_coe.mpr hθ
  have hvc_pos : 0 < (c : ℝ) * (1 + (c : ℝ)) * Real.exp (c : ℝ) := by positivity
  have hv_le : (c : ℝ) * (1 + (c : ℝ)) * Real.exp (c : ℝ) ≤
      (θ : ℝ) * (1 + (θ : ℝ)) * Real.exp (θ : ℝ) := by
    have h1 : (c : ℝ) * (1 + (c : ℝ)) ≤ (θ : ℝ) * (1 + (θ : ℝ)) := by nlinarith
    exact mul_le_mul h1 (Real.exp_le_exp.mpr hθ_ge) (Real.exp_pos _).le (by positivity)
  rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  exact inv_anti₀ (Real.sqrt_pos.mpr hvc_pos) (Real.sqrt_le_sqrt hv_le)

private lemma memLp_condPearsonResidual_of_le (h : IsCondBell ℱ X lam μ)
    {t : ℤ} {c : ℝ≥0} (hc : 0 < c) (hlam_ge : ∀ᵐ w ∂μ, c ≤ lam t w)
    (hX : MemLp (fun w ↦ (X t w : ℝ)) 2 μ) (hZ : MemLp (condMeanBell lam t) 2 μ) :
    MemLp (condPearsonResidual lam X t) 2 μ := by
  have hscale_sm : StronglyMeasurable[mΩ] (fun w ↦ (Real.sqrt (condVarBell lam t w))⁻¹) :=
    ((Real.continuous_sqrt.comp_stronglyMeasurable
      ((h.stronglyMeasurable_condVarBell t).mono (ℱ.le (t - 1)))).measurable.inv).stronglyMeasurable
  have he_sm : StronglyMeasurable[mΩ] (condPearsonResidual lam X t) := by
    rw [show condPearsonResidual lam X t =
        (fun w ↦ (Real.sqrt (condVarBell lam t w))⁻¹) *
          ((fun w ↦ (X t w : ℝ)) - condMeanBell lam t) from
      funext (condPearsonResidual_eq_inv_sqrt_mul lam X t)]
    exact hscale_sm.mul (((Measurable.of_discrete.comp (h.measurable_X t)).stronglyMeasurable).sub
      ((h.stronglyMeasurable_condMeanBell t).mono (ℱ.le (t - 1))))
  refine (((hX.sub hZ).norm.const_mul
      (Real.sqrt ((c : ℝ) * (1 + (c : ℝ)) * Real.exp (c : ℝ)))⁻¹)).mono'
    he_sm.aestronglyMeasurable ?_
  filter_upwards [hlam_ge] with w hw
  rw [condPearsonResidual_eq_inv_sqrt_mul, norm_mul, Real.norm_eq_abs, condVarBell_apply]
  exact mul_le_mul_of_nonneg_right (inv_sqrt_condVarBell_le_of_le hc hw) (norm_nonneg _)

/-- Martingale-difference property of Pearson residuals under `IsCondBell`: when `lam t ≥ c > 0`
almost surely and `X t ∈ L¹(μ)`, `E[e_t | ℱ_{t-1}] = 0` almost surely. -/
theorem IsCondBell.condExp_condPearsonResidual (h : IsCondBell ℱ X lam μ) [IsFiniteMeasure μ]
    {t : ℤ} {c : ℝ≥0} (hc : 0 < c) (hlam_ge : ∀ᵐ w ∂μ, c ≤ lam t w)
    (hX : Integrable (fun w ↦ (X t w : ℝ)) μ) :
    μ[condPearsonResidual lam X t | ℱ (t - 1)] =ᵐ[μ] 0 := by
  have hZ : Integrable (condMeanBell lam t) μ := (h.integrable_natCast_iff t).mp hX
  have hscale_sm : StronglyMeasurable[ℱ (t - 1)]
      (fun w ↦ (Real.sqrt (condVarBell lam t w))⁻¹) :=
    ((Real.continuous_sqrt.comp_stronglyMeasurable
      (h.stronglyMeasurable_condVarBell t)).measurable.inv).stronglyMeasurable
  have hdiff_int : Integrable ((fun w ↦ (X t w : ℝ)) - condMeanBell lam t) μ := hX.sub hZ
  have heq : condPearsonResidual lam X t =
      (fun w ↦ (Real.sqrt (condVarBell lam t w))⁻¹) *
        ((fun w ↦ (X t w : ℝ)) - condMeanBell lam t) :=
    funext (condPearsonResidual_eq_inv_sqrt_mul lam X t)
  have hprod_int : Integrable (condPearsonResidual lam X t) μ := by
    refine Integrable.mono'
      (hdiff_int.norm.const_mul (Real.sqrt ((c : ℝ) * (1 + (c : ℝ)) * Real.exp (c : ℝ)))⁻¹)
      (by
        rw [heq]
        exact ((hscale_sm.mono (ℱ.le (t - 1))).mul
          (((Measurable.of_discrete.comp (h.measurable_X t)).stronglyMeasurable).sub
            ((h.stronglyMeasurable_condMeanBell t).mono (ℱ.le (t - 1))))).aestronglyMeasurable)
      ?_
    filter_upwards [hlam_ge] with w hw
    rw [condPearsonResidual_eq_inv_sqrt_mul, norm_mul, Real.norm_eq_abs, condVarBell_apply,
      Pi.sub_apply]
    exact mul_le_mul_of_nonneg_right (inv_sqrt_condVarBell_le_of_le hc hw) (norm_nonneg _)
  rw [heq]
  have hpull := condExp_mul_of_stronglyMeasurable_left hscale_sm (heq ▸ hprod_int) hdiff_int
  have hsub := condExp_sub hX hZ (ℱ (t - 1))
  have hZ_ce : μ[condMeanBell lam t | ℱ (t - 1)] = condMeanBell lam t :=
    condExp_of_stronglyMeasurable (ℱ.le (t - 1)) (h.stronglyMeasurable_condMeanBell t) hZ
  filter_upwards [hpull, hsub, h.condExp_natCast_eq hX] with w hw_pull hw_sub hw_ce
  simp only [Pi.mul_apply, Pi.zero_apply] at hw_pull ⊢
  rw [hw_pull, hw_sub, Pi.sub_apply, hZ_ce, hw_ce, sub_self, mul_zero]

/-- Unconditional zero-mean property of Pearson residuals under `IsCondBell`. -/
theorem IsCondBell.integral_condPearsonResidual (h : IsCondBell ℱ X lam μ) [IsFiniteMeasure μ]
    {t : ℤ} {c : ℝ≥0} (hc : 0 < c) (hlam_ge : ∀ᵐ w ∂μ, c ≤ lam t w)
    (hX : Integrable (fun w ↦ (X t w : ℝ)) μ) :
    ∫ w, condPearsonResidual lam X t w ∂μ = 0 := by
  rw [← integral_condExp (ℱ.le (t - 1)),
    integral_congr_ae (h.condExp_condPearsonResidual hc hlam_ge hX)]
  simp

/-- Uncorrelatedness of Pearson residuals across distinct time indices `s < t` under `IsCondBell`:
`cov[e_t, e_s; μ] = 0`. -/
theorem IsCondBell.cov_condPearsonResidual_of_lt (h : IsCondBell ℱ X lam μ)
    [IsProbabilityMeasure μ] {s t : ℤ} (hst : s < t)
    {c : ℝ≥0} (hc : 0 < c)
    (hlam_t : ∀ᵐ w ∂μ, c ≤ lam t w) (hlam_s : ∀ᵐ w ∂μ, c ≤ lam s w)
    (hX_t : MemLp (fun w ↦ (X t w : ℝ)) 2 μ) (hZ_t : MemLp (condMeanBell lam t) 2 μ)
    (hX_s : MemLp (fun w ↦ (X s w : ℝ)) 2 μ) (hZ_s : MemLp (condMeanBell lam s) 2 μ) :
    cov[condPearsonResidual lam X t, condPearsonResidual lam X s; μ] = 0 := by
  have he_t := memLp_condPearsonResidual_of_le h hc hlam_t hX_t hZ_t
  have he_s := memLp_condPearsonResidual_of_le h hc hlam_s hX_s hZ_s
  have hst1 : s - 1 ≤ t - 1 := by omega
  have hst0 : s ≤ t - 1 := by omega
  have hs_meas : StronglyMeasurable[ℱ (t - 1)] (condPearsonResidual lam X s) := by
    have h1 : StronglyMeasurable[ℱ (t - 1)] (fun w ↦ (Real.sqrt (condVarBell lam s w))⁻¹) := by
      have hv := (h.stronglyMeasurable_condVarBell s).mono (ℱ.mono hst1)
      exact ((Real.continuous_sqrt.comp_stronglyMeasurable hv).measurable.inv).stronglyMeasurable
    have h2 : StronglyMeasurable[ℱ (t - 1)] (fun w ↦ (X s w : ℝ)) :=
      ((Measurable.of_discrete.comp (h.adapted s)).stronglyMeasurable).mono (ℱ.mono hst0)
    have h3 : StronglyMeasurable[ℱ (t - 1)] (condMeanBell lam s) :=
      (h.stronglyMeasurable_condMeanBell s).mono (ℱ.mono hst1)
    rw [show condPearsonResidual lam X s =
        (fun w ↦ (Real.sqrt (condVarBell lam s w))⁻¹) *
          ((fun w ↦ (X s w : ℝ)) - condMeanBell lam s) from
      funext (condPearsonResidual_eq_inv_sqrt_mul lam X s)]
    exact h1.mul (h2.sub h3)
  rw [covariance_eq_sub he_t he_s,
    h.integral_condPearsonResidual hc hlam_t (hX_t.integrable one_le_two), zero_mul, sub_zero]
  have hcomm : ∫ w, (condPearsonResidual lam X t * condPearsonResidual lam X s) w ∂μ =
      ∫ w, (condPearsonResidual lam X s * condPearsonResidual lam X t) w ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  rw [hcomm, ← integral_condExp (ℱ.le (t - 1))]
  have hpull := condExp_mul_of_stronglyMeasurable_left hs_meas
    (he_s.integrable_mul he_t) (he_t.integrable one_le_two)
  rw [integral_congr_ae hpull]
  have hzero : ∫ w, (condPearsonResidual lam X s *
      μ[condPearsonResidual lam X t | ℱ (t - 1)]) w ∂μ = ∫ _ : Ω, (0 : ℝ) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [h.condExp_condPearsonResidual hc hlam_t (hX_t.integrable one_le_two)] with w hw
    simp [Pi.mul_apply, hw]
  rw [hzero, integral_zero]

end FilteredPearsonResiduals

end Papers.arxiv_2311_11352
