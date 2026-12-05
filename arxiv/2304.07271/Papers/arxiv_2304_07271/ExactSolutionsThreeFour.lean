module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassil M. Vassilev, "Exact solutions to a
   family of complex Ginzburg-Landau equations with cubic-quintic nonlinearity",
   arXiv:2304.07271 (v1), https://arxiv.org/abs/2304.07271v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.Analysis.SpecialFunctions.LambertW
public import «Papers».arxiv_2304_07271.Equations
public import «Papers».arxiv_2304_07271.LambertSolutions
public import «Papers».arxiv_2304_07271.ExactSolutionsOneTwo

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Lambert $W$-Kink Solutions: Propositions 3 and 4, Figure 1 Benchmark, and Notes

This module formalizes Propositions 3 and 4 of Section 4 of `arXiv:2304.07271v1`, the concrete
kink-like benchmark solutions illustrated in Figure 1 ($b = \pm 1$, $\alpha = \beta = \tau_R = 1$,
$\xi_0 = \phi_0 = 0$), and explicit counterexamples verifying the three typographical discrepancies
in the source preprint.

## Main declarations

* `Papers.arxiv_2304_07271.prop3C`, `Papers.arxiv_2304_07271.prop3Lam`,
  `Papers.arxiv_2304_07271.prop3Eps`, `Papers.arxiv_2304_07271.prop3Gamma`,
  `Papers.arxiv_2304_07271.prop3Delta`, `Papers.arxiv_2304_07271.prop3Rho`,
  `Papers.arxiv_2304_07271.prop3Phi`: parameter family and exact Lambert $W$-kink solution for
  Proposition 3 ($b = 0$).
* `Papers.arxiv_2304_07271.prop3Rho_eq_generalKinkRho`,
  `Papers.arxiv_2304_07271.prop3Phi_eq_generalKinkPhi`,
  `Papers.arxiv_2304_07271.isCubicCompatibilityParams_prop3`,
  `Papers.arxiv_2304_07271.isReducedAmplitudeODE_of_prop3`,
  `Papers.arxiv_2304_07271.isReducedAmplitudeODE_prop3Rho`,
  `Papers.arxiv_2304_07271.isPhaseConstraint_prop3Phi`,
  `Papers.arxiv_2304_07271.isCCQGLESolution_prop3U`,
  `Papers.arxiv_2304_07271.prop3_nonvacuity`: Appendix bridge, compatibility, phase constraint,
  global PDE solution, and non-vacuity witness for Proposition 3.
* `Papers.arxiv_2304_07271.prop4C`, `Papers.arxiv_2304_07271.prop4Lam`,
  `Papers.arxiv_2304_07271.prop4Eps`, `Papers.arxiv_2304_07271.prop4Gamma`,
  `Papers.arxiv_2304_07271.prop4Delta`, `Papers.arxiv_2304_07271.prop4Rho`,
  `Papers.arxiv_2304_07271.prop4Phi`: parameter family and exact Lambert $W$-kink solution for
  Proposition 4 ($a = 0$).
* `Papers.arxiv_2304_07271.prop4Rho_eq_generalKinkRho`,
  `Papers.arxiv_2304_07271.prop4Phi_eq_generalKinkPhi`,
  `Papers.arxiv_2304_07271.isCubicCompatibilityParams_prop4`,
  `Papers.arxiv_2304_07271.isReducedAmplitudeODE_of_prop4`,
  `Papers.arxiv_2304_07271.isReducedAmplitudeODE_prop4Rho`,
  `Papers.arxiv_2304_07271.isPhaseConstraint_prop4Phi`,
  `Papers.arxiv_2304_07271.isCCQGLESolution_prop4U`,
  `Papers.arxiv_2304_07271.prop4_nonvacuity`: Appendix bridge, compatibility, phase constraint,
  global PDE solution, and non-vacuity witness for Proposition 4.
* `Papers.arxiv_2304_07271.fig1_isCCQGLESolution_pos_one`,
  `Papers.arxiv_2304_07271.fig1_isCCQGLESolution_neg_one`,
  `Papers.arxiv_2304_07271.fig1_prop4Rho_zero_ne_zero`,
  `Papers.arxiv_2304_07271.fig1_prop4Rho_neg_one_eq_neg`,
  `Papers.arxiv_2304_07271.fig1_prop4Phi_neg_one_eq`,
  `Papers.arxiv_2304_07271.fig1_prop4Rho_pos_one_bounds`,
  `Papers.arxiv_2304_07271.fig1_prop4Rho_pos_one_strictAnti`,
  `Papers.arxiv_2304_07271.fig1_prop4Rho_neg_one_strictMono`,
  `Papers.arxiv_2304_07271.fig1_prop4Phi_strictMono`,
  `Papers.arxiv_2304_07271.fig1_prop4Rho_tendsto_atTop`,
  `Papers.arxiv_2304_07271.fig1_prop4Rho_tendsto_atBot`,
  `Papers.arxiv_2304_07271.fig1_prop4Rho_neg_one_tendsto_atTop`,
  `Papers.arxiv_2304_07271.fig1_prop4Rho_neg_one_tendsto_atBot`,
  `Papers.arxiv_2304_07271.fig1_prop4Phi_tendsto_atTop`,
  `Papers.arxiv_2304_07271.fig1_prop4Phi_tendsto_atBot`: non-vacuous Figure 1 benchmark solutions,
  symmetry properties, strict monotonicity, and asymptotic limits.
* `Papers.arxiv_2304_07271.erratum_prop2_printed_eps_counterexample`,
  `Papers.arxiv_2304_07271.erratum_prop3_printed_eps_counterexample`,
  `Papers.arxiv_2304_07271.erratum_appendix_int_counterexample`,
  `Papers.arxiv_2304_07271.erratum_appendix_int_counterexample_const`: verified counterexamples
  for the three typographical discrepancies in `arXiv:2304.07271v1`.

## Source correspondence

* `VMVassilev_arXiv_article-2023.tex` (`arXiv:2304.07271v1`):
  - Section 4, Proposition 3 (Eqs. (20)–(23)).
  - Section 4, Proposition 4 (Eqs. (24)–(27)) and Figure 1.
  - Section 4 (Eqs. (17), (21)) and Appendix (Eq. (A8)): typographical discrepancy counterexamples.

## Formalization notes

* Section 4, Proposition 3, Eq. (21): the printed formula for $\varepsilon$ contains a repeated
  factor $a^2$ in place of $\alpha^2$; `prop3Eps` uses the factor $\alpha^2$.
-/

public section

namespace Papers.arxiv_2304_07271

private lemma denom_ne_zero_three_four (α : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    α ^ 2 + 4 * β ^ 2 ≠ 0 := by
  have h1 : 0 ≤ α ^ 2 := sq_nonneg α
  have h2 : 0 < 4 * β ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hβ)
  linarith

/-! ### Proposition 3 ($b = 0$) -/

/-- Cubic constraint coefficient $c = -\frac{4\tau_R\alpha}{5(\alpha^2 + 4\beta^2)}$ in
Proposition 3. -/
@[expose] noncomputable def prop3C (τ_R α β : ℝ) : ℝ :=
  -4 * τ_R * α / (5 * (α ^ 2 + 4 * β ^ 2))

/-- Quintic dispersion parameter $\lambda$ in Proposition 3. -/
@[expose] noncomputable def prop3Lam (τ_R α β : ℝ) : ℝ :=
  2 * τ_R ^ 2 * α * (8 * α ^ 2 + 25 * β ^ 2) / (25 * (α ^ 2 + 4 * β ^ 2) ^ 2)

/-- Cubic nonlinear gain/loss parameter $\varepsilon$ in Proposition 3 (with $\alpha^2$ in the
numerator). -/
@[expose] noncomputable def prop3Eps (τ_R α β a : ℝ) : ℝ :=
  -124 * a ^ 2 * τ_R ^ 2 * α ^ 2 * β / (25 * (α ^ 2 + 4 * β ^ 2) ^ 2)

/-- Cubic Kerr parameter $\gamma$ in Proposition 3. -/
@[expose] noncomputable def prop3Gamma (τ_R α β a : ℝ) : ℝ :=
  8 * a ^ 2 * τ_R ^ 2 * α * (15 * β ^ 2 - 4 * α ^ 2) / (25 * (α ^ 2 + 4 * β ^ 2) ^ 2)

/-- Linear loss/gain parameter $\delta$ in Proposition 3. -/
@[expose] noncomputable def prop3Delta (τ_R α β a : ℝ) : ℝ :=
  a ^ 4 * τ_R ^ 2 * α ^ 2 * (9 * α ^ 2 + 32 * β ^ 2) / (25 * β * (α ^ 2 + 4 * β ^ 2) ^ 2)

/-- Lambert $W$-kink amplitude $\rho(\xi) = a(1 - 1/(1 + W_0(\exp(-c a^2 \xi - \xi_0))))$ in
Proposition 3. -/
@[expose] noncomputable def prop3Rho (τ_R α β a ξ₀ ξ : ℝ) : ℝ :=
  a * (1 - 1 / (1 + Real.lambertW (Real.exp (-prop3C τ_R α β * a ^ 2 * ξ - ξ₀))))

/-- Chirped phase $\phi(\xi)$ in Proposition 3. -/
@[expose] noncomputable def prop3Phi (τ_R α β a ξ₀ φ₀ ξ : ℝ) : ℝ :=
  let Q := Real.lambertW (Real.exp (-prop3C τ_R α β * a ^ 2 * ξ - ξ₀))
  (5 * β / (2 * α)) * (Q - Real.log (1 + Q)) -
    3 * a ^ 2 * τ_R * α ^ 2 / (5 * β * (α ^ 2 + 4 * β ^ 2)) * ξ + φ₀

/-- Equivalence of `prop3Rho` with `generalKinkRho a 0 (prop3C τ_R α β) ξ₀`. -/
theorem prop3Rho_eq_generalKinkRho (τ_R α β a ξ₀ ξ : ℝ) :
    prop3Rho τ_R α β a ξ₀ ξ = generalKinkRho a 0 (prop3C τ_R α β) ξ₀ ξ := by
  have harg : -prop3C τ_R α β * a ^ 2 * ξ - ξ₀ =
      -prop3C τ_R α β * (a - 0) ^ 2 * ξ - ξ₀ := by ring
  have hQ : 0 < Real.lambertW (Real.exp (-prop3C τ_R α β * (a - 0) ^ 2 * ξ - ξ₀)) :=
    Real.lambertW_pos (Real.exp_pos _)
  have h1 : 1 + Real.lambertW (Real.exp (-prop3C τ_R α β * (a - 0) ^ 2 * ξ - ξ₀)) ≠ 0 := by
    linarith
  simp only [prop3Rho, generalKinkRho_apply, lambertQ_apply, lambertArg_apply, harg]
  field_simp [h1]
  ring

/-- Equivalence of `prop3Phi` with the general Appendix phase reconstruction `generalKinkPhi`
for $b = 0$ and $a \neq 0$. -/
theorem prop3Phi_eq_generalKinkPhi {τ_R α β a : ℝ}
    (hτ : τ_R ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) (ha : a ≠ 0) (ξ₀ φ₀ ξ : ℝ) :
    prop3Phi τ_R α β a ξ₀ φ₀ ξ =
      generalKinkPhi τ_R α β (prop3Gamma τ_R α β a) (prop3Eps τ_R α β a) a 0
        (prop3C τ_R α β) ξ₀ φ₀ ξ := by
  have hD := denom_ne_zero_three_four α hβ
  have harg : -prop3C τ_R α β * a ^ 2 * ξ - ξ₀ =
      -prop3C τ_R α β * (a - 0) ^ 2 * ξ - ξ₀ := by ring
  rw [generalKinkPhi_apply, phaseFromSqAntideriv_apply, generalKinkSqAntideriv_eq_expanded]
  dsimp only [prop3Phi]
  have hQ_eq : Real.lambertW (Real.exp (-prop3C τ_R α β * a ^ 2 * ξ - ξ₀)) =
      lambertQ a 0 (prop3C τ_R α β) ξ₀ ξ := by
    simp only [lambertQ_apply, lambertArg_apply, harg]
  rw [hQ_eq]
  dsimp only [prop3C, prop3Gamma, prop3Eps]
  field_simp [hτ, hα, hβ, ha, hD]
  ring

/-- **Proposition 3 (Six-Equation Algebraic Compatibility)**: For $\tau_R, \alpha, \beta \neq 0$,
the parameters of Proposition 3 (with $\alpha^2$ in $\varepsilon$) satisfy all six quintic
compatibility equations `IsCubicCompatibilityParams`. -/
theorem isCubicCompatibilityParams_prop3 {τ_R α β : ℝ}
    (hτ : τ_R ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) (a : ℝ) :
    IsCubicCompatibilityParams τ_R α β (prop3Gamma τ_R α β a) (prop3Delta τ_R α β a)
      (prop3Eps τ_R α β a) (prop3Lam τ_R α β) a 0 (prop3C τ_R α β) := by
  have hD := denom_ne_zero_three_four α hβ
  rw [isCubicCompatibilityParams_def]
  dsimp only [prop3C, prop3Gamma, prop3Delta, prop3Eps, prop3Lam]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply mul_left_cancel₀ hτ
    rw [mul_zero]
    field_simp [hα, hβ, hD]
    ring
  · field_simp [hα, hβ, hD]; ring
  · field_simp [hα, hβ, hD]; ring
  · field_simp [hα, hβ, hD]; ring
  · field_simp [hα, hβ, hD]; ring
  · field_simp [hα, hβ, hD]; ring

/-- **Proposition 3 (ODE Compatibility)**: Under the parameter relations of Proposition 3,
any solution $\rho$ of the cubic differential constraint with $b = 0$ and
$c = -\frac{4\tau_R\alpha}{5(\alpha^2 + 4\beta^2)}$ solves the reduced amplitude ODE. -/
theorem isReducedAmplitudeODE_of_prop3 {τ_R α β a : ℝ}
    (hτ : τ_R ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) {ρ : ℝ → ℝ}
    (hcub : IsCubicConstraint a 0 (prop3C τ_R α β) ρ) :
    IsReducedAmplitudeODE τ_R α β (prop3Gamma τ_R α β a) (prop3Delta τ_R α β a)
      (prop3Eps τ_R α β a) (prop3Lam τ_R α β) ρ := by
  have hD := denom_ne_zero_three_four α hβ
  rw [isReducedAmplitudeODE_def]
  intro ξ
  obtain ⟨hρξ, hρ'eq⟩ := (isCubicConstraint_def _ _ _ _).mp hcub ξ
  obtain ⟨hρ'ξ, hρ''eq⟩ := secondDeriv_of_isCubicConstraint hcub ξ
  refine ⟨hρξ, hρ'ξ, ?_⟩
  apply mul_left_cancel₀ hτ
  rw [mul_zero, hρ''eq, hρ'eq]
  dsimp only [prop3C, prop3Gamma, prop3Delta, prop3Eps, prop3Lam]
  field_simp [hα, hβ, hD]
  ring

/-- **Proposition 3 (Explicit Amplitude Solution)**: `prop3Rho` solves both the cubic
differential constraint and the reduced amplitude ODE on $\mathbb{R}$. -/
theorem isReducedAmplitudeODE_prop3Rho {τ_R α β a ξ₀ : ℝ}
    (hτ : τ_R ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) :
    IsReducedAmplitudeODE τ_R α β (prop3Gamma τ_R α β a) (prop3Delta τ_R α β a)
      (prop3Eps τ_R α β a) (prop3Lam τ_R α β) (prop3Rho τ_R α β a ξ₀) := by
  have heq : prop3Rho τ_R α β a ξ₀ = generalKinkRho a 0 (prop3C τ_R α β) ξ₀ := by
    ext ξ
    exact prop3Rho_eq_generalKinkRho τ_R α β a ξ₀ ξ
  rw [heq]
  exact isReducedAmplitudeODE_of_prop3 hτ hα hβ
    (isCubicConstraint_generalKinkRho a 0 (prop3C τ_R α β) ξ₀)

/-- **Proposition 3 (Explicit Phase Constraint)**: `prop3Phi` satisfies the phase differential
constraint with `prop3Rho` for all real $a, \xi_0, \phi_0$ and $\tau_R, \alpha, \beta \neq 0$. -/
theorem isPhaseConstraint_prop3Phi {τ_R α β a ξ₀ φ₀ : ℝ}
    (hτ : τ_R ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) :
    IsPhaseConstraint τ_R α β (prop3Gamma τ_R α β a) (prop3Eps τ_R α β a)
      (prop3Rho τ_R α β a ξ₀) (prop3Phi τ_R α β a ξ₀ φ₀) := by
  have hD := denom_ne_zero_three_four α hβ
  have harg_eq : ∀ η, -prop3C τ_R α β * a ^ 2 * η - ξ₀ =
      -prop3C τ_R α β * (a - 0) ^ 2 * η - ξ₀ := fun η ↦ by ring
  have heq : prop3Phi τ_R α β a ξ₀ φ₀ = fun η ↦
      (5 * β / (2 * α)) *
        (lambertQ a 0 (prop3C τ_R α β) ξ₀ η -
          Real.log (1 + lambertQ a 0 (prop3C τ_R α β) ξ₀ η)) -
        3 * a ^ 2 * τ_R * α ^ 2 / (5 * β * (α ^ 2 + 4 * β ^ 2)) * η + φ₀ := by
    ext η
    dsimp only [prop3Phi]
    have hQ_eq : Real.lambertW (Real.exp (-prop3C τ_R α β * a ^ 2 * η - ξ₀)) =
        lambertQ a 0 (prop3C τ_R α β) ξ₀ η := by
      simp only [lambertQ_apply, lambertArg_apply, harg_eq]
    rw [hQ_eq]
  rw [isPhaseConstraint_def]
  intro ξ
  rw [heq]
  have hQ := hasDerivAt_lambertQ a 0 (prop3C τ_R α β) ξ₀ ξ
  have hQpos : 0 < lambertQ a 0 (prop3C τ_R α β) ξ₀ ξ :=
    lambertQ_pos a 0 (prop3C τ_R α β) ξ₀ ξ
  have hQ1pos : 0 < 1 + lambertQ a 0 (prop3C τ_R α β) ξ₀ ξ := by linarith
  have hlog1 : HasDerivAt (fun η ↦ Real.log (1 + lambertQ a 0 (prop3C τ_R α β) ξ₀ η))
      ((-prop3C τ_R α β * (a - 0) ^ 2 * lambertQ a 0 (prop3C τ_R α β) ξ₀ ξ /
          (1 + lambertQ a 0 (prop3C τ_R α β) ξ₀ ξ)) /
        (1 + lambertQ a 0 (prop3C τ_R α β) ξ₀ ξ)) ξ :=
    (hQ.const_add 1).log hQ1pos.ne'
  have hlin : HasDerivAt
      (fun η ↦ 3 * a ^ 2 * τ_R * α ^ 2 / (5 * β * (α ^ 2 + 4 * β ^ 2)) * η)
      (3 * a ^ 2 * τ_R * α ^ 2 / (5 * β * (α ^ 2 + 4 * β ^ 2)) * 1) ξ :=
    (hasDerivAt_id ξ).const_mul _
  have htot := ((((hQ.fun_sub hlog1).const_mul (5 * β / (2 * α))).fun_sub hlin).add_const φ₀)
  refine ⟨htot.differentiableAt, ?_⟩
  rw [htot.deriv, prop3Rho_eq_generalKinkRho, generalKinkRho_apply]
  set Q := lambertQ a 0 (prop3C τ_R α β) ξ₀ ξ
  have hQ1pos' : 0 < 1 + Q := hQ1pos
  have hQ2 : 1 + Q * 2 + Q ^ 2 ≠ 0 := by positivity
  dsimp only [prop3C, prop3Gamma, prop3Eps]
  field_simp [hτ, hα, hβ, hD, hQ1pos'.ne', hQ2]
  ring

/-- **Proposition 3 (Global PDE Solution)**: With $v$, $k$, $\mu$ determined by the reduced
parameter relations and $\gamma, \delta, \varepsilon, \lambda$ given by Proposition 3,
$U(x, t) = \rho(t - v x)\exp(i(\phi(t - v x) - k x))$ solves the cubic-quintic complex
Ginzburg-Landau equation on all of $\mathbb{R}^2$. -/
theorem isCCQGLESolution_prop3U {τ_R α β a ξ₀ φ₀ μ v k : ℝ}
    (hτ : τ_R ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hpar : IsReducedParameters τ_R α β (prop3Gamma τ_R α β a) (prop3Delta τ_R α β a)
      (prop3Eps τ_R α β a) μ (prop3Lam τ_R α β) v k) :
    IsCCQGLESolution τ_R α β (prop3Gamma τ_R α β a) (prop3Delta τ_R α β a)
      (prop3Eps τ_R α β a) μ (prop3Lam τ_R α β)
      (travelingAnsatz (prop3Rho τ_R α β a ξ₀) (prop3Phi τ_R α β a ξ₀ φ₀) v k) :=
  isCCQGLESolution_of_isReducedAmplitudeODE hτ hα hβ
    (isPhaseConstraint_prop3Phi hτ hα hβ) hpar
    (isReducedAmplitudeODE_prop3Rho hτ hα hβ)

/-- **Proposition 3 (Non-Vacuity Witness)**: At $(\tau_R, \alpha, \beta, a, \xi_0, \phi_0) =
(1, 1, 1, 1, 0, 0)$ with $(\mu, v, k) = (2\lambda, -3/5, -49/1250)$, the parameter relations
hold jointly with a non-vanishing global PDE solution. -/
theorem prop3_nonvacuity :
    IsReducedParameters 1 1 1 (prop3Gamma 1 1 1 1) (prop3Delta 1 1 1 1)
      (prop3Eps 1 1 1 1) (2 * prop3Lam 1 1 1) (prop3Lam 1 1 1) (-3 / 5) (-49 / 1250) ∧
    IsCCQGLESolution 1 1 1 (prop3Gamma 1 1 1 1) (prop3Delta 1 1 1 1)
      (prop3Eps 1 1 1 1) (2 * prop3Lam 1 1 1) (prop3Lam 1 1 1)
      (travelingAnsatz (prop3Rho 1 1 1 1 0) (prop3Phi 1 1 1 1 0 0) (-3 / 5) (-49 / 1250)) ∧
    prop3Rho 1 1 1 1 0 0 ≠ 0 := by
  have hpar : IsReducedParameters 1 1 1 (prop3Gamma 1 1 1 1) (prop3Delta 1 1 1 1)
      (prop3Eps 1 1 1 1) (2 * prop3Lam 1 1 1) (prop3Lam 1 1 1) (-3 / 5) (-49 / 1250) := by
    rw [isReducedParameters_def]
    dsimp only [prop3Gamma, prop3Delta, prop3Eps, prop3Lam]
    norm_num
  refine ⟨hpar, isCCQGLESolution_prop3U one_ne_zero one_ne_zero one_ne_zero hpar, ?_⟩
  dsimp only [prop3Rho]
  simp only [mul_zero, zero_sub, neg_zero, Real.exp_zero]
  have hW : 0 < Real.lambertW 1 := Real.lambertW_pos zero_lt_one
  have hlt : 1 / (1 + Real.lambertW 1) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  linarith

/-! ### Proposition 4 ($a = 0$) -/

/-- Cubic constraint coefficient $c = -\frac{4\tau_R\alpha}{5(\alpha^2 + 4\beta^2)}$ in
Proposition 4. -/
@[expose] noncomputable def prop4C (τ_R α β : ℝ) : ℝ :=
  -4 * τ_R * α / (5 * (α ^ 2 + 4 * β ^ 2))

/-- Quintic dispersion parameter $\lambda$ in Proposition 4. -/
@[expose] noncomputable def prop4Lam (τ_R α β : ℝ) : ℝ :=
  2 * τ_R ^ 2 * α * (8 * α ^ 2 + 25 * β ^ 2) / (25 * (α ^ 2 + 4 * β ^ 2) ^ 2)

/-- Cubic nonlinear gain/loss parameter $\varepsilon$ in Proposition 4. -/
@[expose] noncomputable def prop4Eps (τ_R α β b : ℝ) : ℝ :=
  -32 * b ^ 2 * τ_R ^ 2 * α ^ 2 * β / (25 * (α ^ 2 + 4 * β ^ 2) ^ 2)

/-- Cubic Kerr parameter $\gamma$ in Proposition 4. -/
@[expose] noncomputable def prop4Gamma (τ_R α β b : ℝ) : ℝ :=
  -16 * b ^ 2 * τ_R ^ 2 * α ^ 3 / (25 * (α ^ 2 + 4 * β ^ 2) ^ 2)

/-- Linear loss/gain parameter $\delta = 0$ in Proposition 4. -/
@[expose] def prop4Delta : ℝ := 0

/-- Lambert $W$-kink amplitude $\rho(\xi) = b / (1 + W_0(\exp(-c b^2 \xi - \xi_0)))$ in
Proposition 4. -/
@[expose] noncomputable def prop4Rho (τ_R α β b ξ₀ ξ : ℝ) : ℝ :=
  b / (1 + Real.lambertW (Real.exp (-prop4C τ_R α β * b ^ 2 * ξ - ξ₀)))

/-- Chirped phase $\phi(\xi) = \frac{5\beta}{2\alpha}\ln[Q(\xi)/(1 + Q(\xi))] + \phi_0$ in
Proposition 4. -/
@[expose] noncomputable def prop4Phi (τ_R α β b ξ₀ φ₀ ξ : ℝ) : ℝ :=
  let Q := Real.lambertW (Real.exp (-prop4C τ_R α β * b ^ 2 * ξ - ξ₀))
  (5 * β / (2 * α)) * Real.log (Q / (1 + Q)) + φ₀

/-- Equivalence of `prop4Rho` with `generalKinkRho 0 b (prop4C τ_R α β) ξ₀`. -/
theorem prop4Rho_eq_generalKinkRho (τ_R α β b ξ₀ ξ : ℝ) :
    prop4Rho τ_R α β b ξ₀ ξ = generalKinkRho 0 b (prop4C τ_R α β) ξ₀ ξ := by
  have harg : -prop4C τ_R α β * b ^ 2 * ξ - ξ₀ =
      -prop4C τ_R α β * (0 - b) ^ 2 * ξ - ξ₀ := by ring
  simp only [prop4Rho, generalKinkRho_apply, lambertQ_apply, lambertArg_apply, harg, zero_add,
    zero_sub, sub_zero]

/-- Equivalence of `prop4Phi` with the general Appendix phase reconstruction `generalKinkPhi`
for $a = 0$ and $b \neq 0$. -/
theorem prop4Phi_eq_generalKinkPhi {τ_R α β b : ℝ}
    (hτ : τ_R ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) (hb : b ≠ 0) (ξ₀ φ₀ ξ : ℝ) :
    prop4Phi τ_R α β b ξ₀ φ₀ ξ =
      generalKinkPhi τ_R α β (prop4Gamma τ_R α β b) (prop4Eps τ_R α β b) 0 b
        (prop4C τ_R α β) ξ₀ φ₀ ξ := by
  have hD := denom_ne_zero_three_four α hβ
  have harg : -prop4C τ_R α β * b ^ 2 * ξ - ξ₀ =
      -prop4C τ_R α β * (0 - b) ^ 2 * ξ - ξ₀ := by ring
  rw [generalKinkPhi_apply, phaseFromSqAntideriv_apply, generalKinkSqAntideriv_eq_expanded]
  dsimp only [prop4Phi]
  have hQ_eq : Real.lambertW (Real.exp (-prop4C τ_R α β * b ^ 2 * ξ - ξ₀)) =
      lambertQ 0 b (prop4C τ_R α β) ξ₀ ξ := by
    simp only [lambertQ_apply, lambertArg_apply, harg]
  have hQ : 0 < lambertQ 0 b (prop4C τ_R α β) ξ₀ ξ :=
    lambertQ_pos 0 b (prop4C τ_R α β) ξ₀ ξ
  have hQ1 : 0 < 1 + lambertQ 0 b (prop4C τ_R α β) ξ₀ ξ := by linarith
  rw [hQ_eq, Real.log_div hQ.ne' hQ1.ne']
  dsimp only [prop4C, prop4Gamma, prop4Eps]
  field_simp [hτ, hα, hβ, hb, hD]
  ring

/-- **Proposition 4 (Six-Equation Algebraic Compatibility)**: For $\tau_R, \alpha, \beta \neq 0$,
the parameters of Proposition 4 satisfy all six quintic compatibility equations
`IsCubicCompatibilityParams`. -/
theorem isCubicCompatibilityParams_prop4 {τ_R α β : ℝ}
    (hτ : τ_R ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) (b : ℝ) :
    IsCubicCompatibilityParams τ_R α β (prop4Gamma τ_R α β b) prop4Delta
      (prop4Eps τ_R α β b) (prop4Lam τ_R α β) 0 b (prop4C τ_R α β) := by
  have hD := denom_ne_zero_three_four α hβ
  rw [isCubicCompatibilityParams_def]
  dsimp only [prop4C, prop4Gamma, prop4Delta, prop4Eps, prop4Lam]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply mul_left_cancel₀ hτ
    rw [mul_zero]
    field_simp [hα, hβ, hD]
    ring
  · field_simp [hα, hβ, hD]; ring
  · field_simp [hα, hβ, hD]; ring
  · field_simp [hα, hβ, hD]; ring
  · field_simp [hα, hβ, hD]; ring
  · field_simp [hα, hβ, hD]; ring

/-- **Proposition 4 (ODE Compatibility)**: Under the parameter relations of Proposition 4,
any solution $\rho$ of the cubic differential constraint with $a = 0$ and
$c = -\frac{4\tau_R\alpha}{5(\alpha^2 + 4\beta^2)}$ solves the reduced amplitude ODE. -/
theorem isReducedAmplitudeODE_of_prop4 {τ_R α β b : ℝ}
    (hτ : τ_R ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) {ρ : ℝ → ℝ}
    (hcub : IsCubicConstraint 0 b (prop4C τ_R α β) ρ) :
    IsReducedAmplitudeODE τ_R α β (prop4Gamma τ_R α β b) prop4Delta
      (prop4Eps τ_R α β b) (prop4Lam τ_R α β) ρ := by
  have hD := denom_ne_zero_three_four α hβ
  rw [isReducedAmplitudeODE_def]
  intro ξ
  obtain ⟨hρξ, hρ'eq⟩ := (isCubicConstraint_def _ _ _ _).mp hcub ξ
  obtain ⟨hρ'ξ, hρ''eq⟩ := secondDeriv_of_isCubicConstraint hcub ξ
  refine ⟨hρξ, hρ'ξ, ?_⟩
  apply mul_left_cancel₀ hτ
  rw [mul_zero, hρ''eq, hρ'eq]
  dsimp only [prop4C, prop4Gamma, prop4Delta, prop4Eps, prop4Lam]
  field_simp [hα, hβ, hD]
  ring

/-- **Proposition 4 (Explicit Amplitude Solution)**: `prop4Rho` solves both the cubic
differential constraint and the reduced amplitude ODE on $\mathbb{R}$. -/
theorem isReducedAmplitudeODE_prop4Rho {τ_R α β b ξ₀ : ℝ}
    (hτ : τ_R ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) :
    IsReducedAmplitudeODE τ_R α β (prop4Gamma τ_R α β b) prop4Delta
      (prop4Eps τ_R α β b) (prop4Lam τ_R α β) (prop4Rho τ_R α β b ξ₀) := by
  have heq : prop4Rho τ_R α β b ξ₀ = generalKinkRho 0 b (prop4C τ_R α β) ξ₀ := by
    ext ξ
    exact prop4Rho_eq_generalKinkRho τ_R α β b ξ₀ ξ
  rw [heq]
  exact isReducedAmplitudeODE_of_prop4 hτ hα hβ
    (isCubicConstraint_generalKinkRho 0 b (prop4C τ_R α β) ξ₀)

/-- **Proposition 4 (Explicit Phase Constraint)**: `prop4Phi` satisfies the phase differential
constraint with `prop4Rho` for all real $b, \xi_0, \phi_0$ and $\tau_R, \alpha, \beta \neq 0$. -/
theorem isPhaseConstraint_prop4Phi {τ_R α β b ξ₀ φ₀ : ℝ}
    (hτ : τ_R ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) :
    IsPhaseConstraint τ_R α β (prop4Gamma τ_R α β b) (prop4Eps τ_R α β b)
      (prop4Rho τ_R α β b ξ₀) (prop4Phi τ_R α β b ξ₀ φ₀) := by
  have hD := denom_ne_zero_three_four α hβ
  have harg_eq : ∀ η, -prop4C τ_R α β * b ^ 2 * η - ξ₀ =
      -prop4C τ_R α β * (0 - b) ^ 2 * η - ξ₀ := fun η ↦ by ring
  have heq : prop4Phi τ_R α β b ξ₀ φ₀ = fun η ↦
      (5 * β / (2 * α)) *
        (Real.log (lambertQ 0 b (prop4C τ_R α β) ξ₀ η) -
          Real.log (1 + lambertQ 0 b (prop4C τ_R α β) ξ₀ η)) + φ₀ := by
    ext η
    have hQ : 0 < lambertQ 0 b (prop4C τ_R α β) ξ₀ η :=
      lambertQ_pos 0 b (prop4C τ_R α β) ξ₀ η
    have hQ1 : 0 < 1 + lambertQ 0 b (prop4C τ_R α β) ξ₀ η := by linarith
    dsimp only [prop4Phi]
    have hQ_eq : Real.lambertW (Real.exp (-prop4C τ_R α β * b ^ 2 * η - ξ₀)) =
        lambertQ 0 b (prop4C τ_R α β) ξ₀ η := by
      simp only [lambertQ_apply, lambertArg_apply, harg_eq]
    rw [hQ_eq, Real.log_div hQ.ne' hQ1.ne']
  rw [isPhaseConstraint_def]
  intro ξ
  rw [heq]
  have hQ := hasDerivAt_lambertQ 0 b (prop4C τ_R α β) ξ₀ ξ
  have hQpos : 0 < lambertQ 0 b (prop4C τ_R α β) ξ₀ ξ :=
    lambertQ_pos 0 b (prop4C τ_R α β) ξ₀ ξ
  have hQ1pos : 0 < 1 + lambertQ 0 b (prop4C τ_R α β) ξ₀ ξ := by linarith
  have hlog0 : HasDerivAt (fun η ↦ Real.log (lambertQ 0 b (prop4C τ_R α β) ξ₀ η))
      ((-prop4C τ_R α β * (0 - b) ^ 2 * lambertQ 0 b (prop4C τ_R α β) ξ₀ ξ /
          (1 + lambertQ 0 b (prop4C τ_R α β) ξ₀ ξ)) /
        lambertQ 0 b (prop4C τ_R α β) ξ₀ ξ) ξ :=
    hQ.log hQpos.ne'
  have hlog1 : HasDerivAt (fun η ↦ Real.log (1 + lambertQ 0 b (prop4C τ_R α β) ξ₀ η))
      ((-prop4C τ_R α β * (0 - b) ^ 2 * lambertQ 0 b (prop4C τ_R α β) ξ₀ ξ /
          (1 + lambertQ 0 b (prop4C τ_R α β) ξ₀ ξ)) /
        (1 + lambertQ 0 b (prop4C τ_R α β) ξ₀ ξ)) ξ :=
    (hQ.const_add 1).log hQ1pos.ne'
  have htot := (((hlog0.fun_sub hlog1).const_mul (5 * β / (2 * α))).add_const φ₀)
  refine ⟨htot.differentiableAt, ?_⟩
  rw [htot.deriv, prop4Rho_eq_generalKinkRho, generalKinkRho_apply]
  set Q := lambertQ 0 b (prop4C τ_R α β) ξ₀ ξ
  have hQpos' : 0 < Q := hQpos
  have hQ1pos' : 0 < 1 + Q := hQ1pos
  have hQ3 : Q + Q ^ 2 * 2 + Q ^ 3 ≠ 0 := by positivity
  dsimp only [prop4C, prop4Gamma, prop4Eps]
  field_simp [hτ, hα, hβ, hD, hQpos'.ne', hQ1pos'.ne', hQ3]
  ring

/-- **Proposition 4 (Global PDE Solution)**: With $v$, $k$, $\mu$ determined by the reduced
parameter relations and $\gamma, \delta, \varepsilon, \lambda$ given by Proposition 4,
$U(x, t) = \rho(t - v x)\exp(i(\phi(t - v x) - k x))$ solves the cubic-quintic complex
Ginzburg-Landau equation on all of $\mathbb{R}^2$. -/
theorem isCCQGLESolution_prop4U {τ_R α β b ξ₀ φ₀ μ v k : ℝ}
    (hτ : τ_R ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hpar : IsReducedParameters τ_R α β (prop4Gamma τ_R α β b) prop4Delta
      (prop4Eps τ_R α β b) μ (prop4Lam τ_R α β) v k) :
    IsCCQGLESolution τ_R α β (prop4Gamma τ_R α β b) prop4Delta
      (prop4Eps τ_R α β b) μ (prop4Lam τ_R α β)
      (travelingAnsatz (prop4Rho τ_R α β b ξ₀) (prop4Phi τ_R α β b ξ₀ φ₀) v k) :=
  isCCQGLESolution_of_isReducedAmplitudeODE hτ hα hβ
    (isPhaseConstraint_prop4Phi hτ hα hβ) hpar
    (isReducedAmplitudeODE_prop4Rho hτ hα hβ)

/-- **Proposition 4 (Non-Vacuity Witness)**: At $(\tau_R, \alpha, \beta, b, \xi_0, \phi_0) =
(1, 1, 1, 1, 0, 0)$ with $(\mu, v, k) = (2\lambda, 0, 0)$, the parameter relations hold
jointly with a non-vanishing global PDE solution. -/
theorem prop4_nonvacuity :
    IsReducedParameters 1 1 1 (prop4Gamma 1 1 1 1) prop4Delta
      (prop4Eps 1 1 1 1) (2 * prop4Lam 1 1 1) (prop4Lam 1 1 1) 0 0 ∧
    IsCCQGLESolution 1 1 1 (prop4Gamma 1 1 1 1) prop4Delta
      (prop4Eps 1 1 1 1) (2 * prop4Lam 1 1 1) (prop4Lam 1 1 1)
      (travelingAnsatz (prop4Rho 1 1 1 1 0) (prop4Phi 1 1 1 1 0 0) 0 0) ∧
    prop4Rho 1 1 1 1 0 0 ≠ 0 := by
  have hpar : IsReducedParameters 1 1 1 (prop4Gamma 1 1 1 1) prop4Delta
      (prop4Eps 1 1 1 1) (2 * prop4Lam 1 1 1) (prop4Lam 1 1 1) 0 0 := by
    rw [isReducedParameters_def]
    dsimp only [prop4Gamma, prop4Delta, prop4Eps, prop4Lam]
    norm_num
  refine ⟨hpar, isCCQGLESolution_prop4U one_ne_zero one_ne_zero one_ne_zero hpar, ?_⟩
  dsimp only [prop4Rho]
  simp only [mul_zero, zero_sub, neg_zero, Real.exp_zero]
  have hW : 0 < Real.lambertW 1 := Real.lambertW_pos zero_lt_one
  positivity

/-! ### Figure 1 Concrete Benchmark Solutions & Qualitative Properties -/

/-- **Figure 1 (Left, $b = 1$)**: Concrete non-degenerate global PDE solution for
$\alpha = \beta = \tau_R = 1$, $\xi_0 = \phi_0 = 0$, and $b = 1$. -/
theorem fig1_isCCQGLESolution_pos_one :
    IsCCQGLESolution 1 1 1 (prop4Gamma 1 1 1 1) prop4Delta (prop4Eps 1 1 1 1)
      (2 * prop4Lam 1 1 1) (prop4Lam 1 1 1)
      (travelingAnsatz (prop4Rho 1 1 1 1 0) (prop4Phi 1 1 1 1 0 0) 0 0) := by
  refine isCCQGLESolution_prop4U one_ne_zero one_ne_zero one_ne_zero ?_
  rw [isReducedParameters_def]
  dsimp only [prop4Gamma, prop4Delta, prop4Eps, prop4Lam]
  norm_num

/-- **Figure 1 (Right, $b = -1$)**: Concrete non-degenerate global PDE solution for
$\alpha = \beta = \tau_R = 1$, $\xi_0 = \phi_0 = 0$, and $b = -1$. -/
theorem fig1_isCCQGLESolution_neg_one :
    IsCCQGLESolution 1 1 1 (prop4Gamma 1 1 1 (-1)) prop4Delta (prop4Eps 1 1 1 (-1))
      (2 * prop4Lam 1 1 1) (prop4Lam 1 1 1)
      (travelingAnsatz (prop4Rho 1 1 1 (-1) 0) (prop4Phi 1 1 1 (-1) 0 0) 0 0) := by
  refine isCCQGLESolution_prop4U one_ne_zero one_ne_zero one_ne_zero ?_
  rw [isReducedParameters_def]
  dsimp only [prop4Gamma, prop4Delta, prop4Eps, prop4Lam]
  norm_num

/-- **Figure 1 (Non-Degeneracy)**: At $\xi = 0$, the Figure 1 kink amplitude satisfies
$\rho(0) = 1 / (1 + W_0(1)) \neq 0$. -/
theorem fig1_prop4Rho_zero_ne_zero : prop4Rho 1 1 1 1 0 0 ≠ 0 := by
  dsimp only [prop4Rho]
  simp only [mul_zero, zero_sub, neg_zero, Real.exp_zero]
  have hW : 0 < Real.lambertW 1 := Real.lambertW_pos zero_lt_one
  positivity

/-- **Figure 1 (Odd Symmetry of Kink Amplitude)**: $\rho_{-1}(\xi) = -\rho_1(\xi)$ for all
$\xi \in \mathbb{R}$. -/
theorem fig1_prop4Rho_neg_one_eq_neg (ξ : ℝ) :
    prop4Rho 1 1 1 (-1) 0 ξ = -prop4Rho 1 1 1 1 0 ξ := by
  dsimp only [prop4Rho]
  have hsq : (-1 : ℝ) ^ 2 = 1 ^ 2 := by norm_num
  rw [hsq]
  ring

/-- **Figure 1 (Middle, Phase Invariance under $b \mapsto -b$)**: The chirped phase $\phi(\xi)$
is identical for $b = 1$ and $b = -1$. -/
theorem fig1_prop4Phi_neg_one_eq (ξ : ℝ) :
    prop4Phi 1 1 1 (-1) 0 0 ξ = prop4Phi 1 1 1 1 0 0 ξ := by
  dsimp only [prop4Phi]
  have hsq : (-1 : ℝ) ^ 2 = 1 ^ 2 := by norm_num
  rw [hsq]

private lemma fig1_arg_eq (ξ : ℝ) :
    -prop4C 1 1 1 * 1 ^ 2 * ξ - 0 = (4 / 25 : ℝ) * ξ := by
  dsimp only [prop4C]
  norm_num

private lemma fig1_lambertW_strictMono {ξ₁ ξ₂ : ℝ} (hlt : ξ₁ < ξ₂) :
    Real.lambertW (Real.exp (-prop4C 1 1 1 * 1 ^ 2 * ξ₁ - 0)) <
      Real.lambertW (Real.exp (-prop4C 1 1 1 * 1 ^ 2 * ξ₂ - 0)) := by
  rw [fig1_arg_eq ξ₁, fig1_arg_eq ξ₂]
  have hexp_lt : Real.exp ((4 / 25 : ℝ) * ξ₁) < Real.exp ((4 / 25 : ℝ) * ξ₂) :=
    Real.exp_lt_exp.mpr (by linarith)
  have hge1 : -Real.exp (-1) ≤ Real.exp ((4 / 25 : ℝ) * ξ₁) :=
    le_trans (neg_nonpos.mpr (Real.exp_pos (-1)).le) (Real.exp_pos _).le
  have hge2 : -Real.exp (-1) ≤ Real.exp ((4 / 25 : ℝ) * ξ₂) :=
    le_trans (neg_nonpos.mpr (Real.exp_pos (-1)).le) (Real.exp_pos _).le
  exact Real.lambertW_strictMonoOn hge1 hge2 hexp_lt

/-- **Figure 1 (Left, Amplitude Bounds)**: For $b = 1$, $\alpha = \beta = \tau_R = 1$,
$\xi_0 = 0$, the kink amplitude satisfies $0 < \rho(\xi) < 1$ for all $\xi \in \mathbb{R}$. -/
theorem fig1_prop4Rho_pos_one_bounds (ξ : ℝ) :
    0 < prop4Rho 1 1 1 1 0 ξ ∧ prop4Rho 1 1 1 1 0 ξ < 1 := by
  dsimp only [prop4Rho]
  have hQ : 0 < Real.lambertW (Real.exp (-prop4C 1 1 1 * 1 ^ 2 * ξ - 0)) :=
    Real.lambertW_pos (Real.exp_pos _)
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by linarith)]
  linarith

/-- **Figure 1 (Left, Monotone Decreasing Kink)**: For $b = 1$, $\rho(\xi)$ is strictly
antitone on $\mathbb{R}$. -/
theorem fig1_prop4Rho_pos_one_strictAnti : StrictAnti (prop4Rho 1 1 1 1 0) := by
  intro ξ₁ ξ₂ hlt
  dsimp only [prop4Rho]
  have hQ1 : 0 < Real.lambertW (Real.exp (-prop4C 1 1 1 * 1 ^ 2 * ξ₁ - 0)) :=
    Real.lambertW_pos (Real.exp_pos _)
  have hQlt := fig1_lambertW_strictMono hlt
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- **Figure 1 (Right, Monotone Increasing Anti-Kink)**: For $b = -1$, $\rho(\xi)$ is strictly
monotone increasing on $\mathbb{R}$. -/
theorem fig1_prop4Rho_neg_one_strictMono : StrictMono (prop4Rho 1 1 1 (-1) 0) := by
  intro ξ₁ ξ₂ hlt
  rw [fig1_prop4Rho_neg_one_eq_neg, fig1_prop4Rho_neg_one_eq_neg]
  exact neg_lt_neg (fig1_prop4Rho_pos_one_strictAnti hlt)

/-- **Figure 1 (Middle, Monotone Increasing Phase)**: For $b = 1$ (and hence also $b = -1$),
$\phi(\xi)$ is strictly monotone increasing on $\mathbb{R}$. -/
theorem fig1_prop4Phi_strictMono : StrictMono (prop4Phi 1 1 1 1 0 0) := by
  intro ξ₁ ξ₂ hlt
  dsimp only [prop4Phi]
  set Q₁ := Real.lambertW (Real.exp (-prop4C 1 1 1 * 1 ^ 2 * ξ₁ - 0))
  set Q₂ := Real.lambertW (Real.exp (-prop4C 1 1 1 * 1 ^ 2 * ξ₂ - 0))
  have hQ₁ : 0 < Q₁ := Real.lambertW_pos (Real.exp_pos _)
  have hQ₂ : 0 < Q₂ := Real.lambertW_pos (Real.exp_pos _)
  have hQlt : Q₁ < Q₂ := fig1_lambertW_strictMono hlt
  have hratio : Q₁ / (1 + Q₁) < Q₂ / (1 + Q₂) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hlog : Real.log (Q₁ / (1 + Q₁)) < Real.log (Q₂ / (1 + Q₂)) :=
    Real.log_lt_log (by positivity) hratio
  linarith

/-- **Figure 1 (Left, Forward Asymptotic Limit)**: $\lim_{\xi \to +\infty} \rho(\xi) = 0$
for $b = 1$. -/
theorem fig1_prop4Rho_tendsto_atTop :
    Filter.Tendsto (prop4Rho 1 1 1 1 0) Filter.atTop (nhds 0) := by
  have heq : prop4Rho 1 1 1 1 0 =
      fun ξ ↦ (1 + Real.lambertW (Real.exp ((4 / 25 : ℝ) * ξ)))⁻¹ := by
    ext ξ
    dsimp only [prop4Rho]
    rw [fig1_arg_eq, one_div]
  rw [heq]
  have hlin : Filter.Tendsto (fun ξ : ℝ ↦ (4 / 25 : ℝ) * ξ) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) Filter.tendsto_id
  have hexp : Filter.Tendsto (fun ξ : ℝ ↦ Real.exp ((4 / 25 : ℝ) * ξ))
      Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp hlin
  have hW : Filter.Tendsto (fun ξ : ℝ ↦ Real.lambertW (Real.exp ((4 / 25 : ℝ) * ξ)))
      Filter.atTop Filter.atTop :=
    Real.tendsto_lambertW_atTop.comp hexp
  have h1W : Filter.Tendsto (fun ξ : ℝ ↦ 1 + Real.lambertW (Real.exp ((4 / 25 : ℝ) * ξ)))
      Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left Filter.atTop 1 hW
  exact tendsto_inv_atTop_zero.comp h1W

/-- **Figure 1 (Left, Backward Asymptotic Limit)**: $\lim_{\xi \to -\infty} \rho(\xi) = 1$
for $b = 1$. -/
theorem fig1_prop4Rho_tendsto_atBot :
    Filter.Tendsto (prop4Rho 1 1 1 1 0) Filter.atBot (nhds 1) := by
  have heq : prop4Rho 1 1 1 1 0 =
      fun ξ ↦ 1 / (1 + Real.lambertW (Real.exp ((4 / 25 : ℝ) * ξ))) := by
    ext ξ
    dsimp only [prop4Rho]
    rw [fig1_arg_eq]
  rw [heq]
  have hlin : Filter.Tendsto (fun ξ : ℝ ↦ (4 / 25 : ℝ) * ξ) Filter.atBot Filter.atBot :=
    Filter.Tendsto.const_mul_atBot (by norm_num) Filter.tendsto_id
  have hexp : Filter.Tendsto (fun ξ : ℝ ↦ Real.exp ((4 / 25 : ℝ) * ξ))
      Filter.atBot (nhds 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hW0 : Filter.Tendsto Real.lambertW (nhds 0) (nhds 0) := by
    simpa [Real.lambertW_zero] using
      (Real.continuousAt_lambertW (neg_lt_zero.mpr (Real.exp_pos (-1)))).tendsto
  have hW : Filter.Tendsto (fun ξ : ℝ ↦ Real.lambertW (Real.exp ((4 / 25 : ℝ) * ξ)))
      Filter.atBot (nhds 0) :=
    hW0.comp hexp
  have h1W : Filter.Tendsto (fun ξ : ℝ ↦ 1 + Real.lambertW (Real.exp ((4 / 25 : ℝ) * ξ)))
      Filter.atBot (nhds (1 + 0)) :=
    tendsto_const_nhds.add hW
  have hdiv : Filter.Tendsto
      (fun ξ : ℝ ↦ (1 : ℝ) / (1 + Real.lambertW (Real.exp ((4 / 25 : ℝ) * ξ))))
      Filter.atBot (nhds (1 / (1 + 0))) :=
    tendsto_const_nhds.div h1W (by norm_num)
  simpa using hdiv

/-- **Figure 1 (Right, Forward Asymptotic Limit)**: $\lim_{\xi \to +\infty} \rho(\xi) = 0$
for $b = -1$. -/
theorem fig1_prop4Rho_neg_one_tendsto_atTop :
    Filter.Tendsto (prop4Rho 1 1 1 (-1) 0) Filter.atTop (nhds 0) := by
  have heq : prop4Rho 1 1 1 (-1) 0 = fun ξ ↦ -prop4Rho 1 1 1 1 0 ξ :=
    funext fig1_prop4Rho_neg_one_eq_neg
  rw [heq]
  simpa using fig1_prop4Rho_tendsto_atTop.neg

/-- **Figure 1 (Right, Backward Asymptotic Limit)**: $\lim_{\xi \to -\infty} \rho(\xi) = -1$
for $b = -1$. -/
theorem fig1_prop4Rho_neg_one_tendsto_atBot :
    Filter.Tendsto (prop4Rho 1 1 1 (-1) 0) Filter.atBot (nhds (-1)) := by
  have heq : prop4Rho 1 1 1 (-1) 0 = fun ξ ↦ -prop4Rho 1 1 1 1 0 ξ :=
    funext fig1_prop4Rho_neg_one_eq_neg
  rw [heq]
  exact fig1_prop4Rho_tendsto_atBot.neg

/-- **Figure 1 (Middle, Forward Asymptotic Limit)**: $\lim_{\xi \to +\infty} \phi(\xi) = 0$
for $b = 1$ (and hence also $b = -1$). -/
theorem fig1_prop4Phi_tendsto_atTop :
    Filter.Tendsto (prop4Phi 1 1 1 1 0 0) Filter.atTop (nhds 0) := by
  have heq : prop4Phi 1 1 1 1 0 0 = fun ξ ↦
      (5 * 1 / (2 * 1)) *
        Real.log (1 - (1 + Real.lambertW (Real.exp ((4 / 25 : ℝ) * ξ)))⁻¹) + 0 := by
    ext ξ
    dsimp only [prop4Phi]
    rw [fig1_arg_eq]
    set Q := Real.lambertW (Real.exp ((4 / 25 : ℝ) * ξ))
    have hQ1 : 1 + Q ≠ 0 := by
      linarith [Real.lambertW_pos (Real.exp_pos ((4 / 25 : ℝ) * ξ))]
    congr 2
    apply congrArg Real.log
    field_simp [hQ1]
    ring
  rw [heq]
  have hlin : Filter.Tendsto (fun ξ : ℝ ↦ (4 / 25 : ℝ) * ξ) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) Filter.tendsto_id
  have hexp : Filter.Tendsto (fun ξ : ℝ ↦ Real.exp ((4 / 25 : ℝ) * ξ))
      Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp hlin
  have hW : Filter.Tendsto (fun ξ : ℝ ↦ Real.lambertW (Real.exp ((4 / 25 : ℝ) * ξ)))
      Filter.atTop Filter.atTop :=
    Real.tendsto_lambertW_atTop.comp hexp
  have h1W : Filter.Tendsto (fun ξ : ℝ ↦ 1 + Real.lambertW (Real.exp ((4 / 25 : ℝ) * ξ)))
      Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left Filter.atTop 1 hW
  have hinv : Filter.Tendsto (fun ξ : ℝ ↦ (1 + Real.lambertW (Real.exp ((4 / 25 : ℝ) * ξ)))⁻¹)
      Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp h1W
  have hsub : Filter.Tendsto
      (fun ξ : ℝ ↦ 1 - (1 + Real.lambertW (Real.exp ((4 / 25 : ℝ) * ξ)))⁻¹)
      Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hinv
  rw [sub_zero] at hsub
  have hlog : Filter.Tendsto
      (fun ξ : ℝ ↦ Real.log (1 - (1 + Real.lambertW (Real.exp ((4 / 25 : ℝ) * ξ)))⁻¹))
      Filter.atTop (nhds (Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp hsub
  rw [Real.log_one] at hlog
  simpa using (tendsto_const_nhds.mul hlog).add_const (0 : ℝ)

/-- **Figure 1 (Middle, Backward Asymptotic Limit)**: $\lim_{\xi \to -\infty} \phi(\xi) = -\infty$
for $b = 1$ (and hence also $b = -1$). -/
theorem fig1_prop4Phi_tendsto_atBot :
    Filter.Tendsto (prop4Phi 1 1 1 1 0 0) Filter.atBot Filter.atBot := by
  have heq : prop4Phi 1 1 1 1 0 0 = fun ξ ↦
      (5 * 1 / (2 * 1)) * Real.log (Real.lambertW (Real.exp ((4 / 25 : ℝ) * ξ)) /
        (1 + Real.lambertW (Real.exp ((4 / 25 : ℝ) * ξ)))) + 0 := by
    ext ξ
    dsimp only [prop4Phi]
    rw [fig1_arg_eq]
  rw [heq]
  have hlin : Filter.Tendsto (fun ξ : ℝ ↦ (4 / 25 : ℝ) * ξ) Filter.atBot Filter.atBot :=
    Filter.Tendsto.const_mul_atBot (by norm_num) Filter.tendsto_id
  have hexp : Filter.Tendsto (fun ξ : ℝ ↦ Real.exp ((4 / 25 : ℝ) * ξ))
      Filter.atBot (nhds 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hW0 : Filter.Tendsto Real.lambertW (nhds 0) (nhds 0) := by
    simpa [Real.lambertW_zero] using
      (Real.continuousAt_lambertW (neg_lt_zero.mpr (Real.exp_pos (-1)))).tendsto
  have hW : Filter.Tendsto (fun ξ : ℝ ↦ Real.lambertW (Real.exp ((4 / 25 : ℝ) * ξ)))
      Filter.atBot (nhds 0) :=
    hW0.comp hexp
  have h1W : Filter.Tendsto (fun ξ : ℝ ↦ 1 + Real.lambertW (Real.exp ((4 / 25 : ℝ) * ξ)))
      Filter.atBot (nhds (1 + 0)) :=
    tendsto_const_nhds.add hW
  have hdiv : Filter.Tendsto
      (fun ξ : ℝ ↦ Real.lambertW (Real.exp ((4 / 25 : ℝ) * ξ)) /
        (1 + Real.lambertW (Real.exp ((4 / 25 : ℝ) * ξ))))
      Filter.atBot (nhds (0 / (1 + 0))) :=
    hW.div h1W (by norm_num)
  rw [zero_div] at hdiv
  have hpos : ∀ᶠ ξ in Filter.atBot,
      Real.lambertW (Real.exp ((4 / 25 : ℝ) * ξ)) /
        (1 + Real.lambertW (Real.exp ((4 / 25 : ℝ) * ξ))) ∈ Set.Ioi (0 : ℝ) :=
    Filter.Eventually.of_forall fun ξ ↦ by
      have hQ : 0 < Real.lambertW (Real.exp ((4 / 25 : ℝ) * ξ)) :=
        Real.lambertW_pos (Real.exp_pos _)
      exact div_pos hQ (by linarith)
  have hwithin : Filter.Tendsto
      (fun ξ : ℝ ↦ Real.lambertW (Real.exp ((4 / 25 : ℝ) * ξ)) /
        (1 + Real.lambertW (Real.exp ((4 / 25 : ℝ) * ξ))))
      Filter.atBot (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdiv hpos
  have hlog : Filter.Tendsto
      (fun ξ : ℝ ↦ Real.log (Real.lambertW (Real.exp ((4 / 25 : ℝ) * ξ)) /
        (1 + Real.lambertW (Real.exp ((4 / 25 : ℝ) * ξ)))))
      Filter.atBot Filter.atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hwithin
  have hmul : Filter.Tendsto
      (fun ξ : ℝ ↦ (5 * 1 / (2 * 1) : ℝ) *
        Real.log (Real.lambertW (Real.exp ((4 / 25 : ℝ) * ξ)) /
          (1 + Real.lambertW (Real.exp ((4 / 25 : ℝ) * ξ)))))
      Filter.atBot Filter.atBot :=
    Filter.Tendsto.const_mul_atBot (by norm_num) hlog
  simpa using hmul

/-! ### Verified Typographical Discrepancy Counterexamples -/

/-- **Formalization Note 1 Counterexample (Proposition 2, Eq. (17))**: At
$\tau_R = 1, \alpha = 1, \beta = 2, a = 1$, using the printed $\varepsilon_{\mathrm{print}} =
\frac{4 a^2 \tau_R^2 \alpha^2 \beta^2}{(\alpha^2 + 4\beta^2)^2}$ (with $\beta^2$ in the numerator
instead of $\beta$) violates the reduced amplitude ODE (Eq. (8)) for `prop2Rho 1 1 2 1 0`
at $\xi = 0$. -/
theorem erratum_prop2_printed_eps_counterexample :
    ¬ IsReducedAmplitudeODE 1 1 2 (prop2Gamma 1 1 2 1) (prop2Delta 1 1 2 1)
      (4 * 1 ^ 2 * 1 ^ 2 * 1 ^ 2 * 2 ^ 2 / (1 ^ 2 + 4 * 2 ^ 2) ^ 2) (prop2Lam 1 1 2)
      (prop2Rho 1 1 2 1 0) := by
  rw [isReducedAmplitudeODE_def]
  intro hbad
  obtain ⟨_, _, hres_bad⟩ := hbad 0
  have heq_fn : prop2Rho 1 1 2 1 0 = generalKinkRho 1 (-2 * 1) (prop2C 1 1 2) 0 := by
    ext η
    exact prop2Rho_eq_generalKinkRho 1 1 2 1 0 η
  have hcub : IsCubicConstraint 1 (-2 * 1) (prop2C 1 1 2) (prop2Rho 1 1 2 1 0) := by
    rw [heq_fn]
    exact isCubicConstraint_generalKinkRho 1 (-2 * 1) (prop2C 1 1 2) 0
  have hder : deriv (prop2Rho 1 1 2 1 0) 0 =
      prop2C 1 1 2 * (1 - prop2Rho 1 1 2 1 0 0) ^ 2 * (-2 * 1 - prop2Rho 1 1 2 1 0 0) :=
    ((isCubicConstraint_def _ _ _ _).mp hcub 0).2
  have hval : prop2Rho 1 1 2 1 0 0 = 1 * (1 - 3 / (1 + Real.lambertW 1)) := by
    dsimp only [prop2Rho]
    simp only [mul_zero, zero_sub, neg_zero, Real.exp_zero]
  set w := Real.lambertW 1
  have hw0 : 0 < w := Real.lambertW_pos zero_lt_one
  have hw_lt : w < 3 / 5 := by
    by_contra hge
    push Not at hge
    have hexp1 : (13 / 10 : ℝ) ≤ Real.exp (3 / 10) := by
      linarith [Real.add_one_le_exp (3 / 10 : ℝ)]
    have hexp2 : (169 / 100 : ℝ) ≤ Real.exp (3 / 5) := by
      have hsplit : Real.exp (3 / 5 : ℝ) = Real.exp (3 / 10) * Real.exp (3 / 10) := by
        rw [← Real.exp_add]
        norm_num
      rw [hsplit]
      nlinarith
    have hexp_mono : Real.exp (3 / 5) ≤ Real.exp w := Real.exp_le_exp.mpr hge
    have hw_mul : w * Real.exp w = 1 :=
      Real.lambertW_mul_exp (by linarith [Real.exp_pos (-1 : ℝ)])
    nlinarith
  have h1w : 1 + w ≠ 0 := by linarith
  rw [(secondDeriv_of_isCubicConstraint hcub 0).2, hder, hval] at hres_bad
  dsimp only [prop2C, prop2Gamma, prop2Delta, prop2Lam] at hres_bad
  field_simp [h1w] at hres_bad
  ring_nf at hres_bad
  have hw2 : 0 < w ^ 2 := sq_pos_of_pos hw0
  have hw2_lt : w ^ 2 < 9 / 25 := by nlinarith
  have hw3_lt : w ^ 3 < 27 / 125 := by nlinarith
  have hw4_pos : 0 < w ^ 4 := by positivity
  have hw5_lt : w ^ 5 < 243 / 3125 := by nlinarith
  linarith

/-- **Formalization Note 2 Counterexample (Proposition 3, Eq. (21))**: At
$\tau_R = 1, \alpha = 1, \beta = 1, a = 2$, using the printed $\varepsilon_{\mathrm{print}} =
-\frac{124 a^2 \tau_R^2 a^2 \beta}{25(\alpha^2 + 4\beta^2)^2}$ (with $a^2$ in place of $\alpha^2$)
violates the reduced amplitude ODE (Eq. (8)) for `prop3Rho 1 1 1 2 0` at $\xi = 0$. -/
theorem erratum_prop3_printed_eps_counterexample :
    ¬ IsReducedAmplitudeODE 1 1 1 (prop3Gamma 1 1 1 2) (prop3Delta 1 1 1 2)
      (-124 * 2 ^ 2 * 1 ^ 2 * 2 ^ 2 * 1 / (25 * (1 ^ 2 + 4 * 1 ^ 2) ^ 2)) (prop3Lam 1 1 1)
      (prop3Rho 1 1 1 2 0) := by
  rw [isReducedAmplitudeODE_def]
  intro hbad
  have hgood := (isReducedAmplitudeODE_def _ _ _ _ _ _ _ _).mp
    (isReducedAmplitudeODE_prop3Rho (τ_R := 1) (α := 1) (β := 1) (a := 2) (ξ₀ := 0)
      one_ne_zero one_ne_zero one_ne_zero)
  obtain ⟨_, _, hres_bad⟩ := hbad 0
  obtain ⟨_, _, hres_good⟩ := hgood 0
  have hsub := sub_eq_zero.mpr (hres_bad.trans hres_good.symm)
  have heq_fn : prop3Rho 1 1 1 2 0 = generalKinkRho 2 0 (prop3C 1 1 1) 0 := by
    ext η
    exact prop3Rho_eq_generalKinkRho 1 1 1 2 0 η
  have hder : deriv (prop3Rho 1 1 1 2 0) 0 =
      prop3C 1 1 1 * (2 - prop3Rho 1 1 1 2 0 0) ^ 2 * (0 - prop3Rho 1 1 1 2 0 0) := by
    rw [heq_fn]
    exact (hasDerivAt_generalKinkRho 2 0 (prop3C 1 1 1) 0 0).deriv
  have hval : prop3Rho 1 1 1 2 0 0 = 2 * (1 - 1 / (1 + Real.lambertW 1)) := by
    dsimp only [prop3Rho]
    simp only [mul_zero, zero_sub, neg_zero, Real.exp_zero]
  set w := Real.lambertW 1
  have hw0 : 0 < w := Real.lambertW_pos zero_lt_one
  have hw1 : w < 1 := Real.lambertW_lt_self zero_lt_one
  have h1w : 1 + w ≠ 0 := by linarith
  rw [hder, hval] at hsub
  dsimp only [prop3C, prop3Gamma, prop3Delta, prop3Eps, prop3Lam] at hsub
  field_simp [h1w] at hsub
  ring_nf at hsub
  have hw2 : 0 < w ^ 2 := sq_pos_of_pos hw0
  have hw2_lt : w ^ 2 < w := by nlinarith
  have hw3_lt : w ^ 3 < w ^ 2 := by nlinarith
  have hw4_pos : 0 < w ^ 4 := by positivity
  nlinarith

/-- **Formalization Note 3 Counterexample (Appendix, Eq. (A8))**: For $a = 1, b = -1,
c = -4/25, \xi_0 = 0$, the printed antiderivative formula
$-\frac{1}{c(a - b)^2}(a^2 + \ln[Q(\xi)^{b^2}/(1 + Q(\xi))^{(a - b)^2}])$ (missing the factor
$Q(\xi)$ multiplying $a^2$) does not have derivative equal to `generalKinkRho a b c ξ₀ ξ ^ 2` at
$\xi = 0$. -/
theorem erratum_appendix_int_counterexample :
    deriv (fun ξ ↦
      -(1 / ((-4 / 25 : ℝ) * (1 - -1) ^ 2)) *
        (1 ^ 2 + Real.log (lambertQ 1 (-1) (-4 / 25) 0 ξ ^ ((-1 : ℝ) ^ 2) /
          (1 + lambertQ 1 (-1) (-4 / 25) 0 ξ) ^ ((1 - -1 : ℝ) ^ 2)))) 0 ≠
      generalKinkRho 1 (-1) (-4 / 25) 0 0 ^ 2 := by
  have hfun :
      (fun ξ ↦ -(1 / ((-4 / 25 : ℝ) * (1 - -1) ^ 2)) *
        (1 ^ 2 + Real.log (lambertQ 1 (-1) (-4 / 25) 0 ξ ^ ((-1 : ℝ) ^ 2) /
          (1 + lambertQ 1 (-1) (-4 / 25) 0 ξ) ^ ((1 - -1 : ℝ) ^ 2)))) =
      fun ξ ↦ generalKinkSqAntideriv 1 (-1) (-4 / 25) 0 ξ +
        (25 / 16) * (1 - lambertQ 1 (-1) (-4 / 25) 0 ξ) := by
    ext ξ
    dsimp only [generalKinkSqAntideriv]
    norm_num
    ring
  rw [hfun]
  have h1 : HasDerivAt (generalKinkSqAntideriv 1 (-1) (-4 / 25) 0)
      (generalKinkRho 1 (-1) (-4 / 25) 0 0 ^ 2) 0 :=
    hasDerivAt_generalKinkSqAntideriv (by norm_num) (by norm_num) 0 0
  have h2 : HasDerivAt (fun ξ ↦ (25 / 16 : ℝ) * (1 - lambertQ 1 (-1) (-4 / 25) 0 ξ))
      ((25 / 16 : ℝ) *
        (-(-(-4 / 25 : ℝ) * (1 - -1) ^ 2 * lambertQ 1 (-1) (-4 / 25) 0 0 /
          (1 + lambertQ 1 (-1) (-4 / 25) 0 0)))) 0 :=
    ((hasDerivAt_lambertQ 1 (-1) (-4 / 25) 0 0).const_sub 1).const_mul (25 / 16)
  rw [(h1.fun_add h2).deriv]
  have hQ0 : 0 < lambertQ 1 (-1) (-4 / 25) 0 0 := lambertQ_pos 1 (-1) (-4 / 25) 0 0
  have hQ1 : 0 < 1 + lambertQ 1 (-1) (-4 / 25) 0 0 := by linarith
  have hneg : (25 / 16 : ℝ) *
      (-(-(-4 / 25 : ℝ) * (1 - -1) ^ 2 * lambertQ 1 (-1) (-4 / 25) 0 0 /
        (1 + lambertQ 1 (-1) (-4 / 25) 0 0))) < 0 := by
    have hpos : 0 < (25 / 16 : ℝ) *
        (-(-4 / 25 : ℝ) * (1 - -1) ^ 2 * lambertQ 1 (-1) (-4 / 25) 0 0 /
          (1 + lambertQ 1 (-1) (-4 / 25) 0 0)) := by
      positivity
    linarith
  linarith

/-- **Formalization Note 3 Counterexample with Arbitrary Integration Constant (Appendix,
Eq. (A8))**: For $a = 1, b = -1, c = -4/25, \xi_0 = 0$ and any additive integration constant
$C \in \mathbb{R}$, the derivative of the printed antiderivative formula plus $C$ at $\xi = 0$
still differs from `generalKinkRho 1 (-1) (-4 / 25) 0 0 ^ 2`. -/
theorem erratum_appendix_int_counterexample_const (C : ℝ) :
    deriv (fun ξ ↦
      -(1 / ((-4 / 25 : ℝ) * (1 - -1) ^ 2)) *
        (1 ^ 2 + Real.log (lambertQ 1 (-1) (-4 / 25) 0 ξ ^ ((-1 : ℝ) ^ 2) /
          (1 + lambertQ 1 (-1) (-4 / 25) 0 ξ) ^ ((1 - -1 : ℝ) ^ 2))) + C) 0 ≠
      generalKinkRho 1 (-1) (-4 / 25) 0 0 ^ 2 := by
  rw [deriv_add_const]
  exact erratum_appendix_int_counterexample

end Papers.arxiv_2304_07271
