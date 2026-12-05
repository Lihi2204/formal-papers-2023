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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Lambert $W$-Kink Solutions: Propositions 1 and 2

This module formalizes Propositions 1 and 2 of Section 4 of `arXiv:2304.07271v1` (together with
the Remark on the Nisha et al. 2020 sub-case), proving compatibility between the cubic constraint
and the reduced amplitude ODE, verifying the explicit Lambert $W$-kink amplitude and phase
formulas, and establishing global classical solutions to the cubic-quintic complex
Ginzburg-Landau PDE on $\mathbb{R}^2$.

## Main declarations

* `Papers.arxiv_2304_07271.prop1C`, `Papers.arxiv_2304_07271.prop1Lam`,
  `Papers.arxiv_2304_07271.prop1Eps`, `Papers.arxiv_2304_07271.prop1Gamma`,
  `Papers.arxiv_2304_07271.prop1Delta`, `Papers.arxiv_2304_07271.prop1Rho`,
  `Papers.arxiv_2304_07271.prop1Phi`: parameter family and exact Lambert $W$-kink solution for
  Proposition 1 ($b = -a$).
* `Papers.arxiv_2304_07271.prop1Rho_eq_generalKinkRho`,
  `Papers.arxiv_2304_07271.prop1Phi_eq_generalKinkPhi`,
  `Papers.arxiv_2304_07271.isCubicCompatibilityParams_prop1`,
  `Papers.arxiv_2304_07271.isReducedAmplitudeODE_of_prop1`,
  `Papers.arxiv_2304_07271.isReducedAmplitudeODE_prop1Rho`,
  `Papers.arxiv_2304_07271.isPhaseConstraint_prop1Phi`,
  `Papers.arxiv_2304_07271.isCCQGLESolution_prop1U`,
  `Papers.arxiv_2304_07271.nisha_subcase_relation`,
  `Papers.arxiv_2304_07271.nisha_subcase_relation_iff`,
  `Papers.arxiv_2304_07271.prop1_nonvacuity`: Appendix bridges, compatibility, phase
  constraint, global PDE solution, Nisha et al. (2020) parameter relation, and non-vacuity
  witness for Proposition 1.
* `Papers.arxiv_2304_07271.prop2C`, `Papers.arxiv_2304_07271.prop2Lam`,
  `Papers.arxiv_2304_07271.prop2Eps`, `Papers.arxiv_2304_07271.prop2Gamma`,
  `Papers.arxiv_2304_07271.prop2Delta`, `Papers.arxiv_2304_07271.prop2Rho`,
  `Papers.arxiv_2304_07271.prop2Phi`: parameter family and exact Lambert $W$-kink solution for
  Proposition 2 ($b = -2a$).
* `Papers.arxiv_2304_07271.prop2Rho_eq_generalKinkRho`,
  `Papers.arxiv_2304_07271.prop2Phi_eq_generalKinkPhi`,
  `Papers.arxiv_2304_07271.isCubicCompatibilityParams_prop2`,
  `Papers.arxiv_2304_07271.isReducedAmplitudeODE_of_prop2`,
  `Papers.arxiv_2304_07271.isReducedAmplitudeODE_prop2Rho`,
  `Papers.arxiv_2304_07271.isPhaseConstraint_prop2Phi`,
  `Papers.arxiv_2304_07271.isCCQGLESolution_prop2U`,
  `Papers.arxiv_2304_07271.prop2_nonvacuity`: Appendix bridges, compatibility, phase
  constraint, global PDE solution, and non-vacuity witness for Proposition 2.

## Source correspondence

* `VMVassilev_arXiv_article-2023.tex` (`arXiv:2304.07271v1`):
  - Section 4, Proposition 1 (Eqs. (12)–(15)) and Remark on Nisha et al. (2020).
  - Section 4, Proposition 2 (Eqs. (16)–(19)).

## Formalization notes

* Section 4, Proposition 2, Eq. (17): the printed formula for $\varepsilon$ has $\beta^2$ in the
  numerator instead of $\beta$; `prop2Eps` uses the linear factor $\beta$ required for
  compatibility with the reduced amplitude ODE (Eq. (8)).
-/

public section

namespace Papers.arxiv_2304_07271

private lemma denom_ne_zero_of_ne (α : ℝ) {β : ℝ} (hβ : β ≠ 0) : α ^ 2 + 4 * β ^ 2 ≠ 0 := by
  have h1 : 0 ≤ α ^ 2 := sq_nonneg α
  have h2 : 0 < 4 * β ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hβ)
  linarith

/-! ### Proposition 1 ($b = -a$) -/

/-- Cubic constraint coefficient $c = -\frac{4\tau_R\alpha}{5(\alpha^2 + 4\beta^2)}$ in
Proposition 1. -/
@[expose] noncomputable def prop1C (τ_R α β : ℝ) : ℝ :=
  -4 * τ_R * α / (5 * (α ^ 2 + 4 * β ^ 2))

/-- Quintic dispersion parameter $\lambda$ in Proposition 1. -/
@[expose] noncomputable def prop1Lam (τ_R α β : ℝ) : ℝ :=
  2 * τ_R ^ 2 * α * (8 * α ^ 2 + 25 * β ^ 2) / (25 * (α ^ 2 + 4 * β ^ 2) ^ 2)

/-- Cubic nonlinear gain/loss parameter $\varepsilon$ in Proposition 1. -/
@[expose] noncomputable def prop1Eps (τ_R α β a : ℝ) : ℝ :=
  -44 * a ^ 2 * τ_R ^ 2 * α ^ 2 * β / (25 * (α ^ 2 + 4 * β ^ 2) ^ 2)

/-- Cubic Kerr parameter $\gamma$ in Proposition 1. -/
@[expose] noncomputable def prop1Gamma (τ_R α β a : ℝ) : ℝ :=
  -8 * a ^ 2 * τ_R ^ 2 * α * (4 * α ^ 2 + 5 * β ^ 2) / (25 * (α ^ 2 + 4 * β ^ 2) ^ 2)

/-- Linear loss/gain parameter $\delta$ in Proposition 1. -/
@[expose] noncomputable def prop1Delta (τ_R α β a : ℝ) : ℝ :=
  a ^ 4 * τ_R ^ 2 * α ^ 2 * (α ^ 2 + 32 * β ^ 2) / (25 * β * (α ^ 2 + 4 * β ^ 2) ^ 2)

/-- Lambert $W$-kink amplitude $\rho(\xi) = a(1 - 2/(1 + W_0(\exp(-4 c a^2 \xi - \xi_0))))$ in
Proposition 1. -/
@[expose] noncomputable def prop1Rho (τ_R α β a ξ₀ ξ : ℝ) : ℝ :=
  a * (1 - 2 / (1 + Real.lambertW (Real.exp (-4 * prop1C τ_R α β * a ^ 2 * ξ - ξ₀))))

/-- Chirped phase $\phi(\xi)$ in Proposition 1. -/
@[expose] noncomputable def prop1Phi (τ_R α β a ξ₀ φ₀ ξ : ℝ) : ℝ :=
  let Q := Real.lambertW (Real.exp (-4 * prop1C τ_R α β * a ^ 2 * ξ - ξ₀));
  -(5 * β / (8 * α)) * (Real.log ((1 + Q) ^ 4 / Q) - Q) +
    a ^ 2 * τ_R * α ^ 2 / (5 * β * (α ^ 2 + 4 * β ^ 2)) * ξ + φ₀

/-- Equivalence of `prop1Rho` with `generalKinkRho a (-a) (prop1C τ_R α β) ξ₀`. -/
theorem prop1Rho_eq_generalKinkRho (τ_R α β a ξ₀ ξ : ℝ) :
    prop1Rho τ_R α β a ξ₀ ξ = generalKinkRho a (-a) (prop1C τ_R α β) ξ₀ ξ := by
  have harg : -4 * prop1C τ_R α β * a ^ 2 * ξ - ξ₀ =
      -prop1C τ_R α β * (a - -a) ^ 2 * ξ - ξ₀ := by ring
  have hQ : 0 < Real.lambertW (Real.exp (-prop1C τ_R α β * (a - -a) ^ 2 * ξ - ξ₀)) :=
    Real.lambertW_pos (Real.exp_pos _)
  have h1 : 1 + Real.lambertW (Real.exp (-prop1C τ_R α β * (a - -a) ^ 2 * ξ - ξ₀)) ≠ 0 := by
    linarith
  simp only [prop1Rho, generalKinkRho_apply, lambertQ_apply, lambertArg_apply, harg]
  field_simp [h1]
  ring

/-- Equivalence of `prop1Phi` with the general Appendix phase reconstruction `generalKinkPhi`
for $b = -a$ and $a \neq 0$. -/
theorem prop1Phi_eq_generalKinkPhi {τ_R α β a : ℝ}
    (hτ : τ_R ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) (ha : a ≠ 0) (ξ₀ φ₀ ξ : ℝ) :
    prop1Phi τ_R α β a ξ₀ φ₀ ξ =
      generalKinkPhi τ_R α β (prop1Gamma τ_R α β a) (prop1Eps τ_R α β a) a (-a)
        (prop1C τ_R α β) ξ₀ φ₀ ξ := by
  have hD := denom_ne_zero_of_ne α hβ
  have harg : -4 * prop1C τ_R α β * a ^ 2 * ξ - ξ₀ =
      -prop1C τ_R α β * (a - -a) ^ 2 * ξ - ξ₀ := by ring
  rw [generalKinkPhi_apply, phaseFromSqAntideriv_apply, generalKinkSqAntideriv_eq_expanded]
  dsimp only [prop1Phi]
  have hQ_eq : Real.lambertW (Real.exp (-4 * prop1C τ_R α β * a ^ 2 * ξ - ξ₀)) =
      lambertQ a (-a) (prop1C τ_R α β) ξ₀ ξ := by
    simp only [lambertQ_apply, lambertArg_apply, harg]
  have hQ : 0 < lambertQ a (-a) (prop1C τ_R α β) ξ₀ ξ :=
    lambertQ_pos a (-a) (prop1C τ_R α β) ξ₀ ξ
  have hQ1 : 0 < 1 + lambertQ a (-a) (prop1C τ_R α β) ξ₀ ξ := by linarith
  rw [hQ_eq, Real.log_div (pow_pos hQ1 4).ne' hQ.ne', Real.log_pow]
  push_cast
  dsimp only [prop1C, prop1Gamma, prop1Eps]
  field_simp [hτ, hα, hβ, ha, hD]
  ring

/-- **Proposition 1 (Six-Equation Algebraic Compatibility)**: For $\tau_R, \alpha, \beta \neq 0$,
the parameters of Proposition 1 satisfy all six quintic compatibility equations
`IsCubicCompatibilityParams`. -/
theorem isCubicCompatibilityParams_prop1 {τ_R α β : ℝ}
    (hτ : τ_R ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) (a : ℝ) :
    IsCubicCompatibilityParams τ_R α β (prop1Gamma τ_R α β a) (prop1Delta τ_R α β a)
      (prop1Eps τ_R α β a) (prop1Lam τ_R α β) a (-a) (prop1C τ_R α β) := by
  have hD := denom_ne_zero_of_ne α hβ
  rw [isCubicCompatibilityParams_def]
  dsimp only [prop1C, prop1Gamma, prop1Delta, prop1Eps, prop1Lam]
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

/-- **Proposition 1 (ODE Compatibility)**: Under the parameter relations of Proposition 1,
any solution $\rho$ of the cubic differential constraint with $b = -a$ and
$c = -\frac{4\tau_R\alpha}{5(\alpha^2 + 4\beta^2)}$ solves the reduced amplitude ODE. -/
theorem isReducedAmplitudeODE_of_prop1 {τ_R α β a : ℝ}
    (hτ : τ_R ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) {ρ : ℝ → ℝ}
    (hcub : IsCubicConstraint a (-a) (prop1C τ_R α β) ρ) :
    IsReducedAmplitudeODE τ_R α β (prop1Gamma τ_R α β a) (prop1Delta τ_R α β a)
      (prop1Eps τ_R α β a) (prop1Lam τ_R α β) ρ := by
  have hD := denom_ne_zero_of_ne α hβ
  rw [isReducedAmplitudeODE_def]
  intro ξ
  obtain ⟨hρξ, hρ'eq⟩ := (isCubicConstraint_def _ _ _ _).mp hcub ξ
  obtain ⟨hρ'ξ, hρ''eq⟩ := secondDeriv_of_isCubicConstraint hcub ξ
  refine ⟨hρξ, hρ'ξ, ?_⟩
  apply mul_left_cancel₀ hτ
  rw [mul_zero, hρ''eq, hρ'eq]
  dsimp only [prop1C, prop1Gamma, prop1Delta, prop1Eps, prop1Lam]
  field_simp [hα, hβ, hD]
  ring

/-- **Proposition 1 (Explicit Amplitude Solution)**: `prop1Rho` solves both the cubic
differential constraint and the reduced amplitude ODE on $\mathbb{R}$. -/
theorem isReducedAmplitudeODE_prop1Rho {τ_R α β a ξ₀ : ℝ}
    (hτ : τ_R ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) :
    IsReducedAmplitudeODE τ_R α β (prop1Gamma τ_R α β a) (prop1Delta τ_R α β a)
      (prop1Eps τ_R α β a) (prop1Lam τ_R α β) (prop1Rho τ_R α β a ξ₀) := by
  have heq : prop1Rho τ_R α β a ξ₀ = generalKinkRho a (-a) (prop1C τ_R α β) ξ₀ := by
    ext ξ
    exact prop1Rho_eq_generalKinkRho τ_R α β a ξ₀ ξ
  rw [heq]
  exact isReducedAmplitudeODE_of_prop1 hτ hα hβ
    (isCubicConstraint_generalKinkRho a (-a) (prop1C τ_R α β) ξ₀)

/-- **Proposition 1 (Explicit Phase Constraint)**: `prop1Phi` satisfies the phase differential
constraint with `prop1Rho` for all real $a, \xi_0, \phi_0$ and $\tau_R, \alpha, \beta \neq 0$. -/
theorem isPhaseConstraint_prop1Phi {τ_R α β a ξ₀ φ₀ : ℝ}
    (hτ : τ_R ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) :
    IsPhaseConstraint τ_R α β (prop1Gamma τ_R α β a) (prop1Eps τ_R α β a)
      (prop1Rho τ_R α β a ξ₀) (prop1Phi τ_R α β a ξ₀ φ₀) := by
  have hD := denom_ne_zero_of_ne α hβ
  have harg_eq : ∀ η, -4 * prop1C τ_R α β * a ^ 2 * η - ξ₀ =
      -prop1C τ_R α β * (a - -a) ^ 2 * η - ξ₀ := fun η ↦ by ring
  have heq : prop1Phi τ_R α β a ξ₀ φ₀ = fun η ↦
      -(5 * β / (8 * α)) *
        (4 * Real.log (1 + lambertQ a (-a) (prop1C τ_R α β) ξ₀ η) -
          Real.log (lambertQ a (-a) (prop1C τ_R α β) ξ₀ η) -
          lambertQ a (-a) (prop1C τ_R α β) ξ₀ η) +
        a ^ 2 * τ_R * α ^ 2 / (5 * β * (α ^ 2 + 4 * β ^ 2)) * η + φ₀ := by
    ext η
    have hQ : 0 < lambertQ a (-a) (prop1C τ_R α β) ξ₀ η :=
      lambertQ_pos a (-a) (prop1C τ_R α β) ξ₀ η
    have hQ1 : 0 < 1 + lambertQ a (-a) (prop1C τ_R α β) ξ₀ η := by linarith
    dsimp only [prop1Phi]
    have hQ_eq : Real.lambertW (Real.exp (-4 * prop1C τ_R α β * a ^ 2 * η - ξ₀)) =
        lambertQ a (-a) (prop1C τ_R α β) ξ₀ η := by
      simp only [lambertQ_apply, lambertArg_apply, harg_eq]
    rw [hQ_eq, Real.log_div (pow_pos hQ1 4).ne' hQ.ne', Real.log_pow]
    push_cast
    ring
  rw [isPhaseConstraint_def]
  intro ξ
  rw [heq]
  have hQ := hasDerivAt_lambertQ a (-a) (prop1C τ_R α β) ξ₀ ξ
  have hQpos : 0 < lambertQ a (-a) (prop1C τ_R α β) ξ₀ ξ :=
    lambertQ_pos a (-a) (prop1C τ_R α β) ξ₀ ξ
  have hQ1pos : 0 < 1 + lambertQ a (-a) (prop1C τ_R α β) ξ₀ ξ := by linarith
  have hlog1 : HasDerivAt (fun η ↦ Real.log (1 + lambertQ a (-a) (prop1C τ_R α β) ξ₀ η))
      ((-prop1C τ_R α β * (a - -a) ^ 2 * lambertQ a (-a) (prop1C τ_R α β) ξ₀ ξ /
          (1 + lambertQ a (-a) (prop1C τ_R α β) ξ₀ ξ)) /
        (1 + lambertQ a (-a) (prop1C τ_R α β) ξ₀ ξ)) ξ :=
    (hQ.const_add 1).log hQ1pos.ne'
  have hlog0 : HasDerivAt (fun η ↦ Real.log (lambertQ a (-a) (prop1C τ_R α β) ξ₀ η))
      ((-prop1C τ_R α β * (a - -a) ^ 2 * lambertQ a (-a) (prop1C τ_R α β) ξ₀ ξ /
          (1 + lambertQ a (-a) (prop1C τ_R α β) ξ₀ ξ)) /
        lambertQ a (-a) (prop1C τ_R α β) ξ₀ ξ) ξ :=
    hQ.log hQpos.ne'
  have hlin : HasDerivAt
      (fun η ↦ a ^ 2 * τ_R * α ^ 2 / (5 * β * (α ^ 2 + 4 * β ^ 2)) * η)
      (a ^ 2 * τ_R * α ^ 2 / (5 * β * (α ^ 2 + 4 * β ^ 2)) * 1) ξ :=
    (hasDerivAt_id ξ).const_mul _
  have htot := ((((((hlog1.const_mul 4).fun_sub hlog0).fun_sub hQ).const_mul
    (-(5 * β / (8 * α)))).fun_add hlin).add_const φ₀)
  refine ⟨htot.differentiableAt, ?_⟩
  rw [htot.deriv, prop1Rho_eq_generalKinkRho, generalKinkRho_apply]
  set Q := lambertQ a (-a) (prop1C τ_R α β) ξ₀ ξ
  have hQpos' : 0 < Q := hQpos
  have hQ1pos' : 0 < 1 + Q := hQ1pos
  have hQ3 : Q + 2 * Q ^ 2 + Q ^ 3 ≠ 0 := by positivity
  dsimp only [prop1C, prop1Gamma, prop1Eps]
  field_simp [hτ, hα, hβ, hD, hQpos'.ne', hQ1pos'.ne', hQ3]
  ring

/-- **Proposition 1 (Global PDE Solution)**: With $v$, $k$, $\mu$ determined by the reduced
parameter relations and $\gamma, \delta, \varepsilon, \lambda$ given by Proposition 1,
$U(x, t) = \rho(t - v x)\exp(i(\phi(t - v x) - k x))$ solves the cubic-quintic complex
Ginzburg-Landau equation on all of $\mathbb{R}^2$. -/
theorem isCCQGLESolution_prop1U {τ_R α β a ξ₀ φ₀ μ v k : ℝ}
    (hτ : τ_R ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hpar : IsReducedParameters τ_R α β (prop1Gamma τ_R α β a) (prop1Delta τ_R α β a)
      (prop1Eps τ_R α β a) μ (prop1Lam τ_R α β) v k) :
    IsCCQGLESolution τ_R α β (prop1Gamma τ_R α β a) (prop1Delta τ_R α β a)
      (prop1Eps τ_R α β a) μ (prop1Lam τ_R α β)
      (travelingAnsatz (prop1Rho τ_R α β a ξ₀) (prop1Phi τ_R α β a ξ₀ φ₀) v k) :=
  isCCQGLESolution_of_isReducedAmplitudeODE hτ hα hβ
    (isPhaseConstraint_prop1Phi hτ hα hβ) hpar
    (isReducedAmplitudeODE_prop1Rho hτ hα hβ)

/-- **Remark (Nisha et al. 2020 Sub-Case, Equivalence)**: In Proposition 1, setting
$\alpha = 1$ yields $c = -1$ if and only if $4\tau_R = 5(1 + 4\beta^2)$. -/
theorem nisha_subcase_relation_iff {τ_R β : ℝ} :
    prop1C τ_R 1 β = -1 ↔ 4 * τ_R = 5 * (1 + 4 * β ^ 2) := by
  have hD : 5 * (1 ^ 2 + 4 * β ^ 2) ≠ 0 := by
    have : 0 ≤ β ^ 2 := sq_nonneg β
    linarith
  dsimp only [prop1C]
  rw [div_eq_iff hD]
  constructor <;> intro h <;> linarith

/-- **Remark (Nisha et al. 2020 Sub-Case)**: In Proposition 1, setting $\alpha = 1$ and
$c = -1$ forces the additional parameter constraint $4\tau_R = 5(1 + 4\beta^2)$. -/
theorem nisha_subcase_relation {τ_R β : ℝ} (hc : prop1C τ_R 1 β = -1) :
    4 * τ_R = 5 * (1 + 4 * β ^ 2) :=
  nisha_subcase_relation_iff.mp hc

/-- **Proposition 1 (Non-Vacuity Witness)**: At $(\tau_R, \alpha, \beta, a, \xi_0, \phi_0) =
(1, 1, 1, 1, 0, 0)$ with $(\mu, v, k) = (2\lambda, 1/5, 23/1250)$, the parameter relations
hold jointly with a non-vanishing global PDE solution. -/
theorem prop1_nonvacuity :
    IsReducedParameters 1 1 1 (prop1Gamma 1 1 1 1) (prop1Delta 1 1 1 1)
      (prop1Eps 1 1 1 1) (2 * prop1Lam 1 1 1) (prop1Lam 1 1 1) (1 / 5) (23 / 1250) ∧
    IsCCQGLESolution 1 1 1 (prop1Gamma 1 1 1 1) (prop1Delta 1 1 1 1)
      (prop1Eps 1 1 1 1) (2 * prop1Lam 1 1 1) (prop1Lam 1 1 1)
      (travelingAnsatz (prop1Rho 1 1 1 1 0) (prop1Phi 1 1 1 1 0 0) (1 / 5) (23 / 1250)) ∧
    prop1Rho 1 1 1 1 0 0 ≠ 0 := by
  have hpar : IsReducedParameters 1 1 1 (prop1Gamma 1 1 1 1) (prop1Delta 1 1 1 1)
      (prop1Eps 1 1 1 1) (2 * prop1Lam 1 1 1) (prop1Lam 1 1 1) (1 / 5) (23 / 1250) := by
    rw [isReducedParameters_def]
    dsimp only [prop1Gamma, prop1Delta, prop1Eps, prop1Lam]
    norm_num
  refine ⟨hpar, isCCQGLESolution_prop1U one_ne_zero one_ne_zero one_ne_zero hpar, ?_⟩
  dsimp only [prop1Rho]
  simp only [mul_zero, zero_sub, neg_zero, Real.exp_zero]
  have hW : 0 < Real.lambertW 1 := Real.lambertW_pos zero_lt_one
  have hW_lt : Real.lambertW 1 < 1 := Real.lambertW_lt_self zero_lt_one
  have hgt : 1 < 2 / (1 + Real.lambertW 1) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  linarith

/-! ### Proposition 2 ($b = -2a$) -/

/-- Cubic constraint coefficient $c = -\frac{4\tau_R\alpha}{3(\alpha^2 + 4\beta^2)}$ in
Proposition 2. -/
@[expose] noncomputable def prop2C (τ_R α β : ℝ) : ℝ :=
  -4 * τ_R * α / (3 * (α ^ 2 + 4 * β ^ 2))

/-- Quintic dispersion parameter $\lambda$ in Proposition 2. -/
@[expose] noncomputable def prop2Lam (τ_R α β : ℝ) : ℝ :=
  2 * τ_R ^ 2 * α * β ^ 2 / (α ^ 2 + 4 * β ^ 2) ^ 2

/-- Cubic nonlinear gain/loss parameter $\varepsilon$ in Proposition 2 (with linear $\beta$ factor
in the numerator). -/
@[expose] noncomputable def prop2Eps (τ_R α β a : ℝ) : ℝ :=
  4 * a ^ 2 * τ_R ^ 2 * α ^ 2 * β / (α ^ 2 + 4 * β ^ 2) ^ 2

/-- Cubic Kerr parameter $\gamma$ in Proposition 2. -/
@[expose] noncomputable def prop2Gamma (τ_R α β a : ℝ) : ℝ :=
  -8 * a ^ 2 * τ_R ^ 2 * α * β ^ 2 / (α ^ 2 + 4 * β ^ 2) ^ 2

/-- Linear loss/gain parameter $\delta$ in Proposition 2. -/
@[expose] noncomputable def prop2Delta (τ_R α β a : ℝ) : ℝ :=
  a ^ 4 * τ_R ^ 2 * α ^ 4 / (β * (α ^ 2 + 4 * β ^ 2) ^ 2)

/-- Lambert $W$-kink amplitude $\rho(\xi) = a(1 - 3/(1 + W_0(\exp(-9 c a^2 \xi - \xi_0))))$ in
Proposition 2. -/
@[expose] noncomputable def prop2Rho (τ_R α β a ξ₀ ξ : ℝ) : ℝ :=
  a * (1 - 3 / (1 + Real.lambertW (Real.exp (-9 * prop2C τ_R α β * a ^ 2 * ξ - ξ₀))))

/-- Chirped phase $\phi(\xi)$ in Proposition 2. -/
@[expose] noncomputable def prop2Phi (τ_R α β a ξ₀ φ₀ ξ : ℝ) : ℝ :=
  let Q := Real.lambertW (Real.exp (-9 * prop2C τ_R α β * a ^ 2 * ξ - ξ₀));
  -(β / (6 * α)) * (Real.log ((1 + Q) ^ 9 / Q ^ 4) - Q) +
    a ^ 2 * τ_R * α ^ 2 / (β * (α ^ 2 + 4 * β ^ 2)) * ξ + φ₀

/-- Equivalence of `prop2Rho` with `generalKinkRho a (-2 * a) (prop2C τ_R α β) ξ₀`. -/
theorem prop2Rho_eq_generalKinkRho (τ_R α β a ξ₀ ξ : ℝ) :
    prop2Rho τ_R α β a ξ₀ ξ = generalKinkRho a (-2 * a) (prop2C τ_R α β) ξ₀ ξ := by
  have harg : -9 * prop2C τ_R α β * a ^ 2 * ξ - ξ₀ =
      -prop2C τ_R α β * (a - -2 * a) ^ 2 * ξ - ξ₀ := by ring
  have hQ : 0 < Real.lambertW (Real.exp (-prop2C τ_R α β * (a - -2 * a) ^ 2 * ξ - ξ₀)) :=
    Real.lambertW_pos (Real.exp_pos _)
  have h1 : 1 + Real.lambertW (Real.exp (-prop2C τ_R α β * (a - -2 * a) ^ 2 * ξ - ξ₀)) ≠ 0 := by
    linarith
  simp only [prop2Rho, generalKinkRho_apply, lambertQ_apply, lambertArg_apply, harg]
  field_simp [h1]
  ring

/-- Equivalence of `prop2Phi` with the general Appendix phase reconstruction `generalKinkPhi`
for $b = -2a$ and $a \neq 0$. -/
theorem prop2Phi_eq_generalKinkPhi {τ_R α β a : ℝ}
    (hτ : τ_R ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) (ha : a ≠ 0) (ξ₀ φ₀ ξ : ℝ) :
    prop2Phi τ_R α β a ξ₀ φ₀ ξ =
      generalKinkPhi τ_R α β (prop2Gamma τ_R α β a) (prop2Eps τ_R α β a) a (-2 * a)
        (prop2C τ_R α β) ξ₀ φ₀ ξ := by
  have hD := denom_ne_zero_of_ne α hβ
  have harg : -9 * prop2C τ_R α β * a ^ 2 * ξ - ξ₀ =
      -prop2C τ_R α β * (a - -2 * a) ^ 2 * ξ - ξ₀ := by ring
  rw [generalKinkPhi_apply, phaseFromSqAntideriv_apply, generalKinkSqAntideriv_eq_expanded]
  dsimp only [prop2Phi]
  have hQ_eq : Real.lambertW (Real.exp (-9 * prop2C τ_R α β * a ^ 2 * ξ - ξ₀)) =
      lambertQ a (-2 * a) (prop2C τ_R α β) ξ₀ ξ := by
    simp only [lambertQ_apply, lambertArg_apply, harg]
  have hQ : 0 < lambertQ a (-2 * a) (prop2C τ_R α β) ξ₀ ξ :=
    lambertQ_pos a (-2 * a) (prop2C τ_R α β) ξ₀ ξ
  have hQ1 : 0 < 1 + lambertQ a (-2 * a) (prop2C τ_R α β) ξ₀ ξ := by linarith
  rw [hQ_eq, Real.log_div (pow_pos hQ1 9).ne' (pow_pos hQ 4).ne', Real.log_pow, Real.log_pow]
  push_cast
  dsimp only [prop2C, prop2Gamma, prop2Eps]
  field_simp [hτ, hα, hβ, ha, hD]
  ring

/-- **Proposition 2 (Six-Equation Algebraic Compatibility)**: For $\tau_R, \alpha, \beta \neq 0$,
the parameters of Proposition 2 (with linear $\beta$ in $\varepsilon$) satisfy all six quintic
compatibility equations `IsCubicCompatibilityParams`. -/
theorem isCubicCompatibilityParams_prop2 {τ_R α β : ℝ}
    (hτ : τ_R ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) (a : ℝ) :
    IsCubicCompatibilityParams τ_R α β (prop2Gamma τ_R α β a) (prop2Delta τ_R α β a)
      (prop2Eps τ_R α β a) (prop2Lam τ_R α β) a (-2 * a) (prop2C τ_R α β) := by
  have hD := denom_ne_zero_of_ne α hβ
  rw [isCubicCompatibilityParams_def]
  dsimp only [prop2C, prop2Gamma, prop2Delta, prop2Eps, prop2Lam]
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

/-- **Proposition 2 (ODE Compatibility)**: Under the parameter relations of Proposition 2,
any solution $\rho$ of the cubic differential constraint with $b = -2a$ and
$c = -\frac{4\tau_R\alpha}{3(\alpha^2 + 4\beta^2)}$ solves the reduced amplitude ODE. -/
theorem isReducedAmplitudeODE_of_prop2 {τ_R α β a : ℝ}
    (hτ : τ_R ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) {ρ : ℝ → ℝ}
    (hcub : IsCubicConstraint a (-2 * a) (prop2C τ_R α β) ρ) :
    IsReducedAmplitudeODE τ_R α β (prop2Gamma τ_R α β a) (prop2Delta τ_R α β a)
      (prop2Eps τ_R α β a) (prop2Lam τ_R α β) ρ := by
  have hD := denom_ne_zero_of_ne α hβ
  rw [isReducedAmplitudeODE_def]
  intro ξ
  obtain ⟨hρξ, hρ'eq⟩ := (isCubicConstraint_def _ _ _ _).mp hcub ξ
  obtain ⟨hρ'ξ, hρ''eq⟩ := secondDeriv_of_isCubicConstraint hcub ξ
  refine ⟨hρξ, hρ'ξ, ?_⟩
  apply mul_left_cancel₀ hτ
  rw [mul_zero, hρ''eq, hρ'eq]
  dsimp only [prop2C, prop2Gamma, prop2Delta, prop2Eps, prop2Lam]
  field_simp [hα, hβ, hD]
  ring

/-- **Proposition 2 (Explicit Amplitude Solution)**: `prop2Rho` solves both the cubic
differential constraint and the reduced amplitude ODE on $\mathbb{R}$. -/
theorem isReducedAmplitudeODE_prop2Rho {τ_R α β a ξ₀ : ℝ}
    (hτ : τ_R ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) :
    IsReducedAmplitudeODE τ_R α β (prop2Gamma τ_R α β a) (prop2Delta τ_R α β a)
      (prop2Eps τ_R α β a) (prop2Lam τ_R α β) (prop2Rho τ_R α β a ξ₀) := by
  have heq : prop2Rho τ_R α β a ξ₀ = generalKinkRho a (-2 * a) (prop2C τ_R α β) ξ₀ := by
    ext ξ
    exact prop2Rho_eq_generalKinkRho τ_R α β a ξ₀ ξ
  rw [heq]
  exact isReducedAmplitudeODE_of_prop2 hτ hα hβ
    (isCubicConstraint_generalKinkRho a (-2 * a) (prop2C τ_R α β) ξ₀)

/-- **Proposition 2 (Explicit Phase Constraint)**: `prop2Phi` satisfies the phase differential
constraint with `prop2Rho` for all real $a, \xi_0, \phi_0$ and $\tau_R, \alpha, \beta \neq 0$. -/
theorem isPhaseConstraint_prop2Phi {τ_R α β a ξ₀ φ₀ : ℝ}
    (hτ : τ_R ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) :
    IsPhaseConstraint τ_R α β (prop2Gamma τ_R α β a) (prop2Eps τ_R α β a)
      (prop2Rho τ_R α β a ξ₀) (prop2Phi τ_R α β a ξ₀ φ₀) := by
  have hD := denom_ne_zero_of_ne α hβ
  have harg_eq : ∀ η, -9 * prop2C τ_R α β * a ^ 2 * η - ξ₀ =
      -prop2C τ_R α β * (a - -2 * a) ^ 2 * η - ξ₀ := fun η ↦ by ring
  have heq : prop2Phi τ_R α β a ξ₀ φ₀ = fun η ↦
      -(β / (6 * α)) *
        (9 * Real.log (1 + lambertQ a (-2 * a) (prop2C τ_R α β) ξ₀ η) -
          4 * Real.log (lambertQ a (-2 * a) (prop2C τ_R α β) ξ₀ η) -
          lambertQ a (-2 * a) (prop2C τ_R α β) ξ₀ η) +
        a ^ 2 * τ_R * α ^ 2 / (β * (α ^ 2 + 4 * β ^ 2)) * η + φ₀ := by
    ext η
    have hQ : 0 < lambertQ a (-2 * a) (prop2C τ_R α β) ξ₀ η :=
      lambertQ_pos a (-2 * a) (prop2C τ_R α β) ξ₀ η
    have hQ1 : 0 < 1 + lambertQ a (-2 * a) (prop2C τ_R α β) ξ₀ η := by linarith
    dsimp only [prop2Phi]
    have hQ_eq : Real.lambertW (Real.exp (-9 * prop2C τ_R α β * a ^ 2 * η - ξ₀)) =
        lambertQ a (-2 * a) (prop2C τ_R α β) ξ₀ η := by
      simp only [lambertQ_apply, lambertArg_apply, harg_eq]
    rw [hQ_eq, Real.log_div (pow_pos hQ1 9).ne' (pow_pos hQ 4).ne', Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [isPhaseConstraint_def]
  intro ξ
  rw [heq]
  have hQ := hasDerivAt_lambertQ a (-2 * a) (prop2C τ_R α β) ξ₀ ξ
  have hQpos : 0 < lambertQ a (-2 * a) (prop2C τ_R α β) ξ₀ ξ :=
    lambertQ_pos a (-2 * a) (prop2C τ_R α β) ξ₀ ξ
  have hQ1pos : 0 < 1 + lambertQ a (-2 * a) (prop2C τ_R α β) ξ₀ ξ := by linarith
  have hlog1 : HasDerivAt (fun η ↦ Real.log (1 + lambertQ a (-2 * a) (prop2C τ_R α β) ξ₀ η))
      ((-prop2C τ_R α β * (a - -2 * a) ^ 2 * lambertQ a (-2 * a) (prop2C τ_R α β) ξ₀ ξ /
          (1 + lambertQ a (-2 * a) (prop2C τ_R α β) ξ₀ ξ)) /
        (1 + lambertQ a (-2 * a) (prop2C τ_R α β) ξ₀ ξ)) ξ :=
    (hQ.const_add 1).log hQ1pos.ne'
  have hlog0 : HasDerivAt (fun η ↦ Real.log (lambertQ a (-2 * a) (prop2C τ_R α β) ξ₀ η))
      ((-prop2C τ_R α β * (a - -2 * a) ^ 2 * lambertQ a (-2 * a) (prop2C τ_R α β) ξ₀ ξ /
          (1 + lambertQ a (-2 * a) (prop2C τ_R α β) ξ₀ ξ)) /
        lambertQ a (-2 * a) (prop2C τ_R α β) ξ₀ ξ) ξ :=
    hQ.log hQpos.ne'
  have hlin : HasDerivAt
      (fun η ↦ a ^ 2 * τ_R * α ^ 2 / (β * (α ^ 2 + 4 * β ^ 2)) * η)
      (a ^ 2 * τ_R * α ^ 2 / (β * (α ^ 2 + 4 * β ^ 2)) * 1) ξ :=
    (hasDerivAt_id ξ).const_mul _
  have htot := ((((((hlog1.const_mul 9).fun_sub (hlog0.const_mul 4)).fun_sub hQ).const_mul
    (-(β / (6 * α)))).fun_add hlin).add_const φ₀)
  refine ⟨htot.differentiableAt, ?_⟩
  rw [htot.deriv, prop2Rho_eq_generalKinkRho, generalKinkRho_apply]
  set Q := lambertQ a (-2 * a) (prop2C τ_R α β) ξ₀ ξ
  have hQpos' : 0 < Q := hQpos
  have hQ1pos' : 0 < 1 + Q := hQ1pos
  have hQ3 : Q + 2 * Q ^ 2 + Q ^ 3 ≠ 0 := by positivity
  dsimp only [prop2C, prop2Gamma, prop2Eps]
  field_simp [hτ, hα, hβ, hD, hQpos'.ne', hQ1pos'.ne', hQ3]
  ring

/-- **Proposition 2 (Global PDE Solution)**: With $v$, $k$, $\mu$ determined by the reduced
parameter relations and $\gamma, \delta, \varepsilon, \lambda$ given by Proposition 2,
$U(x, t) = \rho(t - v x)\exp(i(\phi(t - v x) - k x))$ solves the cubic-quintic complex
Ginzburg-Landau equation on all of $\mathbb{R}^2$. -/
theorem isCCQGLESolution_prop2U {τ_R α β a ξ₀ φ₀ μ v k : ℝ}
    (hτ : τ_R ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hpar : IsReducedParameters τ_R α β (prop2Gamma τ_R α β a) (prop2Delta τ_R α β a)
      (prop2Eps τ_R α β a) μ (prop2Lam τ_R α β) v k) :
    IsCCQGLESolution τ_R α β (prop2Gamma τ_R α β a) (prop2Delta τ_R α β a)
      (prop2Eps τ_R α β a) μ (prop2Lam τ_R α β)
      (travelingAnsatz (prop2Rho τ_R α β a ξ₀) (prop2Phi τ_R α β a ξ₀ φ₀) v k) :=
  isCCQGLESolution_of_isReducedAmplitudeODE hτ hα hβ
    (isPhaseConstraint_prop2Phi hτ hα hβ) hpar
    (isReducedAmplitudeODE_prop2Rho hτ hα hβ)

/-- **Proposition 2 (Non-Vacuity Witness)**: At $(\tau_R, \alpha, \beta, a, \xi_0, \phi_0) =
(1, 1, 1, 1, 0, 0)$ with $(\mu, v, k) = (2\lambda, 1, -9/50)$, the parameter relations
hold jointly with a non-vanishing global PDE solution. -/
theorem prop2_nonvacuity :
    IsReducedParameters 1 1 1 (prop2Gamma 1 1 1 1) (prop2Delta 1 1 1 1)
      (prop2Eps 1 1 1 1) (2 * prop2Lam 1 1 1) (prop2Lam 1 1 1) 1 (-9 / 50) ∧
    IsCCQGLESolution 1 1 1 (prop2Gamma 1 1 1 1) (prop2Delta 1 1 1 1)
      (prop2Eps 1 1 1 1) (2 * prop2Lam 1 1 1) (prop2Lam 1 1 1)
      (travelingAnsatz (prop2Rho 1 1 1 1 0) (prop2Phi 1 1 1 1 0 0) 1 (-9 / 50)) ∧
    prop2Rho 1 1 1 1 0 0 ≠ 0 := by
  have hpar : IsReducedParameters 1 1 1 (prop2Gamma 1 1 1 1) (prop2Delta 1 1 1 1)
      (prop2Eps 1 1 1 1) (2 * prop2Lam 1 1 1) (prop2Lam 1 1 1) 1 (-9 / 50) := by
    rw [isReducedParameters_def]
    dsimp only [prop2Gamma, prop2Delta, prop2Eps, prop2Lam]
    norm_num
  refine ⟨hpar, isCCQGLESolution_prop2U one_ne_zero one_ne_zero one_ne_zero hpar, ?_⟩
  dsimp only [prop2Rho]
  simp only [mul_zero, zero_sub, neg_zero, Real.exp_zero]
  have hW : 0 < Real.lambertW 1 := Real.lambertW_pos zero_lt_one
  have hW_lt : Real.lambertW 1 < 1 := Real.lambertW_lt_self zero_lt_one
  have hgt : 1 < 3 / (1 + Real.lambertW 1) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  linarith

end Papers.arxiv_2304_07271
