module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Thi Yen Ngoc, Vo Anh Khoa, "An
   explicit Fourier-Klibanov method for an age-dependent tumor growth model of Gompertz type",
   arXiv:2304.13177, https://arxiv.org/abs/2304.13177. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Age-Dependent Gompertz Tumor Growth Model and Auxiliary PDE Transformation

This module formalizes the mathematical model of Section 1, the nonlinear logarithmic
transformation and third-order auxiliary PDE derivation of Section 2.1, and the analytical survival
probability and initial/newborn boundary profile identities of Section 4 in
Ngoc and Khoa (`arXiv:2304.13177`).

## Main declarations

* `exponentialGrowthLaw`, `pearlVerhulstGrowthLaw`, `gompertzGrowthLaw`: the three cell
  proliferation laws introduced in Section 1.
* `survivalProbability`: the survival probability $\Pi(a) = \exp(-\int_0^a \mu(\sigma)\,d\sigma)$,
  with positivity `survivalProbability_pos`, unit initial value `survivalProbability_zero`, and
  derivative `hasDerivAt_survivalProbability`.
* `gompertzLogTransform`, `gompertzInvTransform`: the forward and inverse nonlinear
  transformations $v = \ln(u / e^{\mathfrak{K}/\mathrm{d}}) / \Pi(a)$ and
  $u = e^{\mathfrak{K}/\mathrm{d}} e^{\Pi(a) v}$.
* `hasDerivAt_u_time`, `hasDerivAt_u_age`, `hasDerivAt_u_space`, `hasDerivAt_u_space_second`:
  partial derivative formulas for $u = e^{\mathfrak{K}/\mathrm{d}} e^{\Pi(a) v}$.
* `gompertz_reaction_exact`, `gompertz_reaction_paper`, `gompertz_pde_factorization_exact`,
  `gompertz_transformed_pde_exact`: exact and paper-displayed reaction forms and transformed
  second-order PDE for $v$.
* `hasDerivAt_auxiliary_third_order_pde`: spatial differentiation to the third-order auxiliary
  PDE for $\partial_x v$.
* `neumann_bc_transfer`: equivalence of homogeneous Neumann boundary conditions for $u$ and $v$.
* `survivalProbability_singular_mortality`: explicit formula $\Pi(a) = (a_\dagger - a) / a_\dagger$
  for $\mu(a) = (a_\dagger - a)^{-1}$ on $[0, a_\dagger)$.
* `example1Initial_compat`, `example2Initial_compat`, `example3Initial_compat`: compatibility and
  positivity verification for the initial and newborn boundary profiles in Examples 1–3.

## Source correspondence

* `prob.tex`, Section 1 (displays on lines 95–100): growth laws and Gompertz PDE model.
* `prob.tex`, Section 2.1: survival probability and auxiliary third-order PDE.
* `prob.tex`, Section 4 (line 562, line 857, lines 969–972): explicit survival formula and
  initial data profiles.

## Formalization Notes

* In `\label{eq:2.4}` (`prob.tex`, line 244), substituting $u = e^{\mathfrak{K}/\mathrm{d}}
  e^{\Pi(a) v}$ into $\rho u \ln(u / e^{\mathfrak{K}/\mathrm{d}})$ omits the leading factor
  $e^{\mathfrak{K}/\mathrm{d}}$, producing $\rho e^{-\mathfrak{K}/\mathrm{d}} v$ in `\label{auxi}`
  instead of $\rho v$. Both the exact algebraic identity and the paper's displayed form are
  formalized below; see `README.md#formalization-notes`.
-/

@[expose] public section

open Real Set MeasureTheory intervalIntegral

namespace Papers.arxiv_2304_13177

/-! ### Growth laws and Gompertz population PDE -/

section GrowthLaws

/-- Exponential proliferation law $f(u) = \rho u$. -/
noncomputable def exponentialGrowthLaw (ρ u : ℝ) : ℝ := ρ * u

/-- Pearl–Verhulst logistic proliferation law $f(u) = \rho u (1 - u / \mathfrak{C}_{\max})$. -/
noncomputable def pearlVerhulstGrowthLaw (ρ cMax u : ℝ) : ℝ := ρ * u * (1 - u / cMax)

/-- Gompertz proliferation law $f(u) = -\rho u \ln(u / e^{\mathfrak{K}/\mathrm{d}})$. -/
noncomputable def gompertzGrowthLaw (ρ κ d u : ℝ) : ℝ :=
  -ρ * u * Real.log (u / Real.exp (κ / d))

lemma exponentialGrowthLaw_def (ρ u : ℝ) :
    exponentialGrowthLaw ρ u = ρ * u := rfl

lemma pearlVerhulstGrowthLaw_def (ρ cMax u : ℝ) :
    pearlVerhulstGrowthLaw ρ cMax u = ρ * u * (1 - u / cMax) := rfl

lemma gompertzGrowthLaw_def (ρ κ d u : ℝ) :
    gompertzGrowthLaw ρ κ d u = -ρ * u * Real.log (u / Real.exp (κ / d)) := rfl

/-- The age-dependent Gompertz population PDE residual at `(t, a, x)` given partial
derivatives `u_t`, `u_a`, and `u_xx`. -/
noncomputable def gompertzPDEResidual (D μ : ℝ) (ρ κ d u u_t u_a u_xx : ℝ) : ℝ :=
  u_t + u_a - D * u_xx + μ * u + ρ * u * Real.log (u / Real.exp (κ / d))

/-- Boundary condition $u_0(0, x) = \overline{u}_0(0, x)$ for $x \in (-\ell, \ell)$. -/
def InitialBoundaryCompatible (ℓ : ℝ) (u₀ uBar₀ : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Ioo (-ℓ) ℓ, u₀ 0 x = uBar₀ 0 x

end GrowthLaws

/-! ### Survival probability and nonlinear logarithmic transformation -/

section SurvivalAndTransform

/-- Survival probability $\Pi(a) = \exp\left(-\int_0^a \mu(\sigma)\,d\sigma\right)$. -/
noncomputable def survivalProbability (μ : ℝ → ℝ) (a : ℝ) : ℝ :=
  Real.exp (-∫ σ in (0 : ℝ)..a, μ σ)

lemma survivalProbability_def (μ : ℝ → ℝ) (a : ℝ) :
    survivalProbability μ a = Real.exp (-∫ σ in (0 : ℝ)..a, μ σ) := rfl

@[simp]
lemma survivalProbability_zero (μ : ℝ → ℝ) : survivalProbability μ 0 = 1 := by
  simp [survivalProbability]

lemma survivalProbability_pos (μ : ℝ → ℝ) (a : ℝ) : 0 < survivalProbability μ a :=
  Real.exp_pos _

lemma survivalProbability_ne_zero (μ : ℝ → ℝ) (a : ℝ) : survivalProbability μ a ≠ 0 :=
  (survivalProbability_pos μ a).ne'

/-- Derivative of the survival probability: $\Pi'(a) = -\mu(a)\Pi(a)$ when $\mu$ is
continuous. -/
theorem hasDerivAt_survivalProbability {μ : ℝ → ℝ} (hcont : Continuous μ) (a : ℝ) :
    HasDerivAt (survivalProbability μ) (-μ a * survivalProbability μ a) a := by
  have h1 : HasDerivAt (fun x ↦ ∫ σ in (0 : ℝ)..x, μ σ) (μ a) a :=
    integral_hasDerivAt_right (hcont.intervalIntegrable 0 a)
      hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  have h2 : HasDerivAt (fun x ↦ -∫ σ in (0 : ℝ)..x, μ σ) (-μ a) a := h1.neg
  change HasDerivAt (fun x ↦ Real.exp (-∫ σ in (0 : ℝ)..x, μ σ))
    (-μ a * Real.exp (-∫ σ in (0 : ℝ)..a, μ σ)) a
  simpa [mul_comm] using h2.exp

/-- Forward nonlinear logarithmic transformation
$v = \ln(u / e^{\mathfrak{K}/\mathrm{d}}) / \Pi(a)$. -/
noncomputable def gompertzLogTransform (κ d pi u : ℝ) : ℝ :=
  Real.log (u / Real.exp (κ / d)) / pi

/-- Inverse nonlinear exponential transformation $u = e^{\mathfrak{K}/\mathrm{d}} e^{\Pi(a) v}$. -/
noncomputable def gompertzInvTransform (κ d pi v : ℝ) : ℝ :=
  Real.exp (κ / d) * Real.exp (pi * v)

lemma gompertzLogTransform_def (κ d pi u : ℝ) :
    gompertzLogTransform κ d pi u = Real.log (u / Real.exp (κ / d)) / pi := rfl

lemma gompertzInvTransform_def (κ d pi v : ℝ) :
    gompertzInvTransform κ d pi v = Real.exp (κ / d) * Real.exp (pi * v) := rfl

lemma gompertzInvTransform_pos (κ d pi v : ℝ) : 0 < gompertzInvTransform κ d pi v :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

/-- Left-inverse identity $v = \ln(u / e^{\mathfrak{K}/\mathrm{d}}) / \Pi$ when
$u = e^{\mathfrak{K}/\mathrm{d}} e^{\Pi v}$ and $\Pi \ne 0$. -/
theorem gompertzLogTransform_inv {κ d pi v : ℝ} (hpi : pi ≠ 0) :
    gompertzLogTransform κ d pi (gompertzInvTransform κ d pi v) = v := by
  simp only [gompertzLogTransform, gompertzInvTransform]
  rw [mul_div_cancel_left₀ _ (Real.exp_ne_zero _), Real.log_exp, mul_div_cancel_left₀ _ hpi]

/-- Right-inverse identity $e^{\mathfrak{K}/\mathrm{d}} e^{\Pi v} = u$ for $u > 0$ and
$\Pi \ne 0$. -/
theorem gompertzInvTransform_log {κ d pi u : ℝ} (hpi : pi ≠ 0) (hu : 0 < u) :
    gompertzInvTransform κ d pi (gompertzLogTransform κ d pi u) = u := by
  simp only [gompertzInvTransform, gompertzLogTransform]
  rw [mul_div_cancel₀ _ hpi, Real.exp_log (div_pos hu (Real.exp_pos _)),
    mul_div_cancel₀ _ (Real.exp_ne_zero _)]

/-! ### Partial derivative formulas for $u = e^{\mathfrak{K}/\mathrm{d}} e^{\Pi(a) v}$ -/

/-- Time derivative formula: $\partial_t u = e^{\mathfrak{K}/\mathrm{d}} \Pi(a) e^{\Pi(a) v}
\partial_t v$. -/
theorem hasDerivAt_u_time {κ d pi vt vt' : ℝ} {v : ℝ → ℝ} {t : ℝ}
    (hv : HasDerivAt v vt' t) (hvt : v t = vt) :
    HasDerivAt (fun s ↦ gompertzInvTransform κ d pi (v s))
      (Real.exp (κ / d) * pi * Real.exp (pi * vt) * vt') t := by
  have h1 : HasDerivAt (fun s ↦ pi * v s) (pi * vt') t := hv.const_mul pi
  have h2 : HasDerivAt (fun s ↦ Real.exp (pi * v s)) (Real.exp (pi * v t) * (pi * vt')) t :=
    h1.exp
  have h3 := h2.const_mul (Real.exp (κ / d))
  convert h3 using 1
  · rfl
  · simp only [hvt]
    ring

/-- Age derivative formula: $\partial_a u = e^{\mathfrak{K}/\mathrm{d}} \Pi(a) e^{\Pi(a) v}
(\partial_a v - \mu(a) v)$. -/
theorem hasDerivAt_u_age {κ d μa pi va va' : ℝ} {Pi v : ℝ → ℝ} {a : ℝ}
    (hPi : HasDerivAt Pi (-μa * pi) a) (hPia : Pi a = pi)
    (hv : HasDerivAt v va' a) (hva : v a = va) :
    HasDerivAt (fun s ↦ gompertzInvTransform κ d (Pi s) (v s))
      (Real.exp (κ / d) * pi * Real.exp (pi * va) * (va' - μa * va)) a := by
  have hprod : HasDerivAt (fun s ↦ Pi s * v s) ((-μa * pi) * va + pi * va') a := by
    simpa [hPia, hva] using hPi.fun_mul hv
  have hexp : HasDerivAt (fun s ↦ Real.exp (Pi s * v s))
      (Real.exp (Pi a * v a) * ((-μa * pi) * va + pi * va')) a := hprod.exp
  have hmul := hexp.const_mul (Real.exp (κ / d))
  convert hmul using 1
  · rfl
  · simp only [hPia, hva]
    ring

/-- First spatial derivative formula: $\partial_x u = e^{\mathfrak{K}/\mathrm{d}} \Pi(a)
e^{\Pi(a) v} \partial_x v$. -/
theorem hasDerivAt_u_space {κ d pi vx vx' : ℝ} {v : ℝ → ℝ} {x : ℝ}
    (hv : HasDerivAt v vx' x) (hvx : v x = vx) :
    HasDerivAt (fun y ↦ gompertzInvTransform κ d pi (v y))
      (Real.exp (κ / d) * pi * Real.exp (pi * vx) * vx') x :=
  hasDerivAt_u_time hv hvx

/-- Second spatial derivative formula: $\partial_{xx} u = e^{\mathfrak{K}/\mathrm{d}} \Pi(a)
e^{\Pi(a) v} (\partial_{xx} v + \Pi(a)(\partial_x v)^2)$. -/
theorem hasDerivAt_u_space_second {κ d pi vx vx' vx'' : ℝ} {v v' : ℝ → ℝ} {x : ℝ}
    (hv : HasDerivAt v vx' x) (hv' : HasDerivAt v' vx'' x)
    (hvx : v x = vx) (hvx' : v' x = vx') :
    HasDerivAt (fun y ↦ Real.exp (κ / d) * pi * Real.exp (pi * v y) * v' y)
      (Real.exp (κ / d) * pi * Real.exp (pi * vx) * (vx'' + pi * vx' ^ 2)) x := by
  have h1 : HasDerivAt (fun y ↦ Real.exp (pi * v y)) (Real.exp (pi * vx) * (pi * vx')) x := by
    simpa [hvx] using (hv.const_mul pi).exp
  have h2 : HasDerivAt (fun y ↦ Real.exp (pi * v y) * v' y)
      ((Real.exp (pi * vx) * (pi * vx')) * vx' + Real.exp (pi * vx) * vx'') x := by
    simpa [hvx, hvx'] using h1.fun_mul hv'
  have h3 := h2.const_mul (Real.exp (κ / d) * pi)
  convert h3 using 1
  · ext y
    ring
  · ring

/-- Exact Gompertz logarithmic reaction term under $u = e^{\mathfrak{K}/\mathrm{d}} e^{\Pi(a) v}$:
$\rho u \ln(u / e^{\mathfrak{K}/\mathrm{d}}) = \rho e^{\mathfrak{K}/\mathrm{d}} \Pi(a)
e^{\Pi(a) v} v$. -/
theorem gompertz_reaction_exact (ρ κ d pi v : ℝ) :
    ρ * gompertzInvTransform κ d pi v *
      Real.log (gompertzInvTransform κ d pi v / Real.exp (κ / d)) =
    Real.exp (κ / d) * pi * Real.exp (pi * v) * (ρ * v) := by
  simp only [gompertzInvTransform]
  rw [mul_div_cancel_left₀ _ (Real.exp_ne_zero _), Real.log_exp]
  ring

/-- Paper's displayed reaction expression (`prob.tex`, line 244) omitting the leading
$e^{\mathfrak{K}/\mathrm{d}}$ factor:
$\rho e^{\Pi(a) v} \ln(e^{\Pi(a) v}) = e^{\mathfrak{K}/\mathrm{d}} \Pi(a) e^{\Pi(a) v}
(\rho e^{-\mathfrak{K}/\mathrm{d}} v)$. -/
theorem gompertz_reaction_paper (ρ κ d pi v : ℝ) :
    ρ * Real.exp (pi * v) * Real.log (Real.exp (pi * v)) =
    Real.exp (κ / d) * pi * Real.exp (pi * v) * (ρ * Real.exp (-(κ / d)) * v) := by
  rw [Real.log_exp, Real.exp_neg]
  have hexp : Real.exp (κ / d) ≠ 0 := Real.exp_ne_zero _
  field_simp [hexp]

/-! ### Second-order PDE for $v$ and third-order auxiliary PDE for $\partial_x v$ -/

/-- Exact factorization of the Gompertz PDE residual under $u = e^{\mathfrak{K}/\mathrm{d}}
e^{\Pi(a) v}$:
$u_t + u_a - D u_{xx} + \mu u + \rho u \ln(u / e^{\mathfrak{K}/\mathrm{d}}) =
e^{\mathfrak{K}/\mathrm{d}} \Pi e^{\Pi v} [v_t + v_a - D(v_{xx} + \Pi v_x^2) - (\mu - \rho)v +
\mu \Pi^{-1}]$. -/
theorem gompertz_pde_factorization_exact {D μ ρ κ d pi v vt va vx vxx : ℝ} (hpi : pi ≠ 0) :
    gompertzPDEResidual D μ ρ κ d (gompertzInvTransform κ d pi v)
      (Real.exp (κ / d) * pi * Real.exp (pi * v) * vt)
      (Real.exp (κ / d) * pi * Real.exp (pi * v) * (va - μ * v))
      (Real.exp (κ / d) * pi * Real.exp (pi * v) * (vxx + pi * vx ^ 2)) =
    Real.exp (κ / d) * pi * Real.exp (pi * v) *
      (vt + va - D * (vxx + pi * vx ^ 2) - (μ - ρ) * v + μ * pi⁻¹) := by
  unfold gompertzPDEResidual
  rw [gompertz_reaction_exact]
  simp only [gompertzInvTransform]
  field_simp [hpi]
  ring

/-- Equivalence between the Gompertz PDE for $u = e^{\mathfrak{K}/\mathrm{d}} e^{\Pi(a) v}$ and
the exact second-order PDE for $v$ when $\Pi(a) \ne 0$. -/
theorem gompertz_transformed_pde_exact {D μ ρ κ d pi v vt va vx vxx : ℝ} (hpi : pi ≠ 0) :
    gompertzPDEResidual D μ ρ κ d (gompertzInvTransform κ d pi v)
      (Real.exp (κ / d) * pi * Real.exp (pi * v) * vt)
      (Real.exp (κ / d) * pi * Real.exp (pi * v) * (va - μ * v))
      (Real.exp (κ / d) * pi * Real.exp (pi * v) * (vxx + pi * vx ^ 2)) = 0 ↔
    vt + va - D * (vxx + pi * vx ^ 2) - (μ - ρ) * v + μ * pi⁻¹ = 0 := by
  rw [gompertz_pde_factorization_exact hpi]
  have hfac : Real.exp (κ / d) * pi * Real.exp (pi * v) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Real.exp_ne_zero _) hpi) (Real.exp_ne_zero _)
  exact mul_eq_zero.trans (or_iff_right_of_imp fun h ↦ absurd h hfac)

/-- Spatial differentiation of the transformed PDE (parameterized by effective reaction rate
`ρ_eff`, equal to `ρ` in the exact identity and `ρ * exp(-(κ / d))` in `prob.tex` eq. (2.4))
yields the third-order auxiliary PDE:
$\partial_{tx} v + \partial_{ax} v - D \partial_{xxx} v - 2 D \Pi \partial_x v \partial_{xx} v -
(\mu - \rho_{\mathrm{eff}})\partial_x v = 0$. -/
theorem hasDerivAt_auxiliary_third_order_pde {D μ ρ_eff pi : ℝ}
    {v vt va vx vxx : ℝ → ℝ} {vtx vax vxx' vxxx : ℝ} {x : ℝ}
    (hv : HasDerivAt v (vx x) x)
    (hvt : HasDerivAt vt vtx x) (hva : HasDerivAt va vax x)
    (hvx : HasDerivAt vx (vxx x) x) (hvxx : HasDerivAt vxx vxxx x)
    (heq : ∀ y, vt y + va y - D * (vxx y + pi * (vx y) ^ 2) - (μ - ρ_eff) * v y + μ * pi⁻¹ = 0)
    (hvxx_eq : vxx x = vxx') :
    vtx + vax - D * vxxx - 2 * D * pi * vx x * vxx' - (μ - ρ_eff) * vx x = 0 := by
  have hsq : HasDerivAt (fun y ↦ (vx y) ^ 2) (2 * vx x * vxx x) x := by
    convert hvx.fun_mul hvx using 1
    · ext y
      ring
    · ring
  have hcomb : HasDerivAt
      (fun y ↦ vt y + va y - D * (vxx y + pi * (vx y) ^ 2) - (μ - ρ_eff) * v y + μ * pi⁻¹)
      (vtx + vax - D * (vxxx + pi * (2 * vx x * vxx x)) - (μ - ρ_eff) * vx x) x :=
    (((hvt.fun_add hva).fun_sub ((hvxx.fun_add (hsq.const_mul pi)).const_mul D)).fun_sub
      (hv.const_mul (μ - ρ_eff))).add_const (μ * pi⁻¹)
  have hzero : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 x := hasDerivAt_const x 0
  have hfun : (fun y ↦ vt y + va y - D * (vxx y + pi * (vx y) ^ 2) -
      (μ - ρ_eff) * v y + μ * pi⁻¹) = fun _ ↦ 0 := funext heq
  rw [hfun] at hcomb
  have huniq := hcomb.unique hzero
  rw [← hvxx_eq]
  linarith

/-- Homogeneous Neumann boundary condition transfer: for $\Pi(a) \ne 0$,
$\partial_x u = 0 \iff \partial_x v = 0$. -/
theorem neumann_bc_transfer {κ d pi v vx' : ℝ} (hpi : pi ≠ 0) :
    Real.exp (κ / d) * pi * Real.exp (pi * v) * vx' = 0 ↔ vx' = 0 := by
  have hfac : Real.exp (κ / d) * pi * Real.exp (pi * v) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Real.exp_ne_zero _) hpi) (Real.exp_ne_zero _)
  exact mul_eq_zero.trans (or_iff_right_of_imp fun h ↦ absurd h hfac)

end SurvivalAndTransform

/-! ### Explicit survival probability and initial profiles from Section 4 -/

section NumericalModelProfiles

/-- Explicit survival probability formula in Section 4 (`prob.tex`, line 562):
when $\mu(\sigma) = (a_\dagger - \sigma)^{-1}$ for $0 \le a < a_\dagger$,
$\Pi(a) = \exp(-\int_0^a (a_\dagger - \sigma)^{-1}\,d\sigma) = \frac{a_\dagger - a}{a_\dagger}$. -/
theorem survivalProbability_singular_mortality {aDag a : ℝ} (ha0 : 0 ≤ a) (ha : a < aDag) :
    survivalProbability (fun σ ↦ (aDag - σ)⁻¹) a = (aDag - a) / aDag := by
  have haDag : 0 < aDag := lt_of_le_of_lt ha0 ha
  have hne : ∀ σ ∈ uIcc (0 : ℝ) a, aDag - σ ≠ 0 := by
    intro σ hσ
    rw [uIcc_of_le ha0] at hσ
    linarith [hσ.2]
  have hderiv : ∀ σ ∈ uIcc (0 : ℝ) a,
      HasDerivAt (fun s ↦ -Real.log (aDag - s)) (aDag - σ)⁻¹ σ := by
    intro σ hσ
    have hd : HasDerivAt (fun s ↦ aDag - s) (-1) σ :=
      (hasDerivAt_id' σ).const_sub aDag
    have hlog := (hd.log (hne σ hσ)).neg
    convert hlog using 1
    field_simp [hne σ hσ]
  have hint : IntervalIntegrable (fun σ ↦ (aDag - σ)⁻¹) volume 0 a := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id) hne
  have heval : ∫ σ in (0 : ℝ)..a, (aDag - σ)⁻¹ = -Real.log (aDag - a) - (-Real.log (aDag - 0)) :=
    integral_eq_sub_of_hasDerivAt hderiv hint
  rw [survivalProbability, heval]
  have hsub : -(-Real.log (aDag - a) - -Real.log (aDag - 0)) = Real.log ((aDag - a) / aDag) := by
    rw [sub_zero, Real.log_div (by linarith) haDag.ne']
    ring
  rw [hsub, Real.exp_log (div_pos (by linarith) haDag)]

/-- Example 1 initial profile (`\label{eq:4.1}`, `prob.tex`, line 728). -/
noncomputable def example1InitialU0 (ε a x : ℝ) : ℝ :=
  1 / (Real.sqrt (2 * Real.pi) * ε) * Real.exp (-(1 / (2 * ε ^ 2)) * (x ^ 2 + (a - 0.15) ^ 2))

/-- Example 1 newborn boundary profile (`\label{eq:4.2}`, `prob.tex`, line 729). -/
noncomputable def example1NewbornU0Bar (ε t x : ℝ) : ℝ :=
  1 / (Real.sqrt (2 * Real.pi) * ε) * Real.exp (-(1 / (2 * ε ^ 2)) * (x ^ 2 + (t - 0.15) ^ 2))

theorem example1Initial_compat (ε x : ℝ) :
    example1InitialU0 ε 0 x = example1NewbornU0Bar ε 0 x := rfl

theorem example1Initial_pos {ε : ℝ} (hε : 0 < ε) (a x : ℝ) :
    0 < example1InitialU0 ε a x := by
  unfold example1InitialU0
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  positivity

/-- Example 2 initial profile (`prob.tex`, line 857). -/
noncomputable def example2InitialU0 (ε a x : ℝ) : ℝ :=
  Real.exp (-6 * x ^ 2) / (ε + Real.cosh (a - 7))

/-- Example 2 newborn boundary profile (`prob.tex`, line 857). -/
noncomputable def example2NewbornU0Bar (ε t x : ℝ) : ℝ :=
  Real.exp (-6 * x ^ 2) / (ε + Real.cosh (3 * t - 7))

theorem example2Initial_compat (ε x : ℝ) :
    example2InitialU0 ε 0 x = example2NewbornU0Bar ε 0 x := by
  simp [example2InitialU0, example2NewbornU0Bar]

/-- Example 3 initial profile (`prob.tex`, line 969). -/
noncomputable def example3InitialU0 (ε a x : ℝ) : ℝ :=
  1 / (Real.sqrt (2 * Real.pi) * ε) * (2 - Real.sin (Real.pi / 4 * (a - 3))) *
    Real.exp (-(x - 0.25) ^ 2)

/-- Example 3 newborn boundary profile (`prob.tex`, line 972). -/
noncomputable def example3NewbornU0Bar (ε t x : ℝ) : ℝ :=
  1 / (Real.sqrt (2 * Real.pi) * ε) * (2 - Real.sin (Real.pi / 4 * (t - 3))) *
    Real.exp (-(x - 0.25) ^ 2)

theorem example3Initial_compat (ε x : ℝ) :
    example3InitialU0 ε 0 x = example3NewbornU0Bar ε 0 x := rfl

end NumericalModelProfiles

end Papers.arxiv_2304_13177
