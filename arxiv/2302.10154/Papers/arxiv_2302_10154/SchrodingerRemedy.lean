module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Garbaczewski, M. Żaba, "(Nonequilibrium)
   dynamics of diffusion processes with non-conservative drifts", arXiv:2302.10154 (v5),
   https://arxiv.org/abs/2302.10154, DOI: https://doi.org/10.1007/s10955-024-03276-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2302_10154.FokkerPlanck
public import Papers.arxiv_2302_10154.VectorCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Schrödinger Boundary-Data Remedy and Doob Transition Kernel

Formalizes the Schrödinger boundary-data remedy and Doob $h$-transform construction from Section 7
of `arXiv:2302.10154v5` (Eqs. (104), (108), (111)–(114), and (125)–(129), under the
$\vec{A} \mapsto -\vec{A}$ sign convention corresponding to $q_c = -1$; cf. Sections 1.1 and 7.1):
perturbing the Euclidean magnetic operators $H_{\mathrm{Eucl}}$ and $H^*_{\mathrm{Eucl}}$ by an
additive potential $V(\vec{x})$, constructing the positive Schrödinger probability density
$\rho(\vec{x}, t) = \theta(\vec{x}, t)\theta^*(\vec{x}, t)$ and Doob $h$-transform transition
kernel $p(\vec{y}, s, \vec{x}, t) = k(\vec{y}, s, \vec{x}, t)\frac{\theta(\vec{x}, t)}
{\theta(\vec{y}, s)}$, defining the forward drift, backward drift, current velocity, and
osmotic velocity, and proving the Chapman-Kolmogorov, unit normalization, marginal propagation,
Fokker-Planck, and backward Kolmogorov PDEs.

## Main declarations

- `dressedEuclHamMinus`, `dressedEuclHamPlus`: potential-perturbed Euclidean magnetic operators
  $H = -\frac{1}{2}(\vec{\nabla} - \vec{A})^2 + V$ and
  $H^* = -\frac{1}{2}(\vec{\nabla} + \vec{A})^2 + V$.
- `schrodingerDensity`, `doobTransitionKernel`: product density $\rho = \theta\theta^*$ and Doob
  $h$-transform transition probability density $p$.
- `doobTransitionKernel_chapman_kolmogorov`, `doobTransitionKernel_integral_one`,
  `doobTransitionKernel_propagates_density`: semigroup, normalization, and marginal propagation.
- `remedyForwardDrift`, `remedyBackwardDrift`, `currentVelocity`, `osmoticVelocity`: drift and
  Nelson current/osmotic velocity fields.
- `schrodingerDensity_solves_fokkerPlanck`, `doobTransitionKernel_solves_forward_fokkerPlanck`,
  `doobTransitionKernel_solves_backward_kolmogorov`: Fokker-Planck and Kolmogorov PDEs with drift
  $\vec{b} = \vec{\nabla}\ln\theta - \vec{A}$.

## Source correspondence

- `main.tex` (`arXiv:2302.10154v5`), Section 7 (Eqs. (104), (108), (111)–(114), and (125)–(129),
  under the $\vec{A} \mapsto -\vec{A}$ sign convention).
-/

public section

namespace Papers.arxiv_2302_10154

open MeasureTheory
open scoped MeasureTheory

/-! ### Internal Calculus Helpers -/

private lemma differentiableAt_partialDeriv {f : Vec3 → ℝ} {x : Vec3}
    (hf : ContDiffAt ℝ 2 f x) (i : Fin 3) :
    DifferentiableAt ℝ (partialDeriv i f) x := by
  have hpd : partialDeriv i f = fun y ↦ fderiv ℝ f y (stdBasis i) := by
    ext y; exact partialDeriv_def i f y
  rw [hpd]
  exact ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const _)

private lemma differentiableAt_partialDeriv_log {f : Vec3 → ℝ} {x : Vec3}
    (hf : ContDiffAt ℝ 2 f x) (hpos : f x ≠ 0) (i : Fin 3) :
    DifferentiableAt ℝ (partialDeriv i (fun z ↦ Real.log (f z))) x := by
  have h1f : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  have hlog : ∀ᶠ y in nhds x,
      partialDeriv i (fun z ↦ Real.log (f z)) y = partialDeriv i f y * (f y)⁻¹ := by
    have hnb1 : ∀ᶠ y in nhds x, DifferentiableAt ℝ f y :=
      (hf.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
    have hnb2 : ∀ᶠ y in nhds x, f y ≠ 0 :=
      (h1f.continuousAt.ne_iff_eventually_ne continuousAt_const).mp hpos
    filter_upwards [hnb1, hnb2] with y hfy hpy
    rw [partialDeriv_log hfy hpy, div_eq_mul_inv]
  exact ((differentiableAt_partialDeriv hf i).mul (h1f.inv hpos)).congr_of_eventuallyEq hlog

/-! ### Dressed Euclidean Magnetic Operators and Doob Transition Kernel -/

/-- Potential-perturbed Euclidean magnetic operator
$H\psi(\vec{x}) = -\frac{1}{2}(\vec{\nabla} - \vec{A})^2\psi(\vec{x}) + V(\vec{x})\psi(\vec{x})$,
written in expanded form for $C^2$ fields on $\mathbb{R}^3$. -/
noncomputable def dressedEuclHamMinus (A : Vec3 → Vec3) (V : Vec3 → ℝ)
    (ψ : Vec3 → ℝ) (x : Vec3) : ℝ :=
  -(1 / 2) * laplacian ψ x + inner ℝ (A x) (grad ψ x) +
    (1 / 2) * div A x * ψ x - (1 / 2) * ‖A x‖ ^ 2 * ψ x + V x * ψ x

theorem dressedEuclHamMinus_def (A : Vec3 → Vec3) (V : Vec3 → ℝ)
    (ψ : Vec3 → ℝ) (x : Vec3) :
    dressedEuclHamMinus A V ψ x =
      -(1 / 2) * laplacian ψ x + inner ℝ (A x) (grad ψ x) +
        (1 / 2) * div A x * ψ x - (1 / 2) * ‖A x‖ ^ 2 * ψ x + V x * ψ x := by rfl

/-- Formal $L^2$-adjoint potential-perturbed Euclidean magnetic operator
$H^*\psi(\vec{x}) = -\frac{1}{2}(\vec{\nabla} + \vec{A})^2\psi(\vec{x}) + V(\vec{x})\psi(\vec{x})$.
-/
noncomputable def dressedEuclHamPlus (A : Vec3 → Vec3) (V : Vec3 → ℝ)
    (ψ : Vec3 → ℝ) (x : Vec3) : ℝ :=
  -(1 / 2) * laplacian ψ x - inner ℝ (A x) (grad ψ x) -
    (1 / 2) * div A x * ψ x - (1 / 2) * ‖A x‖ ^ 2 * ψ x + V x * ψ x

theorem dressedEuclHamPlus_def (A : Vec3 → Vec3) (V : Vec3 → ℝ)
    (ψ : Vec3 → ℝ) (x : Vec3) :
    dressedEuclHamPlus A V ψ x =
      -(1 / 2) * laplacian ψ x - inner ℝ (A x) (grad ψ x) -
        (1 / 2) * div A x * ψ x - (1 / 2) * ‖A x‖ ^ 2 * ψ x + V x * ψ x := by rfl

/-- When $\vec{\nabla}\cdot\vec{A} = 0$, $H^*$ agrees with $H$ under $\vec{A} \mapsto -\vec{A}$.
-/
theorem dressedEuclHamPlus_eq_neg_vecPot {A : Vec3 → Vec3} {V : Vec3 → ℝ}
    {ψ : Vec3 → ℝ} {x : Vec3} (hdivA : div A x = 0) :
    dressedEuclHamPlus A V ψ x =
      -(1 / 2) * laplacian ψ x - inner ℝ (A x) (grad ψ x) -
        (1 / 2) * ‖A x‖ ^ 2 * ψ x + V x * ψ x := by
  rw [dressedEuclHamPlus_def, hdivA]
  ring

/-- Additive perturbation identity $H\psi = H^-_{\mathrm{Eucl}}\psi + V\psi$ (Section 7.2.3,
Eq. (104) of `arXiv:2302.10154v5`, under $\vec{A} \mapsto -\vec{A}$) for $C^2$ $\psi$ and
differentiable $\vec{A}$. -/
theorem dressedEuclHamMinus_eq_euclHamMinus_add {A : Vec3 → Vec3} {V : Vec3 → ℝ}
    {ψ : Vec3 → ℝ} {x : Vec3}
    (hψ : ContDiffAt ℝ 2 ψ x)
    (hA0 : DifferentiableAt ℝ (fun y ↦ A y 0) x)
    (hA1 : DifferentiableAt ℝ (fun y ↦ A y 1) x)
    (hA2 : DifferentiableAt ℝ (fun y ↦ A y 2) x) :
    dressedEuclHamMinus A V ψ x = euclHamMinus A ψ x + V x * ψ x := by
  rw [dressedEuclHamMinus_def, euclHamMinus_def, euclMagSqMinus_eq hψ hA0 hA1 hA2]
  ring

/-- Additive perturbation identity $H^*\psi = H^+_{\mathrm{Eucl}}\psi + V\psi$ (Section 7.2.3,
Eq. (104) of `arXiv:2302.10154v5`, under $\vec{A} \mapsto -\vec{A}$) for $C^2$ $\psi$ and
differentiable $\vec{A}$. -/
theorem dressedEuclHamPlus_eq_euclHamPlus_add {A : Vec3 → Vec3} {V : Vec3 → ℝ}
    {ψ : Vec3 → ℝ} {x : Vec3}
    (hψ : ContDiffAt ℝ 2 ψ x)
    (hA0 : DifferentiableAt ℝ (fun y ↦ A y 0) x)
    (hA1 : DifferentiableAt ℝ (fun y ↦ A y 1) x)
    (hA2 : DifferentiableAt ℝ (fun y ↦ A y 2) x) :
    dressedEuclHamPlus A V ψ x = euclHamPlus A ψ x + V x * ψ x := by
  rw [dressedEuclHamPlus_def, euclHamPlus_def, euclMagSqPlus_eq hψ hA0 hA1 hA2]
  ring

/-- Schrödinger boundary-data probability density $\rho(\vec{x}, t) = \theta(\vec{x}, t)
\theta^*(\vec{x}, t)$. -/
noncomputable def schrodingerDensity (θ θStar : ℝ → Vec3 → ℝ) (t : ℝ) (x : Vec3) : ℝ :=
  θ t x * θStar t x

@[simp]
theorem schrodingerDensity_apply (θ θStar : ℝ → Vec3 → ℝ) (t : ℝ) (x : Vec3) :
    schrodingerDensity θ θStar t x = θ t x * θStar t x := by rfl

/-- Doob $h$-transform transition probability density
$p(\vec{y}, s, \vec{x}, t) = k(\vec{y}, s, \vec{x}, t)
\frac{\theta(\vec{x}, t)}{\theta(\vec{y}, s)}$. -/
noncomputable def doobTransitionKernel (k : Vec3 → ℝ → Vec3 → ℝ → ℝ)
    (θ : ℝ → Vec3 → ℝ) (y : Vec3) (s : ℝ) (x : Vec3) (t : ℝ) : ℝ :=
  k y s x t * (θ t x / θ s y)

@[simp]
theorem doobTransitionKernel_apply (k : Vec3 → ℝ → Vec3 → ℝ → ℝ)
    (θ : ℝ → Vec3 → ℝ) (y : Vec3) (s : ℝ) (x : Vec3) (t : ℝ) :
    doobTransitionKernel k θ y s x t = k y s x t * (θ t x / θ s y) := by rfl

/-- Strict positivity of the Doob transition kernel when the underlying semigroup kernel $k$ and
forward harmonic function $\theta$ are strictly positive. -/
theorem doobTransitionKernel_pos {k : Vec3 → ℝ → Vec3 → ℝ → ℝ}
    {θ : ℝ → Vec3 → ℝ} {y x : Vec3} {s t : ℝ}
    (hk : 0 < k y s x t) (hθs : 0 < θ s y) (hθt : 0 < θ t x) :
    0 < doobTransitionKernel k θ y s x t := by
  rw [doobTransitionKernel_apply]
  exact mul_pos hk (div_pos hθt hθs)

/-- Chapman-Kolmogorov semigroup identity for the Doob transition kernel whenever $k$ satisfies
Chapman-Kolmogorov and $\theta(u, \vec{z}) \ne 0$ at intermediate times. -/
theorem doobTransitionKernel_chapman_kolmogorov
    {μ : Measure Vec3}
    {k : Vec3 → ℝ → Vec3 → ℝ → ℝ} {θ : ℝ → Vec3 → ℝ}
    {y x : Vec3} {s u t : ℝ}
    (hθu : ∀ z : Vec3, θ u z ≠ 0)
    (hck : ∫ z : Vec3, k y s z u * k z u x t ∂μ = k y s x t) :
    ∫ z : Vec3, doobTransitionKernel k θ y s z u * doobTransitionKernel k θ z u x t ∂μ =
      doobTransitionKernel k θ y s x t := by
  have hpoint : (fun z : Vec3 ↦
      doobTransitionKernel k θ y s z u * doobTransitionKernel k θ z u x t) =
      fun z : Vec3 ↦ (k y s z u * k z u x t) * (θ t x / θ s y) := by
    ext z
    simp only [doobTransitionKernel_apply]
    have hz := hθu z
    field_simp [hz]
  rw [hpoint, integral_mul_const, hck, doobTransitionKernel_apply]

/-- Unit spatial normalization $\int p(\vec{y}, s, \vec{x}, t)\,d\mu(\vec{x}) = 1$ from
the backward kernel representation $\theta(\vec{y}, s) = \int k(\vec{y}, s, \vec{x}, t)
\theta(\vec{x}, t)\,d\mu(\vec{x})$. -/
theorem doobTransitionKernel_integral_one
    {μ : Measure Vec3}
    {k : Vec3 → ℝ → Vec3 → ℝ → ℝ} {θ : ℝ → Vec3 → ℝ}
    {y : Vec3} {s t : ℝ}
    (hθs : θ s y ≠ 0)
    (hrep : ∫ x : Vec3, k y s x t * θ t x ∂μ = θ s y) :
    ∫ x : Vec3, doobTransitionKernel k θ y s x t ∂μ = 1 := by
  have hpoint : (fun x : Vec3 ↦ doobTransitionKernel k θ y s x t) =
      fun x : Vec3 ↦ (k y s x t * θ t x) * (θ s y)⁻¹ := by
    ext x
    simp only [doobTransitionKernel_apply, div_eq_mul_inv]
    ring
  rw [hpoint, integral_mul_const, hrep, mul_inv_cancel₀ hθs]

/-- Marginal density propagation $\rho(\vec{x}, t) = \int p(\vec{y}, s, \vec{x}, t)
\rho(\vec{y}, s)\,d\mu(\vec{y})$ (Section 7.3, Eq. (113) of `arXiv:2302.10154v5`) from the forward
semigroup propagation $\theta^*(\vec{x}, t) = \int \theta^*(\vec{y}, s) k(\vec{y}, s, \vec{x}, t)\,
d\mu(\vec{y})$. -/
theorem doobTransitionKernel_propagates_density
    {μ : Measure Vec3}
    {k : Vec3 → ℝ → Vec3 → ℝ → ℝ} {θ θStar : ℝ → Vec3 → ℝ}
    {x : Vec3} {s t : ℝ}
    (hθs : ∀ y : Vec3, θ s y ≠ 0)
    (hrepStar : ∫ y : Vec3, θStar s y * k y s x t ∂μ = θStar t x) :
    ∫ y : Vec3, doobTransitionKernel k θ y s x t * schrodingerDensity θ θStar s y ∂μ =
      schrodingerDensity θ θStar t x := by
  have hpoint : (fun y : Vec3 ↦
      doobTransitionKernel k θ y s x t * schrodingerDensity θ θStar s y) =
      fun y : Vec3 ↦ (θStar s y * k y s x t) * θ t x := by
    ext y
    simp only [doobTransitionKernel_apply, schrodingerDensity_apply]
    have hy := hθs y
    field_simp [hy]
  rw [hpoint, integral_mul_const, hrepStar, schrodingerDensity_apply, mul_comm]

/-! ### Forward Drift, Backward Drift, Current Velocity, and Osmotic Velocity -/

/-- Forward drift $\vec{b}(\vec{x}, t) = \vec{\nabla}\ln\theta(\vec{x}, t) - \vec{A}(\vec{x})$.
-/
noncomputable def remedyForwardDrift (A : Vec3 → Vec3) (θ : ℝ → Vec3 → ℝ)
    (t : ℝ) (x : Vec3) : Vec3 :=
  grad (fun y ↦ Real.log (θ t y)) x - A x

theorem remedyForwardDrift_def (A : Vec3 → Vec3) (θ : ℝ → Vec3 → ℝ)
    (t : ℝ) (x : Vec3) :
    remedyForwardDrift A θ t x = grad (fun y ↦ Real.log (θ t y)) x - A x := by rfl

/-- Backward drift $\vec{b}^*(\vec{x}, t) = -(\vec{\nabla}\ln\theta^*(\vec{x}, t) +
\vec{A}(\vec{x}))$. -/
noncomputable def remedyBackwardDrift (A : Vec3 → Vec3) (θStar : ℝ → Vec3 → ℝ)
    (t : ℝ) (x : Vec3) : Vec3 :=
  -(grad (fun y ↦ Real.log (θStar t y)) x + A x)

theorem remedyBackwardDrift_def (A : Vec3 → Vec3) (θStar : ℝ → Vec3 → ℝ)
    (t : ℝ) (x : Vec3) :
    remedyBackwardDrift A θStar t x = -(grad (fun y ↦ Real.log (θStar t y)) x + A x) := by rfl

/-- Current velocity $\vec{v}(\vec{x}, t) = \frac{1}{2}(\vec{b}(\vec{x}, t) +
\vec{b}^*(\vec{x}, t))$. -/
noncomputable def currentVelocity (b bStar : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) : Vec3 :=
  (1 / 2 : ℝ) • (b t x + bStar t x)

theorem currentVelocity_def (b bStar : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) :
    currentVelocity b bStar t x = (1 / 2 : ℝ) • (b t x + bStar t x) := by rfl

/-- Osmotic velocity $\vec{u}(\vec{x}, t) = \frac{1}{2}(\vec{b}(\vec{x}, t) -
\vec{b}^*(\vec{x}, t))$. -/
noncomputable def osmoticVelocity (b bStar : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) : Vec3 :=
  (1 / 2 : ℝ) • (b t x - bStar t x)

theorem osmoticVelocity_def (b bStar : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) :
    osmoticVelocity b bStar t x = (1 / 2 : ℝ) • (b t x - bStar t x) := by rfl

/-- Expressing the forward drift in terms of $\vec{\nabla}\theta$ when $\theta(t, x) \ne 0$. -/
theorem remedyForwardDrift_eq_inv_grad {A : Vec3 → Vec3} {θ : ℝ → Vec3 → ℝ} {t : ℝ} {x : Vec3}
    (hθ : DifferentiableAt ℝ (θ t) x) (hpos : θ t x ≠ 0) :
    remedyForwardDrift A θ t x = (θ t x)⁻¹ • grad (θ t) x - A x := by
  rw [remedyForwardDrift_def, grad_log_eq hθ hpos]

/-- Expressing the backward drift in terms of $\vec{\nabla}\theta^*$ when $\theta^*(t, x) \ne 0$.
-/
theorem remedyBackwardDrift_eq_neg_inv_grad
    {A : Vec3 → Vec3} {θStar : ℝ → Vec3 → ℝ} {t : ℝ} {x : Vec3}
    (hθStar : DifferentiableAt ℝ (θStar t) x) (hposStar : θStar t x ≠ 0) :
    remedyBackwardDrift A θStar t x = -((θStar t x)⁻¹ • grad (θStar t) x + A x) := by
  rw [remedyBackwardDrift_def, grad_log_eq hθStar hposStar]

/-- Expressing the osmotic velocity as
$\vec{u}(\vec{x}, t) = \frac{1}{2}\vec{\nabla}\ln\rho(\vec{x}, t)$ for $\rho = \theta\theta^* > 0$.
-/
theorem osmoticVelocity_eq_half_grad_log_density
    {A : Vec3 → Vec3} {θ θStar : ℝ → Vec3 → ℝ} {t : ℝ} {x : Vec3}
    (hθ : DifferentiableAt ℝ (θ t) x) (hθStar : DifferentiableAt ℝ (θStar t) x)
    (hpos : 0 < θ t x) (hposStar : 0 < θStar t x) :
    osmoticVelocity (remedyForwardDrift A θ) (remedyBackwardDrift A θStar) t x =
      (1 / 2 : ℝ) • grad (fun y ↦ Real.log (schrodingerDensity θ θStar t y)) x := by
  have hρpos : θ t x * θStar t x ≠ 0 := mul_ne_zero hpos.ne' hposStar.ne'
  have hdens : (fun y ↦ Real.log (schrodingerDensity θ θStar t y)) =
      fun y ↦ Real.log (θ t y * θStar t y) := by
    ext y; simp [schrodingerDensity_apply]
  rw [osmoticVelocity_def, remedyForwardDrift_eq_inv_grad hθ hpos.ne',
    remedyBackwardDrift_eq_neg_inv_grad hθStar hposStar.ne',
    hdens, grad_log_eq (θ := fun y ↦ θ t y * θStar t y) (hθ.mul hθStar) hρpos]
  apply vec3_ext
  · simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.add_apply, smul_eq_mul,
      grad_apply_zero, partialDeriv_mul hθ hθStar]
    field_simp [hpos.ne', hposStar.ne']
    ring
  · simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.add_apply, smul_eq_mul,
      grad_apply_one, partialDeriv_mul hθ hθStar]
    field_simp [hpos.ne', hposStar.ne']
    ring
  · simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.add_apply, smul_eq_mul,
      grad_apply_two, partialDeriv_mul hθ hθStar]
    field_simp [hpos.ne', hposStar.ne']
    ring

/-! ### Fokker-Planck and Kolmogorov PDEs for $\rho$ and $p$ -/

private lemma div_remedyForwardDrift_eq
    {A : Vec3 → Vec3} {θ : ℝ → Vec3 → ℝ} {t : ℝ} {x : Vec3}
    (hdivA : div A x = 0)
    (hA0 : DifferentiableAt ℝ (fun y ↦ A y 0) x)
    (hA1 : DifferentiableAt ℝ (fun y ↦ A y 1) x)
    (hA2 : DifferentiableAt ℝ (fun y ↦ A y 2) x)
    (hθx : ContDiffAt ℝ 2 (θ t) x) (hpos : θ t x ≠ 0) :
    div (remedyForwardDrift A θ t) x =
      laplacian (θ t) x / θ t x - ‖grad (θ t) x‖ ^ 2 / θ t x ^ 2 := by
  have hgl (i : Fin 3) : DifferentiableAt ℝ (partialDeriv i (fun z ↦ Real.log (θ t z))) x :=
    differentiableAt_partialDeriv_log hθx hpos i
  have hc (i : Fin 3) :
      (fun y ↦ remedyForwardDrift A θ t y i) =
        fun y ↦ partialDeriv i (fun z ↦ Real.log (θ t z)) y - A y i := by
    ext y; fin_cases i <;> simp [remedyForwardDrift_def, PiLp.sub_apply]
  rw [div_def, laplacian_def, hc 0, hc 1, hc 2,
    partialDeriv_sub (hgl 0) hA0, partialDeriv_sub (hgl 1) hA1, partialDeriv_sub (hgl 2) hA2]
  have hlap := laplacian_log_eq hθx hpos
  rw [laplacian_def, laplacian_def] at hlap
  rw [div_def] at hdivA
  linarith

/-- Fokker-Planck equation for $\rho = \theta\theta^*$: when $\vec{\nabla}\cdot\vec{A} = 0$,
$\theta > 0$, $\partial_t\theta = H\theta$, and $\partial_t\theta^* = -H^*\theta^*$, the product
density satisfies $\partial_t\rho = \frac{1}{2}\Delta\rho - \vec{\nabla}\cdot(\vec{b}\rho)$. -/
theorem schrodingerDensity_solves_fokkerPlanck
    {A : Vec3 → Vec3} {V : Vec3 → ℝ} {θ θStar : ℝ → Vec3 → ℝ} {t : ℝ} {x : Vec3}
    (hdivA : div A x = 0)
    (hA0 : DifferentiableAt ℝ (fun y ↦ A y 0) x)
    (hA1 : DifferentiableAt ℝ (fun y ↦ A y 1) x)
    (hA2 : DifferentiableAt ℝ (fun y ↦ A y 2) x)
    (hθx : ContDiffAt ℝ 2 (θ t) x)
    (hθStarx : ContDiffAt ℝ 2 (θStar t) x)
    (hθt : DifferentiableAt ℝ (fun s ↦ θ s x) t)
    (hθStart : DifferentiableAt ℝ (fun s ↦ θStar s x) t)
    (hpos : θ t x ≠ 0)
    (hpdeθ : deriv (fun s ↦ θ s x) t = dressedEuclHamMinus A V (θ t) x)
    (hpdeθStar : deriv (fun s ↦ θStar s x) t = -dressedEuclHamPlus A V (θStar t) x) :
    deriv (fun s ↦ schrodingerDensity θ θStar s x) t =
      (1 / 2) * laplacian (schrodingerDensity θ θStar t) x -
        div (fun y ↦ schrodingerDensity θ θStar t y • remedyForwardDrift A θ t y) x := by
  have h1θ : DifferentiableAt ℝ (θ t) x := hθx.differentiableAt (by norm_num)
  have h1θStar : DifferentiableAt ℝ (θStar t) x := hθStarx.differentiableAt (by norm_num)
  have hprod_t : deriv (fun s ↦ θ s x * θStar s x) t =
      deriv (fun s ↦ θ s x) t * θStar t x + θ t x * deriv (fun s ↦ θStar s x) t := by
    have h : HasDerivAt (fun s ↦ θ s x * θStar s x)
        (deriv (fun s ↦ θ s x) t * θStar t x + θ t x * deriv (fun s ↦ θStar s x) t) t :=
      hθt.hasDerivAt.mul hθStart.hasDerivAt
    exact h.deriv
  have hb_diff (i : Fin 3) : DifferentiableAt ℝ (fun y ↦ remedyForwardDrift A θ t y i) x := by
    have hbg : (fun y ↦ remedyForwardDrift A θ t y i) =
        fun y ↦ partialDeriv i (fun z ↦ Real.log (θ t z)) y - A y i := by
      ext y; rw [remedyForwardDrift_def, PiLp.sub_apply, grad_apply]
    have hAi : DifferentiableAt ℝ (fun y ↦ A y i) x := by fin_cases i <;> assumption
    rw [hbg]
    exact (differentiableAt_partialDeriv_log hθx hpos i).sub hAi
  have hdens : schrodingerDensity θ θStar t = fun y ↦ θ t y * θStar t y := rfl
  simp only [schrodingerDensity_apply]
  rw [hdens, hprod_t, hpdeθ, hpdeθStar, dressedEuclHamMinus_def, dressedEuclHamPlus_def, hdivA,
    laplacian_mul_eq hθx hθStarx,
    div_smul_eq (ρ := fun y ↦ θ t y * θStar t y) (F := remedyForwardDrift A θ t)
      (h1θ.mul h1θStar) (hb_diff 0) (hb_diff 1) (hb_diff 2),
    div_remedyForwardDrift_eq hdivA hA0 hA1 hA2 hθx hpos,
    remedyForwardDrift_eq_inv_grad h1θ hpos]
  have hgrad_prod : grad (fun y ↦ θ t y * θStar t y) x =
      θStar t x • grad (θ t) x + θ t x • grad (θStar t) x := by
    apply vec3_ext
    · simp [grad_apply_zero, partialDeriv_mul h1θ h1θStar]; ring
    · simp [grad_apply_one, partialDeriv_mul h1θ h1θStar]; ring
    · simp [grad_apply_two, partialDeriv_mul h1θ h1θStar]; ring
  rw [hgrad_prod]
  simp only [inner_eq_coord, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    grad_apply_zero, grad_apply_one, grad_apply_two, normSq_eq_coord]
  field_simp [hpos]
  ring

/-- Forward Fokker-Planck equation for the Doob transition kernel
$p(\vec{y}, s, \vec{x}, t) = k(\vec{y}, s, \vec{x}, t)
\frac{\theta(\vec{x}, t)}{\theta(\vec{y}, s)}$:
$\partial_t p(\vec{y}, s, \vec{x}, t) = \frac{1}{2}\Delta_{\vec{x}} p -
\vec{\nabla}_{\vec{x}}\cdot(\vec{b}(\vec{x}, t) p)$. -/
theorem doobTransitionKernel_solves_forward_fokkerPlanck
    {A : Vec3 → Vec3} {V : Vec3 → ℝ} {k : Vec3 → ℝ → Vec3 → ℝ → ℝ}
    {θ : ℝ → Vec3 → ℝ} {y x : Vec3} {s t : ℝ}
    (hdivA : div A x = 0)
    (hA0 : DifferentiableAt ℝ (fun z ↦ A z 0) x)
    (hA1 : DifferentiableAt ℝ (fun z ↦ A z 1) x)
    (hA2 : DifferentiableAt ℝ (fun z ↦ A z 2) x)
    (hkx : ContDiffAt ℝ 2 (fun z ↦ k y s z t) x)
    (hθx : ContDiffAt ℝ 2 (θ t) x)
    (hkt : DifferentiableAt ℝ (fun r ↦ k y s x r) t)
    (hθt : DifferentiableAt ℝ (fun r ↦ θ r x) t)
    (hpos : θ t x ≠ 0) (hθsy : θ s y ≠ 0)
    (hpdek : deriv (fun r ↦ k y s x r) t = -dressedEuclHamPlus A V (fun z ↦ k y s z t) x)
    (hpdeθ : deriv (fun r ↦ θ r x) t = dressedEuclHamMinus A V (θ t) x) :
    deriv (fun r ↦ doobTransitionKernel k θ y s x r) t =
      (1 / 2) * laplacian (fun z ↦ doobTransitionKernel k θ y s z t) x -
        div (fun z ↦ doobTransitionKernel k θ y s z t • remedyForwardDrift A θ t z) x := by
  let θStar : ℝ → Vec3 → ℝ := fun r z ↦ k y s z r / θ s y
  have hfp := schrodingerDensity_solves_fokkerPlanck (A := A) (V := V) (θ := θ)
    (θStar := θStar) (t := t) (x := x) hdivA hA0 hA1 hA2 hθx
    (hkx.div_const _) hθt (hkt.div_const _) hpos hpdeθ
    (by
      have hd : deriv (fun r ↦ θStar r x) t = deriv (fun r ↦ k y s x r) t / θ s y :=
        deriv_div_const _
      rw [hd, hpdek, dressedEuclHamPlus_def, dressedEuclHamPlus_def]
      have hlap : laplacian (θStar t) x = laplacian (fun z ↦ k y s z t) x / θ s y := by
        have hpd (i : Fin 3) :
            partialDeriv i (partialDeriv i (fun z ↦ k y s z t * (θ s y)⁻¹)) x =
              partialDeriv i (partialDeriv i (fun z ↦ k y s z t)) x * (θ s y)⁻¹ := by
          have heq : ∀ᶠ z in nhds x,
              partialDeriv i (fun w ↦ k y s w t * (θ s y)⁻¹) z =
                partialDeriv i (fun w ↦ k y s w t) z * (θ s y)⁻¹ := by
            have hnb : ∀ᶠ z in nhds x, DifferentiableAt ℝ (fun w ↦ k y s w t) z :=
              (hkx.eventually (by norm_num)).mono fun z hz ↦ hz.differentiableAt (by norm_num)
            filter_upwards [hnb] with z hfz
            rw [partialDeriv_mul hfz (differentiableAt_const _), partialDeriv_const, mul_zero,
              add_zero]
          have hd_k := differentiableAt_partialDeriv hkx i
          rw [partialDeriv_def, Filter.EventuallyEq.fderiv_eq heq, ← partialDeriv_def,
            partialDeriv_mul hd_k (differentiableAt_const _), partialDeriv_const, mul_zero,
            add_zero]
        simp only [laplacian_def, θStar, div_eq_mul_inv, hpd 0, hpd 1, hpd 2]
        ring
      have hgr : inner ℝ (A x) (grad (θStar t) x) =
          inner ℝ (A x) (grad (fun z ↦ k y s z t) x) / θ s y := by
        have hpd (i : Fin 3) :
            partialDeriv i (θStar t) x = partialDeriv i (fun z ↦ k y s z t) x / θ s y := by
          simp only [θStar, div_eq_mul_inv]
          rw [partialDeriv_mul (hkx.differentiableAt (by norm_num)) (differentiableAt_const _),
            partialDeriv_const, mul_zero, add_zero]
        simp only [inner_eq_coord, grad_apply_zero, grad_apply_one, grad_apply_two, hpd 0, hpd 1,
          hpd 2]
        ring
      rw [hlap, hgr]
      dsimp [θStar]
      field_simp [hθsy])
  have hrel : ∀ r z, doobTransitionKernel k θ y s z r = schrodingerDensity θ θStar r z := by
    intro r z
    simp only [doobTransitionKernel_apply, schrodingerDensity_apply, θStar]
    ring
  have h1 : (fun r ↦ doobTransitionKernel k θ y s x r) =
      fun r ↦ schrodingerDensity θ θStar r x := by ext r; exact hrel r x
  have h2 : (fun z ↦ doobTransitionKernel k θ y s z t) =
      fun z ↦ schrodingerDensity θ θStar t z := by ext z; exact hrel t z
  have h3 : (fun z ↦ doobTransitionKernel k θ y s z t • remedyForwardDrift A θ t z) =
      fun z ↦ schrodingerDensity θ θStar t z • remedyForwardDrift A θ t z := by
    ext z; rw [hrel t z]
  rw [h1, h2, h3]
  exact hfp

/-- Backward Kolmogorov equation for the Doob transition kernel
$p(\vec{y}, s, \vec{x}, t) = k(\vec{y}, s, \vec{x}, t)
\frac{\theta(\vec{x}, t)}{\theta(\vec{y}, s)}$:
$-\partial_s p(\vec{y}, s, \vec{x}, t) = \frac{1}{2}\Delta_{\vec{y}} p +
\vec{b}(\vec{y}, s)\cdot\vec{\nabla}_{\vec{y}} p$. -/
theorem doobTransitionKernel_solves_backward_kolmogorov
    {A : Vec3 → Vec3} {V : Vec3 → ℝ} {k : Vec3 → ℝ → Vec3 → ℝ → ℝ}
    {θ : ℝ → Vec3 → ℝ} {y x : Vec3} {s t : ℝ}
    (hky : ContDiffAt ℝ 2 (fun z ↦ k z s x t) y)
    (hθy : ContDiffAt ℝ 2 (θ s) y)
    (hks : DifferentiableAt ℝ (fun r ↦ k y r x t) s)
    (hθs : DifferentiableAt ℝ (fun r ↦ θ r y) s)
    (hpos : θ s y ≠ 0)
    (hpdek : -deriv (fun r ↦ k y r x t) s = -dressedEuclHamMinus A V (fun z ↦ k z s x t) y)
    (hpdeθ : deriv (fun r ↦ θ r y) s = dressedEuclHamMinus A V (θ s) y) :
    -deriv (fun r ↦ doobTransitionKernel k θ y r x t) s =
      (1 / 2) * laplacian (fun z ↦ doobTransitionKernel k θ z s x t) y +
        inner ℝ (remedyForwardDrift A θ s y)
          (grad (fun z ↦ doobTransitionKernel k θ z s x t) y) := by
  have h1k : DifferentiableAt ℝ (fun z ↦ k z s x t) y := hky.differentiableAt (by norm_num)
  have h1θ : DifferentiableAt ℝ (θ s) y := hθy.differentiableAt (by norm_num)
  have hds : deriv (fun r ↦ doobTransitionKernel k θ y r x t) s =
      θ t x * ((deriv (fun r ↦ k y r x t) s * θ s y - k y s x t * deriv (fun r ↦ θ r y) s) /
        θ s y ^ 2) := by
    have hfun : (fun r ↦ doobTransitionKernel k θ y r x t) =
        fun r ↦ θ t x * (k y r x t / θ r y) := by
      ext r; simp only [doobTransitionKernel_apply]; ring
    have hd1 : DifferentiableAt ℝ (fun r ↦ k y r x t / θ r y) s := hks.div hθs hpos
    rw [hfun, deriv_const_mul _ hd1]
    have hdiv_d : HasDerivAt (fun r ↦ k y r x t / θ r y)
        ((deriv (fun r ↦ k y r x t) s * θ s y - k y s x t * deriv (fun r ↦ θ r y) s) /
          θ s y ^ 2) s :=
      hks.hasDerivAt.div hθs.hasDerivAt hpos
    rw [hdiv_d.deriv]
  have hinv_c2 : ContDiffAt ℝ 2 (fun z ↦ (θ s z)⁻¹) y := hθy.inv hpos
  have h1inv : DifferentiableAt ℝ (fun z ↦ (θ s z)⁻¹) y := hinv_c2.differentiableAt (by norm_num)
  have hinv_grad : grad (fun z ↦ (θ s z)⁻¹) y = -(θ s y ^ 2)⁻¹ • grad (θ s) y := by
    have hi : HasFDerivAt (fun z ↦ (θ s z)⁻¹) (-(θ s y ^ 2)⁻¹ • fderiv ℝ (θ s) y) y := by
      simpa [Function.comp_def] using (hasDerivAt_inv hpos).comp_hasFDerivAt y h1θ.hasFDerivAt
    apply vec3_ext
    · simp [grad_apply_zero, partialDeriv_def, hi.fderiv]
    · simp [grad_apply_one, partialDeriv_def, hi.fderiv]
    · simp [grad_apply_two, partialDeriv_def, hi.fderiv]
  have hinv_lap : laplacian (fun z ↦ (θ s z)⁻¹) y =
      -laplacian (θ s) y / θ s y ^ 2 + 2 * ‖grad (θ s) y‖ ^ 2 / θ s y ^ 3 := by
    have hterm (i : Fin 3) :
        partialDeriv i (partialDeriv i (fun z ↦ (θ s z)⁻¹)) y =
          -partialDeriv i (partialDeriv i (θ s)) y / θ s y ^ 2 +
            2 * (partialDeriv i (θ s) y) ^ 2 / θ s y ^ 3 := by
      have heq : ∀ᶠ z in nhds y,
          partialDeriv i (fun w ↦ (θ s w)⁻¹) z =
            -partialDeriv i (θ s) z * (θ s z ^ 2)⁻¹ := by
        have hnb1 : ∀ᶠ z in nhds y, DifferentiableAt ℝ (θ s) z :=
          (hθy.eventually (by norm_num)).mono fun z hz ↦ hz.differentiableAt (by norm_num)
        have hnb2 : ∀ᶠ z in nhds y, θ s z ≠ 0 :=
          (h1θ.continuousAt.ne_iff_eventually_ne continuousAt_const).mp hpos
        filter_upwards [hnb1, hnb2] with z hfz hpz
        have hi : HasFDerivAt (fun w ↦ (θ s w)⁻¹) (-(θ s z ^ 2)⁻¹ • fderiv ℝ (θ s) z) z := by
          simpa [Function.comp_def] using (hasDerivAt_inv hpz).comp_hasFDerivAt z hfz.hasFDerivAt
        simp only [partialDeriv_def, hi.fderiv, smul_apply, smul_eq_mul]
        ring
      have heq' : fderiv ℝ (partialDeriv i (fun w ↦ (θ s w)⁻¹)) y =
          fderiv ℝ (fun z ↦ -partialDeriv i (θ s) z * (θ s z ^ 2)⁻¹) y :=
        Filter.EventuallyEq.fderiv_eq heq
      have hsq_inv : HasFDerivAt (fun z ↦ (θ s z ^ 2)⁻¹)
          (-(2 * θ s y / θ s y ^ 4) • fderiv ℝ (θ s) y) y := by
        have h2 : HasDerivAt (fun u : ℝ ↦ (u ^ 2)⁻¹) (-(2 * θ s y / θ s y ^ 4)) (θ s y) := by
          have hpow := (hasDerivAt_pow 2 (θ s y)).inv (pow_ne_zero 2 hpos)
          convert hpow using 1
          field_simp [hpos]
          ring
        simpa [Function.comp_def] using h2.comp_hasFDerivAt y h1θ.hasFDerivAt
      rw [partialDeriv_def, heq', ← partialDeriv_def,
        partialDeriv_mul (f := fun z ↦ -partialDeriv i (θ s) z)
          (g := fun z ↦ (θ s z ^ 2)⁻¹)
          (differentiableAt_partialDeriv hθy i).neg hsq_inv.differentiableAt,
        partialDeriv_neg]
      simp only [partialDeriv_def, hsq_inv.fderiv, smul_apply, smul_eq_mul]
      field_simp [hpos]
    simp only [laplacian_def, hterm 0, hterm 1, hterm 2, normSq_eq_coord,
      grad_apply_zero, grad_apply_one, grad_apply_two]
    ring
  have hspatial : (fun z ↦ doobTransitionKernel k θ z s x t) =
      fun z ↦ (θ t x * k z s x t) * (θ s z)⁻¹ := by
    ext z; simp only [doobTransitionKernel_apply, div_eq_mul_inv]; ring
  rw [hds, hspatial,
    laplacian_mul_eq (f := fun z ↦ θ t x * k z s x t) (g := fun z ↦ (θ s z)⁻¹)
      (contDiffAt_const.mul hky) hinv_c2,
    hinv_lap, remedyForwardDrift_eq_inv_grad h1θ hpos]
  have h1tk : DifferentiableAt ℝ (fun z ↦ θ t x * k z s x t) y := h1k.const_mul (θ t x)
  have hlap_tk : laplacian (fun z ↦ θ t x * k z s x t) y =
      θ t x * laplacian (fun z ↦ k z s x t) y := by
    have h1 := laplacian_mul_eq (contDiffAt_const (c := θ t x)) hky
    have hc (i : Fin 3) : partialDeriv i (fun _ ↦ θ t x) = fun _ ↦ 0 := by
      ext z; exact partialDeriv_const i _ z
    simpa [laplacian_def, inner_eq_coord, grad_apply_zero, grad_apply_one, grad_apply_two, hc]
      using h1
  have hgrad_tk : grad (fun z ↦ θ t x * k z s x t) y =
      θ t x • grad (fun z ↦ k z s x t) y := by
    apply vec3_ext
    · simp [grad_apply_zero, partialDeriv_const_mul _ h1k]
    · simp [grad_apply_one, partialDeriv_const_mul _ h1k]
    · simp [grad_apply_two, partialDeriv_const_mul _ h1k]
  have hgrad_prod : grad (fun z ↦ (θ t x * k z s x t) * (θ s z)⁻¹) y =
      (θ s y)⁻¹ • grad (fun z ↦ θ t x * k z s x t) y +
        (θ t x * k y s x t) • grad (fun z ↦ (θ s z)⁻¹) y := by
    apply vec3_ext
    · simp [grad_apply_zero, partialDeriv_mul h1tk h1inv]; ring
    · simp [grad_apply_one, partialDeriv_mul h1tk h1inv]; ring
    · simp [grad_apply_two, partialDeriv_mul h1tk h1inv]; ring
  rw [hlap_tk, hgrad_prod, hgrad_tk, hinv_grad]
  have hk_deriv : deriv (fun r ↦ k y r x t) s = dressedEuclHamMinus A V (fun z ↦ k z s x t) y := by
    linarith
  rw [hk_deriv, hpdeθ, dressedEuclHamMinus_def, dressedEuclHamMinus_def]
  simp only [inner_eq_coord, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, grad_apply_zero, grad_apply_one, grad_apply_two, normSq_eq_coord]
  field_simp [hpos]
  ring

/-! ### 3D Harmonic Oscillator Witness and Curl-of-Curl Sign Separation -/

private lemma differentiableAt_coord_sr (j : Fin 3) (x : Vec3) :
    DifferentiableAt ℝ (fun y : Vec3 ↦ y j) x :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).comp
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearMap).differentiableAt

private lemma partialDeriv_coord_sr (i j : Fin 3) (x : Vec3) :
    partialDeriv i (fun y : Vec3 ↦ y j) x = if j = i then 1 else 0 := by
  have hid : (fun y : Vec3 ↦ y j) =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).comp
        (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearMap := rfl
  rw [partialDeriv_def, hid, ContinuousLinearMap.fderiv]
  fin_cases i <;> fin_cases j <;> simp

/-- Three-dimensional harmonic oscillator ground-state forward solution
$\theta(\vec{x}, t) = \pi^{-3/4}\exp(-\|\vec{x}\|^2/2 + \frac{3}{2}t)$ for
$H = -\frac{1}{2}\Delta + \frac{1}{2}\|\vec{x}\|^2$. -/
noncomputable def harmonicTheta (t : ℝ) (x : Vec3) : ℝ :=
  Real.pi ^ (-(3 : ℝ) / 4) * Real.exp (-‖x‖ ^ 2 / 2 + (3 / 2) * t)

@[simp] theorem harmonicTheta_apply (t : ℝ) (x : Vec3) :
    harmonicTheta t x = Real.pi ^ (-(3 : ℝ) / 4) * Real.exp (-‖x‖ ^ 2 / 2 + (3 / 2) * t) := by rfl

/-- Three-dimensional harmonic oscillator ground-state backward solution
$\theta^*(\vec{x}, t) = \pi^{-3/4}\exp(-\|\vec{x}\|^2/2 - \frac{3}{2}t)$ solving
$\partial_t\theta^* = -H^*\theta^*$. -/
noncomputable def harmonicThetaStar (t : ℝ) (x : Vec3) : ℝ :=
  Real.pi ^ (-(3 : ℝ) / 4) * Real.exp (-‖x‖ ^ 2 / 2 - (3 / 2) * t)

@[simp] theorem harmonicThetaStar_apply (t : ℝ) (x : Vec3) :
    harmonicThetaStar t x =
      Real.pi ^ (-(3 : ℝ) / 4) * Real.exp (-‖x‖ ^ 2 / 2 - (3 / 2) * t) := by rfl

/-- Harmonic potential $V(\vec{x}) = \frac{1}{2}\|\vec{x}\|^2$. -/
noncomputable def harmonicPotential (x : Vec3) : ℝ :=
  (1 / 2) * ‖x‖ ^ 2

@[simp] theorem harmonicPotential_apply (x : Vec3) :
    harmonicPotential x = (1 / 2) * ‖x‖ ^ 2 := by rfl

private lemma harmonicTheta_pos (t : ℝ) (x : Vec3) : 0 < harmonicTheta t x :=
  mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.exp_pos _)

private lemma harmonicThetaStar_pos (t : ℝ) (x : Vec3) : 0 < harmonicThetaStar t x :=
  mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.exp_pos _)

private lemma contDiff_normSq_sr : ContDiff ℝ 2 (fun x : Vec3 ↦ ‖x‖ ^ 2) := by
  have hnorm : (fun x : Vec3 ↦ ‖x‖ ^ 2) = fun x : Vec3 ↦ (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
    ext x; exact normSq_eq_coord x
  have hc (j : Fin 3) : ContDiff ℝ 2 (fun x : Vec3 ↦ x j) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).comp
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearMap).contDiff
  rw [hnorm]
  exact (((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)

private lemma harmonicTheta_contDiff (t : ℝ) : ContDiff ℝ 2 (harmonicTheta t) := by
  have hnorm : ContDiff ℝ 2 (fun x : Vec3 ↦ ‖x‖ ^ 2) := contDiff_normSq_sr
  exact contDiff_const.mul (((hnorm.neg.div_const 2).add contDiff_const).exp)

private lemma harmonicThetaStar_contDiff (t : ℝ) : ContDiff ℝ 2 (harmonicThetaStar t) := by
  have hnorm : ContDiff ℝ 2 (fun x : Vec3 ↦ ‖x‖ ^ 2) := contDiff_normSq_sr
  exact contDiff_const.mul (((hnorm.neg.div_const 2).sub contDiff_const).exp)

private lemma harmonicTheta_grad (t : ℝ) (x : Vec3) :
    grad (harmonicTheta t) x = (-harmonicTheta t x) • x := by
  have hpd (i : Fin 3) : partialDeriv i (harmonicTheta t) x = -harmonicTheta t x * x i := by
    have hfun : harmonicTheta t =
        fun y ↦ Real.pi ^ (-(3 : ℝ) / 4) *
          Real.exp (-((y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2) / 2 + (3 / 2) * t) := by
      ext y; dsimp [harmonicTheta]; rw [normSq_eq_coord]
    have hcoord := fun j ↦ differentiableAt_coord_sr j x
    have hcomp : DifferentiableAt ℝ
        (fun y : Vec3 ↦ -((y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2) / 2 + (3 / 2) * t) x := by
      fun_prop
    rw [hfun, partialDeriv_const_mul _ hcomp.exp]
    have hexp_d : partialDeriv i
        (fun y : Vec3 ↦ Real.exp (-((y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2) / 2 + (3 / 2) * t)) x =
        Real.exp (-((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) / 2 + (3 / 2) * t) *
          partialDeriv i
            (fun y : Vec3 ↦ -((y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2) / 2 + (3 / 2) * t) x := by
      have hd : HasFDerivAt
          (fun y : Vec3 ↦ Real.exp (-((y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2) / 2 + (3 / 2) * t))
          (Real.exp (-((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) / 2 + (3 / 2) * t) •
            fderiv ℝ
              (fun y : Vec3 ↦ -((y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2) / 2 + (3 / 2) * t) x)
          x := (Real.hasDerivAt_exp _).comp_hasFDerivAt x hcomp.hasFDerivAt
      simp only [partialDeriv_def, hd.fderiv, smul_apply, smul_eq_mul]
    have hpoly_d : partialDeriv i
        (fun y : Vec3 ↦ -((y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2) / 2 + (3 / 2) * t) x = -x i := by
      have hdiv_d : (fun y : Vec3 ↦ -((y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2) / 2 + (3 / 2) * t) =
          fun y ↦ (-(1 / 2)) * ((y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2) + (3 / 2) * t := by
        ext y; ring
      have hsum_diff :
          DifferentiableAt ℝ (fun y : Vec3 ↦ (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2) x :=
        (((hcoord 0).pow 2).add ((hcoord 1).pow 2)).add ((hcoord 2).pow 2)
      rw [hdiv_d,
        partialDeriv_add
          (f := fun y : Vec3 ↦ -(1 / 2) * ((y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2))
          (g := fun _ ↦ (3 / 2) * t)
          ((differentiableAt_const _).mul hsum_diff) (differentiableAt_const _),
        partialDeriv_const, add_zero,
        partialDeriv_const_mul (-(1 / 2)) hsum_diff,
        partialDeriv_add (f := fun y : Vec3 ↦ (y 0) ^ 2 + (y 1) ^ 2) (g := fun y : Vec3 ↦ (y 2) ^ 2)
          (((hcoord 0).pow 2).add ((hcoord 1).pow 2)) ((hcoord 2).pow 2),
        partialDeriv_add (f := fun y : Vec3 ↦ (y 0) ^ 2) (g := fun y : Vec3 ↦ (y 1) ^ 2)
          ((hcoord 0).pow 2) ((hcoord 1).pow 2),
        partialDeriv_sq (hcoord 0), partialDeriv_sq (hcoord 1), partialDeriv_sq (hcoord 2),
        partialDeriv_coord_sr i 0 x, partialDeriv_coord_sr i 1 x, partialDeriv_coord_sr i 2 x]
      fin_cases i <;> simp
    rw [hexp_d, hpoly_d]
    dsimp [harmonicTheta]
    ring
  apply vec3_ext
  · simp [grad_apply_zero, hpd 0]
  · simp [grad_apply_one, hpd 1]
  · simp [grad_apply_two, hpd 2]

private lemma harmonicThetaStar_grad (t : ℝ) (x : Vec3) :
    grad (harmonicThetaStar t) x = (-harmonicThetaStar t x) • x := by
  have hrel : harmonicThetaStar t = fun y ↦ Real.exp (-3 * t) * harmonicTheta t y := by
    ext y
    dsimp [harmonicThetaStar, harmonicTheta]
    rw [← mul_assoc, mul_comm (Real.exp (-3 * t)), mul_assoc, ← Real.exp_add]
    ring_nf
  have h1θ : DifferentiableAt ℝ (harmonicTheta t) x :=
    (harmonicTheta_contDiff t).differentiable (by norm_num) x
  apply vec3_ext
  · rw [hrel, grad_apply_zero, partialDeriv_const_mul _ h1θ]
    have h0 := congr_arg (fun v : Vec3 ↦ v 0) (harmonicTheta_grad t x)
    simp only [grad_apply_zero, PiLp.smul_apply, smul_eq_mul] at h0
    rw [h0]
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  · rw [hrel, grad_apply_one, partialDeriv_const_mul _ h1θ]
    have h1 := congr_arg (fun v : Vec3 ↦ v 1) (harmonicTheta_grad t x)
    simp only [grad_apply_one, PiLp.smul_apply, smul_eq_mul] at h1
    rw [h1]
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  · rw [hrel, grad_apply_two, partialDeriv_const_mul _ h1θ]
    have h2 := congr_arg (fun v : Vec3 ↦ v 2) (harmonicTheta_grad t x)
    simp only [grad_apply_two, PiLp.smul_apply, smul_eq_mul] at h2
    rw [h2]
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring

/-- Forward drift of the 3D harmonic oscillator ground state equals
$\vec{b}(\vec{x}, t) = -\vec{x}$. -/
theorem harmonic_forwardDrift_eq (t : ℝ) (x : Vec3) :
    remedyForwardDrift (fun _ ↦ 0) harmonicTheta t x = -x := by
  have h1θ : DifferentiableAt ℝ (harmonicTheta t) x :=
    (harmonicTheta_contDiff t).differentiable (by norm_num) x
  rw [remedyForwardDrift_eq_inv_grad h1θ (harmonicTheta_pos t x).ne', harmonicTheta_grad, sub_zero]
  apply vec3_ext
  · simp [PiLp.smul_apply, smul_eq_mul]; field_simp [(harmonicTheta_pos t x).ne']
  · simp [PiLp.smul_apply, smul_eq_mul]; field_simp [(harmonicTheta_pos t x).ne']
  · simp [PiLp.smul_apply, smul_eq_mul]; field_simp [(harmonicTheta_pos t x).ne']

/-- Backward drift of the 3D harmonic oscillator ground state equals
$\vec{b}^*(\vec{x}, t) = +\vec{x}$. -/
theorem harmonic_backwardDrift_eq (t : ℝ) (x : Vec3) :
    remedyBackwardDrift (fun _ ↦ 0) harmonicThetaStar t x = x := by
  have h1θ : DifferentiableAt ℝ (harmonicThetaStar t) x :=
    (harmonicThetaStar_contDiff t).differentiable (by norm_num) x
  rw [remedyBackwardDrift_eq_neg_inv_grad h1θ (harmonicThetaStar_pos t x).ne',
    harmonicThetaStar_grad, add_zero]
  apply vec3_ext
  · simp [PiLp.smul_apply, smul_eq_mul]
    field_simp [(harmonicThetaStar_pos t x).ne']
  · simp [PiLp.smul_apply, smul_eq_mul]
    field_simp [(harmonicThetaStar_pos t x).ne']
  · simp [PiLp.smul_apply, smul_eq_mul]
    field_simp [(harmonicThetaStar_pos t x).ne']

/-- On the 3D harmonic oscillator ground state, the current velocity vanishes identically
($\vec{v} = \vec{0}$) while the osmotic velocity is $\vec{u}(\vec{x}, t) = -\vec{x}$. -/
theorem harmonic_velocities_eq (t : ℝ) (x : Vec3) :
    currentVelocity (remedyForwardDrift (fun _ ↦ 0) harmonicTheta)
        (remedyBackwardDrift (fun _ ↦ 0) harmonicThetaStar) t x = 0 ∧
      osmoticVelocity (remedyForwardDrift (fun _ ↦ 0) harmonicTheta)
        (remedyBackwardDrift (fun _ ↦ 0) harmonicThetaStar) t x = -x := by
  rw [currentVelocity_def, osmoticVelocity_def, harmonic_forwardDrift_eq,
    harmonic_backwardDrift_eq]
  constructor
  · apply vec3_ext <;> simp
  · apply vec3_ext <;> simp <;> ring

/-- Sign-separation witness for the curl-of-magnetic-field term in `forward_acceleration_eq`:
for the divergenceless vector potential $\vec{A}(x, y, z) = (0, 0, x^2)$ at
$\vec{x}_0 = (1, 0, 0)$, $\vec{\nabla}\times(\vec{\nabla}\times\vec{A})(\vec{x}_0) =
(0, 0, -2) \ne \vec{0}$, so $-\frac{1}{2}\vec{\nabla}\times(\vec{\nabla}\times\vec{A}) \ne
+\frac{1}{2}\vec{\nabla}\times(\vec{\nabla}\times\vec{A})$. (This distinguishes the
$+\frac{1}{2}\vec{\nabla}\times\vec{B}$ sign proved in `forward_acceleration_eq` from the
opposite sign printed in an earlier `v1` draft of Section 7, which was removed in
`arXiv:2302.10154v5`.) -/
theorem errata_eq83_curl_curl_sign :
    let A : Vec3 → Vec3 := fun x ↦ vec3 0 0 ((x 0) ^ 2)
    let x₀ : Vec3 := vec3 1 0 0
    div A x₀ = 0 ∧
      -(1 / 2 : ℝ) • curl (curl A) x₀ ≠ (1 / 2 : ℝ) • curl (curl A) x₀ := by
  intro A x₀
  have hcurl_A : curl A = fun y : Vec3 ↦ vec3 0 (-2 * y 0) 0 := by
    ext y i
    have hcy := differentiableAt_coord_sr 0 y
    fin_cases i
    · simp [A, curl_apply_zero, partialDeriv_sq hcy, partialDeriv_coord_sr]
    · simp [A, curl_apply_one, partialDeriv_sq hcy, partialDeriv_coord_sr]
    · simp [A, curl_apply_two]
  have hcc : curl (curl A) x₀ = vec3 0 0 (-2) := by
    rw [hcurl_A]
    apply vec3_ext
    · simp [curl_apply_zero, partialDeriv_neg,
        partialDeriv_const_mul _ (differentiableAt_coord_sr 0 x₀), partialDeriv_coord_sr]
    · simp [curl_apply_one]
    · simp only [curl_apply_two, vec3_apply_one, vec3_apply_zero, partialDeriv_const, sub_zero,
        partialDeriv_const_mul _ (differentiableAt_coord_sr 0 x₀), partialDeriv_coord_sr]
      simp
  refine ⟨?_, ?_⟩
  · simp [A, div_def, partialDeriv_sq (differentiableAt_coord_sr 0 x₀), partialDeriv_coord_sr]
  · rw [hcc]
    intro heq
    have h2 := congr_arg (fun v : Vec3 ↦ v 2) heq
    simp at h2
    linarith

end Papers.arxiv_2302_10154
