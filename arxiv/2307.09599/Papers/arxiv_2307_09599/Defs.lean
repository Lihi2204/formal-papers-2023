module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago M. P. de Abreu, Ricardo Miranda
   Martins, "Sharp estimates for the number of limit cycles in discontinuous generalized
   Li\'enard equations", arXiv:2307.09599, https://arxiv.org/abs/2307.09599. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Filippov
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Definitions for Discontinuous Generalized Liénard Equations

Core definitions for the discontinuous generalized Liénard differential system
$$\dot{x} = y, \qquad \dot{y} = -x - \varepsilon (f(x) y + \mathrm{sgn}(y) g(x)),$$
its Filippov crossing locus on the switching line $\{y = 0\}$, Carathéodory crossing solutions,
periodic orbits and limit cycles bifurcating from the linear center, polar-coordinate
reparametrization in $\theta$, and the first-order averaged function $F_0(r)$.

## Main declarations

* `Papers.«arxiv-2307.09599».lienardUpperField`, `Papers.«arxiv-2307.09599».lienardLowerField`,
  `Papers.«arxiv-2307.09599».lienardVectorField`: smooth zone fields $X_\varepsilon, Y_\varepsilon$
  and the discontinuous generalized Liénard vector field.
* `Papers.«arxiv-2307.09599».lienardSwitchingForm`,
  `Papers.«arxiv-2307.09599».IsLienardCrossingPoint`: switching differential $dh = dy$ and
  Filippov crossing predicate on $\{y = 0\}$.
* `Papers.«arxiv-2307.09599».IsDiscontinuousLienardSol`,
  `Papers.«arxiv-2307.09599».IsPeriodicOrbit`, `Papers.«arxiv-2307.09599».IsLimitCycle`,
  `Papers.«arxiv-2307.09599».BifurcatesFromCenterCircle`: Carathéodory crossing trajectories,
  periodic orbits, isolated limit cycles, and bifurcation from circles of the linear center.
* `Papers.«arxiv-2307.09599».polarToCart`, `Papers.«arxiv-2307.09599».polarPerturbation`,
  `Papers.«arxiv-2307.09599».polarRadialRHS`, `Papers.«arxiv-2307.09599».polarAngularRHS`,
  `Papers.«arxiv-2307.09599».thetaReparamRHS`, `Papers.«arxiv-2307.09599».firstOrderAvgIntegrand`,
  `Papers.«arxiv-2307.09599».firstOrderRemainder`: polar-coordinate vector field and
  $\theta$-reparametrized perturbation expansion.
* `Papers.«arxiv-2307.09599».oddPolarIntegral`, `Papers.«arxiv-2307.09599».evenPolarIntegral`,
  `Papers.«arxiv-2307.09599».averagedFunc`: first-order averaged function $F_0(r)$ and its
  constituent trigonometric integrals $I(f, r)$ and $J(g, r)$.
* `Papers.«arxiv-2307.09599».regularizedSign`,
  `Papers.«arxiv-2307.09599».regularizedLienardVectorField`: Sotomayor–Teixeira piecewise-linear
  regularization $\varphi_w(y)$ for the classical Martins–Mereu system.

## Source correspondence

- `main.tex` (`arXiv:2307.09599`):
  - `\eqref{miranda-syst}`, `\eqref{miranda-syst2}`, `\label{martins-mereu}`:
    `regularizedSign`, `regularizedLienardVectorField`.
  - `\eqref{main-syst}`: `lienardVectorField`, `IsDiscontinuousLienardSol`, `IsPeriodicOrbit`,
    `IsLimitCycle`, `BifurcatesFromCenterCircle`.
  - `\eqref{filippovvect}`, `\label{proph1}`: `lienardUpperField`, `lienardLowerField`,
    `lienardSwitchingForm`, `IsLienardCrossingPoint`.
  - Section 3 (`main.tex:189-234`): `polarToCart`, `polarPerturbation`, `polarRadialRHS`,
    `polarAngularRHS`, `thetaReparamRHS`, `firstOrderAvgIntegrand`, `firstOrderRemainder`,
    `oddPolarIntegral`, `evenPolarIntegral`, `averagedFunc`.

-/

@[expose] public section

noncomputable section

open MeasureTheory Polynomial Real Set

namespace Papers.arxiv_2307_09599

/-! ### 1. Discontinuous Generalized Liénard Vector Field and Filippov Crossing -/

/-- Smooth upper-half-plane vector field $X_\varepsilon(x, y) = (y, -x - \varepsilon(f(x)y + g(x)))$
on $\Sigma^+ = \{y > 0\}$. -/
def lienardUpperField (f g : ℝ[X]) (ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, -p.1 - ε * (f.eval p.1 * p.2 + g.eval p.1))

theorem lienardUpperField_def (f g : ℝ[X]) (ε : ℝ) :
    lienardUpperField f g ε =
      fun p : ℝ × ℝ ↦ (p.2, -p.1 - ε * (f.eval p.1 * p.2 + g.eval p.1)) := rfl

@[simp]
theorem lienardUpperField_apply (f g : ℝ[X]) (ε : ℝ) (p : ℝ × ℝ) :
    lienardUpperField f g ε p = (p.2, -p.1 - ε * (f.eval p.1 * p.2 + g.eval p.1)) := rfl

/-- Smooth lower-half-plane vector field $Y_\varepsilon(x, y) = (y, -x - \varepsilon(f(x)y - g(x)))$
on $\Sigma^- = \{y < 0\}$. -/
def lienardLowerField (f g : ℝ[X]) (ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, -p.1 - ε * (f.eval p.1 * p.2 - g.eval p.1))

theorem lienardLowerField_def (f g : ℝ[X]) (ε : ℝ) :
    lienardLowerField f g ε =
      fun p : ℝ × ℝ ↦ (p.2, -p.1 - ε * (f.eval p.1 * p.2 - g.eval p.1)) := rfl

@[simp]
theorem lienardLowerField_apply (f g : ℝ[X]) (ε : ℝ) (p : ℝ × ℝ) :
    lienardLowerField f g ε p = (p.2, -p.1 - ε * (f.eval p.1 * p.2 - g.eval p.1)) := rfl

/-- Discontinuous generalized Liénard vector field
$Z_\varepsilon(x, y) = (y, -x - \varepsilon(f(x)y + \mathrm{sgn}(y) g(x)))$. -/
def lienardVectorField (f g : ℝ[X]) (ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, -p.1 - ε * (f.eval p.1 * p.2 + Real.sign p.2 * g.eval p.1))

theorem lienardVectorField_def (f g : ℝ[X]) (ε : ℝ) :
    lienardVectorField f g ε =
      fun p : ℝ × ℝ ↦ (p.2, -p.1 - ε * (f.eval p.1 * p.2 + Real.sign p.2 * g.eval p.1)) := rfl

@[simp]
theorem lienardVectorField_apply (f g : ℝ[X]) (ε : ℝ) (p : ℝ × ℝ) :
    lienardVectorField f g ε p =
      (p.2, -p.1 - ε * (f.eval p.1 * p.2 + Real.sign p.2 * g.eval p.1)) := rfl

theorem lienardVectorField_eq_upper_of_pos {f g : ℝ[X]} {ε : ℝ} {p : ℝ × ℝ} (hp : 0 < p.2) :
    lienardVectorField f g ε p = lienardUpperField f g ε p := by
  simp [Real.sign_of_pos hp]

theorem lienardVectorField_eq_lower_of_neg {f g : ℝ[X]} {ε : ℝ} {p : ℝ × ℝ} (hp : p.2 < 0) :
    lienardVectorField f g ε p = lienardLowerField f g ε p := by
  simp [Real.sign_of_neg hp, sub_eq_add_neg]

/-- Differential $dh = dy$ of the switching function $h(x, y) = y$, evaluating Lie derivatives
$Xh(p)$ and $Yh(p)$ along the switching line $\Sigma = \{y = 0\}$. -/
def lienardSwitchingForm : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.snd ℝ ℝ ℝ

theorem lienardSwitchingForm_def :
    lienardSwitchingForm = LinearMap.snd ℝ ℝ ℝ := rfl

@[simp]
theorem lienardSwitchingForm_apply (v : ℝ × ℝ) :
    lienardSwitchingForm v = v.2 := rfl

/-- A point $(x, 0) \in \Sigma = \{y = 0\}$ lies in the Filippov crossing region $\Sigma^c$ of
$(X_\varepsilon, Y_\varepsilon)$ when
$(X_\varepsilon h)(x, 0) \cdot (Y_\varepsilon h)(x, 0) > 0$. -/
def IsLienardCrossingPoint (f g : ℝ[X]) (ε x : ℝ) : Prop :=
  ODE.IsFilippovCrossing lienardSwitchingForm
    (lienardUpperField f g ε (x, 0)) (lienardLowerField f g ε (x, 0))

theorem isLienardCrossingPoint_def (f g : ℝ[X]) (ε x : ℝ) :
    IsLienardCrossingPoint f g ε x =
      ODE.IsFilippovCrossing lienardSwitchingForm
        (lienardUpperField f g ε (x, 0)) (lienardLowerField f g ε (x, 0)) := rfl

@[simp]
theorem isLienardCrossingPoint_iff {f g : ℝ[X]} {ε x : ℝ} :
    IsLienardCrossingPoint f g ε x ↔ 0 < (-x - ε * g.eval x) * (-x + ε * g.eval x) := by
  rw [isLienardCrossingPoint_def, ODE.isFilippovCrossing_iff]
  simp [sub_eq_add_neg]

/-- Sotomayor–Teixeira piecewise-linear regularization $\varphi_w(y)$ for $w > 0$, used in the
classical Martins–Mereu regularized Liénard system. -/
def regularizedSign (w y : ℝ) : ℝ :=
  if y < -w then -1 else if y ≤ w then y / w else 1

theorem regularizedSign_def (w : ℝ) :
    regularizedSign w = fun y : ℝ ↦ if y < -w then -1 else if y ≤ w then y / w else 1 := rfl

@[simp]
theorem regularizedSign_apply (w y : ℝ) :
    regularizedSign w y = if y < -w then -1 else if y ≤ w then y / w else 1 := rfl

/-- Regularized generalized Liénard vector field with piecewise-linear transition $\varphi_w(y)$. -/
def regularizedLienardVectorField (f g : ℝ[X]) (w ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, -p.1 - ε * (f.eval p.1 * p.2 + regularizedSign w p.2 * g.eval p.1))

theorem regularizedLienardVectorField_def (f g : ℝ[X]) (w ε : ℝ) :
    regularizedLienardVectorField f g w ε =
      fun p : ℝ × ℝ ↦
        (p.2, -p.1 - ε * (f.eval p.1 * p.2 + regularizedSign w p.2 * g.eval p.1)) := rfl

@[simp]
theorem regularizedLienardVectorField_apply (f g : ℝ[X]) (w ε : ℝ) (p : ℝ × ℝ) :
    regularizedLienardVectorField f g w ε p =
      (p.2, -p.1 - ε * (f.eval p.1 * p.2 + regularizedSign w p.2 * g.eval p.1)) := rfl

/-! ### 2. Carathéodory Crossing Solutions, Periodic Orbits, and Limit Cycles -/

/-- A continuous curve $\gamma : \mathbb{R} \to \mathbb{R} \times \mathbb{R}$ is a Carathéodory
crossing solution of the discontinuous Liénard system if it satisfies the integral equation
$\gamma(t) - \gamma(t_0) = \int_{t_0}^t Z_\varepsilon(\gamma(s))\,ds$ for all
$t_0, t \in \mathbb{R}$. In particular, $\dot{\gamma}(t) = Z_\varepsilon(\gamma(t))$ whenever
$\gamma_2(t) \neq 0$, and trajectories match continuously across the crossing locus $\Sigma^c$. -/
def IsDiscontinuousLienardSol (f g : ℝ[X]) (ε : ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  Continuous γ ∧
    ∀ t₀ t : ℝ,
      (γ t).1 - (γ t₀).1 = ∫ s in t₀..t, (lienardVectorField f g ε (γ s)).1 ∧
      (γ t).2 - (γ t₀).2 = ∫ s in t₀..t, (lienardVectorField f g ε (γ s)).2

theorem isDiscontinuousLienardSol_def (f g : ℝ[X]) (ε : ℝ) (γ : ℝ → ℝ × ℝ) :
    IsDiscontinuousLienardSol f g ε γ =
      (Continuous γ ∧
        ∀ t₀ t : ℝ,
          (γ t).1 - (γ t₀).1 = ∫ s in t₀..t, (lienardVectorField f g ε (γ s)).1 ∧
          (γ t).2 - (γ t₀).2 = ∫ s in t₀..t, (lienardVectorField f g ε (γ s)).2) := rfl

@[simp]
theorem isDiscontinuousLienardSol_iff {f g : ℝ[X]} {ε : ℝ} {γ : ℝ → ℝ × ℝ} :
    IsDiscontinuousLienardSol f g ε γ ↔
      Continuous γ ∧
        ∀ t₀ t : ℝ,
          (γ t).1 - (γ t₀).1 = ∫ s in t₀..t, (lienardVectorField f g ε (γ s)).1 ∧
          (γ t).2 - (γ t₀).2 = ∫ s in t₀..t, (lienardVectorField f g ε (γ s)).2 := Iff.rfl

/-- A non-constant periodic orbit trace $\Gamma \subseteq \mathbb{R} \times \mathbb{R}$ of the
discontinuous generalized Liénard system. -/
def IsPeriodicOrbit (f g : ℝ[X]) (ε : ℝ) (Γ : Set (ℝ × ℝ)) : Prop :=
  ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ),
    0 < T ∧ IsDiscontinuousLienardSol f g ε γ ∧ Function.Periodic γ T ∧
      (∃ t₁ t₂ : ℝ, γ t₁ ≠ γ t₂) ∧ Set.range γ = Γ

theorem isPeriodicOrbit_def (f g : ℝ[X]) (ε : ℝ) (Γ : Set (ℝ × ℝ)) :
    IsPeriodicOrbit f g ε Γ =
      (∃ (γ : ℝ → ℝ × ℝ) (T : ℝ),
        0 < T ∧ IsDiscontinuousLienardSol f g ε γ ∧ Function.Periodic γ T ∧
          (∃ t₁ t₂ : ℝ, γ t₁ ≠ γ t₂) ∧ Set.range γ = Γ) := rfl

/-- A limit cycle $\Gamma \subseteq \mathbb{R} \times \mathbb{R}$ is an isolated periodic orbit:
there exists an open neighborhood $W$ of $\Gamma$ containing no other periodic orbit trace. -/
def IsLimitCycle (f g : ℝ[X]) (ε : ℝ) (Γ : Set (ℝ × ℝ)) : Prop :=
  IsPeriodicOrbit f g ε Γ ∧
    ∃ W : Set (ℝ × ℝ), IsOpen W ∧ Γ ⊆ W ∧
      ∀ Γ' : Set (ℝ × ℝ), IsPeriodicOrbit f g ε Γ' → Γ' ⊆ W → Γ' = Γ

theorem isLimitCycle_def (f g : ℝ[X]) (ε : ℝ) (Γ : Set (ℝ × ℝ)) :
    IsLimitCycle f g ε Γ =
      (IsPeriodicOrbit f g ε Γ ∧
        ∃ W : Set (ℝ × ℝ), IsOpen W ∧ Γ ⊆ W ∧
          ∀ Γ' : Set (ℝ × ℝ), IsPeriodicOrbit f g ε Γ' → Γ' ⊆ W → Γ' = Γ) := rfl

/-- The periodic orbit $\{x^2 + y^2 = r^2\}$ of the unperturbed linear center $\dot{x} = y$,
$\dot{y} = -x$ of radius $r > 0$. -/
def centerCircle (r : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = r ^ 2}

theorem centerCircle_def (r : ℝ) :
    centerCircle r = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = r ^ 2} := rfl

@[simp]
theorem mem_centerCircle_iff {r : ℝ} {p : ℝ × ℝ} :
    p ∈ centerCircle r ↔ p.1 ^ 2 + p.2 ^ 2 = r ^ 2 := Iff.rfl

/-- A family of limit cycles $\Gamma(\varepsilon)$ bifurcates from the periodic orbit of radius
$r_0 > 0$ of the unperturbed linear center as $\varepsilon \to 0$ if for every $\delta > 0$ and all
sufficiently small $|\varepsilon| \neq 0$, $\Gamma(\varepsilon)$ is a limit cycle contained in the
$\delta$-annulus around the circle of radius $r_0$. -/
def BifurcatesFromCenterCircle (f g : ℝ[X]) (r₀ : ℝ) (Γ : ℝ → Set (ℝ × ℝ)) : Prop :=
  ∀ δ > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
    IsLimitCycle f g ε (Γ ε) ∧
      ∀ p ∈ Γ ε, |Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - r₀| < δ

theorem bifurcatesFromCenterCircle_def (f g : ℝ[X]) (r₀ : ℝ) (Γ : ℝ → Set (ℝ × ℝ)) :
    BifurcatesFromCenterCircle f g r₀ Γ =
      (∀ δ > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
        IsLimitCycle f g ε (Γ ε) ∧
          ∀ p ∈ Γ ε, |Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - r₀| < δ) := rfl

/-! ### 3. Polar Coordinates, $\theta$-Reparametrization, and First-Order Averaging -/

/-- Polar-to-Cartesian coordinate map $(r, \theta) \mapsto (r \cos\theta, r \sin\theta)$. -/
def polarToCart (r θ : ℝ) : ℝ × ℝ :=
  (r * Real.cos θ, r * Real.sin θ)

theorem polarToCart_def (r θ : ℝ) :
    polarToCart r θ = (r * Real.cos θ, r * Real.sin θ) := rfl

@[simp]
theorem polarToCart_apply (r θ : ℝ) :
    polarToCart r θ = (r * Real.cos θ, r * Real.sin θ) := rfl

/-- Perturbation term $A(r, \theta) = f(r \cos\theta) r \sin\theta +
\mathrm{sgn}(r \sin\theta) g(r \cos\theta)$ appearing in polar coordinates. -/
def polarPerturbation (f g : ℝ[X]) (r θ : ℝ) : ℝ :=
  f.eval (r * Real.cos θ) * (r * Real.sin θ) +
    Real.sign (r * Real.sin θ) * g.eval (r * Real.cos θ)

theorem polarPerturbation_def (f g : ℝ[X]) (r θ : ℝ) :
    polarPerturbation f g r θ =
      f.eval (r * Real.cos θ) * (r * Real.sin θ) +
        Real.sign (r * Real.sin θ) * g.eval (r * Real.cos θ) := rfl

@[simp]
theorem polarPerturbation_apply (f g : ℝ[X]) (r θ : ℝ) :
    polarPerturbation f g r θ =
      f.eval (r * Real.cos θ) * (r * Real.sin θ) +
        Real.sign (r * Real.sin θ) * g.eval (r * Real.cos θ) := rfl

/-- Radial right-hand side $\dot{r} = -\varepsilon \sin\theta \cdot A(r, \theta)$. -/
def polarRadialRHS (f g : ℝ[X]) (ε r θ : ℝ) : ℝ :=
  -ε * Real.sin θ * polarPerturbation f g r θ

theorem polarRadialRHS_def (f g : ℝ[X]) (ε r θ : ℝ) :
    polarRadialRHS f g ε r θ = -ε * Real.sin θ * polarPerturbation f g r θ := rfl

@[simp]
theorem polarRadialRHS_apply (f g : ℝ[X]) (ε r θ : ℝ) :
    polarRadialRHS f g ε r θ = -ε * Real.sin θ * polarPerturbation f g r θ := rfl

/-- Angular right-hand side
$\dot{\theta} = -1 - \frac{\varepsilon}{r} \cos\theta \cdot A(r, \theta)$. -/
def polarAngularRHS (f g : ℝ[X]) (ε r θ : ℝ) : ℝ :=
  -1 - (ε / r) * Real.cos θ * polarPerturbation f g r θ

theorem polarAngularRHS_def (f g : ℝ[X]) (ε r θ : ℝ) :
    polarAngularRHS f g ε r θ = -1 - (ε / r) * Real.cos θ * polarPerturbation f g r θ := rfl

@[simp]
theorem polarAngularRHS_apply (f g : ℝ[X]) (ε r θ : ℝ) :
    polarAngularRHS f g ε r θ = -1 - (ε / r) * Real.cos θ * polarPerturbation f g r θ := rfl

/-- Reparametrized radial vector field $\frac{dr}{d\theta} = \dot{r} / \dot{\theta}$. -/
def thetaReparamRHS (f g : ℝ[X]) (ε r θ : ℝ) : ℝ :=
  polarRadialRHS f g ε r θ / polarAngularRHS f g ε r θ

theorem thetaReparamRHS_def (f g : ℝ[X]) (ε r θ : ℝ) :
    thetaReparamRHS f g ε r θ = polarRadialRHS f g ε r θ / polarAngularRHS f g ε r θ := rfl

@[simp]
theorem thetaReparamRHS_apply (f g : ℝ[X]) (ε r θ : ℝ) :
    thetaReparamRHS f g ε r θ = polarRadialRHS f g ε r θ / polarAngularRHS f g ε r θ := rfl

/-- First-order averaging integrand $F(r, \theta) = \sin\theta \cdot A(r, \theta)$. -/
def firstOrderAvgIntegrand (f g : ℝ[X]) (r θ : ℝ) : ℝ :=
  Real.sin θ * polarPerturbation f g r θ

theorem firstOrderAvgIntegrand_def (f g : ℝ[X]) (r θ : ℝ) :
    firstOrderAvgIntegrand f g r θ = Real.sin θ * polarPerturbation f g r θ := rfl

@[simp]
theorem firstOrderAvgIntegrand_apply (f g : ℝ[X]) (r θ : ℝ) :
    firstOrderAvgIntegrand f g r θ = Real.sin θ * polarPerturbation f g r θ := rfl

/-- Second-order Taylor remainder $R(r, \theta, \varepsilon)$ satisfying
$\frac{dr}{d\theta} = \varepsilon F(r, \theta) + \varepsilon^2 R(r, \theta, \varepsilon)$ whenever
$r + \varepsilon \cos\theta \cdot A(r, \theta) \neq 0$. -/
def firstOrderRemainder (f g : ℝ[X]) (ε r θ : ℝ) : ℝ :=
  -(Real.sin θ * Real.cos θ * (polarPerturbation f g r θ) ^ 2) /
    (r + ε * Real.cos θ * polarPerturbation f g r θ)

theorem firstOrderRemainder_def (f g : ℝ[X]) (ε r θ : ℝ) :
    firstOrderRemainder f g ε r θ =
      -(Real.sin θ * Real.cos θ * (polarPerturbation f g r θ) ^ 2) /
        (r + ε * Real.cos θ * polarPerturbation f g r θ) := rfl

@[simp]
theorem firstOrderRemainder_apply (f g : ℝ[X]) (ε r θ : ℝ) :
    firstOrderRemainder f g ε r θ =
      -(Real.sin θ * Real.cos θ * (polarPerturbation f g r θ) ^ 2) /
        (r + ε * Real.cos θ * polarPerturbation f g r θ) := rfl

/-- First constituent integral
$I(f, r) = \int_0^{2\pi} f(r \cos\theta) r \sin^2\theta\,d\theta$. -/
def oddPolarIntegral (f : ℝ[X]) (r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), f.eval (r * Real.cos θ) * r * (Real.sin θ) ^ 2

theorem oddPolarIntegral_def (f : ℝ[X]) (r : ℝ) :
    oddPolarIntegral f r =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f.eval (r * Real.cos θ) * r * (Real.sin θ) ^ 2 := rfl

/-- Second constituent integral
$J(g, r) = \int_0^{\pi} \sin\theta \cdot g(r \cos\theta)\,d\theta$. -/
def evenPolarIntegral (g : ℝ[X]) (r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ * g.eval (r * Real.cos θ)

theorem evenPolarIntegral_def (g : ℝ[X]) (r : ℝ) :
    evenPolarIntegral g r =
      ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ * g.eval (r * Real.cos θ) := rfl

/-- First-order averaged function
$F_0(r) = \frac{1}{2\pi} \int_0^{2\pi} F(r, \theta)\,d\theta$. -/
def averagedFunc (f g : ℝ[X]) (r : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), firstOrderAvgIntegrand f g r θ

theorem averagedFunc_def (f g : ℝ[X]) (r : ℝ) :
    averagedFunc f g r =
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), firstOrderAvgIntegrand f g r θ := rfl

end Papers.arxiv_2307_09599
