module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Cao, Xiao Chen, "Domain Wall Solution
   Arising in Abelian Higgs Model Subject to Born-Infeld Theory of Electrodynamics",
   arXiv:2307.06539 (v1), https://arxiv.org/abs/2307.06539v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.LocalDependence
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Definitions for the Born-Infeld Abelian Higgs Domain-Wall Model

Core definitions, phase-space domains, planar ODE formulation, first-integral potential,
boundary-value solution predicates, and shooting sets for the self-dual domain-wall equation
arising in the two-dimensional Abelian Higgs model coupled to Born-Infeld electrodynamics.

## Main declarations

- `IsAdmissibleBornParam`: admissibility condition $\beta < 4$ for the Born-Infeld parameter.
- `bornInfeldFieldRadical`, `bornInfeldRadical`: square-root arguments
  $1 - \frac{\beta}{4}(s - 1)^2$ and $1 - \frac{\beta}{4}(e^u - 1)^2$.
- `bornInfeldPotential`: self-dual Higgs potential $V(|\phi|^2)$ in equation (1.8).
- `fieldStrength12`, `covDeriv1`, `covDeriv2`, `bornInfeldHamiltonian`: two-dimensional static
  magnetic field strength, gauge-covariant derivatives, and Hamiltonian density (1.2).
- `IsBogomolnyiSystem`, `IsCompressedBogomolnyi`: first-order self-dual Bogomol'nyi equations
  (1.11)-(1.13) and compressed system (1.13)-(1.14).
- `domainWallRHS`, `domainWallPhaseDomain`, `domainWallField`: right-hand side of the
  domain-wall equation (2.1), its open phase-space domain, and its first-order planar vector
  field, together with `locallyLipschitzOn_domainWallField`.
- `domainWallPotential`: first-integral potential $\int_0^u 2 F_\beta(s)\,ds$ for (2.9) and (2.19).
- `IsDomainWallODE`, `IsHiggsToMagneticWall`, `IsMagneticToMagneticWall`: global solution
  predicates for (2.1) with boundary conditions (2.2) and (2.3).
- `shootingNeg`, `shootingZero`, `shootingPos`: shooting sets $\mathcal{B}^-$, $\mathcal{B}^0$,
  and $\mathcal{B}^+$ for the forward initial-value problem (2.5) with $u(0) = -a < 0$,
  $u'(0) = b \ge 0$.

## Source correspondence

- `main.tex` (`arXiv:2307.06539v1`), Sections 1 and 2:
  equations (1.2), (1.8), (1.11)-(1.14), (2.1)-(2.3), (2.5), (2.9), and (2.19).

## Formalization Notes

- In equations (2.4) and (2.5) of `arXiv:2307.06539v1`, the initial value is written as
  $u(0) = a > 0$ rather than $u(0) = -a < 0$; `shootingNeg`, `shootingZero`, and `shootingPos`
  use the mathematically consistent initial state $(-a, b)$ with $a > 0$.
-/

public section

namespace Papers.arxiv_2307_06539

open Set Filter Topology MeasureTheory intervalIntegral
open scoped NNReal

/-! ### 1. Born-Infeld Parameter, Radicals, and 2D Gauge-Field Quantities -/

/-- Admissibility condition $\beta < 4$ ensuring positivity of $1 - \frac{\beta}{4}(e^u - 1)^2$
for all $u \le 0$. -/
def IsAdmissibleBornParam (β : ℝ) : Prop :=
  β < 4

/-- Defining equality for `IsAdmissibleBornParam`. -/
theorem isAdmissibleBornParam_def (β : ℝ) :
    IsAdmissibleBornParam β = (β < 4) := by
  rfl

@[simp, grind =]
theorem isAdmissibleBornParam_iff {β : ℝ} :
    IsAdmissibleBornParam β ↔ β < 4 := by
  rfl

/-- Argument $1 - \frac{\beta}{4}(s - 1)^2$ inside the Born-Infeld square root for
$s = |\phi|^2$. -/
noncomputable def bornInfeldFieldRadical (β s : ℝ) : ℝ :=
  1 - (β / 4) * (s - 1) ^ 2

/-- Defining equality for `bornInfeldFieldRadical`. -/
theorem bornInfeldFieldRadical_def (β s : ℝ) :
    bornInfeldFieldRadical β s = 1 - (β / 4) * (s - 1) ^ 2 := by
  rfl

@[simp]
theorem bornInfeldFieldRadical_apply (β s : ℝ) :
    bornInfeldFieldRadical β s = 1 - (β / 4) * (s - 1) ^ 2 := by
  rfl

/-- Argument $1 - \frac{\beta}{4}(e^u - 1)^2$ inside the Born-Infeld square root in terms of
$u = \ln |\phi|^2$. -/
noncomputable def bornInfeldRadical (β u : ℝ) : ℝ :=
  1 - (β / 4) * (Real.exp u - 1) ^ 2

/-- Defining equality for `bornInfeldRadical`. -/
theorem bornInfeldRadical_def (β u : ℝ) :
    bornInfeldRadical β u = 1 - (β / 4) * (Real.exp u - 1) ^ 2 := by
  rfl

theorem bornInfeldRadical_apply (β u : ℝ) :
    bornInfeldRadical β u = 1 - (β / 4) * (Real.exp u - 1) ^ 2 := by
  rfl

theorem bornInfeldFieldRadical_exp (β u : ℝ) :
    bornInfeldFieldRadical β (Real.exp u) = bornInfeldRadical β u := by
  rfl

@[simp]
theorem bornInfeldRadical_zero (β : ℝ) :
    bornInfeldRadical β 0 = 1 := by
  simp [bornInfeldRadical]

theorem bornInfeldRadical_ge_min {β u : ℝ} (hu : u ≤ 0) :
    min 1 (1 - β / 4) ≤ bornInfeldRadical β u := by
  have hexp_pos : 0 < Real.exp u := Real.exp_pos u
  have hexp_le : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr hu
  have hsq_nonneg : 0 ≤ (Real.exp u - 1) ^ 2 := sq_nonneg _
  have hsq_le : (Real.exp u - 1) ^ 2 ≤ 1 := by nlinarith
  rw [bornInfeldRadical_apply]
  by_cases hβ : 0 ≤ β
  · have h1 : 1 - β / 4 ≤ 1 - (β / 4) * (Real.exp u - 1) ^ 2 := by nlinarith
    exact (min_le_right _ _).trans h1
  · push Not at hβ
    have h1 : 1 ≤ 1 - (β / 4) * (Real.exp u - 1) ^ 2 := by nlinarith
    exact (min_le_left _ _).trans h1

theorem bornInfeldRadical_pos_of_nonpos {β u : ℝ} (hβ : β < 4) (hu : u ≤ 0) :
    0 < bornInfeldRadical β u := by
  have hmin : 0 < min 1 (1 - β / 4) := lt_min zero_lt_one (by linarith)
  exact hmin.trans_le (bornInfeldRadical_ge_min hu)

theorem bornInfeldRadical_le_max {β u : ℝ} (hu : u ≤ 0) :
    bornInfeldRadical β u ≤ max 1 (1 - β / 4) := by
  have hexp_pos : 0 < Real.exp u := Real.exp_pos u
  have hexp_le : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr hu
  have hsq_nonneg : 0 ≤ (Real.exp u - 1) ^ 2 := sq_nonneg _
  have hsq_le : (Real.exp u - 1) ^ 2 ≤ 1 := by nlinarith
  rw [bornInfeldRadical_apply]
  by_cases hβ : 0 ≤ β
  · have h1 : 1 - (β / 4) * (Real.exp u - 1) ^ 2 ≤ 1 := by nlinarith
    exact h1.trans (le_max_left _ _)
  · push Not at hβ
    have h1 : 1 - (β / 4) * (Real.exp u - 1) ^ 2 ≤ 1 - β / 4 := by nlinarith
    exact h1.trans (le_max_right _ _)

/-- Self-dual Higgs potential
$V(s) = \frac{1}{\beta}\left(1 - \sqrt{1 - \frac{\beta}{4}(s-1)^2}\right)$
from equation (1.8) (evaluated at $s = |\phi|^2$). -/
noncomputable def bornInfeldPotential (β s : ℝ) : ℝ :=
  (1 - Real.sqrt (bornInfeldFieldRadical β s)) / β

/-- Defining equality for `bornInfeldPotential`. -/
theorem bornInfeldPotential_def (β s : ℝ) :
    bornInfeldPotential β s = (1 - Real.sqrt (bornInfeldFieldRadical β s)) / β := by
  rfl

theorem bornInfeldPotential_apply (β s : ℝ) :
    bornInfeldPotential β s = (1 - Real.sqrt (bornInfeldFieldRadical β s)) / β := by
  rfl

@[simp]
theorem bornInfeldPotential_one (β : ℝ) :
    bornInfeldPotential β 1 = 0 := by
  simp [bornInfeldPotential]

/-- Two-dimensional static magnetic field strength $F_{12} = \partial_1 A_2 - \partial_2 A_1$. -/
noncomputable def fieldStrength12 (A₁ A₂ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  deriv (fun t ↦ A₂ (t, x.2)) x.1 - deriv (fun t ↦ A₁ (x.1, t)) x.2

/-- Defining equality for `fieldStrength12`. -/
theorem fieldStrength12_def (A₁ A₂ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    fieldStrength12 A₁ A₂ x =
      deriv (fun t ↦ A₂ (t, x.2)) x.1 - deriv (fun t ↦ A₁ (x.1, t)) x.2 := by
  rfl

/-- First gauge-covariant derivative $D_1 \phi = \partial_1 \phi - i A_1 \phi$. -/
noncomputable def covDeriv1 (φ : ℝ × ℝ → ℂ) (A₁ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℂ :=
  deriv (fun t ↦ φ (t, x.2)) x.1 - Complex.I * (A₁ x : ℂ) * φ x

/-- Defining equality for `covDeriv1`. -/
theorem covDeriv1_def (φ : ℝ × ℝ → ℂ) (A₁ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    covDeriv1 φ A₁ x =
      deriv (fun t ↦ φ (t, x.2)) x.1 - Complex.I * (A₁ x : ℂ) * φ x := by
  rfl

/-- Second gauge-covariant derivative $D_2 \phi = \partial_2 \phi - i A_2 \phi$. -/
noncomputable def covDeriv2 (φ : ℝ × ℝ → ℂ) (A₂ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℂ :=
  deriv (fun t ↦ φ (x.1, t)) x.2 - Complex.I * (A₂ x : ℂ) * φ x

/-- Defining equality for `covDeriv2`. -/
theorem covDeriv2_def (φ : ℝ × ℝ → ℂ) (A₂ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    covDeriv2 φ A₂ x =
      deriv (fun t ↦ φ (x.1, t)) x.2 - Complex.I * (A₂ x : ℂ) * φ x := by
  rfl

/-- Static two-dimensional Hamiltonian density $\mathcal{H}$ from equation (1.2). -/
noncomputable def bornInfeldHamiltonian (β : ℝ) (φ : ℝ × ℝ → ℂ) (A₁ A₂ : ℝ × ℝ → ℝ)
    (x : ℝ × ℝ) : ℝ :=
  (Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ x) ^ 2) - 1) / β +
    (1 / 2 : ℝ) * (‖covDeriv1 φ A₁ x‖ ^ 2 + ‖covDeriv2 φ A₂ x‖ ^ 2) +
    bornInfeldPotential β (Complex.normSq (φ x))

/-- Defining equality for `bornInfeldHamiltonian`. -/
theorem bornInfeldHamiltonian_def (β : ℝ) (φ : ℝ × ℝ → ℂ) (A₁ A₂ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    bornInfeldHamiltonian β φ A₁ A₂ x =
      (Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ x) ^ 2) - 1) / β +
        (1 / 2 : ℝ) * (‖covDeriv1 φ A₁ x‖ ^ 2 + ‖covDeriv2 φ A₂ x‖ ^ 2) +
        bornInfeldPotential β (Complex.normSq (φ x)) := by
  rfl

/-- First-order self-dual Bogomol'nyi equations (1.11)-(1.13) with sign `sgn ∈ {1, -1}`. -/
def IsBogomolnyiSystem (β sgn : ℝ) (φ : ℝ × ℝ → ℂ) (A₁ A₂ : ℝ × ℝ → ℝ) : Prop :=
  ∀ x : ℝ × ℝ,
    fieldStrength12 A₁ A₂ x +
      sgn * (1 / 2 : ℝ) * Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ x) ^ 2) *
        (Complex.normSq (φ x) - 1) = 0 ∧
    Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ x) ^ 2) *
      Real.sqrt (bornInfeldFieldRadical β (Complex.normSq (φ x))) - 1 = 0 ∧
    covDeriv1 φ A₁ x + sgn * Complex.I * covDeriv2 φ A₂ x = 0

/-- Defining equality for `IsBogomolnyiSystem`. -/
theorem isBogomolnyiSystem_def (β sgn : ℝ) (φ : ℝ × ℝ → ℂ) (A₁ A₂ : ℝ × ℝ → ℝ) :
    IsBogomolnyiSystem β sgn φ A₁ A₂ =
      (∀ x : ℝ × ℝ,
        fieldStrength12 A₁ A₂ x +
          sgn * (1 / 2 : ℝ) * Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ x) ^ 2) *
            (Complex.normSq (φ x) - 1) = 0 ∧
        Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ x) ^ 2) *
          Real.sqrt (bornInfeldFieldRadical β (Complex.normSq (φ x))) - 1 = 0 ∧
        covDeriv1 φ A₁ x + sgn * Complex.I * covDeriv2 φ A₂ x = 0) := by
  rfl

/-- Compressed first-order Bogomol'nyi equations (1.13)-(1.14) with sign `sgn ∈ {1, -1}`. -/
def IsCompressedBogomolnyi (β sgn : ℝ) (φ : ℝ × ℝ → ℂ) (A₁ A₂ : ℝ × ℝ → ℝ) : Prop :=
  ∀ x : ℝ × ℝ,
    0 < bornInfeldFieldRadical β (Complex.normSq (φ x)) ∧
    fieldStrength12 A₁ A₂ x =
      sgn * ((1 - Complex.normSq (φ x)) /
        (2 * Real.sqrt (bornInfeldFieldRadical β (Complex.normSq (φ x))))) ∧
    covDeriv1 φ A₁ x + sgn * Complex.I * covDeriv2 φ A₂ x = 0

/-- Defining equality for `IsCompressedBogomolnyi`. -/
theorem isCompressedBogomolnyi_def (β sgn : ℝ) (φ : ℝ × ℝ → ℂ) (A₁ A₂ : ℝ × ℝ → ℝ) :
    IsCompressedBogomolnyi β sgn φ A₁ A₂ =
      (∀ x : ℝ × ℝ,
        0 < bornInfeldFieldRadical β (Complex.normSq (φ x)) ∧
        fieldStrength12 A₁ A₂ x =
          sgn * ((1 - Complex.normSq (φ x)) /
            (2 * Real.sqrt (bornInfeldFieldRadical β (Complex.normSq (φ x))))) ∧
        covDeriv1 φ A₁ x + sgn * Complex.I * covDeriv2 φ A₂ x = 0) := by
  rfl

/-! ### 2. Domain-Wall ODE, Phase Space, and First-Integral Potential -/

/-- Right-hand side $F_\beta(u) = \frac{e^u - 1}{\sqrt{1 - \frac{\beta}{4}(e^u - 1)^2}}$ of the
self-dual domain-wall equation (2.1). -/
noncomputable def domainWallRHS (β u : ℝ) : ℝ :=
  (Real.exp u - 1) / Real.sqrt (bornInfeldRadical β u)

/-- Defining equality for `domainWallRHS`. -/
theorem domainWallRHS_def (β u : ℝ) :
    domainWallRHS β u = (Real.exp u - 1) / Real.sqrt (bornInfeldRadical β u) := by
  rfl

theorem domainWallRHS_apply (β u : ℝ) :
    domainWallRHS β u = (Real.exp u - 1) / Real.sqrt (bornInfeldRadical β u) := by
  rfl

@[simp]
theorem domainWallRHS_zero (β : ℝ) :
    domainWallRHS β 0 = 0 := by
  simp [domainWallRHS]

theorem domainWallRHS_neg {β u : ℝ} (hβ : β < 4) (hu : u < 0) :
    domainWallRHS β u < 0 := by
  rw [domainWallRHS_apply]
  exact div_neg_of_neg_of_pos (sub_neg.mpr (Real.exp_lt_one_iff.mpr hu))
    (Real.sqrt_pos.mpr (bornInfeldRadical_pos_of_nonpos hβ hu.le))

theorem domainWallRHS_pos {β u : ℝ} (hr : 0 < bornInfeldRadical β u) (hu : 0 < u) :
    0 < domainWallRHS β u := by
  rw [domainWallRHS_apply]
  exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)) (Real.sqrt_pos.mpr hr)

theorem domainWallRHS_eq_zero_iff {β u : ℝ} (hr : 0 < bornInfeldRadical β u) :
    domainWallRHS β u = 0 ↔ u = 0 := by
  rw [domainWallRHS_apply, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · have hexp : Real.exp u = Real.exp 0 := by simpa using sub_eq_zero.mp h
      exact Real.exp_injective hexp
    · linarith [Real.sqrt_pos.mpr hr]
  · rintro rfl
    simp

/-- Open phase-space domain
$\Omega_\beta = \{(u, w) \in \mathbb{R}^2 : 1 - \frac{\beta}{4}(e^u - 1)^2 > 0\}$
on which the planar ODE system $(u', w') = (w, F_\beta(u))$ is smooth. -/
def domainWallPhaseDomain (β : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < bornInfeldRadical β p.1}

/-- Defining equality for `domainWallPhaseDomain`. -/
theorem domainWallPhaseDomain_def (β : ℝ) :
    domainWallPhaseDomain β = {p : ℝ × ℝ | 0 < bornInfeldRadical β p.1} := by
  rfl

@[simp, grind =]
theorem mem_domainWallPhaseDomain_iff {β : ℝ} {p : ℝ × ℝ} :
    p ∈ domainWallPhaseDomain β ↔ 0 < bornInfeldRadical β p.1 := by
  rfl

theorem isOpen_domainWallPhaseDomain (β : ℝ) :
    IsOpen (domainWallPhaseDomain β) := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ bornInfeldRadical β p.1) := by
    unfold bornInfeldRadical
    fun_prop
  exact isOpen_lt continuous_const hcont

theorem mem_domainWallPhaseDomain_of_nonpos {β u : ℝ} (hβ : β < 4) (hu : u ≤ 0) (w : ℝ) :
    (u, w) ∈ domainWallPhaseDomain β :=
  bornInfeldRadical_pos_of_nonpos hβ hu

/-- First-order planar vector field $v_\beta(u, w) = (w, F_\beta(u))$ associated with (2.1). -/
noncomputable def domainWallField (β : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, domainWallRHS β p.1)

/-- Defining equality for `domainWallField`. -/
theorem domainWallField_def (β : ℝ) (p : ℝ × ℝ) :
    domainWallField β p = (p.2, domainWallRHS β p.1) := by
  rfl

@[simp]
theorem domainWallField_apply (β : ℝ) (p : ℝ × ℝ) :
    domainWallField β p = (p.2, domainWallRHS β p.1) := by
  rfl

theorem hasDerivAt_domainWallRHS {β u : ℝ} (hr : 0 < bornInfeldRadical β u) :
    HasDerivAt (domainWallRHS β)
      (Real.exp u / (bornInfeldRadical β u * Real.sqrt (bornInfeldRadical β u))) u := by
  have hsub : HasDerivAt (fun s ↦ Real.exp s - 1) (Real.exp u) u :=
    (Real.hasDerivAt_exp u).sub_const 1
  have hsq_deriv : HasDerivAt (fun s ↦ (Real.exp s - 1) ^ 2)
      (2 * (Real.exp u - 1) * Real.exp u) u := by
    have hmul := hsub.mul hsub
    have hfn : (fun s ↦ (Real.exp s - 1) ^ 2) =
        ((fun s ↦ Real.exp s - 1) * (fun s ↦ Real.exp s - 1)) := by
      ext s
      simp [sq]
    rw [hfn]
    refine hmul.congr_deriv ?_
    ring
  have hrad : HasDerivAt (bornInfeldRadical β)
      (-(β / 2) * (Real.exp u - 1) * Real.exp u) u := by
    have h1 := (hsq_deriv.const_mul (β / 4)).const_sub 1
    have hfn : bornInfeldRadical β = (fun s ↦ 1 - (β / 4) * (Real.exp s - 1) ^ 2) := rfl
    rw [hfn]
    refine h1.congr_deriv ?_
    ring
  have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (bornInfeldRadical β s))
      ((-(β / 2) * (Real.exp u - 1) * Real.exp u) / (2 * Real.sqrt (bornInfeldRadical β u))) u :=
    hrad.sqrt hr.ne'
  have hdiv : HasDerivAt (domainWallRHS β)
      ((Real.exp u * Real.sqrt (bornInfeldRadical β u) -
        (Real.exp u - 1) * ((-(β / 2) * (Real.exp u - 1) * Real.exp u) /
          (2 * Real.sqrt (bornInfeldRadical β u)))) /
        (Real.sqrt (bornInfeldRadical β u)) ^ 2) u :=
    hsub.div hsqrt (Real.sqrt_pos.mpr hr).ne'
  refine hdiv.congr_deriv ?_
  set R := bornInfeldRadical β u with hR_def
  set S := Real.sqrt R
  have hS_sq : S ^ 2 = R := Real.sq_sqrt hr.le
  have hS_ne : S ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hR_ne : R ≠ 0 := hr.ne'
  have hR_val : R = 1 - (β / 4) * (Real.exp u - 1) ^ 2 := rfl
  apply eq_of_sub_eq_zero
  have hcalc :
      (Real.exp u * S - (Real.exp u - 1) * (-(β / 2) * (Real.exp u - 1) * Real.exp u / (2 * S))) /
          S ^ 2 - Real.exp u / (R * S) =
        Real.exp u * (R - (1 - (β / 4) * (Real.exp u - 1) ^ 2)) / (R * S) := by
    rw [hS_sq]
    field_simp [hS_ne, hR_ne]
    rw [hS_sq]
    ring
  rw [hcalc, hR_val, sub_self, mul_zero, zero_div]

theorem locallyLipschitzOn_domainWallField (β : ℝ) :
    LocallyLipschitzOn (domainWallPhaseDomain β) (domainWallField β) := by
  have hopen : IsOpen {u : ℝ | 0 < bornInfeldRadical β u} := by
    refine isOpen_lt continuous_const ?_
    unfold bornInfeldRadical
    fun_prop
  have hrad_cont : Continuous (bornInfeldRadical β) := by
    unfold bornInfeldRadical
    fun_prop
  have hlip1 : LocallyLipschitzOn {u : ℝ | 0 < bornInfeldRadical β u} (domainWallRHS β) := by
    intro u₀ hu₀
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen u₀ hu₀
    have hsub_icc : Icc (u₀ - ε / 2) (u₀ + ε / 2) ⊆ {u : ℝ | 0 < bornInfeldRadical β u} := by
      intro u hu
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hderiv_cont : ContinuousOn (fun u ↦ ‖deriv (domainWallRHS β) u‖₊)
        (Icc (u₀ - ε / 2) (u₀ + ε / 2)) := by
      have heq : EqOn (fun u ↦ ‖deriv (domainWallRHS β) u‖₊)
          (fun u ↦ ‖Real.exp u / (bornInfeldRadical β u * Real.sqrt (bornInfeldRadical β u))‖₊)
          (Icc (u₀ - ε / 2) (u₀ + ε / 2)) := fun u hu ↦
        congrArg nnNorm (hasDerivAt_domainWallRHS (hsub_icc hu)).deriv
      refine ContinuousOn.congr ?_ heq
      refine ContinuousOn.nnNorm ?_
      refine Real.continuous_exp.continuousOn.div ?_ ?_
      · exact (hrad_cont.mul (Real.continuous_sqrt.comp hrad_cont)).continuousOn
      · intro u hu
        have hru := hsub_icc hu
        exact mul_ne_zero hru.ne' (Real.sqrt_pos.mpr hru).ne'
    have hne : (Icc (u₀ - ε / 2) (u₀ + ε / 2)).Nonempty := ⟨u₀, by linarith, by linarith⟩
    obtain ⟨u_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hderiv_cont
    let K : ℝ≥0 := ‖deriv (domainWallRHS β) u_max‖₊
    have hK_lip : LipschitzOnWith K (domainWallRHS β) (Icc (u₀ - ε / 2) (u₀ + ε / 2)) :=
      Convex.lipschitzOnWith_of_nnNorm_deriv_le
        (fun u hu ↦ (hasDerivAt_domainWallRHS (hsub_icc hu)).differentiableAt)
        (fun u hu ↦ hmax hu)
        (convex_Icc _ _)
    refine ⟨K, Icc (u₀ - ε / 2) (u₀ + ε / 2) ∩ {u : ℝ | 0 < bornInfeldRadical β u}, ?_,
      hK_lip.mono inter_subset_left⟩
    exact Filter.inter_mem_inf (Icc_mem_nhds (by linarith) (by linarith))
      (Filter.mem_principal_self _)
  intro p hp
  obtain ⟨K, t, ht, hKt⟩ := hlip1 hp
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at ht
  obtain ⟨V, hV, hVt⟩ := ht
  refine ⟨max 1 K, (Prod.fst ⁻¹' V) ∩ domainWallPhaseDomain β, ?_, ?_⟩
  · exact Filter.inter_mem_inf (continuous_fst.continuousAt.preimage_mem_nhds hV)
      (Filter.mem_principal_self _)
  · rw [lipschitzOnWith_iff_dist_le_mul]
    intro a ha b hb
    have h1 := lipschitzOnWith_iff_dist_le_mul.mp hKt a.1 (hVt ⟨ha.1, ha.2⟩) b.1 (hVt ⟨hb.1, hb.2⟩)
    have hfst : dist a.1 b.1 ≤ dist a b := by
      rw [Prod.dist_eq]
      exact le_max_left _ _
    have hsnd : dist a.2 b.2 ≤ dist a b := by
      rw [Prod.dist_eq]
      exact le_max_right _ _
    rw [Prod.dist_eq, max_le_iff]
    refine ⟨?_, ?_⟩
    · calc dist (domainWallField β a).1 (domainWallField β b).1
        _ = dist a.2 b.2 := rfl
        _ ≤ dist a b := hsnd
        _ ≤ ((max 1 K : ℝ≥0) : ℝ) * dist a b :=
            le_mul_of_one_le_left dist_nonneg (by exact_mod_cast le_max_left 1 K)
    · calc dist (domainWallField β a).2 (domainWallField β b).2
        _ = dist (domainWallRHS β a.1) (domainWallRHS β b.1) := rfl
        _ ≤ (K : ℝ) * dist a.1 b.1 := h1
        _ ≤ ((max 1 K : ℝ≥0) : ℝ) * dist a b := by
            have hK_le : (K : ℝ) ≤ (max 1 K : ℝ≥0) := by exact_mod_cast le_max_right 1 K
            exact mul_le_mul hK_le hfst dist_nonneg (NNReal.coe_nonneg _)

/-- First-integral potential $W_\beta(u) = \int_0^u 2 F_\beta(s)\,ds$ appearing in the energy
identities (2.9) and (2.19). -/
noncomputable def domainWallPotential (β u : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..u, 2 * domainWallRHS β s

/-- Defining equality for `domainWallPotential`. -/
theorem domainWallPotential_def (β u : ℝ) :
    domainWallPotential β u = ∫ s in (0 : ℝ)..u, 2 * domainWallRHS β s := by
  rfl

@[simp]
theorem domainWallPotential_zero (β : ℝ) :
    domainWallPotential β 0 = 0 := by
  simp [domainWallPotential]

theorem hasDerivAt_domainWallPotential {β u : ℝ} (hβ : β < 4) (hu : u ≤ 0) :
    HasDerivAt (domainWallPotential β) (2 * domainWallRHS β u) u := by
  have hε : ∃ δ > (0 : ℝ), ∀ s < δ, 0 < bornInfeldRadical β s := by
    by_cases hβ0 : β ≤ 0
    · refine ⟨1, zero_lt_one, fun s _ ↦ ?_⟩
      rw [bornInfeldRadical_apply]
      have hsq : 0 ≤ (Real.exp s - 1) ^ 2 := sq_nonneg _
      nlinarith
    · push Not at hβ0
      let r := Real.log (1 + 2 / Real.sqrt β)
      have hr_pos : 0 < r :=
        Real.log_pos (by linarith [div_pos zero_lt_two (Real.sqrt_pos.mpr hβ0)])
      refine ⟨r, hr_pos, fun s hs ↦ ?_⟩
      by_cases hs0 : s ≤ 0
      · exact bornInfeldRadical_pos_of_nonpos hβ hs0
      · push Not at hs0
        have hexp_gt : 1 < Real.exp s := Real.one_lt_exp_iff.mpr hs0
        have hexp_lt : Real.exp s < 1 + 2 / Real.sqrt β := by
          have h1 := Real.exp_lt_exp.mpr hs
          rwa [Real.exp_log (by positivity)] at h1
        have hsub_lt : Real.exp s - 1 < 2 / Real.sqrt β := by linarith
        have hsub_pos : 0 < Real.exp s - 1 := by linarith
        have hsq_lt : (Real.exp s - 1) ^ 2 < 4 / β := by
          calc (Real.exp s - 1) ^ 2
            _ < (2 / Real.sqrt β) ^ 2 := sq_lt_sq' (by linarith) hsub_lt
            _ = 4 / β := by
                rw [div_pow, Real.sq_sqrt hβ0.le]
                norm_num
        rw [bornInfeldRadical_apply]
        have hmul : (β / 4) * (Real.exp s - 1) ^ 2 < (β / 4) * (4 / β) :=
          mul_lt_mul_of_pos_left hsq_lt (by linarith)
        have hcancel : (β / 4) * (4 / β) = 1 := by field_simp [hβ0.ne']
        linarith
  obtain ⟨δ, hδ, hrad_δ⟩ := hε
  have hcont_iio : ContinuousOn (fun s ↦ 2 * domainWallRHS β s) (Iio δ) := by
    refine ContinuousOn.mul continuousOn_const ?_
    unfold domainWallRHS
    refine ContinuousOn.div (Real.continuous_exp.sub continuous_const).continuousOn ?_ ?_
    · refine Real.continuous_sqrt.comp_continuousOn ?_
      unfold bornInfeldRadical
      fun_prop
    · intro s hs
      exact (Real.sqrt_pos.mpr (hrad_δ s hs)).ne'
  have hu_lt : u < δ := hu.trans_lt hδ
  have hcont_uicc : ContinuousOn (fun s ↦ 2 * domainWallRHS β s) (uIcc 0 u) := by
    refine hcont_iio.mono (fun s hs ↦ ?_)
    rw [uIcc_of_ge hu] at hs
    exact hs.2.trans_lt hδ
  exact intervalIntegral.integral_hasDerivAt_right hcont_uicc.intervalIntegrable
    (hcont_iio.stronglyMeasurableAtFilter isOpen_Iio u hu_lt)
    (hcont_iio.continuousAt (Iio_mem_nhds hu_lt))

/-! ### 3. Boundary-Value Problem Predicates and Shooting Sets -/

/-- A function $u : \mathbb{R} \to \mathbb{R}$ is a global $C^2$ solution of the self-dual
domain-wall equation (2.1) on $(-\infty, \infty)$. -/
def IsDomainWallODE (β : ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ x : ℝ,
    0 < bornInfeldRadical β (u x) ∧
    HasDerivAt u (deriv u x) x ∧
    HasDerivAt (deriv u) (domainWallRHS β (u x)) x

/-- Defining equality for `IsDomainWallODE`. -/
theorem isDomainWallODE_def (β : ℝ) (u : ℝ → ℝ) :
    IsDomainWallODE β u =
      (∀ x : ℝ,
        0 < bornInfeldRadical β (u x) ∧
        HasDerivAt u (deriv u x) x ∧
        HasDerivAt (deriv u) (domainWallRHS β (u x)) x) := by
  rfl

theorem isDomainWallODE_iff_isGlobalODESol (β : ℝ) (u : ℝ → ℝ) :
    IsDomainWallODE β u ↔
      ODE.IsGlobalODESol (domainWallField β) (domainWallPhaseDomain β)
        (u 0, deriv u 0) (fun x ↦ (u x, deriv u x)) := by
  rw [isDomainWallODE_def, ODE.isGlobalODESol_iff]
  simp only [true_and, mem_domainWallPhaseDomain_iff, domainWallField_apply]
  constructor
  · intro h
    refine ⟨fun x ↦ (h x).1, fun x ↦ ?_⟩
    exact ((h x).2.1).prodMk ((h x).2.2)
  · rintro ⟨hmem, hderiv⟩ x
    refine ⟨hmem x, ?_, ?_⟩
    · simpa using (hderiv x).hasFDerivAt.fst.hasDerivAt
    · simpa using (hderiv x).hasFDerivAt.snd.hasDerivAt

/-- Global solution of (2.1) satisfying the Higgs-to-magnetic phase-transition boundary
conditions (2.2): $u(-\infty) = 0$ and $u(+\infty) = -\infty$. -/
def IsHiggsToMagneticWall (β : ℝ) (u : ℝ → ℝ) : Prop :=
  IsDomainWallODE β u ∧ Tendsto u atBot (𝓝 0) ∧ Tendsto u atTop atBot

/-- Defining equality for `IsHiggsToMagneticWall`. -/
theorem isHiggsToMagneticWall_def (β : ℝ) (u : ℝ → ℝ) :
    IsHiggsToMagneticWall β u =
      (IsDomainWallODE β u ∧ Tendsto u atBot (𝓝 0) ∧ Tendsto u atTop atBot) := by
  rfl

/-- Global solution of (2.1) satisfying the magnetic-to-magnetic phase-transition boundary
conditions (2.3): $u(-\infty) = -\infty$ and $u(+\infty) = -\infty$. -/
def IsMagneticToMagneticWall (β : ℝ) (u : ℝ → ℝ) : Prop :=
  IsDomainWallODE β u ∧ Tendsto u atBot atBot ∧ Tendsto u atTop atBot

/-- Defining equality for `IsMagneticToMagneticWall`. -/
theorem isMagneticToMagneticWall_def (β : ℝ) (u : ℝ → ℝ) :
    IsMagneticToMagneticWall β u =
      (IsDomainWallODE β u ∧ Tendsto u atBot atBot ∧ Tendsto u atTop atBot) := by
  rfl

/-- Shooting set $\mathcal{B}^-$ of initial slopes $b \ge 0$ for (2.5) ($u(0) = -a$, $u'(0) = b$)
whose forward trajectory attains $u'(t) < 0$ at some $t \ge 0$. -/
def shootingNeg (β a : ℝ) : Set ℝ :=
  {b : ℝ | 0 ≤ b ∧ ∃ T ≥ (0 : ℝ), ∃ x : ℝ → ℝ × ℝ,
    ODE.IsLocalForwardODESol (domainWallField β) (domainWallPhaseDomain β) (-a, b) T x ∧
    ∃ t ∈ Icc 0 T, (x t).2 < 0}

/-- Defining equality for `shootingNeg`. -/
theorem shootingNeg_def (β a : ℝ) :
    shootingNeg β a =
      {b : ℝ | 0 ≤ b ∧ ∃ T ≥ (0 : ℝ), ∃ x : ℝ → ℝ × ℝ,
        ODE.IsLocalForwardODESol (domainWallField β) (domainWallPhaseDomain β) (-a, b) T x ∧
        ∃ t ∈ Icc 0 T, (x t).2 < 0} := by
  rfl

/-- Shooting set $\mathcal{B}^0$ of initial slopes $b \ge 0$ for (2.5) ($u(0) = -a$, $u'(0) = b$)
yielding a global forward solution with $u'(t) > 0$ and $u(t) < 0$ for all $t \ge 0$. -/
def shootingZero (β a : ℝ) : Set ℝ :=
  {b : ℝ | 0 ≤ b ∧ ∃ x : ℝ → ℝ × ℝ,
    ODE.IsGlobalForwardODESol (domainWallField β) (domainWallPhaseDomain β) (-a, b) x ∧
    ∀ t ≥ (0 : ℝ), 0 < (x t).2 ∧ (x t).1 < 0}

/-- Defining equality for `shootingZero`. -/
theorem shootingZero_def (β a : ℝ) :
    shootingZero β a =
      {b : ℝ | 0 ≤ b ∧ ∃ x : ℝ → ℝ × ℝ,
        ODE.IsGlobalForwardODESol (domainWallField β) (domainWallPhaseDomain β) (-a, b) x ∧
        ∀ t ≥ (0 : ℝ), 0 < (x t).2 ∧ (x t).1 < 0} := by
  rfl

/-- Shooting set $\mathcal{B}^+$ of initial slopes $b \ge 0$ for (2.5) ($u(0) = -a$, $u'(0) = b$)
whose forward trajectory maintains $u'(t) > 0$ up to a time where $u(t) > 0$. -/
def shootingPos (β a : ℝ) : Set ℝ :=
  {b : ℝ | 0 ≤ b ∧ ∃ T ≥ (0 : ℝ), ∃ x : ℝ → ℝ × ℝ,
    ODE.IsLocalForwardODESol (domainWallField β) (domainWallPhaseDomain β) (-a, b) T x ∧
    (∀ t ∈ Icc 0 T, 0 < (x t).2) ∧ ∃ t ∈ Icc 0 T, 0 < (x t).1}

/-- Defining equality for `shootingPos`. -/
theorem shootingPos_def (β a : ℝ) :
    shootingPos β a =
      {b : ℝ | 0 ≤ b ∧ ∃ T ≥ (0 : ℝ), ∃ x : ℝ → ℝ × ℝ,
        ODE.IsLocalForwardODESol (domainWallField β) (domainWallPhaseDomain β) (-a, b) T x ∧
        (∀ t ∈ Icc 0 T, 0 < (x t).2) ∧ ∃ t ∈ Icc 0 T, 0 < (x t).1} := by
  rfl

end Papers.arxiv_2307_06539
