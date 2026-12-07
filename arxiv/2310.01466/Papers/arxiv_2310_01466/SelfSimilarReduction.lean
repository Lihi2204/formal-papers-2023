module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. F. Barna, L. Matyas, "Analytic solutions
   for irregular diffusion equations with concentration dependent diffusion coefficients",
   arXiv:2310.01466 (v2), https://arxiv.org/abs/2310.01466v2. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Self-Similar Reduction and Constant-Diffusivity Solutions for Nonlinear Diffusion

Formalizes the governing linear and power-law concentration-dependent diffusion PDEs, the
self-similar reduction to an ordinary differential equation, and the explicit family of
even and odd Gaussian–Hermite solutions in the constant-diffusivity (`n = 0`) regime from
Sections 1, 2.1, and 2.2 of Barna and Mátyás (`arXiv:2310.01466v2`).

## Main declarations

- **Governing PDEs and self-similar ODE**:
  - `IsLinearDiffusionSol`: pointwise classical solution predicate for
    $\partial_t C(x,t) = D \, \partial_{xx} C(x,t)$ (Eq. (1)).
  - `IsPowerLawDiffusionSol`: pointwise classical solution predicate for
    $\rho c_p \, \partial_t C(x,t) = \partial_x (a \, C(x,t)^n \, \partial_x C(x,t))$
    (Eqs. (2)–(5), (7)).
  - `isPowerLawDiffusionSol_iff_expanded`: expanded product-rule form
    $\rho c_p \, \partial_t C = a (n C^{n-1} C_x^2 + C^n C_{xx})$.
  - `IsSelfSimilarPowerLawODE`: pointwise reduced ODE predicate (Eq. (11)).
  - `selfSimilarAnsatz`, `isPowerLawDiffusionSol_selfSimilarAnsatz_iff`: equivalence between
    the power-law diffusion PDE and `IsSelfSimilarPowerLawODE` under the scaling balance
    $\alpha = (1 - 2\beta)/n$ (Eqs. (6)–(11)).
- **Constant-diffusivity (`n = 0`) explicit solutions (Subsection 2.2, Eqs. (12)–(14))**:
  - `gaussianDiffusionSol`, `isLinearDiffusionSol_gaussianDiffusionSol`.
  - `evenHermiteDiffusionSol`, `evenHermiteDiffusionSol_eq_neg_two_mul_deriv2_gaussian`,
    `isLinearDiffusionSol_evenHermiteDiffusionSol`.
  - `oddHermiteDiffusionSol`, `oddHermiteDiffusionSol_eq_neg_two_thirds_mul_deriv_evenHermite`,
    `isLinearDiffusionSol_oddHermiteDiffusionSol`.

## Source correspondence

* `non-linear-diffusion-5h.tex`, Section 1 (lines 55–126), Section 2 (lines 128–262),
  Subsection 2.1 (lines 264–310), and Subsection 2.2 (lines 314–335).

## Formalization Notes

* None in this module; see `README.md#formalization-notes` for discrepancies in
  Subsections 2.3 and 2.4.
-/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_2310_01466

/-! ### Governing diffusion PDEs and self-similar ODE -/

/-- Pointwise classical solution predicate for the 1D linear diffusion equation
$\partial_t C(x,t) = D \, \partial_{xx} C(x,t)$. -/
def IsLinearDiffusionSol (D : ℝ) (C : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  deriv (fun τ ↦ C x τ) t = D * deriv (deriv (fun ξ ↦ C ξ t)) x

/-- Unfolding lemma for `IsLinearDiffusionSol`. -/
@[simp]
theorem isLinearDiffusionSol_iff (D : ℝ) (C : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsLinearDiffusionSol D C x t ↔
      deriv (fun τ ↦ C x τ) t = D * deriv (deriv (fun ξ ↦ C ξ t)) x := by
  rfl

/-- Pointwise classical solution predicate for the 1D power-law concentration-dependent
diffusion equation
$\rho c_p \, \partial_t C(x,t) = \partial_x (a \, C(x,t)^n \, \partial_x C(x,t))$. -/
def IsPowerLawDiffusionSol (ρ cp a n : ℝ) (C : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  ρ * cp * deriv (fun τ ↦ C x τ) t =
    deriv (fun ξ ↦ a * (C ξ t) ^ n * deriv (fun y ↦ C y t) ξ) x

/-- Unfolding lemma for `IsPowerLawDiffusionSol`. -/
@[simp]
theorem isPowerLawDiffusionSol_iff (ρ cp a n : ℝ) (C : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsPowerLawDiffusionSol ρ cp a n C x t ↔
      ρ * cp * deriv (fun τ ↦ C x τ) t =
        deriv (fun ξ ↦ a * (C ξ t) ^ n * deriv (fun y ↦ C y t) ξ) x := by
  rfl

/-- Expanded product-rule form of the power-law diffusion equation:
for positive smooth concentrations,
$\partial_x (a C^n C_x) = a (n C^{n-1} C_x^2 + C^n C_{xx})$. -/
theorem isPowerLawDiffusionSol_iff_expanded {ρ cp a n x t : ℝ} {C : ℝ → ℝ → ℝ}
    (hC_pos : 0 < C x t)
    (hC_diff : ∀ᶠ ξ in 𝓝 x, DifferentiableAt ℝ (fun y ↦ C y t) ξ)
    (hCx_diff : DifferentiableAt ℝ (deriv (fun y ↦ C y t)) x) :
    IsPowerLawDiffusionSol ρ cp a n C x t ↔
      ρ * cp * deriv (fun τ ↦ C x τ) t =
        a * (n * (C x t) ^ (n - 1) * (deriv (fun ξ ↦ C ξ t) x) ^ 2 +
          (C x t) ^ n * deriv (deriv (fun ξ ↦ C ξ t)) x) := by
  have hC_at : DifferentiableAt ℝ (fun y ↦ C y t) x := hC_diff.self_of_nhds
  have hpow : HasDerivAt (fun ξ ↦ (C ξ t) ^ n)
      (n * (C x t) ^ (n - 1) * deriv (fun ξ ↦ C ξ t) x) x := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      HasDerivAt.rpow_const (p := n) hC_at.hasDerivAt (Or.inl hC_pos.ne')
  have hprod : HasDerivAt (fun ξ ↦ a * (C ξ t) ^ n * deriv (fun y ↦ C y t) ξ)
      (a * (n * (C x t) ^ (n - 1) * deriv (fun ξ ↦ C ξ t) x) * deriv (fun y ↦ C y t) x +
        a * (C x t) ^ n * deriv (deriv (fun y ↦ C y t)) x) x :=
    ((hpow.const_mul a).mul hCx_diff.hasDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  rw [isPowerLawDiffusionSol_iff, hprod.deriv]
  have halg : a * (n * (C x t) ^ (n - 1) * deriv (fun ξ ↦ C ξ t) x) * deriv (fun y ↦ C y t) x +
      a * (C x t) ^ n * deriv (deriv (fun y ↦ C y t)) x =
      a * (n * (C x t) ^ (n - 1) * (deriv (fun ξ ↦ C ξ t) x) ^ 2 +
        (C x t) ^ n * deriv (deriv (fun ξ ↦ C ξ t)) x) := by ring
  rw [halg]

/-- Pointwise reduced ordinary differential equation for the self-similar Ansatz:
$\rho c_p \left(-\frac{1-2\beta}{n} f(\eta) - \beta \eta f'(\eta)\right)
  = n f(\eta)^{n-1} f'(\eta)^2 + f(\eta)^n f''(\eta)$. -/
def IsSelfSimilarPowerLawODE (ρ cp β n : ℝ) (f : ℝ → ℝ) (η : ℝ) : Prop :=
  ρ * cp * (-((1 - 2 * β) / n) * f η - β * η * deriv f η) =
    n * (f η) ^ (n - 1) * (deriv f η) ^ 2 + (f η) ^ n * deriv (deriv f) η

/-- Unfolding lemma for `IsSelfSimilarPowerLawODE`. -/
@[simp]
theorem isSelfSimilarPowerLawODE_iff (ρ cp β n : ℝ) (f : ℝ → ℝ) (η : ℝ) :
    IsSelfSimilarPowerLawODE ρ cp β n f η ↔
      ρ * cp * (-((1 - 2 * β) / n) * f η - β * η * deriv f η) =
        n * (f η) ^ (n - 1) * (deriv f η) ^ 2 + (f η) ^ n * deriv (deriv f) η := by
  rfl

/-! ### Self-similar Ansatz and reduction theorem (Section 2.1) -/

/-- Self-similar Ansatz $C(x,t) = t^{-\alpha} f(x t^{-\beta})$. -/
noncomputable def selfSimilarAnsatz (α β : ℝ) (f : ℝ → ℝ) (x t : ℝ) : ℝ :=
  t ^ (-α) * f (x * t ^ (-β))

/-- Definitional equation for `selfSimilarAnsatz`. -/
theorem selfSimilarAnsatz_def (α β : ℝ) :
    selfSimilarAnsatz α β = fun f x t ↦ t ^ (-α) * f (x * t ^ (-β)) := by
  rfl

/-- Pointwise evaluation of `selfSimilarAnsatz`. -/
@[simp]
theorem selfSimilarAnsatz_apply (α β : ℝ) (f : ℝ → ℝ) (x t : ℝ) :
    selfSimilarAnsatz α β f x t = t ^ (-α) * f (x * t ^ (-β)) := by
  rfl

/-- Time derivative of the self-similar Ansatz at `t > 0`. -/
theorem hasDerivAt_selfSimilarAnsatz_time {α β x t : ℝ} {f : ℝ → ℝ} (ht : 0 < t)
    (hf : DifferentiableAt ℝ f (x * t ^ (-β))) :
    HasDerivAt (fun τ ↦ selfSimilarAnsatz α β f x τ)
      (t ^ (-α - 1) * (-α * f (x * t ^ (-β)) -
        β * (x * t ^ (-β)) * deriv f (x * t ^ (-β)))) t := by
  have ht0 : t ≠ 0 := ht.ne'
  have h1 : HasDerivAt (fun τ : ℝ ↦ τ ^ (-α)) (-α * t ^ (-α - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht0)
  have h2 : HasDerivAt (fun τ : ℝ ↦ x * τ ^ (-β)) (x * (-β * t ^ (-β - 1))) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ht0)).const_mul x
  have h3 : HasDerivAt (fun τ : ℝ ↦ f (x * τ ^ (-β)))
      (deriv f (x * t ^ (-β)) * (x * (-β * t ^ (-β - 1)))) t :=
    hf.hasDerivAt.comp t h2
  have h4 := (h1.mul h3).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hrpow1 : t ^ (-α) * t ^ (-β - 1) = t ^ (-α - 1) * t ^ (-β) := by
    rw [← Real.rpow_add ht, ← Real.rpow_add ht]
    congr 1
    ring
  refine h4.congr_deriv ?_
  calc
    -α * t ^ (-α - 1) * f (x * t ^ (-β)) +
        t ^ (-α) * (deriv f (x * t ^ (-β)) * (x * (-β * t ^ (-β - 1))))
      = -α * t ^ (-α - 1) * f (x * t ^ (-β)) -
          β * x * deriv f (x * t ^ (-β)) * (t ^ (-α) * t ^ (-β - 1)) := by ring
    _ = -α * t ^ (-α - 1) * f (x * t ^ (-β)) -
          β * x * deriv f (x * t ^ (-β)) * (t ^ (-α - 1) * t ^ (-β)) := by rw [hrpow1]
    _ = t ^ (-α - 1) * (-α * f (x * t ^ (-β)) -
          β * (x * t ^ (-β)) * deriv f (x * t ^ (-β))) := by ring

/-- Spatial first derivative of the self-similar Ansatz at `t > 0`. -/
theorem hasDerivAt_selfSimilarAnsatz_space {α β x t : ℝ} {f : ℝ → ℝ} (ht : 0 < t)
    (hf : DifferentiableAt ℝ f (x * t ^ (-β))) :
    HasDerivAt (fun ξ ↦ selfSimilarAnsatz α β f ξ t)
      (t ^ (-α - β) * deriv f (x * t ^ (-β))) x := by
  have hlin : HasDerivAt (fun ξ : ℝ ↦ ξ * t ^ (-β)) (1 * t ^ (-β)) x :=
    (hasDerivAt_id x).mul_const (t ^ (-β))
  have hcomp : HasDerivAt (fun ξ : ℝ ↦ f (ξ * t ^ (-β)))
      (deriv f (x * t ^ (-β)) * (1 * t ^ (-β))) x :=
    hf.hasDerivAt.comp x hlin
  have hmul := (hcomp.const_mul (t ^ (-α))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hrpow : t ^ (-α) * t ^ (-β) = t ^ (-α - β) := by
    rw [← Real.rpow_add ht, ← sub_eq_add_neg]
  refine hmul.congr_deriv ?_
  calc
    t ^ (-α) * (deriv f (x * t ^ (-β)) * (1 * t ^ (-β)))
      = t ^ (-α) * t ^ (-β) * deriv f (x * t ^ (-β)) := by ring
    _ = t ^ (-α - β) * deriv f (x * t ^ (-β)) := by rw [hrpow]

/-- Spatial second derivative of the self-similar Ansatz at `t > 0`. -/
theorem hasDerivAt_deriv_selfSimilarAnsatz_space {α β x t : ℝ} {f : ℝ → ℝ} (ht : 0 < t)
    (hf_nhds : ∀ᶠ η in 𝓝 (x * t ^ (-β)), DifferentiableAt ℝ f η)
    (hf'_at : DifferentiableAt ℝ (deriv f) (x * t ^ (-β))) :
    HasDerivAt (deriv (fun ξ ↦ selfSimilarAnsatz α β f ξ t))
      (t ^ (-α - 2 * β) * deriv (deriv f) (x * t ^ (-β))) x := by
  have hmap : Tendsto (fun ξ : ℝ ↦ ξ * t ^ (-β)) (𝓝 x) (𝓝 (x * t ^ (-β))) :=
    (continuous_id.mul continuous_const).tendsto x
  have hev : deriv (fun ξ ↦ selfSimilarAnsatz α β f ξ t) =ᶠ[𝓝 x]
      fun ξ ↦ t ^ (-α - β) * deriv f (ξ * t ^ (-β)) := by
    filter_upwards [hmap.eventually hf_nhds] with ξ hξ
    exact (hasDerivAt_selfSimilarAnsatz_space ht hξ).deriv
  have hlin : HasDerivAt (fun ξ : ℝ ↦ ξ * t ^ (-β)) (1 * t ^ (-β)) x :=
    (hasDerivAt_id x).mul_const (t ^ (-β))
  have hcomp : HasDerivAt ((deriv f) ∘ fun ξ : ℝ ↦ ξ * t ^ (-β))
      (deriv (deriv f) (x * t ^ (-β)) * (1 * t ^ (-β))) x :=
    hf'_at.hasDerivAt.comp x hlin
  have hmul := hcomp.const_mul (t ^ (-α - β))
  have hrpow : t ^ (-α - β) * t ^ (-β) = t ^ (-α - 2 * β) := by
    rw [← Real.rpow_add ht]
    congr 1
    ring
  refine (hmul.congr_of_eventuallyEq hev).congr_deriv ?_
  calc
    t ^ (-α - β) * (deriv (deriv f) (x * t ^ (-β)) * (1 * t ^ (-β)))
      = t ^ (-α - β) * t ^ (-β) * deriv (deriv f) (x * t ^ (-β)) := by ring
    _ = t ^ (-α - 2 * β) * deriv (deriv f) (x * t ^ (-β)) := by rw [hrpow]

/-- Equivalence between the power-law diffusion PDE (with unit prefactor `a = 1`) and the
reduced self-similar ODE under the scaling relation $\alpha = (1 - 2\beta)/n$. -/
theorem isPowerLawDiffusionSol_selfSimilarAnsatz_iff {ρ cp α β n x t : ℝ} {f : ℝ → ℝ}
    (ht : 0 < t) (hn : n ≠ 0) (hα : α = (1 - 2 * β) / n)
    (hf_pos : 0 < f (x * t ^ (-β)))
    (hf_nhds : ∀ᶠ η in 𝓝 (x * t ^ (-β)), DifferentiableAt ℝ f η)
    (hf'_at : DifferentiableAt ℝ (deriv f) (x * t ^ (-β))) :
    IsPowerLawDiffusionSol ρ cp 1 n (selfSimilarAnsatz α β f) x t ↔
      IsSelfSimilarPowerLawODE ρ cp β n f (x * t ^ (-β)) := by
  set η := x * t ^ (-β)
  have hf_at : DifferentiableAt ℝ f η := hf_nhds.self_of_nhds
  have hC_pos : 0 < selfSimilarAnsatz α β f x t :=
    mul_pos (Real.rpow_pos_of_pos ht (-α)) hf_pos
  have hmap : Tendsto (fun ξ : ℝ ↦ ξ * t ^ (-β)) (𝓝 x) (𝓝 η) :=
    (continuous_id.mul continuous_const).tendsto x
  have hC_nhds : ∀ᶠ ξ in 𝓝 x, DifferentiableAt ℝ (fun y ↦ selfSimilarAnsatz α β f y t) ξ := by
    filter_upwards [hmap.eventually hf_nhds] with ξ hξ
    exact (hasDerivAt_selfSimilarAnsatz_space ht hξ).differentiableAt
  have hCx_at : DifferentiableAt ℝ (deriv (fun y ↦ selfSimilarAnsatz α β f y t)) x :=
    (hasDerivAt_deriv_selfSimilarAnsatz_space ht hf_nhds hf'_at).differentiableAt
  rw [isPowerLawDiffusionSol_iff_expanded hC_pos hC_nhds hCx_at, isSelfSimilarPowerLawODE_iff]
  rw [(hasDerivAt_selfSimilarAnsatz_time ht hf_at).deriv,
    (hasDerivAt_selfSimilarAnsatz_space ht hf_at).deriv,
    (hasDerivAt_deriv_selfSimilarAnsatz_space ht hf_nhds hf'_at).deriv,
    selfSimilarAnsatz_apply]
  have hscale : -α - 1 = -α * n - α - 2 * β := by
    rw [hα]
    field_simp [hn]
    ring
  have hrpow_lhs : t ^ (-α - 1) = t ^ (-α * n - α - 2 * β) := by rw [hscale]
  have hsq : (t ^ (-α - β)) ^ 2 = t ^ ((-α - β) * 2) := by
    rw [← Real.rpow_two (t ^ (-α - β)), ← Real.rpow_mul ht.le]
  have hrpow_r1 : (t ^ (-α) * f η) ^ (n - 1) * (t ^ (-α - β) * deriv f η) ^ 2 =
      t ^ (-α * n - α - 2 * β) * ((f η) ^ (n - 1) * (deriv f η) ^ 2) := by
    rw [Real.mul_rpow (Real.rpow_nonneg ht.le _) hf_pos.le,
      ← Real.rpow_mul ht.le, mul_pow, hsq]
    calc
      t ^ (-α * (n - 1)) * (f η) ^ (n - 1) * (t ^ ((-α - β) * 2) * (deriv f η) ^ 2)
        = (t ^ (-α * (n - 1)) * t ^ ((-α - β) * 2)) *
            ((f η) ^ (n - 1) * (deriv f η) ^ 2) := by ring
      _ = t ^ (-α * (n - 1) + (-α - β) * 2) *
            ((f η) ^ (n - 1) * (deriv f η) ^ 2) := by rw [← Real.rpow_add ht]
      _ = t ^ (-α * n - α - 2 * β) * ((f η) ^ (n - 1) * (deriv f η) ^ 2) := by
            congr 2
            ring
  have hrpow_r2 : (t ^ (-α) * f η) ^ n * (t ^ (-α - 2 * β) * deriv (deriv f) η) =
      t ^ (-α * n - α - 2 * β) * ((f η) ^ n * deriv (deriv f) η) := by
    rw [Real.mul_rpow (Real.rpow_nonneg ht.le _) hf_pos.le, ← Real.rpow_mul ht.le]
    calc
      t ^ (-α * n) * (f η) ^ n * (t ^ (-α - 2 * β) * deriv (deriv f) η)
        = (t ^ (-α * n) * t ^ (-α - 2 * β)) * ((f η) ^ n * deriv (deriv f) η) := by ring
      _ = t ^ (-α * n + (-α - 2 * β)) * ((f η) ^ n * deriv (deriv f) η) := by
            rw [← Real.rpow_add ht]
      _ = t ^ (-α * n - α - 2 * β) * ((f η) ^ n * deriv (deriv f) η) := by
            congr 2
            ring
  have ht_pow_ne : t ^ (-α * n - α - 2 * β) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  have hlhs_simp : ρ * cp * (t ^ (-α - 1) * (-α * f η - β * η * deriv f η)) =
      t ^ (-α * n - α - 2 * β) * (ρ * cp * (-((1 - 2 * β) / n) * f η - β * η * deriv f η)) := by
    rw [hrpow_lhs, hα]
    ring
  have hrhs_simp : 1 * (n * (t ^ (-α) * f η) ^ (n - 1) * (t ^ (-α - β) * deriv f η) ^ 2 +
      (t ^ (-α) * f η) ^ n * (t ^ (-α - 2 * β) * deriv (deriv f) η)) =
      t ^ (-α * n - α - 2 * β) * (n * (f η) ^ (n - 1) * (deriv f η) ^ 2 +
        (f η) ^ n * deriv (deriv f) η) := by
    rw [one_mul, mul_assoc n, hrpow_r1, hrpow_r2]
    ring
  rw [hlhs_simp, hrhs_simp]
  exact mul_right_inj' ht_pow_ne

/-! ### Subsection 2.2: Explicit self-similar solutions in the linear case `n = 0` -/

/-- Fundamental Gaussian solution $C_0(x,t) = t^{-1/2} e^{-x^2 / (4 D t)}$ for the linear
diffusion equation (Subsection 2.2). -/
noncomputable def gaussianDiffusionSol (D x t : ℝ) : ℝ :=
  t ^ (-(1 / 2 : ℝ)) * Real.exp (-x ^ 2 / (4 * D * t))

/-- First higher even self-similar solution
$C_2(x,t) = t^{-3/2} e^{-x^2 / (4 D t)} \left(1 - \frac{x^2}{2 D t}\right)$
for the linear diffusion equation (Subsection 2.2). -/
noncomputable def evenHermiteDiffusionSol (D x t : ℝ) : ℝ :=
  t ^ (-(3 / 2 : ℝ)) * Real.exp (-x ^ 2 / (4 * D * t)) * (1 - x ^ 2 / (2 * D * t))

/-- First higher odd self-similar solution
$C_3(x,t) = x \, t^{-5/2} e^{-x^2 / (4 D t)} \left(1 - \frac{x^2}{6 D t}\right)$
for the linear diffusion equation (Subsection 2.2). -/
noncomputable def oddHermiteDiffusionSol (D x t : ℝ) : ℝ :=
  x * t ^ (-(5 / 2 : ℝ)) * Real.exp (-x ^ 2 / (4 * D * t)) * (1 - x ^ 2 / (6 * D * t))

private lemma hasDerivAt_gaussian_exp_space {D x t : ℝ} (hD : D ≠ 0) (ht : t ≠ 0) :
    HasDerivAt (fun ξ : ℝ ↦ Real.exp (-ξ ^ 2 / (4 * D * t)))
      (-(x / (2 * D * t)) * Real.exp (-x ^ 2 / (4 * D * t))) x := by
  have h1 : HasDerivAt (fun ξ : ℝ ↦ -ξ ^ 2 / (4 * D * t)) (-(2 * x) / (4 * D * t)) x := by
    refine (((hasDerivAt_pow 2 x).const_mul (-1 : ℝ)).div_const (4 * D * t)).congr_of_eventuallyEq
      (Eventually.of_forall fun ξ ↦ by ring) |>.congr_deriv (by ring)
  have hDt : 4 * D * t ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hD) ht
  have hDt2 : 2 * D * t ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hD) ht
  refine h1.exp.congr_deriv ?_
  field_simp [hDt, hDt2]
  ring

private lemma hasDerivAt_gaussian_space {D x t : ℝ} (hD : D ≠ 0) (ht : t ≠ 0) :
    HasDerivAt (fun ξ ↦ gaussianDiffusionSol D ξ t)
      (t ^ (-(1 / 2 : ℝ)) * (-(x / (2 * D * t)) * Real.exp (-x ^ 2 / (4 * D * t)))) x :=
  (hasDerivAt_gaussian_exp_space hD ht).const_mul _

private lemma hasDerivAt_neg_div_const (c x : ℝ) :
    HasDerivAt (fun ξ : ℝ ↦ -(ξ / c)) (-(1 / c)) x :=
  ((hasDerivAt_id x).const_mul (-1 / c)).congr_of_eventuallyEq
    (Eventually.of_forall fun ξ ↦ by simp only [id_eq]; ring) |>.congr_deriv (by ring)

private lemma hasDerivAt_neg_two_div_const (c x : ℝ) :
    HasDerivAt (fun ξ : ℝ ↦ -(2 * ξ) / c) (-(2 / c)) x :=
  ((hasDerivAt_id x).const_mul (-2 / c)).congr_of_eventuallyEq
    (Eventually.of_forall fun ξ ↦ by simp only [id_eq]; ring) |>.congr_deriv (by ring)

private lemma hasDerivAt_quad_sub (c x : ℝ) :
    HasDerivAt (fun ξ : ℝ ↦ 1 - ξ ^ 2 / c) (-(2 * x) / c) x :=
  (((hasDerivAt_pow 2 x).div_const c).const_sub 1).congr_deriv (by ring)

private lemma hasDerivAt_neg_sq_div_four_mul_time {D x t : ℝ} (hDt : 4 * D * t ≠ 0) :
    HasDerivAt (fun τ : ℝ ↦ -x ^ 2 / (4 * D * τ)) (x ^ 2 / (4 * D * t ^ 2)) t := by
  have hmul : HasDerivAt (fun τ : ℝ ↦ 4 * D * τ) (4 * D * 1) t :=
    (hasDerivAt_id t).const_mul (4 * D)
  refine ((hmul.fun_inv hDt).const_mul (-x ^ 2)).congr_of_eventuallyEq
    (Eventually.of_forall fun τ ↦ by ring) |>.congr_deriv ?_
  field_simp [hDt]

/-- The Gaussian profile `gaussianDiffusionSol D` solves the linear diffusion equation
$\partial_t C = D \, \partial_{xx} C$ for all `D ≠ 0`, `t > 0`, and `x : ℝ`. -/
theorem isLinearDiffusionSol_gaussianDiffusionSol {D x t : ℝ} (hD : D ≠ 0) (ht : 0 < t) :
    IsLinearDiffusionSol D (gaussianDiffusionSol D) x t := by
  have ht0 : t ≠ 0 := ht.ne'
  have hDt : 4 * D * t ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hD) ht0
  have hDt2 : 2 * D * t ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hD) ht0
  have ht1 : HasDerivAt (fun τ : ℝ ↦ τ ^ (-(1 / 2 : ℝ)))
      (-(1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ) - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht0)
  have ht2 := hasDerivAt_neg_sq_div_four_mul_time (D := D) (x := x) hDt
  have htime : HasDerivAt (fun τ ↦ gaussianDiffusionSol D x τ)
      (-(1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ) - 1) * Real.exp (-x ^ 2 / (4 * D * t)) +
        t ^ (-(1 / 2 : ℝ)) * (Real.exp (-x ^ 2 / (4 * D * t)) * (x ^ 2 / (4 * D * t ^ 2)))) t :=
    (ht1.mul ht2.exp).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hderiv1 : deriv (fun ξ ↦ gaussianDiffusionSol D ξ t) =
      fun ξ ↦ t ^ (-(1 / 2 : ℝ)) * (-(ξ / (2 * D * t)) * Real.exp (-ξ ^ 2 / (4 * D * t))) := by
    ext ξ
    exact (hasDerivAt_gaussian_space hD ht0).deriv
  have hspace2 : HasDerivAt (deriv (fun ξ ↦ gaussianDiffusionSol D ξ t))
      (t ^ (-(1 / 2 : ℝ)) * (-(1 / (2 * D * t)) * Real.exp (-x ^ 2 / (4 * D * t)) +
        -(x / (2 * D * t)) * (-(x / (2 * D * t)) * Real.exp (-x ^ 2 / (4 * D * t))))) x := by
    rw [hderiv1]
    exact (((hasDerivAt_neg_div_const (2 * D * t) x).mul
      (hasDerivAt_gaussian_exp_space hD ht0)).const_mul _).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hrpow : t ^ (-(1 / 2 : ℝ) - 1) = t ^ (-(1 / 2 : ℝ)) * t⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_neg_one]
  rw [isLinearDiffusionSol_iff, htime.deriv, hspace2.deriv, hrpow]
  field_simp [hD, ht0, hDt, hDt2]
  ring

/-- The even Hermite–Gaussian solution `evenHermiteDiffusionSol` equals `-2 D ∂_{xx} C_0`. -/
theorem evenHermiteDiffusionSol_eq_neg_two_mul_deriv2_gaussian {D x t : ℝ}
    (hD : D ≠ 0) (ht : 0 < t) :
    evenHermiteDiffusionSol D x t =
      -2 * D * deriv (deriv (fun ξ ↦ gaussianDiffusionSol D ξ t)) x := by
  have ht0 : t ≠ 0 := ht.ne'
  have hDt2 : 2 * D * t ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hD) ht0
  have hderiv1 : deriv (fun ξ ↦ gaussianDiffusionSol D ξ t) =
      fun ξ ↦ t ^ (-(1 / 2 : ℝ)) * (-(ξ / (2 * D * t)) * Real.exp (-ξ ^ 2 / (4 * D * t))) := by
    ext ξ
    exact (hasDerivAt_gaussian_space hD ht0).deriv
  have hspace2 : HasDerivAt (deriv (fun ξ ↦ gaussianDiffusionSol D ξ t))
      (t ^ (-(1 / 2 : ℝ)) * (-(1 / (2 * D * t)) * Real.exp (-x ^ 2 / (4 * D * t)) +
        -(x / (2 * D * t)) * (-(x / (2 * D * t)) * Real.exp (-x ^ 2 / (4 * D * t))))) x := by
    rw [hderiv1]
    exact (((hasDerivAt_neg_div_const (2 * D * t) x).mul
      (hasDerivAt_gaussian_exp_space hD ht0)).const_mul _).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hrpow : t ^ (-(3 / 2 : ℝ)) = t ^ (-(1 / 2 : ℝ)) * t⁻¹ := by
    have : -(3 / 2 : ℝ) = -(1 / 2 : ℝ) + (-1 : ℝ) := by norm_num
    rw [this, Real.rpow_add ht, Real.rpow_neg_one]
  rw [hspace2.deriv, evenHermiteDiffusionSol, hrpow]
  field_simp [hD, ht0, hDt2]
  ring

private lemma hasDerivAt_evenHermite_space {D x t : ℝ} (hD : D ≠ 0) (ht : t ≠ 0) :
    HasDerivAt (fun ξ ↦ evenHermiteDiffusionSol D ξ t)
      (t ^ (-(3 / 2 : ℝ)) *
        (-(x / (2 * D * t)) * Real.exp (-x ^ 2 / (4 * D * t)) * (1 - x ^ 2 / (2 * D * t)) +
          Real.exp (-x ^ 2 / (4 * D * t)) * (-(2 * x) / (2 * D * t)))) x :=
  (((hasDerivAt_gaussian_exp_space hD ht).mul
    (hasDerivAt_quad_sub (2 * D * t) x)).const_mul (t ^ (-(3 / 2 : ℝ)))).congr_of_eventuallyEq
    (Eventually.of_forall fun ξ ↦ by simp only [evenHermiteDiffusionSol, Pi.mul_apply]; ring)

/-- The even Hermite–Gaussian profile `evenHermiteDiffusionSol D` solves the linear diffusion
equation $\partial_t C = D \, \partial_{xx} C$ for all `D ≠ 0`, `t > 0`, and `x : ℝ`. -/
theorem isLinearDiffusionSol_evenHermiteDiffusionSol {D x t : ℝ} (hD : D ≠ 0) (ht : 0 < t) :
    IsLinearDiffusionSol D (evenHermiteDiffusionSol D) x t := by
  have ht0 : t ≠ 0 := ht.ne'
  have hDt : 4 * D * t ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hD) ht0
  have hDt2 : 2 * D * t ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hD) ht0
  have ht1 : HasDerivAt (fun τ : ℝ ↦ τ ^ (-(3 / 2 : ℝ)))
      (-(3 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ) - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht0)
  have ht2 := hasDerivAt_neg_sq_div_four_mul_time (D := D) (x := x) hDt
  have ht3 : HasDerivAt (fun τ : ℝ ↦ 1 - x ^ 2 / (2 * D * τ))
      (x ^ 2 / (2 * D * t ^ 2)) t := by
    have hmul : HasDerivAt (fun τ : ℝ ↦ 2 * D * τ) (2 * D * 1) t :=
      (hasDerivAt_id t).const_mul (2 * D)
    refine ((hmul.fun_inv hDt2).const_mul (x ^ 2)).const_sub 1 |>.congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ by ring) |>.congr_deriv ?_
    field_simp [hDt2]
  have htime : HasDerivAt (fun τ ↦ evenHermiteDiffusionSol D x τ)
      ((-(3 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ) - 1) * Real.exp (-x ^ 2 / (4 * D * t)) +
          t ^ (-(3 / 2 : ℝ)) * (Real.exp (-x ^ 2 / (4 * D * t)) * (x ^ 2 / (4 * D * t ^ 2)))) *
        (1 - x ^ 2 / (2 * D * t)) +
        t ^ (-(3 / 2 : ℝ)) * Real.exp (-x ^ 2 / (4 * D * t)) * (x ^ 2 / (2 * D * t ^ 2))) t :=
    ((ht1.mul ht2.exp).mul ht3).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ by simp only [evenHermiteDiffusionSol, Pi.mul_apply])
  have hderiv1 : deriv (fun ξ ↦ evenHermiteDiffusionSol D ξ t) =
      fun ξ ↦ t ^ (-(3 / 2 : ℝ)) *
        (-(ξ / (2 * D * t)) * Real.exp (-ξ ^ 2 / (4 * D * t)) * (1 - ξ ^ 2 / (2 * D * t)) +
          Real.exp (-ξ ^ 2 / (4 * D * t)) * (-(2 * ξ) / (2 * D * t))) := by
    ext ξ
    exact (hasDerivAt_evenHermite_space hD ht0).deriv
  have hspace2 : HasDerivAt (deriv (fun ξ ↦ evenHermiteDiffusionSol D ξ t))
      (t ^ (-(3 / 2 : ℝ)) *
        ((-(1 / (2 * D * t)) * Real.exp (-x ^ 2 / (4 * D * t)) +
            -(x / (2 * D * t)) * (-(x / (2 * D * t)) * Real.exp (-x ^ 2 / (4 * D * t)))) *
          (1 - x ^ 2 / (2 * D * t)) +
          -(x / (2 * D * t)) * Real.exp (-x ^ 2 / (4 * D * t)) * (-(2 * x) / (2 * D * t)) +
          ((-(x / (2 * D * t)) * Real.exp (-x ^ 2 / (4 * D * t))) * (-(2 * x) / (2 * D * t)) +
            Real.exp (-x ^ 2 / (4 * D * t)) * (-(2 / (2 * D * t)))))) x := by
    rw [hderiv1]
    exact (((((hasDerivAt_neg_div_const (2 * D * t) x).mul
      (hasDerivAt_gaussian_exp_space hD ht0)).mul (hasDerivAt_quad_sub (2 * D * t) x)).add
      ((hasDerivAt_gaussian_exp_space hD ht0).mul
        (hasDerivAt_neg_two_div_const (2 * D * t) x))).const_mul _).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hrpow : t ^ (-(3 / 2 : ℝ) - 1) = t ^ (-(3 / 2 : ℝ)) * t⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_neg_one]
  rw [isLinearDiffusionSol_iff, htime.deriv, hspace2.deriv, hrpow]
  field_simp [hD, ht0, hDt, hDt2]
  ring

/-- The odd Hermite–Gaussian solution `oddHermiteDiffusionSol` equals `-(2 D / 3) ∂_x C_2`. -/
theorem oddHermiteDiffusionSol_eq_neg_two_thirds_mul_deriv_evenHermite {D x t : ℝ}
    (hD : D ≠ 0) (ht : 0 < t) :
    oddHermiteDiffusionSol D x t =
      -(2 * D / 3) * deriv (fun ξ ↦ evenHermiteDiffusionSol D ξ t) x := by
  have ht0 : t ≠ 0 := ht.ne'
  have hDt2 : 2 * D * t ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hD) ht0
  have hDt6 : 6 * D * t ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hD) ht0
  have hrpow : t ^ (-(5 / 2 : ℝ)) = t ^ (-(3 / 2 : ℝ)) * t⁻¹ := by
    have : -(5 / 2 : ℝ) = -(3 / 2 : ℝ) + (-1 : ℝ) := by norm_num
    rw [this, Real.rpow_add ht, Real.rpow_neg_one]
  rw [(hasDerivAt_evenHermite_space hD ht0).deriv, oddHermiteDiffusionSol, hrpow]
  field_simp [hD, ht0, hDt2, hDt6]
  ring

private lemma hasDerivAt_oddHermite_space {D x t : ℝ} (hD : D ≠ 0) (ht : t ≠ 0) :
    HasDerivAt (fun ξ ↦ oddHermiteDiffusionSol D ξ t)
      (t ^ (-(5 / 2 : ℝ)) *
        ((1 * Real.exp (-x ^ 2 / (4 * D * t)) +
            x * (-(x / (2 * D * t)) * Real.exp (-x ^ 2 / (4 * D * t)))) *
          (1 - x ^ 2 / (6 * D * t)) +
          x * Real.exp (-x ^ 2 / (4 * D * t)) * (-(2 * x) / (6 * D * t)))) x := by
  have hleft := (hasDerivAt_id x).mul (hasDerivAt_gaussian_exp_space hD ht)
  exact ((hleft.mul (hasDerivAt_quad_sub (6 * D * t) x)).const_mul
    (t ^ (-(5 / 2 : ℝ)))).congr_of_eventuallyEq
    (Eventually.of_forall fun ξ ↦ by
      simp only [oddHermiteDiffusionSol, Pi.mul_apply, id_eq]
      ring)

/-- The odd Hermite–Gaussian profile `oddHermiteDiffusionSol D` solves the linear diffusion
equation $\partial_t C = D \, \partial_{xx} C$ for all `D ≠ 0`, `t > 0`, and `x : ℝ`. -/
theorem isLinearDiffusionSol_oddHermiteDiffusionSol {D x t : ℝ} (hD : D ≠ 0) (ht : 0 < t) :
    IsLinearDiffusionSol D (oddHermiteDiffusionSol D) x t := by
  have ht0 : t ≠ 0 := ht.ne'
  have hDt : 4 * D * t ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hD) ht0
  have hDt2 : 2 * D * t ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hD) ht0
  have hDt6 : 6 * D * t ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hD) ht0
  have ht1 : HasDerivAt (fun τ : ℝ ↦ τ ^ (-(5 / 2 : ℝ)))
      (-(5 / 2 : ℝ) * t ^ (-(5 / 2 : ℝ) - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht0)
  have ht2 := hasDerivAt_neg_sq_div_four_mul_time (D := D) (x := x) hDt
  have ht3 : HasDerivAt (fun τ : ℝ ↦ 1 - x ^ 2 / (6 * D * τ))
      (x ^ 2 / (6 * D * t ^ 2)) t := by
    have hmul : HasDerivAt (fun τ : ℝ ↦ 6 * D * τ) (6 * D * 1) t :=
      (hasDerivAt_id t).const_mul (6 * D)
    refine ((hmul.fun_inv hDt6).const_mul (x ^ 2)).const_sub 1 |>.congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ by ring) |>.congr_deriv ?_
    field_simp [hDt6]
  have htime : HasDerivAt (fun τ ↦ oddHermiteDiffusionSol D x τ)
      (x * ((-(5 / 2 : ℝ) * t ^ (-(5 / 2 : ℝ) - 1) * Real.exp (-x ^ 2 / (4 * D * t)) +
          t ^ (-(5 / 2 : ℝ)) * (Real.exp (-x ^ 2 / (4 * D * t)) * (x ^ 2 / (4 * D * t ^ 2)))) *
        (1 - x ^ 2 / (6 * D * t)) +
        t ^ (-(5 / 2 : ℝ)) * Real.exp (-x ^ 2 / (4 * D * t)) * (x ^ 2 / (6 * D * t ^ 2)))) t :=
    (((ht1.mul ht2.exp).mul ht3).const_mul x).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ by simp only [oddHermiteDiffusionSol, Pi.mul_apply]; ring)
  have hderiv1 : deriv (fun ξ ↦ oddHermiteDiffusionSol D ξ t) =
      fun ξ ↦ t ^ (-(5 / 2 : ℝ)) *
        ((1 * Real.exp (-ξ ^ 2 / (4 * D * t)) +
            ξ * (-(ξ / (2 * D * t)) * Real.exp (-ξ ^ 2 / (4 * D * t)))) *
          (1 - ξ ^ 2 / (6 * D * t)) +
          ξ * Real.exp (-ξ ^ 2 / (4 * D * t)) * (-(2 * ξ) / (6 * D * t))) := by
    ext ξ
    exact (hasDerivAt_oddHermite_space hD ht0).deriv
  have hxe : HasDerivAt (fun ξ : ℝ ↦ ξ * Real.exp (-ξ ^ 2 / (4 * D * t)))
      (1 * Real.exp (-x ^ 2 / (4 * D * t)) +
        x * (-(x / (2 * D * t)) * Real.exp (-x ^ 2 / (4 * D * t)))) x :=
    (hasDerivAt_id x).mul (hasDerivAt_gaussian_exp_space hD ht0)
  have hterm1 : HasDerivAt
      (fun ξ : ℝ ↦ 1 * Real.exp (-ξ ^ 2 / (4 * D * t)) +
        ξ * (-(ξ / (2 * D * t)) * Real.exp (-ξ ^ 2 / (4 * D * t))))
      (1 * (-(x / (2 * D * t)) * Real.exp (-x ^ 2 / (4 * D * t))) +
        (1 * (-(x / (2 * D * t)) * Real.exp (-x ^ 2 / (4 * D * t))) +
          x * (-(1 / (2 * D * t)) * Real.exp (-x ^ 2 / (4 * D * t)) +
            -(x / (2 * D * t)) * (-(x / (2 * D * t)) * Real.exp (-x ^ 2 / (4 * D * t)))))) x :=
    (((hasDerivAt_gaussian_exp_space hD ht0).const_mul 1).add
      ((hasDerivAt_id x).mul ((hasDerivAt_neg_div_const (2 * D * t) x).mul
        (hasDerivAt_gaussian_exp_space hD ht0)))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hspace2 : HasDerivAt (deriv (fun ξ ↦ oddHermiteDiffusionSol D ξ t))
      (t ^ (-(5 / 2 : ℝ)) *
        ((1 * (-(x / (2 * D * t)) * Real.exp (-x ^ 2 / (4 * D * t))) +
            (1 * (-(x / (2 * D * t)) * Real.exp (-x ^ 2 / (4 * D * t))) +
              x * (-(1 / (2 * D * t)) * Real.exp (-x ^ 2 / (4 * D * t)) +
                -(x / (2 * D * t)) * (-(x / (2 * D * t)) * Real.exp (-x ^ 2 / (4 * D * t)))))) *
          (1 - x ^ 2 / (6 * D * t)) +
          (1 * Real.exp (-x ^ 2 / (4 * D * t)) +
            x * (-(x / (2 * D * t)) * Real.exp (-x ^ 2 / (4 * D * t)))) * (-(2 * x) / (6 * D * t)) +
          ((1 * Real.exp (-x ^ 2 / (4 * D * t)) +
              x * (-(x / (2 * D * t)) * Real.exp (-x ^ 2 / (4 * D * t)))) *
              (-(2 * x) / (6 * D * t)) +
            x * Real.exp (-x ^ 2 / (4 * D * t)) * (-(2 / (6 * D * t)))))) x := by
    rw [hderiv1]
    exact (((hterm1.mul (hasDerivAt_quad_sub (6 * D * t) x)).add
      (hxe.mul (hasDerivAt_neg_two_div_const (6 * D * t) x))).const_mul _).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hrpow : t ^ (-(5 / 2 : ℝ) - 1) = t ^ (-(5 / 2 : ℝ)) * t⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_neg_one]
  rw [isLinearDiffusionSol_iff, htime.deriv, hspace2.deriv, hrpow]
  field_simp [hD, ht0, hDt, hDt2, hDt6]
  ring

end Papers.arxiv_2310_01466
