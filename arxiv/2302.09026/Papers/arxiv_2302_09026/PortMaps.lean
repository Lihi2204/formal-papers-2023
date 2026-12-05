module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Maschke, Jonas Kirchhoff, "Port
   maps of Irreversible Port Hamiltonian Systems", arXiv:2302.09026v1,
   https://arxiv.org/abs/2302.09026v1. Original paper copyright (c) 2023 Bernhard Maschke, Jonas
   Kirchhoff, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2302_09026.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# IPHS Energy/Entropy Balances and Reversible Port Maps

In Lean under standard Lean axioms, Section 2.1 algebraic and thermodynamic properties of
affine-input Irreversible Port-Hamiltonian Systems (`arXiv:2302.09026v1`) together with
Section 3.1 derivation of reversible explicit Port-Hamiltonian port maps by linear-potential
environment restriction on $\mathbb{R}^n \times \mathbb{R}^m$.

## Main declarations

- **Constant Poisson bracket algebra**: `iphsPoissonBracket_swap`, `iphsPoissonBracket_self`,
  `isPoissonOperatorField_const_of_skew`,
  `AffineIrreversiblePortHamiltonian.isPoissonOperatorField`,
  `AffineIrreversiblePortHamiltonian.jacobiator_eq_zero`, `iphsPoissonBracket_add_left`,
  `iphsPoissonBracket_add_right`, `iphsPoissonBracket_smul_left`, `iphsPoissonBracket_mul_left`.
- **Affine IPHS energy balance & passivity obstruction**: `dotProduct_grad_iphsInternalDrift`,
  `AffineIrreversiblePortHamiltonian.dotProduct_grad_H_internalDrift`,
  `dotProduct_grad_affineIPHSDrift`,
  `AffineIrreversiblePortHamiltonian.dotProduct_grad_H_drift`,
  `AffineIrreversiblePortHamiltonian.hasDerivAt_energy_balance`,
  `AffineIrreversiblePortHamiltonian.deriv_H_eq`,
  `AffineIrreversiblePortHamiltonian.not_exists_linear_supply_of_dotProduct_W_ne_zero`,
  `AffineIrreversiblePortHamiltonian.not_exists_impedance_passive_of_dotProduct_W_pos`,
  `AffineIrreversiblePortHamiltonian.not_exists_linear_entropy_supply_of_dotProduct_S_W_ne_zero`.
- **Entropy balance & Second Principle**: `dotProduct_grad_S_iphsInternalDrift`,
  `AffineIrreversiblePortHamiltonian.dotProduct_grad_S_internalDrift`,
  `dotProduct_grad_S_affineIPHSDrift`,
  `AffineIrreversiblePortHamiltonian.dotProduct_grad_S_drift`,
  `AffineIrreversiblePortHamiltonian.hasDerivAt_entropy_balance`,
  `AffineIrreversiblePortHamiltonian.deriv_S_eq`,
  `AffineIrreversiblePortHamiltonian.internalEntropyProd_nonneg`,
  `AffineIrreversiblePortHamiltonian.internalEntropyProd_eq_zero_iff`,
  `AffineIrreversiblePortHamiltonian.internalEntropyProd_pos_iff`,
  `AffineIrreversiblePortHamiltonian.internalDrift_eq_zero_of_internalEntropyProd_eq_zero`,
  `AffineIrreversiblePortHamiltonian.hasDerivAt_S_internalDrift`,
  `AffineIrreversiblePortHamiltonian.deriv_S_internalDrift_nonneg`,
  `AffineIrreversiblePortHamiltonian.hasDerivAt_H_internalDrift`.
- **Reversible extended systems & linear environment restriction**: `extendedReversibleDrift`,
  `extendedReversibleDrift_eq`, `extendedPortMatrix_mulVec_grad_separable`,
  `hasDerivAt_separableObservable_extendedReversibleDrift`,
  `exists_skewSymmetric_not_satisfiesJacobiIdentity`,
  `extendedReversibleDrift_linearPortPotential`, `reversiblePortHamiltonian_matrix_eq`,
  `reversiblePortHamiltonian_bundle_eq`, `reversiblePortHamiltonian_energy_balance`,
  `reversiblePortHamiltonian_deriv_sub_supply_eq_zero`.

## Source correspondence

From `PortMapIPHS_arxiv.tex` (`arXiv:2302.09026v1`):
- : `iphsPoissonBracket_swap`, `iphsPoissonBracket_self`,
  `isPoissonOperatorField_const_of_skew`,
  `AffineIrreversiblePortHamiltonian.isPoissonOperatorField`,
  `AffineIrreversiblePortHamiltonian.jacobiator_eq_zero`, `iphsPoissonBracket_add_left`,
  `iphsPoissonBracket_add_right`, `iphsPoissonBracket_smul_left`, `iphsPoissonBracket_mul_left`.
- : `dotProduct_grad_iphsInternalDrift`,
  `AffineIrreversiblePortHamiltonian.dotProduct_grad_H_internalDrift`,
  `dotProduct_grad_affineIPHSDrift`, `AffineIrreversiblePortHamiltonian.dotProduct_grad_H_drift`,
  `AffineIrreversiblePortHamiltonian.hasDerivAt_energy_balance`,
  `AffineIrreversiblePortHamiltonian.deriv_H_eq`,
  `AffineIrreversiblePortHamiltonian.not_exists_linear_supply_of_dotProduct_W_ne_zero`,
  `AffineIrreversiblePortHamiltonian.not_exists_impedance_passive_of_dotProduct_W_pos`.
- : `dotProduct_grad_S_iphsInternalDrift`,
  `AffineIrreversiblePortHamiltonian.dotProduct_grad_S_internalDrift`,
  `dotProduct_grad_S_affineIPHSDrift`,
  `AffineIrreversiblePortHamiltonian.dotProduct_grad_S_drift`,
  `AffineIrreversiblePortHamiltonian.hasDerivAt_entropy_balance`,
  `AffineIrreversiblePortHamiltonian.deriv_S_eq`,
  `AffineIrreversiblePortHamiltonian.not_exists_linear_entropy_supply_of_dotProduct_S_W_ne_zero`,
  `AffineIrreversiblePortHamiltonian.internalEntropyProd_nonneg`,
  `AffineIrreversiblePortHamiltonian.internalEntropyProd_eq_zero_iff`,
  `AffineIrreversiblePortHamiltonian.internalEntropyProd_pos_iff`,
  `AffineIrreversiblePortHamiltonian.internalDrift_eq_zero_of_internalEntropyProd_eq_zero`,
  `AffineIrreversiblePortHamiltonian.hasDerivAt_S_internalDrift`,
  `AffineIrreversiblePortHamiltonian.deriv_S_internalDrift_nonneg`,
  `AffineIrreversiblePortHamiltonian.hasDerivAt_H_internalDrift`.
- , :
  `extendedReversibleDrift`, `extendedReversibleDrift_eq`,
  `extendedPortMatrix_mulVec_grad_separable`,
  `hasDerivAt_separableObservable_extendedReversibleDrift`,
  `exists_skewSymmetric_not_satisfiesJacobiIdentity`.
- , :
  `totalPortHamiltonian_eq_linearPortPotentialEquiv`, `grad_linearPortPotentialEquiv`,
  `extendedReversibleDrift_linearPortPotential`, `reversiblePortHamiltonian_matrix_eq`,
  `reversiblePortHamiltonian_bundle_eq`, `reversiblePortHamiltonian_energy_balance`,
  `reversiblePortHamiltonian_deriv_sub_supply_eq_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_09026

open Dynamics
open scoped Matrix

section Helpers

private lemma hasDerivAt_comp_eq_dotProduct_grad {d : ℕ} {H : (Fin d → ℝ) → ℝ}
    {x : ℝ → Fin d → ℝ} {v : Fin d → ℝ} {t : ℝ}
    (hH : DifferentiableAt ℝ H (x t)) (hx : HasDerivAt x v t) :
    HasDerivAt (H ∘ x) (dotProduct (grad H (x t)) v) t := by
  rw [← fderiv_apply_eq_dotProduct_grad H (x t) v]
  exact hH.hasFDerivAt.comp_hasDerivAt t hx

end Helpers

/-! ### Section 2.1: Constant Poisson bracket algebra -/

section PoissonBracketAlgebra

variable {n m : ℕ}

/-- Antisymmetry of the constant-matrix IPHS bracket `{f, h}_J(x) = -{h, f}_J(x)` for
skew-symmetric `J`. -/
theorem iphsPoissonBracket_swap {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J.transpose = -J)
    (f h : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    iphsPoissonBracket J f h x = -iphsPoissonBracket J h f x := by
  rw [iphsPoissonBracket_apply, iphsPoissonBracket_apply]
  exact dotProduct_mulVec_of_transpose_eq_neg hJ (grad f x) (grad h x)

/-- Every smooth or arbitrary observable `H` Poisson-commutes with itself under a constant
skew-symmetric matrix `J`: `{H, H}_J(x) = 0`. -/
theorem iphsPoissonBracket_self {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J.transpose = -J)
    (H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    iphsPoissonBracket J H H x = 0 := by
  rw [iphsPoissonBracket_apply]
  exact dotProduct_mulVec_self_of_transpose_eq_neg hJ (grad H x)

/-- A constant skew-symmetric matrix `J` defines a genuine Poisson operator field satisfying both
skew-symmetry and the Jacobi identity on `Fin n → ℝ`. -/
theorem isPoissonOperatorField_const_of_skew {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.transpose = -J) : IsPoissonOperatorField (fun _ ↦ J) :=
  isPoissonOperatorField_const_of_transpose_eq_neg hJ

/-- The constant structure matrix `P.J` of an `AffineIrreversiblePortHamiltonian` structure `P`
defines a genuine `Dynamics.IsPoissonOperatorField`. -/
theorem AffineIrreversiblePortHamiltonian.isPoissonOperatorField
    (P : AffineIrreversiblePortHamiltonian n m) :
    IsPoissonOperatorField (fun _ ↦ P.J) :=
  isPoissonOperatorField_const_of_skew P.skew_J

/-- Jacobi identity for the constant Poisson bracket of an `AffineIrreversiblePortHamiltonian`
structure `P` on any three `C^2` observables `f₁`, `f₂`, `f₃`. -/
theorem AffineIrreversiblePortHamiltonian.jacobiator_eq_zero
    (P : AffineIrreversiblePortHamiltonian n m) {f₁ f₂ f₃ : (Fin n → ℝ) → ℝ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂) (hf₃ : ContDiff ℝ 2 f₃)
    (x : Fin n → ℝ) :
    jacobiator (fun _ ↦ P.J) f₁ f₂ f₃ x = 0 :=
  ((satisfiesJacobiIdentity_iff _).mp
    ((isPoissonOperatorField_iff _).mp P.isPoissonOperatorField).2)
    f₁ f₂ f₃ hf₁ hf₂ hf₃ x

/-- Left additivity of `iphsPoissonBracket` at a point `x` where both left arguments are
differentiable. -/
theorem iphsPoissonBracket_add_left (J : Matrix (Fin n) (Fin n) ℝ)
    {f₁ f₂ h : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) :
    iphsPoissonBracket J (fun y ↦ f₁ y + f₂ y) h x =
      iphsPoissonBracket J f₁ h x + iphsPoissonBracket J f₂ h x := by
  rw [iphsPoissonBracket_apply, grad_add hf₁ hf₂, add_dotProduct, iphsPoissonBracket_apply,
    iphsPoissonBracket_apply]

/-- Right additivity of `iphsPoissonBracket` at a point `x` where both right arguments are
differentiable. -/
theorem iphsPoissonBracket_add_right (J : Matrix (Fin n) (Fin n) ℝ)
    {f h₁ h₂ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hh₁ : DifferentiableAt ℝ h₁ x) (hh₂ : DifferentiableAt ℝ h₂ x) :
    iphsPoissonBracket J f (fun y ↦ h₁ y + h₂ y) x =
      iphsPoissonBracket J f h₁ x + iphsPoissonBracket J f h₂ x := by
  rw [iphsPoissonBracket_apply, grad_add hh₁ hh₂, Matrix.mulVec_add, dotProduct_add,
    iphsPoissonBracket_apply, iphsPoissonBracket_apply]

/-- Left scalar homogeneity of `iphsPoissonBracket` over `ℝ`. -/
theorem iphsPoissonBracket_smul_left (J : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (f h : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    iphsPoissonBracket J (fun y ↦ c * f y) h x = c * iphsPoissonBracket J f h x := by
  rw [iphsPoissonBracket_apply, grad_const_smul, smul_dotProduct, smul_eq_mul,
    iphsPoissonBracket_apply]

/-- Right scalar homogeneity of `iphsPoissonBracket` over `ℝ`. -/
theorem iphsPoissonBracket_smul_right (J : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (f h : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    iphsPoissonBracket J f (fun y ↦ c * h y) x = c * iphsPoissonBracket J f h x := by
  rw [iphsPoissonBracket_apply, grad_const_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
    iphsPoissonBracket_apply]

/-- Left Leibniz derivation rule for `iphsPoissonBracket` on differentiable factors `f` and `g`
at `x`. -/
theorem iphsPoissonBracket_mul_left (J : Matrix (Fin n) (Fin n) ℝ)
    {f g h : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    iphsPoissonBracket J (fun y ↦ f y * g y) h x =
      iphsPoissonBracket J f h x * g x + f x * iphsPoissonBracket J g h x := by
  simp only [iphsPoissonBracket_def]
  exact noncanonicalBracket_mul_left (fun _ ↦ J) hf hg

/-- Right Leibniz derivation rule for `iphsPoissonBracket` on differentiable factors `g` and `h`
at `x`. -/
theorem iphsPoissonBracket_mul_right (J : Matrix (Fin n) (Fin n) ℝ)
    {f g h : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    iphsPoissonBracket J f (fun y ↦ g y * h y) x =
      iphsPoissonBracket J f g x * h x + g x * iphsPoissonBracket J f h x := by
  simp only [iphsPoissonBracket_def]
  exact noncanonicalBracket_mul_right (fun _ ↦ J) hg hh

end PoissonBracketAlgebra

/-! ### Section 2.1: Affine energy balance and impedance-passivity obstruction -/

section AffineEnergyBalance

variable {n m : ℕ}

/-- Internal irreversible drift orthogonality: for skew-symmetric `J`,
$\nabla H(x) \cdot (\gamma(x, \nabla H(x))\{S, H\}_J(x)\,J\,\nabla H(x)) = 0$. -/
theorem dotProduct_grad_iphsInternalDrift {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.transpose = -J) (γ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (S H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    dotProduct (grad H x) (iphsInternalDrift J γ S H x) = 0 := by
  rw [iphsInternalDrift_def, dotProduct_smul, smul_eq_mul,
    dotProduct_mulVec_self_of_transpose_eq_neg hJ (grad H x), mul_zero]

/-- Internal irreversible drift orthogonality for a bundled `AffineIrreversiblePortHamiltonian`
structure `P`: $\nabla H(x) \cdot P.\mathrm{internalDrift}(x) = 0$. -/
theorem AffineIrreversiblePortHamiltonian.dotProduct_grad_H_internalDrift
    (P : AffineIrreversiblePortHamiltonian n m) (x : Fin n → ℝ) :
    dotProduct (grad P.H x) (P.internalDrift x) = 0 := by
  rw [P.internalDrift_def]
  exact dotProduct_grad_iphsInternalDrift P.skew_J P.γ P.S P.H x

/-- Pointwise directional energy balance for the unbundled affine-input drift `affineIPHSDrift`
when `J` is skew-symmetric. -/
theorem dotProduct_grad_affineIPHSDrift {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.transpose = -J) (γ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (S H : (Fin n → ℝ) → ℝ) (W : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    dotProduct (grad H x) (affineIPHSDrift J γ S H W g x u) =
      dotProduct (grad H x) (W x (grad H x) + (g x (grad H x)).mulVec u) := by
  rw [affineIPHSDrift_def, add_assoc, dotProduct_add,
    dotProduct_grad_iphsInternalDrift hJ γ S H x, zero_add]

/-- Pointwise directional energy balance for a bundled `AffineIrreversiblePortHamiltonian`
structure `P`: $\nabla H(x) \cdot P.\mathrm{drift}(x, u) = \nabla H(x) \cdot (W + g\,u)$. -/
theorem AffineIrreversiblePortHamiltonian.dotProduct_grad_H_drift
    (P : AffineIrreversiblePortHamiltonian n m) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    dotProduct (grad P.H x) (P.drift x u) =
      dotProduct (grad P.H x) (P.W x (grad P.H x) + (P.g x (grad P.H x)).mulVec u) := by
  rw [P.drift_def]
  exact dotProduct_grad_affineIPHSDrift P.skew_J P.γ P.S P.H P.W P.g x u

/-- Trajectory energy balance along any curve `x` solving `x'(t) = P.drift (x t) (u t)`:
the internal irreversible drift contributes zero power, leaving
$\nabla H(x(t)) \cdot (W(x(t), \nabla H(x(t))) + g(x(t), \nabla H(x(t)))\,u(t))$. -/
theorem AffineIrreversiblePortHamiltonian.hasDerivAt_energy_balance
    (P : AffineIrreversiblePortHamiltonian n m)
    {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} {t : ℝ}
    (hx : HasDerivAt x (P.drift (x t) (u t)) t) :
    HasDerivAt (P.H ∘ x)
      (dotProduct (grad P.H (x t))
        (P.W (x t) (grad P.H (x t)) + (P.g (x t) (grad P.H (x t))).mulVec (u t))) t := by
  rw [← P.dotProduct_grad_H_drift (x t) (u t)]
  exact hasDerivAt_comp_eq_dotProduct_grad ((P.smooth_H.differentiable (by simp)) (x t)) hx

/-- Derivative form of the trajectory energy balance for an `AffineIrreversiblePortHamiltonian`
structure `P`. -/
theorem AffineIrreversiblePortHamiltonian.deriv_H_eq
    (P : AffineIrreversiblePortHamiltonian n m)
    {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} {t : ℝ}
    (hx : HasDerivAt x (P.drift (x t) (u t)) t) :
    deriv (P.H ∘ x) t =
      dotProduct (grad P.H (x t))
        (P.W (x t) (grad P.H (x t)) + (P.g (x t) (grad P.H (x t))).mulVec (u t)) :=
  (P.hasDerivAt_energy_balance hx).deriv

/-- Obstruction to linear impedance supply: whenever
$\nabla H(x) \cdot W(x, \nabla H(x)) \neq 0$, no state-dependent conjugate output $y(x)$ can
express the energy supply rate as `dotProduct (y x) u` for all inputs `u`. -/
theorem AffineIrreversiblePortHamiltonian.not_exists_linear_supply_of_dotProduct_W_ne_zero
    (P : AffineIrreversiblePortHamiltonian n m) {x : Fin n → ℝ}
    (hW : dotProduct (grad P.H x) (P.W x (grad P.H x)) ≠ 0) :
    ¬ ∃ y : (Fin n → ℝ) → (Fin m → ℝ),
      ∀ u : Fin m → ℝ, dotProduct (grad P.H x) (P.drift x u) = dotProduct (y x) u := by
  rintro ⟨y, hy⟩
  have h0 := hy 0
  rw [P.dotProduct_grad_H_drift x 0, Matrix.mulVec_zero, add_zero, dotProduct_zero] at h0
  exact hW h0

/-- Obstruction to impedance passivity: whenever
$\nabla H(x) \cdot W(x, \nabla H(x)) > 0$, no state-dependent conjugate output $y(x)$ satisfies
the impedance-passivity bound $\nabla H(x) \cdot P.\mathrm{drift}(x, u) \le y(x) \cdot u$ for all
inputs `u`. -/
theorem AffineIrreversiblePortHamiltonian.not_exists_impedance_passive_of_dotProduct_W_pos
    (P : AffineIrreversiblePortHamiltonian n m) {x : Fin n → ℝ}
    (hW : 0 < dotProduct (grad P.H x) (P.W x (grad P.H x))) :
    ¬ ∃ y : (Fin n → ℝ) → (Fin m → ℝ),
      ∀ u : Fin m → ℝ, dotProduct (grad P.H x) (P.drift x u) ≤ dotProduct (y x) u := by
  rintro ⟨y, hy⟩
  have h0 := hy 0
  rw [P.dotProduct_grad_H_drift x 0, Matrix.mulVec_zero, add_zero, dotProduct_zero] at h0
  linarith

/-- Obstruction to linear impedance entropy supply: whenever
$\nabla S(x) \cdot W(x, \nabla H(x)) \neq 0$, the affine external entropy flow
$\nabla S(x) \cdot (W + g\,u)$ cannot be written as `dotProduct (y_S x) u` for any state-only map
`y_S`. -/
theorem
    AffineIrreversiblePortHamiltonian.not_exists_linear_entropy_supply_of_dotProduct_S_W_ne_zero
    (P : AffineIrreversiblePortHamiltonian n m) {x : Fin n → ℝ}
    (hSW : dotProduct (grad P.S x) (P.W x (grad P.H x)) ≠ 0) :
    ¬ ∃ yS : (Fin n → ℝ) → (Fin m → ℝ),
      ∀ u : Fin m → ℝ,
        dotProduct (grad P.S x) (P.W x (grad P.H x) + (P.g x (grad P.H x)).mulVec u) =
          dotProduct (yS x) u := by
  rintro ⟨yS, hyS⟩
  have h0 := hyS 0
  rw [Matrix.mulVec_zero, add_zero, dotProduct_zero] at h0
  exact hSW h0

end AffineEnergyBalance

/-! ### Section 2.1: Entropy balance and Second Principle of Thermodynamics -/

section AffineEntropyBalance

variable {n m : ℕ}

/-- Internal drift entropy production rate:
$\nabla S(x) \cdot \mathrm{iphsInternalDrift}(x) = \sigma_{\mathrm{int}}(x)$. -/
theorem dotProduct_grad_S_iphsInternalDrift (J : Matrix (Fin n) (Fin n) ℝ)
    (γ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (S H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    dotProduct (grad S x) (iphsInternalDrift J γ S H x) =
      internalEntropyProduction J γ S H x := by
  rw [iphsInternalDrift_def, internalEntropyProduction_def, dotProduct_smul, smul_eq_mul,
    ← iphsPoissonBracket_apply, mul_assoc, sq]

/-- Internal drift entropy production rate for a bundled `AffineIrreversiblePortHamiltonian`
structure `P`: $\nabla S(x) \cdot P.\mathrm{internalDrift}(x) =
P.\mathrm{internalEntropyProd}(x)$. -/
theorem AffineIrreversiblePortHamiltonian.dotProduct_grad_S_internalDrift
    (P : AffineIrreversiblePortHamiltonian n m) (x : Fin n → ℝ) :
    dotProduct (grad P.S x) (P.internalDrift x) = P.internalEntropyProd x := by
  rw [P.internalDrift_def, P.internalEntropyProd_def]
  exact dotProduct_grad_S_iphsInternalDrift P.J P.γ P.S P.H x

/-- Pointwise directional entropy balance for `affineIPHSDrift`, decomposing into internal entropy
production $\sigma_{\mathrm{int}}(x)$ plus external entropy flow
$\nabla S(x) \cdot (W + g\,u)$. -/
theorem dotProduct_grad_S_affineIPHSDrift (J : Matrix (Fin n) (Fin n) ℝ)
    (γ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (S H : (Fin n → ℝ) → ℝ)
    (W : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    dotProduct (grad S x) (affineIPHSDrift J γ S H W g x u) =
      internalEntropyProduction J γ S H x +
        dotProduct (grad S x) (W x (grad H x) + (g x (grad H x)).mulVec u) := by
  rw [affineIPHSDrift_def, add_assoc, dotProduct_add, dotProduct_grad_S_iphsInternalDrift]

/-- Pointwise directional entropy balance for a bundled `AffineIrreversiblePortHamiltonian`
structure `P`. -/
theorem AffineIrreversiblePortHamiltonian.dotProduct_grad_S_drift
    (P : AffineIrreversiblePortHamiltonian n m) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    dotProduct (grad P.S x) (P.drift x u) =
      P.internalEntropyProd x +
        dotProduct (grad P.S x) (P.W x (grad P.H x) + (P.g x (grad P.H x)).mulVec u) := by
  rw [P.drift_def, P.internalEntropyProd_def]
  exact dotProduct_grad_S_affineIPHSDrift P.J P.γ P.S P.H P.W P.g x u

/-- Trajectory entropy balance along any curve `x` solving `x'(t) = P.drift (x t) (u t)`:
$(d/dt)(S \circ x)(t) = \sigma_{\mathrm{int}}(x(t)) + \nabla S(x(t)) \cdot (W + g\,u(t))$. -/
theorem AffineIrreversiblePortHamiltonian.hasDerivAt_entropy_balance
    (P : AffineIrreversiblePortHamiltonian n m)
    {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} {t : ℝ}
    (hx : HasDerivAt x (P.drift (x t) (u t)) t) :
    HasDerivAt (P.S ∘ x)
      (P.internalEntropyProd (x t) +
        dotProduct (grad P.S (x t))
          (P.W (x t) (grad P.H (x t)) + (P.g (x t) (grad P.H (x t))).mulVec (u t))) t := by
  rw [← P.dotProduct_grad_S_drift (x t) (u t)]
  exact hasDerivAt_comp_eq_dotProduct_grad ((P.smooth_S.differentiable (by simp)) (x t)) hx

/-- Derivative form of the trajectory entropy balance for an `AffineIrreversiblePortHamiltonian`
structure `P`. -/
theorem AffineIrreversiblePortHamiltonian.deriv_S_eq
    (P : AffineIrreversiblePortHamiltonian n m)
    {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} {t : ℝ}
    (hx : HasDerivAt x (P.drift (x t) (u t)) t) :
    deriv (P.S ∘ x) t =
      P.internalEntropyProd (x t) +
        dotProduct (grad P.S (x t))
          (P.W (x t) (grad P.H (x t)) + (P.g (x t) (grad P.H (x t))).mulVec (u t)) :=
  (P.hasDerivAt_entropy_balance hx).deriv

/-- Second Principle nonnegativity of internal entropy production $\sigma_{\mathrm{int}}(x) \ge 0$
for any `AffineIrreversiblePortHamiltonian` structure `P`. -/
theorem AffineIrreversiblePortHamiltonian.internalEntropyProd_nonneg
    (P : AffineIrreversiblePortHamiltonian n m) (x : Fin n → ℝ) :
    0 ≤ P.internalEntropyProd x := by
  rw [P.internalEntropyProd_def, internalEntropyProduction_def, ← P.bracket_def]
  exact mul_nonneg (P.pos_γ x).le (sq_nonneg _)

/-- Equilibrium characterization of internal entropy production: because `P.pos_γ` enforces strict
positivity $\gamma(x, \nabla H(x)) > 0$, $\sigma_{\mathrm{int}}(x) = 0$ if and only if the driving
bracket $\{S, H\}_J(x) = 0$. -/
theorem AffineIrreversiblePortHamiltonian.internalEntropyProd_eq_zero_iff
    (P : AffineIrreversiblePortHamiltonian n m) (x : Fin n → ℝ) :
    P.internalEntropyProd x = 0 ↔ P.bracket x = 0 := by
  rw [P.internalEntropyProd_def, internalEntropyProduction_def, ← P.bracket_def, mul_eq_zero,
    sq_eq_zero_iff]
  exact or_iff_right (P.pos_γ x).ne'

/-- Strict positivity of internal entropy production: $\sigma_{\mathrm{int}}(x) > 0$ if and only
if the driving force $\{S, H\}_J(x) \neq 0$. -/
theorem AffineIrreversiblePortHamiltonian.internalEntropyProd_pos_iff
    (P : AffineIrreversiblePortHamiltonian n m) (x : Fin n → ℝ) :
    0 < P.internalEntropyProd x ↔ P.bracket x ≠ 0 := by
  constructor
  · intro hpos hbr
    rw [← P.internalEntropyProd_eq_zero_iff] at hbr
    linarith
  · intro hne
    rw [P.internalEntropyProd_def, internalEntropyProduction_def, ← P.bracket_def]
    exact mul_pos (P.pos_γ x) (sq_pos_of_ne_zero hne)

/-- Equilibrium stagnation of internal drift: if $\sigma_{\mathrm{int}}(x) = 0$, then no internal
irreversible phenomenon takes place (`P.internalDrift x = 0`). -/
theorem AffineIrreversiblePortHamiltonian.internalDrift_eq_zero_of_internalEntropyProd_eq_zero
    (P : AffineIrreversiblePortHamiltonian n m) {x : Fin n → ℝ}
    (hx : P.internalEntropyProd x = 0) :
    P.internalDrift x = 0 := by
  have hbr : P.bracket x = 0 := (P.internalEntropyProd_eq_zero_iff x).mp hx
  rw [P.internalDrift_def, iphsInternalDrift_def, ← P.bracket_def, hbr, mul_zero, zero_smul]

/-- Isolated Second Principle entropy increase along the internal drift `P.internalDrift`:
$(d/dt)(S \circ x)(t) = \sigma_{\mathrm{int}}(x(t))$. -/
theorem AffineIrreversiblePortHamiltonian.hasDerivAt_S_internalDrift
    (P : AffineIrreversiblePortHamiltonian n m) {x : ℝ → Fin n → ℝ} {t : ℝ}
    (hx : HasDerivAt x (P.internalDrift (x t)) t) :
    HasDerivAt (P.S ∘ x) (P.internalEntropyProd (x t)) t := by
  rw [← P.dotProduct_grad_S_internalDrift (x t)]
  exact hasDerivAt_comp_eq_dotProduct_grad ((P.smooth_S.differentiable (by simp)) (x t)) hx

/-- Isolated Second Principle nonnegativity along the internal drift `P.internalDrift`:
$0 \le (d/dt)(S \circ x)(t)$. -/
theorem AffineIrreversiblePortHamiltonian.deriv_S_internalDrift_nonneg
    (P : AffineIrreversiblePortHamiltonian n m) {x : ℝ → Fin n → ℝ} {t : ℝ}
    (hx : HasDerivAt x (P.internalDrift (x t)) t) :
    0 ≤ deriv (P.S ∘ x) t := by
  rw [(P.hasDerivAt_S_internalDrift hx).deriv]
  exact P.internalEntropyProd_nonneg (x t)

/-- Energy conservation along the unforced internal drift `P.internalDrift`:
$(d/dt)(H \circ x)(t) = 0$. -/
theorem AffineIrreversiblePortHamiltonian.hasDerivAt_H_internalDrift
    (P : AffineIrreversiblePortHamiltonian n m) {x : ℝ → Fin n → ℝ} {t : ℝ}
    (hx : HasDerivAt x (P.internalDrift (x t)) t) :
    HasDerivAt (P.H ∘ x) 0 t := by
  rw [← P.dotProduct_grad_H_internalDrift (x t)]
  exact hasDerivAt_comp_eq_dotProduct_grad ((P.smooth_H.differentiable (by simp)) (x t)) hx

end AffineEntropyBalance

/-! ### Section 3.1: Port maps for reversible Port-Hamiltonian Systems -/

section ReversiblePortMaps

variable {n m : ℕ}

/-- Extended reversible Hamiltonian drift on `(Fin n → ℝ) × (Fin m → ℝ)` induced by the tensor
map $\Lambda = \mathrm{extendedPortLinearMap}(J(x), g(x))$ acting on partial gradients of the
separable total Hamiltonian $H_{\mathrm{tot}}(x, \xi) = H(x) + H_c(\xi)$. -/
noncomputable def extendedReversibleDrift
    (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (H : (Fin n → ℝ) → ℝ) (Hc : (Fin m → ℝ) → ℝ)
    (z : (Fin n → ℝ) × (Fin m → ℝ)) : (Fin n → ℝ) × (Fin m → ℝ) :=
  extendedPortLinearMap (J z.1) (g z.1)
    (grad (fun x ↦ separableObservable H Hc (x, z.2)) z.1,
      grad (fun ξ ↦ separableObservable H Hc (z.1, ξ)) z.2)

/-- Definitional expansion of `extendedReversibleDrift` via `Dynamics.extendedPortLinearMap` and
`Dynamics.separableObservable`. -/
theorem extendedReversibleDrift_def
    (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (H : (Fin n → ℝ) → ℝ) (Hc : (Fin m → ℝ) → ℝ)
    (z : (Fin n → ℝ) × (Fin m → ℝ)) :
    extendedReversibleDrift J g H Hc z =
      extendedPortLinearMap (J z.1) (g z.1)
        (grad (fun x ↦ separableObservable H Hc (x, z.2)) z.1,
          grad (fun ξ ↦ separableObservable H Hc (z.1, ξ)) z.2) := by rfl

/-- Explicit coordinate formula for `extendedReversibleDrift`. -/
theorem extendedReversibleDrift_eq
    (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (H : (Fin n → ℝ) → ℝ) (Hc : (Fin m → ℝ) → ℝ)
    (z : (Fin n → ℝ) × (Fin m → ℝ)) :
    extendedReversibleDrift J g H Hc z =
      ((J z.1).mulVec (grad H z.1) + (g z.1).mulVec (grad Hc z.2),
        -(g z.1).transpose.mulVec (grad H z.1)) := by
  rw [extendedReversibleDrift_def, grad_separableObservable_fst, grad_separableObservable_snd,
    extendedPortLinearMap_apply]

@[simp, grind =] theorem extendedReversibleDrift_apply
    (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (H : (Fin n → ℝ) → ℝ) (Hc : (Fin m → ℝ) → ℝ)
    (z : (Fin n → ℝ) × (Fin m → ℝ)) :
    extendedReversibleDrift J g H Hc z =
      ((J z.1).mulVec (grad H z.1) + (g z.1).mulVec (grad Hc z.2),
        -(g z.1).transpose.mulVec (grad H z.1)) :=
  extendedReversibleDrift_eq J g H Hc z

/-- State-space velocity component of `extendedReversibleDrift`. -/
@[grind =] theorem extendedReversibleDrift_fst
    (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (H : (Fin n → ℝ) → ℝ) (Hc : (Fin m → ℝ) → ℝ)
    (z : (Fin n → ℝ) × (Fin m → ℝ)) :
    (extendedReversibleDrift J g H Hc z).1 =
      (J z.1).mulVec (grad H z.1) + (g z.1).mulVec (grad Hc z.2) := by
  rw [extendedReversibleDrift_eq]

/-- Environment-space velocity component of `extendedReversibleDrift`. -/
@[grind =] theorem extendedReversibleDrift_snd
    (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (H : (Fin n → ℝ) → ℝ) (Hc : (Fin m → ℝ) → ℝ)
    (z : (Fin n → ℝ) × (Fin m → ℝ)) :
    (extendedReversibleDrift J g H Hc z).2 =
      -(g z.1).transpose.mulVec (grad H z.1) := by
  rw [extendedReversibleDrift_eq]

/-- Block-matrix action of `Dynamics.extendedPortMatrix (J z.1) (g z.1)` on the partial gradients
of `separableObservable H Hc` reproduces the components of `extendedReversibleDrift`. -/
theorem extendedPortMatrix_mulVec_grad_separable
    (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (H : (Fin n → ℝ) → ℝ) (Hc : (Fin m → ℝ) → ℝ)
    (z : (Fin n → ℝ) × (Fin m → ℝ)) :
    (extendedPortMatrix (J z.1) (g z.1)).mulVec
        (Sum.elim (grad (fun x ↦ separableObservable H Hc (x, z.2)) z.1)
          (grad (fun ξ ↦ separableObservable H Hc (z.1, ξ)) z.2)) =
      Sum.elim (extendedReversibleDrift J g H Hc z).1
        (extendedReversibleDrift J g H Hc z).2 := by
  rw [grad_separableObservable_fst, grad_separableObservable_snd, extendedReversibleDrift_fst,
    extendedReversibleDrift_snd]
  ext (i | k)
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, extendedPortMatrix_inl_inl,
      extendedPortMatrix_inl_inr, Sum.elim_inl, Sum.elim_inr, Pi.add_apply]
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, extendedPortMatrix_inr_inl,
      extendedPortMatrix_inr_inr, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero,
      add_zero, Pi.neg_apply, Matrix.transpose_apply, neg_mul, Finset.sum_neg_distrib]

/-- Conservation of a general separable Hamiltonian `separableObservable H Hc` along any
trajectory `(x t, ξ t)` of `extendedReversibleDrift` when `J (x t)` is skew-symmetric and `H`,
`Hc` are differentiable at `x t` and `ξ t` respectively. -/
theorem hasDerivAt_separableObservable_extendedReversibleDrift
    {J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {H : (Fin n → ℝ) → ℝ} {Hc : (Fin m → ℝ) → ℝ}
    {x : ℝ → Fin n → ℝ} {ξ : ℝ → Fin m → ℝ} {t : ℝ}
    (hJ : (J (x t)).transpose = -J (x t))
    (hH : DifferentiableAt ℝ H (x t)) (hHc : DifferentiableAt ℝ Hc (ξ t))
    (hx : HasDerivAt x (extendedReversibleDrift J g H Hc (x t, ξ t)).1 t)
    (hξ : HasDerivAt ξ (extendedReversibleDrift J g H Hc (x t, ξ t)).2 t) :
    HasDerivAt (fun s ↦ separableObservable H Hc (x s, ξ s)) 0 t := by
  have hx1 : HasDerivAt (fun s ↦ H (x s))
      (dotProduct (grad H (x t)) ((g (x t)).mulVec (grad Hc (ξ t)))) t := by
    have hdot : dotProduct (grad H (x t)) (extendedReversibleDrift J g H Hc (x t, ξ t)).1 =
        dotProduct (grad H (x t)) ((g (x t)).mulVec (grad Hc (ξ t))) := by
      rw [extendedReversibleDrift_fst, dotProduct_add,
        dotProduct_mulVec_self_of_transpose_eq_neg hJ (grad H (x t)), zero_add]
    rw [← hdot]
    exact hasDerivAt_comp_eq_dotProduct_grad hH hx
  have hξ1 : HasDerivAt (fun s ↦ Hc (ξ s))
      (dotProduct (grad Hc (ξ t)) (-(g (x t)).transpose.mulVec (grad H (x t)))) t := by
    rw [← extendedReversibleDrift_snd J g H Hc (x t, ξ t)]
    exact hasDerivAt_comp_eq_dotProduct_grad hHc hξ
  have hsum : dotProduct (grad H (x t)) ((g (x t)).mulVec (grad Hc (ξ t))) +
      dotProduct (grad Hc (ξ t)) (-(g (x t)).transpose.mulVec (grad H (x t))) = 0 := by
    rw [Matrix.dotProduct_mulVec, dotProduct_neg, Matrix.mulVec_transpose,
      dotProduct_comm (grad Hc (ξ t)), add_neg_cancel]
  have hfn : (fun s ↦ separableObservable H Hc (x s, ξ s)) = fun s ↦ H (x s) + Hc (ξ s) :=
    funext fun s ↦ separableObservable_apply H Hc (x s, ξ s)
  rw [hfn, ← hsum]
  exact hx1.add hξ1

/-- Non-Jacobi pseudo-Poisson witness in dimension `n = 3`: there exists a state-dependent
skew-symmetric operator field `J` on `Fin 3 → ℝ` whose extended block matrix
`extendedPortMatrix (J x) (g x)` is skew-symmetric everywhere for every port dimension `m` and
coupling field `g`, while `J` itself fails the Jacobi identity. -/
theorem exists_skewSymmetric_not_satisfiesJacobiIdentity :
    ∃ J : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ,
      IsSkewSymmetricOperatorField J ∧
        (∀ (m : ℕ) (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin m) ℝ) (x : Fin 3 → ℝ),
          (extendedPortMatrix (J x) (g x)).transpose = -extendedPortMatrix (J x) (g x)) ∧
        ¬ SatisfiesJacobiIdentity J := by
  rcases exists_isSkewSymmetricOperatorField_not_satisfiesJacobiIdentity with ⟨J, hJ, hJac⟩
  exact ⟨J, hJ, fun _ g x ↦ extendedPortMatrix_transpose_of_skew (hJ x), hJac⟩

/-- Identification of the linear environment potential in `totalPortHamiltonian` with the linear
equivalence `Dynamics.linearPortPotentialEquiv`. -/
theorem totalPortHamiltonian_eq_linearPortPotentialEquiv
    (H : (Fin n → ℝ) → ℝ) (u : Fin m → ℝ) (x : Fin n → ℝ) (ξ : Fin m → ℝ) :
    totalPortHamiltonian H u (x, ξ) = H x + linearPortPotentialEquiv m u ξ := by
  rw [totalPortHamiltonian_apply, linearPortPotentialEquiv_apply]

/-- Gradient of the linear functional `linearPortPotentialEquiv m u` at any `ξ` equals `u`. -/
theorem grad_linearPortPotentialEquiv (u ξ : Fin m → ℝ) :
    grad (fun η ↦ linearPortPotentialEquiv m u η) ξ = u := by
  have hfn : (fun η ↦ linearPortPotentialEquiv m u η) = linearPortPotential u :=
    funext fun η ↦ by rw [linearPortPotentialEquiv_apply, linearPortPotential_apply]
  rw [hfn, grad_linearPortPotential]

/-- Restricting the environment Hamiltonian `Hc` to the linear potential family
`linearPortPotential u` reduces `extendedReversibleDrift J g H (linearPortPotential u) (x, ξ)`
to `(losslessPortDrift J g H x u, -portOutput g H x)` independently of `ξ`. -/
theorem extendedReversibleDrift_linearPortPotential
    (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (u ξ : Fin m → ℝ) :
    extendedReversibleDrift J g H (linearPortPotential u) (x, ξ) =
      (losslessPortDrift J g H x u, -portOutput g H x) := by
  rw [extendedReversibleDrift_def]
  exact extendedPortLinearMap_grad_separable_linear J g H x u ξ

/-- Variant of `extendedReversibleDrift_linearPortPotential` written with the linear functional
`linearPortPotentialEquiv m u`. -/
theorem extendedReversibleDrift_linearPortPotentialEquiv
    (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (u ξ : Fin m → ℝ) :
    extendedReversibleDrift J g H (fun η ↦ linearPortPotentialEquiv m u η) (x, ξ) =
      (losslessPortDrift J g H x u, -portOutput g H x) := by
  have hfn : (fun η ↦ linearPortPotentialEquiv m u η) = linearPortPotential u :=
    funext fun η ↦ by rw [linearPortPotentialEquiv_apply, linearPortPotential_apply]
  rw [hfn]
  exact extendedReversibleDrift_linearPortPotential J g H x u ξ

/-- Extended-matrix formulation for a bundled lossless `Dynamics.PortHamiltonian` structure `P`:
multiplying `extendedPortMatrix (P.J x) (P.g x)` by `Sum.elim (grad P.H x) u` produces
`Sum.elim (P.drift x u) (-P.output x)`. -/
theorem reversiblePortHamiltonian_matrix_eq (P : PortHamiltonian n m)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    (extendedPortMatrix (P.J x) (P.g x)).mulVec (Sum.elim (grad P.H x) u) =
      Sum.elim (P.drift x u) (-P.output x) := by
  rw [P.drift_def, P.output_def]
  exact extendedPortMatrix_mulVec_elim P.J P.g P.H x u

/-- Port-bundle linear-map formulation for a bundled lossless `Dynamics.PortHamiltonian` structure
`P`: `Π(grad P.H x, u) = (P.drift x u, P.output x)`. -/
theorem reversiblePortHamiltonian_bundle_eq (P : PortHamiltonian n m)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    portBundleLinearMap (P.J x) (P.g x) (grad P.H x, u) = (P.drift x u, P.output x) := by
  rw [P.drift_def, P.output_def]
  exact portBundleLinearMap_grad P.J P.g P.H x u

/-- Extended-tensor formulation $\Lambda(\nabla H(x), u) = (\dot{x}, -y)$ for a bundled lossless
`Dynamics.PortHamiltonian` structure `P`. -/
theorem reversiblePortHamiltonian_extendedLinearMap_eq (P : PortHamiltonian n m)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    extendedPortLinearMap (P.J x) (P.g x) (grad P.H x, u) = (P.drift x u, -P.output x) := by
  rw [extendedPortLinearMap_apply, P.drift_def, losslessPortDrift_def, P.output_def,
    portOutput_def]

/-- Lossless energy balance along any trajectory of a bundled `Dynamics.PortHamiltonian` structure
`P`: $(d/dt)(P.H \circ x)(t) = P.\mathrm{output}(x(t)) \cdot u(t)$. -/
theorem reversiblePortHamiltonian_energy_balance (P : PortHamiltonian n m)
    {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} {t : ℝ}
    (hx : HasDerivAt x (P.drift (x t) (u t)) t) :
    HasDerivAt (P.H ∘ x) (dotProduct (P.output (x t)) (u t)) t :=
  P.hasDerivAt_energy_balance hx

/-- Impedance-passive lossless power conservation for a bundled `Dynamics.PortHamiltonian`
structure `P`: `deriv (P.H ∘ x) t - dotProduct (P.output (x t)) (u t) = 0`. -/
theorem reversiblePortHamiltonian_deriv_sub_supply_eq_zero (P : PortHamiltonian n m)
    {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} {t : ℝ}
    (hx : HasDerivAt x (P.drift (x t) (u t)) t) :
    deriv (P.H ∘ x) t - dotProduct (P.output (x t)) (u t) = 0 := by
  rw [(P.hasDerivAt_energy_balance hx).deriv, sub_self]

end ReversiblePortMaps

end Papers.arxiv_2302_09026
