module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emilian Bulgariu, Ionel-Dumitrel Ghiba,
   Hassam Khan, Patrizio Neff, "Rayleigh waves in isotropic elastic materials with micro-voids",
   arXiv:2309.16147 (v1), https://arxiv.org/abs/2309.16147. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_16147.Defs
public import Papers.arxiv_2309_16147.LimitingSpeed
public import Papers.arxiv_2309_16147.RiccatiAnalysis

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Half-Space Boundary Conditions, Rayleigh Ansatz, and 3D Wave Reconstruction

This module formalizes Sections 4, 6.1, and 7.1 of `arXiv:2309.16147v1` (`waves-voids.tex`) under
standard Lean axioms:

1. **Section 4**: the half-space `Σ = {x | 0 ≤ x 1}`, traction-free boundary
   conditions `IsTractionFreeHalfSpaceBC` (`\eqref{03}`, repaired from `σ_{i3}` to `σ_{i2}`),
   far-field decay `IsHalfSpaceDecay` (`\eqref{04}`), and equivalence of the plane-strain
   reduction (`\eqref{ansatz1}`, `\eqref{x6}` repaired, `\eqref{x17}`) with `IsVoidPDESolution`
   and `IsTractionFreeHalfSpaceBC` for `C²` plane-strain fields.
2. **Section 6.1**: the Rayleigh wave ansatz `rayleighAnsatzDisp` /
   `rayleighAnsatzVoid` (`\eqref{x5}`), raw and mass-normalized second-order ODE systems
   `IsRawRayleighODE` / `IsRawRayleighBC` (`\eqref{11}`) and `IsNormRayleighODE` /
   `IsNormRayleighBC` (`\eqref{n11}`), componentwise explicit equivalence, PDE/BC satisfaction
   for `C²` ODE solutions, and congruence equivalence under `rawInertiaSqrt`.
3. **Section 7.1 (`\eqref{08}`–`\eqref{12}`)**: the exponential Riccati profile
   `expRayleighProfile`, proof that it solves `IsNormRayleighODE` and `IsNormRayleighBC` iff
   `voidImpedanceMatrix k v *ᵥ y₀ = 0`, and full 3D half-space Rayleigh wave reconstruction
   `rayleighWave_of_secular_kernel` from any nontrivial secular kernel vector.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_16147

open Filter Matrix PaperLib.Analysis.PDE
open scoped ComplexOrder Matrix

private lemma forall_fin3 {P : Fin 3 → Prop} : (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

/-! ### Section 4: Half-Space, Boundary Conditions, Decay, and Plane-Strain Reduction -/

/-- Elastic half-space `Σ = {(x₁, x₂, x₃) ∈ ℝ³ | x₂ ≥ 0}` (`waves-voids.tex:619`). -/
def halfSpace : Set (EuclideanSpace ℝ (Fin 3)) := {x | 0 ≤ x 1}

theorem halfSpace_def : halfSpace = {x : EuclideanSpace ℝ (Fin 3) | 0 ≤ x 1} := by rfl

@[simp] theorem mem_halfSpace_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ halfSpace ↔ 0 ≤ x 1 := by rfl

namespace MicroVoidsMedium

variable (M : MicroVoidsMedium)

/-- Traction-free half-space boundary conditions on `x₂ = 0` (`\eqref{03}`, repaired from
`σ_{i3}` to `σ_{i2}`): `σ · e₂ = 0` and `h₂ = 0` for all `t : ℝ`. -/
def IsTractionFreeHalfSpaceBC
    (u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (ζ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ), x 1 = 0 →
    M.voidForceStress (fun y ↦ u y t) (fun y ↦ ζ y t) x *ᵥ ![0, 1, 0] = 0 ∧
      M.voidMicroStress (fun y ↦ ζ y t) x 1 = 0

theorem isTractionFreeHalfSpaceBC_def
    (u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (ζ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) :
    M.IsTractionFreeHalfSpaceBC u ζ ↔
      ∀ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ), x 1 = 0 →
        M.voidForceStress (fun y ↦ u y t) (fun y ↦ ζ y t) x *ᵥ ![0, 1, 0] = 0 ∧
          M.voidMicroStress (fun y ↦ ζ y t) x 1 = 0 := by rfl

@[simp] theorem isTractionFreeHalfSpaceBC_iff
    (u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (ζ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) :
    M.IsTractionFreeHalfSpaceBC u ζ ↔
      ∀ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ), x 1 = 0 →
        M.voidForceStress (fun y ↦ u y t) (fun y ↦ ζ y t) x *ᵥ ![0, 1, 0] = 0 ∧
          M.voidMicroStress (fun y ↦ ζ y t) x 1 = 0 := by rfl

/-- Entrywise characterization of `IsTractionFreeHalfSpaceBC`: `σ_{i2} = 0` for all `i` and
`h₂ = 0` at `x₂ = 0`. -/
theorem isTractionFreeHalfSpaceBC_iff_entries
    (u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (ζ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) :
    M.IsTractionFreeHalfSpaceBC u ζ ↔
      ∀ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ), x 1 = 0 →
        (∀ i : Fin 3,
          M.voidForceStress (fun y ↦ u y t) (fun y ↦ ζ y t) x i 1 = 0) ∧
        M.voidMicroStress (fun y ↦ ζ y t) x 1 = 0 := by
  rw [isTractionFreeHalfSpaceBC_iff]
  refine forall₃_congr fun x t _ ↦ and_congr ?_ Iff.rfl
  have hmul : ∀ (A : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3), (A *ᵥ ![0, 1, 0]) i = A i 1 :=
    fun A i ↦ by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  exact ⟨fun h i ↦ (hmul _ i).symm.trans (congrFun h i),
    fun h ↦ funext fun i ↦ (hmul _ i).trans (h i)⟩

/-- Far-field attenuation as `x₂ → ∞` (`\eqref{04}`): `u₁, u₂, ζ, σ₁₂, σ₂₁, σ₂₂, h₂ → 0`
for every `x₁, x₃ ∈ ℝ` and `t ≥ 0`. -/
def IsHalfSpaceDecay
    (u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (ζ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) : Prop :=
  ∀ x₁ x₃ t : ℝ, 0 ≤ t →
    let p : ℝ → EuclideanSpace ℝ (Fin 3) := fun x₂ ↦ WithLp.toLp 2 ![x₁, x₂, x₃]
    Tendsto (fun x₂ ↦ u (p x₂) t 0) atTop (nhds 0) ∧
      Tendsto (fun x₂ ↦ u (p x₂) t 1) atTop (nhds 0) ∧
      Tendsto (fun x₂ ↦ ζ (p x₂) t) atTop (nhds 0) ∧
      Tendsto (fun x₂ ↦ M.voidForceStress (fun y ↦ u y t) (fun y ↦ ζ y t) (p x₂) 0 1)
        atTop (nhds 0) ∧
      Tendsto (fun x₂ ↦ M.voidForceStress (fun y ↦ u y t) (fun y ↦ ζ y t) (p x₂) 1 0)
        atTop (nhds 0) ∧
      Tendsto (fun x₂ ↦ M.voidForceStress (fun y ↦ u y t) (fun y ↦ ζ y t) (p x₂) 1 1)
        atTop (nhds 0) ∧
      Tendsto (fun x₂ ↦ M.voidMicroStress (fun y ↦ ζ y t) (p x₂) 1) atTop (nhds 0)

theorem isHalfSpaceDecay_def
    (u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (ζ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) :
    M.IsHalfSpaceDecay u ζ ↔
      ∀ x₁ x₃ t : ℝ, 0 ≤ t →
        let p : ℝ → EuclideanSpace ℝ (Fin 3) := fun x₂ ↦ WithLp.toLp 2 ![x₁, x₂, x₃]
        Tendsto (fun x₂ ↦ u (p x₂) t 0) atTop (nhds 0) ∧
          Tendsto (fun x₂ ↦ u (p x₂) t 1) atTop (nhds 0) ∧
          Tendsto (fun x₂ ↦ ζ (p x₂) t) atTop (nhds 0) ∧
          Tendsto (fun x₂ ↦ M.voidForceStress (fun y ↦ u y t) (fun y ↦ ζ y t) (p x₂) 0 1)
            atTop (nhds 0) ∧
          Tendsto (fun x₂ ↦ M.voidForceStress (fun y ↦ u y t) (fun y ↦ ζ y t) (p x₂) 1 0)
            atTop (nhds 0) ∧
          Tendsto (fun x₂ ↦ M.voidForceStress (fun y ↦ u y t) (fun y ↦ ζ y t) (p x₂) 1 1)
            atTop (nhds 0) ∧
          Tendsto (fun x₂ ↦ M.voidMicroStress (fun y ↦ ζ y t) (p x₂) 1) atTop (nhds 0) := by
  rfl

@[simp] theorem isHalfSpaceDecay_iff
    (u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (ζ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) :
    M.IsHalfSpaceDecay u ζ ↔
      ∀ x₁ x₃ t : ℝ, 0 ≤ t →
        let p : ℝ → EuclideanSpace ℝ (Fin 3) := fun x₂ ↦ WithLp.toLp 2 ![x₁, x₂, x₃]
        Tendsto (fun x₂ ↦ u (p x₂) t 0) atTop (nhds 0) ∧
          Tendsto (fun x₂ ↦ u (p x₂) t 1) atTop (nhds 0) ∧
          Tendsto (fun x₂ ↦ ζ (p x₂) t) atTop (nhds 0) ∧
          Tendsto (fun x₂ ↦ M.voidForceStress (fun y ↦ u y t) (fun y ↦ ζ y t) (p x₂) 0 1)
            atTop (nhds 0) ∧
          Tendsto (fun x₂ ↦ M.voidForceStress (fun y ↦ u y t) (fun y ↦ ζ y t) (p x₂) 1 0)
            atTop (nhds 0) ∧
          Tendsto (fun x₂ ↦ M.voidForceStress (fun y ↦ u y t) (fun y ↦ ζ y t) (p x₂) 1 1)
            atTop (nhds 0) ∧
          Tendsto (fun x₂ ↦ M.voidMicroStress (fun y ↦ ζ y t) (p x₂) 1) atTop (nhds 0) := by
  rfl

end MicroVoidsMedium

/-- Plane-strain 3D displacement field `u(x₁, x₂, x₃, t) = (u₁(x₁, x₂, t), u₂(x₁, x₂, t), 0)`
(`\eqref{ansatz1}`). -/
def planeStrainDisp (u₁ u₂ : ℝ → ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![u₁ (x 0) (x 1) t, u₂ (x 0) (x 1) t, 0]

theorem planeStrainDisp_def (u₁ u₂ : ℝ → ℝ → ℝ → ℝ) :
    planeStrainDisp u₁ u₂ =
      fun (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) ↦
        WithLp.toLp 2 ![u₁ (x 0) (x 1) t, u₂ (x 0) (x 1) t, 0] := by rfl

@[simp] theorem planeStrainDisp_apply (u₁ u₂ : ℝ → ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (i : Fin 3) :
    planeStrainDisp u₁ u₂ x t i = (![u₁ (x 0) (x 1) t, u₂ (x 0) (x 1) t, 0]) i := by rfl

/-- Plane-strain 3D micro-void volume-fraction field `ζ(x₁, x₂, x₃, t) = ζ(x₁, x₂, t)`
(`\eqref{ansatz1}`). -/
def planeStrainVoid (ζ : ℝ → ℝ → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  ζ (x 0) (x 1) t

theorem planeStrainVoid_def (ζ : ℝ → ℝ → ℝ → ℝ) :
    planeStrainVoid ζ = fun (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) ↦ ζ (x 0) (x 1) t := by rfl

@[simp] theorem planeStrainVoid_apply (ζ : ℝ → ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    planeStrainVoid ζ x t = ζ (x 0) (x 1) t := by rfl

namespace MicroVoidsMedium

variable (M : MicroVoidsMedium)

/-- Plane-strain coupled PDE system `\eqref{x6}` (`waves-voids.tex:646–650`, repairing the
typographical slip `∂u₁/∂x₂` at the end of line 649 to `∂u₂/∂x₂`). -/
def IsPlaneStrainVoidPDESolution (u₁ u₂ ζ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ x₁ x₂ t : ℝ,
    (M.lamE + 2 * M.μe) * deriv (deriv (fun s ↦ u₁ s x₂ t)) x₁ +
      (M.lamE + M.μe) * deriv (fun y₂ ↦ deriv (fun y₁ ↦ u₂ y₁ y₂ t) x₁) x₂ +
      M.μe * deriv (deriv (fun s ↦ u₁ x₁ s t)) x₂ +
      M.β * deriv (fun s ↦ ζ s x₂ t) x₁ =
      M.ρ₀ * deriv (deriv (fun s ↦ u₁ x₁ x₂ s)) t) ∧
  (∀ x₁ x₂ t : ℝ,
    M.μe * deriv (deriv (fun s ↦ u₂ s x₂ t)) x₁ +
      (M.lamE + M.μe) * deriv (fun y₂ ↦ deriv (fun y₁ ↦ u₁ y₁ y₂ t) x₁) x₂ +
      (M.lamE + 2 * M.μe) * deriv (deriv (fun s ↦ u₂ x₁ s t)) x₂ +
      M.β * deriv (fun s ↦ ζ x₁ s t) x₂ =
      M.ρ₀ * deriv (deriv (fun s ↦ u₂ x₁ x₂ s)) t) ∧
  (∀ x₁ x₂ t : ℝ,
    M.α * (deriv (deriv (fun s ↦ ζ s x₂ t)) x₁ + deriv (deriv (fun s ↦ ζ x₁ s t)) x₂) -
      M.ξ * ζ x₁ x₂ t -
      M.β * (deriv (fun s ↦ u₁ s x₂ t) x₁ + deriv (fun s ↦ u₂ x₁ s t) x₂) =
      M.ρ₀ * M.ϰ * deriv (deriv (fun s ↦ ζ x₁ x₂ s)) t)

theorem isPlaneStrainVoidPDESolution_def (u₁ u₂ ζ : ℝ → ℝ → ℝ → ℝ) :
    M.IsPlaneStrainVoidPDESolution u₁ u₂ ζ ↔
      (∀ x₁ x₂ t : ℝ,
        (M.lamE + 2 * M.μe) * deriv (deriv (fun s ↦ u₁ s x₂ t)) x₁ +
          (M.lamE + M.μe) * deriv (fun y₂ ↦ deriv (fun y₁ ↦ u₂ y₁ y₂ t) x₁) x₂ +
          M.μe * deriv (deriv (fun s ↦ u₁ x₁ s t)) x₂ +
          M.β * deriv (fun s ↦ ζ s x₂ t) x₁ =
          M.ρ₀ * deriv (deriv (fun s ↦ u₁ x₁ x₂ s)) t) ∧
      (∀ x₁ x₂ t : ℝ,
        M.μe * deriv (deriv (fun s ↦ u₂ s x₂ t)) x₁ +
          (M.lamE + M.μe) * deriv (fun y₂ ↦ deriv (fun y₁ ↦ u₁ y₁ y₂ t) x₁) x₂ +
          (M.lamE + 2 * M.μe) * deriv (deriv (fun s ↦ u₂ x₁ s t)) x₂ +
          M.β * deriv (fun s ↦ ζ x₁ s t) x₂ =
          M.ρ₀ * deriv (deriv (fun s ↦ u₂ x₁ x₂ s)) t) ∧
      (∀ x₁ x₂ t : ℝ,
        M.α * (deriv (deriv (fun s ↦ ζ s x₂ t)) x₁ + deriv (deriv (fun s ↦ ζ x₁ s t)) x₂) -
          M.ξ * ζ x₁ x₂ t -
          M.β * (deriv (fun s ↦ u₁ s x₂ t) x₁ + deriv (fun s ↦ u₂ x₁ s t) x₂) =
          M.ρ₀ * M.ϰ * deriv (deriv (fun s ↦ ζ x₁ x₂ s)) t) := by rfl

@[simp] theorem isPlaneStrainVoidPDESolution_iff (u₁ u₂ ζ : ℝ → ℝ → ℝ → ℝ) :
    M.IsPlaneStrainVoidPDESolution u₁ u₂ ζ ↔
      (∀ x₁ x₂ t : ℝ,
        (M.lamE + 2 * M.μe) * deriv (deriv (fun s ↦ u₁ s x₂ t)) x₁ +
          (M.lamE + M.μe) * deriv (fun y₂ ↦ deriv (fun y₁ ↦ u₂ y₁ y₂ t) x₁) x₂ +
          M.μe * deriv (deriv (fun s ↦ u₁ x₁ s t)) x₂ +
          M.β * deriv (fun s ↦ ζ s x₂ t) x₁ =
          M.ρ₀ * deriv (deriv (fun s ↦ u₁ x₁ x₂ s)) t) ∧
      (∀ x₁ x₂ t : ℝ,
        M.μe * deriv (deriv (fun s ↦ u₂ s x₂ t)) x₁ +
          (M.lamE + M.μe) * deriv (fun y₂ ↦ deriv (fun y₁ ↦ u₁ y₁ y₂ t) x₁) x₂ +
          (M.lamE + 2 * M.μe) * deriv (deriv (fun s ↦ u₂ x₁ s t)) x₂ +
          M.β * deriv (fun s ↦ ζ x₁ s t) x₂ =
          M.ρ₀ * deriv (deriv (fun s ↦ u₂ x₁ x₂ s)) t) ∧
      (∀ x₁ x₂ t : ℝ,
        M.α * (deriv (deriv (fun s ↦ ζ s x₂ t)) x₁ + deriv (deriv (fun s ↦ ζ x₁ s t)) x₂) -
          M.ξ * ζ x₁ x₂ t -
          M.β * (deriv (fun s ↦ u₁ s x₂ t) x₁ + deriv (fun s ↦ u₂ x₁ s t) x₂) =
          M.ρ₀ * M.ϰ * deriv (deriv (fun s ↦ ζ x₁ x₂ s)) t) := by rfl

/-- Plane-strain traction-free boundary conditions `\eqref{x17}` at `x₂ = 0`. -/
def IsPlaneStrainTractionFreeBC (u₁ u₂ ζ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x₁ t : ℝ,
    M.μe * deriv (fun s ↦ u₁ x₁ s t) 0 + M.μe * deriv (fun s ↦ u₂ s 0 t) x₁ = 0 ∧
      (M.lamE + 2 * M.μe) * deriv (fun s ↦ u₂ x₁ s t) 0 +
        M.lamE * deriv (fun s ↦ u₁ s 0 t) x₁ + M.β * ζ x₁ 0 t = 0 ∧
      M.α * deriv (fun s ↦ ζ x₁ s t) 0 = 0

theorem isPlaneStrainTractionFreeBC_def (u₁ u₂ ζ : ℝ → ℝ → ℝ → ℝ) :
    M.IsPlaneStrainTractionFreeBC u₁ u₂ ζ ↔
      ∀ x₁ t : ℝ,
        M.μe * deriv (fun s ↦ u₁ x₁ s t) 0 + M.μe * deriv (fun s ↦ u₂ s 0 t) x₁ = 0 ∧
          (M.lamE + 2 * M.μe) * deriv (fun s ↦ u₂ x₁ s t) 0 +
            M.lamE * deriv (fun s ↦ u₁ s 0 t) x₁ + M.β * ζ x₁ 0 t = 0 ∧
          M.α * deriv (fun s ↦ ζ x₁ s t) 0 = 0 := by rfl

@[simp] theorem isPlaneStrainTractionFreeBC_iff (u₁ u₂ ζ : ℝ → ℝ → ℝ → ℝ) :
    M.IsPlaneStrainTractionFreeBC u₁ u₂ ζ ↔
      ∀ x₁ t : ℝ,
        M.μe * deriv (fun s ↦ u₁ x₁ s t) 0 + M.μe * deriv (fun s ↦ u₂ s 0 t) x₁ = 0 ∧
          (M.lamE + 2 * M.μe) * deriv (fun s ↦ u₂ x₁ s t) 0 +
            M.lamE * deriv (fun s ↦ u₁ s 0 t) x₁ + M.β * ζ x₁ 0 t = 0 ∧
          M.α * deriv (fun s ↦ ζ x₁ s t) 0 = 0 := by rfl

private noncomputable def proj01CLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) 0).prod (EuclideanSpace.proj (𝕜 := ℝ) 1)

private lemma partialDeriv_comp_proj01_zero {g : ℝ × ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hg : DifferentiableAt ℝ g (x 0, x 1)) :
    partialDeriv 0 (fun y ↦ g (y 0, y 1)) x = deriv (fun s ↦ g (s, x 1)) (x 0) := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ g (y 0, y 1))
      ((fderiv ℝ g (x 0, x 1)).comp proj01CLM) x :=
    hg.hasFDerivAt.comp x proj01CLM.hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ ↦ (s, x 1)) (1, 0) (x 0) :=
    (hasDerivAt_id (x 0)).prodMk (hasDerivAt_const (x 0) (x 1))
  have h3 : HasDerivAt (fun s ↦ g (s, x 1)) (fderiv ℝ g (x 0, x 1) (1, 0)) (x 0) :=
    hg.hasFDerivAt.comp_hasDerivAt (x 0) h2
  have hp : proj01CLM (EuclideanSpace.single 0 (1 : ℝ)) = (1, 0) := by ext <;> simp [proj01CLM]
  rw [partialDeriv_apply, h1.fderiv, ContinuousLinearMap.comp_apply, hp, h3.deriv]

private lemma partialDeriv_comp_proj01_one {g : ℝ × ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hg : DifferentiableAt ℝ g (x 0, x 1)) :
    partialDeriv 1 (fun y ↦ g (y 0, y 1)) x = deriv (fun s ↦ g (x 0, s)) (x 1) := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ g (y 0, y 1))
      ((fderiv ℝ g (x 0, x 1)).comp proj01CLM) x :=
    hg.hasFDerivAt.comp x proj01CLM.hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ ↦ (x 0, s)) (0, 1) (x 1) :=
    (hasDerivAt_const (x 1) (x 0)).prodMk (hasDerivAt_id (x 1))
  have h3 : HasDerivAt (fun s ↦ g (x 0, s)) (fderiv ℝ g (x 0, x 1) (0, 1)) (x 1) :=
    hg.hasFDerivAt.comp_hasDerivAt (x 1) h2
  have hp : proj01CLM (EuclideanSpace.single 1 (1 : ℝ)) = (0, 1) := by ext <;> simp [proj01CLM]
  rw [partialDeriv_apply, h1.fderiv, ContinuousLinearMap.comp_apply, hp, h3.deriv]

private lemma partialDeriv_comp_proj01_two {g : ℝ × ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hg : DifferentiableAt ℝ g (x 0, x 1)) :
    partialDeriv 2 (fun y ↦ g (y 0, y 1)) x = 0 := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ g (y 0, y 1))
      ((fderiv ℝ g (x 0, x 1)).comp proj01CLM) x :=
    hg.hasFDerivAt.comp x proj01CLM.hasFDerivAt
  have hp : proj01CLM (EuclideanSpace.single 2 (1 : ℝ)) = (0, 0) := by ext <;> simp [proj01CLM]
  rw [partialDeriv_apply, h1.fderiv, ContinuousLinearMap.comp_apply, hp]
  exact (fderiv ℝ g (x 0, x 1)).map_zero

private lemma contDiff_partialDeriv_pair_zero {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ deriv (fun s ↦ g (s, q.2)) q.1) := by
  have heq : (fun q : ℝ × ℝ ↦ deriv (fun s ↦ g (s, q.2)) q.1) =
      fun q ↦ fderiv ℝ g q (1, 0) := by
    ext q
    have h2 : HasDerivAt (fun s : ℝ ↦ (s, q.2)) (1, 0) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
    exact ((hg.differentiable (by norm_num) q).hasFDerivAt.comp_hasDerivAt q.1 h2).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp (hg.fderiv_right le_rfl)

private lemma contDiff_partialDeriv_pair_one {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ deriv (fun s ↦ g (q.1, s)) q.2) := by
  have heq : (fun q : ℝ × ℝ ↦ deriv (fun s ↦ g (q.1, s)) q.2) =
      fun q ↦ fderiv ℝ g q (0, 1) := by
    ext q
    have h2 : HasDerivAt (fun s : ℝ ↦ (q.1, s)) (0, 1) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
    exact ((hg.differentiable (by norm_num) q).hasFDerivAt.comp_hasDerivAt q.2 h2).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp (hg.fderiv_right le_rfl)

/-- Plane-strain reduction of the 3D PDE (`\eqref{x6}`): for `C²` plane-strain fields
`(u₁, u₂, ζ)`, `M.IsVoidPDESolution` holds iff `M.IsPlaneStrainVoidPDESolution` holds. -/
theorem isVoidPDESolution_planeStrain_iff (u₁ u₂ ζ : ℝ → ℝ → ℝ → ℝ)
    (hu₁ : ∀ t : ℝ, ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ u₁ q.1 q.2 t))
    (hu₂ : ∀ t : ℝ, ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ u₂ q.1 q.2 t))
    (hζ : ∀ t : ℝ, ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ ζ q.1 q.2 t)) :
    M.IsVoidPDESolution (planeStrainDisp u₁ u₂) (planeStrainVoid ζ) ↔
      M.IsPlaneStrainVoidPDESolution u₁ u₂ ζ := by
  have hcomp : ∀ (f : ℝ → ℝ → ℝ → ℝ)
      (hf : ∀ t : ℝ, ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ f q.1 q.2 t))
      (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
      partialDeriv 0 (fun y ↦ f (y 0) (y 1) t) x = deriv (fun s ↦ f s (x 1) t) (x 0) ∧
        partialDeriv 1 (fun y ↦ f (y 0) (y 1) t) x = deriv (fun s ↦ f (x 0) s t) (x 1) ∧
        partialDeriv 2 (fun y ↦ f (y 0) (y 1) t) x = 0 ∧
        partialDeriv 0 (partialDeriv 0 (fun y ↦ f (y 0) (y 1) t)) x =
          deriv (deriv (fun s ↦ f s (x 1) t)) (x 0) ∧
        partialDeriv 1 (partialDeriv 1 (fun y ↦ f (y 0) (y 1) t)) x =
          deriv (deriv (fun s ↦ f (x 0) s t)) (x 1) ∧
        partialDeriv 1 (partialDeriv 0 (fun y ↦ f (y 0) (y 1) t)) x =
          deriv (fun y₂ ↦ deriv (fun y₁ ↦ f y₁ y₂ t) (x 0)) (x 1) ∧
        partialDeriv 0 (partialDeriv 1 (fun y ↦ f (y 0) (y 1) t)) x =
          deriv (fun y₂ ↦ deriv (fun y₁ ↦ f y₁ y₂ t) (x 0)) (x 1) ∧
        (∀ l : Fin 3, partialDeriv l (partialDeriv 2 (fun y ↦ f (y 0) (y 1) t)) x = 0) ∧
        partialDeriv 2 (partialDeriv 0 (fun y ↦ f (y 0) (y 1) t)) x = 0 ∧
        partialDeriv 2 (partialDeriv 1 (fun y ↦ f (y 0) (y 1) t)) x = 0 := by
    intro f hf x t
    have hg := hf t
    have hgdiff : ∀ y : EuclideanSpace ℝ (Fin 3),
        DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2 t) (y 0, y 1) :=
      fun y ↦ hg.differentiable (by norm_num) (y 0, y 1)
    have hp0 : partialDeriv 0 (fun y ↦ f (y 0) (y 1) t) =
        fun y ↦ deriv (fun s ↦ f s (y 1) t) (y 0) :=
      funext fun y ↦ partialDeriv_comp_proj01_zero (hgdiff y)
    have hp1 : partialDeriv 1 (fun y ↦ f (y 0) (y 1) t) =
        fun y ↦ deriv (fun s ↦ f (y 0) s t) (y 1) :=
      funext fun y ↦ partialDeriv_comp_proj01_one (hgdiff y)
    have hp2 : partialDeriv 2 (fun y ↦ f (y 0) (y 1) t) = fun _ ↦ 0 :=
      funext fun y ↦ partialDeriv_comp_proj01_two (hgdiff y)
    have hd0 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ deriv (fun s ↦ f s q.2 t) q.1)
        (x 0, x 1) :=
      (contDiff_partialDeriv_pair_zero hg).differentiable (by norm_num) (x 0, x 1)
    have hd1 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ deriv (fun s ↦ f q.1 s t) q.2)
        (x 0, x 1) :=
      (contDiff_partialDeriv_pair_one hg).differentiable (by norm_num) (x 0, x 1)
    have hC2 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ f (y 0) (y 1) t) x :=
      (hg.comp proj01CLM.contDiff).contDiffAt
    refine ⟨congrFun hp0 x, congrFun hp1 x, congrFun hp2 x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hp0]; exact partialDeriv_comp_proj01_zero hd0
    · rw [hp1]; exact partialDeriv_comp_proj01_one hd1
    · rw [hp0]; exact partialDeriv_comp_proj01_one hd0
    · rw [partialDeriv_comm hC2 0 1, hp0]; exact partialDeriv_comp_proj01_one hd0
    · intro l; rw [hp2]; exact partialDeriv_const l 0 x
    · rw [hp0]; exact partialDeriv_comp_proj01_two hd0
    · rw [hp1]; exact partialDeriv_comp_proj01_two hd1
  have hu2_zero : ∀ (t : ℝ) (l j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
      partialDeriv l (partialDeriv j (fun y ↦ planeStrainDisp u₁ u₂ y t 2)) x = 0 := by
    intro t l j x
    have hj : partialDeriv j (fun y ↦ planeStrainDisp u₁ u₂ y t 2) = fun _ ↦ 0 := by
      ext y; exact partialDeriv_const j 0 y
    rw [hj]; exact partialDeriv_const l 0 x
  have hev : ∀ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
      ((M.μe * (∑ l : Fin 3, partialDeriv l
          (partialDeriv l (fun y ↦ planeStrainDisp u₁ u₂ y t 0)) x) +
        (M.lamE + M.μe) * (∑ l : Fin 3, partialDeriv l
          (partialDeriv 0 (fun y ↦ planeStrainDisp u₁ u₂ y t l)) x) +
        M.β * partialDeriv 0 (fun y ↦ planeStrainVoid ζ y t) x =
        M.ρ₀ * deriv (deriv (fun s ↦ planeStrainDisp u₁ u₂ x s 0)) t) ↔
      ((M.lamE + 2 * M.μe) * deriv (deriv (fun s ↦ u₁ s (x 1) t)) (x 0) +
        (M.lamE + M.μe) * deriv (fun y₂ ↦ deriv (fun y₁ ↦ u₂ y₁ y₂ t) (x 0)) (x 1) +
        M.μe * deriv (deriv (fun s ↦ u₁ (x 0) s t)) (x 1) +
        M.β * deriv (fun s ↦ ζ s (x 1) t) (x 0) =
        M.ρ₀ * deriv (deriv (fun s ↦ u₁ (x 0) (x 1) s)) t)) ∧
      ((M.μe * (∑ l : Fin 3, partialDeriv l
          (partialDeriv l (fun y ↦ planeStrainDisp u₁ u₂ y t 1)) x) +
        (M.lamE + M.μe) * (∑ l : Fin 3, partialDeriv l
          (partialDeriv 1 (fun y ↦ planeStrainDisp u₁ u₂ y t l)) x) +
        M.β * partialDeriv 1 (fun y ↦ planeStrainVoid ζ y t) x =
        M.ρ₀ * deriv (deriv (fun s ↦ planeStrainDisp u₁ u₂ x s 1)) t) ↔
      (M.μe * deriv (deriv (fun s ↦ u₂ s (x 1) t)) (x 0) +
        (M.lamE + M.μe) * deriv (fun y₂ ↦ deriv (fun y₁ ↦ u₁ y₁ y₂ t) (x 0)) (x 1) +
        (M.lamE + 2 * M.μe) * deriv (deriv (fun s ↦ u₂ (x 0) s t)) (x 1) +
        M.β * deriv (fun s ↦ ζ (x 0) s t) (x 1) =
        M.ρ₀ * deriv (deriv (fun s ↦ u₂ (x 0) (x 1) s)) t)) ∧
      (M.μe * (∑ l : Fin 3, partialDeriv l
          (partialDeriv l (fun y ↦ planeStrainDisp u₁ u₂ y t 2)) x) +
        (M.lamE + M.μe) * (∑ l : Fin 3, partialDeriv l
          (partialDeriv 2 (fun y ↦ planeStrainDisp u₁ u₂ y t l)) x) +
        M.β * partialDeriv 2 (fun y ↦ planeStrainVoid ζ y t) x =
        M.ρ₀ * deriv (deriv (fun s ↦ planeStrainDisp u₁ u₂ x s 2)) t) ∧
      ((M.α * (∑ l : Fin 3, partialDeriv l
          (partialDeriv l (fun y ↦ planeStrainVoid ζ y t)) x) -
        M.ξ * planeStrainVoid ζ x t -
        M.β * (∑ l : Fin 3, partialDeriv l (fun y ↦ planeStrainDisp u₁ u₂ y t l) x) =
        M.ρ₀ * M.ϰ * deriv (deriv (fun s ↦ planeStrainVoid ζ x s)) t) ↔
      (M.α * (deriv (deriv (fun s ↦ ζ s (x 1) t)) (x 0) +
          deriv (deriv (fun s ↦ ζ (x 0) s t)) (x 1)) -
        M.ξ * ζ (x 0) (x 1) t -
        M.β * (deriv (fun s ↦ u₁ s (x 1) t) (x 0) + deriv (fun s ↦ u₂ (x 0) s t) (x 1)) =
        M.ρ₀ * M.ϰ * deriv (deriv (fun s ↦ ζ (x 0) (x 1) s)) t)) := by
    intro x t
    obtain ⟨c1_0, c1_1, c1_2, c1_00, c1_11, c1_10, c1_01, c1_l2, _, _⟩ := hcomp u₁ hu₁ x t
    obtain ⟨c2_0, c2_1, c2_2, c2_00, c2_11, c2_10, c2_01, c2_l2, _, _⟩ := hcomp u₂ hu₂ x t
    obtain ⟨cz_0, cz_1, cz_2, cz_00, cz_11, _, _, cz_l2, _, _⟩ := hcomp ζ hζ x t
    have ht0 : (fun s ↦ planeStrainDisp u₁ u₂ x s 0) = fun s ↦ u₁ (x 0) (x 1) s := rfl
    have ht1 : (fun s ↦ planeStrainDisp u₁ u₂ x s 1) = fun s ↦ u₂ (x 0) (x 1) s := rfl
    have ht2 : (fun s ↦ planeStrainDisp u₁ u₂ x s 2) = fun _ ↦ 0 := rfl
    have hdu0 : (fun y ↦ planeStrainDisp u₁ u₂ y t 0) = fun y ↦ u₁ (y 0) (y 1) t := rfl
    have hdu1 : (fun y ↦ planeStrainDisp u₁ u₂ y t 1) = fun y ↦ u₂ (y 0) (y 1) t := rfl
    have hdζ : (fun y ↦ planeStrainVoid ζ y t) = fun y ↦ ζ (y 0) (y 1) t := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Fin.sum_univ_three, hdu0, hdu1, hdζ, ht0, c1_00, c1_11, c1_l2 2, c2_10,
        hu2_zero, cz_0, add_zero]
      constructor <;> intro h <;> linear_combination h
    · simp only [Fin.sum_univ_three, hdu0, hdu1, hdζ, ht1, c2_00, c2_11, c2_l2 2, c1_01,
        hu2_zero, cz_1, add_zero]
      constructor <;> intro h <;> linear_combination h
    · simp only [Fin.sum_univ_three, hdu0, hdu1, hdζ, ht2, hu2_zero, c1_l2, c2_l2, cz_2]
      simp
    · simp only [Fin.sum_univ_three, hdu0, hdu1, planeStrainVoid_apply, cz_00, cz_11,
        cz_l2 2, c1_0, c2_1]
      simp
  rw [isVoidPDESolution_iff, isPlaneStrainVoidPDESolution_def]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x₁ x₂ t ↦ ?_, fun x₁ x₂ t ↦ ?_, fun x₁ x₂ t ↦ ?_⟩
    · simpa using (hev (WithLp.toLp 2 ![x₁, x₂, 0]) t).1.mp (h1 (WithLp.toLp 2 ![x₁, x₂, 0]) t 0)
    · simpa using (hev (WithLp.toLp 2 ![x₁, x₂, 0]) t).2.1.mp
        (h1 (WithLp.toLp 2 ![x₁, x₂, 0]) t 1)
    · simpa using (hev (WithLp.toLp 2 ![x₁, x₂, 0]) t).2.2.2.mp
        (h2 (WithLp.toLp 2 ![x₁, x₂, 0]) t)
  · rintro ⟨hp1, hp2, hp3⟩
    refine ⟨fun x t r ↦ ?_, fun x t ↦ (hev x t).2.2.2.mpr (hp3 (x 0) (x 1) t)⟩
    fin_cases r
    · exact (hev x t).1.mpr (hp1 (x 0) (x 1) t)
    · exact (hev x t).2.1.mpr (hp2 (x 0) (x 1) t)
    · exact (hev x t).2.2.1

/-- Plane-strain reduction of the traction-free boundary condition (`\eqref{x17}`): for
differentiable plane-strain fields `(u₁, u₂, ζ)`, `M.IsTractionFreeHalfSpaceBC` holds iff
`M.IsPlaneStrainTractionFreeBC` holds. -/
theorem isTractionFreeHalfSpaceBC_planeStrain_iff (u₁ u₂ ζ : ℝ → ℝ → ℝ → ℝ)
    (hu₁ : ∀ x₁ t : ℝ, DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ u₁ q.1 q.2 t) (x₁, 0))
    (hu₂ : ∀ x₁ t : ℝ, DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ u₂ q.1 q.2 t) (x₁, 0))
    (hζ : ∀ x₁ t : ℝ, DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ ζ q.1 q.2 t) (x₁, 0)) :
    M.IsTractionFreeHalfSpaceBC (planeStrainDisp u₁ u₂) (planeStrainVoid ζ) ↔
      M.IsPlaneStrainTractionFreeBC u₁ u₂ ζ := by
  have hev : ∀ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ), x 1 = 0 →
      (M.voidForceStress (fun y ↦ planeStrainDisp u₁ u₂ y t) (fun y ↦ planeStrainVoid ζ y t)
          x 0 1 = 0 ↔
        M.μe * deriv (fun s ↦ u₁ (x 0) s t) 0 + M.μe * deriv (fun s ↦ u₂ s 0 t) (x 0) = 0) ∧
      (M.voidForceStress (fun y ↦ planeStrainDisp u₁ u₂ y t) (fun y ↦ planeStrainVoid ζ y t)
          x 1 1 = 0 ↔
        (M.lamE + 2 * M.μe) * deriv (fun s ↦ u₂ (x 0) s t) 0 +
          M.lamE * deriv (fun s ↦ u₁ s 0 t) (x 0) + M.β * ζ (x 0) 0 t = 0) ∧
      M.voidForceStress (fun y ↦ planeStrainDisp u₁ u₂ y t) (fun y ↦ planeStrainVoid ζ y t)
          x 2 1 = 0 ∧
      (M.voidMicroStress (fun y ↦ planeStrainVoid ζ y t) x 1 = 0 ↔
        M.α * deriv (fun s ↦ ζ (x 0) s t) 0 = 0) := by
    intro x t hx1
    have hp1_0 := partialDeriv_comp_proj01_zero (hx1 ▸ hu₁ (x 0) t)
    have hp1_1 := partialDeriv_comp_proj01_one (hx1 ▸ hu₁ (x 0) t)
    have hp2_0 := partialDeriv_comp_proj01_zero (hx1 ▸ hu₂ (x 0) t)
    have hp2_1 := partialDeriv_comp_proj01_one (hx1 ▸ hu₂ (x 0) t)
    have hp2_2 := partialDeriv_comp_proj01_two (hx1 ▸ hu₂ (x 0) t)
    have hpζ_1 := partialDeriv_comp_proj01_one (hx1 ▸ hζ (x 0) t)
    rw [hx1] at hp1_0 hp1_1 hp2_0 hp2_1 hpζ_1
    have hdu0 : (fun y ↦ planeStrainDisp u₁ u₂ y t 0) = fun y ↦ u₁ (y 0) (y 1) t := rfl
    have hdu1 : (fun y ↦ planeStrainDisp u₁ u₂ y t 1) = fun y ↦ u₂ (y 0) (y 1) t := rfl
    have hdu2 : (fun y ↦ planeStrainDisp u₁ u₂ y t 2) = fun _ ↦ 0 := rfl
    have hdζ : (fun y ↦ planeStrainVoid ζ y t) = fun y ↦ ζ (y 0) (y 1) t := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [voidForceStress_apply, symmGrad_apply, hdu0, hdu1, hp1_1, hp2_0,
        Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1), mul_zero, add_zero]
      rw [show 2 * M.μe * ((1 / 2 : ℝ) * (deriv (fun s ↦ u₁ (x 0) s t) 0 +
          deriv (fun s ↦ u₂ s 0 t) (x 0))) =
        M.μe * deriv (fun s ↦ u₁ (x 0) s t) 0 + M.μe * deriv (fun s ↦ u₂ s 0 t) (x 0) by ring]
    · simp only [voidForceStress_apply, symmGrad_apply, spatialDiv_apply, Fin.sum_univ_three,
        hdu0, hdu1, hdu2, planeStrainVoid_apply, hx1, hp1_0, hp2_1, partialDeriv_const,
        add_zero, Matrix.one_apply_eq, mul_one]
      rw [show 2 * M.μe * ((1 / 2 : ℝ) * (deriv (fun s ↦ u₂ (x 0) s t) 0 +
          deriv (fun s ↦ u₂ (x 0) s t) 0)) + (M.lamE * (deriv (fun s ↦ u₁ s 0 t) (x 0) +
          deriv (fun s ↦ u₂ (x 0) s t) 0) + M.β * ζ (x 0) 0 t) =
        (M.lamE + 2 * M.μe) * deriv (fun s ↦ u₂ (x 0) s t) 0 +
          M.lamE * deriv (fun s ↦ u₁ s 0 t) (x 0) + M.β * ζ (x 0) 0 t by ring]
    · simp only [voidForceStress_apply, symmGrad_apply, hdu1, hdu2, hp2_2, partialDeriv_const,
        add_zero, mul_zero, Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 1)]
    · simp only [voidMicroStress_apply, hdζ, hpζ_1]
  rw [isTractionFreeHalfSpaceBC_iff_entries, isPlaneStrainTractionFreeBC_iff]
  constructor
  · intro h x₁ t
    obtain ⟨hσ, hh⟩ := h (WithLp.toLp 2 ![x₁, 0, 0]) t (by simp)
    obtain ⟨e0, e1, _, eζ⟩ := hev (WithLp.toLp 2 ![x₁, 0, 0]) t (by simp)
    exact ⟨e0.mp (by simpa using hσ 0), e1.mp (by simpa using hσ 1), eζ.mp (by simpa using hh)⟩
  · intro h x t hx1
    obtain ⟨e0, e1, e2, eζ⟩ := hev x t hx1
    obtain ⟨b0, b1, bζ⟩ := h (x 0) t
    exact ⟨fun i ↦ by fin_cases i <;> [exact e0.mpr b0; exact e1.mpr b1; exact e2], eζ.mpr bζ⟩

end MicroVoidsMedium

/-! ### Section 6.1: Rayleigh Ansatz `\eqref{x5}` and ODE Systems `\eqref{11}` / `\eqref{n11}` -/

private def rayleighPhase (k v x₁ t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((k : ℂ) * ((x₁ : ℂ) - (v : ℂ) * (t : ℂ))))

/-- Rayleigh surface-wave displacement ansatz `\eqref{x5}`:
`u(x, t) = (Re(z₁(x₂) e^{i k (x₁ - v t)}), Re(z₂(x₂) e^{i k (x₁ - v t)}), 0)`. -/
def rayleighAnsatzDisp (k v : ℝ) (z : ℝ → Fin 3 → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let phase : ℂ := Complex.exp (Complex.I * ((k : ℂ) * ((x 0 : ℂ) - (v : ℂ) * (t : ℂ))))
  WithLp.toLp 2 ![((z (x 1) 0) * phase).re, ((z (x 1) 1) * phase).re, 0]

theorem rayleighAnsatzDisp_def (k v : ℝ) (z : ℝ → Fin 3 → ℂ) :
    rayleighAnsatzDisp k v z = fun (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) ↦
      let phase : ℂ := Complex.exp (Complex.I * ((k : ℂ) * ((x 0 : ℂ) - (v : ℂ) * (t : ℂ))))
      WithLp.toLp 2 ![((z (x 1) 0) * phase).re, ((z (x 1) 1) * phase).re, 0] := by rfl

@[simp] theorem rayleighAnsatzDisp_apply (k v : ℝ) (z : ℝ → Fin 3 → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (i : Fin 3) :
    rayleighAnsatzDisp k v z x t i =
      (![((z (x 1) 0) * Complex.exp (Complex.I *
          ((k : ℂ) * ((x 0 : ℂ) - (v : ℂ) * (t : ℂ))))).re,
        ((z (x 1) 1) * Complex.exp (Complex.I *
          ((k : ℂ) * ((x 0 : ℂ) - (v : ℂ) * (t : ℂ))))).re, 0]) i := by rfl

/-- Rayleigh surface-wave micro-void ansatz `\eqref{x5}`:
`ζ(x, t) = Re(i z₃(x₂) e^{i k (x₁ - v t)})`. -/
def rayleighAnsatzVoid (k v : ℝ) (z : ℝ → Fin 3 → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  let phase : ℂ := Complex.exp (Complex.I * ((k : ℂ) * ((x 0 : ℂ) - (v : ℂ) * (t : ℂ))))
  (Complex.I * (z (x 1) 2) * phase).re

theorem rayleighAnsatzVoid_def (k v : ℝ) (z : ℝ → Fin 3 → ℂ) :
    rayleighAnsatzVoid k v z = fun (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) ↦
      let phase : ℂ := Complex.exp (Complex.I * ((k : ℂ) * ((x 0 : ℂ) - (v : ℂ) * (t : ℂ))))
      (Complex.I * (z (x 1) 2) * phase).re := by rfl

@[simp] theorem rayleighAnsatzVoid_apply (k v : ℝ) (z : ℝ → Fin 3 → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    rayleighAnsatzVoid k v z x t =
      (Complex.I * (z (x 1) 2) * Complex.exp (Complex.I *
        ((k : ℂ) * ((x 0 : ℂ) - (v : ℂ) * (t : ℂ))))).re := by rfl

namespace MicroVoidsMedium

variable (M : MicroVoidsMedium)

/-- Unrescaled second-order Rayleigh ODE system `\eqref{11}` in `x₂`. -/
def IsRawRayleighODE (k v : ℝ) (z : ℝ → Fin 3 → ℂ) : Prop :=
  ∀ x₂ : ℝ,
    ((1 / k ^ 2 : ℝ) : ℂ) • (M.rawT k).map Complex.ofReal *ᵥ deriv (deriv z) x₂ +
      (Complex.I / (k : ℂ)) • (M.rawR k + (M.rawR k)ᵀ).map Complex.ofReal *ᵥ deriv z x₂ -
      (M.rawQ k).map Complex.ofReal *ᵥ z x₂ +
      ((k ^ 2 * v ^ 2 : ℝ) : ℂ) • M.rawInertia.map Complex.ofReal *ᵥ z x₂ = 0

theorem isRawRayleighODE_def (k v : ℝ) (z : ℝ → Fin 3 → ℂ) :
    M.IsRawRayleighODE k v z ↔
      ∀ x₂ : ℝ,
        ((1 / k ^ 2 : ℝ) : ℂ) • (M.rawT k).map Complex.ofReal *ᵥ deriv (deriv z) x₂ +
          (Complex.I / (k : ℂ)) • (M.rawR k + (M.rawR k)ᵀ).map Complex.ofReal *ᵥ deriv z x₂ -
          (M.rawQ k).map Complex.ofReal *ᵥ z x₂ +
          ((k ^ 2 * v ^ 2 : ℝ) : ℂ) • M.rawInertia.map Complex.ofReal *ᵥ z x₂ = 0 := by rfl

@[simp] theorem isRawRayleighODE_iff (k v : ℝ) (z : ℝ → Fin 3 → ℂ) :
    M.IsRawRayleighODE k v z ↔
      ∀ x₂ : ℝ,
        ((1 / k ^ 2 : ℝ) : ℂ) • (M.rawT k).map Complex.ofReal *ᵥ deriv (deriv z) x₂ +
          (Complex.I / (k : ℂ)) • (M.rawR k + (M.rawR k)ᵀ).map Complex.ofReal *ᵥ deriv z x₂ -
          (M.rawQ k).map Complex.ofReal *ᵥ z x₂ +
          ((k ^ 2 * v ^ 2 : ℝ) : ℂ) • M.rawInertia.map Complex.ofReal *ᵥ z x₂ = 0 := by rfl

/-- Unrescaled Rayleigh boundary condition at `x₂ = 0` (`\eqref{11}`). -/
def IsRawRayleighBC (k : ℝ) (z : ℝ → Fin 3 → ℂ) : Prop :=
  ((1 / k ^ 2 : ℝ) : ℂ) • (M.rawT k).map Complex.ofReal *ᵥ deriv z 0 +
    (Complex.I / (k : ℂ)) • ((M.rawR k)ᵀ).map Complex.ofReal *ᵥ z 0 = 0

theorem isRawRayleighBC_def (k : ℝ) (z : ℝ → Fin 3 → ℂ) :
    M.IsRawRayleighBC k z ↔
      ((1 / k ^ 2 : ℝ) : ℂ) • (M.rawT k).map Complex.ofReal *ᵥ deriv z 0 +
        (Complex.I / (k : ℂ)) • ((M.rawR k)ᵀ).map Complex.ofReal *ᵥ z 0 = 0 := by rfl

@[simp] theorem isRawRayleighBC_iff (k : ℝ) (z : ℝ → Fin 3 → ℂ) :
    M.IsRawRayleighBC k z ↔
      ((1 / k ^ 2 : ℝ) : ℂ) • (M.rawT k).map Complex.ofReal *ᵥ deriv z 0 +
        (Complex.I / (k : ℂ)) • ((M.rawR k)ᵀ).map Complex.ofReal *ᵥ z 0 = 0 := by rfl

/-- Mass-normalized second-order Rayleigh ODE system `\eqref{n11}` in `x₂`. -/
def IsNormRayleighODE (k v : ℝ) (y : ℝ → Fin 3 → ℂ) : Prop :=
  ∀ x₂ : ℝ,
    ((1 / k ^ 2 : ℝ) : ℂ) • (M.voidT k).map Complex.ofReal *ᵥ deriv (deriv y) x₂ +
      (Complex.I / (k : ℂ)) • (M.voidR k + (M.voidR k)ᵀ).map Complex.ofReal *ᵥ deriv y x₂ -
      (M.voidQ k).map Complex.ofReal *ᵥ y x₂ +
      ((k ^ 2 * v ^ 2 : ℝ) : ℂ) • y x₂ = 0

theorem isNormRayleighODE_def (k v : ℝ) (y : ℝ → Fin 3 → ℂ) :
    M.IsNormRayleighODE k v y ↔
      ∀ x₂ : ℝ,
        ((1 / k ^ 2 : ℝ) : ℂ) • (M.voidT k).map Complex.ofReal *ᵥ deriv (deriv y) x₂ +
          (Complex.I / (k : ℂ)) • (M.voidR k + (M.voidR k)ᵀ).map Complex.ofReal *ᵥ deriv y x₂ -
          (M.voidQ k).map Complex.ofReal *ᵥ y x₂ +
          ((k ^ 2 * v ^ 2 : ℝ) : ℂ) • y x₂ = 0 := by rfl

@[simp] theorem isNormRayleighODE_iff (k v : ℝ) (y : ℝ → Fin 3 → ℂ) :
    M.IsNormRayleighODE k v y ↔
      ∀ x₂ : ℝ,
        ((1 / k ^ 2 : ℝ) : ℂ) • (M.voidT k).map Complex.ofReal *ᵥ deriv (deriv y) x₂ +
          (Complex.I / (k : ℂ)) • (M.voidR k + (M.voidR k)ᵀ).map Complex.ofReal *ᵥ deriv y x₂ -
          (M.voidQ k).map Complex.ofReal *ᵥ y x₂ +
          ((k ^ 2 * v ^ 2 : ℝ) : ℂ) • y x₂ = 0 := by rfl

/-- Mass-normalized Rayleigh boundary condition at `x₂ = 0` (`\eqref{n11}`). -/
def IsNormRayleighBC (k : ℝ) (y : ℝ → Fin 3 → ℂ) : Prop :=
  ((1 / k ^ 2 : ℝ) : ℂ) • (M.voidT k).map Complex.ofReal *ᵥ deriv y 0 +
    (Complex.I / (k : ℂ)) • ((M.voidR k)ᵀ).map Complex.ofReal *ᵥ y 0 = 0

theorem isNormRayleighBC_def (k : ℝ) (y : ℝ → Fin 3 → ℂ) :
    M.IsNormRayleighBC k y ↔
      ((1 / k ^ 2 : ℝ) : ℂ) • (M.voidT k).map Complex.ofReal *ᵥ deriv y 0 +
        (Complex.I / (k : ℂ)) • ((M.voidR k)ᵀ).map Complex.ofReal *ᵥ y 0 = 0 := by rfl

@[simp] theorem isNormRayleighBC_iff (k : ℝ) (y : ℝ → Fin 3 → ℂ) :
    M.IsNormRayleighBC k y ↔
      ((1 / k ^ 2 : ℝ) : ℂ) • (M.voidT k).map Complex.ofReal *ᵥ deriv y 0 +
        (Complex.I / (k : ℂ)) • ((M.voidR k)ᵀ).map Complex.ofReal *ᵥ y 0 = 0 := by rfl

/-- Componentwise explicit equivalence for `IsRawRayleighODE` (`waves-voids.tex:753–781`) when
`k ≠ 0`. -/
theorem isRawRayleighODE_iff_explicit {k : ℝ} (hk : k ≠ 0) (v : ℝ) (z : ℝ → Fin 3 → ℂ) :
    M.IsRawRayleighODE k v z ↔
      ∀ x₂ : ℝ,
        (M.μe : ℂ) * deriv (deriv z) x₂ 0 +
            Complex.I * ((k * (M.lamE + M.μe) : ℝ) : ℂ) * deriv z x₂ 1 -
            ((k ^ 2 * (2 * M.μe + M.lamE) - M.ρ₀ * k ^ 2 * v ^ 2 : ℝ) : ℂ) * z x₂ 0 -
            ((M.β * k : ℝ) : ℂ) * z x₂ 2 = 0 ∧
          ((M.lamE + 2 * M.μe : ℝ) : ℂ) * deriv (deriv z) x₂ 1 +
            Complex.I * (((k * (M.μe + M.lamE) : ℝ) : ℂ) * deriv z x₂ 0 +
              (M.β : ℂ) * deriv z x₂ 2) -
            ((k ^ 2 * M.μe - M.ρ₀ * k ^ 2 * v ^ 2 : ℝ) : ℂ) * z x₂ 1 = 0 ∧
          (M.α : ℂ) * deriv (deriv z) x₂ 2 + Complex.I * (M.β : ℂ) * deriv z x₂ 1 -
            ((M.β * k : ℝ) : ℂ) * z x₂ 0 -
            ((k ^ 2 * M.α + M.ξ - M.ρ₀ * M.ϰ * k ^ 2 * v ^ 2 : ℝ) : ℂ) * z x₂ 2 = 0 := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  rw [isRawRayleighODE_def]
  refine forall_congr' fun x₂ ↦ ?_
  rw [funext_iff, forall_fin3]
  refine and_congr ?_ (and_congr ?_ ?_) <;>
    · simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three, Matrix.map_apply, Matrix.add_apply, Matrix.transpose_apply,
        rawT_apply, rawR_apply, rawQ_apply, rawInertia_apply, Matrix.diagonal_apply_eq,
        Matrix.diagonal_apply_ne, ne_eq, Fin.reduceEq, not_false_eq_true, smul_eq_mul]
      push_cast
      field_simp [hkC]
      ring_nf

/-- Componentwise explicit equivalence for `IsRawRayleighBC` (`waves-voids.tex:783–801`) when
`k ≠ 0`. -/
theorem isRawRayleighBC_iff_explicit {k : ℝ} (hk : k ≠ 0) (z : ℝ → Fin 3 → ℂ) :
    M.IsRawRayleighBC k z ↔
      (M.μe : ℂ) * deriv z 0 0 + Complex.I * ((k * M.μe : ℝ) : ℂ) * z 0 1 = 0 ∧
        ((2 * M.μe + M.lamE : ℝ) : ℂ) * deriv z 0 1 +
          Complex.I * (((k * M.lamE : ℝ) : ℂ) * z 0 0 + (M.β : ℂ) * z 0 2) = 0 ∧
        (M.α : ℂ) * deriv z 0 2 = 0 := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  rw [isRawRayleighBC_iff, funext_iff, forall_fin3]
  refine and_congr ?_ (and_congr ?_ ?_) <;>
    · simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, Matrix.map_apply, Matrix.transpose_apply, rawT_apply, rawR_apply,
        Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, Fin.reduceEq, not_false_eq_true,
        smul_eq_mul]
      push_cast
      field_simp [hkC]
      ring_nf

private lemma hasDerivAt_rayleighPhase_x1 (k v x₁ t : ℝ) :
    HasDerivAt (fun s ↦ rayleighPhase k v s t)
      ((Complex.I * (k : ℂ)) * rayleighPhase k v x₁ t) x₁ := by
  have h0 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 x₁ := Complex.ofRealCLM.hasDerivAt
  have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * ((k : ℂ) * ((s : ℂ) - (v : ℂ) * (t : ℂ))))
      (Complex.I * (k : ℂ)) x₁ := by
    simpa [mul_one] using ((h0.sub_const ((v : ℂ) * (t : ℂ))).const_mul (k : ℂ)).const_mul
      Complex.I
  simpa [rayleighPhase, mul_comm] using h1.cexp

private lemma hasDerivAt_rayleighPhase_t (k v x₁ t : ℝ) :
    HasDerivAt (fun s ↦ rayleighPhase k v x₁ s)
      ((-Complex.I * (k : ℂ) * (v : ℂ)) * rayleighPhase k v x₁ t) t := by
  have h0 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * ((k : ℂ) * ((x₁ : ℂ) - (v : ℂ) * (s : ℂ))))
      (-Complex.I * (k : ℂ) * (v : ℂ)) t := by
    convert (((h0.const_mul (v : ℂ)).const_sub (x₁ : ℂ)).const_mul (k : ℂ)).const_mul
      Complex.I using 1
    ring
  simpa [rayleighPhase, mul_comm] using h1.cexp

private lemma deriv_re_eq {f : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    deriv (fun s ↦ (f s).re) x = (deriv f x).re :=
  (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt).deriv

private lemma deriv_proj_fin3 {z : ℝ → Fin 3 → ℂ} (hz : Differentiable ℝ z) (j : Fin 3)
    (x₂ : ℝ) : deriv (fun s ↦ z s j) x₂ = deriv z x₂ j :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j).hasFDerivAt.comp_hasDerivAt
    x₂ (hz x₂).hasDerivAt).deriv

private lemma contDiff_rayleigh_comp {z : ℝ → Fin 3 → ℂ} (hz : ContDiff ℝ 2 z)
    (k v t : ℝ) (c : ℂ) (j : Fin 3) :
    ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ (c * z q.2 j * rayleighPhase k v q.1 t).re) := by
  have hzj : ContDiff ℝ 2 (fun s ↦ z s j) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j).contDiff.comp hz
  have hq2 : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ c * z q.2 j) :=
    contDiff_const.mul (hzj.comp contDiff_snd)
  have harg : ContDiff ℝ 2
      (fun x₁ : ℝ ↦ Complex.I * ((k : ℂ) * ((x₁ : ℂ) - (v : ℂ) * (t : ℂ)))) :=
    (((Complex.ofRealCLM.contDiff.sub contDiff_const).const_smul (k : ℂ)).const_smul Complex.I)
  have hq1 : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ rayleighPhase k v q.1 t) :=
    (Complex.contDiff_exp.comp harg).comp contDiff_fst
  exact Complex.reCLM.contDiff.comp (hq2.mul hq1)

private lemma rayleigh_dx1 (k v : ℝ) (z : ℝ → Fin 3 → ℂ) (c : ℂ) (j : Fin 3)
    (x₁ x₂ t : ℝ) :
    deriv (fun s ↦ (c * z x₂ j * rayleighPhase k v s t).re) x₁ =
      (Complex.I * (k : ℂ) * (c * z x₂ j) * rayleighPhase k v x₁ t).re := by
  have hd := (hasDerivAt_rayleighPhase_x1 k v x₁ t).const_mul (c * z x₂ j)
  rw [deriv_re_eq hd.differentiableAt, hd.deriv]
  congr 1; ring

private lemma rayleigh_dx2 (k v : ℝ) {z : ℝ → Fin 3 → ℂ} (hz : Differentiable ℝ z)
    (c : ℂ) (j : Fin 3) (x₁ x₂ t : ℝ) :
    deriv (fun s ↦ (c * z s j * rayleighPhase k v x₁ t).re) x₂ =
      (c * deriv z x₂ j * rayleighPhase k v x₁ t).re := by
  have hzj : DifferentiableAt ℝ (fun s ↦ z s j) x₂ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j).differentiableAt.comp
      x₂ (hz x₂)
  have hd := (hzj.hasDerivAt.const_mul c).mul_const (rayleighPhase k v x₁ t)
  rw [deriv_re_eq hd.differentiableAt, hd.deriv, deriv_proj_fin3 hz j x₂]

/-- For `k ≠ 0` and any `C²` profile `z : ℝ → Fin 3 → ℂ` solving `IsRawRayleighODE` and
`IsRawRayleighBC`, the Rayleigh ansatz `(rayleighAnsatzDisp, rayleighAnsatzVoid)` solves the 3D
Cowin–Nunziato PDE on `ℝ³ × ℝ` and the traction-free half-space boundary conditions on
`x₂ = 0` (`waves-voids.tex:802`). -/
theorem rayleighAnsatz_solves_voidPDE_and_BC {M : MicroVoidsMedium} {k : ℝ} (hk : k ≠ 0)
    (v : ℝ) {z : ℝ → Fin 3 → ℂ} (hz : ContDiff ℝ 2 z)
    (hODE : M.IsRawRayleighODE k v z) (hBC : M.IsRawRayleighBC k z) :
    M.IsVoidPDESolution (rayleighAnsatzDisp k v z) (rayleighAnsatzVoid k v z) ∧
      M.IsTractionFreeHalfSpaceBC (rayleighAnsatzDisp k v z) (rayleighAnsatzVoid k v z) := by
  let u₁ : ℝ → ℝ → ℝ → ℝ := fun x₁ x₂ t ↦ (z x₂ 0 * rayleighPhase k v x₁ t).re
  let u₂ : ℝ → ℝ → ℝ → ℝ := fun x₁ x₂ t ↦ (z x₂ 1 * rayleighPhase k v x₁ t).re
  let ζ₀ : ℝ → ℝ → ℝ → ℝ := fun x₁ x₂ t ↦ (Complex.I * z x₂ 2 * rayleighPhase k v x₁ t).re
  have hu_eq : rayleighAnsatzDisp k v z = planeStrainDisp u₁ u₂ := by
    ext x t i; fin_cases i <;> rfl
  have hζ_eq : rayleighAnsatzVoid k v z = planeStrainVoid ζ₀ := rfl
  have hz_diff : Differentiable ℝ z := hz.differentiable (by norm_num)
  have hdz_diff : Differentiable ℝ (deriv z) := by
    have hfun : deriv z = fun x₂ ↦ fderiv ℝ z x₂ 1 := by ext x₂; rfl
    rw [hfun]
    exact (ContinuousLinearMap.apply ℝ (Fin 3 → ℂ) (1 : ℝ)).differentiable.comp
      ((hz.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num))
  have hddx1 : ∀ (c : ℂ) (j : Fin 3) (x₁ x₂ t : ℝ),
      deriv (deriv (fun s ↦ (c * z x₂ j * rayleighPhase k v s t).re)) x₁ =
        (-((k : ℂ) ^ 2) * (c * z x₂ j) * rayleighPhase k v x₁ t).re := fun c j x₁ x₂ t ↦ by
    have hfun : deriv (fun s ↦ (c * z x₂ j * rayleighPhase k v s t).re) =
        fun s ↦ ((Complex.I * (k : ℂ) * c) * z x₂ j * rayleighPhase k v s t).re :=
      funext fun s ↦ by rw [rayleigh_dx1 k v z c j s x₂ t]; congr 1; ring
    rw [hfun, rayleigh_dx1]
    congr 1; simp only [mul_assoc, sq]; linear_combination
      ((k : ℂ) ^ 2 * c * z x₂ j * rayleighPhase k v x₁ t) * Complex.I_sq
  have hddx2 : ∀ (c : ℂ) (j : Fin 3) (x₁ x₂ t : ℝ),
      deriv (deriv (fun s ↦ (c * z s j * rayleighPhase k v x₁ t).re)) x₂ =
        (c * deriv (deriv z) x₂ j * rayleighPhase k v x₁ t).re := fun c j x₁ x₂ t ↦ by
    have hfun : deriv (fun s ↦ (c * z s j * rayleighPhase k v x₁ t).re) =
        fun s ↦ (c * deriv z s j * rayleighPhase k v x₁ t).re :=
      funext fun s ↦ rayleigh_dx2 k v hz_diff c j x₁ s t
    rw [hfun, rayleigh_dx2 k v hdz_diff]
  have hdx2x1 : ∀ (c : ℂ) (j : Fin 3) (x₁ x₂ t : ℝ),
      deriv (fun y₂ ↦ deriv (fun y₁ ↦ (c * z y₂ j * rayleighPhase k v y₁ t).re) x₁) x₂ =
        (Complex.I * (k : ℂ) * (c * deriv z x₂ j) * rayleighPhase k v x₁ t).re :=
    fun c j x₁ x₂ t ↦ by
      have hfun : (fun y₂ ↦ deriv (fun y₁ ↦ (c * z y₂ j * rayleighPhase k v y₁ t).re) x₁) =
          fun y₂ ↦ ((Complex.I * (k : ℂ) * c) * z y₂ j * rayleighPhase k v x₁ t).re := by
        ext y₂; rw [rayleigh_dx1]; congr 1; ring
      rw [hfun, rayleigh_dx2 k v hz_diff]; congr 1; ring
  have hddt : ∀ (c : ℂ) (j : Fin 3) (x₁ x₂ t : ℝ),
      deriv (deriv (fun s ↦ (c * z x₂ j * rayleighPhase k v x₁ s).re)) t =
        (-((k : ℂ) ^ 2 * (v : ℂ) ^ 2) * (c * z x₂ j) * rayleighPhase k v x₁ t).re :=
    fun c j x₁ x₂ t ↦ by
      have hd1 : ∀ s, deriv (fun r ↦ (c * z x₂ j * rayleighPhase k v x₁ r).re) s =
          ((-Complex.I * (k : ℂ) * (v : ℂ) * (c * z x₂ j)) * rayleighPhase k v x₁ s).re :=
        fun s ↦ by
          have hd := (hasDerivAt_rayleighPhase_t k v x₁ s).const_mul (c * z x₂ j)
          rw [deriv_re_eq hd.differentiableAt, hd.deriv]; congr 1; ring
      have hfun : deriv (fun r ↦ (c * z x₂ j * rayleighPhase k v x₁ r).re) =
          fun s ↦ ((-Complex.I * (k : ℂ) * (v : ℂ) * (c * z x₂ j)) *
            rayleighPhase k v x₁ s).re :=
        funext hd1
      rw [hfun]
      have hd := (hasDerivAt_rayleighPhase_t k v x₁ t).const_mul
        (-Complex.I * (k : ℂ) * (v : ℂ) * (c * z x₂ j))
      rw [deriv_re_eq hd.differentiableAt, hd.deriv]
      congr 1; linear_combination
        ((k : ℂ) ^ 2 * (v : ℂ) ^ 2 * c * z x₂ j * rayleighPhase k v x₁ t) * Complex.I_sq
  have hre_smul : ∀ (a : ℝ) (w : ℂ), a * w.re = ((a : ℂ) * w).re := fun a w ↦ by simp
  have hODE_exp := (M.isRawRayleighODE_iff_explicit hk v z).mp hODE
  have hBC_exp := (M.isRawRayleighBC_iff_explicit hk z).mp hBC
  have hu₁_c2 : ∀ t : ℝ, ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ u₁ q.1 q.2 t) :=
    fun t ↦ by simpa [u₁] using contDiff_rayleigh_comp hz k v t 1 0
  have hu₂_c2 : ∀ t : ℝ, ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ u₂ q.1 q.2 t) :=
    fun t ↦ by simpa [u₂] using contDiff_rayleigh_comp hz k v t 1 1
  have hζ_c2 : ∀ t : ℝ, ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ ζ₀ q.1 q.2 t) :=
    fun t ↦ by simpa [ζ₀] using contDiff_rayleigh_comp hz k v t Complex.I 2
  rw [hu_eq, hζ_eq]
  constructor
  · rw [M.isVoidPDESolution_planeStrain_iff u₁ u₂ ζ₀ hu₁_c2 hu₂_c2 hζ_c2,
      isPlaneStrainVoidPDESolution_def]
    refine ⟨fun x₁ x₂ t ↦ ?_, fun x₁ x₂ t ↦ ?_, fun x₁ x₂ t ↦ ?_⟩
    · obtain ⟨hrow0, _, _⟩ := hODE_exp x₂
      have h1 := hddx1 1 0 x₁ x₂ t; have h2 := hdx2x1 1 1 x₁ x₂ t
      have h3 := hddx2 1 0 x₁ x₂ t; have h4 := rayleigh_dx1 k v z Complex.I 2 x₁ x₂ t
      have ht := hddt 1 0 x₁ x₂ t
      simp only [one_mul, u₁, u₂, ζ₀] at h1 h2 h3 h4 ht ⊢
      rw [h1, h2, h3, h4, ht]
      have hcomb :
          (M.lamE + 2 * M.μe) * (-((k : ℂ) ^ 2) * z x₂ 0 * rayleighPhase k v x₁ t).re +
            (M.lamE + M.μe) * (Complex.I * (k : ℂ) * deriv z x₂ 1 * rayleighPhase k v x₁ t).re +
            M.μe * (deriv (deriv z) x₂ 0 * rayleighPhase k v x₁ t).re +
            M.β * (Complex.I * (k : ℂ) * (Complex.I * z x₂ 2) * rayleighPhase k v x₁ t).re -
            M.ρ₀ * (-((k : ℂ) ^ 2 * (v : ℂ) ^ 2) * z x₂ 0 * rayleighPhase k v x₁ t).re =
          ((((M.μe : ℂ) * deriv (deriv z) x₂ 0 +
              Complex.I * ((k * (M.lamE + M.μe) : ℝ) : ℂ) * deriv z x₂ 1 -
              ((k ^ 2 * (2 * M.μe + M.lamE) - M.ρ₀ * k ^ 2 * v ^ 2 : ℝ) : ℂ) * z x₂ 0 -
              ((M.β * k : ℝ) : ℂ) * z x₂ 2)) * rayleighPhase k v x₁ t).re := by
        simp only [hre_smul, ← Complex.add_re, ← Complex.sub_re]
        congr 1; push_cast
        linear_combination ((M.β : ℂ) * (k : ℂ) * z x₂ 2 * rayleighPhase k v x₁ t) * Complex.I_sq
      exact sub_eq_zero.mp (hcomb.trans (by rw [hrow0, zero_mul, Complex.zero_re]))
    · obtain ⟨_, hrow1, _⟩ := hODE_exp x₂
      have h1 := hddx1 1 1 x₁ x₂ t; have h2 := hdx2x1 1 0 x₁ x₂ t
      have h3 := hddx2 1 1 x₁ x₂ t; have h4 := rayleigh_dx2 k v hz_diff Complex.I 2 x₁ x₂ t
      have ht := hddt 1 1 x₁ x₂ t
      simp only [one_mul, u₁, u₂, ζ₀] at h1 h2 h3 h4 ht ⊢
      rw [h1, h2, h3, h4, ht]
      have hcomb :
          M.μe * (-((k : ℂ) ^ 2) * z x₂ 1 * rayleighPhase k v x₁ t).re +
            (M.lamE + M.μe) * (Complex.I * (k : ℂ) * deriv z x₂ 0 * rayleighPhase k v x₁ t).re +
            (M.lamE + 2 * M.μe) * (deriv (deriv z) x₂ 1 * rayleighPhase k v x₁ t).re +
            M.β * (Complex.I * deriv z x₂ 2 * rayleighPhase k v x₁ t).re -
            M.ρ₀ * (-((k : ℂ) ^ 2 * (v : ℂ) ^ 2) * z x₂ 1 * rayleighPhase k v x₁ t).re =
          ((((M.lamE + 2 * M.μe : ℝ) : ℂ) * deriv (deriv z) x₂ 1 +
              Complex.I * (((k * (M.μe + M.lamE) : ℝ) : ℂ) * deriv z x₂ 0 +
                (M.β : ℂ) * deriv z x₂ 2) -
              ((k ^ 2 * M.μe - M.ρ₀ * k ^ 2 * v ^ 2 : ℝ) : ℂ) * z x₂ 1) *
            rayleighPhase k v x₁ t).re := by
        simp only [hre_smul, ← Complex.add_re, ← Complex.sub_re]
        congr 1; push_cast; ring
      exact sub_eq_zero.mp (hcomb.trans (by rw [hrow1, zero_mul, Complex.zero_re]))
    · obtain ⟨_, _, hrow2⟩ := hODE_exp x₂
      have h1 := hddx1 Complex.I 2 x₁ x₂ t; have h2 := hddx2 Complex.I 2 x₁ x₂ t
      have h3 := rayleigh_dx1 k v z 1 0 x₁ x₂ t; have h4 := rayleigh_dx2 k v hz_diff 1 1 x₁ x₂ t
      have ht := hddt Complex.I 2 x₁ x₂ t
      simp only [one_mul, u₁, u₂, ζ₀] at h1 h2 h3 h4 ht ⊢
      rw [h1, h2, h3, h4, ht]
      have hcomb :
          M.α * ((-((k : ℂ) ^ 2) * (Complex.I * z x₂ 2) * rayleighPhase k v x₁ t).re +
              (Complex.I * deriv (deriv z) x₂ 2 * rayleighPhase k v x₁ t).re) -
            M.ξ * (Complex.I * z x₂ 2 * rayleighPhase k v x₁ t).re -
            M.β * ((Complex.I * (k : ℂ) * z x₂ 0 * rayleighPhase k v x₁ t).re +
              (deriv z x₂ 1 * rayleighPhase k v x₁ t).re) -
            M.ρ₀ * M.ϰ *
              (-((k : ℂ) ^ 2 * (v : ℂ) ^ 2) * (Complex.I * z x₂ 2) *
                rayleighPhase k v x₁ t).re =
          (Complex.I * ((M.α : ℂ) * deriv (deriv z) x₂ 2 +
              Complex.I * (M.β : ℂ) * deriv z x₂ 1 - ((M.β * k : ℝ) : ℂ) * z x₂ 0 -
              ((k ^ 2 * M.α + M.ξ - M.ρ₀ * M.ϰ * k ^ 2 * v ^ 2 : ℝ) : ℂ) * z x₂ 2) *
            rayleighPhase k v x₁ t).re := by
        simp only [hre_smul, ← Complex.add_re, ← Complex.sub_re]
        congr 1; push_cast
        linear_combination (-(M.β : ℂ) * deriv z x₂ 1 * rayleighPhase k v x₁ t) * Complex.I_sq
      exact sub_eq_zero.mp (hcomb.trans (by rw [hrow2, mul_zero, zero_mul, Complex.zero_re]))
  · rw [M.isTractionFreeHalfSpaceBC_planeStrain_iff u₁ u₂ ζ₀
        (fun x₁ t ↦ (hu₁_c2 t).differentiable (by norm_num) (x₁, 0))
        (fun x₁ t ↦ (hu₂_c2 t).differentiable (by norm_num) (x₁, 0))
        (fun x₁ t ↦ (hζ_c2 t).differentiable (by norm_num) (x₁, 0)),
      isPlaneStrainTractionFreeBC_iff]
    intro x₁ t
    obtain ⟨hb0, hb1, hb2⟩ := hBC_exp
    refine ⟨?_, ?_, ?_⟩
    · have h1 := rayleigh_dx2 k v hz_diff 1 0 x₁ 0 t
      have h2 := rayleigh_dx1 k v z 1 1 x₁ 0 t
      simp only [one_mul, u₁, u₂] at h1 h2 ⊢; rw [h1, h2]
      have hcomb : M.μe * (deriv z 0 0 * rayleighPhase k v x₁ t).re +
            M.μe * (Complex.I * (k : ℂ) * z 0 1 * rayleighPhase k v x₁ t).re =
          (((M.μe : ℂ) * deriv z 0 0 + Complex.I * ((k * M.μe : ℝ) : ℂ) * z 0 1) *
            rayleighPhase k v x₁ t).re := by
        simp only [hre_smul, ← Complex.add_re]; congr 1; push_cast; ring
      exact hcomb.trans (by rw [hb0, zero_mul, Complex.zero_re])
    · have h1 := rayleigh_dx2 k v hz_diff 1 1 x₁ 0 t
      have h2 := rayleigh_dx1 k v z 1 0 x₁ 0 t
      simp only [one_mul, u₁, u₂, ζ₀] at h1 h2 ⊢; rw [h1, h2]
      have hcomb : (M.lamE + 2 * M.μe) * (deriv z 0 1 * rayleighPhase k v x₁ t).re +
            M.lamE * (Complex.I * (k : ℂ) * z 0 0 * rayleighPhase k v x₁ t).re +
            M.β * (Complex.I * z 0 2 * rayleighPhase k v x₁ t).re =
          ((((2 * M.μe + M.lamE : ℝ) : ℂ) * deriv z 0 1 +
              Complex.I * (((k * M.lamE : ℝ) : ℂ) * z 0 0 + (M.β : ℂ) * z 0 2)) *
            rayleighPhase k v x₁ t).re := by
        simp only [hre_smul, ← Complex.add_re]; congr 1; push_cast; ring
      exact hcomb.trans (by rw [hb1, zero_mul, Complex.zero_re])
    · have h1 := rayleigh_dx2 k v hz_diff Complex.I 2 x₁ 0 t
      simp only [ζ₀] at h1 ⊢; rw [h1]
      have hcomb : M.α * (Complex.I * deriv z 0 2 * rayleighPhase k v x₁ t).re =
          (Complex.I * ((M.α : ℂ) * deriv z 0 2) * rayleighPhase k v x₁ t).re := by
        simp only [hre_smul]; congr 1; ring
      exact hcomb.trans (by rw [hb2, mul_zero, zero_mul, Complex.zero_re])

private lemma rawInertiaSqrt_mul_rawInertiaInvSqrt (M : MicroVoidsMedium) :
    M.rawInertiaSqrt * M.rawInertiaInvSqrt = 1 := by
  have hρ : 0 < √M.ρ₀ := Real.sqrt_pos.mpr M.hρ₀
  have hρϰ : 0 < √(M.ρ₀ * M.ϰ) := Real.sqrt_pos.mpr (mul_pos M.hρ₀ M.hϰ)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, Matrix.mul_apply, mul_inv_cancel₀ hρ.ne', mul_inv_cancel₀ hρϰ.ne']

private lemma rawInertiaInvSqrt_mul_rawInertia_mul_rawInertiaInvSqrt (M : MicroVoidsMedium) :
    M.rawInertiaInvSqrt * M.rawInertia * M.rawInertiaInvSqrt = 1 := by
  have hρ : 0 < √M.ρ₀ := Real.sqrt_pos.mpr M.hρ₀
  have hρϰ : 0 < √(M.ρ₀ * M.ϰ) := Real.sqrt_pos.mpr (mul_pos M.hρ₀ M.hϰ)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, Matrix.mul_apply]
  · field_simp [hρ.ne']; nlinarith [Real.sq_sqrt M.hρ₀.le]
  · field_simp [hρ.ne']; nlinarith [Real.sq_sqrt M.hρ₀.le]
  · field_simp [hρϰ.ne']; nlinarith [Real.sq_sqrt (mul_pos M.hρ₀ M.hϰ).le]

private lemma map_ofReal_mul3 (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_ofReal_one3 : (1 : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

private lemma map_ofReal_add3 (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    (A + B).map Complex.ofReal = A.map Complex.ofReal + B.map Complex.ofReal := by
  ext i j; simp

private lemma deriv_mulVec_of_inv {A B : Matrix (Fin 3) (Fin 3) ℂ}
    (hBA : B * A = 1) (z : ℝ → Fin 3 → ℂ) (x₂ : ℝ) :
    deriv (fun s ↦ A *ᵥ z s) x₂ = A *ᵥ deriv z x₂ := by
  let L : (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℂ) :=
    (Matrix.mulVecLin A).toContinuousLinearMap.restrictScalars ℝ
  let L' : (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℂ) :=
    (Matrix.mulVecLin B).toContinuousLinearMap.restrictScalars ℝ
  have hLL' : ∀ v, L' (L v) = v := fun v ↦ by
    change B *ᵥ (A *ᵥ v) = v; rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
  by_cases hz : DifferentiableAt ℝ z x₂
  · exact (L.hasFDerivAt.comp_hasDerivAt x₂ hz.hasDerivAt).deriv
  · have hLz : ¬ DifferentiableAt ℝ (fun s ↦ A *ᵥ z s) x₂ := fun h ↦ by
      apply hz
      have hcomp : z = fun s ↦ L' (L (z s)) := funext fun s ↦ (hLL' (z s)).symm
      rw [hcomp]
      exact L'.differentiableAt.comp x₂ h
    rw [deriv_zero_of_not_differentiableAt hz, deriv_zero_of_not_differentiableAt hLz,
      Matrix.mulVec_zero]

/-- Mass-normalization equivalence `\eqref{11t}`–`\eqref{n11}`: under
`y(x₂) = Î^{1/2} z(x₂)` (equivalently `z(x₂) = Î^{-1/2} y(x₂)`), `IsRawRayleighODE` and
`IsRawRayleighBC` are equivalent to `IsNormRayleighODE` and `IsNormRayleighBC`. -/
theorem isRawRayleigh_iff_isNormRayleigh (k v : ℝ) (z : ℝ → Fin 3 → ℂ) :
    let y : ℝ → Fin 3 → ℂ := fun x₂ ↦ M.rawInertiaSqrt.map Complex.ofReal *ᵥ z x₂
    (M.IsRawRayleighODE k v z ↔ M.IsNormRayleighODE k v y) ∧
      (M.IsRawRayleighBC k z ↔ M.IsNormRayleighBC k y) := by
  intro y
  let D : Matrix (Fin 3) (Fin 3) ℂ := M.rawInertiaSqrt.map Complex.ofReal
  let Dinv : Matrix (Fin 3) (Fin 3) ℂ := M.rawInertiaInvSqrt.map Complex.ofReal
  have hDinvD : Dinv * D = 1 := by
    rw [← map_ofReal_mul3, (M.voidMatrices_eq_conj k).1, map_ofReal_one3]
  have hDDinv : D * Dinv = 1 := by
    rw [← map_ofReal_mul3, M.rawInertiaSqrt_mul_rawInertiaInvSqrt, map_ofReal_one3]
  have hDinv_symm : M.rawInertiaInvSqrtᵀ = M.rawInertiaInvSqrt := by
    rw [rawInertiaInvSqrt_def]; exact Matrix.isSymm_diagonal _
  have hconj := M.voidMatrices_eq_conj k
  have hTℂ : (M.voidT k).map Complex.ofReal = Dinv * (M.rawT k).map Complex.ofReal * Dinv := by
    rw [hconj.2.1, map_ofReal_mul3, map_ofReal_mul3]
  have hRℂ : (M.voidR k).map Complex.ofReal = Dinv * (M.rawR k).map Complex.ofReal * Dinv := by
    rw [hconj.2.2.1, map_ofReal_mul3, map_ofReal_mul3]
  have hRTℂ :
      ((M.voidR k)ᵀ).map Complex.ofReal = Dinv * ((M.rawR k)ᵀ).map Complex.ofReal * Dinv := by
    rw [hconj.2.2.1, Matrix.transpose_mul, Matrix.transpose_mul, hDinv_symm, Matrix.mul_assoc,
      map_ofReal_mul3, map_ofReal_mul3, ← Matrix.mul_assoc]
  have hQℂ : (M.voidQ k).map Complex.ofReal = Dinv * (M.rawQ k).map Complex.ofReal * Dinv := by
    rw [hconj.2.2.2, map_ofReal_mul3, map_ofReal_mul3]
  have hIℂ : Dinv * M.rawInertia.map Complex.ofReal * Dinv = 1 := by
    rw [← map_ofReal_mul3, ← map_ofReal_mul3,
      M.rawInertiaInvSqrt_mul_rawInertia_mul_rawInertiaInvSqrt, map_ofReal_one3]
  have hy_fun : y = fun s ↦ D *ᵥ z s := rfl
  have hdy : ∀ x₂, deriv y x₂ = D *ᵥ deriv z x₂ := fun x₂ ↦
    deriv_mulVec_of_inv hDinvD z x₂
  have hddy : ∀ x₂, deriv (deriv y) x₂ = D *ᵥ deriv (deriv z) x₂ := fun x₂ ↦ by
    have h1 : deriv y = fun s ↦ D *ᵥ deriv z s := funext hdy
    rw [h1]
    exact deriv_mulVec_of_inv hDinvD (deriv z) x₂
  have hDinv_inj : ∀ w : Fin 3 → ℂ, Dinv *ᵥ w = 0 ↔ w = 0 := fun w ↦ by
    refine ⟨fun hw ↦ ?_, fun hw ↦ by rw [hw, Matrix.mulVec_zero]⟩
    calc w = (D * Dinv) *ᵥ w := by rw [hDDinv, Matrix.one_mulVec]
      _ = D *ᵥ (Dinv *ᵥ w) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hw, Matrix.mulVec_zero]
  constructor
  · rw [isRawRayleighODE_def, isNormRayleighODE_def]
    refine forall_congr' fun x₂ ↦ ?_
    have hlhs :
        ((1 / k ^ 2 : ℝ) : ℂ) • (M.voidT k).map Complex.ofReal *ᵥ deriv (deriv y) x₂ +
          (Complex.I / (k : ℂ)) • (M.voidR k + (M.voidR k)ᵀ).map Complex.ofReal *ᵥ deriv y x₂ -
          (M.voidQ k).map Complex.ofReal *ᵥ y x₂ +
          ((k ^ 2 * v ^ 2 : ℝ) : ℂ) • y x₂ =
        Dinv *ᵥ (((1 / k ^ 2 : ℝ) : ℂ) • (M.rawT k).map Complex.ofReal *ᵥ deriv (deriv z) x₂ +
          (Complex.I / (k : ℂ)) • (M.rawR k + (M.rawR k)ᵀ).map Complex.ofReal *ᵥ deriv z x₂ -
          (M.rawQ k).map Complex.ofReal *ᵥ z x₂ +
          ((k ^ 2 * v ^ 2 : ℝ) : ℂ) • M.rawInertia.map Complex.ofReal *ᵥ z x₂) := by
      rw [hddy x₂, hdy x₂, hy_fun, map_ofReal_add3, map_ofReal_add3, hTℂ, hRℂ, hRTℂ, hQℂ]
      simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
        Matrix.mulVec_mulVec, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hDinvD,
        Matrix.mul_one]
      have hII : Dinv *ᵥ (M.rawInertia.map Complex.ofReal *ᵥ z x₂) = D *ᵥ z x₂ := by
        calc Dinv *ᵥ (M.rawInertia.map Complex.ofReal *ᵥ z x₂)
            = (Dinv * M.rawInertia.map Complex.ofReal * (Dinv * D)) *ᵥ z x₂ := by
              rw [hDinvD, Matrix.mul_one, Matrix.mulVec_mulVec]
          _ = ((Dinv * M.rawInertia.map Complex.ofReal * Dinv) * D) *ᵥ z x₂ := by
              simp only [Matrix.mul_assoc]
          _ = D *ᵥ z x₂ := by rw [hIℂ, Matrix.one_mul]
      rw [← hII, Matrix.mulVec_mulVec]
    rw [hlhs, hDinv_inj]
  · rw [isRawRayleighBC_iff, isNormRayleighBC_iff]
    have hlhs :
        ((1 / k ^ 2 : ℝ) : ℂ) • (M.voidT k).map Complex.ofReal *ᵥ deriv y 0 +
          (Complex.I / (k : ℂ)) • ((M.voidR k)ᵀ).map Complex.ofReal *ᵥ y 0 =
        Dinv *ᵥ (((1 / k ^ 2 : ℝ) : ℂ) • (M.rawT k).map Complex.ofReal *ᵥ deriv z 0 +
          (Complex.I / (k : ℂ)) • ((M.rawR k)ᵀ).map Complex.ofReal *ᵥ z 0) := by
      rw [hdy 0, hy_fun, hTℂ, hRTℂ]
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.mul_assoc, hDinvD, Matrix.mul_one]
    rw [hlhs, hDinv_inj]

/-! ### Section 7.1: Exponential Riccati Profile and 3D Rayleigh Wave Reconstruction -/

/-- Fu–Mielke exponential profile `y(x₂) = exp(-(k x₂) ℰ_v) y₀` (`\eqref{08}`). -/
def expRayleighProfile (k v : ℝ) (y₀ : Fin 3 → ℂ) (x₂ : ℝ) : Fin 3 → ℂ :=
  NormedSpace.exp ((-(k * x₂) : ℂ) • M.voidDecayMatrix k v) *ᵥ y₀

theorem expRayleighProfile_def (k v : ℝ) (y₀ : Fin 3 → ℂ) (x₂ : ℝ) :
    M.expRayleighProfile k v y₀ x₂ =
      NormedSpace.exp ((-(k * x₂) : ℂ) • M.voidDecayMatrix k v) *ᵥ y₀ := by rfl

@[simp] theorem expRayleighProfile_zero (k v : ℝ) (y₀ : Fin 3 → ℂ) :
    M.expRayleighProfile k v y₀ 0 = y₀ := by
  simp [expRayleighProfile_def]

private lemma expRayleighProfile_contDiff_and_deriv (k v : ℝ) (y₀ : Fin 3 → ℂ) :
    let E := M.voidDecayMatrix k v
    ContDiff ℝ 2 (M.expRayleighProfile k v y₀) ∧
      ∀ x₂ : ℝ, deriv (M.expRayleighProfile k v y₀) x₂ =
        (-(k : ℂ)) • (E *ᵥ M.expRayleighProfile k v y₀ x₂) := by
  intro E
  open scoped Matrix.Norms.Operator in
  let A : Matrix (Fin 3) (Fin 3) ℂ := (-(k : ℂ)) • E
  have harg_eq : ∀ s : ℝ, (-(k * s) : ℂ) • E = (s : ℂ) • A := fun s ↦ by
    ext i j; simp [A]; ring
  have hexp_c2 : ContDiff ℝ 2 (fun x₂ : ℝ ↦ NormedSpace.exp ((-(k * x₂) : ℂ) • E)) := by
    have hfun : (fun x₂ : ℝ ↦ NormedSpace.exp ((-(k * x₂) : ℂ) • E)) =
        fun x₂ : ℝ ↦ NormedSpace.exp ((x₂ : ℂ) • A) :=
      funext fun s ↦ congrArg NormedSpace.exp (harg_eq s)
    have hline : ContDiff ℝ 2 (fun x₂ : ℝ ↦ (x₂ : ℂ) • A) :=
      (Complex.ofRealCLM.contDiff).smul contDiff_const
    have hexp_top : ContDiff ℝ 2
        (NormedSpace.exp : Matrix (Fin 3) (Fin 3) ℂ → Matrix (Fin 3) (Fin 3) ℂ) :=
      contDiff_iff_contDiffAt.mpr fun B ↦ (NormedSpace.exp_analytic B).contDiffAt
    rw [hfun]
    exact hexp_top.comp hline
  let L : Matrix (Fin 3) (Fin 3) ℂ →L[ℝ] (Fin 3 → ℂ) :=
    ({ toFun := fun B ↦ B *ᵥ y₀
       map_add' := fun B₁ B₂ ↦ Matrix.add_mulVec B₁ B₂ y₀
       map_smul' := fun r B ↦ by
         ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] } :
      Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℝ] (Fin 3 → ℂ)).toContinuousLinearMap
  have hc2 : ContDiff ℝ 2 (M.expRayleighProfile k v y₀) := L.contDiff.comp hexp_c2
  refine ⟨hc2, fun x₂ ↦ ?_⟩
  have h1 : HasDerivAt (fun w : ℂ ↦ NormedSpace.exp (w • A))
      (A * NormedSpace.exp ((x₂ : ℂ) • A)) (x₂ : ℂ) :=
    hasDerivAt_exp_smul_const' A (x₂ : ℂ)
  have h0 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 x₂ := Complex.ofRealCLM.hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • A))
      (A * NormedSpace.exp ((x₂ : ℂ) • A)) x₂ := by
    have h2' := h1.scomp x₂ h0
    rw [one_smul] at h2'
    exact h2'
  have hfun : M.expRayleighProfile k v y₀ = L ∘ fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • A) :=
    funext fun s ↦ congrArg (fun B ↦ B *ᵥ y₀) (congrArg NormedSpace.exp (harg_eq s))
  have h3 := L.hasFDerivAt.comp_hasDerivAt x₂ h2
  rw [hfun, h3.deriv, ← hfun]
  change (A * NormedSpace.exp ((x₂ : ℂ) • A)) *ᵥ y₀ =
    (-(k : ℂ)) • (E *ᵥ M.expRayleighProfile k v y₀ x₂)
  rw [show A = (-(k : ℂ)) • E from rfl, Matrix.smul_mul, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, expRayleighProfile_def, harg_eq x₂]

/-- Exponential Riccati profile theorem (`\eqref{08}`–`\eqref{12}`): under `M.IsWaveAdmissible`,
`k ≠ 0`, and subsonic speed `0 ≤ v < M.limitingSpeed k`, `y = M.expRayleighProfile k v y₀` is
`C²`, solves `M.IsNormRayleighODE k v y`, and satisfies `M.IsNormRayleighBC k y` iff
`M.voidImpedanceMatrix k v *ᵥ y₀ = 0`. -/
theorem expRayleighProfile_solves_normODE_and_BC {M : MicroVoidsMedium}
    (h : M.IsWaveAdmissible) {k v : ℝ} (hk : k ≠ 0) (hv0 : 0 ≤ v) (hv : v < M.limitingSpeed k)
    (y₀ : Fin 3 → ℂ) :
    let y := M.expRayleighProfile k v y₀
    ContDiff ℝ 2 y ∧ M.IsNormRayleighODE k v y ∧
      (M.IsNormRayleighBC k y ↔ M.voidImpedanceMatrix k v *ᵥ y₀ = 0) := by
  intro y
  obtain ⟨hc2, hdy⟩ := M.expRayleighProfile_contDiff_and_deriv k v y₀
  let E : Matrix (Fin 3) (Fin 3) ℂ := M.voidDecayMatrix k v
  have hddy : ∀ x₂ : ℝ, deriv (deriv y) x₂ = ((k : ℂ) ^ 2) • (E ^ 2 *ᵥ y x₂) := fun x₂ ↦ by
    have hfun : deriv y = fun s ↦ (-(k : ℂ)) • (E *ᵥ y s) := funext hdy
    let L : (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℂ) :=
      ((LinearMap.lsmul ℂ (Fin 3 → ℂ) (-(k : ℂ)) ∘ₗ
        Matrix.mulVecLin E).toContinuousLinearMap).restrictScalars ℝ
    have hder : HasDerivAt (fun s ↦ L (y s)) (L (deriv y x₂)) x₂ :=
      L.hasFDerivAt.comp_hasDerivAt x₂ (hc2.differentiable (by norm_num) x₂).hasDerivAt
    change deriv (fun s ↦ deriv y s) x₂ = _
    rw [hfun]
    change deriv (fun s ↦ L (y s)) x₂ = _
    rw [hder.deriv]
    change (-(k : ℂ)) • (E *ᵥ deriv y x₂) = _
    rw [hdy x₂, Matrix.mulVec_smul, smul_smul, neg_mul_neg, ← sq, sq E, Matrix.mulVec_mulVec]
  have hT := M.subsonic_strohFamilyT_posDef h hk hv0 hv
  have hquad := Matrix.surfaceDecayMatrix_quad_eq hT
  have hTTinv : (M.voidT k) * (M.voidT k)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (M.voidT_posDef h hk).isUnit)
  have hTE : (M.voidT k).map Complex.ofReal * E =
      M.voidImpedanceMatrix k v + Complex.I • ((M.voidR k)ᵀ).map Complex.ofReal := by
    dsimp only [E]
    rw [voidDecayMatrix_def, voidImpedanceMatrix_def, Matrix.surfaceDecayMatrix_def,
      ← Matrix.mul_assoc, ← map_ofReal_mul3, hTTinv, map_ofReal_one3, Matrix.one_mul]
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  refine ⟨hc2, fun x₂ ↦ ?_, ?_⟩
  · have hlhs :
        ((1 / k ^ 2 : ℝ) : ℂ) • (M.voidT k).map Complex.ofReal *ᵥ deriv (deriv y) x₂ +
          (Complex.I / (k : ℂ)) • (M.voidR k + (M.voidR k)ᵀ).map Complex.ofReal *ᵥ deriv y x₂ -
          (M.voidQ k).map Complex.ofReal *ᵥ y x₂ +
          ((k ^ 2 * v ^ 2 : ℝ) : ℂ) • y x₂ =
        ((M.voidT k).map Complex.ofReal * E ^ 2 -
          Complex.I • (M.voidR k + (M.voidR k)ᵀ).map Complex.ofReal * E -
          (M.voidQ k - (k ^ 2 * v ^ 2) • 1).map Complex.ofReal) *ᵥ y x₂ := by
      rw [hddy x₂, hdy x₂]
      simp only [Matrix.mulVec_smul, smul_smul]
      have hc1 : ((1 / k ^ 2 : ℝ) : ℂ) * (k : ℂ) ^ 2 = 1 := by push_cast; field_simp [hkC]
      have hc2' : (Complex.I / (k : ℂ)) * -(k : ℂ) = -Complex.I := by field_simp [hkC]
      rw [hc1, hc2', one_smul, neg_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        ← Matrix.smul_mulVec, ← Matrix.smul_mul]
      have hQsplit : (M.voidQ k - (k ^ 2 * v ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).map
          Complex.ofReal =
          (M.voidQ k).map Complex.ofReal - ((k ^ 2 * v ^ 2 : ℝ) : ℂ) • 1 := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hQsplit, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec]
      abel
    rw [hlhs]
    dsimp only [E]
    rw [voidDecayMatrix_def, hquad, Matrix.zero_mulVec]
  · rw [isNormRayleighBC_iff]
    have hbc_eq :
        ((1 / k ^ 2 : ℝ) : ℂ) • (M.voidT k).map Complex.ofReal *ᵥ deriv y 0 +
          (Complex.I / (k : ℂ)) • ((M.voidR k)ᵀ).map Complex.ofReal *ᵥ y 0 =
        (-(k : ℂ)⁻¹) • (M.voidImpedanceMatrix k v *ᵥ y₀) := by
      rw [hdy 0, show y 0 = y₀ from M.expRayleighProfile_zero k v y₀, M.expRayleighProfile_zero]
      simp only [Matrix.mulVec_smul, smul_smul]
      have hc1 : ((1 / k ^ 2 : ℝ) : ℂ) * -(k : ℂ) = -(k : ℂ)⁻¹ := by push_cast; field_simp [hkC]
      rw [hc1, Matrix.mulVec_mulVec, hTE, Matrix.add_mulVec, Matrix.smul_mulVec, smul_add,
        smul_smul, show -(k : ℂ)⁻¹ * Complex.I = -(Complex.I / (k : ℂ)) by ring,
        add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]
    rw [hbc_eq, smul_eq_zero]
    simp [neg_ne_zero.mpr (inv_ne_zero hkC)]

/-- Full 3D half-space Rayleigh wave reconstruction from any nontrivial kernel vector `y₀ ≠ 0`
of `M.voidImpedanceMatrix k v` at subsonic speed `0 ≤ v < M.limitingSpeed k` (`\eqref{08}`–
`\eqref{12}`). -/
theorem rayleighWave_of_secular_kernel {M : MicroVoidsMedium} (h : M.IsWaveAdmissible)
    {k v : ℝ} (hk : 0 < k) (hv0 : 0 ≤ v) (hv : v < M.limitingSpeed k)
    {y₀ : Fin 3 → ℂ} (hy₀ : y₀ ≠ 0) (hker : M.voidImpedanceMatrix k v *ᵥ y₀ = 0) :
    let z : ℝ → Fin 3 → ℂ :=
      fun x₂ ↦ M.rawInertiaInvSqrt.map Complex.ofReal *ᵥ M.expRayleighProfile k v y₀ x₂
    let u := rayleighAnsatzDisp k v z
    let ζ := rayleighAnsatzVoid k v z
    M.IsVoidPDESolution u ζ ∧
      M.IsTractionFreeHalfSpaceBC u ζ ∧
      M.IsHalfSpaceDecay u ζ ∧
      (∃ x ∈ halfSpace, u x 0 ≠ 0 ∨ ζ x 0 ≠ 0) ∧
      (∀ x t, u x t 2 = 0) := by
  intro z u ζ
  let y := M.expRayleighProfile k v y₀
  let D : Matrix (Fin 3) (Fin 3) ℂ := M.rawInertiaSqrt.map Complex.ofReal
  let Dinv : Matrix (Fin 3) (Fin 3) ℂ := M.rawInertiaInvSqrt.map Complex.ofReal
  have hDDinv : D * Dinv = 1 := by
    rw [← map_ofReal_mul3, M.rawInertiaSqrt_mul_rawInertiaInvSqrt, map_ofReal_one3]
  have hDinvD : Dinv * D = 1 := by
    rw [← map_ofReal_mul3, (M.voidMatrices_eq_conj k).1, map_ofReal_one3]
  have hy_eq : y = fun x₂ ↦ D *ᵥ z x₂ := by
    ext x₂ i; change y x₂ i = (D *ᵥ (Dinv *ᵥ y x₂)) i
    rw [Matrix.mulVec_mulVec, hDDinv, Matrix.one_mulVec]
  obtain ⟨hy_c2, hy_ODE, hy_BC_iff⟩ :=
    M.expRayleighProfile_solves_normODE_and_BC h hk.ne' hv0 hv y₀
  let L_Dinv : (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℂ) :=
    (Matrix.mulVecLin Dinv).toContinuousLinearMap.restrictScalars ℝ
  have hz_c2 : ContDiff ℝ 2 z := L_Dinv.contDiff.comp hy_c2
  have hraw := M.isRawRayleigh_iff_isNormRayleigh k v z
  rw [← hy_eq] at hraw
  obtain ⟨hPDE, hBC⟩ := M.rayleighAnsatz_solves_voidPDE_and_BC hk.ne' v hz_c2
    (hraw.1.mpr hy_ODE) (hraw.2.mpr (hy_BC_iff.mpr hker))
  refine ⟨hPDE, hBC, ?_, ?_, fun x t ↦ rfl⟩
  · have hvhat : IsMatrixLimitingSpeed (M.voidT k) (M.voidQ k) (M.voidR k) k
        (M.limitingSpeed k) :=
      (isMatrixLimitingSpeed_iff _ _ _ _ _).mpr ⟨M.limitingSpeed_pos h hk.ne',
        fun w hw ↦ (M.det_void_pencil_ne_zero_iff h hk.ne' hw.1).mpr hw.2⟩
    obtain ⟨K, α, _, hα, hdecay⟩ := surfaceDecayMatrix_exp_decay
      (M.voidT_posDef h hk.ne') (M.voidQ_posDef h hk.ne') hvhat hk ⟨hv0, hv⟩
    have hy_ten : Tendsto y atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound : ∀ᶠ x₂ in atTop, ‖y x₂‖ ≤ K * Real.exp (-α * x₂) * ‖y₀‖ := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with x₂ hx₂
        simpa [y, expRayleighProfile_def, voidDecayMatrix_def] using (hdecay x₂ hx₂).1 y₀
      have hlim : Tendsto (fun x₂ : ℝ ↦ K * Real.exp (-α * x₂) * ‖y₀‖) atTop (nhds 0) := by
        have hexp := Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) tendsto_id)
        simpa using (tendsto_const_nhds.mul hexp).mul tendsto_const_nhds
      exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim
    obtain ⟨_, hdy⟩ := M.expRayleighProfile_contDiff_and_deriv k v y₀
    have hdy_ten : Tendsto (deriv y) atTop (nhds 0) := by
      let L_E : (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℂ) :=
        ((LinearMap.lsmul ℂ (Fin 3 → ℂ) (-(k : ℂ)) ∘ₗ
          Matrix.mulVecLin (M.voidDecayMatrix k v)).toContinuousLinearMap).restrictScalars ℝ
      have hfun : deriv y = fun x₂ ↦ L_E (y x₂) := funext hdy
      rw [hfun]
      exact ((L_E.continuous.tendsto 0).comp hy_ten).trans (by rw [map_zero])
    have hz_ten : Tendsto z atTop (nhds 0) :=
      ((L_Dinv.continuous.tendsto 0).comp hy_ten).trans (by rw [map_zero])
    have hdz_ten : Tendsto (deriv z) atTop (nhds 0) := by
      have hfun : deriv z = fun x₂ ↦ L_Dinv (deriv y x₂) :=
        funext fun x₂ ↦ deriv_mulVec_of_inv hDDinv y x₂
      rw [hfun]
      exact ((L_Dinv.continuous.tendsto 0).comp hdy_ten).trans (by rw [map_zero])
    have hzc : ∀ j : Fin 3, Tendsto (fun x₂ ↦ z x₂ j) atTop (nhds 0) :=
      fun j ↦ ((continuous_apply j).tendsto 0).comp hz_ten
    have hdzc : ∀ j : Fin 3, Tendsto (fun x₂ ↦ deriv z x₂ j) atTop (nhds 0) :=
      fun j ↦ ((continuous_apply j).tendsto 0).comp hdz_ten
    have hz_diff : Differentiable ℝ z := hz_c2.differentiable (by norm_num)
    have hu₁_c2 : ∀ t : ℝ, ContDiff ℝ 2 (fun q : ℝ × ℝ ↦
        (z q.2 0 * rayleighPhase k v q.1 t).re) :=
      fun t ↦ by simpa using contDiff_rayleigh_comp hz_c2 k v t 1 0
    have hu₂_c2 : ∀ t : ℝ, ContDiff ℝ 2 (fun q : ℝ × ℝ ↦
        (z q.2 1 * rayleighPhase k v q.1 t).re) :=
      fun t ↦ by simpa using contDiff_rayleigh_comp hz_c2 k v t 1 1
    have hζ_c2 : ∀ t : ℝ, ContDiff ℝ 2 (fun q : ℝ × ℝ ↦
        (Complex.I * z q.2 2 * rayleighPhase k v q.1 t).re) :=
      fun t ↦ by simpa using contDiff_rayleigh_comp hz_c2 k v t Complex.I 2
    intro x₁ x₃ t _
    let p : ℝ → EuclideanSpace ℝ (Fin 3) := fun x₂ ↦ WithLp.toLp 2 ![x₁, x₂, x₃]
    have hp0 : ∀ x₂, p x₂ 0 = x₁ := fun _ ↦ rfl
    have hp1 : ∀ x₂, p x₂ 1 = x₂ := fun _ ↦ rfl
    have hphase_ten : ∀ (c : ℂ) {f : ℝ → ℂ}, Tendsto f atTop (nhds 0) →
        Tendsto (fun x₂ ↦ (c * f x₂ * rayleighPhase k v x₁ t).re) atTop (nhds 0) :=
      fun c {f} hf ↦ (Complex.reCLM.continuous.tendsto 0).comp
        (((tendsto_const_nhds.mul hf).mul tendsto_const_nhds).trans (by simp))
    have hpd0_u0 : ∀ x₂, partialDeriv 0 (fun y ↦ u y t 0) (p x₂) =
        (Complex.I * (k : ℂ) * z x₂ 0 * rayleighPhase k v x₁ t).re := fun x₂ ↦ by
      rw [show (fun y ↦ u y t 0) = fun y ↦ (z (y 1) 0 * rayleighPhase k v (y 0) t).re from rfl,
        partialDeriv_comp_proj01_zero ((hu₁_c2 t).differentiable (by norm_num) (p x₂ 0, p x₂ 1)),
        hp0, hp1]
      simpa using rayleigh_dx1 k v z 1 0 x₁ x₂ t
    have hpd1_u0 : ∀ x₂, partialDeriv 1 (fun y ↦ u y t 0) (p x₂) =
        (deriv z x₂ 0 * rayleighPhase k v x₁ t).re := fun x₂ ↦ by
      rw [show (fun y ↦ u y t 0) = fun y ↦ (z (y 1) 0 * rayleighPhase k v (y 0) t).re from rfl,
        partialDeriv_comp_proj01_one ((hu₁_c2 t).differentiable (by norm_num) (p x₂ 0, p x₂ 1)),
        hp0, hp1]
      simpa using rayleigh_dx2 k v hz_diff 1 0 x₁ x₂ t
    have hpd0_u1 : ∀ x₂, partialDeriv 0 (fun y ↦ u y t 1) (p x₂) =
        (Complex.I * (k : ℂ) * z x₂ 1 * rayleighPhase k v x₁ t).re := fun x₂ ↦ by
      rw [show (fun y ↦ u y t 1) = fun y ↦ (z (y 1) 1 * rayleighPhase k v (y 0) t).re from rfl,
        partialDeriv_comp_proj01_zero ((hu₂_c2 t).differentiable (by norm_num) (p x₂ 0, p x₂ 1)),
        hp0, hp1]
      simpa using rayleigh_dx1 k v z 1 1 x₁ x₂ t
    have hpd1_u1 : ∀ x₂, partialDeriv 1 (fun y ↦ u y t 1) (p x₂) =
        (deriv z x₂ 1 * rayleighPhase k v x₁ t).re := fun x₂ ↦ by
      rw [show (fun y ↦ u y t 1) = fun y ↦ (z (y 1) 1 * rayleighPhase k v (y 0) t).re from rfl,
        partialDeriv_comp_proj01_one ((hu₂_c2 t).differentiable (by norm_num) (p x₂ 0, p x₂ 1)),
        hp0, hp1]
      simpa using rayleigh_dx2 k v hz_diff 1 1 x₁ x₂ t
    have hpd2_u2 : ∀ x₂, partialDeriv 2 (fun y ↦ u y t 2) (p x₂) = 0 :=
      fun x₂ ↦ partialDeriv_const 2 0 (p x₂)
    have hpd1_ζ : ∀ x₂, partialDeriv 1 (fun y ↦ ζ y t) (p x₂) =
        (Complex.I * deriv z x₂ 2 * rayleighPhase k v x₁ t).re := fun x₂ ↦ by
      rw [show (fun y ↦ ζ y t) =
          fun y ↦ (Complex.I * z (y 1) 2 * rayleighPhase k v (y 0) t).re from rfl,
        partialDeriv_comp_proj01_one ((hζ_c2 t).differentiable (by norm_num) (p x₂ 0, p x₂ 1)),
        hp0, hp1]
      exact rayleigh_dx2 k v hz_diff Complex.I 2 x₁ x₂ t
    have hσ01 : Tendsto (fun x₂ ↦ M.voidForceStress (fun y ↦ u y t) (fun y ↦ ζ y t)
        (p x₂) 0 1) atTop (nhds 0) := by
      have hfun : (fun x₂ ↦ M.voidForceStress (fun y ↦ u y t) (fun y ↦ ζ y t) (p x₂) 0 1) =
          fun x₂ ↦ M.μe * ((deriv z x₂ 0 * rayleighPhase k v x₁ t).re +
            (Complex.I * (k : ℂ) * z x₂ 1 * rayleighPhase k v x₁ t).re) := by
        ext x₂
        simp only [voidForceStress_apply, symmGrad_apply, hpd1_u0, hpd0_u1,
          Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1), mul_zero, add_zero]
        ring
      rw [hfun]
      simpa using tendsto_const_nhds.mul
        ((hphase_ten 1 (hdzc 0)).add (hphase_ten (Complex.I * (k : ℂ)) (hzc 1)))
    have hσ10 : Tendsto (fun x₂ ↦ M.voidForceStress (fun y ↦ u y t) (fun y ↦ ζ y t)
        (p x₂) 1 0) atTop (nhds 0) := by
      have hsymm : ∀ x₂, M.voidForceStress (fun y ↦ u y t) (fun y ↦ ζ y t) (p x₂) 1 0 =
          M.voidForceStress (fun y ↦ u y t) (fun y ↦ ζ y t) (p x₂) 0 1 := fun x₂ ↦ by
        simp [voidForceStress_apply, symmGrad_apply,
          Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 0),
          Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1), add_comm]
      simpa only [hsymm] using hσ01
    have hσ11 : Tendsto (fun x₂ ↦ M.voidForceStress (fun y ↦ u y t) (fun y ↦ ζ y t)
        (p x₂) 1 1) atTop (nhds 0) := by
      have hfun : (fun x₂ ↦ M.voidForceStress (fun y ↦ u y t) (fun y ↦ ζ y t) (p x₂) 1 1) =
          fun x₂ ↦ (M.lamE + 2 * M.μe) * (deriv z x₂ 1 * rayleighPhase k v x₁ t).re +
            M.lamE * (Complex.I * (k : ℂ) * z x₂ 0 * rayleighPhase k v x₁ t).re +
            M.β * (Complex.I * z x₂ 2 * rayleighPhase k v x₁ t).re := by
        ext x₂
        simp only [voidForceStress_apply, symmGrad_apply, spatialDiv_apply, Fin.sum_univ_three,
          hpd0_u0, hpd1_u1, hpd2_u2, add_zero, Matrix.one_apply_eq, mul_one]
        change 2 * M.μe * (1 / 2 * ((deriv z x₂ 1 * rayleighPhase k v x₁ t).re +
            (deriv z x₂ 1 * rayleighPhase k v x₁ t).re)) +
            (M.lamE * ((Complex.I * (k : ℂ) * z x₂ 0 * rayleighPhase k v x₁ t).re +
            (deriv z x₂ 1 * rayleighPhase k v x₁ t).re) +
            M.β * (Complex.I * z x₂ 2 * rayleighPhase k v x₁ t).re) = _
        ring
      rw [hfun]
      simpa using ((tendsto_const_nhds.mul (hphase_ten 1 (hdzc 1))).add
        (tendsto_const_nhds.mul (hphase_ten (Complex.I * (k : ℂ)) (hzc 0)))).add
        (tendsto_const_nhds.mul (hphase_ten Complex.I (hzc 2)))
    have hh2 : Tendsto (fun x₂ ↦ M.voidMicroStress (fun y ↦ ζ y t) (p x₂) 1) atTop (nhds 0) := by
      have hfun : (fun x₂ ↦ M.voidMicroStress (fun y ↦ ζ y t) (p x₂) 1) =
          fun x₂ ↦ M.α * (Complex.I * deriv z x₂ 2 * rayleighPhase k v x₁ t).re := by
        ext x₂; simp [voidMicroStress_apply, hpd1_ζ]
      rw [hfun]; simpa using tendsto_const_nhds.mul (hphase_ten Complex.I (hdzc 2))
    refine ⟨?_, ?_, ?_, hσ01, hσ10, hσ11, hh2⟩
    · simpa [u, rayleighPhase, hp0, hp1] using hphase_ten 1 (hzc 0)
    · simpa [u, rayleighPhase, hp0, hp1] using hphase_ten 1 (hzc 1)
    · simpa [ζ, rayleighPhase, hp0, hp1] using hphase_ten Complex.I (hzc 2)
  · have hz0_ne : z 0 ≠ 0 := fun hz0 ↦ hy₀ <| by
      have hz0' : Dinv *ᵥ y₀ = 0 := by simpa [z, y, M.expRayleighProfile_zero] using hz0
      calc y₀ = (D * Dinv) *ᵥ y₀ := by rw [hDDinv, Matrix.one_mulVec]
        _ = D *ᵥ (Dinv *ᵥ y₀) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hz0', Matrix.mulVec_zero]
    have hcomp_ne : ∃ i : Fin 3, z 0 i ≠ 0 := by
      by_contra h0; push Not at h0; exact hz0_ne (funext h0)
    obtain ⟨i, hi⟩ := hcomp_ne
    let p0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 0]
    let pPi : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![Real.pi / (2 * k), 0, 0]
    have hphase0 : Complex.exp (Complex.I * ((k : ℂ) * ((p0 0 : ℂ) - (v : ℂ) * (0 : ℝ)))) = 1 :=
      by simp [p0]
    have hphasePi : Complex.exp (Complex.I * ((k : ℂ) * ((pPi 0 : ℂ) - (v : ℂ) * (0 : ℝ)))) =
        Complex.I := by
      have hk0 : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
      have harg : Complex.I * ((k : ℂ) * ((pPi 0 : ℂ) - (v : ℂ) * (0 : ℝ))) =
          ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
        have hpPi0 : pPi 0 = Real.pi / (2 * k) := rfl
        rw [hpPi0]; push_cast; field_simp [hk0]; ring
      rw [harg, Complex.exp_mul_I]
      push_cast
      rw [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
      simp
    have hre_or_im : (z 0 i).re ≠ 0 ∨ (z 0 i).im ≠ 0 := by
      by_contra hri; push Not at hri; exact hi (Complex.ext hri.1 hri.2)
    fin_cases i
    · rcases hre_or_im with hre | him
      · refine ⟨p0, by simp [p0], Or.inl fun h0 ↦ hre ?_⟩
        simpa [u, p0, hphase0] using congrArg (fun f : EuclideanSpace ℝ (Fin 3) ↦ f 0) h0
      · refine ⟨pPi, by simp [pPi], Or.inl fun h0 ↦ him ?_⟩
        have h0' := congrArg (fun f : EuclideanSpace ℝ (Fin 3) ↦ f 0) h0
        simp only [u, rayleighAnsatzDisp_apply, Matrix.cons_val_zero] at h0'
        rw [show pPi 1 = 0 from rfl, hphasePi] at h0'
        simpa using h0'
    · rcases hre_or_im with hre | him
      · refine ⟨p0, by simp [p0], Or.inl fun h0 ↦ hre ?_⟩
        simpa [u, p0, hphase0] using congrArg (fun f : EuclideanSpace ℝ (Fin 3) ↦ f 1) h0
      · refine ⟨pPi, by simp [pPi], Or.inl fun h0 ↦ him ?_⟩
        have h0' := congrArg (fun f : EuclideanSpace ℝ (Fin 3) ↦ f 1) h0
        simp only [u, rayleighAnsatzDisp_apply, Matrix.cons_val_one] at h0'
        rw [show pPi 1 = 0 from rfl, hphasePi] at h0'
        simpa using h0'
    · rcases hre_or_im with hre | him
      · refine ⟨pPi, by simp [pPi], Or.inr ?_⟩
        simp only [ζ, rayleighAnsatzVoid_apply]
        rw [show pPi 1 = 0 from rfl, mul_assoc, hphasePi]
        simpa using hre
      · refine ⟨p0, by simp [p0], Or.inr ?_⟩
        simpa [ζ, p0, hphase0] using him

end MicroVoidsMedium

end Papers.arxiv_2309_16147
end
