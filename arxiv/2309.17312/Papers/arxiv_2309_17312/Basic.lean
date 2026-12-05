module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Vannucci, "Elastic bounds of the
   coupling tensor of anisotropic composite laminates: a polar approach", arXiv:2309.17312,
   https://arxiv.org/abs/2309.17312, DOI: https://doi.org/10.1098/rspa.2024.0050. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.PlanarPolar
public import PaperLib.Analysis.TotalPositivity.PosDefCriterion
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Basic Laminate Model, Polar Strain Energy, and `[M]` Matrix Criterion

Defines the classical laminate constitutive setup (`IdenticalLayerLaminate`) on canonical
planar fourth-order Hooke tensors (`Elasticity.FourthOrderTensor (Fin 2)` via
`Elasticity.polarFourthOrder`) for P. Vannucci, *Elastic bounds of the coupling tensor of
anisotropic composite laminates: a polar approach* (`arXiv:2309.17312v1`): exact strain-energy
density `U` (`laminateEnergyDensity`), the `4 × 4` symmetric polar quadratic-form matrix
`[M(φ_ε, φ_κ)]` (`couplingMatrix`), its four leading principal minors `M1, M2, M3, M4`, the exact
equivalence between global positivity of `U` and uniform positive definiteness of `[M]`, the
permutation-based symmetry between `(A, B)` and `(D, B)`, and the `6 × 6` Cartesian-deviatoric
energy representation used in special symmetry reductions.

## Main declarations

- `Papers.arxiv_2309_17312.IdenticalLayerLaminate`: laminate polar parameters `(T₀, T₁, h, ...)`
  for identical-layer plates satisfying `T₀^A = T₀^D = T₀`, `T₁^A = T₁^D = T₁`, `T₀^B = T₁^B = 0`,
  along with canonical `tensorA`, `tensorB`, `tensorD` projections to
  `Elasticity.FourthOrderTensor (Fin 2)`.
- `Papers.arxiv_2309_17312.membraneForce`, `bendingMoment`,
  `laminateEnergyDensity_eq_half_work`: laminate constitutive law `(N, M)` and exact identity
  `U(ε, κ) = (1 / 2) * (⟪N, ε⟫_ℝ + ⟪M, κ⟫_ℝ)` via major symmetry of `B`.
- `Papers.arxiv_2309_17312.laminateEnergyDensity`: elastic strain-energy density `U(ε, κ)`
  expressed canonically via `Elasticity.applyMatrix` and `⟪·, ·⟫_ℝ` on
  `Matrix (Fin 2) (Fin 2) ℝ`.
- `Papers.arxiv_2309_17312.couplingMatrix`: the `4 × 4` symmetric matrix `[M(φ_ε, φ_κ)]`.
- `Papers.arxiv_2309_17312.laminateEnergyDensity_eq_quadratic`: identity equating
  `U(ε, κ)` to `(h / 24) * v ⬝ᵥ ([M(φ_ε, φ_κ)] *ᵥ v)`.
- `Papers.arxiv_2309_17312.energy_pos_iff_forall_posDef`: global positive definiteness of `[M]`
  characterization `U > 0 ∀(ε, κ) ≠ 0 ↔ ∀ φ_ε φ_κ, [M(φ_ε, φ_κ)].PosDef`.
- `Papers.arxiv_2309_17312.minorM1`, `minorM2`, `minorM3`, `minorM4`: exact formulas for the
  four leading principal minors of `[M]`.
- `Papers.arxiv_2309_17312.posDef_couplingMatrix_iff_minors_pos`: Sylvester criterion for
  `[M(φ_ε, φ_κ)]`.
- `Papers.arxiv_2309_17312.posDef_couplingMatrix_swapAD_iff`: `(A ↔ D)` row/column swap symmetry.
- `Papers.arxiv_2309_17312.cartesianEnergyMatrix6`: exact `6 × 6` coordinate matrix for `U` in
  `(t_ε, x₁, x₂, t_κ, y₁, y₂)` used for exact block diagonalization in orthotropic cases.

## Source correspondence

- `article_bounds.tex` (`arXiv:2309.17312v1`), Sections 1–3
  (Eqs. (1)–(14)): `\label{eq:fundlaw}`, `\label{eq:M1}`–`\label{eq:M4}`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2309_17312

open Elasticity Matrix Real
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Identical-Layer Laminate Structure and Canonical Tensors -/

/-- Polar parametrization of a composite laminate composed of identical orthotropic/anisotropic
plies of total thickness `h`, with identical-layer isotropic invariants
`T₀^A = T₀^D = T₀`, `T₁^A = T₁^D = T₁`, and `T₀^B = T₁^B = 0`. -/
@[ext]
structure IdenticalLayerLaminate where
  /-- Basic layer shear-type polar invariant `T₀`. -/
  T₀ : ℝ
  /-- Basic layer bulk-type polar invariant `T₁`. -/
  T₁ : ℝ
  /-- Total laminate thickness `h`. -/
  h : ℝ
  /-- Extension fourth-order anisotropic polar modulus `R₀^A`. -/
  R₀A : ℝ
  /-- Extension second-order anisotropic polar modulus `R₁^A`. -/
  R₁A : ℝ
  /-- Extension polar angle `Φ₀^A`. -/
  Φ₀A : ℝ
  /-- Extension polar angle `Φ₁^A`. -/
  Φ₁A : ℝ
  /-- Bending fourth-order anisotropic polar modulus `R₀^D`. -/
  R₀D : ℝ
  /-- Bending second-order anisotropic polar modulus `R₁^D`. -/
  R₁D : ℝ
  /-- Bending polar angle `Φ₀^D`. -/
  Φ₀D : ℝ
  /-- Bending polar angle `Φ₁^D`. -/
  Φ₁D : ℝ
  /-- Coupling fourth-order anisotropic polar modulus `R₀^B`. -/
  R₀B : ℝ
  /-- Coupling second-order anisotropic polar modulus `R₁^B`. -/
  R₁B : ℝ
  /-- Coupling polar angle `Φ₀^B`. -/
  Φ₀B : ℝ
  /-- Coupling polar angle `Φ₁^B`. -/
  Φ₁B : ℝ

namespace IdenticalLayerLaminate

/-- Membrane stiffness tensor `A(θ)` on `Fin 2`. -/
noncomputable def tensorA (L : IdenticalLayerLaminate) (θ : ℝ := 0) :
    FourthOrderTensor (Fin 2) :=
  polarFourthOrder L.T₀ L.T₁ L.R₀A L.R₁A L.Φ₀A L.Φ₁A θ

theorem tensorA_def (L : IdenticalLayerLaminate) (θ : ℝ) :
    L.tensorA θ = polarFourthOrder L.T₀ L.T₁ L.R₀A L.R₁A L.Φ₀A L.Φ₁A θ := by rfl

/-- Coupling stiffness tensor `B(θ)` on `Fin 2` (with `T₀^B = T₁^B = 0`). -/
noncomputable def tensorB (L : IdenticalLayerLaminate) (θ : ℝ := 0) :
    FourthOrderTensor (Fin 2) :=
  polarFourthOrder 0 0 L.R₀B L.R₁B L.Φ₀B L.Φ₁B θ

theorem tensorB_def (L : IdenticalLayerLaminate) (θ : ℝ) :
    L.tensorB θ = polarFourthOrder 0 0 L.R₀B L.R₁B L.Φ₀B L.Φ₁B θ := by rfl

/-- Bending stiffness tensor `D(θ)` on `Fin 2`. -/
noncomputable def tensorD (L : IdenticalLayerLaminate) (θ : ℝ := 0) :
    FourthOrderTensor (Fin 2) :=
  polarFourthOrder L.T₀ L.T₁ L.R₀D L.R₁D L.Φ₀D L.Φ₁D θ

theorem tensorD_def (L : IdenticalLayerLaminate) (θ : ℝ) :
    L.tensorD θ = polarFourthOrder L.T₀ L.T₁ L.R₀D L.R₁D L.Φ₀D L.Φ₁D θ := by rfl

/-- `L.tensorA θ` satisfies minor and major Hooke symmetries. -/
theorem tensorA_isHooke (L : IdenticalLayerLaminate) (θ : ℝ := 0) :
    IsHookeTensor (L.tensorA θ) := by
  rw [tensorA_def]; exact polarFourthOrder_isHookeTensor _ _ _ _ _ _ _

/-- `L.tensorB θ` satisfies minor and major Hooke symmetries. -/
theorem tensorB_isHooke (L : IdenticalLayerLaminate) (θ : ℝ := 0) :
    IsHookeTensor (L.tensorB θ) := by
  rw [tensorB_def]; exact polarFourthOrder_isHookeTensor _ _ _ _ _ _ _

/-- `L.tensorD θ` satisfies minor and major Hooke symmetries. -/
theorem tensorD_isHooke (L : IdenticalLayerLaminate) (θ : ℝ := 0) :
    IsHookeTensor (L.tensorD θ) := by
  rw [tensorD_def]; exact polarFourthOrder_isHookeTensor _ _ _ _ _ _ _

/-- Polar shift invariant `Φ_A = Φ₀^A - Φ₁^A` of `A`. -/
def phiA (L : IdenticalLayerLaminate) : ℝ := polarAngleShift L.Φ₀A L.Φ₁A

theorem phiA_def (L : IdenticalLayerLaminate) : L.phiA = polarAngleShift L.Φ₀A L.Φ₁A := by rfl

/-- Polar shift invariant `Φ_B = Φ₀^B - Φ₁^B` of `B`. -/
def phiB (L : IdenticalLayerLaminate) : ℝ := polarAngleShift L.Φ₀B L.Φ₁B

theorem phiB_def (L : IdenticalLayerLaminate) : L.phiB = polarAngleShift L.Φ₀B L.Φ₁B := by rfl

/-- Polar shift invariant `Φ_D = Φ₀^D - Φ₁^D` of `D`. -/
def phiD (L : IdenticalLayerLaminate) : ℝ := polarAngleShift L.Φ₀D L.Φ₁D

theorem phiD_def (L : IdenticalLayerLaminate) : L.phiD = polarAngleShift L.Φ₀D L.Φ₁D := by rfl

/-- Shift angle `δ_A = Φ₁^B - Φ₁^A` between `B` and `A`. -/
def deltaA (L : IdenticalLayerLaminate) : ℝ := L.Φ₁B - L.Φ₁A

theorem deltaA_def (L : IdenticalLayerLaminate) : L.deltaA = L.Φ₁B - L.Φ₁A := by rfl

/-- Shift angle `δ_D = Φ₁^B - Φ₁^D` between `B` and `D`. -/
def deltaD (L : IdenticalLayerLaminate) : ℝ := L.Φ₁B - L.Φ₁D

theorem deltaD_def (L : IdenticalLayerLaminate) : L.deltaD = L.Φ₁B - L.Φ₁D := by rfl

/-- Swap `A` and `D` polar moduli and angles while keeping `T₀, T₁, h, B` fixed, corresponding to
reordering `{v} = [t_κ, r_κ, t_ε, r_ε]ᵀ` instead of `[t_ε, r_ε, t_κ, r_κ]ᵀ`. -/
def swapAD (L : IdenticalLayerLaminate) : IdenticalLayerLaminate where
  T₀ := L.T₀
  T₁ := L.T₁
  h := L.h
  R₀A := L.R₀D
  R₁A := L.R₁D
  Φ₀A := L.Φ₀D
  Φ₁A := L.Φ₁D
  R₀D := L.R₀A
  R₁D := L.R₁A
  Φ₀D := L.Φ₀A
  Φ₁D := L.Φ₁A
  R₀B := L.R₀B
  R₁B := L.R₁B
  Φ₀B := L.Φ₀B
  Φ₁B := L.Φ₁B

@[simp, grind =] theorem swapAD_T₀ (L : IdenticalLayerLaminate) : L.swapAD.T₀ = L.T₀ := by rfl
@[simp, grind =] theorem swapAD_T₁ (L : IdenticalLayerLaminate) : L.swapAD.T₁ = L.T₁ := by rfl
@[simp, grind =] theorem swapAD_h (L : IdenticalLayerLaminate) : L.swapAD.h = L.h := by rfl
@[simp, grind =] theorem swapAD_R₀A (L : IdenticalLayerLaminate) : L.swapAD.R₀A = L.R₀D := by rfl
@[simp, grind =] theorem swapAD_R₁A (L : IdenticalLayerLaminate) : L.swapAD.R₁A = L.R₁D := by rfl
@[simp, grind =] theorem swapAD_Φ₀A (L : IdenticalLayerLaminate) : L.swapAD.Φ₀A = L.Φ₀D := by rfl
@[simp, grind =] theorem swapAD_Φ₁A (L : IdenticalLayerLaminate) : L.swapAD.Φ₁A = L.Φ₁D := by rfl
@[simp, grind =] theorem swapAD_R₀D (L : IdenticalLayerLaminate) : L.swapAD.R₀D = L.R₀A := by rfl
@[simp, grind =] theorem swapAD_R₁D (L : IdenticalLayerLaminate) : L.swapAD.R₁D = L.R₁A := by rfl
@[simp, grind =] theorem swapAD_Φ₀D (L : IdenticalLayerLaminate) : L.swapAD.Φ₀D = L.Φ₀A := by rfl
@[simp, grind =] theorem swapAD_Φ₁D (L : IdenticalLayerLaminate) : L.swapAD.Φ₁D = L.Φ₁A := by rfl
@[simp, grind =] theorem swapAD_R₀B (L : IdenticalLayerLaminate) : L.swapAD.R₀B = L.R₀B := by rfl
@[simp, grind =] theorem swapAD_R₁B (L : IdenticalLayerLaminate) : L.swapAD.R₁B = L.R₁B := by rfl
@[simp, grind =] theorem swapAD_Φ₀B (L : IdenticalLayerLaminate) : L.swapAD.Φ₀B = L.Φ₀B := by rfl
@[simp, grind =] theorem swapAD_Φ₁B (L : IdenticalLayerLaminate) : L.swapAD.Φ₁B = L.Φ₁B := by rfl

@[simp, grind =] theorem swapAD_phiA (L : IdenticalLayerLaminate) : L.swapAD.phiA = L.phiD := by rfl
@[simp, grind =] theorem swapAD_phiD (L : IdenticalLayerLaminate) : L.swapAD.phiD = L.phiA := by rfl
@[simp, grind =] theorem swapAD_phiB (L : IdenticalLayerLaminate) : L.swapAD.phiB = L.phiB := by rfl
@[simp, grind =] theorem swapAD_deltaA (L : IdenticalLayerLaminate) :
    L.swapAD.deltaA = L.deltaD := by rfl
@[simp, grind =] theorem swapAD_deltaD (L : IdenticalLayerLaminate) :
    L.swapAD.deltaD = L.deltaA := by rfl

/-- Standard physical positivity and modulus-nonnegativity conditions on the laminate moduli. -/
def HasNonnegAnisoModuli (L : IdenticalLayerLaminate) : Prop :=
  0 < L.T₀ ∧ 0 < L.T₁ ∧ 0 < L.h ∧
  0 ≤ L.R₀A ∧ 0 ≤ L.R₁A ∧ 0 ≤ L.R₀B ∧ 0 ≤ L.R₁B ∧ 0 ≤ L.R₀D ∧ 0 ≤ L.R₁D

theorem hasNonnegAnisoModuli_def (L : IdenticalLayerLaminate) :
    L.HasNonnegAnisoModuli =
      (0 < L.T₀ ∧ 0 < L.T₁ ∧ 0 < L.h ∧
        0 ≤ L.R₀A ∧ 0 ≤ L.R₁A ∧ 0 ≤ L.R₀B ∧ 0 ≤ L.R₁B ∧ 0 ≤ L.R₀D ∧ 0 ≤ L.R₁D) := by rfl

@[simp, grind =]
theorem hasNonnegAnisoModuli_iff {L : IdenticalLayerLaminate} :
    L.HasNonnegAnisoModuli ↔
      0 < L.T₀ ∧ 0 < L.T₁ ∧ 0 < L.h ∧
        0 ≤ L.R₀A ∧ 0 ≤ L.R₁A ∧ 0 ≤ L.R₀B ∧ 0 ≤ L.R₁B ∧ 0 ≤ L.R₀D ∧ 0 ≤ L.R₁D := Iff.rfl

/-- Frame rotation by `θ` subtracts `θ` from every polar angle while keeping `T₀, T₁, R, h`
fixed. -/
def rotateFrame (L : IdenticalLayerLaminate) (θ : ℝ) : IdenticalLayerLaminate where
  T₀ := L.T₀
  T₁ := L.T₁
  h := L.h
  R₀A := L.R₀A
  R₁A := L.R₁A
  Φ₀A := L.Φ₀A - θ
  Φ₁A := L.Φ₁A - θ
  R₀D := L.R₀D
  R₁D := L.R₁D
  Φ₀D := L.Φ₀D - θ
  Φ₁D := L.Φ₁D - θ
  R₀B := L.R₀B
  R₁B := L.R₁B
  Φ₀B := L.Φ₀B - θ
  Φ₁B := L.Φ₁B - θ

@[simp, grind =] theorem rotateFrame_T₀ (L : IdenticalLayerLaminate) (θ : ℝ) :
    (L.rotateFrame θ).T₀ = L.T₀ := by rfl
@[simp, grind =] theorem rotateFrame_T₁ (L : IdenticalLayerLaminate) (θ : ℝ) :
    (L.rotateFrame θ).T₁ = L.T₁ := by rfl
@[simp, grind =] theorem rotateFrame_h (L : IdenticalLayerLaminate) (θ : ℝ) :
    (L.rotateFrame θ).h = L.h := by rfl
@[simp, grind =] theorem rotateFrame_R₀A (L : IdenticalLayerLaminate) (θ : ℝ) :
    (L.rotateFrame θ).R₀A = L.R₀A := by rfl
@[simp, grind =] theorem rotateFrame_R₁A (L : IdenticalLayerLaminate) (θ : ℝ) :
    (L.rotateFrame θ).R₁A = L.R₁A := by rfl
@[simp, grind =] theorem rotateFrame_Φ₀A (L : IdenticalLayerLaminate) (θ : ℝ) :
    (L.rotateFrame θ).Φ₀A = L.Φ₀A - θ := by rfl
@[simp, grind =] theorem rotateFrame_Φ₁A (L : IdenticalLayerLaminate) (θ : ℝ) :
    (L.rotateFrame θ).Φ₁A = L.Φ₁A - θ := by rfl
@[simp, grind =] theorem rotateFrame_R₀D (L : IdenticalLayerLaminate) (θ : ℝ) :
    (L.rotateFrame θ).R₀D = L.R₀D := by rfl
@[simp, grind =] theorem rotateFrame_R₁D (L : IdenticalLayerLaminate) (θ : ℝ) :
    (L.rotateFrame θ).R₁D = L.R₁D := by rfl
@[simp, grind =] theorem rotateFrame_Φ₀D (L : IdenticalLayerLaminate) (θ : ℝ) :
    (L.rotateFrame θ).Φ₀D = L.Φ₀D - θ := by rfl
@[simp, grind =] theorem rotateFrame_Φ₁D (L : IdenticalLayerLaminate) (θ : ℝ) :
    (L.rotateFrame θ).Φ₁D = L.Φ₁D - θ := by rfl
@[simp, grind =] theorem rotateFrame_R₀B (L : IdenticalLayerLaminate) (θ : ℝ) :
    (L.rotateFrame θ).R₀B = L.R₀B := by rfl
@[simp, grind =] theorem rotateFrame_R₁B (L : IdenticalLayerLaminate) (θ : ℝ) :
    (L.rotateFrame θ).R₁B = L.R₁B := by rfl
@[simp, grind =] theorem rotateFrame_Φ₀B (L : IdenticalLayerLaminate) (θ : ℝ) :
    (L.rotateFrame θ).Φ₀B = L.Φ₀B - θ := by rfl
@[simp, grind =] theorem rotateFrame_Φ₁B (L : IdenticalLayerLaminate) (θ : ℝ) :
    (L.rotateFrame θ).Φ₁B = L.Φ₁B - θ := by rfl

@[simp, grind =]
theorem rotateFrame_phiA (L : IdenticalLayerLaminate) (θ : ℝ) :
    (L.rotateFrame θ).phiA = L.phiA := by
  rw [phiA_def, phiA_def, rotateFrame_Φ₀A, rotateFrame_Φ₁A, polarAngleShift_sub_theta]

@[simp, grind =]
theorem rotateFrame_phiB (L : IdenticalLayerLaminate) (θ : ℝ) :
    (L.rotateFrame θ).phiB = L.phiB := by
  rw [phiB_def, phiB_def, rotateFrame_Φ₀B, rotateFrame_Φ₁B, polarAngleShift_sub_theta]

@[simp, grind =]
theorem rotateFrame_phiD (L : IdenticalLayerLaminate) (θ : ℝ) :
    (L.rotateFrame θ).phiD = L.phiD := by
  rw [phiD_def, phiD_def, rotateFrame_Φ₀D, rotateFrame_Φ₁D, polarAngleShift_sub_theta]

@[simp, grind =]
theorem rotateFrame_deltaA (L : IdenticalLayerLaminate) (θ : ℝ) :
    (L.rotateFrame θ).deltaA = L.deltaA := by
  rw [deltaA_def, deltaA_def, rotateFrame_Φ₁B, rotateFrame_Φ₁A]; ring

@[simp, grind =]
theorem rotateFrame_deltaD (L : IdenticalLayerLaminate) (θ : ℝ) :
    (L.rotateFrame θ).deltaD = L.deltaD := by
  rw [deltaD_def, deltaD_def, rotateFrame_Φ₁B, rotateFrame_Φ₁D]; ring

end IdenticalLayerLaminate

/-! ### 2. Laminate Energy Density and `4 × 4` Polar Matrix `[M]` -/

/-- Membrane force tensor `N(ε, κ) = h (A : ε) + (h^2 / 2) (B : κ)` of the laminate constitutive
law on `Fin 2`. -/
noncomputable def membraneForce (L : IdenticalLayerLaminate)
    (ε κ : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  L.h • applyMatrix (L.tensorA 0) ε + (L.h ^ 2 / 2) • applyMatrix (L.tensorB 0) κ

theorem membraneForce_def (L : IdenticalLayerLaminate)
    (ε κ : Matrix (Fin 2) (Fin 2) ℝ) :
    membraneForce L ε κ =
      L.h • applyMatrix (L.tensorA 0) ε + (L.h ^ 2 / 2) • applyMatrix (L.tensorB 0) κ := by rfl

/-- Bending moment tensor `M(ε, κ) = (h^2 / 2) (B : ε) + (h^3 / 12) (D : κ)` of the laminate
constitutive law on `Fin 2`. -/
noncomputable def bendingMoment (L : IdenticalLayerLaminate)
    (ε κ : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (L.h ^ 2 / 2) • applyMatrix (L.tensorB 0) ε + (L.h ^ 3 / 12) • applyMatrix (L.tensorD 0) κ

theorem bendingMoment_def (L : IdenticalLayerLaminate)
    (ε κ : Matrix (Fin 2) (Fin 2) ℝ) :
    bendingMoment L ε κ =
      (L.h ^ 2 / 2) • applyMatrix (L.tensorB 0) ε +
        (L.h ^ 3 / 12) • applyMatrix (L.tensorD 0) κ := by rfl

/-- Symmetry of the membrane force tensor `N(ε, κ)` from minor Hooke symmetries of `A` and `B`. -/
theorem membraneForce_isSymm (L : IdenticalLayerLaminate)
    (ε κ : Matrix (Fin 2) (Fin 2) ℝ) : (membraneForce L ε κ).IsSymm := by
  rw [membraneForce_def]
  exact (isSymm_applyMatrix_of_hasMinorSymm
    (isHookeTensor_iff.mp (L.tensorA_isHooke 0)).1 ε).smul L.h |>.add
    ((isSymm_applyMatrix_of_hasMinorSymm
      (isHookeTensor_iff.mp (L.tensorB_isHooke 0)).1 κ).smul (L.h ^ 2 / 2))

/-- Symmetry of the bending moment tensor `M(ε, κ)` from minor Hooke symmetries of `B` and `D`. -/
theorem bendingMoment_isSymm (L : IdenticalLayerLaminate)
    (ε κ : Matrix (Fin 2) (Fin 2) ℝ) : (bendingMoment L ε κ).IsSymm := by
  rw [bendingMoment_def]
  exact (isSymm_applyMatrix_of_hasMinorSymm
    (isHookeTensor_iff.mp (L.tensorB_isHooke 0)).1 ε).smul (L.h ^ 2 / 2) |>.add
    ((isSymm_applyMatrix_of_hasMinorSymm
      (isHookeTensor_iff.mp (L.tensorD_isHooke 0)).1 κ).smul (L.h ^ 3 / 12))

/-- Elastic strain-energy density
`U(ε, κ) = (h / 24) * (12 ε : A : ε + 12 h ε : B : κ + h^2 κ : D : κ)`
per unit area of the plate. -/
noncomputable def laminateEnergyDensity (L : IdenticalLayerLaminate)
    (ε κ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (L.h / 24) * (12 * ⟪ε, applyMatrix (L.tensorA 0) ε⟫_ℝ +
    12 * L.h * ⟪ε, applyMatrix (L.tensorB 0) κ⟫_ℝ +
    L.h ^ 2 * ⟪κ, applyMatrix (L.tensorD 0) κ⟫_ℝ)

theorem laminateEnergyDensity_def (L : IdenticalLayerLaminate)
    (ε κ : Matrix (Fin 2) (Fin 2) ℝ) :
    laminateEnergyDensity L ε κ =
      (L.h / 24) * (12 * ⟪ε, applyMatrix (L.tensorA 0) ε⟫_ℝ +
        12 * L.h * ⟪ε, applyMatrix (L.tensorB 0) κ⟫_ℝ +
        L.h ^ 2 * ⟪κ, applyMatrix (L.tensorD 0) κ⟫_ℝ) := by rfl

/-- Exact external-work identity `U(ε, κ) = (1 / 2) * (⟪N(ε, κ), ε⟫_ℝ + ⟪M(ε, κ), κ⟫_ℝ)`, derived
using the major Hooke symmetry of the coupling tensor `B`. -/
theorem laminateEnergyDensity_eq_half_work (L : IdenticalLayerLaminate)
    (ε κ : Matrix (Fin 2) (Fin 2) ℝ) :
    (1 / 2 : ℝ) * (⟪membraneForce L ε κ, ε⟫_ℝ + ⟪bendingMoment L ε κ, κ⟫_ℝ) =
      laminateEnergyDensity L ε κ := by
  have hB : ⟪ε, applyMatrix (L.tensorB 0) κ⟫_ℝ = ⟪applyMatrix (L.tensorB 0) ε, κ⟫_ℝ :=
    frobenius_inner_applyMatrix_of_hasMajorSymm (isHookeTensor_iff.mp (L.tensorB_isHooke 0)).2 ε κ
  rw [membraneForce_def, bendingMoment_def, laminateEnergyDensity_def]
  simp only [frobenius_real_inner_eq_sum_mul, Fin.sum_univ_two, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul] at hB ⊢
  linear_combination -(L.h ^ 2 / 4) * hB

/-- Exact polar expansion of `laminateEnergyDensity L` on `ε = polarSymmMatrix2 t_ε r_ε φ_ε 0`
and `κ = polarSymmMatrix2 t_κ r_κ φ_κ 0`. -/
theorem laminateEnergyDensity_polar (L : IdenticalLayerLaminate)
    (te re fe tk rk fk : ℝ) :
    laminateEnergyDensity L (polarSymmMatrix2 te re fe 0) (polarSymmMatrix2 tk rk fk 0) =
      2 * L.h * (2 * L.T₁ * te ^ 2 +
        (L.T₀ + L.R₀A * Real.cos (4 * (L.Φ₀A - fe))) * re ^ 2 +
        4 * L.R₁A * te * re * Real.cos (2 * (L.Φ₁A - fe))) +
      2 * L.h ^ 2 * (2 * L.R₁B * te * rk * Real.cos (2 * (L.Φ₁B - fk)) +
        2 * L.R₁B * tk * re * Real.cos (2 * (L.Φ₁B - fe)) +
        L.R₀B * re * rk * Real.cos (2 * (2 * L.Φ₀B - fe - fk))) +
      (L.h ^ 3 / 6) * (2 * L.T₁ * tk ^ 2 +
        (L.T₀ + L.R₀D * Real.cos (4 * (L.Φ₀D - fk))) * rk ^ 2 +
        4 * L.R₁D * tk * rk * Real.cos (2 * (L.Φ₁D - fk))) := by
  rw [laminateEnergyDensity_def, IdenticalLayerLaminate.tensorA_def,
    IdenticalLayerLaminate.tensorB_def, IdenticalLayerLaminate.tensorD_def,
    frobenius_inner_polarSymmMatrix2_self_polarFourthOrder,
    frobenius_inner_polarSymmMatrix2_applyMatrix_polarFourthOrder,
    frobenius_inner_polarSymmMatrix2_self_polarFourthOrder]
  ring

/-- The `4 × 4` symmetric polar quadratic-form matrix `[M(φ_ε, φ_κ)]` representing `24 / h * U`. -/
noncomputable def couplingMatrix (L : IdenticalLayerLaminate) (fe fk : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 96 * L.T₁
    | 0, 1 => 96 * L.R₁A * Real.cos (2 * (L.Φ₁A - fe))
    | 0, 2 => 0
    | 0, 3 => 48 * L.h * L.R₁B * Real.cos (2 * (L.Φ₁B - fk))
    | 1, 0 => 96 * L.R₁A * Real.cos (2 * (L.Φ₁A - fe))
    | 1, 1 => 48 * (L.T₀ + L.R₀A * Real.cos (4 * (L.Φ₀A - fe)))
    | 1, 2 => 48 * L.h * L.R₁B * Real.cos (2 * (L.Φ₁B - fe))
    | 1, 3 => 24 * L.h * L.R₀B * Real.cos (2 * (2 * L.Φ₀B - fe - fk))
    | 2, 0 => 0
    | 2, 1 => 48 * L.h * L.R₁B * Real.cos (2 * (L.Φ₁B - fe))
    | 2, 2 => 8 * L.h ^ 2 * L.T₁
    | 2, 3 => 8 * L.h ^ 2 * L.R₁D * Real.cos (2 * (L.Φ₁D - fk))
    | 3, 0 => 48 * L.h * L.R₁B * Real.cos (2 * (L.Φ₁B - fk))
    | 3, 1 => 24 * L.h * L.R₀B * Real.cos (2 * (2 * L.Φ₀B - fe - fk))
    | 3, 2 => 8 * L.h ^ 2 * L.R₁D * Real.cos (2 * (L.Φ₁D - fk))
    | 3, 3 => 4 * L.h ^ 2 * (L.T₀ + L.R₀D * Real.cos (4 * (L.Φ₀D - fk)))

theorem couplingMatrix_def (L : IdenticalLayerLaminate) (fe fk : ℝ) :
    couplingMatrix L fe fk = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 96 * L.T₁
      | 0, 1 => 96 * L.R₁A * Real.cos (2 * (L.Φ₁A - fe))
      | 0, 2 => 0
      | 0, 3 => 48 * L.h * L.R₁B * Real.cos (2 * (L.Φ₁B - fk))
      | 1, 0 => 96 * L.R₁A * Real.cos (2 * (L.Φ₁A - fe))
      | 1, 1 => 48 * (L.T₀ + L.R₀A * Real.cos (4 * (L.Φ₀A - fe)))
      | 1, 2 => 48 * L.h * L.R₁B * Real.cos (2 * (L.Φ₁B - fe))
      | 1, 3 => 24 * L.h * L.R₀B * Real.cos (2 * (2 * L.Φ₀B - fe - fk))
      | 2, 0 => 0
      | 2, 1 => 48 * L.h * L.R₁B * Real.cos (2 * (L.Φ₁B - fe))
      | 2, 2 => 8 * L.h ^ 2 * L.T₁
      | 2, 3 => 8 * L.h ^ 2 * L.R₁D * Real.cos (2 * (L.Φ₁D - fk))
      | 3, 0 => 48 * L.h * L.R₁B * Real.cos (2 * (L.Φ₁B - fk))
      | 3, 1 => 24 * L.h * L.R₀B * Real.cos (2 * (2 * L.Φ₀B - fe - fk))
      | 3, 2 => 8 * L.h ^ 2 * L.R₁D * Real.cos (2 * (L.Φ₁D - fk))
      | 3, 3 => 4 * L.h ^ 2 * (L.T₀ + L.R₀D * Real.cos (4 * (L.Φ₀D - fk))) := by rfl

/-- `couplingMatrix L fe fk` is symmetric. -/
@[simp]
theorem couplingMatrix_isSymm (L : IdenticalLayerLaminate) (fe fk : ℝ) :
    (couplingMatrix L fe fk).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `couplingMatrix L fe fk` is Hermitian over `ℝ`. -/
theorem couplingMatrix_isHermitian (L : IdenticalLayerLaminate) (fe fk : ℝ) :
    (couplingMatrix L fe fk).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (couplingMatrix_isSymm L fe fk)

/-- Frame-rotation invariance of `[M]`: shifting `(fe, fk)` by `-θ` recovers `L.rotateFrame θ`. -/
theorem couplingMatrix_rotateFrame (L : IdenticalLayerLaminate) (θ fe fk : ℝ) :
    couplingMatrix (L.rotateFrame θ) (fe - θ) (fk - θ) = couplingMatrix L fe fk := by
  have h1 : ∀ a b : ℝ, a - θ - (b - θ) = a - b := fun a b ↦ by ring
  have h2 : ∀ a b c : ℝ, 2 * (a - θ) - (b - θ) - (c - θ) = 2 * a - b - c := fun a b c ↦ by ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [couplingMatrix_def, h1, h2]

/-- Exact quadratic-form identity `U(ε, κ) = (h / 24) * vᵀ [M(φ_ε, φ_κ)] v`. -/
theorem laminateEnergyDensity_eq_quadratic (L : IdenticalLayerLaminate)
    (te re fe tk rk fk : ℝ) :
    laminateEnergyDensity L (polarSymmMatrix2 te re fe 0) (polarSymmMatrix2 tk rk fk 0) =
      (L.h / 24) * (![te, re, tk, rk] ⬝ᵥ (couplingMatrix L fe fk *ᵥ ![te, re, tk, rk])) := by
  rw [laminateEnergyDensity_polar]
  simp only [dotProduct, mulVec, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, couplingMatrix_def, Matrix.of_apply]
  ring

/-- Global positivity of `laminateEnergyDensity L` on all nonzero symmetric pairs `(ε, κ)` is
equivalent to uniform positive definiteness of `[M(φ_ε, φ_κ)]` across all `(φ_ε, φ_κ)`. -/
theorem energy_pos_iff_forall_posDef (L : IdenticalLayerLaminate) (hh : 0 < L.h) :
    (∀ ε κ : Matrix (Fin 2) (Fin 2) ℝ, ε.IsSymm → κ.IsSymm → (ε ≠ 0 ∨ κ ≠ 0) →
      0 < laminateEnergyDensity L ε κ) ↔
      ∀ fe fk : ℝ, (couplingMatrix L fe fk).PosDef := by
  constructor
  · intro hU fe fk
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (couplingMatrix_isHermitian L fe fk)
      fun v hv ↦ ?_
    let te := v 0; let re := v 1; let tk := v 2; let rk := v 3
    let ε := polarSymmMatrix2 te re fe 0
    let κ := polarSymmMatrix2 tk rk fk 0
    have hε : ε.IsSymm := polarSymmMatrix2_isSymm _ _ _ _
    have hκ : κ.IsSymm := polarSymmMatrix2_isSymm _ _ _ _
    have hveq : v = ![te, re, tk, rk] := by
      ext i; fin_cases i <;> rfl
    have hne : ε ≠ 0 ∨ κ ≠ 0 := by
      by_contra hzero; push Not at hzero
      apply hv; ext i
      have hε00 := congrFun (congrFun hzero.1 0) 0
      have hε11 := congrFun (congrFun hzero.1 1) 1
      have hε01 := congrFun (congrFun hzero.1 0) 1
      have hκ00 := congrFun (congrFun hzero.2 0) 0
      have hκ11 := congrFun (congrFun hzero.2 1) 1
      have hκ01 := congrFun (congrFun hzero.2 0) 1
      simp only [ε, polarSymmMatrix2_zero_zero, polarSymmMatrix2_one_one,
        polarSymmMatrix2_zero_one, Matrix.zero_apply, sub_zero] at hε00 hε11 hε01
      simp only [κ, polarSymmMatrix2_zero_zero, polarSymmMatrix2_one_one,
        polarSymmMatrix2_zero_one, Matrix.zero_apply, sub_zero] at hκ00 hκ11 hκ01
      have hte0 : te = 0 := by linarith
      have htk0 : tk = 0 := by linarith
      have hre2 : re ^ 2 = 0 := by
        have hcos : re * Real.cos (2 * fe) = 0 := by linarith
        have hsin : re * Real.sin (2 * fe) = 0 := by linarith
        nlinarith [Real.cos_sq_add_sin_sq (2 * fe),
          show re ^ 2 * (Real.cos (2 * fe) ^ 2 + Real.sin (2 * fe) ^ 2) =
            (re * Real.cos (2 * fe)) ^ 2 + (re * Real.sin (2 * fe)) ^ 2 by ring]
      have hrk2 : rk ^ 2 = 0 := by
        have hcos : rk * Real.cos (2 * fk) = 0 := by linarith
        have hsin : rk * Real.sin (2 * fk) = 0 := by linarith
        nlinarith [Real.cos_sq_add_sin_sq (2 * fk),
          show rk ^ 2 * (Real.cos (2 * fk) ^ 2 + Real.sin (2 * fk) ^ 2) =
            (rk * Real.cos (2 * fk)) ^ 2 + (rk * Real.sin (2 * fk)) ^ 2 by ring]
      have hre0 : re = 0 := sq_eq_zero_iff.mp hre2
      have hrk0 : rk = 0 := sq_eq_zero_iff.mp hrk2
      fin_cases i
      · exact hte0
      · exact hre0
      · exact htk0
      · exact hrk0
    have hposU : 0 < laminateEnergyDensity L ε κ := hU ε κ hε hκ hne
    have hquad := laminateEnergyDensity_eq_quadratic L te re fe tk rk fk
    rw [← hveq] at hquad
    change 0 < star v ⬝ᵥ (couplingMatrix L fe fk *ᵥ v)
    simp only [star_trivial]
    nlinarith [show 0 < L.h / 24 by positivity]
  · intro hPD ε κ hε hκ hne
    rcases exists_polarSymmMatrix2 hε with ⟨te, re, fe, _, rfl⟩
    rcases exists_polarSymmMatrix2 hκ with ⟨tk, rk, fk, _, rfl⟩
    rw [laminateEnergyDensity_eq_quadratic]
    have hvne : ![te, re, tk, rk] ≠ 0 := by
      intro hv0
      have h0 : te = 0 := by simpa using congrFun hv0 0
      have h1 : re = 0 := by simpa using congrFun hv0 1
      have h2 : tk = 0 := by simpa using congrFun hv0 2
      have h3 : rk = 0 := by simpa using congrFun hv0 3
      rcases hne with hε0 | hκ0
      · apply hε0; ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1]
      · apply hκ0; ext i j; fin_cases i <;> fin_cases j <;> simp [h2, h3]
    have hposq := (hPD fe fk).dotProduct_mulVec_pos hvne
    simp only [star_trivial] at hposq
    exact mul_pos (by positivity) hposq

/-! ### 3. Leading Principal Minors `M1, M2, M3, M4` and Sylvester's Criterion -/

/-- Exact first leading principal minor `M1` of `[M]`. -/
def minorM1 (L : IdenticalLayerLaminate) : ℝ := 96 * L.T₁

theorem minorM1_def (L : IdenticalLayerLaminate) : minorM1 L = 96 * L.T₁ := by rfl

/-- Exact second leading principal minor `M2(φ_ε)` of `[M]`. -/
noncomputable def minorM2 (L : IdenticalLayerLaminate) (fe : ℝ) : ℝ :=
  4608 * (L.T₁ * (L.T₀ + L.R₀A * Real.cos (4 * (L.Φ₀A - fe))) -
    2 * L.R₁A ^ 2 * Real.cos (2 * (L.Φ₁A - fe)) ^ 2)

theorem minorM2_def (L : IdenticalLayerLaminate) (fe : ℝ) :
    minorM2 L fe = 4608 * (L.T₁ * (L.T₀ + L.R₀A * Real.cos (4 * (L.Φ₀A - fe))) -
      2 * L.R₁A ^ 2 * Real.cos (2 * (L.Φ₁A - fe)) ^ 2) := by rfl

/-- Exact third leading principal minor `M3(φ_ε)` of `[M]`. -/
noncomputable def minorM3 (L : IdenticalLayerLaminate) (fe : ℝ) : ℝ :=
  36864 * L.h ^ 2 * L.T₁ * (L.T₀ * L.T₁ + L.T₁ * L.R₀A * Real.cos (4 * (L.Φ₀A - fe)) -
    2 * L.R₁A ^ 2 * Real.cos (2 * (L.Φ₁A - fe)) ^ 2 -
    6 * L.R₁B ^ 2 * Real.cos (2 * (L.Φ₁B - fe)) ^ 2)

theorem minorM3_def (L : IdenticalLayerLaminate) (fe : ℝ) :
    minorM3 L fe = 36864 * L.h ^ 2 * L.T₁ *
      (L.T₀ * L.T₁ + L.T₁ * L.R₀A * Real.cos (4 * (L.Φ₀A - fe)) -
        2 * L.R₁A ^ 2 * Real.cos (2 * (L.Φ₁A - fe)) ^ 2 -
        6 * L.R₁B ^ 2 * Real.cos (2 * (L.Φ₁B - fe)) ^ 2) := by rfl

/-- Normalized fourth leading principal minor factor `det [M(φ_ε, φ_κ)] / (147456 h^4)`. -/
noncomputable def normM4 (L : IdenticalLayerLaminate) (fe fk : ℝ) : ℝ :=
  (L.T₀ * L.T₁ + L.T₁ * L.R₀A * Real.cos (4 * (L.Φ₀A - fe)) -
      2 * L.R₁A ^ 2 * Real.cos (2 * (L.Φ₁A - fe)) ^ 2) *
    (L.T₀ * L.T₁ + L.T₁ * L.R₀D * Real.cos (4 * (L.Φ₀D - fk)) -
      2 * L.R₁D ^ 2 * Real.cos (2 * (L.Φ₁D - fk)) ^ 2) +
  36 * L.R₁B ^ 4 * Real.cos (2 * (L.Φ₁B - fe)) ^ 2 * Real.cos (2 * (L.Φ₁B - fk)) ^ 2 -
  6 * L.T₀ * L.T₁ * L.R₁B ^ 2 *
    (Real.cos (2 * (L.Φ₁B - fe)) ^ 2 + Real.cos (2 * (L.Φ₁B - fk)) ^ 2) -
  3 * L.T₁ ^ 2 * L.R₀B ^ 2 * Real.cos (2 * (2 * L.Φ₀B - fe - fk)) ^ 2 -
  24 * L.R₁A * L.R₁B ^ 2 * L.R₁D * Real.cos (2 * (L.Φ₁A - fe)) *
    Real.cos (2 * (L.Φ₁B - fe)) * Real.cos (2 * (L.Φ₁D - fk)) * Real.cos (2 * (L.Φ₁B - fk)) -
  6 * L.T₁ * L.R₁B ^ 2 *
    (L.R₀A * Real.cos (4 * (L.Φ₀A - fe)) * Real.cos (2 * (L.Φ₁B - fk)) ^ 2 +
      L.R₀D * Real.cos (4 * (L.Φ₀D - fk)) * Real.cos (2 * (L.Φ₁B - fe)) ^ 2) +
  12 * L.T₁ * L.R₀B * L.R₁B * Real.cos (2 * (2 * L.Φ₀B - fe - fk)) *
    (L.R₁A * Real.cos (2 * (L.Φ₁A - fe)) * Real.cos (2 * (L.Φ₁B - fk)) +
      L.R₁D * Real.cos (2 * (L.Φ₁D - fk)) * Real.cos (2 * (L.Φ₁B - fe)))

theorem normM4_def (L : IdenticalLayerLaminate) (fe fk : ℝ) :
    normM4 L fe fk =
      (L.T₀ * L.T₁ + L.T₁ * L.R₀A * Real.cos (4 * (L.Φ₀A - fe)) -
          2 * L.R₁A ^ 2 * Real.cos (2 * (L.Φ₁A - fe)) ^ 2) *
        (L.T₀ * L.T₁ + L.T₁ * L.R₀D * Real.cos (4 * (L.Φ₀D - fk)) -
          2 * L.R₁D ^ 2 * Real.cos (2 * (L.Φ₁D - fk)) ^ 2) +
      36 * L.R₁B ^ 4 * Real.cos (2 * (L.Φ₁B - fe)) ^ 2 * Real.cos (2 * (L.Φ₁B - fk)) ^ 2 -
      6 * L.T₀ * L.T₁ * L.R₁B ^ 2 *
        (Real.cos (2 * (L.Φ₁B - fe)) ^ 2 + Real.cos (2 * (L.Φ₁B - fk)) ^ 2) -
      3 * L.T₁ ^ 2 * L.R₀B ^ 2 * Real.cos (2 * (2 * L.Φ₀B - fe - fk)) ^ 2 -
      24 * L.R₁A * L.R₁B ^ 2 * L.R₁D * Real.cos (2 * (L.Φ₁A - fe)) *
        Real.cos (2 * (L.Φ₁B - fe)) * Real.cos (2 * (L.Φ₁D - fk)) *
        Real.cos (2 * (L.Φ₁B - fk)) -
      6 * L.T₁ * L.R₁B ^ 2 *
        (L.R₀A * Real.cos (4 * (L.Φ₀A - fe)) * Real.cos (2 * (L.Φ₁B - fk)) ^ 2 +
          L.R₀D * Real.cos (4 * (L.Φ₀D - fk)) * Real.cos (2 * (L.Φ₁B - fe)) ^ 2) +
      12 * L.T₁ * L.R₀B * L.R₁B * Real.cos (2 * (2 * L.Φ₀B - fe - fk)) *
        (L.R₁A * Real.cos (2 * (L.Φ₁A - fe)) * Real.cos (2 * (L.Φ₁B - fk)) +
          L.R₁D * Real.cos (2 * (L.Φ₁D - fk)) * Real.cos (2 * (L.Φ₁B - fe))) := by rfl

/-- Exact fourth leading principal minor `M4(φ_ε, φ_κ) = det [M(φ_ε, φ_κ)]`. -/
noncomputable def minorM4 (L : IdenticalLayerLaminate) (fe fk : ℝ) : ℝ :=
  147456 * L.h ^ 4 * normM4 L fe fk

theorem minorM4_def (L : IdenticalLayerLaminate) (fe fk : ℝ) :
    minorM4 L fe fk = 147456 * L.h ^ 4 * normM4 L fe fk := by rfl

/-- Zeroth leading principal minor of `[M(φ_ε, φ_κ)]` equals `1`. -/
theorem couplingMatrix_leadingPrincipalMinor_zero (L : IdenticalLayerLaminate) (fe fk : ℝ) :
    (couplingMatrix L fe fk).leadingPrincipalMinor (show 0 ≤ 4 by decide) = 1 :=
  Matrix.leadingPrincipalMinor_zero _

/-- First leading principal minor of `[M(φ_ε, φ_κ)]` equals `minorM1 L`. -/
theorem couplingMatrix_leadingPrincipalMinor_one (L : IdenticalLayerLaminate) (fe fk : ℝ) :
    (couplingMatrix L fe fk).leadingPrincipalMinor (show 1 ≤ 4 by decide) = minorM1 L := by
  rw [Matrix.leadingPrincipalMinor_def, Matrix.det_fin_one,
    Matrix.leadingPrincipalSubmatrix_apply]
  rfl

/-- Second leading principal minor of `[M(φ_ε, φ_κ)]` equals `minorM2 L fe`. -/
theorem couplingMatrix_leadingPrincipalMinor_two (L : IdenticalLayerLaminate) (fe fk : ℝ) :
    (couplingMatrix L fe fk).leadingPrincipalMinor (show 2 ≤ 4 by decide) = minorM2 L fe := by
  rw [Matrix.leadingPrincipalMinor_def, Matrix.det_fin_two,
    Matrix.leadingPrincipalSubmatrix_apply, Matrix.leadingPrincipalSubmatrix_apply,
    Matrix.leadingPrincipalSubmatrix_apply, Matrix.leadingPrincipalSubmatrix_apply]
  have h0 : Fin.castLE (show 2 ≤ 4 by decide) 0 = 0 := rfl
  have h1 : Fin.castLE (show 2 ≤ 4 by decide) 1 = 1 := rfl
  rw [h0, h1, minorM2_def, couplingMatrix_def]
  simp only [Matrix.of_apply]
  ring

/-- Third leading principal minor of `[M(φ_ε, φ_κ)]` equals `minorM3 L fe`. -/
theorem couplingMatrix_leadingPrincipalMinor_three (L : IdenticalLayerLaminate) (fe fk : ℝ) :
    (couplingMatrix L fe fk).leadingPrincipalMinor (show 3 ≤ 4 by decide) = minorM3 L fe := by
  rw [Matrix.leadingPrincipalMinor_def, Matrix.det_fin_three]
  simp only [Matrix.leadingPrincipalSubmatrix_apply]
  have h0 : Fin.castLE (show 3 ≤ 4 by decide) 0 = 0 := rfl
  have h1 : Fin.castLE (show 3 ≤ 4 by decide) 1 = 1 := rfl
  have h2 : Fin.castLE (show 3 ≤ 4 by decide) 2 = 2 := rfl
  rw [h0, h1, h2, minorM3_def, couplingMatrix_def]
  simp only [Matrix.of_apply]
  ring

/-- Determinant of `[M(φ_ε, φ_κ)]` equals `minorM4 L fe fk`. -/
theorem couplingMatrix_det_eq_minorM4 (L : IdenticalLayerLaminate) (fe fk : ℝ) :
    (couplingMatrix L fe fk).det = minorM4 L fe fk := by
  let M := couplingMatrix L fe fk
  rw [show (couplingMatrix L fe fk).det = M.det from rfl,
    Matrix.det_succ_column_zero M, Fin.sum_univ_four]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul,
    Fin.val_two, Fin.isValue, Matrix.det_fin_three, Matrix.submatrix_apply]
  have hf0 : Fin.succ (0 : Fin 3) = 1 := rfl
  have hf1 : Fin.succ (1 : Fin 3) = 2 := rfl
  have hf2 : Fin.succ (2 : Fin 3) = 3 := rfl
  have hs00 : (0 : Fin 4).succAbove 0 = 1 := rfl
  have hs01 : (0 : Fin 4).succAbove 1 = 2 := rfl
  have hs02 : (0 : Fin 4).succAbove 2 = 3 := rfl
  have hs10 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have hs11 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have hs12 : (1 : Fin 4).succAbove 2 = 3 := rfl
  have hs20 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have hs21 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have hs22 : (2 : Fin 4).succAbove 2 = 3 := rfl
  have hs30 : (3 : Fin 4).succAbove 0 = 0 := rfl
  have hs31 : (3 : Fin 4).succAbove 1 = 1 := rfl
  have hs32 : (3 : Fin 4).succAbove 2 = 2 := rfl
  have h3val : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [h3val, hf0, hf1, hf2, hs00, hs01, hs02, hs10, hs11, hs12,
    hs20, hs21, hs22, hs30, hs31, hs32]
  simp only [M, couplingMatrix_def, Matrix.of_apply, minorM4_def, normM4_def]
  norm_num
  ring

/-- Fourth leading principal minor of `[M(φ_ε, φ_κ)]` equals `minorM4 L fe fk`. -/
theorem couplingMatrix_leadingPrincipalMinor_four (L : IdenticalLayerLaminate) (fe fk : ℝ) :
    (couplingMatrix L fe fk).leadingPrincipalMinor (show 4 ≤ 4 by decide) = minorM4 L fe fk := by
  rw [Matrix.leadingPrincipalMinor_self, couplingMatrix_det_eq_minorM4]

/-- Sylvester positive-definiteness criterion: `[M(φ_ε, φ_κ)]` is positive definite iff `M1 > 0`,
`M2(φ_ε) > 0`, `M3(φ_ε) > 0`, and `M4(φ_ε, φ_κ) > 0`. -/
theorem posDef_couplingMatrix_iff_minors_pos (L : IdenticalLayerLaminate) (fe fk : ℝ) :
    (couplingMatrix L fe fk).PosDef ↔
      0 < minorM1 L ∧ 0 < minorM2 L fe ∧ 0 < minorM3 L fe ∧ 0 < minorM4 L fe fk := by
  rw [(couplingMatrix_isHermitian L fe fk).posDef_iff_leadingPrincipalMinor_pos]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [couplingMatrix_leadingPrincipalMinor_one] using h 1 (by decide)
    · simpa only [couplingMatrix_leadingPrincipalMinor_two] using h 2 (by decide)
    · simpa only [couplingMatrix_leadingPrincipalMinor_three] using h 3 (by decide)
    · simpa only [couplingMatrix_leadingPrincipalMinor_four] using h 4 (by decide)
  · rintro ⟨h1, h2, h3, h4⟩ p hp
    interval_cases p
    · simpa only [couplingMatrix_leadingPrincipalMinor_zero] using one_pos
    · simpa only [couplingMatrix_leadingPrincipalMinor_one] using h1
    · simpa only [couplingMatrix_leadingPrincipalMinor_two] using h2
    · simpa only [couplingMatrix_leadingPrincipalMinor_three] using h3
    · simpa only [couplingMatrix_leadingPrincipalMinor_four] using h4

private lemma dotProduct_diagonal_mul_diagonal {n : ℕ} (d : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) :
    w ⬝ᵥ ((Matrix.diagonal d * A * Matrix.diagonal d) *ᵥ w) =
      (fun i ↦ d i * w i) ⬝ᵥ (A *ᵥ fun i ↦ d i * w i) := by
  simp only [dotProduct, mulVec, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq',
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma diagonal_mul_mul_diagonal_apply {n : ℕ} (d₁ d₂ : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (Matrix.diagonal d₁ * A * Matrix.diagonal d₂) i j = d₁ i * A i j * d₂ j := by
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_assoc]

/-- Reordering `v` from `[t_ε, r_ε, t_κ, r_κ]` to `[t_κ, r_κ, t_ε, r_ε]` corresponds to swapping
`A` and `D` polar invariants and rescaling the block entries by `12` and `h` (congruence
preserving positive definiteness uniformly in `(φ_ε, φ_κ)`). -/
theorem posDef_couplingMatrix_swapAD_iff (L : IdenticalLayerLaminate) (hh : 0 < L.h) :
    (∀ fe fk : ℝ, (couplingMatrix L.swapAD fk fe).PosDef) ↔
      ∀ fe fk : ℝ, (couplingMatrix L fe fk).PosDef := by
  let p : Equiv.Perm (Fin 4) :=
    { toFun := ![2, 3, 0, 1]
      invFun := ![2, 3, 0, 1]
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hcongr : ∀ (L' : IdenticalLayerLaminate) (fe fk : ℝ),
      (12 : ℝ) • (Matrix.diagonal ![L'.h, L'.h, (1 : ℝ), 1] * couplingMatrix L' fe fk *
          Matrix.diagonal ![L'.h, L'.h, (1 : ℝ), 1]) =
        Matrix.diagonal ![(12 : ℝ), 12, L'.h, L'.h] *
          ((couplingMatrix L'.swapAD fk fe).submatrix p p) *
          Matrix.diagonal ![(12 : ℝ), 12, L'.h, L'.h] := fun L' fe fk ↦ by
    have hfour : ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := fun a ↦ by
      fin_cases a <;> simp
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul, diagonal_mul_mul_diagonal_apply,
      diagonal_mul_mul_diagonal_apply, Matrix.submatrix_apply,
      couplingMatrix_def, couplingMatrix_def]
    rcases hfour i with rfl | rfl | rfl | rfl <;>
      rcases hfour j with rfl | rfl | rfl | rfl <;>
      simp only [p, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.of_apply, IdenticalLayerLaminate.swapAD] <;>
      ring
  have hpos_of : ∀ (L₁ : IdenticalLayerLaminate) (hL₁ : 0 < L₁.h),
      (∀ fe fk : ℝ, (couplingMatrix L₁.swapAD fk fe).PosDef) →
      ∀ fe fk : ℝ, (couplingMatrix L₁ fe fk).PosDef := by
    intro L₁ hL₁ hPD fe fk
    let d₁ : Fin 4 → ℝ := ![L₁.h, L₁.h, 1, 1]
    let d₂ : Fin 4 → ℝ := ![12, 12, L₁.h, L₁.h]
    have hd₁ : ∀ i, 0 < d₁ i := fun i ↦ by fin_cases i <;> simp [d₁, hL₁]
    have hd₂ : ∀ i, 0 < d₂ i := fun i ↦ by fin_cases i <;> simp [d₂, hL₁]
    have hsub : ((couplingMatrix L₁.swapAD fk fe).submatrix p p).PosDef :=
      (hPD fe fk).submatrix p.injective
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (couplingMatrix_isHermitian L₁ fe fk)
      fun v hv ↦ ?_
    let u : Fin 4 → ℝ := fun i ↦ v i / d₁ i
    have hu : u ≠ 0 := by
      intro h0; apply hv; ext i
      have hi := congrFun h0 i
      simp only [u, Pi.zero_apply, div_eq_zero_iff] at hi
      exact hi.resolve_right (hd₁ i).ne'
    have hdu : (fun i ↦ d₁ i * u i) = v := by
      ext i; exact mul_div_cancel₀ (v i) (hd₁ i).ne'
    have hd₂u : (fun i ↦ d₂ i * u i) ≠ 0 := by
      intro h0; apply hu; ext i
      have hi := congrFun h0 i
      simp only [Pi.zero_apply, mul_eq_zero] at hi
      exact hi.resolve_left (hd₂ i).ne'
    have hpos := hsub.dotProduct_mulVec_pos hd₂u
    simp only [star_trivial] at hpos
    rw [← dotProduct_diagonal_mul_diagonal] at hpos
    change 0 < u ⬝ᵥ ((Matrix.diagonal ![(12 : ℝ), 12, L₁.h, L₁.h] *
        ((couplingMatrix L₁.swapAD fk fe).submatrix p p) *
        Matrix.diagonal ![(12 : ℝ), 12, L₁.h, L₁.h]) *ᵥ u) at hpos
    rw [← hcongr L₁ fe fk, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hpos
    have hquad : u ⬝ᵥ ((Matrix.diagonal ![L₁.h, L₁.h, (1 : ℝ), 1] * couplingMatrix L₁ fe fk *
        Matrix.diagonal ![L₁.h, L₁.h, (1 : ℝ), 1]) *ᵥ u) =
        v ⬝ᵥ (couplingMatrix L₁ fe fk *ᵥ v) := by
      rw [dotProduct_diagonal_mul_diagonal]
      exact congrArg₂ dotProduct hdu (congrArg (couplingMatrix L₁ fe fk *ᵥ ·) hdu)
    rw [hquad] at hpos
    change 0 < star v ⬝ᵥ (couplingMatrix L₁ fe fk *ᵥ v)
    rw [star_trivial]
    linarith
  constructor
  · exact hpos_of L hh
  · intro h a b
    have hsw : L.swapAD.swapAD = L := by ext <;> rfl
    have h1 : ∀ c d : ℝ, (couplingMatrix L.swapAD.swapAD d c).PosDef := by
      intro c d; rw [hsw]; exact h d c
    exact hpos_of L.swapAD hh h1 b a

/-! ### 4. Cartesian-Deviatoric `6 × 6` Energy Representation -/

/-- Symmetric `2 × 2` real tensor parametrized in Cartesian-deviatoric coordinates `(t, x₁, x₂)`:
`[[t + x₁, x₂], [x₂, t - x₁]]`. -/
def cartesianSymmMatrix2 (t x1 x2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => t + x1
    | 0, 1 => x2
    | 1, 0 => x2
    | 1, 1 => t - x1

theorem cartesianSymmMatrix2_def (t x1 x2 : ℝ) :
    cartesianSymmMatrix2 t x1 x2 = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => t + x1
      | 0, 1 => x2
      | 1, 0 => x2
      | 1, 1 => t - x1 := by rfl

@[simp, grind =]
theorem cartesianSymmMatrix2_zero_zero (t x1 x2 : ℝ) :
    cartesianSymmMatrix2 t x1 x2 0 0 = t + x1 := by rfl

@[simp, grind =]
theorem cartesianSymmMatrix2_zero_one (t x1 x2 : ℝ) :
    cartesianSymmMatrix2 t x1 x2 0 1 = x2 := by rfl

@[simp, grind =]
theorem cartesianSymmMatrix2_one_zero (t x1 x2 : ℝ) :
    cartesianSymmMatrix2 t x1 x2 1 0 = x2 := by rfl

@[simp, grind =]
theorem cartesianSymmMatrix2_one_one (t x1 x2 : ℝ) :
    cartesianSymmMatrix2 t x1 x2 1 1 = t - x1 := by rfl

/-- `cartesianSymmMatrix2 t x1 x2` is symmetric. -/
theorem cartesianSymmMatrix2_isSymm (t x1 x2 : ℝ) :
    (cartesianSymmMatrix2 t x1 x2).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Exact `6 × 6` symmetric matrix representing `24 / h * U(ε, κ)` in the frame rotated by `θ = 0`
in Cartesian-deviatoric coordinates `w = (t_ε, x₁, x₂, t_κ, y₁, y₂)` where
`x₁ = r_ε cos 2φ_ε`, `x₂ = r_ε sin 2φ_ε`, `y₁ = r_κ cos 2φ_κ`, `y₂ = r_κ sin 2φ_κ`. -/
noncomputable def cartesianEnergyMatrix6 (L : IdenticalLayerLaminate) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    let c4A := Real.cos (4 * L.Φ₀A); let s4A := Real.sin (4 * L.Φ₀A)
    let c2A := Real.cos (2 * L.Φ₁A); let s2A := Real.sin (2 * L.Φ₁A)
    let c4D := Real.cos (4 * L.Φ₀D); let s4D := Real.sin (4 * L.Φ₀D)
    let c2D := Real.cos (2 * L.Φ₁D); let s2D := Real.sin (2 * L.Φ₁D)
    let c4B := Real.cos (4 * L.Φ₀B); let s4B := Real.sin (4 * L.Φ₀B)
    let c2B := Real.cos (2 * L.Φ₁B); let s2B := Real.sin (2 * L.Φ₁B)
    match i, j with
    | 0, 0 => 96 * L.T₁
    | 0, 1 => 96 * L.R₁A * c2A
    | 0, 2 => 96 * L.R₁A * s2A
    | 0, 3 => 0
    | 0, 4 => 48 * L.h * L.R₁B * c2B
    | 0, 5 => 48 * L.h * L.R₁B * s2B
    | 1, 0 => 96 * L.R₁A * c2A
    | 1, 1 => 48 * (L.T₀ + L.R₀A * c4A)
    | 1, 2 => 48 * L.R₀A * s4A
    | 1, 3 => 48 * L.h * L.R₁B * c2B
    | 1, 4 => 24 * L.h * L.R₀B * c4B
    | 1, 5 => 24 * L.h * L.R₀B * s4B
    | 2, 0 => 96 * L.R₁A * s2A
    | 2, 1 => 48 * L.R₀A * s4A
    | 2, 2 => 48 * (L.T₀ - L.R₀A * c4A)
    | 2, 3 => 48 * L.h * L.R₁B * s2B
    | 2, 4 => 24 * L.h * L.R₀B * s4B
    | 2, 5 => -24 * L.h * L.R₀B * c4B
    | 3, 0 => 0
    | 3, 1 => 48 * L.h * L.R₁B * c2B
    | 3, 2 => 48 * L.h * L.R₁B * s2B
    | 3, 3 => 8 * L.h ^ 2 * L.T₁
    | 3, 4 => 8 * L.h ^ 2 * L.R₁D * c2D
    | 3, 5 => 8 * L.h ^ 2 * L.R₁D * s2D
    | 4, 0 => 48 * L.h * L.R₁B * c2B
    | 4, 1 => 24 * L.h * L.R₀B * c4B
    | 4, 2 => 24 * L.h * L.R₀B * s4B
    | 4, 3 => 8 * L.h ^ 2 * L.R₁D * c2D
    | 4, 4 => 4 * L.h ^ 2 * (L.T₀ + L.R₀D * c4D)
    | 4, 5 => 4 * L.h ^ 2 * L.R₀D * s4D
    | 5, 0 => 48 * L.h * L.R₁B * s2B
    | 5, 1 => 24 * L.h * L.R₀B * s4B
    | 5, 2 => -24 * L.h * L.R₀B * c4B
    | 5, 3 => 8 * L.h ^ 2 * L.R₁D * s2D
    | 5, 4 => 4 * L.h ^ 2 * L.R₀D * s4D
    | 5, 5 => 4 * L.h ^ 2 * (L.T₀ - L.R₀D * c4D)

theorem cartesianEnergyMatrix6_def (L : IdenticalLayerLaminate) :
    cartesianEnergyMatrix6 L = Matrix.of fun i j ↦
      let c4A := Real.cos (4 * L.Φ₀A); let s4A := Real.sin (4 * L.Φ₀A)
      let c2A := Real.cos (2 * L.Φ₁A); let s2A := Real.sin (2 * L.Φ₁A)
      let c4D := Real.cos (4 * L.Φ₀D); let s4D := Real.sin (4 * L.Φ₀D)
      let c2D := Real.cos (2 * L.Φ₁D); let s2D := Real.sin (2 * L.Φ₁D)
      let c4B := Real.cos (4 * L.Φ₀B); let s4B := Real.sin (4 * L.Φ₀B)
      let c2B := Real.cos (2 * L.Φ₁B); let s2B := Real.sin (2 * L.Φ₁B)
      match i, j with
      | 0, 0 => 96 * L.T₁
      | 0, 1 => 96 * L.R₁A * c2A
      | 0, 2 => 96 * L.R₁A * s2A
      | 0, 3 => 0
      | 0, 4 => 48 * L.h * L.R₁B * c2B
      | 0, 5 => 48 * L.h * L.R₁B * s2B
      | 1, 0 => 96 * L.R₁A * c2A
      | 1, 1 => 48 * (L.T₀ + L.R₀A * c4A)
      | 1, 2 => 48 * L.R₀A * s4A
      | 1, 3 => 48 * L.h * L.R₁B * c2B
      | 1, 4 => 24 * L.h * L.R₀B * c4B
      | 1, 5 => 24 * L.h * L.R₀B * s4B
      | 2, 0 => 96 * L.R₁A * s2A
      | 2, 1 => 48 * L.R₀A * s4A
      | 2, 2 => 48 * (L.T₀ - L.R₀A * c4A)
      | 2, 3 => 48 * L.h * L.R₁B * s2B
      | 2, 4 => 24 * L.h * L.R₀B * s4B
      | 2, 5 => -24 * L.h * L.R₀B * c4B
      | 3, 0 => 0
      | 3, 1 => 48 * L.h * L.R₁B * c2B
      | 3, 2 => 48 * L.h * L.R₁B * s2B
      | 3, 3 => 8 * L.h ^ 2 * L.T₁
      | 3, 4 => 8 * L.h ^ 2 * L.R₁D * c2D
      | 3, 5 => 8 * L.h ^ 2 * L.R₁D * s2D
      | 4, 0 => 48 * L.h * L.R₁B * c2B
      | 4, 1 => 24 * L.h * L.R₀B * c4B
      | 4, 2 => 24 * L.h * L.R₀B * s4B
      | 4, 3 => 8 * L.h ^ 2 * L.R₁D * c2D
      | 4, 4 => 4 * L.h ^ 2 * (L.T₀ + L.R₀D * c4D)
      | 4, 5 => 4 * L.h ^ 2 * L.R₀D * s4D
      | 5, 0 => 48 * L.h * L.R₁B * s2B
      | 5, 1 => 24 * L.h * L.R₀B * s4B
      | 5, 2 => -24 * L.h * L.R₀B * c4B
      | 5, 3 => 8 * L.h ^ 2 * L.R₁D * s2D
      | 5, 4 => 4 * L.h ^ 2 * L.R₀D * s4D
      | 5, 5 => 4 * L.h ^ 2 * (L.T₀ - L.R₀D * c4D) := by rfl

/-- `cartesianEnergyMatrix6 L` is symmetric. -/
theorem cartesianEnergyMatrix6_isSymm (L : IdenticalLayerLaminate) :
    (cartesianEnergyMatrix6 L).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `cartesianEnergyMatrix6 L` is Hermitian over `ℝ`. -/
theorem cartesianEnergyMatrix6_isHermitian (L : IdenticalLayerLaminate) :
    (cartesianEnergyMatrix6 L).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (cartesianEnergyMatrix6_isSymm L)

private lemma polarFourthOrder_inner_cart (T₀ T₁ R₀ R₁ Φ₀ Φ₁ te x1 x2 tk y1 y2 : ℝ) :
    ⟪cartesianSymmMatrix2 te x1 x2,
      applyMatrix (polarFourthOrder T₀ T₁ R₀ R₁ Φ₀ Φ₁ 0) (cartesianSymmMatrix2 tk y1 y2)⟫_ℝ =
      8 * T₁ * te * tk + 4 * T₀ * (x1 * y1 + x2 * y2) +
        4 * R₀ * ((x1 * y1 - x2 * y2) * Real.cos (4 * Φ₀) +
          (x1 * y2 + x2 * y1) * Real.sin (4 * Φ₀)) +
        8 * R₁ * ((te * y1 + tk * x1) * Real.cos (2 * Φ₁) +
          (te * y2 + tk * x2) * Real.sin (2 * Φ₁)) := by
  let W := polarFourthOrder T₀ T₁ R₀ R₁ Φ₀ Φ₁ 0
  have hW : IsHookeTensor W := polarFourthOrder_isHookeTensor _ _ _ _ _ _ _
  have hk := isHookeTensor_iff.mp hW
  have hm := hasMinorSymm_iff.mp hk.1
  have hM := hasMajorSymm_iff.mp hk.2
  have h0000 : W 0 0 0 0 =
      T₀ + 2 * T₁ + R₀ * Real.cos (4 * Φ₀) + 4 * R₁ * Real.cos (2 * Φ₁) := by simp [W]
  have h0001 : W 0 0 0 1 = R₀ * Real.sin (4 * Φ₀) + 2 * R₁ * Real.sin (2 * Φ₁) := by simp [W]
  have h0011 : W 0 0 1 1 = -T₀ + 2 * T₁ - R₀ * Real.cos (4 * Φ₀) := by simp [W]
  have h0101 : W 0 1 0 1 = T₀ - R₀ * Real.cos (4 * Φ₀) := by simp [W]
  have h0111 : W 0 1 1 1 = -R₀ * Real.sin (4 * Φ₀) + 2 * R₁ * Real.sin (2 * Φ₁) := by simp [W]
  have h1111 : W 1 1 1 1 =
      T₀ + 2 * T₁ + R₀ * Real.cos (4 * Φ₀) - 4 * R₁ * Real.cos (2 * Φ₁) := by simp [W]
  have h0010 : W 0 0 1 0 = W 0 0 0 1 := (hm 0 0 0 1).2
  have h0100 : W 0 1 0 0 = W 0 0 0 1 := hM 0 0 0 1
  have h1000 : W 1 0 0 0 = W 0 0 0 1 := by rw [hM 0 0 1 0, (hm 0 0 0 1).2]
  have h0110 : W 0 1 1 0 = W 0 1 0 1 := (hm 0 1 0 1).2
  have h1001 : W 1 0 0 1 = W 0 1 0 1 := (hm 0 1 0 1).1
  have h1010 : W 1 0 1 0 = W 0 1 0 1 := by rw [(hm 0 1 1 0).1, (hm 0 1 0 1).2]
  have h1011 : W 1 0 1 1 = W 0 1 1 1 := (hm 0 1 1 1).1
  have h1100 : W 1 1 0 0 = W 0 0 1 1 := hM 0 0 1 1
  have h1101 : W 1 1 0 1 = W 0 1 1 1 := hM 0 1 1 1
  have h1110 : W 1 1 1 0 = W 0 1 1 1 := by rw [hM 1 0 1 1, (hm 0 1 1 1).1]
  rw [frobenius_real_inner_eq_sum_mul]
  change ∑ i : Fin 2, ∑ j : Fin 2,
    cartesianSymmMatrix2 te x1 x2 i j * applyMatrix W (cartesianSymmMatrix2 tk y1 y2) i j = _
  simp only [Fin.sum_univ_two, applyMatrix_apply, cartesianSymmMatrix2_zero_zero,
    cartesianSymmMatrix2_zero_one, cartesianSymmMatrix2_one_zero, cartesianSymmMatrix2_one_one]
  rw [h0010, h0100, h1000, h0110, h1001, h1010, h1011, h1100, h1101, h1110,
    h0000, h0001, h0011, h0101, h0111, h1111]
  ring

/-- Exact `6 × 6` Cartesian-deviatoric energy formula for symmetric pairs `(ε, κ)`. -/
theorem laminateEnergyDensity_eq_cartesianEnergyMatrix6 (L : IdenticalLayerLaminate)
    (te x1 x2 tk y1 y2 : ℝ) :
    laminateEnergyDensity L (cartesianSymmMatrix2 te x1 x2) (cartesianSymmMatrix2 tk y1 y2) =
      (L.h / 24) * (![te, x1, x2, tk, y1, y2] ⬝ᵥ
        (cartesianEnergyMatrix6 L *ᵥ ![te, x1, x2, tk, y1, y2])) := by
  rw [laminateEnergyDensity_def, IdenticalLayerLaminate.tensorA_def,
    IdenticalLayerLaminate.tensorB_def, IdenticalLayerLaminate.tensorD_def,
    polarFourthOrder_inner_cart, polarFourthOrder_inner_cart, polarFourthOrder_inner_cart]
  simp only [dotProduct, mulVec, Fin.sum_univ_six, cartesianEnergyMatrix6_def,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Global positive definiteness of `[M(φ_ε, φ_κ)]` is equivalent to positive definiteness of the
constant `6 × 6` Cartesian-deviatoric energy matrix `cartesianEnergyMatrix6 L`. -/
theorem forall_posDef_couplingMatrix_iff_cartesianEnergyMatrix6 (L : IdenticalLayerLaminate)
    (hh : 0 < L.h) :
    (∀ fe fk : ℝ, (couplingMatrix L fe fk).PosDef) ↔ (cartesianEnergyMatrix6 L).PosDef := by
  rw [← energy_pos_iff_forall_posDef L hh]
  constructor
  · intro hU
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (cartesianEnergyMatrix6_isHermitian L)
      fun w hw ↦ ?_
    let ε := cartesianSymmMatrix2 (w 0) (w 1) (w 2)
    let κ := cartesianSymmMatrix2 (w 3) (w 4) (w 5)
    have hε : ε.IsSymm := cartesianSymmMatrix2_isSymm _ _ _
    have hκ : κ.IsSymm := cartesianSymmMatrix2_isSymm _ _ _
    have hne : ε ≠ 0 ∨ κ ≠ 0 := by
      by_contra h0; push Not at h0
      have hε00 := congrFun (congrFun h0.1 0) 0
      have hε11 := congrFun (congrFun h0.1 1) 1
      have hε01 := congrFun (congrFun h0.1 0) 1
      have hκ00 := congrFun (congrFun h0.2 0) 0
      have hκ11 := congrFun (congrFun h0.2 1) 1
      have hκ01 := congrFun (congrFun h0.2 0) 1
      simp only [ε, cartesianSymmMatrix2_zero_zero, cartesianSymmMatrix2_one_one,
        cartesianSymmMatrix2_zero_one, Matrix.zero_apply] at hε00 hε11 hε01
      simp only [κ, cartesianSymmMatrix2_zero_zero, cartesianSymmMatrix2_one_one,
        cartesianSymmMatrix2_zero_one, Matrix.zero_apply] at hκ00 hκ11 hκ01
      have hw0 : w 0 = 0 := by linarith
      have hw1 : w 1 = 0 := by linarith
      have hw3 : w 3 = 0 := by linarith
      have hw4 : w 4 = 0 := by linarith
      apply hw; ext i
      fin_cases i <;> simp [hw0, hw1, hε01, hw3, hw4, hκ01]
    have hposU : 0 < (L.h / 24) * (![w 0, w 1, w 2, w 3, w 4, w 5] ⬝ᵥ
        (cartesianEnergyMatrix6 L *ᵥ ![w 0, w 1, w 2, w 3, w 4, w 5])) := by
      rw [← laminateEnergyDensity_eq_cartesianEnergyMatrix6 L (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)]
      exact hU ε κ hε hκ hne
    have hweq : w = ![w 0, w 1, w 2, w 3, w 4, w 5] := by ext i; fin_cases i <;> rfl
    change 0 < star w ⬝ᵥ (cartesianEnergyMatrix6 L *ᵥ w)
    rw [star_trivial, hweq]
    have hdiv : 0 < L.h / 24 := by positivity
    exact pos_of_mul_pos_right hposU hdiv.le
  · intro hPD ε κ hε hκ hne
    let te := (ε 0 0 + ε 1 1) / 2
    let x1 := (ε 0 0 - ε 1 1) / 2
    let x2 := ε 0 1
    let tk := (κ 0 0 + κ 1 1) / 2
    let y1 := (κ 0 0 - κ 1 1) / 2
    let y2 := κ 0 1
    have htwo : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a ↦ by fin_cases a <;> simp
    have hεeq : ε = cartesianSymmMatrix2 te x1 x2 := by
      ext i j
      rcases htwo i with rfl | rfl <;> rcases htwo j with rfl | rfl
      · dsimp [te, x1]; rw [cartesianSymmMatrix2_zero_zero]; ring
      · rfl
      · rw [cartesianSymmMatrix2_one_zero]; exact hε.apply 0 1
      · dsimp [te, x1]; rw [cartesianSymmMatrix2_one_one]; ring
    have hκeq : κ = cartesianSymmMatrix2 tk y1 y2 := by
      ext i j
      rcases htwo i with rfl | rfl <;> rcases htwo j with rfl | rfl
      · dsimp [tk, y1]; rw [cartesianSymmMatrix2_zero_zero]; ring
      · rfl
      · rw [cartesianSymmMatrix2_one_zero]; exact hκ.apply 0 1
      · dsimp [tk, y1]; rw [cartesianSymmMatrix2_one_one]; ring
    have hwne : ![te, x1, x2, tk, y1, y2] ≠ 0 := by
      intro h0
      have hte0 : te = 0 := by simpa using congrFun h0 0
      have hx10 : x1 = 0 := by simpa using congrFun h0 1
      have hx20 : x2 = 0 := by simpa using congrFun h0 2
      have htk0 : tk = 0 := by simpa using congrFun h0 3
      have hy10 : y1 = 0 := by simpa using congrFun h0 4
      have hy20 : y2 = 0 := by simpa using congrFun h0 5
      rcases hne with hε0 | hκ0
      · apply hε0; rw [hεeq]; ext i j; fin_cases i <;> fin_cases j <;>
          simp [hte0, hx10, hx20]
      · apply hκ0; rw [hκeq]; ext i j; fin_cases i <;> fin_cases j <;>
          simp [htk0, hy10, hy20]
    rw [hεeq, hκeq, laminateEnergyDensity_eq_cartesianEnergyMatrix6 L te x1 x2 tk y1 y2]
    have hpos := hPD.dotProduct_mulVec_pos hwne
    simp only [star_trivial] at hpos
    exact mul_pos (by positivity) hpos

end Papers.arxiv_2309_17312
