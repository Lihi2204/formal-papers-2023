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

public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import PaperLib.Analysis.Matrix.ContinuumStrain
public import PaperLib.Analysis.Matrix.StrohFamily
public import PaperLib.Analysis.PDE.Biharmonic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Continuum-Mechanical Foundations, Constitutive Reductions, and Acoustic Matrices for Micro-Voids

This module formalizes the continuum-mechanical carriers, constitutive parameter identifications,
energy densities, stress fields, governing partial differential equations, positivity equivalences,
acoustic/Stroh matrices, wave speeds, Fu–Mielke impedance/decay matrices, and the concrete S235
structural steel benchmark for isotropic elastic materials with micro-voids under standard Lean
axioms.

## Main declarations

- Tensor & curl calculus: `antiMatrix`, `curlMatrix`, `cartan_decomp_fin_three`,
  `curlMatrix_smul_one`, `frobenius_norm_sq_skew_curlMatrix_smul_one`.
- Constitutive media & energy equivalence: `RelaxedMicromorphicMedium`, `MicroVoidsMedium`,
  `RelaxedMicromorphicMedium.toMicroVoids`, `RelaxedMicromorphicMedium.toMicroVoids_α_pos_iff`,
  `relaxedInternalEnergyDensity`, `relaxedTotalEnergyDensity`, `voidInternalEnergyDensity`,
  `voidTotalEnergyDensity`, `relaxedTotalEnergyDensity_smul_one_eq_voidTotalEnergyDensity`.
- PDE, stresses & positivity: `MicroVoidsMedium.voidForceStress`,
  `MicroVoidsMedium.voidMicroStress`, `MicroVoidsMedium.IsVoidPDESolution`,
  `MicroVoidsMedium.HasPositiveEnergy`, `RelaxedMicromorphicMedium.HasDislocationPositivity`,
  `RelaxedMicromorphicMedium.toMicroVoids_hasPositiveEnergy_iff`,
  `MicroVoidsMedium.elasticModuli_pos_iff_young_poisson`, `MicroVoidsMedium.IsWaveAdmissible`.
- Matrices, speeds, impedance & S235 benchmark: `planeWaveQ1`, `planeWaveQ1Tilde`, `rawT`, `rawR`,
  `rawQ`, `voidT`, `voidR`, `voidQ`, `inPlaneQ2`, `inPlaneQ2Tilde`, `directionalAcousticQ`,
  `subsonicAcousticQ`, `shearSpeed`, `longitudinalSpeed`, `coupledVoidSpeed`, `limitingSpeed`,
  `voidImpedanceMatrix`, `voidDecayMatrix`, `structuralSteelS235Relaxed`, `structuralSteelS235`.

## Source correspondence

Corresponds to `arXiv:2309.16147v1` (`waves-voids.tex`): Section 1 (`\eqref{energyvoid}`,
`\eqref{rwc10}`, Footnote 1), Section 2 (`\label{subsC}`, Footnotes 2 & 4,
`\eqref{XXXX}`, `\eqref{iden}`, Remark 2.1, `\eqref{PDE}`, `\eqref{const_poz_def}`–
`\eqref{const_poz_def1}`), Section 3 (`\eqref{syst1}`–`\eqref{syst1_3}`), Section 6
(`\eqref{x47}`, `\eqref{nTQ}`, `\eqref{xx1}`, `\eqref{PDE_Ray_tilda}`, `\eqref{v36}`,
`\eqref{limCh}`), Section 7 (`\eqref{explMielke}`, `\eqref{13E}`), and Section 8.

## Formalization Notes

- `\eqref{XXXX}` (`waves-voids.tex:275`): `a₂ ‖skew Curl P‖` omits the exponent `2` present in
  `waves-voids.tex:360, 396`; formalized with `‖infinitesimalRotation (curlMatrix P x)‖ ^ 2`.
- `\eqref{xx1}` (`waves-voids.tex:991`): entry `(1, 3)` reads `β k m a₁` instead of `β k m₁`.
- `\eqref{limCh}` (`waves-voids.tex:1131`): `min{v_s², v_m²}` replaces `v_t` by `v_s` and omits the
  square root; `limitingSpeed` is `min v_t v_m`.
- `\eqref{12}` (`waves-voids.tex:1154, 1189`): `k v² 1` omits the exponent `2` on `k` from
  `\eqref{n11}` and `\eqref{13E}`; `voidImpedanceMatrix` uses `voidQ k - (k ^ 2 * v ^ 2) • 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_16147

open Elasticity Matrix PaperLib.Analysis.PDE
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Section 2.1: Tensor Decompositions, Axial Map, and Row-Wise Matrix Curl -/

/-- Orthogonal Cartan decomposition `X = dev(sym X) + skew X + (tr X / 3) • 1` on `ℝ^{3×3}`. -/
theorem cartan_decomp_fin_three (X : Matrix (Fin 3) (Fin 3) ℝ) :
    X = deviatoric (infinitesimalStrain X) + infinitesimalRotation X +
      (X.trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  simp only [Matrix.add_apply, deviatoric_apply, infinitesimalStrain_apply,
    infinitesimalRotation_apply, trace_infinitesimalStrain, Matrix.smul_apply, smul_eq_mul,
    Fintype.card_fin, Nat.cast_ofNat]
  ring

/-- Skew-symmetric axial matrix `anti(v) ∈ 𝔰𝔬(3)` with `(antiMatrix v)_{i j} = -ε_{i j k} v_k`. -/
def antiMatrix (v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := TauCeti.crossProductMatrix ℝ v
theorem antiMatrix_def (v : Fin 3 → ℝ) : antiMatrix v = TauCeti.crossProductMatrix ℝ v := by rfl

@[simp] theorem antiMatrix_apply (v : Fin 3 → ℝ) (i j : Fin 3) :
    antiMatrix v i j = (Matrix.of ![![0, -v 2, v 1], ![v 2, 0, -v 0], ![-v 1, v 0, 0]]) i j := by
  fin_cases i <;> fin_cases j <;> simp [antiMatrix_def, TauCeti.crossProductMatrix_apply]

@[simp] theorem transpose_antiMatrix (v : Fin 3 → ℝ) : (antiMatrix v)ᵀ = -antiMatrix v := by
  rw [antiMatrix_def]; exact TauCeti.transpose_crossProductMatrix v

@[simp] theorem trace_antiMatrix (v : Fin 3 → ℝ) : (antiMatrix v).trace = 0 := by
  simp [Matrix.trace_fin_three]

/-- Row-wise matrix curl `(Curl P x)_{i j} = ∂_{j+1} P_{i, j+2}(x) - ∂_{j+2} P_{i, j+1}(x)`. -/
def curlMatrix (P : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    partialDeriv (j + 1) (fun y ↦ P y i (j + 2)) x - partialDeriv (j + 2) (fun y ↦ P y i (j + 1)) x

theorem curlMatrix_def (P : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    curlMatrix P x = Matrix.of fun i j ↦ partialDeriv (j + 1) (fun y ↦ P y i (j + 2)) x -
      partialDeriv (j + 2) (fun y ↦ P y i (j + 1)) x := by rfl

@[simp] theorem curlMatrix_apply (P : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    curlMatrix P x i j = partialDeriv (j + 1) (fun y ↦ P y i (j + 2)) x -
      partialDeriv (j + 2) (fun y ↦ P y i (j + 1)) x := by rfl

/-- For a spherical micro-distortion `P(y) = ζ(y) • 1`, `Curl(ζ • 1) = -anti(Dζ)`. -/
theorem curlMatrix_smul_one (ζ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    curlMatrix (fun y ↦ ζ y • (1 : Matrix (Fin 3) (Fin 3) ℝ)) x =
      -antiMatrix (spatialGrad ζ x) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Squared Frobenius norm of `skew(Curl(ζ • 1))` equals `2 * ‖Dζ‖²`. -/
theorem frobenius_norm_sq_skew_curlMatrix_smul_one (ζ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ‖infinitesimalRotation (curlMatrix (fun y ↦ ζ y • (1 : Matrix (Fin 3) (Fin 3) ℝ)) x)‖ ^ 2 =
      2 * ‖spatialGrad ζ x‖ ^ 2 := by
  have hskew : (-antiMatrix (spatialGrad ζ x))ᵀ = -(-antiMatrix (spatialGrad ζ x)) := by
    rw [transpose_neg, transpose_antiMatrix]
  rw [curlMatrix_smul_one, infinitesimalRotation_eq_self_of_transpose_eq_neg hskew,
    ← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three]; ring

/-! ### Section 2.2: Constitutive Media, Parameter Identification, and Energy Reduction -/

/-- Constitutive and inertial parameters of an isotropic relaxed micromorphic medium. -/
@[ext]
structure RelaxedMicromorphicMedium where
  /-- Reference mass density `ρ₀ > 0`. -/
  ρ₀ : ℝ
  /-- Micro-inertia weight parameter `η > 0`. -/
  η : ℝ
  /-- Internal characteristic time `τ_c > 0`. -/
  τc : ℝ
  /-- Characteristic length `L_c > 0`. -/
  Lc : ℝ
  /-- Meso-scale shear modulus `μ_e`. -/
  μe : ℝ
  /-- Meso-scale first Lamé parameter `λ_e`. -/
  lamE : ℝ
  /-- Micro-scale shear modulus `μ_micro`. -/
  μmicro : ℝ
  /-- Micro-scale first Lamé parameter `λ_micro`. -/
  lamMicro : ℝ
  /-- Dev-sym curvature weight `a₁`. -/
  a₁ : ℝ
  /-- Skew curvature weight `a₂`. -/
  a₂ : ℝ
  /-- Spherical curvature weight `a₃`. -/
  a₃ : ℝ
  /-- Strict positivity of mass density. -/
  hρ₀ : 0 < ρ₀
  /-- Strict positivity of micro-inertia weight. -/
  hη : 0 < η
  /-- Strict positivity of characteristic time. -/
  hτc : 0 < τc
  /-- Strict positivity of characteristic length. -/
  hLc : 0 < Lc

/-- Constitutive and inertial parameters of a Cowin–Nunziato elastic medium with micro-voids. -/
@[ext]
structure MicroVoidsMedium where
  /-- Reference mass density `ρ₀ > 0`. -/
  ρ₀ : ℝ
  /-- Equilibrated micro-inertia coefficient `ϰ > 0`. -/
  ϰ : ℝ
  /-- Shear modulus `μ_e`. -/
  μe : ℝ
  /-- First Lamé modulus `λ_e`. -/
  lamE : ℝ
  /-- Void diffusivity / curvature modulus `α`. -/
  α : ℝ
  /-- Void stiffness modulus `ξ`. -/
  ξ : ℝ
  /-- Macro-micro coupling modulus `β`. -/
  β : ℝ
  /-- Standing assumption `ρ₀ > 0`. -/
  hρ₀ : 0 < ρ₀
  /-- Standing assumption `ϰ > 0`. -/
  hϰ : 0 < ϰ

namespace RelaxedMicromorphicMedium

variable (R : RelaxedMicromorphicMedium)

/-- Meso-scale bulk modulus `κ_e = (2 μ_e + 3 λ_e) / 3`. -/
def elasticBulkModulus : ℝ := (2 * R.μe + 3 * R.lamE) / 3
theorem elasticBulkModulus_def : R.elasticBulkModulus = (2 * R.μe + 3 * R.lamE) / 3 := by rfl

/-- Micro-scale bulk modulus `κ_micro = (2 μ_micro + 3 λ_micro) / 3`. -/
def microBulkModulus : ℝ := (2 * R.μmicro + 3 * R.lamMicro) / 3
theorem microBulkModulus_def : R.microBulkModulus = (2 * R.μmicro + 3 * R.lamMicro) / 3 := by rfl

/-- Specialization of a relaxed micromorphic medium to the Cowin–Nunziato micro-voids medium. -/
def toMicroVoids : MicroVoidsMedium :=
  { ρ₀ := R.ρ₀, ϰ := 3 * R.η * R.τc ^ 2, μe := R.μe, lamE := R.lamE,
    α := 2 * R.μe * R.Lc ^ 2 * R.a₂,
    ξ := 3 * (2 * R.μe + 3 * R.lamE + 2 * R.μmicro + 3 * R.lamMicro),
    β := -(2 * R.μe + 3 * R.lamE), hρ₀ := R.hρ₀,
    hϰ := by have := R.hη; have := R.hτc; positivity }

theorem toMicroVoids_def : R.toMicroVoids =
    { ρ₀ := R.ρ₀, ϰ := 3 * R.η * R.τc ^ 2, μe := R.μe, lamE := R.lamE,
      α := 2 * R.μe * R.Lc ^ 2 * R.a₂,
      ξ := 3 * (2 * R.μe + 3 * R.lamE + 2 * R.μmicro + 3 * R.lamMicro),
      β := -(2 * R.μe + 3 * R.lamE), hρ₀ := R.hρ₀,
      hϰ := by have := R.hη; have := R.hτc; positivity } := by rfl

@[simp] theorem toMicroVoids_ρ₀ : R.toMicroVoids.ρ₀ = R.ρ₀ := by rfl
@[simp] theorem toMicroVoids_ϰ : R.toMicroVoids.ϰ = 3 * R.η * R.τc ^ 2 := by rfl
@[simp] theorem toMicroVoids_μe : R.toMicroVoids.μe = R.μe := by rfl
@[simp] theorem toMicroVoids_lamE : R.toMicroVoids.lamE = R.lamE := by rfl
@[simp] theorem toMicroVoids_α : R.toMicroVoids.α = 2 * R.μe * R.Lc ^ 2 * R.a₂ := by rfl
@[simp] theorem toMicroVoids_ξ :
    R.toMicroVoids.ξ = 3 * (2 * R.μe + 3 * R.lamE + 2 * R.μmicro + 3 * R.lamMicro) := by rfl
@[simp] theorem toMicroVoids_β : R.toMicroVoids.β = -(2 * R.μe + 3 * R.lamE) := by rfl

/-- Bulk-modulus representation `β = -3 κ_e` and `ξ = 9 (κ_e + κ_micro)` under `toMicroVoids`. -/
theorem toMicroVoids_β_ξ_bulk : R.toMicroVoids.β = -3 * R.elasticBulkModulus ∧
    R.toMicroVoids.ξ = 9 * (R.elasticBulkModulus + R.microBulkModulus) := by
  rw [toMicroVoids_β, toMicroVoids_ξ, elasticBulkModulus_def, microBulkModulus_def]
  constructor <;> ring

/-- For `μ_e > 0`, the micro-void curvature modulus `α` is positive iff `a₂ > 0`. -/
theorem toMicroVoids_α_pos_iff (hμe : 0 < R.μe) : 0 < R.toMicroVoids.α ↔ 0 < R.a₂ := by
  rw [toMicroVoids_α]; exact mul_pos_iff_of_pos_left (by have := R.hLc; positivity)

/-- Positive definiteness of the spherical relaxed micromorphic energy in dislocation form. -/
def HasDislocationPositivity : Prop :=
  0 < R.μe ∧ 0 < 2 * R.μe + 3 * R.lamE ∧ 0 < 2 * R.μmicro + 3 * R.lamMicro ∧ 0 < R.a₂
@[simp] theorem hasDislocationPositivity_iff : R.HasDislocationPositivity ↔
    0 < R.μe ∧ 0 < 2 * R.μe + 3 * R.lamE ∧ 0 < 2 * R.μmicro + 3 * R.lamMicro ∧ 0 < R.a₂ := by rfl

end RelaxedMicromorphicMedium

/-- Internal free-energy density `W_relax` of the isotropic relaxed micromorphic model. -/
def relaxedInternalEnergyDensity (R : RelaxedMicromorphicMedium) (μc : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (P : EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  let Du := gradMatrix (fun y ↦ u y t) x; let C := curlMatrix (fun y ↦ P y t) x
  R.μe * ‖infinitesimalStrain (Du - P x t)‖ ^ 2 + μc * ‖infinitesimalRotation (Du - P x t)‖ ^ 2 +
    (R.lamE / 2) * (Du - P x t).trace ^ 2 + R.μmicro * ‖infinitesimalStrain (P x t)‖ ^ 2 +
    (R.lamMicro / 2) * (P x t).trace ^ 2 + (R.μe * R.Lc ^ 2 / 2) *
      (R.a₁ * ‖deviatoric (infinitesimalStrain C)‖ ^ 2 +
        R.a₂ * ‖infinitesimalRotation C‖ ^ 2 + (R.a₃ / 3) * C.trace ^ 2)
theorem relaxedInternalEnergyDensity_def (R : RelaxedMicromorphicMedium) (μc : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (P : EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : relaxedInternalEnergyDensity R μc u P x t =
      R.μe * ‖infinitesimalStrain (gradMatrix (fun y ↦ u y t) x - P x t)‖ ^ 2 +
        μc * ‖infinitesimalRotation (gradMatrix (fun y ↦ u y t) x - P x t)‖ ^ 2 +
        (R.lamE / 2) * (gradMatrix (fun y ↦ u y t) x - P x t).trace ^ 2 +
        R.μmicro * ‖infinitesimalStrain (P x t)‖ ^ 2 + (R.lamMicro / 2) * (P x t).trace ^ 2 +
        (R.μe * R.Lc ^ 2 / 2) *
          (R.a₁ * ‖deviatoric (infinitesimalStrain (curlMatrix (fun y ↦ P y t) x))‖ ^ 2 +
            R.a₂ * ‖infinitesimalRotation (curlMatrix (fun y ↦ P y t) x)‖ ^ 2 +
            (R.a₃ / 3) * (curlMatrix (fun y ↦ P y t) x).trace ^ 2) := by rfl

/-- Total (kinetic plus internal) energy density of the relaxed micromorphic model. -/
def relaxedTotalEnergyDensity (R : RelaxedMicromorphicMedium) (μc : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (P : EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * R.ρ₀ * ‖deriv (fun s ↦ u x s) t‖ ^ 2 +
    (1 / 2 : ℝ) * R.ρ₀ * R.η * R.τc ^ 2 * ‖Matrix.of fun i j ↦ deriv (fun s ↦ P x s i j) t‖ ^ 2 +
    relaxedInternalEnergyDensity R μc u P x t
theorem relaxedTotalEnergyDensity_def (R : RelaxedMicromorphicMedium) (μc : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (P : EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : relaxedTotalEnergyDensity R μc u P x t =
      (1 / 2 : ℝ) * R.ρ₀ * ‖deriv (fun s ↦ u x s) t‖ ^ 2 +
        (1 / 2 : ℝ) * R.ρ₀ * R.η * R.τc ^ 2 *
          ‖Matrix.of fun i j ↦ deriv (fun s ↦ P x s i j) t‖ ^ 2 +
        relaxedInternalEnergyDensity R μc u P x t := by rfl

/-- Internal strain-void energy density of the Cowin–Nunziato micro-voids model. -/
def voidInternalEnergyDensity (M : MicroVoidsMedium)
    (u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (ζ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  M.μe * ‖symmGrad (fun y ↦ u y t) x‖ ^ 2 + (M.lamE / 2) * (spatialDiv (fun y ↦ u y t) x) ^ 2 +
    (M.ξ / 2) * (ζ x t) ^ 2 + (M.α / 2) * ‖spatialGrad (fun y ↦ ζ y t) x‖ ^ 2 +
    M.β * spatialDiv (fun y ↦ u y t) x * ζ x t
theorem voidInternalEnergyDensity_def (M : MicroVoidsMedium)
    (u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (ζ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    voidInternalEnergyDensity M u ζ x t = M.μe * ‖symmGrad (fun y ↦ u y t) x‖ ^ 2 +
      (M.lamE / 2) * (spatialDiv (fun y ↦ u y t) x) ^ 2 + (M.ξ / 2) * (ζ x t) ^ 2 +
      (M.α / 2) * ‖spatialGrad (fun y ↦ ζ y t) x‖ ^ 2 +
      M.β * spatialDiv (fun y ↦ u y t) x * ζ x t := by rfl

/-- Total (kinetic plus internal) energy density of the Cowin–Nunziato micro-voids model. -/
def voidTotalEnergyDensity (M : MicroVoidsMedium)
    (u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (ζ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * M.ρ₀ * ‖deriv (fun s ↦ u x s) t‖ ^ 2 +
    (1 / 2 : ℝ) * M.ρ₀ * M.ϰ * (deriv (fun s ↦ ζ x s) t) ^ 2 + voidInternalEnergyDensity M u ζ x t
theorem voidTotalEnergyDensity_def (M : MicroVoidsMedium)
    (u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (ζ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    voidTotalEnergyDensity M u ζ x t = (1 / 2 : ℝ) * M.ρ₀ * ‖deriv (fun s ↦ u x s) t‖ ^ 2 +
      (1 / 2 : ℝ) * M.ρ₀ * M.ϰ * (deriv (fun s ↦ ζ x s) t) ^ 2 +
      voidInternalEnergyDensity M u ζ x t := by rfl

/-- At `μ_c = 0` and `P = ζ • 1`, the relaxed micromorphic internal energy density equals the
Cowin–Nunziato internal energy density of `R.toMicroVoids`. -/
theorem relaxedInternalEnergyDensity_smul_one_eq_voidInternalEnergyDensity
    (R : RelaxedMicromorphicMedium)
    (u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (ζ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    relaxedInternalEnergyDensity R 0 u (fun y s ↦ ζ y s • (1 : Matrix (Fin 3) (Fin 3) ℝ)) x t =
      voidInternalEnergyDensity R.toMicroVoids u ζ x t := by
  have hCskew : (-antiMatrix (spatialGrad (fun y ↦ ζ y t) x))ᵀ =
      -(-antiMatrix (spatialGrad (fun y ↦ ζ y t) x)) := by rw [transpose_neg, transpose_antiMatrix]
  have hCsym :
      infinitesimalStrain (curlMatrix (fun y ↦ ζ y t • (1 : Matrix (Fin 3) (Fin 3) ℝ)) x) = 0 := by
    rw [curlMatrix_smul_one]; exact infinitesimalStrain_eq_zero_of_transpose_eq_neg hCskew
  have hCtr : (curlMatrix (fun y ↦ ζ y t • (1 : Matrix (Fin 3) (Fin 3) ℝ)) x).trace = 0 := by
    rw [curlMatrix_smul_one, trace_neg, trace_antiMatrix, neg_zero]
  have hsymSub :
      ‖infinitesimalStrain
          (gradMatrix (fun y ↦ u y t) x - ζ x t • (1 : Matrix (Fin 3) (Fin 3) ℝ))‖ ^ 2 =
        ‖symmGrad (fun y ↦ u y t) x‖ ^ 2 - 2 * spatialDiv (fun y ↦ u y t) x * ζ x t +
          3 * (ζ x t) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul,
      ← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul, symmGrad_def]
    simp [Fin.sum_univ_three, spatialDiv_apply]; ring
  have hsymP :
      ‖infinitesimalStrain (ζ x t • (1 : Matrix (Fin 3) (Fin 3) ℝ))‖ ^ 2 = 3 * (ζ x t) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
    simp [Fin.sum_univ_three]; ring
  have htrSub :
      (gradMatrix (fun y ↦ u y t) x - ζ x t • (1 : Matrix (Fin 3) (Fin 3) ℝ)).trace =
        spatialDiv (fun y ↦ u y t) x - 3 * ζ x t := by
    rw [trace_sub, trace_gradMatrix, trace_smul, trace_one, Fintype.card_fin, Nat.cast_ofNat,
      smul_eq_mul, mul_comm]
  have htrP : (ζ x t • (1 : Matrix (Fin 3) (Fin 3) ℝ)).trace = 3 * ζ x t := by
    rw [trace_smul, trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, mul_comm]
  rw [relaxedInternalEnergyDensity_def, voidInternalEnergyDensity_def, hsymSub, hsymP, htrSub,
    htrP, hCsym, hCtr, frobenius_norm_sq_skew_curlMatrix_smul_one, deviatoric_zero, norm_zero]
  simp only [RelaxedMicromorphicMedium.toMicroVoids_μe, RelaxedMicromorphicMedium.toMicroVoids_lamE,
    RelaxedMicromorphicMedium.toMicroVoids_α, RelaxedMicromorphicMedium.toMicroVoids_ξ,
    RelaxedMicromorphicMedium.toMicroVoids_β]
  ring

/-- At `μ_c = 0` and `P = ζ • 1`, the relaxed micromorphic total energy density coincides with
the Cowin–Nunziato total energy density of `R.toMicroVoids`. -/
theorem relaxedTotalEnergyDensity_smul_one_eq_voidTotalEnergyDensity
    (R : RelaxedMicromorphicMedium)
    (u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (ζ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    relaxedTotalEnergyDensity R 0 u (fun y s ↦ ζ y s • (1 : Matrix (Fin 3) (Fin 3) ℝ)) x t =
      voidTotalEnergyDensity R.toMicroVoids u ζ x t := by
  have hPderiv : (Matrix.of fun i j : Fin 3 ↦
      deriv (fun s ↦ (ζ x s • (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j) t) =
      deriv (fun s ↦ ζ x s) t • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hPkin : ‖deriv (fun s ↦ ζ x s) t • (1 : Matrix (Fin 3) (Fin 3) ℝ)‖ ^ 2 =
      3 * (deriv (fun s ↦ ζ x s) t) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
    simp [Fin.sum_univ_three]; ring
  rw [relaxedTotalEnergyDensity_def, voidTotalEnergyDensity_def, hPderiv, hPkin,
    relaxedInternalEnergyDensity_smul_one_eq_voidInternalEnergyDensity]
  simp only [RelaxedMicromorphicMedium.toMicroVoids_ρ₀, RelaxedMicromorphicMedium.toMicroVoids_ϰ]
  ring

/-! ### Section 2.3, 3, 6 & 7: Micro-Voids Stress, PDE, Positivity, Matrices, and Impedance -/

namespace MicroVoidsMedium

variable (M : MicroVoidsMedium)

/-- Symmetric Cauchy force-stress tensor `σ = 2 μ_e sym(Du) + (λ_e div u + β ζ) • 1`. -/
def voidForceStress (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (ζ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  (2 * M.μe) • symmGrad u x + (M.lamE * spatialDiv u x + M.β * ζ x) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

theorem voidForceStress_def (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (ζ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    M.voidForceStress u ζ x = (2 * M.μe) • symmGrad u x +
      (M.lamE * spatialDiv u x + M.β * ζ x) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rfl

@[simp] theorem voidForceStress_apply (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (ζ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    M.voidForceStress u ζ x i j = 2 * M.μe * symmGrad u x i j +
      (M.lamE * spatialDiv u x + M.β * ζ x) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  simp [voidForceStress_def, smul_eq_mul]

/-- Equilibrated micro-stress vector `h = α • Dζ` of the Cowin–Nunziato theory. -/
def voidMicroStress (ζ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := M.α • spatialGrad ζ x
theorem voidMicroStress_def (ζ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    M.voidMicroStress ζ x = M.α • spatialGrad ζ x := by rfl
@[simp] theorem voidMicroStress_apply (ζ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    M.voidMicroStress ζ x i = M.α * partialDeriv i ζ x := by simp [voidMicroStress_def]

/-- Homogeneous 3D Cowin–Nunziato coupled displacement-void PDE system on `ℝ³ × ℝ`. -/
def IsVoidPDESolution (u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (ζ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) : Prop :=
  (∀ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (r : Fin 3),
    M.μe * (∑ l : Fin 3, partialDeriv l (partialDeriv l (fun y ↦ u y t r)) x) +
      (M.lamE + M.μe) * (∑ l : Fin 3, partialDeriv l (partialDeriv r (fun y ↦ u y t l)) x) +
      M.β * partialDeriv r (fun y ↦ ζ y t) x =
      M.ρ₀ * deriv (deriv (fun s ↦ u x s r)) t) ∧
  (∀ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
    M.α * (∑ l : Fin 3, partialDeriv l (partialDeriv l (fun y ↦ ζ y t)) x) -
      M.ξ * ζ x t - M.β * (∑ l : Fin 3, partialDeriv l (fun y ↦ u y t l) x) =
      M.ρ₀ * M.ϰ * deriv (deriv (fun s ↦ ζ x s)) t)

@[simp] theorem isVoidPDESolution_iff (u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (ζ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) :
    M.IsVoidPDESolution u ζ ↔
      (∀ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (r : Fin 3),
        M.μe * (∑ l : Fin 3, partialDeriv l (partialDeriv l (fun y ↦ u y t r)) x) +
          (M.lamE + M.μe) * (∑ l : Fin 3, partialDeriv l (partialDeriv r (fun y ↦ u y t l)) x) +
          M.β * partialDeriv r (fun y ↦ ζ y t) x =
          M.ρ₀ * deriv (deriv (fun s ↦ u x s r)) t) ∧
      (∀ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
        M.α * (∑ l : Fin 3, partialDeriv l (partialDeriv l (fun y ↦ ζ y t)) x) -
          M.ξ * ζ x t - M.β * (∑ l : Fin 3, partialDeriv l (fun y ↦ u y t l) x) =
          M.ρ₀ * M.ϰ * deriv (deriv (fun s ↦ ζ x s)) t) := by rfl

/-- Positive definiteness of the Cowin–Nunziato internal energy density. -/
def HasPositiveEnergy : Prop :=
  0 < 3 * M.lamE + 2 * M.μe ∧ 0 < M.μe ∧ 0 < M.ξ ∧ 0 < M.α ∧
    3 * M.β ^ 2 < (3 * M.lamE + 2 * M.μe) * M.ξ

@[simp] theorem hasPositiveEnergy_iff :
    M.HasPositiveEnergy ↔ 0 < 3 * M.lamE + 2 * M.μe ∧ 0 < M.μe ∧ 0 < M.ξ ∧ 0 < M.α ∧
      3 * M.β ^ 2 < (3 * M.lamE + 2 * M.μe) * M.ξ := by rfl

/-- Meso-scale Young's modulus `E = μ_e (3 λ_e + 2 μ_e) / (λ_e + μ_e)`. -/
def youngModulus : ℝ := M.μe * (3 * M.lamE + 2 * M.μe) / (M.lamE + M.μe)
theorem youngModulus_def : M.youngModulus = M.μe * (3 * M.lamE + 2 * M.μe) / (M.lamE + M.μe) :=
  by rfl

/-- Meso-scale Poisson's ratio `ν = λ_e / (2 (λ_e + μ_e))`. -/
def poissonRatio : ℝ := M.lamE / (2 * (M.lamE + M.μe))
theorem poissonRatio_def : M.poissonRatio = M.lamE / (2 * (M.lamE + M.μe)) := by rfl

/-- Equivalence between `3 λ_e + 2 μ_e > 0 ∧ μ_e > 0` and `E > 0 ∧ -1 < ν < 1 / 2`. -/
theorem elasticModuli_pos_iff_young_poisson :
    (0 < 3 * M.lamE + 2 * M.μe ∧ 0 < M.μe) ↔
      (M.lamE + M.μe ≠ 0 ∧ 0 < M.youngModulus ∧ -1 < M.poissonRatio ∧ M.poissonRatio < 1 / 2) := by
  rw [youngModulus_def, poissonRatio_def]
  constructor
  · rintro ⟨hK, hμ⟩
    have hsum : 0 < M.lamE + M.μe := by linarith
    have h2sum : 0 < 2 * (M.lamE + M.μe) := by linarith
    refine ⟨hsum.ne', div_pos (mul_pos hμ hK) hsum, ?_, ?_⟩
    · rw [lt_div_iff₀ h2sum]; linarith
    · rw [div_lt_iff₀ h2sum]; linarith
  · rintro ⟨hne, hE, hν1, hν2⟩
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have h2neg : 2 * (M.lamE + M.μe) < 0 := by linarith
      have hKneg : 3 * M.lamE + 2 * M.μe < 0 := by
        have h1 := mul_lt_mul_of_neg_right hν1 h2neg
        rw [div_mul_cancel₀ _ h2neg.ne] at h1; linarith
      have hμneg : M.μe < 0 := by
        have h2 := mul_lt_mul_of_neg_right hν2 h2neg
        rw [div_mul_cancel₀ _ h2neg.ne] at h2; linarith
      have hEneg : M.μe * (3 * M.lamE + 2 * M.μe) / (M.lamE + M.μe) < 0 :=
        div_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hμneg hKneg) hneg
      exact absurd hE (not_lt.mpr hEneg.le)
    · have h2pos : 0 < 2 * (M.lamE + M.μe) := by linarith
      have h1 := (lt_div_iff₀ h2pos).mp hν1
      have h2 := (div_lt_iff₀ h2pos).mp hν2
      exact ⟨by linarith, by linarith⟩

/-- Strict wave-admissibility condition `μ_e > 0`, `λ_e + 2 μ_e > 0`, `α > 0`, and
`β² < (λ_e + 2 μ_e) ξ`. -/
def IsWaveAdmissible : Prop :=
  0 < M.μe ∧ 0 < M.lamE + 2 * M.μe ∧ 0 < M.α ∧ M.β ^ 2 < (M.lamE + 2 * M.μe) * M.ξ

@[simp] theorem isWaveAdmissible_iff :
    M.IsWaveAdmissible ↔
      0 < M.μe ∧ 0 < M.lamE + 2 * M.μe ∧ 0 < M.α ∧ M.β ^ 2 < (M.lamE + 2 * M.μe) * M.ξ := by rfl

/-- Positive internal energy implies strict wave admissibility. -/
theorem HasPositiveEnergy.isWaveAdmissible {M : MicroVoidsMedium}
    (h : M.HasPositiveEnergy) : M.IsWaveAdmissible := by
  rw [hasPositiveEnergy_iff] at h; rw [isWaveAdmissible_iff]
  rcases h with ⟨hK, hμ, hξ, hα, hdet⟩
  exact ⟨hμ, by linarith, hα, by nlinarith⟩

/-- Coupled `2 × 2` longitudinal-void acoustic matrix `Q₁(k)`. -/
def planeWaveQ1 (k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(M.lamE + 2 * M.μe) * k ^ 2, M.β * k], ![M.β * k, M.α * k ^ 2 + M.ξ]]
theorem planeWaveQ1_def (k : ℝ) : M.planeWaveQ1 k =
    Matrix.of ![![(M.lamE + 2 * M.μe) * k ^ 2, M.β * k], ![M.β * k, M.α * k ^ 2 + M.ξ]] := by rfl
@[simp] theorem planeWaveQ1_apply (k : ℝ) (i j : Fin 2) : M.planeWaveQ1 k i j =
    (![![(M.lamE + 2 * M.μe) * k ^ 2, M.β * k], ![M.β * k, M.α * k ^ 2 + M.ξ]]) i j := by rfl

/-- Diagonal `2 × 2` inertia matrix `Î₂ = diag(ρ₀, ρ₀ ϰ)`. -/
def planeWaveInertia2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![M.ρ₀, M.ρ₀ * M.ϰ]
theorem planeWaveInertia2_def : M.planeWaveInertia2 = Matrix.diagonal ![M.ρ₀, M.ρ₀ * M.ϰ] := by rfl
@[simp] theorem planeWaveInertia2_apply (i j : Fin 2) :
    M.planeWaveInertia2 i j = Matrix.diagonal ![M.ρ₀, M.ρ₀ * M.ϰ] i j := by rfl

/-- Square root `Î₂^{1/2}` of `planeWaveInertia2`. -/
def planeWaveInertia2Sqrt : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![√M.ρ₀, √(M.ρ₀ * M.ϰ)]
theorem planeWaveInertia2Sqrt_def :
    M.planeWaveInertia2Sqrt = Matrix.diagonal ![√M.ρ₀, √(M.ρ₀ * M.ϰ)] := by rfl
@[simp] theorem planeWaveInertia2Sqrt_apply (i j : Fin 2) :
    M.planeWaveInertia2Sqrt i j = Matrix.diagonal ![√M.ρ₀, √(M.ρ₀ * M.ϰ)] i j := by rfl
/-- Inverse square root `Î₂^{-1/2}` of `planeWaveInertia2`. -/
def planeWaveInertia2InvSqrt : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![(√M.ρ₀)⁻¹, (√(M.ρ₀ * M.ϰ))⁻¹]
theorem planeWaveInertia2InvSqrt_def :
    M.planeWaveInertia2InvSqrt = Matrix.diagonal ![(√M.ρ₀)⁻¹, (√(M.ρ₀ * M.ϰ))⁻¹] := by rfl
@[simp] theorem planeWaveInertia2InvSqrt_apply (i j : Fin 2) :
    M.planeWaveInertia2InvSqrt i j = Matrix.diagonal ![(√M.ρ₀)⁻¹, (√(M.ρ₀ * M.ϰ))⁻¹] i j := by rfl
/-- Mass-normalized `2 × 2` symmetric acoustic matrix `Q̃(k) = Î₂^{-1/2} Q₁(k) Î₂^{-1/2}`. -/
def planeWaveQ1Tilde (k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(M.lamE + 2 * M.μe) * k ^ 2 / M.ρ₀, M.β * k / (M.ρ₀ * √M.ϰ)],
    ![M.β * k / (M.ρ₀ * √M.ϰ), (M.α * k ^ 2 + M.ξ) / (M.ρ₀ * M.ϰ)]]
theorem planeWaveQ1Tilde_def (k : ℝ) : M.planeWaveQ1Tilde k =
    Matrix.of ![![(M.lamE + 2 * M.μe) * k ^ 2 / M.ρ₀, M.β * k / (M.ρ₀ * √M.ϰ)],
      ![M.β * k / (M.ρ₀ * √M.ϰ), (M.α * k ^ 2 + M.ξ) / (M.ρ₀ * M.ϰ)]] := by rfl
@[simp] theorem planeWaveQ1Tilde_apply (k : ℝ) (i j : Fin 2) : M.planeWaveQ1Tilde k i j =
    (![![(M.lamE + 2 * M.μe) * k ^ 2 / M.ρ₀, M.β * k / (M.ρ₀ * √M.ϰ)],
      ![M.β * k / (M.ρ₀ * √M.ϰ), (M.α * k ^ 2 + M.ξ) / (M.ρ₀ * M.ϰ)]]) i j := by rfl
/-- Congruence identity `Q̃(k) = Î₂^{-1/2} Q₁(k) Î₂^{-1/2}`. -/
theorem planeWaveQ1Tilde_eq_conj (k : ℝ) : M.planeWaveQ1Tilde k =
    M.planeWaveInertia2InvSqrt * M.planeWaveQ1 k * M.planeWaveInertia2InvSqrt := by
  have hρinv : M.ρ₀⁻¹ = (√M.ρ₀)⁻¹ ^ 2 := by rw [inv_pow, Real.sq_sqrt M.hρ₀.le]
  have hϰinv : M.ϰ⁻¹ = (√M.ϰ)⁻¹ ^ 2 := by rw [inv_pow, Real.sq_sqrt M.hϰ.le]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_two, Matrix.mul_apply, Real.sqrt_mul M.hρ₀.le, div_eq_mul_inv,
      hρinv, hϰinv] <;> ring

/-- Unrescaled Rayleigh principal matrix `T = k² diag(μ_e, 2 μ_e + λ_e, α)`. -/
def rawT (k : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (k ^ 2) • Matrix.diagonal ![M.μe, 2 * M.μe + M.lamE, M.α]
theorem rawT_def (k : ℝ) : M.rawT k = (k ^ 2) • Matrix.diagonal ![M.μe, 2 * M.μe + M.lamE, M.α] :=
  by rfl
@[simp] theorem rawT_apply (k : ℝ) (i j : Fin 3) :
    M.rawT k i j = k ^ 2 * Matrix.diagonal ![M.μe, 2 * M.μe + M.lamE, M.α] i j := by rfl
/-- Unrescaled Rayleigh coupling matrix `R`. -/
def rawR (k : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  k • Matrix.of ![![0, k * M.lamE, 0], ![k * M.μe, 0, 0], ![0, M.β, 0]]
theorem rawR_def (k : ℝ) :
    M.rawR k = k • Matrix.of ![![0, k * M.lamE, 0], ![k * M.μe, 0, 0], ![0, M.β, 0]] := by rfl
@[simp] theorem rawR_apply (k : ℝ) (i j : Fin 3) :
    M.rawR k i j = k * (![![0, k * M.lamE, 0], ![k * M.μe, 0, 0], ![0, M.β, 0]]) i j := by rfl
/-- Unrescaled Rayleigh tangential stiffness matrix `Q`. -/
def rawQ (k : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![k ^ 2 * (2 * M.μe + M.lamE), 0, M.β * k], ![0, k ^ 2 * M.μe, 0],
    ![M.β * k, 0, k ^ 2 * M.α + M.ξ]]
theorem rawQ_def (k : ℝ) : M.rawQ k =
    Matrix.of ![![k ^ 2 * (2 * M.μe + M.lamE), 0, M.β * k], ![0, k ^ 2 * M.μe, 0],
      ![M.β * k, 0, k ^ 2 * M.α + M.ξ]] := by rfl
@[simp] theorem rawQ_apply (k : ℝ) (i j : Fin 3) : M.rawQ k i j =
    (![![k ^ 2 * (2 * M.μe + M.lamE), 0, M.β * k], ![0, k ^ 2 * M.μe, 0],
      ![M.β * k, 0, k ^ 2 * M.α + M.ξ]]) i j := by rfl
/-- Diagonal `3 × 3` inertia matrix `Î = diag(ρ₀, ρ₀, ρ₀ ϰ)`. -/
def rawInertia : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![M.ρ₀, M.ρ₀, M.ρ₀ * M.ϰ]
theorem rawInertia_def : M.rawInertia = Matrix.diagonal ![M.ρ₀, M.ρ₀, M.ρ₀ * M.ϰ] := by rfl
@[simp] theorem rawInertia_apply (i j : Fin 3) :
    M.rawInertia i j = Matrix.diagonal ![M.ρ₀, M.ρ₀, M.ρ₀ * M.ϰ] i j := by rfl
/-- Square root `Î^{1/2}` of `rawInertia`. -/
def rawInertiaSqrt : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![√M.ρ₀, √M.ρ₀, √(M.ρ₀ * M.ϰ)]
theorem rawInertiaSqrt_def :
    M.rawInertiaSqrt = Matrix.diagonal ![√M.ρ₀, √M.ρ₀, √(M.ρ₀ * M.ϰ)] := by rfl
@[simp] theorem rawInertiaSqrt_apply (i j : Fin 3) :
    M.rawInertiaSqrt i j = Matrix.diagonal ![√M.ρ₀, √M.ρ₀, √(M.ρ₀ * M.ϰ)] i j := by rfl

/-- Inverse square root `Î^{-1/2}` of `rawInertia`. -/
def rawInertiaInvSqrt : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![(√M.ρ₀)⁻¹, (√M.ρ₀)⁻¹, (√(M.ρ₀ * M.ϰ))⁻¹]
theorem rawInertiaInvSqrt_def :
    M.rawInertiaInvSqrt = Matrix.diagonal ![(√M.ρ₀)⁻¹, (√M.ρ₀)⁻¹, (√(M.ρ₀ * M.ϰ))⁻¹] := by rfl
@[simp] theorem rawInertiaInvSqrt_apply (i j : Fin 3) :
    M.rawInertiaInvSqrt i j = Matrix.diagonal ![(√M.ρ₀)⁻¹, (√M.ρ₀)⁻¹, (√(M.ρ₀ * M.ϰ))⁻¹] i j := by
  rfl

/-- Mass-normalized Rayleigh principal matrix `𝒯 = Î^{-1/2} T Î^{-1/2}`. -/
def voidT (k : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (k ^ 2) • Matrix.diagonal ![M.μe / M.ρ₀, (2 * M.μe + M.lamE) / M.ρ₀, M.α / (M.ρ₀ * M.ϰ)]
theorem voidT_def (k : ℝ) : M.voidT k =
    (k ^ 2) • Matrix.diagonal ![M.μe / M.ρ₀, (2 * M.μe + M.lamE) / M.ρ₀, M.α / (M.ρ₀ * M.ϰ)] :=
  by rfl
@[simp] theorem voidT_apply (k : ℝ) (i j : Fin 3) : M.voidT k i j =
    k ^ 2 *
      Matrix.diagonal ![M.μe / M.ρ₀, (2 * M.μe + M.lamE) / M.ρ₀, M.α / (M.ρ₀ * M.ϰ)] i j := by rfl

/-- Mass-normalized Rayleigh coupling matrix `ℛ = Î^{-1/2} R Î^{-1/2}`. -/
def voidR (k : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  k • Matrix.of ![![0, k * (M.lamE / M.ρ₀), 0], ![k * (M.μe / M.ρ₀), 0, 0],
    ![0, M.β / (M.ρ₀ * √M.ϰ), 0]]
theorem voidR_def (k : ℝ) : M.voidR k =
    k • Matrix.of ![![0, k * (M.lamE / M.ρ₀), 0], ![k * (M.μe / M.ρ₀), 0, 0],
      ![0, M.β / (M.ρ₀ * √M.ϰ), 0]] := by rfl
@[simp] theorem voidR_apply (k : ℝ) (i j : Fin 3) : M.voidR k i j =
    k * (![![0, k * (M.lamE / M.ρ₀), 0], ![k * (M.μe / M.ρ₀), 0, 0],
      ![0, M.β / (M.ρ₀ * √M.ϰ), 0]]) i j := by rfl

/-- Mass-normalized Rayleigh tangential stiffness matrix `𝒬 = Î^{-1/2} Q Î^{-1/2}`. -/
def voidQ (k : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![(2 * M.μe + M.lamE) / M.ρ₀ * k ^ 2, 0, M.β * k / (M.ρ₀ * √M.ϰ)],
    ![0, M.μe / M.ρ₀ * k ^ 2, 0], ![M.β * k / (M.ρ₀ * √M.ϰ), 0, (M.α * k ^ 2 + M.ξ) / (M.ρ₀ * M.ϰ)]]
theorem voidQ_def (k : ℝ) : M.voidQ k =
    Matrix.of ![![(2 * M.μe + M.lamE) / M.ρ₀ * k ^ 2, 0, M.β * k / (M.ρ₀ * √M.ϰ)],
      ![0, M.μe / M.ρ₀ * k ^ 2, 0],
      ![M.β * k / (M.ρ₀ * √M.ϰ), 0, (M.α * k ^ 2 + M.ξ) / (M.ρ₀ * M.ϰ)]] := by rfl
@[simp] theorem voidQ_apply (k : ℝ) (i j : Fin 3) : M.voidQ k i j =
    (![![(2 * M.μe + M.lamE) / M.ρ₀ * k ^ 2, 0, M.β * k / (M.ρ₀ * √M.ϰ)],
      ![0, M.μe / M.ρ₀ * k ^ 2, 0],
      ![M.β * k / (M.ρ₀ * √M.ϰ), 0, (M.α * k ^ 2 + M.ξ) / (M.ρ₀ * M.ϰ)]]) i j := by rfl

/-- Congruence identities `𝒯 = Î^{-1/2} T Î^{-1/2}`, `ℛ = Î^{-1/2} R Î^{-1/2}`, and
`𝒬 = Î^{-1/2} Q Î^{-1/2}` together with `Î^{-1/2} Î^{1/2} = 1`. -/
theorem voidMatrices_eq_conj (k : ℝ) :
    M.rawInertiaInvSqrt * M.rawInertiaSqrt = 1 ∧
      M.voidT k = M.rawInertiaInvSqrt * M.rawT k * M.rawInertiaInvSqrt ∧
      M.voidR k = M.rawInertiaInvSqrt * M.rawR k * M.rawInertiaInvSqrt ∧
      M.voidQ k = M.rawInertiaInvSqrt * M.rawQ k * M.rawInertiaInvSqrt := by
  have hρpos : 0 < √M.ρ₀ := Real.sqrt_pos.mpr M.hρ₀
  have hρϰpos : 0 < √(M.ρ₀ * M.ϰ) := Real.sqrt_pos.mpr (mul_pos M.hρ₀ M.hϰ)
  have hρinv : M.ρ₀⁻¹ = (√M.ρ₀)⁻¹ ^ 2 := by rw [inv_pow, Real.sq_sqrt M.hρ₀.le]
  have hϰinv : M.ϰ⁻¹ = (√M.ϰ)⁻¹ ^ 2 := by rw [inv_pow, Real.sq_sqrt M.hϰ.le]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_three, Matrix.mul_apply, inv_mul_cancel₀ hρpos.ne',
        inv_mul_cancel₀ hρϰpos.ne']
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_three, Matrix.mul_apply, Real.sqrt_mul M.hρ₀.le, div_eq_mul_inv,
        hρinv, hϰinv] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_three, Matrix.mul_apply, Real.sqrt_mul M.hρ₀.le, div_eq_mul_inv,
        hρinv] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_three, Matrix.mul_apply, Real.sqrt_mul M.hρ₀.le, div_eq_mul_inv,
        hρinv, hϰinv] <;> ring

/-- In-plane `3 × 3` bulk-wave acoustic matrix `Q₂(k)` for propagation direction `(m₁, m₂, 0)`. -/
def inPlaneQ2 (k m₁ m₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![(M.lamE + 2 * M.μe) * k ^ 2 * m₁ ^ 2 + M.μe * k ^ 2 * m₂ ^ 2,
        (M.lamE + M.μe) * k ^ 2 * m₁ * m₂, M.β * k * m₁],
      ![(M.lamE + M.μe) * k ^ 2 * m₁ * m₂,
        (M.lamE + 2 * M.μe) * k ^ 2 * m₂ ^ 2 + M.μe * k ^ 2 * m₁ ^ 2, M.β * k * m₂],
      ![M.β * k * m₁, M.β * k * m₂, M.α * k ^ 2 + M.ξ]]

theorem inPlaneQ2_def (k m₁ m₂ : ℝ) : M.inPlaneQ2 k m₁ m₂ = Matrix.of
    ![![(M.lamE + 2 * M.μe) * k ^ 2 * m₁ ^ 2 + M.μe * k ^ 2 * m₂ ^ 2,
        (M.lamE + M.μe) * k ^ 2 * m₁ * m₂, M.β * k * m₁],
      ![(M.lamE + M.μe) * k ^ 2 * m₁ * m₂,
        (M.lamE + 2 * M.μe) * k ^ 2 * m₂ ^ 2 + M.μe * k ^ 2 * m₁ ^ 2, M.β * k * m₂],
      ![M.β * k * m₁, M.β * k * m₂, M.α * k ^ 2 + M.ξ]] := by rfl

@[simp] theorem inPlaneQ2_apply (k m₁ m₂ : ℝ) (i j : Fin 3) : M.inPlaneQ2 k m₁ m₂ i j =
    (![![(M.lamE + 2 * M.μe) * k ^ 2 * m₁ ^ 2 + M.μe * k ^ 2 * m₂ ^ 2,
        (M.lamE + M.μe) * k ^ 2 * m₁ * m₂, M.β * k * m₁],
      ![(M.lamE + M.μe) * k ^ 2 * m₁ * m₂,
        (M.lamE + 2 * M.μe) * k ^ 2 * m₂ ^ 2 + M.μe * k ^ 2 * m₁ ^ 2, M.β * k * m₂],
      ![M.β * k * m₁, M.β * k * m₂, M.α * k ^ 2 + M.ξ]]) i j := by rfl

/-- Mass-normalized in-plane acoustic matrix `Q̃₂(k) = Î^{-1/2} Q₂(k) Î^{-1/2}`. -/
def inPlaneQ2Tilde (k m₁ m₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  M.rawInertiaInvSqrt * M.inPlaneQ2 k m₁ m₂ * M.rawInertiaInvSqrt
theorem inPlaneQ2Tilde_def (k m₁ m₂ : ℝ) :
    M.inPlaneQ2Tilde k m₁ m₂ = M.rawInertiaInvSqrt * M.inPlaneQ2 k m₁ m₂ * M.rawInertiaInvSqrt :=
  by rfl

/-- Rotated directional acoustic tensor `𝒬_θ = sin²θ 𝒯 + sinθ cosθ (ℛ + ℛᵀ) + cos²θ 𝒬`. -/
def directionalAcousticQ (k θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (Real.sin θ ^ 2) • M.voidT k + (Real.sin θ * Real.cos θ) • (M.voidR k + (M.voidR k)ᵀ) +
    (Real.cos θ ^ 2) • M.voidQ k
theorem directionalAcousticQ_def (k θ : ℝ) : M.directionalAcousticQ k θ =
    (Real.sin θ ^ 2) • M.voidT k + (Real.sin θ * Real.cos θ) • (M.voidR k + (M.voidR k)ᵀ) +
      (Real.cos θ ^ 2) • M.voidQ k := by rfl

/-- `directionalAcousticQ` equals `Matrix.strohFamilyQ (M.voidT k) (M.voidQ k) (M.voidR k)`. -/
theorem directionalAcousticQ_eq_strohFamilyQ (k θ : ℝ) :
    M.directionalAcousticQ k θ = Matrix.strohFamilyQ (M.voidT k) (M.voidQ k) (M.voidR k) θ := by
  rw [directionalAcousticQ_def, Matrix.strohFamilyQ_def]; abel

/-- Velocity-shifted directional acoustic tensor `Q̃_θ = 𝒬_θ - k² v² cos²θ • 1`. -/
def subsonicAcousticQ (k θ v : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  M.directionalAcousticQ k θ - (k ^ 2 * v ^ 2 * Real.cos θ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
theorem subsonicAcousticQ_def (k θ v : ℝ) : M.subsonicAcousticQ k θ v =
    M.directionalAcousticQ k θ -
      (k ^ 2 * v ^ 2 * Real.cos θ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rfl

/-- Squared shear wave speed `v_t² = μ_e / ρ₀`. -/
def shearSpeedSq : ℝ := M.μe / M.ρ₀
theorem shearSpeedSq_def : M.shearSpeedSq = M.μe / M.ρ₀ := by rfl
/-- Shear wave speed `v_t = √(μ_e / ρ₀)`. -/
def shearSpeed : ℝ := √M.shearSpeedSq
theorem shearSpeed_def : M.shearSpeed = √M.shearSpeedSq := by rfl
/-- Squared uncoupled longitudinal speed `v_s² = (2 μ_e + λ_e) / ρ₀`. -/
def longitudinalSpeedSq : ℝ := (2 * M.μe + M.lamE) / M.ρ₀
theorem longitudinalSpeedSq_def : M.longitudinalSpeedSq = (2 * M.μe + M.lamE) / M.ρ₀ := by rfl
/-- Uncoupled longitudinal speed `v_s = √((2 μ_e + λ_e) / ρ₀)`. -/
def longitudinalSpeed : ℝ := √M.longitudinalSpeedSq
theorem longitudinalSpeed_def : M.longitudinalSpeed = √M.longitudinalSpeedSq := by rfl

/-- Squared slower coupled longitudinal-void phase speed `v_m²(k)` at wave number `k`. -/
def coupledVoidSpeedSq (k : ℝ) : ℝ :=
  ((M.ξ + k ^ 2 * (M.lamE + 2 * M.μe) * M.ϰ + k ^ 2 * M.α) -
      √((M.ξ + k ^ 2 * (M.lamE + 2 * M.μe) * M.ϰ + k ^ 2 * M.α) ^ 2 - 4 * k ^ 2 * M.ϰ *
        (M.ξ * (M.lamE + 2 * M.μe) - M.β ^ 2 + k ^ 2 * M.α * (M.lamE + 2 * M.μe)))) /
    (2 * k ^ 2 * M.ρ₀ * M.ϰ)
theorem coupledVoidSpeedSq_def (k : ℝ) : M.coupledVoidSpeedSq k =
    ((M.ξ + k ^ 2 * (M.lamE + 2 * M.μe) * M.ϰ + k ^ 2 * M.α) -
        √((M.ξ + k ^ 2 * (M.lamE + 2 * M.μe) * M.ϰ + k ^ 2 * M.α) ^ 2 - 4 * k ^ 2 * M.ϰ *
          (M.ξ * (M.lamE + 2 * M.μe) - M.β ^ 2 + k ^ 2 * M.α * (M.lamE + 2 * M.μe)))) /
      (2 * k ^ 2 * M.ρ₀ * M.ϰ) := by rfl

/-- Coupled longitudinal-void phase speed `v_m(k) = √(v_m²(k))`. -/
def coupledVoidSpeed (k : ℝ) : ℝ := √(M.coupledVoidSpeedSq k)
theorem coupledVoidSpeed_def (k : ℝ) : M.coupledVoidSpeed k = √(M.coupledVoidSpeedSq k) := by rfl
/-- Limiting subsonic surface-wave speed `v̂(k) = min(v_t, v_m(k))`. -/
def limitingSpeed (k : ℝ) : ℝ := min M.shearSpeed (M.coupledVoidSpeed k)
theorem limitingSpeed_def (k : ℝ) : M.limitingSpeed k = min M.shearSpeed (M.coupledVoidSpeed k) :=
  by rfl

/-- Fu–Mielke complex `3 × 3` surface impedance matrix `ℳ_v` at wave number `k` and speed `v`. -/
def voidImpedanceMatrix (k v : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.surfaceImpedanceMatrix (M.voidT k) (M.voidQ k - (k ^ 2 * v ^ 2) • 1) (M.voidR k)
theorem voidImpedanceMatrix_def (k v : ℝ) : M.voidImpedanceMatrix k v =
    Matrix.surfaceImpedanceMatrix (M.voidT k) (M.voidQ k - (k ^ 2 * v ^ 2) • 1) (M.voidR k) :=
  by rfl

/-- Fu–Mielke complex `3 × 3` surface decay matrix `ℰ_v = 𝒯⁻¹(ℳ_v + i ℛᵀ)`. -/
def voidDecayMatrix (k v : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.surfaceDecayMatrix (M.voidT k) (M.voidQ k - (k ^ 2 * v ^ 2) • 1) (M.voidR k)
theorem voidDecayMatrix_def (k v : ℝ) : M.voidDecayMatrix k v =
    Matrix.surfaceDecayMatrix (M.voidT k) (M.voidQ k - (k ^ 2 * v ^ 2) • 1) (M.voidR k) := by rfl

end MicroVoidsMedium

/-- Equivalence between Cowin–Nunziato energy positivity and dislocation-form positivity. -/
theorem RelaxedMicromorphicMedium.toMicroVoids_hasPositiveEnergy_iff
    (R : RelaxedMicromorphicMedium) :
    R.toMicroVoids.HasPositiveEnergy ↔ R.HasDislocationPositivity := by
  rw [MicroVoidsMedium.hasPositiveEnergy_iff, hasDislocationPositivity_iff]
  simp only [toMicroVoids_lamE, toMicroVoids_μe, toMicroVoids_ξ, toMicroVoids_α, toMicroVoids_β]
  constructor
  · rintro ⟨hK, hμ, _, hα, hdet⟩
    have ha₂ : 0 < R.a₂ := (R.toMicroVoids_α_pos_iff hμ).mp hα
    have hK' : 0 < 2 * R.μe + 3 * R.lamE := by linarith
    have hprod : 0 < 3 * (2 * R.μe + 3 * R.lamE) * (2 * R.μmicro + 3 * R.lamMicro) := by nlinarith
    exact ⟨hμ, hK', by nlinarith, ha₂⟩
  · rintro ⟨hμ, hK, hKm, ha₂⟩
    exact ⟨by linarith, hμ, by linarith, (R.toMicroVoids_α_pos_iff hμ).mpr ha₂, by nlinarith⟩

/-! ### Section 8: Structural Steel S235 Benchmark Material -/

/-- Relaxed micromorphic parameterization of structural steel S235 (`ρ₀ = 7850`, `μ_e = 3150 / 13`,
`λ_e = 2100 / 13`, `ϰ = 3 / 2`, `α = 10`). -/
def structuralSteelS235Relaxed : RelaxedMicromorphicMedium :=
  { ρ₀ := 7850, η := 1 / 2, τc := 1, Lc := 1, μe := 3150 / 13, lamE := 2100 / 13,
    μmicro := 3150 / 13, lamMicro := 2100 / 13, a₁ := 1, a₂ := 65 / 3150, a₃ := 1,
    hρ₀ := by norm_num, hη := by norm_num, hτc := by norm_num, hLc := by norm_num }

/-- Cowin–Nunziato micro-voids parameterization of structural steel S235. -/
def structuralSteelS235 : MicroVoidsMedium := structuralSteelS235Relaxed.toMicroVoids
theorem structuralSteelS235_def :
    structuralSteelS235 = structuralSteelS235Relaxed.toMicroVoids := by rfl

/-- Structural steel S235 has positive-definite Cowin–Nunziato internal energy. -/
theorem structuralSteelS235_hasPositiveEnergy : structuralSteelS235.HasPositiveEnergy := by
  rw [structuralSteelS235_def, RelaxedMicromorphicMedium.toMicroVoids_hasPositiveEnergy_iff,
    RelaxedMicromorphicMedium.hasDislocationPositivity_iff]
  norm_num [structuralSteelS235Relaxed]

/-- Structural steel S235 satisfies strict wave admissibility and violates the auxiliary
Chiriţă–Ghiba inequality `v_t² ≤ α / (ρ₀ ϰ)`. -/
theorem structuralSteelS235_isWaveAdmissible :
    structuralSteelS235.IsWaveAdmissible ∧
      structuralSteelS235.shearSpeedSq ≤
        structuralSteelS235.longitudinalSpeedSq -
          structuralSteelS235.β ^ 2 / (structuralSteelS235.ρ₀ * structuralSteelS235.ξ) ∧
      ¬ (structuralSteelS235.shearSpeedSq ≤
          structuralSteelS235.α / (structuralSteelS235.ρ₀ * structuralSteelS235.ϰ)) := by
  refine ⟨structuralSteelS235_hasPositiveEnergy.isWaveAdmissible, ?_, ?_⟩ <;>
    norm_num [structuralSteelS235_def, structuralSteelS235Relaxed,
      MicroVoidsMedium.shearSpeedSq_def, MicroVoidsMedium.longitudinalSpeedSq_def]

end Papers.arxiv_2309_16147

end
