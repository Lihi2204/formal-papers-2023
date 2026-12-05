module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kieran Ricardo, David Lee, Kenneth Duru,
   "Entropy and energy conservation for thermal atmospheric dynamics using mixed compatible
   finite elements", arXiv:2305.12343, https://arxiv.org/abs/2305.12343v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Count

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Continuous Thermal Shallow Water Equations

This module formalizes the continuous thermal shallow water (TSW) equations and their
skew-symmetric Hamiltonian and entropy-conserving formulations under standard Lean axioms.

## Main declarations

- `perpCross2D`, `inner_perpCross2D_self`, `inner_perpCross2D_skew`: the two-dimensional
  perpendicular product `q × F` and its orthogonality and skew-symmetry properties.
- `TSWFields`, `TSWFluxFields`, `TSWVariationalDerivs`, `TSWMixedFields`, `TSWCoupledEvolution`:
  prognostic field and variational-derivative carriers on a measure space `(Ω, μ)`.
- `SatisfiesMaterialTSW`, `SatisfiesFluxBuoyancyAdvection`, `fluxBuoyancyAdvection_of_material`:
  the continuous TSW equations in material and flux forms and their equivalence.
- `tswMaterialEnergy`, `tswMaterialEnergyGrad`, `tswMaterialOp`, `tswMaterialOp_skew`,
  `materialTSW_iff_skewForm`: the material Hamiltonian, its variational derivatives, and the
  skew-symmetric material operator.
- `tswFluxEnergy`, `tswFluxEnergyGrad`, `tswFluxOp`, `tswFluxOp_skew`, `fluxTSW_iff_skewForm`:
  the flux Hamiltonian, its variational derivatives, and the skew-symmetric flux operator.
- `hasDerivAt_tswMaterialEnergy_zero`, `hasDerivAt_tswFluxEnergy_zero`: rigorous time-derivative
  energy conservation via `HasDerivAt` and dominated differentiation under the integral sign.
- `tswMass`, `tswVorticity`, `tswBuoyancy`, `tswMaterialEntropy`, `tswFluxEntropy`,
  `materialEntropyTendency_zero`, `fluxEntropyTendency_zero`: continuous invariants and
  chain-rule-dependent entropy conservation in material and flux forms.
- `SatisfiesMixedTSW`, `mixedTSW_entropy_conservation_chainRuleFree`,
  `mixedTSW_average_energy_conservation`: the mixed material-flux formulation and chain-rule-free
  entropy conservation.
- `tswCoupledOp`, `SatisfiesCoupledTSW`, `tswCoupledOp_skew`, `coupledTSW_energy_conservation`,
  `coupledTSW_entropy_conservation`: the coupled flux-form system, skew-symmetry, and
  chain-rule-free entropy conservation via integration by parts alone.

## Source correspondence

Formalizes Section 1.1 (`\label{sec::tsw_cont}`, lines 98–415, Eqs. (1)–(15)) of
`ThermalAtmos.tex` (`arXiv:2305.12343`), corresponding to
`\label{eq::tsw_cont}`, and `\label{eq::tsw_coupled}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_12343

open MeasureTheory
open scoped InnerProductSpace

noncomputable section

section PerpendicularProduct

/-- Two-dimensional perpendicular product `q × F = [-q F₁, q F₀]ᵀ` for scalar vorticity `q`
and planar vector field `F`. -/
def perpCross2D (q : ℝ) (F : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-q * F 1, q * F 0]

@[simp]
theorem perpCross2D_apply_zero (q : ℝ) (F : EuclideanSpace ℝ (Fin 2)) :
    perpCross2D q F 0 = -q * F 1 := by
  unfold perpCross2D
  rfl

@[simp]
theorem perpCross2D_apply_one (q : ℝ) (F : EuclideanSpace ℝ (Fin 2)) :
    perpCross2D q F 1 = q * F 0 := by
  unfold perpCross2D
  rfl

/-- Orthogonality `⟪F, q × F⟫ = 0` of a planar vector field to its perpendicular product. -/
theorem inner_perpCross2D_self (q : ℝ) (F : EuclideanSpace ℝ (Fin 2)) :
    ⟪F, perpCross2D q F⟫_ℝ = 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    perpCross2D_apply_zero, perpCross2D_apply_one]
  ring

/-- Skew-symmetry `⟪F, q × G⟫ = -⟪G, q × F⟫` of the two-dimensional perpendicular product. -/
theorem inner_perpCross2D_skew (q : ℝ) (F G : EuclideanSpace ℝ (Fin 2)) :
    ⟪F, perpCross2D q G⟫_ℝ = -⟪G, perpCross2D q F⟫_ℝ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    perpCross2D_apply_zero, perpCross2D_apply_one]
  ring

end PerpendicularProduct

section PrognosticCarriers

/-- Prognostic variables `(u, h, b)` for the material thermal shallow water equations. -/
structure TSWFields (Ω : Type*) where
  /-- Horizontal velocity field. -/
  u : Ω → EuclideanSpace ℝ (Fin 2)
  /-- Fluid depth field. -/
  h : Ω → ℝ
  /-- Scalar buoyancy field. -/
  b : Ω → ℝ

/-- Prognostic variables `(u, h, B)` for the flux thermal shallow water equations, where
`B = h * b` is the density-weighted buoyancy. -/
structure TSWFluxFields (Ω : Type*) where
  /-- Horizontal velocity field. -/
  u : Ω → EuclideanSpace ℝ (Fin 2)
  /-- Fluid depth field. -/
  h : Ω → ℝ
  /-- Density-weighted buoyancy field `B = h * b`. -/
  B : Ω → ℝ

/-- Triple of variational derivatives `(δℱ/δu, δℱ/δh, δℱ/δa)` for `a ∈ {b, B}`. -/
structure TSWVariationalDerivs (Ω : Type*) where
  /-- Functional derivative with respect to velocity `u`. -/
  δu : Ω → EuclideanSpace ℝ (Fin 2)
  /-- Functional derivative with respect to fluid depth `h`. -/
  δh : Ω → ℝ
  /-- Functional derivative with respect to thermodynamic variable `a ∈ {b, B}`. -/
  δa : Ω → ℝ

/-- Joint prognostic variables `(u, h, B, b)` for the mixed material-flux TSW formulation. -/
structure TSWMixedFields (Ω : Type*) where
  /-- Horizontal velocity field. -/
  u : Ω → EuclideanSpace ℝ (Fin 2)
  /-- Fluid depth field. -/
  h : Ω → ℝ
  /-- Density-weighted buoyancy field `B`. -/
  B : Ω → ℝ
  /-- Material buoyancy field `b`. -/
  b : Ω → ℝ

/-- Time tendencies `(∂ₜu, ∂ₜh, ∂ₜB)` for the coupled flux-form TSW formulation. -/
structure TSWCoupledEvolution (Ω : Type*) where
  /-- Time derivative of velocity `∂ₜu`. -/
  dtu : Ω → EuclideanSpace ℝ (Fin 2)
  /-- Time derivative of fluid depth `∂ₜh`. -/
  dth : Ω → ℝ
  /-- Time derivative of density-weighted buoyancy `∂ₜB`. -/
  dtB : Ω → ℝ

end PrognosticCarriers

section EquationsOfMotion

variable {Ω : Type*}

/-- Mass flux `F = h • u`. -/
def massFlux (h : Ω → ℝ) (u : Ω → EuclideanSpace ℝ (Fin 2)) (x : Ω) :
    EuclideanSpace ℝ (Fin 2) :=
  h x • u x

@[simp]
theorem massFlux_apply (h : Ω → ℝ) (u : Ω → EuclideanSpace ℝ (Fin 2)) (x : Ω) :
    massFlux h u x = h x • u x := by
  unfold massFlux
  rfl

/-- Potential vorticity `q = (∇ × u + f) / h`. -/
def potentialVorticity (curl : (Ω → EuclideanSpace ℝ (Fin 2)) → (Ω → ℝ))
    (u : Ω → EuclideanSpace ℝ (Fin 2)) (f h : Ω → ℝ) (x : Ω) : ℝ :=
  (curl u x + f x) / h x

@[simp]
theorem potentialVorticity_apply (curl : (Ω → EuclideanSpace ℝ (Fin 2)) → (Ω → ℝ))
    (u : Ω → EuclideanSpace ℝ (Fin 2)) (f h : Ω → ℝ) (x : Ω) :
    potentialVorticity curl u f h x = (curl u x + f x) / h x := by
  unfold potentialVorticity
  rfl

/-- Pointwise satisfaction of the continuous material thermal shallow water equations
(Eqs. 1a–1c) for state `s` and time tendencies `dt`. -/
def SatisfiesMaterialTSW (grad : (Ω → ℝ) → (Ω → EuclideanSpace ℝ (Fin 2)))
    (div : (Ω → EuclideanSpace ℝ (Fin 2)) → (Ω → ℝ))
    (q : Ω → ℝ) (s dt : TSWFields Ω) : Prop :=
  ∀ x,
    dt.u x + perpCross2D (q x) (massFlux s.h s.u x) +
        grad (fun y ↦ (1 / 2) * ⟪s.u y, s.u y⟫_ℝ + s.h y * s.b y) x -
        ((1 / 2) * s.h x) • grad s.b x = 0 ∧
      dt.h x + div (massFlux s.h s.u) x = 0 ∧
      dt.b x + (1 / s.h x) * ⟪grad s.b x, massFlux s.h s.u x⟫_ℝ = 0

/-- Pointwise satisfaction of the flux-form buoyancy transport equation
`∂ₜB + ∇·(b F) = 0` (Eq. 2). -/
def SatisfiesFluxBuoyancyAdvection (div : (Ω → EuclideanSpace ℝ (Fin 2)) → (Ω → ℝ))
    (s : TSWFields Ω) (dtB : Ω → ℝ) : Prop :=
  ∀ x, dtB x + div (fun y ↦ s.b y • massFlux s.h s.u y) x = 0

/-- Combining the continuity equation (1b) and material buoyancy advection (1c) yields the
flux-form transport equation (2) for `B = h b` when `h ≠ 0`. -/
theorem fluxBuoyancyAdvection_of_material
    (grad : (Ω → ℝ) → (Ω → EuclideanSpace ℝ (Fin 2)))
    (div : (Ω → EuclideanSpace ℝ (Fin 2)) → (Ω → ℝ))
    (q : Ω → ℝ) (s dt : TSWFields Ω) (dtB : Ω → ℝ)
    (hsat : SatisfiesMaterialTSW grad div q s dt)
    (hh : ∀ x, s.h x ≠ 0)
    (hdtB : ∀ x, dtB x = s.b x * dt.h x + s.h x * dt.b x)
    (hdiv : ∀ x, div (fun y ↦ s.b y • massFlux s.h s.u y) x =
      s.b x * div (massFlux s.h s.u) x + ⟪grad s.b x, massFlux s.h s.u x⟫_ℝ) :
    SatisfiesFluxBuoyancyAdvection div s dtB := by
  intro x
  obtain ⟨_, hh_eq, hb_eq⟩ := hsat x
  have h1 : dt.h x = -div (massFlux s.h s.u) x := eq_neg_of_add_eq_zero_left hh_eq
  have h2 : dt.b x = -((1 / s.h x) * ⟪grad s.b x, massFlux s.h s.u x⟫_ℝ) :=
    eq_neg_of_add_eq_zero_left hb_eq
  rw [hdtB x, hdiv x, h1, h2]
  have hx : s.h x ≠ 0 := hh x
  field_simp [hx]
  ring

end EquationsOfMotion

section MaterialHamiltonian

variable {Ω : Type*}

/-- Global material Hamiltonian energy `ℋ_m^{tsw}(u, h, b) = ∫ (½ h ⟪u, u⟫ + ½ h² b) dμ`
(Eq. 3). -/
def tswMaterialEnergy [MeasurableSpace Ω] (μ : Measure Ω)
    (u : Ω → EuclideanSpace ℝ (Fin 2)) (h b : Ω → ℝ) : ℝ :=
  ∫ x, ((1 / 2) * h x * ⟪u x, u x⟫_ℝ + (1 / 2) * h x ^ 2 * b x) ∂μ

/-- Material Bernoulli potential `Φᵐ = ½ ⟪u, u⟫ + h b` (Eq. 4). -/
def tswMaterialBernoulli (u : Ω → EuclideanSpace ℝ (Fin 2)) (h b : Ω → ℝ) (x : Ω) : ℝ :=
  (1 / 2) * ⟪u x, u x⟫_ℝ + h x * b x

/-- Material thermal potential `Tᵐ = ½ h²` (Eq. 4). -/
def tswMaterialThermalPotential (h : Ω → ℝ) (x : Ω) : ℝ :=
  (1 / 2) * h x ^ 2

/-- Variational derivative vector `∇ℋ_m^{tsw} = [F, Φᵐ, Tᵐ]ᵀ` (Eq. 4). -/
def tswMaterialEnergyGrad (u : Ω → EuclideanSpace ℝ (Fin 2)) (h b : Ω → ℝ) :
    TSWVariationalDerivs Ω where
  δu := massFlux h u
  δh := tswMaterialBernoulli u h b
  δa := tswMaterialThermalPotential h

/-- Skew-symmetric continuous material Hamiltonian operator `J_m^{tsw}` (Eq. 5). -/
def tswMaterialOp (grad : (Ω → ℝ) → (Ω → EuclideanSpace ℝ (Fin 2)))
    (div : (Ω → EuclideanSpace ℝ (Fin 2)) → (Ω → ℝ))
    (q h b : Ω → ℝ) (V : TSWVariationalDerivs Ω) : TSWVariationalDerivs Ω where
  δu x := perpCross2D (q x) (V.δu x) + grad V.δh x - (V.δa x / h x) • grad b x
  δh x := div V.δu x
  δa x := (1 / h x) * ⟪grad b x, V.δu x⟫_ℝ

/-- Equivalence between the material TSW equations (1a)–(1c) and the skew-symmetric
Hamiltonian form `∂ₜ(u, h, b) = -J_m^{tsw}(∇ℋ_m^{tsw})` (Eq. 5) for `h ≠ 0`. -/
theorem materialTSW_iff_skewForm
    (grad : (Ω → ℝ) → (Ω → EuclideanSpace ℝ (Fin 2)))
    (div : (Ω → EuclideanSpace ℝ (Fin 2)) → (Ω → ℝ))
    (q : Ω → ℝ) (s dt : TSWFields Ω) (hh : ∀ x, s.h x ≠ 0) :
    SatisfiesMaterialTSW grad div q s dt ↔
      ∀ x,
        dt.u x = -(tswMaterialOp grad div q s.h s.b
          (tswMaterialEnergyGrad s.u s.h s.b)).δu x ∧
        dt.h x = -(tswMaterialOp grad div q s.h s.b
          (tswMaterialEnergyGrad s.u s.h s.b)).δh x ∧
        dt.b x = -(tswMaterialOp grad div q s.h s.b
          (tswMaterialEnergyGrad s.u s.h s.b)).δa x := by
  refine ⟨fun hsat x ↦ ?_, fun hskew x ↦ ?_⟩
  · obtain ⟨hu, hh_eq, hb⟩ := hsat x
    have hx : s.h x ≠ 0 := hh x
    have hcoeff : tswMaterialThermalPotential s.h x / s.h x = (1 / 2) * s.h x := by
      simp only [tswMaterialThermalPotential]
      field_simp [hx]
    have hber : tswMaterialBernoulli s.u s.h s.b =
        fun y ↦ (1 / 2) * ⟪s.u y, s.u y⟫_ℝ + s.h y * s.b y := rfl
    refine ⟨?_, eq_neg_of_add_eq_zero_left hh_eq, eq_neg_of_add_eq_zero_left hb⟩
    simp only [tswMaterialOp, tswMaterialEnergyGrad, hber, hcoeff]
    apply eq_neg_of_add_eq_zero_left
    rw [← hu]
    abel
  · obtain ⟨hu, hh_eq, hb⟩ := hskew x
    have hx : s.h x ≠ 0 := hh x
    have hcoeff : tswMaterialThermalPotential s.h x / s.h x = (1 / 2) * s.h x := by
      simp only [tswMaterialThermalPotential]
      field_simp [hx]
    have hber : tswMaterialBernoulli s.u s.h s.b =
        fun y ↦ (1 / 2) * ⟪s.u y, s.u y⟫_ℝ + s.h y * s.b y := rfl
    simp only [tswMaterialOp, tswMaterialEnergyGrad, hber, hcoeff] at hu hh_eq hb
    refine ⟨?_, add_eq_zero_iff_eq_neg.mpr hh_eq, add_eq_zero_iff_eq_neg.mpr hb⟩
    rw [hu]
    abel

/-- Spatial `L²(μ)` pairing `∫ (⟪V.δu, W.δu⟫ + V.δh W.δh + V.δa W.δa) dμ` of two variational
derivative triples. -/
def variationalPairing [MeasurableSpace Ω] (μ : Measure Ω)
    (V W : TSWVariationalDerivs Ω) : ℝ :=
  ∫ x, (⟪V.δu x, W.δu x⟫_ℝ + V.δh x * W.δh x + V.δa x * W.δa x) ∂μ

/-- Skew-symmetry `⟨V, J_m^{tsw} W⟩ = -⟨W, J_m^{tsw} V⟩` of the material operator under
periodic or zero-boundary integration by parts. -/
theorem tswMaterialOp_skew [MeasurableSpace Ω] (μ : Measure Ω)
    (grad : (Ω → ℝ) → (Ω → EuclideanSpace ℝ (Fin 2)))
    (div : (Ω → EuclideanSpace ℝ (Fin 2)) → (Ω → ℝ))
    (q h b : Ω → ℝ) (V W : TSWVariationalDerivs Ω)
    (h_ibp_VW : ∫ x, (⟪V.δu x, grad W.δh x⟫_ℝ + W.δh x * div V.δu x) ∂μ = 0)
    (h_ibp_WV : ∫ x, (⟪W.δu x, grad V.δh x⟫_ℝ + V.δh x * div W.δu x) ∂μ = 0)
    (h_int_ibp₁ : Integrable (fun x ↦ ⟪V.δu x, grad W.δh x⟫_ℝ + W.δh x * div V.δu x) μ)
    (h_int_ibp₂ : Integrable (fun x ↦ ⟪W.δu x, grad V.δh x⟫_ℝ + V.δh x * div W.δu x) μ)
    (h_int₁ : Integrable
      (fun x ↦ ⟪V.δu x, (tswMaterialOp grad div q h b W).δu x⟫_ℝ +
        V.δh x * (tswMaterialOp grad div q h b W).δh x +
        V.δa x * (tswMaterialOp grad div q h b W).δa x) μ)
    (h_int₂ : Integrable
      (fun x ↦ ⟪W.δu x, (tswMaterialOp grad div q h b V).δu x⟫_ℝ +
        W.δh x * (tswMaterialOp grad div q h b V).δh x +
        W.δa x * (tswMaterialOp grad div q h b V).δa x) μ) :
    variationalPairing μ V (tswMaterialOp grad div q h b W) =
      -variationalPairing μ W (tswMaterialOp grad div q h b V) := by
  rw [← sub_eq_zero, sub_neg_eq_add]
  unfold variationalPairing
  rw [← integral_add h_int₁ h_int₂]
  have hpoint : ∀ x,
      (⟪V.δu x, (tswMaterialOp grad div q h b W).δu x⟫_ℝ +
        V.δh x * (tswMaterialOp grad div q h b W).δh x +
        V.δa x * (tswMaterialOp grad div q h b W).δa x) +
      (⟪W.δu x, (tswMaterialOp grad div q h b V).δu x⟫_ℝ +
        W.δh x * (tswMaterialOp grad div q h b V).δh x +
        W.δa x * (tswMaterialOp grad div q h b V).δa x) =
      (⟪V.δu x, grad W.δh x⟫_ℝ + W.δh x * div V.δu x) +
      (⟪W.δu x, grad V.δh x⟫_ℝ + V.δh x * div W.δu x) := by
    intro x
    simp only [tswMaterialOp, inner_sub_right, inner_add_right, inner_smul_right]
    rw [inner_perpCross2D_skew (q x) (V.δu x) (W.δu x),
      real_inner_comm (grad b x) (W.δu x), real_inner_comm (grad b x) (V.δu x)]
    ring
  simp_rw [hpoint]
  rw [integral_add h_int_ibp₁ h_int_ibp₂, h_ibp_VW, h_ibp_WV, add_zero]

/-- Self-annihilation `⟨V, J_m^{tsw} V⟩ = 0` of the skew-symmetric material operator. -/
theorem variationalPairing_tswMaterialOp_self [MeasurableSpace Ω] (μ : Measure Ω)
    (grad : (Ω → ℝ) → (Ω → EuclideanSpace ℝ (Fin 2)))
    (div : (Ω → EuclideanSpace ℝ (Fin 2)) → (Ω → ℝ))
    (q h b : Ω → ℝ) (V : TSWVariationalDerivs Ω)
    (h_ibp : ∫ x, (⟪V.δu x, grad V.δh x⟫_ℝ + V.δh x * div V.δu x) ∂μ = 0)
    (h_int_ibp : Integrable (fun x ↦ ⟪V.δu x, grad V.δh x⟫_ℝ + V.δh x * div V.δu x) μ)
    (h_int : Integrable
      (fun x ↦ ⟪V.δu x, (tswMaterialOp grad div q h b V).δu x⟫_ℝ +
        V.δh x * (tswMaterialOp grad div q h b V).δh x +
        V.δa x * (tswMaterialOp grad div q h b V).δa x) μ) :
    variationalPairing μ V (tswMaterialOp grad div q h b V) = 0 := by
  have hskew := tswMaterialOp_skew μ grad div q h b V V
    h_ibp h_ibp h_int_ibp h_int_ibp h_int h_int
  linarith

end MaterialHamiltonian

section FluxHamiltonian

variable {Ω : Type*}

/-- Global flux Hamiltonian energy `ℋ_f^{tsw}(u, h, B) = ∫ (½ h ⟪u, u⟫ + ½ h B) dμ`
(Eq. 6). -/
def tswFluxEnergy [MeasurableSpace Ω] (μ : Measure Ω)
    (u : Ω → EuclideanSpace ℝ (Fin 2)) (h B : Ω → ℝ) : ℝ :=
  ∫ x, ((1 / 2) * h x * ⟪u x, u x⟫_ℝ + (1 / 2) * h x * B x) ∂μ

/-- Equivalence `ℋ_f^{tsw}(u, h, h b) = ℋ_m^{tsw}(u, h, b)` between the flux and material
Hamiltonians when `B = h b`. -/
theorem tswFluxEnergy_eq_material [MeasurableSpace Ω] (μ : Measure Ω)
    (u : Ω → EuclideanSpace ℝ (Fin 2)) (h b : Ω → ℝ) :
    tswFluxEnergy μ u h (fun x ↦ h x * b x) = tswMaterialEnergy μ u h b := by
  unfold tswFluxEnergy tswMaterialEnergy
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  ring

/-- Flux Bernoulli potential `Φᶠ = ½ ⟪u, u⟫ + ½ B` (Eq. 7). -/
def tswFluxBernoulli (u : Ω → EuclideanSpace ℝ (Fin 2)) (B : Ω → ℝ) (x : Ω) : ℝ :=
  (1 / 2) * ⟪u x, u x⟫_ℝ + (1 / 2) * B x

/-- Flux thermal potential `Tᶠ = ½ h` (Eq. 7). -/
def tswFluxThermalPotential (h : Ω → ℝ) (x : Ω) : ℝ :=
  (1 / 2) * h x

/-- Variational derivative vector `∇ℋ_f^{tsw} = [F, Φᶠ, Tᶠ]ᵀ` (Eq. 7). -/
def tswFluxEnergyGrad (u : Ω → EuclideanSpace ℝ (Fin 2)) (h B : Ω → ℝ) :
    TSWVariationalDerivs Ω where
  δu := massFlux h u
  δh := tswFluxBernoulli u B
  δa := tswFluxThermalPotential h

/-- Skew-symmetric continuous flux Hamiltonian operator `J_f^{tsw}` (Eq. 8). -/
def tswFluxOp (grad : (Ω → ℝ) → (Ω → EuclideanSpace ℝ (Fin 2)))
    (div : (Ω → EuclideanSpace ℝ (Fin 2)) → (Ω → ℝ))
    (q h B : Ω → ℝ) (V : TSWVariationalDerivs Ω) : TSWVariationalDerivs Ω where
  δu x := perpCross2D (q x) (V.δu x) + grad V.δh x + (B x / h x) • grad V.δa x
  δh x := div V.δu x
  δa x := div (fun y ↦ (B y / h y) • V.δu y) x

/-- Equivalence between the flux skew-symmetric form `∂ₜ(u, h, B) = -J_f^{tsw}(∇ℋ_f^{tsw})`
(Eq. 8) and the continuous TSW system (1a), (1b), (2) when `B = h b` and `h ≠ 0`. -/
theorem fluxTSW_iff_skewForm
    (grad : (Ω → ℝ) → (Ω → EuclideanSpace ℝ (Fin 2)))
    (div : (Ω → EuclideanSpace ℝ (Fin 2)) → (Ω → ℝ))
    (q : Ω → ℝ) (s : TSWFields Ω) (dtu : Ω → EuclideanSpace ℝ (Fin 2))
    (dth dtB : Ω → ℝ) (hh : ∀ x, s.h x ≠ 0)
    (hgrad_hb : ∀ x,
      grad (fun y ↦ (1 / 2) * ⟪s.u y, s.u y⟫_ℝ + s.h y * s.b y) x =
        grad (tswFluxBernoulli s.u (fun y ↦ s.h y * s.b y)) x +
          s.b x • grad (tswFluxThermalPotential s.h) x +
          ((1 / 2) * s.h x) • grad s.b x) :
    (∀ x,
      dtu x + perpCross2D (q x) (massFlux s.h s.u x) +
          grad (fun y ↦ (1 / 2) * ⟪s.u y, s.u y⟫_ℝ + s.h y * s.b y) x -
          ((1 / 2) * s.h x) • grad s.b x = 0 ∧
        dth x + div (massFlux s.h s.u) x = 0 ∧
        dtB x + div (fun y ↦ s.b y • massFlux s.h s.u y) x = 0) ↔
      ∀ x,
        dtu x = -(tswFluxOp grad div q s.h (fun y ↦ s.h y * s.b y)
          (tswFluxEnergyGrad s.u s.h (fun y ↦ s.h y * s.b y))).δu x ∧
        dth x = -(tswFluxOp grad div q s.h (fun y ↦ s.h y * s.b y)
          (tswFluxEnergyGrad s.u s.h (fun y ↦ s.h y * s.b y))).δh x ∧
        dtB x = -(tswFluxOp grad div q s.h (fun y ↦ s.h y * s.b y)
          (tswFluxEnergyGrad s.u s.h (fun y ↦ s.h y * s.b y))).δa x := by
  have hratio : ∀ y, s.h y * s.b y / s.h y = s.b y := fun y ↦
    mul_div_cancel_left₀ (s.b y) (hh y)
  refine ⟨fun hsat x ↦ ?_, fun hskew x ↦ ?_⟩
  · obtain ⟨hu, hh_eq, hB_eq⟩ := hsat x
    refine ⟨?_, eq_neg_of_add_eq_zero_left hh_eq, ?_⟩
    · simp only [tswFluxOp, tswFluxEnergyGrad, hratio]
      rw [hgrad_hb x] at hu
      apply eq_neg_of_add_eq_zero_left
      rw [← hu]
      abel
    · simp only [tswFluxOp, tswFluxEnergyGrad, hratio]
      exact eq_neg_of_add_eq_zero_left hB_eq
  · obtain ⟨hu, hh_eq, hB_eq⟩ := hskew x
    simp only [tswFluxOp, tswFluxEnergyGrad, hratio] at hu hh_eq hB_eq
    refine ⟨?_, add_eq_zero_iff_eq_neg.mpr hh_eq, add_eq_zero_iff_eq_neg.mpr hB_eq⟩
    rw [hgrad_hb x, hu]
    abel

/-- Skew-symmetry `⟨V, J_f^{tsw} W⟩ = -⟨W, J_f^{tsw} V⟩` of the flux operator under periodic
or zero-boundary integration by parts. -/
theorem tswFluxOp_skew [MeasurableSpace Ω] (μ : Measure Ω)
    (grad : (Ω → ℝ) → (Ω → EuclideanSpace ℝ (Fin 2)))
    (div : (Ω → EuclideanSpace ℝ (Fin 2)) → (Ω → ℝ))
    (q h B : Ω → ℝ) (V W : TSWVariationalDerivs Ω)
    (h_ibp_h₁ : ∫ x, (⟪V.δu x, grad W.δh x⟫_ℝ + W.δh x * div V.δu x) ∂μ = 0)
    (h_ibp_h₂ : ∫ x, (⟪W.δu x, grad V.δh x⟫_ℝ + V.δh x * div W.δu x) ∂μ = 0)
    (h_ibp_a₁ : ∫ x, (⟪(B x / h x) • V.δu x, grad W.δa x⟫_ℝ +
      W.δa x * div (fun y ↦ (B y / h y) • V.δu y) x) ∂μ = 0)
    (h_ibp_a₂ : ∫ x, (⟪(B x / h x) • W.δu x, grad V.δa x⟫_ℝ +
      V.δa x * div (fun y ↦ (B y / h y) • W.δu y) x) ∂μ = 0)
    (h_int_h₁ : Integrable (fun x ↦ ⟪V.δu x, grad W.δh x⟫_ℝ + W.δh x * div V.δu x) μ)
    (h_int_h₂ : Integrable (fun x ↦ ⟪W.δu x, grad V.δh x⟫_ℝ + V.δh x * div W.δu x) μ)
    (h_int_a₁ : Integrable (fun x ↦ ⟪(B x / h x) • V.δu x, grad W.δa x⟫_ℝ +
      W.δa x * div (fun y ↦ (B y / h y) • V.δu y) x) μ)
    (h_int_a₂ : Integrable (fun x ↦ ⟪(B x / h x) • W.δu x, grad V.δa x⟫_ℝ +
      V.δa x * div (fun y ↦ (B y / h y) • W.δu y) x) μ)
    (h_int₁ : Integrable
      (fun x ↦ ⟪V.δu x, (tswFluxOp grad div q h B W).δu x⟫_ℝ +
        V.δh x * (tswFluxOp grad div q h B W).δh x +
        V.δa x * (tswFluxOp grad div q h B W).δa x) μ)
    (h_int₂ : Integrable
      (fun x ↦ ⟪W.δu x, (tswFluxOp grad div q h B V).δu x⟫_ℝ +
        W.δh x * (tswFluxOp grad div q h B V).δh x +
        W.δa x * (tswFluxOp grad div q h B V).δa x) μ) :
    variationalPairing μ V (tswFluxOp grad div q h B W) =
      -variationalPairing μ W (tswFluxOp grad div q h B V) := by
  rw [← sub_eq_zero, sub_neg_eq_add]
  unfold variationalPairing
  rw [← integral_add h_int₁ h_int₂]
  have hpoint : ∀ x,
      (⟪V.δu x, (tswFluxOp grad div q h B W).δu x⟫_ℝ +
        V.δh x * (tswFluxOp grad div q h B W).δh x +
        V.δa x * (tswFluxOp grad div q h B W).δa x) +
      (⟪W.δu x, (tswFluxOp grad div q h B V).δu x⟫_ℝ +
        W.δh x * (tswFluxOp grad div q h B V).δh x +
        W.δa x * (tswFluxOp grad div q h B V).δa x) =
      ((⟪V.δu x, grad W.δh x⟫_ℝ + W.δh x * div V.δu x) +
        (⟪W.δu x, grad V.δh x⟫_ℝ + V.δh x * div W.δu x)) +
      ((⟪(B x / h x) • V.δu x, grad W.δa x⟫_ℝ +
          W.δa x * div (fun y ↦ (B y / h y) • V.δu y) x) +
        (⟪(B x / h x) • W.δu x, grad V.δa x⟫_ℝ +
          V.δa x * div (fun y ↦ (B y / h y) • W.δu y) x)) := by
    intro x
    simp only [tswFluxOp, inner_add_right, inner_smul_right, inner_smul_left,
      RCLike.conj_to_real]
    rw [inner_perpCross2D_skew (q x) (V.δu x) (W.δu x)]
    ring
  simp_rw [hpoint]
  have h_out := integral_add (h_int_h₁.add h_int_h₂) (h_int_a₁.add h_int_a₂)
  dsimp only [Pi.add_apply] at h_out
  rw [h_out, integral_add h_int_h₁ h_int_h₂, integral_add h_int_a₁ h_int_a₂,
    h_ibp_h₁, h_ibp_h₂, h_ibp_a₁, h_ibp_a₂]
  ring

/-- Self-annihilation `⟨V, J_f^{tsw} V⟩ = 0` of the skew-symmetric flux operator. -/
theorem variationalPairing_tswFluxOp_self [MeasurableSpace Ω] (μ : Measure Ω)
    (grad : (Ω → ℝ) → (Ω → EuclideanSpace ℝ (Fin 2)))
    (div : (Ω → EuclideanSpace ℝ (Fin 2)) → (Ω → ℝ))
    (q h B : Ω → ℝ) (V : TSWVariationalDerivs Ω)
    (h_ibp_h : ∫ x, (⟪V.δu x, grad V.δh x⟫_ℝ + V.δh x * div V.δu x) ∂μ = 0)
    (h_ibp_a : ∫ x, (⟪(B x / h x) • V.δu x, grad V.δa x⟫_ℝ +
      V.δa x * div (fun y ↦ (B y / h y) • V.δu y) x) ∂μ = 0)
    (h_int_h : Integrable (fun x ↦ ⟪V.δu x, grad V.δh x⟫_ℝ + V.δh x * div V.δu x) μ)
    (h_int_a : Integrable (fun x ↦ ⟪(B x / h x) • V.δu x, grad V.δa x⟫_ℝ +
      V.δa x * div (fun y ↦ (B y / h y) • V.δu y) x) μ)
    (h_int : Integrable
      (fun x ↦ ⟪V.δu x, (tswFluxOp grad div q h B V).δu x⟫_ℝ +
        V.δh x * (tswFluxOp grad div q h B V).δh x +
        V.δa x * (tswFluxOp grad div q h B V).δa x) μ) :
    variationalPairing μ V (tswFluxOp grad div q h B V) = 0 := by
  have hskew := tswFluxOp_skew μ grad div q h B V V
    h_ibp_h h_ibp_h h_ibp_a h_ibp_a h_int_h h_int_h h_int_a h_int_a h_int h_int
  linarith

end FluxHamiltonian

section EnergyConservation

variable {Ω : Type*}

/-- Pointwise time-derivative chain rule for the material Hamiltonian density
`½ h ⟪u, u⟫ + ½ h² b` (Eq. 9 integrand for `a = b`). -/
theorem hasDerivAt_tswMaterialEnergyDensity
    {u : ℝ → EuclideanSpace ℝ (Fin 2)} {h b : ℝ → ℝ}
    {du : EuclideanSpace ℝ (Fin 2)} {dh db t : ℝ}
    (hu : HasDerivAt u du t) (hh : HasDerivAt h dh t) (hb : HasDerivAt b db t) :
    HasDerivAt (fun s ↦ (1 / 2) * h s * ⟪u s, u s⟫_ℝ + (1 / 2) * h s ^ 2 * b s)
      (⟪h t • u t, du⟫_ℝ + ((1 / 2) * ⟪u t, u t⟫_ℝ + h t * b t) * dh +
        ((1 / 2) * h t ^ 2) * db) t := by
  have h_uu : HasDerivAt (fun s ↦ ⟪u s, u s⟫_ℝ) (⟪u t, du⟫_ℝ + ⟪du, u t⟫_ℝ) t :=
    hu.inner ℝ hu
  have h_kin : HasDerivAt (fun s ↦ (1 / 2) * h s * ⟪u s, u s⟫_ℝ)
      (((1 / 2) * dh) * ⟪u t, u t⟫_ℝ + (1 / 2) * h t * (⟪u t, du⟫_ℝ + ⟪du, u t⟫_ℝ)) t :=
    (hh.const_mul (1 / 2)).mul h_uu
  have h_h2 : HasDerivAt (fun s ↦ h s ^ 2) ((2 : ℝ) * h t ^ (2 - 1) * dh) t := hh.pow 2
  have h_pot : HasDerivAt (fun s ↦ (1 / 2) * h s ^ 2 * b s)
      (((1 / 2) * ((2 : ℝ) * h t ^ (2 - 1) * dh)) * b t + (1 / 2) * h t ^ 2 * db) t :=
    (h_h2.const_mul (1 / 2)).mul hb
  convert h_kin.add h_pot using 1
  rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm du (u t)]
  norm_num
  ring

/-- Pointwise time-derivative chain rule for the flux Hamiltonian density
`½ h ⟪u, u⟫ + ½ h B` (Eq. 9 integrand for `a = B`). -/
theorem hasDerivAt_tswFluxEnergyDensity
    {u : ℝ → EuclideanSpace ℝ (Fin 2)} {h B : ℝ → ℝ}
    {du : EuclideanSpace ℝ (Fin 2)} {dh dB t : ℝ}
    (hu : HasDerivAt u du t) (hh : HasDerivAt h dh t) (hB : HasDerivAt B dB t) :
    HasDerivAt (fun s ↦ (1 / 2) * h s * ⟪u s, u s⟫_ℝ + (1 / 2) * h s * B s)
      (⟪h t • u t, du⟫_ℝ + ((1 / 2) * ⟪u t, u t⟫_ℝ + (1 / 2) * B t) * dh +
        ((1 / 2) * h t) * dB) t := by
  have h_uu : HasDerivAt (fun s ↦ ⟪u s, u s⟫_ℝ) (⟪u t, du⟫_ℝ + ⟪du, u t⟫_ℝ) t :=
    hu.inner ℝ hu
  have h_kin : HasDerivAt (fun s ↦ (1 / 2) * h s * ⟪u s, u s⟫_ℝ)
      (((1 / 2) * dh) * ⟪u t, u t⟫_ℝ + (1 / 2) * h t * (⟪u t, du⟫_ℝ + ⟪du, u t⟫_ℝ)) t :=
    (hh.const_mul (1 / 2)).mul h_uu
  have h_pot : HasDerivAt (fun s ↦ (1 / 2) * h s * B s)
      (((1 / 2) * dh) * B t + (1 / 2) * h t * dB) t :=
    (hh.const_mul (1 / 2)).mul hB
  convert h_kin.add h_pot using 1
  rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm du (u t)]
  ring

/-- Global material Hamiltonian conservation `dℋ_m^{tsw}/dt = 0` (Eq. 9) via dominated
differentiation under the integral sign and skew-symmetry of `J_m^{tsw}`. -/
theorem hasDerivAt_tswMaterialEnergy_zero [MeasurableSpace Ω] (μ : Measure Ω)
    (grad : (Ω → ℝ) → (Ω → EuclideanSpace ℝ (Fin 2)))
    (div : (Ω → EuclideanSpace ℝ (Fin 2)) → (Ω → ℝ))
    (q : ℝ → Ω → ℝ)
    (u du : ℝ → Ω → EuclideanSpace ℝ (Fin 2))
    (h dh b db : ℝ → Ω → ℝ)
    {t₀ : ℝ} {s : Set ℝ} {bound : Ω → ℝ}
    (hs : s ∈ nhds t₀)
    (hE_meas : ∀ᶠ t in nhds t₀, AEStronglyMeasurable
      (fun x ↦ (1 / 2) * h t x * ⟪u t x, u t x⟫_ℝ + (1 / 2) * h t x ^ 2 * b t x) μ)
    (hE_int : Integrable
      (fun x ↦ (1 / 2) * h t₀ x * ⟪u t₀ x, u t₀ x⟫_ℝ + (1 / 2) * h t₀ x ^ 2 * b t₀ x) μ)
    (hE'_meas : AEStronglyMeasurable
      (fun x ↦ ⟪massFlux (h t₀) (u t₀) x, du t₀ x⟫_ℝ +
        tswMaterialBernoulli (u t₀) (h t₀) (b t₀) x * dh t₀ x +
        tswMaterialThermalPotential (h t₀) x * db t₀ x) μ)
    (h_bound : ∀ᵐ x ∂μ, ∀ t ∈ s,
      ‖⟪massFlux (h t) (u t) x, du t x⟫_ℝ +
        tswMaterialBernoulli (u t) (h t) (b t) x * dh t x +
        tswMaterialThermalPotential (h t) x * db t x‖ ≤ bound x)
    (bound_int : Integrable bound μ)
    (h_diff : ∀ᵐ x ∂μ, ∀ t ∈ s,
      HasDerivAt (fun τ ↦ u τ x) (du t x) t ∧
      HasDerivAt (fun τ ↦ h τ x) (dh t x) t ∧
      HasDerivAt (fun τ ↦ b τ x) (db t x) t)
    (h_sol : ∀ x,
      du t₀ x = -(tswMaterialOp grad div (q t₀) (h t₀) (b t₀)
        (tswMaterialEnergyGrad (u t₀) (h t₀) (b t₀))).δu x ∧
      dh t₀ x = -(tswMaterialOp grad div (q t₀) (h t₀) (b t₀)
        (tswMaterialEnergyGrad (u t₀) (h t₀) (b t₀))).δh x ∧
      db t₀ x = -(tswMaterialOp grad div (q t₀) (h t₀) (b t₀)
        (tswMaterialEnergyGrad (u t₀) (h t₀) (b t₀))).δa x)
    (h_ibp : ∫ x, (⟪(tswMaterialEnergyGrad (u t₀) (h t₀) (b t₀)).δu x,
        grad (tswMaterialEnergyGrad (u t₀) (h t₀) (b t₀)).δh x⟫_ℝ +
      (tswMaterialEnergyGrad (u t₀) (h t₀) (b t₀)).δh x *
        div (tswMaterialEnergyGrad (u t₀) (h t₀) (b t₀)).δu x) ∂μ = 0)
    (h_int_ibp : Integrable (fun x ↦
      ⟪(tswMaterialEnergyGrad (u t₀) (h t₀) (b t₀)).δu x,
        grad (tswMaterialEnergyGrad (u t₀) (h t₀) (b t₀)).δh x⟫_ℝ +
      (tswMaterialEnergyGrad (u t₀) (h t₀) (b t₀)).δh x *
        div (tswMaterialEnergyGrad (u t₀) (h t₀) (b t₀)).δu x) μ)
    (h_int_op : Integrable (fun x ↦
      ⟪(tswMaterialEnergyGrad (u t₀) (h t₀) (b t₀)).δu x,
        (tswMaterialOp grad div (q t₀) (h t₀) (b t₀)
          (tswMaterialEnergyGrad (u t₀) (h t₀) (b t₀))).δu x⟫_ℝ +
      (tswMaterialEnergyGrad (u t₀) (h t₀) (b t₀)).δh x *
        (tswMaterialOp grad div (q t₀) (h t₀) (b t₀)
          (tswMaterialEnergyGrad (u t₀) (h t₀) (b t₀))).δh x +
      (tswMaterialEnergyGrad (u t₀) (h t₀) (b t₀)).δa x *
        (tswMaterialOp grad div (q t₀) (h t₀) (b t₀)
          (tswMaterialEnergyGrad (u t₀) (h t₀) (b t₀))).δa x) μ) :
    HasDerivAt (fun t ↦ tswMaterialEnergy μ (u t) (h t) (b t)) 0 t₀ := by
  have h_leib := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hE_meas hE_int hE'_meas
    h_bound bound_int ?_).2
  · have h_zero : ∫ x, (⟪massFlux (h t₀) (u t₀) x, du t₀ x⟫_ℝ +
        tswMaterialBernoulli (u t₀) (h t₀) (b t₀) x * dh t₀ x +
        tswMaterialThermalPotential (h t₀) x * db t₀ x) ∂μ = 0 := by
      have h_eq : (fun x ↦ ⟪massFlux (h t₀) (u t₀) x, du t₀ x⟫_ℝ +
          tswMaterialBernoulli (u t₀) (h t₀) (b t₀) x * dh t₀ x +
          tswMaterialThermalPotential (h t₀) x * db t₀ x) =
        fun x ↦ -(⟪(tswMaterialEnergyGrad (u t₀) (h t₀) (b t₀)).δu x,
            (tswMaterialOp grad div (q t₀) (h t₀) (b t₀)
              (tswMaterialEnergyGrad (u t₀) (h t₀) (b t₀))).δu x⟫_ℝ +
          (tswMaterialEnergyGrad (u t₀) (h t₀) (b t₀)).δh x *
            (tswMaterialOp grad div (q t₀) (h t₀) (b t₀)
              (tswMaterialEnergyGrad (u t₀) (h t₀) (b t₀))).δh x +
          (tswMaterialEnergyGrad (u t₀) (h t₀) (b t₀)).δa x *
            (tswMaterialOp grad div (q t₀) (h t₀) (b t₀)
              (tswMaterialEnergyGrad (u t₀) (h t₀) (b t₀))).δa x) := by
        ext x
        obtain ⟨hu_eq, hh_eq, hb_eq⟩ := h_sol x
        simp only [tswMaterialEnergyGrad, hu_eq, hh_eq, hb_eq, inner_neg_right, mul_neg]
        ring
      rw [h_eq, integral_neg]
      have hself := variationalPairing_tswMaterialOp_self μ grad div (q t₀) (h t₀) (b t₀)
        (tswMaterialEnergyGrad (u t₀) (h t₀) (b t₀)) h_ibp h_int_ibp h_int_op
      unfold variationalPairing at hself
      rw [hself, neg_zero]
    simpa only [tswMaterialEnergy, h_zero] using h_leib
  · filter_upwards [h_diff] with x hx t ht
    obtain ⟨hu, hh, hb⟩ := hx t ht
    simpa only [massFlux, tswMaterialBernoulli, tswMaterialThermalPotential] using
      hasDerivAt_tswMaterialEnergyDensity hu hh hb

/-- Global flux Hamiltonian conservation `dℋ_f^{tsw}/dt = 0` (Eq. 9) via dominated
differentiation under the integral sign and skew-symmetry of `J_f^{tsw}`. -/
theorem hasDerivAt_tswFluxEnergy_zero [MeasurableSpace Ω] (μ : Measure Ω)
    (grad : (Ω → ℝ) → (Ω → EuclideanSpace ℝ (Fin 2)))
    (div : (Ω → EuclideanSpace ℝ (Fin 2)) → (Ω → ℝ))
    (q : ℝ → Ω → ℝ)
    (u du : ℝ → Ω → EuclideanSpace ℝ (Fin 2))
    (h dh B dB : ℝ → Ω → ℝ)
    {t₀ : ℝ} {s : Set ℝ} {bound : Ω → ℝ}
    (hs : s ∈ nhds t₀)
    (hE_meas : ∀ᶠ t in nhds t₀, AEStronglyMeasurable
      (fun x ↦ (1 / 2) * h t x * ⟪u t x, u t x⟫_ℝ + (1 / 2) * h t x * B t x) μ)
    (hE_int : Integrable
      (fun x ↦ (1 / 2) * h t₀ x * ⟪u t₀ x, u t₀ x⟫_ℝ + (1 / 2) * h t₀ x * B t₀ x) μ)
    (hE'_meas : AEStronglyMeasurable
      (fun x ↦ ⟪massFlux (h t₀) (u t₀) x, du t₀ x⟫_ℝ +
        tswFluxBernoulli (u t₀) (B t₀) x * dh t₀ x +
        tswFluxThermalPotential (h t₀) x * dB t₀ x) μ)
    (h_bound : ∀ᵐ x ∂μ, ∀ t ∈ s,
      ‖⟪massFlux (h t) (u t) x, du t x⟫_ℝ +
        tswFluxBernoulli (u t) (B t) x * dh t x +
        tswFluxThermalPotential (h t) x * dB t x‖ ≤ bound x)
    (bound_int : Integrable bound μ)
    (h_diff : ∀ᵐ x ∂μ, ∀ t ∈ s,
      HasDerivAt (fun τ ↦ u τ x) (du t x) t ∧
      HasDerivAt (fun τ ↦ h τ x) (dh t x) t ∧
      HasDerivAt (fun τ ↦ B τ x) (dB t x) t)
    (h_sol : ∀ x,
      du t₀ x = -(tswFluxOp grad div (q t₀) (h t₀) (B t₀)
        (tswFluxEnergyGrad (u t₀) (h t₀) (B t₀))).δu x ∧
      dh t₀ x = -(tswFluxOp grad div (q t₀) (h t₀) (B t₀)
        (tswFluxEnergyGrad (u t₀) (h t₀) (B t₀))).δh x ∧
      dB t₀ x = -(tswFluxOp grad div (q t₀) (h t₀) (B t₀)
        (tswFluxEnergyGrad (u t₀) (h t₀) (B t₀))).δa x)
    (h_ibp_h : ∫ x, (⟪(tswFluxEnergyGrad (u t₀) (h t₀) (B t₀)).δu x,
        grad (tswFluxEnergyGrad (u t₀) (h t₀) (B t₀)).δh x⟫_ℝ +
      (tswFluxEnergyGrad (u t₀) (h t₀) (B t₀)).δh x *
        div (tswFluxEnergyGrad (u t₀) (h t₀) (B t₀)).δu x) ∂μ = 0)
    (h_ibp_a : ∫ x, (⟪(B t₀ x / h t₀ x) • (tswFluxEnergyGrad (u t₀) (h t₀) (B t₀)).δu x,
        grad (tswFluxEnergyGrad (u t₀) (h t₀) (B t₀)).δa x⟫_ℝ +
      (tswFluxEnergyGrad (u t₀) (h t₀) (B t₀)).δa x *
        div (fun y ↦ (B t₀ y / h t₀ y) •
          (tswFluxEnergyGrad (u t₀) (h t₀) (B t₀)).δu y) x) ∂μ = 0)
    (h_int_h : Integrable (fun x ↦
      ⟪(tswFluxEnergyGrad (u t₀) (h t₀) (B t₀)).δu x,
        grad (tswFluxEnergyGrad (u t₀) (h t₀) (B t₀)).δh x⟫_ℝ +
      (tswFluxEnergyGrad (u t₀) (h t₀) (B t₀)).δh x *
        div (tswFluxEnergyGrad (u t₀) (h t₀) (B t₀)).δu x) μ)
    (h_int_a : Integrable (fun x ↦
      ⟪(B t₀ x / h t₀ x) • (tswFluxEnergyGrad (u t₀) (h t₀) (B t₀)).δu x,
        grad (tswFluxEnergyGrad (u t₀) (h t₀) (B t₀)).δa x⟫_ℝ +
      (tswFluxEnergyGrad (u t₀) (h t₀) (B t₀)).δa x *
        div (fun y ↦ (B t₀ y / h t₀ y) •
          (tswFluxEnergyGrad (u t₀) (h t₀) (B t₀)).δu y) x) μ)
    (h_int_op : Integrable (fun x ↦
      ⟪(tswFluxEnergyGrad (u t₀) (h t₀) (B t₀)).δu x,
        (tswFluxOp grad div (q t₀) (h t₀) (B t₀)
          (tswFluxEnergyGrad (u t₀) (h t₀) (B t₀))).δu x⟫_ℝ +
      (tswFluxEnergyGrad (u t₀) (h t₀) (B t₀)).δh x *
        (tswFluxOp grad div (q t₀) (h t₀) (B t₀)
          (tswFluxEnergyGrad (u t₀) (h t₀) (B t₀))).δh x +
      (tswFluxEnergyGrad (u t₀) (h t₀) (B t₀)).δa x *
        (tswFluxOp grad div (q t₀) (h t₀) (B t₀)
          (tswFluxEnergyGrad (u t₀) (h t₀) (B t₀))).δa x) μ) :
    HasDerivAt (fun t ↦ tswFluxEnergy μ (u t) (h t) (B t)) 0 t₀ := by
  have h_leib := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hE_meas hE_int hE'_meas
    h_bound bound_int ?_).2
  · have h_zero : ∫ x, (⟪massFlux (h t₀) (u t₀) x, du t₀ x⟫_ℝ +
        tswFluxBernoulli (u t₀) (B t₀) x * dh t₀ x +
        tswFluxThermalPotential (h t₀) x * dB t₀ x) ∂μ = 0 := by
      have h_eq : (fun x ↦ ⟪massFlux (h t₀) (u t₀) x, du t₀ x⟫_ℝ +
          tswFluxBernoulli (u t₀) (B t₀) x * dh t₀ x +
          tswFluxThermalPotential (h t₀) x * dB t₀ x) =
        fun x ↦ -(⟪(tswFluxEnergyGrad (u t₀) (h t₀) (B t₀)).δu x,
            (tswFluxOp grad div (q t₀) (h t₀) (B t₀)
              (tswFluxEnergyGrad (u t₀) (h t₀) (B t₀))).δu x⟫_ℝ +
          (tswFluxEnergyGrad (u t₀) (h t₀) (B t₀)).δh x *
            (tswFluxOp grad div (q t₀) (h t₀) (B t₀)
              (tswFluxEnergyGrad (u t₀) (h t₀) (B t₀))).δh x +
          (tswFluxEnergyGrad (u t₀) (h t₀) (B t₀)).δa x *
            (tswFluxOp grad div (q t₀) (h t₀) (B t₀)
              (tswFluxEnergyGrad (u t₀) (h t₀) (B t₀))).δa x) := by
        ext x
        obtain ⟨hu_eq, hh_eq, hB_eq⟩ := h_sol x
        simp only [tswFluxEnergyGrad, hu_eq, hh_eq, hB_eq, inner_neg_right, mul_neg]
        ring
      rw [h_eq, integral_neg]
      have hself := variationalPairing_tswFluxOp_self μ grad div (q t₀) (h t₀) (B t₀)
        (tswFluxEnergyGrad (u t₀) (h t₀) (B t₀)) h_ibp_h h_ibp_a h_int_h h_int_a h_int_op
      unfold variationalPairing at hself
      rw [hself, neg_zero]
    simpa only [tswFluxEnergy, h_zero] using h_leib
  · filter_upwards [h_diff] with x hx t ht
    obtain ⟨hu, hh, hB⟩ := hx t ht
    simpa only [massFlux, tswFluxBernoulli, tswFluxThermalPotential] using
      hasDerivAt_tswFluxEnergyDensity hu hh hB

end EnergyConservation

section InvariantsAndEntropy

variable {Ω : Type*}

/-- Total mass invariant `ℳ^{tsw} = ∫ h dμ`. -/
def tswMass [MeasurableSpace Ω] (μ : Measure Ω) (h : Ω → ℝ) : ℝ :=
  ∫ x, h x ∂μ

/-- Total vorticity invariant `𝒲^{tsw} = ∫ (h q - f) dμ`. -/
def tswVorticity [MeasurableSpace Ω] (μ : Measure Ω)
    (curl : (Ω → EuclideanSpace ℝ (Fin 2)) → (Ω → ℝ))
    (u : Ω → EuclideanSpace ℝ (Fin 2)) (f h : Ω → ℝ) : ℝ :=
  ∫ x, (h x * potentialVorticity curl u f h x - f x) ∂μ

/-- Total density-weighted buoyancy invariant `ℬ^{tsw} = ∫ h b dμ`. -/
def tswBuoyancy [MeasurableSpace Ω] (μ : Measure Ω) (h b : Ω → ℝ) : ℝ :=
  ∫ x, h x * b x ∂μ

/-- Material mathematical entropy `𝒮_m^{tsw} = ½ ∫ h b² dμ`. -/
def tswMaterialEntropy [MeasurableSpace Ω] (μ : Measure Ω) (h b : Ω → ℝ) : ℝ :=
  (1 / 2) * ∫ x, h x * b x ^ 2 ∂μ

/-- Flux mathematical entropy `𝒮_f^{tsw} = ∫ B² / (2 h) dμ`. -/
def tswFluxEntropy [MeasurableSpace Ω] (μ : Measure Ω) (h B : Ω → ℝ) : ℝ :=
  ∫ x, B x ^ 2 / (2 * h x) ∂μ

/-- Equivalence `𝒮_f^{tsw}(h, h b) = 𝒮_m^{tsw}(h, b)` when `h ≠ 0`. -/
theorem tswFluxEntropy_eq_material [MeasurableSpace Ω] (μ : Measure Ω)
    (h b : Ω → ℝ) (hh : ∀ x, h x ≠ 0) :
    tswFluxEntropy μ h (fun x ↦ h x * b x) = tswMaterialEntropy μ h b := by
  unfold tswFluxEntropy tswMaterialEntropy
  have hpoint : (fun x ↦ (h x * b x) ^ 2 / (2 * h x)) = fun x ↦ (1 / 2) * (h x * b x ^ 2) := by
    ext x
    have hx : h x ≠ 0 := hh x
    field_simp [hx]
  rw [hpoint, integral_const_mul]

/-- Variational derivatives `∇𝒮_m^{tsw} = [0, ½ b², h b]ᵀ` of material entropy. -/
def tswMaterialEntropyGrad (h b : Ω → ℝ) : TSWVariationalDerivs Ω where
  δu _ := 0
  δh x := (1 / 2) * b x ^ 2
  δa x := h x * b x

/-- Variational derivatives `∇𝒮_f^{tsw} = [0, -B² / (2 h²), B / h]ᵀ` of flux entropy. -/
def tswFluxEntropyGrad (h B : Ω → ℝ) : TSWVariationalDerivs Ω where
  δu _ := 0
  δh x := -B x ^ 2 / (2 * h x ^ 2)
  δa x := B x / h x

/-- Cancellation `(∇𝒮_f^{tsw} + ∇𝒮_m^{tsw})_h = 0` and coincidence
`(∇𝒮_f^{tsw})_B = b` when `B = h b` and `h ≠ 0`. -/
theorem tswFluxEntropyGrad_add_material_dh (h b : Ω → ℝ) (hh : ∀ x, h x ≠ 0) (x : Ω) :
    (tswFluxEntropyGrad h (fun y ↦ h y * b y)).δh x + (tswMaterialEntropyGrad h b).δh x = 0 ∧
    (tswFluxEntropyGrad h (fun y ↦ h y * b y)).δa x = b x := by
  have hx : h x ≠ 0 := hh x
  simp only [tswFluxEntropyGrad, tswMaterialEntropyGrad]
  refine ⟨?_, mul_div_cancel_left₀ (b x) hx⟩
  field_simp [hx]
  ring

/-- Integration-by-parts reduction of the material entropy tendency (Eq. 10, intermediate step)
prior to invoking the spatial chain rule `∇(b²) = 2 b ∇b`. -/
theorem materialEntropyTendency_eq_ibp [MeasurableSpace Ω] (μ : Measure Ω)
    (grad : (Ω → ℝ) → (Ω → EuclideanSpace ℝ (Fin 2)))
    (div : (Ω → EuclideanSpace ℝ (Fin 2)) → (Ω → ℝ))
    (q : Ω → ℝ) (u : Ω → EuclideanSpace ℝ (Fin 2)) (h b : Ω → ℝ)
    (hh : ∀ x, h x ≠ 0)
    (h_ibp : ∫ x, (⟪massFlux h u x, grad (fun y ↦ b y ^ 2) x⟫_ℝ +
      b x ^ 2 * div (massFlux h u) x) ∂μ = 0)
    (h_int_lhs : Integrable (fun x ↦
      ⟪(tswMaterialEntropyGrad h b).δu x,
          (tswMaterialOp grad div q h b (tswMaterialEnergyGrad u h b)).δu x⟫_ℝ +
        (tswMaterialEntropyGrad h b).δh x *
          (tswMaterialOp grad div q h b (tswMaterialEnergyGrad u h b)).δh x +
        (tswMaterialEntropyGrad h b).δa x *
          (tswMaterialOp grad div q h b (tswMaterialEnergyGrad u h b)).δa x) μ)
    (h_int₂ : Integrable (fun x ↦
      (1 / 2) * ⟪grad (fun y ↦ b y ^ 2) x, massFlux h u x⟫_ℝ -
        b x * ⟪grad b x, massFlux h u x⟫_ℝ) μ) :
    -variationalPairing μ (tswMaterialEntropyGrad h b)
        (tswMaterialOp grad div q h b (tswMaterialEnergyGrad u h b)) =
      ∫ x, ((1 / 2) * ⟪grad (fun y ↦ b y ^ 2) x, massFlux h u x⟫_ℝ -
        b x * ⟪grad b x, massFlux h u x⟫_ℝ) ∂μ := by
  rw [← sub_eq_zero]
  unfold variationalPairing
  rw [← integral_neg]
  have hpoint : ∀ x,
      -(⟪(tswMaterialEntropyGrad h b).δu x,
          (tswMaterialOp grad div q h b (tswMaterialEnergyGrad u h b)).δu x⟫_ℝ +
        (tswMaterialEntropyGrad h b).δh x *
          (tswMaterialOp grad div q h b (tswMaterialEnergyGrad u h b)).δh x +
        (tswMaterialEntropyGrad h b).δa x *
          (tswMaterialOp grad div q h b (tswMaterialEnergyGrad u h b)).δa x) -
      ((1 / 2) * ⟪grad (fun y ↦ b y ^ 2) x, massFlux h u x⟫_ℝ -
        b x * ⟪grad b x, massFlux h u x⟫_ℝ) =
      -(1 / 2 : ℝ) * (⟪massFlux h u x, grad (fun y ↦ b y ^ 2) x⟫_ℝ +
        b x ^ 2 * div (massFlux h u) x) := by
    intro x
    have hx : h x ≠ 0 := hh x
    simp only [tswMaterialEntropyGrad, tswMaterialOp, tswMaterialEnergyGrad, inner_zero_left]
    rw [real_inner_comm (massFlux h u x) (grad (fun y ↦ b y ^ 2) x)]
    field_simp [hx]
    ring
  calc
    _ = ∫ x, (-(⟪(tswMaterialEntropyGrad h b).δu x,
            (tswMaterialOp grad div q h b (tswMaterialEnergyGrad u h b)).δu x⟫_ℝ +
          (tswMaterialEntropyGrad h b).δh x *
            (tswMaterialOp grad div q h b (tswMaterialEnergyGrad u h b)).δh x +
          (tswMaterialEntropyGrad h b).δa x *
            (tswMaterialOp grad div q h b (tswMaterialEnergyGrad u h b)).δa x) -
        ((1 / 2) * ⟪grad (fun y ↦ b y ^ 2) x, massFlux h u x⟫_ℝ -
          b x * ⟪grad b x, massFlux h u x⟫_ℝ)) ∂μ :=
      (integral_sub h_int_lhs.neg h_int₂).symm
    _ = ∫ x, (-(1 / 2 : ℝ) * (⟪massFlux h u x, grad (fun y ↦ b y ^ 2) x⟫_ℝ +
        b x ^ 2 * div (massFlux h u) x)) ∂μ := by
      simp_rw [hpoint]
    _ = 0 := by
      rw [integral_const_mul, h_ibp, mul_zero]

/-- Material entropy conservation (Eq. 10) using integration by parts and the spatial chain
rule `∇(b²) = 2 b ∇b`. -/
theorem materialEntropyTendency_zero [MeasurableSpace Ω] (μ : Measure Ω)
    (grad : (Ω → ℝ) → (Ω → EuclideanSpace ℝ (Fin 2)))
    (div : (Ω → EuclideanSpace ℝ (Fin 2)) → (Ω → ℝ))
    (q : Ω → ℝ) (u : Ω → EuclideanSpace ℝ (Fin 2)) (h b : Ω → ℝ)
    (hh : ∀ x, h x ≠ 0)
    (h_ibp : ∫ x, (⟪massFlux h u x, grad (fun y ↦ b y ^ 2) x⟫_ℝ +
      b x ^ 2 * div (massFlux h u) x) ∂μ = 0)
    (h_int_lhs : Integrable (fun x ↦
      ⟪(tswMaterialEntropyGrad h b).δu x,
          (tswMaterialOp grad div q h b (tswMaterialEnergyGrad u h b)).δu x⟫_ℝ +
        (tswMaterialEntropyGrad h b).δh x *
          (tswMaterialOp grad div q h b (tswMaterialEnergyGrad u h b)).δh x +
        (tswMaterialEntropyGrad h b).δa x *
          (tswMaterialOp grad div q h b (tswMaterialEnergyGrad u h b)).δa x) μ)
    (h_int₂ : Integrable (fun x ↦
      (1 / 2) * ⟪grad (fun y ↦ b y ^ 2) x, massFlux h u x⟫_ℝ -
        b x * ⟪grad b x, massFlux h u x⟫_ℝ) μ)
    (h_chain : ∀ x, grad (fun y ↦ b y ^ 2) x = (2 * b x) • grad b x) :
    -variationalPairing μ (tswMaterialEntropyGrad h b)
        (tswMaterialOp grad div q h b (tswMaterialEnergyGrad u h b)) = 0 := by
  rw [materialEntropyTendency_eq_ibp μ grad div q u h b hh h_ibp h_int_lhs h_int₂]
  have hzero : (fun x ↦ (1 / 2) * ⟪grad (fun y ↦ b y ^ 2) x, massFlux h u x⟫_ℝ -
      b x * ⟪grad b x, massFlux h u x⟫_ℝ) = fun _ ↦ 0 := by
    ext x
    rw [h_chain x, inner_smul_left, RCLike.conj_to_real]
    ring
  rw [hzero, integral_zero]

/-- Integration-by-parts reduction of the flux entropy tendency (Eq. 11, intermediate step)
prior to invoking the spatial chain rule `∇((B/h)²) = 2 (B/h) ∇(B/h)`. -/
theorem fluxEntropyTendency_eq_ibp [MeasurableSpace Ω] (μ : Measure Ω)
    (grad : (Ω → ℝ) → (Ω → EuclideanSpace ℝ (Fin 2)))
    (div : (Ω → EuclideanSpace ℝ (Fin 2)) → (Ω → ℝ))
    (q : Ω → ℝ) (u : Ω → EuclideanSpace ℝ (Fin 2)) (h B : Ω → ℝ)
    (h_ibp₁ : ∫ x, (⟪massFlux h u x, grad (fun y ↦ (B y / h y) ^ 2) x⟫_ℝ +
      (B x / h x) ^ 2 * div (massFlux h u) x) ∂μ = 0)
    (h_ibp₂ : ∫ x, (⟪(B x / h x) • massFlux h u x, grad (fun y ↦ B y / h y) x⟫_ℝ +
      (B x / h x) * div (fun y ↦ (B y / h y) • massFlux h u y) x) ∂μ = 0)
    (h_int_ibp₁ : Integrable (fun x ↦
      ⟪massFlux h u x, grad (fun y ↦ (B y / h y) ^ 2) x⟫_ℝ +
        (B x / h x) ^ 2 * div (massFlux h u) x) μ)
    (h_int_ibp₂ : Integrable (fun x ↦
      ⟪(B x / h x) • massFlux h u x, grad (fun y ↦ B y / h y) x⟫_ℝ +
        (B x / h x) * div (fun y ↦ (B y / h y) • massFlux h u y) x) μ)
    (h_int_lhs : Integrable (fun x ↦
      ⟪(tswFluxEntropyGrad h B).δu x,
          (tswFluxOp grad div q h B (tswFluxEnergyGrad u h B)).δu x⟫_ℝ +
        (tswFluxEntropyGrad h B).δh x *
          (tswFluxOp grad div q h B (tswFluxEnergyGrad u h B)).δh x +
        (tswFluxEntropyGrad h B).δa x *
          (tswFluxOp grad div q h B (tswFluxEnergyGrad u h B)).δa x) μ)
    (h_int_rhs : Integrable (fun x ↦
      -(1 / 2) * ⟪grad (fun y ↦ (B y / h y) ^ 2) x, massFlux h u x⟫_ℝ +
        (B x / h x) * ⟪grad (fun y ↦ B y / h y) x, massFlux h u x⟫_ℝ) μ) :
    -variationalPairing μ (tswFluxEntropyGrad h B)
        (tswFluxOp grad div q h B (tswFluxEnergyGrad u h B)) =
      ∫ x, (-(1 / 2) * ⟪grad (fun y ↦ (B y / h y) ^ 2) x, massFlux h u x⟫_ℝ +
        (B x / h x) * ⟪grad (fun y ↦ B y / h y) x, massFlux h u x⟫_ℝ) ∂μ := by
  rw [← sub_eq_zero]
  unfold variationalPairing
  rw [← integral_neg]
  have hpoint : ∀ x,
      -(⟪(tswFluxEntropyGrad h B).δu x,
          (tswFluxOp grad div q h B (tswFluxEnergyGrad u h B)).δu x⟫_ℝ +
        (tswFluxEntropyGrad h B).δh x *
          (tswFluxOp grad div q h B (tswFluxEnergyGrad u h B)).δh x +
        (tswFluxEntropyGrad h B).δa x *
          (tswFluxOp grad div q h B (tswFluxEnergyGrad u h B)).δa x) -
      (-(1 / 2) * ⟪grad (fun y ↦ (B y / h y) ^ 2) x, massFlux h u x⟫_ℝ +
        (B x / h x) * ⟪grad (fun y ↦ B y / h y) x, massFlux h u x⟫_ℝ) =
      (1 / 2 : ℝ) * (⟪massFlux h u x, grad (fun y ↦ (B y / h y) ^ 2) x⟫_ℝ +
        (B x / h x) ^ 2 * div (massFlux h u) x) -
      (⟪(B x / h x) • massFlux h u x, grad (fun y ↦ B y / h y) x⟫_ℝ +
        (B x / h x) * div (fun y ↦ (B y / h y) • massFlux h u y) x) := by
    intro x
    simp only [tswFluxEntropyGrad, tswFluxOp, tswFluxEnergyGrad, inner_zero_left,
      inner_smul_left, RCLike.conj_to_real]
    rw [real_inner_comm (massFlux h u x) (grad (fun y ↦ (B y / h y) ^ 2) x),
      real_inner_comm (massFlux h u x) (grad (fun y ↦ B y / h y) x)]
    ring
  calc
    _ = ∫ x, (-(⟪(tswFluxEntropyGrad h B).δu x,
            (tswFluxOp grad div q h B (tswFluxEnergyGrad u h B)).δu x⟫_ℝ +
          (tswFluxEntropyGrad h B).δh x *
            (tswFluxOp grad div q h B (tswFluxEnergyGrad u h B)).δh x +
          (tswFluxEntropyGrad h B).δa x *
            (tswFluxOp grad div q h B (tswFluxEnergyGrad u h B)).δa x) -
        (-(1 / 2) * ⟪grad (fun y ↦ (B y / h y) ^ 2) x, massFlux h u x⟫_ℝ +
          (B x / h x) * ⟪grad (fun y ↦ B y / h y) x, massFlux h u x⟫_ℝ)) ∂μ :=
      (integral_sub h_int_lhs.neg h_int_rhs).symm
    _ = ∫ x, ((1 / 2 : ℝ) * (⟪massFlux h u x, grad (fun y ↦ (B y / h y) ^ 2) x⟫_ℝ +
          (B x / h x) ^ 2 * div (massFlux h u) x) -
        (⟪(B x / h x) • massFlux h u x, grad (fun y ↦ B y / h y) x⟫_ℝ +
          (B x / h x) * div (fun y ↦ (B y / h y) • massFlux h u y) x)) ∂μ := by
      simp_rw [hpoint]
    _ = 0 := by
      rw [integral_sub (h_int_ibp₁.const_mul (1 / 2)) h_int_ibp₂,
        integral_const_mul, h_ibp₁, h_ibp₂]
      ring

/-- Flux entropy conservation (Eq. 11) using integration by parts and the spatial chain rule
`∇((B/h)²) = 2 (B/h) ∇(B/h)`. -/
theorem fluxEntropyTendency_zero [MeasurableSpace Ω] (μ : Measure Ω)
    (grad : (Ω → ℝ) → (Ω → EuclideanSpace ℝ (Fin 2)))
    (div : (Ω → EuclideanSpace ℝ (Fin 2)) → (Ω → ℝ))
    (q : Ω → ℝ) (u : Ω → EuclideanSpace ℝ (Fin 2)) (h B : Ω → ℝ)
    (h_ibp₁ : ∫ x, (⟪massFlux h u x, grad (fun y ↦ (B y / h y) ^ 2) x⟫_ℝ +
      (B x / h x) ^ 2 * div (massFlux h u) x) ∂μ = 0)
    (h_ibp₂ : ∫ x, (⟪(B x / h x) • massFlux h u x, grad (fun y ↦ B y / h y) x⟫_ℝ +
      (B x / h x) * div (fun y ↦ (B y / h y) • massFlux h u y) x) ∂μ = 0)
    (h_int_ibp₁ : Integrable (fun x ↦
      ⟪massFlux h u x, grad (fun y ↦ (B y / h y) ^ 2) x⟫_ℝ +
        (B x / h x) ^ 2 * div (massFlux h u) x) μ)
    (h_int_ibp₂ : Integrable (fun x ↦
      ⟪(B x / h x) • massFlux h u x, grad (fun y ↦ B y / h y) x⟫_ℝ +
        (B x / h x) * div (fun y ↦ (B y / h y) • massFlux h u y) x) μ)
    (h_int_lhs : Integrable (fun x ↦
      ⟪(tswFluxEntropyGrad h B).δu x,
          (tswFluxOp grad div q h B (tswFluxEnergyGrad u h B)).δu x⟫_ℝ +
        (tswFluxEntropyGrad h B).δh x *
          (tswFluxOp grad div q h B (tswFluxEnergyGrad u h B)).δh x +
        (tswFluxEntropyGrad h B).δa x *
          (tswFluxOp grad div q h B (tswFluxEnergyGrad u h B)).δa x) μ)
    (h_int_rhs : Integrable (fun x ↦
      -(1 / 2) * ⟪grad (fun y ↦ (B y / h y) ^ 2) x, massFlux h u x⟫_ℝ +
        (B x / h x) * ⟪grad (fun y ↦ B y / h y) x, massFlux h u x⟫_ℝ) μ)
    (h_chain : ∀ x, grad (fun y ↦ (B y / h y) ^ 2) x =
      (2 * (B x / h x)) • grad (fun y ↦ B y / h y) x) :
    -variationalPairing μ (tswFluxEntropyGrad h B)
        (tswFluxOp grad div q h B (tswFluxEnergyGrad u h B)) = 0 := by
  rw [fluxEntropyTendency_eq_ibp μ grad div q u h B h_ibp₁ h_ibp₂ h_int_ibp₁ h_int_ibp₂
    h_int_lhs h_int_rhs]
  have hzero : (fun x ↦ -(1 / 2) * ⟪grad (fun y ↦ (B y / h y) ^ 2) x, massFlux h u x⟫_ℝ +
      (B x / h x) * ⟪grad (fun y ↦ B y / h y) x, massFlux h u x⟫_ℝ) = fun _ ↦ 0 := by
    ext x
    rw [h_chain x, inner_smul_left, RCLike.conj_to_real]
    ring
  rw [hzero, integral_zero]

end InvariantsAndEntropy

section MixedSystem

variable {Ω : Type*}

/-- Continuous mixed material-flux TSW system (Eq. 12), evolving `(u, h, B/2, b/2)` via the
coupled half-sum of the flux operator with `b` and the material operator with `B / h`. -/
def SatisfiesMixedTSW
    (grad : (Ω → ℝ) → (Ω → EuclideanSpace ℝ (Fin 2)))
    (div : (Ω → EuclideanSpace ℝ (Fin 2)) → (Ω → ℝ))
    (q : Ω → ℝ) (s dt : TSWMixedFields Ω) : Prop :=
  ∀ x,
    dt.u x = -(1 / 2 : ℝ) •
        (tswFluxOp grad div q s.h (fun y ↦ s.h y * s.b y)
          (tswFluxEnergyGrad s.u s.h s.B)).δu x -
      (1 / 2 : ℝ) •
        (tswMaterialOp grad div q s.h (fun y ↦ s.B y / s.h y)
          (tswMaterialEnergyGrad s.u s.h s.b)).δu x ∧
    dt.h x = -(1 / 2) *
        (tswFluxOp grad div q s.h (fun y ↦ s.h y * s.b y)
          (tswFluxEnergyGrad s.u s.h s.B)).δh x -
      (1 / 2) *
        (tswMaterialOp grad div q s.h (fun y ↦ s.B y / s.h y)
          (tswMaterialEnergyGrad s.u s.h s.b)).δh x ∧
    (1 / 2) * dt.B x = -(1 / 2) *
        (tswFluxOp grad div q s.h (fun y ↦ s.h y * s.b y)
          (tswFluxEnergyGrad s.u s.h s.B)).δa x ∧
    (1 / 2) * dt.b x = -(1 / 2) *
        (tswMaterialOp grad div q s.h (fun y ↦ s.B y / s.h y)
          (tswMaterialEnergyGrad s.u s.h s.b)).δa x

/-- Chain-rule-free entropy conservation for the mixed material-flux system (Eq. 12):
when `b = B / h` (`h ≠ 0`), pre-multiplying by `½ (∇𝒮_m^{tsw} + ∇𝒮_f^{tsw})ᵀ` cancels the
depth terms pointwise and cancels the buoyancy terms via a single integration by parts without
any spatial chain rule. -/
theorem mixedTSW_entropy_conservation_chainRuleFree [MeasurableSpace Ω] (μ : Measure Ω)
    (grad : (Ω → ℝ) → (Ω → EuclideanSpace ℝ (Fin 2)))
    (div : (Ω → EuclideanSpace ℝ (Fin 2)) → (Ω → ℝ))
    (q : Ω → ℝ) (s dt : TSWMixedFields Ω)
    (hsat : SatisfiesMixedTSW grad div q s dt)
    (hh : ∀ x, s.h x ≠ 0)
    (hbB : ∀ x, s.b x = s.B x / s.h x)
    (h_ibp : ∫ x, (⟪s.b x • massFlux s.h s.u x, grad (fun y ↦ s.B y / s.h y) x⟫_ℝ +
      (s.B x / s.h x) * div (fun y ↦ s.b y • massFlux s.h s.u y) x) ∂μ = 0) :
    ∫ x, ((1 / 2) * ((tswMaterialEntropyGrad s.h s.b).δh x +
          (tswFluxEntropyGrad s.h s.B).δh x) * dt.h x +
        (1 / 2) * ((tswFluxEntropyGrad s.h s.B).δa x * dt.B x +
          (tswMaterialEntropyGrad s.h s.b).δa x * dt.b x)) ∂μ = 0 := by
  have hpoint : ∀ x,
      ((1 / 2) * ((tswMaterialEntropyGrad s.h s.b).δh x +
          (tswFluxEntropyGrad s.h s.B).δh x) * dt.h x +
        (1 / 2) * ((tswFluxEntropyGrad s.h s.B).δa x * dt.B x +
          (tswMaterialEntropyGrad s.h s.b).δa x * dt.b x)) =
      -(1 / 2 : ℝ) * (⟪s.b x • massFlux s.h s.u x, grad (fun y ↦ s.B y / s.h y) x⟫_ℝ +
        (s.B x / s.h x) * div (fun y ↦ s.b y • massFlux s.h s.u y) x) := by
    intro x
    obtain ⟨_, _, hB_eq, hb_eq⟩ := hsat x
    have hx : s.h x ≠ 0 := hh x
    have hbx : s.b x = s.B x / s.h x := hbB x
    have hB_dt : dt.B x = -div (fun y ↦ (s.h y * s.b y / s.h y) • massFlux s.h s.u y) x := by
      simp only [tswFluxOp, tswFluxEnergyGrad] at hB_eq
      linarith
    have hb_dt : dt.b x = -((1 / s.h x) * ⟪grad (fun y ↦ s.B y / s.h y) x,
        massFlux s.h s.u x⟫_ℝ) := by
      simp only [tswMaterialOp, tswMaterialEnergyGrad] at hb_eq
      linarith
    have hdiv_eq : div (fun y ↦ (s.h y * s.b y / s.h y) • massFlux s.h s.u y) x =
        div (fun y ↦ s.b y • massFlux s.h s.u y) x := by
      congr 1 with y
      rw [mul_div_cancel_left₀ (s.b y) (hh y)]
    simp only [tswMaterialEntropyGrad, tswFluxEntropyGrad, hB_dt, hb_dt, hdiv_eq,
      inner_smul_left, RCLike.conj_to_real]
    rw [hbx, real_inner_comm (grad (fun y ↦ s.B y / s.h y) x) (massFlux s.h s.u x)]
    field_simp [hx]
    ring
  simp_rw [hpoint]
  rw [integral_const_mul, h_ibp, mul_zero]

/-- Average energy conservation `½ (dℋ_f^{tsw}/dt + dℋ_m^{tsw}/dt) = 0` for the mixed
material-flux system (Eq. 12) from skew-symmetry of the two constituent operators. -/
theorem mixedTSW_average_energy_conservation [MeasurableSpace Ω] (μ : Measure Ω)
    (grad : (Ω → ℝ) → (Ω → EuclideanSpace ℝ (Fin 2)))
    (div : (Ω → EuclideanSpace ℝ (Fin 2)) → (Ω → ℝ))
    (q : Ω → ℝ) (s dt : TSWMixedFields Ω)
    (hsat : SatisfiesMixedTSW grad div q s dt)
    (h_skew_f : variationalPairing μ (tswFluxEnergyGrad s.u s.h s.B)
      (tswFluxOp grad div q s.h (fun y ↦ s.h y * s.b y)
        (tswFluxEnergyGrad s.u s.h s.B)) = 0)
    (h_skew_m : variationalPairing μ (tswMaterialEnergyGrad s.u s.h s.b)
      (tswMaterialOp grad div q s.h (fun y ↦ s.B y / s.h y)
        (tswMaterialEnergyGrad s.u s.h s.b)) = 0)
    (h_int_f : Integrable (fun x ↦
      ⟪(tswFluxEnergyGrad s.u s.h s.B).δu x,
        (tswFluxOp grad div q s.h (fun y ↦ s.h y * s.b y)
          (tswFluxEnergyGrad s.u s.h s.B)).δu x⟫_ℝ +
      (tswFluxEnergyGrad s.u s.h s.B).δh x *
        (tswFluxOp grad div q s.h (fun y ↦ s.h y * s.b y)
          (tswFluxEnergyGrad s.u s.h s.B)).δh x +
      (tswFluxEnergyGrad s.u s.h s.B).δa x *
        (tswFluxOp grad div q s.h (fun y ↦ s.h y * s.b y)
          (tswFluxEnergyGrad s.u s.h s.B)).δa x) μ)
    (h_int_m : Integrable (fun x ↦
      ⟪(tswMaterialEnergyGrad s.u s.h s.b).δu x,
        (tswMaterialOp grad div q s.h (fun y ↦ s.B y / s.h y)
          (tswMaterialEnergyGrad s.u s.h s.b)).δu x⟫_ℝ +
      (tswMaterialEnergyGrad s.u s.h s.b).δh x *
        (tswMaterialOp grad div q s.h (fun y ↦ s.B y / s.h y)
          (tswMaterialEnergyGrad s.u s.h s.b)).δh x +
      (tswMaterialEnergyGrad s.u s.h s.b).δa x *
        (tswMaterialOp grad div q s.h (fun y ↦ s.B y / s.h y)
          (tswMaterialEnergyGrad s.u s.h s.b)).δa x) μ) :
    ∫ x, ((1 / 2) * (⟪massFlux s.h s.u x, dt.u x⟫_ℝ +
          tswFluxBernoulli s.u s.B x * dt.h x +
          tswFluxThermalPotential s.h x * dt.B x) +
        (1 / 2) * (⟪massFlux s.h s.u x, dt.u x⟫_ℝ +
          tswMaterialBernoulli s.u s.h s.b x * dt.h x +
          tswMaterialThermalPotential s.h x * dt.b x)) ∂μ = 0 := by
  have hpoint : ∀ x,
      ((1 / 2) * (⟪massFlux s.h s.u x, dt.u x⟫_ℝ +
          tswFluxBernoulli s.u s.B x * dt.h x +
          tswFluxThermalPotential s.h x * dt.B x) +
        (1 / 2) * (⟪massFlux s.h s.u x, dt.u x⟫_ℝ +
          tswMaterialBernoulli s.u s.h s.b x * dt.h x +
          tswMaterialThermalPotential s.h x * dt.b x)) =
      -(1 / 2 : ℝ) * (⟪(tswFluxEnergyGrad s.u s.h s.B).δu x,
          (tswFluxOp grad div q s.h (fun y ↦ s.h y * s.b y)
            (tswFluxEnergyGrad s.u s.h s.B)).δu x⟫_ℝ +
        (tswFluxEnergyGrad s.u s.h s.B).δh x *
          (tswFluxOp grad div q s.h (fun y ↦ s.h y * s.b y)
            (tswFluxEnergyGrad s.u s.h s.B)).δh x +
        (tswFluxEnergyGrad s.u s.h s.B).δa x *
          (tswFluxOp grad div q s.h (fun y ↦ s.h y * s.b y)
            (tswFluxEnergyGrad s.u s.h s.B)).δa x) -
      (1 / 2 : ℝ) * (⟪(tswMaterialEnergyGrad s.u s.h s.b).δu x,
          (tswMaterialOp grad div q s.h (fun y ↦ s.B y / s.h y)
            (tswMaterialEnergyGrad s.u s.h s.b)).δu x⟫_ℝ +
        (tswMaterialEnergyGrad s.u s.h s.b).δh x *
          (tswMaterialOp grad div q s.h (fun y ↦ s.B y / s.h y)
            (tswMaterialEnergyGrad s.u s.h s.b)).δh x +
        (tswMaterialEnergyGrad s.u s.h s.b).δa x *
          (tswMaterialOp grad div q s.h (fun y ↦ s.B y / s.h y)
            (tswMaterialEnergyGrad s.u s.h s.b)).δa x) := by
    intro x
    obtain ⟨hu_eq, hh_eq, hB_eq, hb_eq⟩ := hsat x
    have hB_dt : dt.B x = -(tswFluxOp grad div q s.h (fun y ↦ s.h y * s.b y)
        (tswFluxEnergyGrad s.u s.h s.B)).δa x := by linarith
    have hb_dt : dt.b x = -(tswMaterialOp grad div q s.h (fun y ↦ s.B y / s.h y)
        (tswMaterialEnergyGrad s.u s.h s.b)).δa x := by linarith
    simp only [tswFluxEnergyGrad, tswMaterialEnergyGrad, tswFluxOp, tswMaterialOp,
      hu_eq, hh_eq, hB_dt, hb_dt, inner_sub_right, inner_smul_right]
    ring
  simp_rw [hpoint]
  rw [integral_sub (h_int_f.const_mul (-(1 / 2 : ℝ))) (h_int_m.const_mul (1 / 2 : ℝ)),
    integral_const_mul, integral_const_mul]
  unfold variationalPairing at h_skew_f h_skew_m
  rw [h_skew_f, h_skew_m]
  ring

end MixedSystem

section CoupledSystem

variable {Ω : Type*}

/-- Coupled flux-form Hamiltonian operator `J_c^{tsw}` (Eq. 13). -/
def tswCoupledOp (grad : (Ω → ℝ) → (Ω → EuclideanSpace ℝ (Fin 2)))
    (div : (Ω → EuclideanSpace ℝ (Fin 2)) → (Ω → ℝ))
    (q b : Ω → ℝ) (V : TSWVariationalDerivs Ω) : TSWVariationalDerivs Ω where
  δu x := perpCross2D (q x) (V.δu x) + grad V.δh x +
    (1 / 2 : ℝ) • (b x • grad V.δa x + grad (fun y ↦ b y * V.δa y) x - V.δa x • grad b x)
  δh x := div V.δu x
  δa x := (1 / 2) * (div (fun y ↦ b y • V.δu y) x + b x * div V.δu x + ⟪grad b x, V.δu x⟫_ℝ)

/-- Satisfaction of the coupled flux-form TSW system `∂ₜ(u, h, B) = -J_c^{tsw}(∇ℋ_f^{tsw})`
(Eq. 13). -/
def SatisfiesCoupledTSW (grad : (Ω → ℝ) → (Ω → EuclideanSpace ℝ (Fin 2)))
    (div : (Ω → EuclideanSpace ℝ (Fin 2)) → (Ω → ℝ))
    (q b : Ω → ℝ) (s : TSWFluxFields Ω) (dt : TSWCoupledEvolution Ω) : Prop :=
  ∀ x,
    dt.dtu x = -(tswCoupledOp grad div q b (tswFluxEnergyGrad s.u s.h s.B)).δu x ∧
    dt.dth x = -(tswCoupledOp grad div q b (tswFluxEnergyGrad s.u s.h s.B)).δh x ∧
    dt.dtB x = -(tswCoupledOp grad div q b (tswFluxEnergyGrad s.u s.h s.B)).δa x

/-- Skew-symmetry `⟨V, J_c^{tsw} W⟩ = -⟨W, J_c^{tsw} V⟩` of the coupled operator (Eq. 13)
using integration by parts alone (without any spatial product or chain rule). -/
theorem tswCoupledOp_skew [MeasurableSpace Ω] (μ : Measure Ω)
    (grad : (Ω → ℝ) → (Ω → EuclideanSpace ℝ (Fin 2)))
    (div : (Ω → EuclideanSpace ℝ (Fin 2)) → (Ω → ℝ))
    (q b : Ω → ℝ) (V W : TSWVariationalDerivs Ω)
    (h_ibp_h₁ : ∫ x, (⟪V.δu x, grad W.δh x⟫_ℝ + W.δh x * div V.δu x) ∂μ = 0)
    (h_ibp_h₂ : ∫ x, (⟪W.δu x, grad V.δh x⟫_ℝ + V.δh x * div W.δu x) ∂μ = 0)
    (h_ibp_bV : ∫ x, (⟪b x • V.δu x, grad W.δa x⟫_ℝ +
      W.δa x * div (fun y ↦ b y • V.δu y) x) ∂μ = 0)
    (h_ibp_bW : ∫ x, (⟪b x • W.δu x, grad V.δa x⟫_ℝ +
      V.δa x * div (fun y ↦ b y • W.δu y) x) ∂μ = 0)
    (h_ibp_Vb : ∫ x, (⟪V.δu x, grad (fun y ↦ b y * W.δa y) x⟫_ℝ +
      (b x * W.δa x) * div V.δu x) ∂μ = 0)
    (h_ibp_Wb : ∫ x, (⟪W.δu x, grad (fun y ↦ b y * V.δa y) x⟫_ℝ +
      (b x * V.δa x) * div W.δu x) ∂μ = 0)
    (h_int_h₁ : Integrable (fun x ↦ ⟪V.δu x, grad W.δh x⟫_ℝ + W.δh x * div V.δu x) μ)
    (h_int_h₂ : Integrable (fun x ↦ ⟪W.δu x, grad V.δh x⟫_ℝ + V.δh x * div W.δu x) μ)
    (h_int_bV : Integrable (fun x ↦ ⟪b x • V.δu x, grad W.δa x⟫_ℝ +
      W.δa x * div (fun y ↦ b y • V.δu y) x) μ)
    (h_int_bW : Integrable (fun x ↦ ⟪b x • W.δu x, grad V.δa x⟫_ℝ +
      V.δa x * div (fun y ↦ b y • W.δu y) x) μ)
    (h_int_Vb : Integrable (fun x ↦ ⟪V.δu x, grad (fun y ↦ b y * W.δa y) x⟫_ℝ +
      (b x * W.δa x) * div V.δu x) μ)
    (h_int_Wb : Integrable (fun x ↦ ⟪W.δu x, grad (fun y ↦ b y * V.δa y) x⟫_ℝ +
      (b x * V.δa x) * div W.δu x) μ)
    (h_int₁ : Integrable
      (fun x ↦ ⟪V.δu x, (tswCoupledOp grad div q b W).δu x⟫_ℝ +
        V.δh x * (tswCoupledOp grad div q b W).δh x +
        V.δa x * (tswCoupledOp grad div q b W).δa x) μ)
    (h_int₂ : Integrable
      (fun x ↦ ⟪W.δu x, (tswCoupledOp grad div q b V).δu x⟫_ℝ +
        W.δh x * (tswCoupledOp grad div q b V).δh x +
        W.δa x * (tswCoupledOp grad div q b V).δa x) μ) :
    variationalPairing μ V (tswCoupledOp grad div q b W) =
      -variationalPairing μ W (tswCoupledOp grad div q b V) := by
  rw [← sub_eq_zero, sub_neg_eq_add]
  unfold variationalPairing
  rw [← integral_add h_int₁ h_int₂]
  have hpoint : ∀ x,
      (⟪V.δu x, (tswCoupledOp grad div q b W).δu x⟫_ℝ +
        V.δh x * (tswCoupledOp grad div q b W).δh x +
        V.δa x * (tswCoupledOp grad div q b W).δa x) +
      (⟪W.δu x, (tswCoupledOp grad div q b V).δu x⟫_ℝ +
        W.δh x * (tswCoupledOp grad div q b V).δh x +
        W.δa x * (tswCoupledOp grad div q b V).δa x) =
      ((⟪V.δu x, grad W.δh x⟫_ℝ + W.δh x * div V.δu x) +
        (⟪W.δu x, grad V.δh x⟫_ℝ + V.δh x * div W.δu x)) +
      (1 / 2 : ℝ) * (((⟪b x • V.δu x, grad W.δa x⟫_ℝ +
          W.δa x * div (fun y ↦ b y • V.δu y) x) +
        (⟪b x • W.δu x, grad V.δa x⟫_ℝ +
          V.δa x * div (fun y ↦ b y • W.δu y) x)) +
        ((⟪V.δu x, grad (fun y ↦ b y * W.δa y) x⟫_ℝ +
          (b x * W.δa x) * div V.δu x) +
        (⟪W.δu x, grad (fun y ↦ b y * V.δa y) x⟫_ℝ +
          (b x * V.δa x) * div W.δu x))) := by
    intro x
    simp only [tswCoupledOp, inner_add_right, inner_sub_right, inner_smul_right,
      inner_smul_left, RCLike.conj_to_real]
    rw [inner_perpCross2D_skew (q x) (V.δu x) (W.δu x),
      real_inner_comm (grad b x) (W.δu x), real_inner_comm (grad b x) (V.δu x)]
    ring
  simp_rw [hpoint]
  have h1 := integral_add (h_int_h₁.add h_int_h₂)
    (((h_int_bV.add h_int_bW).add (h_int_Vb.add h_int_Wb)).const_mul (1 / 2 : ℝ))
  have h2 := integral_add (h_int_bV.add h_int_bW) (h_int_Vb.add h_int_Wb)
  dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
  rw [h1, integral_add h_int_h₁ h_int_h₂, integral_const_mul, h2,
    integral_add h_int_bV h_int_bW, integral_add h_int_Vb h_int_Wb,
    h_ibp_h₁, h_ibp_h₂, h_ibp_bV, h_ibp_bW, h_ibp_Vb, h_ibp_Wb]
  ring

/-- Flux energy conservation `dℋ_f^{tsw}/dt = 0` (Eq. 14) for the coupled system (Eq. 13). -/
theorem coupledTSW_energy_conservation [MeasurableSpace Ω] (μ : Measure Ω)
    (grad : (Ω → ℝ) → (Ω → EuclideanSpace ℝ (Fin 2)))
    (div : (Ω → EuclideanSpace ℝ (Fin 2)) → (Ω → ℝ))
    (q b : Ω → ℝ) (s : TSWFluxFields Ω) (dt : TSWCoupledEvolution Ω)
    (hsat : SatisfiesCoupledTSW grad div q b s dt)
    (h_ibp_h : ∫ x, (⟪(tswFluxEnergyGrad s.u s.h s.B).δu x,
        grad (tswFluxEnergyGrad s.u s.h s.B).δh x⟫_ℝ +
      (tswFluxEnergyGrad s.u s.h s.B).δh x *
        div (tswFluxEnergyGrad s.u s.h s.B).δu x) ∂μ = 0)
    (h_ibp_b : ∫ x, (⟪b x • (tswFluxEnergyGrad s.u s.h s.B).δu x,
        grad (tswFluxEnergyGrad s.u s.h s.B).δa x⟫_ℝ +
      (tswFluxEnergyGrad s.u s.h s.B).δa x *
        div (fun y ↦ b y • (tswFluxEnergyGrad s.u s.h s.B).δu y) x) ∂μ = 0)
    (h_ibp_Vb : ∫ x, (⟪(tswFluxEnergyGrad s.u s.h s.B).δu x,
        grad (fun y ↦ b y * (tswFluxEnergyGrad s.u s.h s.B).δa y) x⟫_ℝ +
      (b x * (tswFluxEnergyGrad s.u s.h s.B).δa x) *
        div (tswFluxEnergyGrad s.u s.h s.B).δu x) ∂μ = 0)
    (h_int_h : Integrable (fun x ↦
      ⟪(tswFluxEnergyGrad s.u s.h s.B).δu x,
        grad (tswFluxEnergyGrad s.u s.h s.B).δh x⟫_ℝ +
      (tswFluxEnergyGrad s.u s.h s.B).δh x *
        div (tswFluxEnergyGrad s.u s.h s.B).δu x) μ)
    (h_int_b : Integrable (fun x ↦
      ⟪b x • (tswFluxEnergyGrad s.u s.h s.B).δu x,
        grad (tswFluxEnergyGrad s.u s.h s.B).δa x⟫_ℝ +
      (tswFluxEnergyGrad s.u s.h s.B).δa x *
        div (fun y ↦ b y • (tswFluxEnergyGrad s.u s.h s.B).δu y) x) μ)
    (h_int_Vb : Integrable (fun x ↦
      ⟪(tswFluxEnergyGrad s.u s.h s.B).δu x,
        grad (fun y ↦ b y * (tswFluxEnergyGrad s.u s.h s.B).δa y) x⟫_ℝ +
      (b x * (tswFluxEnergyGrad s.u s.h s.B).δa x) *
        div (tswFluxEnergyGrad s.u s.h s.B).δu x) μ)
    (h_int_op : Integrable (fun x ↦
      ⟪(tswFluxEnergyGrad s.u s.h s.B).δu x,
        (tswCoupledOp grad div q b (tswFluxEnergyGrad s.u s.h s.B)).δu x⟫_ℝ +
      (tswFluxEnergyGrad s.u s.h s.B).δh x *
        (tswCoupledOp grad div q b (tswFluxEnergyGrad s.u s.h s.B)).δh x +
      (tswFluxEnergyGrad s.u s.h s.B).δa x *
        (tswCoupledOp grad div q b (tswFluxEnergyGrad s.u s.h s.B)).δa x) μ) :
    ∫ x, (⟪massFlux s.h s.u x, dt.dtu x⟫_ℝ +
      tswFluxBernoulli s.u s.B x * dt.dth x +
      tswFluxThermalPotential s.h x * dt.dtB x) ∂μ = 0 := by
  have hskew := tswCoupledOp_skew μ grad div q b
    (tswFluxEnergyGrad s.u s.h s.B) (tswFluxEnergyGrad s.u s.h s.B)
    h_ibp_h h_ibp_h h_ibp_b h_ibp_b h_ibp_Vb h_ibp_Vb
    h_int_h h_int_h h_int_b h_int_b h_int_Vb h_int_Vb h_int_op h_int_op
  have hself : variationalPairing μ (tswFluxEnergyGrad s.u s.h s.B)
      (tswCoupledOp grad div q b (tswFluxEnergyGrad s.u s.h s.B)) = 0 := by
    linarith
  have hpoint : ∀ x,
      (⟪massFlux s.h s.u x, dt.dtu x⟫_ℝ +
        tswFluxBernoulli s.u s.B x * dt.dth x +
        tswFluxThermalPotential s.h x * dt.dtB x) =
      -(⟪(tswFluxEnergyGrad s.u s.h s.B).δu x,
          (tswCoupledOp grad div q b (tswFluxEnergyGrad s.u s.h s.B)).δu x⟫_ℝ +
        (tswFluxEnergyGrad s.u s.h s.B).δh x *
          (tswCoupledOp grad div q b (tswFluxEnergyGrad s.u s.h s.B)).δh x +
        (tswFluxEnergyGrad s.u s.h s.B).δa x *
          (tswCoupledOp grad div q b (tswFluxEnergyGrad s.u s.h s.B)).δa x) := by
    intro x
    obtain ⟨hu_eq, hh_eq, hB_eq⟩ := hsat x
    simp only [tswFluxEnergyGrad, hu_eq, hh_eq, hB_eq, inner_neg_right, mul_neg]
    ring
  simp_rw [hpoint]
  rw [integral_neg]
  unfold variationalPairing at hself
  rw [hself, neg_zero]

/-- Chain-rule-free flux entropy conservation `d𝒮_f^{tsw}/dt = 0` (Eq. 15) for the coupled
system (Eq. 13) when `b = B / h`, using a single integration by parts without any chain rule. -/
theorem coupledTSW_entropy_conservation [MeasurableSpace Ω] (μ : Measure Ω)
    (grad : (Ω → ℝ) → (Ω → EuclideanSpace ℝ (Fin 2)))
    (div : (Ω → EuclideanSpace ℝ (Fin 2)) → (Ω → ℝ))
    (q b : Ω → ℝ) (s : TSWFluxFields Ω) (dt : TSWCoupledEvolution Ω)
    (hsat : SatisfiesCoupledTSW grad div q b s dt)
    (hbB : ∀ x, b x = s.B x / s.h x)
    (h_ibp : ∫ x, (⟪b x • massFlux s.h s.u x, grad b x⟫_ℝ +
      b x * div (fun y ↦ b y • massFlux s.h s.u y) x) ∂μ = 0) :
    ∫ x, (⟪(tswFluxEntropyGrad s.h s.B).δu x, dt.dtu x⟫_ℝ +
      (tswFluxEntropyGrad s.h s.B).δh x * dt.dth x +
      (tswFluxEntropyGrad s.h s.B).δa x * dt.dtB x) ∂μ = 0 := by
  have hpoint : ∀ x,
      (⟪(tswFluxEntropyGrad s.h s.B).δu x, dt.dtu x⟫_ℝ +
        (tswFluxEntropyGrad s.h s.B).δh x * dt.dth x +
        (tswFluxEntropyGrad s.h s.B).δa x * dt.dtB x) =
      -(1 / 2 : ℝ) * (⟪b x • massFlux s.h s.u x, grad b x⟫_ℝ +
        b x * div (fun y ↦ b y • massFlux s.h s.u y) x) := by
    intro x
    obtain ⟨_, hh_eq, hB_eq⟩ := hsat x
    have hbx : s.B x / s.h x = b x := (hbB x).symm
    have hsq : -s.B x ^ 2 / (2 * s.h x ^ 2) = -(1 / 2) * b x ^ 2 := by
      rw [← hbx]
      ring
    simp only [tswFluxEntropyGrad, tswCoupledOp, tswFluxEnergyGrad, hh_eq, hB_eq,
      inner_zero_left, hsq, hbx, inner_smul_left, RCLike.conj_to_real]
    rw [real_inner_comm (grad b x) (massFlux s.h s.u x)]
    ring
  simp_rw [hpoint]
  rw [integral_const_mul, h_ibp, mul_zero]

end CoupledSystem

section NontrivialWitness

/-- Nonzero witness velocity field `u₀(()) = [1, 2]ᵀ` on `Unit`. -/
def witnessU : Unit → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ WithLp.toLp 2 ![1, 2]

/-- Nonzero witness fluid depth `h₀(()) = 2` on `Unit`. -/
def witnessH : Unit → ℝ :=
  fun _ ↦ 2

/-- Nonzero witness material buoyancy `b₀(()) = 3` on `Unit`. -/
def witnessBMat : Unit → ℝ :=
  fun _ ↦ 3

/-- Nonzero witness density-weighted buoyancy `B₀ = h₀ b₀ = 6` on `Unit`. -/
def witnessBFlux : Unit → ℝ :=
  fun x ↦ witnessH x * witnessBMat x

/-- On `Unit`, counting measure coincides with the Dirac mass at `()`. -/
private theorem measureCount_unit_eq_dirac :
    (Measure.count : Measure Unit) = Measure.dirac () := by
  ext s _
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨⟨⟩, hx⟩
  · simp
  · have hs : s = Set.univ := Set.eq_univ_of_forall fun ⟨⟩ ↦ hx
    subst hs
    simp

/-- Concrete `[Nontrivial]` witness over `Unit` with `MeasureTheory.Measure.count` verifying
that `inner_perpCross2D_self`, energy equivalence, and entropy equivalence hold on nonzero
fields. -/
theorem witness_nontrivial_tsw_identities :
    witnessU () ≠ 0 ∧
    perpCross2D (1 / 2) (witnessU ()) ≠ 0 ∧
    ⟪witnessU (), perpCross2D (1 / 2) (witnessU ())⟫_ℝ = 0 ∧
    tswMaterialEnergy Measure.count witnessU witnessH witnessBMat = 11 ∧
    tswFluxEnergy Measure.count witnessU witnessH witnessBFlux = 11 ∧
    tswMaterialEntropy Measure.count witnessH witnessBMat = 9 ∧
    tswFluxEntropy Measure.count witnessH witnessBFlux = 9 := by
  refine ⟨?_, ?_, inner_perpCross2D_self (1 / 2) (witnessU ()), ?_, ?_, ?_, ?_⟩
  · intro h0
    have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    norm_num [witnessU] at hcoord
  · intro h0
    have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    norm_num [witnessU] at hcoord
  · simp only [tswMaterialEnergy, measureCount_unit_eq_dirac, integral_dirac,
      witnessU, witnessH, witnessBMat, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, conj_trivial]
    norm_num
  · rw [show witnessBFlux = fun x ↦ witnessH x * witnessBMat x from rfl,
      tswFluxEnergy_eq_material]
    simp only [tswMaterialEnergy, measureCount_unit_eq_dirac, integral_dirac,
      witnessU, witnessH, witnessBMat, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, conj_trivial]
    norm_num
  · simp only [tswMaterialEntropy, measureCount_unit_eq_dirac, integral_dirac,
      witnessH, witnessBMat]
    norm_num
  · rw [show witnessBFlux = fun x ↦ witnessH x * witnessBMat x from rfl,
      tswFluxEntropy_eq_material _ _ _ (fun _ ↦ by norm_num [witnessH])]
    simp only [tswMaterialEntropy, measureCount_unit_eq_dirac, integral_dirac,
      witnessH, witnessBMat]
    norm_num

end NontrivialWitness

end

end Papers.arxiv_2305_12343
