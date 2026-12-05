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

public import PaperLib.NumericalAnalysis.FiniteElement.HilbertComplex.RieszMass
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Count

/-!
# Semi-Discrete Coupled Thermal Shallow Water Equations

This module formalizes Section 2.1.2 ("Thermal shallow water equations: coupled formulation",
lines 680–809, Eqs. (31)–(36)) of `ThermalAtmos.tex`
(`arXiv:2305.12343`) using mixed compatible finite element spaces on a two-dimensional discrete
de Rham subcomplex `V₀ → V₁ → V₂` under standard Lean axioms.

## Main declarations

- `CoupledComplex2D`: conforming finite-dimensional subspaces `V₀, V₁, V₂` of essentially
  bounded `L²(μ)` functions forming a discrete subcomplex for `(curlPerp, div2D)`, together
  with discrete Riesz mass operators `M₀, M₁, M₂`, strong/weak differentials
  `D₂, D₂T, R₁, R₁T`, and weighted bilinear pairings `C₁, M₀_star, M₁_star, M₂_star, K₂`.
- `TSWCoupledDiagnostics`, `IsTSWCoupledDiagnostic`: discrete potential vorticity `q_h`,
  diagnostic variational derivatives `(F_h, Φ_h^f, T_h^f)`, and specific buoyancy `b_h'`
  satisfying `M₂_star h_h b_h' = M₂ B_h`.
- `TSWCoupledTendencies`, `IsTSWCoupledSemiDiscrete`: semi-discrete coupled thermal shallow
  water prognostic equations (31a)–(31c).
- `coupledTSW_rhs_energy_pairing_zero`, `hasDerivAt_discreteFluxEnergy_zero`: exact cancellation
  of all right-hand side terms when paired with `(F_h, Φ_h^f, T_h^f)` and exact temporal
  energy conservation `d H_{f,h}^{tsw} / dt = 0` (Eq. (32)).
- `coupledTSW_entropy_variational_identity`, `hasDerivAt_discreteCoupledEntropy`,
  `coupledTSW_entropy_dSdh_dSdB_inverse_identity`: discrete variational derivatives of
  `S_{c,h}^{tsw} = (1/2) ⟨h_h b_h', b_h'⟩` subject to `M₂_star h_h b_h' = M₂ B_h`
  (Eqs. (33a)–(33c)).
- `coupledTSW_rhs_entropy_pairing_zero`, `hasDerivAt_discreteCoupledEntropy_zero`,
  `discreteCoupledEntropy_eq_integral_sq_div`: chain-rule-free cancellation of all four
  right-hand side terms, temporal entropy conservation `d S_{c,h}^{tsw} / dt = 0` (Eq. (34)),
  and equivalence with `(1/2) ∫ B_h² / h_h dμ` under pointwise consistency.
- `coupledTSW_buoyancy_tendency_integral_zero`, `hasDerivAt_coupledTSW_totalBuoyancy_zero`,
  `coupledTSW_mass_tendency_integral_zero`, `hasDerivAt_coupledTSW_totalMass_zero`,
  `coupledTSW_vorticity_integral_eq`: global conservation of density-weighted buoyancy (Eq. (36)),
  mass, and total potential vorticity.
- `coupledComplex2DWitness`, `coupledTSWConservationWitness`: non-vacuity witness on a discrete
  measure space.

## Source correspondence

Formalizes Section 2.1.2 (`\label{sec::tsw_coupled}`, lines 680–809, Eqs. (31)–(36)) of
`ThermalAtmos.tex` (`arXiv:2305.12343`), corresponding to
`\label{eq::tsw_coupled_disc}`, and
`\label{eq::B_cons_coupled}`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2305_12343.FiniteElement
export PaperLib.FiniteElement.HilbertComplex (
  IsDiscreteSubcomplex discreteDiffL rieszMass rieszMass_apply_apply rieszMass_symm_apply
  dualDiffL dualDiffL_apply_apply dualCodiffL dualCodiffL_apply_eq_dualDiffL
  dualCodiffL_rieszMass_symm_dualCodiffL_eq_zero
  lpScalarMulDual lpScalarMulDual_apply lpScalarMulDual_symm lpScalarMulDual_right_comm
  lpVecMulDual lpVecMulDual_apply lpVecMulDual_self_adjoint lpVecMulDual_eq_lpVecDotDual
  lpVecDotDual lpVecDotDual_apply)
namespace IsDiscreteSubcomplexStep
export PaperLib.FiniteElement.HilbertComplex.IsDiscreteSubcomplexStep (of_finiteDimensional)
end IsDiscreteSubcomplexStep
end Papers.arxiv_2305_12343.FiniteElement

namespace _root_.LinearPMap
export PaperLib.FiniteElement.HilbertComplex (IsCochainPair)
export PaperLib.LinearPMap (mem_range)
end _root_.LinearPMap

public section

namespace Papers.arxiv_2305_12343

open MeasureTheory
open scoped InnerProductSpace LinearPMap ENNReal

noncomputable section

section DiscreteComplex2D

/-- Planar perpendicular product `q × v = [-q v₁, q v₀]ᵀ` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def perpVec2D (q : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-q * v 1, q * v 0]

@[simp] theorem perpVec2D_apply_zero (q : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    perpVec2D q v 0 = -q * v 1 := rfl

@[simp] theorem perpVec2D_apply_one (q : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    perpVec2D q v 1 = q * v 0 := rfl

private lemma inner_perpVec2D_self (q : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪perpVec2D q v, v⟫_ℝ = 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    perpVec2D_apply_zero, perpVec2D_apply_one]
  ring

private lemma norm_perpVec2D_le (q : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖perpVec2D q v‖ ≤ ‖q‖ * ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [perpVec2D_apply_zero, perpVec2D_apply_one, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (q * v 0), sq_nonneg (q * v 1)]

private lemma continuous_perpVec2D :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ perpVec2D p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact continuous_fst.neg.mul ((continuous_apply 1).comp
      ((PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).comp continuous_snd))
  · exact continuous_fst.mul ((continuous_apply 0).comp
      ((PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).comp continuous_snd))

private lemma memLp_two_perpVec2D {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ψ : Lp ℝ 2 μ) (v : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ)
    (hψ : MemLp (ψ : Ω → ℝ) ⊤ μ) :
    MemLp (fun x ↦ perpVec2D ((ψ : Ω → ℝ) x)
      ((v : Ω → EuclideanSpace ℝ (Fin 2)) x)) 2 μ :=
  hψ.of_bilin perpVec2D 1 (Lp.memLp v) continuous_perpVec2D
    (Filter.Eventually.of_forall fun x ↦ by
      rw [one_mul, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_mul, coe_nnNorm, coe_nnNorm]
      exact norm_perpVec2D_le _ _)

/-- Conforming finite-dimensional discrete de Rham subcomplex `V₀ → V₁ → V₂` over `(Ω, μ)` for
the 2D thermal shallow water equations, consisting of essentially bounded subspaces of `L²(μ)`
with discrete operators `curlPerp` and `div2D`. -/
structure CoupledComplex2D {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) where
  /-- Strong two-dimensional perpendicular gradient `∇⊥ : V₀ → V₁`. -/
  curlPerp : Lp ℝ 2 μ →ₗ.[ℝ] Lp (EuclideanSpace ℝ (Fin 2)) 2 μ
  /-- Strong two-dimensional divergence `∇· : V₁ → V₂`. -/
  div2D : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ →ₗ.[ℝ] Lp ℝ 2 μ
  /-- Exact cochain pair property `range(∇⊥) ≤ ker(∇·)` with closed densely defined operators. -/
  cochain : PaperLib.FiniteElement.HilbertComplex.IsCochainPair curlPerp div2D
  /-- Conforming finite element space `V₀ ⊂ H¹(Ω)` for vorticity and streamfunction. -/
  V₀ : Submodule ℝ (Lp ℝ 2 μ)
  /-- Conforming finite element space `V₁ ⊂ H(div, Ω)` for velocity and mass flux. -/
  V₁ : Submodule ℝ (Lp (EuclideanSpace ℝ (Fin 2)) 2 μ)
  /-- Conforming finite element space `V₂ ⊂ L²(Ω)` for depth, buoyancy, and pressure. -/
  V₂ : Submodule ℝ (Lp ℝ 2 μ)
  /-- Finite dimensionality of `V₀`. -/
  finiteDim₀ : FiniteDimensional ℝ V₀
  /-- Finite dimensionality of `V₁`. -/
  finiteDim₁ : FiniteDimensional ℝ V₁
  /-- Finite dimensionality of `V₂`. -/
  finiteDim₂ : FiniteDimensional ℝ V₂
  /-- Discrete subcomplex compatibility `∇⊥(V₀) ⊆ V₁` and `∇·(V₁) ⊆ V₂`. -/
  subcomplex : FiniteElement.IsDiscreteSubcomplex curlPerp div2D V₀ V₁ V₂
  /-- Essential boundedness of elements in `V₀`. -/
  memLpTop₀ : ∀ ψ : V₀, MemLp ((ψ : Lp ℝ 2 μ) : Ω → ℝ) ⊤ μ
  /-- Essential boundedness of elements in `V₁`. -/
  memLpTop₁ : ∀ v : V₁,
    MemLp ((v : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ) : Ω → EuclideanSpace ℝ (Fin 2)) ⊤ μ
  /-- Essential boundedness of elements in `V₂`. -/
  memLpTop₂ : ∀ φ : V₂, MemLp ((φ : Lp ℝ 2 μ) : Ω → ℝ) ⊤ μ

namespace CoupledComplex2D

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (C : CoupledComplex2D μ)

instance instFiniteDimensional₀ : FiniteDimensional ℝ C.V₀ := C.finiteDim₀
instance instFiniteDimensional₁ : FiniteDimensional ℝ C.V₁ := C.finiteDim₁
instance instFiniteDimensional₂ : FiniteDimensional ℝ C.V₂ := C.finiteDim₂

instance instCompleteSpace₀ : CompleteSpace C.V₀ :=
  C.subcomplex.fst.isClosed_dom.completeSpace_coe

instance instCompleteSpace₁ : CompleteSpace C.V₁ :=
  C.subcomplex.fst.isClosed_cod.completeSpace_coe

instance instCompleteSpace₂ : CompleteSpace C.V₂ :=
  C.subcomplex.snd.isClosed_cod.completeSpace_coe

/-- Discrete Riesz mass isomorphism `M₀ : V₀ ≃ₗᵢ[ℝ] StrongDual ℝ V₀`. -/
def M₀ : C.V₀ ≃ₗᵢ[ℝ] StrongDual ℝ C.V₀ := FiniteElement.rieszMass C.V₀

/-- Discrete Riesz mass isomorphism `M₁ : V₁ ≃ₗᵢ[ℝ] StrongDual ℝ V₁`. -/
def M₁ : C.V₁ ≃ₗᵢ[ℝ] StrongDual ℝ C.V₁ := FiniteElement.rieszMass C.V₁

/-- Discrete Riesz mass isomorphism `M₂ : V₂ ≃ₗᵢ[ℝ] StrongDual ℝ V₂`. -/
def M₂ : C.V₂ ≃ₗᵢ[ℝ] StrongDual ℝ C.V₂ := FiniteElement.rieszMass C.V₂

/-- Strong discrete divergence operator `D₂ : V₁ →L[ℝ] StrongDual ℝ V₂`. -/
def D₂ : C.V₁ →L[ℝ] StrongDual ℝ C.V₂ :=
  FiniteElement.dualDiffL C.cochain.isClosed_snd C.subcomplex.snd

/-- Weak discrete gradient operator `D₂ᵀ : V₂ →L[ℝ] StrongDual ℝ V₁`, adjoint to `D₂`. -/
def D₂T : C.V₂ →L[ℝ] StrongDual ℝ C.V₁ :=
  FiniteElement.dualCodiffL C.cochain.isClosed_snd C.subcomplex.snd

/-- Strong discrete perpendicular gradient operator `R₁ : V₀ →L[ℝ] StrongDual ℝ V₁`. -/
def R₁ : C.V₀ →L[ℝ] StrongDual ℝ C.V₁ :=
  FiniteElement.dualDiffL C.cochain.isClosed_fst C.subcomplex.fst

/-- Weak discrete curl operator `R₁ᵀ : V₁ →L[ℝ] StrongDual ℝ V₀`, adjoint to `R₁`. -/
def R₁T : C.V₁ →L[ℝ] StrongDual ℝ C.V₀ :=
  FiniteElement.dualCodiffL C.cochain.isClosed_fst C.subcomplex.fst

/-- Discrete Coriolis/vorticity pairing `C₁(ψ, v) := ⟨ψ × v, ·⟩` in `StrongDual ℝ V₁`. -/
def C₁ (ψ : C.V₀) (v : C.V₁) : StrongDual ℝ C.V₁ :=
  (InnerProductSpace.toDual ℝ (Lp (EuclideanSpace ℝ (Fin 2)) 2 μ)
    ((memLp_two_perpVec2D μ (ψ : Lp ℝ 2 μ) (v : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ)
      (C.memLpTop₀ ψ)).toLp _)).comp C.V₁.subtypeL

/-- Weighted mass pairing `M₀*(ψ, φ) := ⟨φ ψ, ·⟩` in `StrongDual ℝ V₀`. -/
def M₀_star (ψ : C.V₀) (φ : C.V₂) : StrongDual ℝ C.V₀ :=
  FiniteElement.lpScalarMulDual μ (φ : Lp ℝ 2 μ) (ψ : Lp ℝ 2 μ) (C.memLpTop₂ φ)

/-- Weighted vector mass pairing `M₁*(v, φ) := ⟨φ v, ·⟩` in `StrongDual ℝ V₁`. -/
def M₁_star (v : C.V₁) (φ : C.V₂) : StrongDual ℝ C.V₁ :=
  FiniteElement.lpVecMulDual μ (v : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ) (φ : Lp ℝ 2 μ)
    (C.memLpTop₂ φ)

/-- Weighted scalar mass pairing `M₂*(φ₁, φ₂) := ⟨φ₁ φ₂, ·⟩` in `StrongDual ℝ V₂`. -/
def M₂_star (φ₁ φ₂ : C.V₂) : StrongDual ℝ C.V₂ :=
  FiniteElement.lpScalarMulDual μ (φ₁ : Lp ℝ 2 μ) (φ₂ : Lp ℝ 2 μ) (C.memLpTop₂ φ₁)

/-- Vector inner-product pairing `K₂(v₁, v₂) := ⟨v₁ · v₂, ·⟩` in `StrongDual ℝ V₂`. -/
def K₂ (v₁ v₂ : C.V₁) : StrongDual ℝ C.V₂ :=
  FiniteElement.lpVecDotDual μ (v₁ : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ)
    (v₂ : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ) (C.memLpTop₁ v₁)

@[simp]
theorem M₀_apply (ψ₁ ψ₂ : C.V₀) : C.M₀ ψ₁ ψ₂ = ⟪ψ₁, ψ₂⟫_ℝ :=
  FiniteElement.rieszMass_apply_apply ψ₁ ψ₂

@[simp]
theorem M₁_apply (v₁ v₂ : C.V₁) : C.M₁ v₁ v₂ = ⟪v₁, v₂⟫_ℝ :=
  FiniteElement.rieszMass_apply_apply v₁ v₂

@[simp]
theorem M₂_apply (φ₁ φ₂ : C.V₂) : C.M₂ φ₁ φ₂ = ⟪φ₁, φ₂⟫_ℝ :=
  FiniteElement.rieszMass_apply_apply φ₁ φ₂

theorem M₁_symm_apply (ℓ : StrongDual ℝ C.V₁) (v : C.V₁) :
    ⟪C.M₁.symm ℓ, v⟫_ℝ = ℓ v :=
  FiniteElement.rieszMass_symm_apply ℓ v

theorem M₂_symm_apply (ℓ : StrongDual ℝ C.V₂) (φ : C.V₂) :
    ⟪C.M₂.symm ℓ, φ⟫_ℝ = ℓ φ :=
  FiniteElement.rieszMass_symm_apply ℓ φ

theorem D₂T_apply_eq_D₂ (φ : C.V₂) (v : C.V₁) : C.D₂T φ v = C.D₂ v φ :=
  FiniteElement.dualCodiffL_apply_eq_dualDiffL C.cochain.isClosed_snd C.subcomplex.snd φ v

theorem R₁T_apply_eq_R₁ (v : C.V₁) (ψ : C.V₀) : C.R₁T v ψ = C.R₁ ψ v :=
  FiniteElement.dualCodiffL_apply_eq_dualDiffL C.cochain.isClosed_fst C.subcomplex.fst v ψ

/-- Discrete cochain exactness `R₁ᵀ M₁⁻¹ D₂ᵀ = 0` on `V₂`. -/
theorem R₁T_M₁_symm_D₂T (φ : C.V₂) : C.R₁T (C.M₁.symm (C.D₂T φ)) = 0 :=
  FiniteElement.dualCodiffL_rieszMass_symm_dualCodiffL_eq_zero C.cochain C.subcomplex φ

/-- Pointwise integral evaluation of `C₁ ψ v w`. -/
theorem C₁_apply (ψ : C.V₀) (v w : C.V₁) :
    C.C₁ ψ v w = ∫ x, ⟪perpVec2D (((ψ : Lp ℝ 2 μ) : Ω → ℝ) x)
      (((v : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ) : Ω → EuclideanSpace ℝ (Fin 2)) x),
      (((w : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ) : Ω → EuclideanSpace ℝ (Fin 2)) x)⟫_ℝ ∂μ := by
  change InnerProductSpace.toDual ℝ (Lp (EuclideanSpace ℝ (Fin 2)) 2 μ)
    ((memLp_two_perpVec2D μ (ψ : Lp ℝ 2 μ) (v : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ)
      (C.memLpTop₀ ψ)).toLp _) (w : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ) = _
  rw [InnerProductSpace.toDual_apply_apply, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_two_perpVec2D μ (ψ : Lp ℝ 2 μ)
    (v : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ) (C.memLpTop₀ ψ)).coeFn_toLp] with x hx
  simp [hx]

/-- Orthogonality `C₁(q_h, F_h)(F_h) = 0` of the discrete perpendicular vorticity term. -/
@[simp]
theorem C₁_self (ψ : C.V₀) (v : C.V₁) : C.C₁ ψ v v = 0 := by
  rw [C₁_apply]
  refine (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)).trans (integral_zero Ω ℝ)
  exact inner_perpVec2D_self _ _

@[simp]
theorem M₀_star_apply (ψ : C.V₀) (φ : C.V₂) (χ : C.V₀) :
    C.M₀_star ψ φ χ =
      ∫ x, ((φ : Lp ℝ 2 μ) x * (ψ : Lp ℝ 2 μ) x) * (χ : Lp ℝ 2 μ) x ∂μ :=
  FiniteElement.lpScalarMulDual_apply μ _ _ _ χ

@[simp]
theorem M₁_star_apply (v : C.V₁) (φ : C.V₂) (w : C.V₁) :
    C.M₁_star v φ w =
      ∫ x, ⟪(φ : Lp ℝ 2 μ) x • (v : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ) x,
        (w : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ) x⟫_ℝ ∂μ :=
  FiniteElement.lpVecMulDual_apply μ _ _ _ w

@[simp]
theorem M₂_star_apply (φ₁ φ₂ φ₃ : C.V₂) :
    C.M₂_star φ₁ φ₂ φ₃ =
      ∫ x, ((φ₁ : Lp ℝ 2 μ) x * (φ₂ : Lp ℝ 2 μ) x) * (φ₃ : Lp ℝ 2 μ) x ∂μ :=
  FiniteElement.lpScalarMulDual_apply μ _ _ _ φ₃

@[simp]
theorem K₂_apply (v₁ v₂ : C.V₁) (φ : C.V₂) :
    C.K₂ v₁ v₂ φ =
      ∫ x, ⟪(v₁ : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ) x,
        (v₂ : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ) x⟫_ℝ * (φ : Lp ℝ 2 μ) x ∂μ :=
  FiniteElement.lpVecDotDual_apply μ _ _ _ φ

theorem M₁_star_self_adjoint (φ : C.V₂) (v w : C.V₁) :
    C.M₁_star v φ w = C.M₁_star w φ v :=
  FiniteElement.lpVecMulDual_self_adjoint μ (φ : Lp ℝ 2 μ) (C.memLpTop₂ φ) v w

theorem M₁_star_eq_K₂ (v w : C.V₁) (φ : C.V₂) :
    C.M₁_star v φ w = C.K₂ v w φ :=
  FiniteElement.lpVecMulDual_eq_lpVecDotDual μ (v : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ)
    (C.memLpTop₁ v) w φ (C.memLpTop₂ φ)

theorem K₂_comm (v w : C.V₁) (φ : C.V₂) :
    C.K₂ v w φ = C.K₂ w v φ := by
  rw [K₂_apply, K₂_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [real_inner_comm]

theorem M₂_star_comm (a b c : C.V₂) :
    C.M₂_star a b c = C.M₂_star b a c :=
  FiniteElement.lpScalarMulDual_symm μ (a : Lp ℝ 2 μ) (b : Lp ℝ 2 μ)
    (C.memLpTop₂ a) (C.memLpTop₂ b) c

theorem M₂_star_right_comm (a b c : C.V₂) :
    C.M₂_star a b c = C.M₂_star a c b :=
  FiniteElement.lpScalarMulDual_right_comm μ (a : Lp ℝ 2 μ) (C.memLpTop₂ a) b c

end CoupledComplex2D

end DiscreteComplex2D

section CoupledFormulation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Diagnostic fields `(q_h, F_h, Φ_h^f, T_h^f, b_h', f_h)` for the semi-discrete coupled
thermal shallow water equations. -/
structure TSWCoupledDiagnostics (C : CoupledComplex2D μ) where
  /-- Discrete potential vorticity `q_h ∈ V₀`. -/
  q_h : C.V₀
  /-- Discrete mass flux `F_h ∈ V₁`. -/
  F_h : C.V₁
  /-- Discrete flux-form Bernoulli potential `Φ_h^f ∈ V₂`. -/
  Phi_f : C.V₂
  /-- Discrete flux-form temperature potential `T_h^f ∈ V₂`. -/
  T_f : C.V₂
  /-- Discrete specific buoyancy `b_h' ∈ V₂` defined via `M₂_star h_h b_h' = M₂ B_h`. -/
  b_prime : C.V₂
  /-- Discrete Coriolis parameter `f_h ∈ V₀`. -/
  f_h : C.V₀

/-- Semi-discrete time tendencies `(du_h/dt, dh_h/dt, dB_h/dt)` in `V₁ × V₂ × V₂`. -/
structure TSWCoupledTendencies (C : CoupledComplex2D μ) where
  /-- Velocity tendency `du_h/dt ∈ V₁`. -/
  u_t : C.V₁
  /-- Depth tendency `dh_h/dt ∈ V₂`. -/
  h_t : C.V₂
  /-- Density-weighted buoyancy tendency `dB_h/dt ∈ V₂`. -/
  B_t : C.V₂

/-- Diagnostic relations (Eqs. (23a), (23b), (23d), (23f), and (24a)) linking
`(q_h, F_h, Φ_h^f, T_h^f, b_h')` to prognostic states `(u_h, h_h, B_h)`. -/
def IsTSWCoupledDiagnostic (C : CoupledComplex2D μ)
    (u_h : C.V₁) (h_h B_h : C.V₂) (diag : TSWCoupledDiagnostics C) : Prop :=
  C.M₀_star diag.q_h h_h = -C.R₁T u_h + C.M₀ diag.f_h ∧
  C.M₁ diag.F_h = C.M₁_star u_h h_h ∧
  C.M₂ diag.Phi_f = (1 / 2 : ℝ) • C.K₂ u_h u_h + (1 / 2 : ℝ) • C.M₂ B_h ∧
  C.M₂ diag.T_f = (1 / 2 : ℝ) • C.M₂ h_h ∧
  C.M₂_star h_h diag.b_prime = C.M₂ B_h

@[simp]
theorem isTSWCoupledDiagnostic_iff (C : CoupledComplex2D μ)
    (u_h : C.V₁) (h_h B_h : C.V₂) (diag : TSWCoupledDiagnostics C) :
    IsTSWCoupledDiagnostic C u_h h_h B_h diag ↔
      C.M₀_star diag.q_h h_h = -C.R₁T u_h + C.M₀ diag.f_h ∧
      C.M₁ diag.F_h = C.M₁_star u_h h_h ∧
      C.M₂ diag.Phi_f = (1 / 2 : ℝ) • C.K₂ u_h u_h + (1 / 2 : ℝ) • C.M₂ B_h ∧
      C.M₂ diag.T_f = (1 / 2 : ℝ) • C.M₂ h_h ∧
      C.M₂_star h_h diag.b_prime = C.M₂ B_h :=
  Iff.rfl

/-- Semi-discrete coupled thermal shallow water equations (Eqs. (31a)–(31c)). -/
def IsTSWCoupledSemiDiscrete (C : CoupledComplex2D μ)
    (h_h : C.V₂) (diag : TSWCoupledDiagnostics C) (tend : TSWCoupledTendencies C) : Prop :=
  C.M₁ tend.u_t =
    -C.C₁ diag.q_h diag.F_h + C.D₂T diag.Phi_f
      + (1 / 4 : ℝ) • C.M₁_star (C.M₁.symm (C.D₂T h_h)) diag.b_prime
      + (1 / 4 : ℝ) • C.D₂T (C.M₂.symm (C.M₂_star diag.b_prime h_h))
      - (1 / 4 : ℝ) • C.M₁_star (C.M₁.symm (C.D₂T diag.b_prime)) h_h ∧
  C.M₂ tend.h_t = -C.D₂ diag.F_h ∧
  C.M₂ tend.B_t =
    -(1 / 2 : ℝ) • C.D₂ (C.M₁.symm (C.M₁_star diag.F_h diag.b_prime))
      - (1 / 2 : ℝ) • C.M₂_star diag.b_prime (C.M₂.symm (C.D₂ diag.F_h))
      + (1 / 2 : ℝ) • C.K₂ (C.M₁.symm (C.D₂T diag.b_prime)) diag.F_h

@[simp]
theorem isTSWCoupledSemiDiscrete_iff (C : CoupledComplex2D μ)
    (h_h : C.V₂) (diag : TSWCoupledDiagnostics C) (tend : TSWCoupledTendencies C) :
    IsTSWCoupledSemiDiscrete C h_h diag tend ↔
      C.M₁ tend.u_t =
        -C.C₁ diag.q_h diag.F_h + C.D₂T diag.Phi_f
          + (1 / 4 : ℝ) • C.M₁_star (C.M₁.symm (C.D₂T h_h)) diag.b_prime
          + (1 / 4 : ℝ) • C.D₂T (C.M₂.symm (C.M₂_star diag.b_prime h_h))
          - (1 / 4 : ℝ) • C.M₁_star (C.M₁.symm (C.D₂T diag.b_prime)) h_h ∧
      C.M₂ tend.h_t = -C.D₂ diag.F_h ∧
      C.M₂ tend.B_t =
        -(1 / 2 : ℝ) • C.D₂ (C.M₁.symm (C.M₁_star diag.F_h diag.b_prime))
          - (1 / 2 : ℝ) • C.M₂_star diag.b_prime (C.M₂.symm (C.D₂ diag.F_h))
          + (1 / 2 : ℝ) • C.K₂ (C.M₁.symm (C.D₂T diag.b_prime)) diag.F_h :=
  Iff.rfl

/-- Discrete flux-form total energy `H_{f,h}^{tsw} = (1/2) ⟨h_h u_h, u_h⟩ + (1/2) ⟨h_h, B_h⟩`. -/
def discreteFluxEnergy (C : CoupledComplex2D μ) (u_h : C.V₁) (h_h B_h : C.V₂) : ℝ :=
  (1 / 2 : ℝ) * C.M₁_star u_h h_h u_h + (1 / 2 : ℝ) * C.M₂ h_h B_h

/-- Discrete coupled entropy `S_{c,h}^{tsw} = (1/2) ⟨h_h b_h', b_h'⟩`. -/
def discreteCoupledEntropy (C : CoupledComplex2D μ) (h_h b_prime : C.V₂) : ℝ :=
  (1 / 2 : ℝ) * C.M₂_star h_h b_prime b_prime

end CoupledFormulation

section ContinuousMultilinearHelpers

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma hasDerivAt_trilinear_finDim {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [FiniteDimensional ℝ E₃]
    (T : E₁ →ₗ[ℝ] E₂ →ₗ[ℝ] E₃ →ₗ[ℝ] ℝ)
    {x : ℝ → E₁} {dx : E₁} {y : ℝ → E₂} {dy : E₂} {z : ℝ → E₃} {dz : E₃} {t : ℝ}
    (hx : HasDerivAt x dx t) (hy : HasDerivAt y dy t) (hz : HasDerivAt z dz t) :
    HasDerivAt (fun τ ↦ T (x τ) (y τ) (z τ))
      (T dx (y t) (z t) + T (x t) dy (z t) + T (x t) (y t) dz) t := by
  let g₁ (a : E₁) : E₂ →ₗ[ℝ] (E₃ →L[ℝ] ℝ) :=
    { toFun := fun b ↦ (T a b).toContinuousLinearMap
      map_add' := fun b₁ b₂ ↦ by ext c; simp
      map_smul' := fun (r : ℝ) b ↦ by ext c; simp }
  let f₁ : E₁ →ₗ[ℝ] (E₂ →L[ℝ] E₃ →L[ℝ] ℝ) :=
    { toFun := fun a ↦ (g₁ a).toContinuousLinearMap
      map_add' := fun a₁ a₂ ↦ by ext b c; simp [g₁]
      map_smul' := fun (r : ℝ) a ↦ by ext b c; simp [g₁] }
  let L₁ : E₁ →L[ℝ] (E₂ →L[ℝ] E₃ →L[ℝ] ℝ) := f₁.toContinuousLinearMap
  have h1 : HasDerivAt (fun τ ↦ L₁ (x τ)) (L₁ dx) t := L₁.hasFDerivAt.comp_hasDerivAt t hx
  have h2 : HasDerivAt (fun τ ↦ L₁ (x τ) (y τ)) (L₁ dx (y t) + L₁ (x t) dy) t :=
    h1.clm_apply hy
  have h3 : HasDerivAt (fun τ ↦ L₁ (x τ) (y τ) (z τ))
      ((L₁ dx (y t) + L₁ (x t) dy) (z t) + L₁ (x t) (y t) dz) t :=
    h2.clm_apply hz
  simpa [L₁, f₁, g₁, add_assoc] using h3

private lemma hasDerivAt_bilinear_finDim {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (B : E₁ →ₗ[ℝ] E₂ →ₗ[ℝ] ℝ)
    {x : ℝ → E₁} {dx : E₁} {y : ℝ → E₂} {dy : E₂} {t : ℝ}
    (hx : HasDerivAt x dx t) (hy : HasDerivAt y dy t) :
    HasDerivAt (fun τ ↦ B (x τ) (y τ)) (B dx (y t) + B (x t) dy) t := by
  let L : E₁ →L[ℝ] (E₂ →L[ℝ] ℝ) :=
    ({ toFun := fun a ↦ (B a).toContinuousLinearMap
       map_add' := fun a₁ a₂ ↦ by ext b; simp
       map_smul' := fun (r : ℝ) a ↦ by ext b; simp } :
      E₁ →ₗ[ℝ] (E₂ →L[ℝ] ℝ)).toContinuousLinearMap
  have h1 : HasDerivAt (fun τ ↦ L (x τ)) (L dx) t := L.hasFDerivAt.comp_hasDerivAt t hx
  exact h1.clm_apply hy

private def kineticTrilinear (C : CoupledComplex2D μ) :
    C.V₁ →ₗ[ℝ] C.V₁ →ₗ[ℝ] C.V₂ →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦
        { toFun := fun h ↦ C.M₁_star u h v
          map_add' := fun h₁ h₂ ↦ by
            rw [C.M₁_star_eq_K₂, C.M₁_star_eq_K₂, C.M₁_star_eq_K₂, map_add]
          map_smul' := fun r h ↦ by
            change C.M₁_star u (r • h) v = r * C.M₁_star u h v
            rw [C.M₁_star_eq_K₂, C.M₁_star_eq_K₂, map_smul, smul_eq_mul] }
      map_add' := fun v₁ v₂ ↦ by
        ext h
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [C.M₁_star_self_adjoint h u (v₁ + v₂), C.M₁_star_self_adjoint h u v₁,
          C.M₁_star_self_adjoint h u v₂, C.M₁_star_self_adjoint h (v₁ + v₂) u,
          C.M₁_star_self_adjoint h v₁ u, C.M₁_star_self_adjoint h v₂ u, map_add]
      map_smul' := fun r v ↦ by
        ext h
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          smul_eq_mul]
        rw [C.M₁_star_self_adjoint h u (r • v), C.M₁_star_self_adjoint h u v,
          C.M₁_star_self_adjoint h (r • v) u, C.M₁_star_self_adjoint h v u, map_smul, smul_eq_mul] }
  map_add' u₁ u₂ := by
    ext v h
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [C.M₁_star_self_adjoint h (u₁ + u₂) v, map_add,
      C.M₁_star_self_adjoint h u₁ v, C.M₁_star_self_adjoint h u₂ v]
  map_smul' r u := by
    ext v h
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      smul_eq_mul]
    rw [C.M₁_star_self_adjoint h (r • u) v, map_smul, smul_eq_mul,
      C.M₁_star_self_adjoint h u v]

private def entropyTrilinear (C : CoupledComplex2D μ) :
    C.V₂ →ₗ[ℝ] C.V₂ →ₗ[ℝ] C.V₂ →ₗ[ℝ] ℝ where
  toFun a :=
    { toFun := fun b ↦
        { toFun := fun c ↦ C.M₂_star a b c
          map_add' := fun c₁ c₂ ↦ map_add (C.M₂_star a b) c₁ c₂
          map_smul' := fun r c ↦ map_smul (C.M₂_star a b) r c }
      map_add' := fun b₁ b₂ ↦ by
        ext c
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [C.M₂_star_right_comm a (b₁ + b₂) c, map_add,
          C.M₂_star_right_comm a b₁ c, C.M₂_star_right_comm a b₂ c]
      map_smul' := fun r b ↦ by
        ext c
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          smul_eq_mul]
        rw [C.M₂_star_right_comm a (r • b) c, map_smul, smul_eq_mul,
          C.M₂_star_right_comm a b c] }
  map_add' a₁ a₂ := by
    ext b c
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [C.M₂_star_comm (a₁ + a₂) b c, C.M₂_star_right_comm b (a₁ + a₂) c, map_add,
      ← C.M₂_star_right_comm b a₁ c, C.M₂_star_comm b a₁ c,
      ← C.M₂_star_right_comm b a₂ c, C.M₂_star_comm b a₂ c]
  map_smul' r a := by
    ext b c
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      smul_eq_mul]
    rw [C.M₂_star_comm (r • a) b c, C.M₂_star_right_comm b (r • a) c, map_smul, smul_eq_mul,
      ← C.M₂_star_right_comm b a c, C.M₂_star_comm b a c]

end ContinuousMultilinearHelpers

section ConservationTheorems

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Theorem 1a (Exact Discrete Coupled Energy Cancellation, Eq. (32))**:
Pairing the right-hand sides of the semi-discrete coupled thermal shallow water equations
(31a)–(31c) with `(F_h, Φ_h^f, T_h^f)` yields exact cancellation of all nine terms whenever
`M₂ T_h^f = (1/2) M₂ h_h`. -/
theorem coupledTSW_rhs_energy_pairing_zero (C : CoupledComplex2D μ)
    (h_h : C.V₂) (diag : TSWCoupledDiagnostics C) (tend : TSWCoupledTendencies C)
    (hTf : C.M₂ diag.T_f = (1 / 2 : ℝ) • C.M₂ h_h)
    (hstep : IsTSWCoupledSemiDiscrete C h_h diag tend) :
    C.M₁ tend.u_t diag.F_h + C.M₂ tend.h_t diag.Phi_f + C.M₂ tend.B_t diag.T_f = 0 := by
  have hTf_eq : diag.T_f = (1 / 2 : ℝ) • h_h :=
    C.M₂.injective (by rw [hTf, map_smul])
  obtain ⟨hu, hh, hB⟩ := hstep
  rw [hu, hh, hB]
  simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul, C.C₁_self,
    neg_zero, zero_add]
  have h1 : C.D₂T diag.Phi_f diag.F_h = C.D₂ diag.F_h diag.Phi_f :=
    C.D₂T_apply_eq_D₂ diag.Phi_f diag.F_h
  have h2 : C.M₁_star (C.M₁.symm (C.D₂T h_h)) diag.b_prime diag.F_h =
      C.D₂ (C.M₁.symm (C.M₁_star diag.F_h diag.b_prime)) diag.T_f * 2 := by
    rw [hTf_eq, map_smul, smul_eq_mul, C.M₁_star_self_adjoint,
      ← C.M₁_symm_apply (C.M₁_star diag.F_h diag.b_prime), real_inner_comm,
      C.M₁_symm_apply, C.D₂T_apply_eq_D₂]
    ring
  have h3 : C.D₂T (C.M₂.symm (C.M₂_star diag.b_prime h_h)) diag.F_h =
      C.M₂_star diag.b_prime (C.M₂.symm (C.D₂ diag.F_h)) diag.T_f * 2 := by
    rw [hTf_eq, map_smul, smul_eq_mul, C.D₂T_apply_eq_D₂, ← C.M₂_symm_apply, real_inner_comm,
      C.M₂_symm_apply, C.M₂_star_right_comm]
    ring
  have h4 : C.M₁_star (C.M₁.symm (C.D₂T diag.b_prime)) h_h diag.F_h =
      C.K₂ (C.M₁.symm (C.D₂T diag.b_prime)) diag.F_h diag.T_f * 2 := by
    rw [hTf_eq, map_smul, smul_eq_mul, C.M₁_star_eq_K₂]
    ring
  linarith

/-- **Theorem 1b (Exact Temporal Energy Conservation, Eq. (32))**:
Along any differentiable semi-discrete solution `(u_h(t), h_h(t), B_h(t))` of the coupled
thermal shallow water equations (31a)–(31c) with diagnostic relations (23b), (23d), (23f),
the discrete flux-form energy `H_{f,h}^{tsw}` has zero time derivative. -/
theorem hasDerivAt_discreteFluxEnergy_zero (C : CoupledComplex2D μ)
    {u_h : ℝ → C.V₁} {h_h B_h : ℝ → C.V₂}
    {u_t : C.V₁} {h_t B_t : C.V₂} {t : ℝ}
    (hu : HasDerivAt u_h u_t t) (hh : HasDerivAt h_h h_t t) (hB : HasDerivAt B_h B_t t)
    (diag : TSWCoupledDiagnostics C)
    (hdiag : IsTSWCoupledDiagnostic C (u_h t) (h_h t) (B_h t) diag)
    (hstep : IsTSWCoupledSemiDiscrete C (h_h t) diag ⟨u_t, h_t, B_t⟩) :
    HasDerivAt (fun s ↦ discreteFluxEnergy C (u_h s) (h_h s) (B_h s)) 0 t := by
  have hkin : HasDerivAt (fun s ↦ kineticTrilinear C (u_h s) (u_h s) (h_h s))
      (kineticTrilinear C u_t (u_h t) (h_h t) +
        kineticTrilinear C (u_h t) u_t (h_h t) +
        kineticTrilinear C (u_h t) (u_h t) h_t) t :=
    hasDerivAt_trilinear_finDim (kineticTrilinear C) hu hu hh
  have hpot : HasDerivAt (fun s ↦ ⟪h_h s, B_h s⟫_ℝ) (⟪h_h t, B_t⟫_ℝ + ⟪h_t, B_h t⟫_ℝ) t :=
    hh.inner ℝ hB
  have htot := (hkin.const_mul (1 / 2 : ℝ)).add (hpot.const_mul (1 / 2 : ℝ))
  obtain ⟨_, hF, hPhi, hTf, _⟩ := hdiag
  have hrhs := coupledTSW_rhs_energy_pairing_zero C (h_h t) diag ⟨u_t, h_t, B_t⟩ hTf hstep
  have hderiv_eq :
      (1 / 2 : ℝ) * (kineticTrilinear C u_t (u_h t) (h_h t) +
        kineticTrilinear C (u_h t) u_t (h_h t) +
        kineticTrilinear C (u_h t) (u_h t) h_t) +
      (1 / 2 : ℝ) * (⟪h_h t, B_t⟫_ℝ + ⟪h_t, B_h t⟫_ℝ) = 0 := by
    change (1 / 2 : ℝ) * (C.M₁_star u_t (h_h t) (u_h t) +
        C.M₁_star (u_h t) (h_h t) u_t + C.M₁_star (u_h t) h_t (u_h t)) +
      (1 / 2 : ℝ) * (⟪h_h t, B_t⟫_ℝ + ⟪h_t, B_h t⟫_ℝ) = 0
    have hk1 : C.M₁_star u_t (h_h t) (u_h t) = C.M₁ u_t diag.F_h := by
      rw [C.M₁_star_self_adjoint, ← hF, C.M₁_apply, real_inner_comm, ← C.M₁_apply]
    have hk2 : C.M₁_star (u_h t) (h_h t) u_t = C.M₁ u_t diag.F_h := by
      rw [← hF, C.M₁_apply, real_inner_comm, ← C.M₁_apply]
    have hk3 : C.M₁_star (u_h t) h_t (u_h t) = C.K₂ (u_h t) (u_h t) h_t := by
      rw [C.M₁_star_eq_K₂]
    have hp1 : ⟪h_t, B_h t⟫_ℝ = C.M₂ (B_h t) h_t := by
      rw [C.M₂_apply, real_inner_comm]
    have hp2 : ⟪h_h t, B_t⟫_ℝ = C.M₂ B_t diag.T_f * 2 := by
      rw [← C.M₂_apply]
      have hTf_app := congrArg (fun ℓ : StrongDual ℝ C.V₂ ↦ ℓ B_t) hTf
      simp only [smul_apply, smul_eq_mul] at hTf_app
      have hM2_symm : C.M₂ B_t diag.T_f = C.M₂ diag.T_f B_t := by
        rw [C.M₂_apply, real_inner_comm, ← C.M₂_apply]
      linarith
    have hPhi_app := congrArg (fun ℓ : StrongDual ℝ C.V₂ ↦ ℓ h_t) hPhi
    simp only [add_apply, smul_apply, smul_eq_mul] at hPhi_app
    have hPhi_symm : C.M₂ diag.Phi_f h_t = C.M₂ h_t diag.Phi_f := by
      rw [C.M₂_apply, real_inner_comm, ← C.M₂_apply]
    linarith
  have htot' : HasDerivAt (fun s ↦ discreteFluxEnergy C (u_h s) (h_h s) (B_h s))
      ((1 / 2 : ℝ) * (kineticTrilinear C u_t (u_h t) (h_h t) +
        kineticTrilinear C (u_h t) u_t (h_h t) +
        kineticTrilinear C (u_h t) (u_h t) h_t) +
      (1 / 2 : ℝ) * (⟪h_h t, B_t⟫_ℝ + ⟪h_t, B_h t⟫_ℝ)) t := by
    convert htot using 1
    ext s
    rfl
  rwa [hderiv_eq] at htot'

/-- **Theorem 2a (Algebraic Variational Identity for Discrete Coupled Entropy, Eqs. (33a)–(33c))**:
For any linearized perturbation `(δu, δh, δB, δb')` satisfying the linearized buoyancy
constraint `M₂_star δh b_h' + M₂_star h_h δb' = M₂ δB`, the directional variation of
`S_{c,h}^{tsw} = (1/2) ⟨h_h b_h', b_h'⟩` equals the pairing of `(δu, δh, δB)` with the
variational derivatives `(0, -(1/2) M₂_star b_h' b_h', M₂ b_h')`. -/
theorem coupledTSW_entropy_variational_identity (C : CoupledComplex2D μ)
    (h_h b_prime : C.V₂) (δu : C.V₁) (δh δB δb' : C.V₂)
    (hlin : C.M₂_star δh b_prime + C.M₂_star h_h δb' = C.M₂ δB) :
    (1 / 2 : ℝ) * (C.M₂_star δh b_prime b_prime + C.M₂_star h_h δb' b_prime +
      C.M₂_star h_h b_prime δb') =
    (0 : StrongDual ℝ C.V₁) δu +
      (-(1 / 2 : ℝ) • C.M₂_star b_prime b_prime) δh +
      (C.M₂ b_prime) δB := by
  have hlin_app := congrArg (fun ℓ : StrongDual ℝ C.V₂ ↦ ℓ b_prime) hlin
  simp only [add_apply] at hlin_app
  have h1 : C.M₂_star δh b_prime b_prime = C.M₂_star b_prime b_prime δh := by
    rw [C.M₂_star_comm, C.M₂_star_right_comm]
  have h2 : C.M₂_star h_h δb' b_prime = C.M₂_star h_h b_prime δb' :=
    C.M₂_star_right_comm h_h δb' b_prime
  have h3 : C.M₂ δB b_prime = C.M₂ b_prime δB := by
    rw [C.M₂_apply, real_inner_comm, ← C.M₂_apply]
  simp only [zero_apply, smul_apply, smul_eq_mul, zero_add]
  linarith

/-- **Theorem 2b (Differentiable Variation of Discrete Coupled Entropy, Eqs. (33a)–(33c))**:
Along any differentiable path `(u(s), h(s), B(s), b'(s))` with
`M₂_star (h s) (b' s) = M₂ (B s)`, the time derivative of `S_{c,h}^{tsw}(h(s), b'(s))`
is given by pairing `(du/dt, dh/dt, dB/dt)` with `(0, -(1/2) M₂_star b_h' b_h', M₂ b_h')`. -/
theorem hasDerivAt_discreteCoupledEntropy (C : CoupledComplex2D μ)
    {u_h : ℝ → C.V₁} {h_h B_h b_prime : ℝ → C.V₂}
    {δu : C.V₁} {δh δB δb' : C.V₂} {t : ℝ}
    (hu : HasDerivAt u_h δu t) (hh : HasDerivAt h_h δh t)
    (hB : HasDerivAt B_h δB t) (hb : HasDerivAt b_prime δb' t)
    (hcons : ∀ s, C.M₂_star (h_h s) (b_prime s) = C.M₂ (B_h s)) :
    HasDerivAt (fun s ↦ discreteCoupledEntropy C (h_h s) (b_prime s))
      ((0 : StrongDual ℝ C.V₁) δu +
        (-(1 / 2 : ℝ) • C.M₂_star (b_prime t) (b_prime t)) δh +
        (C.M₂ (b_prime t)) δB) t := by
  have _ := hu
  have hlin_path : HasDerivAt
      (fun s ↦ entropyTrilinear C (h_h s) (b_prime s) (b_prime t))
      (entropyTrilinear C δh (b_prime t) (b_prime t) +
        entropyTrilinear C (h_h t) δb' (b_prime t) +
        entropyTrilinear C (h_h t) (b_prime t) 0) t :=
    hasDerivAt_trilinear_finDim (entropyTrilinear C) hh hb (hasDerivAt_const t (b_prime t))
  have hrel_eq : (fun s ↦ entropyTrilinear C (h_h s) (b_prime s) (b_prime t)) =
      fun s ↦ ⟪B_h s, b_prime t⟫_ℝ := by
    ext s
    change C.M₂_star (h_h s) (b_prime s) (b_prime t) = ⟪B_h s, b_prime t⟫_ℝ
    rw [hcons s, C.M₂_apply]
  rw [hrel_eq] at hlin_path
  have hB_path : HasDerivAt (fun s ↦ ⟪B_h s, b_prime t⟫_ℝ)
      (⟪B_h t, 0⟫_ℝ + ⟪δB, b_prime t⟫_ℝ) t :=
    hB.inner ℝ (hasDerivAt_const t (b_prime t))
  have hlin_bp : C.M₂_star δh (b_prime t) (b_prime t) +
      C.M₂_star (h_h t) δb' (b_prime t) = C.M₂ δB (b_prime t) := by
    have huniq := hlin_path.unique hB_path
    change C.M₂_star δh (b_prime t) (b_prime t) + C.M₂_star (h_h t) δb' (b_prime t) +
      C.M₂_star (h_h t) (b_prime t) 0 = ⟪B_h t, 0⟫_ℝ + ⟪δB, b_prime t⟫_ℝ at huniq
    rw [map_zero, add_zero, inner_zero_right, zero_add, ← C.M₂_apply] at huniq
    exact huniq
  have hS_raw := (hasDerivAt_trilinear_finDim (entropyTrilinear C) hh hb hb).const_mul (1 / 2 : ℝ)
  have hS_deriv :
      (1 / 2 : ℝ) * (entropyTrilinear C δh (b_prime t) (b_prime t) +
        entropyTrilinear C (h_h t) δb' (b_prime t) +
        entropyTrilinear C (h_h t) (b_prime t) δb') =
      (0 : StrongDual ℝ C.V₁) δu +
        (-(1 / 2 : ℝ) • C.M₂_star (b_prime t) (b_prime t)) δh +
        (C.M₂ (b_prime t)) δB := by
    change (1 / 2 : ℝ) * (C.M₂_star δh (b_prime t) (b_prime t) +
        C.M₂_star (h_h t) δb' (b_prime t) + C.M₂_star (h_h t) (b_prime t) δb') = _
    have h1 : C.M₂_star δh (b_prime t) (b_prime t) =
        C.M₂_star (b_prime t) (b_prime t) δh := by
      rw [C.M₂_star_comm, C.M₂_star_right_comm]
    have h2 : C.M₂_star (h_h t) δb' (b_prime t) =
        C.M₂_star (h_h t) (b_prime t) δb' :=
      C.M₂_star_right_comm (h_h t) δb' (b_prime t)
    have h3 : C.M₂ δB (b_prime t) = C.M₂ (b_prime t) δB := by
      rw [C.M₂_apply, real_inner_comm, ← C.M₂_apply]
    simp only [zero_apply, smul_apply, smul_eq_mul, zero_add]
    linarith
  rw [hS_deriv] at hS_raw
  exact hS_raw

/-- **Theorem 2c (Explicit Inverse-Operator Forms of `δS_{c,h}^{tsw}/δh_h` and
`δS_{c,h}^{tsw}/δB_h`, Eqs. (33b)–(33c))**:
When `M₂_star h_h : V₂ → StrongDual ℝ V₂` admits a left inverse `invMh : StrongDual ℝ V₂ → V₂`
(`invMh (M₂_star h_h v) = v`), and when `B_h = h_h b_h'` and `b_sq = (b_h')² ∈ V₂` almost
everywhere (so `M₂_star B_h b_h' = M₂_star h_h b_sq` and `M₂ b_sq = M₂_star b_h' b_h'`), the
inverse-operator expressions in Eqs. (33b)–(33c) simplify to `-(1/2) M₂_star b_h' b_h'` and
`M₂ b_h'`, respectively. -/
theorem coupledTSW_entropy_dSdh_dSdB_inverse_identity (C : CoupledComplex2D μ)
    (h_h B_h b_prime b_sq : C.V₂) (invMh : StrongDual ℝ C.V₂ → C.V₂)
    (hleft : ∀ v : C.V₂, invMh (C.M₂_star h_h v) = v)
    (hB_pt : ∀ᵐ x ∂μ, ((B_h : Lp ℝ 2 μ) : Ω → ℝ) x =
      ((h_h : Lp ℝ 2 μ) : Ω → ℝ) x * ((b_prime : Lp ℝ 2 μ) : Ω → ℝ) x)
    (hb_sq_pt : ∀ᵐ x ∂μ, ((b_sq : Lp ℝ 2 μ) : Ω → ℝ) x =
      ((b_prime : Lp ℝ 2 μ) : Ω → ℝ) x * ((b_prime : Lp ℝ 2 μ) : Ω → ℝ) x) :
    (1 / 2 : ℝ) • C.M₂_star b_prime b_prime -
      C.M₂ (invMh (C.M₂_star B_h (invMh (C.M₂_star h_h b_prime)))) =
      -(1 / 2 : ℝ) • C.M₂_star b_prime b_prime ∧
    C.M₂ (invMh (C.M₂_star h_h b_prime)) = C.M₂ b_prime := by
  have hM2_bsq : C.M₂ b_sq = C.M₂_star b_prime b_prime := by
    ext c
    rw [C.M₂_apply, Submodule.coe_inner, MeasureTheory.L2.inner_def, C.M₂_star_apply]
    refine integral_congr_ae ?_
    filter_upwards [hb_sq_pt] with x hx
    simp only [RCLike.inner_apply, conj_trivial, hx]
    ring
  have hstar_eq : C.M₂_star B_h b_prime = C.M₂_star h_h b_sq := by
    ext c
    rw [C.M₂_star_apply, C.M₂_star_apply]
    refine integral_congr_ae ?_
    filter_upwards [hB_pt, hb_sq_pt] with x hxB hxsq
    rw [hxB, hxsq]
    ring
  rw [hleft b_prime, hstar_eq, hleft b_sq, hM2_bsq]
  refine ⟨?_, rfl⟩
  ext c
  simp only [sub_apply, smul_apply, smul_eq_mul]
  ring

/-- **Theorem 3a (Chain-Rule-Free Discrete Coupled Entropy Cancellation, Eq. (34))**:
Pairing the right-hand sides of Eqs. (31a)–(31c) with the discrete variational derivatives
`(0, -(1/2) M₂⁻¹ M₂_star(b_h', b_h'), b_h')` yields exact cancellation of all four terms
without invoking any discrete product or chain rule. -/
theorem coupledTSW_rhs_entropy_pairing_zero (C : CoupledComplex2D μ)
    (h_h b_prime : C.V₂) (diag : TSWCoupledDiagnostics C) (tend : TSWCoupledTendencies C)
    (hb : diag.b_prime = b_prime)
    (hstep : IsTSWCoupledSemiDiscrete C h_h diag tend) :
    C.M₁ tend.u_t 0 +
      C.M₂ tend.h_t (-(1 / 2 : ℝ) • C.M₂.symm (C.M₂_star b_prime b_prime)) +
      C.M₂ tend.B_t b_prime = 0 := by
  subst hb
  obtain ⟨_, hh, hB⟩ := hstep
  rw [map_zero, zero_add, hh, hB]
  simp only [map_smul, smul_eq_mul, neg_apply, add_apply, sub_apply, smul_apply]
  have h1 : C.D₂ diag.F_h (C.M₂.symm (C.M₂_star diag.b_prime diag.b_prime)) =
      C.M₂_star diag.b_prime (C.M₂.symm (C.D₂ diag.F_h)) diag.b_prime := by
    rw [← C.M₂_symm_apply, real_inner_comm, C.M₂_symm_apply, C.M₂_star_right_comm]
  have h2 : C.D₂ (C.M₁.symm (C.M₁_star diag.F_h diag.b_prime)) diag.b_prime =
      C.K₂ (C.M₁.symm (C.D₂T diag.b_prime)) diag.F_h diag.b_prime := by
    rw [← C.D₂T_apply_eq_D₂, ← C.M₁_symm_apply, real_inner_comm, C.M₁_symm_apply,
      C.M₁_star_eq_K₂, C.K₂_comm]
  linarith

/-- **Theorem 3b (Exact Temporal Discrete Coupled Entropy Conservation, Eq. (34))**:
Along any differentiable semi-discrete solution `(u_h(t), h_h(t), B_h(t), b_h'(t))` of
Eqs. (31a)–(31c) satisfying the constraint `M₂_star (h_h s) (b_h' s) = M₂ (B_h s)`,
the discrete coupled entropy `S_{c,h}^{tsw}` has zero time derivative. -/
theorem hasDerivAt_discreteCoupledEntropy_zero (C : CoupledComplex2D μ)
    {u_h : ℝ → C.V₁} {h_h B_h b_prime : ℝ → C.V₂}
    {u_t : C.V₁} {h_t B_t b_t : C.V₂} {t : ℝ}
    (hu : HasDerivAt u_h u_t t) (hh : HasDerivAt h_h h_t t)
    (hB : HasDerivAt B_h B_t t) (hb : HasDerivAt b_prime b_t t)
    (hcons : ∀ s, C.M₂_star (h_h s) (b_prime s) = C.M₂ (B_h s))
    (diag : TSWCoupledDiagnostics C) (hb_diag : diag.b_prime = b_prime t)
    (hstep : IsTSWCoupledSemiDiscrete C (h_h t) diag ⟨u_t, h_t, B_t⟩) :
    HasDerivAt (fun s ↦ discreteCoupledEntropy C (h_h s) (b_prime s)) 0 t := by
  have hd := hasDerivAt_discreteCoupledEntropy C hu hh hB hb hcons
  have hcancel := coupledTSW_rhs_entropy_pairing_zero C (h_h t) (b_prime t) diag
    ⟨u_t, h_t, B_t⟩ hb_diag hstep
  have hmatch :
      (0 : StrongDual ℝ C.V₁) u_t +
        (-(1 / 2 : ℝ) • C.M₂_star (b_prime t) (b_prime t)) h_t +
        (C.M₂ (b_prime t)) B_t =
      C.M₁ u_t 0 +
        C.M₂ h_t (-(1 / 2 : ℝ) • C.M₂.symm (C.M₂_star (b_prime t) (b_prime t))) +
        C.M₂ B_t (b_prime t) := by
    simp only [zero_apply, smul_apply, smul_eq_mul, map_zero, map_smul, zero_add]
    have ha : C.M₂_star (b_prime t) (b_prime t) h_t =
        C.M₂ h_t (C.M₂.symm (C.M₂_star (b_prime t) (b_prime t))) := by
      rw [C.M₂_apply, real_inner_comm, C.M₂_symm_apply]
    have hb2 : C.M₂ (b_prime t) B_t = C.M₂ B_t (b_prime t) := by
      rw [C.M₂_apply, real_inner_comm, ← C.M₂_apply]
    linarith
  rwa [hmatch, hcancel] at hd

/-- **Theorem 3c (Equivalence of Discrete Coupled Entropy with `(1/2) ∫ B_h² / h_h dμ`)**:
Under exact pointwise compatibility `B_h = h_h b_h'` with `h_h ≠ 0` almost everywhere,
`S_{c,h}^{tsw}(h_h, b_h') = (1/2) ∫ B_h² / h_h dμ`. -/
theorem discreteCoupledEntropy_eq_integral_sq_div (C : CoupledComplex2D μ)
    (h_h B_h b_prime : C.V₂)
    (hB_pt : ∀ᵐ x ∂μ, ((B_h : Lp ℝ 2 μ) : Ω → ℝ) x =
      ((h_h : Lp ℝ 2 μ) : Ω → ℝ) x * ((b_prime : Lp ℝ 2 μ) : Ω → ℝ) x)
    (hh_ne : ∀ᵐ x ∂μ, ((h_h : Lp ℝ 2 μ) : Ω → ℝ) x ≠ 0) :
    discreteCoupledEntropy C h_h b_prime =
      (1 / 2 : ℝ) * ∫ x, (((B_h : Lp ℝ 2 μ) : Ω → ℝ) x) ^ 2 /
        ((h_h : Lp ℝ 2 μ) : Ω → ℝ) x ∂μ := by
  rw [discreteCoupledEntropy, C.M₂_star_apply]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hB_pt, hh_ne] with x hxB hxh
  rw [hxB]
  field_simp [hxh]

/-- **Theorem 4a (Global Density-Weighted Buoyancy Tendency Conservation, Eq. (36))**:
When `1_h ∈ V₂` represents the constant `1` almost everywhere and `D₂ v 1_h = 0` for all
`v ∈ V₁`, the global integral of `dB_h/dt` vanishes identically. -/
theorem coupledTSW_buoyancy_tendency_integral_zero (C : CoupledComplex2D μ)
    (h_h : C.V₂) (diag : TSWCoupledDiagnostics C) (tend : TSWCoupledTendencies C)
    (one₂ : C.V₂) (hone : ∀ᵐ x ∂μ, ((one₂ : Lp ℝ 2 μ) : Ω → ℝ) x = 1)
    (hdiv_zero : ∀ v : C.V₁, C.D₂ v one₂ = 0)
    (hstep : IsTSWCoupledSemiDiscrete C h_h diag tend) :
    ∫ x, ((tend.B_t : Lp ℝ 2 μ) : Ω → ℝ) x ∂μ = 0 := by
  have hint : ∫ x, ((tend.B_t : Lp ℝ 2 μ) : Ω → ℝ) x ∂μ = C.M₂ tend.B_t one₂ := by
    rw [C.M₂_apply, Submodule.coe_inner, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hone] with x hx
    simp [hx]
  rw [hint, hstep.2.2]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, hdiv_zero, mul_zero, zero_sub]
  have hterm2 : C.M₂_star diag.b_prime (C.M₂.symm (C.D₂ diag.F_h)) one₂ =
      C.D₂ diag.F_h diag.b_prime := by
    rw [C.M₂_star_apply]
    have h_eq : ∫ x, (((diag.b_prime : Lp ℝ 2 μ) : Ω → ℝ) x *
        ((C.M₂.symm (C.D₂ diag.F_h) : Lp ℝ 2 μ) : Ω → ℝ) x) *
        ((one₂ : Lp ℝ 2 μ) : Ω → ℝ) x ∂μ =
        ⟪C.M₂.symm (C.D₂ diag.F_h), diag.b_prime⟫_ℝ := by
      rw [Submodule.coe_inner, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hone] with x hx
      simp only [hx, mul_one, RCLike.inner_apply, conj_trivial]
    rw [h_eq, C.M₂_symm_apply]
  have hterm3 : C.K₂ (C.M₁.symm (C.D₂T diag.b_prime)) diag.F_h one₂ =
      C.D₂ diag.F_h diag.b_prime := by
    rw [C.K₂_apply]
    have h_eq : ∫ x, ⟪((C.M₁.symm (C.D₂T diag.b_prime) : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ) :
        Ω → EuclideanSpace ℝ (Fin 2)) x,
        ((diag.F_h : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ) : Ω → EuclideanSpace ℝ (Fin 2)) x⟫_ℝ *
        ((one₂ : Lp ℝ 2 μ) : Ω → ℝ) x ∂μ =
        ⟪C.M₁.symm (C.D₂T diag.b_prime), diag.F_h⟫_ℝ := by
      rw [Submodule.coe_inner, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hone] with x hx
      simp [hx]
    rw [h_eq, C.M₁_symm_apply, C.D₂T_apply_eq_D₂]
  rw [hterm2, hterm3]
  ring

/-- **Theorem 4b (Temporal Global Density-Weighted Buoyancy Conservation, Eq. (36))**:
Along any differentiable semi-discrete solution of Eqs. (31a)–(31c) when `1_h ∈ V₂` and
`D₂ v 1_h = 0` for all `v ∈ V₁`, the global buoyancy `∫ B_h(t) dμ` has zero time derivative. -/
theorem hasDerivAt_coupledTSW_totalBuoyancy_zero (C : CoupledComplex2D μ)
    {h_h B_h : ℝ → C.V₂} {h_t B_t : C.V₂} {u_t : C.V₁} {t : ℝ}
    (hB : HasDerivAt B_h B_t t)
    (diag : TSWCoupledDiagnostics C)
    (one₂ : C.V₂) (hone : ∀ᵐ x ∂μ, ((one₂ : Lp ℝ 2 μ) : Ω → ℝ) x = 1)
    (hdiv_zero : ∀ v : C.V₁, C.D₂ v one₂ = 0)
    (hstep : IsTSWCoupledSemiDiscrete C (h_h t) diag ⟨u_t, h_t, B_t⟩) :
    HasDerivAt (fun s ↦ ∫ x, ((B_h s : Lp ℝ 2 μ) : Ω → ℝ) x ∂μ) 0 t := by
  have hfun : (fun s ↦ ∫ x, ((B_h s : Lp ℝ 2 μ) : Ω → ℝ) x ∂μ) =
      fun s ↦ ⟪one₂, B_h s⟫_ℝ := by
    ext s
    rw [Submodule.coe_inner, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hone] with x hx
    simp [hx]
  rw [hfun]
  have hd : HasDerivAt (fun s ↦ ⟪one₂, B_h s⟫_ℝ) (⟪one₂, B_t⟫_ℝ + ⟪(0 : C.V₂), B_h t⟫_ℝ) t :=
    (hasDerivAt_const t one₂).inner ℝ hB
  have hzero : ⟪one₂, B_t⟫_ℝ + ⟪(0 : C.V₂), B_h t⟫_ℝ = 0 := by
    rw [inner_zero_left, add_zero, real_inner_comm]
    have hint : ⟪B_t, one₂⟫_ℝ = ∫ x, ((B_t : Lp ℝ 2 μ) : Ω → ℝ) x ∂μ := by
      rw [Submodule.coe_inner, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hone] with x hx
      simp [hx]
    rw [hint]
    exact coupledTSW_buoyancy_tendency_integral_zero C (h_h t) diag ⟨u_t, h_t, B_t⟩
      one₂ hone hdiv_zero hstep
  rwa [hzero] at hd

/-- **Theorem 4c (Discrete Global Mass Conservation)**:
When `1_h ∈ V₂` and `D₂ F_h 1_h = 0`, the global mass tendency `∫ dh_h/dt dμ` vanishes and
`∫ h_h(t) dμ` has zero time derivative. -/
theorem coupledTSW_mass_tendency_integral_zero (C : CoupledComplex2D μ)
    (h_h : C.V₂) (diag : TSWCoupledDiagnostics C) (tend : TSWCoupledTendencies C)
    (one₂ : C.V₂) (hone : ∀ᵐ x ∂μ, ((one₂ : Lp ℝ 2 μ) : Ω → ℝ) x = 1)
    (hdiv_F : C.D₂ diag.F_h one₂ = 0)
    (hstep : IsTSWCoupledSemiDiscrete C h_h diag tend) :
    ∫ x, ((tend.h_t : Lp ℝ 2 μ) : Ω → ℝ) x ∂μ = 0 := by
  have hint : ∫ x, ((tend.h_t : Lp ℝ 2 μ) : Ω → ℝ) x ∂μ = C.M₂ tend.h_t one₂ := by
    rw [C.M₂_apply, Submodule.coe_inner, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hone] with x hx
    simp [hx]
  rw [hint, hstep.2.1, neg_apply, hdiv_F, neg_zero]

/-- Temporal conservation of discrete global mass `∫ h_h(t) dμ` along differentiable solutions. -/
theorem hasDerivAt_coupledTSW_totalMass_zero (C : CoupledComplex2D μ)
    {h_h : ℝ → C.V₂} {u_t : C.V₁} {h_t B_t : C.V₂} {t : ℝ}
    (hh : HasDerivAt h_h h_t t)
    (diag : TSWCoupledDiagnostics C)
    (one₂ : C.V₂) (hone : ∀ᵐ x ∂μ, ((one₂ : Lp ℝ 2 μ) : Ω → ℝ) x = 1)
    (hdiv_F : C.D₂ diag.F_h one₂ = 0)
    (hstep : IsTSWCoupledSemiDiscrete C (h_h t) diag ⟨u_t, h_t, B_t⟩) :
    HasDerivAt (fun s ↦ ∫ x, ((h_h s : Lp ℝ 2 μ) : Ω → ℝ) x ∂μ) 0 t := by
  have hfun : (fun s ↦ ∫ x, ((h_h s : Lp ℝ 2 μ) : Ω → ℝ) x ∂μ) =
      fun s ↦ ⟪one₂, h_h s⟫_ℝ := by
    ext s
    rw [Submodule.coe_inner, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hone] with x hx
    simp [hx]
  rw [hfun]
  have hd : HasDerivAt (fun s ↦ ⟪one₂, h_h s⟫_ℝ) (⟪one₂, h_t⟫_ℝ + ⟪(0 : C.V₂), h_h t⟫_ℝ) t :=
    (hasDerivAt_const t one₂).inner ℝ hh
  have hzero : ⟪one₂, h_t⟫_ℝ + ⟪(0 : C.V₂), h_h t⟫_ℝ = 0 := by
    rw [inner_zero_left, add_zero, real_inner_comm]
    have hint : ⟪h_t, one₂⟫_ℝ = ∫ x, ((h_t : Lp ℝ 2 μ) : Ω → ℝ) x ∂μ := by
      rw [Submodule.coe_inner, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hone] with x hx
      simp [hx]
    rw [hint]
    exact coupledTSW_mass_tendency_integral_zero C (h_h t) diag ⟨u_t, h_t, B_t⟩
      one₂ hone hdiv_F hstep
  rwa [hzero] at hd

/-- **Theorem 4d (Discrete Global Potential Vorticity Balance)**:
When `1_0 ∈ V₀` satisfies `R₁ 1_0 u_h = 0` (annihilation of constants by `∇⊥`), the
diagnostic potential vorticity equation (23a) yields `∫ h_h q_h dμ = ∫ f_h dμ`. -/
theorem coupledTSW_vorticity_integral_eq (C : CoupledComplex2D μ)
    (u_h : C.V₁) (h_h B_h : C.V₂) (diag : TSWCoupledDiagnostics C)
    (one₀ : C.V₀) (hone : ∀ᵐ x ∂μ, ((one₀ : Lp ℝ 2 μ) : Ω → ℝ) x = 1)
    (hcurl_zero : C.R₁ one₀ u_h = 0)
    (hdiag : IsTSWCoupledDiagnostic C u_h h_h B_h diag) :
    ∫ x, ((h_h : Lp ℝ 2 μ) : Ω → ℝ) x * ((diag.q_h : Lp ℝ 2 μ) : Ω → ℝ) x ∂μ =
      ∫ x, ((diag.f_h : Lp ℝ 2 μ) : Ω → ℝ) x ∂μ := by
  have hq := congrArg (fun ℓ : StrongDual ℝ C.V₀ ↦ ℓ one₀) hdiag.1
  simp only [add_apply, neg_apply, C.R₁T_apply_eq_R₁, hcurl_zero, neg_zero, zero_add] at hq
  rw [C.M₀_star_apply, C.M₀_apply, Submodule.coe_inner, MeasureTheory.L2.inner_def] at hq
  have hlhs : ∫ x, (((h_h : Lp ℝ 2 μ) : Ω → ℝ) x * ((diag.q_h : Lp ℝ 2 μ) : Ω → ℝ) x) *
      ((one₀ : Lp ℝ 2 μ) : Ω → ℝ) x ∂μ =
      ∫ x, ((h_h : Lp ℝ 2 μ) : Ω → ℝ) x * ((diag.q_h : Lp ℝ 2 μ) : Ω → ℝ) x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hone] with x hx
    simp [hx]
  have hrhs : ∫ x, ⟪((diag.f_h : Lp ℝ 2 μ) : Ω → ℝ) x,
      ((one₀ : Lp ℝ 2 μ) : Ω → ℝ) x⟫_ℝ ∂μ =
      ∫ x, ((diag.f_h : Lp ℝ 2 μ) : Ω → ℝ) x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hone] with x hx
    simp [hx]
  rwa [hlhs, hrhs] at hq

/-- Global vorticity invariant `∫ (h_h q_h - f_h) dμ = 0` on finite measure spaces. -/
theorem coupledTSW_vorticity_sub_integral_zero [IsFiniteMeasure μ] (C : CoupledComplex2D μ)
    (u_h : C.V₁) (h_h B_h : C.V₂) (diag : TSWCoupledDiagnostics C)
    (one₀ : C.V₀) (hone : ∀ᵐ x ∂μ, ((one₀ : Lp ℝ 2 μ) : Ω → ℝ) x = 1)
    (hcurl_zero : C.R₁ one₀ u_h = 0)
    (hdiag : IsTSWCoupledDiagnostic C u_h h_h B_h diag) :
    ∫ x, (((h_h : Lp ℝ 2 μ) : Ω → ℝ) x * ((diag.q_h : Lp ℝ 2 μ) : Ω → ℝ) x -
      ((diag.f_h : Lp ℝ 2 μ) : Ω → ℝ) x) ∂μ = 0 := by
  have h1 : Integrable (fun x ↦ ((h_h : Lp ℝ 2 μ) : Ω → ℝ) x *
      ((diag.q_h : Lp ℝ 2 μ) : Ω → ℝ) x) μ :=
    (Lp.memLp (h_h : Lp ℝ 2 μ)).integrable_mul (Lp.memLp (diag.q_h : Lp ℝ 2 μ))
  have h2 : Integrable (fun x ↦ ((diag.f_h : Lp ℝ 2 μ) : Ω → ℝ) x) μ :=
    (Lp.memLp (diag.f_h : Lp ℝ 2 μ)).integrable one_le_two
  rw [integral_sub h1 h2,
    coupledTSW_vorticity_integral_eq C u_h h_h B_h diag one₀ hone hcurl_zero hdiag, sub_self]

end ConservationTheorems

section NonVacuityWitness

/-- Constant `L²` scalar function `c` on `(Unit, Measure.count)`. -/
@[expose] def coupledUnitScalar (c : ℝ) : Lp ℝ 2 (Measure.count : Measure Unit) :=
  (memLp_const (p := (2 : ℝ≥0∞)) (μ := (Measure.count : Measure Unit)) c).toLp (fun _ : Unit ↦ c)

@[simp] lemma coupledUnitScalar_apply (c : ℝ) :
    ((coupledUnitScalar c : Lp ℝ 2 (Measure.count : Measure Unit)) : Unit → ℝ) () = c := by
  have hae := (memLp_const (p := (2 : ℝ≥0∞)) (μ := (Measure.count : Measure Unit)) c).coeFn_toLp
  rw [Filter.EventuallyEq, Measure.ae_count_iff] at hae
  exact hae ()

/-- Constant `L²` planar vector function `v` on `(Unit, Measure.count)`. -/
@[expose] def coupledUnitVec (v : EuclideanSpace ℝ (Fin 2)) :
    Lp (EuclideanSpace ℝ (Fin 2)) 2 (Measure.count : Measure Unit) :=
  (memLp_const (p := (2 : ℝ≥0∞)) (μ := (Measure.count : Measure Unit)) v).toLp (fun _ : Unit ↦ v)

@[simp] lemma coupledUnitVec_apply (v : EuclideanSpace ℝ (Fin 2)) :
    ((coupledUnitVec v : Lp (EuclideanSpace ℝ (Fin 2)) 2 (Measure.count : Measure Unit)) :
      Unit → EuclideanSpace ℝ (Fin 2)) () = v := by
  have hae := (memLp_const (p := (2 : ℝ≥0∞)) (μ := (Measure.count : Measure Unit)) v).coeFn_toLp
  rw [Filter.EventuallyEq, Measure.ae_count_iff] at hae
  exact hae ()

/-- Finite dimensionality of `⊤ ≤ Lp ℝ 2 (Measure.count : Measure Unit)`. -/
lemma coupledFDUnitScalar :
    FiniteDimensional ℝ (⊤ : Submodule ℝ (Lp ℝ 2 (Measure.count : Measure Unit))) :=
  let lin : ℝ →ₗ[ℝ] (⊤ : Submodule ℝ (Lp ℝ 2 (Measure.count : Measure Unit))) :=
    { toFun := fun c ↦ ⟨coupledUnitScalar c, trivial⟩
      map_add' := fun c₁ c₂ ↦ Subtype.ext <| by
        rw [Lp.ext_iff, Filter.EventuallyEq, Measure.ae_count_iff]
        have hadd := Lp.coeFn_add (coupledUnitScalar c₁) (coupledUnitScalar c₂)
        rw [Filter.EventuallyEq, Measure.ae_count_iff] at hadd
        rintro ⟨⟩
        simp only [Submodule.coe_add, coupledUnitScalar_apply]
        rw [hadd (), Pi.add_apply, coupledUnitScalar_apply, coupledUnitScalar_apply]
      map_smul' := fun r c ↦ Subtype.ext <| by
        rw [Lp.ext_iff, Filter.EventuallyEq, Measure.ae_count_iff]
        have hsmul := Lp.coeFn_smul r (coupledUnitScalar c)
        rw [Filter.EventuallyEq, Measure.ae_count_iff] at hsmul
        rintro ⟨⟩
        simp only [RingHom.id_apply, Submodule.coe_smul, coupledUnitScalar_apply]
        rw [hsmul (), Pi.smul_apply, coupledUnitScalar_apply] }
  FiniteDimensional.of_surjective lin fun ⟨u, _⟩ ↦
    ⟨(u : Unit → ℝ) (), Subtype.ext <| by
      rw [Lp.ext_iff, Filter.EventuallyEq, Measure.ae_count_iff]
      rintro ⟨⟩
      exact coupledUnitScalar_apply _⟩

/-- Finite dimensionality of
`⊤ ≤ Lp (EuclideanSpace ℝ (Fin 2)) 2 (Measure.count : Measure Unit)`. -/
lemma coupledFDUnitVec :
    FiniteDimensional ℝ
      (⊤ : Submodule ℝ (Lp (EuclideanSpace ℝ (Fin 2)) 2 (Measure.count : Measure Unit))) :=
  let lin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      (⊤ : Submodule ℝ (Lp (EuclideanSpace ℝ (Fin 2)) 2 (Measure.count : Measure Unit))) :=
    { toFun := fun v ↦ ⟨coupledUnitVec v, trivial⟩
      map_add' := fun v₁ v₂ ↦ Subtype.ext <| by
        rw [Lp.ext_iff, Filter.EventuallyEq, Measure.ae_count_iff]
        have hadd := Lp.coeFn_add (coupledUnitVec v₁) (coupledUnitVec v₂)
        rw [Filter.EventuallyEq, Measure.ae_count_iff] at hadd
        rintro ⟨⟩
        simp only [Submodule.coe_add, coupledUnitVec_apply]
        rw [hadd (), Pi.add_apply, coupledUnitVec_apply, coupledUnitVec_apply]
      map_smul' := fun r v ↦ Subtype.ext <| by
        rw [Lp.ext_iff, Filter.EventuallyEq, Measure.ae_count_iff]
        have hsmul := Lp.coeFn_smul r (coupledUnitVec v)
        rw [Filter.EventuallyEq, Measure.ae_count_iff] at hsmul
        rintro ⟨⟩
        simp only [RingHom.id_apply, Submodule.coe_smul, coupledUnitVec_apply]
        rw [hsmul (), Pi.smul_apply, coupledUnitVec_apply] }
  FiniteDimensional.of_surjective lin fun ⟨u, _⟩ ↦
    ⟨(u : Unit → EuclideanSpace ℝ (Fin 2)) (), Subtype.ext <| by
      rw [Lp.ext_iff, Filter.EventuallyEq, Measure.ae_count_iff]
      rintro ⟨⟩
      exact coupledUnitVec_apply _⟩

/-- Concrete nontrivial conforming 2D de Rham complex on `(Unit, Measure.count)`. -/
@[expose] def coupledComplex2DWitness : CoupledComplex2D (Measure.count : Measure Unit) where
  curlPerp := PaperLib.FiniteElement.HilbertComplex.toClosedLinearPMap
    (0 : Lp ℝ 2 _ →L[ℝ] Lp (EuclideanSpace ℝ (Fin 2)) 2 _)
  div2D := PaperLib.FiniteElement.HilbertComplex.toClosedLinearPMap
    (0 : Lp (EuclideanSpace ℝ (Fin 2)) 2 _ →L[ℝ] Lp ℝ 2 _)
  cochain := ⟨PaperLib.FiniteElement.HilbertComplex.isClosed_toClosedLinearPMap _,
    PaperLib.FiniteElement.HilbertComplex.dense_toClosedLinearPMap_domain _,
    PaperLib.FiniteElement.HilbertComplex.isClosed_toClosedLinearPMap _,
    PaperLib.FiniteElement.HilbertComplex.dense_toClosedLinearPMap_domain _,
    by simp [LinearMap.range_zero]⟩
  V₀ := ⊤
  V₁ := Submodule.span ℝ {coupledUnitVec (WithLp.toLp 2 ![1, 0])}
  V₂ := ⊤
  finiteDim₀ := coupledFDUnitScalar
  finiteDim₁ := FiniteDimensional.span_of_finite ℝ (Set.finite_singleton _)
  finiteDim₂ := coupledFDUnitScalar
  subcomplex :=
    ⟨@FiniteElement.IsDiscreteSubcomplexStep.of_finiteDimensional _ _ _ _ _ _ _ _ _
        coupledFDUnitScalar (FiniteDimensional.span_of_finite ℝ (Set.finite_singleton _))
        le_top (fun _ _ ↦ Submodule.zero_mem _),
     @FiniteElement.IsDiscreteSubcomplexStep.of_finiteDimensional _ _ _ _ _ _ _ _ _
        (FiniteDimensional.span_of_finite ℝ (Set.finite_singleton _)) coupledFDUnitScalar
        le_top (fun _ _ ↦ trivial)⟩
  memLpTop₀ _ := MemLp.of_discrete
  memLpTop₁ _ := MemLp.of_discrete
  memLpTop₂ _ := MemLp.of_discrete

/-- Non-vacuity witness demonstrating joint satisfiability of `CoupledComplex2D`,
`IsTSWCoupledDiagnostic`, `discreteFluxEnergy = 7`, `discreteCoupledEntropy = 9`, and the
exact RHS energy and entropy cancellations on nonzero fields (`h = 2`, `B = 6`, `b' = 3`,
`u = (1, 0)`). -/
theorem coupledTSWConservationWitness :
    let C := coupledComplex2DWitness
    let e₁ : Lp (EuclideanSpace ℝ (Fin 2)) 2 (Measure.count : Measure Unit) :=
      coupledUnitVec (WithLp.toLp 2 ![1, 0])
    let u_h : C.V₁ := ⟨e₁, Submodule.subset_span (Set.mem_singleton e₁)⟩
    let h_h : C.V₂ := ⟨coupledUnitScalar 2, trivial⟩
    let B_h : C.V₂ := ⟨coupledUnitScalar 6, trivial⟩
    let diag : TSWCoupledDiagnostics C :=
      { q_h := ⟨coupledUnitScalar 2, trivial⟩
        F_h := ⟨(2 : ℝ) • e₁, Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton e₁))⟩
        Phi_f := ⟨coupledUnitScalar (7 / 2), trivial⟩
        T_f := ⟨coupledUnitScalar 1, trivial⟩
        b_prime := ⟨coupledUnitScalar 3, trivial⟩
        f_h := ⟨coupledUnitScalar 4, trivial⟩ }
    let tend : TSWCoupledTendencies C := { u_t := 0, h_t := 0, B_t := 0 }
    IsTSWCoupledDiagnostic C u_h h_h B_h diag ∧
      IsTSWCoupledSemiDiscrete C h_h diag tend ∧
      discreteFluxEnergy C u_h h_h B_h = 7 ∧
      discreteCoupledEntropy C h_h diag.b_prime = 9 := by
  dsimp only
  have hcount : (Measure.count : Measure Unit) = Measure.dirac () :=
    Subsingleton.count_eq_dirac ()
  have hint : ∀ f : Unit → ℝ, ∫ x, f x ∂(Measure.count : Measure Unit) = f () := fun f ↦ by
    rw [hcount, integral_dirac]
  have hD₂ : ∀ (v : coupledComplex2DWitness.V₁) (φ : coupledComplex2DWitness.V₂),
      coupledComplex2DWitness.D₂ v φ = 0 := fun v φ ↦ by
    rw [CoupledComplex2D.D₂, FiniteElement.dualDiffL_apply_apply]
    change ⟪(0 : Lp ℝ 2 (Measure.count : Measure Unit)), _⟫_ℝ = 0
    exact inner_zero_left _
  have hD₂T : ∀ (φ : coupledComplex2DWitness.V₂) (v : coupledComplex2DWitness.V₁),
      coupledComplex2DWitness.D₂T φ v = 0 := fun φ v ↦ by
    rw [CoupledComplex2D.D₂T_apply_eq_D₂, hD₂]
  have hR₁T : ∀ (v : coupledComplex2DWitness.V₁) (ψ : coupledComplex2DWitness.V₀),
      coupledComplex2DWitness.R₁T v ψ = 0 := fun v ψ ↦ by
    rw [CoupledComplex2D.R₁T_apply_eq_R₁, CoupledComplex2D.R₁, FiniteElement.dualDiffL_apply_apply]
    change ⟪(0 : Lp (EuclideanSpace ℝ (Fin 2)) 2 (Measure.count : Measure Unit)), _⟫_ℝ = 0
    exact inner_zero_left _
  have hM₂_symm_zero : ∀ ℓ : StrongDual ℝ coupledComplex2DWitness.V₂, ℓ = 0 →
      coupledComplex2DWitness.M₂.symm ℓ = 0 := fun ℓ h0 ↦ by rw [h0, map_zero]
  have hM₁_symm_zero : ∀ ℓ : StrongDual ℝ coupledComplex2DWitness.V₁, ℓ = 0 →
      coupledComplex2DWitness.M₁.symm ℓ = 0 := fun ℓ h0 ↦ by rw [h0, map_zero]
  have hzero0_s : ((0 : Lp ℝ 2 (Measure.count : Measure Unit)) : Unit → ℝ) () = 0 := by
    have h := Lp.coeFn_zero ℝ 2 (Measure.count : Measure Unit)
    rw [Filter.EventuallyEq, Measure.ae_count_iff] at h
    exact h ()
  have hzero0_v : ((0 : Lp (EuclideanSpace ℝ (Fin 2)) 2 (Measure.count : Measure Unit)) :
      Unit → EuclideanSpace ℝ (Fin 2)) () = 0 := by
    have h := Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2 (Measure.count : Measure Unit)
    rw [Filter.EventuallyEq, Measure.ae_count_iff] at h
    exact h ()
  have hzero0_c : ((0 : coupledComplex2DWitness.V₂) : Unit → ℝ) () = 0 := hzero0_s
  have hzero0_cv : ((0 : coupledComplex2DWitness.V₁) : Unit → EuclideanSpace ℝ (Fin 2)) () = 0 :=
    hzero0_v
  have hsmul_v : ∀ (r : ℝ) (v : Lp (EuclideanSpace ℝ (Fin 2)) 2 (Measure.count : Measure Unit)),
      ((r • v : Lp (EuclideanSpace ℝ (Fin 2)) 2 (Measure.count : Measure Unit)) :
        Unit → EuclideanSpace ℝ (Fin 2)) () = r • (v : Unit → EuclideanSpace ℝ (Fin 2)) () := by
    intro r v
    have h := Lp.coeFn_smul r v
    rw [Filter.EventuallyEq, Measure.ae_count_iff] at h
    exact h ()
  have hv_snd : ∀ v : coupledComplex2DWitness.V₁,
      (((v : Lp (EuclideanSpace ℝ (Fin 2)) 2 (Measure.count : Measure Unit)) :
        Unit → EuclideanSpace ℝ (Fin 2)) ()) 1 = 0 := by
    intro v
    have hv : (v : Lp (EuclideanSpace ℝ (Fin 2)) 2 (Measure.count : Measure Unit)) ∈
        Submodule.span ℝ {coupledUnitVec (WithLp.toLp 2 ![1, 0])} := v.2
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv
    rw [← hc, hsmul_v, PiLp.smul_apply, coupledUnitVec_apply]
    change c * 0 = 0
    ring
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · ext ψ
    rw [add_apply, neg_apply, hR₁T, neg_zero, zero_add, CoupledComplex2D.M₀_star_apply,
      CoupledComplex2D.M₀_apply, Submodule.coe_inner, MeasureTheory.L2.inner_def, hint, hint]
    simp only [coupledUnitScalar_apply, RCLike.inner_apply, conj_trivial]
    ring
  · ext v
    rw [CoupledComplex2D.M₁_apply, Submodule.coe_inner, MeasureTheory.L2.inner_def,
      CoupledComplex2D.M₁_star_apply, hint, hint, hsmul_v]
    simp only [coupledUnitScalar_apply, coupledUnitVec_apply, inner_smul_left,
      PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · ext φ
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      CoupledComplex2D.M₂_apply, Submodule.coe_inner, MeasureTheory.L2.inner_def,
      CoupledComplex2D.K₂_apply, CoupledComplex2D.M₂_apply, Submodule.coe_inner,
      MeasureTheory.L2.inner_def, hint, hint, hint]
    simp only [coupledUnitScalar_apply, coupledUnitVec_apply, PiLp.inner_apply,
      Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · ext φ
    rw [smul_apply, smul_eq_mul, CoupledComplex2D.M₂_apply, Submodule.coe_inner,
      MeasureTheory.L2.inner_def, CoupledComplex2D.M₂_apply, Submodule.coe_inner,
      MeasureTheory.L2.inner_def, hint, hint]
    simp only [coupledUnitScalar_apply, RCLike.inner_apply, conj_trivial]
    ring
  · ext φ
    rw [CoupledComplex2D.M₂_star_apply, CoupledComplex2D.M₂_apply, Submodule.coe_inner,
      MeasureTheory.L2.inner_def, hint, hint]
    simp only [coupledUnitScalar_apply, RCLike.inner_apply, conj_trivial]
    ring
  · ext v
    have h1 : coupledComplex2DWitness.D₂T ⟨coupledUnitScalar 2, trivial⟩ = 0 :=
      ContinuousLinearMap.ext (hD₂T _)
    have h2 : coupledComplex2DWitness.D₂T ⟨coupledUnitScalar 3, trivial⟩ = 0 :=
      ContinuousLinearMap.ext (hD₂T _)
    have hC1_zero : coupledComplex2DWitness.C₁ ⟨coupledUnitScalar 2, trivial⟩
        ⟨(2 : ℝ) • coupledUnitVec (WithLp.toLp 2 ![1, 0]),
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))⟩ v = 0 := by
      rw [CoupledComplex2D.C₁_apply, hint, hsmul_v]
      simp only [coupledUnitScalar_apply, coupledUnitVec_apply, perpVec2D,
        PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial,
        hv_snd v, PiLp.smul_apply, smul_eq_mul, mul_zero]
      ring
    have hM2_b_h : coupledComplex2DWitness.M₂.symm (coupledComplex2DWitness.M₂_star
        ⟨coupledUnitScalar 3, trivial⟩ ⟨coupledUnitScalar 2, trivial⟩) =
        ⟨coupledUnitScalar 6, trivial⟩ := by
      apply coupledComplex2DWitness.M₂.injective
      ext φ
      rw [coupledComplex2DWitness.M₂.apply_symm_apply, CoupledComplex2D.M₂_star_apply,
        CoupledComplex2D.M₂_apply, Submodule.coe_inner, MeasureTheory.L2.inner_def, hint, hint]
      simp only [coupledUnitScalar_apply, RCLike.inner_apply, conj_trivial]
      ring
    have hD2_b_h : coupledComplex2DWitness.D₂T ⟨coupledUnitScalar 6, trivial⟩ = 0 :=
      ContinuousLinearMap.ext (hD₂T _)
    simp only [map_zero, sub_apply, add_apply, neg_apply, smul_apply, smul_eq_mul,
      hM₁_symm_zero _ h1, hM₁_symm_zero _ h2, hM2_b_h, hD2_b_h, hD₂T, zero_apply]
    rw [hC1_zero, CoupledComplex2D.M₁_star_apply, CoupledComplex2D.M₁_star_apply, hint, hint,
      hzero0_cv, smul_zero, inner_zero_left, smul_zero, inner_zero_left]
    ring
  · ext φ
    simp only [map_zero, neg_apply, hD₂, neg_zero, zero_apply]
  · ext φ
    have h2 : coupledComplex2DWitness.D₂T ⟨coupledUnitScalar 3, trivial⟩ = 0 :=
      ContinuousLinearMap.ext (hD₂T _)
    have hDF : coupledComplex2DWitness.D₂
        ⟨(2 : ℝ) • coupledUnitVec (WithLp.toLp 2 ![1, 0]),
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))⟩ = 0 :=
      ContinuousLinearMap.ext (hD₂ _)
    simp only [map_zero, add_apply, sub_apply, smul_apply, smul_eq_mul, hD₂,
      hM₂_symm_zero _ hDF, hM₁_symm_zero _ h2, zero_apply]
    rw [CoupledComplex2D.M₂_star_apply, CoupledComplex2D.K₂_apply, hint, hint,
      hzero0_c, hzero0_cv, inner_zero_left]
    ring
  · rw [discreteFluxEnergy, CoupledComplex2D.M₁_star_apply, CoupledComplex2D.M₂_apply,
      Submodule.coe_inner, MeasureTheory.L2.inner_def, hint, hint]
    simp only [RCLike.inner_apply, conj_trivial, inner_smul_left,
      PiLp.inner_apply, Fin.sum_univ_two, coupledUnitScalar_apply, coupledUnitVec_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  · rw [discreteCoupledEntropy, CoupledComplex2D.M₂_star_apply, hint]
    simp only [coupledUnitScalar_apply]
    norm_num

/-- Counterexample on `coupledComplex2DWitness` (with `h_h = 1 > 0`, `b_prime = √2`,
`B_h = h_h * b_prime = √2`, and basis mass-matrix factor `M₂_mat w = (C.M₂ b_prime b_prime) • w`)
showing that inserting the three extraneous inner `\boldsymbol{\mathsf{M}}_2` factors printed in
Eq. (33b) (`\label{eq::dSdh}`, lines 742–745 of `ThermalAtmos.tex`) yields `-15 √2` rather than
`-(1/2) M₂*(b_prime, b_prime) b_prime = -√2`. -/
theorem eq33b_extra_M2_counterexample :
    let C := coupledComplex2DWitness
    let h_h : C.V₂ := ⟨coupledUnitScalar 1, trivial⟩
    let b_prime : C.V₂ := ⟨coupledUnitScalar (Real.sqrt 2), trivial⟩
    let B_h : C.V₂ := ⟨coupledUnitScalar (Real.sqrt 2), trivial⟩
    let invMh : StrongDual ℝ C.V₂ → C.V₂ := C.M₂.symm
    let M₂_mat : C.V₂ → C.V₂ := fun w ↦ (C.M₂ b_prime b_prime) • w
    (∀ w : C.V₂, invMh (C.M₂_star h_h w) = w) ∧
      ((1 / 2 : ℝ) • C.M₂_star b_prime b_prime -
        C.M₂ (invMh (C.M₂_star B_h (invMh (C.M₂_star h_h b_prime))))) b_prime =
        (-(1 / 2 : ℝ) • C.M₂_star b_prime b_prime) b_prime ∧
      ((1 / 2 : ℝ) • C.M₂_star b_prime b_prime -
        C.M₂ (M₂_mat (invMh (C.M₂_star B_h
          (M₂_mat (invMh (C.M₂_star h_h b_prime))))))) b_prime ≠
        (-(1 / 2 : ℝ) • C.M₂_star b_prime b_prime) b_prime := by
  dsimp only
  have hcount : (Measure.count : Measure Unit) = Measure.dirac () :=
    Subsingleton.count_eq_dirac ()
  have hint : ∀ f : Unit → ℝ, ∫ x, f x ∂(Measure.count : Measure Unit) = f () := fun f ↦ by
    rw [hcount, integral_dirac]
  have hMstar1 : ∀ w : coupledComplex2DWitness.V₂,
      coupledComplex2DWitness.M₂_star ⟨coupledUnitScalar 1, trivial⟩ w =
        coupledComplex2DWitness.M₂ w := fun w ↦ by
    ext φ
    rw [CoupledComplex2D.M₂_star_apply, CoupledComplex2D.M₂_apply, Submodule.coe_inner,
      MeasureTheory.L2.inner_def, hint, hint]
    simp only [coupledUnitScalar_apply, RCLike.inner_apply, conj_trivial]
    ring
  have hleft : ∀ w : coupledComplex2DWitness.V₂,
      coupledComplex2DWitness.M₂.symm
        (coupledComplex2DWitness.M₂_star ⟨coupledUnitScalar 1, trivial⟩ w) = w := fun w ↦ by
    rw [hMstar1, coupledComplex2DWitness.M₂.symm_apply_apply]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hM2_bb : coupledComplex2DWitness.M₂
      ⟨coupledUnitScalar (Real.sqrt 2), trivial⟩
      ⟨coupledUnitScalar (Real.sqrt 2), trivial⟩ = 2 := by
    rw [CoupledComplex2D.M₂_apply, Submodule.coe_inner, MeasureTheory.L2.inner_def, hint]
    simp only [coupledUnitScalar_apply, RCLike.inner_apply, conj_trivial, hsq2]
  have hMstar_bb : coupledComplex2DWitness.M₂_star
      ⟨coupledUnitScalar (Real.sqrt 2), trivial⟩
      ⟨coupledUnitScalar (Real.sqrt 2), trivial⟩ =
      coupledComplex2DWitness.M₂ ⟨coupledUnitScalar 2, trivial⟩ := by
    ext φ
    rw [CoupledComplex2D.M₂_star_apply, CoupledComplex2D.M₂_apply, Submodule.coe_inner,
      MeasureTheory.L2.inner_def, hint, hint]
    simp only [coupledUnitScalar_apply, RCLike.inner_apply, conj_trivial]
    linear_combination (((φ : Lp ℝ 2 (Measure.count : Measure Unit)) : Unit → ℝ) ()) * hsq2
  have hMstar_b_2b : coupledComplex2DWitness.M₂_star
      ⟨coupledUnitScalar (Real.sqrt 2), trivial⟩
      ((2 : ℝ) • ⟨coupledUnitScalar (Real.sqrt 2), trivial⟩) =
      coupledComplex2DWitness.M₂ ⟨coupledUnitScalar 4, trivial⟩ := by
    ext φ
    rw [CoupledComplex2D.M₂_star_apply, CoupledComplex2D.M₂_apply, Submodule.coe_inner,
      MeasureTheory.L2.inner_def, hint, hint]
    have hsmul := Lp.coeFn_smul (2 : ℝ) (coupledUnitScalar (Real.sqrt 2))
    rw [Filter.EventuallyEq, Measure.ae_count_iff] at hsmul
    simp only [Submodule.coe_smul, hsmul (), Pi.smul_apply, smul_eq_mul,
      coupledUnitScalar_apply, RCLike.inner_apply, conj_trivial]
    linear_combination
      (2 * ((φ : Lp ℝ 2 (Measure.count : Measure Unit)) : Unit → ℝ) ()) * hsq2
  refine ⟨hleft, ?_, ?_⟩
  · rw [hleft, hMstar_bb, coupledComplex2DWitness.M₂.symm_apply_apply]
    simp only [sub_apply, smul_apply, smul_eq_mul]
    rw [CoupledComplex2D.M₂_apply, Submodule.coe_inner, MeasureTheory.L2.inner_def, hint]
    simp only [coupledUnitScalar_apply, RCLike.inner_apply, conj_trivial]
    ring
  · rw [hleft, hM2_bb, hMstar_b_2b, coupledComplex2DWitness.M₂.symm_apply_apply, hMstar_bb]
    simp only [sub_apply, smul_apply, smul_eq_mul, map_smul]
    rw [CoupledComplex2D.M₂_apply, Submodule.coe_inner, MeasureTheory.L2.inner_def, hint,
      CoupledComplex2D.M₂_apply, Submodule.coe_inner, MeasureTheory.L2.inner_def, hint]
    simp only [coupledUnitScalar_apply, RCLike.inner_apply, conj_trivial]
    have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    intro heq
    linarith

end NonVacuityWitness

end

end Papers.arxiv_2305_12343
