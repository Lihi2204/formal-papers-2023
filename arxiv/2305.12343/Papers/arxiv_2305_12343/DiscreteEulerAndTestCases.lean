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
public import Papers.arxiv_2305_12343.ContinuousEuler
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Count

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete 3D Compressible Euler Equations and Concrete de Rham Complex Witnesses

This module formalizes Section 2.2 ("3D compressible Euler equations") of Ricardo, Lee, and
Duru (2023) using the compatible finite element Hilbert complex framework of
`PaperLib.NumericalAnalysis.HilbertComplex.RieszMass`, together with concrete non-degenerate
`[Nontrivial]` discrete de Rham complex witnesses on `MeasureTheory.Measure.count`.

## Main declarations

- `CompatibleComplex3D`, `grad3D`, `curl3D`, `div3D`, `curl3D_grad3D_eq_zero`,
  `div3D_curl3D_eq_zero`: conforming 3D discrete de Rham subcomplex `W₀ → W₁ → W₂ → W₃`
  and discrete differential identities `\nabla \times \nabla = 0` and
  `\nabla \cdot \nabla \times = 0` (Eq. 37).
- `ceM₁`, `ceM₂`, `ceM₃`, `ceD₃`, `ceD₃T`, `ceR₂`, `ceR₂T`, `ceC₂`, `ceC₂_self_eq_zero`,
  `ceM₁_star`, `ceM₂_star`, `ceM₃_star`, `ceK₃`, `ceD₃_star`, `ceD₃_starT`: all 11 discrete
  3D finite element operators and their transposes (Eqs. 38a–38k).
- `DiscreteEulerDiagnostics`, `ceMomentumRHS`, `ceDensityRHS`, `ceThetaRHS`,
  `DiscreteEulerTendencies`: discrete diagnostic relations (Eqs. 39a–39d, Eq. 40) and
  semi-discrete coupled 3D compressible Euler prognostic equations (Eqs. 41a–41c).
- `discreteEulerEnergy`, `discreteEuler_energy_rhs_cancel`, `hasDerivAt_discreteEulerEnergy`,
  `discreteEuler_energy_conservation`: exact 9-term algebraic cancellation and semi-discrete
  energy conservation `\frac{d\mathcal{H}_{f,h}^{ce}}{dt} = 0` (Eq. 42).
- `discreteEulerEntropy`, `ceEntropyGradRho`, `discreteEulerEntropy_first_variation`,
  `discreteEuler_entropy_rhs_cancel`, `hasDerivAt_discreteEulerEntropy`,
  `discreteEuler_entropy_conservation`: variational derivatives of discrete entropy, exact
  4-term chain-rule-free cancellation, and `\frac{d\mathcal{S}_h^{ce}}{dt} = 0` (Eq. 43).
- `discreteEuler_mass_conservation`, `discreteEuler_potentialTemp_conservation`: global
  conservation of total mass and density-weighted potential temperature.
- `unitCompatibleComplex3D`, `unitDiscreteEuler_nontrivial_conservation`: concrete `[Nontrivial]`
  instantiation of `CompatibleComplex3D` over `Unit` with `MeasureTheory.Measure.count` and
  verification of nonzero energy and entropy conservation.

## Source correspondence

- `ThermalAtmos.tex`, Section 2.2 ("3D compressible Euler
  equations", lines 810–934), Eqs. (37)–(43), `\label{eq::ce_disc}`
  (`arXiv:2305.12343`).

## Formalization Notes

See `README.md#formalization-notes` for minor typographical discrepancies in Eqs. (38h),
(39a), and (39c) of `arXiv:2305.12343v1` corrected in this formalization.
-/

namespace Papers.arxiv_2305_12343.FiniteElement
export PaperLib.FiniteElement.HilbertComplex (
  IsDiscreteSubcomplex discreteDiffL rieszMass rieszMass_apply_apply rieszMass_symm_apply
  dualDiffL dualDiffL_apply_apply dualCodiffL dualCodiffL_apply_eq_dualDiffL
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
noncomputable section

namespace Papers.arxiv_2305_12343

open MeasureTheory
open scoped InnerProductSpace LinearPMap ENNReal

/-! ### 1. Continuity and Norm Helpers for 3D Cross Product and Exner Pressure -/

private lemma norm_cross3D_le (q U : Vec3) : ‖cross3D q U‖ ≤ ‖q‖ * ‖U‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, cross3D_apply_zero, cross3D_apply_one, cross3D_apply_two]
  nlinarith [sq_nonneg (q 0 * U 0 + q 1 * U 1 + q 2 * U 2)]

private lemma continuous_cross3D : Continuous (fun p : Vec3 × Vec3 ↦ cross3D p.1 p.2) := by
  have h1 : ∀ j : Fin 3, Continuous (fun p : Vec3 × Vec3 ↦ p.1 j) :=
    fun j ↦ (PiLp.continuous_apply 2 _ j).comp continuous_fst
  have h2 : ∀ j : Fin 3, Continuous (fun p : Vec3 × Vec3 ↦ p.2 j) :=
    fun j ↦ (PiLp.continuous_apply 2 _ j).comp continuous_snd
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  rcases i with ⟨_ | _ | _ | n, hi⟩
  · have hidx : (⟨0, hi⟩ : Fin 3) = 0 := rfl
    simp only [hidx, cross3D_apply_zero]
    exact ((h1 1).mul (h2 2)).sub ((h1 2).mul (h2 1))
  · have hidx : (⟨0 + 1, hi⟩ : Fin 3) = 1 := rfl
    simp only [hidx, cross3D_apply_one]
    exact ((h1 2).mul (h2 0)).sub ((h1 0).mul (h2 2))
  · have hidx : (⟨0 + 1 + 1, hi⟩ : Fin 3) = 2 := rfl
    simp only [hidx, cross3D_apply_two]
    exact ((h1 0).mul (h2 1)).sub ((h1 1).mul (h2 0))
  · omega

private lemma continuous_exnerPressure (gas : IdealGasConstants) :
    Continuous (exnerPressure gas) := by
  rw [exnerPressure_def]
  have hexp : 0 ≤ gas.gasConst / gas.c_v :=
    div_nonneg (le_of_lt gas.gasConst_pos) (le_of_lt gas.hc_v)
  have hbase : Continuous (fun Θ : ℝ ↦ gas.gasConst * Θ / gas.p_0) := by fun_prop
  exact continuous_const.mul (hbase.rpow_const fun _ ↦ Or.inr hexp)

private lemma continuous_internalEnergyDensity (gas : IdealGasConstants) :
    Continuous (internalEnergyDensity gas) := by
  rw [internalEnergyDensity_def]
  exact (continuous_const.mul continuous_id').mul (continuous_exnerPressure gas)


/-! ### 2. Compatible 3D Discrete de Rham Complex (Eq. 37) -/

/-- A conforming 3D discrete de Rham subcomplex `W₀ → W₁ → W₂ → W₃` in `L²(μ)` with finite-
dimensional bounded-multiplier subspaces and closed exterior differential operators `grad3DOp`,
`curl3DOp`, `div3DOp` (Section 2.2, Eq. 37). -/
structure CompatibleComplex3D {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) where
  /-- Conforming scalar `H¹` finite element subspace `W₀ ≤ L²(μ)`. -/
  W₀ : Submodule ℝ (Lp ℝ 2 μ)
  /-- Conforming vector `H(curl)` finite element subspace `W₁ ≤ L²(μ; ℝ³)`. -/
  W₁ : Submodule ℝ (Lp Vec3 2 μ)
  /-- Conforming vector `H(div)` finite element subspace `W₂ ≤ L²(μ; ℝ³)`. -/
  W₂ : Submodule ℝ (Lp Vec3 2 μ)
  /-- Conforming scalar `L²` finite element subspace `W₃ ≤ L²(μ)`. -/
  W₃ : Submodule ℝ (Lp ℝ 2 μ)
  /-- Finite-dimensionality of `W₀`. -/
  instFD₀ : FiniteDimensional ℝ W₀
  /-- Finite-dimensionality of `W₁`. -/
  instFD₁ : FiniteDimensional ℝ W₁
  /-- Finite-dimensionality of `W₂`. -/
  instFD₂ : FiniteDimensional ℝ W₂
  /-- Finite-dimensionality of `W₃`. -/
  instFD₃ : FiniteDimensional ℝ W₃
  /-- Essential boundedness of elements in `W₀`. -/
  memLp_top₀ : ∀ α : W₀, MemLp ((α : Lp ℝ 2 μ) : Ω → ℝ) ⊤ μ
  /-- Essential boundedness of elements in `W₁`. -/
  memLp_top₁ : ∀ ψ : W₁, MemLp ((ψ : Lp Vec3 2 μ) : Ω → Vec3) ⊤ μ
  /-- Essential boundedness of elements in `W₂`. -/
  memLp_top₂ : ∀ v : W₂, MemLp ((v : Lp Vec3 2 μ) : Ω → Vec3) ⊤ μ
  /-- Essential boundedness of elements in `W₃`. -/
  memLp_top₃ : ∀ φ : W₃, MemLp ((φ : Lp ℝ 2 μ) : Ω → ℝ) ⊤ μ
  /-- Closed gradient operator `∇ : D(∇) ⊆ L²(μ) → L²(μ; ℝ³)`. -/
  grad3DOp : Lp ℝ 2 μ →ₗ.[ℝ] Lp Vec3 2 μ
  /-- Closed curl operator `∇× : D(∇×) ⊆ L²(μ; ℝ³) → L²(μ; ℝ³)`. -/
  curl3DOp : Lp Vec3 2 μ →ₗ.[ℝ] Lp Vec3 2 μ
  /-- Closed divergence operator `∇· : D(∇·) ⊆ L²(μ; ℝ³) → L²(μ)`. -/
  div3DOp : Lp Vec3 2 μ →ₗ.[ℝ] Lp ℝ 2 μ
  /-- Cochain pair `(∇, ∇×)` satisfying `range(∇) ≤ ker(∇×)`. -/
  cochain_grad_curl : PaperLib.FiniteElement.HilbertComplex.IsCochainPair grad3DOp curl3DOp
  /-- Cochain pair `(∇×, ∇·)` satisfying `range(∇×) ≤ ker(∇·)`. -/
  cochain_curl_div : PaperLib.FiniteElement.HilbertComplex.IsCochainPair curl3DOp div3DOp
  /-- Conforming subcomplex condition on `(W₀, W₁, W₂)`. -/
  subcomplex₀₁₂ : FiniteElement.IsDiscreteSubcomplex grad3DOp curl3DOp W₀ W₁ W₂
  /-- Conforming subcomplex condition on `(W₁, W₂, W₃)`. -/
  subcomplex₁₂₃ : FiniteElement.IsDiscreteSubcomplex curl3DOp div3DOp W₁ W₂ W₃

namespace CompatibleComplex3D

section ComplexOps
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (C : CompatibleComplex3D μ)

/-- Finite-dimensionality of `C.W₀`. -/
instance instFiniteDimensionalW₀ : FiniteDimensional ℝ C.W₀ := C.instFD₀
/-- Finite-dimensionality of `C.W₁`. -/
instance instFiniteDimensionalW₁ : FiniteDimensional ℝ C.W₁ := C.instFD₁
/-- Finite-dimensionality of `C.W₂`. -/
instance instFiniteDimensionalW₂ : FiniteDimensional ℝ C.W₂ := C.instFD₂
/-- Finite-dimensionality of `C.W₃`. -/
instance instFiniteDimensionalW₃ : FiniteDimensional ℝ C.W₃ := C.instFD₃
/-- Hilbert completeness of `C.W₀`. -/
instance instCompleteSpaceW₀ : CompleteSpace C.W₀ :=
  C.subcomplex₀₁₂.fst.isClosed_dom.completeSpace_coe
/-- Hilbert completeness of `C.W₁`. -/
instance instCompleteSpaceW₁ : CompleteSpace C.W₁ :=
  C.subcomplex₀₁₂.fst.isClosed_cod.completeSpace_coe
/-- Hilbert completeness of `C.W₂`. -/
instance instCompleteSpaceW₂ : CompleteSpace C.W₂ :=
  C.subcomplex₁₂₃.fst.isClosed_cod.completeSpace_coe
/-- Hilbert completeness of `C.W₃`. -/
instance instCompleteSpaceW₃ : CompleteSpace C.W₃ :=
  C.subcomplex₁₂₃.snd.isClosed_cod.completeSpace_coe

/-- Bounded discrete gradient operator `∇_h : W₀ →L[ℝ] W₁`. -/
@[expose] def grad3D : C.W₀ →L[ℝ] C.W₁ :=
  FiniteElement.discreteDiffL C.cochain_grad_curl.isClosed_fst C.subcomplex₀₁₂.fst

/-- Definitional unfolding of `CompatibleComplex3D.grad3D`. -/
theorem grad3D_def : C.grad3D =
    FiniteElement.discreteDiffL C.cochain_grad_curl.isClosed_fst C.subcomplex₀₁₂.fst := rfl

/-- Evaluation of `C.grad3D α` in `Lp Vec3 2 μ`. -/
@[simp] theorem grad3D_coe_apply (α : C.W₀) : (C.grad3D α : Lp Vec3 2 μ) =
    C.grad3DOp ⟨(α : Lp ℝ 2 μ), C.subcomplex₀₁₂.fst.le_domain α.2⟩ := rfl

/-- Bounded discrete curl operator `∇×_h : W₁ →L[ℝ] W₂`. -/
@[expose] def curl3D : C.W₁ →L[ℝ] C.W₂ :=
  FiniteElement.discreteDiffL C.cochain_grad_curl.isClosed_snd C.subcomplex₀₁₂.snd

/-- Definitional unfolding of `CompatibleComplex3D.curl3D`. -/
theorem curl3D_def : C.curl3D =
    FiniteElement.discreteDiffL C.cochain_grad_curl.isClosed_snd C.subcomplex₀₁₂.snd := rfl

/-- Evaluation of `C.curl3D ψ` in `Lp Vec3 2 μ`. -/
@[simp] theorem curl3D_coe_apply (ψ : C.W₁) : (C.curl3D ψ : Lp Vec3 2 μ) =
    C.curl3DOp ⟨(ψ : Lp Vec3 2 μ), C.subcomplex₀₁₂.snd.le_domain ψ.2⟩ := rfl

/-- Bounded discrete divergence operator `∇·_h : W₂ →L[ℝ] W₃`. -/
@[expose] def div3D : C.W₂ →L[ℝ] C.W₃ :=
  FiniteElement.discreteDiffL C.cochain_curl_div.isClosed_snd C.subcomplex₁₂₃.snd

/-- Definitional unfolding of `CompatibleComplex3D.div3D`. -/
theorem div3D_def : C.div3D =
    FiniteElement.discreteDiffL C.cochain_curl_div.isClosed_snd C.subcomplex₁₂₃.snd := rfl

/-- Evaluation of `C.div3D v` in `Lp ℝ 2 μ`. -/
@[simp] theorem div3D_coe_apply (v : C.W₂) : (C.div3D v : Lp ℝ 2 μ) =
    C.div3DOp ⟨(v : Lp Vec3 2 μ), C.subcomplex₁₂₃.snd.le_domain v.2⟩ := rfl

/-- Discrete de Rham exactness identity `∇×_h (∇_h α) = 0` (Eq. 37). -/
theorem curl3D_grad3D_eq_zero (α : C.W₀) : C.curl3D (C.grad3D α) = 0 := by
  apply Subtype.ext
  rw [ZeroMemClass.coe_zero, curl3D_coe_apply]
  exact LinearPMap.coe_mem_ker_iff.mp
    (C.cochain_grad_curl.range_le_ker
      (PaperLib.LinearPMap.mem_range.mpr
        ⟨⟨(α : Lp ℝ 2 μ), C.subcomplex₀₁₂.fst.le_domain α.2⟩, rfl⟩))

/-- Discrete de Rham exactness identity `∇·_h (∇×_h ψ) = 0` (Eq. 37). -/
theorem div3D_curl3D_eq_zero (ψ : C.W₁) : C.div3D (C.curl3D ψ) = 0 := by
  apply Subtype.ext
  rw [ZeroMemClass.coe_zero, div3D_coe_apply]
  exact LinearPMap.coe_mem_ker_iff.mp
    (C.cochain_curl_div.range_le_ker
      (PaperLib.LinearPMap.mem_range.mpr
        ⟨⟨(ψ : Lp Vec3 2 μ), C.subcomplex₀₁₂.snd.le_domain ψ.2⟩, rfl⟩))

/-! ### 3. Discrete 3D Finite Element Operators (Eqs. 38a–38k) -/

/-- Mass operator `M₁ : W₁ ≃ₗᵢ[ℝ] StrongDual ℝ W₁` mapping `ψ ↦ ⟪ψ, ·⟫_ℝ` (Eq. 38a). -/
@[expose] def ceM₁ : C.W₁ ≃ₗᵢ[ℝ] StrongDual ℝ C.W₁ := FiniteElement.rieszMass C.W₁

/-- Definitional unfolding of `ceM₁`. -/
theorem ceM₁_def : C.ceM₁ = FiniteElement.rieszMass C.W₁ := rfl

/-- Evaluation of `ceM₁ ψ` on `χ : W₁`. -/
@[simp] theorem ceM₁_apply_apply (ψ χ : C.W₁) : C.ceM₁ ψ χ = ⟪ψ, χ⟫_ℝ :=
  FiniteElement.rieszMass_apply_apply ψ χ

/-- Inverse property `⟪ceM₁.symm ℓ, χ⟫_ℝ = ℓ χ`. -/
theorem ceM₁_symm_apply (ℓ : StrongDual ℝ C.W₁) (χ : C.W₁) : ⟪C.ceM₁.symm ℓ, χ⟫_ℝ = ℓ χ :=
  FiniteElement.rieszMass_symm_apply ℓ χ

/-- Mass operator `M₂ : W₂ ≃ₗᵢ[ℝ] StrongDual ℝ W₂` mapping `v ↦ ⟪v, ·⟫_ℝ` (Eq. 38b). -/
@[expose] def ceM₂ : C.W₂ ≃ₗᵢ[ℝ] StrongDual ℝ C.W₂ := FiniteElement.rieszMass C.W₂

/-- Definitional unfolding of `ceM₂`. -/
theorem ceM₂_def : C.ceM₂ = FiniteElement.rieszMass C.W₂ := rfl

/-- Evaluation of `ceM₂ v` on `w : W₂`. -/
@[simp] theorem ceM₂_apply_apply (v w : C.W₂) : C.ceM₂ v w = ⟪v, w⟫_ℝ :=
  FiniteElement.rieszMass_apply_apply v w

/-- Inverse property `⟪ceM₂.symm ℓ, w⟫_ℝ = ℓ w`. -/
theorem ceM₂_symm_apply (ℓ : StrongDual ℝ C.W₂) (w : C.W₂) : ⟪C.ceM₂.symm ℓ, w⟫_ℝ = ℓ w :=
  FiniteElement.rieszMass_symm_apply ℓ w

private lemma ceM₂_symm_pairing_comm (ℓ₁ ℓ₂ : StrongDual ℝ C.W₂) :
    ℓ₁ (C.ceM₂.symm ℓ₂) = ℓ₂ (C.ceM₂.symm ℓ₁) := by
  rw [← C.ceM₂_symm_apply ℓ₁, real_inner_comm, C.ceM₂_symm_apply]

/-- Mass operator `M₃ : W₃ ≃ₗᵢ[ℝ] StrongDual ℝ W₃` mapping `φ ↦ ⟪φ, ·⟫_ℝ` (Eq. 38c). -/
@[expose] def ceM₃ : C.W₃ ≃ₗᵢ[ℝ] StrongDual ℝ C.W₃ := FiniteElement.rieszMass C.W₃

/-- Definitional unfolding of `ceM₃`. -/
theorem ceM₃_def : C.ceM₃ = FiniteElement.rieszMass C.W₃ := rfl

/-- Evaluation of `ceM₃ φ` on `ψ : W₃`. -/
@[simp] theorem ceM₃_apply_apply (φ ψ : C.W₃) : C.ceM₃ φ ψ = ⟪φ, ψ⟫_ℝ :=
  FiniteElement.rieszMass_apply_apply φ ψ

/-- Inverse property `⟪ceM₃.symm ℓ, ψ⟫_ℝ = ℓ ψ`. -/
theorem ceM₃_symm_apply (ℓ : StrongDual ℝ C.W₃) (ψ : C.W₃) : ⟪C.ceM₃.symm ℓ, ψ⟫_ℝ = ℓ ψ :=
  FiniteElement.rieszMass_symm_apply ℓ ψ

private lemma ceM₃_symm_pairing_comm (ℓ₁ ℓ₂ : StrongDual ℝ C.W₃) :
    ℓ₁ (C.ceM₃.symm ℓ₂) = ℓ₂ (C.ceM₃.symm ℓ₁) := by
  rw [← C.ceM₃_symm_apply ℓ₁, real_inner_comm, C.ceM₃_symm_apply]

/-- Strong discrete divergence operator `D₃ : W₂ →L[ℝ] StrongDual ℝ W₃` (Eq. 38d). -/
@[expose] def ceD₃ : C.W₂ →L[ℝ] StrongDual ℝ C.W₃ :=
  FiniteElement.dualDiffL C.cochain_curl_div.isClosed_snd C.subcomplex₁₂₃.snd

/-- Definitional unfolding of `ceD₃`. -/
theorem ceD₃_def :
    C.ceD₃ = FiniteElement.dualDiffL C.cochain_curl_div.isClosed_snd C.subcomplex₁₂₃.snd := rfl

/-- Evaluation of `ceD₃ v` on `φ : W₃`. -/
@[simp] theorem ceD₃_apply_apply (v : C.W₂) (φ : C.W₃) :
    C.ceD₃ v φ =
      ⟪C.div3DOp ⟨(v : Lp Vec3 2 μ), C.subcomplex₁₂₃.snd.le_domain v.2⟩, (φ : Lp ℝ 2 μ)⟫_ℝ :=
  FiniteElement.dualDiffL_apply_apply _ _ v φ

/-- Identification `ceD₃ v = ceM₃ (C.div3D v)`. -/
theorem ceD₃_eq_ceM₃_div3D (v : C.W₂) : C.ceD₃ v = C.ceM₃ (C.div3D v) := by
  ext φ
  rw [ceD₃_apply_apply, ceM₃_apply_apply]
  rfl

/-- Weak discrete gradient transpose `D₃ᵀ : W₃ →L[ℝ] StrongDual ℝ W₂` (Eq. 38d). -/
@[expose] def ceD₃T : C.W₃ →L[ℝ] StrongDual ℝ C.W₂ :=
  FiniteElement.dualCodiffL C.cochain_curl_div.isClosed_snd C.subcomplex₁₂₃.snd

/-- Definitional unfolding of `ceD₃T`. -/
theorem ceD₃T_def :
    C.ceD₃T =
      FiniteElement.dualCodiffL C.cochain_curl_div.isClosed_snd C.subcomplex₁₂₃.snd := rfl

/-- Transpose symmetry `ceD₃T φ v = ceD₃ v φ`. -/
@[simp] theorem ceD₃T_apply_apply (φ : C.W₃) (v : C.W₂) : C.ceD₃T φ v = C.ceD₃ v φ :=
  FiniteElement.dualCodiffL_apply_eq_dualDiffL _ _ φ v

/-- Strong discrete curl operator `R₂ : W₁ →L[ℝ] StrongDual ℝ W₂` (Eq. 38e). -/
@[expose] def ceR₂ : C.W₁ →L[ℝ] StrongDual ℝ C.W₂ :=
  FiniteElement.dualDiffL C.cochain_grad_curl.isClosed_snd C.subcomplex₀₁₂.snd

/-- Definitional unfolding of `ceR₂`. -/
theorem ceR₂_def :
    C.ceR₂ = FiniteElement.dualDiffL C.cochain_grad_curl.isClosed_snd C.subcomplex₀₁₂.snd := rfl

/-- Evaluation of `ceR₂ ψ` on `v : W₂`. -/
@[simp] theorem ceR₂_apply_apply (ψ : C.W₁) (v : C.W₂) :
    C.ceR₂ ψ v =
      ⟪C.curl3DOp ⟨(ψ : Lp Vec3 2 μ), C.subcomplex₀₁₂.snd.le_domain ψ.2⟩, (v : Lp Vec3 2 μ)⟫_ℝ :=
  FiniteElement.dualDiffL_apply_apply _ _ ψ v

/-- Weak discrete curl transpose `R₂ᵀ : W₂ →L[ℝ] StrongDual ℝ W₁` (Eq. 38e). -/
@[expose] def ceR₂T : C.W₂ →L[ℝ] StrongDual ℝ C.W₁ :=
  FiniteElement.dualCodiffL C.cochain_grad_curl.isClosed_snd C.subcomplex₀₁₂.snd

/-- Definitional unfolding of `ceR₂T`. -/
theorem ceR₂T_def :
    C.ceR₂T =
      FiniteElement.dualCodiffL C.cochain_grad_curl.isClosed_snd C.subcomplex₀₁₂.snd := rfl

/-- Transpose symmetry `ceR₂T v ψ = ceR₂ ψ v`. -/
@[simp] theorem ceR₂T_apply_apply (v : C.W₂) (ψ : C.W₁) : C.ceR₂T v ψ = C.ceR₂ ψ v :=
  FiniteElement.dualCodiffL_apply_eq_dualDiffL _ _ v ψ

end ComplexOps

/-- Square-integrability of the pointwise 3D cross product of `W₁` and `W₂` elements. -/
lemma memLp_two_cross3D {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (C : CompatibleComplex3D μ) (ψ : C.W₁) (v : C.W₂) :
    MemLp (fun x ↦ cross3D ((ψ : Lp Vec3 2 μ) x) ((v : Lp Vec3 2 μ) x)) 2 μ :=
  (C.memLp_top₁ ψ).of_bilin (fun a b : Vec3 ↦ cross3D a b) (1 : NNReal)
    (Lp.memLp (v : Lp Vec3 2 μ)) continuous_cross3D
    (Filter.Eventually.of_forall fun x ↦ by
      rw [one_mul]
      exact_mod_cast norm_cross3D_le ((ψ : Lp Vec3 2 μ) x) ((v : Lp Vec3 2 μ) x))

section WeightedOps
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (C : CompatibleComplex3D μ)

/-- Discrete Coriolis / Lamb cross-product operator `C₂(ψ_h, v_h) := ⟪ψ_h × v_h, ·⟫_ℝ`
(Eq. 38f). -/
@[expose] def ceC₂ (ψ : C.W₁) (v : C.W₂) : StrongDual ℝ C.W₂ :=
  (InnerProductSpace.toDual ℝ (Lp Vec3 2 μ)
    ((memLp_two_cross3D C ψ v).toLp _)).comp C.W₂.subtypeL

/-- Definitional unfolding of `ceC₂`. -/
theorem ceC₂_def (ψ : C.W₁) (v : C.W₂) :
    C.ceC₂ ψ v =
      (InnerProductSpace.toDual ℝ (Lp Vec3 2 μ)
        ((memLp_two_cross3D C ψ v).toLp _)).comp C.W₂.subtypeL := rfl

/-- Pointwise integral evaluation of `ceC₂`. -/
@[simp] theorem ceC₂_apply (ψ : C.W₁) (v w : C.W₂) :
    C.ceC₂ ψ v w =
      ∫ x, ⟪cross3D ((ψ : Lp Vec3 2 μ) x) ((v : Lp Vec3 2 μ) x),
        (w : Lp Vec3 2 μ) x⟫_ℝ ∂μ := by
  change InnerProductSpace.toDual ℝ (Lp Vec3 2 μ)
    ((memLp_two_cross3D C ψ v).toLp _) (w : Lp Vec3 2 μ) = _
  rw [InnerProductSpace.toDual_apply_apply, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_two_cross3D C ψ v).coeFn_toLp] with x hx; rw [hx]

/-- Vanishing of self-pairing `C₂(ψ_h, v_h)(v_h) = 0`. -/
theorem ceC₂_self_eq_zero (ψ : C.W₁) (v : C.W₂) : C.ceC₂ ψ v v = 0 := by
  rw [ceC₂_apply]; simp [real_inner_comm ((v : Lp Vec3 2 μ) _), inner_cross3D_self]

/-- Skew-symmetry of `ceC₂`: `C₂(ψ_h, v_h)(w_h) = -C₂(ψ_h, w_h)(v_h)`. -/
theorem ceC₂_skew (ψ : C.W₁) (v w : C.W₂) : C.ceC₂ ψ v w = -C.ceC₂ ψ w v := by
  rw [ceC₂_apply, ceC₂_apply, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
  rw [real_inner_comm ((w : Lp Vec3 2 μ) x) _, real_inner_comm ((v : Lp Vec3 2 μ) x) _]
  exact inner_cross3D_skew ((ψ : Lp Vec3 2 μ) x) ((v : Lp Vec3 2 μ) x) ((w : Lp Vec3 2 μ) x)

/-- Weighted `W₁` mass operator `M₁*(ψ_h, φ_h) := ⟪φ_h ψ_h, ·⟫_ℝ` (Eq. 38g). -/
@[expose] def ceM₁_star (ψ : C.W₁) (φ : C.W₃) : StrongDual ℝ C.W₁ :=
  FiniteElement.lpVecMulDual μ (ψ : Lp Vec3 2 μ) (φ : Lp ℝ 2 μ) (C.memLp_top₃ φ)

/-- Definitional unfolding of `ceM₁_star`. -/
theorem ceM₁_star_def (ψ : C.W₁) (φ : C.W₃) : C.ceM₁_star ψ φ =
    FiniteElement.lpVecMulDual μ (ψ : Lp Vec3 2 μ) (φ : Lp ℝ 2 μ) (C.memLp_top₃ φ) := rfl

/-- Pointwise integral evaluation of `ceM₁_star`. -/
@[simp] theorem ceM₁_star_apply (ψ : C.W₁) (φ : C.W₃) (χ : C.W₁) :
    C.ceM₁_star ψ φ χ = ∫ x, ⟪((φ : Lp ℝ 2 μ) : Ω → ℝ) x • ((ψ : Lp Vec3 2 μ) : Ω → Vec3) x,
      ((χ : Lp Vec3 2 μ) : Ω → Vec3) x⟫_ℝ ∂μ :=
  FiniteElement.lpVecMulDual_apply μ _ _ _ χ

/-- Weighted `W₂` mass operator `M₂*(v_h, φ_h) := ⟪φ_h v_h, ·⟫_ℝ` (Eq. 38h, corrected codomain
`StrongDual ℝ W₂`). -/
@[expose] def ceM₂_star (v : C.W₂) (φ : C.W₃) : StrongDual ℝ C.W₂ :=
  FiniteElement.lpVecMulDual μ (v : Lp Vec3 2 μ) (φ : Lp ℝ 2 μ) (C.memLp_top₃ φ)

/-- Definitional unfolding of `ceM₂_star`. -/
theorem ceM₂_star_def (v : C.W₂) (φ : C.W₃) : C.ceM₂_star v φ =
    FiniteElement.lpVecMulDual μ (v : Lp Vec3 2 μ) (φ : Lp ℝ 2 μ) (C.memLp_top₃ φ) := rfl

/-- Pointwise integral evaluation of `ceM₂_star`. -/
@[simp] theorem ceM₂_star_apply (v : C.W₂) (φ : C.W₃) (w : C.W₂) :
    C.ceM₂_star v φ w = ∫ x, ⟪((φ : Lp ℝ 2 μ) : Ω → ℝ) x • ((v : Lp Vec3 2 μ) : Ω → Vec3) x,
      ((w : Lp Vec3 2 μ) : Ω → Vec3) x⟫_ℝ ∂μ :=
  FiniteElement.lpVecMulDual_apply μ _ _ _ w

/-- Self-adjointness `ceM₂_star v φ w = ceM₂_star w φ v`. -/
theorem ceM₂_star_self_adjoint (φ : C.W₃) (v w : C.W₂) :
    C.ceM₂_star v φ w = C.ceM₂_star w φ v :=
  FiniteElement.lpVecMulDual_self_adjoint μ (φ : Lp ℝ 2 μ) (C.memLp_top₃ φ) v w

/-- Weighted `W₃` mass operator `M₃*(φ₁, φ₂) := ⟪φ₁ φ₂, ·⟫_ℝ` (Eq. 38i). -/
@[expose] def ceM₃_star (φ₁ φ₂ : C.W₃) : StrongDual ℝ C.W₃ :=
  FiniteElement.lpScalarMulDual μ (φ₁ : Lp ℝ 2 μ) (φ₂ : Lp ℝ 2 μ) (C.memLp_top₃ φ₁)

/-- Definitional unfolding of `ceM₃_star`. -/
theorem ceM₃_star_def (φ₁ φ₂ : C.W₃) : C.ceM₃_star φ₁ φ₂ =
    FiniteElement.lpScalarMulDual μ (φ₁ : Lp ℝ 2 μ) (φ₂ : Lp ℝ 2 μ) (C.memLp_top₃ φ₁) := rfl

/-- Pointwise integral evaluation of `ceM₃_star`. -/
@[simp] theorem ceM₃_star_apply (φ₁ φ₂ ψ : C.W₃) :
    C.ceM₃_star φ₁ φ₂ ψ = ∫ x, (((φ₁ : Lp ℝ 2 μ) : Ω → ℝ) x * ((φ₂ : Lp ℝ 2 μ) : Ω → ℝ) x) *
      ((ψ : Lp ℝ 2 μ) : Ω → ℝ) x ∂μ :=
  FiniteElement.lpScalarMulDual_apply μ _ _ _ ψ

/-- Commutativity `ceM₃_star φ₁ φ₂ ψ = ceM₃_star φ₂ φ₁ ψ`. -/
theorem ceM₃_star_symm (φ₁ φ₂ ψ : C.W₃) : C.ceM₃_star φ₁ φ₂ ψ = C.ceM₃_star φ₂ φ₁ ψ :=
  FiniteElement.lpScalarMulDual_symm μ _ _ (C.memLp_top₃ φ₁) (C.memLp_top₃ φ₂) ψ

/-- Symmetry `ceM₃_star φ₁ φ₂ ψ = ceM₃_star φ₁ ψ φ₂`. -/
theorem ceM₃_star_right_comm (φ₁ φ₂ ψ : C.W₃) : C.ceM₃_star φ₁ φ₂ ψ = C.ceM₃_star φ₁ ψ φ₂ :=
  FiniteElement.lpScalarMulDual_right_comm μ (φ₁ : Lp ℝ 2 μ) (C.memLp_top₃ φ₁) φ₂ ψ

/-- Kinetic-energy / vector inner-product operator `K₃(v₁, v₂) := ⟪v₁ · v₂, ·⟫_ℝ` (Eq. 38j). -/
@[expose] def ceK₃ (v₁ v₂ : C.W₂) : StrongDual ℝ C.W₃ :=
  FiniteElement.lpVecDotDual μ (v₁ : Lp Vec3 2 μ) (v₂ : Lp Vec3 2 μ) (C.memLp_top₂ v₁)

/-- Definitional unfolding of `ceK₃`. -/
theorem ceK₃_def (v₁ v₂ : C.W₂) : C.ceK₃ v₁ v₂ =
    FiniteElement.lpVecDotDual μ (v₁ : Lp Vec3 2 μ) (v₂ : Lp Vec3 2 μ) (C.memLp_top₂ v₁) := rfl

/-- Pointwise integral evaluation of `ceK₃`. -/
@[simp] theorem ceK₃_apply (v₁ v₂ : C.W₂) (φ : C.W₃) :
    C.ceK₃ v₁ v₂ φ =
      ∫ x, ⟪((v₁ : Lp Vec3 2 μ) : Ω → Vec3) x, ((v₂ : Lp Vec3 2 μ) : Ω → Vec3) x⟫_ℝ *
        ((φ : Lp ℝ 2 μ) : Ω → ℝ) x ∂μ :=
  FiniteElement.lpVecDotDual_apply μ _ _ _ φ

/-- Symmetry `ceK₃ v₁ v₂ φ = ceK₃ v₂ v₁ φ`. -/
theorem ceK₃_symm (v₁ v₂ : C.W₂) (φ : C.W₃) : C.ceK₃ v₁ v₂ φ = C.ceK₃ v₂ v₁ φ := by
  rw [ceK₃_apply, ceK₃_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [real_inner_comm]

/-- Duality identity `ceM₂_star v₁ φ v₂ = ceK₃ v₁ v₂ φ`. -/
theorem ceM₂_star_eq_ceK₃ (v₁ v₂ : C.W₂) (φ : C.W₃) : C.ceM₂_star v₁ φ v₂ = C.ceK₃ v₁ v₂ φ :=
  FiniteElement.lpVecMulDual_eq_lpVecDotDual μ (v₁ : Lp Vec3 2 μ) (C.memLp_top₂ v₁) v₂ φ
    (C.memLp_top₃ φ)

/-- Weighted discrete divergence operator `D₃*(v_h, φ_h) := ⟪∇· v_h, φ_h ·⟫_ℝ` (Eq. 38k). -/
@[expose] def ceD₃_star (v : C.W₂) (φ : C.W₃) : StrongDual ℝ C.W₃ :=
  C.ceM₃_star (C.div3D v) φ

/-- Definitional unfolding of `ceD₃_star`. -/
theorem ceD₃_star_def (v : C.W₂) (φ : C.W₃) :
    C.ceD₃_star v φ = C.ceM₃_star (C.div3D v) φ := rfl

/-- Pointwise integral evaluation of `ceD₃_star`. -/
@[simp] theorem ceD₃_star_apply (v : C.W₂) (φ ψ : C.W₃) :
    C.ceD₃_star v φ ψ =
      ∫ x, ⟪((C.div3DOp ⟨(v : Lp Vec3 2 μ), C.subcomplex₁₂₃.snd.le_domain v.2⟩ : Lp ℝ 2 μ) :
        Ω → ℝ) x, ((φ : Lp ℝ 2 μ) : Ω → ℝ) x * ((ψ : Lp ℝ 2 μ) : Ω → ℝ) x⟫_ℝ ∂μ := by
  rw [ceD₃_star_def, ceM₃_star_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [RCLike.inner_apply, conj_trivial, div3D_coe_apply]; ring

/-- Transpose `D₃*ᵀ(θ_h, exner_h) : StrongDual ℝ W₂` satisfying
`D₃*ᵀ(θ_h, exner_h)(v) = D₃*(v, θ_h)(exner_h)`. -/
@[expose] def ceD₃_starT (θ exner : C.W₃) : StrongDual ℝ C.W₂ :=
  (C.ceM₃_star θ exner).comp C.div3D

/-- Definitional unfolding of `ceD₃_starT`. -/
theorem ceD₃_starT_def (θ exner : C.W₃) :
    C.ceD₃_starT θ exner = (C.ceM₃_star θ exner).comp C.div3D := rfl

/-- Evaluation identity `ceD₃_starT θ exner v = ceD₃_star v θ exner`. -/
@[simp] theorem ceD₃_starT_apply (θ exner : C.W₃) (v : C.W₂) :
    C.ceD₃_starT θ exner v = C.ceD₃_star v θ exner := by
  rw [ceD₃_starT_def, ContinuousLinearMap.comp_apply, ceD₃_star_def, ceM₃_star_right_comm,
    ceM₃_star_symm]

end WeightedOps

/-! ### 4. Diagnostic Relations (Eqs. 39a–39d, 40) and Semi-Discrete Equations (Eqs. 41a–41c) -/

/-- Discrete diagnostic variables `(q_h, U_h, Φ_h, exner_h, θ_h)` satisfying Eqs. (39a)–(39d)
and Eq. (40). -/
structure DiscreteEulerDiagnostics {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (C : CompatibleComplex3D μ) (gas : IdealGasConstants) (gz f_cor : Lp ℝ 2 μ) (e_z : Vec3)
    (u_h : C.W₂) (ρ_h Θ_h : C.W₃) where
  /-- Discrete potential vorticity `q_h ∈ W₁`. -/
  q_h : C.W₁
  /-- Discrete mass flux `U_h ∈ W₂`. -/
  U_h : C.W₂
  /-- Discrete Bernoulli potential `Φ_h ∈ W₃`. -/
  Φ_h : C.W₃
  /-- Discrete Exner pressure `\Pi_h ∈ W₃`. -/
  exner_h : C.W₃
  /-- Discrete potential temperature `θ_h ∈ W₃`. -/
  θ_h : C.W₃
  /-- Potential vorticity relation `M₁*(q_h, ρ_h) = -R₂ᵀ u_h + ⟪·, f e_z⟫_ℝ` (Eq. 39a). -/
  vorticity_eq : ∀ ψ : C.W₁, C.ceM₁_star q_h ρ_h ψ =
    -C.ceR₂T u_h ψ + ∫ x, ⟪((ψ : Lp Vec3 2 μ) : Ω → Vec3) x, ((f_cor : Ω → ℝ) x) • e_z⟫_ℝ ∂μ
  /-- Mass flux relation `M₂ U_h = M₂*(u_h, ρ_h)` (Eq. 39b). -/
  massFlux_eq : C.ceM₂ U_h = C.ceM₂_star u_h ρ_h
  /-- Bernoulli potential relation `M₃ Φ_h = \frac{1}{2} K₃(u_h, u_h) + ⟪·, g z⟫_ℝ` (Eq. 39c). -/
  bernoulli_eq : ∀ φ : C.W₃, C.ceM₃ Φ_h φ =
    (1 / 2 : ℝ) * C.ceK₃ u_h u_h φ + ∫ x, ((φ : Lp ℝ 2 μ) : Ω → ℝ) x * (gz : Ω → ℝ) x ∂μ
  /-- Exner pressure relation `M₃ \Pi_h = ⟪·, \Pi(\Theta_h)⟫_ℝ` (Eq. 39d). -/
  exner_eq : ∀ φ : C.W₃, C.ceM₃ exner_h φ =
    ∫ x, ((φ : Lp ℝ 2 μ) : Ω → ℝ) x * exnerPressure gas (((Θ_h : Lp ℝ 2 μ) : Ω → ℝ) x) ∂μ
  /-- Diagnostic potential temperature relation `M₃*(ρ_h, θ_h) = M₃ Θ_h` (Eq. 40). -/
  potentialTemp_eq : C.ceM₃_star ρ_h θ_h = C.ceM₃ Θ_h

section PrognosticAndConservation
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (C : CompatibleComplex3D μ)

/-- Right-hand side of the semi-discrete momentum equation (Eq. 41a). -/
@[expose] def ceMomentumRHS (q_h : C.W₁) (U_h : C.W₂) (θ_h Φ_h exner_h : C.W₃) :
    StrongDual ℝ C.W₂ :=
  -C.ceC₂ q_h U_h + C.ceD₃T Φ_h +
    (1 / 2 : ℝ) • C.ceM₂_star (C.ceM₂.symm (C.ceD₃T exner_h)) θ_h +
    (1 / 2 : ℝ) • C.ceD₃_starT θ_h exner_h -
    (1 / 2 : ℝ) • C.ceM₂_star (C.ceM₂.symm (C.ceD₃T θ_h)) exner_h

/-- Definitional unfolding of `ceMomentumRHS`. -/
theorem ceMomentumRHS_def (q_h : C.W₁) (U_h : C.W₂) (θ_h Φ_h exner_h : C.W₃) :
    C.ceMomentumRHS q_h U_h θ_h Φ_h exner_h =
      -C.ceC₂ q_h U_h + C.ceD₃T Φ_h +
        (1 / 2 : ℝ) • C.ceM₂_star (C.ceM₂.symm (C.ceD₃T exner_h)) θ_h +
        (1 / 2 : ℝ) • C.ceD₃_starT θ_h exner_h -
        (1 / 2 : ℝ) • C.ceM₂_star (C.ceM₂.symm (C.ceD₃T θ_h)) exner_h := rfl

/-- Right-hand side of the semi-discrete continuity equation (Eq. 41b). -/
@[expose] def ceDensityRHS (U_h : C.W₂) : StrongDual ℝ C.W₃ := -C.ceD₃ U_h

/-- Definitional unfolding of `ceDensityRHS`. -/
theorem ceDensityRHS_def (U_h : C.W₂) : C.ceDensityRHS U_h = -C.ceD₃ U_h := rfl

/-- Right-hand side of the semi-discrete density-weighted potential temperature equation
(Eq. 41c). -/
@[expose] def ceThetaRHS (U_h : C.W₂) (θ_h : C.W₃) : StrongDual ℝ C.W₃ :=
  -(1 / 2 : ℝ) • C.ceD₃ (C.ceM₂.symm (C.ceM₂_star U_h θ_h)) -
    (1 / 2 : ℝ) • C.ceM₃_star θ_h (C.ceM₃.symm (C.ceD₃ U_h)) +
    (1 / 2 : ℝ) • C.ceK₃ (C.ceM₂.symm (C.ceD₃T θ_h)) U_h

/-- Definitional unfolding of `ceThetaRHS`. -/
theorem ceThetaRHS_def (U_h : C.W₂) (θ_h : C.W₃) :
    C.ceThetaRHS U_h θ_h =
      -(1 / 2 : ℝ) • C.ceD₃ (C.ceM₂.symm (C.ceM₂_star U_h θ_h)) -
        (1 / 2 : ℝ) • C.ceM₃_star θ_h (C.ceM₃.symm (C.ceD₃ U_h)) +
        (1 / 2 : ℝ) • C.ceK₃ (C.ceM₂.symm (C.ceD₃T θ_h)) U_h := rfl

/-- Semi-discrete coupled 3D compressible Euler tendency equations (Eqs. 41a–41c). -/
structure DiscreteEulerTendencies (q_h : C.W₁) (U_h : C.W₂) (θ_h Φ_h exner_h : C.W₃)
    (du_dt : C.W₂) (dρ_dt dΘ_dt : C.W₃) : Prop where
  /-- Momentum tendency equation `M₂ (du_h/dt) = ceMomentumRHS` (Eq. 41a). -/
  momentum_tendency : C.ceM₂ du_dt = C.ceMomentumRHS q_h U_h θ_h Φ_h exner_h
  /-- Continuity tendency equation `M₃ (dρ_h/dt) = -D₃ U_h` (Eq. 41b). -/
  density_tendency : C.ceM₃ dρ_dt = C.ceDensityRHS U_h
  /-- Potential temperature tendency equation `M₃ (dΘ_h/dt) = ceThetaRHS` (Eq. 41c). -/
  theta_tendency : C.ceM₃ dΘ_dt = C.ceThetaRHS U_h θ_h

/-! ### 5. Theorem 1: Discrete 3D Compressible Euler Energy Conservation (Eq. 42) -/

/-- Discrete total energy functional `\mathcal{H}_{f,h}^{ce}(u_h, \rho_h, \Theta_h)`. -/
@[expose] def discreteEulerEnergy (gas : IdealGasConstants) (gz : Lp ℝ 2 μ)
    (u_h : C.W₂) (ρ_h Θ_h : C.W₃) : ℝ :=
  (1 / 2 : ℝ) * C.ceK₃ u_h u_h ρ_h +
    ∫ x, (gz : Ω → ℝ) x * ((ρ_h : Lp ℝ 2 μ) : Ω → ℝ) x ∂μ +
    ∫ x, internalEnergyDensity gas (((Θ_h : Lp ℝ 2 μ) : Ω → ℝ) x) ∂μ

/-- Definitional unfolding of `discreteEulerEnergy`. -/
theorem discreteEulerEnergy_def (gas : IdealGasConstants) (gz : Lp ℝ 2 μ)
    (u_h : C.W₂) (ρ_h Θ_h : C.W₃) : C.discreteEulerEnergy gas gz u_h ρ_h Θ_h =
    (1 / 2 : ℝ) * C.ceK₃ u_h u_h ρ_h +
      ∫ x, (gz : Ω → ℝ) x * ((ρ_h : Lp ℝ 2 μ) : Ω → ℝ) x ∂μ +
      ∫ x, internalEnergyDensity gas (((Θ_h : Lp ℝ 2 μ) : Ω → ℝ) x) ∂μ := rfl

/-- Exact algebraic cancellation of all 9 right-hand side terms in Eq. (42) when paired with
`(U_h, Φ_h, exner_h)`. -/
theorem discreteEuler_energy_rhs_cancel (q_h : C.W₁) (U_h : C.W₂) (θ_h Φ_h exner_h : C.W₃) :
    C.ceMomentumRHS q_h U_h θ_h Φ_h exner_h U_h +
      C.ceDensityRHS U_h Φ_h + C.ceThetaRHS U_h θ_h exner_h = 0 := by
  simp only [ceMomentumRHS_def, ceDensityRHS_def, ceThetaRHS_def,
    add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul]
  rw [C.ceC₂_self_eq_zero q_h U_h, neg_zero, zero_add, C.ceD₃T_apply_apply Φ_h U_h]
  have h1 : C.ceM₂_star (C.ceM₂.symm (C.ceD₃T exner_h)) θ_h U_h =
      C.ceD₃ (C.ceM₂.symm (C.ceM₂_star U_h θ_h)) exner_h := by
    rw [C.ceM₂_star_self_adjoint θ_h _ U_h, C.ceM₂_symm_pairing_comm, C.ceD₃T_apply_apply]
  have h2 : C.ceD₃_starT θ_h exner_h U_h =
      C.ceM₃_star θ_h (C.ceM₃.symm (C.ceD₃ U_h)) exner_h := by
    rw [C.ceD₃_starT_apply, C.ceD₃_star_def, C.ceD₃_eq_ceM₃_div3D, C.ceM₃.symm_apply_apply,
      C.ceM₃_star_symm]
  have h3 : C.ceM₂_star (C.ceM₂.symm (C.ceD₃T θ_h)) exner_h U_h =
      C.ceK₃ (C.ceM₂.symm (C.ceD₃T θ_h)) U_h exner_h :=
    C.ceM₂_star_eq_ceK₃ _ U_h exner_h
  rw [h1, h2, h3]; ring

/-- Pairing of the semi-discrete tendencies `(du_dt, dρ_dt, dΘ_dt)` with `(U_h, Φ_h, exner_h)`
vanishes identically. -/
theorem discreteEuler_energy_tendency_pairing {q_h : C.W₁} {U_h : C.W₂} {θ_h Φ_h exner_h : C.W₃}
    {du_dt : C.W₂} {dρ_dt dΘ_dt : C.W₃}
    (htend : C.DiscreteEulerTendencies q_h U_h θ_h Φ_h exner_h du_dt dρ_dt dΘ_dt) :
    C.ceM₂ du_dt U_h + C.ceM₃ dρ_dt Φ_h + C.ceM₃ dΘ_dt exner_h = 0 := by
  rw [htend.momentum_tendency, htend.density_tendency, htend.theta_tendency]
  exact C.discreteEuler_energy_rhs_cancel q_h U_h θ_h Φ_h exner_h

end PrognosticAndConservation

private lemma hasDerivAt_kineticEnergy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (C : CompatibleComplex3D μ) (u_h : ℝ → C.W₂) (ρ_h : ℝ → C.W₃)
    {u'_h : C.W₂} {ρ'_h : C.W₃} {t : ℝ}
    (hu : HasDerivAt u_h u'_h t) (hρ : HasDerivAt ρ_h ρ'_h t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * C.ceK₃ (u_h s) (u_h s) (ρ_h s))
      (C.ceM₂_star (u_h t) (ρ_h t) u'_h + (1 / 2 : ℝ) * C.ceK₃ (u_h t) (u_h t) ρ'_h) t := by
  let K_clm : C.W₂ →L[ℝ] C.W₂ →L[ℝ] C.W₃ →L[ℝ] ℝ :=
    ({ toFun := fun v₁ ↦
        ({ toFun := fun v₂ ↦
            ({ toFun := fun φ ↦ (1 / 2 : ℝ) * C.ceK₃ v₁ v₂ φ
               map_add' := fun φ₁ φ₂ ↦ by simp [map_add, mul_add]
               map_smul' := fun c φ ↦ by simp [map_smul]; ring } :
              C.W₃ →ₗ[ℝ] ℝ).toContinuousLinearMap
           map_add' := fun v₂ w₂ ↦ by
             ext φ; change (1 / 2 : ℝ) * C.ceK₃ v₁ (v₂ + w₂) φ =
               (1 / 2 : ℝ) * C.ceK₃ v₁ v₂ φ + (1 / 2 : ℝ) * C.ceK₃ v₁ w₂ φ
             rw [← C.ceM₂_star_eq_ceK₃, ← C.ceM₂_star_eq_ceK₃, ← C.ceM₂_star_eq_ceK₃,
               map_add, mul_add]
           map_smul' := fun c v₂ ↦ by
             ext φ; change (1 / 2 : ℝ) * C.ceK₃ v₁ (c • v₂) φ = c * ((1 / 2 : ℝ) * C.ceK₃ v₁ v₂ φ)
             rw [← C.ceM₂_star_eq_ceK₃, ← C.ceM₂_star_eq_ceK₃, map_smul, smul_eq_mul]; ring } :
          C.W₂ →ₗ[ℝ] (C.W₃ →L[ℝ] ℝ)).toContinuousLinearMap
       map_add' := fun v₁ w₁ ↦ by
         ext v₂ φ; change (1 / 2 : ℝ) * C.ceK₃ (v₁ + w₁) v₂ φ =
           (1 / 2 : ℝ) * C.ceK₃ v₁ v₂ φ + (1 / 2 : ℝ) * C.ceK₃ w₁ v₂ φ
         rw [C.ceK₃_symm _ v₂, C.ceK₃_symm v₁ v₂, C.ceK₃_symm w₁ v₂,
           ← C.ceM₂_star_eq_ceK₃, ← C.ceM₂_star_eq_ceK₃, ← C.ceM₂_star_eq_ceK₃, map_add, mul_add]
       map_smul' := fun c v₁ ↦ by
         ext v₂ φ; change (1 / 2 : ℝ) * C.ceK₃ (c • v₁) v₂ φ = c * ((1 / 2 : ℝ) * C.ceK₃ v₁ v₂ φ)
         rw [C.ceK₃_symm _ v₂, C.ceK₃_symm v₁ v₂, ← C.ceM₂_star_eq_ceK₃, ← C.ceM₂_star_eq_ceK₃,
           map_smul, smul_eq_mul]; ring } :
      C.W₂ →ₗ[ℝ] (C.W₂ →L[ℝ] (C.W₃ →L[ℝ] ℝ))).toContinuousLinearMap
  have hK₂ : HasDerivAt (fun s ↦ K_clm (u_h s) (u_h s))
      (K_clm (u_h t) u'_h + K_clm u'_h (u_h t)) t :=
    K_clm.hasDerivAt_of_bilinear (fun _ ↦ hu) (fun _ ↦ hu)
  have hK₃ :=
    (ContinuousLinearMap.id ℝ (C.W₃ →L[ℝ] ℝ)).hasDerivAt_of_bilinear (fun _ ↦ hK₂) (fun _ ↦ hρ)
  convert hK₃ using 1; · rfl
  change C.ceM₂_star (u_h t) (ρ_h t) u'_h + (1 / 2 : ℝ) * C.ceK₃ (u_h t) (u_h t) ρ'_h =
    (1 / 2 : ℝ) * C.ceK₃ (u_h t) (u_h t) ρ'_h +
      ((1 / 2 : ℝ) * C.ceK₃ (u_h t) u'_h (ρ_h t) + (1 / 2 : ℝ) * C.ceK₃ u'_h (u_h t) (ρ_h t))
  rw [C.ceK₃_symm u'_h (u_h t), ← C.ceM₂_star_eq_ceK₃ (u_h t) u'_h (ρ_h t)]; ring

private lemma lp_coeFn_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    ((∑ i ∈ s, f i : Lp ℝ 2 μ) : Ω → ℝ) =ᶠ[ae μ] ∑ i ∈ s, (f i : Ω → ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (Lp.coeFn_zero ℝ 2 μ)
  | @insert a s ha ih =>
    have hadd := Lp.coeFn_add (f a) (∑ i ∈ s, f i)
    filter_upwards [hadd, ih] with x hx1 hx2
    rw [Finset.sum_insert ha, hx1]
    simp only [Pi.add_apply, Finset.sum_insert ha, Finset.sum_apply, hx2]

private noncomputable def finBasisCoeff {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (i : Fin (Module.finrank ℝ W)) : W →L[ℝ] ℝ :=
  ((Finsupp.lapply i).comp (Module.finBasis ℝ W).repr.toLinearMap).toContinuousLinearMap

private noncomputable def finBasisEval {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ W] (w : W) (x : Ω) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ W),
    finBasisCoeff i w * ((Module.finBasis ℝ W i : Lp ℝ 2 μ) : Ω → ℝ) x

private noncomputable def finBasisLinearEval {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ W] (x : Ω) : W →L[ℝ] ℝ :=
  ∑ i : Fin (Module.finrank ℝ W),
    (finBasisCoeff i).smulRight (((Module.finBasis ℝ W i : Lp ℝ 2 μ) : Ω → ℝ) x)

private lemma hasDerivAt_internalEnergy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (C : CompatibleComplex3D μ) (gas : IdealGasConstants)
    (Θ_h : ℝ → C.W₃) {Θ'_h : C.W₃} {t : ℝ} (hΘ : HasDerivAt Θ_h Θ'_h t)
    (hc : ∃ c > 0, ∀ᵐ x ∂μ, c ≤ (((Θ_h t : Lp ℝ 2 μ) : Ω → ℝ) x)) :
    HasDerivAt (fun s ↦ ∫ x, internalEnergyDensity gas (((Θ_h s : Lp ℝ 2 μ) : Ω → ℝ) x) ∂μ)
      (∫ x, exnerPressure gas (((Θ_h t : Lp ℝ 2 μ) : Ω → ℝ) x) *
        ((Θ'_h : Lp ℝ 2 μ) : Ω → ℝ) x ∂μ) t := by
  obtain ⟨c, hc_pos, hc_ae⟩ := hc
  let ι := Fin (Module.finrank ℝ C.W₃)
  let e : Module.Basis ι ℝ C.W₃ := Module.finBasis ℝ C.W₃
  have hG_ae : ∀ w : C.W₃, finBasisEval w =ᶠ[ae μ] ((w : Lp ℝ 2 μ) : Ω → ℝ) := by
    intro w
    have hw : (w : Lp ℝ 2 μ) = ∑ i : ι, finBasisCoeff i w • (e i : Lp ℝ 2 μ) := by
      have hsum : ∑ i : ι, finBasisCoeff i w • e i = w := e.sum_repr w
      calc (w : Lp ℝ 2 μ) = ((∑ i : ι, finBasisCoeff i w • e i : C.W₃) : Lp ℝ 2 μ) :=
            congrArg Subtype.val hsum.symm
        _ = ∑ i : ι, finBasisCoeff i w • (e i : Lp ℝ 2 μ) := by simp
    have hsmul_ae : ∀ᵐ x ∂μ, ∀ i : ι,
        ((finBasisCoeff i w • (e i : Lp ℝ 2 μ) : Lp ℝ 2 μ) : Ω → ℝ) x =
          finBasisCoeff i w * ((e i : Lp ℝ 2 μ) : Ω → ℝ) x :=
      ae_all_iff.mpr fun i ↦ by
        filter_upwards [Lp.coeFn_smul (finBasisCoeff i w) (e i : Lp ℝ 2 μ)] with x hx; simp [hx]
    filter_upwards [lp_coeFn_finset_sum Finset.univ
      (fun i : ι ↦ finBasisCoeff i w • (e i : Lp ℝ 2 μ)), hsmul_ae] with x hx1 hx2
    rw [hw, hx1, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ (hx2 i).symm
  have hL_apply : ∀ (x : Ω) (w : C.W₃), finBasisLinearEval x w = finBasisEval w x := by
    intro x w
    dsimp only [finBasisLinearEval, finBasisEval]
    rw [sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_comm]
  have hG_fderiv : ∀ (x : Ω) (w : C.W₃),
      HasFDerivAt (fun v ↦ finBasisEval v x) (finBasisLinearEval x) w := fun x w ↦ by
    have hfun : (fun v ↦ finBasisEval v x) = fun v ↦ finBasisLinearEval x v :=
      funext fun v ↦ (hL_apply x v).symm
    rw [hfun]; exact (finBasisLinearEval x).hasFDerivAt
  let B : ℝ := 1 + ∑ i : ι, (eLpNorm ((e i : Lp ℝ 2 μ) : Ω → ℝ) ⊤ μ).toReal
  have hB_pos : 0 < B := by
    have : 0 ≤ ∑ i : ι, (eLpNorm ((e i : Lp ℝ 2 μ) : Ω → ℝ) ⊤ μ).toReal :=
      Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    linarith
  have hB_ae : ∀ᵐ x ∂μ, ∀ i : ι, |((e i : Lp ℝ 2 μ) : Ω → ℝ) x| ≤ B := by
    rw [ae_all_iff]; intro i
    have hne : eLpNorm ((e i : Lp ℝ 2 μ) : Ω → ℝ) ⊤ μ ≠ ⊤ :=
      ne_of_lt (C.memLp_top₃ (e i)).eLpNorm_lt_top
    filter_upwards [ae_le_eLpNormEssSup (f := ((e i : Lp ℝ 2 μ) : Ω → ℝ)) (μ := μ)] with x hx
    have hle1 : ‖((e i : Lp ℝ 2 μ) : Ω → ℝ) x‖ ≤
        (eLpNorm ((e i : Lp ℝ 2 μ) : Ω → ℝ) ⊤ μ).toReal := by
      rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable (e i : Lp ℝ 2 μ))] at hne ⊢
      have hx' : ‖((e i : Lp ℝ 2 μ) : Ω → ℝ) x‖ₑ.toReal ≤
          (eLpNormEssSup ((e i : Lp ℝ 2 μ) : Ω → ℝ) μ).toReal :=
        ENNReal.toReal_mono hne hx
      rwa [toReal_eNorm] at hx'
    have hmem : (eLpNorm ((e i : Lp ℝ 2 μ) : Ω → ℝ) ⊤ μ).toReal ≤
        ∑ j : ι, (eLpNorm ((e j : Lp ℝ 2 μ) : Ω → ℝ) ⊤ μ).toReal :=
      Finset.single_le_sum (f := fun j : ι ↦ (eLpNorm ((e j : Lp ℝ 2 μ) : Ω → ℝ) ⊤ μ).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ i)
    exact (Real.norm_eq_abs _ ▸ hle1).trans (by linarith)
  let M_lip : ℝ := ∑ i : ι, ‖finBasisCoeff (W := C.W₃) i‖ * B
  have hM_nonneg : 0 ≤ M_lip :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (le_of_lt hB_pos)
  have hG_lip : ∀ᵐ x ∂μ, ∀ w₁ w₂ : C.W₃,
      |finBasisEval w₁ x - finBasisEval w₂ x| ≤ M_lip * ‖w₁ - w₂‖ := by
    filter_upwards [hB_ae] with x hx w₁ w₂
    have hdiff : finBasisEval w₁ x - finBasisEval w₂ x =
        ∑ i : ι, finBasisCoeff i (w₁ - w₂) * ((e i : Lp ℝ 2 μ) : Ω → ℝ) x := by
      simp only [finBasisEval, map_sub, sub_mul, Finset.sum_sub_distrib]; rfl
    rw [hdiff]
    calc |∑ i : ι, finBasisCoeff i (w₁ - w₂) * ((e i : Lp ℝ 2 μ) : Ω → ℝ) x|
        ≤ ∑ i : ι, |finBasisCoeff i (w₁ - w₂) * ((e i : Lp ℝ 2 μ) : Ω → ℝ) x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, (‖finBasisCoeff (W := C.W₃) i‖ * ‖w₁ - w₂‖) * B := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul ((finBasisCoeff i).le_opNorm (w₁ - w₂)) (hx i) (abs_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = M_lip * ‖w₁ - w₂‖ := by
          simp only [M_lip, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hL_bound : ∀ᵐ x ∂μ, ‖finBasisLinearEval (W := C.W₃) x‖ ≤ M_lip := by
    filter_upwards [hB_ae] with x hx
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [ContinuousLinearMap.norm_smulRight_apply, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hx i) (norm_nonneg _)
  let w₀ : C.W₃ := Θ_h t
  let δ : ℝ := c / (2 * (M_lip + 1))
  have hδ_pos : 0 < δ := by positivity
  let U_hi : ℝ := M_lip * ‖w₀‖ + c + 1
  have hG_range : ∀ᵐ x ∂μ, ∀ w ∈ Metric.ball w₀ δ, finBasisEval w x ∈ Set.Icc (c / 2) U_hi := by
    filter_upwards [hc_ae, hG_ae w₀, hG_lip] with x hcx hGw₀ hlip w hw
    have hdist : ‖w - w₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hstep : |finBasisEval w x - finBasisEval w₀ x| ≤ c / 2 := by
      have h2 : M_lip * ‖w - w₀‖ ≤ M_lip * δ :=
        mul_le_mul_of_nonneg_left (le_of_lt hdist) hM_nonneg
      have h3 : M_lip * δ ≤ c / 2 := by
        have hM1 : M_lip + 1 ≠ 0 := by linarith
        calc M_lip * (c / (2 * (M_lip + 1))) = (c / 2) * (M_lip / (M_lip + 1)) := by field_simp
          _ ≤ (c / 2) * 1 := mul_le_mul_of_nonneg_left
              ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
          _ = c / 2 := mul_one _
      linarith [hlip w w₀]
    have hGw₀_bound : |finBasisEval w₀ x| ≤ M_lip * ‖w₀‖ := by
      have h0 : finBasisEval (0 : C.W₃) x = 0 := by simp [finBasisEval]
      simpa [h0, sub_zero] using hlip w₀ 0
    have habs := abs_sub_le_iff.mp hstep
    have habs0 := abs_le.mp hGw₀_bound
    exact ⟨by linarith [hGw₀.symm ▸ hcx], by dsimp only [U_hi]; linarith⟩
  obtain ⟨K, hK⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (continuous_exnerPressure gas).continuousOn
  let K₀ : ℝ := max K 0
  have hK₀_nonneg : 0 ≤ K₀ := le_max_right K 0
  let F (w : C.W₃) (x : Ω) : ℝ := internalEnergyDensity gas (finBasisEval w x)
  let F' (w : C.W₃) (x : Ω) : C.W₃ →L[ℝ] ℝ :=
    (exnerPressure gas (finBasisEval w x)) • finBasisLinearEval x
  have hG_meas : ∀ w : C.W₃, AEStronglyMeasurable (finBasisEval w) μ := fun w ↦
    (Lp.aestronglyMeasurable (w : Lp ℝ 2 μ)).congr (hG_ae w).symm
  have hF_meas : ∀ w : C.W₃, AEStronglyMeasurable (F w) μ := fun w ↦
    (continuous_internalEnergyDensity gas).comp_aestronglyMeasurable (hG_meas w)
  have hF_int : Integrable (F w₀) μ := by
    obtain ⟨M_en, hM_en⟩ :=
      (isCompact_Icc (a := -(M_lip * ‖w₀‖)) (b := M_lip * ‖w₀‖)).exists_bound_of_continuousOn
        (continuous_internalEnergyDensity gas).continuousOn
    refine Integrable.of_bound (hF_meas w₀) M_en ?_
    filter_upwards [hG_lip] with x hlip
    have h0 : finBasisEval (0 : C.W₃) x = 0 := by simp [finBasisEval]
    exact hM_en (finBasisEval w₀ x) (abs_le.mp (by simpa [h0, sub_zero] using hlip w₀ 0))
  have hF'_meas : AEStronglyMeasurable (F' w₀) μ := by
    have h1 := (continuous_exnerPressure gas).comp_aestronglyMeasurable (hG_meas w₀)
    have hsum : (finBasisLinearEval (W := C.W₃) : Ω → C.W₃ →L[ℝ] ℝ) =
        ∑ i : ι, fun x ↦ ((e i : Lp ℝ 2 μ) : Ω → ℝ) x •
          ((finBasisCoeff i).smulRight (1 : ℝ)) := by
      ext x w; dsimp only [finBasisLinearEval]
      rw [sum_apply, Finset.sum_apply, sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
        smul_eq_mul, mul_one]
      exact mul_comm _ _
    exact h1.smul (hsum ▸ Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦
      (Lp.aestronglyMeasurable (e i : Lp ℝ 2 μ)).smul_const _)
  have h_bound : ∀ᵐ x ∂μ, ∀ w ∈ Metric.ball w₀ δ, ‖F' w x‖ ≤ K₀ * M_lip := by
    filter_upwards [hG_range, hL_bound] with x hrange hLb w hw
    rw [norm_smul]
    exact mul_le_mul ((hK (finBasisEval w x) (hrange w hw)).trans (le_max_left K 0)) hLb
      (norm_nonneg _) hK₀_nonneg
  have h_diff : ∀ᵐ x ∂μ, ∀ w ∈ Metric.ball w₀ δ, HasFDerivAt (F · x) (F' w x) w := by
    filter_upwards [hG_range] with x hrange w hw
    have hpos : 0 < finBasisEval w x := lt_of_lt_of_le (half_pos hc_pos) (hrange w hw).1
    simpa only [F, F', Function.comp_def] using
      (hasDerivAt_internalEnergyDensity gas hpos).comp_hasFDerivAt w (hG_fderiv x w)
  have hΦ_fderiv :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds w₀ hδ_pos)
      (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas h_bound (integrable_const _) h_diff
  have hF'_int : Integrable (F' w₀) μ :=
    Integrable.of_bound hF'_meas (K₀ * M_lip)
      (by filter_upwards [h_bound] with x hx; exact hx w₀ (Metric.mem_ball_self hδ_pos))
  have heval : (∫ x, F' w₀ x ∂μ) Θ'_h =
      ∫ x, exnerPressure gas (((Θ_h t : Lp ℝ 2 μ) : Ω → ℝ) x) *
        ((Θ'_h : Lp ℝ 2 μ) : Ω → ℝ) x ∂μ := by
    rw [ContinuousLinearMap.integral_apply hF'_int]
    refine integral_congr_ae ?_
    filter_upwards [hG_ae w₀, hG_ae Θ'_h] with x hx₀ hx'
    simp only [F', smul_apply, hL_apply, smul_eq_mul, hx₀, hx']; rfl
  have hfn_eq : (fun s ↦ ∫ x, internalEnergyDensity gas (((Θ_h s : Lp ℝ 2 μ) : Ω → ℝ) x) ∂μ) =
      fun s ↦ ∫ x, F (Θ_h s) x ∂μ := by
    ext s; refine integral_congr_ae ?_
    filter_upwards [hG_ae (Θ_h s)] with x hx; simp only [F, hx]
  rw [hfn_eq, ← heval]
  exact hΦ_fderiv.comp_hasDerivAt t hΘ

section EnergyTimeDeriv
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (C : CompatibleComplex3D μ)

/-- Exact time derivative of discrete total energy along any differentiable trajectory
`(u_h, ρ_h, Θ_h)` paired with diagnostic variational derivatives `(U_h, Φ_h, exner_h)`
satisfying Eqs. (39b)–(39d). -/
theorem hasDerivAt_discreteEulerEnergy [IsFiniteMeasure μ] (gas : IdealGasConstants)
    (gz : Lp ℝ 2 μ) (u_h : ℝ → C.W₂) (ρ_h Θ_h : ℝ → C.W₃)
    {u'_h : C.W₂} {ρ'_h Θ'_h : C.W₃} {t : ℝ}
    (hu : HasDerivAt u_h u'_h t) (hρ : HasDerivAt ρ_h ρ'_h t) (hΘ : HasDerivAt Θ_h Θ'_h t)
    (hc : ∃ c > 0, ∀ᵐ x ∂μ, c ≤ (((Θ_h t : Lp ℝ 2 μ) : Ω → ℝ) x))
    {U_h : C.W₂} {Φ_h exner_h : C.W₃}
    (hU : C.ceM₂ U_h = C.ceM₂_star (u_h t) (ρ_h t))
    (hΦ : C.ceM₃ Φ_h ρ'_h =
      (1 / 2 : ℝ) * C.ceK₃ (u_h t) (u_h t) ρ'_h +
        ∫ x, ((ρ'_h : Lp ℝ 2 μ) : Ω → ℝ) x * (gz : Ω → ℝ) x ∂μ)
    (hexner : C.ceM₃ exner_h Θ'_h =
      ∫ x, ((Θ'_h : Lp ℝ 2 μ) : Ω → ℝ) x *
        exnerPressure gas (((Θ_h t : Lp ℝ 2 μ) : Ω → ℝ) x) ∂μ) :
    HasDerivAt (fun s ↦ C.discreteEulerEnergy gas gz (u_h s) (ρ_h s) (Θ_h s))
      (C.ceM₂ u'_h U_h + C.ceM₃ ρ'_h Φ_h + C.ceM₃ Θ'_h exner_h) t := by
  have hkin := hasDerivAt_kineticEnergy C u_h ρ_h hu hρ
  let Lgz : C.W₃ →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ) gz).comp C.W₃.subtypeL
  have hLgz_apply : ∀ φ : C.W₃, Lgz φ = ∫ x, (gz : Ω → ℝ) x * ((φ : Lp ℝ 2 μ) : Ω → ℝ) x ∂μ := by
    intro φ
    change InnerProductSpace.toDual ℝ (Lp ℝ 2 μ) gz (φ : Lp ℝ 2 μ) = _
    rw [InnerProductSpace.toDual_apply_apply, MeasureTheory.L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm]
  have hpot : HasDerivAt (fun s ↦ ∫ x, (gz : Ω → ℝ) x * ((ρ_h s : Lp ℝ 2 μ) : Ω → ℝ) x ∂μ)
      (∫ x, (gz : Ω → ℝ) x * ((ρ'_h : Lp ℝ 2 μ) : Ω → ℝ) x ∂μ) t := by
    simpa only [Function.comp_def, hLgz_apply] using Lgz.hasFDerivAt.comp_hasDerivAt t hρ
  have hint := hasDerivAt_internalEnergy C gas Θ_h hΘ hc
  have hsum := (hkin.add hpot).add hint
  convert hsum using 1
  · ext s; rfl
  have hmU : C.ceM₂ u'_h U_h = C.ceM₂_star (u_h t) (ρ_h t) u'_h := by
    rw [ceM₂_apply_apply, real_inner_comm, ← ceM₂_apply_apply, hU]
  have hmΦ : C.ceM₃ ρ'_h Φ_h =
      (1 / 2 : ℝ) * C.ceK₃ (u_h t) (u_h t) ρ'_h +
        ∫ x, (gz : Ω → ℝ) x * ((ρ'_h : Lp ℝ 2 μ) : Ω → ℝ) x ∂μ := by
    rw [ceM₃_apply_apply, real_inner_comm, ← ceM₃_apply_apply, hΦ]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
  have hmexner : C.ceM₃ Θ'_h exner_h =
      ∫ x, exnerPressure gas (((Θ_h t : Lp ℝ 2 μ) : Ω → ℝ) x) *
        ((Θ'_h : Lp ℝ 2 μ) : Ω → ℝ) x ∂μ := by
    rw [ceM₃_apply_apply, real_inner_comm, ← ceM₃_apply_apply, hexner]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
  rw [hmU, hmΦ, hmexner]; ring

/-- Exact semi-discrete total energy conservation `\frac{d\mathcal{H}_{f,h}^{ce}}{dt} = 0`
along any differentiable solution of Eqs. (39a)–(41c) (Eq. 42). -/
theorem discreteEuler_energy_conservation [IsFiniteMeasure μ] (gas : IdealGasConstants)
    (gz f_cor : Lp ℝ 2 μ) (e_z : Vec3) (u_h : ℝ → C.W₂) (ρ_h Θ_h : ℝ → C.W₃)
    {u'_h : C.W₂} {ρ'_h Θ'_h : C.W₃} {t : ℝ}
    (hu : HasDerivAt u_h u'_h t) (hρ : HasDerivAt ρ_h ρ'_h t) (hΘ : HasDerivAt Θ_h Θ'_h t)
    (hc : ∃ c > 0, ∀ᵐ x ∂μ, c ≤ (((Θ_h t : Lp ℝ 2 μ) : Ω → ℝ) x))
    (diag : DiscreteEulerDiagnostics C gas gz f_cor e_z (u_h t) (ρ_h t) (Θ_h t))
    (htend : C.DiscreteEulerTendencies diag.q_h diag.U_h diag.θ_h diag.Φ_h diag.exner_h
      u'_h ρ'_h Θ'_h) :
    HasDerivAt (fun s ↦ C.discreteEulerEnergy gas gz (u_h s) (ρ_h s) (Θ_h s)) 0 t := by
  have hd := C.hasDerivAt_discreteEulerEnergy gas gz u_h ρ_h Θ_h hu hρ hΘ hc
    diag.massFlux_eq (diag.bernoulli_eq ρ'_h) (diag.exner_eq Θ'_h)
  rwa [C.discreteEuler_energy_tendency_pairing htend] at hd

/-! ### 6. Theorem 2: Exact Discrete 3D Compressible Euler Entropy Conservation (Eq. 43) -/

/-- Discrete mathematical entropy
`\mathcal{S}_h^{ce} = \frac{1}{2} \langle \rho_h \theta_h, \theta_h \rangle`. -/
@[expose] def discreteEulerEntropy (ρ_h θ_h : C.W₃) : ℝ :=
  (1 / 2 : ℝ) * C.ceM₃_star ρ_h θ_h θ_h

/-- Definitional unfolding of `discreteEulerEntropy`. -/
theorem discreteEulerEntropy_def (ρ_h θ_h : C.W₃) :
    C.discreteEulerEntropy ρ_h θ_h = (1 / 2 : ℝ) * C.ceM₃_star ρ_h θ_h θ_h := rfl

/-- Under Eq. (40) (`M₃*(ρ_h, θ_h) = M₃ Θ_h`), `\mathcal{S}_h^{ce} = \frac{1}{2} ⟪Θ_h, θ_h⟫_ℝ`. -/
theorem discreteEulerEntropy_eq_inner_of_diag {ρ_h Θ_h θ_h : C.W₃}
    (hdiag : C.ceM₃_star ρ_h θ_h = C.ceM₃ Θ_h) :
    C.discreteEulerEntropy ρ_h θ_h = (1 / 2 : ℝ) * ⟪Θ_h, θ_h⟫_ℝ := by
  rw [discreteEulerEntropy_def, hdiag, ceM₃_apply_apply]

/-- Discrete variational derivative of `\mathcal{S}_h^{ce}` with respect to `\rho_h`:
`-\frac{1}{2} M_3^{-1} M_{3*}(\theta_h, \theta_h)`. -/
@[expose] def ceEntropyGradRho (θ_h : C.W₃) : C.W₃ :=
  -(1 / 2 : ℝ) • C.ceM₃.symm (C.ceM₃_star θ_h θ_h)

/-- Definitional unfolding of `ceEntropyGradRho`. -/
theorem ceEntropyGradRho_def (θ_h : C.W₃) :
    C.ceEntropyGradRho θ_h = -(1 / 2 : ℝ) • C.ceM₃.symm (C.ceM₃_star θ_h θ_h) := rfl

/-- Exact variational derivative identity for `\mathcal{S}_h^{ce}` subject to
`M₃*(ρ_h, θ_h) = M₃ Θ_h`. -/
theorem discreteEulerEntropy_first_variation {ρ_h θ_h δρ_h δΘ_h δθ_h : C.W₃}
    (hlin : C.ceM₃_star δρ_h θ_h + C.ceM₃_star ρ_h δθ_h = C.ceM₃ δΘ_h) :
    (1 / 2 : ℝ) * C.ceM₃_star δρ_h θ_h θ_h + C.ceM₃_star ρ_h θ_h δθ_h =
      ⟪C.ceEntropyGradRho θ_h, δρ_h⟫_ℝ + ⟪θ_h, δΘ_h⟫_ℝ := by
  have hlin_eval :
      C.ceM₃_star δρ_h θ_h θ_h + C.ceM₃_star ρ_h δθ_h θ_h = C.ceM₃ δΘ_h θ_h := by
    have := congrArg (fun ℓ : StrongDual ℝ C.W₃ ↦ ℓ θ_h) hlin
    simpa using this
  have hsym1 : C.ceM₃_star ρ_h δθ_h θ_h = C.ceM₃_star ρ_h θ_h δθ_h :=
    C.ceM₃_star_right_comm ρ_h δθ_h θ_h
  have hsym2 : C.ceM₃_star δρ_h θ_h θ_h = C.ceM₃_star θ_h θ_h δρ_h := by
    rw [C.ceM₃_star_symm δρ_h θ_h θ_h, C.ceM₃_star_right_comm θ_h δρ_h θ_h]
  have hgrad_inner :
      ⟪C.ceEntropyGradRho θ_h, δρ_h⟫_ℝ = -(1 / 2 : ℝ) * C.ceM₃_star θ_h θ_h δρ_h := by
    rw [ceEntropyGradRho_def, inner_smul_left, RCLike.conj_to_real, ceM₃_symm_apply]
  have hΘ_inner : ⟪θ_h, δΘ_h⟫_ℝ = C.ceM₃ δΘ_h θ_h := by
    rw [real_inner_comm, ceM₃_apply_apply]
  rw [hsym1] at hlin_eval
  rw [hgrad_inner, hΘ_inner, hsym2]
  linarith

/-- Exact chain-rule-free algebraic cancellation of all 4 nonzero right-hand side terms in
Eq. (43) when paired with `\nabla \mathcal{S}_h^{ce}`. -/
theorem discreteEuler_entropy_rhs_cancel (q_h : C.W₁) (U_h : C.W₂) (θ_h Φ_h exner_h : C.W₃) :
    C.ceMomentumRHS q_h U_h θ_h Φ_h exner_h 0 +
      C.ceDensityRHS U_h (C.ceEntropyGradRho θ_h) +
      C.ceThetaRHS U_h θ_h θ_h = 0 := by
  rw [map_zero, zero_add, ceDensityRHS_def, ceEntropyGradRho_def, ceThetaRHS_def]
  simp only [add_apply, sub_apply, neg_apply, smul_apply, map_smul, smul_eq_mul]
  have h1 : C.ceD₃ U_h (C.ceM₃.symm (C.ceM₃_star θ_h θ_h)) =
      C.ceM₃_star θ_h (C.ceM₃.symm (C.ceD₃ U_h)) θ_h := by
    rw [C.ceD₃_eq_ceM₃_div3D, C.ceM₃.symm_apply_apply, ceM₃_apply_apply, real_inner_comm,
      C.ceM₃_symm_apply, C.ceM₃_star_right_comm θ_h (C.div3D U_h) θ_h]
  have h2 : C.ceD₃ (C.ceM₂.symm (C.ceM₂_star U_h θ_h)) θ_h =
      C.ceK₃ (C.ceM₂.symm (C.ceD₃T θ_h)) U_h θ_h := by
    rw [← C.ceD₃T_apply_apply, C.ceM₂_symm_pairing_comm, C.ceM₂_star_self_adjoint θ_h U_h _,
      C.ceM₂_star_eq_ceK₃ _ U_h θ_h]
  rw [h1, h2]; ring

/-- Chain-rule-free time derivative of discrete entropy along any differentiable trajectory
`(ρ_h, Θ_h, θ_h)` satisfying Eq. (40) (`M₃*(ρ_h, θ_h) = M₃ Θ_h`). -/
theorem hasDerivAt_discreteEulerEntropy (ρ_h Θ_h θ_h : ℝ → C.W₃)
    {ρ'_h Θ'_h θ'_h : C.W₃} {t : ℝ}
    (hρ : HasDerivAt ρ_h ρ'_h t) (hΘ : HasDerivAt Θ_h Θ'_h t) (hθ : HasDerivAt θ_h θ'_h t)
    (hdiag : ∀ s, C.ceM₃_star (ρ_h s) (θ_h s) = C.ceM₃ (Θ_h s)) :
    HasDerivAt (fun s ↦ C.discreteEulerEntropy (ρ_h s) (θ_h s))
      (C.ceM₃ ρ'_h (C.ceEntropyGradRho (θ_h t)) + C.ceM₃ Θ'_h (θ_h t)) t := by
  have hS_eq : (fun s ↦ C.discreteEulerEntropy (ρ_h s) (θ_h s)) =
      fun s ↦ (1 / 2 : ℝ) * ⟪Θ_h s, θ_h s⟫_ℝ := by
    ext s; exact C.discreteEulerEntropy_eq_inner_of_diag (hdiag s)
  rw [hS_eq]
  have hS_deriv := (hΘ.inner ℝ hθ).const_mul (1 / 2 : ℝ)
  let ψ₀ : C.W₃ := θ_h t
  let B_clm : C.W₃ →L[ℝ] C.W₃ →L[ℝ] ℝ :=
    ({ toFun := fun a ↦
        ({ toFun := fun b ↦ C.ceM₃_star a b ψ₀
           map_add' := fun b₁ b₂ ↦ by
             rw [C.ceM₃_star_right_comm a (b₁ + b₂) ψ₀, map_add,
               C.ceM₃_star_right_comm a ψ₀ b₁, C.ceM₃_star_right_comm a ψ₀ b₂]
           map_smul' := fun c b ↦ by
             rw [C.ceM₃_star_right_comm a (c • b) ψ₀, map_smul,
               C.ceM₃_star_right_comm a ψ₀ b]; rfl } : C.W₃ →ₗ[ℝ] ℝ).toContinuousLinearMap
       map_add' := fun a₁ a₂ ↦ by
         ext b; change C.ceM₃_star (a₁ + a₂) b ψ₀ = C.ceM₃_star a₁ b ψ₀ + C.ceM₃_star a₂ b ψ₀
         rw [C.ceM₃_star_symm _ b ψ₀, C.ceM₃_star_right_comm b (a₁ + a₂) ψ₀, map_add,
           C.ceM₃_star_right_comm b ψ₀ a₁, C.ceM₃_star_right_comm b ψ₀ a₂,
           C.ceM₃_star_symm b a₁ ψ₀, C.ceM₃_star_symm b a₂ ψ₀]
       map_smul' := fun c a ↦ by
         ext b; change C.ceM₃_star (c • a) b ψ₀ = c * C.ceM₃_star a b ψ₀
         rw [C.ceM₃_star_symm _ b ψ₀, C.ceM₃_star_right_comm b (c • a) ψ₀, map_smul,
           C.ceM₃_star_right_comm b ψ₀ a, C.ceM₃_star_symm b a ψ₀]; rfl } :
      C.W₃ →ₗ[ℝ] (C.W₃ →L[ℝ] ℝ)).toContinuousLinearMap
  have hB_deriv : HasDerivAt (fun s ↦ C.ceM₃_star (ρ_h s) (θ_h s) ψ₀)
      (C.ceM₃_star (ρ_h t) θ'_h ψ₀ + C.ceM₃_star ρ'_h (θ_h t) ψ₀) t := by
    simpa [B_clm] using B_clm.hasDerivAt_of_bilinear (fun _ ↦ hρ) (fun _ ↦ hθ)
  have hB_eq : (fun s ↦ C.ceM₃_star (ρ_h s) (θ_h s) ψ₀) = fun s ↦ ⟪Θ_h s, ψ₀⟫_ℝ := by
    ext s; rw [hdiag s, ceM₃_apply_apply]
  rw [hB_eq] at hB_deriv
  have hΘ_deriv : HasDerivAt (fun s ↦ ⟪Θ_h s, ψ₀⟫_ℝ) ⟪Θ'_h, ψ₀⟫_ℝ t := by
    simpa using hΘ.inner ℝ (hasDerivAt_const t ψ₀)
  have hlin_rel := hB_deriv.unique hΘ_deriv
  have hcross : C.ceM₃_star (ρ_h t) θ'_h ψ₀ = ⟪Θ_h t, θ'_h⟫_ℝ := by
    rw [C.ceM₃_star_right_comm (ρ_h t) θ'_h ψ₀, show ψ₀ = θ_h t from rfl, hdiag t,
      ceM₃_apply_apply]
  convert hS_deriv using 1
  have hgrad : C.ceM₃ ρ'_h (C.ceEntropyGradRho (θ_h t)) =
      -(1 / 2 : ℝ) * C.ceM₃_star ρ'_h (θ_h t) ψ₀ := by
    rw [ceEntropyGradRho_def, ceM₃_apply_apply, real_inner_comm, inner_smul_left,
      RCLike.conj_to_real, ceM₃_symm_apply, C.ceM₃_star_right_comm (θ_h t) (θ_h t) ρ'_h,
      C.ceM₃_star_symm (θ_h t) ρ'_h (θ_h t)]
  rw [hgrad, ceM₃_apply_apply]
  change -(1 / 2 : ℝ) * C.ceM₃_star ρ'_h (θ_h t) ψ₀ + ⟪Θ'_h, ψ₀⟫_ℝ =
    (1 / 2 : ℝ) * (⟪Θ_h t, θ'_h⟫_ℝ + ⟪Θ'_h, ψ₀⟫_ℝ)
  linarith

/-- Exact chain-rule-free discrete entropy conservation `\frac{d\mathcal{S}_h^{ce}}{dt} = 0`
along any differentiable solution of Eqs. (40)–(41c) (Eq. 43). -/
theorem discreteEuler_entropy_conservation {q_h : C.W₁} {U_h : C.W₂} {Φ_h exner_h : C.W₃}
    (ρ_h Θ_h θ_h : ℝ → C.W₃) {u'_h : C.W₂} {ρ'_h Θ'_h θ'_h : C.W₃} {t : ℝ}
    (hρ : HasDerivAt ρ_h ρ'_h t) (hΘ : HasDerivAt Θ_h Θ'_h t) (hθ : HasDerivAt θ_h θ'_h t)
    (hdiag : ∀ s, C.ceM₃_star (ρ_h s) (θ_h s) = C.ceM₃ (Θ_h s))
    (htend : C.DiscreteEulerTendencies q_h U_h (θ_h t) Φ_h exner_h u'_h ρ'_h Θ'_h) :
    HasDerivAt (fun s ↦ C.discreteEulerEntropy (ρ_h s) (θ_h s)) 0 t := by
  have hd := C.hasDerivAt_discreteEulerEntropy ρ_h Θ_h θ_h hρ hΘ hθ hdiag
  have hzero : C.ceM₃ ρ'_h (C.ceEntropyGradRho (θ_h t)) + C.ceM₃ Θ'_h (θ_h t) = 0 := by
    have hsum := C.discreteEuler_entropy_rhs_cancel q_h U_h (θ_h t) Φ_h exner_h
    rw [← htend.momentum_tendency, ← htend.density_tendency, ← htend.theta_tendency, map_zero,
      zero_add] at hsum
    exact hsum
  rwa [hzero] at hd

/-! ### 7. Theorem 3: Discrete 3D Mass and Potential Temperature Conservation -/

private lemma integral_eq_ceM₃_one {one₃ : C.W₃}
    (hone : ∀ᵐ x ∂μ, ((one₃ : Lp ℝ 2 μ) : Ω → ℝ) x = 1) (φ : C.W₃) :
    ∫ x, ((φ : Lp ℝ 2 μ) : Ω → ℝ) x ∂μ = C.ceM₃ φ one₃ := by
  rw [ceM₃_apply_apply]; change _ = ⟪(φ : Lp ℝ 2 μ), (one₃ : Lp ℝ 2 μ)⟫_ℝ
  rw [MeasureTheory.L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [hone] with x hx; rw [RCLike.inner_apply, conj_trivial, hx, one_mul]

/-- Total mass tendency vanishes (`\int \frac{d\rho_h}{dt} \, d\mu = 0`) when `1 \in W₃` and
`(ceD₃ v) 1 = 0` for all `v ∈ W₂`. -/
theorem discreteEuler_mass_tendency_zero {one₃ : C.W₃}
    (hone : ∀ᵐ x ∂μ, ((one₃ : Lp ℝ 2 μ) : Ω → ℝ) x = 1)
    (hdiv : ∀ v : C.W₂, C.ceD₃ v one₃ = 0) {U_h : C.W₂} {dρ_dt : C.W₃}
    (hdens : C.ceM₃ dρ_dt = C.ceDensityRHS U_h) :
    ∫ x, ((dρ_dt : Lp ℝ 2 μ) : Ω → ℝ) x ∂μ = 0 := by
  rw [integral_eq_ceM₃_one C hone, hdens, ceDensityRHS_def, neg_apply, hdiv U_h, neg_zero]

/-- Global discrete mass conservation `\frac{d}{dt} \int \rho_h \, d\mu = 0`. -/
theorem discreteEuler_mass_conservation {one₃ : C.W₃}
    (hone : ∀ᵐ x ∂μ, ((one₃ : Lp ℝ 2 μ) : Ω → ℝ) x = 1)
    (hdiv : ∀ v : C.W₂, C.ceD₃ v one₃ = 0)
    (ρ_h : ℝ → C.W₃) {ρ'_h : C.W₃} {U_h : C.W₂} {t : ℝ}
    (hρ : HasDerivAt ρ_h ρ'_h t) (hdens : C.ceM₃ ρ'_h = C.ceDensityRHS U_h) :
    HasDerivAt (fun s ↦ ∫ x, ((ρ_h s : Lp ℝ 2 μ) : Ω → ℝ) x ∂μ) 0 t := by
  have hfn : (fun s ↦ ∫ x, ((ρ_h s : Lp ℝ 2 μ) : Ω → ℝ) x ∂μ) =
      fun s ↦ (C.ceM₃.toContinuousLinearMap.flip one₃) (ρ_h s) := by
    ext s; exact integral_eq_ceM₃_one C hone (ρ_h s)
  rw [hfn, ← C.discreteEuler_mass_tendency_zero hone hdiv hdens, integral_eq_ceM₃_one C hone]
  exact (C.ceM₃.toContinuousLinearMap.flip one₃).hasFDerivAt.comp_hasDerivAt t hρ

/-- Density-weighted potential temperature tendency vanishes
(`\int \frac{d\Theta_h}{dt} \, d\mu = 0`) when `1 \in W₃` and `(ceD₃ v) 1 = 0`. -/
theorem discreteEuler_theta_tendency_zero {one₃ : C.W₃}
    (hone : ∀ᵐ x ∂μ, ((one₃ : Lp ℝ 2 μ) : Ω → ℝ) x = 1)
    (hdiv : ∀ v : C.W₂, C.ceD₃ v one₃ = 0) {U_h : C.W₂} {θ_h dΘ_dt : C.W₃}
    (htheta : C.ceM₃ dΘ_dt = C.ceThetaRHS U_h θ_h) :
    ∫ x, ((dΘ_dt : Lp ℝ 2 μ) : Ω → ℝ) x ∂μ = 0 := by
  rw [integral_eq_ceM₃_one C hone, htheta, ceThetaRHS_def]
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, hdiv _]
  have hone_star : C.ceM₃_star θ_h one₃ = C.ceM₃ θ_h := by
    ext ψ; rw [ceM₃_star_apply, ceM₃_apply_apply]
    change _ = ⟪(θ_h : Lp ℝ 2 μ), (ψ : Lp ℝ 2 μ)⟫_ℝ
    rw [MeasureTheory.L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hone] with x hx
    rw [hx, mul_one, RCLike.inner_apply, conj_trivial, mul_comm]
  have h1 : C.ceM₃_star θ_h (C.ceM₃.symm (C.ceD₃ U_h)) one₃ = C.ceD₃ U_h θ_h := by
    rw [C.ceM₃_star_right_comm θ_h _ one₃, hone_star, ceM₃_apply_apply, real_inner_comm,
      C.ceM₃_symm_apply]
  have h2 : C.ceK₃ (C.ceM₂.symm (C.ceD₃T θ_h)) U_h one₃ = C.ceD₃ U_h θ_h := by
    rw [ceK₃_apply, ← C.ceD₃T_apply_apply θ_h U_h, ← C.ceM₂_symm_apply (C.ceD₃T θ_h) U_h]
    change _ = ⟪((C.ceM₂.symm (C.ceD₃T θ_h) : C.W₂) : Lp Vec3 2 μ), (U_h : Lp Vec3 2 μ)⟫_ℝ
    rw [MeasureTheory.L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hone] with x hx; rw [hx, mul_one]
  rw [h1, h2]; ring

/-- Global discrete density-weighted potential temperature conservation
`\frac{d}{dt} \int \Theta_h \, d\mu = 0`. -/
theorem discreteEuler_potentialTemp_conservation {one₃ : C.W₃}
    (hone : ∀ᵐ x ∂μ, ((one₃ : Lp ℝ 2 μ) : Ω → ℝ) x = 1)
    (hdiv : ∀ v : C.W₂, C.ceD₃ v one₃ = 0)
    (Θ_h : ℝ → C.W₃) {Θ'_h : C.W₃} {U_h : C.W₂} {θ_h : C.W₃} {t : ℝ}
    (hΘ : HasDerivAt Θ_h Θ'_h t) (htheta : C.ceM₃ Θ'_h = C.ceThetaRHS U_h θ_h) :
    HasDerivAt (fun s ↦ ∫ x, ((Θ_h s : Lp ℝ 2 μ) : Ω → ℝ) x ∂μ) 0 t := by
  have hfn : (fun s ↦ ∫ x, ((Θ_h s : Lp ℝ 2 μ) : Ω → ℝ) x ∂μ) =
      fun s ↦ (C.ceM₃.toContinuousLinearMap.flip one₃) (Θ_h s) := by
    ext s; exact integral_eq_ceM₃_one C hone (Θ_h s)
  rw [hfn, ← C.discreteEuler_theta_tendency_zero hone hdiv htheta, integral_eq_ceM₃_one C hone]
  exact (C.ceM₃.toContinuousLinearMap.flip one₃).hasFDerivAt.comp_hasDerivAt t hΘ

end EnergyTimeDeriv

end CompatibleComplex3D

/-! ### 8. Concrete `[Nontrivial]` Discrete de Rham Complex Witness on `Measure.count` -/

/-- Constant scalar element `c` in `Lp ℝ 2 (Measure.count : Measure Unit)`. -/
@[expose] def unitScalarLp (c : ℝ) : Lp ℝ 2 (Measure.count : Measure Unit) :=
  (memLp_const (p := (2 : ℝ≥0∞)) (μ := (Measure.count : Measure Unit)) c).toLp (fun _ : Unit ↦ c)

/-- Definitional unfolding of `unitScalarLp`. -/
theorem unitScalarLp_def (c : ℝ) : unitScalarLp c =
    (memLp_const (p := (2 : ℝ≥0∞)) (μ := (Measure.count : Measure Unit)) c).toLp
      (fun _ : Unit ↦ c) := rfl

/-- Pointwise evaluation of `unitScalarLp c` at `()`. -/
@[simp] theorem unitScalarLp_apply (c : ℝ) :
    ((unitScalarLp c : Lp ℝ 2 (Measure.count : Measure Unit)) : Unit → ℝ) () = c := by
  have hae := (memLp_const (p := (2 : ℝ≥0∞)) (μ := (Measure.count : Measure Unit)) c).coeFn_toLp
  rw [Filter.EventuallyEq, Measure.ae_count_iff] at hae; exact hae ()

/-- Constant vector element `v` in `Lp Vec3 2 (Measure.count : Measure Unit)`. -/
@[expose] def unitVecLp (v : Vec3) : Lp Vec3 2 (Measure.count : Measure Unit) :=
  (memLp_const (p := (2 : ℝ≥0∞)) (μ := (Measure.count : Measure Unit)) v).toLp (fun _ : Unit ↦ v)

/-- Definitional unfolding of `unitVecLp`. -/
theorem unitVecLp_def (v : Vec3) : unitVecLp v =
    (memLp_const (p := (2 : ℝ≥0∞)) (μ := (Measure.count : Measure Unit)) v).toLp
      (fun _ : Unit ↦ v) := rfl

/-- Pointwise evaluation of `unitVecLp v` at `()`. -/
@[simp] theorem unitVecLp_apply (v : Vec3) :
    ((unitVecLp v : Lp Vec3 2 (Measure.count : Measure Unit)) : Unit → Vec3) () = v := by
  have hae := (memLp_const (p := (2 : ℝ≥0∞)) (μ := (Measure.count : Measure Unit)) v).coeFn_toLp
  rw [Filter.EventuallyEq, Measure.ae_count_iff] at hae; exact hae ()

private def unitScalarLin :
    ℝ →ₗ[ℝ] (⊤ : Submodule ℝ (Lp ℝ 2 (Measure.count : Measure Unit))) where
  toFun c := ⟨unitScalarLp c, trivial⟩
  map_add' c₁ c₂ := Subtype.ext <| by
    rw [Lp.ext_iff]
    have hadd := Lp.coeFn_add (unitScalarLp c₁) (unitScalarLp c₂)
    rw [Filter.EventuallyEq, Measure.ae_count_iff] at hadd ⊢
    rintro ⟨⟩; simp only [Submodule.coe_add, unitScalarLp_apply]
    rw [hadd (), Pi.add_apply, unitScalarLp_apply, unitScalarLp_apply]
  map_smul' r c := Subtype.ext <| by
    rw [Lp.ext_iff]
    have hsmul := Lp.coeFn_smul r (unitScalarLp c)
    rw [Filter.EventuallyEq, Measure.ae_count_iff] at hsmul ⊢
    rintro ⟨⟩; simp only [RingHom.id_apply, Submodule.coe_smul, unitScalarLp_apply]
    rw [hsmul (), Pi.smul_apply, unitScalarLp_apply]

private def unitVecLin :
    Vec3 →ₗ[ℝ] (⊤ : Submodule ℝ (Lp Vec3 2 (Measure.count : Measure Unit))) where
  toFun v := ⟨unitVecLp v, trivial⟩
  map_add' v₁ v₂ := Subtype.ext <| by
    rw [Lp.ext_iff]
    have hadd := Lp.coeFn_add (unitVecLp v₁) (unitVecLp v₂)
    rw [Filter.EventuallyEq, Measure.ae_count_iff] at hadd ⊢
    rintro ⟨⟩; simp only [Submodule.coe_add, unitVecLp_apply]
    rw [hadd (), Pi.add_apply, unitVecLp_apply, unitVecLp_apply]
  map_smul' r v := Subtype.ext <| by
    rw [Lp.ext_iff]
    have hsmul := Lp.coeFn_smul r (unitVecLp v)
    rw [Filter.EventuallyEq, Measure.ae_count_iff] at hsmul ⊢
    rintro ⟨⟩; simp only [RingHom.id_apply, Submodule.coe_smul, unitVecLp_apply]
    rw [hsmul (), Pi.smul_apply, unitVecLp_apply]

/-- Finite-dimensionality of `⊤ ≤ Lp ℝ 2 (Measure.count : Measure Unit)`. -/
lemma instFDUnitScalar :
    FiniteDimensional ℝ (⊤ : Submodule ℝ (Lp ℝ 2 (Measure.count : Measure Unit))) :=
  FiniteDimensional.of_surjective unitScalarLin fun ⟨u, _⟩ ↦
    ⟨(u : Unit → ℝ) (), Subtype.ext <| by
      rw [Lp.ext_iff, Filter.EventuallyEq, Measure.ae_count_iff]
      rintro ⟨⟩; exact unitScalarLp_apply _⟩

/-- Finite-dimensionality of `⊤ ≤ Lp Vec3 2 (Measure.count : Measure Unit)`. -/
lemma instFDUnitVec :
    FiniteDimensional ℝ (⊤ : Submodule ℝ (Lp Vec3 2 (Measure.count : Measure Unit))) :=
  FiniteDimensional.of_surjective unitVecLin fun ⟨u, _⟩ ↦
    ⟨(u : Unit → Vec3) (), Subtype.ext <| by
      rw [Lp.ext_iff, Filter.EventuallyEq, Measure.ae_count_iff]
      rintro ⟨⟩; exact unitVecLp_apply _⟩

/-- Concrete `[Nontrivial]` discrete 3D de Rham complex on `Unit` with `Measure.count` and `⊤`
subspaces. -/
@[expose] def unitCompatibleComplex3D : CompatibleComplex3D (Measure.count : Measure Unit) where
  W₀ := ⊤; W₁ := ⊤; W₂ := ⊤; W₃ := ⊤
  instFD₀ := instFDUnitScalar; instFD₁ := instFDUnitVec
  instFD₂ := instFDUnitVec; instFD₃ := instFDUnitScalar
  memLp_top₀ α := memLp_top_of_bound (Lp.aestronglyMeasurable _)
    ‖((α : Lp ℝ 2 (Measure.count : Measure Unit)) : Unit → ℝ) ()‖
    (Filter.Eventually.of_forall fun () ↦ le_rfl)
  memLp_top₁ ψ := memLp_top_of_bound (Lp.aestronglyMeasurable _)
    ‖((ψ : Lp Vec3 2 (Measure.count : Measure Unit)) : Unit → Vec3) ()‖
    (Filter.Eventually.of_forall fun () ↦ le_rfl)
  memLp_top₂ v := memLp_top_of_bound (Lp.aestronglyMeasurable _)
    ‖((v : Lp Vec3 2 (Measure.count : Measure Unit)) : Unit → Vec3) ()‖
    (Filter.Eventually.of_forall fun () ↦ le_rfl)
  memLp_top₃ φ := memLp_top_of_bound (Lp.aestronglyMeasurable _)
    ‖((φ : Lp ℝ 2 (Measure.count : Measure Unit)) : Unit → ℝ) ()‖
    (Filter.Eventually.of_forall fun () ↦ le_rfl)
  grad3DOp := PaperLib.FiniteElement.HilbertComplex.toClosedLinearPMap
    (0 : Lp ℝ 2 _ →L[ℝ] Lp Vec3 2 _)
  curl3DOp := PaperLib.FiniteElement.HilbertComplex.toClosedLinearPMap
    (0 : Lp Vec3 2 _ →L[ℝ] Lp Vec3 2 _)
  div3DOp := PaperLib.FiniteElement.HilbertComplex.toClosedLinearPMap
    (0 : Lp Vec3 2 _ →L[ℝ] Lp ℝ 2 _)
  cochain_grad_curl := ⟨PaperLib.FiniteElement.HilbertComplex.isClosed_toClosedLinearPMap _,
    PaperLib.FiniteElement.HilbertComplex.dense_toClosedLinearPMap_domain _,
    PaperLib.FiniteElement.HilbertComplex.isClosed_toClosedLinearPMap _,
    PaperLib.FiniteElement.HilbertComplex.dense_toClosedLinearPMap_domain _,
    by simp [LinearMap.range_zero]⟩
  cochain_curl_div := ⟨PaperLib.FiniteElement.HilbertComplex.isClosed_toClosedLinearPMap _,
    PaperLib.FiniteElement.HilbertComplex.dense_toClosedLinearPMap_domain _,
    PaperLib.FiniteElement.HilbertComplex.isClosed_toClosedLinearPMap _,
    PaperLib.FiniteElement.HilbertComplex.dense_toClosedLinearPMap_domain _,
    by simp [LinearMap.range_zero]⟩
  subcomplex₀₁₂ := ⟨@FiniteElement.IsDiscreteSubcomplexStep.of_finiteDimensional _ _ _ _ _ _ _ _ _
      instFDUnitScalar instFDUnitVec le_top (fun _ _ ↦ trivial),
    @FiniteElement.IsDiscreteSubcomplexStep.of_finiteDimensional _ _ _ _ _ _ _ _ _
      instFDUnitVec instFDUnitVec le_top (fun _ _ ↦ trivial)⟩
  subcomplex₁₂₃ := ⟨@FiniteElement.IsDiscreteSubcomplexStep.of_finiteDimensional _ _ _ _ _ _ _ _ _
      instFDUnitVec instFDUnitVec le_top (fun _ _ ↦ trivial),
    @FiniteElement.IsDiscreteSubcomplexStep.of_finiteDimensional _ _ _ _ _ _ _ _ _
      instFDUnitVec instFDUnitScalar le_top (fun _ _ ↦ trivial)⟩

/-- Constant element in `unitCompatibleComplex3D.W₀`. -/
@[expose] def unitW₀ (c : ℝ) : unitCompatibleComplex3D.W₀ := ⟨unitScalarLp c, trivial⟩
/-- Constant element in `unitCompatibleComplex3D.W₁`. -/
@[expose] def unitW₁ (v : Vec3) : unitCompatibleComplex3D.W₁ := ⟨unitVecLp v, trivial⟩
/-- Constant element in `unitCompatibleComplex3D.W₂`. -/
@[expose] def unitW₂ (v : Vec3) : unitCompatibleComplex3D.W₂ := ⟨unitVecLp v, trivial⟩
/-- Constant element in `unitCompatibleComplex3D.W₃`. -/
@[expose] def unitW₃ (c : ℝ) : unitCompatibleComplex3D.W₃ := ⟨unitScalarLp c, trivial⟩

private lemma unitScalarLp_one_ne_zero :
    unitScalarLp 1 ≠ (0 : Lp ℝ 2 (Measure.count : Measure Unit)) := by
  intro h; have h1 := Lp.ext_iff.mp h; have h0 := Lp.coeFn_zero ℝ 2 (Measure.count : Measure Unit)
  rw [Filter.EventuallyEq, Measure.ae_count_iff] at h1 h0
  have hval := h1 (); rw [unitScalarLp_apply, h0 ()] at hval; norm_num at hval

private lemma unitVecLp_basis_ne_zero :
    unitVecLp (WithLp.toLp 2 ![1, 0, 0]) ≠ (0 : Lp Vec3 2 (Measure.count : Measure Unit)) := by
  intro h; have h1 := Lp.ext_iff.mp h
  have h0 := Lp.coeFn_zero Vec3 2 (Measure.count : Measure Unit)
  rw [Filter.EventuallyEq, Measure.ae_count_iff] at h1 h0
  have hval := congrArg (fun v : Vec3 ↦ v 0) (h1 ())
  rw [unitVecLp_apply, h0 ()] at hval; simp at hval

/-- Nontriviality of `unitCompatibleComplex3D.W₀`. -/
instance instNontrivialUnitW₀ : Nontrivial unitCompatibleComplex3D.W₀ :=
  ⟨⟨unitW₀ 1, 0, fun h ↦ unitScalarLp_one_ne_zero (congrArg Subtype.val h)⟩⟩
/-- Nontriviality of `unitCompatibleComplex3D.W₁`. -/
instance instNontrivialUnitW₁ : Nontrivial unitCompatibleComplex3D.W₁ :=
  ⟨⟨unitW₁ (WithLp.toLp 2 ![1, 0, 0]), 0,
    fun h ↦ unitVecLp_basis_ne_zero (congrArg Subtype.val h)⟩⟩
/-- Nontriviality of `unitCompatibleComplex3D.W₂`. -/
instance instNontrivialUnitW₂ : Nontrivial unitCompatibleComplex3D.W₂ :=
  ⟨⟨unitW₂ (WithLp.toLp 2 ![1, 0, 0]), 0,
    fun h ↦ unitVecLp_basis_ne_zero (congrArg Subtype.val h)⟩⟩
/-- Nontriviality of `unitCompatibleComplex3D.W₃`. -/
instance instNontrivialUnitW₃ : Nontrivial unitCompatibleComplex3D.W₃ :=
  ⟨⟨unitW₃ 1, 0, fun h ↦ unitScalarLp_one_ne_zero (congrArg Subtype.val h)⟩⟩

/-- Standard dry-air thermodynamic constants (`c_v = 5 / 2`, `c_p = 7 / 2`, `p_0 = 1`). -/
@[expose] def dryAirConstants : IdealGasConstants :=
  ⟨5 / 2, 7 / 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Concrete evaluation of strictly positive energy, nonzero entropy (`\mathcal{S}_h^{ce} = 9`),
and exact energy and entropy conservation on nonzero states of `unitCompatibleComplex3D`. -/
theorem unitDiscreteEuler_nontrivial_conservation :
    let u_h : unitCompatibleComplex3D.W₂ := unitW₂ (WithLp.toLp 2 ![1, 2, 0])
    let ρ_h : unitCompatibleComplex3D.W₃ := unitW₃ 2
    let Θ_h : unitCompatibleComplex3D.W₃ := unitW₃ 6
    let θ_h : unitCompatibleComplex3D.W₃ := unitW₃ 3
    let q_h : unitCompatibleComplex3D.W₁ := unitW₁ (WithLp.toLp 2 ![0, 0, 1])
    let U_h : unitCompatibleComplex3D.W₂ := unitW₂ (WithLp.toLp 2 ![2, 4, 0])
    let Φ_h : unitCompatibleComplex3D.W₃ := unitW₃ (7 / 2)
    let exner_h : unitCompatibleComplex3D.W₃ := unitW₃ (exnerPressure dryAirConstants 6)
    unitCompatibleComplex3D.ceM₃_star ρ_h θ_h = unitCompatibleComplex3D.ceM₃ Θ_h ∧
      0 < unitCompatibleComplex3D.discreteEulerEnergy dryAirConstants (unitScalarLp 1)
        u_h ρ_h Θ_h ∧
      unitCompatibleComplex3D.discreteEulerEntropy ρ_h θ_h = 9 ∧
      unitCompatibleComplex3D.ceMomentumRHS q_h U_h θ_h Φ_h exner_h U_h +
        unitCompatibleComplex3D.ceDensityRHS U_h Φ_h +
        unitCompatibleComplex3D.ceThetaRHS U_h θ_h exner_h = 0 ∧
      unitCompatibleComplex3D.ceMomentumRHS q_h U_h θ_h Φ_h exner_h 0 +
        unitCompatibleComplex3D.ceDensityRHS U_h (unitCompatibleComplex3D.ceEntropyGradRho θ_h) +
        unitCompatibleComplex3D.ceThetaRHS U_h θ_h θ_h = 0 := by
  dsimp only
  have hcount : (Measure.count : Measure Unit) = Measure.dirac () :=
    Subsingleton.count_eq_dirac ()
  have hint_count : ∀ f : Unit → ℝ, ∫ x, f x ∂(Measure.count : Measure Unit) = f () := fun f ↦ by
    rw [hcount, integral_dirac]
  refine ⟨?_, ?_, ?_,
    unitCompatibleComplex3D.discreteEuler_energy_rhs_cancel _ _ _ _ _,
    unitCompatibleComplex3D.discreteEuler_entropy_rhs_cancel _ _ _ _ _⟩
  · ext φ; rw [CompatibleComplex3D.ceM₃_star_apply, CompatibleComplex3D.ceM₃_apply_apply]
    change _ = ⟪(unitW₃ 6 : Lp ℝ 2 (Measure.count : Measure Unit)),
      (φ : Lp ℝ 2 (Measure.count : Measure Unit))⟫_ℝ
    rw [MeasureTheory.L2.inner_def, hint_count, hint_count]
    simp only [unitW₃, unitScalarLp_apply, RCLike.inner_apply, conj_trivial]; ring
  · rw [CompatibleComplex3D.discreteEulerEnergy_def, CompatibleComplex3D.ceK₃_apply,
      hint_count, hint_count, hint_count]
    simp only [unitW₂, unitW₃, unitScalarLp_apply, unitVecLp_apply, PiLp.inner_apply,
      Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, internalEnergyDensity_apply, exnerPressure_apply]
    have hpow : 0 < ((dryAirConstants.gasConst * 6 / dryAirConstants.p_0) ^
        (dryAirConstants.gasConst / dryAirConstants.c_v)) := by
      refine Real.rpow_pos_of_pos ?_ _
      simp only [dryAirConstants, IdealGasConstants.gasConst_def]; norm_num
    simp only [dryAirConstants, IdealGasConstants.gasConst_def]; norm_num; positivity
  · rw [CompatibleComplex3D.discreteEulerEntropy_def, CompatibleComplex3D.ceM₃_star_apply,
      hint_count]
    simp only [unitW₃, unitScalarLp_apply]; norm_num

end Papers.arxiv_2305_12343
