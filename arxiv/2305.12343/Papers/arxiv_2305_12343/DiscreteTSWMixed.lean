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
# Mixed Compatible Finite Element Discretisation of the Thermal Shallow Water Equations

This module formalizes Section 2.1.1 ("Thermal shallow water equations: mixed formulation") of
Ricardo, Lee, and Duru (`arXiv:2305.12343`) on conforming finite-dimensional subspaces
`V₀ ≤ L²(μ)`, `V₁ ≤ L²(μ; ℝ²)`, and `V₂ ≤ L²(μ)` of a two-dimensional discrete de Rham
complex, verified under standard Lean axioms.

## Main declarations

- `CompatibleComplex2D`, `CompatibleComplex2D.curlPerpL`, `CompatibleComplex2D.div2DL`,
  `CompatibleComplex2D.div2DL_curlPerpL_eq_zero`: conforming two-dimensional discrete de Rham
  complex `ℝ → V₀ →^{∇⊥} V₁ →^{∇·} V₂ → 0` and discrete exactness `∇·(∇⊥ ψ_h) = 0` (Eq. 21).
- `CompatibleComplex2D.tswM₀`, `tswM₁`, `tswM₂`, `tswD₂`, `tswD₂ᵀ`, `tswR₁`, `tswR₁ᵀ`,
  `tswC₁`, `tswC₁_self_eq_zero`, `tswM₀_star`, `tswM₁_star`, `tswM₂_star`, `tswK₂`, `tswK₂ᵀ`:
  the ten discrete finite element operators of Eqs. (22a)–(22j) and their adjoint/skew symmetries.
- `TSWMixedDiagnostics`, `SatisfiesTSWMixedDiagnostics`, `TSWMixedTendencies`,
  `SatisfiesTSWMixedPrognostic`: diagnostic equations (23a)–(23f) and (24a)–(24b), and
  semi-discrete mixed prognostic equations (25a)–(25d).
- `tswDiscreteMaterialEnergy`, `tswDiscreteFluxEnergy`, `tswMixedEnergyRHS_eq_zero`,
  `hasDerivAt_tswDiscreteMixedEnergy_zero`: exact right-hand side cancellation (Eq. 26) and
  semi-discrete total energy conservation `d(ℋ_{m,h}^{tsw} + ℋ_{f,h}^{tsw})/dt = 0` (Eq. 27).
- `tswDiscreteMaterialEntropy`, `tswDiscreteFluxEntropy`, `tswMaterialEntropyGradDual`,
  `tswFluxEntropyGradDual`, `tswMixedEntropyResidual₁`, `tswMixedEntropyResidual₁'`,
  `tswMixedEntropyResidual₂`, `hasDerivAt_tswDiscreteMixedEntropy`,
  `tswMixedEntropyTendency_zero_of_exact`: discrete entropy functionals, variational derivatives
  (28a)–(28b), entropy production residuals (29)–(30), and exact vanishing when `b_h = b_h'` with
  exact projection.
- `tswDiscreteMass`, `tswDiscreteVorticity`, `hasDerivAt_tswDiscreteMass_zero`,
  `hasDerivAt_tswDiscreteLocalVorticity`, `tswDiscreteVorticity_eq_zero`,
  `hasDerivAt_tswDiscreteVorticity_zero`: discrete mass conservation, local baroclinic vorticity
  tendency, and global vorticity conservation.
- `compatibleComplex2DWitness`, `tswMixedConservationWitness`: non-vacuity witness on a
  finite discrete measure space.

## Source correspondence

- `ThermalAtmos.tex`, Section 2.1.1 (lines 490–679),
  Eqs. (21)–(30), and `\label{eq::tsw_mixed_S2}`
  (`arXiv:2305.12343`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2305_12343.FiniteElement
export PaperLib.FiniteElement.HilbertComplex (
  IsDiscreteSubcomplex discreteDiffL discreteDiffL_coe_apply
  rieszMass rieszMass_apply_apply rieszMass_symm_apply
  dualDiffL dualDiffL_apply_apply dualCodiffL dualCodiffL_apply_eq_dualDiffL
  dualCodiffL_rieszMass_symm_dualCodiffL_eq_zero
  lpScalarMulDual lpScalarMulDual_apply lpScalarMulDual_symm lpScalarMulDual_right_comm
  lpVecMulDual lpVecMulDual_apply lpVecMulDual_self_adjoint lpVecMulDual_eq_lpVecDotDual
  lpVecDotDual lpVecDotDual_apply)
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

/-! ### 1. Two-Dimensional Conforming Discrete de Rham Complex (Eq. 21) -/

section DiscreteComplex

/-- A conforming two-dimensional discrete de Rham complex
`ℝ ⟶ V₀ ⟶^{∇⊥} V₁ ⟶^{∇·} V₂ ⟶ 0` in `L²(μ)` with essentially bounded finite element spaces
and closed perpendicular-curl and divergence operators (Eq. 21). -/
structure CompatibleComplex2D {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) where
  /-- Conforming scalar `H¹` finite element space `V₀ ≤ L²(μ)`. -/
  V₀ : Submodule ℝ (Lp ℝ 2 μ)
  /-- Conforming vector `H(div)` finite element space `V₁ ≤ L²(μ; ℝ²)`. -/
  V₁ : Submodule ℝ (Lp (EuclideanSpace ℝ (Fin 2)) 2 μ)
  /-- Conforming scalar `L²` finite element space `V₂ ≤ L²(μ)`. -/
  V₂ : Submodule ℝ (Lp ℝ 2 μ)
  /-- Finite dimensionality of `V₀`. -/
  finiteDim_V₀ : FiniteDimensional ℝ V₀
  /-- Finite dimensionality of `V₁`. -/
  finiteDim_V₁ : FiniteDimensional ℝ V₁
  /-- Finite dimensionality of `V₂`. -/
  finiteDim_V₂ : FiniteDimensional ℝ V₂
  /-- Essential boundedness of elements in `V₀`. -/
  memLp_top_V₀ : ∀ ψ ∈ V₀, MemLp (ψ : Ω → ℝ) ⊤ μ
  /-- Essential boundedness of elements in `V₁`. -/
  memLp_top_V₁ : ∀ v ∈ V₁, MemLp (v : Ω → EuclideanSpace ℝ (Fin 2)) ⊤ μ
  /-- Essential boundedness of elements in `V₂`. -/
  memLp_top_V₂ : ∀ φ ∈ V₂, MemLp (φ : Ω → ℝ) ⊤ μ
  /-- Strong-form perpendicular curl operator `∇⊥ : D(∇⊥) ⊆ L²(μ) → L²(μ; ℝ²)`. -/
  curlPerp : Lp ℝ 2 μ →ₗ.[ℝ] Lp (EuclideanSpace ℝ (Fin 2)) 2 μ
  /-- Strong-form divergence operator `∇· : D(∇·) ⊆ L²(μ; ℝ²) → L²(μ)`. -/
  div2D : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ →ₗ.[ℝ] Lp ℝ 2 μ
  /-- Cochain-pair property `∇· ∘ ∇⊥ = 0` and closedness of `curlPerp` and `div2D`. -/
  isCochainPair : PaperLib.FiniteElement.HilbertComplex.IsCochainPair curlPerp div2D
  /-- Discrete subcomplex conformity `V₀ ≤ D(∇⊥)`, `∇⊥(V₀) ⊆ V₁`, `V₁ ≤ D(∇·)`, `∇·(V₁) ⊆ V₂`. -/
  isDiscreteSubcomplex : FiniteElement.IsDiscreteSubcomplex curlPerp div2D V₀ V₁ V₂

namespace CompatibleComplex2D

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (C : CompatibleComplex2D μ)

instance instFiniteDimensionalV₀ : FiniteDimensional ℝ C.V₀ := C.finiteDim_V₀
instance instFiniteDimensionalV₁ : FiniteDimensional ℝ C.V₁ := C.finiteDim_V₁
instance instFiniteDimensionalV₂ : FiniteDimensional ℝ C.V₂ := C.finiteDim_V₂

/-- Bounded discrete perpendicular curl operator `∇⊥ : V₀ →L[ℝ] V₁`. -/
def curlPerpL : C.V₀ →L[ℝ] C.V₁ :=
  FiniteElement.discreteDiffL C.isCochainPair.isClosed_fst C.isDiscreteSubcomplex.fst

/-- Bounded discrete divergence operator `∇· : V₁ →L[ℝ] V₂`. -/
def div2DL : C.V₁ →L[ℝ] C.V₂ :=
  FiniteElement.discreteDiffL C.isCochainPair.isClosed_snd C.isDiscreteSubcomplex.snd

/-- Discrete de Rham exactness `∇·(∇⊥ ψ_h) = 0` for all `ψ_h ∈ V₀` (Eq. 21). -/
theorem div2DL_curlPerpL_eq_zero (ψ : C.V₀) : C.div2DL (C.curlPerpL ψ) = 0 := by
  ext1
  rw [div2DL, FiniteElement.discreteDiffL_coe_apply]
  exact LinearPMap.coe_mem_ker_iff.mp
    (C.isCochainPair.range_le_ker
      (PaperLib.LinearPMap.mem_range.mpr
        ⟨⟨ψ.1, C.isDiscreteSubcomplex.fst.le_domain ψ.2⟩, rfl⟩))

end CompatibleComplex2D
end DiscreteComplex

/-! ### 2. Discrete Operators of Eqs. (22a)–(22j) -/

section DiscreteOperators

/-- Two-dimensional perpendicular product `q × v = [-q v₁, q v₀]ᵀ` on
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def tswPerpProd2D (q : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-q * v 1, q * v 0]

@[simp] theorem tswPerpProd2D_apply_zero (q : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    tswPerpProd2D q v 0 = -q * v 1 := rfl

@[simp] theorem tswPerpProd2D_apply_one (q : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    tswPerpProd2D q v 1 = q * v 0 := rfl

private lemma inner_tswPerpProd2D_self (q : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪tswPerpProd2D q v, v⟫_ℝ = 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    tswPerpProd2D_apply_zero, tswPerpProd2D_apply_one]
  ring

private lemma inner_tswPerpProd2D_skew (q : ℝ) (v w : EuclideanSpace ℝ (Fin 2)) :
    ⟪tswPerpProd2D q v, w⟫_ℝ = -⟪tswPerpProd2D q w, v⟫_ℝ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    tswPerpProd2D_apply_zero, tswPerpProd2D_apply_one]
  ring

private lemma norm_tswPerpProd2D_le (q : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖tswPerpProd2D q v‖ ≤ ‖q‖ * ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, tswPerpProd2D_apply_zero, tswPerpProd2D_apply_one]
  nlinarith [sq_nonneg (q * v 0), sq_nonneg (q * v 1)]

private lemma continuous_tswPerpProd2D :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ tswPerpProd2D p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact continuous_fst.neg.mul ((continuous_apply 1).comp
      ((PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).comp continuous_snd))
  · exact continuous_fst.mul ((continuous_apply 0).comp
      ((PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).comp continuous_snd))

private lemma memLp_two_tswPerpProd2D {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ψ : Lp ℝ 2 μ) (v : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ)
    (hψ : MemLp (ψ : Ω → ℝ) ⊤ μ) :
    MemLp (fun x ↦ tswPerpProd2D ((ψ : Ω → ℝ) x) ((v : Ω → EuclideanSpace ℝ (Fin 2)) x)) 2 μ :=
  hψ.of_bilin tswPerpProd2D 1 (Lp.memLp v) continuous_tswPerpProd2D
    (Filter.Eventually.of_forall fun x ↦ by
      rw [one_mul, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_mul, coe_nnNorm, coe_nnNorm]
      exact norm_tswPerpProd2D_le _ _)

private lemma memLp_two_mul_top {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (a b : Lp ℝ 2 μ) (ha : MemLp (a : Ω → ℝ) ⊤ μ) :
    MemLp (fun x ↦ (a : Ω → ℝ) x * (b : Ω → ℝ) x) 2 μ :=
  ha.of_bilin (fun r s : ℝ ↦ r * s) 1 (Lp.memLp b) continuous_mul
    (Filter.Eventually.of_forall fun x ↦ by simp [nnNorm_mul])

private lemma memLp_two_inner_top {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (u v : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ)
    (hu : MemLp (u : Ω → EuclideanSpace ℝ (Fin 2)) ⊤ μ) :
    MemLp (fun x ↦ ⟪(u : Ω → EuclideanSpace ℝ (Fin 2)) x,
      (v : Ω → EuclideanSpace ℝ (Fin 2)) x⟫_ℝ) 2 μ :=
  hu.of_bilin (fun x y : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, y⟫_ℝ) 1 (Lp.memLp v) continuous_inner
    (Filter.Eventually.of_forall fun x ↦ by
      rw [one_mul, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_mul, coe_nnNorm, coe_nnNorm,
        Real.norm_eq_abs]
      exact abs_real_inner_le_norm _ _)

namespace CompatibleComplex2D

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (C : CompatibleComplex2D μ)

/-- Discrete `V₀` mass operator `M₀ : V₀ ≃ₗᵢ[ℝ] V₀'` (Eq. 22a). -/
def tswM₀ : C.V₀ ≃ₗᵢ[ℝ] StrongDual ℝ C.V₀ := FiniteElement.rieszMass C.V₀

/-- Discrete `V₁` mass operator `M₁ : V₁ ≃ₗᵢ[ℝ] V₁'` (Eq. 22b). -/
def tswM₁ : C.V₁ ≃ₗᵢ[ℝ] StrongDual ℝ C.V₁ := FiniteElement.rieszMass C.V₁

/-- Discrete `V₂` mass operator `M₂ : V₂ ≃ₗᵢ[ℝ] V₂'` (Eq. 22c). -/
def tswM₂ : C.V₂ ≃ₗᵢ[ℝ] StrongDual ℝ C.V₂ := FiniteElement.rieszMass C.V₂

@[simp] theorem tswM₀_apply_apply (ψ χ : C.V₀) : C.tswM₀ ψ χ = ⟪ψ, χ⟫_ℝ :=
  FiniteElement.rieszMass_apply_apply ψ χ

theorem tswM₀_symm_apply (ℓ : StrongDual ℝ C.V₀) (ψ : C.V₀) :
    ⟪C.tswM₀.symm ℓ, ψ⟫_ℝ = ℓ ψ :=
  FiniteElement.rieszMass_symm_apply ℓ ψ

@[simp] theorem tswM₁_apply_apply (v w : C.V₁) : C.tswM₁ v w = ⟪v, w⟫_ℝ :=
  FiniteElement.rieszMass_apply_apply v w

theorem tswM₁_symm_apply (ℓ : StrongDual ℝ C.V₁) (v : C.V₁) :
    ⟪C.tswM₁.symm ℓ, v⟫_ℝ = ℓ v :=
  FiniteElement.rieszMass_symm_apply ℓ v

@[simp] theorem tswM₂_apply_apply (φ ψ : C.V₂) : C.tswM₂ φ ψ = ⟪φ, ψ⟫_ℝ :=
  FiniteElement.rieszMass_apply_apply φ ψ

theorem tswM₂_symm_apply (ℓ : StrongDual ℝ C.V₂) (φ : C.V₂) :
    ⟪C.tswM₂.symm ℓ, φ⟫_ℝ = ℓ φ :=
  FiniteElement.rieszMass_symm_apply ℓ φ

/-- Strong-form discrete divergence operator `D₂ : V₁ →L[ℝ] V₂'` (Eq. 22d). -/
def tswD₂ : C.V₁ →L[ℝ] StrongDual ℝ C.V₂ :=
  FiniteElement.dualDiffL C.isCochainPair.isClosed_snd C.isDiscreteSubcomplex.snd

/-- Weak-form discrete gradient transpose `D₂ᵀ : V₂ →L[ℝ] V₁'` (Eq. 22d). -/
def «tswD₂ᵀ» : C.V₂ →L[ℝ] StrongDual ℝ C.V₁ :=
  FiniteElement.dualCodiffL C.isCochainPair.isClosed_snd C.isDiscreteSubcomplex.snd

@[simp] theorem tswD₂_apply_apply (v : C.V₁) (φ : C.V₂) :
    C.tswD₂ v φ = ⟪C.div2DL v, φ⟫_ℝ :=
  FiniteElement.dualDiffL_apply_apply _ _ v φ

theorem «tswD₂ᵀ_apply_eq_tswD₂» (φ : C.V₂) (v : C.V₁) :
    C.«tswD₂ᵀ» φ v = C.tswD₂ v φ :=
  FiniteElement.dualCodiffL_apply_eq_dualDiffL _ _ φ v

theorem tswD₂_eq_tswM₂_div2DL (v : C.V₁) : C.tswD₂ v = C.tswM₂ (C.div2DL v) := by
  ext φ
  rw [tswD₂_apply_apply, tswM₂_apply_apply]

theorem tswM₂_symm_tswD₂ (v : C.V₁) : C.tswM₂.symm (C.tswD₂ v) = C.div2DL v := by
  rw [tswD₂_eq_tswM₂_div2DL, LinearIsometryEquiv.symm_apply_apply]

/-- Strong-form discrete perpendicular curl operator `R₁ : V₀ →L[ℝ] V₁'` (Eq. 22e). -/
def tswR₁ : C.V₀ →L[ℝ] StrongDual ℝ C.V₁ :=
  FiniteElement.dualDiffL C.isCochainPair.isClosed_fst C.isDiscreteSubcomplex.fst

/-- Weak-form discrete curl transpose `R₁ᵀ : V₁ →L[ℝ] V₀'` (Eq. 22e). -/
def «tswR₁ᵀ» : C.V₁ →L[ℝ] StrongDual ℝ C.V₀ :=
  FiniteElement.dualCodiffL C.isCochainPair.isClosed_fst C.isDiscreteSubcomplex.fst

@[simp] theorem tswR₁_apply_apply (ψ : C.V₀) (v : C.V₁) :
    C.tswR₁ ψ v = ⟪C.curlPerpL ψ, v⟫_ℝ :=
  FiniteElement.dualDiffL_apply_apply _ _ ψ v

theorem «tswR₁ᵀ_apply_eq_tswR₁» (v : C.V₁) (ψ : C.V₀) :
    C.«tswR₁ᵀ» v ψ = C.tswR₁ ψ v :=
  FiniteElement.dualCodiffL_apply_eq_dualDiffL _ _ v ψ

/-- Dual cochain exactness `R₁ᵀ M₁⁻¹ D₂ᵀ = 0` (Eqs. 21, 22d–22e). -/
theorem «tswR₁ᵀ_tswM₁_symm_tswD₂ᵀ_eq_zero» (φ : C.V₂) :
    C.«tswR₁ᵀ» (C.tswM₁.symm (C.«tswD₂ᵀ» φ)) = 0 :=
  FiniteElement.dualCodiffL_rieszMass_symm_dualCodiffL_eq_zero
    C.isCochainPair C.isDiscreteSubcomplex φ

/-- Discrete rotational Coriolis/vorticity operator `C₁(ψ_h, v_h) = ⟨ψ_h × v_h, ·⟩` (Eq. 22f). -/
def tswC₁ (ψ : C.V₀) (v : C.V₁) : StrongDual ℝ C.V₁ :=
  (InnerProductSpace.toDual ℝ (Lp (EuclideanSpace ℝ (Fin 2)) 2 μ)
    ((memLp_two_tswPerpProd2D μ (ψ : Lp ℝ 2 μ) (v : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ)
      (C.memLp_top_V₀ ψ.1 ψ.2)).toLp _)).comp C.V₁.subtypeL

@[simp] theorem tswC₁_apply (ψ : C.V₀) (v w : C.V₁) :
    C.tswC₁ ψ v w =
      ∫ x, ⟪tswPerpProd2D ((ψ : Lp ℝ 2 μ) x) ((v : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ) x),
        (w : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ) x⟫_ℝ ∂μ := by
  change InnerProductSpace.toDual ℝ (Lp (EuclideanSpace ℝ (Fin 2)) 2 μ)
    ((memLp_two_tswPerpProd2D μ (ψ : Lp ℝ 2 μ) (v : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ)
      (C.memLp_top_V₀ ψ.1 ψ.2)).toLp _) (w : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ) = _
  rw [InnerProductSpace.toDual_apply_apply, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_two_tswPerpProd2D μ (ψ : Lp ℝ 2 μ)
    (v : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ) (C.memLp_top_V₀ ψ.1 ψ.2)).coeFn_toLp] with x hx
  simp [hx]

/-- Orthogonality `C₁(ψ_h, v_h)(v_h) = 0` (Eqs. 22f, 26). -/
theorem tswC₁_self_eq_zero (ψ : C.V₀) (v : C.V₁) : C.tswC₁ ψ v v = 0 := by
  rw [tswC₁_apply]
  refine (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)).trans (integral_zero Ω ℝ)
  exact inner_tswPerpProd2D_self _ _

/-- Skew-symmetry `C₁(ψ_h, v_h)(w_h) = -C₁(ψ_h, w_h)(v_h)` (Eq. 22f). -/
theorem tswC₁_skew (ψ : C.V₀) (v w : C.V₁) : C.tswC₁ ψ v w = -C.tswC₁ ψ w v := by
  rw [tswC₁_apply, tswC₁_apply, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact inner_tswPerpProd2D_skew _ _ _

/-- Weighted `V₀` mass operator `M₀*(ψ_h, φ_h) = ⟨φ_h ψ_h, ·⟩` (Eq. 22g). -/
def tswM₀_star (ψ : C.V₀) (φ : C.V₂) : StrongDual ℝ C.V₀ :=
  FiniteElement.lpScalarMulDual μ (φ : Lp ℝ 2 μ) (ψ : Lp ℝ 2 μ) (C.memLp_top_V₂ φ.1 φ.2)

@[simp] theorem tswM₀_star_apply (ψ : C.V₀) (φ : C.V₂) (χ : C.V₀) :
    C.tswM₀_star ψ φ χ =
      ∫ x, ((φ : Lp ℝ 2 μ) x * (ψ : Lp ℝ 2 μ) x) * (χ : Lp ℝ 2 μ) x ∂μ :=
  FiniteElement.lpScalarMulDual_apply μ _ _ _ χ

/-- Weighted `V₁` mass operator `M₁*(v_h, φ_h) = ⟨φ_h v_h, ·⟩` (Eq. 22h). -/
def tswM₁_star (v : C.V₁) (φ : C.V₂) : StrongDual ℝ C.V₁ :=
  FiniteElement.lpVecMulDual μ (v : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ) (φ : Lp ℝ 2 μ)
    (C.memLp_top_V₂ φ.1 φ.2)

@[simp] theorem tswM₁_star_apply (v : C.V₁) (φ : C.V₂) (w : C.V₁) :
    C.tswM₁_star v φ w =
      ∫ x, ⟪(φ : Lp ℝ 2 μ) x • (v : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ) x,
        (w : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ) x⟫_ℝ ∂μ :=
  FiniteElement.lpVecMulDual_apply μ _ _ _ w

theorem tswM₁_star_self_adjoint (φ : C.V₂) (v w : C.V₁) :
    C.tswM₁_star v φ w = C.tswM₁_star w φ v :=
  FiniteElement.lpVecMulDual_self_adjoint μ (φ : Lp ℝ 2 μ) (C.memLp_top_V₂ φ.1 φ.2) v w

/-- Weighted `V₂` mass operator `M₂*(φ_h, φ_k) = ⟨φ_h φ_k, ·⟩` (Eq. 22i). -/
def tswM₂_star (φ₁ φ₂ : C.V₂) : StrongDual ℝ C.V₂ :=
  FiniteElement.lpScalarMulDual μ (φ₁ : Lp ℝ 2 μ) (φ₂ : Lp ℝ 2 μ) (C.memLp_top_V₂ φ₁.1 φ₁.2)

@[simp] theorem tswM₂_star_apply (φ₁ φ₂ φ₃ : C.V₂) :
    C.tswM₂_star φ₁ φ₂ φ₃ =
      ∫ x, ((φ₁ : Lp ℝ 2 μ) x * (φ₂ : Lp ℝ 2 μ) x) * (φ₃ : Lp ℝ 2 μ) x ∂μ :=
  FiniteElement.lpScalarMulDual_apply μ _ _ _ φ₃

theorem tswM₂_star_symm (φ₁ φ₂ : C.V₂) : C.tswM₂_star φ₁ φ₂ = C.tswM₂_star φ₂ φ₁ := by
  ext φ₃
  exact FiniteElement.lpScalarMulDual_symm μ _ _ (C.memLp_top_V₂ φ₁.1 φ₁.2)
    (C.memLp_top_V₂ φ₂.1 φ₂.2) φ₃

theorem tswM₂_star_right_comm (φ₁ φ₂ φ₃ : C.V₂) :
    C.tswM₂_star φ₁ φ₂ φ₃ = C.tswM₂_star φ₁ φ₃ φ₂ :=
  FiniteElement.lpScalarMulDual_right_comm μ (φ₁ : Lp ℝ 2 μ) (C.memLp_top_V₂ φ₁.1 φ₁.2) φ₂ φ₃

/-- Kinetic energy bilinear operator `K₂(v_h, v_k) = ⟨v_h · v_k, ·⟩` (Eq. 22j). -/
def tswK₂ (v w : C.V₁) : StrongDual ℝ C.V₂ :=
  FiniteElement.lpVecDotDual μ (v : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ)
    (w : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ) (C.memLp_top_V₁ v.1 v.2)

@[simp] theorem tswK₂_apply (v w : C.V₁) (φ : C.V₂) :
    C.tswK₂ v w φ =
      ∫ x, ⟪(v : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ) x,
        (w : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ) x⟫_ℝ * (φ : Lp ℝ 2 μ) x ∂μ :=
  FiniteElement.lpVecDotDual_apply μ _ _ _ φ

theorem tswK₂_symm (v w : C.V₁) : C.tswK₂ v w = C.tswK₂ w v := by
  ext φ
  rw [tswK₂_apply, tswK₂_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [real_inner_comm]

/-- Transpose `K₂ᵀ(v_h, φ_h) : V₁'` satisfying `K₂ᵀ(v_h, φ_h)(w_h) = K₂(v_h, w_h)(φ_h)`
(Eqs. 22j, 25a). -/
def «tswK₂ᵀ» (v : C.V₁) (φ : C.V₂) : StrongDual ℝ C.V₁ :=
  C.tswM₁_star v φ

theorem «tswK₂ᵀ_apply_eq_tswK₂» (v w : C.V₁) (φ : C.V₂) :
    C.«tswK₂ᵀ» v φ w = C.tswK₂ v w φ :=
  FiniteElement.lpVecMulDual_eq_lpVecDotDual μ (v : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ)
    (C.memLp_top_V₁ v.1 v.2) w φ (C.memLp_top_V₂ φ.1 φ.2)

end CompatibleComplex2D
end DiscreteOperators

/-! ### 3. Diagnostic and Semi-Discrete Mixed Prognostic Equations (Eqs. 23–25) -/

section DiagnosticsAndPrognostics

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Discrete diagnostic variables `(q_h, F_h, Φ_h^m, Φ_h^f, T_h^m, T_h^f, b_h', G_h)` for the
mixed thermal shallow water formulation (Eqs. 23a–23f, 24a–24b). -/
structure TSWMixedDiagnostics (C : CompatibleComplex2D μ) where
  /-- Discrete potential vorticity `q_h ∈ V₀`. -/
  q : C.V₀
  /-- Discrete mass flux `F_h ∈ V₁`. -/
  F : C.V₁
  /-- Discrete material Bernoulli function `Φ_h^m ∈ V₂`. -/
  Φm : C.V₂
  /-- Discrete flux Bernoulli function `Φ_h^f ∈ V₂`. -/
  Φf : C.V₂
  /-- Discrete material thermal potential `T_h^m ∈ V₂`. -/
  Tm : C.V₂
  /-- Discrete flux thermal potential `T_h^f ∈ V₂`. -/
  Tf : C.V₂
  /-- Diagnosed buoyancy `b_h' ∈ V₂` satisfying `M₂*(h_h, b_h') = M₂ B_h`. -/
  b' : C.V₂
  /-- Discrete buoyancy gradient per unit depth `G_h ∈ V₁`. -/
  G : C.V₁

/-- Discrete time tendencies `(du_h/dt, dh_h/dt, db_h/dt, dB_h/dt)` of the prognostic variables
in `V₁ × V₂ × V₂ × V₂` (Eqs. 25a–25d). -/
structure TSWMixedTendencies (C : CompatibleComplex2D μ) where
  /-- Velocity tendency `du_h/dt ∈ V₁`. -/
  du : C.V₁
  /-- Depth tendency `dh_h/dt ∈ V₂`. -/
  dh : C.V₂
  /-- Material buoyancy tendency `db_h/dt ∈ V₂`. -/
  db : C.V₂
  /-- Flux density-weighted buoyancy tendency `dB_h/dt ∈ V₂`. -/
  dB : C.V₂

/-- Diagnostic equations (23a)–(23f) and (24a)–(24b) linking
`(q_h, F_h, Φ_h^m, Φ_h^f, T_h^m, T_h^f, b_h', G_h)` to `(u_h, h_h, b_h, B_h)` and `f_h`. -/
def SatisfiesTSWMixedDiagnostics (C : CompatibleComplex2D μ)
    (u : C.V₁) (h b B : C.V₂) (f : C.V₀) (diag : TSWMixedDiagnostics C) : Prop :=
  C.tswM₀_star diag.q h = -C.«tswR₁ᵀ» u + C.tswM₀ f ∧
  C.tswM₁ diag.F = C.tswM₁_star u h ∧
  C.tswM₂ diag.Φm = (1 / 2 : ℝ) • C.tswK₂ u u + C.tswM₂_star h b ∧
  C.tswM₂ diag.Φf = (1 / 2 : ℝ) • C.tswK₂ u u + (1 / 2 : ℝ) • C.tswM₂ B ∧
  C.tswM₂ diag.Tm = (1 / 2 : ℝ) • C.tswM₂_star h h ∧
  C.tswM₂ diag.Tf = (1 / 2 : ℝ) • C.tswM₂ h ∧
  C.tswM₂_star h diag.b' = C.tswM₂ B ∧
  C.tswM₁_star diag.G h = -C.«tswD₂ᵀ» diag.b'

/-- Semi-discrete mixed thermal shallow water prognostic equations (25a)–(25d). -/
def SatisfiesTSWMixedPrognostic (C : CompatibleComplex2D μ)
    (b : C.V₂) (diag : TSWMixedDiagnostics C) (tend : TSWMixedTendencies C) : Prop :=
  C.tswM₁ tend.du =
    -C.tswC₁ diag.q diag.F +
    (1 / 2 : ℝ) • C.«tswD₂ᵀ» (diag.Φm + diag.Φf) +
    (1 / 2 : ℝ) • C.«tswK₂ᵀ» diag.G diag.Tm +
    (1 / 2 : ℝ) • C.tswM₁_star (C.tswM₁.symm (C.«tswD₂ᵀ» diag.Tf)) b ∧
  C.tswM₂ tend.dh = -C.tswD₂ diag.F ∧
  C.tswM₂ tend.db = -C.tswK₂ diag.G diag.F ∧
  C.tswM₂ tend.dB = -C.tswD₂ (C.tswM₁.symm (C.tswM₁_star diag.F b))

end DiagnosticsAndPrognostics

/-! ### 4. Discrete Mixed Energy Conservation (Eqs. 26–27) -/

section DiscreteEnergyConservation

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

private def kineticTrilinear (C : CompatibleComplex2D μ) :
    C.V₂ →ₗ[ℝ] C.V₁ →ₗ[ℝ] C.V₁ →ₗ[ℝ] ℝ where
  toFun φ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ C.tswM₁_star u φ v
          map_add' := fun v₁ v₂ ↦ map_add (C.tswM₁_star u φ) v₁ v₂
          map_smul' := fun r v ↦ map_smul (C.tswM₁_star u φ) r v }
      map_add' := fun u₁ u₂ ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [C.tswM₁_star_self_adjoint φ (u₁ + u₂) v, map_add,
          C.tswM₁_star_self_adjoint φ u₁ v, C.tswM₁_star_self_adjoint φ u₂ v]
      map_smul' := fun r u ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          smul_eq_mul]
        rw [C.tswM₁_star_self_adjoint φ (r • u) v, map_smul, smul_eq_mul,
          C.tswM₁_star_self_adjoint φ u v] }
  map_add' φ₁ φ₂ := by
    ext u v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    change C.«tswK₂ᵀ» u (φ₁ + φ₂) v = C.«tswK₂ᵀ» u φ₁ v + C.«tswK₂ᵀ» u φ₂ v
    rw [C.«tswK₂ᵀ_apply_eq_tswK₂», C.«tswK₂ᵀ_apply_eq_tswK₂», C.«tswK₂ᵀ_apply_eq_tswK₂»,
      map_add]
  map_smul' r φ := by
    ext u v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
    change C.«tswK₂ᵀ» u (r • φ) v = r * C.«tswK₂ᵀ» u φ v
    rw [C.«tswK₂ᵀ_apply_eq_tswK₂», C.«tswK₂ᵀ_apply_eq_tswK₂», map_smul, smul_eq_mul]

private def scalarTrilinear (C : CompatibleComplex2D μ) :
    C.V₂ →ₗ[ℝ] C.V₂ →ₗ[ℝ] C.V₂ →ₗ[ℝ] ℝ where
  toFun a :=
    { toFun := fun b ↦
        { toFun := fun c ↦ C.tswM₂_star a b c
          map_add' := fun c₁ c₂ ↦ map_add (C.tswM₂_star a b) c₁ c₂
          map_smul' := fun r c ↦ map_smul (C.tswM₂_star a b) r c }
      map_add' := fun b₁ b₂ ↦ by
        ext c
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [C.tswM₂_star_right_comm a (b₁ + b₂) c, map_add,
          C.tswM₂_star_right_comm a b₁ c, C.tswM₂_star_right_comm a b₂ c]
      map_smul' := fun r b ↦ by
        ext c
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          smul_eq_mul]
        rw [C.tswM₂_star_right_comm a (r • b) c, map_smul, smul_eq_mul,
          C.tswM₂_star_right_comm a b c] }
  map_add' a₁ a₂ := by
    ext b c
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    change C.tswM₂_star (a₁ + a₂) b c = C.tswM₂_star a₁ b c + C.tswM₂_star a₂ b c
    rw [C.tswM₂_star_symm (a₁ + a₂) b, C.tswM₂_star_right_comm b (a₁ + a₂) c, map_add,
      ← C.tswM₂_star_right_comm b a₁ c, C.tswM₂_star_symm b a₁,
      ← C.tswM₂_star_right_comm b a₂ c, C.tswM₂_star_symm b a₂]
  map_smul' r a := by
    ext b c
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
    change C.tswM₂_star (r • a) b c = r * C.tswM₂_star a b c
    rw [C.tswM₂_star_symm (r • a) b, C.tswM₂_star_right_comm b (r • a) c, map_smul, smul_eq_mul,
      ← C.tswM₂_star_right_comm b a c, C.tswM₂_star_symm b a]

/-- Discrete material thermal shallow water total energy
`ℋ_{m,h}^{tsw} = (1/2) ∫ h_h (u_h · u_h) dμ + (1/2) ∫ h_h² b_h dμ` (Eq. 27). -/
def CompatibleComplex2D.tswDiscreteMaterialEnergy (C : CompatibleComplex2D μ)
    (u : C.V₁) (h b : C.V₂) : ℝ :=
  (1 / 2 : ℝ) * C.tswM₁_star u h u + (1 / 2 : ℝ) * C.tswM₂_star h h b

/-- Discrete flux thermal shallow water total energy
`ℋ_{f,h}^{tsw} = (1/2) ∫ h_h (u_h · u_h) dμ + (1/2) ∫ h_h B_h dμ` (Eq. 27). -/
def CompatibleComplex2D.tswDiscreteFluxEnergy (C : CompatibleComplex2D μ)
    (u : C.V₁) (h B : C.V₂) : ℝ :=
  (1 / 2 : ℝ) * C.tswM₁_star u h u + (1 / 2 : ℝ) * ⟪h, B⟫_ℝ

/-- Exact right-hand side energy cancellation (Eq. 26): pairing the semi-discrete mixed
equations (25a)–(25d) with `[F_h, (1/2)(Φ_h^m + Φ_h^f), (1/2) T_h^m, (1/2) T_h^f]` vanishes
identically. -/
theorem tswMixedEnergyRHS_eq_zero (C : CompatibleComplex2D μ)
    (b : C.V₂) (diag : TSWMixedDiagnostics C) (tend : TSWMixedTendencies C)
    (hprog : SatisfiesTSWMixedPrognostic C b diag tend) :
    C.tswM₁ tend.du diag.F +
      C.tswM₂ tend.dh ((1 / 2 : ℝ) • (diag.Φm + diag.Φf)) +
      C.tswM₂ tend.db ((1 / 2 : ℝ) • diag.Tm) +
      C.tswM₂ tend.dB ((1 / 2 : ℝ) • diag.Tf) = 0 := by
  obtain ⟨hu, hh, hb, hB⟩ := hprog
  rw [hu, hh, hb, hB]
  simp only [add_apply, neg_apply, smul_apply, smul_eq_mul]
  have hC1 : C.tswC₁ diag.q diag.F diag.F = 0 := C.tswC₁_self_eq_zero diag.q diag.F
  have hD2 : C.«tswD₂ᵀ» (diag.Φm + diag.Φf) diag.F =
      C.tswD₂ diag.F ((1 / 2 : ℝ) • (diag.Φm + diag.Φf)) * 2 := by
    rw [C.«tswD₂ᵀ_apply_eq_tswD₂», map_smul, smul_eq_mul]
    ring
  have hK2 : C.«tswK₂ᵀ» diag.G diag.Tm diag.F =
      C.tswK₂ diag.G diag.F ((1 / 2 : ℝ) • diag.Tm) * 2 := by
    rw [C.«tswK₂ᵀ_apply_eq_tswK₂», map_smul, smul_eq_mul]
    ring
  have hM1 : C.tswM₁_star (C.tswM₁.symm (C.«tswD₂ᵀ» diag.Tf)) b diag.F =
      C.tswD₂ (C.tswM₁.symm (C.tswM₁_star diag.F b)) ((1 / 2 : ℝ) • diag.Tf) * 2 := by
    rw [C.tswM₁_star_self_adjoint b _ diag.F, ← C.tswM₁_symm_apply (C.tswM₁_star diag.F b),
      real_inner_comm, C.tswM₁_symm_apply, C.«tswD₂ᵀ_apply_eq_tswD₂», map_smul, smul_eq_mul]
    ring
  linarith

/-- Variational time-derivative formula for discrete material energy `ℋ_{m,h}^{tsw}` along any
differentiable trajectory satisfying diagnostics (23b), (23c), (23e). -/
theorem hasDerivAt_tswDiscreteMaterialEnergy (C : CompatibleComplex2D μ)
    {u : ℝ → C.V₁} {du : C.V₁} {h b B : ℝ → C.V₂} {dh db : C.V₂} {f : C.V₀} {t : ℝ}
    (hu : HasDerivAt u du t) (hh : HasDerivAt h dh t) (hb : HasDerivAt b db t)
    (diag : TSWMixedDiagnostics C)
    (hdiag : SatisfiesTSWMixedDiagnostics C (u t) (h t) (b t) (B t) f diag) :
    HasDerivAt (fun τ ↦ C.tswDiscreteMaterialEnergy (u τ) (h τ) (b τ))
      (C.tswM₁ diag.F du + C.tswM₂ diag.Φm dh + C.tswM₂ diag.Tm db) t := by
  obtain ⟨_, hF, hΦm, _, hTm, _, _, _⟩ := hdiag
  have hkin : HasDerivAt (fun τ ↦ C.tswM₁_star (u τ) (h τ) (u τ))
      (kineticTrilinear C dh (u t) (u t) + kineticTrilinear C (h t) du (u t) +
        kineticTrilinear C (h t) (u t) du) t :=
    hasDerivAt_trilinear_finDim (kineticTrilinear C) hh hu hu
  have hpot : HasDerivAt (fun τ ↦ C.tswM₂_star (h τ) (h τ) (b τ))
      (scalarTrilinear C dh (h t) (b t) + scalarTrilinear C (h t) dh (b t) +
        scalarTrilinear C (h t) (h t) db) t :=
    hasDerivAt_trilinear_finDim (scalarTrilinear C) hh hh hb
  have htot := (hkin.const_mul (1 / 2 : ℝ)).add (hpot.const_mul (1 / 2 : ℝ))
  have hval : (1 / 2 : ℝ) * (kineticTrilinear C dh (u t) (u t) +
        kineticTrilinear C (h t) du (u t) + kineticTrilinear C (h t) (u t) du) +
      (1 / 2 : ℝ) * (scalarTrilinear C dh (h t) (b t) + scalarTrilinear C (h t) dh (b t) +
        scalarTrilinear C (h t) (h t) db) =
      C.tswM₁ diag.F du + C.tswM₂ diag.Φm dh + C.tswM₂ diag.Tm db := by
    change (1 / 2 : ℝ) * (C.tswM₁_star (u t) dh (u t) +
        C.tswM₁_star du (h t) (u t) + C.tswM₁_star (u t) (h t) du) +
      (1 / 2 : ℝ) * (C.tswM₂_star dh (h t) (b t) +
        C.tswM₂_star (h t) dh (b t) + C.tswM₂_star (h t) (h t) db) = _
    have hk1 : C.tswM₁_star (u t) dh (u t) = C.tswK₂ (u t) (u t) dh :=
      C.«tswK₂ᵀ_apply_eq_tswK₂» (u t) (u t) dh
    have hk2 : C.tswM₁_star du (h t) (u t) = C.tswM₁_star (u t) (h t) du :=
      C.tswM₁_star_self_adjoint (h t) du (u t)
    have hs1 : C.tswM₂_star dh (h t) (b t) = C.tswM₂_star (h t) (b t) dh := by
      rw [C.tswM₂_star_symm dh (h t), C.tswM₂_star_right_comm (h t) dh (b t)]
    have hs2 : C.tswM₂_star (h t) dh (b t) = C.tswM₂_star (h t) (b t) dh :=
      C.tswM₂_star_right_comm (h t) dh (b t)
    rw [hF, hΦm, hTm, hk1, hk2, hs1, hs2]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  rwa [hval] at htot

/-- Variational time-derivative formula for discrete flux energy `ℋ_{f,h}^{tsw}` along any
differentiable trajectory satisfying diagnostics (23b), (23d), (23f). -/
theorem hasDerivAt_tswDiscreteFluxEnergy (C : CompatibleComplex2D μ)
    {u : ℝ → C.V₁} {du : C.V₁} {h b B : ℝ → C.V₂} {dh dB : C.V₂} {f : C.V₀} {t : ℝ}
    (hu : HasDerivAt u du t) (hh : HasDerivAt h dh t) (hB : HasDerivAt B dB t)
    (diag : TSWMixedDiagnostics C)
    (hdiag : SatisfiesTSWMixedDiagnostics C (u t) (h t) (b t) (B t) f diag) :
    HasDerivAt (fun τ ↦ C.tswDiscreteFluxEnergy (u τ) (h τ) (B τ))
      (C.tswM₁ diag.F du + C.tswM₂ diag.Φf dh + C.tswM₂ diag.Tf dB) t := by
  obtain ⟨_, hF, _, hΦf, _, hTf, _, _⟩ := hdiag
  have hkin : HasDerivAt (fun τ ↦ C.tswM₁_star (u τ) (h τ) (u τ))
      (kineticTrilinear C dh (u t) (u t) + kineticTrilinear C (h t) du (u t) +
        kineticTrilinear C (h t) (u t) du) t :=
    hasDerivAt_trilinear_finDim (kineticTrilinear C) hh hu hu
  have hpot : HasDerivAt (fun τ ↦ ⟪h τ, B τ⟫_ℝ) (⟪h t, dB⟫_ℝ + ⟪dh, B t⟫_ℝ) t :=
    hh.inner ℝ hB
  have htot := (hkin.const_mul (1 / 2 : ℝ)).add (hpot.const_mul (1 / 2 : ℝ))
  have hval : (1 / 2 : ℝ) * (kineticTrilinear C dh (u t) (u t) +
        kineticTrilinear C (h t) du (u t) + kineticTrilinear C (h t) (u t) du) +
      (1 / 2 : ℝ) * (⟪h t, dB⟫_ℝ + ⟪dh, B t⟫_ℝ) =
      C.tswM₁ diag.F du + C.tswM₂ diag.Φf dh + C.tswM₂ diag.Tf dB := by
    change (1 / 2 : ℝ) * (C.tswM₁_star (u t) dh (u t) +
        C.tswM₁_star du (h t) (u t) + C.tswM₁_star (u t) (h t) du) +
      (1 / 2 : ℝ) * (⟪h t, dB⟫_ℝ + ⟪dh, B t⟫_ℝ) = _
    have hk1 : C.tswM₁_star (u t) dh (u t) = C.tswK₂ (u t) (u t) dh :=
      C.«tswK₂ᵀ_apply_eq_tswK₂» (u t) (u t) dh
    have hk2 : C.tswM₁_star du (h t) (u t) = C.tswM₁_star (u t) (h t) du :=
      C.tswM₁_star_self_adjoint (h t) du (u t)
    have hinner1 : ⟪dh, B t⟫_ℝ = C.tswM₂ (B t) dh := by
      rw [C.tswM₂_apply_apply, real_inner_comm]
    have hinner2 : ⟪h t, dB⟫_ℝ = C.tswM₂ (h t) dB := (C.tswM₂_apply_apply (h t) dB).symm
    rw [hF, hΦf, hTf, hk1, hk2, hinner1, hinner2]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  rwa [hval] at htot

/-- Semi-discrete mixed total energy conservation (Eq. 27):
`(1/2) (dℋ_{m,h}^{tsw}/dt + dℋ_{f,h}^{tsw}/dt) = 0` along any differentiable solution of
Eqs. (23)–(25). -/
theorem hasDerivAt_tswDiscreteMixedEnergy_zero (C : CompatibleComplex2D μ)
    {u : ℝ → C.V₁} {du : C.V₁} {h b B : ℝ → C.V₂} {dh db dB : C.V₂} {f : C.V₀} {t : ℝ}
    (hu : HasDerivAt u du t) (hh : HasDerivAt h dh t)
    (hb : HasDerivAt b db t) (hB : HasDerivAt B dB t)
    (diag : TSWMixedDiagnostics C)
    (hdiag : SatisfiesTSWMixedDiagnostics C (u t) (h t) (b t) (B t) f diag)
    (hprog : SatisfiesTSWMixedPrognostic C (b t) diag ⟨du, dh, db, dB⟩) :
    HasDerivAt
      (fun τ ↦ (1 / 2 : ℝ) *
        (C.tswDiscreteMaterialEnergy (u τ) (h τ) (b τ) +
          C.tswDiscreteFluxEnergy (u τ) (h τ) (B τ))) 0 t := by
  have hm := hasDerivAt_tswDiscreteMaterialEnergy C hu hh hb diag hdiag
  have hf := hasDerivAt_tswDiscreteFluxEnergy C hu hh hB diag hdiag
  have hsum := (hm.add hf).const_mul (1 / 2 : ℝ)
  have hzero : (1 / 2 : ℝ) *
      ((C.tswM₁ diag.F du + C.tswM₂ diag.Φm dh + C.tswM₂ diag.Tm db) +
        (C.tswM₁ diag.F du + C.tswM₂ diag.Φf dh + C.tswM₂ diag.Tf dB)) = 0 := by
    have hcancel := tswMixedEnergyRHS_eq_zero C (b t) diag ⟨du, dh, db, dB⟩ hprog
    dsimp only at hcancel
    have hm1 : C.tswM₁ du diag.F = C.tswM₁ diag.F du := by
      rw [C.tswM₁_apply_apply, C.tswM₁_apply_apply, real_inner_comm]
    have hm2a : C.tswM₂ dh ((1 / 2 : ℝ) • (diag.Φm + diag.Φf)) =
        (1 / 2 : ℝ) * (C.tswM₂ diag.Φm dh + C.tswM₂ diag.Φf dh) := by
      rw [C.tswM₂_apply_apply, real_inner_comm, ← C.tswM₂_apply_apply, map_smul, map_add,
        smul_apply, add_apply, smul_eq_mul]
    have hm2b : C.tswM₂ db ((1 / 2 : ℝ) • diag.Tm) = (1 / 2 : ℝ) * C.tswM₂ diag.Tm db := by
      rw [C.tswM₂_apply_apply, real_inner_comm, ← C.tswM₂_apply_apply, map_smul, smul_apply,
        smul_eq_mul]
    have hm2c : C.tswM₂ dB ((1 / 2 : ℝ) • diag.Tf) = (1 / 2 : ℝ) * C.tswM₂ diag.Tf dB := by
      rw [C.tswM₂_apply_apply, real_inner_comm, ← C.tswM₂_apply_apply, map_smul, smul_apply,
        smul_eq_mul]
    rw [hm1, hm2a, hm2b, hm2c] at hcancel
    linarith
  rwa [hzero] at hsum

end DiscreteEnergyConservation

/-! ### 5. Discrete Mixed Entropy Production Residual (Eqs. 28–30) -/

section DiscreteEntropyProduction

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Discrete material thermal shallow water entropy
`𝒮_{m,h}^{tsw} = (1/2) ∫ h_h b_h² dμ` (Eq. 28a). -/
def CompatibleComplex2D.tswDiscreteMaterialEntropy (C : CompatibleComplex2D μ)
    (h b : C.V₂) : ℝ :=
  (1 / 2 : ℝ) * C.tswM₂_star h b b

/-- Discrete flux thermal shallow water entropy
`𝒮_{f,h}^{tsw} = (1/2) ∫ h_h (b_h')² dμ` where `M₂*(h_h, b_h') = M₂ B_h` (Eq. 28b). -/
def CompatibleComplex2D.tswDiscreteFluxEntropy (C : CompatibleComplex2D μ)
    (h b' : C.V₂) : ℝ :=
  (1 / 2 : ℝ) * C.tswM₂_star h b' b'

/-- Discrete variational derivative of material entropy `∇𝒮_{m,h}^{tsw}` acting on
`(M₁ du_h, M₂ dh_h, M₂ db_h)` (Eq. 28a). -/
def CompatibleComplex2D.tswMaterialEntropyGradDual (C : CompatibleComplex2D μ) (h b : C.V₂) :
    StrongDual ℝ C.V₁ × StrongDual ℝ C.V₂ × StrongDual ℝ C.V₂ :=
  (0,
    (1 / 2 : ℝ) • C.tswM₂_star b b,
    C.tswM₂_star h b)

/-- Discrete variational derivative of flux entropy `∇𝒮_{f,h}^{tsw}` acting on dual tendencies
`(M₁ du_h, M₂ dh_h, M₂ dB_h)` via the inverse weighted mass operator `M₂h = M₂*(h_h, ·)`
(Eq. 28b). -/
def CompatibleComplex2D.tswFluxEntropyGradDual (C : CompatibleComplex2D μ) (_h B : C.V₂)
    (M₂h : C.V₂ ≃L[ℝ] StrongDual ℝ C.V₂) :
    StrongDual ℝ (StrongDual ℝ C.V₁) ×
      StrongDual ℝ (StrongDual ℝ C.V₂) ×
      StrongDual ℝ (StrongDual ℝ C.V₂) :=
  (0,
    (-(1 / 2 : ℝ) : ℝ) • ((C.tswM₂_star B B).comp
      (M₂h.symm.toContinuousLinearMap.comp
        (C.tswM₂.toContinuousLinearMap.comp M₂h.symm.toContinuousLinearMap))),
    (C.tswM₂ B).comp M₂h.symm.toContinuousLinearMap)

/-- First discrete entropy production residual from the depth equation (Eq. 29). -/
def CompatibleComplex2D.tswMixedEntropyResidual₁ (C : CompatibleComplex2D μ) (b B : C.V₂)
    (M₂h : C.V₂ ≃L[ℝ] StrongDual ℝ C.V₂) (F : C.V₁) : ℝ :=
  (1 / 2 : ℝ) * C.tswM₂_star b b (C.tswM₂.symm (C.tswD₂ F)) -
    (1 / 2 : ℝ) * C.tswM₂_star B B (M₂h.symm (C.tswM₂ (M₂h.symm (C.tswD₂ F))))

/-- First discrete entropy production residual expressed in terms of `b_h` and `b_h'`
(Eq. 29 right-hand side). -/
def CompatibleComplex2D.tswMixedEntropyResidual₁' (C : CompatibleComplex2D μ)
    (b b' : C.V₂) (F : C.V₁) : ℝ :=
  (1 / 2 : ℝ) * C.tswM₂_star b b (C.div2DL F) -
    (1 / 2 : ℝ) * C.tswM₂_star b' b' (C.div2DL F)

/-- Second discrete entropy production residual from the buoyancy equations (Eq. 30). -/
def CompatibleComplex2D.tswMixedEntropyResidual₂ (C : CompatibleComplex2D μ) (h b B : C.V₂)
    (M₂h : C.V₂ ≃L[ℝ] StrongDual ℝ C.V₂)
    (M₁h : C.V₁ ≃L[ℝ] StrongDual ℝ C.V₁) (F : C.V₁) : ℝ :=
  -C.tswM₂_star h b
      (C.tswM₂.symm (C.tswK₂ F (M₁h.symm (C.«tswD₂ᵀ» (M₂h.symm (C.tswM₂ B)))))) +
    (C.tswM₂ B) (M₂h.symm (C.tswD₂ (C.tswM₁.symm (C.tswM₁_star F b))))

/-- Equivalence between the matrix-inverse and `b_h'`-forms of Residual 1 (Eq. 29) when
`(b_h')²` and `h_h (b_h')²` lie in `V₂` (such as piecewise constant `DG0` spaces). -/
theorem tswMixedEntropyResidual₁_eq_residual₁' (C : CompatibleComplex2D μ)
    (h b B b' : C.V₂) (M₂h : C.V₂ ≃L[ℝ] StrongDual ℝ C.V₂) (F : C.V₁)
    (hM₂h : ∀ φ : C.V₂, M₂h φ = C.tswM₂_star h φ)
    (hB_mul : (B : Lp ℝ 2 μ) =ᵐ[μ]
      fun x ↦ (h : Lp ℝ 2 μ) x * (b' : Lp ℝ 2 μ) x)
    (h_sq_mem : ∃ φ₁ φ₂ : C.V₂,
      ((φ₁ : Lp ℝ 2 μ) =ᵐ[μ] fun x ↦ (b' : Lp ℝ 2 μ) x ^ 2) ∧
      ((φ₂ : Lp ℝ 2 μ) =ᵐ[μ] fun x ↦ (h : Lp ℝ 2 μ) x * (b' : Lp ℝ 2 μ) x ^ 2)) :
    C.tswMixedEntropyResidual₁ b B M₂h F = C.tswMixedEntropyResidual₁' b b' F := by
  unfold CompatibleComplex2D.tswMixedEntropyResidual₁
    CompatibleComplex2D.tswMixedEntropyResidual₁'
  rw [C.tswM₂_symm_tswD₂]
  congr 1
  set η : C.V₂ := M₂h.symm (C.tswD₂ F)
  set ζ : C.V₂ := M₂h.symm (C.tswM₂ η)
  have hη : C.tswM₂_star h η = C.tswD₂ F := by
    rw [← hM₂h η, ContinuousLinearEquiv.apply_symm_apply]
  have hζ : C.tswM₂_star h ζ = C.tswM₂ η := by
    rw [← hM₂h ζ, ContinuousLinearEquiv.apply_symm_apply]
  obtain ⟨φ₁, φ₂, hφ₁, hφ₂⟩ := h_sq_mem
  have hζ_eval : C.tswM₂_star h ζ φ₂ = C.tswM₂ η φ₂ := congrArg (fun ℓ ↦ ℓ φ₂) hζ
  have hη_eval : C.tswM₂_star h η φ₁ = C.tswD₂ F φ₁ := congrArg (fun ℓ ↦ ℓ φ₁) hη
  have h1 : C.tswM₂_star B B ζ = C.tswM₂_star h ζ φ₂ := by
    rw [C.tswM₂_star_apply, C.tswM₂_star_apply]
    refine integral_congr_ae ?_
    filter_upwards [hB_mul, hφ₂] with x hxB hxφ₂
    rw [hxB, hxφ₂]
    ring
  have h2 : C.tswM₂ η φ₂ = C.tswM₂_star h η φ₁ := by
    rw [C.tswM₂_apply_apply, Submodule.coe_inner, MeasureTheory.L2.inner_def, C.tswM₂_star_apply]
    refine integral_congr_ae ?_
    filter_upwards [hφ₁, hφ₂] with x hxφ₁ hxφ₂
    rw [hxφ₁, hxφ₂]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have h3 : C.tswD₂ F φ₁ = C.tswM₂_star b' b' (C.div2DL F) := by
    rw [C.tswD₂_apply_apply, Submodule.coe_inner, MeasureTheory.L2.inner_def, C.tswM₂_star_apply]
    refine integral_congr_ae ?_
    filter_upwards [hφ₁] with x hxφ₁
    rw [hxφ₁]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [h1, hζ_eval, h2, hη_eval, h3]

/-- Variational time-derivative formula for discrete material entropy `𝒮_{m,h}^{tsw}`
(Eq. 28a). -/
theorem hasDerivAt_tswDiscreteMaterialEntropy (C : CompatibleComplex2D μ)
    {h b : ℝ → C.V₂} {dh db : C.V₂} {t : ℝ}
    (hh : HasDerivAt h dh t) (hb : HasDerivAt b db t) :
    HasDerivAt (fun τ ↦ C.tswDiscreteMaterialEntropy (h τ) (b τ))
      ((1 / 2 : ℝ) * C.tswM₂_star (b t) (b t) dh + C.tswM₂_star (h t) (b t) db) t := by
  have htril := hasDerivAt_trilinear_finDim (scalarTrilinear C) hh hb hb
  have htot := htril.const_mul (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) * (scalarTrilinear C dh (b t) (b t) +
      scalarTrilinear C (h t) db (b t) + scalarTrilinear C (h t) (b t) db) =
      (1 / 2 : ℝ) * C.tswM₂_star (b t) (b t) dh + C.tswM₂_star (h t) (b t) db := by
    change (1 / 2 : ℝ) * (C.tswM₂_star dh (b t) (b t) +
      C.tswM₂_star (h t) db (b t) + C.tswM₂_star (h t) (b t) db) = _
    have hs1 : C.tswM₂_star dh (b t) (b t) = C.tswM₂_star (b t) (b t) dh := by
      rw [C.tswM₂_star_symm dh (b t), C.tswM₂_star_right_comm (b t) dh (b t)]
    have hs2 : C.tswM₂_star (h t) db (b t) = C.tswM₂_star (h t) (b t) db :=
      C.tswM₂_star_right_comm (h t) db (b t)
    rw [hs1, hs2]
    ring
  rwa [hval] at htot

/-- Variational time-derivative formula for discrete flux entropy `𝒮_{f,h}^{tsw}` along any
differentiable trajectory satisfying `M₂*(h_h, b_h') = M₂ B_h` (Eqs. 24a, 28b). -/
theorem hasDerivAt_tswDiscreteFluxEntropy (C : CompatibleComplex2D μ)
    {h B b' : ℝ → C.V₂} {dh dB db' : C.V₂} {t : ℝ}
    (hh : HasDerivAt h dh t) (hB : HasDerivAt B dB t) (hb' : HasDerivAt b' db' t)
    (hdiag : ∀ τ, C.tswM₂_star (h τ) (b' τ) = C.tswM₂ (B τ)) :
    HasDerivAt (fun τ ↦ C.tswDiscreteFluxEntropy (h τ) (b' τ))
      (-(1 / 2 : ℝ) * C.tswM₂_star (b' t) (b' t) dh + C.tswM₂ (b' t) dB) t := by
  have htril := hasDerivAt_trilinear_finDim (scalarTrilinear C) hh hb' hb'
  have htot := htril.const_mul (1 / 2 : ℝ)
  have hrel_deriv := hasDerivAt_trilinear_finDim (scalarTrilinear C) hh hb'
    (hasDerivAt_const t (b' t))
  have hrel_eq : (fun τ ↦ scalarTrilinear C (h τ) (b' τ) (b' t)) =
      fun τ ↦ C.tswM₂ (B τ) (b' t) := by
    ext τ
    change C.tswM₂_star (h τ) (b' τ) (b' t) = C.tswM₂ (B τ) (b' t)
    rw [hdiag τ]
  rw [hrel_eq] at hrel_deriv
  have hB_eval : HasDerivAt (fun τ ↦ C.tswM₂ (B τ) (b' t)) (C.tswM₂ dB (b' t)) t := by
    have hL : (fun τ ↦ C.tswM₂ (B τ) (b' t)) = fun τ ↦ ⟪B τ, b' t⟫_ℝ := by
      ext τ; exact C.tswM₂_apply_apply (B τ) (b' t)
    rw [hL]
    simpa [C.tswM₂_apply_apply] using hB.inner ℝ (hasDerivAt_const t (b' t))
  have hcompat : C.tswM₂_star dh (b' t) (b' t) + C.tswM₂_star (h t) db' (b' t) =
      C.tswM₂ dB (b' t) := by
    have huniq := hrel_deriv.unique hB_eval
    change C.tswM₂_star dh (b' t) (b' t) + C.tswM₂_star (h t) db' (b' t) +
      C.tswM₂_star (h t) (b' t) 0 = C.tswM₂ dB (b' t) at huniq
    rwa [map_zero, add_zero] at huniq
  have hval : (1 / 2 : ℝ) * (scalarTrilinear C dh (b' t) (b' t) +
      scalarTrilinear C (h t) db' (b' t) + scalarTrilinear C (h t) (b' t) db') =
      -(1 / 2 : ℝ) * C.tswM₂_star (b' t) (b' t) dh + C.tswM₂ (b' t) dB := by
    change (1 / 2 : ℝ) * (C.tswM₂_star dh (b' t) (b' t) +
      C.tswM₂_star (h t) db' (b' t) + C.tswM₂_star (h t) (b' t) db') = _
    have hs1 : C.tswM₂_star dh (b' t) (b' t) = C.tswM₂_star (b' t) (b' t) dh := by
      rw [C.tswM₂_star_symm dh (b' t), C.tswM₂_star_right_comm (b' t) dh (b' t)]
    have hs2 : C.tswM₂_star (h t) db' (b' t) = C.tswM₂_star (h t) (b' t) db' :=
      C.tswM₂_star_right_comm (h t) db' (b' t)
    have hBsym : C.tswM₂ dB (b' t) = C.tswM₂ (b' t) dB := by
      rw [C.tswM₂_apply_apply, C.tswM₂_apply_apply, real_inner_comm]
    linarith
  rwa [hval] at htot

private lemma tswM₂_symm_eval (C : CompatibleComplex2D μ) (φ : C.V₂) (ℓ : StrongDual ℝ C.V₂) :
    C.tswM₂ φ (C.tswM₂.symm ℓ) = ℓ φ := by
  rw [C.tswM₂_apply_apply, real_inner_comm, C.tswM₂_symm_apply]

private lemma tswK₂_neg_right (C : CompatibleComplex2D μ) (v w : C.V₁) :
    C.tswK₂ v (-w) = -C.tswK₂ v w := by
  ext φ
  rw [C.tswK₂_apply, neg_apply, C.tswK₂_apply, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_neg (w : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ)] with x hx
  have hxw : ((-w : C.V₁) : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ) x =
      -((w : C.V₁) : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ) x := hx
  rw [hxw, inner_neg_right, neg_mul]

private lemma ring_entropy_rate (a₁ a₂ a₃ a₄ : ℝ) :
    (1 / 2 : ℝ) * (((1 / 2 : ℝ) * (-a₁) + a₃) + (-(1 / 2 : ℝ) * (-a₂) + (-a₄))) =
      -(1 / 2 : ℝ) * (((1 / 2 : ℝ) * a₁ - (1 / 2 : ℝ) * a₂) + (-a₃ + a₄)) := by
  ring

/-- Semi-discrete mixed entropy production rate (Eqs. 29–30): along any differentiable trajectory
solving Eqs. (23)–(25),
`(1/2) (d𝒮_{m,h}^{tsw}/dt + d𝒮_{f,h}^{tsw}/dt) = -(1/2) (Residual₁' + Residual₂)`. -/
theorem hasDerivAt_tswDiscreteMixedEntropy (C : CompatibleComplex2D μ)
    {u : ℝ → C.V₁} {du : C.V₁} {h b B b' : ℝ → C.V₂} {dh db dB db' : C.V₂}
    {f : C.V₀} {t : ℝ}
    (hh : HasDerivAt h dh t) (hb : HasDerivAt b db t)
    (hB : HasDerivAt B dB t) (hb' : HasDerivAt b' db' t)
    (hb'_all : ∀ τ, C.tswM₂_star (h τ) (b' τ) = C.tswM₂ (B τ))
    (M₂h : C.V₂ ≃L[ℝ] StrongDual ℝ C.V₂)
    (M₁h : C.V₁ ≃L[ℝ] StrongDual ℝ C.V₁)
    (hM₂h : ∀ φ : C.V₂, M₂h φ = C.tswM₂_star (h t) φ)
    (hM₁h : ∀ v : C.V₁, M₁h v = C.tswM₁_star v (h t))
    (diag : TSWMixedDiagnostics C)
    (hdiag : SatisfiesTSWMixedDiagnostics C (u t) (h t) (b t) (B t) f diag)
    (hprog : SatisfiesTSWMixedPrognostic C (b t) diag ⟨du, dh, db, dB⟩)
    (hb'_eq : diag.b' = b' t) :
    HasDerivAt
      (fun τ ↦ (1 / 2 : ℝ) *
        (C.tswDiscreteMaterialEntropy (h τ) (b τ) +
          C.tswDiscreteFluxEntropy (h τ) (b' τ)))
      (-(1 / 2 : ℝ) *
        (C.tswMixedEntropyResidual₁' (b t) (b' t) diag.F +
          C.tswMixedEntropyResidual₂ (h t) (b t) (B t) M₂h M₁h diag.F)) t := by
  have hm := hasDerivAt_tswDiscreteMaterialEntropy C hh hb
  have hf := hasDerivAt_tswDiscreteFluxEntropy C hh hB hb' hb'_all
  have hsum := (hm.add hf).const_mul (1 / 2 : ℝ)
  obtain ⟨_, _, _, _, _, _, hb'_diag, hG_diag⟩ := hdiag
  obtain ⟨_, hdh, hdb, hdB⟩ := hprog
  have hdh_eq : dh = -C.div2DL diag.F := by
    have := congrArg C.tswM₂.symm hdh
    rw [LinearIsometryEquiv.symm_apply_apply, map_neg, C.tswM₂_symm_tswD₂] at this
    exact this
  have hdb_eq : db = -C.tswM₂.symm (C.tswK₂ diag.G diag.F) := by
    have := congrArg C.tswM₂.symm hdb
    rw [LinearIsometryEquiv.symm_apply_apply, map_neg] at this
    exact this
  have hdB_eq : dB = -C.tswM₂.symm (C.tswD₂ (C.tswM₁.symm (C.tswM₁_star diag.F (b t)))) := by
    have := congrArg C.tswM₂.symm hdB
    rw [LinearIsometryEquiv.symm_apply_apply, map_neg] at this
    exact this
  have hb'_inv : b' t = M₂h.symm (C.tswM₂ (B t)) := by
    apply M₂h.injective
    rw [ContinuousLinearEquiv.apply_symm_apply, hM₂h, ← hb'_eq, hb'_diag]
  have hG_inv : diag.G = -M₁h.symm (C.«tswD₂ᵀ» (M₂h.symm (C.tswM₂ (B t)))) := by
    apply M₁h.injective
    rw [map_neg, ContinuousLinearEquiv.apply_symm_apply, hM₁h, hG_diag, ← hb'_inv, hb'_eq]
  have hterm_b : C.tswM₂_star (h t) (b t) db =
      C.tswM₂_star (h t) (b t)
        (C.tswM₂.symm (C.tswK₂ diag.F (M₁h.symm (C.«tswD₂ᵀ» (M₂h.symm (C.tswM₂ (B t))))))) := by
    have hneg1 :
        C.tswM₂.symm (-C.tswK₂ diag.F (M₁h.symm (C.«tswD₂ᵀ» (M₂h.symm (C.tswM₂ (B t)))))) =
          -C.tswM₂.symm (C.tswK₂ diag.F (M₁h.symm (C.«tswD₂ᵀ» (M₂h.symm (C.tswM₂ (B t)))))) :=
      map_neg _ _
    have hneg2 :
        C.tswM₂_star (h t) (b t)
            (-C.tswM₂.symm (C.tswK₂ diag.F (M₁h.symm (C.«tswD₂ᵀ» (M₂h.symm (C.tswM₂ (B t))))))) =
          -C.tswM₂_star (h t) (b t)
            (C.tswM₂.symm (C.tswK₂ diag.F (M₁h.symm (C.«tswD₂ᵀ» (M₂h.symm (C.tswM₂ (B t))))))) :=
      map_neg _ _
    rw [hdb_eq, map_neg, hG_inv, C.tswK₂_symm, tswK₂_neg_right, hneg1, hneg2, neg_neg]
  have hterm_B : C.tswM₂ (b' t) dB =
      -(C.tswM₂ (B t)) (M₂h.symm (C.tswD₂ (C.tswM₁.symm (C.tswM₁_star diag.F (b t))))) := by
    rw [hdB_eq, map_neg]
    let ℓ : StrongDual ℝ C.V₂ := C.tswD₂ (C.tswM₁.symm (C.tswM₁_star diag.F (b t)))
    have hM₂h_sym : ∀ x y : C.V₂, M₂h x y = M₂h y x := fun x y ↦ by
      rw [hM₂h x, hM₂h y, C.tswM₂_star_right_comm (h t) x y]
    have hsym_inv : ∀ α β : StrongDual ℝ C.V₂, α (M₂h.symm β) = β (M₂h.symm α) := fun α β ↦ by
      calc α (M₂h.symm β) = M₂h (M₂h.symm α) (M₂h.symm β) := by
            rw [ContinuousLinearEquiv.apply_symm_apply]
        _ = M₂h (M₂h.symm β) (M₂h.symm α) := hM₂h_sym _ _
        _ = β (M₂h.symm α) := by rw [ContinuousLinearEquiv.apply_symm_apply]
    have heq : C.tswM₂ (b' t) (C.tswM₂.symm ℓ) = (C.tswM₂ (B t)) (M₂h.symm ℓ) := by
      rw [tswM₂_symm_eval, hb'_inv]
      exact hsym_inv ℓ (C.tswM₂ (B t))
    exact congrArg Neg.neg heq
  have hdh1 : C.tswM₂_star (b t) (b t) dh = -C.tswM₂_star (b t) (b t) (C.div2DL diag.F) := by
    rw [hdh_eq, map_neg]
  have hdh2 : C.tswM₂_star (b' t) (b' t) dh = -C.tswM₂_star (b' t) (b' t) (C.div2DL diag.F) := by
    rw [hdh_eq, map_neg]
  refine hsum.congr_deriv ?_
  rw [hdh1, hdh2, hterm_b, hterm_B]
  exact ring_entropy_rate _ _ _ _

/-- Exact entropy conservation in the limit `b_h = b_h'` with exact `V₁`-flux projection and
integration by parts (`Residual₁' = 0` and `Residual₂ = 0`, lines 664–670). -/
theorem tswMixedEntropyTendency_zero_of_exact (C : CompatibleComplex2D μ)
    (h b B b' : C.V₂) (M₂h : C.V₂ ≃L[ℝ] StrongDual ℝ C.V₂)
    (M₁h : C.V₁ ≃L[ℝ] StrongDual ℝ C.V₁) (F : C.V₁)
    (hb_eq : b = b')
    (hM₂h : ∀ φ : C.V₂, M₂h φ = C.tswM₂_star h φ)
    (hb'_inv : b' = M₂h.symm (C.tswM₂ B))
    (hibp :
      let G := -M₁h.symm (C.«tswD₂ᵀ» (M₂h.symm (C.tswM₂ B)))
      let flux := C.tswM₁.symm (C.tswM₁_star F b)
      ∫ x, (⟪(F : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ) x,
          (G : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ) x⟫_ℝ * (B : Lp ℝ 2 μ) x +
        (b' : Lp ℝ 2 μ) x * (C.div2DL flux : Lp ℝ 2 μ) x) ∂μ = 0) :
    C.tswMixedEntropyResidual₁' b b' F = 0 ∧
      C.tswMixedEntropyResidual₂ h b B M₂h M₁h F = 0 := by
  refine ⟨?_, ?_⟩
  · unfold CompatibleComplex2D.tswMixedEntropyResidual₁'
    rw [hb_eq, sub_self]
  · unfold CompatibleComplex2D.tswMixedEntropyResidual₂
    have hMB : C.tswM₂_star h b = C.tswM₂ B := by
      rw [hb_eq, ← hM₂h b', hb'_inv, ContinuousLinearEquiv.apply_symm_apply]
    rw [hMB, tswM₂_symm_eval]
    set G := -M₁h.symm (C.«tswD₂ᵀ» (M₂h.symm (C.tswM₂ B)))
    set flux := C.tswM₁.symm (C.tswM₁_star F b)
    have hKneg : C.tswK₂ F (M₁h.symm (C.«tswD₂ᵀ» (M₂h.symm (C.tswM₂ B)))) B =
        -C.tswK₂ F G B := by
      have hG : M₁h.symm (C.«tswD₂ᵀ» (M₂h.symm (C.tswM₂ B))) = -G := by simp [G]
      rw [hG, C.tswK₂_apply, C.tswK₂_apply, ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_neg (G : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ)] with x hx
      have hxG : ((-G : C.V₁) : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ) x =
          -((G : C.V₁) : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ) x := hx
      rw [hxG, inner_neg_right, neg_mul]
    have hM₂h_sym : ∀ x y : C.V₂, M₂h x y = M₂h y x := fun x y ↦ by
      rw [hM₂h x, hM₂h y, C.tswM₂_star_right_comm h x y]
    have hsym_inv : ∀ α β : StrongDual ℝ C.V₂, α (M₂h.symm β) = β (M₂h.symm α) := fun α β ↦ by
      calc α (M₂h.symm β) = M₂h (M₂h.symm α) (M₂h.symm β) := by
            rw [ContinuousLinearEquiv.apply_symm_apply]
        _ = M₂h (M₂h.symm β) (M₂h.symm α) := hM₂h_sym _ _
        _ = β (M₂h.symm α) := by rw [ContinuousLinearEquiv.apply_symm_apply]
    have hB_term : (C.tswM₂ B) (M₂h.symm (C.tswD₂ flux)) = C.tswD₂ flux b' := by
      rw [hsym_inv (C.tswM₂ B) (C.tswD₂ flux), ← hb'_inv]
    rw [hKneg, neg_neg, hB_term, C.tswK₂_apply, C.tswD₂_apply_apply, Submodule.coe_inner,
      MeasureTheory.L2.inner_def]
    dsimp only [G, flux] at hibp
    have hsecond : ∫ x, ⟪(C.div2DL flux : Lp ℝ 2 μ) x, (b' : Lp ℝ 2 μ) x⟫_ℝ ∂μ =
        ∫ x, (b' : Lp ℝ 2 μ) x * (C.div2DL flux : Lp ℝ 2 μ) x ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [RCLike.inner_apply, conj_trivial]
    rw [hsecond, ← integral_add]
    · exact hibp
    · exact (memLp_two_inner_top μ _ _ (C.memLp_top_V₁ F.1 F.2)).integrable_mul
        (Lp.memLp B.1)
    · exact (Lp.memLp b'.1).integrable_mul (Lp.memLp (C.div2DL flux).1)

end DiscreteEntropyProduction

/-! ### 6. Discrete Mass and Global Vorticity Conservation (lines 672–678) -/

section MassAndVorticityConservation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Discrete total mass `ℳ_h^{tsw} = ⟨h_h, 1⟩` paired against the constant `1 ∈ V₂` (line 673). -/
def CompatibleComplex2D.tswDiscreteMass (C : CompatibleComplex2D μ) (h one₂ : C.V₂) : ℝ :=
  ⟪h, one₂⟫_ℝ

/-- Discrete global potential vorticity `𝒲_h^{tsw} = ⟨h_h q_h - f_h, 1⟩` paired against
`1 ∈ V₀` (line 674). -/
def CompatibleComplex2D.tswDiscreteVorticity (C : CompatibleComplex2D μ)
    (h : C.V₂) (q f one₀ : C.V₀) : ℝ :=
  C.tswM₀_star q h one₀ - ⟪f, one₀⟫_ℝ

/-- Discrete mass conservation `dℳ_h^{tsw}/dt = 0` (line 674): testing Eq. (25b) with
`φ_h = 1 ∈ V₂` gives `d/dt ⟨h_h, 1⟩ = 0` whenever `D₂ F_h (1) = 0`. -/
theorem hasDerivAt_tswDiscreteMass_zero (C : CompatibleComplex2D μ)
    {h : ℝ → C.V₂} {dh : C.V₂} {t : ℝ} (one₂ : C.V₂)
    (hh : HasDerivAt h dh t)
    (hdh : C.tswM₂ dh one₂ = 0) :
    HasDerivAt (fun τ ↦ C.tswDiscreteMass (h τ) one₂) 0 t := by
  have hinner : HasDerivAt (fun τ ↦ ⟪h τ, one₂⟫_ℝ) (⟪h t, 0⟫_ℝ + ⟪dh, one₂⟫_ℝ) t :=
    hh.inner ℝ (hasDerivAt_const t one₂)
  have hzero : ⟪h t, (0 : C.V₂)⟫_ℝ + ⟪dh, one₂⟫_ℝ = 0 := by
    rw [inner_zero_right, zero_add, ← C.tswM₂_apply_apply, hdh]
  rwa [hzero] at hinner

/-- Local potential vorticity tendency for an arbitrary test function `ψ_h ∈ V₀` (lines 675–677):
setting `v_h = ∇⊥ ψ_h` in Eq. (25a) eliminates the Bernoulli gradient term via `∇·(∇⊥ ψ_h) = 0`,
leaving the vorticity flux and the two baroclinic buoyancy torque terms. -/
theorem hasDerivAt_tswDiscreteLocalVorticity (C : CompatibleComplex2D μ)
    {u : ℝ → C.V₁} {du : C.V₁} {h b : ℝ → C.V₂} {dh db dB : C.V₂}
    {q : ℝ → C.V₀} (f ψ : C.V₀) {t : ℝ}
    (hu : HasDerivAt u du t)
    (hq_diag : ∀ τ, C.tswM₀_star (q τ) (h τ) = -C.«tswR₁ᵀ» (u τ) + C.tswM₀ f)
    (diag : TSWMixedDiagnostics C)
    (hprog : SatisfiesTSWMixedPrognostic C (b t) diag ⟨du, dh, db, dB⟩) :
    HasDerivAt (fun τ ↦ C.tswDiscreteVorticity (h τ) (q τ) f ψ)
      (C.tswC₁ diag.q diag.F (C.curlPerpL ψ) -
        (1 / 2 : ℝ) * C.«tswK₂ᵀ» diag.G diag.Tm (C.curlPerpL ψ) -
        (1 / 2 : ℝ) * C.tswM₁_star (C.tswM₁.symm (C.«tswD₂ᵀ» diag.Tf)) (b t)
          (C.curlPerpL ψ)) t := by
  have hrel : (fun τ ↦ C.tswDiscreteVorticity (h τ) (q τ) f ψ) =
      fun τ ↦ -⟪C.curlPerpL ψ, u τ⟫_ℝ := by
    ext τ
    unfold CompatibleComplex2D.tswDiscreteVorticity
    rw [hq_diag τ, add_apply, neg_apply, C.«tswR₁ᵀ_apply_eq_tswR₁», C.tswR₁_apply_apply,
      C.tswM₀_apply_apply]
    ring
  rw [hrel]
  have hu_pair : HasDerivAt (fun τ ↦ -⟪C.curlPerpL ψ, u τ⟫_ℝ)
      (-(⟪C.curlPerpL ψ, du⟫_ℝ + ⟪(0 : C.V₁), u t⟫_ℝ)) t :=
    ((hasDerivAt_const t (C.curlPerpL ψ)).inner ℝ hu).neg
  obtain ⟨hdu, _, _, _⟩ := hprog
  have hbernoulli : C.«tswD₂ᵀ» (diag.Φm + diag.Φf) (C.curlPerpL ψ) = 0 := by
    rw [C.«tswD₂ᵀ_apply_eq_tswD₂», C.tswD₂_apply_apply, C.div2DL_curlPerpL_eq_zero,
      inner_zero_left]
  have hval : -(⟪C.curlPerpL ψ, du⟫_ℝ + ⟪(0 : C.V₁), u t⟫_ℝ) =
      C.tswC₁ diag.q diag.F (C.curlPerpL ψ) -
        (1 / 2 : ℝ) * C.«tswK₂ᵀ» diag.G diag.Tm (C.curlPerpL ψ) -
        (1 / 2 : ℝ) * C.tswM₁_star (C.tswM₁.symm (C.«tswD₂ᵀ» diag.Tf)) (b t)
          (C.curlPerpL ψ) := by
    rw [inner_zero_left, add_zero, real_inner_comm, ← C.tswM₁_apply_apply, hdu]
    simp only [add_apply, neg_apply, smul_apply, smul_eq_mul, hbernoulli]
    ring
  rwa [hval] at hu_pair

/-- Algebraic vanishing of global vorticity `⟨h_h q_h - f_h, 1⟩ = 0` when `∇⊥ 1 = 0`
(line 674). -/
theorem tswDiscreteVorticity_eq_zero (C : CompatibleComplex2D μ)
    (u : C.V₁) (h b B : C.V₂) (f one₀ : C.V₀) (diag : TSWMixedDiagnostics C)
    (hdiag : SatisfiesTSWMixedDiagnostics C u h b B f diag)
    (hone₀ : C.curlPerpL one₀ = 0) :
    C.tswDiscreteVorticity h diag.q f one₀ = 0 := by
  obtain ⟨hq, _, _, _, _, _, _, _⟩ := hdiag
  unfold CompatibleComplex2D.tswDiscreteVorticity
  rw [hq, add_apply, neg_apply, C.«tswR₁ᵀ_apply_eq_tswR₁», C.tswR₁_apply_apply, hone₀,
    inner_zero_left, neg_zero, zero_add, C.tswM₀_apply_apply, sub_self]

/-- Global potential vorticity conservation `d𝒲_h^{tsw}/dt = 0` when `∇⊥ 1 = 0` (line 674). -/
theorem hasDerivAt_tswDiscreteVorticity_zero (C : CompatibleComplex2D μ)
    {u : ℝ → C.V₁} {du : C.V₁} {h b : ℝ → C.V₂} {dh db dB : C.V₂}
    {q : ℝ → C.V₀} (f one₀ : C.V₀) {t : ℝ}
    (hu : HasDerivAt u du t)
    (hq_diag : ∀ τ, C.tswM₀_star (q τ) (h τ) = -C.«tswR₁ᵀ» (u τ) + C.tswM₀ f)
    (diag : TSWMixedDiagnostics C)
    (hprog : SatisfiesTSWMixedPrognostic C (b t) diag ⟨du, dh, db, dB⟩)
    (hone₀ : C.curlPerpL one₀ = 0) :
    HasDerivAt (fun τ ↦ C.tswDiscreteVorticity (h τ) (q τ) f one₀) 0 t := by
  have hloc := hasDerivAt_tswDiscreteLocalVorticity C f one₀ hu hq_diag diag hprog
  have hzero : C.tswC₁ diag.q diag.F (C.curlPerpL one₀) -
      (1 / 2 : ℝ) * C.«tswK₂ᵀ» diag.G diag.Tm (C.curlPerpL one₀) -
      (1 / 2 : ℝ) * C.tswM₁_star (C.tswM₁.symm (C.«tswD₂ᵀ» diag.Tf)) (b t)
        (C.curlPerpL one₀) = 0 := by
    rw [hone₀, map_zero, map_zero, map_zero]
    ring
  rwa [hzero] at hloc

end MassAndVorticityConservation

/-! ### 7. Non-Vacuity Witness on a Discrete Measure Space -/

section NonVacuityWitness

/-- Unit constant `L²` scalar function for the discrete witness complex. -/
def witnessBaseScalar : Lp ℝ 2 (Measure.count : Measure Unit) :=
  (MemLp.of_discrete (f := fun _ : Unit ↦ (1 : ℝ))).toLp _

/-- Unit constant `L²` planar vector field for the discrete witness complex. -/
def witnessBaseVec : Lp (EuclideanSpace ℝ (Fin 2)) 2 (Measure.count : Measure Unit) :=
  (MemLp.of_discrete (f := fun _ : Unit ↦ EuclideanSpace.single 0 (1 : ℝ))).toLp _

/-- Conforming `V₀` subspace on `(Unit, Measure.count)`. -/
abbrev witnessV₀ : Submodule ℝ (Lp ℝ 2 (Measure.count : Measure Unit)) :=
  Submodule.span ℝ ({witnessBaseScalar} : Set (Lp ℝ 2 (Measure.count : Measure Unit)))

/-- Conforming `V₁` subspace on `(Unit, Measure.count)`. -/
abbrev witnessV₁ : Submodule ℝ (Lp (EuclideanSpace ℝ (Fin 2)) 2 (Measure.count : Measure Unit)) :=
  Submodule.span ℝ
    ({witnessBaseVec} : Set (Lp (EuclideanSpace ℝ (Fin 2)) 2 (Measure.count : Measure Unit)))

/-- Conforming `V₂` subspace on `(Unit, Measure.count)`. -/
abbrev witnessV₂ : Submodule ℝ (Lp ℝ 2 (Measure.count : Measure Unit)) :=
  Submodule.span ℝ ({witnessBaseScalar} : Set (Lp ℝ 2 (Measure.count : Measure Unit)))

/-- Zero continuous perpendicular curl operator on the discrete witness space. -/
@[expose] def witnessZeroCurl : Lp ℝ 2 (Measure.count : Measure Unit) →L[ℝ]
    Lp (EuclideanSpace ℝ (Fin 2)) 2 (Measure.count : Measure Unit) := 0

/-- Zero continuous divergence operator on the discrete witness space. -/
@[expose] def witnessZeroDiv :
    Lp (EuclideanSpace ℝ (Fin 2)) 2 (Measure.count : Measure Unit) →L[ℝ]
      Lp ℝ 2 (Measure.count : Measure Unit) := 0

/-- Concrete nontrivial conforming discrete de Rham complex on `(Unit, Measure.count)`. -/
@[expose] def compatibleComplex2DWitness :
    CompatibleComplex2D (Measure.count : Measure Unit) where
  V₀ := witnessV₀
  V₁ := witnessV₁
  V₂ := witnessV₂
  finiteDim_V₀ := inferInstance
  finiteDim_V₁ := inferInstance
  finiteDim_V₂ := inferInstance
  memLp_top_V₀ _ _ := MemLp.of_discrete
  memLp_top_V₁ _ _ := MemLp.of_discrete
  memLp_top_V₂ _ _ := MemLp.of_discrete
  curlPerp := PaperLib.FiniteElement.HilbertComplex.toClosedLinearPMap witnessZeroCurl
  div2D := PaperLib.FiniteElement.HilbertComplex.toClosedLinearPMap witnessZeroDiv
  isCochainPair :=
    ⟨PaperLib.FiniteElement.HilbertComplex.isClosed_toClosedLinearPMap witnessZeroCurl,
      PaperLib.FiniteElement.HilbertComplex.dense_toClosedLinearPMap_domain witnessZeroCurl,
      PaperLib.FiniteElement.HilbertComplex.isClosed_toClosedLinearPMap witnessZeroDiv,
      PaperLib.FiniteElement.HilbertComplex.dense_toClosedLinearPMap_domain witnessZeroDiv, by
        intro y hy
        obtain ⟨x, rfl⟩ := PaperLib.LinearPMap.mem_range.mp hy
        exact LinearPMap.mem_ker_iff.mpr ⟨⟨0, trivial⟩, rfl, rfl⟩⟩
  isDiscreteSubcomplex :=
    { fst :=
        { isClosed_dom := Submodule.isClosed_of_finiteDimensional _
          isClosed_cod := Submodule.isClosed_of_finiteDimensional _
          le_domain := le_top
          apply_mem := fun _ _ ↦ Submodule.zero_mem witnessV₁ }
      snd :=
        { isClosed_dom := Submodule.isClosed_of_finiteDimensional _
          isClosed_cod := Submodule.isClosed_of_finiteDimensional _
          le_domain := le_top
          apply_mem := fun _ _ ↦ Submodule.zero_mem witnessV₂ } }

/-- Witness element in `compatibleComplex2DWitness.V₂` with constant value `c`. -/
def witnessScalarElem (c : ℝ) : compatibleComplex2DWitness.V₂ :=
  ⟨c • witnessBaseScalar,
    (Submodule.smul_mem witnessV₂ c (Submodule.subset_span (Set.mem_singleton _)) :
      c • witnessBaseScalar ∈ witnessV₂)⟩

/-- Witness element in `compatibleComplex2DWitness.V₀` with constant value `c`. -/
def witnessV0Elem (c : ℝ) : compatibleComplex2DWitness.V₀ :=
  ⟨c • witnessBaseScalar,
    (Submodule.smul_mem witnessV₀ c (Submodule.subset_span (Set.mem_singleton _)) :
      c • witnessBaseScalar ∈ witnessV₀)⟩

/-- Witness element in `compatibleComplex2DWitness.V₁` with constant value `(c, 0)`. -/
def witnessV1Elem (c : ℝ) : compatibleComplex2DWitness.V₁ :=
  ⟨c • witnessBaseVec,
    (Submodule.smul_mem witnessV₁ c (Submodule.subset_span (Set.mem_singleton _)) :
      c • witnessBaseVec ∈ witnessV₁)⟩

private lemma witnessV0_eq_smul (ψ : compatibleComplex2DWitness.V₀) :
    ∃ c : ℝ, ψ = witnessV0Elem c := by
  have hmem : (ψ : Lp ℝ 2 Measure.count) ∈ witnessV₀ := ψ.2
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  exact ⟨c, Subtype.ext hc.symm⟩

private lemma witnessV1_eq_smul (v : compatibleComplex2DWitness.V₁) :
    ∃ c : ℝ, v = witnessV1Elem c := by
  have hmem : (v : Lp (EuclideanSpace ℝ (Fin 2)) 2 Measure.count) ∈ witnessV₁ := v.2
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  exact ⟨c, Subtype.ext hc.symm⟩

private lemma witnessV2_eq_smul (φ : compatibleComplex2DWitness.V₂) :
    ∃ c : ℝ, φ = witnessScalarElem c := by
  have hmem : (φ : Lp ℝ 2 Measure.count) ∈ witnessV₂ := φ.2
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  exact ⟨c, Subtype.ext hc.symm⟩

private lemma integral_unit_count (f : Unit → ℝ) :
    ∫ x : Unit, f x ∂Measure.count = f () := by
  rw [integral_unique]
  simp

private lemma witnessScalarElem_ae (c : ℝ) :
    ((witnessScalarElem c : compatibleComplex2DWitness.V₂) :
      Lp ℝ 2 Measure.count) =ᵐ[Measure.count] fun _ : Unit ↦ c := by
  have h1 : (witnessBaseScalar : Unit → ℝ) =ᵐ[Measure.count] fun _ : Unit ↦ (1 : ℝ) :=
    MemLp.coeFn_toLp _
  filter_upwards [Lp.coeFn_smul c witnessBaseScalar, h1] with x hx1 hx2
  change (c • witnessBaseScalar : Lp ℝ 2 Measure.count) x = c
  rw [hx1, Pi.smul_apply, hx2, smul_eq_mul, mul_one]

private lemma witnessV0Elem_ae (c : ℝ) :
    ((witnessV0Elem c : compatibleComplex2DWitness.V₀) :
      Lp ℝ 2 Measure.count) =ᵐ[Measure.count] fun _ : Unit ↦ c :=
  witnessScalarElem_ae c

private lemma witnessV1Elem_ae (c : ℝ) :
    ((witnessV1Elem c : compatibleComplex2DWitness.V₁) :
      Lp (EuclideanSpace ℝ (Fin 2)) 2 Measure.count) =ᵐ[Measure.count]
      fun _ : Unit ↦ c • EuclideanSpace.single 0 (1 : ℝ) := by
  have h1 : (witnessBaseVec : Unit → EuclideanSpace ℝ (Fin 2)) =ᵐ[Measure.count]
      fun _ : Unit ↦ EuclideanSpace.single 0 (1 : ℝ) :=
    MemLp.coeFn_toLp _
  filter_upwards [Lp.coeFn_smul c witnessBaseVec, h1] with x hx1 hx2
  change (c • witnessBaseVec : Lp (EuclideanSpace ℝ (Fin 2)) 2 Measure.count) x = _
  rw [hx1, Pi.smul_apply, hx2]

private lemma witness_tswM₀ (a b : ℝ) :
    compatibleComplex2DWitness.tswM₀ (witnessV0Elem a) (witnessV0Elem b) = a * b := by
  rw [CompatibleComplex2D.tswM₀_apply_apply, Submodule.coe_inner, MeasureTheory.L2.inner_def]
  have hcongr : ∫ x : Unit,
      ⟪((witnessV0Elem a : compatibleComplex2DWitness.V₀) : Lp ℝ 2 Measure.count) x,
        ((witnessV0Elem b : compatibleComplex2DWitness.V₀) : Lp ℝ 2 Measure.count) x⟫_ℝ
        ∂Measure.count =
      ∫ _ : Unit, a * b ∂Measure.count := by
    refine integral_congr_ae ?_
    filter_upwards [witnessV0Elem_ae a, witnessV0Elem_ae b] with x hxa hxb
    rw [hxa, hxb, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hcongr, integral_unit_count]

private lemma witness_tswM₀_star (a b c : ℝ) :
    compatibleComplex2DWitness.tswM₀_star
      (witnessV0Elem a) (witnessScalarElem b) (witnessV0Elem c) = b * a * c := by
  rw [CompatibleComplex2D.tswM₀_star_apply]
  have hcongr : ∫ x : Unit,
      (((witnessScalarElem b : compatibleComplex2DWitness.V₂) : Lp ℝ 2 Measure.count) x *
        ((witnessV0Elem a : compatibleComplex2DWitness.V₀) : Lp ℝ 2 Measure.count) x) *
        ((witnessV0Elem c : compatibleComplex2DWitness.V₀) : Lp ℝ 2 Measure.count) x
        ∂Measure.count =
      ∫ _ : Unit, b * a * c ∂Measure.count := by
    refine integral_congr_ae ?_
    filter_upwards [witnessScalarElem_ae b, witnessV0Elem_ae a, witnessV0Elem_ae c]
      with x hxb hxa hxc
    rw [hxb, hxa, hxc]
  rw [hcongr, integral_unit_count]

private lemma «witness_tswR₁ᵀ» (v : compatibleComplex2DWitness.V₁)
    (ψ : compatibleComplex2DWitness.V₀) :
    compatibleComplex2DWitness.«tswR₁ᵀ» v ψ = 0 := by
  rw [CompatibleComplex2D.«tswR₁ᵀ_apply_eq_tswR₁», CompatibleComplex2D.tswR₁_apply_apply]
  have hcurl : compatibleComplex2DWitness.curlPerpL ψ = 0 := by
    ext1
    rw [CompatibleComplex2D.curlPerpL, FiniteElement.discreteDiffL_coe_apply]
    rfl
  rw [hcurl, inner_zero_left]

private lemma witness_tswM₁ (a b : ℝ) :
    compatibleComplex2DWitness.tswM₁ (witnessV1Elem a) (witnessV1Elem b) = a * b := by
  rw [CompatibleComplex2D.tswM₁_apply_apply, Submodule.coe_inner, MeasureTheory.L2.inner_def]
  have hcongr : ∫ x : Unit,
      ⟪((witnessV1Elem a : compatibleComplex2DWitness.V₁) :
          Lp (EuclideanSpace ℝ (Fin 2)) 2 Measure.count) x,
        ((witnessV1Elem b : compatibleComplex2DWitness.V₁) :
          Lp (EuclideanSpace ℝ (Fin 2)) 2 Measure.count) x⟫_ℝ ∂Measure.count =
      ∫ _ : Unit, a * b ∂Measure.count := by
    refine integral_congr_ae ?_
    filter_upwards [witnessV1Elem_ae a, witnessV1Elem_ae b] with x hxa hxb
    rw [hxa, hxb, inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left]
    simp
  rw [hcongr, integral_unit_count]

private lemma witness_tswM₁_star (a b c : ℝ) :
    compatibleComplex2DWitness.tswM₁_star
      (witnessV1Elem a) (witnessScalarElem b) (witnessV1Elem c) = b * a * c := by
  rw [CompatibleComplex2D.tswM₁_star_apply]
  have hcongr : ∫ x : Unit,
      ⟪((witnessScalarElem b : compatibleComplex2DWitness.V₂) : Lp ℝ 2 Measure.count) x •
        ((witnessV1Elem a : compatibleComplex2DWitness.V₁) :
          Lp (EuclideanSpace ℝ (Fin 2)) 2 Measure.count) x,
        ((witnessV1Elem c : compatibleComplex2DWitness.V₁) :
          Lp (EuclideanSpace ℝ (Fin 2)) 2 Measure.count) x⟫_ℝ ∂Measure.count =
      ∫ _ : Unit, b * a * c ∂Measure.count := by
    refine integral_congr_ae ?_
    filter_upwards [witnessScalarElem_ae b, witnessV1Elem_ae a, witnessV1Elem_ae c]
      with x hxb hxa hxc
    rw [hxb, hxa, hxc, inner_smul_left, inner_smul_left, inner_smul_right,
      EuclideanSpace.inner_single_left]
    simp
    ring
  rw [hcongr, integral_unit_count]

private lemma witness_tswM₁_star_zero (φ : compatibleComplex2DWitness.V₂)
    (v : compatibleComplex2DWitness.V₁) :
    compatibleComplex2DWitness.tswM₁_star 0 φ v = 0 := by
  rw [CompatibleComplex2D.tswM₁_star_apply]
  refine (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)).trans
    (integral_zero Unit ℝ)
  simp

private lemma witness_tswM₂ (a b : ℝ) :
    compatibleComplex2DWitness.tswM₂ (witnessScalarElem a) (witnessScalarElem b) = a * b := by
  rw [CompatibleComplex2D.tswM₂_apply_apply, Submodule.coe_inner, MeasureTheory.L2.inner_def]
  have hcongr : ∫ x : Unit,
      ⟪((witnessScalarElem a : compatibleComplex2DWitness.V₂) : Lp ℝ 2 Measure.count) x,
        ((witnessScalarElem b : compatibleComplex2DWitness.V₂) : Lp ℝ 2 Measure.count) x⟫_ℝ
        ∂Measure.count =
      ∫ _ : Unit, a * b ∂Measure.count := by
    refine integral_congr_ae ?_
    filter_upwards [witnessScalarElem_ae a, witnessScalarElem_ae b] with x hxa hxb
    rw [hxa, hxb, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hcongr, integral_unit_count]

private lemma witness_tswM₂_star (a b c : ℝ) :
    compatibleComplex2DWitness.tswM₂_star
      (witnessScalarElem a) (witnessScalarElem b) (witnessScalarElem c) = a * b * c := by
  rw [CompatibleComplex2D.tswM₂_star_apply]
  have hcongr : ∫ x : Unit,
      (((witnessScalarElem a : compatibleComplex2DWitness.V₂) : Lp ℝ 2 Measure.count) x *
        ((witnessScalarElem b : compatibleComplex2DWitness.V₂) : Lp ℝ 2 Measure.count) x) *
        ((witnessScalarElem c : compatibleComplex2DWitness.V₂) : Lp ℝ 2 Measure.count) x
        ∂Measure.count =
      ∫ _ : Unit, a * b * c ∂Measure.count := by
    refine integral_congr_ae ?_
    filter_upwards [witnessScalarElem_ae a, witnessScalarElem_ae b, witnessScalarElem_ae c]
      with x hxa hxb hxc
    rw [hxa, hxb, hxc]
  rw [hcongr, integral_unit_count]

private lemma witness_tswK₂ (a b c : ℝ) :
    compatibleComplex2DWitness.tswK₂
      (witnessV1Elem a) (witnessV1Elem b) (witnessScalarElem c) = a * b * c := by
  rw [CompatibleComplex2D.tswK₂_apply]
  have hcongr : ∫ x : Unit,
      ⟪((witnessV1Elem a : compatibleComplex2DWitness.V₁) :
          Lp (EuclideanSpace ℝ (Fin 2)) 2 Measure.count) x,
        ((witnessV1Elem b : compatibleComplex2DWitness.V₁) :
          Lp (EuclideanSpace ℝ (Fin 2)) 2 Measure.count) x⟫_ℝ *
        ((witnessScalarElem c : compatibleComplex2DWitness.V₂) : Lp ℝ 2 Measure.count) x
        ∂Measure.count =
      ∫ _ : Unit, a * b * c ∂Measure.count := by
    refine integral_congr_ae ?_
    filter_upwards [witnessV1Elem_ae a, witnessV1Elem_ae b, witnessScalarElem_ae c]
      with x hxa hxb hxc
    rw [hxa, hxb, hxc, inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left]
    simp
  rw [hcongr, integral_unit_count]

private lemma «witness_tswD₂ᵀ» (φ : compatibleComplex2DWitness.V₂)
    (v : compatibleComplex2DWitness.V₁) :
    compatibleComplex2DWitness.«tswD₂ᵀ» φ v = 0 := by
  rw [CompatibleComplex2D.«tswD₂ᵀ_apply_eq_tswD₂», CompatibleComplex2D.tswD₂_apply_apply]
  have hdiv : compatibleComplex2DWitness.div2DL v = 0 := by
    ext1
    rw [CompatibleComplex2D.div2DL, FiniteElement.discreteDiffL_coe_apply]
    rfl
  rw [hdiv, inner_zero_left]

/-- Non-vacuity witness showing that `CompatibleComplex2D`, `TSWMixedDiagnostics`,
`TSWMixedTendencies`, and the discrete energy, mass, and vorticity identities are jointly
satisfiable with non-zero fields (`h = 2`, `b = 3`, `B = 6`, `u = (1, 0)`). -/
theorem tswMixedConservationWitness :
    let C := compatibleComplex2DWitness
    let diag : TSWMixedDiagnostics C :=
      { q := witnessV0Elem 2, F := witnessV1Elem 2,
        Φm := witnessScalarElem (13 / 2), Φf := witnessScalarElem (7 / 2),
        Tm := witnessScalarElem 2, Tf := witnessScalarElem 1,
        b' := witnessScalarElem 3, G := 0 }
    SatisfiesTSWMixedDiagnostics C (witnessV1Elem 1) (witnessScalarElem 2)
      (witnessScalarElem 3) (witnessScalarElem 6) (witnessV0Elem 4) diag ∧
      C.tswDiscreteMaterialEnergy (witnessV1Elem 1) (witnessScalarElem 2)
        (witnessScalarElem 3) = 7 ∧
      C.tswDiscreteFluxEnergy (witnessV1Elem 1) (witnessScalarElem 2)
        (witnessScalarElem 6) = 7 := by
  dsimp only
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · ext ψ
    obtain ⟨c, rfl⟩ := witnessV0_eq_smul ψ
    simp only [add_apply, neg_apply, witness_tswM₀_star, «witness_tswR₁ᵀ», witness_tswM₀]
    ring
  · ext v
    obtain ⟨c, rfl⟩ := witnessV1_eq_smul v
    simp only [witness_tswM₁, witness_tswM₁_star]
    ring
  · ext φ
    obtain ⟨c, rfl⟩ := witnessV2_eq_smul φ
    simp only [add_apply, smul_apply, smul_eq_mul,
      witness_tswM₂, witness_tswK₂, witness_tswM₂_star]
    ring
  · ext φ
    obtain ⟨c, rfl⟩ := witnessV2_eq_smul φ
    simp only [add_apply, smul_apply, smul_eq_mul, witness_tswM₂, witness_tswK₂]
    ring
  · ext φ
    obtain ⟨c, rfl⟩ := witnessV2_eq_smul φ
    simp only [smul_apply, smul_eq_mul, witness_tswM₂, witness_tswM₂_star]
    ring
  · ext φ
    obtain ⟨c, rfl⟩ := witnessV2_eq_smul φ
    simp only [smul_apply, smul_eq_mul, witness_tswM₂]
    ring
  · ext φ
    obtain ⟨c, rfl⟩ := witnessV2_eq_smul φ
    simp only [witness_tswM₂_star, witness_tswM₂]
    ring
  · ext v
    simp only [neg_apply, witness_tswM₁_star_zero, «witness_tswD₂ᵀ», neg_zero]
  · simp only [CompatibleComplex2D.tswDiscreteMaterialEnergy,
      witness_tswM₁_star, witness_tswM₂_star]
    norm_num
  · simp only [CompatibleComplex2D.tswDiscreteFluxEnergy,
      witness_tswM₁_star, ← CompatibleComplex2D.tswM₂_apply_apply, witness_tswM₂]
    norm_num

end NonVacuityWitness

end Papers.arxiv_2305_12343
