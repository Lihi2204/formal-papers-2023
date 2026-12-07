module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Eldred, François Gay-Balmaz,
   Sofiia Huraka, Vakhtang Putkaradze, "Lie-Poisson Neural Networks (LPNets): Data-Based
   Computing of Hamiltonian Systems with Symmetries", arXiv:2308.15349 (v1),
   https://arxiv.org/abs/2308.15349v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import TauCeti.Algebra.Lie.Coadjoint
public import TauCeti.Algebra.Lie.Orthogonal.CrossProduct
public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Basic
public import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
public import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialOrthogonal
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.MomentMap

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Coordinate-Free Coadjoint and Lie–Poisson Reduction of LPNets

Formalization of Appendix A of Eldred, Gay-Balmaz, Huraka, and Putkaradze, *Lie-Poisson Neural
Networks (LPNets): Data-Based Computing of Hamiltonian Systems with Symmetries*
(`arXiv:2308.15349v1`), under standard Lean axioms: left-invariant cotangent reduction via
`bodyMomentumMap` and `reducedHamiltonian`; intrinsic `(±)` Lie–Poisson brackets and symplectic
Poisson reduction (`poissonBracket_comp_bodyMomentumCLM`); the coadjoint curve-derivative identity
(`hasDerivAt_rightCoadjoint`), orbit preservation, and exponential flows for linear Hamiltonians
(`hasDerivAt_rightCoadjoint_mulInvariantExp_smul`); and explicit `SO(3)` / `SE(3)` coadjoint
formulas (`so3RightCoadjoint_inv_apply`, `se3RightCoadjoint_inv_apply`).

## Main declarations

- `bodyMomentumCLM`, `bodyMomentumMap`, `reducedHamiltonian`,
  `leftInvariant_eq_reducedHamiltonian_comp`.
- `infCoadjoint`, `dualFunctionalDeriv`, `minusLiePoissonBracket`, `plusLiePoissonBracket`,
  `hasDerivAt_comp_of_hasDerivAt_infCoadjoint`, `poissonBracket_comp_bodyMomentumCLM`.
- `rightCoadjoint`, `rightCoadjointOrbit`, `leftMaurerCartan`, `linearDualHamiltonian`,
  `hasDerivAt_rightCoadjoint`, `rightCoadjoint_solves_liePoisson_and_mem_orbit`,
  `hasDerivAt_rightCoadjoint_mulInvariantExp_smul`.
- `so3MatrixAdjoint`, `so3RightCoadjoint`, `so3RightCoadjoint_inv_apply`, `SpecialEuclideanThree`,
  `se3Adjoint`, `se3DualEquiv`, `se3RightCoadjoint`, `se3RightCoadjoint_inv_apply`.

## Source correspondence

- `Main_Elsarticle.tex` (`arXiv:2308.15349v1`, lines 1609–1662):
  Appendix A, Eq. (78) (`Main_Elsarticle.tex:1620`), Eq. (79) (`Main_Elsarticle.tex:1624`), and
  Eq. (80) (`Main_Elsarticle.tex:1647`).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_15349

open Asymptotics Bundle Filter Function Manifold Matrix Module TauCeti VectorField
open scoped ContDiff Manifold Matrix Topology

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### Left-Invariant Cotangent Hamiltonians and Body-Momentum Reduction -/

section BodyMomentum
variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- Continuous-dual body-momentum map `π(g, p) = g⁻¹ p ∈ StrongDual ℝ 𝔤` on `T*G`. -/
def bodyMomentumCLM (z : CotangentBundle I G) : StrongDual ℝ (GroupLieAlgebra I G) :=
  z.2.comp (mfderiv I I (z.proj * ·) (1 : G))
@[simp] theorem bodyMomentumCLM_apply (z : CotangentBundle I G) (ξ : GroupLieAlgebra I G) :
    bodyMomentumCLM z ξ = z.2 (mfderiv I I (z.proj * ·) (1 : G) ξ) := (rfl)
/-- `bodyMomentumCLM z` pairs `ξ` with `z.2` evaluated on `mulInvariantVectorField ξ z.proj`. -/
theorem bodyMomentumCLM_eq_mulInvariantVectorField (z : CotangentBundle I G)
    (ξ : GroupLieAlgebra I G) : bodyMomentumCLM z ξ = z.2 (mulInvariantVectorField ξ z.proj) :=
  (rfl)

/-- Algebraic-dual body-momentum left-trivialization map `π(g, p) = g⁻¹ p ∈ Module.Dual ℝ 𝔤`. -/
def bodyMomentumMap (z : CotangentBundle I G) : Module.Dual ℝ (GroupLieAlgebra I G) :=
  (bodyMomentumCLM z).toLinearMap
@[simp] theorem bodyMomentumMap_apply (z : CotangentBundle I G) (ξ : GroupLieAlgebra I G) :
    bodyMomentumMap z ξ = z.2 (mfderiv I I (z.proj * ·) (1 : G) ξ) := (rfl)
@[simp] theorem coe_bodyMomentumCLM (z : CotangentBundle I G) :
    (bodyMomentumCLM z : Module.Dual ℝ (GroupLieAlgebra I G)) = bodyMomentumMap z := (rfl)

/-- Embedding of `StrongDual ℝ 𝔤` as the identity cotangent fiber `T*_1 G ⊆ T*G`. -/
def identityCotangent (μ : StrongDual ℝ (GroupLieAlgebra I G)) : CotangentBundle I G :=
  TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun x : G ↦ TangentSpace I x →L[ℝ] ℝ) (1 : G) μ
@[simp] theorem identityCotangent_proj (μ : StrongDual ℝ (GroupLieAlgebra I G)) :
    (identityCotangent μ).proj = (1 : G) := (rfl)
@[simp] theorem identityCotangent_snd (μ : StrongDual ℝ (GroupLieAlgebra I G)) :
    (identityCotangent μ).2 = μ := (rfl)
@[simp] theorem bodyMomentumCLM_identityCotangent (μ : StrongDual ℝ (GroupLieAlgebra I G)) :
    bodyMomentumCLM (identityCotangent μ) = μ :=
  ContinuousLinearMap.ext fun ξ ↦ congrArg μ (mulInvariantVectorField_one ξ)
private theorem identityCotangent_bodyMomentumCLM_of_proj_eq_one {w : CotangentBundle I G}
    (hw : w.proj = 1) : identityCotangent (bodyMomentumCLM w) = w := by
  obtain ⟨x, p⟩ := w; obtain rfl : x = 1 := hw
  exact congrArg identityCotangent (bodyMomentumCLM_identityCotangent p)

section ReducedDef
variable [FiniteDimensional ℝ E]
private local instance instFiniteDimensionalGroupLieAlgebraDef :
    FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)

/-- Reduced Hamiltonian `h : Module.Dual ℝ 𝔤 → ℝ` restricting `F : T*G → ℝ` to `T*_1 G`. -/
def reducedHamiltonian (F : CotangentBundle I G → ℝ)
    (μ : Module.Dual ℝ (GroupLieAlgebra I G)) : ℝ := F (identityCotangent μ.toContinuousLinearMap)
/-- Explicit `TotalSpace.mk'` unfolding of `reducedHamiltonian`. -/
theorem reducedHamiltonian_def (F : CotangentBundle I G → ℝ)
    (μ : Module.Dual ℝ (GroupLieAlgebra I G)) : reducedHamiltonian F μ =
      F (TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun x : G ↦ TangentSpace I x →L[ℝ] ℝ) (1 : G)
        μ.toContinuousLinearMap) := (rfl)
/-- Surjectivity of `bodyMomentumMap` onto `Module.Dual ℝ (GroupLieAlgebra I G)`. -/
theorem bodyMomentumMap_surjective : Surjective (bodyMomentumMap (I := I) (G := G)) := fun μ ↦
  ⟨identityCotangent μ.toContinuousLinearMap, by
    rw [← coe_bodyMomentumCLM, bodyMomentumCLM_identityCotangent,
      LinearMap.coe_toContinuousLinearMap]⟩
private theorem clm_eq_sum_finBasis (ν : E →L[ℝ] ℝ) :
    ν = ∑ i, ν (Module.finBasis ℝ E i) • ((Module.finBasis ℝ E).coord i).toContinuousLinearMap := by
  let b := Module.finBasis ℝ E; ext v; rw [FunLike.coe_sum, Finset.sum_apply]
  conv_lhs => rw [← b.sum_repr v, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm,
    LinearMap.coe_toContinuousLinearMap', b.coord_apply]
end ReducedDef

section SmoothGroup
variable [LieGroup I ∞ G]

@[simp] theorem bodyMomentumCLM_smul (h : G) (z : CotangentBundle I G) :
    bodyMomentumCLM (h • z) = bodyMomentumCLM z := by
  ext ξ; exact (congrArg (fun x : G ↦ (h • z).2 (mulInvariantVectorField ξ x))
    (CotangentBundle.proj_smul h z)).trans
    ((congrArg (h • z).2 (mfderiv_mul_left_mulInvariantVectorField h z.proj ξ).symm).trans
      (CotangentBundle.smul_snd_apply_mfderiv h z (mulInvariantVectorField ξ z.proj)))
@[simp] theorem bodyMomentumMap_smul (h : G) (z : CotangentBundle I G) :
    bodyMomentumMap (h • z) = bodyMomentumMap z :=
  congrArg ContinuousLinearMap.toLinearMap (bodyMomentumCLM_smul h z)
/-- Left-translating `identityCotangent (bodyMomentumCLM z)` by `z.proj` recovers `z`. -/
theorem proj_smul_identityCotangent_bodyMomentumCLM (z : CotangentBundle I G) :
    z.proj • identityCotangent (bodyMomentumCLM z) = z := by
  rw [← bodyMomentumCLM_smul z.proj⁻¹ z, identityCotangent_bodyMomentumCLM_of_proj_eq_one
    ((CotangentBundle.proj_smul z.proj⁻¹ z).trans (inv_mul_cancel z.proj)), smul_inv_smul]

/-- Every left-invariant Hamiltonian `F (h • z) = F z` on `T*G` factors uniquely through
`bodyMomentumMap` via `reducedHamiltonian F`. -/
theorem leftInvariant_eq_reducedHamiltonian_comp [FiniteDimensional ℝ E]
    {F : CotangentBundle I G → ℝ} (hF : ∀ (h : G) (z : CotangentBundle I G), F (h • z) = F z) :
    (∀ z : CotangentBundle I G, F z = reducedHamiltonian F (bodyMomentumMap z)) ∧
      ∀ h' : Module.Dual ℝ (GroupLieAlgebra I G) → ℝ,
        (∀ z : CotangentBundle I G, F z = h' (bodyMomentumMap z)) → h' = reducedHamiltonian F := by
  let _ : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  have hfac (z : CotangentBundle I G) : F z = reducedHamiltonian F (bodyMomentumMap z) := by
    conv_lhs => rw [← proj_smul_identityCotangent_bodyMomentumCLM z, hF]
    exact congrArg (F ∘ identityCotangent) (ContinuousLinearMap.ext fun _ ↦ rfl)
  refine ⟨hfac, fun h' hh' ↦ funext fun μ ↦ ?_⟩
  obtain ⟨z, rfl⟩ := bodyMomentumMap_surjective (I := I) (G := G) μ
  exact (hh' z).symm.trans (hfac z)

/-- Each scalar component `z ↦ bodyMomentumCLM z ξ` on `T*G` is smooth. -/
theorem contMDiff_bodyMomentumCLM_apply (ξ : GroupLieAlgebra I G) :
    ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) ∞
      fun z : CotangentBundle I G ↦ bodyMomentumCLM z ξ := by
  have hV : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I.tangent ∞
      (fun z : CotangentBundle I G ↦ TotalSpace.mk' E z.proj (mulInvariantVectorField ξ z.proj)) :=
    (contMDiff_mulInvariantVectorField_infty ξ).comp (contMDiff_proj _)
  have h := ContMDiff.clm_bundle_apply (E₂ := Trivial G ℝ) contMDiff_id hV
  refine fun z ↦ (contMDiffAt_totalSpace_iff.1 (h z)).2.congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ ?_); simp only [Trivial.eq_trivialization _ ℝ]; rfl

private theorem mvfderiv_bodyMomentumCLM_apply_inr (μ : StrongDual ℝ (GroupLieAlgebra I G))
    (δp : E →L[ℝ] ℝ) (ξ : GroupLieAlgebra I G) :
    mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (fun z : CotangentBundle I G ↦ bodyMomentumCLM z ξ)
      (identityCotangent μ) ((0 : E), δp) = δp ξ := by
  let J := I.prod 𝓘(ℝ, E →L[ℝ] ℝ); set z₀ : CotangentBundle I G := identityCotangent μ
  let fib : (E →L[ℝ] ℝ) → CotangentBundle I G :=
    TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun x : G ↦ TangentSpace I x →L[ℝ] ℝ) (1 : G)
  have hfib : HasMFDerivAt 𝓘(ℝ, E →L[ℝ] ℝ) J fib (show E →L[ℝ] ℝ from μ)
      ((ContinuousLinearMap.inr ℝ E (E →L[ℝ] ℝ)).comp (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ))) :=
    CotangentBundle.hasMFDerivAt_mk (1 : G) (hasMFDerivAt_id _)
  have hπ : HasMFDerivAt J 𝓘(ℝ) (fun z : CotangentBundle I G ↦ bodyMomentumCLM z ξ) z₀
      (mvfderiv J (fun z ↦ bodyMomentumCLM z ξ) z₀) :=
    ((contMDiff_bodyMomentumCLM_apply ξ z₀).mdifferentiableAt (by simp)).hasMFDerivAt
  have hF : HasFDerivAt ((fun z : CotangentBundle I G ↦ bodyMomentumCLM z ξ) ∘ fib)
      ((mvfderiv J (fun z ↦ bodyMomentumCLM z ξ) z₀).comp
        ((ContinuousLinearMap.inr ℝ E (E →L[ℝ] ℝ)).comp (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ))))
      (show E →L[ℝ] ℝ from μ) := (hπ.comp (show E →L[ℝ] ℝ from μ) hfib).hasFDerivAt
  have hlin : ((fun z : CotangentBundle I G ↦ bodyMomentumCLM z ξ) ∘ fib) =
      ContinuousLinearMap.apply ℝ ℝ (show E from ξ) := funext fun c ↦
    DFunLike.congr_fun (bodyMomentumCLM_identityCotangent (I := I) (G := G)
      (c : StrongDual ℝ (GroupLieAlgebra I G))) ξ
  rw [hlin] at hF; exact DFunLike.congr_fun
    (hF.unique (ContinuousLinearMap.apply ℝ ℝ (show E from ξ)).hasFDerivAt) δp
end SmoothGroup
end BodyMomentum

/-! ### Intrinsic `(±)` Lie–Poisson Brackets, `ad*`, and Observable Evolution -/

section LiePoisson
section LinearTest
variable {L : Type*} [AddCommGroup L] [Module ℝ L] [TopologicalSpace L]
/-- Linear test Hamiltonian `h_α(μ) = μ α` on `StrongDual ℝ L` associated to `α ∈ L`. -/
def linearDualHamiltonian (α : L) (μ : StrongDual ℝ L) : ℝ := μ α
@[simp] theorem linearDualHamiltonian_apply (α : L) (μ : StrongDual ℝ L) :
    linearDualHamiltonian α μ = μ α := (rfl)

private theorem hasDerivAt_comp_strongDual {f : StrongDual ℝ L → ℝ} {μ : ℝ → StrongDual ℝ L}
    {v : StrongDual ℝ L} {t : ℝ} (hf : DifferentiableAt ℝ f (μ t)) (hμ : HasDerivAt μ v t) :
    HasDerivAt (f ∘ μ) (fderiv ℝ f (μ t) v) t := by
  have hg := hf.hasFDerivAt; have hm := hμ.hasFDerivAt
  set g' := fderiv ℝ f (μ t); set f' := ContinuousLinearMap.toSpanSingleton ℝ v
  have hcomp : HasFDerivAt (f ∘ μ) (g'.comp f') t := HasFDerivAtFilter.of_isLittleOTVS <| by
    have hsplit : (fun p : ℝ × ℝ ↦ (f ∘ μ) p.1 - (f ∘ μ) p.2 - (g'.comp f') (p.1 - p.2)) =
        fun p ↦ (f (μ p.1) - f (μ p.2) - g' (μ p.1 - μ p.2)) +
          g' (μ p.1 - μ p.2 - f' (p.1 - p.2)) := by ext; simp
    rw [hsplit]; exact (((HasFDerivAtFilter.isLittleOTVS hg).comp_tendsto
      (hm.continuousAt.tendsto.prodMap (tendsto_pure_pure μ t))).trans_isBigOTVS
      (HasFDerivAtFilter.isBigOTVS_sub hm)).add
      (g'.isBigOTVS_comp.trans_isLittleOTVS (HasFDerivAtFilter.isLittleOTVS hm))
  simpa [g', f'] using hcomp.hasDerivAt
end LinearTest

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L] [FiniteDimensional ℝ L]

/-- Infinitesimal coadjoint operator `ad*_ξ : StrongDual ℝ L →L[ℝ] StrongDual ℝ L`. -/
def infCoadjoint (ξ : L) : StrongDual ℝ L →L[ℝ] StrongDual ℝ L := LinearMap.toContinuousLinearMap
  { toFun := fun μ ↦ LinearMap.toContinuousLinearMap (μ.toLinearMap.comp (LieAlgebra.ad ℝ L ξ))
    map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp
    map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp }
@[simp] theorem infCoadjoint_apply (ξ : L) (μ : StrongDual ℝ L) (η : L) :
    infCoadjoint ξ μ η = μ ⁅ξ, η⁆ := (rfl)
@[simp] theorem coe_infCoadjoint (ξ : L) (μ : StrongDual ℝ L) :
    (infCoadjoint ξ μ : Module.Dual ℝ L) = -⁅ξ, (μ : Module.Dual ℝ L)⁆ := by
  ext η; simp [Module.Dual.lie_apply]

/-- Reflexive linear isomorphism `L ≃ₗ[ℝ] StrongDual ℝ (StrongDual ℝ L)`. -/
def evalStrongDualEquiv : L ≃ₗ[ℝ] StrongDual ℝ (StrongDual ℝ L) := (Module.evalEquiv ℝ L).trans <|
  (LinearMap.toContinuousLinearMap : Module.Dual ℝ L ≃ₗ[ℝ] StrongDual ℝ L).symm.dualMap.trans
    LinearMap.toContinuousLinearMap
@[simp] theorem evalStrongDualEquiv_apply (ξ : L) (α : StrongDual ℝ L) :
    evalStrongDualEquiv ξ α = α ξ := (rfl)

/-- Functional derivative `∂f/∂μ ∈ L` of `f : StrongDual ℝ L → ℝ` at `μ`. -/
def dualFunctionalDeriv (f : StrongDual ℝ L → ℝ) (μ : StrongDual ℝ L) : L :=
  evalStrongDualEquiv.symm (fderiv ℝ f μ)
@[simp] theorem apply_dualFunctionalDeriv (f : StrongDual ℝ L → ℝ) (μ α : StrongDual ℝ L) :
    α (dualFunctionalDeriv f μ) = fderiv ℝ f μ α := by
  rw [← evalStrongDualEquiv_apply, dualFunctionalDeriv, LinearEquiv.apply_symm_apply]
/-- Characterization of `dualFunctionalDeriv f μ` by its pairing with all `α : StrongDual ℝ L`. -/
theorem dualFunctionalDeriv_eq_iff {f : StrongDual ℝ L → ℝ} {μ : StrongDual ℝ L} {ξ : L} :
    dualFunctionalDeriv f μ = ξ ↔ ∀ α : StrongDual ℝ L, α ξ = fderiv ℝ f μ α := by
  refine ⟨fun h α ↦ h ▸ apply_dualFunctionalDeriv f μ α, fun h ↦ evalStrongDualEquiv.injective ?_⟩
  ext α; rw [dualFunctionalDeriv, LinearEquiv.apply_symm_apply, evalStrongDualEquiv_apply, h α]

/-- Intrinsic `(-)` Lie–Poisson bracket `{f, h}_-(μ) = -μ ⁅∂f/∂μ, ∂h/∂μ⁆`. -/
def minusLiePoissonBracket (f h : StrongDual ℝ L → ℝ) (μ : StrongDual ℝ L) : ℝ :=
  -μ ⁅dualFunctionalDeriv f μ, dualFunctionalDeriv h μ⁆
@[simp] theorem minusLiePoissonBracket_apply (f h : StrongDual ℝ L → ℝ) (μ : StrongDual ℝ L) :
    minusLiePoissonBracket f h μ = -μ ⁅dualFunctionalDeriv f μ, dualFunctionalDeriv h μ⁆ := (rfl)
/-- Intrinsic `(+)` Lie–Poisson bracket `{f, h}_+(μ) = μ ⁅∂f/∂μ, ∂h/∂μ⁆`. -/
def plusLiePoissonBracket (f h : StrongDual ℝ L → ℝ) (μ : StrongDual ℝ L) : ℝ :=
  μ ⁅dualFunctionalDeriv f μ, dualFunctionalDeriv h μ⁆
@[simp] theorem plusLiePoissonBracket_apply (f h : StrongDual ℝ L → ℝ) (μ : StrongDual ℝ L) :
    plusLiePoissonBracket f h μ = μ ⁅dualFunctionalDeriv f μ, dualFunctionalDeriv h μ⁆ := (rfl)
/-- The `(-)` and `(+)` intrinsic Lie–Poisson brackets are negatives of one another. -/
theorem minusLiePoissonBracket_eq_neg_plusLiePoissonBracket (f h : StrongDual ℝ L → ℝ)
    (μ : StrongDual ℝ L) : minusLiePoissonBracket f h μ = -plusLiePoissonBracket f h μ := (rfl)

/-- Along any curve solving `μ'(t) = ad*_{∂h/∂μ(μ t)} (μ t)`, every differentiable observable `f`
evolves by `(f ∘ μ)'(t) = minusLiePoissonBracket f h (μ t)`. -/
theorem hasDerivAt_comp_of_hasDerivAt_infCoadjoint {f h : StrongDual ℝ L → ℝ}
    {μ : ℝ → StrongDual ℝ L} {t : ℝ}
    (hμ : HasDerivAt μ (infCoadjoint (dualFunctionalDeriv h (μ t)) (μ t)) t)
    (hf : DifferentiableAt ℝ f (μ t)) :
    HasDerivAt (f ∘ μ) (minusLiePoissonBracket f h (μ t)) t := by
  refine (hasDerivAt_comp_strongDual hf hμ).congr_deriv ?_
  rw [← apply_dualFunctionalDeriv, infCoadjoint_apply, ← lie_skew, map_neg,
    minusLiePoissonBracket_apply]

/-- Along any curve solving `μ'(t) = -ad*_{∂h/∂μ(μ t)} (μ t)`, every differentiable observable `f`
evolves by `(f ∘ μ)'(t) = plusLiePoissonBracket f h (μ t)`. -/
theorem hasDerivAt_comp_of_hasDerivAt_neg_infCoadjoint {f h : StrongDual ℝ L → ℝ}
    {μ : ℝ → StrongDual ℝ L} {t : ℝ}
    (hμ : HasDerivAt μ (-infCoadjoint (dualFunctionalDeriv h (μ t)) (μ t)) t)
    (hf : DifferentiableAt ℝ f (μ t)) :
    HasDerivAt (f ∘ μ) (plusLiePoissonBracket f h (μ t)) t := by
  refine (hasDerivAt_comp_strongDual hf hμ).congr_deriv ?_
  rw [map_neg, ← apply_dualFunctionalDeriv, infCoadjoint_apply, ← lie_skew, map_neg, neg_neg,
    plusLiePoissonBracket_apply]

@[simp] theorem dualFunctionalDeriv_linearDualHamiltonian (α : L) (μ : StrongDual ℝ L) :
    dualFunctionalDeriv (linearDualHamiltonian α) μ = α := by
  let _ : IsNormableSpace ℝ L := isNormableSpace_of_finiteDimensional
  let ev : StrongDual ℝ L →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ α
  have hev : linearDualHamiltonian α = ev := rfl
  rw [dualFunctionalDeriv_eq_iff]; intro β; rw [hev, ev.fderiv]; rfl
end LiePoisson

/-! ### Cotangent-to-Lie–Poisson Bracket Reduction -/

section PoissonReduction
variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G]
  [Group G] [LieGroup I ∞ G]
private local instance instFiniteDimensionalGroupLieAlgebraPR :
    FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)

private theorem contMDiff_bodyMomentumCLM_model :
    ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, E →L[ℝ] ℝ) ∞
      (fun z : CotangentBundle I G ↦ (show E →L[ℝ] ℝ from bodyMomentumCLM z)) := by
  let b := Module.finBasis ℝ E
  have hexp : (fun z : CotangentBundle I G ↦ (show E →L[ℝ] ℝ from bodyMomentumCLM z)) = fun z ↦
      ∑ i, bodyMomentumCLM z (b i : GroupLieAlgebra I G) • (b.coord i).toContinuousLinearMap :=
    funext fun z ↦ clm_eq_sum_finBasis (show E →L[ℝ] ℝ from bodyMomentumCLM z)
  rw [hexp]; exact ContMDiff.sum fun i _ ↦ (contMDiff_bodyMomentumCLM_apply (b i)).smul
    contMDiff_const

private theorem poissonBracket_bodyMomentumCLM_linear_identityCotangent
    (μ : StrongDual ℝ (GroupLieAlgebra I G)) (ξ η : GroupLieAlgebra I G) :
    (CotangentBundle.symplecticForm I G).poissonBracket
      (fun z ↦ bodyMomentumCLM z ξ) (fun z ↦ bodyMomentumCLM z η) (identityCotangent μ) =
      -μ ⁅ξ, η⁆ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace (E × (E →L[ℝ] ℝ)) := inferInstance
  let J := I.prod 𝓘(ℝ, E →L[ℝ] ℝ); set z₀ : CotangentBundle I G := identityCotangent μ
  let σ := CotangentBundle.symplecticForm I G
  have hσ : σ.IsNondegenerate := (CotangentBundle.isSymplectic_symplecticForm).isNondegenerate
  let V (w : GroupLieAlgebra I G) := fundamentalVectorField J (M := CotangentBundle I G) w
  have horb : MDifferentiableAt I J (fun g : G ↦ g • z₀) 1 :=
    (ContMDiffSMul.contMDiff_smul_const (I := I) (I' := J) (n := ∞) z₀).mdifferentiableAt (by simp)
  have horbD {φ : CotangentBundle I G → ℝ} (hφ : MDifferentiableAt J 𝓘(ℝ) φ z₀)
      (w : GroupLieAlgebra I G) :
      mvfderiv J φ z₀ (V w z₀) = mvfderiv I (φ ∘ fun g : G ↦ g • z₀) 1 w := by
    have hch := mvfderiv_comp_apply_of_eq (1 : G) hφ horb (one_smul G z₀) w
    rw [← fundamentalVectorField_apply (I := I) (I' := J) w z₀] at hch; exact hch.symm
  have hω (v w : TangentSpace J z₀) : SmoothBundleForm.eval₂ σ z₀ v w = w.2 v.1 - v.2 w.1 :=
    (CotangentBundle.eval₂_symplecticForm z₀ v w).trans
      (strongDualCotangentSymplecticForm_apply (v : E × (E →L[ℝ] ℝ)) (w : E × (E →L[ℝ] ℝ)))
  have hJ₀ : CotangentBundle.momentMap I G z₀ = μ.toLinearMap := LinearMap.ext fun w ↦ by
    rw [CotangentBundle.momentMap_apply, fundamentalVectorField_eq_mulRightInvariantVectorField]
    exact congrArg μ (mulRightInvariantVectorField_one w)
  have hderiv (u w : GroupLieAlgebra I G) :
      mvfderiv J (fun y ↦ (CotangentBundle.liouvilleForm I G).1 y ![V w y]) z₀ (V u z₀) =
        μ ⁅w, u⁆ := by
    rw [show (fun y ↦ (CotangentBundle.liouvilleForm I G).1 y ![V w y]) =
      fun y ↦ CotangentBundle.momentMap I G y w from
      funext (CotangentBundle.liouvilleForm_apply_fundamentalVectorField w),
      horbD (((CotangentBundle.contMDiff_momentMap_apply w) z₀).mdifferentiableAt (by simp)) u,
      show ((fun y ↦ CotangentBundle.momentMap I G y w) ∘ fun g : G ↦ g • z₀) =
        fun g : G ↦ Lie.coadjointRepresentation ℝ I G g μ.toLinearMap w from
        funext fun g ↦ by rw [Function.comp_apply, CotangentBundle.momentMap_smul, hJ₀]]
    exact Lie.mvfderiv_coadjointRepresentation_apply_one μ.toLinearMap w u
  have hVdiff (w : GroupLieAlgebra I G) :
      MDifferentiableAt J J.tangent (fun y ↦ (V w y : TangentBundle J (CotangentBundle I G))) z₀ :=
    ((contMDiff_fundamentalVectorField (I := I) (I' := J) (m := ∞) (n := ∞) (by simp) w)
      z₀).mdifferentiableAt (by simp)
  have hbr : mlieBracket J (V ξ) (V η) z₀ = -V ⁅ξ, η⁆ z₀ := by
    have hpt := congrFun ((InfinitesimalAction.fundamental I G J (CotangentBundle I G)).map_lie
      ξ η) z₀; simp only [InfinitesimalAction.fundamental_apply, Pi.neg_apply] at hpt
    exact neg_eq_iff_eq_neg.mp hpt.symm
  have hbr_eval : (CotangentBundle.liouvilleForm I G).1 z₀ ![mlieBracket J (V ξ) (V η) z₀] =
      -μ ⁅ξ, η⁆ := by
    rw [hbr, CotangentBundle.liouvilleForm_apply, Matrix.cons_val_zero, map_neg, map_neg,
      ← Matrix.cons_val_zero (x := V ⁅ξ, η⁆ z₀) (u := ![]), ← CotangentBundle.liouvilleForm_apply,
      CotangentBundle.liouvilleForm_apply_fundamentalVectorField, hJ₀]; rfl
  have hVeval : SmoothBundleForm.eval₂ σ z₀ (V ξ z₀) (V η z₀) = μ ⁅ξ, η⁆ := by
    rw [SmoothBundleForm.eval₂_apply,
      show σ.1 = -mextDeriv (CotangentBundle.liouvilleForm I G).1 from
        CotangentBundle.symplecticForm_eq_neg_mextDeriv,
      Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
      SmoothForm.mextDeriv_apply_one (hVdiff ξ) (hVdiff η),
      hderiv ξ η, hderiv η ξ, hbr_eval, ← lie_skew η ξ, map_neg]; ring
  have hVfst (u : GroupLieAlgebra I G) : (V u z₀).1 = u := by
    have hp := CotangentBundle.mfderiv_proj_fundamentalVectorField (IG := I) (G := G) u z₀
    rw [Bundle.mfderiv_proj] at hp
    exact hp.trans ((congrFun (fundamentalVectorField_eq_mulRightInvariantVectorField u) 1).trans
      (mulRightInvariantVectorField_one u))
  have hVinv (u w : GroupLieAlgebra I G) :
      mvfderiv J (fun z ↦ bodyMomentumCLM z u) z₀ (V w z₀) = 0 := by
    rw [horbD (((contMDiff_bodyMomentumCLM_apply u) z₀).mdifferentiableAt (by simp)) w,
      show ((fun z ↦ bodyMomentumCLM z u) ∘ fun g : G ↦ g • z₀) = fun _ : G ↦ μ u from
        funext fun g ↦ by rw [Function.comp_apply, bodyMomentumCLM_smul,
          bodyMomentumCLM_identityCotangent], mvfderiv_const, zero_apply]
  have hXfst (u : GroupLieAlgebra I G) :
      (σ.hamiltonianVectorField (fun z ↦ bodyMomentumCLM z u) z₀).1 = (show E from u) := by
    refine sub_eq_zero.mp (SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun δp ↦ ?_)
    rw [map_sub, sub_eq_zero]
    have heval := hσ.eval₂_hamiltonianVectorField (fun z ↦ bodyMomentumCLM z u) z₀
      (show TangentSpace J z₀ from ((0 : E), δp))
    rw [hω, map_zero, sub_zero, mvfderiv_bodyMomentumCLM_apply_inr] at heval; exact heval
  have hXsnd (u w : GroupLieAlgebra I G) :
      (σ.hamiltonianVectorField (fun z ↦ bodyMomentumCLM z u) z₀).2 (show E from w) =
        (V w z₀).2 (show E from u) := by
    have heval := hσ.eval₂_hamiltonianVectorField (fun z ↦ bodyMomentumCLM z u) z₀ (V w z₀)
    rw [hω, hXfst u, hVfst w, hVinv u w, sub_eq_zero] at heval; exact heval.symm
  rw [SmoothTwoForm.poissonBracket_def, hω, hXfst ξ, hXfst η, hXsnd η ξ, hXsnd ξ η]
  rw [hω, hVfst ξ, hVfst η] at hVeval; linarith

/-- **Cotangent-to-Lie–Poisson Bracket Reduction**: for differentiable `f, h : StrongDual ℝ 𝔤 → ℝ`,
the canonical symplectic Poisson bracket of `f ∘ bodyMomentumCLM` and `h ∘ bodyMomentumCLM` on `T*G`
equals `minusLiePoissonBracket f h ∘ bodyMomentumCLM`. -/
theorem poissonBracket_comp_bodyMomentumCLM
    {f h : StrongDual ℝ (GroupLieAlgebra I G) → ℝ} (z : CotangentBundle I G)
    (hf : DifferentiableAt ℝ f (bodyMomentumCLM z))
    (hh : DifferentiableAt ℝ h (bodyMomentumCLM z)) :
    (CotangentBundle.symplecticForm I G).poissonBracket
        (f ∘ bodyMomentumCLM) (h ∘ bodyMomentumCLM) z =
      minusLiePoissonBracket f h (bodyMomentumCLM z) := by
  let J := I.prod 𝓘(ℝ, E →L[ℝ] ℝ); let σ := CotangentBundle.symplecticForm I G
  have hσ : σ.IsNondegenerate := (CotangentBundle.isSymplectic_symplecticForm).isNondegenerate
  set μ := bodyMomentumCLM z; set z₀ : CotangentBundle I G := identityCotangent μ
  have hz₀ : z.proj • z₀ = z := proj_smul_identityCotangent_bodyMomentumCLM z
  have hμ₀ : bodyMomentumCLM z₀ = μ := bodyMomentumCLM_identityCotangent μ
  let ψ := Diffeomorph.constSmul J ∞ (M := CotangentBundle I G) z.proj
  have hΦsurj : Surjective (mfderiv J J (fun w ↦ z.proj • w) z₀) := by
    rw [← Diffeomorph.coe_constSmul z.proj (I := J) (n := ∞),
      ← ψ.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (ψ.mfderivToContinuousLinearEquiv (by simp) z₀).surjective
  let πE : CotangentBundle I G → (E →L[ℝ] ℝ) := fun w ↦ (show E →L[ℝ] ℝ from bodyMomentumCLM w)
  have hπdiff (w : CotangentBundle I G) : MDifferentiableAt J 𝓘(ℝ, E →L[ℝ] ℝ) πE w :=
    (contMDiff_bodyMomentumCLM_model w).mdifferentiableAt (by simp)
  let fE : (E →L[ℝ] ℝ) → ℝ := fun α ↦ f α; let hE : (E →L[ℝ] ℝ) → ℝ := fun α ↦ h α
  have hfE : DifferentiableAt ℝ fE (πE z) := hf; have hhE : DifferentiableAt ℝ hE (πE z) := hh
  have hfM : MDifferentiableAt J 𝓘(ℝ) (f ∘ bodyMomentumCLM) (z.proj • z₀) := by
    rw [hz₀]; exact hfE.mdifferentiableAt.comp z (hπdiff z)
  have hhM : MDifferentiableAt J 𝓘(ℝ) (h ∘ bodyMomentumCLM) (z.proj • z₀) := by
    rw [hz₀]; exact hhE.mdifferentiableAt.comp z (hπdiff z)
  have hpull := hσ.poissonBracket_comp hσ (contMDiff_const_smul z.proj)
    (CotangentBundle.mpullback_smul_symplecticForm z.proj) hΦsurj hfM hhM
  have hFinv (k : StrongDual ℝ (GroupLieAlgebra I G) → ℝ) :
      (k ∘ bodyMomentumCLM) ∘ (fun w ↦ z.proj • w) = k ∘ bodyMomentumCLM :=
    funext fun _ ↦ by simp [bodyMomentumCLM_smul]
  rw [hFinv f, hFinv h, hz₀] at hpull; rw [← hpull]
  have hmfd {k : StrongDual ℝ (GroupLieAlgebra I G) → ℝ} (hk : DifferentiableAt ℝ k μ) :
      mvfderiv J (k ∘ bodyMomentumCLM) z₀ =
        mvfderiv J (fun w ↦ bodyMomentumCLM w (dualFunctionalDeriv k μ)) z₀ := by
    ext v; let kE : (E →L[ℝ] ℝ) → ℝ := fun α ↦ k α
    have hkE : DifferentiableAt ℝ kE (πE z₀) := by
      change DifferentiableAt ℝ k (bodyMomentumCLM z₀); rwa [hμ₀]
    let ξk := dualFunctionalDeriv k μ
    let evk : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (show E from ξk)
    change mvfderiv J (kE ∘ πE) z₀ v = mvfderiv J (evk ∘ πE) z₀ v
    rw [mvfderiv_comp_apply_of_differentiableAt (φ := kE) (g := πE) hkE (hπdiff z₀) v,
      mvfderiv_comp_apply_of_differentiableAt (φ := evk) (g := πE) evk.differentiableAt
        (hπdiff z₀) v, evk.fderiv]
    have hfd : fderiv ℝ kE (πE z₀) = fderiv ℝ k μ := by
      change fderiv ℝ k (bodyMomentumCLM z₀) = fderiv ℝ k μ; rw [hμ₀]
    change fderiv ℝ kE (πE z₀) (mvfderiv J πE z₀ v) =
      (mvfderiv J πE z₀ v : StrongDual ℝ (GroupLieAlgebra I G)) ξk
    rw [hfd]; exact (apply_dualFunctionalDeriv k μ _).symm
  rw [SmoothTwoForm.poissonBracket_def, SmoothTwoForm.hamiltonianVectorField_def,
    SmoothTwoForm.hamiltonianVectorField_def, hmfd hf, hmfd hh,
    ← SmoothTwoForm.hamiltonianVectorField_def, ← SmoothTwoForm.hamiltonianVectorField_def,
    ← SmoothTwoForm.poissonBracket_def, poissonBracket_bodyMomentumCLM_linear_identityCotangent,
    minusLiePoissonBracket_apply]
end PoissonReduction

/-! ### Coadjoint Flow Formula, Orbit Preservation, and Linear Hamiltonians -/

section CoadjointFlow
variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- Left-trivialized curve velocity `g(t)⁻¹ ġ(t) ∈ GroupLieAlgebra I G` of a curve `g : ℝ → G`. -/
def leftMaurerCartan (g : ℝ → G) (t : ℝ) : GroupLieAlgebra I G :=
  mfderiv I I ((g t)⁻¹ * ·) (g t) (mfderiv 𝓘(ℝ, ℝ) I g t (1 : ℝ))
@[simp] theorem leftMaurerCartan_apply (g : ℝ → G) (t : ℝ) : leftMaurerCartan (I := I) g t =
    mfderiv I I ((g t)⁻¹ * ·) (g t) (mfderiv 𝓘(ℝ, ℝ) I g t (1 : ℝ)) := (rfl)

variable [LieGroup I ∞ G]

/-- Right-convention coadjoint action `Ad*_g μ = μ ∘ Ad_g` on `StrongDual ℝ 𝔤`. -/
def rightCoadjoint (g : G) (μ : StrongDual ℝ (GroupLieAlgebra I G)) :
    StrongDual ℝ (GroupLieAlgebra I G) := μ.comp (Lie.adjointContinuousLinearMap (I := I) g)
@[simp] theorem rightCoadjoint_apply (g : G) (μ : StrongDual ℝ (GroupLieAlgebra I G))
    (ξ : GroupLieAlgebra I G) :
    rightCoadjoint g μ ξ = μ (Lie.adjointContinuousLinearMap (I := I) g ξ) := (rfl)
/-- Compatibility `(rightCoadjoint g μ : Module.Dual ℝ 𝔤) = coadjointRepresentation ℝ I G g⁻¹ μ`. -/
theorem coe_rightCoadjoint (g : G) (μ : StrongDual ℝ (GroupLieAlgebra I G)) :
    (rightCoadjoint g μ : Module.Dual ℝ (GroupLieAlgebra I G)) =
      Lie.coadjointRepresentation ℝ I G g⁻¹ μ.toLinearMap := by ext ξ; simp [rightCoadjoint_apply]
@[simp] theorem rightCoadjoint_one (μ : StrongDual ℝ (GroupLieAlgebra I G)) :
    rightCoadjoint (1 : G) μ = μ := by ext ξ; simp [rightCoadjoint_apply]
/-- Antihomomorphism law `Ad*_{g * k} μ = Ad*_k (Ad*_g μ)` of `rightCoadjoint`. -/
theorem rightCoadjoint_mul (g k : G) (μ : StrongDual ℝ (GroupLieAlgebra I G)) :
    rightCoadjoint (g * k) μ = rightCoadjoint k (rightCoadjoint g μ) := by
  ext ξ; rw [rightCoadjoint_apply, Lie.adjointContinuousLinearMap_mul,
    ContinuousLinearMap.comp_apply, rightCoadjoint_apply, rightCoadjoint_apply]

/-- Coadjoint orbit `{rightCoadjoint g μ₀ | g : G}` of `μ₀` in `StrongDual ℝ 𝔤`. -/
def rightCoadjointOrbit (μ₀ : StrongDual ℝ (GroupLieAlgebra I G)) :
    Set (StrongDual ℝ (GroupLieAlgebra I G)) := {μ | ∃ g : G, rightCoadjoint g μ₀ = μ}
/-- Membership characterization of `rightCoadjointOrbit μ₀`. -/
theorem mem_rightCoadjointOrbit_iff (μ₀ μ : StrongDual ℝ (GroupLieAlgebra I G)) :
    μ ∈ rightCoadjointOrbit μ₀ ↔ ∃ g : G, rightCoadjoint g μ₀ = μ := by rfl
/-- Basepoint membership `μ₀ ∈ rightCoadjointOrbit μ₀`. -/
theorem mem_rightCoadjointOrbit_self (μ₀ : StrongDual ℝ (GroupLieAlgebra I G)) :
    μ₀ ∈ rightCoadjointOrbit μ₀ := ⟨1, rightCoadjoint_one μ₀⟩
/-- Every coadjoint translate `rightCoadjoint g μ₀` belongs to `rightCoadjointOrbit μ₀`. -/
theorem rightCoadjoint_mem_rightCoadjointOrbit (g : G) (μ₀ : StrongDual ℝ (GroupLieAlgebra I G)) :
    rightCoadjoint g μ₀ ∈ rightCoadjointOrbit μ₀ := ⟨g, rfl⟩

section FiniteDimFlow
variable [FiniteDimensional ℝ E]
private local instance instFiniteDimensionalGroupLieAlgebraFlow :
    FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)

/-- Curve derivative formula `(d/dt) Ad*_{g(t)} μ₀ = ad*_{g(t)⁻¹ ġ(t)} Ad*_{g(t)} μ₀`. -/
theorem hasDerivAt_rightCoadjoint {g : ℝ → G} {t : ℝ} (hg : MDifferentiableAt 𝓘(ℝ, ℝ) I g t)
    (μ₀ : StrongDual ℝ (GroupLieAlgebra I G)) : HasDerivAt (fun s ↦ rightCoadjoint (g s) μ₀)
      (infCoadjoint (leftMaurerCartan (I := I) g t) (rightCoadjoint (g t) μ₀)) t := by
  set μt := rightCoadjoint (g t) μ₀; let k : ℝ → G := fun s ↦ (g t)⁻¹ * g s
  have hk_eq (s : ℝ) : rightCoadjoint (g s) μ₀ = rightCoadjoint (k s) μt := by
    rw [show g s = g t * k s from (mul_inv_cancel_left (g t) (g s)).symm, rightCoadjoint_mul]
  have hkt : k t = 1 := inv_mul_cancel (g t)
  have hmul_inv : MDifferentiableAt I I ((g t)⁻¹ * ·) (g t) :=
    (contMDiffAt_mul_left (I := I) (n := ∞)).mdifferentiableAt (by simp)
  have hk_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I k t := hmul_inv.comp t hg
  have hk_vel : mfderiv 𝓘(ℝ, ℝ) I k t (1 : ℝ) = leftMaurerCartan (I := I) g t :=
    mfderiv_comp_apply t hmul_inv hg (show TangentSpace 𝓘(ℝ, ℝ) t from (1 : ℝ))
  have hcomp_η (η : GroupLieAlgebra I G) : HasDerivAt (fun s ↦ rightCoadjoint (k s) μt η)
      (infCoadjoint (leftMaurerCartan (I := I) g t) μt η) t := by
    let Φ : G → ℝ := fun x ↦ Lie.coadjointRepresentation ℝ I G x μt.toLinearMap η
    have hΦ : MDifferentiableAt I 𝓘(ℝ, ℝ) Φ 1 :=
      ((Lie.contMDiff_coadjointRepresentation_apply μt.toLinearMap η) 1).mdifferentiableAt (by simp)
    have hinv : MDifferentiableAt I I (fun x : G ↦ x⁻¹) 1 :=
      (contMDiff_inv I ∞ 1).mdifferentiableAt (by simp)
    have hΦinv : HasMFDerivAt I 𝓘(ℝ, ℝ) (Φ ∘ fun x : G ↦ x⁻¹) (k t)
        ((mfderiv I 𝓘(ℝ, ℝ) Φ 1).comp (mfderiv I I (fun x : G ↦ x⁻¹) 1)) := by
      rw [hkt]; exact (show HasMFDerivAt I 𝓘(ℝ, ℝ) Φ (1 : G)⁻¹ _ by
        rw [inv_one]; exact hΦ.hasMFDerivAt).comp (1 : G) hinv.hasMFDerivAt
    have hF : HasFDerivAt ((Φ ∘ fun x : G ↦ x⁻¹) ∘ k)
        (((show TangentSpace I (1 : G) →L[ℝ] ℝ from mfderiv I 𝓘(ℝ, ℝ) Φ 1).comp
          (mfderiv I I (fun x : G ↦ x⁻¹) 1)).comp
            (show ℝ →L[ℝ] TangentSpace I (k t) from mfderiv 𝓘(ℝ, ℝ) I k t)) t :=
      (hΦinv.comp t hk_diff.hasMFDerivAt).hasFDerivAt
    have hfun : (fun s ↦ rightCoadjoint (k s) μt η) = ((Φ ∘ fun x : G ↦ x⁻¹) ∘ k) :=
      funext fun s ↦ by
        change μt (Lie.adjointContinuousLinearMap (I := I) (k s) η) =
          Lie.coadjointRepresentation ℝ I G (k s)⁻¹ μt.toLinearMap η
        rw [Lie.coadjointRepresentation_apply, inv_inv]; rfl
    rw [hfun]; refine hF.hasDerivAt.congr_deriv ?_
    change mfderiv I 𝓘(ℝ, ℝ) Φ 1
      (mfderiv I I (fun x : G ↦ x⁻¹) 1 (mfderiv 𝓘(ℝ, ℝ) I k t (1 : ℝ))) = _
    rw [hk_vel, GroupLieAlgebra.mfderiv_inv_one_apply, ← mvfderiv_apply_eq_mfderiv_apply,
      Lie.mvfderiv_coadjointRepresentation_apply_one, lie_neg, ← lie_skew, neg_neg,
      infCoadjoint_apply]; rfl
  let b := Module.finBasis ℝ E
  let coordE (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
  have hsumF := HasFDerivAt.sum (u := Finset.univ)
    (A := fun i ↦ ⇑(ContinuousLinearMap.toSpanSingleton ℝ (coordE i)) ∘
      fun s ↦ rightCoadjoint (k s) μt (b i))
    (A' := fun i ↦ (ContinuousLinearMap.toSpanSingleton ℝ (coordE i)).comp
      (ContinuousLinearMap.toSpanSingleton ℝ (infCoadjoint (leftMaurerCartan g t) μt (b i))))
    fun i _ ↦ HasFDerivAt.comp (g := ⇑(ContinuousLinearMap.toSpanSingleton ℝ (coordE i)))
      (f := fun s ↦ rightCoadjoint (k s) μt (b i)) t
      ((ContinuousLinearMap.toSpanSingleton ℝ (coordE i)).hasFDerivAt
        (x := rightCoadjoint (k t) μt (b i))) (hcomp_η (b i)).hasFDerivAt
  have hsum : HasDerivAt (fun s ↦ ∑ i, rightCoadjoint (k s) μt (b i) • coordE i)
      (∑ i, infCoadjoint (leftMaurerCartan g t) μt (b i) • coordE i) t := by
    have hd := hsumF.hasDerivAt
    have hf : (∑ i, ⇑(ContinuousLinearMap.toSpanSingleton ℝ (coordE i)) ∘
        fun s ↦ rightCoadjoint (k s) μt (b i)) =
        fun s ↦ ∑ i, rightCoadjoint (k s) μt (b i) • coordE i := by
      ext s v; simp [Finset.sum_apply]
    have hv : ((∑ i, (ContinuousLinearMap.toSpanSingleton ℝ (coordE i)).comp
        (ContinuousLinearMap.toSpanSingleton ℝ
          (infCoadjoint (leftMaurerCartan g t) μt (b i)))) 1) =
        ∑ i, infCoadjoint (leftMaurerCartan g t) μt (b i) • coordE i := by
      ext v; simp
    rwa [hf, hv] at hd
  have hfun : (fun s ↦ (show E →L[ℝ] ℝ from rightCoadjoint (g s) μ₀)) =
      fun s ↦ ∑ i, rightCoadjoint (k s) μt (b i) • coordE i := funext fun s ↦ by
    rw [hk_eq s]; exact clm_eq_sum_finBasis (show E →L[ℝ] ℝ from rightCoadjoint (k s) μt)
  have hval : (show E →L[ℝ] ℝ from infCoadjoint (leftMaurerCartan (I := I) g t) μt) =
      ∑ i, infCoadjoint (leftMaurerCartan g t) μt (b i) • coordE i :=
    clm_eq_sum_finBasis (show E →L[ℝ] ℝ from infCoadjoint (leftMaurerCartan (I := I) g t) μt)
  have hsum' : HasDerivAt (fun s ↦ (show E →L[ℝ] ℝ from rightCoadjoint (g s) μ₀))
      (show E →L[ℝ] ℝ from infCoadjoint (leftMaurerCartan (I := I) g t) μt) t := by
    rwa [hfun, hval]
  exact hsum'

/-- **Coadjoint Flow and Orbit Preservation**: if `g 0 = 1` and
`g(t)⁻¹ ġ(t) = ∂h/∂μ(Ad*_{g(t)} μ₀)`, then `t ↦ rightCoadjoint (g t) μ₀` solves the intrinsic
Lie–Poisson equation starting at `μ₀` and stays in `rightCoadjointOrbit μ₀`. -/
theorem rightCoadjoint_solves_liePoisson_and_mem_orbit
    {h : StrongDual ℝ (GroupLieAlgebra I G) → ℝ} {g : ℝ → G}
    (hg : MDifferentiable 𝓘(ℝ, ℝ) I g) (hg0 : g 0 = 1) (μ₀ : StrongDual ℝ (GroupLieAlgebra I G))
    (hrec : ∀ t : ℝ,
      leftMaurerCartan (I := I) g t = dualFunctionalDeriv h (rightCoadjoint (g t) μ₀)) :
    rightCoadjoint (g 0) μ₀ = μ₀ ∧ (∀ t : ℝ, HasDerivAt (fun s ↦ rightCoadjoint (g s) μ₀)
      (infCoadjoint (dualFunctionalDeriv h (rightCoadjoint (g t) μ₀))
        (rightCoadjoint (g t) μ₀)) t) ∧
      ∀ t : ℝ, rightCoadjoint (g t) μ₀ ∈ rightCoadjointOrbit μ₀ :=
  ⟨by rw [hg0, rightCoadjoint_one], fun t ↦ hrec t ▸ hasDerivAt_rightCoadjoint (hg t) μ₀,
    fun t ↦ rightCoadjoint_mem_rightCoadjointOrbit (g t) μ₀⟩

section ExponentialFlow
variable [T2Space G]

/-- Left-trivialized velocity of the exponential curve `s ↦ mulInvariantExp (s • α)` equals `α`. -/
theorem leftMaurerCartan_mulInvariantExp_smul (α : GroupLieAlgebra I G) (t : ℝ) :
    leftMaurerCartan (I := I) (fun s : ℝ ↦ mulInvariantExp (I := I) (G := G) (s • α)) t = α := by
  have hm := (hasMFDerivAt_mulInvariantExp_smul (I := I) (G := G) α t).mfderiv
  have hvel : mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ ↦ mulInvariantExp (I := I) (G := G) (s • α)) t (1 : ℝ) =
      mulInvariantVectorField α (mulInvariantExp (I := I) (G := G) (t • α)) :=
    (congrArg (fun L : ℝ →L[ℝ] TangentSpace I _ ↦ L 1) hm).trans (by simp)
  rw [leftMaurerCartan_apply, hvel]
  exact mfderiv_inv_mul_mulInvariantVectorField α (mulInvariantExp (I := I) (G := G) (t • α))

/-- **Linear Hamiltonian Coadjoint Exponential Flow**: for fixed `α ∈ 𝔤`, the exponential curve
`t ↦ rightCoadjoint (mulInvariantExp (t • α)) μ₀` starts at `μ₀`, solves
`μ'(t) = infCoadjoint α (μ t)`, and remains in `rightCoadjointOrbit μ₀` for all `t : ℝ`. -/
theorem hasDerivAt_rightCoadjoint_mulInvariantExp_smul
    (α : GroupLieAlgebra I G) (μ₀ : StrongDual ℝ (GroupLieAlgebra I G)) :
    rightCoadjoint (mulInvariantExp (I := I) (G := G) ((0 : ℝ) • α)) μ₀ = μ₀ ∧
      (∀ t : ℝ, HasDerivAt (fun s ↦ rightCoadjoint (mulInvariantExp (I := I) (G := G) (s • α)) μ₀)
        (infCoadjoint α (rightCoadjoint (mulInvariantExp (I := I) (G := G) (t • α)) μ₀)) t) ∧
      ∀ t : ℝ, rightCoadjoint (mulInvariantExp (I := I) (G := G) (t • α)) μ₀ ∈
        rightCoadjointOrbit μ₀ := by
  have hg : MDifferentiable 𝓘(ℝ, ℝ) I (fun s : ℝ ↦ mulInvariantExp (I := I) (G := G) (s • α)) :=
    (contMDiff_mulInvariantExp_smul (I := I) (G := G) α).mdifferentiable (by simp)
  refine ⟨by rw [zero_smul, mulInvariantExp_zero, rightCoadjoint_one], fun t ↦ ?_,
    fun t ↦ rightCoadjoint_mem_rightCoadjointOrbit _ μ₀⟩
  simpa only [leftMaurerCartan_mulInvariantExp_smul] using hasDerivAt_rightCoadjoint (hg t) μ₀
end ExponentialFlow
end FiniteDimFlow
end CoadjointFlow

/-! ### Explicit `SO(3)` and `SE(3)` Adjoint and Coadjoint Actions -/

section ExplicitSO3SE3
/-- Matrix conjugation adjoint action `Ad_Λ(A) = Λ A Λ⁻¹` of `Λ ∈ SO(3)` on `𝔰𝔬(3)`. -/
def so3MatrixAdjoint (Λ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    LieAlgebra.Orthogonal.so (Fin 3) ℝ →ₗ[ℝ] LieAlgebra.Orthogonal.so (Fin 3) ℝ where
  toFun A := ⟨Λ.1 * A.1 * (Λ⁻¹).1, by
    have hA := (LieAlgebra.Orthogonal.mem_so (Fin 3) ℝ A).mp A.2; have hinv : (Λ⁻¹).1 = Λ.1ᵀ := rfl
    rw [LieAlgebra.Orthogonal.mem_so, hinv, transpose_mul, transpose_mul, transpose_transpose, hA]
    simp [Matrix.mul_assoc]⟩
  map_add' _ _ := Subtype.ext <| by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := Subtype.ext <| by simp
@[simp] theorem coe_so3MatrixAdjoint (Λ : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (A : LieAlgebra.Orthogonal.so (Fin 3) ℝ) :
    (so3MatrixAdjoint Λ A : Matrix (Fin 3) (Fin 3) ℝ) = Λ.1 * A.1 * Λ.1⁻¹ := by
  rw [Matrix.inv_eq_right_inv (congrArg Subtype.val (mul_inv_cancel Λ))]; rfl
@[simp] theorem so3MatrixAdjoint_soThreeEquiv (Λ : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (ξ : Fin 3 → ℝ) : so3MatrixAdjoint Λ (soThreeEquiv ℝ ξ) = soThreeEquiv ℝ (Λ.1.mulVec ξ) := by
  apply Subtype.ext; have hmul : Λ.1 * Λ.1ᵀ = 1 := congrArg Subtype.val (mul_inv_cancel Λ)
  refine Matrix.toLin'.injective (LinearMap.ext fun w ↦ ?_)
  simp only [Matrix.toLin'_apply, coe_so3MatrixAdjoint, coe_soThreeEquiv,
    Matrix.inv_eq_right_inv hmul]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, crossProductMatrix_mulVec,
    ← Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup Λ.2, Matrix.mulVec_mulVec, hmul,
    Matrix.one_mulVec, crossProductMatrix_mulVec]

/-- Right-convention coadjoint action of `Λ ∈ SO(3)` on `ℝ³ ≃ 𝔰𝔬(3)*`. -/
def so3RightCoadjoint (Λ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (m : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (soThreeDualEquiv ℝ).symm ((soThreeDualEquiv ℝ m).comp (so3MatrixAdjoint Λ))
@[simp] theorem so3RightCoadjoint_apply (Λ : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (m : Fin 3 → ℝ) : so3RightCoadjoint Λ m = Λ.1ᵀ.mulVec m := by
  apply (soThreeDualEquiv ℝ).injective; refine LinearMap.ext fun A ↦ ?_
  obtain ⟨ξ, rfl⟩ := (soThreeEquiv ℝ).surjective A
  simp only [so3RightCoadjoint, LinearEquiv.apply_symm_apply, LinearMap.comp_apply,
    so3MatrixAdjoint_soThreeEquiv, soThreeDualEquiv_apply_soThreeEquiv]
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
/-- Explicit `SO(3)` coadjoint identity `Ad*_{Λ⁻¹} m = Λ *ᵥ m`. -/
theorem so3RightCoadjoint_inv_apply (Λ : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (m : Fin 3 → ℝ) : so3RightCoadjoint Λ⁻¹ m = Λ.1.mulVec m := by
  rw [so3RightCoadjoint_apply]
  exact congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M.mulVec m) (transpose_transpose Λ.1)

/-- Special Euclidean group `SE(3) = SO(3) ⋉ ℝ³` with `⟨Λ₁, b₁⟩ * ⟨Λ₂, b₂⟩ = ⟨Λ₁ * Λ₂, Λ₁ b₂ + b₁⟩`.
-/
@[ext, pp_using_anonymous_constructor] structure SpecialEuclideanThree where
  /-- Rotation matrix `Λ ∈ SO(3)`. -/
  rot : Matrix.specialOrthogonalGroup (Fin 3) ℝ
  /-- Translation vector `b ∈ ℝ³`. -/
  trans : Fin 3 → ℝ
/-- Group structure on `SpecialEuclideanThree` matching Euclidean rigid-motion composition. -/
instance instGroupSpecialEuclideanThree : Group SpecialEuclideanThree where
  one := ⟨1, 0⟩
  mul g₁ g₂ := ⟨g₁.rot * g₂.rot, g₁.rot.1.mulVec g₂.trans + g₁.trans⟩
  inv g := ⟨g.rot⁻¹, -(g.rot⁻¹).1.mulVec g.trans⟩
  mul_assoc g₁ g₂ g₃ := by
    ext1; · exact mul_assoc g₁.rot g₂.rot g₃.rot
    change (g₁.rot.1 * g₂.rot.1) *ᵥ g₃.trans + (g₁.rot.1 *ᵥ g₂.trans + g₁.trans) =
      g₁.rot.1 *ᵥ (g₂.rot.1 *ᵥ g₃.trans + g₂.trans) + g₁.trans
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]
  one_mul g := by
    ext1; · exact one_mul g.rot
    change (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ g.trans + 0 = g.trans; rw [Matrix.one_mulVec, add_zero]
  mul_one g := by
    ext1; · exact mul_one g.rot
    change g.rot.1 *ᵥ 0 + g.trans = g.trans; rw [Matrix.mulVec_zero, zero_add]
  inv_mul_cancel g := by ext1; exacts [inv_mul_cancel g.rot, add_neg_cancel _]
@[simp] theorem SpecialEuclideanThree.inv_rot (g : SpecialEuclideanThree) : g⁻¹.rot = g.rot⁻¹ :=
  by rfl
@[simp] theorem SpecialEuclideanThree.inv_trans (g : SpecialEuclideanThree) :
    g⁻¹.trans = -(g.rot⁻¹).1.mulVec g.trans := by rfl

/-- Semidirect adjoint action `Ad_{⟨Λ, b⟩}(ξ, v) = (Λ *ᵥ ξ, Λ *ᵥ v - (Λ *ᵥ ξ) ⨯₃ b)` of `SE(3)`. -/
def se3Adjoint (g : SpecialEuclideanThree) :
    ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →ₗ[ℝ] ((Fin 3 → ℝ) × (Fin 3 → ℝ)) where
  toFun x := (g.rot.1.mulVec x.1, g.rot.1.mulVec x.2 - (g.rot.1.mulVec x.1) ⨯₃ g.trans)
  map_add' x y := by
    ext1; · exact Matrix.mulVec_add _ x.1 y.1
    simp only [Prod.fst_add, Prod.snd_add, Matrix.mulVec_add, LinearMap.map_add₂]; abel
  map_smul' c x := by
    ext1; · exact Matrix.mulVec_smul _ c x.1
    simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_smul,
      LinearMap.map_smul₂, smul_sub]
@[simp] theorem se3Adjoint_apply (Λ : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (b ξ v : Fin 3 → ℝ) :
    se3Adjoint ⟨Λ, b⟩ (ξ, v) = (Λ.1.mulVec ξ, Λ.1.mulVec v - (Λ.1.mulVec ξ) ⨯₃ b) := (rfl)
@[simp] theorem se3Adjoint_one : se3Adjoint 1 = LinearMap.id := by
  ext ⟨ξ, v⟩ i <;> simp [se3Adjoint, show (1 : SpecialEuclideanThree) = ⟨1, 0⟩ from rfl]
/-- Group representation property `Ad_{g₁ * g₂} = Ad_{g₁} ∘ Ad_{g₂}` of `se3Adjoint`. -/
theorem se3Adjoint_mul (g₁ g₂ : SpecialEuclideanThree) :
    se3Adjoint (g₁ * g₂) = (se3Adjoint g₁).comp (se3Adjoint g₂) := by
  refine LinearMap.ext fun ⟨ξ, v⟩ ↦ Prod.ext (Matrix.mulVec_mulVec ξ _ _).symm ?_
  have hm (w : Fin 3 → ℝ) : (g₁.rot * g₂.rot).1 *ᵥ w = g₁.rot.1 *ᵥ (g₂.rot.1 *ᵥ w) :=
    (Matrix.mulVec_mulVec w _ _).symm
  change (g₁.rot * g₂.rot).1 *ᵥ v -
      ((g₁.rot * g₂.rot).1 *ᵥ ξ) ⨯₃ (g₁.rot.1 *ᵥ g₂.trans + g₁.trans) =
    g₁.rot.1 *ᵥ (g₂.rot.1 *ᵥ v - (g₂.rot.1 *ᵥ ξ) ⨯₃ g₂.trans) -
      (g₁.rot.1 *ᵥ (g₂.rot.1 *ᵥ ξ)) ⨯₃ g₁.trans
  rw [map_add (crossProduct _), hm v, hm ξ, Matrix.mulVec_sub,
    Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup g₁.rot.2]; abel

/-- Canonical dot-product duality `(ℝ³ × ℝ³) ≃ₗ[ℝ] Module.Dual ℝ (ℝ³ × ℝ³)`. -/
def se3DualEquiv : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) ≃ₗ[ℝ] Module.Dual ℝ ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  ((dotProductEquiv ℝ (Fin 3)).prodCongr (dotProductEquiv ℝ (Fin 3))).trans
    (LinearMap.coprodEquiv ℝ)
@[simp] theorem se3DualEquiv_apply (m p ξ v : Fin 3 → ℝ) :
    se3DualEquiv (m, p) (ξ, v) = m ⬝ᵥ ξ + p ⬝ᵥ v := (rfl)
/-- Right-convention coadjoint action `Ad*_g(m, p)` of `SE(3)` on `ℝ³ × ℝ³ ≃ 𝔰𝔢(3)*`. -/
def se3RightCoadjoint (g : SpecialEuclideanThree) :
    ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →ₗ[ℝ] ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  se3DualEquiv.symm.toLinearMap.comp <|
    (LinearMap.lcomp ℝ ℝ (se3Adjoint g)).comp se3DualEquiv.toLinearMap
/-- Pairing characterization `⟨Ad*_g y, x⟩ = ⟨y, Ad_g x⟩` of `se3RightCoadjoint`. -/
theorem se3DualEquiv_se3RightCoadjoint (g : SpecialEuclideanThree)
    (y x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    se3DualEquiv (se3RightCoadjoint g y) x = se3DualEquiv y (se3Adjoint g x) := by
  cases g; simp [se3RightCoadjoint]
/-- Explicit `SE(3)` coadjoint identity
`Ad*_{⟨Λ, b⟩⁻¹}(m, p) = (Λ *ᵥ m + b ⨯₃ (Λ *ᵥ p), Λ *ᵥ p)`. -/
@[simp] theorem se3RightCoadjoint_inv_apply (Λ : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (b m p : Fin 3 → ℝ) : se3RightCoadjoint (⟨Λ, b⟩ : SpecialEuclideanThree)⁻¹ (m, p) =
      (Λ.1.mulVec m + b ⨯₃ Λ.1.mulVec p, Λ.1.mulVec p) := by
  apply se3DualEquiv.injective; refine LinearMap.ext fun ⟨ξ, v⟩ ↦ ?_
  have hinv : (Λ⁻¹).1 = Λ.1ᵀ := rfl
  have htr (u x : Fin 3 → ℝ) : u ⬝ᵥ (Λ.1ᵀ *ᵥ x) = (Λ.1 *ᵥ u) ⬝ᵥ x := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [se3DualEquiv_se3RightCoadjoint,
    show (⟨Λ, b⟩ : SpecialEuclideanThree)⁻¹ = ⟨Λ⁻¹, -((Λ⁻¹).1 *ᵥ b)⟩ from rfl,
    se3Adjoint_apply, map_neg (crossProduct _), sub_neg_eq_add,
    Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup Λ⁻¹.2, hinv,
    ← Matrix.mulVec_add, se3DualEquiv_apply, se3DualEquiv_apply, htr m ξ, htr p (v + ξ ⨯₃ b),
    dotProduct_add, triple_product_permutation (Λ.1 *ᵥ p) ξ b, dotProduct_comm ξ, add_dotProduct]
  ring
end ExplicitSO3SE3

end Papers.arxiv_2308_15349
