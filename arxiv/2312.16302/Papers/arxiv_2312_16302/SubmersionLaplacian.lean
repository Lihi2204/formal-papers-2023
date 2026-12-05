module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Bonorino, Giovanni Nunes, Álvaro
   Ramos, Jaime Ripoll, Lisandra Sauer, Miriam Telichevesky, "On the non-parabolicity of
   $Sol_3$", arXiv:2312.16302, https://arxiv.org/abs/2312.16302. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_16302.SemidirectModel
public import Papers.arxiv_2312_16302.HyperbolicEigenfunction
public import PaperLib.Geometry.MetricLieGroup.Milnor
public import TauCeti.Geometry.Manifold.Riemannian.Submersion.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Geodesic
import TauCeti.Geometry.Manifold.Submersion.Split
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

/-!
# Coordinate Laplacian, Riemannian Submersion, and Drift PDE Lift on `Sol_3`

This module formalizes the differential-geometric core of the non-parabolicity proof for `Sol_3`
(`TauCeti.SemidirectR2R (solMatrix a)`), using only standard Lean axioms:

* Left-invariant Levi-Civita covariant derivatives `∇_{E₁} E₁ = E₃`, `∇_{E₂} E₂ = -E₃`, and
  `∇_{E₃} E₃ = 0` (`solMatrix_leviCivita_E0_E0`, `solMatrix_leviCivita_E1_E1`,
  `solMatrix_leviCivita_E2_E2`, `solMatrix_leviCivita_diag_sum_zero`).
* Coordinate Laplace--Beltrami formulas `solMatrix_laplaceBeltrami_coord` (general `a`),
  `solMatrixZero_laplaceBeltrami_coord` (`a = 0`), and `solMatrix_laplaceBeltrami_of_x_indep`
  (invariance of the Laplacian on `x`-independent functions across all parameters `a`).
* The 1-parameter Killing isometry group `gammaAction` (`(x, y, z) ↦ (x + t, y, z)`), the slice
  submanifold `SolSlice` with induced metric `e^{2z} dy² + dz²`, its global Riemannian isometry
  `solSliceIsoHyp` with `TauCeti.UpperHalfSpace ℝ`, and the Riemannian submersions `projSlice`
  and `projHyp`.
* The fiber mean curvature vector `fiberMeanCurvature = E₃`, its projected drift field
  `sliceDriftField = ∂_z` and `hypDriftField`, geodesic orbits `sliceDriftOrbit`, and the lift
  identities `laplaceBeltrami_lift_eq_driftOperator` and
  `laplaceBeltrami_liftGen_eq_driftOperator` (`Δ(v ∘ P) = Δ v - ⟨∇ v, J⟩`).
-/

public section

open Bundle Manifold Filter
open scoped ContDiff Manifold Topology InnerProductSpace

noncomputable section

namespace Papers.arxiv_2312_16302

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "J3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
local notation "H2" => TauCeti.UpperHalfSpace ℝ
local notation "P2" => WithLp 2 (ℝ × ℝ)
local notation "JH" => 𝓘(ℝ, WithLp 2 (ℝ × ℝ))

/-! ### Part 1: Left-invariant Levi-Civita connection on `SemidirectR2R (solMatrix a)` -/

/-- The `i`-th left-invariant orthonormal basis vector field on `SemidirectR2R (solMatrix a)`. -/
def solFrame (a : ℝ) (i : Fin 3) (p : TauCeti.SemidirectR2R (solMatrix a)) :
    TangentSpace J3 p :=
  mulInvariantVectorField (TauCeti.SemidirectR2R.stdBasis (solMatrix a) i) p

/-- Definitional formula for `solFrame`. -/
theorem solFrame_def (a : ℝ) (i : Fin 3) (p : TauCeti.SemidirectR2R (solMatrix a)) :
    solFrame a i p =
      mulInvariantVectorField (TauCeti.SemidirectR2R.stdBasis (solMatrix a) i) p := by rfl

private lemma solFrame_eq_mulInvariantVectorField (a : ℝ) (i : Fin 3) :
    solFrame a i = mulInvariantVectorField (TauCeti.SemidirectR2R.stdBasis (solMatrix a) i) :=
  funext (solFrame_def a i)

private lemma solMatrix_leviCivita_eq_mulInvariant (a : ℝ) (i : Fin 3)
    (p : TauCeti.SemidirectR2R (solMatrix a))
    (target : TangentSpace J3 (1 : TauCeti.SemidirectR2R (solMatrix a)))
    (htarget : ∀ k : Fin 3,
      let b := TauCeti.SemidirectR2R.stdBasis (solMatrix a)
      (inner ℝ ⁅b i, b i⁆ (b k) - inner ℝ ⁅b i, b k⁆ (b i) + inner ℝ ⁅b k, b i⁆ (b i)) / 2 =
        inner ℝ target (b k)) :
    CovariantDerivative.leviCivitaConnection J3 (TauCeti.SemidirectR2R (solMatrix a))
        (solFrame a i) p (solFrame a i p) =
      mulInvariantVectorField target p := by
  let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := J3)
    (G := TauCeti.SemidirectR2R (solMatrix a))
  let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := J3)
    (G := TauCeti.SemidirectR2R (solMatrix a))
  have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := J3)
    (G := TauCeti.SemidirectR2R (solMatrix a))
  have _ : LieGroup J3 3 (TauCeti.SemidirectR2R (solMatrix a)) :=
    LieGroup.of_le (n := ω) (by simp)
  have _ : IsContMDiffRiemannianBundle J3 1 E3
      (fun g : TauCeti.SemidirectR2R (solMatrix a) ↦ TangentSpace J3 g) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  rw [solFrame_eq_mulInvariantVectorField]
  have happ :=
    (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (I := J3)
      (M := TauCeti.SemidirectR2R (solMatrix a))).apply_mulInvariantVectorField_eq_metricLeviCivita
      (TauCeti.SemidirectR2R.inner_mulInvariantVectorField (solMatrix a))
      (TauCeti.SemidirectR2R.stdBasis (solMatrix a) i)
      (TauCeti.SemidirectR2R.stdBasis (solMatrix a) i) p
  dsimp only at happ
  rw [happ]
  congr 1
  let b := TauCeti.SemidirectR2R.stdBasis (solMatrix a)
  apply b.repr.injective
  ext k
  simp only [OrthonormalBasis.repr_apply_apply]
  change inner ℝ (b k) (LieAlgebra.metricLeviCivita (b i) (b i)) = inner ℝ (b k) target
  have h1 : inner ℝ (b k) (LieAlgebra.metricLeviCivita (b i) (b i)) =
      inner ℝ (LieAlgebra.metricLeviCivita (b i) (b i)) (b k) := real_inner_comm _ _
  have h2 : inner ℝ (b k) target = inner ℝ target (b k) := real_inner_comm _ _
  rw [h1, h2, LieAlgebra.inner_metricLeviCivita]
  exact htarget k

private lemma solMatrix_bracket_e0_e2 (a : ℝ) :
    ⁅TauCeti.SemidirectR2R.stdBasis (solMatrix a) 0,
      TauCeti.SemidirectR2R.stdBasis (solMatrix a) 2⁆ =
      -(TauCeti.SemidirectR2R.stdBasis (solMatrix a) 0) := by
  rw [← lie_skew, TauCeti.SemidirectR2R.bracket_e2_e0]
  simp

private lemma solMatrix_bracket_e1_e0 (a : ℝ) :
    ⁅TauCeti.SemidirectR2R.stdBasis (solMatrix a) 1,
      TauCeti.SemidirectR2R.stdBasis (solMatrix a) 0⁆ = 0 := by
  rw [← lie_skew, TauCeti.SemidirectR2R.bracket_e0_e1, neg_zero]

/-- On `SemidirectR2R (solMatrix a)`, the Levi-Civita covariant derivative satisfies
`∇_{E₁} E₁ = E₃`. -/
theorem solMatrix_leviCivita_E0_E0 (a : ℝ) (p : TauCeti.SemidirectR2R (solMatrix a)) :
    CovariantDerivative.leviCivitaConnection J3 (TauCeti.SemidirectR2R (solMatrix a))
        (solFrame a 0) p (solFrame a 0 p) =
      solFrame a 2 p := by
  rw [solFrame_def]
  refine solMatrix_leviCivita_eq_mulInvariant a 0 p _ fun k ↦ ?_
  dsimp only
  let b := TauCeti.SemidirectR2R.stdBasis (solMatrix a)
  rw [lie_self, inner_zero_left]
  fin_cases k
  · simp [b, lie_self, b.inner_eq_ite]
  · simp [b, TauCeti.SemidirectR2R.bracket_e0_e1, solMatrix_bracket_e1_e0, b.inner_eq_ite]
  · simp [solMatrix_bracket_e0_e2, TauCeti.SemidirectR2R.bracket_e2_e0]

/-- On `SemidirectR2R (solMatrix a)`, the Levi-Civita covariant derivative satisfies
`∇_{E₂} E₂ = -E₃`. -/
theorem solMatrix_leviCivita_E1_E1 (a : ℝ) (p : TauCeti.SemidirectR2R (solMatrix a)) :
    CovariantDerivative.leviCivitaConnection J3 (TauCeti.SemidirectR2R (solMatrix a))
        (solFrame a 1) p (solFrame a 1 p) =
      -(solFrame a 2 p) := by
  have hneg : -(solFrame a 2 p) =
      mulInvariantVectorField (-(TauCeti.SemidirectR2R.stdBasis (solMatrix a) 2)) p := by
    rw [solFrame_def]
    simp only [GroupLieAlgebra.mulInvariantVectorField_apply, map_neg]; rfl
  rw [hneg]
  refine solMatrix_leviCivita_eq_mulInvariant a 1 p _ fun k ↦ ?_
  dsimp only
  let b := TauCeti.SemidirectR2R.stdBasis (solMatrix a)
  rw [lie_self, inner_zero_left]
  fin_cases k
  · simp [b, TauCeti.SemidirectR2R.bracket_e0_e1, solMatrix_bracket_e1_e0, b.inner_eq_ite]
  · simp [b, lie_self, b.inner_eq_ite]
  · simp [b, TauCeti.SemidirectR2R.bracket_e1_e2, TauCeti.SemidirectR2R.bracket_e2_e1,
      inner_add_left, real_inner_smul_left, b.inner_eq_ite]

/-- On `SemidirectR2R (solMatrix a)`, the Levi-Civita covariant derivative satisfies
`∇_{E₃} E₃ = 0`. -/
theorem solMatrix_leviCivita_E2_E2 (a : ℝ) (p : TauCeti.SemidirectR2R (solMatrix a)) :
    CovariantDerivative.leviCivitaConnection J3 (TauCeti.SemidirectR2R (solMatrix a))
        (solFrame a 2) p (solFrame a 2 p) =
      0 := by
  have hzero : (0 : TangentSpace J3 p) = mulInvariantVectorField
      (0 : TangentSpace J3 (1 : TauCeti.SemidirectR2R (solMatrix a))) p := by
    simp only [GroupLieAlgebra.mulInvariantVectorField_apply, map_zero]; rfl
  rw [hzero]
  refine solMatrix_leviCivita_eq_mulInvariant a 2 p _ fun k ↦ ?_
  dsimp only
  let b := TauCeti.SemidirectR2R.stdBasis (solMatrix a)
  rw [lie_self, inner_zero_left]
  fin_cases k
  · simp [b, TauCeti.SemidirectR2R.bracket_e2_e0, solMatrix_bracket_e0_e2, b.inner_eq_ite]
  · simp [b, TauCeti.SemidirectR2R.bracket_e2_e1, TauCeti.SemidirectR2R.bracket_e1_e2,
      inner_add_left, real_inner_smul_left, b.inner_eq_ite]
  · simp [lie_self]

/-- The sum of the diagonal Levi-Civita derivatives `∑ i, ∇_{Eᵢ} Eᵢ` vanishes identically on
`SemidirectR2R (solMatrix a)`. -/
theorem solMatrix_leviCivita_diag_sum_zero (a : ℝ) (p : TauCeti.SemidirectR2R (solMatrix a)) :
    ∑ i : Fin 3,
        CovariantDerivative.leviCivitaConnection J3 (TauCeti.SemidirectR2R (solMatrix a))
          (solFrame a i) p (solFrame a i p) =
      0 := by
  rw [Fin.sum_univ_three, solMatrix_leviCivita_E0_E0, solMatrix_leviCivita_E1_E1,
    solMatrix_leviCivita_E2_E2]
  abel

/-! ### Part 2: Coordinate Laplace--Beltrami formulas on `SemidirectR2R (solMatrix a)` -/

private lemma mvfderiv_semidirect_comp_toVec {A : Matrix (Fin 2) (Fin 2) ℝ}
    {f : TauCeti.SemidirectR2R A → ℝ} {F : E3 → ℝ} {L : E3 →L[ℝ] ℝ}
    {p : TauCeti.SemidirectR2R A} (hf : ∀ q, f q = F (TauCeti.SemidirectR2R.toVec A q))
    (hF : HasFDerivAt F L (TauCeti.SemidirectR2R.toVec A p)) (v : TangentSpace J3 p) :
    mvfderiv J3 f p v = L (tangentSpaceCastModel J3 p v) := by
  have hfeq : f = F ∘ TauCeti.SemidirectR2R.toVecDiffeomorph A := funext fun q ↦ by
    rw [Function.comp_apply, TauCeti.SemidirectR2R.coe_toVecDiffeomorph, hf]
  rw [hfeq, TauCeti.mvfderiv_comp_apply_of_differentiableAt
    (by rw [TauCeti.SemidirectR2R.coe_toVecDiffeomorph]; exact hF.differentiableAt)
    ((TauCeti.SemidirectR2R.toVecDiffeomorph A).mdifferentiable (by simp) p) v]
  have hfderiv : fderiv ℝ F (TauCeti.SemidirectR2R.toVecDiffeomorph A p) = L := by
    rw [TauCeti.SemidirectR2R.coe_toVecDiffeomorph]
    exact hF.fderiv
  rw [hfderiv]
  exact congrArg L (TauCeti.SemidirectR2R.mfderiv_toVecDiffeomorph p v)

private lemma solFrame_orthonormal (a : ℝ) (p : TauCeti.SemidirectR2R (solMatrix a)) :
    Orthonormal ℝ (fun i : Fin 3 ↦ solFrame a i p) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [solFrame_def, solFrame_def, TauCeti.SemidirectR2R.inner_mulInvariantVectorField,
    (TauCeti.SemidirectR2R.stdBasis (solMatrix a)).inner_eq_ite]

private lemma finrank_tangentSpace_semidirect (a : ℝ) (p : TauCeti.SemidirectR2R (solMatrix a)) :
    Module.finrank ℝ (TangentSpace J3 p) = Fintype.card (Fin 3) := by
  rw [(tangentSpaceCastModel J3 p).toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin,
    Fintype.card_fin]

private lemma hasFDerivAt_scalar_mul_fderiv_eval {c : ℝ → ℝ} {c' : ℝ} {U : E3 → ℝ} {x₀ w : E3}
    (hc : HasDerivAt c c' (x₀ 2)) (hU : ContDiffAt ℝ 2 U x₀) :
    HasFDerivAt (fun x : E3 ↦ c (x 2) * fderiv ℝ U x w)
      ((fderiv ℝ U x₀ w * c') • TauCeti.SemidirectR2R.vertCLM +
        c (x₀ 2) • fderiv ℝ (fun x : E3 ↦ fderiv ℝ U x w) x₀) x₀ := by
  have hc' : HasDerivAt c c' (TauCeti.SemidirectR2R.vertCLM x₀) := by
    simpa only [TauCeti.SemidirectR2R.vertCLM_apply] using hc
  have hcz : HasFDerivAt (fun x : E3 ↦ c (TauCeti.SemidirectR2R.vertCLM x))
      (c' • TauCeti.SemidirectR2R.vertCLM) x₀ :=
    hc'.comp_hasFDerivAt x₀ TauCeti.SemidirectR2R.vertCLM.hasFDerivAt
  have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ U) x₀ := by
    simpa using hU.fderiv_right (m := 1) (by norm_num)
  have hdw : DifferentiableAt ℝ (fun x : E3 ↦ fderiv ℝ U x w) x₀ :=
    (ContinuousLinearMap.apply ℝ ℝ w).differentiableAt.comp x₀ (hcd1.differentiableAt one_ne_zero)
  have hmul : HasFDerivAt (fun x : E3 ↦ c (TauCeti.SemidirectR2R.vertCLM x) * fderiv ℝ U x w)
      (c (TauCeti.SemidirectR2R.vertCLM x₀) • fderiv ℝ (fun x : E3 ↦ fderiv ℝ U x w) x₀ +
        (fderiv ℝ U x₀ w) • (c' • TauCeti.SemidirectR2R.vertCLM)) x₀ :=
    hcz.fun_mul hdw.hasFDerivAt
  have hfn : (fun x : E3 ↦ c (x 2) * fderiv ℝ U x w) =
      fun x : E3 ↦ c (TauCeti.SemidirectR2R.vertCLM x) * fderiv ℝ U x w := by
    ext x; simp [TauCeti.SemidirectR2R.vertCLM_apply]
  have hmap :
      ((fderiv ℝ U x₀ w * c') • TauCeti.SemidirectR2R.vertCLM +
        c (x₀ 2) • fderiv ℝ (fun x : E3 ↦ fderiv ℝ U x w) x₀) =
      c (TauCeti.SemidirectR2R.vertCLM x₀) • fderiv ℝ (fun x : E3 ↦ fderiv ℝ U x w) x₀ +
        (fderiv ℝ U x₀ w) • (c' • TauCeti.SemidirectR2R.vertCLM) := by
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, TauCeti.SemidirectR2R.vertCLM_apply]
    ring
  rw [hfn, hmap]
  exact hmul

private lemma sndFDeriv_symm_apply {U : E3 → ℝ} {x₀ : E3} (hU : ContDiffAt ℝ 2 U x₀)
    (v w : E3) :
    fderiv ℝ (fun x : E3 ↦ fderiv ℝ U x v) x₀ w =
      fderiv ℝ (fun x : E3 ↦ fderiv ℝ U x w) x₀ v := by
  have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ U) x₀ := by
    simpa using hU.fderiv_right (m := 1) (by norm_num)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ U) x₀ := hcd1.differentiableAt one_ne_zero
  have heq : ∀ u : E3,
      fderiv ℝ (fun x : E3 ↦ fderiv ℝ U x u) x₀ =
        (ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ U) x₀) := fun u ↦
    ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp x₀ hdiff.hasFDerivAt).fderiv
  rw [heq v, heq w]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact hU.isSymmSndFDerivAt (by norm_num) w v

private lemma toVec_apply_two_eq_z {A : Matrix (Fin 2) (Fin 2) ℝ} (p : TauCeti.SemidirectR2R A) :
    TauCeti.SemidirectR2R.toVec A p 2 = p.z := by
  rw [← TauCeti.SemidirectR2R.mk_x_y_z p, TauCeti.SemidirectR2R.toVec_mk,
    TauCeti.SemidirectR2R.z_mk]
  rfl

/-- Coordinate formula for the Laplace--Beltrami operator on `SemidirectR2R (solMatrix a)` for
arbitrary parameter `a : ℝ`. -/
theorem solMatrix_laplaceBeltrami_coord (a : ℝ)
    {u : TauCeti.SemidirectR2R (solMatrix a) → ℝ} {U : E3 → ℝ}
    (hu : ∀ q, u q = U (TauCeti.SemidirectR2R.toVec (solMatrix a) q))
    {p : TauCeti.SemidirectR2R (solMatrix a)}
    (hU : ContDiffAt ℝ 2 U (TauCeti.SemidirectR2R.toVec (solMatrix a) p)) :
    let x₀ := TauCeti.SemidirectR2R.toVec (solMatrix a) p
    let e₀ := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    let e₁ := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
    let e₂ := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
    TauCeti.Manifold.laplaceBeltrami J3 u p =
      (Real.exp (2 * p.z) + (a * Real.sinh p.z) ^ 2) *
          fderiv ℝ (fun x ↦ fderiv ℝ U x e₀) x₀ e₀ +
        2 * (a * Real.sinh p.z) * Real.exp (-p.z) *
          fderiv ℝ (fun x ↦ fderiv ℝ U x e₀) x₀ e₁ +
        Real.exp (-2 * p.z) * fderiv ℝ (fun x ↦ fderiv ℝ U x e₁) x₀ e₁ +
        fderiv ℝ (fun x ↦ fderiv ℝ U x e₂) x₀ e₂ := by
  dsimp only
  set x₀ := TauCeti.SemidirectR2R.toVec (solMatrix a) p with hx₀_def
  set e₀ := EuclideanSpace.single (0 : Fin 3) (1 : ℝ) with he₀_def
  set e₁ := EuclideanSpace.single (1 : Fin 3) (1 : ℝ) with he₁_def
  set e₂ := EuclideanSpace.single (2 : Fin 3) (1 : ℝ) with he₂_def
  have hx₀2 : x₀ 2 = p.z := toVec_apply_two_eq_z p
  let b0 := basisOfOrthonormalOfCardEqFinrank (solFrame_orthonormal a p)
    (finrank_tangentSpace_semidirect a p).symm
  let b := b0.toOrthonormalBasis (by
    simpa [b0, coe_basisOfOrthonormalOfCardEqFinrank] using solFrame_orthonormal a p)
  have hbi : ∀ i : Fin 3, b i = solFrame a i p := fun i ↦ by
    simp [b, b0, coe_basisOfOrthonormalOfCardEqFinrank]
  have hu_cmd : ContMDiffAt J3 𝓘(ℝ) 2 u p := by
    rw [show u = U ∘ TauCeti.SemidirectR2R.toVecDiffeomorph (solMatrix a) from funext fun q ↦ by
      rw [Function.comp_apply, TauCeti.SemidirectR2R.coe_toVecDiffeomorph, hu]]
    have htv : ContMDiffAt J3 J3 2 (TauCeti.SemidirectR2R.toVecDiffeomorph (solMatrix a)) p :=
      (TauCeti.SemidirectR2R.toVecDiffeomorph (solMatrix a)).contMDiff.contMDiffAt.of_le
        (by simp)
    have hU_at : ContMDiffAt J3 𝓘(ℝ) 2 U
        ((TauCeti.SemidirectR2R.toVecDiffeomorph (solMatrix a)) p) := by
      rw [TauCeti.SemidirectR2R.coe_toVecDiffeomorph]
      exact hU.contMDiffAt
    exact hU_at.comp p htv
  have hFrame_mdiff : ∀ i : Fin 3,
      MDifferentiableAt J3 (J3 : ModelWithCorners ℝ E3 E3).tangent
        (fun q : TauCeti.SemidirectR2R (solMatrix a) ↦ (⟨q, solFrame a i q⟩ : TangentBundle J3 _))
        p := fun i ↦ by
    simpa only [solFrame_eq_mulInvariantVectorField] using
      mdifferentiableAt_mulInvariantVectorField (I := J3)
        (G := TauCeti.SemidirectR2R (solMatrix a))
        (TauCeti.SemidirectR2R.stdBasis (solMatrix a) i)
  rw [TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian J3 u p b]
  have hsum_hess : ∑ i : Fin 3, TauCeti.Manifold.hessian J3 u p (b i) (b i) =
      ∑ i : Fin 3, mvfderiv J3 (fun q ↦ mvfderiv J3 u q (solFrame a i q)) p (solFrame a i p) := by
    have hterm : ∀ i : Fin 3, TauCeti.Manifold.hessian J3 u p (b i) (b i) =
        mvfderiv J3 (fun q ↦ mvfderiv J3 u q (solFrame a i q)) p (solFrame a i p) -
          mvfderiv J3 u p (CovariantDerivative.leviCivitaConnection J3
            (TauCeti.SemidirectR2R (solMatrix a)) (solFrame a i) p (solFrame a i p)) := fun i ↦ by
      rw [hbi i]
      exact TauCeti.Manifold.hessian_apply_eq_mvfderiv_sub p hu_cmd
        (solFrame a i) (solFrame a i) (hFrame_mdiff i)
    simp_rw [hterm, Finset.sum_sub_distrib, ← map_sum, solMatrix_leviCivita_diag_sum_zero,
      map_zero, sub_zero]
  rw [hsum_hess, Fin.sum_univ_three]
  have hevU : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ U x :=
    (hU.eventually (by norm_num)).mono fun _ hx ↦ hx.differentiableAt (by norm_num)
  have hcont_toVec : Continuous (TauCeti.SemidirectR2R.toVec (solMatrix a)) := by
    rw [← TauCeti.SemidirectR2R.coe_toVecDiffeomorph]
    exact (TauCeti.SemidirectR2R.toVecDiffeomorph (solMatrix a)).continuous
  have hE0_vec (q : TauCeti.SemidirectR2R (solMatrix a)) :
      tangentSpaceCastModel J3 q (solFrame a 0 q) = Real.exp q.z • e₀ := by
    rw [solFrame_def, solMatrix_mulInvariantVectorField_zero]
    ext k; fin_cases k <;> simp [e₀]
  have hE1_vec (q : TauCeti.SemidirectR2R (solMatrix a)) :
      tangentSpaceCastModel J3 q (solFrame a 1 q) =
        (a * Real.sinh q.z) • e₀ + Real.exp (-q.z) • e₁ := by
    rw [solFrame_def, solMatrix_mulInvariantVectorField_one]
    ext k; fin_cases k <;> simp [e₀, e₁]
  have hE2_vec (q : TauCeti.SemidirectR2R (solMatrix a)) :
      tangentSpaceCastModel J3 q (solFrame a 2 q) = e₂ := by
    rw [solFrame_def, solMatrix_mulInvariantVectorField_two]
    ext k; fin_cases k <;> simp [e₂]
  have hterm0 : mvfderiv J3 (fun q ↦ mvfderiv J3 u q (solFrame a 0 q)) p (solFrame a 0 p) =
      Real.exp (2 * p.z) * fderiv ℝ (fun x ↦ fderiv ℝ U x e₀) x₀ e₀ := by
    have hev0 : (fun q ↦ mvfderiv J3 u q (solFrame a 0 q)) =ᶠ[𝓝 p]
        fun q ↦ Real.exp (TauCeti.SemidirectR2R.toVec (solMatrix a) q 2) *
          fderiv ℝ U (TauCeti.SemidirectR2R.toVec (solMatrix a) q) e₀ := by
      filter_upwards [hcont_toVec.continuousAt.eventually hevU] with q hq
      rw [mvfderiv_semidirect_comp_toVec hu hq.hasFDerivAt, hE0_vec, map_smul, smul_eq_mul,
        toVec_apply_two_eq_z]
    rw [hev0.mvfderiv_eq]
    have hfd := hasFDerivAt_scalar_mul_fderiv_eval (w := e₀) (Real.hasDerivAt_exp (x₀ 2)) hU
    rw [mvfderiv_semidirect_comp_toVec (fun _ ↦ rfl) hfd, hE0_vec]
    simp only [add_apply, smul_apply, smul_eq_mul, TauCeti.SemidirectR2R.vertCLM_apply,
      e₀, PiLp.single_apply, Fin.reduceEq, ↓reduceIte, mul_zero, zero_add,
      map_smul, hx₀2]
    rw [show Real.exp p.z * (Real.exp p.z * fderiv ℝ (fun x ↦ fderiv ℝ U x e₀) x₀ e₀) =
        (Real.exp p.z * Real.exp p.z) * fderiv ℝ (fun x ↦ fderiv ℝ U x e₀) x₀ e₀ by ring,
      ← Real.exp_add, show p.z + p.z = 2 * p.z by ring]
  have hterm1 : mvfderiv J3 (fun q ↦ mvfderiv J3 u q (solFrame a 1 q)) p (solFrame a 1 p) =
      (a * Real.sinh p.z) ^ 2 * fderiv ℝ (fun x ↦ fderiv ℝ U x e₀) x₀ e₀ +
        2 * (a * Real.sinh p.z) * Real.exp (-p.z) * fderiv ℝ (fun x ↦ fderiv ℝ U x e₀) x₀ e₁ +
        Real.exp (-2 * p.z) * fderiv ℝ (fun x ↦ fderiv ℝ U x e₁) x₀ e₁ := by
    have hev1 : (fun q ↦ mvfderiv J3 u q (solFrame a 1 q)) =ᶠ[𝓝 p]
        fun q ↦ a * Real.sinh (TauCeti.SemidirectR2R.toVec (solMatrix a) q 2) *
            fderiv ℝ U (TauCeti.SemidirectR2R.toVec (solMatrix a) q) e₀ +
          Real.exp (-(TauCeti.SemidirectR2R.toVec (solMatrix a) q 2)) *
            fderiv ℝ U (TauCeti.SemidirectR2R.toVec (solMatrix a) q) e₁ := by
      filter_upwards [hcont_toVec.continuousAt.eventually hevU] with q hq
      rw [mvfderiv_semidirect_comp_toVec hu hq.hasFDerivAt, hE1_vec, map_add, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul, toVec_apply_two_eq_z]
    rw [hev1.mvfderiv_eq]
    have hfd_a := hasFDerivAt_scalar_mul_fderiv_eval (w := e₀)
      (by simpa [mul_comm] using (Real.hasDerivAt_sinh (x₀ 2)).const_mul a) hU
    have hfd_b := hasFDerivAt_scalar_mul_fderiv_eval (w := e₁)
      (by simpa using (hasDerivAt_neg (x₀ 2)).exp) hU
    have hfd_sum := hfd_a.fun_add hfd_b
    rw [mvfderiv_semidirect_comp_toVec (fun _ ↦ rfl) hfd_sum, hE1_vec]
    simp only [add_apply, smul_apply, smul_eq_mul, TauCeti.SemidirectR2R.vertCLM_apply,
      e₀, e₁, PiLp.single_apply, Fin.reduceEq, ↓reduceIte, mul_zero, zero_add,
      map_add, map_smul, hx₀2]
    rw [sndFDeriv_symm_apply hU e₁ e₀]
    have hexp_neg2 : Real.exp (-p.z) * Real.exp (-p.z) = Real.exp (-2 * p.z) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination fderiv ℝ (fun x ↦ fderiv ℝ U x e₁) x₀ e₁ * hexp_neg2
  have hterm2 : mvfderiv J3 (fun q ↦ mvfderiv J3 u q (solFrame a 2 q)) p (solFrame a 2 p) =
      fderiv ℝ (fun x ↦ fderiv ℝ U x e₂) x₀ e₂ := by
    have hev2 : (fun q ↦ mvfderiv J3 u q (solFrame a 2 q)) =ᶠ[𝓝 p]
        fun q ↦ fderiv ℝ U (TauCeti.SemidirectR2R.toVec (solMatrix a) q) e₂ := by
      filter_upwards [hcont_toVec.continuousAt.eventually hevU] with q hq
      rw [mvfderiv_semidirect_comp_toVec hu hq.hasFDerivAt, hE2_vec]
    rw [hev2.mvfderiv_eq]
    have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ U) x₀ := by
      simpa using hU.fderiv_right (m := 1) (by norm_num)
    have hde2 : DifferentiableAt ℝ (fun x ↦ fderiv ℝ U x e₂) x₀ :=
      (ContinuousLinearMap.apply ℝ ℝ e₂).differentiableAt.comp x₀
        (hcd1.differentiableAt one_ne_zero)
    rw [mvfderiv_semidirect_comp_toVec (fun _ ↦ rfl) hde2.hasFDerivAt, hE2_vec]
  rw [hterm0, hterm1, hterm2]
  ring

/-- Coordinate formula for the Laplace--Beltrami operator on the standard `a = 0` model
`SemidirectR2R (solMatrix 0)`: `Δ u = e^{2z} u_{xx} + e^{-2z} u_{yy} + u_{zz}`. -/
theorem solMatrixZero_laplaceBeltrami_coord
    {u : TauCeti.SemidirectR2R (solMatrix 0) → ℝ} {U : E3 → ℝ}
    (hu : ∀ q, u q = U (TauCeti.SemidirectR2R.toVec (solMatrix 0) q))
    {p : TauCeti.SemidirectR2R (solMatrix 0)}
    (hU : ContDiffAt ℝ 2 U (TauCeti.SemidirectR2R.toVec (solMatrix 0) p)) :
    let x₀ := TauCeti.SemidirectR2R.toVec (solMatrix 0) p
    let e₀ := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    let e₁ := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
    let e₂ := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
    TauCeti.Manifold.laplaceBeltrami J3 u p =
      Real.exp (2 * p.z) * fderiv ℝ (fun x ↦ fderiv ℝ U x e₀) x₀ e₀ +
        Real.exp (-2 * p.z) * fderiv ℝ (fun x ↦ fderiv ℝ U x e₁) x₀ e₁ +
        fderiv ℝ (fun x ↦ fderiv ℝ U x e₂) x₀ e₂ := by
  dsimp only
  simpa using solMatrix_laplaceBeltrami_coord 0 hu hU

private def projYZCLM : E3 →L[ℝ] P2 :=
  (LinearMap.mk
    (AddHom.mk (fun v : E3 ↦ WithLp.toLp 2 (v 1, v 2)) (fun _ _ ↦ rfl))
    (fun _ _ ↦ rfl)).toContinuousLinearMap

private lemma projYZCLM_apply (v : E3) : projYZCLM v = WithLp.toLp 2 (v 1, v 2) := rfl

private lemma projYZCLM_toVec {A : Matrix (Fin 2) (Fin 2) ℝ} (q : TauCeti.SemidirectR2R A) :
    projYZCLM (TauCeti.SemidirectR2R.toVec A q) = WithLp.toLp 2 (q.y, q.z) := by
  rw [← TauCeti.SemidirectR2R.mk_x_y_z q, TauCeti.SemidirectR2R.toVec_mk,
    TauCeti.SemidirectR2R.y_mk, TauCeti.SemidirectR2R.z_mk]
  rfl

/-- On an `x`-independent `C²` function `u(x, y, z) = F(y, z)`, the Laplace--Beltrami operator on
`SemidirectR2R (solMatrix a)` reduces to `e^{-2z} F_{yy} + F_{zz}` independently of `a`. -/
theorem solMatrix_laplaceBeltrami_of_x_indep (a : ℝ) {F : P2 → ℝ}
    {p : TauCeti.SemidirectR2R (solMatrix a)}
    (hF : ContDiffAt ℝ 2 F (WithLp.toLp 2 (p.y, p.z))) :
    TauCeti.Manifold.laplaceBeltrami J3
        (fun q : TauCeti.SemidirectR2R (solMatrix a) ↦ F (WithLp.toLp 2 (q.y, q.z))) p =
      Real.exp (-2 * p.z) *
          fderiv ℝ (fun r : P2 ↦ fderiv ℝ F r (WithLp.toLp 2 (1, 0)))
            (WithLp.toLp 2 (p.y, p.z)) (WithLp.toLp 2 (1, 0)) +
        fderiv ℝ (fun r : P2 ↦ fderiv ℝ F r (WithLp.toLp 2 (0, 1)))
          (WithLp.toLp 2 (p.y, p.z)) (WithLp.toLp 2 (0, 1)) := by
  let U : E3 → ℝ := F ∘ projYZCLM
  set x₀ := TauCeti.SemidirectR2R.toVec (solMatrix a) p
  set r₀ : P2 := WithLp.toLp 2 (p.y, p.z)
  have hpx₀ : projYZCLM x₀ = r₀ := projYZCLM_toVec p
  have hU : ContDiffAt ℝ 2 U x₀ := by
    rw [← hpx₀] at hF
    exact hF.comp x₀ projYZCLM.contDiff.contDiffAt
  have hu : ∀ q : TauCeti.SemidirectR2R (solMatrix a),
      F (WithLp.toLp 2 (q.y, q.z)) = U (TauCeti.SemidirectR2R.toVec (solMatrix a) q) := fun q ↦ by
    simp [U, projYZCLM_toVec]
  rw [solMatrix_laplaceBeltrami_coord a hu hU]
  have hevF : ∀ᶠ r in 𝓝 r₀, DifferentiableAt ℝ F r :=
    (hF.eventually (by norm_num)).mono fun _ hr ↦ hr.differentiableAt (by norm_num)
  have hcd1F : ContDiffAt ℝ 1 (fderiv ℝ F) r₀ := by
    simpa using hF.fderiv_right (m := 1) (by norm_num)
  have hderiv_comp (v : E3) :
      fderiv ℝ (fun x : E3 ↦ fderiv ℝ U x v) x₀ =
        (fderiv ℝ (fun r : P2 ↦ fderiv ℝ F r (projYZCLM v)) r₀).comp projYZCLM := by
    have hev : (fun x : E3 ↦ fderiv ℝ U x v) =ᶠ[𝓝 x₀]
        fun x : E3 ↦ fderiv ℝ F (projYZCLM x) (projYZCLM v) := by
      have hct : ContinuousAt projYZCLM x₀ := projYZCLM.continuous.continuousAt
      rw [← hpx₀] at hevF
      filter_upwards [hct.eventually hevF] with x hx
      rw [(hx.hasFDerivAt.comp x projYZCLM.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
    rw [hev.fderiv_eq]
    have hd : DifferentiableAt ℝ (fun r : P2 ↦ fderiv ℝ F r (projYZCLM v)) r₀ :=
      (ContinuousLinearMap.apply ℝ ℝ (projYZCLM v)).differentiableAt.comp r₀
        (hcd1F.differentiableAt one_ne_zero)
    rw [← hpx₀] at hd
    have hcomp := (hd.hasFDerivAt.comp x₀ projYZCLM.hasFDerivAt).fderiv
    change fderiv ℝ (fun x : E3 ↦ fderiv ℝ F (projYZCLM x) (projYZCLM v)) x₀ = _ at hcomp
    rw [hcomp, hpx₀]
  have he0 : projYZCLM (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 0 := by
    apply (WithLp.ext_iff 2).2; ext <;> simp [projYZCLM_apply]
  have he1 : projYZCLM (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) = WithLp.toLp 2 (1, 0) := by
    apply (WithLp.ext_iff 2).2; ext <;> simp [projYZCLM_apply]
  have he2 : projYZCLM (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = WithLp.toLp 2 (0, 1) := by
    apply (WithLp.ext_iff 2).2; ext <;> simp [projYZCLM_apply]
  have hzero0 : ∀ w : E3,
      fderiv ℝ (fun x : E3 ↦ fderiv ℝ U x (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) x₀ w = 0 :=
    fun w ↦ by
      rw [hderiv_comp, he0]
      simp
  rw [hzero0, hzero0, hderiv_comp, hderiv_comp]
  simp only [ContinuousLinearMap.comp_apply, he1, he2, mul_zero, zero_add]

/-- The Laplace--Beltrami operator of an `x`-independent `C²` function on
`SemidirectR2R (solMatrix a)` agrees with its Laplace--Beltrami operator on the `a = 0` model. -/
theorem solMatrix_laplaceBeltrami_of_x_indep_eq_zero (a : ℝ) {F : P2 → ℝ}
    {p : TauCeti.SemidirectR2R (solMatrix a)}
    (hF : ContDiffAt ℝ 2 F (WithLp.toLp 2 (p.y, p.z))) :
    TauCeti.Manifold.laplaceBeltrami J3
        (fun q : TauCeti.SemidirectR2R (solMatrix a) ↦ F (WithLp.toLp 2 (q.y, q.z))) p =
      TauCeti.Manifold.laplaceBeltrami J3
        (fun q : TauCeti.SemidirectR2R (solMatrix 0) ↦ F (WithLp.toLp 2 (q.y, q.z)))
        (TauCeti.SemidirectR2R.mk p.x p.y p.z) := by
  rw [solMatrix_laplaceBeltrami_of_x_indep a hF,
    solMatrix_laplaceBeltrami_of_x_indep 0 (p := TauCeti.SemidirectR2R.mk p.x p.y p.z)
      (by simpa using hF)]
  simp

/-! ### Part 3: Killing group `Γ`, slice submanifold `M`, and Riemannian submersion -/

/-- The 1-parameter Killing isometry group `Γ = {(x, y, z) ↦ (x + t, y, z)}` on
`SemidirectR2R (solMatrix 0)`, realized as left translation by `(t, 0, 0)`. -/
def gammaAction (t : ℝ) : TauCeti.Isom J3 (TauCeti.SemidirectR2R (solMatrix 0)) :=
  TauCeti.SemidirectR2R.mulLeftIsom (solMatrix 0) (TauCeti.SemidirectR2R.mk t 0 0)

/-- Definitional formula for `gammaAction`. -/
theorem gammaAction_def (t : ℝ) :
    gammaAction t =
      TauCeti.SemidirectR2R.mulLeftIsom (solMatrix 0) (TauCeti.SemidirectR2R.mk t 0 0) := by rfl

/-- Coordinate action of `gammaAction t`: `(x, y, z) ↦ (x + t, y, z)`. -/
@[simp] theorem gammaAction_apply (t : ℝ) (p : TauCeti.SemidirectR2R (solMatrix 0)) :
    gammaAction t p = TauCeti.SemidirectR2R.mk (p.x + t) p.y p.z := by
  rw [gammaAction_def, TauCeti.SemidirectR2R.mulLeftIsom_apply]
  apply TauCeti.SemidirectR2R.ext
  · simp [solMatrix_mul_x, add_comm]
  · simp [solMatrix_mul_y]
  · simp

/-- Group homomorphism law for the 1-parameter isometry family `gammaAction`. -/
theorem gammaAction_add (s t : ℝ) : gammaAction (s + t) = gammaAction s * gammaAction t := by
  rw [gammaAction_def, gammaAction_def, gammaAction_def, ← map_mul]
  congr 1
  apply TauCeti.SemidirectR2R.ext
  · simp [solMatrix_mul_x]
  · simp [solMatrix_mul_y]
  · simp

/-- Identity element of the 1-parameter isometry family `gammaAction`. -/
theorem gammaAction_zero : gammaAction 0 = 1 := by
  rw [gammaAction_def]
  have h1 : (TauCeti.SemidirectR2R.mk 0 0 0 : TauCeti.SemidirectR2R (solMatrix 0)) = 1 := by
    apply TauCeti.SemidirectR2R.ext <;> simp
  rw [h1, map_one]

/-- Embedding `(y, z) ↦ (0, y, z)` of the vertical slice `M` into `SemidirectR2R (solMatrix 0)`. -/
def sliceEmbed (q : P2) : TauCeti.SemidirectR2R (solMatrix 0) :=
  TauCeti.SemidirectR2R.mk 0 q.fst q.snd

/-- Definitional formula for `sliceEmbed`. -/
theorem sliceEmbed_def (q : P2) :
    sliceEmbed q = TauCeti.SemidirectR2R.mk 0 q.fst q.snd := by rfl

private def sliceEmbedCLM : P2 →L[ℝ] E3 :=
  (LinearMap.mk
    (AddHom.mk (fun q : P2 ↦ WithLp.toLp 2 ![0, q.fst, q.snd])
      (fun _ _ ↦ by ext i; fin_cases i <;> simp))
    (fun _ _ ↦ by ext i; fin_cases i <;> simp)).toContinuousLinearMap

private lemma sliceEmbedCLM_apply (q : P2) :
    sliceEmbedCLM q = WithLp.toLp 2 ![0, q.fst, q.snd] := rfl

private lemma sliceEmbed_eq_comp :
    sliceEmbed = (TauCeti.SemidirectR2R.toVecDiffeomorph (solMatrix 0)).symm ∘ sliceEmbedCLM := by
  funext q
  apply (TauCeti.SemidirectR2R.toVec (solMatrix 0)).injective
  rw [Function.comp_apply, TauCeti.SemidirectR2R.coe_toVecDiffeomorph_symm,
    Equiv.apply_symm_apply, sliceEmbed_def, TauCeti.SemidirectR2R.toVec_mk, sliceEmbedCLM_apply]

/-- The slice embedding `sliceEmbed` is smooth (`C^∞`). -/
theorem contMDiff_sliceEmbed : ContMDiff JH J3 ∞ sliceEmbed := by
  rw [sliceEmbed_eq_comp]
  exact (TauCeti.SemidirectR2R.toVecDiffeomorph (solMatrix 0)).symm.contMDiff.comp
    (sliceEmbedCLM.contDiff.contMDiff.of_le le_top)

private lemma tangentSpaceCastModel_mfderiv_sliceEmbed (q : P2) (v : TangentSpace JH q) :
    tangentSpaceCastModel J3 (sliceEmbed q) (mfderiv JH J3 sliceEmbed q v) =
      sliceEmbedCLM v := by
  rw [sliceEmbed_eq_comp]
  have h1 := mfderiv_comp_apply q
    ((TauCeti.SemidirectR2R.toVecDiffeomorph (solMatrix 0)).symm.mdifferentiable (by simp) _)
    sliceEmbedCLM.hasFDerivAt.hasMFDerivAt.mdifferentiableAt v
  dsimp only [Function.comp_apply] at h1 ⊢
  rw [h1, sliceEmbedCLM.hasFDerivAt.hasMFDerivAt.mfderiv]
  exact TauCeti.SemidirectR2R.tangentSpaceCastModel_mfderiv_toVecDiffeomorph_symm _ _

/-- The differential of `sliceEmbed` is injective at every point (it is an immersion). -/
theorem injective_mfderiv_sliceEmbed (q : P2) :
    Function.Injective (mfderiv JH J3 sliceEmbed q) := by
  intro v w hvw
  have h := congrArg (tangentSpaceCastModel J3 (sliceEmbed q)) hvw
  rw [tangentSpaceCastModel_mfderiv_sliceEmbed, tangentSpaceCastModel_mfderiv_sliceEmbed] at h
  apply (WithLp.ext_iff 2).2
  apply Prod.ext
  · exact congrArg (fun u : E3 ↦ u 1) h
  · exact congrArg (fun u : E3 ↦ u 2) h

/-- The ambient pullback Riemannian metric `e^{2z} dy² + dz²` induced on the vertical slice
`M = {(0, y, z)}`. -/
def solSliceMetric :
    Bundle.ContMDiffRiemannianMetric JH ∞ P2 (fun q : P2 ↦ TangentSpace JH q) :=
  ((TauCeti.SemidirectR2R.riemannianMetric (solMatrix 0)).ofLE (by simp)).pullback sliceEmbed
    (by simpa using contMDiff_sliceEmbed) injective_mfderiv_sliceEmbed

private lemma solSliceMetric_inner_eq (r : P2) (v w : TangentSpace JH r) :
    solSliceMetric.inner r v w =
      inner ℝ (mfderiv JH J3 sliceEmbed r v) (mfderiv JH J3 sliceEmbed r w) := by
  rw [solSliceMetric, Bundle.ContMDiffRiemannianMetric.pullback_inner,
    Bundle.ContMDiffRiemannianMetric.ofLE_inner]
  rfl

/-- The slice submanifold `M = {(0, y, z) ∈ Sol_3}` endowed with its induced Riemannian metric. -/
abbrev SolSlice : Type := TauCeti.WithMetric solSliceMetric

private lemma tangentSpaceCastModel_solSlice_eq (q : SolSlice) (v : TangentSpace JH q) :
    tangentSpaceCastModel JH q v = mfderiv JH JH TauCeti.WithMetric.ofWithMetric q v := by
  rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
  rfl

/-- Exact coordinate expression for the induced Riemannian metric on `SolSlice`:
`ds² = e^{2z} dy² + dz²`. -/
theorem solSlice_inner_coord (q : SolSlice) (v w : TangentSpace JH q) :
    inner ℝ v w =
      Real.exp (2 * q.ofWithMetric.snd) * (tangentSpaceCastModel JH q v).fst *
          (tangentSpaceCastModel JH q w).fst +
        (tangentSpaceCastModel JH q v).snd * (tangentSpaceCastModel JH q w).snd := by
  rw [TauCeti.WithMetric.inner_def]
  change solSliceMetric.inner q.ofWithMetric
    (mfderiv JH JH TauCeti.WithMetric.ofWithMetric q v)
    (mfderiv JH JH TauCeti.WithMetric.ofWithMetric q w) = _
  rw [solSliceMetric_inner_eq, solMatrix_inner_coord, tangentSpaceCastModel_mfderiv_sliceEmbed,
    tangentSpaceCastModel_mfderiv_sliceEmbed, ← tangentSpaceCastModel_solSlice_eq,
    ← tangentSpaceCastModel_solSlice_eq]
  simp [sliceEmbed_def, sliceEmbedCLM_apply]

private def sliceToHypCoord (r : P2) : P2 := WithLp.toLp 2 (r.fst, Real.exp (-r.snd))

private def sliceToHypDeriv (r : P2) : P2 →L[ℝ] P2 :=
  (LinearMap.mk
    (AddHom.mk (fun u : P2 ↦ WithLp.toLp 2 (u.fst, -(Real.exp (-r.snd)) * u.snd))
      (fun _ _ ↦ by apply (WithLp.ext_iff 2).2; ext <;> simp [mul_add]))
    (fun _ _ ↦ by apply (WithLp.ext_iff 2).2; ext <;> simp; ring)).toContinuousLinearMap

private lemma sliceToHypDeriv_apply (r u : P2) :
    sliceToHypDeriv r u = WithLp.toLp 2 (u.fst, -(Real.exp (-r.snd)) * u.snd) := rfl

private lemma hasFDerivAt_sliceToHypCoord (r : P2) :
    HasFDerivAt sliceToHypCoord (sliceToHypDeriv r) r := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-(Real.exp (-r.snd))) r.snd := by
    simpa using (hasDerivAt_neg r.snd).exp
  have h2 : HasFDerivAt (fun s : P2 ↦ Real.exp (-s.snd))
      ((-(Real.exp (-r.snd))) • WithLp.sndL 2 ℝ ℝ ℝ) r :=
    hexp.comp_hasFDerivAt r (WithLp.sndL 2 ℝ ℝ ℝ).hasFDerivAt
  have hpair := (WithLp.fstL 2 ℝ ℝ ℝ).hasFDerivAt (x := r) |>.prodMk h2
  have hc := (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt.comp r hpair
  have hfun : ((WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).symm.toContinuousLinearEquiv ∘
      fun x : P2 ↦ ((WithLp.fstL 2 ℝ ℝ ℝ) x, Real.exp (-x.snd))) = sliceToHypCoord :=
    funext fun u ↦ rfl
  rw [hfun] at hc
  convert hc using 1
  ext u; simp [sliceToHypDeriv_apply]

private lemma contDiff_sliceToHypCoord : ContDiff ℝ ∞ sliceToHypCoord :=
  ((WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).symm.toContinuousLinearEquiv.contDiff.comp
    ((WithLp.fstL 2 ℝ ℝ ℝ).contDiff.prodMk
      (Real.contDiff_exp.comp (WithLp.sndL 2 ℝ ℝ ℝ).contDiff.neg))).of_le le_top

/-- Global Riemannian isometry `(0, y, z) ↦ (y, e^{-z})` between the vertical slice `SolSlice`
and the upper half-plane model `TauCeti.UpperHalfSpace ℝ` of the hyperbolic plane. -/
def solSliceIsoHyp : TauCeti.RiemannianIsometry JH JH SolSlice H2 where
  toFun q := hypMk q.ofWithMetric.fst (Real.exp (-q.ofWithMetric.snd)) (Real.exp_pos _)
  invFun x :=
    TauCeti.WithMetric.toWithMetric solSliceMetric
      (WithLp.toLp 2 ((x : P2).fst, -Real.log (TauCeti.UpperHalfSpace.height x)))
  left_inv q := by
    simp only [coe_hypMk, height_hypMk, Real.log_exp, neg_neg]
    apply TauCeti.WithMetric.ext
    apply (WithLp.ext_iff 2).2
    rfl
  right_inv x := by
    apply TauCeti.UpperHalfSpace.ext_fst_height
    · simp
    · simp [Real.exp_log (TauCeti.UpperHalfSpace.height_pos x)]
  contMDiff_toFun := by
    refine TauCeti.UpperHalfSpace.contMDiff_coe_comp_iff.mp ?_
    change ContMDiff JH JH ∞ (fun q : SolSlice ↦
      (hypMk q.ofWithMetric.fst (Real.exp (-q.ofWithMetric.snd)) (Real.exp_pos _) : P2))
    have hcomp : (fun q : SolSlice ↦
        (hypMk q.ofWithMetric.fst (Real.exp (-q.ofWithMetric.snd)) (Real.exp_pos _) : P2)) =
        sliceToHypCoord ∘ TauCeti.WithMetric.ofWithMetric := funext fun q ↦ by
      rw [Function.comp_apply, coe_hypMk]; rfl
    rw [hcomp]
    exact contDiff_sliceToHypCoord.contMDiff.comp TauCeti.WithMetric.contMDiff_ofWithMetric
  contMDiff_invFun := by
    let g : P2 → P2 := fun r ↦ WithLp.toLp 2 (r.fst, -Real.log r.snd)
    change ContMDiff JH JH ∞ (fun x : H2 ↦
      TauCeti.WithMetric.toWithMetric solSliceMetric
        (WithLp.toLp 2 ((x : P2).fst, -Real.log (TauCeti.UpperHalfSpace.height x))))
    have hcomp :
        (fun x : H2 ↦ TauCeti.WithMetric.toWithMetric solSliceMetric
          (WithLp.toLp 2 ((x : P2).fst, -Real.log (TauCeti.UpperHalfSpace.height x)))) =
        TauCeti.WithMetric.toWithMetric solSliceMetric ∘ g ∘ TauCeti.UpperHalfSpace.coe :=
      funext fun x ↦ by simp [g]
    rw [hcomp]
    refine TauCeti.WithMetric.contMDiff_toWithMetric.comp fun x ↦ ?_
    have hne : (WithLp.sndL 2 ℝ ℝ ℝ) (x : P2) ≠ 0 := by
      simp only [WithLp.sndL_apply, TauCeti.UpperHalfSpace.snd_coe]
      exact (TauCeti.UpperHalfSpace.height_pos x).ne'
    have hg : ContDiffAt ℝ ∞ g (x : P2) :=
      ((WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.of_le
        le_top).comp (x : P2)
          ((WithLp.fstL 2 ℝ ℝ ℝ).contDiff.contDiffAt.prodMk
            (((Real.contDiffAt_log.mpr hne).comp (x : P2)
              (WithLp.sndL 2 ℝ ℝ ℝ).contDiff.contDiffAt).neg))
    exact hg.contMDiffAt.comp x (TauCeti.UpperHalfSpace.contMDiff_coe.of_le le_top x)
  inner_mfderiv' q v w := by
    let f : SolSlice → H2 := fun r ↦
      hypMk r.ofWithMetric.fst (Real.exp (-r.ofWithMetric.snd)) (Real.exp_pos _)
    have hmf (u : TangentSpace JH q) :
        tangentSpaceCastModel JH (f q) (mfderiv JH JH f q u) =
          sliceToHypDeriv q.ofWithMetric (tangentSpaceCastModel JH q u) := by
      have hf_cmd : ContMDiff JH JH ∞ f :=
        TauCeti.UpperHalfSpace.contMDiff_coe_comp_iff.mp <| by
          have hc : TauCeti.UpperHalfSpace.coe ∘ f =
              sliceToHypCoord ∘ TauCeti.WithMetric.ofWithMetric := funext fun r ↦ by
            simp [f, sliceToHypCoord]
          rw [hc]
          exact contDiff_sliceToHypCoord.contMDiff.comp TauCeti.WithMetric.contMDiff_ofWithMetric
      have hcoe_mv : ∀ (x : H2) (z : TangentSpace JH x),
          mfderiv JH JH (TauCeti.UpperHalfSpace.coe : H2 → P2) x z =
            tangentSpaceCastModel JH x z := fun x z ↦ by
        rw [← mvfderiv_apply_eq_mfderiv_apply]
        exact TauCeti.mvfderiv_apply_of_eventuallyEq_extChartAt
          (Filter.Eventually.of_forall fun y ↦ by simp [extChartAt]) z
      rw [← hcoe_mv (f q), ← mfderiv_comp_apply q
        (TauCeti.UpperHalfSpace.contMDiff_coe.mdifferentiableAt (by simp))
        (hf_cmd.mdifferentiable (by simp) q) u]
      have hcomp : TauCeti.UpperHalfSpace.coe ∘ f =
          sliceToHypCoord ∘ TauCeti.WithMetric.ofWithMetric := funext fun r ↦ by
        simp [f, sliceToHypCoord]
      rw [hcomp, mfderiv_comp_apply q
        (hasFDerivAt_sliceToHypCoord q.ofWithMetric).hasMFDerivAt.mdifferentiableAt
        (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric q).mdifferentiableAt u,
        (hasFDerivAt_sliceToHypCoord q.ofWithMetric).hasMFDerivAt.mfderiv,
        tangentSpaceCastModel_solSlice_eq]
      rfl
    change inner ℝ (mfderiv JH JH f q v) (mfderiv JH JH f q w) = inner ℝ v w
    rw [TauCeti.UpperHalfSpace.inner_def, hmf v, hmf w, solSlice_inner_coord]
    simp only [f, height_hypMk, WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial]
    have hvf : (sliceToHypDeriv q.ofWithMetric (tangentSpaceCastModel JH q v)).ofLp.1 =
        (tangentSpaceCastModel JH q v).fst := rfl
    have hvs : (sliceToHypDeriv q.ofWithMetric (tangentSpaceCastModel JH q v)).ofLp.2 =
        -(Real.exp (-q.ofWithMetric.snd)) * (tangentSpaceCastModel JH q v).snd := rfl
    have hwf : (sliceToHypDeriv q.ofWithMetric (tangentSpaceCastModel JH q w)).ofLp.1 =
        (tangentSpaceCastModel JH q w).fst := rfl
    have hws : (sliceToHypDeriv q.ofWithMetric (tangentSpaceCastModel JH q w)).ofLp.2 =
        -(Real.exp (-q.ofWithMetric.snd)) * (tangentSpaceCastModel JH q w).snd := rfl
    rw [hvf, hvs, hwf, hws]
    have hne : Real.exp (-q.ofWithMetric.snd) ≠ 0 := (Real.exp_pos _).ne'
    have hexp : Real.exp (2 * q.ofWithMetric.snd) * Real.exp (-q.ofWithMetric.snd) ^ 2 = 1 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]
      convert Real.exp_zero using 2; ring
    field_simp [hne]
    rw [mul_comm q.ofWithMetric.snd 2]
    linear_combination
      (tangentSpaceCastModel JH q v).fst * (tangentSpaceCastModel JH q w).fst * hexp.symm

/-- Formula for `solSliceIsoHyp`. -/
@[simp] theorem solSliceIsoHyp_apply (q : SolSlice) :
    solSliceIsoHyp q =
      hypMk q.ofWithMetric.fst (Real.exp (-q.ofWithMetric.snd)) (Real.exp_pos _) := by rfl

/-- Coordinate formula for `solSliceIsoHyp` in `WithLp 2 (ℝ × ℝ)`. -/
theorem coe_solSliceIsoHyp_apply (q : SolSlice) :
    (solSliceIsoHyp q : P2) =
      WithLp.toLp 2 (q.ofWithMetric.fst, Real.exp (-q.ofWithMetric.snd)) := by
  simp

/-- Formula for the inverse `solSliceIsoHyp.symm`. -/
@[simp] theorem solSliceIsoHyp_symm_apply (x : H2) :
    solSliceIsoHyp.symm x =
      TauCeti.WithMetric.toWithMetric solSliceMetric
        (WithLp.toLp 2 ((x : P2).fst, -Real.log (TauCeti.UpperHalfSpace.height x))) := by
  rw [TauCeti.RiemannianIsometry.coe_symm]; rfl

/-- The coordinate projection `π(x, y, z) = (0, y, z)` from `SemidirectR2R (solMatrix 0)` onto
the Riemannian slice `SolSlice`. -/
def projSlice (p : TauCeti.SemidirectR2R (solMatrix 0)) : SolSlice :=
  TauCeti.WithMetric.toWithMetric solSliceMetric (WithLp.toLp 2 (p.y, p.z))

/-- Definitional formula for `projSlice`. -/
theorem projSlice_def (p : TauCeti.SemidirectR2R (solMatrix 0)) :
    projSlice p = TauCeti.WithMetric.toWithMetric solSliceMetric (WithLp.toLp 2 (p.y, p.z)) := by
  rfl

private lemma projSlice_eq_comp :
    projSlice = TauCeti.WithMetric.toWithMetric solSliceMetric ∘ projYZCLM ∘
      TauCeti.SemidirectR2R.toVecDiffeomorph (solMatrix 0) :=
  funext fun p ↦ by
    rw [projSlice_def, Function.comp_apply, Function.comp_apply,
      TauCeti.SemidirectR2R.coe_toVecDiffeomorph, projYZCLM_toVec]

private lemma contMDiff_projSlice : ContMDiff J3 JH ∞ projSlice := by
  rw [projSlice_eq_comp]
  exact (TauCeti.WithMetric.contMDiff_toWithMetric.comp
    (projYZCLM.contDiff.contMDiff.of_le le_top)).comp
    (TauCeti.SemidirectR2R.toVecDiffeomorph (solMatrix 0)).contMDiff

private lemma tangentSpaceCastModel_mfderiv_projSlice
    (p : TauCeti.SemidirectR2R (solMatrix 0)) (v : TangentSpace J3 p) :
    tangentSpaceCastModel JH (projSlice p) (mfderiv J3 JH projSlice p v) =
      projYZCLM (tangentSpaceCastModel J3 p v) := by
  rw [projSlice_eq_comp]
  have hmd1 : MDifferentiableAt J3 J3 (TauCeti.SemidirectR2R.toVecDiffeomorph (solMatrix 0)) p :=
    (TauCeti.SemidirectR2R.toVecDiffeomorph (solMatrix 0)).mdifferentiable (by simp) p
  have hmd2 : MDifferentiableAt J3 JH projYZCLM
      (TauCeti.SemidirectR2R.toVecDiffeomorph (solMatrix 0) p) :=
    projYZCLM.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  have hmd3 : MDifferentiableAt JH JH (TauCeti.WithMetric.toWithMetric solSliceMetric)
      (projYZCLM (TauCeti.SemidirectR2R.toVecDiffeomorph (solMatrix 0) p)) :=
    (TauCeti.WithMetric.hasMFDerivAt_toWithMetric _).mdifferentiableAt
  have h1 := mfderiv_comp_apply p hmd3 (hmd2.comp p hmd1) v
  have h2 := mfderiv_comp_apply p hmd2 hmd1 v
  dsimp only [Function.comp_apply] at h1 ⊢
  rw [tangentSpaceCastModel_solSlice_eq, h1, h2,
    TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
    projYZCLM.hasFDerivAt.hasMFDerivAt.mfderiv,
    TauCeti.SemidirectR2R.mfderiv_toVecDiffeomorph]
  rfl

private lemma surjective_mfderiv_projSlice (p : TauCeti.SemidirectR2R (solMatrix 0)) :
    Function.Surjective (mfderiv J3 JH projSlice p) := by
  intro w
  refine ⟨(tangentSpaceCastModel J3 p).symm
      (sliceEmbedCLM (tangentSpaceCastModel JH (projSlice p) w)), ?_⟩
  apply (tangentSpaceCastModel JH (projSlice p)).injective
  rw [tangentSpaceCastModel_mfderiv_projSlice, ContinuousLinearEquiv.apply_symm_apply]
  apply (WithLp.ext_iff 2).2; ext <;> simp [projYZCLM_apply, sliceEmbedCLM_apply]

/-- The projection `π : SemidirectR2R (solMatrix 0) → SolSlice` is a Riemannian submersion. -/
theorem isRiemannianSubmersion_projSlice :
    TauCeti.IsRiemannianSubmersion J3 JH projSlice where
  isSubmersion :=
    (contMDiff_projSlice.isSubmersionOfComplement_of_surjective_mfderiv (by simp)
      surjective_mfderiv_projSlice).isSubmersion
  norm_mfderiv p v hv := by
    let e0v : TangentSpace J3 p :=
      (tangentSpaceCastModel J3 p).symm (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    have he0_ker : e0v ∈ (mfderiv J3 JH projSlice p).ker := by
      rw [LinearMap.mem_ker]
      apply (tangentSpaceCastModel JH (projSlice p)).injective
      change tangentSpaceCastModel JH (projSlice p) (mfderiv J3 JH projSlice p e0v) =
        tangentSpaceCastModel JH (projSlice p) 0
      rw [tangentSpaceCastModel_mfderiv_projSlice, map_zero]
      simp only [e0v, ContinuousLinearEquiv.apply_symm_apply]
      apply (WithLp.ext_iff 2).2; ext <;> simp [projYZCLM_apply]
    have horth : inner ℝ e0v v = 0 := hv e0v he0_ker
    rw [solMatrix_inner_coord] at horth
    have he0_0 : tangentSpaceCastModel J3 p e0v 0 = 1 := by
      simp [e0v, ContinuousLinearEquiv.apply_symm_apply]
    have he0_1 : tangentSpaceCastModel J3 p e0v 1 = 0 := by
      simp [e0v, ContinuousLinearEquiv.apply_symm_apply]
    have he0_2 : tangentSpaceCastModel J3 p e0v 2 = 0 := by
      simp [e0v, ContinuousLinearEquiv.apply_symm_apply]
    rw [he0_0, he0_1, he0_2] at horth
    simp only [mul_one, zero_mul, mul_zero, add_zero, sub_zero] at horth
    have hv0 : tangentSpaceCastModel J3 p v 0 = 0 := by
      rcases mul_eq_zero.mp horth with hexp | h0
      · exact absurd hexp (Real.exp_pos _).ne'
      · exact h0
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
    congr 1
    rw [solSlice_inner_coord, tangentSpaceCastModel_mfderiv_projSlice, solMatrix_inner_coord]
    simp [projSlice_def, projYZCLM_apply, hv0]

/-- The Riemannian submersion `P : SemidirectR2R (solMatrix 0) → ℍ²` defined as the composition
`solSliceIsoHyp ∘ projSlice`, sending `(x, y, z) ↦ (y, e^{-z})`. -/
def projHyp (p : TauCeti.SemidirectR2R (solMatrix 0)) : H2 := solSliceIsoHyp (projSlice p)

/-- Definitional formula for `projHyp`. -/
theorem projHyp_def (p : TauCeti.SemidirectR2R (solMatrix 0)) :
    projHyp p = solSliceIsoHyp (projSlice p) := by rfl

/-- Model-space coordinates of `projHyp p`: `(p.y, e^{-p.z})`. -/
@[simp] theorem coe_projHyp (p : TauCeti.SemidirectR2R (solMatrix 0)) :
    (projHyp p : P2) = WithLp.toLp 2 (p.y, Real.exp (-p.z)) := by
  rw [projHyp_def, coe_solSliceIsoHyp_apply, projSlice_def]
  rfl

/-- Height coordinate of `projHyp p`: `e^{-p.z}`. -/
@[simp] theorem height_projHyp (p : TauCeti.SemidirectR2R (solMatrix 0)) :
    TauCeti.UpperHalfSpace.height (projHyp p) = Real.exp (-p.z) := by
  rw [← TauCeti.UpperHalfSpace.snd_coe, coe_projHyp]
  rfl

/-- The map `P : SemidirectR2R (solMatrix 0) → ℍ²` is a Riemannian submersion. -/
theorem isRiemannianSubmersion_projHyp :
    TauCeti.IsRiemannianSubmersion J3 JH projHyp := by
  have hcomp : projHyp = solSliceIsoHyp ∘ projSlice := funext projHyp_def
  have hcmd : ContMDiff J3 JH ∞ projHyp := by
    rw [hcomp]
    exact solSliceIsoHyp.toDiffeomorph.contMDiff.comp contMDiff_projSlice
  have hmf (p : TauCeti.SemidirectR2R (solMatrix 0)) :
      mfderiv J3 JH projHyp p =
        (mfderiv JH JH solSliceIsoHyp (projSlice p)).comp (mfderiv J3 JH projSlice p) := by
    rw [hcomp]
    exact mfderiv_comp p (solSliceIsoHyp.mdifferentiableAt (projSlice p))
      (contMDiff_projSlice.mdifferentiable (by simp) p)
  refine ⟨(hcmd.isSubmersionOfComplement_of_surjective_mfderiv (by simp) fun p ↦ ?_).isSubmersion,
    fun p v hv ↦ ?_⟩
  · rw [hmf p]
    have hsurj : Function.Surjective (mfderiv JH JH solSliceIsoHyp (projSlice p)) := by
      have hid_comp : (⇑solSliceIsoHyp ∘ ⇑solSliceIsoHyp.symm : H2 → H2) = id :=
        funext solSliceIsoHyp.apply_symm_apply
      have hcomp_mf := mfderiv_comp (solSliceIsoHyp (projSlice p))
        (solSliceIsoHyp.mdifferentiableAt (solSliceIsoHyp.symm (solSliceIsoHyp (projSlice p))))
        (solSliceIsoHyp.symm.mdifferentiableAt (solSliceIsoHyp (projSlice p)))
      have hid_mf :
          mfderiv JH JH (⇑solSliceIsoHyp ∘ ⇑solSliceIsoHyp.symm) (solSliceIsoHyp (projSlice p)) =
            ContinuousLinearMap.id ℝ (TangentSpace JH (solSliceIsoHyp (projSlice p))) := by
        rw [hid_comp, mfderiv_id]
      have hsymm_eq : solSliceIsoHyp.symm (solSliceIsoHyp (projSlice p)) = projSlice p :=
        solSliceIsoHyp.symm_apply_apply (projSlice p)
      intro w
      have h0 := congrArg (fun L ↦ L w) (hid_mf.symm.trans hcomp_mf)
      dsimp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] at h0
      refine ⟨hsymm_eq ▸ mfderiv JH JH solSliceIsoHyp.symm (solSliceIsoHyp (projSlice p)) w, ?_⟩
      have htrans : ∀ (q : SolSlice) (hq : q = projSlice p)
          (u : TangentSpace JH (solSliceIsoHyp.symm (solSliceIsoHyp (projSlice p)))),
          mfderiv JH JH solSliceIsoHyp (projSlice p) (hq ▸ u) =
            mfderiv JH JH solSliceIsoHyp q u := by
        rintro _ rfl u; rfl
      rw [htrans _ hsymm_eq]
      exact h0.symm
    exact hsurj.comp (surjective_mfderiv_projSlice p)
  · have hker : (mfderiv J3 JH projHyp p).ker = (mfderiv J3 JH projSlice p).ker := by
      ext u
      rw [LinearMap.mem_ker, LinearMap.mem_ker, hmf p]
      change (mfderiv JH JH solSliceIsoHyp (projSlice p)) (mfderiv J3 JH projSlice p u) = 0 ↔
        mfderiv J3 JH projSlice p u = 0
      constructor
      · intro hu
        have hinv := congrArg (mfderiv JH JH solSliceIsoHyp.symm (solSliceIsoHyp (projSlice p))) hu
        rw [map_zero] at hinv
        have hid_comp : (⇑solSliceIsoHyp.symm ∘ ⇑solSliceIsoHyp : SolSlice → SolSlice) = id :=
          funext solSliceIsoHyp.symm_apply_apply
        have hcomp_mf := mfderiv_comp (projSlice p)
          (solSliceIsoHyp.symm.mdifferentiableAt (solSliceIsoHyp (projSlice p)))
          (solSliceIsoHyp.mdifferentiableAt (projSlice p))
        have hid_mf :
            mfderiv JH JH (⇑solSliceIsoHyp.symm ∘ ⇑solSliceIsoHyp) (projSlice p) =
              ContinuousLinearMap.id ℝ (TangentSpace JH (projSlice p)) := by
          rw [hid_comp, mfderiv_id]
        have h0 := congrArg (fun L ↦ L (mfderiv J3 JH projSlice p u)) (hid_mf.symm.trans hcomp_mf)
        dsimp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] at h0
        exact h0.trans hinv
      · intro hu; rw [hu, map_zero]
    rw [hmf p]
    change ‖mfderiv JH JH solSliceIsoHyp (projSlice p) (mfderiv J3 JH projSlice p v)‖ = ‖v‖
    rw [solSliceIsoHyp.norm_mfderiv]
    exact isRiemannianSubmersion_projSlice.norm_mfderiv p v (hker ▸ hv)

/-! ### Part 4: Fiber mean curvature, drift geodesics, and the drift PDE lift -/

/-- The mean curvature vector `H⃗ = (∇_{E₁} E₁)ᗮ` of the 1-dimensional `Γ`-orbits (the fibers of
`projSlice`) in `SemidirectR2R (solMatrix 0)`. -/
def fiberMeanCurvature (p : TauCeti.SemidirectR2R (solMatrix 0)) : TangentSpace J3 p :=
  (mfderiv J3 JH projSlice p).kerᗮ.starProjection
    (CovariantDerivative.leviCivitaConnection J3 (TauCeti.SemidirectR2R (solMatrix 0))
      (solFrame 0 0) p (solFrame 0 0 p))

/-- Definitional formula for `fiberMeanCurvature`. -/
theorem fiberMeanCurvature_def (p : TauCeti.SemidirectR2R (solMatrix 0)) :
    fiberMeanCurvature p =
      (mfderiv J3 JH projSlice p).kerᗮ.starProjection
        (CovariantDerivative.leviCivitaConnection J3 (TauCeti.SemidirectR2R (solMatrix 0))
          (solFrame 0 0) p (solFrame 0 0 p)) := by rfl

/-- The mean curvature vector of the `Γ`-orbits equals the vertical basis vector `E₃ = ∂_z`. -/
theorem fiberMeanCurvature_eq_E3 (p : TauCeti.SemidirectR2R (solMatrix 0)) :
    fiberMeanCurvature p = solFrame 0 2 p := by
  rw [fiberMeanCurvature_def, solMatrix_leviCivita_E0_E0, Submodule.starProjection_eq_self_iff]
  intro w hw
  rw [LinearMap.mem_ker] at hw
  have hproj : tangentSpaceCastModel JH (projSlice p) (mfderiv J3 JH projSlice p w) = 0 := by
    have hw' : mfderiv J3 JH projSlice p w = 0 := hw
    rw [hw', map_zero]
  rw [tangentSpaceCastModel_mfderiv_projSlice] at hproj
  have hw2 : tangentSpaceCastModel J3 p w 2 = 0 := by
    simpa [projYZCLM_apply] using congrArg (fun r : P2 ↦ r.snd) hproj
  rw [solMatrix_inner_coord, solFrame_def, solMatrix_mulInvariantVectorField_two]
  simp [hw2]

/-- The projected mean-curvature drift vector field `J = dπ(H⃗)` on the Riemannian slice
`SolSlice`. -/
def sliceDriftField (q : SolSlice) : TangentSpace JH q :=
  mfderiv J3 JH projSlice (sliceEmbed q.ofWithMetric)
    (fiberMeanCurvature (sliceEmbed q.ofWithMetric))

/-- Definitional formula for `sliceDriftField`. -/
theorem sliceDriftField_def (q : SolSlice) :
    sliceDriftField q =
      mfderiv J3 JH projSlice (sliceEmbed q.ofWithMetric)
        (fiberMeanCurvature (sliceEmbed q.ofWithMetric)) := by rfl

/-- On the slice submanifold `SolSlice`, the projected drift field is the unit vertical coordinate
field `∂_z`. -/
theorem sliceDriftField_eq_dz (q : SolSlice) :
    tangentSpaceCastModel JH q (sliceDriftField q) = WithLp.toLp 2 (0, 1) := by
  have hps : projSlice (sliceEmbed q.ofWithMetric) = q := by
    rw [projSlice_def, sliceEmbed_def]
    simp only [TauCeti.SemidirectR2R.y_mk, TauCeti.SemidirectR2R.z_mk]
    have hq : WithLp.toLp 2 (q.ofWithMetric.fst, q.ofWithMetric.snd) = q.ofWithMetric :=
      (WithLp.ext_iff 2).2 rfl
    rw [hq, TauCeti.WithMetric.toWithMetric_ofWithMetric]
  rw [sliceDriftField_def, fiberMeanCurvature_eq_E3]
  have h := tangentSpaceCastModel_mfderiv_projSlice (sliceEmbed q.ofWithMetric)
    (solFrame 0 2 (sliceEmbed q.ofWithMetric))
  rw [solFrame_def, solMatrix_mulInvariantVectorField_two] at h
  convert h using 1
  · congr 1
  · apply (WithLp.ext_iff 2).2; ext <;> simp [projYZCLM_apply]

/-- Pushing `fiberMeanCurvature` forward along `projHyp : Sol_3 → ℍ²` produces `hypDriftField`. -/
theorem mfderiv_projHyp_fiberMeanCurvature (p : TauCeti.SemidirectR2R (solMatrix 0)) :
    mfderiv J3 JH projHyp p (fiberMeanCurvature p) = hypDriftField (projHyp p) := by
  have hcomp : projHyp = solSliceIsoHyp ∘ projSlice := funext projHyp_def
  apply (tangentSpaceCastModel JH (projHyp p)).injective
  rw [hcomp, mfderiv_comp_apply p (solSliceIsoHyp.mdifferentiableAt (projSlice p))
    (contMDiff_projSlice.mdifferentiable (by simp) p)]
  have hcoe_mv : ∀ (x : H2) (z : TangentSpace JH x),
      mfderiv JH JH (TauCeti.UpperHalfSpace.coe : H2 → P2) x z =
        tangentSpaceCastModel JH x z := fun x z ↦ by
    rw [← mvfderiv_apply_eq_mfderiv_apply]
    exact TauCeti.mvfderiv_apply_of_eventuallyEq_extChartAt
      (Filter.Eventually.of_forall fun y ↦ by simp [extChartAt]) z
  have h1 := mfderiv_comp_apply (projSlice p)
    (TauCeti.UpperHalfSpace.contMDiff_coe.mdifferentiableAt (by simp))
    (solSliceIsoHyp.mdifferentiableAt (projSlice p))
    (mfderiv J3 JH projSlice p (fiberMeanCurvature p))
  rw [← hcoe_mv]
  have hc : (TauCeti.UpperHalfSpace.coe ∘ ⇑solSliceIsoHyp : SolSlice → P2) =
      sliceToHypCoord ∘ TauCeti.WithMetric.ofWithMetric := funext fun r ↦ by
    simp [sliceToHypCoord]
  have hcomp_mf := congrArg
    (fun φ : SolSlice → P2 ↦ mfderiv JH JH φ (projSlice p)
      (mfderiv J3 JH projSlice p (fiberMeanCurvature p))) hc
  change mfderiv JH JH TauCeti.UpperHalfSpace.coe (solSliceIsoHyp (projSlice p)) _ = _
  dsimp only [Function.comp_apply] at h1 hcomp_mf ⊢
  rw [← h1, hcomp_mf, mfderiv_comp_apply (projSlice p)
    (hasFDerivAt_sliceToHypCoord (projSlice p).ofWithMetric).hasMFDerivAt.mdifferentiableAt
    (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric (projSlice p)).mdifferentiableAt,
    (hasFDerivAt_sliceToHypCoord (projSlice p).ofWithMetric).hasMFDerivAt.mfderiv,
    ← tangentSpaceCastModel_solSlice_eq, tangentSpaceCastModel_mfderiv_projSlice,
    fiberMeanCurvature_eq_E3, solFrame_def, solMatrix_mulInvariantVectorField_two]
  rw [hypDriftField_def, map_smul, TauCeti.UpperHalfSpace.constantField_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  change sliceToHypDeriv (projSlice p).ofWithMetric
      (projYZCLM (WithLp.toLp 2 ![0, 0, 1])) =
    (-(TauCeti.UpperHalfSpace.height (solSliceIsoHyp (projSlice p)))) • WithLp.toLp 2 (0, 1)
  simp only [projSlice_def, TauCeti.WithMetric.ofWithMetric_toWithMetric, solSliceIsoHyp_apply,
    height_hypMk, sliceToHypDeriv_apply, projYZCLM_apply]
  apply (WithLp.ext_iff 2).2; ext <;> simp

/-- Vertical orbit `t ↦ (0, y₀, z₀ + t)` of `sliceDriftField` on `SolSlice`. -/
def sliceDriftOrbit (y₀ z₀ t : ℝ) : SolSlice :=
  TauCeti.WithMetric.toWithMetric solSliceMetric (WithLp.toLp 2 (y₀, z₀ + t))

/-- Definitional formula for `sliceDriftOrbit`. -/
theorem sliceDriftOrbit_def (y₀ z₀ t : ℝ) :
    sliceDriftOrbit y₀ z₀ t =
      TauCeti.WithMetric.toWithMetric solSliceMetric (WithLp.toLp 2 (y₀, z₀ + t)) := by rfl

/-- Under `solSliceIsoHyp`, vertical lines in `SolSlice` map to the vertical geodesic orbits
`hypDriftOrbit` in `ℍ²`. -/
theorem solSliceIsoHyp_sliceDriftOrbit (y₀ z₀ t : ℝ) :
    solSliceIsoHyp (sliceDriftOrbit y₀ z₀ t) =
      hypDriftOrbit y₀ (Real.exp (-z₀)) (Real.exp_pos _) t := by
  apply TauCeti.UpperHalfSpace.ext_fst_height
  · simp [sliceDriftOrbit_def]
  · simp only [sliceDriftOrbit_def, solSliceIsoHyp_apply, height_hypMk, height_hypDriftOrbit]
    change Real.exp (-(z₀ + t)) = Real.exp (-z₀) * Real.exp (-t)
    rw [← Real.exp_add]; congr 1; ring

/-- Each vertical line `t ↦ (0, y₀, z₀ + t)` is an integral curve of `sliceDriftField`. -/
theorem curveVelocity_sliceDriftOrbit (y₀ z₀ t : ℝ) :
    TauCeti.Manifold.curveVelocity JH (sliceDriftOrbit y₀ z₀) t =
      sliceDriftField (sliceDriftOrbit y₀ z₀ t) := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (WithLp.toLp 2 (y₀, z₀ + s) : P2))
      (WithLp.toLp 2 (0, 1)) t := by
    have hz : HasDerivAt (fun s : ℝ ↦ z₀ + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add z₀
    exact (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt
      t ((hasDerivAt_const t y₀).prodMk hz)
  have hcmd : ContMDiff 𝓘(ℝ, ℝ) JH ∞ (sliceDriftOrbit y₀ z₀) := by
    have hcomp : sliceDriftOrbit y₀ z₀ =
        TauCeti.WithMetric.toWithMetric solSliceMetric ∘
          fun s : ℝ ↦ (WithLp.toLp 2 (y₀, z₀ + s) : P2) := funext (sliceDriftOrbit_def y₀ z₀)
    rw [hcomp]
    exact TauCeti.WithMetric.contMDiff_toWithMetric.comp
      (((WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).symm.toContinuousLinearEquiv.contDiff.comp
        (contDiff_const.prodMk (contDiff_const.add contDiff_id))).contMDiff.of_le le_top)
  have hmap := TauCeti.Manifold.curveVelocityWithin_map (I := JH) (J := JH)
    (f := TauCeti.WithMetric.ofWithMetric) (γ := sliceDriftOrbit y₀ z₀) (s := Set.univ) (t := t)
    (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric _).mdifferentiableAt uniqueDiffWithinAt_univ
    (hcmd.mdifferentiable (by simp) t).mdifferentiableWithinAt
  rw [TauCeti.Manifold.curveVelocityWithin_of_mem_nhds Filter.univ_mem,
    TauCeti.Manifold.curveVelocityWithin_of_mem_nhds Filter.univ_mem,
    TauCeti.Manifold.curveVelocity_eq_deriv] at hmap
  apply (tangentSpaceCastModel JH (sliceDriftOrbit y₀ z₀ t)).injective
  rw [sliceDriftField_eq_dz, tangentSpaceCastModel_solSlice_eq, ← hmap]
  have hcomp : TauCeti.WithMetric.ofWithMetric ∘ sliceDriftOrbit y₀ z₀ =
      fun s : ℝ ↦ (WithLp.toLp 2 (y₀, z₀ + s) : P2) := funext fun s ↦ by
    rw [Function.comp_apply, sliceDriftOrbit_def, TauCeti.WithMetric.ofWithMetric_toWithMetric]
  rw [hcomp, hlin.deriv]

/-- Every vertical orbit `t ↦ (0, y₀, z₀ + t)` of `sliceDriftField` is a unit-speed geodesic of
`SolSlice`. -/
theorem isGeodesicCurve_sliceDriftOrbit (y₀ z₀ : ℝ) :
    TauCeti.Manifold.IsGeodesicCurve JH (sliceDriftOrbit y₀ z₀) := by
  rw [← solSliceIsoHyp.isGeodesicCurve_comp_iff]
  have hcomp : solSliceIsoHyp ∘ sliceDriftOrbit y₀ z₀ =
      hypDriftOrbit y₀ (Real.exp (-z₀)) (Real.exp_pos _) :=
    funext (solSliceIsoHyp_sliceDriftOrbit y₀ z₀)
  rw [hcomp]
  exact isGeodesicCurve_hypDriftOrbit y₀ (Real.exp (-z₀)) (Real.exp_pos _)

private lemma exists_coord_ext_of_contMDiff_H2 {v : H2 → ℝ} (hv : ContMDiff JH 𝓘(ℝ) 2 v)
    (x : H2) :
    ∃ V : P2 → ℝ, (∀ q : H2, v q = V (q : P2)) ∧ ContDiffAt ℝ 2 V (x : P2) := by
  classical
  let U := TauCeti.upperHalfSpaceOpens ℝ
  let V : P2 → ℝ := fun r ↦
    if hr : r ∈ U then v (TauCeti.UpperHalfSpace.mk r (TauCeti.mem_upperHalfSpaceOpens.mp hr))
    else 0
  have hV_eq : ∀ q : H2, v q = V (q : P2) := fun q ↦ by
    have hq : (q : P2) ∈ U := TauCeti.mem_upperHalfSpaceOpens.mpr (by
      rw [TauCeti.UpperHalfSpace.snd_coe]
      exact TauCeti.UpperHalfSpace.height_pos q)
    dsimp [V]
    split_ifs
    congr 1
    exact (TauCeti.UpperHalfSpace.mk_coe q).symm
  let g : U → ℝ := fun y ↦
    v (TauCeti.UpperHalfSpace.mk y.1 (TauCeti.mem_upperHalfSpaceOpens.mp y.2))
  have hxU : (x : P2) ∈ U := TauCeti.mem_upperHalfSpaceOpens.mpr (by
    rw [TauCeti.UpperHalfSpace.snd_coe]
    exact TauCeti.UpperHalfSpace.height_pos x)
  have hg : ContMDiffAt JH 𝓘(ℝ) 2 g ⟨(x : P2), hxU⟩ := by
    let ψ : U → H2 := fun y ↦
      TauCeti.UpperHalfSpace.mk y.1 (TauCeti.mem_upperHalfSpaceOpens.mp y.2)
    have hψ : ContMDiff JH JH ∞ ψ := by
      rw [← TauCeti.UpperHalfSpace.contMDiff_coe_comp_iff]
      have hc : TauCeti.UpperHalfSpace.coe ∘ ψ = Subtype.val := funext fun y ↦ by
        simp [ψ]
      rw [hc]
      exact contMDiff_subtype_val (U := U)
    exact (hv _).comp _ ((hψ _).of_le (by simp))
  have hV_cmd : ContMDiffAt JH 𝓘(ℝ) 2 V (x : P2) := by
    have hEq : Subtype.val.extend g (fun _ ↦ 0) = V := funext fun r ↦ by
      by_cases hr : r ∈ U
      · calc Subtype.val.extend g (fun _ ↦ 0) r
            = g ⟨r, hr⟩ := Subtype.val_injective.extend_apply g _ ⟨r, hr⟩
          _ = V r := by dsimp [V]; split_ifs; rfl
      · have hnot : r ∉ Set.range (Subtype.val : U → P2) := by
          rintro ⟨y, rfl⟩
          exact hr y.2
        rw [Function.extend_apply' _ _ _ hnot]
        dsimp [V]
        split_ifs
        rfl
    rw [← hEq]
    exact (TauCeti.contMDiffAt_extend_subtypeVal_iff (U := U) (fun _ ↦ 0)).mpr hg
  exact ⟨V, hV_eq, hV_cmd.contDiffAt⟩

/-- Lifting identity for the Riemannian submersion `projHyp : Sol_3 → ℍ²`: for every `C²` function
`v : ℍ² → ℝ`, `Δ(v ∘ P) = Δ v - ⟨∇ v, J⟩`. -/
theorem laplaceBeltrami_lift_eq_driftOperator {v : H2 → ℝ} (hv : ContMDiff JH 𝓘(ℝ) 2 v)
    (p : TauCeti.SemidirectR2R (solMatrix 0)) :
    TauCeti.Manifold.laplaceBeltrami J3 (v ∘ projHyp) p = driftOperator v (projHyp p) := by
  set x := projHyp p with hx_def
  obtain ⟨V, hV_eq, hV_cd⟩ := exists_coord_ext_of_contMDiff_H2 hv x
  let F : P2 → ℝ := fun r ↦ V (sliceToHypCoord r)
  have hlift : v ∘ projHyp =
      fun q : TauCeti.SemidirectR2R (solMatrix 0) ↦ F (WithLp.toLp 2 (q.y, q.z)) :=
    funext fun q ↦ by
      rw [Function.comp_apply, hV_eq (projHyp q), coe_projHyp]
      rfl
  set r₀ : P2 := WithLp.toLp 2 (p.y, p.z)
  have hr₀_map : sliceToHypCoord r₀ = (x : P2) := by
    rw [hx_def, coe_projHyp]; rfl
  have hF_cd : ContDiffAt ℝ 2 F r₀ :=
    (hr₀_map ▸ hV_cd).comp r₀ (contDiff_sliceToHypCoord.of_le (by simp)).contDiffAt
  have hcd1V : ContDiffAt ℝ 1 (fderiv ℝ V) (x : P2) := by
    simpa using hV_cd.fderiv_right (m := 1) (by norm_num)
  have hevV : ∀ᶠ r in 𝓝 (x : P2), DifferentiableAt ℝ V r :=
    (hV_cd.eventually (by norm_num)).mono fun _ hr ↦ hr.differentiableAt (by norm_num)
  have hF_y : fderiv ℝ (fun r : P2 ↦ fderiv ℝ F r (WithLp.toLp 2 (1, 0))) r₀
        (WithLp.toLp 2 (1, 0)) =
      fderiv ℝ (fun s : P2 ↦ fderiv ℝ V s (WithLp.toLp 2 (1, 0))) (x : P2)
        (WithLp.toLp 2 (1, 0)) := by
    have hev : (fun r : P2 ↦ fderiv ℝ F r (WithLp.toLp 2 (1, 0))) =ᶠ[𝓝 r₀]
        fun r : P2 ↦ fderiv ℝ V (sliceToHypCoord r) (WithLp.toLp 2 (1, 0)) := by
      have hcont : ContinuousAt sliceToHypCoord r₀ :=
        contDiff_sliceToHypCoord.continuous.continuousAt
      rw [← hr₀_map] at hevV
      filter_upwards [hcont.eventually hevV] with r hr
      have hcomp := (hr.hasFDerivAt.comp r (hasFDerivAt_sliceToHypCoord r)).fderiv
      change fderiv ℝ F r = (fderiv ℝ V (sliceToHypCoord r)).comp (sliceToHypDeriv r) at hcomp
      rw [hcomp, ContinuousLinearMap.comp_apply]
      congr 1
      apply (WithLp.ext_iff 2).2; ext <;> simp [sliceToHypDeriv_apply]
    rw [hev.fderiv_eq]
    have hcd1' : ContDiffAt ℝ 1 (fun s : P2 ↦ fderiv ℝ V s (WithLp.toLp 2 (1, 0))) (x : P2) :=
      hcd1V.clm_apply contDiffAt_const
    have hd : DifferentiableAt ℝ (fun s : P2 ↦ fderiv ℝ V s (WithLp.toLp 2 (1, 0))) (x : P2) :=
      hcd1'.differentiableAt one_ne_zero
    rw [← hr₀_map] at hd
    have hcomp := (hd.hasFDerivAt.comp r₀ (hasFDerivAt_sliceToHypCoord r₀)).fderiv
    change fderiv ℝ (fun r : P2 ↦ fderiv ℝ V (sliceToHypCoord r) (WithLp.toLp 2 (1, 0))) r₀ = _
      at hcomp
    rw [hcomp, ContinuousLinearMap.comp_apply, hr₀_map]
    congr 1
    apply (WithLp.ext_iff 2).2; ext <;> simp [sliceToHypDeriv_apply]
  have hF_z : fderiv ℝ (fun r : P2 ↦ fderiv ℝ F r (WithLp.toLp 2 (0, 1))) r₀
        (WithLp.toLp 2 (0, 1)) =
      Real.exp (-p.z) * fderiv ℝ V (x : P2) (WithLp.toLp 2 (0, 1)) +
        Real.exp (-2 * p.z) *
          fderiv ℝ (fun s : P2 ↦ fderiv ℝ V s (WithLp.toLp 2 (0, 1))) (x : P2)
            (WithLp.toLp 2 (0, 1)) := by
    have hev : (fun r : P2 ↦ fderiv ℝ F r (WithLp.toLp 2 (0, 1))) =ᶠ[𝓝 r₀]
        fun r : P2 ↦ (-(Real.exp (-r.snd))) *
          fderiv ℝ V (sliceToHypCoord r) (WithLp.toLp 2 (0, 1)) := by
      have hcont : ContinuousAt sliceToHypCoord r₀ :=
        contDiff_sliceToHypCoord.continuous.continuousAt
      rw [← hr₀_map] at hevV
      filter_upwards [hcont.eventually hevV] with r hr
      have hcomp := (hr.hasFDerivAt.comp r (hasFDerivAt_sliceToHypCoord r)).fderiv
      change fderiv ℝ F r = (fderiv ℝ V (sliceToHypCoord r)).comp (sliceToHypDeriv r) at hcomp
      rw [hcomp, ContinuousLinearMap.comp_apply]
      have hdv : sliceToHypDeriv r (WithLp.toLp 2 (0, 1)) =
          (-(Real.exp (-r.snd))) • WithLp.toLp 2 (0, 1) := by
        apply (WithLp.ext_iff 2).2; ext <;> simp [sliceToHypDeriv_apply]
      rw [hdv, map_smul, smul_eq_mul]
    rw [hev.fderiv_eq]
    have hneg_exp : HasDerivAt (fun t : ℝ ↦ -(Real.exp (-t))) (Real.exp (-r₀.snd)) r₀.snd := by
      simpa [neg_neg] using ((hasDerivAt_neg r₀.snd).exp).fun_neg
    have h1 : HasFDerivAt (fun r : P2 ↦ -(Real.exp (-r.snd)))
        (Real.exp (-r₀.snd) • WithLp.sndL 2 ℝ ℝ ℝ) r₀ :=
      hneg_exp.comp_hasFDerivAt r₀ (WithLp.sndL 2 ℝ ℝ ℝ).hasFDerivAt
    have hcd1' : ContDiffAt ℝ 1 (fun s : P2 ↦ fderiv ℝ V s (WithLp.toLp 2 (0, 1))) (x : P2) :=
      hcd1V.clm_apply contDiffAt_const
    have hdV : DifferentiableAt ℝ (fun s : P2 ↦ fderiv ℝ V s (WithLp.toLp 2 (0, 1))) (x : P2) :=
      hcd1'.differentiableAt one_ne_zero
    have h2 : HasFDerivAt (fun r : P2 ↦ fderiv ℝ V (sliceToHypCoord r) (WithLp.toLp 2 (0, 1)))
        ((fderiv ℝ (fun s : P2 ↦ fderiv ℝ V s (WithLp.toLp 2 (0, 1))) (x : P2)).comp
          (sliceToHypDeriv r₀)) r₀ := by
      rw [← hr₀_map] at hdV ⊢
      exact hdV.hasFDerivAt.comp r₀ (hasFDerivAt_sliceToHypCoord r₀)
    have hmul := (h1.fun_mul h2).fderiv
    rw [hmul]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      WithLp.sndL_apply, hr₀_map]
    have hdv0 : sliceToHypDeriv r₀ (WithLp.toLp 2 (0, 1)) =
        (-(Real.exp (-p.z))) • WithLp.toLp 2 (0, 1) := by
      apply (WithLp.ext_iff 2).2; ext <;> simp [sliceToHypDeriv_apply, r₀]
    rw [hdv0, map_smul, smul_eq_mul]
    have hexp2 : Real.exp (-p.z) * Real.exp (-p.z) = Real.exp (-2 * p.z) := by
      rw [← Real.exp_add]; congr 1; ring
    have hr0_z : r₀.snd = p.z := rfl
    rw [hr0_z]
    change -(Real.exp (-p.z)) * (-(Real.exp (-p.z)) *
          fderiv ℝ (fun s : P2 ↦ fderiv ℝ V s (WithLp.toLp 2 (0, 1))) (x : P2)
            (WithLp.toLp 2 (0, 1))) +
        fderiv ℝ V (x : P2) (WithLp.toLp 2 (0, 1)) * (Real.exp (-p.z) * 1) = _
    linear_combination
      fderiv ℝ (fun s : P2 ↦ fderiv ℝ V s (WithLp.toLp 2 (0, 1))) (x : P2) (WithLp.toLp 2 (0, 1)) *
        hexp2
  have hgrad_inner : inner ℝ (TauCeti.Manifold.mgradient JH v x) (hypDriftField x) =
      -(Real.exp (-p.z)) * fderiv ℝ V (x : P2) (WithLp.toLp 2 (0, 1)) := by
    rw [TauCeti.Manifold.inner_mgradient,
      show v = V ∘ TauCeti.UpperHalfSpace.coe from funext hV_eq,
      TauCeti.mvfderiv_comp_apply_of_differentiableAt (hV_cd.differentiableAt (by norm_num))
        (TauCeti.UpperHalfSpace.contMDiff_coe.mdifferentiableAt (by simp))]
    have hcoe_mv : mvfderiv JH (TauCeti.UpperHalfSpace.coe : H2 → P2) x (hypDriftField x) =
        tangentSpaceCastModel JH x (hypDriftField x) :=
      TauCeti.mvfderiv_apply_of_eventuallyEq_extChartAt
        (Filter.Eventually.of_forall fun y ↦ by simp [extChartAt]) (hypDriftField x)
    rw [hcoe_mv, hypDriftField_def, map_smul, TauCeti.UpperHalfSpace.constantField_apply,
      ContinuousLinearEquiv.apply_symm_apply, map_smul, smul_eq_mul, hx_def, height_projHyp]
  rw [hlift, solMatrix_laplaceBeltrami_of_x_indep 0 hF_cd, hF_y, hF_z,
    driftOperator_def, upperHalfSpace_laplaceBeltrami_eq hV_eq hV_cd, hgrad_inner,
    hx_def, height_projHyp]
  have hexp2 : Real.exp (-p.z) ^ 2 = Real.exp (-2 * p.z) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hexp2]; ring

/-- Equivalence `Δ(v ∘ P) = 0 ↔ Δ v - ⟨∇ v, J⟩ = 0` for `C²` functions on `ℍ²`. -/
theorem laplaceBeltrami_lift_eq_zero_iff {v : H2 → ℝ} (hv : ContMDiff JH 𝓘(ℝ) 2 v)
    (p : TauCeti.SemidirectR2R (solMatrix 0)) :
    TauCeti.Manifold.laplaceBeltrami J3 (v ∘ projHyp) p = 0 ↔
      driftOperator v (projHyp p) = 0 := by
  rw [laplaceBeltrami_lift_eq_driftOperator hv p]

/-- Projection `(x, y, z) ↦ (y, e^{-z})` from `SemidirectR2R (solMatrix a)` to `ℍ²` for general
parameter `a : ℝ`. -/
def projHypGen (a : ℝ) (p : TauCeti.SemidirectR2R (solMatrix a)) : H2 :=
  hypMk p.y (Real.exp (-p.z)) (Real.exp_pos _)

/-- Definitional formula for `projHypGen`. -/
theorem projHypGen_def (a : ℝ) (p : TauCeti.SemidirectR2R (solMatrix a)) :
    projHypGen a p = hypMk p.y (Real.exp (-p.z)) (Real.exp_pos _) := by rfl

/-- Model-space coordinates of `projHypGen a p`: `(p.y, e^{-p.z})`. -/
@[simp] theorem coe_projHypGen (a : ℝ) (p : TauCeti.SemidirectR2R (solMatrix a)) :
    (projHypGen a p : P2) = WithLp.toLp 2 (p.y, Real.exp (-p.z)) := by
  rw [projHypGen_def, coe_hypMk]

/-- Height coordinate of `projHypGen a p`: `e^{-p.z}`. -/
@[simp] theorem height_projHypGen (a : ℝ) (p : TauCeti.SemidirectR2R (solMatrix a)) :
    TauCeti.UpperHalfSpace.height (projHypGen a p) = Real.exp (-p.z) := by
  rw [projHypGen_def, height_hypMk]

/-- At `a = 0`, `projHypGen 0` agrees with the Riemannian submersion `projHyp`. -/
theorem projHypGen_zero (p : TauCeti.SemidirectR2R (solMatrix 0)) :
    projHypGen 0 p = projHyp p := by
  apply TauCeti.UpperHalfSpace.ext_fst_height <;> simp

/-- For every parameter `a : ℝ` and every `C²` function `v : ℍ² → ℝ`, the lift `v ∘ projHypGen a`
is `x`-independent and satisfies `Δ(v ∘ projHypGen a) = Δ v - ⟨∇ v, J⟩`. -/
theorem laplaceBeltrami_liftGen_eq_driftOperator (a : ℝ) {v : H2 → ℝ}
    (hv : ContMDiff JH 𝓘(ℝ) 2 v) (p : TauCeti.SemidirectR2R (solMatrix a)) :
    TauCeti.Manifold.laplaceBeltrami J3 (v ∘ projHypGen a) p =
      driftOperator v (projHypGen a p) := by
  set x := projHypGen a p with hx_def
  obtain ⟨V, hV_eq, hV_cd⟩ := exists_coord_ext_of_contMDiff_H2 hv x
  let F : P2 → ℝ := fun r ↦ V (sliceToHypCoord r)
  have hF_cd : ContDiffAt ℝ 2 F (WithLp.toLp 2 (p.y, p.z)) := by
    have hr : sliceToHypCoord (WithLp.toLp 2 (p.y, p.z)) = (x : P2) := by
      rw [hx_def, coe_projHypGen]; rfl
    exact (hr ▸ hV_cd).comp _ (contDiff_sliceToHypCoord.of_le (by simp)).contDiffAt
  have ha : v ∘ projHypGen a =
      fun q : TauCeti.SemidirectR2R (solMatrix a) ↦ F (WithLp.toLp 2 (q.y, q.z)) :=
    funext fun q ↦ by rw [Function.comp_apply, hV_eq, coe_projHypGen]; rfl
  have h0 : v ∘ projHyp =
      fun q : TauCeti.SemidirectR2R (solMatrix 0) ↦ F (WithLp.toLp 2 (q.y, q.z)) :=
    funext fun q ↦ by rw [Function.comp_apply, hV_eq, coe_projHyp]; rfl
  rw [ha, solMatrix_laplaceBeltrami_of_x_indep_eq_zero a hF_cd, ← h0,
    laplaceBeltrami_lift_eq_driftOperator hv]
  congr 1
  apply TauCeti.UpperHalfSpace.ext_fst_height
  · rw [coe_projHyp, hx_def, coe_projHypGen]
    simp
  · rw [height_projHyp, TauCeti.SemidirectR2R.z_mk, hx_def, height_projHypGen]

/-- Equivalence `Δ(v ∘ projHypGen a) = 0 ↔ Δ v - ⟨∇ v, J⟩ = 0` for arbitrary `a : ℝ`. -/
theorem laplaceBeltrami_liftGen_eq_zero_iff (a : ℝ) {v : H2 → ℝ}
    (hv : ContMDiff JH 𝓘(ℝ) 2 v) (p : TauCeti.SemidirectR2R (solMatrix a)) :
    TauCeti.Manifold.laplaceBeltrami J3 (v ∘ projHypGen a) p = 0 ↔
      driftOperator v (projHypGen a p) = 0 := by
  rw [laplaceBeltrami_liftGen_eq_driftOperator a hv p]

end Papers.arxiv_2312_16302

end
