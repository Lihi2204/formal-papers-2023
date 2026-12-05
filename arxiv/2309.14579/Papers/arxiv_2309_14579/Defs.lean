module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Albouy, Holger R. Dullin, "Bounded
   orbits for 3 bodies in $\mathbb{R}^4$", arXiv:2309.14579, https://arxiv.org/abs/2309.14579,
   DOI: https://doi.org/10.1142/S2972458924500035. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.NBody.JacobiTree
public import PaperLib.Dynamics.Hamiltonian.NBodyConservation.Basic
public import PaperLib.LinearAlgebra.ExteriorAlgebra.PluckerQuadric.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
public import TauCeti.Geometry.Manifold.RegularValue.Level

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-!
# Shared Definitions for the 4D 3-Body Problem Near the Energy Infimum

Core definitions and algebraic/geometric API for formalizing Alain Albouy and Holger R. Dullin,
*Bounded orbits for 3 bodies in $\mathbb{R}^4$* (`arXiv:2309.14579`), using canonical carriers
from `Mathlib`, `TauCeti`, and `PaperLib`:

- Euclidean 4-space `EuclideanSpace ℝ (Fin 4)` and bivector space
  `⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))` with continuous bilinear wedge `wedgeCLM`,
- Plücker quadratic form `pluckerForm`, rank-2 cone `rankTwoCone`, rank-4 predicate
  `IsRankFourBivector`, skew matrix bridge `bivectorToMatrix` / `matrixToBivector`, and complex
  eigenvalue predicate `HasSkewEigenvalues`,
- Three-body Jacobi tree `threeBodyTree`, angular momentum `threeBodyAngularMomentum`,
  center-of-mass subspace `CenterOfMassSpace`, collision-free phase space `PhaseSpace`, fixed
  angular-momentum level `AngularMomentumSubmanifold`, energy infimum `energyInfimum`, and
  critical values at infinity `asymptoticEnergy` and `scaledCriticalEnergy`.

## Main declarations

- `Papers.arxiv_2309_14579.wedgeCLM`
- `Papers.arxiv_2309_14579.pluckerForm`, `Papers.arxiv_2309_14579.rankTwoCone`,
  `Papers.arxiv_2309_14579.IsRankFourBivector`
- `Papers.arxiv_2309_14579.bivectorToMatrix`, `Papers.arxiv_2309_14579.matrixToBivector`,
  `Papers.arxiv_2309_14579.bivectorCharpoly`, `Papers.arxiv_2309_14579.HasSkewEigenvalues`
- `Papers.arxiv_2309_14579.threeBodyTree`,
  `Papers.arxiv_2309_14579.jacobiPairReducedMass`,
  `Papers.arxiv_2309_14579.jacobiThirdReducedMass`,
  `Papers.arxiv_2309_14579.threeBodyAngularMomentum`,
  `Papers.arxiv_2309_14579.CenterOfMassSpace`, `Papers.arxiv_2309_14579.PhaseSpace`,
  `Papers.arxiv_2309_14579.AngularMomentumSubmanifold`
- `Papers.arxiv_2309_14579.stateEnergy`, `Papers.arxiv_2309_14579.energyInfimum`,
  `Papers.arxiv_2309_14579.asymptoticEnergy`, `Papers.arxiv_2309_14579.scaledCriticalEnergy`

## Source correspondence

From `CritPtsInfty4D_corrAA.tex` (`arXiv:2309.14579`):
- Section 2 (`CritPtsInfty4D_corrAA.tex:66-73`): Euclidean bivector inner product, Jacobi
  vectors and reduced masses, angular momentum `L`, kinetic and potential energy `T, V, H`.
- Section 2 (`CritPtsInfty4D_corrAA.tex:75-157`): rank-2 cone `C`, eigenvalues `± i l_1, ± i l_2`,
  angular-momentum submanifold, `H_inf`, `H_{ijk}`.
- Section 3 (`CritPtsInfty4D_corrAA.tex:178-190`): `H_{ij}`.

## Formalization Notes

None in this definitions module; Section 3 line 207 sign discrepancy is documented and repaired
in `CriticalValues.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2309_14579

open exteriorPower Dynamics Matrix
open PaperLib.Dynamics (angularMomentumBilin)
open scoped RealInnerProductSpace

/-! ### 1. Continuous Bilinear Wedge Product on 4D Euclidean Space -/

private lemma update_finTwo_zero (u w : EuclideanSpace ℝ (Fin 4)) :
    Function.update (![0, w] : Fin 2 → EuclideanSpace ℝ (Fin 4)) 0 u = ![u, w] := by
  ext i
  fin_cases i <;> rfl

private lemma update_finTwo_one (u w : EuclideanSpace ℝ (Fin 4)) :
    Function.update (![u, 0] : Fin 2 → EuclideanSpace ℝ (Fin 4)) 1 w = ![u, w] := by
  ext i
  fin_cases i <;> rfl

/-- Continuous bilinear exterior product `(u, w) ↦ u ∧ w` on `EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def wedgeCLM :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ]
      ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun u w ↦ ιMulti ℝ 2 ![u, w])
      (fun u₁ u₂ w ↦ by
        rw [← update_finTwo_zero (u₁ + u₂) w, (ιMulti ℝ 2).map_update_add,
          update_finTwo_zero, update_finTwo_zero])
      (fun c u w ↦ by
        rw [← update_finTwo_zero (c • u) w, (ιMulti ℝ 2).map_update_smul,
          update_finTwo_zero])
      (fun u w₁ w₂ ↦ by
        rw [← update_finTwo_one u (w₁ + w₂), (ιMulti ℝ 2).map_update_add,
          update_finTwo_one, update_finTwo_one])
      (fun c u w ↦ by
        rw [← update_finTwo_one u (c • w), (ιMulti ℝ 2).map_update_smul,
          update_finTwo_one]))
    1
    (fun u w ↦ by simpa using norm_ιMulti_two_le u w)

theorem wedgeCLM_def :
    wedgeCLM = LinearMap.mkContinuous₂
      (LinearMap.mk₂ ℝ (fun u w ↦ ιMulti ℝ 2 ![u, w])
        (fun u₁ u₂ w ↦ by
          rw [← update_finTwo_zero (u₁ + u₂) w, (ιMulti ℝ 2).map_update_add,
            update_finTwo_zero, update_finTwo_zero])
        (fun c u w ↦ by
          rw [← update_finTwo_zero (c • u) w, (ιMulti ℝ 2).map_update_smul,
            update_finTwo_zero])
        (fun u w₁ w₂ ↦ by
          rw [← update_finTwo_one u (w₁ + w₂), (ιMulti ℝ 2).map_update_add,
            update_finTwo_one, update_finTwo_one])
        (fun c u w ↦ by
          rw [← update_finTwo_one u (c • w), (ιMulti ℝ 2).map_update_smul,
            update_finTwo_one]))
      1
      (fun u w ↦ by simpa using norm_ιMulti_two_le u w) := by
  unfold wedgeCLM
  rfl

@[simp, grind =]
theorem wedgeCLM_apply (u w : EuclideanSpace ℝ (Fin 4)) :
    wedgeCLM u w = ιMulti ℝ 2 ![u, w] := by
  unfold wedgeCLM
  rfl

theorem wedgeCLM_self (u : EuclideanSpace ℝ (Fin 4)) : wedgeCLM u u = 0 := by
  rw [wedgeCLM_apply]
  exact (ιMulti ℝ 2).map_eq_zero_of_eq ![u, u] (i := 0) (j := 1) rfl (by decide)

theorem wedgeCLM_swap (u w : EuclideanSpace ℝ (Fin 4)) :
    wedgeCLM u w = -wedgeCLM w u := by
  have h : (![u, w] : Fin 2 → EuclideanSpace ℝ (Fin 4)) = ![w, u] ∘ Equiv.swap 0 1 := by
    ext k; fin_cases k <;> rfl
  rw [wedgeCLM_apply, wedgeCLM_apply, h, (ιMulti ℝ 2).map_swap ![w, u] (by decide)]

theorem norm_wedgeCLM_sq (u w : EuclideanSpace ℝ (Fin 4)) :
    ‖wedgeCLM u w‖ ^ 2 = ‖u‖ ^ 2 * ‖w‖ ^ 2 - ⟪u, w⟫ ^ 2 := by
  rw [wedgeCLM_apply, ← real_inner_self_eq_norm_sq, inner_ιMulti_two, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm w u, pow_two, pow_two, pow_two]

theorem norm_wedgeCLM_le (u w : EuclideanSpace ℝ (Fin 4)) :
    ‖wedgeCLM u w‖ ≤ ‖u‖ * ‖w‖ := by
  rw [wedgeCLM_apply]
  exact norm_ιMulti_two_le u w

/-! ### 2. Plücker Quadratic Form, Rank-2 Cone, and Matrix/Eigenvalue Bridges -/

/-- Plücker quadratic form on `⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))` relative to the standard
orthonormal basis. -/
noncomputable def pluckerForm (x : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) : ℝ :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.pluckerQuadraticForm x

theorem pluckerForm_def (x : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) :
    pluckerForm x = (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.pluckerQuadraticForm x := by
  unfold pluckerForm
  rfl

@[simp, grind =]
theorem pluckerForm_ιMulti (u w : EuclideanSpace ℝ (Fin 4)) :
    pluckerForm (ιMulti ℝ 2 ![u, w]) = 0 := by
  rw [pluckerForm_def]
  exact (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.pluckerQuadraticForm_ιMulti u w

theorem pluckerForm_smul (c : ℝ) (x : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) :
    pluckerForm (c • x) = c ^ 2 * pluckerForm x := by
  rw [pluckerForm_def, QuadraticMap.map_smul, smul_eq_mul, ← sq, ← pluckerForm_def]

theorem continuous_pluckerForm : Continuous pluckerForm := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hcont (i j : Fin 4) (hij : i < j) :
      Continuous (fun x : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)) ↦ b.bivectorCoord i j hij x) :=
    (b.bivectorCoord i j hij).continuous_of_finiteDimensional
  have heq : pluckerForm = fun x ↦
      b.bivectorCoord 0 1 (by decide) x * b.bivectorCoord 2 3 (by decide) x -
        b.bivectorCoord 0 2 (by decide) x * b.bivectorCoord 1 3 (by decide) x +
        b.bivectorCoord 0 3 (by decide) x * b.bivectorCoord 1 2 (by decide) x := by
    ext x
    rw [pluckerForm_def]
    exact b.pluckerQuadraticForm_apply x
  rw [heq]
  exact (((hcont 0 1 (by decide)).mul (hcont 2 3 (by decide))).sub
    ((hcont 0 2 (by decide)).mul (hcont 1 3 (by decide)))).add
    ((hcont 0 3 (by decide)).mul (hcont 1 2 (by decide)))

/-- The 5-dimensional cone `C ⊂ ⋀^2 E` of rank-2 (nonzero decomposable) bivectors. -/
def rankTwoCone : Set (⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) :=
  {π | π ≠ 0 ∧ pluckerForm π = 0}

theorem rankTwoCone_def :
    rankTwoCone = {π : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)) | π ≠ 0 ∧ pluckerForm π = 0} := by
  unfold rankTwoCone
  rfl

@[simp, grind =]
theorem mem_rankTwoCone_iff {π : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))} :
    π ∈ rankTwoCone ↔ π ≠ 0 ∧ pluckerForm π = 0 := by
  rw [rankTwoCone_def]
  rfl

theorem mem_rankTwoCone_iff_exists_ιMulti {π : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))} :
    π ∈ rankTwoCone ↔ π ≠ 0 ∧ ∃ a b : EuclideanSpace ℝ (Fin 4), ιMulti ℝ 2 ![a, b] = π := by
  rw [mem_rankTwoCone_iff, pluckerForm_def,
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.exists_ιMulti_eq_iff_pluckerQuadraticForm_eq_zero]

theorem mem_rankTwoCone_of_ιMulti_ne_zero {a b : EuclideanSpace ℝ (Fin 4)}
    (hne : ιMulti ℝ 2 ![a, b] ≠ 0) :
    ιMulti ℝ 2 ![a, b] ∈ rankTwoCone :=
  ⟨hne, pluckerForm_ιMulti a b⟩

/-- Predicate expressing that a bivector `L ∈ ⋀^2 E` has rank 4 (is non-decomposable). -/
def IsRankFourBivector (L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) : Prop :=
  pluckerForm L ≠ 0

theorem isRankFourBivector_def (L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) :
    IsRankFourBivector L = (pluckerForm L ≠ 0) := by
  unfold IsRankFourBivector
  rfl

@[simp, grind =]
theorem isRankFourBivector_iff {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))} :
    IsRankFourBivector L ↔ pluckerForm L ≠ 0 := by
  rw [isRankFourBivector_def]

theorem IsRankFourBivector.ne_zero {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))}
    (hL : IsRankFourBivector L) : L ≠ 0 := by
  intro h0
  subst h0
  exact hL (by rw [pluckerForm_def, map_zero])

theorem IsRankFourBivector.notMem_rankTwoCone {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))}
    (hL : IsRankFourBivector L) : L ∉ rankTwoCone := by
  intro hC
  exact hL ((mem_rankTwoCone_iff.mp hC).2)

theorem IsRankFourBivector.not_exists_ιMulti {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))}
    (hL : IsRankFourBivector L) :
    ¬ ∃ a b : EuclideanSpace ℝ (Fin 4), ιMulti ℝ 2 ![a, b] = L := by
  rintro ⟨a, b, rfl⟩
  exact hL (pluckerForm_ιMulti a b)

/-- Antisymmetric matrix representing a bivector `L ∈ ⋀^2 E` via `TauCeti.twoVectorContraction`
in the standard orthonormal basis of `EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def bivectorToMatrix (L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  (TauCeti.twoVectorContraction L).toMatrix
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

theorem bivectorToMatrix_def (L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) :
    bivectorToMatrix L = (TauCeti.twoVectorContraction L).toMatrix
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis := by
  unfold bivectorToMatrix
  rfl

@[simp, grind =]
theorem bivectorToMatrix_apply (L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) (i j : Fin 4) :
    bivectorToMatrix L i j =
      ⟪L, ιMulti ℝ 2 ![EuclideanSpace.basisFun (Fin 4) ℝ j,
        EuclideanSpace.basisFun (Fin 4) ℝ i]⟫ := by
  rw [bivectorToMatrix_def, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  rw [← EuclideanSpace.basisFun_inner (Fin 4) ℝ _ i, real_inner_comm,
    TauCeti.inner_twoVectorContraction_apply]

theorem bivectorToMatrix_transpose (L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) :
    (bivectorToMatrix L)ᵀ = -bivectorToMatrix L := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply, bivectorToMatrix_apply, bivectorToMatrix_apply,
    ← wedgeCLM_apply, ← wedgeCLM_apply, wedgeCLM_swap, inner_neg_right]

theorem toEuclideanLin_bivectorToMatrix (L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) :
    (bivectorToMatrix L).toEuclideanLin = TauCeti.twoVectorContraction L := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, bivectorToMatrix_def, Matrix.toLin_toMatrix]

/-- Bivector corresponding to a `4 × 4` matrix `M` (agreeing with `bivectorToMatrix⁻¹` on
antisymmetric matrices `Mᵀ = -M`). -/
noncomputable def matrixToBivector (M : Matrix (Fin 4) (Fin 4) ℝ) :
    ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)) :=
  (1 / 2 : ℝ) • ∑ i : Fin 4, ∑ j : Fin 4,
    M j i • ιMulti ℝ 2 ![EuclideanSpace.basisFun (Fin 4) ℝ i,
      EuclideanSpace.basisFun (Fin 4) ℝ j]

theorem matrixToBivector_def (M : Matrix (Fin 4) (Fin 4) ℝ) :
    matrixToBivector M = (1 / 2 : ℝ) • ∑ i : Fin 4, ∑ j : Fin 4,
      M j i • ιMulti ℝ 2 ![EuclideanSpace.basisFun (Fin 4) ℝ i,
        EuclideanSpace.basisFun (Fin 4) ℝ j] := by
  unfold matrixToBivector
  rfl

theorem inner_matrixToBivector_basis (M : Matrix (Fin 4) (Fin 4) ℝ) (a b : Fin 4) :
    ⟪matrixToBivector M, ιMulti ℝ 2 ![EuclideanSpace.basisFun (Fin 4) ℝ a,
      EuclideanSpace.basisFun (Fin 4) ℝ b]⟫ = (1 / 2 : ℝ) * (M b a - M a b) := by
  rw [matrixToBivector_def, real_inner_smul_left, sum_inner]
  simp only [sum_inner, real_inner_smul_left, inner_ιMulti_two, OrthonormalBasis.inner_eq_ite]
  have ha : ∑ i : Fin 4, ∑ j : Fin 4,
      M j i * ((if i = a then (1 : ℝ) else 0) * (if j = b then 1 else 0) -
        (if i = b then 1 else 0) * (if j = a then 1 else 0)) = M b a - M a b := by
    simp [Finset.sum_sub_distrib, mul_sub]
  rw [ha]

theorem matrixToBivector_bivectorToMatrix (L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) :
    matrixToBivector (bivectorToMatrix L) = L := by
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  refine ext_inner_ιMulti_two fun u w ↦ ?_
  rw [e.inner_ιMulti_two_eq_sum (matrixToBivector (bivectorToMatrix L)) u w,
    e.inner_ιMulti_two_eq_sum L u w]
  have hcoord (a b : Fin 4) :
      ⟪matrixToBivector (bivectorToMatrix L), ιMulti ℝ 2 ![e a, e b]⟫ =
        ⟪L, ιMulti ℝ 2 ![e a, e b]⟫ := by
    rw [inner_matrixToBivector_basis, bivectorToMatrix_apply, bivectorToMatrix_apply,
      ← wedgeCLM_apply (e a), ← wedgeCLM_apply (e b), wedgeCLM_swap (e b) (e a), inner_neg_right]
    ring
  simp only [hcoord]

theorem bivectorToMatrix_matrixToBivector {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : Mᵀ = -M) :
    bivectorToMatrix (matrixToBivector M) = M := by
  ext i j
  rw [bivectorToMatrix_apply, inner_matrixToBivector_basis]
  have hji : M j i = -M i j := by
    have := congr_fun (congr_fun hM i) j
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
  rw [hji]
  ring

private lemma det_skew_fin_four (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : Mᵀ = -M) :
    M.det = (M 1 0 * M 3 2 - M 2 0 * M 3 1 + M 3 0 * M 2 1) ^ 2 := by
  have hskew (i j : Fin 4) : M i j = -M j i := by
    have h := congr_fun (congr_fun hM j) i
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using h
  have hdiag (i : Fin 4) : M i i = 0 := by
    have h := hskew i i
    linarith
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.submatrix_apply, Matrix.det_fin_three,
    Fin.succAbove, Fin.lt_def]
  norm_num [hdiag, hskew 0 1, hskew 0 2, hskew 0 3, hskew 1 2, hskew 1 3, hskew 2 3]
  ring

/-- Determinant of `bivectorToMatrix L` equals `(pluckerForm L) ^ 2`. -/
theorem det_bivectorToMatrix (L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) :
    (bivectorToMatrix L).det = (pluckerForm L) ^ 2 := by
  have hcord (i j : Fin 4) (hij : i < j) :
      bivectorToMatrix L j i =
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.bivectorCoord i j hij L := by
    rw [bivectorToMatrix_apply]
    have hL :=
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.eq_sum_bivectorCoord_smul_bivector L
    conv_lhs => rw [hL]
    simp only [Module.Basis.bivector_def, OrthonormalBasis.coe_toBasis,
      inner_add_left, real_inner_smul_left, inner_ιMulti_two, OrthonormalBasis.inner_eq_ite]
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp
  have hp : pluckerForm L =
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.bivectorCoord 0 1 (by decide) L *
          (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.bivectorCoord 2 3 (by decide) L -
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.bivectorCoord 0 2 (by decide) L *
          (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.bivectorCoord 1 3 (by decide) L +
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.bivectorCoord 0 3 (by decide) L *
          (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.bivectorCoord 1 2 (by decide) L := by
    rw [pluckerForm_def]
    exact (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.pluckerQuadraticForm_apply L
  rw [det_skew_fin_four (bivectorToMatrix L) (bivectorToMatrix_transpose L),
    hcord 0 1 (by decide), hcord 2 3 (by decide), hcord 0 2 (by decide),
    hcord 1 3 (by decide), hcord 0 3 (by decide), hcord 1 2 (by decide), ← hp]

theorem isRankFourBivector_iff_det_ne_zero {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))} :
    IsRankFourBivector L ↔ (bivectorToMatrix L).det ≠ 0 := by
  rw [isRankFourBivector_iff, det_bivectorToMatrix, ne_eq, ne_eq, sq_eq_zero_iff]

theorem isRankFourBivector_iff_rank_eq_four {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))} :
    IsRankFourBivector L ↔ (bivectorToMatrix L).rank = 4 := by
  rw [isRankFourBivector_iff_det_ne_zero]
  constructor
  · intro hdet
    simpa using Matrix.rank_of_det_ne_zero hdet
  · intro hr hdet
    have hsurj : Function.Surjective (bivectorToMatrix L).mulVecLin := by
      simp only [Function.Surjective, Matrix.mulVecLin_apply]
      exact (Matrix.mulVec_surjective_iff_rank_eq_card (M := bivectorToMatrix L)).mpr
        (by simpa using hr)
    have hinj : Function.Injective (bivectorToMatrix L).mulVecLin :=
      LinearMap.injective_iff_surjective.mpr hsurj
    obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := bivectorToMatrix L)).mpr hdet
    exact hv0 (hinj (by simpa [Matrix.mulVecLin_apply] using hv))

theorem isRankFourBivector_matrixToBivector_iff {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : Mᵀ = -M) :
    IsRankFourBivector (matrixToBivector M) ↔ M.rank = 4 := by
  rw [isRankFourBivector_iff_rank_eq_four, bivectorToMatrix_matrixToBivector hM]

/-- Characteristic polynomial of the skew-adjoint contraction operator
`TauCeti.twoVectorContraction L` associated to a bivector `L ∈ ⋀^2 E`. -/
noncomputable def bivectorCharpoly (L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) : Polynomial ℝ :=
  (TauCeti.twoVectorContraction L).charpoly

theorem bivectorCharpoly_def (L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) :
    bivectorCharpoly L = (TauCeti.twoVectorContraction L).charpoly := by
  unfold bivectorCharpoly
  rfl

/-- `HasSkewEigenvalues L l₁ l₂` states that the complexified eigenvalues of the skew-adjoint
operator of `L` (with multiplicity) are `± i l₁, ± i l₂`. -/
def HasSkewEigenvalues (L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) (l₁ l₂ : ℝ) : Prop :=
  ((bivectorCharpoly L).map Complex.ofRealHom).roots =
    {Complex.I * l₁, -(Complex.I * l₁), Complex.I * l₂, -(Complex.I * l₂)}

theorem hasSkewEigenvalues_def (L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) (l₁ l₂ : ℝ) :
    HasSkewEigenvalues L l₁ l₂ =
      (((bivectorCharpoly L).map Complex.ofRealHom).roots =
        {Complex.I * l₁, -(Complex.I * l₁), Complex.I * l₂, -(Complex.I * l₂)}) := by
  unfold HasSkewEigenvalues
  rfl

theorem hasSkewEigenvalues_iff_charpoly {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))} {l₁ l₂ : ℝ} :
    HasSkewEigenvalues L l₁ l₂ ↔
      bivectorCharpoly L =
        (Polynomial.X ^ 2 + Polynomial.C (l₁ ^ 2)) *
          (Polynomial.X ^ 2 + Polynomial.C (l₂ ^ 2)) := by
  have hmonic : (bivectorCharpoly L).Monic := by
    rw [bivectorCharpoly_def]
    exact LinearMap.charpoly_monic _
  have hmonicC : ((bivectorCharpoly L).map Complex.ofRealHom).Monic := hmonic.map Complex.ofRealHom
  have hfactor (r : ℝ) :
      (Polynomial.X ^ 2 + Polynomial.C (r ^ 2)).map Complex.ofRealHom =
        (Polynomial.X - Polynomial.C (Complex.I * r)) *
          (Polynomial.X - Polynomial.C (-(Complex.I * r))) := by
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    have hC : Polynomial.C (Complex.ofRealHom (r ^ 2)) =
        Polynomial.C (Complex.I * r) * Polynomial.C (-(Complex.I * r)) := by
      rw [← Polynomial.C_mul]
      congr 1
      calc Complex.ofRealHom (r ^ 2) = (r : ℂ) ^ 2 := by simp
        _ = Complex.I * (r : ℂ) * -(Complex.I * (r : ℂ)) := by
          rw [show Complex.I * (r : ℂ) * -(Complex.I * (r : ℂ)) =
              -(Complex.I ^ 2 * (r : ℂ) ^ 2) by ring, Complex.I_sq]
          ring
    rw [hC, map_neg Polynomial.C (Complex.I * r)]
    ring
  have hQroots :
      (((Polynomial.X ^ 2 + Polynomial.C (l₁ ^ 2)) *
          (Polynomial.X ^ 2 + Polynomial.C (l₂ ^ 2))).map Complex.ofRealHom).roots =
        {Complex.I * l₁, -(Complex.I * l₁), Complex.I * l₂, -(Complex.I * l₂)} := by
    rw [Polynomial.map_mul, hfactor l₁, hfactor l₂]
    have hnz1 : (Polynomial.X - Polynomial.C (Complex.I * l₁)) *
        (Polynomial.X - Polynomial.C (-(Complex.I * l₁))) ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
    have hnz2 : (Polynomial.X - Polynomial.C (Complex.I * l₂)) *
        (Polynomial.X - Polynomial.C (-(Complex.I * l₂))) ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
    rw [Polynomial.roots_mul (mul_ne_zero hnz1 hnz2),
      Polynomial.roots_mul hnz1, Polynomial.roots_mul hnz2,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    ext z
    simp [Multiset.count_cons, Multiset.count_singleton]
    omega
  constructor
  · intro h
    have hroots : ((bivectorCharpoly L).map Complex.ofRealHom).roots =
        (((Polynomial.X ^ 2 + Polynomial.C (l₁ ^ 2)) *
          (Polynomial.X ^ 2 + Polynomial.C (l₂ ^ 2))).map Complex.ofRealHom).roots :=
      (hasSkewEigenvalues_def L l₁ l₂ ▸ h).trans hQroots.symm
    have hmonicQ : ((Polynomial.X ^ 2 + Polynomial.C (l₁ ^ 2)) *
        (Polynomial.X ^ 2 + Polynomial.C (l₂ ^ 2))).Monic :=
      (Polynomial.monic_X_pow_add_C _ (by decide)).mul
        (Polynomial.monic_X_pow_add_C _ (by decide))
    have hmonicQC := hmonicQ.map Complex.ofRealHom
    have hdegP : ((bivectorCharpoly L).map Complex.ofRealHom).natDegree = 4 := by
      rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective,
        bivectorCharpoly_def, LinearMap.charpoly_natDegree, finrank_euclideanSpace_fin]
    have hsP : ((bivectorCharpoly L).map Complex.ofRealHom).Splits := by
      refine Polynomial.splits_iff_card_roots.mpr ?_
      rw [hasSkewEigenvalues_def] at h
      rw [h, hdegP]
      simp
    have hsQ : (((Polynomial.X ^ 2 + Polynomial.C (l₁ ^ 2)) *
        (Polynomial.X ^ 2 + Polynomial.C (l₂ ^ 2))).map Complex.ofRealHom).Splits := by
      rw [Polynomial.map_mul, hfactor l₁, hfactor l₂]
      exact (Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _) |>.mul
        ((Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _))
    have hCeq : (bivectorCharpoly L).map Complex.ofRealHom =
        ((Polynomial.X ^ 2 + Polynomial.C (l₁ ^ 2)) *
          (Polynomial.X ^ 2 + Polynomial.C (l₂ ^ 2))).map Complex.ofRealHom := by
      have hPeq := hsP.eq_prod_roots
      have hQeq := hsQ.eq_prod_roots
      rw [hmonicC.leadingCoeff, map_one, one_mul] at hPeq
      rw [hmonicQC.leadingCoeff, map_one, one_mul] at hQeq
      rw [hPeq, hroots, ← hQeq]
    exact Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective hCeq
  · intro h
    rw [hasSkewEigenvalues_def, h]
    exact hQroots

/-! ### 3. Three-Body Jacobi Decomposition, Phase Space, and Critical Values -/

/-- Caterpillar Jacobi binary tree `((0, 1), 2)` matching `(q = q₂ - q₁, Q = q₃ - cm(q₁, q₂))`. -/
def threeBodyTree : BinaryTreeShape (Fin 3) :=
  .branch (.branch (.leaf 0) (.leaf 1)) (.leaf 2)

theorem threeBodyTree_def :
    threeBodyTree = .branch (.branch (.leaf 0) (.leaf 1)) (.leaf 2) := by
  unfold threeBodyTree
  rfl

/-- Reduced mass `μ_{ij} = m_i m_j / (m_i + m_j)` of the `(i, j)` binary. -/
noncomputable def jacobiPairReducedMass (m : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  m i * m j / (m i + m j)

theorem jacobiPairReducedMass_def (m : Fin 3 → ℝ) (i j : Fin 3) :
    jacobiPairReducedMass m i j = m i * m j / (m i + m j) := by
  unfold jacobiPairReducedMass
  rfl

theorem jacobiPairReducedMass_pos {m : Fin 3 → ℝ} (hm : ∀ k, 0 < m k) (i j : Fin 3) :
    0 < jacobiPairReducedMass m i j := by
  rw [jacobiPairReducedMass_def]
  exact div_pos (mul_pos (hm i) (hm j)) (add_pos (hm i) (hm j))

/-- Reduced mass `ν_k = m_k (m_i + m_j) / (m_i + m_j + m_k)` of the third body relative to the
`(i, j)` binary. -/
noncomputable def jacobiThirdReducedMass (m : Fin 3 → ℝ) (i j k : Fin 3) : ℝ :=
  m k * (m i + m j) / (m i + m j + m k)

theorem jacobiThirdReducedMass_def (m : Fin 3 → ℝ) (i j k : Fin 3) :
    jacobiThirdReducedMass m i j k = m k * (m i + m j) / (m i + m j + m k) := by
  unfold jacobiThirdReducedMass
  rfl

theorem jacobiThirdReducedMass_pos {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a) (i j k : Fin 3) :
    0 < jacobiThirdReducedMass m i j k := by
  rw [jacobiThirdReducedMass_def]
  exact div_pos (mul_pos (hm k) (add_pos (hm i) (hm j))) (add_pos (add_pos (hm i) (hm j)) (hm k))

/-- Total angular momentum bivector `L = ∑ k, q_k ∧ (m_k v_k) ∈ ⋀^2 E` of a 3-body state. -/
noncomputable def threeBodyAngularMomentum (m : Fin 3 → ℝ)
    (q v : Fin 3 → EuclideanSpace ℝ (Fin 4)) : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)) :=
  angularMomentumBilin wedgeCLM m q v

theorem threeBodyAngularMomentum_def (m : Fin 3 → ℝ)
    (q v : Fin 3 → EuclideanSpace ℝ (Fin 4)) :
    threeBodyAngularMomentum m q v = angularMomentumBilin wedgeCLM m q v := by
  unfold threeBodyAngularMomentum
  rfl

@[simp, grind =]
theorem threeBodyAngularMomentum_apply (m : Fin 3 → ℝ)
    (q v : Fin 3 → EuclideanSpace ℝ (Fin 4)) :
    threeBodyAngularMomentum m q v = ∑ k : Fin 3, m k • ιMulti ℝ 2 ![q k, v k] := by
  rw [threeBodyAngularMomentum_def, PaperLib.Dynamics.angularMomentumBilin_apply]
  simp [wedgeCLM_apply]

/-- Scaling invariance `(q, v) ↦ (r q, r⁻¹ v)` (`r ≠ 0`) of angular momentum. -/
theorem threeBodyAngularMomentum_smul_inv {r : ℝ} (hr : r ≠ 0) (m : Fin 3 → ℝ)
    (q v : Fin 3 → EuclideanSpace ℝ (Fin 4)) :
    threeBodyAngularMomentum m (r • q) (r⁻¹ • v) = threeBodyAngularMomentum m q v := by
  rw [threeBodyAngularMomentum_apply, threeBodyAngularMomentum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← wedgeCLM_apply, Pi.smul_apply, Pi.smul_apply, map_smul (wedgeCLM (r • q k)),
    map_smul wedgeCLM, smul_apply]
  congr 1
  rw [smul_smul, inv_mul_cancel₀ hr, one_smul, wedgeCLM_apply]

/-- Center-of-mass linear subspace `{(q, v) | barycenter m q = 0 ∧ barycenter m v = 0}`. -/
@[expose] def CenterOfMassSpace (m : Fin 3 → ℝ) :
    Submodule ℝ ((Fin 3 → EuclideanSpace ℝ (Fin 4)) × (Fin 3 → EuclideanSpace ℝ (Fin 4))) where
  carrier := {s | barycenter m s.1 = 0 ∧ barycenter m s.2 = 0}
  add_mem' {a b} ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' c {a} ha := ⟨by simp [ha.1], by simp [ha.2]⟩

@[simp, grind =]
theorem mem_centerOfMassSpace_iff {m : Fin 3 → ℝ}
    {s : (Fin 3 → EuclideanSpace ℝ (Fin 4)) × (Fin 3 → EuclideanSpace ℝ (Fin 4))} :
    s ∈ CenterOfMassSpace m ↔ barycenter m s.1 = 0 ∧ barycenter m s.2 = 0 :=
  Iff.rfl

/-- Open collision-free center-of-mass phase space of 3 bodies in `ℝ^4`. -/
@[expose] def PhaseSpace (m : Fin 3 → ℝ) : TopologicalSpace.Opens (CenterOfMassSpace m) where
  carrier := {s | IsCollisionFree s.1.1}
  is_open' := by
    have hEq : {s : CenterOfMassSpace m | IsCollisionFree s.1.1} =
        ⋂ p : {p : Fin 3 × Fin 3 // p.1 ≠ p.2},
          {s : CenterOfMassSpace m | s.1.1 p.1.1 - s.1.1 p.1.2 ≠ 0} := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, isCollisionFree_iff, ne_eq, sub_ne_zero]
      exact ⟨fun h ⟨⟨a, b⟩, hab⟩ ↦ h a b hab, fun h a b hab ↦ h ⟨⟨a, b⟩, hab⟩⟩
    rw [hEq]
    refine isOpen_iInter_of_finite fun ⟨⟨a, b⟩, _⟩ ↦ ?_
    have hcont : Continuous (fun s : CenterOfMassSpace m ↦ s.1.1 a - s.1.1 b) :=
      ((continuous_apply a).comp (continuous_fst.comp continuous_subtype_val)).sub
        ((continuous_apply b).comp (continuous_fst.comp continuous_subtype_val))
    exact isOpen_ne.preimage hcont

@[simp, grind =]
theorem mem_phaseSpace_iff {m : Fin 3 → ℝ} {s : CenterOfMassSpace m} :
    s ∈ PhaseSpace m ↔ IsCollisionFree s.1.1 :=
  Iff.rfl

/-- Fixed angular-momentum level `{s ∈ PhaseSpace m | J(s) = L}`. -/
@[expose] def AngularMomentumSubmanifold (m : Fin 3 → ℝ)
    (L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) : Type :=
  {s : PhaseSpace m // threeBodyAngularMomentum m s.1.1.1 s.1.1.2 = L}

theorem angularMomentumSubmanifold_def (m : Fin 3 → ℝ)
    (L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) :
    AngularMomentumSubmanifold m L =
      {s : PhaseSpace m // threeBodyAngularMomentum m s.1.1.1 s.1.1.2 = L} :=
  rfl

/-- Mechanical energy `H(q, v) = T(v) + V(q)` on an angular-momentum level state. -/
noncomputable def stateEnergy (m : Fin 3 → ℝ) {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))}
    (s : AngularMomentumSubmanifold m L) : ℝ :=
  newtonianEnergy m s.1.1.1.1 s.1.1.1.2

theorem stateEnergy_def (m : Fin 3 → ℝ) {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))}
    (s : AngularMomentumSubmanifold m L) :
    stateEnergy m s = newtonianEnergy m s.1.1.1.1 s.1.1.1.2 := by
  unfold stateEnergy
  rfl

/-- Infimum `H_{inf}` of the mechanical energy on the angular-momentum level `L`. -/
noncomputable def energyInfimum (m : Fin 3 → ℝ)
    (L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) : ℝ :=
  sInf (Set.range fun s : AngularMomentumSubmanifold m L ↦ stateEnergy m s)

theorem energyInfimum_def (m : Fin 3 → ℝ)
    (L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) :
    energyInfimum m L =
      sInf (Set.range fun s : AngularMomentumSubmanifold m L ↦ stateEnergy m s) := by
  unfold energyInfimum
  rfl

/-- Asymptotic critical energy `H_{ijk} = -(m_i m_j)^3 / (2 l^2 (m_i + m_j))`. -/
noncomputable def asymptoticEnergy (m : Fin 3 → ℝ) (i j : Fin 3) (l : ℝ) : ℝ :=
  -(m i * m j) ^ 3 / (2 * l ^ 2 * (m i + m j))

theorem asymptoticEnergy_def (m : Fin 3 → ℝ) (i j : Fin 3) (l : ℝ) :
    asymptoticEnergy m i j l = -(m i * m j) ^ 3 / (2 * l ^ 2 * (m i + m j)) := by
  unfold asymptoticEnergy
  rfl

/-- Scaled critical energy `H_{ij} = -m_i^3 m_j^3 / (2 (m_i + m_j)) = H_{ijk} l_k^2`. -/
noncomputable def scaledCriticalEnergy (m : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  -(m i ^ 3 * m j ^ 3) / (2 * (m i + m j))

theorem scaledCriticalEnergy_def (m : Fin 3 → ℝ) (i j : Fin 3) :
    scaledCriticalEnergy m i j = -(m i ^ 3 * m j ^ 3) / (2 * (m i + m j)) := by
  unfold scaledCriticalEnergy
  rfl

theorem asymptoticEnergy_mul_sq (m : Fin 3 → ℝ) (i j : Fin 3) {l : ℝ} (hl : l ≠ 0) :
    asymptoticEnergy m i j l * l ^ 2 = scaledCriticalEnergy m i j := by
  rw [asymptoticEnergy_def, scaledCriticalEnergy_def]
  field_simp [hl]

end Papers.arxiv_2309_14579

end
