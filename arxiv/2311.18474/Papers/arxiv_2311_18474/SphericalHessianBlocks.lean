module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhong-Heng Tan, Tiexiang Li, Wen-Wei Lin,
Shing-Tung Yau, "A Robust Hessian-based Trust Region Algorithm for Spherical Conformal
Parameterizations", arXiv:2311.18474 (v1), https://arxiv.org/abs/2311.18474. Original paper
copyright (c) 2023 Zhong-Heng Tan, Tiexiang Li, Wen-Wei Lin, Shing-Tung Yau, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2311_18474.SphericalCalculus

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Spherical Hessian Blocks and Closed-Form Entry Formulas

This module formalizes the spherical tangent edge projections $\mathbf{a}^i_{jk}$ and
$\mathbf{b}^i_{jk}$, the spherical triangle area partial derivatives
$\partial_{\theta_i} |f(T_{ijk})|$ and $\partial_{\phi_i} |f(T_{ijk})|$, and the closed-form
diagonal and off-diagonal block entry formulas for $H_{\boldsymbol{\theta}\boldsymbol{\theta}}$,
$H_{\boldsymbol{\phi}\boldsymbol{\phi}}$, and $H_{\boldsymbol{\phi}\boldsymbol{\theta}}$ under
standard Lean axioms.

## Main declarations

* `sphTangentProjA`, `sphTangentProjB`, `sphTangentProjA_eq_inner`, `sphTangentProjB_eq_inner`,
  `sphTangentProjA_swap`, `sphTangentProjB_swap`, `sphTangentProjA_cycle_sum`,
  `sphTangentProjB_cycle_sum`, `sphTangentProjA_sup_exchange`: spherical tangent edge projections.
* `sphTriAreaDerivTheta`, `sphTriAreaDerivPhi`, `hasDerivAt_triArea_sphCoord_theta`,
  `hasDerivAt_triArea_sphCoord_phi`, `sphTriAreaDerivTheta_sum_eq_zero`: spherical area partials.
* `faceCornerH2TT`, `faceCornerH2PP`, `faceCornerH2PT`, `faceDiagH2TT`, `faceDiagH2PP`,
  `faceDiagH2PT`, `hessianBlockTP_eq_transpose_hessianBlockPT`, `hessianBlockTT_diag_eq`,
  `hessianBlockTT_offDiag_eq`, `hessianBlockPP_diag_eq`, `hessianBlockPP_offDiag_eq`,
  `hessianBlockPT_diag_eq`, `hessianBlockPT_offDiag_eq`: closed-form spherical Hessian blocks.

## Source correspondence

Corresponds to `arXiv:2311.18474v1`, Section 3.2 (`\label{sec:Hspherical}`, lines 665–823):
* `\label{eq:abi}`–`\label{eq:abi_ij}`, `\label{eq:supexchange}`, `\label{eq:pApthetai}`–
  `\label{eq:pApphii}`: `sphTangentProjA`, `sphTangentProjB`, `sphTangentProjA_sup_exchange`,
  `sphTriAreaDerivTheta`, `sphTriAreaDerivPhi`, `hasDerivAt_triArea_sphCoord_theta`,
  `hasDerivAt_triArea_sphCoord_phi`, `sphTriAreaDerivTheta_sum_eq_zero`.
* Theorem 3 (`\label{thm:Hquantity}`, `\label{eq:Hpt}`, lines 750–823):
  `hessianBlockTP_eq_transpose_hessianBlockPT`, `hessianBlockTT_diag_eq`,
  `hessianBlockTT_diag_eq_sum_neighborEdgePairs`, `hessianBlockTT_offDiag_eq`,
  `hessianBlockTT_offDiag_two_faces`, `hessianBlockPP_diag_eq`,
  `hessianBlockPP_diag_eq_sum_neighborEdgePairs`, `hessianBlockPP_offDiag_eq`,
  `hessianBlockPP_offDiag_two_faces`, `hessianBlockPT_diag_eq`,
  `hessianBlockPT_diag_eq_sum_neighborEdgePairs`, `hessianBlockPT_offDiag_eq`,
  `hessianBlockPT_offDiag_two_faces`.

## Formalization notes

* Lines 759–763, 783–787, 806–810: neighbor-edge pair diagonal sums agree with `T.facesAt i`
  when no separating 3-cycle passes through $i$; the bipyramid counterexample is proved in
  `SphericalNullSpace.lean`.
-/

public section

namespace Papers.arxiv_2311_18474

open DiscreteConformal
open scoped InnerProductSpace Matrix RealInnerProductSpace

section TangentProjections
variable {V : Type*}

/-- Azimuthal spherical tangent projection
$\mathbf{a}^i_{jk} = -y_i(x_j - x_k) + x_i(y_j - y_k)$. -/
noncomputable def sphTangentProjA (θ φ : V → ℝ) (i j k : V) : ℝ :=
  -sphY θ φ i * (sphX θ φ j - sphX θ φ k) + sphX θ φ i * (sphY θ φ j - sphY θ φ k)
lemma sphTangentProjA_def (θ φ : V → ℝ) : sphTangentProjA θ φ = fun i j k ↦
    -sphY θ φ i * (sphX θ φ j - sphX θ φ k) + sphX θ φ i * (sphY θ φ j - sphY θ φ k) := by rfl
@[simp, grind =] lemma sphTangentProjA_apply (θ φ : V → ℝ) (i j k : V) : sphTangentProjA θ φ i j k =
    -sphY θ φ i * (sphX θ φ j - sphX θ φ k) + sphX θ φ i * (sphY θ φ j - sphY θ φ k) := by rfl

/-- Polar tangent projection $\mathbf{b}^i_{jk} = u_i(x_j - x_k) + v_i(y_j - y_k) - w_i(z_j - z_k)$.
-/
noncomputable def sphTangentProjB (θ φ : V → ℝ) (i j k : V) : ℝ :=
  sphU θ φ i * (sphX θ φ j - sphX θ φ k) + sphV θ φ i * (sphY θ φ j - sphY θ φ k) -
    sphW φ i * (sphZ φ j - sphZ φ k)
lemma sphTangentProjB_def (θ φ : V → ℝ) : sphTangentProjB θ φ = fun i j k ↦
    sphU θ φ i * (sphX θ φ j - sphX θ φ k) + sphV θ φ i * (sphY θ φ j - sphY θ φ k) -
      sphW φ i * (sphZ φ j - sphZ φ k) := by rfl
@[simp, grind =] lemma sphTangentProjB_apply (θ φ : V → ℝ) (i j k : V) : sphTangentProjB θ φ i j k =
    sphU θ φ i * (sphX θ φ j - sphX θ φ k) + sphV θ φ i * (sphY θ φ j - sphY θ φ k) -
      sphW φ i * (sphZ φ j - sphZ φ k) := by rfl

/-- Inner-product representation of `sphTangentProjA` against `sphTangentThetaPoint`. -/
theorem sphTangentProjA_eq_inner (θ φ : V → ℝ) (i j k : V) : sphTangentProjA θ φ i j k =
    ⟪sphTangentThetaPoint (θ i) (φ i), sphCoordMap θ φ j - sphCoordMap θ φ k⟫_ℝ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [sphCoordMap_apply, PiLp.sub_apply, sphCoordPoint_zero, sphCoordPoint_one,
    sphCoordPoint_two, sphTangentThetaPoint_zero, sphTangentThetaPoint_one,
    sphTangentThetaPoint_two, RCLike.inner_apply, conj_trivial, sphTangentProjA_apply,
    sphX_apply, sphY_apply]; ring

/-- Inner-product representation of `sphTangentProjB` against `sphTangentPhiPoint`. -/
theorem sphTangentProjB_eq_inner (θ φ : V → ℝ) (i j k : V) : sphTangentProjB θ φ i j k =
    ⟪sphTangentPhiPoint (θ i) (φ i), sphCoordMap θ φ j - sphCoordMap θ φ k⟫_ℝ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [sphCoordMap_apply, PiLp.sub_apply, sphCoordPoint_zero, sphCoordPoint_one,
    sphCoordPoint_two, sphTangentPhiPoint_zero, sphTangentPhiPoint_one,
    sphTangentPhiPoint_two, RCLike.inner_apply, conj_trivial, sphTangentProjB_apply,
    sphX_apply, sphY_apply, sphZ_apply, sphU_apply, sphV_apply, sphW_apply]; ring

/-- Skew-symmetry of `sphTangentProjA` in the edge endpoints `(j, k)`. -/
theorem sphTangentProjA_swap (θ φ : V → ℝ) (i j k : V) :
    sphTangentProjA θ φ i k j = -sphTangentProjA θ φ i j k := by simp [sphTangentProjA_apply]; ring

/-- Skew-symmetry of `sphTangentProjB` in the edge endpoints `(j, k)`. -/
theorem sphTangentProjB_swap (θ φ : V → ℝ) (i j k : V) :
    sphTangentProjB θ φ i k j = -sphTangentProjB θ φ i j k := by simp [sphTangentProjB_apply]; ring

/-- Cyclic sum of `sphTangentProjA` around the three directed edges of triangle `(i, j, k)`. -/
theorem sphTangentProjA_cycle_sum (θ φ : V → ℝ) (i j k : V) :
    sphTangentProjA θ φ i i j + sphTangentProjA θ φ i j k + sphTangentProjA θ φ i k i = 0 := by
  simp only [sphTangentProjA_apply]; ring

/-- Cyclic sum of `sphTangentProjB` around the three directed edges of triangle `(i, j, k)`. -/
theorem sphTangentProjB_cycle_sum (θ φ : V → ℝ) (i j k : V) :
    sphTangentProjB θ φ i i j + sphTangentProjB θ φ i j k + sphTangentProjB θ φ i k i = 0 := by
  simp only [sphTangentProjB_apply]; ring

/-- Superscript-exchange identity $\mathbf{a}^i_{ij} = \mathbf{a}^j_{ij}$. -/
theorem sphTangentProjA_sup_exchange (θ φ : V → ℝ) (i j : V) :
    sphTangentProjA θ φ i i j = sphTangentProjA θ φ j i j := by simp [sphTangentProjA_apply]; ring

end TangentProjections

section AreaPartials
variable {V : Type*}

/-- Azimuthal partial derivative $\partial_{\theta_i} |f(T_{ijk})|$. -/
noncomputable def sphTriAreaDerivTheta (θ φ : V → ℝ) (i j k : V) : ℝ :=
  (1 / 2 : ℝ) * (triCotOpp (sphCoordMap θ φ i) (sphCoordMap θ φ j) (sphCoordMap θ φ k) *
      sphTangentProjA θ φ i i j -
    triCotOpp (sphCoordMap θ φ k) (sphCoordMap θ φ i) (sphCoordMap θ φ j) *
      sphTangentProjA θ φ i k i)
lemma sphTriAreaDerivTheta_def (θ φ : V → ℝ) : sphTriAreaDerivTheta θ φ = fun i j k ↦
    (1 / 2 : ℝ) * (triCotOpp (sphCoordMap θ φ i) (sphCoordMap θ φ j) (sphCoordMap θ φ k) *
        sphTangentProjA θ φ i i j -
      triCotOpp (sphCoordMap θ φ k) (sphCoordMap θ φ i) (sphCoordMap θ φ j) *
        sphTangentProjA θ φ i k i) := by rfl
@[simp, grind =] lemma sphTriAreaDerivTheta_apply (θ φ : V → ℝ) (i j k : V) :
    sphTriAreaDerivTheta θ φ i j k =
      (1 / 2 : ℝ) * (triCotOpp (sphCoordMap θ φ i) (sphCoordMap θ φ j) (sphCoordMap θ φ k) *
          sphTangentProjA θ φ i i j -
        triCotOpp (sphCoordMap θ φ k) (sphCoordMap θ φ i) (sphCoordMap θ φ j) *
          sphTangentProjA θ φ i k i) := by rfl

/-- Polar partial derivative $\partial_{\phi_i} |f(T_{ijk})|$. -/
noncomputable def sphTriAreaDerivPhi (θ φ : V → ℝ) (i j k : V) : ℝ :=
  (1 / 2 : ℝ) * (triCotOpp (sphCoordMap θ φ i) (sphCoordMap θ φ j) (sphCoordMap θ φ k) *
      sphTangentProjB θ φ i i j -
    triCotOpp (sphCoordMap θ φ k) (sphCoordMap θ φ i) (sphCoordMap θ φ j) *
      sphTangentProjB θ φ i k i)
lemma sphTriAreaDerivPhi_def (θ φ : V → ℝ) : sphTriAreaDerivPhi θ φ = fun i j k ↦
    (1 / 2 : ℝ) * (triCotOpp (sphCoordMap θ φ i) (sphCoordMap θ φ j) (sphCoordMap θ φ k) *
        sphTangentProjB θ φ i i j -
      triCotOpp (sphCoordMap θ φ k) (sphCoordMap θ φ i) (sphCoordMap θ φ j) *
        sphTangentProjB θ φ i k i) := by rfl
@[simp, grind =] lemma sphTriAreaDerivPhi_apply (θ φ : V → ℝ) (i j k : V) :
    sphTriAreaDerivPhi θ φ i j k =
      (1 / 2 : ℝ) * (triCotOpp (sphCoordMap θ φ i) (sphCoordMap θ φ j) (sphCoordMap θ φ k) *
          sphTangentProjB θ φ i i j -
        triCotOpp (sphCoordMap θ φ k) (sphCoordMap θ φ i) (sphCoordMap θ φ j) *
          sphTangentProjB θ φ i k i) := by rfl

/-- Inner-product representation of `sphTriAreaDerivTheta` against `triAreaGradI`. -/
theorem sphTriAreaDerivTheta_eq_inner_triAreaGradI (θ φ : V → ℝ) (i j k : V) :
    sphTriAreaDerivTheta θ φ i j k = ⟪sphTangentThetaPoint (θ i) (φ i),
      triAreaGradI (sphCoordMap θ φ i) (sphCoordMap θ φ j) (sphCoordMap θ φ k)⟫_ℝ := by
  rw [triAreaGradI_def, inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right,
    ← sphTangentProjA_eq_inner, ← sphTangentProjA_eq_inner, sphTriAreaDerivTheta_apply]

/-- Inner-product representation of `sphTriAreaDerivPhi` against `triAreaGradI`. -/
theorem sphTriAreaDerivPhi_eq_inner_triAreaGradI (θ φ : V → ℝ) (i j k : V) :
    sphTriAreaDerivPhi θ φ i j k = ⟪sphTangentPhiPoint (θ i) (φ i),
      triAreaGradI (sphCoordMap θ φ i) (sphCoordMap θ φ j) (sphCoordMap θ φ k)⟫_ℝ := by
  rw [triAreaGradI_def, inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right,
    ← sphTangentProjB_eq_inner, ← sphTangentProjB_eq_inner, sphTriAreaDerivPhi_apply]

/-- Exact partial derivative of triangle area with respect to $\theta_i$. -/
theorem hasDerivAt_triArea_sphCoord_theta (θ φ : V → ℝ) {i j k : V}
    (hnd : IsNonDegenerateTri (sphCoordMap θ φ i) (sphCoordMap θ φ j) (sphCoordMap θ φ k)) :
    HasDerivAt (fun t ↦ triArea (sphCoordPoint t (φ i)) (sphCoordMap θ φ j) (sphCoordMap θ φ k))
      (sphTriAreaDerivTheta θ φ i j k) (θ i) := by
  rw [sphTriAreaDerivTheta_eq_inner_triAreaGradI]
  simpa [Function.comp_def, innerSL_apply_apply, real_inner_comm] using
    (hasFDerivAt_triArea_first hnd).comp_hasDerivAt (θ i) (hasDerivAt_sphCoordPoint_theta _ _)

/-- Exact partial derivative of triangle area with respect to $\phi_i$. -/
theorem hasDerivAt_triArea_sphCoord_phi (θ φ : V → ℝ) {i j k : V}
    (hnd : IsNonDegenerateTri (sphCoordMap θ φ i) (sphCoordMap θ φ j) (sphCoordMap θ φ k)) :
    HasDerivAt (fun t ↦ triArea (sphCoordPoint (θ i) t) (sphCoordMap θ φ j) (sphCoordMap θ φ k))
      (sphTriAreaDerivPhi θ φ i j k) (φ i) := by
  rw [sphTriAreaDerivPhi_eq_inner_triAreaGradI]
  simpa [Function.comp_def, innerSL_apply_apply, real_inner_comm] using
    (hasFDerivAt_triArea_first hnd).comp_hasDerivAt (φ i) (hasDerivAt_sphCoordPoint_phi _ _)

/-- `sphTriAreaDerivTheta` is symmetric in the two opposite vertices `(j, k)`. -/
theorem sphTriAreaDerivTheta_swap_right (θ φ : V → ℝ) (i j k : V) :
    sphTriAreaDerivTheta θ φ i k j = sphTriAreaDerivTheta θ φ i j k := by
  rw [sphTriAreaDerivTheta_eq_inner_triAreaGradI, sphTriAreaDerivTheta_eq_inner_triAreaGradI,
    triAreaGradI_swap_right]

/-- `sphTriAreaDerivPhi` is symmetric in the two opposite vertices `(j, k)`. -/
theorem sphTriAreaDerivPhi_swap_right (θ φ : V → ℝ) (i j k : V) :
    sphTriAreaDerivPhi θ φ i k j = sphTriAreaDerivPhi θ φ i j k := by
  rw [sphTriAreaDerivPhi_eq_inner_triAreaGradI, sphTriAreaDerivPhi_eq_inner_triAreaGradI,
    triAreaGradI_swap_right]

/-- Azimuthal partial derivatives of triangle area sum to zero across all three vertices. -/
theorem sphTriAreaDerivTheta_sum_eq_zero (θ φ : V → ℝ) (i j k : V) :
    sphTriAreaDerivTheta θ φ i j k + sphTriAreaDerivTheta θ φ j k i +
      sphTriAreaDerivTheta θ φ k i j = 0 := by
  simp only [sphTriAreaDerivTheta_apply]
  rw [← sphTangentProjA_sup_exchange θ φ i j, ← sphTangentProjA_sup_exchange θ φ j k,
    ← sphTangentProjA_sup_exchange θ φ k i]; ring

end AreaPartials

section HessianBlocks

private noncomputable def sphTangentVec {V : Type*} (θ φ : V → ℝ) (α : Fin 2) (i : V) :
    EuclideanSpace ℝ (Fin 3) :=
  if α = 0 then sphTangentThetaPoint (θ i) (φ i) else sphTangentPhiPoint (θ i) (φ i)
@[simp] private lemma sphTangentVec_zero {V : Type*} (θ φ : V → ℝ) (i : V) :
    sphTangentVec θ φ 0 i = sphTangentThetaPoint (θ i) (φ i) := rfl
@[simp] private lemma sphTangentVec_one {V : Type*} (θ φ : V → ℝ) (i : V) :
    sphTangentVec θ φ 1 i = sphTangentPhiPoint (θ i) (φ i) := rfl

private lemma sphericalJacobian_eq_tangent {V : Type*} [DecidableEq V] (θ φ : V → ℝ)
    (a : Fin 3) (k : V) (α : Fin 2) (i : V) :
    sphericalJacobian θ φ (a, k) (α, i) = if k = i then sphTangentVec θ φ α i a else 0 := by
  simp only [sphericalJacobian_apply, sphTangentVec]; split_ifs <;> simp [*]

private lemma quadForm_sphericalJacobian_apply {V : Type*} [Fintype V] [DecidableEq V]
    (θ φ : V → ℝ) (M : Matrix (Fin 3 × V) (Fin 3 × V) ℝ) (α β : Fin 2) (i j : V) :
    ((sphericalJacobian θ φ)ᵀ * M * sphericalJacobian θ φ) (α, i) (β, j) =
      ∑ a : Fin 3, ∑ b : Fin 3,
        sphTangentVec θ φ α i a * M (a, i) (b, j) * sphTangentVec θ φ β j b := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type,
    sphericalJacobian_eq_tangent]
  refine (Finset.sum_congr rfl fun b _ ↦ ?_).trans Finset.sum_comm
  have h1 (k₂ : V) : (∑ a : Fin 3, ∑ k₁ : V,
      (if k₁ = i then sphTangentVec θ φ α i a else 0) * M (a, k₁) (b, k₂)) *
        (if k₂ = j then sphTangentVec θ φ β j b else 0) =
      if k₂ = j then ∑ a : Fin 3,
        sphTangentVec θ φ α i a * M (a, i) (b, j) * sphTangentVec θ φ β j b else 0 := by
    split_ifs with hk₂
    · subst hk₂; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by simp
    · simp
  simp_rw [h1]; simp

private lemma face_eq_triple_of_card3'' {V : Type*} [DecidableEq V] {F : Finset V}
    (hcard : F.card = 3) {a b c : V} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F) : F = {a, b, c} := by
  refine (Finset.eq_of_subset_of_card_le (by grind) ?_).symm
  rw [hcard, Finset.card_insert_of_notMem (by simp [hab, hca.symm]), Finset.card_pair hcb.symm]

private lemma eq_triple_of_incident_erase' {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) {i ℓ m : V} {F : Finset V}
    (hiℓ : i ≠ ℓ) (hF : F ∈ T.incidentFaces s(i, ℓ)) (hm : m ∈ (F.erase i).erase ℓ) :
    m ≠ i ∧ m ≠ ℓ ∧ F = {i, ℓ, m} ∧ F ∈ T.faces := by
  have hF' := (T.mem_incidentFaces_iff s(i, ℓ) F).mp hF
  have hmi := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
  have hmℓ := Finset.ne_of_mem_erase hm
  exact ⟨hmi, hmℓ, face_eq_triple_of_card3'' (T.face_card F hF'.1) hiℓ hmi hmℓ
    (hF'.2 i (Sym2.mem_mk_left i ℓ)) (hF'.2 ℓ (Sym2.mem_mk_right i ℓ))
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)), hF'.1⟩

lemma erase_two_of_mem_facesAt {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) {i : V} {F : Finset V} (hF : F ∈ T.facesAt i) :
    ∃ j k : V, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ F.erase i = {j, k} ∧ F = {i, j, k} := by
  have hFmem := (T.mem_facesAt_iff i F).mp hF
  obtain ⟨j, k, hjk, her⟩ := Finset.card_eq_two.mp
    (by rw [Finset.card_erase_of_mem hFmem.2, T.face_card F hFmem.1])
  have hj_er : j ∈ F.erase i := her ▸ Finset.mem_insert_self j {k}
  have hk_er : k ∈ F.erase i := her ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self k)
  have hij : i ≠ j := (Finset.ne_of_mem_erase hj_er).symm
  have hik : i ≠ k := (Finset.ne_of_mem_erase hk_er).symm
  exact ⟨j, k, hij, hik, hjk, her, face_eq_triple_of_card3'' (T.face_card F hFmem.1)
    hij hik.symm hjk.symm hFmem.2 (Finset.mem_of_mem_erase hj_er) (Finset.mem_of_mem_erase hk_er)⟩

lemma sum_neighbor_oppositeVerts_eq_facesAt {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (i : V) (g : V → V → ℝ) :
    (∑ ℓ ∈ T.graph.neighborFinset i, ∑ m ∈ T.oppositeVerts i ℓ, g ℓ m) =
      ∑ F ∈ (T.facesAt i).attach, ∑ ℓ ∈ F.1.erase i, ∑ m ∈ (F.1.erase i).erase ℓ, g ℓ m := by
  have hrow : ∀ ℓ ∈ T.graph.neighborFinset i, ∑ m ∈ T.oppositeVerts i ℓ, g ℓ m =
      ∑ F ∈ T.facesAt i, if ℓ ∈ F.erase i then ∑ m ∈ (F.erase i).erase ℓ, g ℓ m else 0 :=
    fun ℓ hℓ ↦ by
      have heℓ := (T.graph_adj_iff i ℓ).mp ((SimpleGraph.mem_neighborFinset T.graph i ℓ).mp hℓ)
      have hiℓ : i ≠ ℓ := T.ne_of_mem_edges heℓ
      have hfilt : (T.facesAt i).filter (fun F ↦ ℓ ∈ F.erase i) = T.incidentFaces s(i, ℓ) := by
        ext F; rw [Finset.mem_filter, T.mem_facesAt_iff, Finset.mem_erase, T.mem_incidentFaces_iff]
        exact ⟨fun ⟨⟨hF, hiF⟩, _, hℓF⟩ ↦ ⟨hF, fun w hw ↦ by
            rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩,
          fun ⟨hF, hsub⟩ ↦ ⟨⟨hF, hsub i (Sym2.mem_mk_left i ℓ)⟩,
            hiℓ.symm, hsub ℓ (Sym2.mem_mk_right i ℓ)⟩⟩
      have hdisj : (T.incidentFaces s(i, ℓ) : Set (Finset V)).PairwiseDisjoint
          (fun F ↦ (F.erase i).erase ℓ) := fun F₁ hF₁ F₂ hF₂ hne ↦
        Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ hne
          ((eq_triple_of_incident_erase' T hiℓ hF₁ hm₁).2.2.1.trans
            (eq_triple_of_incident_erase' T hiℓ hF₂ hm₂).2.2.1.symm)
      rw [TriangulatedSurface.oppositeVerts_def, Finset.sum_biUnion hdisj, ← hfilt,
        Finset.sum_filter]
  rw [Finset.sum_congr rfl hrow, Finset.sum_comm, ← Finset.sum_attach (s := T.facesAt i)]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  have hFmem := (T.mem_facesAt_iff i F.1).mp F.2
  have hsub : F.1.erase i ⊆ T.graph.neighborFinset i := fun ℓ hℓ ↦ by
    rw [Finset.mem_erase] at hℓ; exact (SimpleGraph.mem_neighborFinset T.graph i ℓ).mpr
      ((T.graph_adj_iff i ℓ).mpr (T.edge_mem_of_face F.1 hFmem.1 i hFmem.2 ℓ hℓ.2 hℓ.1.symm))
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]

private lemma triCotOppGradI_swap_mid_right' {p_i p_k p_j : EuclideanSpace ℝ (Fin 3)}
    (hnd : IsNonDegenerateTri p_i p_k p_j) :
    triCotOppGradI p_i p_k p_j = triCotOppGradJ p_k p_i p_j := by
  have h := (hasFDerivAt_triCotOpp_first hnd).unique
    ((hasFDerivAt_triCotOpp_second ((isNonDegenerateTri_swap_left _ _ _).mpr hnd)
      ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ triCotOpp_swap p_k x p_j))
  refine sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp ?_); rw [inner_sub_left]
  simpa [innerSL_apply_apply] using
    sub_eq_zero.mpr (DFunLike.congr_fun h (triCotOppGradI p_i p_k p_j - triCotOppGradJ p_k p_i p_j))

/-- Per-face corner diagonal quantity at vertex `i` of `(i, j, k)` for $H_{\theta\theta}$. -/
noncomputable def faceCornerH2TT {V : Type*} (θ φ : V → ℝ) (i j k : V) : ℝ :=
  (1 / (4 * triArea (sphCoordMap θ φ i) (sphCoordMap θ φ j) (sphCoordMap θ φ k))) *
    ((2 * sphTriAreaDerivTheta θ φ i j k) ^ 2 + sphTangentProjA θ φ i j k ^ 2)
lemma faceCornerH2TT_def {V : Type*} (θ φ : V → ℝ) : faceCornerH2TT θ φ = fun i j k ↦
    (1 / (4 * triArea (sphCoordMap θ φ i) (sphCoordMap θ φ j) (sphCoordMap θ φ k))) *
      ((2 * sphTriAreaDerivTheta θ φ i j k) ^ 2 + sphTangentProjA θ φ i j k ^ 2) := by rfl
@[simp, grind =] lemma faceCornerH2TT_apply {V : Type*} (θ φ : V → ℝ) (i j k : V) :
    faceCornerH2TT θ φ i j k = (1 / (4 * triArea (sphCoordMap θ φ i) (sphCoordMap θ φ j)
      (sphCoordMap θ φ k))) * ((2 * sphTriAreaDerivTheta θ φ i j k) ^ 2 +
        sphTangentProjA θ φ i j k ^ 2) := by rfl
/-- `faceCornerH2TT` is symmetric in the two opposite vertices `(j, k)`. -/
theorem faceCornerH2TT_swap_right {V : Type*} (θ φ : V → ℝ) (i j k : V) :
    faceCornerH2TT θ φ i k j = faceCornerH2TT θ φ i j k := by
  rw [faceCornerH2TT_apply, faceCornerH2TT_apply, triArea_swap_right,
    sphTriAreaDerivTheta_swap_right, sphTangentProjA_swap]; ring

/-- Per-face corner diagonal quantity at vertex `i` of `(i, j, k)` for $H_{\phi\phi}$. -/
noncomputable def faceCornerH2PP {V : Type*} (θ φ : V → ℝ) (i j k : V) : ℝ :=
  (1 / (4 * triArea (sphCoordMap θ φ i) (sphCoordMap θ φ j) (sphCoordMap θ φ k))) *
    ((2 * sphTriAreaDerivPhi θ φ i j k) ^ 2 + sphTangentProjB θ φ i j k ^ 2)
lemma faceCornerH2PP_def {V : Type*} (θ φ : V → ℝ) : faceCornerH2PP θ φ = fun i j k ↦
    (1 / (4 * triArea (sphCoordMap θ φ i) (sphCoordMap θ φ j) (sphCoordMap θ φ k))) *
      ((2 * sphTriAreaDerivPhi θ φ i j k) ^ 2 + sphTangentProjB θ φ i j k ^ 2) := by rfl
@[simp, grind =] lemma faceCornerH2PP_apply {V : Type*} (θ φ : V → ℝ) (i j k : V) :
    faceCornerH2PP θ φ i j k = (1 / (4 * triArea (sphCoordMap θ φ i) (sphCoordMap θ φ j)
      (sphCoordMap θ φ k))) * ((2 * sphTriAreaDerivPhi θ φ i j k) ^ 2 +
        sphTangentProjB θ φ i j k ^ 2) := by rfl
/-- `faceCornerH2PP` is symmetric in the two opposite vertices `(j, k)`. -/
theorem faceCornerH2PP_swap_right {V : Type*} (θ φ : V → ℝ) (i j k : V) :
    faceCornerH2PP θ φ i k j = faceCornerH2PP θ φ i j k := by
  rw [faceCornerH2PP_apply, faceCornerH2PP_apply, triArea_swap_right,
    sphTriAreaDerivPhi_swap_right, sphTangentProjB_swap]; ring

/-- Per-face corner diagonal quantity at vertex `i` of `(i, j, k)` for $H_{\phi\theta}$. -/
noncomputable def faceCornerH2PT {V : Type*} (θ φ : V → ℝ) (i j k : V) : ℝ :=
  (1 / (4 * triArea (sphCoordMap θ φ i) (sphCoordMap θ φ j) (sphCoordMap θ φ k))) *
    ((2 * sphTriAreaDerivPhi θ φ i j k) * (2 * sphTriAreaDerivTheta θ φ i j k) +
      sphTangentProjB θ φ i j k * sphTangentProjA θ φ i j k)
lemma faceCornerH2PT_def {V : Type*} (θ φ : V → ℝ) : faceCornerH2PT θ φ = fun i j k ↦
    (1 / (4 * triArea (sphCoordMap θ φ i) (sphCoordMap θ φ j) (sphCoordMap θ φ k))) *
      ((2 * sphTriAreaDerivPhi θ φ i j k) * (2 * sphTriAreaDerivTheta θ φ i j k) +
        sphTangentProjB θ φ i j k * sphTangentProjA θ φ i j k) := by rfl
@[simp, grind =] lemma faceCornerH2PT_apply {V : Type*} (θ φ : V → ℝ) (i j k : V) :
    faceCornerH2PT θ φ i j k = (1 / (4 * triArea (sphCoordMap θ φ i) (sphCoordMap θ φ j)
      (sphCoordMap θ φ k))) * ((2 * sphTriAreaDerivPhi θ φ i j k) *
        (2 * sphTriAreaDerivTheta θ φ i j k) + sphTangentProjB θ φ i j k *
          sphTangentProjA θ φ i j k) := by rfl
/-- `faceCornerH2PT` is symmetric in the two opposite vertices `(j, k)`. -/
theorem faceCornerH2PT_swap_right {V : Type*} (θ φ : V → ℝ) (i j k : V) :
    faceCornerH2PT θ φ i k j = faceCornerH2PT θ φ i j k := by
  rw [faceCornerH2PT_apply, faceCornerH2PT_apply, triArea_swap_right,
    sphTriAreaDerivPhi_swap_right, sphTriAreaDerivTheta_swap_right, sphTangentProjB_swap,
    sphTangentProjA_swap]; ring

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Canonical per-face diagonal summand of $H_{\theta\theta}$ for `F ∈ T.facesAt i`. -/
noncomputable def faceDiagH2TT (T : TriangulatedSurface V) (θ φ : V → ℝ) (i : V)
    (F : Finset V) (hF : F ∈ T.facesAt i) : ℝ :=
  cornerAngle (faceCornerH2TT θ φ) F (T.face_card F ((T.mem_facesAt_iff i F).mp hF).1) i
    ((T.mem_facesAt_iff i F).mp hF).2
lemma faceDiagH2TT_def (T : TriangulatedSurface V) (θ φ : V → ℝ) (i : V)
    (F : Finset V) (hF : F ∈ T.facesAt i) : faceDiagH2TT T θ φ i F hF =
      cornerAngle (faceCornerH2TT θ φ) F (T.face_card F ((T.mem_facesAt_iff i F).mp hF).1) i
        ((T.mem_facesAt_iff i F).mp hF).2 := by rfl

/-- Canonical per-face diagonal summand of $H_{\phi\phi}$ for `F ∈ T.facesAt i`. -/
noncomputable def faceDiagH2PP (T : TriangulatedSurface V) (θ φ : V → ℝ) (i : V)
    (F : Finset V) (hF : F ∈ T.facesAt i) : ℝ :=
  cornerAngle (faceCornerH2PP θ φ) F (T.face_card F ((T.mem_facesAt_iff i F).mp hF).1) i
    ((T.mem_facesAt_iff i F).mp hF).2
lemma faceDiagH2PP_def (T : TriangulatedSurface V) (θ φ : V → ℝ) (i : V)
    (F : Finset V) (hF : F ∈ T.facesAt i) : faceDiagH2PP T θ φ i F hF =
      cornerAngle (faceCornerH2PP θ φ) F (T.face_card F ((T.mem_facesAt_iff i F).mp hF).1) i
        ((T.mem_facesAt_iff i F).mp hF).2 := by rfl

/-- Canonical per-face diagonal summand of $H_{\phi\theta}$ for `F ∈ T.facesAt i`. -/
noncomputable def faceDiagH2PT (T : TriangulatedSurface V) (θ φ : V → ℝ) (i : V)
    (F : Finset V) (hF : F ∈ T.facesAt i) : ℝ :=
  cornerAngle (faceCornerH2PT θ φ) F (T.face_card F ((T.mem_facesAt_iff i F).mp hF).1) i
    ((T.mem_facesAt_iff i F).mp hF).2
lemma faceDiagH2PT_def (T : TriangulatedSurface V) (θ φ : V → ℝ) (i : V)
    (F : Finset V) (hF : F ∈ T.facesAt i) : faceDiagH2PT T θ φ i F hF =
      cornerAngle (faceCornerH2PT θ φ) F (T.face_card F ((T.mem_facesAt_iff i F).mp hF).1) i
        ((T.mem_facesAt_iff i F).mp hF).2 := by rfl

lemma faceDiagH2TT_triple (T : TriangulatedSurface V) (θ φ : V → ℝ) {i j k : V}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hF : ({i, j, k} : Finset V) ∈ T.facesAt i) :
    faceDiagH2TT T θ φ i {i, j, k} hF = faceCornerH2TT θ φ i j k :=
  cornerAngle_triple (fun u w m ↦ faceCornerH2TT_swap_right θ φ u m w) hij hik hjk
    (T.face_card _ ((T.mem_facesAt_iff i _).mp hF).1) ((T.mem_facesAt_iff i _).mp hF).2
lemma faceDiagH2PP_triple (T : TriangulatedSurface V) (θ φ : V → ℝ) {i j k : V}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hF : ({i, j, k} : Finset V) ∈ T.facesAt i) :
    faceDiagH2PP T θ φ i {i, j, k} hF = faceCornerH2PP θ φ i j k :=
  cornerAngle_triple (fun u w m ↦ faceCornerH2PP_swap_right θ φ u m w) hij hik hjk
    (T.face_card _ ((T.mem_facesAt_iff i _).mp hF).1) ((T.mem_facesAt_iff i _).mp hF).2
lemma faceDiagH2PT_triple (T : TriangulatedSurface V) (θ φ : V → ℝ) {i j k : V}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hF : ({i, j, k} : Finset V) ∈ T.facesAt i) :
    faceDiagH2PT T θ φ i {i, j, k} hF = faceCornerH2PT θ φ i j k :=
  cornerAngle_triple (fun u w m ↦ faceCornerH2PT_swap_right θ φ u m w) hij hik hjk
    (T.face_card _ ((T.mem_facesAt_iff i _).mp hF).1) ((T.mem_facesAt_iff i _).mp hF).2

private lemma h1_sub_h2_eq (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3))
    (θ φ : V → ℝ) : sphericalHessianH1 T v θ φ - sphericalHessianH2 T θ φ =
      (sphericalJacobian θ φ)ᵀ * cartesianHessian T v (sphCoordMap θ φ) *
        sphericalJacobian θ φ := by
  rw [sphericalHessianH1_def, sphericalHessianH2_def, cartesianHessian_def, Matrix.mul_sub,
    Matrix.sub_mul]

/-- Block transpose symmetry $H_{\boldsymbol{\theta}\boldsymbol{\phi}} =
H_{\boldsymbol{\phi}\boldsymbol{\theta}}^\top$. -/
theorem hessianBlockTP_eq_transpose_hessianBlockPT (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) {θ φ : V → ℝ}
    (hf : IsNonDegenerateEmbedding T (sphCoordMap θ φ)) :
    hessianBlockTP T v θ φ = (hessianBlockPT T v θ φ)ᵀ := by
  ext i j; simpa [Matrix.transpose_apply] using
    congrFun (congrFun (sphericalHessian_isSymm T v hf).eq (1, j)) (0, i)

private lemma diffLaplacian_mulVec_neighbor (T : TriangulatedSurface V)
    (v f : V → EuclideanSpace ℝ (Fin 3)) (g : V → ℝ) (i : V) :
    (diffLaplacian T v f *ᵥ g) i =
      ∑ j ∈ T.graph.neighborFinset i, diffCotWeight T v f i j * (g i - g j) := by
  rw [diffLaplacian_def, Matrix.sub_mulVec, Pi.sub_apply, cotLaplacian_mulVec_apply,
    cotLaplacian_mulVec_apply, ← Finset.sum_sub_distrib]; symm
  refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).trans
    (Finset.sum_congr rfl fun j _ ↦ by rw [diffCotWeight_def]; ring)
  rw [SimpleGraph.mem_neighborFinset, T.graph_adj_iff] at hj
  rw [diffCotWeight_def, cotWeight_eq_zero_of_notMem T v hj, cotWeight_eq_zero_of_notMem T f hj]
  ring

private lemma h1_apply_eq_inner (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3))
    (θ φ : V → ℝ) (α β : Fin 2) (i j : V) :
    sphericalHessianH1 T v θ φ (α, i) (β, j) =
      diffLaplacian T v (sphCoordMap θ φ) i j *
        ⟪sphTangentVec θ φ α i, sphTangentVec θ φ β j⟫_ℝ := by
  rw [sphericalHessianH1_def, quadForm_sphericalJacobian_apply, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; simp_rw [cartesianHessianL1_apply]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a) fun b _ hba ↦ by simp [Ne.symm hba]]
  simp only [↓reduceIte, RCLike.inner_apply, conj_trivial]; ring

/-- Closed-form entry of $H_1 = J^\top L_1 J$ via `diffLaplacian` and tangent inner products. -/
theorem sphericalHessianH1_entry_eq_diffLaplacian_mul_inner (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (α β : Fin 2) (i j : V) :
    sphericalHessianH1 T v θ φ (α, i) (β, j) =
      diffLaplacian T v (sphCoordMap θ φ) i j *
        ⟪if α = 0 then sphTangentThetaPoint (θ i) (φ i) else sphTangentPhiPoint (θ i) (φ i),
          if β = 0 then sphTangentThetaPoint (θ j) (φ j) else sphTangentPhiPoint (θ j) (φ j)⟫_ℝ :=
  h1_apply_eq_inner T v θ φ α β i j

private lemma h1_sub_k_offDiag (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3))
    (θ φ : V → ℝ) (α β : Fin 2) {i j : V} (hij : i ≠ j) :
    sphericalHessianH1 T v θ φ (α, i) (β, j) - sphericalHessianK T v θ φ (α, i) (β, j) =
      -diffCotWeight T v (sphCoordMap θ φ) i j *
        ⟪sphTangentVec θ φ α i, sphTangentVec θ φ β j⟫_ℝ := by
  rw [h1_apply_eq_inner, diffLaplacian_apply_offDiag T v _ hij, sphericalHessianK_apply,
    ite_eq_right hij, sub_zero]

private lemma sphericalHessianH2_offDiag_eq (T : TriangulatedSurface V) {θ φ : V → ℝ}
    (hf : IsNonDegenerateEmbedding T (sphCoordMap θ φ)) (α β : Fin 2) {i j : V}
    (he : s(i, j) ∈ T.edges) :
    -sphericalHessianH2 T θ φ (α, i) (β, j) = ∑ k ∈ T.oppositeVerts i j,
      (1 / (4 * triArea (sphCoordMap θ φ i) (sphCoordMap θ φ j) (sphCoordMap θ φ k))) *
        ((2 * ⟪sphTangentVec θ φ α i,
            triAreaGradI (sphCoordMap θ φ i) (sphCoordMap θ φ j) (sphCoordMap θ φ k)⟫_ℝ) *
          (2 * ⟪sphTangentVec θ φ β j,
            triAreaGradI (sphCoordMap θ φ j) (sphCoordMap θ φ k) (sphCoordMap θ φ i)⟫_ℝ) +
          (2 * ⟪sphTangentVec θ φ α i, sphCoordMap θ φ k - sphCoordMap θ φ i⟫_ℝ *
              ⟪sphTangentVec θ φ β j, sphCoordMap θ φ j - sphCoordMap θ φ k⟫_ℝ -
            ⟪sphTangentVec θ φ α i, sphCoordMap θ φ j - sphCoordMap θ φ k⟫_ℝ *
              ⟪sphTangentVec θ φ β j, sphCoordMap θ φ k - sphCoordMap θ φ i⟫_ℝ)) := by
  rw [sphericalHessianH2_def, quadForm_sphericalJacobian_apply]
  simp_rw [cartesianHessianL2_apply, cartesianL2Block_offDiag_eq T hf _ _ he, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]; conv_lhs => arg 1; arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  ring

private lemma sphericalHessianH2_diag_eq (T : TriangulatedSurface V) {θ φ : V → ℝ}
    (hf : IsNonDegenerateEmbedding T (sphCoordMap θ φ)) (α β : Fin 2) (i : V) :
    -sphericalHessianH2 T θ φ (α, i) (β, i) = ∑ F ∈ (T.facesAt i).attach,
      let hmem := (T.mem_facesAt_iff i F.1).mp F.2
      cornerAngle (fun u w m ↦
        (1 / (4 * triArea (sphCoordMap θ φ u) (sphCoordMap θ φ w) (sphCoordMap θ φ m))) *
          ((2 * ⟪sphTangentVec θ φ α u,
              triAreaGradI (sphCoordMap θ φ u) (sphCoordMap θ φ w) (sphCoordMap θ φ m)⟫_ℝ) *
            (2 * ⟪sphTangentVec θ φ β u,
              triAreaGradI (sphCoordMap θ φ u) (sphCoordMap θ φ w) (sphCoordMap θ φ m)⟫_ℝ) +
            ⟪sphTangentVec θ φ α u, sphCoordMap θ φ w - sphCoordMap θ φ m⟫_ℝ *
              ⟪sphTangentVec θ φ β u, sphCoordMap θ φ w - sphCoordMap θ φ m⟫_ℝ))
        F.1 (T.face_card F.1 hmem.1) i hmem.2 := by
  set f := sphCoordMap θ φ; set ξ := sphTangentVec θ φ α i; set η := sphTangentVec θ φ β i
  have hquad : sphericalHessianH2 T θ φ (α, i) (β, i) = ∑ ℓ ∈ T.graph.neighborFinset i,
      ∑ m ∈ T.oppositeVerts i ℓ, (1 / 2 : ℝ) *
        (⟪f i - f ℓ, ξ⟫_ℝ * ⟪triCotOppGradI (f i) (f ℓ) (f m), η⟫_ℝ) := by
    rw [sphericalHessianH2_def, quadForm_sphericalJacobian_apply]
    simp_rw [cartesianHessianL2_apply, cartesianL2Block_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have heℓ := (T.graph_adj_iff i ℓ).mp ((SimpleGraph.mem_neighborFinset T.graph i ℓ).mp hℓ)
    have hiℓ : i ≠ ℓ := T.ne_of_mem_edges heℓ
    have hin : (∑ b : Fin 3, ∑ a : Fin 3, ξ a * ((f i a - f ℓ a) * cotWeightGrad T f i ℓ i b) *
        η b) = ⟪f i - f ℓ, ξ⟫_ℝ * ⟪cotWeightGrad T f i ℓ i, η⟫_ℝ := by
      simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_three]; ring
    rw [hin, cotWeightGrad_apply, ite_eq_left heℓ, sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [TriangulatedSurface.oppositeVerts_def, Finset.mem_biUnion] at hm; obtain ⟨F, hFi, hmF⟩ := hm
    obtain ⟨hmi, _, _, _⟩ := eq_triple_of_incident_erase' T hiℓ hFi hmF
    simp [triCotOppVertexGrad_apply, hiℓ, hmi.symm, inner_smul_left]; ring
  rw [hquad, sum_neighbor_oppositeVerts_eq_facesAt, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun F _ ↦ ?_; have hFmem := (T.mem_facesAt_iff i F.1).mp F.2
  obtain ⟨j, k, hij, hik, hjk, her, hFeq⟩ := erase_two_of_mem_facesAt T F.2
  have hnd : IsNonDegenerateTri (f i) (f j) (f k) := hf.tri hij hik hjk (hFeq ▸ hFmem.1)
  rw [her, Finset.sum_pair hjk, show ({j, k} : Finset V).erase j = {k} by simp [hjk],
    show ({j, k} : Finset V).erase k = {j} by grind, Finset.sum_singleton, Finset.sum_singleton,
    triCotOppGradI_swap_mid_right' ((isNonDegenerateTri_swap_right _ _ _).mpr hnd)]
  have hid := triCotOppGrad_diag_identity hnd ξ η
  rcases F with ⟨Fval, hFval⟩; dsimp only at hFeq ⊢; subst hFeq
  have hca := cornerAngle_triple
    (α := fun u w m ↦ (1 / (4 * triArea (f u) (f w) (f m))) *
      ((2 * ⟪sphTangentVec θ φ α u, triAreaGradI (f u) (f w) (f m)⟫_ℝ) *
        (2 * ⟪sphTangentVec θ φ β u, triAreaGradI (f u) (f w) (f m)⟫_ℝ) +
        ⟪sphTangentVec θ φ α u, f w - f m⟫_ℝ * ⟪sphTangentVec θ φ β u, f w - f m⟫_ℝ))
    (fun u w m ↦ by
      rw [triArea_swap_right, triAreaGradI_swap_right, show f m - f w = -(f w - f m) by abel,
        inner_neg_right, inner_neg_right]; ring)
    hij hik hjk (T.face_card {i, j, k} hFmem.1) hFmem.2
  rw [hca, show ⟪f i - f k, ξ⟫_ℝ = -⟪f k - f i, ξ⟫_ℝ by rw [← inner_neg_left, neg_sub],
    show -((1 / 2 : ℝ) * (⟪f i - f j, ξ⟫_ℝ * ⟪triCotOppGradI (f i) (f j) (f k), η⟫_ℝ) +
        (1 / 2 : ℝ) * (-⟪f k - f i, ξ⟫_ℝ * ⟪triCotOppGradJ (f k) (f i) (f j), η⟫_ℝ)) =
      -(1 / 2 : ℝ) * (⟪f i - f j, ξ⟫_ℝ * ⟪triCotOppGradI (f i) (f j) (f k), η⟫_ℝ -
        ⟪f k - f i, ξ⟫_ℝ * ⟪triCotOppGradJ (f k) (f i) (f j), η⟫_ℝ) by ring,
    hid, real_inner_comm (triAreaGradI (f i) (f j) (f k)) ξ,
    real_inner_comm (triAreaGradI (f i) (f j) (f k)) η,
    real_inner_comm (f j - f k) ξ, real_inner_comm (f j - f k) η]; dsimp only [ξ, η]; ring

private lemma notMem_of_subset_nbhd (T : TriangulatedSurface V) {i : V} {P : Finset V}
    (h : P ⊆ T.graph.neighborFinset i) : i ∉ P := fun hi ↦
  T.not_diag_mem_edges i
    ((T.graph_adj_iff i i).mp ((SimpleGraph.mem_neighborFinset _ i i).mp (h hi)))

/-- Adding `i` to a pair of distinct neighbors of `i` yields a 3-element vertex set. -/
lemma insert_neighborPair_card (T : TriangulatedSurface V) {i : V} {P : Finset V}
    (hP : P ∈ ((T.graph.neighborFinset i).powersetCard 2).filter
      (fun P ↦ ∀ j ∈ P, ∀ k ∈ P, j ≠ k → s(j, k) ∈ T.edges)) : (insert i P).card = 3 := by
  have hp := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hP).1
  rw [Finset.card_insert_of_notMem (notMem_of_subset_nbhd T hp.1), hp.2]

private lemma sum_facesAt_eq_sum_neighborPairs (T : TriangulatedSurface V)
    (α : V → V → V → ℝ) {i : V}
    (hflag : ∀ j ∈ T.graph.neighborFinset i, ∀ k ∈ T.graph.neighborFinset i,
      j ≠ k → s(j, k) ∈ T.edges → ({i, j, k} : Finset V) ∈ T.faces) :
    (∑ F ∈ (T.facesAt i).attach,
      cornerAngle α F.1 (T.face_card F.1 ((T.mem_facesAt_iff i F.1).mp F.2).1) i
        ((T.mem_facesAt_iff i F.1).mp F.2).2) =
    ∑ P ∈ (((T.graph.neighborFinset i).powersetCard 2).filter
        (fun P ↦ ∀ j ∈ P, ∀ k ∈ P, j ≠ k → s(j, k) ∈ T.edges)).attach,
      cornerAngle α (insert i P.1) (insert_neighborPair_card T P.2) i
        (Finset.mem_insert_self i P.1) := by
  refine Finset.sum_bij (fun F _ ↦ ⟨F.1.erase i, ?_⟩) (fun _ _ ↦ Finset.mem_attach _ _)
    (fun F₁ _ F₂ _ hEq ↦ Subtype.ext (by
      have hval : F₁.1.erase i = F₂.1.erase i := congrArg Subtype.val hEq
      rw [← Finset.insert_erase ((T.mem_facesAt_iff i F₁.1).mp F₁.2).2, hval,
        Finset.insert_erase ((T.mem_facesAt_iff i F₂.1).mp F₂.2).2]))
    (fun P _ ↦ ?_) (fun ⟨Fval, hFval⟩ _ ↦ by
      have hins := Finset.insert_erase ((T.mem_facesAt_iff i Fval).mp hFval).2
      dsimp only; congr!; exact hins.symm)
  · have hF := (T.mem_facesAt_iff i F.1).mp F.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun w hw ↦ ?_,
        by rw [Finset.card_erase_of_mem hF.2, T.face_card F.1 hF.1]⟩,
      fun j hj k hk hjk ↦ T.edge_mem_of_face F.1 hF.1 j (Finset.mem_of_mem_erase hj)
        k (Finset.mem_of_mem_erase hk) hjk⟩
    rw [Finset.mem_erase] at hw; exact (SimpleGraph.mem_neighborFinset T.graph i w).mpr
      ((T.graph_adj_iff i w).mpr (T.edge_mem_of_face F.1 hF.1 i hF.2 w hw.2 hw.1.symm))
  · rcases Finset.mem_filter.mp P.2 with ⟨hpow, hedge⟩
    rcases Finset.mem_powersetCard.mp hpow with ⟨hsub, hcard⟩
    obtain ⟨j, k, hjk, hPeq⟩ := Finset.card_eq_two.mp hcard
    have hj : j ∈ P.1 := hPeq ▸ Finset.mem_insert_self j {k}
    have hk : k ∈ P.1 := hPeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self k)
    exact ⟨⟨insert i P.1, (T.mem_facesAt_iff i _).mpr
      ⟨hPeq ▸ hflag j (hsub hj) k (hsub hk) hjk (hedge j hj k hk hjk),
        Finset.mem_insert_self i P.1⟩⟩, Finset.mem_attach _ _,
      Subtype.ext (Finset.erase_insert (notMem_of_subset_nbhd T hsub))⟩

private lemma offDiag_two_faces_sum (T : TriangulatedSurface V) (θ φ : V → ℝ)
    (dI dJ pI pJ : V → V → V → ℝ) (hdI : ∀ u w m, dI u m w = dI u w m)
    (hdJ : ∀ u w m, dJ u m w = dJ u w m) (hpI : ∀ u w m, pI u m w = -pI u w m)
    (hpJ : ∀ u w m, pJ u m w = -pJ u w m) {i j k k' : V} (hkk' : k ≠ k')
    (hopp : T.oppositeVerts i j = {k, k'}) :
    (∑ m ∈ T.oppositeVerts i j,
      (1 / (4 * triArea (sphCoordMap θ φ i) (sphCoordMap θ φ j) (sphCoordMap θ φ m))) *
        ((2 * dI i j m) * (2 * dJ j m i) + (2 * pI i m i * pJ j j m - pI i j m * pJ j m i))) =
      (1 / (4 * triArea (sphCoordMap θ φ i) (sphCoordMap θ φ j) (sphCoordMap θ φ k))) *
        ((2 * dI i j k) * (2 * dJ j k i) + (2 * pI i k i * pJ j j k - pI i j k * pJ j k i)) +
      (1 / (4 * triArea (sphCoordMap θ φ k') (sphCoordMap θ φ j) (sphCoordMap θ φ i))) *
        ((2 * dI i k' j) * (2 * dJ j i k') +
          (2 * pI i i k' * pJ j k' j - pI i k' j * pJ j i k')) := by
  have hA : triArea (sphCoordMap θ φ k') (sphCoordMap θ φ j) (sphCoordMap θ φ i) =
      triArea (sphCoordMap θ φ i) (sphCoordMap θ φ j) (sphCoordMap θ φ k') := by
    rw [triArea_swap_left, triArea_cycle, triArea_swap_right]
  rw [hopp, Finset.sum_pair hkk', hA, hdI i j k', hdJ j k' i, hpI i k' i, hpJ j j k',
    hpI i j k', hpJ j k' i]; ring

/-- Closed-form diagonal entry of $H_{\theta\theta}$ over `T.facesAt i`. -/
theorem hessianBlockTT_diag_eq (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3))
    {θ φ : V → ℝ} (hf : IsNonDegenerateEmbedding T (sphCoordMap θ φ)) (i : V) :
    hessianBlockTT T v θ φ i i = (∑ F ∈ (T.facesAt i).attach, faceDiagH2TT T θ φ i F.1 F.2) +
      ∑ j ∈ T.graph.neighborFinset i, diffCotWeight T v (sphCoordMap θ φ) i j *
        (sphX θ φ i * sphX θ φ j + sphY θ φ i * sphY θ φ j) := by
  have hH1K : sphericalHessianH1 T v θ φ (0, i) (0, i) - sphericalHessianK T v θ φ (0, i) (0, i) =
      ∑ j ∈ T.graph.neighborFinset i, diffCotWeight T v (sphCoordMap θ φ) i j *
        (sphX θ φ i * sphX θ φ j + sphY θ φ i * sphY θ φ j) := by
    rw [h1_apply_eq_inner, diffLaplacian_apply_diag, sphericalHessianK_apply, PiLp.inner_apply,
      Fin.sum_univ_three]
    simp only [↓reduceIte, sphP_apply, sphQ_apply, diffLaplacian_mulVec_neighbor,
      sphTangentVec_zero, sphTangentThetaPoint_zero, sphTangentThetaPoint_one,
      sphTangentThetaPoint_two, RCLike.inner_apply, conj_trivial, sphX_apply, sphY_apply,
      Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hH2 := sphericalHessianH2_diag_eq T hf 0 0 i
  simp only [sphTangentVec_zero, ← sphTriAreaDerivTheta_eq_inner_triAreaGradI,
    ← sphTangentProjA_eq_inner] at hH2
  have hH2' : -sphericalHessianH2 T θ φ (0, i) (0, i) =
      ∑ F ∈ (T.facesAt i).attach, faceDiagH2TT T θ φ i F.1 F.2 := by
    rw [hH2]; refine Finset.sum_congr rfl fun F _ ↦ ?_
    dsimp only [faceDiagH2TT]; congr 1; ext u w m; rw [faceCornerH2TT_apply]; ring
  rw [hessianBlockTT_apply, sphericalHessian_apply]; linarith

/-- Diagonal entry of $H_{\theta\theta}$ summed over neighbor-edge pairs under flag condition. -/
theorem hessianBlockTT_diag_eq_sum_neighborEdgePairs (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) {θ φ : V → ℝ}
    (hf : IsNonDegenerateEmbedding T (sphCoordMap θ φ)) {i : V}
    (hflag : ∀ j ∈ T.graph.neighborFinset i, ∀ k ∈ T.graph.neighborFinset i,
      j ≠ k → s(j, k) ∈ T.edges → ({i, j, k} : Finset V) ∈ T.faces) :
    hessianBlockTT T v θ φ i i =
      (∑ P ∈ (((T.graph.neighborFinset i).powersetCard 2).filter
          (fun P ↦ ∀ j ∈ P, ∀ k ∈ P, j ≠ k → s(j, k) ∈ T.edges)).attach,
        cornerAngle (faceCornerH2TT θ φ) (insert i P.1) (insert_neighborPair_card T P.2) i
          (Finset.mem_insert_self i P.1)) +
        ∑ j ∈ T.graph.neighborFinset i, diffCotWeight T v (sphCoordMap θ φ) i j *
          (sphX θ φ i * sphX θ φ j + sphY θ φ i * sphY θ φ j) := by
  rw [hessianBlockTT_diag_eq T v hf i, ← sum_facesAt_eq_sum_neighborPairs T _ hflag]; rfl

/-- Closed-form off-diagonal entry of $H_{\theta\theta}$ on `s(i, j) ∈ T.edges`. -/
theorem hessianBlockTT_offDiag_eq (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3))
    {θ φ : V → ℝ} (hf : IsNonDegenerateEmbedding T (sphCoordMap θ φ)) {i j : V}
    (he : s(i, j) ∈ T.edges) :
    hessianBlockTT T v θ φ i j = (∑ k ∈ T.oppositeVerts i j,
        (1 / (4 * triArea (sphCoordMap θ φ i) (sphCoordMap θ φ j) (sphCoordMap θ φ k))) *
          ((2 * sphTriAreaDerivTheta θ φ i j k) * (2 * sphTriAreaDerivTheta θ φ j k i) +
            (2 * sphTangentProjA θ φ i k i * sphTangentProjA θ φ j j k -
              sphTangentProjA θ φ i j k * sphTangentProjA θ φ j k i))) -
      diffCotWeight T v (sphCoordMap θ φ) i j *
        (sphX θ φ i * sphX θ φ j + sphY θ φ i * sphY θ φ j) := by
  have h1 := h1_sub_k_offDiag T v θ φ 0 0 (T.ne_of_mem_edges he)
  have h2 := sphericalHessianH2_offDiag_eq T hf 0 0 he
  simp only [sphTangentVec_zero, ← sphTriAreaDerivTheta_eq_inner_triAreaGradI,
    ← sphTangentProjA_eq_inner] at h2
  rw [PiLp.inner_apply, Fin.sum_univ_three] at h1
  simp only [sphTangentVec_zero, sphTangentThetaPoint_zero, sphTangentThetaPoint_one,
    sphTangentThetaPoint_two, RCLike.inner_apply, conj_trivial] at h1
  rw [hessianBlockTT_apply, sphericalHessian_apply]
  simp only [sphX_apply, sphY_apply]
  linear_combination h1 + h2

/-- Two-opposite-triangle form of off-diagonal $H_{\theta\theta}$ on `s(i, j) ∈ T.edges`. -/
theorem hessianBlockTT_offDiag_two_faces (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) {θ φ : V → ℝ}
    (hf : IsNonDegenerateEmbedding T (sphCoordMap θ φ)) {i j k k' : V}
    (he : s(i, j) ∈ T.edges) (hkk' : k ≠ k') (hopp : T.oppositeVerts i j = {k, k'}) :
    hessianBlockTT T v θ φ i j =
      (1 / (4 * triArea (sphCoordMap θ φ i) (sphCoordMap θ φ j) (sphCoordMap θ φ k))) *
        ((2 * sphTriAreaDerivTheta θ φ i j k) * (2 * sphTriAreaDerivTheta θ φ j k i) +
          (2 * sphTangentProjA θ φ i k i * sphTangentProjA θ φ j j k -
            sphTangentProjA θ φ i j k * sphTangentProjA θ φ j k i)) +
      (1 / (4 * triArea (sphCoordMap θ φ k') (sphCoordMap θ φ j) (sphCoordMap θ φ i))) *
        ((2 * sphTriAreaDerivTheta θ φ i k' j) * (2 * sphTriAreaDerivTheta θ φ j i k') +
          (2 * sphTangentProjA θ φ i i k' * sphTangentProjA θ φ j k' j -
            sphTangentProjA θ φ i k' j * sphTangentProjA θ φ j i k')) -
      diffCotWeight T v (sphCoordMap θ φ) i j *
        (sphX θ φ i * sphX θ φ j + sphY θ φ i * sphY θ φ j) := by
  rw [hessianBlockTT_offDiag_eq T v hf he, offDiag_two_faces_sum T θ φ _ _ _ _
    (sphTriAreaDerivTheta_swap_right θ φ) (sphTriAreaDerivTheta_swap_right θ φ)
    (sphTangentProjA_swap θ φ) (sphTangentProjA_swap θ φ) hkk' hopp]

/-- Closed-form diagonal entry of $H_{\phi\phi}$ over `T.facesAt i`. -/
theorem hessianBlockPP_diag_eq (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3))
    {θ φ : V → ℝ} (hf : IsNonDegenerateEmbedding T (sphCoordMap θ φ)) (i : V) :
    hessianBlockPP T v θ φ i i = (∑ F ∈ (T.facesAt i).attach, faceDiagH2PP T θ φ i F.1 F.2) +
      ∑ j ∈ T.graph.neighborFinset i, diffCotWeight T v (sphCoordMap θ φ) i j *
        (sphX θ φ i * sphX θ φ j + sphY θ φ i * sphY θ φ j + sphZ φ i * sphZ φ j) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hH1K : sphericalHessianH1 T v θ φ (1, i) (1, i) - sphericalHessianK T v θ φ (1, i) (1, i) =
      ∑ j ∈ T.graph.neighborFinset i, diffCotWeight T v (sphCoordMap θ φ) i j *
        (sphX θ φ i * sphX θ φ j + sphY θ φ i * sphY θ φ j + sphZ φ i * sphZ φ j) := by
    rw [h1_apply_eq_inner, diffLaplacian_apply_diag, sphericalHessianK_apply, PiLp.inner_apply,
      Fin.sum_univ_three]
    simp only [h10, ↓reduceIte, sphP_apply, sphQ_apply, sphR_apply, diffLaplacian_mulVec_neighbor,
      sphTangentVec_one, sphTangentPhiPoint_zero, sphTangentPhiPoint_one, sphTangentPhiPoint_two,
      RCLike.inner_apply, conj_trivial, sphX_apply, sphY_apply, sphZ_apply, Finset.sum_mul,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    have hnorm : Real.cos (θ i) * Real.cos (φ i) * (Real.cos (θ i) * Real.cos (φ i)) +
        Real.sin (θ i) * Real.cos (φ i) * (Real.sin (θ i) * Real.cos (φ i)) +
        -Real.sin (φ i) * -Real.sin (φ i) =
      Real.cos (θ i) * Real.sin (φ i) * (Real.cos (θ i) * Real.sin (φ i)) +
        Real.sin (θ i) * Real.sin (φ i) * (Real.sin (θ i) * Real.sin (φ i)) +
        Real.cos (φ i) * Real.cos (φ i) := by
      nlinarith [Real.sin_sq_add_cos_sq (θ i), Real.sin_sq_add_cos_sq (φ i)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hnorm]; ring
  have hH2 := sphericalHessianH2_diag_eq T hf 1 1 i
  simp only [sphTangentVec_one, ← sphTriAreaDerivPhi_eq_inner_triAreaGradI,
    ← sphTangentProjB_eq_inner] at hH2
  have hH2' : -sphericalHessianH2 T θ φ (1, i) (1, i) =
      ∑ F ∈ (T.facesAt i).attach, faceDiagH2PP T θ φ i F.1 F.2 := by
    rw [hH2]; refine Finset.sum_congr rfl fun F _ ↦ ?_
    dsimp only [faceDiagH2PP]; congr 1; ext u w m; rw [faceCornerH2PP_apply]; ring
  rw [hessianBlockPP_apply, sphericalHessian_apply]; linarith

/-- Diagonal entry of $H_{\phi\phi}$ summed over neighbor-edge pairs under flag condition. -/
theorem hessianBlockPP_diag_eq_sum_neighborEdgePairs (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) {θ φ : V → ℝ}
    (hf : IsNonDegenerateEmbedding T (sphCoordMap θ φ)) {i : V}
    (hflag : ∀ j ∈ T.graph.neighborFinset i, ∀ k ∈ T.graph.neighborFinset i,
      j ≠ k → s(j, k) ∈ T.edges → ({i, j, k} : Finset V) ∈ T.faces) :
    hessianBlockPP T v θ φ i i =
      (∑ P ∈ (((T.graph.neighborFinset i).powersetCard 2).filter
          (fun P ↦ ∀ j ∈ P, ∀ k ∈ P, j ≠ k → s(j, k) ∈ T.edges)).attach,
        cornerAngle (faceCornerH2PP θ φ) (insert i P.1) (insert_neighborPair_card T P.2) i
          (Finset.mem_insert_self i P.1)) +
        ∑ j ∈ T.graph.neighborFinset i, diffCotWeight T v (sphCoordMap θ φ) i j *
          (sphX θ φ i * sphX θ φ j + sphY θ φ i * sphY θ φ j + sphZ φ i * sphZ φ j) := by
  rw [hessianBlockPP_diag_eq T v hf i, ← sum_facesAt_eq_sum_neighborPairs T _ hflag]; rfl

/-- Closed-form off-diagonal entry of $H_{\phi\phi}$ on `s(i, j) ∈ T.edges`. -/
theorem hessianBlockPP_offDiag_eq (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3))
    {θ φ : V → ℝ} (hf : IsNonDegenerateEmbedding T (sphCoordMap θ φ)) {i j : V}
    (he : s(i, j) ∈ T.edges) :
    hessianBlockPP T v θ φ i j = (∑ k ∈ T.oppositeVerts i j,
        (1 / (4 * triArea (sphCoordMap θ φ i) (sphCoordMap θ φ j) (sphCoordMap θ φ k))) *
          ((2 * sphTriAreaDerivPhi θ φ i j k) * (2 * sphTriAreaDerivPhi θ φ j k i) +
            (2 * sphTangentProjB θ φ i k i * sphTangentProjB θ φ j j k -
              sphTangentProjB θ φ i j k * sphTangentProjB θ φ j k i))) -
      diffCotWeight T v (sphCoordMap θ φ) i j *
        (sphU θ φ i * sphU θ φ j + sphV θ φ i * sphV θ φ j + sphW φ i * sphW φ j) := by
  have h1 := h1_sub_k_offDiag T v θ φ 1 1 (T.ne_of_mem_edges he)
  have h2 := sphericalHessianH2_offDiag_eq T hf 1 1 he
  simp only [sphTangentVec_one, ← sphTriAreaDerivPhi_eq_inner_triAreaGradI,
    ← sphTangentProjB_eq_inner] at h2
  rw [PiLp.inner_apply, Fin.sum_univ_three] at h1
  simp only [sphTangentVec_one, sphTangentPhiPoint_zero, sphTangentPhiPoint_one,
    sphTangentPhiPoint_two, RCLike.inner_apply, conj_trivial] at h1
  rw [hessianBlockPP_apply, sphericalHessian_apply]
  simp only [sphU_apply, sphV_apply, sphW_apply]
  linear_combination h1 + h2

/-- Two-opposite-triangle form of off-diagonal $H_{\phi\phi}$ on `s(i, j) ∈ T.edges`. -/
theorem hessianBlockPP_offDiag_two_faces (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) {θ φ : V → ℝ}
    (hf : IsNonDegenerateEmbedding T (sphCoordMap θ φ)) {i j k k' : V}
    (he : s(i, j) ∈ T.edges) (hkk' : k ≠ k') (hopp : T.oppositeVerts i j = {k, k'}) :
    hessianBlockPP T v θ φ i j =
      (1 / (4 * triArea (sphCoordMap θ φ i) (sphCoordMap θ φ j) (sphCoordMap θ φ k))) *
        ((2 * sphTriAreaDerivPhi θ φ i j k) * (2 * sphTriAreaDerivPhi θ φ j k i) +
          (2 * sphTangentProjB θ φ i k i * sphTangentProjB θ φ j j k -
            sphTangentProjB θ φ i j k * sphTangentProjB θ φ j k i)) +
      (1 / (4 * triArea (sphCoordMap θ φ k') (sphCoordMap θ φ j) (sphCoordMap θ φ i))) *
        ((2 * sphTriAreaDerivPhi θ φ i k' j) * (2 * sphTriAreaDerivPhi θ φ j i k') +
          (2 * sphTangentProjB θ φ i i k' * sphTangentProjB θ φ j k' j -
            sphTangentProjB θ φ i k' j * sphTangentProjB θ φ j i k')) -
      diffCotWeight T v (sphCoordMap θ φ) i j *
        (sphU θ φ i * sphU θ φ j + sphV θ φ i * sphV θ φ j + sphW φ i * sphW φ j) := by
  rw [hessianBlockPP_offDiag_eq T v hf he, offDiag_two_faces_sum T θ φ _ _ _ _
    (sphTriAreaDerivPhi_swap_right θ φ) (sphTriAreaDerivPhi_swap_right θ φ)
    (sphTangentProjB_swap θ φ) (sphTangentProjB_swap θ φ) hkk' hopp]

/-- Closed-form diagonal entry of $H_{\phi\theta}$ over `T.facesAt i`. -/
theorem hessianBlockPT_diag_eq (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3))
    {θ φ : V → ℝ} (hf : IsNonDegenerateEmbedding T (sphCoordMap θ φ)) (i : V) :
    hessianBlockPT T v θ φ i i = (∑ F ∈ (T.facesAt i).attach, faceDiagH2PT T θ φ i F.1 F.2) +
      ∑ j ∈ T.graph.neighborFinset i, diffCotWeight T v (sphCoordMap θ φ) i j *
        (sphV θ φ i * sphX θ φ j - sphU θ φ i * sphY θ φ j) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hH1K : sphericalHessianH1 T v θ φ (1, i) (0, i) - sphericalHessianK T v θ φ (1, i) (0, i) =
      ∑ j ∈ T.graph.neighborFinset i, diffCotWeight T v (sphCoordMap θ φ) i j *
        (sphV θ φ i * sphX θ φ j - sphU θ φ i * sphY θ φ j) := by
    rw [h1_apply_eq_inner, sphericalHessianK_apply, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [h10, ↓reduceIte, sphP_apply, sphQ_apply, diffLaplacian_mulVec_neighbor,
      sphTangentVec_one, sphTangentVec_zero, sphTangentPhiPoint_zero, sphTangentPhiPoint_one,
      sphTangentPhiPoint_two, sphTangentThetaPoint_zero, sphTangentThetaPoint_one,
      sphTangentThetaPoint_two, RCLike.inner_apply, conj_trivial, sphX_apply, sphY_apply,
      sphU_apply, sphV_apply, ← Finset.sum_sub_distrib, Finset.sum_mul, zero_mul, add_zero]
    rw [show diffLaplacian T v (sphCoordMap θ φ) i i *
        (-(Real.sin (θ i) * Real.sin (φ i)) * (Real.cos (θ i) * Real.cos (φ i)) +
          Real.cos (θ i) * Real.sin (φ i) * (Real.sin (θ i) * Real.cos (φ i))) = 0 by ring,
      zero_sub, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hH2 := sphericalHessianH2_diag_eq T hf 1 0 i
  simp only [sphTangentVec_one, sphTangentVec_zero, ← sphTriAreaDerivPhi_eq_inner_triAreaGradI,
    ← sphTriAreaDerivTheta_eq_inner_triAreaGradI, ← sphTangentProjB_eq_inner,
    ← sphTangentProjA_eq_inner] at hH2
  have hH2' : -sphericalHessianH2 T θ φ (1, i) (0, i) =
      ∑ F ∈ (T.facesAt i).attach, faceDiagH2PT T θ φ i F.1 F.2 := by
    rw [hH2]; refine Finset.sum_congr rfl fun F _ ↦ ?_; dsimp only [faceDiagH2PT]; congr 1
  rw [hessianBlockPT_apply, sphericalHessian_apply]; linarith

/-- Diagonal entry of $H_{\phi\theta}$ summed over neighbor-edge pairs under flag condition. -/
theorem hessianBlockPT_diag_eq_sum_neighborEdgePairs (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) {θ φ : V → ℝ}
    (hf : IsNonDegenerateEmbedding T (sphCoordMap θ φ)) {i : V}
    (hflag : ∀ j ∈ T.graph.neighborFinset i, ∀ k ∈ T.graph.neighborFinset i,
      j ≠ k → s(j, k) ∈ T.edges → ({i, j, k} : Finset V) ∈ T.faces) :
    hessianBlockPT T v θ φ i i =
      (∑ P ∈ (((T.graph.neighborFinset i).powersetCard 2).filter
          (fun P ↦ ∀ j ∈ P, ∀ k ∈ P, j ≠ k → s(j, k) ∈ T.edges)).attach,
        cornerAngle (faceCornerH2PT θ φ) (insert i P.1) (insert_neighborPair_card T P.2) i
          (Finset.mem_insert_self i P.1)) +
        ∑ j ∈ T.graph.neighborFinset i, diffCotWeight T v (sphCoordMap θ φ) i j *
          (sphV θ φ i * sphX θ φ j - sphU θ φ i * sphY θ φ j) := by
  rw [hessianBlockPT_diag_eq T v hf i, ← sum_facesAt_eq_sum_neighborPairs T _ hflag]; rfl

/-- Closed-form off-diagonal entry of $H_{\phi\theta}$ on `s(i, j) ∈ T.edges`. -/
theorem hessianBlockPT_offDiag_eq (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3))
    {θ φ : V → ℝ} (hf : IsNonDegenerateEmbedding T (sphCoordMap θ φ)) {i j : V}
    (he : s(i, j) ∈ T.edges) :
    hessianBlockPT T v θ φ i j = (∑ k ∈ T.oppositeVerts i j,
        (1 / (4 * triArea (sphCoordMap θ φ i) (sphCoordMap θ φ j) (sphCoordMap θ φ k))) *
          ((2 * sphTriAreaDerivPhi θ φ i j k) * (2 * sphTriAreaDerivTheta θ φ j k i) +
            (2 * sphTangentProjB θ φ i k i * sphTangentProjA θ φ j j k -
              sphTangentProjB θ φ i j k * sphTangentProjA θ φ j k i))) -
      diffCotWeight T v (sphCoordMap θ φ) i j *
        (sphV θ φ i * sphX θ φ j - sphU θ φ i * sphY θ φ j) := by
  have h1 := h1_sub_k_offDiag T v θ φ 1 0 (T.ne_of_mem_edges he)
  have h2 := sphericalHessianH2_offDiag_eq T hf 1 0 he
  simp only [sphTangentVec_one, sphTangentVec_zero, ← sphTriAreaDerivPhi_eq_inner_triAreaGradI,
    ← sphTriAreaDerivTheta_eq_inner_triAreaGradI, ← sphTangentProjB_eq_inner,
    ← sphTangentProjA_eq_inner] at h2
  rw [PiLp.inner_apply, Fin.sum_univ_three] at h1
  simp only [sphTangentVec_one, sphTangentVec_zero, sphTangentPhiPoint_zero,
    sphTangentPhiPoint_one, sphTangentPhiPoint_two, sphTangentThetaPoint_zero,
    sphTangentThetaPoint_one, sphTangentThetaPoint_two, RCLike.inner_apply, conj_trivial] at h1
  rw [hessianBlockPT_apply, sphericalHessian_apply]
  simp only [sphX_apply, sphY_apply, sphU_apply, sphV_apply]
  linear_combination h1 + h2

/-- Two-opposite-triangle form of off-diagonal $H_{\phi\theta}$ on `s(i, j) ∈ T.edges`. -/
theorem hessianBlockPT_offDiag_two_faces (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) {θ φ : V → ℝ}
    (hf : IsNonDegenerateEmbedding T (sphCoordMap θ φ)) {i j k k' : V}
    (he : s(i, j) ∈ T.edges) (hkk' : k ≠ k') (hopp : T.oppositeVerts i j = {k, k'}) :
    hessianBlockPT T v θ φ i j =
      (1 / (4 * triArea (sphCoordMap θ φ i) (sphCoordMap θ φ j) (sphCoordMap θ φ k))) *
        ((2 * sphTriAreaDerivPhi θ φ i j k) * (2 * sphTriAreaDerivTheta θ φ j k i) +
          (2 * sphTangentProjB θ φ i k i * sphTangentProjA θ φ j j k -
            sphTangentProjB θ φ i j k * sphTangentProjA θ φ j k i)) +
      (1 / (4 * triArea (sphCoordMap θ φ k') (sphCoordMap θ φ j) (sphCoordMap θ φ i))) *
        ((2 * sphTriAreaDerivPhi θ φ i k' j) * (2 * sphTriAreaDerivTheta θ φ j i k') +
          (2 * sphTangentProjB θ φ i i k' * sphTangentProjA θ φ j k' j -
            sphTangentProjB θ φ i k' j * sphTangentProjA θ φ j i k')) -
      diffCotWeight T v (sphCoordMap θ φ) i j *
        (sphV θ φ i * sphX θ φ j - sphU θ φ i * sphY θ φ j) := by
  rw [hessianBlockPT_offDiag_eq T v hf he, offDiag_two_faces_sum T θ φ _ _ _ _
    (sphTriAreaDerivPhi_swap_right θ φ) (sphTriAreaDerivTheta_swap_right θ φ)
    (sphTangentProjB_swap θ φ) (sphTangentProjA_swap θ φ) hkk' hopp]

end HessianBlocks

end Papers.arxiv_2311_18474
