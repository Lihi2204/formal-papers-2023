/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad N. Ivaki, Emanuel Milman,
   "Uniqueness of solutions to a class of isotropic curvature problems", arXiv:2304.12839,
   https://arxiv.org/abs/2304.12839, DOI: https://doi.org/10.1016/j.aim.2023.109350. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.Geometry.Convex.CentroaffineSupport.PolarDuality
public import PaperLib.Geometry.Convex.MixedVolume.NewtonTensor
public import PaperLib.Geometry.Convex.MixedVolume.SmoothVolume
public import PaperLib.Geometry.IsotropicConvex.Isotropic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total

import PaperLib.Geometry.Convex.MixedVolume.SmoothBilinear
import PaperLib.Geometry.Riemannian.SphereMoments
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem

/-!
# Background Geometry, Spherical Calculus, and Ball/Centroid Characterizations

Formalizes Section 2 (`Background`, lines `119`--`172`) together with the spherical differential
calculus, `.toSphere` Riemannian integration by parts, ball support-function characterizations, and
the cone-volume centroid identity (`Remark 3.3`, `\label{centroid}`, lines `241`--`248`) of
M. N. Ivaki and E. Milman, *Uniqueness of solutions to a class of isotropic curvature problems*
(`arXiv:2304.12839`).

## Main declarations

- **Principal radii & Gauss curvature**: `Papers.«arxiv-2304.12839».principalRadiiSymm`,
  `Papers.«arxiv-2304.12839».principalRadiiSymm_def`,
  `Papers.«arxiv-2304.12839».principalRadiiSymm_zero`,
  `Papers.«arxiv-2304.12839».principalRadiiSymm_one`,
  `Papers.«arxiv-2304.12839».principalRadiiSymm_top`,
  `Papers.«arxiv-2304.12839».principalRadiiSymm_of_gt`,
  `Papers.«arxiv-2304.12839».principalRadiiSymm_pos`,
  `Papers.«arxiv-2304.12839».continuous_principalRadiiSymm`,
  `Papers.«arxiv-2304.12839».contMDiff_principalRadiiSymm`,
  `Papers.«arxiv-2304.12839».inv_gaussCurvature_eq_principalRadiiSymm_top`,
  `Papers.«arxiv-2304.12839».principalRadiiSymm_top_eq_inv_gaussCurvature`,
  `Papers.«arxiv-2304.12839».continuous_gaussCurvature`,
  `Papers.«arxiv-2304.12839».contMDiff_gaussCurvature`,
  `Papers.«arxiv-2304.12839».principalRadiiSymm_vadd`,
  `Papers.«arxiv-2304.12839».gaussCurvature_vadd`,
  `Papers.«arxiv-2304.12839».principalRadiiSymm_unitBall`,
  `Papers.«arxiv-2304.12839».gaussCurvature_unitBall`,
  `Papers.«arxiv-2304.12839».principalRadiiSymm_closedBall`,
  `Papers.«arxiv-2304.12839».gaussCurvature_closedBall_zero`,
  `Papers.«arxiv-2304.12839».principalRadiiSymm_vadd_closedBall`,
  `Papers.«arxiv-2304.12839».gaussCurvature_vadd_closedBall`.
- **Spherical calculus & `.toSphere` integration by parts**:
  `Papers.«arxiv-2304.12839».exists_pos_le_innerSupportFun_sphere`,
  `Papers.«arxiv-2304.12839».innerSupportFun_pos_of_zero_mem_interior`,
  `Papers.«arxiv-2304.12839».norm_gradient_innerSupportFun_pos`,
  `Papers.«arxiv-2304.12839».contMDiff_innerSupportFun_sphere`,
  `Papers.«arxiv-2304.12839».contMDiff_three_innerSupportFun_sphere`,
  `Papers.«arxiv-2304.12839».sphereTangentEquiv_mgradient_comp_coe`,
  `Papers.«arxiv-2304.12839».gradient_innerSupportFun_eq_add_mgradient`,
  `Papers.«arxiv-2304.12839».norm_gradient_innerSupportFun_sq_eq`,
  `Papers.«arxiv-2304.12839».hessian_innerSupportFun_add_mul_inner_eq`,
  `Papers.«arxiv-2304.12839».principalRadiiSymm_one_eq_laplaceBeltrami_add`,
  `Papers.«arxiv-2304.12839».contMDiff_inner_gradient_innerSupportFun`,
  `Papers.«arxiv-2304.12839».contMDiff_two_inner_gradient_innerSupportFun`,
  `Papers.«arxiv-2304.12839».sphereTangentEquiv_mgradient_inner_gradient_eq`,
  `Papers.«arxiv-2304.12839».contMDiff_norm_gradient_innerSupportFun`,
  `Papers.«arxiv-2304.12839».norm_gradient_mul_inner_mgradient_norm_gradient_eq`,
  `Papers.«arxiv-2304.12839».exists_pos_le_inner_tangentialHessian`,
  `Papers.«arxiv-2304.12839».toSphere_volume_eq_smul_riemannianVolume`,
  `Papers.«arxiv-2304.12839».integral_toSphere_eq_smul_integral_riemannianVolume`,
  `Papers.«arxiv-2304.12839».integral_one_toSphere_pos`,
  `Papers.«arxiv-2304.12839».integral_pos_of_continuous_pos_toSphere`,
  `Papers.«arxiv-2304.12839».integral_innerSupportFun_mul_principalRadiiSymm_pos`,
  `Papers.«arxiv-2304.12839».integral_divergence_toSphere_eq_zero`,
  `Papers.«arxiv-2304.12839».integral_mul_divergence_toSphere`,
  `Papers.«arxiv-2304.12839».integral_mul_laplaceBeltrami_toSphere`,
  `Papers.«arxiv-2304.12839».integral_mul_laplaceBeltrami_toSphere_symm`.
- **Constancy, ball characterizations, and cone-volume centroid**:
  `Papers.«arxiv-2304.12839».eq_const_of_mgradient_eq_zero_sphere`,
  `Papers.«arxiv-2304.12839».eq_vadd_closedBall_of_innerSupportFun_eq_add_inner`,
  `Papers.«arxiv-2304.12839».eq_closedBall_of_innerSupportFun_eq_const`,
  `Papers.«arxiv-2304.12839».eq_closedBall_of_mgradient_innerSupportFun_eq_zero`,
  `Papers.«arxiv-2304.12839».integral_coneVolume_gradient_eq_barycenter`,
  `Papers.«arxiv-2304.12839».integral_coneVolume_gradient_eq_zero_iff_barycenter_eq_zero`,
  `Papers.«arxiv-2304.12839».integral_coneVolume_gradient_eq_zero_of_isOriginSymmetric`.

## Source correspondence

Corresponds to `main.tex`:
- Section 2 (`Background`, lines `119`--`172`): `principalRadiiSymm`,
  `inv_gaussCurvature_eq_principalRadiiSymm_top`, `gradient_innerSupportFun_eq_add_mgradient`,
  `norm_gradient_innerSupportFun_sq_eq`, `hessian_innerSupportFun_add_mul_inner_eq`,
  `principalRadiiSymm_of_gt`, `principalRadiiSymm_one_eq_laplaceBeltrami_add`,
  `integral_innerSupportFun_mul_principalRadiiSymm_pos`.
- Section 3 (`lines 195`, `226`, `238`, and `\label{centroid}` lines `241`--`248`) & Section 4
  (`line 329`): `sphereTangentEquiv_mgradient_inner_gradient_eq`,
  `norm_gradient_mul_inner_mgradient_norm_gradient_eq`, `exists_pos_le_inner_tangentialHessian`,
  `integral_coneVolume_gradient_eq_barycenter`,
  `integral_coneVolume_gradient_eq_zero_iff_barycenter_eq_zero`,
  `integral_coneVolume_gradient_eq_zero_of_isOriginSymmetric`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_12839

open Bundle Filter Manifold MeasureTheory Metric Module Set Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Matrix Pointwise

open _root_.ConvexBody

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### Private ambient and spherical helpers -/

section Helpers

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))
private abbrev Sph (n : ℕ) := Metric.sphere (0 : Euc n) 1

private lemma sphere_val_ne_zero {E : Type*} [NormedAddCommGroup E] (u : Metric.sphere (0 : E) 1) :
    (u : E) ≠ 0 := fun h0 ↦ by
  have h := norm_eq_of_mem_sphere u; rw [h0, norm_zero] at h; norm_num at h

private lemma norm_inv_smul_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_pos_iff.mpr hx).ne']

private def unitDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} (hx : x ≠ 0) :
    Metric.sphere (0 : E) 1 :=
  ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_inv_smul_eq_one hx)⟩

private lemma norm_smul_unitDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    (hx : x ≠ 0) : ‖x‖ • (unitDir hx : E) = x := by
  simp [unitDir, smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hx).ne']

private def northPole (n : ℕ) : Sph n :=
  ⟨EuclideanSpace.basisFun (Fin (n + 1)) ℝ 0,
    mem_sphere_zero_iff_norm.mpr ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).orthonormal.1 0)⟩

private lemma finrank_orth_sphere_succ (n : ℕ) (x : Sph n) :
    Module.finrank ℝ (ℝ ∙ (x : Euc n))ᗮ = n :=
  finrank_orth_span_sphere (Nat.le_add_left 1 n) x

private lemma contMDiff_comp_coe_sphere_of_contDiffOn {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : WithTop ℕ∞} {f : Euc n → F}
    (hf : ContDiffOn ℝ m f ({0}ᶜ : Set (Euc n))) :
    ContMDiff (𝓡 n) 𝓘(ℝ, F) m (fun x : Sph n ↦ f x.1) := fun x ↦
  (hf.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds
    (sphere_val_ne_zero x))).contMDiffAt.comp x (contMDiff_coe_sphere x)

private lemma contDiffOn_gradient_of_contDiffOn {n : ℕ} {m : ℕ} {h : Euc n → ℝ}
    (hh : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) h ({0}ᶜ : Set (Euc n))) :
    ContDiffOn ℝ m (gradient h) ({0}ᶜ : Set (Euc n)) :=
  (InnerProductSpace.toDual ℝ (Euc n)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (fun _ hz ↦ ((hh.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hz)).fderiv_right
      (m := m) le_rfl).contDiffWithinAt)

private lemma differentiableAt_gradient_of_contDiffOn {n : ℕ} {h : Euc n → ℝ}
    (hh : ContDiffOn ℝ 2 h ({0}ᶜ : Set (Euc n))) {z : Euc n} (hz : z ≠ 0) :
    DifferentiableAt ℝ (gradient h) z :=
  ((contDiffOn_gradient_of_contDiffOn (m := 1) hh).contDiffAt
    (isClosed_singleton.isOpen_compl.mem_nhds hz)).differentiableAt one_ne_zero

private lemma continuousOn_fderiv_gradient {n : ℕ} {h : Euc n → ℝ}
    (hh : ContDiffOn ℝ 2 h ({0}ᶜ : Set (Euc n))) :
    ContinuousOn (fun z : Euc n ↦ fderiv ℝ (gradient h) z) ({0}ᶜ : Set (Euc n)) :=
  (contDiffOn_gradient_of_contDiffOn (m := 1) hh).continuousOn_fderiv_of_isOpen
    isClosed_singleton.isOpen_compl le_rfl

private lemma contDiff_elemSymm_clm (n k : ℕ) :
    ContDiff ℝ ∞ (fun M : Euc n →L[ℝ] Euc n ↦ LinearMap.elemSymm k M.toLinearMap) := by
  have hdet : ContDiff ℝ ∞ (fun M : Euc n →L[ℝ] Euc n ↦ LinearMap.det M.toLinearMap) := by
    let b := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
    rw [show (fun M : Euc n →L[ℝ] Euc n ↦ LinearMap.det M.toLinearMap) =
        fun M ↦ ∑ σ : Equiv.Perm (Fin (n + 1)), Equiv.Perm.sign σ • ∏ i : Fin (n + 1),
          (innerSL ℝ (EuclideanSpace.single (σ i) (1 : ℝ)))
            (M (EuclideanSpace.single i (1 : ℝ))) from funext fun M ↦ by
          rw [← LinearMap.det_toMatrix b, Matrix.det_apply]
          refine Finset.sum_congr rfl fun σ _ ↦ congrArg _ (Finset.prod_congr rfl fun i _ ↦ ?_)
          simp [LinearMap.toMatrix_apply, b, EuclideanSpace.inner_single_left]]
    refine ContDiff.sum fun σ _ ↦ ContDiff.const_smul _ ?_
    have hfin : ∀ s : Finset (Fin (n + 1)), ContDiff ℝ ∞ (fun M : Euc n →L[ℝ] Euc n ↦
        ∏ i ∈ s, (innerSL ℝ (EuclideanSpace.single (σ i) (1 : ℝ)))
          (M (EuclideanSpace.single i (1 : ℝ)))) := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using (contDiff_const : ContDiff ℝ ∞ fun _ : Euc n →L[ℝ] Euc n ↦ (1 : ℝ))
      | insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact ((innerSL ℝ _).contDiff.comp
          (ContinuousLinearMap.apply ℝ (Euc n) (EuclideanSpace.single a (1 : ℝ))).contDiff).mul ih
    exact hfin Finset.univ
  by_cases hk : k ≤ Module.finrank ℝ (Euc n)
  · have hrew : (fun M : Euc n →L[ℝ] Euc n ↦ LinearMap.elemSymm k M.toLinearMap) =
        fun M ↦ (((Module.finrank ℝ (Euc n)).choose k : ℝ) *
          (1 / ((Module.finrank ℝ (Euc n)).factorial : ℝ))) *
          ∑ I : Finset (Fin (Module.finrank ℝ (Euc n))),
            (-1 : ℝ) ^ (Module.finrank ℝ (Euc n) - I.card) *
              LinearMap.det ((∑ i ∈ I, if i.1 < k then M
                else ContinuousLinearMap.id ℝ (Euc n)).toLinearMap) := by
      funext M
      rw [LinearMap.elemSymm_of_le hk, LinearMap.mixedDiscriminant_def, mul_assoc]; congr 2
      refine Finset.sum_congr rfl fun I _ ↦ congrArg (_ * LinearMap.det ·) ?_
      rw [ContinuousLinearMap.toLinearMap_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> rfl
    rw [hrew]
    refine contDiff_const.mul (ContDiff.sum fun I _ ↦ contDiff_const.mul (hdet.comp ?_))
    exact ContDiff.sum fun i _ ↦ by split_ifs; exacts [contDiff_id, contDiff_const]
  · rw [show (fun M : Euc n →L[ℝ] Euc n ↦ LinearMap.elemSymm k M.toLinearMap) = fun _ ↦ 0 from
      funext fun M ↦ LinearMap.elemSymm_of_gt (Nat.lt_of_not_ge hk) M.toLinearMap]
    exact contDiff_const

private lemma elemSymm_eq_elemSymm_orth_of_map_self_eq_zero {n : ℕ} (x : Sph n)
    {L : Euc n →L[ℝ] Euc n} (hL_sym : ∀ u v, ⟪L u, v⟫_ℝ = ⟪u, L v⟫_ℝ) (hLx : L x.1 = 0)
    (k : ℕ) : LinearMap.elemSymm k
        ((((ℝ ∙ x.1)ᗮ.orthogonalProjectionOnto.comp L).comp (ℝ ∙ x.1)ᗮ.subtypeL).toLinearMap) =
      LinearMap.elemSymm k L.toLinearMap := by
  let W : Submodule ℝ (Euc n) := (ℝ ∙ x.1)ᗮ
  let T : W →ₗ[ℝ] W := ((W.orthogonalProjectionOnto.comp L).comp W.subtypeL).toLinearMap
  have hLW (w : W) : L w.1 ∈ W := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← hL_sym, hLx, inner_zero_left]
  have hT_coe (w : W) : (T w : Euc n) = L w.1 := W.starProjection_eq_self_iff.mpr (hLW w)
  have hT_sym : T.IsSymmetric := fun v w ↦ by
    change ⟪(T v : Euc n), (w : Euc n)⟫_ℝ = ⟪(v : Euc n), (T w : Euc n)⟫_ℝ
    rw [hT_coe, hT_coe, hL_sym]
  have hdimW : Module.finrank ℝ W = n := finrank_orth_sphere_succ n x
  let b : OrthonormalBasis (Fin n) ℝ W := hT_sym.eigenvectorBasis hdimW
  let lam : Fin n → ℝ := hT_sym.eigenvalues hdimW
  let vec : Fin (n + 1) → Euc n := Fin.cons x.1 (fun i ↦ (b i : Euc n))
  have hon : Orthonormal ℝ vec := by
    refine ⟨fun j ↦ Fin.cases (norm_eq_of_mem_sphere x)
      (fun i ↦ by simpa only [vec, Fin.cons_succ, Submodule.norm_coe] using b.orthonormal.1 i) j,
      fun i j hij ↦ ?_⟩
    refine Fin.cases (Fin.cases (fun h : (0 : Fin (n + 1)) ≠ 0 ↦ (h rfl).elim)
        (fun r _ ↦ Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b r).2) j)
      (fun r ↦ Fin.cases (fun _ ↦ by
          dsimp only [vec, Fin.cons_zero, Fin.cons_succ]; rw [real_inner_comm]
          exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b r).2)
        (fun s hrs ↦ b.orthonormal.2 fun h ↦ hrs (congrArg Fin.succ h)) j) i hij
  have hcard : Fintype.card (Fin (n + 1)) = Module.finrank ℝ (Euc n) := by
    rw [Fintype.card_fin, finrank_euclideanSpace_fin]
  let B : OrthonormalBasis (Fin (n + 1)) ℝ (Euc n) :=
    (basisOfOrthonormalOfCardEqFinrank hon hcard).toOrthonormalBasis
      (by rwa [coe_basisOfOrthonormalOfCardEqFinrank])
  have hB_coe (j : Fin (n + 1)) : B j = vec j := by
    simp [B, Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
  let μ : Fin (n + 1) → ℝ := Fin.cons 0 lam
  have hLB (j : Fin (n + 1)) : L.toLinearMap (B j) = μ j • B j := by
    rw [hB_coe]; refine Fin.cases (by simp [vec, μ, hLx]) (fun i ↦ ?_) j
    dsimp only [vec, μ, Fin.cons_succ]; change L (b i : Euc n) = lam i • (b i : Euc n)
    rw [← hT_coe]
    simpa only [b, lam, Submodule.coe_smul, RCLike.ofReal_real_eq_id, id_eq] using
      congrArg Subtype.val (hT_sym.apply_eigenvectorBasis hdimW i)
  rw [LinearMap.elemSymm_eq_sum_powersetCard_of_orthonormalBasis b
      (fun i ↦ hT_sym.apply_eigenvectorBasis hdimW i) k,
    LinearMap.elemSymm_eq_sum_powersetCard_of_orthonormalBasis B hLB k]
  let emb : Fin n ↪ Fin (n + 1) := ⟨Fin.succ, Fin.succ_injective n⟩
  have huniv : (Finset.univ : Finset (Fin (n + 1))) =
      insert 0 ((Finset.univ : Finset (Fin n)).map emb) := by
    ext j; exact Fin.cases (by simp) (fun i ↦ by simp [emb]) j
  have hnotmem : (0 : Fin (n + 1)) ∉ (Finset.univ : Finset (Fin n)).map emb := by simp [emb]
  cases k with
  | zero => simp
  | succ k' =>
    rw [huniv, Finset.powersetCard_succ_insert hnotmem, Finset.sum_union]
    · have hzero :
          ∑ J ∈ ((Finset.univ.map emb).powersetCard k').image (insert 0), ∏ j ∈ J, μ j = 0 := by
        refine Finset.sum_eq_zero fun J hJ ↦ ?_
        rcases Finset.mem_image.mp hJ with ⟨I, hI, rfl⟩
        rw [Finset.prod_insert (fun h ↦ hnotmem ((Finset.mem_powersetCard.mp hI).1 h))]; simp [μ]
      rw [hzero, add_zero, Finset.powersetCard_map, Finset.sum_map]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      change (∏ i ∈ I, lam i) = ∏ j ∈ I.map emb, μ j; rw [Finset.prod_map]; rfl
    · rw [Finset.disjoint_left]; rintro J hJ₁ hJ₂
      rcases Finset.mem_image.mp hJ₂ with ⟨I, _, rfl⟩
      exact hnotmem ((Finset.mem_powersetCard.mp hJ₁).1 (Finset.mem_insert_self 0 I))

private lemma elemSymm_tangentialHessian_eq_fderiv_gradient {n : ℕ} {K : ConvexBody (Euc n)}
    (hK2 : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set (Euc n))) (k : ℕ) (x : Sph n) :
    LinearMap.elemSymm k (tangentialHessian K.innerSupportFun x.1) =
      LinearMap.elemSymm k (fderiv ℝ (gradient K.innerSupportFun) x.1).toLinearMap := by
  rw [tangentialHessian_def]
  exact elemSymm_eq_elemSymm_orth_of_map_self_eq_zero x
    (inner_fderiv_gradient_symm hK2 (sphere_val_ne_zero x))
    (fderiv_gradient_self hK2 (fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc)
      (sphere_val_ne_zero x)) k

end Helpers

/-! ### Section 1: Principal radii symmetric functions and Gauss curvature -/

section PrincipalRadiiAndGaussCurvature

variable {n : ℕ}

/-- The `k`-th elementary symmetric function $\sigma_k(\tau)$ of the principal radii of curvature of
`K` at `x ∈ S^n`, defined as `LinearMap.elemSymm k` of `tangentialHessian K.innerSupportFun x.1`. -/
def principalRadiiSymm (k : ℕ) (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : ℝ :=
  LinearMap.elemSymm k (tangentialHessian K.innerSupportFun x.1)

/-- Definitional unfolding of `Papers.«arxiv-2304.12839».principalRadiiSymm`. -/
theorem principalRadiiSymm_def (k : ℕ) (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    principalRadiiSymm k K x = LinearMap.elemSymm k (tangentialHessian K.innerSupportFun x.1) := by
  rfl

/-- Zeroth elementary symmetric function $\sigma_0 = 1$. -/
@[simp, grind =]
theorem principalRadiiSymm_zero (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    principalRadiiSymm 0 K x = 1 := LinearMap.elemSymm_zero _

/-- First elementary symmetric function $\sigma_1 = \mathrm{tr}(A[h])$. -/
theorem principalRadiiSymm_one (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    principalRadiiSymm 1 K x =
      LinearMap.trace ℝ (ℝ ∙ x.1)ᗮ (tangentialHessian K.innerSupportFun x.1) :=
  LinearMap.elemSymm_one _

/-- Top elementary symmetric function $\sigma_n = \det(A[h])$. -/
theorem principalRadiiSymm_top (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    principalRadiiSymm n K x = LinearMap.det (tangentialHessian K.innerSupportFun x.1) := by
  rw [principalRadiiSymm_def, ← LinearMap.elemSymm_finrank]
  exact congrArg (LinearMap.elemSymm · _) (finrank_orth_sphere_succ n x).symm

/-- Vanishing of $\sigma_k$ for $k > n$ (in particular $\sigma_{n+1} = 0$). -/
@[simp, grind =]
theorem principalRadiiSymm_of_gt {k : ℕ} (hk : n < k)
    (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    principalRadiiSymm k K x = 0 := by
  rw [principalRadiiSymm_def]
  exact LinearMap.elemSymm_of_gt ((finrank_orth_sphere_succ n x).trans_lt hk) _

/-- Reciprocal relation `(K.gaussCurvature x)⁻¹ = principalRadiiSymm n K x`. -/
@[simp, grind =]
theorem inv_gaussCurvature_eq_principalRadiiSymm_top
    (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (K.gaussCurvature x)⁻¹ = principalRadiiSymm n K x := by
  rw [ConvexBody.gaussCurvature_def, inv_inv, principalRadiiSymm_top]

/-- Identity $\sigma_n = \mathcal{K}^{-1}$ between the top elementary symmetric function of
principal radii and reciprocal Gauss curvature. -/
theorem principalRadiiSymm_top_eq_inv_gaussCurvature
    (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    principalRadiiSymm n K x = (K.gaussCurvature x)⁻¹ :=
  (inv_gaussCurvature_eq_principalRadiiSymm_top K x).symm

section ImplicitBody

variable {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))}

/-- On a `C²_+` convex body, $\sigma_k > 0$ for every $k \le n$. -/
theorem principalRadiiSymm_pos (hK : K.IsC2Plus) {k : ℕ} (hk : k ≤ n)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    0 < principalRadiiSymm k K x := by
  rw [principalRadiiSymm_def]
  exact (tangentialHessian_isSymmetric (isC2Plus_iff.mp hK).1
    (sphere_val_ne_zero x)).elemSymm_pos_of_pos
      (fun v hv ↦ by rw [real_inner_comm]; exact hK.tangentialHessian_pos x hv)
      (hk.trans_eq (finrank_orth_sphere_succ n x).symm)

/-- Continuity of $\sigma_k$ on $\mathbb{S}^n$ for any `C²_+` convex body. -/
theorem continuous_principalRadiiSymm (hK : K.IsC2Plus) (k : ℕ) :
    Continuous (principalRadiiSymm k K) := by
  have hK2 := (isC2Plus_iff.mp hK).1
  rw [show principalRadiiSymm k K =
      (fun M : Euc n →L[ℝ] Euc n ↦ LinearMap.elemSymm k M.toLinearMap) ∘
        (fun x : Sph n ↦ fderiv ℝ (gradient K.innerSupportFun) x.1) from
    funext fun x ↦ elemSymm_tangentialHessian_eq_fderiv_gradient hK2 k x]
  exact (contDiff_elemSymm_clm n k).continuous.comp
    ((continuousOn_fderiv_gradient hK2).comp_continuous continuous_subtype_val sphere_val_ne_zero)

/-- `C¹` manifold smoothness of $\sigma_k$ on $\mathbb{S}^n$ when `K.innerSupportFun` is `C³` on
$\mathbb{R}^{n+1} \setminus \{0\}$. -/
theorem contMDiff_principalRadiiSymm
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (k : ℕ) : ContMDiff (𝓡 n) 𝓘(ℝ) 1 (principalRadiiSymm k K) := by
  have hK2 : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set (Euc n)) := hK3.of_le (by norm_num)
  have hgrad_c2 := contDiffOn_gradient_of_contDiffOn (m := 2) hK3
  have hfderiv_c1 : ContDiffOn ℝ 1 (fun z : Euc n ↦ fderiv ℝ (gradient K.innerSupportFun) z)
      ({0}ᶜ : Set (Euc n)) := fun _ hz ↦
    ((hgrad_c2.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hz)).fderiv_right
      (m := 1) le_rfl).contDiffWithinAt
  rw [show principalRadiiSymm k K = fun x : Sph n ↦
    LinearMap.elemSymm k (fderiv ℝ (gradient K.innerSupportFun) x.1).toLinearMap from
    funext fun x ↦ elemSymm_tangentialHessian_eq_fderiv_gradient hK2 k x]
  exact ((contDiff_elemSymm_clm n k).of_le (by simp)).contMDiff.comp
    (contMDiff_comp_coe_sphere_of_contDiffOn hfderiv_c1)

/-- Continuity of `ConvexBody.gaussCurvature` on $\mathbb{S}^n$ for any `C²_+` convex body. -/
theorem continuous_gaussCurvature (hK : K.IsC2Plus) : Continuous K.gaussCurvature := by
  rw [show K.gaussCurvature = fun x ↦ (principalRadiiSymm n K x)⁻¹ from
    funext fun x ↦ by rw [ConvexBody.gaussCurvature_def, principalRadiiSymm_top]]
  exact (continuous_principalRadiiSymm hK n).inv₀ fun x ↦
    (principalRadiiSymm_pos hK le_rfl x).ne'

/-- `C¹` manifold smoothness of `ConvexBody.gaussCurvature` on $\mathbb{S}^n$ when `K` is `C²_+`
and `K.innerSupportFun` is `C³` on $\mathbb{R}^{n+1} \setminus \{0\}$. -/
theorem contMDiff_gaussCurvature (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    ContMDiff (𝓡 n) 𝓘(ℝ) 1 K.gaussCurvature := by
  have hm := contMDiff_principalRadiiSymm hK3 n
  rw [show K.gaussCurvature = fun x ↦ (principalRadiiSymm n K x)⁻¹ from
    funext fun x ↦ by rw [ConvexBody.gaussCurvature_def, principalRadiiSymm_top]]
  exact fun x ↦ (contDiffAt_inv ℝ (principalRadiiSymm_pos hK le_rfl x).ne').contMDiffAt.comp x
    (hm x)

/-- Translation invariance of `principalRadiiSymm` for `C²` support functions. -/
theorem principalRadiiSymm_vadd
    (hK : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (v : EuclideanSpace ℝ (Fin (n + 1))) (k : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    principalRadiiSymm k (v +ᵥ K) x = principalRadiiSymm k K x := by
  rw [principalRadiiSymm_def, principalRadiiSymm_def,
    tangentialHessian_vadd hK v (sphere_val_ne_zero x)]

/-- Translation invariance of `ConvexBody.gaussCurvature` for `C²` support functions. -/
theorem gaussCurvature_vadd
    (hK : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (v : EuclideanSpace ℝ (Fin (n + 1)))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (v +ᵥ K).gaussCurvature x = K.gaussCurvature x := by
  rw [ConvexBody.gaussCurvature_def, ConvexBody.gaussCurvature_def,
    tangentialHessian_vadd hK v (sphere_val_ne_zero x)]

end ImplicitBody

/-- Exact evaluation of `principalRadiiSymm` on `unitBall (n + 1)`: $\sigma_k = \binom{n}{k}$. -/
@[simp, grind =]
theorem principalRadiiSymm_unitBall (k : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    principalRadiiSymm k (unitBall (n + 1)) x = (n.choose k : ℝ) := by
  rw [principalRadiiSymm_def, tangentialHessian_unitBall, LinearMap.elemSymm_id,
    finrank_orth_sphere_succ]

/-- Exact evaluation of `ConvexBody.gaussCurvature` on `unitBall (n + 1)`:
$\mathcal{K} \equiv 1$. -/
@[simp, grind =]
theorem gaussCurvature_unitBall (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (unitBall (n + 1)).gaussCurvature x = 1 := by
  rw [unitBall_def, ConvexBody.gaussCurvature_closedBall_one]

private lemma tangentialHessian_closedBall_zero_eq {r : ℝ} (hr : 0 < r) (x : Sph n) :
    tangentialHessian (ConvexBody.closedBall (0 : Euc n) r hr.le).innerSupportFun x.1 =
      r • LinearMap.id := by
  have hsupp : (ConvexBody.closedBall (0 : Euc n) r hr.le).innerSupportFun =
      fun z ↦ r * (unitBall (n + 1)).innerSupportFun z := by
    ext z
    rw [innerSupportFun_unitBall, innerSupportFun_eq_supportFun_toDual, supportFun_closedBall]
    simp [InnerProductSpace.toDual_apply_apply]
  rw [hsupp, tangentialHessian_const_mul_of_contDiffOn
    (isC2Plus_iff.mp (isC2Plus_unitBall (n + 1))).1 r (sphere_val_ne_zero x),
    tangentialHessian_unitBall]

/-- Exact evaluation of `principalRadiiSymm` on the centered ball of radius `r > 0`. -/
@[simp, grind =]
theorem principalRadiiSymm_closedBall {r : ℝ} (hr : 0 < r) (k : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    principalRadiiSymm k (ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) r hr.le) x =
      (n.choose k : ℝ) * r ^ k := by
  rw [principalRadiiSymm_def, tangentialHessian_closedBall_zero_eq hr, LinearMap.elemSymm_smul,
    LinearMap.elemSymm_id, finrank_orth_sphere_succ, mul_comm]

/-- Exact evaluation of `ConvexBody.gaussCurvature` on the centered ball of radius `r > 0`. -/
@[simp, grind =]
theorem gaussCurvature_closedBall_zero {r : ℝ} (hr : 0 < r)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) r hr.le).gaussCurvature x =
      (r ^ n)⁻¹ := by
  rw [ConvexBody.gaussCurvature_closedBall 0 hr x, finrank_euclideanSpace_fin,
    Nat.add_sub_cancel]

/-- Exact evaluation of `principalRadiiSymm` on a shifted ball `v +ᵥ closedBall 0 r hr.le`. -/
@[simp, grind =]
theorem principalRadiiSymm_vadd_closedBall (v : EuclideanSpace ℝ (Fin (n + 1))) {r : ℝ} (hr : 0 < r)
    (k : ℕ) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    principalRadiiSymm k
        (v +ᵥ ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) r hr.le) x =
      (n.choose k : ℝ) * r ^ k := by
  rw [principalRadiiSymm_vadd (isC2Plus_iff.mp (IsC2Plus.closedBall 0 hr)).1,
    principalRadiiSymm_closedBall hr]

/-- Exact evaluation of `ConvexBody.gaussCurvature` on a shifted ball
`v +ᵥ closedBall 0 r hr.le`. -/
@[simp, grind =]
theorem gaussCurvature_vadd_closedBall (v : EuclideanSpace ℝ (Fin (n + 1))) {r : ℝ} (hr : 0 < r)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (v +ᵥ ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) r hr.le).gaussCurvature x =
      (r ^ n)⁻¹ := by
  rw [gaussCurvature_vadd (isC2Plus_iff.mp (IsC2Plus.closedBall 0 hr)).1,
    gaussCurvature_closedBall_zero hr]

end PrincipalRadiiAndGaussCurvature

/-! ### Section 2: Spherical differential calculus and `.toSphere` integration by parts -/

section SphericalCalculus

variable {n : ℕ}

/-- Extrinsic orthogonal-projection formula for the Riemannian gradient on $\mathbb{S}^n$ of the
restriction of an ambient differentiable function $F : \mathbb{R}^{n+1} \to \mathbb{R}$:
$d\iota_x(\bar{\nabla}(F|_{\mathbb{S}^n})(x)) = P_{x^\perp}(\nabla F(x))$. -/
theorem sphereTangentEquiv_mgradient_comp_coe
    {F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hF : DifferentiableAt ℝ F x.1) :
    TauCeti.sphereTangentEquiv x (TauCeti.Manifold.mgradient (𝓡 n) (F ∘ Subtype.val) x) =
      (ℝ ∙ x.1)ᗮ.orthogonalProjectionOnto (gradient F x.1) := by
  let g_perp : (ℝ ∙ x.1)ᗮ := (ℝ ∙ x.1)ᗮ.orthogonalProjectionOnto (gradient F x.1)
  have heq : TauCeti.Manifold.mgradient (𝓡 n) (F ∘ Subtype.val) x =
      (TauCeti.sphereTangentEquiv x).symm g_perp := by
    refine (TauCeti.Manifold.eq_mgradient_iff.mpr fun v ↦ ?_).symm
    have hι : MDifferentiableAt (𝓡 n) 𝓘(ℝ, Euc n) Subtype.val x :=
      (contMDiff_coe_sphere (m := 1) x).mdifferentiableAt one_ne_zero
    rw [← (TauCeti.sphereTangentEquiv x).inner_map_map, LinearIsometryEquiv.apply_symm_apply,
      Submodule.coe_inner, Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.inner_starProjection_left_eq_right,
      (ℝ ∙ x.1)ᗮ.starProjection_eq_self_iff.mpr (TauCeti.sphereTangentEquiv x v).2,
      TauCeti.coe_sphereTangentEquiv_apply, ← mvfderiv_apply_eq_mfderiv_apply,
      ← InnerProductSpace.toDual_apply_apply, toDual_gradient,
      TauCeti.mvfderiv_comp_apply_of_differentiableAt hF hι v]
  rw [heq, LinearIsometryEquiv.apply_symm_apply]

private lemma starProjection_orth_span_sphere (x : Sph n) (v : Euc n) :
    (ℝ ∙ x.1)ᗮ.starProjection v = v - ⟪x.1, v⟫_ℝ • x.1 := by
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow,
      mul_one, sub_self]
  · rw [sub_sub_cancel, Submodule.orthogonal_orthogonal]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x.1)

section SupportCalculusOnSphere

variable {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))}

/-- If `0 ∈ interior K`, then `K.innerSupportFun` admits a uniform positive lower bound on
$\mathbb{S}^n$. -/
theorem exists_pos_le_innerSupportFun_sphere
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      δ ≤ K.innerSupportFun x.1 := by
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  refine ⟨δ / 2, half_pos hδ_pos, fun x ↦ ?_⟩
  have hmem : (δ / 2) • x.1 ∈ (K : Set (Euc n)) := hball (Metric.mem_ball.mpr (by
    rw [dist_zero_right, norm_smul, norm_eq_of_mem_sphere x, mul_one,
      Real.norm_of_nonneg (half_pos hδ_pos).le]; linarith))
  have hle := K.inner_le_innerSupportFun x.1 hmem
  rwa [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow,
    mul_one] at hle

/-- If `0 ∈ interior K`, then `0 < K.innerSupportFun x.1` for every `x ∈ S^n`. -/
theorem innerSupportFun_pos_of_zero_mem_interior
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : 0 < K.innerSupportFun x.1 := by
  obtain ⟨δ, hδ, hle⟩ := exists_pos_le_innerSupportFun_sphere h0; exact hδ.trans_le (hle x)

/-- For a `C²_+` convex body with `0 ∈ interior K`, `0 < ‖gradient K.innerSupportFun x.1‖` at
every `x ∈ S^n`. -/
theorem norm_gradient_innerSupportFun_pos (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    0 < ‖gradient K.innerSupportFun x.1‖ := by
  refine norm_pos_iff.mpr fun hg0 ↦ ?_
  have heuler := inner_gradient_self_eq (isC2Plus_iff.mp hK).1
    (fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc) (sphere_val_ne_zero x)
  rw [hg0, inner_zero_left] at heuler
  exact (innerSupportFun_pos_of_zero_mem_interior h0 x).ne heuler

/-- For a `C²_+` convex body, the restricted support function `K.innerSupportFun ∘ Subtype.val` on
$\mathbb{S}^n$ is `C²`. -/
theorem contMDiff_innerSupportFun_sphere (hK : K.IsC2Plus) :
    ContMDiff (𝓡 n) 𝓘(ℝ) 2
      (K.innerSupportFun ∘
        (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → _)) :=
  contMDiff_comp_coe_sphere_of_contDiffOn (isC2Plus_iff.mp hK).1

/-- If `K.innerSupportFun` is `C³` on $\mathbb{R}^{n+1} \setminus \{0\}$, its restriction to
$\mathbb{S}^n$ is `C³`. -/
theorem contMDiff_three_innerSupportFun_sphere
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    ContMDiff (𝓡 n) 𝓘(ℝ) 3
      (K.innerSupportFun ∘
        (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → _)) :=
  contMDiff_comp_coe_sphere_of_contDiffOn hK3

/-- **Inverse Gauss map decomposition** on a `C²_+` convex body:
$Dh(x) = h(x)\, x + d\iota_x(\bar{\nabla} h(x))$ for every $x \in \mathbb{S}^n$. -/
theorem gradient_innerSupportFun_eq_add_mgradient (hK : K.IsC2Plus)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    gradient K.innerSupportFun x.1 = K.innerSupportFun x.1 • x.1 +
      (TauCeti.sphereTangentEquiv x
        (TauCeti.Manifold.mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x) :
        EuclideanSpace ℝ (Fin (n + 1))) := by
  have hK2 := (isC2Plus_iff.mp hK).1
  have hdiff : DifferentiableAt ℝ K.innerSupportFun x.1 :=
    (hK2.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds
      (sphere_val_ne_zero x))).differentiableAt (by norm_num)
  have hin : ⟪x.1, gradient K.innerSupportFun x.1⟫_ℝ = K.innerSupportFun x.1 := by
    rw [real_inner_comm]; exact inner_gradient_self_eq hK2
      (fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc) (sphere_val_ne_zero x)
  rw [sphereTangentEquiv_mgradient_comp_coe hdiff, Submodule.coe_orthogonalProjectionOnto_apply,
    starProjection_orth_span_sphere, hin, add_sub_cancel]

/-- **Pythagorean norm identity** $\|Dh(x)\|^2 = h(x)^2 + \|\bar{\nabla} h(x)\|_{\bar{g}}^2$ on a
`C²_+` convex body for every $x \in \mathbb{S}^n$. -/
theorem norm_gradient_innerSupportFun_sq_eq (hK : K.IsC2Plus)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ‖gradient K.innerSupportFun x.1‖ ^ 2 = K.innerSupportFun x.1 ^ 2 +
      ‖TauCeti.Manifold.mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x‖ ^ 2 := by
  let w := TauCeti.sphereTangentEquiv x
    (TauCeti.Manifold.mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x)
  have horth : ⟪K.innerSupportFun x.1 • x.1, (w : Euc n)⟫_ℝ = 0 := by
    rw [real_inner_smul_left, Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2, mul_zero]
  rw [gradient_innerSupportFun_eq_add_mgradient hK x, norm_add_sq_real, horth, mul_zero, add_zero,
    norm_smul, norm_eq_of_mem_sphere x, mul_one, Real.norm_eq_abs, sq_abs, Submodule.norm_coe,
    LinearIsometryEquiv.norm_map]

/-- **Intrinsic spherical Hessian identity** relating $\bar{\nabla}^2 h + h \bar{g}$ on
$T_x \mathbb{S}^n$ to the ambient `tangentialHessian` operator $A[h]$ on $(x^\perp)$. -/
theorem hessian_innerSupportFun_add_mul_inner_eq (hK : K.IsC2Plus)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (v₁ v₂ : TangentSpace (𝓡 n) x) :
    TauCeti.Manifold.hessian (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x v₁ v₂ +
        K.innerSupportFun x.1 * ⟪v₁, v₂⟫_ℝ =
      ⟪TauCeti.sphereTangentEquiv x v₁,
        tangentialHessian K.innerSupportFun x.1 (TauCeti.sphereTangentEquiv x v₂)⟫_ℝ := by
  have hK2 := (isC2Plus_iff.mp hK).1
  have hcont2 : ContDiffAt ℝ 2 K.innerSupportFun x.1 :=
    hK2.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds (sphere_val_ne_zero x))
  have heuler : fderiv ℝ K.innerSupportFun x.1 x.1 = K.innerSupportFun x.1 := by
    simpa using TauCeti.fderiv_apply_self_of_homogeneous (ℓ := 1)
      (hcont2.differentiableAt (by norm_num))
      (fun t ht ↦ by simpa using K.innerSupportFun_smul_of_nonneg x.1 ht.le)
  let e := (InnerProductSpace.toDual ℝ (Euc n)).toContinuousLinearEquiv
  have hgrad_fd : fderiv ℝ (gradient K.innerSupportFun) x.1 =
      e.symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ K.innerSupportFun) x.1) :=
    (e.symm.toContinuousLinearMap.hasFDerivAt.comp x.1
      ((hcont2.fderiv_right le_rfl).differentiableAt one_ne_zero).hasFDerivAt).fderiv
  have hfd2 (a b : Euc n) : fderiv ℝ (fderiv ℝ K.innerSupportFun) x.1 a b =
      ⟪fderiv ℝ (gradient K.innerSupportFun) x.1 a, b⟫_ℝ := by
    rw [hgrad_fd, ContinuousLinearMap.comp_apply]
    exact (congrArg (fun φ : StrongDual ℝ (Euc n) ↦ φ b) (e.apply_symm_apply _)).symm
  let u₁ := TauCeti.sphereTangentEquiv x v₁; let u₂ := TauCeti.sphereTangentEquiv x v₂
  have hrhs : ⟪u₁, tangentialHessian K.innerSupportFun x.1 u₂⟫_ℝ =
      ⟪fderiv ℝ (gradient K.innerSupportFun) x.1 u₁.1, u₂.1⟫_ℝ := by
    rw [real_inner_comm, inner_tangentialHessian_eq,
      inner_fderiv_gradient_symm hK2 (sphere_val_ne_zero x), real_inner_comm]
  rw [TauCeti.hessian_comp_coe_sphere hcont2, heuler, hfd2, mvfderiv_apply_eq_mfderiv_apply,
    mvfderiv_apply_eq_mfderiv_apply, ← TauCeti.coe_sphereTangentEquiv_apply,
    ← TauCeti.coe_sphereTangentEquiv_apply, hrhs]; ring

/-- **Trace / Laplace--Beltrami identity** $\sigma_1 = \bar{\Delta} h + n h$ on a `C²_+` convex
body at every $x \in \mathbb{S}^n$. -/
theorem principalRadiiSymm_one_eq_laplaceBeltrami_add (hK : K.IsC2Plus)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    principalRadiiSymm 1 K x =
      TauCeti.Manifold.laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x +
        (n : ℝ) * K.innerSupportFun x.1 := by
  have hdim_T : Module.finrank ℝ (TangentSpace (𝓡 n) x) = n :=
    (TauCeti.sphereTangentEquiv x).toLinearEquiv.finrank_eq.trans (finrank_orth_sphere_succ n x)
  let b : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) x) :=
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) x)).reindex (finCongr hdim_T)
  let b' : OrthonormalBasis (Fin n) ℝ (ℝ ∙ x.1)ᗮ := b.map (TauCeti.sphereTangentEquiv x)
  rw [principalRadiiSymm_one,
    LinearMap.trace_eq_sum_inner (tangentialHessian K.innerSupportFun x.1) b',
    TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian (𝓡 n) _ x b]
  have hsum : ∑ i : Fin n, ⟪b' i, tangentialHessian K.innerSupportFun x.1 (b' i)⟫_ℝ =
      ∑ i : Fin n, (TauCeti.Manifold.hessian (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x (b i) (b i) +
        K.innerSupportFun x.1) := Finset.sum_congr rfl fun i _ ↦ by
    simpa [b', real_inner_self_eq_norm_sq, b.orthonormal.1 i] using
      (hessian_innerSupportFun_add_mul_inner_eq hK x (b i) (b i)).symm
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- For a `C²_+` convex body and any `v ∈ ℝ^{n+1}`, `x ↦ ⟪gradient K.innerSupportFun x.1, v⟫_ℝ` is
`C¹` on $\mathbb{S}^n$. -/
theorem contMDiff_inner_gradient_innerSupportFun (hK : K.IsC2Plus)
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    ContMDiff (𝓡 n) 𝓘(ℝ) 1 (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
      ⟪gradient K.innerSupportFun x.1, v⟫_ℝ) :=
  contMDiff_comp_coe_sphere_of_contDiffOn
    (((InnerProductSpace.toDual ℝ (Euc n) v).contDiff.comp_contDiffOn
      (contDiffOn_gradient_of_contDiffOn (m := 1) (isC2Plus_iff.mp hK).1)).congr
      fun _ _ ↦ real_inner_comm v _)

/-- If `K.innerSupportFun` is `C³` on $\mathbb{R}^{n+1} \setminus \{0\}$, then
`x ↦ ⟪gradient K.innerSupportFun x.1, v⟫_ℝ` is `C²` on $\mathbb{S}^n$. -/
theorem contMDiff_two_inner_gradient_innerSupportFun
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    ContMDiff (𝓡 n) 𝓘(ℝ) 2 (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
      ⟪gradient K.innerSupportFun x.1, v⟫_ℝ) :=
  contMDiff_comp_coe_sphere_of_contDiffOn
    (((InnerProductSpace.toDual ℝ (Euc n) v).contDiff.comp_contDiffOn
      (contDiffOn_gradient_of_contDiffOn (m := 2) hK3)).congr fun _ _ ↦ real_inner_comm v _)

/-- **Spherical gradient of $\langle Dh, v \rangle$**: on a `C²_+` convex body,
$d\iota_x(\bar{\nabla}\langle Dh, v\rangle(x)) = A[h](x)(P_{x^\perp} v)$ for every
$v \in \mathbb{R}^{n+1}$ and $x \in \mathbb{S}^n$. -/
theorem sphereTangentEquiv_mgradient_inner_gradient_eq (hK : K.IsC2Plus)
    (v : EuclideanSpace ℝ (Fin (n + 1)))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    TauCeti.sphereTangentEquiv x (TauCeti.Manifold.mgradient (𝓡 n)
      (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
        ⟪gradient K.innerSupportFun y.1, v⟫_ℝ) x) =
      tangentialHessian K.innerSupportFun x.1 ((ℝ ∙ x.1)ᗮ.orthogonalProjectionOnto v) := by
  have hK2 := (isC2Plus_iff.mp hK).1; have hx_ne := sphere_val_ne_zero x
  have hg_diff := differentiableAt_gradient_of_contDiffOn hK2 hx_ne
  let F : Euc n → ℝ := fun z ↦ ⟪gradient K.innerSupportFun z, v⟫_ℝ
  have hF_grad : HasGradientAt F (fderiv ℝ (gradient K.innerSupportFun) x.1 v) x.1 := by
    refine hasGradientAt_iff_hasFDerivAt.mpr ?_
    have hd := (innerSL ℝ v).hasFDerivAt.comp x.1 hg_diff.hasFDerivAt
    rw [show F = fun z : Euc n ↦ ⟪v, gradient K.innerSupportFun z⟫_ℝ from
      funext fun z ↦ real_inner_comm v (gradient K.innerSupportFun z)]
    refine hd.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply]
    exact (inner_fderiv_gradient_symm hK2 hx_ne v w).symm
  have hv_decomp : v = ((ℝ ∙ x.1)ᗮ.orthogonalProjectionOnto v : Euc n) + ⟪x.1, v⟫_ℝ • x.1 := by
    rw [Submodule.coe_orthogonalProjectionOnto_apply, starProjection_orth_span_sphere,
      sub_add_cancel]
  change TauCeti.sphereTangentEquiv x (TauCeti.Manifold.mgradient (𝓡 n) (F ∘ Subtype.val) x) = _
  rw [sphereTangentEquiv_mgradient_comp_coe hF_grad.differentiableAt, hF_grad.gradient,
    tangentialHessian_apply]; congr 1; conv_lhs => rw [hv_decomp]
  rw [map_add, map_smul,
    fderiv_gradient_self hK2 (fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc) hx_ne,
    smul_zero, add_zero]

/-- For a `C²_+` convex body with `0 ∈ interior K`, `x ↦ ‖gradient K.innerSupportFun x.1‖` is `C¹`
on $\mathbb{S}^n$. -/
theorem contMDiff_norm_gradient_innerSupportFun (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    ContMDiff (𝓡 n) 𝓘(ℝ) 1 (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
      ‖gradient K.innerSupportFun x.1‖) := by
  have hsq_md : ContMDiff (𝓡 n) 𝓘(ℝ) 1 (fun x : Sph n ↦ ‖gradient K.innerSupportFun x.1‖ ^ 2) :=
    (contDiff_norm_sq ℝ).contMDiff.comp (contMDiff_comp_coe_sphere_of_contDiffOn
      (contDiffOn_gradient_of_contDiffOn (m := 1) (isC2Plus_iff.mp hK).1))
  rw [show (fun x : Sph n ↦ ‖gradient K.innerSupportFun x.1‖) =
    fun x ↦ Real.sqrt (‖gradient K.innerSupportFun x.1‖ ^ 2) from
    funext fun _ ↦ (Real.sqrt_sq (norm_nonneg _)).symm]
  exact fun x ↦ (Real.contDiffAt_sqrt
    (pow_pos (norm_gradient_innerSupportFun_pos hK h0 x) 2).ne').contMDiffAt.comp x (hsq_md x)

/-- **Spherical gradient pairing for $\|Dh\|$**: on a `C²_+` convex body with `0 ∈ interior K`,
$\|Dh(x)\|\, \langle \bar{\nabla}\|Dh\|(x), \bar{\nabla} h(x)\rangle_{\bar{g}} =
\langle \bar{\nabla} h(x), A[h](x)\bar{\nabla} h(x)\rangle$ for every $x \in \mathbb{S}^n$. -/
theorem norm_gradient_mul_inner_mgradient_norm_gradient_eq (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ‖gradient K.innerSupportFun x.1‖ *
        ⟪TauCeti.Manifold.mgradient (𝓡 n)
            (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
              ‖gradient K.innerSupportFun y.1‖) x,
          TauCeti.Manifold.mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x⟫_ℝ =
      ⟪TauCeti.sphereTangentEquiv x
          (TauCeti.Manifold.mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x),
        tangentialHessian K.innerSupportFun x.1
          (TauCeti.sphereTangentEquiv x
            (TauCeti.Manifold.mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x))⟫_ℝ := by
  have hK2 := (isC2Plus_iff.mp hK).1; have hx_ne := sphere_val_ne_zero x
  let g := gradient K.innerSupportFun
  have hg_diff := differentiableAt_gradient_of_contDiffOn hK2 hx_ne
  let ψ : Sph n → ℝ := fun y ↦ ‖g y.1‖; let Q : Euc n → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖g z‖ ^ 2
  have hQ_grad : HasGradientAt Q (fderiv ℝ g x.1 (g x.1)) x.1 := by
    refine hasGradientAt_iff_hasFDerivAt.mpr ?_
    have hbil := ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := Euc n)).hasFDerivAt
      (g x.1, g x.1)).comp x.1 (hg_diff.hasFDerivAt.prodMk hg_diff.hasFDerivAt)
    rw [show Q = fun z ↦ (1 / 2 : ℝ) * ⟪g z, g z⟫_ℝ from
      funext fun _ ↦ by rw [real_inner_self_eq_norm_sq]]
    refine (hbil.const_mul (1 / 2 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    have hb_apply : (((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := Euc n)).deriv (g x.1, g x.1))
        (fderiv ℝ g x.1 w, fderiv ℝ g x.1 w)) =
        ⟪g x.1, fderiv ℝ g x.1 w⟫_ℝ + ⟪fderiv ℝ g x.1 w, g x.1⟫_ℝ := rfl
    rw [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hb_apply,
      InnerProductSpace.toDual_apply_apply, smul_eq_mul]
    have hs1 := (inner_fderiv_gradient_symm hK2 hx_ne (g x.1) w).symm
    have hs2 := (inner_fderiv_gradient_symm hK2 hx_ne w (g x.1)).trans (real_inner_comm _ w)
    change _ * (⟪g x.1, fderiv ℝ g x.1 w⟫_ℝ + ⟪fderiv ℝ g x.1 w, g x.1⟫_ℝ) = _
    rw [hs1, hs2]; ring
  have hchain : TauCeti.Manifold.mgradient (𝓡 n) (Q ∘ Subtype.val) x =
      ψ x • TauCeti.Manifold.mgradient (𝓡 n) ψ x := by
    have hder : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) (ψ x) (ψ x) := by
      convert (hasDerivAt_pow 2 (ψ x)).const_mul (1 / 2 : ℝ) using 1; ring
    exact TauCeti.Manifold.mgradient_comp_hasDerivAt (f := ψ) hder
      ((contMDiff_norm_gradient_innerSupportFun hK h0 x).mdifferentiableAt one_ne_zero)
  let w₀ : (ℝ ∙ x.1)ᗮ := TauCeti.sphereTangentEquiv x
    (TauCeti.Manifold.mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x)
  have hH_grad : fderiv ℝ g x.1 (g x.1) = fderiv ℝ g x.1 w₀.1 := by
    dsimp only [g]; rw [gradient_innerSupportFun_eq_add_mgradient hK x, map_add, map_smul,
      fderiv_gradient_self hK2 (fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc) hx_ne,
      smul_zero, zero_add]
  calc ψ x * ⟪TauCeti.Manifold.mgradient (𝓡 n) ψ x,
          TauCeti.Manifold.mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x⟫_ℝ
      = ⟪TauCeti.sphereTangentEquiv x (TauCeti.Manifold.mgradient (𝓡 n) (Q ∘ Subtype.val) x),
          w₀⟫_ℝ := by
        rw [hchain, map_smul, real_inner_smul_left, ← (TauCeti.sphereTangentEquiv x).inner_map_map]
    _ = ⟪w₀, tangentialHessian K.innerSupportFun x.1 w₀⟫_ℝ := by
        rw [sphereTangentEquiv_mgradient_comp_coe hQ_grad.differentiableAt, hQ_grad.gradient,
          hH_grad, ← tangentialHessian_apply, real_inner_comm]

/-- **Uniform strict positivity of `tangentialHessian` on $\mathbb{S}^n$**: for any `C²_+` convex
body, there exists $c > 0$ such that $c \|w\|^2 \le \langle w, A[h](x) w \rangle$ for all
$x \in \mathbb{S}^n$ and $w \in x^\perp$. -/
theorem exists_pos_le_inner_tangentialHessian (hK : K.IsC2Plus) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (w : (ℝ ∙ x.1)ᗮ), c * ‖w‖ ^ 2 ≤ ⟪w, tangentialHessian K.innerSupportFun x.1 w⟫_ℝ := by
  have hK2 := (isC2Plus_iff.mp hK).1
  let C : Set (Sph n × Sph n) := {p | ⟪p.1.1, p.2.1⟫_ℝ = 0}
  have hC_compact : IsCompact C := (isClosed_eq ((continuous_subtype_val.comp continuous_fst).inner
    (continuous_subtype_val.comp continuous_snd)) continuous_const).isCompact
  let φ : Sph n × Sph n → ℝ := fun p ↦ ⟪fderiv ℝ (gradient K.innerSupportFun) p.1.1 p.2.1, p.2.1⟫_ℝ
  have hφ_cont : Continuous φ := (Continuous.clm_apply ((continuousOn_fderiv_gradient hK2
    ).comp_continuous (continuous_subtype_val.comp continuous_fst) fun p ↦ sphere_val_ne_zero p.1)
    (continuous_subtype_val.comp continuous_snd)).inner (continuous_subtype_val.comp continuous_snd)
  by_cases hC_ne : C.Nonempty
  · obtain ⟨p₀, hp₀C, hp₀_min⟩ := hC_compact.exists_isMinOn hC_ne hφ_cont.continuousOn
    have hp₀_orth : p₀.2.1 ∈ (ℝ ∙ p₀.1.1)ᗮ :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hp₀C
    have hp₀_ne : (⟨p₀.2.1, hp₀_orth⟩ : (ℝ ∙ p₀.1.1)ᗮ) ≠ 0 :=
      fun h0 ↦ sphere_val_ne_zero p₀.2 (congrArg Subtype.val h0)
    refine ⟨φ p₀, (isC2Plus_iff.mp hK).2 p₀.1 ⟨p₀.2.1, hp₀_orth⟩ hp₀_ne, fun x w ↦ ?_⟩
    by_cases hw : w = 0
    · simp [hw]
    · have hw_coe : (w : Euc n) ≠ 0 := Subtype.coe_ne_coe.mpr hw
      have hmemC : (x, unitDir hw_coe) ∈ C := by
        change ⟪x.1, ‖(w : Euc n)‖⁻¹ • (w : Euc n)⟫_ℝ = 0
        rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2,
          mul_zero]
      have hmin : φ p₀ ≤ φ (x, unitDir hw_coe) := hp₀_min hmemC
      have hφ_eq :
          φ (x, unitDir hw_coe) = ‖w‖⁻¹ ^ 2 * ⟪w, tangentialHessian K.innerSupportFun x.1 w⟫_ℝ := by
        change ⟪fderiv ℝ (gradient K.innerSupportFun) x.1 (‖(w : Euc n)‖⁻¹ • (w : Euc n)),
          ‖(w : Euc n)‖⁻¹ • (w : Euc n)⟫_ℝ = _
        rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← inner_tangentialHessian_eq,
          real_inner_comm (tangentialHessian K.innerSupportFun x.1 w) w, Submodule.norm_coe]; ring
      rwa [hφ_eq, inv_pow, inv_mul_eq_div, le_div_iff₀ (pow_pos (norm_pos_iff.mpr hw) 2)] at hmin
  · refine ⟨1, zero_lt_one, fun x w ↦ ?_⟩
    have hw0 : w = 0 := by
      by_contra hw; refine hC_ne ⟨(x, unitDir (Subtype.coe_ne_coe.mpr hw)), ?_⟩
      change ⟪x.1, ‖(w : Euc n)‖⁻¹ • (w : Euc n)⟫_ℝ = 0
      rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2,
        mul_zero]
    simp [hw0]

end SupportCalculusOnSphere

/-- Proportionality between `volume.toSphere` and `TauCeti.riemannianVolume` on $\mathbb{S}^n$. -/
theorem toSphere_volume_eq_smul_riemannianVolume (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere =
      ENNReal.ofReal ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere.real univ /
        TauCeti.riemannianTotalVolume (𝓡 n)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) •
        TauCeti.riemannianVolume (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  have hσ0 : (volume : Measure (Euc n)).toSphere univ ≠ 0 :=
    Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _)
  have hσtop : (volume : Measure (Euc n)).toSphere univ ≠ ⊤ := measure_ne_top _ _
  have hVpos : 0 < TauCeti.riemannianTotalVolume (𝓡 n) (Sph n) :=
    PaperLib.Geometry.Riemannian.riemannianTotalVolume_sphere_pos (d := n)
  have hto : (volume : Measure (Euc n)).toSphere = ((volume : Measure (Euc n)).toSphere univ) •
      TauCeti.Probability.uniformSphereMeasure (Euc n) := by
    rw [TauCeti.Probability.uniformSphereMeasure_def, smul_smul, ENNReal.mul_inv_cancel hσ0 hσtop,
      one_smul]
  rw [PaperLib.Geometry.Riemannian.riemannianVolume_sphere_eq_smul_uniformSphereMeasure,
    smul_smul, ← ENNReal.ofReal_mul (div_nonneg measureReal_nonneg hVpos.le),
    div_mul_cancel₀ _ hVpos.ne', Measure.real, ENNReal.ofReal_toReal hσtop, ← hto]

/-- Integral proportionality between `volume.toSphere` and `TauCeti.riemannianVolume` on
$\mathbb{S}^n$. -/
theorem integral_toSphere_eq_smul_integral_riemannianVolume {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → F) :
    ∫ x, f x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere =
      ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere.real univ /
          TauCeti.riemannianTotalVolume (𝓡 n)
            (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) •
        ∫ x, f x ∂TauCeti.riemannianVolume (𝓡 n)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  have hVpos : 0 < TauCeti.riemannianTotalVolume (𝓡 n) (Sph n) :=
    PaperLib.Geometry.Riemannian.riemannianTotalVolume_sphere_pos (d := n)
  conv_lhs => rw [toSphere_volume_eq_smul_riemannianVolume]
  rw [integral_smul_measure, ENNReal.toReal_ofReal (div_nonneg measureReal_nonneg hVpos.le)]

/-- Positivity of the total spherical Lebesgue mass $\int_{\mathbb{S}^n} 1\, d\mu > 0$. -/
theorem integral_one_toSphere_pos (n : ℕ) :
    0 < ∫ _x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      (1 : ℝ) ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  rw [integral_const, smul_eq_mul, mul_one, Measure.real]
  exact ENNReal.toReal_pos
    (Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _)) (measure_ne_top _ _)

/-- Any everywhere-positive continuous function on $\mathbb{S}^n$ has strictly positive integral
against `volume.toSphere`. -/
theorem integral_pos_of_continuous_pos_toSphere
    {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hw_cont : Continuous w)
    (hw_pos : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, 0 < w x) :
    0 < ∫ x, w x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  have : Nonempty (Sph n) := ⟨northPole n⟩
  obtain ⟨x₀, -, hx₀_min⟩ := isCompact_univ.exists_isMinOn univ_nonempty hw_cont.continuousOn
  have hw_int : Integrable w (volume : Measure (Euc n)).toSphere :=
    hw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace w)
  have hc_int : Integrable (fun _ : Sph n ↦ w x₀) (volume : Measure (Euc n)).toSphere :=
    integrable_const (w x₀)
  have hle : ∫ _x : Sph n, w x₀ ∂(volume : Measure (Euc n)).toSphere ≤
      ∫ x, w x ∂(volume : Measure (Euc n)).toSphere :=
    integral_mono hc_int hw_int fun x ↦ hx₀_min (mem_univ x)
  have hpos : 0 < ∫ _x : Sph n, w x₀ ∂(volume : Measure (Euc n)).toSphere := by
    have h1 := integral_one_toSphere_pos n
    rw [integral_const, smul_eq_mul, mul_one] at h1
    rw [integral_const, smul_eq_mul]
    exact mul_pos h1 (hw_pos x₀)
  exact hpos.trans_le hle

/-- On a `C²_+` convex body with `0 ∈ interior K`, the total $k$-th cone-volume mass
$\int_{\mathbb{S}^n} h \sigma_k\, d\mu$ is strictly positive for every $k \le n$. -/
theorem integral_innerSupportFun_mul_principalRadiiSymm_pos
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {k : ℕ} (hk : k ≤ n) :
    0 < ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      K.innerSupportFun x.1 * principalRadiiSymm k K x
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere :=
  integral_pos_of_continuous_pos_toSphere
    ((contMDiff_innerSupportFun_sphere hK).continuous.mul (continuous_principalRadiiSymm hK k))
    (fun x ↦ mul_pos (innerSupportFun_pos_of_zero_mem_interior h0 x)
      (principalRadiiSymm_pos hK hk x))

/-- **Divergence theorem on $\mathbb{S}^n$ against `volume.toSphere`**. -/
theorem integral_divergence_toSphere_eq_zero
    {X : (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) → TangentSpace (𝓡 n) x}
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent 1 (T% X)) :
    ∫ x, TauCeti.Manifold.divergence (𝓡 n) X x
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere = 0 := by
  rw [integral_toSphere_eq_smul_integral_riemannianVolume,
    TauCeti.Manifold.integral_divergence_eq_zero hX (HasCompactSupport.of_compactSpace X),
    smul_zero]

/-- **Integration by parts for the divergence on $\mathbb{S}^n$ against `volume.toSphere`**. -/
theorem integral_mul_divergence_toSphere
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    {X : (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) → TangentSpace (𝓡 n) x}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f) (hX : ContMDiff (𝓡 n) (𝓡 n).tangent 1 (T% X)) :
    ∫ x, f x * TauCeti.Manifold.divergence (𝓡 n) X x
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere =
      -∫ x, ⟪TauCeti.Manifold.mgradient (𝓡 n) f x, X x⟫_ℝ
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  rw [integral_toSphere_eq_smul_integral_riemannianVolume,
    integral_toSphere_eq_smul_integral_riemannianVolume,
    TauCeti.Manifold.integral_mul_divergence hf (HasCompactSupport.of_compactSpace f) hX, smul_neg]
  congr 2
  exact integral_congr_ae (.of_forall fun x ↦ (TauCeti.Manifold.inner_mgradient (X x)).symm)

/-- **Green's first identity on $\mathbb{S}^n$ against `volume.toSphere`**. -/
theorem integral_mul_laplaceBeltrami_toSphere
    {f g : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f) (hg : ContMDiff (𝓡 n) 𝓘(ℝ) 2 g) :
    ∫ x, f x * TauCeti.Manifold.laplaceBeltrami (𝓡 n) g x
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere =
      -∫ x, ⟪TauCeti.Manifold.mgradient (𝓡 n) f x, TauCeti.Manifold.mgradient (𝓡 n) g x⟫_ℝ
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  rw [integral_toSphere_eq_smul_integral_riemannianVolume,
    integral_toSphere_eq_smul_integral_riemannianVolume,
    TauCeti.Manifold.integral_mul_laplaceBeltrami hf (HasCompactSupport.of_compactSpace f) hg,
    smul_neg]

/-- **Green's second identity on $\mathbb{S}^n$ against `volume.toSphere`**. -/
theorem integral_mul_laplaceBeltrami_toSphere_symm
    {f g : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) (hg : ContMDiff (𝓡 n) 𝓘(ℝ) 2 g) :
    ∫ x, f x * TauCeti.Manifold.laplaceBeltrami (𝓡 n) g x
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere =
      ∫ x, TauCeti.Manifold.laplaceBeltrami (𝓡 n) f x * g x
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  rw [integral_toSphere_eq_smul_integral_riemannianVolume,
    integral_toSphere_eq_smul_integral_riemannianVolume,
    TauCeti.Manifold.integral_mul_laplaceBeltrami_right_eq_left hf
      (HasCompactSupport.of_compactSpace f) hg]

end SphericalCalculus

/-! ### Section 3: Constancy, ball characterizations, and cone-volume centroid -/

section BallAndCentroidCharacterization

variable {n : ℕ}

/-- On $\mathbb{S}^n$ (`1 ≤ n`), any `C¹` function with vanishing Riemannian gradient is
constant. -/
theorem eq_const_of_mgradient_eq_zero_sphere (hn : 1 ≤ n)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f)
    (hgrad : ∀ x, TauCeti.Manifold.mgradient (𝓡 n) f x = 0) : ∃ c : ℝ, ∀ x, f x = c := by
  have hrank : 1 < Module.rank ℝ (Euc n) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast (by omega : 1 < n + 1)
  have : PreconnectedSpace (Sph n) :=
    Subtype.preconnectedSpace (isPreconnected_sphere hrank 0 1)
  refine ⟨f (northPole n), fun x ↦ (hf.mdifferentiable one_ne_zero).apply_eq_of_mfderiv_eq_zero
    (fun z ↦ TauCeti.mvfderiv_eq_zero_iff.mp (TauCeti.Manifold.mgradient_eq_zero_iff.mp (hgrad z)))
    x (northPole n)⟩

section ImplicitBody

variable {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))}

/-- **Shifted-ball characterization**: if `0 ∈ interior K` and
`K.innerSupportFun x.1 = c + ⟪x.1, v⟫_ℝ` on $\mathbb{S}^n$, then `0 < c` and `K` is the closed
Euclidean ball `B(v, c)`. -/
theorem eq_vadd_closedBall_of_innerSupportFun_eq_add_inner
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {c : ℝ} {v : EuclideanSpace ℝ (Fin (n + 1))}
    (hsupp : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      K.innerSupportFun x.1 = c + ⟪x.1, v⟫_ℝ) :
    ∃ hc : 0 < c,
      K = v +ᵥ ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) c hc.le ∧
        (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) = Metric.closedBall v c ∧
        frontier (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) = Metric.sphere v c := by
  let x₀ := northPole n
  have hp1 := innerSupportFun_pos_of_zero_mem_interior h0 x₀
  have hp2 := innerSupportFun_pos_of_zero_mem_interior h0 (-x₀)
  rw [hsupp x₀] at hp1; rw [hsupp (-x₀)] at hp2
  change 0 < c + ⟪-x₀.1, v⟫_ℝ at hp2; rw [inner_neg_left] at hp2
  have hc : 0 < c := by linarith
  have hK_eq : K = v +ᵥ ConvexBody.closedBall (0 : Euc n) c hc.le := by
    rw [eq_iff_innerSupportFun_eq]; ext z
    by_cases hz : z = 0
    · subst hz; simp [innerSupportFun_zero]
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      conv_lhs => rw [← norm_smul_unitDir hz]
      rw [K.innerSupportFun_smul_of_nonneg _ hz_pos.le, hsupp (unitDir hz), innerSupportFun_vadd,
        innerSupportFun_eq_supportFun_toDual, supportFun_closedBall]
      simp only [map_zero, zero_add, LinearIsometryEquiv.norm_map]
      have hinner : ‖z‖ * ⟪(unitDir hz : Euc n), v⟫_ℝ = ⟪v, z⟫_ℝ := by
        rw [real_inner_comm, ← real_inner_smul_right, norm_smul_unitDir hz]
      linarith
  have hcoe : (K : Set (Euc n)) = Metric.closedBall v c := by
    rw [hK_eq, coe_vadd, coe_closedBall]; ext y; simp [dist_eq_norm, sub_eq_add_neg]
  exact ⟨hc, hK_eq, hcoe, by rw [hcoe, frontier_closedBall v hc.ne']⟩

/-- **Origin-centered ball characterization**: if `0 ∈ interior K` and `K.innerSupportFun x.1 = r`
on $\mathbb{S}^n$, then `0 < r` and `K` is the centered Euclidean ball `B(0, r)`. -/
theorem eq_closedBall_of_innerSupportFun_eq_const
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1))))) {r : ℝ}
    (hsupp : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      K.innerSupportFun x.1 = r) :
    ∃ hr : 0 < r,
      K = ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) r hr.le ∧
        (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) = Metric.closedBall 0 r ∧
        frontier (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) = Metric.sphere 0 r := by
  obtain ⟨hr, hK_eq, hcoe, hfr⟩ := eq_vadd_closedBall_of_innerSupportFun_eq_add_inner h0
    (c := r) (v := 0) (fun x ↦ by simp [hsupp x])
  rw [zero_vadd] at hK_eq; exact ⟨hr, hK_eq, hcoe, hfr⟩

/-- If `1 ≤ n`, `K` is `C²_+` with `0 ∈ interior K`, and $\bar{\nabla} h \equiv 0$ on
$\mathbb{S}^n$, then `K` is an origin-centered Euclidean ball. -/
theorem eq_closedBall_of_mgradient_innerSupportFun_eq_zero (hn : 1 ≤ n) (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hgrad : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      TauCeti.Manifold.mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x = 0) :
    ∃ (r : ℝ) (hr : 0 < r),
      K = ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) r hr.le ∧
        (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) = Metric.closedBall 0 r ∧
        frontier (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) = Metric.sphere 0 r := by
  obtain ⟨r, hr_eq⟩ := eq_const_of_mgradient_eq_zero_sphere hn
    ((contMDiff_innerSupportFun_sphere hK).of_le one_le_two) hgrad
  exact ⟨r, eq_closedBall_of_innerSupportFun_eq_const h0 hr_eq⟩

/-- **Cone-volume centroid identity**: for any `C²_+` convex body `K` in $\mathbb{R}^{n+1}$ with
`0 ∈ interior K`,
$\int_{\mathbb{S}^n} h \sigma_n\, Dh\, d\mu = (n + 2) |K|\, \mathrm{barycenter}(K)$. -/
theorem integral_coneVolume_gradient_eq_barycenter (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        (K.innerSupportFun x.1 * principalRadiiSymm n K x) • gradient K.innerSupportFun x.1
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere =
      ((n + 2 : ℕ) : ℝ) • ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).real
        (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) •
          Convex.barycenter (K : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
  have hvol_pos : 0 < (volume : Measure (Euc n)).real (K : Set (Euc n)) :=
    ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume ⟨0, h0⟩).ne'
      K.isCompact.measure_lt_top.ne
  simp_rw [principalRadiiSymm_top]
  rw [hK.integral_gradient_coneVolume_eq (Nat.le_add_left 1 n) h0]
  simp only [Convex.barycenter_def, smul_smul]; congr 1
  rw [mul_inv_cancel₀ hvol_pos.ne', mul_one]

/-- On a `C²_+` convex body `K` with `0 ∈ interior K`, the cone-volume position integral
$\int_{\mathbb{S}^n} h \sigma_n\, Dh\, d\mu$ vanishes iff $\mathrm{barycenter}(K) = 0$. -/
theorem integral_coneVolume_gradient_eq_zero_iff_barycenter_eq_zero (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    (∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        (K.innerSupportFun x.1 * principalRadiiSymm n K x) • gradient K.innerSupportFun x.1
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere = 0) ↔
      Convex.barycenter (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) = 0 := by
  have hvol_pos : 0 < (volume : Measure (Euc n)).real (K : Set (Euc n)) :=
    ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume ⟨0, h0⟩).ne'
      K.isCompact.measure_lt_top.ne
  rw [integral_coneVolume_gradient_eq_barycenter hK h0,
    smul_eq_zero_iff_right (by positivity : ((n + 2 : ℕ) : ℝ) ≠ 0),
    smul_eq_zero_iff_right hvol_pos.ne']

/-- Every origin-symmetric `C²_+` convex body with `0 ∈ interior K` has vanishing cone-volume
position integral $\int_{\mathbb{S}^n} h \sigma_n\, Dh\, d\mu = 0$. -/
theorem integral_coneVolume_gradient_eq_zero_of_isOriginSymmetric (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1))))) (hsym : K.IsOriginSymmetric) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        (K.innerSupportFun x.1 * principalRadiiSymm n K x) • gradient K.innerSupportFun x.1
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere = 0 :=
  (integral_coneVolume_gradient_eq_zero_iff_barycenter_eq_zero hK h0).mpr
    (Convex.barycenter_eq_zero_of_neg_eq hsym.neg_coe)

end ImplicitBody

end BallAndCentroidCharacterization

end Papers.arxiv_2304_12839
