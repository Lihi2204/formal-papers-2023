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

public import Papers.arxiv_2304_12839.LuWangIdentity

import PaperLib.Geometry.Convex.MixedVolume.LocalAleksandrovFenchel
import PaperLib.Geometry.Convex.MixedVolume.WeightedPoincare
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule

/-!
# Spectral Curvature Estimates, Centro-Affine Identities, and Equality Rigidity

Formalizes Section 3 (`Spectral estimate`, lines `174`--`262`, excluding Remark 3.3 in
`Background.lean` and the Lu--Wang orthogonality part of Remark 3.4 in `LuWangIdentity.lean`)
together with the equality characterization of the main spectral inequality (`lines 309`--`315`) of
M. N. Ivaki and E. Milman, *Uniqueness of solutions to a class of isotropic curvature problems*
(`arXiv:2304.12839`):

1. **Weighted curvature Poincaré inequality (`\label{local Vk ineq}`, lines `178`--`201`)**:
   general-variance and zero-mean `C²` weighted curvature Poincaré inequalities and exact `iff`
   equality characterizations in `Papers.«arxiv-2304.12839».principalRadiiSymm` notation, plus
   centered ellipsoid saturation for `f(x) = ⟪Dh(x), v⟫`.
2. **Main spectral inequality and centro-affine reformulation (`\label{magic inequality}`,
   lines `203`--`239`, `309`--`315`, `325`)**: general-`k` (`1 ≤ k ≤ n`) position-vector inequality
   in cleared polynomial and quotient forms, `k = n` cone-volume inequality
   `\eqref{magic ineq statement}` for all `n : ℕ`, zero-centroid equality characterizations for
   `1 ≤ k ≤ n` and `k = n`, and centro-affine logarithmic/ratio gradient identities and inequality
   `\eqref{affine ver}` for all `n : ℕ`.
3. **Centro-affine comparison (`line 261`) & concrete `[Nontrivial]` witnesses (`1 ≤ n`)**:
   nonpositivity of `∫ ⟪∇̄ log(h^{n+2}/K), ∇̄(h²)⟫ (h/K) dμ` when `barycenter K = 0` (or `K` is
   origin-symmetric), exact equality on every centered ellipsoid and on a non-spherical unimodular
   ellipsoid witness, and strict `<` on a shifted Euclidean ball.

## Main declarations

- **Weighted Poincaré in `principalRadiiSymm` notation & centered ellipsoids**:
  `Papers.«arxiv-2304.12839».principalRadiiSymm_weighted_poincare_sub_le`,
  `Papers.«arxiv-2304.12839».principalRadiiSymm_weighted_poincare_sub_eq_iff`,
  `Papers.«arxiv-2304.12839».principalRadiiSymm_weighted_poincare_le`,
  `Papers.«arxiv-2304.12839».principalRadiiSymm_weighted_poincare_eq_iff`,
  `Papers.«arxiv-2304.12839».ellipsoidOfPosDef_weighted_poincare_eq`.
- **Main spectral estimate, equality characterization & centro-affine version**:
  `Papers.«arxiv-2304.12839».mul_integral_norm_sq_gradient_principalRadiiSymm_le`,
  `Papers.«arxiv-2304.12839».mul_integral_norm_sq_gradient_coneVolume_k_le`,
  `Papers.«arxiv-2304.12839».mul_integral_norm_sq_gradient_coneVolume_le`,
  `Papers.«arxiv-2304.12839».forall_exists_inner_gradient_eq_of_principalRadiiSymm_eq`,
  `Papers.«arxiv-2304.12839».forall_exists_inner_gradient_eq_of_magic_top_eq`,
  `Papers.«arxiv-2304.12839».integral_inner_gradient_coneVolume_mgradient_log_eq`,
  `Papers.«arxiv-2304.12839».integral_inner_gradient_mgradient_coneVolumeRatio_eq`,
  `Papers.«arxiv-2304.12839».integral_sub_mul_laplaceBeltrami_le`,
  `Papers.«arxiv-2304.12839».forall_exists_inner_gradient_eq_of_affine_eq_zero`.
- **Centro-affine comparison & `[Nontrivial]` witnesses**:
  `Papers.«arxiv-2304.12839».integral_inner_mgradient_log_mgradient_sq_nonpos`,
  `Papers.«arxiv-2304.12839».integral_inner_mgradient_log_mgradient_sq_nonpos_of_isOriginSymmetric`,
  `Papers.«arxiv-2304.12839».ellipsoidOfPosDef_magic_eq`,
  `Papers.«arxiv-2304.12839».exists_unimodular_ellipsoid_magic_eq_witness`,
  `Papers.«arxiv-2304.12839».exists_shifted_unitBall_magic_lt_witness`.

## Source correspondence

Corresponds to `main.tex`:
- `\label{local Vk ineq}` & `\eqref{L1BM}` (`lines 178`--`201`):
  `principalRadiiSymm_weighted_poincare_sub_le`,
  `principalRadiiSymm_weighted_poincare_sub_eq_iff`,
  `principalRadiiSymm_weighted_poincare_le`,
  `principalRadiiSymm_weighted_poincare_eq_iff`,
  `ellipsoidOfPosDef_weighted_poincare_eq`.
- `\label{magic inequality}`, `\eqref{magic ineq statement}`, `\eqref{affine ver}`
  (`lines 203`--`239`, `309`--`315`, `325`):
  `mul_integral_norm_sq_gradient_principalRadiiSymm_le`,
  `mul_integral_norm_sq_gradient_coneVolume_k_le`,
  `mul_integral_norm_sq_gradient_coneVolume_le`,
  `forall_exists_inner_gradient_eq_of_principalRadiiSymm_eq`,
  `forall_exists_inner_gradient_eq_of_magic_top_eq`,
  `integral_inner_gradient_coneVolume_mgradient_log_eq`,
  `integral_inner_gradient_mgradient_coneVolumeRatio_eq`,
  `integral_sub_mul_laplaceBeltrami_le`,
  `forall_exists_inner_gradient_eq_of_affine_eq_zero`, `ellipsoidOfPosDef_magic_eq`.
- Remark 3.4 comparison (`line 261`):
  `integral_inner_mgradient_log_mgradient_sq_nonpos`,
  `integral_inner_mgradient_log_mgradient_sq_nonpos_of_isOriginSymmetric`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_12839

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti TauCeti.Manifold Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Pointwise

open _root_.ConvexBody

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### Private ambient, spectral, and integrability helpers -/

section Helpers

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))
private abbrev Sph (n : ℕ) := sphere (0 : Euc n) 1

private lemma sphere_val_ne_zero {E : Type*} [NormedAddCommGroup E] (u : sphere (0 : E) 1) :
    (u : E) ≠ 0 := fun h0 ↦ by
  have h := norm_eq_of_mem_sphere u; rw [h0, norm_zero] at h; norm_num at h

private lemma integrable_of_continuous_toSphere {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {f : Sph n → F} (hf : Continuous f) :
    Integrable f (volume : Measure (Euc n)).toSphere :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  have h : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      obtain ⟨hs_int, hs_eq⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      have ha_int := hf a (Finset.mem_insert_self a s)
      simp_rw [Finset.sum_insert ha]
      exact ⟨ha_int.add hs_int, by rw [integral_add ha_int hs_int, hs_eq]⟩
  exact h.2

private lemma starProjection_orth_span_sphere {n : ℕ} (x : Sph n) (v : Euc n) :
    (ℝ ∙ x.1)ᗮ.starProjection v = v - ⟪x.1, v⟫_ℝ • x.1 := by
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow, mul_one, sub_self]
  · rw [sub_sub_cancel, Submodule.orthogonal_orthogonal]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x.1)

private lemma sum_inner_basisFun_sq {n : ℕ} (u : Euc n) :
    ∑ ℓ : Fin (n + 1), ⟪u, EuclideanSpace.basisFun (Fin (n + 1)) ℝ ℓ⟫_ℝ ^ 2 = ‖u‖ ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  calc ∑ ℓ : Fin (n + 1), ⟪u, e ℓ⟫_ℝ ^ 2
      = ∑ ℓ : Fin (n + 1), ⟪e ℓ, u⟫_ℝ * ⟪e ℓ, u⟫_ℝ :=
        Finset.sum_congr rfl fun ℓ _ ↦ by rw [real_inner_comm, sq]
    _ = ⟪∑ ℓ : Fin (n + 1), ⟪e ℓ, u⟫_ℝ • e ℓ, u⟫_ℝ := by
        rw [sum_inner]; exact Finset.sum_congr rfl fun _ _ ↦ (real_inner_smul_left _ _ _).symm
    _ = ‖u‖ ^ 2 := by rw [e.sum_repr' u, real_inner_self_eq_norm_sq]

private lemma sum_orthogonalProjection_trace_of_isSymmetric {n : ℕ} (x : Sph n)
    {M : (ℝ ∙ x.1)ᗮ →ₗ[ℝ] (ℝ ∙ x.1)ᗮ} (hM : M.IsSymmetric) :
    ∑ ℓ : Fin (n + 1),
        ⟪M ((ℝ ∙ x.1)ᗮ.orthogonalProjectionOnto (EuclideanSpace.basisFun (Fin (n + 1)) ℝ ℓ)),
          (ℝ ∙ x.1)ᗮ.orthogonalProjectionOnto (EuclideanSpace.basisFun (Fin (n + 1)) ℝ ℓ)⟫_ℝ =
      LinearMap.trace ℝ (ℝ ∙ x.1)ᗮ M := by
  let W : Submodule ℝ (Euc n) := (ℝ ∙ x.1)ᗮ
  let e := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let b := hM.eigenvectorBasis (rfl : finrank ℝ W = finrank ℝ W)
  let μ := hM.eigenvalues (rfl : finrank ℝ W = finrank ℝ W)
  have hproj_inner (w : W) (z : Euc n) : ⟪w, W.orthogonalProjectionOnto z⟫_ℝ = ⟪w.1, z⟫_ℝ := by
    rw [Submodule.coe_inner, Submodule.coe_orthogonalProjectionOnto_apply,
      starProjection_orth_span_sphere, inner_sub_right, real_inner_smul_right,
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.2, mul_zero, sub_zero]
  have hquad (p : W) : ⟪M p, p⟫_ℝ = ∑ i, μ i * ⟪b i, p⟫_ℝ ^ 2 := by
    have hMp : M p = ∑ i, ⟪b i, p⟫_ℝ • M (b i) := by
      conv_lhs => rw [← b.sum_repr' p, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ map_smul M _ _
    rw [hMp, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hM.apply_eigenvectorBasis rfl i, real_inner_smul_left, real_inner_smul_left]
    dsimp only [RCLike.ofReal_real_eq_id, id_eq, μ]; ring
  change ∑ ℓ : Fin (n + 1),
      ⟪M (W.orthogonalProjectionOnto (e ℓ)), W.orthogonalProjectionOnto (e ℓ)⟫_ℝ =
    LinearMap.trace ℝ W M
  simp_rw [hquad, hproj_inner]
  rw [Finset.sum_comm]
  calc ∑ i, ∑ ℓ : Fin (n + 1), μ i * ⟪(b i).1, e ℓ⟫_ℝ ^ 2
      = ∑ i, μ i * (∑ ℓ : Fin (n + 1), ⟪(b i).1, e ℓ⟫_ℝ ^ 2) :=
        Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ i, μ i := Finset.sum_congr rfl fun i _ ↦ by
        rw [sum_inner_basisFun_sq, Submodule.norm_coe, b.orthonormal.1 i, one_pow, mul_one]
    _ = LinearMap.trace ℝ W M := by
        rw [LinearMap.trace_eq_sum_inner M b]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hM.apply_eigenvectorBasis rfl i, real_inner_smul_right, real_inner_self_eq_norm_sq,
          b.orthonormal.1 i]
        dsimp only [RCLike.ofReal_real_eq_id, id_eq, μ]; ring

private lemma contDiffOn_gradient_innerSupportFun {n : ℕ} {K : ConvexBody (Euc n)}
    (hK : K.IsC2Plus) : ContDiffOn ℝ 1 (gradient K.innerSupportFun) ({0}ᶜ : Set (Euc n)) :=
  (InnerProductSpace.toDual ℝ (Euc n)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (fun _ hy ↦ (((isC2Plus_iff.mp hK).1.contDiffAt
      (isClosed_singleton.isOpen_compl.mem_nhds hy)).fderiv_right (m := 1) le_rfl).contDiffWithinAt)

private lemma continuous_gradient_sphere {n : ℕ} {K : ConvexBody (Euc n)} (hK : K.IsC2Plus) :
    Continuous (fun x : Sph n ↦ gradient K.innerSupportFun x.1) :=
  (contDiffOn_gradient_innerSupportFun hK).continuousOn.comp_continuous continuous_subtype_val
    sphere_val_ne_zero

private lemma continuous_fderiv_gradient_sphere {n : ℕ} {K : ConvexBody (Euc n)}
    (hK : K.IsC2Plus) : Continuous (fun x : Sph n ↦ fderiv ℝ (gradient K.innerSupportFun) x.1) :=
  ((contDiffOn_gradient_innerSupportFun hK).continuousOn_fderiv_of_isOpen
    isClosed_singleton.isOpen_compl le_rfl).comp_continuous continuous_subtype_val
    sphere_val_ne_zero

private def ambientNewton {n : ℕ} (K : ConvexBody (Euc n)) : ℕ → Sph n → Euc n → Euc n
  | 0, _, _ => 0
  | k + 1, x, z =>
      principalRadiiSymm k K x • z -
        fderiv ℝ (gradient K.innerSupportFun) x.1 (ambientNewton K k x z)

private lemma coe_newtonTensor_tangentialHessian_eq {n : ℕ} {K : ConvexBody (Euc n)}
    (hK : K.IsC2Plus) (k : ℕ) (x : Sph n) (u : (ℝ ∙ x.1)ᗮ) :
    ((LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun x.1) u : (ℝ ∙ x.1)ᗮ) : Euc n) =
      ambientNewton K k x u.1 := by
  induction k with
  | zero => simp [ambientNewton]
  | succ k ih =>
    rw [LinearMap.newtonTensor_succ, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.comp_apply, Submodule.coe_sub, Submodule.coe_smul,
      coe_tangentialHessian_eq (isC2Plus_iff.mp hK).1
        (fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc) (sphere_val_ne_zero x), ih,
      ← principalRadiiSymm_def]
    rfl

private lemma continuous_ambientNewton {n : ℕ} {K : ConvexBody (Euc n)} (hK : K.IsC2Plus) (k : ℕ)
    {z : Sph n → Euc n} (hz : Continuous z) :
    Continuous (fun x : Sph n ↦ ambientNewton K k x (z x)) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    exact ((continuous_principalRadiiSymm hK k).smul hz).sub
      ((continuous_fderiv_gradient_sphere hK).clm_apply ih)

private lemma continuous_newtonTensor_mgradient_inner_gradient {n : ℕ} {K : ConvexBody (Euc n)}
    (hK : K.IsC2Plus) (k : ℕ) (v : Euc n) :
    Continuous (fun x : Sph n ↦ K.innerSupportFun x.1 ^ 2 *
      ⟪LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun x.1)
          (sphereTangentEquiv x (mgradient (𝓡 n)
            (fun y : Sph n ↦ ⟪gradient K.innerSupportFun y.1, v⟫_ℝ) x)),
        sphereTangentEquiv x (mgradient (𝓡 n)
          (fun y : Sph n ↦ ⟪gradient K.innerSupportFun y.1, v⟫_ℝ) x)⟫_ℝ) := by
  let z (x : Sph n) : Euc n := fderiv ℝ (gradient K.innerSupportFun) x.1 (v - ⟪x.1, v⟫_ℝ • x.1)
  have hz_cont : Continuous z :=
    (continuous_fderiv_gradient_sphere hK).clm_apply
      (continuous_const.sub ((continuous_subtype_val.inner (𝕜 := ℝ) continuous_const).smul
        continuous_subtype_val))
  refine (((contMDiff_innerSupportFun_sphere hK).continuous.pow 2).mul
    ((continuous_ambientNewton hK k hz_cont).inner (𝕜 := ℝ) hz_cont)).congr fun x ↦ ?_
  change K.innerSupportFun x.1 ^ 2 * ⟪ambientNewton K k x (z x), z x⟫_ℝ = _
  congr 1; symm
  rw [Submodule.coe_inner, coe_newtonTensor_tangentialHessian_eq hK,
    sphereTangentEquiv_mgradient_inner_gradient_eq hK v x,
    coe_tangentialHessian_eq (isC2Plus_iff.mp hK).1
      (fun w _ hc ↦ K.innerSupportFun_smul_of_nonneg w hc) (sphere_val_ne_zero x),
    Submodule.coe_orthogonalProjectionOnto_apply, starProjection_orth_span_sphere]

private lemma sum_newtonTensor_mgradient_inner_gradient_eq {n : ℕ} {K : ConvexBody (Euc n)}
    (hK : K.IsC2Plus) (k : ℕ) (x : Sph n) :
    let e := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
    ∑ ℓ : Fin (n + 1),
        ⟪LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun x.1)
            (sphereTangentEquiv x (mgradient (𝓡 n)
              (fun y : Sph n ↦ ⟪gradient K.innerSupportFun y.1, e ℓ⟫_ℝ) x)),
          sphereTangentEquiv x (mgradient (𝓡 n)
            (fun y : Sph n ↦ ⟪gradient K.innerSupportFun y.1, e ℓ⟫_ℝ) x)⟫_ℝ =
      principalRadiiSymm 1 K x * principalRadiiSymm k K x -
        ((k + 1 : ℕ) : ℝ) * principalRadiiSymm (k + 1) K x := by
  intro e
  let W : Submodule ℝ (Euc n) := (ℝ ∙ x.1)ᗮ
  let T : W →ₗ[ℝ] W := tangentialHessian K.innerSupportFun x.1
  let S_k : W →ₗ[ℝ] W := LinearMap.newtonTensor k T
  have hT : T.IsSymmetric :=
    tangentialHessian_isSymmetric (isC2Plus_iff.mp hK).1 (sphere_val_ne_zero x)
  have hSk : S_k.IsSymmetric := hT.newtonTensor k
  let M : W →ₗ[ℝ] W := T ∘ₗ (S_k ∘ₗ T)
  have hM_sym : M.IsSymmetric := fun u v ↦ by
    change ⟪T (S_k (T u)), v⟫_ℝ = ⟪u, T (S_k (T v))⟫_ℝ
    rw [hT (S_k (T u)) v, hSk (T u) (T v), hT u (S_k (T v))]
  have hrew :
      (∑ ℓ : Fin (n + 1),
          ⟪S_k (sphereTangentEquiv x (mgradient (𝓡 n)
              (fun y : Sph n ↦ ⟪gradient K.innerSupportFun y.1, e ℓ⟫_ℝ) x)),
            sphereTangentEquiv x (mgradient (𝓡 n)
              (fun y : Sph n ↦ ⟪gradient K.innerSupportFun y.1, e ℓ⟫_ℝ) x)⟫_ℝ) =
        ∑ ℓ : Fin (n + 1),
          ⟪M (W.orthogonalProjectionOnto (e ℓ)), W.orthogonalProjectionOnto (e ℓ)⟫_ℝ :=
    Finset.sum_congr rfl fun ℓ _ ↦ by
      rw [sphereTangentEquiv_mgradient_inner_gradient_eq hK (e ℓ) x]
      exact (hT (S_k (T (W.orthogonalProjectionOnto (e ℓ))))
        (W.orthogonalProjectionOnto (e ℓ))).symm
  have hM_eq : M = T ∘ₗ T ∘ₗ S_k := LinearMap.ext fun u ↦
    congrArg T (DFunLike.congr_fun (LinearMap.commute_newtonTensor k T).symm u)
  change (∑ ℓ : Fin (n + 1),
      ⟪S_k (sphereTangentEquiv x (mgradient (𝓡 n)
          (fun y : Sph n ↦ ⟪gradient K.innerSupportFun y.1, e ℓ⟫_ℝ) x)),
        sphereTangentEquiv x (mgradient (𝓡 n)
          (fun y : Sph n ↦ ⟪gradient K.innerSupportFun y.1, e ℓ⟫_ℝ) x)⟫_ℝ) = _
  rw [hrew, sum_orthogonalProjection_trace_of_isSymmetric x hM_sym, hM_eq,
    hT.trace_sq_comp_newtonTensor k, ← principalRadiiSymm_def, ← principalRadiiSymm_def,
    ← principalRadiiSymm_def]

private lemma integral_inner_gradient_mul_eq_inner_integral {n : ℕ} {K : ConvexBody (Euc n)}
    (hK : K.IsC2Plus) (k : ℕ) (v : Euc n) :
    (∫ x : Sph n,
        ⟪gradient K.innerSupportFun x.1, v⟫_ℝ * K.innerSupportFun x.1 * principalRadiiSymm k K x
        ∂(volume : Measure (Euc n)).toSphere) =
      ⟪∫ x : Sph n,
          (K.innerSupportFun x.1 * principalRadiiSymm k K x) • gradient K.innerSupportFun x.1
          ∂(volume : Measure (Euc n)).toSphere, v⟫_ℝ := by
  have hint : Integrable (fun x : Sph n ↦
      (K.innerSupportFun x.1 * principalRadiiSymm k K x) • gradient K.innerSupportFun x.1)
      (volume : Measure (Euc n)).toSphere :=
    integrable_of_continuous_toSphere
      (((contMDiff_innerSupportFun_sphere hK).continuous.mul
        (continuous_principalRadiiSymm hK k)).smul (continuous_gradient_sphere hK))
  rw [real_inner_comm]
  refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans ((innerSL ℝ v).integral_comp_comm hint)
  change _ = ⟪v, (K.innerSupportFun x.1 * principalRadiiSymm k K x) •
    gradient K.innerSupportFun x.1⟫_ℝ
  rw [real_inner_smul_right, real_inner_comm v]; ring

private lemma integral_sq_principalRadiiSymm_top_eq {n : ℕ} {K : ConvexBody (Euc n)}
    (hK : K.IsC2Plus) :
    (∫ x : Sph n, K.innerSupportFun x.1 ^ 2 *
        (principalRadiiSymm 1 K x * principalRadiiSymm n K x -
          ((n + 1 : ℕ) : ℝ) * principalRadiiSymm (n + 1) K x)
        ∂(volume : Measure (Euc n)).toSphere) =
      ∫ x : Sph n, K.innerSupportFun x.1 *
        (laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x +
          (n : ℝ) * K.innerSupportFun x.1) *
        (K.innerSupportFun x.1 * principalRadiiSymm n K x)
        ∂(volume : Measure (Euc n)).toSphere :=
  integral_congr_ae (.of_forall fun x ↦ by
    dsimp only
    rw [principalRadiiSymm_of_gt (Nat.lt_succ_self n), mul_zero, sub_zero,
      principalRadiiSymm_one_eq_laplaceBeltrami_add hK x]; ring)

end Helpers

/-! ### Section 1: Weighted curvature Poincaré inequality in `principalRadiiSymm` notation -/

section WeightedPoincarePrincipalRadii

variable {n k : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))}

/-- **Weighted Curvature Poincaré Inequality (general-variance form)** in `principalRadiiSymm`
notation: for `1 ≤ n`, `1 ≤ k ≤ n`, a `C²_+` convex body `K` in $\mathbb{R}^{n+1}$, and any `C²`
function $f : \mathbb{S}^n \to \mathbb{R}$,
$\bigl(\int_{\mathbb{S}^n} h \sigma_k\, d\mu\bigr)
\bigl(k \int_{\mathbb{S}^n} f^2 h \sigma_k\, d\mu -
\int_{\mathbb{S}^n} h^2 \langle S_k(A[h]) \bar{\nabla} f, \bar{\nabla} f\rangle\, d\mu\bigr) \le
k \bigl(\int_{\mathbb{S}^n} f h \sigma_k\, d\mu\bigr)^2$. -/
theorem principalRadiiSymm_weighted_poincare_sub_le (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k ≤ n) (hK : K.IsC2Plus) {f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) :
    (∫ x, K.innerSupportFun x.1 * principalRadiiSymm k K x
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) *
      ((k : ℝ) * (∫ x, f x ^ 2 * K.innerSupportFun x.1 * principalRadiiSymm k K x
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) -
        ∫ x, K.innerSupportFun x.1 ^ 2 *
          ⟪LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun x.1)
              (sphereTangentEquiv x (mgradient (𝓡 n) f x)),
            sphereTangentEquiv x (mgradient (𝓡 n) f x)⟫_ℝ
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) ≤
      (k : ℝ) * (∫ x, f x * K.innerSupportFun x.1 * principalRadiiSymm k K x
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) ^ 2 := by
  simp_rw [principalRadiiSymm_def]; exact weighted_poincare_sub_le hn hk1 hkn hK hf

/-- **Equality Characterization in the General-Variance Weighted Curvature Poincaré Inequality**:
for `1 ≤ n`, `1 ≤ k ≤ n`, a `C²_+` convex body `K` in $\mathbb{R}^{n+1}$ with `0 ∈ interior K`,
and any `C²` function $f : \mathbb{S}^n \to \mathbb{R}$, equality holds in
`principalRadiiSymm_weighted_poincare_sub_le` if and only if
$f(x) = \langle x / h(x), v\rangle + c$ on $\mathbb{S}^n$ for some $v \in \mathbb{R}^{n+1}$ and
$c \in \mathbb{R}$. -/
theorem principalRadiiSymm_weighted_poincare_sub_eq_iff (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k ≤ n) (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) :
    (∫ x, K.innerSupportFun x.1 * principalRadiiSymm k K x
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) *
      ((k : ℝ) * (∫ x, f x ^ 2 * K.innerSupportFun x.1 * principalRadiiSymm k K x
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) -
        ∫ x, K.innerSupportFun x.1 ^ 2 *
          ⟪LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun x.1)
              (sphereTangentEquiv x (mgradient (𝓡 n) f x)),
            sphereTangentEquiv x (mgradient (𝓡 n) f x)⟫_ℝ
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) =
      (k : ℝ) * (∫ x, f x * K.innerSupportFun x.1 * principalRadiiSymm k K x
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) ^ 2 ↔
      ∃ (v : EuclideanSpace ℝ (Fin (n + 1))) (c : ℝ),
        ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          f x = ⟪(K.innerSupportFun x.1)⁻¹ • x.1, v⟫_ℝ + c := by
  simp_rw [principalRadiiSymm_def]
  refine (weighted_poincare_sub_eq_iff hn hk1 hkn hK h0 hf).trans
    ⟨fun ⟨v, c, hvc⟩ ↦ ⟨v, c, fun x ↦ ?_⟩, fun ⟨v, c, hvc⟩ ↦ ⟨v, c, fun x ↦ ?_⟩⟩ <;>
    rw [hvc x, real_inner_smul_left, inv_mul_eq_div]

/-- **Sharp Zero-Mean Weighted Curvature Poincaré Inequality**: for `1 ≤ n`, `1 ≤ k ≤ n`, a `C²_+`
convex body `K` in $\mathbb{R}^{n+1}$ with `0 ∈ interior K`, and any `C²` function
$f : \mathbb{S}^n \to \mathbb{R}$ satisfying $\int_{\mathbb{S}^n} f h \sigma_k\, d\mu = 0$,
$k \int_{\mathbb{S}^n} f^2 h \sigma_k\, d\mu \le
\int_{\mathbb{S}^n} h^2 \langle S_k(A[h]) \bar{\nabla} f, \bar{\nabla} f\rangle\, d\mu$. -/
theorem principalRadiiSymm_weighted_poincare_le (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f)
    (hmean : ∫ x, f x * K.innerSupportFun x.1 * principalRadiiSymm k K x
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere = 0) :
    (k : ℝ) * (∫ x, f x ^ 2 * K.innerSupportFun x.1 * principalRadiiSymm k K x
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) ≤
      ∫ x, K.innerSupportFun x.1 ^ 2 *
        ⟪LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun x.1)
            (sphereTangentEquiv x (mgradient (𝓡 n) f x)),
          sphereTangentEquiv x (mgradient (𝓡 n) f x)⟫_ℝ
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  simp_rw [principalRadiiSymm_def] at hmean ⊢; exact weighted_poincare_le hn hk1 hkn hK h0 hf hmean

/-- **Equality Characterization in the Zero-Mean Weighted Curvature Poincaré Inequality**: under
the hypotheses of `principalRadiiSymm_weighted_poincare_le`, equality holds if and only if
$f(x) = \langle x / h(x), v\rangle$ on $\mathbb{S}^n$ for some $v \in \mathbb{R}^{n+1}$. -/
theorem principalRadiiSymm_weighted_poincare_eq_iff (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k ≤ n) (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f)
    (hmean : ∫ x, f x * K.innerSupportFun x.1 * principalRadiiSymm k K x
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere = 0) :
    (k : ℝ) * (∫ x, f x ^ 2 * K.innerSupportFun x.1 * principalRadiiSymm k K x
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) =
      (∫ x, K.innerSupportFun x.1 ^ 2 *
        ⟪LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun x.1)
            (sphereTangentEquiv x (mgradient (𝓡 n) f x)),
          sphereTangentEquiv x (mgradient (𝓡 n) f x)⟫_ℝ
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) ↔
      ∃ v : EuclideanSpace ℝ (Fin (n + 1)),
        ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          f x = ⟪(K.innerSupportFun x.1)⁻¹ • x.1, v⟫_ℝ := by
  simp_rw [principalRadiiSymm_def] at hmean ⊢
  refine (weighted_poincare_eq_iff hn hk1 hkn hK h0 hf hmean).trans
    ⟨fun ⟨v, hv⟩ ↦ ⟨v, fun x ↦ ?_⟩, fun ⟨v, hv⟩ ↦ ⟨v, fun x ↦ ?_⟩⟩ <;>
    rw [hv x, real_inner_smul_left, inv_mul_eq_div]

/-- **Centered ellipsoid equality in the weighted curvature Poincaré inequality**: for `1 ≤ n`,
`1 ≤ k ≤ n`, symmetric positive definite `S`, `E = ellipsoidOfPosDef hS_sym hS_pos`, and any
$v \in \mathbb{R}^{n+1}$, $f(x) = \langle Dh_E(x), v\rangle$ has zero $\sigma_k$-weighted mean,
`E` has zero cone-volume centroid integral $\int_{\mathbb{S}^n} h_E \sigma_n\, Dh_E\, d\mu = 0$,
and exact equality holds in `principalRadiiSymm_weighted_poincare_le`. -/
theorem ellipsoidOfPosDef_weighted_poincare_eq (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {S : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (hS_sym : S.IsSymmetric)
    (hS_pos : ∀ v : EuclideanSpace ℝ (Fin (n + 1)), v ≠ 0 → 0 < ⟪v, S v⟫_ℝ)
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    let E := ellipsoidOfPosDef hS_sym hS_pos
    let f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ :=
      fun x ↦ ⟪gradient E.innerSupportFun x.1, v⟫_ℝ
    (∫ x, f x * E.innerSupportFun x.1 * principalRadiiSymm k E x
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere = 0) ∧
      (∫ x, (E.innerSupportFun x.1 * principalRadiiSymm n E x) • gradient E.innerSupportFun x.1
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere = 0) ∧
      (k : ℝ) * (∫ x, f x ^ 2 * E.innerSupportFun x.1 * principalRadiiSymm k E x
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) =
        ∫ x, E.innerSupportFun x.1 ^ 2 *
          ⟪LinearMap.newtonTensor k (tangentialHessian E.innerSupportFun x.1)
              (sphereTangentEquiv x (mgradient (𝓡 n) f x)),
            sphereTangentEquiv x (mgradient (𝓡 n) f x)⟫_ℝ
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  intro E f
  have hE : E.IsC2Plus := isC2Plus_ellipsoidOfPosDef hS_sym hS_pos
  have h0 : (0 : Euc n) ∈ interior (E : Set (Euc n)) :=
    zero_mem_interior_ellipsoidOfPosDef hS_sym hS_pos
  have hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f := contMDiff_two_inner_gradient_innerSupportFun
    ((contDiffOn_innerSupportFun_ellipsoidOfPosDef hS_sym hS_pos).of_le (by simp)) v
  have hmean : ∫ x : Sph n, f x * E.innerSupportFun x.1 * principalRadiiSymm k E x
      ∂(volume : Measure (Euc n)).toSphere = 0 := by
    have hpt : (fun x : Sph n ↦ f x * E.innerSupportFun x.1 * principalRadiiSymm k E x) =
        fun x : Sph n ↦ ⟪S v, x.1⟫_ℝ *
          LinearMap.elemSymm k (tangentialHessian E.innerSupportFun x.1) := funext fun x ↦ by
      dsimp only [f]
      rw [inner_gradient_ellipsoidOfPosDef_eq hS_sym hS_pos v x, real_inner_smul_left,
        real_inner_comm x.1 (S v), principalRadiiSymm_def]
      have hpos : E.innerSupportFun x.1 ≠ 0 :=
        (innerSupportFun_pos_of_zero_mem_interior h0 x).ne'
      dsimp only [E] at hpos ⊢; field_simp [hpos]
    rw [hpt]
    exact integral_inner_mul_elemSymm_tangentialHessian_eq_zero (Nat.le_add_left 1 n) k hE (S v)
  exact ⟨hmean,
    integral_coneVolume_gradient_eq_zero_of_isOriginSymmetric hE h0
      (isOriginSymmetric_ellipsoidOfPosDef hS_sym hS_pos),
    (principalRadiiSymm_weighted_poincare_eq_iff hn hk1 hkn hE h0 hf hmean).mpr
      ⟨S v, inner_gradient_ellipsoidOfPosDef_eq hS_sym hS_pos v⟩⟩

end WeightedPoincarePrincipalRadii

/-! ### Section 2: Main spectral estimate, equality rigidity, and centro-affine identities -/

section MainSpectralEstimate

private def coordDefect {n : ℕ} (k : ℕ) (K : ConvexBody (Euc n)) (ℓ : Fin (n + 1)) : ℝ :=
  let e := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  let g : Sph n → ℝ := fun x ↦ ⟪gradient K.innerSupportFun x.1, e ℓ⟫_ℝ
  (k : ℝ) * (∫ x : Sph n, g x * K.innerSupportFun x.1 * principalRadiiSymm k K x ∂σ) ^ 2 -
    (∫ x : Sph n, K.innerSupportFun x.1 * principalRadiiSymm k K x ∂σ) *
      ((k : ℝ) * (∫ x : Sph n, g x ^ 2 * K.innerSupportFun x.1 * principalRadiiSymm k K x ∂σ) -
        ∫ x : Sph n, K.innerSupportFun x.1 ^ 2 *
          ⟪LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun x.1)
              (sphereTangentEquiv x (mgradient (𝓡 n) g x)),
            sphereTangentEquiv x (mgradient (𝓡 n) g x)⟫_ℝ ∂σ)

private lemma coordDefect_nonneg {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {K : ConvexBody (Euc n)} (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (Euc n))) (ℓ : Fin (n + 1)) :
    0 ≤ coordDefect k K ℓ := by
  dsimp only [coordDefect]
  linarith [principalRadiiSymm_weighted_poincare_sub_le hn hk1 hkn hK
    (contMDiff_two_inner_gradient_innerSupportFun hK3 (EuclideanSpace.basisFun (Fin (n + 1)) ℝ ℓ))]

private lemma sum_coordDefect_eq {n k : ℕ} {K : ConvexBody (Euc n)} (hK : K.IsC2Plus) :
    let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
    ∑ ℓ : Fin (n + 1), coordDefect k K ℓ =
      (k : ℝ) *
        ‖∫ x : Sph n,
            (K.innerSupportFun x.1 * principalRadiiSymm k K x) • gradient K.innerSupportFun x.1
            ∂σ‖ ^ 2 -
        (∫ x : Sph n, K.innerSupportFun x.1 * principalRadiiSymm k K x ∂σ) *
          ((k : ℝ) * (∫ x : Sph n, ‖gradient K.innerSupportFun x.1‖ ^ 2 *
              (K.innerSupportFun x.1 * principalRadiiSymm k K x) ∂σ) -
            ∫ x : Sph n, K.innerSupportFun x.1 ^ 2 *
              (principalRadiiSymm 1 K x * principalRadiiSymm k K x -
                ((k + 1 : ℕ) : ℝ) * principalRadiiSymm (k + 1) K x) ∂σ) := by
  intro σ
  let e := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let w (x : Sph n) : ℝ := K.innerSupportFun x.1 * principalRadiiSymm k K x
  let Vk : ℝ := ∫ x : Sph n, w x ∂σ
  let Ck : Euc n := ∫ x : Sph n, w x • gradient K.innerSupportFun x.1 ∂σ
  let g (ℓ : Fin (n + 1)) (x : Sph n) : ℝ := ⟪gradient K.innerSupportFun x.1, e ℓ⟫_ℝ
  let gradTerm (ℓ : Fin (n + 1)) (x : Sph n) : ℝ :=
    K.innerSupportFun x.1 ^ 2 *
      ⟪LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun x.1)
          (sphereTangentEquiv x (mgradient (𝓡 n) (g ℓ) x)),
        sphereTangentEquiv x (mgradient (𝓡 n) (g ℓ) x)⟫_ℝ
  have hg_cont (ℓ : Fin (n + 1)) : Continuous (g ℓ) :=
    (continuous_gradient_sphere hK).inner (𝕜 := ℝ) continuous_const
  have hsum_mean :
      ∑ ℓ : Fin (n + 1),
          (∫ x : Sph n, g ℓ x * K.innerSupportFun x.1 * principalRadiiSymm k K x ∂σ) ^ 2 =
        ‖Ck‖ ^ 2 := by
    calc ∑ ℓ : Fin (n + 1),
            (∫ x : Sph n, g ℓ x * K.innerSupportFun x.1 * principalRadiiSymm k K x ∂σ) ^ 2
        = ∑ ℓ : Fin (n + 1), ⟪Ck, e ℓ⟫_ℝ ^ 2 := Finset.sum_congr rfl fun ℓ _ ↦ by
            rw [integral_inner_gradient_mul_eq_inner_integral hK k (e ℓ)]
      _ = ‖Ck‖ ^ 2 := sum_inner_basisFun_sq Ck
  have hsum_sq :
      ∑ ℓ : Fin (n + 1),
          (∫ x : Sph n, g ℓ x ^ 2 * K.innerSupportFun x.1 * principalRadiiSymm k K x ∂σ) =
        ∫ x : Sph n, ‖gradient K.innerSupportFun x.1‖ ^ 2 * w x ∂σ := by
    have hint_sq (ℓ : Fin (n + 1)) :
        Integrable (fun x : Sph n ↦ g ℓ x ^ 2 * K.innerSupportFun x.1 * principalRadiiSymm k K x)
          σ :=
      integrable_of_continuous_toSphere (((hg_cont ℓ).pow 2).mul
        (contMDiff_innerSupportFun_sphere hK).continuous |>.mul
        (continuous_principalRadiiSymm hK k))
    rw [← integral_finset_sum_real σ Finset.univ (fun ℓ _ ↦ hint_sq ℓ)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [w, g]
    have hmul :
        (∑ ℓ : Fin (n + 1), ⟪gradient K.innerSupportFun x.1, e ℓ⟫_ℝ ^ 2 * K.innerSupportFun x.1 *
            principalRadiiSymm k K x) =
          (∑ ℓ : Fin (n + 1), ⟪gradient K.innerSupportFun x.1, e ℓ⟫_ℝ ^ 2) *
            (K.innerSupportFun x.1 * principalRadiiSymm k K x) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul, sum_inner_basisFun_sq]
  have hsum_grad :
      ∑ ℓ : Fin (n + 1), (∫ x : Sph n, gradTerm ℓ x ∂σ) =
        ∫ x : Sph n, K.innerSupportFun x.1 ^ 2 *
          (principalRadiiSymm 1 K x * principalRadiiSymm k K x -
            ((k + 1 : ℕ) : ℝ) * principalRadiiSymm (k + 1) K x) ∂σ := by
    rw [← integral_finset_sum_real σ Finset.univ (fun ℓ _ ↦
      integrable_of_continuous_toSphere (continuous_newtonTensor_mgradient_inner_gradient hK k
        (e ℓ)))]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [gradTerm, g]
    rw [← Finset.mul_sum, sum_newtonTensor_mgradient_inner_gradient_eq hK k x]
  have hlin :
      ∑ ℓ : Fin (n + 1), coordDefect k K ℓ =
        (k : ℝ) * (∑ ℓ : Fin (n + 1),
            (∫ x : Sph n, g ℓ x * K.innerSupportFun x.1 * principalRadiiSymm k K x ∂σ) ^ 2) -
          Vk * ((k : ℝ) * (∑ ℓ : Fin (n + 1),
              ∫ x : Sph n, g ℓ x ^ 2 * K.innerSupportFun x.1 * principalRadiiSymm k K x ∂σ) -
            ∑ ℓ : Fin (n + 1), ∫ x : Sph n, gradTerm ℓ x ∂σ) := by
    simp only [coordDefect]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
  rw [hlin, hsum_mean, hsum_sq, hsum_grad]

variable {n k : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))}

/-- **Main Spectral Estimate (general-`k` cleared polynomial form)**: for `1 ≤ n`, `1 ≤ k ≤ n`,
and any `C²_+` convex body `K` in $\mathbb{R}^{n+1}$ with `C³` support function on
$\mathbb{R}^{n+1} \setminus \{0\}$ and `0 ∈ interior K`,
$$k \int_{\mathbb{S}^n} \|Dh\|^2 (h \sigma_k)\, d\mu \le
  \int_{\mathbb{S}^n} h^2 \bigl(\sigma_1 \sigma_k - (k + 1) \sigma_{k+1}\bigr)\, d\mu +
  k \frac{\|\int_{\mathbb{S}^n} (h \sigma_k) Dh\, d\mu\|^2}
  {\int_{\mathbb{S}^n} h \sigma_k\, d\mu}.$$ -/
theorem mul_integral_norm_sq_gradient_principalRadiiSymm_le (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k ≤ n) (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    (k : ℝ) * (∫ x, ‖gradient K.innerSupportFun x.1‖ ^ 2 *
        (K.innerSupportFun x.1 * principalRadiiSymm k K x)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) ≤
      (∫ x, K.innerSupportFun x.1 ^ 2 *
          (principalRadiiSymm 1 K x * principalRadiiSymm k K x -
            ((k + 1 : ℕ) : ℝ) * principalRadiiSymm (k + 1) K x)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) +
        (k : ℝ) * ‖∫ x, (K.innerSupportFun x.1 * principalRadiiSymm k K x) •
            gradient K.innerSupportFun x.1
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere‖ ^ 2 /
          ∫ x, K.innerSupportFun x.1 * principalRadiiSymm k K x
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  have hVk_pos := integral_innerSupportFun_mul_principalRadiiSymm_pos hK h0 hkn
  have hnonneg : 0 ≤ ∑ ℓ : Fin (n + 1), coordDefect k K ℓ :=
    Finset.sum_nonneg fun ℓ _ ↦ coordDefect_nonneg hn hk1 hkn hK hK3 ℓ
  rw [sum_coordDefect_eq hK] at hnonneg
  have hdiv :
      (k : ℝ) * (∫ x : Sph n, ‖gradient K.innerSupportFun x.1‖ ^ 2 *
          (K.innerSupportFun x.1 * principalRadiiSymm k K x)
          ∂(volume : Measure (Euc n)).toSphere) -
        (∫ x : Sph n, K.innerSupportFun x.1 ^ 2 *
          (principalRadiiSymm 1 K x * principalRadiiSymm k K x -
            ((k + 1 : ℕ) : ℝ) * principalRadiiSymm (k + 1) K x)
          ∂(volume : Measure (Euc n)).toSphere) ≤
      ((k : ℝ) * ‖∫ x : Sph n, (K.innerSupportFun x.1 * principalRadiiSymm k K x) •
          gradient K.innerSupportFun x.1 ∂(volume : Measure (Euc n)).toSphere‖ ^ 2) /
        (∫ x : Sph n, K.innerSupportFun x.1 * principalRadiiSymm k K x
          ∂(volume : Measure (Euc n)).toSphere) := by
    rw [le_div_iff₀ hVk_pos, mul_comm]; linarith
  linarith

/-- **Main Spectral Estimate (general-`k` quotient form)**: for `1 ≤ n`, `1 ≤ k ≤ n`, and any
`C²_+` convex body `K` in $\mathbb{R}^{n+1}$ with `C³` support function on
$\mathbb{R}^{n+1} \setminus \{0\}$ and `0 ∈ interior K`,
$$k \int_{\mathbb{S}^n} \|Dh\|^2 (h \sigma_k)\, d\mu \le
  \int_{\mathbb{S}^n} h \Bigl(\sigma_1 - (k + 1) \frac{\sigma_{k+1}}{\sigma_k}\Bigr)
  (h \sigma_k)\, d\mu +
  k \frac{\|\int_{\mathbb{S}^n} (h \sigma_k) Dh\, d\mu\|^2}
  {\int_{\mathbb{S}^n} h \sigma_k\, d\mu}.$$ -/
theorem mul_integral_norm_sq_gradient_coneVolume_k_le (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k ≤ n) (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    (k : ℝ) * (∫ x, ‖gradient K.innerSupportFun x.1‖ ^ 2 *
        (K.innerSupportFun x.1 * principalRadiiSymm k K x)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) ≤
      (∫ x, K.innerSupportFun x.1 *
          (principalRadiiSymm 1 K x -
            ((k + 1 : ℕ) : ℝ) * (principalRadiiSymm (k + 1) K x / principalRadiiSymm k K x)) *
          (K.innerSupportFun x.1 * principalRadiiSymm k K x)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) +
        (k : ℝ) * ‖∫ x, (K.innerSupportFun x.1 * principalRadiiSymm k K x) •
            gradient K.innerSupportFun x.1
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere‖ ^ 2 /
          ∫ x, K.innerSupportFun x.1 * principalRadiiSymm k K x
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  have heq :
      (∫ x : Sph n, K.innerSupportFun x.1 *
          (principalRadiiSymm 1 K x -
            ((k + 1 : ℕ) : ℝ) * (principalRadiiSymm (k + 1) K x / principalRadiiSymm k K x)) *
          (K.innerSupportFun x.1 * principalRadiiSymm k K x)
          ∂(volume : Measure (Euc n)).toSphere) =
        ∫ x : Sph n, K.innerSupportFun x.1 ^ 2 *
          (principalRadiiSymm 1 K x * principalRadiiSymm k K x -
            ((k + 1 : ℕ) : ℝ) * principalRadiiSymm (k + 1) K x)
          ∂(volume : Measure (Euc n)).toSphere :=
    integral_congr_ae (.of_forall fun x ↦ by
      dsimp only; field_simp [(principalRadiiSymm_pos hK hkn x).ne'])
  rw [heq]; exact mul_integral_norm_sq_gradient_principalRadiiSymm_le hn hk1 hkn hK hK3 h0

/-- **Main Spectral Estimate for Cone-Volume (`k = n`)**: for every `n : ℕ` and any `C²_+` convex
body `K` in $\mathbb{R}^{n+1}$ with `C³` support function on $\mathbb{R}^{n+1} \setminus \{0\}$
and `0 ∈ interior K`,
$$n \int_{\mathbb{S}^n} \|Dh\|^2 (h \sigma_n)\, d\mu \le
  \int_{\mathbb{S}^n} h (\bar{\Delta} h + n h) (h \sigma_n)\, d\mu +
  n \frac{\|\int_{\mathbb{S}^n} (h \sigma_n) Dh\, d\mu\|^2}
  {\int_{\mathbb{S}^n} h \sigma_n\, d\mu}.$$ -/
theorem mul_integral_norm_sq_gradient_coneVolume_le (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    (n : ℝ) * (∫ x, ‖gradient K.innerSupportFun x.1‖ ^ 2 *
        (K.innerSupportFun x.1 * principalRadiiSymm n K x)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) ≤
      (∫ x, K.innerSupportFun x.1 *
          (laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x +
            (n : ℝ) * K.innerSupportFun x.1) *
          (K.innerSupportFun x.1 * principalRadiiSymm n K x)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) +
        (n : ℝ) * ‖∫ x, (K.innerSupportFun x.1 * principalRadiiSymm n K x) •
            gradient K.innerSupportFun x.1
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere‖ ^ 2 /
          ∫ x, K.innerSupportFun x.1 * principalRadiiSymm n K x
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero :
        (∫ x : Sph 0, K.innerSupportFun x.1 *
            (laplaceBeltrami (𝓡 0) (K.innerSupportFun ∘ Subtype.val) x +
              ((0 : ℕ) : ℝ) * K.innerSupportFun x.1) *
            (K.innerSupportFun x.1 * principalRadiiSymm 0 K x)
            ∂(volume : Measure (Euc 0)).toSphere) = 0 := by
      refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
      dsimp only [Pi.zero_apply]
      have hlap := principalRadiiSymm_one_eq_laplaceBeltrami_add hK x
      rw [principalRadiiSymm_of_gt Nat.zero_lt_one] at hlap
      rw [← hlap, mul_zero, zero_mul]
    rw [hzero, Nat.cast_zero, zero_mul, zero_mul, zero_div, add_zero]
  · have htop := mul_integral_norm_sq_gradient_principalRadiiSymm_le hn hn le_rfl hK hK3 h0
    rwa [integral_sq_principalRadiiSymm_top_eq hK] at htop

/-- **Zero-Centroid Equality Characterization in the General-`k` Spectral Estimate**: for `1 ≤ n`,
`1 ≤ k ≤ n`, and a `C²_+` convex body `K` with `C³` support function on
$\mathbb{R}^{n+1} \setminus \{0\}$ and `0 ∈ interior K`, if
$\int_{\mathbb{S}^n} (h \sigma_k) Dh\, d\mu = 0$ and
$k \int_{\mathbb{S}^n} \|Dh\|^2 (h \sigma_k)\, d\mu =
\int_{\mathbb{S}^n} h^2 (\sigma_1 \sigma_k - (k + 1) \sigma_{k+1})\, d\mu$, then for every
$v \in \mathbb{S}^n$ there exists $w \in \mathbb{R}^{n+1}$ such that
$\langle Dh(x), v\rangle = \langle x / h(x), w\rangle$ on $\mathbb{S}^n$. -/
theorem forall_exists_inner_gradient_eq_of_principalRadiiSymm_eq (hn : 1 ≤ n)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hcent : ∫ x, (K.innerSupportFun x.1 * principalRadiiSymm k K x) •
        gradient K.innerSupportFun x.1
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere = 0)
    (heq : (k : ℝ) * (∫ x, ‖gradient K.innerSupportFun x.1‖ ^ 2 *
        (K.innerSupportFun x.1 * principalRadiiSymm k K x)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) =
      ∫ x, K.innerSupportFun x.1 ^ 2 *
        (principalRadiiSymm 1 K x * principalRadiiSymm k K x -
          ((k + 1 : ℕ) : ℝ) * principalRadiiSymm (k + 1) K x)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) :
    ∀ v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ∃ w : EuclideanSpace ℝ (Fin (n + 1)),
        ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          ⟪gradient K.innerSupportFun x.1, v.1⟫_ℝ = ⟪(K.innerSupportFun x.1)⁻¹ • x.1, w⟫_ℝ := by
  let e := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  have hVk_pos := integral_innerSupportFun_mul_principalRadiiSymm_pos hK h0 hkn
  have hsum_zero : ∑ ℓ : Fin (n + 1), coordDefect k K ℓ = 0 := by
    rw [sum_coordDefect_eq hK, hcent, norm_zero, zero_pow two_ne_zero, mul_zero, heq, sub_self,
      mul_zero, sub_zero]
  have hdef_zero : ∀ ℓ : Fin (n + 1), coordDefect k K ℓ = 0 := fun ℓ ↦
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ coordDefect_nonneg hn hk1 hkn hK hK3 j)).mp
      hsum_zero ℓ (Finset.mem_univ ℓ)
  have hbasis : ∀ ℓ : Fin (n + 1), ∃ w : Euc n, ∀ x : Sph n,
      ⟪gradient K.innerSupportFun x.1, e ℓ⟫_ℝ = ⟪(K.innerSupportFun x.1)⁻¹ • x.1, w⟫_ℝ := by
    intro ℓ
    let g : Sph n → ℝ := fun x ↦ ⟪gradient K.innerSupportFun x.1, e ℓ⟫_ℝ
    have hg_c2 : ContMDiff (𝓡 n) 𝓘(ℝ) 2 g := contMDiff_two_inner_gradient_innerSupportFun hK3 (e ℓ)
    have hmean : ∫ x : Sph n, g x * K.innerSupportFun x.1 * principalRadiiSymm k K x ∂σ = 0 := by
      dsimp only [g]
      rw [integral_inner_gradient_mul_eq_inner_integral hK k (e ℓ), hcent, inner_zero_left]
    have hd := hdef_zero ℓ
    dsimp only [coordDefect] at hd
    change (k : ℝ) * (∫ x : Sph n, g x * K.innerSupportFun x.1 * principalRadiiSymm k K x ∂σ) ^ 2 -
        (∫ x : Sph n, K.innerSupportFun x.1 * principalRadiiSymm k K x ∂σ) *
          ((k : ℝ) * (∫ x : Sph n, g x ^ 2 * K.innerSupportFun x.1 * principalRadiiSymm k K x ∂σ) -
            ∫ x : Sph n, K.innerSupportFun x.1 ^ 2 *
              ⟪LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun x.1)
                  (sphereTangentEquiv x (mgradient (𝓡 n) g x)),
                sphereTangentEquiv x (mgradient (𝓡 n) g x)⟫_ℝ ∂σ) = 0 at hd
    rw [hmean, zero_pow two_ne_zero, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero,
      or_iff_right hVk_pos.ne', sub_eq_zero] at hd
    exact (principalRadiiSymm_weighted_poincare_eq_iff hn hk1 hkn hK h0 hg_c2 hmean).mp hd
  choose wb hwb using hbasis
  refine fun v ↦ ⟨∑ ℓ : Fin (n + 1), ⟪e ℓ, v.1⟫_ℝ • wb ℓ, fun x ↦ ?_⟩
  conv_lhs => rw [← e.sum_repr' v.1]
  rw [inner_sum, inner_sum]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [real_inner_smul_right, real_inner_smul_right, hwb ℓ x]

/-- **Zero-Centroid Equality Characterization in the Top (`k = n`) Spectral Estimate**: for
`1 ≤ n` and a `C²_+` convex body `K` with `C³` support function on
$\mathbb{R}^{n+1} \setminus \{0\}$ and `0 ∈ interior K`, if
$\int_{\mathbb{S}^n} (h \sigma_n) Dh\, d\mu = 0$ and
$n \int_{\mathbb{S}^n} \|Dh\|^2 (h \sigma_n)\, d\mu =
\int_{\mathbb{S}^n} h (\bar{\Delta} h + n h) (h \sigma_n)\, d\mu$, then for every
$v \in \mathbb{S}^n$ there exists $w \in \mathbb{R}^{n+1}$ such that
$\langle Dh(x), v\rangle = \langle x / h(x), w\rangle$ on $\mathbb{S}^n$. -/
theorem forall_exists_inner_gradient_eq_of_magic_top_eq (hn : 1 ≤ n) (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hcent : ∫ x, (K.innerSupportFun x.1 * principalRadiiSymm n K x) •
        gradient K.innerSupportFun x.1
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere = 0)
    (heq : (n : ℝ) * (∫ x, ‖gradient K.innerSupportFun x.1‖ ^ 2 *
        (K.innerSupportFun x.1 * principalRadiiSymm n K x)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) =
      ∫ x, K.innerSupportFun x.1 *
        (laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x +
          (n : ℝ) * K.innerSupportFun x.1) *
        (K.innerSupportFun x.1 * principalRadiiSymm n K x)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) :
    ∀ v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ∃ w : EuclideanSpace ℝ (Fin (n + 1)),
        ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          ⟪gradient K.innerSupportFun x.1, v.1⟫_ℝ = ⟪(K.innerSupportFun x.1)⁻¹ • x.1, w⟫_ℝ :=
  forall_exists_inner_gradient_eq_of_principalRadiiSymm_eq hn hn le_rfl hK hK3 h0 hcent
    (heq.trans (integral_sq_principalRadiiSymm_top_eq hK).symm)

private lemma affine_integrand_sub_eq (hK : K.IsC2Plus) :
    let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
    (n : ℝ) * (∫ x : Sph n, ‖gradient K.innerSupportFun x.1‖ ^ 2 *
        (K.innerSupportFun x.1 * principalRadiiSymm n K x) ∂σ) -
      (∫ x : Sph n, K.innerSupportFun x.1 *
          (laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x +
            (n : ℝ) * K.innerSupportFun x.1) *
          (K.innerSupportFun x.1 * principalRadiiSymm n K x) ∂σ) =
    ∫ x : Sph n,
      ((n : ℝ) * ‖mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x‖ ^ 2 -
          K.innerSupportFun x.1 * laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x) *
        (K.innerSupportFun x.1 * principalRadiiSymm n K x) ∂σ := by
  intro σ
  have hQ_cont : Continuous (fun x : Sph n ↦ K.innerSupportFun x.1 * principalRadiiSymm n K x) :=
    (contMDiff_innerSupportFun_sphere hK).continuous.mul (continuous_principalRadiiSymm hK n)
  have hint₁ : Integrable (fun x : Sph n ↦
      (n : ℝ) * (‖gradient K.innerSupportFun x.1‖ ^ 2 *
        (K.innerSupportFun x.1 * principalRadiiSymm n K x))) σ :=
    (integrable_of_continuous_toSphere
      (((continuous_norm.comp (continuous_gradient_sphere hK)).pow 2).mul hQ_cont)).const_mul _
  have hint₂ : Integrable (fun x : Sph n ↦ K.innerSupportFun x.1 *
      (laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x + (n : ℝ) * K.innerSupportFun x.1)
      * (K.innerSupportFun x.1 * principalRadiiSymm n K x)) σ :=
    integrable_of_continuous_toSphere
      (((contMDiff_innerSupportFun_sphere hK).continuous.mul
        ((continuous_laplaceBeltrami (contMDiff_innerSupportFun_sphere hK)).add
          (continuous_const.mul (contMDiff_innerSupportFun_sphere hK).continuous))).mul hQ_cont)
  rw [← integral_const_mul, ← integral_sub hint₁ hint₂]
  exact integral_congr_ae (.of_forall fun x ↦ by
    dsimp only; rw [norm_gradient_innerSupportFun_sq_eq hK x]; ring)

/-- **Centro-Affine Logarithmic Gradient Identity**: for every `n : ℕ` and any `C²_+` convex body
`K` in $\mathbb{R}^{n+1}$ with `C³` support function on $\mathbb{R}^{n+1} \setminus \{0\}$ and
`0 ∈ interior K`,
$$\int_{\mathbb{S}^n}
  \Bigl\langle h(x) Dh(x),\, d\iota_x\Bigl(\bar{\nabla}\log\frac{h^{n+2}}{\mathcal{K}}(x)\Bigr)
  \Bigr\rangle \frac{h(x)}{\mathcal{K}(x)}\, d\mu(x) =
  \int_{\mathbb{S}^n} \bigl(n \|\bar{\nabla} h(x)\|_{\bar{g}}^2 - h(x) \bar{\Delta} h(x)\bigr)
  (h(x) \sigma_n(x))\, d\mu(x).$$ -/
theorem integral_inner_gradient_coneVolume_mgradient_log_eq (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    (∫ x, ⟪K.innerSupportFun x.1 • gradient K.innerSupportFun x.1,
          (sphereTangentEquiv x (mgradient (𝓡 n)
              (fun y ↦ Real.log (K.innerSupportFun y.1 ^ (n + 2) / K.gaussCurvature y)) x) :
            EuclideanSpace ℝ (Fin (n + 1)))⟫_ℝ * (K.innerSupportFun x.1 / K.gaussCurvature x)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) =
      ∫ x, ((n : ℝ) * ‖mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x‖ ^ 2 -
          K.innerSupportFun x.1 * laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x) *
        (K.innerSupportFun x.1 * principalRadiiSymm n K x)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  let h : Sph n → ℝ := K.innerSupportFun ∘ Subtype.val
  let Q : Sph n → ℝ := fun y ↦ K.innerSupportFun y.1 * principalRadiiSymm n K y
  let Φ : Sph n → ℝ := fun y ↦ Real.log (K.innerSupportFun y.1 ^ (n + 2) / K.gaussCurvature y)
  have hh_c2 : ContMDiff (𝓡 n) 𝓘(ℝ) 2 h := contMDiff_innerSupportFun_sphere hK
  have hh_c1 : ContMDiff (𝓡 n) 𝓘(ℝ) 1 h := hh_c2.of_le one_le_two
  have hQ_c1 : ContMDiff (𝓡 n) 𝓘(ℝ) 1 Q := hh_c1.mul (contMDiff_principalRadiiSymm hK3 n)
  have hhQ_c1 : ContMDiff (𝓡 n) 𝓘(ℝ) 1 (h * Q) := hh_c1.mul hQ_c1
  have hpt (x : Sph n) :
      ⟪K.innerSupportFun x.1 • gradient K.innerSupportFun x.1,
          (sphereTangentEquiv x (mgradient (𝓡 n) Φ x) : Euc n)⟫_ℝ *
        (K.innerSupportFun x.1 / K.gaussCurvature x) =
      ⟪mgradient (𝓡 n) (h * Q) x, mgradient (𝓡 n) h x⟫_ℝ +
        (n : ℝ) * ‖mgradient (𝓡 n) h x‖ ^ 2 * Q x := by
    let wΦ := sphereTangentEquiv x (mgradient (𝓡 n) Φ x)
    have horth : ⟪x.1, (wΦ : Euc n)⟫_ℝ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp wΦ.2
    have hinner_X :
        ⟪K.innerSupportFun x.1 • gradient K.innerSupportFun x.1, (wΦ : Euc n)⟫_ℝ =
          h x * ⟪mgradient (𝓡 n) h x, mgradient (𝓡 n) Φ x⟫_ℝ := by
      rw [gradient_innerSupportFun_eq_add_mgradient hK x, smul_add, inner_add_left, smul_smul,
        real_inner_smul_left, horth, mul_zero, zero_add, real_inner_smul_left,
        ← Submodule.coe_inner, (sphereTangentEquiv x).inner_map_map]
      rfl
    have hm_mul := congrFun (mgradient_mul
      (hh_c1.mdifferentiable one_ne_zero) (hQ_c1.mdifferentiable one_ne_zero)) x
    have hprod :
        h x * ⟪mgradient (𝓡 n) h x, mgradient (𝓡 n) Q x⟫_ℝ =
          ⟪mgradient (𝓡 n) (h * Q) x, mgradient (𝓡 n) h x⟫_ℝ - Q x * ‖mgradient (𝓡 n) h x‖ ^ 2 := by
      rw [hm_mul, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, real_inner_comm (mgradient (𝓡 n) Q x)]; ring
    rw [hinner_X, mul_assoc, mul_comm ⟪_, _⟫_ℝ, ← real_inner_smul_right,
      coneVolume_smul_mgradient_log_eq hK hK3 h0 x, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    change h x * (⟪mgradient (𝓡 n) h x, mgradient (𝓡 n) Q x⟫_ℝ +
        ((n + 1 : ℕ) : ℝ) * principalRadiiSymm n K x * ‖mgradient (𝓡 n) h x‖ ^ 2) = _
    have hexp :
        h x * (⟪mgradient (𝓡 n) h x, mgradient (𝓡 n) Q x⟫_ℝ +
          ((n + 1 : ℕ) : ℝ) * principalRadiiSymm n K x * ‖mgradient (𝓡 n) h x‖ ^ 2) =
        h x * ⟪mgradient (𝓡 n) h x, mgradient (𝓡 n) Q x⟫_ℝ +
          ((n + 1 : ℕ) : ℝ) * Q x * ‖mgradient (𝓡 n) h x‖ ^ 2 := by
      dsimp only [Q, h, Function.comp_apply]; ring
    rw [hexp, hprod]; push_cast; ring
  have hint₁ : Integrable (fun x : Sph n ↦
      ⟪mgradient (𝓡 n) (h * Q) x, mgradient (𝓡 n) h x⟫_ℝ) σ :=
    integrable_of_continuous_toSphere (continuous_inner_mgradient hhQ_c1 hh_c1)
  have hint₂ : Integrable (fun x : Sph n ↦ (n : ℝ) * ‖mgradient (𝓡 n) h x‖ ^ 2 * Q x) σ :=
    integrable_of_continuous_toSphere
      ((continuous_const.mul (continuous_norm_sq_mgradient hh_c1)).mul hQ_c1.continuous)
  have hint₃ : Integrable (fun x : Sph n ↦ h x * laplaceBeltrami (𝓡 n) h x * Q x) σ :=
    integrable_of_continuous_toSphere
      ((hh_c1.continuous.mul (continuous_laplaceBeltrami hh_c2)).mul hQ_c1.continuous)
  have hibp :
      ∫ x : Sph n, ⟪mgradient (𝓡 n) (h * Q) x, mgradient (𝓡 n) h x⟫_ℝ ∂σ =
        -∫ x : Sph n, h x * laplaceBeltrami (𝓡 n) h x * Q x ∂σ := by
    rw [← neg_eq_iff_eq_neg.mpr (integral_mul_laplaceBeltrami_toSphere hhQ_c1 hh_c2)]
    exact congrArg Neg.neg (integral_congr_ae (.of_forall fun x ↦ by
      dsimp only [Pi.mul_apply]; ring))
  change (∫ x : Sph n, ⟪K.innerSupportFun x.1 • gradient K.innerSupportFun x.1,
        (sphereTangentEquiv x (mgradient (𝓡 n) Φ x) : Euc n)⟫_ℝ *
      (K.innerSupportFun x.1 / K.gaussCurvature x) ∂σ) =
    ∫ x : Sph n, ((n : ℝ) * ‖mgradient (𝓡 n) h x‖ ^ 2 - h x * laplaceBeltrami (𝓡 n) h x) * Q x ∂σ
  have hrhs_split :
      (∫ x : Sph n, ((n : ℝ) * ‖mgradient (𝓡 n) h x‖ ^ 2 -
          h x * laplaceBeltrami (𝓡 n) h x) * Q x ∂σ) =
        (∫ x : Sph n, (n : ℝ) * ‖mgradient (𝓡 n) h x‖ ^ 2 * Q x ∂σ) -
          ∫ x : Sph n, h x * laplaceBeltrami (𝓡 n) h x * Q x ∂σ := by
    rw [← integral_sub hint₂ hint₃]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)
  rw [integral_congr_ae (.of_forall hpt), integral_add hint₁ hint₂, hibp, hrhs_split]; ring

/-- **Centro-Affine Ratio Gradient Identity (log-free form)**: for every `n : ℕ` and any `C²_+`
convex body `K` in $\mathbb{R}^{n+1}$ with `C³` support function on
$\mathbb{R}^{n+1} \setminus \{0\}$ and `0 ∈ interior K`,
$$\int_{\mathbb{S}^n}
  \Bigl\langle Dh(x),\, d\iota_x\Bigl(\bar{\nabla}\frac{h^{n+2}}{\mathcal{K}}(x)\Bigr)
  \Bigr\rangle h(x)^{-n}\, d\mu(x) =
  \int_{\mathbb{S}^n} \bigl(n \|\bar{\nabla} h(x)\|_{\bar{g}}^2 - h(x) \bar{\Delta} h(x)\bigr)
  (h(x) \sigma_n(x))\, d\mu(x).$$ -/
theorem integral_inner_gradient_mgradient_coneVolumeRatio_eq (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    (∫ x, ⟪gradient K.innerSupportFun x.1,
          (sphereTangentEquiv x (mgradient (𝓡 n)
              (fun y ↦ K.innerSupportFun y.1 ^ (n + 2) / K.gaussCurvature y) x) :
            EuclideanSpace ℝ (Fin (n + 1)))⟫_ℝ * K.innerSupportFun x.1 ^ (-(n : ℤ))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) =
      ∫ x, ((n : ℝ) * ‖mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x‖ ^ 2 -
          K.innerSupportFun x.1 * laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x) *
        (K.innerSupportFun x.1 * principalRadiiSymm n K x)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  rw [← integral_inner_gradient_coneVolume_mgradient_log_eq hK hK3 h0]
  have hR_mdiff : MDifferentiable (𝓡 n) 𝓘(ℝ)
      (fun y : Sph n ↦ K.innerSupportFun y.1 ^ (n + 2) / K.gaussCurvature y) :=
    (contMDiff_coneVolumeRatio hK hK3).mdifferentiable one_ne_zero
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  have hh_ne : K.innerSupportFun x.1 ≠ 0 := (innerSupportFun_pos_of_zero_mem_interior h0 x).ne'
  have hK_ne : K.gaussCurvature x ≠ 0 := hK.gaussCurvature_ne_zero x
  rw [mgradient_log (hR_mdiff x), map_smul, Submodule.coe_smul, real_inner_smul_left,
    real_inner_smul_right, zpow_neg, zpow_natCast, pow_add]
  field_simp [hh_ne, hK_ne]

/-- **Centro-Affine Spectral Inequality**: for every `n : ℕ` and any `C²_+` convex body `K` in
$\mathbb{R}^{n+1}$ with `C³` support function on $\mathbb{R}^{n+1} \setminus \{0\}$ and
`0 ∈ interior K`,
$$\int_{\mathbb{S}^n} \bigl(n \|\bar{\nabla} h\|_{\bar{g}}^2 - h \bar{\Delta} h\bigr)
  (h \sigma_n)\, d\mu \le
  n \frac{\|\int_{\mathbb{S}^n} (h \sigma_n) Dh\, d\mu\|^2}
  {\int_{\mathbb{S}^n} h \sigma_n\, d\mu}.$$ -/
theorem integral_sub_mul_laplaceBeltrami_le (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    (∫ x, ((n : ℝ) * ‖mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x‖ ^ 2 -
          K.innerSupportFun x.1 * laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x) *
        (K.innerSupportFun x.1 * principalRadiiSymm n K x)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) ≤
      (n : ℝ) * ‖∫ x, (K.innerSupportFun x.1 * principalRadiiSymm n K x) •
          gradient K.innerSupportFun x.1
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere‖ ^ 2 /
        ∫ x, K.innerSupportFun x.1 * principalRadiiSymm n K x
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  linarith [mul_integral_norm_sq_gradient_coneVolume_le hK hK3 h0, affine_integrand_sub_eq hK]

/-- **Zero-Centroid Equality Characterization in the Centro-Affine Spectral Inequality**: for
`1 ≤ n` and a `C²_+` convex body `K` with `C³` support function on
$\mathbb{R}^{n+1} \setminus \{0\}$ and `0 ∈ interior K`, if
$\int_{\mathbb{S}^n} (h \sigma_n) Dh\, d\mu = 0$ and
$\int_{\mathbb{S}^n} (n \|\bar{\nabla} h\|_{\bar{g}}^2 - h \bar{\Delta} h) (h \sigma_n)\, d\mu = 0$,
then for every $v \in \mathbb{S}^n$ there exists $w \in \mathbb{R}^{n+1}$ such that
$\langle Dh(x), v\rangle = \langle x / h(x), w\rangle$ on $\mathbb{S}^n$. -/
theorem forall_exists_inner_gradient_eq_of_affine_eq_zero (hn : 1 ≤ n) (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hcent : ∫ x, (K.innerSupportFun x.1 * principalRadiiSymm n K x) •
        gradient K.innerSupportFun x.1
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere = 0)
    (haff : ∫ x, ((n : ℝ) * ‖mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x‖ ^ 2 -
        K.innerSupportFun x.1 * laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x) *
      (K.innerSupportFun x.1 * principalRadiiSymm n K x)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere = 0) :
    ∀ v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ∃ w : EuclideanSpace ℝ (Fin (n + 1)),
        ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          ⟪gradient K.innerSupportFun x.1, v.1⟫_ℝ = ⟪(K.innerSupportFun x.1)⁻¹ • x.1, w⟫_ℝ :=
  forall_exists_inner_gradient_eq_of_magic_top_eq hn hK hK3 h0 hcent
    (by linarith [affine_integrand_sub_eq hK, haff])

end MainSpectralEstimate

/-! ### Section 3: Centro-affine squared-support gradient comparison (`line 261`) -/

section CentroAffineComparison

variable {n : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))}

/-- **Centro-Affine Squared-Support Gradient Inequality (origin-centered centroid)**: for every
`n : ℕ` and any `C²_+` convex body `K` in $\mathbb{R}^{n+1}$ with `C³` support function on
$\mathbb{R}^{n+1} \setminus \{0\}`, `0 ∈ interior K`, and $\mathrm{barycenter}(K) = 0$,
$$\int_{\mathbb{S}^n} \Bigl\langle \bar{\nabla}\log\frac{h^{n+2}}{\mathcal{K}},\,
  \bar{\nabla}(h^2) \Bigr\rangle_{\bar{g}} \frac{h}{\mathcal{K}}\, d\mu \le 0.$$ -/
theorem integral_inner_mgradient_log_mgradient_sq_nonpos (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbary : Convex.barycenter (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) = 0) :
    ∫ x, ⟪mgradient (𝓡 n)
          (fun y ↦ Real.log (K.innerSupportFun y.1 ^ (n + 2) / K.gaussCurvature y)) x,
        mgradient (𝓡 n) (fun y ↦ K.innerSupportFun y.1 ^ 2) x⟫_ℝ *
        (K.innerSupportFun x.1 / K.gaussCurvature x)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ≤ 0 := by
  let h : Sph n → ℝ := K.innerSupportFun ∘ Subtype.val
  let Φ : Sph n → ℝ := fun y ↦ Real.log (K.innerSupportFun y.1 ^ (n + 2) / K.gaussCurvature y)
  have hh_mdiff : MDifferentiable (𝓡 n) 𝓘(ℝ) h :=
    ((contMDiff_innerSupportFun_sphere hK).of_le one_le_two).mdifferentiable one_ne_zero
  have heq :
      (fun x : Sph n ↦
          ⟪mgradient (𝓡 n) Φ x, mgradient (𝓡 n) (fun y : Sph n ↦ K.innerSupportFun y.1 ^ 2) x⟫_ℝ *
            (K.innerSupportFun x.1 / K.gaussCurvature x)) =
        fun x : Sph n ↦ (2 : ℝ) * (⟪K.innerSupportFun x.1 • gradient K.innerSupportFun x.1,
            (sphereTangentEquiv x (mgradient (𝓡 n) Φ x) : Euc n)⟫_ℝ *
          (K.innerSupportFun x.1 / K.gaussCurvature x)) := funext fun x ↦ by
    have hsq_grad : mgradient (𝓡 n) ((fun t : ℝ ↦ t ^ 2) ∘ h) x =
        ((2 : ℝ) * h x) • mgradient (𝓡 n) h x :=
      mgradient_comp_hasDerivAt (f := h) (by simpa using hasDerivAt_pow 2 (h x)) (hh_mdiff x)
    let wΦ := sphereTangentEquiv x (mgradient (𝓡 n) Φ x)
    have horth : ⟪x.1, (wΦ : Euc n)⟫_ℝ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp wΦ.2
    rw [gradient_innerSupportFun_eq_add_mgradient hK x, smul_add, inner_add_left, smul_smul,
      real_inner_smul_left, horth, mul_zero, zero_add, real_inner_smul_left,
      ← Submodule.coe_inner, (sphereTangentEquiv x).inner_map_map]
    change ⟪mgradient (𝓡 n) Φ x, mgradient (𝓡 n) ((fun t : ℝ ↦ t ^ 2) ∘ h) x⟫_ℝ *
        (K.innerSupportFun x.1 / K.gaussCurvature x) = _
    rw [hsq_grad, real_inner_smul_right, real_inner_comm (mgradient (𝓡 n) Φ x)]
    dsimp only [h, Function.comp_apply]; ring
  have hcent := (integral_coneVolume_gradient_eq_zero_iff_barycenter_eq_zero hK h0).mpr hbary
  have hbound := integral_sub_mul_laplaceBeltrami_le hK hK3 h0
  rw [hcent, norm_zero, zero_pow two_ne_zero, mul_zero, zero_div] at hbound
  change ∫ x : Sph n,
      ⟪mgradient (𝓡 n) Φ x, mgradient (𝓡 n) (fun y : Sph n ↦ K.innerSupportFun y.1 ^ 2) x⟫_ℝ *
        (K.innerSupportFun x.1 / K.gaussCurvature x)
      ∂(volume : Measure (Euc n)).toSphere ≤ 0
  rw [heq, integral_const_mul, integral_inner_gradient_coneVolume_mgradient_log_eq hK hK3 h0]
  linarith

/-- **Centro-Affine Squared-Support Gradient Inequality (origin-symmetric body)**: for every
`n : ℕ` and any origin-symmetric `C²_+` convex body `K` in $\mathbb{R}^{n+1}$ with `C³` support
function on $\mathbb{R}^{n+1} \setminus \{0\}$ and `0 ∈ interior K`,
$$\int_{\mathbb{S}^n} \Bigl\langle \bar{\nabla}\log\frac{h^{n+2}}{\mathcal{K}},\,
  \bar{\nabla}(h^2) \Bigr\rangle_{\bar{g}} \frac{h}{\mathcal{K}}\, d\mu \le 0.$$ -/
theorem integral_inner_mgradient_log_mgradient_sq_nonpos_of_isOriginSymmetric
    (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1))))) (hsym : K.IsOriginSymmetric) :
    ∫ x, ⟪mgradient (𝓡 n)
          (fun y ↦ Real.log (K.innerSupportFun y.1 ^ (n + 2) / K.gaussCurvature y)) x,
        mgradient (𝓡 n) (fun y ↦ K.innerSupportFun y.1 ^ 2) x⟫_ℝ *
        (K.innerSupportFun x.1 / K.gaussCurvature x)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ≤ 0 :=
  integral_inner_mgradient_log_mgradient_sq_nonpos hK hK3 h0
    (Convex.barycenter_eq_zero_of_neg_eq hsym.neg_coe)

end CentroAffineComparison

/-! ### Section 4: Centered ellipsoid equality & concrete `[Nontrivial]` witnesses (`1 ≤ n`) -/

section Witnesses

variable {n : ℕ}

/-- **Exact Equality in the Main Spectral Estimate on Centered Ellipsoids**: for `1 ≤ n` and any
symmetric positive definite `S`, `E = ellipsoidOfPosDef hS_sym hS_pos` has vanishing $\sigma_k$
centroid integral and achieves exact equality in both the general-`k` spectral inequality
(`1 ≤ k ≤ n`) and the centro-affine inequality. -/
theorem ellipsoidOfPosDef_magic_eq (hn : 1 ≤ n)
    {S : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (hS_sym : S.IsSymmetric)
    (hS_pos : ∀ v : EuclideanSpace ℝ (Fin (n + 1)), v ≠ 0 → 0 < ⟪v, S v⟫_ℝ) :
    let E := ellipsoidOfPosDef hS_sym hS_pos
    (∀ {k : ℕ}, 1 ≤ k → k ≤ n →
      (∫ x, (E.innerSupportFun x.1 * principalRadiiSymm k E x) • gradient E.innerSupportFun x.1
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere = 0) ∧
        (k : ℝ) * (∫ x, ‖gradient E.innerSupportFun x.1‖ ^ 2 *
            (E.innerSupportFun x.1 * principalRadiiSymm k E x)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) =
          ∫ x, E.innerSupportFun x.1 ^ 2 *
            (principalRadiiSymm 1 E x * principalRadiiSymm k E x -
              ((k + 1 : ℕ) : ℝ) * principalRadiiSymm (k + 1) E x)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) ∧
      (∫ x, ((n : ℝ) * ‖mgradient (𝓡 n) (E.innerSupportFun ∘ Subtype.val) x‖ ^ 2 -
            E.innerSupportFun x.1 * laplaceBeltrami (𝓡 n) (E.innerSupportFun ∘ Subtype.val) x) *
          (E.innerSupportFun x.1 * principalRadiiSymm n E x)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) = 0 := by
  intro E
  have hE : E.IsC2Plus := isC2Plus_ellipsoidOfPosDef hS_sym hS_pos
  have h0 : (0 : Euc n) ∈ interior (E : Set (Euc n)) :=
    zero_mem_interior_ellipsoidOfPosDef hS_sym hS_pos
  let e := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  have hk_all : ∀ {k : ℕ}, 1 ≤ k → k ≤ n →
      (∫ x : Sph n, (E.innerSupportFun x.1 * principalRadiiSymm k E x) •
          gradient E.innerSupportFun x.1 ∂(volume : Measure (Euc n)).toSphere = 0) ∧
        (k : ℝ) * (∫ x : Sph n, ‖gradient E.innerSupportFun x.1‖ ^ 2 *
            (E.innerSupportFun x.1 * principalRadiiSymm k E x)
            ∂(volume : Measure (Euc n)).toSphere) =
          ∫ x : Sph n, E.innerSupportFun x.1 ^ 2 *
            (principalRadiiSymm 1 E x * principalRadiiSymm k E x -
              ((k + 1 : ℕ) : ℝ) * principalRadiiSymm (k + 1) E x)
            ∂(volume : Measure (Euc n)).toSphere := by
    intro k hk1 hkn
    have hVk_pos := integral_innerSupportFun_mul_principalRadiiSymm_pos hE h0 hkn
    have hcent : ∫ x : Sph n, (E.innerSupportFun x.1 * principalRadiiSymm k E x) •
        gradient E.innerSupportFun x.1 ∂(volume : Measure (Euc n)).toSphere = 0 := by
      apply e.toBasis.ext_elem; intro ℓ
      rw [map_zero, Finsupp.zero_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply, real_inner_comm,
        ← integral_inner_gradient_mul_eq_inner_integral hE k (e ℓ)]
      exact (ellipsoidOfPosDef_weighted_poincare_eq hn hk1 hkn hS_sym hS_pos (e ℓ)).1
    have hdef_zero : ∑ ℓ : Fin (n + 1), coordDefect k E ℓ = 0 := by
      refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
      obtain ⟨hmean_ℓ, -, heq_ℓ⟩ :=
        ellipsoidOfPosDef_weighted_poincare_eq hn hk1 hkn hS_sym hS_pos (e ℓ)
      dsimp only [coordDefect]
      rw [hmean_ℓ, heq_ℓ, zero_pow two_ne_zero, mul_zero, sub_self, mul_zero, sub_zero]
    rw [sum_coordDefect_eq hE, hcent, norm_zero, zero_pow two_ne_zero, mul_zero, zero_sub,
      neg_eq_zero, mul_eq_zero, or_iff_right hVk_pos.ne', sub_eq_zero] at hdef_zero
    exact ⟨hcent, hdef_zero⟩
  refine ⟨hk_all, ?_⟩
  have htop' := (hk_all hn le_rfl).2.trans (integral_sq_principalRadiiSymm_top_eq hE)
  linarith [affine_integrand_sub_eq hE, htop']

/-- **Non-spherical equality witness (`1 ≤ n`)**: there exists an origin-symmetric `C²_+`
unimodular ellipsoid `K` with `C³` support function on $\mathbb{R}^{n+1} \setminus \{0\}$ and
`0 ∈ interior K` that is not an Euclidean ball of any radius, yet achieves exact equality in the
general-`k` spectral estimate for every `1 ≤ k ≤ n` and in the centro-affine spectral estimate. -/
theorem exists_unimodular_ellipsoid_magic_eq_witness (hn : 1 ≤ n) :
    ∃ K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))),
      K.IsC2Plus ∧
        ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
        (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
          interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
        K.IsOriginSymmetric ∧ Convex.IsEllipsoid (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
        (¬ ∃ r : ℝ, 0 < r ∧
          (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) = Metric.closedBall 0 r) ∧
        (∀ {k : ℕ}, 1 ≤ k → k ≤ n →
          (k : ℝ) * (∫ x, ‖gradient K.innerSupportFun x.1‖ ^ 2 *
              (K.innerSupportFun x.1 * principalRadiiSymm k K x)
              ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) =
            (∫ x, K.innerSupportFun x.1 ^ 2 *
                (principalRadiiSymm 1 K x * principalRadiiSymm k K x -
                  ((k + 1 : ℕ) : ℝ) * principalRadiiSymm (k + 1) K x)
                ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) +
              (k : ℝ) * ‖∫ x, (K.innerSupportFun x.1 * principalRadiiSymm k K x) •
                  gradient K.innerSupportFun x.1
                  ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere‖ ^ 2 /
                ∫ x, K.innerSupportFun x.1 * principalRadiiSymm k K x
                  ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) ∧
        (∫ x, ((n : ℝ) * ‖mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x‖ ^ 2 -
            K.innerSupportFun x.1 * laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x) *
          (K.innerSupportFun x.1 * principalRadiiSymm n K x)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) =
          (n : ℝ) * ‖∫ x, (K.innerSupportFun x.1 * principalRadiiSymm n K x) •
              gradient K.innerSupportFun x.1
              ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere‖ ^ 2 /
            ∫ x, K.innerSupportFun x.1 * principalRadiiSymm n K x
              ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  obtain ⟨K, hK, hK_inf, h0, hsym, hell, hcurv, hnotball⟩ := exists_unimodular_ellipsoid_not_ball hn
  have hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (Euc n)) := hK_inf.of_le (by simp)
  have hcent := integral_coneVolume_gradient_eq_zero_of_isOriginSymmetric hK h0 hsym
  have hlog_zero :
      (fun y : Sph n ↦ Real.log (K.innerSupportFun y.1 ^ (n + 2) / K.gaussCurvature y)) =
        fun _ ↦ 0 := funext fun y ↦ by
    rw [hcurv y, div_self (pow_ne_zero (n + 2) (innerSupportFun_pos_of_zero_mem_interior h0 y).ne'),
      Real.log_one]
  have haff_zero :
      (∫ x : Sph n, ((n : ℝ) * ‖mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x‖ ^ 2 -
          K.innerSupportFun x.1 * laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x) *
        (K.innerSupportFun x.1 * principalRadiiSymm n K x)
        ∂(volume : Measure (Euc n)).toSphere) = 0 := by
    rw [← integral_inner_gradient_coneVolume_mgradient_log_eq hK hK3 h0]
    refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
    dsimp only [Pi.zero_apply]
    rw [hlog_zero, mgradient_const, Pi.zero_apply, map_zero, Submodule.coe_zero,
      inner_zero_right, zero_mul]
  have hrel := forall_exists_inner_gradient_eq_of_affine_eq_zero hn hK hK3 h0 hcent haff_zero
  obtain ⟨-, -, S, hS_sym, hS_pos, hK_eq, -⟩ :=
    isEllipsoid_of_forall_exists_inner_gradient_eq hK h0 hrel
  refine ⟨K, hK, hK3, h0, hsym, hell, hnotball, ?_, ?_⟩
  · intro k hk1 hkn; subst hK_eq
    obtain ⟨hcent_k, heq_k⟩ := (ellipsoidOfPosDef_magic_eq hn hS_sym hS_pos).1 hk1 hkn
    rw [hcent_k, norm_zero, zero_pow two_ne_zero, mul_zero, zero_div, add_zero]; exact heq_k
  · rw [hcent, norm_zero, zero_pow two_ne_zero, mul_zero, zero_div]; exact haff_zero

/-- **Strict inequality (`<`) witness (`1 ≤ n`)**: on the shifted unit ball
$K = \frac{1}{2} e_0 + \overline{B}(0, 1)$, strict inequality holds in both the cone-volume
spectral inequality and its centro-affine reformulation. -/
theorem exists_shifted_unitBall_magic_lt_witness (hn : 1 ≤ n) :
    ∃ K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))),
      K.IsC2Plus ∧
        ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
        (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
          interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
        (n : ℝ) * (∫ x, ‖gradient K.innerSupportFun x.1‖ ^ 2 *
            (K.innerSupportFun x.1 * principalRadiiSymm n K x)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) <
          (∫ x, K.innerSupportFun x.1 *
              (laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x +
                (n : ℝ) * K.innerSupportFun x.1) *
              (K.innerSupportFun x.1 * principalRadiiSymm n K x)
              ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) +
            (n : ℝ) * ‖∫ x, (K.innerSupportFun x.1 * principalRadiiSymm n K x) •
                gradient K.innerSupportFun x.1
                ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere‖ ^ 2 /
              ∫ x, K.innerSupportFun x.1 * principalRadiiSymm n K x
                ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ∧
        (∫ x, ((n : ℝ) * ‖mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x‖ ^ 2 -
            K.innerSupportFun x.1 * laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x) *
          (K.innerSupportFun x.1 * principalRadiiSymm n K x)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) <
          (n : ℝ) * ‖∫ x, (K.innerSupportFun x.1 * principalRadiiSymm n K x) •
              gradient K.innerSupportFun x.1
              ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere‖ ^ 2 /
            ∫ x, K.innerSupportFun x.1 * principalRadiiSymm n K x
              ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let i₀ : Fin (n + 1) := ⟨0, by omega⟩; let i₁ : Fin (n + 1) := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
  let e₀ : Euc n := b i₀; let e₁ : Euc n := b i₁; let a : Euc n := (1 / 2 : ℝ) • e₀
  let K : ConvexBody (Euc n) := a +ᵥ unitBall (n + 1)
  have hK : K.IsC2Plus := (isC2Plus_unitBall (n + 1)).vadd a
  have hsupp_eq : K.innerSupportFun = fun z : Euc n ↦ ⟪a, z⟫_ℝ + ‖z‖ := by
    ext z; rw [innerSupportFun_vadd, innerSupportFun_unitBall]
  have hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (Euc n)) := by
    rw [hsupp_eq]
    exact (innerSL ℝ a).contDiff.contDiffOn.add
      (fun z hz ↦ (contDiffAt_norm ℝ hz).contDiffWithinAt)
  have h0 : (0 : Euc n) ∈ interior (K : Set (Euc n)) := by
    have hcoe : (K : Set (Euc n)) = Metric.closedBall a 1 := by
      rw [coe_vadd, coe_unitBall]; ext y; simp [dist_eq_norm, sub_eq_add_neg]
    rw [hcoe, mem_interior_iff_mem_nhds]
    refine Metric.mem_nhds_iff.mpr ⟨1 / 4, by norm_num, fun y hy ↦ Metric.mem_closedBall.mpr ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hy
    have ha_norm : ‖a‖ = 1 / 2 := by
      dsimp only [a, e₀]; rw [norm_smul, Real.norm_eq_abs, b.orthonormal.1 i₀, mul_one]; norm_num
    rw [dist_eq_norm]; linarith [norm_sub_le y a]
  have hgrad_sphere (x : Sph n) : gradient K.innerSupportFun x.1 = a + x.1 := by
    have hnorm_fd : HasFDerivAt (fun z : Euc n ↦ ‖z‖) (innerSL ℝ x.1) x.1 := by
      have hcomp := (Real.hasDerivAt_sqrt (by rw [norm_eq_of_mem_sphere x]; norm_num :
          ‖x.1‖ ^ 2 ≠ 0)).comp_hasFDerivAt x.1 (hasStrictFDerivAt_norm_sq x.1).hasFDerivAt
      change HasFDerivAt (fun z : Euc n ↦ Real.sqrt (‖z‖ ^ 2)) _ x.1 at hcomp
      rw [show (fun z : Euc n ↦ Real.sqrt (‖z‖ ^ 2)) = fun z : Euc n ↦ ‖z‖ from
        funext fun z ↦ Real.sqrt_sq (norm_nonneg z), norm_eq_of_mem_sphere x, one_pow,
        Real.sqrt_one] at hcomp
      exact hcomp.congr_fderiv (ContinuousLinearMap.ext fun w ↦ by simp [innerSL_apply_apply])
    refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
    rw [hsupp_eq]
    exact ((innerSL ℝ a).hasFDerivAt.add hnorm_fd).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ by simp [InnerProductSpace.toDual_apply_apply])
  have hne_magic :
      (n : ℝ) * (∫ x : Sph n, ‖gradient K.innerSupportFun x.1‖ ^ 2 *
          (K.innerSupportFun x.1 * principalRadiiSymm n K x)
          ∂(volume : Measure (Euc n)).toSphere) ≠
        (∫ x : Sph n, K.innerSupportFun x.1 *
            (laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x +
              (n : ℝ) * K.innerSupportFun x.1) *
            (K.innerSupportFun x.1 * principalRadiiSymm n K x)
            ∂(volume : Measure (Euc n)).toSphere) +
          (n : ℝ) * ‖∫ x : Sph n, (K.innerSupportFun x.1 * principalRadiiSymm n K x) •
              gradient K.innerSupportFun x.1 ∂(volume : Measure (Euc n)).toSphere‖ ^ 2 /
            ∫ x : Sph n, K.innerSupportFun x.1 * principalRadiiSymm n K x
              ∂(volume : Measure (Euc n)).toSphere := by
    intro heq
    have hVn_pos := integral_innerSupportFun_mul_principalRadiiSymm_pos hK h0 (le_rfl : n ≤ n)
    have hsum_zero : ∑ ℓ : Fin (n + 1), coordDefect n K ℓ = 0 := by
      rw [sum_coordDefect_eq hK, integral_sq_principalRadiiSymm_top_eq hK]
      have hmul := congrArg (· * ∫ x : Sph n, K.innerSupportFun x.1 * principalRadiiSymm n K x
        ∂(volume : Measure (Euc n)).toSphere) heq
      rw [add_mul, div_mul_cancel₀ _ hVn_pos.ne'] at hmul; linarith
    have hd₁ : coordDefect n K i₁ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ coordDefect_nonneg hn hn le_rfl hK hK3 j)).mp
        hsum_zero i₁ (Finset.mem_univ i₁)
    dsimp only [coordDefect] at hd₁
    obtain ⟨w, c, hwc⟩ :=
      (principalRadiiSymm_weighted_poincare_sub_eq_iff hn hn le_rfl hK h0
        (contMDiff_two_inner_gradient_innerSupportFun hK3 e₁)).mp (sub_eq_zero.mp hd₁).symm
    have hrel (x : Sph n) :
        ⟪x.1, e₁⟫_ℝ * ((1 / 2 : ℝ) * ⟪e₀, x.1⟫_ℝ + 1) =
          ⟪x.1, w⟫_ℝ + c * ((1 / 2 : ℝ) * ⟪e₀, x.1⟫_ℝ + 1) := by
      have hx := hwc x
      have hg₁ : ⟪gradient K.innerSupportFun x.1, e₁⟫_ℝ = ⟪x.1, e₁⟫_ℝ := by
        rw [hgrad_sphere x, inner_add_left]
        dsimp only [a]; rw [real_inner_smul_left, b.orthonormal.2 hi₀₁, mul_zero, zero_add]
      have hhx : K.innerSupportFun x.1 = (1 / 2 : ℝ) * ⟪e₀, x.1⟫_ℝ + 1 := by
        rw [hsupp_eq]; dsimp only [a]; rw [real_inner_smul_left, norm_eq_of_mem_sphere x]
      have hh_ne : K.innerSupportFun x.1 ≠ 0 :=
        (innerSupportFun_pos_of_zero_mem_interior h0 x).ne'
      rw [hg₁, real_inner_smul_left] at hx
      have hx' : ⟪x.1, e₁⟫_ℝ * K.innerSupportFun x.1 =
          ⟪x.1, w⟫_ℝ + c * K.innerSupportFun x.1 := by field_simp [hh_ne] at hx; linarith
      rwa [hhx] at hx'
    let u₀ : Sph n := ⟨e₀, mem_sphere_zero_iff_norm.mpr (b.orthonormal.1 i₀)⟩
    let u₁ : Sph n := ⟨e₁, mem_sphere_zero_iff_norm.mpr (b.orthonormal.1 i₁)⟩
    have he₀_norm : ⟪e₀, e₀⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i₀, one_pow]
    have he₁_norm : ⟪e₁, e₁⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i₁, one_pow]
    have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := b.orthonormal.2 hi₀₁
    have eq_u₀ := hrel u₀
    change ⟪e₀, e₁⟫_ℝ * ((1 / 2 : ℝ) * ⟪e₀, e₀⟫_ℝ + 1) =
      ⟪e₀, w⟫_ℝ + c * ((1 / 2 : ℝ) * ⟪e₀, e₀⟫_ℝ + 1) at eq_u₀
    rw [he₀₁, he₀_norm] at eq_u₀
    have eq_neg_u₀ := hrel (-u₀)
    change ⟪-e₀, e₁⟫_ℝ * ((1 / 2 : ℝ) * ⟪e₀, -e₀⟫_ℝ + 1) =
      ⟪-e₀, w⟫_ℝ + c * ((1 / 2 : ℝ) * ⟪e₀, -e₀⟫_ℝ + 1) at eq_neg_u₀
    rw [inner_neg_left, inner_neg_left, inner_neg_right, he₀₁, he₀_norm] at eq_neg_u₀
    have hc0 : c = 0 := by linarith
    have hw₀ : ⟪e₀, w⟫_ℝ = 0 := by linarith
    have eq_u₁ := hrel u₁
    change ⟪e₁, e₁⟫_ℝ * ((1 / 2 : ℝ) * ⟪e₀, e₁⟫_ℝ + 1) =
      ⟪e₁, w⟫_ℝ + c * ((1 / 2 : ℝ) * ⟪e₀, e₁⟫_ℝ + 1) at eq_u₁
    rw [he₁_norm, he₀₁, hc0] at eq_u₁
    have hw₁ : ⟪e₁, w⟫_ℝ = 1 := by linarith
    let s : ℝ := (Real.sqrt 2)⁻¹
    have hs_sq : s ^ 2 = 1 / 2 := by
      dsimp only [s]; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hu_plus_mem : s • (e₀ + e₁) ∈ Sph n := by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖s • (e₀ + e₁)‖ ^ 2 = 1 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_add_sq_real, b.orthonormal.1 i₀,
          b.orthonormal.1 i₁, he₀₁, hs_sq]; norm_num
      nlinarith [norm_nonneg (s • (e₀ + e₁))]
    have eq_plus := hrel ⟨s • (e₀ + e₁), hu_plus_mem⟩
    change ⟪s • (e₀ + e₁), e₁⟫_ℝ * ((1 / 2 : ℝ) * ⟪e₀, s • (e₀ + e₁)⟫_ℝ + 1) =
      ⟪s • (e₀ + e₁), w⟫_ℝ + c * ((1 / 2 : ℝ) * ⟪e₀, s • (e₀ + e₁)⟫_ℝ + 1) at eq_plus
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, inner_add_left,
      inner_add_right, inner_add_left, he₀₁, he₁_norm, he₀_norm, hw₀, hw₁, hc0] at eq_plus
    nlinarith [hs_sq]
  have hlt_magic := lt_of_le_of_ne (mul_integral_norm_sq_gradient_coneVolume_le hK hK3 h0) hne_magic
  exact ⟨K, hK, hK3, h0, hlt_magic, by linarith [affine_integrand_sub_eq hK, hlt_magic]⟩

end Witnesses

end Papers.arxiv_2304_12839
