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

public import Papers.arxiv_2304_12839.Ellipsoid

import PaperLib.Geometry.Convex.MixedVolume.AleksandrovFenchel
import PaperLib.Geometry.Convex.MixedVolume.MixedAreaMeasure
import PaperLib.Geometry.Riemannian.SphereMoments

/-!
# Projective Vector Fields, First-Variation Moments, and Lu--Wang Centro-Affine Orthogonality

Formalizes Remark 3.4 (`lines 250`--`259`) of M. N. Ivaki and E. Milman,
*Uniqueness of solutions to a class of isotropic curvature problems* (`arXiv:2304.12839`):

1. **Projective spherical vector fields**: for any linear endomorphism `M` on
   `EuclideanSpace ℝ (Fin (n + 1))`, defines `Papers.«arxiv-2304.12839».sphericalProjectiveVec M x`
   ($M x - \langle x, M x\rangle x \in x^\perp$) and
   `Papers.«arxiv-2304.12839».sphericalProjectiveField M x` in `TangentSpace (𝓡 n) x`, proves
   linearity and vanishing on `LinearMap.id`, and identifies `sphericalProjectiveField S x` with
   $\frac{1}{2}\bar{\nabla}(h_E^2)(x)$ for the centered ellipsoid
   `ellipsoidOfPosDef hS_sym hS_pos`.
2. **First-variation moment identity**: proves
   $(n + 1) \int_{\mathbb{S}^n} \langle Dh(x), M x\rangle \sigma_n(x)\, d\mu =
   \mathrm{tr}(M) \int_{\mathbb{S}^n} h(x) \sigma_n(x)\, d\mu$ for every `C²_+` convex body `K`
   with `0 ∈ interior K` via rank-one linear perturbations and Minkowski's first inequality
   (`ConvexBody.quermassintegralMixed_genMinkowski`).
3. **Lu--Wang centro-affine orthogonality identity & ellipsoid specialization**: proves
   $\int_{\mathbb{S}^n} \langle \bar{\nabla}\log(h^{n+2}/\mathcal{K}), \xi_M\rangle
   (h/\mathcal{K})\, d\mu = 0$ in intrinsic `TangentSpace`, extrinsic ambient, and matrix
   (`Matrix.toEuclideanLin`) formulations, deduces orthogonality against $\bar{\nabla}(h_E^2)$ for
   any centered ellipsoid $E$, and exhibits a concrete `[Nontrivial]` non-constant witness on a
   shifted Euclidean ball (`1 ≤ n`).

## Main declarations

- **Projective vector field on $\mathbb{S}^n$**:
  `Papers.«arxiv-2304.12839».sphericalProjectiveVec`,
  `Papers.«arxiv-2304.12839».sphericalProjectiveVec_def`,
  `Papers.«arxiv-2304.12839».coe_sphericalProjectiveVec`,
  `Papers.«arxiv-2304.12839».sphericalProjectiveField`,
  `Papers.«arxiv-2304.12839».sphericalProjectiveField_def`,
  `Papers.«arxiv-2304.12839».sphereTangentEquiv_sphericalProjectiveField`,
  `Papers.«arxiv-2304.12839».coe_sphereTangentEquiv_sphericalProjectiveField`,
  `Papers.«arxiv-2304.12839».sphericalProjectiveField_zero`,
  `Papers.«arxiv-2304.12839».sphericalProjectiveField_add`,
  `Papers.«arxiv-2304.12839».sphericalProjectiveField_smul`,
  `Papers.«arxiv-2304.12839».sphericalProjectiveField_id`,
  `Papers.«arxiv-2304.12839».sphericalProjectiveField_ellipsoidOfPosDef`,
  `Papers.«arxiv-2304.12839».exists_sphericalProjectiveField_ne_zero`.
- **First-variation moment identity**:
  `Papers.«arxiv-2304.12839».mul_integral_inner_gradient_principalRadiiSymm_eq`,
  `Papers.«arxiv-2304.12839».mul_integral_inner_gradient_toEuclideanLin_principalRadiiSymm_eq`.
- **Lu--Wang identity, ellipsoid specialization & witness**:
  `Papers.«arxiv-2304.12839».contMDiff_coneVolumeRatio`,
  `Papers.«arxiv-2304.12839».contMDiff_log_coneVolumeRatio`,
  `Papers.«arxiv-2304.12839».coneVolume_smul_mgradient_log_eq`,
  `Papers.«arxiv-2304.12839».integral_inner_mgradient_log_sphericalProjectiveField_eq_zero`,
  `Papers.«arxiv-2304.12839».integral_inner_mgradient_log_sub_smul_eq_zero`,
  `Papers.«arxiv-2304.12839».integral_inner_mgradient_log_toEuclideanLin_eq_zero`,
  `Papers.«arxiv-2304.12839».integral_inner_mgradient_log_ellipsoidOfPosDef_sq_eq_zero`,
  `Papers.«arxiv-2304.12839».exists_shifted_unitBall_luWang_witness`.

## Source correspondence

Corresponds to `main.tex` Remark 3.4 (`lines 250`--`259`):
- `line 257`: `sphericalProjectiveVec`, `sphericalProjectiveField`.
- `lines 252`--`256`: `mul_integral_inner_gradient_principalRadiiSymm_eq`,
  `integral_inner_mgradient_log_sphericalProjectiveField_eq_zero`,
  `integral_inner_mgradient_log_sub_smul_eq_zero`,
  `integral_inner_mgradient_log_toEuclideanLin_eq_zero`.
- `lines 258`--`259`: `sphericalProjectiveField_ellipsoidOfPosDef`,
  `integral_inner_mgradient_log_ellipsoidOfPosDef_sq_eq_zero`.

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

/-! ### Private linear-algebraic and spherical helpers -/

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

private lemma integrable_of_continuous_toSphere {n : ℕ} {f : Sph n → ℝ} (hf : Continuous f) :
    Integrable f (volume : Measure (Euc n)).toSphere :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hs_int, hs_eq⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have ha_int := hf a (Finset.mem_insert_self a s)
    simp_rw [Finset.sum_insert ha]
    exact ⟨ha_int.add hs_int, by rw [integral_add ha_int hs_int, hs_eq]⟩

private def rankOneLin {n : ℕ} (a b : Euc n) : Euc n →ₗ[ℝ] Euc n :=
  LinearMap.toSpanSingleton ℝ (Euc n) a ∘ₗ (innerSL ℝ b).toLinearMap

private lemma rankOneLin_apply {n : ℕ} (a b z : Euc n) :
    rankOneLin a b z = ⟪b, z⟫_ℝ • a := rfl

private lemma linearMap_eq_sum_rankOneLin {n : ℕ} (M : Euc n →ₗ[ℝ] Euc n) :
    M = ∑ j : Fin (n + 1),
      rankOneLin (M (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j))
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j) := by
  let e := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  refine LinearMap.ext fun z ↦ ?_
  rw [LinearMap.sum_apply]
  conv_lhs => rw [← e.sum_repr' z]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, rankOneLin_apply]

private lemma det_id_add_smul_rankOneLin {n : ℕ} (a b : Euc n) (t : ℝ) :
    LinearMap.det (LinearMap.id + t • rankOneLin b a) = 1 + t * ⟪a, b⟫_ℝ := by
  by_cases hb : b = 0
  · subst hb
    have h0 : rankOneLin (0 : Euc n) a = 0 := LinearMap.ext fun z ↦ by simp [rankOneLin_apply]
    simp [h0]
  · let R : Euc n →ₗ[ℝ] Euc n := LinearMap.id + t • rankOneLin b a
    let U : Submodule ℝ (Euc n) := ℝ ∙ b
    have hRb : R b = (1 + t * ⟪a, b⟫_ℝ) • b := by
      change b + t • (⟪a, b⟫_ℝ • b) = (1 + t * ⟪a, b⟫_ℝ) • b
      rw [smul_smul, add_smul, one_smul]
    have hU_inv : U ≤ U.comap R := fun u hu ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
      rw [Submodule.mem_comap, map_smul, hRb, smul_smul]
      exact Submodule.smul_mem U _ (Submodule.mem_span_singleton_self b)
    have hR_rest : R.restrict hU_inv = (1 + t * ⟪a, b⟫_ℝ) • LinearMap.id :=
      LinearMap.ext fun (x : U) ↦ Subtype.ext <| by
        obtain ⟨c, hcx⟩ := Submodule.mem_span_singleton.mp x.2
        change R x.1 = (1 + t * ⟪a, b⟫_ℝ) • x.1
        rw [← hcx, map_smul, hRb, smul_comm]
    have hR_quot : U.mapQ U R hU_inv = LinearMap.id := by
      refine Submodule.linearMap_qext U (LinearMap.ext fun w ↦ ?_)
      change U.mkQ (R w) = U.mkQ w
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      change (w + t • (⟪a, w⟫_ℝ • b)) - w ∈ U
      rw [add_sub_cancel_left, smul_smul]
      exact Submodule.smul_mem U _ (Submodule.mem_span_singleton_self b)
    change LinearMap.det R = 1 + t * ⟪a, b⟫_ℝ
    rw [LinearMap.det_eq_det_mul_det U R hU_inv, hR_rest, hR_quot, LinearMap.det_id, mul_one,
      LinearMap.det_smul, finrank_span_singleton hb, pow_one, LinearMap.det_id, mul_one]

private lemma contMDiff_height_sphere {n : ℕ} (a : Euc n) :
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (fun x : Sph n ↦ ⟪a, x.1⟫_ℝ) :=
  ((innerSL ℝ a).contDiff.contMDiff.comp contMDiff_coe_sphere).of_le le_top

private lemma sphereTangentEquiv_mgradient_height {n : ℕ} (a : Euc n) (x : Sph n) :
    (TauCeti.sphereTangentEquiv x
        (TauCeti.Manifold.mgradient (𝓡 n) (fun y : Sph n ↦ ⟪a, y.1⟫_ℝ) x) : Euc n) =
      a - ⟪x.1, a⟫_ℝ • x.1 := by
  have hgrad : HasGradientAt (fun z : Euc n ↦ ⟪a, z⟫_ℝ) a x.1 :=
    hasGradientAt_iff_hasFDerivAt.mpr (innerSL ℝ a).hasFDerivAt
  have hproj : (ℝ ∙ x.1)ᗮ.starProjection a = a - ⟪x.1, a⟫_ℝ • x.1 := by
    refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
    · rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow,
        mul_one, sub_self]
    · rw [sub_sub_cancel, Submodule.orthogonal_orthogonal]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x.1)
  change (TauCeti.sphereTangentEquiv x
    (TauCeti.Manifold.mgradient (𝓡 n) ((fun z : Euc n ↦ ⟪a, z⟫_ℝ) ∘ Subtype.val) x) : Euc n) = _
  rw [sphereTangentEquiv_mgradient_comp_coe hgrad.differentiableAt, hgrad.gradient,
    Submodule.coe_orthogonalProjectionOnto_apply, hproj]

end Helpers

/-! ### Section 1: Projective vector field $\xi_M(x) = M x - \langle x, M x\rangle x$ on $S^n$ -/

section ProjectiveField

variable {n : ℕ}

/-- The ambient tangential vector $\xi_M(x) = M x - \langle x, M x\rangle x \in (x^\perp)$ on
$\mathbb{S}^n$ associated with a linear endomorphism `M` on `EuclideanSpace ℝ (Fin (n + 1))`. -/
def sphericalProjectiveVec
    (M : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : (ℝ ∙ x.1)ᗮ :=
  ⟨M x.1 - ⟪x.1, M x.1⟫_ℝ • x.1, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow, mul_one, sub_self]⟩

/-- Ambient value characterization of `Papers.«arxiv-2304.12839».sphericalProjectiveVec`. -/
theorem sphericalProjectiveVec_def
    (M : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (sphericalProjectiveVec M x : EuclideanSpace ℝ (Fin (n + 1))) =
      M x.1 - ⟪x.1, M x.1⟫_ℝ • x.1 := by rfl

/-- Coercion of `sphericalProjectiveVec M x` to the ambient Euclidean space. -/
@[simp, grind =]
theorem coe_sphericalProjectiveVec
    (M : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (sphericalProjectiveVec M x : EuclideanSpace ℝ (Fin (n + 1))) =
      M x.1 - ⟪x.1, M x.1⟫_ℝ • x.1 := by rfl

/-- The intrinsic tangential vector field $\xi_M(x) \in T_x \mathbb{S}^n$ corresponding to
$M x - \langle x, M x\rangle x$ via `TauCeti.sphereTangentEquiv`. -/
def sphericalProjectiveField
    (M : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : TangentSpace (𝓡 n) x :=
  (TauCeti.sphereTangentEquiv x).symm (sphericalProjectiveVec M x)

/-- Definitional unfolding of `Papers.«arxiv-2304.12839».sphericalProjectiveField`. -/
theorem sphericalProjectiveField_def
    (M : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphericalProjectiveField M x =
      (TauCeti.sphereTangentEquiv x).symm (sphericalProjectiveVec M x) := by rfl

/-- Applying `TauCeti.sphereTangentEquiv x` to `sphericalProjectiveField M x` recovers
`sphericalProjectiveVec M x`. -/
@[simp, grind =]
theorem sphereTangentEquiv_sphericalProjectiveField
    (M : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    TauCeti.sphereTangentEquiv x (sphericalProjectiveField M x) = sphericalProjectiveVec M x := by
  rw [sphericalProjectiveField_def, LinearIsometryEquiv.apply_symm_apply]

/-- Ambient Euclidean coordinates of `sphericalProjectiveField M x` under
`TauCeti.sphereTangentEquiv x`. -/
@[grind =]
theorem coe_sphereTangentEquiv_sphericalProjectiveField
    (M : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (TauCeti.sphereTangentEquiv x (sphericalProjectiveField M x) :
        EuclideanSpace ℝ (Fin (n + 1))) =
      M x.1 - ⟪x.1, M x.1⟫_ℝ • x.1 := by
  rw [sphereTangentEquiv_sphericalProjectiveField, coe_sphericalProjectiveVec]

/-- The zero operator induces the zero projective vector field on $\mathbb{S}^n$. -/
@[simp, grind =]
theorem sphericalProjectiveField_zero
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphericalProjectiveField
        (0 : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) x = 0 := by
  apply (TauCeti.sphereTangentEquiv x).injective
  apply Subtype.ext
  simp

/-- Additivity of `sphericalProjectiveField` in the linear operator `M`. -/
@[simp, grind =]
theorem sphericalProjectiveField_add
    (M₁ M₂ : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphericalProjectiveField (M₁ + M₂) x =
      sphericalProjectiveField M₁ x + sphericalProjectiveField M₂ x := by
  apply (TauCeti.sphereTangentEquiv x).injective
  apply Subtype.ext
  simp only [map_add, Submodule.coe_add, coe_sphereTangentEquiv_sphericalProjectiveField,
    LinearMap.add_apply, inner_add_right, add_smul]
  abel

/-- Scalar homogeneity of `sphericalProjectiveField` in the linear operator `M`. -/
@[simp, grind =]
theorem sphericalProjectiveField_smul (c : ℝ)
    (M : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphericalProjectiveField (c • M) x = c • sphericalProjectiveField M x := by
  apply (TauCeti.sphereTangentEquiv x).injective
  apply Subtype.ext
  simp only [map_smul, Submodule.coe_smul, coe_sphereTangentEquiv_sphericalProjectiveField,
    LinearMap.smul_apply, real_inner_smul_right, smul_sub, smul_smul]

/-- The identity operator induces the zero projective vector field on $\mathbb{S}^n$. -/
@[simp, grind =]
theorem sphericalProjectiveField_id
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphericalProjectiveField
        (LinearMap.id : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) x =
      0 := by
  apply (TauCeti.sphereTangentEquiv x).injective
  apply Subtype.ext
  simp [norm_eq_of_mem_sphere x]

/-- For the centered ellipsoid associated with symmetric positive definite `S`,
$\xi_S(x) = \frac{1}{2}\bar{\nabla}(h_E^2)(x)$ at every $x \in \mathbb{S}^n$. -/
theorem sphericalProjectiveField_ellipsoidOfPosDef
    {S : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (hS_sym : S.IsSymmetric)
    (hS_pos : ∀ v : EuclideanSpace ℝ (Fin (n + 1)), v ≠ 0 → 0 < ⟪v, S v⟫_ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphericalProjectiveField S x =
      (1 / 2 : ℝ) • TauCeti.Manifold.mgradient (𝓡 n)
        (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
          (ellipsoidOfPosDef hS_sym hS_pos).innerSupportFun y.1 ^ 2) x := by
  apply (TauCeti.sphereTangentEquiv x).injective
  apply Subtype.ext
  rw [coe_sphereTangentEquiv_sphericalProjectiveField, map_smul, Submodule.coe_smul,
    sphereTangentEquiv_mgradient_innerSupportFun_sq_ellipsoidOfPosDef]

/-- For `1 ≤ n`, there exists a linear operator `M` and a point `x ∈ S^n` at which
`sphericalProjectiveField M x ≠ 0`. -/
theorem exists_sphericalProjectiveField_ne_zero (hn : 1 ≤ n) :
    ∃ (M : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
      (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      sphericalProjectiveField M x ≠ 0 := by
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let i₀ : Fin (n + 1) := ⟨0, by omega⟩
  let i₁ : Fin (n + 1) := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
  let M : Euc n →ₗ[ℝ] Euc n := rankOneLin (b i₁) (b i₀)
  let x : Sph n := ⟨b i₀, mem_sphere_zero_iff_norm.mpr (b.orthonormal.1 i₀)⟩
  refine ⟨M, x, fun h0 ↦ ?_⟩
  have hcoe : (TauCeti.sphereTangentEquiv x (sphericalProjectiveField M x) : Euc n) = 0 := by
    rw [h0, map_zero, Submodule.coe_zero]
  rw [coe_sphereTangentEquiv_sphericalProjectiveField] at hcoe
  change (rankOneLin (b i₁) (b i₀)) (b i₀) -
    ⟪b i₀, (rankOneLin (b i₁) (b i₀)) (b i₀)⟫_ℝ • b i₀ = 0 at hcoe
  rw [rankOneLin_apply, real_inner_self_eq_norm_sq, b.orthonormal.1 i₀, one_pow, one_smul,
    b.orthonormal.2 hi₀₁, zero_smul, sub_zero] at hcoe
  exact b.toBasis.ne_zero i₁ hcoe

end ProjectiveField

/-! ### Section 2: First-variation moment identity on $\mathbb{S}^n$ -/

section FirstVariationMoment

variable {n : ℕ}

private lemma mul_integral_inner_gradient_rankOneLin_eq (hn : 1 ≤ n)
    {K : ConvexBody (Euc n)} (hK : K.IsC2Plus) (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n)))
    (a b : Euc n) :
    ((n + 1 : ℕ) : ℝ) *
        ∫ u : Sph n, ⟪gradient K.innerSupportFun u.1, rankOneLin a b u.1⟫_ℝ *
          principalRadiiSymm n K u ∂(volume : Measure (Euc n)).toSphere =
      ⟪a, b⟫_ℝ *
        ∫ u : Sph n, K.innerSupportFun u.1 * principalRadiiSymm n K u
          ∂(volume : Measure (Euc n)).toSphere := by
  let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  have hK2 := (isC2Plus_iff.mp hK).1
  have hh_hom : ∀ z (c : ℝ), 0 ≤ c → K.innerSupportFun (c • z) = c * K.innerSupportFun z :=
    fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc
  let N : Euc n →ₗ[ℝ] Euc n := rankOneLin b a
  let M : Euc n →ₗ[ℝ] Euc n := rankOneLin a b
  let T (t : ℝ) : Euc n →ₗ[ℝ] Euc n := LinearMap.id + t • N
  let L (t : ℝ) : ConvexBody (Euc n) := K.map (T t).toContinuousLinearMap
  have hL_supp (t : ℝ) (u : Euc n) :
      (L t).innerSupportFun u = K.innerSupportFun (u + t • M u) := by
    have hadj (x : Euc n) : ⟪T t x, u⟫_ℝ = ⟪x, u + t • M u⟫_ℝ := by
      change ⟪x + t • (⟪a, x⟫_ℝ • b), u⟫_ℝ = ⟪x, u + t • (⟪b, u⟫_ℝ • a)⟫_ℝ
      rw [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right, real_inner_comm a x]
      ring
    rw [innerSupportFun_def, innerSupportFun_def, coe_map]; congr 1; ext r
    simp only [Set.mem_image]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hr⟩ ↦ ⟨x, hx, by rwa [← hadj]⟩,
      fun ⟨x, hx, hr⟩ ↦ ⟨T t x, ⟨x, hx, rfl⟩, by rwa [hadj]⟩⟩
  have harea_eq (f : Sph n → ℝ) :
      ∫ u : Sph n, f u ∂areaMeasure n K =
        ∫ u : Sph n, f u * principalRadiiSymm n K u ∂σ := by
    rw [areaMeasure_def]
    have hC : (fun i : Fin (n + 1 - 1) ↦ if i.1 < n then K else unitBall (n + 1)) =
        fun _ ↦ K := funext fun i ↦ by simp [show i.1 < n by have := i.2; omega]
    rw [hC, integral_mixedAreaMeasure_eq_integral_of_isC2Plus (Nat.le_add_left 1 n) (fun _ ↦ hK)]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    rw [LinearMap.mixedDiscriminant_const, ← principalRadiiSymm_top]
  let I_fn (t : ℝ) : ℝ :=
    ∫ u : Sph n, K.innerSupportFun (u.1 + t • M u.1) * principalRadiiSymm n K u ∂σ
  have hW_eq (t : ℝ) :
      mixedQuermassintegral 0 K (L t) = (((n + 1 : ℕ) : ℝ))⁻¹ * I_fn t := by
    have hmq := mixedQuermassintegral_eq_inv_mul_integral_areaMeasure
      (n := n + 1) (i := n + 1) (by omega) le_rfl K (L t)
    simp only [Nat.sub_self, Nat.add_sub_cancel] at hmq
    rw [hmq, harea_eq]; congr 1
    exact integral_congr_ae (.of_forall fun u ↦ by dsimp only; rw [hL_supp])
  let V₀ : ℝ := quermassintegralMixed 0 K
  have hV₀_pos : 0 < V₀ := quermassintegralMixed_pos_of_nonempty_interior 0 ⟨0, h0⟩
  have hV₀_eq : V₀ = (((n + 1 : ℕ) : ℝ))⁻¹ * I_fn 0 := by
    have hL0 : L 0 = K := by
      apply SetLike.coe_injective; simp [L, T, coe_map]
    have h0_eq := hW_eq 0
    rwa [hL0, mixedQuermassintegral_self] at h0_eq
  let δ : ℝ := (2 * (‖a‖ * ‖b‖ + 1))⁻¹
  have hδ_pos : 0 < δ := by positivity
  have ht_bound {t : ℝ} (ht : t ∈ Metric.ball (0 : ℝ) δ) : |t| * (‖a‖ * ‖b‖) < 1 / 2 := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    have h1 : |t| * (‖a‖ * ‖b‖ + 1) < δ * (‖a‖ * ‖b‖ + 1) :=
      mul_lt_mul_of_pos_right ht (by positivity)
    have h2 : δ * (‖a‖ * ‖b‖ + 1) = 1 / 2 := by
      dsimp only [δ]; field_simp [show (‖a‖ * ‖b‖ + 1 : ℝ) ≠ 0 by positivity]
    nlinarith [abs_nonneg t]
  have hL_vol {t : ℝ} (ht : t ∈ Metric.ball (0 : ℝ) δ) :
      quermassintegralMixed 0 (L t) = (1 + t * ⟪a, b⟫_ℝ) * V₀ := by
    have hab : |t * ⟪a, b⟫_ℝ| ≤ |t| * (‖a‖ * ‖b‖) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm a b) (abs_nonneg t)
    have hdet_pos : 0 < 1 + t * ⟪a, b⟫_ℝ := by linarith [neg_abs_le (t * ⟪a, b⟫_ℝ), ht_bound ht]
    have himg : ((L t : ConvexBody (Euc n)) : Set (Euc n)) = T t '' (K : Set (Euc n)) := by
      rw [coe_map]; rfl
    rw [quermassintegralMixed_zero (Nat.le_add_left 1 n), himg, Measure.real,
      Measure.addHaar_image_linearMap volume (T t) (K : Set (Euc n)), ENNReal.toReal_mul,
      det_id_add_smul_rankOneLin a b t, abs_of_pos hdet_pos, ENNReal.toReal_ofReal hdet_pos.le,
      ← Measure.real, ← quermassintegralMixed_zero (Nat.le_add_left 1 n)]
  have huz_ne {t : ℝ} (ht : t ∈ Metric.ball (0 : ℝ) δ) (u : Sph n) : u.1 + t • M u.1 ≠ 0 := by
    intro hzero
    have hnorm1 : ‖u.1‖ = ‖-(t • M u.1)‖ := congrArg norm (eq_neg_of_add_eq_zero_left hzero)
    rw [norm_eq_of_mem_sphere u, norm_neg, norm_smul, Real.norm_eq_abs] at hnorm1
    have hMu : ‖M u.1‖ ≤ ‖a‖ * ‖b‖ := by
      dsimp only [M, rankOneLin_apply]
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm b u.1).trans
        (by rw [norm_eq_of_mem_sphere u, mul_one])) (norm_nonneg a)
    nlinarith [abs_nonneg t, ht_bound ht]
  have hgrad_cont : Continuous (fun u : Sph n ↦ ‖gradient K.innerSupportFun u.1‖) := by
    have hg_c1 : ContDiffOn ℝ 1 (gradient K.innerSupportFun) ({0}ᶜ : Set (Euc n)) :=
      (InnerProductSpace.toDual ℝ (Euc n)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
        (fun _ hz ↦ ((hK2.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hz)).fderiv_right
          (m := 1) le_rfl).contDiffWithinAt)
    exact continuous_norm.comp
      (hg_c1.continuousOn.comp_continuous continuous_subtype_val sphere_val_ne_zero)
  have : Nonempty (Sph n) := ⟨⟨EuclideanSpace.basisFun (Fin (n + 1)) ℝ 0,
    mem_sphere_zero_iff_norm.mpr ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).orthonormal.1 0)⟩⟩
  obtain ⟨u_g, -, hu_g⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hgrad_cont.continuousOn
  obtain ⟨u_σ, -, hu_σ⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (continuous_principalRadiiSymm hK n).continuousOn
  let C_g : ℝ := ‖gradient K.innerSupportFun u_g.1‖
  let C_σ : ℝ := principalRadiiSymm n K u_σ
  have hCg_nonneg : 0 ≤ C_g := norm_nonneg _
  have hgrad_le {z : Euc n} (hz : z ≠ 0) : ‖gradient K.innerSupportFun z‖ ≤ C_g := by
    have hhom : gradient K.innerSupportFun z = gradient K.innerSupportFun (unitDir hz).1 := by
      conv_lhs => rw [← norm_smul_unitDir hz]
      exact gradient_smul_of_pos hK2 hh_hom (sphere_val_ne_zero (unitDir hz)) (norm_pos_iff.mpr hz)
    rw [hhom]; exact hu_g (mem_univ (unitDir hz))
  let F (t : ℝ) (u : Sph n) : ℝ :=
    K.innerSupportFun (u.1 + t • M u.1) * principalRadiiSymm n K u
  let F' (t : ℝ) (u : Sph n) : ℝ :=
    ⟪gradient K.innerSupportFun (u.1 + t • M u.1), M u.1⟫_ℝ * principalRadiiSymm n K u
  have hF_cont {t : ℝ} (ht : t ∈ Metric.ball (0 : ℝ) δ) : Continuous (F t) := by
    have hφ_cont : Continuous (fun u : Sph n ↦ u.1 + t • M u.1) :=
      continuous_subtype_val.add
        ((M.toContinuousLinearMap.continuous.comp continuous_subtype_val).const_smul t)
    exact (hK2.continuousOn.comp_continuous hφ_cont (fun u ↦ huz_ne ht u)).mul
      (continuous_principalRadiiSymm hK n)
  have hF'0_cont : Continuous (F' 0) := by
    have hg_c1 : ContDiffOn ℝ 1 (gradient K.innerSupportFun) ({0}ᶜ : Set (Euc n)) :=
      (InnerProductSpace.toDual ℝ (Euc n)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
        (fun _ hz ↦ ((hK2.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hz)).fderiv_right
          (m := 1) le_rfl).contDiffWithinAt)
    have h0_eq : F' 0 = fun u : Sph n ↦
        ⟪gradient K.innerSupportFun u.1, M u.1⟫_ℝ * principalRadiiSymm n K u :=
      funext fun u ↦ by simp [F']
    rw [h0_eq]
    exact ((hg_c1.continuousOn.comp_continuous continuous_subtype_val sphere_val_ne_zero).inner
      (M.toContinuousLinearMap.continuous.comp continuous_subtype_val)).mul
      (continuous_principalRadiiSymm hK n)
  let B : ℝ := (C_g * (‖a‖ * ‖b‖)) * C_σ
  have hI_deriv : HasDerivAt I_fn (∫ u : Sph n, F' 0 u ∂σ) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds 0 hδ_pos)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ_pos)
        fun t ht ↦ (hF_cont ht).aestronglyMeasurable)
      (integrable_of_continuous_toSphere (hF_cont (Metric.mem_ball_self hδ_pos)))
      hF'0_cont.aestronglyMeasurable
      (.of_forall fun u t ht ↦ ?_)
      (integrable_const B)
      (.of_forall fun u t ht ↦ ?_)).2
    · have hσ_pos := (principalRadiiSymm_pos hK le_rfl u).le
      have hσ_le : principalRadiiSymm n K u ≤ C_σ := hu_σ (mem_univ u)
      have hMu : ‖M u.1‖ ≤ ‖a‖ * ‖b‖ := by
        dsimp only [M, rankOneLin_apply]
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm b u.1).trans
          (by rw [norm_eq_of_mem_sphere u, mul_one])) (norm_nonneg a)
      dsimp only [F', B]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hσ_pos]
      refine mul_le_mul ((abs_real_inner_le_norm _ _).trans ?_) hσ_le hσ_pos
        (mul_nonneg hCg_nonneg (by positivity))
      exact mul_le_mul (hgrad_le (huz_ne ht u)) hMu (norm_nonneg _) hCg_nonneg
    · have hdiff : DifferentiableAt ℝ K.innerSupportFun (u.1 + t • M u.1) :=
        (hK2.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds
          (huz_ne ht u))).differentiableAt (by norm_num)
      have hlin : HasDerivAt (fun s : ℝ ↦ u.1 + s • M u.1) (M u.1) t := by
        simpa using (hasDerivAt_id t).smul_const (M u.1) |>.const_add u.1
      have hcomp := hdiff.hasGradientAt.hasFDerivAt.comp_hasDerivAt t hlin
      rw [InnerProductSpace.toDual_apply_apply] at hcomp
      simpa [F, F'] using hcomp.mul_const (principalRadiiSymm n K u)
  let W_fn (t : ℝ) : ℝ := (((n + 1 : ℕ) : ℝ))⁻¹ * I_fn t
  let J : ℝ :=
    ∫ u : Sph n, ⟪gradient K.innerSupportFun u.1, M u.1⟫_ℝ * principalRadiiSymm n K u ∂σ
  have hF'0_eq : (∫ u : Sph n, F' 0 u ∂σ) = J :=
    integral_congr_ae (.of_forall fun u ↦ by simp [F'])
  have hW_deriv : HasDerivAt W_fn ((((n + 1 : ℕ) : ℝ))⁻¹ * J) 0 := by
    rw [← hF'0_eq]; exact hI_deriv.const_mul (((n + 1 : ℕ) : ℝ))⁻¹
  let Φ (t : ℝ) : ℝ := W_fn t ^ (n + 1) - (1 + t * ⟪a, b⟫_ℝ) * V₀ ^ (n + 1)
  have hΦ0 : Φ 0 = 0 := by
    dsimp only [Φ, W_fn]; rw [← hV₀_eq]; ring
  have hΦ_min : IsLocalMin Φ 0 := by
    filter_upwards [Metric.ball_mem_nhds 0 hδ_pos] with t ht
    rw [hΦ0]
    have hgen := quermassintegralMixed_genMinkowski (n := n + 1) (i := n + 1)
      (by omega) le_rfl K (L t)
    simp only [Nat.sub_self, Nat.add_sub_cancel] at hgen
    rw [hW_eq t, hL_vol ht] at hgen
    change V₀ ^ n * ((1 + t * ⟪a, b⟫_ℝ) * V₀) ≤ W_fn t ^ (n + 1) at hgen
    have hpow_eq : V₀ ^ n * ((1 + t * ⟪a, b⟫_ℝ) * V₀) = (1 + t * ⟪a, b⟫_ℝ) * V₀ ^ (n + 1) := by
      ring
    rw [hpow_eq] at hgen
    change 0 ≤ W_fn t ^ (n + 1) - (1 + t * ⟪a, b⟫_ℝ) * V₀ ^ (n + 1)
    linarith
  have hΦ_deriv : HasDerivAt Φ (V₀ ^ n * (J - ⟪a, b⟫_ℝ * V₀)) 0 := by
    have h1 := hW_deriv.pow (n + 1)
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 + t * ⟪a, b⟫_ℝ) * V₀ ^ (n + 1))
        (⟪a, b⟫_ℝ * V₀ ^ (n + 1)) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const ⟪a, b⟫_ℝ).const_add 1).mul_const
        (V₀ ^ (n + 1))
    refine (h1.sub h2).congr_deriv ?_
    have hW0 : W_fn 0 = V₀ := hV₀_eq.symm
    rw [hW0, show n + 1 - 1 = n by omega]
    have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hn_ne]; ring
  have hderiv_zero : V₀ ^ n * (J - ⟪a, b⟫_ℝ * V₀) = 0 :=
    hΦ_deriv.deriv.symm.trans hΦ_min.deriv_eq_zero
  have hJ_eq : J = ⟪a, b⟫_ℝ * V₀ :=
    sub_eq_zero.mp ((mul_eq_zero.mp hderiv_zero).resolve_left (pow_ne_zero n hV₀_pos.ne'))
  have hI0_eq : I_fn 0 =
      ∫ u : Sph n, K.innerSupportFun u.1 * principalRadiiSymm n K u ∂σ :=
    integral_congr_ae (.of_forall fun u ↦ by simp)
  change ((n + 1 : ℕ) : ℝ) * J = ⟪a, b⟫_ℝ *
    ∫ u : Sph n, K.innerSupportFun u.1 * principalRadiiSymm n K u ∂σ
  rw [hJ_eq, hV₀_eq, hI0_eq]
  have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hn_ne]

/-- **First-variation moment identity**: for any `C²_+` convex body `K` in
$\mathbb{R}^{n+1}$ with `0 ∈ interior K` and any linear endomorphism `M`,
$(n + 1) \int_{\mathbb{S}^n} \langle Dh(x), M x\rangle \sigma_n(x)\, d\mu =
\mathrm{tr}(M) \int_{\mathbb{S}^n} h(x) \sigma_n(x)\, d\mu$. -/
theorem mul_integral_inner_gradient_principalRadiiSymm_eq
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (M : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    ((n + 1 : ℕ) : ℝ) *
        ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          ⟪gradient K.innerSupportFun x.1, M x.1⟫_ℝ * principalRadiiSymm n K x
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1))) M *
        ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          K.innerSupportFun x.1 * principalRadiiSymm n K x
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  let e := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hK2 := (isC2Plus_iff.mp hK).1
    have htr : LinearMap.trace ℝ (Euc 0) M = ⟪e 0, M (e 0)⟫_ℝ := by
      rw [LinearMap.trace_eq_sum_inner M e, Fin.sum_univ_one]
    have hMx (x : Sph 0) : M x.1 = ⟪e 0, M (e 0)⟫_ℝ • x.1 := by
      have hx_eq : x.1 = ⟪e 0, x.1⟫_ℝ • e 0 := by
        conv_lhs => rw [← e.sum_repr' x.1]
        rw [Fin.sum_univ_one]
      have hMx1 : M x.1 = ⟪e 0, x.1⟫_ℝ • M (e 0) := by conv_lhs => rw [hx_eq, map_smul]
      have hMe0 : M (e 0) = ⟪e 0, M (e 0)⟫_ℝ • e 0 := by
        conv_lhs => rw [← e.sum_repr' (M (e 0))]
        rw [Fin.sum_univ_one]
      calc M x.1 = ⟪e 0, x.1⟫_ℝ • (⟪e 0, M (e 0)⟫_ℝ • e 0) := by rw [hMx1, ← hMe0]
        _ = ⟪e 0, M (e 0)⟫_ℝ • (⟪e 0, x.1⟫_ℝ • e 0) := smul_comm _ _ _
        _ = ⟪e 0, M (e 0)⟫_ℝ • x.1 := by rw [← hx_eq]
    have hint_eq :
        (∫ x : Sph 0, ⟪gradient K.innerSupportFun x.1, M x.1⟫_ℝ * principalRadiiSymm 0 K x ∂σ) =
          ⟪e 0, M (e 0)⟫_ℝ * ∫ x : Sph 0, K.innerSupportFun x.1 * principalRadiiSymm 0 K x ∂σ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [hMx x, real_inner_smul_right,
        inner_gradient_self_eq hK2 (fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc)
          (sphere_val_ne_zero x), mul_assoc]
    rw [htr, hint_eq]; ring
  · have hK2 := (isC2Plus_iff.mp hK).1
    have hg_cont : Continuous (fun x : Sph n ↦ gradient K.innerSupportFun x.1) := by
      have hg_c1 : ContDiffOn ℝ 1 (gradient K.innerSupportFun) ({0}ᶜ : Set (Euc n)) :=
        (InnerProductSpace.toDual ℝ (Euc n)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
          (fun _ hz ↦ ((hK2.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hz)).fderiv_right
            (m := 1) le_rfl).contDiffWithinAt)
      exact hg_c1.continuousOn.comp_continuous continuous_subtype_val sphere_val_ne_zero
    have hint (j : Fin (n + 1)) : Integrable (fun x : Sph n ↦
        ⟪gradient K.innerSupportFun x.1, rankOneLin (M (e j)) (e j) x.1⟫_ℝ *
          principalRadiiSymm n K x) σ :=
      integrable_of_continuous_toSphere ((hg_cont.inner
        ((rankOneLin (M (e j)) (e j)).toContinuousLinearMap.continuous.comp
          continuous_subtype_val)).mul (continuous_principalRadiiSymm hK n))
    have hsum_fn : (fun x : Sph n ↦ ⟪gradient K.innerSupportFun x.1, M x.1⟫_ℝ *
          principalRadiiSymm n K x) =
        fun x : Sph n ↦ ∑ j : Fin (n + 1),
          ⟪gradient K.innerSupportFun x.1, rankOneLin (M (e j)) (e j) x.1⟫_ℝ *
            principalRadiiSymm n K x := funext fun x ↦ by
      conv_lhs => rw [linearMap_eq_sum_rankOneLin M]
      rw [LinearMap.sum_apply, inner_sum, Finset.sum_mul]
    rw [hsum_fn, (integral_finset_sum_real σ Finset.univ (fun j _ ↦ hint j)).2, Finset.mul_sum,
      LinearMap.trace_eq_sum_inner M e, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_integral_inner_gradient_rankOneLin_eq hn hK h0 (M (e j)) (e j), real_inner_comm]

/-- Matrix formulation of `mul_integral_inner_gradient_principalRadiiSymm_eq` for any
`(n + 1) × (n + 1)` real matrix `A` via `Matrix.toEuclideanLin`. -/
theorem mul_integral_inner_gradient_toEuclideanLin_principalRadiiSymm_eq
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    ((n + 1 : ℕ) : ℝ) *
        ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          ⟪gradient K.innerSupportFun x.1, A.toEuclideanLin x.1⟫_ℝ * principalRadiiSymm n K x
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere =
      A.trace *
        ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          K.innerSupportFun x.1 * principalRadiiSymm n K x
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  have htr : LinearMap.trace ℝ (Euc n) A.toEuclideanLin = A.trace := by
    let e := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
    rw [LinearMap.trace_eq_sum_inner A.toEuclideanLin e, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, map_one, one_mul]
    change (A *ᵥ Pi.single i 1) i = A i i
    rw [Matrix.mulVec_single_one]; rfl
  rw [mul_integral_inner_gradient_principalRadiiSymm_eq hK h0 A.toEuclideanLin, htr]

end FirstVariationMoment

/-! ### Section 3: Lu--Wang centro-affine orthogonality identity & ellipsoid specialization -/

section LuWangOrthogonality

variable {n : ℕ}

/-- For a `C²_+` convex body `K` in $\mathbb{R}^{n+1}$ whose support function is `C³` on
$\mathbb{R}^{n+1} \setminus \{0\}$, the centro-affine cone-volume ratio $h^{n+2} / \mathcal{K}$ is
`C¹` on $\mathbb{S}^n$. -/
theorem contMDiff_coneVolumeRatio
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    ContMDiff (𝓡 n) 𝓘(ℝ) 1
      (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
        K.innerSupportFun y.1 ^ (n + 2) / K.gaussCurvature y) := by
  have hnum : ContMDiff (𝓡 n) 𝓘(ℝ) 1 (fun y : Sph n ↦ K.innerSupportFun y.1 ^ (n + 2)) :=
    (contDiff_id.pow (n + 2)).contMDiff.comp
      ((contMDiff_innerSupportFun_sphere hK).of_le one_le_two)
  have heq : (fun y : Sph n ↦ K.innerSupportFun y.1 ^ (n + 2) / K.gaussCurvature y) =
      fun y : Sph n ↦ K.innerSupportFun y.1 ^ (n + 2) * principalRadiiSymm n K y :=
    funext fun y ↦ by rw [div_eq_mul_inv, inv_gaussCurvature_eq_principalRadiiSymm_top]
  rw [heq]
  exact hnum.mul (contMDiff_principalRadiiSymm hK3 n)

/-- For a `C²_+` convex body `K` in $\mathbb{R}^{n+1}$ with `C³` support function on
$\mathbb{R}^{n+1} \setminus \{0\}$ and `0 ∈ interior K`, $\log(h^{n+2} / \mathcal{K})$ is `C¹` on
$\mathbb{S}^n$. -/
theorem contMDiff_log_coneVolumeRatio
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    ContMDiff (𝓡 n) 𝓘(ℝ) 1
      (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
        Real.log (K.innerSupportFun y.1 ^ (n + 2) / K.gaussCurvature y)) := fun x ↦
  (Real.contDiffAt_log.mpr (div_pos
    (pow_pos (innerSupportFun_pos_of_zero_mem_interior h0 x) (n + 2))
    (hK.gaussCurvature_pos x)).ne').contMDiffAt.comp x ((contMDiff_coneVolumeRatio hK hK3) x)

/-- **Cone-volume logarithmic spherical gradient identity**: for any `C²_+` convex body `K` in
$\mathbb{R}^{n+1}$ with `C³` support function on $\mathbb{R}^{n+1} \setminus \{0\}$ and
`0 ∈ interior K`,
$(h(x) / \mathcal{K}(x))\, \bar{\nabla}\log(h^{n+2} / \mathcal{K})(x) =
\bar{\nabla}(h \sigma_n)(x) + (n + 1) \sigma_n(x)\, \bar{\nabla} h(x)$ at every
$x \in \mathbb{S}^n$. -/
theorem coneVolume_smul_mgradient_log_eq
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (K.innerSupportFun x.1 / K.gaussCurvature x) •
        TauCeti.Manifold.mgradient (𝓡 n)
          (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
            Real.log (K.innerSupportFun y.1 ^ (n + 2) / K.gaussCurvature y)) x =
      TauCeti.Manifold.mgradient (𝓡 n)
          (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
            K.innerSupportFun y.1 * principalRadiiSymm n K y) x +
        (((n + 1 : ℕ) : ℝ) * principalRadiiSymm n K x) •
          TauCeti.Manifold.mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x := by
  let h : Sph n → ℝ := K.innerSupportFun ∘ Subtype.val
  let σ_n : Sph n → ℝ := principalRadiiSymm n K
  have hh_pos : 0 < h x := innerSupportFun_pos_of_zero_mem_interior h0 x
  have hσ_pos : 0 < σ_n x := principalRadiiSymm_pos hK le_rfl x
  have hh_mdiff : MDifferentiable (𝓡 n) 𝓘(ℝ) h :=
    ((contMDiff_innerSupportFun_sphere hK).of_le one_le_two).mdifferentiable one_ne_zero
  have hσ_mdiff : MDifferentiable (𝓡 n) 𝓘(ℝ) σ_n :=
    (contMDiff_principalRadiiSymm hK3 n).mdifferentiable one_ne_zero
  let P : Sph n → ℝ := fun y ↦ h y ^ (n + 1)
  have hP_mdiff : MDifferentiable (𝓡 n) 𝓘(ℝ) P :=
    (((contDiff_id.pow (n + 1)).contMDiff.comp
      ((contMDiff_innerSupportFun_sphere hK).of_le one_le_two)).mdifferentiable one_ne_zero)
  have hP_grad : TauCeti.Manifold.mgradient (𝓡 n) P x =
      (((n + 1 : ℕ) : ℝ) * h x ^ n) • TauCeti.Manifold.mgradient (𝓡 n) h x :=
    TauCeti.Manifold.mgradient_comp_hasDerivAt (f := h) (hasDerivAt_pow (n + 1) (h x)) (hh_mdiff x)
  let Q : Sph n → ℝ := fun y ↦ h y * σ_n y
  have hQ_mdiff : MDifferentiable (𝓡 n) 𝓘(ℝ) Q := hh_mdiff.mul hσ_mdiff
  have hlog_eq :
      (fun y : Sph n ↦ Real.log (K.innerSupportFun y.1 ^ (n + 2) / K.gaussCurvature y)) =
        fun y : Sph n ↦ Real.log ((P * Q) y) := funext fun y ↦ congrArg Real.log <| by
    change h y ^ (n + 2) / K.gaussCurvature y = h y ^ (n + 1) * (h y * σ_n y)
    rw [div_eq_mul_inv, inv_gaussCurvature_eq_principalRadiiSymm_top]; ring
  have hdiv_eq : K.innerSupportFun x.1 / K.gaussCurvature x = h x * σ_n x := by
    change h x / K.gaussCurvature x = h x * σ_n x
    rw [div_eq_mul_inv, inv_gaussCurvature_eq_principalRadiiSymm_top]
  have hmul_grad := congrFun (TauCeti.Manifold.mgradient_mul hP_mdiff hQ_mdiff) x
  rw [hlog_eq, hdiv_eq, TauCeti.Manifold.mgradient_log ((hP_mdiff.mul hQ_mdiff) x), hmul_grad,
    hP_grad]
  dsimp only [Pi.mul_apply, P, Q]
  rw [smul_smul, smul_add, smul_smul, smul_smul, smul_smul]
  have hc1 : h x * σ_n x * (h x ^ (n + 1) * (h x * σ_n x))⁻¹ * h x ^ (n + 1) = 1 := by
    field_simp [hh_pos.ne', hσ_pos.ne']
  have hc2 : h x * σ_n x * (h x ^ (n + 1) * (h x * σ_n x))⁻¹ * (h x * σ_n x) *
      (((n + 1 : ℕ) : ℝ) * h x ^ n) = ((n + 1 : ℕ) : ℝ) * σ_n x := by
    field_simp [hh_pos.ne', hσ_pos.ne']; ring
  rw [hc1, hc2, one_smul]
  rfl

private lemma sphericalProjectiveField_rankOneLin_eq (a b : Euc n) (x : Sph n) :
    sphericalProjectiveField (rankOneLin a b) x =
      ⟪b, x.1⟫_ℝ • TauCeti.Manifold.mgradient (𝓡 n) (fun y : Sph n ↦ ⟪a, y.1⟫_ℝ) x := by
  apply (TauCeti.sphereTangentEquiv x).injective
  apply Subtype.ext
  rw [coe_sphereTangentEquiv_sphericalProjectiveField, map_smul, Submodule.coe_smul,
    sphereTangentEquiv_mgradient_height, rankOneLin_apply, real_inner_smul_right, smul_sub,
    smul_smul]

private lemma integral_inner_mgradient_log_rankOneLin_eq_zero
    {K : ConvexBody (Euc n)} (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (Euc n)))
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (a b : Euc n) :
    ∫ x : Sph n,
        ⟪TauCeti.Manifold.mgradient (𝓡 n)
            (fun y : Sph n ↦ Real.log (K.innerSupportFun y.1 ^ (n + 2) / K.gaussCurvature y)) x,
          sphericalProjectiveField (rankOneLin a b) x⟫_ℝ *
          (K.innerSupportFun x.1 / K.gaussCurvature x)
        ∂(volume : Measure (Euc n)).toSphere = 0 := by
  let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  let h : Sph n → ℝ := K.innerSupportFun ∘ Subtype.val
  let σ_n : Sph n → ℝ := principalRadiiSymm n K
  let Q : Sph n → ℝ := fun y ↦ K.innerSupportFun y.1 * principalRadiiSymm n K y
  let ℓ_a : Sph n → ℝ := fun y ↦ ⟪a, y.1⟫_ℝ
  let ℓ_b : Sph n → ℝ := fun y ↦ ⟪b, y.1⟫_ℝ
  let M : Euc n →ₗ[ℝ] Euc n := rankOneLin a b
  have hh_c1 : ContMDiff (𝓡 n) 𝓘(ℝ) 1 h := (contMDiff_innerSupportFun_sphere hK).of_le one_le_two
  have hQ_c1 : ContMDiff (𝓡 n) 𝓘(ℝ) 1 Q := hh_c1.mul (contMDiff_principalRadiiSymm hK3 n)
  have hℓa_c2 : ContMDiff (𝓡 n) 𝓘(ℝ) 2 ℓ_a := (contMDiff_height_sphere a).of_le (by simp)
  have hℓb_c1 : ContMDiff (𝓡 n) 𝓘(ℝ) 1 ℓ_b := (contMDiff_height_sphere b).of_le (by simp)
  have hQℓb_c1 : ContMDiff (𝓡 n) 𝓘(ℝ) 1 (Q * ℓ_b) := hQ_c1.mul hℓb_c1
  have hprod_grad (x : Sph n) :
      ⟪TauCeti.Manifold.mgradient (𝓡 n) Q x, ℓ_b x • TauCeti.Manifold.mgradient (𝓡 n) ℓ_a x⟫_ℝ =
        ⟪TauCeti.Manifold.mgradient (𝓡 n) (Q * ℓ_b) x,
            TauCeti.Manifold.mgradient (𝓡 n) ℓ_a x⟫_ℝ -
          Q x * (⟪a, b⟫_ℝ - ℓ_a x * ℓ_b x) := by
    have hm := congrFun (TauCeti.Manifold.mgradient_mul
      (hQ_c1.mdifferentiable one_ne_zero) (hℓb_c1.mdifferentiable one_ne_zero)) x
    have hin_ba : ⟪TauCeti.Manifold.mgradient (𝓡 n) ℓ_b x,
        TauCeti.Manifold.mgradient (𝓡 n) ℓ_a x⟫_ℝ = ⟪a, b⟫_ℝ - ℓ_a x * ℓ_b x := by
      rw [PaperLib.Geometry.Riemannian.inner_mgradient_inner_coe_sphere b a x,
        real_inner_comm b a]
      dsimp only [ℓ_a, ℓ_b]; ring
    rw [hm, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      hin_ba]
    ring
  have hterm1_pt (x : Sph n) :
      ⟪TauCeti.Manifold.mgradient (𝓡 n) h x, sphericalProjectiveField M x⟫_ℝ =
        ⟪gradient K.innerSupportFun x.1, M x.1⟫_ℝ - h x * (ℓ_a x * ℓ_b x) := by
    rw [← (TauCeti.sphereTangentEquiv x).inner_map_map, Submodule.coe_inner,
      coe_sphereTangentEquiv_sphericalProjectiveField]
    have hgrad_decomp := gradient_innerSupportFun_eq_add_mgradient hK x
    let w := (TauCeti.sphereTangentEquiv x (TauCeti.Manifold.mgradient (𝓡 n) h x) : Euc n)
    have horth : ⟪w, x.1⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp
        (TauCeti.sphereTangentEquiv x (TauCeti.Manifold.mgradient (𝓡 n) h x)).2
    have hMx_inner : ⟪x.1, M x.1⟫_ℝ = ℓ_a x * ℓ_b x := by
      dsimp only [M, rankOneLin_apply, ℓ_a, ℓ_b]
      rw [real_inner_smul_right, real_inner_comm x.1 a, mul_comm]
    change ⟪w, M x.1 - ⟪x.1, M x.1⟫_ℝ • x.1⟫_ℝ = _
    rw [inner_sub_right, real_inner_smul_right, horth, mul_zero, sub_zero, hgrad_decomp,
      inner_add_left, real_inner_smul_left, hMx_inner]
    change ⟪w, M x.1⟫_ℝ = h x * (ℓ_a x * ℓ_b x) + ⟪w, M x.1⟫_ℝ - h x * (ℓ_a x * ℓ_b x)
    ring
  have hpt (x : Sph n) :
      ⟪TauCeti.Manifold.mgradient (𝓡 n)
          (fun y : Sph n ↦ Real.log (K.innerSupportFun y.1 ^ (n + 2) / K.gaussCurvature y)) x,
        sphericalProjectiveField M x⟫_ℝ * (K.innerSupportFun x.1 / K.gaussCurvature x) =
        ⟪TauCeti.Manifold.mgradient (𝓡 n) (Q * ℓ_b) x,
            TauCeti.Manifold.mgradient (𝓡 n) ℓ_a x⟫_ℝ +
          (((n + 1 : ℕ) : ℝ) * (⟪gradient K.innerSupportFun x.1, M x.1⟫_ℝ * σ_n x) -
            ⟪a, b⟫_ℝ * Q x - (n : ℝ) * (Q x * ℓ_b x * ℓ_a x)) := by
    rw [mul_comm, ← real_inner_smul_left, coneVolume_smul_mgradient_log_eq hK hK3 h0 x,
      inner_add_left, real_inner_smul_left, hterm1_pt x, sphericalProjectiveField_rankOneLin_eq]
    change ⟪TauCeti.Manifold.mgradient (𝓡 n) Q x,
        ℓ_b x • TauCeti.Manifold.mgradient (𝓡 n) ℓ_a x⟫_ℝ +
      ((n + 1 : ℕ) : ℝ) * σ_n x * (⟪gradient K.innerSupportFun x.1, M x.1⟫_ℝ -
        h x * (ℓ_a x * ℓ_b x)) = _
    rw [hprod_grad x]
    dsimp only [Q, h, σ_n, Function.comp_apply]
    push_cast
    ring
  have hint_ibp :
      ∫ x : Sph n, ⟪TauCeti.Manifold.mgradient (𝓡 n) (Q * ℓ_b) x,
          TauCeti.Manifold.mgradient (𝓡 n) ℓ_a x⟫_ℝ ∂σ =
        ∫ x : Sph n, (n : ℝ) * (Q x * ℓ_b x * ℓ_a x) ∂σ := by
    have hibp := integral_mul_laplaceBeltrami_toSphere hQℓb_c1 hℓa_c2
    have hneg := neg_eq_iff_eq_neg.mpr hibp
    rw [← hneg, ← integral_neg]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [Pi.mul_apply, ℓ_a]
    rw [PaperLib.Geometry.Riemannian.laplaceBeltrami_inner_coe_sphere a x]
    ring
  have hint1 : Integrable (fun x : Sph n ↦
      ⟪TauCeti.Manifold.mgradient (𝓡 n) (Q * ℓ_b) x,
        TauCeti.Manifold.mgradient (𝓡 n) ℓ_a x⟫_ℝ) σ :=
    integrable_of_continuous_toSphere
      (TauCeti.Manifold.continuous_inner_mgradient hQℓb_c1 (hℓa_c2.of_le one_le_two))
  have hg_cont : Continuous (fun x : Sph n ↦ gradient K.innerSupportFun x.1) := by
    have hK2 := (isC2Plus_iff.mp hK).1
    have hg_c1 : ContDiffOn ℝ 1 (gradient K.innerSupportFun) ({0}ᶜ : Set (Euc n)) :=
      (InnerProductSpace.toDual ℝ (Euc n)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
        (fun _ hz ↦ ((hK2.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hz)).fderiv_right
          (m := 1) le_rfl).contDiffWithinAt)
    exact hg_c1.continuousOn.comp_continuous continuous_subtype_val sphere_val_ne_zero
  have hint_gM : Integrable (fun x : Sph n ↦
      ((n + 1 : ℕ) : ℝ) * (⟪gradient K.innerSupportFun x.1, M x.1⟫_ℝ * σ_n x)) σ :=
    (integrable_of_continuous_toSphere
      ((hg_cont.inner (M.toContinuousLinearMap.continuous.comp continuous_subtype_val)).mul
        (continuous_principalRadiiSymm hK n))).const_mul _
  have hint_Q : Integrable (fun x : Sph n ↦ ⟪a, b⟫_ℝ * Q x) σ :=
    (integrable_of_continuous_toSphere hQ_c1.continuous).const_mul _
  have hint_Qba : Integrable (fun x : Sph n ↦ (n : ℝ) * (Q x * ℓ_b x * ℓ_a x)) σ :=
    integrable_of_continuous_toSphere
      (continuous_const.mul ((hQ_c1.continuous.mul hℓb_c1.continuous).mul hℓa_c2.continuous))
  have hint_diff : Integrable (fun x : Sph n ↦
      ((n + 1 : ℕ) : ℝ) * (⟪gradient K.innerSupportFun x.1, M x.1⟫_ℝ * σ_n x) -
        ⟪a, b⟫_ℝ * Q x) σ := hint_gM.sub hint_Q
  have hint2 : Integrable (fun x : Sph n ↦
      ((n + 1 : ℕ) : ℝ) * (⟪gradient K.innerSupportFun x.1, M x.1⟫_ℝ * σ_n x) -
        ⟪a, b⟫_ℝ * Q x - (n : ℝ) * (Q x * ℓ_b x * ℓ_a x)) σ := hint_diff.sub hint_Qba
  have htr_M : LinearMap.trace ℝ (Euc n) M = ⟪a, b⟫_ℝ := by
    let e := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
    rw [LinearMap.trace_eq_sum_inner M e]
    calc ∑ i : Fin (n + 1), ⟪e i, M (e i)⟫_ℝ
        = ∑ i : Fin (n + 1), ⟪b, e i⟫_ℝ * ⟪e i, a⟫_ℝ :=
          Finset.sum_congr rfl fun i _ ↦ by simp [M, rankOneLin_apply, real_inner_smul_right]
      _ = ⟪∑ i : Fin (n + 1), ⟪e i, b⟫_ℝ • e i, a⟫_ℝ := by
          rw [sum_inner]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left, real_inner_comm b (e i)]
      _ = ⟪a, b⟫_ℝ := by rw [e.sum_repr' b, real_inner_comm]
  have hint2_split :
      (∫ x : Sph n, (((n + 1 : ℕ) : ℝ) * (⟪gradient K.innerSupportFun x.1, M x.1⟫_ℝ * σ_n x) -
        ⟪a, b⟫_ℝ * Q x - (n : ℝ) * (Q x * ℓ_b x * ℓ_a x)) ∂σ) =
      ((n + 1 : ℕ) : ℝ) * (∫ x : Sph n, ⟪gradient K.innerSupportFun x.1, M x.1⟫_ℝ * σ_n x ∂σ) -
        ⟪a, b⟫_ℝ * (∫ x : Sph n, Q x ∂σ) -
        ∫ x : Sph n, (n : ℝ) * (Q x * ℓ_b x * ℓ_a x) ∂σ := by
    have hs1 := integral_sub hint_diff hint_Qba
    have hs2 := integral_sub hint_gM hint_Q
    rw [hs1, hs2, integral_const_mul, integral_const_mul]
  rw [integral_congr_ae (.of_forall hpt), integral_add hint1 hint2, hint_ibp, hint2_split]
  have hmom : ((n + 1 : ℕ) : ℝ) *
      (∫ x : Sph n, ⟪gradient K.innerSupportFun x.1, M x.1⟫_ℝ * σ_n x ∂σ) =
      ⟪a, b⟫_ℝ * ∫ x : Sph n, Q x ∂σ := by
    simpa [htr_M] using mul_integral_inner_gradient_principalRadiiSymm_eq hK h0 M
  linarith

/-- **Lu--Wang centro-affine orthogonality identity** (intrinsic `TangentSpace` formulation):
for any `C²_+` convex body `K` in $\mathbb{R}^{n+1}$ with `C³` support function on
$\mathbb{R}^{n+1} \setminus \{0\}$ and `0 ∈ interior K`, and any linear endomorphism `M`,
$$\int_{\mathbb{S}^n} \Bigl\langle \bar{\nabla}\log\frac{h^{n+2}}{\mathcal{K}},\, \xi_M \Bigr\rangle
  \frac{h}{\mathcal{K}}\, d\mu = 0.$$ -/
theorem integral_inner_mgradient_log_sphericalProjectiveField_eq_zero
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (M : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        ⟪TauCeti.Manifold.mgradient (𝓡 n)
            (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
              Real.log (K.innerSupportFun y.1 ^ (n + 2) / K.gaussCurvature y)) x,
          sphericalProjectiveField M x⟫_ℝ *
          (K.innerSupportFun x.1 / K.gaussCurvature x)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere = 0 := by
  let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  let Φ : Sph n → ℝ := fun y ↦ Real.log (K.innerSupportFun y.1 ^ (n + 2) / K.gaussCurvature y)
  have hΦ_c1 : ContMDiff (𝓡 n) 𝓘(ℝ) 1 Φ := contMDiff_log_coneVolumeRatio hK hK3 h0
  have hw_cont : Continuous (fun x : Sph n ↦ K.innerSupportFun x.1 / K.gaussCurvature x) :=
    (contMDiff_innerSupportFun_sphere hK).continuous.div (continuous_gaussCurvature hK)
      (fun x ↦ hK.gaussCurvature_ne_zero x)
  let e := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  have hint (j : Fin (n + 1)) : Integrable (fun x : Sph n ↦
      ⟪TauCeti.Manifold.mgradient (𝓡 n) Φ x,
        sphericalProjectiveField (rankOneLin (M (e j)) (e j)) x⟫_ℝ *
        (K.innerSupportFun x.1 / K.gaussCurvature x)) σ := by
    have hcont_j : Continuous (fun x : Sph n ↦
        ⟪TauCeti.Manifold.mgradient (𝓡 n) Φ x,
          sphericalProjectiveField (rankOneLin (M (e j)) (e j)) x⟫_ℝ) := by
      have heq_j : (fun x : Sph n ↦
          ⟪TauCeti.Manifold.mgradient (𝓡 n) Φ x,
            sphericalProjectiveField (rankOneLin (M (e j)) (e j)) x⟫_ℝ) =
          fun x : Sph n ↦ ⟪e j, x.1⟫_ℝ *
            ⟪TauCeti.Manifold.mgradient (𝓡 n) Φ x,
              TauCeti.Manifold.mgradient (𝓡 n) (fun y : Sph n ↦ ⟪M (e j), y.1⟫_ℝ) x⟫_ℝ :=
        funext fun x ↦ by
          rw [sphericalProjectiveField_rankOneLin_eq, real_inner_smul_right]
      rw [heq_j]
      exact (continuous_const.inner continuous_subtype_val).mul
        (TauCeti.Manifold.continuous_inner_mgradient hΦ_c1
          ((contMDiff_height_sphere (M (e j))).of_le (by simp)))
    exact integrable_of_continuous_toSphere (hcont_j.mul hw_cont)
  have hsum_fn : (fun x : Sph n ↦
        ⟪TauCeti.Manifold.mgradient (𝓡 n) Φ x, sphericalProjectiveField M x⟫_ℝ *
          (K.innerSupportFun x.1 / K.gaussCurvature x)) =
      fun x : Sph n ↦ ∑ j : Fin (n + 1),
        ⟪TauCeti.Manifold.mgradient (𝓡 n) Φ x,
          sphericalProjectiveField (rankOneLin (M (e j)) (e j)) x⟫_ℝ *
          (K.innerSupportFun x.1 / K.gaussCurvature x) := funext fun x ↦ by
    have hM_sum : sphericalProjectiveField M x =
        ∑ j : Fin (n + 1), sphericalProjectiveField (rankOneLin (M (e j)) (e j)) x := by
      apply (TauCeti.sphereTangentEquiv x).injective
      apply Subtype.ext
      rw [coe_sphereTangentEquiv_sphericalProjectiveField, map_sum, Submodule.coe_sum]
      simp_rw [coe_sphereTangentEquiv_sphericalProjectiveField]
      conv_lhs => rw [linearMap_eq_sum_rankOneLin M]
      rw [LinearMap.sum_apply, inner_sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
    rw [hM_sum, inner_sum, Finset.sum_mul]
  change ∫ x : Sph n,
      ⟪TauCeti.Manifold.mgradient (𝓡 n) Φ x, sphericalProjectiveField M x⟫_ℝ *
        (K.innerSupportFun x.1 / K.gaussCurvature x) ∂σ = 0
  rw [hsum_fn, (integral_finset_sum_real σ Finset.univ (fun j _ ↦ hint j)).2]
  exact Finset.sum_eq_zero fun j _ ↦
    integral_inner_mgradient_log_rankOneLin_eq_zero hK hK3 h0 (M (e j)) (e j)

/-- **Lu--Wang centro-affine orthogonality identity** (extrinsic ambient formulation):
$$\int_{\mathbb{S}^n}
  \Bigl\langle d\iota_x\Bigl(\bar{\nabla}\log\frac{h^{n+2}}{\mathcal{K}}(x)\Bigr),\,
  M x - \langle x, M x\rangle x \Bigr\rangle \frac{h(x)}{\mathcal{K}(x)}\, d\mu(x) = 0.$$ -/
theorem integral_inner_mgradient_log_sub_smul_eq_zero
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (M : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        ⟪(TauCeti.sphereTangentEquiv x
            (TauCeti.Manifold.mgradient (𝓡 n)
              (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
                Real.log (K.innerSupportFun y.1 ^ (n + 2) / K.gaussCurvature y)) x) :
            EuclideanSpace ℝ (Fin (n + 1))),
          M x.1 - ⟪x.1, M x.1⟫_ℝ • x.1⟫_ℝ *
          (K.innerSupportFun x.1 / K.gaussCurvature x)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere = 0 := by
  have heq : (fun x : Sph n ↦
        ⟪(TauCeti.sphereTangentEquiv x
            (TauCeti.Manifold.mgradient (𝓡 n)
              (fun y : Sph n ↦
                Real.log (K.innerSupportFun y.1 ^ (n + 2) / K.gaussCurvature y)) x) : Euc n),
          M x.1 - ⟪x.1, M x.1⟫_ℝ • x.1⟫_ℝ *
          (K.innerSupportFun x.1 / K.gaussCurvature x)) =
      fun x : Sph n ↦
        ⟪TauCeti.Manifold.mgradient (𝓡 n)
            (fun y : Sph n ↦
              Real.log (K.innerSupportFun y.1 ^ (n + 2) / K.gaussCurvature y)) x,
          sphericalProjectiveField M x⟫_ℝ *
          (K.innerSupportFun x.1 / K.gaussCurvature x) := funext fun x ↦ by
    rw [← coe_sphereTangentEquiv_sphericalProjectiveField, ← Submodule.coe_inner,
      (TauCeti.sphereTangentEquiv x).inner_map_map]
  rw [heq]
  exact integral_inner_mgradient_log_sphericalProjectiveField_eq_zero hK hK3 h0 M

/-- **Lu--Wang centro-affine orthogonality identity** (`Matrix.toEuclideanLin` formulation):
orthogonality holds for every `(n + 1) × (n + 1)` real matrix `A`. -/
theorem integral_inner_mgradient_log_toEuclideanLin_eq_zero
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        ⟪(TauCeti.sphereTangentEquiv x
            (TauCeti.Manifold.mgradient (𝓡 n)
              (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
                Real.log (K.innerSupportFun y.1 ^ (n + 2) / K.gaussCurvature y)) x) :
            EuclideanSpace ℝ (Fin (n + 1))),
          A.toEuclideanLin x.1 - ⟪x.1, A.toEuclideanLin x.1⟫_ℝ • x.1⟫_ℝ *
          (K.innerSupportFun x.1 / K.gaussCurvature x)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere = 0 :=
  integral_inner_mgradient_log_sub_smul_eq_zero hK hK3 h0 A.toEuclideanLin

/-- **Ellipsoid specialization of the Lu--Wang identity**: for any `C²_+` convex body `K` with `C³`
support function on $\mathbb{R}^{n+1} \setminus \{0\}$ and `0 ∈ interior K`, and any centered
ellipsoid $E = \mathrm{ellipsoidOfPosDef}\, hS\_sym\, hS\_pos$,
$$\int_{\mathbb{S}^n} \Bigl\langle \bar{\nabla}\log\frac{h^{n+2}}{\mathcal{K}},\,
  \bar{\nabla}(h_E^2) \Bigr\rangle_{\bar{g}} \frac{h}{\mathcal{K}}\, d\mu = 0.$$ -/
theorem integral_inner_mgradient_log_ellipsoidOfPosDef_sq_eq_zero
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {S : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (hS_sym : S.IsSymmetric)
    (hS_pos : ∀ v : EuclideanSpace ℝ (Fin (n + 1)), v ≠ 0 → 0 < ⟪v, S v⟫_ℝ) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        ⟪TauCeti.Manifold.mgradient (𝓡 n)
            (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
              Real.log (K.innerSupportFun y.1 ^ (n + 2) / K.gaussCurvature y)) x,
          TauCeti.Manifold.mgradient (𝓡 n)
            (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
              (ellipsoidOfPosDef hS_sym hS_pos).innerSupportFun y.1 ^ 2) x⟫_ℝ *
          (K.innerSupportFun x.1 / K.gaussCurvature x)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere = 0 := by
  have heq : (fun x : Sph n ↦
        ⟪TauCeti.Manifold.mgradient (𝓡 n)
            (fun y : Sph n ↦
              Real.log (K.innerSupportFun y.1 ^ (n + 2) / K.gaussCurvature y)) x,
          TauCeti.Manifold.mgradient (𝓡 n)
            (fun y : Sph n ↦ (ellipsoidOfPosDef hS_sym hS_pos).innerSupportFun y.1 ^ 2) x⟫_ℝ *
          (K.innerSupportFun x.1 / K.gaussCurvature x)) =
      fun x : Sph n ↦
        (2 : ℝ) * (⟪TauCeti.Manifold.mgradient (𝓡 n)
            (fun y : Sph n ↦
              Real.log (K.innerSupportFun y.1 ^ (n + 2) / K.gaussCurvature y)) x,
          sphericalProjectiveField S x⟫_ℝ *
          (K.innerSupportFun x.1 / K.gaussCurvature x)) := funext fun x ↦ by
    rw [sphericalProjectiveField_ellipsoidOfPosDef hS_sym hS_pos x, real_inner_smul_right]
    ring
  rw [heq, integral_const_mul,
    integral_inner_mgradient_log_sphericalProjectiveField_eq_zero hK hK3 h0 S, mul_zero]

/-- **Concrete non-constant witness (`1 ≤ n`)**: on the shifted ball
$K = \frac{1}{2} e_0 + \overline{B}(0, 1)$, $\log(h^{n+2}/\mathcal{K})$ has non-vanishing spherical
gradient, there exists a linear endomorphism `M` with non-vanishing projective field $\xi_M$, and
the Lu--Wang integral vanishes. -/
theorem exists_shifted_unitBall_luWang_witness (hn : 1 ≤ n) :
    ∃ (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
      (M : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))),
      K.IsC2Plus ∧
        ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
        (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
          interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
        (∃ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          TauCeti.Manifold.mgradient (𝓡 n)
            (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
              Real.log (K.innerSupportFun y.1 ^ (n + 2) / K.gaussCurvature y)) x ≠ 0) ∧
        (∃ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          sphericalProjectiveField M x ≠ 0) ∧
        ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          ⟪TauCeti.Manifold.mgradient (𝓡 n)
              (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
                Real.log (K.innerSupportFun y.1 ^ (n + 2) / K.gaussCurvature y)) x,
            sphericalProjectiveField M x⟫_ℝ *
            (K.innerSupportFun x.1 / K.gaussCurvature x)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere = 0 := by
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let e₀ : Euc n := b ⟨0, by omega⟩
  let v : Euc n := (1 / 2 : ℝ) • e₀
  let K : ConvexBody (Euc n) := v +ᵥ unitBall (n + 1)
  have hK : K.IsC2Plus := (isC2Plus_unitBall (n + 1)).vadd v
  have hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (Euc n)) := by
    have hsupp : K.innerSupportFun = fun z : Euc n ↦ ‖z‖ + ⟪v, z⟫_ℝ := by
      ext z; rw [innerSupportFun_vadd, innerSupportFun_unitBall, add_comm]
    rw [hsupp]
    refine ContDiffOn.add (fun z hz ↦ (contDiffAt_norm ℝ hz).contDiffWithinAt) ?_
    exact (innerSL ℝ v).contDiff.contDiffOn
  have h0 : (0 : Euc n) ∈ interior (K : Set (Euc n)) := by
    have hcoe : (K : Set (Euc n)) = Metric.closedBall v 1 := by
      rw [coe_vadd, coe_unitBall]; ext y; simp [dist_eq_norm, sub_eq_add_neg]
    rw [hcoe, mem_interior_iff_mem_nhds]
    refine Metric.mem_nhds_iff.mpr ⟨1 / 4, by norm_num, fun y hy ↦ Metric.mem_closedBall.mpr ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hv_norm : ‖v‖ = 1 / 2 := by
      dsimp only [v, e₀]
      rw [norm_smul, Real.norm_eq_abs, b.orthonormal.1 ⟨0, by omega⟩, mul_one]; norm_num
    have htri := norm_sub_le y v
    rw [dist_eq_norm]; linarith
  obtain ⟨M, xM, hxM⟩ := exists_sphericalProjectiveField_ne_zero hn
  let Φ : Sph n → ℝ := fun y ↦ Real.log (K.innerSupportFun y.1 ^ (n + 2) / K.gaussCurvature y)
  have hΦ_nonconst : ∃ x : Sph n, TauCeti.Manifold.mgradient (𝓡 n) Φ x ≠ 0 := by
    by_contra hall; push Not at hall
    obtain ⟨c, hc⟩ :=
      eq_const_of_mgradient_eq_zero_sphere hn (contMDiff_log_coneVolumeRatio hK hK3 h0) hall
    let u₀ : Sph n := ⟨e₀, mem_sphere_zero_iff_norm.mpr (b.orthonormal.1 ⟨0, by omega⟩)⟩
    have hK_gauss (u : Sph n) : K.gaussCurvature u = 1 := by
      dsimp only [K]
      rw [gaussCurvature_vadd (isC2Plus_iff.mp (isC2Plus_unitBall (n + 1))).1,
        gaussCurvature_unitBall]
    have hu₀_pos : K.innerSupportFun u₀.1 = 3 / 2 := by
      dsimp only [K, u₀, v, e₀]
      rw [innerSupportFun_vadd, innerSupportFun_unitBall, norm_eq_of_mem_sphere u₀,
        real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 ⟨0, by omega⟩]
      norm_num
    have hu₀_neg : K.innerSupportFun (-u₀).1 = 1 / 2 := by
      dsimp only [K, v, e₀]
      rw [innerSupportFun_vadd, innerSupportFun_unitBall, norm_eq_of_mem_sphere (-u₀)]
      change ⟪(1 / 2 : ℝ) • b ⟨0, by omega⟩, -b ⟨0, by omega⟩⟫_ℝ + 1 = 1 / 2
      rw [inner_neg_right, real_inner_smul_left, real_inner_self_eq_norm_sq,
        b.orthonormal.1 ⟨0, by omega⟩]
      norm_num
    have heq_val : Φ u₀ = Φ (-u₀) := (hc u₀).trans (hc (-u₀)).symm
    dsimp only [Φ] at heq_val
    rw [hK_gauss u₀, hK_gauss (-u₀), div_one, div_one, hu₀_pos, hu₀_neg] at heq_val
    have hlt : ((1 / 2 : ℝ) ^ (n + 2)) < ((3 / 2 : ℝ) ^ (n + 2)) :=
      pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    exact (Real.log_lt_log (by positivity) hlt).ne heq_val.symm
  exact ⟨K, M, hK, hK3, h0, hΦ_nonconst, ⟨xM, hxM⟩,
    integral_inner_mgradient_log_sphericalProjectiveField_eq_zero hK hK3 h0 M⟩

end LuWangOrthogonality

end Papers.arxiv_2304_12839
