module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Åsmund Hausken Sande, Johan S. Wind,
   "Minimal Convex Environmental Contours", arXiv:2308.01753, https://arxiv.org/abs/2308.01753.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_01753.CubedHypersphereGrid

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Function.AreaFormula.Basic

/-!
# Cubed Hypersphere Surface-Integral Change of Variables

Formalization of the radial projection Jacobian, null-boundary face decomposition, and surface
change-of-variables formula on $S^{N-1}$ for the cubed hypersphere partition in Section 8
of Sande and Wind, *"Minimal Convex Environmental Contours"*
(`arXiv:2308.01753`):

- **Radial face projection**: `cubeFaceProj`, continuity (`cubeFaceProj_continuous`), injectivity
  (`cubeFaceProj_injective`), and midpoint coincidence (`cubeFaceProj_midpoint`).
- **Fréchet derivative and Jacobian**: `cubeFaceProj_hasFDerivAt`, `normDet_cubeFaceProj` proving
  the $(N-1)$-dimensional Jacobian equals $\|F_{i,b}(y)\|^{-N}$ (not $\|F_{i,b}(y)\|^{-1}$), and
  `injective_fderiv_cubeFaceProj`.
- **Null boundaries and disjointness**: `sphere_sdiff_faces_null`,
  `pairwiseDisjoint_cubeFaceProj_face`, `pairwiseDisjoint_cubeFaceProj_image`, and measurability
  of subcube and face projections.
- **Change of variables on $S^{N-1}$**: `setIntegral_cubeSubBox` and
  `integral_uniformSphereMeasure_eq_sum_cubeSubBox`.

## Main declarations

- `cubeFaceProj`, `cubeFaceProj_continuous`, `cubeFaceProj_injective`, `cubeFaceProj_midpoint`.
- `cubeFaceProj_hasFDerivAt`, `normDet_cubeFaceProj`, `injective_fderiv_cubeFaceProj`.
- `sphere_sdiff_faces_null`, `pairwiseDisjoint_cubeFaceProj_image`,
  `measurableSet_cubeFaceProj_image_cubeSubBox`, `setIntegral_cubeSubBox`,
  `integral_uniformSphereMeasure_eq_sum_cubeSubBox`
  (all in `Papers.arxiv_2308_01753`).

## Source correspondence

Compiled source `main.tex` (`arXiv:2308.01753`, Section 8):

- Face projection $S_i$ and radial change of variables: `cubeFaceProj`,
  `normDet_cubeFaceProj`, `setIntegral_cubeSubBox`,
  `integral_uniformSphereMeasure_eq_sum_cubeSubBox`.

## Formalization notes

In `main.tex` (Proposition 8.1), the surface
integral change-of-variables formula omits $|S^{N-1}|^{-1}$ and writes Jacobian $\|v\|_2^{-1}$
instead of $\|v\|_2^{-N}$. Both `normDet_cubeFaceProj` and `setIntegral_cubeSubBox` establish the
exact factor $|S^{N-1}|^{-1} \|v\|_2^{-N}$.
-/

public section

noncomputable section

open MeasureTheory Metric Set Module
open scoped InnerProductSpace ENNReal NNReal Pointwise

namespace Papers.arxiv_2308_01753

/-! ### 1. Radial Face Projection and Jacobian -/

section ProjectionAndJacobian

/-- Radial projection of the $(i, b)$ hypercube face parameter `y` onto the unit sphere
$S^{N-1}$. -/
def cubeFaceProj (N : ℕ) [NeZero N] (i : Fin N) (b : Bool)
    (y : EuclideanSpace ℝ (Fin (N - 1))) : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 :=
  ⟨‖cubeFaceMap N i b y‖⁻¹ • cubeFaceMap N i b y, by
    have hpos : 0 < ‖cubeFaceMap N i b y‖ := by linarith [cubeFaceMap_norm_ge_one i b y]
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']⟩

/-- Definitional unfolding of `cubeFaceProj`. -/
theorem cubeFaceProj_def (N : ℕ) [NeZero N] (i : Fin N) (b : Bool)
    (y : EuclideanSpace ℝ (Fin (N - 1))) :
    (cubeFaceProj N i b y : EuclideanSpace ℝ (Fin N)) =
      ‖cubeFaceMap N i b y‖⁻¹ • cubeFaceMap N i b y := by
  rw [cubeFaceProj]

/-- Coercion of `cubeFaceProj` to Euclidean space. -/
@[simp, grind =]
theorem cubeFaceProj_coe (N : ℕ) [NeZero N] (i : Fin N) (b : Bool)
    (y : EuclideanSpace ℝ (Fin (N - 1))) :
    (cubeFaceProj N i b y : EuclideanSpace ℝ (Fin N)) =
      ‖cubeFaceMap N i b y‖⁻¹ • cubeFaceMap N i b y := by
  rw [cubeFaceProj_def]

/-- `cubeFaceProj N i b` is continuous. -/
theorem cubeFaceProj_continuous (N : ℕ) [NeZero N] (i : Fin N) (b : Bool) :
    Continuous (cubeFaceProj N i b) := by
  have hmap : Continuous (cubeFaceMap N i b) := by
    have heq : cubeFaceMap N i b = fun y ↦
        (if b then (1 : ℝ) else -1) • EuclideanSpace.single i 1 + cubeFaceEmbedCLM N i y :=
      funext (cubeFaceMap_eq N i b)
    rw [heq]
    exact continuous_const.add (cubeFaceEmbedCLM N i).continuous
  refine Continuous.subtype_mk ?_ _
  exact (hmap.norm.inv₀ fun y ↦ norm_ne_zero_iff.mpr (cubeFaceMap_ne_zero i b y)).smul hmap

/-- `cubeFaceProj N i b` is injective on the full coordinate hyperplane. -/
theorem cubeFaceProj_injective (N : ℕ) [NeZero N] (i : Fin N) (b : Bool) :
    Function.Injective (cubeFaceProj N i b) := by
  intro y₁ y₂ h
  have hcoe : (cubeFaceProj N i b y₁ : EuclideanSpace ℝ (Fin N)) =
      (cubeFaceProj N i b y₂ : EuclideanSpace ℝ (Fin N)) := congrArg Subtype.val h
  simp only [cubeFaceProj_coe] at hcoe
  have hi := congrArg (fun x : EuclideanSpace ℝ (Fin N) ↦ x i) hcoe
  simp only [PiLp.smul_apply, smul_eq_mul, cubeFaceMap_apply_self] at hi
  have hsgn : (if b then (1 : ℝ) else -1) ≠ 0 := by cases b <;> norm_num
  have hinv : ‖cubeFaceMap N i b y₁‖⁻¹ = ‖cubeFaceMap N i b y₂‖⁻¹ := mul_right_cancel₀ hsgn hi
  have hnorm_pos₁ : 0 < ‖cubeFaceMap N i b y₁‖ := by linarith [cubeFaceMap_norm_ge_one i b y₁]
  have hmap_eq : cubeFaceMap N i b y₁ = cubeFaceMap N i b y₂ := by
    calc cubeFaceMap N i b y₁
        = ‖cubeFaceMap N i b y₁‖ • (‖cubeFaceMap N i b y₁‖⁻¹ • cubeFaceMap N i b y₁) := by
          rw [smul_smul, mul_inv_cancel₀ hnorm_pos₁.ne', one_smul]
      _ = ‖cubeFaceMap N i b y₁‖ • (‖cubeFaceMap N i b y₂‖⁻¹ • cubeFaceMap N i b y₂) := by
          rw [hcoe]
      _ = ‖cubeFaceMap N i b y₂‖ • (‖cubeFaceMap N i b y₂‖⁻¹ • cubeFaceMap N i b y₂) := by
          rw [inv_inj.mp hinv]
      _ = cubeFaceMap N i b y₂ := by
          have hnorm_pos₂ : 0 < ‖cubeFaceMap N i b y₂‖ :=
            by linarith [cubeFaceMap_norm_ge_one i b y₂]
          rw [smul_smul, mul_inv_cancel₀ hnorm_pos₂.ne', one_smul]
  have hsub : cubeFaceEmbedCLM N i (y₁ - y₂) = 0 := by
    rw [← cubeFaceMap_sub_eq, hmap_eq, sub_self]
  exact sub_eq_zero.mp ((cubeFaceEmbedCLM N i).injective (hsub.trans (map_zero _).symm))

/-- Evaluating `cubeFaceProj N i b` at the grid midpoint recovers `cubedSpherePt`. -/
theorem cubeFaceProj_midpoint {N s : ℕ} [NeZero N] (i : Fin N) (b : Bool)
    (g : Fin (N - 1) → Fin s) :
    cubeFaceProj N i b (WithLp.toLp 2 (fun j ↦ cubedGridCoord s (g j))) =
      cubedSpherePt (i, b, g) := by
  ext k
  simp only [cubeFaceProj_coe, cubedSpherePt_coe, ← cubedPoint_eq_cubeFaceMap]

/-- Fréchet derivative of `y ↦ (cubeFaceProj N i b y : EuclideanSpace ℝ (Fin N))`. -/
theorem cubeFaceProj_hasFDerivAt (N : ℕ) [NeZero N] (i : Fin N) (b : Bool)
    (y : EuclideanSpace ℝ (Fin (N - 1))) :
    let F : EuclideanSpace ℝ (Fin (N - 1)) → EuclideanSpace ℝ (Fin N) :=
      fun z ↦ (cubeFaceProj N i b z : EuclideanSpace ℝ (Fin N))
    let v : EuclideanSpace ℝ (Fin N) := cubeFaceMap N i b y
    let A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
      ‖v‖⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) -
        (‖v‖⁻¹ ^ 3) • (ContinuousLinearMap.toSpanSingleton ℝ v).comp
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) v)
    HasFDerivAt F (A.comp (cubeFaceEmbedCLM N i).toContinuousLinearMap) y := by
  intro F v A
  have hv0 : v ≠ 0 := cubeFaceMap_ne_zero i b y
  have hF_eq : F = fun z ↦ ‖cubeFaceMap N i b z‖⁻¹ • cubeFaceMap N i b z := by
    ext z k; simp [F]
  rw [hF_eq]
  have hmap : HasFDerivAt (cubeFaceMap N i b)
      (cubeFaceEmbedCLM N i).toContinuousLinearMap y := by
    have heq : cubeFaceMap N i b =
        fun z ↦ (if b then (1 : ℝ) else -1) • EuclideanSpace.single i 1 +
          cubeFaceEmbedCLM N i z := funext (cubeFaceMap_eq N i b)
    rw [heq]
    exact ((hasFDerivAt_const _ y).add
      (cubeFaceEmbedCLM N i).toContinuousLinearMap.hasFDerivAt).congr_fderiv (by ext; simp)
  have hnorm_at : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖⁻¹)
      ((-‖v‖⁻¹ ^ 3) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) v) v := by
    have hsq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ 2)
        ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) v) v := by
      have hs := (hasStrictFDerivAt_norm_sq v).hasFDerivAt
      refine hs.congr_fderiv ?_
      ext w
      simp [two_smul, InnerProductSpace.toDual_apply_apply]
    have hinv : HasFDerivAt (fun t : ℝ ↦ t ^ (-1 / 2 : ℝ))
        (ContinuousLinearMap.toSpanSingleton ℝ
          ((-1 / 2 : ℝ) * (‖v‖ ^ 2) ^ (-3 / 2 : ℝ))) (‖v‖ ^ 2) := by
      have hpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
      simpa [show (-1 / 2 : ℝ) - 1 = -3 / 2 by norm_num] using
        (Real.hasDerivAt_rpow_const (p := -1 / 2) (x := ‖v‖ ^ 2) (Or.inl hpos.ne')).hasFDerivAt
    have hcomp := hinv.comp v hsq
    have hfun : ((fun t : ℝ ↦ t ^ (-1 / 2 : ℝ)) ∘
          fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ 2) = fun x ↦ ‖x‖⁻¹ := by
      ext x
      change (‖x‖ ^ 2) ^ (-1 / 2 : ℝ) = ‖x‖⁻¹
      rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x)]
      norm_num
      exact Real.rpow_neg_one ‖x‖
    rw [hfun] at hcomp
    refine hcomp.congr_fderiv ?_
    ext w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply]
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hrpow : (‖v‖ ^ 2) ^ (-3 / 2 : ℝ) = ‖v‖⁻¹ ^ 3 := by
      rw [← Real.rpow_natCast ‖v‖ 2, ← Real.rpow_mul hv_pos.le]
      norm_num
    rw [hrpow]
    ring
  have hunit : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖⁻¹ • x) A v := by
    have hs := hnorm_at.smul (hasFDerivAt_id v)
    refine hs.congr_fderiv ?_
    ext w k
    simp [A, sub_eq_add_neg, neg_smul, ContinuousLinearMap.toSpanSingleton_apply,
      InnerProductSpace.toDual_apply_apply, mul_assoc]
  exact hunit.comp y hmap

/-- The $(N-1)$-dimensional Jacobian `normDet` of `cubeFaceProj N i b` equals $\|F_{i,b}(y)\|^{-N}$.
-/
theorem normDet_cubeFaceProj (N : ℕ) [NeZero N] (i : Fin N) (b : Bool)
    (y : EuclideanSpace ℝ (Fin (N - 1))) :
    (fderiv ℝ (fun z ↦ (cubeFaceProj N i b z : EuclideanSpace ℝ (Fin N))) y).normDet =
      ‖cubeFaceMap N i b y‖⁻¹ ^ N := by
  let F : EuclideanSpace ℝ (Fin (N - 1)) → EuclideanSpace ℝ (Fin N) :=
    fun z ↦ (cubeFaceProj N i b z : EuclideanSpace ℝ (Fin N))
  let v := cubeFaceMap N i b y
  let A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    ‖v‖⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) -
      (‖v‖⁻¹ ^ 3) • (ContinuousLinearMap.toSpanSingleton ℝ v).comp
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) v)
  have hf := (cubeFaceProj_hasFDerivAt N i b y).fderiv
  change (fderiv ℝ F y).normDet = ‖v‖⁻¹ ^ N
  rw [hf]
  let T : EuclideanSpace ℝ (Fin (N - 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    (A.comp (cubeFaceEmbedCLM N i).toContinuousLinearMap).toLinearMap
  change T.normDet = ‖v‖⁻¹ ^ N
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (cubeFaceMap_ne_zero i b y)
  let e := EuclideanSpace.basisFun (Fin (N - 1)) ℝ
  have hgram : Matrix.gram ℝ (fun j ↦ T (e j)) =
      (‖v‖⁻¹ ^ 2) • (1 - (‖v‖⁻¹ ^ 2) •
        Matrix.replicateCol Unit (fun j ↦ ⟪y, e j⟫_ℝ) *
        Matrix.replicateRow Unit (fun j ↦ ⟪y, e j⟫_ℝ)) := by
    ext a c
    have hinner_T : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin (N - 1)),
        ⟪T z₁, T z₂⟫_ℝ = ‖v‖⁻¹ ^ 2 * (⟪z₁, z₂⟫_ℝ - ‖v‖⁻¹ ^ 2 * (⟪y, z₁⟫_ℝ * ⟪y, z₂⟫_ℝ)) := by
      intro z₁ z₂
      have hAz : ∀ z : EuclideanSpace ℝ (Fin (N - 1)),
          T z = ‖v‖⁻¹ • cubeFaceEmbedCLM N i z - (‖v‖⁻¹ ^ 3 * ⟪y, z⟫_ℝ) • v := fun z ↦ by
        have hv_inner : ⟪v, cubeFaceEmbedCLM N i z⟫_ℝ = ⟪y, z⟫_ℝ :=
          cubeFaceMap_inner_cubeFaceEmbedCLM i b y z
        simp only [T, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
          LinearIsometry.coe_toContinuousLinearMap, A, sub_apply, smul_apply,
          ContinuousLinearMap.id_apply, ContinuousLinearMap.toSpanSingleton_apply,
          InnerProductSpace.toDual_apply_apply, smul_smul, hv_inner]
      have hvz₁ : ⟪cubeFaceEmbedCLM N i z₁, v⟫_ℝ = ⟪y, z₁⟫_ℝ := by
        rw [real_inner_comm]; exact cubeFaceMap_inner_cubeFaceEmbedCLM i b y z₁
      have hvz₂ : ⟪v, cubeFaceEmbedCLM N i z₂⟫_ℝ = ⟪y, z₂⟫_ℝ :=
        cubeFaceMap_inner_cubeFaceEmbedCLM i b y z₂
      rw [hAz z₁, hAz z₂, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        (cubeFaceEmbedCLM N i).inner_map_map, hvz₁, hvz₂, real_inner_self_eq_norm_sq]
      field_simp
      ring
    simp only [Matrix.gram_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
      Fintype.sum_unique, smul_eq_mul]
    rw [hinner_T (e a) (e c), orthonormal_iff_ite.mp e.orthonormal a c]
    ring
  have hdet_sq : T.normDet ^ 2 = (‖v‖⁻¹ ^ N) ^ 2 := by
    let u : Fin (N - 1) → ℝ := fun j ↦ ⟪y, e j⟫_ℝ
    have hu_coord : ∀ j, u j = y j := fun j ↦ by
      dsimp only [u, e]
      rw [real_inner_comm, EuclideanSpace.basisFun_inner]
    have hu : u ⬝ᵥ u = ‖y‖ ^ 2 := by
      rw [dotProduct, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hu_coord j, Real.norm_eq_abs, sq_abs, sq]
    have hdet_mat : (Matrix.gram ℝ (fun j ↦ T (e j))).det =
        (‖v‖⁻¹ ^ 2) ^ (N - 1) * (1 - ‖v‖⁻¹ ^ 2 * ‖y‖ ^ 2) := by
      rw [hgram, Matrix.det_smul, Fintype.card_fin]
      congr 1
      have hsub_eq : (1 - (‖v‖⁻¹ ^ 2) • Matrix.replicateCol Unit u * Matrix.replicateRow Unit u :
          Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ) =
          1 + Matrix.replicateCol Unit (-(‖v‖⁻¹ ^ 2) • u) * Matrix.replicateRow Unit u := by
        ext j k; simp [Matrix.mul_apply, sub_eq_add_neg]; ring
      rw [hsub_eq, Matrix.det_one_add_replicateCol_mul_replicateRow]
      change 1 + ∑ j : Fin (N - 1), u j * (-(‖v‖⁻¹ ^ 2) * u j) = 1 - ‖v‖⁻¹ ^ 2 * ‖y‖ ^ 2
      have hsum_u : ∑ j : Fin (N - 1), u j * (-(‖v‖⁻¹ ^ 2) * u j) =
          -(‖v‖⁻¹ ^ 2 * (u ⬝ᵥ u)) := by
        rw [dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum_u, hu]; ring
    have hv_sq : ‖v‖ ^ 2 = 1 + ‖y‖ ^ 2 := cubeFaceMap_norm_sq i b y
    have hfactor : 1 - ‖v‖⁻¹ ^ 2 * ‖y‖ ^ 2 = ‖v‖⁻¹ ^ 2 := by
      calc 1 - ‖v‖⁻¹ ^ 2 * ‖y‖ ^ 2
          = ‖v‖⁻¹ ^ 2 * (‖v‖ ^ 2 - ‖y‖ ^ 2) := by field_simp
        _ = ‖v‖⁻¹ ^ 2 * 1 := by rw [hv_sq, add_sub_cancel_right]
        _ = ‖v‖⁻¹ ^ 2 := mul_one _
    have hN : (N - 1) + 1 = N := Nat.sub_add_cancel (NeZero.pos N)
    have hT := T.normDet_sq_eq_det_gram e
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hT
    rw [hT, hdet_mat, hfactor, ← pow_succ, hN]
    ring
  exact (sq_eq_sq₀ T.normDet_nonneg (pow_nonneg (inv_nonneg.mpr hv_pos.le) N)).mp hdet_sq

/-- The Fréchet derivative of `y ↦ (cubeFaceProj N i b y : EuclideanSpace ℝ (Fin N))` is injective
everywhere. -/
theorem injective_fderiv_cubeFaceProj (N : ℕ) [NeZero N] (i : Fin N) (b : Bool)
    (y : EuclideanSpace ℝ (Fin (N - 1))) :
    Function.Injective
      (fderiv ℝ (fun z ↦ (cubeFaceProj N i b z : EuclideanSpace ℝ (Fin N))) y) := by
  change Function.Injective
    (fderiv ℝ (fun z ↦ (cubeFaceProj N i b z : EuclideanSpace ℝ (Fin N))) y).toLinearMap
  rw [← LinearMap.ker_eq_bot, ← not_ne_iff, ← LinearMap.normDet_eq_zero_iff_ker_ne_bot,
    normDet_cubeFaceProj]
  have hpos : 0 < ‖cubeFaceMap N i b y‖ := by linarith [cubeFaceMap_norm_ge_one i b y]
  exact pow_ne_zero N (inv_ne_zero hpos.ne')

end ProjectionAndJacobian

/-! ### 2. Null Boundaries, Disjointness, and Measurability -/

section MeasureAndDisjointness

private lemma uniformSphereMeasure_subspace_eq_zero {N : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (hW : W ≠ ⊤) :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N))
      (((↑) : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → EuclideanSpace ℝ (Fin N)) ⁻¹'
        (W : Set (EuclideanSpace ℝ (Fin N)))) = 0 := by
  rw [TauCeti.Probability.uniformSphereMeasure_def, smul_apply, smul_eq_mul]
  have hs_meas : MeasurableSet
      (((↑) : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → EuclideanSpace ℝ (Fin N)) ⁻¹'
        (W : Set (EuclideanSpace ℝ (Fin N)))) :=
    (Submodule.isClosed_of_finiteDimensional W).measurableSet.preimage measurable_subtype_coe
  rw [Measure.toSphere_apply' volume hs_meas]
  have hcone_sub : Ioo (0 : ℝ) 1 •
      (((↑) : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → EuclideanSpace ℝ (Fin N)) ''
        (((↑) : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → EuclideanSpace ℝ (Fin N)) ⁻¹'
          (W : Set (EuclideanSpace ℝ (Fin N))))) ⊆ (W : Set (EuclideanSpace ℝ (Fin N))) := by
    rintro _ ⟨r, -, x, ⟨u, hu, rfl⟩, rfl⟩
    exact W.smul_mem r hu
  have hvol0 : volume (Ioo (0 : ℝ) 1 •
      (((↑) : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → EuclideanSpace ℝ (Fin N)) ''
        (((↑) : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → EuclideanSpace ℝ (Fin N)) ⁻¹'
          (W : Set (EuclideanSpace ℝ (Fin N)))))) = 0 :=
    measure_mono_null hcone_sub (Measure.addHaar_submodule volume W hW)
  rw [hvol0, mul_zero, mul_zero]

/-- The union of the open projected hypercube faces covers $S^{N-1}$ up to a null set. -/
theorem sphere_sdiff_faces_null (N : ℕ) [NeZero N] :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N))
      ((⋃ i : Fin N, ⋃ b : Bool, cubeFaceProj N i b '' cubeFaceBox N)ᶜ) = 0 := by
  let F : Set (EuclideanSpace ℝ (Fin N)) :=
    {x | ∃ j k : Fin N, j ≠ k ∧ (x j = x k ∨ x j = -x k)}
  have hcompl_sub : (⋃ i : Fin N, ⋃ b : Bool, cubeFaceProj N i b '' cubeFaceBox N)ᶜ ⊆
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → EuclideanSpace ℝ (Fin N)) ⁻¹' F := by
    intro u hu
    rw [mem_compl_iff, mem_iUnion] at hu
    push Not at hu
    obtain ⟨i, _, hi_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N))
      (fun k ↦ |u.1 k|) ⟨0, Finset.mem_univ 0⟩
    have hui_pos : 0 < |u.1 i| := by
      by_contra hle
      have h0 : |u.1 i| = 0 := le_antisymm (not_lt.mp hle) (abs_nonneg _)
      exact ne_zero_of_mem_sphere one_ne_zero u (PiLp.ext fun k ↦
        abs_eq_zero.mp (le_antisymm ((hi_max k (Finset.mem_univ k)).trans_eq h0) (abs_nonneg _)))
    let b : Bool := decide (0 ≤ u.1 i)
    have hnot : ¬ ∃ y ∈ cubeFaceBox N, cubeFaceProj N i b y = u := by
      have hi_mem := hu i
      rw [mem_iUnion] at hi_mem
      push Not at hi_mem
      exact hi_mem b
    push Not at hnot
    let hN : (N - 1) + 1 = N := Nat.sub_add_cancel (NeZero.pos N)
    let i' : Fin ((N - 1) + 1) := Fin.cast hN.symm i
    let y : EuclideanSpace ℝ (Fin (N - 1)) :=
      WithLp.toLp 2 fun j ↦ |u.1 i|⁻¹ * u.1 (Fin.cast hN (i'.succAbove j))
    have hy_eq : cubeFaceProj N i b y = u := by
      apply Subtype.ext
      have hcf : cubeFaceMap N i b y = |u.1 i|⁻¹ • u.1 := by
        ext k
        rcases eq_or_ne k i with rfl | hki
        · rw [cubeFaceMap_apply_self, PiLp.smul_apply, smul_eq_mul]
          dsimp only [b]
          by_cases hs : 0 ≤ u.1 k
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (decide_eq_true hs) h),
              abs_of_nonneg hs, inv_mul_cancel₀ (by linarith [abs_of_nonneg hs])]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by simp [hs])),
              abs_of_neg (lt_of_not_ge hs), inv_neg, neg_mul,
              inv_mul_cancel₀ (lt_of_not_ge hs).ne]
        · have hk : Fin.cast hN.symm k ≠ i' :=
            fun h ↦ hki (Fin.ext (by simpa [i'] using congrArg Fin.val h))
          obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hk
          have hk_eq : Fin.cast hN (i'.succAbove j) = k := by
            ext; simpa using congrArg Fin.val hj
          have happly := cubeFaceMap_apply_succAbove (N := N) i b y j
          change cubeFaceMap N i b y (Fin.cast hN (i'.succAbove j)) = y j at happly
          rw [hk_eq] at happly
          rw [happly, PiLp.smul_apply, smul_eq_mul]
          change |u.1 i|⁻¹ * u.1 (Fin.cast hN (i'.succAbove j)) = |u.1 i|⁻¹ * u.1 k
          rw [hk_eq]
      rw [cubeFaceProj_coe, hcf, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hui_pos.le),
        norm_eq_of_mem_sphere u, mul_one, inv_inv, smul_smul, mul_inv_cancel₀ hui_pos.ne', one_smul]
    have hnot_y : ¬ y ∈ cubeFaceBox N := fun hy ↦ hnot y hy hy_eq
    rw [mem_cubeFaceBox] at hnot_y
    push Not at hnot_y
    obtain ⟨j, hj⟩ := hnot_y
    let k : Fin N := Fin.cast hN (i'.succAbove j)
    have hki : k ≠ i := by
      intro h
      apply Fin.succAbove_ne i' j
      exact Fin.ext (by simpa [i', k] using congrArg Fin.val h)
    have hyk : |y j| = |u.1 k| / |u.1 i| := by
      dsimp [y, k]; rw [abs_mul, abs_of_pos (inv_pos.mpr hui_pos)]; ring
    have hle1 : |y j| ≤ 1 := by
      rw [hyk, div_le_one hui_pos]; exact hi_max k (Finset.mem_univ k)
    have hge1 : 1 ≤ |y j| := by
      by_cases hy0 : y j ≤ -1
      · linarith [neg_le_abs (y j)]
      · have hge : 1 ≤ y j := by
          by_contra hlt
          exact hj ⟨by linarith, by linarith⟩
        exact hge.trans (le_abs_self _)
    have heq1 : |y j| = 1 := le_antisymm hle1 hge1
    rw [hyk, div_eq_one_iff_eq hui_pos.ne'] at heq1
    exact ⟨k, i, hki, abs_eq_abs.mp heq1⟩
  have hF_sub : (((↑) : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → EuclideanSpace ℝ (Fin N)) ⁻¹' F) ⊆
      ⋃ p : {p : Fin N × Fin N // p.1 ≠ p.2},
        (((↑) : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → EuclideanSpace ℝ (Fin N)) ⁻¹'
          ({x | x p.1.1 = x p.1.2} : Set (EuclideanSpace ℝ (Fin N)))) ∪
        (((↑) : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → EuclideanSpace ℝ (Fin N)) ⁻¹'
          ({x | x p.1.1 = -x p.1.2} : Set (EuclideanSpace ℝ (Fin N)))) := by
    intro u ⟨j, k, hjk, h⟩
    rw [mem_iUnion]
    exact ⟨⟨(j, k), hjk⟩, h⟩
  have hnull_iUnion : TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N))
      (⋃ p : {p : Fin N × Fin N // p.1 ≠ p.2},
        (((↑) : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → EuclideanSpace ℝ (Fin N)) ⁻¹'
          ({x | x p.1.1 = x p.1.2} : Set (EuclideanSpace ℝ (Fin N)))) ∪
        (((↑) : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → EuclideanSpace ℝ (Fin N)) ⁻¹'
          ({x | x p.1.1 = -x p.1.2} : Set (EuclideanSpace ℝ (Fin N))))) = 0 := by
    refine measure_iUnion_null fun ⟨⟨j, k⟩, hjk⟩ ↦ measure_union_null ?_ ?_
    · let W : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
        LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ) j - EuclideanSpace.projₗ (𝕜 := ℝ) k)
      have hW_ne : W ≠ ⊤ := by
        intro htop
        have hmem : EuclideanSpace.single j (1 : ℝ) ∈ W := htop ▸ Submodule.mem_top
        simp [W, hjk.symm] at hmem
      have hW_eq : ({x : EuclideanSpace ℝ (Fin N) | x j = x k} : Set _) = W := by
        ext x; simp [W, sub_eq_zero]
      rw [hW_eq]
      exact uniformSphereMeasure_subspace_eq_zero W hW_ne
    · let W : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
        LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ) j + EuclideanSpace.projₗ (𝕜 := ℝ) k)
      have hW_ne : W ≠ ⊤ := by
        intro htop
        have hmem : EuclideanSpace.single j (1 : ℝ) ∈ W := htop ▸ Submodule.mem_top
        simp [W, hjk.symm] at hmem
      have hW_eq : ({x : EuclideanSpace ℝ (Fin N) | x j = -x k} : Set _) = W := by
        ext x; simp [W, eq_neg_iff_add_eq_zero]
      rw [hW_eq]
      exact uniformSphereMeasure_subspace_eq_zero W hW_ne
  exact measure_mono_null (hcompl_sub.trans hF_sub) hnull_iUnion

/-- Distinct open hypercube faces have disjoint radial projections on $S^{N-1}$. -/
theorem pairwiseDisjoint_cubeFaceProj_face (N : ℕ) [NeZero N] :
    Pairwise (fun p₁ p₂ : Fin N × Bool ↦
      Disjoint (cubeFaceProj N p₁.1 p₁.2 '' cubeFaceBox N)
        (cubeFaceProj N p₂.1 p₂.2 '' cubeFaceBox N)) := by
  rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ hne
  rw [Set.disjoint_left]
  rintro u ⟨y₁, hy₁, hu₁⟩ ⟨y₂, hy₂, hu₂⟩
  have hu₁' : u.1 = ‖cubeFaceMap N i₁ b₁ y₁‖⁻¹ • cubeFaceMap N i₁ b₁ y₁ := by
    rw [← hu₁, cubeFaceProj_coe]
  have hu₂' : u.1 = ‖cubeFaceMap N i₂ b₂ y₂‖⁻¹ • cubeFaceMap N i₂ b₂ y₂ := by
    rw [← hu₂, cubeFaceProj_coe]
  have hpos₁ : 0 < ‖cubeFaceMap N i₁ b₁ y₁‖ := by linarith [cubeFaceMap_norm_ge_one i₁ b₁ y₁]
  have hpos₂ : 0 < ‖cubeFaceMap N i₂ b₂ y₂‖ := by linarith [cubeFaceMap_norm_ge_one i₂ b₂ y₂]
  have h1_max : ∀ k : Fin N, k ≠ i₁ → |u.1 k| < |u.1 i₁| := by
    intro k hk
    rw [hu₁', PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul,
      cubeFaceMap_apply_self]
    have hs1 : |(if b₁ then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
    rw [hs1, mul_one]
    have hk_abs : |(cubeFaceMap N i₁ b₁ y₁) k| < 1 := by
      let hN : (N - 1) + 1 = N := Nat.sub_add_cancel (NeZero.pos N)
      let i' : Fin ((N - 1) + 1) := Fin.cast hN.symm i₁
      have hk' : Fin.cast hN.symm k ≠ i' :=
        fun h ↦ hk (Fin.ext (by simpa [i'] using congrArg Fin.val h))
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hk'
      have hk_eq : Fin.cast hN (i'.succAbove j) = k := by
        ext; simpa using congrArg Fin.val hj
      have hc := cubeFaceMap_apply_succAbove (N := N) i₁ b₁ y₁ j
      change cubeFaceMap N i₁ b₁ y₁ (Fin.cast hN (i'.succAbove j)) = y₁ j at hc
      rw [hk_eq] at hc
      rw [hc]
      exact abs_lt.mpr (mem_cubeFaceBox.mp hy₁ j)
    simpa using mul_lt_mul_of_pos_left hk_abs (abs_pos.mpr (inv_ne_zero hpos₁.ne'))
  have h2_max : ∀ k : Fin N, k ≠ i₂ → |u.1 k| < |u.1 i₂| := by
    intro k hk
    rw [hu₂', PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul,
      cubeFaceMap_apply_self]
    have hs2 : |(if b₂ then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
    rw [hs2, mul_one]
    have hk_abs : |(cubeFaceMap N i₂ b₂ y₂) k| < 1 := by
      let hN : (N - 1) + 1 = N := Nat.sub_add_cancel (NeZero.pos N)
      let i' : Fin ((N - 1) + 1) := Fin.cast hN.symm i₂
      have hk' : Fin.cast hN.symm k ≠ i' :=
        fun h ↦ hk (Fin.ext (by simpa [i'] using congrArg Fin.val h))
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hk'
      have hk_eq : Fin.cast hN (i'.succAbove j) = k := by
        ext; simpa using congrArg Fin.val hj
      have hc := cubeFaceMap_apply_succAbove (N := N) i₂ b₂ y₂ j
      change cubeFaceMap N i₂ b₂ y₂ (Fin.cast hN (i'.succAbove j)) = y₂ j at hc
      rw [hk_eq] at hc
      rw [hc]
      exact abs_lt.mpr (mem_cubeFaceBox.mp hy₂ j)
    simpa using mul_lt_mul_of_pos_left hk_abs (abs_pos.mpr (inv_ne_zero hpos₂.ne'))
  have hi_eq : i₁ = i₂ := by
    by_contra hi
    have hlt1 := h1_max i₂ (Ne.symm hi)
    have hlt2 := h2_max i₁ hi
    linarith
  subst hi_eq
  have hb_ne : b₁ ≠ b₂ := fun hb ↦ hne (Prod.ext rfl hb)
  have hu₁_i : u.1 i₁ = ‖cubeFaceMap N i₁ b₁ y₁‖⁻¹ * (if b₁ then 1 else -1) := by
    rw [hu₁', PiLp.smul_apply, smul_eq_mul, cubeFaceMap_apply_self]
  have hu₂_i : u.1 i₁ = ‖cubeFaceMap N i₁ b₂ y₂‖⁻¹ * (if b₂ then 1 else -1) := by
    rw [hu₂', PiLp.smul_apply, smul_eq_mul, cubeFaceMap_apply_self]
  have hinv1 : 0 < ‖cubeFaceMap N i₁ b₁ y₁‖⁻¹ := inv_pos.mpr hpos₁
  have hinv2 : 0 < ‖cubeFaceMap N i₁ b₂ y₂‖⁻¹ := inv_pos.mpr hpos₂
  cases b₁ <;> cases b₂
  · exact absurd rfl hb_ne
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one] at hu₁_i hu₂_i
    linarith [hu₁_i, hu₂_i, hinv1, hinv2]
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one] at hu₁_i hu₂_i
    linarith [hu₁_i, hu₂_i, hinv1, hinv2]
  · exact absurd rfl hb_ne

/-- Distinct grid subcubes on any face and sign have disjoint radial projections on $S^{N-1}$. -/
theorem pairwiseDisjoint_cubeFaceProj_image (N s : ℕ) [NeZero N] [NeZero s] :
    Pairwise (fun idx₁ idx₂ : Fin N × Bool × (Fin (N - 1) → Fin s) ↦
      Disjoint (cubeFaceProj N idx₁.1 idx₁.2.1 '' cubeSubBox (N := N) idx₁.2.2)
        (cubeFaceProj N idx₂.1 idx₂.2.1 '' cubeSubBox (N := N) idx₂.2.2)) := by
  rintro ⟨i₁, b₁, g₁⟩ ⟨i₂, b₂, g₂⟩ hne
  by_cases hface : (i₁, b₁) = (i₂, b₂)
  · cases hface
    have hg : g₁ ≠ g₂ := fun h ↦ hne (by simp [h])
    rw [Set.disjoint_left]
    rintro u ⟨y₁, hy₁, hu₁⟩ ⟨y₂, hy₂, hu₂⟩
    exact Set.disjoint_left.mp (pairwiseDisjoint_cubeSubBox hg) hy₁
      ((cubeFaceProj_injective N i₁ b₁ (hu₁.trans hu₂.symm)) ▸ hy₂)
  · exact (pairwiseDisjoint_cubeFaceProj_face N hface).mono
      (image_mono (cubeSubBox_subset_cubeFaceBox g₁))
      (image_mono (cubeSubBox_subset_cubeFaceBox g₂))

private lemma measurableSet_cubeFaceProj_image_box (N : ℕ) [NeZero N] (i : Fin N) (b : Bool)
    (lo hi : Fin (N - 1) → ℝ) :
    MeasurableSet
      (cubeFaceProj N i b ''
        {y : EuclideanSpace ℝ (Fin (N - 1)) | ∀ j, y j ∈ Ioo (lo j) (hi j)}) := by
  let openBox : Set (EuclideanSpace ℝ (Fin (N - 1))) := {y | ∀ j, y j ∈ Ioo (lo j) (hi j)}
  let closedBox : ℕ → Set (EuclideanSpace ℝ (Fin (N - 1))) := fun n ↦
    {y | ∀ j, y j ∈ Icc (lo j + 1 / ((n : ℝ) + 1)) (hi j - 1 / ((n : ℝ) + 1))}
  have hunion : openBox = ⋃ n : ℕ, closedBox n := by
    ext y
    simp only [openBox, closedBox, mem_ofPred_eq, mem_iUnion, mem_Ioo, mem_Icc]
    constructor
    · intro hy
      have hex : ∀ j : Fin (N - 1), ∃ n : ℕ,
          lo j + 1 / ((n : ℝ) + 1) ≤ y j ∧ y j ≤ hi j - 1 / ((n : ℝ) + 1) := fun j ↦ by
        obtain ⟨n, hn⟩ :=
          exists_nat_one_div_lt (lt_min (sub_pos.mpr (hy j).1) (sub_pos.mpr (hy j).2))
        refine ⟨n, ?_, ?_⟩
        · linarith [lt_of_lt_of_le hn (min_le_left _ _)]
        · linarith [lt_of_lt_of_le hn (min_le_right _ _)]
      choose fn hfn using hex
      let n : ℕ := Finset.univ.sup fn
      refine ⟨n, fun j ↦ ?_⟩
      have hle : (fn j : ℝ) + 1 ≤ (n : ℝ) + 1 := by
        exact_mod_cast Nat.succ_le_succ (Finset.le_sup (Finset.mem_univ j))
      have hinv : 1 / ((n : ℝ) + 1) ≤ 1 / ((fn j : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hle
      exact ⟨by linarith [(hfn j).1], by linarith [(hfn j).2]⟩
    · rintro ⟨n, hn⟩ j
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact ⟨by linarith [(hn j).1], by linarith [(hn j).2]⟩
  change MeasurableSet (cubeFaceProj N i b '' openBox)
  rw [hunion, image_iUnion]
  refine MeasurableSet.iUnion fun n ↦ ?_
  have hcompact : IsCompact (closedBox n) := by
    let P : Set (Fin (N - 1) → ℝ) :=
      Set.univ.pi fun j ↦ Icc (lo j + 1 / ((n : ℝ) + 1)) (hi j - 1 / ((n : ℝ) + 1))
    have hP_cpt : IsCompact P := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have himg : closedBox n = WithLp.toLp 2 '' P := by
      ext y
      simp only [closedBox, P, mem_ofPred_eq, mem_image, mem_pi, mem_univ, true_implies]
      refine ⟨fun hy ↦ ⟨WithLp.ofLp y, hy, rfl⟩, ?_⟩
      rintro ⟨x, hx, rfl⟩
      exact hx
    rw [himg]
    exact hP_cpt.image (PiLp.continuous_toLp 2 _)
  exact (hcompact.image (cubeFaceProj_continuous N i b)).isClosed.measurableSet

/-- Each projected subcube `cubeFaceProj N i b '' cubeSubBox g` is measurable on $S^{N-1}$. -/
theorem measurableSet_cubeFaceProj_image_cubeSubBox {N s : ℕ} [NeZero N] (i : Fin N) (b : Bool)
    (g : Fin (N - 1) → Fin s) :
    MeasurableSet (cubeFaceProj N i b '' cubeSubBox (N := N) g) := by
  simpa only [cubeSubBox_def] using measurableSet_cubeFaceProj_image_box N i b
    (fun j ↦ cubedGridCoord s (g j) - 1 / s) (fun j ↦ cubedGridCoord s (g j) + 1 / s)

/-- Each projected face `cubeFaceProj N i b '' cubeFaceBox N` is measurable on $S^{N-1}$. -/
theorem measurableSet_cubeFaceProj_image_cubeFaceBox (N : ℕ) [NeZero N] (i : Fin N) (b : Bool) :
    MeasurableSet (cubeFaceProj N i b '' cubeFaceBox N) := by
  simpa only [cubeFaceBox_def] using measurableSet_cubeFaceProj_image_box N i b
    (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ))

end MeasureAndDisjointness

/-! ### 3. Surface Change-of-Variables Formula -/

section ChangeOfVariables

private lemma uniformSphereMeasure_toSphere_factor (N : ℕ) [NeZero N] :
    ((volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere univ)⁻¹ =
      ENNReal.ofReal (TauCeti.roundSphereVolume (N - 1))⁻¹ := by
  rw [TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin]
  have hcast : (N : ℝ) = ((N - 1 : ℕ) : ℝ) + 1 := by
    have h := Nat.sub_add_cancel (NeZero.pos N)
    exact_mod_cast h.symm
  rw [hcast, ← TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma (N - 1),
    ENNReal.ofReal_inv_of_pos (TauCeti.roundSphereVolume_pos (N - 1))]

private lemma toSphere_restrict_eq_map_withDensity (N : ℕ) [NeZero N] (i : Fin N) (b : Bool)
    {s : Set (EuclideanSpace ℝ (Fin (N - 1)))} (hs : MeasurableSet s) :
    ((volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere).restrict (cubeFaceProj N i b '' s) =
      (((volume : Measure (EuclideanSpace ℝ (Fin (N - 1)))).restrict s).withDensity
        (fun y ↦ ENNReal.ofReal (‖cubeFaceMap N i b y‖⁻¹ ^ N))).map (cubeFaceProj N i b) := by
  let G := cubeFaceProj N i b
  let F : EuclideanSpace ℝ (Fin (N - 1)) → EuclideanSpace ℝ (Fin N) :=
    fun y ↦ (G y : EuclideanSpace ℝ (Fin N))
  have hG_cont : Continuous G := cubeFaceProj_continuous N i b
  have hG_inj : Function.Injective G := cubeFaceProj_injective N i b
  have hF_inj : Function.Injective F := Subtype.coe_injective.comp hG_inj
  have hemb : MeasurableEmbedding ((↑) : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 →
      EuclideanSpace ℝ (Fin N)) := MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet
  have hF_diff : ∀ y ∈ s, DifferentiableAt ℝ F y := fun y _ ↦
    (cubeFaceProj_hasFDerivAt N i b y).differentiableAt
  have hF_inj_deriv : ∀ y ∈ s, Function.Injective (fderiv ℝ F y) := fun y _ ↦
    injective_fderiv_cubeFaceProj N i b y
  ext T hT
  rw [Measure.restrict_apply hT, Measure.map_apply hG_cont.measurable hT,
    withDensity_apply _ (hG_cont.measurable hT)]
  rw [TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure, hemb.comap_apply]
  have himage : ((↑) : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → EuclideanSpace ℝ (Fin N)) ''
      (T ∩ (G '' s)) = F '' (s ∩ G ⁻¹' T) := by
    ext x
    simp only [mem_image, mem_inter_iff, mem_preimage, F]
    constructor
    · rintro ⟨u, ⟨huT, y, hys, rfl⟩, rfl⟩
      exact ⟨y, ⟨hys, huT⟩, rfl⟩
    · rintro ⟨y, ⟨hys, huT⟩, rfl⟩
      exact ⟨G y, ⟨huT, y, hys, rfl⟩, rfl⟩
  rw [himage]
  have hsT : MeasurableSet (s ∩ G ⁻¹' T) := hs.inter (hG_cont.measurable hT)
  have harea := MeasureTheory.lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image
    hsT (fun y hy ↦ hF_diff y hy.1) (fun y hy ↦ hF_inj_deriv y hy.1) (hF_inj.injOn)
  rw [finrank_euclideanSpace_fin] at harea ⊢
  rw [← harea]
  have hcongr : ∫⁻ y in s ∩ G ⁻¹' T, ENNReal.ofReal (fderiv ℝ F y).normDet =
      ∫⁻ y in G ⁻¹' T, ENNReal.ofReal (‖cubeFaceMap N i b y‖⁻¹ ^ N)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (N - 1)))).restrict s := by
    rw [setLIntegral_congr_fun hsT (fun y _ ↦ by rw [normDet_cubeFaceProj])]
    rw [Measure.restrict_restrict (hG_cont.measurable hT), inter_comm]
  exact hcongr

private lemma uniformSphereMeasure_cubeFaceProj_image_eq (N : ℕ) [NeZero N] (i : Fin N) (b : Bool)
    {s : Set (EuclideanSpace ℝ (Fin (N - 1)))} (hs : MeasurableSet s) :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N)) (cubeFaceProj N i b '' s) =
      ENNReal.ofReal (TauCeti.roundSphereVolume (N - 1))⁻¹ *
        ∫⁻ y in s, ENNReal.ofReal (‖cubeFaceMap N i b y‖⁻¹ ^ N) := by
  rw [TauCeti.Probability.uniformSphereMeasure_def, smul_apply, smul_eq_mul,
    uniformSphereMeasure_toSphere_factor]
  congr 1
  have h1 := congrArg (fun μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin N)) 1) ↦ μ univ)
    (toSphere_restrict_eq_map_withDensity N i b hs)
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Measure.map_apply (cubeFaceProj_continuous N i b).measurable MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h1
  exact h1

/-- Surface integral of a continuous function over a single projected subcube on $S^{N-1}$ equals
the weighted Euclidean integral over `cubeSubBox g`. -/
theorem setIntegral_cubeSubBox {N s : ℕ} [NeZero N] (i : Fin N) (b : Bool)
    (g : Fin (N - 1) → Fin s) {f : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ}
    (hf : Continuous f) :
    ∫ x in cubeFaceProj N i b '' cubeSubBox (N := N) g, f x
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N)) =
      (TauCeti.roundSphereVolume (N - 1))⁻¹ *
        ∫ y in cubeSubBox (N := N) g,
          f (cubeFaceProj N i b y) * ‖cubeFaceMap N i b y‖⁻¹ ^ N := by
  have hB_meas : MeasurableSet (cubeSubBox (N := N) g) := measurableSet_cubeSubBox g
  have hG_cont : Continuous (cubeFaceProj N i b) := cubeFaceProj_continuous N i b
  have hmap_cont : Continuous (fun y ↦ ‖cubeFaceMap N i b y‖⁻¹ ^ N) := by
    have hmap : Continuous (cubeFaceMap N i b) := by
      have heq : cubeFaceMap N i b = fun y ↦
          (if b then (1 : ℝ) else -1) • EuclideanSpace.single i 1 + cubeFaceEmbedCLM N i y :=
        funext (cubeFaceMap_eq N i b)
      rw [heq]
      exact continuous_const.add (cubeFaceEmbedCLM N i).continuous
    exact (hmap.norm.inv₀ fun y ↦ norm_ne_zero_iff.mpr (cubeFaceMap_ne_zero i b y)).pow N
  let w : EuclideanSpace ℝ (Fin (N - 1)) → ℝ≥0 := fun y ↦
    ⟨‖cubeFaceMap N i b y‖⁻¹ ^ N, pow_nonneg (inv_nonneg.mpr (norm_nonneg _)) N⟩
  have hw_meas : Measurable w := hmap_cont.measurable.subtype_mk
  have hw_coe : (fun y ↦ ENNReal.ofReal (‖cubeFaceMap N i b y‖⁻¹ ^ N)) = fun y ↦ (w y : ℝ≥0∞) := by
    ext y
    exact ENNReal.ofReal_eq_coe_nnreal (pow_nonneg (inv_nonneg.mpr (norm_nonneg _)) N)
  rw [TauCeti.Probability.uniformSphereMeasure_def, Measure.restrict_smul, integral_smul_measure,
    uniformSphereMeasure_toSphere_factor,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (TauCeti.roundSphereVolume_pos (N - 1)).le),
    smul_eq_mul]
  congr 1
  rw [toSphere_restrict_eq_map_withDensity N i b hB_meas, hw_coe,
    integral_map hG_cont.aemeasurable hf.aestronglyMeasurable,
    ← restrict_withDensity hB_meas,
    setIntegral_withDensity_eq_setIntegral_smul hw_meas (fun y ↦ f (cubeFaceProj N i b y)) hB_meas]
  refine setIntegral_congr_fun hB_meas fun y _ ↦ ?_
  rw [NNReal.smul_def, smul_eq_mul, mul_comm]
  rfl

/-- Total spherical integral of a continuous function on $S^{N-1}$ equals the sum over all $2N$
faces and $s^{N-1}$ subcubes of the exact Jacobian-weighted Euclidean integrals. -/
theorem integral_uniformSphereMeasure_eq_sum_cubeSubBox {N s : ℕ} [NeZero N] [NeZero s]
    {f : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ} (hf : Continuous f) :
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, f x
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N)) =
      (TauCeti.roundSphereVolume (N - 1))⁻¹ *
        ∑ idx : Fin N × Bool × (Fin (N - 1) → Fin s),
          ∫ y in cubeSubBox (N := N) idx.2.2,
            f (cubeFaceProj N idx.1 idx.2.1 y) * ‖cubeFaceMap N idx.1 idx.2.1 y‖⁻¹ ^ N := by
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N))
  let S : Fin N × Bool × (Fin (N - 1) → Fin s) → Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :=
    fun idx ↦ cubeFaceProj N idx.1 idx.2.1 '' cubeSubBox (N := N) idx.2.2
  have hcompl_null : μ ((⋃ idx, S idx)ᶜ) = 0 := by
    have hsub : (⋃ idx, S idx)ᶜ ⊆
        (⋃ i : Fin N, ⋃ b : Bool, cubeFaceProj N i b '' cubeFaceBox N)ᶜ ∪
        ⋃ i : Fin N, ⋃ b : Bool, cubeFaceProj N i b ''
          (cubeFaceBox N \ ⋃ g : Fin (N - 1) → Fin s, cubeSubBox (N := N) g) := by
      intro u hu
      by_cases hfaces : u ∈ ⋃ i : Fin N, ⋃ b : Bool, cubeFaceProj N i b '' cubeFaceBox N
      · right
        rw [mem_iUnion] at hfaces ⊢
        obtain ⟨i, hi⟩ := hfaces
        rw [mem_iUnion] at hi
        obtain ⟨b, y, hy, rfl⟩ := hi
        refine ⟨i, mem_iUnion.mpr ⟨b, y, ⟨hy, fun hgu ↦ hu ?_⟩, rfl⟩⟩
        rw [mem_iUnion] at hgu
        obtain ⟨g, hg⟩ := hgu
        exact mem_iUnion.mpr ⟨(i, b, g), y, hg, rfl⟩
      · exact Or.inl hfaces
    refine measure_mono_null hsub (measure_union_null (sphere_sdiff_faces_null N) ?_)
    refine measure_iUnion_null fun i ↦ measure_iUnion_null fun b ↦ ?_
    have hdiff_meas : MeasurableSet
        (cubeFaceBox N \ ⋃ g : Fin (N - 1) → Fin s, cubeSubBox (N := N) g) :=
      (measurableSet_cubeFaceBox N).diff (MeasurableSet.iUnion measurableSet_cubeSubBox)
    rw [uniformSphereMeasure_cubeFaceProj_image_eq N i b hdiff_meas]
    have hset0 : ∫⁻ y in cubeFaceBox N \ ⋃ g : Fin (N - 1) → Fin s, cubeSubBox (N := N) g,
        ENNReal.ofReal (‖cubeFaceMap N i b y‖⁻¹ ^ N) = 0 := by
      rw [Measure.restrict_eq_zero.mpr (cubeFaceBox_sdiff_iUnion_cubeSubBox_null (N := N) (s := s)),
        lintegral_zero_measure]
    rw [hset0, mul_zero]
  have huniv_ae : (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)) =ᵐ[μ] ⋃ idx, S idx :=
    Filter.eventually_iff_exists_mem.mpr ⟨⋃ idx, S idx, mem_ae_iff.mpr hcompl_null,
      fun x hx ↦ by simp [hx]⟩
  have hf_int : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmeas : ∀ idx ∈ (Finset.univ : Finset (Fin N × Bool × (Fin (N - 1) → Fin s))),
      MeasurableSet (S idx) := fun idx _ ↦
    measurableSet_cubeFaceProj_image_cubeSubBox idx.1 idx.2.1 idx.2.2
  have hdisj : Set.Pairwise (Finset.univ : Finset (Fin N × Bool × (Fin (N - 1) → Fin s)))
      (Function.onFun Disjoint S) := fun _ _ _ _ hab ↦
    pairwiseDisjoint_cubeFaceProj_image N s hab
  have hbi : ⋃ idx ∈ (Finset.univ : Finset (Fin N × Bool × (Fin (N - 1) → Fin s))), S idx =
      ⋃ idx, S idx := by ext x; simp
  calc ∫ x : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, f x ∂μ
      = ∫ x in Set.univ, f x ∂μ := (setIntegral_univ).symm
    _ = ∫ x in ⋃ idx, S idx, f x ∂μ := by rw [Measure.restrict_congr_set huniv_ae]
    _ = ∫ x in ⋃ idx ∈ (Finset.univ : Finset _), S idx, f x ∂μ := by rw [hbi]
    _ = ∑ idx, ∫ x in S idx, f x ∂μ :=
        integral_biUnion_finset Finset.univ hmeas hdisj fun idx _ ↦ hf_int.integrableOn
    _ = ∑ idx : Fin N × Bool × (Fin (N - 1) → Fin s), (TauCeti.roundSphereVolume (N - 1))⁻¹ *
          ∫ y in cubeSubBox (N := N) idx.2.2,
            f (cubeFaceProj N idx.1 idx.2.1 y) * ‖cubeFaceMap N idx.1 idx.2.1 y‖⁻¹ ^ N := by
        refine Finset.sum_congr rfl fun idx _ ↦ setIntegral_cubeSubBox idx.1 idx.2.1 idx.2.2 hf
    _ = (TauCeti.roundSphereVolume (N - 1))⁻¹ *
          ∑ idx : Fin N × Bool × (Fin (N - 1) → Fin s), ∫ y in cubeSubBox (N := N) idx.2.2,
            f (cubeFaceProj N idx.1 idx.2.1 y) * ‖cubeFaceMap N idx.1 idx.2.1 y‖⁻¹ ^ N :=
        (Finset.mul_sum _ _ _).symm

end ChangeOfVariables

end Papers.arxiv_2308_01753

end
