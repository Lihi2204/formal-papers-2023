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

public import PaperLib.Geometry.Convex.JohnUniqueness
public import PaperLib.Geometry.Convex.Zonoid.EllipsoidSandwich
public import Papers.arxiv_2304_12839.Background

/-!
# Centered Ellipsoids, Gauss Curvature, and Support-Gradient Ellipsoid Rigidity

Constructs origin-centered ellipsoids `Papers.«arxiv-2304.12839».ellipsoidOfPosDef` from symmetric
positive definite linear operators on `EuclideanSpace ℝ (Fin (n + 1))`, computes their support
gradients, spherical squared-support gradients, `IsC2Plus` strict convexity, and exact Gauss
curvature $\mathcal{K}(x) = h(x)^{n+2} / \det S$, proves the support-gradient characterization of
centered and unimodular ellipsoids used in the Jörgens--Calabi--Pogorelov theorem
(`arXiv:2304.12839`, lines `198`--`201`, `258`--`259`, `313`--`320`), and exhibits a concrete
non-spherical unimodular ellipsoid solving $\mathcal{K} = h^{n+2}$ (`1 ≤ n`).

## Main declarations

- **Centered ellipsoid construction & regularity**:
  `Papers.«arxiv-2304.12839».ellipsoidOfPosDef`,
  `Papers.«arxiv-2304.12839».ellipsoidOfPosDef_def`,
  `Papers.«arxiv-2304.12839».innerSupportFun_ellipsoidOfPosDef`,
  `Papers.«arxiv-2304.12839».det_pos_of_isSymmetric_of_pos`,
  `Papers.«arxiv-2304.12839».isEllipsoid_ellipsoidOfPosDef`,
  `Papers.«arxiv-2304.12839».isOriginEllipsoid_ellipsoidOfPosDef`,
  `Papers.«arxiv-2304.12839».isOriginSymmetric_ellipsoidOfPosDef`,
  `Papers.«arxiv-2304.12839».zero_mem_interior_ellipsoidOfPosDef`,
  `Papers.«arxiv-2304.12839».contDiffOn_innerSupportFun_ellipsoidOfPosDef`,
  `Papers.«arxiv-2304.12839».isC2Plus_ellipsoidOfPosDef`.
- **Support gradient, spherical gradient & Gauss curvature**:
  `Papers.«arxiv-2304.12839».inner_gradient_ellipsoidOfPosDef_eq`,
  `Papers.«arxiv-2304.12839».sphereTangentEquiv_mgradient_innerSupportFun_sq_ellipsoidOfPosDef`,
  `Papers.«arxiv-2304.12839».gaussCurvature_ellipsoidOfPosDef`.
- **Ellipsoid rigidity & non-spherical unimodular witness**:
  `Papers.«arxiv-2304.12839».isEllipsoid_of_forall_exists_inner_gradient_eq`,
  `Papers.«arxiv-2304.12839».isEllipsoid_of_forall_ambient_exists_inner_gradient_eq`,
  `Papers.«arxiv-2304.12839».isUnimodularEllipsoid_of_forall_exists_inner_gradient_eq`,
  `Papers.«arxiv-2304.12839».exists_unimodular_ellipsoid_not_ball`.

## Source correspondence

Corresponds to `main.tex`:
- Section 3 (`lines 198`--`201` and `lines 258`--`259`): `ellipsoidOfPosDef`,
  `inner_gradient_ellipsoidOfPosDef_eq`,
  `sphereTangentEquiv_mgradient_innerSupportFun_sq_ellipsoidOfPosDef`.
- Section 1 (`\label{Calabi}`, lines `83`--`85`) & Section 4 (`lines 313`--`320`):
  `gaussCurvature_ellipsoidOfPosDef`,
  `isEllipsoid_of_forall_exists_inner_gradient_eq`,
  `isUnimodularEllipsoid_of_forall_exists_inner_gradient_eq`,
  `exists_unimodular_ellipsoid_not_ball`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_12839

open Filter Manifold Metric Module Set Topology
open scoped BigOperators ContDiff Gradient InnerProductSpace Manifold Matrix

open _root_.ConvexBody

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### Private ambient and operator helpers -/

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

private lemma isSymmetric_constr_orthonormal {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : OrthonormalBasis ι ℝ E) (d : ι → ℝ) :
    (b.toBasis.constr ℝ (fun i ↦ d i • b i)).IsSymmetric := fun x y ↦ by
  let f := b.toBasis.constr ℝ (fun i ↦ d i • b i)
  have hf (i : ι) : f (b i) = d i • b i := Module.Basis.constr_basis b.toBasis ℝ _ i
  change ⟪f x, y⟫_ℝ = ⟪x, f y⟫_ℝ
  conv_lhs => rw [← b.sum_repr' x, ← b.sum_repr' y]
  conv_rhs => rw [← b.sum_repr' x, ← b.sum_repr' y]
  simp_rw [map_sum, map_smul, hf, smul_smul, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij; ring
  · rw [b.orthonormal.2 hij]; ring

end Helpers

/-! ### Section 1: Centered ellipsoids from symmetric positive definite operators -/

section EllipsoidConstruction

variable {n : ℕ} {S : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))}

private def posDefSqrt (hS_sym : S.IsSymmetric) (hS_pos : ∀ v : Euc n, v ≠ 0 → 0 < ⟪v, S v⟫_ℝ) :
    {A : Euc n ≃ₗ[ℝ] Euc n // A.toLinearMap.IsSymmetric ∧ ∀ x : Euc n, ⟪x, S x⟫_ℝ = ‖A x‖ ^ 2} := by
  let b := hS_sym.eigenvectorBasis (rfl : Module.finrank ℝ (Euc n) = Module.finrank ℝ (Euc n))
  let lam := hS_sym.eigenvalues (rfl : Module.finrank ℝ (Euc n) = Module.finrank ℝ (Euc n))
  have hlam_pos (i : Fin (Module.finrank ℝ (Euc n))) : 0 < lam i := by
    have h := hS_pos (b i) (b.toBasis.ne_zero i)
    rwa [hS_sym.apply_eigenvectorBasis rfl i, real_inner_smul_right, real_inner_self_eq_norm_sq,
      b.orthonormal.1 i, one_pow, mul_one] at h
  let f : Euc n →ₗ[ℝ] Euc n := b.toBasis.constr ℝ (fun i ↦ Real.sqrt (lam i) • b i)
  let g : Euc n →ₗ[ℝ] Euc n := b.toBasis.constr ℝ (fun i ↦ (Real.sqrt (lam i))⁻¹ • b i)
  have hfg : f ∘ₗ g = LinearMap.id := b.toBasis.ext fun i ↦ by
    change f (g (b.toBasis i)) = b.toBasis i
    rw [Module.Basis.constr_basis, OrthonormalBasis.coe_toBasis, map_smul]
    change (Real.sqrt (lam i))⁻¹ • f (b.toBasis i) = b i
    rw [Module.Basis.constr_basis, smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hlam_pos i)).ne',
      one_smul]
  have hgf : g ∘ₗ f = LinearMap.id := b.toBasis.ext fun i ↦ by
    change g (f (b.toBasis i)) = b.toBasis i
    rw [Module.Basis.constr_basis, OrthonormalBasis.coe_toBasis, map_smul]
    change Real.sqrt (lam i) • g (b.toBasis i) = b i
    rw [Module.Basis.constr_basis, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hlam_pos i)).ne',
      one_smul]
  let A : Euc n ≃ₗ[ℝ] Euc n := LinearEquiv.ofLinearMap f g hfg hgf
  have hA_basis (i : Fin (Module.finrank ℝ (Euc n))) : A (b i) = Real.sqrt (lam i) • b i :=
    Module.Basis.constr_basis b.toBasis ℝ _ i
  have hA_sym : A.toLinearMap.IsSymmetric :=
    isSymmetric_constr_orthonormal b (fun i ↦ Real.sqrt (lam i))
  have hA_sq : f ∘ₗ f = S := b.toBasis.ext fun i ↦ by
    change A (A (b i)) = S (b i)
    rw [hA_basis, map_smul, hA_basis, smul_smul, Real.mul_self_sqrt (hlam_pos i).le]
    exact (hS_sym.apply_eigenvectorBasis rfl i).symm
  refine ⟨A, hA_sym, fun x ↦ ?_⟩
  have hsymx : ⟪x, f (f x)⟫_ℝ = ⟪A x, A x⟫_ℝ := (hA_sym x (A x)).symm
  rw [← hA_sq, LinearMap.comp_apply, hsymx, real_inner_self_eq_norm_sq]

/-- Any symmetric strictly positive definite operator on `ℝ^{n+1}` has strictly positive
determinant. -/
theorem det_pos_of_isSymmetric_of_pos (hS_sym : S.IsSymmetric)
    (hS_pos : ∀ v : EuclideanSpace ℝ (Fin (n + 1)), v ≠ 0 → 0 < ⟪v, S v⟫_ℝ) :
    0 < LinearMap.det S := by
  obtain ⟨A, hA_sym, hA_sq⟩ := posDefSqrt hS_sym hS_pos
  have hS_eq : S = A.toLinearMap ∘ₗ A.toLinearMap := LinearMap.ext fun u ↦ by
    apply ext_inner_right ℝ; intro v
    have h1 := hA_sq (u + v); have h2 := hA_sq u; have h3 := hA_sq v
    have h4 : ⟪A.toLinearMap (A.toLinearMap u), v⟫_ℝ = ⟪A u, A v⟫_ℝ := hA_sym (A u) v
    have h5 := hS_sym u v; have h6 := real_inner_comm (S u) v
    simp only [map_add, inner_add_left, inner_add_right, norm_add_sq_real] at h1
    rw [LinearMap.comp_apply]; linarith
  rw [hS_eq, LinearMap.det_comp]
  exact mul_self_pos.mpr (LinearEquiv.isUnit_det' A).ne_zero

/-- The origin-centered ellipsoid `ConvexBody` associated with symmetric positive definite `S`,
with support function $h_E(x) = \sqrt{\langle x, S x\rangle}$. -/
def ellipsoidOfPosDef (hS_sym : S.IsSymmetric)
    (hS_pos : ∀ v : EuclideanSpace ℝ (Fin (n + 1)), v ≠ 0 → 0 < ⟪v, S v⟫_ℝ) :
    ConvexBody (EuclideanSpace ℝ (Fin (n + 1))) :=
  ofInnerSupportFun (fun x ↦ Real.sqrt ⟪x, S x⟫_ℝ)
    (fun x c hc ↦ by
      obtain ⟨A, -, hA_sq⟩ := posDefSqrt hS_sym hS_pos
      rw [hA_sq (c • x), hA_sq x, map_smul, norm_smul, Real.norm_of_nonneg hc,
        Real.sqrt_sq (mul_nonneg hc (norm_nonneg _)), Real.sqrt_sq (norm_nonneg _)])
    (fun x y ↦ by
      obtain ⟨A, -, hA_sq⟩ := posDefSqrt hS_sym hS_pos
      rw [hA_sq (x + y), hA_sq x, hA_sq y, Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), map_add]
      exact norm_add_le (A x) (A y))

/-- Underlying carrier characterization of `ellipsoidOfPosDef`. -/
theorem ellipsoidOfPosDef_def (hS_sym : S.IsSymmetric)
    (hS_pos : ∀ v : EuclideanSpace ℝ (Fin (n + 1)), v ≠ 0 → 0 < ⟪v, S v⟫_ℝ) :
    ((ellipsoidOfPosDef hS_sym hS_pos : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
        Set (EuclideanSpace ℝ (Fin (n + 1)))) = {y | ∀ v, ⟪y, v⟫_ℝ ≤ Real.sqrt ⟪v, S v⟫_ℝ} := by
  rw [ellipsoidOfPosDef, coe_ofInnerSupportFun]

/-- The inner support function of `ellipsoidOfPosDef hS_sym hS_pos` is `Real.sqrt ⟪x, S x⟫_ℝ`. -/
@[simp, grind =]
theorem innerSupportFun_ellipsoidOfPosDef (hS_sym : S.IsSymmetric)
    (hS_pos : ∀ v : EuclideanSpace ℝ (Fin (n + 1)), v ≠ 0 → 0 < ⟪v, S v⟫_ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (ellipsoidOfPosDef hS_sym hS_pos).innerSupportFun x = Real.sqrt ⟪x, S x⟫_ℝ := by
  rw [ellipsoidOfPosDef, innerSupportFun_ofInnerSupportFun]

private lemma coe_ellipsoidOfPosDef_eq_image (hS_sym : S.IsSymmetric)
    (hS_pos : ∀ v : Euc n, v ≠ 0 → 0 < ⟪v, S v⟫_ℝ) :
    ((ellipsoidOfPosDef hS_sym hS_pos : ConvexBody (Euc n)) : Set (Euc n)) =
      (posDefSqrt hS_sym hS_pos).1 '' Metric.closedBall 0 1 := by
  let A := (posDefSqrt hS_sym hS_pos).1
  have hA_sym : ∀ u v : Euc n, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ := (posDefSqrt hS_sym hS_pos).2.1
  have hA_sq : ∀ x, ⟪x, S x⟫_ℝ = ‖A x‖ ^ 2 := (posDefSqrt hS_sym hS_pos).2.2
  rw [ellipsoidOfPosDef_def]; ext y
  simp only [Set.mem_ofPred_eq, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
  constructor
  · intro hy; refine ⟨A.symm y, ?_, A.apply_symm_apply y⟩; set u : Euc n := A.symm y
    by_cases hu0 : u = 0
    · simp [hu0]
    · have hle := hy (A.symm u)
      have hrhs : Real.sqrt ⟪A.symm u, S (A.symm u)⟫_ℝ = ‖u‖ := by
        rw [hA_sq, A.apply_symm_apply, Real.sqrt_sq (norm_nonneg _)]
      have hlhs : ⟪y, A.symm u⟫_ℝ = ‖u‖ ^ 2 := by
        rw [← A.apply_symm_apply y, hA_sym u (A.symm u), A.apply_symm_apply,
          real_inner_self_eq_norm_sq]
      rw [hlhs, hrhs] at hle; nlinarith [norm_pos_iff.mpr hu0]
  · rintro ⟨z, hz, rfl⟩ v; rw [hA_sq, Real.sqrt_sq (norm_nonneg _), hA_sym z v]
    exact (real_inner_le_norm z (A v)).trans (mul_le_of_le_one_left (norm_nonneg _) hz)

/-- The underlying set of `ellipsoidOfPosDef hS_sym hS_pos` satisfies `Convex.IsEllipsoid`. -/
theorem isEllipsoid_ellipsoidOfPosDef (hS_sym : S.IsSymmetric)
    (hS_pos : ∀ v : EuclideanSpace ℝ (Fin (n + 1)), v ≠ 0 → 0 < ⟪v, S v⟫_ℝ) :
    Convex.IsEllipsoid
      ((ellipsoidOfPosDef hS_sym hS_pos : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
        Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  rw [coe_ellipsoidOfPosDef_eq_image, Convex.isEllipsoid_iff_exists_linearEquiv_add]
  exact ⟨(posDefSqrt hS_sym hS_pos).1, 0, by simp⟩

/-- `ellipsoidOfPosDef hS_sym hS_pos` satisfies `ConvexBody.IsOriginEllipsoid`. -/
theorem isOriginEllipsoid_ellipsoidOfPosDef (hS_sym : S.IsSymmetric)
    (hS_pos : ∀ v : EuclideanSpace ℝ (Fin (n + 1)), v ≠ 0 → 0 < ⟪v, S v⟫_ℝ) :
    (ellipsoidOfPosDef hS_sym hS_pos).IsOriginEllipsoid := by
  rw [ConvexBody.isOriginEllipsoid_iff_exists_isSelfAdjoint_innerSupportFun]
  exact ⟨S.toContinuousLinearMap,
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hS_sym,
    fun u hu ↦ by rw [LinearMap.coe_toContinuousLinearMap', real_inner_comm]; exact hS_pos u hu,
    fun u ↦ by rw [innerSupportFun_ellipsoidOfPosDef, LinearMap.coe_toContinuousLinearMap',
      real_inner_comm]⟩

/-- `ellipsoidOfPosDef hS_sym hS_pos` is origin-symmetric. -/
theorem isOriginSymmetric_ellipsoidOfPosDef (hS_sym : S.IsSymmetric)
    (hS_pos : ∀ v : EuclideanSpace ℝ (Fin (n + 1)), v ≠ 0 → 0 < ⟪v, S v⟫_ℝ) :
    (ellipsoidOfPosDef hS_sym hS_pos).IsOriginSymmetric := by
  rw [isOriginSymmetric_def, ellipsoidOfPosDef_def]
  intro x hx v; simpa [inner_neg_left, map_neg, inner_neg_right] using hx (-v)

/-- The origin lies in the interior of `ellipsoidOfPosDef hS_sym hS_pos`. -/
theorem zero_mem_interior_ellipsoidOfPosDef (hS_sym : S.IsSymmetric)
    (hS_pos : ∀ v : EuclideanSpace ℝ (Fin (n + 1)), v ≠ 0 → 0 < ⟪v, S v⟫_ℝ) :
    (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior ((ellipsoidOfPosDef hS_sym hS_pos : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
        Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  let A := (posDefSqrt hS_sym hS_pos).1.toContinuousLinearEquiv
  rw [coe_ellipsoidOfPosDef_eq_image,
    show ⇑(posDefSqrt hS_sym hS_pos).1 = ⇑A.toHomeomorph from rfl, ← Homeomorph.image_interior]
  exact ⟨0, by rw [mem_interior_iff_mem_nhds]; exact Metric.closedBall_mem_nhds 0 zero_lt_one,
    map_zero A⟩

/-- The inner support function of `ellipsoidOfPosDef hS_sym hS_pos` is `C^∞` on
$\mathbb{R}^{n+1} \setminus \{0\}$. -/
theorem contDiffOn_innerSupportFun_ellipsoidOfPosDef (hS_sym : S.IsSymmetric)
    (hS_pos : ∀ v : EuclideanSpace ℝ (Fin (n + 1)), v ≠ 0 → 0 < ⟪v, S v⟫_ℝ) :
    ContDiffOn ℝ ∞ (ellipsoidOfPosDef hS_sym hS_pos).innerSupportFun
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  have hquad : ContDiff ℝ ∞ (fun x : Euc n ↦ ⟪x, S x⟫_ℝ) :=
    (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := Euc n)).contDiff.comp
      (contDiff_id.prodMk S.toContinuousLinearMap.contDiff)
  rw [show (ellipsoidOfPosDef hS_sym hS_pos).innerSupportFun = fun x ↦ Real.sqrt ⟪x, S x⟫_ℝ from
    funext (innerSupportFun_ellipsoidOfPosDef hS_sym hS_pos)]
  exact fun x hx ↦
    ((Real.contDiffAt_sqrt (hS_pos x hx).ne').comp x hquad.contDiffAt).contDiffWithinAt

private lemma hasFDerivAt_quad_symm (hS_sym : S.IsSymmetric) (x : Euc n) :
    HasFDerivAt (fun z ↦ ⟪z, S z⟫_ℝ) ((2 : ℝ) • innerSL ℝ (S x)) x := by
  let L := S.toContinuousLinearMap
  have hcomp := ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := Euc n)).hasFDerivAt (x, S x)).comp x
    ((hasFDerivAt_id x).prodMk L.hasFDerivAt)
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  have hb : (((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := Euc n)).deriv (x, S x)) (w, S w)) =
      ⟪x, S w⟫_ℝ + ⟪w, S x⟫_ℝ := rfl
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    LinearMap.coe_toContinuousLinearMap', hb, smul_apply, innerSL_apply_apply, smul_eq_mul,
    ← hS_sym x w, real_inner_comm w (S x)]; ring

private lemma gradient_ellipsoidOfPosDef_eq (hS_sym : S.IsSymmetric)
    (hS_pos : ∀ v : Euc n, v ≠ 0 → 0 < ⟪v, S v⟫_ℝ) {x : Euc n} (hx : x ≠ 0) :
    gradient (ellipsoidOfPosDef hS_sym hS_pos).innerSupportFun x =
      ((ellipsoidOfPosDef hS_sym hS_pos).innerSupportFun x)⁻¹ • S x := by
  have hqx_pos : 0 < ⟪x, S x⟫_ℝ := hS_pos x hx
  have hd := (Real.hasDerivAt_sqrt hqx_pos.ne').comp_hasFDerivAt x (hasFDerivAt_quad_symm hS_sym x)
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
  rw [show (ellipsoidOfPosDef hS_sym hS_pos).innerSupportFun = fun z ↦ Real.sqrt ⟪z, S z⟫_ℝ from
    funext (innerSupportFun_ellipsoidOfPosDef hS_sym hS_pos)]
  refine hd.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [smul_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
    real_inner_smul_left, smul_eq_mul]; field_simp [(Real.sqrt_pos.mpr hqx_pos).ne']

private lemma fderiv_gradient_ellipsoidOfPosDef_apply (hS_sym : S.IsSymmetric)
    (hS_pos : ∀ v : Euc n, v ≠ 0 → 0 < ⟪v, S v⟫_ℝ) {x : Euc n} (hx : x ≠ 0) (w : Euc n) :
    fderiv ℝ (gradient (ellipsoidOfPosDef hS_sym hS_pos).innerSupportFun) x w =
      ((ellipsoidOfPosDef hS_sym hS_pos).innerSupportFun x)⁻¹ • S w -
        (((ellipsoidOfPosDef hS_sym hS_pos).innerSupportFun x) ^ 3)⁻¹ • (⟪S x, w⟫_ℝ • S x) := by
  let K := ellipsoidOfPosDef hS_sym hS_pos
  have hhx_pos : 0 < K.innerSupportFun x := by
    dsimp only [K]; rw [innerSupportFun_ellipsoidOfPosDef]; exact Real.sqrt_pos.mpr (hS_pos x hx)
  have hev : gradient K.innerSupportFun =ᶠ[𝓝 x] fun z : Euc n ↦ (K.innerSupportFun z)⁻¹ • S z := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx] with z hz using
      gradient_ellipsoidOfPosDef_eq hS_sym hS_pos hz
  have hh_fd : HasFDerivAt K.innerSupportFun ((K.innerSupportFun x)⁻¹ • innerSL ℝ (S x)) x := by
    have hd : DifferentiableAt ℝ K.innerSupportFun x :=
      ((contDiffOn_innerSupportFun_ellipsoidOfPosDef hS_sym hS_pos).contDiffAt
        (isClosed_singleton.isOpen_compl.mem_nhds hx)).differentiableAt (by simp)
    have hg := hd.hasGradientAt.hasFDerivAt
    rw [gradient_ellipsoidOfPosDef_eq hS_sym hS_pos hx] at hg
    refine hg.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    rw [InnerProductSpace.toDual_apply_apply, real_inner_smul_left, smul_apply, innerSL_apply_apply,
      smul_eq_mul]
  have hprod := ((hasDerivAt_inv hhx_pos.ne').comp_hasFDerivAt x hh_fd).smul
    S.toContinuousLinearMap.hasFDerivAt
  change HasFDerivAt (fun z : Euc n ↦ (K.innerSupportFun z)⁻¹ • S z) _ x at hprod
  change fderiv ℝ (gradient K.innerSupportFun) x w =
    (K.innerSupportFun x)⁻¹ • S w - ((K.innerSupportFun x) ^ 3)⁻¹ • (⟪S x, w⟫_ℝ • S x)
  rw [hev.fderiv_eq, hprod.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    LinearMap.coe_toContinuousLinearMap', Function.comp_apply, smul_eq_mul, smul_smul]
  have hscalar : -(K.innerSupportFun x ^ 2)⁻¹ * (K.innerSupportFun x)⁻¹ * ⟪S x, w⟫_ℝ =
      -((K.innerSupportFun x ^ 3)⁻¹ * ⟪S x, w⟫_ℝ) := by field_simp [hhx_pos.ne']
  have hsmul : (-(K.innerSupportFun x ^ 2)⁻¹ * (K.innerSupportFun x)⁻¹ * ⟪S x, w⟫_ℝ) • S x =
      -(((K.innerSupportFun x ^ 3)⁻¹ * ⟪S x, w⟫_ℝ) • S x) := by rw [hscalar, neg_smul]
  rw [hsmul]; abel

/-- Support-gradient relation $\langle Dh(x), v \rangle = \langle x / h(x), S v \rangle$ for the
centered ellipsoid associated with `S` at every $x \in \mathbb{S}^n$ and
$v \in \mathbb{R}^{n+1}$. -/
theorem inner_gradient_ellipsoidOfPosDef_eq (hS_sym : S.IsSymmetric)
    (hS_pos : ∀ v : EuclideanSpace ℝ (Fin (n + 1)), v ≠ 0 → 0 < ⟪v, S v⟫_ℝ)
    (v : EuclideanSpace ℝ (Fin (n + 1)))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ⟪gradient (ellipsoidOfPosDef hS_sym hS_pos).innerSupportFun x.1, v⟫_ℝ =
      ⟪((ellipsoidOfPosDef hS_sym hS_pos).innerSupportFun x.1)⁻¹ • x.1, S v⟫_ℝ := by
  rw [gradient_ellipsoidOfPosDef_eq hS_sym hS_pos (sphere_val_ne_zero x),
    real_inner_smul_left, real_inner_smul_left, hS_sym x.1 v]

/-- **Spherical gradient of the squared ellipsoid support function**: for the centered ellipsoid
associated with symmetric positive definite `S`,
$\frac{1}{2}\, d\iota_x(\bar{\nabla}(h_E^2)(x)) = S x - \langle x, S x\rangle x$ at every
$x \in \mathbb{S}^n$. -/
theorem sphereTangentEquiv_mgradient_innerSupportFun_sq_ellipsoidOfPosDef
    (hS_sym : S.IsSymmetric)
    (hS_pos : ∀ v : EuclideanSpace ℝ (Fin (n + 1)), v ≠ 0 → 0 < ⟪v, S v⟫_ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (1 / 2 : ℝ) •
        (TauCeti.sphereTangentEquiv x
          (TauCeti.Manifold.mgradient (𝓡 n)
            (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
              (ellipsoidOfPosDef hS_sym hS_pos).innerSupportFun y.1 ^ 2) x) :
          EuclideanSpace ℝ (Fin (n + 1))) =
      S x.1 - ⟪x.1, S x.1⟫_ℝ • x.1 := by
  let Q : Euc n → ℝ := fun z ↦ ⟪z, S z⟫_ℝ
  have hQ_eq : (fun y : Sph n ↦ (ellipsoidOfPosDef hS_sym hS_pos).innerSupportFun y.1 ^ 2) =
      Q ∘ Subtype.val := funext fun y ↦ by
    change (ellipsoidOfPosDef hS_sym hS_pos).innerSupportFun y.1 ^ 2 = ⟪y.1, S y.1⟫_ℝ
    rw [innerSupportFun_ellipsoidOfPosDef, Real.sq_sqrt (hS_pos y.1 (sphere_val_ne_zero y)).le]
  have hQ_grad : HasGradientAt Q ((2 : ℝ) • S x.1) x.1 := by
    refine hasGradientAt_iff_hasFDerivAt.mpr ?_
    refine (hasFDerivAt_quad_symm hS_sym x.1).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp [InnerProductSpace.toDual_apply_apply]
  have hproj : (ℝ ∙ x.1)ᗮ.starProjection ((2 : ℝ) • S x.1) =
      (2 : ℝ) • (S x.1 - ⟪x.1, S x.1⟫_ℝ • x.1) := by
    refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
    · rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_smul_right,
        inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere x, one_pow, mul_one, sub_self, mul_zero]
    · rw [smul_sub, sub_sub_cancel, Submodule.orthogonal_orthogonal, smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x.1)
  rw [hQ_eq, sphereTangentEquiv_mgradient_comp_coe hQ_grad.differentiableAt, hQ_grad.gradient,
    Submodule.coe_orthogonalProjectionOnto_apply, hproj, smul_smul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]

/-- Every `ellipsoidOfPosDef hS_sym hS_pos` is `C²_+`. -/
theorem isC2Plus_ellipsoidOfPosDef (hS_sym : S.IsSymmetric)
    (hS_pos : ∀ v : EuclideanSpace ℝ (Fin (n + 1)), v ≠ 0 → 0 < ⟪v, S v⟫_ℝ) :
    (ellipsoidOfPosDef hS_sym hS_pos).IsC2Plus := by
  let K := ellipsoidOfPosDef hS_sym hS_pos; let A := (posDefSqrt hS_sym hS_pos).1
  have hA_sq : ∀ z, ⟪z, S z⟫_ℝ = ‖A z‖ ^ 2 := (posDefSqrt hS_sym hS_pos).2.2
  have hS_inner (u v : Euc n) : ⟪S u, v⟫_ℝ = ⟪A u, A v⟫_ℝ := by
    have h1 := hA_sq (u + v); have h2 := hA_sq u; have h3 := hA_sq v
    have h4 := real_inner_comm (S u) v; have h5 := (hS_sym u v).symm
    simp only [map_add, inner_add_left, inner_add_right, norm_add_sq_real] at h1; linarith
  rw [isC2Plus_iff]
  refine ⟨(contDiffOn_innerSupportFun_ellipsoidOfPosDef hS_sym hS_pos).of_le (by simp),
    fun u w hw ↦ ?_⟩
  have hu_ne := sphere_val_ne_zero u
  have hhu_pos : 0 < K.innerSupportFun u.1 := by
    dsimp only [K]; rw [innerSupportFun_ellipsoidOfPosDef]
    exact Real.sqrt_pos.mpr (hS_pos u.1 hu_ne)
  have hhu_sq : K.innerSupportFun u.1 ^ 2 = ‖A u.1‖ ^ 2 := by
    dsimp only [K]
    rw [innerSupportFun_ellipsoidOfPosDef, Real.sq_sqrt (hS_pos u.1 hu_ne).le, hA_sq]
  rw [fderiv_gradient_ellipsoidOfPosDef_apply hS_sym hS_pos hu_ne w.1]
  change 0 < ⟪(K.innerSupportFun u.1)⁻¹ • S w.1 -
    (K.innerSupportFun u.1 ^ 3)⁻¹ • (⟪S u.1, w.1⟫_ℝ • S u.1), w.1⟫_ℝ
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    hS_inner u.1 w.1, hS_inner w.1 w.1, real_inner_self_eq_norm_sq]
  have hAu_ne : A u.1 ≠ 0 := A.map_ne_zero_iff.mpr hu_ne
  have hvec_ne : ⟪A u.1, A w.1⟫_ℝ • A u.1 - ‖A u.1‖ ^ 2 • A w.1 ≠ 0 := fun hzero ↦ by
    have hin := sub_eq_zero.mp hzero; rw [← map_smul, ← map_smul] at hin
    have hproj := congrArg (fun z : Euc n ↦ ⟪z, (w : Euc n)⟫_ℝ) (A.injective hin)
    simp only [real_inner_smul_left, real_inner_self_eq_norm_sq,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2, mul_zero] at hproj
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hAu_ne) ((mul_eq_zero.mp hproj.symm).resolve_right
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (Subtype.coe_ne_coe.mpr hw))))
  have hcs : 0 < ‖A u.1‖ ^ 2 * ‖A w.1‖ ^ 2 - ⟪A u.1, A w.1⟫_ℝ ^ 2 := by
    have hpos := pow_pos (norm_pos_iff.mpr hvec_ne) 2
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
      mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right] at hpos
    nlinarith [pow_pos (norm_pos_iff.mpr hAu_ne) 2]
  have hrew : (K.innerSupportFun u.1)⁻¹ * ‖A w.1‖ ^ 2 -
      (K.innerSupportFun u.1 ^ 3)⁻¹ * (⟪A u.1, A w.1⟫_ℝ * ⟪A u.1, A w.1⟫_ℝ) =
      (K.innerSupportFun u.1 ^ 3)⁻¹ * (‖A u.1‖ ^ 2 * ‖A w.1‖ ^ 2 - ⟪A u.1, A w.1⟫_ℝ ^ 2) := by
    field_simp [hhu_pos.ne']; rw [← hhu_sq]; ring
  rw [hrew]; exact mul_pos (inv_pos.mpr (pow_pos hhu_pos 3)) hcs

/-- **Gauss curvature of a centered ellipsoid**: $\mathcal{K}(x) = h(x)^{n+2} / \det S$ at every
$x \in \mathbb{S}^n$. -/
theorem gaussCurvature_ellipsoidOfPosDef (hS_sym : S.IsSymmetric)
    (hS_pos : ∀ v : EuclideanSpace ℝ (Fin (n + 1)), v ≠ 0 → 0 < ⟪v, S v⟫_ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (ellipsoidOfPosDef hS_sym hS_pos).gaussCurvature x =
      (ellipsoidOfPosDef hS_sym hS_pos).innerSupportFun x.1 ^ (n + 2) / LinearMap.det S := by
  let K := ellipsoidOfPosDef hS_sym hS_pos
  have hK : K.IsC2Plus := isC2Plus_ellipsoidOfPosDef hS_sym hS_pos
  have hK2 := (isC2Plus_iff.mp hK).1; have hx_ne := sphere_val_ne_zero x
  set h : ℝ := K.innerSupportFun x.1; have hqx_pos : 0 < ⟪x.1, S x.1⟫_ℝ := hS_pos x.1 hx_ne
  have hh_pos : 0 < h := by
    change 0 < (ellipsoidOfPosDef hS_sym hS_pos).innerSupportFun x.1
    rw [innerSupportFun_ellipsoidOfPosDef]; exact Real.sqrt_pos.mpr hqx_pos
  have hh_sq : ⟪x.1, S x.1⟫_ℝ = h ^ 2 := by
    change ⟪x.1, S x.1⟫_ℝ = (ellipsoidOfPosDef hS_sym hS_pos).innerSupportFun x.1 ^ 2
    rw [innerSupportFun_ellipsoidOfPosDef, Real.sq_sqrt hqx_pos.le]
  let T : Euc n →L[ℝ] Euc n := fderiv ℝ (gradient K.innerSupportFun) x.1
  have hblock := det_smulRight_add_eq_inner_mul_det_orth (norm_eq_of_mem_sphere x) (S x.1) T
    (inner_fderiv_gradient_symm hK2 hx_ne)
    (fderiv_gradient_self hK2 (fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc) hx_ne)
  rw [hh_sq, ← tangentialHessian_def] at hblock
  let φ : Euc n →ₗ[ℝ] ℝ := (innerSL ℝ (x.1 - (h ^ 3)⁻¹ • S x.1)).toLinearMap
  let R : Euc n →ₗ[ℝ] Euc n := h⁻¹ • LinearMap.id + LinearMap.toSpanSingleton ℝ (Euc n) x.1 ∘ₗ φ
  have hSR : S ∘ₗ R = ((innerSL ℝ x.1).smulRight (S x.1) + T).toLinearMap :=
    LinearMap.ext fun w ↦ by
      change S (h⁻¹ • w + ⟪x.1 - (h ^ 3)⁻¹ • S x.1, w⟫_ℝ • x.1) = ⟪x.1, w⟫_ℝ • S x.1 + T w
      rw [map_add, map_smul, map_smul, inner_sub_left, real_inner_smul_left,
        show T w = fderiv ℝ (gradient (ellipsoidOfPosDef hS_sym hS_pos).innerSupportFun) x.1 w
          from rfl, fderiv_gradient_ellipsoidOfPosDef_apply hS_sym hS_pos hx_ne w]
      change h⁻¹ • S w + (⟪x.1, w⟫_ℝ - (h ^ 3)⁻¹ * ⟪S x.1, w⟫_ℝ) • S x.1 =
        ⟪x.1, w⟫_ℝ • S x.1 + (h⁻¹ • S w - (h ^ 3)⁻¹ • (⟪S x.1, w⟫_ℝ • S x.1)); module
  let U : Submodule ℝ (Euc n) := ℝ ∙ x.1
  have hRx : R x.1 = x.1 := by
    change h⁻¹ • x.1 + ⟪x.1 - (h ^ 3)⁻¹ • S x.1, x.1⟫_ℝ • x.1 = x.1
    rw [inner_sub_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow,
      real_inner_smul_left, real_inner_comm x.1 (S x.1), hh_sq]
    have hscalar : h⁻¹ + (1 - (h ^ 3)⁻¹ * h ^ 2) = 1 := by field_simp [hh_pos.ne']; ring
    rw [← add_smul, hscalar, one_smul]
  have hU_inv : U ≤ U.comap R := fun u hu ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu; rw [Submodule.mem_comap, map_smul, hRx]
    exact Submodule.smul_mem U c (Submodule.mem_span_singleton_self x.1)
  have hR_rest : R.restrict hU_inv = LinearMap.id := LinearMap.ext fun ⟨u, hu⟩ ↦ Subtype.ext <| by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu; change R (c • x.1) = c • x.1
    rw [map_smul, hRx]
  have hR_quot : U.mapQ U R hU_inv = h⁻¹ • LinearMap.id := by
    refine Submodule.linearMap_qext U (LinearMap.ext fun w ↦ ?_)
    change U.mkQ (R w) = h⁻¹ • U.mkQ w
    rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    change (h⁻¹ • w + φ w • x.1) - h⁻¹ • w ∈ U; rw [add_sub_cancel_left]
    exact Submodule.smul_mem U (φ w) (Submodule.mem_span_singleton_self x.1)
  have hdim_quot : Module.finrank ℝ (Euc n ⧸ U) = n := by
    have hsum := Submodule.finrank_quotient_add_finrank U
    rw [finrank_span_singleton hx_ne, finrank_euclideanSpace_fin] at hsum; omega
  have hdet_eq : LinearMap.det S * (h⁻¹) ^ n =
      h ^ 2 * LinearMap.det (tangentialHessian K.innerSupportFun x.1) := by
    have hdet_R : LinearMap.det R = (h⁻¹) ^ n := by
      rw [LinearMap.det_eq_det_mul_det U R hU_inv, hR_rest, hR_quot, LinearMap.det_id, one_mul,
        LinearMap.det_smul, hdim_quot, LinearMap.det_id, mul_one]
    rw [← hdet_R, ← LinearMap.det_comp, hSR, hblock]
  rw [ConvexBody.gaussCurvature_def]
  have hdet_th :
      LinearMap.det (tangentialHessian K.innerSupportFun x.1) = LinearMap.det S / h ^ (n + 2) := by
    rw [eq_div_iff (pow_ne_zero (n + 2) hh_pos.ne')]
    calc LinearMap.det (tangentialHessian K.innerSupportFun x.1) * h ^ (n + 2)
        = (h ^ 2 * LinearMap.det (tangentialHessian K.innerSupportFun x.1)) * h ^ n := by ring
      _ = (LinearMap.det S * (h⁻¹) ^ n) * h ^ n := by rw [← hdet_eq]
      _ = LinearMap.det S := by
          rw [mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero n hh_pos.ne'), mul_one]
  rw [hdet_th, inv_div]

end EllipsoidConstruction

/-! ### Section 2: Support-gradient ellipsoid characterization and unimodular witness -/

section EllipsoidRigidity

variable {n : ℕ}

/-- **Centered ellipsoid characterization**: if `K` is `C²_+` with `0 ∈ interior K` and for every
unit vector $v \in \mathbb{S}^n$ there exists $w \in \mathbb{R}^{n+1}$ such that
$\langle Dh(x), v\rangle = \langle x / h(x), w\rangle$ on $\mathbb{S}^n$, then `K` is an
origin-symmetric ellipsoid `ellipsoidOfPosDef hS_sym hS_pos` for a symmetric positive definite
operator `S`. -/
theorem isEllipsoid_of_forall_exists_inner_gradient_eq
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hrel : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ∃ w : EuclideanSpace ℝ (Fin (n + 1)),
        ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          ⟪gradient K.innerSupportFun x.1, v.1⟫_ℝ = ⟪(K.innerSupportFun x.1)⁻¹ • x.1, w⟫_ℝ) :
    Convex.IsEllipsoid (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧ K.IsOriginSymmetric ∧
      ∃ (S : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
        (hS_sym : S.IsSymmetric)
        (hS_pos : ∀ v : EuclideanSpace ℝ (Fin (n + 1)), v ≠ 0 → 0 < ⟪v, S v⟫_ℝ),
        K = ellipsoidOfPosDef hS_sym hS_pos ∧
          ∀ z : EuclideanSpace ℝ (Fin (n + 1)), K.innerSupportFun z = Real.sqrt ⟪z, S z⟫_ℝ := by
  have hK2 := (isC2Plus_iff.mp hK).1
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let ub (i : Fin (n + 1)) : Sph n := ⟨b i, mem_sphere_zero_iff_norm.mpr (b.orthonormal.1 i)⟩
  choose w hw using hrel
  let M : Euc n →ₗ[ℝ] Euc n := b.toBasis.constr ℝ (fun i ↦ w (ub i))
  have hM_eq (x : Sph n) (v : Euc n) :
      ⟪gradient K.innerSupportFun x.1, v⟫_ℝ = ⟪(K.innerSupportFun x.1)⁻¹ • x.1, M v⟫_ℝ := by
    let L₁ : Euc n →ₗ[ℝ] ℝ := (innerSL ℝ (gradient K.innerSupportFun x.1)).toLinearMap
    let L₂ : Euc n →ₗ[ℝ] ℝ := (innerSL ℝ ((K.innerSupportFun x.1)⁻¹ • x.1)).toLinearMap ∘ₗ M
    have hL : L₁ = L₂ := b.toBasis.ext fun i ↦ by
      change ⟪gradient K.innerSupportFun x.1, b.toBasis i⟫_ℝ =
        ⟪(K.innerSupportFun x.1)⁻¹ • x.1, M (b.toBasis i)⟫_ℝ
      simpa [M, ub] using hw (ub i) x
    exact DFunLike.congr_fun hL v
  have hquad_sphere (x : Sph n) : ⟪x.1, M x.1⟫_ℝ = K.innerSupportFun x.1 ^ 2 := by
    have hself := hM_eq x x.1
    rw [inner_gradient_self_eq hK2 (fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc)
      (sphere_val_ne_zero x), real_inner_smul_left] at hself
    field_simp [(innerSupportFun_pos_of_zero_mem_interior h0 x).ne'] at hself; linarith
  let S : Euc n →ₗ[ℝ] Euc n := (2⁻¹ : ℝ) • (M + LinearMap.adjoint M)
  have hS_sym : S.IsSymmetric := fun u v ↦ by
    simp only [S, LinearMap.smul_apply, LinearMap.add_apply, real_inner_smul_left,
      real_inner_smul_right, inner_add_left, inner_add_right, LinearMap.adjoint_inner_left,
      LinearMap.adjoint_inner_right]; ring
  have hS_quad (z : Euc n) : ⟪z, S z⟫_ℝ = ⟪z, M z⟫_ℝ := by
    simp only [S, LinearMap.smul_apply, LinearMap.add_apply, real_inner_smul_right,
      inner_add_right, LinearMap.adjoint_inner_right, real_inner_comm (M z) z]; ring
  have hS_pos : ∀ z : Euc n, z ≠ 0 → 0 < ⟪z, S z⟫_ℝ := fun z hz ↦ by
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz; conv_rhs => rw [← norm_smul_unitDir hz]
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, hS_quad, hquad_sphere (unitDir hz)]
    exact mul_pos hz_pos
      (mul_pos hz_pos (pow_pos (innerSupportFun_pos_of_zero_mem_interior h0 (unitDir hz)) 2))
  have hsupp_eq (z : Euc n) : K.innerSupportFun z = Real.sqrt ⟪z, S z⟫_ℝ := by
    by_cases hz : z = 0
    · subst hz; simp [innerSupportFun_zero]
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hhz_nonneg : 0 ≤ K.innerSupportFun z := by
        rw [← norm_smul_unitDir hz, K.innerSupportFun_smul_of_nonneg _ hz_pos.le]
        exact mul_nonneg hz_pos.le (innerSupportFun_pos_of_zero_mem_interior h0 (unitDir hz)).le
      have hsq : ⟪z, S z⟫_ℝ = K.innerSupportFun z ^ 2 := by
        conv_lhs => rw [← norm_smul_unitDir hz]
        rw [map_smul, real_inner_smul_left, real_inner_smul_right, hS_quad,
          hquad_sphere (unitDir hz)]
        conv_rhs => rw [← norm_smul_unitDir hz]
        rw [K.innerSupportFun_smul_of_nonneg _ hz_pos.le]; ring
      rw [hsq, Real.sqrt_sq hhz_nonneg]
  have hK_ell : K = ellipsoidOfPosDef hS_sym hS_pos := by
    rw [eq_iff_innerSupportFun_eq]; ext z; rw [hsupp_eq, innerSupportFun_ellipsoidOfPosDef]
  refine ⟨?_, ?_, S, hS_sym, hS_pos, hK_ell, hsupp_eq⟩
  · rw [hK_ell]; exact isEllipsoid_ellipsoidOfPosDef hS_sym hS_pos
  · rw [hK_ell]; exact isOriginSymmetric_ellipsoidOfPosDef hS_sym hS_pos

/-- Ambient-vector corollary of `isEllipsoid_of_forall_exists_inner_gradient_eq` when the
linear relation $\langle Dh(x), v\rangle = \langle x / h(x), w\rangle$ is given for all
$v \in \mathbb{R}^{n+1}$. -/
theorem isEllipsoid_of_forall_ambient_exists_inner_gradient_eq
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hrel : ∀ v : EuclideanSpace ℝ (Fin (n + 1)), ∃ w : EuclideanSpace ℝ (Fin (n + 1)),
      ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        ⟪gradient K.innerSupportFun x.1, v⟫_ℝ = ⟪(K.innerSupportFun x.1)⁻¹ • x.1, w⟫_ℝ) :
    Convex.IsEllipsoid (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧ K.IsOriginSymmetric ∧
      ∃ (S : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
        (hS_sym : S.IsSymmetric)
        (hS_pos : ∀ v : EuclideanSpace ℝ (Fin (n + 1)), v ≠ 0 → 0 < ⟪v, S v⟫_ℝ),
        K = ellipsoidOfPosDef hS_sym hS_pos ∧
          ∀ z : EuclideanSpace ℝ (Fin (n + 1)), K.innerSupportFun z = Real.sqrt ⟪z, S z⟫_ℝ :=
  isEllipsoid_of_forall_exists_inner_gradient_eq hK h0 (fun v ↦ hrel v.1)

/-- **Unimodular ellipsoid characterization**: if `K` satisfies the hypotheses of
`isEllipsoid_of_forall_exists_inner_gradient_eq` and additionally solves
$\mathcal{K} = h^{n+2}$ on $\mathbb{S}^n$, then `K = ellipsoidOfPosDef hS_sym hS_pos` with
$\det S = 1$. -/
theorem isUnimodularEllipsoid_of_forall_exists_inner_gradient_eq
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hcurv : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      K.gaussCurvature x = K.innerSupportFun x.1 ^ (n + 2))
    (hrel : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ∃ w : EuclideanSpace ℝ (Fin (n + 1)),
        ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          ⟪gradient K.innerSupportFun x.1, v.1⟫_ℝ = ⟪(K.innerSupportFun x.1)⁻¹ • x.1, w⟫_ℝ) :
    Convex.IsEllipsoid (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧ K.IsOriginSymmetric ∧
      ∃ (S : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
        (hS_sym : S.IsSymmetric)
        (hS_pos : ∀ v : EuclideanSpace ℝ (Fin (n + 1)), v ≠ 0 → 0 < ⟪v, S v⟫_ℝ),
        LinearMap.det S = 1 ∧ K = ellipsoidOfPosDef hS_sym hS_pos ∧
          ∀ z : EuclideanSpace ℝ (Fin (n + 1)), K.innerSupportFun z = Real.sqrt ⟪z, S z⟫_ℝ := by
  obtain ⟨hell, hsym, S, hS_sym, hS_pos, hK_eq, hsupp_eq⟩ :=
    isEllipsoid_of_forall_exists_inner_gradient_eq hK h0 hrel
  refine ⟨hell, hsym, S, hS_sym, hS_pos, ?_, hK_eq, hsupp_eq⟩
  let x₀ := northPole n
  have hh_ne : (ellipsoidOfPosDef hS_sym hS_pos).innerSupportFun x₀.1 ^ (n + 2) ≠ 0 := by
    rw [← hK_eq]
    exact pow_ne_zero (n + 2) (innerSupportFun_pos_of_zero_mem_interior h0 x₀).ne'
  have hdet_ne : LinearMap.det S ≠ 0 := (det_pos_of_isSymmetric_of_pos hS_sym hS_pos).ne'
  have heq := hcurv x₀
  rw [hK_eq, gaussCurvature_ellipsoidOfPosDef hS_sym hS_pos x₀, div_eq_iff hdet_ne] at heq
  exact mul_left_cancel₀ hh_ne (heq.symm.trans (mul_one _).symm)

/-- **Non-spherical unimodular ellipsoid witness (`1 ≤ n`)**: an origin-symmetric `C^∞_+` ellipsoid
with `0 ∈ interior K` solving `K.gaussCurvature x = K.innerSupportFun x.1 ^ (n + 2)` on
$\mathbb{S}^n$ that is not an Euclidean ball of any radius. -/
theorem exists_unimodular_ellipsoid_not_ball (hn : 1 ≤ n) :
    ∃ K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))),
      K.IsC2Plus ∧
        ContDiffOn ℝ ∞ K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
        (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
          interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
        K.IsOriginSymmetric ∧
        Convex.IsEllipsoid (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
        (∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          K.gaussCurvature x = K.innerSupportFun x.1 ^ (n + 2)) ∧
        ¬ ∃ r : ℝ, 0 < r ∧
          (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) = Metric.closedBall 0 r := by
  let i₀ : Fin (n + 1) := ⟨0, by omega⟩; let i₁ : Fin (n + 1) := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
  let d : Fin (n + 1) → ℝ := fun i ↦ if i = i₀ then 4 else if i = i₁ then 1 / 4 else 1
  have hd_pos (i : Fin (n + 1)) : 0 < d i := by dsimp only [d]; split_ifs <;> norm_num
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let S : Euc n →ₗ[ℝ] Euc n := Matrix.toLin b.toBasis b.toBasis (Matrix.diagonal d)
  have hS_basis (i : Fin (n + 1)) : S (b i) = d i • b i := by
    change Matrix.toLin b.toBasis b.toBasis (Matrix.diagonal d) (b.toBasis i) = d i • b.toBasis i
    rw [Matrix.toLin_self, Finset.sum_eq_single i]
    · simp
    · intro j _ hj; rw [Matrix.diagonal_apply_ne _ hj, zero_smul]
    · intro h; exact (h (Finset.mem_univ i)).elim
  have hS_constr : S = b.toBasis.constr ℝ (fun i ↦ d i • b i) := b.toBasis.ext fun i ↦ by
    rw [OrthonormalBasis.coe_toBasis, hS_basis i]
    exact (Module.Basis.constr_basis b.toBasis ℝ (fun j ↦ d j • b j) i).symm
  have hS_sym : S.IsSymmetric := hS_constr ▸ isSymmetric_constr_orthonormal b d
  have hS_pos : ∀ v : Euc n, v ≠ 0 → 0 < ⟪v, S v⟫_ℝ := fun v hv ↦ by
    have hex : ∃ k : Fin (n + 1), ⟪b k, v⟫_ℝ ≠ 0 := by
      by_contra hall; push Not at hall; refine hv ?_; rw [← b.sum_repr' v]; simp [hall]
    obtain ⟨k, hk⟩ := hex
    have hquad : ⟪v, S v⟫_ℝ = ∑ i : Fin (n + 1), d i * ⟪b i, v⟫_ℝ ^ 2 := by
      conv_lhs => rw [← b.sum_repr' v]
      simp_rw [map_sum, map_smul, hS_basis, smul_smul, sum_inner, inner_sum, real_inner_smul_left,
        real_inner_smul_right]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i]; ring
      · intro j _ hj; rw [b.orthonormal.2 hj.symm, mul_zero, mul_zero]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [hquad]
    exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hd_pos i).le (sq_nonneg _))
      ⟨k, Finset.mem_univ k, mul_pos (hd_pos k) (sq_pos_of_ne_zero hk)⟩
  have hdet_S : LinearMap.det S = 1 := by
    rw [← LinearMap.det_toMatrix b.toBasis, LinearMap.toMatrix_toLin, Matrix.det_diagonal]
    have hmem₀ : i₀ ∈ (Finset.univ : Finset (Fin (n + 1))) := Finset.mem_univ i₀
    have hmem₁ : i₁ ∈ (Finset.univ : Finset (Fin (n + 1))).erase i₀ :=
      Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ i₁⟩
    rw [← Finset.mul_prod_erase _ _ hmem₀, ← Finset.mul_prod_erase _ _ hmem₁]
    have hrest : ∏ j ∈ ((Finset.univ : Finset (Fin (n + 1))).erase i₀).erase i₁, d j = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        simp [d, (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1, (Finset.mem_erase.mp hj).1]
    rw [hrest]; simp [d, hi₀₁.symm]
  let K := ellipsoidOfPosDef hS_sym hS_pos
  refine ⟨K, isC2Plus_ellipsoidOfPosDef hS_sym hS_pos,
    contDiffOn_innerSupportFun_ellipsoidOfPosDef hS_sym hS_pos,
    zero_mem_interior_ellipsoidOfPosDef hS_sym hS_pos,
    isOriginSymmetric_ellipsoidOfPosDef hS_sym hS_pos,
    isEllipsoid_ellipsoidOfPosDef hS_sym hS_pos,
    fun x ↦ by rw [gaussCurvature_ellipsoidOfPosDef hS_sym hS_pos x, hdet_S, div_one], ?_⟩
  rintro ⟨r, hr, hball⟩
  have hK_ball : K = ConvexBody.closedBall (0 : Euc n) r hr.le :=
    SetLike.coe_injective (by rw [coe_closedBall, hball])
  have h0_val : K.innerSupportFun (b i₀) = 2 := by
    dsimp only [K]; rw [innerSupportFun_ellipsoidOfPosDef, hS_basis, real_inner_smul_right,
      real_inner_self_eq_norm_sq, b.orthonormal.1 i₀]
    simp only [d, ↓reduceIte, one_pow, mul_one]
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1_val : K.innerSupportFun (b i₁) = 1 / 2 := by
    dsimp only [K]; rw [innerSupportFun_ellipsoidOfPosDef, hS_basis, real_inner_smul_right,
      real_inner_self_eq_norm_sq, b.orthonormal.1 i₁]
    simp only [d, hi₀₁.symm, ↓reduceIte, one_pow, mul_one]
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hb_ball (i : Fin (n + 1)) : K.innerSupportFun (b i) = r := by
    rw [hK_ball, innerSupportFun_eq_supportFun_toDual, supportFun_closedBall]
    simp [InnerProductSpace.toDual_apply_apply, b.orthonormal.1 i]
  linarith [h0_val.symm.trans (hb_ball i₀), h1_val.symm.trans (hb_ball i₁)]

end EllipsoidRigidity

end Papers.arxiv_2304_12839
