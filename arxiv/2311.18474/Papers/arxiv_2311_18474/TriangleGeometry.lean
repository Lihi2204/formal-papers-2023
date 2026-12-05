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

public import PaperLib.Geometry.DiscreteConformal.Surface
public import PaperLib.Geometry.Euclidean.OrientedTriangleArea
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Euclidean Triangle Geometry, Barycentric Interpolation, and Cotangent Derivatives

This module develops 3D cross-product identities on `EuclideanGeometry.euclideanCross`, unsigned
Euclidean triangle area `triArea` (via `Affine.simplexVol`), barycentric interpolation,
opposite-edge cotangents, the single-triangle conformal inequality, and area/cotangent Fréchet
derivatives used in Hessian-based spherical conformal parameterization on closed triangulated
surfaces.

## Main declarations

* `inner_euclideanCross_comm`, `inner_euclideanCross_euclideanCross`,
  `euclideanCross_euclideanCross`, `euclideanCross_euclideanCross_left`,
  `euclideanCross_specialOrthogonalGroup`, `hasFDerivAt_euclideanCross`,
  `orthogonalLinearIsometry`, `rotateMap`, `vertexMatrix`:
  algebraic, $O(3)/\mathrm{SO}(3)$, and Fréchet derivative identities for
  `EuclideanGeometry.euclideanCross`, together with vertex coordinate matrices.
* `triArea`, `IsNonDegenerateTri`, `baryRatioI`, `baryRatioJ`, `baryRatioK`, `baryInterp`:
  unsigned Euclidean triangle area via `Affine.simplexVol`, $S_3$ and $O(3)$ invariance,
  non-degeneracy equivalence with affine independence, and unsigned barycentric coordinates.
* `triCotOpp`, `triDirichletEnergy`, `triArea_eq_cot_sum`, `triArea_le_triDirichletEnergy`,
  `triArea_eq_triDirichletEnergy_iff_cot`: opposite-edge cotangent, its trigonometric bridge,
  the three-cotangent area identity, and single-triangle conformal energy non-negativity with
  similarity characterization.
* `triAreaGradI`, `triCotOppGradI`, `triCotOppGradJ`, `triCotOppGradK`,
  `hasFDerivAt_triArea_first`, `hasFDerivAt_triCotOpp_second`, `triCotOppGrad_offDiag_identity`,
  `triCotOppGrad_diag_identity`: Fréchet derivatives of single-triangle area and cotangents,
  translation-sum vanishing, and bilinear Hessian identities.

## Source correspondence

Corresponds to `arXiv:2311.18474v1`, Section 3 (`\label{sec:Hessian}`):
* `\label{eq:bary}`: `baryRatioI`, `baryRatioJ`, `baryRatioK`, `baryInterp`, and
  `baryInterp_eq_of_convex`.
* `\label{eq:3cotf}`, `\label{lemma:Af}` (triangle core): `triCotOpp`, `triArea_eq_cot_sum`,
  `triArea_le_triDirichletEnergy`, `triArea_eq_triDirichletEnergy_iff_cot`.
* `\label{eq:pApi}`–`\label{eq:pApk}`, `\label{eq:pcijpj}`–`\label{eq:pckipj}`, `\label{eq:bajni}`,
  `\label{eq:bajei}`: `triAreaGradI`, `triCotOppGradI`, `triCotOppGradJ`, `triCotOppGradK`,
  `hasFDerivAt_triArea_first`, `hasFDerivAt_triCotOpp_second`, `triCotOppGrad_sum_eq_zero`,
  `triCotOppGrad_offDiag_identity`, `triCotOppGrad_diag_identity` (under explicit non-degeneracy
  $0 < |[p_i, p_j, p_k]|$; note that the line after `\eqref{eq:3cotf}` writes $2|T_{ijk}|$ for
  $2|f(T_{ijk})|$).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_18474

open scoped InnerProductSpace Matrix RealInnerProductSpace

/-! ### 3D Euclidean Vectors, Cross Product, Rotations, and Vertex Matrices -/

section Vec3AndMatrix

/-- Cyclic permutation symmetry of the scalar triple product on `EuclideanSpace ℝ (Fin 3)`. -/
theorem inner_euclideanCross_comm (a b c : EuclideanSpace ℝ (Fin 3)) :
    ⟪EuclideanGeometry.euclideanCross a b, c⟫_ℝ =
      ⟪a, EuclideanGeometry.euclideanCross b c⟫_ℝ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    EuclideanGeometry.euclideanCross_zero, EuclideanGeometry.euclideanCross_one,
    EuclideanGeometry.euclideanCross_two]
  ring

/-- Binet--Cauchy inner product identity for two 3D cross products. -/
theorem inner_euclideanCross_euclideanCross (a b c d : EuclideanSpace ℝ (Fin 3)) :
    ⟪EuclideanGeometry.euclideanCross a b, EuclideanGeometry.euclideanCross c d⟫_ℝ =
      ⟪a, c⟫_ℝ * ⟪b, d⟫_ℝ - ⟪a, d⟫_ℝ * ⟪b, c⟫_ℝ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    EuclideanGeometry.euclideanCross_zero, EuclideanGeometry.euclideanCross_one,
    EuclideanGeometry.euclideanCross_two]
  ring

/-- Vector triple product identity
$a \times (b \times c) = \langle a, c\rangle b - \langle a, b\rangle c$. -/
theorem euclideanCross_euclideanCross (a b c : EuclideanSpace ℝ (Fin 3)) :
    EuclideanGeometry.euclideanCross a (EuclideanGeometry.euclideanCross b c) =
      ⟪a, c⟫_ℝ • b - ⟪a, b⟫_ℝ • c := by
  ext i
  fin_cases i <;>
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
      Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
      EuclideanGeometry.euclideanCross_apply, WithLp.ofLp_toLp, cross_apply] <;>
    dsimp <;>
    ring

/-- Left-associated vector triple product identity
$(a \times b) \times c = \langle a, c\rangle b - \langle b, c\rangle a$. -/
theorem euclideanCross_euclideanCross_left (a b c : EuclideanSpace ℝ (Fin 3)) :
    EuclideanGeometry.euclideanCross (EuclideanGeometry.euclideanCross a b) c =
      ⟪a, c⟫_ℝ • b - ⟪b, c⟫_ℝ • a := by
  rw [EuclideanGeometry.euclideanCross_antisymm _ c, euclideanCross_euclideanCross,
    neg_sub, real_inner_comm c a, real_inner_comm c b]

private noncomputable def euclideanCrossCLM :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a ↦ (EuclideanGeometry.euclideanCross a).toContinuousLinearMap
      map_add' := fun a b ↦ by ext c; simp
      map_smul' := fun r a ↦ by ext c; simp }

/-- Fréchet derivative of `EuclideanGeometry.euclideanCross` for two differentiable maps. -/
theorem hasFDerivAt_euclideanCross {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f g : G → EuclideanSpace ℝ (Fin 3)} {f' g' : G →L[ℝ] EuclideanSpace ℝ (Fin 3)} {x : G}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun t ↦ EuclideanGeometry.euclideanCross (f t) (g t))
      ((EuclideanGeometry.euclideanCross (f x)).toContinuousLinearMap.comp g' +
        (EuclideanGeometry.euclideanCross.flip (g x)).toContinuousLinearMap.comp f') x := by
  have h := (euclideanCrossCLM.isBoundedBilinearMap.hasFDerivAt (f x, g x)).comp x (hf.prodMk hg)
  refine h.congr_fderiv ?_
  ext hvec
  simp [euclideanCrossCLM, ContinuousLinearMap.comp_apply]

theorem orthogonalLinearIsometry_norm (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖Matrix.toEuclideanLin R x‖ = ‖x‖ := by
  have hRR : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hR
  have hinner : ⟪Matrix.toEuclideanLin R x, Matrix.toEuclideanLin R x⟫_ℝ = ⟪x, x⟫_ℝ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hRR, Matrix.vecMul_one]
  simpa only [real_inner_self_eq_norm_sq, sq_eq_sq_iff_abs_eq_abs, abs_norm] using hinner

/-- A matrix in `Matrix.orthogonalGroup (Fin 3) ℝ` acts as a linear isometry on
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def orthogonalLinearIsometry (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toLinearMap := Matrix.toEuclideanLin R
  norm_map' := orthogonalLinearIsometry_norm R hR

@[simp]
lemma orthogonalLinearIsometry_apply (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    orthogonalLinearIsometry R hR x = Matrix.toEuclideanLin R x := rfl

/-- Special orthogonal matrices commute with `EuclideanGeometry.euclideanCross`. -/
theorem euclideanCross_specialOrthogonalGroup (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (a b : EuclideanSpace ℝ (Fin 3)) :
    EuclideanGeometry.euclideanCross (Matrix.toEuclideanLin R.1 a)
        (Matrix.toEuclideanLin R.1 b) =
      Matrix.toEuclideanLin R.1 (EuclideanGeometry.euclideanCross a b) := by
  have hRorth : R.1 ∈ Matrix.orthogonalGroup (Fin 3) ℝ := R.2.1
  let U := orthogonalLinearIsometry R.1 hRorth
  have hU_surj : Function.Surjective U := by
    intro y
    refine ⟨Matrix.toEuclideanLin R.1ᵀ y, ?_⟩
    apply WithLp.ofLp_injective 2
    simp only [U, orthogonalLinearIsometry_apply, Matrix.toLpLin_apply,
      Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hRorth,
      Matrix.one_mulVec]
  refine eq_of_sub_eq_zero ((inner_self_eq_zero (𝕜 := ℝ)).mp ?_)
  set d := EuclideanGeometry.euclideanCross (U a) (U b) -
    U (EuclideanGeometry.euclideanCross a b)
  obtain ⟨c, hc⟩ := hU_surj d
  have hUc : ⟪U c, EuclideanGeometry.euclideanCross (U a) (U b)⟫_ℝ =
      ⟪U c, U (EuclideanGeometry.euclideanCross a b)⟫_ℝ := by
    have hmat : Matrix.of ![((U c).ofLp), ((U a).ofLp), ((U b).ofLp)] =
        Matrix.of ![c.ofLp, a.ofLp, b.ofLp] * R.1ᵀ := by
      ext i j
      fin_cases i <;>
        simp [U, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
    rw [EuclideanGeometry.inner_euclideanCross_eq_det]
    change Matrix.det (Matrix.of ![(U c).ofLp, (U a).ofLp, (U b).ofLp]) = _
    rw [hmat, Matrix.det_mul, Matrix.det_transpose]
    have hdet : R.1.det = 1 := R.2.2
    rw [hdet, mul_one]
    change Matrix.det ![c.ofLp, a.ofLp, b.ofLp] = _
    rw [← EuclideanGeometry.inner_euclideanCross_eq_det, U.inner_map_map]
  rw [← sub_eq_zero, ← inner_sub_right] at hUc
  change ⟪U c, d⟫_ℝ = 0 at hUc
  rwa [hc] at hUc

/-- Action of a $3 \times 3$ matrix on a vertex embedding `f : V → EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def rotateMap {V : Type*} (R : Matrix (Fin 3) (Fin 3) ℝ)
    (f : V → EuclideanSpace ℝ (Fin 3)) : V → EuclideanSpace ℝ (Fin 3) :=
  fun i ↦ Matrix.toEuclideanLin R (f i)

lemma rotateMap_def {V : Type*} (R : Matrix (Fin 3) (Fin 3) ℝ)
    (f : V → EuclideanSpace ℝ (Fin 3)) :
    rotateMap R f = fun i ↦ Matrix.toEuclideanLin R (f i) := rfl

@[simp, grind =]
lemma rotateMap_apply {V : Type*} (R : Matrix (Fin 3) (Fin 3) ℝ)
    (f : V → EuclideanSpace ℝ (Fin 3)) (i : V) :
    rotateMap R f i = Matrix.toEuclideanLin R (f i) := rfl

/-- Matrix representation $\mathbf{F} \in \mathbb{R}^{|V| \times 3}$ of a vertex embedding
`f : V → EuclideanSpace ℝ (Fin 3)`. -/
def vertexMatrix {V : Type*} (f : V → EuclideanSpace ℝ (Fin 3)) : Matrix V (Fin 3) ℝ :=
  fun i c ↦ f i c

lemma vertexMatrix_def {V : Type*} (f : V → EuclideanSpace ℝ (Fin 3)) :
    vertexMatrix f = fun i c ↦ f i c := rfl

@[simp]
lemma vertexMatrix_apply {V : Type*} (f : V → EuclideanSpace ℝ (Fin 3)) (i : V) (c : Fin 3) :
    vertexMatrix f i c = f i c := rfl

lemma mul_vertexMatrix_apply {V : Type*} [Fintype V] (A : Matrix V V ℝ)
    (f : V → EuclideanSpace ℝ (Fin 3)) (i : V) (c : Fin 3) :
    (A * vertexMatrix f) i c = ∑ j : V, A i j * f j c := by
  simp [Matrix.mul_apply]

lemma mul_vertexMatrix_row {V : Type*} [Fintype V] (A : Matrix V V ℝ)
    (f : V → EuclideanSpace ℝ (Fin 3)) (i : V) :
    WithLp.toLp 2 ((A * vertexMatrix f) i) = ∑ j : V, A i j • f j := by
  apply WithLp.ofLp_injective 2; ext c; simp [Matrix.mul_apply, Finset.sum_apply]

/-- Frobenius inner product bridge $\mathrm{tr}((A\mathbf{F})^\top \mathbf{G})
= \sum_{i, j} A_{ij} \langle f_j, g_i \rangle$. -/
theorem trace_transpose_mul_vertexMatrix {V : Type*} [Fintype V] (A : Matrix V V ℝ)
    (f g : V → EuclideanSpace ℝ (Fin 3)) :
    ((A * vertexMatrix f)ᵀ * vertexMatrix g).trace =
      ∑ i : V, ∑ j : V, A i j * ⟪f j, g i⟫_ℝ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    vertexMatrix_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring

end Vec3AndMatrix

/-! ### Single-Triangle Area, Barycentric Interpolation, Cotangents, and Conformal Inequality -/

section SingleTriangle

/-- Unsigned area $|[a, b, c]|$ of a Euclidean triangle in $\mathbb{R}^3$, delegating to
`Affine.simplexVol ![a, b, c]`. -/
noncomputable abbrev triArea (a b c : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Affine.simplexVol ![a, b, c]

lemma triArea_nonneg (a b c : EuclideanSpace ℝ (Fin 3)) : 0 ≤ triArea a b c :=
  Affine.simplexVol_nonneg ![a, b, c]

lemma triArea_swap_left (a b c : EuclideanSpace ℝ (Fin 3)) :
    triArea b a c = triArea a b c := by
  rw [triArea, triArea, ← EuclideanGeometry.norm_triangleAreaVec_eq_volume,
    ← EuclideanGeometry.norm_triangleAreaVec_eq_volume,
    EuclideanGeometry.triangleAreaVec_swap_fst_snd, norm_neg]

lemma triArea_cycle (a b c : EuclideanSpace ℝ (Fin 3)) :
    triArea b c a = triArea a b c := by
  rw [triArea, triArea, ← EuclideanGeometry.norm_triangleAreaVec_eq_volume,
    ← EuclideanGeometry.norm_triangleAreaVec_eq_volume,
    EuclideanGeometry.triangleAreaVec_cycle]

lemma triArea_swap_right (a b c : EuclideanSpace ℝ (Fin 3)) :
    triArea a c b = triArea a b c := by
  rw [triArea, triArea, ← EuclideanGeometry.norm_triangleAreaVec_eq_volume,
    ← EuclideanGeometry.norm_triangleAreaVec_eq_volume,
    EuclideanGeometry.triangleAreaVec_swap_snd_thd, norm_neg]

lemma triArea_add_const (a b c v : EuclideanSpace ℝ (Fin 3)) :
    triArea (a + v) (b + v) (c + v) = triArea a b c := by
  have h : ![a + v, b + v, c + v] = fun i : Fin 3 ↦ v +ᵥ ![a, b, c] i := by
    ext i
    fin_cases i <;> simp [vadd_eq_add, add_comm]
  rw [triArea, h, Affine.simplexVol_vadd_const]

lemma triArea_linearIsometry (U : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (a b c : EuclideanSpace ℝ (Fin 3)) :
    triArea (U a) (U b) (U c) = triArea a b c := by
  have h : ![U a, U b, U c] = U.toAffineIsometry ∘ ![a, b, c] := by
    ext i
    fin_cases i <;> rfl
  rw [triArea, h, Affine.simplexVol_map]

lemma triArea_specialOrthogonalGroup (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (a b c : EuclideanSpace ℝ (Fin 3)) :
    triArea (Matrix.toEuclideanLin R.1 a) (Matrix.toEuclideanLin R.1 b)
        (Matrix.toEuclideanLin R.1 c) = triArea a b c :=
  triArea_linearIsometry (orthogonalLinearIsometry R.1 R.2.1) a b c

/-- Cross-product norm formula $|[a, b, c]| = \frac{1}{2} \|(a - b) \times (b - c)\|$. -/
theorem triArea_eq_norm_cross (a b c : EuclideanSpace ℝ (Fin 3)) :
    triArea a b c = (1 / 2 : ℝ) * ‖EuclideanGeometry.euclideanCross (a - b) (b - c)‖ := by
  rw [← triArea_swap_left, triArea, ← EuclideanGeometry.norm_triangleAreaVec_eq_volume,
    EuclideanGeometry.triangleAreaVec_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h1 : a -ᵥ b = a - b := vsub_eq_sub a b
  have h2 : c -ᵥ b = -(b - c) := by rw [vsub_eq_sub, neg_sub]
  rw [h1, h2, map_neg, norm_neg]

lemma triArea_sq_eq (a b c : EuclideanSpace ℝ (Fin 3)) :
    (2 * triArea a b c) ^ 2 = ‖a - b‖ ^ 2 * ‖b - c‖ ^ 2 - ⟪a - b, b - c⟫_ℝ ^ 2 := by
  have h : 2 * triArea a b c = ‖EuclideanGeometry.euclideanCross (a - b) (b - c)‖ := by
    rw [triArea_eq_norm_cross]; ring
  rw [h, EuclideanGeometry.norm_euclideanCross_sq]

/-- Non-degeneracy of a Euclidean triangle in $\mathbb{R}^3$: its area is strictly positive. -/
def IsNonDegenerateTri (a b c : EuclideanSpace ℝ (Fin 3)) : Prop :=
  0 < triArea a b c

lemma isNonDegenerateTri_def (a b c : EuclideanSpace ℝ (Fin 3)) :
    IsNonDegenerateTri a b c = (0 < triArea a b c) := rfl

@[grind =]
lemma isNonDegenerateTri_iff {a b c : EuclideanSpace ℝ (Fin 3)} :
    IsNonDegenerateTri a b c ↔ 0 < triArea a b c := Iff.rfl

lemma isNonDegenerateTri_iff_cross_ne_zero {a b c : EuclideanSpace ℝ (Fin 3)} :
    IsNonDegenerateTri a b c ↔ EuclideanGeometry.euclideanCross (a - b) (b - c) ≠ 0 := by
  rw [isNonDegenerateTri_iff, triArea_eq_norm_cross]
  exact ⟨fun h h0 ↦ by rw [h0, norm_zero, mul_zero] at h; exact lt_irrefl 0 h,
    fun h ↦ mul_pos (by norm_num) (norm_pos_iff.mpr h)⟩

/-- Non-degeneracy of a triangle in $\mathbb{R}^3$ is equivalent to affine independence of its
three vertices. -/
theorem isNonDegenerateTri_iff_affineIndependent {a b c : EuclideanSpace ℝ (Fin 3)} :
    IsNonDegenerateTri a b c ↔ AffineIndependent ℝ ![a, b, c] :=
  Affine.simplexVol_pos_iff ![a, b, c]

lemma IsNonDegenerateTri.ne_left {a b c : EuclideanSpace ℝ (Fin 3)}
    (h : IsNonDegenerateTri a b c) : a ≠ b :=
  (isNonDegenerateTri_iff_affineIndependent.mp h).injective.ne (by decide : (0 : Fin 3) ≠ 1)

lemma IsNonDegenerateTri.ne_right {a b c : EuclideanSpace ℝ (Fin 3)}
    (h : IsNonDegenerateTri a b c) : b ≠ c :=
  (isNonDegenerateTri_iff_affineIndependent.mp h).injective.ne (by decide : (1 : Fin 3) ≠ 2)

lemma IsNonDegenerateTri.ne_outer {a b c : EuclideanSpace ℝ (Fin 3)}
    (h : IsNonDegenerateTri a b c) : a ≠ c :=
  (isNonDegenerateTri_iff_affineIndependent.mp h).injective.ne (by decide : (0 : Fin 3) ≠ 2)

lemma isNonDegenerateTri_swap_left (a b c : EuclideanSpace ℝ (Fin 3)) :
    IsNonDegenerateTri b a c ↔ IsNonDegenerateTri a b c := by
  simp only [isNonDegenerateTri_iff, triArea_swap_left]

lemma isNonDegenerateTri_swap_right (a b c : EuclideanSpace ℝ (Fin 3)) :
    IsNonDegenerateTri a c b ↔ IsNonDegenerateTri a b c := by
  simp only [isNonDegenerateTri_iff, triArea_swap_right]

lemma isNonDegenerateTri_cycle (a b c : EuclideanSpace ℝ (Fin 3)) :
    IsNonDegenerateTri b c a ↔ IsNonDegenerateTri a b c := by
  simp only [isNonDegenerateTri_iff, triArea_cycle]

/-- The first unsigned barycentric area ratio $\lambda_i(\hat{v}) = |[\hat{v}, v_j, v_k]| /
|[v_i, v_j, v_k]|$. -/
noncomputable def baryRatioI (v_i v_j v_k vHat : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  triArea vHat v_j v_k / triArea v_i v_j v_k

/-- The second unsigned barycentric area ratio $\lambda_j(\hat{v}) = |[v_i, \hat{v}, v_k]| /
|[v_i, v_j, v_k]|$. -/
noncomputable def baryRatioJ (v_i v_j v_k vHat : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  triArea v_i vHat v_k / triArea v_i v_j v_k

/-- The third unsigned barycentric area ratio $\lambda_k(\hat{v}) = |[v_i, v_j, \hat{v}]| /
|[v_i, v_j, v_k]|$. -/
noncomputable def baryRatioK (v_i v_j v_k vHat : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  triArea v_i v_j vHat / triArea v_i v_j v_k

/-- Piecewise linear barycentric interpolation on a triangle. -/
def baryInterp {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f_i f_j f_k : E) (l_i l_j l_k : ℝ) : E :=
  l_i • f_i + l_j • f_j + l_k • f_k

lemma baryRatioI_nonneg (v_i v_j v_k vHat : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ baryRatioI v_i v_j v_k vHat :=
  div_nonneg (triArea_nonneg _ _ _) (triArea_nonneg _ _ _)

lemma baryRatioJ_nonneg (v_i v_j v_k vHat : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ baryRatioJ v_i v_j v_k vHat :=
  div_nonneg (triArea_nonneg _ _ _) (triArea_nonneg _ _ _)

lemma baryRatioK_nonneg (v_i v_j v_k vHat : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ baryRatioK v_i v_j v_k vHat :=
  div_nonneg (triArea_nonneg _ _ _) (triArea_nonneg _ _ _)

private lemma affineCombination_three_eq {v_i v_j v_k : EuclideanSpace ℝ (Fin 3)}
    {c_i c_j c_k : ℝ} (hsum : c_i + c_j + c_k = 1) :
    Finset.univ.affineCombination ℝ ![v_i, v_j, v_k] ![c_i, c_j, c_k] =
      c_i • v_i + c_j • v_j + c_k • v_k := by
  have hsum' : ∑ idx : Fin 3, ![c_i, c_j, c_k] idx = 1 := by
    rw [Fin.sum_univ_three]; simpa [add_assoc] using hsum
  rw [Finset.univ.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one
    ![c_i, c_j, c_k] ![v_i, v_j, v_k] hsum' 0,
    vadd_eq_add, add_zero, Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
  simp [vsub_eq_sub, add_assoc]

lemma baryRatioI_eq_of_convex {v_i v_j v_k vHat : EuclideanSpace ℝ (Fin 3)}
    (hnd : IsNonDegenerateTri v_i v_j v_k) {c_i c_j c_k : ℝ}
    (hci : 0 ≤ c_i) (hsum : c_i + c_j + c_k = 1)
    (hv : vHat = c_i • v_i + c_j • v_j + c_k • v_k) :
    baryRatioI v_i v_j v_k vHat = c_i := by
  have hv_aff : vHat = Finset.univ.affineCombination ℝ ![v_i, v_j, v_k] ![c_i, c_j, c_k] :=
    hv.trans (affineCombination_three_eq hsum).symm
  have harea : triArea vHat v_j v_k = c_i * triArea v_i v_j v_k := by
    calc triArea vHat v_j v_k
        = triArea v_j v_k vHat := (triArea_cycle vHat v_j v_k).symm
      _ = c_i * triArea v_i v_j v_k := by
          rw [hv_aff]
          exact (EuclideanGeometry.norm_triangleAreaVec_affineCombination_snd_thd hsum).trans
            (by rw [abs_of_nonneg hci])
  rw [baryRatioI, harea, mul_div_cancel_right₀ _ hnd.ne']

lemma baryRatioJ_eq_of_convex {v_i v_j v_k vHat : EuclideanSpace ℝ (Fin 3)}
    (hnd : IsNonDegenerateTri v_i v_j v_k) {c_i c_j c_k : ℝ}
    (hcj : 0 ≤ c_j) (hsum : c_i + c_j + c_k = 1)
    (hv : vHat = c_i • v_i + c_j • v_j + c_k • v_k) :
    baryRatioJ v_i v_j v_k vHat = c_j := by
  have hv_aff : vHat = Finset.univ.affineCombination ℝ ![v_i, v_j, v_k] ![c_i, c_j, c_k] :=
    hv.trans (affineCombination_three_eq hsum).symm
  have harea : triArea v_i vHat v_k = c_j * triArea v_i v_j v_k := by
    calc triArea v_i vHat v_k
        = triArea v_k v_i vHat := triArea_cycle v_k v_i vHat
      _ = c_j * triArea v_i v_j v_k := by
          rw [hv_aff]
          exact (EuclideanGeometry.norm_triangleAreaVec_affineCombination_thd_fst hsum).trans
            (by rw [abs_of_nonneg hcj])
  rw [baryRatioJ, harea, mul_div_cancel_right₀ _ hnd.ne']

lemma baryRatioK_eq_of_convex {v_i v_j v_k vHat : EuclideanSpace ℝ (Fin 3)}
    (hnd : IsNonDegenerateTri v_i v_j v_k) {c_i c_j c_k : ℝ}
    (hck : 0 ≤ c_k) (hsum : c_i + c_j + c_k = 1)
    (hv : vHat = c_i • v_i + c_j • v_j + c_k • v_k) :
    baryRatioK v_i v_j v_k vHat = c_k := by
  have hv_aff : vHat = Finset.univ.affineCombination ℝ ![v_i, v_j, v_k] ![c_i, c_j, c_k] :=
    hv.trans (affineCombination_three_eq hsum).symm
  have harea : triArea v_i v_j vHat = c_k * triArea v_i v_j v_k := by
    rw [hv_aff, triArea,
      EuclideanGeometry.norm_triangleAreaVec_affineCombination_fst_snd hsum, abs_of_nonneg hck]
  rw [baryRatioK, harea, mul_div_cancel_right₀ _ hnd.ne']

/-- For any point in the convex hull of a non-degenerate triangle, the three barycentric area
ratios sum to `1` and reproduce the convex combination of target vertex values. -/
theorem baryInterp_eq_of_convex {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {v_i v_j v_k vHat : EuclideanSpace ℝ (Fin 3)} (hnd : IsNonDegenerateTri v_i v_j v_k)
    {c_i c_j c_k : ℝ} (hci : 0 ≤ c_i) (hcj : 0 ≤ c_j) (hck : 0 ≤ c_k)
    (hsum : c_i + c_j + c_k = 1) (hv : vHat = c_i • v_i + c_j • v_j + c_k • v_k)
    (f_i f_j f_k : E) :
    baryRatioI v_i v_j v_k vHat + baryRatioJ v_i v_j v_k vHat + baryRatioK v_i v_j v_k vHat = 1 ∧
      baryInterp f_i f_j f_k (baryRatioI v_i v_j v_k vHat) (baryRatioJ v_i v_j v_k vHat)
        (baryRatioK v_i v_j v_k vHat) = c_i • f_i + c_j • f_j + c_k • f_k := by
  rw [baryRatioI_eq_of_convex hnd hci hsum hv, baryRatioJ_eq_of_convex hnd hcj hsum hv,
    baryRatioK_eq_of_convex hnd hck hsum hv]
  exact ⟨hsum, rfl⟩

@[simp]
lemma baryInterp_at_left {E : Type*} [AddCommGroup E] [Module ℝ E]
    {v_i v_j v_k : EuclideanSpace ℝ (Fin 3)} (hnd : IsNonDegenerateTri v_i v_j v_k)
    (f_i f_j f_k : E) :
    baryInterp f_i f_j f_k (baryRatioI v_i v_j v_k v_i) (baryRatioJ v_i v_j v_k v_i)
      (baryRatioK v_i v_j v_k v_i) = f_i := by
  have hv : v_i = (1 : ℝ) • v_i + (0 : ℝ) • v_j + (0 : ℝ) • v_k := by simp
  simpa using (baryInterp_eq_of_convex hnd zero_le_one le_rfl le_rfl (by norm_num)
    hv f_i f_j f_k).2

@[simp]
lemma baryInterp_at_mid {E : Type*} [AddCommGroup E] [Module ℝ E]
    {v_i v_j v_k : EuclideanSpace ℝ (Fin 3)} (hnd : IsNonDegenerateTri v_i v_j v_k)
    (f_i f_j f_k : E) :
    baryInterp f_i f_j f_k (baryRatioI v_i v_j v_k v_j) (baryRatioJ v_i v_j v_k v_j)
      (baryRatioK v_i v_j v_k v_j) = f_j := by
  have hv : v_j = (0 : ℝ) • v_i + (1 : ℝ) • v_j + (0 : ℝ) • v_k := by simp
  simpa using (baryInterp_eq_of_convex hnd le_rfl zero_le_one le_rfl (by norm_num)
    hv f_i f_j f_k).2

@[simp]
lemma baryInterp_at_right {E : Type*} [AddCommGroup E] [Module ℝ E]
    {v_i v_j v_k : EuclideanSpace ℝ (Fin 3)} (hnd : IsNonDegenerateTri v_i v_j v_k)
    (f_i f_j f_k : E) :
    baryInterp f_i f_j f_k (baryRatioI v_i v_j v_k v_k) (baryRatioJ v_i v_j v_k v_k)
      (baryRatioK v_i v_j v_k v_k) = f_k := by
  have hv : v_k = (0 : ℝ) • v_i + (0 : ℝ) • v_j + (1 : ℝ) • v_k := by simp
  simpa using (baryInterp_eq_of_convex hnd le_rfl le_rfl zero_le_one (by norm_num)
    hv f_i f_j f_k).2

/-- Cotangent of the angle at `p_k` opposite edge `[p_i, p_j]` in triangle `[p_i, p_j, p_k]`:
$c_{ij} = -\frac{\langle p_j - p_k, p_k - p_i\rangle}{2|[p_i, p_j, p_k]|}
= \frac{\langle p_i - p_k, p_j - p_k\rangle}{2|[p_i, p_j, p_k]|}$. -/
noncomputable def triCotOpp (p_i p_j p_k : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -⟪p_j - p_k, p_k - p_i⟫_ℝ / (2 * triArea p_i p_j p_k)

lemma triCotOpp_def (p_i p_j p_k : EuclideanSpace ℝ (Fin 3)) :
    triCotOpp p_i p_j p_k = -⟪p_j - p_k, p_k - p_i⟫_ℝ / (2 * triArea p_i p_j p_k) := rfl

lemma triCotOpp_eq_inner_div (p_i p_j p_k : EuclideanSpace ℝ (Fin 3)) :
    triCotOpp p_i p_j p_k = ⟪p_i - p_k, p_j - p_k⟫_ℝ / (2 * triArea p_i p_j p_k) := by
  rw [triCotOpp_def, ← inner_neg_right, neg_sub, real_inner_comm (p_j - p_k)]

/-- Symmetry of the opposite-edge cotangent in the endpoints of the opposite edge. -/
lemma triCotOpp_swap (p_i p_j p_k : EuclideanSpace ℝ (Fin 3)) :
    triCotOpp p_j p_i p_k = triCotOpp p_i p_j p_k := by
  simp only [triCotOpp_eq_inner_div, real_inner_comm (p_j - p_k) (p_i - p_k), triArea_swap_left]

lemma triCotOpp_add_const (p_i p_j p_k v : EuclideanSpace ℝ (Fin 3)) :
    triCotOpp (p_i + v) (p_j + v) (p_k + v) = triCotOpp p_i p_j p_k := by
  simp only [triCotOpp_def, add_sub_add_right_eq_sub, triArea_add_const]

lemma triCotOpp_linearIsometry
    (U : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (p_i p_j p_k : EuclideanSpace ℝ (Fin 3)) :
    triCotOpp (U p_i) (U p_j) (U p_k) = triCotOpp p_i p_j p_k := by
  simp only [triCotOpp_def, ← map_sub, U.inner_map_map, triArea_linearIsometry]

lemma triCotOpp_specialOrthogonalGroup (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (p_i p_j p_k : EuclideanSpace ℝ (Fin 3)) :
    triCotOpp (Matrix.toEuclideanLin R.1 p_i) (Matrix.toEuclideanLin R.1 p_j)
        (Matrix.toEuclideanLin R.1 p_k) = triCotOpp p_i p_j p_k :=
  triCotOpp_linearIsometry (orthogonalLinearIsometry R.1 R.2.1) p_i p_j p_k

/-- Trigonometric identification: for a non-degenerate triangle `[p_i, p_j, p_k]`,
`triCotOpp p_i p_j p_k` equals the cotangent of the inner angle at `p_k`. -/
theorem triCotOpp_eq_cot_angle {p_i p_j p_k : EuclideanSpace ℝ (Fin 3)}
    (hnd : IsNonDegenerateTri p_i p_j p_k) :
    triCotOpp p_i p_j p_k = Real.cot (InnerProductGeometry.angle (p_i - p_k) (p_j - p_k)) := by
  have harea : 2 * triArea p_i p_j p_k =
      ‖EuclideanGeometry.euclideanCross (p_i - p_k) (p_j - p_k)‖ := by
    calc 2 * triArea p_i p_j p_k = 2 * triArea p_i p_k p_j := by rw [triArea_swap_right]
      _ = ‖EuclideanGeometry.euclideanCross (p_i - p_k) (p_k - p_j)‖ := by
        rw [triArea_eq_norm_cross]; ring
      _ = ‖EuclideanGeometry.euclideanCross (p_i - p_k) (p_j - p_k)‖ := by
        rw [show p_k - p_j = -(p_j - p_k) by abel, map_neg, norm_neg]
  have hnorm_cross : ‖EuclideanGeometry.euclideanCross (p_i - p_k) (p_j - p_k)‖ =
      ‖p_i - p_k‖ * ‖p_j - p_k‖ *
        Real.sin (InnerProductGeometry.angle (p_i - p_k) (p_j - p_k)) := by
    rw [EuclideanGeometry.euclideanCross_apply]
    exact InnerProductGeometry.norm_ofLp_crossProduct (p_i - p_k) (p_j - p_k)
  have hnorm_pos : 0 < ‖p_i - p_k‖ * ‖p_j - p_k‖ *
      Real.sin (InnerProductGeometry.angle (p_i - p_k) (p_j - p_k)) := by
    rw [← hnorm_cross, ← harea]; exact mul_pos two_pos hnd
  rw [triCotOpp_eq_inner_div, harea, hnorm_cross]
  have hsin_ne : Real.sin (InnerProductGeometry.angle (p_i - p_k) (p_j - p_k)) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hnorm_pos; exact lt_irrefl 0 hnorm_pos
  have hni : ‖p_i - p_k‖ ≠ 0 := by
    intro h0; rw [h0, zero_mul, zero_mul] at hnorm_pos; exact lt_irrefl 0 hnorm_pos
  have hnj : ‖p_j - p_k‖ ≠ 0 := by
    intro h0; rw [h0, mul_zero, zero_mul] at hnorm_pos; exact lt_irrefl 0 hnorm_pos
  rw [Real.cot_eq_cos_div_sin, InnerProductGeometry.cos_angle]; field_simp

/-- Three-cotangent representation of a non-degenerate triangle's area:
$|[p_i, p_j, p_k]| = \frac{1}{4}\bigl(c_{jk}\|p_j - p_k\|^2 + c_{ki}\|p_k - p_i\|^2
+ c_{ij}\|p_i - p_j\|^2\bigr)$. -/
theorem triArea_eq_cot_sum {p_i p_j p_k : EuclideanSpace ℝ (Fin 3)}
    (hnd : IsNonDegenerateTri p_i p_j p_k) :
    triArea p_i p_j p_k = (1 / 4 : ℝ) *
      (triCotOpp p_j p_k p_i * ‖p_j - p_k‖ ^ 2 +
        triCotOpp p_k p_i p_j * ‖p_k - p_i‖ ^ 2 +
        triCotOpp p_i p_j p_k * ‖p_i - p_j‖ ^ 2) := by
  have hA : triArea p_i p_j p_k ≠ 0 := hnd.ne'
  have hcyc1 : triArea p_j p_k p_i = triArea p_i p_j p_k := triArea_cycle p_i p_j p_k
  have hcyc2 : triArea p_k p_i p_j = triArea p_i p_j p_k := (triArea_cycle p_k p_i p_j).symm
  rw [triCotOpp_def, triCotOpp_def, triCotOpp_def, hcyc1, hcyc2]
  have h1 : p_k - p_i = -((p_i - p_j) + (p_j - p_k)) := by abel
  have hsq : 2 * (2 * triArea p_i p_j p_k) ^ 2 =
      - (⟪p_i - p_j, p_j - p_k⟫_ℝ * ‖p_k - p_i‖ ^ 2 +
        ⟪p_j - p_k, p_k - p_i⟫_ℝ * ‖p_i - p_j‖ ^ 2 +
        ⟪p_k - p_i, p_i - p_j⟫_ℝ * ‖p_j - p_k‖ ^ 2) := by
    rw [triArea_sq_eq]
    simp only [← real_inner_self_eq_norm_sq, h1, inner_neg_left, inner_neg_right,
      inner_add_left, inner_add_right, real_inner_comm (p_j - p_k) (p_i - p_j)]
    ring
  field_simp; linarith [hsq]

/-- Single-triangle discrete Dirichlet energy of `(f_i, f_j, f_k)` relative to reference
triangle `(v_i, v_j, v_k)`. -/
noncomputable def triDirichletEnergy
    (v_i v_j v_k f_i f_j f_k : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 4 : ℝ) *
    (triCotOpp v_j v_k v_i * ‖f_j - f_k‖ ^ 2 +
      triCotOpp v_k v_i v_j * ‖f_k - f_i‖ ^ 2 +
      triCotOpp v_i v_j v_k * ‖f_i - f_j‖ ^ 2)

lemma triDirichletEnergy_def
    (v_i v_j v_k f_i f_j f_k : EuclideanSpace ℝ (Fin 3)) :
    triDirichletEnergy v_i v_j v_k f_i f_j f_k =
      (1 / 4 : ℝ) *
        (triCotOpp v_j v_k v_i * ‖f_j - f_k‖ ^ 2 +
          triCotOpp v_k v_i v_j * ‖f_k - f_i‖ ^ 2 +
          triCotOpp v_i v_j v_k * ‖f_i - f_j‖ ^ 2) := rfl

private lemma triDirichletEnergy_sub_triArea_sq {v_i v_j v_k f_i f_j f_k : EuclideanSpace ℝ (Fin 3)}
    (hnd : IsNonDegenerateTri v_i v_j v_k) :
    let u := v_j - v_k
    let w := v_k - v_i
    let x := f_j - f_k
    let y := f_k - f_i
    2 * triArea v_i v_j v_k * (triDirichletEnergy v_i v_j v_k f_i f_j f_k - triArea f_i f_j f_k) =
      (1 / 4 : ℝ) * (‖u‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪u, w⟫_ℝ * ⟪x, y⟫_ℝ + ‖w‖ ^ 2 * ‖x‖ ^ 2 -
        2 * ‖EuclideanGeometry.euclideanCross u w‖ *
          ‖EuclideanGeometry.euclideanCross x y‖) := by
  intro u w x y
  have hcyc1 : triArea v_j v_k v_i = triArea v_i v_j v_k := triArea_cycle v_i v_j v_k
  have hcyc2 : triArea v_k v_i v_j = triArea v_i v_j v_k := (triArea_cycle v_k v_i v_j).symm
  have hf_area : 2 * triArea f_i f_j f_k = ‖EuclideanGeometry.euclideanCross x y‖ := by
    rw [← triArea_cycle f_i f_j f_k, triArea_eq_norm_cross]; ring
  have hv_area : 2 * triArea v_i v_j v_k = ‖EuclideanGeometry.euclideanCross u w‖ := by
    rw [← triArea_cycle v_i v_j v_k, triArea_eq_norm_cross]; ring
  have hA : triArea v_i v_j v_k ≠ 0 := hnd.ne'
  have hsum_v : v_i - v_j = -(u + w) := by dsimp [u, w]; abel
  have hsum_f : f_i - f_j = -(x + y) := by dsimp [x, y]; abel
  have hi1 : -⟪w, -(u + w)⟫_ℝ = ⟪u, w⟫_ℝ + ‖w‖ ^ 2 := by
    rw [inner_neg_right, neg_neg, inner_add_right, real_inner_self_eq_norm_sq, real_inner_comm]
  have hi2 : -⟪-(u + w), u⟫_ℝ = ‖u‖ ^ 2 + ⟪u, w⟫_ℝ := by
    rw [inner_neg_left, neg_neg, inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm]
  have h1 : triDirichletEnergy v_i v_j v_k f_i f_j f_k =
      (1 / (8 * triArea v_i v_j v_k)) *
        ((⟪u, w⟫_ℝ + ‖w‖ ^ 2) * ‖x‖ ^ 2 + (‖u‖ ^ 2 + ⟪u, w⟫_ℝ) * ‖y‖ ^ 2 -
          ⟪u, w⟫_ℝ * (‖x‖ ^ 2 + 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2)) := by
    rw [triDirichletEnergy, triCotOpp_def, triCotOpp_def, triCotOpp_def, hcyc1, hcyc2]
    change (1 / 4 : ℝ) *
      ((-⟪w, v_i - v_j⟫_ℝ / (2 * triArea v_i v_j v_k)) * ‖x‖ ^ 2 +
       (-⟪v_i - v_j, u⟫_ℝ / (2 * triArea v_i v_j v_k)) * ‖y‖ ^ 2 +
       (-⟪u, w⟫_ℝ / (2 * triArea v_i v_j v_k)) * ‖f_i - f_j‖ ^ 2) = _
    rw [hsum_v, hsum_f, norm_neg, norm_add_sq_real, hi1, hi2]
    field_simp; ring
  rw [h1]
  have hcross_eq : 2 * triArea v_i v_j v_k * (2 * triArea f_i f_j f_k) =
      ‖EuclideanGeometry.euclideanCross u w‖ * ‖EuclideanGeometry.euclideanCross x y‖ := by
    rw [hv_area, hf_area]
  calc 2 * triArea v_i v_j v_k *
        (1 / (8 * triArea v_i v_j v_k) *
          ((⟪u, w⟫_ℝ + ‖w‖ ^ 2) * ‖x‖ ^ 2 + (‖u‖ ^ 2 + ⟪u, w⟫_ℝ) * ‖y‖ ^ 2 -
            ⟪u, w⟫_ℝ * (‖x‖ ^ 2 + 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2)) - triArea f_i f_j f_k) =
      (1 / 4 : ℝ) * (‖u‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪u, w⟫_ℝ * ⟪x, y⟫_ℝ + ‖w‖ ^ 2 * ‖x‖ ^ 2 -
        2 * (2 * triArea v_i v_j v_k * (2 * triArea f_i f_j f_k))) := by field_simp; ring
    _ = _ := by rw [hcross_eq]; ring

private lemma cross_prod_le_inner_gap (u w x y : EuclideanSpace ℝ (Fin 3)) :
    ‖EuclideanGeometry.euclideanCross u w‖ * ‖EuclideanGeometry.euclideanCross x y‖ ≤
      ‖u‖ * ‖w‖ * ‖x‖ * ‖y‖ - ⟪u, w⟫_ℝ * ⟪x, y⟫_ℝ := by
  have hnonneg : 0 ≤ ‖u‖ * ‖w‖ * ‖x‖ * ‖y‖ - ⟪u, w⟫_ℝ * ⟪x, y⟫_ℝ := by
    have habs : |⟪u, w⟫_ℝ| * |⟪x, y⟫_ℝ| ≤ (‖u‖ * ‖w‖) * (‖x‖ * ‖y‖) :=
      mul_le_mul (abs_real_inner_le_norm u w) (abs_real_inner_le_norm x y) (abs_nonneg _)
        (by positivity)
    linarith [le_abs_self (⟪u, w⟫_ℝ * ⟪x, y⟫_ℝ), abs_mul ⟪u, w⟫_ℝ ⟪x, y⟫_ℝ]
  have hsq_le : (‖EuclideanGeometry.euclideanCross u w‖ *
      ‖EuclideanGeometry.euclideanCross x y‖) ^ 2 ≤
      (‖u‖ * ‖w‖ * ‖x‖ * ‖y‖ - ⟪u, w⟫_ℝ * ⟪x, y⟫_ℝ) ^ 2 := by
    have hdiff : (‖u‖ * ‖w‖ * ‖x‖ * ‖y‖ - ⟪u, w⟫_ℝ * ⟪x, y⟫_ℝ) ^ 2 -
        (‖EuclideanGeometry.euclideanCross u w‖ *
          ‖EuclideanGeometry.euclideanCross x y‖) ^ 2 =
        (‖u‖ * ‖w‖ * ⟪x, y⟫_ℝ - ‖x‖ * ‖y‖ * ⟪u, w⟫_ℝ) ^ 2 := by
      rw [mul_pow, EuclideanGeometry.norm_euclideanCross_sq u w,
        EuclideanGeometry.norm_euclideanCross_sq x y]
      ring
    linarith [sq_nonneg (‖u‖ * ‖w‖ * ⟪x, y⟫_ℝ - ‖x‖ * ‖y‖ * ⟪u, w⟫_ℝ)]
  exact le_of_sq_le_sq hsq_le hnonneg

/-- Single-triangle discrete conformal energy non-negativity: for any non-degenerate reference
triangle `(v_i, v_j, v_k)` and any target points `(f_i, f_j, f_k)`, the triangle area is at most
the cotangent Dirichlet energy. -/
theorem triArea_le_triDirichletEnergy {v_i v_j v_k : EuclideanSpace ℝ (Fin 3)}
    (hnd : IsNonDegenerateTri v_i v_j v_k) (f_i f_j f_k : EuclideanSpace ℝ (Fin 3)) :
    triArea f_i f_j f_k ≤ triDirichletEnergy v_i v_j v_k f_i f_j f_k := by
  set u := v_j - v_k; set w := v_k - v_i; set x := f_j - f_k; set y := f_k - f_i
  have hAB := cross_prod_le_inner_gap u w x y
  have hsq : 0 ≤ (‖u‖ * ‖y‖ - ‖w‖ * ‖x‖) ^ 2 := sq_nonneg _
  have hsq_exp : (‖u‖ * ‖y‖ - ‖w‖ * ‖x‖) ^ 2 =
      ‖u‖ ^ 2 * ‖y‖ ^ 2 - 2 * (‖u‖ * ‖w‖ * ‖x‖ * ‖y‖) + ‖w‖ ^ 2 * ‖x‖ ^ 2 := by ring
  have hmain : 0 ≤ ‖u‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪u, w⟫_ℝ * ⟪x, y⟫_ℝ + ‖w‖ ^ 2 * ‖x‖ ^ 2 -
      2 * ‖EuclideanGeometry.euclideanCross u w‖ *
        ‖EuclideanGeometry.euclideanCross x y‖ := by linarith [hsq, hAB, hsq_exp]
  have heq := triDirichletEnergy_sub_triArea_sq (f_i := f_i) (f_j := f_j) (f_k := f_k) hnd
  dsimp only at heq
  have hprod_nonneg : 0 ≤ 2 * triArea v_i v_j v_k *
      (triDirichletEnergy v_i v_j v_k f_i f_j f_k - triArea f_i f_j f_k) := by
    rw [heq]; linarith [hmain]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hprod_nonneg (mul_pos two_pos hnd))

private lemma triDirichletEnergy_cycle (v_i v_j v_k f_i f_j f_k : EuclideanSpace ℝ (Fin 3)) :
    triDirichletEnergy v_j v_k v_i f_j f_k f_i = triDirichletEnergy v_i v_j v_k f_i f_j f_k := by
  simp only [triDirichletEnergy]; ring

private lemma triCotOpp_eq_of_triArea_eq_triDirichletEnergy
    {v_i v_j v_k f_i f_j f_k : EuclideanSpace ℝ (Fin 3)}
    (hv : IsNonDegenerateTri v_i v_j v_k) (hf : IsNonDegenerateTri f_i f_j f_k)
    (heq : triArea f_i f_j f_k = triDirichletEnergy v_i v_j v_k f_i f_j f_k) :
    triCotOpp f_i f_j f_k = triCotOpp v_i v_j v_k := by
  set u := v_j - v_k; set w := v_k - v_i; set x := f_j - f_k; set y := f_k - f_i
  have hv_area : 2 * triArea v_i v_j v_k = ‖EuclideanGeometry.euclideanCross u w‖ := by
    rw [← triArea_cycle v_i v_j v_k, triArea_eq_norm_cross]; ring
  have hf_area : 2 * triArea f_i f_j f_k = ‖EuclideanGeometry.euclideanCross x y‖ := by
    rw [← triArea_cycle f_i f_j f_k, triArea_eq_norm_cross]; ring
  have heq0 : 2 * triArea v_i v_j v_k *
      (triDirichletEnergy v_i v_j v_k f_i f_j f_k - triArea f_i f_j f_k) = 0 := by
    rw [heq, sub_self, mul_zero]
  have htri := triDirichletEnergy_sub_triArea_sq (f_i := f_i) (f_j := f_j) (f_k := f_k) hv
  dsimp only at htri; rw [heq0] at htri
  have hzero : ‖u‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪u, w⟫_ℝ * ⟪x, y⟫_ℝ + ‖w‖ ^ 2 * ‖x‖ ^ 2 -
      2 * ‖EuclideanGeometry.euclideanCross u w‖ *
        ‖EuclideanGeometry.euclideanCross x y‖ = 0 := by linarith [htri]
  have hAB := cross_prod_le_inner_gap u w x y
  have hsq_exp : (‖u‖ * ‖y‖ - ‖w‖ * ‖x‖) ^ 2 =
      ‖u‖ ^ 2 * ‖y‖ ^ 2 - 2 * (‖u‖ * ‖w‖ * ‖x‖ * ‖y‖) + ‖w‖ ^ 2 * ‖x‖ ^ 2 := by ring
  have hsq_uy : ‖u‖ * ‖y‖ - ‖w‖ * ‖x‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith [hzero, hAB, hsq_exp]) (sq_nonneg _))
  have hAB_eq : ‖u‖ * ‖w‖ * ‖x‖ * ‖y‖ - ⟪u, w⟫_ℝ * ⟪x, y⟫_ℝ =
      ‖EuclideanGeometry.euclideanCross u w‖ * ‖EuclideanGeometry.euclideanCross x y‖ := by
    have : (‖u‖ * ‖y‖ - ‖w‖ * ‖x‖) ^ 2 = 0 := by rw [hsq_uy, sq, mul_zero]
    linarith [hzero, hsq_exp]
  have hcs_eq : ‖u‖ * ‖w‖ * ⟪x, y⟫_ℝ - ‖x‖ * ‖y‖ * ⟪u, w⟫_ℝ = 0 := by
    have hdiff : (‖u‖ * ‖w‖ * ‖x‖ * ‖y‖ - ⟪u, w⟫_ℝ * ⟪x, y⟫_ℝ) ^ 2 -
        (‖EuclideanGeometry.euclideanCross u w‖ *
          ‖EuclideanGeometry.euclideanCross x y‖) ^ 2 =
        (‖u‖ * ‖w‖ * ⟪x, y⟫_ℝ - ‖x‖ * ‖y‖ * ⟪u, w⟫_ℝ) ^ 2 := by
      rw [mul_pow, EuclideanGeometry.norm_euclideanCross_sq u w,
        EuclideanGeometry.norm_euclideanCross_sq x y]
      ring
    rw [hAB_eq, sub_self] at hdiff; exact sq_eq_zero_iff.mp hdiff.symm
  have hu_ne : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hv.ne_right)
  have hw_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hv.ne_outer.symm)
  have hx_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hf.ne_right)
  have hy_ne : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hf.ne_outer.symm)
  have hprop2 : ‖u‖ * ‖w‖ * ⟪x, y⟫_ℝ = ‖x‖ * ‖y‖ * ⟪u, w⟫_ℝ := sub_eq_zero.mp hcs_eq
  have hscale_prod : ‖EuclideanGeometry.euclideanCross u w‖ * ‖x‖ * ‖y‖ =
      ‖EuclideanGeometry.euclideanCross x y‖ * ‖u‖ * ‖w‖ := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    have hsq' : (‖u‖ * ‖w‖ * ⟪x, y⟫_ℝ) ^ 2 = (‖x‖ * ‖y‖ * ⟪u, w⟫_ℝ) ^ 2 := by rw [hprop2]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, EuclideanGeometry.norm_euclideanCross_sq u w,
      EuclideanGeometry.norm_euclideanCross_sq x y]
    calc (‖u‖ ^ 2 * ‖w‖ ^ 2 - ⟪u, w⟫_ℝ ^ 2) * ‖x‖ ^ 2 * ‖y‖ ^ 2 =
          ‖u‖ ^ 2 * ‖w‖ ^ 2 * ‖x‖ ^ 2 * ‖y‖ ^ 2 - (‖x‖ * ‖y‖ * ⟪u, w⟫_ℝ) ^ 2 := by ring
      _ = ‖u‖ ^ 2 * ‖w‖ ^ 2 * ‖x‖ ^ 2 * ‖y‖ ^ 2 - (‖u‖ * ‖w‖ * ⟪x, y⟫_ℝ) ^ 2 := by rw [hsq']
      _ = (‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫_ℝ ^ 2) * ‖u‖ ^ 2 * ‖w‖ ^ 2 := by ring
  have hnum : ⟪x, y⟫_ℝ * ‖EuclideanGeometry.euclideanCross u w‖ =
      ⟪u, w⟫_ℝ * ‖EuclideanGeometry.euclideanCross x y‖ := by
    have huw_ne : ‖u‖ * ‖w‖ ≠ 0 := mul_ne_zero hu_ne hw_ne
    have hmul : ‖x‖ * ‖y‖ * (⟪x, y⟫_ℝ * ‖EuclideanGeometry.euclideanCross u w‖) =
        ‖x‖ * ‖y‖ * (⟪u, w⟫_ℝ * ‖EuclideanGeometry.euclideanCross x y‖) := by
      calc ‖x‖ * ‖y‖ * (⟪x, y⟫_ℝ * ‖EuclideanGeometry.euclideanCross u w‖) =
            ‖u‖ * ‖w‖ * ⟪x, y⟫_ℝ * (‖EuclideanGeometry.euclideanCross u w‖ * ‖x‖ * ‖y‖) /
              (‖u‖ * ‖w‖) := by field_simp
        _ = ‖x‖ * ‖y‖ * ⟪u, w⟫_ℝ * (‖EuclideanGeometry.euclideanCross x y‖ * ‖u‖ * ‖w‖) /
              (‖u‖ * ‖w‖) := by rw [hprop2, hscale_prod]
        _ = ‖x‖ * ‖y‖ * (⟪u, w⟫_ℝ * ‖EuclideanGeometry.euclideanCross x y‖) := by field_simp
    exact mul_left_cancel₀ (mul_ne_zero hx_ne hy_ne) hmul
  rw [triCotOpp_def, triCotOpp_def, hv_area, hf_area]
  change -⟪x, y⟫_ℝ / ‖EuclideanGeometry.euclideanCross x y‖ =
    -⟪u, w⟫_ℝ / ‖EuclideanGeometry.euclideanCross u w‖
  have hAu_pos : 0 < ‖EuclideanGeometry.euclideanCross u w‖ := by
    rw [← hv_area]; exact mul_pos two_pos hv
  have hAf_pos : 0 < ‖EuclideanGeometry.euclideanCross x y‖ := by
    rw [← hf_area]; exact mul_pos two_pos hf
  field_simp; linarith [hnum]

/-- Equality holds in the single-triangle discrete conformal inequality (for non-degenerate
source and target triangles) if and only if the two triangles have identical corner cotangents. -/
theorem triArea_eq_triDirichletEnergy_iff_cot {v_i v_j v_k f_i f_j f_k : EuclideanSpace ℝ (Fin 3)}
    (hv : IsNonDegenerateTri v_i v_j v_k) (hf : IsNonDegenerateTri f_i f_j f_k) :
    triArea f_i f_j f_k = triDirichletEnergy v_i v_j v_k f_i f_j f_k ↔
      triCotOpp f_j f_k f_i = triCotOpp v_j v_k v_i ∧
        triCotOpp f_k f_i f_j = triCotOpp v_k v_i v_j ∧
        triCotOpp f_i f_j f_k = triCotOpp v_i v_j v_k := by
  constructor
  · intro heq
    have hc_ij := triCotOpp_eq_of_triArea_eq_triDirichletEnergy hv hf heq
    have hv1 : IsNonDegenerateTri v_j v_k v_i := (isNonDegenerateTri_cycle _ _ _).mpr hv
    have hf1 : IsNonDegenerateTri f_j f_k f_i := (isNonDegenerateTri_cycle _ _ _).mpr hf
    have heq1 : triArea f_j f_k f_i = triDirichletEnergy v_j v_k v_i f_j f_k f_i := by
      rw [triArea_cycle, triDirichletEnergy_cycle, heq]
    have hc_jk := triCotOpp_eq_of_triArea_eq_triDirichletEnergy hv1 hf1 heq1
    have hv2 : IsNonDegenerateTri v_k v_i v_j := (isNonDegenerateTri_cycle _ _ _).mpr hv1
    have hf2 : IsNonDegenerateTri f_k f_i f_j := (isNonDegenerateTri_cycle _ _ _).mpr hf1
    have heq2 : triArea f_k f_i f_j = triDirichletEnergy v_k v_i v_j f_k f_i f_j := by
      rw [triArea_cycle, triDirichletEnergy_cycle, heq1]
    exact ⟨hc_jk, triCotOpp_eq_of_triArea_eq_triDirichletEnergy hv2 hf2 heq2, hc_ij⟩
  · rintro ⟨h1, h2, h3⟩; rw [triArea_eq_cot_sum hf, triDirichletEnergy, h1, h2, h3]

end SingleTriangle

/-! ### Single-Triangle Area and Cotangent Fréchet Derivatives -/

section SingleTriangleDerivatives

/-- Gradient of the triangle area $|[p_i, p_j, p_k]|$ with respect to the first vertex $p_i$:
$\frac{\partial |[p_i, p_j, p_k]|}{\partial p_i}
= \frac{1}{2}\bigl(c_{ij}(p_i - p_j) - c_{ki}(p_k - p_i)\bigr)$. -/
noncomputable def triAreaGradI (p_i p_j p_k : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 / 2 : ℝ) • (triCotOpp p_i p_j p_k • (p_i - p_j) - triCotOpp p_k p_i p_j • (p_k - p_i))

lemma triAreaGradI_def (p_i p_j p_k : EuclideanSpace ℝ (Fin 3)) :
    triAreaGradI p_i p_j p_k =
      (1 / 2 : ℝ) • (triCotOpp p_i p_j p_k • (p_i - p_j) - triCotOpp p_k p_i p_j • (p_k - p_i)) :=
  rfl

lemma triAreaGradI_swap_right (p_i p_j p_k : EuclideanSpace ℝ (Fin 3)) :
    triAreaGradI p_i p_k p_j = triAreaGradI p_i p_j p_k := by
  rw [triAreaGradI_def, triAreaGradI_def, triCotOpp_swap p_i p_k p_j, triCotOpp_swap p_j p_i p_k]
  congr 1
  rw [show p_i - p_k = -(p_k - p_i) by abel, show p_j - p_i = -(p_i - p_j) by abel,
    smul_neg, smul_neg]
  abel

lemma triAreaGradI_add_cycle (p_i p_j p_k : EuclideanSpace ℝ (Fin 3)) :
    triAreaGradI p_i p_j p_k + triAreaGradI p_j p_k p_i + triAreaGradI p_k p_i p_j = 0 := by
  rw [triAreaGradI_def, triAreaGradI_def, triAreaGradI_def, ← smul_add, ← smul_add]
  have h : (triCotOpp p_i p_j p_k • (p_i - p_j) - triCotOpp p_k p_i p_j • (p_k - p_i)) +
      (triCotOpp p_j p_k p_i • (p_j - p_k) - triCotOpp p_i p_j p_k • (p_i - p_j)) +
      (triCotOpp p_k p_i p_j • (p_k - p_i) - triCotOpp p_j p_k p_i • (p_j - p_k)) = 0 := by abel
  rw [h, smul_zero]

private lemma euclideanCross_edges_cycle (a b c : EuclideanSpace ℝ (Fin 3)) :
    EuclideanGeometry.euclideanCross (a - b) (b - c) =
      EuclideanGeometry.euclideanCross (b - c) (c - a) := by
  rw [show c - a = -((a - b) + (b - c)) by abel, map_neg, map_add,
    EuclideanGeometry.euclideanCross_self, add_zero, ← EuclideanGeometry.euclideanCross_antisymm]

lemma triAreaGradI_eq_cross {p_i p_j p_k : EuclideanSpace ℝ (Fin 3)}
    (hnd : IsNonDegenerateTri p_i p_j p_k) :
    triAreaGradI p_i p_j p_k =
      (1 / (4 * triArea p_i p_j p_k)) •
        EuclideanGeometry.euclideanCross (p_j - p_k)
          (EuclideanGeometry.euclideanCross (p_i - p_j) (p_j - p_k)) := by
  have hcyc : triArea p_k p_i p_j = triArea p_i p_j p_k := (triArea_cycle p_k p_i p_j).symm
  rw [euclideanCross_edges_cycle p_i p_j p_k, euclideanCross_euclideanCross,
    triAreaGradI_def, triCotOpp_def, triCotOpp_def, hcyc]
  have hA : triArea p_i p_j p_k ≠ 0 := hnd.ne'
  have hc1 : (1 / 2 : ℝ) * (-⟪p_j - p_k, p_k - p_i⟫_ℝ / (2 * triArea p_i p_j p_k)) =
      -(1 / (4 * triArea p_i p_j p_k)) * ⟪p_j - p_k, p_k - p_i⟫_ℝ := by field_simp; ring
  have hc2 : (1 / 2 : ℝ) * (-⟪p_i - p_j, p_j - p_k⟫_ℝ / (2 * triArea p_i p_j p_k)) =
      -(1 / (4 * triArea p_i p_j p_k)) * ⟪p_j - p_k, p_i - p_j⟫_ℝ := by
    rw [real_inner_comm (p_i - p_j) (p_j - p_k)]; field_simp; ring
  simp only [smul_sub, smul_smul]; rw [hc1, hc2]
  rw [show p_i - p_j = -((p_j - p_k) + (p_k - p_i)) by abel, inner_neg_right, inner_add_right]
  module

lemma hasFDerivAt_triArea_cross {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a b c : G → EuclideanSpace ℝ (Fin 3)}
    {a' b' c' : G →L[ℝ] EuclideanSpace ℝ (Fin 3)} {x : G}
    (ha : HasFDerivAt a a' x) (hb : HasFDerivAt b b' x) (hc : HasFDerivAt c c' x)
    (hnd : IsNonDegenerateTri (a x) (b x) (c x)) :
    HasFDerivAt (fun t ↦ triArea (a t) (b t) (c t))
      (((innerSL ℝ (triAreaGradI (a x) (b x) (c x))).comp a' +
        (innerSL ℝ (triAreaGradI (b x) (c x) (a x))).comp b') +
        (innerSL ℝ (triAreaGradI (c x) (a x) (b x))).comp c') x := by
  have hcross := hasFDerivAt_euclideanCross (ha.sub hb) (hb.sub hc)
  have hne : EuclideanGeometry.euclideanCross (a x - b x) (b x - c x) ≠ 0 :=
    isNonDegenerateTri_iff_cross_ne_zero.mp hnd
  have hnsq := hcross.norm_sq
  have hsq_ne : ‖EuclideanGeometry.euclideanCross (a x - b x) (b x - c x)‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  have hnorm : HasFDerivAt
      (fun t ↦ ‖EuclideanGeometry.euclideanCross (a t - b t) (b t - c t)‖)
      ((1 / (2 * ‖EuclideanGeometry.euclideanCross (a x - b x) (b x - c x)‖)) •
        ((2 : ℕ) • ((innerSL ℝ (EuclideanGeometry.euclideanCross (a x - b x) (b x - c x))).comp
          ((EuclideanGeometry.euclideanCross (a x - b x)).toContinuousLinearMap.comp (b' - c') +
            (EuclideanGeometry.euclideanCross.flip (b x - c x)).toContinuousLinearMap.comp
              (a' - b'))))) x := by
    have hs := hnsq.sqrt hsq_ne
    simpa only [Real.sqrt_sq (norm_nonneg _), Pi.sub_apply] using hs
  have harea : HasFDerivAt (fun t ↦ triArea (a t) (b t) (c t))
      ((1 / 2 : ℝ) • ((1 / (2 * ‖EuclideanGeometry.euclideanCross (a x - b x) (b x - c x)‖)) •
        ((2 : ℕ) • ((innerSL ℝ (EuclideanGeometry.euclideanCross (a x - b x) (b x - c x))).comp
          ((EuclideanGeometry.euclideanCross (a x - b x)).toContinuousLinearMap.comp (b' - c') +
            (EuclideanGeometry.euclideanCross.flip (b x - c x)).toContinuousLinearMap.comp
              (a' - b')))))) x := by
    simpa only [triArea_eq_norm_cross] using hnorm.const_mul (1 / 2 : ℝ)
  refine harea.congr_fderiv ?_
  ext v
  simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, sub_apply,
    innerSL_apply_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.flip_apply,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  set u := a x - b x; set w := b x - c x; set z := c x - a x
  have hzw : EuclideanGeometry.euclideanCross u w = EuclideanGeometry.euclideanCross w z :=
    euclideanCross_edges_cycle (a x) (b x) (c x)
  have hwz : EuclideanGeometry.euclideanCross z u = EuclideanGeometry.euclideanCross u w := by
    calc EuclideanGeometry.euclideanCross z u =
          EuclideanGeometry.euclideanCross (c x - a x) (a x - b x) := rfl
      _ = EuclideanGeometry.euclideanCross (a x - b x) (b x - c x) := by
        rw [euclideanCross_edges_cycle (a x) (b x) (c x),
          euclideanCross_edges_cycle (b x) (c x) (a x)]
      _ = EuclideanGeometry.euclideanCross u w := rfl
  have hnorm_eq : ‖EuclideanGeometry.euclideanCross u w‖ = 2 * triArea (a x) (b x) (c x) := by
    rw [triArea_eq_norm_cross]; ring
  have hgi := triAreaGradI_eq_cross hnd
  have hgj := triAreaGradI_eq_cross ((isNonDegenerateTri_cycle _ _ _).mpr hnd)
  have hgk := triAreaGradI_eq_cross
    ((isNonDegenerateTri_cycle _ _ _).mpr ((isNonDegenerateTri_cycle _ _ _).mpr hnd))
  have hA1 : triArea (b x) (c x) (a x) = triArea (a x) (b x) (c x) := triArea_cycle _ _ _
  have hA2 : triArea (c x) (a x) (b x) = triArea (a x) (b x) (c x) := (triArea_cycle _ _ _).symm
  rw [hgi, hgj, hgk, hA1, hA2]
  simp only [inner_smul_left, RCLike.conj_to_real]
  change (1 / 2 : ℝ) * ((1 / (2 * ‖EuclideanGeometry.euclideanCross u w‖)) *
      (2 * ⟪EuclideanGeometry.euclideanCross u w,
        EuclideanGeometry.euclideanCross u (b' v - c' v) +
          EuclideanGeometry.euclideanCross (a' v - b' v) w⟫_ℝ)) =
    (1 / (4 * triArea (a x) (b x) (c x))) *
      ⟪EuclideanGeometry.euclideanCross w (EuclideanGeometry.euclideanCross u w), a' v⟫_ℝ +
    (1 / (4 * triArea (a x) (b x) (c x))) *
      ⟪EuclideanGeometry.euclideanCross z (EuclideanGeometry.euclideanCross w z), b' v⟫_ℝ +
    (1 / (4 * triArea (a x) (b x) (c x))) *
      ⟪EuclideanGeometry.euclideanCross u (EuclideanGeometry.euclideanCross z u), c' v⟫_ℝ
  rw [← hzw, ← hwz.symm, hnorm_eq, inner_add_right]
  have ht1 : ⟪EuclideanGeometry.euclideanCross u w,
      EuclideanGeometry.euclideanCross u (b' v - c' v)⟫_ℝ =
      ⟪EuclideanGeometry.euclideanCross (EuclideanGeometry.euclideanCross u w) u,
        b' v - c' v⟫_ℝ :=
    (inner_euclideanCross_comm (EuclideanGeometry.euclideanCross u w) u (b' v - c' v)).symm
  have ht2 : ⟪EuclideanGeometry.euclideanCross u w,
      EuclideanGeometry.euclideanCross (a' v - b' v) w⟫_ℝ =
      ⟪EuclideanGeometry.euclideanCross w (EuclideanGeometry.euclideanCross u w),
        a' v - b' v⟫_ℝ := by
    rw [EuclideanGeometry.euclideanCross_antisymm (a' v - b' v) w, inner_neg_right,
      ← inner_euclideanCross_comm,
      EuclideanGeometry.euclideanCross_antisymm (EuclideanGeometry.euclideanCross u w) w,
      inner_neg_left, neg_neg]
  have hvec : EuclideanGeometry.euclideanCross w (EuclideanGeometry.euclideanCross u w) +
      EuclideanGeometry.euclideanCross z (EuclideanGeometry.euclideanCross u w) +
      EuclideanGeometry.euclideanCross u (EuclideanGeometry.euclideanCross u w) = 0 := by
    have hsum0 : w + z + u = 0 := by dsimp [u, w, z]; abel
    change EuclideanGeometry.euclideanCross.flip (EuclideanGeometry.euclideanCross u w) w +
      EuclideanGeometry.euclideanCross.flip (EuclideanGeometry.euclideanCross u w) z +
      EuclideanGeometry.euclideanCross.flip (EuclideanGeometry.euclideanCross u w) u = 0
    rw [← map_add, ← map_add, hsum0, map_zero]
  have hz_eq : EuclideanGeometry.euclideanCross z (EuclideanGeometry.euclideanCross u w) =
      -(EuclideanGeometry.euclideanCross w (EuclideanGeometry.euclideanCross u w) +
        EuclideanGeometry.euclideanCross u (EuclideanGeometry.euclideanCross u w)) :=
    eq_neg_of_add_eq_zero_left (by rw [← hvec]; abel)
  rw [ht1, ht2, EuclideanGeometry.euclideanCross_antisymm (EuclideanGeometry.euclideanCross u w) u,
    hz_eq, inner_sub_right, inner_sub_right, inner_neg_left, inner_neg_left, inner_neg_left,
    inner_add_left]
  have hA : triArea (a x) (b x) (c x) ≠ 0 := hnd.ne'
  field_simp; ring

/-- Fréchet derivative of `triArea` with respect to the first vertex. -/
theorem hasFDerivAt_triArea_first {p_i p_j p_k : EuclideanSpace ℝ (Fin 3)}
    (hnd : IsNonDegenerateTri p_i p_j p_k) :
    HasFDerivAt (fun x ↦ triArea x p_j p_k) (innerSL ℝ (triAreaGradI p_i p_j p_k)) p_i := by
  simpa using hasFDerivAt_triArea_cross (hasFDerivAt_id p_i)
    (hasFDerivAt_const p_j p_i) (hasFDerivAt_const p_k p_i) hnd

/-- Fréchet derivative of `triArea` with respect to the second vertex. -/
theorem hasFDerivAt_triArea_second {p_i p_j p_k : EuclideanSpace ℝ (Fin 3)}
    (hnd : IsNonDegenerateTri p_i p_j p_k) :
    HasFDerivAt (fun x ↦ triArea p_i x p_k) (innerSL ℝ (triAreaGradI p_j p_k p_i)) p_j := by
  simpa using hasFDerivAt_triArea_cross (hasFDerivAt_const p_i p_j)
    (hasFDerivAt_id p_j) (hasFDerivAt_const p_k p_j) hnd

/-- Fréchet derivative of `triArea` with respect to the third vertex. -/
theorem hasFDerivAt_triArea_third {p_i p_j p_k : EuclideanSpace ℝ (Fin 3)}
    (hnd : IsNonDegenerateTri p_i p_j p_k) :
    HasFDerivAt (fun x ↦ triArea p_i p_j x) (innerSL ℝ (triAreaGradI p_k p_i p_j)) p_k := by
  simpa using hasFDerivAt_triArea_cross (hasFDerivAt_const p_i p_k)
    (hasFDerivAt_const p_j p_k) (hasFDerivAt_id p_k) hnd

/-- Gradient of `triCotOpp p_i p_j p_k` ($c_{ij}$) with respect to $p_j$. -/
noncomputable def triCotOppGradJ (p_i p_j p_k : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 / triArea p_i p_j p_k) •
    (-(triCotOpp p_i p_j p_k • triAreaGradI p_j p_k p_i) - (1 / 2 : ℝ) • (p_k - p_i))

/-- Gradient of `triCotOpp p_i p_j p_k` ($c_{ij}$) with respect to $p_i$. -/
noncomputable def triCotOppGradI (p_i p_j p_k : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 / triArea p_i p_j p_k) •
    (-(triCotOpp p_i p_j p_k • triAreaGradI p_i p_j p_k) + (1 / 2 : ℝ) • (p_j - p_k))

/-- Gradient of `triCotOpp p_i p_j p_k` ($c_{ij}$) with respect to $p_k$. -/
noncomputable def triCotOppGradK (p_i p_j p_k : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 / triArea p_i p_j p_k) •
    (-(triCotOpp p_i p_j p_k • triAreaGradI p_k p_i p_j) +
      (1 / 2 : ℝ) • ((p_k - p_i) - (p_j - p_k)))

lemma triCotOppGrad_sum_eq_zero (p_i p_j p_k : EuclideanSpace ℝ (Fin 3)) :
    triCotOppGradI p_i p_j p_k + triCotOppGradJ p_i p_j p_k +
      triCotOppGradK p_i p_j p_k = 0 := by
  simp only [triCotOppGradI, triCotOppGradJ, triCotOppGradK, ← smul_add]
  have h1 :
      -(triCotOpp p_i p_j p_k • triAreaGradI p_i p_j p_k) + (1 / 2 : ℝ) • (p_j - p_k) +
        (-(triCotOpp p_i p_j p_k • triAreaGradI p_j p_k p_i) - (1 / 2 : ℝ) • (p_k - p_i)) +
        (-(triCotOpp p_i p_j p_k • triAreaGradI p_k p_i p_j) +
          (1 / 2 : ℝ) • ((p_k - p_i) - (p_j - p_k))) =
      -(triCotOpp p_i p_j p_k •
        (triAreaGradI p_i p_j p_k + triAreaGradI p_j p_k p_i + triAreaGradI p_k p_i p_j)) := by
    simp only [smul_add, smul_sub]; abel
  rw [h1, triAreaGradI_add_cycle, smul_zero, neg_zero, smul_zero]

lemma hasFDerivAt_triCotOpp_cross {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a b c : G → EuclideanSpace ℝ (Fin 3)}
    {a' b' c' : G →L[ℝ] EuclideanSpace ℝ (Fin 3)} {x : G}
    (ha : HasFDerivAt a a' x) (hb : HasFDerivAt b b' x) (hc : HasFDerivAt c c' x)
    (hnd : IsNonDegenerateTri (a x) (b x) (c x)) :
    HasFDerivAt (fun t ↦ triCotOpp (a t) (b t) (c t))
      (((innerSL ℝ (triCotOppGradI (a x) (b x) (c x))).comp a' +
        (innerSL ℝ (triCotOppGradJ (a x) (b x) (c x))).comp b') +
        (innerSL ℝ (triCotOppGradK (a x) (b x) (c x))).comp c') x := by
  have hnum := ((hb.sub hc).inner ℝ (hc.sub ha)).neg
  have harea := hasFDerivAt_triArea_cross ha hb hc hnd
  have hden : HasFDerivAt (fun t ↦ 2 * triArea (a t) (b t) (c t))
      ((2 : ℝ) • (((innerSL ℝ (triAreaGradI (a x) (b x) (c x))).comp a' +
        (innerSL ℝ (triAreaGradI (b x) (c x) (a x))).comp b') +
        (innerSL ℝ (triAreaGradI (c x) (a x) (b x))).comp c')) x := harea.const_mul 2
  have hden_ne : 2 * triArea (a x) (b x) (c x) ≠ 0 := (mul_pos two_pos hnd).ne'
  have hinv := (hasDerivAt_inv hden_ne).comp_hasFDerivAt x hden
  have hquot : HasFDerivAt (fun t ↦ triCotOpp (a t) (b t) (c t))
      ((-⟪b x - c x, c x - a x⟫_ℝ) •
          (-((2 * triArea (a x) (b x) (c x)) ^ 2)⁻¹ •
            ((2 : ℝ) • (((innerSL ℝ (triAreaGradI (a x) (b x) (c x))).comp a' +
              (innerSL ℝ (triAreaGradI (b x) (c x) (a x))).comp b') +
              (innerSL ℝ (triAreaGradI (c x) (a x) (b x))).comp c'))) +
        (2 * triArea (a x) (b x) (c x))⁻¹ •
          (-((fderivInnerCLM ℝ (b x - c x, c x - a x)).comp
            ((b' - c').prod (c' - a'))))) x := by
    have hm := hnum.fun_mul hinv
    simpa only [triCotOpp_def, div_eq_mul_inv, Pi.neg_apply, Pi.sub_apply,
      Function.comp_apply] using hm
  refine hquot.congr_fderiv ?_
  ext v
  simp only [add_apply, ContinuousLinearMap.comp_apply, neg_apply, smul_apply, sub_apply,
    fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, innerSL_apply_apply, smul_eq_mul]
  simp only [triCotOppGradI, triCotOppGradJ, triCotOppGradK, inner_smul_left, RCLike.conj_to_real,
    inner_add_left, inner_sub_left, inner_neg_left, inner_sub_right]
  have hA : triArea (a x) (b x) (c x) ≠ 0 := hnd.ne'
  have hcot : triCotOpp (a x) (b x) (c x) =
      -⟪b x - c x, c x - a x⟫_ℝ / (2 * triArea (a x) (b x) (c x)) := rfl
  rw [hcot, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_comm (b' v) (c x), real_inner_comm (c' v) (c x),
    real_inner_comm (b' v) (a x), real_inner_comm (c' v) (a x)]
  field_simp; ring

theorem hasFDerivAt_triCotOpp_first {p_i p_j p_k : EuclideanSpace ℝ (Fin 3)}
    (hnd : IsNonDegenerateTri p_i p_j p_k) :
    HasFDerivAt (fun x ↦ triCotOpp x p_j p_k) (innerSL ℝ (triCotOppGradI p_i p_j p_k)) p_i := by
  simpa using hasFDerivAt_triCotOpp_cross (hasFDerivAt_id p_i)
    (hasFDerivAt_const p_j p_i) (hasFDerivAt_const p_k p_i) hnd

theorem hasFDerivAt_triCotOpp_second {p_i p_j p_k : EuclideanSpace ℝ (Fin 3)}
    (hnd : IsNonDegenerateTri p_i p_j p_k) :
    HasFDerivAt (fun x ↦ triCotOpp p_i x p_k) (innerSL ℝ (triCotOppGradJ p_i p_j p_k)) p_j := by
  simpa using hasFDerivAt_triCotOpp_cross (hasFDerivAt_const p_i p_j)
    (hasFDerivAt_id p_j) (hasFDerivAt_const p_k p_j) hnd

theorem hasFDerivAt_triCotOpp_third {p_i p_j p_k : EuclideanSpace ℝ (Fin 3)}
    (hnd : IsNonDegenerateTri p_i p_j p_k) :
    HasFDerivAt (fun x ↦ triCotOpp p_i p_j x) (innerSL ℝ (triCotOppGradK p_i p_j p_k)) p_k := by
  simpa using hasFDerivAt_triCotOpp_cross (hasFDerivAt_const p_i p_k)
    (hasFDerivAt_const p_j p_k) (hasFDerivAt_id p_k) hnd

private lemma two_mul_inner_triAreaGradI (p_i p_j p_k u : EuclideanSpace ℝ (Fin 3)) :
    2 * ⟪triAreaGradI p_i p_j p_k, u⟫_ℝ =
      triCotOpp p_i p_j p_k * ⟪p_i - p_j, u⟫_ℝ -
        triCotOpp p_k p_i p_j * ⟪p_k - p_i, u⟫_ℝ := by
  rw [triAreaGradI_def, inner_smul_left, RCLike.conj_to_real, inner_sub_left, inner_smul_left,
    inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
  change 2 * ((1 / 2 : ℝ) * (triCotOpp p_i p_j p_k * ⟪p_i - p_j, u⟫_ℝ -
    triCotOpp p_k p_i p_j * ⟪p_k - p_i, u⟫_ℝ)) = _
  ring

/-- Coordinate-wise single-triangle identity for off-diagonal $L_2$ entries:
$\langle p_i - p_j, u \rangle \langle \partial_{p_j} c_{ij}, v \rangle
+ \langle p_i - p_k, u \rangle \langle \partial_{p_j} c_{ki}, v \rangle
= -\frac{1}{2|T|}\bigl(4\langle A_i, u\rangle \langle A_j, v\rangle
+ 2\langle p_k - p_i, u\rangle \langle p_j - p_k, v\rangle
- \langle p_j - p_k, u\rangle \langle p_k - p_i, v\rangle\bigr)$. -/
theorem triCotOppGrad_offDiag_identity {p_i p_j p_k : EuclideanSpace ℝ (Fin 3)}
    (hnd : IsNonDegenerateTri p_i p_j p_k) (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪p_i - p_j, u⟫_ℝ * ⟪triCotOppGradJ p_i p_j p_k, v⟫_ℝ +
      ⟪p_i - p_k, u⟫_ℝ * ⟪triCotOppGradK p_k p_i p_j, v⟫_ℝ =
    -(1 / (2 * triArea p_i p_j p_k)) *
      ((2 * ⟪triAreaGradI p_i p_j p_k, u⟫_ℝ) * (2 * ⟪triAreaGradI p_j p_k p_i, v⟫_ℝ) +
        (2 * ⟪p_k - p_i, u⟫_ℝ * ⟪p_j - p_k, v⟫_ℝ -
          ⟪p_j - p_k, u⟫_ℝ * ⟪p_k - p_i, v⟫_ℝ)) := by
  have hcyc : triArea p_k p_i p_j = triArea p_i p_j p_k := (triArea_cycle p_k p_i p_j).symm
  have hA : triArea p_i p_j p_k ≠ 0 := hnd.ne'
  rw [triCotOppGradJ, triCotOppGradK, hcyc]
  have hgj :
      ⟪-(triCotOpp p_i p_j p_k • triAreaGradI p_j p_k p_i) - (1 / 2 : ℝ) • (p_k - p_i), v⟫_ℝ =
        -(triCotOpp p_i p_j p_k * ⟪triAreaGradI p_j p_k p_i, v⟫_ℝ) -
          (1 / 2 : ℝ) * ⟪p_k - p_i, v⟫_ℝ := by
    simp [inner_sub_left, inner_smul_left]
  have hgk :
      ⟪-(triCotOpp p_k p_i p_j • triAreaGradI p_j p_k p_i) +
          (1 / 2 : ℝ) • ((p_j - p_k) - (p_i - p_j)), v⟫_ℝ =
        -(triCotOpp p_k p_i p_j * ⟪triAreaGradI p_j p_k p_i, v⟫_ℝ) +
          (1 / 2 : ℝ) * (⟪p_j - p_k, v⟫_ℝ - ⟪p_i - p_j, v⟫_ℝ) := by
    simp [inner_add_left, inner_sub_left, inner_smul_left]
  simp only [inner_smul_left, RCLike.conj_to_real]
  rw [hgj, hgk]
  have hik : ⟪p_i - p_k, u⟫_ℝ = -⟪p_k - p_i, u⟫_ℝ := by rw [← inner_neg_left, neg_sub]
  have hij : p_i - p_j = -((p_j - p_k) + (p_k - p_i)) := by abel
  have h1 : ⟪p_i - p_j, v⟫_ℝ = -⟪p_j - p_k, v⟫_ℝ - ⟪p_k - p_i, v⟫_ℝ := by
    rw [hij, inner_neg_left, inner_add_left]; ring
  have h2 : ⟪p_i - p_j, u⟫_ℝ = -⟪p_j - p_k, u⟫_ℝ - ⟪p_k - p_i, u⟫_ℝ := by
    rw [hij, inner_neg_left, inner_add_left]; ring
  rw [two_mul_inner_triAreaGradI, hik, h1]
  field_simp; rw [h2]; ring

/-- Coordinate-wise single-triangle identity for diagonal $L_2$ entries:
$\langle p_i - p_j, u \rangle \langle \partial_{p_i} c_{ij}, v \rangle
- \langle p_k - p_i, u \rangle \langle \partial_{p_i} c_{ki}, v \rangle
= -\frac{1}{2|T|}\bigl(4\langle A_i, u\rangle \langle A_i, v\rangle
+ \langle p_j - p_k, u\rangle \langle p_j - p_k, v\rangle\bigr)$. -/
theorem triCotOppGrad_diag_identity {p_i p_j p_k : EuclideanSpace ℝ (Fin 3)}
    (hnd : IsNonDegenerateTri p_i p_j p_k) (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪p_i - p_j, u⟫_ℝ * ⟪triCotOppGradI p_i p_j p_k, v⟫_ℝ -
      ⟪p_k - p_i, u⟫_ℝ * ⟪triCotOppGradJ p_k p_i p_j, v⟫_ℝ =
    -(1 / (2 * triArea p_i p_j p_k)) *
      ((2 * ⟪triAreaGradI p_i p_j p_k, u⟫_ℝ) * (2 * ⟪triAreaGradI p_i p_j p_k, v⟫_ℝ) +
        ⟪p_j - p_k, u⟫_ℝ * ⟪p_j - p_k, v⟫_ℝ) := by
  have hcyc : triArea p_k p_i p_j = triArea p_i p_j p_k := (triArea_cycle p_k p_i p_j).symm
  have hA : triArea p_i p_j p_k ≠ 0 := hnd.ne'
  rw [triCotOppGradI, triCotOppGradJ, hcyc]
  have hgi :
      ⟪-(triCotOpp p_i p_j p_k • triAreaGradI p_i p_j p_k) + (1 / 2 : ℝ) • (p_j - p_k), v⟫_ℝ =
        -(triCotOpp p_i p_j p_k * ⟪triAreaGradI p_i p_j p_k, v⟫_ℝ) +
          (1 / 2 : ℝ) * ⟪p_j - p_k, v⟫_ℝ := by
    simp [inner_add_left, inner_smul_left]
  have hgj :
      ⟪-(triCotOpp p_k p_i p_j • triAreaGradI p_i p_j p_k) - (1 / 2 : ℝ) • (p_j - p_k), v⟫_ℝ =
        -(triCotOpp p_k p_i p_j * ⟪triAreaGradI p_i p_j p_k, v⟫_ℝ) -
          (1 / 2 : ℝ) * ⟪p_j - p_k, v⟫_ℝ := by
    simp [inner_sub_left, inner_smul_left]
  simp only [inner_smul_left, RCLike.conj_to_real]; rw [hgi, hgj]
  have hij_u : ⟪p_j - p_k, u⟫_ℝ = -(⟪p_i - p_j, u⟫_ℝ + ⟪p_k - p_i, u⟫_ℝ) := by
    rw [← inner_add_left, show (p_i - p_j) + (p_k - p_i) = -(p_j - p_k) by abel, inner_neg_left,
      neg_neg]
  have hij_v : ⟪p_j - p_k, v⟫_ℝ = -(⟪p_i - p_j, v⟫_ℝ + ⟪p_k - p_i, v⟫_ℝ) := by
    rw [← inner_add_left, show (p_i - p_j) + (p_k - p_i) = -(p_j - p_k) by abel, inner_neg_left,
      neg_neg]
  rw [two_mul_inner_triAreaGradI, two_mul_inner_triAreaGradI,
    show ⟪triAreaGradI p_i p_j p_k, v⟫_ℝ =
      (1 / 2 : ℝ) * (2 * ⟪triAreaGradI p_i p_j p_k, v⟫_ℝ) by ring,
    two_mul_inner_triAreaGradI]
  field_simp; rw [hij_u, hij_v]; ring

end SingleTriangleDerivatives

end Papers.arxiv_2311_18474
