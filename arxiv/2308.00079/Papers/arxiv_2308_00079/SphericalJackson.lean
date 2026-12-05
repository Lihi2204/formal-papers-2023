module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Kenis, Emanuel Laude, Panagiotis
   Patrinos, "Convex relaxations for large-scale graphically structured nonconvex problems with
   spherical constraints: An optimal transport approach", arXiv:2308.00079,
   https://arxiv.org/abs/2308.00079. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00079.Defs
public import PaperLib.Geometry.Riemannian.SphereSobolev.Volume
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.Monoid

/-!
# Spherical Jackson Operators, Geodesic Rotations, and Lipschitz Preservation

This file formalizes Section 3.3 and the constructive spherical Jackson kernel and operator used
throughout Section 3 of Kenis, Laude, and Patrinos (2023), *Convex relaxations for large-scale
graphically structured nonconvex problems with spherical constraints: An optimal transport
approach* (`arXiv:2308.00079`):

* `UnitSphere`, `sphereGeodesicDist`: the unit `m`-sphere `S^m ⊆ ℝ^{m+1}` and its geodesic
  distance `d_g(x, y) = arccos ⟪x, y⟫`.
* `exists_geodesic_rotation`: Lemma 3.4 (`lma:GeodesicRotation`, `content.tex:252–285`),
  constructing `r ∈ SO(m+1)` with `r x = x'` and `min_{y ∈ S^m} ⟪y, r y⟫ = ⟪x, x'⟫`.
* `dirichletPoly`, `rawJacksonPoly`, `jacksonNormConst`, `sphereJacksonKernel`,
  `sphereJacksonOp`: the constructive spherical Jackson kernel `κ_n` (`content.tex` eq. (17)) and
  convolution operator `K_n` (`content.tex` eq. (18)), together with degree bounds, nonnegativity,
  unit integral, `O(m+1)`-equivariance, and polynomiality (`sphereJacksonOp_isPolyOfDegreeLe`).
* `sphereJacksonOp_isLipschitz`: Theorem 3.5 (`thm:polynomial_approximation_is_Lipschitz`,
  `content.tex:287–329`), showing `K_n` preserves the geodesic Lipschitz constant.

First-moment bounds and uniform approximation rates are proved in
`Papers.arxiv_2308_00079.SphericalJacksonRates`.
-/

public section

noncomputable section

open scoped BigOperators RealInnerProductSpace Topology Manifold
open MeasureTheory Set Filter Polynomial

namespace Papers.arxiv_2308_00079

/-- The unit `m`-sphere `S^m ⊆ ℝ^{m+1}`. -/
abbrev UnitSphere (m : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1

/-- Geodesic distance `d_g(x, y) = arccos ⟪x, y⟫` on the unit `m`-sphere `S^m`. -/
abbrev sphereGeodesicDist (m : ℕ) : UnitSphere m × UnitSphere m → ℝ :=
  fun p ↦ TauCeti.sphereDist p.1 p.2

/-! ### Auxiliary Euclidean geometry and planar rotations (Lemma 3.4) -/

/-- Every point on `UnitSphere m` has Euclidean norm `1`. -/
lemma norm_coe_unitSphere {m : ℕ} (x : UnitSphere m) :
    ‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := by
  have hx : dist (x : EuclideanSpace ℝ (Fin (m + 1))) 0 = 1 := Metric.mem_sphere.mp x.2
  rwa [dist_zero_right] at hx

/-- The inner product of a point on `UnitSphere m` with itself is `1`. -/
lemma inner_self_coe_unitSphere {m : ℕ} (x : UnitSphere m) :
    ⟪(x : EuclideanSpace ℝ (Fin (m + 1))), (x : EuclideanSpace ℝ (Fin (m + 1)))⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_coe_unitSphere, one_pow]

/-- On `S^m` with `m ≥ 1`, every unit vector admits an orthogonal unit vector. -/
lemma exists_unit_orthogonal {m : ℕ} (hm : 1 ≤ m) (x : UnitSphere m) :
    ∃ v : EuclideanSpace ℝ (Fin (m + 1)),
      ‖v‖ = 1 ∧ ⟪(x : EuclideanSpace ℝ (Fin (m + 1))), v⟫ = 0 := by
  set E := EuclideanSpace ℝ (Fin (m + 1))
  set S : Submodule ℝ E := Submodule.span ℝ {(x : E)}
  have hsum : Module.finrank ℝ S + Module.finrank ℝ Sᗮ = m + 1 := by
    rw [Submodule.finrank_add_finrank_orthogonal S, finrank_euclideanSpace_fin]
  have hS_le : Module.finrank ℝ S ≤ 1 := by
    have h1 := finrank_span_le_card (R := ℝ) ({(x : E)} : Set E)
    simpa [S] using h1
  have hpos : 0 < Module.finrank ℝ Sᗮ := by omega
  have : Nontrivial Sᗮ := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨w, hwne⟩ := exists_ne (0 : Sᗮ)
  have hw0 : (w : E) ≠ 0 := fun h ↦ hwne (Subtype.ext h)
  have hwnorm : 0 < ‖(w : E)‖ := norm_pos_iff.mpr hw0
  refine ⟨‖(w : E)‖⁻¹ • (w : E), ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwnorm), inv_mul_cancel₀ hwnorm.ne']
  · rw [inner_smul_right]
    have horth : ⟪(x : E), (w : E)⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span rfl) w.2
    rw [horth, mul_zero]

private def planeRotationLinearMap {m : ℕ}
    (u v : EuclideanSpace ℝ (Fin (m + 1))) (c s : ℝ) :
    EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) where
  toFun y :=
    y + (((c - 1) * ⟪u, y⟫ - s * ⟪v, y⟫) • u +
         (s * ⟪u, y⟫ + (c - 1) * ⟪v, y⟫) • v)
  map_add' y₁ y₂ := by
    simp only [inner_add_right]
    have h1 : ((c - 1) * (⟪u, y₁⟫ + ⟪u, y₂⟫) - s * (⟪v, y₁⟫ + ⟪v, y₂⟫)) =
        ((c - 1) * ⟪u, y₁⟫ - s * ⟪v, y₁⟫) + ((c - 1) * ⟪u, y₂⟫ - s * ⟪v, y₂⟫) := by ring
    have h2 : (s * (⟪u, y₁⟫ + ⟪u, y₂⟫) + (c - 1) * (⟪v, y₁⟫ + ⟪v, y₂⟫)) =
        (s * ⟪u, y₁⟫ + (c - 1) * ⟪v, y₁⟫) + (s * ⟪u, y₂⟫ + (c - 1) * ⟪v, y₂⟫) := by ring
    rw [h1, h2, add_smul, add_smul]
    abel
  map_smul' a y := by
    simp only [inner_smul_right, RingHom.id_apply, smul_add, smul_smul]
    congr 1; congr 1 <;> congr 1 <;> ring

private lemma planeRotationLinearMap_inner_u {m : ℕ}
    {u v : EuclideanSpace ℝ (Fin (m + 1))} (hu : ‖u‖ = 1) (huv : ⟪u, v⟫ = 0)
    (c s : ℝ) (y : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪u, planeRotationLinearMap u v c s y⟫ = c * ⟪u, y⟫ - s * ⟪v, y⟫ := by
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  simp only [planeRotationLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
    inner_add_right, inner_smul_right, huu, huv, mul_one, mul_zero, add_zero]
  ring

private lemma planeRotationLinearMap_inner_v {m : ℕ}
    {u v : EuclideanSpace ℝ (Fin (m + 1))} (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
    (c s : ℝ) (y : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪v, planeRotationLinearMap u v c s y⟫ = s * ⟪u, y⟫ + c * ⟪v, y⟫ := by
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm, huv]
  simp only [planeRotationLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
    inner_add_right, inner_smul_right, hvv, hvu, mul_one, mul_zero, zero_add]
  ring

private lemma planeRotationLinearMap_apply_u {m : ℕ}
    {u v : EuclideanSpace ℝ (Fin (m + 1))} (hu : ‖u‖ = 1) (huv : ⟪u, v⟫ = 0) (c s : ℝ) :
    planeRotationLinearMap u v c s u = c • u + s • v := by
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm, huv]
  simp only [planeRotationLinearMap, LinearMap.coe_mk, AddHom.coe_mk, huu, hvu,
    mul_one, mul_zero, sub_zero, add_zero]
  rw [← add_assoc, sub_smul, one_smul, add_sub_cancel]

private lemma planeRotationLinearMap_apply_v {m : ℕ}
    {u v : EuclideanSpace ℝ (Fin (m + 1))} (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) (c s : ℝ) :
    planeRotationLinearMap u v c s v = (-s) • u + c • v := by
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  simp only [planeRotationLinearMap, LinearMap.coe_mk, AddHom.coe_mk, hvv, huv,
    mul_one, mul_zero, zero_sub, zero_add]
  rw [add_left_comm, sub_smul, one_smul, add_sub_cancel]

private lemma planeRotationLinearMap_apply_orth {m : ℕ}
    {u v w : EuclideanSpace ℝ (Fin (m + 1))} (huw : ⟪u, w⟫ = 0) (hvw : ⟪v, w⟫ = 0)
    (c s : ℝ) :
    planeRotationLinearMap u v c s w = w := by
  simp [planeRotationLinearMap, huw, hvw]

private lemma planeRotationLinearMap_norm {m : ℕ}
    {u v : EuclideanSpace ℝ (Fin (m + 1))} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
    {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (y : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖planeRotationLinearMap u v c s y‖ = ‖y‖ := by
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm, huv]
  have hsq : ‖planeRotationLinearMap u v c s y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [planeRotationLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
      inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, huu, hvv, huv, hvu]
    rw [real_inner_comm u y, real_inner_comm v y]
    linear_combination (⟪u, y⟫ ^ 2 + ⟪v, y⟫ ^ 2) * hcs
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma planeRotationLinearMap_comp_neg {m : ℕ}
    {u v : EuclideanSpace ℝ (Fin (m + 1))} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
    {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (y : EuclideanSpace ℝ (Fin (m + 1))) :
    planeRotationLinearMap u v c (-s) (planeRotationLinearMap u v c s y) = y := by
  set y' := planeRotationLinearMap u v c s y
  have h1 : ⟪u, y'⟫ = c * ⟪u, y⟫ - s * ⟪v, y⟫ :=
    planeRotationLinearMap_inner_u hu huv c s y
  have h2 : ⟪v, y'⟫ = s * ⟪u, y⟫ + c * ⟪v, y⟫ :=
    planeRotationLinearMap_inner_v hv huv c s y
  change y' + (((c - 1) * ⟪u, y'⟫ - -s * ⟪v, y'⟫) • u +
      (-s * ⟪u, y'⟫ + (c - 1) * ⟪v, y'⟫) • v) = y
  rw [h1, h2]
  dsimp only [y', planeRotationLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  have hcu : ((c - 1) * ⟪u, y⟫ - s * ⟪v, y⟫) +
      ((c - 1) * (c * ⟪u, y⟫ - s * ⟪v, y⟫) - -s * (s * ⟪u, y⟫ + c * ⟪v, y⟫)) = 0 := by
    linear_combination ⟪u, y⟫ * hcs
  have hcv : (s * ⟪u, y⟫ + (c - 1) * ⟪v, y⟫) +
      (-s * (c * ⟪u, y⟫ - s * ⟪v, y⟫) + (c - 1) * (s * ⟪u, y⟫ + c * ⟪v, y⟫)) = 0 := by
    linear_combination ⟪v, y⟫ * hcs
  have hvec : ∀ a₁ a₂ b₁ b₂ : ℝ,
      y + (a₁ • u + b₁ • v) + (a₂ • u + b₂ • v) = y + ((a₁ + a₂) • u + (b₁ + b₂) • v) := by
    intro a₁ a₂ b₁ b₂
    rw [add_smul, add_smul]
    abel
  rw [hvec, hcu, hcv, zero_smul, zero_smul, add_zero, add_zero]

private def planeRotationEquiv {m : ℕ}
    {u v : EuclideanSpace ℝ (Fin (m + 1))} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
    {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) where
  toLinearMap := planeRotationLinearMap u v c s
  invFun := planeRotationLinearMap u v c (-s)
  left_inv y := planeRotationLinearMap_comp_neg hu hv huv hcs y
  right_inv y := by
    have hcs' : c ^ 2 + (-s) ^ 2 = 1 := by linarith
    simpa [neg_neg] using planeRotationLinearMap_comp_neg hu hv huv hcs' y
  norm_map' y := planeRotationLinearMap_norm hu hv huv hcs y

private lemma det_planeRotationLinearMap {m : ℕ} (hm : 1 ≤ m)
    {u v : EuclideanSpace ℝ (Fin (m + 1))} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
    {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    LinearMap.det (planeRotationLinearMap u v c s) = 1 := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let i0 : Fin (m + 1) := ⟨0, by omega⟩
  let i1 : Fin (m + 1) := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let w : Fin (m + 1) → E := fun i ↦ if i = i0 then u else v
  let S : Set (Fin (m + 1)) := {i0, i1}
  have horthS : Orthonormal ℝ (S.domRestrict w) := by
    rw [orthonormal_iff_ite]
    intro ⟨a, ha⟩ ⟨b, hb⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · simp [w, hu]
    · have hne : (⟨i0, Set.mem_insert i0 {i1}⟩ : S) ≠
          ⟨i1, Set.mem_insert_of_mem i0 (Set.mem_singleton i1)⟩ :=
        fun h ↦ hi01 (congrArg Subtype.val h)
      simp [w, hi01.symm, hne, huv]
    · have hne : (⟨i1, Set.mem_insert_of_mem i0 (Set.mem_singleton i1)⟩ : S) ≠
          ⟨i0, Set.mem_insert i0 {i1}⟩ :=
        fun h ↦ hi01.symm (congrArg Subtype.val h)
      simp [w, hi01.symm, hne, real_inner_comm u v, huv]
    · simp [w, hi01.symm, hv]
  obtain ⟨b, hb⟩ := horthS.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
  have hb0 : b i0 = u := by
    have h := hb i0 (Set.mem_insert i0 {i1})
    simpa [w] using h
  have hb1 : b i1 = v := by
    have h := hb i1 (Set.mem_insert_of_mem i0 (Set.mem_singleton i1))
    simpa [w, hi01.symm] using h
  let e : Fin 2 ⊕ Fin (m - 1) ≃ Fin (m + 1) :=
    finSumFinEquiv.trans (finCongr (by omega))
  let ob' : OrthonormalBasis (Fin 2 ⊕ Fin (m - 1)) ℝ E := b.reindex e.symm
  let b' : Module.Basis (Fin 2 ⊕ Fin (m - 1)) ℝ E := ob'.toBasis
  have he0 : e (Sum.inl 0) = i0 := by ext; simp [e, i0]
  have he1 : e (Sum.inl 1) = i1 := by ext; simp [e, i1]
  have her0 : ∀ j : Fin (m - 1), e (Sum.inr j) ≠ i0 := by
    intro j h; have hv' := congrArg Fin.val h; simp [e, i0] at hv'
  have her1 : ∀ j : Fin (m - 1), e (Sum.inr j) ≠ i1 := by
    intro j h; have hv' := congrArg Fin.val h; simp [e, i1] at hv'; omega
  have hb' : ∀ p : Fin 2 ⊕ Fin (m - 1), b' p = b (e p) := by
    intro p
    simp [b', ob']
  have hrepr : ∀ (p : Fin 2 ⊕ Fin (m - 1)) (z : E), b'.repr z p = ⟪b (e p), z⟫ := by
    intro p z
    change ob'.repr z p = ⟪b (e p), z⟫
    rw [ob'.repr_apply_apply]
    simp [ob']
  have hmat : LinearMap.toMatrix b' b' (planeRotationLinearMap u v c s) =
      Matrix.fromBlocks !![c, -s; s, c] (0 : Matrix (Fin 2) (Fin (m - 1)) ℝ)
        (0 : Matrix (Fin (m - 1)) (Fin 2) ℝ) (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ) := by
    ext p q
    rw [LinearMap.toMatrix_apply, hrepr, hb']
    have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
    have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm, huv]
    cases q with
    | inl q₂ =>
      fin_cases q₂
      · dsimp only
        rw [Fin.zero_eta, he0, hb0, planeRotationLinearMap_apply_u hu huv c s]
        cases p with
        | inl p₂ =>
          fin_cases p₂
          · simp [he0, hb0, inner_add_right, inner_smul_right, hu, huv]
          · simp [he1, hb1, inner_add_right, inner_smul_right, hv, hvu]
        | inr p' =>
          have h1 : ⟪b (e (Sum.inr p')), u⟫ = 0 := by
            rw [← hb0]; exact b.orthonormal.2 (her0 p')
          have h2 : ⟪b (e (Sum.inr p')), v⟫ = 0 := by
            rw [← hb1]; exact b.orthonormal.2 (her1 p')
          simp [inner_add_right, inner_smul_right, h1, h2]
      · dsimp only
        rw [Fin.mk_one, he1, hb1, planeRotationLinearMap_apply_v hv huv c s]
        cases p with
        | inl p₂ =>
          fin_cases p₂
          · simp [he0, hb0, inner_add_right, inner_smul_right, hu, huv]
          · simp [he1, hb1, inner_add_right, inner_smul_right, hv, hvu]
        | inr p' =>
          have h1 : ⟪b (e (Sum.inr p')), u⟫ = 0 := by
            rw [← hb0]; exact b.orthonormal.2 (her0 p')
          have h2 : ⟪b (e (Sum.inr p')), v⟫ = 0 := by
            rw [← hb1]; exact b.orthonormal.2 (her1 p')
          simp [inner_add_right, inner_smul_right, h1, h2]
    | inr q' =>
      have huq : ⟪u, b (e (Sum.inr q'))⟫ = 0 := by
        rw [← hb0]; exact b.orthonormal.2 (her0 q').symm
      have hvq : ⟪v, b (e (Sum.inr q'))⟫ = 0 := by
        rw [← hb1]; exact b.orthonormal.2 (her1 q').symm
      rw [planeRotationLinearMap_apply_orth huq hvq c s]
      cases p with
      | inl p₂ =>
        fin_cases p₂
        · simp [he0, hb0, huq]
        · simp [he1, hb1, hvq]
      | inr p' =>
        simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
        by_cases hpq : p' = q'
        · subst hpq
          simp [b.orthonormal.1]
        · simp only [hpq, ↓reduceIte]
          exact b.orthonormal.2 fun h ↦ hpq (Sum.inr.inj (e.injective h))
  rw [← LinearMap.det_toMatrix b', hmat, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
    mul_one, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith [hcs]

private lemma bessel_pair_le {m : ℕ} {u v y : EuclideanSpace ℝ (Fin (m + 1))}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) :
    ⟪u, y⟫ ^ 2 + ⟪v, y⟫ ^ 2 ≤ ‖y‖ ^ 2 := by
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm, huv]
  have hnn : 0 ≤ ‖y - ⟪u, y⟫ • u - ⟪v, y⟫ • v‖ ^ 2 := sq_nonneg _
  rw [← real_inner_self_eq_norm_sq] at hnn
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, huu, hvv, huv, hvu] at hnn
  rw [real_inner_comm u y, real_inner_comm v y, real_inner_self_eq_norm_sq] at hnn
  linarith

private lemma planeRotationLinearMap_inner_ge {m : ℕ}
    {u v : EuclideanSpace ℝ (Fin (m + 1))} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
    {c s : ℝ} (hc : c ≤ 1) (y : UnitSphere m) :
    c ≤ ⟪(y : EuclideanSpace ℝ (Fin (m + 1))),
      planeRotationLinearMap u v c s (y : EuclideanSpace ℝ (Fin (m + 1)))⟫ := by
  let yE : EuclideanSpace ℝ (Fin (m + 1)) := (y : EuclideanSpace ℝ (Fin (m + 1)))
  have hy1 : ‖yE‖ = 1 := norm_coe_unitSphere y
  have hbes : ⟪u, yE⟫ ^ 2 + ⟪v, yE⟫ ^ 2 ≤ 1 := by
    simpa [hy1] using bessel_pair_le hu hv huv (y := yE)
  have hval : ⟪yE, planeRotationLinearMap u v c s yE⟫ =
      1 + (c - 1) * (⟪u, yE⟫ ^ 2 + ⟪v, yE⟫ ^ 2) := by
    simp only [planeRotationLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
      inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hy1, one_pow]
    rw [real_inner_comm yE u, real_inner_comm yE v]
    ring
  rw [hval]
  nlinarith

/-- **Lemma 3.4** (`lma:GeodesicRotation`, `content.tex:252–285`): for any `x, x' ∈ S^m`
(`m ≥ 1`), there exists a special orthogonal linear isometry `r ∈ SO(m+1)` sending `x ↦ x'`
such that `min_{y ∈ S^m} ⟪y, r y⟫ = ⟪x, x'⟫`. -/
theorem exists_geodesic_rotation {m : ℕ} (hm : 1 ≤ m) (x x' : UnitSphere m) :
    ∃ r : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)),
      LinearMap.det r.toLinearMap = 1 ∧
      r x = x' ∧
      (∀ y : UnitSphere m,
        ⟪(x : EuclideanSpace ℝ (Fin (m + 1))), (x' : EuclideanSpace ℝ (Fin (m + 1)))⟫ ≤
          ⟪(y : EuclideanSpace ℝ (Fin (m + 1))), r y⟫) ∧
      ∃ y : UnitSphere m,
        ⟪(y : EuclideanSpace ℝ (Fin (m + 1))), r y⟫ =
          ⟪(x : EuclideanSpace ℝ (Fin (m + 1))), (x' : EuclideanSpace ℝ (Fin (m + 1)))⟫ := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  by_cases heq : x = x'
  · subst heq
    refine ⟨LinearIsometryEquiv.refl ℝ E, by simp, rfl, fun y ↦ ?_, x, rfl⟩
    change ⟪(x : E), (x : E)⟫ ≤ ⟪(y : E), (y : E)⟫
    rw [inner_self_coe_unitSphere, inner_self_coe_unitSphere]
  · by_cases hneg : (x' : E) = -(x : E)
    · obtain ⟨v, hvnorm, hxv⟩ := exists_unit_orthogonal hm x
      have hxnorm : ‖(x : E)‖ = 1 := norm_coe_unitSphere x
      have hcs : (-1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 1 := by norm_num
      let r := planeRotationEquiv hxnorm hvnorm hxv hcs
      refine ⟨r, det_planeRotationLinearMap hm hxnorm hvnorm hxv hcs, ?_, ?_, x, ?_⟩
      · change planeRotationLinearMap (x : E) v (-1) 0 (x : E) = (x' : E)
        rw [planeRotationLinearMap_apply_u hxnorm hxv (-1) 0, hneg]
        simp
      · intro y
        have hxx' : ⟪(x : E), (x' : E)⟫ = -1 := by
          rw [hneg, inner_neg_right, inner_self_coe_unitSphere]
        rw [hxx']
        exact planeRotationLinearMap_inner_ge hxnorm hvnorm hxv (by norm_num) y
      · change ⟪(x : E), planeRotationLinearMap (x : E) v (-1) 0 (x : E)⟫ = ⟪(x : E), (x' : E)⟫
        rw [planeRotationLinearMap_apply_u hxnorm hxv (-1) 0, hneg]
        simp
    · set c : ℝ := ⟪(x : E), (x' : E)⟫
      have hxnorm : ‖(x : E)‖ = 1 := norm_coe_unitSphere x
      have hx'norm : ‖(x' : E)‖ = 1 := norm_coe_unitSphere x'
      have hc_le : c ≤ 1 := by
        have h := real_inner_le_norm (x : E) (x' : E)
        simpa [c, hxnorm, hx'norm] using h
      have hc_ge : -1 ≤ c := by
        have h := abs_real_inner_le_norm (x : E) (x' : E)
        rw [hxnorm, hx'norm, mul_one, abs_le] at h
        exact h.1
      have hc_lt : c < 1 := by
        refine lt_of_le_of_ne hc_le fun h1 ↦ heq (Subtype.ext ?_)
        exact (inner_eq_one_iff_of_norm_eq_one hxnorm hx'norm).mp h1
      have hc_gt : -1 < c := by
        refine lt_of_le_of_ne hc_ge fun h1 ↦ hneg ?_
        have hneg1 : ⟪(x : E), -(x' : E)⟫ = 1 := by
          rw [inner_neg_right]; change -c = 1; linarith
        have hnx' : ‖-(x' : E)‖ = 1 := by rw [norm_neg, hx'norm]
        have heq' : (x : E) = -(x' : E) :=
          (inner_eq_one_iff_of_norm_eq_one hxnorm hnx').mp hneg1
        rw [heq', neg_neg]
      have h1mc2_pos : 0 < 1 - c ^ 2 := by nlinarith
      set s : ℝ := Real.sqrt (1 - c ^ 2)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr h1mc2_pos
      have hs_sq : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt h1mc2_pos.le
      have hcs : c ^ 2 + s ^ 2 = 1 := by linarith
      set v : E := s⁻¹ • ((x' : E) - c • (x : E))
      have hxv : ⟪(x : E), v⟫ = 0 := by
        simp only [v, inner_smul_right, inner_sub_right, inner_self_coe_unitSphere, mul_one]
        change s⁻¹ * (c - c) = 0
        ring
      have hvnorm : ‖v‖ = 1 := by
        have hsq : ‖(x' : E) - c • (x : E)‖ ^ 2 = s ^ 2 := by
          rw [norm_sub_sq_real, hx'norm, norm_smul, Real.norm_eq_abs, hxnorm, mul_one,
            sq_abs, inner_smul_right, real_inner_comm (x : E) (x' : E)]
          change 1 ^ 2 - 2 * (c * c) + c ^ 2 = s ^ 2
          linarith
        have hnorm_sub : ‖(x' : E) - c • (x : E)‖ = s :=
          (sq_eq_sq₀ (norm_nonneg _) hs_pos.le).mp hsq
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos), hnorm_sub,
          inv_mul_cancel₀ hs_pos.ne']
      let r := planeRotationEquiv hxnorm hvnorm hxv hcs
      refine ⟨r, det_planeRotationLinearMap hm hxnorm hvnorm hxv hcs, ?_, ?_, x, ?_⟩
      · change planeRotationLinearMap (x : E) v c s (x : E) = (x' : E)
        rw [planeRotationLinearMap_apply_u hxnorm hxv c s]
        simp only [v, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul, add_sub_cancel]
      · intro y
        exact planeRotationLinearMap_inner_ge hxnorm hvnorm hxv hc_le y
      · change ⟪(x : E), planeRotationLinearMap (x : E) v c s (x : E)⟫ = c
        rw [planeRotationLinearMap_apply_u hxnorm hxv c s]
        simp only [v, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul, add_sub_cancel]
        rfl

/-! ### Householder reflection and rotational invariance of `uniformSphereMeasure` -/

private lemma exists_linearIsometryEquiv_map_unitSphere {m : ℕ} (a b : UnitSphere m) :
    ∃ r : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)),
      r a = b := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  by_cases hab : a = b
  · subst hab; exact ⟨LinearIsometryEquiv.refl ℝ E, rfl⟩
  · set w : E := (a : E) - (b : E)
    have hwne : w ≠ 0 := sub_ne_zero.mpr (fun h ↦ hab (Subtype.ext h))
    have hwnorm_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hwne)
    set α : ℝ := 2 / ‖w‖ ^ 2
    have hαw : α * ‖w‖ ^ 2 = 2 := div_mul_cancel₀ 2 hwnorm_pos.ne'
    let H : E →ₗ[ℝ] E :=
      { toFun := fun y ↦ y - (α * ⟪w, y⟫) • w
        map_add' := fun y₁ y₂ ↦ by
          simp only [inner_add_right, mul_add, add_smul]
          abel
        map_smul' := fun c y ↦ by
          simp only [inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]
          congr 2; ring }
    have hH_inv : ∀ y : E, H (H y) = y := by
      intro y
      have hw_Hy : ⟪w, H y⟫ = -⟪w, y⟫ := by
        simp only [H, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_right, inner_smul_right,
          real_inner_self_eq_norm_sq]
        have : α * ⟪w, y⟫ * ‖w‖ ^ 2 = (α * ‖w‖ ^ 2) * ⟪w, y⟫ := by ring
        rw [this, hαw]; ring
      change (y - (α * ⟪w, y⟫) • w) - (α * ⟪w, H y⟫) • w = y
      rw [hw_Hy, mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hH_norm : ∀ y : E, ‖H y‖ = ‖y‖ := by
      intro y
      have hsq : ‖H y‖ ^ 2 = ‖y‖ ^ 2 := by
        simp only [H, LinearMap.coe_mk, AddHom.coe_mk, norm_sub_sq_real, norm_smul,
          Real.norm_eq_abs, inner_smul_right, real_inner_comm w y]
        rw [mul_pow, sq_abs]
        linear_combination (α * ⟪w, y⟫ ^ 2) * hαw
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    let r : E ≃ₗᵢ[ℝ] E :=
      { toLinearMap := H
        invFun := H
        left_inv := hH_inv
        right_inv := hH_inv
        norm_map' := hH_norm }
    refine ⟨r, ?_⟩
    change (a : E) - (α * ⟪w, (a : E)⟫) • w = (b : E)
    have hwa : 2 * ⟪w, (a : E)⟫ = ‖w‖ ^ 2 := by
      have ha1 : ‖(a : E)‖ = 1 := norm_coe_unitSphere a
      have hb1 : ‖(b : E)‖ = 1 := norm_coe_unitSphere b
      have hsq : ‖w‖ ^ 2 = 2 - 2 * ⟪(a : E), (b : E)⟫ := by
        simp only [w, norm_sub_sq_real, ha1, hb1, one_pow]; ring
      have hin : ⟪w, (a : E)⟫ = 1 - ⟪(a : E), (b : E)⟫ := by
        simp only [w, inner_sub_left]
        rw [inner_self_coe_unitSphere, real_inner_comm (a : E) (b : E)]
      linarith
    have hαwa : α * ⟪w, (a : E)⟫ = 1 := by
      have h1 : α * ⟪w, (a : E)⟫ * 2 = 2 := by
        calc α * ⟪w, (a : E)⟫ * 2 = α * (2 * ⟪w, (a : E)⟫) := by ring
          _ = α * ‖w‖ ^ 2 := by rw [hwa]
          _ = 2 := hαw
      linarith
    rw [hαwa, one_smul]
    simp [w]

private lemma integral_comp_unitSphereEquiv {m : ℕ}
    (r : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    {f : UnitSphere m → ℝ} (hf : Continuous f) :
    ∫ y : UnitSphere m, f (r.unitSphereEquiv y)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1))) =
      ∫ y : UnitSphere m, f y
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1))) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let μ := TauCeti.Probability.uniformSphereMeasure E
  have hfun : (r.unitSphereEquiv : UnitSphere m → UnitSphere m) =
      Subtype.map r (fun x hx ↦ by simpa using hx) :=
    funext fun y ↦ Subtype.ext (LinearIsometryEquiv.coe_unitSphereEquiv_apply r y)
  have hmap : μ.map r.unitSphereEquiv = μ := by
    rw [hfun]
    exact r.map_uniformSphereMeasure
  have hmeas : AEMeasurable r.unitSphereEquiv μ :=
    r.isometry_unitSphereEquiv.continuous.measurable.aemeasurable
  have hfmeas : AEStronglyMeasurable f (μ.map r.unitSphereEquiv) :=
    hf.aestronglyMeasurable
  rw [← integral_map hmeas hfmeas, hmap]

private lemma integral_comp_inner_uniformSphere_eq {m : ℕ} {g : ℝ → ℝ} (hg : Continuous g)
    (x₁ x₂ : UnitSphere m) :
    ∫ y : UnitSphere m, g ⟪(x₁ : EuclideanSpace ℝ (Fin (m + 1))),
        (y : EuclideanSpace ℝ (Fin (m + 1)))⟫
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1))) =
      ∫ y : UnitSphere m, g ⟪(x₂ : EuclideanSpace ℝ (Fin (m + 1))),
        (y : EuclideanSpace ℝ (Fin (m + 1)))⟫
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1))) := by
  set E := EuclideanSpace ℝ (Fin (m + 1))
  obtain ⟨r, hr⟩ := exists_linearIsometryEquiv_map_unitSphere x₁ x₂
  have hf : Continuous (fun y : UnitSphere m ↦ g ⟪(x₂ : E), (y : E)⟫) :=
    hg.comp (continuous_const.inner continuous_subtype_val)
  rw [← integral_comp_unitSphereEquiv r hf]
  congr 1; ext y
  rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply, ← hr, r.inner_map_map]

/-! ### Constructive spherical Jackson kernel and operator -/

/-- Univariate Dirichlet polynomial `D_k(t) = 1 + 2 ∑_{j=1}^{k-1} T_j(t)`. -/
def dirichletPoly (k : ℕ) : Polynomial ℝ :=
  1 + 2 • ∑ j ∈ Finset.Ico 1 k, Polynomial.Chebyshev.T ℝ j

/-- Definitional unfolding of `dirichletPoly`. -/
theorem dirichletPoly_def (k : ℕ) :
    dirichletPoly k = 1 + 2 • ∑ j ∈ Finset.Ico 1 k, Polynomial.Chebyshev.T ℝ j :=
  (rfl)

/-- Degree bound for `dirichletPoly`: for `1 ≤ k`, `natDegree (dirichletPoly k) ≤ k - 1`. -/
theorem dirichletPoly_natDegree_le {k : ℕ} (hk : 1 ≤ k) :
    (dirichletPoly k).natDegree ≤ k - 1 := by
  rw [dirichletPoly_def]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
  have h2 : (2 • ∑ j ∈ Finset.Ico 1 k, Polynomial.Chebyshev.T ℝ j).natDegree ≤
      (∑ j ∈ Finset.Ico 1 k, Polynomial.Chebyshev.T ℝ j).natDegree := by
    rw [nsmul_eq_mul]
    exact (Polynomial.natDegree_mul_le).trans (by simp)
  refine h2.trans (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_)
  have hjk : j ≤ k - 1 := by
    have := (Finset.mem_Ico.mp hj).2
    omega
  have hT : (Polynomial.Chebyshev.T ℝ (j : ℤ)).natDegree = j := by
    simp
  exact hT.le.trans hjk

/-- Trigonometric Dirichlet kernel identity: for `1 ≤ k`,
`D_k(cos θ) * sin(θ / 2) = sin((k - 1/2) * θ)`. -/
theorem dirichletPoly_eval_cos_mul_sin {k : ℕ} (hk : 1 ≤ k) (θ : ℝ) :
    (dirichletPoly k).eval (Real.cos θ) * Real.sin (θ / 2) =
      Real.sin (((k : ℝ) - 1 / 2) * θ) := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [dirichletPoly_def, Finset.Ico_self, Finset.sum_empty, smul_zero, add_zero,
      Polynomial.eval_one, one_mul, Nat.cast_one]
    congr 1; ring
  | succ k hk ih =>
    have hstep : dirichletPoly (k + 1) = dirichletPoly k + 2 • Polynomial.Chebyshev.T ℝ k := by
      simp only [dirichletPoly_def]
      rw [Finset.sum_Ico_succ_top hk, smul_add, add_assoc]
    rw [hstep, Polynomial.eval_add, add_mul, ih, nsmul_eq_mul, Polynomial.eval_mul,
      Polynomial.eval_natCast, Nat.cast_ofNat, Polynomial.Chebyshev.T_real_cos, Int.cast_natCast]
    have htrig : 2 * Real.cos ((k : ℝ) * θ) * Real.sin (θ / 2) =
        Real.sin ((((k + 1 : ℕ) : ℝ) - 1 / 2) * θ) - Real.sin (((k : ℝ) - 1 / 2) * θ) := by
      have h1 : (((k + 1 : ℕ) : ℝ) - 1 / 2) * θ = (k : ℝ) * θ + θ / 2 := by push_cast; ring
      have h2 : ((k : ℝ) - 1 / 2) * θ = (k : ℝ) * θ - θ / 2 := by ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]
      ring
    linarith

private lemma dirichletPoly_eval_one {k : ℕ} (hk : 1 ≤ k) :
    (dirichletPoly k).eval 1 = 2 * (k : ℝ) - 1 := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp [dirichletPoly_def]
    norm_num
  | succ k hk ih =>
    have hstep : dirichletPoly (k + 1) = dirichletPoly k + 2 • Polynomial.Chebyshev.T ℝ k := by
      simp only [dirichletPoly_def]
      rw [Finset.sum_Ico_succ_top hk, smul_add, add_assoc]
    rw [hstep, Polynomial.eval_add, ih, nsmul_eq_mul, Polynomial.eval_mul,
      Polynomial.eval_natCast, Nat.cast_ofNat]
    have hT1 : (Polynomial.Chebyshev.T ℝ k).eval 1 = 1 := by
      simp
    rw [hT1]
    push_cast; ring

/-- Unnormalized spherical Jackson polynomial `P_{m,n}(t) = D_{⌊n/(2(m+1))⌋+1}(t)^{2(m+1)}`. -/
def rawJacksonPoly (m n : ℕ) : Polynomial ℝ :=
  (dirichletPoly (n / (2 * (m + 1)) + 1)) ^ (2 * (m + 1))

/-- Definitional unfolding of `rawJacksonPoly`. -/
theorem rawJacksonPoly_def (m n : ℕ) :
    rawJacksonPoly m n = (dirichletPoly (n / (2 * (m + 1)) + 1)) ^ (2 * (m + 1)) :=
  (rfl)

/-- Degree bound for `rawJacksonPoly`: `natDegree (rawJacksonPoly m n) ≤ n`. -/
theorem rawJacksonPoly_natDegree_le (m n : ℕ) :
    (rawJacksonPoly m n).natDegree ≤ n := by
  rw [rawJacksonPoly_def]
  have h1 : ((dirichletPoly (n / (2 * (m + 1)) + 1)) ^ (2 * (m + 1))).natDegree ≤
      (2 * (m + 1)) * (dirichletPoly (n / (2 * (m + 1)) + 1)).natDegree :=
    Polynomial.natDegree_pow_le
  have h2 : (dirichletPoly (n / (2 * (m + 1)) + 1)).natDegree ≤ n / (2 * (m + 1)) := by
    simpa using dirichletPoly_natDegree_le (k := n / (2 * (m + 1)) + 1) (Nat.le_add_left 1 _)
  exact h1.trans ((Nat.mul_le_mul_left _ h2).trans (Nat.mul_div_le n (2 * (m + 1))))

/-- Nonnegativity of `rawJacksonPoly`: `0 ≤ (rawJacksonPoly m n).eval t` for all `t : ℝ`. -/
theorem rawJacksonPoly_nonneg (m n : ℕ) (t : ℝ) :
    0 ≤ (rawJacksonPoly m n).eval t := by
  rw [rawJacksonPoly_def, Polynomial.eval_pow, pow_mul']
  exact sq_nonneg _

/-- Canonical base point `e₀ ∈ S^m` used to define `jacksonNormConst`. -/
def sphereBasePoint (m : ℕ) : UnitSphere m :=
  ⟨EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ), by
    simp [PiLp.norm_single]⟩

/-- Normalization constant `c_{m,n} = ∫_{S^m} P_{m,n}(⟪e₀, y⟫) dμ(y)`. -/
def jacksonNormConst (m n : ℕ) : ℝ :=
  ∫ y : UnitSphere m,
    (rawJacksonPoly m n).eval
      ⟪(sphereBasePoint m : EuclideanSpace ℝ (Fin (m + 1))),
        (y : EuclideanSpace ℝ (Fin (m + 1)))⟫
    ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1)))

/-- Definitional unfolding of `jacksonNormConst`. -/
theorem jacksonNormConst_def (m n : ℕ) :
    jacksonNormConst m n =
      ∫ y : UnitSphere m,
        (rawJacksonPoly m n).eval
          ⟪(sphereBasePoint m : EuclideanSpace ℝ (Fin (m + 1))),
            (y : EuclideanSpace ℝ (Fin (m + 1)))⟫
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1))) :=
  (rfl)

/-- Rotational invariance of the unnormalized Jackson integral on `S^m`. -/
theorem integral_rawJacksonPoly_eq_jacksonNormConst (m n : ℕ) (x : UnitSphere m) :
    ∫ y : UnitSphere m,
      (rawJacksonPoly m n).eval
        ⟪(x : EuclideanSpace ℝ (Fin (m + 1))), (y : EuclideanSpace ℝ (Fin (m + 1)))⟫
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1))) =
    jacksonNormConst m n :=
  integral_comp_inner_uniformSphere_eq (rawJacksonPoly m n).continuous x (sphereBasePoint m)

/-- Strict positivity of the Jackson normalization constant `0 < jacksonNormConst m n`. -/
theorem jacksonNormConst_pos (m n : ℕ) : 0 < jacksonNormConst m n := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let μ := TauCeti.Probability.uniformSphereMeasure E
  let f : UnitSphere m → ℝ := fun y ↦
    (rawJacksonPoly m n).eval ⟪(sphereBasePoint m : E), (y : E)⟫
  have hf_cont : Continuous f :=
    (rawJacksonPoly m n).continuous.comp (continuous_const.inner continuous_subtype_val)
  have hf_nn : ∀ y, 0 ≤ f y := fun y ↦ rawJacksonPoly_nonneg m n _
  have hf_pos0 : 0 < f (sphereBasePoint m) := by
    dsimp only [f]
    rw [inner_self_coe_unitSphere, rawJacksonPoly_def, Polynomial.eval_pow,
      dirichletPoly_eval_one (Nat.le_add_left 1 _)]
    have hk : (1 : ℝ) ≤ (n / (2 * (m + 1)) + 1 : ℕ) := by
      exact_mod_cast (Nat.le_add_left 1 (n / (2 * (m + 1))))
    exact pow_pos (by linarith) _
  set ε : ℝ := f (sphereBasePoint m) / 2
  have hε_pos : 0 < ε := half_pos hf_pos0
  set U : Set (UnitSphere m) := {y | ε < f y}
  have hU_open : IsOpen U := isOpen_lt continuous_const hf_cont
  have hU_mem : sphereBasePoint m ∈ U := by
    change f (sphereBasePoint m) / 2 < f (sphereBasePoint m)
    linarith
  have hU_pos : 0 < μ U := by
    have hsupp : sphereBasePoint m ∈ μ.support := by
      rw [TauCeti.Probability.support_uniformSphereMeasure]
      exact Set.mem_univ _
    have hfreq := Measure.mem_support_iff.mp hsupp
    have hev : ∀ᶠ s in (𝓝 (sphereBasePoint m)).smallSets, s ⊆ U :=
      Filter.eventually_smallSets.mpr ⟨U, hU_open.mem_nhds hU_mem, fun _ h ↦ h⟩
    obtain ⟨s, hs_sub, hs_pos⟩ := (hev.and_frequently hfreq).exists
    exact lt_of_lt_of_le hs_pos (measure_mono hs_sub)
  have hμU_real_pos : 0 < μ.real U := by
    rw [Measure.real]
    exact ENNReal.toReal_pos hU_pos.ne' (measure_ne_top μ U)
  have hf_int : Integrable f μ :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hind_int : Integrable (U.indicator fun _ ↦ ε) μ :=
    (integrable_const ε).indicator hU_open.measurableSet
  have hle : ∀ y, (U.indicator (fun _ ↦ ε) y) ≤ f y := by
    intro y
    by_cases hy : y ∈ U
    · rw [Set.indicator_of_mem hy]; exact le_of_lt hy
    · rw [Set.indicator_of_notMem hy]; exact hf_nn y
  have hint_le : ∫ y, U.indicator (fun _ ↦ ε) y ∂μ ≤ ∫ y, f y ∂μ :=
    integral_mono hind_int hf_int hle
  rw [integral_indicator hU_open.measurableSet, setIntegral_const, smul_eq_mul] at hint_le
  exact lt_of_lt_of_le (mul_pos hμU_real_pos hε_pos) hint_le

/-- Normalized spherical Jackson kernel polynomial `κ_{m,n} = c_{m,n}⁻¹ • P_{m,n}`
(`content.tex` eq. (17)). -/
def sphereJacksonKernel (m n : ℕ) : Polynomial ℝ :=
  (jacksonNormConst m n)⁻¹ • rawJacksonPoly m n

/-- Definitional unfolding of `sphereJacksonKernel`. -/
theorem sphereJacksonKernel_def (m n : ℕ) :
    sphereJacksonKernel m n = (jacksonNormConst m n)⁻¹ • rawJacksonPoly m n :=
  (rfl)

/-- Degree bound for `sphereJacksonKernel`: `natDegree (sphereJacksonKernel m n) ≤ n`. -/
theorem sphereJacksonKernel_natDegree_le (m n : ℕ) :
    (sphereJacksonKernel m n).natDegree ≤ n := by
  rw [sphereJacksonKernel_def]
  exact (Polynomial.natDegree_smul_le _ _).trans (rawJacksonPoly_natDegree_le m n)

/-- Nonnegativity of `sphereJacksonKernel`: `0 ≤ (sphereJacksonKernel m n).eval t` for all `t`. -/
theorem sphereJacksonKernel_nonneg (m n : ℕ) (t : ℝ) :
    0 ≤ (sphereJacksonKernel m n).eval t := by
  rw [sphereJacksonKernel_def, Polynomial.eval_smul, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (jacksonNormConst_pos m n).le) (rawJacksonPoly_nonneg m n t)

/-- Unit integral normalization (`content.tex` eq. (17)):
`∫_{S^m} κ_{m,n}(⟪x, y⟫) dμ(y) = 1` for every `x ∈ S^m`. -/
theorem sphereJacksonKernel_integral_eq_one (m n : ℕ) (x : UnitSphere m) :
    ∫ y : UnitSphere m,
      (sphereJacksonKernel m n).eval
        ⟪(x : EuclideanSpace ℝ (Fin (m + 1))), (y : EuclideanSpace ℝ (Fin (m + 1)))⟫
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1))) = 1 := by
  simp only [sphereJacksonKernel_def, Polynomial.eval_smul, smul_eq_mul]
  rw [integral_const_mul, integral_rawJacksonPoly_eq_jacksonNormConst,
    inv_mul_cancel₀ (jacksonNormConst_pos m n).ne']

/-- Spherical Jackson convolution operator `[K_n φ](x) = ∫_{S^m} φ(y) κ_{m,n}(⟪x, y⟫) dμ(y)`
(`content.tex` eq. (18)). -/
def sphereJacksonOp (m n : ℕ) (φ : C(UnitSphere m, ℝ)) : C(UnitSphere m, ℝ) where
  toFun x :=
    ∫ y : UnitSphere m,
      φ y * (sphereJacksonKernel m n).eval
        ⟪(x : EuclideanSpace ℝ (Fin (m + 1))), (y : EuclideanSpace ℝ (Fin (m + 1)))⟫
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1)))
  continuous_toFun := by
    set E := EuclideanSpace ℝ (Fin (m + 1))
    set μ := TauCeti.Probability.uniformSphereMeasure E
    let F : UnitSphere m → UnitSphere m → ℝ := fun x y ↦
      φ y * (sphereJacksonKernel m n).eval ⟪(x : E), (y : E)⟫
    have hF_cont : Continuous (Function.uncurry F) :=
      (φ.continuous.comp continuous_snd).mul
        ((sphereJacksonKernel m n).continuous.comp
          ((continuous_subtype_val.comp continuous_fst).inner
            (continuous_subtype_val.comp continuous_snd)))
    obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image (hF_cont.norm.continuousOn)
    refine continuous_of_dominated (bound := fun _ ↦ M)
      (fun x ↦ (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun x ↦ Filter.Eventually.of_forall fun y ↦ hM ⟨(x, y), Set.mem_univ _, rfl⟩)
      (integrable_const M)
      (Filter.Eventually.of_forall fun y ↦
        hF_cont.comp (continuous_id.prodMk continuous_const))

/-- Pointwise evaluation formula for `sphereJacksonOp`. -/
@[simp]
theorem sphereJacksonOp_apply (m n : ℕ) (φ : C(UnitSphere m, ℝ)) (x : UnitSphere m) :
    sphereJacksonOp m n φ x =
      ∫ y : UnitSphere m,
        φ y * (sphereJacksonKernel m n).eval
          ⟪(x : EuclideanSpace ℝ (Fin (m + 1))), (y : EuclideanSpace ℝ (Fin (m + 1)))⟫
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1))) :=
  (rfl)

/-- `sphereJacksonOp m n φ` is the restriction to `S^m` of a multivariate polynomial of total
degree at most `n` (`content.tex` §3.3). -/
theorem sphereJacksonOp_isPolyOfDegreeLe (m n : ℕ) (φ : C(UnitSphere m, ℝ)) :
    IsPolyOfDegreeLe n (sphereJacksonOp m n φ) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let μ := TauCeti.Probability.uniformSphereMeasure E
  let K := sphereJacksonKernel m n
  have hKdeg : K.natDegree ≤ n := sphereJacksonKernel_natDegree_le m n
  let c : (d : ℕ) → (Fin d → Fin (m + 1)) → ℝ := fun d f ↦
    ∫ y : UnitSphere m, φ y * K.coeff d * ∏ j : Fin d, (y : E) (f j) ∂μ
  let P : MvPolynomial (Fin (m + 1)) ℝ :=
    ∑ d ∈ Finset.range (n + 1), ∑ f : Fin d → Fin (m + 1),
      MvPolynomial.C (c d f) * ∏ j : Fin d, MvPolynomial.X (f j)
  rw [isPolyOfDegreeLe_iff]
  refine ⟨P, ?_, ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd ↦ ?_)
    have hdn : d ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun f _ ↦ ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    simp [MvPolynomial.totalDegree_X, hdn]
  · intro x
    rw [sphereJacksonOp_apply]
    change (∫ y : UnitSphere m, φ y * K.eval ⟪(x : E), (y : E)⟫ ∂μ) = _
    have hKeval : ∀ y : UnitSphere m,
        φ y * K.eval ⟪(x : E), (y : E)⟫ =
          ∑ d ∈ Finset.range (n + 1), ∑ f : Fin d → Fin (m + 1),
            (φ y * K.coeff d * ∏ j : Fin d, (y : E) (f j)) *
              ∏ j : Fin d, (x : E) (f j) := by
      intro y
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hKdeg), Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hinner : ⟪(x : E), (y : E)⟫ = ∑ i : Fin (m + 1), (x : E) i * (y : E) i := by
        simp [PiLp.inner_apply, mul_comm]
      rw [hinner, Fintype.sum_pow, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [Finset.prod_mul_distrib]
      ring
    simp_rw [hKeval]
    have hcont_prod : ∀ {ι : Type} (s : Finset ι) (g : ι → UnitSphere m → ℝ),
        (∀ i ∈ s, Continuous (g i)) → Continuous (fun y ↦ ∏ i ∈ s, g i y) := by
      intro ι s g hg
      classical
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a t ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact (hg a (Finset.mem_insert_self a t)).mul
          (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    have hint_sum : ∀ {ι : Type} (s : Finset ι) (g : ι → UnitSphere m → ℝ),
        (∀ i ∈ s, Integrable (g i) μ) →
        Integrable (fun y ↦ ∑ i ∈ s, g i y) μ ∧
        (∫ y, (∑ i ∈ s, g i y) ∂μ = ∑ i ∈ s, ∫ y, g i y ∂μ) := by
      intro ι s g hg
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        obtain ⟨hi1, hi2⟩ := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
        have ha' := hg a (Finset.mem_insert_self a t)
        simp_rw [Finset.sum_insert ha]
        exact ⟨ha'.add hi1, by rw [integral_add ha' hi1, hi2]⟩
    have hint_term : ∀ (d : ℕ) (f : Fin d → Fin (m + 1)),
        Integrable (fun y : UnitSphere m ↦
          (φ y * K.coeff d * ∏ j : Fin d, (y : E) (f j)) * ∏ j : Fin d, (x : E) (f j)) μ := by
      intro d f
      have hprod : Continuous (fun y : UnitSphere m ↦ ∏ j : Fin d, (y : E) (f j)) :=
        hcont_prod Finset.univ (fun j y ↦ (y : E) (f j)) fun j _ ↦
          (EuclideanSpace.proj (f j)).continuous.comp continuous_subtype_val
      have hcont : Continuous (fun y : UnitSphere m ↦
          (φ y * K.coeff d * ∏ j : Fin d, (y : E) (f j)) * ∏ j : Fin d, (x : E) (f j)) :=
        ((φ.continuous.mul continuous_const).mul hprod).mul continuous_const
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hsum1 := (hint_sum (Finset.range (n + 1))
      (fun d y ↦ ∑ f : Fin d → Fin (m + 1),
        (φ y * K.coeff d * ∏ j : Fin d, (y : E) (f j)) * ∏ j : Fin d, (x : E) (f j))
      fun d _ ↦ (hint_sum Finset.univ
        (fun (f : Fin d → Fin (m + 1)) (y : UnitSphere m) ↦
          (φ y * K.coeff d * ∏ j : Fin d, (y : E) (f j)) * ∏ j : Fin d, (x : E) (f j))
        fun f _ ↦ hint_term d f).1).2
    rw [hsum1]
    have hsum2 : ∀ d ∈ Finset.range (n + 1),
        (∫ y : UnitSphere m, ∑ f : Fin d → Fin (m + 1),
          (φ y * K.coeff d * ∏ j : Fin d, (y : E) (f j)) * ∏ j : Fin d, (x : E) (f j) ∂μ) =
        ∑ f : Fin d → Fin (m + 1),
          (∫ y : UnitSphere m, φ y * K.coeff d * ∏ j : Fin d, (y : E) (f j) ∂μ) *
            ∏ j : Fin d, (x : E) (f j) := fun d _ ↦ by
      rw [(hint_sum Finset.univ
        (fun (f : Fin d → Fin (m + 1)) (y : UnitSphere m) ↦
          (φ y * K.coeff d * ∏ j : Fin d, (y : E) (f j)) * ∏ j : Fin d, (x : E) (f j))
        fun f _ ↦ hint_term d f).2]
      exact Finset.sum_congr rfl fun f _ ↦ integral_mul_const _ _
    rw [Finset.sum_congr rfl hsum2]
    simp only [P, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X, c]

/-- `O(m + 1)`-equivariance of `sphereJacksonOp` (`content.tex:291–294`). -/
theorem sphereJacksonOp_rotation_equivariant (m n : ℕ) (φ : C(UnitSphere m, ℝ))
    (r : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (x : UnitSphere m) :
    sphereJacksonOp m n φ (r.unitSphereEquiv x) =
      sphereJacksonOp m n
        (φ.comp ⟨r.unitSphereEquiv, r.isometry_unitSphereEquiv.continuous⟩) x := by
  set E := EuclideanSpace ℝ (Fin (m + 1))
  rw [sphereJacksonOp_apply, sphereJacksonOp_apply]
  have hf : Continuous (fun y : UnitSphere m ↦
      φ y * (sphereJacksonKernel m n).eval ⟪(r.unitSphereEquiv x : E), (y : E)⟫) :=
    φ.continuous.mul
      ((sphereJacksonKernel m n).continuous.comp (continuous_const.inner continuous_subtype_val))
  rw [← integral_comp_unitSphereEquiv r hf]
  congr 1; ext y
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    LinearIsometryEquiv.coe_unitSphereEquiv_apply, r.inner_map_map]

/-! ### Theorem 3.5: Lipschitz preservation under `sphereJacksonOp` -/

/-- **Theorem 3.5** (`thm:polynomial_approximation_is_Lipschitz`, `content.tex:287–329`):
if `φ : C(S^m, ℝ)` is `L`-Lipschitz with respect to the geodesic distance `d_g`, then so is its
degree-`n` spherical Jackson approximant `K_n φ`. -/
theorem sphereJacksonOp_isLipschitz {m : ℕ} (hm : 1 ≤ m) (n : ℕ) {L : ℝ} (hL : 0 ≤ L)
    {φ : C(UnitSphere m, ℝ)} (hφ : IsLipschitzWithConst (sphereGeodesicDist m) L φ) :
    IsLipschitzWithConst (sphereGeodesicDist m) L (sphereJacksonOp m n φ) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let μ := TauCeti.Probability.uniformSphereMeasure E
  rw [isLipschitzWithConst_iff] at hφ ⊢
  intro x x'
  obtain ⟨r, _, hrx, hmin, _⟩ := exists_geodesic_rotation hm x x'
  have hrx_eq : r.unitSphereEquiv x = x' :=
    Subtype.ext (by rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply, hrx])
  have hdiff : sphereJacksonOp m n φ x' - sphereJacksonOp m n φ x =
      ∫ y : UnitSphere m,
        (φ (r.unitSphereEquiv y) - φ y) *
          (sphereJacksonKernel m n).eval ⟪(x : E), (y : E)⟫ ∂μ := by
    rw [← hrx_eq, sphereJacksonOp_rotation_equivariant, sphereJacksonOp_apply,
      sphereJacksonOp_apply]
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    have hcont1 : Continuous (fun y : UnitSphere m ↦
        φ (r.unitSphereEquiv y) * (sphereJacksonKernel m n).eval ⟪(x : E), (y : E)⟫) :=
      (φ.continuous.comp r.isometry_unitSphereEquiv.continuous).mul
        ((sphereJacksonKernel m n).continuous.comp (continuous_const.inner continuous_subtype_val))
    have hcont2 : Continuous (fun y : UnitSphere m ↦
        φ y * (sphereJacksonKernel m n).eval ⟪(x : E), (y : E)⟫) :=
      φ.continuous.mul
        ((sphereJacksonKernel m n).continuous.comp (continuous_const.inner continuous_subtype_val))
    change (∫ y : UnitSphere m,
          φ (r.unitSphereEquiv y) * (sphereJacksonKernel m n).eval ⟪(x : E), (y : E)⟫ ∂μ) -
        (∫ y : UnitSphere m,
          φ y * (sphereJacksonKernel m n).eval ⟪(x : E), (y : E)⟫ ∂μ) = _
    rw [← integral_sub
      (hcont1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hcont2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    congr 1; ext y; simp [sub_mul]
  rw [abs_sub_comm, hdiff]
  have hcont_abs : Continuous (fun y : UnitSphere m ↦
      |φ (r.unitSphereEquiv y) - φ y| * (sphereJacksonKernel m n).eval ⟪(x : E), (y : E)⟫) :=
    ((φ.continuous.comp r.isometry_unitSphereEquiv.continuous).sub φ.continuous).abs.mul
      ((sphereJacksonKernel m n).continuous.comp (continuous_const.inner continuous_subtype_val))
  have hcont_rhs : Continuous (fun y : UnitSphere m ↦
      (L * TauCeti.sphereDist x x') * (sphereJacksonKernel m n).eval ⟪(x : E), (y : E)⟫) :=
    continuous_const.mul
      ((sphereJacksonKernel m n).continuous.comp (continuous_const.inner continuous_subtype_val))
  calc |∫ y : UnitSphere m,
          (φ (r.unitSphereEquiv y) - φ y) *
            (sphereJacksonKernel m n).eval ⟪(x : E), (y : E)⟫ ∂μ|
      ≤ ∫ y : UnitSphere m,
          |(φ (r.unitSphereEquiv y) - φ y) *
            (sphereJacksonKernel m n).eval ⟪(x : E), (y : E)⟫| ∂μ :=
        abs_integral_le_integral_abs
    _ = ∫ y : UnitSphere m,
          |φ (r.unitSphereEquiv y) - φ y| *
            (sphereJacksonKernel m n).eval ⟪(x : E), (y : E)⟫ ∂μ := by
        congr 1; ext y
        rw [abs_mul, abs_of_nonneg (sphereJacksonKernel_nonneg m n _)]
    _ ≤ ∫ y : UnitSphere m,
          (L * TauCeti.sphereDist x x') *
            (sphereJacksonKernel m n).eval ⟪(x : E), (y : E)⟫ ∂μ := by
        refine integral_mono
          (hcont_abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (hcont_rhs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          fun y ↦ ?_
        refine mul_le_mul_of_nonneg_right ?_ (sphereJacksonKernel_nonneg m n _)
        have hlip := hφ (r.unitSphereEquiv y) y
        have hdist : TauCeti.sphereDist (r.unitSphereEquiv y) y ≤ TauCeti.sphereDist x x' := by
          rw [TauCeti.sphereDist_def, TauCeti.sphereDist_def,
            LinearIsometryEquiv.coe_unitSphereEquiv_apply, real_inner_comm]
          exact Real.arccos_le_arccos (hmin y)
        exact hlip.trans (mul_le_mul_of_nonneg_left hdist hL)
    _ = (L * TauCeti.sphereDist x x') *
          ∫ y : UnitSphere m, (sphereJacksonKernel m n).eval ⟪(x : E), (y : E)⟫ ∂μ :=
        integral_const_mul _ _
    _ = L * sphereGeodesicDist m (x, x') := by
        rw [sphereJacksonKernel_integral_eq_one, mul_one]

end Papers.arxiv_2308_00079

end
