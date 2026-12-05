/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William W. Hager, "Extension of Switch
   Point Algorithm to Boundary-Value Problems", arXiv:2307.09722 (v1),
   https://arxiv.org/abs/2307.09722, DOI: https://doi.org/10.1007/s10589-023-00530-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Analysis.ODE.VariationalTube

/-!
# Coordinate Subspaces, Projections, Inclusions, Blocks, and Duals

Finite-dimensional coordinate subspaces, projections, inclusions, matrix blocks, and dual
counterparts for the index-partitioned boundary-value problem in William W. Hager,
*Extension of Switch Point Algorithm to Boundary-Value Problems* (`arXiv:2307.09722v1`, Section 1
Notation and Terminology, Section 3 `\label{SBC}`, and Section 5 `\label{DSP}`).

## Main declarations

* `Papers.arxiv_2307_09722.coordSubspace`, `Papers.arxiv_2307_09722.coordSubspace_def`,
  `Papers.arxiv_2307_09722.mem_coordSubspace_iff`, `Papers.arxiv_2307_09722.coordBasis`,
  `Papers.arxiv_2307_09722.coordBasis_apply`, `Papers.arxiv_2307_09722.coordBasis_repr`,
  `Papers.arxiv_2307_09722.finrank_coordSubspace`.
* `Papers.arxiv_2307_09722.coordProj`, `Papers.arxiv_2307_09722.coordIncl`,
  `Papers.arxiv_2307_09722.coordProj_apply_coe`, `Papers.arxiv_2307_09722.coordIncl_apply`,
  `Papers.arxiv_2307_09722.norm_coordIncl`, `Papers.arxiv_2307_09722.coordProj_repr`,
  `Papers.arxiv_2307_09722.coordProj_coe`, `Papers.arxiv_2307_09722.coordProj_comp_coordIncl`,
  `Papers.arxiv_2307_09722.coordProj_coordIncl_self`,
  `Papers.arxiv_2307_09722.coordProj_coordIncl_of_disjoint`,
  `Papers.arxiv_2307_09722.coordIncl_coordProj_add_compl`,
  `Papers.arxiv_2307_09722.coordProj_eq_zero_iff`,
  `Papers.arxiv_2307_09722.coordProj_sub_eq_zero_iff`,
  `Papers.arxiv_2307_09722.norm_coordProj_compl_apply_le`,
  `Papers.arxiv_2307_09722.norm_coordProj_compl_le`.
* `Papers.arxiv_2307_09722.coordBlock`, `Papers.arxiv_2307_09722.coordBlock_def`,
  `Papers.arxiv_2307_09722.coordBlock_apply`, `Papers.arxiv_2307_09722.toMatrix_coordBlock`,
  `Papers.arxiv_2307_09722.isInvertible_coordBlock_iff_det_ne_zero`.
* `Papers.arxiv_2307_09722.dualBasis`, `Papers.arxiv_2307_09722.dualBasis_apply`,
  `Papers.arxiv_2307_09722.dualBasis_repr`, `Papers.arxiv_2307_09722.dualCoordSubspace`,
  `Papers.arxiv_2307_09722.mem_dualCoordSubspace_iff`, `Papers.arxiv_2307_09722.dualCoordIncl`,
  `Papers.arxiv_2307_09722.dualCoordProj`, `Papers.arxiv_2307_09722.dualCoordBlock`,
  `Papers.arxiv_2307_09722.dualCoordBlock_def`, `Papers.arxiv_2307_09722.dualCoordBlock_apply`,
  `Papers.arxiv_2307_09722.dualCoordIncl_apply`,
  `Papers.arxiv_2307_09722.dualCoordProj_apply_basis`,
  `Papers.arxiv_2307_09722.dualCoordProj_coe`,
  `Papers.arxiv_2307_09722.dualCoordProj_comp_dualCoordIncl`,
  `Papers.arxiv_2307_09722.dualCoordProj_dualCoordIncl_self`,
  `Papers.arxiv_2307_09722.dualCoordProj_dualCoordIncl_of_disjoint`,
  `Papers.arxiv_2307_09722.dualCoordIncl_dualCoordProj_add_compl`,
  `Papers.arxiv_2307_09722.dual_apply_eq_sum`,
  `Papers.arxiv_2307_09722.dual_apply_eq_zero_of_disjoint`.

## Source correspondence

* `main.tex`:
  * Section 1 (`Notation and Terminology`, lines 334–341): subvectors `x_I`, submatrices
    `A_{RC}`, and row costates `p` formalized coordinate-free via `coordSubspace`, `coordProj`,
    `coordIncl`, `coordBlock`, `dualCoordSubspace`, `dualCoordProj`, `dualCoordIncl`, and
    `dualCoordBlock`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Matrix Set Topology
open scoped Matrix

namespace Papers.arxiv_2307_09722

section CoordSubspaces

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Coordinate subspace spanned by the basis vectors `b i` for `i ∈ S`. -/
noncomputable def coordSubspace (b : Module.Basis (Fin n) ℝ V) (S : Finset (Fin n)) :
    Submodule ℝ V :=
  Submodule.span ℝ ((b : Fin n → V) '' (S : Set (Fin n)))

/-- Defining span formula for `Papers.arxiv_2307_09722.coordSubspace`. -/
theorem coordSubspace_def (b : Module.Basis (Fin n) ℝ V) (S : Finset (Fin n)) :
    coordSubspace b S = Submodule.span ℝ ((b : Fin n → V) '' (S : Set (Fin n))) := rfl

/-- Membership in `Papers.arxiv_2307_09722.coordSubspace b S` in terms of basis coordinates. -/
@[simp, grind =]
theorem mem_coordSubspace_iff (b : Module.Basis (Fin n) ℝ V) (S : Finset (Fin n)) (v : V) :
    v ∈ coordSubspace b S ↔ ∀ i, i ∉ S → b.repr v i = 0 := by
  rw [coordSubspace_def]
  constructor
  · intro hv
    rw [Submodule.mem_span_image_iff_exists_fun] at hv
    obtain ⟨t, ht, c, hsum⟩ := hv
    intro i hi
    rw [← hsum, ← Module.Basis.coord_apply, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj : j.1 ∈ S := ht j.2
    have hne : j.1 ≠ i := fun h ↦ hi (h ▸ hj)
    simp [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, hne]
  · intro h
    have hv : v = ∑ i ∈ S, b.repr v i • b i := by
      conv_lhs => rw [← b.sum_repr v]
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
      simp [h i hi]
    rw [hv]
    exact Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)

/-- Canonical `S`-indexed basis of the coordinate subspace `Papers.arxiv_2307_09722.coordSubspace
b S`. -/
noncomputable def coordBasis (b : Module.Basis (Fin n) ℝ V) (S : Finset (Fin n)) :
    Module.Basis S ℝ (coordSubspace b S) :=
  let v : S → coordSubspace b S := fun i ↦
    ⟨b i.1, Submodule.subset_span ⟨i.1, i.2, rfl⟩⟩
  have hli : LinearIndependent ℝ v := by
    refine (b.linearIndependent.comp Subtype.val Subtype.coe_injective).of_comp
      (coordSubspace b S).subtype
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    intro x _
    have hx : (x : V) = ∑ i : S, b.repr (x : V) i.1 • b i.1 := by
      conv_lhs => rw [← b.sum_repr (x : V)]
      have hsub : ∑ i ∈ S, b.repr (x : V) i • b i = ∑ i : Fin n, b.repr (x : V) i • b i :=
        Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by
          simp [(mem_coordSubspace_iff b S x).1 x.2 i hi]
      rw [← hsub, Finset.sum_coe_sort S fun i ↦ b.repr (x : V) i • b i]
    have hx_sub : x = ∑ i : S, b.repr (x : V) i.1 • v i := by
      ext
      simpa [v] using hx
    rw [hx_sub]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  Module.Basis.mk hli hsp

/-- Evaluating `Papers.arxiv_2307_09722.coordBasis b S` at `i : S` in the ambient space `V`. -/
@[simp, grind =]
theorem coordBasis_apply (b : Module.Basis (Fin n) ℝ V) (S : Finset (Fin n)) (i : S) :
    ((coordBasis b S i : coordSubspace b S) : V) = b i.1 := by
  simp [coordBasis]

/-- Coordinates of an element of `coordSubspace b S` in `coordBasis b S`. -/
@[simp, grind =]
theorem coordBasis_repr (b : Module.Basis (Fin n) ℝ V) (S : Finset (Fin n))
    (x : coordSubspace b S) (i : S) :
    (coordBasis b S).repr x i = b.repr (x : V) i.1 := by
  have hsum : ∑ j : S, b.repr (x : V) j.1 • coordBasis b S j = x := by
    ext
    simp only [Submodule.coe_sum, SetLike.val_smul, coordBasis_apply]
    have hsub : ∑ j ∈ S, b.repr (x : V) j • b j = ∑ j : Fin n, b.repr (x : V) j • b j :=
      Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by
        simp [(mem_coordSubspace_iff b S x).1 x.2 j hj]
    rw [Finset.sum_coe_sort S fun j ↦ b.repr (x : V) j • b j, hsub, b.sum_repr]
  have hrepr := congrArg (fun y ↦ (coordBasis b S).coord i y) hsum
  rw [map_sum] at hrepr
  simp only [Module.Basis.coord_apply, map_smul, smul_eq_mul, Module.Basis.repr_self,
    Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at hrepr
  exact hrepr.symm

/-- Dimension of `Papers.arxiv_2307_09722.coordSubspace b S` equals `S.card`. -/
theorem finrank_coordSubspace (b : Module.Basis (Fin n) ℝ V) (S : Finset (Fin n)) :
    Module.finrank ℝ (coordSubspace b S) = S.card := by
  rw [Module.finrank_eq_card_basis (coordBasis b S), Fintype.card_coe]

/-- Continuous linear projection onto the coordinate subspace
`Papers.arxiv_2307_09722.coordSubspace b S`. -/
noncomputable def coordProj (b : Module.Basis (Fin n) ℝ V) (S : Finset (Fin n)) :
    V →L[ℝ] coordSubspace b S :=
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ⟨∑ i ∈ S, b.repr v i • b i,
        Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)⟩
      map_add' := fun x y ↦ by ext; simp [map_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by ext; simp [map_smul, smul_smul, Finset.smul_sum] }

/-- Continuous linear inclusion of `Papers.arxiv_2307_09722.coordSubspace b S` into `V`. -/
noncomputable def coordIncl (b : Module.Basis (Fin n) ℝ V) (S : Finset (Fin n)) :
    coordSubspace b S →L[ℝ] V :=
  (coordSubspace b S).subtypeL

/-- Ambient value of `Papers.arxiv_2307_09722.coordProj b S v` in `V`. -/
theorem coordProj_apply_coe (b : Module.Basis (Fin n) ℝ V) (S : Finset (Fin n)) (v : V) :
    ((coordProj b S v : coordSubspace b S) : V) = ∑ i ∈ S, b.repr v i • b i :=
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b
  rfl

/-- Application of `Papers.arxiv_2307_09722.coordIncl` is subtype coercion. -/
@[simp, grind =]
theorem coordIncl_apply (b : Module.Basis (Fin n) ℝ V) (S : Finset (Fin n))
    (x : coordSubspace b S) :
    coordIncl b S x = (x : V) := rfl

/-- `Papers.arxiv_2307_09722.coordIncl` preserves norms. -/
@[simp, grind =]
theorem norm_coordIncl (b : Module.Basis (Fin n) ℝ V) (S : Finset (Fin n))
    (x : coordSubspace b S) :
    ‖coordIncl b S x‖ = ‖x‖ := rfl

/-- Basis coordinates of `Papers.arxiv_2307_09722.coordProj b S v`. -/
@[simp, grind =]
theorem coordProj_repr (b : Module.Basis (Fin n) ℝ V) (S : Finset (Fin n)) (v : V) (i : Fin n) :
    b.repr (coordProj b S v : V) i = if i ∈ S then b.repr v i else 0 := by
  rw [coordProj_apply_coe, ← Module.Basis.coord_apply, map_sum]
  simp [map_smul, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply, mul_ite]

/-- `coordProj b S` acts as the identity on vectors coerced from `coordSubspace b S`. -/
@[simp, grind =]
theorem coordProj_coe (b : Module.Basis (Fin n) ℝ V) (S : Finset (Fin n))
    (x : coordSubspace b S) :
    coordProj b S (x : V) = x := by
  ext
  apply b.repr.injective
  ext i
  by_cases hi : i ∈ S
  · simp [hi]
  · simp [hi, (mem_coordSubspace_iff b S x).1 x.2 i hi]

/-- Composition of `coordProj b S` with `coordIncl b S` is the identity on `coordSubspace b S`. -/
@[simp, grind =]
theorem coordProj_comp_coordIncl (b : Module.Basis (Fin n) ℝ V) (S : Finset (Fin n)) :
    (coordProj b S).comp (coordIncl b S) = ContinuousLinearMap.id ℝ (coordSubspace b S) := by
  ext x
  simp

/-- Pointwise left-inverse property `coordProj b S (coordIncl b S x) = x`. -/
theorem coordProj_coordIncl_self (b : Module.Basis (Fin n) ℝ V) (S : Finset (Fin n))
    (x : coordSubspace b S) :
    coordProj b S (coordIncl b S x) = x := by
  simp

/-- Disjoint coordinate projections annihilate each other's subspaces. -/
theorem coordProj_coordIncl_of_disjoint (b : Module.Basis (Fin n) ℝ V) {R C : Finset (Fin n)}
    (hRC : Disjoint R C) (x : coordSubspace b C) :
    coordProj b R (coordIncl b C x) = 0 := by
  ext
  apply b.repr.injective
  ext i
  rw [coordIncl_apply, coordProj_repr, ZeroMemClass.coe_zero, map_zero, Finsupp.zero_apply]
  split_ifs with hi
  · exact (mem_coordSubspace_iff b C x).1 x.2 i (Finset.disjoint_left.1 hRC hi)
  · rfl

/-- Complementary coordinate decomposition `coordIncl b S (coordProj b S v) + coordIncl b Sᶜ
(coordProj b Sᶜ v) = v`. -/
theorem coordIncl_coordProj_add_compl (b : Module.Basis (Fin n) ℝ V) (S : Finset (Fin n))
    (v : V) :
    coordIncl b S (coordProj b S v) + coordIncl b Sᶜ (coordProj b Sᶜ v) = v := by
  apply b.repr.injective
  ext i
  simp only [map_add, coordIncl_apply, Finsupp.coe_add, Pi.add_apply, coordProj_repr,
    Finset.mem_compl]
  by_cases hi : i ∈ S <;> simp [hi]

/-- Vanishing of `coordProj b S v` characterizes membership in the complementary coordinate
subspace `coordSubspace b Sᶜ`. -/
theorem coordProj_eq_zero_iff (b : Module.Basis (Fin n) ℝ V) (S : Finset (Fin n)) (v : V) :
    coordProj b S v = 0 ↔ v ∈ coordSubspace b Sᶜ := by
  rw [mem_coordSubspace_iff]
  constructor
  · intro hv i hi
    have hiS : i ∈ S := by simpa using hi
    have h0 := congrArg (fun x : coordSubspace b S ↦ b.repr (x : V) i) hv
    simpa [hiS] using h0
  · intro h
    ext
    apply b.repr.injective
    ext i
    rw [coordProj_repr, ZeroMemClass.coe_zero, map_zero, Finsupp.zero_apply]
    split_ifs with hi
    · exact h i (by simp [hi])
    · rfl

/-- Two vectors have equal `S`-coordinate projections iff the projection of their difference
vanishes. -/
theorem coordProj_sub_eq_zero_iff (b : Module.Basis (Fin n) ℝ V) (S : Finset (Fin n)) (u v : V) :
    coordProj b S (u - v) = 0 ↔ coordProj b S u = coordProj b S v := by
  rw [map_sub, sub_eq_zero]

/-- Pointwise norm bound on the complementary projection: `‖coordProj b Sᶜ v‖ ≤ ‖v‖ + ‖coordProj b
S v‖`. -/
theorem norm_coordProj_compl_apply_le (b : Module.Basis (Fin n) ℝ V) (S : Finset (Fin n))
    (v : V) :
    ‖coordProj b Sᶜ v‖ ≤ ‖v‖ + ‖coordProj b S v‖ := by
  have heq : coordIncl b Sᶜ (coordProj b Sᶜ v) = v - coordIncl b S (coordProj b S v) :=
    eq_sub_of_add_eq' (coordIncl_coordProj_add_compl b S v)
  rw [← norm_coordIncl b Sᶜ (coordProj b Sᶜ v), heq]
  exact (norm_sub_le _ _).trans_eq (by rw [norm_coordIncl])

/-- Operator-norm bound on the complementary coordinate projection: `‖coordProj b Sᶜ‖ ≤ 1 +
‖coordProj b S‖`. -/
theorem norm_coordProj_compl_le (b : Module.Basis (Fin n) ℝ V) (S : Finset (Fin n)) :
    ‖coordProj b Sᶜ‖ ≤ 1 + ‖coordProj b S‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
    (norm_coordProj_compl_apply_le b S v).trans
      (by
        have hle := (coordProj b S).le_opNorm v
        linarith)

/-- Block restriction of `A : V →L[ℝ] V` from `coordSubspace b C` to `coordSubspace b R`. -/
noncomputable def coordBlock (b : Module.Basis (Fin n) ℝ V) (R C : Finset (Fin n))
    (A : V →L[ℝ] V) : coordSubspace b C →L[ℝ] coordSubspace b R :=
  (coordProj b R).comp (A.comp (coordIncl b C))

/-- Unfolded composition formula for `Papers.arxiv_2307_09722.coordBlock`. -/
theorem coordBlock_def (b : Module.Basis (Fin n) ℝ V) (R C : Finset (Fin n)) (A : V →L[ℝ] V) :
    coordBlock b R C A = (coordProj b R).comp (A.comp (coordIncl b C)) := rfl

/-- Pointwise application formula for `Papers.arxiv_2307_09722.coordBlock`. -/
@[simp, grind =]
theorem coordBlock_apply (b : Module.Basis (Fin n) ℝ V) (R C : Finset (Fin n)) (A : V →L[ℝ] V)
    (x : coordSubspace b C) :
    coordBlock b R C A x = coordProj b R (A (coordIncl b C x)) := rfl

/-- Matrix representation of `Papers.arxiv_2307_09722.coordBlock b R C A` with respect to
`coordBasis` is
the `(R, C)` submatrix of `LinearMap.toMatrix b b (A : V →ₗ[ℝ] V)`. -/
theorem toMatrix_coordBlock (b : Module.Basis (Fin n) ℝ V) (R C : Finset (Fin n))
    (A : V →L[ℝ] V) :
    LinearMap.toMatrix (coordBasis b C) (coordBasis b R)
        (coordBlock b R C A : coordSubspace b C →ₗ[ℝ] coordSubspace b R) =
      (LinearMap.toMatrix b b (A : V →ₗ[ℝ] V)).submatrix Subtype.val Subtype.val := by
  ext i j
  simp [LinearMap.toMatrix_apply, i.2]

/-- A coordinate block `coordBlock b R C A` between equicardinal index sets `eR : Fin m ≃ R` and
`eC : Fin m ≃ C` is invertible as a continuous linear map iff the corresponding `m × m` submatrix
has nonzero determinant. -/
theorem isInvertible_coordBlock_iff_det_ne_zero (b : Module.Basis (Fin n) ℝ V)
    {m : ℕ} {R C : Finset (Fin n)} (eR : Fin m ≃ R) (eC : Fin m ≃ C) (A : V →L[ℝ] V) :
    (coordBlock b R C A).IsInvertible ↔
      ((LinearMap.toMatrix b b (A : V →ₗ[ℝ] V)).submatrix
        (fun i ↦ (eR i).1) (fun j ↦ (eC j).1)).det ≠ 0 := by
  let bC := (coordBasis b C).reindex eC.symm
  let bR := (coordBasis b R).reindex eR.symm
  let M : Matrix (Fin m) (Fin m) ℝ :=
    (LinearMap.toMatrix b b (A : V →ₗ[ℝ] V)).submatrix (fun i ↦ (eR i).1) (fun j ↦ (eC j).1)
  have hM : LinearMap.toMatrix bC bR
      (coordBlock b R C A : coordSubspace b C →ₗ[ℝ] coordSubspace b R) = M := by
    ext i j
    simp [bC, bR, M, LinearMap.toMatrix_apply, (eR i).2]
  constructor
  · rintro ⟨e, he⟩
    let eL : coordSubspace b C ≃ₗ[ℝ] coordSubspace b R := e.toLinearEquiv
    have hcomp : (coordBlock b R C A : coordSubspace b C →ₗ[ℝ] coordSubspace b R) ∘ₗ
        (eL.symm : coordSubspace b R →ₗ[ℝ] coordSubspace b C) = LinearMap.id := by
      ext x
      have hx := congrArg (fun f : coordSubspace b C →L[ℝ] coordSubspace b R ↦ f (e.symm x)) he
      simpa [eL] using hx.symm
    have hmat : M * LinearMap.toMatrix bR bC (eL.symm : coordSubspace b R →ₗ[ℝ] coordSubspace b C) =
        1 := by
      rw [← hM, ← LinearMap.toMatrix_comp bR bC bR, hcomp, LinearMap.toMatrix_id]
    intro hdet
    have h1 := congrArg Matrix.det hmat
    rw [Matrix.det_mul, hdet, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  · intro hdet
    have hunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.2 hdet)
    let _ : FiniteDimensional ℝ (coordSubspace b C) := Module.Finite.of_basis (coordBasis b C)
    let _ : FiniteDimensional ℝ (coordSubspace b R) := Module.Finite.of_basis (coordBasis b R)
    let u := hunit.unit
    let invLin : coordSubspace b R →ₗ[ℝ] coordSubspace b C :=
      Matrix.toLin bR bC (↑u⁻¹ : Matrix (Fin m) (Fin m) ℝ)
    have hmul_r : M * (↑u⁻¹ : Matrix (Fin m) (Fin m) ℝ) = 1 := by
      calc M * (↑u⁻¹ : Matrix (Fin m) (Fin m) ℝ)
          = (↑u : Matrix (Fin m) (Fin m) ℝ) * ↑u⁻¹ := by rw [IsUnit.unit_spec]
        _ = ↑(u * u⁻¹) := rfl
        _ = 1 := by simp
    have hmul_l : (↑u⁻¹ : Matrix (Fin m) (Fin m) ℝ) * M = 1 := by
      calc (↑u⁻¹ : Matrix (Fin m) (Fin m) ℝ) * M
          = (↑u⁻¹ : Matrix (Fin m) (Fin m) ℝ) * ↑u := by rw [IsUnit.unit_spec]
        _ = ↑(u⁻¹ * u) := rfl
        _ = 1 := by simp
    have htoLin : Matrix.toLin bC bR M =
        (coordBlock b R C A : coordSubspace b C →ₗ[ℝ] coordSubspace b R) := by
      rw [← hM, Matrix.toLin_toMatrix]
    have hl : (coordBlock b R C A : coordSubspace b C →ₗ[ℝ] coordSubspace b R) ∘ₗ invLin =
        LinearMap.id := by
      rw [← htoLin]
      change (Matrix.toLin bC bR M) ∘ₗ (Matrix.toLin bR bC (↑u⁻¹ : Matrix (Fin m) (Fin m) ℝ)) = _
      rw [← Matrix.toLin_mul bR bC bR, hmul_r, Matrix.toLin_one]
    have hr : invLin ∘ₗ (coordBlock b R C A : coordSubspace b C →ₗ[ℝ] coordSubspace b R) =
        LinearMap.id := by
      rw [← htoLin]
      change (Matrix.toLin bR bC (↑u⁻¹ : Matrix (Fin m) (Fin m) ℝ)) ∘ₗ (Matrix.toLin bC bR M) = _
      rw [← Matrix.toLin_mul bC bR bC, hmul_l, Matrix.toLin_one]
    let eL : coordSubspace b C ≃ₗ[ℝ] coordSubspace b R :=
      LinearEquiv.ofLinearMap (coordBlock b R C A : coordSubspace b C →ₗ[ℝ] coordSubspace b R)
        invLin hl hr
    exact ⟨eL.toContinuousLinearEquiv, by ext x; rfl⟩

/-- Dual basis of `StrongDual ℝ V` associated with a finite basis `b : Module.Basis (Fin n) ℝ V`. -/
noncomputable def dualBasis (b : Module.Basis (Fin n) ℝ V) :
    Module.Basis (Fin n) ℝ (StrongDual ℝ V) :=
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b
  b.dualBasis.map (LinearMap.toContinuousLinearMap : Module.Dual ℝ V ≃ₗ[ℝ] StrongDual ℝ V)

/-- Defining map formula for `Papers.arxiv_2307_09722.dualBasis`. -/
theorem dualBasis_def (b : Module.Basis (Fin n) ℝ V) :
    dualBasis b =
      let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b
      b.dualBasis.map
        (LinearMap.toContinuousLinearMap : Module.Dual ℝ V ≃ₗ[ℝ] StrongDual ℝ V) := rfl

/-- Evaluating `Papers.arxiv_2307_09722.dualBasis b i` on `b j`. -/
@[simp, grind =]
theorem dualBasis_apply (b : Module.Basis (Fin n) ℝ V) (i j : Fin n) :
    dualBasis b i (b j) = if i = j then 1 else 0 := by
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b
  simp [dualBasis, Finsupp.single_apply, eq_comm]

/-- Coordinates of `p : StrongDual ℝ V` in `Papers.arxiv_2307_09722.dualBasis b`. -/
@[simp, grind =]
theorem dualBasis_repr (b : Module.Basis (Fin n) ℝ V) (p : StrongDual ℝ V) (i : Fin n) :
    (dualBasis b).repr p i = p (b i) := by
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b
  simp [dualBasis, Module.Basis.dualBasis_repr]

/-- Dual coordinate subspace of continuous functionals vanishing outside `S`. -/
def dualCoordSubspace (b : Module.Basis (Fin n) ℝ V) (S : Finset (Fin n)) :
    Submodule ℝ (StrongDual ℝ V) where
  carrier := {p | ∀ i, i ∉ S → p (b i) = 0}
  add_mem' hp hq i hi := by simp [hp i hi, hq i hi]
  zero_mem' i _ := by simp
  smul_mem' c p hp i hi := by simp [hp i hi]

/-- Membership characterization for `Papers.arxiv_2307_09722.dualCoordSubspace`. -/
@[simp, grind =]
theorem mem_dualCoordSubspace_iff (b : Module.Basis (Fin n) ℝ V) (S : Finset (Fin n))
    (p : StrongDual ℝ V) :
    p ∈ dualCoordSubspace b S ↔ ∀ i, i ∉ S → p (b i) = 0 :=
  Iff.rfl

/-- Continuous linear inclusion of `Papers.arxiv_2307_09722.dualCoordSubspace b S` into
`StrongDual ℝ V`. -/
noncomputable def dualCoordIncl (b : Module.Basis (Fin n) ℝ V) (S : Finset (Fin n)) :
    dualCoordSubspace b S →L[ℝ] StrongDual ℝ V :=
  (dualCoordSubspace b S).subtypeL

/-- Continuous linear projection from `StrongDual ℝ V` onto `dualCoordSubspace b S`. -/
noncomputable def dualCoordProj (b : Module.Basis (Fin n) ℝ V) (S : Finset (Fin n)) :
    StrongDual ℝ V →L[ℝ] dualCoordSubspace b S :=
  ContinuousLinearMap.codRestrict
    (ODE.dualCompCLM ((coordIncl b S).comp (coordProj b S)))
    (dualCoordSubspace b S)
    fun p i hi ↦ by
      change p (coordIncl b S (coordProj b S (b i))) = 0
      have hz : coordProj b S (b i) = 0 := by
        ext
        apply b.repr.injective
        ext j
        rw [coordProj_repr, ZeroMemClass.coe_zero, map_zero, Finsupp.zero_apply]
        split_ifs with hj
        · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
          simp [Module.Basis.repr_self, hij]
        · rfl
      rw [hz, map_zero, map_zero]

/-- Block restriction of `B : StrongDual ℝ V →L[ℝ] StrongDual ℝ V` between dual coordinate
subspaces. -/
noncomputable def dualCoordBlock (b : Module.Basis (Fin n) ℝ V) (R C : Finset (Fin n))
    (B : StrongDual ℝ V →L[ℝ] StrongDual ℝ V) :
    dualCoordSubspace b C →L[ℝ] dualCoordSubspace b R :=
  (dualCoordProj b R).comp (B.comp (dualCoordIncl b C))

/-- Unfolded composition formula for `Papers.arxiv_2307_09722.dualCoordBlock`. -/
theorem dualCoordBlock_def (b : Module.Basis (Fin n) ℝ V) (R C : Finset (Fin n))
    (B : StrongDual ℝ V →L[ℝ] StrongDual ℝ V) :
    dualCoordBlock b R C B = (dualCoordProj b R).comp (B.comp (dualCoordIncl b C)) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_09722.dualCoordBlock`. -/
@[simp, grind =]
theorem dualCoordBlock_apply (b : Module.Basis (Fin n) ℝ V) (R C : Finset (Fin n))
    (B : StrongDual ℝ V →L[ℝ] StrongDual ℝ V) (p : dualCoordSubspace b C) :
    dualCoordBlock b R C B p = dualCoordProj b R (B (dualCoordIncl b C p)) := rfl

/-- Application of `Papers.arxiv_2307_09722.dualCoordIncl` is subtype coercion. -/
@[simp, grind =]
theorem dualCoordIncl_apply (b : Module.Basis (Fin n) ℝ V) (S : Finset (Fin n))
    (p : dualCoordSubspace b S) :
    dualCoordIncl b S p = (p : StrongDual ℝ V) := rfl

/-- Evaluation of `Papers.arxiv_2307_09722.dualCoordProj b S p` on a basis vector `b i`. -/
@[simp, grind =]
theorem dualCoordProj_apply_basis (b : Module.Basis (Fin n) ℝ V) (S : Finset (Fin n))
    (p : StrongDual ℝ V) (i : Fin n) :
    (dualCoordProj b S p : StrongDual ℝ V) (b i) = if i ∈ S then p (b i) else 0 := by
  change p (coordIncl b S (coordProj b S (b i))) = _
  rw [coordIncl_apply, coordProj_apply_coe, map_sum]
  simp [Module.Basis.repr_self, Finsupp.single_apply, apply_ite p]

/-- `dualCoordProj b S` acts as the identity on functionals coerced from `dualCoordSubspace b S`. -/
@[simp, grind =]
theorem dualCoordProj_coe (b : Module.Basis (Fin n) ℝ V) (S : Finset (Fin n))
    (p : dualCoordSubspace b S) :
    dualCoordProj b S (p : StrongDual ℝ V) = p := by
  ext v
  rw [← b.sum_repr v]
  simp only [map_sum, map_smul, smul_eq_mul, dualCoordProj_apply_basis]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · rfl
  · simp [(mem_dualCoordSubspace_iff b S p).1 p.2 i hi]

/-- Composition of `dualCoordProj b S` with `dualCoordIncl b S` is the identity. -/
@[simp, grind =]
theorem dualCoordProj_comp_dualCoordIncl (b : Module.Basis (Fin n) ℝ V) (S : Finset (Fin n)) :
    (dualCoordProj b S).comp (dualCoordIncl b S) =
      ContinuousLinearMap.id ℝ (dualCoordSubspace b S) := by
  ext p
  simp

/-- Pointwise left-inverse property `dualCoordProj b S (dualCoordIncl b S p) = p`. -/
theorem dualCoordProj_dualCoordIncl_self (b : Module.Basis (Fin n) ℝ V) (S : Finset (Fin n))
    (p : dualCoordSubspace b S) :
    dualCoordProj b S (dualCoordIncl b S p) = p := by
  simp

/-- Disjoint dual coordinate projections annihilate each other's subspaces. -/
theorem dualCoordProj_dualCoordIncl_of_disjoint (b : Module.Basis (Fin n) ℝ V)
    {R C : Finset (Fin n)} (hRC : Disjoint R C) (p : dualCoordSubspace b C) :
    dualCoordProj b R (dualCoordIncl b C p) = 0 := by
  ext v
  rw [← b.sum_repr v]
  simp only [dualCoordIncl_apply, map_sum, map_smul, smul_eq_mul, dualCoordProj_apply_basis,
    ZeroMemClass.coe_zero, zero_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · simp [(mem_dualCoordSubspace_iff b C p).1 p.2 i (Finset.disjoint_left.1 hRC hi)]
  · simp

/-- Complementary decomposition of a continuous linear functional into `S` and `Sᶜ`. -/
theorem dualCoordIncl_dualCoordProj_add_compl (b : Module.Basis (Fin n) ℝ V)
    (S : Finset (Fin n)) (p : StrongDual ℝ V) :
    dualCoordIncl b S (dualCoordProj b S p) +
      dualCoordIncl b Sᶜ (dualCoordProj b Sᶜ p) = p := by
  ext v
  rw [← b.sum_repr v]
  simp only [add_apply, dualCoordIncl_apply, map_sum, map_smul, smul_eq_mul,
    dualCoordProj_apply_basis, Finset.mem_compl]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ S <;> simp [hi]

/-- Basis expansion of `p v` for `p : StrongDual ℝ V` and `v : V`. -/
theorem dual_apply_eq_sum (b : Module.Basis (Fin n) ℝ V) (p : StrongDual ℝ V) (v : V) :
    p v = ∑ i, b.repr v i * p (b i) := by
  conv_lhs => rw [← b.sum_repr v]
  rw [map_sum]
  simp [map_smul, smul_eq_mul]

/-- Pairing between dual and primal coordinate subspaces with disjoint supports vanishes. -/
theorem dual_apply_eq_zero_of_disjoint (b : Module.Basis (Fin n) ℝ V) {S₁ S₂ : Finset (Fin n)}
    {p : StrongDual ℝ V} {v : V} (hp : p ∈ dualCoordSubspace b S₁)
    (hv : v ∈ coordSubspace b S₂) (hdisj : Disjoint S₁ S₂) :
    p v = 0 := by
  rw [dual_apply_eq_sum b p v]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : i ∈ S₁
  · rw [(mem_coordSubspace_iff b S₂ v).1 hv i (Finset.disjoint_left.1 hdisj hi), zero_mul]
  · rw [(mem_dualCoordSubspace_iff b S₁ p).1 hp i hi, mul_zero]

end CoordSubspaces

end Papers.arxiv_2307_09722
