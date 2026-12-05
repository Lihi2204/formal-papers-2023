module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudharshan K, Shantanu Nene, "Concyclic
   Centroids and the Anti-Fuhrmann Triangle", arXiv:2312.02024 (v1),
   https://arxiv.org/abs/2312.02024v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02024.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Planar Coordinate Charts and Explicit Coordinate Formulas

Isometric and rational coordinate charts reducing 2-dimensional Euclidean affine geometry to
rational identities in `EuclideanSpace ℝ (Fin 2)`:

* `exists_planarChart` and `exists_unitBase_chart`: isometric charts into
  `EuclideanSpace ℝ (Fin 2)` sending an origin $O$ to $(0, 0)$ and a segment $A B$ ($A \ne B$)
  to $(0, 0)$ and $(d(A, B), 0)$.
* Isometric equivariance lemmas (`orthocenter_map`, `nagelPoint_map`, `feuerbachPoint_map`,
  `eulerReflectionPoint_map`, `inversion_map`, `concyclic_map_iff`).
* `orthocenter_eq_coord`, `circumcenter_eq_coord`, `centroid_eq_coord`,
  `ninePointCircle_center_eq_midpoint`, `reflection_line_eq_coord`, `inversion_eq_coord`:
  explicit coordinate evaluations on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations
* `Papers.arxiv_2312_02024.exists_planarChart`
* `Papers.arxiv_2312_02024.exists_unitBase_chart`
* `Papers.arxiv_2312_02024.affineIndependent_eucl_iff`
* `Papers.arxiv_2312_02024.orthocenter_eq_coord`
* `Papers.arxiv_2312_02024.circumcenter_eq_coord`
* `Papers.arxiv_2312_02024.centroid_eq_coord`
* `Papers.arxiv_2312_02024.ninePointCircle_center_eq_midpoint`
* `Papers.arxiv_2312_02024.reflection_line_eq_coord`
* `Papers.arxiv_2312_02024.inversion_eq_coord`

## Source correspondence
* `main.tex` (`arXiv:2312.02024v1`):
  - Section 2 (`Remark 2.1`, lines 140–142): Cartesian coordinate reductions supporting the
    proofs in Sections 1–5.

## Formalization Notes
None.
-/

public section

open Affine EuclideanGeometry
open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_2312_02024

section PlanarCharts

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)]

/-- Any 2-dimensional Euclidean affine space $P$ with chosen origin $O$ admits an affine isometry
`e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)` sending $O$ to $(0, 0)$. -/
theorem exists_planarChart (O : P) :
    ∃ e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2), e O = !₂[0, 0] := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_fact_finrank_eq_two
  have hdim : Module.finrank ℝ V = 2 := Fact.out
  let b0 : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V := stdOrthonormalBasis ℝ V
  let b : OrthonormalBasis (Fin 2) ℝ V := b0.reindex (finCongr hdim)
  let e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (AffineIsometryEquiv.vaddConst ℝ O).symm.trans b.repr.toAffineIsometryEquiv
  refine ⟨e, ?_⟩
  ext i
  fin_cases i <;> simp [e]

/-- Given two distinct points $A \ne B$ in a 2-dimensional Euclidean affine space $P$, there exists
an affine isometry `e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)` sending $A$ to $(0, 0)$ and $B$ to
$(d(A, B), 0)$. -/
theorem exists_unitBase_chart {A B : P} (hAB : A ≠ B) :
    ∃ e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2),
      e A = !₂[0, 0] ∧ e B = !₂[dist A B, 0] := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_fact_finrank_eq_two
  let d := dist A B
  have hd : 0 < d := dist_pos.mpr hAB
  let u₀ : V := d⁻¹ • (B -ᵥ A)
  have hu₀ : ‖u₀‖ = 1 := by
    dsimp [u₀, d]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), ← dist_eq_norm_vsub' V A B,
      inv_mul_cancel₀ hd.ne']
  let v : Fin 2 → V := ![u₀, 0]
  have hv_orth : Orthonormal ℝ (({0} : Set (Fin 2)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    rcases Set.mem_singleton_iff.mp hi with rfl
    rcases Set.mem_singleton_iff.mp hj with rfl
    simp [v, u₀, inner_self_eq_norm_sq_to_K, hu₀]
  have hcard : Module.finrank ℝ V = Fintype.card (Fin 2) := by
    simpa only [Fintype.card_fin] using (Fact.out : Module.finrank ℝ V = 2)
  obtain ⟨b, hb⟩ := hv_orth.exists_orthonormalBasis_extension_of_card_eq hcard
  have hb₀ : b 0 = u₀ := by simpa [v] using hb 0 (Set.mem_singleton 0)
  let e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (AffineIsometryEquiv.vaddConst ℝ A).symm.trans b.repr.toAffineIsometryEquiv
  refine ⟨e, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [e]
  · ext i
    have hm : B -ᵥ A = d • b 0 := by
      rw [hb₀]
      dsimp [u₀]
      rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
    have heB : e B = b.repr (B -ᵥ A) := rfl
    rw [heB, hm, map_smul, OrthonormalBasis.repr_self]
    fin_cases i <;> simp [d, PiLp.smul_apply]

end PlanarCharts

section IsometricInvariance

variable {V P V₂ P₂ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P] [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [MetricSpace P₂]
  [NormedAddTorsor V₂ P₂]

/-- Affine isometries preserve `Affine.Triangle.orthocenter`. -/
theorem orthocenter_map (T : Affine.Triangle ℝ P) (f : P →ᵃⁱ[ℝ] P₂) :
    Affine.Triangle.orthocenter
      (⟨f ∘ T.points, T.independent.map' f.toAffineMap f.injective⟩ : Affine.Triangle ℝ P₂) =
      f T.orthocenter := by
  let T' : Affine.Triangle ℝ P₂ := ⟨f ∘ T.points, T.independent.map' f.toAffineMap f.injective⟩
  have h0 : T'.points 0 = f (T.points 0) := rfl
  have h1 : T'.points 1 = f (T.points 1) := rfl
  have h2 : T'.points 2 = f (T.points 2) := rfl
  have hABC : AffineIndependent ℝ ![T.points 0, T.points 1, T.points 2] := by
    convert T.independent using 1
    ext i
    fin_cases i <;> rfl
  have hsum : innerFactorB (T.points 0) (T.points 1) (T.points 2) *
      innerFactorC (T.points 0) (T.points 1) (T.points 2) +
      innerFactorC (T.points 0) (T.points 1) (T.points 2) *
      innerFactorA (T.points 0) (T.points 1) (T.points 2) +
      innerFactorA (T.points 0) (T.points 1) (T.points 2) *
      innerFactorB (T.points 0) (T.points 1) (T.points 2) ≠ 0 :=
    (orthocenter_weight_sum_pos hABC).ne'
  simp only [innerFactorA_apply, innerFactorB_apply, innerFactorC_apply] at hsum
  rw [← baryOrthocenter_eq_orthocenter T', ← baryOrthocenter_eq_orthocenter T,
    baryOrthocenter_def, baryOrthocenter_def, h0, h1, h2,
    innerFactorA_apply, innerFactorB_apply, innerFactorC_apply,
    innerFactorA_apply, innerFactorB_apply, innerFactorC_apply]
  simp only [← AffineIsometry.map_vsub, f.linearIsometry.inner_map_map]
  exact (map_baryPoint f.toAffineMap (T.points 0) (T.points 1) (T.points 2) hsum).symm

/-- Affine isometries preserve `nagelPoint`. -/
theorem nagelPoint_map (T : Affine.Triangle ℝ P) (f : P →ᵃⁱ[ℝ] P₂) :
    nagelPoint ⟨f ∘ T.points, T.independent.map' f.toAffineMap f.injective⟩ =
      f (nagelPoint T) := by
  have hsum : (dist (T.points 2) (T.points 0) + dist (T.points 0) (T.points 1) -
      dist (T.points 1) (T.points 2)) +
      (dist (T.points 0) (T.points 1) + dist (T.points 1) (T.points 2) -
        dist (T.points 2) (T.points 0)) +
      (dist (T.points 1) (T.points 2) + dist (T.points 2) (T.points 0) -
        dist (T.points 0) (T.points 1)) ≠ 0 := by
    have h01 : T.points 0 ≠ T.points 1 := T.independent.injective.ne (by decide)
    have hpos : 0 < dist (T.points 0) (T.points 1) := dist_pos.mpr h01
    have hnonneg1 : 0 ≤ dist (T.points 1) (T.points 2) := dist_nonneg
    have hnonneg2 : 0 ≤ dist (T.points 2) (T.points 0) := dist_nonneg
    linarith
  rw [nagelPoint_def, nagelPoint_def]
  change baryPoint (f (T.points 0)) (f (T.points 1)) (f (T.points 2))
    (dist (f (T.points 2)) (f (T.points 0)) + dist (f (T.points 0)) (f (T.points 1)) -
      dist (f (T.points 1)) (f (T.points 2)))
    (dist (f (T.points 0)) (f (T.points 1)) + dist (f (T.points 1)) (f (T.points 2)) -
      dist (f (T.points 2)) (f (T.points 0)))
    (dist (f (T.points 1)) (f (T.points 2)) + dist (f (T.points 2)) (f (T.points 0)) -
      dist (f (T.points 0)) (f (T.points 1))) = _
  simp only [f.dist_map]
  exact (map_baryPoint f.toAffineMap (T.points 0) (T.points 1) (T.points 2) hsum).symm

/-- Affine isometries preserve `feuerbachPoint` whenever its barycentric weight sum is nonzero. -/
theorem feuerbachPoint_map (T : Affine.Triangle ℝ P) (f : P →ᵃⁱ[ℝ] P₂)
    (hsum : let a := dist (T.points 1) (T.points 2)
      let b := dist (T.points 2) (T.points 0)
      let c := dist (T.points 0) (T.points 1)
      (b - c) ^ 2 * (b + c - a) + (c - a) ^ 2 * (c + a - b) + (a - b) ^ 2 * (a + b - c) ≠ 0) :
    feuerbachPoint ⟨f ∘ T.points, T.independent.map' f.toAffineMap f.injective⟩ =
      f (feuerbachPoint T) := by
  rw [feuerbachPoint_def, feuerbachPoint_def]
  change baryPoint (f (T.points 0)) (f (T.points 1)) (f (T.points 2))
    ((dist (f (T.points 2)) (f (T.points 0)) - dist (f (T.points 0)) (f (T.points 1))) ^ 2 *
      (dist (f (T.points 2)) (f (T.points 0)) + dist (f (T.points 0)) (f (T.points 1)) -
        dist (f (T.points 1)) (f (T.points 2))))
    ((dist (f (T.points 0)) (f (T.points 1)) - dist (f (T.points 1)) (f (T.points 2))) ^ 2 *
      (dist (f (T.points 0)) (f (T.points 1)) + dist (f (T.points 1)) (f (T.points 2)) -
        dist (f (T.points 2)) (f (T.points 0))))
    ((dist (f (T.points 1)) (f (T.points 2)) - dist (f (T.points 2)) (f (T.points 0))) ^ 2 *
      (dist (f (T.points 1)) (f (T.points 2)) + dist (f (T.points 2)) (f (T.points 0)) -
        dist (f (T.points 0)) (f (T.points 1)))) = _
  simp only [f.dist_map]
  exact (map_baryPoint f.toAffineMap (T.points 0) (T.points 1) (T.points 2) hsum).symm

/-- Affine isometries preserve `eulerReflectionPoint` whenever its barycentric weight sum is
nonzero. -/
theorem eulerReflectionPoint_map (T : Affine.Triangle ℝ P) (f : P →ᵃⁱ[ℝ] P₂)
    (hsum : let a2 := dist (T.points 1) (T.points 2) ^ 2
      let b2 := dist (T.points 2) (T.points 0) ^ 2
      let c2 := dist (T.points 0) (T.points 1) ^ 2
      a2 * (c2 - a2) * (a2 - b2) + b2 * (a2 - b2) * (b2 - c2) +
        c2 * (b2 - c2) * (c2 - a2) ≠ 0) :
    eulerReflectionPoint ⟨f ∘ T.points, T.independent.map' f.toAffineMap f.injective⟩ =
      f (eulerReflectionPoint T) := by
  rw [eulerReflectionPoint_def, eulerReflectionPoint_def]
  change baryPoint (f (T.points 0)) (f (T.points 1)) (f (T.points 2))
    (dist (f (T.points 1)) (f (T.points 2)) ^ 2 *
      (dist (f (T.points 0)) (f (T.points 1)) ^ 2 - dist (f (T.points 1)) (f (T.points 2)) ^ 2) *
      (dist (f (T.points 1)) (f (T.points 2)) ^ 2 - dist (f (T.points 2)) (f (T.points 0)) ^ 2))
    (dist (f (T.points 2)) (f (T.points 0)) ^ 2 *
      (dist (f (T.points 1)) (f (T.points 2)) ^ 2 - dist (f (T.points 2)) (f (T.points 0)) ^ 2) *
      (dist (f (T.points 2)) (f (T.points 0)) ^ 2 - dist (f (T.points 0)) (f (T.points 1)) ^ 2))
    (dist (f (T.points 0)) (f (T.points 1)) ^ 2 *
      (dist (f (T.points 2)) (f (T.points 0)) ^ 2 - dist (f (T.points 0)) (f (T.points 1)) ^ 2) *
      (dist (f (T.points 0)) (f (T.points 1)) ^ 2 - dist (f (T.points 1)) (f (T.points 2)) ^ 2)) = _
  simp only [f.dist_map]
  exact (map_baryPoint f.toAffineMap (T.points 0) (T.points 1) (T.points 2) hsum).symm

/-- Affine isometries preserve `inversion`. -/
theorem inversion_map (f : P →ᵃⁱ[ℝ] P₂) (c : P) (R : ℝ) (x : P) :
    inversion (f c) R (f x) = f (inversion c R x) := by
  simp only [inversion_def, f.dist_map, f.map_vadd, map_smul, f.map_vsub]

/-- Every subset of `EuclideanSpace ℝ (Fin 2)` is coplanar. -/
theorem coplanar_eucl (s : Set (EuclideanSpace ℝ (Fin 2))) : Coplanar ℝ s := by
  change Module.rank ℝ (vectorSpan ℝ s) ≤ 2
  refine le_trans (Submodule.rank_le _) ?_
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
  simp

/-- Affine isometry equivalences preserve `Concyclic`. -/
theorem concyclic_map_iff {V' P' V₂' P₂' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
    [MetricSpace P'] [NormedAddTorsor V' P'] [NormedAddCommGroup V₂'] [InnerProductSpace ℝ V₂']
    [MetricSpace P₂'] [NormedAddTorsor V₂' P₂']
    (e : P' ≃ᵃⁱ[ℝ] P₂') (s : Set P') :
    Concyclic (e '' s) ↔ Concyclic s := by
  constructor
  · intro h
    rcases h.1 with ⟨c₂, r, hcs⟩
    refine ⟨⟨e.symm c₂, r, ?_⟩, ?_⟩
    · intro p hp
      have hmem : dist (e p) c₂ = r := hcs (e p) ⟨p, hp, rfl⟩
      rw [← e.dist_map p (e.symm c₂), e.apply_symm_apply]
      exact hmem
    · change Module.rank ℝ (vectorSpan ℝ s) ≤ 2
      have h2 : Module.rank ℝ (vectorSpan ℝ (e '' s)) ≤ 2 := h.2
      have hmap : vectorSpan ℝ (e '' s) =
          (vectorSpan ℝ s).map e.linearIsometryEquiv.toLinearEquiv.toLinearMap := by
        rw [vectorSpan_def, vectorSpan_def, Submodule.map_span]
        congr 1
        ext v
        simp only [Set.mem_vsub, Set.mem_image, exists_exists_and_eq_and]
        constructor
        · rintro ⟨x, hx, y, hy, rfl⟩
          refine ⟨x -ᵥ y, ⟨x, hx, y, hy, rfl⟩, ?_⟩
          change e.linearIsometryEquiv (x -ᵥ y) = e x -ᵥ e y
          exact e.map_vsub x y
        · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
          refine ⟨x, hx, y, hy, ?_⟩
          change e x -ᵥ e y = e.linearIsometryEquiv (x -ᵥ y)
          exact (e.map_vsub x y).symm
      rw [hmap] at h2
      have hfin2 : FiniteDimensional ℝ
          ((vectorSpan ℝ s).map e.linearIsometryEquiv.toLinearEquiv.toLinearMap) :=
        Module.rank_lt_aleph0_iff.mp (lt_of_le_of_lt h2 Cardinal.natCast_lt_aleph0)
      let eqv : (vectorSpan ℝ s) ≃ₗ[ℝ]
          (vectorSpan ℝ s).map e.linearIsometryEquiv.toLinearEquiv.toLinearMap :=
        (vectorSpan ℝ s).equivMapOfInjective e.linearIsometryEquiv.toLinearEquiv.toLinearMap
          e.linearIsometryEquiv.injective
      have hfin : FiniteDimensional ℝ (vectorSpan ℝ s) := eqv.symm.finiteDimensional
      rw [← Module.finrank_eq_rank] at h2 ⊢
      have hfeq : Module.finrank ℝ (vectorSpan ℝ s) =
          Module.finrank ℝ ((vectorSpan ℝ s).map e.linearIsometryEquiv.toLinearEquiv.toLinearMap) :=
        eqv.finrank_eq
      rw [hfeq]
      exact_mod_cast h2
  · intro h
    rcases h.1 with ⟨c, r, hcs⟩
    refine ⟨⟨e c, r, ?_⟩, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      rw [e.dist_map]
      exact hcs p hp
    · change Module.rank ℝ (vectorSpan ℝ (e '' s)) ≤ 2
      have h2 : Module.rank ℝ (vectorSpan ℝ s) ≤ 2 := h.2
      have hfin : FiniteDimensional ℝ (vectorSpan ℝ s) :=
        Module.rank_lt_aleph0_iff.mp (lt_of_le_of_lt h2 Cardinal.natCast_lt_aleph0)
      have hmap : vectorSpan ℝ (e '' s) =
          (vectorSpan ℝ s).map e.linearIsometryEquiv.toLinearEquiv.toLinearMap := by
        rw [vectorSpan_def, vectorSpan_def, Submodule.map_span]
        congr 1
        ext v
        simp only [Set.mem_vsub, Set.mem_image, exists_exists_and_eq_and]
        constructor
        · rintro ⟨x, hx, y, hy, rfl⟩
          refine ⟨x -ᵥ y, ⟨x, hx, y, hy, rfl⟩, ?_⟩
          change e.linearIsometryEquiv (x -ᵥ y) = e x -ᵥ e y
          exact e.map_vsub x y
        · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
          refine ⟨x, hx, y, hy, ?_⟩
          change e x -ᵥ e y = e.linearIsometryEquiv (x -ᵥ y)
          exact (e.map_vsub x y).symm
      rw [hmap]
      let eqv : (vectorSpan ℝ s) ≃ₗ[ℝ]
          (vectorSpan ℝ s).map e.linearIsometryEquiv.toLinearEquiv.toLinearMap :=
        (vectorSpan ℝ s).equivMapOfInjective e.linearIsometryEquiv.toLinearEquiv.toLinearMap
          e.linearIsometryEquiv.injective
      have hfin2 : FiniteDimensional ℝ
          ((vectorSpan ℝ s).map e.linearIsometryEquiv.toLinearEquiv.toLinearMap) :=
        eqv.finiteDimensional
      rw [← Module.finrank_eq_rank] at h2 ⊢
      have hfeq : Module.finrank ℝ (vectorSpan ℝ s) =
          Module.finrank ℝ ((vectorSpan ℝ s).map e.linearIsometryEquiv.toLinearEquiv.toLinearMap) :=
        eqv.finrank_eq
      rw [← hfeq]
      exact_mod_cast h2

end IsometricInvariance

section CoordinateEvaluations

private theorem affineSpan_triangle_eq_top
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    affineSpan ℝ (Set.range T.points) = ⊤ := by
  have hdir : (affineSpan ℝ (Set.range T.points)).direction = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [direction_affineSpan, T.independent.finrank_vectorSpan, finrank_euclideanSpace]
    simp
  have hne : (affineSpan ℝ (Set.range T.points) : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
    ⟨T.points 0, subset_affineSpan ℝ _ ⟨0, rfl⟩⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨y, hy⟩ := hne
  have hsub : x -ᵥ y ∈ (affineSpan ℝ (Set.range T.points)).direction := by
    rw [hdir]
    trivial
  exact (AffineSubspace.vsub_right_mem_direction_iff_mem hy _).mp hsub

/-- Affine independence of three points in `EuclideanSpace ℝ (Fin 2)` characterized by the
$2 \times 2$ determinant $(B_0 - A_0)(C_1 - A_1) - (B_1 - A_1)(C_0 - A_0) \ne 0$. -/
theorem affineIndependent_eucl_iff (A B C : EuclideanSpace ℝ (Fin 2)) :
    AffineIndependent ℝ ![A, B, C] ↔
      (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) ≠ 0 := by
  rw [← det_affineToProj A B C, ne_eq, affineToProj_det_eq_zero_iff_collinear]
  constructor
  · intro hind hcol
    rw [collinear_iff_of_mem (Set.mem_insert A _)] at hcol
    rcases hcol with ⟨v, hv⟩
    obtain ⟨t₁, ht₁⟩ := hv B (by simp)
    obtain ⟨t₂, ht₂⟩ := hv C (by simp)
    have hdep := Fintype.linearIndependent_iff.mp
      (affineIndependent_fin_three_iff_linearIndependent_vsub.mp hind) ![t₂, -t₁]
    have hsum : (∑ i : Fin 2, ![t₂, -t₁] i • ![B -ᵥ A, C -ᵥ A] i) = 0 := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ht₁, ht₂,
        vadd_vsub]
      module
    have hz0 := hdep hsum 0
    simp only [Matrix.cons_val_zero] at hz0
    rw [hz0, zero_smul, zero_vadd] at ht₂
    exact hind.injective.ne (by decide : (2 : Fin 3) ≠ 0) ht₂
  · intro hdet
    rw [affineIndependent_fin_three_iff_linearIndependent_vsub, linearIndependent_fin2]
    refine ⟨fun hCA ↦ hdet ?_, fun a ha ↦ hdet ?_⟩
    · simp only [Matrix.cons_val_one] at hCA
      have h0 : (C -ᵥ A) 0 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hCA
      have h1 : (C -ᵥ A) 1 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hCA
      have h0' : C 0 - A 0 = 0 := h0
      have h1' : C 1 - A 1 = 0 := h1
      rw [collinear_iff_of_mem (Set.mem_insert A _)]
      refine ⟨B -ᵥ A, fun p hp ↦ ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with h | h | h
      · rw [h]; exact ⟨0, by simp⟩
      · rw [h]; exact ⟨1, by simp⟩
      · rw [h]
        refine ⟨0, ?_⟩
        ext i
        fin_cases i
        · simp only [zero_smul, zero_vadd]; exact sub_eq_zero.mp h0'
        · simp only [zero_smul, zero_vadd]; exact sub_eq_zero.mp h1'
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha
      have h0 : (a • (C -ᵥ A)) 0 = (B -ᵥ A) 0 :=
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) ha
      have h1 : (a • (C -ᵥ A)) 1 = (B -ᵥ A) 1 :=
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) ha
      have h0' : B 0 - A 0 = a * (C 0 - A 0) := h0.symm
      have h1' : B 1 - A 1 = a * (C 1 - A 1) := h1.symm
      rw [collinear_iff_of_mem (Set.mem_insert A _)]
      refine ⟨C -ᵥ A, fun p hp ↦ ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with h | h | h
      · rw [h]; exact ⟨0, by simp⟩
      · rw [h]
        refine ⟨a, ?_⟩
        ext i
        fin_cases i
        · change B 0 = a * (C 0 - A 0) + A 0; linarith
        · change B 1 = a * (C 1 - A 1) + A 1; linarith
      · rw [h]; exact ⟨1, by simp⟩

private theorem eucl_inner_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Explicit Cartesian formula for the orthocenter of a triangle in `EuclideanSpace ℝ (Fin 2)`. -/
theorem orthocenter_eq_coord (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    let A := T.points 0
    let B := T.points 1
    let C := T.points 2
    let Δ := (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)
    let pA := B 0 * C 0 + B 1 * C 1
    let pB := C 0 * A 0 + C 1 * A 1
    let pC := A 0 * B 0 + A 1 * B 1
    T.orthocenter =
      !₂[((pA - pB) * (C 1 - A 1) - (pA - pC) * (B 1 - A 1)) / Δ,
        ((B 0 - A 0) * (pA - pC) - (C 0 - A 0) * (pA - pB)) / Δ] := by
  intro A B C Δ pA pB pC
  have hp : ![A, B, C] = T.points := by
    ext i
    fin_cases i <;> rfl
  have hABC : AffineIndependent ℝ ![A, B, C] := hp.symm ▸ T.independent
  have hΔ : Δ ≠ 0 := (affineIndependent_eucl_iff A B C).mp hABC
  set H₀ : EuclideanSpace ℝ (Fin 2) :=
    !₂[((pA - pB) * (C 1 - A 1) - (pA - pC) * (B 1 - A 1)) / Δ,
      ((B 0 - A 0) * (pA - pC) - (C 0 - A 0) * (pA - pB)) / Δ]
  have hH₀0 : H₀ 0 = ((pA - pB) * (C 1 - A 1) - (pA - pC) * (B 1 - A 1)) / Δ := rfl
  have hH₀1 : H₀ 1 = ((B 0 - A 0) * (pA - pC) - (C 0 - A 0) * (pA - pB)) / Δ := rfl
  have hmem : H₀ ∈ affineSpan ℝ (Set.range T.points) := by
    rw [affineSpan_triangle_eq_top T]
    trivial
  have horth1 : ⟪H₀ -ᵥ A, B -ᵥ C⟫ = 0 := by
    rw [eucl_inner_eq]
    change (H₀ 0 - A 0) * (B 0 - C 0) + (H₀ 1 - A 1) * (B 1 - C 1) = 0
    rw [hH₀0, hH₀1]
    field_simp [hΔ]
    dsimp [pA, pB, pC, Δ]
    ring
  have horth2 : ⟪H₀ -ᵥ B, C -ᵥ A⟫ = 0 := by
    rw [eucl_inner_eq]
    change (H₀ 0 - B 0) * (C 0 - A 0) + (H₀ 1 - B 1) * (C 1 - A 1) = 0
    rw [hH₀0, hH₀1]
    field_simp [hΔ]
    dsimp [pA, pB, pC, Δ]
    ring
  refine (T.eq_orthocenter_of_forall_mem_altitude (i₁ := 0) (i₂ := 1) (by decide) ?_ ?_).symm
  · rw [T.altitude_eq_mongePlane (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide),
      Affine.Simplex.mongePlane_def, AffineSubspace.mem_inf_iff]
    refine ⟨?_, hmem⟩
    have hc : ({1, 2}ᶜ : Finset (Fin 3)) = {0} := by decide
    rw [hc, Finset.centroid_singleton, ← AffineSubspace.vsub_right_mem_direction_iff_mem
      (AffineSubspace.self_mem_mk' _ _), AffineSubspace.direction_mk', Submodule.mem_orthogonal']
    intro z hz
    rcases Submodule.mem_span_singleton.mp hz with ⟨r, rfl⟩
    rw [real_inner_smul_right, horth1, mul_zero]
  · rw [T.altitude_eq_mongePlane (i₂ := 2) (i₃ := 0) (by decide) (by decide) (by decide),
      Affine.Simplex.mongePlane_def, AffineSubspace.mem_inf_iff]
    refine ⟨?_, hmem⟩
    have hc : ({2, 0}ᶜ : Finset (Fin 3)) = {1} := by decide
    rw [hc, Finset.centroid_singleton, ← AffineSubspace.vsub_right_mem_direction_iff_mem
      (AffineSubspace.self_mem_mk' _ _), AffineSubspace.direction_mk', Submodule.mem_orthogonal']
    intro z hz
    rcases Submodule.mem_span_singleton.mp hz with ⟨r, rfl⟩
    rw [real_inner_smul_right, horth2, mul_zero]

/-- Explicit Cartesian formula for the circumcenter of a triangle in `EuclideanSpace ℝ (Fin 2)`. -/
theorem circumcenter_eq_coord (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    let A := T.points 0
    let B := T.points 1
    let C := T.points 2
    let Δ := (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)
    let nA := A 0 ^ 2 + A 1 ^ 2
    let nB := B 0 ^ 2 + B 1 ^ 2
    let nC := C 0 ^ 2 + C 1 ^ 2
    T.circumcenter =
      !₂[((nB - nA) * (C 1 - A 1) - (nC - nA) * (B 1 - A 1)) / (2 * Δ),
        ((B 0 - A 0) * (nC - nA) - (C 0 - A 0) * (nB - nA)) / (2 * Δ)] := by
  intro A B C Δ nA nB nC
  have hp : ![A, B, C] = T.points := by
    ext i
    fin_cases i <;> rfl
  have hABC : AffineIndependent ℝ ![A, B, C] := hp.symm ▸ T.independent
  have hΔ : Δ ≠ 0 := (affineIndependent_eucl_iff A B C).mp hABC
  set O₀ : EuclideanSpace ℝ (Fin 2) :=
    !₂[((nB - nA) * (C 1 - A 1) - (nC - nA) * (B 1 - A 1)) / (2 * Δ),
      ((B 0 - A 0) * (nC - nA) - (C 0 - A 0) * (nB - nA)) / (2 * Δ)]
  have hO₀0 : O₀ 0 = ((nB - nA) * (C 1 - A 1) - (nC - nA) * (B 1 - A 1)) / (2 * Δ) := rfl
  have hO₀1 : O₀ 1 = ((B 0 - A 0) * (nC - nA) - (C 0 - A 0) * (nB - nA)) / (2 * Δ) := rfl
  have hmem : O₀ ∈ affineSpan ℝ (Set.range T.points) := by
    rw [affineSpan_triangle_eq_top T]
    trivial
  refine (T.eq_circumcenter_of_dist_eq hmem (r := dist A O₀) fun i ↦ ?_).symm
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two, Real.dist_eq, sq_abs, Real.dist_eq, sq_abs,
    Real.dist_eq, sq_abs, Real.dist_eq, sq_abs]
  fin_cases i
  · rfl
  · change (B 0 - O₀ 0) ^ 2 + (B 1 - O₀ 1) ^ 2 = (A 0 - O₀ 0) ^ 2 + (A 1 - O₀ 1) ^ 2
    rw [hO₀0, hO₀1]
    field_simp [hΔ]
    dsimp [nA, nB, nC, Δ]
    ring
  · change (C 0 - O₀ 0) ^ 2 + (C 1 - O₀ 1) ^ 2 = (A 0 - O₀ 0) ^ 2 + (A 1 - O₀ 1) ^ 2
    rw [hO₀0, hO₀1]
    field_simp [hΔ]
    dsimp [nA, nB, nC, Δ]
    ring

/-- Explicit Cartesian formula for the centroid of a triangle in `EuclideanSpace ℝ (Fin 2)`. -/
theorem centroid_eq_coord (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    T.centroid = (1 / 3 : ℝ) • (T.points 0 + T.points 1 + T.points 2) := by
  ext i
  rw [Affine.Simplex.centroid, Finset.centroid_def,
    Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _
      (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ (by simp)) 0]
  simp only [Finset.weightedVSubOfPoint_apply, Finset.centroidWeights_apply,
    Finset.card_univ, Fintype.card_fin, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [Fin.sum_univ_three]
  norm_num
  ring

/-- Explicit formula for the nine-point center as the midpoint of circumcenter and orthocenter. -/
theorem ninePointCircle_center_eq_midpoint (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    T.ninePointCircle.center = midpoint ℝ T.circumcenter T.orthocenter := by
  ext i
  rw [Affine.Simplex.ninePointCircle_center, T.orthocenter_eq_smul_vsub_vadd_circumcenter]
  simp only [vadd_eq_add, vsub_eq_sub, midpoint_eq_smul_add, PiLp.add_apply, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul]
  norm_num
  ring

/-- Explicit Cartesian formula for reflection across `line[ℝ, P₁, P₂]` ($P_1 \ne P_2$) in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem reflection_line_eq_coord {P₁ P₂ : EuclideanSpace ℝ (Fin 2)} (hP : P₁ ≠ P₂)
    (X : EuclideanSpace ℝ (Fin 2)) :
    let dx := P₂ 0 - P₁ 0
    let dy := P₂ 1 - P₁ 1
    let t := ((X 0 - P₁ 0) * dx + (X 1 - P₁ 1) * dy) / (dx ^ 2 + dy ^ 2)
    let M : EuclideanSpace ℝ (Fin 2) := !₂[P₁ 0 + t * dx, P₁ 1 + t * dy]
    reflection line[ℝ, P₁, P₂] X = (2 : ℝ) • M - X := by
  intro dx dy t M
  have hL2 : dx ^ 2 + dy ^ 2 ≠ 0 := by
    intro h0
    apply hP
    ext i
    fin_cases i
    · have hdx : dx = 0 := by nlinarith [sq_nonneg dx, sq_nonneg dy]
      exact (sub_eq_zero.mp hdx).symm
    · have hdy : dy = 0 := by nlinarith [sq_nonneg dx, sq_nonneg dy]
      exact (sub_eq_zero.mp hdy).symm
  have hM_eq : M = t • (P₂ -ᵥ P₁) +ᵥ P₁ := by
    ext i
    fin_cases i
    · change P₁ 0 + t * dx = t * (P₂ 0 - P₁ 0) + P₁ 0
      dsimp [dx]
      ring
    · change P₁ 1 + t * dy = t * (P₂ 1 - P₁ 1) + P₁ 1
      dsimp [dy]
      ring
  have hM_mem : M ∈ line[ℝ, P₁, P₂] := by
    rw [hM_eq]
    exact smul_vsub_vadd_mem_affineSpan_pair t P₁ P₂
  have horth : ⟪X -ᵥ M, P₂ -ᵥ P₁⟫ = 0 := by
    rw [eucl_inner_eq]
    change (X 0 - M 0) * (P₂ 0 - P₁ 0) + (X 1 - M 1) * (P₂ 1 - P₁ 1) = 0
    have hM0 : M 0 = P₁ 0 + t * dx := rfl
    have hM1 : M 1 = P₁ 1 + t * dy := rfl
    rw [hM0, hM1]
    change (X 0 - (P₁ 0 + t * dx)) * dx + (X 1 - (P₁ 1 + t * dy)) * dy = 0
    dsimp [t]
    field_simp [hL2]
    ring
  have horth_mem : X -ᵥ M ∈ line[ℝ, P₁, P₂].directionᗮ := by
    rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_orthogonal']
    intro y hy
    rw [Submodule.mem_span_singleton] at hy
    rcases hy with ⟨r, rfl⟩
    rw [real_inner_smul_right, ← neg_vsub_eq_vsub_rev P₂ P₁, inner_neg_right,
      horth, neg_zero, mul_zero]
  have hrefl : reflection line[ℝ, P₁, P₂] X = -(X -ᵥ M) +ᵥ M := by
    conv_lhs => rw [← vsub_vadd X M]
    exact reflection_orthogonal_vadd hM_mem horth_mem
  ext i
  rw [hrefl]
  simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

/-- Explicit Cartesian formula for inversion in a circle of center $c$ and radius $R$ in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem inversion_eq_coord (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    let d2 := (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2
    inversion c R x =
      !₂[c 0 + (R ^ 2 / d2) * (x 0 - c 0), c 1 + (R ^ 2 / d2) * (x 1 - c 1)] := by
  intro d2
  have hd_sq : dist x c ^ 2 = d2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs, Real.dist_eq, sq_abs]
  simp only [inversion_def, div_pow, hd_sq]
  ext i
  fin_cases i
  · change (R ^ 2 / d2) * (x 0 - c 0) + c 0 = c 0 + (R ^ 2 / d2) * (x 0 - c 0)
    ring
  · change (R ^ 2 / d2) * (x 1 - c 1) + c 1 = c 1 + (R ^ 2 / d2) * (x 1 - c 1)
    ring

end CoordinateEvaluations

end Papers.arxiv_2312_02024
