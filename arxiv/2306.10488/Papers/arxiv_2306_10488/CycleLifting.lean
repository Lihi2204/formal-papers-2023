module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiu-Yuen Cheng, Zhongzi Wang,
   "Distributions of points on non-extensible closed curves in $\R^3$ realizing maximum
   energies", arXiv:2306.10488, https://arxiv.org/abs/2306.10488, DOI:
   https://doi.org/10.1007/s10711-023-00808-9. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.10488/README.md.
-/

public import Papers.arxiv_2306_10488.Coplanarity
public import Papers.arxiv_2306_10488.SmallCases

/-!
# Convexity Invariance and Collinear / Quadrilateral Cycle Lifting

Invariance of `IsUnitEdges`, `IsPlanarConvexPolygon`, and `IsConvexSpacePolygon` under cyclic
shifts, reversals, and Euclidean isometries, together with exact cycle-lifting theorems for
collinear and quadrilateral (`n = 4`) unit-edge convex reorderings from Shiu-Yuen Cheng and
Zhongzi Wang, *Distributions of points on non-extensible closed curves in $\mathbb{R}^3$ realizing
maximum energies* (`arXiv:2306.10488`). All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2306.10488».isUnitEdges_rotate`,
  `Papers.«arxiv-2306.10488».isUnitEdges_reverse`,
  `Papers.«arxiv-2306.10488».isUnitEdges_map_isometry`.
* `Papers.«arxiv-2306.10488».isPlanarConvexPolygon_rotate`,
  `Papers.«arxiv-2306.10488».isPlanarConvexPolygon_rotate_iff`,
  `Papers.«arxiv-2306.10488».isPlanarConvexPolygon_rotate_iterate_iff`,
  `Papers.«arxiv-2306.10488».isPlanarConvexPolygon_reverse_nondeg`,
  `Papers.«arxiv-2306.10488».isPlanarConvexPolygon_map_isometry`,
  `Papers.«arxiv-2306.10488».isConvexSpacePolygon_map_isometry`.
* `Papers.«arxiv-2306.10488».collinear_lift_of_unitEdges`.
* `Papers.«arxiv-2306.10488».four_lift_of_unitEdges`.

## Source correspondence

* Section 3 (`Cheng-Wang_4.tex`, lines 383–426, 520–547): invariance under polygon symmetries and
  exact unpermuted recovery for degenerate collinear configurations and `n = 4` quadrilaterals.
-/

public section

open Filter Module Set
open scoped BigOperators Real RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_2306_10488

/-! ### Section 1: Invariance Under Rotation, Reversal, and Isometry -/

section Invariance

/-- Cyclic vertex rotation preserves `IsUnitEdges`. -/
theorem isUnitEdges_rotate {P : Type*} [PseudoMetricSpace P] {n : ℕ}
    {poly : Polygon P n} (h : IsUnitEdges poly) : IsUnitEdges poly.rotate := by
  rw [isUnitEdges_iff] at h ⊢
  intro i
  rw [Polygon.edgeLength_rotate]
  exact h (finRotate n i)

/-- Index reversal preserves `IsUnitEdges`. -/
theorem isUnitEdges_reverse {P : Type*} [PseudoMetricSpace P] {n : ℕ}
    {poly : Polygon P n} (h : IsUnitEdges poly) : IsUnitEdges poly.reverse := by
  rw [isUnitEdges_iff] at h ⊢
  intro i
  rw [Polygon.edgeLength_reverse]
  exact h (-finRotate n i)

/-- Isometric maps preserve `IsUnitEdges`. -/
theorem isUnitEdges_map_isometry {P P' : Type*} [PseudoMetricSpace P] [PseudoMetricSpace P']
    {f : P → P'} (hf : Isometry f) {n : ℕ} {poly : Polygon P n} (h : IsUnitEdges poly) :
    IsUnitEdges (poly.map f) := by
  rw [isUnitEdges_iff] at h ⊢
  intro i
  rw [Polygon.edgeLength_def, Polygon.map_apply, Polygon.map_apply, hf.dist_eq,
    ← Polygon.edgeLength_def]
  exact h i

/-- Cyclic vertex rotation preserves `IsPlanarConvexPolygon`. -/
theorem isPlanarConvexPolygon_rotate {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (h : IsPlanarConvexPolygon poly) :
    IsPlanarConvexPolygon poly.rotate := by
  rw [isPlanarConvexPolygon_iff] at h ⊢
  rcases h with ⟨hori, hinj, hint⟩ | hcol
  · left
    have hhull : poly.rotate.hull ℝ = poly.hull ℝ := by
      rw [Polygon.hull_def, Polygon.hull_def, Polygon.vertexSet_def, Polygon.vertexSet_def]
      congr 1
      ext x
      simp only [Set.mem_range, Polygon.rotate_apply]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨finRotate n i, hi⟩,
        fun ⟨i, hi⟩ ↦ ⟨(finRotate n).symm i, by
          rw [Equiv.apply_symm_apply]; exact hi⟩⟩
    refine ⟨?_, fun i j hij ↦ (finRotate n).injective
        (hinj (by simpa only [Polygon.rotate_apply] using hij)),
      hhull ▸ hint⟩
    rcases hori with h1 | h2
    · exact Or.inl ((Polygon.isWeaklyPosConvex_rotate_iff _ _).mpr h1)
    · exact Or.inr ((Polygon.isWeaklyPosConvex_rotate_iff _ _).mpr h2)
  · right
    rw [isCollinearConvex_iff] at hcol ⊢
    obtain ⟨c, u, a, L, hu, hLn, hline, hinc, hdec⟩ := hcol
    have hidx : ∀ s : ℕ, poly.rotate ((finRotate n)^[s] ((finRotate n).symm a)) =
        poly ((finRotate n)^[s] a) := fun s ↦ by
      rw [Polygon.rotate_apply]
      congr 1
      clear hline hinc hdec
      induction s with
      | zero => simp only [Function.iterate_zero_apply, Equiv.apply_symm_apply]
      | succ s ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    refine ⟨c, u, (finRotate n).symm a, L, hu, hLn,
      fun k ↦ by rw [Polygon.rotate_apply]; exact hline (finRotate n k),
      fun s₁ s₂ h12 h2L ↦ by simpa only [hidx] using hinc s₁ s₂ h12 h2L,
      fun s₁ s₂ hL1 h12 h2n ↦ by simpa only [hidx] using hdec s₁ s₂ hL1 h12 h2n⟩

/-- `IsPlanarConvexPolygon` is invariant under cyclic vertex rotation. -/
theorem isPlanarConvexPolygon_rotate_iff {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} :
    IsPlanarConvexPolygon poly.rotate ↔ IsPlanarConvexPolygon poly := by
  refine ⟨fun h ↦ ?_, isPlanarConvexPolygon_rotate⟩
  have hn : poly = Polygon.rotate^[n] poly := by
    cases n with
    | zero => exact Polygon.ext fun i ↦ i.elim0
    | succ m =>
      refine Polygon.ext fun i ↦ ?_
      rw [polygon_rotate_iterate_apply]
      congr 1
      ext
      rw [finRotate_iterate_val_eq_mod, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  cases n with
  | zero =>
    rw [show poly = poly.rotate from Polygon.ext fun i ↦ i.elim0]
    exact h
  | succ m =>
    have hstep : ∀ s : ℕ, IsPlanarConvexPolygon (Polygon.rotate^[s + 1] poly) := fun s ↦ by
      induction s with
      | zero => exact h
      | succ s ih =>
        rw [Function.iterate_succ_apply']
        exact isPlanarConvexPolygon_rotate ih
    simpa [← hn] using hstep m

/-- `IsPlanarConvexPolygon` is invariant under iterated cyclic rotation. -/
theorem isPlanarConvexPolygon_rotate_iterate_iff {n : ℕ} (s : ℕ)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} :
    IsPlanarConvexPolygon (Polygon.rotate^[s] poly) ↔ IsPlanarConvexPolygon poly := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', isPlanarConvexPolygon_rotate_iff, ih]

/-- Orientation reversal preserves nondegenerate `IsPlanarConvexPolygon`. -/
theorem isPlanarConvexPolygon_reverse_nondeg {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hori : poly.IsWeaklyPosConvex EuclideanGeometry.stdPlaneOrientation ∨
      poly.IsWeaklyPosConvex (-EuclideanGeometry.stdPlaneOrientation))
    (hinj : Function.Injective poly) (hint : (interior (poly.hull ℝ)).Nonempty) :
    IsPlanarConvexPolygon poly.reverse := by
  rw [isPlanarConvexPolygon_iff]
  left
  have hhull : poly.reverse.hull ℝ = poly.hull ℝ := by
    rw [Polygon.hull_def, Polygon.hull_def, Polygon.vertexSet_def, Polygon.vertexSet_def]
    congr 1
    ext x
    simp only [Set.mem_range, Polygon.reverse_apply]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨-i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨-i, by simpa using hi⟩⟩
  refine ⟨?_, fun i j hij ↦ by
      rw [Polygon.reverse_apply, Polygon.reverse_apply] at hij
      exact neg_inj.mp (hinj hij),
    hhull ▸ hint⟩
  rcases hori with h1 | h2
  · exact Or.inr ((Polygon.isWeaklyPosConvex_reverse_neg_orientation_iff _ _).mpr h1)
  · left
    have h3 := (Polygon.isWeaklyPosConvex_reverse_neg_orientation_iff
      (-EuclideanGeometry.stdPlaneOrientation) poly).mpr h2
    simpa only [neg_neg] using h3

/-- Affine isometries of `ℝ²` preserve `IsPlanarConvexPolygon`. -/
theorem isPlanarConvexPolygon_map_isometry {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {ϕ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)} (hϕ : Isometry ϕ)
    (hc : IsPlanarConvexPolygon poly) :
    IsPlanarConvexPolygon (poly.map ϕ) := by
  let b0 := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let b1 := EuclideanSpace.basisFun (Fin 2) ℝ 1
  have hlin_norm : ∀ v : EuclideanSpace ℝ (Fin 2), ‖ϕ.linear v‖ = ‖v‖ := fun v ↦ by
    have h := hϕ.dist_eq v 0
    rw [dist_eq_norm, dist_eq_norm, sub_zero] at h
    have hv : ϕ v - ϕ 0 = ϕ.linear v := by
      have h1 : ϕ v = ϕ.linear v +ᵥ ϕ 0 := by simpa using ϕ.map_vadd 0 v
      rw [h1, vadd_eq_add, add_sub_cancel_right]
    rwa [← hv]
  have hu0_sq : (ϕ.linear b0) 0 ^ 2 + (ϕ.linear b0) 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) (hlin_norm b0)
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0, one_pow] at h
    exact h
  have hu1_sq : (ϕ.linear b1) 0 ^ 2 + (ϕ.linear b1) 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) (hlin_norm b1)
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 1, one_pow] at h
    exact h
  have hu01 : (ϕ.linear b0) 0 * (ϕ.linear b1) 0 + (ϕ.linear b0) 1 * (ϕ.linear b1) 1 = 0 := by
    have hnorm2 : ‖b0 + b1‖ ^ 2 = 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [b0, b1, EuclideanSpace.basisFun_apply]
      norm_num
    have h := congrArg (· ^ 2) (hlin_norm (b0 + b1))
    rw [map_add, hnorm2, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h
    simp only [PiLp.add_apply] at h
    linarith
  let D : ℝ :=
    (ϕ.linear b0) 0 * (ϕ.linear b1) 1 - (ϕ.linear b0) 1 * (ϕ.linear b1) 0
  have hD_sq : D ^ 2 = 1 := by dsimp [D]; nlinarith
  have hD_cases : D = 1 ∨ D = -1 := sq_eq_one_iff.mp hD_sq
  have harea_map : ∀ v w : EuclideanSpace ℝ (Fin 2),
      EuclideanGeometry.stdPlaneOrientation.areaForm (ϕ.linear v) (ϕ.linear w) =
        D * EuclideanGeometry.stdPlaneOrientation.areaForm v w := fun v w ↦ by
    have hv : v = v 0 • b0 + v 1 • b1 := by
      ext j; fin_cases j <;> simp [b0, b1, EuclideanSpace.basisFun_apply]
    have hw : w = w 0 • b0 + w 1 • b1 := by
      ext j; fin_cases j <;> simp [b0, b1, EuclideanSpace.basisFun_apply]
    conv_lhs => rw [hv, hw]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
    dsimp [D]
    ring
  rw [isPlanarConvexPolygon_iff] at hc ⊢
  rcases hc with ⟨hori, hinj, hint⟩ | hcol
  · left
    have hinj' : Function.Injective (poly.map ϕ) := fun i j hij ↦ by
      rw [Polygon.map_apply, Polygon.map_apply] at hij
      exact hinj (hϕ.injective hij)
    have hint' : (interior ((poly.map ϕ).hull ℝ)).Nonempty := by
      have hdim : Module.finrank ℝ (vectorSpan ℝ (Set.range (poly.map ϕ))) = 2 := by
        have hdim_poly : Module.finrank ℝ (vectorSpan ℝ (Set.range poly)) ≤ 2 := by
          simpa [finrank_euclideanSpace_fin] using
            Submodule.finrank_le (vectorSpan ℝ (Set.range poly))
        obtain ⟨O, hO⟩ := hint
        have hex_two : ¬ Module.finrank ℝ (vectorSpan ℝ (Set.range poly)) < 2 := by
          intro hlt
          obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior O hO
          have hsub_span : vectorSpan ℝ (poly.hull ℝ) = vectorSpan ℝ (Set.range poly) := by
            rw [Polygon.hull_def, Polygon.vertexSet_def, ← direction_affineSpan,
              affineSpan_convexHull, direction_affineSpan]
          have hle_orth : ∃ w : EuclideanSpace ℝ (Fin 2),
              ‖w‖ = 1 ∧ ∀ x ∈ poly.hull ℝ, ⟪x - O, w⟫ = 0 := by
            have hfin_pos : 0 < Module.finrank ℝ (vectorSpan ℝ (Set.range poly))ᗮ := by
              have h1 := Submodule.finrank_add_finrank_orthogonal
                (vectorSpan ℝ (Set.range poly))
              rw [finrank_euclideanSpace_fin] at h1
              omega
            have : Nontrivial (vectorSpan ℝ (Set.range poly))ᗮ :=
              Module.nontrivial_of_finrank_pos hfin_pos
            obtain ⟨⟨w₀, hw₀⟩, hw₀_ne⟩ := exists_ne (0 : (vectorSpan ℝ (Set.range poly))ᗮ)
            have hw₀_ne' : w₀ ≠ 0 := fun h ↦ hw₀_ne (Subtype.ext h)
            refine ⟨‖w₀‖⁻¹ • w₀, ?_, fun x hx ↦ ?_⟩
            · rw [norm_smul, Real.norm_eq_abs,
                abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hw₀_ne')),
                inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀_ne')]
            · have hx_span : x - O ∈ vectorSpan ℝ (Set.range poly) := by
                rw [← hsub_span]
                exact vsub_mem_vectorSpan ℝ hx (interior_subset hO)
              rw [inner_smul_right,
                (Submodule.mem_orthogonal _ w₀).mp hw₀ (x - O) hx_span, mul_zero]
          obtain ⟨w, hw_norm, hw_zero⟩ := hle_orth
          have hball : O + (r / 2) • w ∈ poly.hull ℝ := interior_subset (hr_sub (by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
              abs_of_pos (half_pos hr_pos), hw_norm, mul_one]
            linarith))
          have hzero := hw_zero _ hball
          rw [add_sub_cancel_left, inner_smul_left, starRingEnd_apply, star_trivial,
            real_inner_self_eq_norm_sq, hw_norm] at hzero
          linarith
        have hdim2 : Module.finrank ℝ (vectorSpan ℝ (Set.range poly)) = 2 := by omega
        have hmap_span :
            (vectorSpan ℝ (Set.range poly)).map ϕ.linear =
              vectorSpan ℝ (Set.range (poly.map ϕ)) := by
          rw [vectorSpan_def, vectorSpan_def]
          refine le_antisymm ?_ ?_
          · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
            rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
            simp only [SetLike.mem_coe, Submodule.mem_comap, AffineMap.linear_apply_vsub]
            exact Submodule.subset_span
              ⟨_, ⟨i, Polygon.map_apply _ _ _⟩, _, ⟨j, Polygon.map_apply _ _ _⟩, rfl⟩
          · rw [Submodule.span_le]
            rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
            dsimp only
            rw [Polygon.map_apply, Polygon.map_apply, ← AffineMap.linear_apply_vsub]
            exact Submodule.mem_map_of_mem
              (Submodule.subset_span ⟨poly i, ⟨i, rfl⟩, poly j, ⟨j, rfl⟩, rfl⟩)
        have hlin_inj : Function.Injective ϕ.linear := fun x y hxy ↦ by
          have : ‖x - y‖ = 0 := by
            rw [← hlin_norm (x - y), map_sub, hxy, sub_self, norm_zero]
          exact sub_eq_zero.mp (norm_eq_zero.mp this)
        rw [← hmap_span, ← LinearMap.range_domRestrict]
        have heq := (LinearEquiv.finrank_eq (LinearEquiv.ofInjective
          (ϕ.linear.domRestrict (vectorSpan ℝ (Set.range poly)))
          (fun x y h ↦ Subtype.ext (hlin_inj h)))).symm
        exact heq.trans hdim2
      rw [Polygon.hull_def, Polygon.vertexSet_def]
      exact nonempty_interior_convexHull_of_finrank_two _ hdim
    have hnondeg : (poly.map ϕ).HasNondegenerateEdges := fun i ↦ by
      have hi := (hori.elim (fun h ↦ h.hasNondegenerateEdges)
        (fun h ↦ h.hasNondegenerateEdges)) i
      rw [Polygon.map_apply, Polygon.map_apply]
      exact hϕ.injective.ne hi
    have hconv_or : (poly.map ϕ).IsWeaklyPosConvex EuclideanGeometry.stdPlaneOrientation ∨
        (poly.map ϕ).IsWeaklyPosConvex (-EuclideanGeometry.stdPlaneOrientation) := by
      have hedge_vec : ∀ i : Fin n, (poly.map ϕ).edgeVec i = ϕ.linear (poly.edgeVec i) :=
        fun i ↦ by
          rw [Polygon.edgeVec_def, Polygon.edgeVec_def, Polygon.map_apply, Polygon.map_apply,
            ← AffineMap.linear_apply_vsub, vsub_eq_sub]
      have hdiff_vec : ∀ i k : Fin n,
          (poly.map ϕ) k - (poly.map ϕ) i = ϕ.linear (poly k - poly i) := fun i k ↦ by
        rw [Polygon.map_apply, Polygon.map_apply, ← vsub_eq_sub (ϕ _),
          ← AffineMap.linear_apply_vsub, vsub_eq_sub]
      rcases hori with h1 | h2 <;> rcases hD_cases with hD1 | hDm1
      · left
        rw [Polygon.isWeaklyPosConvex_iff]
        refine ⟨hnondeg, fun i k ↦ ?_⟩
        rw [Polygon.mem_closedEdgeHalfPlane_iff, vsub_eq_sub, hedge_vec, hdiff_vec, harea_map,
          hD1, one_mul]
        have h := h1.vertex_mem_closedEdgeHalfPlane i k
        rwa [Polygon.mem_closedEdgeHalfPlane_iff, vsub_eq_sub] at h
      · right
        rw [Polygon.isWeaklyPosConvex_iff]
        refine ⟨hnondeg, fun i k ↦ ?_⟩
        rw [Polygon.mem_closedEdgeHalfPlane_iff, vsub_eq_sub, hedge_vec, hdiff_vec,
          Orientation.areaForm_neg_orientation, LinearMap.neg_apply, LinearMap.neg_apply,
          harea_map, hDm1]
        have h := h1.vertex_mem_closedEdgeHalfPlane i k
        rw [Polygon.mem_closedEdgeHalfPlane_iff, vsub_eq_sub] at h
        linarith
      · right
        rw [Polygon.isWeaklyPosConvex_iff]
        refine ⟨hnondeg, fun i k ↦ ?_⟩
        rw [Polygon.mem_closedEdgeHalfPlane_iff, vsub_eq_sub, hedge_vec, hdiff_vec,
          Orientation.areaForm_neg_orientation, LinearMap.neg_apply, LinearMap.neg_apply,
          harea_map, hD1, one_mul]
        have h := h2.vertex_mem_closedEdgeHalfPlane i k
        rw [Polygon.mem_closedEdgeHalfPlane_iff, vsub_eq_sub,
          Orientation.areaForm_neg_orientation, LinearMap.neg_apply, LinearMap.neg_apply] at h
        exact h
      · left
        rw [Polygon.isWeaklyPosConvex_iff]
        refine ⟨hnondeg, fun i k ↦ ?_⟩
        rw [Polygon.mem_closedEdgeHalfPlane_iff, vsub_eq_sub, hedge_vec, hdiff_vec, harea_map,
          hDm1]
        have h := h2.vertex_mem_closedEdgeHalfPlane i k
        rw [Polygon.mem_closedEdgeHalfPlane_iff, vsub_eq_sub,
          Orientation.areaForm_neg_orientation, LinearMap.neg_apply, LinearMap.neg_apply] at h
        linarith
    exact ⟨hconv_or, hinj', hint'⟩
  · right
    rw [isCollinearConvex_iff] at hcol ⊢
    obtain ⟨c, u, a, L, hu_norm, hLn, hline, hinc, hdec⟩ := hcol
    have hin_map : ∀ x y : EuclideanSpace ℝ (Fin 2),
        ⟪ϕ.linear x, ϕ.linear y⟫ = ⟪x, y⟫ := fun x y ↦ by
      have hsub := hlin_norm (x - y)
      have hx := hlin_norm x
      have hy := hlin_norm y
      have hsq : ‖ϕ.linear x - ϕ.linear y‖ ^ 2 = ‖x - y‖ ^ 2 := by rw [← map_sub, hsub]
      rw [norm_sub_sq_real, norm_sub_sq_real, hx, hy] at hsq
      linarith
    have hv_eq : ∀ p : Fin n,
        ⟪(poly.map ϕ) p - ϕ c, ϕ.linear u⟫ = ⟪poly p - c, u⟫ := fun p ↦ by
      rw [Polygon.map_apply, ← vsub_eq_sub (ϕ _), ← AffineMap.linear_apply_vsub, vsub_eq_sub,
        hin_map]
    refine ⟨ϕ c, ϕ.linear u, a, L, by rw [hlin_norm, hu_norm], hLn, fun k ↦ ?_,
      fun s₁ s₂ h12 h2L ↦ by simpa only [hv_eq] using hinc s₁ s₂ h12 h2L,
      fun s₁ s₂ hL1 h12 h2n ↦ by simpa only [hv_eq] using hdec s₁ s₂ hL1 h12 h2n⟩
    obtain ⟨t, ht⟩ := hline k
    refine ⟨t, ?_⟩
    rw [Polygon.map_apply, ht, show c + t • u = (t • u) +ᵥ c from add_comm _ _,
      ϕ.map_vadd, map_smul, vadd_eq_add, add_comm]

/-- Affine isometries of `ℝ³` preserve `IsConvexSpacePolygon`. -/
theorem isConvexSpacePolygon_map_isometry {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 3)) n}
    {ψ : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3)} (hψ : Isometry ψ)
    (hc : IsConvexSpacePolygon poly) :
    IsConvexSpacePolygon (poly.map ψ) := by
  rw [isConvexSpacePolygon_iff] at hc ⊢
  obtain ⟨ι, q, hι, hqc, rfl⟩ := hc
  refine ⟨ψ.comp ι, q, hψ.comp hι, hqc, Polygon.ext fun i ↦ ?_⟩
  simp [Polygon.map_apply]

end Invariance

/-! ### Section 2: Collinear and Quadrilateral Cycle-Lifting Theorems -/

section CollinearAndFourLifting

/-- Collinear cycle lifting: if `Γ = ⟨q ∘ σ⟩` is collinear convex with unit edges and `q` has
unit-bounded edges, then `q` itself is collinear convex with unit edges. -/
theorem collinear_lift_of_unitEdges {n : ℕ}
    {q : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hq : IsUnitBoundedEdges q)
    {σ : Fin n ≃ Fin n}
    (hcol : IsCollinearConvex (⟨q ∘ σ⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) n))
    (hu : IsUnitEdges (⟨q ∘ σ⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) n)) :
    IsCollinearConvex q ∧ IsUnitEdges q := by
  let Γ : Polygon (EuclideanSpace ℝ (Fin 2)) n := ⟨q ∘ σ⟩
  change IsCollinearConvex Γ at hcol
  change IsUnitEdges Γ at hu
  rw [isCollinearConvex_iff] at hcol
  obtain ⟨c, u, a, L, hu_norm, hLn, hline, hinc, hdec⟩ := hcol
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
  let x : Fin n → ℝ := fun i ↦ ⟪Γ i - c, u⟫
  have hΓ_eq : ∀ i : Fin n, Γ i = c + x i • u := fun i ↦ by
    obtain ⟨t, ht⟩ := hline i
    have hxt : x i = t := by
      dsimp only [x]; rw [ht, add_sub_cancel_left, inner_smul_left, starRingEnd_apply,
        star_trivial, huu, mul_one]
    rw [hxt, ht]
  have hx_dist : ∀ i j : Fin n, dist (Γ i) (Γ j) = |x i - x j| := fun i j ↦ by
    rw [hΓ_eq i, hΓ_eq j, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
      hu_norm, mul_one, Real.norm_eq_abs]
  have hu_step : ∀ s : ℕ, |x ((finRotate n)^[s + 1] a) - x ((finRotate n)^[s] a)| = 1 := fun s ↦ by
    rw [Function.iterate_succ_apply', abs_sub_comm, ← hx_dist]
    simpa [Polygon.edgeLength_def] using isUnitEdges_iff.mp hu ((finRotate n)^[s] a)
  have hx_fwd : ∀ s : ℕ, s ≤ L → x ((finRotate n)^[s] a) = x a + (s : ℝ) := fun s hs ↦ by
    induction s with
    | zero => simp
    | succ s ih =>
      have hs1 := hu_step s
      rw [abs_of_nonneg (sub_nonneg.mpr (hinc s (s + 1) (Nat.le_succ s) hs))] at hs1
      have := ih (Nat.le_of_succ_le hs); push_cast; linarith
  have hx_bwd : ∀ s : ℕ, L ≤ s → s ≤ n →
      x ((finRotate n)^[s] a) = x a + 2 * (L : ℝ) - (s : ℝ) := fun s hs1 hs2 ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs1
    induction k with
    | zero => rw [add_zero, hx_fwd L le_rfl]; ring
    | succ k ih =>
      have hk1 := hu_step (L + k)
      rw [abs_of_nonpos (sub_nonpos.mpr (hdec (L + k) (L + k + 1) (by omega) (Nat.le_succ _)
        (by omega)))] at hk1
      change -(x ((finRotate n)^[L + k + 1] a) - x ((finRotate n)^[L + k] a)) = 1 at hk1
      have hih := ih (by omega) (by omega)
      rw [show L + (k + 1) = L + k + 1 by omega]
      push_cast at hih ⊢; linarith
  have hn2L : n = 2 * L := by
    have hrot_n : (finRotate n)^[n] a = a := by
      ext; rw [finRotate_iterate_val_eq_mod, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
    have h1 := hx_bwd n hLn.le le_rfl
    rw [hrot_n] at h1
    have h2 : (n : ℝ) = 2 * (L : ℝ) := by linarith
    exact_mod_cast h2
  have hL_pos : 1 ≤ L := by omega
  let i₀ : Fin n := σ a
  let b : Fin n := (finRotate n)^[L] a
  let iL : Fin n := σ b
  let xq : Fin n → ℝ := fun i ↦ ⟪q i - c, u⟫
  have hxq_eq : ∀ i : Fin n, xq (σ i) = x i := fun _ ↦ rfl
  have hq_line : ∀ i : Fin n, q i = c + xq i • u := fun i ↦ by
    have h := hΓ_eq (σ.symm i)
    dsimp only [Γ] at h; simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
    simpa [xq, x, Γ] using h
  have hq_dist : ∀ i j : Fin n, dist (q i) (q j) = |xq i - xq j| := fun i j ↦ by
    rw [hq_line i, hq_line j, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
      hu_norm, mul_one, Real.norm_eq_abs]
  have hx_a_unique : ∀ i : Fin n, x a ≤ x i ∧ (x i = x a → i = a) := fun i ↦ by
    obtain ⟨d, hdn, hd_eq, _⟩ := exists_finRotate_offset a i
    rcases le_or_gt d L with hdL | hdL
    · rw [← hd_eq, hx_fwd d hdL]
      refine ⟨by linarith [show (0 : ℝ) ≤ d by positivity], fun heq ↦ ?_⟩
      have hd_zero : d = 0 := by exact_mod_cast (by linarith : (d : ℝ) = 0)
      rw [hd_zero]; rfl
    · rw [← hd_eq, hx_bwd d hdL.le hdn.le]
      have hd_lt : (d : ℝ) < 2 * (L : ℝ) := by exact_mod_cast (by omega : d < 2 * L)
      exact ⟨by linarith, fun heq ↦ by linarith⟩
  have hx_b_unique : ∀ i : Fin n, x i ≤ x a + L ∧ (x i = x a + L → i = b) := fun i ↦ by
    obtain ⟨d, hdn, hd_eq, _⟩ := exists_finRotate_offset a i
    rcases le_or_gt d L with hdL | hdL
    · rw [← hd_eq, hx_fwd d hdL]
      have hd_le_r : (d : ℝ) ≤ L := by exact_mod_cast hdL
      refine ⟨by linarith, fun heq ↦ ?_⟩
      have hd_L : d = L := by exact_mod_cast (by linarith : (d : ℝ) = L)
      rw [hd_L]
    · rw [← hd_eq, hx_bwd d hdL.le hdn.le]
      have hd_gt : (L : ℝ) < d := by exact_mod_cast hdL
      exact ⟨by linarith, fun heq ↦ by linarith⟩
  have hxq_min : ∀ i : Fin n, xq i₀ ≤ xq i := fun i ↦ by
    rw [show i = σ (σ.symm i) from (σ.apply_symm_apply i).symm, hxq_eq, hxq_eq]
    exact (hx_a_unique _).1
  have hxq_max : ∀ i : Fin n, xq i ≤ xq iL := fun i ↦ by
    rw [show i = σ (σ.symm i) from (σ.apply_symm_apply i).symm, hxq_eq, hxq_eq]
    have h1 := (hx_b_unique (σ.symm i)).1
    have h2 : x b = x a + L := hx_fwd L le_rfl
    linarith
  have hxiL_eq : xq iL = xq i₀ + L := by
    rw [hxq_eq b, hxq_eq a, hx_fwd L le_rfl]
  obtain ⟨d, hdn, hd_eq, _⟩ := exists_finRotate_offset i₀ iL
  have hstep_q : ∀ s : ℕ, |xq ((finRotate n)^[s + 1] i₀) - xq ((finRotate n)^[s] i₀)| ≤ 1 :=
    fun s ↦ by
      rw [Function.iterate_succ_apply', abs_sub_comm, ← hq_dist]
      simpa [Polygon.edgeLength_def] using isUnitBoundedEdges_iff.mp hq ((finRotate n)^[s] i₀)
  have hdiff_bound : ∀ k : ℕ, xq ((finRotate n)^[k] i₀) - xq i₀ ≤ (k : ℝ) ∧
      xq i₀ - xq ((finRotate n)^[k] i₀) ≤ (k : ℝ) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk1 := hstep_q k
      rcases abs_cases (xq ((finRotate n)^[k + 1] i₀) - xq ((finRotate n)^[k] i₀)) with
        ⟨habs, _⟩ | ⟨habs, _⟩ <;> (push_cast; constructor <;> linarith [ih.1, ih.2])
  have hd_ge_L : L ≤ d := by
    have := (hdiff_bound d).1; rw [hd_eq, hxiL_eq] at this
    exact_mod_cast (by linarith : (L : ℝ) ≤ d)
  have hd_le_L : d ≤ L := by
    have hrot_n : (finRotate n)^[n] i₀ = i₀ := by
      ext; rw [finRotate_iterate_val_eq_mod, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.isLt]
    have h_step : ∀ k : ℕ, xq iL - xq ((finRotate n)^[d + k] i₀) ≤ (k : ℝ) := fun k ↦ by
      induction k with
      | zero => rw [add_zero, hd_eq]; simp
      | succ k ih =>
        have hk1 := hstep_q (d + k)
        rw [show d + (k + 1) = d + k + 1 by omega]
        rcases abs_cases (xq ((finRotate n)^[d + k + 1] i₀) - xq ((finRotate n)^[d + k] i₀)) with
          ⟨habs, _⟩ | ⟨habs, _⟩ <;> (push_cast at *; linarith)
    have h_end := h_step (n - d)
    rw [show d + (n - d) = n by omega, hrot_n, hxiL_eq] at h_end
    have h_real : (L : ℝ) ≤ ((n - d : ℕ) : ℝ) := by linarith
    have : L ≤ n - d := by exact_mod_cast h_real
    omega
  have hd_eq_L : d = L := le_antisymm hd_le_L hd_ge_L
  rw [hd_eq_L] at hd_eq
  have hq_fwd : ∀ s : ℕ, s ≤ L → xq ((finRotate n)^[s] i₀) = xq i₀ + (s : ℝ) := fun s hs ↦ by
    have h_tail : ∀ t s : ℕ, s + t = L →
        xq iL - xq ((finRotate n)^[s] i₀) ≤ (t : ℝ) := fun t ↦ by
      induction t with
      | zero => intro s ht; rw [add_zero] at ht; rw [ht, hd_eq]; simp
      | succ t ih =>
        intro s ht
        have h1 := ih (s + 1) (by omega)
        have hk1 := hstep_q s
        rcases abs_cases (xq ((finRotate n)^[s + 1] i₀) - xq ((finRotate n)^[s] i₀)) with
          ⟨habs, _⟩ | ⟨habs, _⟩ <;> (push_cast at *; linarith)
    have h1 := (hdiff_bound s).1
    have h2 := h_tail (L - s) s (by omega)
    rw [hxiL_eq, Nat.cast_sub hs] at h2
    linarith
  have hq_bwd : ∀ s : ℕ, L ≤ s → s ≤ n →
      xq ((finRotate n)^[s] i₀) = xq i₀ + 2 * (L : ℝ) - (s : ℝ) := fun s hs1 hs2 ↦ by
    have h_head : ∀ t s : ℕ, L + t = s →
        xq iL - xq ((finRotate n)^[s] i₀) ≤ (t : ℝ) := fun t ↦ by
      induction t with
      | zero => intro s ht; rw [add_zero] at ht; rw [← ht, hd_eq]; simp
      | succ t ih =>
        intro s ht
        have h1 := ih (L + t) rfl
        have hk1 := hstep_q (L + t)
        rw [show L + t + 1 = s by omega] at hk1
        rcases abs_cases (xq ((finRotate n)^[s] i₀) - xq ((finRotate n)^[L + t] i₀)) with
          ⟨habs, _⟩ | ⟨habs, _⟩ <;> (push_cast at *; linarith)
    have h_tail : ∀ t s : ℕ, s + t = n →
        xq ((finRotate n)^[s] i₀) - xq i₀ ≤ (t : ℝ) := fun t ↦ by
      induction t with
      | zero =>
        intro s ht
        rw [add_zero] at ht
        have hrot_n : (finRotate n)^[n] i₀ = i₀ := by
          ext; rw [finRotate_iterate_val_eq_mod, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.isLt]
        rw [ht, hrot_n]; simp
      | succ t ih =>
        intro s ht
        have h1 := ih (s + 1) (by omega)
        have hk1 := hstep_q s
        rcases abs_cases (xq ((finRotate n)^[s + 1] i₀) - xq ((finRotate n)^[s] i₀)) with
          ⟨habs, _⟩ | ⟨habs, _⟩ <;> (push_cast at *; linarith)
    have h1 := h_head (s - L) s (by omega)
    have h2 := h_tail (n - s) s (by omega)
    rw [hxiL_eq, Nat.cast_sub hs1] at h1
    rw [Nat.cast_sub hs2, show (n : ℝ) = 2 * (L : ℝ) by exact_mod_cast hn2L] at h2
    linarith
  refine ⟨?_, isUnitEdges_iff.mpr fun r ↦ ?_⟩
  · rw [isCollinearConvex_iff]
    refine ⟨c, u, i₀, L, hu_norm, hLn, fun k ↦ ⟨xq k, hq_line k⟩, ?_, ?_⟩
    · intro s₁ s₂ hs₁₂ hs₂L
      change xq ((finRotate n)^[s₁] i₀) ≤ xq ((finRotate n)^[s₂] i₀)
      rw [hq_fwd s₁ (hs₁₂.trans hs₂L), hq_fwd s₂ hs₂L]
      exact add_le_add_right (by exact_mod_cast hs₁₂) _
    · intro s₁ s₂ hLs₁ hs₁₂ hs₂n
      change xq ((finRotate n)^[s₂] i₀) ≤ xq ((finRotate n)^[s₁] i₀)
      rw [hq_bwd s₂ (hLs₁.trans hs₁₂) hs₂n, hq_bwd s₁ hLs₁ (hs₁₂.trans hs₂n)]
      linarith [show (s₁ : ℝ) ≤ s₂ from by exact_mod_cast hs₁₂]
  · obtain ⟨k, hkn, hk_eq, _⟩ := exists_finRotate_offset i₀ r
    rw [Polygon.edgeLength_def, hq_dist, ← hk_eq, ← Function.iterate_succ_apply' (finRotate n) k i₀]
    rcases lt_or_ge k L with hkL | hkL
    · rw [hq_fwd k hkL.le, hq_fwd (k + 1) hkL]
      push_cast; rw [show xq i₀ + k - (xq i₀ + (k + 1)) = -1 by ring, abs_neg, abs_one]
    · rw [hq_bwd k hkL hkn.le, hq_bwd (k + 1) (by omega) hkn]
      push_cast; rw [show xq i₀ + 2 * L - k - (xq i₀ + 2 * L - (k + 1)) = 1 by ring, abs_one]

/-- Quadrilateral (`n = 4`) cycle lifting: if `Γ = ⟨q ∘ σ⟩` is planar convex with unit edges and
`q` has unit-bounded edges, then `q` itself is planar convex with unit edges. -/
theorem four_lift_of_unitEdges {q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hq : IsUnitBoundedEdges q) {σ : Fin 4 ≃ Fin 4}
    (hc : IsPlanarConvexPolygon (⟨q ∘ σ⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) 4))
    (hu : IsUnitEdges (⟨q ∘ σ⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) 4)) :
    IsPlanarConvexPolygon q ∧ IsUnitEdges q := by
  let Γ : Polygon (EuclideanSpace ℝ (Fin 2)) 4 := ⟨q ∘ σ⟩
  change IsPlanarConvexPolygon Γ at hc
  change IsUnitEdges Γ at hu
  rcases isPlanarConvexPolygon_iff.mp hc with ⟨hori, hinj, hint⟩ | hcol
  · have hdiag := planar_convex_four_diag_sq_sum hc hu
    have hnot_both : ¬ (dist (Γ 0) (Γ 2) ≤ 1 ∧ dist (Γ 1) (Γ 3) ≤ 1) := by
      rintro ⟨h02, h13⟩
      have h02_sq : dist (Γ 0) (Γ 2) ^ 2 ≤ 1 := by
        nlinarith [dist_nonneg (x := Γ 0) (y := Γ 2)]
      have h13_sq : dist (Γ 1) (Γ 3) ^ 2 ≤ 1 := by
        nlinarith [dist_nonneg (x := Γ 1) (y := Γ 3)]
      linarith
    let s : ℕ := (σ 0).val
    let q' : Polygon (EuclideanSpace ℝ (Fin 2)) 4 := Polygon.rotate^[s] q
    let π' : Fin 4 ≃ Fin 4 := (finRotate 4 ^ s : Equiv.Perm (Fin 4)).trans σ.symm
    have hq'_eq : ∀ i : Fin 4, q' i = Γ (π' i) := fun i ↦ by
      dsimp only [q', π', Γ]
      rw [polygon_rotate_iterate_apply]
      simp [Equiv.Perm.coe_pow]
    have hπ0 : π' 0 = 0 := by
      dsimp only [π']
      have hrot0 : (finRotate 4 ^ s) 0 = σ 0 := by
        rw [Equiv.Perm.coe_pow]
        ext
        rw [finRotate_iterate_val_eq_mod, Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_add,
          Nat.mod_eq_of_lt (σ 0).isLt]
      rw [Equiv.trans_apply, hrot0, Equiv.symm_apply_apply]
    have hq'_edge : IsUnitBoundedEdges q' := isUnitBoundedEdges_rotate_iterate hq s
    have h01 : dist (Γ (π' 0)) (Γ (π' 1)) ≤ 1 := by
      rw [← hq'_eq 0, ← hq'_eq 1, show (1 : Fin 4) = finRotate 4 0 by decide,
        ← Polygon.edgeLength_def]
      exact isUnitBoundedEdges_iff.mp hq'_edge 0
    have h12 : dist (Γ (π' 1)) (Γ (π' 2)) ≤ 1 := by
      rw [← hq'_eq 1, ← hq'_eq 2, show (2 : Fin 4) = finRotate 4 1 by decide,
        ← Polygon.edgeLength_def]
      exact isUnitBoundedEdges_iff.mp hq'_edge 1
    have h23 : dist (Γ (π' 2)) (Γ (π' 3)) ≤ 1 := by
      rw [← hq'_eq 2, ← hq'_eq 3, show (3 : Fin 4) = finRotate 4 2 by decide,
        ← Polygon.edgeLength_def]
      exact isUnitBoundedEdges_iff.mp hq'_edge 2
    have h30 : dist (Γ (π' 3)) (Γ (π' 0)) ≤ 1 := by
      rw [← hq'_eq 3, ← hq'_eq 0, show (0 : Fin 4) = finRotate 4 3 by decide,
        ← Polygon.edgeLength_def]
      exact isUnitBoundedEdges_iff.mp hq'_edge 3
    rw [hπ0] at h01 h30
    have hfin4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := fun x ↦ by
      fin_cases x <;> simp
    have hq'_res : IsPlanarConvexPolygon q' ∧ IsUnitEdges q' := by
      rcases hfin4 (π' 1) with h1 | h1 | h1 | h1
      · exact absurd (π'.injective (h1.trans hπ0.symm)) (by decide)
      all_goals rcases hfin4 (π' 2) with h2 | h2 | h2 | h2
      all_goals try exact absurd (π'.injective (h2.trans hπ0.symm)) (by decide)
      all_goals try exact absurd (π'.injective (h1.trans h2.symm)) (by decide)
      all_goals rcases hfin4 (π' 3) with h3 | h3 | h3 | h3
      all_goals try exact absurd (π'.injective (h3.trans hπ0.symm)) (by decide)
      all_goals try exact absurd (π'.injective (h1.trans h3.symm)) (by decide)
      all_goals try exact absurd (π'.injective (h2.trans h3.symm)) (by decide)
      · have hq'id : q' = Γ := Polygon.ext fun i ↦ by
          fin_cases i <;> simp [hq'_eq, hπ0, h1, h2, h3]
        rw [hq'id]
        exact ⟨hc, hu⟩
      · simp only [h1, h2, h3] at h12 h30
        rw [dist_comm] at h30
        exact absurd ⟨h30, h12⟩ hnot_both
      · simp only [h1, h2, h3] at h01 h23
        exact absurd ⟨h01, h23⟩ hnot_both
      · simp only [h1, h2, h3] at h01 h23
        rw [dist_comm (Γ 3) (Γ 1)] at h23
        exact absurd ⟨h01, h23⟩ hnot_both
      · simp only [h1, h2, h3] at h12 h30
        rw [dist_comm] at h12 h30
        exact absurd ⟨h30, h12⟩ hnot_both
      · have hq'rev : q' = Γ.reverse := Polygon.ext fun i ↦ by
          fin_cases i
          · simp [hq'_eq, hπ0, Polygon.reverse_apply]
          · simp [hq'_eq, h1, Polygon.reverse_apply]; rfl
          · simp [hq'_eq, h2, Polygon.reverse_apply]; rfl
          · simp [hq'_eq, h3, Polygon.reverse_apply]; rfl
        rw [hq'rev]
        exact ⟨isPlanarConvexPolygon_reverse_nondeg hori hinj hint, isUnitEdges_reverse hu⟩
    refine ⟨(isPlanarConvexPolygon_rotate_iterate_iff s).mp hq'_res.1,
      isUnitEdges_iff.mpr fun i ↦ ?_⟩
    let j : Fin 4 := (finRotate 4 ^ s).symm i
    have hrot_j : (finRotate 4)^[s] j = i := by
      dsimp only [j]
      rw [← Equiv.Perm.coe_pow]
      exact (finRotate 4 ^ s).apply_symm_apply i
    have hed : q'.edgeLength j = q.edgeLength i := by
      dsimp only [q']
      rw [Polygon.edgeLength_def, Polygon.edgeLength_def, polygon_rotate_iterate_apply,
        polygon_rotate_iterate_apply, ← Function.iterate_succ_apply,
        Function.iterate_succ_apply', hrot_j]
    rw [← hed]
    exact isUnitEdges_iff.mp hq'_res.2 j
  · obtain ⟨hq_col, hq_unit⟩ := collinear_lift_of_unitEdges hq hcol hu
    exact ⟨isPlanarConvexPolygon_iff.mpr (Or.inr hq_col), hq_unit⟩

end CollinearAndFourLifting

end Papers.arxiv_2306_10488
