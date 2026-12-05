module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eyvindur A. Palsson, Edward Yu, "On Optimal
   Point Sets Determining Distinct Triangles", arXiv:2308.13107 (v1),
   https://arxiv.org/abs/2308.13107v1, DOI: https://doi.org/10.37236/12360. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13107.Defs

/-!
# Case-Splitter Lemma, Regular Hexagon Count, and Hexagon Regularizer

Formalization of Section 2 (`\label{lem.case-splitter}` and `\label{lem.hexagon-regularizer}`)
together with the regular-hexagon distinct-triangle baseline (`distinctTriangleCount = 3`) and
diameter-endpoint normalization helpers for `arXiv:2308.13107v1`.

## Main declarations

* `Papers.arxiv_2308_13107.exists_isometry_midpoint_x_axis`,
  `Papers.arxiv_2308_13107.exists_isometry_image_eq_neg_one_one`,
  `Papers.arxiv_2308_13107.exists_similarity_map_diameter_endpoints`: rigid-motion and
  similarity normalizations sending two distinct points to `(-1, 0)` and `(1, 0)`.
* `Papers.arxiv_2308_13107.case_splitter_order`, `Papers.arxiv_2308_13107.case_splitter`,
  `Papers.arxiv_2308_13107.case_splitter_quad_shapes`,
  `Papers.arxiv_2308_13107.reflection_affineSpan_neg_one_one_pt`,
  `Papers.arxiv_2308_13107.pointReflection_midpoint_neg_one_one_pt`,
  `Papers.arxiv_2308_13107.reflection_perpBisector_neg_one_one_pt`: vertex-order reduction,
  isometric reflection classification, and four-point shapes.
* `Papers.arxiv_2308_13107.distinctTriangleCount_regular_six`,
  `Papers.arxiv_2308_13107.distinctTriangleNatCard_regular_six`,
  `Papers.arxiv_2308_13107.distinctTriangleCount_regular_six_of_isRegularPolygonVertexSet`,
  `Papers.arxiv_2308_13107.distinctTriangleNatCard_regular_six_of_isRegularPolygonVertexSet`:
  exact distinct-triangle count `3` of a regular hexagon.
* `Papers.arxiv_2308_13107.hexagon_regularizer`: regular-hexagon characterization from weak
  convexity, `≤ 3` distinct triangles, a diameter `AB`, and four congruent triangles on `AB`.

## Source correspondence

`DistinctTriangles.tex` (`arXiv:2308.13107v1`):
* Section 2: `case_splitter_order`, `case_splitter`,
  `case_splitter_quad_shapes`.
* Section 2: `distinctTriangleCount_regular_six`,
  `hexagon_regularizer`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_13107

open AffineSubspace
open scoped Congruent InnerProductSpace EuclideanGeometry

/-! ### Section 1: Coordinate Normalization Helpers -/

private lemma rotateOrigin_areaForm (θ : ℝ) (u v : Plane) :
    EuclideanGeometry.stdPlaneOrientation.areaForm (rotateOrigin θ u) (rotateOrigin θ v) =
      EuclideanGeometry.stdPlaneOrientation.areaForm u v := by
  rw [← pt_eta u, ← pt_eta v]; simp only [rotateOrigin_pt, areaForm_pt]
  linear_combination (u 0 * v 1 - u 1 * v 0) * Real.sin_sq_add_cos_sq θ

private lemma rotateOrigin_smul (θ r : ℝ) (u : Plane) :
    rotateOrigin θ (r • u) = r • rotateOrigin θ u := by
  rw [rotateOrigin_def, map_smul, ← rotateOrigin_def]

private lemma rotateOrigin_add_angle_apply (θ α : ℝ) :
    rotateOrigin θ (pt (Real.cos α) (Real.sin α)) =
      pt (Real.cos (α + θ)) (Real.sin (α + θ)) := by
  rw [rotateOrigin_pt, Real.cos_add, Real.sin_add]; congr 1; ring

private lemma rotateOrigin_unit_to_x_axis {w : Plane} (hw : ‖w‖ = 1) :
    ∃ θ : ℝ, rotateOrigin θ w = pt 1 0 := by
  let z : ℂ := ⟨w 0, w 1⟩
  have hz_norm : ‖z‖ = 1 := by
    have h := congrArg (· ^ 2) hw; rw [← pt_eta w, norm_pt_sq] at h
    rw [← sq_eq_sq₀ (norm_nonneg z) zero_le_one, one_pow, Complex.sq_norm, Complex.normSq_apply]
    simpa [z, sq] using h
  have hz_eq := Complex.norm_mul_cos_add_sin_mul_I z
  rw [hz_norm, Complex.ofReal_one, one_mul] at hz_eq
  refine ⟨-z.arg, ?_⟩
  rw [← pt_eta w, show w 0 = Real.cos z.arg by
      simpa [z, ← Complex.ofReal_cos] using (congrArg Complex.re hz_eq).symm,
    show w 1 = Real.sin z.arg by
      simpa [z, ← Complex.ofReal_sin] using (congrArg Complex.im hz_eq).symm,
    rotateOrigin_add_angle_apply, add_neg_cancel, Real.cos_zero, Real.sin_zero]

private noncomputable def simMap (m : Plane) (s θ : ℝ) (x : Plane) : Plane :=
  s • rotateOrigin θ (x - m)

private lemma simMap_left_inv (m : Plane) {s : ℝ} (hs : s ≠ 0) (θ : ℝ) (x : Plane) :
    simMap (-(s • rotateOrigin θ m)) s⁻¹ (-θ) (simMap m s θ x) = x := by
  dsimp only [simMap]
  rw [sub_neg_eq_add, ← smul_add, ← rotateOrigin_add, sub_add_cancel, rotateOrigin_smul,
    ← rotateOrigin_add_angle, neg_add_cancel, rotateOrigin_zero_angle, smul_smul,
    inv_mul_cancel₀ hs, one_smul]

private lemma simMap_right_inv (m : Plane) {s : ℝ} (hs : s ≠ 0) (θ : ℝ) (y : Plane) :
    simMap m s θ (simMap (-(s • rotateOrigin θ m)) s⁻¹ (-θ) y) = y := by
  have hm : -(s⁻¹ • rotateOrigin (-θ) (-(s • rotateOrigin θ m))) = m := by
    rw [rotateOrigin_neg, smul_neg, neg_neg, rotateOrigin_smul, ← rotateOrigin_add_angle,
      neg_add_cancel, rotateOrigin_zero_angle, smul_smul, inv_mul_cancel₀ hs, one_smul]
  simpa only [hm, inv_inv, neg_neg] using
    simMap_left_inv (-(s • rotateOrigin θ m)) (inv_ne_zero hs) (-θ) y

private lemma simMap_bijective (m : Plane) {s : ℝ} (hs : 0 < s) (θ : ℝ) :
    Function.Bijective (simMap m s θ) :=
  ⟨fun x y h ↦ by
    have h' := congrArg (simMap (-(s • rotateOrigin θ m)) s⁻¹ (-θ)) h
    rwa [simMap_left_inv m hs.ne' θ, simMap_left_inv m hs.ne' θ] at h',
   fun y ↦ ⟨_, simMap_right_inv m hs.ne' θ y⟩⟩

private lemma simMap_dist (m : Plane) {s : ℝ} (hs : 0 < s) (θ : ℝ) (X Y : Plane) :
    dist (simMap m s θ X) (simMap m s θ Y) = s * dist X Y := by
  rw [dist_eq_norm, simMap, simMap, ← smul_sub, ← rotateOrigin_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos hs, show (X - m) - (Y - m) = X - Y by abel, dist_eq_norm, norm_rotateOrigin]

private lemma areCongruent_image_iff_of_sim {g : Plane → Plane} (hb : Function.Bijective g)
    {c : ℝ} (hc : 0 < c) (hdist : ∀ X Y : Plane, dist (g X) (g Y) = c * dist X Y)
    (S T : Set Plane) : S.AreCongruent T ↔ (g '' S).AreCongruent (g '' T) := by
  let eS : S ≃ (g '' S : Set Plane) := Equiv.Set.image g S hb.injective
  let eT : T ≃ (g '' T : Set Plane) := Equiv.Set.image g T hb.injective
  refine ⟨fun ⟨φ, hφ⟩ ↦ ⟨eS.symm.trans (φ.trans eT), congruent_iff_dist_eq.mpr fun x₁ x₂ ↦ ?_⟩,
    fun ⟨ψ, hψ⟩ ↦ ⟨eS.trans (ψ.trans eT.symm), congruent_iff_dist_eq.mpr fun x₁ x₂ ↦ ?_⟩⟩
  · have hx₁ : g (eS.symm x₁).1 = x₁.1 := congrArg Subtype.val (eS.apply_symm_apply x₁)
    have hx₂ : g (eS.symm x₂).1 = x₂.1 := congrArg Subtype.val (eS.apply_symm_apply x₂)
    change dist x₁.1 x₂.1 = dist (g (φ (eS.symm x₁)).1) (g (φ (eS.symm x₂)).1)
    rw [hdist, ← hφ.dist_eq, ← hx₁, ← hx₂, hdist]
  · have hy₁ : g (eT.symm (ψ (eS x₁))).1 = (ψ (eS x₁)).1 :=
      congrArg Subtype.val (eT.apply_symm_apply (ψ (eS x₁)))
    have hy₂ : g (eT.symm (ψ (eS x₂))).1 = (ψ (eS x₂)).1 :=
      congrArg Subtype.val (eT.apply_symm_apply (ψ (eS x₂)))
    change dist x₁.1 x₂.1 = dist (eT.symm (ψ (eS x₁))).1 (eT.symm (ψ (eS x₂))).1
    apply mul_left_cancel₀ hc.ne'
    rw [← hdist, ← hdist, hy₁, hy₂]; exact hψ.dist_eq (eS x₁) (eS x₂)

private lemma isWeaklyConvexPolygon_simMap {n : ℕ} {poly : Polygon Plane n}
    (h : IsWeaklyConvexPolygon poly) (m : Plane) {s : ℝ} (hs : 0 < s) (θ : ℝ) :
    IsWeaklyConvexPolygon (poly.map (simMap m s θ)) := by
  have hinj := (simMap_bijective m hs θ).injective
  have harea : ∀ u v x : Plane,
      EuclideanGeometry.stdPlaneOrientation.areaForm (simMap m s θ u - simMap m s θ x)
        (simMap m s θ v - simMap m s θ x) =
        s ^ 2 * EuclideanGeometry.stdPlaneOrientation.areaForm (u - x) (v - x) := fun u v x ↦ by
    dsimp only [simMap]
    rw [← smul_sub, ← smul_sub, ← rotateOrigin_sub, ← rotateOrigin_sub]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [rotateOrigin_areaForm, show (u - m) - (x - m) = u - x by abel,
      show (v - m) - (x - m) = v - x by abel]; ring
  rcases isWeaklyConvexPolygon_iff.mp h with ⟨hpoly_inj, hpos | hneg⟩
  · rw [isWeaklyConvexPolygon_iff]
    refine ⟨fun i j hij ↦ hpoly_inj (hinj (by simpa [Polygon.map_apply] using hij)),
      Or.inl ⟨fun i hij ↦ ?_, fun i k ↦ ?_⟩⟩
    · exact hpos.hasNondegenerateEdges i (hinj (by simpa [Polygon.map_apply] using hij))
    · rw [Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub,
        Polygon.map_apply, Polygon.map_apply, Polygon.map_apply, harea]
      exact mul_nonneg (sq_nonneg s) (by
        simpa [Polygon.edgeVec_def, vsub_eq_sub] using hpos.vertex_mem_closedEdgeHalfPlane i k)
  · rw [isWeaklyConvexPolygon_iff]
    refine ⟨fun i j hij ↦ hpoly_inj (hinj (by simpa [Polygon.map_apply] using hij)),
      Or.inr ⟨fun i hij ↦ ?_, fun i k ↦ ?_⟩⟩
    · exact hneg.hasNondegenerateEdges i (hinj (by simpa [Polygon.map_apply] using hij))
    · have hmem := hneg.vertex_mem_closedEdgeHalfPlane i k
      rw [Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub,
        Orientation.areaForm_neg_orientation, LinearMap.neg_apply, LinearMap.neg_apply] at hmem
      rw [Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub,
        Polygon.map_apply, Polygon.map_apply, Polygon.map_apply,
        Orientation.areaForm_neg_orientation, LinearMap.neg_apply, LinearMap.neg_apply, harea]
      nlinarith [sq_nonneg s]

private lemma isWeaklyConvexPolygon_simMap_iff {n : ℕ} (poly : Polygon Plane n) (m : Plane)
    {s : ℝ} (hs : 0 < s) (θ : ℝ) :
    IsWeaklyConvexPolygon (poly.map (simMap m s θ)) ↔ IsWeaklyConvexPolygon poly := by
  refine ⟨fun h ↦ ?_, fun h ↦ isWeaklyConvexPolygon_simMap h m hs θ⟩
  have hbk := isWeaklyConvexPolygon_simMap h (-(s • rotateOrigin θ m)) (inv_pos.mpr hs) (-θ)
  rwa [show (poly.map (simMap m s θ)).map (simMap (-(s • rotateOrigin θ m)) s⁻¹ (-θ)) = poly from
    Polygon.ext fun k ↦ by rw [Polygon.map_apply, Polygon.map_apply, simMap_left_inv m hs.ne' θ]]
    at hbk

private lemma regular_map_affineSim {n : ℕ} (c₀ : Plane) (r₀ θ₀ : ℝ) (a : Plane) (s θ : ℝ) :
    (Polygon.regular n c₀ r₀ θ₀).map (fun x ↦ a + s • rotateOrigin θ x) =
      Polygon.regular n (a + s • rotateOrigin θ c₀) (s * r₀) (θ₀ + θ) := by
  ext k j
  have hpt : Polygon.regular n c₀ r₀ θ₀ k =
      c₀ + r₀ • pt (Real.cos (θ₀ + 2 * Real.pi * (k : ℕ) / n))
        (Real.sin (θ₀ + 2 * Real.pi * (k : ℕ) / n)) := by
    ext i; fin_cases i <;> simp [Polygon.regular_apply]
  rw [Polygon.map_apply]
  change (a + s • rotateOrigin θ (Polygon.regular n c₀ r₀ θ₀ k)) j = _
  rw [hpt, rotateOrigin_add, rotateOrigin_smul, rotateOrigin_add_angle_apply,
    show θ₀ + 2 * Real.pi * (k : ℕ) / n + θ = (θ₀ + θ) + 2 * Real.pi * (k : ℕ) / n by ring,
    smul_add, smul_smul, ← add_assoc]
  fin_cases j <;> simp [Polygon.regular_apply]

private lemma isRegular_simMap {n : ℕ} {poly : Polygon Plane n}
    (h : poly.IsRegular EuclideanGeometry.stdPlaneOrientation) (m : Plane) {s : ℝ} (hs : 0 < s)
    (θ : ℝ) :
    (poly.map (simMap m s θ)).IsRegular EuclideanGeometry.stdPlaneOrientation := by
  have hpos : ∀ p : Polygon Plane n, p.IsPosRegular EuclideanGeometry.stdPlaneOrientation →
      (p.map (simMap m s θ)).IsPosRegular EuclideanGeometry.stdPlaneOrientation := by
    intro p hp
    rcases Polygon.isPosRegular_iff_exists_regular.mp hp with ⟨c₀, r₀, φ₀, hr₀, rfl⟩
    have hm : (Polygon.regular n c₀ r₀ φ₀).map (simMap m s θ) =
        (Polygon.regular n c₀ r₀ φ₀).map
          (fun x ↦ (-s • rotateOrigin θ m) + s • rotateOrigin θ x) :=
      Polygon.ext fun k ↦ by
        simp only [Polygon.map_apply, simMap, rotateOrigin_sub, smul_sub]; module
    rw [hm, regular_map_affineSim]
    exact Polygon.isPosRegular_regular n _ (mul_nonneg hs.le hr₀) (φ₀ + θ)
  have hrev : (poly.map (simMap m s θ)).reverse = poly.reverse.map (simMap m s θ) :=
    Polygon.ext fun k ↦ by simp [Polygon.reverse_apply, Polygon.map_apply]
  rw [Polygon.isRegular_iff, hrev]
  rcases Polygon.isRegular_iff.mp h with h1 | h2
  · exact Or.inl (hpos _ h1)
  · exact Or.inr (hpos _ h2)

private lemma isRegular_simMap_iff {n : ℕ} (poly : Polygon Plane n) (m : Plane) {s : ℝ}
    (hs : 0 < s) (θ : ℝ) :
    (poly.map (simMap m s θ)).IsRegular EuclideanGeometry.stdPlaneOrientation ↔
      poly.IsRegular EuclideanGeometry.stdPlaneOrientation := by
  refine ⟨fun h ↦ ?_, fun h ↦ isRegular_simMap h m hs θ⟩
  have hbk := isRegular_simMap h (-(s • rotateOrigin θ m)) (inv_pos.mpr hs) (-θ)
  rwa [show (poly.map (simMap m s θ)).map (simMap (-(s • rotateOrigin θ m)) s⁻¹ (-θ)) = poly from
    Polygon.ext fun k ↦ by rw [Polygon.map_apply, Polygon.map_apply, simMap_left_inv m hs.ne' θ]]
    at hbk

private lemma isRegularPolygonVertexSet_simMap {n : ℕ} {S : Set Plane}
    (h : EuclideanGeometry.IsRegularPolygonVertexSet n S) (m : Plane) {s : ℝ} (hs : 0 < s)
    (θ : ℝ) : EuclideanGeometry.IsRegularPolygonVertexSet n (simMap m s θ '' S) := by
  rcases (EuclideanGeometry.isRegularPolygonVertexSet_iff).mp h with ⟨poly, hnd, hreg, rfl⟩
  refine (EuclideanGeometry.isRegularPolygonVertexSet_iff).mpr ⟨poly.map (simMap m s θ),
    fun i heq ↦ hnd i ((simMap_bijective m hs θ).injective
      (by simpa [Polygon.map_apply] using heq)),
    isRegular_simMap hreg m hs θ, Polygon.vertexSet_map _ poly⟩

private lemma isRegularPolygonVertexSet_simMap_iff {n : ℕ} (S : Set Plane) (m : Plane) {s : ℝ}
    (hs : 0 < s) (θ : ℝ) :
    EuclideanGeometry.IsRegularPolygonVertexSet n (simMap m s θ '' S) ↔
      EuclideanGeometry.IsRegularPolygonVertexSet n S := by
  refine ⟨fun h ↦ ?_, fun h ↦ isRegularPolygonVertexSet_simMap h m hs θ⟩
  have hbk := isRegularPolygonVertexSet_simMap h (-(s • rotateOrigin θ m)) (inv_pos.mpr hs) (-θ)
  rwa [show simMap (-(s • rotateOrigin θ m)) s⁻¹ (-θ) '' (simMap m s θ '' S) = S from by
    ext x; simp only [Set.mem_image]
    exact ⟨fun ⟨y, ⟨z, hz, hy⟩, hx⟩ ↦ by rwa [← hx, ← hy, simMap_left_inv m hs.ne' θ],
      fun hx ↦ ⟨simMap m s θ x, ⟨x, hx, rfl⟩, simMap_left_inv m hs.ne' θ x⟩⟩] at hbk

private lemma exists_midpoint_rot_of_ne {A B : Plane} (hAB : A ≠ B) :
    ∃ θ : ℝ,
      let m := midpoint ℝ A B
      rotateOrigin θ (A - m) = pt (-(dist A B / 2)) 0 ∧
      rotateOrigin θ (B - m) = pt (dist A B / 2) 0 := by
  set m := midpoint ℝ A B
  have hv_norm : ‖B - m‖ = dist A B / 2 := by
    rw [show B - m = B -ᵥ midpoint ℝ A B by rfl, right_vsub_midpoint, invOf_eq_inv, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2⁻¹), ← dist_eq_norm_vsub Plane,
      dist_comm]
    ring
  have hd_pos : 0 < dist A B / 2 := half_pos (dist_pos.mpr hAB)
  have hv_ne : ‖B - m‖ ≠ 0 := by rw [hv_norm]; exact hd_pos.ne'
  let w : Plane := ‖B - m‖⁻¹ • (B - m)
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hv_ne]
  obtain ⟨θ, hθ⟩ := rotateOrigin_unit_to_x_axis hw_norm
  have hB : rotateOrigin θ (B - m) = pt (dist A B / 2) 0 := by
    have hBm : B - m = (dist A B / 2) • w := by
      dsimp only [w]; rw [hv_norm, smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
    rw [hBm, rotateOrigin_smul, hθ, pt_smul, mul_one, mul_zero]
  have hAm : A - m = -(B - m) := by
    have h1 : A -ᵥ m = -(B -ᵥ m) := by
      rw [left_vsub_midpoint, right_vsub_midpoint, invOf_eq_inv, vsub_eq_sub, vsub_eq_sub]; module
    simpa [vsub_eq_sub] using h1
  exact ⟨θ, by rw [hAm, rotateOrigin_neg, hB, pt_neg, neg_zero], hB⟩

/-- Rigid-isometry normalization sending distinct points `A ≠ B` to `(± dist A B / 2, 0)` with
their midpoint at the origin. -/
theorem exists_isometry_midpoint_x_axis {A B : Plane} (hAB : A ≠ B) :
    ∃ e : Plane ≃ᵃⁱ[ℝ] Plane,
      e (midpoint ℝ A B) = 0 ∧
      e A = pt (-(dist A B / 2)) 0 ∧
      e B = pt (dist A B / 2) 0 ∧
      (∀ {n : ℕ} (poly : Polygon Plane n),
        IsWeaklyConvexPolygon (poly.map e) ↔ IsWeaklyConvexPolygon poly) ∧
      (∀ {n : ℕ} (poly : Polygon Plane n),
        (poly.map e).IsRegular EuclideanGeometry.stdPlaneOrientation ↔
          poly.IsRegular EuclideanGeometry.stdPlaneOrientation) ∧
      (∀ (n : ℕ) (S : Set Plane),
        EuclideanGeometry.IsRegularPolygonVertexSet n (e '' S) ↔
          EuclideanGeometry.IsRegularPolygonVertexSet n S) := by
  obtain ⟨θ, hA, hB⟩ := exists_midpoint_rot_of_ne hAB
  set m := midpoint ℝ A B
  let rot : Plane ≃ₗᵢ[ℝ] Plane := EuclideanGeometry.stdPlaneOrientation.rotation (θ : Real.Angle)
  let e : Plane ≃ᵃⁱ[ℝ] Plane :=
    (AffineIsometryEquiv.vaddConst ℝ m).symm.trans rot.toAffineIsometryEquiv
  have he : ∀ x : Plane, e x = simMap m 1 θ x := fun x ↦ by
    change rot (x -ᵥ m) = 1 • rotateOrigin θ (x - m); rw [one_smul, rotateOrigin_def]; rfl
  have hmap : ∀ {n : ℕ} (poly : Polygon Plane n), poly.map e = poly.map (simMap m 1 θ) :=
    fun poly ↦ Polygon.ext fun k ↦ by simp [Polygon.map_apply, he]
  have himg : ∀ S : Set Plane, e '' S = simMap m 1 θ '' S := fun S ↦ by ext y; simp [he]
  exact ⟨e, by simp [he, simMap], by simpa [he, simMap] using hA, by simpa [he, simMap] using hB,
    fun poly ↦ by rw [hmap]; exact isWeaklyConvexPolygon_simMap_iff poly m zero_lt_one θ,
    fun poly ↦ by rw [hmap]; exact isRegular_simMap_iff poly m zero_lt_one θ,
    fun n S ↦ by rw [himg]; exact isRegularPolygonVertexSet_simMap_iff S m zero_lt_one θ⟩

/-- Rigid-isometry normalization sending two points at distance `2` to `(-1, 0)` and `(1, 0)`
while preserving weak convexity and regularity. -/
theorem exists_isometry_image_eq_neg_one_one {A B : Plane} (hd : dist A B = 2) :
    ∃ e : Plane ≃ᵃⁱ[ℝ] Plane,
      e A = pt (-1) 0 ∧ e B = pt 1 0 ∧
      (∀ {n : ℕ} (poly : Polygon Plane n),
        IsWeaklyConvexPolygon (poly.map e) ↔ IsWeaklyConvexPolygon poly) ∧
      (∀ {n : ℕ} (poly : Polygon Plane n),
        (poly.map e).IsRegular EuclideanGeometry.stdPlaneOrientation ↔
          poly.IsRegular EuclideanGeometry.stdPlaneOrientation) ∧
      (∀ (n : ℕ) (S : Set Plane),
        EuclideanGeometry.IsRegularPolygonVertexSet n (e '' S) ↔
          EuclideanGeometry.IsRegularPolygonVertexSet n S) := by
  obtain ⟨e, -, hA, hB, hc, hr, hv⟩ := exists_isometry_midpoint_x_axis (dist_pos.mp (by linarith))
  rw [hd, show (2 : ℝ) / 2 = 1 by norm_num] at hA hB
  exact ⟨e, hA, hB, hc, hr, hv⟩

/-- Positive similarity normalization mapping `A, B ∈ P` (`A ≠ B`) to `(-1, 0)` and `(1, 0)`
while preserving diameters, triangle congruence, `distinctTriangleCount`, weak convexity, and
polygon regularity. -/
theorem exists_similarity_map_diameter_endpoints {P : Set Plane} {A B : Plane}
    (hA : A ∈ P) (hB : B ∈ P) (hAB : A ≠ B) :
    ∃ g : Plane → Plane, Function.Bijective g ∧
      (∃ c : ℝ, 0 < c ∧ ∀ X Y : Plane, dist (g X) (g Y) = c * dist X Y) ∧
      g A = pt (-1) 0 ∧ g B = pt 1 0 ∧
      pt (-1) 0 ∈ g '' P ∧ pt 1 0 ∈ g '' P ∧
      (IsDiameter P A B →
        IsDiameter (g '' P) (pt (-1) 0) (pt 1 0) ∧
          ∀ X ∈ g '' P, ∀ Y ∈ g '' P, dist X Y ≤ 2) ∧
      (∀ S T : Set Plane, S.AreCongruent T ↔ (g '' S).AreCongruent (g '' T)) ∧
      (g '' P).distinctTriangleCount = P.distinctTriangleCount ∧
      (∀ n : ℕ, EuclideanGeometry.IsRegularPolygonVertexSet n (g '' P) ↔
        EuclideanGeometry.IsRegularPolygonVertexSet n P) ∧
      (∀ {n : ℕ} (poly : Polygon Plane n),
        IsWeaklyConvexPolygon (poly.map g) ↔ IsWeaklyConvexPolygon poly) ∧
      (∀ {n : ℕ} (poly : Polygon Plane n),
        (poly.map g).IsRegular EuclideanGeometry.stdPlaneOrientation ↔
          poly.IsRegular EuclideanGeometry.stdPlaneOrientation) := by
  obtain ⟨θ, hAθ, hBθ⟩ := exists_midpoint_rot_of_ne hAB
  set m := midpoint ℝ A B; set c : ℝ := 2 / dist A B
  have hd_pos : 0 < dist A B := dist_pos.mpr hAB
  have hc_pos : 0 < c := by positivity
  let g := simMap m c θ
  have hg_bij := simMap_bijective m hc_pos θ
  have hg_dist := simMap_dist m hc_pos θ
  have hg_A : g A = pt (-1) 0 := by
    simp only [g, simMap, hAθ, pt_smul, mul_zero]; congr 1; simp only [c]; field_simp [hd_pos.ne']
  have hg_B : g B = pt 1 0 := by
    simp only [g, simMap, hBθ, pt_smul, mul_zero]; congr 1; simp only [c]; field_simp [hd_pos.ne']
  have hcount : (g '' P).distinctTriangleCount = P.distinctTriangleCount := by
    have hcmp : g '' P = (c • ·) '' (rotateOrigin θ '' ((· + -m) '' P)) := by
      ext y; simp only [g, simMap, Set.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨rotateOrigin θ (x - m), ⟨x - m, ⟨x, hx, sub_eq_add_neg x m⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
        exact ⟨x, hx, by rw [sub_eq_add_neg]⟩
    rw [hcmp, Set.distinctTriangleCount_image_smul hc_pos.ne',
      (isometry_rotateOrigin θ).distinctTriangleCount_image, Set.distinctTriangleCount_image_add]
  refine ⟨g, hg_bij, ⟨c, hc_pos, hg_dist⟩, hg_A, hg_B, ⟨A, hA, hg_A⟩, ⟨B, hB, hg_B⟩, ?_,
    areCongruent_image_iff_of_sim hg_bij hc_pos hg_dist, hcount,
    fun n ↦ isRegularPolygonVertexSet_simMap_iff P m hc_pos θ,
    fun poly ↦ isWeaklyConvexPolygon_simMap_iff poly m hc_pos θ,
    fun poly ↦ isRegular_simMap_iff poly m hc_pos θ⟩
  intro hdiam
  have hd_all : ∀ X ∈ g '' P, ∀ Y ∈ g '' P, dist X Y ≤ 2 := by
    rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩; rw [hg_dist]
    calc c * dist X Y ≤ c * dist A B :=
          mul_le_mul_of_nonneg_left ((isDiameter_iff.mp hdiam).2.2 X hX Y hY) hc_pos.le
      _ = 2 := by simp [c, div_mul_cancel₀ _ hd_pos.ne']
  refine ⟨isDiameter_iff.mpr ⟨⟨A, hA, hg_A⟩, ⟨B, hB, hg_B⟩, fun X hX Y hY ↦ ?_⟩, hd_all⟩
  rw [← hg_A, ← hg_B, hg_dist A B,
    show c * dist A B = 2 by simp [c, div_mul_cancel₀ _ hd_pos.ne']]
  exact hd_all X hX Y hY

/-! ### Section 2: Case-Splitter Lemma (`lem.case-splitter`) -/

/-- **Ordered vertex reduction of `lem.case-splitter`**: if `{A, B, C}` and `{A, B, D}` are
congruent subsets of the plane, then either `![A, B, C] ≅ ![A, B, D]` or
`![A, B, C] ≅ ![B, A, D]`. -/
theorem case_splitter_order {A B C D : Plane}
    (hcong : ({A, B, C} : Set Plane).AreCongruent {A, B, D}) :
    (![A, B, C] ≅ ![A, B, D]) ∨ (![A, B, C] ≅ ![B, A, D]) := by
  obtain ⟨σ, hσ⟩ := Set.areCongruent_triple_iff_perm.mp hcong
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have hAB : dist A B = dist (![A, B, D] (σ 0)) (![A, B, D] (σ 1)) := hσ.dist_eq 0 1
  have hBC : dist B C = dist (![A, B, D] (σ 1)) (![A, B, D] (σ 2)) := hσ.dist_eq 1 2
  have hCA : dist C A = dist (![A, B, D] (σ 2)) (![A, B, D] (σ 0)) := hσ.dist_eq 2 0
  have fin3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := fun i ↦ by fin_cases i <;> simp
  rcases fin3 (σ 0) with hi0 | hi0 | hi0 <;> rcases fin3 (σ 1) with hi1 | hi1 | hi1 <;>
    rcases fin3 (σ 2) with hi2 | hi2 | hi2
  all_goals rw [hi0, hi1] at h01 hAB; rw [hi1, hi2] at h12 hBC; rw [hi2, hi0] at h02 hCA
  all_goals try exact absurd rfl h01
  all_goals try exact absurd rfl h12
  all_goals try exact absurd rfl h02
  all_goals simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hAB hBC hCA
  · exact Or.inl (EuclideanGeometry.side_side_side rfl hBC hCA)
  · exact Or.inl (EuclideanGeometry.side_side_side rfl (by rw [dist_comm B D]; exact hBC)
      (by rw [dist_comm D A]; exact (hCA.trans (dist_comm B A)).trans hAB))
  · exact Or.inr (EuclideanGeometry.side_side_side (dist_comm A B) hBC hCA)
  · exact Or.inr (EuclideanGeometry.side_side_side (dist_comm A B)
      (by rw [dist_comm A D]; exact hBC)
      (by rw [dist_comm D B]; exact hCA.trans hAB))
  · exact Or.inr (EuclideanGeometry.side_side_side (dist_comm A B)
      (by rw [dist_comm A D]; exact hBC.trans hAB)
      (by rw [dist_comm D B]; exact hCA))
  · exact Or.inl (EuclideanGeometry.side_side_side rfl
      (by rw [dist_comm B D]; exact hBC.trans ((dist_comm B A).trans hAB))
      (by rw [dist_comm D A]; exact hCA))

/-- **Case-splitter lemma (`lem.case-splitter`)**: if `A ≠ B`, `C ≠ D`, and `{A, B, C}` is
congruent to `{A, B, D}`, then either `![A, B, C] ≅ ![A, B, D]` or `![A, B, C] ≅ ![B, A, D]`,
and `D` is the reflection of `C` across the line `AB`, the midpoint of `AB`, or the perpendicular
bisector of `AB`. -/
theorem case_splitter {A B C D : Plane} (hAB : A ≠ B) (hCD : C ≠ D)
    (hcong : ({A, B, C} : Set Plane).AreCongruent {A, B, D}) :
    ((![A, B, C] ≅ ![A, B, D]) ∨ (![A, B, C] ≅ ![B, A, D])) ∧
      (D = EuclideanGeometry.reflection (affineSpan ℝ ({A, B} : Set Plane)) C ∨
        D = Equiv.pointReflection (midpoint ℝ A B) C ∨
        D = EuclideanGeometry.reflection (perpBisector A B) C) := by
  have hord := case_splitter_order hcong
  refine ⟨hord, ?_⟩
  rcases hord with h1 | h2
  · obtain ⟨e, he⟩ := h1.exists_affineIsometryEquiv
    rcases EuclideanGeometry.eq_refl_or_reflection_of_fixes_pair hAB e (he 0) (he 1) with
      rfl | rfl
    · exact absurd (he 2).symm hCD.symm
    · exact Or.inl (he 2).symm
  · obtain ⟨e, he⟩ := h2.exists_affineIsometryEquiv
    rcases EuclideanGeometry.eq_pointReflection_or_reflection_perpBisector_of_swaps_pair
        hAB e (he 0) (he 1) with hpt | rfl
    · exact Or.inr (Or.inl ((he 2).symm.trans (congrFun hpt C)))
    · exact Or.inr (Or.inr (he 2).symm)

/-- Coordinate formula for reflection across the line through `(-1, 0)` and `(1, 0)`. -/
@[simp] theorem reflection_affineSpan_neg_one_one_pt (x y : ℝ) :
    EuclideanGeometry.reflection
        (affineSpan ℝ ({pt (-1) 0, pt 1 0} : Set Plane)) (pt x y) = pt x (-y) := by
  set s := affineSpan ℝ ({pt (-1) 0, pt 1 0} : Set Plane)
  have hmem : pt x 0 ∈ s := by
    have hline : AffineMap.lineMap (pt (-1) 0) (pt 1 0) ((x + 1) / 2) = pt x 0 := by
      rw [AffineMap.lineMap_apply_module]; ext i; fin_cases i <;> simp; ring
    exact hline ▸ AffineMap.lineMap_mem_affineSpan_pair ((x + 1) / 2) (pt (-1) 0) (pt 1 0)
  have horth : pt 0 y ∈ s.directionᗮ := by
    rw [direction_affineSpan, vectorSpan_pair, ← neg_vsub_eq_vsub_rev (pt 1 0) (pt (-1) 0),
      Submodule.mem_orthogonal_singleton_iff_inner_right, vsub_eq_sub, pt_sub, inner_neg_left,
      inner_pt]
    ring
  rw [show pt x y = pt 0 y +ᵥ pt x 0 by simp,
    EuclideanGeometry.reflection_orthogonal_vadd hmem horth]
  simp

/-- Coordinate formula for point reflection across the midpoint of `(-1, 0)` and `(1, 0)`. -/
@[simp] theorem pointReflection_midpoint_neg_one_one_pt (x y : ℝ) :
    Equiv.pointReflection (midpoint ℝ (pt (-1) 0) (pt 1 0)) (pt x y) = pt (-x) (-y) := by
  have hm : midpoint ℝ (pt (-1) 0) (pt 1 0) = 0 := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]; simp
  rw [hm, Equiv.pointReflection_apply]; simp

/-- Coordinate formula for reflection across the perpendicular bisector of `(-1, 0)` and
`(1, 0)`. -/
@[simp] theorem reflection_perpBisector_neg_one_one_pt (x y : ℝ) :
    EuclideanGeometry.reflection
        (perpBisector (pt (-1) 0) (pt 1 0)) (pt x y) = pt (-x) y := by
  set s := perpBisector (pt (-1) 0) (pt 1 0)
  have hmem : pt 0 y ∈ s := by
    rw [mem_perpBisector_iff_dist_eq, ← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_pt_sq, dist_pt_sq]
    ring
  have horth : pt x 0 ∈ s.directionᗮ := by
    rw [direction_perpBisector]
    refine Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton.mpr ⟨x / 2, ?_⟩)
    rw [vsub_eq_sub, pt_sub, pt_smul]; congr 1 <;> ring
  rw [show pt x y = pt x 0 +ᵥ pt 0 y by simp,
    EuclideanGeometry.reflection_orthogonal_vadd hmem horth]
  simp

/-- **Four-point shape classification corollary of `lem.case-splitter`**: characterizes the
reflection cases via side-length equalities, collinearity exclusions, and diagonal
orthogonality or base parallelism. -/
theorem case_splitter_quad_shapes {A B C D : Plane} (hAB : A ≠ B) (hCD : C ≠ D)
    (hcong : ({A, B, C} : Set Plane).AreCongruent {A, B, D}) :
    (D = EuclideanGeometry.reflection (affineSpan ℝ ({A, B} : Set Plane)) C ∧
        C ∉ affineSpan ℝ ({A, B} : Set Plane) ∧
        dist A D = dist A C ∧ dist B D = dist B C ∧ ⟪D - C, B - A⟫_ℝ = 0) ∨
      (D = Equiv.pointReflection (midpoint ℝ A B) C ∧
        C ≠ midpoint ℝ A B ∧
        D - B = A - C ∧ dist A D = dist B C ∧ dist B D = dist A C) ∨
      (D = EuclideanGeometry.reflection (perpBisector A B) C ∧
        dist A C ≠ dist B C ∧
        dist A D = dist B C ∧ dist B D = dist A C ∧ ∃ t : ℝ, D - C = t • (B - A)) := by
  rcases (case_splitter hAB hCD hcong).2 with h1 | h2 | h3
  · have hCnot : C ∉ affineSpan ℝ ({A, B} : Set Plane) := fun hmem ↦
      hCD ((EuclideanGeometry.reflection_eq_self_iff C).mpr hmem ▸ h1).symm
    have hAD : dist A D = dist A C :=
      h1 ▸ EuclideanGeometry.dist_reflection_eq_of_mem _ (left_mem_affineSpan_pair ℝ A B) C
    have hBD : dist B D = dist B C :=
      h1 ▸ EuclideanGeometry.dist_reflection_eq_of_mem _ (right_mem_affineSpan_pair ℝ A B) C
    have horth : ⟪D - C, B - A⟫_ℝ = 0 := by
      have hsq : ‖D - A‖ ^ 2 - ‖D - B‖ ^ 2 = ‖C - A‖ ^ 2 - ‖C - B‖ ^ 2 := by
        rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm,
          dist_comm D A, dist_comm D B, dist_comm C A, dist_comm C B, hAD, hBD]
      rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real] at hsq
      rw [inner_sub_left, inner_sub_right, inner_sub_right]; linarith
    exact Or.inl ⟨h1, hCnot, hAD, hBD, horth⟩
  · have hCm : C ≠ midpoint ℝ A B := fun hmem ↦
      hCD ((by rw [h2, hmem, Equiv.pointReflection_self] :
        D = midpoint ℝ A B).trans hmem.symm).symm
    have hDB : D - B = A - C := by
      rw [h2, Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add, midpoint_eq_smul_add,
        invOf_eq_inv]
      module
    have hAD : dist A D = dist B C := by
      rw [dist_eq_norm, dist_eq_norm, show A - D = C - B by
        have h : D - B - (A - C) = 0 := sub_eq_zero.mpr hDB
        rw [show D - B - (A - C) = (C - B) - (A - D) by abel, sub_eq_zero] at h
        exact h.symm, norm_sub_rev]
    have hBD : dist B D = dist A C := by
      rw [dist_eq_norm, dist_eq_norm, ← norm_neg (B - D), neg_sub, hDB, norm_sub_rev]
    exact Or.inr (Or.inl ⟨h2, hCm, hDB, hAD, hBD⟩)
  · have hCnot : C ∉ perpBisector A B := fun hmem ↦
      hCD ((EuclideanGeometry.reflection_eq_self_iff C).mpr hmem ▸ h3).symm
    have hne : dist A C ≠ dist B C := fun heq ↦
      hCnot ((mem_perpBisector_iff_dist_eq').mpr heq)
    have hAD : dist A D = dist B C := by
      rw [h3, EuclideanGeometry.dist_reflection, EuclideanGeometry.reflection_perpBisector_left]
    have hBD : dist B D = dist A C := by
      rw [h3, EuclideanGeometry.dist_reflection, EuclideanGeometry.reflection_perpBisector_right]
    have hBA_ne : ‖B - A‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hAB.symm)
    let t : ℝ := -(2 * ⟪C - midpoint ℝ A B, B - A⟫_ℝ / ‖B - A‖ ^ 2)
    let v : Plane := (-t / 2) • (B - A)
    let q : Plane := C - v
    have hq_mem : q ∈ perpBisector A B := by
      rw [mem_perpBisector_iff_inner_eq_zero]
      have hqm : q -ᵥ midpoint ℝ A B = (C - midpoint ℝ A B) - v := by
        simp only [q, vsub_eq_sub]; abel
      rw [hqm, inner_sub_left, vsub_eq_sub]
      dsimp only [v, t]
      rw [inner_smul_left, real_inner_self_eq_norm_sq, starRingEnd_apply, star_trivial]
      field_simp [hBA_ne]; ring
    have hv_orth : v ∈ (perpBisector A B).directionᗮ := by
      rw [direction_perpBisector]
      exact Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton.mpr ⟨-t / 2, rfl⟩)
    have hDC : D - C = t • (B - A) := by
      have hCp : C = v +ᵥ q := by simp [q]
      have hD_eq : D = -v +ᵥ q := by
        calc D = EuclideanGeometry.reflection (perpBisector A B) (v +ᵥ q) := hCp ▸ h3
          _ = -v +ᵥ q := EuclideanGeometry.reflection_orthogonal_vadd hq_mem hv_orth
      rw [hD_eq, hCp, vadd_eq_add, vadd_eq_add]
      dsimp only [v]
      module
    exact Or.inr (Or.inr ⟨h3, hne, hAD, hBD, t, hDC⟩)

/-! ### Section 3: Distinct-Triangle Count of the Regular Hexagon -/

private noncomputable def hexDist (m : Fin 6) : ℝ :=
  if m = 0 then 0 else if m = 1 ∨ m = 5 then 1 else if m = 2 ∨ m = 4 then Real.sqrt 3 else 2

private lemma unitHexVertex_vals :
    Polygon.regular 6 0 1 0 0 = pt 1 0 ∧
    Polygon.regular 6 0 1 0 1 = pt (1 / 2) (Real.sqrt 3 / 2) ∧
    Polygon.regular 6 0 1 0 2 = pt (-1 / 2) (Real.sqrt 3 / 2) ∧
    Polygon.regular 6 0 1 0 3 = pt (-1) 0 ∧
    Polygon.regular 6 0 1 0 4 = pt (-1 / 2) (-Real.sqrt 3 / 2) ∧
    Polygon.regular 6 0 1 0 5 = pt (1 / 2) (-Real.sqrt 3 / 2) := by
  have hc1 : Real.cos (0 + 2 * Real.pi * 1 / 6) = 1 / 2 := by
    rw [show (0 : ℝ) + 2 * Real.pi * 1 / 6 = Real.pi / 3 by ring, Real.cos_pi_div_three]
  have hs1 : Real.sin (0 + 2 * Real.pi * 1 / 6) = Real.sqrt 3 / 2 := by
    rw [show (0 : ℝ) + 2 * Real.pi * 1 / 6 = Real.pi / 3 by ring, Real.sin_pi_div_three]
  have hc2 : Real.cos (0 + 2 * Real.pi * 2 / 6) = -1 / 2 := by
    rw [show (0 : ℝ) + 2 * Real.pi * 2 / 6 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring
  have hs2 : Real.sin (0 + 2 * Real.pi * 2 / 6) = Real.sqrt 3 / 2 := by
    rw [show (0 : ℝ) + 2 * Real.pi * 2 / 6 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hc4 : Real.cos (0 + 2 * Real.pi * 4 / 6) = -1 / 2 := by
    rw [show (0 : ℝ) + 2 * Real.pi * 4 / 6 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]; ring
  have hs4 : Real.sin (0 + 2 * Real.pi * 4 / 6) = -Real.sqrt 3 / 2 := by
    rw [show (0 : ℝ) + 2 * Real.pi * 4 / 6 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_three]; ring
  have hc5 : Real.cos (0 + 2 * Real.pi * 5 / 6) = 1 / 2 := by
    rw [show (0 : ℝ) + 2 * Real.pi * 5 / 6 = 2 * Real.pi - Real.pi / 3 by ring,
      Real.cos_two_pi_sub, Real.cos_pi_div_three]
  have hs5 : Real.sin (0 + 2 * Real.pi * 5 / 6) = -Real.sqrt 3 / 2 := by
    rw [show (0 : ℝ) + 2 * Real.pi * 5 / 6 = 2 * Real.pi - Real.pi / 3 by ring,
      Real.sin_two_pi_sub, Real.sin_pi_div_three]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext j; fin_cases j <;> simp [Polygon.regular_apply]
  · ext j; fin_cases j <;> simp [Polygon.regular_apply]
    · simpa using hc1
    · simpa using hs1
  · ext j; fin_cases j <;> simp [Polygon.regular_apply]
    · simpa using hc2
    · simpa using hs2
  · ext j; fin_cases j <;> simp [Polygon.regular_apply,
      show (0 : ℝ) + 2 * Real.pi * 3 / 6 = Real.pi by ring]
  · ext j; fin_cases j <;> simp [Polygon.regular_apply]
    · simpa using hc4
    · simpa [neg_div] using hs4
  · ext j; fin_cases j <;> simp [Polygon.regular_apply]
    · simpa using hc5
    · simpa [neg_div] using hs5

private lemma hexDist_vals :
    hexDist 0 = 0 ∧ hexDist 1 = 1 ∧ hexDist 2 = Real.sqrt 3 ∧
      hexDist 3 = 2 ∧ hexDist 4 = Real.sqrt 3 ∧ hexDist 5 = 1 :=
  ⟨by simp [hexDist], by simp [hexDist],
   by simp only [hexDist]; norm_num,
   by simp only [hexDist]; norm_num,
   by simp only [hexDist]; norm_num,
   by simp [hexDist]⟩

private lemma dist_regular_six_eq (i j : Fin 6) :
    dist (Polygon.regular 6 0 1 0 i) (Polygon.regular 6 0 1 0 j) = hexDist (j - i) := by
  have hrot : ∀ k : Fin 6, rotateOrigin (-(2 * Real.pi * (i : ℕ) / 6))
      (Polygon.regular 6 0 1 0 k) = Polygon.regular 6 0 1 0 (k - i) := fun k ↦ by
    have hk : Polygon.regular 6 0 1 0 k =
        pt (Real.cos (2 * Real.pi * (k : ℕ) / 6)) (Real.sin (2 * Real.pi * (k : ℕ) / 6)) := by
      ext r; fin_cases r <;> simp [Polygon.regular_apply]
    have hki : Polygon.regular 6 0 1 0 (k - i) =
        pt (Real.cos (2 * Real.pi * ((k - i : Fin 6) : ℕ) / 6))
          (Real.sin (2 * Real.pi * ((k - i : Fin 6) : ℕ) / 6)) := by
      ext r; fin_cases r <;> simp [Polygon.regular_apply]
    rw [hk, rotateOrigin_add_angle_apply, hki]
    have hmod : ∃ m : ℤ, 2 * Real.pi * (k : ℕ) / 6 + -(2 * Real.pi * (i : ℕ) / 6) =
        2 * Real.pi * ((k - i : Fin 6) : ℕ) / 6 + m * (2 * Real.pi) := by
      by_cases hik : (i : ℕ) ≤ (k : ℕ)
      · exact ⟨0, by rw [Fin.coe_sub_iff_le.mpr hik, Nat.cast_sub hik]; push_cast; ring⟩
      · have hlt : (k : ℕ) < (i : ℕ) := Nat.lt_of_not_le hik
        have hv : ((k - i : Fin 6) : ℕ) = 6 + (k : ℕ) - (i : ℕ) := by simp [Fin.val_sub]; omega
        exact ⟨-1, by rw [hv, Nat.cast_sub (by omega), Nat.cast_add]; push_cast; ring⟩
    obtain ⟨m, hm⟩ := hmod
    rw [hm, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  rw [← dist_rotateOrigin (-(2 * Real.pi * (i : ℕ) / 6)), hrot i, sub_self, hrot j]
  rcases unitHexVertex_vals with ⟨h0, h1, h2, h3, h4, h5⟩
  rcases hexDist_vals with ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hm0 : dist (Polygon.regular 6 0 1 0 0) (Polygon.regular 6 0 1 0 0) = hexDist 0 := by
    simp [hd0]
  have hm1 : dist (Polygon.regular 6 0 1 0 0) (Polygon.regular 6 0 1 0 1) = hexDist 1 := by
    refine (sq_eq_sq₀ dist_nonneg (by rw [hd1]; positivity)).mp ?_
    rw [h0, h1, hd1, dist_pt_sq]; norm_num [div_pow, hsq3]
  have hm2 : dist (Polygon.regular 6 0 1 0 0) (Polygon.regular 6 0 1 0 2) = hexDist 2 := by
    refine (sq_eq_sq₀ dist_nonneg (by rw [hd2]; positivity)).mp ?_
    rw [h0, h2, hd2, dist_pt_sq, hsq3]; norm_num [div_pow]
  have hm3 : dist (Polygon.regular 6 0 1 0 0) (Polygon.regular 6 0 1 0 3) = hexDist 3 := by
    refine (sq_eq_sq₀ dist_nonneg (by rw [hd3]; positivity)).mp ?_
    rw [h0, h3, hd3, dist_pt_sq]; norm_num
  have hm4 : dist (Polygon.regular 6 0 1 0 0) (Polygon.regular 6 0 1 0 4) = hexDist 4 := by
    refine (sq_eq_sq₀ dist_nonneg (by rw [hd4]; positivity)).mp ?_
    rw [h0, h4, hd4, dist_pt_sq, hsq3]; norm_num [div_pow]
  have hm5 : dist (Polygon.regular 6 0 1 0 0) (Polygon.regular 6 0 1 0 5) = hexDist 5 := by
    refine (sq_eq_sq₀ dist_nonneg (by rw [hd5]; positivity)).mp ?_
    rw [h0, h5, hd5, dist_pt_sq]; norm_num [div_pow, hsq3]
  have hdist_m : ∀ m : Fin 6, dist (Polygon.regular 6 0 1 0 0) (Polygon.regular 6 0 1 0 m) =
      hexDist m := fun m ↦ by
    fin_cases m
    · exact hm0
    · exact hm1
    · exact hm2
    · exact hm3
    · exact hm4
    · exact hm5
  exact hdist_m (j - i)

private def hexDistIdx : Fin 6 → Fin 4
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 2
  | 5 => 1

private noncomputable def hexDistVal : Fin 4 → ℝ := ![0, 1, Real.sqrt 3, 2]

private lemma hexDist_eq_val (m : Fin 6) : hexDist m = hexDistVal (hexDistIdx m) := by
  rcases hexDist_vals with ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩
  fin_cases m <;> dsimp only [Fin.isValue] <;>
    simp [hexDistIdx, hexDistVal, hd0, hd1, hd2, hd3, hd4, hd5]

private lemma hexDist_triple_cases (a b : Fin 6) (ha : a ≠ 0) (hb : b ≠ 0) (hc : -(a + b) ≠ 0) :
    ({hexDist a, hexDist b, hexDist (-(a + b))} : Multiset ℝ) = {1, 1, Real.sqrt 3} ∨
    ({hexDist a, hexDist b, hexDist (-(a + b))} : Multiset ℝ) = {1, Real.sqrt 3, 2} ∨
    ({hexDist a, hexDist b, hexDist (-(a + b))} : Multiset ℝ) =
      {Real.sqrt 3, Real.sqrt 3, Real.sqrt 3} := by
  have hmap : ({hexDist a, hexDist b, hexDist (-(a + b))} : Multiset ℝ) =
      ({hexDistIdx a, hexDistIdx b, hexDistIdx (-(a + b))} :
        Multiset (Fin 4)).map hexDistVal := by
    simp [Multiset.insert_eq_cons, hexDist_eq_val]
  have hfin : ∀ a b : Fin 6, a ≠ 0 → b ≠ 0 → -(a + b) ≠ 0 →
      ({hexDistIdx a, hexDistIdx b, hexDistIdx (-(a + b))} : Multiset (Fin 4)) = {1, 1, 2} ∨
      ({hexDistIdx a, hexDistIdx b, hexDistIdx (-(a + b))} : Multiset (Fin 4)) = {1, 2, 3} ∨
      ({hexDistIdx a, hexDistIdx b, hexDistIdx (-(a + b))} : Multiset (Fin 4)) = {2, 2, 2} := by
    decide
  rcases hfin a b ha hb hc with h | h | h
  · left; rw [hmap, h]; simp [Multiset.insert_eq_cons, hexDistVal]
  · right; left; rw [hmap, h]; simp [Multiset.insert_eq_cons, hexDistVal]
  · right; right; rw [hmap, h]; simp [Multiset.insert_eq_cons, hexDistVal]

/-- The vertex set of `Polygon.regular 6 c r θ₀` (`0 < r`) spans `3` congruence classes of
triangles (`distinctTriangleCount = 3`). -/
theorem distinctTriangleCount_regular_six (c : Plane) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    (Polygon.regular 6 c r θ₀).vertexSet.distinctTriangleCount = 3 := by
  let f : Plane → Plane := fun x ↦ c + r • rotateOrigin θ₀ x
  have himg : f '' (Polygon.regular 6 0 1 0).vertexSet =
      (Polygon.regular 6 c r θ₀).vertexSet := by
    rw [← Polygon.vertexSet_map f, regular_map_affineSim (0 : Plane) 1 0 c r θ₀]
    simp [rotateOrigin_zero, mul_one, zero_add, add_zero]
  have hcount_eq : (Polygon.regular 6 c r θ₀).vertexSet.distinctTriangleCount =
      (Polygon.regular 6 0 1 0).vertexSet.distinctTriangleCount := by
    have hcmp : f '' (Polygon.regular 6 0 1 0).vertexSet =
        (· + c) '' ((r • ·) '' (rotateOrigin θ₀ '' (Polygon.regular 6 0 1 0).vertexSet)) := by
      ext y; simp only [f, Set.mem_image]
      refine ⟨fun ⟨x, hx, hy⟩ ↦ ⟨r • rotateOrigin θ₀ x, ⟨rotateOrigin θ₀ x, ⟨x, hx, rfl⟩, rfl⟩,
        by rw [← hy, add_comm]⟩,
        fun ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, hy⟩ ↦ ⟨x, hx, by rw [← hy, add_comm]⟩⟩
    rw [← himg, hcmp, Set.distinctTriangleCount_image_add,
      Set.distinctTriangleCount_image_smul hr.ne',
      (isometry_rotateOrigin θ₀).distinctTriangleCount_image]
  rw [hcount_eq]
  set P := (Polygon.regular 6 (0 : Plane) 1 0).vertexSet
  have hinj :=
    (Polygon.isStrictlyPosConvex_regular (n := 6) (by decide) 0 zero_lt_one 0).injective
  have hv : ∀ k : Fin 6, Polygon.regular 6 0 1 0 k ∈ P := fun k ↦ ⟨k, rfl⟩
  let T₁ := Set.PointTriple.ofTriple (hv 0) (hv 1) (hv 2) (hinj.ne (by decide))
    (hinj.ne (by decide)) (hinj.ne (by decide))
  let T₂ := Set.PointTriple.ofTriple (hv 0) (hv 1) (hv 3) (hinj.ne (by decide))
    (hinj.ne (by decide)) (hinj.ne (by decide))
  let T₃ := Set.PointTriple.ofTriple (hv 0) (hv 2) (hv 4) (hinj.ne (by decide))
    (hinj.ne (by decide)) (hinj.ne (by decide))
  have hne_of_sq : ∀ {a b u v : Fin 6} (hab : a ≠ b) (hb0 : b ≠ 0) (ha0 : a ≠ 0)
      (huv : u ≠ v) (hv0 : v ≠ 0) (hu0 : u ≠ 0),
      (hexDist a ^ 2 + hexDist (b - a) ^ 2 + hexDist (-b) ^ 2 ≠
        hexDist u ^ 2 + hexDist (v - u) ^ 2 + hexDist (-v) ^ 2) →
      ¬ (Set.PointTriple.ofTriple (hv 0) (hv a) (hv b) (hinj.ne ha0.symm) (hinj.ne hab)
          (hinj.ne hb0)).1.AreCongruent
        (Set.PointTriple.ofTriple (hv 0) (hv u) (hv v) (hinj.ne hu0.symm) (hinj.ne huv)
          (hinj.ne hv0)).1 := by
    intro a b u v hab hb0 ha0 huv hv0 hu0 hne hc
    rw [Set.PointTriple.val_ofTriple, Set.PointTriple.val_ofTriple,
      Set.areCongruent_triple_iff_multiset_dist] at hc
    have hs := congrArg (fun m : Multiset ℝ ↦ (m.map (· ^ 2)).sum) hc
    simp only [dist_regular_six_eq, sub_zero, zero_sub, Multiset.insert_eq_cons,
      Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton] at hs
    exact hne (by linarith)
  have h12 : ¬ T₁.1.AreCongruent T₂.1 := hne_of_sq (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by
      rw [show -(2 : Fin 6) = 4 by decide, show -(3 : Fin 6) = 3 by decide]
      simp [hexDist]; norm_num)
  have h13 : ¬ T₁.1.AreCongruent T₃.1 := hne_of_sq (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by
      rw [show -(2 : Fin 6) = 4 by decide, show -(4 : Fin 6) = 2 by decide]
      simp [hexDist]; norm_num)
  have h23 : ¬ T₂.1.AreCongruent T₃.1 := hne_of_sq (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by
      rw [show -(3 : Fin 6) = 3 by decide, show -(4 : Fin 6) = 2 by decide]
      simp [hexDist]; norm_num)
  have hle : (3 : ℕ∞) ≤ P.distinctTriangleCount := by
    refine Set.le_distinctTriangleCount_of_pairwise_not_areCongruent ![T₁, T₂, T₃]
      fun i j hij hc ↦ ?_
    fin_cases i <;> fin_cases j <;> first
      | exact hij rfl | exact h12 hc | exact h13 hc | exact h23 hc
      | exact h12 hc.symm | exact h13 hc.symm | exact h23 hc.symm
  have hge : P.distinctTriangleCount ≤ 3 := by
    have hsurj : Function.Surjective (fun i : Fin 3 ↦
        Quotient.mk'' (s₁ := Set.distinctTriangleSetoid P) (![T₁, T₂, T₃] i)) := by
      rintro ⟨T⟩
      obtain ⟨x, y, z, hxy, hxz, hyz, hxyz⟩ := Finset.card_eq_three.mp
        (by rw [← Set.ncard_eq_toFinset_card T.1 T.finite, T.2.2])
      have hT_eq : T.1 = {x, y, z} := by rw [← T.finite.coe_toFinset, hxyz]; simp
      have hxP : x ∈ P := T.2.1 (by rw [hT_eq]; simp)
      have hyP : y ∈ P := T.2.1 (by rw [hT_eq]; simp)
      have hzP : z ∈ P := T.2.1 (by rw [hT_eq]; simp)
      obtain ⟨i, hi⟩ := (Polygon.mem_vertexSet_iff).mp hxP
      obtain ⟨j, hj⟩ := (Polygon.mem_vertexSet_iff).mp hyP
      obtain ⟨k, hk⟩ := (Polygon.mem_vertexSet_iff).mp hzP
      subst hi; subst hj; subst hk
      have hc_eq : i - k = -((j - i) + (k - j)) := by abel
      have hcases := hexDist_triple_cases (j - i) (k - j)
        (sub_ne_zero.mpr (fun h ↦ hxy (congrArg _ h.symm)))
        (sub_ne_zero.mpr (fun h ↦ hyz (congrArg _ h.symm)))
        (by rw [← hc_eq]; exact sub_ne_zero.mpr (fun h ↦ hxz (congrArg _ h)))
      rw [← hc_eq, ← dist_regular_six_eq i j, ← dist_regular_six_eq j k,
        ← dist_regular_six_eq k i] at hcases
      rcases hexDist_vals with ⟨_, hd1, hd2, hd3, hd4, _⟩
      have hT1_m : ({dist (Polygon.regular 6 0 1 0 0) (Polygon.regular 6 0 1 0 1),
          dist (Polygon.regular 6 0 1 0 1) (Polygon.regular 6 0 1 0 2),
          dist (Polygon.regular 6 0 1 0 2) (Polygon.regular 6 0 1 0 0)} : Multiset ℝ) =
            {1, 1, Real.sqrt 3} := by
        simp only [dist_regular_six_eq]
        rw [show (1 : Fin 6) - 0 = 1 by decide, show (2 : Fin 6) - 1 = 1 by decide,
          show (0 : Fin 6) - 2 = 4 by decide, hd1, hd4]
      have hT2_m : ({dist (Polygon.regular 6 0 1 0 0) (Polygon.regular 6 0 1 0 1),
          dist (Polygon.regular 6 0 1 0 1) (Polygon.regular 6 0 1 0 3),
          dist (Polygon.regular 6 0 1 0 3) (Polygon.regular 6 0 1 0 0)} : Multiset ℝ) =
            {1, Real.sqrt 3, 2} := by
        simp only [dist_regular_six_eq]
        rw [show (1 : Fin 6) - 0 = 1 by decide, show (3 : Fin 6) - 1 = 2 by decide,
          show (0 : Fin 6) - 3 = 3 by decide, hd1, hd2, hd3]
      have hT3_m : ({dist (Polygon.regular 6 0 1 0 0) (Polygon.regular 6 0 1 0 2),
          dist (Polygon.regular 6 0 1 0 2) (Polygon.regular 6 0 1 0 4),
          dist (Polygon.regular 6 0 1 0 4) (Polygon.regular 6 0 1 0 0)} : Multiset ℝ) =
            {Real.sqrt 3, Real.sqrt 3, Real.sqrt 3} := by
        simp only [dist_regular_six_eq]
        rw [show (2 : Fin 6) - 0 = 2 by decide, show (4 : Fin 6) - 2 = 2 by decide,
          show (0 : Fin 6) - 4 = 2 by decide, hd2]
      rcases hcases with hm | hm | hm
      · refine ⟨0, Quotient.sound ?_⟩
        exact (Set.distinctTriangleSetoid_rel T₁ T).mpr (by
          rw [Set.PointTriple.val_ofTriple, hT_eq,
            Set.areCongruent_triple_iff_multiset_dist, hm, hT1_m])
      · refine ⟨1, Quotient.sound ?_⟩
        exact (Set.distinctTriangleSetoid_rel T₂ T).mpr (by
          rw [Set.PointTriple.val_ofTriple, hT_eq,
            Set.areCongruent_triple_iff_multiset_dist, hm, hT2_m])
      · refine ⟨2, Quotient.sound ?_⟩
        exact (Set.distinctTriangleSetoid_rel T₃ T).mpr (by
          rw [Set.PointTriple.val_ofTriple, hT_eq,
            Set.areCongruent_triple_iff_multiset_dist, hm, hT3_m])
    have := (Polygon.finite_vertexSet
      (Polygon.regular 6 (0 : Plane) 1 0)).finite_quotient_distinctTriangleSetoid
    rw [Set.distinctTriangleCount_def, ENat.card_eq_coe_natCard]
    exact Nat.cast_le.mpr (by simpa using Nat.card_le_card_of_surjective _ hsurj)
  exact le_antisymm hge hle

/-- Natural-number form of `distinctTriangleCount_regular_six`. -/
theorem distinctTriangleNatCard_regular_six (c : Plane) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    (Polygon.regular 6 c r θ₀).vertexSet.distinctTriangleNatCard = 3 := by
  simpa using congrArg ENat.toNat (distinctTriangleCount_regular_six c hr θ₀)

/-- Any non-degenerate regular hexagon vertex set spans `3` congruence classes of triangles. -/
theorem distinctTriangleCount_regular_six_of_isRegularPolygonVertexSet {P : Set Plane}
    (hP : EuclideanGeometry.IsRegularPolygonVertexSet 6 P) : P.distinctTriangleCount = 3 := by
  obtain ⟨c, r, θ₀, hr, rfl⟩ :=
    (EuclideanGeometry.isRegularPolygonVertexSet_iff_exists_regular (by decide : 3 ≤ 6)).mp hP
  exact distinctTriangleCount_regular_six c hr θ₀

/-- Natural-number form of `distinctTriangleCount_regular_six_of_isRegularPolygonVertexSet`. -/
theorem distinctTriangleNatCard_regular_six_of_isRegularPolygonVertexSet {P : Set Plane}
    (hP : EuclideanGeometry.IsRegularPolygonVertexSet 6 P) : P.distinctTriangleNatCard = 3 := by
  simpa using congrArg ENat.toNat
    (distinctTriangleCount_regular_six_of_isRegularPolygonVertexSet hP)

/-! ### Section 4: Hexagon Regularizer (`lem.hexagon-regularizer`) -/

private lemma hexagon_regularizer_rect_coords {C D E F : Plane}
    (hinj : Function.Injective ![pt (-1) 0, C, E, pt 1 0, D, F])
    (hwpos : (⟨![pt (-1) 0, C, E, pt 1 0, D, F]⟩ : Polygon Plane 6).IsWeaklyPosConvex
      EuclideanGeometry.stdPlaneOrientation)
    (hD : ({pt (-1) 0, pt 1 0, C} : Set Plane).AreCongruent {pt (-1) 0, pt 1 0, D})
    (hE : ({pt (-1) 0, pt 1 0, C} : Set Plane).AreCongruent {pt (-1) 0, pt 1 0, E})
    (hF : ({pt (-1) 0, pt 1 0, C} : Set Plane).AreCongruent {pt (-1) 0, pt 1 0, F}) :
    let u := -C 0; let v := -C 1
    0 < u ∧ 0 < v ∧ C = pt (-u) (-v) ∧ E = pt u (-v) ∧ D = pt u v ∧ F = pt (-u) v := by
  set A := pt (-1) 0; set B := pt 1 0
  have hAB : A ≠ B := hinj.ne (by decide : (0 : Fin 6) ≠ 3)
  have hCD : C ≠ D := hinj.ne (by decide : (1 : Fin 6) ≠ 4)
  have hCE : C ≠ E := hinj.ne (by decide : (1 : Fin 6) ≠ 2)
  have hCF : C ≠ F := hinj.ne (by decide : (1 : Fin 6) ≠ 5)
  have hDE : D ≠ E := hinj.ne (by decide : (4 : Fin 6) ≠ 2)
  have hDF : D ≠ F := hinj.ne (by decide : (4 : Fin 6) ≠ 5)
  have hEF : E ≠ F := hinj.ne (by decide : (2 : Fin 6) ≠ 5)
  have hcoord : ∀ {Z : Plane}, C ≠ Z → ({A, B, C} : Set Plane).AreCongruent {A, B, Z} →
      Z = pt (C 0) (-C 1) ∨ Z = pt (-C 0) (-C 1) ∨ Z = pt (-C 0) (C 1) := by
    intro Z hCZ hZ
    rcases (case_splitter hAB hCZ hZ).2 with h | h | h
    · left; rw [← pt_eta C] at h; simpa [A, B] using h
    · right; left; rw [← pt_eta C] at h; simpa [A, B] using h
    · right; right; rw [← pt_eta C] at h; simpa [A, B] using h
  have hDc := hcoord hCD hD; have hEc := hcoord hCE hE; have hFc := hcoord hCF hF
  have hx₀ : C 0 ≠ 0 := fun hx0 ↦ by
    let S : Finset Plane := {pt (C 0) (-C 1), pt (-C 0) (C 1)}
    have hmemS : ∀ {Z : Plane},
        (Z = pt (C 0) (-C 1) ∨ Z = pt (-C 0) (-C 1) ∨ Z = pt (-C 0) (C 1)) → Z ∈ S := by
      rintro Z (rfl | rfl | rfl) <;> simp [S, hx0]
    have hcard : ({D, E, F} : Finset Plane).card ≤ S.card := Finset.card_le_card fun Z hZ ↦ by
      rcases (by simpa using hZ : Z = D ∨ Z = E ∨ Z = F) with rfl | rfl | rfl
      exacts [hmemS hDc, hmemS hEc, hmemS hFc]
    rw [Finset.card_insert_of_notMem (by simp [hDE, hDF]), Finset.card_pair hEF] at hcard
    exact absurd (hcard.trans Finset.card_le_two) (by decide)
  have hy₀ : C 1 ≠ 0 := fun hy0 ↦ by
    have h2 : ∀ {Z : Plane}, C ≠ Z →
        (Z = pt (C 0) (-C 1) ∨ Z = pt (-C 0) (-C 1) ∨ Z = pt (-C 0) (C 1)) →
        Z = pt (-C 0) 0 := by
      rintro Z hCZ (rfl | rfl | rfl)
      · exact absurd (plane_ext (by simp) (by simp [hy0]) : C = pt (C 0) (-C 1)) hCZ
      · rw [hy0, neg_zero]
      · rw [hy0]
    exact hDE ((h2 hCD hDc).trans (h2 hCE hEc).symm)
  have harea : ∀ i k : Fin 6, 0 ≤ EuclideanGeometry.stdPlaneOrientation.areaForm
      (![A, C, E, B, D, F] (finRotate 6 i) - ![A, C, E, B, D, F] i)
      (![A, C, E, B, D, F] k - ![A, C, E, B, D, F] i) := fun i k ↦ by
    simpa [Polygon.edgeVec_def, vsub_eq_sub] using hwpos.vertex_mem_closedEdgeHalfPlane i k
  have hw03 : 0 ≤ EuclideanGeometry.stdPlaneOrientation.areaForm (C - A) (B - A) := by
    simpa using harea 0 3
  have hw20 : 0 ≤ EuclideanGeometry.stdPlaneOrientation.areaForm (B - E) (A - E) := by
    simpa using harea 2 0
  have hw30 : 0 ≤ EuclideanGeometry.stdPlaneOrientation.areaForm (D - B) (A - B) := by
    simpa using harea 3 0
  have hw53 : 0 ≤ EuclideanGeometry.stdPlaneOrientation.areaForm (A - F) (B - F) := by
    simpa using harea 5 3
  rw [← pt_eta C] at hw03; rw [← pt_eta E] at hw20
  rw [← pt_eta D] at hw30; rw [← pt_eta F] at hw53
  simp only [A, B, pt_sub, areaForm_pt] at hw03 hw20 hw30 hw53
  have hC1_neg : C 1 < 0 := lt_of_le_of_ne (by linarith) hy₀
  have hE_neg : E = pt (-C 0) (C 1) := by
    rcases hEc with h | h | h
    · have hE1 : E 1 = -C 1 := by rw [h]; simp
      linarith
    · have hE1 : E 1 = -C 1 := by rw [h]; simp
      linarith
    · exact h
  have hD1_pos : 0 < D 1 := by
    rcases hDc with h | h | h
    · exact lt_of_le_of_ne (by linarith) (by rw [h]; simp [hy₀])
    · exact lt_of_le_of_ne (by linarith) (by rw [h]; simp [hy₀])
    · have hD1 : D 1 = C 1 := by rw [h]; simp
      linarith
  have hF1_pos : 0 < F 1 := by
    rcases hFc with h | h | h
    · exact lt_of_le_of_ne (by linarith) (by rw [h]; simp [hy₀])
    · exact lt_of_le_of_ne (by linarith) (by rw [h]; simp [hy₀])
    · have hF1 : F 1 = C 1 := by rw [h]; simp
      linarith
  have hw14 : 0 ≤ EuclideanGeometry.stdPlaneOrientation.areaForm (E - C) (D - C) := by
    simpa using harea 1 4
  rw [← pt_eta C, hE_neg, ← pt_eta D] at hw14
  simp only [pt_sub, areaForm_pt] at hw14
  have hC0_neg : C 0 < 0 := lt_of_le_of_ne (by nlinarith) hx₀
  have hDp : D = pt (C 0) (-C 1) ∨ D = pt (-C 0) (-C 1) := hDc.imp_right fun h ↦
    h.elim id fun h' ↦ absurd (by rw [h']; simp [hC1_neg] : D 1 < 0) (not_lt_of_gt hD1_pos)
  have hFp : F = pt (C 0) (-C 1) ∨ F = pt (-C 0) (-C 1) := hFc.imp_right fun h ↦
    h.elim id fun h' ↦ absurd (by rw [h']; simp [hC1_neg] : F 1 < 0) (not_lt_of_gt hF1_pos)
  have hw41 : 0 ≤ EuclideanGeometry.stdPlaneOrientation.areaForm (F - D) (C - D) := by
    simpa using harea 4 1
  have hDF_eq : D = pt (-C 0) (-C 1) ∧ F = pt (C 0) (-C 1) := by
    rcases hDp with hDr | hDr <;> rcases hFp with hFr | hFr
    · exact absurd (hDr.trans hFr.symm) hDF
    · rw [hDr, hFr, ← pt_eta C] at hw41
      simp only [pt_sub, areaForm_pt, pt_apply_zero, pt_apply_one] at hw41
      exfalso; nlinarith
    · exact ⟨hDr, hFr⟩
    · exact absurd (hDr.trans hFr.symm) hDF
  exact ⟨neg_pos.mpr hC0_neg, neg_pos.mpr hC1_neg, by simp [pt_eta],
    by rw [hE_neg, neg_neg], hDF_eq.1, by rw [hDF_eq.2, neg_neg]⟩

private lemma hexagon_regularizer_solve_uv {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hAE_sq : (u + 1) ^ 2 + v ^ 2 ≤ 4)
    (hcount : ({pt (-1) 0, pt (-u) (-v), pt u (-v), pt 1 0, pt u v, pt (-u) v} :
      Set Plane).distinctTriangleCount ≤ 3) : u = 1 / 2 ∧ v = Real.sqrt 3 / 2 := by
  set A := pt (-1) 0; set B := pt 1 0
  set C := pt (-u) (-v); set E := pt u (-v); set D := pt u v; set F := pt (-u) v
  set P : Set Plane := {A, C, E, B, D, F}
  have hu1 : u < 1 := by nlinarith [sq_nonneg v]
  have hAB : A ≠ B := fun h ↦ by rw [pt_ext_iff] at h; norm_num at h
  have hBC : B ≠ C := fun h ↦ by rw [pt_ext_iff] at h; linarith
  have hCE : C ≠ E := fun h ↦ by rw [pt_ext_iff] at h; linarith
  have hBE : B ≠ E := fun h ↦ by rw [pt_ext_iff] at h; linarith
  have hAD : A ≠ D := fun h ↦ by rw [pt_ext_iff] at h; linarith
  have hDE : D ≠ E := fun h ↦ by rw [pt_ext_iff] at h; linarith
  have hAE : A ≠ E := fun h ↦ by rw [pt_ext_iff] at h; linarith
  have hBD : B ≠ D := fun h ↦ by rw [pt_ext_iff] at h; linarith
  let T_ADE := Set.PointTriple.ofTriple (by simp [P] : A ∈ P) (by simp [P] : D ∈ P)
    (by simp [P] : E ∈ P) hAD hDE hAE.symm
  let T_BCE := Set.PointTriple.ofTriple (by simp [P] : B ∈ P) (by simp [P] : C ∈ P)
    (by simp [P] : E ∈ P) hBC hCE hBE.symm
  let T_ABD := Set.PointTriple.ofTriple (by simp [P] : A ∈ P) (by simp [P] : B ∈ P)
    (by simp [P] : D ∈ P) hAB hBD hAD.symm
  let T_BDE := Set.PointTriple.ofTriple (by simp [P] : B ∈ P) (by simp [P] : D ∈ P)
    (by simp [P] : E ∈ P) hBD hDE hBE.symm
  have h_ADE_ABD : ¬ T_ADE.1.AreCongruent T_ABD.1 := fun hc ↦ by
    have harea := EuclideanGeometry.abs_stdPlaneOrientation_areaForm_sub_eq_of_areCongruent_triple
      (by simpa [T_ADE, T_ABD] using hc)
    simp only [A, B, D, E, pt_sub, areaForm_pt] at harea
    rw [abs_of_neg (by nlinarith), abs_of_pos (by linarith)] at harea; nlinarith
  have h_ADE_BCE : ¬ T_ADE.1.AreCongruent T_BCE.1 := fun hc ↦ by
    have harea := EuclideanGeometry.abs_stdPlaneOrientation_areaForm_sub_eq_of_areCongruent_triple
      (by simpa [T_ADE, T_BCE] using hc)
    simp only [A, B, C, D, E, pt_sub, areaForm_pt] at harea
    rw [abs_of_neg (by nlinarith), abs_of_pos (by nlinarith)] at harea; nlinarith
  have h_ABD_BCE : ¬ T_ABD.1.AreCongruent T_BCE.1 := fun hc ↦ by
    rw [Set.PointTriple.val_ofTriple, Set.PointTriple.val_ofTriple,
      Set.areCongruent_triple_iff_multiset_dist] at hc
    have hs := congrArg (fun m : Multiset ℝ ↦ (m.map (· ^ 2)).sum) hc
    simp only [A, B, C, D, E, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton, dist_pt_sq] at hs
    nlinarith
  have h_BDE_ADE : ¬ T_BDE.1.AreCongruent T_ADE.1 := fun hc ↦ by
    have harea := EuclideanGeometry.abs_stdPlaneOrientation_areaForm_sub_eq_of_areCongruent_triple
      (by simpa [T_BDE, T_ADE] using hc)
    simp only [A, B, D, E, pt_sub, areaForm_pt] at harea
    rw [abs_of_pos (by nlinarith), abs_of_neg (by nlinarith)] at harea; nlinarith
  have hBE_eq : dist E B = dist B D := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg]; simp only [B, D, E, dist_pt_sq]; ring
  have h_BDE_ABD : ¬ T_BDE.1.AreCongruent T_ABD.1 := fun hc ↦ by
    rw [Set.PointTriple.val_ofTriple, Set.PointTriple.val_ofTriple,
      Set.areCongruent_triple_iff_multiset_dist, hBE_eq] at hc
    have hc' : ({dist D E, dist B D} : Multiset ℝ) = {dist A B, dist D A} := by
      have h1 : (dist B D ::ₘ {dist D E, dist B D} : Multiset ℝ) =
          dist B D ::ₘ {dist A B, dist D A} := by
        have h2 : (dist A B ::ₘ dist B D ::ₘ {dist D A} : Multiset ℝ) =
            dist B D ::ₘ {dist A B, dist D A} := by
          simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
        simpa only [Multiset.insert_eq_cons] using hc.trans h2
      exact (Multiset.cons_inj_right (dist B D)).mp h1
    have hmem : dist B D = dist A B ∨ dist B D = dist D A := by
      simpa using (by rw [← hc']; simp : dist B D ∈ ({dist A B, dist D A} : Multiset ℝ))
    rcases hmem with h | h <;>
    · have hsq := congrArg (· ^ 2) h; simp [A, B, D, dist_pt_sq] at hsq; nlinarith
  have h_BDE_BCE : T_BDE.1.AreCongruent T_BCE.1 := by
    by_contra hne
    have h4 := Set.four_le_distinctTriangleCount_of_pairwise_not_areCongruent
      T_ADE T_BCE T_ABD T_BDE h_ADE_BCE h_ADE_ABD
      (fun hc ↦ h_BDE_ADE hc.symm) (fun hc ↦ h_ABD_BCE hc.symm)
      (fun hc ↦ hne hc.symm) (fun hc ↦ h_BDE_ABD hc.symm)
    exact absurd (h4.trans hcount) (by norm_num)
  rw [Set.PointTriple.val_ofTriple, Set.PointTriple.val_ofTriple,
    Set.areCongruent_triple_iff_multiset_dist, hBE_eq] at h_BDE_BCE
  have h_pair : ({dist D E, dist B D} : Multiset ℝ) = {dist B C, dist C E} := by
    have h1 : (dist B D ::ₘ {dist D E, dist B D} : Multiset ℝ) =
        dist B D ::ₘ {dist B C, dist C E} := by
      have h2 : (dist B C ::ₘ dist C E ::ₘ {dist B D} : Multiset ℝ) =
          dist B D ::ₘ {dist B C, dist C E} := by
        simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
      simpa only [Multiset.insert_eq_cons] using h_BDE_BCE.trans h2
    exact (Multiset.cons_inj_right (dist B D)).mp h1
  have hBD_ne_BC : dist B D ≠ dist B C := fun heq ↦ by
    have hsq := congrArg (· ^ 2) heq; simp [B, D, C, dist_pt_sq] at hsq; nlinarith
  have hBD_CE : dist B D = dist C E :=
    (by simpa using (by rw [← h_pair]; simp : dist B D ∈ ({dist B C, dist C E} : Multiset ℝ)) :
      dist B D = dist B C ∨ dist B D = dist C E).resolve_left hBD_ne_BC
  have hDE_BC : dist D E = dist B C := by
    have h1 : (dist B D ::ₘ {dist D E} : Multiset ℝ) = dist B D ::ₘ {dist B C} := by
      have h2 : ({dist D E, dist B D} : Multiset ℝ) = dist B D ::ₘ {dist D E} := by
        simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
      have h3 : ({dist B C, dist C E} : Multiset ℝ) = dist B D ::ₘ {dist B C} := by
        rw [hBD_CE]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
      exact h2.symm.trans (h_pair.trans h3)
    exact Multiset.singleton_inj.mp ((Multiset.cons_inj_right (dist B D)).mp h1)
  have hsq1 : (1 - u) ^ 2 + v ^ 2 = 4 * u ^ 2 := by
    have hsq := congrArg (· ^ 2) hBD_CE; simp only [B, C, D, E, dist_pt_sq] at hsq; linarith
  have hsq2 : 3 * v ^ 2 = (u + 1) ^ 2 := by
    have hsq := congrArg (· ^ 2) hDE_BC; simp only [B, C, D, E, dist_pt_sq] at hsq; linarith
  have hu_eq : u = 1 / 2 := by
    have hfac : 4 * (2 * u - 1) * (u + 1) = 0 := by linarith
    exact (mul_eq_zero.mp hfac).elim (fun h ↦ by linarith) (fun h ↦ by linarith)
  have hv_eq : v = Real.sqrt 3 / 2 := by
    refine (sq_eq_sq₀ hv.le (by positivity)).mp ?_
    have hv_sq : v ^ 2 = 3 / 4 := by rw [hu_eq] at hsq2; linarith
    rw [hv_sq, div_pow, Real.sq_sqrt (by positivity)]; norm_num
  exact ⟨hu_eq, hv_eq⟩

private lemma hexagon_regularizer_normalized {C D E F : Plane}
    (hinj : Function.Injective ![pt (-1) 0, C, E, pt 1 0, D, F])
    (hwpos : (⟨![pt (-1) 0, C, E, pt 1 0, D, F]⟩ : Polygon Plane 6).IsWeaklyPosConvex
      EuclideanGeometry.stdPlaneOrientation)
    (hcount : ({pt (-1) 0, C, E, pt 1 0, D, F} : Set Plane).distinctTriangleCount ≤ 3)
    (hdiam : IsDiameter ({pt (-1) 0, C, E, pt 1 0, D, F} : Set Plane) (pt (-1) 0) (pt 1 0))
    (hD : ({pt (-1) 0, pt 1 0, C} : Set Plane).AreCongruent {pt (-1) 0, pt 1 0, D})
    (hE : ({pt (-1) 0, pt 1 0, C} : Set Plane).AreCongruent {pt (-1) 0, pt 1 0, E})
    (hF : ({pt (-1) 0, pt 1 0, C} : Set Plane).AreCongruent {pt (-1) 0, pt 1 0, F}) :
    (⟨![pt (-1) 0, C, E, pt 1 0, D, F]⟩ : Polygon Plane 6) = Polygon.regular 6 0 1 Real.pi := by
  obtain ⟨hu, hv, hC, hE_pt, hD_pt, hF_pt⟩ :=
    hexagon_regularizer_rect_coords hinj hwpos hD hE hF
  set u := -C 0; set v := -C 1
  have hAE_sq : (u + 1) ^ 2 + v ^ 2 ≤ 4 := by
    have hAB_dist : dist (pt (-1) 0) (pt 1 0) = 2 := by
      rw [← sq_eq_sq₀ dist_nonneg (by positivity)]; simp [dist_pt_sq]; norm_num
    have hle := pow_le_pow_left₀ dist_nonneg
      ((isDiameter_iff.mp hdiam).2.2 (pt (-1) 0) (by simp) E (by simp)) 2
    rw [hAB_dist, hE_pt] at hle; simp only [dist_pt_sq] at hle; linarith
  have hcount' : ({pt (-1) 0, pt (-u) (-v), pt u (-v), pt 1 0, pt u v, pt (-u) v} :
      Set Plane).distinctTriangleCount ≤ 3 := by
    simpa [← hC, ← hE_pt, ← hD_pt, ← hF_pt] using hcount
  obtain ⟨hu_eq, hv_eq⟩ := hexagon_regularizer_solve_uv hu hv hAE_sq hcount'
  have hneg : ∀ k : Fin 6, Polygon.regular 6 0 1 Real.pi k = -Polygon.regular 6 0 1 0 k :=
    fun k ↦ by
      ext i; fin_cases i <;>
        simp [Polygon.regular_apply, add_comm Real.pi, Real.cos_add_pi, Real.sin_add_pi]
  rcases unitHexVertex_vals with ⟨h0, h1, h2, h3, h4, h5⟩
  have hverts : ∀ k : Fin 6, ![pt (-1) 0, C, E, pt 1 0, D, F] k =
      Polygon.regular 6 0 1 Real.pi k := by
    intro k
    rw [hneg k]
    fin_cases k
    · change pt (-1) 0 = -Polygon.regular 6 0 1 0 0; rw [h0]; simp
    · change C = -Polygon.regular 6 0 1 0 1
      rw [h1, hC, hu_eq, hv_eq]; ext j; fin_cases j <;> simp
    · change E = -Polygon.regular 6 0 1 0 2
      rw [h2, hE_pt, hu_eq, hv_eq]; ext j; fin_cases j <;> simp; ring
    · change pt 1 0 = -Polygon.regular 6 0 1 0 3; rw [h3]; simp
    · change D = -Polygon.regular 6 0 1 0 4
      rw [h4, hD_pt, hu_eq, hv_eq]; ext j; fin_cases j <;> simp <;> ring
    · change F = -Polygon.regular 6 0 1 0 5
      rw [h5, hF_pt, hu_eq, hv_eq]; ext j; fin_cases j <;> simp; ring
  exact Polygon.ext hverts

/-- **Hexagon regularizer (`lem.hexagon-regularizer`)**: if `⟨![A, C, E, B, D, F]⟩` is a weakly
convex hexagon spanning at most `3` distinct triangles with diameter `AB` and
`{A, B, C} ≅ {A, B, D} ≅ {A, B, E} ≅ {A, B, F}`, then `⟨![A, C, E, B, D, F]⟩` is a regular
hexagon and `{A, C, E, B, D, F}` is a regular hexagon vertex set. -/
theorem hexagon_regularizer {A B C D E F : Plane}
    (hconv : IsWeaklyConvexPolygon ⟨![A, C, E, B, D, F]⟩)
    (hcount : ({A, C, E, B, D, F} : Set Plane).distinctTriangleCount ≤ 3)
    (hdiam : IsDiameter ({A, C, E, B, D, F} : Set Plane) A B)
    (hD : ({A, B, C} : Set Plane).AreCongruent {A, B, D})
    (hE : ({A, B, C} : Set Plane).AreCongruent {A, B, E})
    (hF : ({A, B, C} : Set Plane).AreCongruent {A, B, F}) :
    (⟨![A, C, E, B, D, F]⟩ : Polygon Plane 6).IsRegular
        EuclideanGeometry.stdPlaneOrientation ∧
      EuclideanGeometry.IsRegularPolygonVertexSet 6 ({A, C, E, B, D, F} : Set Plane) := by
  set poly : Polygon Plane 6 := ⟨![A, C, E, B, D, F]⟩
  set P : Set Plane := {A, C, E, B, D, F}
  have hinj : Function.Injective ![A, C, E, B, D, F] := (isWeaklyConvexPolygon_iff.mp hconv).1
  have hAB : A ≠ B := hinj.ne (by decide : (0 : Fin 6) ≠ 3)
  have hdiam' := isDiameter_iff.mp hdiam
  obtain ⟨g, _, _, hgA, hgB, _, _, hgdiam, hgcong, hgcount, _, hgconv, hgreg⟩ :=
    exists_similarity_map_diameter_endpoints hdiam'.1 hdiam'.2.1 hAB
  have himg_P : g '' P = {pt (-1) 0, g C, g E, pt 1 0, g D, g F} := by
    rw [← hgA, ← hgB]; ext y; simp [P]
  have hmap_poly : poly.map g = ⟨![pt (-1) 0, g C, g E, pt 1 0, g D, g F]⟩ := by
    ext i j; fin_cases i <;> simp [Polygon.map_apply, poly, hgA, hgB]
  have hconv_g : IsWeaklyConvexPolygon (poly.map g) := (hgconv poly).mpr hconv
  rw [hmap_poly] at hconv_g
  have hinj_g := (isWeaklyConvexPolygon_iff.mp hconv_g).1
  have hcount_g :
      ({pt (-1) 0, g C, g E, pt 1 0, g D, g F} : Set Plane).distinctTriangleCount ≤ 3 := by
    rw [← himg_P, hgcount]; exact hcount
  have hdiam_g : IsDiameter ({pt (-1) 0, g C, g E, pt 1 0, g D, g F} : Set Plane)
      (pt (-1) 0) (pt 1 0) := by rw [← himg_P]; exact (hgdiam hdiam).1
  have htri_g : ∀ Z : Plane, ({A, B, C} : Set Plane).AreCongruent {A, B, Z} →
      ({pt (-1) 0, pt 1 0, g C} : Set Plane).AreCongruent {pt (-1) 0, pt 1 0, g Z} := by
    intro Z hZ
    have h1 : g '' {A, B, C} = {pt (-1) 0, pt 1 0, g C} := by rw [← hgA, ← hgB]; ext y; simp
    have h2 : g '' {A, B, Z} = {pt (-1) 0, pt 1 0, g Z} := by rw [← hgA, ← hgB]; ext y; simp
    rw [← h1, ← h2]; exact (hgcong {A, B, C} {A, B, Z}).mp hZ
  have hD_g := htri_g D hD; have hE_g := htri_g E hE; have hF_g := htri_g F hF
  have hreg_map : (poly.map g).IsRegular EuclideanGeometry.stdPlaneOrientation := by
    rcases (isWeaklyConvexPolygon_iff.mp hconv_g).2 with hwpos | hwneg
    · rw [hmap_poly, hexagon_regularizer_normalized hinj_g hwpos hcount_g hdiam_g hD_g hE_g hF_g]
      exact Polygon.isRegular_regular 6 0 zero_le_one Real.pi
    · have hrev_eq : (⟨![pt (-1) 0, g C, g E, pt 1 0, g D, g F]⟩ : Polygon Plane 6).reverse =
          ⟨![pt (-1) 0, g F, g D, pt 1 0, g E, g C]⟩ := by
        ext i j; fin_cases i <;> simp [Polygon.reverse_apply]
      have hwpos_rev : (⟨![pt (-1) 0, g F, g D, pt 1 0, g E, g C]⟩ :
          Polygon Plane 6).IsWeaklyPosConvex EuclideanGeometry.stdPlaneOrientation := by
        rw [← hrev_eq]
        have h := (Polygon.isWeaklyPosConvex_reverse_neg_orientation_iff
          (-EuclideanGeometry.stdPlaneOrientation)
          (⟨![pt (-1) 0, g C, g E, pt 1 0, g D, g F]⟩ : Polygon Plane 6)).mpr
        rw [neg_neg EuclideanGeometry.stdPlaneOrientation] at h
        exact h hwneg
      have hinj_rev : Function.Injective ![pt (-1) 0, g F, g D, pt 1 0, g E, g C] :=
        fun i j h ↦ by
          have h' : (⟨![pt (-1) 0, g C, g E, pt 1 0, g D, g F]⟩ : Polygon Plane 6).reverse i =
              (⟨![pt (-1) 0, g C, g E, pt 1 0, g D, g F]⟩ : Polygon Plane 6).reverse j := by
            simpa [hrev_eq] using h
          rw [Polygon.reverse_apply, Polygon.reverse_apply] at h'; exact neg_injective (hinj_g h')
      have hset_rev : ({pt (-1) 0, g F, g D, pt 1 0, g E, g C} : Set Plane) =
          {pt (-1) 0, g C, g E, pt 1 0, g D, g F} := by ext; simp; tauto
      have hreg_rev := hexagon_regularizer_normalized hinj_rev hwpos_rev
        (by rwa [hset_rev]) (by rwa [hset_rev])
        (hF_g.symm.trans hE_g) (hF_g.symm.trans hD_g) hF_g.symm
      rw [hmap_poly, ← Polygon.isRegular_reverse_iff, hrev_eq, hreg_rev]
      exact Polygon.isRegular_regular 6 0 zero_le_one Real.pi
  have hreg := (hgreg poly).mp hreg_map
  refine ⟨hreg, (EuclideanGeometry.isRegularPolygonVertexSet_iff).mpr
    ⟨poly, hconv.hasNondegenerateEdges, hreg, ?_⟩⟩
  ext x; simp only [poly, Polygon.mem_vertexSet_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [P], ?_⟩
  rintro (rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]

end Papers.arxiv_2308_13107
