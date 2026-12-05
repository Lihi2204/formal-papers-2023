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

public import Papers.arxiv_2306_10488.CollinearOrder

/-!
# Nondegenerate Planar Boundary Ordering and Edge-Interval Bounds

Formalization of the nondegenerate planar case (`(interior (q.hull ℝ)).Nonempty`) of Proposition
`\label{convex2}` Part (iii) and its boundary-parameter ray geometry from Shiu-Yuen Cheng and
Zhongzi Wang, *Distributions of points on non-extensible closed curves in $\mathbb{R}^3$ realizing
maximum energies* (`arXiv:2306.10488`). All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2306.10488».boundaryParam_ray_pos`: positive orientation of consecutive rays from
  vertex `0` along a strictly positively convex polygon boundary.
* `Papers.«arxiv-2306.10488».boundary_sorted_common_edge`: consecutive vertices in the
  boundary-sorted permutation `Γ` share a single convex-hull edge of `V` with no vertices strictly
  between them.
* `Papers.«arxiv-2306.10488».nondegenerate_edge_adjacent_dist_le_one`: Proposition 3.2(iii) in the
  nondegenerate planar case.
* `Papers.«arxiv-2306.10488».nondegenerate_boundary_order_unitBounded`: boundary reordering
  `Γ_n = ⟨q ∘ σ⟩` preserving unit-bounded edges in the nondegenerate planar case.

## Source correspondence

* Section 3 (`Cheng-Wang_4.tex`, lines 477–527): Claim (a), Proposition 3.2(iii), and boundary
  reordering `\Gamma_n` in the nondegenerate planar case.

## Formalization notes

None.
-/

public section

open Filter Module Set
open scoped BigOperators Real RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_2306_10488

/-! ### Section 1: Boundary Parameter Geometry on Strictly Positively Convex Polygons -/

section BoundaryGeometry

private lemma areaForm_cramer' (a b z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.stdPlaneOrientation.areaForm a b • z =
      EuclideanGeometry.stdPlaneOrientation.areaForm z b • a +
        EuclideanGeometry.stdPlaneOrientation.areaForm a z • b := by
  ext j; fin_cases j <;> simp [EuclideanGeometry.stdPlaneOrientation_areaForm_apply] <;> ring

private lemma boundaryParam_mem_edge_interval {m : ℕ} [NeZero m]
    {V : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (_hV : V.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation)
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ < m)
    (hno : ∀ e : Fin m, ¬ (s₁ < (e : ℝ) ∧ (e : ℝ) < s₂)) :
    ∃ (e : Fin m) (a b : ℝ), 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧
      V.boundaryParam s₁ = V.edgePath ℝ e a ∧
      V.boundaryParam s₂ = V.edgePath ℝ e b := by
  let k : ℕ := Nat.floor s₁
  have hk_le : (k : ℝ) ≤ s₁ := Nat.floor_le hs₁
  have hk_gt : s₁ < (k : ℝ) + 1 := Nat.lt_floor_add_one s₁
  have hk_lt : k < m := by exact_mod_cast hk_le.trans_lt (hs₁₂.trans_lt hs₂)
  let e : Fin m := ⟨k, hk_lt⟩
  have hs₂_le : s₂ ≤ (k : ℝ) + 1 := by
    by_contra hlt; push Not at hlt
    have hk1_lt : k + 1 < m := by exact_mod_cast hlt.trans hs₂
    apply hno ⟨k + 1, hk1_lt⟩
    exact ⟨by push_cast; linarith, by push_cast; exact hlt⟩
  refine ⟨e, s₁ - k, s₂ - k, by linarith, by linarith, by linarith, ?_, ?_⟩
  · have hs1_mem : s₁ - k ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hsum : ((e : ℕ) : ℝ) + (s₁ - k) = s₁ := by dsimp [e]; ring
    conv_lhs => rw [← hsum]
    exact Polygon.boundaryParam_natCast_add V e hs1_mem
  · have hs2_mem : s₂ - k ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hsum : ((e : ℕ) : ℝ) + (s₂ - k) = s₂ := by dsimp [e]; ring
    conv_lhs => rw [← hsum]
    exact Polygon.boundaryParam_natCast_add V e hs2_mem

private lemma hull_mem_edge_coord {m : ℕ} {V : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (hV : V.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation)
    (e : Fin m) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ V.hull ℝ)
    (hline : EuclideanGeometry.stdPlaneOrientation.areaForm (V.edgeVec e) (x - V e) = 0) :
    ∃ a : ℝ, a ∈ Set.Icc (0 : ℝ) 1 ∧ V.edgePath ℝ e a = x := by
  let u : EuclideanSpace ℝ (Fin 2) := V.edgeVec e
  have hu_ne : u ≠ 0 := by
    dsimp only [u]; rw [Polygon.edgeVec_def, vsub_eq_sub]
    exact sub_ne_zero.mpr (hV.isWeaklyPosConvex.hasNondegenerateEdges e).symm
  let w : EuclideanSpace ℝ (Fin 2) := rot90 u
  have hw_orth : ⟪u, w⟫ = 0 := by
    dsimp only [w]; rw [inner_rot90, EuclideanGeometry.stdPlaneOrientation.areaForm_apply_self]
  have hmem_span : x - V e ∈ ℝ ∙ u := by
    by_contra hnot
    have horth : ⟪x - V e, w⟫ = 0 := by dsimp only [w]; rw [inner_rot90, hline]
    have hperp : (ℝ ∙ w)ᗮ = ℝ ∙ u := by
      refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
      · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_orthogonal_singleton_iff_inner_left,
          hw_orth]
      · have hw_ne : w ≠ 0 := fun h ↦
          hu_ne (norm_eq_zero.mp (by rw [← rot90_norm u]; exact norm_eq_zero.mpr h))
        have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ w)
        rw [finrank_span_singleton hw_ne, finrank_euclideanSpace_fin] at h1
        rw [finrank_span_singleton hu_ne]; omega
    exact hnot (hperp ▸ (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr horth))
  obtain ⟨a, ha_eq⟩ := Submodule.mem_span_singleton.mp hmem_span
  have hx_eq : x = V e + a • u := eq_add_of_sub_eq' ha_eq.symm
  have hhp_all := Set.mem_iInter.mp
    (Polygon.hull_subset_iInter_closedEdgeHalfPlane hV.isWeaklyPosConvex hx)
  have h0_le : 0 ≤ a := by
    let ep := (finRotate m).symm e
    have hep := hhp_all ep
    rw [Polygon.mem_closedEdgeHalfPlane_iff, vsub_eq_sub, hx_eq] at hep
    have hrot : finRotate m ep = e := (finRotate m).apply_symm_apply e
    have hevec : V e - V ep = V.edgeVec ep := by rw [Polygon.edgeVec_def, vsub_eq_sub, hrot]
    have hsplit : V e + a • u - V ep = V.edgeVec ep + a • u := by rw [← hevec]; abel
    rw [hsplit, map_add, map_smul, EuclideanGeometry.stdPlaneOrientation.areaForm_apply_self,
      zero_add, smul_eq_mul] at hep
    have hpos : 0 < EuclideanGeometry.stdPlaneOrientation.areaForm (V.edgeVec ep) u := by
      simpa [u, hrot] using hV.areaForm_edgeVec_pos ep
    nlinarith
  have ha_le1 : a ≤ 1 := by
    let en := finRotate m e
    have hen := hhp_all en
    rw [Polygon.mem_closedEdgeHalfPlane_iff, vsub_eq_sub, hx_eq] at hen
    have he_eq : V e + a • u = V en + (a - 1) • u := by
      dsimp only [u, en]; rw [Polygon.edgeVec_def, vsub_eq_sub]; module
    rw [he_eq, add_sub_cancel_left, map_smul, smul_eq_mul] at hen
    have hpos : 0 < EuclideanGeometry.stdPlaneOrientation.areaForm u (V.edgeVec en) :=
      hV.areaForm_edgeVec_pos e
    have hneg : EuclideanGeometry.stdPlaneOrientation.areaForm (V.edgeVec en) u < 0 := by
      rw [EuclideanGeometry.stdPlaneOrientation.areaForm_swap]; linarith
    nlinarith
  refine ⟨a, ⟨h0_le, ha_le1⟩, ?_⟩
  dsimp only [Polygon.edgePath]
  rw [AffineMap.lineMap_apply_module, hx_eq]
  dsimp only [u]
  rw [Polygon.edgeVec_def, vsub_eq_sub]
  module

private lemma areaForm_strictlyPosConvex_vertex_pos {m : ℕ}
    {V : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (hV : V.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation) :
    ∀ p q : Fin m, 1 ≤ p.val → p.val < q.val →
      0 < EuclideanGeometry.stdPlaneOrientation.areaForm
        (V p - V ⟨0, by have := hV.three_le; omega⟩)
        (V q - V ⟨0, by have := hV.three_le; omega⟩) := by
  have hm3 : 3 ≤ m := hV.three_le
  let z₀ : Fin m := ⟨0, by omega⟩
  let z₁ : Fin m := ⟨1, by omega⟩
  let O := V z₀
  let A := V z₁
  have hA_pos : ∀ k : Fin m, 2 ≤ k.val →
      0 < EuclideanGeometry.stdPlaneOrientation.areaForm (A - O) (V k - O) := fun k hk ↦ by
    have hrot0 : finRotate m z₀ = z₁ :=
      Fin.ext (Fin.coe_finRotate_of_add_one_lt (by dsimp [z₀]; omega))
    have h1 : k ≠ z₀ := fun h ↦ by rw [h] at hk; dsimp [z₀] at hk; omega
    have h2 : k ≠ finRotate m z₀ := fun h ↦ by rw [h, hrot0] at hk; dsimp [z₁] at hk; omega
    have hop := (Polygon.isStrictlyPosConvex_iff.mp hV).2 z₀ k h1 h2
    rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub,
      hrot0] at hop
    exact hop
  have hadj : ∀ j : ℕ, 1 ≤ j → (hj : j + 1 < m) →
      0 < EuclideanGeometry.stdPlaneOrientation.areaForm (V ⟨j, by omega⟩ - O)
        (V ⟨j + 1, hj⟩ - O) := fun j hj1 hj2 ↦ by
    rcases eq_or_lt_of_le hj1 with rfl | hj2_gt
    · exact hA_pos ⟨2, hj2⟩ le_rfl
    · have hrot : finRotate m ⟨j, by omega⟩ = ⟨j + 1, hj2⟩ :=
        Fin.ext (Fin.coe_finRotate_of_add_one_lt hj2)
      have h1 : z₀ ≠ ⟨j, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp [z₀] at this; omega
      have h2 : z₀ ≠ finRotate m ⟨j, by omega⟩ := fun h ↦ by
        rw [hrot] at h; have := congrArg Fin.val h; dsimp [z₀] at this; omega
      have hop := (Polygon.isStrictlyPosConvex_iff.mp hV).2 ⟨j, by omega⟩ z₀ h1 h2
      rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub,
        hrot] at hop
      let U := V ⟨j, by omega⟩ - O
      let W := V ⟨j + 1, hj2⟩ - O
      have hrew : V ⟨j + 1, hj2⟩ - V ⟨j, by omega⟩ = W - U := by dsimp [U, W]; abel
      have hrew2 : O - V ⟨j, by omega⟩ = -U := by dsimp [U]; abel
      have hrew3 : EuclideanGeometry.stdPlaneOrientation.areaForm
            (V ⟨j + 1, hj2⟩ - V ⟨j, by omega⟩) (O - V ⟨j, by omega⟩) =
          EuclideanGeometry.stdPlaneOrientation.areaForm U W := by
        rw [hrew, hrew2]; simp [EuclideanGeometry.stdPlaneOrientation_areaForm_apply]; ring
      rwa [hrew3] at hop
  have hind : ∀ d : ℕ, ∀ p : Fin m, 1 ≤ p.val → (hq : p.val + d + 1 < m) →
      0 < EuclideanGeometry.stdPlaneOrientation.areaForm (V p - O)
        (V ⟨p.val + d + 1, hq⟩ - O) := fun d ↦ by
    induction d with
    | zero => intro p hp hq; exact hadj p.val hp hq
    | succ d ih =>
      intro p hp hq
      have hprev : 0 < EuclideanGeometry.stdPlaneOrientation.areaForm (V p - O)
          (V ⟨p.val + d + 1, by omega⟩ - O) := ih p hp (by omega)
      have hstep : 0 < EuclideanGeometry.stdPlaneOrientation.areaForm
          (V ⟨p.val + d + 1, by omega⟩ - O) (V ⟨p.val + (d + 1) + 1, hq⟩ - O) := by
        simpa [Nat.add_assoc] using hadj (p.val + d + 1) (by omega) (by omega)
      rcases eq_or_lt_of_le hp with hp1 | hp2
      · have hp_eq : p = z₁ := Fin.ext hp1.symm
        subst hp_eq
        exact hA_pos ⟨z₁.val + (d + 1) + 1, hq⟩ (by dsimp [z₁]; omega)
      · by_contra hle; push Not at hle
        let P := V p - O
        let U := V ⟨p.val + d + 1, by omega⟩ - O
        let W := V ⟨p.val + (d + 1) + 1, hq⟩ - O
        have hAP : 0 < EuclideanGeometry.stdPlaneOrientation.areaForm (A - O) P := hA_pos p hp2
        have hAU : 0 < EuclideanGeometry.stdPlaneOrientation.areaForm (A - O) U :=
          hA_pos _ (by dsimp; omega)
        have hAW : 0 < EuclideanGeometry.stdPlaneOrientation.areaForm (A - O) W :=
          hA_pos _ (by dsimp; omega)
        rcases eq_or_lt_of_le hle with heq0 | hlt0
        · have hcram := areaForm_cramer' (A - O) P W
          rw [EuclideanGeometry.stdPlaneOrientation.areaForm_swap W P, heq0, neg_zero, zero_smul,
            zero_add] at hcram
          let c : ℝ := EuclideanGeometry.stdPlaneOrientation.areaForm (A - O) W /
            EuclideanGeometry.stdPlaneOrientation.areaForm (A - O) P
          have hc_pos : 0 < c := div_pos hAW hAP
          have hW_eq : W = c • P := by
            have h1 := congrArg ((EuclideanGeometry.stdPlaneOrientation.areaForm (A - O) P)⁻¹ • ·)
              hcram
            rw [smul_smul, inv_mul_cancel₀ hAP.ne', one_smul] at h1
            rw [h1]; dsimp only [c]; rw [div_eq_inv_mul, mul_smul]
          have hV_ext := hV.extremePoints_hull
          have hP_ext : V p ∈ (V.hull ℝ).extremePoints ℝ := by
            rw [hV_ext]; exact V.apply_mem_vertexSet p
          have hW_ext : V ⟨p.val + (d + 1) + 1, hq⟩ ∈ (V.hull ℝ).extremePoints ℝ := by
            rw [hV_ext]; exact V.apply_mem_vertexSet _
          have hO_mem : O ∈ V.hull ℝ := by
            rw [Polygon.hull_def, Polygon.vertexSet_def]; exact subset_convexHull ℝ _ ⟨z₀, rfl⟩
          have hP_ne_W : V p ≠ V ⟨p.val + (d + 1) + 1, hq⟩ := fun h ↦ by
            have := congrArg Fin.val (hV.injective h); dsimp at this; omega
          have hP_ne_O : V p ≠ O := fun h ↦ by
            have := congrArg Fin.val (hV.injective h); dsimp [z₀] at this; omega
          have hW_ne_O : V ⟨p.val + (d + 1) + 1, hq⟩ ≠ O := fun h ↦ by
            have := congrArg Fin.val (hV.injective h); dsimp [z₀] at this; omega
          rcases lt_trichotomy c 1 with hc1 | hc1 | hc1
          · have hseg : V ⟨p.val + (d + 1) + 1, hq⟩ ∈ openSegment ℝ O (V p) :=
              ⟨1 - c, c, by linarith, hc_pos, by ring, by
                have hOW : O + c • P = V ⟨p.val + (d + 1) + 1, hq⟩ := by
                  have hW_sub : V ⟨p.val + (d + 1) + 1, hq⟩ - O = c • P := hW_eq
                  rw [← hW_sub]; abel
                dsimp [P, O] at hOW ⊢; rw [← hOW]; module⟩
            exact hW_ne_O ((mem_extremePoints.mp hW_ext).2 _ hO_mem _ hP_ext.1 hseg).1.symm
          · rw [hc1, one_smul] at hW_eq
            exact hP_ne_W (sub_left_inj.mp hW_eq.symm)
          · have hseg : V p ∈ openSegment ℝ O (V ⟨p.val + (d + 1) + 1, hq⟩) :=
              ⟨1 - c⁻¹, c⁻¹, by have : c⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc1; linarith,
                inv_pos.mpr hc_pos, by ring, by
                have hOP : O + c⁻¹ • W = V p := by
                  have : P = c⁻¹ • W := by rw [hW_eq, inv_smul_smul₀ hc_pos.ne']
                  dsimp [P] at this; rw [← this]; abel
                dsimp [W, O] at hOP ⊢; rw [← hOP]; module⟩
            exact hP_ne_O ((mem_extremePoints.mp hP_ext).2 _ hO_mem _ hW_ext.1 hseg).1.symm
        · have hcram := areaForm_cramer' U W P
          have h_ap := congrArg (EuclideanGeometry.stdPlaneOrientation.areaForm (A - O)) hcram
          simp only [map_add, map_smul, smul_eq_mul] at h_ap
          have hUP : EuclideanGeometry.stdPlaneOrientation.areaForm U P < 0 := by
            rw [EuclideanGeometry.stdPlaneOrientation.areaForm_swap]; linarith
          have hPW : EuclideanGeometry.stdPlaneOrientation.areaForm P W < 0 := hlt0
          nlinarith [mul_pos hstep hAP, mul_neg_of_neg_of_pos hPW hAU,
            mul_neg_of_neg_of_pos hUP hAW]
  intro p q hp hpq
  have hsub : q.val = p.val + (q.val - p.val - 1) + 1 := by omega
  have hfin : q = ⟨p.val + (q.val - p.val - 1) + 1, by omega⟩ := Fin.ext hsub
  rw [hfin]
  exact hind (q.val - p.val - 1) p hp (by omega)

/-- Rays from `V 0` along the boundary of a strictly positively convex polygon `V` turn
monotonically in positive orientation; collinear boundary points on the same ray point in the
same direction (`0 < ⟪·, ·⟫`). -/
theorem boundaryParam_ray_pos {m : ℕ} [NeZero m] {V : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (hV : V.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation)
    {s t : ℝ} (hs0 : 0 < s) (hst : s ≤ t) (htm : t < m)
    (hu : V.boundaryParam s - V ⟨0, by have := hV.three_le; omega⟩ ≠ 0) :
    0 ≤ EuclideanGeometry.stdPlaneOrientation.areaForm
        (V.boundaryParam s - V ⟨0, by have := hV.three_le; omega⟩)
        (V.boundaryParam t - V ⟨0, by have := hV.three_le; omega⟩) ∧
      (EuclideanGeometry.stdPlaneOrientation.areaForm
        (V.boundaryParam s - V ⟨0, by have := hV.three_le; omega⟩)
        (V.boundaryParam t - V ⟨0, by have := hV.three_le; omega⟩) = 0 →
        0 < ⟪V.boundaryParam s - V ⟨0, by have := hV.three_le; omega⟩,
          V.boundaryParam t - V ⟨0, by have := hV.three_le; omega⟩⟫) := by
  have hm3 : 3 ≤ m := hV.three_le
  let z₀ : Fin m := ⟨0, by omega⟩
  let O := V z₀
  let ks := Nat.floor s
  let kt := Nat.floor t
  have hks_le : (ks : ℝ) ≤ s := Nat.floor_le hs0.le
  have hkt_le : (kt : ℝ) ≤ t := Nat.floor_le (hs0.le.trans hst)
  have hks_lt : ks < m := by exact_mod_cast hks_le.trans_lt (hst.trans_lt htm)
  have hkt_lt : kt < m := by exact_mod_cast hkt_le.trans_lt htm
  have hkst : ks ≤ kt := Nat.floor_mono hst
  let i : Fin m := ⟨ks, hks_lt⟩
  let j : Fin m := ⟨kt, hkt_lt⟩
  let a : ℝ := s - ks
  let b : ℝ := t - kt
  have ha0 : 0 ≤ a := by dsimp [a]; linarith
  have ha1 : a < 1 := by have := Nat.lt_floor_add_one s; dsimp [a, ks]; linarith
  have hb0 : 0 ≤ b := by dsimp [b]; linarith
  have hb1 : b < 1 := by have := Nat.lt_floor_add_one t; dsimp [b, kt]; linarith
  have hps : V.boundaryParam s = (1 - a) • V i + a • V (finRotate m i) := by
    have hsum : (i : ℕ) + a = s := by dsimp [i, a]; ring
    rw [← hsum, Polygon.boundaryParam_natCast_add V i ⟨ha0, ha1.le⟩]
    dsimp only [Polygon.edgePath]; rw [AffineMap.lineMap_apply_module]
  have hpt : V.boundaryParam t = (1 - b) • V j + b • V (finRotate m j) := by
    have hsum : (j : ℕ) + b = t := by dsimp [j, b]; ring
    rw [← hsum, Polygon.boundaryParam_natCast_add V j ⟨hb0, hb1.le⟩]
    dsimp only [Polygon.edgePath]; rw [AffineMap.lineMap_apply_module]
  have hus : V.boundaryParam s - O =
      (1 - a) • (V i - O) + a • (V (finRotate m i) - O) := by rw [hps]; module
  have hvt : V.boundaryParam t - O =
      (1 - b) • (V j - O) + b • (V (finRotate m j) - O) := by rw [hpt]; module
  have hvis : ∀ p q : Fin m, p.val ≤ q.val →
      0 ≤ EuclideanGeometry.stdPlaneOrientation.areaForm (V p - O) (V q - O) := fun p q hpq ↦ by
    rcases eq_or_lt_of_le (Nat.zero_le p.val) with hp0 | hp_pos
    · rw [show p = z₀ from Fin.ext hp0.symm, show V z₀ - O = 0 from sub_self _]; simp
    · rcases eq_or_lt_of_le hpq with heq | hlt
      · rw [show p = q from Fin.ext heq,
          EuclideanGeometry.stdPlaneOrientation.areaForm_apply_self]
      · exact (areaForm_strictlyPosConvex_vertex_pos hV p q hp_pos hlt).le
  have hvi_nn : ∀ p q : Fin m, (p.val ≤ q.val ∨ q = z₀) →
      0 ≤ EuclideanGeometry.stdPlaneOrientation.areaForm (V p - O) (V q - O) := fun p q h ↦ by
    rcases h with hle | rfl
    · exact hvis p q hle
    · rw [show V z₀ - O = 0 from sub_self _]; simp
  rcases eq_or_lt_of_le hkst with heq | hlt
  · have hij : i = j := Fin.ext heq
    have hab : a ≤ b := by dsimp [a, b]; rw [← heq]; linarith
    have hus' : V.boundaryParam s - O =
        (1 - a) • (V i - O) + a • (V (finRotate m i) - O) := hus
    have hvt' : V.boundaryParam t - O =
        (1 - b) • (V i - O) + b • (V (finRotate m i) - O) := hij ▸ hvt
    have hform : EuclideanGeometry.stdPlaneOrientation.areaForm
        (V.boundaryParam s - O) (V.boundaryParam t - O) =
        (b - a) * EuclideanGeometry.stdPlaneOrientation.areaForm
          (V i - O) (V (finRotate m i) - O) := by
      rw [hus', hvt']; simp [EuclideanGeometry.stdPlaneOrientation_areaForm_apply]; ring
    rcases eq_or_lt_of_le (Nat.zero_le i.val) with hi0 | hi_pos
    · have hi_eq : i = z₀ := Fin.ext hi0.symm
      have ha_pos : 0 < a := by
        have hks0 : ks = 0 := hi0.symm
        change 0 < s - (ks : ℝ); rw [hks0, Nat.cast_zero, sub_zero]; exact hs0
      have hb_pos : 0 < b := ha_pos.trans_le hab
      have hu_eq : V.boundaryParam s - O = a • (V (finRotate m z₀) - O) := by
        rw [hus', hi_eq, show V z₀ - O = 0 from sub_self _, smul_zero, zero_add]
      have hv_eq : V.boundaryParam t - O = b • (V (finRotate m z₀) - O) := by
        rw [hvt', hi_eq, show V z₀ - O = 0 from sub_self _, smul_zero, zero_add]
      refine ⟨by rw [hform, hi_eq, show V z₀ - O = 0 from sub_self _]; simp, fun _ ↦ ?_⟩
      rw [hu_eq, hv_eq, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
        real_inner_self_eq_norm_sq]
      have hne : V (finRotate m z₀) - O ≠ 0 :=
        sub_ne_zero.mpr (hV.isWeaklyPosConvex.hasNondegenerateEdges z₀).symm
      have hne_pos : 0 < ‖V (finRotate m z₀) - O‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
      positivity
    · by_cases hi_last : i.val + 1 < m
      · have hrot : finRotate m i = ⟨i.val + 1, hi_last⟩ :=
          Fin.ext (Fin.coe_finRotate_of_add_one_lt hi_last)
        have harea_pos : 0 < EuclideanGeometry.stdPlaneOrientation.areaForm
            (V i - O) (V (finRotate m i) - O) := by
          rw [hrot]; exact areaForm_strictlyPosConvex_vertex_pos hV i ⟨i.val + 1, hi_last⟩
            hi_pos (Nat.lt_succ_self _)
        rw [hform]
        refine ⟨mul_nonneg (sub_nonneg.mpr hab) harea_pos.le, fun h0 ↦ ?_⟩
        have hba : b - a = 0 := (mul_eq_zero.mp h0).resolve_right harea_pos.ne'
        have hst_eq : s = t := by dsimp [a, b] at hba; rw [← heq] at hba; linarith
        rw [← hst_eq, real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hu)
      · have hrot : finRotate m i = z₀ :=
          Fin.ext (by rw [Fin.coe_finRotate_eq_ite]; simp [show i.val + 1 = m by omega, z₀])
        have hu_eq : V.boundaryParam s - O = (1 - a) • (V i - O) := by
          rw [hus', hrot, show V z₀ - O = 0 from sub_self _, smul_zero, add_zero]
        have hv_eq : V.boundaryParam t - O = (1 - b) • (V i - O) := by
          rw [hvt', hrot, show V z₀ - O = 0 from sub_self _, smul_zero, add_zero]
        refine ⟨by rw [hform, hrot, show V z₀ - O = 0 from sub_self _]; simp, fun _ ↦ ?_⟩
        rw [hu_eq, hv_eq, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
          real_inner_self_eq_norm_sq]
        have hne : V i - O ≠ 0 := fun h ↦ by
          have := congrArg Fin.val (hV.injective (sub_eq_zero.mp h))
          dsimp [z₀] at this; omega
        have hne_pos : 0 < ‖V i - O‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
        have h1a : 0 < 1 - a := by linarith
        have h1b : 0 < 1 - b := by linarith
        positivity
  · have hi_lt_j : i.val < j.val := hlt
    have hexp : EuclideanGeometry.stdPlaneOrientation.areaForm (V.boundaryParam s - O)
        (V.boundaryParam t - O) =
        (1 - a) * (1 - b) * EuclideanGeometry.stdPlaneOrientation.areaForm (V i - O) (V j - O) +
        (1 - a) * b *
          EuclideanGeometry.stdPlaneOrientation.areaForm (V i - O) (V (finRotate m j) - O) +
        a * (1 - b) *
          EuclideanGeometry.stdPlaneOrientation.areaForm (V (finRotate m i) - O) (V j - O) +
        a * b * EuclideanGeometry.stdPlaneOrientation.areaForm
          (V (finRotate m i) - O) (V (finRotate m j) - O) := by
      rw [hus, hvt]; simp [EuclideanGeometry.stdPlaneOrientation_areaForm_apply]; ring
    have hj_rot : j.val ≤ (finRotate m j).val ∨ finRotate m j = z₀ := by
      by_cases hj_last : j.val + 1 < m
      · left; rw [Fin.coe_finRotate_of_add_one_lt hj_last]; omega
      · right; exact Fin.ext (by
          rw [Fin.coe_finRotate_eq_ite]; simp [show j.val + 1 = m by omega, z₀])
    have hi_rot : (finRotate m i).val = i.val + 1 := Fin.coe_finRotate_of_add_one_lt (by omega)
    have ht1 : 0 ≤ (1 - a) * (1 - b) *
        EuclideanGeometry.stdPlaneOrientation.areaForm (V i - O) (V j - O) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (hvis i j hi_lt_j.le)
    have ht2 : 0 ≤ (1 - a) * b *
        EuclideanGeometry.stdPlaneOrientation.areaForm (V i - O) (V (finRotate m j) - O) :=
      mul_nonneg (mul_nonneg (by linarith) hb0)
        (hvi_nn i (finRotate m j) (hj_rot.imp (fun h ↦ hi_lt_j.le.trans h) id))
    have ht3 : 0 ≤ a * (1 - b) *
        EuclideanGeometry.stdPlaneOrientation.areaForm (V (finRotate m i) - O) (V j - O) :=
      mul_nonneg (mul_nonneg ha0 (by linarith)) (hvis (finRotate m i) j (by rw [hi_rot]; omega))
    have ht4 : 0 ≤ a * b * EuclideanGeometry.stdPlaneOrientation.areaForm
        (V (finRotate m i) - O) (V (finRotate m j) - O) :=
      mul_nonneg (mul_nonneg ha0 hb0)
        (hvi_nn (finRotate m i) (finRotate m j) (hj_rot.imp (fun h ↦ by rw [hi_rot]; omega) id))
    rw [hexp]
    refine ⟨by linarith, fun h0 ↦ ?_⟩
    have ht1_0 : (1 - a) * (1 - b) *
        EuclideanGeometry.stdPlaneOrientation.areaForm (V i - O) (V j - O) = 0 := by linarith
    have hA1 : EuclideanGeometry.stdPlaneOrientation.areaForm (V i - O) (V j - O) = 0 :=
      (mul_eq_zero.mp ht1_0).resolve_left (mul_pos (by linarith) (by linarith)).ne'
    have hi0 : i = z₀ := by
      by_contra hne
      have hi_pos : 1 ≤ i.val := Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h)
      exact (areaForm_strictlyPosConvex_vertex_pos hV i j hi_pos hi_lt_j).ne' hA1
    have ha_pos : 0 < a := by
      have hks0 : ks = 0 := congrArg Fin.val hi0
      dsimp [a]; rw [hks0]; simpa using hs0
    have ht3_0 : a * (1 - b) *
        EuclideanGeometry.stdPlaneOrientation.areaForm (V (finRotate m i) - O) (V j - O) = 0 := by
      linarith
    have hA3 :
        EuclideanGeometry.stdPlaneOrientation.areaForm (V (finRotate m i) - O) (V j - O) = 0 :=
      (mul_eq_zero.mp ht3_0).resolve_left (mul_pos ha_pos (by linarith)).ne'
    have hfi_val : (finRotate m i).val = 1 := by rw [hi_rot, congrArg Fin.val hi0]
    have hj1 : j = ⟨1, by omega⟩ := by
      by_contra hne
      have hj_gt : 1 < j.val := by
        have h1 : j.val ≠ 1 := fun h ↦ hne (Fin.ext h)
        have hi0v : i.val = 0 := congrArg Fin.val hi0
        omega
      exact (areaForm_strictlyPosConvex_vertex_pos hV (finRotate m i) j (by omega)
        (by rw [hfi_val]; exact hj_gt)).ne' hA3
    have hj1v : j.val = 1 := congrArg Fin.val hj1
    have hb_0 : b = 0 := by
      by_contra hb_ne
      have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb_ne)
      have hj_lt : j.val + 1 < m := by omega
      have hfj_val : (finRotate m j).val = 2 := by
        rw [Fin.coe_finRotate_of_add_one_lt hj_lt, hj1v]
      have hpos4 : 0 < EuclideanGeometry.stdPlaneOrientation.areaForm
          (V (finRotate m i) - O) (V (finRotate m j) - O) :=
        areaForm_strictlyPosConvex_vertex_pos hV (finRotate m i) (finRotate m j)
          (by omega) (by rw [hfi_val, hfj_val]; omega)
      have ht4_0 : a * b * EuclideanGeometry.stdPlaneOrientation.areaForm
          (V (finRotate m i) - O) (V (finRotate m j) - O) = 0 := by linarith
      linarith [mul_pos (mul_pos ha_pos hb_pos) hpos4]
    have hfi_eq : finRotate m i = j := Fin.ext (by rw [hfi_val, hj1v])
    have hu_eq : V.boundaryParam s - O = a • (V j - O) := by
      rw [hus, hfi_eq, hi0, show V z₀ - O = 0 from sub_self _, smul_zero, zero_add]
    have hv_eq : V.boundaryParam t - O = V j - O := by
      rw [hvt, hb_0, sub_zero, one_smul, zero_smul, add_zero]
    rw [hu_eq, hv_eq, inner_smul_left, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq]
    have hne : V j - O ≠ 0 := fun h ↦ by
      have := congrArg Fin.val (hV.injective (sub_eq_zero.mp h))
      dsimp [z₀] at this; omega
    exact mul_pos ha_pos (sq_pos_of_pos (norm_pos_iff.mpr hne))

end BoundaryGeometry

/-! ### Section 2: Claim (a) and Proposition 3.2(iii) (Nondegenerate Planar Case) -/

section NondegeneratePlanar

/-- Along a strictly positively convex extreme polygon `V`, any two distinct consecutive vertices
of the boundary-sorted polygon `Γ` lie on a common edge of `V` with no vertex of `Γ` strictly
between them on that edge. -/
theorem boundary_sorted_common_edge {n m : ℕ} [NeZero m] (hn : 2 ≤ n)
    {V : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (hV : V.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation)
    {Γ : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hV_mem : ∀ e : Fin m, V e ∈ Set.range Γ)
    {τ : Fin n → ℝ} (hτ_mem : ∀ i : Fin n, τ i ∈ Set.Ico (0 : ℝ) m)
    (hτ_param : ∀ i : Fin n, V.boundaryParam (τ i) = Γ i)
    (hτ_mono : ∀ p q : Fin n, p ≤ q → τ p ≤ τ q)
    (r : Fin n) (hne : Γ r ≠ Γ (finRotate n r)) :
    ∃ (e : Fin m) (s₁ s₂ : ℝ), 0 ≤ s₁ ∧ s₁ < s₂ ∧ s₂ ≤ 1 ∧
      Γ r = V.edgePath ℝ e s₁ ∧ Γ (finRotate n r) = V.edgePath ℝ e s₂ ∧
      ∀ j : Fin n, ∀ a ∈ Set.Icc (0 : ℝ) 1, V.edgePath ℝ e a = Γ j → ¬ (s₁ < a ∧ a < s₂) := by
  have hm3 : 3 ≤ m := hV.three_le
  have hτ_nat : ∀ e : Fin m, ∃ j : Fin n, τ j = (e : ℝ) := fun e ↦ by
    obtain ⟨j, hj⟩ := hV_mem e
    have hparam : V.boundaryParam (e : ℝ) = V e := Polygon.boundaryParam_natCast V e
    have he_mem : (e : ℝ) ∈ Set.Ico (0 : ℝ) m := ⟨Nat.cast_nonneg _, by exact_mod_cast e.isLt⟩
    exact ⟨j, hV.isSimple.injOn_boundaryParam (hτ_mem j) he_mem
      ((hτ_param j).trans (hj.trans hparam.symm))⟩
  have hτ0 : τ ⟨0, by omega⟩ = 0 := by
    obtain ⟨j, hj⟩ := hτ_nat ⟨0, by omega⟩
    have h0 := hτ_mono ⟨0, by omega⟩ j (Fin.mk_le_mk.mpr (Nat.zero_le _))
    have hnn := (hτ_mem ⟨0, by omega⟩).1
    simp only [Nat.cast_zero] at hj
    linarith
  have hm_last : τ ⟨n - 1, by omega⟩ ≥ ((m - 1 : ℕ) : ℝ) := by
    obtain ⟨j, hj⟩ := hτ_nat ⟨m - 1, by omega⟩
    have hj_lt : j.val < n := j.isLt
    have hj_le := hτ_mono j ⟨n - 1, by omega⟩ (Fin.mk_le_mk.mpr (by omega))
    simpa [hj] using hj_le
  have hstep_path : ∀ e : Fin m, ∀ j : Fin n, ∀ a ∈ Set.Icc (0 : ℝ) 1,
      V.edgePath ℝ e a = Γ j →
      (a < 1 → τ j = (e : ℝ) + a) ∧ (a = 1 → τ j = ((finRotate m e : Fin m) : ℝ)) :=
    fun e j a ha heq ↦ by
      constructor
      · intro ha1
        have hp : V.boundaryParam ((e : ℕ) + a) = V.edgePath ℝ e a :=
          Polygon.boundaryParam_natCast_add V e ha
        have he1 : (e : ℝ) + 1 ≤ m := by exact_mod_cast e.isLt
        have hmem : ((e : ℕ) + a) ∈ Set.Ico (0 : ℝ) m :=
          ⟨add_nonneg (Nat.cast_nonneg _) ha.1, by linarith⟩
        exact hV.isSimple.injOn_boundaryParam (hτ_mem j) hmem
          ((hτ_param j).trans (heq.symm.trans hp.symm))
      · rintro rfl
        have hp : V.edgePath ℝ e 1 = V (finRotate m e) := by
          dsimp only [Polygon.edgePath]; rw [AffineMap.lineMap_apply_one]
        have hparam : V.boundaryParam ((finRotate m e : Fin m) : ℕ) = V (finRotate m e) :=
          Polygon.boundaryParam_natCast V (finRotate m e)
        have hmem : (((finRotate m e : Fin m) : ℕ) : ℝ) ∈ Set.Ico (0 : ℝ) m :=
          ⟨Nat.cast_nonneg _, by exact_mod_cast (finRotate m e).isLt⟩
        exact hV.isSimple.injOn_boundaryParam (hτ_mem j) hmem
          ((hτ_param j).trans (heq.symm.trans (hp.trans hparam.symm)))
  rcases eq_or_lt_of_le (show r.val + 1 ≤ n from r.isLt) with hlast | hr_lt
  · have hrot : finRotate n r = ⟨0, by omega⟩ :=
      Fin.ext (by rw [Fin.coe_finRotate_eq_ite]; simp [hlast])
    have hr_val : r.val = n - 1 := by have := r.isLt; omega
    have hr_eq : r = ⟨n - 1, by omega⟩ := Fin.ext hr_val
    let e : Fin m := ⟨m - 1, by omega⟩
    have hrot_e : finRotate m e = ⟨0, by omega⟩ :=
      Fin.ext (by rw [Fin.coe_finRotate_eq_ite]; simp [e, show m - 1 + 1 = m by omega])
    have hs1_ge : (e : ℝ) ≤ τ r := by
      have hm1 := hm_last; rw [← hr_eq] at hm1; exact hm1
    have hs1_lt : τ r < (e : ℝ) + 1 := by
      have h2 := (hτ_mem r).2
      dsimp [e]; rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
    let s₁ := τ r - (e : ℝ)
    refine ⟨e, s₁, 1, by linarith, by linarith, le_rfl, ?_, ?_, ?_⟩
    · rw [← hτ_param r, show τ r = (e : ℕ) + s₁ by dsimp [s₁]; ring]
      exact Polygon.boundaryParam_natCast_add V e ⟨by linarith, by linarith⟩
    · rw [hrot, ← hτ_param ⟨0, by omega⟩, hτ0,
        show (0 : ℝ) = ((⟨0, by omega⟩ : Fin m) : ℕ) by simp,
        Polygon.boundaryParam_natCast, ← hrot_e]
      dsimp only [Polygon.edgePath]; rw [AffineMap.lineMap_apply_one]
    · intro j a ha heq ⟨h1, h2⟩
      have hj_eq := (hstep_path e j a ha heq).1 h2
      have hj_lt : j.val < n := j.isLt
      have hj_le := hτ_mono j r (by rw [hr_eq]; exact Fin.mk_le_mk.mpr (by omega))
      dsimp [s₁] at h1; linarith
  · have hrot : finRotate n r = ⟨r.val + 1, hr_lt⟩ :=
      Fin.ext (Fin.coe_finRotate_of_add_one_lt hr_lt)
    have hle : τ r ≤ τ (finRotate n r) :=
      hτ_mono r (finRotate n r) (by rw [hrot]; exact Nat.le_succ _)
    have hlt_tau : τ r < τ (finRotate n r) := lt_of_le_of_ne hle fun heq ↦ hne (by
      rw [← hτ_param r, ← hτ_param (finRotate n r), heq])
    have hno : ∀ e : Fin m, ¬ (τ r < (e : ℝ) ∧ (e : ℝ) < τ (finRotate n r)) :=
      fun e ⟨h1, h2⟩ ↦ by
        obtain ⟨j, hj⟩ := hτ_nat e
        rw [← hj] at h1 h2
        rcases le_or_gt j.val r.val with hjr | hjr
        · have := hτ_mono j r (Fin.mk_le_mk.mpr hjr); linarith
        · have hjr1 : (finRotate n r).val ≤ j.val := by rw [hrot]; exact hjr
          have := hτ_mono (finRotate n r) j (Fin.mk_le_mk.mpr hjr1); linarith
    obtain ⟨e, s₁, s₂, hs1_nn, hs12_le, hs2_le1, hp1, hp2⟩ :=
      boundaryParam_mem_edge_interval hV (hτ_mem r).1 hle (hτ_mem (finRotate n r)).2 hno
    have hs12_lt : s₁ < s₂ := lt_of_le_of_ne hs12_le fun heq ↦ hne (by
      rw [← hτ_param r, ← hτ_param (finRotate n r), hp1, hp2, heq])
    refine ⟨e, s₁, s₂, hs1_nn, hs12_lt, hs2_le1, by rw [← hτ_param r, hp1],
      by rw [← hτ_param (finRotate n r), hp2], fun j a ha heq ⟨h1, h2⟩ ↦ ?_⟩
    have hj_eq := (hstep_path e j a ha heq).1 (h2.trans_le hs2_le1)
    have hs1_eq : τ r = (e : ℝ) + s₁ :=
      (hstep_path e r s₁ ⟨hs1_nn, hs12_lt.le.trans hs2_le1⟩ (hp1.symm.trans (hτ_param r))).1
        (hs12_lt.trans_le hs2_le1)
    have hs2_ge : (e : ℝ) + s₂ ≤ τ (finRotate n r) := by
      rcases eq_or_lt_of_le hs2_le1 with hs2_1 | hs2_lt1
      · have hrot_e := (hstep_path e (finRotate n r) s₂ ⟨hs1_nn.trans hs12_lt.le, hs2_le1⟩
          (hp2.symm.trans (hτ_param (finRotate n r)))).2 hs2_1
        by_cases he_last : e.val + 1 < m
        · rw [Fin.coe_finRotate_of_add_one_lt he_last] at hrot_e
          rw [hs2_1, hrot_e]; push_cast; exact le_rfl
        · exfalso
          have hrot_e0 : finRotate m e = ⟨0, by omega⟩ :=
            Fin.ext (by rw [Fin.coe_finRotate_eq_ite]; simp [show e.val + 1 = m by omega])
          have hp_end : V.boundaryParam (τ (finRotate n r)) = V ⟨0, by omega⟩ := by
            rw [hp2, hs2_1]; dsimp only [Polygon.edgePath]
            rw [AffineMap.lineMap_apply_one, hrot_e0]
          have h0_eq := hV.isSimple.injOn_boundaryParam (hτ_mem (finRotate n r))
            ⟨le_rfl, Nat.cast_pos.mpr (by omega)⟩
            (hp_end.trans (by simpa using (Polygon.boundaryParam_natCast V ⟨0, by omega⟩).symm))
          rw [h0_eq] at hlt_tau; linarith [(hτ_mem r).1]
      · exact ((hstep_path e (finRotate n r) s₂ ⟨hs1_nn.trans hs12_lt.le, hs2_le1⟩
          (hp2.symm.trans (hτ_param (finRotate n r)))).1 hs2_lt1).ge
    rcases le_or_gt j.val r.val with hjr | hjr
    · have := hτ_mono j r (Fin.mk_le_mk.mpr hjr); linarith
    · have hjr1 : (finRotate n r).val ≤ j.val := by rw [hrot]; exact hjr
      have := hτ_mono (finRotate n r) j (Fin.mk_le_mk.mpr hjr1); linarith

/-- Nondegenerate planar Proposition 3.2(iii): if two vertices `q i₁` and `q i₂` of a planar
maximizer `q` lie on a single edge `e` of the strictly positively convex extreme polygon `V` with
no vertex of `q` strictly between them along `e`, then `dist (q i₁) (q i₂) ≤ 1`. -/
theorem nondegenerate_edge_adjacent_dist_le_one {n m : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ}
    (hf : StrictMonoOn f (Set.Ioi 0))
    {q : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hq : IsUnitBoundedEdges q)
    (hmax : ∀ r : Polygon (EuclideanSpace ℝ (Fin 2)) n, IsUnitBoundedEdges r →
      pairEnergyWithBot f r ≤ pairEnergyWithBot f q)
    {V : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (hV : V.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation)
    (hV_hull : V.hull ℝ = q.hull ℝ)
    (e : Fin m) {i₁ i₂ : Fin n} {s₁ s₂ : ℝ} (hs12 : s₁ < s₂)
    (hqi1 : q i₁ = V.edgePath ℝ e s₁) (hqi2 : q i₂ = V.edgePath ℝ e s₂)
    (hno_mid : ∀ j : Fin n, ∀ a ∈ Set.Icc (0 : ℝ) 1, V.edgePath ℝ e a = q j → ¬ (s₁ < a ∧ a < s₂)) :
    dist (q i₁) (q i₂) ≤ 1 := by
  let v_e : EuclideanSpace ℝ (Fin 2) := V.edgeVec e
  have hve_ne : v_e ≠ 0 := by
    dsimp only [v_e]; rw [Polygon.edgeVec_def, vsub_eq_sub]
    exact sub_ne_zero.mpr (hV.isWeaklyPosConvex.hasNondegenerateEdges e).symm
  have hpath_inj : ∀ a₁ a₂ : ℝ, V.edgePath ℝ e a₁ = V.edgePath ℝ e a₂ → a₁ = a₂ :=
    fun a₁ a₂ he ↦ by
      have hsub : (a₁ - a₂) • v_e = 0 := by
        simp only [Polygon.edgePath, AffineMap.lineMap_apply_module] at he
        have h1 := sub_eq_zero.mpr he
        rwa [show ((1 - a₁) • V e + a₁ • V (finRotate m e)) -
            ((1 - a₂) • V e + a₂ • V (finRotate m e)) = (a₁ - a₂) • v_e by
          dsimp [v_e]; rw [Polygon.edgeVec_def, vsub_eq_sub]; module] at h1
      rcases smul_eq_zero.mp hsub with h0 | h0
      · linarith
      · exact absurd h0 hve_ne
  have hi12 : i₁ ≠ i₂ := fun h ↦ by
    have := hpath_inj s₁ s₂ (hqi1.symm.trans ((congrArg q h).trans hqi2)); linarith
  let w : EuclideanSpace ℝ (Fin 2) := (-(‖v_e‖⁻¹)) • rot90 v_e
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hve_ne)), rot90_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hve_ne)]
  have hinner_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
      ⟪x - V e, w⟫ = -(‖v_e‖⁻¹ * EuclideanGeometry.stdPlaneOrientation.areaForm v_e (x - V e)) :=
    fun x ↦ by rw [inner_smul_right, inner_rot90]; ring
  have hle_all : ∀ j : Fin n, ⟪q j - V e, w⟫ ≤ 0 := fun j ↦ by
    rw [hinner_eq]
    have hmem : q j ∈ V.hull ℝ := by
      rw [hV_hull, Polygon.hull_def, Polygon.vertexSet_def]
      exact subset_convexHull ℝ _ ⟨j, rfl⟩
    have hhp := Set.mem_iInter.mp
      (Polygon.hull_subset_iInter_closedEdgeHalfPlane hV.isWeaklyPosConvex hmem) e
    rw [Polygon.mem_closedEdgeHalfPlane_iff, vsub_eq_sub] at hhp
    linarith [mul_nonneg (inv_nonneg.mpr (norm_nonneg v_e)) hhp]
  have hpath_zero : ∀ a : ℝ, ⟪V.edgePath ℝ e a - V e, w⟫ = 0 := fun a ↦ by
    rw [hinner_eq]; dsimp only [Polygon.edgePath]
    rw [AffineMap.lineMap_apply_module,
      show (1 - a) • V e + a • V (finRotate m e) - V e = a • v_e by
        dsimp [v_e]; rw [Polygon.edgeVec_def, vsub_eq_sub]; module,
      map_smul, smul_eq_mul,
      EuclideanGeometry.stdPlaneOrientation.areaForm_apply_self, mul_zero, mul_zero, neg_zero]
  obtain ⟨k, hkn, hk_eq, _⟩ := exists_finRotate_offset i₁ i₂
  have harc := hyperplane_indices_cyclic_arc (by omega : 2 ≤ 2) hn hf hq hmax hw_norm hle_all
    hkn (by rw [hqi1, hpath_zero]) (by rw [hk_eq, hqi2, hpath_zero])
  have hcoord_of_zero : ∀ j : Fin n, ⟪q j - V e, w⟫ = 0 →
      ∃ a : ℝ, a ∈ Set.Icc (0 : ℝ) 1 ∧ V.edgePath ℝ e a = q j ∧ ¬ (s₁ < a ∧ a < s₂) :=
    fun j hj ↦ by
      have hline :
          EuclideanGeometry.stdPlaneOrientation.areaForm (V.edgeVec e) (q j - V e) = 0 := by
        rw [hinner_eq] at hj
        exact (mul_eq_zero.mp (neg_eq_zero.mp hj)).resolve_left
          (inv_ne_zero (norm_ne_zero_iff.mpr hve_ne))
      have hmem : q j ∈ V.hull ℝ := by
        rw [hV_hull, Polygon.hull_def, Polygon.vertexSet_def]
        exact subset_convexHull ℝ _ ⟨j, rfl⟩
      obtain ⟨a, ha, ha_eq⟩ := hull_mem_edge_coord hV e hmem hline
      exact ⟨a, ha, ha_eq, hno_mid j a ha ha_eq⟩
  have hcoord_dist : ∀ (j₁ j₂ : Fin n) (a₁ a₂ : ℝ),
      V.edgePath ℝ e a₁ = q j₁ → V.edgePath ℝ e a₂ = q j₂ →
      dist (q j₁) (q j₂) = |a₁ - a₂| * ‖v_e‖ := fun j₁ j₂ a₁ a₂ h1 h2 ↦ by
    rw [← h1, ← h2]; dsimp only [Polygon.edgePath]
    rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, dist_eq_norm,
      show ((1 - a₁) • V e + a₁ • V (finRotate m e)) -
          ((1 - a₂) • V e + a₂ • V (finRotate m e)) = (a₁ - a₂) • v_e by
        dsimp [v_e]; rw [Polygon.edgeVec_def, vsub_eq_sub]; module,
      norm_smul, Real.norm_eq_abs]
  have hstep_q : ∀ s : ℕ,
      dist (q ((finRotate n)^[s] i₁)) (q ((finRotate n)^[s + 1] i₁)) ≤ 1 := fun s ↦ by
    rw [Function.iterate_succ_apply', ← Polygon.edgeLength_def]
    exact isUnitBoundedEdges_iff.mp hq ((finRotate n)^[s] i₁)
  have hdist_target : dist (q i₁) (q i₂) = (s₂ - s₁) * ‖v_e‖ := by
    rw [hcoord_dist i₁ i₂ s₁ s₂ hqi1.symm hqi2.symm, abs_sub_comm, abs_of_pos (by linarith)]
  have hnorm_pos : 0 < ‖v_e‖ := norm_pos_iff.mpr hve_ne
  rcases harc with harc1 | harc2
  · let g : ℕ → ℝ := fun s ↦
      if hs : s ≤ k then (hcoord_of_zero ((finRotate n)^[s] i₁) (harc1 s hs)).choose else 0
    have hg_path : ∀ s : ℕ, (hs : s ≤ k) → V.edgePath ℝ e (g s) = q ((finRotate n)^[s] i₁) :=
      fun s hs ↦ by
        simp only [g, hs, ↓reduceDIte]
        exact (hcoord_of_zero _ (harc1 s hs)).choose_spec.2.1
    have hg_gap : ∀ s ≤ k, g s ≤ s₁ ∨ s₂ ≤ g s := fun s hs ↦ by
      have hnot : ¬ (s₁ < g s ∧ g s < s₂) := by
        simp only [g, hs, ↓reduceDIte]; exact (hcoord_of_zero _ (harc1 s hs)).choose_spec.2.2
      by_contra h; push Not at h; exact hnot h
    have hg0 : g 0 = s₁ := hpath_inj _ _
      ((hg_path 0 (Nat.zero_le k)).trans (by rw [Function.iterate_zero_apply]; exact hqi1))
    have hgk : g k = s₂ := hpath_inj _ _ ((hg_path k le_rfl).trans (by rw [hk_eq]; exact hqi2))
    obtain ⟨s, hs_lt, hs_a, hs_b⟩ := exists_step_crossing_asc g k hs12 hg0.le hgk.symm.le hg_gap
    have hsq := hstep_q s
    rw [hcoord_dist _ _ (g s) (g (s + 1)) (hg_path s hs_lt.le) (hg_path (s + 1) hs_lt),
      abs_sub_comm, abs_of_nonneg (by linarith)] at hsq
    rw [hdist_target]; nlinarith
  · let g : ℕ → ℝ := fun t ↦ if ht : t ≤ n - k then
      (hcoord_of_zero ((finRotate n)^[k + t] i₁) (harc2 (k + t) (by omega) (by omega))).choose
      else 0
    have hg_path : ∀ t : ℕ, (ht : t ≤ n - k) →
        V.edgePath ℝ e (g t) = q ((finRotate n)^[k + t] i₁) := fun t ht ↦ by
      simp only [g, ht, ↓reduceDIte]
      exact (hcoord_of_zero _ (harc2 (k + t) (by omega) (by omega))).choose_spec.2.1
    have hg_gap : ∀ t ≤ n - k, g t ≤ s₁ ∨ s₂ ≤ g t := fun t ht ↦ by
      have hnot : ¬ (s₁ < g t ∧ g t < s₂) := by
        simp only [g, ht, ↓reduceDIte]
        exact (hcoord_of_zero _ (harc2 (k + t) (by omega) (by omega))).choose_spec.2.2
      by_contra h; push Not at h; exact hnot h
    have hg0 : g 0 = s₂ := hpath_inj _ _ ((hg_path 0 (Nat.zero_le _)).trans (by
      rw [add_zero, hk_eq]; exact hqi2))
    have hgn : g (n - k) = s₁ := hpath_inj _ _ ((hg_path (n - k) le_rfl).trans (by
      have hrot_n : (finRotate n)^[n] i₁ = i₁ := by
        ext; rw [finRotate_iterate_val_eq_mod, Nat.add_mod_right, Nat.mod_eq_of_lt i₁.isLt]
      rw [show k + (n - k) = n by omega, hrot_n]; exact hqi1))
    obtain ⟨t, ht_lt, ht_b, ht_a⟩ :=
      exists_step_crossing_desc g (n - k) hs12 hg0.symm.le hgn.le hg_gap
    have hsq := hstep_q (k + t)
    rw [show k + t + 1 = k + (t + 1) by omega,
      hcoord_dist _ _ (g t) (g (t + 1)) (hg_path t ht_lt.le) (hg_path (t + 1) ht_lt)] at hsq
    rw [abs_of_nonneg (by linarith)] at hsq
    rw [hdist_target]; nlinarith

/-- Nondegenerate planar Proposition 3.2(iii): any planar maximizer `q` (`2 ≤ n`, `StrictMonoOn f
(Set.Ioi 0)`) with nonempty interior convex hull admits a boundary-ordered vertex permutation
`Γ = ⟨q ∘ σ⟩` having unit-bounded edges, extreme polygon `V`, and monotone boundary
parameters `τ`. -/
theorem nondegenerate_boundary_order_unitBounded {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ}
    (hf : StrictMonoOn f (Set.Ioi 0))
    {q : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hq : IsUnitBoundedEdges q)
    (hmax : ∀ r : Polygon (EuclideanSpace ℝ (Fin 2)) n, IsUnitBoundedEdges r →
      pairEnergyWithBot f r ≤ pairEnergyWithBot f q)
    (hInt : (interior (q.hull ℝ)).Nonempty) :
    ∃ (σ : Fin n ≃ Fin n) (m : ℕ) (_ : NeZero m)
      (V : Polygon (EuclideanSpace ℝ (Fin 2)) m) (τ : Fin n → ℝ),
      V.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation ∧
      V.hull ℝ = q.hull ℝ ∧
      (∀ e : Fin m, V e ∈ Set.range (q ∘ σ)) ∧
      (∀ i : Fin n, τ i ∈ Set.Ico (0 : ℝ) m) ∧
      (∀ i : Fin n, V.boundaryParam (τ i) = q (σ i)) ∧
      (∀ p r : Fin n, p ≤ r → τ p ≤ τ r) ∧
      IsUnitBoundedEdges (⟨q ∘ σ⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) n) := by
  obtain ⟨m, V, hV, hV_hull, hV_mem⟩ := exists_strictlyPosConvex_extremePolygon_of_polygon q hInt
  have : NeZero m := ⟨by have := hV.three_le; omega⟩
  have hfront : ∀ i : Fin n, q i ∈ V.boundary ℝ := fun i ↦ by
    rw [← hV.frontier_hull_eq_boundary, hV_hull]
    exact maximizer_mem_frontier_hull hn hf hq hmax i
  have hex_t : ∀ i : Fin n, ∃ t ∈ Set.Ico (0 : ℝ) m, V.boundaryParam t = q i := fun i ↦
    V.exists_mem_Ico_boundaryParam_eq (hfront i)
  let tq : Fin n → ℝ := fun i ↦ (hex_t i).choose
  have htq_mem : ∀ i : Fin n, tq i ∈ Set.Ico (0 : ℝ) m := fun i ↦ (hex_t i).choose_spec.1
  have htq_eq : ∀ i : Fin n, V.boundaryParam (tq i) = q i := fun i ↦ (hex_t i).choose_spec.2
  obtain ⟨emb, hrng, hord⟩ := exists_sorted_emb_of_finset_card (k := n) Finset.univ (by simp) tq
  let σ : Fin n ≃ Fin n :=
    Equiv.ofBijective emb ⟨emb.injective, fun i ↦ by change i ∈ Set.range emb; rw [hrng]; simp⟩
  let Γ : Polygon (EuclideanSpace ℝ (Fin 2)) n := ⟨q ∘ σ⟩
  let τ : Fin n → ℝ := fun i ↦ tq (σ i)
  have hσ_rng : ∀ e : Fin m, V e ∈ Set.range (q ∘ σ) := fun e ↦
    let ⟨i, hi⟩ := hV_mem e; ⟨σ.symm i, by simp [hi]⟩
  refine ⟨σ, m, inferInstance, V, τ, hV, hV_hull, hσ_rng, fun i ↦ htq_mem (σ i),
    fun i ↦ htq_eq (σ i), fun p r hpr ↦ hord p r hpr, isUnitBoundedEdges_iff.mpr fun r ↦ ?_⟩
  rw [Polygon.edgeLength_def]
  by_cases heq : Γ r = Γ (finRotate n r)
  · rw [heq, dist_self]; exact zero_le_one
  · obtain ⟨e, s₁, s₂, _, hs12, _, hr1, hr2, hno_mid⟩ :=
      boundary_sorted_common_edge hn hV hσ_rng (fun i ↦ htq_mem (σ i)) (fun i ↦ htq_eq (σ i))
        (fun p p' hpp' ↦ hord p p' hpp') r heq
    exact nondegenerate_edge_adjacent_dist_le_one hn hf hq hmax hV hV_hull e hs12 hr1 hr2
      fun j a ha hpat ↦ hno_mid (σ.symm j) a ha (by simpa [Γ] using hpat)

end NondegeneratePlanar

end Papers.arxiv_2306_10488
