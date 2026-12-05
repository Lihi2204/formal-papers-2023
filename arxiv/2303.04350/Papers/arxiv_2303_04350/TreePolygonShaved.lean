module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, "Improved Bounds for Covering
   Paths and Trees in the Plane", arXiv:2303.04350, https://arxiv.org/abs/2303.04350. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04350.TreePolygon
public import Papers.arxiv_2303_04350.TreePolygonShavedBackbone
public import Papers.arxiv_2303_04350.TreePolygonShavedEdges

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shaved Enclosing Polygon Avoiding Forbidden Points (`arXiv:2303.04350`, Section 4)

This module completes the shaved offset-polygon construction for Theorem 3:

* `exists_rot2_distinctX_small` and `exists_rot2_distinctX_preserve_rightmost`: small rotations
  achieving `DistinctX` while preserving a strictly rightmost vertex.
* `shavedPoly_encloses_K`: proves `(K : Set _) ⊆ polygonInterior (shavedPoly CT SP)` by routing
  through the shifted tree backbone and leaf taps inside `(shavedPoly CT SP).boundary ℝ`ᶜ.
* `shavedPoly_avoids_F`: proves `∀ q ∈ F, q ∉ polygonClosure (shavedPoly CT SP)` using the
  `2 * δ`-thickening envelope for off-tree points and a short `+n_p` escape segment for points of
  `F` lying on shaved legs in `B`.
* `tree_enclosing_polygon_avoiding`: the rotation-invariant main theorem producing a simple
  polygon of exact size `2 * s + totalForkMultiplicity T M` enclosing `K` in its open interior
  while avoiding `F` in its closed Jordan region.
-/

public section

namespace Papers.arxiv_2303_04350

open Set
open scoped EuclideanSpace Real

/-! ### Small Rotations Preserving a Strictly Rightmost Vertex -/

section SmallRotations

/-- Any finite planar point set can be rotated by an arbitrarily small angle `θ ∈ (-ε, ε)`
(`0 < ε ≤ π / 2`) so that no two points share the same `x`-coordinate. -/
theorem exists_rot2_distinctX_small [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (P : Finset (EuclideanSpace ℝ (Fin 2))) {ε : ℝ} (hε : 0 < ε) (hε_pi : ε ≤ Real.pi / 2) :
    ∃ θ ∈ Set.Ioo (-ε) ε, DistinctX (P.image (rot2 θ)) := by
  let bad : Finset ℝ :=
    P.offDiag.image (fun pq ↦ Real.arctan ((pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1)))
  have hinf : (Set.Ioo (-ε) ε \ (bad : Set ℝ)).Infinite :=
    (Set.Ioo_infinite (by linarith)).sdiff bad.finite_toSet
  obtain ⟨θ, hθ_mem, hθ_not_bad⟩ := hinf.nonempty
  have hθ_pi : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hθ_mem.1], by linarith [hθ_mem.2]⟩
  refine ⟨θ, hθ_mem, distinctX_iff.mpr fun u hu v hv huv hx ↦ ?_⟩
  rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp hv with ⟨b, hb, rfl⟩
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ_pi
  have hdiff : Real.cos θ * (a 0 - b 0) = Real.sin θ * (a 1 - b 1) := by
    simp only [rot2_apply_zero] at hx
    linarith
  have hy_ne : a 1 - b 1 ≠ 0 := by
    intro hy0
    rw [hy0, mul_zero] at hdiff
    have hx0 : a 0 = b 0 := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hcos_pos.ne')
    exact huv (congrArg (rot2 θ) (pt_ext hx0 (sub_eq_zero.mp hy0)))
  have htan : Real.tan θ = (a 0 - b 0) / (a 1 - b 1) := by
    rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hcos_pos.ne' hy_ne]
    linarith
  have hθ_eq : θ = Real.arctan ((a 0 - b 0) / (a 1 - b 1)) := by
    rw [← htan, Real.arctan_tan hθ_pi.1 hθ_pi.2]
  have hab : a ≠ b := fun h ↦ huv (congrArg (rot2 θ) h)
  have hmem_bad : θ ∈ bad := by
    rw [hθ_eq]
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩
  exact hθ_not_bad hmem_bad

/-- Given a geometric tree `T` with a strictly rightmost vertex `v_right`, there exists a rotation
`rot2 θ` making all vertex `x`-coordinates distinct while keeping `v_right` strictly rightmost. -/
theorem exists_rot2_distinctX_preserve_rightmost {V : Type*} [Fintype V]
    (T : GeometricTree V) {v_right : V}
    (hright : ∀ u : V, u ≠ v_right → (T.pos u) 0 < (T.pos v_right) 0) :
    ∃ θ : ℝ, DistinctX (Finset.univ.image (T.map (rot2 θ)).pos) ∧
      ∀ u : V, u ≠ v_right → ((T.map (rot2 θ)).pos u) 0 < ((T.map (rot2 θ)).pos v_right) 0 := by
  classical
  let others : Finset V := Finset.univ.filter (fun u : V ↦ u ≠ v_right)
  by_cases hne : others.Nonempty
  · obtain ⟨u_g, hu_g, hmin_g⟩ :=
      Finset.exists_min_image others (fun u ↦ (T.pos v_right) 0 - (T.pos u) 0) hne
    set gap := (T.pos v_right) 0 - (T.pos u_g) 0
    have hgap_pos : 0 < gap := sub_pos.mpr (hright u_g (Finset.mem_filter.mp hu_g).2)
    obtain ⟨u_M, _, hmax_M⟩ :=
      Finset.exists_max_image others (fun u ↦ |(T.pos v_right) 1 - (T.pos u) 1|) hne
    set M := |(T.pos v_right) 1 - (T.pos u_M) 1|
    have hM_nn : 0 ≤ M := abs_nonneg _
    let ε : ℝ := min (1 / 2) (gap / (4 * (M + 1)))
    have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hgap_pos (by linarith))
    have hε_pi : ε ≤ Real.pi / 2 := (min_le_left _ _).trans (by linarith [Real.pi_gt_three])
    obtain ⟨θ, hθ_mem, hdx⟩ := exists_rot2_distinctX_small (Finset.univ.image T.pos) hε_pos hε_pi
    have hθ_abs : |θ| < ε := abs_lt.mpr hθ_mem
    have hε_half : ε ≤ 1 / 2 := min_le_left _ _
    have hε_gap : ε ≤ gap / (4 * (M + 1)) := min_le_right _ _
    have hsin_lt : |Real.sin θ| < 1 / 2 :=
      (Real.abs_sin_le_abs).trans_lt (hθ_abs.trans_le hε_half)
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ_mem.1], by linarith [hθ_mem.2]⟩
    have hcos_gt : 1 / 2 < Real.cos θ := by
      have hsq : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      have hsin_sq : Real.sin θ ^ 2 < 1 / 4 := by
        have h1 := (abs_lt.mp hsin_lt).1
        have h2 := (abs_lt.mp hsin_lt).2
        nlinarith only [h1, h2]
      nlinarith only [hsq, hsin_sq, hcos_pos]
    refine ⟨θ, ?_, fun u hu ↦ ?_⟩
    · convert hdx using 1
      ext x; simp
    · have hu_mem : u ∈ others := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
      have hdx_u : gap ≤ (T.pos v_right) 0 - (T.pos u) 0 := hmin_g u hu_mem
      have hdy_u : |(T.pos v_right) 1 - (T.pos u) 1| ≤ M := hmax_M u hu_mem
      have hsin_le : |Real.sin θ| < gap / (4 * (M + 1)) :=
        Real.abs_sin_le_abs.trans_lt (hθ_abs.trans_le hε_gap)
      have hterm1 : gap / 2 < Real.cos θ * ((T.pos v_right) 0 - (T.pos u) 0) := by
        nlinarith only [hcos_gt, hdx_u, hgap_pos]
      have hterm2 : |Real.sin θ * ((T.pos v_right) 1 - (T.pos u) 1)| < gap / 4 := by
        rw [abs_mul]
        have h1 : |Real.sin θ| * |(T.pos v_right) 1 - (T.pos u) 1| ≤ |Real.sin θ| * M :=
          mul_le_mul_of_nonneg_left hdy_u (abs_nonneg _)
        have h2 : |Real.sin θ| * M < (gap / (4 * (M + 1))) * (M + 1) := by
          have hM1 : 0 < M + 1 := by linarith
          nlinarith only [hsin_le, hM_nn, hM1, hgap_pos, abs_nonneg (Real.sin θ)]
        have h3 : (gap / (4 * (M + 1))) * (M + 1) = gap / 4 := by
          field_simp [show M + 1 ≠ 0 by linarith]
        linarith only [h1, h2, h3]
      have hdiff : ((T.map (rot2 θ)).pos v_right) 0 - ((T.map (rot2 θ)).pos u) 0 =
          Real.cos θ * ((T.pos v_right) 0 - (T.pos u) 0) -
            Real.sin θ * ((T.pos v_right) 1 - (T.pos u) 1) := by
        simp only [GeometricTree.map_pos, rot2_apply_zero]; ring
      linarith only [hdiff, hterm1, (abs_lt.mp hterm2).1, (abs_lt.mp hterm2).2, hgap_pos]
  · obtain ⟨θ, _, hdx⟩ := exists_rot2_distinctX (Finset.univ.image T.pos)
    refine ⟨θ, ?_, fun u hu ↦ ?_⟩
    · convert hdx using 1
      ext x; simp
    · exfalso
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have : u ∈ others := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
      rw [hne] at this; simp at this

end SmallRotations

/-! ### Enclosure of `K` in `polygonInterior (shavedPoly CT SP)` -/

section ShavedEnclosure

/-- Connectedness helper: if `a ∈ connectedComponentIn S x₀` and `segment ℝ a b ⊆ S`, then
`b ∈ connectedComponentIn S x₀`. -/
private lemma mem_connectedComponentIn_of_segment {S : Set (EuclideanSpace ℝ (Fin 2))}
    {x₀ a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ connectedComponentIn S x₀)
    (hseg : segment ℝ a b ⊆ S) : b ∈ connectedComponentIn S x₀ := by
  have h1 : b ∈ connectedComponentIn S a :=
    (convex_segment a b).isPreconnected.subset_connectedComponentIn (left_mem_segment ℝ a b) hseg
      (right_mem_segment ℝ a b)
  rwa [← connectedComponentIn_eq ha] at h1

/-- If `K ⊆ T.pointSet`, the rightmost vertex `G.v₀` lies off every shaved leg segment `S_p`
(`p ∈ B`), and every point `z ∈ K` not coinciding with a tree vertex `T.pos v` is at distance
`≥ 2 * R` from `T.pos v`, then `(K : Set _) ⊆ polygonInterior (shavedPoly CT SP)`. -/
theorem shavedPoly_encloses_K {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {s m : ℕ} {M : Fin s → TreeSegment V}
    (CT : CornerTour T m) {hnc : T.IsNoncrossing} (hmin : IsMinimalSegmentPartition T M)
    (hs : 2 ≤ s) {G : TreeGeomConsts T CT} {B : Finset (V × V)}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} {spec : ShavedLegSpec T B K F} {R : ℝ}
    (SP : ShavedParams CT hnc G spec R)
    (hv₀_not_B : ∀ p ∈ B, T.pos G.v₀ ∉ segment ℝ (T.pos p.1) (T.pos p.2))
    (hcov : T.Covers K)
    (hKV_sep : ∀ z ∈ K, ∀ v : V, z ≠ T.pos v → 2 * R ≤ ‖z - T.pos v‖) :
    (K : Set (EuclideanSpace ℝ (Fin 2))) ⊆ polygonInterior (shavedPoly CT SP) := by
  classical
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  set poly := shavedPoly CT SP
  set complBd : Set (EuclideanSpace ℝ (Fin 2)) := (poly.boundary ℝ)ᶜ
  -- Helper bounds on `SP.P.η` and `SP.P.δ`:
  have hη_lt_δ : SP.P.η < SP.P.δ / 2 := by
    have hM1 : 1 ≤ 2 / G.c_gap := by rw [one_le_div G.hc_gap]; exact G.hc_gap_le
    have hε_le : SP.P.ε ≤ SP.P.δ / 4 := by
      have h1 := mul_le_mul_of_nonneg_right hM1 SP.P.hε_pos.le
      linarith only [h1, SP.P.hε_miter]
    linarith only [SP.P.hη_eps, hε_le, SP.P.hδ_pos]
  have hδ_lt_dv : 16 * SP.P.δ ≤ G.d_vert := by
    have h1 := SP.P.hδ_sin
    have h2 : G.d_vert * G.s_sin ≤ G.d_vert * 1 :=
      mul_le_mul_of_nonneg_left G.hs_sin_le G.hd_vert.le
    linarith only [h1, h2]
  -- Every vertex of `T` has at least one neighbor (since `2 ≤ s` implies `T` has edges and is
  -- connected):
  have hM_part := ((isMinimalSegmentPartition_iff T M).mp hmin).1
  have hex_edge : ∃ a b : V, T.graph.Adj a b := by
    obtain ⟨e, he⟩ := (((isSegmentPartition_iff T M).mp hM_part).1 ⟨0, by omega⟩).2.2.1
    induction e using Sym2.ind with
    | _ a b =>
      exact ⟨a, b, (SimpleGraph.mem_edgeSet ..).mp
        ((((isSegmentPartition_iff T M).mp hM_part).1 ⟨0, by omega⟩).2.1 he)⟩
  have hex_nbr : ∀ u : V, ∃ w : V, T.graph.Adj u w := by
    intro u
    obtain ⟨a, b, hab⟩ := hex_edge
    have hne : ∃ v : V, v ≠ u := by
      by_cases hua : a = u
      · exact ⟨b, hua ▸ hab.ne'⟩
      · exact ⟨a, hua⟩
    obtain ⟨v, hvu⟩ := hne
    obtain ⟨p⟩ := hnc_raw.1.connected u v
    cases p with
    | nil => exact (hvu rfl).elim
    | @cons _ w _ huw _ => exact ⟨w, huw⟩
  -- Per-vertex anchor point `anchor u`: shifted by `2 e₁ (-n_p)` if `u` lies on a leg `p ∈ B`.
  let anchor : V → EuclideanSpace ℝ (Fin 2) := fun u ↦
    if h : ∃ p ∈ B, T.pos u ∈ segment ℝ (T.pos p.1) (T.pos p.2) then
      let p := h.choose
      T.pos u + (2 * SP.e₁) • (rot90 (unitDir (T.pos p.1) (T.pos p.2)))
    else T.pos u
  have hanchor_leg : ∀ {u : V} {p : V × V}, p ∈ B →
      T.pos u ∈ segment ℝ (T.pos p.1) (T.pos p.2) →
      anchor u = T.pos u + (2 * SP.e₁) • (rot90 (unitDir (T.pos p.1) (T.pos p.2))) := by
    intro u p hp hu_leg
    have hex : ∃ q ∈ B, T.pos u ∈ segment ℝ (T.pos q.1) (T.pos q.2) := ⟨p, hp, hu_leg⟩
    dsimp only [anchor]
    simp only [hex, ↓reduceDIte]
    have hEq : hex.choose = p := by
      by_contra hne
      exact Set.disjoint_left.mp (spec.hB_disj hex.choose hex.choose_spec.1 p hp hne)
        hex.choose_spec.2 hu_leg
    rw [hEq]
  have hanchor_off : ∀ {u : V}, (∀ p ∈ B, T.pos u ∉ segment ℝ (T.pos p.1) (T.pos p.2)) →
      anchor u = T.pos u := by
    intro u hoff
    dsimp only [anchor]
    split_ifs with h
    · exact (let ⟨p, hp, hm⟩ := h; hoff p hp hm).elim
    · rfl
  -- Helper: if `u ∈ S_p` and `w ∉ S_p` (`T.graph.Adj u w`), `u` is not a leaf and
  -- `cross2 u_p (unitDir u w) ≠ 0`.
  have hoff_leg_not_leaf : ∀ {p : V × V}, p ∈ B → ∀ {u w : V}, T.graph.Adj u w →
      T.pos u ∈ segment ℝ (T.pos p.1) (T.pos p.2) →
      T.pos w ∉ segment ℝ (T.pos p.1) (T.pos p.2) →
      ¬ IsLeafVertex T u := by
    intro p hp u w huw hu_leg hw_not hlf
    obtain ⟨hp_ne, ⟨w_l, hpl, huniq_l⟩, ⟨w₁, w₂, hw₁, hw₂, hw12⟩, hseg_sub⟩ := spec.hB_struct p hp
    have hp_pos_ne : T.pos p.1 ≠ T.pos p.2 := fun h ↦ hp_ne (hnc_raw.2.1 h)
    have hu_eq2 : u = p.2 := by
      by_contra hne2
      have hne1 : u ≠ p.1 := fun hEq ↦ by
        obtain ⟨w₀, _, huniq⟩ := (isLeafVertex_iff T u).mp hlf
        rw [hEq] at huniq
        exact hw12 ((huniq w₁ hw₁).trans (huniq w₂ hw₂).symm)
      have hu_op : T.pos u ∈ openSegment ℝ (T.pos p.1) (T.pos p.2) := by
        rw [openSegment_eq_segment_sdiff hp_pos_ne]
        exact ⟨hu_leg, fun h ↦ h.elim (fun h ↦ hne1 (hnc_raw.2.1 h)) (fun h ↦ hne2 (hnc_raw.2.1 h))⟩
      exact not_isLeafVertex_of_mem_openSegment hnc hp_pos_ne hseg_sub hu_op hlf
    obtain ⟨w₀, hpw₀, hw₀_dir⟩ :=
      exists_leg_nbr_toward hnc hp_ne.symm (by rwa [segment_symm])
        (left_mem_segment ℝ _ _) hp_ne.symm
    have hw_eq : w = w₀ := by
      have h1 : T.graph.Adj p.2 w := hu_eq2 ▸ huw
      exact (huniq_l w h1).trans (huniq_l w₀ hpw₀).symm
    -- `w₀` lies on `segment p.1 p.2` because `unitDir p.2 w₀ = unitDir p.2 p.1`:
    have hw₀_leg : T.pos w₀ ∈ segment ℝ (T.pos p.1) (T.pos p.2) := by
      have hLp_pos : 0 < ‖T.pos p.2 - T.pos p.1‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr hp_pos_ne.symm)
      have hdw_pos : 0 < ‖T.pos w₀ - T.pos p.2‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦ hpw₀.ne' (hnc_raw.2.1 h)))
      set lam := ‖T.pos w₀ - T.pos p.2‖ / ‖T.pos p.2 - T.pos p.1‖
      have hlam_pos : 0 < lam := div_pos hdw_pos hLp_pos
      have hw₀_expr : T.pos w₀ = lam • T.pos p.1 + (1 - lam) • T.pos p.2 := by
        have h2 : T.pos w₀ - T.pos p.2 = lam • (T.pos p.1 - T.pos p.2) := by
          conv_lhs => rw [sub_eq_norm_smul_unitDir (T.pos p.2) (T.pos w₀)]
          conv_rhs => rw [sub_eq_norm_smul_unitDir (T.pos p.2) (T.pos p.1)]
          rw [hw₀_dir, smul_smul, norm_sub_rev (T.pos p.1) (T.pos p.2)]
          congr 1; exact (div_mul_cancel₀ _ hLp_pos.ne').symm
        have h3 : T.pos w₀ = T.pos p.2 + (T.pos w₀ - T.pos p.2) := by abel
        rw [h3, h2]; module
      have hlam_le : lam ≤ 1 := by
        by_contra hgt; push Not at hgt
        have hp1_op : T.pos p.1 ∈ openSegment ℝ (T.pos p.2) (T.pos w₀) := by
          refine ⟨1 - 1 / lam, 1 / lam, by rw [sub_pos, div_lt_one hlam_pos]; exact hgt,
            div_pos one_pos hlam_pos, by ring, ?_⟩
          rw [hw₀_expr]
          have hinv : (1 / lam) * lam = 1 := div_mul_cancel₀ 1 hlam_pos.ne'
          apply pt_ext <;>
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            linear_combination (T.pos p.1 _ - T.pos p.2 _) * hinv
        exact noncrossing_pos_notMem_openSegment hnc hpw₀ hp1_op
      exact ⟨lam, 1 - lam, hlam_pos.le, by linarith, by ring, hw₀_expr.symm⟩
    exact hw_not (hw_eq ▸ hw₀_leg)
  -- Per-directed-edge trim distance `trimDist u w` and point `trimPt u w`:
  let trimDist : V → V → ℝ := fun u w ↦
    if h : ∃ p ∈ B, T.pos u ∈ segment ℝ (T.pos p.1) (T.pos p.2) ∧
        0 < inner ℝ (unitDir (T.pos u) (T.pos w)) (rot90 (unitDir (T.pos p.1) (T.pos p.2))) then
      let p := h.choose
      (2 * SP.e₁) /
        inner ℝ (unitDir (T.pos u) (T.pos w)) (rot90 (unitDir (T.pos p.1) (T.pos p.2)))
    else 0
  let trimPt : V → V → EuclideanSpace ℝ (Fin 2) := fun u w ↦
    T.pos u + trimDist u w • unitDir (T.pos u) (T.pos w)
  have htrimDist_bounds : ∀ {u w : V}, T.graph.Adj u w →
      0 ≤ trimDist u w ∧ trimDist u w ≤ SP.P.η / 8 := by
    intro u w huw
    dsimp only [trimDist]
    split_ifs with h
    · set p := h.choose
      obtain ⟨hp, hu_leg, hpos⟩ := h.choose_spec
      have hcr_eq : inner ℝ (unitDir (T.pos u) (T.pos w))
        (rot90 (unitDir (T.pos p.1) (T.pos p.2))) =
          cross2 (unitDir (T.pos p.1) (T.pos p.2)) (unitDir (T.pos u) (T.pos w)) := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
          star_trivial, rot90_zero, rot90_one, cross2_eq]; ring
      have hcr_pos : 0 < cross2 (unitDir (T.pos p.1) (T.pos p.2)) (unitDir (T.pos u) (T.pos w)) :=
        by linarith
      have h1 := SP.hη_leg_edge_sin p hp u w huw hu_leg hcr_pos.ne'
      rw [abs_of_pos hcr_pos] at h1
      refine ⟨(div_pos (by linarith [SP.he₁_pos]) hpos).le, ?_⟩
      rw [div_le_iff₀ hpos, hcr_eq]
      linarith only [h1, SP.hη_leg_pos p hp]
    · exact ⟨le_rfl, by linarith [SP.P.hη_pos]⟩
  -- For any non-leg edge `u—w`, the trimmed middle segment `segment (trimPt u w) (trimPt w u)` is
  -- disjoint from `poly.boundary ℝ`!
  have hmid_sub_compl : ∀ {u w : V}, T.graph.Adj u w →
      (∀ p ∈ B, ¬ (T.pos u ∈ segment ℝ (T.pos p.1) (T.pos p.2) ∧
        T.pos w ∈ segment ℝ (T.pos p.1) (T.pos p.2))) →
      segment ℝ (trimPt u w) (trimPt w u) ⊆ complBd := by
    intro u w huw hnot_leg z hz_mid
    set L := ‖T.pos w - T.pos u‖
    set d_uw := unitDir (T.pos u) (T.pos w)
    have huw_ne : T.pos u ≠ T.pos w := fun h ↦ huw.ne (hnc_raw.2.1 h)
    have hduw_n : ‖d_uw‖ = 1 := norm_unitDir huw_ne
    have hL_ge : G.d_vert ≤ L := G.hvert w u huw.ne'
    have hL_pos : 0 < L := lt_of_lt_of_le G.hd_vert hL_ge
    have htu := htrimDist_bounds huw
    have htw := htrimDist_bounds huw.symm
    have hsum_lt : trimDist u w + trimDist w u < L := by
      linarith only [htu.2, htw.2, hη_lt_δ, hδ_lt_dv, hL_ge, SP.P.hδ_pos]
    rcases hz_mid with ⟨a₀, b₀, ha₀, hb₀, hab₀, rfl⟩
    have hba : T.pos w - T.pos u = L • d_uw := sub_eq_norm_smul_unitDir _ _
    have hdwu : unitDir (T.pos w) (T.pos u) = -d_uw := unitDir_symm _ _
    set t_z := a₀ * trimDist u w + b₀ * (L - trimDist w u)
    have htz_ge_u : trimDist u w ≤ t_z := by
      have h1 : a₀ * trimDist u w + b₀ * trimDist u w = trimDist u w := by
        rw [← add_mul, hab₀, one_mul]
      have h2 : b₀ * trimDist u w ≤ b₀ * (L - trimDist w u) :=
        mul_le_mul_of_nonneg_left (by linarith only [hsum_lt]) hb₀
      linarith only [h1, h2]
    have htz_le_w : t_z ≤ L - trimDist w u := by
      have h1 : a₀ * (L - trimDist w u) + b₀ * (L - trimDist w u) = L - trimDist w u := by
        rw [← add_mul, hab₀, one_mul]
      have h2 : a₀ * trimDist u w ≤ a₀ * (L - trimDist w u) :=
        mul_le_mul_of_nonneg_left (by linarith only [hsum_lt]) ha₀
      linarith only [h1, h2]
    have htz_nn : 0 ≤ t_z := htu.1.trans htz_ge_u
    have htz_le_L : t_z ≤ L := htz_le_w.trans (by linarith only [htw.1])
    have hz_disp_u : a₀ • trimPt u w + b₀ • trimPt w u - T.pos u = t_z • d_uw := by
      have htw_eq : trimPt w u = T.pos u + (L - trimDist w u) • d_uw := by
        dsimp only [trimPt]; rw [hdwu, smul_neg]
        have h1 : T.pos w = T.pos u + L • d_uw := by rw [← hba]; abel
        rw [h1]; module
      rw [htw_eq]; dsimp only [trimPt, t_z]
      calc a₀ • (T.pos u + trimDist u w • d_uw) + b₀ • (T.pos u + (L - trimDist w u) • d_uw) -
            T.pos u
          = (a₀ + b₀) • T.pos u + (a₀ * trimDist u w + b₀ * (L - trimDist w u)) • d_uw -
              T.pos u := by module
        _ = _ := by rw [hab₀, one_smul, add_sub_cancel_left]
    have hz_disp_w : a₀ • trimPt u w + b₀ • trimPt w u - T.pos w = (L - t_z) • (-d_uw) := by
      have h1 : a₀ • trimPt u w + b₀ • trimPt w u - T.pos w =
          (a₀ • trimPt u w + b₀ • trimPt w u - T.pos u) - (T.pos w - T.pos u) := by abel
      rw [h1, hz_disp_u, hba]; module
    have hz_seg : a₀ • trimPt u w + b₀ • trimPt w u ∈ segment ℝ (T.pos u) (T.pos w) := by
      refine ⟨1 - t_z / L, t_z / L,
        by rw [sub_nonneg, div_le_one hL_pos]; exact htz_le_L,
        div_nonneg htz_nn hL_pos.le, by ring, ?_⟩
      have h1 : (1 - t_z / L) • T.pos u + (t_z / L) • T.pos w =
          T.pos u + (t_z / L) • (T.pos w - T.pos u) := by module
      rw [h1, hba, smul_smul, div_mul_cancel₀ t_z hL_pos.ne', ← hz_disp_u]; abel
    refine shavedPoly_notMem_boundary_of_nonLeg_edge CT hmin hs SP huw hnot_leg hz_seg ?_ ?_
    · intro p hp hu_leg hpos
      have hex : ∃ q ∈ B, T.pos u ∈ segment ℝ (T.pos q.1) (T.pos q.2) ∧
          0 < inner ℝ d_uw (rot90 (unitDir (T.pos q.1) (T.pos q.2))) := ⟨p, hp, hu_leg, hpos⟩
      have htd_eq : trimDist u w =
          (2 * SP.e₁) / inner ℝ d_uw (rot90 (unitDir (T.pos p.1) (T.pos p.2))) := by
        dsimp only [trimDist, d_uw] at hex ⊢; simp only [hex, ↓reduceDIte]
        have hEq : hex.choose = p := by
          by_contra hne
          exact Set.disjoint_left.mp (spec.hB_disj hex.choose hex.choose_spec.1 p hp hne)
            hex.choose_spec.2.1 hu_leg
        rw [hEq]
      rw [hz_disp_u, real_inner_smul_left]
      have hmul := mul_le_mul_of_nonneg_right htz_ge_u hpos.le
      rw [htd_eq, div_mul_cancel₀ _ hpos.ne'] at hmul
      exact hmul
    · intro p hp hw_leg hpos
      have hex : ∃ q ∈ B, T.pos w ∈ segment ℝ (T.pos q.1) (T.pos q.2) ∧
          0 < inner ℝ (unitDir (T.pos w) (T.pos u)) (rot90 (unitDir (T.pos q.1) (T.pos q.2))) :=
        ⟨p, hp, hw_leg, hpos⟩
      have htd_eq : trimDist w u = (2 * SP.e₁) /
          inner ℝ (unitDir (T.pos w) (T.pos u)) (rot90 (unitDir (T.pos p.1) (T.pos p.2))) := by
        dsimp only [trimDist]; simp only [hex, ↓reduceDIte]
        have hEq : hex.choose = p := by
          by_contra hne
          exact Set.disjoint_left.mp (spec.hB_disj hex.choose hex.choose_spec.1 p hp hne)
            hex.choose_spec.2.1 hw_leg
        rw [hEq]
      rw [hz_disp_w, ← hdwu, real_inner_smul_left]
      have hmul := mul_le_mul_of_nonneg_right (show trimDist w u ≤
        L - t_z by linarith only [htz_le_w])
        hpos.le
      rw [htd_eq, div_mul_cancel₀ _ hpos.ne'] at hmul
      exact hmul
  -- For any non-leg edge `u—w`, the connector `segment (anchor u) (trimPt u w)` is disjoint from
  -- `poly.boundary ℝ`!
  have hconn_sub_compl : ∀ {u w : V}, T.graph.Adj u w →
      (∀ p ∈ B, ¬ (T.pos u ∈ segment ℝ (T.pos p.1) (T.pos p.2) ∧
        T.pos w ∈ segment ℝ (T.pos p.1) (T.pos p.2))) →
      segment ℝ (anchor u) (trimPt u w) ⊆ complBd := by
    intro u w huw hnot_leg
    by_cases huB : ∃ p ∈ B, T.pos u ∈ segment ℝ (T.pos p.1) (T.pos p.2)
    · obtain ⟨p, hp, hu_leg⟩ := huB
      have hw_not : T.pos w ∉ segment ℝ (T.pos p.1) (T.pos p.2) :=
        fun hw ↦ hnot_leg p hp ⟨hu_leg, hw⟩
      have hu_nl : ¬ IsLeafVertex T u := hoff_leg_not_leaf hp huw hu_leg hw_not
      have hcr_ne : cross2 (unitDir (T.pos p.1) (T.pos p.2)) (unitDir (T.pos u) (T.pos w)) ≠ 0 :=
        cross2_leg_ne_zero_of_not_mem hnc spec hp huw hu_nl hu_leg hw_not
      have hcr_eq : inner ℝ (unitDir (T.pos u) (T.pos w))
        (rot90 (unitDir (T.pos p.1) (T.pos p.2))) =
          cross2 (unitDir (T.pos p.1) (T.pos p.2)) (unitDir (T.pos u) (T.pos w)) := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
          star_trivial, rot90_zero, rot90_one, cross2_eq]; ring
      have ha_eq : anchor u = T.pos u + (2 * SP.e₁) • (rot90 (unitDir (T.pos p.1) (T.pos p.2))) :=
        hanchor_leg hp hu_leg
      rcases lt_or_gt_of_ne hcr_ne with hcr_neg | hcr_pos
      · have hpos_n : 0 < inner ℝ (unitDir (T.pos u) (T.pos w))
            (-rot90 (unitDir (T.pos p.1) (T.pos p.2))) := by
          rw [inner_neg_right, hcr_eq]; linarith
        have htd0 : trimDist u w = 0 := by
          dsimp only [trimDist]
          split_ifs with h
          · exfalso
            obtain ⟨q, hq, hu_q, hq_pos⟩ := h
            have hEq : q = p := by
              by_contra hne
              exact Set.disjoint_left.mp (spec.hB_disj q hq p hp hne) hu_q hu_leg
            rw [hEq, hcr_eq] at hq_pos; linarith
          · rfl
        have htp_eq : trimPt u w = T.pos u := by dsimp only [trimPt]; rw [htd0, zero_smul, add_zero]
        rw [ha_eq, htp_eq, segment_symm]
        have hdisj := shavedPoly_disjoint_pos_tap CT hmin hs SP hp huw hu_leg hpos_n
        simpa only [neg_neg] using hdisj.subset_compl_right
      · have hneg_n : 0 < inner ℝ (unitDir (T.pos u) (T.pos w))
            (rot90 (unitDir (T.pos p.1) (T.pos p.2))) := by linarith
        have hex : ∃ q ∈ B, T.pos u ∈ segment ℝ (T.pos q.1) (T.pos q.2) ∧
            0 < inner ℝ (unitDir (T.pos u) (T.pos w))
              (rot90 (unitDir (T.pos q.1) (T.pos q.2))) := ⟨p, hp, hu_leg, hneg_n⟩
        have htd_eq : trimDist u w = (2 * SP.e₁) /
            inner ℝ (unitDir (T.pos u) (T.pos w)) (rot90 (unitDir (T.pos p.1) (T.pos p.2))) := by
          dsimp only [trimDist]; simp only [hex, ↓reduceDIte]
          have hEq : hex.choose = p := by
            by_contra hne
            exact Set.disjoint_left.mp (spec.hB_disj hex.choose hex.choose_spec.1 p hp hne)
              hex.choose_spec.2.1 hu_leg
          rw [hEq]
        rw [ha_eq]; dsimp only [trimPt]; rw [htd_eq]
        have hdisj := shavedPoly_disjoint_neg_bridge CT hmin hs SP hp huw hu_leg hneg_n
        simpa only [neg_neg] using hdisj.subset_compl_right
    · push Not at huB
      have ha_eq : anchor u = T.pos u := hanchor_off huB
      have htd0 : trimDist u w = 0 := by
        dsimp only [trimDist]
        split_ifs with h
        · exact (let ⟨p, hp, hm, _⟩ := h; huB p hp hm).elim
        · rfl
      have htp_eq : trimPt u w = T.pos u := by dsimp only [trimPt]; rw [htd0, zero_smul, add_zero]
      rw [ha_eq, htp_eq, segment_same]
      intro z hz
      rw [Set.mem_singleton_iff] at hz; subst hz
      exact hmid_sub_compl huw hnot_leg (htp_eq ▸ left_mem_segment ℝ _ _)
  -- Step 1: `T.pos G.v₀ ∉ poly.boundary ℝ` and `T.pos G.v₀ ∈ TauCeti.filledHull (poly.boundary ℝ)`.
  have hv₀_not_bd : T.pos G.v₀ ∉ poly.boundary ℝ := by
    obtain ⟨w₀, hw₀⟩ := hex_nbr G.v₀
    have hnot_leg : ∀ p ∈ B, ¬ (T.pos G.v₀ ∈ segment ℝ (T.pos p.1) (T.pos p.2) ∧
        T.pos w₀ ∈ segment ℝ (T.pos p.1) (T.pos p.2)) := fun p hp h ↦ hv₀_not_B p hp h.1
    have hmem := hconn_sub_compl hw₀ hnot_leg (left_mem_segment ℝ _ _)
    rwa [hanchor_off hv₀_not_B] at hmem
  have hv₀_hull : T.pos G.v₀ ∈ TauCeti.filledHull (poly.boundary ℝ) :=
    shavedPoly_rightmost_mem_filledHull CT hmin hs SP hv₀_not_B hv₀_not_bd
  -- Step 2: Every vertex's `anchor u` lies in `connectedComponentIn complBd (T.pos G.v₀)`!
  have hanchor_step : ∀ {u w : V}, T.graph.Adj u w →
      anchor u ∈ connectedComponentIn complBd (T.pos G.v₀) →
      anchor w ∈ connectedComponentIn complBd (T.pos G.v₀) := by
    intro u w huw hu_comp
    by_cases hleg : ∃ p ∈ B, T.pos u ∈ segment ℝ (T.pos p.1) (T.pos p.2) ∧
        T.pos w ∈ segment ℝ (T.pos p.1) (T.pos p.2)
    · obtain ⟨p, hp, hu_leg, hw_leg⟩ := hleg
      set n_p := -rot90 (unitDir (T.pos p.1) (T.pos p.2))
      have hdisj := shavedPoly_disjoint_leg_backbone CT hmin hs SP hp
      have hsub_bb : segment ℝ (T.pos p.1 + (2 * SP.e₁) • (-n_p))
          (T.pos p.2 + (2 * SP.e₁) • (-n_p)) ⊆ complBd := hdisj.subset_compl_right
      have hmem_shift : ∀ {v : V}, T.pos v ∈ segment ℝ (T.pos p.1) (T.pos p.2) →
          anchor v ∈ segment ℝ (T.pos p.1 + (2 * SP.e₁) • (-n_p))
            (T.pos p.2 + (2 * SP.e₁) • (-n_p)) := by
        intro v hv_leg
        rw [hanchor_leg hp hv_leg]
        rcases hv_leg with ⟨a, b, ha, hb, hab, hveq⟩
        refine ⟨a, b, ha, hb, hab, ?_⟩
        have hnn : -n_p = rot90 (unitDir (T.pos p.1) (T.pos p.2)) := by
          dsimp only [n_p]; exact neg_neg _
        rw [hnn, ← hveq]
        calc a • (T.pos p.1 + (2 * SP.e₁) • rot90 (unitDir (T.pos p.1) (T.pos p.2))) +
              b • (T.pos p.2 + (2 * SP.e₁) • rot90 (unitDir (T.pos p.1) (T.pos p.2)))
            = (a • T.pos p.1 + b • T.pos p.2) +
                (a + b) • ((2 * SP.e₁) • rot90 (unitDir (T.pos p.1) (T.pos p.2))) := by module
          _ = _ := by rw [hab, one_smul]
      have hseg_uw : segment ℝ (anchor u) (anchor w) ⊆ complBd :=
        ((convex_segment _ _).segment_subset (hmem_shift hu_leg) (hmem_shift hw_leg)).trans hsub_bb
      exact mem_connectedComponentIn_of_segment hu_comp hseg_uw
    · have hnot_leg : ∀ p ∈ B, ¬ (T.pos u ∈ segment ℝ (T.pos p.1) (T.pos p.2) ∧
          T.pos w ∈ segment ℝ (T.pos p.1) (T.pos p.2)) := fun p hp h ↦ hleg ⟨p, hp, h⟩
      have h1 : trimPt u w ∈ connectedComponentIn complBd (T.pos G.v₀) :=
        mem_connectedComponentIn_of_segment hu_comp (hconn_sub_compl huw hnot_leg)
      have h2 : trimPt w u ∈ connectedComponentIn complBd (T.pos G.v₀) :=
        mem_connectedComponentIn_of_segment h1 (hmid_sub_compl huw hnot_leg)
      have hleg_symm : ∀ p ∈ B, ¬ (T.pos w ∈ segment ℝ (T.pos p.1) (T.pos p.2) ∧
          T.pos u ∈ segment ℝ (T.pos p.1) (T.pos p.2)) := fun p hp h ↦ hnot_leg p hp ⟨h.2, h.1⟩
      exact mem_connectedComponentIn_of_segment h2
        (segment_symm ℝ (anchor w) (trimPt w u) ▸ hconn_sub_compl huw.symm hleg_symm)
  have hanchor_comp_fwd : ∀ {x y : V} (walk : T.graph.Walk x y),
      anchor x ∈ connectedComponentIn complBd (T.pos G.v₀) →
      anchor y ∈ connectedComponentIn complBd (T.pos G.v₀) := by
    intro x y walk
    induction walk with
    | nil => exact id
    | @cons a b c hab _ ih => intro ha; exact ih (hanchor_step hab ha)
  have hanchor_all : ∀ u : V, anchor u ∈ connectedComponentIn complBd (T.pos G.v₀) := by
    intro u
    obtain ⟨walk⟩ := hnc_raw.1.connected G.v₀ u
    exact hanchor_comp_fwd walk
      (by rw [hanchor_off hv₀_not_B]; exact mem_connectedComponentIn hv₀_not_bd)
  -- Step 3: Every `z ∈ K` lies in `connectedComponentIn complBd (T.pos G.v₀)`!
  intro z hzK
  have hzT : z ∈ T.pointSet := (GeometricTree.covers_iff T K).mp hcov hzK
  obtain ⟨u, w, huw, hz_seg⟩ : ∃ u w : V, T.graph.Adj u w ∧ z ∈ segment ℝ (T.pos u) (T.pos w) := by
    rw [GeometricTree.mem_pointSet_iff] at hzT
    rcases hzT with ⟨u, rfl⟩ | ⟨u, w, huw, hz_seg⟩
    · obtain ⟨w, huw⟩ := hex_nbr u
      exact ⟨u, w, huw, left_mem_segment ℝ _ _⟩
    · exact ⟨u, w, huw, hz_seg⟩
  have hz_comp : z ∈ connectedComponentIn complBd (T.pos G.v₀) := by
    by_cases hleg : ∃ p ∈ B, T.pos u ∈ segment ℝ (T.pos p.1) (T.pos p.2) ∧
        T.pos w ∈ segment ℝ (T.pos p.1) (T.pos p.2)
    · obtain ⟨p, hp, hu_leg, hw_leg⟩ := hleg
      have hz_leg : z ∈ segment ℝ (T.pos p.1) (T.pos p.2) :=
        (convex_segment _ _).segment_subset hu_leg hw_leg hz_seg
      have hz_eq2 : z = T.pos p.2 := spec.hB_noK p hp z hzK hz_leg
      have htap := shavedPoly_disjoint_leaf_tap CT hmin hs SP hp
      have hanchor_p2 : anchor p.2 =
          T.pos p.2 + (2 * SP.e₁) • (rot90 (unitDir (T.pos p.1) (T.pos p.2))) :=
        hanchor_leg hp (right_mem_segment ℝ _ _)
      have htap_sub : segment ℝ (anchor p.2) (T.pos p.2) ⊆ complBd := by
        rw [hanchor_p2, segment_symm]
        simpa only [neg_neg] using htap.subset_compl_right
      rw [hz_eq2]
      exact mem_connectedComponentIn_of_segment (hanchor_all p.2) htap_sub
    · have hnot_leg : ∀ p ∈ B, ¬ (T.pos u ∈ segment ℝ (T.pos p.1) (T.pos p.2) ∧
          T.pos w ∈ segment ℝ (T.pos p.1) (T.pos p.2)) := fun p hp h ↦ hleg ⟨p, hp, h⟩
      -- Show `z ∈ segment ℝ (trimPt u w) (trimPt w u)`!
      set L := ‖T.pos w - T.pos u‖
      set d_uw := unitDir (T.pos u) (T.pos w)
      have huw_ne : T.pos u ≠ T.pos w := fun h ↦ huw.ne (hnc_raw.2.1 h)
      have hL_ge : G.d_vert ≤ L := G.hvert w u huw.ne'
      have hL_pos : 0 < L := lt_of_lt_of_le G.hd_vert hL_ge
      have htu := htrimDist_bounds huw
      have htw := htrimDist_bounds huw.symm
      have hsum_lt : trimDist u w + trimDist w u < L := by
        linarith only [htu.2, htw.2, hη_lt_δ, hδ_lt_dv, hL_ge, SP.P.hδ_pos]
      rcases hz_seg with ⟨a₀, b₀, ha₀, hb₀, hab₀, hzeq⟩
      set s_z := b₀ * L
      have hsz_nn : 0 ≤ s_z := mul_nonneg hb₀ hL_pos.le
      have hsz_le_L : s_z ≤ L := by nlinarith only [hb₀, ha₀, hab₀, hL_pos]
      have hba : T.pos w - T.pos u = L • d_uw := sub_eq_norm_smul_unitDir _ _
      have hz_disp : z - T.pos u = s_z • d_uw := by
        rw [← hzeq, show a₀ = 1 - b₀ by linarith, show s_z = b₀ * L from rfl, ← smul_smul, ← hba]
        module
      have hz_norm_u : ‖z - T.pos u‖ = s_z := by
        rw [hz_disp, norm_smul, norm_unitDir huw_ne, mul_one, Real.norm_of_nonneg hsz_nn]
      have hz_norm_w : ‖z - T.pos w‖ = L - s_z := by
        have h1 : z - T.pos w = (-(L - s_z)) • d_uw := by
          have : z - T.pos w = (z - T.pos u) - (T.pos w - T.pos u) := by abel
          rw [this, hz_disp, hba]; module
        rw [h1, norm_smul, norm_unitDir huw_ne, mul_one, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (by linarith only [hsz_le_L])]
      have htu_le_sz : trimDist u w ≤ s_z := by
        by_cases htu0 : trimDist u w = 0
        · rw [htu0]; exact hsz_nn
        · have hzu_ne : z ≠ T.pos u := by
            intro hEq
            have hex : ∃ p ∈ B, T.pos u ∈ segment ℝ (T.pos p.1) (T.pos p.2) ∧
                0 < inner ℝ d_uw (rot90 (unitDir (T.pos p.1) (T.pos p.2))) := by
              by_contra hnot; apply htu0
              dsimp only [trimDist, d_uw] at hnot ⊢; simp only [hnot, ↓reduceDIte]
            obtain ⟨p, hp, hu_leg, _⟩ := hex
            have hu_eq2 : T.pos u = T.pos p.2 := spec.hB_noK p hp (T.pos u) (hEq ▸ hzK) hu_leg
            have hu_nl : ¬ IsLeafVertex T u :=
              hoff_leg_not_leaf hp huw hu_leg (fun hw ↦ hnot_leg p hp ⟨hu_leg, hw⟩)
            obtain ⟨_, ⟨w_l, hpl, huniq_l⟩, _, _⟩ := spec.hB_struct p hp
            exact hu_nl ((hnc_raw.2.1 hu_eq2).symm ▸ (isLeafVertex_iff T p.2).mpr ⟨w_l, hpl,
              huniq_l⟩)
          have hsep_u := hKV_sep z hzK u hzu_ne
          rw [hz_norm_u] at hsep_u
          linarith only [htu.2, hη_lt_δ, SP.P.hδ_R, hsep_u, SP.P.hδ_pos]
      have htw_le_sz : trimDist w u ≤ L - s_z := by
        by_cases htw0 : trimDist w u = 0
        · rw [htw0]; linarith only [hsz_le_L]
        · have hzw_ne : z ≠ T.pos w := by
            intro hEq
            have hex : ∃ p ∈ B, T.pos w ∈ segment ℝ (T.pos p.1) (T.pos p.2) ∧
                0 < inner ℝ (unitDir (T.pos w) (T.pos u))
                  (rot90 (unitDir (T.pos p.1) (T.pos p.2))) := by
              by_contra hnot; apply htw0; dsimp only [trimDist]; simp only [hnot, ↓reduceDIte]
            obtain ⟨p, hp, hw_leg, _⟩ := hex
            have hw_eq2 : T.pos w = T.pos p.2 := spec.hB_noK p hp (T.pos w) (hEq ▸ hzK) hw_leg
            have hw_nl : ¬ IsLeafVertex T w :=
              hoff_leg_not_leaf hp huw.symm hw_leg (fun hu ↦ hnot_leg p hp ⟨hu, hw_leg⟩)
            obtain ⟨_, ⟨w_l, hpl, huniq_l⟩, _, _⟩ := spec.hB_struct p hp
            exact hw_nl ((hnc_raw.2.1 hw_eq2).symm ▸ (isLeafVertex_iff T p.2).mpr ⟨w_l, hpl,
              huniq_l⟩)
          have hsep_w := hKV_sep z hzK w hzw_ne
          rw [hz_norm_w] at hsep_w
          linarith only [htw.2, hη_lt_δ, SP.P.hδ_R, hsep_w, SP.P.hδ_pos]
      have hz_mid : z ∈ segment ℝ (trimPt u w) (trimPt w u) := by
        set D := L - trimDist u w - trimDist w u
        have hD_pos : 0 < D := by dsimp only [D]; linarith only [hsum_lt]
        set lam := (s_z - trimDist u w) / D
        have hlam0 : 0 ≤ lam := div_nonneg (by linarith only [htu_le_sz]) hD_pos.le
        have hlam1 : lam ≤ 1 :=
          (div_le_one hD_pos).mpr (by dsimp only [D]; linarith only [htw_le_sz])
        refine ⟨1 - lam, lam, by linarith only [hlam1], hlam0, by ring, ?_⟩
        have hdwu : unitDir (T.pos w) (T.pos u) = -d_uw := unitDir_symm _ _
        have htw_eq : trimPt w u = T.pos u + (L - trimDist w u) • d_uw := by
          dsimp only [trimPt]; rw [hdwu, smul_neg]
          have h1 : T.pos w = T.pos u + L • d_uw := by rw [← hba]; abel
          rw [h1]; module
        have hmul : lam * D = s_z - trimDist u w := div_mul_cancel₀ _ hD_pos.ne'
        have hz_eq' : z = T.pos u + s_z • d_uw := by rw [← hz_disp]; abel
        rw [htw_eq, hz_eq']; dsimp only [trimPt]
        have hcomb : (1 - lam) • (T.pos u + trimDist u w • d_uw) +
            lam • (T.pos u + (L - trimDist w u) • d_uw) =
            T.pos u + (trimDist u w + lam * D) • d_uw := by
          dsimp only [D]; module
        rw [hcomb, hmul, add_sub_cancel]
      have ht_comp : trimPt u w ∈ connectedComponentIn complBd (T.pos G.v₀) :=
        mem_connectedComponentIn_of_segment (hanchor_all u) (hconn_sub_compl huw hnot_leg)
      have hseg_z : segment ℝ (trimPt u w) z ⊆ complBd :=
        ((convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hz_mid).trans
          (hmid_sub_compl huw hnot_leg)
      exact mem_connectedComponentIn_of_segment ht_comp hseg_z
  -- Step 4: Conclude `z ∈ polygonInterior poly` from `hz_comp` and `hv₀_hull`!
  rw [polygonInterior_eq]
  have hz_not_bd : z ∉ poly.boundary ℝ := connectedComponentIn_subset complBd (T.pos G.v₀) hz_comp
  refine ⟨?_, hz_not_bd⟩
  rw [TauCeti.mem_filledHull_iff] at hv₀_hull ⊢
  rw [← connectedComponentIn_eq hz_comp]
  exact hv₀_hull

end ShavedEnclosure

/-! ### Avoidance of `F` by `polygonClosure (shavedPoly CT SP)` -/

section ShavedAvoidance

/-- Under the quantitative separation hypotheses on `F` relative to `R`, every forbidden point
`q ∈ F` lies strictly outside `polygonClosure (shavedPoly CT SP)`. -/
theorem shavedPoly_avoids_F {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {s m : ℕ} {M : Fin s → TreeSegment V}
    (CT : CornerTour T m) {hnc : T.IsNoncrossing} (hmin : IsMinimalSegmentPartition T M)
    (hs : 2 ≤ s) {G : TreeGeomConsts T CT} {B : Finset (V × V)}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} {spec : ShavedLegSpec T B K F} {R : ℝ}
    (SP : ShavedParams CT hnc G spec R)
    (hFT_off : ∀ q ∈ F, q ∉ T.pointSet → ∀ y ∈ T.pointSet, 2 * R ≤ ‖q - y‖)
    (hFB_other : ∀ p ∈ B, ∀ q ∈ F, q ∈ openSegment ℝ (T.pos p.1) (T.pos p.2) →
      ∀ u w : V, T.graph.Adj u w →
        ¬ (T.pos u ∈ segment ℝ (T.pos p.1) (T.pos p.2) ∧
           T.pos w ∈ segment ℝ (T.pos p.1) (T.pos p.2)) →
        ∀ y ∈ segment ℝ (T.pos u) (T.pos w), 6 * R ≤ ‖q - y‖)
    (hFV : ∀ q ∈ F, ∀ v : V, 16 * R ≤ ‖q - T.pos v‖) :
    ∀ q ∈ F, q ∉ polygonClosure (shavedPoly CT SP) := by
  classical
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  set poly := shavedPoly CT SP
  have hbd_thick : poly.boundary ℝ ⊆ closedThickening (2 * SP.P.δ) T.pointSet := by
    intro z hz
    rcases Set.mem_iUnion.mp hz with ⟨i, hzi⟩
    obtain ⟨y, hy, hzy⟩ :=
      mem_closedThickening_iff.mp (shavedPoly_edge_subset_thickening CT SP i hzi)
    refine mem_closedThickening_iff.mpr ⟨y, ?_, hzy⟩
    rw [CT.chainSeg_eq_biUnion hnc i] at hy
    simp only [Set.mem_iUnion, exists_prop] at hy
    rcases hy with ⟨r, _, hyr⟩
    exact T.segment_subset_pointSet (CT.chainDart i r).2 hyr
  have hfh_eq : TauCeti.filledHull (closedThickening (2 * SP.P.δ) T.pointSet) =
      closedThickening (2 * SP.P.δ) T.pointSet :=
    filledHull_closedThickening_tree_eq_self hnc (by linarith [SP.P.hδ_pos])
      (fun e₁ he₁ e₂ he₂ hdj x hx y hy ↦ by
        have hsep := G.hsep e₁ he₁ e₂ he₂ hdj x hx y hy
        linarith only [hsep, SP.P.hδ_sep, SP.P.hδ_pos])
  have hclos_thick : polygonClosure poly ⊆ closedThickening (2 * SP.P.δ) T.pointSet := by
    rw [polygonClosure_eq]
    exact (TauCeti.filledHull_mono hbd_thick).trans_eq hfh_eq
  intro q hq
  by_cases hqT : q ∈ T.pointSet
  · obtain ⟨p, hp, hq_op⟩ := spec.hF_only_B q hq hqT
    obtain ⟨hp_ne, ⟨w_l, hpl, huniq_l⟩, ⟨w₁, w₂, hw₁, hw₂, hw12⟩, hseg_sub⟩ := spec.hB_struct p hp
    have hp_pos_ne : T.pos p.1 ≠ T.pos p.2 := fun h ↦ hp_ne (hnc_raw.2.1 h)
    set u_p := unitDir (T.pos p.1) (T.pos p.2)
    set n_p := -rot90 u_p
    set L_p := ‖T.pos p.2 - T.pos p.1‖
    have hu_n : ‖u_p‖ = 1 := norm_unitDir hp_pos_ne
    have hn_n : ‖n_p‖ = 1 := by rw [show n_p = -rot90 u_p from rfl, norm_neg, norm_rot90, hu_n]
    have hun : inner ℝ u_p n_p = 0 := by
      rw [show n_p = -rot90 u_p from rfl, inner_neg_right, inner_self_rot90, neg_zero]
    have hnn : inner ℝ n_p n_p = 1 := by rw [real_inner_self_eq_norm_sq, hn_n, one_pow]
    have hq_seg : q ∈ segment ℝ (T.pos p.1) (T.pos p.2) := openSegment_subset_segment ℝ _ _ hq_op
    have hq_n0 : inner ℝ (q - T.pos p.1) n_p = 0 := by
      rcases hq_seg with ⟨a₀, b₀, _, _, hab₀, hqeq⟩
      have hba : T.pos p.2 - T.pos p.1 = L_p • u_p := sub_eq_norm_smul_unitDir _ _
      have h1 : q - T.pos p.1 = (b₀ * L_p) • u_p := by
        rw [← hqeq, show a₀ = 1 - b₀ by linarith, ← smul_smul, ← hba]; module
      rw [h1, real_inner_smul_left, hun, mul_zero]
    have hq_x_le : inner ℝ (q - T.pos p.1) u_p ≤ L_p := by
      rcases hq_seg with ⟨a₀, b₀, ha₀, hb₀, hab₀, hqeq⟩
      have hba : T.pos p.2 - T.pos p.1 = L_p • u_p := sub_eq_norm_smul_unitDir _ _
      have h1 : q - T.pos p.1 = (b₀ * L_p) • u_p := by
        rw [← hqeq, show a₀ = 1 - b₀ by linarith, ← smul_smul, ← hba]; module
      rw [h1, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_n, one_pow, mul_one]
      nlinarith only [ha₀, hb₀, hab₀, norm_nonneg (T.pos p.2 - T.pos p.1)]
    set q_far := q + (3 * SP.P.δ) • n_p
    -- 1. `q_far` lies outside `closedThickening (2 * SP.P.δ) T.pointSet`, hence outside
    -- `polygonClosure poly`:
    have hqfar_out : q_far ∉ closedThickening (2 * SP.P.δ) T.pointSet := by
      intro hmem
      obtain ⟨y, hyT, hdy⟩ := mem_closedThickening_iff.mp hmem
      have hfq_norm : ‖q_far - q‖ = 3 * SP.P.δ := by
        rw [show q_far - q = (3 * SP.P.δ) • n_p by dsimp only [q_far]; abel, norm_smul, hn_n,
          mul_one, Real.norm_of_nonneg (by linarith [SP.P.hδ_pos])]
      rw [GeometricTree.mem_pointSet_iff] at hyT
      rcases hyT with ⟨v, rfl⟩ | ⟨u, w, huw, hy_seg⟩
      · have hfv := hFV q hq v
        have htri : ‖q - T.pos v‖ ≤ ‖q_far - q‖ + ‖q_far - T.pos v‖ := by
          have : q - T.pos v = (q_far - T.pos v) - (q_far - q) := by abel
          rw [this]; linarith [norm_sub_le (q_far - T.pos v) (q_far - q)]
        linarith only [hfv, htri, hfq_norm, hdy, SP.P.hδ_R, SP.P.hδ_pos]
      · by_cases hleg : T.pos u ∈ segment ℝ (T.pos p.1) (T.pos p.2) ∧
            T.pos w ∈ segment ℝ (T.pos p.1) (T.pos p.2)
        · have hy_leg : y ∈ segment ℝ (T.pos p.1) (T.pos p.2) :=
            (convex_segment _ _).segment_subset hleg.1 hleg.2 hy_seg
          have hy_n0 : inner ℝ (y - T.pos p.1) n_p = 0 := by
            rcases hy_leg with ⟨a₀, b₀, _, _, hab₀, hyeq⟩
            have hba : T.pos p.2 - T.pos p.1 = L_p • u_p := sub_eq_norm_smul_unitDir _ _
            have h1 : y - T.pos p.1 = (b₀ * L_p) • u_p := by
              rw [← hyeq, show a₀ = 1 - b₀ by linarith, ← smul_smul, ← hba]; module
            rw [h1, real_inner_smul_left, hun, mul_zero]
          have hinner : inner ℝ (q_far - y) n_p = 3 * SP.P.δ := by
            have h1 : q_far - y = (3 * SP.P.δ) • n_p + (q - T.pos p.1) - (y - T.pos p.1) := by
              dsimp only [q_far]; abel
            rw [h1, inner_sub_left, inner_add_left, real_inner_smul_left, hnn, mul_one, hq_n0,
              hy_n0, add_zero, sub_zero]
          have hle := abs_real_inner_le_norm (q_far - y) n_p
          rw [hn_n, mul_one, hinner, abs_of_pos (by linarith [SP.P.hδ_pos])] at hle
          linarith only [hle, hdy, SP.P.hδ_pos]
        · have hoth := hFB_other p hp q hq hq_op u w huw hleg y hy_seg
          have htri : ‖q - y‖ ≤ ‖q_far - q‖ + ‖q_far - y‖ := by
            have : q - y = (q_far - y) - (q_far - q) := by abel
            rw [this]; linarith [norm_sub_le (q_far - y) (q_far - q)]
          linarith only [hoth, htri, hfq_norm, hdy, SP.P.hδ_R, SP.P.hδ_pos]
    -- 2. The escape segment `segment ℝ q q_far` is disjoint from `poly.boundary ℝ`!
    have hray_disj : segment ℝ q q_far ⊆ (poly.boundary ℝ)ᶜ := by
      intro z hz_ray hz_bd
      rcases hz_ray with ⟨a₀, b₀, ha₀, hb₀, hab₀, rfl⟩
      set t := b₀ * (3 * SP.P.δ)
      have ht_nn : 0 ≤ t := mul_nonneg hb₀ (by linarith [SP.P.hδ_pos])
      have ht_le : t ≤ 3 * SP.P.δ := by nlinarith only [ha₀, hb₀, hab₀, SP.P.hδ_pos]
      set z := a₀ • q + b₀ • q_far
      have hz_eq : z = q + t • n_p := by
        dsimp only [z, q_far, t]
        calc a₀ • q + b₀ • (q + (3 * SP.P.δ) • n_p)
            = (a₀ + b₀) • q + (b₀ * (3 * SP.P.δ)) • n_p := by module
          _ = _ := by rw [hab₀, one_smul]
      have hzq_norm : ‖z - q‖ = t := by
        rw [hz_eq, add_sub_cancel_left, norm_smul, hn_n, mul_one, Real.norm_of_nonneg ht_nn]
      have hz_x_eq : inner ℝ (z - T.pos p.1) u_p = inner ℝ (q - T.pos p.1) u_p := by
        rw [hz_eq, show q + t • n_p - T.pos p.1 = (q - T.pos p.1) + t • n_p by abel,
          inner_add_left, real_inner_smul_left, real_inner_comm u_p n_p, hun, mul_zero, add_zero]
      have hz_n_eq : inner ℝ (z - T.pos p.1) n_p = t := by
        rw [hz_eq, show q + t • n_p - T.pos p.1 = (q - T.pos p.1) + t • n_p by abel,
          inner_add_left, hq_n0, zero_add, real_inner_smul_left, hnn, mul_one]
      rcases Set.mem_iUnion.mp hz_bd with ⟨k, hzk⟩
      obtain ⟨yk, hyk, hzyk⟩ :=
        mem_closedThickening_iff.mp (shavedPoly_edge_subset_thickening CT SP k hzk)
      rw [CT.chainSeg_eq_biUnion hnc k] at hyk
      simp only [Set.mem_iUnion, exists_prop] at hyk
      obtain ⟨rk, hrk, hyk_r⟩ := hyk
      set dk := CT.chainDart k rk
      by_cases hleg_k : T.pos dk.1.1 ∈ segment ℝ (T.pos p.1) (T.pos p.2) ∧
          T.pos dk.1.2 ∈ segment ℝ (T.pos p.1) (T.pos p.2)
      · have hsub_k := chainSeg_subset_leg_of_dart CT hnc spec hp k rk
          (Finset.mem_Icc.mp hrk).1 (Finset.mem_Icc.mp hrk).2 hleg_k.1 hleg_k.2
        by_cases hsh_k : IsShavedChain CT B k
        · obtain ⟨p', hp', hsh_p'⟩ := hsh_k
          have hp_eq : p' = p := by
            by_contra hne
            exact Set.disjoint_left.mp (spec.hB_disj p' hp' p hp hne)
              (hsh_p'.1 (left_mem_segment ℝ _ _)) (hsub_k (left_mem_segment ℝ _ _))
          rcases hp_eq.symm with rfl
          by_cases hve2 : CT.vert (finRotate m k) = p.2
          · have hkeq : k = (finRotate m).symm (legLeafCorner CT hnc spec p hp) := by
              have h1 := eq_legLeafCorner_of_vert CT hnc spec hp hve2
              rw [← h1, Equiv.symm_apply_apply]
            have hneg := shavedPoly_fwd_leg_avoidF_height_neg CT hmin hs SP hp hq hq_op
              (hkeq ▸ hzk) hz_x_eq
            rw [show -rot90 (unitDir (T.pos p.1) (T.pos p.2)) = n_p from rfl, hz_n_eq] at hneg
            linarith only [hneg, ht_nn]
          · -- Neither endpoint of `k` is a leaf vertex, so both lie at height `-SP.e₁`!
            have hnl_of_leg : ∀ v : V, T.pos v ∈ segment ℝ (T.pos p.1) (T.pos p.2) →
                v ≠ p.2 → ¬ IsLeafVertex T v := by
              intro v hv_in hne2 hlf
              have hne1 : v ≠ p.1 := fun hEq ↦ by
                obtain ⟨w, _, huniq⟩ := (isLeafVertex_iff T _).mp hlf
                rw [hEq] at huniq; exact hw12 ((huniq w₁ hw₁).trans (huniq w₂ hw₂).symm)
              have hv_op : T.pos v ∈ openSegment ℝ (T.pos p.1) (T.pos p.2) := by
                rw [openSegment_eq_segment_sdiff hp_pos_ne]
                exact ⟨hv_in, fun h ↦ h.elim (fun h ↦ hne1 (hnc_raw.2.1 h))
                  (fun h ↦ hne2 (hnc_raw.2.1 h))⟩
              exact not_isLeafVertex_of_mem_openSegment hnc hp_pos_ne hseg_sub hv_op hlf
            have hvs_ne2 : CT.vert k ≠ p.2 := fun hEq ↦
              (leg_leaf_chains_spec CT hnc spec hp hEq).2.2.2.2.1 ⟨p, hp, hsh_p'⟩
            have hnl_s : ¬ IsLeafVertex T (CT.vert k) :=
              hnl_of_leg _ (hsub_k (left_mem_segment ℝ _ _)) hvs_ne2
            have hnl_e : ¬ IsLeafVertex T (CT.vert (finRotate m k)) :=
              hnl_of_leg _ (hsub_k (right_mem_segment ℝ _ _)) hve2
            have hsc := ((shavedPoly_start_coords CT hmin hs SP k).2.2 hnl_s).2.1 ⟨p, hp, hsh_p'⟩
            have hec := ((shavedPoly_end_coords CT hmin hs SP k).2.2 hnl_e).2.1 ⟨p, hp, hsh_p'⟩
            have hnk : CT.rightNormal k = n_p := by rw [CornerTour.rightNormal_eq, hsh_p'.2]
            rw [hnk] at hsc hec
            have hshift : inner ℝ (z - T.pos (CT.vert k)) n_p = inner ℝ (z - T.pos p.1) n_p := by
              rcases hsub_k (left_mem_segment ℝ _ _) with ⟨s₁, t₁, _, _, hst₁, hveq⟩
              have hba : T.pos p.2 - T.pos p.1 = L_p • u_p := sub_eq_norm_smul_unitDir _ _
              have h1 : T.pos (CT.vert k) - T.pos p.1 = (t₁ * L_p) • u_p := by
                rw [← hveq, show s₁ = 1 - t₁ by linarith, ← smul_smul, ← hba]; module
              have h0 : inner ℝ (T.pos (CT.vert k) - T.pos p.1) n_p = 0 := by
                rw [h1, real_inner_smul_left, hun, mul_zero]
              have : z - T.pos (CT.vert k) =
                  (z - T.pos p.1) - (T.pos (CT.vert k) - T.pos p.1) := by abel
              rw [this, inner_sub_left, h0, sub_zero]
            rw [Polygon.edgeSet, affineSegment_eq_segment] at hzk
            rcases hzk with ⟨s₀, t₀, hs₀, ht₀, hst₀, hzeq'⟩
            have hcomb : z - T.pos (CT.vert k) =
                s₀ • (poly k - T.pos (CT.vert k)) +
                t₀ • (poly (finRotate m k) - T.pos (CT.vert k)) := by
              rw [← hzeq']
              calc s₀ • poly k + t₀ • poly (finRotate m k) - T.pos (CT.vert k)
                  = s₀ • poly k + t₀ • poly (finRotate m k) - (s₀ + t₀) • T.pos (CT.vert k) := by
                      rw [hst₀, one_smul]
                _ = _ := by module
            have hz_neg : inner ℝ (z - T.pos (CT.vert k)) n_p = -SP.e₁ := by
              rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left, hsc, hec,
                ← add_mul, hst₀, one_mul]
            rw [hshift, hz_n_eq] at hz_neg
            linarith only [hz_neg, ht_nn, SP.he₁_pos]
        · have hgt := shavedPoly_return_leg_height_gt CT hmin hs SP hp hsub_k hsh_k hzk
            (hz_x_eq ▸ hq_x_le)
          have h1 : inner ℝ (z - T.pos p.1) (rot90 u_p) = -t := by
            rw [show rot90 u_p = -n_p by dsimp only [n_p]; exact (neg_neg _).symm,
              inner_neg_right, hz_n_eq]
          linarith only [hgt, h1, ht_nn, SP.he₁_pos]
      · have hoth := hFB_other p hp q hq hq_op dk.1.1 dk.1.2 dk.2 hleg_k yk hyk_r
        have htri : ‖q - yk‖ ≤ ‖z - q‖ + ‖z - yk‖ := by
          have : q - yk = (z - yk) - (z - q) := by abel
          rw [this]; linarith [norm_sub_le (z - yk) (z - q)]
        linarith only [hoth, htri, hzq_norm, ht_le, hzyk, SP.P.hδ_R, SP.P.hδ_pos]
    -- 3. `q_far ∉ TauCeti.filledHull (poly.boundary ℝ)` propagates along `segment q q_far` to `q`:
    intro hq_clos
    have hqfar_not_hull : q_far ∉ TauCeti.filledHull (poly.boundary ℝ) :=
      fun h ↦ hqfar_out (hclos_thick (polygonClosure_eq poly ▸ h))
    have hqfar_comp : q_far ∈ connectedComponentIn (poly.boundary ℝ)ᶜ q :=
      (convex_segment q q_far).isPreconnected.subset_connectedComponentIn
        (left_mem_segment ℝ q q_far) hray_disj (right_mem_segment ℝ q q_far)
    rw [polygonClosure_eq, TauCeti.mem_filledHull_iff] at hq_clos
    rw [TauCeti.mem_filledHull_iff] at hqfar_not_hull
    rw [connectedComponentIn_eq hqfar_comp] at hq_clos
    exact hqfar_not_hull hq_clos
  · intro hq_clos
    obtain ⟨y, hyT, hdy⟩ := mem_closedThickening_iff.mp (hclos_thick hq_clos)
    have hsep := hFT_off q hq hqT y hyT
    linarith only [hsep, hdy, SP.P.hδ_R, SP.P.hδ_pos]

end ShavedAvoidance

/-! ### Rotation Equivariance of `ShavedLegSpec` and Main Theorem -/

section MainShavedTheorem

/-- Transport a `ShavedLegSpec T B K F` across any planar rotation `rot2 θ`. -/
theorem shavedLegSpec_map_rot2 {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {B : Finset (V × V)}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} (spec : ShavedLegSpec T B K F) (θ : ℝ) :
    ShavedLegSpec (T.map (rot2 θ)) B (K.image (rot2 θ)) (F.image (rot2 θ)) := by
  classical
  let e := rot2 θ
  have himg_seg : ∀ a b : EuclideanSpace ℝ (Fin 2),
      segment ℝ (e a) (e b) = e '' segment ℝ a b := fun a b ↦
    (image_segment ℝ e.toAffineEquiv.toAffineMap a b).symm
  have himg_op : ∀ a b : EuclideanSpace ℝ (Fin 2),
      openSegment ℝ (e a) (e b) = e '' openSegment ℝ a b := fun a b ↦
    (image_openSegment ℝ e.toAffineEquiv.toAffineMap a b).symm
  have hpt : (T.map e).pointSet = e '' T.pointSet :=
    GeometricTree.pointSet_map_affine e.toAffineEquiv.toAffineMap T
  refine {
    hB_struct := fun p hp ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := spec.hB_struct p hp
      refine ⟨h1, ?_, ?_, ?_⟩
      · simpa only [GeometricTree.map_graph] using h2
      · simpa only [GeometricTree.map_graph] using h3
      · simp only [GeometricTree.map_pos]
        rw [himg_seg, hpt]; exact Set.image_mono h4
    hB_disj := fun p₁ hp₁ p₂ hp₂ hne ↦ by
      simp only [GeometricTree.map_pos]
      rw [himg_seg, himg_seg]
      exact Set.disjoint_image_of_injective e.injective (spec.hB_disj p₁ hp₁ p₂ hp₂ hne)
    hB_leafK := fun p hp ↦ by
      simp only [GeometricTree.map_pos]
      exact Finset.mem_image_of_mem e (spec.hB_leafK p hp)
    hB_noK := fun p hp z hz hz_seg ↦ by
      rcases Finset.mem_image.mp hz with ⟨z₀, hz₀, rfl⟩
      simp only [GeometricTree.map_pos] at hz_seg ⊢
      rw [himg_seg] at hz_seg
      rcases hz_seg with ⟨w, hw, hweq⟩
      have hzw : z₀ = w := e.injective hweq.symm
      exact congrArg e (spec.hB_noK p hp z₀ hz₀ (hzw ▸ hw))
    hB_noncol := fun p hp w hw hw_not ↦ by
      simp only [GeometricTree.map_graph, GeometricTree.map_pos] at hw hw_not ⊢
      have hw_not' : T.pos w ∉ segment ℝ (T.pos p.1) (T.pos p.2) := fun hm ↦
        hw_not (by rw [himg_seg]; exact Set.mem_image_of_mem e hm)
      rw [orient2_rot2]
      exact spec.hB_noncol p hp w hw hw_not'
    hF_no_vert := fun q hq u hu ↦ by
      rcases Finset.mem_image.mp hq with ⟨q₀, hq₀, rfl⟩
      simp only [GeometricTree.map_pos] at hu
      exact spec.hF_no_vert q₀ hq₀ u (e.injective hu)
    hF_only_B := fun q hq hqT ↦ by
      rcases Finset.mem_image.mp hq with ⟨q₀, hq₀, rfl⟩
      rw [hpt] at hqT
      rcases hqT with ⟨y, hy, hyeq⟩
      have hqy : q₀ = y := e.injective hyeq.symm
      obtain ⟨p, hp, hq₀_op⟩ := spec.hF_only_B q₀ hq₀ (hqy ▸ hy)
      refine ⟨p, hp, ?_⟩
      simp only [GeometricTree.map_pos]
      rw [himg_op]; exact Set.mem_image_of_mem e hq₀_op
    hKF_disj := by
      rw [Finset.disjoint_left]
      intro z hzK hzF
      rcases Finset.mem_image.mp hzK with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hzF with ⟨b, hb, hba⟩
      exact Finset.disjoint_left.mp spec.hKF_disj ha (e.injective hba ▸ hb)
  }

/-- **Shaved Enclosing Polygon Theorem (`arXiv:2303.04350`, Section 4)**:
Given a finite noncrossing geometric tree `T` with a minimal segment partition `M` of `s ≥ 2`
segments, a `ShavedLegSpec T B K F`, `T.Covers K`, and a strictly rightmost vertex `v_right`
lying off every shaved leg segment `S_p` (`p ∈ B`), there exists a simple planar polygon `poly` of
exact size `2 * s + totalForkMultiplicity T M` whose open Jordan interior encloses `K` and whose
closed Jordan region avoids every point of `F`. -/
theorem tree_enclosing_polygon_avoiding {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {s : ℕ} {M : Fin s → TreeSegment V}
    (hnc : T.IsNoncrossing) (hmin : IsMinimalSegmentPartition T M) (hs : 2 ≤ s)
    {B : Finset (V × V)} {K F : Finset (EuclideanSpace ℝ (Fin 2))}
    (spec : ShavedLegSpec T B K F) (hcov : T.Covers K)
    {v_right : V} (hright : ∀ u : V, u ≠ v_right → (T.pos u) 0 < (T.pos v_right) 0)
    (hright_not_B : ∀ p ∈ B, T.pos v_right ∉ segment ℝ (T.pos p.1) (T.pos p.2)) :
    ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) (2 * s + totalForkMultiplicity T M),
      poly.IsSimple ℝ ∧
      (K : Set (EuclideanSpace ℝ (Fin 2))) ⊆ polygonInterior poly ∧
      ∀ q ∈ F, q ∉ polygonClosure poly := by
  classical
  -- Step 1: Rotate by a small angle `θ` making all vertex `x`-coordinates distinct while keeping
  -- `v_right` strictly rightmost:
  obtain ⟨θ, hdx', hright'⟩ := exists_rot2_distinctX_preserve_rightmost T hright
  let e := rot2 θ
  let T' : GeometricTree V := T.map e
  let K' : Finset (EuclideanSpace ℝ (Fin 2)) := K.image e
  let F' : Finset (EuclideanSpace ℝ (Fin 2)) := F.image e
  have hnc' : T'.IsNoncrossing := hnc.map_affine e.toAffineEquiv.toAffineMap e.injective
  have hnc'_raw := (GeometricTree.isNoncrossing_iff T').mp hnc'
  have hmin' : IsMinimalSegmentPartition T' M := (isMinimalSegmentPartition_map_rot2 θ).mpr hmin
  have hM'_part := ((isMinimalSegmentPartition_iff T' M).mp hmin').1
  have htf' : totalForkMultiplicity T' M = totalForkMultiplicity T M :=
    totalForkMultiplicity_map_rot2 ((isMinimalSegmentPartition_iff T M).mp hmin).1 θ
  have spec' : ShavedLegSpec T' B K' F' := shavedLegSpec_map_rot2 spec θ
  have hcov' : T'.Covers K' := by
    rw [GeometricTree.covers_iff]
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨z₀, hz₀, rfl⟩
    have hpt' : T'.pointSet = e '' T.pointSet :=
      GeometricTree.pointSet_map_affine e.toAffineEquiv.toAffineMap T
    rw [hpt']
    exact Set.mem_image_of_mem e ((GeometricTree.covers_iff T K).mp hcov hz₀)
  have hright'_not_B : ∀ p ∈ B, T'.pos v_right ∉ segment ℝ (T'.pos p.1) (T'.pos p.2) := by
    intro p hp hm
    simp only [T', GeometricTree.map_pos] at hm
    have himg : segment ℝ (e (T.pos p.1)) (e (T.pos p.2)) =
        e '' segment ℝ (T.pos p.1) (T.pos p.2) :=
      (image_segment ℝ e.toAffineEquiv.toAffineMap (T.pos p.1) (T.pos p.2)).symm
    rw [himg] at hm
    rcases hm with ⟨y, hy, hyeq⟩
    exact hright_not_B p hp (e.injective hyeq ▸ hy)
  -- Step 2: Build `CT` and `G` on `T'`, and identify `G.v₀ = v_right`:
  obtain ⟨e₀, he₀⟩ := (((isSegmentPartition_iff T' M).mp hM'_part).1 ⟨0, by omega⟩).2.2.1
  have ⟨d₀⟩ : Nonempty (TreeDart T') := by
    induction e₀ using Sym2.ind with
    | _ u v =>
      exact ⟨⟨(u, v), (SimpleGraph.mem_edgeSet ..).mp
        ((((isSegmentPartition_iff T' M).mp hM'_part).1 ⟨0, by omega⟩).2.1 he₀)⟩⟩
  obtain ⟨CT'⟩ := exists_cornerTour hnc' d₀
  have hcard_eq : Nat.card { d : TreeDart T' // IsCornerDart T' d } =
      2 * s + totalForkMultiplicity T' M := card_cornerDarts_eq hnc' hmin'
  let CT : CornerTour T' (2 * s + totalForkMultiplicity T M) :=
    (hcard_eq.trans (by rw [htf'])) ▸ CT'
  obtain ⟨G⟩ := exists_treeGeomConsts CT hnc' hdx' ⟨v_right⟩
  have hGv₀_eq : G.v₀ = v_right := by
    by_contra hne
    have h1 := G.hv₀_max v_right (Ne.symm hne)
    have h2 := hright' G.v₀ hne
    linarith
  have hv₀_not_B : ∀ p ∈ B, T'.pos G.v₀ ∉ segment ℝ (T'.pos p.1) (T'.pos p.2) :=
    hGv₀_eq.symm ▸ hright'_not_B
  -- Step 3: Extract the 4 positive separation constants on `(T', K', F')`:
  -- (3a) `d_FV > 0`:
  have ⟨d_FV, hd_FV_pos, hd_FV⟩ :
      ∃ d : ℝ, 0 < d ∧ ∀ q ∈ F', ∀ v : V, d ≤ ‖q - T'.pos v‖ := by
    let S := F' ×ˢ (Finset.univ : Finset V)
    by_cases hne : S.Nonempty
    · obtain ⟨p₀, hp₀, hmin_p⟩ := Finset.exists_min_image S (fun p ↦ ‖p.1 - T'.pos p.2‖) hne
      have hpos : 0 < ‖p₀.1 - T'.pos p₀.2‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦
          spec'.hF_no_vert p₀.1 (Finset.mem_product.mp hp₀).1 p₀.2 h.symm))
      exact ⟨_, hpos, fun q hq v ↦ hmin_p (q, v) (Finset.mem_product.mpr ⟨hq, Finset.mem_univ _⟩)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, zero_lt_one, fun q hq v ↦ ?_⟩
      have : (q, v) ∈ S := Finset.mem_product.mpr ⟨hq, Finset.mem_univ _⟩
      rw [hne] at this; simp at this
  -- (3b) `d_FT_off > 0`:
  have ⟨d_FT_off, hd_FT_pos, hd_FT⟩ :
      ∃ d : ℝ, 0 < d ∧ ∀ q ∈ F', q ∉ T'.pointSet → ∀ y ∈ T'.pointSet, d ≤ ‖q - y‖ := by
    let F_off : Finset (EuclideanSpace ℝ (Fin 2)) := F'.filter (fun q ↦ q ∉ T'.pointSet)
    have hper : ∀ q ∈ F_off, ∃ d : ℝ, 0 < d ∧ ∀ y ∈ T'.pointSet, d ≤ ‖q - y‖ := by
      intro q hq
      have hcomp : IsCompact T'.pointSet := isCompact_tree_pointSet T'
      have hneT : T'.pointSet.Nonempty := ⟨T'.pos v_right, T'.pos_mem_pointSet v_right⟩
      have hcont : ContinuousOn (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖q - y‖) T'.pointSet :=
        (continuous_const.sub continuous_id).norm.continuousOn
      obtain ⟨y₀, hy₀, hy₀_min⟩ := hcomp.exists_isMinOn hneT hcont
      have hpos : 0 < ‖q - y₀‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦ (Finset.mem_filter.mp hq).2 (h ▸ hy₀)))
      exact ⟨‖q - y₀‖, hpos, fun y hy ↦ hy₀_min hy⟩
    by_cases hne : F_off.Nonempty
    · choose f hf_pos hf_le using hper
      let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ if hq : q ∈ F_off then f q hq else 1
      obtain ⟨q₀, hq₀, hq₀_min⟩ := Finset.exists_min_image F_off g hne
      have hpos : 0 < g q₀ := by simp [g, hq₀, hf_pos q₀ hq₀]
      refine ⟨g q₀, hpos, fun q hq hq_off y hy ↦ ?_⟩
      have hq_mem : q ∈ F_off := Finset.mem_filter.mpr ⟨hq, hq_off⟩
      exact (hq₀_min q hq_mem).trans
        (by simp only [g, hq_mem, ↓reduceDIte]; exact hf_le q hq_mem y hy)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, zero_lt_one, fun q hq hq_off _ _ ↦ ?_⟩
      have : q ∈ F_off := Finset.mem_filter.mpr ⟨hq, hq_off⟩
      rw [hne] at this; simp at this
  -- (3c) `d_FB_other > 0`:
  have ⟨d_FB_other, hd_FB_pos, hd_FB⟩ :
      ∃ d : ℝ, 0 < d ∧ ∀ p ∈ B, ∀ q ∈ F', q ∈ openSegment ℝ (T'.pos p.1) (T'.pos p.2) →
        ∀ u w : V, T'.graph.Adj u w →
          ¬ (T'.pos u ∈ segment ℝ (T'.pos p.1) (T'.pos p.2) ∧
             T'.pos w ∈ segment ℝ (T'.pos p.1) (T'.pos p.2)) →
          ∀ y ∈ segment ℝ (T'.pos u) (T'.pos w), d ≤ ‖q - y‖ := by
    let Tuples : Finset ((V × V) × EuclideanSpace ℝ (Fin 2) × V × V) :=
      (B ×ˢ (F' ×ˢ (Finset.univ ×ˢ Finset.univ))).filter (fun t ↦
        t.2.1 ∈ openSegment ℝ (T'.pos t.1.1) (T'.pos t.1.2) ∧
        T'.graph.Adj t.2.2.1 t.2.2.2 ∧
        ¬ (T'.pos t.2.2.1 ∈ segment ℝ (T'.pos t.1.1) (T'.pos t.1.2) ∧
           T'.pos t.2.2.2 ∈ segment ℝ (T'.pos t.1.1) (T'.pos t.1.2)))
    have hper : ∀ t ∈ Tuples,
        ∃ d : ℝ, 0 < d ∧ ∀ y ∈ segment ℝ (T'.pos t.2.2.1) (T'.pos t.2.2.2), d ≤ ‖t.2.1 - y‖ := by
      intro t ht
      obtain ⟨hprod, hq_op, huw, hnot_leg⟩ := Finset.mem_filter.mp ht
      have hp : t.1 ∈ B := (Finset.mem_product.mp hprod).1
      have hq : t.2.1 ∈ F' := (Finset.mem_product.mp (Finset.mem_product.mp hprod).2).1
      have hq_not_seg : t.2.1 ∉ segment ℝ (T'.pos t.2.2.1) (T'.pos t.2.2.2) := by
        intro hq_uw
        obtain ⟨a, b, hab, ha_p, hb_p, hq_ab⟩ :=
          exists_leg_edge_mem CT hnc' spec' hp (openSegment_subset_segment ℝ _ _ hq_op)
        have hne_e : s(a, b) ≠ s(t.2.2.1, t.2.2.2) := by
          intro hEq
          have hu_p : T'.pos t.2.2.1 ∈ segment ℝ (T'.pos t.1.1) (T'.pos t.1.2) := by
            rcases Sym2.mem_iff.mp (hEq ▸ Sym2.mem_mk_left t.2.2.1 t.2.2.2) with h | h <;> rwa [h]
          have hw_p : T'.pos t.2.2.2 ∈ segment ℝ (T'.pos t.1.1) (T'.pos t.1.2) := by
            rcases Sym2.mem_iff.mp (hEq ▸ Sym2.mem_mk_right t.2.2.1 t.2.2.2) with h | h <;> rwa [h]
          exact hnot_leg ⟨hu_p, hw_p⟩
        have hsnc :=
          (segmentsNoncrossing_iff ..).mp (hnc'_raw.2.2 a b t.2.2.1 t.2.2.2 hab huw hne_e)
        have hmem := (hsnc ⟨hq_ab, hq_uw⟩).1
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with h | h
        · exact spec'.hF_no_vert t.2.1 hq a h.symm
        · exact spec'.hF_no_vert t.2.1 hq b h.symm
      have hcomp := isCompact_segment_fin2 (T'.pos t.2.2.1) (T'.pos t.2.2.2)
      have hne_seg : (segment ℝ (T'.pos t.2.2.1) (T'.pos t.2.2.2)).Nonempty :=
        ⟨T'.pos t.2.2.1, left_mem_segment ℝ _ _⟩
      have hcont : ContinuousOn (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖t.2.1 - y‖)
          (segment ℝ (T'.pos t.2.2.1) (T'.pos t.2.2.2)) :=
        (continuous_const.sub continuous_id).norm.continuousOn
      obtain ⟨y₀, hy₀, hy₀_min⟩ := hcomp.exists_isMinOn hne_seg hcont
      have hpos : 0 < ‖t.2.1 - y₀‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦ hq_not_seg (h ▸ hy₀)))
      exact ⟨‖t.2.1 - y₀‖, hpos, fun y hy ↦ hy₀_min hy⟩
    by_cases hne : Tuples.Nonempty
    · choose f hf_pos hf_le using hper
      let g : ((V × V) × EuclideanSpace ℝ (Fin 2) × V × V) → ℝ :=
        fun t ↦ if ht : t ∈ Tuples then f t ht else 1
      obtain ⟨t₀, ht₀, ht₀_min⟩ := Finset.exists_min_image Tuples g hne
      have hpos : 0 < g t₀ := by simp [g, ht₀, hf_pos t₀ ht₀]
      refine ⟨g t₀, hpos, fun p hp q hq hq_op u w huw hnot_leg y hy ↦ ?_⟩
      have ht_mem : (p, q, u, w) ∈ Tuples := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hp, Finset.mem_product.mpr ⟨hq, Finset.mem_univ _⟩⟩,
          hq_op, huw, hnot_leg⟩
      exact (ht₀_min _ ht_mem).trans
        (by simp only [g, ht_mem, ↓reduceDIte]; exact hf_le _ ht_mem y hy)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, zero_lt_one, fun p hp q hq hq_op u w huw hnot_leg _ _ ↦ ?_⟩
      have : (p, q, u, w) ∈ Tuples := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hp, Finset.mem_product.mpr ⟨hq, Finset.mem_univ _⟩⟩,
          hq_op, huw, hnot_leg⟩
      rw [hne] at this; simp at this
  -- (3d) `d_KV > 0`:
  have ⟨d_KV, hd_KV_pos, hd_KV⟩ :
      ∃ d : ℝ, 0 < d ∧ ∀ z ∈ K', ∀ v : V, z ≠ T'.pos v → d ≤ ‖z - T'.pos v‖ := by
    let S := (K' ×ˢ (Finset.univ : Finset V)).filter (fun zv ↦ zv.1 ≠ T'.pos zv.2)
    by_cases hne : S.Nonempty
    · obtain ⟨p₀, hp₀, hmin_p⟩ := Finset.exists_min_image S (fun p ↦ ‖p.1 - T'.pos p.2‖) hne
      have hpos : 0 < ‖p₀.1 - T'.pos p₀.2‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hp₀).2)
      exact ⟨_, hpos, fun z hz v hne' ↦ hmin_p (z, v) (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hz, Finset.mem_univ _⟩, hne'⟩)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, zero_lt_one, fun z hz v hne' ↦ ?_⟩
      have : (z, v) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz, Finset.mem_univ _⟩, hne'⟩
      rw [hne] at this; simp at this
  -- Step 4: Choose `R' > 0`, construct `SP`, build `shavedPoly CT SP`, and rotate back!
  let R' : ℝ := min (d_FV / 16) (min (d_FT_off / 2) (min (d_FB_other / 6) (d_KV / 2)))
  have hR'_pos : 0 < R' :=
    lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  have hR'_FV : ∀ q ∈ F', ∀ v : V, 16 * R' ≤ ‖q - T'.pos v‖ := fun q hq v ↦ by
    have h1 : R' ≤ d_FV / 16 := min_le_left _ _
    linarith only [h1, hd_FV q hq v]
  have hR'_FT : ∀ q ∈ F', q ∉ T'.pointSet → ∀ y ∈ T'.pointSet, 2 * R' ≤ ‖q - y‖ :=
    fun q hq hq_off y hy ↦ by
      have h1 : R' ≤ d_FT_off / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith only [h1, hd_FT q hq hq_off y hy]
  have hR'_FB : ∀ p ∈ B, ∀ q ∈ F', q ∈ openSegment ℝ (T'.pos p.1) (T'.pos p.2) →
      ∀ u w : V, T'.graph.Adj u w →
        ¬ (T'.pos u ∈ segment ℝ (T'.pos p.1) (T'.pos p.2) ∧
           T'.pos w ∈ segment ℝ (T'.pos p.1) (T'.pos p.2)) →
        ∀ y ∈ segment ℝ (T'.pos u) (T'.pos w), 6 * R' ≤ ‖q - y‖ :=
    fun p hp q hq hq_op u w huw hnot_leg y hy ↦ by
      have h1 : R' ≤ d_FB_other / 6 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith only [h1, hd_FB p hp q hq hq_op u w huw hnot_leg y hy]
  have hR'_KV : ∀ z ∈ K', ∀ v : V, z ≠ T'.pos v → 2 * R' ≤ ‖z - T'.pos v‖ :=
    fun z hz v hne ↦ by
      have h1 : R' ≤ d_KV / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      linarith only [h1, hd_KV z hz v hne]
  obtain ⟨SP⟩ := exists_shavedParams CT hnc' G spec' hR'_pos
    (fun q hq u ↦ by linarith only [hR'_FV q hq u, hR'_pos])
  let poly' := shavedPoly CT SP
  have hsimple' : poly'.IsSimple ℝ := shavedPoly_isSimple CT hmin' hs SP
  have hencl' : (K' : Set (EuclideanSpace ℝ (Fin 2))) ⊆ polygonInterior poly' :=
    shavedPoly_encloses_K CT hmin' hs SP hv₀_not_B hcov' hR'_KV
  have havoid' : ∀ q ∈ F', q ∉ polygonClosure poly' :=
    shavedPoly_avoids_F CT hmin' hs SP hR'_FT hR'_FB hR'_FV
  -- Rotate back by `e.symm`:
  let f := e.symm
  let poly := poly'.map f.toAffineEquiv.toAffineMap
  have hbd_eq : poly.boundary ℝ = f '' poly'.boundary ℝ :=
    Polygon.boundary_map f.toAffineEquiv.toAffineMap poly'
  have hclos_eq : polygonClosure poly = f '' polygonClosure poly' := by
    rw [polygonClosure_eq, polygonClosure_eq, hbd_eq, image_filledHull_linearIsometryEquiv f]
  have hint_eq : polygonInterior poly = f '' polygonInterior poly' := by
    rw [polygonInterior_eq, polygonInterior_eq, hbd_eq,
      ← image_filledHull_linearIsometryEquiv f, Set.image_sdiff f.injective]
  refine ⟨poly, (Polygon.isSimple_map_iff f.injective).mpr hsimple', ?_, ?_⟩
  · intro z hz
    rw [hint_eq]
    refine ⟨e z, hencl' (Finset.mem_coe.mpr (Finset.mem_image_of_mem e hz)), e.symm_apply_apply z⟩
  · intro q hq hq_clos
    rw [hclos_eq] at hq_clos
    rcases hq_clos with ⟨q', hq'_clos, hq'eq⟩
    have hq'_eq : q' = e q := by rw [← hq'eq]; exact (e.apply_symm_apply q').symm
    exact havoid' (e q) (Finset.mem_image_of_mem e hq) (hq'_eq ▸ hq'_clos)

end MainShavedTheorem

end Papers.arxiv_2303_04350
