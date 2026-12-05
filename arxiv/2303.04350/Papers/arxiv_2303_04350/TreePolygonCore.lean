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

public import Papers.arxiv_2303_04350.TreePolygonHelpers
public import Papers.arxiv_2303_04350.TreeThickening

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Offset Polygon Construction and Local Non-Intersection (`arXiv:2303.04350`, Section 4)

This module defines the quantitative offset polygon `offsetPoly CT P` around a corner tour `CT` of
a noncrossing geometric tree `T` with `DistinctX` vertex positions and proves its core local
geometric properties needed by `TreePolygon.lean`:

* `TreeGeomConsts` and `OffsetParams`: positive geometric separation constants and nested offset
  scales `(δ, ε, η)`.
* `offsetPoly`, `offsetPoly_vert_dist`, `offsetPoly_edge_subset_thickening`, and
  `offsetPoly_chain_endpoints_coords`.
* `offsetPoly_edge_height_or_leaf`: height trichotomy along each offset edge.
* `offsetPoly_edge_mem_openWedge_of_nonleaf`: near any non-leaf vertex `v` on chain `k`, every
  point of edge `k` lies in the open angular wedge of the corresponding dart at `v`.
* `offsetPoly_disjoint_tree`: `T.pointSet` is disjoint from `(offsetPoly CT P).boundary ℝ`.
-/

public section

namespace Papers.arxiv_2303_04350

open Set
open scoped EuclideanSpace Real

section OffsetCore

/-- Helper: at any non-leaf corner `i`, the incoming and outgoing darts at `CT.vert i` go to
distinct neighbors with distinct unit directions. -/
private lemma corner_dirs_ne {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} (CT : CornerTour T m) (hnc : T.IsNoncrossing)
    {i : Fin m} (hnl : ¬ IsLeafVertex T (CT.vert i)) :
    (CT.dart i).1.1 ≠ (nextDart T (CT.dart i)).1.2 ∧
    T.graph.Adj (CT.vert i) (nextDart T (CT.dart i)).1.2 ∧
    unitDir (T.pos (CT.vert i)) (T.pos (CT.dart i).1.1) ≠ CT.chainDir i := by
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  have hadj_out : T.graph.Adj (CT.vert i) (nextDart T (CT.dart i)).1.2 := by
    have h := (nextDart T (CT.dart i)).2
    rwa [nextDart_src] at h
  have hdst_ne : (CT.dart i).1.1 ≠ (nextDart T (CT.dart i)).1.2 := fun hEq ↦ by
    have hccw : ccwNext T (CT.dart i).1.2 (CT.dart i).1.1 = (CT.dart i).1.1 := by
      rw [← nextDart_dst, ← hEq]
    exact hnl ((ccwNext_eq_self_iff_isLeaf hnc).mp hccw)
  have hdir_ne : unitDir (T.pos (CT.vert i)) (T.pos (CT.dart i).1.1) ≠ CT.chainDir i := fun h ↦
    hdst_ne (noncrossing_dirAngle_inj hnc (CT.dart i).2.symm hadj_out
      ((unitDir_eq_iff_dirAngle_eq (fun h' ↦ (CT.dart i).2.ne' (hnc_raw.2.1 h'))
        (fun h' ↦ hadj_out.ne (hnc_raw.2.1 h'))).mp h))
  exact ⟨hdst_ne, hadj_out, hdir_ne⟩

/-- Cauchy-Schwarz bound for the 2D cross product `|cross2 u v| ≤ ‖u‖ * ‖v‖`. -/
theorem cross2_le_norm_mul_norm (u v : EuclideanSpace ℝ (Fin 2)) :
    |cross2 u v| ≤ ‖u‖ * ‖v‖ := by
  rw [← inner_rot90_left]
  calc |inner ℝ (rot90 u) v|
      ≤ ‖rot90 u‖ * ‖v‖ := abs_real_inner_le_norm _ _
    _ = ‖u‖ * ‖v‖ := by rw [norm_rot90]

/-- Two closed segments sharing an endpoint `p` whose direction vectors have nonzero cross product
intersect only at `p`. -/
theorem segment_inter_eq_left_of_cross2_ne_zero {p a b : EuclideanSpace ℝ (Fin 2)}
    (hcr : cross2 (a - p) (b - p) ≠ 0) :
    segment ℝ p a ∩ segment ℝ p b ⊆ {p} := by
  rintro z ⟨⟨s₁, t₁, hs₁, ht₁, hst₁, rfl⟩, ⟨s₂, t₂, hs₂, ht₂, hst₂, heq⟩⟩
  rw [Set.mem_singleton_iff]
  have h1 : s₁ • p + t₁ • a - p = t₁ • (a - p) := by
    have : s₁ = 1 - t₁ := by linarith
    rw [this]; module
  have h2 : s₂ • p + t₂ • b - p = t₂ • (b - p) := by
    have : s₂ = 1 - t₂ := by linarith
    rw [this]; module
  have heq' : t₁ • (a - p) = t₂ • (b - p) := by rw [← h1, ← h2, heq]
  have hcr0 : t₁ * t₂ * cross2 (a - p) (b - p) = 0 := by
    have hself : cross2 (t₁ • (a - p)) (t₂ • (b - p)) = 0 := by
      rw [heq', cross2_eq]; ring
    have hmul : cross2 (t₁ • (a - p)) (t₂ • (b - p)) = t₁ * t₂ * cross2 (a - p) (b - p) := by
      simp only [cross2_eq, PiLp.smul_apply, smul_eq_mul]; ring
    linarith
  have ht0 : t₁ = 0 ∨ t₂ = 0 := mul_eq_zero.mp ((mul_eq_zero.mp hcr0).resolve_right hcr)
  rcases ht0 with rfl | rfl
  · have : s₁ = 1 := by linarith
    rw [this, one_smul, zero_smul, add_zero]
  · have : s₂ = 1 := by linarith
    rw [← heq, this, one_smul, zero_smul, add_zero]

/-- Auxiliary geometric separation constants extracted from a finite noncrossing tree `T` with
`DistinctX` vertex positions and corner tour `CT`. -/
structure TreeGeomConsts {V : Type*} [Fintype V] [DecidableEq V]
    (T : GeometricTree V) {m : ℕ} (CT : CornerTour T m) where
  /-- Positive lower bound on distances between non-incident edges. -/
  d_sep : ℝ
  /-- `d_sep > 0`. -/
  hd_sep : 0 < d_sep
  /-- Non-incident tree edges are separated by at least `d_sep`. -/
  hsep : ∀ e₁ ∈ T.graph.edgeSet, ∀ e₂ ∈ T.graph.edgeSet,
    (∀ v : V, ¬(v ∈ e₁ ∧ v ∈ e₂)) → ∀ x ∈ T.sym2Segment e₁, ∀ y ∈ T.sym2Segment e₂,
    d_sep ≤ ‖x - y‖
  /-- Positive lower bound on pairwise vertex distances. -/
  d_vert : ℝ
  /-- `d_vert > 0`. -/
  hd_vert : 0 < d_vert
  /-- Distinct vertices are separated by at least `d_vert`. -/
  hvert : ∀ u v : V, u ≠ v → d_vert ≤ ‖T.pos u - T.pos v‖
  /-- Upper bound (`≥ 1`) on pairwise vertex distances. -/
  D_max : ℝ
  /-- `1 ≤ D_max`. -/
  hD_max : 1 ≤ D_max
  /-- Every vertex pair has distance at most `D_max`. -/
  hD : ∀ u v : V, ‖T.pos u - T.pos v‖ ≤ D_max
  /-- Positive lower bound on `1 - ⟨u₁, u₂⟩` for distinct incident edge directions. -/
  c_gap : ℝ
  /-- `c_gap > 0`. -/
  hc_gap : 0 < c_gap
  /-- `c_gap ≤ 2`. -/
  hc_gap_le : c_gap ≤ 2
  /-- Angular separation lower bound at every vertex. -/
  hgap : ∀ v u₁ u₂ : V, T.graph.Adj v u₁ → T.graph.Adj v u₂ → u₁ ≠ u₂ →
    c_gap ≤ 1 - inner ℝ (unitDir (T.pos v) (T.pos u₁)) (unitDir (T.pos v) (T.pos u₂))
  /-- Positive lower bound on `|cross2 d_in d_out|` at non-leaf corners. -/
  s_sin : ℝ
  /-- `s_sin > 0`. -/
  hs_sin : 0 < s_sin
  /-- `s_sin ≤ 1`. -/
  hs_sin_le : s_sin ≤ 1
  /-- Sine lower bound at every non-leaf corner of `CT`. -/
  hsin : ∀ i : Fin m, ¬ IsLeafVertex T (CT.vert i) →
    s_sin ≤ |cross2 (unitDir (T.pos (CT.vert i)) (T.pos (CT.dart i).1.1)) (CT.chainDir i)|
  /-- Unique rightmost vertex of `T`. -/
  v₀ : V
  /-- Every other vertex has strictly smaller `x`-coordinate than `v₀`. -/
  hv₀_max : ∀ v : V, v ≠ v₀ → (T.pos v) 0 < (T.pos v₀) 0
  /-- Positive lower bound on `x`-gap from `v₀` to all other vertices. -/
  gap_x : ℝ
  /-- `gap_x > 0`. -/
  hgap_x : 0 < gap_x
  /-- Quantitative `x`-gap to `v₀`. -/
  hx_gap : ∀ v : V, v ≠ v₀ → gap_x ≤ (T.pos v₀) 0 - (T.pos v) 0
  /-- Positive lower bound on `- (unitDir v₀ u) 0` over neighbors `u` of `v₀`. -/
  x_slope : ℝ
  /-- `x_slope > 0`. -/
  hx_slope : 0 < x_slope
  /-- Every edge leaving `v₀` has negative `x`-direction bounded away from `0`. -/
  hx_slope_le : ∀ u : V, T.graph.Adj v₀ u → x_slope ≤ -(unitDir (T.pos v₀) (T.pos u)) 0

/-- Existence of `TreeGeomConsts` for any nonempty noncrossing geometric tree with `DistinctX`
positions. -/
theorem exists_treeGeomConsts {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} (CT : CornerTour T m)
    (hnc : T.IsNoncrossing) (hdx : DistinctX (Finset.univ.image T.pos))
    (hneV : Nonempty V) :
    Nonempty (TreeGeomConsts T CT) := by
  classical
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  obtain ⟨d_sep, hd_sep, hsep⟩ := exists_nonincident_edge_sep hnc
  let vpairs : Finset (V × V) := Finset.univ.filter (fun p ↦ p.1 ≠ p.2)
  have ⟨d_vert, hd_vert, hvert⟩ :
      ∃ d : ℝ, 0 < d ∧ ∀ u v : V, u ≠ v → d ≤ ‖T.pos u - T.pos v‖ := by
    by_cases hne : vpairs.Nonempty
    · obtain ⟨p₀, hp₀, hpmin⟩ :=
        Finset.exists_min_image vpairs (fun p ↦ ‖T.pos p.1 - T.pos p.2‖) hne
      have hp_ne : p₀.1 ≠ p₀.2 := (Finset.mem_filter.mp hp₀).2
      have hpos : 0 < ‖T.pos p₀.1 - T.pos p₀.2‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦ hp_ne (hnc_raw.2.1 h)))
      exact ⟨_, hpos, fun u v huv ↦ hpmin (u, v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, zero_lt_one, fun u v huv ↦ ?_⟩
      have : (u, v) ∈ vpairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
      rw [hne] at this; simp at this
  obtain ⟨v_init⟩ := hneV
  obtain ⟨p_max, _, hpmax⟩ := Finset.exists_max_image (Finset.univ : Finset (V × V))
    (fun p ↦ ‖T.pos p.1 - T.pos p.2‖) ⟨(v_init, v_init), Finset.mem_univ _⟩
  let D_max : ℝ := max 1 ‖T.pos p_max.1 - T.pos p_max.2‖
  have hD_max : 1 ≤ D_max := le_max_left _ _
  have hD : ∀ u v : V, ‖T.pos u - T.pos v‖ ≤ D_max := fun u v ↦
    (hpmax (u, v) (Finset.mem_univ _)).trans (le_max_right _ _)
  let triples : Finset (V × V × V) :=
    Finset.univ.filter (fun t ↦ T.graph.Adj t.1 t.2.1 ∧ T.graph.Adj t.1 t.2.2 ∧ t.2.1 ≠ t.2.2)
  have ⟨c_gap, hc_gap, hc_gap_le, hgap⟩ :
      ∃ c : ℝ, 0 < c ∧ c ≤ 2 ∧ ∀ v u₁ u₂ : V, T.graph.Adj v u₁ → T.graph.Adj v u₂ → u₁ ≠ u₂ →
        c ≤ 1 - inner ℝ (unitDir (T.pos v) (T.pos u₁)) (unitDir (T.pos v) (T.pos u₂)) := by
    by_cases hne : triples.Nonempty
    · obtain ⟨t₀, ht₀, htmin⟩ := Finset.exists_min_image triples
        (fun t ↦ 1 - inner ℝ (unitDir (T.pos t.1) (T.pos t.2.1))
          (unitDir (T.pos t.1) (T.pos t.2.2))) hne
      obtain ⟨h1, h2, h12⟩ := (Finset.mem_filter.mp ht₀).2
      have hu1_ne : T.pos t₀.1 ≠ T.pos t₀.2.1 := fun h ↦ h1.ne (hnc_raw.2.1 h)
      have hu2_ne : T.pos t₀.1 ≠ T.pos t₀.2.2 := fun h ↦ h2.ne (hnc_raw.2.1 h)
      have hdir_ne : unitDir (T.pos t₀.1) (T.pos t₀.2.1) ≠ unitDir (T.pos t₀.1) (T.pos t₀.2.2) :=
        fun h ↦ h12 (noncrossing_dirAngle_inj hnc h1 h2
          ((unitDir_eq_iff_dirAngle_eq hu1_ne hu2_ne).mp h))
      have hpos : 0 < 1 - inner ℝ (unitDir (T.pos t₀.1) (T.pos t₀.2.1))
          (unitDir (T.pos t₀.1) (T.pos t₀.2.2)) :=
        sub_pos.mpr
          (inner_lt_one_of_norm_one_ne (norm_unitDir hu1_ne) (norm_unitDir hu2_ne) hdir_ne)
      have hle2 : 1 - inner ℝ (unitDir (T.pos t₀.1) (T.pos t₀.2.1))
          (unitDir (T.pos t₀.1) (T.pos t₀.2.2)) ≤ 2 := by
        linarith [neg_one_le_inner_of_norm_one (norm_unitDir hu1_ne) (norm_unitDir hu2_ne)]
      exact ⟨_, hpos, hle2, fun v u₁ u₂ ha₁ ha₂ hne' ↦
        htmin (v, u₁, u₂) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₁, ha₂, hne'⟩)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, zero_lt_one, by norm_num, fun v u₁ u₂ ha₁ ha₂ hne' ↦ ?_⟩
      have : (v, u₁, u₂) ∈ triples := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₁, ha₂, hne'⟩
      rw [hne] at this; simp at this
  let nonLeaf : Finset (Fin m) := Finset.univ.filter (fun i ↦ ¬ IsLeafVertex T (CT.vert i))
  have ⟨s_sin, hs_sin, hs_sin_le, hsin⟩ :
      ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∀ i : Fin m, ¬ IsLeafVertex T (CT.vert i) →
        s ≤ |cross2 (unitDir (T.pos (CT.vert i)) (T.pos (CT.dart i).1.1)) (CT.chainDir i)| := by
    by_cases hne : nonLeaf.Nonempty
    · obtain ⟨i₀, hi₀, himin⟩ := Finset.exists_min_image nonLeaf
        (fun i ↦ |cross2 (unitDir (T.pos (CT.vert i)) (T.pos (CT.dart i).1.1)) (CT.chainDir i)|) hne
      have hnl : ¬ IsLeafVertex T (CT.vert i₀) := (Finset.mem_filter.mp hi₀).2
      have hcor := (isCornerDart_iff T _).mp (CT.dart_isCorner i₀)
      obtain ⟨_, hadj_out, hdir_ne⟩ := corner_dirs_ne CT hnc hnl
      have hne1 : T.pos (CT.vert i₀) ≠ T.pos (CT.dart i₀).1.1 :=
        fun h ↦ (CT.dart i₀).2.ne' (hnc_raw.2.1 h)
      have hne2 : T.pos (CT.vert i₀) ≠ T.pos (nextDart T (CT.dart i₀)).1.2 :=
        fun h ↦ hadj_out.ne (hnc_raw.2.1 h)
      have hcr_ne : cross2 (unitDir (T.pos (CT.vert i₀)) (T.pos (CT.dart i₀).1.1))
          (CT.chainDir i₀) ≠ 0 := by
        intro h0
        rcases (cross2_unitDir_eq_zero_iff hne1 hne2).mp h0 with hEq | hOpp
        · exact hdir_ne hEq.symm
        · exact hcor ((isStraightCorner_iff T _).mpr hOpp)
      have hpos : 0 < |cross2 (unitDir (T.pos (CT.vert i₀)) (T.pos (CT.dart i₀).1.1))
          (CT.chainDir i₀)| := abs_pos.mpr hcr_ne
      have hle1 : |cross2 (unitDir (T.pos (CT.vert i₀)) (T.pos (CT.dart i₀).1.1))
          (CT.chainDir i₀)| ≤ 1 := by
        calc |cross2 _ _| ≤ ‖unitDir (T.pos (CT.vert i₀)) (T.pos (CT.dart i₀).1.1)‖ *
              ‖CT.chainDir i₀‖ := cross2_le_norm_mul_norm _ _
          _ = 1 := by rw [norm_unitDir hne1, CT.norm_chainDir hnc i₀, mul_one]
      exact ⟨_, hpos, hle1, fun i hi ↦ himin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, zero_lt_one, le_rfl, fun i hi ↦ ?_⟩
      have : i ∈ nonLeaf := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      rw [hne] at this; simp at this
  obtain ⟨v₀, _, hv₀max_ge⟩ := Finset.exists_max_image (Finset.univ : Finset V)
    (fun v ↦ (T.pos v) 0) ⟨v_init, Finset.mem_univ _⟩
  have hv₀_max : ∀ v : V, v ≠ v₀ → (T.pos v) 0 < (T.pos v₀) 0 := by
    intro v hv
    refine lt_of_le_of_ne (hv₀max_ge v (Finset.mem_univ _)) ?_
    exact hdx.ne_x (Finset.mem_image_of_mem _ (Finset.mem_univ v))
      (Finset.mem_image_of_mem _ (Finset.mem_univ v₀)) (fun h ↦ hv (hnc_raw.2.1 h))
  let others : Finset V := Finset.univ.filter (fun v ↦ v ≠ v₀)
  have ⟨gap_x, hgap_x, hx_gap⟩ :
      ∃ g : ℝ, 0 < g ∧ ∀ v : V, v ≠ v₀ → g ≤ (T.pos v₀) 0 - (T.pos v) 0 := by
    by_cases hne : others.Nonempty
    · obtain ⟨u₀, hu₀, humin⟩ :=
        Finset.exists_min_image others (fun v ↦ (T.pos v₀) 0 - (T.pos v) 0) hne
      have hpos : 0 < (T.pos v₀) 0 - (T.pos u₀) 0 :=
        sub_pos.mpr (hv₀_max u₀ (Finset.mem_filter.mp hu₀).2)
      exact ⟨_, hpos, fun v hv ↦ humin v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, zero_lt_one, fun v hv ↦ ?_⟩
      have : v ∈ others := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
      rw [hne] at this; simp at this
  let nbrs₀ : Finset V := Finset.univ.filter (T.graph.Adj v₀)
  have ⟨x_slope, hx_slope, hx_slope_le⟩ :
      ∃ xs : ℝ, 0 < xs ∧ ∀ u : V, T.graph.Adj v₀ u → xs ≤ -(unitDir (T.pos v₀) (T.pos u)) 0 := by
    by_cases hne : nbrs₀.Nonempty
    · obtain ⟨u₀, hu₀, humin⟩ :=
        Finset.exists_min_image nbrs₀ (fun u ↦ -(unitDir (T.pos v₀) (T.pos u)) 0) hne
      have hadj : T.graph.Adj v₀ u₀ := (Finset.mem_filter.mp hu₀).2
      have hpos : 0 < -(unitDir (T.pos v₀) (T.pos u₀)) 0 := by
        rw [unitDir_eq, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
        have hn : 0 < ‖T.pos u₀ - T.pos v₀‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦ hadj.ne' (hnc_raw.2.1 h)))
        have hlt : (T.pos u₀) 0 < (T.pos v₀) 0 := hv₀_max u₀ hadj.ne'
        nlinarith [inv_pos.mpr hn]
      exact ⟨_, hpos, fun u hu ↦ humin u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, zero_lt_one, fun u hu ↦ ?_⟩
      have : u ∈ nbrs₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
      rw [hne] at this; simp at this
  exact ⟨⟨d_sep, hd_sep, hsep, d_vert, hd_vert, hvert, D_max, hD_max, hD, c_gap, hc_gap,
    hc_gap_le, hgap, s_sin, hs_sin, hs_sin_le, hsin, v₀, hv₀_max, gap_x, hgap_x, hx_gap,
    x_slope, hx_slope, hx_slope_le⟩⟩

/-- Nested positive offset scales `(δ, ε, η)` chosen from `TreeGeomConsts` and target radius `R`. -/
structure OffsetParams {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} {CT : CornerTour T m} (G : TreeGeomConsts T CT) (R : ℝ) where
  /-- Leaf longitudinal extension scale. -/
  δ : ℝ
  /-- Non-leaf perpendicular miter offset scale. -/
  ε : ℝ
  /-- Leaf-to-leaf lateral separation perturbation scale. -/
  η : ℝ
  /-- `δ > 0`. -/
  hδ_pos : 0 < δ
  /-- `ε > 0`. -/
  hε_pos : 0 < ε
  /-- `η > 0`. -/
  hη_pos : 0 < η
  /-- Offset fits strictly inside the target radius `R`. -/
  hδ_R : 4 * δ ≤ R
  /-- Offset is well below non-incident edge separation. -/
  hδ_sep : 12 * δ ≤ G.d_sep
  /-- Ray-separation collar fits strictly inside `G.d_vert / 2`. -/
  hδ_ray : (4 * (1 + 2 * Real.sqrt (2 / G.c_gap)) + 8) * δ ≤ G.d_vert
  /-- Corner sine perturbation bound. -/
  hδ_sin : 16 * δ ≤ G.d_vert * G.s_sin
  /-- Offset is smaller than the rightmost-vertex `x`-gap. -/
  hδ_gapx : 4 * δ ≤ G.gap_x
  /-- Miter offset norm bound relative to `δ / 4`. -/
  hε_miter : (2 / G.c_gap) * ε ≤ δ / 4
  /-- `4 * η ≤ ε`. -/
  hη_eps : 4 * η ≤ ε
  /-- Lateral tilt crossing bound near leaf endpoints. -/
  hη_cross : 8 * (G.D_max + δ) * η ≤ ε * δ
  /-- Rightmost leaf `x`-coordinate preservation bound. -/
  hη_slope : 4 * η ≤ δ * G.x_slope
  /-- Rightmost leaf vertical-line enclosure crossing bound. -/
  hη_encl : 8 * (G.D_max + δ) * η ≤ ε * δ * G.x_slope

/-- Existence of `OffsetParams G R` for every `R > 0`. -/
theorem exists_offsetParams {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} {CT : CornerTour T m} (G : TreeGeomConsts T CT)
    {R : ℝ} (hR : 0 < R) :
    Nonempty (OffsetParams G R) := by
  let C_ray : ℝ := 1 + 2 * Real.sqrt (2 / G.c_gap)
  have hC_pos : 0 < 4 * C_ray + 8 := by
    have : 0 ≤ Real.sqrt (2 / G.c_gap) := Real.sqrt_nonneg _
    linarith
  let M_m : ℝ := 2 / G.c_gap
  have hM_ge1 : 1 ≤ M_m := by
    dsimp only [M_m]; rw [one_le_div G.hc_gap]; exact G.hc_gap_le
  let δ : ℝ := min (R / 4) (min (G.d_sep / 12) (min (G.d_vert / (4 * C_ray + 8))
    (min (G.d_vert * G.s_sin / 16) (G.gap_x / 4))))
  have hδ_pos : 0 < δ :=
    lt_min (by linarith) (lt_min (by linarith [G.hd_sep])
      (lt_min (div_pos G.hd_vert hC_pos)
        (lt_min (div_pos (mul_pos G.hd_vert G.hs_sin) (by norm_num)) (by linarith [G.hgap_x]))))
  let ε : ℝ := δ / (4 * M_m)
  have hε_pos : 0 < ε := div_pos hδ_pos (by linarith)
  let η : ℝ := min (ε / 4) (min (ε * δ / (8 * (G.D_max + δ)))
    (min (δ * G.x_slope / 4) (ε * δ * G.x_slope / (8 * (G.D_max + δ)))))
  have hDδ : 0 < G.D_max + δ := by linarith [G.hD_max]
  have hη_pos : 0 < η :=
    lt_min (by linarith) (lt_min (div_pos (mul_pos hε_pos hδ_pos) (by linarith))
      (lt_min (div_pos (mul_pos hδ_pos G.hx_slope) (by norm_num))
        (div_pos (mul_pos (mul_pos hε_pos hδ_pos) G.hx_slope) (by linarith))))
  have hδ1 : δ ≤ R / 4 := min_le_left _ _
  have hδ2 : δ ≤ G.d_sep / 12 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ G.d_vert / (4 * C_ray + 8) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ4 : δ ≤ G.d_vert * G.s_sin / 16 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ5 : δ ≤ G.gap_x / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))
  have hη1 : η ≤ ε / 4 := min_le_left _ _
  have hη2 : η ≤ ε * δ / (8 * (G.D_max + δ)) := (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : η ≤ δ * G.x_slope / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη4 : η ≤ ε * δ * G.x_slope / (8 * (G.D_max + δ)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨⟨δ, ε, η, hδ_pos, hε_pos, hη_pos, by linarith, by linarith, ?_, by linarith,
    by linarith, ?_, by linarith, ?_, by linarith, ?_⟩⟩
  · have h := (le_div_iff₀ hC_pos).mp hδ3
    dsimp only [C_ray] at h; linarith
  · dsimp only [ε, M_m] at *
    have hne : (2 / G.c_gap) ≠ 0 := (by linarith : 0 < 2 / G.c_gap).ne'
    field_simp [hne, G.hc_gap.ne']; linarith
  · have h := (le_div_iff₀ (show 0 < 8 * (G.D_max + δ) by linarith)).mp hη2
    linarith
  · have h := (le_div_iff₀ (show 0 < 8 * (G.D_max + δ) by linarith)).mp hη4
    linarith

/-- Predicate asserting that both endpoints of chain `i` are leaves of `T`. -/
def IsLeafToLeafChain {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} (CT : CornerTour T m) (i : Fin m) : Prop :=
  IsLeafVertex T (CT.vert i) ∧ IsLeafVertex T (CT.vert (finRotate m i))

/-- Characterization of `IsLeafToLeafChain`. -/
theorem isLeafToLeafChain_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} (CT : CornerTour T m) (i : Fin m) :
    IsLeafToLeafChain CT i ↔
      IsLeafVertex T (CT.vert i) ∧ IsLeafVertex T (CT.vert (finRotate m i)) :=
  Iff.rfl

/-- The offset polygon of size `m` around a corner tour `CT` with offset parameters `P`. -/
noncomputable def offsetPoly {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} (CT : CornerTour T m) {G : TreeGeomConsts T CT} {R : ℝ}
    (P : OffsetParams G R) : Polygon (EuclideanSpace ℝ (Fin 2)) m :=
  ⟨fun i ↦
    let v := T.pos (CT.vert i)
    let d_in := unitDir v (T.pos (CT.dart i).1.1)
    @ite _ (IsLeafVertex T (CT.vert i)) (Classical.propDecidable _)
      (@ite _ (IsLeafToLeafChain CT i) (Classical.propDecidable _)
        (v + P.δ • (-d_in) + P.η • (-rot90 d_in))
        (@ite _ (IsLeafToLeafChain CT ((finRotate m).symm i)) (Classical.propDecidable _)
          (v + P.δ • (-d_in) + P.η • (rot90 d_in))
          (v + P.δ • (-d_in))))
      (v + miterVec d_in (CT.chainDir i) P.ε)⟩

/-- Value of `offsetPoly CT P` at a non-leaf corner `i`. -/
theorem offsetPoly_of_not_isLeaf {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} (CT : CornerTour T m) {G : TreeGeomConsts T CT} {R : ℝ}
    (P : OffsetParams G R) {i : Fin m} (hnl : ¬ IsLeafVertex T (CT.vert i)) :
    offsetPoly CT P i =
      T.pos (CT.vert i) +
        miterVec (unitDir (T.pos (CT.vert i)) (T.pos (CT.dart i).1.1)) (CT.chainDir i) P.ε := by
  classical
  change (if IsLeafVertex T (CT.vert i) then _ else _) = _
  simp only [hnl, ↓reduceIte]

/-- Value of `offsetPoly CT P` at a leaf corner `i`. -/
theorem offsetPoly_of_isLeaf {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} (CT : CornerTour T m) {G : TreeGeomConsts T CT} {R : ℝ}
    (P : OffsetParams G R) {i : Fin m} (hl : IsLeafVertex T (CT.vert i)) :
    let v := T.pos (CT.vert i)
    let d_in := unitDir v (T.pos (CT.dart i).1.1)
    offsetPoly CT P i =
      @ite _ (IsLeafToLeafChain CT i) (Classical.propDecidable _)
        (v + P.δ • (-d_in) + P.η • (-rot90 d_in))
        (@ite _ (IsLeafToLeafChain CT ((finRotate m).symm i)) (Classical.propDecidable _)
          (v + P.δ • (-d_in) + P.η • (rot90 d_in))
          (v + P.δ • (-d_in))) := by
  classical
  change (if IsLeafVertex T (CT.vert i) then _ else _) = _
  simp only [hl, ↓reduceIte]

/-- Every vertex of `offsetPoly CT P` lies within `P.δ + P.η` of its underlying tree vertex. -/
theorem offsetPoly_vert_dist {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} (CT : CornerTour T m) (hnc : T.IsNoncrossing)
    {G : TreeGeomConsts T CT} {R : ℝ} (P : OffsetParams G R) (i : Fin m) :
    ‖offsetPoly CT P i - T.pos (CT.vert i)‖ ≤ P.δ + P.η := by
  classical
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  have hdin_n : ‖unitDir (T.pos (CT.vert i)) (T.pos (CT.dart i).1.1)‖ = 1 :=
    norm_unitDir (fun h ↦ (CT.dart i).2.ne' (hnc_raw.2.1 h))
  have hε_le : P.ε ≤ P.δ / 4 := by
    have hM1 : 1 ≤ 2 / G.c_gap := by rw [one_le_div G.hc_gap]; exact G.hc_gap_le
    nlinarith [P.hε_miter, P.hε_pos]
  change ‖(if IsLeafVertex T (CT.vert i) then _ else _) - T.pos (CT.vert i)‖ ≤ _
  split_ifs with hleaf hL1 hL2
  · have hsub : T.pos (CT.vert i) + P.δ • (-unitDir (T.pos (CT.vert i)) (T.pos (CT.dart i).1.1)) +
        P.η • (-rot90 (unitDir (T.pos (CT.vert i)) (T.pos (CT.dart i).1.1))) -
        T.pos (CT.vert i) =
        P.δ • (-unitDir (T.pos (CT.vert i)) (T.pos (CT.dart i).1.1)) +
        P.η • (-rot90 (unitDir (T.pos (CT.vert i)) (T.pos (CT.dart i).1.1))) := by abel
    rw [hsub]
    calc ‖P.δ • (-unitDir _ _) + P.η • (-rot90 (unitDir _ _))‖
        ≤ ‖P.δ • (-unitDir _ _)‖ + ‖P.η • (-rot90 (unitDir _ _))‖ := norm_add_le _ _
      _ = P.δ + P.η := by
          rw [norm_smul, norm_smul, norm_neg, norm_neg, norm_rot90, hdin_n,
            Real.norm_of_nonneg P.hδ_pos.le, Real.norm_of_nonneg P.hη_pos.le, mul_one, mul_one]
  · have hsub : T.pos (CT.vert i) + P.δ • (-unitDir (T.pos (CT.vert i)) (T.pos (CT.dart i).1.1)) +
        P.η • (rot90 (unitDir (T.pos (CT.vert i)) (T.pos (CT.dart i).1.1))) -
        T.pos (CT.vert i) =
        P.δ • (-unitDir (T.pos (CT.vert i)) (T.pos (CT.dart i).1.1)) +
        P.η • (rot90 (unitDir (T.pos (CT.vert i)) (T.pos (CT.dart i).1.1))) := by abel
    rw [hsub]
    calc ‖P.δ • (-unitDir _ _) + P.η • (rot90 (unitDir _ _))‖
        ≤ ‖P.δ • (-unitDir _ _)‖ + ‖P.η • (rot90 (unitDir _ _))‖ := norm_add_le _ _
      _ = P.δ + P.η := by
          rw [norm_smul, norm_smul, norm_neg, norm_rot90, hdin_n,
            Real.norm_of_nonneg P.hδ_pos.le, Real.norm_of_nonneg P.hη_pos.le, mul_one, mul_one]
  · have hsub : T.pos (CT.vert i) + P.δ • (-unitDir (T.pos (CT.vert i)) (T.pos (CT.dart i).1.1)) -
        T.pos (CT.vert i) =
        P.δ • (-unitDir (T.pos (CT.vert i)) (T.pos (CT.dart i).1.1)) := by abel
    rw [hsub, norm_smul, norm_neg, hdin_n, Real.norm_of_nonneg P.hδ_pos.le, mul_one]
    linarith [P.hη_pos]
  · have hsub : T.pos (CT.vert i) +
        miterVec (unitDir (T.pos (CT.vert i)) (T.pos (CT.dart i).1.1)) (CT.chainDir i) P.ε -
        T.pos (CT.vert i) =
        miterVec (unitDir (T.pos (CT.vert i)) (T.pos (CT.dart i).1.1)) (CT.chainDir i) P.ε := by
      abel
    rw [hsub]
    obtain ⟨hdst_ne, hadj_out, hdir_ne⟩ := corner_dirs_ne CT hnc hleaf
    have hle := norm_miterVec_le hdin_n (CT.norm_chainDir hnc i) hdir_ne P.hε_pos.le
    have hgap_i := G.hgap (CT.vert i) (CT.dart i).1.1 (nextDart T (CT.dart i)).1.2
      (CT.dart i).2.symm hadj_out hdst_ne
    have hden_le : 2 / (1 - inner ℝ (unitDir (T.pos (CT.vert i)) (T.pos (CT.dart i).1.1))
        (CT.chainDir i)) ≤ 2 / G.c_gap :=
      div_le_div_of_nonneg_left (by norm_num) G.hc_gap hgap_i
    have hbound : ‖miterVec (unitDir (T.pos (CT.vert i)) (T.pos (CT.dart i).1.1))
        (CT.chainDir i) P.ε‖ ≤ P.δ / 4 := by
      calc ‖miterVec _ _ P.ε‖
          ≤ (2 / (1 - inner ℝ _ (CT.chainDir i))) * P.ε := hle
        _ ≤ (2 / G.c_gap) * P.ε := mul_le_mul_of_nonneg_right hden_le P.hε_pos.le
        _ ≤ P.δ / 4 := P.hε_miter
    linarith [P.hδ_pos, P.hη_pos]

/-- Strict `< 2 * P.δ` distance bound from each offset vertex to its underlying tree vertex. -/
theorem offsetPoly_vert_dist_lt_two_delta {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} (CT : CornerTour T m) (hnc : T.IsNoncrossing)
    {G : TreeGeomConsts T CT} {R : ℝ} (P : OffsetParams G R) (i : Fin m) :
    ‖offsetPoly CT P i - T.pos (CT.vert i)‖ < 2 * P.δ := by
  have h1 := offsetPoly_vert_dist CT hnc P i
  have hM1 : 1 ≤ 2 / G.c_gap := by rw [one_le_div G.hc_gap]; exact G.hc_gap_le
  have hε_le : P.ε ≤ P.δ / 4 := by nlinarith [P.hε_miter, P.hε_pos]
  linarith [P.hη_eps, P.hδ_pos]

/-- Every edge of `offsetPoly CT P` lies in the `2 * P.δ`-thickening of its straight chain. -/
theorem offsetPoly_edge_subset_thickening {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} (CT : CornerTour T m) (hnc : T.IsNoncrossing)
    {G : TreeGeomConsts T CT} {R : ℝ} (P : OffsetParams G R) (i : Fin m) :
    (offsetPoly CT P).edgeSet ℝ i ⊆ closedThickening (2 * P.δ) (CT.chainSeg i) := by
  rw [Polygon.edgeSet, affineSegment_eq_segment]
  refine (convex_closedThickening (convex_segment _ _)).segment_subset ?_ ?_
  · exact mem_closedThickening_iff.mpr ⟨T.pos (CT.vert i), left_mem_segment ℝ _ _,
      (offsetPoly_vert_dist_lt_two_delta CT hnc P i).le⟩
  · exact mem_closedThickening_iff.mpr ⟨T.pos (CT.vert (finRotate m i)), right_mem_segment ℝ _ _,
      (offsetPoly_vert_dist_lt_two_delta CT hnc P (finRotate m i)).le⟩

/-- Exact endpoint coordinates `(x_k, h_k)` of `offsetPoly CT P i` and
`offsetPoly CT P (finRotate m i)` in the frame `(CT.chainDir i, CT.rightNormal i)` of chain `i`. -/
theorem offsetPoly_chain_endpoints_coords {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {s m : ℕ} {M : Fin s → TreeSegment V}
    (CT : CornerTour T m) (hnc : T.IsNoncrossing) (hmin : IsMinimalSegmentPartition T M)
    (hs : 2 ≤ s) {G : TreeGeomConsts T CT} {R : ℝ} (P : OffsetParams G R) (i : Fin m) :
    let a := T.pos (CT.vert i)
    let b := T.pos (CT.vert (finRotate m i))
    let u := CT.chainDir i
    let n := CT.rightNormal i
    let L := ‖b - a‖
    (@ite Prop (IsLeafVertex T (CT.vert i)) (Classical.propDecidable _)
      (inner ℝ (offsetPoly CT P i - a) u = -P.δ ∧
        @ite Prop (IsLeafToLeafChain CT i) (Classical.propDecidable _)
          (inner ℝ (offsetPoly CT P i - a) n = P.η)
          (@ite Prop (IsLeafToLeafChain CT ((finRotate m).symm i)) (Classical.propDecidable _)
            (inner ℝ (offsetPoly CT P i - a) n = -P.η)
            (inner ℝ (offsetPoly CT P i - a) n = 0)))
      (|inner ℝ (offsetPoly CT P i - a) u| ≤ P.δ / 4 ∧
        inner ℝ (offsetPoly CT P i - a) n = P.ε)) ∧
    (@ite Prop (IsLeafVertex T (CT.vert (finRotate m i))) (Classical.propDecidable _)
      (inner ℝ (offsetPoly CT P (finRotate m i) - a) u = L + P.δ ∧
        @ite Prop (IsLeafToLeafChain CT i) (Classical.propDecidable _)
          (inner ℝ (offsetPoly CT P (finRotate m i) - a) n = P.η)
          (@ite Prop (IsLeafToLeafChain CT (finRotate m i)) (Classical.propDecidable _)
            (inner ℝ (offsetPoly CT P (finRotate m i) - a) n = -P.η)
            (inner ℝ (offsetPoly CT P (finRotate m i) - a) n = 0)))
      (|inner ℝ (offsetPoly CT P (finRotate m i) - a) u - L| ≤ P.δ / 4 ∧
        inner ℝ (offsetPoly CT P (finRotate m i) - a) n = P.ε)) := by
  classical
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  set a := T.pos (CT.vert i)
  set b := T.pos (CT.vert (finRotate m i))
  set u := CT.chainDir i
  set n := CT.rightNormal i
  set L := ‖b - a‖
  have hu_n : ‖u‖ = 1 := CT.norm_chainDir hnc i
  have hn_n : ‖n‖ = 1 := CT.norm_rightNormal hnc i
  have hun : inner ℝ u n = 0 := by
    rw [show n = -rot90 u from rfl, inner_neg_right, inner_self_rot90, neg_zero]
  have hnu : inner ℝ n u = 0 := by rw [real_inner_comm, hun]
  have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu_n, one_pow]
  have hnn : inner ℝ n n = 1 := by rw [real_inner_self_eq_norm_sq, hn_n, one_pow]
  have hba : b - a = L • u := by
    rw [sub_eq_norm_smul_unitDir, (CT.chain_endpoints_dir hnc i).2]
  constructor
  · split_ifs with hl0 hL1 hL2
    · have hdin_eq : unitDir a (T.pos (CT.dart i).1.1) = u := by
        have hnx := nextDart_at_leaf hnc hl0
        change unitDir a (T.pos (CT.dart i).1.1) =
          unitDir a (T.pos (nextDart T (CT.dart i)).1.2)
        rw [hnx]
      have hdiff : offsetPoly CT P i - a = P.δ • (-u) + P.η • n := by
        rw [offsetPoly_of_isLeaf CT P hl0]; simp only [hL1, ↓reduceIte, a, hdin_eq]
        change a + P.δ • (-u) + P.η • n - a = P.δ • (-u) + P.η • n; abel
      rw [hdiff, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, inner_neg_left, inner_neg_left, huu, hnu,
        hun, hnn]
      exact ⟨by ring, by ring⟩
    · have hdin_eq : unitDir a (T.pos (CT.dart i).1.1) = u := by
        have hnx := nextDart_at_leaf hnc hl0
        change unitDir a (T.pos (CT.dart i).1.1) =
          unitDir a (T.pos (nextDart T (CT.dart i)).1.2)
        rw [hnx]
      have hdiff : offsetPoly CT P i - a = P.δ • (-u) + P.η • (-n) := by
        rw [offsetPoly_of_isLeaf CT P hl0]; simp only [hL1, hL2, ↓reduceIte, a, hdin_eq]
        have hrot : rot90 u = -n := by rw [show n = -rot90 u from rfl, neg_neg]
        rw [hrot]; abel
      rw [hdiff, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, inner_neg_left, inner_neg_left,
        inner_neg_left, inner_neg_left, huu, hnu, hun, hnn]
      exact ⟨by ring, by ring⟩
    · have hdin_eq : unitDir a (T.pos (CT.dart i).1.1) = u := by
        have hnx := nextDart_at_leaf hnc hl0
        change unitDir a (T.pos (CT.dart i).1.1) =
          unitDir a (T.pos (nextDart T (CT.dart i)).1.2)
        rw [hnx]
      have hdiff : offsetPoly CT P i - a = P.δ • (-u) := by
        rw [offsetPoly_of_isLeaf CT P hl0]; simp only [hL1, hL2, ↓reduceIte, a, hdin_eq]; abel
      rw [hdiff, real_inner_smul_left, real_inner_smul_left, inner_neg_left, inner_neg_left,
        huu, hun]
      exact ⟨by ring, by ring⟩
    · have hdin_n : ‖unitDir a (T.pos (CT.dart i).1.1)‖ = 1 :=
        norm_unitDir (fun h ↦ (CT.dart i).2.ne' (hnc_raw.2.1 h))
      obtain ⟨hdst_ne, hadj_out, hdir_ne⟩ := corner_dirs_ne CT hnc hl0
      have hdiff : offsetPoly CT P i - a =
          miterVec (unitDir a (T.pos (CT.dart i).1.1)) u P.ε := by
        rw [offsetPoly_of_not_isLeaf CT P hl0]; abel
      rw [hdiff]
      constructor
      · calc |inner ℝ (miterVec _ u P.ε) u|
            ≤ ‖miterVec _ u P.ε‖ * ‖u‖ := abs_real_inner_le_norm _ _
          _ = ‖miterVec _ u P.ε‖ := by rw [hu_n, mul_one]
          _ ≤ (2 / (1 - inner ℝ _ u)) * P.ε := norm_miterVec_le hdin_n hu_n hdir_ne P.hε_pos.le
          _ ≤ (2 / G.c_gap) * P.ε := mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_left (by norm_num) G.hc_gap
                  (G.hgap (CT.vert i) (CT.dart i).1.1 (nextDart T (CT.dart i)).1.2
                    (CT.dart i).2.symm hadj_out hdst_ne)) P.hε_pos.le
          _ ≤ P.δ / 4 := P.hε_miter
      · exact inner_miterVec_out hdin_n hu_n hdir_ne P.ε
  · set j := finRotate m i
    have hprev_j : (finRotate m).symm j = i := (finRotate m).symm_apply_apply i
    have hdin_j : unitDir b (T.pos (CT.dart j).1.1) = -u := by
      have h1 := CT.chainDart_unitDir i (CT.chainLen_pos i) le_rfl
      rw [CornerTour.chainDart_eq, CT.chain_end i] at h1
      dsimp only [b, u, j]
      rw [← h1, unitDir_symm]; rfl
    have hsplit : offsetPoly CT P j - a = (offsetPoly CT P j - b) + L • u := by
      rw [← hba]; abel
    have hrot_neg : rot90 (-u) = n := by rw [rot90_neg]; rfl
    split_ifs with hl1 hL_i hL_j
    · have hnot_j : ¬ IsLeafToLeafChain CT j := fun hLj ↦
        CT.not_both_adjacent_leafToLeaf hnc hmin hs i ⟨hL_i.1, hL_i.2, hLj.2⟩
      have hdiff : offsetPoly CT P j - b = P.δ • u + P.η • n := by
        rw [offsetPoly_of_isLeaf CT P hl1]
        simp only [hnot_j, hprev_j, hL_i, ↓reduceIte]
        rw [show T.pos (CT.vert j) = b from rfl, hdin_j, neg_neg, hrot_neg]; abel
      rw [hsplit, hdiff, inner_add_left, inner_add_left, inner_add_left, inner_add_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, huu, hnu, hun, hnn]
      exact ⟨by ring, by ring⟩
    · have hdiff : offsetPoly CT P j - b = P.δ • u + P.η • (-n) := by
        rw [offsetPoly_of_isLeaf CT P hl1]
        simp only [hL_j, ↓reduceIte]
        rw [show T.pos (CT.vert j) = b from rfl, hdin_j, neg_neg, hrot_neg]; abel
      rw [hsplit, hdiff, inner_add_left, inner_add_left, inner_add_left, inner_add_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        inner_neg_left, inner_neg_left, huu, hnu, hun, hnn]
      exact ⟨by ring, by ring⟩
    · have hdiff : offsetPoly CT P j - b = P.δ • u := by
        rw [offsetPoly_of_isLeaf CT P hl1]
        simp only [hL_j, hprev_j, hL_i, ↓reduceIte]
        rw [show T.pos (CT.vert j) = b from rfl, hdin_j, neg_neg]; abel
      rw [hsplit, hdiff, inner_add_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, huu, hun]
      exact ⟨by ring, by ring⟩
    · have hdin_n : ‖unitDir b (T.pos (CT.dart j).1.1)‖ = 1 :=
        norm_unitDir (fun h ↦ (CT.dart j).2.ne' (hnc_raw.2.1 h))
      obtain ⟨hdst_ne, hadj_out, hdir_ne⟩ := corner_dirs_ne CT hnc hl1
      have hdiff : offsetPoly CT P j - b =
          miterVec (unitDir b (T.pos (CT.dart j).1.1)) (CT.chainDir j) P.ε := by
        rw [offsetPoly_of_not_isLeaf CT P hl1]; abel
      rw [hsplit, hdiff, inner_add_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, huu, hun, mul_one, mul_zero, add_zero]
      constructor
      · rw [add_sub_cancel_right]
        calc |inner ℝ (miterVec _ (CT.chainDir j) P.ε) u|
            ≤ ‖miterVec _ (CT.chainDir j) P.ε‖ * ‖u‖ := abs_real_inner_le_norm _ _
          _ = ‖miterVec _ (CT.chainDir j) P.ε‖ := by rw [hu_n, mul_one]
          _ ≤ (2 / (1 - inner ℝ _ (CT.chainDir j))) * P.ε :=
                norm_miterVec_le hdin_n (CT.norm_chainDir hnc j) hdir_ne P.hε_pos.le
          _ ≤ (2 / G.c_gap) * P.ε := mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_left (by norm_num) G.hc_gap
                  (G.hgap (CT.vert j) (CT.dart j).1.1 (nextDart T (CT.dart j)).1.2
                    (CT.dart j).2.symm hadj_out hdst_ne)) P.hε_pos.le
          _ ≤ P.δ / 4 := P.hε_miter
      · have hrot_eq : n = rot90 (unitDir b (T.pos (CT.dart j).1.1)) := by
          rw [hdin_j, hrot_neg]
        rw [hrot_eq]
        exact inner_miterVec_in hdin_n (CT.norm_chainDir hnc j) hdir_ne P.ε

/-- **Fundamental Height Trichotomy** along every polygon edge `e_i`: for any point
`z ∈ (offsetPoly CT P).edgeSet ℝ i`, EITHER `0 < inner ℝ (z - T.pos (CT.vert i)) (CT.rightNormal i)`
strictly, OR `z` lies strictly beyond a leaf endpoint of chain `i` (within `< 2 * P.δ` of that leaf
and with longitudinal coordinate strictly outside `[0, L_i]`). -/
theorem offsetPoly_edge_height_or_leaf {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {s m : ℕ} {M : Fin s → TreeSegment V}
    (CT : CornerTour T m) (hnc : T.IsNoncrossing) (hmin : IsMinimalSegmentPartition T M)
    (hs : 2 ≤ s) {G : TreeGeomConsts T CT} {R : ℝ} (P : OffsetParams G R)
    (i : Fin m) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ (offsetPoly CT P).edgeSet ℝ i) :
    let a := T.pos (CT.vert i)
    let b := T.pos (CT.vert (finRotate m i))
    let u := CT.chainDir i
    let n := CT.rightNormal i
    let L := ‖b - a‖
    0 < inner ℝ (z - a) n ∨
    (IsLeafVertex T (CT.vert i) ∧ ¬ IsLeafToLeafChain CT i ∧
      inner ℝ (z - a) u < -P.δ / 2 ∧ ‖z - a‖ < 2 * P.δ) ∨
    (IsLeafVertex T (CT.vert (finRotate m i)) ∧ ¬ IsLeafToLeafChain CT i ∧
      L + P.δ / 2 < inner ℝ (z - a) u ∧ ‖z - b‖ < 2 * P.δ) := by
  classical
  have hcoords := offsetPoly_chain_endpoints_coords CT hnc hmin hs P i
  set a := T.pos (CT.vert i)
  set b := T.pos (CT.vert (finRotate m i))
  set L := ‖b - a‖
  set u := CT.chainDir i
  set n := CT.rightNormal i
  have hL_le : L ≤ G.D_max := G.hD (CT.vert (finRotate m i)) (CT.vert i)
  rw [Polygon.edgeSet, affineSegment_eq_segment] at hz
  rcases hz with ⟨s₀, t₀, hs₀, ht₀, hst₀, rfl⟩
  set p0 := offsetPoly CT P i
  set p1 := offsetPoly CT P (finRotate m i)
  have hcomb : s₀ • p0 + t₀ • p1 - a = s₀ • (p0 - a) + t₀ • (p1 - a) := by
    have : s₀ + t₀ = 1 := hst₀
    calc s₀ • p0 + t₀ • p1 - a
        = s₀ • p0 + t₀ • p1 - (s₀ + t₀) • a := by rw [this, one_smul]
      _ = s₀ • (p0 - a) + t₀ • (p1 - a) := by module
  have hx_eq : inner ℝ (s₀ • p0 + t₀ • p1 - a) u =
      s₀ * inner ℝ (p0 - a) u + t₀ * inner ℝ (p1 - a) u := by
    rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hh_eq : inner ℝ (s₀ • p0 + t₀ • p1 - a) n =
      s₀ * inner ℝ (p0 - a) n + t₀ * inner ℝ (p1 - a) n := by
    rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  by_cases hpos : 0 < inner ℝ (s₀ • p0 + t₀ • p1 - a) n
  · exact Or.inl hpos
  · push Not at hpos
    rw [hh_eq] at hpos
    have hprod_lt : ∀ (c w : ℝ), 0 ≤ w → w ≤ 2 * (G.D_max + P.δ) →
        c * (P.ε + P.η) ≤ P.η → c * w < P.δ / 2 := by
      intro c w hw_nn hw_le hc_sm
      have h1 : (c * w) * (P.ε + P.η) ≤ w * P.η := by
        have hmul := mul_le_mul_of_nonneg_left hc_sm hw_nn
        linarith only [hmul]
      have h2 : w * P.η ≤ 2 * (G.D_max + P.δ) * P.η :=
        mul_le_mul_of_nonneg_right hw_le P.hη_pos.le
      have h3 : 2 * (G.D_max + P.δ) * P.η ≤ P.ε * P.δ / 4 := by linarith only [P.hη_cross]
      have h4 : P.ε * P.δ / 4 < (P.δ / 2) * (P.ε + P.η) := by
        have hεd : 0 < P.ε * P.δ := mul_pos P.hε_pos P.hδ_pos
        have hηd : 0 < P.η * P.δ := mul_pos P.hη_pos P.hδ_pos
        linarith only [hεd, hηd]
      have h5 : (c * w) * (P.ε + P.η) < (P.δ / 2) * (P.ε + P.η) := by linarith only [h1, h2, h3, h4]
      exact lt_of_mul_lt_mul_right h5 (by linarith only [P.hε_pos, P.hη_pos])
    have hM1 : 1 ≤ 2 / G.c_gap := by rw [one_le_div G.hc_gap]; exact G.hc_gap_le
    have hε_le : P.ε ≤ P.δ / 4 :=
      le_trans (by simpa using mul_le_mul_of_nonneg_right hM1 P.hε_pos.le) P.hε_miter
    have hη_lt : P.η < P.δ / 2 := by linarith only [P.hη_eps, hε_le, P.hδ_pos]
    have hD_nn : 0 ≤ G.D_max := le_trans (norm_nonneg (b - a)) hL_le
    by_cases hl0 : IsLeafVertex T (CT.vert i) <;>
    by_cases hl1 : IsLeafVertex T (CT.vert (finRotate m i))
    · have hL2L : IsLeafToLeafChain CT i := ⟨hl0, hl1⟩
      have hc0 := hcoords.1; simp only [hl0, hL2L, ↓reduceIte] at hc0
      have hc1 := hcoords.2; simp only [hl1, hL2L, ↓reduceIte] at hc1
      rw [hc0.2, hc1.2, ← add_mul, hst₀, one_mul] at hpos
      linarith only [hpos, P.hη_pos]
    · have hnotL2L : ¬ IsLeafToLeafChain CT i := fun h ↦ hl1 h.2
      have hc0 := hcoords.1; simp only [hl0, hnotL2L, ↓reduceIte] at hc0
      have hc1 := hcoords.2; simp only [hl1, ↓reduceIte] at hc1
      have hh0_ge : -P.η ≤ inner ℝ (p0 - a) n := by
        split_ifs at hc0 with h
        · linarith only [hc0.2]
        · linarith only [hc0.2, P.hη_pos]
      have hx1_le : inner ℝ (p1 - a) u ≤ L + P.δ / 4 := by linarith only [(abs_le.mp hc1.1).2]
      have ht_small : t₀ * (P.ε + P.η) ≤ P.η := by
        have h1 : s₀ * (-P.η) ≤ s₀ * inner ℝ (p0 - a) n := mul_le_mul_of_nonneg_left hh0_ge hs₀
        rw [hc1.2] at hpos
        have hs0_eq : s₀ = 1 - t₀ := by linarith only [hst₀]
        have h2 : (1 - t₀) * (-P.η) + t₀ * P.ε ≤ 0 := by rw [← hs0_eq]; linarith only [h1, hpos]
        linarith only [h2]
      have ht_x : t₀ * (L + P.δ + P.δ / 4) < P.δ / 2 :=
        hprod_lt t₀ (L + P.δ + P.δ / 4) (by linarith only [norm_nonneg (b - a), P.hδ_pos])
          (by linarith only [hL_le, hD_nn, P.hδ_pos]) ht_small
      have hx_lt : inner ℝ (s₀ • p0 + t₀ • p1 - a) u < -P.δ / 2 := by
        rw [hx_eq, hc0.1]
        have h1 : t₀ * inner ℝ (p1 - a) u ≤ t₀ * (L + P.δ / 4) :=
          mul_le_mul_of_nonneg_left hx1_le ht₀
        have hs0_eq : s₀ = 1 - t₀ := by linarith only [hst₀]
        rw [hs0_eq]; linarith only [h1, ht_x]
      have hdist : ‖s₀ • p0 + t₀ • p1 - a‖ < 2 * P.δ := by
        have hp0a : ‖p0 - a‖ ≤ P.δ + P.η := offsetPoly_vert_dist CT hnc P i
        have hnorm_p1 : ‖p1 - a‖ ≤ L + 2 * P.δ := by
          have htri : ‖p1 - a‖ ≤ ‖p1 - b‖ + ‖b - a‖ := by
            have : p1 - a = (p1 - b) + (b - a) := by abel
            rw [this]; exact norm_add_le _ _
          linarith only [htri, offsetPoly_vert_dist_lt_two_delta CT hnc P (finRotate m i)]
        have ht_norm : t₀ * (L + 2 * P.δ) < P.δ / 2 :=
          hprod_lt t₀ (L + 2 * P.δ) (by linarith only [norm_nonneg (b - a), P.hδ_pos])
            (by linarith only [hL_le, hD_nn, P.hδ_pos]) ht_small
        calc ‖s₀ • p0 + t₀ • p1 - a‖
            = ‖s₀ • (p0 - a) + t₀ • (p1 - a)‖ := by rw [hcomb]
          _ ≤ ‖s₀ • (p0 - a)‖ + ‖t₀ • (p1 - a)‖ := norm_add_le _ _
          _ = s₀ * ‖p0 - a‖ + t₀ * ‖p1 - a‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hs₀, Real.norm_of_nonneg ht₀]
          _ ≤ 1 * (P.δ + P.η) + t₀ * (L + 2 * P.δ) :=
              add_le_add (mul_le_mul (by linarith only [ht₀,
                hst₀]) hp0a (norm_nonneg _) zero_le_one)
                (mul_le_mul_of_nonneg_left hnorm_p1 ht₀)
          _ < 2 * P.δ := by linarith only [hη_lt, ht_norm]
      exact Or.inr (Or.inl ⟨hl0, hnotL2L, hx_lt, hdist⟩)
    · have hnotL2L : ¬ IsLeafToLeafChain CT i := fun h ↦ hl0 h.1
      have hc0 := hcoords.1; simp only [hl0, ↓reduceIte] at hc0
      have hc1 := hcoords.2; simp only [hl1, hnotL2L, ↓reduceIte] at hc1
      have hh1_ge : -P.η ≤ inner ℝ (p1 - a) n := by
        split_ifs at hc1 with h
        · linarith only [hc1.2]
        · linarith only [hc1.2, P.hη_pos]
      have hx0_ge : -(P.δ / 4) ≤ inner ℝ (p0 - a) u := (abs_le.mp hc0.1).1
      have hs_small : s₀ * (P.ε + P.η) ≤ P.η := by
        have h1 : t₀ * (-P.η) ≤ t₀ * inner ℝ (p1 - a) n := mul_le_mul_of_nonneg_left hh1_ge ht₀
        rw [hc0.2] at hpos
        have ht0_eq : t₀ = 1 - s₀ := by linarith only [hst₀]
        have h2 : s₀ * P.ε + (1 - s₀) * (-P.η) ≤ 0 := by rw [← ht0_eq]; linarith only [h1, hpos]
        linarith only [h2]
      have hs_x : s₀ * (L + P.δ + P.δ / 4) < P.δ / 2 :=
        hprod_lt s₀ (L + P.δ + P.δ / 4) (by linarith only [norm_nonneg (b - a), P.hδ_pos])
          (by linarith only [hL_le, hD_nn, P.hδ_pos]) hs_small
      have hx_gt : L + P.δ / 2 < inner ℝ (s₀ • p0 + t₀ • p1 - a) u := by
        rw [hx_eq, hc1.1]
        have h1 : s₀ * (-(P.δ / 4)) ≤ s₀ * inner ℝ (p0 - a) u :=
          mul_le_mul_of_nonneg_left hx0_ge hs₀
        have ht0_eq : t₀ = 1 - s₀ := by linarith only [hst₀]
        rw [ht0_eq]; linarith only [h1, hs_x]
      have hdist : ‖s₀ • p0 + t₀ • p1 - b‖ < 2 * P.δ := by
        have hcomb_b : s₀ • p0 + t₀ • p1 - b = s₀ • (p0 - b) + t₀ • (p1 - b) := by
          have : s₀ + t₀ = 1 := hst₀
          calc s₀ • p0 + t₀ • p1 - b
              = s₀ • p0 + t₀ • p1 - (s₀ + t₀) • b := by rw [this, one_smul]
            _ = s₀ • (p0 - b) + t₀ • (p1 - b) := by module
        have hp1b : ‖p1 - b‖ ≤ P.δ + P.η := offsetPoly_vert_dist CT hnc P (finRotate m i)
        have hnorm_p0 : ‖p0 - b‖ ≤ L + 2 * P.δ := by
          have htri : ‖p0 - b‖ ≤ ‖p0 - a‖ + ‖b - a‖ := by
            have : p0 - b = (p0 - a) - (b - a) := by abel
            rw [this]; exact norm_sub_le _ _
          linarith only [htri, offsetPoly_vert_dist_lt_two_delta CT hnc P i]
        have hs_norm : s₀ * (L + 2 * P.δ) < P.δ / 2 :=
          hprod_lt s₀ (L + 2 * P.δ) (by linarith only [norm_nonneg (b - a), P.hδ_pos])
            (by linarith only [hL_le, hD_nn, P.hδ_pos]) hs_small
        calc ‖s₀ • p0 + t₀ • p1 - b‖
            = ‖s₀ • (p0 - b) + t₀ • (p1 - b)‖ := by rw [hcomb_b]
          _ ≤ ‖s₀ • (p0 - b)‖ + ‖t₀ • (p1 - b)‖ := norm_add_le _ _
          _ = s₀ * ‖p0 - b‖ + t₀ * ‖p1 - b‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hs₀, Real.norm_of_nonneg ht₀]
          _ ≤ s₀ * (L + 2 * P.δ) + 1 * (P.δ + P.η) :=
              add_le_add (mul_le_mul_of_nonneg_left hnorm_p0 hs₀)
                (mul_le_mul (by linarith only [hs₀, hst₀]) hp1b (norm_nonneg _) zero_le_one)
          _ < 2 * P.δ := by linarith only [hη_lt, hs_norm]
      exact Or.inr (Or.inr ⟨hl1, hnotL2L, hx_gt, hdist⟩)
    · have hc0 := hcoords.1; simp only [hl0, ↓reduceIte] at hc0
      have hc1 := hcoords.2; simp only [hl1, ↓reduceIte] at hc1
      rw [hc0.2, hc1.2, ← add_mul, hst₀, one_mul] at hpos
      linarith only [hpos, P.hε_pos]

/-- Near any non-leaf vertex `v` lying on chain `k`, every point `z` of offset edge `k` within
distance `G.d_vert / 2` of `T.pos v` lies in the open angular wedge around `T.pos v` of the
unique dart of chain `k` entering `v`. -/
theorem offsetPoly_edge_mem_openWedge_of_nonleaf {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {s m : ℕ} {M : Fin s → TreeSegment V}
    (CT : CornerTour T m) (hnc : T.IsNoncrossing) (hmin : IsMinimalSegmentPartition T M)
    (hs : 2 ≤ s) {G : TreeGeomConsts T CT} {R : ℝ} (P : OffsetParams G R)
    {k : Fin m} {v : V} (hv_notLeaf : ¬ IsLeafVertex T v)
    {rk : ℕ} (hrk : rk ∈ Finset.Icc 1 (CT.chainLen k))
    (hvk : v ∈ s((CT.chainDart k rk).1.1, (CT.chainDart k rk).1.2))
    {z : EuclideanSpace ℝ (Fin 2)} (hzk : z ∈ (offsetPoly CT P).edgeSet ℝ k)
    (hz_close : ‖z - T.pos v‖ < G.d_vert / 2) :
    ∃ dk : TreeDart T, dk.1.2 = v ∧
      (dk = CT.dart k ∨ dk = CT.dart (finRotate m k) ∨
        ∃ r₀, 1 ≤ r₀ ∧ r₀ < CT.chainLen k ∧ dk = CT.chainDart k r₀) ∧
      z ∈ OpenWedge (T.pos v) (unitDir (T.pos v) (T.pos dk.1.1))
        (unitDir (T.pos v) (T.pos (ccwNext T v dk.1.1))) := by
  classical
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  set ak := T.pos (CT.vert k)
  set bk := T.pos (CT.vert (finRotate m k))
  set uk := CT.chainDir k
  set nk := CT.rightNormal k
  set Lk := ‖bk - ak‖
  have huk_n : ‖uk‖ = 1 := CT.norm_chainDir hnc k
  have hunk : inner ℝ uk nk = 0 := by
    rw [show nk = -rot90 uk from rfl, inner_neg_right, inner_self_rot90, neg_zero]
  have hv_on : T.pos v ∈ CT.chainSeg k := by
    rw [CT.chainSeg_eq_biUnion hnc k]
    refine Set.mem_iUnion₂.mpr ⟨rk, hrk, ?_⟩
    rcases Sym2.mem_iff.mp hvk with rfl | rfl
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _
  have hvn0 : inner ℝ (T.pos v - ak) nk = 0 := by
    rcases hv_on with ⟨s₁, t₁, _, _, hst₁, hveq⟩
    have hba : bk - ak = Lk • uk := by
      rw [sub_eq_norm_smul_unitDir, (CT.chain_endpoints_dir hnc k).2]
    have hdisp : T.pos v - ak = (t₁ * Lk) • uk := by
      rw [← hveq, ← smul_smul, ← hba]; dsimp only [ak, bk]
      have : s₁ = 1 - t₁ := by linarith
      rw [this]; module
    rw [hdisp, real_inner_smul_left, hunk, mul_zero]
  have hzn_pos : 0 < inner ℝ (z - ak) nk := by
    rcases offsetPoly_edge_height_or_leaf CT hnc hmin hs P k hzk with
      hpos | ⟨hl0, _, _, hdist⟩ | ⟨hl1, _, _, hdist⟩
    · exact hpos
    · exfalso
      have hv_ne : v ≠ CT.vert k := fun h ↦ hv_notLeaf (h ▸ hl0)
      have hdv := G.hvert v (CT.vert k) hv_ne
      have htri : ‖T.pos v - ak‖ ≤ ‖z - T.pos v‖ + ‖z - ak‖ := by
        have : T.pos v - ak = (z - ak) - (z - T.pos v) := by abel
        rw [this]; linarith [norm_sub_le (z - ak) (z - T.pos v)]
      have h2δ : 2 * P.δ < G.d_vert / 2 := by
        have : 0 ≤ Real.sqrt (2 / G.c_gap) := Real.sqrt_nonneg _
        nlinarith [P.hδ_ray, P.hδ_pos]
      linarith
    · exfalso
      have hv_ne : v ≠ CT.vert (finRotate m k) := fun h ↦ hv_notLeaf (h ▸ hl1)
      have hdv := G.hvert v (CT.vert (finRotate m k)) hv_ne
      have htri : ‖T.pos v - bk‖ ≤ ‖z - T.pos v‖ + ‖z - bk‖ := by
        have : T.pos v - bk = (z - bk) - (z - T.pos v) := by abel
        rw [this]; linarith [norm_sub_le (z - bk) (z - T.pos v)]
      have h2δ : 2 * P.δ < G.d_vert / 2 := by
        have : 0 ≤ Real.sqrt (2 / G.c_gap) := Real.sqrt_nonneg _
        nlinarith [P.hδ_ray, P.hδ_pos]
      linarith
  have hzv_n : 0 < inner ℝ (z - T.pos v) nk := by
    have : z - T.pos v = (z - ak) - (T.pos v - ak) := by abel
    rw [this, inner_sub_left, hvn0, sub_zero]; exact hzn_pos
  by_cases hv_s : v = CT.vert k
  · refine ⟨CT.dart k, hv_s.symm, Or.inl rfl, ?_⟩
    subst hv_s
    have hdin_n : ‖unitDir ak (T.pos (CT.dart k).1.1)‖ = 1 :=
      norm_unitDir (fun h ↦ (CT.dart k).2.ne' (hnc_raw.2.1 h))
    obtain ⟨_, _, hdir_ne⟩ := corner_dirs_ne CT hnc hv_notLeaf
    have hcr_out : 0 < cross2 (z - ak) uk := by
      have : cross2 (z - ak) uk = inner ℝ (z - ak) nk := by
        rw [show nk = -rot90 uk from rfl, inner_neg_right, inner_rot90_right, neg_neg]
      rw [this]; exact hzn_pos
    have hccw_dir : unitDir ak (T.pos (ccwNext T (CT.vert k) (CT.dart k).1.1)) = uk := by
      dsimp only [ak, uk, CornerTour.chainDir_eq]; rw [nextDart_dst]; rfl
    rw [hccw_dir]
    refine mem_openWedge_of_cross2_out hdin_n huk_n hdir_ne hcr_out (fun hcv ↦ ?_)
    rw [Polygon.edgeSet, affineSegment_eq_segment] at hzk
    rcases hzk with ⟨s₀, t₀, hs₀, ht₀, hst₀, rfl⟩
    have hcomb : s₀ • offsetPoly CT P k + t₀ • offsetPoly CT P (finRotate m k) - ak =
        s₀ • (offsetPoly CT P k - ak) + t₀ • (offsetPoly CT P (finRotate m k) - ak) := by
      have : s₀ + t₀ = 1 := hst₀
      calc s₀ • offsetPoly CT P k + t₀ • offsetPoly CT P (finRotate m k) - ak
          = s₀ • offsetPoly CT P k + t₀ • offsetPoly CT P (finRotate m k) - (s₀ + t₀) • ak := by
              rw [this, one_smul]
        _ = _ := by module
    rw [hcomb, ← inner_rot90_left, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, inner_rot90_left, inner_rot90_left]
    have hp0_eq : offsetPoly CT P k - ak =
        miterVec (unitDir ak (T.pos (CT.dart k).1.1)) uk P.ε := by
      rw [offsetPoly_of_not_isLeaf CT P hv_notLeaf]; abel
    have hcr0 : cross2 (unitDir ak (T.pos (CT.dart k).1.1)) (offsetPoly CT P k - ak) = P.ε := by
      rw [hp0_eq]; exact cross2_in_miterVec hdin_n huk_n hdir_ne P.ε
    have hcr1 : 0 < cross2 (unitDir ak (T.pos (CT.dart k).1.1))
        (offsetPoly CT P (finRotate m k) - ak) := by
      have hsplit : offsetPoly CT P (finRotate m k) - ak =
          Lk • uk + (offsetPoly CT P (finRotate m k) - bk) := by
        have hba : bk - ak = Lk • uk := by
          rw [sub_eq_norm_smul_unitDir, (CT.chain_endpoints_dir hnc k).2]
        rw [← hba]; abel
      rw [hsplit, ← inner_rot90_left, inner_add_right, real_inner_smul_right,
        inner_rot90_left, inner_rot90_left]
      have hL_ge : G.d_vert ≤ Lk := G.hvert (CT.vert (finRotate m k)) (CT.vert k)
        (fun h ↦ (CT.chain_endpoints_dir hnc k).1 (congrArg T.pos h.symm))
      have hcr_ge : G.s_sin ≤ cross2 (unitDir ak (T.pos (CT.dart k).1.1)) uk := by
        have := G.hsin k hv_notLeaf; rwa [abs_of_pos hcv] at this
      have herr : |cross2 (unitDir ak (T.pos (CT.dart k).1.1))
          (offsetPoly CT P (finRotate m k) - bk)| < 2 * P.δ := by
        calc |cross2 _ _| ≤ ‖unitDir ak (T.pos (CT.dart k).1.1)‖ *
              ‖offsetPoly CT P (finRotate m k) - bk‖ := cross2_le_norm_mul_norm _ _
          _ < 1 * (2 * P.δ) := by
              rw [hdin_n]; linarith [offsetPoly_vert_dist_lt_two_delta CT hnc P (finRotate m k)]
          _ = 2 * P.δ := one_mul _
      have hlow : G.d_vert * G.s_sin ≤ Lk * cross2 (unitDir ak (T.pos (CT.dart k).1.1)) uk :=
        mul_le_mul hL_ge hcr_ge G.hs_sin.le (norm_nonneg _)
      linarith [(abs_lt.mp herr).1, P.hδ_sin, P.hδ_pos]
    rw [hcr0]
    rcases eq_or_lt_of_le hs₀ with rfl | hs_pos
    · have : t₀ = 1 := by linarith
      rw [this]; linarith
    · nlinarith [P.hε_pos]
  · by_cases hv_e : v = CT.vert (finRotate m k)
    · set k' := finRotate m k
      refine ⟨CT.dart k', hv_e.symm, Or.inr (Or.inl rfl), ?_⟩
      subst hv_e
      have hdin_k' : unitDir bk (T.pos (CT.dart k').1.1) = -uk := by
        have h1 := CT.chainDart_unitDir k (CT.chainLen_pos k) le_rfl
        rw [CornerTour.chainDart_eq, CT.chain_end k] at h1
        dsimp only [bk, uk, k']
        rw [← h1, unitDir_symm]; rfl
      have hdin_n : ‖unitDir bk (T.pos (CT.dart k').1.1)‖ = 1 := by
        rw [hdin_k', norm_neg]; exact huk_n
      obtain ⟨_, _, hdir_ne⟩ := corner_dirs_ne CT hnc hv_notLeaf
      have hcr_in : 0 < cross2 (unitDir bk (T.pos (CT.dart k').1.1)) (z - bk) := by
        rw [hdin_k', ← inner_rot90_left, rot90_neg, real_inner_comm]
        exact hzv_n
      have hccw_dir : unitDir bk (T.pos (ccwNext T (CT.vert k') (CT.dart k').1.1)) =
          CT.chainDir k' := by
        dsimp only [bk, CornerTour.chainDir_eq]; rw [nextDart_dst]; rfl
      rw [hccw_dir]
      refine mem_openWedge_of_cross2_in hdin_n (CT.norm_chainDir hnc k') hdir_ne hcr_in
        (fun hcv ↦ ?_)
      rw [Polygon.edgeSet, affineSegment_eq_segment] at hzk
      rcases hzk with ⟨s₀, t₀, hs₀, ht₀, hst₀, rfl⟩
      have hcomb : s₀ • offsetPoly CT P k + t₀ • offsetPoly CT P k' - bk =
          s₀ • (offsetPoly CT P k - bk) + t₀ • (offsetPoly CT P k' - bk) := by
        have : s₀ + t₀ = 1 := hst₀
        calc s₀ • offsetPoly CT P k + t₀ • offsetPoly CT P k' - bk
            = s₀ • offsetPoly CT P k + t₀ • offsetPoly CT P k' - (s₀ + t₀) • bk := by
                rw [this, one_smul]
          _ = _ := by module
      have hlin : cross2 (s₀ • (offsetPoly CT P k - bk) + t₀ • (offsetPoly CT P k' - bk))
          (CT.chainDir k') =
          s₀ * cross2 (offsetPoly CT P k - bk) (CT.chainDir k') +
          t₀ * cross2 (offsetPoly CT P k' - bk) (CT.chainDir k') := by
        simp only [cross2_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hcomb, hlin]
      have hp1_eq : offsetPoly CT P k' - bk =
          miterVec (unitDir bk (T.pos (CT.dart k').1.1)) (CT.chainDir k') P.ε := by
        rw [offsetPoly_of_not_isLeaf CT P hv_notLeaf]; abel
      have hcr1 : cross2 (offsetPoly CT P k' - bk) (CT.chainDir k') = P.ε := by
        rw [hp1_eq]; exact cross2_miterVec_out hdin_n (CT.norm_chainDir hnc k') hdir_ne P.ε
      have hcr0 : 0 < cross2 (offsetPoly CT P k - bk) (CT.chainDir k') := by
        have hsplit : offsetPoly CT P k - bk = Lk • (-uk) + (offsetPoly CT P k - ak) := by
          have hba : bk - ak = Lk • uk := by
            rw [sub_eq_norm_smul_unitDir, (CT.chain_endpoints_dir hnc k).2]
          rw [smul_neg, ← hba]; abel
        have hlin2 : cross2 (Lk • (-uk) + (offsetPoly CT P k - ak)) (CT.chainDir k') =
            Lk * cross2 (-uk) (CT.chainDir k') +
            cross2 (offsetPoly CT P k - ak) (CT.chainDir k') := by
          simp only [cross2_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hsplit, hlin2, ← hdin_k']
        have hL_ge : G.d_vert ≤ Lk := G.hvert (CT.vert k') (CT.vert k)
          (fun h ↦ (CT.chain_endpoints_dir hnc k).1 (congrArg T.pos h.symm))
        have hcr_ge : G.s_sin ≤ cross2 (unitDir bk (T.pos (CT.dart k').1.1)) (CT.chainDir k') := by
          have := G.hsin k' hv_notLeaf; rwa [abs_of_pos hcv] at this
        have herr : |cross2 (offsetPoly CT P k - ak) (CT.chainDir k')| < 2 * P.δ := by
          calc |cross2 _ _| ≤ ‖offsetPoly CT P k - ak‖ * ‖CT.chainDir k'‖ :=
                cross2_le_norm_mul_norm _ _
            _ < (2 * P.δ) * 1 := by
                rw [CT.norm_chainDir hnc k']
                linarith [offsetPoly_vert_dist_lt_two_delta CT hnc P k]
            _ = 2 * P.δ := mul_one _
        have hlow : G.d_vert * G.s_sin ≤
            Lk * cross2 (unitDir bk (T.pos (CT.dart k').1.1)) (CT.chainDir k') :=
          mul_le_mul hL_ge hcr_ge G.hs_sin.le (norm_nonneg _)
        linarith [(abs_lt.mp herr).1, P.hδ_sin, P.hδ_pos]
      rw [hcr1]
      rcases eq_or_lt_of_le ht₀ with rfl | ht_pos
      · have : s₀ = 1 := by linarith
        rw [this]; linarith
      · nlinarith [P.hε_pos]
    · have hrk' := Finset.mem_Icc.mp hrk
      have ⟨r₀, hr₀_lo, hr₀_hi, hv_r₀⟩ :
          ∃ r₀ : ℕ, 1 ≤ r₀ ∧ r₀ < CT.chainLen k ∧ (CT.chainDart k r₀).1.2 = v := by
        rcases Sym2.mem_iff.mp hvk with h1 | h1
        · rcases eq_or_lt_of_le hrk'.1 with rfl | hgt
          · exfalso; apply hv_s; change v = (CT.dart k).1.2
            rw [h1, CornerTour.chainDart_eq, Function.iterate_one, nextDart_src]
          · refine ⟨rk - 1, by omega, by omega, ?_⟩
            have hstep : (CT.chainDart k rk).1.1 = (CT.chainDart k (rk - 1)).1.2 := by
              rw [CornerTour.chainDart_eq, show rk = (rk - 1) + 1 by omega,
                Function.iterate_succ_apply', nextDart_src]; rfl
            rw [← hstep, ← h1]
        · rcases eq_or_lt_of_le hrk'.2 with hEq | hlt
          · exfalso; apply hv_e; rw [h1, hEq, CornerTour.chainDart_eq, CT.chain_end k]; rfl
          · exact ⟨rk, hrk'.1, hlt, h1.symm⟩
      set dv := CT.chainDart k r₀
      have hstr := CT.chain_mid_straight k r₀ hr₀_lo hr₀_hi
      refine ⟨dv, hv_r₀, Or.inr (Or.inr ⟨r₀, hr₀_lo, hr₀_hi, rfl⟩), ?_⟩
      have hdin_v : unitDir (T.pos v) (T.pos dv.1.1) = -uk := by
        rw [← hv_r₀, unitDir_symm, CT.chainDart_unitDir k hr₀_lo hr₀_hi.le]
      have hdout_v : unitDir (T.pos v) (T.pos (ccwNext T v dv.1.1)) = uk := by
        have hstr' : IsStraightCorner T dv := hstr
        rw [isStraightCorner_iff, nextDart_dst, hv_r₀] at hstr'
        rw [hstr', hdin_v, neg_neg]
      have hcr_in : 0 < cross2 (unitDir (T.pos v) (T.pos dv.1.1)) (z - T.pos v) := by
        rw [hdin_v, ← inner_rot90_left, rot90_neg, real_inner_comm]
        exact hzv_n
      have hcr_0 : cross2 (unitDir (T.pos v) (T.pos dv.1.1))
          (unitDir (T.pos v) (T.pos (ccwNext T v dv.1.1))) = 0 := by
        rw [hdin_v, hdout_v, cross2_eq]; simp only [PiLp.neg_apply]; ring
      have hne_dir : unitDir (T.pos v) (T.pos dv.1.1) ≠
          unitDir (T.pos v) (T.pos (ccwNext T v dv.1.1)) := by
        rw [hdin_v, hdout_v]; intro h
        have h0 : uk = 0 := by
          have h2 : (2 : ℝ) • uk = 0 := by
            rw [two_smul]; conv_lhs => lhs; rw [← neg_neg uk, h]
            exact neg_add_cancel uk
          exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
        rw [h0, norm_zero] at huk_n; norm_num at huk_n
      exact mem_openWedge_of_cross2_in (by rw [hdin_v, norm_neg]; exact huk_n)
        (by rw [hdout_v]; exact huk_n) hne_dir hcr_in (fun h ↦ by linarith)

/-- Every edge of `offsetPoly CT P` is completely disjoint from `T.pointSet`. -/
theorem offsetPoly_disjoint_tree {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {s m : ℕ} {M : Fin s → TreeSegment V}
    (CT : CornerTour T m) (hnc : T.IsNoncrossing) (hmin : IsMinimalSegmentPartition T M)
    (hs : 2 ≤ s) {G : TreeGeomConsts T CT} {R : ℝ} (P : OffsetParams G R) :
    Disjoint T.pointSet ((offsetPoly CT P).boundary ℝ) := by
  classical
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  rw [Set.disjoint_left]
  intro z hzT hzbd
  rw [Polygon.boundary, Set.mem_iUnion] at hzbd
  rcases hzbd with ⟨i, hzi⟩
  have ⟨x, y, hxy, hz_seg⟩ : ∃ x y : V, T.graph.Adj x y ∧ z ∈ segment ℝ (T.pos x) (T.pos y) := by
    rw [GeometricTree.mem_pointSet_iff] at hzT
    rcases hzT with ⟨v, rfl⟩ | ⟨u, w, huw, hseg⟩
    · have hconn := hnc_raw.1.connected
      have hcard2 : 2 ≤ Fintype.card V := by
        have hne := (CT.chain_endpoints_dir hnc i).1
        have hsub : ({CT.vert i, CT.vert (finRotate m i)} : Finset V) ⊆ Finset.univ :=
          Finset.subset_univ _
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair (fun h ↦ hne (congrArg T.pos h)), Finset.card_univ] at hc; exact hc
      obtain ⟨w, hvw⟩ : ∃ w : V, T.graph.Adj v w := by
        obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
        by_cases hva : v = a
        · subst hva
          cases p : (hconn v b).some with
          | nil => exact (hab rfl).elim
          | cons h1 _ => exact ⟨_, h1⟩
        · cases p : (hconn v a).some with
          | nil => exact (hva rfl).elim
          | cons h1 _ => exact ⟨_, h1⟩
      exact ⟨v, w, hvw, left_mem_segment ℝ _ _⟩
    · exact ⟨u, w, huw, hseg⟩
  obtain ⟨y_c, hy_c, hzy_c⟩ :=
    mem_closedThickening_iff.mp (offsetPoly_edge_subset_thickening CT hnc P i hzi)
  rw [CT.chainSeg_eq_biUnion hnc i] at hy_c
  simp only [Set.mem_iUnion, exists_prop] at hy_c
  obtain ⟨r, hr, hy_r⟩ := hy_c
  set dr := CT.chainDart i r
  by_cases hdisj_v : ∀ v : V, ¬(v ∈ s(x, y) ∧ v ∈ s(dr.1.1, dr.1.2))
  · have hsep := G.hsep s(x, y) ((SimpleGraph.mem_edgeSet ..).mpr hxy)
      s(dr.1.1, dr.1.2) ((SimpleGraph.mem_edgeSet ..).mpr dr.2) hdisj_v
      z (by simpa [GeometricTree.sym2Segment_mk] using hz_seg)
      y_c (by simpa [GeometricTree.sym2Segment_mk] using hy_r)
    linarith [P.hδ_sep, P.hδ_pos]
  · push Not at hdisj_v
    obtain ⟨v, hv1, hv2⟩ := hdisj_v
    have ⟨w_t, hvw_t, hz_vw⟩ : ∃ w_t : V, T.graph.Adj v w_t ∧
        z ∈ segment ℝ (T.pos v) (T.pos w_t) := by
      rcases Sym2.mem_iff.mp hv1 with rfl | rfl
      · exact ⟨y, hxy, hz_seg⟩
      · exact ⟨x, hxy.symm, segment_symm ℝ (T.pos x) (T.pos v) ▸ hz_seg⟩
    set a := T.pos (CT.vert i)
    set b := T.pos (CT.vert (finRotate m i))
    set u := CT.chainDir i
    set n := CT.rightNormal i
    set L := ‖b - a‖
    have hu_n : ‖u‖ = 1 := CT.norm_chainDir hnc i
    have hun : inner ℝ u n = 0 := by
      rw [show n = -rot90 u from rfl, inner_neg_right, inner_self_rot90, neg_zero]
    have hv_on : T.pos v ∈ CT.chainSeg i := by
      rw [CT.chainSeg_eq_biUnion hnc i]
      refine Set.mem_iUnion₂.mpr ⟨r, hr, ?_⟩
      rcases Sym2.mem_iff.mp hv2 with rfl | rfl
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _
    have ⟨t_v, htv0, htvL, hv_disp⟩ : ∃ t_v : ℝ, 0 ≤ t_v ∧ t_v ≤ L ∧ T.pos v - a = t_v • u := by
      rcases hv_on with ⟨s₁, t₁, hs₁, ht₁, hst₁, hveq⟩
      change s₁ • a + t₁ • b = T.pos v at hveq
      have hba : b - a = L • u := by
        rw [sub_eq_norm_smul_unitDir, (CT.chain_endpoints_dir hnc i).2]
      refine ⟨t₁ * L, mul_nonneg ht₁ (norm_nonneg _), by nlinarith [norm_nonneg (b - a)], ?_⟩
      rw [← hveq, ← smul_smul, ← hba]
      have hs₁' : s₁ = 1 - t₁ := by linarith
      rw [hs₁']; module
    by_cases hcol : unitDir (T.pos v) (T.pos w_t) = u ∨ unitDir (T.pos v) (T.pos w_t) = -u
    · have hzn0 : inner ℝ (z - a) n = 0 := by
        rcases hz_vw with ⟨s₁, t₁, hs₁, ht₁, hst₁, rfl⟩
        have hcomb : s₁ • T.pos v + t₁ • T.pos w_t - a =
            (T.pos v - a) + t₁ • (T.pos w_t - T.pos v) := by
          have : s₁ = 1 - t₁ := by linarith
          rw [this]; module
        rw [hcomb, hv_disp, sub_eq_norm_smul_unitDir (T.pos v) (T.pos w_t), inner_add_left,
          real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, hun, mul_zero, zero_add]
        rcases hcol with h | h <;> rw [h]
        · rw [hun, mul_zero, mul_zero]
        · rw [inner_neg_left, hun, neg_zero, mul_zero, mul_zero]
      rcases offsetPoly_edge_height_or_leaf CT hnc hmin hs P i hzi with
        hpos | ⟨hl0, _, hlt, _⟩ | ⟨hl1, _, hgt, _⟩
      · linarith
      · by_cases hv0 : v = CT.vert i
        · subst hv0
          obtain ⟨w₀, _, huniq⟩ := (isLeafVertex_iff T _).mp hl0
          have hnd_adj : T.graph.Adj (CT.vert i) (nextDart T (CT.dart i)).1.2 := by
            change T.graph.Adj (CT.dart i).1.2 (nextDart T (CT.dart i)).1.2
            rw [← nextDart_src T (CT.dart i)]
            exact (nextDart T (CT.dart i)).2
          have hw_eq : w_t = (nextDart T (CT.dart i)).1.2 :=
            (huniq w_t hvw_t).trans (huniq _ hnd_adj).symm
          rw [hw_eq] at hz_vw
          rcases hz_vw with ⟨s₁, t₁, hs₁, ht₁, hst₁, rfl⟩
          have hdir_nd : unitDir a (T.pos (nextDart T (CT.dart i)).1.2) = u := by
            have h1 := CT.chainDart_unitDir i (by omega) (CT.chainLen_pos i)
            simpa [CornerTour.chainDart_eq, CornerTour.vert_eq, nextDart_src, a, u] using h1
          have hsub : s₁ • a + t₁ • T.pos (nextDart T (CT.dart i)).1.2 - a =
              t₁ • (‖T.pos (nextDart T (CT.dart i)).1.2 - a‖ • u) := by
            have hs₁' : s₁ = 1 - t₁ := by linarith
            rw [← hdir_nd, ← sub_eq_norm_smul_unitDir, hs₁']; module
          rw [hsub, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
            hu_n, one_pow, mul_one] at hlt
          have hnn : 0 ≤ t₁ * ‖T.pos (nextDart T (CT.dart i)).1.2 - a‖ :=
            mul_nonneg ht₁ (norm_nonneg _)
          linarith [P.hδ_pos]
        · have htv_ge : G.d_vert ≤ t_v := by
            have h1 := G.hvert v (CT.vert i) hv0
            rwa [hv_disp, norm_smul, Real.norm_of_nonneg htv0, hu_n, mul_one] at h1
          have hw_ge : 0 ≤ inner ℝ (T.pos w_t - a) u := by
            by_contra hneg; push Not at hneg
            have hmem : a ∈ openSegment ℝ (T.pos v) (T.pos w_t) := by
              set d_vw := ‖T.pos w_t - T.pos v‖
              have hdisp_w : T.pos w_t - T.pos v = -d_vw • u := by
                have hsub := sub_eq_norm_smul_unitDir (T.pos v) (T.pos w_t)
                rcases hcol with h | h
                · exfalso
                  rw [h] at hsub
                  have h1 : inner ℝ (T.pos w_t - a) u = t_v + d_vw := by
                    have heq : T.pos w_t - a = (T.pos v - a) + (T.pos w_t - T.pos v) := by abel
                    rw [heq, hv_disp, hsub, inner_add_left, real_inner_smul_left,
                      real_inner_smul_left, real_inner_self_eq_norm_sq, hu_n, one_pow, mul_one,
                      mul_one]
                  linarith [norm_nonneg (T.pos w_t - T.pos v), G.hd_vert]
                · rw [h, smul_neg] at hsub
                  exact hsub.trans (neg_smul _ _).symm
              have hdw_gt : t_v < d_vw := by
                have h1 : inner ℝ (T.pos w_t - a) u = t_v - d_vw := by
                  have heq : T.pos w_t - a = (T.pos v - a) + (T.pos w_t - T.pos v) := by abel
                  rw [heq, hv_disp, hdisp_w, inner_add_left, real_inner_smul_left,
                    real_inner_smul_left, real_inner_self_eq_norm_sq, hu_n, one_pow, mul_one,
                    mul_one]; ring
                linarith
              have hdw_pos : 0 < d_vw := by linarith [G.hd_vert]
              refine ⟨(d_vw - t_v) / d_vw, t_v / d_vw, div_pos (by linarith) hdw_pos,
                div_pos (by linarith [G.hd_vert]) hdw_pos, by field_simp [hdw_pos.ne']; ring, ?_⟩
              have hpt_v : T.pos v = a + t_v • u := by rw [← hv_disp]; abel
              have hpt_w : T.pos w_t = a + (t_v - d_vw) • u := by
                have : T.pos w_t = T.pos v + (T.pos w_t - T.pos v) := by abel
                rw [this, hdisp_w, hpt_v]; module
              rw [hpt_v, hpt_w, smul_add, smul_add, smul_smul, smul_smul]
              have hcoef1 : (d_vw - t_v) / d_vw + t_v / d_vw = 1 := by
                field_simp [hdw_pos.ne']; ring
              have hcoef2 : (d_vw - t_v) / d_vw * t_v + t_v / d_vw * (t_v - d_vw) = 0 := by
                field_simp [hdw_pos.ne']; ring
              calc ((d_vw - t_v) / d_vw) • a + ((d_vw - t_v) / d_vw * t_v) • u +
                    ((t_v / d_vw) • a + (t_v / d_vw * (t_v - d_vw)) • u)
                  = ((d_vw - t_v) / d_vw + t_v / d_vw) • a +
                    ((d_vw - t_v) / d_vw * t_v + t_v / d_vw * (t_v - d_vw)) • u := by module
                _ = a := by rw [hcoef1, hcoef2, one_smul, zero_smul, add_zero]
            exact noncrossing_pos_notMem_openSegment hnc hvw_t hmem
          rcases hz_vw with ⟨s₁, t₁, hs₁, ht₁, hst₁, rfl⟩
          have hge0 : 0 ≤ inner ℝ (s₁ • T.pos v + t₁ • T.pos w_t - a) u := by
            have hcomb : s₁ • T.pos v + t₁ • T.pos w_t - a =
                s₁ • (T.pos v - a) + t₁ • (T.pos w_t - a) := by
              have : s₁ + t₁ = 1 := hst₁
              calc s₁ • T.pos v + t₁ • T.pos w_t - a
                  = s₁ • T.pos v + t₁ • T.pos w_t - (s₁ + t₁) • a := by rw [this, one_smul]
                _ = s₁ • (T.pos v - a) + t₁ • (T.pos w_t - a) := by module
            rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left, hv_disp,
              real_inner_smul_left, real_inner_self_eq_norm_sq, hu_n, one_pow, mul_one]
            nlinarith
          linarith [P.hδ_pos]
      · by_cases hv1 : v = CT.vert (finRotate m i)
        · subst hv1
          obtain ⟨w₀, _, huniq⟩ := (isLeafVertex_iff T _).mp hl1
          have hw_eq : w_t = (CT.dart (finRotate m i)).1.1 :=
            (huniq w_t hvw_t).trans (huniq _ (CT.dart (finRotate m i)).2.symm).symm
          rw [hw_eq] at hz_vw
          have hdir_b : unitDir b (T.pos (CT.dart (finRotate m i)).1.1) = -u := by
            have h1 := CT.chainDart_unitDir i (CT.chainLen_pos i) le_rfl
            rw [CornerTour.chainDart_eq, CT.chain_end i] at h1
            change unitDir (T.pos (CT.dart (finRotate m i)).1.2)
              (T.pos (CT.dart (finRotate m i)).1.1) = -CT.chainDir i
            rw [unitDir_symm, h1]
          rcases hz_vw with ⟨s₁, t₁, hs₁, ht₁, hst₁, rfl⟩
          have hsub : s₁ • b + t₁ • T.pos (CT.dart (finRotate m i)).1.1 - a =
              L • u - (t₁ * ‖T.pos (CT.dart (finRotate m i)).1.1 - b‖) • u := by
            set d_b := ‖T.pos (CT.dart (finRotate m i)).1.1 - b‖
            have hba : b - a = L • u := by
              rw [sub_eq_norm_smul_unitDir, (CT.chain_endpoints_dir hnc i).2]
            have h1 : s₁ = 1 - t₁ := by linarith
            have h2 : T.pos (CT.dart (finRotate m i)).1.1 - b = -(d_b • u) := by
              have h2' := sub_eq_norm_smul_unitDir b (T.pos (CT.dart (finRotate m i)).1.1)
              rw [hdir_b, smul_neg] at h2'; exact h2'
            calc s₁ • b + t₁ • T.pos (CT.dart (finRotate m i)).1.1 - a
                = (b - a) + t₁ • (T.pos (CT.dart (finRotate m i)).1.1 - b) := by rw [h1]; module
              _ = L • u + t₁ • (-(d_b • u)) := by rw [hba, h2]
              _ = L • u - (t₁ * d_b) • u := by module
          rw [hsub, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
            real_inner_self_eq_norm_sq, hu_n, one_pow, mul_one, mul_one] at hgt
          have hnn : 0 ≤ t₁ * ‖T.pos (CT.dart (finRotate m i)).1.1 - b‖ :=
            mul_nonneg ht₁ (norm_nonneg _)
          linarith [P.hδ_pos]
        · have htv_le : t_v ≤ L - G.d_vert := by
            have h1 := G.hvert (CT.vert (finRotate m i)) v (Ne.symm hv1)
            have hbv : b - T.pos v = (L - t_v) • u := by
              have hba : b - a = L • u := by
                rw [sub_eq_norm_smul_unitDir, (CT.chain_endpoints_dir hnc i).2]
              have : b - T.pos v = (b - a) - (T.pos v - a) := by abel
              rw [this, hba, hv_disp]; module
            rw [hbv, norm_smul, Real.norm_of_nonneg (by linarith), hu_n, mul_one] at h1
            linarith
          have hw_le : inner ℝ (T.pos w_t - a) u ≤ L := by
            by_contra hgt_w; push Not at hgt_w
            have hmem : b ∈ openSegment ℝ (T.pos v) (T.pos w_t) := by
              set d_vw := ‖T.pos w_t - T.pos v‖
              have hdisp_w : T.pos w_t - T.pos v = d_vw • u := by
                have hsub := sub_eq_norm_smul_unitDir (T.pos v) (T.pos w_t)
                rcases hcol with h | h
                · rw [h] at hsub; exact hsub
                · exfalso
                  rw [h, smul_neg] at hsub
                  have h1 : inner ℝ (T.pos w_t - a) u = t_v - d_vw := by
                    have heq : T.pos w_t - a = (T.pos v - a) + (T.pos w_t - T.pos v) := by abel
                    rw [heq, hv_disp, hsub, inner_add_left, inner_neg_left, real_inner_smul_left,
                      real_inner_smul_left, real_inner_self_eq_norm_sq, hu_n, one_pow, mul_one,
                      mul_one]; ring
                  linarith [norm_nonneg (T.pos w_t - T.pos v), G.hd_vert]
              have hdw_gt : L - t_v < d_vw := by
                have h1 : inner ℝ (T.pos w_t - a) u = t_v + d_vw := by
                  have heq : T.pos w_t - a = (T.pos v - a) + (T.pos w_t - T.pos v) := by abel
                  rw [heq, hv_disp, hdisp_w, inner_add_left, real_inner_smul_left,
                    real_inner_smul_left, real_inner_self_eq_norm_sq, hu_n, one_pow, mul_one,
                    mul_one]
                linarith
              have hdw_pos : 0 < d_vw := by linarith [G.hd_vert]
              refine ⟨(d_vw - (L - t_v)) / d_vw, (L - t_v) / d_vw,
                div_pos (by linarith) hdw_pos, div_pos (by linarith [G.hd_vert]) hdw_pos,
                by field_simp [hdw_pos.ne']; ring, ?_⟩
              have hpt_v : T.pos v = a + t_v • u := by rw [← hv_disp]; abel
              have hpt_w : T.pos w_t = a + (t_v + d_vw) • u := by
                have : T.pos w_t = T.pos v + (T.pos w_t - T.pos v) := by abel
                rw [this, hdisp_w, hpt_v]; module
              have hpt_b : b = a + L • u := by
                have hba : b - a = L • u := by
                  rw [sub_eq_norm_smul_unitDir, (CT.chain_endpoints_dir hnc i).2]
                rw [← hba]; abel
              rw [hpt_v, hpt_w, hpt_b, smul_add, smul_add, smul_smul, smul_smul]
              have hcoef1 : (d_vw - (L - t_v)) / d_vw + (L - t_v) / d_vw = 1 := by
                field_simp [hdw_pos.ne']; ring
              have hcoef2 : (d_vw - (L - t_v)) / d_vw * t_v +
                  (L - t_v) / d_vw * (t_v + d_vw) = L := by
                field_simp [hdw_pos.ne']; ring
              calc ((d_vw - (L - t_v)) / d_vw) • a + ((d_vw - (L - t_v)) / d_vw * t_v) • u +
                    (((L - t_v) / d_vw) • a + ((L - t_v) / d_vw * (t_v + d_vw)) • u)
                  = ((d_vw - (L - t_v)) / d_vw + (L - t_v) / d_vw) • a +
                    ((d_vw - (L - t_v)) / d_vw * t_v + (L - t_v) / d_vw * (t_v + d_vw)) • u := by
                      module
                _ = a + L • u := by rw [hcoef1, hcoef2, one_smul]
            exact noncrossing_pos_notMem_openSegment hnc hvw_t hmem
          rcases hz_vw with ⟨s₁, t₁, hs₁, ht₁, hst₁, rfl⟩
          have hleL : inner ℝ (s₁ • T.pos v + t₁ • T.pos w_t - a) u ≤ L := by
            have hcomb : s₁ • T.pos v + t₁ • T.pos w_t - a =
                s₁ • (T.pos v - a) + t₁ • (T.pos w_t - a) := by
              have : s₁ + t₁ = 1 := hst₁
              calc s₁ • T.pos v + t₁ • T.pos w_t - a
                  = s₁ • T.pos v + t₁ • T.pos w_t - (s₁ + t₁) • a := by rw [this, one_smul]
                _ = s₁ • (T.pos v - a) + t₁ • (T.pos w_t - a) := by module
            rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left, hv_disp,
              real_inner_smul_left, real_inner_self_eq_norm_sq, hu_n, one_pow, mul_one]
            nlinarith
          linarith [P.hδ_pos]
    · push Not at hcol
      have hr' := Finset.mem_Icc.mp hr
      have hv_notLeaf : ¬ IsLeafVertex T v := by
        intro hlv
        obtain ⟨w₀, _, huniq⟩ := (isLeafVertex_iff T v).mp hlv
        have hnb_dr : ∃ w₁ : V, T.graph.Adj v w₁ ∧
            (unitDir (T.pos v) (T.pos w₁) = u ∨ unitDir (T.pos v) (T.pos w₁) = -u) := by
          rcases Sym2.mem_iff.mp hv2 with rfl | rfl
          · exact ⟨dr.1.2, dr.2, Or.inl (CT.chainDart_unitDir i hr'.1 hr'.2)⟩
          · exact ⟨dr.1.1, dr.2.symm, Or.inr (by rw [unitDir_symm,
            CT.chainDart_unitDir i hr'.1 hr'.2])⟩
        obtain ⟨w₁, hvw₁, hw₁_dir⟩ := hnb_dr
        have hEq := (huniq w_t hvw_t).trans (huniq w₁ hvw₁).symm
        subst hEq
        rcases hw₁_dir with h | h
        · exact hcol.1 h
        · exact hcol.2 h
      have hz_close : ‖z - T.pos v‖ < G.d_vert / 2 := by
        have ⟨t₁, ht₁, hz_ray⟩ :
            ∃ t₁ : ℝ, 0 ≤ t₁ ∧ z = T.pos v + t₁ • unitDir (T.pos v) (T.pos w_t) := by
          rcases hz_vw with ⟨s₁, t₁, hs₁, ht₁, hst₁, rfl⟩
          refine ⟨t₁ * ‖T.pos w_t - T.pos v‖, mul_nonneg ht₁ (norm_nonneg _), ?_⟩
          have : s₁ = 1 - t₁ := by linarith
          rw [this, ← smul_smul, ← sub_eq_norm_smul_unitDir]; module
        have ⟨w_r, hvw_r, hw_ne, t₂, ht₂, hy_ray⟩ :
            ∃ w_r : V, T.graph.Adj v w_r ∧ w_t ≠ w_r ∧ ∃ t₂ : ℝ, 0 ≤ t₂ ∧
              y_c = T.pos v + t₂ • unitDir (T.pos v) (T.pos w_r) := by
          rcases Sym2.mem_iff.mp hv2 with hEq | hEq
          · refine ⟨dr.1.2, hEq ▸ dr.2, fun h ↦ hcol.1 (by
              rw [h, hEq]; exact CT.chainDart_unitDir i hr'.1 hr'.2), ?_⟩
            rcases hEq ▸ hy_r with ⟨s₂, t₂, hs₂, ht₂, hst₂, rfl⟩
            refine ⟨t₂ * ‖T.pos dr.1.2 - T.pos v‖, mul_nonneg ht₂ (norm_nonneg _), ?_⟩
            have : s₂ = 1 - t₂ := by linarith
            rw [this, ← smul_smul, ← sub_eq_norm_smul_unitDir]; module
          · refine ⟨dr.1.1, hEq ▸ dr.2.symm, fun h ↦ hcol.2 (by
              rw [h, hEq, unitDir_symm, CT.chainDart_unitDir i hr'.1 hr'.2]), ?_⟩
            have hy_r' : y_c ∈ segment ℝ (T.pos v) (T.pos dr.1.1) := by
              rw [segment_symm]; exact hEq ▸ hy_r
            rcases hy_r' with ⟨s₂, t₂, hs₂, ht₂, hst₂, rfl⟩
            refine ⟨t₂ * ‖T.pos dr.1.1 - T.pos v‖, mul_nonneg ht₂ (norm_nonneg _), ?_⟩
            have : s₂ = 1 - t₂ := by linarith
            rw [this, ← smul_smul, ← sub_eq_norm_smul_unitDir]; module
        have hu1_n : ‖unitDir (T.pos v) (T.pos w_t)‖ = 1 :=
          norm_unitDir (fun h ↦ hvw_t.ne (hnc_raw.2.1 h))
        have hu2_n : ‖unitDir (T.pos v) (T.pos w_r)‖ = 1 :=
          norm_unitDir (fun h ↦ hvw_r.ne (hnc_raw.2.1 h))
        have hud_ne : unitDir (T.pos v) (T.pos w_t) ≠ unitDir (T.pos v) (T.pos w_r) := fun h ↦
          hw_ne (noncrossing_dirAngle_inj hnc hvw_t hvw_r
            ((unitDir_eq_iff_dirAngle_eq (fun h' ↦ hvw_t.ne (hnc_raw.2.1 h'))
              (fun h' ↦ hvw_r.ne (hnc_raw.2.1 h'))).mp h))
        have hle := norm_sub_le_of_close_two_rays (v := T.pos v) (z := z) (r := 2 * P.δ)
          hu1_n hu2_n hud_ne ht₁ ht₂ (by linarith [P.hδ_pos])
          (by rw [hz_ray, sub_self, norm_zero]; linarith [P.hδ_pos]) (by rwa [← hy_ray])
        have hgap_v := G.hgap v w_t w_r hvw_t hvw_r hw_ne
        have hsq_le : Real.sqrt (2 / (1 - inner ℝ (unitDir (T.pos v) (T.pos w_t))
            (unitDir (T.pos v) (T.pos w_r)))) ≤ Real.sqrt (2 / G.c_gap) :=
          Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by norm_num) G.hc_gap hgap_v)
        have h1 : (1 + 2 * Real.sqrt (2 / (1 - inner ℝ (unitDir (T.pos v) (T.pos w_t))
            (unitDir (T.pos v) (T.pos w_r))))) * (2 * P.δ) ≤
            (1 + 2 * Real.sqrt (2 / G.c_gap)) * (2 * P.δ) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith [P.hδ_pos])
        linarith [P.hδ_ray, P.hδ_pos]
      obtain ⟨dv, hdv, _, hzw⟩ := offsetPoly_edge_mem_openWedge_of_nonleaf CT hnc hmin hs P
        hv_notLeaf hr hv2 hzi hz_close
      have hzv_ne : z ≠ T.pos v := ((mem_openWedge_iff ..).mp hzw).1
      have hz_ang : dirAngle (T.pos v) z = dirAngle (T.pos v) (T.pos w_t) := by
        apply (unitDir_eq_iff_dirAngle_eq hzv_ne.symm (fun h ↦ hvw_t.ne (hnc_raw.2.1 h))).mp
        rcases hz_vw with ⟨s₁, t₁, hs₁, ht₁, hst₁, rfl⟩
        have ht1_pos : 0 < t₁ := by
          rcases eq_or_lt_of_le ht₁ with rfl | hpos
          · exfalso; have : s₁ = 1 := by linarith
            exact hzv_ne (by rw [this, one_smul, zero_smul, add_zero])
          · exact hpos
        have hdiff : s₁ • T.pos v + t₁ • T.pos w_t - T.pos v = t₁ • (T.pos w_t - T.pos v) := by
          have : s₁ = 1 - t₁ := by linarith
          rw [this]; module
        rw [unitDir_eq, unitDir_eq, hdiff, norm_smul, Real.norm_of_nonneg ht1_pos.le,
          smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ ht1_pos.ne', mul_one]
      have hu1 : T.graph.Adj v dv.1.1 := hdv ▸ dv.2.symm
      have hw1 : T.graph.Adj v (ccwNext T v dv.1.1) := ccwNext_adj T hu1
      have hda1 : Complex.arg (planeToComplex (unitDir (T.pos v) (T.pos dv.1.1))) =
          dirAngle (T.pos v) (T.pos dv.1.1) :=
        (dirAngle_eq_arg_unitDir (fun h ↦ hu1.ne (hnc_raw.2.1 h))).symm
      have hda2 : Complex.arg (planeToComplex (unitDir (T.pos v) (T.pos (ccwNext T v dv.1.1)))) =
          dirAngle (T.pos v) (T.pos (ccwNext T v dv.1.1)) :=
        (dirAngle_eq_arg_unitDir (fun h ↦ hw1.ne (hnc_raw.2.1 h))).symm
      rw [mem_openWedge_iff, hda1, hda2, hz_ang] at hzw
      rcases (ccwNext_eq_iff hnc hu1 hw1).mp rfl with ⟨hall, _⟩ | ⟨_, hno⟩
      · exact hv_notLeaf ((isLeafVertex_iff T v).mpr ⟨dv.1.1, hu1, hall⟩)
      · exact hno w_t hvw_t hzw.2

end OffsetCore

end Papers.arxiv_2303_04350
