module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: JuAe Song, "$\boldsymbol{T}$-algebra
   homomorphisms between rational function semifields of tropical curves", arXiv:2304.03508,
   https://arxiv.org/abs/2304.03508. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03508.SubdivisionRefinement

/-!
# Midpoint Edge Refinement and Metric Graph Distance Bounds

This module proves metric-graph distance formulas for points outside an open bounded edge,
vertex-separation lower bounds, and the midpoint edge-bisection refinement properties used
in the pullback-equality proof for tropical curves (`arXiv:2304.03508`).

## Main declarations

- `dist_edgeMap_eq_min_of_notMem_openEdgeSet`
- `min_le_dist_edgeMap_of_notMem_openEdgeSet`
- `dist_edgeMap_eq_abs_sub_of_le_min`
- `dist_vertex_ge_min_edgeLen`
- `midpoint_edge_refinement_properties`

## Source correspondence

- `main.tex` (`arXiv:2304.03508`):
  - Auxiliary metric-graph distance and bisected loopless subdivision bounds supporting
    the decomposition step of Corollary 3.22.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_03508

open MaxTropical MetricGraph Topology Filter

universe u v

/-! ### 1. Metric Graph Distance Helpers on Bounded Edges -/

section EdgeDistanceHelpers

/-- The distance from a point `x` outside the open bounded edge `e` to an interior point
`G.edgeMap e t` equals the minimum of the path lengths through the two endpoints of `e`. -/
lemma dist_edgeMap_eq_min_of_notMem_openEdgeSet {V BEdge Ray : Type u}
    (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    (e : BEdge) {t : ℝ} (ht : t ∈ Set.Ioo 0 (G.edgeLen e))
    {x : G.Point} (hx : x ∉ G.openEdgeSet e) :
    dist x (G.edgeMap e t) =
      min (dist x (.vertex (G.src e)) + t)
        (dist x (.vertex (G.tgt e)) + (G.edgeLen e - t)) := by
  have h1 : dist x (G.edgeMap e t) ≤
      min (dist x (.vertex (G.src e)) + t)
        (dist x (.vertex (G.tgt e)) + (G.edgeLen e - t)) := by
    refine le_min ?_ ?_
    · calc dist x (G.edgeMap e t)
          ≤ dist x (.vertex (G.src e)) +
              dist (.vertex (G.src e) : G.Point) (G.edgeMap e t) :=
            dist_triangle _ _ _
        _ ≤ dist x (.vertex (G.src e)) + t := by
            refine add_le_add le_rfl ?_
            rw [← G.edgeMap_zero]
            exact (G.dist_edgeMap_le e 0 t).trans (by rw [sub_zero, abs_of_nonneg ht.1.le])
    · calc dist x (G.edgeMap e t)
          ≤ dist x (.vertex (G.tgt e)) +
              dist (.vertex (G.tgt e) : G.Point) (G.edgeMap e t) :=
            dist_triangle _ _ _
        _ ≤ dist x (.vertex (G.tgt e)) + (G.edgeLen e - t) := by
            refine add_le_add le_rfl ?_
            rw [← G.edgeMap_edgeLen]
            exact (G.dist_edgeMap_le e (G.edgeLen e) t).trans
              (by rw [abs_of_nonpos (sub_nonpos.mpr ht.2.le), neg_sub])
  have h2 : min (dist x (.vertex (G.src e)) + t)
      (dist x (.vertex (G.tgt e)) + (G.edgeLen e - t)) ≤ dist x (G.edgeMap e t) := by
    classical
    let g : BEdge → ℝ → ℝ := fun e' u ↦
      if e' = e then min (dist x (.vertex (G.src e)) + u)
        (dist x (.vertex (G.tgt e)) + (G.edgeLen e - u))
      else dist x (G.edgeMap e' u)
    let f := G.mkFun (fun w ↦ dist x (.vertex w)) g (fun r' u ↦ dist x (G.rayMap r' u))
    have hE0 : ∀ e', g e' 0 = dist x (.vertex (G.src e')) := by
      intro e'; dsimp [g]; split_ifs with he
      · subst e'
        rw [add_zero, sub_zero, min_eq_left]
        calc dist x (.vertex (G.src e))
            ≤ dist x (.vertex (G.tgt e)) +
                dist (.vertex (G.tgt e) : G.Point) (.vertex (G.src e)) :=
              dist_triangle _ _ _
          _ ≤ dist x (.vertex (G.tgt e)) + G.edgeLen e := by
              refine add_le_add le_rfl ?_
              rw [← G.edgeMap_edgeLen, ← G.edgeMap_zero]
              exact (G.dist_edgeMap_le e (G.edgeLen e) 0).trans
                (by rw [zero_sub, abs_neg, abs_of_nonneg (G.edgeLen_pos e).le])
      · rw [G.edgeMap_zero]
    have hEl : ∀ e', g e' (G.edgeLen e') = dist x (.vertex (G.tgt e')) := by
      intro e'; dsimp [g]; split_ifs with he
      · subst e'
        rw [sub_self, add_zero, min_eq_right]
        calc dist x (.vertex (G.tgt e))
            ≤ dist x (.vertex (G.src e)) +
                dist (.vertex (G.src e) : G.Point) (.vertex (G.tgt e)) :=
              dist_triangle _ _ _
          _ ≤ dist x (.vertex (G.src e)) + G.edgeLen e := by
              refine add_le_add le_rfl ?_
              rw [← G.edgeMap_zero, ← G.edgeMap_edgeLen]
              exact (G.dist_edgeMap_le e 0 (G.edgeLen e)).trans
                (by rw [sub_zero, abs_of_nonneg (G.edgeLen_pos e).le])
      · rw [G.edgeMap_edgeLen]
    have hR0 : ∀ r', dist x (G.rayMap r' 0) = dist x (.vertex (G.rayOrigin r')) := fun r' ↦ by
      rw [G.rayMap_zero]
    have hlip := G.abs_sub_le_dist_of_edge_ray_lipschitz (f := f)
      (fun e' s hs t' ht' ↦ by
        dsimp only [f]
        rw [G.mkFun_edgeMap _ _ _ e' (hE0 e') (hEl e') hs,
          G.mkFun_edgeMap _ _ _ e' (hE0 e') (hEl e') ht']
        dsimp [g]; split_ifs with he
        · subst e'
          rw [abs_le]; constructor <;>
            rcases min_cases (dist x (.vertex (G.src e)) + s)
              (dist x (.vertex (G.tgt e)) + (G.edgeLen e - s)) with ⟨hs_m, _⟩ | ⟨hs_m, _⟩ <;>
            rcases min_cases (dist x (.vertex (G.src e)) + t')
              (dist x (.vertex (G.tgt e)) + (G.edgeLen e - t')) with ⟨ht_m, _⟩ | ⟨ht_m, _⟩ <;>
            rw [hs_m, ht_m] <;>
            cases abs_cases (t' - s) <;> linarith
        · rw [dist_comm x (G.edgeMap e' t'), dist_comm x (G.edgeMap e' s)]
          exact (abs_dist_sub_le _ _ _).trans
            (by rw [dist_comm]; exact G.dist_edgeMap_le e' s t'))
      (fun r' s hs t' ht' ↦ by
        dsimp only [f]
        rw [G.mkFun_rayMap _ _ _ r' (hR0 r') hs, G.mkFun_rayMap _ _ _ r' (hR0 r') ht']
        rw [dist_comm x (G.rayMap r' t'), dist_comm x (G.rayMap r' s)]
        exact (abs_dist_sub_le _ _ _).trans
          (by rw [dist_comm]; exact G.dist_rayMap_le r' s t'))
      x (G.edgeMap e t)
    have hfx : f x = 0 := by
      rcases hx_eq : x with w | ⟨e', s⟩ | ⟨r', s⟩
      · dsimp only [f]
        rw [G.mkFun_vertex, ← hx_eq, dist_self]
      · have hne : e' ≠ e := fun h ↦ hx (hx_eq ▸ h ▸ G.edge_mem_openEdgeSet e' s)
        dsimp only [f]
        rw [← G.edgeMap_coe_Ioo e' s,
          G.mkFun_edgeMap _ _ _ e' (hE0 e') (hEl e') ⟨s.2.1.le, s.2.2.le⟩]
        simp [g, hne, G.edgeMap_coe_Ioo, ← hx_eq]
      · dsimp only [f]
        rw [← G.rayMap_coe_Ioi r' s, G.mkFun_rayMap _ _ _ r' (hR0 r') s.2.le]
        simp [G.rayMap_coe_Ioi, ← hx_eq]
    have hfe : f (G.edgeMap e t) =
        min (dist x (.vertex (G.src e)) + t)
          (dist x (.vertex (G.tgt e)) + (G.edgeLen e - t)) := by
      dsimp only [f]
      rw [G.mkFun_edgeMap _ _ _ e (hE0 e) (hEl e) ⟨ht.1.le, ht.2.le⟩]
      simp [g]
    rw [hfe, hfx, sub_zero, abs_of_nonneg (le_min
      (add_nonneg dist_nonneg ht.1.le)
      (add_nonneg dist_nonneg (sub_nonneg.mpr ht.2.le)))] at hlip
    exact hlip
  exact le_antisymm h1 h2

/-- Any point outside the open bounded edge `e` has distance at least `min t (edgeLen e - t)`
to `G.edgeMap e t`. -/
lemma min_le_dist_edgeMap_of_notMem_openEdgeSet {V BEdge Ray : Type u}
    (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    (e : BEdge) {t : ℝ} (ht : t ∈ Set.Ioo 0 (G.edgeLen e))
    {x : G.Point} (hx : x ∉ G.openEdgeSet e) :
    min t (G.edgeLen e - t) ≤ dist x (G.edgeMap e t) := by
  rw [dist_edgeMap_eq_min_of_notMem_openEdgeSet G e ht hx]
  exact min_le_min (le_add_of_nonneg_left dist_nonneg) (le_add_of_nonneg_left dist_nonneg)

/-- Along a bounded edge `e`, if `|s - t| ≤ min t (edgeLen e - t)`, then the metric-graph
distance between `G.edgeMap e t` and `G.edgeMap e s` is exactly `|s - t|`. -/
lemma dist_edgeMap_eq_abs_sub_of_le_min {V BEdge Ray : Type u}
    (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    (e : BEdge) {t s : ℝ} (ht : t ∈ Set.Ioo 0 (G.edgeLen e))
    (hs : s ∈ Set.Icc 0 (G.edgeLen e)) (hab : |s - t| ≤ min t (G.edgeLen e - t)) :
    dist (G.edgeMap e t) (G.edgeMap e s) = |s - t| := by
  refine G.dist_edgeMap_eq_abs_sub_of_le_half e ⟨ht.1.le, ht.2.le⟩ hs ?_
  have hhalf : min t (G.edgeLen e - t) ≤ G.edgeLen e / 2 := by
    rcases le_total t (G.edgeLen e - t) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  exact hab.trans hhalf

end EdgeDistanceHelpers

/-! ### 2. Vertex Separation and Midpoint Edge Refinement -/

section MidpointRefinement

/-- Distinct vertices of a tropical curve are separated by any positive lower bound `δ`
on the bounded edge lengths. -/
lemma dist_vertex_ge_min_edgeLen {H : TropicalCurve.{u}}
    (δ : ℝ) (hδ_pos : 0 < δ) (hδ_le : ∀ e : H.BEdge, δ ≤ H.graph.edgeLen e)
    {u v : H.V} (huv : u ≠ v) :
    δ ≤ dist (.vertex u : H.graph.Point) (.vertex v) := by
  classical
  let fV : H.V → ℝ := fun w ↦ if w = u then 0 else δ
  let fE : H.BEdge → ℝ → ℝ := fun e s ↦
    if H.graph.src e = u then
      if H.graph.tgt e = u then 0 else min δ s
    else
      if H.graph.tgt e = u then min δ (H.graph.edgeLen e - s) else δ
  let fR : H.Ray → ℝ → ℝ := fun r _ ↦ if H.graph.rayOrigin r = u then 0 else δ
  let f := H.graph.mkFun fV fE fR
  have hE0 : ∀ e, fE e 0 = fV (H.graph.src e) := by
    intro e; dsimp only [fE, fV]
    split_ifs with hs ht ht <;> simp [min_eq_right hδ_pos.le, min_eq_left (hδ_le e)]
  have hEl : ∀ e, fE e (H.graph.edgeLen e) = fV (H.graph.tgt e) := by
    intro e; dsimp only [fE, fV]
    split_ifs with hs ht ht <;> simp [min_eq_left (hδ_le e), min_eq_right hδ_pos.le]
  have hR0 : ∀ r, fR r 0 = fV (H.graph.rayOrigin r) := fun _ ↦ rfl
  have hlip := H.graph.abs_sub_le_dist_of_edge_ray_lipschitz (f := f)
    (fun e s _ t _ ↦ by
      dsimp only [f]
      rw [H.graph.mkFun_edgeMap _ _ _ e (hE0 e) (hEl e) ‹_›,
        H.graph.mkFun_edgeMap _ _ _ e (hE0 e) (hEl e) ‹_›]
      dsimp only [fE]
      split_ifs with hs ht ht
      · simp
      · rcases min_cases δ t with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          rcases min_cases δ s with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
          rw [h1, h3, abs_le] <;> constructor <;> cases abs_cases (t - s) <;> linarith
      · rcases min_cases δ (H.graph.edgeLen e - t) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          rcases min_cases δ (H.graph.edgeLen e - s) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
          rw [h1, h3, abs_le] <;> constructor <;> cases abs_cases (t - s) <;> linarith
      · simp)
    (fun r s hs t ht ↦ by
      dsimp only [f]
      rw [H.graph.mkFun_rayMap _ _ _ r (hR0 r) hs, H.graph.mkFun_rayMap _ _ _ r (hR0 r) ht]
      dsimp only [fR]; simp)
    (.vertex u) (.vertex v)
  dsimp only [f] at hlip
  rw [H.graph.mkFun_vertex, H.graph.mkFun_vertex] at hlip
  dsimp only [fV] at hlip
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm huv),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), sub_zero, abs_of_pos hδ_pos] at hlip
  exact hlip

/-- Bisecting every bounded edge of a loopless tropical curve `H` yields a subdivision `ref`
and an integer constant `M` such that:
1. every bounded edge of `ref.model` is geodesic between its endpoints;
2. for every bounded edge `e` and every point `q` outside `openEdgeSet e`, the scaled
   endpoint-distance minimum is dominated by `M` times the triangle-inequality excess;
3. rays align with zero shift; and
4. every vertex of `H` lifts to a vertex of `ref.model`. -/
lemma midpoint_edge_refinement_properties {H : TropicalCurve.{u}}
    (hloopless : H.IsLoopless) (N : ℕ) :
    ∃ (ref : H.Subdivision) (M : ℕ),
      (∀ e : ref.model.BEdge,
        dist (.vertex (ref.model.graph.src e) : ref.model.graph.Point)
          (.vertex (ref.model.graph.tgt e)) = ref.model.graph.edgeLen e) ∧
      (∀ (e : ref.model.BEdge) (q : ref.model.graph.Point),
        q ∉ ref.model.graph.openEdgeSet e →
        2 * (N : ℝ) *
            min (dist (.vertex (ref.model.graph.src e) : ref.model.graph.Point) q)
              (dist (.vertex (ref.model.graph.tgt e) : ref.model.graph.Point) q) ≤
          (M : ℝ) *
            (dist (.vertex (ref.model.graph.src e) : ref.model.graph.Point) q +
              dist (.vertex (ref.model.graph.tgt e) : ref.model.graph.Point) q -
              ref.model.graph.edgeLen e)) ∧
      (∀ r : ref.model.Ray, ∀ t : ℝ, 0 ≤ t →
        ref.pointIso (ref.model.graph.rayMap r t) = H.graph.rayMap (ref.rayEquiv r) t) ∧
      (∀ v : H.V, ∃ w : ref.model.V, ref.pointIso (.vertex w) = .vertex v) := by
  classical
  let δ : ℝ :=
    if h : Nonempty H.BEdge then
      (Finset.univ.image fun e : H.BEdge ↦ H.graph.edgeLen e).min'
        (Finset.univ_nonempty.image _)
    else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; split_ifs with h
    · rw [Finset.lt_min'_iff]; intro x hx
      rcases Finset.mem_image.mp hx with ⟨e, _, rfl⟩
      exact H.graph.edgeLen_pos e
    · exact zero_lt_one
  have hδ_le : ∀ e : H.BEdge, δ ≤ H.graph.edgeLen e := by
    intro e; have hne : Nonempty H.BEdge := ⟨e⟩
    dsimp only [δ]; split_ifs
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ e))
  let L_max : ℝ := ∑ e : H.BEdge, H.graph.edgeLen e
  have hL_max_nn : 0 ≤ L_max :=
    Finset.sum_nonneg fun e _ ↦ (H.graph.edgeLen_pos e).le
  have hL_max_le : ∀ e : H.BEdge, H.graph.edgeLen e ≤ L_max := fun e ↦
    Finset.single_le_sum (fun e' _ ↦ (H.graph.edgeLen_pos e').le) (Finset.mem_univ e)
  let M : ℕ := Nat.ceil (2 * (N : ℝ) * (L_max / δ + 1)) + N
  have hM_ge_N : (N : ℝ) ≤ (M : ℝ) := by
    have : N ≤ M := Nat.le_add_left N _
    exact Nat.cast_le.mpr this
  have hM_ge_bound : 2 * (N : ℝ) * (L_max / δ + 1) ≤ (M : ℝ) := by
    have h1 := Nat.le_ceil (2 * (N : ℝ) * (L_max / δ + 1))
    have h2 : (Nat.ceil (2 * (N : ℝ) * (L_max / δ + 1)) : ℝ) ≤ (M : ℝ) :=
      Nat.cast_le.mpr (Nat.le_add_right _ N)
    linarith
  let P : Finset H.graph.Point :=
    (Finset.univ.image fun v : H.V ↦ (.vertex v : H.graph.Point)) ∪
      (Finset.univ.image fun e : H.BEdge ↦ H.graph.edgeMap e (H.graph.edgeLen e / 2))
  have hV : ∀ v : H.V, (.vertex v : H.graph.Point) ∈ P := fun v ↦
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  have h_no_ray : ∀ x ∈ P, ∀ (r : H.Ray) (s : ℝ), 0 < s → x ≠ H.graph.rayMap r s := by
    intro x hx r s hs hxeq
    rw [H.graph.rayMap_of_pos r hs] at hxeq
    rcases Finset.mem_union.mp hx with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨v, _, hv⟩
      rw [← hv] at hxeq; cases hxeq
    · rcases Finset.mem_image.mp h2 with ⟨e, _, he⟩
      rw [← he, H.graph.edgeMap_of_mem_Ioo e
        ⟨half_pos (H.graph.edgeLen_pos e), half_lt_self (H.graph.edgeLen_pos e)⟩] at hxeq
      cases hxeq
  obtain ⟨ref, hP_sub, hP_inv, hray_raw⟩ := exists_refinement_of_loopless H hloopless P hV
  have hray : ∀ r : ref.model.Ray, ∀ t : ℝ, 0 ≤ t →
      ref.pointIso (ref.model.graph.rayMap r t) = H.graph.rayMap (ref.rayEquiv r) t := by
    intro r t ht
    obtain ⟨R₁, hR₁, hr⟩ := hray_raw r
    have hR₁_zero : R₁ = 0 := by
      rcases eq_or_lt_of_le hR₁ with h0 | hpos
      · exact h0.symm
      · exfalso
        have h0 := hr 0 le_rfl
        rw [ref.model.graph.rayMap_zero, add_zero] at h0
        exact h_no_ray _ (hP_inv (ref.model.graph.rayOrigin r)) (ref.rayEquiv r) R₁ hpos h0
    simpa [hR₁_zero] using hr t ht
  have hedge_half : ∀ e : ref.model.BEdge, ∃ (e₀ : H.BEdge),
      ref.model.graph.edgeLen e = H.graph.edgeLen e₀ / 2 ∧
      ((ref.pointIso (.vertex (ref.model.graph.src e)) = .vertex (H.graph.src e₀) ∧
        ref.pointIso (.vertex (ref.model.graph.tgt e)) =
          H.graph.edgeMap e₀ (H.graph.edgeLen e₀ / 2)) ∨
       (ref.pointIso (.vertex (ref.model.graph.src e)) =
          H.graph.edgeMap e₀ (H.graph.edgeLen e₀ / 2) ∧
        ref.pointIso (.vertex (ref.model.graph.tgt e)) = .vertex (H.graph.tgt e₀)) ∨
       (ref.pointIso (.vertex (ref.model.graph.src e)) =
          H.graph.edgeMap e₀ (H.graph.edgeLen e₀ / 2) ∧
        ref.pointIso (.vertex (ref.model.graph.tgt e)) = .vertex (H.graph.src e₀)) ∨
       (ref.pointIso (.vertex (ref.model.graph.src e)) = .vertex (H.graph.tgt e₀) ∧
        ref.pointIso (.vertex (ref.model.graph.tgt e)) =
          H.graph.edgeMap e₀ (H.graph.edgeLen e₀ / 2))) := by
    intro e
    let L' := ref.model.graph.edgeLen e
    have hL' : 0 < L' := ref.model.graph.edgeLen_pos e
    let γ : ℝ → H.graph.Point := fun s ↦ ref.pointIso (ref.model.graph.edgeMap e s)
    have hγ_no_P : ∀ s ∈ Set.Ioo 0 L', γ s ∉ P := by
      intro s hs hmem
      obtain ⟨w, hw⟩ := hP_sub _ hmem
      have hinj := ref.pointIso.injective hw.symm
      rw [ref.model.graph.edgeMap_of_mem_Ioo e hs] at hinj
      cases hinj
    have hγ_cont : ContinuousOn γ (Set.Icc 0 L') :=
      ref.pointIso.continuous.continuousOn.comp
        (ref.model.graph.continuous_edgeMap e).continuousOn (fun _ _ ↦ Set.mem_univ _)
    rcases openEdgeSet_or_openRaySet_of_Ioo_no_vertex hL'
        (hγ_cont.mono Set.Ioo_subset_Icc_self)
        (fun s hs v hv ↦ hγ_no_P s hs (hv ▸ hV v)) with ⟨e₀, h_all_e⟩ | ⟨r₀, h_all_r⟩
    · refine ⟨e₀, ?_⟩
      let L₀ := H.graph.edgeLen e₀
      have hL₀ : 0 < L₀ := H.graph.edgeLen_pos e₀
      let c : ℝ → ℝ := fun s ↦
        if h : γ s ∈ H.graph.openEdgeSet e₀ then (Classical.choose h).1 else 0
      have hc_mem : ∀ s ∈ Set.Ioo 0 L', c s ∈ Set.Ioo 0 L₀ := fun s hs ↦ by
        have hm := h_all_e s hs; dsimp only [c]; split_ifs
        exact (Classical.choose hm).2
      have hc_eq : ∀ s ∈ Set.Ioo 0 L', H.graph.edgeMap e₀ (c s) = γ s := fun s hs ↦ by
        have hm := h_all_e s hs; dsimp only [c]; split_ifs
        rw [H.graph.edgeMap_coe_Ioo e₀ (Classical.choose hm)]; exact Classical.choose_spec hm
      have h_no_mid : ∀ s ∈ Set.Ioo 0 L', c s ≠ L₀ / 2 := fun s hs hmid ↦
        hγ_no_P s hs (by
          rw [← hc_eq s hs, hmid]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ e₀)))
      have hcont_c : ContinuousOn c (Set.Ioo 0 L') := by
        rw [Metric.continuousOn_iff]; intro x hx ε' hε'
        let mx := min (c x) (L₀ - c x)
        have hmx : 0 < mx := lt_min (hc_mem x hx).1 (sub_pos.mpr (hc_mem x hx).2)
        let δc := min (min (x / 2) ((L' - x) / 2)) (min ε' (mx / 2))
        have hδc : 0 < δc := lt_min (lt_min (half_pos hx.1) (half_pos (sub_pos.mpr hx.2)))
          (lt_min hε' (half_pos hmx))
        refine ⟨δc, hδc, fun y hy hxy ↦ ?_⟩
        rw [Real.dist_eq] at hxy ⊢
        have hxy_half : |y - x| ≤ L' / 2 := by
          have h1 : |y - x| < min (x / 2) ((L' - x) / 2) :=
            hxy.trans_le (min_le_left _ _)
          linarith [min_le_left (x / 2) ((L' - x) / 2),
            min_le_right (x / 2) ((L' - x) / 2)]
        have hdy : dist (γ x) (γ y) < min ε' (mx / 2) := by
          dsimp only [γ]; rw [ref.pointIso.dist_eq,
            ref.model.graph.dist_edgeMap_eq_abs_sub_of_le_half e
              ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ hxy_half]
          exact hxy.trans_le (min_le_right _ _)
        rw [← hc_eq x hx, ← hc_eq y hy,
          H.graph.dist_edgeMap_eq_min e₀
            ⟨(hc_mem x hx).1.le, (hc_mem x hx).2.le⟩
            ⟨(hc_mem y hy).1.le, (hc_mem y hy).2.le⟩] at hdy
        have hother : mx / 2 ≤ L₀ - |c y - c x| +
            dist (.vertex (H.graph.src e₀) : H.graph.Point) (.vertex (H.graph.tgt e₀)) := by
          rcases le_total (c x) (c y) with hle | hge
          · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
            linarith [(hc_mem y hy).2, min_le_left (c x) (L₀ - c x),
              dist_nonneg (x := (.vertex (H.graph.src e₀) : H.graph.Point))
                (y := .vertex (H.graph.tgt e₀))]
          · rw [abs_of_nonpos (sub_nonpos.mpr hge)]
            linarith [(hc_mem y hy).1, min_le_right (c x) (L₀ - c x),
              dist_nonneg (x := (.vertex (H.graph.src e₀) : H.graph.Point))
                (y := .vertex (H.graph.tgt e₀))]
        exact ((min_lt_iff.mp hdy).resolve_right (fun h ↦ by
          linarith [min_le_right ε' (mx / 2)])).trans_le (min_le_left _ _)
      have h_iso_small : ∀ p ∈ Set.Ioo 0 L', ∀ q ∈ Set.Ioo 0 L',
          |q - p| ≤ min (L' / 2) (L₀ / 4) → |c q - c p| = |q - p| := by
        intro p hp q hq hpq
        have hd : dist (γ p) (γ q) = |q - p| := by
          dsimp only [γ]; rw [ref.pointIso.dist_eq]
          exact ref.model.graph.dist_edgeMap_eq_abs_sub_of_le_half e
            ⟨hp.1.le, hp.2.le⟩ ⟨hq.1.le, hq.2.le⟩ (hpq.trans (min_le_left _ _))
        rw [← hc_eq p hp, ← hc_eq q hq] at hd
        have hlt_half : |c q - c p| < L₀ / 2 := by
          rcases lt_or_gt_of_ne (h_no_mid p hp) with hp_lt | hp_gt
          · rcases lt_or_gt_of_ne (h_no_mid q hq) with hq_lt | hq_gt
            · rw [abs_lt]; constructor <;> linarith [(hc_mem p hp).1, (hc_mem q hq).1]
            · exfalso
              rcases le_total p q with hpq_le | hqp_le
              · obtain ⟨z, hz, hcz⟩ := intermediate_value_Icc hpq_le
                  (hcont_c.mono (fun t ht ↦ ⟨hp.1.trans_le ht.1, ht.2.trans_lt hq.2⟩))
                  ⟨hp_lt.le, hq_gt.le⟩
                exact h_no_mid z ⟨hp.1.trans_le hz.1, hz.2.trans_lt hq.2⟩ hcz
              · obtain ⟨z, hz, hcz⟩ := intermediate_value_Icc' hqp_le
                  (hcont_c.mono (fun t ht ↦ ⟨hq.1.trans_le ht.1, ht.2.trans_lt hp.2⟩))
                  ⟨hp_lt.le, hq_gt.le⟩
                exact h_no_mid z ⟨hq.1.trans_le hz.1, hz.2.trans_lt hp.2⟩ hcz
          · rcases lt_or_gt_of_ne (h_no_mid q hq) with hq_lt | hq_gt
            · exfalso
              rcases le_total p q with hpq_le | hqp_le
              · obtain ⟨z, hz, hcz⟩ := intermediate_value_Icc' hpq_le
                  (hcont_c.mono (fun t ht ↦ ⟨hp.1.trans_le ht.1, ht.2.trans_lt hq.2⟩))
                  ⟨hq_lt.le, hp_gt.le⟩
                exact h_no_mid z ⟨hp.1.trans_le hz.1, hz.2.trans_lt hq.2⟩ hcz
              · obtain ⟨z, hz, hcz⟩ := intermediate_value_Icc hqp_le
                  (hcont_c.mono (fun t ht ↦ ⟨hq.1.trans_le ht.1, ht.2.trans_lt hp.2⟩))
                  ⟨hq_lt.le, hp_gt.le⟩
                exact h_no_mid z ⟨hq.1.trans_le hz.1, hz.2.trans_lt hp.2⟩ hcz
            · rw [abs_lt]; constructor <;> linarith [(hc_mem p hp).2, (hc_mem q hq).2]
        have hmin := H.graph.min_abs_sub_le_dist_edgeMap e₀
          ⟨(hc_mem p hp).1.le, (hc_mem p hp).2.le⟩ ⟨(hc_mem q hq).1.le, (hc_mem q hq).2.le⟩
        rw [hd] at hmin
        rcases min_le_iff.mp hmin with h1 | h2
        · rw [H.graph.dist_edgeMap_eq_min e₀
            ⟨(hc_mem p hp).1.le, (hc_mem p hp).2.le⟩
            ⟨(hc_mem q hq).1.le, (hc_mem q hq).2.le⟩] at hd
          exact le_antisymm h1 (hd ▸ min_le_left _ _)
        · exfalso; linarith [hlt_half, hpq.trans (min_le_right (L' / 2) (L₀ / 4))]
      have h_ends_P : γ 0 ∈ P ∧ γ L' ∈ P := by
        refine ⟨?_, ?_⟩
        · have : γ 0 = ref.pointIso (.vertex (ref.model.graph.src e)) := by simp [γ]
          rw [this]; exact hP_inv _
        · have : γ L' = ref.pointIso (.vertex (ref.model.graph.tgt e)) := by simp [γ, L']
          rw [this]; exact hP_inv _
      rcases linear_of_local_abs_sub_eq hL' (lt_min (half_pos hL') (by linarith)) h_iso_small with
        hplus | hminus
      · let c₀ := c (L' / 2) - L' / 2
        have h_ext : ∀ x ∈ Set.Icc 0 L',
            c₀ + x ∈ Set.Icc 0 L₀ ∧ H.graph.edgeMap e₀ (c₀ + x) = γ x := by
          intro x hx
          have hnhds : (𝓝[Set.Ioo 0 L'] x).NeBot :=
            mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hL'.ne]; exact hx)
          have htend : Tendsto (fun t ↦ c₀ + t) (𝓝[Set.Ioo 0 L'] x) (𝓝 (c₀ + x)) :=
            (ContinuousAt.tendsto (f := fun t ↦ c₀ + t) (x := x) (by fun_prop)).mono_left
              nhdsWithin_le_nhds
          have h1 : c₀ + x ∈ Set.Icc 0 L₀ :=
            isClosed_Icc.mem_of_tendsto htend (by
              filter_upwards [self_mem_nhdsWithin] with t ht
              have hlin : c₀ + t = c t := by
                change (c (L' / 2) - L' / 2) + t = c t; rw [hplus t ht]; ring
              rw [hlin]; exact ⟨(hc_mem t ht).1.le, (hc_mem t ht).2.le⟩)
          have h2 : H.graph.edgeMap e₀ (c₀ + x) = γ x := by
            have ha := (H.graph.continuous_edgeMap e₀).continuousAt.tendsto.comp htend
            have hb : Tendsto γ (𝓝[Set.Ioo 0 L'] x) (𝓝 (γ x)) :=
              (hγ_cont.continuousWithinAt hx).mono Set.Ioo_subset_Icc_self
            have hev : (fun t ↦ H.graph.edgeMap e₀ (c₀ + t)) =ᶠ[𝓝[Set.Ioo 0 L'] x] γ := by
              filter_upwards [self_mem_nhdsWithin] with t ht
              have hlin : c₀ + t = c t := by
                change (c (L' / 2) - L' / 2) + t = c t; rw [hplus t ht]; ring
              rw [hlin, hc_eq t ht]
            exact tendsto_nhds_unique (ha.congr' hev) hb
          exact ⟨h1, h2⟩
        have hc₀_cases : c₀ = 0 ∨ c₀ = L₀ / 2 := by
          have h0 := (h_ext 0 ⟨le_rfl, hL'.le⟩).2; rw [add_zero] at h0
          have h0_mem : H.graph.edgeMap e₀ c₀ ∈ P := h0 ▸ h_ends_P.1
          have hc₀_cc : c₀ ∈ Set.Icc 0 L₀ := by simpa using (h_ext 0 ⟨le_rfl, hL'.le⟩).1
          rcases eq_or_lt_of_le hc₀_cc.1 with h0' | hpos
          · exact Or.inl h0'.symm
          · rcases eq_or_lt_of_le hc₀_cc.2 with hl' | hlt
            · exfalso
              linarith [hL', show c₀ + L' ≤ L₀ from (h_ext L' ⟨hL'.le, le_rfl⟩).1.2]
            · rw [H.graph.edgeMap_of_mem_Ioo e₀ ⟨hpos, hlt⟩] at h0_mem
              rcases Finset.mem_union.mp h0_mem with h1 | h2
              · rcases Finset.mem_image.mp h1 with ⟨_, _, hv⟩; cases hv
              · rcases Finset.mem_image.mp h2 with ⟨e₁, _, he₁⟩
                rw [H.graph.edgeMap_of_mem_Ioo e₁
                  ⟨half_pos (H.graph.edgeLen_pos e₁),
                    half_lt_self (H.graph.edgeLen_pos e₁)⟩] at he₁
                injection he₁ with he_eq hval; subst he_eq
                exact Or.inr (Subtype.mk.inj (eq_of_heq hval)).symm
        have hcL_cases : c₀ + L' = L₀ / 2 ∨ c₀ + L' = L₀ := by
          have hL_eq := (h_ext L' ⟨hL'.le, le_rfl⟩).2
          have hL_mem : H.graph.edgeMap e₀ (c₀ + L') ∈ P := hL_eq ▸ h_ends_P.2
          have hcL_cc := (h_ext L' ⟨hL'.le, le_rfl⟩).1
          rcases eq_or_lt_of_le hcL_cc.1 with h0' | hpos
          · exfalso
            linarith [hL', show 0 ≤ c₀ by simpa using (h_ext 0 ⟨le_rfl, hL'.le⟩).1.1]
          · rcases eq_or_lt_of_le hcL_cc.2 with hl' | hlt
            · exact Or.inr hl'
            · rw [H.graph.edgeMap_of_mem_Ioo e₀ ⟨hpos, hlt⟩] at hL_mem
              rcases Finset.mem_union.mp hL_mem with h1 | h2
              · rcases Finset.mem_image.mp h1 with ⟨_, _, hv⟩; cases hv
              · rcases Finset.mem_image.mp h2 with ⟨e₁, _, he₁⟩
                rw [H.graph.edgeMap_of_mem_Ioo e₁
                  ⟨half_pos (H.graph.edgeLen_pos e₁),
                    half_lt_self (H.graph.edgeLen_pos e₁)⟩] at he₁
                injection he₁ with he_eq hval; subst he_eq
                exact Or.inl (Subtype.mk.inj (eq_of_heq hval)).symm
        have h0_eq := (h_ext 0 ⟨le_rfl, hL'.le⟩).2; rw [add_zero] at h0_eq
        have hL_eq := (h_ext L' ⟨hL'.le, le_rfl⟩).2
        rw [show γ 0 = ref.pointIso (.vertex (ref.model.graph.src e)) by simp [γ]] at h0_eq
        rw [show γ L' = ref.pointIso (.vertex (ref.model.graph.tgt e)) by simp [γ, L']] at hL_eq
        rcases hc₀_cases with hc₀ | hc₀ <;> rcases hcL_cases with h | h
        · refine ⟨by linarith, Or.inl ⟨?_, ?_⟩⟩
          · rw [← h0_eq, hc₀, H.graph.edgeMap_zero]
          · rw [← hL_eq, h]
        · exfalso
          have hmid : c (L' / 2) = L₀ / 2 := by
            dsimp [c₀] at hc₀ h; linarith
          exact h_no_mid (L' / 2) ⟨half_pos hL', half_lt_self hL'⟩ hmid
        · exfalso; linarith
        · refine ⟨by linarith, Or.inr (Or.inl ⟨?_, ?_⟩)⟩
          · rw [← h0_eq, hc₀]
          · rw [← hL_eq, h, H.graph.edgeMap_edgeLen]
      · let c₀ := c (L' / 2) + L' / 2
        have h_ext : ∀ x ∈ Set.Icc 0 L',
            c₀ - x ∈ Set.Icc 0 L₀ ∧ H.graph.edgeMap e₀ (c₀ - x) = γ x := by
          intro x hx
          have hnhds : (𝓝[Set.Ioo 0 L'] x).NeBot :=
            mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hL'.ne]; exact hx)
          have htend : Tendsto (fun t ↦ c₀ - t) (𝓝[Set.Ioo 0 L'] x) (𝓝 (c₀ - x)) :=
            (ContinuousAt.tendsto (f := fun t ↦ c₀ - t) (x := x) (by fun_prop)).mono_left
              nhdsWithin_le_nhds
          have h1 : c₀ - x ∈ Set.Icc 0 L₀ :=
            isClosed_Icc.mem_of_tendsto htend (by
              filter_upwards [self_mem_nhdsWithin] with t ht
              have hlin : c₀ - t = c t := by
                change (c (L' / 2) + L' / 2) - t = c t; rw [hminus t ht]; ring
              rw [hlin]; exact ⟨(hc_mem t ht).1.le, (hc_mem t ht).2.le⟩)
          have h2 : H.graph.edgeMap e₀ (c₀ - x) = γ x := by
            have ha := (H.graph.continuous_edgeMap e₀).continuousAt.tendsto.comp htend
            have hb : Tendsto γ (𝓝[Set.Ioo 0 L'] x) (𝓝 (γ x)) :=
              (hγ_cont.continuousWithinAt hx).mono Set.Ioo_subset_Icc_self
            have hev : (fun t ↦ H.graph.edgeMap e₀ (c₀ - t)) =ᶠ[𝓝[Set.Ioo 0 L'] x] γ := by
              filter_upwards [self_mem_nhdsWithin] with t ht
              have hlin : c₀ - t = c t := by
                change (c (L' / 2) + L' / 2) - t = c t; rw [hminus t ht]; ring
              rw [hlin, hc_eq t ht]
            exact tendsto_nhds_unique (ha.congr' hev) hb
          exact ⟨h1, h2⟩
        have hc₀_cases : c₀ = L₀ / 2 ∨ c₀ = L₀ := by
          have h0 := (h_ext 0 ⟨le_rfl, hL'.le⟩).2; rw [sub_zero] at h0
          have h0_mem : H.graph.edgeMap e₀ c₀ ∈ P := h0 ▸ h_ends_P.1
          have hc₀_cc : c₀ ∈ Set.Icc 0 L₀ := by simpa using (h_ext 0 ⟨le_rfl, hL'.le⟩).1
          rcases eq_or_lt_of_le hc₀_cc.1 with h0' | hpos
          · exfalso; linarith [hL', (h_ext L' ⟨hL'.le, le_rfl⟩).1.1]
          · rcases eq_or_lt_of_le hc₀_cc.2 with hl' | hlt
            · exact Or.inr hl'
            · rw [H.graph.edgeMap_of_mem_Ioo e₀ ⟨hpos, hlt⟩] at h0_mem
              rcases Finset.mem_union.mp h0_mem with h1 | h2
              · rcases Finset.mem_image.mp h1 with ⟨_, _, hv⟩; cases hv
              · rcases Finset.mem_image.mp h2 with ⟨e₁, _, he₁⟩
                rw [H.graph.edgeMap_of_mem_Ioo e₁
                  ⟨half_pos (H.graph.edgeLen_pos e₁),
                    half_lt_self (H.graph.edgeLen_pos e₁)⟩] at he₁
                injection he₁ with he_eq hval; subst he_eq
                exact Or.inl (Subtype.mk.inj (eq_of_heq hval)).symm
        have hcL_cases : c₀ - L' = 0 ∨ c₀ - L' = L₀ / 2 := by
          have hL_eq := (h_ext L' ⟨hL'.le, le_rfl⟩).2
          have hL_mem : H.graph.edgeMap e₀ (c₀ - L') ∈ P := hL_eq ▸ h_ends_P.2
          have hcL_cc := (h_ext L' ⟨hL'.le, le_rfl⟩).1
          rcases eq_or_lt_of_le hcL_cc.1 with h0' | hpos
          · exact Or.inl h0'.symm
          · rcases eq_or_lt_of_le hcL_cc.2 with hl' | hlt
            · exfalso
              linarith [hL', show c₀ ≤ L₀ by simpa using (h_ext 0 ⟨le_rfl, hL'.le⟩).1.2]
            · rw [H.graph.edgeMap_of_mem_Ioo e₀ ⟨hpos, hlt⟩] at hL_mem
              rcases Finset.mem_union.mp hL_mem with h1 | h2
              · rcases Finset.mem_image.mp h1 with ⟨_, _, hv⟩; cases hv
              · rcases Finset.mem_image.mp h2 with ⟨e₁, _, he₁⟩
                rw [H.graph.edgeMap_of_mem_Ioo e₁
                  ⟨half_pos (H.graph.edgeLen_pos e₁),
                    half_lt_self (H.graph.edgeLen_pos e₁)⟩] at he₁
                injection he₁ with he_eq hval; subst he_eq
                exact Or.inr (Subtype.mk.inj (eq_of_heq hval)).symm
        have h0_eq := (h_ext 0 ⟨le_rfl, hL'.le⟩).2; rw [sub_zero] at h0_eq
        have hL_eq := (h_ext L' ⟨hL'.le, le_rfl⟩).2
        rw [show γ 0 = ref.pointIso (.vertex (ref.model.graph.src e)) by simp [γ]] at h0_eq
        rw [show γ L' = ref.pointIso (.vertex (ref.model.graph.tgt e)) by simp [γ, L']] at hL_eq
        rcases hc₀_cases with hc₀ | hc₀ <;> rcases hcL_cases with h | h
        · refine ⟨by linarith, Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))⟩
          · rw [← h0_eq, hc₀]
          · rw [← hL_eq, h, H.graph.edgeMap_zero]
        · exfalso; linarith
        · exfalso
          have hmid : c (L' / 2) = L₀ / 2 := by
            dsimp [c₀] at hc₀ h; linarith
          exact h_no_mid (L' / 2) ⟨half_pos hL', half_lt_self hL'⟩ hmid
        · refine ⟨by linarith, Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))⟩
          · rw [← h0_eq, hc₀, H.graph.edgeMap_edgeLen]
          · rw [← hL_eq, h]
    · exfalso
      have hL_mem : γ L' ∈ P := by
        have : γ L' = ref.pointIso (.vertex (ref.model.graph.tgt e)) := by simp [γ, L']
        rw [this]; exact hP_inv _
      let c : ℝ → ℝ := fun s ↦
        if h : γ s ∈ H.graph.openRaySet r₀ then (Classical.choose h).1 else 0
      have hc_mem : ∀ s ∈ Set.Ioo 0 L', 0 < c s := fun s hs ↦ by
        have hm := h_all_r s hs; dsimp only [c]; split_ifs
        exact (Classical.choose hm).2
      have hc_eq : ∀ s ∈ Set.Ioo 0 L', H.graph.rayMap r₀ (c s) = γ s := fun s hs ↦ by
        have hm := h_all_r s hs; dsimp only [c]; split_ifs
        rw [H.graph.rayMap_coe_Ioi r₀ (Classical.choose hm)]; exact Classical.choose_spec hm
      have h_iso_r : ∀ p ∈ Set.Ioo 0 L', ∀ q ∈ Set.Ioo 0 L',
          |q - p| ≤ L' / 2 → |c q - c p| = |q - p| := fun p hp q hq hpq ↦ by
        have hd : dist (γ p) (γ q) = |q - p| := by
          dsimp only [γ]; rw [ref.pointIso.dist_eq]
          exact ref.model.graph.dist_edgeMap_eq_abs_sub_of_le_half e
            ⟨hp.1.le, hp.2.le⟩ ⟨hq.1.le, hq.2.le⟩ hpq
        rwa [← hc_eq p hp, ← hc_eq q hq,
          H.graph.dist_rayMap_eq_abs_sub r₀ (hc_mem p hp).le (hc_mem q hq).le] at hd
      rcases linear_of_local_abs_sub_eq hL' (half_pos hL') h_iso_r with hplus | hminus
      · let c₀ := c (L' / 2) - L' / 2
        have hnhds : (𝓝[Set.Ioo 0 L'] L').NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp
            (by rw [closure_Ioo hL'.ne]; exact ⟨hL'.le, le_rfl⟩)
        have htend : Tendsto (fun t ↦ c₀ + t) (𝓝[Set.Ioo 0 L'] L') (𝓝 (c₀ + L')) :=
          (ContinuousAt.tendsto (f := fun t ↦ c₀ + t) (x := L') (by fun_prop)).mono_left
            nhdsWithin_le_nhds
        have h2 : H.graph.rayMap r₀ (c₀ + L') = γ L' := by
          have ha := (H.graph.continuous_rayMap r₀).continuousAt.tendsto.comp htend
          have hb : Tendsto γ (𝓝[Set.Ioo 0 L'] L') (𝓝 (γ L')) :=
            (hγ_cont.continuousWithinAt ⟨hL'.le, le_rfl⟩).mono Set.Ioo_subset_Icc_self
          have hev : (fun t ↦ H.graph.rayMap r₀ (c₀ + t)) =ᶠ[𝓝[Set.Ioo 0 L'] L'] γ := by
            filter_upwards [self_mem_nhdsWithin] with t ht
            have hlin : c₀ + t = c t := by
              change (c (L' / 2) - L' / 2) + t = c t; rw [hplus t ht]; ring
            rw [hlin, hc_eq t ht]
          exact tendsto_nhds_unique (ha.congr' hev) hb
        have h0_nn : 0 ≤ c₀ := by
          have hnhds0 : (𝓝[Set.Ioo 0 L'] 0).NeBot :=
            mem_closure_iff_nhdsWithin_neBot.mp
              (by rw [closure_Ioo hL'.ne]; exact ⟨le_rfl, hL'.le⟩)
          have htend0 : Tendsto (fun t ↦ c₀ + t) (𝓝[Set.Ioo 0 L'] 0) (𝓝 (c₀ + 0)) :=
            (ContinuousAt.tendsto (f := fun t ↦ c₀ + t) (x := 0) (by fun_prop)).mono_left
              nhdsWithin_le_nhds
          have hcl := isClosed_Ici.mem_of_tendsto htend0 (by
            filter_upwards [self_mem_nhdsWithin] with t ht
            have hlin : c₀ + t = c t := by
              change (c (L' / 2) - L' / 2) + t = c t; rw [hplus t ht]; ring
            exact hlin ▸ (hc_mem t ht).le)
          simpa using hcl
        exact h_no_ray (γ L') hL_mem r₀ (c₀ + L') (by linarith) h2.symm
      · let c₀ := c (L' / 2) + L' / 2
        have hnhds : (𝓝[Set.Ioo 0 L'] 0).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp
            (by rw [closure_Ioo hL'.ne]; exact ⟨le_rfl, hL'.le⟩)
        have htend : Tendsto (fun t ↦ c₀ - t) (𝓝[Set.Ioo 0 L'] 0) (𝓝 (c₀ - 0)) :=
          (ContinuousAt.tendsto (f := fun t ↦ c₀ - t) (x := 0) (by fun_prop)).mono_left
            nhdsWithin_le_nhds
        have h2 : H.graph.rayMap r₀ c₀ = γ 0 := by
          have ha := (H.graph.continuous_rayMap r₀).continuousAt.tendsto.comp htend
          have hb : Tendsto γ (𝓝[Set.Ioo 0 L'] 0) (𝓝 (γ 0)) :=
            (hγ_cont.continuousWithinAt ⟨le_rfl, hL'.le⟩).mono Set.Ioo_subset_Icc_self
          have hev : (fun t ↦ H.graph.rayMap r₀ (c₀ - t)) =ᶠ[𝓝[Set.Ioo 0 L'] 0] γ := by
            filter_upwards [self_mem_nhdsWithin] with t ht
            have hlin : c₀ - t = c t := by
              change (c (L' / 2) + L' / 2) - t = c t; rw [hminus t ht]; ring
            rw [hlin, hc_eq t ht]
          simpa using tendsto_nhds_unique (ha.congr' hev) hb
        have hL_nn : 0 ≤ c₀ - L' := by
          have hnhdsL : (𝓝[Set.Ioo 0 L'] L').NeBot :=
            mem_closure_iff_nhdsWithin_neBot.mp
              (by rw [closure_Ioo hL'.ne]; exact ⟨hL'.le, le_rfl⟩)
          have htendL : Tendsto (fun t ↦ c₀ - t) (𝓝[Set.Ioo 0 L'] L') (𝓝 (c₀ - L')) :=
            (ContinuousAt.tendsto (f := fun t ↦ c₀ - t) (x := L') (by fun_prop)).mono_left
              nhdsWithin_le_nhds
          exact isClosed_Ici.mem_of_tendsto htendL (by
            filter_upwards [self_mem_nhdsWithin] with t ht
            have hlin : c₀ - t = c t := by
              change (c (L' / 2) + L' / 2) - t = c t; rw [hminus t ht]; ring
            exact hlin ▸ (hc_mem t ht).le)
        have h0_mem : γ 0 ∈ P := by
          have : γ 0 = ref.pointIso (.vertex (ref.model.graph.src e)) := by simp [γ]
          rw [this]; exact hP_inv _
        exact h_no_ray (γ 0) h0_mem r₀ c₀ (by linarith) h2.symm
  -- Helper bound: for any `e₀ : H.BEdge`, `v_end ∈ {src e₀, tgt e₀}`, `v_opp` the other endpoint,
  -- `m₀ = edgeMap e₀ (L₀ / 2)`, and any `y : H.graph.Point` not on the open `(v_end, m₀)` half,
  -- `2 * N * min (dist v_end y) (dist m₀ y) ≤ M * (dist v_end y + dist m₀ y - L₀ / 2)`.
  have h_half_clamp : ∀ (e₀ : H.BEdge) (isSrc : Bool) (y : H.graph.Point),
      let L₀ := H.graph.edgeLen e₀
      let v_end : H.graph.Point :=
        if isSrc then .vertex (H.graph.src e₀) else .vertex (H.graph.tgt e₀)
      let v_opp : H.graph.Point :=
        if isSrc then .vertex (H.graph.tgt e₀) else .vertex (H.graph.src e₀)
      let m₀ := H.graph.edgeMap e₀ (L₀ / 2)
      (∀ t : ℝ, (if isSrc then t ∈ Set.Ioo 0 (L₀ / 2) else t ∈ Set.Ioo (L₀ / 2) L₀) →
        y ≠ H.graph.edgeMap e₀ t) →
      2 * (N : ℝ) * min (dist v_end y) (dist m₀ y) ≤
        (M : ℝ) * (dist v_end y + dist m₀ y - L₀ / 2) := by
    intro e₀ isSrc y L₀ v_end v_opp m₀ hnot_half
    have hL₀ : 0 < L₀ := H.graph.edgeLen_pos e₀
    have hv_ne : (if isSrc then H.graph.src e₀ else H.graph.tgt e₀) ≠
        (if isSrc then H.graph.tgt e₀ else H.graph.src e₀) := by
      cases isSrc
      · exact Ne.symm (hloopless e₀)
      · exact hloopless e₀
    have hdist_vv : δ ≤ dist v_end v_opp := by
      have h := dist_vertex_ge_min_edgeLen δ hδ_pos hδ_le hv_ne
      cases isSrc <;> simpa [v_end, v_opp] using h
    have hv_opp_le : dist v_end v_opp ≤ L_max := by
      have hlen : dist v_end v_opp ≤ L₀ := by
        cases isSrc
        · dsimp [v_end, v_opp]
          rw [← H.graph.edgeMap_edgeLen e₀, ← H.graph.edgeMap_zero e₀]
          exact (H.graph.dist_edgeMap_le e₀ L₀ 0).trans
            (by rw [zero_sub, abs_neg, abs_of_pos hL₀])
        · dsimp [v_end, v_opp]
          rw [← H.graph.edgeMap_zero e₀, ← H.graph.edgeMap_edgeLen e₀]
          exact (H.graph.dist_edgeMap_le e₀ 0 L₀).trans
            (by rw [sub_zero, abs_of_pos hL₀])
      exact hlen.trans (hL_max_le e₀)
    by_cases hy_open : y ∈ H.graph.openEdgeSet e₀
    · rcases hy_open with ⟨t, rfl⟩
      rw [← H.graph.edgeMap_coe_Ioo e₀ t] at hnot_half ⊢
      have hm₀_dist : dist m₀ (H.graph.edgeMap e₀ t.1) = |t.1 - L₀ / 2| :=
        H.graph.dist_edgeMap_eq_abs_sub_of_le_half e₀
          ⟨(half_pos hL₀).le, (half_lt_self hL₀).le⟩ ⟨t.2.1.le, t.2.2.le⟩
          (by rw [abs_le]; constructor <;> linarith [t.2.1, t.2.2])
      have hv_end_dist : dist v_end (H.graph.edgeMap e₀ t.1) =
          min ((if isSrc then t.1 else L₀ - t.1))
            ((if isSrc then L₀ - t.1 else t.1) + dist v_opp v_end) := by
        cases isSrc
        · dsimp [v_end, v_opp, L₀]
          conv_lhs => rw [← H.graph.edgeMap_edgeLen e₀]
          rw [H.graph.dist_edgeMap_eq_min e₀ ⟨hL₀.le, le_rfl⟩ ⟨t.2.1.le, t.2.2.le⟩]
          have h1 : |t.1 - H.graph.edgeLen e₀| = H.graph.edgeLen e₀ - t.1 := by
            rw [abs_of_nonpos (sub_nonpos.mpr t.2.2.le), neg_sub]
          rw [h1, show H.graph.edgeLen e₀ - (H.graph.edgeLen e₀ - t.1) = t.1 by ring]
        · dsimp [v_end, v_opp, L₀]
          conv_lhs => rw [← H.graph.edgeMap_zero e₀]
          rw [H.graph.dist_edgeMap_eq_min e₀ ⟨le_rfl, hL₀.le⟩ ⟨t.2.1.le, t.2.2.le⟩,
            sub_zero, abs_of_pos t.2.1, dist_comm (.vertex (H.graph.tgt e₀) : H.graph.Point)]
      -- `t.1` lies in the opposite half `[L₀/2, L₀)` (if `isSrc`) or `(0, L₀/2]` (if `!isSrc`)
      have ht_opp : (if isSrc then L₀ / 2 ≤ t.1 else t.1 ≤ L₀ / 2) := by
        cases isSrc
        · simp only [Bool.false_eq_true, ↓reduceIte] at hnot_half ⊢
          by_contra hgt; push Not at hgt
          exact hnot_half t.1 ⟨hgt, t.2.2⟩ rfl
        · simp only [↓reduceIte] at hnot_half ⊢
          by_contra hlt; push Not at hlt
          exact hnot_half t.1 ⟨t.2.1, hlt⟩ rfl
      let u := |t.1 - L₀ / 2|
      have hu_nn : 0 ≤ u := abs_nonneg _
      have hu_le : u ≤ L_max := by
        have : u ≤ L₀ / 2 := by
          dsimp [u]; rw [abs_le]; constructor <;> linarith [t.2.1, t.2.2]
        linarith [hL_max_le e₀]
      have hsum_ge : min (2 * u) δ ≤
          dist v_end (H.graph.edgeMap e₀ t.1) + dist m₀ (H.graph.edgeMap e₀ t.1) - L₀ / 2 := by
        rw [hv_end_dist, hm₀_dist]
        cases isSrc <;> dsimp [u] at ht_opp ⊢
        · rw [abs_of_nonpos (sub_nonpos.mpr ht_opp),
            show -(t.1 - L₀ / 2) = L₀ / 2 - t.1 by ring]
          rcases min_cases (L₀ - t.1) (t.1 + dist v_opp v_end) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
            rw [hm]
          · exact (min_le_left _ _).trans (by linarith)
          · exact (min_le_right _ _).trans (by rw [dist_comm] at hdist_vv; linarith)
        · rw [abs_of_nonneg (sub_nonneg.mpr ht_opp)]
          rcases min_cases t.1 (L₀ - t.1 + dist v_opp v_end) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm]
          · exact (min_le_left _ _).trans (by linarith)
          · exact (min_le_right _ _).trans (by rw [dist_comm] at hdist_vv; linarith)
      have hmin_le_u :
          min (dist v_end (H.graph.edgeMap e₀ t.1)) (dist m₀ (H.graph.edgeMap e₀ t.1)) ≤ u :=
        (min_le_right _ _).trans_eq hm₀_dist
      rcases min_cases (2 * u) δ with ⟨hmin_u, huδ⟩ | ⟨hmin_δ, hδu⟩
      · have hprod : 2 * (N : ℝ) * u ≤ (M : ℝ) * (2 * u) := by
          have : (N : ℝ) * (2 * u) ≤ (M : ℝ) * (2 * u) :=
            mul_le_mul_of_nonneg_right hM_ge_N (by linarith)
          linarith
        calc 2 * (N : ℝ) * min (dist v_end _) (dist m₀ _)
            ≤ 2 * (N : ℝ) * u := mul_le_mul_of_nonneg_left hmin_le_u (by positivity)
          _ ≤ (M : ℝ) * (2 * u) := hprod
          _ = (M : ℝ) * min (2 * u) δ := by rw [hmin_u]
          _ ≤ (M : ℝ) * (dist v_end _ + dist m₀ _ - L₀ / 2) :=
              mul_le_mul_of_nonneg_left hsum_ge (Nat.cast_nonneg M)
      · have hprod : 2 * (N : ℝ) * u ≤ (M : ℝ) * δ := by
          have h1 : u ≤ δ * (L_max / δ + 1) := by
            have hdiv : u / δ ≤ L_max / δ + 1 := by
              have : u / δ ≤ L_max / δ := div_le_div_of_nonneg_right hu_le hδ_pos.le
              linarith
            have hmul := (div_le_iff₀' hδ_pos).mp hdiv
            linarith
          calc 2 * (N : ℝ) * u ≤ 2 * (N : ℝ) * (δ * (L_max / δ + 1)) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (2 * (N : ℝ) * (L_max / δ + 1)) * δ := by ring
            _ ≤ (M : ℝ) * δ := mul_le_mul_of_nonneg_right hM_ge_bound hδ_pos.le
        calc 2 * (N : ℝ) * min (dist v_end _) (dist m₀ _)
            ≤ 2 * (N : ℝ) * u := mul_le_mul_of_nonneg_left hmin_le_u (by positivity)
          _ ≤ (M : ℝ) * δ := hprod
          _ = (M : ℝ) * min (2 * u) δ := by rw [hmin_δ]
          _ ≤ (M : ℝ) * (dist v_end _ + dist m₀ _ - L₀ / 2) :=
              mul_le_mul_of_nonneg_left hsum_ge (Nat.cast_nonneg M)
    · have hm₀_eq := dist_edgeMap_eq_min_of_notMem_openEdgeSet H.graph e₀
        ⟨half_pos hL₀, half_lt_self hL₀⟩ hy_open
      change dist y m₀ = _ at hm₀_eq
      rw [dist_comm y m₀, dist_comm y (.vertex (H.graph.src e₀)),
        dist_comm y (.vertex (H.graph.tgt e₀))] at hm₀_eq
      have hm₀_cases : dist m₀ y = min (dist v_end y + L₀ / 2) (dist v_opp y + L₀ / 2) := by
        cases isSrc <;> dsimp [v_end, v_opp, L₀] at hm₀_eq ⊢
        · rw [hm₀_eq, min_comm]; ring_nf
        · rw [hm₀_eq]; ring_nf
      rcases min_cases (dist v_end y + L₀ / 2) (dist v_opp y + L₀ / 2) with
        ⟨h_end, _⟩ | ⟨h_opp, _⟩
      · rw [hm₀_cases, h_end]
        have hsum : dist v_end y + (dist v_end y + L₀ / 2) - L₀ / 2 = 2 * dist v_end y := by ring
        rw [hsum]
        have hmin_le : min (dist v_end y) (dist v_end y + L₀ / 2) ≤ dist v_end y := min_le_left _ _
        calc 2 * (N : ℝ) * min (dist v_end y) (dist v_end y + L₀ / 2)
            ≤ 2 * (N : ℝ) * dist v_end y := mul_le_mul_of_nonneg_left hmin_le (by positivity)
          _ = (N : ℝ) * (2 * dist v_end y) := by ring
          _ ≤ (M : ℝ) * (2 * dist v_end y) :=
              mul_le_mul_of_nonneg_right hM_ge_N (by positivity)
      · rw [hm₀_cases, h_opp]
        have hsum :
            dist v_end y + (dist v_opp y + L₀ / 2) - L₀ / 2 = dist v_end y + dist v_opp y := by
          ring
        rw [hsum]
        have hS_ge_δ : δ ≤ dist v_end y + dist v_opp y :=
          hdist_vv.trans ((dist_triangle v_end y v_opp).trans (by rw [dist_comm y v_opp]))
        have hmin_le : min (dist v_end y) (dist v_opp y + L₀ / 2) ≤
            (L_max / δ + 1) * (dist v_end y + dist v_opp y) := by
          have hv_tri : dist v_end y ≤ L_max + (dist v_end y + dist v_opp y) := by
            linarith [hv_opp_le, dist_triangle v_end v_opp y,
              dist_nonneg (x := v_end) (y := y)]
          have hL_bound : L_max ≤ (L_max / δ) * (dist v_end y + dist v_opp y) := by
            have h1 : L_max / δ * δ ≤ L_max / δ * (dist v_end y + dist v_opp y) :=
              mul_le_mul_of_nonneg_left hS_ge_δ (div_nonneg hL_max_nn hδ_pos.le)
            rwa [div_mul_cancel₀ _ hδ_pos.ne'] at h1
          have hadd : L_max + (dist v_end y + dist v_opp y) ≤
              (L_max / δ + 1) * (dist v_end y + dist v_opp y) := by linarith
          exact (min_le_left _ _).trans (hv_tri.trans hadd)
        calc 2 * (N : ℝ) * min (dist v_end y) (dist v_opp y + L₀ / 2)
            ≤ 2 * (N : ℝ) * ((L_max / δ + 1) * (dist v_end y + dist v_opp y)) :=
              mul_le_mul_of_nonneg_left hmin_le (by positivity)
          _ = (2 * (N : ℝ) * (L_max / δ + 1)) * (dist v_end y + dist v_opp y) := by ring
          _ ≤ (M : ℝ) * (dist v_end y + dist v_opp y) :=
              mul_le_mul_of_nonneg_right hM_ge_bound
                (add_nonneg dist_nonneg dist_nonneg)
  have hgeod : ∀ e : ref.model.BEdge,
      dist (.vertex (ref.model.graph.src e) : ref.model.graph.Point)
        (.vertex (ref.model.graph.tgt e)) = ref.model.graph.edgeLen e := by
    intro e
    obtain ⟨e₀, hlen, hcases⟩ := hedge_half e
    let L₀ := H.graph.edgeLen e₀
    have hL₀ : 0 < L₀ := H.graph.edgeLen_pos e₀
    rw [← ref.pointIso.dist_eq, hlen]
    rcases hcases with ⟨hs, ht⟩ | ⟨hs, ht⟩ | ⟨hs, ht⟩ | ⟨hs, ht⟩
    · rw [hs, ht, ← H.graph.edgeMap_zero e₀]
      exact (H.graph.dist_edgeMap_eq_abs_sub_of_le_half e₀ ⟨le_rfl, hL₀.le⟩
        ⟨(half_pos hL₀).le, (half_lt_self hL₀).le⟩
        (by rw [sub_zero, abs_of_pos (half_pos hL₀)])).trans
        (by rw [sub_zero, abs_of_pos (half_pos hL₀)])
    · rw [hs, ht, ← H.graph.edgeMap_edgeLen e₀]
      exact (H.graph.dist_edgeMap_eq_abs_sub_of_le_half e₀
        ⟨(half_pos hL₀).le, (half_lt_self hL₀).le⟩ ⟨hL₀.le, le_rfl⟩
        (by rw [show L₀ - L₀ / 2 = L₀ / 2 by ring, abs_of_pos (half_pos hL₀)])).trans
        (by rw [show L₀ - L₀ / 2 = L₀ / 2 by ring, abs_of_pos (half_pos hL₀)])
    · rw [hs, ht, ← H.graph.edgeMap_zero e₀]
      exact (H.graph.dist_edgeMap_eq_abs_sub_of_le_half e₀
        ⟨(half_pos hL₀).le, (half_lt_self hL₀).le⟩ ⟨le_rfl, hL₀.le⟩
        (by rw [zero_sub, abs_neg, abs_of_pos (half_pos hL₀)])).trans
        (by rw [zero_sub, abs_neg, abs_of_pos (half_pos hL₀)])
    · rw [hs, ht, ← H.graph.edgeMap_edgeLen e₀]
      exact (H.graph.dist_edgeMap_eq_abs_sub_of_le_half e₀ ⟨hL₀.le, le_rfl⟩
        ⟨(half_pos hL₀).le, (half_lt_self hL₀).le⟩
        (by rw [show L₀ / 2 - L₀ = -(L₀ / 2) by ring, abs_neg, abs_of_pos (half_pos hL₀)])).trans
        (by rw [show L₀ / 2 - L₀ = -(L₀ / 2) by ring, abs_neg, abs_of_pos (half_pos hL₀)])
  have h_point_of_dists : ∀ (e₀ : H.BEdge) (isSrc : Bool) (z : H.graph.Point) (a : ℝ),
      a ∈ Set.Ioo 0 (H.graph.edgeLen e₀ / 2) →
      dist z (H.graph.edgeMap e₀ (H.graph.edgeLen e₀ / 2)) = a →
      dist z (if isSrc then .vertex (H.graph.src e₀) else .vertex (H.graph.tgt e₀)) =
        H.graph.edgeLen e₀ / 2 - a →
      z = H.graph.edgeMap e₀
        (if isSrc then H.graph.edgeLen e₀ / 2 - a else H.graph.edgeLen e₀ / 2 + a) := by
    intro e₀ isSrc z a ha hzm hzv
    let L₀ := H.graph.edgeLen e₀
    have hL₀ : 0 < L₀ := H.graph.edgeLen_pos e₀
    have hz_in : z ∈ H.graph.openEdgeSet e₀ := by
      by_contra hout
      have hmin := min_le_dist_edgeMap_of_notMem_openEdgeSet H.graph e₀
        ⟨half_pos hL₀, half_lt_self hL₀⟩ hout
      rw [hzm] at hmin
      have : min (L₀ / 2) (L₀ - L₀ / 2) = L₀ / 2 := by
        rw [show L₀ - L₀ / 2 = L₀ / 2 by ring, min_self]
      linarith [ha.2]
    rcases hz_in with ⟨u, hu⟩
    have hu_eq : z = H.graph.edgeMap e₀ u.1 := by rw [← hu, H.graph.edgeMap_coe_Ioo]
    have hmid_dist : |L₀ / 2 - u.1| = a := by
      have hm := H.graph.dist_edgeMap_eq_abs_sub_of_le_half e₀
        ⟨u.2.1.le, u.2.2.le⟩ ⟨(half_pos hL₀).le, (half_lt_self hL₀).le⟩
        (by rw [abs_le]; constructor <;> linarith [u.2.1, u.2.2])
      rw [← hu_eq, hzm] at hm
      exact hm.symm
    have hd_pos : 0 < dist (.vertex (H.graph.src e₀) : H.graph.Point)
        (.vertex (H.graph.tgt e₀)) :=
      hδ_pos.trans_le (dist_vertex_ge_min_edgeLen δ hδ_pos hδ_le (hloopless e₀))
    rw [hu_eq] at hzv ⊢
    cases isSrc
    · simp only [Bool.false_eq_true, ↓reduceIte] at hzv ⊢
      rw [← H.graph.edgeMap_edgeLen e₀,
        H.graph.dist_edgeMap_eq_min e₀ ⟨u.2.1.le, u.2.2.le⟩ ⟨hL₀.le, le_rfl⟩,
        abs_of_nonneg (sub_nonneg.mpr u.2.2.le)] at hzv
      have hu_val : u.1 = L₀ / 2 + a := by
        rcases min_cases (L₀ - u.1) (L₀ - (L₀ - u.1) +
          dist (.vertex (H.graph.src e₀) : H.graph.Point) (.vertex (H.graph.tgt e₀))) with
          ⟨hm, _⟩ | ⟨hm, _⟩ <;>
        cases abs_cases (L₀ / 2 - u.1) <;> linarith [ha.1, ha.2, hzv, hmid_dist, hd_pos]
      rw [hu_val]
    · simp only [↓reduceIte] at hzv ⊢
      rw [← H.graph.edgeMap_zero e₀,
        H.graph.dist_edgeMap_eq_min e₀ ⟨u.2.1.le, u.2.2.le⟩ ⟨le_rfl, hL₀.le⟩,
        zero_sub, abs_neg, abs_of_pos u.2.1] at hzv
      have hu_val : u.1 = L₀ / 2 - a := by
        rcases min_cases u.1 (L₀ - u.1 +
          dist (.vertex (H.graph.src e₀) : H.graph.Point) (.vertex (H.graph.tgt e₀))) with
          ⟨hm, _⟩ | ⟨hm, _⟩ <;>
        cases abs_cases (L₀ / 2 - u.1) <;> linarith [ha.1, ha.2, hzv, hmid_dist, hd_pos]
      rw [hu_val]
  refine ⟨ref, M, hgeod, ?_, hray, fun v ↦ hP_sub (.vertex v) (hV v)⟩
  intro e q hq
  obtain ⟨e₀, hlen, hcases⟩ := hedge_half e
  let L₀ := H.graph.edgeLen e₀
  have hL₀ : 0 < L₀ := H.graph.edgeLen_pos e₀
  rw [← ref.pointIso.dist_eq, ← ref.pointIso.dist_eq, hlen]
  have hmiss : ∀ s ∈ Set.Ioo 0 (L₀ / 2),
      ref.pointIso (ref.model.graph.edgeMap e s) ≠ ref.pointIso q := by
    intro s hs h
    have hs' : s ∈ Set.Ioo 0 (ref.model.graph.edgeLen e) := hlen.symm ▸ hs
    have hq_eq : q = ref.model.graph.edgeMap e s := (ref.pointIso.injective h).symm
    rw [hq_eq, ref.model.graph.edgeMap_of_mem_Ioo e hs'] at hq
    exact hq (ref.model.graph.edge_mem_openEdgeSet e ⟨s, hs'⟩)
  have hd_src : ∀ s ∈ Set.Ioo 0 (L₀ / 2),
      dist (ref.model.graph.edgeMap e s) (.vertex (ref.model.graph.src e)) = s := by
    intro s hs
    rw [← ref.model.graph.edgeMap_zero e,
      ref.model.graph.dist_edgeMap_eq_min e ⟨hs.1.le, hlen ▸ hs.2.le⟩
        ⟨le_rfl, (ref.model.graph.edgeLen_pos e).le⟩,
      zero_sub, abs_neg, abs_of_pos hs.1, hgeod e]
    exact min_eq_left (by linarith [hlen, hs.2])
  have hd_tgt : ∀ s ∈ Set.Ioo 0 (L₀ / 2),
      dist (ref.model.graph.edgeMap e s) (.vertex (ref.model.graph.tgt e)) = L₀ / 2 - s := by
    intro s hs
    rw [← ref.model.graph.edgeMap_edgeLen e,
      ref.model.graph.dist_edgeMap_eq_min e ⟨hs.1.le, hlen ▸ hs.2.le⟩
        ⟨(ref.model.graph.edgeLen_pos e).le, le_rfl⟩,
      hlen, abs_of_nonneg (sub_nonneg.mpr hs.2.le), hgeod e, hlen]
    exact min_eq_left (by linarith [hs.1])
  rcases hcases with ⟨hs, ht⟩ | ⟨hs, ht⟩ | ⟨hs, ht⟩ | ⟨hs, ht⟩
  · rw [hs, ht]
    refine h_half_clamp e₀ true (ref.pointIso q) fun t ht_oo heq ↦ ?_
    simp only [↓reduceIte] at ht_oo
    have h1 : dist (ref.pointIso (ref.model.graph.edgeMap e t)) (.vertex (H.graph.src e₀)) = t := by
      rw [← hs, ref.pointIso.dist_eq, hd_src t ht_oo]
    have h2 : dist (ref.pointIso (ref.model.graph.edgeMap e t))
        (H.graph.edgeMap e₀ (L₀ / 2)) = L₀ / 2 - t := by
      rw [← ht, ref.pointIso.dist_eq, hd_tgt t ht_oo]
    have hseg := h_point_of_dists e₀ true (ref.pointIso (ref.model.graph.edgeMap e t))
      (L₀ / 2 - t) ⟨by linarith [ht_oo.2], by linarith [ht_oo.1]⟩ h2
      (by simp only [↓reduceIte]; rw [h1]; dsimp only [L₀]; ring)
    dsimp only [L₀] at hseg
    rw [show H.graph.edgeLen e₀ / 2 - (H.graph.edgeLen e₀ / 2 - t) = t by ring] at hseg
    exact hmiss t ht_oo (hseg.trans heq.symm)
  · rw [hs, ht, min_comm, add_comm (dist (H.graph.edgeMap e₀ (L₀ / 2)) _)]
    refine h_half_clamp e₀ false (ref.pointIso q) fun t ht_oo heq ↦ ?_
    simp only [Bool.false_eq_true, ↓reduceIte] at ht_oo
    let s := t - L₀ / 2
    have hs_oo : s ∈ Set.Ioo 0 (L₀ / 2) :=
      ⟨by dsimp [s]; linarith [ht_oo.1], by dsimp [s]; linarith [ht_oo.2]⟩
    have h1 : dist (ref.pointIso (ref.model.graph.edgeMap e s))
        (H.graph.edgeMap e₀ (L₀ / 2)) = s := by
      rw [← hs, ref.pointIso.dist_eq, hd_src s hs_oo]
    have h2 : dist (ref.pointIso (ref.model.graph.edgeMap e s))
        (.vertex (H.graph.tgt e₀)) = L₀ / 2 - s := by
      rw [← ht, ref.pointIso.dist_eq, hd_tgt s hs_oo]
    have hseg := h_point_of_dists e₀ false (ref.pointIso (ref.model.graph.edgeMap e s))
      s hs_oo h1 (by simpa using h2)
    dsimp only [s, L₀] at hseg
    rw [show H.graph.edgeLen e₀ / 2 + (t - H.graph.edgeLen e₀ / 2) = t by ring] at hseg
    exact hmiss s hs_oo (hseg.trans heq.symm)
  · rw [hs, ht, min_comm, add_comm (dist (H.graph.edgeMap e₀ (L₀ / 2)) _)]
    refine h_half_clamp e₀ true (ref.pointIso q) fun t ht_oo heq ↦ ?_
    simp only [↓reduceIte] at ht_oo
    let s := L₀ / 2 - t
    have hs_oo : s ∈ Set.Ioo 0 (L₀ / 2) :=
      ⟨by dsimp [s]; linarith [ht_oo.2], by dsimp [s]; linarith [ht_oo.1]⟩
    have h1 : dist (ref.pointIso (ref.model.graph.edgeMap e s))
        (H.graph.edgeMap e₀ (L₀ / 2)) = s := by
      rw [← hs, ref.pointIso.dist_eq, hd_src s hs_oo]
    have h2 : dist (ref.pointIso (ref.model.graph.edgeMap e s))
        (.vertex (H.graph.src e₀)) = L₀ / 2 - s := by
      rw [← ht, ref.pointIso.dist_eq, hd_tgt s hs_oo]
    have hseg := h_point_of_dists e₀ true (ref.pointIso (ref.model.graph.edgeMap e s))
      s hs_oo h1 (by simpa using h2)
    dsimp only [s, L₀] at hseg
    rw [show H.graph.edgeLen e₀ / 2 - (H.graph.edgeLen e₀ / 2 - t) = t by ring] at hseg
    exact hmiss s hs_oo (hseg.trans heq.symm)
  · rw [hs, ht]
    refine h_half_clamp e₀ false (ref.pointIso q) fun t ht_oo heq ↦ ?_
    simp only [Bool.false_eq_true, ↓reduceIte] at ht_oo
    let s := L₀ - t
    have hs_oo : s ∈ Set.Ioo 0 (L₀ / 2) :=
      ⟨by dsimp [s]; linarith [ht_oo.2], by dsimp [s]; linarith [ht_oo.1]⟩
    have h1 : dist (ref.pointIso (ref.model.graph.edgeMap e s)) (.vertex (H.graph.tgt e₀)) = s := by
      rw [← hs, ref.pointIso.dist_eq, hd_src s hs_oo]
    have h2 : dist (ref.pointIso (ref.model.graph.edgeMap e s))
        (H.graph.edgeMap e₀ (L₀ / 2)) = L₀ / 2 - s := by
      rw [← ht, ref.pointIso.dist_eq, hd_tgt s hs_oo]
    have hseg := h_point_of_dists e₀ false (ref.pointIso (ref.model.graph.edgeMap e s))
      (L₀ / 2 - s) ⟨by linarith [hs_oo.2], by linarith [hs_oo.1]⟩ h2
      (by simp only [Bool.false_eq_true, ↓reduceIte]; rw [h1]; dsimp only [L₀]; ring)
    dsimp only [s, L₀] at hseg
    rw [show H.graph.edgeLen e₀ / 2 + (H.graph.edgeLen e₀ / 2 - (H.graph.edgeLen e₀ - t)) = t by
      ring] at hseg
    exact hmiss s hs_oo (hseg.trans heq.symm)

end MidpointRefinement

end Papers.arxiv_2304_03508
