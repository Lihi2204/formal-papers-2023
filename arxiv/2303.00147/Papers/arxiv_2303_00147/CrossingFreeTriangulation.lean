module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Non-crossing Hamiltonian
   Paths and Cycles in Output-Polynomial Time", arXiv:2303.00147,
   https://arxiv.org/abs/2303.00147, DOI: https://doi.org/10.1007/s00453-024-01255-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00147.Defs
public import Papers.arxiv_2303_00147.ConvexGeometry
public import Papers.arxiv_2303_00147.PolygonGeometry
public import Papers.arxiv_2303_00147.CrossingFreeDefs
public import Papers.arxiv_2303_00147.CrossingFreeLeftEdge

import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Empty-Triangle Triangulation of a Maximal Crossing-Free Graph

Proves the two core structural theorems of maximal crossing-free straight-line graphs `E` on
`V = P ∪ {A, B, C}`:

* `exists_unique_emptyTriangle_on_left_of_edge`: on the left side of every directed edge `(u, v)`
  of `E` that has at least one vertex of `V` strictly to its left, there exists a unique empty
  triangle `{u, v, w}` of `E`.
* `emptyTriangles_disjoint_interior`: distinct empty triangles of `E` have disjoint open
  interiors.

## Main results

* `exists_unique_emptyTriangle_on_left_of_edge`
* `emptyTriangles_disjoint_interior`
-/

public section

namespace Papers.arxiv_2303_00147

open Set

/-- Helper: cyclic orientation invariance under positive sign. -/
private theorem orient2D_pos_cyclic {a b c : EuclideanSpace ℝ (Fin 2)} (h : 0 < orient2D a b c) :
    0 < orient2D b c a ∧ 0 < orient2D c a b := by
  rw [orient2D_eq] at h
  exact ⟨by rw [orient2D_eq]; linarith, by rw [orient2D_eq]; linarith⟩

/-- Helper: positive `baryWeight w u v p` on a positively oriented triangle `(u, v, w)` means
`0 < orient2D u v p`, and positive `baryWeight v w u p` means `orient2D u w p < 0`. -/
private theorem orient2D_of_baryWeight_pos {u v w : EuclideanSpace ℝ (Fin 2)}
    (hw_pos : 0 < orient2D u v w) :
    (∀ p, 0 < baryWeight w u v p → 0 < orient2D u v p) ∧
    (∀ p, 0 < baryWeight v w u p → orient2D u w p < 0) := by
  obtain ⟨hvwu, hwuv⟩ := orient2D_pos_cyclic hw_pos
  refine ⟨fun p h ↦ ?_, fun p h ↦ ?_⟩
  · rw [baryWeight_eq, ← orient2D_eq] at h
    exact (div_pos_iff_of_pos_right hwuv).mp h
  · rw [baryWeight_eq, ← orient2D_eq] at h
    have hwu := (div_pos_iff_of_pos_right hvwu).mp h
    rw [orient2D_eq] at hwu ⊢; linarith

/-- Helper: if `q ∈ openSegment c d` and `p ∈ {c, d}`, then `openSegment q p ⊆ openSegment c d`. -/
private theorem openSegment_sub_of_mem_openSegment {c d q p : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ openSegment ℝ c d) (hp : p = c ∨ p = d) :
    openSegment ℝ q p ⊆ openSegment ℝ c d := by
  rcases hp with rfl | rfl
  · rw [openSegment_symm ℝ q p]
    intro y hy; rw [openSegment_eq_image_lineMap] at hq hy ⊢
    rcases hq with ⟨α, ⟨hα0, hα1⟩, rfl⟩; rcases hy with ⟨β, ⟨hβ0, hβ1⟩, rfl⟩
    refine ⟨β * α, ⟨mul_pos hβ0 hα0, by nlinarith only [hα0, hα1, hβ0, hβ1]⟩,
      eq_of_coord_eq ?_ ?_⟩ <;>
    · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]; ring
  · intro y hy; rw [openSegment_eq_image_lineMap] at hq hy ⊢
    rcases hq with ⟨α, ⟨hα0, hα1⟩, rfl⟩; rcases hy with ⟨β, ⟨hβ0, hβ1⟩, rfl⟩
    refine ⟨α + β * (1 - α), ⟨by nlinarith only [hα0, hα1, hβ0, hβ1],
      by nlinarith only [hα0, hα1, hβ0, hβ1]⟩, eq_of_coord_eq ?_ ?_⟩ <;>
    · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]; ring

/-- Helper: if an edge `s(u, w)` has no other edge from `u` inside the wedge `(u v, u w)` and
`Δ(u, v, w)` contains no vertices of `V` other than `{u, v, w}`, then no edge of `E` intersects
`interior Δ(u, v, w)`. -/
private theorem no_edge_interior_of_no_vert
    {V : Finset (EuclideanSpace ℝ (Fin 2))}
    {E : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))}
    (hcf : IsCrossingFreeGraph V E)
    {u v w : EuclideanSpace ℝ (Fin 2)}
    (huv : s(u, v) ∈ E) (huw : s(u, w) ∈ E) (hw_pos : 0 < orient2D u v w)
    (hno_edge_in_wedge : ∀ w', s(u, w') ∈ E → 0 < orient2D u v w' → 0 ≤ orient2D u w w')
    (hnoV : ∀ z ∈ V, z ∈ convexHull ℝ ({u, v, w} : Set (EuclideanSpace ℝ (Fin 2))) →
      z = u ∨ z = v ∨ z = w) :
    ∀ c d, s(c, d) ∈ E →
      Disjoint (openSegment ℝ c d)
        (interior (convexHull ℝ ({u, v, w} : Set (EuclideanSpace ℝ (Fin 2))))) := by
  have hcf' := isCrossingFreeGraph_iff.mp hcf
  have huV : u ∈ V := (mem_allPairs_iff.mp (hcf'.1 huv)).1
  intro c d hcd
  rw [Set.disjoint_left]
  intro q hq_cd hq_int
  have hq_bw := (mem_interior_convexHull_triple_iff hw_pos.ne').mp hq_int
  have hcd_mem := mem_allPairs_iff.mp (hcf'.1 hcd)
  have hcV : c ∈ V := hcd_mem.1; have hdV : d ∈ V := hcd_mem.2.1; have hcd_ne : c ≠ d := hcd_mem.2.2
  have hbw_or := orient2D_of_baryWeight_pos hw_pos
  by_cases huc : u = c
  · subst huc
    rw [openSegment_eq_image_lineMap] at hq_cd; rcases hq_cd with ⟨t, ⟨ht0, _⟩, rfl⟩
    have hq_w := hq_bw.2.2
    rw [baryWeight_lineMap, baryWeight_second, mul_zero, zero_add] at hq_w
    have h1 : 0 < orient2D u v d := hbw_or.1 d (by nlinarith only [ht0, hq_w])
    have hq_v := hq_bw.2.1
    rw [baryWeight_lineMap, baryWeight_third, mul_zero, zero_add] at hq_v
    have h2 : orient2D u w d < 0 := hbw_or.2 d (by nlinarith only [ht0, hq_v])
    linarith [hno_edge_in_wedge d hcd h1]
  · by_cases hud : u = d
    · subst hud
      have hcd' : s(u, c) ∈ E := by rwa [Sym2.eq_swap]
      rw [openSegment_symm, openSegment_eq_image_lineMap] at hq_cd
      rcases hq_cd with ⟨t, ⟨ht0, _⟩, rfl⟩
      have hq_w := hq_bw.2.2
      rw [baryWeight_lineMap, baryWeight_second, mul_zero, zero_add] at hq_w
      have h1 : 0 < orient2D u v c := hbw_or.1 c (by nlinarith only [ht0, hq_w])
      have hq_v := hq_bw.2.1
      rw [baryWeight_lineMap, baryWeight_third, mul_zero, zero_add] at hq_v
      have h2 : orient2D u w c < 0 := hbw_or.2 c (by nlinarith only [ht0, hq_v])
      linarith [hno_edge_in_wedge c hcd' h1]
    · have hex_p : ∃ p ∈ ({c, d} : Set _), 0 < baryWeight u v w p := by
        have hq' := hq_cd; rw [openSegment_eq_image_lineMap] at hq'
        rcases hq' with ⟨t, ⟨ht0, ht1⟩, rfl⟩
        have hqu := hq_bw.1; rw [baryWeight_lineMap] at hqu
        rcases le_total (baryWeight u v w c) (baryWeight u v w d) with hle | hle
        · exact ⟨d, Or.inr rfl, by nlinarith only [ht0, ht1, hqu, hle]⟩
        · exact ⟨c, Or.inl rfl, by nlinarith only [ht0, ht1, hqu, hle]⟩
      obtain ⟨p, hp_cd, hp_u_pos⟩ := hex_p
      have hp_not_tri : p ∉ convexHull ℝ ({u, v, w} : Set (EuclideanSpace ℝ (Fin 2))) := by
        intro hp_tri
        have hpV : p ∈ V := by rcases hp_cd with rfl | rfl <;> assumption
        rcases hnoV p hpV hp_tri with hpu | hpv | hpw
        · rcases hp_cd with hpc | hpd
          · exact huc (hpu.symm.trans hpc)
          · exact hud (hpu.symm.trans hpd)
        · rw [hpv, baryWeight_second] at hp_u_pos; exact lt_irrefl 0 hp_u_pos
        · rw [hpw, baryWeight_third] at hp_u_pos; exact lt_irrefl 0 hp_u_pos
      obtain ⟨r, hr_open, _, hr_side⟩ := exists_exit_on_incident_sides hw_pos.ne'
        hq_bw.1 hq_bw.2.1.le hq_bw.2.2.le hp_u_pos.le (Or.inl hq_bw.2.1) (Or.inl hq_bw.2.2)
        hp_not_tri
      have hr_open_cd : r ∈ openSegment ℝ c d :=
        openSegment_sub_of_mem_openSegment hq_cd hp_cd hr_open
      rcases hr_side with rfl | hruv | hruw
      · exact Set.disjoint_left.mp (hcf'.2.1 c d hcd) hr_open_cd (Finset.mem_coe.mpr huV)
      · have hne : s(c, d) ≠ s(u, v) := fun h ↦ by
          have := h ▸ Sym2.mem_mk_left u v
          rcases Sym2.mem_iff.mp this with rfl | rfl <;> contradiction
        exact not_mem_openSegment_inter_of_segmentsNoncrossing hcd_ne
          (hcf'.2.2 c d u v hcd huv hne) hr_open_cd hruv
      · have hne : s(c, d) ≠ s(u, w) := fun h ↦ by
          have := h ▸ Sym2.mem_mk_left u w
          rcases Sym2.mem_iff.mp this with rfl | rfl <;> contradiction
        exact not_mem_openSegment_inter_of_segmentsNoncrossing hcd_ne
          (hcf'.2.2 c d u w hcd huw hne) hr_open_cd hruw

/-- Helper: given `hno_edge_in_wedge` in a maximal crossing-free graph, the triangle `Δ(u, v, w)`
contains no vertex of `V` other than `{u, v, w}`. -/
private theorem no_vert_in_wedge_triangle
    {A B C : EuclideanSpace ℝ (Fin 2)}
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {E : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))}
    (hmax : IsMaxCF A B C P E)
    {u v w : EuclideanSpace ℝ (Fin 2)}
    (huv : s(u, v) ∈ E) (huw : s(u, w) ∈ E) (hw_pos : 0 < orient2D u v w)
    (hno_edge_in_wedge : ∀ w', s(u, w') ∈ E → 0 < orient2D u v w' → 0 ≤ orient2D u w w') :
    ∀ z ∈ enclosedVerts A B C P,
      z ∈ convexHull ℝ ({u, v, w} : Set (EuclideanSpace ℝ (Fin 2))) →
      z = u ∨ z = v ∨ z = w := by
  classical
  let V := enclosedVerts A B C P
  have hmax' := isMaxCF_iff.mp hmax
  have hcf := isCrossingFreeGraph_iff.mp hmax'.1
  have huV : u ∈ V := (mem_allPairs_iff.mp (hcf.1 huv)).1
  have hbw_or := orient2D_of_baryWeight_pos hw_pos
  by_contra hall; push Not at hall
  let InTri := V.filter (fun z ↦
    z ∈ convexHull ℝ ({u, v, w} : Set (EuclideanSpace ℝ (Fin 2))) ∧ z ≠ u ∧ z ≠ v ∧ z ≠ w)
  have hIn_ne : InTri.Nonempty := by
    obtain ⟨z, hzV, hztri, h1, h2, h3⟩ := hall
    exact ⟨z, Finset.mem_filter.mpr ⟨hzV, hztri, h1, h2, h3⟩⟩
  obtain ⟨zstar, hzstar_m, hzstar_max⟩ := InTri.exists_max_image (baryWeight u v w) hIn_ne
  rcases Finset.mem_filter.mp hzstar_m with ⟨hzstarV, hzstar_tri, hz_u, hz_v, hz_w⟩
  have hz_bw := (mem_convexHull_triple_iff hw_pos.ne').mp hzstar_tri
  have hz_v_pos : 0 < baryWeight v w u zstar := by
    refine lt_of_le_of_ne hz_bw.2.1 fun h0 ↦ ?_
    have hrec := baryWeight_reconstruct hw_pos.ne' zstar
    have hsum := baryWeight_sum hw_pos.ne' zstar
    rw [← h0, zero_smul, add_zero] at hrec; rw [← h0, add_zero] at hsum
    have hseg : zstar ∈ segment ℝ u w :=
      ⟨baryWeight u v w zstar, baryWeight w u v zstar, hz_bw.1, hz_bw.2.2, hsum, hrec⟩
    rcases mem_segment_iff_open_or_end.mp hseg with hopen | rfl | rfl
    · exact Set.disjoint_left.mp (hcf.2.1 u w huw) hopen (Finset.mem_coe.mpr hzstarV)
    · exact hz_u rfl
    · exact hz_w rfl
  have hz_w_pos : 0 < baryWeight w u v zstar := by
    refine lt_of_le_of_ne hz_bw.2.2 fun h0 ↦ ?_
    have hrec := baryWeight_reconstruct hw_pos.ne' zstar
    have hsum := baryWeight_sum hw_pos.ne' zstar
    rw [← h0, zero_smul, add_zero] at hrec; rw [← h0, add_zero] at hsum
    have hseg : zstar ∈ segment ℝ u v :=
      ⟨baryWeight u v w zstar, baryWeight v w u zstar, hz_bw.1, hz_bw.2.1, hsum, hrec⟩
    rcases mem_segment_iff_open_or_end.mp hseg with hopen | rfl | rfl
    · exact Set.disjoint_left.mp (hcf.2.1 u v huv) hopen (Finset.mem_coe.mpr hzstarV)
    · exact hz_u rfl
    · exact hz_v rfl
  have hz_u_lt1 : baryWeight u v w zstar < 1 := by linarith [baryWeight_sum hw_pos.ne' zstar]
  have hdisj_uz : Disjoint (openSegment ℝ u zstar) (V : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [Set.disjoint_left]; intro q hq hqV
    rw [openSegment_eq_image_lineMap] at hq; rcases hq with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hqu : baryWeight u v w zstar < baryWeight u v w (AffineMap.lineMap u zstar t) := by
      rw [baryWeight_lineMap, baryWeight_self hw_pos.ne']; nlinarith only [ht0, ht1, hz_u_lt1]
    have hqv : 0 < baryWeight v w u (AffineMap.lineMap u zstar t) := by
      rw [baryWeight_lineMap, baryWeight_third]; nlinarith only [ht0, hz_v_pos]
    have hqw : 0 < baryWeight w u v (AffineMap.lineMap u zstar t) := by
      rw [baryWeight_lineMap, baryWeight_second]; nlinarith only [ht0, hz_w_pos]
    have hq_tri : AffineMap.lineMap u zstar t ∈ convexHull ℝ ({u, v, w} : Set _) :=
      (mem_convexHull_triple_iff hw_pos.ne').mpr ⟨by linarith [hz_bw.1], hqv.le, hqw.le⟩
    have hq_u : AffineMap.lineMap u zstar t ≠ u := fun h ↦ by
      rw [h, baryWeight_third] at hqv; exact lt_irrefl 0 hqv
    have hq_v : AffineMap.lineMap u zstar t ≠ v := fun h ↦ by
      rw [h, baryWeight_third] at hqw; exact lt_irrefl 0 hqw
    have hq_w : AffineMap.lineMap u zstar t ≠ w := fun h ↦ by
      rw [h, baryWeight_second] at hqv; exact lt_irrefl 0 hqv
    linarith [hzstar_max _
      (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hqV, hq_tri, hq_u, hq_v, hq_w⟩)]
  have hnc_uz : ∀ c d, s(c, d) ∈ E → s(u, zstar) ≠ s(c, d) → SegmentsNoncrossing u zstar c d := by
    intro c d hcd hne
    have hcd_mem := mem_allPairs_iff.mp (hcf.1 hcd)
    have hcV : c ∈ V := hcd_mem.1; have hdV : d ∈ V := hcd_mem.2.1
    have hcd_ne : c ≠ d := hcd_mem.2.2
    rw [segmentsNoncrossing_iff]; intro q ⟨hq1, hq2⟩
    rcases mem_segment_iff_open_or_end.mp hq1 with hopen | rfl | rfl
    · exfalso
      have hopen_copy := hopen
      rw [openSegment_eq_image_lineMap] at hopen_copy
      rcases hopen_copy with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have hqu : baryWeight u v w zstar < baryWeight u v w (AffineMap.lineMap u zstar t) := by
        rw [baryWeight_lineMap, baryWeight_self hw_pos.ne']; nlinarith only [ht0, ht1, hz_u_lt1]
      have hqu_pos : 0 < baryWeight u v w (AffineMap.lineMap u zstar t) := by linarith [hz_bw.1]
      have hqv : 0 < baryWeight v w u (AffineMap.lineMap u zstar t) := by
        rw [baryWeight_lineMap, baryWeight_third]; nlinarith only [ht0, hz_v_pos]
      have hqw : 0 < baryWeight w u v (AffineMap.lineMap u zstar t) := by
        rw [baryWeight_lineMap, baryWeight_second]; nlinarith only [ht0, hz_w_pos]
      rcases mem_segment_iff_open_or_end.mp hq2 with hopen2 | hqc | hqd
      · by_cases huc : u = c
        · subst huc
          rw [openSegment_eq_image_lineMap] at hopen2; rcases hopen2 with ⟨s, ⟨hs0, _⟩, hseq⟩
          rw [← hseq, baryWeight_lineMap, baryWeight_second, mul_zero, zero_add] at hqw
          have h1 : 0 < orient2D u v d := hbw_or.1 d (by nlinarith only [hs0, hqw])
          rw [← hseq, baryWeight_lineMap, baryWeight_third, mul_zero, zero_add] at hqv
          have h2 : orient2D u w d < 0 := hbw_or.2 d (by nlinarith only [hs0, hqv])
          linarith [hno_edge_in_wedge d hcd h1]
        · by_cases hud : u = d
          · subst hud
            have hcd' : s(u, c) ∈ E := by rwa [Sym2.eq_swap]
            rw [openSegment_symm, openSegment_eq_image_lineMap] at hopen2
            rcases hopen2 with ⟨s, ⟨hs0, _⟩, hseq⟩
            rw [← hseq, baryWeight_lineMap, baryWeight_second, mul_zero, zero_add] at hqw
            have h1 : 0 < orient2D u v c := hbw_or.1 c (by nlinarith only [hs0, hqw])
            rw [← hseq, baryWeight_lineMap, baryWeight_third, mul_zero, zero_add] at hqv
            have h2 : orient2D u w c < 0 := hbw_or.2 c (by nlinarith only [hs0, hqv])
            linarith [hno_edge_in_wedge c hcd' h1]
          · have hex_p : ∃ p ∈ ({c, d} : Set _),
                baryWeight u v w (AffineMap.lineMap u zstar t) ≤ baryWeight u v w p := by
              have ho2 := hopen2; rw [openSegment_eq_image_lineMap] at ho2
              rcases ho2 with ⟨s, ⟨hs0, hs1⟩, hseq⟩
              have hbw_lin : (1 - s) * baryWeight u v w c + s * baryWeight u v w d =
                  baryWeight u v w (AffineMap.lineMap u zstar t) := by
                rw [← hseq, baryWeight_lineMap]
              rcases le_total (baryWeight u v w c) (baryWeight u v w d) with hle | hle
              · exact ⟨d, Or.inr rfl, by nlinarith only [hs0, hs1, hbw_lin, hle]⟩
              · exact ⟨c, Or.inl rfl, by nlinarith only [hs0, hs1, hbw_lin, hle]⟩
            obtain ⟨p, hp_cd, hp_ge⟩ := hex_p
            have hp_not_tri : p ∉ convexHull ℝ ({u, v, w} : Set _) := by
              intro hp_tri
              have hpV : p ∈ V := by rcases hp_cd with rfl | rfl <;> assumption
              have hpu : p ≠ u := by
                rcases hp_cd with rfl | rfl <;> [exact Ne.symm huc; exact Ne.symm hud]
              have hpv : p ≠ v := fun h ↦ by rw [h, baryWeight_second] at hp_ge; linarith
              have hpw : p ≠ w := fun h ↦ by rw [h, baryWeight_third] at hp_ge; linarith
              linarith [hzstar_max p (Finset.mem_filter.mpr ⟨hpV, hp_tri, hpu, hpv, hpw⟩)]
            obtain ⟨r, hr_open, _, hr_side⟩ := exists_exit_on_incident_sides hw_pos.ne'
              hqu_pos hqv.le hqw.le (by linarith) (Or.inl hqv) (Or.inl hqw) hp_not_tri
            have hr_open_cd : r ∈ openSegment ℝ c d :=
              openSegment_sub_of_mem_openSegment hopen2 hp_cd hr_open
            rcases hr_side with rfl | hruv | hruw
            · exact Set.disjoint_left.mp (hcf.2.1 c d hcd) hr_open_cd (Finset.mem_coe.mpr huV)
            · have hne' : s(c, d) ≠ s(u, v) := fun h ↦ by
                have := h ▸ Sym2.mem_mk_left u v
                rcases Sym2.mem_iff.mp this with rfl | rfl <;> contradiction
              exact not_mem_openSegment_inter_of_segmentsNoncrossing hcd_ne
                (hcf.2.2 c d u v hcd huv hne') hr_open_cd hruv
            · have hne' : s(c, d) ≠ s(u, w) := fun h ↦ by
                have := h ▸ Sym2.mem_mk_left u w
                rcases Sym2.mem_iff.mp this with rfl | rfl <;> contradiction
              exact not_mem_openSegment_inter_of_segmentsNoncrossing hcd_ne
                (hcf.2.2 c d u w hcd huw hne') hr_open_cd hruw
      · exact Set.disjoint_left.mp hdisj_uz hopen (hqc ▸ Finset.mem_coe.mpr hcV)
      · exact Set.disjoint_left.mp hdisj_uz hopen (hqd ▸ Finset.mem_coe.mpr hdV)
    · refine ⟨Or.inl rfl, ?_⟩
      rcases mem_segment_iff_open_or_end.mp hq2 with hopen | rfl | rfl
      · exact False.elim (Set.disjoint_left.mp (hcf.2.1 c d hcd) hopen (Finset.mem_coe.mpr huV))
      · exact Or.inl rfl
      · exact Or.inr rfl
    · refine ⟨Or.inr rfl, ?_⟩
      rcases mem_segment_iff_open_or_end.mp hq2 with hopen | rfl | rfl
      · exact False.elim
          (Set.disjoint_left.mp (hcf.2.1 c d hcd) hopen (Finset.mem_coe.mpr hzstarV))
      · exact Or.inl rfl
      · exact Or.inr rfl
  have huz_E : s(u, zstar) ∈ E := hmax'.2.2.2.2 u zstar huV hzstarV hz_u.symm hdisj_uz hnc_uz
  have h1 : 0 < orient2D u v zstar := hbw_or.1 zstar hz_w_pos
  have h2 : orient2D u w zstar < 0 := hbw_or.2 zstar hz_v_pos
  linarith [hno_edge_in_wedge zstar huz_E h1]

/-- Helper: if `Δ(u, v, w)` has no vertices of `V \ {u, v, w}` and no edge of `E` enters its
interior, then `s(v, w) ∈ E` by maximality. -/
private theorem edge_vw_mem_of_empty_wedge
    {A B C : EuclideanSpace ℝ (Fin 2)}
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {E : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))}
    (hmax : IsMaxCF A B C P E)
    {u v w : EuclideanSpace ℝ (Fin 2)}
    (hvV : v ∈ enclosedVerts A B C P) (hwV : w ∈ enclosedVerts A B C P)
    (hw_pos : 0 < orient2D u v w)
    (hno_vert : ∀ z ∈ enclosedVerts A B C P,
      z ∈ convexHull ℝ ({u, v, w} : Set (EuclideanSpace ℝ (Fin 2))) →
      z = u ∨ z = v ∨ z = w)
    (hno_edge : ∀ c d, s(c, d) ∈ E →
      Disjoint (openSegment ℝ c d)
        (interior (convexHull ℝ ({u, v, w} : Set (EuclideanSpace ℝ (Fin 2)))))) :
    s(v, w) ∈ E := by
  let V := enclosedVerts A B C P
  have hmax' := isMaxCF_iff.mp hmax
  have hcf := isCrossingFreeGraph_iff.mp hmax'.1
  obtain ⟨hvwu, hwuv⟩ := orient2D_pos_cyclic hw_pos
  have hvw_ne : v ≠ w := fun h ↦ by rw [h, orient2D_self_right] at hw_pos; exact lt_irrefl 0 hw_pos
  have hvw_disj : Disjoint (openSegment ℝ v w) (V : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [Set.disjoint_left]; intro q hq hqV
    have hq_tri : q ∈ convexHull ℝ ({u, v, w} : Set _) :=
      (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)) (openSegment_subset_segment _ _ _ hq)
    rcases hno_vert q (Finset.mem_coe.mp hqV) hq_tri with hqu | hqv | hqw
    · have : baryWeight u v w u = 0 := by
        rw [hqu, openSegment_eq_image_lineMap] at hq; rcases hq with ⟨t, _, hteq⟩
        rw [← hteq, baryWeight_lineMap, baryWeight_second, baryWeight_third]; ring
      rw [baryWeight_self hw_pos.ne'] at this; norm_num at this
    · exact left_notMem_openSegment_of_ne hvw_ne (hqv ▸ hq)
    · exact right_notMem_openSegment_of_ne hvw_ne (hqw ▸ hq)
  have hvw_nc : ∀ c d, s(c, d) ∈ E → s(v, w) ≠ s(c, d) → SegmentsNoncrossing v w c d := by
    intro c d hcd hne
    have hcd_mem := mem_allPairs_iff.mp (hcf.1 hcd)
    have hcV : c ∈ V := hcd_mem.1; have hdV : d ∈ V := hcd_mem.2.1
    rw [segmentsNoncrossing_iff]; intro q ⟨hq1, hq2⟩
    rcases mem_segment_iff_open_or_end.mp hq1 with hopen | rfl | rfl
    · exfalso
      rcases mem_segment_iff_open_or_end.mp hq2 with hopen2 | rfl | rfl
      · have hnot_col : baryWeight u v w c ≠ 0 ∨ baryWeight u v w d ≠ 0 := by
          by_contra h0; push Not at h0
          have hrec_vw : ∀ p, baryWeight u v w p = 0 →
              p = AffineMap.lineMap v w (baryWeight w u v p) := by
            intro p hp0
            have hrec := baryWeight_reconstruct hw_pos.ne' p
            have hsum := baryWeight_sum hw_pos.ne' p
            rw [hp0, zero_smul, zero_add] at hrec; rw [hp0, zero_add] at hsum
            rw [AffineMap.lineMap_apply_module,
              show 1 - baryWeight w u v p = baryWeight v w u p by linarith, hrec]
          have ho1 := hopen; have ho2 := hopen2
          rw [openSegment_eq_image_lineMap] at ho1 ho2
          rcases ho1 with ⟨α, ⟨hα0, hα1⟩, hαeq⟩
          rcases ho2 with ⟨β, ⟨hβ0, hβ1⟩, hβeq⟩
          have hq_w : baryWeight w u v q = α := by
            rw [← hαeq, baryWeight_lineMap, baryWeight_third, baryWeight_self hwuv.ne']; ring
          have hc_out : baryWeight w u v c ≤ 0 ∨ 1 ≤ baryWeight w u v c := by
            by_contra hc_in; push Not at hc_in
            have hc_open : c ∈ openSegment ℝ v w := by
              rw [hrec_vw c h0.1, openSegment_eq_image_lineMap]
              exact ⟨_, ⟨hc_in.1, hc_in.2⟩, rfl⟩
            exact Set.disjoint_left.mp hvw_disj hc_open (Finset.mem_coe.mpr hcV)
          have hd_out : baryWeight w u v d ≤ 0 ∨ 1 ≤ baryWeight w u v d := by
            by_contra hd_in; push Not at hd_in
            have hd_open : d ∈ openSegment ℝ v w := by
              rw [hrec_vw d h0.2, openSegment_eq_image_lineMap]
              exact ⟨_, ⟨hd_in.1, hd_in.2⟩, rfl⟩
            exact Set.disjoint_left.mp hvw_disj hd_open (Finset.mem_coe.mpr hdV)
          have hlin_w : (1 - β) * baryWeight w u v c + β * baryWeight w u v d = α := by
            rw [← hq_w, ← hβeq, baryWeight_lineMap]
          rcases hc_out with hc0' | hc1' <;> rcases hd_out with hd0' | hd1'
          · nlinarith only [hα0, hβ0, hβ1, hc0', hd0', hlin_w]
          · by_cases hboth : baryWeight w u v c = 0 ∧ baryWeight w u v d = 1
            · apply hne; rw [hrec_vw c h0.1, hrec_vw d h0.2, hboth.1, hboth.2,
                AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]
            · rcases lt_or_eq_of_le hc0' with hc_lt | hc_eq
              · let t₀ := -baryWeight w u v c / (baryWeight w u v d - baryWeight w u v c)
                have hv_open : v ∈ openSegment ℝ c d := by
                  rw [openSegment_eq_image_lineMap]
                  refine ⟨t₀, ⟨div_pos (by linarith) (by linarith),
                    (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
                  rw [hrec_vw c h0.1, hrec_vw d h0.2]; apply eq_of_coord_eq <;>
                  · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
                      smul_eq_mul]; dsimp only [t₀]
                    field_simp [show baryWeight w u v d - baryWeight w u v c ≠ 0 by linarith]; ring
                exact Set.disjoint_left.mp (hcf.2.1 c d hcd) hv_open (Finset.mem_coe.mpr hvV)
              · have hd_gt : 1 < baryWeight w u v d :=
                  lt_of_le_of_ne hd1' fun h ↦ hboth ⟨hc_eq, h.symm⟩
                let t₀ := (1 - baryWeight w u v c) / (baryWeight w u v d - baryWeight w u v c)
                have hw_open : w ∈ openSegment ℝ c d := by
                  rw [openSegment_eq_image_lineMap]
                  refine ⟨t₀, ⟨div_pos (by linarith) (by linarith),
                    (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
                  rw [hrec_vw c h0.1, hrec_vw d h0.2]; apply eq_of_coord_eq <;>
                  · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
                      smul_eq_mul]; dsimp only [t₀]
                    field_simp [show baryWeight w u v d - baryWeight w u v c ≠ 0 by linarith]; ring
                exact Set.disjoint_left.mp (hcf.2.1 c d hcd) hw_open (Finset.mem_coe.mpr hwV)
          · by_cases hboth : baryWeight w u v d = 0 ∧ baryWeight w u v c = 1
            · apply hne; rw [hrec_vw c h0.1, hrec_vw d h0.2, hboth.1, hboth.2,
                AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, Sym2.eq_swap]
            · rcases lt_or_eq_of_le hd0' with hd_lt | hd_eq
              · let t₀ := baryWeight w u v c / (baryWeight w u v c - baryWeight w u v d)
                have hv_open : v ∈ openSegment ℝ c d := by
                  rw [openSegment_eq_image_lineMap]
                  refine ⟨t₀, ⟨div_pos (by linarith) (by linarith),
                    (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
                  rw [hrec_vw c h0.1, hrec_vw d h0.2]; apply eq_of_coord_eq <;>
                  · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
                      smul_eq_mul]; dsimp only [t₀]
                    field_simp [show baryWeight w u v c - baryWeight w u v d ≠ 0 by linarith]; ring
                exact Set.disjoint_left.mp (hcf.2.1 c d hcd) hv_open (Finset.mem_coe.mpr hvV)
              · have hc_gt : 1 < baryWeight w u v c :=
                  lt_of_le_of_ne hc1' fun h ↦ hboth ⟨hd_eq, h.symm⟩
                let t₀ := (baryWeight w u v c - 1) / (baryWeight w u v c - baryWeight w u v d)
                have hw_open : w ∈ openSegment ℝ c d := by
                  rw [openSegment_eq_image_lineMap]
                  refine ⟨t₀, ⟨div_pos (by linarith) (by linarith),
                    (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
                  rw [hrec_vw c h0.1, hrec_vw d h0.2]; apply eq_of_coord_eq <;>
                  · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
                      smul_eq_mul]; dsimp only [t₀]
                    field_simp [show baryWeight w u v c - baryWeight w u v d ≠ 0 by linarith]; ring
                exact Set.disjoint_left.mp (hcf.2.1 c d hcd) hw_open (Finset.mem_coe.mpr hwV)
          · nlinarith only [hα1, hβ0, hβ1, hc1', hd1', hlin_w]
        have hq_u0 : baryWeight u v w q = 0 := by
          rw [openSegment_eq_image_lineMap] at hopen; rcases hopen with ⟨α, _, rfl⟩
          rw [baryWeight_lineMap, baryWeight_second, baryWeight_third]; ring
        have hq_v_pos : 0 < baryWeight v w u q := by
          rw [openSegment_eq_image_lineMap] at hopen; rcases hopen with ⟨α, ⟨_, hα1⟩, rfl⟩
          rw [baryWeight_lineMap, baryWeight_self hvwu.ne', baryWeight_second]; linarith
        have hq_w_pos : 0 < baryWeight w u v q := by
          rw [openSegment_eq_image_lineMap] at hopen; rcases hopen with ⟨α, ⟨hα0, _⟩, rfl⟩
          rw [baryWeight_lineMap, baryWeight_third, baryWeight_self hwuv.ne']; linarith
        have hex_pos : ∃ p ∈ ({c, d} : Set _), 0 < baryWeight u v w p := by
          have ho2 := hopen2; rw [openSegment_eq_image_lineMap] at ho2
          rcases ho2 with ⟨β, ⟨hβ0, hβ1⟩, hβeq⟩
          have hlin0 : (1 - β) * baryWeight u v w c + β * baryWeight u v w d = 0 := by
            rw [← baryWeight_lineMap, hβeq, hq_u0]
          rcases hnot_col with hc | hd
          · rcases lt_or_gt_of_ne hc with hc_lt | hc_gt
            · exact ⟨d, Or.inr rfl, by nlinarith only [hβ0, hβ1, hc_lt, hlin0]⟩
            · exact ⟨c, Or.inl rfl, hc_gt⟩
          · rcases lt_or_gt_of_ne hd with hd_lt | hd_gt
            · exact ⟨c, Or.inl rfl, by nlinarith only [hβ0, hβ1, hd_lt, hlin0]⟩
            · exact ⟨d, Or.inr rfl, hd_gt⟩
        obtain ⟨p, hp_cd, hp_pos⟩ := hex_pos
        let dv := 2 * (|baryWeight v w u p - baryWeight v w u q| + 1)
        let dw := 2 * (|baryWeight w u v p - baryWeight w u v q| + 1)
        let δ : ℝ := min (1 / 2) (min (baryWeight v w u q / dv) (baryWeight w u v q / dw))
        have hdv_pos : 0 < dv := by positivity
        have hdw_pos : 0 < dw := by positivity
        have hδ0 : 0 < δ := lt_min (by norm_num)
          (lt_min (div_pos hq_v_pos hdv_pos) (div_pos hq_w_pos hdw_pos))
        have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        let y := AffineMap.lineMap q p δ
        have hy_int : y ∈ interior (convexHull ℝ ({u, v, w} : Set _)) := by
          rw [mem_interior_convexHull_triple_iff hw_pos.ne']
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [y]; rw [baryWeight_lineMap, hq_u0]; nlinarith only [hδ0, hp_pos]
          · dsimp only [y]; rw [baryWeight_lineMap]
            have hle : δ ≤ baryWeight v w u q / dv := (min_le_right _ _).trans (min_le_left _ _)
            have hmul := (le_div_iff₀ hdv_pos).mp hle
            have habs := neg_abs_le (baryWeight v w u p - baryWeight v w u q)
            dsimp only [dv] at hmul; nlinarith only [hδ0, hq_v_pos, hmul, habs]
          · dsimp only [y]; rw [baryWeight_lineMap]
            have hle : δ ≤ baryWeight w u v q / dw := (min_le_right _ _).trans (min_le_right _ _)
            have hmul := (le_div_iff₀ hdw_pos).mp hle
            have habs := neg_abs_le (baryWeight w u v p - baryWeight w u v q)
            dsimp only [dw] at hmul; nlinarith only [hδ0, hq_w_pos, hmul, habs]
        have hy_cd : y ∈ openSegment ℝ c d :=
          openSegment_sub_of_mem_openSegment hopen2 hp_cd
            (by rw [openSegment_eq_image_lineMap]; exact ⟨δ, ⟨hδ0, hδ1⟩, rfl⟩)
        exact Set.disjoint_left.mp (hno_edge c d hcd) hy_cd hy_int
      · exact Set.disjoint_left.mp hvw_disj hopen (Finset.mem_coe.mpr hcV)
      · exact Set.disjoint_left.mp hvw_disj hopen (Finset.mem_coe.mpr hdV)
    · refine ⟨Or.inl rfl, ?_⟩
      rcases mem_segment_iff_open_or_end.mp hq2 with hopen | rfl | rfl
      · exact False.elim (Set.disjoint_left.mp (hcf.2.1 c d hcd) hopen (Finset.mem_coe.mpr hvV))
      · exact Or.inl rfl
      · exact Or.inr rfl
    · refine ⟨Or.inr rfl, ?_⟩
      rcases mem_segment_iff_open_or_end.mp hq2 with hopen | rfl | rfl
      · exact False.elim (Set.disjoint_left.mp (hcf.2.1 c d hcd) hopen (Finset.mem_coe.mpr hwV))
      · exact Or.inl rfl
      · exact Or.inr rfl
  exact hmax'.2.2.2.2 v w hvV hwV hvw_ne hvw_disj hvw_nc

/-- **Unique Empty Triangle on the Left of Each Edge**: In a maximal crossing-free graph `E` on
`V = P ∪ {A, B, C}`, for every directed edge `(u, v)` with `s(u, v) ∈ E` that has at least one
vertex of `V` strictly to its left, there is a unique `w ∈ V` with `0 < orient2D u v w` such that
`{u, v, w} ∈ emptyTriangles A B C P E`. -/
theorem exists_unique_emptyTriangle_on_left_of_edge {A B C : EuclideanSpace ℝ (Fin 2)}
    {P : Finset (EuclideanSpace ℝ (Fin 2))} {E : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))}
    (hmax : IsMaxCF A B C P E) {u v : EuclideanSpace ℝ (Fin 2)}
    (huv : s(u, v) ∈ E) (hex : ∃ z ∈ enclosedVerts A B C P, 0 < orient2D u v z) :
    ∃! w : EuclideanSpace ℝ (Fin 2),
      w ∈ enclosedVerts A B C P ∧ 0 < orient2D u v w ∧
      ({u, v, w} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ emptyTriangles A B C P E := by
  classical
  let V := enclosedVerts A B C P
  have hmax' := isMaxCF_iff.mp hmax
  have hcf := isCrossingFreeGraph_iff.mp hmax'.1
  have huv_mem := mem_allPairs_iff.mp (hcf.1 huv)
  have huV : u ∈ V := huv_mem.1; have hvV : v ∈ V := huv_mem.2.1; have huv_ne : u ≠ v := huv_mem.2.2
  let N_left : Finset (EuclideanSpace ℝ (Fin 2)) :=
    V.filter (fun w ↦ 0 < orient2D u v w ∧ s(u, w) ∈ E)
  have hN_ne : N_left.Nonempty := by
    obtain ⟨w, hwV, hw_pos, hwu⟩ := exists_edge_into_left_halfplane hmax huv hex
    exact ⟨w, Finset.mem_filter.mpr ⟨hwV, hw_pos, hwu⟩⟩
  let cotScore : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦
    ((w 0 - u 0) * (v 0 - u 0) + (w 1 - u 1) * (v 1 - u 1)) / orient2D u v w
  obtain ⟨w, hw_mem, hw_max⟩ := N_left.exists_max_image cotScore hN_ne
  rcases Finset.mem_filter.mp hw_mem with ⟨hwV, hw_pos, huw⟩
  have hnorm_uv : 0 < (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 := by
    by_contra hle; push Not at hle
    exact huv_ne (eq_of_coord_eq (by nlinarith) (by nlinarith)).symm
  have hno_edge_in_wedge : ∀ w', s(u, w') ∈ E → 0 < orient2D u v w' → 0 ≤ orient2D u w w' := by
    intro w' huw' hw'_pos
    have hw'V : w' ∈ V := (mem_allPairs_iff.mp (hcf.1 huw')).2.1
    have hle := hw_max w' (Finset.mem_filter.mpr ⟨hw'V, hw'_pos, huw'⟩)
    dsimp only [cotScore] at hle; rw [div_le_div_iff₀ hw'_pos hw_pos] at hle
    have hlag : ((w 0 - u 0) * (v 0 - u 0) + (w 1 - u 1) * (v 1 - u 1)) * orient2D u v w' -
        ((w' 0 - u 0) * (v 0 - u 0) + (w' 1 - u 1) * (v 1 - u 1)) * orient2D u v w =
        ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) * orient2D u w w' := by
      simp only [orient2D_eq]; ring
    nlinarith only [hle, hlag, hnorm_uv]
  have hno_vert := no_vert_in_wedge_triangle hmax huv huw hw_pos hno_edge_in_wedge
  have hno_edge := no_edge_interior_of_no_vert hmax'.1 huv huw hw_pos hno_edge_in_wedge hno_vert
  have hvw := edge_vw_mem_of_empty_wedge hmax hvV hwV hw_pos hno_vert hno_edge
  have huw_ne : u ≠ w := (mem_allPairs_iff.mp (hcf.1 huw)).2.2
  have hvw_ne : v ≠ w := fun h ↦ by rw [h, orient2D_self_right] at hw_pos; exact lt_irrefl 0 hw_pos
  have htri_mem : ({u, v, w} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ emptyTriangles A B C P E := by
    rw [mem_emptyTriangles_iff, isEmptyTriangle_iff]
    have hcard : ({u, v, w} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [huv_ne, huw_ne]),
        Finset.card_insert_of_notMem (by simp [hvw_ne]), Finset.card_singleton]
    have hsub : ({u, v, w} : Finset _) ⊆ V := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcoe : (({u, v, w} : Finset _) : Set _) = {u, v, w} := by simp
    refine ⟨hcard, hsub, ?_, ?_, ?_, ?_⟩
    · rw [hcoe, collinear_triple_iff_orient2D_eq_zero]; exact hw_pos.ne'
    · intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact False.elim (hxy rfl)
      · exact huv
      · exact huw
      · rwa [Sym2.eq_swap]
      · exact False.elim (hxy rfl)
      · exact hvw
      · rwa [Sym2.eq_swap]
      · rwa [Sym2.eq_swap]
      · exact False.elim (hxy rfl)
    · intro x hxV hxtri
      rw [hcoe] at hxtri; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hno_vert x hxV hxtri
    · intro c d hcd; rw [hcoe]; exact hno_edge c d hcd
  refine ⟨w, ⟨hwV, hw_pos, htri_mem⟩, ?_⟩
  rintro w' ⟨hw'V, hw'_pos, htri'⟩
  rw [mem_emptyTriangles_iff, isEmptyTriangle_iff] at htri'
  have huw' : s(u, w') ∈ E := htri'.2.2.2.1 u (by simp) w' (by simp) (fun h ↦ by
    rw [h, orient2D_self_outer] at hw'_pos; exact lt_irrefl 0 hw'_pos)
  have hor_ge : 0 ≤ orient2D u w w' := hno_edge_in_wedge w' huw' hw'_pos
  by_contra hne_ww'
  rcases eq_or_lt_of_le hor_ge with h0 | hpos
  · have h0' : orient2D u w w' = 0 := h0.symm
    have hlin : ∃ c : ℝ, w' - u = c • (w - u) := by
      by_cases hdx : w 0 - u 0 ≠ 0
      · refine ⟨(w' 0 - u 0) / (w 0 - u 0), eq_of_coord_eq ?_ ?_⟩
        · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hdx]
        · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          rw [orient2D_eq] at h0'; field_simp [hdx]; linarith
      · push Not at hdx
        have hdy : w 1 - u 1 ≠ 0 := fun hdy ↦
          huw_ne (eq_of_coord_eq (by linarith) (by linarith)).symm
        refine ⟨(w' 1 - u 1) / (w 1 - u 1), eq_of_coord_eq ?_ ?_⟩
        · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          rw [orient2D_eq, hdx, zero_mul, zero_sub, neg_eq_zero] at h0'
          have : w' 0 - u 0 = 0 := (mul_eq_zero.mp h0').resolve_left hdy
          rw [this, hdx, mul_zero]
        · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hdy]
    obtain ⟨c, hc⟩ := hlin
    have hc0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hc
    have hc1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hc
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hc0 hc1
    have hc_pos : 0 < c := by
      have hmul : orient2D u v w' = c * orient2D u v w := by
        rw [orient2D_eq, orient2D_eq, hc0, hc1]; ring
      nlinarith only [hmul, hw_pos, hw'_pos]
    have hc_ne1 : c ≠ 1 := fun h ↦ hne_ww'
      (eq_of_coord_eq (by rw [h] at hc0; linarith) (by rw [h] at hc1; linarith))
    rcases lt_or_gt_of_ne hc_ne1 with hclt | hcgt
    · have hw'_open : w' ∈ openSegment ℝ u w := by
        rw [openSegment_eq_image_lineMap]; refine ⟨c, ⟨hc_pos, hclt⟩, eq_of_coord_eq ?_ ?_⟩ <;>
        · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          linarith
      exact Set.disjoint_left.mp (hcf.2.1 u w huw) hw'_open (Finset.mem_coe.mpr hw'V)
    · have hw_open : w ∈ openSegment ℝ u w' := by
        rw [openSegment_eq_image_lineMap]
        refine ⟨c⁻¹, ⟨inv_pos.mpr hc_pos, inv_lt_one_of_one_lt₀ hcgt⟩, eq_of_coord_eq ?_ ?_⟩ <;>
        · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [hc_pos.ne']; linarith
      exact Set.disjoint_left.mp (hcf.2.1 u w' huw') hw_open (Finset.mem_coe.mpr hwV)
  · obtain ⟨hvw'u, hw'uv⟩ := orient2D_pos_cyclic hw'_pos
    have hbw_w_v : 0 < baryWeight v w' u w := by
      rw [baryWeight_eq, ← orient2D_eq]
      exact div_pos (by rw [orient2D_eq] at hpos ⊢; linarith) hvw'u
    have hbw_w_w' : 0 < baryWeight w' u v w := by
      rw [baryWeight_eq, ← orient2D_eq]; exact div_pos hw_pos hw'uv
    let d₀ := 2 * (|baryWeight u v w' w - 1| + 1)
    have hd₀_pos : 0 < d₀ := by positivity
    let δ : ℝ := min (1 / 2) (1 / d₀)
    have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let y := AffineMap.lineMap u w δ
    have hy_open : y ∈ openSegment ℝ u w := by
      rw [openSegment_eq_image_lineMap]; exact ⟨δ, ⟨hδ0, hδ1⟩, rfl⟩
    have hy_int : y ∈ interior (convexHull ℝ ({u, v, w'} : Set _)) := by
      rw [mem_interior_convexHull_triple_iff hw'_pos.ne']
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [y]; rw [baryWeight_lineMap, baryWeight_self hw'_pos.ne']
        have hle : δ ≤ 1 / d₀ := min_le_right _ _
        have hmul := (le_div_iff₀ hd₀_pos).mp hle
        have habs := neg_abs_le (baryWeight u v w' w - 1)
        dsimp only [d₀] at hmul; nlinarith only [hδ0, hmul, habs]
      · dsimp only [y]; rw [baryWeight_lineMap, baryWeight_third]; nlinarith only [hδ0, hbw_w_v]
      · dsimp only [y]; rw [baryWeight_lineMap, baryWeight_second]; nlinarith only [hδ0, hbw_w_w']
    have hcoe' : (({u, v, w'} : Finset _) : Set _) = {u, v, w'} := by simp
    exact Set.disjoint_left.mp (htri'.2.2.2.2.2 u w huw) hy_open (hcoe'.symm ▸ hy_int)

/-- Distinct empty triangles of a crossing-free graph have disjoint open interiors. -/
theorem emptyTriangles_disjoint_interior {A B C : EuclideanSpace ℝ (Fin 2)}
    {P : Finset (EuclideanSpace ℝ (Fin 2))} {E : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))}
    {t₁ t₂ : Finset (EuclideanSpace ℝ (Fin 2))}
    (ht₁ : t₁ ∈ emptyTriangles A B C P E) (ht₂ : t₂ ∈ emptyTriangles A B C P E) (hne : t₁ ≠ t₂) :
    Disjoint (interior (convexHull ℝ (t₁ : Set (EuclideanSpace ℝ (Fin 2)))))
      (interior (convexHull ℝ (t₂ : Set (EuclideanSpace ℝ (Fin 2))))) := by
  classical
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_emptyTriangles_iff] at ht₁ ht₂
  have hsub : ∀ {s₁ s₂ : Finset (EuclideanSpace ℝ (Fin 2))},
      IsEmptyTriangle (enclosedVerts A B C P) E s₁ →
      IsEmptyTriangle (enclosedVerts A B C P) E s₂ →
      x ∈ interior (convexHull ℝ (s₁ : Set _)) →
      x ∈ interior (convexHull ℝ (s₂ : Set _)) →
      s₁ ⊆ s₂ := by
    intro s₁ s₂ hs₁ hs₂ hx1 hx2
    rw [isEmptyTriangle_iff] at hs₁ hs₂
    obtain ⟨a, b, c, hab, hac, hbc, hs2_eq⟩ := Finset.card_eq_three.mp hs₂.1
    have hcoe2 : (s₂ : Set _) = {a, b, c} := by rw [hs2_eq]; simp
    have habc : orient2D a b c ≠ 0 := by
      have := hs₂.2.2.1; rwa [hcoe2, collinear_triple_iff_orient2D_eq_zero] at this
    have hint_sub : interior (convexHull ℝ (s₁ : Set (EuclideanSpace ℝ (Fin 2)))) ⊆
        convexHull ℝ (s₂ : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro y hy
      by_contra hy_out
      rw [hcoe2] at hy_out hx2
      have hxbw := (mem_interior_convexHull_triple_iff habc).mp hx2
      have hneg : baryWeight a b c y < 0 ∨ baryWeight b c a y < 0 ∨ baryWeight c a b y < 0 := by
        by_contra h; push Not at h
        exact hy_out ((mem_convexHull_triple_iff habc).mpr ⟨h.1, h.2.1, h.2.2⟩)
      let ta := if baryWeight a b c y < 0 then
          baryWeight a b c x / (baryWeight a b c x - baryWeight a b c y) else 1
      let tb := if baryWeight b c a y < 0 then
          baryWeight b c a x / (baryWeight b c a x - baryWeight b c a y) else 1
      let tc := if baryWeight c a b y < 0 then
          baryWeight c a b x / (baryWeight c a b x - baryWeight c a b y) else 1
      have hta0 : 0 < ta := by
        dsimp only [ta]; split_ifs with h
        · exact div_pos hxbw.1 (by linarith)
        · norm_num
      have htb0 : 0 < tb := by
        dsimp only [tb]; split_ifs with h
        · exact div_pos hxbw.2.1 (by linarith)
        · norm_num
      have htc0 : 0 < tc := by
        dsimp only [tc]; split_ifs with h
        · exact div_pos hxbw.2.2 (by linarith)
        · norm_num
      let t := min ta (min tb tc)
      have ht0 : 0 < t := lt_min hta0 (lt_min htb0 htc0)
      have ht1 : t < 1 := by
        rcases hneg with h | h | h
        · refine lt_of_le_of_lt (min_le_left _ _) ?_
          dsimp only [ta]; rw [ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' h))]
          exact (div_lt_one (by linarith)).mpr (by linarith)
        · refine lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) ?_
          dsimp only [tb]; rw [ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' h))]
          exact (div_lt_one (by linarith)).mpr (by linarith)
        · refine lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) ?_
          dsimp only [tc]; rw [ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' h))]
          exact (div_lt_one (by linarith)).mpr (by linarith)
      let r := AffineMap.lineMap x y t
      have hr_int1 : r ∈ interior (convexHull ℝ (s₁ : Set _)) :=
        (convex_convexHull ℝ _).interior.segment_subset hx1 hy
          (by rw [segment_eq_image_lineMap]; exact ⟨t, ⟨ht0.le, ht1.le⟩, rfl⟩)
      have hra : 0 ≤ baryWeight a b c r := by
        dsimp only [r]; rw [baryWeight_lineMap]; by_cases h : baryWeight a b c y < 0
        · have hta_eq : ta = baryWeight a b c x / (baryWeight a b c x - baryWeight a b c y) := by
            dsimp only [ta]; exact ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' h))
          have hle := (min_le_left ta (min tb tc)).trans_eq hta_eq
          have hden : 0 < baryWeight a b c x - baryWeight a b c y := by linarith
          have := (le_div_iff₀ hden).mp hle; linarith
        · push Not at h; nlinarith only [ht0, ht1, hxbw.1, h]
      have hrb : 0 ≤ baryWeight b c a r := by
        dsimp only [r]; rw [baryWeight_lineMap]; by_cases h : baryWeight b c a y < 0
        · have htb_eq : tb = baryWeight b c a x / (baryWeight b c a x - baryWeight b c a y) := by
            dsimp only [tb]; exact ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' h))
          have hle := ((min_le_right ta (min tb tc)).trans (min_le_left tb tc)).trans_eq htb_eq
          have hden : 0 < baryWeight b c a x - baryWeight b c a y := by linarith
          have := (le_div_iff₀ hden).mp hle; linarith
        · push Not at h; nlinarith only [ht0, ht1, hxbw.2.1, h]
      have hrc : 0 ≤ baryWeight c a b r := by
        dsimp only [r]; rw [baryWeight_lineMap]; by_cases h : baryWeight c a b y < 0
        · have htc_eq : tc = baryWeight c a b x / (baryWeight c a b x - baryWeight c a b y) := by
            dsimp only [tc]; exact ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' h))
          have hle := ((min_le_right ta (min tb tc)).trans (min_le_right tb tc)).trans_eq htc_eq
          have hden : 0 < baryWeight c a b x - baryWeight c a b y := by linarith
          have := (le_div_iff₀ hden).mp hle; linarith
        · push Not at h; nlinarith only [ht0, ht1, hxbw.2.2, h]
      have hr_zero : baryWeight a b c r = 0 ∨ baryWeight b c a r = 0 ∨ baryWeight c a b r = 0 := by
        rcases le_total ta (min tb tc) with h1 | h1
        · have hteq : t = ta := min_eq_left h1
          have hneg' : baryWeight a b c y < 0 := by
            by_contra hge; have hlt : ta < 1 := hteq ▸ ht1; dsimp only [ta] at hlt
            rw [ite_eq_right_iff.mpr (fun h' ↦ False.elim (hge h'))] at hlt; linarith
          refine Or.inl ?_; dsimp only [r]; rw [baryWeight_lineMap, hteq]; dsimp only [ta]
          rw [ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' hneg'))]
          field_simp [show baryWeight a b c x - baryWeight a b c y ≠ 0 by linarith]; ring
        · rcases le_total tb tc with h2 | h2
          · have hteq : t = tb := (min_eq_right h1).trans (min_eq_left h2)
            have hneg' : baryWeight b c a y < 0 := by
              by_contra hge; have hlt : tb < 1 := hteq ▸ ht1; dsimp only [tb] at hlt
              rw [ite_eq_right_iff.mpr (fun h' ↦ False.elim (hge h'))] at hlt; linarith
            refine Or.inr (Or.inl ?_)
            dsimp only [r]; rw [baryWeight_lineMap, hteq]; dsimp only [tb]
            rw [ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' hneg'))]
            field_simp [show baryWeight b c a x - baryWeight b c a y ≠ 0 by linarith]; ring
          · have hteq : t = tc := (min_eq_right h1).trans (min_eq_right h2)
            have hneg' : baryWeight c a b y < 0 := by
              by_contra hge; have hlt : tc < 1 := hteq ▸ ht1; dsimp only [tc] at hlt
              rw [ite_eq_right_iff.mpr (fun h' ↦ False.elim (hge h'))] at hlt; linarith
            refine Or.inr (Or.inr ?_)
            dsimp only [r]; rw [baryWeight_lineMap, hteq]; dsimp only [tc]
            rw [ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' hneg'))]
            field_simp [show baryWeight c a b x - baryWeight c a b y ≠ 0 by linarith]; ring
      have hrec := baryWeight_reconstruct habc r
      have hsum := baryWeight_sum habc r
      have hcontra_vert : ∀ u, u ∈ s₁ → u ∈ interior (convexHull ℝ (s₁ : Set _)) → False := by
        intro u hu1 hu_int
        obtain ⟨p, q, w, _, _, _, hs1_eq⟩ := Finset.card_eq_three.mp hs₁.1
        have hcoe1 : (s₁ : Set _) = {p, q, w} := by rw [hs1_eq]; simp
        have hpqw : orient2D p q w ≠ 0 := by
          have := hs₁.2.2.1; rwa [hcoe1, collinear_triple_iff_orient2D_eq_zero] at this
        rw [hcoe1, mem_interior_convexHull_triple_iff hpqw] at hu_int
        rw [hs1_eq] at hu1; simp only [Finset.mem_insert, Finset.mem_singleton] at hu1
        rcases hu1 with rfl | rfl | rfl
        · rw [baryWeight_third] at hu_int; exact lt_irrefl 0 hu_int.2.1
        · rw [baryWeight_second] at hu_int; exact lt_irrefl 0 hu_int.1
        · rw [baryWeight_third] at hu_int; exact lt_irrefl 0 hu_int.1
      have hcontra_seg : ∀ u v, u ∈ s₂ → v ∈ s₂ → u ≠ v → r ∈ segment ℝ u v → False := by
        intro u v hu2 hv2 huv hr_seg
        rcases mem_segment_iff_open_or_end.mp hr_seg with hopen | hru | hrv
        · exact Set.disjoint_left.mp (hs₁.2.2.2.2.2 u v (hs₂.2.2.2.1 u hu2 v hv2 huv))
            hopen hr_int1
        · exact hcontra_vert u (hs₁.2.2.2.2.1 u (hs₂.2.1 hu2) (interior_subset (hru ▸ hr_int1)))
            (hru ▸ hr_int1)
        · exact hcontra_vert v (hs₁.2.2.2.2.1 v (hs₂.2.1 hv2) (interior_subset (hrv ▸ hr_int1)))
            (hrv ▸ hr_int1)
      rcases hr_zero with hra0 | hrb0 | hrc0
      · rw [hra0, zero_smul, zero_add] at hrec; rw [hra0, zero_add] at hsum
        exact hcontra_seg b c (by rw [hs2_eq]; simp) (by rw [hs2_eq]; simp) hbc
          ⟨baryWeight b c a r, baryWeight c a b r, hrb, hrc, hsum, hrec⟩
      · rw [hrb0, zero_smul, add_zero] at hrec; rw [hrb0, add_zero] at hsum
        exact hcontra_seg a c (by rw [hs2_eq]; simp) (by rw [hs2_eq]; simp) hac
          ⟨baryWeight a b c r, baryWeight c a b r, hra, hrc, hsum, hrec⟩
      · rw [hrc0, zero_smul, add_zero] at hrec; rw [hrc0, add_zero] at hsum
        exact hcontra_seg a b (by rw [hs2_eq]; simp) (by rw [hs2_eq]; simp) hab
          ⟨baryWeight a b c r, baryWeight b c a r, hra, hrb, hsum, hrec⟩
    have hcl_sub : convexHull ℝ (s₁ : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        convexHull ℝ (s₂ : Set (EuclideanSpace ℝ (Fin 2))) := by
      have hcl_eq : closure (interior (convexHull ℝ (s₁ : Set (EuclideanSpace ℝ (Fin 2))))) =
          convexHull ℝ (s₁ : Set (EuclideanSpace ℝ (Fin 2))) := by
        obtain ⟨p, q, w, _, _, _, hs1_eq⟩ := Finset.card_eq_three.mp hs₁.1
        have hcoe1 : (s₁ : Set _) = {p, q, w} := by rw [hs1_eq]; simp
        have hpqw : orient2D p q w ≠ 0 := by
          have := hs₁.2.2.1; rwa [hcoe1, collinear_triple_iff_orient2D_eq_zero] at this
        have htri := isSimplePolygonList_triple hpqw
        have hcl := htri.closure_polygonInterior
        rw [polygonFilledHull_triple_eq_convexHull hpqw] at hcl
        have hint_eq : polygonInterior [p, q, w] = interior (convexHull ℝ ({p, q, w} : Set _)) := by
          rw [← htri.interior_polygonFilledHull, polygonFilledHull_triple_eq_convexHull hpqw]
        rw [hcoe1, ← hint_eq]; exact hcl
      rw [← hcl_eq]
      exact closure_minimal hint_sub (isCompact_convexHull_finset s₂).isClosed
    intro v hv1
    exact hs₂.2.2.2.2.1 v (hs₁.2.1 hv1) (hcl_sub (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv1)))
  exact hne (Finset.Subset.antisymm (hsub ht₁ ht₂ hx₁ hx₂) (hsub ht₂ ht₁ hx₂ hx₁))

end Papers.arxiv_2303_00147
