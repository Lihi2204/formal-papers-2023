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

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Geometry.Polygon.Basic

/-!
# Convex Hull Boundary Cycle and Section 4.1 Hull-Edge Observation

Constructs the counterclockwise cyclic ordering `hullBoundaryCycle S` of `hullBoundaryPoints S`
for any non-collinear finite planar point set `S`, proves that it is a surrounding polygon with
filled hull equal to `convexHull ℝ S`, and establishes the Section 4.1 Observation of David
Eppstein's *"Non-crossing Hamiltonian Paths and Cycles in Output-Polynomial Time"*
(`arXiv:2303.00147`, lines 387–393):

* Every hull-boundary point of `S` is a vertex of every surrounding polygon of `S`.
* Every edge of a surrounding polygon connecting two hull-boundary points lies on
  `frontier (convexHull ℝ S)`.

## Main definitions

* `hullBoundaryCycle`: counterclockwise cyclic ordering of `hullBoundaryPoints S`.

## Main results

* `hullBoundaryPoints_subset_of_isSurroundingPolygonSeq`,
  `edge_subset_frontier_of_mem_hullBoundaryPoints` (Observation, Section 4.1).
* `exists_mem_interior_convexHull_of_not_collinear`.
* `hullBoundaryCycle_edge_spec`, `isSimplePolygonSeq_hullBoundaryCycle`,
  `polygonFilledHull_hullBoundaryCycle`.
-/

public section

namespace Papers.arxiv_2303_00147

open Set

/-! ### 1. Section 4.1 Observation for Surrounding Polygons -/

private theorem exists_normal_shift_in_ball {u v x : EuclideanSpace ℝ (Fin 2)} (huv : u ≠ v)
    {r : ℝ} (hr : 0 < r) :
    ∃ p_pos p_neg : EuclideanSpace ℝ (Fin 2),
      p_pos ∈ Metric.ball x r ∧ p_neg ∈ Metric.ball x r ∧
      orient2D u v x < orient2D u v p_pos ∧ orient2D u v p_neg < orient2D u v x := by
  let nvec : EuclideanSpace ℝ (Fin 2) := !₂[-(v 1 - u 1), v 0 - u 0]
  have hsq : 0 < (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 := by
    by_contra hle; push Not at hle
    exact huv (eq_of_coord_eq (by nlinarith) (by nlinarith)).symm
  have hn_pos : 0 < ‖nvec‖ := by
    rw [norm_pos_iff]; intro h0; apply huv
    have c0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h0
    have c1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h0
    simp only [nvec, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply] at c0 c1
    exact eq_of_coord_eq (by linarith) (by linarith)
  let s := r / (2 * ‖nvec‖)
  have hs : 0 < s := by positivity
  refine ⟨x + s • nvec, x - s • nvec, ?_, ?_, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hs.le]
    have heq : s * ‖nvec‖ = r / 2 := by dsimp only [s]; field_simp [hn_pos.ne']
    rw [heq]; linarith
  · rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hs.le]
    have heq : s * ‖nvec‖ = r / 2 := by dsimp only [s]; field_simp [hn_pos.ne']
    rw [heq]; linarith
  · have hstep : orient2D u v (x + s • nvec) =
        orient2D u v x + s * ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) := by
      simp only [orient2D_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, nvec,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [hstep]; linarith [mul_pos hs hsq]
  · have hstep : orient2D u v (x - s • nvec) =
        orient2D u v x - s * ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) := by
      simp only [orient2D_eq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, nvec,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [hstep]; linarith [mul_pos hs hsq]

/-- **Observation (Section 4.1, Part 1)**: Every hull-boundary point of `S` is a vertex of every
surrounding polygon of `S`. -/
theorem hullBoundaryPoints_subset_of_isSurroundingPolygonSeq
    {S : Finset (EuclideanSpace ℝ (Fin 2))} {l : List (EuclideanSpace ℝ (Fin 2))}
    (hl : IsSurroundingPolygonSeq S l) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ hullBoundaryPoints S) : p ∈ l := by
  rcases isSurroundingPolygonSeq_iff.mp hl with ⟨hsimp_seq, hsurr⟩
  rcases isSimplePolygonSeq_iff.mp hsimp_seq with ⟨hlen, _, hmem, _, hopen⟩
  rw [mem_hullBoundaryPoints_iff] at hp
  have hne : l ≠ [] := by intro hnil; simp [hnil] at hlen
  have hsub : polygonFilledHull l ⊆ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) :=
    polygonFilledHull_subset_convexHull hne hmem
  have hnot_int : p ∉ polygonInterior l := by
    intro hint
    have hsub_int : polygonInterior l ⊆
        interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) :=
      interior_maximal ((polygonInterior_subset_polygonFilledHull l).trans hsub)
        hsimp_seq.toSimplePolygonList.isOpen_polygonInterior
    exact hp.2.2 (hsub_int hint)
  have hbd : p ∈ (polyOfList l).boundary ℝ := by
    by_contra hnot
    exact hnot_int (mem_polygonInterior_iff.mpr ⟨hsurr (Finset.mem_coe.mpr hp.1), hnot⟩)
  simp only [Polygon.boundary, Set.mem_iUnion, polyOfList_edgeSet_eq_segment] at hbd
  rcases hbd with ⟨i, hi⟩
  have hnot_open : p ∉ openSegment ℝ (polyOfList l i) (polyOfList l (finRotate l.length i)) :=
    Set.disjoint_right.mp (hopen i) (Finset.mem_coe.mpr hp.1)
  have hpair : p = polyOfList l i ∨ p = polyOfList l (finRotate l.length i) :=
    (mem_segment_iff_open_or_end.mp hi).resolve_left hnot_open
  rcases hpair with rfl | rfl
  · rw [polyOfList_apply]; exact List.getElem_mem i.isLt
  · rw [polyOfList_apply]; exact List.getElem_mem (finRotate l.length i).isLt

/-- **Observation (Section 4.1, Part 2)**: Every edge of a surrounding polygon whose endpoints
both belong to `hullBoundaryPoints S` lies entirely on `frontier (convexHull ℝ S)`. -/
theorem edge_subset_frontier_of_mem_hullBoundaryPoints
    {S : Finset (EuclideanSpace ℝ (Fin 2))} {l : List (EuclideanSpace ℝ (Fin 2))}
    (hl : IsSurroundingPolygonSeq S l) (i : Fin l.length)
    (hu : polyOfList l i ∈ hullBoundaryPoints S)
    (hv : polyOfList l (finRotate l.length i) ∈ hullBoundaryPoints S) :
    segment ℝ (polyOfList l i) (polyOfList l (finRotate l.length i)) ⊆
      frontier (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) := by
  rcases isSurroundingPolygonSeq_iff.mp hl with ⟨hsimp_seq, _⟩
  rcases isSimplePolygonSeq_iff.mp hsimp_seq with ⟨hlen, _, hmem, _, _⟩
  set u := polyOfList l i
  set v := polyOfList l (finRotate l.length i)
  have hu_fr : u ∈ frontier (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (mem_hullBoundaryPoints_iff.mp hu).2
  have hv_fr : v ∈ frontier (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (mem_hullBoundaryPoints_iff.mp hv).2
  have hsegK : segment ℝ u v ⊆ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) :=
    (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr (mem_hullBoundaryPoints_iff.mp hu).1))
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr (mem_hullBoundaryPoints_iff.mp hv).1))
  intro x hx
  refine ⟨subset_closure (hsegK hx), ?_⟩
  intro hx_int
  have hx_ne_u : x ≠ u := fun h ↦ hu_fr.2 (h ▸ hx_int)
  have hx_ne_v : x ≠ v := fun h ↦ hv_fr.2 (h ▸ hx_int)
  have huv : u ≠ v :=
    (isSimplePolygonList_iff.mp hsimp_seq.toSimplePolygonList).2.2.hasNondegenerateEdges i
  have hx_open : x ∈ openSegment ℝ u v := by
    rcases mem_segment_iff_open_or_end.mp hx with h | h | h
    · exact h
    · exact False.elim (hx_ne_u h)
    · exact False.elim (hx_ne_v h)
  -- Step 1: Every point of `convexHull ℝ S` with `orient2D u v z = 0` lies in `segment ℝ u v`.
  have hline_inter : ∀ z ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))),
      orient2D u v z = 0 → z ∈ segment ℝ u v := by
    intro z hz h0
    have hx_open' := hx_open
    rw [openSegment_eq_image_lineMap] at hx_open'
    rcases hx_open' with ⟨s, ⟨hs0, hs1⟩, rfl⟩
    have hlin : ∃ t : ℝ, z = AffineMap.lineMap u v t := by
      by_cases h0x : v 0 - u 0 ≠ 0
      · refine ⟨(z 0 - u 0) / (v 0 - u 0), eq_of_coord_eq ?_ ?_⟩
        · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [h0x]; ring
        · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rw [orient2D_eq] at h0
          field_simp [h0x]; nlinarith
      · push Not at h0x
        have h1y : v 1 - u 1 ≠ 0 := fun h1y ↦
          huv (eq_of_coord_eq (by linarith) (by linarith)).symm
        refine ⟨(z 1 - u 1) / (v 1 - u 1), eq_of_coord_eq ?_ ?_⟩
        · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rw [orient2D_eq, h0x, zero_mul, zero_sub, neg_eq_zero] at h0
          have hz0 : z 0 - u 0 = 0 := (mul_eq_zero.mp h0).resolve_left h1y
          have hv0 : v 0 = u 0 := by linarith
          rw [hv0]; linarith
        · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [h1y]; ring
    obtain ⟨t, rfl⟩ := hlin
    by_cases ht0 : t < 0
    · exfalso
      have hu_open : u ∈ openSegment ℝ (AffineMap.lineMap u v t) (AffineMap.lineMap u v s) := by
        refine ⟨s / (s - t), (-t) / (s - t),
          div_pos hs0 (by linarith), div_pos (by linarith) (by linarith), ?_, ?_⟩
        · field_simp [show s - t ≠ 0 by linarith]; ring
        · apply eq_of_coord_eq <;>
          · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            field_simp [show s - t ≠ 0 by linarith]; ring
      rw [openSegment_symm] at hu_open
      exact hu_fr.2 (openSegment_interior_subset_interior (convex_convexHull ℝ _) hx_int hz hu_open)
    · by_cases ht1 : 1 < t
      · exfalso
        have hv_open : v ∈ openSegment ℝ (AffineMap.lineMap u v s) (AffineMap.lineMap u v t) := by
          refine ⟨(t - 1) / (t - s), (1 - s) / (t - s), div_pos (by linarith) (by linarith),
            div_pos (by linarith) (by linarith), ?_, ?_⟩
          · field_simp [show t - s ≠ 0 by linarith]; ring
          · apply eq_of_coord_eq <;>
            · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
                smul_eq_mul]
              field_simp [show t - s ≠ 0 by linarith]; ring
        exact hv_fr.2 (openSegment_interior_subset_interior (convex_convexHull ℝ _) hx_int hz
          hv_open)
      · push Not at ht0 ht1
        rw [segment_eq_image_lineMap]
        exact ⟨t, ⟨ht0, ht1⟩, rfl⟩
  -- Step 2: Find hull-boundary points strictly on both sides of line `u v`.
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_int
  have h0x : orient2D u v x = 0 := by
    have hx_open' := hx_open
    rw [openSegment_eq_image_lineMap] at hx_open'
    rcases hx_open' with ⟨s, _, hsx⟩
    rw [← hsx, orient2D_lineMap_right, orient2D_self_outer, orient2D_self_right]; ring
  obtain ⟨qpos, qneg, hqpos_b, hqneg_b, hqpos_gt, hqneg_lt⟩ :=
    exists_normal_shift_in_ball (x := x) huv hr
  rw [h0x] at hqpos_gt hqneg_lt
  have hS_ne : S.Nonempty := ⟨u, (mem_hullBoundaryPoints_iff.mp hu).1⟩
  have hconv_le : ∀ c : ℝ, Convex ℝ {q | orient2D u v q ≤ c} := by
    intro c a ha b hb s t hs ht hst
    have ha' : orient2D u v a ≤ c := ha
    have hb' : orient2D u v b ≤ c := hb
    have heq : s • a + t • b = AffineMap.lineMap b a s := by
      rw [AffineMap.lineMap_apply_module, show 1 - s = t by linarith, add_comm]
    change orient2D u v (s • a + t • b) ≤ c
    rw [heq, orient2D_lineMap_right]; nlinarith
  have hconv_ge : ∀ c : ℝ, Convex ℝ {q | c ≤ orient2D u v q} := by
    intro c a ha b hb s t hs ht hst
    have ha' : c ≤ orient2D u v a := ha
    have hb' : c ≤ orient2D u v b := hb
    have heq : s • a + t • b = AffineMap.lineMap b a s := by
      rw [AffineMap.lineMap_apply_module, show 1 - s = t by linarith, add_comm]
    change c ≤ orient2D u v (s • a + t • b)
    rw [heq, orient2D_lineMap_right]; nlinarith
  have hexists_pos : ∃ p ∈ hullBoundaryPoints S, 0 < orient2D u v p := by
    obtain ⟨p, hpS, hpmax⟩ := S.exists_max_image (fun q ↦ orient2D u v q) hS_ne
    have hle_K : ∀ q ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))),
        orient2D u v q ≤ orient2D u v p :=
      convexHull_min (fun q hq ↦ hpmax q (Finset.mem_coe.mp hq)) (hconv_le _)
    have hpos : 0 < orient2D u v p :=
      lt_of_lt_of_le hqpos_gt (hle_K qpos (interior_subset (hball hqpos_b)))
    refine ⟨p, mem_hullBoundaryPoints_iff.mpr ⟨hpS,
      subset_closure (subset_convexHull ℝ _ (Finset.mem_coe.mpr hpS)), ?_⟩, hpos⟩
    intro hp_int
    obtain ⟨ε, hε, hballp⟩ := Metric.isOpen_iff.mp isOpen_interior p hp_int
    obtain ⟨p', _, hp'_b, _, hp'_gt, _⟩ := exists_normal_shift_in_ball huv hε
    linarith [hle_K p' (interior_subset (hballp hp'_b))]
  have hexists_neg : ∃ p ∈ hullBoundaryPoints S, orient2D u v p < 0 := by
    obtain ⟨p, hpS, hpmin⟩ := S.exists_min_image (fun q ↦ orient2D u v q) hS_ne
    have hge_K : ∀ q ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))),
        orient2D u v p ≤ orient2D u v q :=
      convexHull_min (fun q hq ↦ hpmin q (Finset.mem_coe.mp hq)) (hconv_ge _)
    have hneg : orient2D u v p < 0 :=
      lt_of_le_of_lt (hge_K qneg (interior_subset (hball hqneg_b))) hqneg_lt
    refine ⟨p, mem_hullBoundaryPoints_iff.mpr ⟨hpS,
      subset_closure (subset_convexHull ℝ _ (Finset.mem_coe.mpr hpS)), ?_⟩, hneg⟩
    intro hp_int
    obtain ⟨ε, hε, hballp⟩ := Metric.isOpen_iff.mp isOpen_interior p hp_int
    obtain ⟨_, p', _, hp'_b, _, hp'_lt⟩ := exists_normal_shift_in_ball huv hε
    linarith [hge_K p' (interior_subset (hballp hp'_b))]
  -- Step 3: Rotate `l` so `v = l'[0]` and `u = l'[n-1]`, walk between `ppos` and `pneg`.
  obtain ⟨ppos, hppos_hb, hppos_gt⟩ := hexists_pos
  obtain ⟨pneg, hpneg_hb, hpneg_lt⟩ := hexists_neg
  have hppos_l : ppos ∈ l := hullBoundaryPoints_subset_of_isSurroundingPolygonSeq hl hppos_hb
  have hpneg_l : pneg ∈ l := hullBoundaryPoints_subset_of_isSurroundingPolygonSeq hl hpneg_hb
  let l' := l.rotate (i.1 + 1)
  have hl'simp : IsSimplePolygonList l' :=
    (isSimplePolygonList_rotate_iff l (i.1 + 1)).mpr hsimp_seq.toSimplePolygonList
  rcases isSimplePolygonList_iff.mp hl'simp with ⟨_, hnd', _⟩
  have hlen' : l'.length = l.length := List.length_rotate l (i.1 + 1)
  have hl'mem : ∀ p ∈ l', p ∈ S := fun p hp ↦ hmem p (List.mem_rotate.mp hp)
  have hv_l'0 : l'[0]'(by omega) = v := by
    simp only [l', List.getElem_rotate, zero_add]
    rw [show v = l[(finRotate l.length i).1] from polyOfList_apply l (finRotate l.length i)]
    congr 1; exact (finRotate_val_eq i).symm
  have hu_l'last : l'[l.length - 1]'(by omega) = u := by
    simp only [l', List.getElem_rotate]
    rw [show u = l[i.1] from polyOfList_apply l i]
    congr 1
    rw [show l.length - 1 + (i.1 + 1) = l.length + i.1 by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt i.isLt]
  obtain ⟨a, ha, ha_eq⟩ := List.getElem_of_mem (List.mem_rotate.mpr hppos_l)
  obtain ⟨b, hb, hb_eq⟩ := List.getElem_of_mem (List.mem_rotate.mpr hpneg_l)
  have ha' : a < l.length := hlen' ▸ ha
  have hb' : b < l.length := hlen' ▸ hb
  have ha_pos : 0 < a := by
    by_contra h0; have ha0 : a = 0 := by omega
    have : l'[0]'(by omega) = ppos := ha0 ▸ ha_eq
    rw [hv_l'0] at this; rw [← this, orient2D_self_right] at hppos_gt; linarith
  have ha_lt : a < l.length - 1 := by
    by_contra hge; have hal : a = l.length - 1 := by omega
    have : l'[l.length - 1]'(by omega) = ppos := hal ▸ ha_eq
    rw [hu_l'last] at this; rw [← this, orient2D_self_outer] at hppos_gt; linarith
  have hb_pos : 0 < b := by
    by_contra h0; have hb0 : b = 0 := by omega
    have : l'[0]'(by omega) = pneg := hb0 ▸ hb_eq
    rw [hv_l'0] at this; rw [← this, orient2D_self_right] at hpneg_lt; linarith
  have hb_lt : b < l.length - 1 := by
    by_contra hge; have hbl : b = l.length - 1 := by omega
    have : l'[l.length - 1]'(by omega) = pneg := hbl ▸ hb_eq
    rw [hu_l'last] at this; rw [← this, orient2D_self_outer] at hpneg_lt; linarith
  have hseg_root : ∀ (p₁ p₂ : EuclideanSpace ℝ (Fin 2)),
      (0 < orient2D u v p₁ ∧ orient2D u v p₂ < 0 ∨ orient2D u v p₁ < 0 ∧ 0 < orient2D u v p₂) →
      ∃ z ∈ segment ℝ p₁ p₂, orient2D u v z = 0 := by
    intro p₁ p₂ hsign
    rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · let t := orient2D u v p₁ / (orient2D u v p₁ - orient2D u v p₂)
      refine ⟨AffineMap.lineMap p₁ p₂ t, ?_, ?_⟩
      · rw [segment_eq_image_lineMap]
        exact ⟨t, ⟨div_nonneg h1.le (by linarith), by rw [div_le_one (by linarith)]; linarith⟩, rfl⟩
      · rw [orient2D_lineMap_right]; dsimp only [t]
        field_simp [show orient2D u v p₁ - orient2D u v p₂ ≠ 0 by linarith]; ring
    · let t := (-orient2D u v p₁) / (orient2D u v p₂ - orient2D u v p₁)
      refine ⟨AffineMap.lineMap p₁ p₂ t, ?_, ?_⟩
      · rw [segment_eq_image_lineMap]
        exact ⟨t, ⟨div_nonneg (by linarith) (by linarith),
          by rw [div_le_one (by linarith)]; linarith⟩, rfl⟩
      · rw [orient2D_lineMap_right]; dsimp only [t]
        field_simp [show orient2D u v p₂ - orient2D u v p₁ ≠ 0 by linarith]; ring
  have hstep : ∀ (lo hi : ℕ) (_ : 1 ≤ lo) (_ : hi ≤ l.length - 2) (_ : lo < hi),
      (0 < orient2D u v (l'[lo]'(by omega)) ∧ orient2D u v (l'[hi]'(by omega)) < 0 ∨
       orient2D u v (l'[lo]'(by omega)) < 0 ∧ 0 < orient2D u v (l'[hi]'(by omega))) →
      ∃ k : ℕ, ∃ (hk1 : lo ≤ k) (hk2 : k + 1 ≤ hi),
        ∃ z ∈ segment ℝ (l'[k]'(by omega)) (l'[k + 1]'(by omega)), orient2D u v z = 0 := by
    intro lo hi hlo hhi hlohi hsign
    induction hdiff : hi - lo generalizing lo hi with
    | zero => omega
    | succ d ih =>
      by_cases hd : d = 0
      · have hhi_eq : hi = lo + 1 := by omega
        subst hhi_eq
        exact ⟨lo, le_rfl, le_rfl, hseg_root _ _ hsign⟩
      · rcases lt_trichotomy (orient2D u v (l'[lo + 1]'(by omega))) 0 with hm | hm | hm
        · rcases hsign with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact ⟨lo, le_rfl, by omega, hseg_root _ _ (Or.inl ⟨h1, hm⟩)⟩
          · obtain ⟨k, hk1, hk2, hz⟩ :=
              ih (lo + 1) hi (by omega) hhi (by omega) (Or.inr ⟨hm, h2⟩) (by omega)
            exact ⟨k, by omega, hk2, hz⟩
        · exact ⟨lo, le_rfl, by omega, l'[lo + 1]'(by omega), right_mem_segment ℝ _ _, hm⟩
        · rcases hsign with ⟨_, h2⟩ | ⟨h1, _⟩
          · obtain ⟨k, hk1, hk2, hz⟩ :=
              ih (lo + 1) hi (by omega) hhi (by omega) (Or.inl ⟨hm, h2⟩) (by omega)
            exact ⟨k, by omega, hk2, hz⟩
          · exact ⟨lo, le_rfl, by omega, hseg_root _ _ (Or.inr ⟨h1, hm⟩)⟩
  have hcross : ∃ k : ℕ, ∃ (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ l.length - 2),
      ∃ z ∈ segment ℝ (l'[k]'(by omega)) (l'[k + 1]'(by omega)), orient2D u v z = 0 := by
    rcases lt_trichotomy a b with hab | hab | hab
    · obtain ⟨k, hk1, hk2, hz⟩ := hstep a b (by omega) (by omega) hab
        (Or.inl ⟨ha_eq ▸ hppos_gt, hb_eq ▸ hpneg_lt⟩)
      exact ⟨k, by omega, by omega, hz⟩
    · subst hab; rw [ha_eq] at hb_eq; rw [hb_eq] at hppos_gt; linarith
    · obtain ⟨k, hk1, hk2, hz⟩ := hstep b a (by omega) (by omega) hab
        (Or.inr ⟨hb_eq ▸ hpneg_lt, ha_eq ▸ hppos_gt⟩)
      exact ⟨k, by omega, by omega, hz⟩
  obtain ⟨k, hk1, hk2, z, hz_seg, hz0⟩ := hcross
  have hzK : z ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) :=
    (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hl'mem _ (List.getElem_mem _))))
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hl'mem _ (List.getElem_mem _)))) hz_seg
  have hz_uv : z ∈ segment ℝ u v := hline_inter z hzK hz0
  let ik : Fin l'.length := ⟨k, by omega⟩
  let ilast : Fin l'.length := ⟨l'.length - 1, by omega⟩
  have hne_idx : ik ≠ ilast := by
    intro h; have := congrArg Fin.val h; dsimp only [ik, ilast] at this; omega
  have hseg_ik : polyOfList l' ik = l'[k]'(by omega) ∧
      polyOfList l' (finRotate l'.length ik) = l'[k + 1]'(by omega) := by
    refine ⟨polyOfList_apply _ _, ?_⟩
    rw [polyOfList_apply]
    congr 1; rw [finRotate_val_eq]; exact Nat.mod_eq_of_lt (by dsimp only [ik]; omega)
  have hseg_last : polyOfList l' ilast = u ∧ polyOfList l' (finRotate l'.length ilast) = v := by
    refine ⟨?_, ?_⟩
    · rw [polyOfList_apply]; dsimp only [ilast]
      convert hu_l'last using 2; exact congrArg (· - 1) hlen'
    · rw [polyOfList_apply]
      have hrot0 : (finRotate l'.length ilast).1 = 0 := by
        rw [finRotate_val_eq]; dsimp only [ilast]
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      convert hv_l'0 using 2
  have hnc := hl'simp.segmentsNoncrossing hne_idx
  rw [hseg_ik.1, hseg_ik.2, hseg_last.1, hseg_last.2, segmentsNoncrossing_iff] at hnc
  have hpair := hnc ⟨hz_seg, hz_uv⟩
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hpair
  rcases hpair with ⟨(hz_eq | hz_eq), (hz_uv_eq | hz_uv_eq)⟩
  · have := (List.Nodup.getElem_inj_iff hnd').mp
      (hz_eq.symm.trans (hz_uv_eq.trans hu_l'last.symm))
    omega
  · have := (List.Nodup.getElem_inj_iff hnd').mp
      (hz_eq.symm.trans (hz_uv_eq.trans hv_l'0.symm))
    omega
  · have := (List.Nodup.getElem_inj_iff hnd').mp
      (hz_eq.symm.trans (hz_uv_eq.trans hu_l'last.symm))
    omega
  · have := (List.Nodup.getElem_inj_iff hnd').mp
      (hz_eq.symm.trans (hz_uv_eq.trans hv_l'0.symm))
    omega

/-! ### 2. Convex Hull Boundary Cycle `hullBoundaryCycle` -/

/-- Any non-collinear finite point set `S` has a point strictly inside `convexHull ℝ S`. -/
theorem exists_mem_interior_convexHull_of_not_collinear
    {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnc : ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ o : EuclideanSpace ℝ (Fin 2),
      o ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hnot : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, orient2D a b c ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hnc ((collinear_iff_forall_orient2D_eq_zero _).mpr fun a ha b hb c hc ↦
      hall a (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb) c (Finset.mem_coe.mp hc))
  obtain ⟨a, ha, b, hb, c, hc, habc⟩ := hnot
  let o : EuclideanSpace ℝ (Fin 2) := (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c
  have ho_tri : o ∈ interior (convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) := by
    rw [mem_interior_convexHull_triple_iff habc]
    have hwa : baryWeight a b c o = 1 / 3 := by
      simp only [baryWeight_eq, orient2D_eq, o, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [orient2D_eq] at habc
      field_simp [habc]; ring
    have hwb : baryWeight b c a o = 1 / 3 := by
      simp only [baryWeight_eq, orient2D_eq, o, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have h' : orient2D b c a ≠ 0 := by rwa [orient2D_cyclic]
      rw [orient2D_eq] at h'
      field_simp [h']; ring
    have hwc : baryWeight c a b o = 1 / 3 := by linarith [baryWeight_sum habc o]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hsub : convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) :=
    convexHull_mono (by rintro x (rfl | rfl | rfl) <;> assumption)
  exact ⟨o, interior_mono hsub ho_tri⟩

private theorem eq_of_same_ray_hullBoundary {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {o p q : EuclideanSpace ℝ (Fin 2)}
    (ho : o ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))))
    (hp : p ∈ hullBoundaryPoints S) (hq : q ∈ hullBoundaryPoints S)
    {t : ℝ} (ht : 0 < t) (hray : q - o = t • (p - o)) : p = q := by
  have hp_fr := (mem_hullBoundaryPoints_iff.mp hp).2
  have hq_fr := (mem_hullBoundaryPoints_iff.mp hq).2
  have hpK : p ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) :=
    subset_convexHull ℝ _ (Finset.mem_coe.mpr (mem_hullBoundaryPoints_iff.mp hp).1)
  have hqK : q ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) :=
    subset_convexHull ℝ _ (Finset.mem_coe.mpr (mem_hullBoundaryPoints_iff.mp hq).1)
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hray
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hray
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
  rcases lt_trichotomy t 1 with ht1 | rfl | ht1
  · exfalso
    have hq_open : q ∈ openSegment ℝ o p := by
      refine ⟨1 - t, t, by linarith, ht, by ring, eq_of_coord_eq ?_ ?_⟩ <;>
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith
    exact hq_fr.2 (openSegment_interior_subset_interior (convex_convexHull ℝ _) ho hpK hq_open)
  · rw [one_smul] at hray
    exact (sub_left_inj.mp hray).symm
  · exfalso
    have hp_open : p ∈ openSegment ℝ o q := by
      refine ⟨1 - t⁻¹, t⁻¹, by rw [sub_pos]; exact inv_lt_one_of_one_lt₀ ht1, inv_pos.mpr ht,
        by ring, eq_of_coord_eq ?_ ?_⟩ <;>
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [ht.ne']; linarith
    exact hp_fr.2 (openSegment_interior_subset_interior (convex_convexHull ℝ _) ho hqK hp_open)

/-- The counterclockwise cyclic ordering of `hullBoundaryPoints S` around a chosen interior point
of `convexHull ℝ S` (or `[]` if `S` is collinear). -/
noncomputable def hullBoundaryCycle (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    List (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact if h : ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) then
    let o := (exists_mem_interior_convexHull_of_not_collinear h).choose
    (hullBoundaryPoints S).toList.mergeSort
      (fun p q ↦ decide (Complex.arg (toComplex (p - o)) ≤ Complex.arg (toComplex (q - o))))
  else []

/-- For non-collinear `S`, `hullBoundaryCycle S` has the exact same elements as
`hullBoundaryPoints S`. -/
theorem mem_hullBoundaryCycle_iff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnc : ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ hullBoundaryCycle S ↔ p ∈ hullBoundaryPoints S := by
  classical
  unfold hullBoundaryCycle
  split_ifs
  rw [List.mem_mergeSort, Finset.mem_toList]

/-- For non-collinear `S`, `hullBoundaryCycle S` has no duplicate vertices. -/
theorem nodup_hullBoundaryCycle {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnc : ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) :
    (hullBoundaryCycle S).Nodup := by
  classical
  unfold hullBoundaryCycle
  split_ifs
  exact (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)

/-- For non-collinear `S`, `(hullBoundaryCycle S).length = (hullBoundaryPoints S).card`. -/
theorem length_hullBoundaryCycle {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnc : ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) :
    (hullBoundaryCycle S).length = (hullBoundaryPoints S).card := by
  classical
  unfold hullBoundaryCycle
  split_ifs
  rw [List.length_mergeSort, Finset.length_toList]

/-- For non-collinear `S`, `3 ≤ (hullBoundaryCycle S).length`. -/
theorem three_le_length_hullBoundaryCycle {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnc : ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) :
    3 ≤ (hullBoundaryCycle S).length := by
  rw [length_hullBoundaryCycle hnc]
  exact (three_le_card_hullVertices_of_not_collinear hnc).trans
    (Finset.card_le_card (hullVertices_subset_hullBoundaryPoints S))

private theorem orient2D_eq_im_conj_mul (o u v : EuclideanSpace ℝ (Fin 2)) :
    orient2D o u v = (starRingEnd ℂ (toComplex (u - o)) * toComplex (v - o)).im := by
  simp only [orient2D_eq, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    toComplex_re, toComplex_im, PiLp.sub_apply]
  ring

private theorem orient2D_eq_norm_mul_sin_arg_sub {o u v : EuclideanSpace ℝ (Fin 2)} :
    orient2D o u v = ‖toComplex (u - o)‖ * ‖toComplex (v - o)‖ *
      Real.sin (Complex.arg (toComplex (v - o)) - Complex.arg (toComplex (u - o))) := by
  rw [orient2D_eq_im_conj_mul]
  set z := toComplex (u - o)
  set w := toComplex (v - o)
  rw [Real.sin_sub]
  have hz_re : z.re = ‖z‖ * Real.cos z.arg := (Complex.norm_mul_cos_arg z).symm
  have hz_im : z.im = ‖z‖ * Real.sin z.arg := (Complex.norm_mul_sin_arg z).symm
  have hw_re : w.re = ‖w‖ * Real.cos w.arg := (Complex.norm_mul_cos_arg w).symm
  have hw_im : w.im = ‖w‖ * Real.sin w.arg := (Complex.norm_mul_sin_arg w).symm
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  rw [hz_re, hz_im, hw_re, hw_im]
  ring

private theorem orient2D_nonneg_of_consecutive_hullBoundary
    {S : Finset (EuclideanSpace ℝ (Fin 2))} {o u v : EuclideanSpace ℝ (Fin 2)}
    (ho : o ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))))
    (hu : u ∈ hullBoundaryPoints S) (hv : v ∈ hullBoundaryPoints S)
    (hpos : 0 < orient2D o u v)
    (hempty : ∀ p ∈ hullBoundaryPoints S, ¬(0 < orient2D o u p ∧ 0 < orient2D o p v)) :
    ∀ p ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))), 0 ≤ orient2D u v p := by
  have hhb : ∀ p ∈ hullBoundaryPoints S, 0 ≤ orient2D u v p := by
    intro p hp
    by_contra hlt
    push Not at hlt
    have hsum : orient2D o u p + orient2D o p v = orient2D o u v - orient2D u v p := by
      simp only [orient2D_eq]; ring
    have hpK : p ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) :=
      subset_convexHull ℝ _ (Finset.mem_coe.mpr (mem_hullBoundaryPoints_iff.mp hp).1)
    have huK : u ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) :=
      subset_convexHull ℝ _ (Finset.mem_coe.mpr (mem_hullBoundaryPoints_iff.mp hu).1)
    have hvK : v ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) :=
      subset_convexHull ℝ _ (Finset.mem_coe.mpr (mem_hullBoundaryPoints_iff.mp hv).1)
    have hu_fr := (mem_hullBoundaryPoints_iff.mp hu).2
    have hv_fr := (mem_hullBoundaryPoints_iff.mp hv).2
    rcases lt_trichotomy (orient2D o u p) 0 with hB | hB | hB
    · have hC : 0 < orient2D o p v := by linarith
      set A := orient2D o u v
      set B := orient2D o u p
      set C := orient2D o p v
      set E := orient2D u v p
      have hvec : C • u = A • p + (-B) • v + (-E) • o := by
        apply eq_of_coord_eq <;>
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, A, B, C, E, orient2D_eq]; ring
      let s := A + (-B)
      have hs : 0 < s := by linarith
      let q := (A / s) • p + ((-B) / s) • v
      have hqK : q ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) :=
        (convex_convexHull ℝ _) hpK hvK (div_nonneg hpos.le hs.le)
          (div_nonneg (by linarith) hs.le) (by rw [← add_div, div_self hs.ne'])
      have hu_open : u ∈ openSegment ℝ o q := by
        refine ⟨(-E) / C, s / C, div_pos (by linarith) hC, div_pos hs hC, ?_, ?_⟩
        · rw [← add_div]; dsimp only [s]; rw [show -E + (A + -B) = C by linarith, div_self hC.ne']
        · have hv0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hvec
          have hv1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hvec
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hv0 hv1
          apply eq_of_coord_eq <;>
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, q]
            field_simp [hC.ne', hs.ne']; linarith
      exact hu_fr.2 (openSegment_interior_subset_interior (convex_convexHull ℝ _) ho hqK hu_open)
    · have hC : orient2D o u v < orient2D o p v := by linarith
      have hray : p - o = (orient2D o p v / orient2D o u v) • (u - o) := by
        rw [orient2D_eq] at hB
        apply eq_of_coord_eq
        · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, orient2D_eq]
          rw [orient2D_eq] at hpos
          rw [div_mul_eq_mul_div, eq_div_iff hpos.ne']
          have hm := congrArg ((v 0 - o 0) * ·) hB
          linarith
        · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, orient2D_eq]
          rw [orient2D_eq] at hpos
          rw [div_mul_eq_mul_div, eq_div_iff hpos.ne']
          have hm := congrArg ((v 1 - o 1) * ·) hB
          linarith
      have heq := eq_of_same_ray_hullBoundary ho hu hp (div_pos (by linarith) hpos) hray
      subst heq; rw [orient2D_self_outer] at hlt; exact lt_irrefl 0 hlt
    · have hCle : orient2D o p v ≤ 0 := by
        by_contra hgt; push Not at hgt; exact hempty p hp ⟨hB, hgt⟩
      rcases lt_or_eq_of_le hCle with hC | hC
      · set A := orient2D o u v
        set B := orient2D o u p
        set C := orient2D o p v
        set E := orient2D u v p
        have hvec : B • v = A • p + (-C) • u + (-E) • o := by
          apply eq_of_coord_eq <;>
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, A, B, C, E, orient2D_eq]; ring
        let s := A + (-C)
        have hs : 0 < s := by linarith
        let q := (A / s) • p + ((-C) / s) • u
        have hqK : q ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) :=
          (convex_convexHull ℝ _) hpK huK (div_nonneg hpos.le hs.le)
            (div_nonneg (by linarith) hs.le) (by rw [← add_div, div_self hs.ne'])
        have hv_open : v ∈ openSegment ℝ o q := by
          refine ⟨(-E) / B, s / B, div_pos (by linarith) hB, div_pos hs hB, ?_, ?_⟩
          · rw [← add_div]; dsimp only [s]; rw [show -E + (A + -C) = B by linarith, div_self hB.ne']
          · have hv0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hvec
            have hv1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hvec
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hv0 hv1
            apply eq_of_coord_eq <;>
            · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, q]
              field_simp [hB.ne', hs.ne']; linarith
        exact hv_fr.2 (openSegment_interior_subset_interior (convex_convexHull ℝ _) ho hqK hv_open)
      · have hBgt : orient2D o u v < orient2D o u p := by linarith
        have hray : p - o = (orient2D o u p / orient2D o u v) • (v - o) := by
          rw [orient2D_eq] at hC
          apply eq_of_coord_eq
          · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, orient2D_eq]
            rw [orient2D_eq] at hpos
            rw [div_mul_eq_mul_div, eq_div_iff hpos.ne']
            have hm := congrArg ((u 0 - o 0) * ·) hC
            linarith
          · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, orient2D_eq]
            rw [orient2D_eq] at hpos
            rw [div_mul_eq_mul_div, eq_div_iff hpos.ne']
            have hm := congrArg ((u 1 - o 1) * ·) hC
            linarith
        have heq := eq_of_same_ray_hullBoundary ho hv hp (div_pos (by linarith) hpos) hray
        subst heq; rw [orient2D_self_right] at hlt; exact lt_irrefl 0 hlt
  have hconv : Convex ℝ {q | 0 ≤ orient2D u v q} := by
    intro a ha b hb s t hs ht hst
    have ha' : 0 ≤ orient2D u v a := ha
    have hb' : 0 ≤ orient2D u v b := hb
    have heq : s • a + t • b = AffineMap.lineMap b a s := by
      rw [AffineMap.lineMap_apply_module, show 1 - s = t by linarith, add_comm]
    change 0 ≤ orient2D u v (s • a + t • b)
    rw [heq, orient2D_lineMap_right]; nlinarith
  rw [← convexHull_hullVertices_eq S]
  exact convexHull_min (fun p hp ↦
    hhb p (hullVertices_subset_hullBoundaryPoints S (Finset.mem_coe.mp hp))) hconv

/-- For non-collinear `S`, every consecutive edge `(u, v)` of `hullBoundaryCycle S` supports
`convexHull ℝ S` (`0 ≤ orient2D u v p`), lies on `frontier (convexHull ℝ S)`, and has its open
segment disjoint from `S`. -/
theorem hullBoundaryCycle_edge_spec {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnc : ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))
    (i : Fin (hullBoundaryCycle S).length) :
    let u := polyOfList (hullBoundaryCycle S) i
    let v := polyOfList (hullBoundaryCycle S) (finRotate (hullBoundaryCycle S).length i)
    (∀ p ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))), 0 ≤ orient2D u v p) ∧
    segment ℝ u v ⊆ frontier (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) ∧
    Disjoint (openSegment ℝ u v) (S : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  let l := hullBoundaryCycle S
  let o := (exists_mem_interior_convexHull_of_not_collinear hnc).choose
  have ho : o ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (exists_mem_interior_convexHull_of_not_collinear hnc).choose_spec
  let argOf : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ Complex.arg (toComplex (p - o))
  have hsorted : (hullBoundaryCycle S).Pairwise (fun p q ↦ argOf p ≤ argOf q) := by
    have hle := List.pairwise_mergeSort (le := fun p q ↦ decide (argOf p ≤ argOf q))
      (by intro a b c hab hbc
          rw [decide_eq_true_iff] at hab hbc ⊢; exact le_trans hab hbc)
      (by intro a b
          rw [Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff]; exact le_total _ _)
      (hullBoundaryPoints S).toList
    have hl_eq : hullBoundaryCycle S = (hullBoundaryPoints S).toList.mergeSort
        (fun p q ↦ decide (argOf p ≤ argOf q)) := by
      unfold hullBoundaryCycle
      split_ifs
      rfl
    rw [hl_eq]
    exact hle.imp (fun {a b} h ↦ of_decide_eq_true h)
  have harg_inj : ∀ p ∈ hullBoundaryPoints S, ∀ q ∈ hullBoundaryPoints S,
      argOf p = argOf q → p = q := by
    intro p hp q hq heq
    have hp_ne : p ≠ o := fun h ↦ (mem_hullBoundaryPoints_iff.mp hp).2.2 (h ▸ ho)
    have hq_ne : q ≠ o := fun h ↦ (mem_hullBoundaryPoints_iff.mp hq).2.2 (h ▸ ho)
    have hzp : toComplex (p - o) ≠ 0 := fun h0 ↦
      hp_ne (sub_eq_zero.mp (toComplex.injective (by simpa using h0)))
    have hzq : toComplex (q - o) ≠ 0 := fun h0 ↦
      hq_ne (sub_eq_zero.mp (toComplex.injective (by simpa using h0)))
    have hrayC : toComplex (q - o) =
        (‖toComplex (q - o)‖ / ‖toComplex (p - o)‖) • toComplex (p - o) := by
      apply Complex.ext
      · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        have hqp : (toComplex (q - o)).re =
          ‖toComplex (q - o)‖ * Real.cos (toComplex (q - o)).arg :=
          (Complex.norm_mul_cos_arg _).symm
        have hpp : (toComplex (p - o)).re =
          ‖toComplex (p - o)‖ * Real.cos (toComplex (p - o)).arg :=
          (Complex.norm_mul_cos_arg _).symm
        rw [hqp, hpp, show (toComplex (q - o)).arg = (toComplex (p - o)).arg from heq.symm]
        field_simp [norm_ne_zero_iff.mpr hzp]
      · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero]
        have hqp : (toComplex (q - o)).im =
          ‖toComplex (q - o)‖ * Real.sin (toComplex (q - o)).arg :=
          (Complex.norm_mul_sin_arg _).symm
        have hpp : (toComplex (p - o)).im =
          ‖toComplex (p - o)‖ * Real.sin (toComplex (p - o)).arg :=
          (Complex.norm_mul_sin_arg _).symm
        rw [hqp, hpp, show (toComplex (q - o)).arg = (toComplex (p - o)).arg from heq.symm]
        field_simp [norm_ne_zero_iff.mpr hzp]
    have hray : q - o = (‖toComplex (q - o)‖ / ‖toComplex (p - o)‖) • (p - o) :=
      toComplex.injective (by simpa [map_smul] using hrayC)
    exact eq_of_same_ray_hullBoundary ho hp hq
      (div_pos (norm_pos_iff.mpr hzq) (norm_pos_iff.mpr hzp)) hray
  have hnd := nodup_hullBoundaryCycle hnc
  have hstrict : l.Pairwise (fun p q ↦ argOf p < argOf q) := by
    refine List.pairwise_iff_getElem.mpr fun a b ha hb hab ↦ ?_
    have hle := (List.pairwise_iff_getElem.mp hsorted) a b ha hb hab
    have hne : l[a] ≠ l[b] := fun h ↦ hab.ne ((List.Nodup.getElem_inj_iff hnd).mp h)
    refine lt_of_le_of_ne hle fun heq ↦ hne ?_
    exact harg_inj _ ((mem_hullBoundaryCycle_iff hnc).mp (List.getElem_mem ha))
      _ ((mem_hullBoundaryCycle_iff hnc).mp (List.getElem_mem hb)) heq
  set u := polyOfList l i
  set v := polyOfList l (finRotate l.length i)
  have hu_hb : u ∈ hullBoundaryPoints S :=
    (mem_hullBoundaryCycle_iff hnc).mp
      (by rw [show u = l[i.1] from polyOfList_apply l i]; exact List.getElem_mem i.isLt)
  have hv_hb : v ∈ hullBoundaryPoints S :=
    (mem_hullBoundaryCycle_iff hnc).mp
      (by
        rw [show v = l[(finRotate l.length i).1] from polyOfList_apply l _]
        exact List.getElem_mem _)
  have hlen3 : 3 ≤ l.length := three_le_length_hullBoundaryCycle hnc
  have hu_ne_o : u ≠ o := fun h ↦ (mem_hullBoundaryPoints_iff.mp hu_hb).2.2 (h ▸ ho)
  -- Step 1: Some hull-boundary point lies strictly to the left of `o → u`.
  have hexists_left : ∃ w ∈ hullBoundaryPoints S, 0 < orient2D o u w := by
    by_contra hall
    push Not at hall
    have hconv : Convex ℝ {q | orient2D o u q ≤ 0} := by
      intro a ha b hb s t hs ht hst
      have ha' : orient2D o u a ≤ 0 := ha
      have hb' : orient2D o u b ≤ 0 := hb
      have heq : s • a + t • b = AffineMap.lineMap b a s := by
        rw [AffineMap.lineMap_apply_module, show 1 - s = t by linarith, add_comm]
      change orient2D o u (s • a + t • b) ≤ 0
      rw [heq, orient2D_lineMap_right]; nlinarith
    have hKsub : convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) ⊆ {q | orient2D o u q ≤ 0} := by
      rw [← convexHull_hullVertices_eq S]
      exact convexHull_min (fun p hp ↦
        hall p (hullVertices_subset_hullBoundaryPoints S (Finset.mem_coe.mp hp))) hconv
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior o ho
    obtain ⟨qpos, _, hqpos_b, _, hqpos_gt, _⟩ := exists_normal_shift_in_ball (x :=
      o) hu_ne_o.symm hr
    rw [orient2D_self_outer] at hqpos_gt
    have hle : orient2D o u qpos ≤ 0 := hKsub (interior_subset (hball hqpos_b))
    linarith
  -- Step 2: Cyclic angular gap minimization shows `0 < orient2D o u v` and empty open sector.
  let gap : ℝ → ℝ → ℝ := fun a b ↦ if a < b then b - a else b - a + 2 * Real.pi
  have hgap_pos : ∀ a b : ℝ, -Real.pi < a → a ≤ Real.pi → -Real.pi < b → b ≤ Real.pi → a ≠ b →
      0 < gap a b ∧ gap a b < 2 * Real.pi := by
    intro a b ha1 ha2 hb1 hb2 hab; dsimp only [gap]; split_ifs with h
    · exact ⟨by linarith, by linarith⟩
    · have : b < a := lt_of_le_of_ne (not_lt.mp h) hab.symm; exact ⟨by linarith, by linarith⟩
  have hsin_gap : ∀ a b : ℝ, Real.sin (b - a) = Real.sin (gap a b) := by
    intro a b; dsimp only [gap]; split_ifs
    · rfl
    · rw [Real.sin_add_two_pi]
  have hgap_min : ∀ p ∈ hullBoundaryPoints S, p ≠ u →
      gap (argOf u) (argOf v) ≤ gap (argOf u) (argOf p) := by
    intro p hp hpu
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((mem_hullBoundaryCycle_iff hnc).mpr hp)
    have hu_eq : u = l[i.1] := polyOfList_apply l i
    have hji : j ≠ i.1 := fun h ↦ hpu (by rw [hu_eq]; congr 1)
    have hi_le : ∀ a b : ℕ, (ha : a < l.length) → (hb : b < l.length) → a < b →
        argOf l[a] < argOf l[b] := fun a b ha hb hab ↦
      (List.pairwise_iff_getElem.mp hstrict) a b ha hb hab
    have hi_lt : i.1 < (hullBoundaryCycle S).length := i.isLt
    have hj_lt : j < (hullBoundaryCycle S).length := hj
    have hlen_eq : l.length = (hullBoundaryCycle S).length := rfl
    have hlen3' : 3 ≤ (hullBoundaryCycle S).length := hlen3
    by_cases hilast : i.1 = (hullBoundaryCycle S).length - 1
    · have hv0 : v = l[0]'(by omega) := by
        rw [show v = l[(finRotate l.length i).1] from polyOfList_apply l _]
        congr 1; rw [finRotate_val_eq, hilast, Nat.sub_add_cancel (by omega), Nat.mod_self]
      have harg_le_u : argOf l[j] < argOf u := by rw [hu_eq]; exact hi_le j i.1 hj hi_lt (by omega)
      have hv_lt_u : argOf v < argOf u := by
        rw [hv0, hu_eq]; exact hi_le 0 i.1 (by omega) hi_lt (by omega)
      have hv_le_p : argOf v ≤ argOf l[j] := by
        rw [hv0]
        by_cases hj0 : j = 0
        · subst hj0; exact le_rfl
        · exact (hi_le 0 j (by omega) hj (by omega)).le
      dsimp only [gap]
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (not_lt.mpr hv_lt_u.le h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (not_lt.mpr harg_le_u.le h))]
      linarith
    · have hv1 : v = l[i.1 + 1]'(by omega) := by
        rw [show v = l[(finRotate l.length i).1] from polyOfList_apply l _]
        congr 1; rw [finRotate_val_eq]; exact Nat.mod_eq_of_lt (by omega)
      have hu_lt_v : argOf u < argOf v := by
        rw [hu_eq, hv1]; exact hi_le i.1 (i.1 + 1) hi_lt (by omega) (by omega)
      dsimp only [gap]
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hu_lt_v))]
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · have harg_lt : argOf l[j] < argOf u := by rw [hu_eq]; exact hi_le j i.1 hj hi_lt hlt
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (not_lt.mpr harg_lt.le h))]
        have h1 := Complex.neg_pi_lt_arg (toComplex (l[j] - o))
        have h2 := Complex.arg_le_pi (toComplex (v - o))
        dsimp only [argOf] at harg_lt hu_lt_v ⊢; linarith
      · have harg_gt : argOf u < argOf l[j] := by rw [hu_eq]; exact hi_le i.1 j hi_lt hj hgt
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h harg_gt))]
        by_cases hj1 : j = i.1 + 1
        · have : v = l[j] := hv1.trans (by congr 1; exact hj1.symm)
          rw [this]
        · have : argOf v < argOf l[j] := by
            rw [hv1]; exact hi_le (i.1 + 1) j (by omega) hj (by omega)
          linarith
  have hlt_pi_of_sin_pos : ∀ a b : ℝ, 0 < gap a b → gap a b < 2 * Real.pi →
      0 < Real.sin (gap a b) → gap a b < Real.pi := by
    intro a b _ hlt2 hsin
    by_contra hge; push Not at hge
    have h := Real.sin_nonneg_of_mem_Icc
      (show gap a b - Real.pi ∈ Set.Icc 0 Real.pi from ⟨by linarith, by linarith⟩)
    rw [Real.sin_sub_pi] at h; linarith
  have hsin_pos_of_orient : ∀ p q : EuclideanSpace ℝ (Fin 2), 0 < orient2D o p q →
      0 < Real.sin (gap (argOf p) (argOf q)) := by
    intro p q hpos
    rw [← hsin_gap]; rw [orient2D_eq_norm_mul_sin_arg_sub] at hpos
    have hn : 0 ≤ ‖toComplex (p - o)‖ * ‖toComplex (q - o)‖ := by positivity
    by_contra hle; push Not at hle
    linarith [mul_nonpos_of_nonneg_of_nonpos hn hle]
  have hgap_v_lt_pi : gap (argOf u) (argOf v) < Real.pi := by
    obtain ⟨w, hw_hb, hw_pos⟩ := hexists_left
    have hwu : w ≠ u := fun h ↦ by subst h; simp at hw_pos
    have hgw_bd := hgap_pos (argOf u) (argOf w) (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)
      (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)
      (fun heq ↦ hwu (harg_inj w hw_hb u hu_hb heq.symm))
    exact lt_of_le_of_lt (hgap_min w hw_hb hwu)
      (hlt_pi_of_sin_pos _ _ hgw_bd.1 hgw_bd.2 (hsin_pos_of_orient u w hw_pos))
  have huv_ne : u ≠ v := by
    intro heq
    rw [show u = l[i.1] from polyOfList_apply l i,
      show v = l[(finRotate l.length i).1] from polyOfList_apply l _] at heq
    exact finRotate_ne_self (by have := hlen3; dsimp only [l] at this; omega) i
      (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq).symm)
  have hgv_pos : 0 < gap (argOf u) (argOf v) :=
    (hgap_pos (argOf u) (argOf v) (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)
      (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)
      (fun heq ↦ huv_ne (harg_inj u hu_hb v hv_hb heq))).1
  have horient_ouv : 0 < orient2D o u v := by
    rw [orient2D_eq_norm_mul_sin_arg_sub, hsin_gap]
    have hv_ne_o : v ≠ o := fun h ↦ (mem_hullBoundaryPoints_iff.mp hv_hb).2.2 (h ▸ ho)
    have hnu : 0 < ‖toComplex (u - o)‖ :=
      norm_pos_iff.mpr fun h0 ↦ hu_ne_o (sub_eq_zero.mp (toComplex.injective (by simpa using h0)))
    have hnv : 0 < ‖toComplex (v - o)‖ :=
      norm_pos_iff.mpr fun h0 ↦ hv_ne_o (sub_eq_zero.mp (toComplex.injective (by simpa using h0)))
    have hsin_pos : 0 < Real.sin (gap (argOf u) (argOf v)) :=
      Real.sin_pos_of_pos_of_lt_pi hgv_pos hgap_v_lt_pi
    positivity
  have hempty : ∀ p ∈ hullBoundaryPoints S, ¬(0 < orient2D o u p ∧ 0 < orient2D o p v) := by
    intro p hp ⟨h1, h2⟩
    have hpu : p ≠ u := fun h ↦ by subst h; simp at h1
    have hpv : p ≠ v := fun h ↦ by subst h; simp at h2
    have hgp_bd := hgap_pos (argOf u) (argOf p) (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)
      (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)
      (fun heq ↦ hpu (harg_inj p hp u hu_hb heq.symm))
    have hgpv_bd := hgap_pos (argOf p) (argOf v) (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)
      (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)
      (fun heq ↦ hpv (harg_inj p hp v hv_hb heq))
    have hgp_lt := hlt_pi_of_sin_pos _ _ hgp_bd.1 hgp_bd.2 (hsin_pos_of_orient u p h1)
    have hgpv_lt := hlt_pi_of_sin_pos _ _ hgpv_bd.1 hgpv_bd.2 (hsin_pos_of_orient p v h2)
    have hsum_eq : gap (argOf u) (argOf p) + gap (argOf p) (argOf v) =
        gap (argOf u) (argOf v) := by
      dsimp only [gap] at hgp_lt hgpv_lt hgap_v_lt_pi hgv_pos hgp_bd hgpv_bd ⊢
      split_ifs at hgp_lt hgpv_lt hgap_v_lt_pi hgv_pos hgp_bd hgpv_bd ⊢ <;> linarith
    linarith [hgap_min p hp hpu]
  have hnonneg : ∀ p ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))), 0 ≤ orient2D u v p :=
    orient2D_nonneg_of_consecutive_hullBoundary ho hu_hb hv_hb horient_ouv hempty
  have hfr_sub : segment ℝ u v ⊆ frontier (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) := by
    intro x hx
    have hxK : x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) :=
      (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (Finset.mem_coe.mpr (mem_hullBoundaryPoints_iff.mp hu_hb).1))
        (subset_convexHull ℝ _ (Finset.mem_coe.mpr (mem_hullBoundaryPoints_iff.mp hv_hb).1)) hx
    refine ⟨subset_closure hxK, ?_⟩
    intro hx_int
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_int
    have h0x : orient2D u v x = 0 := by
      have hx' := hx; rw [segment_eq_image_lineMap] at hx'
      rcases hx' with ⟨t, _, htx⟩
      rw [← htx, orient2D_lineMap_right, orient2D_self_outer, orient2D_self_right]; ring
    obtain ⟨_, qneg, _, hqneg_b, _, hqneg_lt⟩ := exists_normal_shift_in_ball (x := x) huv_ne hr
    linarith [hnonneg qneg (interior_subset (hball hqneg_b))]
  refine ⟨hnonneg, hfr_sub, ?_⟩
  rw [Set.disjoint_left]
  intro p hp_open hpS
  have hp_hb : p ∈ hullBoundaryPoints S :=
    mem_hullBoundaryPoints_iff.mpr
      ⟨Finset.mem_coe.mp hpS, hfr_sub (openSegment_subset_segment ℝ u v hp_open)⟩
  have hp_open' := hp_open
  rw [openSegment_eq_image_lineMap] at hp_open'
  rcases hp_open' with ⟨t, ⟨ht0, ht1⟩, htp⟩
  have h1 : 0 < orient2D o u p := by
    rw [← htp, orient2D_lineMap_right, orient2D_self_right, mul_zero, zero_add]
    exact mul_pos ht0 horient_ouv
  have h2 : 0 < orient2D o p v := by
    rw [← htp, orient2D_swap_bc, orient2D_lineMap_right, orient2D_self_right, mul_zero,
      add_zero, orient2D_swap_bc]
    nlinarith
  exact hempty p hp_hb ⟨h1, h2⟩

/-- For non-collinear `S`, `hullBoundaryCycle S` is a simple polygon on `S`. -/
theorem isSimplePolygonSeq_hullBoundaryCycle {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnc : ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) :
    IsSimplePolygonSeq S (hullBoundaryCycle S) := by
  let l := hullBoundaryCycle S
  have hlen := three_le_length_hullBoundaryCycle hnc
  have hnd := nodup_hullBoundaryCycle hnc
  have hmem : ∀ p ∈ l, p ∈ S := fun p hp ↦
    (mem_hullBoundaryPoints_iff.mp ((mem_hullBoundaryCycle_iff hnc).mp hp)).1
  have hopen : ∀ i : Fin l.length,
      Disjoint (openSegment ℝ (polyOfList l i) (polyOfList l (finRotate l.length i)))
        (S : Set (EuclideanSpace ℝ (Fin 2))) :=
    fun i ↦ (hullBoundaryCycle_edge_spec hnc i).2.2
  have hsimp : IsSimplePolygonList l := by
    refine isSimplePolygonList_of_segmentsNoncrossing hlen hnd ?_
    intro i j hij
    rw [segmentsNoncrossing_iff]
    intro x ⟨hxi, hxj⟩
    set u₁ := polyOfList l i
    set v₁ := polyOfList l (finRotate l.length i)
    set u₂ := polyOfList l j
    set v₂ := polyOfList l (finRotate l.length j)
    have hge1 := (hullBoundaryCycle_edge_spec hnc i).1
    have hge2 := (hullBoundaryCycle_edge_spec hnc j).1
    have hu1_mem : u₁ ∈ S :=
      hmem _ (by rw [show u₁ = l[i.1] from polyOfList_apply l i]; exact List.getElem_mem _)
    have hv1_mem : v₁ ∈ S :=
      hmem _ (by rw [show v₁ =
        l[(finRotate l.length i).1] from polyOfList_apply l _]; exact List.getElem_mem _)
    have hu2_mem : u₂ ∈ S :=
      hmem _ (by rw [show u₂ = l[j.1] from polyOfList_apply l j]; exact List.getElem_mem _)
    have hv2_mem : v₂ ∈ S :=
      hmem _ (by rw [show v₂ =
        l[(finRotate l.length j).1] from polyOfList_apply l _]; exact List.getElem_mem _)
    have hx_not_open1 : x ∉ openSegment ℝ u₁ v₁ := by
      intro hxopen
      have h0x2 : orient2D u₂ v₂ x = 0 := by
        have hxj' := hxj; rw [segment_eq_image_lineMap] at hxj'
        rcases hxj' with ⟨t, _, rfl⟩
        rw [orient2D_lineMap_right, orient2D_self_outer, orient2D_self_right]; ring
      have hxopen' := hxopen; rw [openSegment_eq_image_lineMap] at hxopen'
      rcases hxopen' with ⟨s, ⟨hs0, hs1⟩, rfl⟩
      rw [orient2D_lineMap_right] at h0x2
      have hu1_ge : 0 ≤ orient2D u₂ v₂ u₁ :=
        hge2 u₁ (subset_convexHull ℝ _ (Finset.mem_coe.mpr hu1_mem))
      have hv1_ge : 0 ≤ orient2D u₂ v₂ v₁ :=
        hge2 v₁ (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv1_mem))
      have hu1_0 : orient2D u₂ v₂ u₁ = 0 := by nlinarith
      have hv1_0 : orient2D u₂ v₂ v₁ = 0 := by nlinarith
      have hne1 : u₁ ≠ v₁ := by
        intro heq
        rw [show u₁ = l[i.1] from polyOfList_apply l i,
          show v₁ = l[(finRotate l.length i).1] from polyOfList_apply l _] at heq
        exact finRotate_ne_self (by omega) i
          (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq).symm)
      have hne2 : u₂ ≠ v₂ := by
        intro heq
        rw [show u₂ = l[j.1] from polyOfList_apply l j,
          show v₂ = l[(finRotate l.length j).1] from polyOfList_apply l _] at heq
        exact finRotate_ne_self (by omega) j
          (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq).symm)
      let d := v₁ - u₁
      have hd2 : 0 < (d 0) ^ 2 + (d 1) ^ 2 := by
        by_contra hle; push Not at hle
        exact hne1 (eq_of_coord_eq (by simp only [d, PiLp.sub_apply] at hle; nlinarith)
          (by simp only [d, PiLp.sub_apply] at hle; nlinarith)).symm
      let φ : EuclideanSpace ℝ (Fin 2) → ℝ :=
        fun p ↦ ((p 0 - u₁ 0) * d 0 + (p 1 - u₁ 1) * d 1) / ((d 0) ^ 2 + (d 1) ^ 2)
      have hφ_on : ∀ p, orient2D u₁ v₁ p = 0 → p = AffineMap.lineMap u₁ v₁ (φ p) := by
        intro p hp
        rw [orient2D_eq] at hp
        apply eq_of_coord_eq
        · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, φ, d, PiLp.sub_apply]
          have hd2' : (v₁ 0 - u₁ 0) ^ 2 + (v₁ 1 - u₁ 1) ^ 2 ≠ 0 := by
            simpa only [d, PiLp.sub_apply] using hd2.ne'
          field_simp [hd2']
          have hm := congrArg ((v₁ 1 - u₁ 1) * ·) hp
          linarith
        · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, φ, d, PiLp.sub_apply]
          have hd2' : (v₁ 0 - u₁ 0) ^ 2 + (v₁ 1 - u₁ 1) ^ 2 ≠ 0 := by
            simpa only [d, PiLp.sub_apply] using hd2.ne'
          field_simp [hd2']
          have hm := congrArg ((v₁ 0 - u₁ 0) * ·) hp
          linarith
      have hcol_of : ∀ p, orient2D u₂ v₂ p = 0 → orient2D u₁ v₁ p = 0 := by
        intro p hp
        rw [orient2D_eq] at hu1_0 hv1_0 hp ⊢
        by_cases hdx : v₂ 0 - u₂ 0 ≠ 0
        · apply mul_left_cancel₀ hdx
          have hm1 := congrArg ((p 0 - u₁ 0) * ·) hv1_0
          have hm2 := congrArg ((p 0 - v₁ 0) * ·) hu1_0
          have hm3 := congrArg ((v₁ 0 - u₁ 0) * ·) hp
          linarith
        · push Not at hdx
          have hdy : v₂ 1 - u₂ 1 ≠ 0 := fun hdy ↦
            hne2 (eq_of_coord_eq (by linarith) (by linarith)).symm
          rw [hdx, zero_mul, zero_sub, neg_eq_zero] at hu1_0 hv1_0 hp
          have hu1x : u₁ 0 - u₂ 0 = 0 := (mul_eq_zero.mp hu1_0).resolve_left hdy
          have hv1x : v₁ 0 - u₂ 0 = 0 := (mul_eq_zero.mp hv1_0).resolve_left hdy
          have hpx : p 0 - u₂ 0 = 0 := (mul_eq_zero.mp hp).resolve_left hdy
          have h1 : v₁ 0 - u₁ 0 = 0 := by linarith
          have h2 : p 0 - u₁ 0 = 0 := by linarith
          rw [h1, h2]; ring
      have hcol_u2 : orient2D u₁ v₁ u₂ = 0 := hcol_of u₂ (orient2D_self_outer _ _)
      have hcol_v2 : orient2D u₁ v₁ v₂ = 0 := hcol_of v₂ (orient2D_self_right _ _)
      have hφ_not_in : ∀ p ∈ S, orient2D u₁ v₁ p = 0 → φ p ≤ 0 ∨ 1 ≤ φ p := by
        intro p hpS hcolp
        by_contra h; push Not at h
        have hm : p ∈ openSegment ℝ u₁ v₁ := by
          rw [openSegment_eq_image_lineMap]
          exact ⟨φ p, h, (hφ_on p hcolp).symm⟩
        exact Set.disjoint_left.mp (hopen i) hm (Finset.mem_coe.mpr hpS)
      have hφ_u2_out := hφ_not_in u₂ hu2_mem hcol_u2
      have hφ_v2_out := hφ_not_in v₂ hv2_mem hcol_v2
      have hφ_s : φ (AffineMap.lineMap u₁ v₁ s) = s := by
        simp only [φ, d, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.sub_apply,
          PiLp.smul_apply, smul_eq_mul]
        have hd2' : (v₁ 0 - u₁ 0) ^ 2 + (v₁ 1 - u₁ 1) ^ 2 ≠ 0 := by
          simpa only [d, PiLp.sub_apply] using hd2.ne'
        field_simp [hd2']; ring
      have hxj' := hxj; rw [segment_eq_image_lineMap] at hxj'
      rcases hxj' with ⟨t, ⟨ht0, ht1⟩, htx⟩
      have hφ_x : φ (AffineMap.lineMap u₂ v₂ t) = (1 - t) * φ u₂ + t * φ v₂ := by
        simp only [φ, d, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.sub_apply,
          PiLp.smul_apply, smul_eq_mul]
        have hd2' : (v₁ 0 - u₁ 0) ^ 2 + (v₁ 1 - u₁ 1) ^ 2 ≠ 0 := by
          simpa only [d, PiLp.sub_apply] using hd2.ne'
        field_simp [hd2']; ring
      have hs_eq : s = (1 - t) * φ u₂ + t * φ v₂ := by rw [← hφ_s, ← htx, hφ_x]
      have hmem_open2 : ∀ p, orient2D u₁ v₁ p = 0 →
          (min (φ u₂) (φ v₂) < φ p ∧ φ p < max (φ u₂) (φ v₂)) →
          p ∈ openSegment ℝ u₂ v₂ := by
        intro p hp ⟨hlo, hhi⟩
        have hne_φ : φ u₂ ≠ φ v₂ := by intro heq; simp [heq] at hlo hhi; linarith
        have hne_diff : φ v₂ - φ u₂ ≠ 0 := sub_ne_zero.mpr hne_φ.symm
        let α := (φ p - φ u₂) / (φ v₂ - φ u₂)
        have hα0 : 0 < α := by
          rcases lt_or_gt_of_ne hne_φ with hlt | hgt
          · rw [min_eq_left hlt.le] at hlo; exact div_pos (by linarith) (by linarith)
          · rw [max_eq_left hgt.le] at hhi; exact div_pos_of_neg_of_neg (by linarith) (by linarith)
        have hα1 : α < 1 := by
          rcases lt_or_gt_of_ne hne_φ with hlt | hgt
          · rw [max_eq_right hlt.le] at hhi; rw [div_lt_one (by linarith)]; linarith
          · rw [min_eq_right hgt.le] at hlo; rw [div_lt_one_of_neg (by linarith)]; linarith
        rw [openSegment_eq_image_lineMap]
        refine ⟨α, ⟨hα0, hα1⟩, ?_⟩
        rw [hφ_on u₂ hcol_u2, hφ_on v₂ hcol_v2, hφ_on p hp]
        apply eq_of_coord_eq <;>
        · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          α]
          field_simp [hne_diff]; ring
      have hφ_u1 : φ u₁ = 0 := by simp [φ]
      have hφ_v1 : φ v₁ = 1 := by
        have hd2' : (v₁ 0 - u₁ 0) ^ 2 + (v₁ 1 - u₁ 1) ^ 2 ≠ 0 := by
          simpa only [d, PiLp.sub_apply] using hd2.ne'
        simp only [φ, d, PiLp.sub_apply]; rw [← pow_two, ← pow_two, div_self hd2']
      rcases hφ_u2_out with hu2 | hu2 <;> rcases hφ_v2_out with hv2 | hv2
      · nlinarith
      · by_cases h0 : φ u₂ < 0
        · exact Set.disjoint_left.mp (hopen j)
            (hmem_open2 u₁ (orient2D_self_outer _ _)
              ⟨by rw [hφ_u1, min_eq_left (by linarith)]; exact h0,
               by rw [hφ_u1, max_eq_right (by linarith)]; linarith⟩)
            (Finset.mem_coe.mpr hu1_mem)
        · by_cases h1 : 1 < φ v₂
          · exact Set.disjoint_left.mp (hopen j)
              (hmem_open2 v₁ (orient2D_self_right _ _)
                ⟨by rw [hφ_v1, min_eq_left (by linarith)]; linarith,
                 by rw [hφ_v1, max_eq_right (by linarith)]; exact h1⟩)
              (Finset.mem_coe.mpr hv1_mem)
          · have hu2_0 : φ u₂ = 0 := le_antisymm hu2 (not_lt.mp h0)
            have heq : u₂ = u₁ := by
              rw [hφ_on u₂ hcol_u2, hu2_0, AffineMap.lineMap_apply_zero]
            rw [show u₁ = l[i.1] from polyOfList_apply l i,
              show u₂ = l[j.1] from polyOfList_apply l j] at heq
            exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq.symm))
      · by_cases h0 : φ v₂ < 0
        · exact Set.disjoint_left.mp (hopen j)
            (hmem_open2 u₁ (orient2D_self_outer _ _)
              ⟨by rw [hφ_u1, min_eq_right (by linarith)]; exact h0,
               by rw [hφ_u1, max_eq_left (by linarith)]; linarith⟩)
            (Finset.mem_coe.mpr hu1_mem)
        · by_cases h1 : 1 < φ u₂
          · exact Set.disjoint_left.mp (hopen j)
              (hmem_open2 v₁ (orient2D_self_right _ _)
                ⟨by rw [hφ_v1, min_eq_right (by linarith)]; linarith,
                 by rw [hφ_v1, max_eq_left (by linarith)]; exact h1⟩)
              (Finset.mem_coe.mpr hv1_mem)
          · have hu2_1 : φ u₂ = 1 := le_antisymm (not_lt.mp h1) hu2
            have hv2_0 : φ v₂ = 0 := le_antisymm hv2 (not_lt.mp h0)
            have heq1 : u₂ = v₁ := by rw [hφ_on u₂ hcol_u2, hu2_1, AffineMap.lineMap_apply_one]
            have heq2 : v₂ = u₁ := by rw [hφ_on v₂ hcol_v2, hv2_0, AffineMap.lineMap_apply_zero]
            rw [show u₂ = l[j.1] from polyOfList_apply l j,
              show v₁ = l[(finRotate l.length i).1] from polyOfList_apply l _] at heq1
            rw [show v₂ = l[(finRotate l.length j).1] from polyOfList_apply l _,
              show u₁ = l[i.1] from polyOfList_apply l i] at heq2
            have hj1 : j = finRotate l.length i :=
              Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq1)
            have hj2 : finRotate l.length j = i :=
              Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq2)
            rw [hj1] at hj2
            have hv := congrArg Fin.val hj2
            rw [finRotate_val_eq, finRotate_val_eq, Nat.mod_add_mod] at hv
            have hi : i.1 < (hullBoundaryCycle S).length := i.isLt
            dsimp only [l] at hv
            by_cases hlt2 : i.1 + 2 < (hullBoundaryCycle S).length
            · rw [Nat.mod_eq_of_lt hlt2] at hv; omega
            · rw [show i.1 + 2 = (i.1 + 2 - (hullBoundaryCycle S).length) +
                  (hullBoundaryCycle S).length by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · nlinarith
    have hx_end1 : x = u₁ ∨ x = v₁ := (mem_segment_iff_open_or_end.mp hxi).resolve_left hx_not_open1
    have hx_not_open2 : x ∉ openSegment ℝ u₂ v₂ := by
      intro hxopen
      rcases hx_end1 with rfl | rfl
      · exact Set.disjoint_left.mp (hopen j) hxopen (Finset.mem_coe.mpr hu1_mem)
      · exact Set.disjoint_left.mp (hopen j) hxopen (Finset.mem_coe.mpr hv1_mem)
    have hx_end2 : x = u₂ ∨ x = v₂ := (mem_segment_iff_open_or_end.mp hxj).resolve_left hx_not_open2
    exact ⟨hx_end1, hx_end2⟩
  exact isSimplePolygonSeq_iff.mpr ⟨hlen, hnd, hmem, (isSimplePolygonList_iff.mp hsimp).2.2, hopen⟩

/-- For non-collinear `S`, the boundary of `hullBoundaryCycle S` equals
`frontier (convexHull ℝ S)`, `polygonFilledHull (hullBoundaryCycle S) = convexHull ℝ S`, and
`hullBoundaryCycle S` is a surrounding polygon of `S`. -/
theorem polygonFilledHull_hullBoundaryCycle {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnc : ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) :
    (polyOfList (hullBoundaryCycle S)).boundary ℝ =
      frontier (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) ∧
    polygonFilledHull (hullBoundaryCycle S) =
      convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) ∧
    IsSurroundingPolygonSeq S (hullBoundaryCycle S) := by
  let l := hullBoundaryCycle S
  have hsimp := isSimplePolygonSeq_hullBoundaryCycle hnc
  rcases isSimplePolygonSeq_iff.mp hsimp with ⟨hlen, _, hmem, _, _⟩
  have hbd_sub : (polyOfList l).boundary ℝ ⊆
      frontier (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) := by
    intro x hx
    simp only [Polygon.boundary, Set.mem_iUnion, polyOfList_edgeSet_eq_segment] at hx
    rcases hx with ⟨i, hi⟩
    exact (hullBoundaryCycle_edge_spec hnc i).2.1 hi
  set o := (exists_mem_interior_convexHull_of_not_collinear hnc).choose
  have ho : o ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (exists_mem_interior_convexHull_of_not_collinear hnc).choose_spec
  have hKcl : IsClosed (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (isCompact_convexHull_finset S).isClosed
  have hint_conn : IsPreconnected
      (interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))) :=
    (convex_convexHull ℝ _).interior.isPreconnected
  have hint_disj : Disjoint
      (interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))))
      ((polyOfList l).boundary ℝ) := by
    rw [Set.disjoint_left]; intro x hx1 hx2; exact (hbd_sub hx2).2 hx1
  have hne_l : l ≠ [] := fun h ↦ by
    have h' : hullBoundaryCycle S = [] := h
    rw [h'] at hlen; simp at hlen
  have hpoly_int_sub : polygonInterior l ⊆
      interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) :=
    interior_maximal
      ((polygonInterior_subset_polygonFilledHull l).trans
        (polygonFilledHull_subset_convexHull hne_l hmem))
      hsimp.toSimplePolygonList.isOpen_polygonInterior
  obtain ⟨p₀, hp₀⟩ := hsimp.toSimplePolygonList.nonempty_polygonInterior
  have hint_sub_filled :
      interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) ⊆ polygonFilledHull l := by
    have hpreC : IsPreconnected
        (toComplex '' interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))) :=
      hint_conn.image _ toComplex.continuous.continuousOn
    have hdisjC : Disjoint
        (toComplex '' interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))))
        (toComplex '' (polyOfList l).boundary ℝ) :=
      Set.disjoint_image_of_injective toComplex.injective hint_disj
    have hneC : (toComplex '' interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) ∩
        TauCeti.filledHull (toComplex '' (polyOfList l).boundary ℝ)).Nonempty :=
      ⟨toComplex p₀, ⟨p₀, hpoly_int_sub hp₀, rfl⟩,
        mem_polygonFilledHull_iff.mp (mem_polygonInterior_iff.mp hp₀).1⟩
    have hsubC := hpreC.subset_filledHull hdisjC hneC
    intro x hx
    exact mem_polygonFilledHull_iff.mpr (hsubC ⟨x, hx, rfl⟩)
  have hK_eq_cl : convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) =
      closure (interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))) := by
    refine Subset.antisymm ?_ (closure_minimal interior_subset hKcl)
    intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_cases hxo : x = o
    · exact ⟨o, ho, by simpa [hxo] using hε⟩
    · have hd : 0 < dist x o := dist_pos.mpr hxo
      have hs : 0 < min (1 / 2) (ε / (2 * dist x o)) := lt_min (by norm_num) (by positivity)
      have hs1 : min (1 / 2) (ε / (2 * dist x o)) < 1 :=
        lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      let y := AffineMap.lineMap x o (min (1 / 2) (ε / (2 * dist x o)))
      have hy_open : y ∈ openSegment ℝ o x := by
        rw [openSegment_symm, openSegment_eq_image_lineMap]
        exact ⟨_, ⟨hs, hs1⟩, rfl⟩
      refine ⟨y, openSegment_interior_subset_interior (convex_convexHull ℝ _) ho hx hy_open, ?_⟩
      rw [dist_eq_norm]
      have hsub : x - y = min (1 / 2) (ε / (2 * dist x o)) • (x - o) := by
        apply eq_of_coord_eq <;>
        · simp only [y, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.sub_apply,
            PiLp.smul_apply, smul_eq_mul]; ring
      rw [hsub, norm_smul, Real.norm_of_nonneg hs.le, ← dist_eq_norm]
      calc min (1 / 2) (ε / (2 * dist x o)) * dist x o
          ≤ (ε / (2 * dist x o)) * dist x o :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hd.le
        _ = ε / 2 := by field_simp [hd.ne']
        _ < ε := half_lt_self hε
  have hfilled_eq : polygonFilledHull l =
      convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) :=
    Subset.antisymm
      (polygonFilledHull_subset_convexHull hne_l hmem)
      (hK_eq_cl ▸ closure_minimal hint_sub_filled
        hsimp.toSimplePolygonList.isClosed_polygonFilledHull)
  have hfr_sub : frontier (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) ⊆
      (polyOfList l).boundary ℝ := by
    intro x hx
    have hcl_x : x ∈ polygonFilledHull l := hfilled_eq.symm ▸ (hKcl.closure_eq ▸ hx.1)
    have hnot_int : x ∉ polygonInterior l := fun h ↦ hx.2 (hpoly_int_sub h)
    by_contra hnot_bd
    exact hnot_int (mem_polygonInterior_iff.mpr ⟨hcl_x, hnot_bd⟩)
  refine ⟨Subset.antisymm hbd_sub hfr_sub, hfilled_eq,
    isSurroundingPolygonSeq_iff.mpr ⟨hsimp, hfilled_eq.symm ▸ subset_convexHull ℝ _⟩⟩

end Papers.arxiv_2303_00147
