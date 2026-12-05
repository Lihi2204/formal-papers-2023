module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madeline Bumpus, Xufeng Caesar Dai, Auguste
   H. Gezalyan, Sam Munoz, Renita Santhoshkumar, Songyu Ye, David M. Mount, "Analysis of Dynamic
   Voronoi Diagrams in the Hilbert Metric", arXiv:2304.02745, https://arxiv.org/abs/2304.02745.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2304_02745.TwoDBisectors
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Convex.Combination
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Empty Quadrilateral Zones and Dynamic Hilbert Voronoi Cells (`arXiv:2304.02745`)

Formalizes Lemma `lem: voronoi vertex` (`main.tex:411-425`) and the dynamic insertion identity
(`main.tex:439`) of Bumpus et al., *"Analysis of Dynamic Voronoi Diagrams in the Hilbert Metric"*
(`arXiv:2304.02745`).

## Main results

- `voronoiZoneClosed` and `voronoiZoneOpen`: pairwise vanishing-point wedge intersection between
  two interior sites `s` and `t`.
- `voronoiVertex_empty_quadrilateral_zone`: proves that for any convex polygon `P` and any two
  interior sites `s, t` in general position (`P.SitesInGeneralPosition s t`),
  `voronoiZoneClosed P s t` is a strictly convex quadrilateral `convexHull ℝ {s, vPos, t, vNeg}`
  inside `P.strictInt` (no three vertices collinear), whose interior `Z = voronoiZoneOpen P s t`
  contains `openSegment ℝ s t`, has positive 2D Lebesgue measure `0 < MeasureTheory.volume Z`,
  and satisfies `hilbertDist P.toFullConvexBody c r < ρ` for every closed Hilbert ball containing
  `s` and `t` (so no Hilbert ball boundary passes through `r, s, t`).
- `voronoiVertex_generalPosition_witness`: joint non-vacuity witness on `unitSquarePolygon`.
- `hilbertVoronoiCell_insert`: dynamic Voronoi insertion update identity (`main.tex:439`).
-/

public section

open scoped InnerProductSpace Matrix
open EuclideanGeometry

namespace Papers.arxiv_2304_02745

section VoronoiVertexEmptyZone

/-- The closed vanishing-wedge intersection zone $Z_{\mathrm{closed}}(s, t)$ between two sites
`s` and `t` of a convex polygon `P` (`main.tex:416-418`): the intersection of the closed angular
wedges between rays $O_{i,j} s$ and $O_{i,j} t$ over all pairs of distinct edges `i ≠ j`. -/
def voronoiZoneClosed (P : ConvexPolygon) (s t : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∀ i j : Fin P.numEdges, i ≠ j →
    min (lineEval (P.lines j) s / lineEval (P.lines i) s)
        (lineEval (P.lines j) t / lineEval (P.lines i) t) * lineEval (P.lines i) p ≤
      lineEval (P.lines j) p ∧
    lineEval (P.lines j) p ≤
      max (lineEval (P.lines j) s / lineEval (P.lines i) s)
          (lineEval (P.lines j) t / lineEval (P.lines i) t) * lineEval (P.lines i) p}

/-- Membership characterization for `voronoiZoneClosed`. -/
theorem mem_voronoiZoneClosed_iff {P : ConvexPolygon} {s t p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ voronoiZoneClosed P s t ↔
      ∀ i j : Fin P.numEdges, i ≠ j →
        min (lineEval (P.lines j) s / lineEval (P.lines i) s)
            (lineEval (P.lines j) t / lineEval (P.lines i) t) * lineEval (P.lines i) p ≤
          lineEval (P.lines j) p ∧
        lineEval (P.lines j) p ≤
          max (lineEval (P.lines j) s / lineEval (P.lines i) s)
              (lineEval (P.lines j) t / lineEval (P.lines i) t) * lineEval (P.lines i) p := by
  exact Iff.rfl

/-- The open vanishing-wedge intersection zone $Z^\circ(s, t)$ between two sites `s` and `t` of
a convex polygon `P` (`main.tex:411-425`). -/
def voronoiZoneOpen (P : ConvexPolygon) (s t : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p ∈ P.strictInt ∧ ∀ i j : Fin P.numEdges, i ≠ j →
    min (lineEval (P.lines j) s / lineEval (P.lines i) s)
        (lineEval (P.lines j) t / lineEval (P.lines i) t) * lineEval (P.lines i) p <
      lineEval (P.lines j) p ∧
    lineEval (P.lines j) p <
      max (lineEval (P.lines j) s / lineEval (P.lines i) s)
          (lineEval (P.lines j) t / lineEval (P.lines i) t) * lineEval (P.lines i) p}

/-- Membership characterization for `voronoiZoneOpen`. -/
theorem mem_voronoiZoneOpen_iff {P : ConvexPolygon} {s t p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ voronoiZoneOpen P s t ↔
      p ∈ P.strictInt ∧ ∀ i j : Fin P.numEdges, i ≠ j →
        min (lineEval (P.lines j) s / lineEval (P.lines i) s)
            (lineEval (P.lines j) t / lineEval (P.lines i) t) * lineEval (P.lines i) p <
          lineEval (P.lines j) p ∧
        lineEval (P.lines j) p <
          max (lineEval (P.lines j) s / lineEval (P.lines i) s)
              (lineEval (P.lines j) t / lineEval (P.lines i) t) * lineEval (P.lines i) p := by
  exact Iff.rfl

/-- `voronoiZoneClosed P s t` is convex. -/
theorem convex_voronoiZoneClosed (P : ConvexPolygon) (s t : EuclideanSpace ℝ (Fin 2)) :
    Convex ℝ (voronoiZoneClosed P s t) := by
  intro p hp q hq a b ha hb hab
  rw [mem_voronoiZoneClosed_iff] at hp hq ⊢
  intro i j hij
  obtain ⟨hp1, hp2⟩ := hp i j hij
  obtain ⟨hq1, hq2⟩ := hq i j hij
  have h1 : lineEval (P.lines i) (a • p + b • q) =
      a * lineEval (P.lines i) p + b * lineEval (P.lines i) q := by
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq, add_comm, lineEval_affine_combo]; ring
  have h2 : lineEval (P.lines j) (a • p + b • q) =
      a * lineEval (P.lines j) p + b * lineEval (P.lines j) q := by
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq, add_comm, lineEval_affine_combo]; ring
  rw [h1, h2]
  constructor <;> nlinarith

/-- For interior sites `s, t ∈ P.strictInt`, `voronoiZoneClosed P s t` lies strictly inside
`P.strictInt` (in particular it is bounded). -/
theorem voronoiZoneClosed_subset_strictInt (P : ConvexPolygon)
    {s t : EuclideanSpace ℝ (Fin 2)} (hs : s ∈ P.strictInt) (ht : t ∈ P.strictInt) :
    voronoiZoneClosed P s t ⊆ P.strictInt := by
  have hs' := ConvexPolygon.mem_strictInt_iff.mp hs
  have ht' := ConvexPolygon.mem_strictInt_iff.mp ht
  have hs_mem : s ∈ voronoiZoneClosed P s t := by
    rw [mem_voronoiZoneClosed_iff]
    intro i j _
    have hle : min (lineEval (P.lines j) s / lineEval (P.lines i) s)
        (lineEval (P.lines j) t / lineEval (P.lines i) t) ≤
        lineEval (P.lines j) s / lineEval (P.lines i) s := min_le_left _ _
    have hge : lineEval (P.lines j) s / lineEval (P.lines i) s ≤
        max (lineEval (P.lines j) s / lineEval (P.lines i) s)
            (lineEval (P.lines j) t / lineEval (P.lines i) t) := le_max_left _ _
    constructor
    · calc min _ _ * lineEval (P.lines i) s
          ≤ (lineEval (P.lines j) s / lineEval (P.lines i) s) * lineEval (P.lines i) s :=
            mul_le_mul_of_nonneg_right hle (hs' i).le
        _ = lineEval (P.lines j) s := div_mul_cancel₀ _ (hs' i).ne'
    · calc lineEval (P.lines j) s
          = (lineEval (P.lines j) s / lineEval (P.lines i) s) * lineEval (P.lines i) s :=
            (div_mul_cancel₀ _ (hs' i).ne').symm
        _ ≤ max _ _ * lineEval (P.lines i) s := mul_le_mul_of_nonneg_right hge (hs' i).le
  have hno_fr : ∀ q ∈ voronoiZoneClosed P s t, q ∉ frontier P.carrier := by
    intro q hq hq_fr
    obtain ⟨k, hk_edge⟩ := P.exists_edge_of_mem_frontier hq_fr
    obtain ⟨hq_car, hk0⟩ := ConvexPolygon.mem_edge_iff.mp hk_edge
    have hex_j : ∃ j : Fin P.numEdges, j ≠ k ∧ 0 < lineEval (P.lines j) q := by
      have h3 := P.three_le
      let i0 : Fin P.numEdges := ⟨0, by omega⟩
      let i1 : Fin P.numEdges := ⟨1, by omega⟩
      let i2 : Fin P.numEdges := ⟨2, by omega⟩
      have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
      have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
      have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
      by_contra hall
      push Not at hall
      have hq_ge := ConvexPolygon.mem_carrier_iff.mp hq_car
      have hzero_all : ∀ j : Fin P.numEdges, lineEval (P.lines j) q = 0 := fun j ↦
        if hjk : j = k then hjk ▸ hk0 else le_antisymm (hall j hjk) (hq_ge j)
      apply P.det_triple_lines_ne_zero h01 h02 h12
      exact det_eq_zero_of_concurrent_affine
        (by rw [← lineEval_eq_dotProduct_affineToProj]; exact hzero_all i0)
        (by rw [← lineEval_eq_dotProduct_affineToProj]; exact hzero_all i1)
        (by rw [← lineEval_eq_dotProduct_affineToProj]; exact hzero_all i2)
    obtain ⟨j, hjk, hj_pos⟩ := hex_j
    have hle := (mem_voronoiZoneClosed_iff.mp hq k j hjk.symm).2
    rw [hk0, mul_zero] at hle
    linarith
  intro p hp
  by_contra hp_not
  by_cases hp_car : p ∈ P.carrier
  · apply hno_fr p hp
    rw [frontier, P.isClosed_carrier.closure_eq, P.interior_carrier_eq_strictInt]
    exact ⟨hp_car, hp_not⟩
  · have hsp : s ≠ p := fun h ↦ hp_not (h ▸ hs)
    have hs_int' : s ∈ P.toFullConvexBody.int := by rwa [P.toFullConvexBody_int]
    set r := rayExitTime P.toFullConvexBody s p
    have hr_pos : 0 < r := by
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
        (mem_interior_iff_mem_nhds.mp ((FullConvexBody.mem_int_iff).mp hs_int'))
      have hnorm : 0 < ‖p - s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hsp.symm)
      let δ : ℝ := (ε / 2) / ‖p - s‖
      have hδ : 0 < δ := div_pos (half_pos hε) hnorm
      have hmem : s + δ • (p - s) ∈ P.toFullConvexBody.toSet := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hδ.le, show δ * ‖p - s‖ = ε / 2 from div_mul_cancel₀ _ hnorm.ne']
        linarith
      have hle : δ ≤ r := by
        change δ ≤ rayExitTime P.toFullConvexBody s p
        rw [rayExitTime_eq_sSup]
        exact le_csSup (bddAbove_raySet P.toFullConvexBody hsp) ⟨hδ.le, hmem⟩
      linarith
    have hr_lt1 : r < 1 := by
      by_contra hge; push Not at hge
      rcases hge.lt_or_eq with hlt | heq
      · have h1 := mem_int_of_lt_rayExitTime P.toFullConvexBody hs_int' hsp zero_le_one hlt
        rw [one_smul, add_sub_cancel, P.toFullConvexBody_int] at h1
        exact hp_not h1
      · have hmem := rayExitPoint_mem P.toFullConvexBody hs_int' hsp
        rw [rayExitPoint_eq_add_smul, show rayExitTime P.toFullConvexBody s p = 1 from heq.symm,
          one_smul, add_sub_cancel, P.toFullConvexBody_toSet] at hmem
        exact hp_car hmem
    let q := rayExitPoint P.toFullConvexBody s p
    have hq_combo : q = (1 - r) • s + r • p := by
      simp only [q, r, rayExitPoint_eq_add_smul]; module
    have hq_zone : q ∈ voronoiZoneClosed P s t := by
      rw [hq_combo]
      exact convex_voronoiZoneClosed P s t hs_mem hp (by linarith) hr_pos.le (by ring)
    have hq_fr : q ∈ frontier P.carrier := by
      rw [frontier, P.isClosed_carrier.closure_eq, P.interior_carrier_eq_strictInt]
      refine ⟨by simpa [P.toFullConvexBody_toSet] using
        rayExitPoint_mem P.toFullConvexBody hs_int' hsp, fun hint ↦ ?_⟩
      rw [← P.toFullConvexBody_int, FullConvexBody.mem_int_iff] at hint
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
      have hnorm : 0 < ‖p - s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hsp.symm)
      let δ : ℝ := (ε / 2) / ‖p - s‖
      have hδ : 0 < δ := div_pos (half_pos hε) hnorm
      have hmem : s + (r + δ) • (p - s) ∈ P.toFullConvexBody.toSet := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm,
          show s + (r + δ) • (p - s) - q = δ • (p - s) by
            simp only [q, r, rayExitPoint_eq_add_smul]; module,
          norm_smul, Real.norm_of_nonneg hδ.le,
          show δ * ‖p - s‖ = ε / 2 from div_mul_cancel₀ _ hnorm.ne']
        linarith
      exact not_mem_of_gt_rayExitTime P.toFullConvexBody hsp (by linarith) (by linarith) hmem
    exact hno_fr q hq_zone hq_fr

/-- Core Hilbert-ball exclusion property of `voronoiZoneOpen` (`main.tex:411, 423-424`): for any
sites `s, t ∈ P.strictInt` (`s ≠ t`), any point `r ∈ voronoiZoneOpen P s t`, any center
`c ∈ P.strictInt`, and any radius `ρ : ℝ`, if both `s` and `t` lie in the closed Hilbert ball
`hilbertClosedBall P.toFullConvexBody c ρ`, then `r` lies STRICTLY inside the open Hilbert ball
(`hilbertDist P.toFullConvexBody c r < ρ`), so no Hilbert ball boundary passes through `r, s, t`. -/
theorem voronoiZoneOpen_hilbertDist_lt (P : ConvexPolygon)
    {s t : EuclideanSpace ℝ (Fin 2)} (hs : s ∈ P.strictInt) (ht : t ∈ P.strictInt)
    (hst : s ≠ t) {r : EuclideanSpace ℝ (Fin 2)} (hr : r ∈ voronoiZoneOpen P s t)
    {c : EuclideanSpace ℝ (Fin 2)} (hc : c ∈ P.strictInt) {ρ : ℝ}
    (hs_ball : s ∈ hilbertClosedBall P.toFullConvexBody c ρ)
    (ht_ball : t ∈ hilbertClosedBall P.toFullConvexBody c ρ) :
    hilbertDist P.toFullConvexBody c r < ρ := by
  obtain ⟨hr_int, hr_ineq⟩ := mem_voronoiZoneOpen_iff.mp hr
  have hs_le : hilbertDist P.toFullConvexBody c s ≤ ρ :=
    (mem_hilbertClosedBall_iff.mp hs_ball).2
  have ht_le : hilbertDist P.toFullConvexBody c t ≤ ρ :=
    (mem_hilbertClosedBall_iff.mp ht_ball).2
  have hs_int' : s ∈ P.toFullConvexBody.int := by rwa [P.toFullConvexBody_int]
  have ht_int' : t ∈ P.toFullConvexBody.int := by rwa [P.toFullConvexBody_int]
  have hc_int' : c ∈ P.toFullConvexBody.int := by rwa [P.toFullConvexBody_int]
  have hρ_pos : 0 < ρ := by
    have hst_pos : 0 < hilbertDist P.toFullConvexBody s t :=
      hilbertDist_pos P.toFullConvexBody hs_int' ht_int' hst
    have htri := hilbertDist_triangle P.toFullConvexBody hs_int' hc_int' ht_int'
    rw [hilbertDist_comm P.toFullConvexBody hs_int' hc_int'] at htri
    linarith
  have hc' := ConvexPolygon.mem_strictInt_iff.mp hc
  have hr' := ConvexPolygon.mem_strictInt_iff.mp hr_int
  have hs' := ConvexPolygon.mem_strictInt_iff.mp hs
  have ht' := ConvexPolygon.mem_strictInt_iff.mp ht
  have hexp_lt : Real.exp (2 * hilbertDist P.toFullConvexBody c r) < Real.exp (2 * ρ) := by
    rw [P.exp_two_hilbertDist_eq_sup hc hr_int]
    have h0_lt : 0 < P.numEdges := by have := P.three_le; omega
    have hne : (Finset.univ : Finset (Fin P.numEdges)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, h0_lt⟩⟩
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne
      (fun k : Fin P.numEdges ↦ lineEval (P.lines k) c / lineEval (P.lines k) r)
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' hne
      (fun k : Fin P.numEdges ↦ lineEval (P.lines k) r / lineEval (P.lines k) c)
    rw [hi, hj]
    by_cases hij : i = j
    · subst hij
      have hprod1 : (lineEval (P.lines i) c / lineEval (P.lines i) r) *
          (lineEval (P.lines i) r / lineEval (P.lines i) c) = 1 := by
        field_simp [(hc' i).ne', (hr' i).ne']
      rw [hprod1]
      exact Real.one_lt_exp_iff.mpr (by linarith)
    · have hlt_max : lineEval (P.lines j) r / lineEval (P.lines i) r <
          max (lineEval (P.lines j) s / lineEval (P.lines i) s)
              (lineEval (P.lines j) t / lineEval (P.lines i) t) := by
        rw [div_lt_iff₀ (hr' i)]
        exact (hr_ineq i j hij).2
      have hrearr : (lineEval (P.lines i) c / lineEval (P.lines i) r) *
            (lineEval (P.lines j) r / lineEval (P.lines j) c) =
          (lineEval (P.lines i) c / lineEval (P.lines j) c) *
            (lineEval (P.lines j) r / lineEval (P.lines i) r) := by
        ring
      rw [hrearr]
      rcases le_total (lineEval (P.lines j) s / lineEval (P.lines i) s)
          (lineEval (P.lines j) t / lineEval (P.lines i) t) with hle | hle
      · rw [max_eq_right hle] at hlt_max
        calc (lineEval (P.lines i) c / lineEval (P.lines j) c) *
              (lineEval (P.lines j) r / lineEval (P.lines i) r)
            < (lineEval (P.lines i) c / lineEval (P.lines j) c) *
                (lineEval (P.lines j) t / lineEval (P.lines i) t) :=
              mul_lt_mul_of_pos_left hlt_max (div_pos (hc' i) (hc' j))
          _ = (lineEval (P.lines i) c * lineEval (P.lines j) t) /
                (lineEval (P.lines i) t * lineEval (P.lines j) c) := by ring
          _ ≤ Real.exp (2 * hilbertDist P.toFullConvexBody c t) :=
              P.pair_ratio_le_exp_two_hilbertDist hc ht i j
          _ ≤ Real.exp (2 * ρ) := Real.exp_le_exp.mpr (by linarith)
      · rw [max_eq_left hle] at hlt_max
        calc (lineEval (P.lines i) c / lineEval (P.lines j) c) *
              (lineEval (P.lines j) r / lineEval (P.lines i) r)
            < (lineEval (P.lines i) c / lineEval (P.lines j) c) *
                (lineEval (P.lines j) s / lineEval (P.lines i) s) :=
              mul_lt_mul_of_pos_left hlt_max (div_pos (hc' i) (hc' j))
          _ = (lineEval (P.lines i) c * lineEval (P.lines j) s) /
                (lineEval (P.lines i) s * lineEval (P.lines j) c) := by ring
          _ ≤ Real.exp (2 * hilbertDist P.toFullConvexBody c s) :=
              P.pair_ratio_le_exp_two_hilbertDist hc hs i j
          _ ≤ Real.exp (2 * ρ) := Real.exp_le_exp.mpr (by linarith)
  have h2 := Real.exp_lt_exp.mp hexp_lt
  linarith

/-- Two points in the plane whose polygon edge-line evaluations are proportional at an interior
point `s ∈ P.strictInt` must coincide, because any three distinct edge lines of `P` are linearly
independent. -/
private lemma eq_of_lineEval_proportional (P : ConvexPolygon) {s q : EuclideanSpace ℝ (Fin 2)}
    (hprop : ∀ j : Fin P.numEdges,
      lineEval (P.lines j) q = (lineEval (P.lines ⟨0, by have := P.three_le; omega⟩) q /
        lineEval (P.lines ⟨0, by have := P.three_le; omega⟩) s) * lineEval (P.lines j) s) :
    q = s := by
  have h3 := P.three_le
  let i0 : Fin P.numEdges := ⟨0, by omega⟩
  let i1 : Fin P.numEdges := ⟨1, by omega⟩
  let i2 : Fin P.numEdges := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![P.lines i0, P.lines i1, P.lines i2]
  have hMdet : M.det ≠ 0 := P.det_triple_lines_ne_zero h01 h02 h12
  let lam : ℝ := lineEval (P.lines i0) q / lineEval (P.lines i0) s
  have hmul0 : M.mulVec (affineToProj q - lam • affineToProj s) = 0 := by
    ext k; fin_cases k
    · change dotProduct (P.lines i0) (affineToProj q - lam • affineToProj s) = 0
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, ← lineEval_eq_dotProduct_affineToProj,
        ← lineEval_eq_dotProduct_affineToProj, hprop i0]; ring
    · change dotProduct (P.lines i1) (affineToProj q - lam • affineToProj s) = 0
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, ← lineEval_eq_dotProduct_affineToProj,
        ← lineEval_eq_dotProduct_affineToProj, hprop i1]; ring
    · change dotProduct (P.lines i2) (affineToProj q - lam • affineToProj s) = 0
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, ← lineEval_eq_dotProduct_affineToProj,
        ← lineEval_eq_dotProduct_affineToProj, hprop i2]; ring
  have hv0 : affineToProj q - lam • affineToProj s = 0 := by
    have := congrArg M⁻¹.mulVec hmul0
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hMdet),
      Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact this
  have hlam1 : lam = 1 := by
    have := congrFun hv0 2
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, affineToProj_two] at this
    linarith
  rw [hlam1, one_smul, sub_eq_zero] at hv0
  exact affineToProj_injective hv0

/-- Orthogonal frame decomposition and half-plane slope parameters for the closed and open
Voronoi empty-ball zones of two general-position interior sites `s, t`. -/
private lemma voronoiZone_quad_params (P : ConvexPolygon)
    {s t : EuclideanSpace ℝ (Fin 2)} (hs : s ∈ P.strictInt) (ht : t ∈ P.strictInt)
    (hgp : P.SitesInGeneralPosition s t) :
    let u : EuclideanSpace ℝ (Fin 2) := t - s
    let n : EuclideanSpace ℝ (Fin 2) := pt2 (-(u 1)) (u 0)
    ∃ aPos bPos aNeg bNeg : ℝ,
      0 < aPos + bPos ∧ 0 < aNeg + bNeg ∧ 0 < aPos + aNeg ∧ 0 < bPos + bNeg ∧
      (∀ p : EuclideanSpace ℝ (Fin 2), ∃ a b : ℝ, p = s + a • u + b • n) ∧
      (∀ a b : ℝ, s + a • u + b • n ∈ voronoiZoneClosed P s t ↔
        (0 ≤ b → aPos * b ≤ a ∧ bPos * b ≤ 1 - a) ∧
        (b ≤ 0 → aNeg * (-b) ≤ a ∧ bNeg * (-b) ≤ 1 - a)) ∧
      IsOpen (voronoiZoneOpen P s t) ∧
      voronoiZoneOpen P s t = interior (voronoiZoneClosed P s t) ∧
      openSegment ℝ s t ⊆ voronoiZoneOpen P s t := by
  intro u n
  obtain ⟨hst, hnovan⟩ := (ConvexPolygon.sitesInGeneralPosition_iff P s t).mp hgp
  have hs' := ConvexPolygon.mem_strictInt_iff.mp hs
  have ht' := ConvexPolygon.mem_strictInt_iff.mp ht
  have hu_ne : u ≠ 0 := sub_ne_zero.mpr hst.symm
  let D : ℝ := ‖u‖ ^ 2
  have hD_pos : 0 < D := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
  have hD_eq : D = u 0 ^ 2 + u 1 ^ 2 := by
    simp only [D, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  let αCoord : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦
    ((p 0 - s 0) * u 0 + (p 1 - s 1) * u 1) / D
  let βCoord : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦
    (-(p 0 - s 0) * u 1 + (p 1 - s 1) * u 0) / D
  have hdecomp : ∀ p : EuclideanSpace ℝ (Fin 2), p = s + αCoord p • u + βCoord p • n := by
    intro p
    ext k; fin_cases k
    · change p 0 = (s + αCoord p • u + βCoord p • n) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, αCoord, βCoord, n, pt2_zero]
      field_simp [hD_pos.ne']
      rw [hD_eq]; ring
    · change p 1 = (s + αCoord p • u + βCoord p • n) 1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, αCoord, βCoord, n, pt2_one]
      field_simp [hD_pos.ne']
      rw [hD_eq]; ring
  have hcoord_of : ∀ a b : ℝ,
      αCoord (s + a • u + b • n) = a ∧ βCoord (s + a • u + b • n) = b := by
    intro a b
    constructor
    · simp only [αCoord, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, n, pt2_zero, pt2_one]
      rw [div_eq_iff hD_pos.ne', hD_eq]; ring
    · simp only [βCoord, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, n, pt2_zero, pt2_one]
      rw [div_eq_iff hD_pos.ne', hD_eq]; ring
  let pairFinset : Finset (Fin P.numEdges × Fin P.numEdges) :=
    Finset.univ.filter fun ij ↦ ij.1 ≠ ij.2
  have hpair_ne : pairFinset.Nonempty := by
    have h3 := P.three_le
    exact ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.ext_iff]⟩⟩
  let φs : Fin P.numEdges → Fin P.numEdges → EuclideanSpace ℝ (Fin 2) → ℝ := fun i j p ↦
    lineEval (P.lines i) s * lineEval (P.lines j) p -
      lineEval (P.lines j) s * lineEval (P.lines i) p
  let φt : Fin P.numEdges → Fin P.numEdges → EuclideanSpace ℝ (Fin 2) → ℝ := fun i j p ↦
    lineEval (P.lines i) t * lineEval (P.lines j) p -
      lineEval (P.lines j) t * lineEval (P.lines i) p
  have hφs_t_ne : ∀ i j : Fin P.numEdges, i ≠ j → φs i j t ≠ 0 := by
    intro i j hij h0
    apply hnovan i j hij
    rw [ConvexPolygon.onVanishingLine_iff]
    simp only [φs] at h0
    linarith
  have hφt_s_ne : ∀ i j : Fin P.numEdges, i ≠ j → φt i j s ≠ 0 := by
    intro i j hij h0
    apply hnovan i j hij
    rw [ConvexPolygon.onVanishingLine_iff]
    simp only [φt] at h0
    linarith
  let fFun : Fin P.numEdges → Fin P.numEdges → EuclideanSpace ℝ (Fin 2) → ℝ := fun i j p ↦
    φs i j p / φs i j t
  let gFun : Fin P.numEdges → Fin P.numEdges → EuclideanSpace ℝ (Fin 2) → ℝ := fun i j p ↦
    φt i j p / φt i j s
  let cCoeff : Fin P.numEdges × Fin P.numEdges → ℝ := fun ij ↦ fFun ij.1 ij.2 (s + n)
  let dCoeff : Fin P.numEdges × Fin P.numEdges → ℝ := fun ij ↦ gFun ij.1 ij.2 (t + n)
  have hf_coord : ∀ i j : Fin P.numEdges, i ≠ j → ∀ a b : ℝ,
      fFun i j (s + a • u + b • n) = a + cCoeff (i, j) * b := by
    intro i j hij a b
    have hden := hφs_t_ne i j hij
    simp only [φs] at hden
    simp only [fFun, cCoeff, φs]
    have hlin : ∀ l : Fin 3 → ℝ,
        lineEval l (s + a • u + b • n) =
          lineEval l s + a * (lineEval l t - lineEval l s) +
            b * (lineEval l (s + n) - lineEval l s) := by
      intro l
      rw [lineEval_eq, lineEval_eq, lineEval_eq, lineEval_eq]
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, u]
      ring
    rw [hlin (P.lines i), hlin (P.lines j)]
    field_simp [hden]
    ring
  have hg_coord : ∀ i j : Fin P.numEdges, i ≠ j → ∀ a b : ℝ,
      gFun i j (s + a • u + b • n) = (1 - a) + dCoeff (i, j) * b := by
    intro i j hij a b
    have hden := hφt_s_ne i j hij
    simp only [φt] at hden
    simp only [gFun, dCoeff, φt]
    have hlin : ∀ l : Fin 3 → ℝ,
        lineEval l (s + a • u + b • n) =
          lineEval l t + (1 - a) * (lineEval l s - lineEval l t) +
            b * (lineEval l (t + n) - lineEval l t) := by
      intro l
      rw [lineEval_eq, lineEval_eq, lineEval_eq, lineEval_eq]
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, u]
      ring
    rw [hlin (P.lines i), hlin (P.lines j)]
    field_simp [hden]
    ring
  have hzone_fg : ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ voronoiZoneClosed P s t ↔
        ∀ i j : Fin P.numEdges, i ≠ j → 0 ≤ fFun i j p ∧ 0 ≤ gFun i j p := by
    intro p
    rw [mem_voronoiZoneClosed_iff]
    refine forall₃_congr fun i j hij ↦ ?_
    have hsi := hs' i; have hti := ht' i
    have hφ_ne := hφs_t_ne i j hij
    have hφ_rel : φt i j s = -(φs i j t) := by simp only [φs, φt]; ring
    rcases lt_or_gt_of_ne hφ_ne with hneg | hpos
    · have hrat_lt : lineEval (P.lines j) t / lineEval (P.lines i) t <
          lineEval (P.lines j) s / lineEval (P.lines i) s := by
        rw [div_lt_div_iff₀ hti hsi]; simp only [φs] at hneg; linarith
      rw [min_eq_right hrat_lt.le, max_eq_left hrat_lt.le]
      have h1 : (lineEval (P.lines j) t / lineEval (P.lines i) t) * lineEval (P.lines i) p ≤
          lineEval (P.lines j) p ↔ 0 ≤ gFun i j p := by
        simp only [gFun, φt]
        rw [div_nonneg_iff]
        have hpos_den : 0 < φt i j s := by linarith
        have hmul : (lineEval (P.lines j) t / lineEval (P.lines i) t) * lineEval (P.lines i) p ≤
            lineEval (P.lines j) p ↔
            lineEval (P.lines j) t * lineEval (P.lines i) p ≤
              lineEval (P.lines i) t * lineEval (P.lines j) p := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hti]; constructor <;> intro h <;> linarith
        rw [hmul]
        constructor
        · intro h; left; exact ⟨by linarith, hpos_den.le⟩
        · rintro (⟨h, _⟩ | ⟨_, h⟩)
          · linarith
          · linarith
      have h2 : lineEval (P.lines j) p ≤
          (lineEval (P.lines j) s / lineEval (P.lines i) s) * lineEval (P.lines i) p ↔
          0 ≤ fFun i j p := by
        simp only [fFun, φs]
        rw [div_nonneg_iff]
        have hmul : lineEval (P.lines j) p ≤
            (lineEval (P.lines j) s / lineEval (P.lines i) s) * lineEval (P.lines i) p ↔
            lineEval (P.lines i) s * lineEval (P.lines j) p ≤
              lineEval (P.lines j) s * lineEval (P.lines i) p := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hsi]; constructor <;> intro h <;> linarith
        rw [hmul]
        constructor
        · intro h; right; exact ⟨by linarith, hneg.le⟩
        · rintro (⟨_, h⟩ | ⟨h, _⟩)
          · linarith
          · linarith
      tauto
    · have hrat_lt : lineEval (P.lines j) s / lineEval (P.lines i) s <
          lineEval (P.lines j) t / lineEval (P.lines i) t := by
        rw [div_lt_div_iff₀ hsi hti]; simp only [φs] at hpos; linarith
      rw [min_eq_left hrat_lt.le, max_eq_right hrat_lt.le]
      have h1 : (lineEval (P.lines j) s / lineEval (P.lines i) s) * lineEval (P.lines i) p ≤
          lineEval (P.lines j) p ↔ 0 ≤ fFun i j p := by
        simp only [fFun, φs]
        rw [div_nonneg_iff]
        have hmul : (lineEval (P.lines j) s / lineEval (P.lines i) s) * lineEval (P.lines i) p ≤
            lineEval (P.lines j) p ↔
            lineEval (P.lines j) s * lineEval (P.lines i) p ≤
              lineEval (P.lines i) s * lineEval (P.lines j) p := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hsi]; constructor <;> intro h <;> linarith
        rw [hmul]
        constructor
        · intro h; left; exact ⟨by linarith, hpos.le⟩
        · rintro (⟨h, _⟩ | ⟨_, h⟩)
          · linarith
          · linarith
      have h2 : lineEval (P.lines j) p ≤
          (lineEval (P.lines j) t / lineEval (P.lines i) t) * lineEval (P.lines i) p ↔
          0 ≤ gFun i j p := by
        simp only [gFun, φt]
        rw [div_nonneg_iff]
        have hneg_den : φt i j s < 0 := by linarith
        have hmul : lineEval (P.lines j) p ≤
            (lineEval (P.lines j) t / lineEval (P.lines i) t) * lineEval (P.lines i) p ↔
            lineEval (P.lines i) t * lineEval (P.lines j) p ≤
              lineEval (P.lines j) t * lineEval (P.lines i) p := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hti]; constructor <;> intro h <;> linarith
        rw [hmul]
        constructor
        · intro h; right; exact ⟨by linarith, hneg_den.le⟩
        · rintro (⟨_, h⟩ | ⟨h, _⟩)
          · linarith
          · linarith
      tauto
  have hopen_fg : ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ voronoiZoneOpen P s t ↔
        ∀ i j : Fin P.numEdges, i ≠ j → 0 < fFun i j p ∧ 0 < gFun i j p := by
    intro p
    rw [mem_voronoiZoneOpen_iff]
    constructor
    · rintro ⟨_, hlt⟩ i j hij
      have hsi := hs' i; have hti := ht' i
      have hφ_ne := hφs_t_ne i j hij
      have hφ_rel : φt i j s = -(φs i j t) := by simp only [φs, φt]; ring
      obtain ⟨hmin, hmax⟩ := hlt i j hij
      rcases lt_or_gt_of_ne hφ_ne with hneg | hpos
      · have hrat_lt : lineEval (P.lines j) t / lineEval (P.lines i) t <
            lineEval (P.lines j) s / lineEval (P.lines i) s := by
          rw [div_lt_div_iff₀ hti hsi]; simp only [φs] at hneg; linarith
        rw [min_eq_right hrat_lt.le] at hmin
        rw [max_eq_left hrat_lt.le] at hmax
        rw [div_mul_eq_mul_div, div_lt_iff₀ hti] at hmin
        rw [div_mul_eq_mul_div, lt_div_iff₀ hsi] at hmax
        exact ⟨div_pos_of_neg_of_neg (by simp only [φs]; linarith) hneg,
          div_pos (by simp only [φt]; linarith) (by linarith)⟩
      · have hrat_lt : lineEval (P.lines j) s / lineEval (P.lines i) s <
            lineEval (P.lines j) t / lineEval (P.lines i) t := by
          rw [div_lt_div_iff₀ hsi hti]; simp only [φs] at hpos; linarith
        rw [min_eq_left hrat_lt.le] at hmin
        rw [max_eq_right hrat_lt.le] at hmax
        rw [div_mul_eq_mul_div, div_lt_iff₀ hsi] at hmin
        rw [div_mul_eq_mul_div, lt_div_iff₀ hti] at hmax
        exact ⟨div_pos (by simp only [φs]; linarith) hpos,
          div_pos_of_neg_of_neg (by simp only [φt]; linarith) (by linarith)⟩
    · intro hpos_all
      have hp_cl : p ∈ voronoiZoneClosed P s t :=
        (hzone_fg p).mpr fun i j hij ↦ ⟨(hpos_all i j hij).1.le, (hpos_all i j hij).2.le⟩
      refine ⟨voronoiZoneClosed_subset_strictInt P hs ht hp_cl, fun i j hij ↦ ?_⟩
      obtain ⟨hf, hg⟩ := hpos_all i j hij
      have hsi := hs' i; have hti := ht' i
      have hφ_ne := hφs_t_ne i j hij
      have hφ_rel : φt i j s = -(φs i j t) := by simp only [φs, φt]; ring
      rcases lt_or_gt_of_ne hφ_ne with hneg | hpos
      · have hrat_lt : lineEval (P.lines j) t / lineEval (P.lines i) t <
            lineEval (P.lines j) s / lineEval (P.lines i) s := by
          rw [div_lt_div_iff₀ hti hsi]; simp only [φs] at hneg; linarith
        rw [min_eq_right hrat_lt.le, max_eq_left hrat_lt.le, div_mul_eq_mul_div,
          div_mul_eq_mul_div, div_lt_iff₀ hti, lt_div_iff₀ hsi]
        have hf_num : φs i j p < 0 := by
          rcases div_pos_iff.mp hf with ⟨_, h⟩ | ⟨h, _⟩
          · linarith
          · exact h
        have hg_num : 0 < φt i j p := by
          rcases div_pos_iff.mp hg with ⟨h, _⟩ | ⟨_, h⟩
          · exact h
          · linarith
        simp only [φs] at hf_num; simp only [φt] at hg_num
        constructor <;> linarith
      · have hrat_lt : lineEval (P.lines j) s / lineEval (P.lines i) s <
            lineEval (P.lines j) t / lineEval (P.lines i) t := by
          rw [div_lt_div_iff₀ hsi hti]; simp only [φs] at hpos; linarith
        rw [min_eq_left hrat_lt.le, max_eq_right hrat_lt.le, div_mul_eq_mul_div,
          div_mul_eq_mul_div, div_lt_iff₀ hsi, lt_div_iff₀ hti]
        have hf_num : 0 < φs i j p := by
          rcases div_pos_iff.mp hf with ⟨h, _⟩ | ⟨_, h⟩
          · exact h
          · linarith
        have hg_num : φt i j p < 0 := by
          rcases div_pos_iff.mp hg with ⟨_, h⟩ | ⟨h, _⟩
          · linarith
          · exact h
        simp only [φs] at hf_num; simp only [φt] at hg_num
        constructor <;> linarith
  let aPos : ℝ := pairFinset.sup' hpair_ne (fun ij ↦ -cCoeff ij)
  let bPos : ℝ := pairFinset.sup' hpair_ne (fun ij ↦ -dCoeff ij)
  let aNeg : ℝ := pairFinset.sup' hpair_ne (fun ij ↦ cCoeff ij)
  let bNeg : ℝ := pairFinset.sup' hpair_ne (fun ij ↦ dCoeff ij)
  have hzone_ab : ∀ a b : ℝ,
      s + a • u + b • n ∈ voronoiZoneClosed P s t ↔
        (0 ≤ b → aPos * b ≤ a ∧ bPos * b ≤ 1 - a) ∧
        (b ≤ 0 → aNeg * (-b) ≤ a ∧ bNeg * (-b) ≤ 1 - a) := by
    intro a b
    rw [hzone_fg]
    constructor
    · intro hall
      refine ⟨fun hb ↦ ⟨?_, ?_⟩, fun hb ↦ ⟨?_, ?_⟩⟩
      · obtain ⟨ij, hij, hmax⟩ := Finset.exists_mem_eq_sup' hpair_ne (fun ij ↦ -cCoeff ij)
        have hne : ij.1 ≠ ij.2 := (Finset.mem_filter.mp hij).2
        have h0 := (hall ij.1 ij.2 hne).1
        rw [hf_coord ij.1 ij.2 hne a b] at h0
        change pairFinset.sup' hpair_ne (fun ij ↦ -cCoeff ij) * b ≤ a
        rw [hmax]; linarith
      · obtain ⟨ij, hij, hmax⟩ := Finset.exists_mem_eq_sup' hpair_ne (fun ij ↦ -dCoeff ij)
        have hne : ij.1 ≠ ij.2 := (Finset.mem_filter.mp hij).2
        have h0 := (hall ij.1 ij.2 hne).2
        rw [hg_coord ij.1 ij.2 hne a b] at h0
        change pairFinset.sup' hpair_ne (fun ij ↦ -dCoeff ij) * b ≤ 1 - a
        rw [hmax]; linarith
      · obtain ⟨ij, hij, hmax⟩ := Finset.exists_mem_eq_sup' hpair_ne (fun ij ↦ cCoeff ij)
        have hne : ij.1 ≠ ij.2 := (Finset.mem_filter.mp hij).2
        have h0 := (hall ij.1 ij.2 hne).1
        rw [hf_coord ij.1 ij.2 hne a b] at h0
        change pairFinset.sup' hpair_ne (fun ij ↦ cCoeff ij) * (-b) ≤ a
        rw [hmax]; linarith
      · obtain ⟨ij, hij, hmax⟩ := Finset.exists_mem_eq_sup' hpair_ne (fun ij ↦ dCoeff ij)
        have hne : ij.1 ≠ ij.2 := (Finset.mem_filter.mp hij).2
        have h0 := (hall ij.1 ij.2 hne).2
        rw [hg_coord ij.1 ij.2 hne a b] at h0
        change pairFinset.sup' hpair_ne (fun ij ↦ dCoeff ij) * (-b) ≤ 1 - a
        rw [hmax]; linarith
    · rintro ⟨hpos_b, hneg_b⟩ i j hij
      rw [hf_coord i j hij a b, hg_coord i j hij a b]
      have hij_mem : (i, j) ∈ pairFinset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      rcases le_total 0 b with hb | hb
      · obtain ⟨h1, h2⟩ := hpos_b hb
        have hc : -cCoeff (i, j) ≤ aPos :=
          Finset.le_sup' (f := fun ij ↦ -cCoeff ij) hij_mem
        have hd : -dCoeff (i, j) ≤ bPos :=
          Finset.le_sup' (f := fun ij ↦ -dCoeff ij) hij_mem
        constructor <;> nlinarith
      · obtain ⟨h1, h2⟩ := hneg_b hb
        have hc : cCoeff (i, j) ≤ aNeg :=
          Finset.le_sup' (f := fun ij ↦ cCoeff ij) hij_mem
        have hd : dCoeff (i, j) ≤ bNeg :=
          Finset.le_sup' (f := fun ij ↦ dCoeff ij) hij_mem
        constructor <;> nlinarith
  have hsum_pos : 0 < aPos + bPos := by
    by_contra hle; push Not at hle
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall s |>.mp P.isBounded_carrier
    have hn_pos : 0 < ‖n‖ := by
      have : ‖n‖ ^ 2 = D := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hD_eq]
        simp only [n, pt2_zero, pt2_one, Real.norm_eq_abs, sq_abs]; ring
      nlinarith [norm_nonneg n]
    let β : ℝ := (max R 0 + 1) / ‖n‖
    have hβ_pos : 0 < β := div_pos (by positivity) hn_pos
    have hmem : s + (aPos * β) • u + β • n ∈ voronoiZoneClosed P s t := by
      rw [hzone_ab]
      exact ⟨fun _ ↦ ⟨le_rfl, by nlinarith⟩, fun hb ↦ by linarith⟩
    have hcar : s + (aPos * β) • u + β • n ∈ P.carrier :=
      P.strictInt_subset_carrier (voronoiZoneClosed_subset_strictInt P hs ht hmem)
    have hdist : ‖(aPos * β) • u + β • n‖ ≤ R := by
      have := Metric.mem_closedBall.mp (hR (ConvexPolygon.mem_carrier_iff.mp hcar))
      rw [dist_eq_norm,
        show s + (aPos * β) • u + β • n - s = (aPos * β) • u + β • n by module] at this
      exact this
    have hsq : ‖(aPos * β) • u + β • n‖ ^ 2 = (aPos * β) ^ 2 * D + β ^ 2 * D := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hD_eq]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, n, pt2_zero, pt2_one,
        Real.norm_eq_abs, sq_abs]
      ring
    have hβn : β * ‖n‖ = max R 0 + 1 := div_mul_cancel₀ _ hn_pos.ne'
    have hD_n : ‖n‖ ^ 2 = D := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hD_eq]
      simp only [n, pt2_zero, pt2_one, Real.norm_eq_abs, sq_abs]; ring
    have hge_sq : (max R 0 + 1) ^ 2 ≤ ‖(aPos * β) • u + β • n‖ ^ 2 := by
      have h1 : β ^ 2 * ‖n‖ ^ 2 = (max R 0 + 1) ^ 2 := by rw [← mul_pow, hβn]
      have h2 : 0 ≤ (aPos * β) ^ 2 * ‖n‖ ^ 2 := by positivity
      rw [hsq, ← hD_n]
      linarith
    have hle_max : R ≤ max R 0 := le_max_left R 0
    nlinarith [norm_nonneg ((aPos * β) • u + β • n)]
  have hsum_neg : 0 < aNeg + bNeg := by
    by_contra hle; push Not at hle
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall s |>.mp P.isBounded_carrier
    have hn_pos : 0 < ‖n‖ := by
      have : ‖n‖ ^ 2 = D := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hD_eq]
        simp only [n, pt2_zero, pt2_one, Real.norm_eq_abs, sq_abs]; ring
      nlinarith [norm_nonneg n]
    let γ : ℝ := (max R 0 + 1) / ‖n‖
    have hγ_pos : 0 < γ := div_pos (by positivity) hn_pos
    have hmem : s + (aNeg * γ) • u + (-γ) • n ∈ voronoiZoneClosed P s t := by
      rw [hzone_ab]
      exact ⟨fun hb ↦ by linarith, fun _ ↦ ⟨by ring_nf; exact le_rfl, by nlinarith⟩⟩
    have hcar : s + (aNeg * γ) • u + (-γ) • n ∈ P.carrier :=
      P.strictInt_subset_carrier (voronoiZoneClosed_subset_strictInt P hs ht hmem)
    have hdist : ‖(aNeg * γ) • u + (-γ) • n‖ ≤ R := by
      have := Metric.mem_closedBall.mp (hR (ConvexPolygon.mem_carrier_iff.mp hcar))
      rw [dist_eq_norm,
        show s + (aNeg * γ) • u + (-γ) • n - s = (aNeg * γ) • u + (-γ) • n by module] at this
      exact this
    have hsq : ‖(aNeg * γ) • u + (-γ) • n‖ ^ 2 = (aNeg * γ) ^ 2 * D + γ ^ 2 * D := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hD_eq]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, n, pt2_zero, pt2_one,
        Real.norm_eq_abs, sq_abs]
      ring
    have hγn : γ * ‖n‖ = max R 0 + 1 := div_mul_cancel₀ _ hn_pos.ne'
    have hD_n : ‖n‖ ^ 2 = D := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hD_eq]
      simp only [n, pt2_zero, pt2_one, Real.norm_eq_abs, sq_abs]; ring
    have hge_sq : (max R 0 + 1) ^ 2 ≤ ‖(aNeg * γ) • u + (-γ) • n‖ ^ 2 := by
      have h1 : γ ^ 2 * ‖n‖ ^ 2 = (max R 0 + 1) ^ 2 := by rw [← mul_pow, hγn]
      have h2 : 0 ≤ (aNeg * γ) ^ 2 * ‖n‖ ^ 2 := by positivity
      rw [hsq, ← hD_n]
      linarith
    have hle_max : R ≤ max R 0 := le_max_left R 0
    nlinarith [norm_nonneg ((aNeg * γ) • u + (-γ) • n)]
  have ha_sum_pos : 0 < aPos + aNeg := by
    obtain ⟨ij₀, hij₀⟩ := hpair_ne
    have hge : 0 ≤ aPos + aNeg := by
      have h1 : -cCoeff ij₀ ≤ aPos := Finset.le_sup' (f := fun ij ↦ -cCoeff ij) hij₀
      have h2 : cCoeff ij₀ ≤ aNeg := Finset.le_sup' (f := fun ij ↦ cCoeff ij) hij₀
      linarith
    rcases hge.lt_or_eq with hpos | h0
    · exact hpos
    · exfalso
      have hconst : ∀ ij ∈ pairFinset, cCoeff ij = aNeg := by
        intro ij hij
        have h1 : -cCoeff ij ≤ aPos := Finset.le_sup' (f := fun p ↦ -cCoeff p) hij
        have h2 : cCoeff ij ≤ aNeg := Finset.le_sup' (f := fun p ↦ cCoeff p) hij
        linarith
      let q : EuclideanSpace ℝ (Fin 2) := s + (-aNeg) • u + (1 : ℝ) • n
      have hq_ne : q ≠ s := by
        intro heq
        have hβ1 := (hcoord_of (-aNeg) 1).2
        have hβ0 : βCoord s = 0 := by simp [βCoord]
        rw [show s + (-aNeg) • u + (1 : ℝ) • n = s from heq] at hβ1
        linarith
      let i0 : Fin P.numEdges := ⟨0, by have := P.three_le; omega⟩
      refine hq_ne (eq_of_lineEval_proportional P fun j ↦ ?_)
      by_cases hj0 : j = i0
      · subst hj0; exact (div_mul_cancel₀ _ (hs' i0).ne').symm
      · have hij_mem : (i0, j) ∈ pairFinset :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hj0⟩
        have hf0 : fFun i0 j q = 0 := by
          rw [show q = s + (-aNeg) • u + (1 : ℝ) • n from rfl, hf_coord i0 j (Ne.symm hj0),
            hconst (i0, j) hij_mem]
          ring
        have hφ0 : φs i0 j q = 0 :=
          (div_eq_zero_iff.mp hf0).resolve_right (hφs_t_ne i0 j (Ne.symm hj0))
        simp only [φs] at hφ0
        rw [div_mul_eq_mul_div, eq_div_iff (hs' i0).ne']
        linarith
  have hb_sum_pos : 0 < bPos + bNeg := by
    obtain ⟨ij₀, hij₀⟩ := hpair_ne
    have hge : 0 ≤ bPos + bNeg := by
      have h1 : -dCoeff ij₀ ≤ bPos := Finset.le_sup' (f := fun ij ↦ -dCoeff ij) hij₀
      have h2 : dCoeff ij₀ ≤ bNeg := Finset.le_sup' (f := fun ij ↦ dCoeff ij) hij₀
      linarith
    rcases hge.lt_or_eq with hpos | h0
    · exact hpos
    · exfalso
      have hconst : ∀ ij ∈ pairFinset, dCoeff ij = bNeg := by
        intro ij hij
        have h1 : -dCoeff ij ≤ bPos := Finset.le_sup' (f := fun p ↦ -dCoeff p) hij
        have h2 : dCoeff ij ≤ bNeg := Finset.le_sup' (f := fun p ↦ dCoeff p) hij
        linarith
      let q : EuclideanSpace ℝ (Fin 2) := s + (1 + bNeg) • u + (1 : ℝ) • n
      have hq_ne : q ≠ t := by
        intro heq
        have hβ1 := (hcoord_of (1 + bNeg) 1).2
        have hβt : βCoord t = 0 := by
          have ht_eq : t = s + (1 : ℝ) • u + (0 : ℝ) • n := by simp [u]
          rw [ht_eq]; exact (hcoord_of 1 0).2
        rw [show s + (1 + bNeg) • u + (1 : ℝ) • n = t from heq] at hβ1
        linarith
      let i0 : Fin P.numEdges := ⟨0, by have := P.three_le; omega⟩
      refine hq_ne (eq_of_lineEval_proportional P fun j ↦ ?_)
      by_cases hj0 : j = i0
      · subst hj0; exact (div_mul_cancel₀ _ (ht' i0).ne').symm
      · have hij_mem : (i0, j) ∈ pairFinset :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hj0⟩
        have hg0 : gFun i0 j q = 0 := by
          rw [show q = s + (1 + bNeg) • u + (1 : ℝ) • n from rfl, hg_coord i0 j (Ne.symm hj0),
            hconst (i0, j) hij_mem]
          ring
        have hφ0 : φt i0 j q = 0 :=
          (div_eq_zero_iff.mp hg0).resolve_right (hφt_s_ne i0 j (Ne.symm hj0))
        simp only [φt] at hφ0
        rw [div_mul_eq_mul_div, eq_div_iff (ht' i0).ne']
        linarith
  have hopen_Z : IsOpen (voronoiZoneOpen P s t) := by
    have heq : voronoiZoneOpen P s t =
        ⋂ ij ∈ pairFinset, ({p | 0 < fFun ij.1 ij.2 p} ∩ {p | 0 < gFun ij.1 ij.2 p}) := by
      ext p
      rw [hopen_fg]
      simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq, pairFinset,
        Finset.mem_filter, Finset.mem_univ, true_and, Prod.forall]
    rw [heq]
    refine isOpen_biInter_finset fun ij _ ↦ ?_
    have hcont_f : Continuous (fFun ij.1 ij.2) := by
      have hf_eq : fFun ij.1 ij.2 = fun p ↦
          (lineEval (P.lines ij.1) s * lineEval (P.lines ij.2) p -
            lineEval (P.lines ij.2) s * lineEval (P.lines ij.1) p) / φs ij.1 ij.2 t := rfl
      rw [hf_eq]
      exact Continuous.div_const
        ((continuous_const.mul (continuous_lineEval _)).sub
          (continuous_const.mul (continuous_lineEval _))) _
    have hcont_g : Continuous (gFun ij.1 ij.2) := by
      have hg_eq : gFun ij.1 ij.2 = fun p ↦
          (lineEval (P.lines ij.1) t * lineEval (P.lines ij.2) p -
            lineEval (P.lines ij.2) t * lineEval (P.lines ij.1) p) / φt ij.1 ij.2 s := rfl
      rw [hg_eq]
      exact Continuous.div_const
        ((continuous_const.mul (continuous_lineEval _)).sub
          (continuous_const.mul (continuous_lineEval _))) _
    exact (isOpen_lt continuous_const hcont_f).inter (isOpen_lt continuous_const hcont_g)
  have hZ_eq_int_cl : voronoiZoneOpen P s t = interior (voronoiZoneClosed P s t) := by
    apply Set.Subset.antisymm
    · refine interior_maximal ?_ hopen_Z
      intro p hp
      rw [hzone_fg]
      intro i j hij
      obtain ⟨h1, h2⟩ := (hopen_fg p).mp hp i j hij
      exact ⟨h1.le, h2.le⟩
    · intro p hp
      rw [hopen_fg]
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
      have hp_cl : p ∈ voronoiZoneClosed P s t := interior_subset hp
      intro i j hij
      obtain ⟨hf0, hg0⟩ := (hzone_fg p).mp hp_cl i j hij
      have hf_pos : 0 < fFun i j p := by
        refine hf0.lt_of_ne' fun hzero ↦ ?_
        let δ : ℝ := (ε / 2) / ‖u‖
        have hδ : 0 < δ := div_pos (half_pos hε) (norm_pos_iff.mpr hu_ne)
        have hq_ball : p + (-δ) • u ∈ Metric.ball p ε := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_neg, abs_of_pos hδ,
            show δ * ‖u‖ = ε / 2 from div_mul_cancel₀ _ (norm_pos_iff.mpr hu_ne).ne']
          linarith
        have hq_f : 0 ≤ fFun i j (p + (-δ) • u) := ((hzone_fg _).mp (hball hq_ball) i j hij).1
        have hstep : fFun i j (p + (-δ) • u) = fFun i j p - δ := by
          have hp_eq := hdecomp p
          have hq_eq : p + (-δ) • u = s + (αCoord p - δ) • u + βCoord p • n := by
            conv_lhs => rw [hp_eq]
            module
          rw [hq_eq, hf_coord i j hij]
          conv_rhs => rw [hp_eq, hf_coord i j hij]
          ring
        linarith
      have hg_pos : 0 < gFun i j p := by
        refine hg0.lt_of_ne' fun hzero ↦ ?_
        let δ : ℝ := (ε / 2) / ‖u‖
        have hδ : 0 < δ := div_pos (half_pos hε) (norm_pos_iff.mpr hu_ne)
        have hq_ball : p + δ • u ∈ Metric.ball p ε := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg hδ.le,
            show δ * ‖u‖ = ε / 2 from div_mul_cancel₀ _ (norm_pos_iff.mpr hu_ne).ne']
          linarith
        have hq_g : 0 ≤ gFun i j (p + δ • u) := ((hzone_fg _).mp (hball hq_ball) i j hij).2
        have hstep : gFun i j (p + δ • u) = gFun i j p - δ := by
          have hp_eq := hdecomp p
          have hq_eq : p + δ • u = s + (αCoord p + δ) • u + βCoord p • n := by
            conv_lhs => rw [hp_eq]
            module
          rw [hq_eq, hg_coord i j hij]
          conv_rhs => rw [hp_eq, hg_coord i j hij]
          ring
        linarith
      exact ⟨hf_pos, hg_pos⟩
  have hseg_sub : openSegment ℝ s t ⊆ voronoiZoneOpen P s t := by
    intro p hp
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
    rw [hopen_fg]
    intro i j hij
    have hp_eq : a • s + b • t = s + b • u + (0 : ℝ) • n := by
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq]; simp only [u, zero_smul, add_zero]; module
    rw [hp_eq, hf_coord i j hij, hg_coord i j hij]
    exact ⟨by linarith, by linarith⟩
  exact ⟨aPos, bPos, aNeg, bNeg, hsum_pos, hsum_neg, ha_sum_pos, hb_sum_pos,
    fun p ↦ ⟨αCoord p, βCoord p, hdecomp p⟩, hzone_ab, hopen_Z, hZ_eq_int_cl, hseg_sub⟩

/-- **Repaired Lemma `lem: voronoi vertex` (`main.tex:411-425`)**: For any convex polygon `P` and
any two interior sites `s, t ∈ P.strictInt` in general position (`P.SitesInGeneralPosition s t`),
there exist two strictly convex opposite vertices `vPos, vNeg ∈ P.strictInt` such that:
1. The closed zone `voronoiZoneClosed P s t` equals the quadrilateral
   `Q = convexHull ℝ {s, vPos, t, vNeg} ⊆ P.strictInt`, with all four triples of vertices
   non-collinear.
2. The open zone `Z = voronoiZoneOpen P s t` equals `interior Q`, contains the entire open segment
   `openSegment ℝ s t`, and has strictly positive 2D Lebesgue measure `0 < MeasureTheory.volume Z`.
3. For every `r ∈ Z`, every center `c ∈ P.strictInt`, and every radius `ρ : ℝ`, if `s` and `t` lie
   in the closed Hilbert ball `hilbertClosedBall P.toFullConvexBody c ρ`, then
   `hilbertDist P.toFullConvexBody c r < ρ`; in particular, NO Hilbert ball boundary passes through
   `r, s, t`. -/
theorem voronoiVertex_empty_quadrilateral_zone (P : ConvexPolygon)
    {s t : EuclideanSpace ℝ (Fin 2)} (hs : s ∈ P.strictInt) (ht : t ∈ P.strictInt)
    (hgp : P.SitesInGeneralPosition s t) :
    ∃ vPos vNeg : EuclideanSpace ℝ (Fin 2),
      let Q : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ ({s, vPos, t, vNeg} : Set _)
      let Z : Set (EuclideanSpace ℝ (Fin 2)) := voronoiZoneOpen P s t
      vPos ∈ P.strictInt ∧
      vNeg ∈ P.strictInt ∧
      ¬ Collinear ℝ ({s, t, vPos} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ¬ Collinear ℝ ({s, t, vNeg} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ¬ Collinear ℝ ({s, vPos, vNeg} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ¬ Collinear ℝ ({t, vPos, vNeg} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      voronoiZoneClosed P s t = Q ∧
      Q ⊆ P.strictInt ∧
      Z = interior Q ∧
      openSegment ℝ s t ⊆ Z ∧
      (0 : ENNReal) < MeasureTheory.volume Z ∧
      (∀ r ∈ Z, ∀ c ∈ P.strictInt, ∀ ρ : ℝ,
        s ∈ hilbertClosedBall P.toFullConvexBody c ρ →
        t ∈ hilbertClosedBall P.toFullConvexBody c ρ →
        hilbertDist P.toFullConvexBody c r < ρ) ∧
      (∀ r ∈ Z, ∀ c ∈ P.strictInt, ∀ ρ : ℝ,
        ¬ (r ∈ hilbertSphere P.toFullConvexBody c ρ ∧
           s ∈ hilbertSphere P.toFullConvexBody c ρ ∧
           t ∈ hilbertSphere P.toFullConvexBody c ρ)) := by
  have hst : s ≠ t := ((ConvexPolygon.sitesInGeneralPosition_iff P s t).mp hgp).1
  let u : EuclideanSpace ℝ (Fin 2) := t - s
  have hu_ne : u ≠ 0 := sub_ne_zero.mpr hst.symm
  let n : EuclideanSpace ℝ (Fin 2) := pt2 (-(u 1)) (u 0)
  let D : ℝ := ‖u‖ ^ 2
  have hD_pos : 0 < D := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
  have hD_eq : D = u 0 ^ 2 + u 1 ^ 2 := by
    simp only [D, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  obtain ⟨aPos, bPos, aNeg, bNeg, hsum_pos, hsum_neg, ha_sum_pos, hb_sum_pos,
    hdecomp_ex, hzone_ab, hopen_Z, hZ_eq_int_cl, hseg_sub⟩ :=
    voronoiZone_quad_params P hs ht hgp
  let vPos : EuclideanSpace ℝ (Fin 2) := s + (aPos / (aPos + bPos)) • u + (1 / (aPos + bPos)) • n
  let vNeg : EuclideanSpace ℝ (Fin 2) := s + (aNeg / (aNeg + bNeg)) • u + (-(1 / (aNeg + bNeg))) • n
  have hs_zone : s ∈ voronoiZoneClosed P s t := by
    have h := (hzone_ab 0 0).mpr ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
    simpa using h
  have ht_zone : t ∈ voronoiZoneClosed P s t := by
    have h := (hzone_ab 1 0).mpr ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
    simpa [u] using h
  have hvPos_zone : vPos ∈ voronoiZoneClosed P s t := by
    rw [show vPos = s + (aPos / (aPos + bPos)) • u + (1 / (aPos + bPos)) • n from rfl, hzone_ab]
    refine ⟨fun _ ↦ ⟨?_, ?_⟩, fun hb ↦ ?_⟩
    · ring_nf; exact le_rfl
    · have : 1 - aPos / (aPos + bPos) = bPos * (1 / (aPos + bPos)) := by
        field_simp [hsum_pos.ne']; ring
      linarith
    · exfalso
      have hpos : 0 < 1 / (aPos + bPos) := by positivity
      linarith
  have hvNeg_zone : vNeg ∈ voronoiZoneClosed P s t := by
    rw [show vNeg = s + (aNeg / (aNeg + bNeg)) • u + (-(1 / (aNeg + bNeg))) • n from rfl, hzone_ab]
    refine ⟨fun hb ↦ ?_, fun _ ↦ ⟨?_, ?_⟩⟩
    · exfalso
      have hpos : 0 < 1 / (aNeg + bNeg) := by positivity
      linarith
    · ring_nf; exact le_rfl
    · have : 1 - aNeg / (aNeg + bNeg) = bNeg * (1 / (aNeg + bNeg)) := by
        field_simp [hsum_neg.ne']; ring
      linarith
  have hQ_eq : voronoiZoneClosed P s t = convexHull ℝ ({s, vPos, t, vNeg} : Set _) := by
    apply Set.Subset.antisymm
    · intro p hp
      obtain ⟨a, b, rfl⟩ := hdecomp_ex p
      obtain ⟨hpos_b, hneg_b⟩ := (hzone_ab a b).mp hp
      rcases le_total 0 b with hb | hb
      · obtain ⟨h1, h2⟩ := hpos_b hb
        let w1 : ℝ := 1 - a - bPos * b
        let w2 : ℝ := a - aPos * b
        let w3 : ℝ := (aPos + bPos) * b
        have hw1 : 0 ≤ w1 := by dsimp only [w1]; linarith
        have hw2 : 0 ≤ w2 := by dsimp only [w2]; linarith
        have hw3 : 0 ≤ w3 := mul_nonneg hsum_pos.le hb
        have hsum : w1 + w2 + w3 = 1 := by dsimp only [w1, w2, w3]; ring
        have hcomb : w1 • s + w2 • t + w3 • vPos = s + a • u + b • n := by
          have ht_eq : t = s + u := by simp [u]
          have hw3_u : w3 * (aPos / (aPos + bPos)) = aPos * b := by
            dsimp only [w3]; field_simp [hsum_pos.ne']
          have hw3_n : w3 * (1 / (aPos + bPos)) = b := by
            dsimp only [w3]; field_simp [hsum_pos.ne']
          rw [ht_eq, show vPos = s + (aPos / (aPos + bPos)) • u + (1 / (aPos + bPos)) • n from rfl,
            smul_add, smul_add, smul_add, smul_smul, smul_smul, hw3_u, hw3_n]
          have hsc : (w1 + w2 + w3) • s = s := by rw [hsum, one_smul]
          have huc : (w2 + aPos * b) • u = a • u := by
            congr 1; dsimp only [w2]; ring
          calc w1 • s + (w2 • s + w2 • u) + (w3 • s + (aPos * b) • u + b • n)
              = (w1 + w2 + w3) • s + (w2 + aPos * b) • u + b • n := by module
            _ = s + a • u + b • n := by rw [hsc, huc]
        rw [← hcomb]
        have hs_in : s ∈ convexHull ℝ ({s, vPos, t, vNeg} : Set _) :=
          subset_convexHull ℝ _ (by simp)
        have ht_in : t ∈ convexHull ℝ ({s, vPos, t, vNeg} : Set _) :=
          subset_convexHull ℝ _ (by simp)
        have hv_in : vPos ∈ convexHull ℝ ({s, vPos, t, vNeg} : Set _) :=
          subset_convexHull ℝ _ (by simp)
        by_cases hw12 : w1 + w2 = 0
        · have hw1_0 : w1 = 0 := by linarith
          have hw2_0 : w2 = 0 := by linarith
          have hw3_1 : w3 = 1 := by linarith
          simpa [hw1_0, hw2_0, hw3_1] using hv_in
        · have hw12_pos : 0 < w1 + w2 := lt_of_le_of_ne (add_nonneg hw1 hw2) (Ne.symm hw12)
          have hst_in : (w1 / (w1 + w2)) • s + (w2 / (w1 + w2)) • t ∈
              convexHull ℝ ({s, vPos, t, vNeg} : Set _) :=
            convex_convexHull ℝ _ hs_in ht_in (div_nonneg hw1 hw12_pos.le)
              (div_nonneg hw2 hw12_pos.le) (by rw [← add_div, div_self hw12])
          have hfin := convex_convexHull ℝ _ hst_in hv_in hw12_pos.le hw3 (by linarith)
          rwa [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hw12,
            mul_div_cancel₀ _ hw12] at hfin
      · obtain ⟨h1, h2⟩ := hneg_b hb
        let γ : ℝ := -b
        have hγ : 0 ≤ γ := by dsimp only [γ]; linarith
        let w1 : ℝ := 1 - a - bNeg * γ
        let w2 : ℝ := a - aNeg * γ
        let w3 : ℝ := (aNeg + bNeg) * γ
        have hw1 : 0 ≤ w1 := by dsimp only [w1, γ]; linarith
        have hw2 : 0 ≤ w2 := by dsimp only [w2, γ]; linarith
        have hw3 : 0 ≤ w3 := mul_nonneg hsum_neg.le hγ
        have hsum : w1 + w2 + w3 = 1 := by dsimp only [w1, w2, w3]; ring
        have hcomb : w1 • s + w2 • t + w3 • vNeg = s + a • u + b • n := by
          have ht_eq : t = s + u := by simp [u]
          have hw3_u : w3 * (aNeg / (aNeg + bNeg)) = aNeg * γ := by
            dsimp only [w3]; field_simp [hsum_neg.ne']
          have hw3_n : w3 * (-(1 / (aNeg + bNeg))) = b := by
            dsimp only [w3, γ]; field_simp [hsum_neg.ne']
          rw [ht_eq,
            show vNeg = s + (aNeg / (aNeg + bNeg)) • u + (-(1 / (aNeg + bNeg))) • n from rfl,
            smul_add, smul_add, smul_add, smul_smul, smul_smul, hw3_u, hw3_n]
          have hsc : (w1 + w2 + w3) • s = s := by rw [hsum, one_smul]
          have huc : (w2 + aNeg * γ) • u = a • u := by
            congr 1; dsimp only [w2]; ring
          calc w1 • s + (w2 • s + w2 • u) + (w3 • s + (aNeg * γ) • u + b • n)
              = (w1 + w2 + w3) • s + (w2 + aNeg * γ) • u + b • n := by module
            _ = s + a • u + b • n := by rw [hsc, huc]
        rw [← hcomb]
        have hs_in : s ∈ convexHull ℝ ({s, vPos, t, vNeg} : Set _) :=
          subset_convexHull ℝ _ (by simp)
        have ht_in : t ∈ convexHull ℝ ({s, vPos, t, vNeg} : Set _) :=
          subset_convexHull ℝ _ (by simp)
        have hv_in : vNeg ∈ convexHull ℝ ({s, vPos, t, vNeg} : Set _) :=
          subset_convexHull ℝ _ (by simp)
        by_cases hw12 : w1 + w2 = 0
        · have hw1_0 : w1 = 0 := by linarith
          have hw2_0 : w2 = 0 := by linarith
          have hw3_1 : w3 = 1 := by linarith
          simpa [hw1_0, hw2_0, hw3_1] using hv_in
        · have hw12_pos : 0 < w1 + w2 := lt_of_le_of_ne (add_nonneg hw1 hw2) (Ne.symm hw12)
          have hst_in : (w1 / (w1 + w2)) • s + (w2 / (w1 + w2)) • t ∈
              convexHull ℝ ({s, vPos, t, vNeg} : Set _) :=
            convex_convexHull ℝ _ hs_in ht_in (div_nonneg hw1 hw12_pos.le)
              (div_nonneg hw2 hw12_pos.le) (by rw [← add_div, div_self hw12])
          have hfin := convex_convexHull ℝ _ hst_in hv_in hw12_pos.le hw3 (by linarith)
          rwa [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hw12,
            mul_div_cancel₀ _ hw12] at hfin
    · refine convexHull_min ?_ (convex_voronoiZoneClosed P s t)
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> assumption
  have hdet_coord : ∀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ,
      Matrix.det ![affineToProj (s + a₁ • u + b₁ • n),
        affineToProj (s + a₂ • u + b₂ • n),
        affineToProj (s + a₃ • u + b₃ • n)] =
      D * ((a₂ - a₁) * (b₃ - b₁) - (b₂ - b₁) * (a₃ - a₁)) := by
    intro a₁ b₁ a₂ b₂ a₃ b₃
    rw [det_affineToProj, hD_eq]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, n, pt2_zero, pt2_one]
    ring
  have hnc_st_vp : ¬ Collinear ℝ ({s, t, vPos} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [← affineToProj_det_eq_zero_iff_collinear]
    have hs_eq : s = s + (0 : ℝ) • u + (0 : ℝ) • n := by simp
    have ht_eq : t = s + (1 : ℝ) • u + (0 : ℝ) • n := by simp [u]
    rw [hs_eq, ht_eq, show vPos = s + (aPos / (aPos + bPos)) • u + (1 / (aPos + bPos)) • n from rfl,
      hdet_coord]
    have : (1 - 0) * (1 / (aPos + bPos) - 0) -
        (0 - 0) * (aPos / (aPos + bPos) - 0) = 1 / (aPos + bPos) := by
      ring
    rw [this]; positivity
  have hnc_st_vm : ¬ Collinear ℝ ({s, t, vNeg} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [← affineToProj_det_eq_zero_iff_collinear]
    have hs_eq : s = s + (0 : ℝ) • u + (0 : ℝ) • n := by simp
    have ht_eq : t = s + (1 : ℝ) • u + (0 : ℝ) • n := by simp [u]
    rw [hs_eq, ht_eq,
      show vNeg = s + (aNeg / (aNeg + bNeg)) • u + (-(1 / (aNeg + bNeg))) • n from rfl,
      hdet_coord]
    have hneg : D * ((1 - 0) * (-(1 / (aNeg + bNeg)) - 0) -
        (0 - 0) * (aNeg / (aNeg + bNeg) - 0)) < 0 := by
      have : 0 < D * (1 / (aNeg + bNeg)) := by positivity
      linarith
    exact hneg.ne
  have hnc_s_vp_vm : ¬ Collinear ℝ ({s, vPos, vNeg} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [← affineToProj_det_eq_zero_iff_collinear]
    have hs_eq : s = s + (0 : ℝ) • u + (0 : ℝ) • n := by simp
    rw [hs_eq, show vPos = s + (aPos / (aPos + bPos)) • u + (1 / (aPos + bPos)) • n from rfl,
      show vNeg = s + (aNeg / (aNeg + bNeg)) • u + (-(1 / (aNeg + bNeg))) • n from rfl, hdet_coord]
    have hval : (aPos / (aPos + bPos) - 0) * (-(1 / (aNeg + bNeg)) - 0) -
        (1 / (aPos + bPos) - 0) * (aNeg / (aNeg + bNeg) - 0) =
        -((aPos + aNeg) / ((aPos + bPos) * (aNeg + bNeg))) := by
      field_simp [hsum_pos.ne', hsum_neg.ne']; ring
    rw [hval]
    have : 0 < D * ((aPos + aNeg) / ((aPos + bPos) * (aNeg + bNeg))) := by positivity
    linarith
  have hnc_t_vp_vm : ¬ Collinear ℝ ({t, vPos, vNeg} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [← affineToProj_det_eq_zero_iff_collinear]
    have ht_eq : t = s + (1 : ℝ) • u + (0 : ℝ) • n := by simp [u]
    rw [ht_eq, show vPos = s + (aPos / (aPos + bPos)) • u + (1 / (aPos + bPos)) • n from rfl,
      show vNeg = s + (aNeg / (aNeg + bNeg)) • u + (-(1 / (aNeg + bNeg))) • n from rfl, hdet_coord]
    have hval : (aPos / (aPos + bPos) - 1) * (-(1 / (aNeg + bNeg)) - 0) -
        (1 / (aPos + bPos) - 0) * (aNeg / (aNeg + bNeg) - 1) =
        (bPos + bNeg) / ((aPos + bPos) * (aNeg + bNeg)) := by
      field_simp [hsum_pos.ne', hsum_neg.ne']; ring
    rw [hval]
    positivity
  have hZ_eq_int : voronoiZoneOpen P s t =
      interior (convexHull ℝ ({s, vPos, t, vNeg} : Set _)) := by
    rw [← hQ_eq]; exact hZ_eq_int_cl
  have hZ_nonempty : (voronoiZoneOpen P s t).Nonempty :=
    ⟨(1 / 2 : ℝ) • s + (1 / 2 : ℝ) • t, hseg_sub ⟨1 / 2, 1 / 2, by norm_num, by norm_num,
      by norm_num, rfl⟩⟩
  have hvol : (0 : ENNReal) < MeasureTheory.volume (voronoiZoneOpen P s t) :=
    hopen_Z.measure_pos MeasureTheory.volume hZ_nonempty
  refine ⟨vPos, vNeg, voronoiZoneClosed_subset_strictInt P hs ht hvPos_zone,
    voronoiZoneClosed_subset_strictInt P hs ht hvNeg_zone,
    hnc_st_vp, hnc_st_vm, hnc_s_vp_vm, hnc_t_vp_vm,
    hQ_eq, hQ_eq ▸ voronoiZoneClosed_subset_strictInt P hs ht,
    hZ_eq_int, hseg_sub, hvol,
    fun r hr c hc ρ hs_b ht_b ↦ voronoiZoneOpen_hilbertDist_lt P hs ht hst hr hc hs_b ht_b,
    fun r hr c hc ρ ⟨hr_s, hs_s, ht_s⟩ ↦ ?_⟩
  have hlt := voronoiZoneOpen_hilbertDist_lt P hs ht hst hr hc
    (mem_hilbertClosedBall_iff.mpr ⟨(mem_hilbertSphere_iff.mp hs_s).1,
      (mem_hilbertSphere_iff.mp hs_s).2.le⟩)
    (mem_hilbertClosedBall_iff.mpr ⟨(mem_hilbertSphere_iff.mp ht_s).1,
      (mem_hilbertSphere_iff.mp ht_s).2.le⟩)
  linarith [(mem_hilbertSphere_iff.mp hr_s).2]

end VoronoiVertexEmptyZone

section JointNonVacuityWitnesses

/-- Joint non-vacuity witness for `voronoiVertex_empty_quadrilateral_zone` in `unitSquarePolygon`
with general-position interior sites `s = (1/4, 1/3)` and `t = (3/4, 2/3)`. -/
theorem voronoiVertex_generalPosition_witness :
    let s := pt2 (1 / 4) (1 / 3)
    let t := pt2 (3 / 4) (2 / 3)
    s ∈ unitSquarePolygon.strictInt ∧
    t ∈ unitSquarePolygon.strictInt ∧
    unitSquarePolygon.SitesInGeneralPosition s t ∧
    (pt2 (1 / 2) (1 / 2)) ∈ voronoiZoneOpen unitSquarePolygon s t := by
  intro s t
  have hs : s ∈ unitSquarePolygon.strictInt := by
    rw [ConvexPolygon.mem_strictInt_iff]
    intro i; fin_cases i <;>
      simp [s, lineEval_eq, unitSquarePolygon_lines_val] <;> norm_num
  have ht : t ∈ unitSquarePolygon.strictInt := by
    rw [ConvexPolygon.mem_strictInt_iff]
    intro i; fin_cases i <;>
      simp [t, lineEval_eq, unitSquarePolygon_lines_val] <;> norm_num
  have hst : s ≠ t := by
    intro h; have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h
    simp only [s, t, pt2_zero] at this
    norm_num at this
  have hgp : unitSquarePolygon.SitesInGeneralPosition s t := by
    rw [ConvexPolygon.sitesInGeneralPosition_iff]
    refine ⟨hst, fun i j hij hvan ↦ ?_⟩
    rw [ConvexPolygon.onVanishingLine_iff] at hvan
    fin_cases i <;> fin_cases j <;>
      first
      | exact hij rfl
      | (simp [lineEval_eq, unitSquarePolygon_lines_val, s, t] at hvan; norm_num at hvan)
  have hmid : pt2 (1 / 2) (1 / 2) ∈ openSegment ℝ s t := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i; fin_cases i <;> simp [s, t] <;> norm_num
  have hzone := (voronoiVertex_empty_quadrilateral_zone unitSquarePolygon hs ht hgp)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hseg, _, _, _⟩ := hzone
  exact ⟨hs, ht, hgp, hseg hmid⟩

/-- Dynamic Voronoi insertion identity (`main.tex:439`): inserting a new site `t` into a site set
`S` updates each existing Voronoi cell by `Vor_{Ω, S ∪ {t}}(s) = Vor_{Ω, S}(s) ∩ Vor_{Ω, {s, t}}(s)`
and defines the new site's cell by `Vor_{Ω, S ∪ {t}}(t) = ⋂_{s ∈ S} Vor_{Ω, {s, t}}(t)` (for
nonempty `S`). -/
theorem hilbertVoronoiCell_insert {d : ℕ} (Ω : FullConvexBody d)
    (S : Set (EuclideanSpace ℝ (Fin d))) (s t : EuclideanSpace ℝ (Fin d)) :
    hilbertVoronoiCell Ω (insert t S) s =
      hilbertVoronoiCell Ω S s ∩ hilbertVoronoiCell Ω {s, t} s ∧
    (S.Nonempty →
      hilbertVoronoiCell Ω (insert t S) t =
        ⋂ u ∈ S, hilbertVoronoiCell Ω {u, t} t) := by
  constructor
  · ext p
    simp only [Set.mem_inter_iff, mem_hilbertVoronoiCell_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hp, hall⟩
      exact ⟨⟨hp, fun q hq ↦ hall q (Or.inr hq)⟩,
        ⟨hp, fun q hq ↦ by
          rcases hq with hq | hq
          · rw [hq]
          · rw [hq]; exact hall t (Or.inl rfl)⟩⟩
    · rintro ⟨⟨hp, hS⟩, ⟨_, hst⟩⟩
      refine ⟨hp, fun q hq ↦ ?_⟩
      rcases hq with hq | hqS
      · rw [hq]; exact hst t (Or.inr rfl)
      · exact hS q hqS
  · intro ⟨u₀, hu₀⟩
    ext p
    simp only [mem_hilbertVoronoiCell_iff, Set.mem_iInter, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hp, hall⟩ u hu
      refine ⟨hp, fun q hq ↦ ?_⟩
      rcases hq with hq | hq
      · rw [hq]; exact hall u (Or.inr hu)
      · rw [hq]
    · intro hall
      refine ⟨(hall u₀ hu₀).1, fun q hq ↦ ?_⟩
      rcases hq with hq | hqS
      · rw [hq]
      · exact (hall q hqS).2 q (Or.inl rfl)

end JointNonVacuityWitnesses

end Papers.arxiv_2304_02745
