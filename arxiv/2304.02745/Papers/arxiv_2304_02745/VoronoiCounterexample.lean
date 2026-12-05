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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2304_02745.Defs
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2304_02745.HilbertMetric
import Papers.arxiv_2304_02745.PolygonHilbert

/-!
# General-Position Counterexample for Voronoi Empty-Ball Zones

This module proves that the standing general-position hypothesis (`P.SitesInGeneralPosition s t`,
ruling out collinearity of `s` and `t` with a pairwise vanishing point of `P`) is strictly
necessary in Lemma `lem: voronoi vertex` (`main.tex:411-425`).

## Main results

* `Papers.arxiv_2304_02745.voronoiVertex_degenerate_counterexample`: in `unitSquarePolygon`
  with degenerate sites `s = (1/8, 1/8)` and `t = (1/4, 1/4)` (collinear with the vanishing point
  `(0, 0)` of `E_0` and `E_2`), EVERY point `r ∈ (1/8, 1/4)^2` (in particular every point of
  `openSegment ℝ s t`) lies on a common Hilbert ball boundary with `s` and `t`.
-/

namespace Papers.arxiv_2304_02745

public section

private lemma mem_unitSquare_strictInt {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : 0 < y) (hy1 : y < 1) : pt2 x y ∈ unitSquarePolygon.strictInt := by
  rw [ConvexPolygon.mem_strictInt_iff]
  intro i; fin_cases i <;> simp [lineEval_eq, unitSquarePolygon_lines_val] <;> linarith

private lemma unitSquare_finset_sup_eq (f : Fin unitSquarePolygon.numEdges → ℝ)
    (hne : (Finset.univ : Finset (Fin unitSquarePolygon.numEdges)).Nonempty) :
    Finset.univ.sup' hne f = max (max (f 0) (f 1)) (max (f 2) (f 3)) := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    fin_cases i
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup' f (Finset.mem_univ _)

private lemma unitSquare_diag_sup_eq (u v a : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1)
    (ha0 : 0 < a) (ha1 : a < 1) :
    Real.exp (2 * hilbertDist unitSquarePolygon.toFullConvexBody (pt2 u v) (pt2 a a)) =
      max (max (u / a) ((1 - u) / (1 - a))) (max (v / a) ((1 - v) / (1 - a))) *
      max (max (a / u) ((1 - a) / (1 - u))) (max (a / v) ((1 - a) / (1 - v))) := by
  have hc : pt2 u v ∈ unitSquarePolygon.strictInt := mem_unitSquare_strictInt hu0 hu1 hv0 hv1
  have hq : pt2 a a ∈ unitSquarePolygon.strictInt := mem_unitSquare_strictInt ha0 ha1 ha0 ha1
  rw [unitSquarePolygon.exp_two_hilbertDist_eq_sup hc hq,
    unitSquare_finset_sup_eq, unitSquare_finset_sup_eq]
  simp only [lineEval_eq, unitSquarePolygon_lines_0, unitSquarePolygon_lines_1,
    unitSquarePolygon_lines_2, unitSquarePolygon_lines_3, pt2_zero, pt2_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring_nf

private lemma unitSquare_diag_sym (u v a : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1) (ha0 : 0 < a) (ha1 : a < 1) :
    hilbertDist unitSquarePolygon.toFullConvexBody (pt2 v u) (pt2 a a) =
      hilbertDist unitSquarePolygon.toFullConvexBody (pt2 u v) (pt2 a a) := by
  have h1 := unitSquare_diag_sup_eq v u a hv0 hv1 hu0 hu1 ha0 ha1
  have h2 := unitSquare_diag_sup_eq u v a hu0 hu1 hv0 hv1 ha0 ha1
  have heq : Real.exp (2 * hilbertDist unitSquarePolygon.toFullConvexBody (pt2 v u) (pt2 a a)) =
      Real.exp (2 * hilbertDist unitSquarePolygon.toFullConvexBody (pt2 u v) (pt2 a a)) := by
    rw [h1, h2, max_comm (max (v / a) ((1 - v) / (1 - a))),
      max_comm (max (a / v) ((1 - a) / (1 - v)))]
  linarith [Real.exp_injective heq]

private lemma unitSquare_piece1_bis (u v : ℝ)
    (hu_lo : 1 / 16 ≤ u) (hu_hi : u ≤ 1 / 10) (hv_lo : 3 / 10 ≤ v) (hv_hi : v ≤ 1 / 2)
    (h7u : 7 * u + v ≤ 1) (h3v : 1 ≤ 3 * v + u) :
    hilbertDist unitSquarePolygon.toFullConvexBody (pt2 u v) (pt2 (1 / 8) (1 / 8)) =
      hilbertDist unitSquarePolygon.toFullConvexBody (pt2 u v) (pt2 (1 / 4) (1 / 4)) := by
  have hds := unitSquare_diag_sup_eq u v (1 / 8) (by linarith) (by linarith)
    (by linarith) (by linarith) (by norm_num) (by norm_num)
  have hdt := unitSquare_diag_sup_eq u v (1 / 4) (by linarith) (by linarith)
    (by linarith) (by linarith) (by norm_num) (by norm_num)
  have hs1 : max (max (u / (1 / 8)) ((1 - u) / (1 - 1 / 8)))
      (max (v / (1 / 8)) ((1 - v) / (1 - 1 / 8))) = 8 * v := by
    apply le_antisymm
    · refine max_le (max_le (by linarith) ?_) (max_le (by linarith) ?_)
      · rw [div_le_iff₀ (by norm_num)]; linarith
      · rw [div_le_iff₀ (by norm_num)]; linarith
    · exact le_trans (by linarith : 8 * v ≤ v / (1 / 8))
        (le_trans (le_max_left _ _) (le_max_right _ _))
  have hs2 : max (max ((1 / 8) / u) ((1 - 1 / 8) / (1 - u)))
      (max ((1 / 8) / v) ((1 - 1 / 8) / (1 - v))) = (1 / 8) / u := by
    apply le_antisymm
    · refine max_le (max_le le_rfl ?_) (max_le ?_ ?_)
      · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
  have ht1 : max (max (u / (1 / 4)) ((1 - u) / (1 - 1 / 4)))
      (max (v / (1 / 4)) ((1 - v) / (1 - 1 / 4))) = 4 * v := by
    apply le_antisymm
    · refine max_le (max_le (by linarith) ?_) (max_le (by linarith) ?_)
      · rw [div_le_iff₀ (by norm_num)]; linarith
      · rw [div_le_iff₀ (by norm_num)]; linarith
    · exact le_trans (by linarith : 4 * v ≤ v / (1 / 4))
        (le_trans (le_max_left _ _) (le_max_right _ _))
  have ht2 : max (max ((1 / 4) / u) ((1 - 1 / 4) / (1 - u)))
      (max ((1 / 4) / v) ((1 - 1 / 4) / (1 - v))) = (1 / 4) / u := by
    apply le_antisymm
    · refine max_le (max_le le_rfl ?_) (max_le ?_ ?_)
      · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
  have heq : Real.exp (2 * hilbertDist unitSquarePolygon.toFullConvexBody
      (pt2 u v) (pt2 (1 / 8) (1 / 8))) =
      Real.exp (2 * hilbertDist unitSquarePolygon.toFullConvexBody
      (pt2 u v) (pt2 (1 / 4) (1 / 4))) := by
    rw [hds, hdt, hs1, hs2, ht1, ht2]
    ring
  linarith [Real.exp_injective heq]

private lemma unitSquare_piece2_bis (u : ℝ) (hu_lo : 1 / 10 ≤ u)
    (hu_hi : u ≤ 1 / (1 + Real.sqrt 21)) :
    let v := (1 - u) / (1 + 20 * u)
    hilbertDist unitSquarePolygon.toFullConvexBody (pt2 u v) (pt2 (1 / 8) (1 / 8)) =
      hilbertDist unitSquarePolygon.toFullConvexBody (pt2 u v) (pt2 (1 / 4) (1 / 4)) := by
  intro v
  have hsq21 : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  have hsq21_gt4 : 4 < Real.sqrt 21 := by nlinarith [Real.sqrt_nonneg 21]
  have hu_lt5 : u < 1 / 5 := by
    have h1 : 1 / (1 + Real.sqrt 21) < 1 / 5 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hden_pos : 0 < 1 + 20 * u := by linarith
  have hv_pos : 0 < v := div_pos (by linarith) hden_pos
  have hv_lt1 : v < 1 := (div_lt_one hden_pos).mpr (by linarith)
  have hu_le_v : u ≤ v := by
    rw [le_div_iff₀ hden_pos]
    have h1 : u * (1 + Real.sqrt 21) ≤ 1 := by
      rwa [le_div_iff₀ (by linarith)] at hu_hi
    have h2 : 21 * u ^ 2 ≤ (1 - u) ^ 2 := by
      have : (u * Real.sqrt 21) ^ 2 ≤ (1 - u) ^ 2 :=
        sq_le_sq' (by nlinarith [Real.sqrt_nonneg 21]) (by linarith)
      nlinarith
    nlinarith
  have h7uv : 1 ≤ 7 * u + v := by
    have : 7 * u + v - 1 = (140 * u ^ 2 - 14 * u) / (1 + 20 * u) := by
      dsimp only [v]; field_simp [hden_pos.ne']; ring
    have hnonneg : 0 ≤ (140 * u ^ 2 - 14 * u) / (1 + 20 * u) :=
      div_nonneg (by nlinarith) hden_pos.le
    linarith
  have h3vu : 3 * v + u ≤ 1 := by
    have hdiff : 1 - (3 * v + u) = (-20 * u ^ 2 + 22 * u - 2) / (1 + 20 * u) := by
      dsimp only [v]; field_simp [hden_pos.ne']; ring
    have hnonneg : 0 ≤ (-20 * u ^ 2 + 22 * u - 2) / (1 + 20 * u) :=
      div_nonneg (by nlinarith) hden_pos.le
    linarith
  have hds := unitSquare_diag_sup_eq u v (1 / 8) (by linarith) (by linarith) hv_pos hv_lt1
    (by norm_num) (by norm_num)
  have hdt := unitSquare_diag_sup_eq u v (1 / 4) (by linarith) (by linarith) hv_pos hv_lt1
    (by norm_num) (by norm_num)
  have hs1 : max (max (u / (1 / 8)) ((1 - u) / (1 - 1 / 8)))
      (max (v / (1 / 8)) ((1 - v) / (1 - 1 / 8))) = 8 * v := by
    apply le_antisymm
    · refine max_le (max_le (by linarith) ?_) (max_le (by linarith) ?_)
      · rw [div_le_iff₀ (by norm_num)]; linarith
      · rw [div_le_iff₀ (by norm_num)]; linarith
    · exact le_trans (by linarith : 8 * v ≤ v / (1 / 8))
        (le_trans (le_max_left _ _) (le_max_right _ _))
  have hs2 : max (max ((1 / 8) / u) ((1 - 1 / 8) / (1 - u)))
      (max ((1 / 8) / v) ((1 - 1 / 8) / (1 - v))) = (7 / 8) / (1 - v) := by
    apply le_antisymm
    · refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
      · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      · rw [div_le_div_iff₀ hv_pos (by linarith)]; nlinarith
      · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    · refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have ht1 : max (max (u / (1 / 4)) ((1 - u) / (1 - 1 / 4)))
      (max (v / (1 / 4)) ((1 - v) / (1 - 1 / 4))) = 4 * (1 - u) / 3 := by
    apply le_antisymm
    · refine max_le (max_le (by linarith) ?_) (max_le (by linarith) ?_)
      · rw [div_le_iff₀ (by norm_num)]; linarith
      · rw [div_le_iff₀ (by norm_num)]; linarith
    · refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_left _ _))
      rw [le_div_iff₀ (by norm_num)]; linarith
  have ht2 : max (max ((1 / 4) / u) ((1 - 1 / 4) / (1 - u)))
      (max ((1 / 4) / v) ((1 - 1 / 4) / (1 - v))) = (1 / 4) / u := by
    apply le_antisymm
    · refine max_le (max_le le_rfl ?_) (max_le ?_ ?_)
      · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      · rw [div_le_div_iff₀ hv_pos (by linarith)]; nlinarith
      · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
  have heq : Real.exp (2 * hilbertDist unitSquarePolygon.toFullConvexBody
      (pt2 u v) (pt2 (1 / 8) (1 / 8))) =
      Real.exp (2 * hilbertDist unitSquarePolygon.toFullConvexBody
      (pt2 u v) (pt2 (1 / 4) (1 / 4))) := by
    rw [hds, hdt, hs1, hs2, ht1, ht2]
    have h1v : 1 - v = 21 * u / (1 + 20 * u) := by
      dsimp only [v]; field_simp [hden_pos.ne']; ring
    rw [h1v]
    dsimp only [v]
    field_simp [hden_pos.ne', (by linarith : u ≠ 0)]
    ring
  linarith [Real.exp_injective heq]

private lemma unitSquare_c0_r_eval {r : EuclideanSpace ℝ (Fin 2)}
    (hr0_lo : 1 / 8 < r 0) (hr0_hi : r 0 < 1 / 4)
    (hr1_lo : 1 / 8 < r 1) (hr1_hi : r 1 < 1 / 4) :
    Real.exp (2 * hilbertDist unitSquarePolygon.toFullConvexBody
      (pt2 (1 / 16) (1 / 2)) r) = 8 * (r 0 / r 1) := by
  have hc0 : pt2 (1 / 16) (1 / 2) ∈ unitSquarePolygon.strictInt :=
    mem_unitSquare_strictInt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hr : r ∈ unitSquarePolygon.strictInt := by
    rw [ConvexPolygon.mem_strictInt_iff]
    intro i; fin_cases i <;> simp [lineEval_eq, unitSquarePolygon_lines_val] <;> linarith
  rw [unitSquarePolygon.exp_two_hilbertDist_eq_sup hc0 hr,
    unitSquare_finset_sup_eq, unitSquare_finset_sup_eq]
  simp only [lineEval_eq, unitSquarePolygon_lines_0, unitSquarePolygon_lines_1,
    unitSquarePolygon_lines_2, unitSquarePolygon_lines_3, pt2_zero, pt2_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, one_mul, zero_mul, neg_one_mul, add_zero, zero_add]
  have hA : max (max ((1 / 16 : ℝ) / r 0) ((-(1 / 16 : ℝ) + 1) / (-r 0 + 1)))
      (max ((1 / 2 : ℝ) / r 1) ((-(1 / 2 : ℝ) + 1) / (-r 1 + 1))) = 1 / (2 * r 1) := by
    apply le_antisymm
    · refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
      · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    · refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_right _ _))
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hB : max (max (r 0 / (1 / 16 : ℝ)) ((-r 0 + 1) / (-(1 / 16 : ℝ) + 1)))
      (max (r 1 / (1 / 2 : ℝ)) ((-r 1 + 1) / (-(1 / 2 : ℝ) + 1))) = 16 * r 0 := by
    apply le_antisymm
    · refine max_le (max_le (by linarith) ?_) (max_le (by linarith) ?_)
      · rw [div_le_iff₀ (by norm_num)]; linarith
      · rw [div_le_iff₀ (by norm_num)]; linarith
    · exact le_trans (by linarith : 16 * r 0 ≤ r 0 / (1 / 16 : ℝ))
        (le_trans (le_max_left _ _) (le_max_left _ _))
  rw [hA, hB]
  field_simp [(by linarith : r 1 ≠ 0)]
  ring

private lemma unitSquare_c1_r_eval {r : EuclideanSpace ℝ (Fin 2)}
    (hr0_lo : 1 / 8 < r 0) (hr0_hi : r 0 < 1 / 4)
    (hr1_lo : 1 / 8 < r 1) (hr1_hi : r 1 < 1 / 4) :
    Real.exp (2 * hilbertDist unitSquarePolygon.toFullConvexBody
      (pt2 (1 / 2) (1 / 16)) r) = 8 * (r 1 / r 0) := by
  have hc1 : pt2 (1 / 2) (1 / 16) ∈ unitSquarePolygon.strictInt :=
    mem_unitSquare_strictInt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hr : r ∈ unitSquarePolygon.strictInt := by
    rw [ConvexPolygon.mem_strictInt_iff]
    intro i; fin_cases i <;> simp [lineEval_eq, unitSquarePolygon_lines_val] <;> linarith
  rw [unitSquarePolygon.exp_two_hilbertDist_eq_sup hc1 hr,
    unitSquare_finset_sup_eq, unitSquare_finset_sup_eq]
  simp only [lineEval_eq, unitSquarePolygon_lines_0, unitSquarePolygon_lines_1,
    unitSquarePolygon_lines_2, unitSquarePolygon_lines_3, pt2_zero, pt2_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, one_mul, zero_mul, neg_one_mul, add_zero, zero_add]
  have hA : max (max ((1 / 2 : ℝ) / r 0) ((-(1 / 2 : ℝ) + 1) / (-r 0 + 1)))
      (max ((1 / 16 : ℝ) / r 1) ((-(1 / 16 : ℝ) + 1) / (-r 1 + 1))) = 1 / (2 * r 0) := by
    apply le_antisymm
    · refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
      · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    · refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_left _ _))
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hB : max (max (r 0 / (1 / 2 : ℝ)) ((-r 0 + 1) / (-(1 / 2 : ℝ) + 1)))
      (max (r 1 / (1 / 16 : ℝ)) ((-r 1 + 1) / (-(1 / 16 : ℝ) + 1))) = 16 * r 1 := by
    apply le_antisymm
    · refine max_le (max_le (by linarith) ?_) (max_le (by linarith) ?_)
      · rw [div_le_iff₀ (by norm_num)]; linarith
      · rw [div_le_iff₀ (by norm_num)]; linarith
    · exact le_trans (by linarith : 16 * r 1 ≤ r 1 / (1 / 16 : ℝ))
        (le_trans (le_max_left _ _) (le_max_right _ _))
  rw [hA, hB]
  field_simp [(by linarith : r 0 ≠ 0)]
  ring

private noncomputable def degenU0 : ℝ := 1 / (1 + Real.sqrt 21)

private lemma degenU0_gt : (1 / 6 : ℝ) < degenU0 := by
  have hsq : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  have hlt : Real.sqrt 21 < 5 := by nlinarith [Real.sqrt_nonneg 21]
  dsimp only [degenU0]
  rw [div_lt_div_iff₀ (by norm_num) (by linarith [Real.sqrt_nonneg 21])]
  linarith

private lemma degenU0_lt : degenU0 < (1 / 5 : ℝ) := by
  have hsq : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  have hgt : 4 < Real.sqrt 21 := by nlinarith [Real.sqrt_nonneg 21]
  dsimp only [degenU0]
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
  linarith

private lemma degenU0_curve : (1 - degenU0) / (1 + 20 * degenU0) = degenU0 := by
  have hsq : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  have hgt := degenU0_gt
  have heq : 21 * degenU0 ^ 2 = (1 - degenU0) ^ 2 := by
    dsimp only [degenU0]
    have hden : 1 + Real.sqrt 21 ≠ 0 := by linarith [Real.sqrt_nonneg 21]
    field_simp [hden]
    nlinarith
  rw [div_eq_iff (by linarith)]
  nlinarith

private noncomputable def degenSeg1 (τ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  pt2 ((1 - τ) * (1 / 16) + τ * (1 / 10)) ((1 - τ) * (1 / 2) + τ * (3 / 10))

private noncomputable def degenSeg2 (τ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let u := (2 - τ) * (1 / 10) + (τ - 1) * degenU0
  pt2 u ((1 - u) / (1 + 20 * u))

private noncomputable def degenSeg3 (τ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let u := (3 - τ) * degenU0 + (τ - 2) * (1 / 10)
  pt2 ((1 - u) / (1 + 20 * u)) u

private noncomputable def degenSeg4 (τ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  pt2 ((4 - τ) * (3 / 10) + (τ - 3) * (1 / 2)) ((4 - τ) * (1 / 10) + (τ - 3) * (1 / 16))

private noncomputable def degenBisCurve (τ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if τ ≤ 1 then degenSeg1 τ else if τ ≤ 2 then degenSeg2 τ else
    if τ ≤ 3 then degenSeg3 τ else degenSeg4 τ

private lemma degenBisCurve_mem_strictInt {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 4) :
    degenBisCurve τ ∈ unitSquarePolygon.strictInt := by
  have hu0_gt := degenU0_gt
  have hu0_lt := degenU0_lt
  obtain ⟨hτ0, hτ4⟩ := hτ
  simp only [degenBisCurve]
  split_ifs with h1 h2 h3
  · exact mem_unitSquare_strictInt (by linarith) (by linarith) (by linarith) (by linarith)
  · have h1' : 1 < τ := not_le.mp h1
    let u := (2 - τ) * (1 / 10) + (τ - 1) * degenU0
    have hu_lo : 1 / 10 ≤ u := by dsimp only [u]; nlinarith
    have hu_hi : u ≤ degenU0 := by dsimp only [u]; nlinarith
    have hv_pos : 0 < (1 - u) / (1 + 20 * u) := div_pos (by linarith) (by linarith)
    have hv_lt1 : (1 - u) / (1 + 20 * u) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    exact mem_unitSquare_strictInt (show 0 < u by linarith) (show u < 1 by linarith) hv_pos hv_lt1
  · have h2' : 2 < τ := not_le.mp h2
    let u := (3 - τ) * degenU0 + (τ - 2) * (1 / 10)
    have hu_lo : 1 / 10 ≤ u := by dsimp only [u]; nlinarith
    have hu_hi : u ≤ degenU0 := by dsimp only [u]; nlinarith
    have hv_pos : 0 < (1 - u) / (1 + 20 * u) := div_pos (by linarith) (by linarith)
    have hv_lt1 : (1 - u) / (1 + 20 * u) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    exact mem_unitSquare_strictInt hv_pos hv_lt1 (show 0 < u by linarith) (show u < 1 by linarith)
  · have h3' : 3 < τ := not_le.mp h3
    exact mem_unitSquare_strictInt (by linarith) (by linarith) (by linarith) (by linarith)

private lemma degenBisCurve_on_bisector {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 4) :
    hilbertDist unitSquarePolygon.toFullConvexBody (degenBisCurve τ) (pt2 (1 / 8) (1 / 8)) =
      hilbertDist unitSquarePolygon.toFullConvexBody (degenBisCurve τ) (pt2 (1 / 4) (1 / 4)) := by
  have hu0_gt := degenU0_gt
  have hu0_lt := degenU0_lt
  obtain ⟨hτ0, hτ4⟩ := hτ
  simp only [degenBisCurve]
  split_ifs with h1 h2 h3
  · exact unitSquare_piece1_bis _ _ (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
  · have h1' : 1 < τ := not_le.mp h1
    exact unitSquare_piece2_bis _ (by nlinarith) (by change _ ≤ degenU0; nlinarith)
  · have h2' : 2 < τ := not_le.mp h2
    let u := (3 - τ) * degenU0 + (τ - 2) * (1 / 10)
    have hu_lo : 1 / 10 ≤ u := by dsimp only [u]; nlinarith
    have hu_hi : u ≤ degenU0 := by dsimp only [u]; nlinarith
    have hv_pos : 0 < (1 - u) / (1 + 20 * u) := div_pos (by linarith) (by linarith)
    have hv_lt1 : (1 - u) / (1 + 20 * u) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    change hilbertDist unitSquarePolygon.toFullConvexBody (pt2 ((1 - u) / (1 + 20 * u)) u)
        (pt2 (1 / 8) (1 / 8)) =
      hilbertDist unitSquarePolygon.toFullConvexBody (pt2 ((1 - u) / (1 + 20 * u)) u)
        (pt2 (1 / 4) (1 / 4))
    rw [unitSquare_diag_sym u _ (1 / 8) (by linarith) (by linarith) hv_pos hv_lt1
        (by norm_num) (by norm_num),
      unitSquare_diag_sym u _ (1 / 4) (by linarith) (by linarith) hv_pos hv_lt1
        (by norm_num) (by norm_num)]
    exact unitSquare_piece2_bis u hu_lo hu_hi
  · have h3' : 3 < τ := not_le.mp h3
    let u := (4 - τ) * (1 / 10) + (τ - 3) * (1 / 16)
    let v := (4 - τ) * (3 / 10) + (τ - 3) * (1 / 2)
    have hu_lo : 1 / 16 ≤ u := by dsimp only [u]; linarith
    have hu_hi : u ≤ 1 / 10 := by dsimp only [u]; linarith
    have hv_lo : 3 / 10 ≤ v := by dsimp only [v]; linarith
    have hv_hi : v ≤ 1 / 2 := by dsimp only [v]; linarith
    have h7u : 7 * u + v ≤ 1 := by dsimp only [u, v]; linarith
    have h3v : 1 ≤ 3 * v + u := by dsimp only [u, v]; linarith
    change hilbertDist unitSquarePolygon.toFullConvexBody (pt2 v u) (pt2 (1 / 8) (1 / 8)) =
      hilbertDist unitSquarePolygon.toFullConvexBody (pt2 v u) (pt2 (1 / 4) (1 / 4))
    rw [unitSquare_diag_sym u v (1 / 8) (by linarith) (by linarith) (by linarith) (by linarith)
        (by norm_num) (by norm_num),
      unitSquare_diag_sym u v (1 / 4) (by linarith) (by linarith) (by linarith) (by linarith)
        (by norm_num) (by norm_num)]
    exact unitSquare_piece1_bis u v hu_lo hu_hi hv_lo hv_hi h7u h3v

private lemma degenBisCurve_continuousOn : ContinuousOn degenBisCurve (Set.Icc 0 4) := by
  have hu0_gt := degenU0_gt
  have hseg12 : degenSeg1 1 = degenSeg2 1 := by
    ext k; fin_cases k <;> simp [degenSeg1, degenSeg2] <;> norm_num
  have hseg23 : degenSeg2 2 = degenSeg3 2 := by
    have h2 : (2 - (2 : ℝ)) * (1 / 10) + (2 - 1) * degenU0 = degenU0 := by ring
    have h3 : (3 - (2 : ℝ)) * degenU0 + (2 - 2) * (1 / 10) = degenU0 := by ring
    ext k; fin_cases k
    · change (degenSeg2 2) 0 = (degenSeg3 2) 0
      simp only [degenSeg2, degenSeg3, h2, h3, pt2_zero, degenU0_curve]
    · change (degenSeg2 2) 1 = (degenSeg3 2) 1
      simp only [degenSeg2, degenSeg3, h2, h3, pt2_one, degenU0_curve]
  have hseg34 : degenSeg3 3 = degenSeg4 3 := by
    ext k; fin_cases k <;> simp [degenSeg3, degenSeg4] <;> norm_num
  have hcont_pt2 : ∀ {f g : ℝ → ℝ} {S : Set ℝ},
      ContinuousOn f S → ContinuousOn g S → ContinuousOn (fun x ↦ pt2 (f x) (g x)) S := by
    intro f g S hf hg
    have hfun : (fun x ↦ pt2 (f x) (g x)) =
        fun x ↦ WithLp.toLp 2 (![f x, g x] : Fin 2 → ℝ) := by
      ext x i; fin_cases i <;> simp
    rw [hfun]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp_continuousOn ?_
    refine continuousOn_pi.mpr fun i ↦ ?_
    fin_cases i
    · simpa using hf
    · simpa using hg
  have hc1 : ContinuousOn degenSeg1 (Set.Icc 0 1) := hcont_pt2 (by fun_prop) (by fun_prop)
  have hc2 : ContinuousOn degenSeg2 (Set.Icc 1 2) := by
    refine hcont_pt2 (by fun_prop) ?_
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun τ hτ ↦ ?_
    have : 1 / 10 ≤ (2 - τ) * (1 / 10) + (τ - 1) * degenU0 := by nlinarith [hτ.1, hτ.2]
    linarith
  have hc3 : ContinuousOn degenSeg3 (Set.Icc 2 3) := by
    refine hcont_pt2 ?_ (by fun_prop)
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun τ hτ ↦ ?_
    have : 1 / 10 ≤ (3 - τ) * degenU0 + (τ - 2) * (1 / 10) := by nlinarith [hτ.1, hτ.2]
    linarith
  have hc4 : ContinuousOn degenSeg4 (Set.Icc 3 4) := hcont_pt2 (by fun_prop) (by fun_prop)
  have h12 : ContinuousOn (fun τ ↦ if τ ≤ 1 then degenSeg1 τ else degenSeg2 τ) (Set.Icc 0 2) := by
    have hunion : Set.Icc (0 : ℝ) 2 = Set.Icc 0 1 ∪ Set.Icc 1 2 :=
      (Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
    rw [hunion]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact hc1.congr fun τ hτ ↦ by simp [hτ.2]
    · refine hc2.congr fun τ hτ ↦ ?_
      by_cases h : τ ≤ 1
      · have heq : τ = 1 := le_antisymm h hτ.1
        simp [heq, hseg12]
      · simp [h]
  have h34 : ContinuousOn (fun τ ↦ if τ ≤ 3 then degenSeg3 τ else degenSeg4 τ) (Set.Icc 2 4) := by
    have hunion : Set.Icc (2 : ℝ) 4 = Set.Icc 2 3 ∪ Set.Icc 3 4 :=
      (Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
    rw [hunion]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact hc3.congr fun τ hτ ↦ by simp [hτ.2]
    · refine hc4.congr fun τ hτ ↦ ?_
      by_cases h : τ ≤ 3
      · have heq : τ = 3 := le_antisymm h hτ.1
        simp [heq, hseg34]
      · simp [h]
  have hunion : Set.Icc (0 : ℝ) 4 = Set.Icc 0 2 ∪ Set.Icc 2 4 :=
    (Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  rw [hunion]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · exact h12.congr fun τ hτ ↦ by
      simp only [degenBisCurve]
      by_cases h1 : τ ≤ 1
      · simp [h1]
      · simp [h1, hτ.2]
  · refine h34.congr fun τ hτ ↦ ?_
    simp only [degenBisCurve]
    by_cases h1 : τ ≤ 1
    · linarith [hτ.1]
    · by_cases h2 : τ ≤ 2
      · have heq : τ = 2 := le_antisymm h2 hτ.1
        subst heq
        split_ifs <;> first | exact hseg23 | (exfalso; norm_num at *)
      · simp [h1, h2]

private lemma degenBisCurve_dist_continuousOn {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ unitSquarePolygon.strictInt) :
    ContinuousOn (fun τ ↦ hilbertDist unitSquarePolygon.toFullConvexBody (degenBisCurve τ) q)
      (Set.Icc 0 4) := by
  have hne : (Finset.univ : Finset (Fin unitSquarePolygon.numEdges)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by decide⟩⟩
  have hform : ∀ τ ∈ Set.Icc (0 : ℝ) 4,
      hilbertDist unitSquarePolygon.toFullConvexBody (degenBisCurve τ) q =
        (1 / 2 : ℝ) * Real.log (
          Finset.univ.sup' hne
            (fun i : Fin unitSquarePolygon.numEdges ↦
              lineEval (unitSquarePolygon.lines i) (degenBisCurve τ) /
                lineEval (unitSquarePolygon.lines i) q) *
          Finset.univ.sup' hne
            (fun j : Fin unitSquarePolygon.numEdges ↦
              lineEval (unitSquarePolygon.lines j) q /
                lineEval (unitSquarePolygon.lines j) (degenBisCurve τ))) := by
    intro τ hτ
    have hexp := unitSquarePolygon.exp_two_hilbertDist_eq_sup (degenBisCurve_mem_strictInt hτ) hq
    have hlog := congrArg Real.log hexp
    rw [Real.log_exp] at hlog
    linarith
  refine ContinuousOn.congr ?_ hform
  have hsup_cont : ∀ (F : Fin unitSquarePolygon.numEdges → ℝ → ℝ),
      (∀ i, ContinuousOn (F i) (Set.Icc 0 4)) →
      ContinuousOn (fun τ ↦ Finset.univ.sup' hne (fun i ↦ F i τ)) (Set.Icc 0 4) := by
    intro F hF
    have heq : (fun τ ↦ Finset.univ.sup' hne (fun i ↦ F i τ)) =
        fun τ ↦ max (max (F 0 τ) (F 1 τ)) (max (F 2 τ) (F 3 τ)) := by
      ext τ
      exact unitSquare_finset_sup_eq (fun i ↦ F i τ) hne
    have hmax : ∀ {g h : ℝ → ℝ}, ContinuousOn g (Set.Icc 0 4) → ContinuousOn h (Set.Icc 0 4) →
        ContinuousOn (fun τ ↦ max (g τ) (h τ)) (Set.Icc 0 4) := by
      intro g h hg hh
      have hform : (fun τ ↦ max (g τ) (h τ)) = fun τ ↦ (g τ + h τ + |g τ - h τ|) / 2 := by
        ext τ
        rcases le_total (g τ) (h τ) with hle | hle
        · rw [max_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
        · rw [max_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
      rw [hform]
      exact ((hg.add hh).add (hg.sub hh).abs).div_const 2
    rw [heq]
    exact hmax (hmax (hF 0) (hF 1)) (hmax (hF 2) (hF 3))
  have hcA : ContinuousOn
      (fun τ ↦ Finset.univ.sup' hne
        (fun i : Fin unitSquarePolygon.numEdges ↦
          lineEval (unitSquarePolygon.lines i) (degenBisCurve τ) /
            lineEval (unitSquarePolygon.lines i) q))
      (Set.Icc 0 4) :=
    hsup_cont _ fun i ↦
      ContinuousOn.div_const
        ((continuous_lineEval _).comp_continuousOn degenBisCurve_continuousOn) _
  have hcB : ContinuousOn
      (fun τ ↦ Finset.univ.sup' hne
        (fun j : Fin unitSquarePolygon.numEdges ↦
          lineEval (unitSquarePolygon.lines j) q /
            lineEval (unitSquarePolygon.lines j) (degenBisCurve τ)))
      (Set.Icc 0 4) :=
    hsup_cont _ fun j ↦ ContinuousOn.div continuousOn_const
      ((continuous_lineEval _).comp_continuousOn degenBisCurve_continuousOn) fun τ hτ ↦
        (ConvexPolygon.mem_strictInt_iff.mp (degenBisCurve_mem_strictInt hτ) j).ne'
  refine ContinuousOn.mul continuousOn_const (ContinuousOn.log (hcA.mul hcB) fun τ hτ ↦ ?_)
  have hpos_val : 0 < Real.exp
      (2 * hilbertDist unitSquarePolygon.toFullConvexBody (degenBisCurve τ) q) :=
    Real.exp_pos _
  rw [unitSquarePolygon.exp_two_hilbertDist_eq_sup (degenBisCurve_mem_strictInt hτ) hq] at hpos_val
  exact hpos_val.ne'

/-- **Necessity of general position in Lemma `lem: voronoi vertex` (`main.tex:411-425`)**:
In `unitSquarePolygon` with degenerate sites `s = (1/8, 1/8)` and `t = (1/4, 1/4)` (collinear
with the vanishing point `(0, 0)` of `E_0` and `E_2`), for EVERY point `r = (x, y)` in the open
box `(1/8, 1/4)^2` strictly between `s` and `t` (in particular, every point on `openSegment ℝ s t`),
there exist an interior center `c ∈ unitSquarePolygon.strictInt` and a radius `ρ > 0` such that
the Hilbert ball boundary `hilbertSphere unitSquarePolygon.toFullConvexBody c ρ` passes through
all three points `r`, `s`, and `t`. -/
theorem voronoiVertex_degenerate_counterexample :
    let s := pt2 (1 / 8) (1 / 8)
    let t := pt2 (1 / 4) (1 / 4)
    s ∈ unitSquarePolygon.strictInt ∧
    t ∈ unitSquarePolygon.strictInt ∧
    ¬ unitSquarePolygon.SitesInGeneralPosition s t ∧
    ∀ r : EuclideanSpace ℝ (Fin 2),
      1 / 8 < r 0 → r 0 < 1 / 4 → 1 / 8 < r 1 → r 1 < 1 / 4 →
      ∃ c ∈ unitSquarePolygon.strictInt, ∃ ρ > 0,
        r ∈ hilbertSphere unitSquarePolygon.toFullConvexBody c ρ ∧
        s ∈ hilbertSphere unitSquarePolygon.toFullConvexBody c ρ ∧
        t ∈ hilbertSphere unitSquarePolygon.toFullConvexBody c ρ := by
  intro s t
  have hs : s ∈ unitSquarePolygon.strictInt :=
    mem_unitSquare_strictInt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ht : t ∈ unitSquarePolygon.strictInt :=
    mem_unitSquare_strictInt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hnot_gp : ¬ unitSquarePolygon.SitesInGeneralPosition s t := by
    intro hgp
    have hnovan := ((ConvexPolygon.sitesInGeneralPosition_iff unitSquarePolygon s t).mp hgp).2 0 2
      (by intro h; exact absurd (congrArg Fin.val h) (by decide))
    apply hnovan
    rw [ConvexPolygon.onVanishingLine_iff]
    simp [s, t, lineEval_eq]
  refine ⟨hs, ht, hnot_gp, fun r hr0_lo hr0_hi hr1_lo hr1_hi ↦ ?_⟩
  have hr_int : r ∈ unitSquarePolygon.strictInt := by
    rw [ConvexPolygon.mem_strictInt_iff]
    intro i; fin_cases i <;> simp [lineEval_eq, unitSquarePolygon_lines_val] <;> linarith
  let Φ : ℝ → ℝ := fun τ ↦
    hilbertDist unitSquarePolygon.toFullConvexBody (degenBisCurve τ) r -
      hilbertDist unitSquarePolygon.toFullConvexBody (degenBisCurve τ) s
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 4) :=
    (degenBisCurve_dist_continuousOn hr_int).sub (degenBisCurve_dist_continuousOn hs)
  have hγ0_eq : degenBisCurve 0 = pt2 (1 / 16) (1 / 2) := by
    ext k; fin_cases k <;> simp [degenBisCurve, degenSeg1]
  have hγ4_eq : degenBisCurve 4 = pt2 (1 / 2) (1 / 16) := by
    have h4 : degenBisCurve 4 = degenSeg4 4 := by
      dsimp only [degenBisCurve]
      split_ifs <;> first | rfl | (exfalso; norm_num at *)
    rw [h4]
    ext k; fin_cases k <;> simp [degenSeg4] <;> norm_num
  have hval_c0_s :
      Real.exp (2 * hilbertDist unitSquarePolygon.toFullConvexBody
        (pt2 (1 / 16) (1 / 2)) s) = 8 := by
    have h := unitSquare_diag_sup_eq (1 / 16) (1 / 2) (1 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    change Real.exp (2 * hilbertDist unitSquarePolygon.toFullConvexBody _ (pt2 (1 / 8) (1 / 8))) = 8
    rw [h]; norm_num
  have hval_c1_s :
      Real.exp (2 * hilbertDist unitSquarePolygon.toFullConvexBody
        (pt2 (1 / 2) (1 / 16)) s) = 8 := by
    have h := unitSquare_diag_sym (1 / 16) (1 / 2) (1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    change Real.exp (2 * hilbertDist unitSquarePolygon.toFullConvexBody (pt2 (1 / 2) (1 / 16))
      (pt2 (1 / 8) (1 / 8))) = 8
    rw [h]; exact hval_c0_s
  have hval_c0_r := unitSquare_c0_r_eval hr0_lo hr0_hi hr1_lo hr1_hi
  have hval_c1_r := unitSquare_c1_r_eval hr0_lo hr0_hi hr1_lo hr1_hi
  have hex_τ : ∃ τ ∈ Set.Icc (0 : ℝ) 4, Φ τ = 0 := by
    rcases le_total (r 0) (r 1) with hle | hle
    · have hΦ0 : Φ 0 ≤ 0 := by
        simp only [Φ, hγ0_eq]
        have hexp_le : Real.exp (2 * hilbertDist unitSquarePolygon.toFullConvexBody
            (pt2 (1 / 16) (1 / 2)) r) ≤
            Real.exp (2 * hilbertDist unitSquarePolygon.toFullConvexBody
            (pt2 (1 / 16) (1 / 2)) s) := by
          rw [hval_c0_r, hval_c0_s]
          have : r 0 / r 1 ≤ 1 := (div_le_one (by linarith)).mpr hle
          linarith
        linarith [Real.exp_le_exp.mp hexp_le]
      have hΦ4 : 0 ≤ Φ 4 := by
        simp only [Φ, hγ4_eq]
        have hexp_le : Real.exp (2 * hilbertDist unitSquarePolygon.toFullConvexBody
            (pt2 (1 / 2) (1 / 16)) s) ≤
            Real.exp (2 * hilbertDist unitSquarePolygon.toFullConvexBody
            (pt2 (1 / 2) (1 / 16)) r) := by
          rw [hval_c1_r, hval_c1_s]
          have : 1 ≤ r 1 / r 0 := (one_le_div (by linarith)).mpr hle
          linarith
        linarith [Real.exp_le_exp.mp hexp_le]
      exact intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 4) hΦ_cont ⟨hΦ0, hΦ4⟩
    · have hΦ0 : 0 ≤ Φ 0 := by
        simp only [Φ, hγ0_eq]
        have hexp_le : Real.exp (2 * hilbertDist unitSquarePolygon.toFullConvexBody
            (pt2 (1 / 16) (1 / 2)) s) ≤
            Real.exp (2 * hilbertDist unitSquarePolygon.toFullConvexBody
            (pt2 (1 / 16) (1 / 2)) r) := by
          rw [hval_c0_r, hval_c0_s]
          have : 1 ≤ r 0 / r 1 := (one_le_div (by linarith)).mpr hle
          linarith
        linarith [Real.exp_le_exp.mp hexp_le]
      have hΦ4 : Φ 4 ≤ 0 := by
        simp only [Φ, hγ4_eq]
        have hexp_le : Real.exp (2 * hilbertDist unitSquarePolygon.toFullConvexBody
            (pt2 (1 / 2) (1 / 16)) r) ≤
            Real.exp (2 * hilbertDist unitSquarePolygon.toFullConvexBody
            (pt2 (1 / 2) (1 / 16)) s) := by
          rw [hval_c1_r, hval_c1_s]
          have : r 1 / r 0 ≤ 1 := (div_le_one (by linarith)).mpr hle
          linarith
        linarith [Real.exp_le_exp.mp hexp_le]
      exact intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 4) hΦ_cont ⟨hΦ4, hΦ0⟩
  obtain ⟨τ, hτ_mem, hΦ0⟩ := hex_τ
  let c := degenBisCurve τ
  let ρ := hilbertDist unitSquarePolygon.toFullConvexBody c s
  have hc_int : c ∈ unitSquarePolygon.strictInt := degenBisCurve_mem_strictInt hτ_mem
  have hcs_eq_ct : hilbertDist unitSquarePolygon.toFullConvexBody c s =
      hilbertDist unitSquarePolygon.toFullConvexBody c t := degenBisCurve_on_bisector hτ_mem
  have hcr_eq_cs : hilbertDist unitSquarePolygon.toFullConvexBody c r = ρ := by
    simp only [Φ] at hΦ0; dsimp only [c, ρ]; linarith
  have hρ_pos : 0 < ρ := by
    have hst : s ≠ t := by
      intro h; have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h
      simp only [s, t, pt2_zero] at this; norm_num at this
    have hc' : c ∈ unitSquarePolygon.toFullConvexBody.int := by
      rwa [unitSquarePolygon.toFullConvexBody_int]
    have hs' : s ∈ unitSquarePolygon.toFullConvexBody.int := by
      rwa [unitSquarePolygon.toFullConvexBody_int]
    have ht' : t ∈ unitSquarePolygon.toFullConvexBody.int := by
      rwa [unitSquarePolygon.toFullConvexBody_int]
    have hst_pos := hilbertDist_pos unitSquarePolygon.toFullConvexBody hs' ht' hst
    have htri := hilbertDist_triangle unitSquarePolygon.toFullConvexBody hs' hc' ht'
    rw [hilbertDist_comm unitSquarePolygon.toFullConvexBody hs' hc'] at htri
    dsimp only [ρ]; linarith
  refine ⟨c, hc_int, ρ, hρ_pos, ?_, ?_, ?_⟩
  · rw [mem_hilbertSphere_iff, unitSquarePolygon.toFullConvexBody_int]
    exact ⟨hr_int, hcr_eq_cs⟩
  · rw [mem_hilbertSphere_iff, unitSquarePolygon.toFullConvexBody_int]
    exact ⟨hs, rfl⟩
  · rw [mem_hilbertSphere_iff, unitSquarePolygon.toFullConvexBody_int]
    exact ⟨ht, hcs_eq_ct.symm⟩

end

end Papers.arxiv_2304_02745
