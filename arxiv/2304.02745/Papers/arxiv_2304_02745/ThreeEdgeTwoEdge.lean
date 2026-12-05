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


public import Papers.arxiv_2304_02745.ThreeEdgeConics

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Table 1 Witnesses, Normal-Cone Counterexamples, and Two-Edge Bisectors (`arXiv:2304.02745`)

Formalizes Table 1 (`main.tex:342-359`), the sharp necessity counterexamples for the normal-cone
hypothesis in Lemma `lem:3edgeAllConics`, and the unlabelled two-edge lemma (`main.tex:367-374`)
of Bumpus et al., *"Analysis of Dynamic Voronoi Diagrams in the Hilbert Metric"*
(`arXiv:2304.02745`).

## Main results

- **Table 1 (`main.tex:342-359`)**: `table1_ellipse_witness`, `table1_hyperbola_witness`,
  `table1_circle_witness`, and `table1_parabola_witness`.
- **Normal-cone counterexamples (`main.tex:325-333`)**: `threeEdge_mixed_unitSquare_always_ellipse`
  and `threeEdge_mixed_quad_always_hyperbola` (on `hyperbolaQuadPolygon` with pairwise
  non-parallel edges).
- **Unlabelled Two-Edge Lemma (`main.tex:367-374`)**: `twoEdge_bisector_linear`,
  `twoEdge_sector_bisector_linear`, and `twoEdge_sector_bisector_witness`.
-/

public section

open scoped Matrix
open EuclideanGeometry

namespace Papers.arxiv_2304_02745

section ThreeEdgeWitnesses

/-- Shared sector-membership and bisector verifier for the four Table 1 witnesses in
`unitSimplexPolygon` (`S°(s, t, E_0, E_1, E_1, E_2)`). -/
private lemma unitSimplex_table1_core (sx sy tx ty px py k : ℝ)
    (hall :
      0 < sx ∧ 0 < sy ∧ sx + sy < 1 ∧
      0 < tx ∧ 0 < ty ∧ tx + ty < 1 ∧
      0 < px ∧ 0 < py ∧ px + py < 1 ∧
      px ≠ sx ∧ px ≠ tx ∧
      sy < py ∧ (1 - px - py) * sy < py * (1 - sx - sy) ∧ px * sy < py * sx ∧
      1 - px - py < 1 - sx - sy ∧ sy * (1 - px - py) < (1 - sx - sy) * py ∧
      sx * (1 - px - py) < (1 - sx - sy) * px ∧
      1 - tx - ty < 1 - px - py ∧ py * (1 - tx - ty) < (1 - px - py) * ty ∧
      px * (1 - tx - ty) < (1 - px - py) * tx ∧
      px < tx ∧ ty * px < tx * py ∧ (1 - tx - ty) * px < tx * (1 - px - py) ∧
      ((1 - sx - sy) * (1 - tx - ty)) / (sy * tx) = k ∧
      px ^ 2 + (2 - k) * px * py + py ^ 2 - 2 * px - 2 * py + 1 = 0) :
    let s := pt2 sx sy
    let t := pt2 tx ty
    let p := pt2 px py
    s ∈ unitSimplexPolygon.strictInt ∧
    t ∈ unitSimplexPolygon.strictInt ∧
    p ∈ unitSimplexPolygon.openSector s t 0 1 1 2 ∧
    p ∈ hilbertBisector unitSimplexPolygon.toFullConvexBody s t ∧
    bisectorK (unitSimplexLines 0) (unitSimplexLines 1)
      (unitSimplexLines 1) (unitSimplexLines 2) s t = k := by
  obtain ⟨hsx, hsy, hs1, htx, hty, ht1, hpx, hpy, hp1, hpsx, hptx,
    hr1a, hr1b, hr1c, hr2a, hr2b, hr2c, hr3a, hr3b, hr3c, hr4a, hr4b, hr4c, hk, heval⟩ := hall
  intro s t p
  have hs : s ∈ unitSimplexPolygon.strictInt := by
    rw [ConvexPolygon.mem_strictInt_iff]
    intro i; fin_cases i <;>
      simp [s, lineEval_eq, unitSimplexPolygon_lines_val] <;> linarith
  have ht : t ∈ unitSimplexPolygon.strictInt := by
    rw [ConvexPolygon.mem_strictInt_iff]
    intro i; fin_cases i <;>
      simp [t, lineEval_eq, unitSimplexPolygon_lines_val] <;> linarith
  have hp : p ∈ unitSimplexPolygon.strictInt := by
    rw [ConvexPolygon.mem_strictInt_iff]
    intro i; fin_cases i <;>
      simp [p, lineEval_eq, unitSimplexPolygon_lines_val] <;> linarith
  have hps : p ≠ s := fun h ↦ hpsx (by simpa [p, s] using congrArg (fun u ↦ u 0) h)
  have hpt : p ≠ t := fun h ↦ hptx (by simpa [p, t] using congrArg (fun u ↦ u 0) h)
  have hp_sec : p ∈ unitSimplexPolygon.openSector s t 0 1 1 2 := by
    rw [ConvexPolygon.mem_openSector_iff]
    refine ⟨hp, hps, hpt, ?_, ?_, ?_, ?_⟩
    · rw [unitSimplexPolygon.rayExitPoint_mem_openEdge_iff hp hs hps 0]
      refine ⟨by simp [p, s, lineEval_eq]; linarith, fun j hj ↦ ?_⟩
      fin_cases j
      · exact (hj rfl).elim
      · simp [p, s, lineEval_eq, unitSimplexPolygon_lines_val]; nlinarith
      · simp [p, s, lineEval_eq, unitSimplexPolygon_lines_val]; nlinarith
    · rw [unitSimplexPolygon.rayExitPoint_mem_openEdge_iff hs hp hps.symm 1]
      refine ⟨by simp [p, s, lineEval_eq]; linarith, fun j hj ↦ ?_⟩
      fin_cases j
      · simp [p, s, lineEval_eq, unitSimplexPolygon_lines_val]; nlinarith
      · exact (hj rfl).elim
      · simp [p, s, lineEval_eq, unitSimplexPolygon_lines_val]; nlinarith
    · rw [unitSimplexPolygon.rayExitPoint_mem_openEdge_iff hp ht hpt 1]
      refine ⟨by simp [p, t, lineEval_eq]; linarith, fun j hj ↦ ?_⟩
      fin_cases j
      · simp [p, t, lineEval_eq, unitSimplexPolygon_lines_val]; nlinarith
      · exact (hj rfl).elim
      · simp [p, t, lineEval_eq, unitSimplexPolygon_lines_val]; nlinarith
    · rw [unitSimplexPolygon.rayExitPoint_mem_openEdge_iff ht hp hpt.symm 2]
      refine ⟨by simp [p, t, lineEval_eq]; linarith, fun j hj ↦ ?_⟩
      fin_cases j
      · simp [p, t, lineEval_eq, unitSimplexPolygon_lines_val]; nlinarith
      · simp [p, t, lineEval_eq, unitSimplexPolygon_lines_val]; nlinarith
      · exact (hj rfl).elim
  have hcls := unitSimplex_threeEdge_allConics hs ht
  have hk_eq : bisectorK (unitSimplexLines 0) (unitSimplexLines 1)
      (unitSimplexLines 1) (unitSimplexLines 2) s t = k := by
    rw [hcls.2.1]; simpa [s, t] using hk
  have hp_bis : p ∈ hilbertBisector unitSimplexPolygon.toFullConvexBody s t := by
    rw [sector_bisector_eq_zero_iff unitSimplexPolygon hs ht
      (unitSimplexPolygon.openSector_subset_sector s t 0 1 1 2 hp_sec)]
    change (sectorBisectorCoeffs (unitSimplexLines 0) (unitSimplexLines 1)
      (unitSimplexLines 1) (unitSimplexLines 2) s t).eval p = 0
    rw [hcls.2.2.1, hk_eq, ConicCoeffs.eval_eq]
    simp only [p, pt2_zero, pt2_one]
    linarith
  exact ⟨hs, ht, hp_sec, hp_bis, hk_eq⟩

/-- Mixed three-edge bisector conic in `unitSimplexPolygon` for `E_A = E_0, E_B = E_C = E_1,
E_D = E_2`. -/
noncomputable abbrev unitSimplexMixedCoeffs (s t : EuclideanSpace ℝ (Fin 2)) : ConicCoeffs :=
  sectorBisectorCoeffs (unitSimplexLines 0) (unitSimplexLines 1)
    (unitSimplexLines 1) (unitSimplexLines 2) s t

/-- **Table 1, Row 1 (`main.tex:349`, Ellipse)**: In `unitSimplexPolygon` with `s = (0.2, 0.2)`
and `t = (0.45, 0.4)`, the discriminant is `-3` (non-degenerate ellipse), and `p = (4/19, 9/19)`
lies strictly in the open 3-edge sector `S°(s, t, E_0, E_1, E_1, E_2)` and on the bisector. -/
theorem table1_ellipse_witness :
    let s := pt2 (1 / 5) (1 / 5)
    let t := pt2 (9 / 20) (2 / 5)
    let p := pt2 (4 / 19) (9 / 19)
    let Q := unitSimplexMixedCoeffs s t
    s ∈ unitSimplexPolygon.strictInt ∧ t ∈ unitSimplexPolygon.strictInt ∧
    p ∈ unitSimplexPolygon.openSector s t 0 1 1 2 ∧
    p ∈ hilbertBisector unitSimplexPolygon.toFullConvexBody s t ∧
    Q.discr = -3 ∧ Q.IsEllipse := by
  intro s t p Q
  obtain ⟨hs, ht, hp_sec, hp_bis, hk1⟩ :=
    unitSimplex_table1_core (1 / 5) (1 / 5) (9 / 20) (2 / 5) (4 / 19) (9 / 19) 1 (by norm_num)
  have hcls := unitSimplex_threeEdge_allConics hs ht
  exact ⟨hs, ht, hp_sec, hp_bis,
    by dsimp only [Q, unitSimplexMixedCoeffs]; rw [hcls.2.2.2.1, hk1]; norm_num,
    (hcls.2.2.2.2.2.1).mpr (by simp; norm_num)⟩

/-- **Table 1, Row 2 (`main.tex:351`, Hyperbola)**: In `unitSimplexPolygon` with `s = (0.2, 0.2)`
and `t = (0.25, 0.4)`, the discriminant is `0.84 = 21/25` (non-degenerate hyperbola), and
`p = (3/17, 28/85)` lies strictly in the open 3-edge sector `S°(s, t, E_0, E_1, E_1, E_2)` and on
the bisector. -/
theorem table1_hyperbola_witness :
    let s := pt2 (1 / 5) (1 / 5)
    let t := pt2 (1 / 4) (2 / 5)
    let p := pt2 (3 / 17) (28 / 85)
    let Q := unitSimplexMixedCoeffs s t
    s ∈ unitSimplexPolygon.strictInt ∧ t ∈ unitSimplexPolygon.strictInt ∧
    p ∈ unitSimplexPolygon.openSector s t 0 1 1 2 ∧
    p ∈ hilbertBisector unitSimplexPolygon.toFullConvexBody s t ∧
    Q.discr = 21 / 25 ∧ Q.IsHyperbola := by
  intro s t p Q
  obtain ⟨hs, ht, hp_sec, hp_bis, hk⟩ :=
    unitSimplex_table1_core (1 / 5) (1 / 5) (1 / 4) (2 / 5) (3 / 17) (28 / 85) (21 / 5)
      (by norm_num)
  have hcls := unitSimplex_threeEdge_allConics hs ht
  exact ⟨hs, ht, hp_sec, hp_bis,
    by dsimp only [Q, unitSimplexMixedCoeffs]; rw [hcls.2.2.2.1, hk]; norm_num,
    (hcls.2.2.2.2.2.2.2).mpr (by simp; norm_num)⟩

/-- **Table 1, Row 3 (`main.tex:353`, Circle)**: In `unitSimplexPolygon` with `s = (0.1, 0.15)`
and `t = (0.5, 0.3)`, the bisector is the exact unit circle `(x - 1)^2 + (y - 1)^2 = 1`
(`Q.A = Q.C = 1, Q.B = 0`, discriminant `-4`), and `p = (1/5, 2/5)` lies strictly in the open
3-edge sector and on the bisector. -/
theorem table1_circle_witness :
    let s := pt2 (1 / 10) (3 / 20)
    let t := pt2 (1 / 2) (3 / 10)
    let p := pt2 (1 / 5) (2 / 5)
    let Q := unitSimplexMixedCoeffs s t
    s ∈ unitSimplexPolygon.strictInt ∧ t ∈ unitSimplexPolygon.strictInt ∧
    p ∈ unitSimplexPolygon.openSector s t 0 1 1 2 ∧
    p ∈ hilbertBisector unitSimplexPolygon.toFullConvexBody s t ∧
    Q = ⟨1, 0, 1, -2, -2, 1⟩ ∧ Q.discr = -4 ∧ Q.IsEllipse := by
  intro s t p Q
  obtain ⟨hs, ht, hp_sec, hp_bis, hk2⟩ :=
    unitSimplex_table1_core (1 / 10) (3 / 20) (1 / 2) (3 / 10) (1 / 5) (2 / 5) 2 (by norm_num)
  have hcls := unitSimplex_threeEdge_allConics hs ht
  exact ⟨hs, ht, hp_sec, hp_bis,
    by dsimp only [Q, unitSimplexMixedCoeffs]; rw [hcls.2.2.1, hk2]; norm_num,
    by dsimp only [Q, unitSimplexMixedCoeffs]; rw [hcls.2.2.2.1, hk2]; norm_num,
    (hcls.2.2.2.2.2.1).mpr (by simp; norm_num)⟩

/-- **Table 1, Row 4 (`main.tex:355`, Parabola)**: In `unitSimplexPolygon` with `s = (0.1, 0.1)`
and `t = (0.2, 0.7)`, the discriminant is `0` (non-degenerate parabola), and `p = (9/100, 49/100)`
lies strictly in the open 3-edge sector and on the bisector. -/
theorem table1_parabola_witness :
    let s := pt2 (1 / 10) (1 / 10)
    let t := pt2 (1 / 5) (7 / 10)
    let p := pt2 (9 / 100) (49 / 100)
    let Q := unitSimplexMixedCoeffs s t
    s ∈ unitSimplexPolygon.strictInt ∧ t ∈ unitSimplexPolygon.strictInt ∧
    p ∈ unitSimplexPolygon.openSector s t 0 1 1 2 ∧
    p ∈ hilbertBisector unitSimplexPolygon.toFullConvexBody s t ∧
    Q.discr = 0 ∧ Q.IsParabola := by
  intro s t p Q
  obtain ⟨hs, ht, hp_sec, hp_bis, hk4⟩ :=
    unitSimplex_table1_core (1 / 10) (1 / 10) (1 / 5) (7 / 10) (9 / 100) (49 / 100) 4 (by norm_num)
  have hcls := unitSimplex_threeEdge_allConics hs ht
  exact ⟨hs, ht, hp_sec, hp_bis,
    by dsimp only [Q, unitSimplexMixedCoeffs]; rw [hcls.2.2.2.1, hk4]; norm_num,
    (hcls.2.2.2.2.2.2.1).mpr (by simp; norm_num)⟩

/-- Necessity of the non-parallel / normal-cone hypothesis in Lemma `lem:3edgeAllConics`
(`main.tex:325-333`): in `unitSquarePolygon` with parallel non-shared edges `E_A = {x = 0}`,
`E_D = {x = 1}` and shared edge `E_B = E_C = {y = 1}`, the bisector is ALWAYS a non-degenerate
ellipse (`discr = -4 k < 0`) for EVERY pair of interior sites `s, t ∈ (0, 1)^2` (never a parabola
or hyperbola), witnessed by an explicit open-sector bisector point. -/
theorem threeEdge_mixed_unitSquare_always_ellipse :
    (∀ s ∈ unitSquarePolygon.strictInt, ∀ t ∈ unitSquarePolygon.strictInt,
      let Q := sectorBisectorCoeffs (unitSquareLines 0) (unitSquareLines 3)
        (unitSquareLines 3) (unitSquareLines 1) s t
      Q.IsEllipse ∧ ¬ Q.IsParabola ∧ ¬ Q.IsHyperbola) ∧
    (let s := pt2 (1 / 4) (1 / 2)
     let t := pt2 (1 / 3) (11 / 12)
     let p := pt2 (1 / 2) (3 / 4)
     s ∈ unitSquarePolygon.strictInt ∧ t ∈ unitSquarePolygon.strictInt ∧
     p ∈ unitSquarePolygon.openSector s t 0 3 3 1 ∧
     p ∈ hilbertBisector unitSquarePolygon.toFullConvexBody s t) := by
  constructor
  · intro s hs t ht Q
    have hs' := ConvexPolygon.mem_strictInt_iff.mp hs
    have ht' := ConvexPolygon.mem_strictInt_iff.mp ht
    have hk : 0 < bisectorK (unitSquareLines 0) (unitSquareLines 3)
        (unitSquareLines 3) (unitSquareLines 1) s t := by
      rw [bisectorK_eq]; exact div_pos (mul_pos (hs' 3) (ht' 3)) (mul_pos (hs' 0) (ht' 1))
    have hdiscr : Q.discr = -4 * bisectorK (unitSquareLines 0) (unitSquareLines 3)
        (unitSquareLines 3) (unitSquareLines 1) s t := by
      change (sectorBisectorCoeffs _ _ _ _ s t).discr = _
      rw [threeEdge_mixed_discr_eq]
      simp [lineNormalDet_eq]
      ring
    have hnd : Q.IsNondegenerate :=
      threeEdge_mixed_isNondegenerate unitSquarePolygon hs ht
        (by intro h; exact absurd (congrArg Fin.val h) (by decide))
        (by intro h; exact absurd (congrArg Fin.val h) (by decide))
        (by intro h; exact absurd (congrArg Fin.val h) (by decide))
    have hneg : Q.discr < 0 := by linarith
    refine ⟨(ConicCoeffs.isEllipse_iff Q).mpr ⟨hnd, hneg⟩,
      fun h ↦ by linarith [(ConicCoeffs.isParabola_iff Q).mp h |>.2],
      fun h ↦ by linarith [(ConicCoeffs.isHyperbola_iff Q).mp h |>.2]⟩
  · intro s t p
    have hs : s ∈ unitSquarePolygon.strictInt := by
      rw [ConvexPolygon.mem_strictInt_iff]
      intro i; fin_cases i <;>
        simp [s, lineEval_eq, unitSquarePolygon_lines_val] <;> norm_num
    have ht : t ∈ unitSquarePolygon.strictInt := by
      rw [ConvexPolygon.mem_strictInt_iff]
      intro i; fin_cases i <;>
        simp [t, lineEval_eq, unitSquarePolygon_lines_val] <;> norm_num
    have hp : p ∈ unitSquarePolygon.strictInt := by
      rw [ConvexPolygon.mem_strictInt_iff]
      intro i; fin_cases i <;>
        simp [p, lineEval_eq, unitSquarePolygon_lines_val] <;> norm_num
    have hps : p ≠ s := by
      intro h; have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h
      simp [p, s] at this
    have hpt : p ≠ t := by
      intro h; have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h
      simp [p, t] at this
    have hp_sec : p ∈ unitSquarePolygon.openSector s t 0 3 3 1 := by
      rw [ConvexPolygon.mem_openSector_iff]
      refine ⟨hp, hps, hpt, ?_, ?_, ?_, ?_⟩
      · rw [unitSquarePolygon.rayExitPoint_mem_openEdge_iff hp hs hps 0]
        refine ⟨by simp [p, s, lineEval_eq]; norm_num, fun j hj ↦ ?_⟩
        fin_cases j <;>
          first
          | exact (hj rfl).elim
          | (simp [p, s, lineEval_eq, unitSquarePolygon_lines_val]; norm_num)
      · rw [unitSquarePolygon.rayExitPoint_mem_openEdge_iff hs hp hps.symm 3]
        refine ⟨by simp [p, s, lineEval_eq]; norm_num, fun j hj ↦ ?_⟩
        fin_cases j <;>
          first
          | exact (hj rfl).elim
          | (simp [p, s, lineEval_eq, unitSquarePolygon_lines_val]; norm_num)
      · rw [unitSquarePolygon.rayExitPoint_mem_openEdge_iff hp ht hpt 3]
        refine ⟨by simp [p, t, lineEval_eq]; norm_num, fun j hj ↦ ?_⟩
        fin_cases j <;>
          first
          | exact (hj rfl).elim
          | (simp [p, t, lineEval_eq, unitSquarePolygon_lines_val]; norm_num)
      · rw [unitSquarePolygon.rayExitPoint_mem_openEdge_iff ht hp hpt.symm 1]
        refine ⟨by simp [p, t, lineEval_eq]; norm_num, fun j hj ↦ ?_⟩
        fin_cases j <;>
          first
          | exact (hj rfl).elim
          | (simp [p, t, lineEval_eq, unitSquarePolygon_lines_val]; norm_num)
    have hp_bis : p ∈ hilbertBisector unitSquarePolygon.toFullConvexBody s t := by
      rw [sector_bisector_eq_zero_iff unitSquarePolygon hs ht
        (unitSquarePolygon.openSector_subset_sector s t 0 3 3 1 hp_sec),
        sectorBisectorCoeffs_eval, bisectorK_eq]
      simp [p, s, t, lineEval_eq]
      norm_num
    exact ⟨hs, ht, hp_sec, hp_bis⟩

/-- Edge lines of the strictly convex quadrilateral
`{y ≥ 0, x + y - 2 ≥ 0, 2x + y - 3 ≥ 0, 10 - x - 2y ≥ 0}` with pairwise non-parallel edges,
demonstrating that even with pairwise non-parallel edges, a mixed 3-edge sector violating the
normal-cone condition `Δ(l_B, l_A) * Δ(l_B, l_D) < 0` is always a hyperbola. -/
def hyperbolaQuadLines : Fin 4 → (Fin 3 → ℝ)
  | 0 => ![0, 1, 0]
  | 1 => ![1, 1, -2]
  | 2 => ![2, 1, -3]
  | 3 => ![-1, -2, 10]

@[simp] theorem hyperbolaQuadLines_zero : hyperbolaQuadLines 0 = ![0, 1, 0] := by rfl
@[simp] theorem hyperbolaQuadLines_one : hyperbolaQuadLines 1 = ![1, 1, -2] := by rfl
@[simp] theorem hyperbolaQuadLines_two : hyperbolaQuadLines 2 = ![2, 1, -3] := by rfl
@[simp] theorem hyperbolaQuadLines_three : hyperbolaQuadLines 3 = ![-1, -2, 10] := by rfl

/-- Compact convex quadrilateral `hyperbolaQuadPolygon` with four pairwise non-parallel edges. -/
@[expose]
def hyperbolaQuadPolygon : ConvexPolygon where
  numEdges := 4
  three_le := by decide
  lines := hyperbolaQuadLines
  normal_ne_zero := by
    intro i; fin_cases i <;> simp [hyperbolaQuadLines]
  isBounded_carrier := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
    refine ⟨15, fun p hp ↦ ?_⟩
    have h0 : 0 ≤ p 1 := by simpa [lineEval_eq, hyperbolaQuadLines] using hp 0
    have h2 : 3 ≤ 2 * p 0 + p 1 := by
      have := hp 2; simp [lineEval_eq, hyperbolaQuadLines] at this; linarith
    have h3 : p 0 + 2 * p 1 ≤ 10 := by
      have := hp 3; simp [lineEval_eq, hyperbolaQuadLines] at this; linarith
    have hx_le : p 0 ≤ 10 := by linarith
    have hx_ge : -2 ≤ p 0 := by linarith
    have hy_le : p 1 ≤ 6 := by linarith
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖p‖ ^ 2 ≤ 15 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith
    nlinarith [norm_nonneg p]
  strictInterior_nonempty := by
    refine ⟨pt2 (5 / 2) (1 / 4), fun i ↦ ?_⟩
    fin_cases i <;> simp [lineEval_eq, hyperbolaQuadLines] <;> norm_num
  irredundant := by
    intro i; fin_cases i
    · refine ⟨pt2 3 0, by simp [lineEval_eq, hyperbolaQuadLines], fun j hj ↦ ?_⟩
      fin_cases j
      · exact (hj rfl).elim
      · simp [lineEval_eq, hyperbolaQuadLines]; norm_num
      · simp [lineEval_eq, hyperbolaQuadLines]
      · simp [lineEval_eq, hyperbolaQuadLines]; norm_num
    · refine ⟨pt2 (3 / 2) (1 / 2), by simp [lineEval_eq, hyperbolaQuadLines]; norm_num,
        fun j hj ↦ ?_⟩
      fin_cases j
      · simp [lineEval_eq, hyperbolaQuadLines]
      · exact (hj rfl).elim
      · simp [lineEval_eq, hyperbolaQuadLines]; norm_num
      · simp [lineEval_eq, hyperbolaQuadLines]; norm_num
    · refine ⟨pt2 (1 / 4) (5 / 2), by simp [lineEval_eq, hyperbolaQuadLines]; norm_num,
        fun j hj ↦ ?_⟩
      fin_cases j
      · simp [lineEval_eq, hyperbolaQuadLines]
      · simp [lineEval_eq, hyperbolaQuadLines]; norm_num
      · exact (hj rfl).elim
      · simp [lineEval_eq, hyperbolaQuadLines]; norm_num
    · refine ⟨pt2 4 3, by simp [lineEval_eq, hyperbolaQuadLines]; norm_num, fun j hj ↦ ?_⟩
      fin_cases j
      · simp [lineEval_eq, hyperbolaQuadLines]
      · simp [lineEval_eq, hyperbolaQuadLines]; norm_num
      · simp [lineEval_eq, hyperbolaQuadLines]
      · exact (hj rfl).elim

@[simp] theorem hyperbolaQuadPolygon_lines_0 :
    hyperbolaQuadPolygon.lines 0 = ![0, 1, 0] := by rfl
@[simp] theorem hyperbolaQuadPolygon_lines_1 :
    hyperbolaQuadPolygon.lines 1 = ![1, 1, -2] := by rfl
@[simp] theorem hyperbolaQuadPolygon_lines_2 :
    hyperbolaQuadPolygon.lines 2 = ![2, 1, -3] := by rfl
@[simp] theorem hyperbolaQuadPolygon_lines_3 :
    hyperbolaQuadPolygon.lines 3 = ![-1, -2, 10] := by rfl
@[simp] theorem hyperbolaQuadLines_poly_0 :
    hyperbolaQuadLines (0 : Fin hyperbolaQuadPolygon.numEdges) = ![0, 1, 0] := by rfl
@[simp] theorem hyperbolaQuadLines_poly_1 :
    hyperbolaQuadLines (1 : Fin hyperbolaQuadPolygon.numEdges) = ![1, 1, -2] := by rfl
@[simp] theorem hyperbolaQuadLines_poly_2 :
    hyperbolaQuadLines (2 : Fin hyperbolaQuadPolygon.numEdges) = ![2, 1, -3] := by rfl
@[simp] theorem hyperbolaQuadLines_poly_3 :
    hyperbolaQuadLines (3 : Fin hyperbolaQuadPolygon.numEdges) = ![-1, -2, 10] := by rfl

/-- Necessity of the normal-cone condition in Lemma `lem:3edgeAllConics` (`main.tex:325-333`)
even when all edges are pairwise non-parallel: in `hyperbolaQuadPolygon` on the mixed 3-edge
sector `(E_1, E_0, E_0, E_2)`, the discriminant is `k * (k + 8) > 0`, so the bisector is ALWAYS a
non-degenerate hyperbola for every pair of interior sites `s, t` (never an ellipse or parabola),
witnessed by `s = (2, 3/8)`, `t = (149/56, 5/56)`, and `p = (5/2, 1/4)` in the open 3-edge sector
and on the bisector. -/
theorem threeEdge_mixed_quad_always_hyperbola :
    (∀ i j : Fin 4, i ≠ j →
      lineNormalDet (hyperbolaQuadLines i) (hyperbolaQuadLines j) ≠ 0) ∧
    (∀ s ∈ hyperbolaQuadPolygon.strictInt, ∀ t ∈ hyperbolaQuadPolygon.strictInt,
      let Q := sectorBisectorCoeffs (hyperbolaQuadLines 1) (hyperbolaQuadLines 0)
        (hyperbolaQuadLines 0) (hyperbolaQuadLines 2) s t
      Q.IsHyperbola ∧ ¬ Q.IsEllipse ∧ ¬ Q.IsParabola) ∧
    (let s := pt2 2 (3 / 8)
     let t := pt2 (149 / 56) (5 / 56)
     let p := pt2 (5 / 2) (1 / 4)
     s ∈ hyperbolaQuadPolygon.strictInt ∧ t ∈ hyperbolaQuadPolygon.strictInt ∧
     p ∈ hyperbolaQuadPolygon.openSector s t 1 0 0 2 ∧
     p ∈ hilbertBisector hyperbolaQuadPolygon.toFullConvexBody s t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simp [lineNormalDet_eq]
    · simp [lineNormalDet_eq]
    · simp [lineNormalDet_eq]
    · simp [lineNormalDet_eq]
    · exact (hij rfl).elim
    · simp [lineNormalDet_eq]; norm_num
    · simp [lineNormalDet_eq]; norm_num
    · simp [lineNormalDet_eq]
    · simp [lineNormalDet_eq]; norm_num
    · exact (hij rfl).elim
    · simp [lineNormalDet_eq]; norm_num
    · simp [lineNormalDet_eq]
    · simp [lineNormalDet_eq]; norm_num
    · simp [lineNormalDet_eq]; norm_num
    · exact (hij rfl).elim
  · intro s hs t ht Q
    have hs' := ConvexPolygon.mem_strictInt_iff.mp hs
    have ht' := ConvexPolygon.mem_strictInt_iff.mp ht
    let k := bisectorK (hyperbolaQuadLines 1) (hyperbolaQuadLines 0)
      (hyperbolaQuadLines 0) (hyperbolaQuadLines 2) s t
    have hk : 0 < k := by
      rw [show k = bisectorK _ _ _ _ s t from rfl, bisectorK_eq]
      exact div_pos (mul_pos (hs' 0) (ht' 0)) (mul_pos (hs' 1) (ht' 2))
    have hdiscr : Q.discr = k * (k + 8) := by
      change (sectorBisectorCoeffs _ _ _ _ s t).discr = _
      rw [threeEdge_mixed_discr_eq]
      change k * (k * (lineNormalDet (hyperbolaQuadLines 1) (hyperbolaQuadLines 2)) ^ 2 +
        4 * lineNormalDet (hyperbolaQuadLines 0) (hyperbolaQuadLines 1) *
          lineNormalDet (hyperbolaQuadLines 0) (hyperbolaQuadLines 2)) = _
      simp only [lineNormalDet_eq, hyperbolaQuadLines_zero, hyperbolaQuadLines_one,
        hyperbolaQuadLines_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hnd : Q.IsNondegenerate :=
      threeEdge_mixed_isNondegenerate hyperbolaQuadPolygon hs ht (iA := 1) (iB := 0) (iD := 2)
        (by intro h; exact absurd (congrArg Fin.val h) (by decide))
        (by intro h; exact absurd (congrArg Fin.val h) (by decide))
        (by intro h; exact absurd (congrArg Fin.val h) (by decide))
    have hpos : 0 < Q.discr := by rw [hdiscr]; nlinarith
    refine ⟨(ConicCoeffs.isHyperbola_iff Q).mpr ⟨hnd, hpos⟩,
      fun h ↦ by linarith [(ConicCoeffs.isEllipse_iff Q).mp h |>.2],
      fun h ↦ by linarith [(ConicCoeffs.isParabola_iff Q).mp h |>.2]⟩
  · intro s t p
    have hs : s ∈ hyperbolaQuadPolygon.strictInt := by
      rw [ConvexPolygon.mem_strictInt_iff]
      intro i; fin_cases i <;>
        simp [s, lineEval_eq, hyperbolaQuadPolygon,
          hyperbolaQuadLines_one] <;> norm_num
    have ht : t ∈ hyperbolaQuadPolygon.strictInt := by
      rw [ConvexPolygon.mem_strictInt_iff]
      intro i; fin_cases i <;>
        simp [t, lineEval_eq, hyperbolaQuadPolygon,
          hyperbolaQuadLines_one] <;> norm_num
    have hp : p ∈ hyperbolaQuadPolygon.strictInt := by
      rw [ConvexPolygon.mem_strictInt_iff]
      intro i; fin_cases i <;>
        simp [p, lineEval_eq, hyperbolaQuadPolygon,
          hyperbolaQuadLines_one] <;> norm_num
    have hps : p ≠ s := by
      intro h; have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h
      simp [p, s] at this; norm_num at this
    have hpt : p ≠ t := by
      intro h; have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h
      simp [p, t] at this; norm_num at this
    have hp_sec : p ∈ hyperbolaQuadPolygon.openSector s t 1 0 0 2 := by
      rw [ConvexPolygon.mem_openSector_iff]
      refine ⟨hp, hps, hpt, ?_, ?_, ?_, ?_⟩
      · rw [hyperbolaQuadPolygon.rayExitPoint_mem_openEdge_iff hp hs hps 1]
        refine ⟨by simp [p, s, lineEval_eq, hyperbolaQuadPolygon]; norm_num,
          fun j hj ↦ ?_⟩
        fin_cases j
        · simp [p, s, lineEval_eq, hyperbolaQuadPolygon]; norm_num
        · exact (hj rfl).elim
        · simp [p, s, lineEval_eq, hyperbolaQuadPolygon]; norm_num
        · simp [p, s, lineEval_eq, hyperbolaQuadPolygon]; norm_num
      · rw [hyperbolaQuadPolygon.rayExitPoint_mem_openEdge_iff hs hp hps.symm 0]
        refine ⟨by simp [p, s, lineEval_eq, hyperbolaQuadPolygon]; norm_num,
          fun j hj ↦ ?_⟩
        fin_cases j
        · exact (hj rfl).elim
        · simp [p, s, lineEval_eq, hyperbolaQuadPolygon]; norm_num
        · simp [p, s, lineEval_eq, hyperbolaQuadPolygon]; norm_num
        · simp [p, s, lineEval_eq, hyperbolaQuadPolygon]; norm_num
      · rw [hyperbolaQuadPolygon.rayExitPoint_mem_openEdge_iff hp ht hpt 0]
        refine ⟨by simp [p, t, lineEval_eq, hyperbolaQuadPolygon]; norm_num,
          fun j hj ↦ ?_⟩
        fin_cases j
        · exact (hj rfl).elim
        · simp [p, t, lineEval_eq, hyperbolaQuadPolygon]; norm_num
        · simp [p, t, lineEval_eq, hyperbolaQuadPolygon]; norm_num
        · simp [p, t, lineEval_eq, hyperbolaQuadPolygon]; norm_num
      · rw [hyperbolaQuadPolygon.rayExitPoint_mem_openEdge_iff ht hp hpt.symm 2]
        refine ⟨by simp [p, t, lineEval_eq, hyperbolaQuadPolygon]; norm_num,
          fun j hj ↦ ?_⟩
        fin_cases j
        · simp [p, t, lineEval_eq, hyperbolaQuadPolygon]; norm_num
        · simp [p, t, lineEval_eq, hyperbolaQuadPolygon]; norm_num
        · exact (hj rfl).elim
        · simp [p, t, lineEval_eq, hyperbolaQuadPolygon]; norm_num
    have hp_bis : p ∈ hilbertBisector hyperbolaQuadPolygon.toFullConvexBody s t := by
      rw [sector_bisector_eq_zero_iff hyperbolaQuadPolygon hs ht
        (hyperbolaQuadPolygon.openSector_subset_sector s t 1 0 0 2 hp_sec),
        sectorBisectorCoeffs_eval, bisectorK_eq]
      simp [p, s, t, lineEval_eq, hyperbolaQuadPolygon]
      norm_num
    exact ⟨hs, ht, hp_sec, hp_bis⟩

end ThreeEdgeWitnesses

section TwoEdgeLemma

/-- **Unlabelled Two-Edge Lemma (`main.tex:367-374`, algebraic form)**: With `E_A = E_D = {x = 0}`
(`![1, 0, 0]`) and `E_B = E_C = {y = 0}` (`![0, 1, 0]`), for any sites `s, t` and point `p` in
the positive quadrant (`x > 0, y > 0`), the bisector equation reduces to `-k x^2 + y^2 = 0` with
`k = (s_y / t_x) * (t_y / s_x) > 0`, whose unique positive-quadrant branch is the straight line
`y = √k * x` passing through the vanishing point `(0, 0)`. -/
theorem twoEdge_bisector_linear {s t p : EuclideanSpace ℝ (Fin 2)}
    (hsx : 0 < s 0) (hsy : 0 < s 1) (htx : 0 < t 0) (hty : 0 < t 1)
    (hpx : 0 < p 0) (hpy : 0 < p 1) :
    let k : ℝ := (s 1 / t 0) * (t 1 / s 0)
    let Q := sectorBisectorCoeffs ![1, 0, 0] ![0, 1, 0] ![0, 1, 0] ![1, 0, 0] s t
    0 < k ∧
    Q = ⟨-k, 0, 1, 0, 0, 0⟩ ∧
    (Q.eval p = 0 ↔ p 1 = Real.sqrt k * p 0) ∧
    (0 : ℝ) = Real.sqrt k * 0 := by
  intro k Q
  have hk_pos : 0 < k := by positivity
  have hk_eq : bisectorK ![1, 0, 0] ![0, 1, 0] ![0, 1, 0] ![1, 0, 0] s t = k := by
    rw [bisectorK_eq]
    simp only [lineEval_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    dsimp only [k]
    field_simp [hsx.ne', htx.ne']
    ring
  have hQ : Q = ⟨-k, 0, 1, 0, 0, 0⟩ := by
    change sectorBisectorCoeffs _ _ _ _ s t = _
    rw [sectorBisectorCoeffs_eq, hk_eq]
    ext <;> simp
  refine ⟨hk_pos, hQ, ?_, by ring⟩
  rw [hQ, ConicCoeffs.eval_eq]
  dsimp only
  have hsq : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk_pos.le
  have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have hfac : -k * p 0 ^ 2 + 0 * p 0 * p 1 + 1 * p 1 ^ 2 + 0 * p 0 + 0 * p 1 + 0 =
      (p 1 - Real.sqrt k * p 0) * (p 1 + Real.sqrt k * p 0) := by
    nlinarith [hsq]
  rw [hfac, mul_eq_zero]
  have hsum_pos : 0 < p 1 + Real.sqrt k * p 0 := by positivity
  constructor
  · rintro (h | h)
    · linarith
    · linarith
  · intro h; left; linarith

/-- **Unlabelled Two-Edge Lemma (`main.tex:367-374`, polygon-sector form)**: In any `ConvexPolygon`
`P` having edge `iA` on `x = 0` (`![1, 0, 0]`) and edge `iB` on `y = 0` (`![0, 1, 0]`), for any
interior sites `s, t` and any `p ∈ P.sector s t iA iB iB iA`, `p` lies on the Hilbert bisector
iff `p 1 = Real.sqrt ((s 1 / t 0) * (t 1 / s 0)) * p 0`. -/
theorem twoEdge_sector_bisector_linear (P : ConvexPolygon)
    {iA iB : Fin P.numEdges} (hlA : P.lines iA = ![1, 0, 0]) (hlB : P.lines iB = ![0, 1, 0])
    {s t : EuclideanSpace ℝ (Fin 2)} (hs : s ∈ P.strictInt) (ht : t ∈ P.strictInt)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ P.sector s t iA iB iB iA) :
    p ∈ hilbertBisector P.toFullConvexBody s t ↔
      p 1 = Real.sqrt ((s 1 / t 0) * (t 1 / s 0)) * p 0 := by
  have hs' := ConvexPolygon.mem_strictInt_iff.mp hs
  have ht' := ConvexPolygon.mem_strictInt_iff.mp ht
  have hp' := ConvexPolygon.mem_strictInt_iff.mp (ConvexPolygon.mem_sector_iff.mp hp).1
  have hsx : 0 < s 0 := by simpa [hlA, lineEval_eq] using hs' iA
  have hsy : 0 < s 1 := by simpa [hlB, lineEval_eq] using hs' iB
  have htx : 0 < t 0 := by simpa [hlA, lineEval_eq] using ht' iA
  have hty : 0 < t 1 := by simpa [hlB, lineEval_eq] using ht' iB
  have hpx : 0 < p 0 := by simpa [hlA, lineEval_eq] using hp' iA
  have hpy : 0 < p 1 := by simpa [hlB, lineEval_eq] using hp' iB
  rw [sector_bisector_eq_zero_iff P hs ht hp, hlA, hlB]
  exact (twoEdge_bisector_linear hsx hsy htx hty hpx hpy).2.2.1

/-- Non-degenerate concrete witness for the unlabelled two-edge lemma (`main.tex:367-374`) in
`unitSquarePolygon`: `s = (1/16, 1/2)`, `t = (1/4, 1/8)` (`k = 4`, `√k = 2`), and `p = (1/8, 1/4)`
lies in the open 2-edge sector `S°(s, t, E_0, E_2, E_2, E_0)` and on the bisector `y = 2x`. -/
theorem twoEdge_sector_bisector_witness :
    let s := pt2 (1 / 16) (1 / 2)
    let t := pt2 (1 / 4) (1 / 8)
    let p := pt2 (1 / 8) (1 / 4)
    s ∈ unitSquarePolygon.strictInt ∧
    t ∈ unitSquarePolygon.strictInt ∧
    p ∈ unitSquarePolygon.openSector s t 0 2 2 0 ∧
    p ∈ hilbertBisector unitSquarePolygon.toFullConvexBody s t ∧
    p 1 = Real.sqrt ((s 1 / t 0) * (t 1 / s 0)) * p 0 := by
  intro s t p
  have hs : s ∈ unitSquarePolygon.strictInt := by
    rw [ConvexPolygon.mem_strictInt_iff]
    intro i; fin_cases i <;>
      simp [s, lineEval_eq, unitSquarePolygon_lines_val] <;> norm_num
  have ht : t ∈ unitSquarePolygon.strictInt := by
    rw [ConvexPolygon.mem_strictInt_iff]
    intro i; fin_cases i <;>
      simp [t, lineEval_eq, unitSquarePolygon_lines_val] <;> norm_num
  have hp : p ∈ unitSquarePolygon.strictInt := by
    rw [ConvexPolygon.mem_strictInt_iff]
    intro i; fin_cases i <;>
      simp [p, lineEval_eq, unitSquarePolygon_lines_val] <;> norm_num
  have hps : p ≠ s := by
    intro h; have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h
    simp [p, s] at this
  have hpt : p ≠ t := by
    intro h; have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h
    simp [p, t] at this
  have hp_sec : p ∈ unitSquarePolygon.openSector s t 0 2 2 0 := by
    rw [ConvexPolygon.mem_openSector_iff]
    refine ⟨hp, hps, hpt, ?_, ?_, ?_, ?_⟩
    · rw [unitSquarePolygon.rayExitPoint_mem_openEdge_iff hp hs hps 0]
      refine ⟨by simp [p, s, lineEval_eq]; norm_num, fun j hj ↦ ?_⟩
      fin_cases j <;>
        first
        | exact (hj rfl).elim
        | (simp [p, s, lineEval_eq, unitSquarePolygon_lines_val]; norm_num)
    · rw [unitSquarePolygon.rayExitPoint_mem_openEdge_iff hs hp hps.symm 2]
      refine ⟨by simp [p, s, lineEval_eq]; norm_num, fun j hj ↦ ?_⟩
      fin_cases j <;>
        first
        | exact (hj rfl).elim
        | (simp [p, s, lineEval_eq, unitSquarePolygon_lines_val]; norm_num)
    · rw [unitSquarePolygon.rayExitPoint_mem_openEdge_iff hp ht hpt 2]
      refine ⟨by simp [p, t, lineEval_eq]; norm_num, fun j hj ↦ ?_⟩
      fin_cases j <;>
        first
        | exact (hj rfl).elim
        | (simp [p, t, lineEval_eq, unitSquarePolygon_lines_val]; norm_num)
    · rw [unitSquarePolygon.rayExitPoint_mem_openEdge_iff ht hp hpt.symm 0]
      refine ⟨by simp [p, t, lineEval_eq]; norm_num, fun j hj ↦ ?_⟩
      fin_cases j <;>
        first
        | exact (hj rfl).elim
        | (simp [p, t, lineEval_eq, unitSquarePolygon_lines_val]; norm_num)
  have hline : p 1 = Real.sqrt ((s 1 / t 0) * (t 1 / s 0)) * p 0 := by
    simp only [p, s, t, pt2_zero, pt2_one]
    have h4 : (1 / 2 : ℝ) / (1 / 4) * ((1 / 8) / (1 / 16)) = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]
    norm_num
  have hp_bis : p ∈ hilbertBisector unitSquarePolygon.toFullConvexBody s t :=
    (twoEdge_sector_bisector_linear unitSquarePolygon unitSquareLines_zero unitSquareLines_two
      hs ht (unitSquarePolygon.openSector_subset_sector s t 0 2 2 0 hp_sec)).mpr hline
  exact ⟨hs, ht, hp_sec, hp_bis, hline⟩

end TwoEdgeLemma

end Papers.arxiv_2304_02745
