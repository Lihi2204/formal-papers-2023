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


public import Papers.arxiv_2304_02745.ThreeEdgeTwoEdge

import Mathlib.Data.Finset.Card

/-!
# Two-Dimensional Hilbert Bisectors (`arXiv:2304.02745`)

Formalizes Lemma `lem:2DBisectors` (`main.tex:387-398`) of Bumpus et al., *"Analysis of Dynamic
Voronoi Diagrams in the Hilbert Metric"* (`arXiv:2304.02745`).

## Main results

- `twoDBisector_literal_sector_empty` and `twoDBisector_literal_iff_false`: refute the printed
  sector ordering `S(s, t, E_A, E_B, E_B, E_A)` (`main.tex:387, 391`), which is always empty
  whenever `s` and `t` lie on a line through the vanishing point of `E_A` and `E_B`.
- `twoDBisector_iff`: proves the sharp characterization that for distinct interior sites `s, t`,
  the Hilbert bisector contains an open Hilbert ball of positive radius iff there exist distinct
  edges `E_A ≠ E_B` with `P.OnVanishingLine iA iB s t` and nonempty matching-orientation open
  sector `P.openSector s t iA iB iA iB`.
-/

public section

open scoped InnerProductSpace Matrix
open EuclideanGeometry

namespace Papers.arxiv_2304_02745

section TwoDimensionalBisectors

/-- Helper: any nonempty open Euclidean ball in $\mathbb{R}^2$ contains a point avoiding any finite
collection of genuine affine lines (`l 0 ≠ 0 ∨ l 1 ≠ 0`). -/
private lemma exists_point_avoiding_lines {c : EuclideanSpace ℝ (Fin 2)} {ε : ℝ} (hε : 0 < ε)
    (L : Finset (Fin 3 → ℝ)) (hL : ∀ l ∈ L, l 0 ≠ 0 ∨ l 1 ≠ 0) :
    ∃ p ∈ Metric.ball c ε, ∀ l ∈ L, lineEval l p ≠ 0 := by
  let rootNat : (Fin 3 → ℝ) → ℕ := fun l ↦ ⌊-l 0 / l 1⌋₊
  have hcard1 : (L.image rootNat).card < (Finset.range (L.card + 1)).card := by
    calc (L.image rootNat).card ≤ L.card := Finset.card_image_le
      _ < L.card + 1 := Nat.lt_succ_self _
      _ = (Finset.range (L.card + 1)).card := (Finset.card_range _).symm
  obtain ⟨m, _, hm_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard1
  have hm_ne : ∀ l ∈ L, l 0 + (m : ℝ) * l 1 ≠ 0 := by
    intro l hl hzero
    apply hm_not
    refine Finset.mem_image.mpr ⟨l, hl, ?_⟩
    have h1 : l 1 ≠ 0 := by
      intro h1
      rw [h1, mul_zero, add_zero] at hzero
      rcases hL l hl with h0 | h1'
      · exact h0 hzero
      · exact h1' h1
    have hdiv : -l 0 / l 1 = (m : ℝ) := by rw [div_eq_iff h1]; linarith
    simp only [rootNat, hdiv, Nat.floor_natCast]
  let v : EuclideanSpace ℝ (Fin 2) := pt2 1 (m : ℝ)
  have hv_pos : 0 < ‖v‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h0
    simp [v] at this
  let step : ℝ := ε / (2 * ((L.card : ℝ) + 1) * ‖v‖)
  have hstep_pos : 0 < step := by positivity
  let samples : Finset ℝ := (Finset.range (L.card + 1)).image (fun k : ℕ ↦ (k : ℝ) * step)
  have hsamples_card : samples.card = L.card + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ by
      exact Nat.cast_injective (R := ℝ) (mul_right_cancel₀ hstep_pos.ne' h)),
      Finset.card_range]
  let rootParam : (Fin 3 → ℝ) → ℝ := fun l ↦ -lineEval l c / (l 0 + (m : ℝ) * l 1)
  have hcard2 : (L.image rootParam).card < samples.card := by
    rw [hsamples_card]
    exact lt_of_le_of_lt Finset.card_image_le (Nat.lt_succ_self _)
  obtain ⟨u, hu_mem, hu_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard2
  obtain ⟨k, hk_range, rfl⟩ := Finset.mem_image.mp hu_mem
  have hk_lt : (k : ℝ) < (L.card : ℝ) + 1 := by
    exact_mod_cast Finset.mem_range.mp hk_range
  refine ⟨c + ((k : ℝ) * step) • v, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hstep_pos.le)]
    have hmul : ((L.card : ℝ) + 1) * step * ‖v‖ = ε / 2 := by
      simp only [step]
      have h1 : (L.card : ℝ) + 1 ≠ 0 := by positivity
      field_simp [h1, hv_pos.ne']
    have hle : (k : ℝ) * step * ‖v‖ < ((L.card : ℝ) + 1) * step * ‖v‖ := by
      have : 0 < step * ‖v‖ := mul_pos hstep_pos hv_pos
      nlinarith
    linarith
  · intro l hl heval
    apply hu_not
    refine Finset.mem_image.mpr ⟨l, hl, ?_⟩
    have hlin : lineEval l (c + ((k : ℝ) * step) • v) =
        lineEval l c + ((k : ℝ) * step) * (l 0 + (m : ℝ) * l 1) := by
      rw [lineEval_eq, lineEval_eq]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v, pt2_zero, pt2_one]
      ring
    rw [hlin] at heval
    have hdne := hm_ne l hl
    simp only [rootParam]
    rw [div_eq_iff hdne]
    linarith

/-- Helper: if a bivariate quadratic `Q : ConicCoeffs` vanishes on a nonempty open ball
`Metric.ball p₀ δ`, then `Q` vanishes identically on all of $\mathbb{R}^2$. -/
private lemma conicCoeffs_eval_eq_zero_of_ball {Q : ConicCoeffs}
    {p₀ : EuclideanSpace ℝ (Fin 2)} {δ : ℝ} (hδ : 0 < δ)
    (hvan : ∀ p ∈ Metric.ball p₀ δ, Q.eval p = 0) :
    ∀ p : EuclideanSpace ℝ (Fin 2), Q.eval p = 0 := by
  let h : ℝ := δ / 4
  have hh : 0 < h := by positivity
  have hmem : ∀ dx dy : ℝ, dx ^ 2 + dy ^ 2 < δ ^ 2 → p₀ + pt2 dx dy ∈ Metric.ball p₀ δ := by
    intro dx dy hsq
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    have hnorm_sq : ‖pt2 dx dy‖ ^ 2 = dx ^ 2 + dy ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [pt2_zero, pt2_one, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (pt2 dx dy)]
  have e00 : Q.eval p₀ = 0 := hvan p₀ (Metric.mem_ball_self hδ)
  have e10 : Q.eval (p₀ + pt2 h 0) = 0 := hvan _ (hmem h 0 (by simp only [h]; nlinarith))
  have em10 : Q.eval (p₀ + pt2 (-h) 0) = 0 := hvan _ (hmem (-h) 0 (by simp only [h]; nlinarith))
  have e01 : Q.eval (p₀ + pt2 0 h) = 0 := hvan _ (hmem 0 h (by simp only [h]; nlinarith))
  have e0m1 : Q.eval (p₀ + pt2 0 (-h)) = 0 := hvan _ (hmem 0 (-h) (by simp only [h]; nlinarith))
  have e11 : Q.eval (p₀ + pt2 h h) = 0 := hvan _ (hmem h h (by simp only [h]; nlinarith))
  rw [ConicCoeffs.eval_eq] at e00 e10 em10 e01 e0m1 e11
  simp only [PiLp.add_apply, pt2_zero, pt2_one, add_zero] at e10 em10 e01 e0m1 e11
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh.ne'
  have hA : Q.A = 0 := by
    have h2A : 2 * Q.A * h ^ 2 = 0 := by linarith
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h2A).resolve_right hh2)).resolve_left two_ne_zero
  have hC : Q.C = 0 := by
    have h2C : 2 * Q.C * h ^ 2 = 0 := by linarith
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h2C).resolve_right hh2)).resolve_left two_ne_zero
  have hB : Q.B = 0 := by
    have hBh : Q.B * h ^ 2 = 0 := by linarith
    exact (mul_eq_zero.mp hBh).resolve_right hh2
  have hD : Q.D = 0 := by
    have : Q.D * h = 0 := by rw [hA, hB, hC] at e00 e10; linarith
    exact (mul_eq_zero.mp this).resolve_right hh.ne'
  have hE : Q.E = 0 := by
    have : Q.E * h = 0 := by rw [hA, hB, hC] at e00 e01; linarith
    exact (mul_eq_zero.mp this).resolve_right hh.ne'
  have hF : Q.F = 0 := by
    rw [hA, hB, hC, hD, hE] at e00; linarith
  intro p
  rw [ConicCoeffs.eval_eq, hA, hB, hC, hD, hE, hF]
  ring

/-- Helper: for distinct edges `i ≠ j` and any strictly positive weights `c₁, c₂ > 0`, the affine
line `c₁ • P.lines i - c₂ • P.lines j` has a nonzero normal vector. -/
private lemma pos_weighted_diff_normal_ne_zero (P : ConvexPolygon)
    {i j : Fin P.numEdges} (hij : i ≠ j) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    let l : Fin 3 → ℝ := c₁ • P.lines i - c₂ • P.lines j
    l 0 ≠ 0 ∨ l 1 ≠ 0 := by
  intro l
  by_contra h0
  push Not at h0
  obtain ⟨hl0, hl1⟩ := h0
  have hconst : ∀ q : EuclideanSpace ℝ (Fin 2),
      c₁ * lineEval (P.lines i) q - c₂ * lineEval (P.lines j) q = l 2 := by
    intro q
    have h1 : lineEval l q = c₁ * lineEval (P.lines i) q - c₂ * lineEval (P.lines j) q := by
      rw [lineEval_eq, lineEval_eq, lineEval_eq]
      simp only [l, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [← h1, lineEval_eq, hl0, hl1]
    ring
  obtain ⟨pi, hpi0, hpij⟩ := P.irredundant i
  obtain ⟨pj, hpj0, hpji⟩ := P.irredundant j
  have hci : l 2 < 0 := by
    have := hconst pi
    rw [hpi0, mul_zero, zero_sub] at this
    have hpos : 0 < c₂ * lineEval (P.lines j) pi := mul_pos hc₂ (hpij j hij.symm)
    linarith
  have hcj : 0 < l 2 := by
    have := hconst pj
    rw [hpj0, mul_zero, sub_zero] at this
    have hpos : 0 < c₁ * lineEval (P.lines i) pj := mul_pos hc₁ (hpji i hij)
    linarith
  linarith

/-- **Refutation of the printed sector order in Lemma `lem:2DBisectors` (`main.tex:387, 391`)**:
Whenever interior sites `s, t` lie on a line through the vanishing point of edges `E_A` and `E_B`
(`P.OnVanishingLine iA iB s t`), the reversed-orientation sector `P.sector s t iA iB iB iA`
printed in `main.tex:387` is ALWAYS empty. -/
theorem twoDBisector_literal_sector_empty (P : ConvexPolygon)
    {s t : EuclideanSpace ℝ (Fin 2)} (hs : s ∈ P.strictInt) (ht : t ∈ P.strictInt)
    {iA iB : Fin P.numEdges} (hvan : P.OnVanishingLine iA iB s t) :
    P.sector s t iA iB iB iA = ∅ := by
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hp
  obtain ⟨hp_int, hps, hpt, hA, hB, hC, hD⟩ := ConvexPolygon.mem_sector_iff.mp hp
  have h1 : lineEval (P.lines iA) s < lineEval (P.lines iA) p :=
    (P.funkDist_of_exit_edge hp_int hs hps hA).1
  have h2 : lineEval (P.lines iB) p < lineEval (P.lines iB) s :=
    (P.funkDist_of_exit_edge hs hp_int hps.symm hB).1
  have h3 : lineEval (P.lines iB) t < lineEval (P.lines iB) p :=
    (P.funkDist_of_exit_edge hp_int ht hpt hC).1
  have h4 : lineEval (P.lines iA) p < lineEval (P.lines iA) t :=
    (P.funkDist_of_exit_edge ht hp_int hpt.symm hD).1
  have hs' := ConvexPolygon.mem_strictInt_iff.mp hs
  have ht' := ConvexPolygon.mem_strictInt_iff.mp ht
  have heq := (ConvexPolygon.onVanishingLine_iff P iA iB s t).mp hvan
  have hlt1 : lineEval (P.lines iA) s < lineEval (P.lines iA) t := lt_trans h1 h4
  have hlt2 : lineEval (P.lines iB) t < lineEval (P.lines iB) s := lt_trans h3 h2
  nlinarith [hs' iA, hs' iB, ht' iA, ht' iB]

/-- **Repaired Lemma `lem:2DBisectors` (`main.tex:387-398`)**: For distinct interior sites
`s, t ∈ P.strictInt` of a convex polygon `P`, the Hilbert bisector `hilbertBisector` contains a
positive-radius open Hilbert ball if and only if there exist two distinct edges `iA ≠ iB` such that
`s` and `t` are collinear with the projective vanishing point of `E_A` and `E_B`
(`P.OnVanishingLine iA iB s t`) and the matching-orientation open sector
`P.openSector s t iA iB iA iB` is nonempty. -/
theorem twoDBisector_iff (P : ConvexPolygon)
    {s t : EuclideanSpace ℝ (Fin 2)} (hs : s ∈ P.strictInt) (ht : t ∈ P.strictInt)
    (hst : s ≠ t) :
    (∃ c ∈ P.strictInt, ∃ r > 0,
      hilbertOpenBall P.toFullConvexBody c r ⊆ hilbertBisector P.toFullConvexBody s t) ↔
    ∃ iA iB : Fin P.numEdges, iA ≠ iB ∧
      P.OnVanishingLine iA iB s t ∧
      (P.openSector s t iA iB iA iB).Nonempty := by
  have hs' := ConvexPolygon.mem_strictInt_iff.mp hs
  have ht' := ConvexPolygon.mem_strictInt_iff.mp ht
  constructor
  · rintro ⟨c, hc_int, r, hr, hsub⟩
    have hc_int' : c ∈ P.toFullConvexBody.int := by rwa [P.toFullConvexBody_int]
    obtain ⟨ε, hε, hball_sub⟩ := exists_euclideanBall_subset_hilbertOpenBall P.toFullConvexBody
      hc_int' hr
    have hball_bis : Metric.ball c ε ⊆ hilbertBisector P.toFullConvexBody s t :=
      hball_sub.trans hsub
    let pairs : Finset (Fin P.numEdges × Fin P.numEdges) :=
      Finset.univ.filter fun ij ↦ ij.1 ≠ ij.2
    let linesS : Finset (Fin 3 → ℝ) := pairs.image fun ij ↦
      lineEval (P.lines ij.2) s • P.lines ij.1 - lineEval (P.lines ij.1) s • P.lines ij.2
    let linesT : Finset (Fin 3 → ℝ) := pairs.image fun ij ↦
      lineEval (P.lines ij.2) t • P.lines ij.1 - lineEval (P.lines ij.1) t • P.lines ij.2
    let ls : Fin 3 → ℝ := ![1, 0, -(s 0)]
    let lt : Fin 3 → ℝ := ![1, 0, -(t 0)]
    let allLines : Finset (Fin 3 → ℝ) := insert ls (insert lt (linesS ∪ linesT))
    have hallLines : ∀ l ∈ allLines, l 0 ≠ 0 ∨ l 1 ≠ 0 := by
      intro l hl
      simp only [allLines, Finset.mem_insert, Finset.mem_union] at hl
      rcases hl with rfl | rfl | hl | hl
      · left; simp [ls]
      · left; simp [lt]
      · obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.mp hl
        have hne : ij.1 ≠ ij.2 := (Finset.mem_filter.mp hij).2
        exact pos_weighted_diff_normal_ne_zero P hne (hs' ij.2) (hs' ij.1)
      · obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.mp hl
        have hne : ij.1 ≠ ij.2 := (Finset.mem_filter.mp hij).2
        exact pos_weighted_diff_normal_ne_zero P hne (ht' ij.2) (ht' ij.1)
    obtain ⟨p₀, hp₀_ball, hp₀_avoid⟩ := exists_point_avoiding_lines hε allLines hallLines
    have hp₀_bis : p₀ ∈ hilbertBisector P.toFullConvexBody s t := hball_bis hp₀_ball
    have hp₀_int : p₀ ∈ P.strictInt := by
      have hmem := (mem_hilbertBisector_iff.mp hp₀_bis).1
      rwa [P.toFullConvexBody_int] at hmem
    have hp₀s : p₀ ≠ s := by
      intro heq
      apply hp₀_avoid ls (by simp [allLines])
      rw [heq, lineEval_eq]
      simp [ls]
    have hp₀t : p₀ ≠ t := by
      intro heq
      apply hp₀_avoid lt (by simp [allLines])
      rw [heq, lineEval_eq]
      simp [lt]
    have hnot_vertex : ∀ {x : EuclideanSpace ℝ (Fin 2)},
        (x = s ∨ x = t) →
        ∀ {q : EuclideanSpace ℝ (Fin 2)},
        (q = rayExitPoint P.toFullConvexBody p₀ x ∨ q = rayExitPoint P.toFullConvexBody x p₀) →
        ∀ i j : Fin P.numEdges, i ≠ j → q ∈ P.edge i → q ∈ P.edge j → False := by
      intro x hx q hq i j hij hqi hqj
      have hxp : p₀ ≠ x := by rcases hx with rfl | rfl <;> assumption
      have hx_int : x ∈ P.strictInt := by rcases hx with rfl | rfl <;> assumption
      have hratio : lineEval (P.lines j) x * lineEval (P.lines i) p₀ -
          lineEval (P.lines i) x * lineEval (P.lines j) p₀ = 0 := by
        rcases hq with rfl | rfl
        · have hi := (P.funkDist_of_exit_edge hp₀_int hx_int hxp hqi).2.2
          have hj := (P.funkDist_of_exit_edge hp₀_int hx_int hxp hqj).2.2
          have hlog : Real.log (lineEval (P.lines i) p₀ / lineEval (P.lines i) x) =
              Real.log (lineEval (P.lines j) p₀ / lineEval (P.lines j) x) := hi.symm.trans hj
          have hp₀' := ConvexPolygon.mem_strictInt_iff.mp hp₀_int
          have hx' := ConvexPolygon.mem_strictInt_iff.mp hx_int
          have hrat := Real.log_injOn_pos (div_pos (hp₀' i) (hx' i))
            (div_pos (hp₀' j) (hx' j)) hlog
          have hmul := (div_eq_div_iff (hx' i).ne' (hx' j).ne').mp hrat
          linarith
        · have hi := (P.funkDist_of_exit_edge hx_int hp₀_int hxp.symm hqi).2.2
          have hj := (P.funkDist_of_exit_edge hx_int hp₀_int hxp.symm hqj).2.2
          have hlog : Real.log (lineEval (P.lines i) x / lineEval (P.lines i) p₀) =
              Real.log (lineEval (P.lines j) x / lineEval (P.lines j) p₀) := hi.symm.trans hj
          have hp₀' := ConvexPolygon.mem_strictInt_iff.mp hp₀_int
          have hx' := ConvexPolygon.mem_strictInt_iff.mp hx_int
          have hrat := Real.log_injOn_pos (div_pos (hx' i) (hp₀' i))
            (div_pos (hx' j) (hp₀' j)) hlog
          have hmul := (div_eq_div_iff (hp₀' i).ne' (hp₀' j).ne').mp hrat
          linarith
      have hl_mem : lineEval (P.lines j) x • P.lines i - lineEval (P.lines i) x • P.lines j ∈
          allLines := by
        have hij_mem : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
        rcases hx with rfl | rfl
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, j), hij_mem, rfl⟩)))
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, j), hij_mem, rfl⟩)))
      apply hp₀_avoid _ hl_mem
      rw [← hratio]
      simp only [lineEval_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have toOpen : ∀ {x : EuclideanSpace ℝ (Fin 2)}, (x = s ∨ x = t) →
        ∀ {q : EuclideanSpace ℝ (Fin 2)},
        (q = rayExitPoint P.toFullConvexBody p₀ x ∨ q = rayExitPoint P.toFullConvexBody x p₀) →
        ∀ i : Fin P.numEdges, q ∈ P.edge i → q ∈ P.openEdge i := by
      intro x hx q hq i hqi
      obtain ⟨hq_car, hqi0⟩ := ConvexPolygon.mem_edge_iff.mp hqi
      rw [ConvexPolygon.mem_openEdge_iff]
      refine ⟨hqi0, fun j hji ↦ ?_⟩
      have hge := ConvexPolygon.mem_carrier_iff.mp hq_car j
      exact hge.lt_of_ne' fun hqj0 ↦
        hnot_vertex hx hq i j hji.symm hqi (ConvexPolygon.mem_edge_iff.mpr ⟨hq_car, hqj0⟩)
    obtain ⟨iA, hiA⟩ := P.exists_edge_rayExitPoint hp₀_int hs hp₀s
    obtain ⟨iB, hiB⟩ := P.exists_edge_rayExitPoint hs hp₀_int hp₀s.symm
    obtain ⟨iC, hiC⟩ := P.exists_edge_rayExitPoint hp₀_int ht hp₀t
    obtain ⟨iD, hiD⟩ := P.exists_edge_rayExitPoint ht hp₀_int hp₀t.symm
    have hp₀_sec : p₀ ∈ P.openSector s t iA iB iC iD := by
      rw [ConvexPolygon.mem_openSector_iff]
      exact ⟨hp₀_int, hp₀s, hp₀t,
        toOpen (Or.inl rfl) (Or.inl rfl) iA hiA,
        toOpen (Or.inl rfl) (Or.inr rfl) iB hiB,
        toOpen (Or.inr rfl) (Or.inl rfl) iC hiC,
        toOpen (Or.inr rfl) (Or.inr rfl) iD hiD⟩
    have hopen : IsOpen (Metric.ball c ε ∩ P.openSector s t iA iB iC iD) :=
      Metric.isOpen_ball.inter (P.isOpen_openSector hs ht iA iB iC iD)
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hopen p₀ ⟨hp₀_ball, hp₀_sec⟩
    have hQ_ball : ∀ p ∈ Metric.ball p₀ δ,
        (sectorBisectorCoeffs (P.lines iA) (P.lines iB) (P.lines iC) (P.lines iD) s t).eval p =
          0 := by
      intro p hp
      obtain ⟨hp_b, hp_s⟩ := hδ_sub hp
      exact (sector_bisector_eq_zero_iff P hs ht
        (P.openSector_subset_sector s t iA iB iC iD hp_s)).mp (hball_bis hp_b)
    have hQ_all : ∀ p : EuclideanSpace ℝ (Fin 2),
        lineEval (P.lines iB) p * lineEval (P.lines iC) p =
          bisectorK (P.lines iA) (P.lines iB) (P.lines iC) (P.lines iD) s t *
            (lineEval (P.lines iA) p * lineEval (P.lines iD) p) := by
      intro p
      have h0 := conicCoeffs_eval_eq_zero_of_ball hδ hQ_ball p
      rw [sectorBisectorCoeffs_eval] at h0
      linarith
    have hAB : iA ≠ iB := by
      intro heq
      subst heq
      have h1 := (P.funkDist_of_exit_edge hp₀_int hs hp₀s hiA).1
      have h2 := (P.funkDist_of_exit_edge hs hp₀_int hp₀s.symm hiB).1
      linarith
    have hCA : iC = iA := by
      obtain ⟨pA, hpA0, hpAj⟩ := P.irredundant iA
      have h0 := hQ_all pA
      rw [hpA0, zero_mul, mul_zero] at h0
      rcases mul_eq_zero.mp h0 with hB0 | hC0
      · exact ((hpAj iB hAB.symm).ne' hB0).elim
      · by_contra hne
        exact (hpAj iC hne).ne' hC0
    subst iC
    have hDB : iD = iB := by
      obtain ⟨pB, hpB0, hpBj⟩ := P.irredundant iB
      have h0 := hQ_all pB
      rw [hpB0, zero_mul] at h0
      have hk_pos : 0 < bisectorK (P.lines iA) (P.lines iB) (P.lines iA) (P.lines iD) s t := by
        rw [bisectorK_eq]; exact div_pos (mul_pos (hs' iB) (ht' iA)) (mul_pos (hs' iA) (ht' iD))
      have hApB : 0 < lineEval (P.lines iA) pB := hpBj iA hAB
      have hD0 : lineEval (P.lines iD) pB = 0 := by
        rcases mul_eq_zero.mp h0.symm with hk0 | hAD0
        · exact (hk_pos.ne' hk0).elim
        · exact (mul_eq_zero.mp hAD0).resolve_left hApB.ne'
      by_contra hne
      exact (hpBj iD hne).ne' hD0
    subst iD
    have hk1 : bisectorK (P.lines iA) (P.lines iB) (P.lines iA) (P.lines iB) s t = 1 := by
      have h0 := hQ_all p₀
      have hp₀' := ConvexPolygon.mem_strictInt_iff.mp hp₀_int
      have hprod : 0 < lineEval (P.lines iA) p₀ * lineEval (P.lines iB) p₀ :=
        mul_pos (hp₀' iA) (hp₀' iB)
      nlinarith
    have hvan : P.OnVanishingLine iA iB s t := by
      rw [ConvexPolygon.onVanishingLine_iff]
      rw [bisectorK_eq] at hk1
      have hden : lineEval (P.lines iA) s * lineEval (P.lines iB) t ≠ 0 :=
        (mul_pos (hs' iA) (ht' iB)).ne'
      have hmul := (div_eq_one_iff_eq hden).mp hk1
      linarith
    exact ⟨iA, iB, hAB, hvan, ⟨p₀, hp₀_sec⟩⟩
  · rintro ⟨iA, iB, _, hvan, ⟨c, hc_sec⟩⟩
    have hc_int : c ∈ P.strictInt := (ConvexPolygon.mem_openSector_iff.mp hc_sec).1
    have hc_int' : c ∈ P.toFullConvexBody.int := by rwa [P.toFullConvexBody_int]
    have hopen := P.isOpen_openSector hs ht iA iB iA iB
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen c hc_sec
    obtain ⟨r, hr, hHball⟩ := exists_hilbertOpenBall_subset_euclideanBall P.toFullConvexBody
      hc_int' hε
    refine ⟨c, hc_int, r, hr, fun p hp ↦ ?_⟩
    have hp_sec : p ∈ P.openSector s t iA iB iA iB := hball (hHball hp)
    rw [sector_bisector_eq_zero_iff P hs ht (P.openSector_subset_sector s t iA iB iA iB hp_sec),
      sectorBisectorCoeffs_eval, bisectorK_eq]
    have heq := (ConvexPolygon.onVanishingLine_iff P iA iB s t).mp hvan
    have hden : lineEval (P.lines iA) s * lineEval (P.lines iB) t ≠ 0 :=
      (mul_pos (hs' iA) (ht' iB)).ne'
    have hk1 : (lineEval (P.lines iB) s * lineEval (P.lines iA) t) /
        (lineEval (P.lines iA) s * lineEval (P.lines iB) t) = 1 :=
      (div_eq_one_iff_eq hden).mpr (by linarith)
    rw [hk1]
    ring

/-- **Witness refuting the literal printed iff of Lemma `lem:2DBisectors` (`main.tex:387`)**:
In `unitSquarePolygon` with `s = (1/8, 1/8)` and `t = (1/4, 1/4)`, the bisector contains a
positive-radius open Hilbert ball around `p = (1/2, 1/16)` (inside the matching-orientation sector
`S°(s, t, E_0, E_2, E_0, E_2)`), whereas for EVERY pair of edges `(iA, iB)` satisfying
`OnVanishingLine`, the printed reversed sector `S(s, t, E_A, E_B, E_B, E_A)` is empty. -/
theorem twoDBisector_literal_iff_false :
    let s := pt2 (1 / 8) (1 / 8)
    let t := pt2 (1 / 4) (1 / 4)
    let p := pt2 (1 / 2) (1 / 16)
    s ∈ unitSquarePolygon.strictInt ∧
    t ∈ unitSquarePolygon.strictInt ∧
    s ≠ t ∧
    (∃ r > 0, hilbertOpenBall unitSquarePolygon.toFullConvexBody p r ⊆
      hilbertBisector unitSquarePolygon.toFullConvexBody s t) ∧
    (∀ iA iB : Fin 4, unitSquarePolygon.OnVanishingLine iA iB s t →
      unitSquarePolygon.sector s t iA iB iB iA = ∅) := by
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
  have hst : s ≠ t := by
    intro h; have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h
    simp [s, t] at this
  have hps : p ≠ s := by
    intro h; have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h
    simp [p, s] at this
  have hpt : p ≠ t := by
    intro h; have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h
    simp [p, t] at this
  have hp_sec : p ∈ unitSquarePolygon.openSector s t 0 2 0 2 := by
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
    · rw [unitSquarePolygon.rayExitPoint_mem_openEdge_iff hp ht hpt 0]
      refine ⟨by simp [p, t, lineEval_eq]; norm_num, fun j hj ↦ ?_⟩
      fin_cases j <;>
        first
        | exact (hj rfl).elim
        | (simp [p, t, lineEval_eq, unitSquarePolygon_lines_val]; norm_num)
    · rw [unitSquarePolygon.rayExitPoint_mem_openEdge_iff ht hp hpt.symm 2]
      refine ⟨by simp [p, t, lineEval_eq]; norm_num, fun j hj ↦ ?_⟩
      fin_cases j <;>
        first
        | exact (hj rfl).elim
        | (simp [p, t, lineEval_eq, unitSquarePolygon_lines_val]; norm_num)
  have hvan : unitSquarePolygon.OnVanishingLine 0 2 s t := by
    rw [ConvexPolygon.onVanishingLine_iff]
    simp [s, t, lineEval_eq]
  have hp_int' : p ∈ unitSquarePolygon.toFullConvexBody.int := by
    rwa [unitSquarePolygon.toFullConvexBody_int]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
    (unitSquarePolygon.isOpen_openSector hs ht 0 2 0 2) p hp_sec
  obtain ⟨r, hr, hHball⟩ := exists_hilbertOpenBall_subset_euclideanBall
    unitSquarePolygon.toFullConvexBody hp_int' hε
  refine ⟨hs, ht, hst, ⟨r, hr, fun q hq ↦ ?_⟩,
    fun iA iB hvan' ↦ twoDBisector_literal_sector_empty unitSquarePolygon hs ht hvan'⟩
  have hq_sec : q ∈ unitSquarePolygon.openSector s t 0 2 0 2 := hball (hHball hq)
  rw [sector_bisector_eq_zero_iff unitSquarePolygon hs ht
    (unitSquarePolygon.openSector_subset_sector s t 0 2 0 2 hq_sec),
    sectorBisectorCoeffs_eval, bisectorK_eq]
  simp [s, t, lineEval_eq]
  ring

end TwoDimensionalBisectors

end Papers.arxiv_2304_02745
