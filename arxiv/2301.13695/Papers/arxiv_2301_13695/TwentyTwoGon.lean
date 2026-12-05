module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Panna Gehér, "Note on the chromatic number
   of Minkowski planes: the regular polygon case", arXiv:2301.13695,
   https://arxiv.org/abs/2301.13695v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13695.SixEightGon
import Papers.arxiv_2301_13695.TrigBounds

/-!
# Appendix: Regular 22-gon (`k = 11`)

Complete formalization under standard Lean axioms of the Appendix calculation for the canonical
regular `22`-gon `(Polygon.regular (2 * 11) 0 2 0).hull ℝ`:

* **Hexagon and sublattice data**: inscribed hexagon vertices `twentyTwoA1`, `twentyTwoA2`,
  `twentyTwoA3`, `twentyTwoA6 = -twentyTwoA3`, and `twentyTwoA1_add_twentyTwoA6`.
* **Minkowski-sum vertex pairs**: `twentyTwoMinkowskiPosVertices` (`Fin 13`), coordinate formulas
  `twentyTwoMinkowskiPosVertices_eq_coords`, and `±` membership in `convexHull H + (1 / 2 : ℝ) • C`.
* **Literal `l₁` counterexamples, repaired `l₁`, and literal `l₂`**: counterexamples
  `twentyTwo_vertex_above_literal_line1` and `exists_twentyTwo_hexTile_sum_above_literal_line1` to
  `twentyTwoLiteralLine1Y`, plus strict `26`-vertex separation for `twentyTwoRepairedLine1Y` and
  `twentyTwoLine2Y`.
* **Regular proper `6`-coloring**: `exists_regularColoring_twenty_two_gon`.

## Source correspondence

* `szines.tex`: Theorem 1 (`\label{theorem1}`, `k = 11` case) and
  `\section*{Appendix}` (lines 569--652, Figure 12 `\label{22_2}`, `arXiv:2301.13695v1`).

## Formalization Notes

In `szines.tex` line 638 (`arXiv:2301.13695v1`), the equation of
the first separating line `l₁` is printed with `- a^6_x` (`a^6_x = -cos(2π/22) ≈ -0.9595`) in
place of `- a^6_y` (`a^6_y = sin(2π/22) ≈ 0.2817`) on the left-hand side. Under
`twentyTwoLiteralLine1Y`, both `-twentyTwoMinkowskiPosVertices 12` in `H ⊕ C / 2`
(`twentyTwo_vertex_above_literal_line1`) and `0 + regHalfVertex 11 6` in
`hexTile e₁ e₂ α β + (1 / 2 : ℝ) • C` (`exists_twentyTwo_hexTile_sum_above_literal_line1`) lie
strictly above `l₁`, contrary to line 652. Replacing `- a^6_x` on the left-hand side by `- a^6_y`
(`twentyTwoRepairedLine1Y`) restores strict separation of `H ⊕ C / 2` from its translate by `v₁`.
-/

public section

namespace Papers.arxiv_2301_13695

open Metric Set Convex SimpleGraph Polygon Real
open scoped EuclideanGeometry RealInnerProductSpace Pointwise

/-! ### Trigonometric Bounds and Inscribed Hexagon Data for `k = 11` -/

private lemma two_pi_div_eleven_bounds :
    (0.84125 ≤ cos (2 * π / 11) ∧ cos (2 * π / 11) ≤ 0.84126) ∧
      (0.54064 ≤ sin (2 * π / 11) ∧ sin (2 * π / 11) ≤ 0.54065) :=
  ⟨cos_eq_mul_pi_bounds (c := 2 / 11) (by ring) (by norm_num) (by norm_num)
      (by norm_num [cosPoly10_eq]) (by norm_num [cosPoly8_def]),
    sin_eq_mul_pi_bounds (c := 2 / 11) (by ring) (by norm_num) (by norm_num)
      (by norm_num [sinPoly7_def]) (by norm_num [sinPoly9_def])⟩
private lemma three_pi_div_eleven_bounds :
    (0.65486 ≤ cos (3 * π / 11) ∧ cos (3 * π / 11) ≤ 0.65487) ∧
      (0.75574 ≤ sin (3 * π / 11) ∧ sin (3 * π / 11) ≤ 0.75575) :=
  ⟨cos_eq_mul_pi_bounds (c := 3 / 11) (by ring) (by norm_num) (by norm_num)
      (by norm_num [cosPoly10_eq]) (by norm_num [cosPoly8_def]),
    sin_eq_mul_pi_bounds (c := 3 / 11) (by ring) (by norm_num) (by norm_num)
      (by norm_num [sinPoly7_def]) (by norm_num [sinPoly9_def])⟩
private lemma six_pi_div_eleven_bounds :
    (-0.14233 ≤ cos (6 * π / 11) ∧ cos (6 * π / 11) ≤ -0.14231) ∧
      (0.98975 ≤ sin (6 * π / 11) ∧ sin (6 * π / 11) ≤ 0.98983) :=
  ⟨cos_eq_mul_pi_bounds_of_gt_half (c := 6 / 11) (by ring) (by norm_num) (by norm_num)
      (by norm_num [cosPoly8_def]) (by norm_num [cosPoly10_eq]),
    sin_eq_mul_pi_bounds_of_gt_half (c := 6 / 11) (by ring) (by norm_num) (by norm_num)
      (by norm_num [sinPoly7_def]) (by norm_num [sinPoly9_def])⟩
private lemma regHalfVertex_eleven_even (m : ℕ) :
    regHalfVertex 11 m = !₂[cos (2 * (m : ℝ) * π / 22), sin (2 * (m : ℝ) * π / 22)] :=
  regHalfVertex_eq_vec (by congr 1; push_cast; ring) (by congr 1; push_cast; ring)
private lemma regHalfVertex_eleven_sub (m : ℕ) (hm : m ≤ 22) :
    regHalfVertex 11 (22 - m) = !₂[cos (2 * m * π / 22), sin (-(2 * m * π / 22))] := by
  have h : (((22 - m : ℕ) : ℝ)) * π / ((11 : ℕ) : ℝ) = 2 * π - 2 * m * π / 22 := by
    rw [Nat.cast_sub hm]; push_cast; ring
  exact regHalfVertex_eq_vec (by rw [h, cos_two_pi_sub]) (by rw [h, sin_two_pi_sub, sin_neg])

/-- First vertex `A₁` of the centrally symmetric hexagon inscribed in `(1 / 2 : ℝ) • C` for
`k = 11`, dividing `regHalfVertex 11 2 -- regHalfVertex 11 3` in the ratio `17 / 25 : 8 / 25`. -/
noncomputable def twentyTwoA1 : EuclideanSpace ℝ (Fin 2) :=
  (1 - (17 / 25 : ℝ)) • regHalfVertex 11 2 + (17 / 25 : ℝ) • regHalfVertex 11 3
/-- Definitional unfolding of `twentyTwoA1`. -/
theorem twentyTwoA1_def : twentyTwoA1 =
    (1 - (17 / 25 : ℝ)) • regHalfVertex 11 2 + (17 / 25 : ℝ) • regHalfVertex 11 3 := by rfl
/-- Coordinate evaluation of `twentyTwoA1`. -/
@[simp, grind =]
theorem twentyTwoA1_apply (i : Fin 2) : twentyTwoA1 i =
    if i = 0 then (8 / 25 : ℝ) * cos (2 * π / 11) + (17 / 25 : ℝ) * cos (3 * π / 11)
    else (8 / 25 : ℝ) * sin (2 * π / 11) + (17 / 25 : ℝ) * sin (3 * π / 11) := by
  rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl <;>
    simp only [twentyTwoA1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, regHalfVertex_apply,
      Fin.reduceEq, ↓reduceIte] <;> push_cast <;> ring
/-- Trigonometric coordinate representation of `twentyTwoA1` using `0.32` and `0.68`. -/
theorem twentyTwoA1_eq_coords : twentyTwoA1 =
    !₂[0.32 * cos (4 * π / 22) + 0.68 * cos (6 * π / 22),
      0.32 * sin (4 * π / 22) + 0.68 * sin (6 * π / 22)] := by
  have h4 : 4 * π / 22 = 2 * π / 11 := by ring
  have h6 : 6 * π / 22 = 3 * π / 11 := by ring
  ext i; rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl <;>
    simp only [twentyTwoA1_apply, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, h4, h6] <;> ring

/-- Second vertex `A₂ = regHalfVertex 11 0 = (1, 0)` of the inscribed hexagon for `k = 11`. -/
noncomputable def twentyTwoA2 : EuclideanSpace ℝ (Fin 2) := regHalfVertex 11 0
/-- Definitional unfolding of `twentyTwoA2`. -/
theorem twentyTwoA2_def : twentyTwoA2 = regHalfVertex 11 0 := by rfl
/-- Coordinate evaluation of `twentyTwoA2`. -/
@[simp, grind =]
theorem twentyTwoA2_apply (i : Fin 2) : twentyTwoA2 i = if i = 0 then 1 else 0 := by
  rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl <;> simp [twentyTwoA2]
/-- Explicit Cartesian coordinates `(1, 0)` of `twentyTwoA2`. -/
theorem twentyTwoA2_eq_coords : twentyTwoA2 = !₂[1, 0] := by ext i; fin_cases i <;> simp

/-- Third vertex `A₃ = regHalfVertex 11 21` of the inscribed hexagon for `k = 11`. -/
noncomputable def twentyTwoA3 : EuclideanSpace ℝ (Fin 2) := regHalfVertex 11 21
/-- Definitional unfolding of `twentyTwoA3`. -/
theorem twentyTwoA3_def : twentyTwoA3 = regHalfVertex 11 21 := by rfl
/-- Coordinate evaluation of `twentyTwoA3`. -/
@[simp, grind =]
theorem twentyTwoA3_apply (i : Fin 2) :
    twentyTwoA3 i = if i = 0 then cos (π / 11) else -sin (π / 11) := by
  have h21 : (21 : ℝ) * π / 11 = 2 * π - π / 11 := by ring
  rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl <;> simp [twentyTwoA3, h21]
/-- Trigonometric coordinate representation `(cos(2π/22), sin(-2π/22))` of `twentyTwoA3`. -/
theorem twentyTwoA3_eq_coords : twentyTwoA3 = !₂[cos (2 * π / 22), sin (-(2 * π / 22))] := by
  simpa [twentyTwoA3_def] using regHalfVertex_eleven_sub 1 (by decide)

/-- Sixth vertex `A₆ = -A₃` of the centrally symmetric inscribed hexagon for `k = 11`. -/
noncomputable def twentyTwoA6 : EuclideanSpace ℝ (Fin 2) := -twentyTwoA3
/-- Definitional unfolding of `twentyTwoA6`. -/
theorem twentyTwoA6_def : twentyTwoA6 = -twentyTwoA3 := by rfl
/-- Coordinate evaluation of `twentyTwoA6`. -/
@[simp, grind =]
theorem twentyTwoA6_apply (i : Fin 2) :
    twentyTwoA6 i = if i = 0 then -cos (π / 11) else sin (π / 11) := by
  rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl <;> simp [twentyTwoA6]
/-- Trigonometric coordinate representation `(-cos(2π/22), sin(2π/22))` of `twentyTwoA6`. -/
theorem twentyTwoA6_eq_coords : twentyTwoA6 = !₂[-cos (2 * π / 22), sin (2 * π / 22)] := by
  ext i; fin_cases i <;> simp [show 2 * π / 22 = π / 11 by ring]
/-- Identification of the first lattice generator `a¹ + a⁶` with `A₁ - A₃`. -/
theorem twentyTwoA1_add_twentyTwoA6 : twentyTwoA1 + twentyTwoA6 = twentyTwoA1 - twentyTwoA3 := by
  rw [twentyTwoA6_def, sub_eq_add_neg]

private noncomputable abbrev hexE1 : EuclideanSpace ℝ (Fin 2) := twentyTwoA1 - twentyTwoA3
private noncomputable abbrev hexE2 : EuclideanSpace ℝ (Fin 2) := twentyTwoA2 + twentyTwoA3
private noncomputable abbrev hexAlpha : ℝ := hexCoordS hexE1 hexE2 twentyTwoA3
private noncomputable abbrev hexBeta : ℝ := hexCoordT hexE1 hexE2 twentyTwoA3
private noncomputable abbrev halfHull22 : Set (EuclideanSpace ℝ (Fin 2)) :=
  (1 / 2 : ℝ) • (regular (2 * 11) 0 2 0).hull ℝ
private noncomputable abbrev hexClosedSum22 : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ (Set.range (hexVertex hexE1 hexE2 hexAlpha hexBeta)) + halfHull22
private noncomputable abbrev hexTileSum22 : Set (EuclideanSpace ℝ (Fin 2)) :=
  hexTile hexE1 hexE2 hexAlpha hexBeta + halfHull22

private lemma twentyTwo_coord_bounds :
    (0.71450 ≤ twentyTwoA1 0 ∧ twentyTwoA1 0 ≤ 0.71452) ∧
      (0.68690 ≤ twentyTwoA1 1 ∧ twentyTwoA1 1 ≤ 0.68692) ∧
      (0.959492 ≤ twentyTwoA3 0 ∧ twentyTwoA3 0 ≤ 0.959494) ∧
      (-0.281733 ≤ twentyTwoA3 1 ∧ twentyTwoA3 1 ≤ -0.281732) ∧
      (-0.959494 ≤ twentyTwoA6 0 ∧ twentyTwoA6 0 ≤ -0.959492) ∧
      (0.281732 ≤ twentyTwoA6 1 ∧ twentyTwoA6 1 ≤ 0.281733) := by
  obtain ⟨hc1_lo, hc1_hi⟩ := cos_pi_div_eleven_bounds
  obtain ⟨hs1_lo, hs1_hi⟩ := sin_pi_div_eleven_bounds
  obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ := two_pi_div_eleven_bounds
  obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ := three_pi_div_eleven_bounds
  simp only [twentyTwoA1_apply, twentyTwoA3_apply, twentyTwoA6_apply, ↓reduceIte, Fin.reduceEq]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨hc1_lo, hc1_hi⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨hs1_lo, hs1_hi⟩⟩
private lemma twentyTwo_det_bounds :
    (-1.8291 : ℝ) ≤ hexDet hexE1 hexE2 ∧ hexDet hexE1 hexE2 ≤ -1.8290 := by
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, _, _⟩ := twentyTwo_coord_bounds; rw [hexDet_def]
  simp only [hexE1, hexE2, PiLp.sub_apply, PiLp.add_apply, twentyTwoA2_apply, ↓reduceIte,
    Fin.reduceEq]
  exact ⟨by nlinarith, by nlinarith⟩
private lemma twentyTwo_hex_params :
    hexDet hexE1 hexE2 ≠ 0 ∧ -1 / 2 < hexAlpha ∧ hexAlpha < 0 ∧
      0 < hexBeta ∧ hexBeta < 1 / 2 ∧ 1 / 2 < hexBeta - hexAlpha := by
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, _, _⟩ := twentyTwo_coord_bounds
  obtain ⟨_, _⟩ := twentyTwo_det_bounds
  have hs_b : 0.28172 ≤ twentyTwoA3 0 * hexE2 1 - twentyTwoA3 1 * hexE2 0 ∧
      twentyTwoA3 0 * hexE2 1 - twentyTwoA3 1 * hexE2 0 ≤ 0.28174 := by
    simp only [hexE2, PiLp.add_apply, twentyTwoA2_apply, ↓reduceIte, Fin.reduceEq]
    exact ⟨by nlinarith, by nlinarith⟩
  have ht_b : -0.86041 ≤ hexE1 0 * twentyTwoA3 1 - hexE1 1 * twentyTwoA3 0 ∧
      hexE1 0 * twentyTwoA3 1 - hexE1 1 * twentyTwoA3 0 ≤ -0.86037 := by
    simp only [hexE1, PiLp.sub_apply]; exact ⟨by nlinarith, by nlinarith⟩
  exact hex_param_bounds_of_neg_det (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
private lemma twentyTwo_hexVertex_eq :
    hexVertex hexE1 hexE2 hexAlpha hexBeta =
      ![twentyTwoA1, twentyTwoA2, twentyTwoA3, -twentyTwoA1, -twentyTwoA2, -twentyTwoA3] :=
  hexVertex_of_triple rfl rfl
    (hexCoordS_smul_add_hexCoordT_smul twentyTwo_hex_params.1 twentyTwoA3).symm

/-! ### The 13 `±` Minkowski-Sum Vertex Pairs of `H ⊕ C / 2` -/

/-- The thirteen positive vertex representatives of `H ⊕ C / 2` for the regular `22`-gon
(`k = 11`), whose `±` pairs list the `26` boundary vertices of `H ⊕ C / 2`. -/
noncomputable def twentyTwoMinkowskiPosVertices : Fin 13 → EuclideanSpace ℝ (Fin 2)
  | 0 => regHalfVertex 11 6 + twentyTwoA1 | 1 => regHalfVertex 11 5 + twentyTwoA1
  | 2 => regHalfVertex 11 4 + twentyTwoA1 | 3 => regHalfVertex 11 3 + twentyTwoA1
  | 4 => regHalfVertex 11 2 + twentyTwoA1 | 5 => regHalfVertex 11 1 + twentyTwoA1
  | 6 => regHalfVertex 11 1 + twentyTwoA2 | 7 => !₂[2, 0]
  | 8 => regHalfVertex 11 21 + twentyTwoA3 | 9 => regHalfVertex 11 20 + twentyTwoA3
  | 10 => regHalfVertex 11 19 + twentyTwoA3 | 11 => regHalfVertex 11 18 + twentyTwoA3
  | 12 => regHalfVertex 11 17 + twentyTwoA3
/-- Definitional unfolding of `twentyTwoMinkowskiPosVertices`. -/
theorem twentyTwoMinkowskiPosVertices_def :
    twentyTwoMinkowskiPosVertices = ![
      regHalfVertex 11 6 + twentyTwoA1, regHalfVertex 11 5 + twentyTwoA1,
      regHalfVertex 11 4 + twentyTwoA1, regHalfVertex 11 3 + twentyTwoA1,
      regHalfVertex 11 2 + twentyTwoA1, regHalfVertex 11 1 + twentyTwoA1,
      regHalfVertex 11 1 + twentyTwoA2, !₂[2, 0],
      regHalfVertex 11 21 + twentyTwoA3, regHalfVertex 11 20 + twentyTwoA3,
      regHalfVertex 11 19 + twentyTwoA3, regHalfVertex 11 18 + twentyTwoA3,
      regHalfVertex 11 17 + twentyTwoA3] := by ext i j; fin_cases i <;> rfl
/-- Evaluation of `twentyTwoMinkowskiPosVertices` at each index `i : Fin 13`. -/
@[simp, grind =]
theorem twentyTwoMinkowskiPosVertices_apply (i : Fin 13) :
    twentyTwoMinkowskiPosVertices i = match i with
      | 0 => regHalfVertex 11 6 + twentyTwoA1 | 1 => regHalfVertex 11 5 + twentyTwoA1
      | 2 => regHalfVertex 11 4 + twentyTwoA1 | 3 => regHalfVertex 11 3 + twentyTwoA1
      | 4 => regHalfVertex 11 2 + twentyTwoA1 | 5 => regHalfVertex 11 1 + twentyTwoA1
      | 6 => regHalfVertex 11 1 + twentyTwoA2 | 7 => !₂[2, 0]
      | 8 => regHalfVertex 11 21 + twentyTwoA3 | 9 => regHalfVertex 11 20 + twentyTwoA3
      | 10 => regHalfVertex 11 19 + twentyTwoA3 | 11 => regHalfVertex 11 18 + twentyTwoA3
      | 12 => regHalfVertex 11 17 + twentyTwoA3 := by fin_cases i <;> rfl
/-- Explicit trigonometric coordinate formulas `(cos(2tπ/22) + a^r_x, sin(±2tπ/22) + a^r_y)` for
each of the thirteen positive vertex representatives `twentyTwoMinkowskiPosVertices i`. -/
theorem twentyTwoMinkowskiPosVertices_eq_coords (i : Fin 13) :
    twentyTwoMinkowskiPosVertices i = match i with
      | 0 => !₂[cos (12 * π / 22) + twentyTwoA1 0, sin (12 * π / 22) + twentyTwoA1 1]
      | 1 => !₂[cos (10 * π / 22) + twentyTwoA1 0, sin (10 * π / 22) + twentyTwoA1 1]
      | 2 => !₂[cos (8 * π / 22) + twentyTwoA1 0, sin (8 * π / 22) + twentyTwoA1 1]
      | 3 => !₂[cos (6 * π / 22) + twentyTwoA1 0, sin (6 * π / 22) + twentyTwoA1 1]
      | 4 => !₂[cos (4 * π / 22) + twentyTwoA1 0, sin (4 * π / 22) + twentyTwoA1 1]
      | 5 => !₂[cos (2 * π / 22) + twentyTwoA1 0, sin (2 * π / 22) + twentyTwoA1 1]
      | 6 => !₂[cos (2 * π / 22) + twentyTwoA2 0, sin (2 * π / 22) + twentyTwoA2 1]
      | 7 => !₂[1 + twentyTwoA2 0, twentyTwoA2 1]
      | 8 => !₂[cos (2 * π / 22) + twentyTwoA3 0, sin (-(2 * π / 22)) + twentyTwoA3 1]
      | 9 => !₂[cos (4 * π / 22) + twentyTwoA3 0, sin (-(4 * π / 22)) + twentyTwoA3 1]
      | 10 => !₂[cos (6 * π / 22) + twentyTwoA3 0, sin (-(6 * π / 22)) + twentyTwoA3 1]
      | 11 => !₂[cos (8 * π / 22) + twentyTwoA3 0, sin (-(8 * π / 22)) + twentyTwoA3 1]
      | 12 => !₂[cos (10 * π / 22) + twentyTwoA3 0, sin (-(10 * π / 22)) + twentyTwoA3 1] := by
  have he (m : ℕ) (t : ℝ) (ht : 2 * (m : ℝ) = t) (a : EuclideanSpace ℝ (Fin 2)) :
      regHalfVertex 11 m + a = !₂[cos (t * π / 22) + a 0, sin (t * π / 22) + a 1] := by
    rw [regHalfVertex_eleven_even m, ht]; ext j; fin_cases j <;> simp
  have hs (m k : ℕ) (hmk : 22 - m = k) (hm : m ≤ 22) (t : ℝ) (ht : 2 * (m : ℝ) = t) :
      regHalfVertex 11 k + twentyTwoA3 =
        !₂[cos (t * π / 22) + twentyTwoA3 0, sin (-(t * π / 22)) + twentyTwoA3 1] := by
    rw [← hmk, regHalfVertex_eleven_sub m hm, ht]; ext j; fin_cases j <;> simp
  fin_cases i
  exacts [he 6 12 (by norm_num) twentyTwoA1, he 5 10 (by norm_num) twentyTwoA1,
    he 4 8 (by norm_num) twentyTwoA1, he 3 6 (by norm_num) twentyTwoA1,
    he 2 4 (by norm_num) twentyTwoA1, he 1 2 (by norm_num) twentyTwoA1,
    he 1 2 (by norm_num) twentyTwoA2, by ext j; fin_cases j <;> norm_num [twentyTwoA2_apply],
    hs 1 21 rfl (by decide) 2 (by norm_num), hs 2 20 rfl (by decide) 4 (by norm_num),
    hs 3 19 rfl (by decide) 6 (by norm_num), hs 4 18 rfl (by decide) 8 (by norm_num),
    hs 5 17 rfl (by decide) 10 (by norm_num)]

/-- Every positive representative `twentyTwoMinkowskiPosVertices i` (`i : Fin 13`) belongs to the
Minkowski sum `convexHull ℝ (Set.range (hexVertex e₁ e₂ α β)) + (1 / 2 : ℝ) • C` for `k = 11`. -/
theorem twentyTwoMinkowskiPosVertices_mem_sum (i : Fin 13) :
    let e₁ := twentyTwoA1 - twentyTwoA3; let e₂ := twentyTwoA2 + twentyTwoA3
    let α := hexCoordS e₁ e₂ twentyTwoA3; let β := hexCoordT e₁ e₂ twentyTwoA3
    twentyTwoMinkowskiPosVertices i ∈
      convexHull ℝ (Set.range (hexVertex e₁ e₂ α β)) +
        (1 / 2 : ℝ) • (regular (2 * 11) 0 2 0).hull ℝ := by
  change twentyTwoMinkowskiPosVertices i ∈ hexClosedSum22
  have hH (r : Fin 6) :
      ![twentyTwoA1, twentyTwoA2, twentyTwoA3, -twentyTwoA1, -twentyTwoA2, -twentyTwoA3] r ∈
        convexHull ℝ (Set.range (hexVertex hexE1 hexE2 hexAlpha hexBeta)) := by
    rw [← twentyTwo_hexVertex_eq]; exact subset_convexHull ℝ _ ⟨r, rfl⟩
  have hm (a : EuclideanSpace ℝ (Fin 2)) (m : ℕ)
      (ha : a ∈ convexHull ℝ (Set.range (hexVertex hexE1 hexE2 hexAlpha hexBeta))) :
      regHalfVertex 11 m + a ∈ hexClosedSum22 :=
    ⟨a, ha, regHalfVertex 11 m, regHalfVertex_mem_half_hull (by decide) m, add_comm _ _⟩
  have h7 : (!₂[2, 0] : EuclideanSpace ℝ (Fin 2)) = regHalfVertex 11 0 + twentyTwoA2 := by
    ext j; fin_cases j <;> norm_num [regHalfVertex_apply, twentyTwoA2_apply]
  fin_cases i
  exacts [hm twentyTwoA1 6 (hH 0), hm twentyTwoA1 5 (hH 0), hm twentyTwoA1 4 (hH 0),
    hm twentyTwoA1 3 (hH 0), hm twentyTwoA1 2 (hH 0), hm twentyTwoA1 1 (hH 0),
    hm twentyTwoA2 1 (hH 1),
    by change (!₂[2, 0] : EuclideanSpace ℝ (Fin 2)) ∈ hexClosedSum22
       exact h7 ▸ hm twentyTwoA2 0 (hH 1),
    hm twentyTwoA3 21 (hH 2), hm twentyTwoA3 20 (hH 2), hm twentyTwoA3 19 (hH 2),
    hm twentyTwoA3 18 (hH 2), hm twentyTwoA3 17 (hH 2)]
/-- Every negated representative `-twentyTwoMinkowskiPosVertices i` (`i : Fin 13`) belongs to the
Minkowski sum `convexHull ℝ (Set.range (hexVertex e₁ e₂ α β)) + (1 / 2 : ℝ) • C` for `k = 11`. -/
theorem neg_twentyTwoMinkowskiPosVertices_mem_sum (i : Fin 13) :
    let e₁ := twentyTwoA1 - twentyTwoA3; let e₂ := twentyTwoA2 + twentyTwoA3
    let α := hexCoordS e₁ e₂ twentyTwoA3; let β := hexCoordT e₁ e₂ twentyTwoA3
    (-twentyTwoMinkowskiPosVertices i) ∈
      convexHull ℝ (Set.range (hexVertex e₁ e₂ α β)) +
        (1 / 2 : ℝ) • (regular (2 * 11) 0 2 0).hull ℝ := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := Set.range (hexVertex hexE1 hexE2 hexAlpha hexBeta)
  have hK := body_half_smul
    (isCenteredSymmetricConvexBody_hull_regular (k := 11) (by decide) two_pos 0)
  obtain ⟨h, hh, c, hc, hsum⟩ := twentyTwoMinkowskiPosVertices_mem_sum i
  refine ⟨-h, convexHull_min (s := S) (t := {x | -x ∈ convexHull ℝ S})
    (by rintro _ ⟨r, rfl⟩; refine subset_convexHull ℝ S ⟨r + 3, ?_⟩
        rw [twentyTwo_hexVertex_eq]; fin_cases r <;> simp)
    (fun x hx y hy a b ha hb hab ↦ by
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      rw [neg_add, ← smul_neg, ← smul_neg]; exact (convex_convexHull ℝ S) hx hy ha hb hab) hh,
    -c, hK.neg_mem hc, by rw [← hsum, neg_add]⟩

/-! ### Literal Line `l₁` Discrepancy Counterexamples -/

/-- Y-coordinate along the literal first separating line `l₁` printed with `- a^6_x` on the
left-hand side. -/
noncomputable def twentyTwoLiteralLine1Y (x : ℝ) : ℝ :=
  sin (12 * π / 22) + twentyTwoA6 0 + 1 / 300 +
    ((twentyTwoA6 1 - twentyTwoA1 1) / (twentyTwoA6 0 - twentyTwoA1 0)) *
      (x - cos (12 * π / 22) - twentyTwoA6 0)
/-- Function-level unfolding of `twentyTwoLiteralLine1Y`. -/
theorem twentyTwoLiteralLine1Y_def :
    twentyTwoLiteralLine1Y = fun x ↦ sin (12 * π / 22) + twentyTwoA6 0 + 1 / 300 +
      ((twentyTwoA6 1 - twentyTwoA1 1) / (twentyTwoA6 0 - twentyTwoA1 0)) *
        (x - cos (12 * π / 22) - twentyTwoA6 0) := by rfl
/-- Evaluation of `twentyTwoLiteralLine1Y` at `x`. -/
@[simp, grind =]
theorem twentyTwoLiteralLine1Y_apply (x : ℝ) :
    twentyTwoLiteralLine1Y x = sin (12 * π / 22) + twentyTwoA6 0 + 1 / 300 +
      ((twentyTwoA6 1 - twentyTwoA1 1) / (twentyTwoA6 0 - twentyTwoA1 0)) *
        (x - cos (12 * π / 22) - twentyTwoA6 0) := by rfl

/-- The vertex `p = -twentyTwoMinkowskiPosVertices 12` (`= regHalfVertex 11 6 + twentyTwoA6`)
belongs to `convexHull ℝ (Set.range (hexVertex e₁ e₂ α β)) + (1 / 2 : ℝ) • C`, has coordinates
`(cos(12π/22) + a^6_x, sin(12π/22) + a^6_y)`, and lies strictly above `twentyTwoLiteralLine1Y`. -/
theorem twentyTwo_vertex_above_literal_line1 :
    let e₁ := twentyTwoA1 - twentyTwoA3; let e₂ := twentyTwoA2 + twentyTwoA3
    let α := hexCoordS e₁ e₂ twentyTwoA3; let β := hexCoordT e₁ e₂ twentyTwoA3
    let p := -twentyTwoMinkowskiPosVertices 12
    p ∈ convexHull ℝ (Set.range (hexVertex e₁ e₂ α β)) +
          (1 / 2 : ℝ) • (regular (2 * 11) 0 2 0).hull ℝ ∧
      p 0 = cos (12 * π / 22) + twentyTwoA6 0 ∧ p 1 = sin (12 * π / 22) + twentyTwoA6 1 ∧
      twentyTwoLiteralLine1Y (p 0) < p 1 := by
  intro e₁ e₂ α β p
  have hp_eq : p = regHalfVertex 11 6 + twentyTwoA6 := by
    have h17 : (17 : ℝ) * π / 11 = 6 * π / 11 + π := by ring
    ext j; fin_cases j <;>
      (simp [p, twentyTwoMinkowskiPosVertices_apply, twentyTwoA6_def, h17]; ring)
  have h12 : 12 * π / 22 = 6 * π / 11 := by ring
  have hp0 : p 0 = cos (12 * π / 22) + twentyTwoA6 0 := by simp [hp_eq, h12]
  have hp1 : p 1 = sin (12 * π / 22) + twentyTwoA6 1 := by simp [hp_eq, h12]
  refine ⟨neg_twentyTwoMinkowskiPosVertices_mem_sum 12, hp0, hp1, ?_⟩
  rw [twentyTwoLiteralLine1Y_apply, hp0, hp1,
    show cos (12 * π / 22) + twentyTwoA6 0 - cos (12 * π / 22) - twentyTwoA6 0 = 0 by ring,
    mul_zero, add_zero]
  obtain ⟨_, _, _, _, ⟨_, _⟩, ⟨_, _⟩⟩ := twentyTwo_coord_bounds; linarith
/-- Even on the half-open hexagon tile `hexTile e₁ e₂ α β`, the point `0 + regHalfVertex 11 6`
belongs to `hexTile e₁ e₂ α β + (1 / 2 : ℝ) • C` and lies strictly above
`twentyTwoLiteralLine1Y`. -/
theorem exists_twentyTwo_hexTile_sum_above_literal_line1 :
    let e₁ := twentyTwoA1 - twentyTwoA3; let e₂ := twentyTwoA2 + twentyTwoA3
    let α := hexCoordS e₁ e₂ twentyTwoA3; let β := hexCoordT e₁ e₂ twentyTwoA3
    ∃ p ∈ hexTile e₁ e₂ α β + (1 / 2 : ℝ) • (regular (2 * 11) 0 2 0).hull ℝ,
      twentyTwoLiteralLine1Y (p 0) < p 1 := by
  dsimp only
  obtain ⟨_, hα₁, hα₂, hβ₁, hβ₂, hαβ⟩ := twentyTwo_hex_params
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ hexTile hexE1 hexE2 hexAlpha hexBeta := by
    rw [mem_hexTile_iff, hexCoordS_zero, hexCoordT_zero, hexL1_def, hexL2_def, hexL3_def]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  refine ⟨(0 : EuclideanSpace ℝ (Fin 2)) + regHalfVertex 11 6,
    ⟨0, h0_mem, regHalfVertex 11 6, regHalfVertex_mem_half_hull (by decide) 6, rfl⟩, ?_⟩
  have h12 : 12 * π / 22 = 6 * π / 11 := by ring
  rw [zero_add, twentyTwoLiteralLine1Y_apply, show regHalfVertex 11 6 0 = cos (12 * π / 22) by
    simp [h12], show regHalfVertex 11 6 1 = sin (12 * π / 22) by simp [h12],
    show cos (12 * π / 22) - cos (12 * π / 22) - twentyTwoA6 0 = -twentyTwoA6 0 by ring]
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, _, _, ⟨_, _⟩, ⟨_, _⟩⟩ := twentyTwo_coord_bounds
  have hm1_hi : (twentyTwoA6 1 - twentyTwoA1 1) / (twentyTwoA6 0 - twentyTwoA1 0) ≤ 0.25 := by
    rw [div_le_iff_of_neg (by linarith : twentyTwoA6 0 - twentyTwoA1 0 < 0)]; linarith
  nlinarith [mul_le_mul_of_nonneg_right hm1_hi (by linarith : 0 ≤ -twentyTwoA6 0)]

/-! ### Repaired Line `l₁`, Literal Line `l₂`, and Strict Minkowski-Sum Separation -/

/-- Y-coordinate along the repaired first separating line `l₁`, replacing `- a^6_x` on the
left-hand side with `- a^6_y`. -/
noncomputable def twentyTwoRepairedLine1Y (x : ℝ) : ℝ :=
  sin (12 * π / 22) + twentyTwoA6 1 + 1 / 300 +
    ((twentyTwoA6 1 - twentyTwoA1 1) / (twentyTwoA6 0 - twentyTwoA1 0)) *
      (x - cos (12 * π / 22) - twentyTwoA6 0)
/-- Function-level unfolding of `twentyTwoRepairedLine1Y`. -/
theorem twentyTwoRepairedLine1Y_def :
    twentyTwoRepairedLine1Y = fun x ↦ sin (12 * π / 22) + twentyTwoA6 1 + 1 / 300 +
      ((twentyTwoA6 1 - twentyTwoA1 1) / (twentyTwoA6 0 - twentyTwoA1 0)) *
        (x - cos (12 * π / 22) - twentyTwoA6 0) := by rfl
/-- Evaluation of `twentyTwoRepairedLine1Y` at `x`. -/
@[simp, grind =]
theorem twentyTwoRepairedLine1Y_apply (x : ℝ) :
    twentyTwoRepairedLine1Y x = sin (12 * π / 22) + twentyTwoA6 1 + 1 / 300 +
      ((twentyTwoA6 1 - twentyTwoA1 1) / (twentyTwoA6 0 - twentyTwoA1 0)) *
        (x - cos (12 * π / 22) - twentyTwoA6 0) := by rfl

/-- Y-coordinate along the second separating line `l₂`. -/
noncomputable def twentyTwoLine2Y (x : ℝ) : ℝ :=
  sin (4 * π / 22) + twentyTwoA1 1 + 1 / 50 +
    ((sin (4 * π / 22) - sin (2 * π / 22)) / (cos (4 * π / 22) - cos (2 * π / 22))) *
      (x - cos (4 * π / 22) - twentyTwoA1 0)
/-- Function-level unfolding of `twentyTwoLine2Y`. -/
theorem twentyTwoLine2Y_def :
    twentyTwoLine2Y = fun x ↦ sin (4 * π / 22) + twentyTwoA1 1 + 1 / 50 +
      ((sin (4 * π / 22) - sin (2 * π / 22)) / (cos (4 * π / 22) - cos (2 * π / 22))) *
        (x - cos (4 * π / 22) - twentyTwoA1 0) := by rfl
/-- Evaluation of `twentyTwoLine2Y` at `x`. -/
@[simp, grind =]
theorem twentyTwoLine2Y_apply (x : ℝ) :
    twentyTwoLine2Y x = sin (4 * π / 22) + twentyTwoA1 1 + 1 / 50 +
      ((sin (4 * π / 22) - sin (2 * π / 22)) / (cos (4 * π / 22) - cos (2 * π / 22))) *
        (x - cos (4 * π / 22) - twentyTwoA1 0) := by rfl

private lemma inner_slope_vec (m : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ⟪(!₂[-m, 1] : EuclideanSpace ℝ (Fin 2)), p⟫ = -m * p 0 + p 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]
private lemma twentyTwo_line_sep_master {m W N δ : ℝ} {v : EuclideanSpace ℝ (Fin 2)} (hδ : 0 < δ)
    (hA1 : |⟪(!₂[-m, 1] : EuclideanSpace ℝ (Fin 2)), twentyTwoA1⟫| ≤ W)
    (hA2 : |⟪(!₂[-m, 1] : EuclideanSpace ℝ (Fin 2)), twentyTwoA2⟫| ≤ W)
    (hA3 : |⟪(!₂[-m, 1] : EuclideanSpace ℝ (Fin 2)), twentyTwoA3⟫| ≤ W)
    (hC_vert : ∀ j : Fin 22, ⟪(!₂[-m, 1] : EuclideanSpace ℝ (Fin 2)), regHalfVertex 11 j⟫ ≤ N)
    (hv_gt : 2 * W + 2 * N + δ < ⟪(!₂[-m, 1] : EuclideanSpace ℝ (Fin 2)), v⟫) :
    (∀ p ∈ hexClosedSum22, p 1 < (W + N + δ) + m * p 0) ∧
      (∀ p ∈ hexClosedSum22, (W + N + δ) + m * (p + v) 0 < (p + v) 1) ∧
      Disjoint hexTileSum22 ((fun x ↦ x + v) '' hexTileSum22) := by
  let u : EuclideanSpace ℝ (Fin 2) := !₂[-m, 1]
  obtain ⟨hdet, hα₁, hα₂, hβ₁, hβ₂, hαβ⟩ := twentyTwo_hex_params
  have hH_abs (i : Fin 6) : |⟪u, hexVertex hexE1 hexE2 hexAlpha hexBeta i⟫| ≤ W := by
    rw [twentyTwo_hexVertex_eq]; fin_cases i <;>
      simpa [inner_neg_right, abs_neg] using (by assumption)
  let S : Set (EuclideanSpace ℝ (Fin 2)) := Set.range (hexVertex hexE1 hexE2 hexAlpha hexBeta)
  have hH_hull (w : EuclideanSpace ℝ (Fin 2))
      (hw : ∀ i : Fin 6, ⟪w, hexVertex hexE1 hexE2 hexAlpha hexBeta i⟫ ≤ W) :
      ∀ h ∈ convexHull ℝ S, ⟪w, h⟫ ≤ W :=
    convexHull_min (s := S) (t := {x | ⟪w, x⟫ ≤ W}) (by rintro _ ⟨i, rfl⟩; exact hw i)
      fun x hx y hy a b ha hb hab ↦ by
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
          (mul_le_mul_of_nonneg_left hy hb)).trans_eq (by linear_combination W * hab)
  have hH_le : ∀ h ∈ convexHull ℝ S, ⟪u, h⟫ ≤ W := hH_hull u fun i ↦ (abs_le.mp (hH_abs i)).2
  have hH_ge (h : EuclideanSpace ℝ (Fin 2)) (hh : h ∈ convexHull ℝ S) : -W ≤ ⟪u, h⟫ := by
    have hneg := hH_hull (-u) (fun i ↦ by rw [inner_neg_left]; linarith [(abs_le.mp (hH_abs i)).1])
      h hh
    rw [inner_neg_left] at hneg; linarith
  have hC_le : ∀ c ∈ halfHull22, ⟪u, c⟫ ≤ N :=
    inner_le_of_mem_half_hull_vertices (k := 11) (by decide) hC_vert
  have hK := body_half_smul
    (isCenteredSymmetricConvexBody_hull_regular (k := 11) (by decide) two_pos 0)
  refine ⟨fun p ⟨h, hh, c, hc, hp⟩ ↦ ?_, fun p ⟨h, hh, c, hc, hp⟩ ↦ ?_,
    disjoint_sum_of_strict_sep_of_half_hull (k := 11) (by decide) hdet hα₁ hα₂ hβ₁ hβ₂ hαβ
      (u := u) (v := v) (M := W + δ / 2) (N := N) (M' := W + 2 * N + δ / 2)
      (fun i ↦ by linarith [(abs_le.mp (hH_abs i)).2]) hC_le
      (fun i ↦ by rw [inner_add_right]; linarith [(abs_le.mp (hH_abs i)).1]) (by linarith)⟩
  · have hsum : ⟪u, p⟫ ≤ W + N := by
      rw [← hp, inner_add_right]; exact add_le_add (hH_le h hh) (hC_le c hc)
    rw [inner_slope_vec] at hsum; linarith
  · have hc_ge : -N ≤ ⟪u, c⟫ := by
      have hneg := hC_le (-c) (hK.neg_mem hc); rw [inner_neg_right] at hneg; linarith
    have hsum : W + N + δ < ⟪u, p + v⟫ := by
      rw [← hp, inner_add_right, inner_add_right]; linarith [hH_ge h hh]
    rw [inner_slope_vec] at hsum; linarith
private lemma line1_normal_cone_bound :
    let m₁ := (twentyTwoA6 1 - twentyTwoA1 1) / (twentyTwoA6 0 - twentyTwoA1 0)
    ∀ j : Fin 22, ⟪(!₂[-m₁, 1] : EuclideanSpace ℝ (Fin 2)), regHalfVertex 11 j⟫ ≤
      ⟪(!₂[-m₁, 1] : EuclideanSpace ℝ (Fin 2)), regHalfVertex 11 6⟫ := by
  intro m₁ j
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, _, _, ⟨_, _⟩, ⟨_, _⟩⟩ := twentyTwo_coord_bounds
  obtain ⟨_, _⟩ := cos_pi_div_eleven_bounds; obtain ⟨hs1_lo, _⟩ := sin_pi_div_eleven_bounds
  have hden : twentyTwoA6 0 - twentyTwoA1 0 < 0 := by linarith
  have hm1_b : 0.2420 ≤ m₁ ∧ m₁ ≤ 0.2421 :=
    ⟨(le_div_iff_of_neg hden).mpr (by linarith), (div_le_iff_of_neg hden).mpr (by linarith)⟩
  have hs1_pos : 0 < sin (π / 11) := by linarith
  let c₆ : ℝ := m₁ / sin (π / 11); let c₅ : ℝ := 1 - c₆ * cos (π / 11)
  have hc₅ : 0 ≤ c₅ := by
    dsimp [c₅, c₆]; rw [div_mul_eq_mul_div, sub_nonneg, div_le_one hs1_pos]; nlinarith [hm1_b.2]
  have hn5 : regUnitNormal 11 5 = !₂[0, 1] := by
    ext k; fin_cases k <;> simp [regUnitNormal_apply, show (2 * (5 : ℝ) + 1) * π / (2 * 11) =
      π / 2 by ring]
  have hn6 : regUnitNormal 11 6 = !₂[-sin (π / 11), cos (π / 11)] := by
    have h6 : (2 * (6 : ℝ) + 1) * π / (2 * 11) = π / 11 + π / 2 := by ring
    ext k; fin_cases k <;> simp [regUnitNormal_apply, h6, cos_add_pi_div_two, sin_add_pi_div_two]
  have hu₁ : (!₂[-m₁, 1] : EuclideanSpace ℝ (Fin 2)) =
      c₅ • regUnitNormal 11 5 + c₆ • regUnitNormal 11 6 := by
    rw [hn5, hn6]; ext k; fin_cases k <;> simp [c₅, c₆, div_mul_cancel₀ m₁ hs1_pos.ne']
  have h5_6 : ⟪regUnitNormal 11 5, regHalfVertex 11 6⟫ = cos (π / (2 * 11)) := by
    rw [inner_regUnitNormal_regHalfVertex_eq (by decide) 5 6, ← cos_neg]; congr 1; norm_num; ring
  have h6_6 : ⟪regUnitNormal 11 6, regHalfVertex 11 6⟫ = cos (π / (2 * 11)) := by
    rw [inner_regUnitNormal_regHalfVertex_eq (by decide) 6 6]; congr 1; norm_num
  rw [hu₁, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left]
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      ((inner_regUnitNormal_regHalfVertex_le (by decide) 5 j).trans_eq h5_6.symm) hc₅)
    (mul_le_mul_of_nonneg_left
      ((inner_regUnitNormal_regHalfVertex_le (by decide) 6 j).trans_eq h6_6.symm)
      (div_nonneg (by linarith [hm1_b.1]) hs1_pos.le))
private lemma line1_separation_all :
    (∀ p ∈ hexClosedSum22, p 1 < twentyTwoRepairedLine1Y (p 0)) ∧
      (∀ p ∈ hexClosedSum22,
        twentyTwoRepairedLine1Y ((p + (3 : ℝ) • hexE1) 0) < (p + (3 : ℝ) • hexE1) 1) ∧
      Disjoint hexTileSum22 ((fun x ↦ x + (3 : ℝ) • hexE1) '' hexTileSum22) := by
  let m₁ : ℝ := (twentyTwoA6 1 - twentyTwoA1 1) / (twentyTwoA6 0 - twentyTwoA1 0)
  let u₁ : EuclideanSpace ℝ (Fin 2) := !₂[-m₁, 1]
  let W₁ : ℝ := ⟪u₁, twentyTwoA6⟫; let N₁ : ℝ := ⟪u₁, regHalfVertex 11 6⟫
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, _, _, ⟨_, _⟩, ⟨_, _⟩⟩ := twentyTwo_coord_bounds
  obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ := six_pi_div_eleven_bounds
  have hden : twentyTwoA6 0 - twentyTwoA1 0 < 0 := by linarith
  have hm1_b : 0.24203 ≤ m₁ ∧ m₁ ≤ 0.24206 :=
    ⟨(le_div_iff_of_neg hden).mpr (by linarith), (div_le_iff_of_neg hden).mpr (by linarith)⟩
  have hu1_A1 : ⟪u₁, twentyTwoA1⟫ = W₁ := by
    have hm : m₁ * (twentyTwoA6 0 - twentyTwoA1 0) = twentyTwoA6 1 - twentyTwoA1 1 :=
      div_mul_cancel₀ _ hden.ne
    dsimp [u₁, W₁]; rw [inner_slope_vec, inner_slope_vec]; linarith
  have hW1_lo : 0.51395 ≤ W₁ := by dsimp [W₁, u₁]; rw [inner_slope_vec]; nlinarith
  have hN1_hi : N₁ ≤ 1.02430 := by
    dsimp [N₁, u₁]; simp only [inner_slope_vec, regHalfVertex_apply, ↓reduceIte, Fin.reduceEq]
    push_cast; nlinarith [hm1_b.1, hm1_b.2]
  have hv_gt : 2 * W₁ + 2 * N₁ + 1 / 300 < ⟪u₁, (3 : ℝ) • hexE1⟫ := by
    rw [real_inner_smul_right, show hexE1 = twentyTwoA1 + twentyTwoA6 from
      twentyTwoA1_add_twentyTwoA6.symm, inner_add_right, hu1_A1]
    linarith [hW1_lo, hN1_hi]
  have hline_eq (x : ℝ) : (W₁ + N₁ + 1 / 300) + m₁ * x = twentyTwoRepairedLine1Y x := by
    dsimp [W₁, N₁, u₁, m₁]; simp only [inner_slope_vec, regHalfVertex_apply, ↓reduceIte,
      Fin.reduceEq, show (((6 : ℕ) : ℝ)) * π / ((11 : ℕ) : ℝ) = 12 * π / 22 by push_cast; ring,
      twentyTwoRepairedLine1Y_apply]; ring
  obtain ⟨hbelow, habove, hdisj⟩ :=
    twentyTwo_line_sep_master (m := m₁) (W := W₁) (N := N₁) (δ := 1 / 300) (v := (3 : ℝ) • hexE1)
      (by norm_num) (by change |⟪u₁, twentyTwoA1⟫| ≤ W₁; rw [hu1_A1, abs_of_nonneg (by linarith)])
      (by simp only [inner_slope_vec, twentyTwoA2_apply, ↓reduceIte, Fin.reduceEq]
          exact abs_le.mpr ⟨by linarith [hm1_b.2], by linarith [hm1_b.1]⟩)
      (by rw [show twentyTwoA3 = -twentyTwoA6 by rw [twentyTwoA6_def, neg_neg], inner_neg_right,
            abs_neg, abs_of_nonneg (by linarith : 0 ≤ W₁)])
      line1_normal_cone_bound hv_gt
  exact ⟨fun p hp ↦ hline_eq (p 0) ▸ hbelow p hp,
    fun p hp ↦ hline_eq ((p + (3 : ℝ) • hexE1) 0) ▸ habove p hp, hdisj⟩
private lemma line2_normal_cone_bound :
    let m₂ := (sin (4 * π / 22) - sin (2 * π / 22)) / (cos (4 * π / 22) - cos (2 * π / 22))
    ∀ j : Fin 22, ⟪(!₂[-m₂, 1] : EuclideanSpace ℝ (Fin 2)), regHalfVertex 11 j⟫ ≤
      ⟪(!₂[-m₂, 1] : EuclideanSpace ℝ (Fin 2)), regHalfVertex 11 2⟫ := by
  intro m₂ j
  have hs1 : 0 < sin (π / 22) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have hs3 : 0 < sin (3 * π / 22) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have hneg_m2 : -m₂ = cos (3 * π / 22) / sin (3 * π / 22) := by
    have h4 : 4 * π / 22 = 3 * π / 22 + π / 22 := by ring
    have h2 : 2 * π / 22 = 3 * π / 22 - π / 22 := by ring
    have hnum : sin (4 * π / 22) - sin (2 * π / 22) = 2 * cos (3 * π / 22) * sin (π / 22) := by
      rw [h4, h2, sin_add, sin_sub]; ring
    have hden : cos (4 * π / 22) - cos (2 * π / 22) = -(2 * sin (3 * π / 22) * sin (π / 22)) := by
      rw [h4, h2, cos_add, cos_sub]; ring
    dsimp [m₂]; rw [hnum, hden]; field_simp [hs1.ne', hs3.ne']
  have hu₂ : (!₂[-m₂, 1] : EuclideanSpace ℝ (Fin 2)) =
      (1 / sin (3 * π / 22)) • regUnitNormal 11 1 := by
    have harg : (2 * (((1 : Fin 22) : ℝ)) + 1) * π / (2 * (11 : ℕ)) = 3 * π / 22 := by
      push_cast; norm_num
    ext k; rcases (show k = 0 ∨ k = 1 from by omega) with rfl | rfl
    · simp only [Matrix.cons_val_zero, PiLp.smul_apply, smul_eq_mul, regUnitNormal_apply,
        ↓reduceIte, harg, hneg_m2, one_div_mul_eq_div]
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.smul_apply, smul_eq_mul,
        regUnitNormal_apply, Fin.reduceEq, ↓reduceIte, harg, one_div_mul_cancel hs3.ne']
  have h2_1 : ⟪regUnitNormal 11 1, regHalfVertex 11 2⟫ = cos (π / (2 * 11)) := by
    rw [inner_regUnitNormal_regHalfVertex_eq (by decide) 1 2, ← cos_neg]; congr 1; norm_num; ring
  rw [hu₂, real_inner_smul_left, real_inner_smul_left]
  exact mul_le_mul_of_nonneg_left
    ((inner_regUnitNormal_regHalfVertex_le (by decide) 1 j).trans_eq h2_1.symm) (by positivity)

private lemma line2_separation_all :
    (∀ p ∈ hexClosedSum22, p 1 < twentyTwoLine2Y (p 0)) ∧
      (∀ p ∈ hexClosedSum22,
        twentyTwoLine2Y ((p + ((3 : ℝ) • hexE1 + (2 : ℝ) • hexE2)) 0) <
          (p + ((3 : ℝ) • hexE1 + (2 : ℝ) • hexE2)) 1) ∧
      Disjoint hexTileSum22
        ((fun x ↦ x + ((3 : ℝ) • hexE1 + (2 : ℝ) • hexE2)) '' hexTileSum22) := by
  let m₂ : ℝ := (sin (4 * π / 22) - sin (2 * π / 22)) / (cos (4 * π / 22) - cos (2 * π / 22))
  let u₂ : EuclideanSpace ℝ (Fin 2) := !₂[-m₂, 1]
  let W₂ : ℝ := ⟪u₂, twentyTwoA1⟫; let N₂ : ℝ := ⟪u₂, regHalfVertex 11 2⟫
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, _, _⟩ := twentyTwo_coord_bounds
  obtain ⟨_, _⟩ := cos_pi_div_eleven_bounds; obtain ⟨_, _⟩ := sin_pi_div_eleven_bounds
  obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ := two_pi_div_eleven_bounds
  have hm2_b : -2.1900 ≤ m₂ ∧ m₂ ≤ -2.1895 := by
    dsimp [m₂]; rw [show 4 * π / 22 = 2 * π / 11 by ring, show 2 * π / 22 = π / 11 by ring]
    have hden : cos (2 * π / 11) - cos (π / 11) < 0 := by linarith
    exact ⟨(le_div_iff_of_neg hden).mpr (by linarith), (div_le_iff_of_neg hden).mpr (by linarith)⟩
  have hW2_b : 2.2512 ≤ W₂ ∧ W₂ ≤ 2.2518 := by
    dsimp [W₂, u₂]; rw [inner_slope_vec]; exact ⟨by nlinarith, by nlinarith⟩
  have hN2_hi : N₂ ≤ 2.3831 := by
    dsimp [N₂, u₂]; simp only [inner_slope_vec, regHalfVertex_apply, ↓reduceIte, Fin.reduceEq]
    push_cast; nlinarith [hm2_b.1, hm2_b.2]
  have hv_gt : 2 * W₂ + 2 * N₂ + 1 / 50 < ⟪u₂, (3 : ℝ) • hexE1 + (2 : ℝ) • hexE2⟫ := by
    have hv0 : ((3 : ℝ) • hexE1 + (2 : ℝ) • hexE2) 0 =
        3 * (twentyTwoA1 0 - twentyTwoA3 0) + 2 * (1 + twentyTwoA3 0) := by
      simp [hexE1, hexE2, twentyTwoA2_apply]; ring
    have hv1 : ((3 : ℝ) • hexE1 + (2 : ℝ) • hexE2) 1 =
        3 * (twentyTwoA1 1 - twentyTwoA3 1) + 2 * twentyTwoA3 1 := by
      simp [hexE1, hexE2, twentyTwoA2_apply]
    dsimp [u₂]; rw [inner_slope_vec, hv0, hv1]; nlinarith [hm2_b.2, hW2_b.2, hN2_hi]
  have hline_eq (x : ℝ) : (W₂ + N₂ + 1 / 50) + m₂ * x = twentyTwoLine2Y x := by
    dsimp [W₂, N₂, u₂, m₂]; simp only [inner_slope_vec, regHalfVertex_apply, ↓reduceIte,
      Fin.reduceEq, show (((2 : ℕ) : ℝ)) * π / ((11 : ℕ) : ℝ) = 4 * π / 22 by push_cast; ring,
      twentyTwoLine2Y_apply]; ring
  obtain ⟨hbelow, habove, hdisj⟩ :=
    twentyTwo_line_sep_master (m := m₂) (W := W₂) (N := N₂) (δ := 1 / 50)
      (v := (3 : ℝ) • hexE1 + (2 : ℝ) • hexE2) (by norm_num)
      (by change |W₂| ≤ W₂; rw [abs_of_nonneg (by linarith [hW2_b.1])])
      (by simp only [inner_slope_vec, twentyTwoA2_apply, ↓reduceIte, Fin.reduceEq]
          exact abs_le.mpr ⟨by linarith [hm2_b.2, hW2_b.1], by linarith [hm2_b.1, hW2_b.1]⟩)
      (by rw [inner_slope_vec]
          exact abs_le.mpr ⟨by nlinarith [hm2_b.2, hW2_b.1], by nlinarith [hm2_b.1, hW2_b.1]⟩)
      line2_normal_cone_bound hv_gt
  exact ⟨fun p hp ↦ hline_eq (p 0) ▸ hbelow p hp,
    fun p hp ↦ hline_eq ((p + ((3 : ℝ) • hexE1 + (2 : ℝ) • hexE2)) 0) ▸ habove p hp, hdisj⟩

/-- All `26` vertices `± twentyTwoMinkowskiPosVertices i` (`i : Fin 13`) of `H ⊕ C / 2` lie
strictly below the repaired line `twentyTwoRepairedLine1Y`. -/
theorem twentyTwoMinkowskiVertices_below_repaired_line1 (i : Fin 13) :
    (twentyTwoMinkowskiPosVertices i) 1 <
        twentyTwoRepairedLine1Y ((twentyTwoMinkowskiPosVertices i) 0) ∧
      (-twentyTwoMinkowskiPosVertices i) 1 <
        twentyTwoRepairedLine1Y ((-twentyTwoMinkowskiPosVertices i) 0) :=
  ⟨line1_separation_all.1 _ (twentyTwoMinkowskiPosVertices_mem_sum i),
    line1_separation_all.1 _ (neg_twentyTwoMinkowskiPosVertices_mem_sum i)⟩

/-- All `26` shifted vertices `± twentyTwoMinkowskiPosVertices i + v₁` (`i : Fin 13`,
`v₁ = 3 • (twentyTwoA1 + twentyTwoA6)`) of `H₂ ⊕ C / 2` lie strictly above
`twentyTwoRepairedLine1Y`. -/
theorem twentyTwoMinkowskiVertices_v1_above_repaired_line1 (i : Fin 13) :
    let v₁ := (3 : ℝ) • (twentyTwoA1 + twentyTwoA6)
    twentyTwoRepairedLine1Y ((twentyTwoMinkowskiPosVertices i + v₁) 0) <
        (twentyTwoMinkowskiPosVertices i + v₁) 1 ∧
      twentyTwoRepairedLine1Y ((-twentyTwoMinkowskiPosVertices i + v₁) 0) <
        (-twentyTwoMinkowskiPosVertices i + v₁) 1 := by
  dsimp only; rw [twentyTwoA1_add_twentyTwoA6]
  exact ⟨line1_separation_all.2.1 _ (twentyTwoMinkowskiPosVertices_mem_sum i),
    line1_separation_all.2.1 _ (neg_twentyTwoMinkowskiPosVertices_mem_sum i)⟩

/-- All `26` vertices `± twentyTwoMinkowskiPosVertices i` (`i : Fin 13`) of `H ⊕ C / 2` lie
strictly below the second separating line `twentyTwoLine2Y`. -/
theorem twentyTwoMinkowskiVertices_below_line2 (i : Fin 13) :
    (twentyTwoMinkowskiPosVertices i) 1 <
        twentyTwoLine2Y ((twentyTwoMinkowskiPosVertices i) 0) ∧
      (-twentyTwoMinkowskiPosVertices i) 1 <
        twentyTwoLine2Y ((-twentyTwoMinkowskiPosVertices i) 0) :=
  ⟨line2_separation_all.1 _ (twentyTwoMinkowskiPosVertices_mem_sum i),
    line2_separation_all.1 _ (neg_twentyTwoMinkowskiPosVertices_mem_sum i)⟩

/-- All `26` shifted vertices `± twentyTwoMinkowskiPosVertices i + (v₁ + v₂)` (`i : Fin 13`,
`v₁ = 3 • (twentyTwoA1 + twentyTwoA6)`, `v₂ = 2 • (twentyTwoA2 + twentyTwoA3)`) of `H₃ ⊕ C / 2`
lie strictly above `twentyTwoLine2Y`. -/
theorem twentyTwoMinkowskiVertices_v1_add_v2_above_line2 (i : Fin 13) :
    let v₁ := (3 : ℝ) • (twentyTwoA1 + twentyTwoA6); let v₂ := (2 : ℝ) • (twentyTwoA2 + twentyTwoA3)
    twentyTwoLine2Y ((twentyTwoMinkowskiPosVertices i + (v₁ + v₂)) 0) <
        (twentyTwoMinkowskiPosVertices i + (v₁ + v₂)) 1 ∧
      twentyTwoLine2Y ((-twentyTwoMinkowskiPosVertices i + (v₁ + v₂)) 0) <
        (-twentyTwoMinkowskiPosVertices i + (v₁ + v₂)) 1 := by
  dsimp only; rw [twentyTwoA1_add_twentyTwoA6]
  exact ⟨line2_separation_all.2.1 _ (twentyTwoMinkowskiPosVertices_mem_sum i),
    line2_separation_all.2.1 _ (neg_twentyTwoMinkowskiPosVertices_mem_sum i)⟩

/-! ### Regular Proper `6`-Coloring of the Regular `22`-gon (`k = 11`) -/

/-- The Minkowski plane whose unit ball is the canonical regular `22`-gon
`(Polygon.regular (2 * 11) 0 2 0).hull ℝ` admits a regular proper `6`-coloring. -/
theorem exists_regularColoring_twenty_two_gon :
    ∃ c : (unitDistGraph
        (MinkowskiNormedSpace ((regular (2 * 11) 0 2 0).hull ℝ)
          (isCenteredSymmetricConvexBody_hull_regular (k := 11) (by decide) two_pos 0))).Coloring
        (Fin 6),
      IsRegularColoring
        (c : MinkowskiNormedSpace ((regular (2 * 11) 0 2 0).hull ℝ)
            (isCenteredSymmetricConvexBody_hull_regular (k := 11) (by decide) two_pos 0) →
          Fin 6) := by
  obtain ⟨hdet, hα₁, hα₂, hβ₁, hβ₂, hαβ⟩ := twentyTwo_hex_params
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, _, _⟩ := twentyTwo_coord_bounds
  obtain ⟨_, _⟩ := twentyTwo_det_bounds
  have hK := body_half_smul
    (isCenteredSymmetricConvexBody_hull_regular (k := 11) (by decide) two_pos 0)
  have hv_mem (i : Fin 6) : hexVertex hexE1 hexE2 hexAlpha hexBeta i ∈ halfHull22 := by
    have hm1 := hK.convex (regHalfVertex_mem_half_hull (k := 11) (by decide) 2)
      (regHalfVertex_mem_half_hull (by decide) 3) (a := 1 - 17 / 25) (b := 17 / 25)
      (by norm_num) (by norm_num) (by ring)
    rw [twentyTwo_hexVertex_eq]; fin_cases i
    exacts [hm1, regHalfVertex_mem_half_hull (by decide) 0,
      regHalfVertex_mem_half_hull (by decide) 21, hK.neg_mem hm1,
      hK.neg_mem (regHalfVertex_mem_half_hull (by decide) 0),
      hK.neg_mem (regHalfVertex_mem_half_hull (by decide) 21)]
  have hn1_hi : ‖(3 : ℝ) • hexE1‖ ^ 2 ≤ 9.0 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.smul_apply, smul_eq_mul, hexE1, PiLp.sub_apply]; nlinarith
  have hn2_hi : ‖(2 : ℝ) • hexE2‖ ^ 2 ≤ 15.7 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.smul_apply, smul_eq_mul, hexE2, PiLp.add_apply, twentyTwoA2_apply,
      ↓reduceIte, Fin.reduceEq]; nlinarith
  have hd_sub_lo : 120.4 ≤ (hexDet ((3 : ℝ) • hexE1) ((2 : ℝ) • hexE2)) ^ 2 := by
    rw [hexDet_smul_left, hexDet_smul_right]; nlinarith
  have hlat1 : 16 * ‖(3 : ℝ) • hexE1‖ ^ 2 <
      4 * (hexDet ((3 : ℝ) • hexE1) ((2 : ℝ) • hexE2)) ^ 2 := by linarith
  have hlat2 : 16 * ‖(2 : ℝ) • hexE2‖ ^ 2 <
      4 * (hexDet ((3 : ℝ) • hexE1) ((2 : ℝ) • hexE2)) ^ 2 := by linarith
  have hn1m1 : 16 < ‖(3 : ℝ) • hexE1 - (2 : ℝ) • hexE2‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hexE1, hexE2, PiLp.add_apply,
      twentyTwoA2_apply, ↓reduceIte, Fin.reduceEq]; nlinarith
  exact exists_regularColoring_six_of_triple (k := 11) (by decide) (a := 2) (b := 3)
    (by decide) (by decide) (by decide) (t := 17 / 25) (by norm_num) (by norm_num)
    hdet hα₁ hα₂ hβ₁ hβ₂ hαβ hlat1 hlat2 line1_separation_all.2.2 line2_separation_all.2.2
    (disjoint_of_norm_sq_gt_sixteen (k := 11) (by decide) hdet hα₁ hα₂ hβ₁ hβ₂ hαβ hv_mem hn1m1)

end Papers.arxiv_2301_13695
