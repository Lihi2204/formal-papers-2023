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

public import Papers.arxiv_2301_13695.RegularHexSetup

/-!
# Regular 6-gon and Regular 8-gon Colorings with Shared Verification Helpers

Shared polygon-verification lemmas for Section 2--3/Appendix coloring arguments together with the
exact radical regular proper `6`-colorings for the regular `6`-gon (`k = 3`) and the regular
`8`-gon (`k = 4`):

* **Shared case-verification helpers**: `disjoint_of_norm_sq_gt_sixteen`,
  `hex_param_bounds_of_neg_det`, and `regHalfVertex_eq_vec`.
* **Regular `6`-gon (`k = 3`)**: `exists_regularColoring_six_gon`, taking `A₁ = regHalfVertex 3 1`.
* **Regular `8`-gon (`k = 4`)**: `exists_regularColoring_eight_gon`, taking `A₁` as the midpoint of
  edge `regHalfVertex 4 1 -- regHalfVertex 4 2`.

## Main declarations

* `disjoint_of_norm_sq_gt_sixteen`
* `hex_param_bounds_of_neg_det`
* `regHalfVertex_eq_vec`
* `exists_regularColoring_six_gon`
* `exists_regularColoring_eight_gon`

## Source correspondence

* `szines.tex`: Theorem 1 (`\label{theorem1}`, `k = 3, 4` cases)
  and Section 2 (`\label{coloring}`, lines 250--293, regular octagon coloring,
  `arXiv:2301.13695v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_13695

open Metric Set Convex SimpleGraph Polygon
open scoped EuclideanGeometry RealInnerProductSpace Pointwise

/-! ### Shared Case-Verification Helpers -/

section SharedHelpers

/-- If every vertex of `hexVertex e₁ e₂ α β` lies in `(1 / 2 : ℝ) • C` (where `C` is the canonical
regular `2 * k`-gon of circumradius `2`) and `16 < ‖v‖ ^ 2`, then
`hexTile e₁ e₂ α β + (1 / 2 : ℝ) • C` is disjoint from its translate by `v`. -/
theorem disjoint_of_norm_sq_gt_sixteen {k : ℕ} (hk : 2 ≤ k)
    {e₁ e₂ : EuclideanSpace ℝ (Fin 2)} {α β : ℝ}
    (hdet : hexDet e₁ e₂ ≠ 0) (hα₁ : -1 / 2 < α) (hα₂ : α < 0) (hβ₁ : 0 < β)
    (hβ₂ : β < 1 / 2) (hαβ : 1 / 2 < β - α)
    (hVert : ∀ i : Fin 6, hexVertex e₁ e₂ α β i ∈ (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : 16 < ‖v‖ ^ 2) :
    Disjoint (hexTile e₁ e₂ α β + (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ)
      ((fun x ↦ x + v) ''
        (hexTile e₁ e₂ α β + (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ)) := by
  have hC := body_half_smul (isCenteredSymmetricConvexBody_hull_regular hk two_pos 0)
  have hK_ball : (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rintro _ ⟨c, hc, rfl⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
    have hc_norm : ‖c‖ ≤ 2 := by
      rw [hull_def, vertexSet_def] at hc
      have hsub : convexHull ℝ (Set.range (regular (2 * k) 0 2 0)) ⊆
          closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
        refine convexHull_min ?_ (convex_closedBall 0 2)
        rintro _ ⟨j, rfl⟩
        rw [mem_closedBall_zero_iff, ← dist_zero_right]
        exact (dist_regular_center (2 * k) 0 zero_le_two 0 j).le
      simpa [mem_closedBall_zero_iff] using hsub hc
    linarith
  have hH_ball : hexTile e₁ e₂ α β ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ((hexTile_subset_convexHull hdet hα₁ hα₂ hβ₁ hβ₂ hαβ).trans
      (convexHull_min (by rintro _ ⟨i, rfl⟩; exact hVert i) hC.convex)).trans hK_ball
  have hv_gt : 4 < ‖v‖ := by nlinarith [norm_nonneg v]
  exact disjoint_sum_of_norm_gt_four hH_ball hK_ball hv_gt

/-- Reduction of the hexagon tile admissibility inequalities `hexDet e₁ e₂ ≠ 0`,
`-1 / 2 < hexCoordS e₁ e₂ A₃ < 0`, `0 < hexCoordT e₁ e₂ A₃ < 1 / 2`, and
`1 / 2 < hexCoordT e₁ e₂ A₃ - hexCoordS e₁ e₂ A₃` when `hexDet e₁ e₂ < 0`. -/
theorem hex_param_bounds_of_neg_det {e₁ e₂ A₃ : EuclideanSpace ℝ (Fin 2)}
    (hd_neg : hexDet e₁ e₂ < 0)
    (hs_pos : 0 < A₃ 0 * e₂ 1 - A₃ 1 * e₂ 0)
    (hs_lt : 2 * (A₃ 0 * e₂ 1 - A₃ 1 * e₂ 0) < -(hexDet e₁ e₂))
    (ht_neg : e₁ 0 * A₃ 1 - e₁ 1 * A₃ 0 < 0)
    (ht_gt : hexDet e₁ e₂ < 2 * (e₁ 0 * A₃ 1 - e₁ 1 * A₃ 0))
    (hdiff : -(hexDet e₁ e₂) <
      2 * ((A₃ 0 * e₂ 1 - A₃ 1 * e₂ 0) - (e₁ 0 * A₃ 1 - e₁ 1 * A₃ 0))) :
    hexDet e₁ e₂ ≠ 0 ∧
      -1 / 2 < hexCoordS e₁ e₂ A₃ ∧ hexCoordS e₁ e₂ A₃ < 0 ∧
      0 < hexCoordT e₁ e₂ A₃ ∧ hexCoordT e₁ e₂ A₃ < 1 / 2 ∧
      1 / 2 < hexCoordT e₁ e₂ A₃ - hexCoordS e₁ e₂ A₃ := by
  have hd_ne : hexDet e₁ e₂ ≠ 0 := hd_neg.ne
  have hS : hexCoordS e₁ e₂ A₃ = (A₃ 0 * e₂ 1 - A₃ 1 * e₂ 0) / hexDet e₁ e₂ :=
    hexCoordS_def e₁ e₂ A₃
  have hT : hexCoordT e₁ e₂ A₃ = (e₁ 0 * A₃ 1 - e₁ 1 * A₃ 0) / hexDet e₁ e₂ :=
    hexCoordT_def e₁ e₂ A₃
  refine ⟨hd_ne, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hS, lt_div_iff_of_neg hd_neg]; linarith
  · rw [hS, div_lt_iff_of_neg hd_neg]; linarith
  · rw [hT, lt_div_iff_of_neg hd_neg]; linarith
  · rw [hT, div_lt_iff_of_neg hd_neg]; linarith
  · rw [hT, hS, ← sub_div, lt_div_iff_of_neg hd_neg]; linarith

/-- Explicit coordinate identification for `regHalfVertex k m`. -/
theorem regHalfVertex_eq_vec {k m : ℕ} {x y : ℝ}
    (hx : Real.cos (((m : ℕ) : ℝ) * Real.pi / ((k : ℕ) : ℝ)) = x)
    (hy : Real.sin (((m : ℕ) : ℝ) * Real.pi / ((k : ℕ) : ℝ)) = y) :
    regHalfVertex k m = !₂[x, y] := by
  ext i; rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl
  · simp [regHalfVertex_apply, hx]
  · simp [regHalfVertex_apply, hy]

private lemma norm_sq_two_vec (a b : ℝ) :
    ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp

private lemma sqrt2_bounds : (1.414 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.415 := by
  have h0 : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor <;> nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

end SharedHelpers

/-! ### Regular 6-gon (`k = 3`) -/

section SixGon

private lemma regHalfVertex_three_0 : regHalfVertex 3 0 = !₂[1, 0] :=
  regHalfVertex_eq_vec (by simp) (by simp)

private lemma regHalfVertex_three_1 : regHalfVertex 3 1 = !₂[1 / 2, Real.sqrt 3 / 2] :=
  regHalfVertex_eq_vec (by simp [Real.cos_pi_div_three]) (by simp [Real.sin_pi_div_three])

private lemma regHalfVertex_three_5 : regHalfVertex 3 5 = !₂[1 / 2, -(Real.sqrt 3 / 2)] :=
  regHalfVertex_eq_vec
    (by rw [show ((5 : ℕ) : ℝ) * Real.pi / ((3 : ℕ) : ℝ) = 2 * Real.pi - Real.pi / 3 by
      push_cast; ring, Real.cos_two_pi_sub, Real.cos_pi_div_three])
    (by rw [show ((5 : ℕ) : ℝ) * Real.pi / ((3 : ℕ) : ℝ) = 2 * Real.pi - Real.pi / 3 by
      push_cast; ring, Real.sin_two_pi_sub, Real.sin_pi_div_three])

/-- The Minkowski plane whose unit ball is the canonical regular `6`-gon
`(Polygon.regular (2 * 3) 0 2 0).hull ℝ` admits a regular proper `6`-coloring. -/
theorem exists_regularColoring_six_gon :
    ∃ c : (unitDistGraph
        (MinkowskiNormedSpace ((regular (2 * 3) 0 2 0).hull ℝ)
          (isCenteredSymmetricConvexBody_hull_regular (k := 3) (by decide) two_pos 0))).Coloring
        (Fin 6),
      IsRegularColoring
        (c : MinkowskiNormedSpace ((regular (2 * 3) 0 2 0).hull ℝ)
            (isCenteredSymmetricConvexBody_hull_regular (k := 3) (by decide) two_pos 0) →
          Fin 6) := by
  let A₁ := (1 - (0 : ℝ)) • regHalfVertex 3 1 + (0 : ℝ) • regHalfVertex 3 1
  let A₂ := regHalfVertex 3 0
  let A₃ := regHalfVertex 3 5
  let e₁ := A₁ - A₃
  let e₂ := A₂ + A₃
  let α := hexCoordS e₁ e₂ A₃
  let β := hexCoordT e₁ e₂ A₃
  have hA₁ : A₁ = !₂[1 / 2, Real.sqrt 3 / 2] := by simp [A₁, regHalfVertex_three_1]
  have hA₂ : A₂ = !₂[1, 0] := regHalfVertex_three_0
  have hA₃ : A₃ = !₂[1 / 2, -(Real.sqrt 3 / 2)] := regHalfVertex_three_5
  have he₁ : e₁ = !₂[0, Real.sqrt 3] := by
    ext i; rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl
    · simp [e₁, hA₁, hA₃]
    · simp [e₁, hA₁, hA₃]
  have he₂ : e₂ = !₂[3 / 2, -(Real.sqrt 3 / 2)] := by
    ext i; rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl
    · simp [e₂, hA₂, hA₃]; ring
    · simp [e₂, hA₂, hA₃]
  have hdet_eq : hexDet e₁ e₂ = -(3 * Real.sqrt 3 / 2) := by
    rw [hexDet_def, he₁, he₂]; norm_num; ring
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs_eq : A₃ 0 * e₂ 1 - A₃ 1 * e₂ 0 = Real.sqrt 3 / 2 := by
    rw [hA₃, he₂]; norm_num; ring
  have ht_eq : e₁ 0 * A₃ 1 - e₁ 1 * A₃ 0 = -(Real.sqrt 3 / 2) := by
    rw [hA₃, he₁]; norm_num; ring
  obtain ⟨hdet, hα₁, hα₂, hβ₁, hβ₂, hαβ⟩ :=
    hex_param_bounds_of_neg_det (e₁ := e₁) (e₂ := e₂) (A₃ := A₃)
      (by linarith [hdet_eq, hsqrt3_pos]) (by linarith [hs_eq, hsqrt3_pos])
      (by linarith [hs_eq, hdet_eq, hsqrt3_pos]) (by linarith [ht_eq, hsqrt3_pos])
      (by linarith [ht_eq, hdet_eq, hsqrt3_pos]) (by linarith [hs_eq, ht_eq, hdet_eq, hsqrt3_pos])
  have hv_mem : ∀ i : Fin 6,
      hexVertex e₁ e₂ α β i ∈ (1 / 2 : ℝ) • (regular (2 * 3) 0 2 0).hull ℝ := by
    have ha₃ : A₃ = α • e₁ + β • e₂ := (hexCoordS_smul_add_hexCoordT_smul hdet A₃).symm
    have hv_eq : hexVertex e₁ e₂ α β = ![A₁, A₂, A₃, -A₁, -A₂, -A₃] :=
      hexVertex_of_triple rfl rfl ha₃
    have hK := body_half_smul
      (isCenteredSymmetricConvexBody_hull_regular (k := 3) (by decide) two_pos 0)
    have hm1 : A₁ ∈ (1 / 2 : ℝ) • (regular (2 * 3) 0 2 0).hull ℝ := by
      simpa [A₁] using regHalfVertex_mem_half_hull (k := 3) (by decide) 1
    have hm2 : A₂ ∈ (1 / 2 : ℝ) • (regular (2 * 3) 0 2 0).hull ℝ :=
      regHalfVertex_mem_half_hull (k := 3) (by decide) 0
    have hm3 : A₃ ∈ (1 / 2 : ℝ) • (regular (2 * 3) 0 2 0).hull ℝ :=
      regHalfVertex_mem_half_hull (k := 3) (by decide) 5
    intro i; rw [hv_eq]; fin_cases i
    exacts [hm1, hm2, hm3, hK.neg_mem hm1, hK.neg_mem hm2, hK.neg_mem hm3]
  have hn1 : ‖(3 : ℝ) • e₁‖ ^ 2 = 27 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.smul_apply, smul_eq_mul, he₁, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [hsq3]
  have hn2 : ‖(2 : ℝ) • e₂‖ ^ 2 = 12 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.smul_apply, smul_eq_mul, he₂, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [hsq3]
  have hd_sub : (hexDet ((3 : ℝ) • e₁) ((2 : ℝ) • e₂)) ^ 2 = 243 := by
    rw [hexDet_smul_left, hexDet_smul_right, hdet_eq]
    nlinarith [hsq3]
  have hn11 : 16 < ‖(3 : ℝ) • e₁ + (2 : ℝ) • e₂‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he₁, he₂, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    nlinarith [hsq3]
  have hn1m1 : 16 < ‖(3 : ℝ) • e₁ - (2 : ℝ) • e₂‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, he₁, he₂, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    nlinarith [hsq3]
  exact exists_regularColoring_six_of_triple (k := 3) (by decide) (a := 1) (b := 1) (by decide)
    (by decide) (by decide) (t := 0) le_rfl zero_le_one hdet hα₁ hα₂ hβ₁ hβ₂ hαβ
    (by rw [hn1, hd_sub]; norm_num) (by rw [hn2, hd_sub]; norm_num)
    (disjoint_of_norm_sq_gt_sixteen (k := 3) (by decide) hdet hα₁ hα₂ hβ₁ hβ₂ hαβ hv_mem
      (by rw [hn1]; norm_num))
    (disjoint_of_norm_sq_gt_sixteen (k := 3) (by decide) hdet hα₁ hα₂ hβ₁ hβ₂ hαβ hv_mem hn11)
    (disjoint_of_norm_sq_gt_sixteen (k := 3) (by decide) hdet hα₁ hα₂ hβ₁ hβ₂ hαβ hv_mem hn1m1)

end SixGon

/-! ### Regular 8-gon (`k = 4`, Section 2) -/

section EightGon

private lemma regHalfVertex_four_0 : regHalfVertex 4 0 = !₂[1, 0] :=
  regHalfVertex_eq_vec (by simp) (by simp)

private lemma regHalfVertex_four_1 :
    regHalfVertex 4 1 = !₂[Real.sqrt 2 / 2, Real.sqrt 2 / 2] :=
  regHalfVertex_eq_vec (by simp [Real.cos_pi_div_four]) (by simp [Real.sin_pi_div_four])

private lemma regHalfVertex_four_2 : regHalfVertex 4 2 = !₂[0, 1] :=
  regHalfVertex_eq_vec
    (by rw [show ((2 : ℕ) : ℝ) * Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 2 by push_cast; ring,
      Real.cos_pi_div_two])
    (by rw [show ((2 : ℕ) : ℝ) * Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 2 by push_cast; ring,
      Real.sin_pi_div_two])

private lemma regHalfVertex_four_7 :
    regHalfVertex 4 7 = !₂[Real.sqrt 2 / 2, -(Real.sqrt 2 / 2)] :=
  regHalfVertex_eq_vec
    (by rw [show ((7 : ℕ) : ℝ) * Real.pi / ((4 : ℕ) : ℝ) = 2 * Real.pi - Real.pi / 4 by
      push_cast; ring, Real.cos_two_pi_sub, Real.cos_pi_div_four])
    (by rw [show ((7 : ℕ) : ℝ) * Real.pi / ((4 : ℕ) : ℝ) = 2 * Real.pi - Real.pi / 4 by
      push_cast; ring, Real.sin_two_pi_sub, Real.sin_pi_div_four])

private lemma eight_gon_norm11_gt_16 :
    16 < ((8 + Real.sqrt 2) / 4) ^ 2 + ((6 + 5 * Real.sqrt 2) / 4) ^ 2 := by
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2 : 1.414 < Real.sqrt 2 := sqrt2_bounds.1
  have hid : ((8 + Real.sqrt 2) / 4) ^ 2 + ((6 + 5 * Real.sqrt 2) / 4) ^ 2 =
      (38 + 19 * Real.sqrt 2) / 4 := by nlinarith [hsq2]
  linarith

private lemma eight_gon_norm1m1_gt_16 :
    16 < (-(8 + 7 * Real.sqrt 2) / 4) ^ 2 + ((6 + 13 * Real.sqrt 2) / 4) ^ 2 := by
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2 : 1.414 < Real.sqrt 2 := sqrt2_bounds.1
  have hid : (-(8 + 7 * Real.sqrt 2) / 4) ^ 2 + ((6 + 13 * Real.sqrt 2) / 4) ^ 2 =
      (134 + 67 * Real.sqrt 2) / 4 := by nlinarith [hsq2]
  linarith

/-- The Minkowski plane whose unit ball is the canonical regular `8`-gon
`(Polygon.regular (2 * 4) 0 2 0).hull ℝ` admits a regular proper `6`-coloring. -/
theorem exists_regularColoring_eight_gon :
    ∃ c : (unitDistGraph
        (MinkowskiNormedSpace ((regular (2 * 4) 0 2 0).hull ℝ)
          (isCenteredSymmetricConvexBody_hull_regular (k := 4) (by decide) two_pos 0))).Coloring
        (Fin 6),
      IsRegularColoring
        (c : MinkowskiNormedSpace ((regular (2 * 4) 0 2 0).hull ℝ)
            (isCenteredSymmetricConvexBody_hull_regular (k := 4) (by decide) two_pos 0) →
          Fin 6) := by
  let A₁ := (1 - (1 / 2 : ℝ)) • regHalfVertex 4 1 + (1 / 2 : ℝ) • regHalfVertex 4 2
  let A₂ := regHalfVertex 4 0
  let A₃ := regHalfVertex 4 7
  let e₁ := A₁ - A₃
  let e₂ := A₂ + A₃
  let α := hexCoordS e₁ e₂ A₃
  let β := hexCoordT e₁ e₂ A₃
  have hA₁ : A₁ = !₂[Real.sqrt 2 / 4, (2 + Real.sqrt 2) / 4] := by
    ext i; rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl
    · simp [A₁, regHalfVertex_four_1, regHalfVertex_four_2]; ring
    · simp [A₁, regHalfVertex_four_1, regHalfVertex_four_2]; ring
  have hA₂ : A₂ = !₂[1, 0] := regHalfVertex_four_0
  have hA₃ : A₃ = !₂[Real.sqrt 2 / 2, -(Real.sqrt 2 / 2)] := regHalfVertex_four_7
  have he₁ : e₁ = !₂[-(Real.sqrt 2 / 4), (2 + 3 * Real.sqrt 2) / 4] := by
    ext i; rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl
    · simp [e₁, hA₁, hA₃]; ring
    · simp [e₁, hA₁, hA₃]; ring
  have he₂ : e₂ = !₂[(2 + Real.sqrt 2) / 2, -(Real.sqrt 2 / 2)] := by
    ext i; rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl
    · simp [e₂, hA₂, hA₃]; ring
    · simp [e₂, hA₂, hA₃]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hdet_eq : hexDet e₁ e₂ = -(1 + Real.sqrt 2) := by
    rw [hexDet_def, he₁, he₂]; norm_num; nlinarith [hsq2]
  have hs_eq : A₃ 0 * e₂ 1 - A₃ 1 * e₂ 0 = Real.sqrt 2 / 2 := by
    rw [hA₃, he₂]; norm_num; nlinarith [hsq2]
  have ht_eq : e₁ 0 * A₃ 1 - e₁ 1 * A₃ 0 = -((2 + Real.sqrt 2) / 4) := by
    rw [hA₃, he₁]; norm_num; nlinarith [hsq2]
  obtain ⟨hdet, hα₁, hα₂, hβ₁, hβ₂, hαβ⟩ :=
    hex_param_bounds_of_neg_det (e₁ := e₁) (e₂ := e₂) (A₃ := A₃)
      (by linarith [hdet_eq, hsqrt2_pos]) (by linarith [hs_eq, hsqrt2_pos])
      (by linarith [hs_eq, hdet_eq, hsqrt2_pos]) (by linarith [ht_eq, hsqrt2_pos])
      (by linarith [ht_eq, hdet_eq, hsqrt2_pos]) (by linarith [hs_eq, ht_eq, hdet_eq, hsqrt2_pos])
  have hK := body_half_smul
    (isCenteredSymmetricConvexBody_hull_regular (k := 4) (by decide) two_pos 0)
  have hv_mem : ∀ i : Fin 6,
      hexVertex e₁ e₂ α β i ∈ (1 / 2 : ℝ) • (regular (2 * 4) 0 2 0).hull ℝ := by
    have ha₃ : A₃ = α • e₁ + β • e₂ := (hexCoordS_smul_add_hexCoordT_smul hdet A₃).symm
    have hv_eq : hexVertex e₁ e₂ α β = ![A₁, A₂, A₃, -A₁, -A₂, -A₃] :=
      hexVertex_of_triple rfl rfl ha₃
    have hm1 : A₁ ∈ (1 / 2 : ℝ) • (regular (2 * 4) 0 2 0).hull ℝ :=
      hK.convex (regHalfVertex_mem_half_hull (by decide) 1)
        (regHalfVertex_mem_half_hull (by decide) 2) (by norm_num) (by norm_num) (by ring)
    have hm2 : A₂ ∈ (1 / 2 : ℝ) • (regular (2 * 4) 0 2 0).hull ℝ :=
      regHalfVertex_mem_half_hull (by decide) 0
    have hm3 : A₃ ∈ (1 / 2 : ℝ) • (regular (2 * 4) 0 2 0).hull ℝ :=
      regHalfVertex_mem_half_hull (by decide) 7
    intro i; rw [hv_eq]; fin_cases i
    exacts [hm1, hm2, hm3, hK.neg_mem hm1, hK.neg_mem hm2, hK.neg_mem hm3]
  have hn1 : ‖(3 : ℝ) • e₁‖ ^ 2 = (216 + 108 * Real.sqrt 2) / 16 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.smul_apply, smul_eq_mul, he₁, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [hsq2]
  have hn2 : ‖(2 : ℝ) • e₂‖ ^ 2 = 8 + 4 * Real.sqrt 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.smul_apply, smul_eq_mul, he₂, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [hsq2]
  have hd_sub : (hexDet ((3 : ℝ) • e₁) ((2 : ℝ) • e₂)) ^ 2 = 108 + 72 * Real.sqrt 2 := by
    rw [hexDet_smul_left, hexDet_smul_right, hdet_eq]
    nlinarith [hsq2]
  obtain ⟨hs2_lo, hs2_hi⟩ := sqrt2_bounds
  have hlat1 : 16 * ‖(3 : ℝ) • e₁‖ ^ 2 < 4 * (hexDet ((3 : ℝ) • e₁) ((2 : ℝ) • e₂)) ^ 2 := by
    rw [hn1, hd_sub]; linarith [hs2_lo, hs2_hi]
  have hlat2 : 16 * ‖(2 : ℝ) • e₂‖ ^ 2 < 4 * (hexDet ((3 : ℝ) • e₁) ((2 : ℝ) • e₂)) ^ 2 := by
    rw [hn2, hd_sub]; linarith [hs2_lo, hs2_hi]
  have hn1_gt : 16 < ‖(3 : ℝ) • e₁‖ ^ 2 := by linarith [hn1, hs2_lo]
  have hn11 : 16 < ‖(3 : ℝ) • e₁ + (2 : ℝ) • e₂‖ ^ 2 := by
    have hsum : (3 : ℝ) • e₁ + (2 : ℝ) • e₂ =
        !₂[(8 + Real.sqrt 2) / 4, (6 + 5 * Real.sqrt 2) / 4] := by
      ext i; rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl
      · simp [he₁, he₂]; ring
      · simp [he₁, he₂]; ring
    rw [hsum, norm_sq_two_vec]
    exact eight_gon_norm11_gt_16
  have hn1m1 : 16 < ‖(3 : ℝ) • e₁ - (2 : ℝ) • e₂‖ ^ 2 := by
    have hsub : (3 : ℝ) • e₁ - (2 : ℝ) • e₂ =
        !₂[-(8 + 7 * Real.sqrt 2) / 4, (6 + 13 * Real.sqrt 2) / 4] := by
      ext i; rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl
      · simp [he₁, he₂]; ring
      · simp [he₁, he₂]; ring
    rw [hsub, norm_sq_two_vec]
    exact eight_gon_norm1m1_gt_16
  exact exists_regularColoring_six_of_triple (k := 4) (by decide) (a := 1) (b := 2) (by decide)
    (by decide) (by decide) (t := 1 / 2) (by norm_num) (by norm_num)
    hdet hα₁ hα₂ hβ₁ hβ₂ hαβ hlat1 hlat2
    (disjoint_of_norm_sq_gt_sixteen (k := 4) (by decide) hdet hα₁ hα₂ hβ₁ hβ₂ hαβ hv_mem hn1_gt)
    (disjoint_of_norm_sq_gt_sixteen (k := 4) (by decide) hdet hα₁ hα₂ hβ₁ hβ₂ hαβ hv_mem hn11)
    (disjoint_of_norm_sq_gt_sixteen (k := 4) (by decide) hdet hα₁ hα₂ hβ₁ hβ₂ hαβ hv_mem hn1m1)

end EightGon

end Papers.arxiv_2301_13695
