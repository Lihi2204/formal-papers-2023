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
# Regular 18-gon and Regular 20-gon Colorings

Regular proper `6`-colorings under standard Lean axioms for the Minkowski planes whose unit balls
are the canonical regular `18`-gon (`k = 9`) and regular `20`-gon (`k = 10`):

* **Regular `18`-gon (`k = 9`)**: `exists_regularColoring_eighteen_gon`, choosing
  `A₁ = regHalfVertex 9 2`, `A₂ = regHalfVertex 9 0`, and `A₃ = regHalfVertex 9 17`. The closed
  translates at `3 • e₁` touch along the excluded open edge `A₃ -- A₄` of `3 • e₁ + H`, so
  disjointness at `3 • e₁` is established via exact trigonometric open-edge separation
  (`disjoint_sum_of_le_lt_sep_A3A4` with normal `regHalfVertex 9 5`).
* **Regular `20`-gon (`k = 10`)**: `exists_regularColoring_twenty_gon`, choosing `A₁` as the
  midpoint of side `regHalfVertex 10 2 -- regHalfVertex 10 3`, `A₂ = regHalfVertex 10 0`, and
  `A₃ = regHalfVertex 10 19`, verified via certified Maclaurin trigonometric bounds and strict
  separating hyperplanes (`!₂[-1, 4]` for `3 • e₁` and `!₂[5, 3]` for `3 • e₁ + 2 • e₂`).

## Main declarations

* `exists_regularColoring_eighteen_gon`
* `exists_regularColoring_twenty_gon`

## Source correspondence

* `szines.tex`: Theorem 1 (`\label{theorem1}`, `k = 9, 10` cases)
  and Section 2 (`\label{coloring}`, lines 311--321, Figure 7, `arXiv:2301.13695v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_13695

open Metric Set Convex SimpleGraph Polygon
open scoped EuclideanGeometry RealInnerProductSpace Pointwise

/-! ### Local Euclidean Coordinate and Inner-Product Helpers -/

section LocalHelpers

private lemma norm_sq_two_vec (a b : ℝ) :
    ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp

private lemma norm_two_vec_le {a b N : ℝ} (hN : 0 ≤ N) (hsq : a ^ 2 + b ^ 2 ≤ N ^ 2) :
    ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ ≤ N :=
  (sq_le_sq₀ (norm_nonneg _) hN).mp (by rw [norm_sq_two_vec]; exact hsq)

private lemma inner_two_vec (a b c d : ℝ) :
    ⟪(!₂[a, b] : EuclideanSpace ℝ (Fin 2)), !₂[c, d]⟫ = a * c + b * d := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp
  ring

private lemma norm_regHalfVertex_le_one (k m : ℕ) : ‖regHalfVertex k m‖ ≤ 1 := by
  rw [regHalfVertex_def]
  exact norm_two_vec_le zero_le_one (by rw [Real.cos_sq_add_sin_sq, one_pow])

private lemma inner_regHalfVertex_eq (k a b : ℕ) :
    ⟪regHalfVertex k a, regHalfVertex k b⟫ =
      Real.cos (((a : ℝ) - (b : ℝ)) * Real.pi / (k : ℝ)) := by
  rw [regHalfVertex_def, regHalfVertex_def, inner_two_vec, ← Real.cos_sub]
  congr 1
  ring

private lemma midpoint_two_vec (a b c d : ℝ) :
    (1 - (1 / 2 : ℝ)) • (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) +
      (1 / 2 : ℝ) • (!₂[c, d] : EuclideanSpace ℝ (Fin 2)) =
    !₂[(a + c) / 2, (b + d) / 2] := by
  ext i; rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl <;> simp <;> ring

private lemma forall_fin6_vec {P : EuclideanSpace ℝ (Fin 2) → Prop}
    {A₁ A₂ A₃ : EuclideanSpace ℝ (Fin 2)}
    (h0 : P A₁) (h1 : P A₂) (h2 : P A₃) (h3 : P (-A₁)) (h4 : P (-A₂)) (h5 : P (-A₃)) :
    ∀ i : Fin 6, P (![A₁, A₂, A₃, -A₁, -A₂, -A₃] i) := by
  intro i; fin_cases i
  exacts [h0, h1, h2, h3, h4, h5]

private lemma forall_fin6_vec_23 {P : EuclideanSpace ℝ (Fin 2) → Prop}
    {A₁ A₂ A₃ : EuclideanSpace ℝ (Fin 2)}
    (h0 : ¬ P A₁) (h1 : ¬ P A₂) (h4 : ¬ P (-A₂)) (h5 : ¬ P (-A₃)) :
    ∀ i : Fin 6, P (![A₁, A₂, A₃, -A₁, -A₂, -A₃] i) → i = 2 ∨ i = 3 := by
  intro i hi; fin_cases i
  · exact absurd hi h0
  · exact absurd hi h1
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd hi h4
  · exact absurd hi h5

end LocalHelpers

/-! ### Regular 18-gon (`k = 9`) -/

section EighteenGon

private lemma cos_pi_div_nine_bounds :
    0.939692 ≤ Real.cos (Real.pi / 9) ∧ Real.cos (Real.pi / 9) ≤ 0.939693 :=
  cos_eq_mul_pi_bounds (c := 1 / 9) (by ring) (by norm_num) (by norm_num)
    (by norm_num [cosPoly10_eq]) (by norm_num [cosPoly8_def])

private lemma sin_pi_div_nine_bounds :
    0.342020 ≤ Real.sin (Real.pi / 9) ∧ Real.sin (Real.pi / 9) ≤ 0.342021 :=
  sin_eq_mul_pi_bounds (c := 1 / 9) (by ring) (by norm_num) (by norm_num)
    (by norm_num [sinPoly7_def]) (by norm_num [sinPoly9_def])

private lemma cos_two_pi_div_nine_bounds :
    0.766044 ≤ Real.cos (2 * Real.pi / 9) ∧ Real.cos (2 * Real.pi / 9) ≤ 0.766045 :=
  cos_eq_mul_pi_bounds (c := 2 / 9) (by ring) (by norm_num) (by norm_num)
    (by norm_num [cosPoly10_eq]) (by norm_num [cosPoly8_def])

private lemma sin_two_pi_div_nine_bounds :
    0.642787 ≤ Real.sin (2 * Real.pi / 9) ∧ Real.sin (2 * Real.pi / 9) ≤ 0.642788 :=
  sin_eq_mul_pi_bounds (c := 2 / 9) (by ring) (by norm_num) (by norm_num)
    (by norm_num [sinPoly7_def]) (by norm_num [sinPoly9_def])

private lemma regHalfVertex_nine_0 : regHalfVertex 9 0 = !₂[1, 0] :=
  regHalfVertex_eq_vec (by simp) (by simp)

private lemma regHalfVertex_nine_2 :
    regHalfVertex 9 2 = !₂[Real.cos (2 * Real.pi / 9), Real.sin (2 * Real.pi / 9)] :=
  regHalfVertex_eq_vec (by push_cast; rfl) (by push_cast; rfl)

private lemma regHalfVertex_nine_17 :
    regHalfVertex 9 17 = !₂[Real.cos (Real.pi / 9), -Real.sin (Real.pi / 9)] :=
  regHalfVertex_eq_vec
    (by rw [show ((17 : ℕ) : ℝ) * Real.pi / ((9 : ℕ) : ℝ) = 2 * Real.pi - Real.pi / 9 by
      push_cast; ring, Real.cos_two_pi_sub])
    (by rw [show ((17 : ℕ) : ℝ) * Real.pi / ((9 : ℕ) : ℝ) = 2 * Real.pi - Real.pi / 9 by
      push_cast; ring, Real.sin_two_pi_sub])

private lemma inner_nine_5_2 : ⟪regHalfVertex 9 5, regHalfVertex 9 2⟫ = 1 / 2 := by
  rw [inner_regHalfVertex_eq,
    show (((5 : ℕ) : ℝ) - ((2 : ℕ) : ℝ)) * Real.pi / ((9 : ℕ) : ℝ) = Real.pi / 3 by
      push_cast; ring,
    Real.cos_pi_div_three]

private lemma inner_nine_5_17 : ⟪regHalfVertex 9 5, regHalfVertex 9 17⟫ = -(1 / 2) := by
  rw [inner_regHalfVertex_eq,
    show (((5 : ℕ) : ℝ) - ((17 : ℕ) : ℝ)) * Real.pi / ((9 : ℕ) : ℝ) =
      -(Real.pi / 3 + Real.pi) by push_cast; ring,
    Real.cos_neg, Real.cos_add_pi, Real.cos_pi_div_three]

private lemma inner_nine_5_0_lt : ⟪regHalfVertex 9 5, regHalfVertex 9 0⟫ < 1 / 2 := by
  rw [inner_regHalfVertex_eq,
    show (((5 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) * Real.pi / ((9 : ℕ) : ℝ) = 5 * Real.pi / 9 by
      push_cast; ring,
    ← Real.cos_pi_div_three]
  exact Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])

private lemma neg_inner_nine_5_0_lt : -⟪regHalfVertex 9 5, regHalfVertex 9 0⟫ < 1 / 2 := by
  rw [inner_regHalfVertex_eq,
    show (((5 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) * Real.pi / ((9 : ℕ) : ℝ) =
      Real.pi - 4 * Real.pi / 9 by push_cast; ring,
    Real.cos_pi_sub, neg_neg, ← Real.cos_pi_div_three]
  exact Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])

private lemma eighteen_gon_arith {c₁ s₁ c₂ s₂ : ℝ}
    (hc₁ : 0.939692 ≤ c₁ ∧ c₁ ≤ 0.939693) (hs₁ : 0.342020 ≤ s₁ ∧ s₁ ≤ 0.342021)
    (hc₂ : 0.766044 ≤ c₂ ∧ c₂ ≤ 0.766045) (hs₂ : 0.642787 ≤ s₂ ∧ s₂ ≤ 0.642788) :
    let d := (c₂ - c₁) * (-s₁) - (s₂ + s₁) * (1 + c₁)
    let t := (c₂ - c₁) * (-s₁) - (s₂ + s₁) * c₁
    d < 0 ∧ 0 < s₁ ∧ 2 * s₁ < -d ∧ t < 0 ∧ d < 2 * t ∧ -d < 2 * (s₁ - t) ∧
      16 * (9 * ((c₂ - c₁) ^ 2 + (s₂ + s₁) ^ 2)) < 4 * (6 * d) ^ 2 ∧
      16 * (4 * ((1 + c₁) ^ 2 + (-s₁) ^ 2)) < 4 * (6 * d) ^ 2 ∧
      16 < (3 * (c₂ - c₁) + 2 * (1 + c₁)) ^ 2 + (3 * (s₂ + s₁) + 2 * (-s₁)) ^ 2 ∧
      16 < (3 * (c₂ - c₁) - 2 * (1 + c₁)) ^ 2 + (3 * (s₂ + s₁) - 2 * (-s₁)) ^ 2 := by
  intro d t
  have hd_hi : d ≤ -1.8508 := by dsimp [d]; nlinarith
  have hd_lo : -1.8509 ≤ d := by dsimp [d]; nlinarith
  have ht_hi : t ≤ -0.8660 := by dsimp [t]; nlinarith
  have ht_lo : -0.8661 ≤ t := by dsimp [t]; nlinarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- The Minkowski plane whose unit ball is the canonical regular `18`-gon
`(Polygon.regular (2 * 9) 0 2 0).hull ℝ` admits a regular proper `6`-coloring. -/
theorem exists_regularColoring_eighteen_gon :
    ∃ c : (unitDistGraph
        (MinkowskiNormedSpace ((regular (2 * 9) 0 2 0).hull ℝ)
          (isCenteredSymmetricConvexBody_hull_regular (k := 9) (by decide) two_pos 0))).Coloring
        (Fin 6),
      IsRegularColoring
        (c : MinkowskiNormedSpace ((regular (2 * 9) 0 2 0).hull ℝ)
            (isCenteredSymmetricConvexBody_hull_regular (k := 9) (by decide) two_pos 0) →
          Fin 6) := by
  let A₁ := (1 - (0 : ℝ)) • regHalfVertex 9 2 + (0 : ℝ) • regHalfVertex 9 2
  let A₂ := regHalfVertex 9 0
  let A₃ := regHalfVertex 9 17
  let e₁ := A₁ - A₃
  let e₂ := A₂ + A₃
  let α := hexCoordS e₁ e₂ A₃
  let β := hexCoordT e₁ e₂ A₃
  set c₁ := Real.cos (Real.pi / 9)
  set s₁ := Real.sin (Real.pi / 9)
  set c₂ := Real.cos (2 * Real.pi / 9)
  set s₂ := Real.sin (2 * Real.pi / 9)
  have hA₁_v : A₁ = regHalfVertex 9 2 := by simp [A₁]
  have hA₁ : A₁ = !₂[c₂, s₂] := hA₁_v.trans regHalfVertex_nine_2
  have hA₂ : A₂ = !₂[1, 0] := regHalfVertex_nine_0
  have hA₃ : A₃ = !₂[c₁, -s₁] := regHalfVertex_nine_17
  have he₁ : e₁ = !₂[c₂ - c₁, s₂ + s₁] := by
    ext i; rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl <;> simp [e₁, hA₁, hA₃]
  have he₂ : e₂ = !₂[1 + c₁, -s₁] := by
    ext i; rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl <;> simp [e₂, hA₂, hA₃]
  obtain ⟨hd_neg, hs_pos, hs_lt, ht_neg, ht_gt, hdiff, hlat1_raw, hlat2_raw, hn11_raw,
      hn1m1_raw⟩ :=
    eighteen_gon_arith cos_pi_div_nine_bounds sin_pi_div_nine_bounds
      cos_two_pi_div_nine_bounds sin_two_pi_div_nine_bounds
  have hdet_eq : hexDet e₁ e₂ = (c₂ - c₁) * (-s₁) - (s₂ + s₁) * (1 + c₁) := by
    rw [hexDet_def, he₁, he₂]; simp
  have hs_eq : A₃ 0 * e₂ 1 - A₃ 1 * e₂ 0 = s₁ := by
    rw [hA₃, he₂]; simp; ring
  have ht_eq : e₁ 0 * A₃ 1 - e₁ 1 * A₃ 0 = (c₂ - c₁) * (-s₁) - (s₂ + s₁) * c₁ := by
    rw [hA₃, he₁]; simp
  obtain ⟨hdet, hα₁, hα₂, hβ₁, hβ₂, hαβ⟩ :=
    hex_param_bounds_of_neg_det (e₁ := e₁) (e₂ := e₂) (A₃ := A₃)
      (by rw [hdet_eq]; exact hd_neg) (by rw [hs_eq]; exact hs_pos)
      (by rw [hs_eq, hdet_eq]; exact hs_lt) (by rw [ht_eq]; exact ht_neg)
      (by rw [ht_eq, hdet_eq]; exact ht_gt) (by rw [hs_eq, ht_eq, hdet_eq]; exact hdiff)
  have ha₃ : A₃ = α • e₁ + β • e₂ := (hexCoordS_smul_add_hexCoordT_smul hdet A₃).symm
  have hv_eq : hexVertex e₁ e₂ α β = ![A₁, A₂, A₃, -A₁, -A₂, -A₃] :=
    hexVertex_of_triple rfl rfl ha₃
  have hK := body_half_smul
    (isCenteredSymmetricConvexBody_hull_regular (k := 9) (by decide) two_pos 0)
  have hv_mem : ∀ i : Fin 6,
      hexVertex e₁ e₂ α β i ∈ (1 / 2 : ℝ) • (regular (2 * 9) 0 2 0).hull ℝ := by
    have hm1 : A₁ ∈ (1 / 2 : ℝ) • (regular (2 * 9) 0 2 0).hull ℝ := by
      rw [hA₁_v]; exact regHalfVertex_mem_half_hull (by decide) 2
    have hm2 : A₂ ∈ (1 / 2 : ℝ) • (regular (2 * 9) 0 2 0).hull ℝ :=
      regHalfVertex_mem_half_hull (by decide) 0
    have hm3 : A₃ ∈ (1 / 2 : ℝ) • (regular (2 * 9) 0 2 0).hull ℝ :=
      regHalfVertex_mem_half_hull (by decide) 17
    intro i; rw [hv_eq]; fin_cases i
    exacts [hm1, hm2, hm3, hK.neg_mem hm1, hK.neg_mem hm2, hK.neg_mem hm3]
  have hlat1 : 16 * ‖(3 : ℝ) • e₁‖ ^ 2 < 4 * (hexDet ((3 : ℝ) • e₁) ((2 : ℝ) • e₂)) ^ 2 := by
    have h1 : ‖(3 : ℝ) • e₁‖ ^ 2 = 9 * ((c₂ - c₁) ^ 2 + (s₂ + s₁) ^ 2) := by
      rw [show (3 : ℝ) • e₁ = !₂[3 * (c₂ - c₁), 3 * (s₂ + s₁)] by
        ext i; rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl <;> simp [he₁],
        norm_sq_two_vec]; ring
    have h2 : (hexDet ((3 : ℝ) • e₁) ((2 : ℝ) • e₂)) ^ 2 =
        (6 * ((c₂ - c₁) * (-s₁) - (s₂ + s₁) * (1 + c₁))) ^ 2 := by
      rw [hexDet_smul_left, hexDet_smul_right, hdet_eq]; ring
    rw [h1, h2]; exact hlat1_raw
  have hlat2 : 16 * ‖(2 : ℝ) • e₂‖ ^ 2 < 4 * (hexDet ((3 : ℝ) • e₁) ((2 : ℝ) • e₂)) ^ 2 := by
    have h1 : ‖(2 : ℝ) • e₂‖ ^ 2 = 4 * ((1 + c₁) ^ 2 + (-s₁) ^ 2) := by
      rw [show (2 : ℝ) • e₂ = !₂[2 * (1 + c₁), 2 * (-s₁)] by
        ext i; rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl <;> simp [he₂],
        norm_sq_two_vec]; ring
    have h2 : (hexDet ((3 : ℝ) • e₁) ((2 : ℝ) • e₂)) ^ 2 =
        (6 * ((c₂ - c₁) * (-s₁) - (s₂ + s₁) * (1 + c₁))) ^ 2 := by
      rw [hexDet_smul_left, hexDet_smul_right, hdet_eq]; ring
    rw [h1, h2]; exact hlat2_raw
  have hn11 : 16 < ‖(3 : ℝ) • e₁ + (2 : ℝ) • e₂‖ ^ 2 := by
    rw [show (3 : ℝ) • e₁ + (2 : ℝ) • e₂ =
      !₂[3 * (c₂ - c₁) + 2 * (1 + c₁), 3 * (s₂ + s₁) + 2 * (-s₁)] by
      ext i; rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl <;> simp [he₁, he₂],
      norm_sq_two_vec]
    exact hn11_raw
  have hn1m1 : 16 < ‖(3 : ℝ) • e₁ - (2 : ℝ) • e₂‖ ^ 2 := by
    rw [show (3 : ℝ) • e₁ - (2 : ℝ) • e₂ =
      !₂[3 * (c₂ - c₁) - 2 * (1 + c₁), 3 * (s₂ + s₁) - 2 * (-s₁)] by
      ext i; rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl <;> simp [he₁, he₂],
      norm_sq_two_vec]
    exact hn1m1_raw
  have h10 : Disjoint (hexTile e₁ e₂ α β + (1 / 2 : ℝ) • (regular (2 * 9) 0 2 0).hull ℝ)
      ((fun x ↦ x + (3 : ℝ) • e₁) ''
        (hexTile e₁ e₂ α β + (1 / 2 : ℝ) • (regular (2 * 9) 0 2 0).hull ℝ)) := by
    let u := regHalfVertex 9 5
    have hu_A₁ : ⟪u, A₁⟫ = 1 / 2 := by rw [hA₁_v]; exact inner_nine_5_2
    have hu_A₃ : ⟪u, A₃⟫ = -(1 / 2) := inner_nine_5_17
    have hu_A₂_lt : ⟪u, A₂⟫ < 1 / 2 := inner_nine_5_0_lt
    have hu_A₂_neg_lt : -⟪u, A₂⟫ < 1 / 2 := neg_inner_nine_5_0_lt
    have hu_3e₁ : ⟪u, (3 : ℝ) • e₁⟫ = 3 := by
      rw [real_inner_smul_right, inner_sub_right, hu_A₁, hu_A₃]; norm_num
    refine disjoint_sum_of_le_lt_sep_A3A4 (k := 9) (by decide) hdet hα₁ hα₂ hβ₁ hβ₂ hαβ
      (u := u) (M := 1 / 2) (N := 1) (M' := 5 / 2)
      (by
        rw [hv_eq]
        exact forall_fin6_vec (P := fun w ↦ ⟪u, w⟫ ≤ 1 / 2)
          hu_A₁.le hu_A₂_lt.le (by linarith [hu_A₃])
          (by rw [inner_neg_right]; linarith [hu_A₁])
          (by rw [inner_neg_right]; exact hu_A₂_neg_lt.le)
          (by rw [inner_neg_right]; linarith [hu_A₃]))
      (inner_le_of_mem_half_hull_norm (by decide) (norm_regHalfVertex_le_one 9 5))
      (by
        rw [hv_eq]
        exact forall_fin6_vec (P := fun w ↦ 5 / 2 ≤ ⟪u, (3 : ℝ) • e₁ + w⟫)
          (by rw [inner_add_right, hu_3e₁]; linarith [hu_A₁])
          (by rw [inner_add_right, hu_3e₁]; linarith [hu_A₂_neg_lt])
          (by rw [inner_add_right, hu_3e₁]; linarith [hu_A₃])
          (by rw [inner_add_right, hu_3e₁, inner_neg_right]; linarith [hu_A₁])
          (by rw [inner_add_right, hu_3e₁, inner_neg_right]; linarith [hu_A₂_lt])
          (by rw [inner_add_right, hu_3e₁, inner_neg_right]; linarith [hu_A₃]))
      (by
        rw [hv_eq]
        exact forall_fin6_vec_23 (P := fun w ↦ ⟪u, (3 : ℝ) • e₁ + w⟫ = 5 / 2)
          (by rw [inner_add_right, hu_3e₁]; linarith [hu_A₁])
          (by rw [inner_add_right, hu_3e₁]; linarith [hu_A₂_neg_lt])
          (by rw [inner_add_right, hu_3e₁, inner_neg_right]; linarith [hu_A₂_lt])
          (by rw [inner_add_right, hu_3e₁, inner_neg_right]; linarith [hu_A₃]))
      (by norm_num)
  exact exists_regularColoring_six_of_triple (k := 9) (by decide) (a := 2) (b := 2) (by decide)
    (by decide) (by decide) (t := 0) le_rfl zero_le_one hdet hα₁ hα₂ hβ₁ hβ₂ hαβ hlat1 hlat2
    h10
    (disjoint_of_norm_sq_gt_sixteen (k := 9) (by decide) hdet hα₁ hα₂ hβ₁ hβ₂ hαβ hv_mem hn11)
    (disjoint_of_norm_sq_gt_sixteen (k := 9) (by decide) hdet hα₁ hα₂ hβ₁ hβ₂ hαβ hv_mem hn1m1)

end EighteenGon

/-! ### Regular 20-gon (`k = 10`) -/

section TwentyGon

private lemma cos_pi_div_ten_bounds :
    0.951056 ≤ Real.cos (Real.pi / 10) ∧ Real.cos (Real.pi / 10) ≤ 0.951057 :=
  cos_eq_mul_pi_bounds (c := 1 / 10) (by ring) (by norm_num) (by norm_num)
    (by norm_num [cosPoly10_eq]) (by norm_num [cosPoly8_def])

private lemma sin_pi_div_ten_bounds :
    0.309016 ≤ Real.sin (Real.pi / 10) ∧ Real.sin (Real.pi / 10) ≤ 0.309018 :=
  sin_eq_mul_pi_bounds (c := 1 / 10) (by ring) (by norm_num) (by norm_num)
    (by norm_num [sinPoly7_def]) (by norm_num [sinPoly9_def])

private lemma cos_pi_div_five_bounds :
    0.809016 ≤ Real.cos (Real.pi / 5) ∧ Real.cos (Real.pi / 5) ≤ 0.809018 :=
  cos_eq_mul_pi_bounds (c := 1 / 5) (by ring) (by norm_num) (by norm_num)
    (by norm_num [cosPoly10_eq]) (by norm_num [cosPoly8_def])

private lemma sin_pi_div_five_bounds :
    0.587785 ≤ Real.sin (Real.pi / 5) ∧ Real.sin (Real.pi / 5) ≤ 0.587786 :=
  sin_eq_mul_pi_bounds (c := 1 / 5) (by ring) (by norm_num) (by norm_num)
    (by norm_num [sinPoly7_def]) (by norm_num [sinPoly9_def])

private lemma cos_three_pi_div_ten_bounds :
    0.587785 ≤ Real.cos (3 * Real.pi / 10) ∧ Real.cos (3 * Real.pi / 10) ≤ 0.587786 :=
  cos_eq_mul_pi_bounds (c := 3 / 10) (by ring) (by norm_num) (by norm_num)
    (by norm_num [cosPoly10_eq]) (by norm_num [cosPoly8_def])

private lemma sin_three_pi_div_ten_bounds :
    0.809015 ≤ Real.sin (3 * Real.pi / 10) ∧ Real.sin (3 * Real.pi / 10) ≤ 0.809018 :=
  sin_eq_mul_pi_bounds (c := 3 / 10) (by ring) (by norm_num) (by norm_num)
    (by norm_num [sinPoly7_def]) (by norm_num [sinPoly9_def])

private lemma regHalfVertex_ten_0 : regHalfVertex 10 0 = !₂[1, 0] :=
  regHalfVertex_eq_vec (by simp) (by simp)

private lemma regHalfVertex_ten_2 :
    regHalfVertex 10 2 = !₂[Real.cos (Real.pi / 5), Real.sin (Real.pi / 5)] :=
  regHalfVertex_eq_vec
    (by congr 1; push_cast; ring)
    (by congr 1; push_cast; ring)

private lemma regHalfVertex_ten_3 :
    regHalfVertex 10 3 = !₂[Real.cos (3 * Real.pi / 10), Real.sin (3 * Real.pi / 10)] :=
  regHalfVertex_eq_vec (by push_cast; rfl) (by push_cast; rfl)

private lemma regHalfVertex_ten_19 :
    regHalfVertex 10 19 = !₂[Real.cos (Real.pi / 10), -Real.sin (Real.pi / 10)] :=
  regHalfVertex_eq_vec
    (by rw [show ((19 : ℕ) : ℝ) * Real.pi / ((10 : ℕ) : ℝ) = 2 * Real.pi - Real.pi / 10 by
      push_cast; ring, Real.cos_two_pi_sub])
    (by rw [show ((19 : ℕ) : ℝ) * Real.pi / ((10 : ℕ) : ℝ) = 2 * Real.pi - Real.pi / 10 by
      push_cast; ring, Real.sin_two_pi_sub])

private lemma twenty_gon_arith {c₁ s₁ c₂ s₂ c₃ s₃ : ℝ}
    (hc₁ : 0.951056 ≤ c₁ ∧ c₁ ≤ 0.951057) (hs₁ : 0.309016 ≤ s₁ ∧ s₁ ≤ 0.309018)
    (hc₂ : 0.809016 ≤ c₂ ∧ c₂ ≤ 0.809018) (hs₂ : 0.587785 ≤ s₂ ∧ s₂ ≤ 0.587786)
    (hc₃ : 0.587785 ≤ c₃ ∧ c₃ ≤ 0.587786) (hs₃ : 0.809015 ≤ s₃ ∧ s₃ ≤ 0.809018) :
    let ax := (c₂ + c₃) / 2
    let ay := (s₂ + s₃) / 2
    let d := (ax - c₁) * (-s₁) - (ay + s₁) * (1 + c₁)
    let t := (ax - c₁) * (-s₁) - (ay + s₁) * c₁
    d < 0 ∧ 0 < s₁ ∧ 2 * s₁ < -d ∧ t < 0 ∧ d < 2 * t ∧ -d < 2 * (s₁ - t) ∧
      16 * (9 * ((ax - c₁) ^ 2 + (ay + s₁) ^ 2)) < 4 * (6 * d) ^ 2 ∧
      16 * (4 * ((1 + c₁) ^ 2 + (-s₁) ^ 2)) < 4 * (6 * d) ^ 2 ∧
      16 < (3 * (ax - c₁) - 2 * (1 + c₁)) ^ 2 + (3 * (ay + s₁) - 2 * (-s₁)) ^ 2 := by
  intro ax ay d t
  have hax : 0.698400 ≤ ax ∧ ax ≤ 0.698402 := by dsimp [ax]; constructor <;> linarith
  have hay : 0.698400 ≤ ay ∧ ay ≤ 0.698402 := by dsimp [ay]; constructor <;> linarith
  have hd_hi : d ≤ -1.8874 := by dsimp [d]; nlinarith
  have hd_lo : -1.8875 ≤ d := by dsimp [d]; nlinarith
  have ht_hi : t ≤ -0.8800 := by dsimp [t]; nlinarith
  have ht_lo : -0.8801 ≤ t := by dsimp [t]; nlinarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by nlinarith, by nlinarith, by nlinarith⟩

/-- The Minkowski plane whose unit ball is the canonical regular `20`-gon
`(Polygon.regular (2 * 10) 0 2 0).hull ℝ` admits a regular proper `6`-coloring. -/
theorem exists_regularColoring_twenty_gon :
    ∃ c : (unitDistGraph
        (MinkowskiNormedSpace ((regular (2 * 10) 0 2 0).hull ℝ)
          (isCenteredSymmetricConvexBody_hull_regular (k := 10) (by decide) two_pos 0))).Coloring
        (Fin 6),
      IsRegularColoring
        (c : MinkowskiNormedSpace ((regular (2 * 10) 0 2 0).hull ℝ)
            (isCenteredSymmetricConvexBody_hull_regular (k := 10) (by decide) two_pos 0) →
          Fin 6) := by
  let A₁ := (1 - (1 / 2 : ℝ)) • regHalfVertex 10 2 + (1 / 2 : ℝ) • regHalfVertex 10 3
  let A₂ := regHalfVertex 10 0
  let A₃ := regHalfVertex 10 19
  let e₁ := A₁ - A₃
  let e₂ := A₂ + A₃
  let α := hexCoordS e₁ e₂ A₃
  let β := hexCoordT e₁ e₂ A₃
  set c₁ := Real.cos (Real.pi / 10)
  set s₁ := Real.sin (Real.pi / 10)
  set c₂ := Real.cos (Real.pi / 5)
  set s₂ := Real.sin (Real.pi / 5)
  set c₃ := Real.cos (3 * Real.pi / 10)
  set s₃ := Real.sin (3 * Real.pi / 10)
  let ax := (c₂ + c₃) / 2
  let ay := (s₂ + s₃) / 2
  have hc₁ := cos_pi_div_ten_bounds
  have hs₁ := sin_pi_div_ten_bounds
  have hc₂ := cos_pi_div_five_bounds
  have hs₂ := sin_pi_div_five_bounds
  have hc₃ := cos_three_pi_div_ten_bounds
  have hs₃ := sin_three_pi_div_ten_bounds
  have hax : 0.698400 ≤ ax ∧ ax ≤ 0.698402 := by dsimp [ax]; constructor <;> linarith
  have hay : 0.698400 ≤ ay ∧ ay ≤ 0.698402 := by dsimp [ay]; constructor <;> linarith
  have hA₁ : A₁ = !₂[ax, ay] := by
    dsimp [A₁, ax, ay]
    rw [regHalfVertex_ten_2, regHalfVertex_ten_3, midpoint_two_vec]
  have hA₂ : A₂ = !₂[1, 0] := regHalfVertex_ten_0
  have hA₃ : A₃ = !₂[c₁, -s₁] := regHalfVertex_ten_19
  have he₁ : e₁ = !₂[ax - c₁, ay + s₁] := by
    ext i; rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl <;> simp [e₁, hA₁, hA₃]
  have he₂ : e₂ = !₂[1 + c₁, -s₁] := by
    ext i; rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl <;> simp [e₂, hA₂, hA₃]
  obtain ⟨hd_neg, hs_pos, hs_lt, ht_neg, ht_gt, hdiff, hlat1_raw, hlat2_raw, hn1m1_raw⟩ :=
    twenty_gon_arith hc₁ hs₁ hc₂ hs₂ hc₃ hs₃
  have hdet_eq : hexDet e₁ e₂ = (ax - c₁) * (-s₁) - (ay + s₁) * (1 + c₁) := by
    rw [hexDet_def, he₁, he₂]; simp
  have hs_eq : A₃ 0 * e₂ 1 - A₃ 1 * e₂ 0 = s₁ := by
    rw [hA₃, he₂]; simp; ring
  have ht_eq : e₁ 0 * A₃ 1 - e₁ 1 * A₃ 0 = (ax - c₁) * (-s₁) - (ay + s₁) * c₁ := by
    rw [hA₃, he₁]; simp
  obtain ⟨hdet, hα₁, hα₂, hβ₁, hβ₂, hαβ⟩ :=
    hex_param_bounds_of_neg_det (e₁ := e₁) (e₂ := e₂) (A₃ := A₃)
      (by rw [hdet_eq]; exact hd_neg) (by rw [hs_eq]; exact hs_pos)
      (by rw [hs_eq, hdet_eq]; exact hs_lt) (by rw [ht_eq]; exact ht_neg)
      (by rw [ht_eq, hdet_eq]; exact ht_gt) (by rw [hs_eq, ht_eq, hdet_eq]; exact hdiff)
  have ha₃ : A₃ = α • e₁ + β • e₂ := (hexCoordS_smul_add_hexCoordT_smul hdet A₃).symm
  have hv_eq : hexVertex e₁ e₂ α β = ![A₁, A₂, A₃, -A₁, -A₂, -A₃] :=
    hexVertex_of_triple rfl rfl ha₃
  have hK := body_half_smul
    (isCenteredSymmetricConvexBody_hull_regular (k := 10) (by decide) two_pos 0)
  have hv_mem : ∀ i : Fin 6,
      hexVertex e₁ e₂ α β i ∈ (1 / 2 : ℝ) • (regular (2 * 10) 0 2 0).hull ℝ := by
    have hm1 : A₁ ∈ (1 / 2 : ℝ) • (regular (2 * 10) 0 2 0).hull ℝ :=
      hK.convex (regHalfVertex_mem_half_hull (by decide) 2)
        (regHalfVertex_mem_half_hull (by decide) 3) (by norm_num) (by norm_num) (by ring)
    have hm2 : A₂ ∈ (1 / 2 : ℝ) • (regular (2 * 10) 0 2 0).hull ℝ :=
      regHalfVertex_mem_half_hull (by decide) 0
    have hm3 : A₃ ∈ (1 / 2 : ℝ) • (regular (2 * 10) 0 2 0).hull ℝ :=
      regHalfVertex_mem_half_hull (by decide) 19
    intro i; rw [hv_eq]; fin_cases i
    exacts [hm1, hm2, hm3, hK.neg_mem hm1, hK.neg_mem hm2, hK.neg_mem hm3]
  have hlat1 : 16 * ‖(3 : ℝ) • e₁‖ ^ 2 < 4 * (hexDet ((3 : ℝ) • e₁) ((2 : ℝ) • e₂)) ^ 2 := by
    have h1 : ‖(3 : ℝ) • e₁‖ ^ 2 = 9 * ((ax - c₁) ^ 2 + (ay + s₁) ^ 2) := by
      rw [show (3 : ℝ) • e₁ = !₂[3 * (ax - c₁), 3 * (ay + s₁)] by
        ext i; rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl <;> simp [he₁],
        norm_sq_two_vec]; ring
    have h2 : (hexDet ((3 : ℝ) • e₁) ((2 : ℝ) • e₂)) ^ 2 =
        (6 * ((ax - c₁) * (-s₁) - (ay + s₁) * (1 + c₁))) ^ 2 := by
      rw [hexDet_smul_left, hexDet_smul_right, hdet_eq]; ring
    rw [h1, h2]; exact hlat1_raw
  have hlat2 : 16 * ‖(2 : ℝ) • e₂‖ ^ 2 < 4 * (hexDet ((3 : ℝ) • e₁) ((2 : ℝ) • e₂)) ^ 2 := by
    have h1 : ‖(2 : ℝ) • e₂‖ ^ 2 = 4 * ((1 + c₁) ^ 2 + (-s₁) ^ 2) := by
      rw [show (2 : ℝ) • e₂ = !₂[2 * (1 + c₁), 2 * (-s₁)] by
        ext i; rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl <;> simp [he₂],
        norm_sq_two_vec]; ring
    have h2 : (hexDet ((3 : ℝ) • e₁) ((2 : ℝ) • e₂)) ^ 2 =
        (6 * ((ax - c₁) * (-s₁) - (ay + s₁) * (1 + c₁))) ^ 2 := by
      rw [hexDet_smul_left, hexDet_smul_right, hdet_eq]; ring
    rw [h1, h2]; exact hlat2_raw
  have hn1m1 : 16 < ‖(3 : ℝ) • e₁ - (2 : ℝ) • e₂‖ ^ 2 := by
    rw [show (3 : ℝ) • e₁ - (2 : ℝ) • e₂ =
      !₂[3 * (ax - c₁) - 2 * (1 + c₁), 3 * (ay + s₁) - 2 * (-s₁)] by
      ext i; rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl <;> simp [he₁, he₂],
      norm_sq_two_vec]
    exact hn1m1_raw
  have h10 : Disjoint (hexTile e₁ e₂ α β + (1 / 2 : ℝ) • (regular (2 * 10) 0 2 0).hull ℝ)
      ((fun x ↦ x + (3 : ℝ) • e₁) ''
        (hexTile e₁ e₂ α β + (1 / 2 : ℝ) • (regular (2 * 10) 0 2 0).hull ℝ)) := by
    let u : EuclideanSpace ℝ (Fin 2) := !₂[-1, 4]
    have hu_A₁ : ⟪u, A₁⟫ = -ax + 4 * ay := by rw [hA₁, inner_two_vec]; ring
    have hu_A₂ : ⟪u, A₂⟫ = -1 := by rw [hA₂, inner_two_vec]; ring
    have hu_A₃ : ⟪u, A₃⟫ = -c₁ - 4 * s₁ := by rw [hA₃, inner_two_vec]; ring
    have hu_3e₁ : ⟪u, (3 : ℝ) • e₁⟫ = 3 * (-(ax - c₁) + 4 * (ay + s₁)) := by
      rw [real_inner_smul_right, he₁, inner_two_vec]; ring
    refine disjoint_sum_of_strict_sep_of_half_hull (k := 10) (by decide) hdet hα₁ hα₂ hβ₁ hβ₂ hαβ
      (u := u) (M := 22 / 10) (N := 4124 / 1000) (M' := 10448 / 1000)
      (by
        rw [hv_eq]
        exact forall_fin6_vec (P := fun w ↦ ⟪u, w⟫ < 22 / 10)
          (by linarith [hu_A₁]) (by linarith [hu_A₂]) (by linarith [hu_A₃])
          (by rw [inner_neg_right]; linarith [hu_A₁])
          (by rw [inner_neg_right]; linarith [hu_A₂])
          (by rw [inner_neg_right]; linarith [hu_A₃]))
      (inner_le_of_mem_half_hull_norm (by decide)
        (norm_two_vec_le (by norm_num) (by norm_num)))
      (by
        rw [hv_eq]
        exact forall_fin6_vec (P := fun w ↦ 10448 / 1000 < ⟪u, (3 : ℝ) • e₁ + w⟫)
          (by rw [inner_add_right, hu_3e₁]; linarith [hu_A₁])
          (by rw [inner_add_right, hu_3e₁]; linarith [hu_A₂])
          (by rw [inner_add_right, hu_3e₁]; linarith [hu_A₃])
          (by rw [inner_add_right, hu_3e₁, inner_neg_right]; linarith [hu_A₁])
          (by rw [inner_add_right, hu_3e₁, inner_neg_right]; linarith [hu_A₂])
          (by rw [inner_add_right, hu_3e₁, inner_neg_right]; linarith [hu_A₃]))
      (by norm_num)
  have h11 : Disjoint (hexTile e₁ e₂ α β + (1 / 2 : ℝ) • (regular (2 * 10) 0 2 0).hull ℝ)
      ((fun x ↦ x + ((3 : ℝ) • e₁ + (2 : ℝ) • e₂)) ''
        (hexTile e₁ e₂ α β + (1 / 2 : ℝ) • (regular (2 * 10) 0 2 0).hull ℝ)) := by
    let u : EuclideanSpace ℝ (Fin 2) := !₂[5, 3]
    have hu_A₁ : ⟪u, A₁⟫ = 5 * ax + 3 * ay := by rw [hA₁, inner_two_vec]
    have hu_A₂ : ⟪u, A₂⟫ = 5 := by rw [hA₂, inner_two_vec]; ring
    have hu_A₃ : ⟪u, A₃⟫ = 5 * c₁ - 3 * s₁ := by rw [hA₃, inner_two_vec]; ring
    have hu_v11 : ⟪u, (3 : ℝ) • e₁ + (2 : ℝ) • e₂⟫ =
        15 * (ax - c₁) + 9 * (ay + s₁) + 10 * (1 + c₁) - 6 * s₁ := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, he₁, he₂,
        inner_two_vec, inner_two_vec]; ring
    refine disjoint_sum_of_strict_sep_of_half_hull (k := 10) (by decide) hdet hα₁ hα₂ hβ₁ hβ₂ hαβ
      (u := u) (M := 56 / 10) (N := 5831 / 1000) (M' := 17262 / 1000)
      (by
        rw [hv_eq]
        exact forall_fin6_vec (P := fun w ↦ ⟪u, w⟫ < 56 / 10)
          (by linarith [hu_A₁]) (by linarith [hu_A₂]) (by linarith [hu_A₃])
          (by rw [inner_neg_right]; linarith [hu_A₁])
          (by rw [inner_neg_right]; linarith [hu_A₂])
          (by rw [inner_neg_right]; linarith [hu_A₃]))
      (inner_le_of_mem_half_hull_norm (by decide)
        (norm_two_vec_le (by norm_num) (by norm_num)))
      (by
        rw [hv_eq]
        exact forall_fin6_vec
          (P := fun w ↦ 17262 / 1000 < ⟪u, ((3 : ℝ) • e₁ + (2 : ℝ) • e₂) + w⟫)
          (by rw [inner_add_right, hu_v11]; linarith [hu_A₁])
          (by rw [inner_add_right, hu_v11]; linarith [hu_A₂])
          (by rw [inner_add_right, hu_v11]; linarith [hu_A₃])
          (by rw [inner_add_right, hu_v11, inner_neg_right]; linarith [hu_A₁])
          (by rw [inner_add_right, hu_v11, inner_neg_right]; linarith [hu_A₂])
          (by rw [inner_add_right, hu_v11, inner_neg_right]; linarith [hu_A₃]))
      (by norm_num)
  exact exists_regularColoring_six_of_triple (k := 10) (by decide) (a := 2) (b := 3) (by decide)
    (by decide) (by decide) (t := 1 / 2) (by norm_num) (by norm_num) hdet hα₁ hα₂ hβ₁ hβ₂ hαβ
    hlat1 hlat2 h10 h11
    (disjoint_of_norm_sq_gt_sixteen (k := 10) (by decide) hdet hα₁ hα₂ hβ₁ hβ₂ hαβ hv_mem hn1m1)

end TwentyGon

end Papers.arxiv_2301_13695
