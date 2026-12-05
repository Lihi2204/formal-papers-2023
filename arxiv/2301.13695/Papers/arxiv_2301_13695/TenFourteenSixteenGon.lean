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
# Regular 10-gon, Regular 14-gon, and Regular 16-gon Colorings

Certified regular proper `6`-colorings for the Minkowski planes whose unit balls are the canonical
regular `10`-gon (`k = 5`), regular `14`-gon (`k = 7`), and regular `16`-gon (`k = 8`), using the
inscribed centrally symmetric hexagon triple `(A₁, A₂, A₃)` with `A₁ = regHalfVertex k 2`,
`A₂ = regHalfVertex k 0`, and `A₃ = regHalfVertex k (2 * k - 1)`:

* **Regular `10`-gon (`k = 5`)**: `exists_regularColoring_ten_gon`, where `A₁ = regHalfVertex 5 2`
  halves the upper boundary arc of `(1 / 2 : ℝ) • C` and all three remaining sublattice translates
  `3 • e₁`, `3 • e₁ + 2 • e₂`, and `3 • e₁ - 2 • e₂` have squared Euclidean norm strictly greater
  than `16`.
* **Regular `14`-gon (`k = 7`)**: `exists_regularColoring_fourteen_gon`, combining Euclidean ball
  separation on `3 • e₁ ± 2 • e₂` with strict hyperplane separation along `u = !₂[0, 1]` on
  `3 • e₁`.
* **Regular `16`-gon (`k = 8`)**: `exists_regularColoring_sixteen_gon`, combining Euclidean ball
  separation on `3 • e₁ ± 2 • e₂` with strict hyperplane separation along `u = !₂[-1, 5]` on
  `3 • e₁`.

## Main declarations

* `exists_regularColoring_ten_gon`
* `exists_regularColoring_fourteen_gon`
* `exists_regularColoring_sixteen_gon`

## Source correspondence

* `szines.tex`: Theorem 1 (`\label{theorem1}`, `k = 5, 7, 8` cases)
  and Section 2 (`\label{coloring}`, lines 298--324, centrally symmetric hexagons inscribed in
  `C / 2` for the regular `10`-, `14`-, and `16`-gons, `arXiv:2301.13695v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_13695

open Metric Set Convex SimpleGraph Polygon
open scoped EuclideanGeometry RealInnerProductSpace Pointwise

/-! ### Shared Vertex-`2` Coordinates, Sublattice Bounds, and Hyperplane Separation -/

section SharedVertexTwoHelpers

private lemma norm_sq_two_vec (a b : ℝ) :
    ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp

private lemma inner_two_vec (a b c d : ℝ) :
    ⟪(!₂[a, b] : EuclideanSpace ℝ (Fin 2)), !₂[c, d]⟫ = a * c + b * d := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp
  ring

private lemma norm_sq_two_vec_gt_sixteen {x y a b : ℝ}
    (ha0 : 0 ≤ a) (ha : a ≤ x ∨ x ≤ -a) (hb0 : 0 ≤ b) (hb : b ≤ y)
    (hab : 16 < a ^ 2 + b ^ 2) :
    16 < ‖(!₂[x, y] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 := by
  rw [norm_sq_two_vec]
  have hxa : a ^ 2 ≤ x ^ 2 := by
    rcases ha with h | h <;> nlinarith
  have hyb : b ^ 2 ≤ y ^ 2 := by nlinarith
  linarith

private lemma disjoint_of_abs_inner_lt_of_norm_sq_le {k : ℕ} (hk : 2 ≤ k)
    {A₁ A₂ A₃ e₁ e₂ : EuclideanSpace ℝ (Fin 2)} {α β : ℝ}
    (he₁ : e₁ = A₁ - A₃) (he₂ : e₂ = A₂ + A₃)
    (hα : α = hexCoordS e₁ e₂ A₃) (hβ : β = hexCoordT e₁ e₂ A₃)
    (hdet : hexDet e₁ e₂ ≠ 0) (hα₁ : -1 / 2 < α) (hα₂ : α < 0) (hβ₁ : 0 < β)
    (hβ₂ : β < 1 / 2) (hαβ : 1 / 2 < β - α)
    {u v : EuclideanSpace ℝ (Fin 2)} {M N : ℝ}
    (hA₁_lo : -M < ⟪u, A₁⟫) (hA₁_hi : ⟪u, A₁⟫ < M)
    (hA₂_lo : -M < ⟪u, A₂⟫) (hA₂_hi : ⟪u, A₂⟫ < M)
    (hA₃_lo : -M < ⟪u, A₃⟫) (hA₃_hi : ⟪u, A₃⟫ < M)
    (hN0 : 0 ≤ N) (hu_norm : ‖u‖ ^ 2 ≤ N ^ 2) (hsep : 2 * M + 2 * N ≤ ⟪u, v⟫) :
    Disjoint (hexTile e₁ e₂ α β + (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ)
      ((fun x ↦ x + v) ''
        (hexTile e₁ e₂ α β + (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ)) := by
  have ha₃ : A₃ = α • e₁ + β • e₂ := by
    rw [hα, hβ]
    exact (hexCoordS_smul_add_hexCoordT_smul hdet A₃).symm
  have hv_eq : hexVertex e₁ e₂ α β = ![A₁, A₂, A₃, -A₁, -A₂, -A₃] :=
    hexVertex_of_triple he₁ he₂ ha₃
  have hu_le : ‖u‖ ≤ N := by nlinarith [norm_nonneg u]
  refine disjoint_sum_of_strict_sep_of_half_hull hk hdet hα₁ hα₂ hβ₁ hβ₂ hαβ
    (M := M) (N := N) (M' := M + 2 * N) ?_ (inner_le_of_mem_half_hull_norm hk hu_le) ?_ le_rfl
  · intro i
    rw [hv_eq]
    rcases i with ⟨_ | _ | _ | _ | _ | _ | _, hi⟩
    · exact hA₁_hi
    · exact hA₂_hi
    · exact hA₃_hi
    · change ⟪u, -A₁⟫ < M; rw [inner_neg_right]; linarith only [hA₁_lo]
    · change ⟪u, -A₂⟫ < M; rw [inner_neg_right]; linarith only [hA₂_lo]
    · change ⟪u, -A₃⟫ < M; rw [inner_neg_right]; linarith only [hA₃_lo]
    · omega
  · intro i
    rw [hv_eq]
    rcases i with ⟨_ | _ | _ | _ | _ | _ | _, hi⟩
    · change M + 2 * N < ⟪u, v + A₁⟫; rw [inner_add_right]; linarith only [hA₁_lo, hsep]
    · change M + 2 * N < ⟪u, v + A₂⟫; rw [inner_add_right]; linarith only [hA₂_lo, hsep]
    · change M + 2 * N < ⟪u, v + A₃⟫; rw [inner_add_right]; linarith only [hA₃_lo, hsep]
    · change M + 2 * N < ⟪u, v + -A₁⟫
      rw [inner_add_right, inner_neg_right]; linarith only [hA₁_hi, hsep]
    · change M + 2 * N < ⟪u, v + -A₂⟫
      rw [inner_add_right, inner_neg_right]; linarith only [hA₂_hi, hsep]
    · change M + 2 * N < ⟪u, v + -A₃⟫
      rw [inner_add_right, inner_neg_right]; linarith only [hA₃_hi, hsep]
    · omega

private lemma regHalfVertex_zero_vec (k : ℕ) : regHalfVertex k 0 = !₂[1, 0] :=
  regHalfVertex_eq_vec (by simp) (by simp)

private lemma regHalfVertex_two_vec (k : ℕ) :
    regHalfVertex k 2 = !₂[Real.cos (2 * Real.pi / k), Real.sin (2 * Real.pi / k)] :=
  regHalfVertex_eq_vec (by push_cast; rfl) (by push_cast; rfl)

private lemma regHalfVertex_last_vec {k : ℕ} (hk : 1 ≤ k) :
    regHalfVertex k (2 * k - 1) = !₂[Real.cos (Real.pi / k), -Real.sin (Real.pi / k)] := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_two, Nat.cast_one]
  have harg : ((2 * k - 1 : ℕ) : ℝ) * Real.pi / (k : ℝ) = 2 * Real.pi - Real.pi / (k : ℝ) := by
    rw [hm]; field_simp [hk0]
  exact regHalfVertex_eq_vec
    (by rw [harg, Real.cos_two_pi_sub])
    (by rw [harg, Real.sin_two_pi_sub])

private lemma vec_three_smul (a b : ℝ) :
    (3 : ℝ) • (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) = !₂[3 * a, 3 * b] := by
  ext i; rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl <;> simp

private lemma vec_three_add_two (c₁ s₁ c₂ s₂ : ℝ) :
    (3 : ℝ) • (!₂[c₂ - c₁, s₂ + s₁] : EuclideanSpace ℝ (Fin 2)) +
      (2 : ℝ) • (!₂[1 + c₁, -s₁] : EuclideanSpace ℝ (Fin 2)) =
      !₂[2 + 3 * c₂ - c₁, 3 * s₂ + s₁] := by
  ext i; rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl <;> simp <;> ring

private lemma vec_three_sub_two (c₁ s₁ c₂ s₂ : ℝ) :
    (3 : ℝ) • (!₂[c₂ - c₁, s₂ + s₁] : EuclideanSpace ℝ (Fin 2)) -
      (2 : ℝ) • (!₂[1 + c₁, -s₁] : EuclideanSpace ℝ (Fin 2)) =
      !₂[3 * c₂ - 5 * c₁ - 2, 3 * s₂ + 5 * s₁] := by
  ext i; rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl <;> simp <;> ring

private lemma vertex_two_params_and_lattice {k : ℕ} (hk : 4 ≤ k)
    (hc₁_pos : 0 < Real.cos (Real.pi / k)) (hc₁_lt : Real.cos (Real.pi / k) < 1)
    (hs₁_pos : 0 < Real.sin (Real.pi / k))
    (hc₂_pos : 0 < Real.cos (2 * Real.pi / k)) (hc₂_lt : Real.cos (2 * Real.pi / k) < 1)
    (hs₁_lt_s₂ : Real.sin (Real.pi / k) < Real.sin (2 * Real.pi / k))
    (hdiff_sum : Real.sin (2 * Real.pi / k) <
      Real.sin (Real.pi / k) + Real.cos (2 * Real.pi / k) * Real.sin (Real.pi / k) +
        Real.sin (2 * Real.pi / k) * Real.cos (Real.pi / k))
    (hdet_gt_two : 2 < Real.sin (Real.pi / k) + Real.sin (2 * Real.pi / k) +
      Real.cos (2 * Real.pi / k) * Real.sin (Real.pi / k) +
        Real.sin (2 * Real.pi / k) * Real.cos (Real.pi / k)) :
    let A₁ := (1 - (0 : ℝ)) • regHalfVertex k 2 + (0 : ℝ) • regHalfVertex k 2
    let A₂ := regHalfVertex k 0
    let A₃ := regHalfVertex k (2 * k - 1)
    let e₁ := A₁ - A₃
    let e₂ := A₂ + A₃
    let α := hexCoordS e₁ e₂ A₃
    let β := hexCoordT e₁ e₂ A₃
    e₁ = !₂[Real.cos (2 * Real.pi / k) - Real.cos (Real.pi / k),
        Real.sin (2 * Real.pi / k) + Real.sin (Real.pi / k)] ∧
      e₂ = !₂[1 + Real.cos (Real.pi / k), -Real.sin (Real.pi / k)] ∧
      hexDet e₁ e₂ ≠ 0 ∧ -1 / 2 < α ∧ α < 0 ∧ 0 < β ∧ β < 1 / 2 ∧ 1 / 2 < β - α ∧
      16 * ‖(3 : ℝ) • e₁‖ ^ 2 < 4 * (hexDet ((3 : ℝ) • e₁) ((2 : ℝ) • e₂)) ^ 2 ∧
      16 * ‖(2 : ℝ) • e₂‖ ^ 2 < 4 * (hexDet ((3 : ℝ) • e₁) ((2 : ℝ) • e₂)) ^ 2 ∧
      (∀ i : Fin 6, hexVertex e₁ e₂ α β i ∈ (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ) := by
  intro A₁ A₂ A₃ e₁ e₂ α β
  set c₁ := Real.cos (Real.pi / k)
  set s₁ := Real.sin (Real.pi / k)
  set c₂ := Real.cos (2 * Real.pi / k)
  set s₂ := Real.sin (2 * Real.pi / k)
  have hA₁ : A₁ = !₂[c₂, s₂] := by simp [A₁, c₂, s₂, regHalfVertex_two_vec]
  have hA₂ : A₂ = !₂[1, 0] := regHalfVertex_zero_vec k
  have hA₃ : A₃ = !₂[c₁, -s₁] := regHalfVertex_last_vec (by omega)
  have he₁ : e₁ = !₂[c₂ - c₁, s₂ + s₁] := by
    ext i; rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl <;>
      simp [e₁, hA₁, hA₃]
  have he₂ : e₂ = !₂[1 + c₁, -s₁] := by
    ext i; rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl <;>
      simp [e₂, hA₂, hA₃]
  have hdet_eq : hexDet e₁ e₂ = -(s₁ + s₂ + c₂ * s₁ + s₂ * c₁) := by
    rw [hexDet_def, he₁, he₂]; simp; ring
  have hs_eq : A₃ 0 * e₂ 1 - A₃ 1 * e₂ 0 = s₁ := by
    rw [hA₃, he₂]; simp; ring
  have ht_eq : e₁ 0 * A₃ 1 - e₁ 1 * A₃ 0 = -(c₂ * s₁ + s₂ * c₁) := by
    rw [hA₃, he₁]; simp; ring
  have hs₂_pos : 0 < s₂ := hs₁_pos.trans hs₁_lt_s₂
  have hc₂s₁_pos : 0 < c₂ * s₁ := mul_pos hc₂_pos hs₁_pos
  have hs₂c₁_pos : 0 < s₂ * c₁ := mul_pos hs₂_pos hc₁_pos
  have hc₂s₁_lt : c₂ * s₁ < s₁ := mul_lt_of_lt_one_left hs₁_pos hc₂_lt
  have hs₂c₁_lt : s₂ * c₁ < s₂ := mul_lt_of_lt_one_right hs₂_pos hc₁_lt
  obtain ⟨hdet, hα₁, hα₂, hβ₁, hβ₂, hαβ⟩ :=
    hex_param_bounds_of_neg_det (e₁ := e₁) (e₂ := e₂) (A₃ := A₃)
      (by linarith only [hdet_eq, hdet_gt_two])
      (by linarith only [hs_eq, hs₁_pos])
      (by linarith only [hs_eq, hdet_eq, hs₁_lt_s₂, hc₂s₁_pos, hs₂c₁_pos])
      (by linarith only [ht_eq, hc₂s₁_pos, hs₂c₁_pos])
      (by linarith only [ht_eq, hdet_eq, hc₂s₁_lt, hs₂c₁_lt])
      (by linarith only [hs_eq, ht_eq, hdet_eq, hdiff_sum, hc₂s₁_pos, hs₂c₁_pos])
  have hcs₁ : c₁ ^ 2 + s₁ ^ 2 = 1 := Real.cos_sq_add_sin_sq (Real.pi / k)
  have hcs₂ : c₂ ^ 2 + s₂ ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * Real.pi / k)
  have he₁_norm : ‖(3 : ℝ) • e₁‖ ^ 2 < 36 := by
    rw [he₁, vec_three_smul, norm_sq_two_vec]
    have hsum_pos : 0 < (c₂ + c₁) ^ 2 + (s₂ - s₁) ^ 2 := by positivity
    nlinarith only [hcs₁, hcs₂, hsum_pos]
  have he₂_norm : ‖(2 : ℝ) • e₂‖ ^ 2 < 16 := by
    have h2 : (2 : ℝ) • (!₂[1 + c₁, -s₁] : EuclideanSpace ℝ (Fin 2)) =
        !₂[2 * (1 + c₁), -(2 * s₁)] := by
      ext i; rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl <;> simp
    rw [he₂, h2, norm_sq_two_vec]
    nlinarith only [hcs₁, hc₁_lt]
  have hd_sub_gt : 144 < (hexDet ((3 : ℝ) • e₁) ((2 : ℝ) • e₂)) ^ 2 := by
    rw [hexDet_smul_left, hexDet_smul_right, hdet_eq]
    nlinarith only [hdet_gt_two]
  have hv_mem : ∀ i : Fin 6,
      hexVertex e₁ e₂ α β i ∈ (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ := by
    have ha₃ : A₃ = α • e₁ + β • e₂ := (hexCoordS_smul_add_hexCoordT_smul hdet A₃).symm
    have hv_eq : hexVertex e₁ e₂ α β = ![A₁, A₂, A₃, -A₁, -A₂, -A₃] :=
      hexVertex_of_triple rfl rfl ha₃
    have hK := body_half_smul
      (isCenteredSymmetricConvexBody_hull_regular (k := k) (by omega) two_pos 0)
    have hm1 : A₁ ∈ (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ := by
      simpa [A₁] using regHalfVertex_mem_half_hull (k := k) (by omega) 2
    have hm2 : A₂ ∈ (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ :=
      regHalfVertex_mem_half_hull (k := k) (by omega) 0
    have hm3 : A₃ ∈ (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ :=
      regHalfVertex_mem_half_hull (k := k) (by omega) (2 * k - 1)
    intro i; rw [hv_eq]
    rcases i with ⟨_ | _ | _ | _ | _ | _ | _, hi⟩
    · exact hm1
    · exact hm2
    · exact hm3
    · exact hK.neg_mem hm1
    · exact hK.neg_mem hm2
    · exact hK.neg_mem hm3
    · omega
  exact ⟨he₁, he₂, hdet, hα₁, hα₂, hβ₁, hβ₂, hαβ, by linarith only [he₁_norm, hd_sub_gt],
    by linarith only [he₂_norm, hd_sub_gt], hv_mem⟩

end SharedVertexTwoHelpers

/-! ### Regular 10-gon (`k = 5`) -/

section TenGon

private lemma cos_pi_div_five_bounds :
    0.809016 ≤ Real.cos (Real.pi / (5 : ℕ)) ∧ Real.cos (Real.pi / (5 : ℕ)) ≤ 0.809018 :=
  cos_eq_mul_pi_bounds (c := 1 / 5) (by push_cast; ring) (by norm_num) (by norm_num)
    (by norm_num [cosPoly10_eq]) (by norm_num [cosPoly8_def])

private lemma sin_pi_div_five_bounds :
    0.587785 ≤ Real.sin (Real.pi / (5 : ℕ)) ∧ Real.sin (Real.pi / (5 : ℕ)) ≤ 0.587786 :=
  sin_eq_mul_pi_bounds (c := 1 / 5) (by push_cast; ring) (by norm_num) (by norm_num)
    (by norm_num [sinPoly7_def]) (by norm_num [sinPoly9_def])

private lemma cos_two_pi_div_five_bounds :
    0.309016 ≤ Real.cos (2 * Real.pi / (5 : ℕ)) ∧
      Real.cos (2 * Real.pi / (5 : ℕ)) ≤ 0.309020 :=
  cos_eq_mul_pi_bounds (c := 2 / 5) (by push_cast; ring) (by norm_num) (by norm_num)
    (by norm_num [cosPoly10_eq]) (by norm_num [cosPoly8_def])

private lemma sin_two_pi_div_five_bounds :
    0.951035 ≤ Real.sin (2 * Real.pi / (5 : ℕ)) ∧
      Real.sin (2 * Real.pi / (5 : ℕ)) ≤ 0.951057 :=
  sin_eq_mul_pi_bounds (c := 2 / 5) (by push_cast; ring) (by norm_num) (by norm_num)
    (by norm_num [sinPoly7_def]) (by norm_num [sinPoly9_def])

/-- The Minkowski plane whose unit ball is the canonical regular `10`-gon
`(Polygon.regular (2 * 5) 0 2 0).hull ℝ` admits a regular proper `6`-coloring. -/
theorem exists_regularColoring_ten_gon :
    ∃ c : (unitDistGraph
        (MinkowskiNormedSpace ((regular (2 * 5) 0 2 0).hull ℝ)
          (isCenteredSymmetricConvexBody_hull_regular (k := 5) (by decide) two_pos 0))).Coloring
        (Fin 6),
      IsRegularColoring
        (c : MinkowskiNormedSpace ((regular (2 * 5) 0 2 0).hull ℝ)
            (isCenteredSymmetricConvexBody_hull_regular (k := 5) (by decide) two_pos 0) →
          Fin 6) := by
  obtain ⟨hc₁_lo, hc₁_hi⟩ := cos_pi_div_five_bounds
  obtain ⟨hs₁_lo, hs₁_hi⟩ := sin_pi_div_five_bounds
  obtain ⟨hc₂_lo, hc₂_hi⟩ := cos_two_pi_div_five_bounds
  obtain ⟨hs₂_lo, hs₂_hi⟩ := sin_two_pi_div_five_bounds
  have hc₂s₁ : 0.309016 * 0.587785 ≤
      Real.cos (2 * Real.pi / (5 : ℕ)) * Real.sin (Real.pi / (5 : ℕ)) :=
    mul_le_mul hc₂_lo hs₁_lo (by norm_num) (by linarith)
  have hs₂c₁ : 0.951035 * 0.809016 ≤
      Real.sin (2 * Real.pi / (5 : ℕ)) * Real.cos (Real.pi / (5 : ℕ)) :=
    mul_le_mul hs₂_lo hc₁_lo (by norm_num) (by linarith)
  obtain ⟨he₁, he₂, hdet, hα₁, hα₂, hβ₁, hβ₂, hαβ, hLat₁, hLat₂, hv_mem⟩ :=
    vertex_two_params_and_lattice (k := 5) (by decide) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  let A₁ := (1 - (0 : ℝ)) • regHalfVertex 5 2 + (0 : ℝ) • regHalfVertex 5 2
  let A₂ := regHalfVertex 5 0
  let A₃ := regHalfVertex 5 9
  let e₁ := A₁ - A₃
  let e₂ := A₂ + A₃
  have hn10 : 16 < ‖(3 : ℝ) • e₁‖ ^ 2 := by
    rw [show e₁ = _ from he₁, vec_three_smul]
    exact norm_sq_two_vec_gt_sixteen (a := 1.49) (b := 4.61) (by norm_num)
      (Or.inr (by linarith)) (by norm_num) (by linarith) (by norm_num)
  have hn11 : 16 < ‖(3 : ℝ) • e₁ + (2 : ℝ) • e₂‖ ^ 2 := by
    rw [show e₁ = _ from he₁, show e₂ = _ from he₂, vec_three_add_two]
    exact norm_sq_two_vec_gt_sixteen (a := 2.118) (b := 3.44) (by norm_num)
      (Or.inl (by linarith)) (by norm_num) (by linarith) (by norm_num)
  have hn1m1 : 16 < ‖(3 : ℝ) • e₁ - (2 : ℝ) • e₂‖ ^ 2 := by
    rw [show e₁ = _ from he₁, show e₂ = _ from he₂, vec_three_sub_two]
    exact norm_sq_two_vec_gt_sixteen (a := 5) (b := 5) (by norm_num)
      (Or.inr (by linarith)) (by norm_num) (by linarith) (by norm_num)
  exact exists_regularColoring_six_of_triple (k := 5) (by decide) (a := 2) (b := 2) (by decide)
    (by decide) (by decide) (t := 0) le_rfl zero_le_one hdet hα₁ hα₂ hβ₁ hβ₂ hαβ hLat₁ hLat₂
    (disjoint_of_norm_sq_gt_sixteen (k := 5) (by decide) hdet hα₁ hα₂ hβ₁ hβ₂ hαβ hv_mem hn10)
    (disjoint_of_norm_sq_gt_sixteen (k := 5) (by decide) hdet hα₁ hα₂ hβ₁ hβ₂ hαβ hv_mem hn11)
    (disjoint_of_norm_sq_gt_sixteen (k := 5) (by decide) hdet hα₁ hα₂ hβ₁ hβ₂ hαβ hv_mem hn1m1)

end TenGon

/-! ### Regular 14-gon (`k = 7`) -/

section FourteenGon

private lemma cos_pi_div_seven_bounds :
    0.900968 ≤ Real.cos (Real.pi / (7 : ℕ)) ∧ Real.cos (Real.pi / (7 : ℕ)) ≤ 0.900969 :=
  cos_eq_mul_pi_bounds (c := 1 / 7) (by push_cast; ring) (by norm_num) (by norm_num)
    (by norm_num [cosPoly10_eq]) (by norm_num [cosPoly8_def])

private lemma sin_pi_div_seven_bounds :
    0.433883 ≤ Real.sin (Real.pi / (7 : ℕ)) ∧ Real.sin (Real.pi / (7 : ℕ)) ≤ 0.433884 :=
  sin_eq_mul_pi_bounds (c := 1 / 7) (by push_cast; ring) (by norm_num) (by norm_num)
    (by norm_num [sinPoly7_def]) (by norm_num [sinPoly9_def])

private lemma cos_two_pi_div_seven_bounds :
    0.623489 ≤ Real.cos (2 * Real.pi / (7 : ℕ)) ∧
      Real.cos (2 * Real.pi / (7 : ℕ)) ≤ 0.623491 :=
  cos_eq_mul_pi_bounds (c := 2 / 7) (by push_cast; ring) (by norm_num) (by norm_num)
    (by norm_num [cosPoly10_eq]) (by norm_num [cosPoly8_def])

private lemma sin_two_pi_div_seven_bounds :
    0.781830 ≤ Real.sin (2 * Real.pi / (7 : ℕ)) ∧
      Real.sin (2 * Real.pi / (7 : ℕ)) ≤ 0.781832 :=
  sin_eq_mul_pi_bounds (c := 2 / 7) (by push_cast; ring) (by norm_num) (by norm_num)
    (by norm_num [sinPoly7_def]) (by norm_num [sinPoly9_def])

/-- The Minkowski plane whose unit ball is the canonical regular `14`-gon
`(Polygon.regular (2 * 7) 0 2 0).hull ℝ` admits a regular proper `6`-coloring. -/
theorem exists_regularColoring_fourteen_gon :
    ∃ c : (unitDistGraph
        (MinkowskiNormedSpace ((regular (2 * 7) 0 2 0).hull ℝ)
          (isCenteredSymmetricConvexBody_hull_regular (k := 7) (by decide) two_pos 0))).Coloring
        (Fin 6),
      IsRegularColoring
        (c : MinkowskiNormedSpace ((regular (2 * 7) 0 2 0).hull ℝ)
            (isCenteredSymmetricConvexBody_hull_regular (k := 7) (by decide) two_pos 0) →
          Fin 6) := by
  obtain ⟨hc₁_lo, hc₁_hi⟩ := cos_pi_div_seven_bounds
  obtain ⟨hs₁_lo, hs₁_hi⟩ := sin_pi_div_seven_bounds
  obtain ⟨hc₂_lo, hc₂_hi⟩ := cos_two_pi_div_seven_bounds
  obtain ⟨hs₂_lo, hs₂_hi⟩ := sin_two_pi_div_seven_bounds
  have hc₂s₁ : 0.623489 * 0.433883 ≤
      Real.cos (2 * Real.pi / (7 : ℕ)) * Real.sin (Real.pi / (7 : ℕ)) :=
    mul_le_mul hc₂_lo hs₁_lo (by norm_num) (by linarith)
  have hs₂c₁ : 0.781830 * 0.900968 ≤
      Real.sin (2 * Real.pi / (7 : ℕ)) * Real.cos (Real.pi / (7 : ℕ)) :=
    mul_le_mul hs₂_lo hc₁_lo (by norm_num) (by linarith)
  obtain ⟨he₁, he₂, hdet, hα₁, hα₂, hβ₁, hβ₂, hαβ, hLat₁, hLat₂, hv_mem⟩ :=
    vertex_two_params_and_lattice (k := 7) (by decide) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  let A₁ := (1 - (0 : ℝ)) • regHalfVertex 7 2 + (0 : ℝ) • regHalfVertex 7 2
  let A₂ := regHalfVertex 7 0
  let A₃ := regHalfVertex 7 13
  let e₁ := A₁ - A₃
  let e₂ := A₂ + A₃
  let α := hexCoordS e₁ e₂ A₃
  let β := hexCoordT e₁ e₂ A₃
  have h10 : Disjoint (hexTile e₁ e₂ α β + (1 / 2 : ℝ) • (regular (2 * 7) 0 2 0).hull ℝ)
      ((fun x ↦ x + (3 : ℝ) • e₁) ''
        (hexTile e₁ e₂ α β + (1 / 2 : ℝ) • (regular (2 * 7) 0 2 0).hull ℝ)) := by
    refine disjoint_of_abs_inner_lt_of_norm_sq_le (k := 7) (by decide) rfl rfl rfl rfl
      hdet hα₁ hα₂ hβ₁ hβ₂ hαβ (u := !₂[0, 1]) (v := (3 : ℝ) • e₁) (M := 4 / 5) (N := 1)
      ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num) ?_ ?_
    · rw [sub_zero, one_smul, zero_smul, add_zero, regHalfVertex_two_vec, inner_two_vec]; linarith
    · rw [sub_zero, one_smul, zero_smul, add_zero, regHalfVertex_two_vec, inner_two_vec]; linarith
    · rw [regHalfVertex_zero_vec, inner_two_vec]; norm_num
    · rw [regHalfVertex_zero_vec, inner_two_vec]; norm_num
    · rw [regHalfVertex_last_vec (by decide), inner_two_vec]; linarith
    · rw [regHalfVertex_last_vec (by decide), inner_two_vec]; linarith
    · rw [norm_sq_two_vec]; norm_num
    · rw [show e₁ = _ from he₁, vec_three_smul, inner_two_vec]; linarith
  have hn11 : 16 < ‖(3 : ℝ) • e₁ + (2 : ℝ) • e₂‖ ^ 2 := by
    rw [show e₁ = _ from he₁, show e₂ = _ from he₂, vec_three_add_two]
    exact norm_sq_two_vec_gt_sixteen (a := 2.969) (b := 2.779) (by norm_num)
      (Or.inl (by linarith)) (by norm_num) (by linarith) (by norm_num)
  have hn1m1 : 16 < ‖(3 : ℝ) • e₁ - (2 : ℝ) • e₂‖ ^ 2 := by
    rw [show e₁ = _ from he₁, show e₂ = _ from he₂, vec_three_sub_two]
    exact norm_sq_two_vec_gt_sixteen (a := 4.6) (b := 4.5) (by norm_num)
      (Or.inr (by linarith)) (by norm_num) (by linarith) (by norm_num)
  exact exists_regularColoring_six_of_triple (k := 7) (by decide) (a := 2) (b := 2) (by decide)
    (by decide) (by decide) (t := 0) le_rfl zero_le_one hdet hα₁ hα₂ hβ₁ hβ₂ hαβ hLat₁ hLat₂
    h10
    (disjoint_of_norm_sq_gt_sixteen (k := 7) (by decide) hdet hα₁ hα₂ hβ₁ hβ₂ hαβ hv_mem hn11)
    (disjoint_of_norm_sq_gt_sixteen (k := 7) (by decide) hdet hα₁ hα₂ hβ₁ hβ₂ hαβ hv_mem hn1m1)

end FourteenGon

/-! ### Regular 16-gon (`k = 8`) -/

section SixteenGon

private lemma cos_pi_div_eight_bounds :
    0.923879 ≤ Real.cos (Real.pi / (8 : ℕ)) ∧ Real.cos (Real.pi / (8 : ℕ)) ≤ 0.923880 :=
  cos_eq_mul_pi_bounds (c := 1 / 8) (by push_cast; ring) (by norm_num) (by norm_num)
    (by norm_num [cosPoly10_eq]) (by norm_num [cosPoly8_def])

private lemma sin_pi_div_eight_bounds :
    0.382683 ≤ Real.sin (Real.pi / (8 : ℕ)) ∧ Real.sin (Real.pi / (8 : ℕ)) ≤ 0.382684 :=
  sin_eq_mul_pi_bounds (c := 1 / 8) (by push_cast; ring) (by norm_num) (by norm_num)
    (by norm_num [sinPoly7_def]) (by norm_num [sinPoly9_def])

private lemma cos_two_pi_div_eight_bounds :
    0.707106 ≤ Real.cos (2 * Real.pi / (8 : ℕ)) ∧
      Real.cos (2 * Real.pi / (8 : ℕ)) ≤ 0.707107 :=
  cos_eq_mul_pi_bounds (c := 1 / 4) (by push_cast; ring) (by norm_num) (by norm_num)
    (by norm_num [cosPoly10_eq]) (by norm_num [cosPoly8_def])

private lemma sin_two_pi_div_eight_bounds :
    0.707106 ≤ Real.sin (2 * Real.pi / (8 : ℕ)) ∧
      Real.sin (2 * Real.pi / (8 : ℕ)) ≤ 0.707107 :=
  sin_eq_mul_pi_bounds (c := 1 / 4) (by push_cast; ring) (by norm_num) (by norm_num)
    (by norm_num [sinPoly7_def]) (by norm_num [sinPoly9_def])

/-- The Minkowski plane whose unit ball is the canonical regular `16`-gon
`(Polygon.regular (2 * 8) 0 2 0).hull ℝ` admits a regular proper `6`-coloring. -/
theorem exists_regularColoring_sixteen_gon :
    ∃ c : (unitDistGraph
        (MinkowskiNormedSpace ((regular (2 * 8) 0 2 0).hull ℝ)
          (isCenteredSymmetricConvexBody_hull_regular (k := 8) (by decide) two_pos 0))).Coloring
        (Fin 6),
      IsRegularColoring
        (c : MinkowskiNormedSpace ((regular (2 * 8) 0 2 0).hull ℝ)
            (isCenteredSymmetricConvexBody_hull_regular (k := 8) (by decide) two_pos 0) →
          Fin 6) := by
  obtain ⟨hc₁_lo, hc₁_hi⟩ := cos_pi_div_eight_bounds
  obtain ⟨hs₁_lo, hs₁_hi⟩ := sin_pi_div_eight_bounds
  obtain ⟨hc₂_lo, hc₂_hi⟩ := cos_two_pi_div_eight_bounds
  obtain ⟨hs₂_lo, hs₂_hi⟩ := sin_two_pi_div_eight_bounds
  have hc₂s₁ : 0.707106 * 0.382683 ≤
      Real.cos (2 * Real.pi / (8 : ℕ)) * Real.sin (Real.pi / (8 : ℕ)) :=
    mul_le_mul hc₂_lo hs₁_lo (by norm_num) (by linarith)
  have hs₂c₁ : 0.707106 * 0.923879 ≤
      Real.sin (2 * Real.pi / (8 : ℕ)) * Real.cos (Real.pi / (8 : ℕ)) :=
    mul_le_mul hs₂_lo hc₁_lo (by norm_num) (by linarith)
  obtain ⟨he₁, he₂, hdet, hα₁, hα₂, hβ₁, hβ₂, hαβ, hLat₁, hLat₂, hv_mem⟩ :=
    vertex_two_params_and_lattice (k := 8) (by decide) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  let A₁ := (1 - (0 : ℝ)) • regHalfVertex 8 2 + (0 : ℝ) • regHalfVertex 8 2
  let A₂ := regHalfVertex 8 0
  let A₃ := regHalfVertex 8 15
  let e₁ := A₁ - A₃
  let e₂ := A₂ + A₃
  let α := hexCoordS e₁ e₂ A₃
  let β := hexCoordT e₁ e₂ A₃
  have h10 : Disjoint (hexTile e₁ e₂ α β + (1 / 2 : ℝ) • (regular (2 * 8) 0 2 0).hull ℝ)
      ((fun x ↦ x + (3 : ℝ) • e₁) ''
        (hexTile e₁ e₂ α β + (1 / 2 : ℝ) • (regular (2 * 8) 0 2 0).hull ℝ)) := by
    refine disjoint_of_abs_inner_lt_of_norm_sq_le (k := 8) (by decide) rfl rfl rfl rfl
      hdet hα₁ hα₂ hβ₁ hβ₂ hαβ (u := !₂[-1, 5]) (v := (3 : ℝ) • e₁) (M := 3) (N := 51 / 10)
      ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num) ?_ ?_
    · rw [sub_zero, one_smul, zero_smul, add_zero, regHalfVertex_two_vec, inner_two_vec]; linarith
    · rw [sub_zero, one_smul, zero_smul, add_zero, regHalfVertex_two_vec, inner_two_vec]; linarith
    · rw [regHalfVertex_zero_vec, inner_two_vec]; norm_num
    · rw [regHalfVertex_zero_vec, inner_two_vec]; norm_num
    · rw [regHalfVertex_last_vec (by decide), inner_two_vec]; linarith
    · rw [regHalfVertex_last_vec (by decide), inner_two_vec]; linarith
    · rw [norm_sq_two_vec]; norm_num
    · rw [show e₁ = _ from he₁, vec_three_smul, inner_two_vec]; linarith
  have hn11 : 16 < ‖(3 : ℝ) • e₁ + (2 : ℝ) • e₂‖ ^ 2 := by
    rw [show e₁ = _ from he₁, show e₂ = _ from he₂, vec_three_add_two]
    exact norm_sq_two_vec_gt_sixteen (a := 3.197) (b := 2.504) (by norm_num)
      (Or.inl (by linarith)) (by norm_num) (by linarith) (by norm_num)
  have hn1m1 : 16 < ‖(3 : ℝ) • e₁ - (2 : ℝ) • e₂‖ ^ 2 := by
    rw [show e₁ = _ from he₁, show e₂ = _ from he₂, vec_three_sub_two]
    exact norm_sq_two_vec_gt_sixteen (a := 4.4) (b := 4) (by norm_num)
      (Or.inr (by linarith)) (by norm_num) (by linarith) (by norm_num)
  exact exists_regularColoring_six_of_triple (k := 8) (by decide) (a := 2) (b := 2) (by decide)
    (by decide) (by decide) (t := 0) le_rfl zero_le_one hdet hα₁ hα₂ hβ₁ hβ₂ hαβ hLat₁ hLat₂
    h10
    (disjoint_of_norm_sq_gt_sixteen (k := 8) (by decide) hdet hα₁ hα₂ hβ₁ hβ₂ hαβ hv_mem hn11)
    (disjoint_of_norm_sq_gt_sixteen (k := 8) (by decide) hdet hα₁ hα₂ hβ₁ hβ₂ hαβ hv_mem hn1m1)

end SixteenGon

end Papers.arxiv_2301_13695
