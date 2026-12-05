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

/-!
# Section 3: Regular Dodecagon (`k = 6`)

Exact radical formalization of Section 3 for the canonical regular `12`-gon
`(Polygon.regular (2 * 6) 0 2 0).hull ℝ`:

* **Explicit Minkowski-sum vertices**: `dodecagonMinkowskiVertices` (`B₁, ..., B₈`), their
  membership in `convexHull ℝ (Set.range (hexVertex e₁ e₂ α β)) + (1 / 2 : ℝ) • C`
  (`dodecagonMinkowskiVertices_mem_sum`), and verification that they lie on or below the separating
  line `y = -((2 + √3)/3) x + (5 + 2√3)/3` (`dodecagonMinkowskiVertices_below_line`).
* **Regular proper 6-coloring**: `exists_regularColoring_twelve_gon`.

## Main declarations

* `dodecagonMinkowskiVertices`, `dodecagonMinkowskiVertices_def`,
  `dodecagonMinkowskiVertices_apply`, `dodecagonMinkowskiVertices_mem_sum`,
  `dodecagonMinkowskiVertices_below_line`.
* `exists_regularColoring_twelve_gon`.

## Source correspondence

* `szines.tex`: Theorem 1 (`\label{theorem1}`, `k = 6` case)
  and Section 3 (`\label{proof}`, lines 329--422, explicit regular dodecagon lattice basis,
  vertices `B₁, ..., B₈`, and separating line `l`, `arXiv:2301.13695v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_13695

open Metric Set Convex SimpleGraph Polygon
open scoped EuclideanGeometry RealInnerProductSpace Pointwise

/-! ### Regular 12-gon (`k = 6`, Section 3) -/

section TwelveGon

private lemma inner_two_vec (a b c d : ℝ) :
    ⟪(!₂[a, b] : EuclideanSpace ℝ (Fin 2)), !₂[c, d]⟫ = a * c + b * d := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma norm_sq_two_vec (a b : ℝ) :
    ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp

private lemma neg_two_vec (a b : ℝ) :
    -(!₂[a, b] : EuclideanSpace ℝ (Fin 2)) = !₂[-a, -b] := by
  ext i; rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl <;> rfl

private lemma sqrt3_bounds : (1.732 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 1.733 := by
  have h0 : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  constructor <;> nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private lemma regHalfVertex_six_0 : regHalfVertex 6 0 = !₂[1, 0] :=
  regHalfVertex_eq_vec (by simp) (by simp)

private lemma regHalfVertex_six_1 : regHalfVertex 6 1 = !₂[Real.sqrt 3 / 2, 1 / 2] :=
  regHalfVertex_eq_vec (by simp [Real.cos_pi_div_six]) (by simp [Real.sin_pi_div_six])

private lemma regHalfVertex_six_2 : regHalfVertex 6 2 = !₂[1 / 2, Real.sqrt 3 / 2] :=
  regHalfVertex_eq_vec
    (by rw [show ((2 : ℕ) : ℝ) * Real.pi / ((6 : ℕ) : ℝ) = Real.pi / 3 by push_cast; ring,
      Real.cos_pi_div_three])
    (by rw [show ((2 : ℕ) : ℝ) * Real.pi / ((6 : ℕ) : ℝ) = Real.pi / 3 by push_cast; ring,
      Real.sin_pi_div_three])

private lemma regHalfVertex_six_3 : regHalfVertex 6 3 = !₂[0, 1] :=
  regHalfVertex_eq_vec
    (by rw [show ((3 : ℕ) : ℝ) * Real.pi / ((6 : ℕ) : ℝ) = Real.pi / 2 by push_cast; ring,
      Real.cos_pi_div_two])
    (by rw [show ((3 : ℕ) : ℝ) * Real.pi / ((6 : ℕ) : ℝ) = Real.pi / 2 by push_cast; ring,
      Real.sin_pi_div_two])

private lemma regHalfVertex_six_4 : regHalfVertex 6 4 = !₂[-(1 / 2), Real.sqrt 3 / 2] :=
  regHalfVertex_eq_vec
    (by rw [show ((4 : ℕ) : ℝ) * Real.pi / ((6 : ℕ) : ℝ) = Real.pi - Real.pi / 3 by
      push_cast; ring, Real.cos_pi_sub, Real.cos_pi_div_three])
    (by rw [show ((4 : ℕ) : ℝ) * Real.pi / ((6 : ℕ) : ℝ) = Real.pi - Real.pi / 3 by
      push_cast; ring, Real.sin_pi_sub, Real.sin_pi_div_three])

private lemma regHalfVertex_six_5 : regHalfVertex 6 5 = !₂[-(Real.sqrt 3 / 2), 1 / 2] :=
  regHalfVertex_eq_vec
    (by rw [show ((5 : ℕ) : ℝ) * Real.pi / ((6 : ℕ) : ℝ) = Real.pi - Real.pi / 6 by
      push_cast; ring, Real.cos_pi_sub, Real.cos_pi_div_six])
    (by rw [show ((5 : ℕ) : ℝ) * Real.pi / ((6 : ℕ) : ℝ) = Real.pi - Real.pi / 6 by
      push_cast; ring, Real.sin_pi_sub, Real.sin_pi_div_six])

private lemma regHalfVertex_six_6 : regHalfVertex 6 6 = !₂[-1, 0] :=
  regHalfVertex_eq_vec
    (by rw [show ((6 : ℕ) : ℝ) * Real.pi / ((6 : ℕ) : ℝ) = Real.pi by push_cast; ring,
      Real.cos_pi])
    (by rw [show ((6 : ℕ) : ℝ) * Real.pi / ((6 : ℕ) : ℝ) = Real.pi by push_cast; ring,
      Real.sin_pi])

private lemma regHalfVertex_six_7 : regHalfVertex 6 7 = !₂[-(Real.sqrt 3 / 2), -(1 / 2)] :=
  regHalfVertex_eq_vec
    (by rw [show ((7 : ℕ) : ℝ) * Real.pi / ((6 : ℕ) : ℝ) = Real.pi / 6 + Real.pi by
      push_cast; ring, Real.cos_add_pi, Real.cos_pi_div_six])
    (by rw [show ((7 : ℕ) : ℝ) * Real.pi / ((6 : ℕ) : ℝ) = Real.pi / 6 + Real.pi by
      push_cast; ring, Real.sin_add_pi, Real.sin_pi_div_six])

private lemma regHalfVertex_six_8 : regHalfVertex 6 8 = !₂[-(1 / 2), -(Real.sqrt 3 / 2)] :=
  regHalfVertex_eq_vec
    (by rw [show ((8 : ℕ) : ℝ) * Real.pi / ((6 : ℕ) : ℝ) = Real.pi / 3 + Real.pi by
      push_cast; ring, Real.cos_add_pi, Real.cos_pi_div_three])
    (by rw [show ((8 : ℕ) : ℝ) * Real.pi / ((6 : ℕ) : ℝ) = Real.pi / 3 + Real.pi by
      push_cast; ring, Real.sin_add_pi, Real.sin_pi_div_three])

private lemma regHalfVertex_six_9 : regHalfVertex 6 9 = !₂[0, -1] :=
  regHalfVertex_eq_vec
    (by rw [show ((9 : ℕ) : ℝ) * Real.pi / ((6 : ℕ) : ℝ) = Real.pi / 2 + Real.pi by
      push_cast; ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero])
    (by rw [show ((9 : ℕ) : ℝ) * Real.pi / ((6 : ℕ) : ℝ) = Real.pi / 2 + Real.pi by
      push_cast; ring, Real.sin_add_pi, Real.sin_pi_div_two])

private lemma regHalfVertex_six_10 : regHalfVertex 6 10 = !₂[1 / 2, -(Real.sqrt 3 / 2)] :=
  regHalfVertex_eq_vec
    (by rw [show ((10 : ℕ) : ℝ) * Real.pi / ((6 : ℕ) : ℝ) = 2 * Real.pi - Real.pi / 3 by
      push_cast; ring, Real.cos_two_pi_sub, Real.cos_pi_div_three])
    (by rw [show ((10 : ℕ) : ℝ) * Real.pi / ((6 : ℕ) : ℝ) = 2 * Real.pi - Real.pi / 3 by
      push_cast; ring, Real.sin_two_pi_sub, Real.sin_pi_div_three])

private lemma regHalfVertex_six_11 : regHalfVertex 6 11 = !₂[Real.sqrt 3 / 2, -(1 / 2)] :=
  regHalfVertex_eq_vec
    (by rw [show ((11 : ℕ) : ℝ) * Real.pi / ((6 : ℕ) : ℝ) = 2 * Real.pi - Real.pi / 6 by
      push_cast; ring, Real.cos_two_pi_sub, Real.cos_pi_div_six])
    (by rw [show ((11 : ℕ) : ℝ) * Real.pi / ((6 : ℕ) : ℝ) = 2 * Real.pi - Real.pi / 6 by
      push_cast; ring, Real.sin_two_pi_sub, Real.sin_pi_div_six])

/-- The eight explicit Minkowski-sum vertices `B₁, ..., B₈` of `H ⊕ C / 2` in Section 3 for the
regular dodecagon (`k = 6`). -/
noncomputable def dodecagonMinkowskiVertices : Fin 8 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[1 / 4, (6 + Real.sqrt 3) / 4]
  | 1 => !₂[3 / 4, (2 + 3 * Real.sqrt 3) / 4]
  | 2 => !₂[(1 + 2 * Real.sqrt 3) / 4, (4 + Real.sqrt 3) / 4]
  | 3 => !₂[(2 + Real.sqrt 3) / 2, 1 / 2]
  | 4 => !₂[2, 0]
  | 5 => !₂[Real.sqrt 3, -1]
  | 6 => !₂[(1 + Real.sqrt 3) / 2, -((1 + Real.sqrt 3) / 2)]
  | 7 => !₂[1 / 4, -((2 + 3 * Real.sqrt 3) / 4)]

/-- Definitional unfolding of `dodecagonMinkowskiVertices`. -/
theorem dodecagonMinkowskiVertices_def :
    dodecagonMinkowskiVertices = ![
      !₂[1 / 4, (6 + Real.sqrt 3) / 4],
      !₂[3 / 4, (2 + 3 * Real.sqrt 3) / 4],
      !₂[(1 + 2 * Real.sqrt 3) / 4, (4 + Real.sqrt 3) / 4],
      !₂[(2 + Real.sqrt 3) / 2, 1 / 2],
      !₂[2, 0],
      !₂[Real.sqrt 3, -1],
      !₂[(1 + Real.sqrt 3) / 2, -((1 + Real.sqrt 3) / 2)],
      !₂[1 / 4, -((2 + 3 * Real.sqrt 3) / 4)]] := by
  ext i k; fin_cases i <;> rfl

/-- Evaluation of `dodecagonMinkowskiVertices` at each index `i : Fin 8`. -/
@[simp, grind =]
theorem dodecagonMinkowskiVertices_apply (i : Fin 8) :
    dodecagonMinkowskiVertices i = match i with
      | 0 => !₂[1 / 4, (6 + Real.sqrt 3) / 4]
      | 1 => !₂[3 / 4, (2 + 3 * Real.sqrt 3) / 4]
      | 2 => !₂[(1 + 2 * Real.sqrt 3) / 4, (4 + Real.sqrt 3) / 4]
      | 3 => !₂[(2 + Real.sqrt 3) / 2, 1 / 2]
      | 4 => !₂[2, 0]
      | 5 => !₂[Real.sqrt 3, -1]
      | 6 => !₂[(1 + Real.sqrt 3) / 2, -((1 + Real.sqrt 3) / 2)]
      | 7 => !₂[1 / 4, -((2 + 3 * Real.sqrt 3) / 4)] := by
  fin_cases i <;> rfl

/-- Each of the eight Section 3 vertices `B₁, ..., B₈` belongs to the Minkowski sum of the closed
hexagon `convexHull ℝ (Set.range (hexVertex ...))` and `(1 / 2 : ℝ) • C`. -/
theorem dodecagonMinkowskiVertices_mem_sum (i : Fin 8) :
    let A₁ := (1 - (1 / 2 : ℝ)) • regHalfVertex 6 2 + (1 / 2 : ℝ) • regHalfVertex 6 3
    let A₂ := regHalfVertex 6 0
    let A₃ := regHalfVertex 6 11
    let e₁ := A₁ - A₃
    let e₂ := A₂ + A₃
    let α := hexCoordS e₁ e₂ A₃
    let β := hexCoordT e₁ e₂ A₃
    dodecagonMinkowskiVertices i ∈
      convexHull ℝ (Set.range (hexVertex e₁ e₂ α β)) +
        (1 / 2 : ℝ) • (regular (2 * 6) 0 2 0).hull ℝ := by
  intro A₁ A₂ A₃ e₁ e₂ α β
  have hA₁ : A₁ = !₂[1 / 4, (2 + Real.sqrt 3) / 4] := by
    ext j; rcases (show j = 0 ∨ j = 1 from by omega) with rfl | rfl
    · simp [A₁, regHalfVertex_six_2, regHalfVertex_six_3]; ring
    · simp [A₁, regHalfVertex_six_2, regHalfVertex_six_3]; ring
  have hA₂ : A₂ = !₂[1, 0] := regHalfVertex_six_0
  have hA₃ : A₃ = !₂[Real.sqrt 3 / 2, -(1 / 2)] := regHalfVertex_six_11
  have he₁ : e₁ = !₂[(1 - 2 * Real.sqrt 3) / 4, (4 + Real.sqrt 3) / 4] := by
    ext j; rcases (show j = 0 ∨ j = 1 from by omega) with rfl | rfl
    · simp [e₁, hA₁, hA₃]; ring
    · simp [e₁, hA₁, hA₃]; ring
  have he₂ : e₂ = !₂[(2 + Real.sqrt 3) / 2, -(1 / 2)] := by
    ext j; rcases (show j = 0 ∨ j = 1 from by omega) with rfl | rfl
    · simp [e₂, hA₂, hA₃]; ring
    · simp [e₂, hA₂, hA₃]
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hdet_eq : hexDet e₁ e₂ = -((3 + Real.sqrt 3) / 2) := by
    rw [hexDet_def, he₁, he₂]; norm_num; nlinarith [hsq3]
  have hdet : hexDet e₁ e₂ ≠ 0 := by
    linarith [hdet_eq, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  have ha₃ : A₃ = α • e₁ + β • e₂ := (hexCoordS_smul_add_hexCoordT_smul hdet A₃).symm
  have hv_eq : hexVertex e₁ e₂ α β = ![A₁, A₂, A₃, -A₁, -A₂, -A₃] :=
    hexVertex_of_triple rfl rfl ha₃
  have hH_mem : ∀ k : Fin 6,
      ![A₁, A₂, A₃, -A₁, -A₂, -A₃] k ∈ convexHull ℝ (Set.range (hexVertex e₁ e₂ α β)) := by
    intro k
    rw [← hv_eq]
    exact subset_convexHull ℝ (Set.range (hexVertex e₁ e₂ α β)) ⟨k, rfl⟩
  have hA₁_mem : A₁ ∈ convexHull ℝ (Set.range (hexVertex e₁ e₂ α β)) := hH_mem 0
  have hA₂_mem : A₂ ∈ convexHull ℝ (Set.range (hexVertex e₁ e₂ α β)) := hH_mem 1
  have hA₃_mem : A₃ ∈ convexHull ℝ (Set.range (hexVertex e₁ e₂ α β)) := hH_mem 2
  have hA₄_mem : -A₁ ∈ convexHull ℝ (Set.range (hexVertex e₁ e₂ α β)) := hH_mem 3
  have hm : ∀ (a : EuclideanSpace ℝ (Fin 2)) (m : ℕ),
      a ∈ convexHull ℝ (Set.range (hexVertex e₁ e₂ α β)) →
      a + regHalfVertex 6 m ∈
        convexHull ℝ (Set.range (hexVertex e₁ e₂ α β)) +
          (1 / 2 : ℝ) • (regular (2 * 6) 0 2 0).hull ℝ := fun a m ha ↦
    ⟨a, ha, regHalfVertex 6 m, regHalfVertex_mem_half_hull (by decide) m, rfl⟩
  fin_cases i
  · convert hm A₁ 3 hA₁_mem using 1
    ext j; rcases (show j = 0 ∨ j = 1 from by omega) with rfl | rfl
    · simp [hA₁, regHalfVertex_six_3]
    · simp [hA₁, regHalfVertex_six_3]; ring
  · convert hm A₁ 2 hA₁_mem using 1
    ext j; rcases (show j = 0 ∨ j = 1 from by omega) with rfl | rfl
    · simp [hA₁, regHalfVertex_six_2]; norm_num
    · simp [hA₁, regHalfVertex_six_2]; ring
  · convert hm A₁ 1 hA₁_mem using 1
    ext j; rcases (show j = 0 ∨ j = 1 from by omega) with rfl | rfl
    · simp [hA₁, regHalfVertex_six_1]; ring
    · simp [hA₁, regHalfVertex_six_1]; ring
  · convert hm A₂ 1 hA₂_mem using 1
    ext j; rcases (show j = 0 ∨ j = 1 from by omega) with rfl | rfl
    · simp [hA₂, regHalfVertex_six_1]; ring
    · simp [hA₂, regHalfVertex_six_1]
  · convert hm A₂ 0 hA₂_mem using 1
    ext j; rcases (show j = 0 ∨ j = 1 from by omega) with rfl | rfl
    · simp [hA₂, regHalfVertex_six_0]; norm_num
    · simp [hA₂, regHalfVertex_six_0]
  · convert hm A₃ 11 hA₃_mem using 1
    ext j; rcases (show j = 0 ∨ j = 1 from by omega) with rfl | rfl
    · simp [hA₃, regHalfVertex_six_11]
    · simp [hA₃, regHalfVertex_six_11]; norm_num
  · convert hm A₃ 10 hA₃_mem using 1
    ext j; rcases (show j = 0 ∨ j = 1 from by omega) with rfl | rfl
    · simp [hA₃, regHalfVertex_six_10]; ring
    · simp [hA₃, regHalfVertex_six_10]; ring
  · convert hm (-A₁) 10 hA₄_mem using 1
    ext j; rcases (show j = 0 ∨ j = 1 from by omega) with rfl | rfl
    · simp [hA₁, regHalfVertex_six_10]; norm_num
    · simp [hA₁, regHalfVertex_six_10]; ring

/-- Each of the eight Section 3 vertices `B₁, ..., B₈` lies on or below the separating line
`y = -((2 + √3)/3) x + (5 + 2√3)/3` (i.e. `(2 + √3) x + 3 y ≤ 5 + 2√3`), with equality at `B₃`
and `B₄`. -/
theorem dodecagonMinkowskiVertices_below_line (i : Fin 8) :
    dodecagonMinkowskiVertices i 1 ≤
      -((2 + Real.sqrt 3) / 3) * dodecagonMinkowskiVertices i 0 + (5 + 2 * Real.sqrt 3) / 3 := by
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases i <;> simp only [dodecagonMinkowskiVertices_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> nlinarith [hsq3, hsqrt3_pos]

private lemma twelve_gon_norm1m1_gt_16 :
    16 < (-(5 + 10 * Real.sqrt 3) / 4) ^ 2 + ((16 + 3 * Real.sqrt 3) / 4) ^ 2 := by
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs3 : 1.732 < Real.sqrt 3 := sqrt3_bounds.1
  have hid : (-(5 + 10 * Real.sqrt 3) / 4) ^ 2 + ((16 + 3 * Real.sqrt 3) / 4) ^ 2 =
      (152 + 49 * Real.sqrt 3) / 4 := by nlinarith [hsq3]
  linarith

private lemma forall_fin_six {P : Fin 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) : ∀ i, P i := by
  intro i
  fin_cases i <;> assumption

private lemma twelve_gon_h11
    (A₁ A₂ A₃ e₁ e₂ : EuclideanSpace ℝ (Fin 2)) (α β : ℝ)
    (hA₁ : A₁ = !₂[1 / 4, (2 + Real.sqrt 3) / 4])
    (hA₂ : A₂ = !₂[1, 0])
    (hA₃ : A₃ = !₂[Real.sqrt 3 / 2, -(1 / 2)])
    (he₁ : e₁ = !₂[(1 - 2 * Real.sqrt 3) / 4, (4 + Real.sqrt 3) / 4])
    (he₂ : e₂ = !₂[(2 + Real.sqrt 3) / 2, -(1 / 2)])
    (hdet : hexDet e₁ e₂ ≠ 0) (hα₁ : -1 / 2 < α) (hα₂ : α < 0)
    (hβ₁ : 0 < β) (hβ₂ : β < 1 / 2) (hαβ : 1 / 2 < β - α)
    (hv_eq : hexVertex e₁ e₂ α β = ![A₁, A₂, A₃, -A₁, -A₂, -A₃]) :
    Disjoint (hexTile e₁ e₂ α β + (1 / 2 : ℝ) • (regular (2 * 6) 0 2 0).hull ℝ)
      ((fun x ↦ x + ((3 : ℝ) • e₁ + (2 : ℝ) • e₂)) ''
        (hexTile e₁ e₂ α β + (1 / 2 : ℝ) • (regular (2 * 6) 0 2 0).hull ℝ)) := by
  have hv0 : hexVertex e₁ e₂ α β 0 = A₁ := by rw [hv_eq]; rfl
  have hv1 : hexVertex e₁ e₂ α β 1 = A₂ := by rw [hv_eq]; rfl
  have hv2 : hexVertex e₁ e₂ α β 2 = A₃ := by rw [hv_eq]; rfl
  have hv3 : hexVertex e₁ e₂ α β 3 = -A₁ := by rw [hv_eq]; rfl
  have hv4 : hexVertex e₁ e₂ α β 4 = -A₂ := by rw [hv_eq]; rfl
  have hv5 : hexVertex e₁ e₂ α β 5 = -A₃ := by rw [hv_eq]; rfl
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  let u : EuclideanSpace ℝ (Fin 2) := !₂[2 + Real.sqrt 3, 3]
  let M : ℝ := 2 + Real.sqrt 3
  let N : ℝ := 3 + Real.sqrt 3
  let M' : ℝ := 8 + 3 * Real.sqrt 3
  have hH_le : ∀ i : Fin 6, ⟪u, hexVertex e₁ e₂ α β i⟫ ≤ M := by
    refine forall_fin_six ?_ ?_ ?_ ?_ ?_ ?_ <;> dsimp [u, M]
    · rw [hv0, hA₁, inner_two_vec]; linarith only [hsqrt3_pos]
    · rw [hv1, hA₂, inner_two_vec]; linarith only [hsqrt3_pos]
    · rw [hv2, hA₃, inner_two_vec]; nlinarith only [hsq3, hsqrt3_pos]
    · rw [hv3, hA₁, neg_two_vec, inner_two_vec]; linarith only [hsqrt3_pos]
    · rw [hv4, hA₂, neg_two_vec, inner_two_vec]; linarith only [hsqrt3_pos]
    · rw [hv5, hA₃, neg_two_vec, inner_two_vec]; nlinarith only [hsq3, hsqrt3_pos]
  have hH_eq : ∀ i : Fin 6, ⟪u, hexVertex e₁ e₂ α β i⟫ = M → i = 0 ∨ i = 1 := by
    refine forall_fin_six (fun _ ↦ Or.inl rfl) (fun _ ↦ Or.inr rfl) ?_ ?_ ?_ ?_
    · intro heq; exfalso; dsimp [u, M] at heq; rw [hv2, hA₃, inner_two_vec] at heq
      nlinarith only [hsq3, hsqrt3_pos, heq]
    · intro heq; exfalso; dsimp [u, M] at heq; rw [hv3, hA₁, neg_two_vec, inner_two_vec] at heq
      linarith only [hsqrt3_pos, heq]
    · intro heq; exfalso; dsimp [u, M] at heq; rw [hv4, hA₂, neg_two_vec, inner_two_vec] at heq
      linarith only [hsqrt3_pos, heq]
    · intro heq; exfalso; dsimp [u, M] at heq; rw [hv5, hA₃, neg_two_vec, inner_two_vec] at heq
      nlinarith only [hsq3, hsqrt3_pos, heq]
  have hC_le : ∀ c ∈ (1 / 2 : ℝ) • (regular (2 * 6) 0 2 0).hull ℝ, ⟪u, c⟫ ≤ N := by
    refine inner_le_of_mem_half_hull_vertices (k := 6) (by decide) fun j ↦ ?_
    fin_cases j <;> dsimp [u, N]
    · rw [regHalfVertex_six_0, inner_two_vec]; linarith only [hsqrt3_pos]
    · rw [regHalfVertex_six_1, inner_two_vec]; nlinarith only [hsq3, hsqrt3_pos]
    · rw [regHalfVertex_six_2, inner_two_vec]; nlinarith only [hsq3, hsqrt3_pos]
    · rw [regHalfVertex_six_3, inner_two_vec]; linarith only [hsqrt3_pos]
    · rw [regHalfVertex_six_4, inner_two_vec]; linarith only [hsqrt3_pos]
    · rw [regHalfVertex_six_5, inner_two_vec]; nlinarith only [hsq3, hsqrt3_pos]
    · rw [regHalfVertex_six_6, inner_two_vec]; linarith only [hsqrt3_pos]
    · rw [regHalfVertex_six_7, inner_two_vec]; nlinarith only [hsq3, hsqrt3_pos]
    · rw [regHalfVertex_six_8, inner_two_vec]; linarith only [hsqrt3_pos]
    · rw [regHalfVertex_six_9, inner_two_vec]; linarith only [hsqrt3_pos]
    · rw [regHalfVertex_six_10, inner_two_vec]; linarith only [hsqrt3_pos]
    · rw [regHalfVertex_six_11, inner_two_vec]; nlinarith only [hsq3, hsqrt3_pos]
  have hsum_v : (3 : ℝ) • e₁ + (2 : ℝ) • e₂ =
      !₂[(11 - 2 * Real.sqrt 3) / 4, (8 + 3 * Real.sqrt 3) / 4] := by
    ext i; rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl
    · simp [he₁, he₂]; ring
    · simp [he₁, he₂]; ring
  have huv : ⟪u, (3 : ℝ) • e₁ + (2 : ℝ) • e₂⟫ = 10 + 4 * Real.sqrt 3 := by
    dsimp [u]
    rw [hsum_v, inner_two_vec]
    nlinarith only [hsq3]
  have hHv : ∀ i : Fin 6, M' ≤ ⟪u, ((3 : ℝ) • e₁ + (2 : ℝ) • e₂) + hexVertex e₁ e₂ α β i⟫ := by
    refine forall_fin_six ?_ ?_ ?_ ?_ ?_ ?_ <;> (rw [inner_add_right, huv]; dsimp [u, M'])
    · rw [hv0, hA₁, inner_two_vec]; linarith only [hsqrt3_pos]
    · rw [hv1, hA₂, inner_two_vec]; linarith only [hsqrt3_pos]
    · rw [hv2, hA₃, inner_two_vec]; nlinarith only [hsq3, hsqrt3_pos]
    · rw [hv3, hA₁, neg_two_vec, inner_two_vec]; linarith only [hsqrt3_pos]
    · rw [hv4, hA₂, neg_two_vec, inner_two_vec]; linarith only [hsqrt3_pos]
    · rw [hv5, hA₃, neg_two_vec, inner_two_vec]; nlinarith only [hsq3, hsqrt3_pos]
  exact disjoint_sum_of_lt_le_sep_A1A2 (k := 6) (by decide) hdet hα₁ hα₂ hβ₁ hβ₂ hαβ
    hH_le hH_eq hC_le hHv (by dsimp [M, N, M']; ring_nf; rfl)

/-- The Minkowski plane whose unit ball is the canonical regular `12`-gon
`(Polygon.regular (2 * 6) 0 2 0).hull ℝ` admits a regular proper `6`-coloring. -/
theorem exists_regularColoring_twelve_gon :
    ∃ c : (unitDistGraph
        (MinkowskiNormedSpace ((regular (2 * 6) 0 2 0).hull ℝ)
          (isCenteredSymmetricConvexBody_hull_regular (k := 6) (by decide) two_pos 0))).Coloring
        (Fin 6),
      IsRegularColoring
        (c : MinkowskiNormedSpace ((regular (2 * 6) 0 2 0).hull ℝ)
            (isCenteredSymmetricConvexBody_hull_regular (k := 6) (by decide) two_pos 0) →
          Fin 6) := by
  let A₁ := (1 - (1 / 2 : ℝ)) • regHalfVertex 6 2 + (1 / 2 : ℝ) • regHalfVertex 6 3
  let A₂ := regHalfVertex 6 0
  let A₃ := regHalfVertex 6 11
  let e₁ := A₁ - A₃
  let e₂ := A₂ + A₃
  let α := hexCoordS e₁ e₂ A₃
  let β := hexCoordT e₁ e₂ A₃
  have hA₁ : A₁ = !₂[1 / 4, (2 + Real.sqrt 3) / 4] := by
    ext i; rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl
    · simp [A₁, regHalfVertex_six_2, regHalfVertex_six_3]; ring
    · simp [A₁, regHalfVertex_six_2, regHalfVertex_six_3]; ring
  have hA₂ : A₂ = !₂[1, 0] := regHalfVertex_six_0
  have hA₃ : A₃ = !₂[Real.sqrt 3 / 2, -(1 / 2)] := regHalfVertex_six_11
  have he₁ : e₁ = !₂[(1 - 2 * Real.sqrt 3) / 4, (4 + Real.sqrt 3) / 4] := by
    ext i; rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl
    · simp [e₁, hA₁, hA₃]; ring
    · simp [e₁, hA₁, hA₃]; ring
  have he₂ : e₂ = !₂[(2 + Real.sqrt 3) / 2, -(1 / 2)] := by
    ext i; rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl
    · simp [e₂, hA₂, hA₃]; ring
    · simp [e₂, hA₂, hA₃]
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hdet_eq : hexDet e₁ e₂ = -((3 + Real.sqrt 3) / 2) := by
    rw [hexDet_def, he₁, he₂]; norm_num; nlinarith [hsq3]
  have hs_eq : A₃ 0 * e₂ 1 - A₃ 1 * e₂ 0 = 1 / 2 := by
    rw [hA₃, he₂]; norm_num; ring
  have ht_eq : e₁ 0 * A₃ 1 - e₁ 1 * A₃ 0 = -((2 + Real.sqrt 3) / 4) := by
    rw [hA₃, he₁]; norm_num; nlinarith [hsq3]
  obtain ⟨hdet, hα₁, hα₂, hβ₁, hβ₂, hαβ⟩ :=
    hex_param_bounds_of_neg_det (e₁ := e₁) (e₂ := e₂) (A₃ := A₃)
      (by linarith [hdet_eq, hsqrt3_pos]) (by linarith [hs_eq])
      (by linarith [hs_eq, hdet_eq, hsqrt3_pos]) (by linarith [ht_eq, hsqrt3_pos])
      (by linarith [ht_eq, hdet_eq, hsqrt3_pos]) (by linarith [hs_eq, ht_eq, hdet_eq, hsqrt3_pos])
  have ha₃ : A₃ = α • e₁ + β • e₂ := (hexCoordS_smul_add_hexCoordT_smul hdet A₃).symm
  have hv_eq : hexVertex e₁ e₂ α β = ![A₁, A₂, A₃, -A₁, -A₂, -A₃] :=
    hexVertex_of_triple rfl rfl ha₃
  have hK := body_half_smul
    (isCenteredSymmetricConvexBody_hull_regular (k := 6) (by decide) two_pos 0)
  have hv_mem : ∀ i : Fin 6,
      hexVertex e₁ e₂ α β i ∈ (1 / 2 : ℝ) • (regular (2 * 6) 0 2 0).hull ℝ := by
    have hm1 : A₁ ∈ (1 / 2 : ℝ) • (regular (2 * 6) 0 2 0).hull ℝ :=
      hK.convex (regHalfVertex_mem_half_hull (by decide) 2)
        (regHalfVertex_mem_half_hull (by decide) 3) (by norm_num) (by norm_num) (by ring)
    have hm2 : A₂ ∈ (1 / 2 : ℝ) • (regular (2 * 6) 0 2 0).hull ℝ :=
      regHalfVertex_mem_half_hull (by decide) 0
    have hm3 : A₃ ∈ (1 / 2 : ℝ) • (regular (2 * 6) 0 2 0).hull ℝ :=
      regHalfVertex_mem_half_hull (by decide) 11
    intro i; rw [hv_eq]; fin_cases i
    exacts [hm1, hm2, hm3, hK.neg_mem hm1, hK.neg_mem hm2, hK.neg_mem hm3]
  have hn1 : ‖(3 : ℝ) • e₁‖ ^ 2 = (288 + 36 * Real.sqrt 3) / 16 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.smul_apply, smul_eq_mul, he₁, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [hsq3]
  have hn2 : ‖(2 : ℝ) • e₂‖ ^ 2 = 8 + 4 * Real.sqrt 3 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.smul_apply, smul_eq_mul, he₂, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [hsq3]
  have hd_sub : (hexDet ((3 : ℝ) • e₁) ((2 : ℝ) • e₂)) ^ 2 = 108 + 54 * Real.sqrt 3 := by
    rw [hexDet_smul_left, hexDet_smul_right, hdet_eq]
    nlinarith [hsq3]
  obtain ⟨hs3_lo, hs3_hi⟩ := sqrt3_bounds
  have hlat1 : 16 * ‖(3 : ℝ) • e₁‖ ^ 2 < 4 * (hexDet ((3 : ℝ) • e₁) ((2 : ℝ) • e₂)) ^ 2 := by
    rw [hn1, hd_sub]; linarith [hs3_lo, hs3_hi]
  have hlat2 : 16 * ‖(2 : ℝ) • e₂‖ ^ 2 < 4 * (hexDet ((3 : ℝ) • e₁) ((2 : ℝ) • e₂)) ^ 2 := by
    rw [hn2, hd_sub]; linarith [hs3_lo, hs3_hi]
  have hn1_gt : 16 < ‖(3 : ℝ) • e₁‖ ^ 2 := by linarith [hn1, hs3_lo]
  have hn1m1 : 16 < ‖(3 : ℝ) • e₁ - (2 : ℝ) • e₂‖ ^ 2 := by
    have hsub : (3 : ℝ) • e₁ - (2 : ℝ) • e₂ =
        !₂[-(5 + 10 * Real.sqrt 3) / 4, (16 + 3 * Real.sqrt 3) / 4] := by
      ext i; rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl
      · simp [he₁, he₂]; ring
      · simp [he₁, he₂]; ring
    rw [hsub, norm_sq_two_vec]
    exact twelve_gon_norm1m1_gt_16
  have h11 := twelve_gon_h11 A₁ A₂ A₃ e₁ e₂ α β hA₁ hA₂ hA₃ he₁ he₂
    hdet hα₁ hα₂ hβ₁ hβ₂ hαβ hv_eq
  exact exists_regularColoring_six_of_triple (k := 6) (by decide) (a := 2) (b := 3) (by decide)
    (by decide) (by decide) (t := 1 / 2) (by norm_num) (by norm_num)
    hdet hα₁ hα₂ hβ₁ hβ₂ hαβ hlat1 hlat2
    (disjoint_of_norm_sq_gt_sixteen (k := 6) (by decide) hdet hα₁ hα₂ hβ₁ hβ₂ hαβ hv_mem hn1_gt)
    h11
    (disjoint_of_norm_sq_gt_sixteen (k := 6) (by decide) hdet hα₁ hα₂ hβ₁ hβ₂ hαβ hv_mem hn1m1)

end TwelveGon

end Papers.arxiv_2301_13695
