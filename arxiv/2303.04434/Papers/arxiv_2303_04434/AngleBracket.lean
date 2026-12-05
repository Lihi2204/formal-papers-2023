module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleš Vavpetič, Emil Žagar, "Optimal
   approximation of spherical squares by tensor product quadratic B\'ezier patches",
   arXiv:2303.04434 (v1), https://arxiv.org/abs/2303.04434. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04434.AngleMinimax
import Mathlib.Topology.Order.IntermediateValue

/-!
# Optimal Parameter Bracket and Existence on the Angle Set

This module formalizes the bracket endpoints `α_l`, `α_r`, the polynomial certificates showing
sign change of the equioscillation defect across `(α_l, α_r)`, and the uniqueness and existence
of an optimal parameter pair `(α*, β*)` on `∠ = {(u, v) ∈ [-1, 1]^2 | u = v ∨ v = -1}` from
Section 3 (`sec:main_result`, lines 592–627) of `arXiv:2303.04434v1`.

## Main declarations

* `Papers.«arxiv-2303.04434».alphaLeft` and `Papers.«arxiv-2303.04434».alphaRight`: bracket
  endpoints `α_l = (1 - a^4 / 5) / (2(1 - a^2))` and `α_r = (1 + a^4 / 5) / (2(1 - a^2))`.
* `Papers.«arxiv-2303.04434».optimal_angle_bracket_classification`: existence of a center-matched
  equioscillating pair `(α*, β_0(α*))` with `α* ∈ (α_l, α_r)` that strictly minimizes
  `angleMaxSimplifiedError` over all `(α, β) ∈ (0, ∞)^2`.
* `Papers.«arxiv-2303.04434».exists_optimal_angle_pair` and
  `Papers.«arxiv-2303.04434».optimal_angle_pair_mem_bracket`: existence of an optimal pair on
  `∠` and characterization `β* = β_0(α*)`, `α* ∈ (α_l, α_r)`.

## Source correspondence

* Section 3 (bracket `(α_l, α_r)` and existence/uniqueness on `∠`, lines 592–627) of
  `arXiv:2303.04434v1`.
-/

public section

namespace Papers.arxiv_2303_04434

/-! ### Bracket `(α_l, α_r)` and Polynomial Certificates -/

/-- Left endpoint `α_l = (1 - a^4 / 5) / (2(1 - a^2))` of the optimal parameter bracket. -/
noncomputable def alphaLeft (a : ℝ) : ℝ :=
  (1 - a ^ 4 / 5) / (2 * (1 - a ^ 2))

lemma alphaLeft_def :
    alphaLeft = fun a ↦ (1 - a ^ 4 / 5) / (2 * (1 - a ^ 2)) := by
  unfold alphaLeft
  rfl

lemma alphaLeft_apply (a : ℝ) :
    alphaLeft a = (1 - a ^ 4 / 5) / (2 * (1 - a ^ 2)) := by
  unfold alphaLeft
  rfl

/-- Right endpoint `α_r = (1 + a^4 / 5) / (2(1 - a^2))` of the optimal parameter bracket. -/
noncomputable def alphaRight (a : ℝ) : ℝ :=
  (1 + a ^ 4 / 5) / (2 * (1 - a ^ 2))

lemma alphaRight_def :
    alphaRight = fun a ↦ (1 + a ^ 4 / 5) / (2 * (1 - a ^ 2)) := by
  unfold alphaRight
  rfl

lemma alphaRight_apply (a : ℝ) :
    alphaRight a = (1 + a ^ 4 / 5) / (2 * (1 - a ^ 2)) := by
  unfold alphaRight
  rfl

lemma half_lt_alphaLeft {a : ℝ} (ha : IsAdmissibleSquareParam a) :
    1 / 2 < alphaLeft a := by
  rw [alphaLeft_apply]; have ha1 : 0 < 1 - a ^ 2 := ha.one_sub_sq_pos
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha.pos; nlinarith [ha.sq_le_half]

lemma alphaLeft_lt_alphaRight {a : ℝ} (ha : IsAdmissibleSquareParam a) :
    alphaLeft a < alphaRight a := by
  rw [alphaLeft_apply, alphaRight_apply]; have ha1 : 0 < 1 - a ^ 2 := ha.one_sub_sq_pos
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [pow_pos ha.pos 4]

lemma alphaRight_lt_three_halves {a : ℝ} (ha : IsAdmissibleSquareParam a) :
    alphaRight a < 3 / 2 := by
  rw [alphaRight_apply]; have ha1 : 0 < 1 - a ^ 2 := ha.one_sub_sq_pos
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  have ha2 : a ^ 2 ≤ 1 / 2 := ha.sq_le_half; nlinarith [sq_nonneg (a ^ 2)]

lemma sideError_alphaLeft_zero_pos {a : ℝ} (ha : IsAdmissibleSquareParam a) :
    0 < sideError a (alphaLeft a) 0 := by
  have h1a : 1 - a ^ 2 ≠ 0 := ha.one_sub_sq_pos.ne'
  have hid : sideError a (alphaLeft a) 0 =
      a ^ 4 * (5 + 10 * a ^ 2 + a ^ 4) / (100 * (1 - a ^ 2)) := by
    rw [sideError_apply, alphaLeft_apply]; field_simp; ring
  rw [hid]; have ha0 : 0 < a := ha.pos; have ha1 : 0 < 1 - a ^ 2 := ha.one_sub_sq_pos; positivity

lemma sideError_alphaRight_zero_pos {a : ℝ} (ha : IsAdmissibleSquareParam a) :
    0 < sideError a (alphaRight a) 0 := by
  have h1a : 1 - a ^ 2 ≠ 0 := ha.one_sub_sq_pos.ne'
  have hid : sideError a (alphaRight a) 0 =
      a ^ 4 * (45 - 10 * a ^ 2 + a ^ 4) / (100 * (1 - a ^ 2)) := by
    rw [sideError_apply, alphaRight_apply]; field_simp; ring
  rw [hid]; have ha0 : 0 < a := ha.pos; have ha1 : 0 < 1 - a ^ 2 := ha.one_sub_sq_pos
  have h45 : 0 ≤ 45 - 10 * a ^ 2 := by linarith [ha.sq_le_half]
  positivity

private def P_alphaLeft (x : ℝ) : ℝ :=
  let y := 1 - 2 * x
  2028600 * y ^ 4 + 13803300 * x * y ^ 3 + 34512660 * x ^ 2 * y ^ 2
    + 37529100 * x ^ 3 * y + 14988708 * x ^ 4

private def Q_alphaLeft (x : ℝ) : ℝ :=
  let y := 1 - 2 * x
  2028600 * y ^ 5 + 14817600 * x * y ^ 4 + 41415455 * x ^ 2 * y ^ 3
    + 53704805 * x ^ 3 * y ^ 2 + 30526277 * x ^ 4 * y + 5476151 * x ^ 5

private lemma poly_id_alphaLeft (a s1 s2 : ℝ) (ha1 : 1 - a ^ 2 ≠ 0) :
    let α := (1 - a ^ 4 / 5) / (2 * (1 - a ^ 2))
    let β := 2 * (1 + 2 * α) * s1 - (1 + 4 * α) * s2
    let u : ℝ := 3 / 4
    (2 * (a * u * (1 + u ^ 2 + 2 * α * (1 - u ^ 2)) / 2) ^ 2
      + ((s2 * (1 + u ^ 2) ^ 2 + 4 * α * s2 * (1 - u ^ 4) + β * (1 - u ^ 2) ^ 2) / 4) ^ 2 - 1)
    + (((s2 + 4 * α * s2 + β) / 4) ^ 2 - 1) =
      (P_alphaLeft (a ^ 2) * s1 * s2 - Q_alphaLeft (a ^ 2)) / (6553600 * (1 - a ^ 2) ^ 2)
      + ((4284900 - 5961600 * a ^ 2 + 1551960 * a ^ 4 + 362880 * a ^ 6 + 15876 * a ^ 8) *
          (s2 ^ 2 - (1 - 2 * a ^ 2))
        + (6793700 - 6793700 * a ^ 2 + 339685 * a ^ 4 + 679370 * a ^ 6 + 67937 * a ^ 8) *
          (s1 ^ 2 - (1 - a ^ 2))) / (6553600 * (1 - a ^ 2) ^ 2) := by
  dsimp only [P_alphaLeft, Q_alphaLeft]; field_simp; ring

private lemma poly_id_eta_alphaLeft (x : ℝ) :
    let y := 1 - 2 * x
    let η := 1033449984000 * y ^ 8 + 9650307744000 * x * y ^ 7
      + 37616758528225 * x ^ 2 * y ^ 6 + 83055891992150 * x ^ 3 * y ^ 5
      + 127733097043935 * x ^ 4 * y ^ 4 + 164350922247220 * x ^ 5 * y ^ 3
      + 170358020376975 * x ^ 6 * y ^ 2 + 109671637130390 * x ^ 7 * y
      + 29988229774801 * x ^ 8
    Q_alphaLeft x ^ 2 - P_alphaLeft x ^ 2 * (1 - x) * (1 - 2 * x) = x ^ 2 * η := by
  dsimp only [P_alphaLeft, Q_alphaLeft]; ring

private lemma centerMatchedDiag_alphaLeft_three_quarters_add_zero_neg {a : ℝ}
    (ha : IsAdmissibleSquareParam a) :
    diagonalError a (alphaLeft a) (equalCenterBeta a (alphaLeft a)) (3 / 4) +
      diagonalError a (alphaLeft a) (equalCenterBeta a (alphaLeft a)) 0 < 0 := by
  have ha0 : 0 < a := ha.pos; have ha1 : 0 < 1 - a ^ 2 := ha.one_sub_sq_pos
  let s1 := Real.sqrt (1 - a ^ 2); let s2 := Real.sqrt (1 - 2 * a ^ 2)
  have hs1_sq : s1 ^ 2 = 1 - a ^ 2 := Real.sq_sqrt ha.one_sub_sq_nonneg
  have hs2_sq : s2 ^ 2 = 1 - 2 * a ^ 2 := Real.sq_sqrt ha.one_sub_two_sq_nonneg
  let x := a ^ 2; let y := 1 - 2 * x
  have hx_pos : 0 < x := sq_pos_of_pos ha0; have hy_nonneg : 0 ≤ y := ha.one_sub_two_sq_nonneg
  have hP_pos : 0 < P_alphaLeft x := by dsimp only [P_alphaLeft]; positivity
  have hQ_pos : 0 < Q_alphaLeft x := by dsimp only [Q_alphaLeft]; positivity
  have hid := poly_id_alphaLeft a s1 s2 ha1.ne'
  dsimp only at hid; rw [hs2_sq, hs1_sq, sub_self, sub_self] at hid
  simp only [mul_zero, add_zero, zero_div] at hid
  have hsum_eq : diagonalError a (alphaLeft a) (equalCenterBeta a (alphaLeft a)) (3 / 4) +
      diagonalError a (alphaLeft a) (equalCenterBeta a (alphaLeft a)) 0 =
      (P_alphaLeft x * s1 * s2 - Q_alphaLeft x) / (6553600 * (1 - a ^ 2) ^ 2) := by
    rw [diagonalError_apply, diagonalError_apply, equalCenterBeta_apply, alphaLeft_apply]
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0),
      mul_zero, zero_mul, zero_div, add_zero, zero_add, sub_zero, one_pow, mul_one]
    dsimp only [s1, s2, x] at hid; exact hid
  rw [hsum_eq, div_neg_iff]
  right; refine ⟨?_, by positivity⟩
  have hs1_nonneg : 0 ≤ s1 := Real.sqrt_nonneg _; have hs2_nonneg : 0 ≤ s2 := Real.sqrt_nonneg _
  have hdenom_pos : 0 < P_alphaLeft x * s1 * s2 + Q_alphaLeft x := by
    have : 0 ≤ P_alphaLeft x * s1 * s2 := by positivity
    linarith
  have hdiff :
      (P_alphaLeft x * s1 * s2 - Q_alphaLeft x) * (P_alphaLeft x * s1 * s2 + Q_alphaLeft x) =
      -(Q_alphaLeft x ^ 2 - P_alphaLeft x ^ 2 * (1 - x) * (1 - 2 * x))
      + P_alphaLeft x ^ 2 *
        (s1 ^ 2 * (s2 ^ 2 - (1 - 2 * a ^ 2)) + (1 - 2 * a ^ 2) * (s1 ^ 2 - (1 - a ^ 2))) := by
    dsimp only [x]; ring
  rw [hs2_sq, hs1_sq, sub_self, sub_self] at hdiff
  have heta := poly_id_eta_alphaLeft x; dsimp only at heta
  have heta_pos : 0 < x ^ 2 * (1033449984000 * y ^ 8 + 9650307744000 * x * y ^ 7
      + 37616758528225 * x ^ 2 * y ^ 6 + 83055891992150 * x ^ 3 * y ^ 5
      + 127733097043935 * x ^ 4 * y ^ 4 + 164350922247220 * x ^ 5 * y ^ 3
      + 170358020376975 * x ^ 6 * y ^ 2 + 109671637130390 * x ^ 7 * y
      + 29988229774801 * x ^ 8) := by positivity
  have hprod_neg : (P_alphaLeft x * s1 * s2 - Q_alphaLeft x) *
      (P_alphaLeft x * s1 * s2 + Q_alphaLeft x) < 0 := by linarith
  rcases le_or_gt 0 (P_alphaLeft x * s1 * s2 - Q_alphaLeft x) with hge | hlt
  · exfalso; have := mul_nonneg hge (le_of_lt hdenom_pos); linarith
  · exact hlt

private def R_alphaRight (x w : ℝ) : ℝ :=
  let v := 1 - w; let y := 1 - 2 * x
  (90 * y ^ 4 + 610 * x * y ^ 3 + 1522 * x ^ 2 * y ^ 2 + 1646 * x ^ 3 * y + 644 * x ^ 4) * v ^ 4
  + (-40 * y ^ 4 - 360 * x * y ^ 3 - 1292 * x ^ 2 * y ^ 2 - 2096 * x ^ 3 * y - 1268 * x ^ 4) *
    w * v ^ 3
  + (220 * y ^ 4 + 1460 * x * y ^ 3 + 3480 * x ^ 2 * y ^ 2 + 3448 * x ^ 3 * y + 1136 * x ^ 4) *
    w ^ 2 * v ^ 2
  + (220 * y ^ 4 + 1460 * x * y ^ 3 + 3564 * x ^ 2 * y ^ 2 + 3772 * x ^ 3 * y + 1448 * x ^ 4) *
    w ^ 3 * v
  + (45 * y ^ 4 + 305 * x * y ^ 3 + 761 * x ^ 2 * y ^ 2 + 823 * x ^ 3 * y + 322 * x ^ 4) * w ^ 4

private lemma poly_id_alphaRight (a u s1 s2 : ℝ) (ha1 : 1 - a ^ 2 ≠ 0) :
    let α := (1 + a ^ 4 / 5) / (2 * (1 - a ^ 2))
    let β := 2 * (1 + 2 * α) * s1 - (1 + 4 * α) * s2
    let ζ := 4 * (10 - 5 * a ^ 2 + a ^ 4) * u ^ 2 * (1 - u ^ 2) ^ 2 *
      (5 * (2 - a ^ 2 - u ^ 2) + a ^ 4 * (1 - u ^ 2))
    let C22 := 400 * u ^ 4 - 400 * u ^ 6 + 100 * u ^ 8 - 400 * a ^ 2 * u ^ 4
      + 200 * a ^ 2 * u ^ 6 + 180 * a ^ 4 * u ^ 4 - 120 * a ^ 4 * u ^ 6 + 40 * a ^ 4 * u ^ 8
      - 40 * a ^ 6 * u ^ 4 + 40 * a ^ 6 * u ^ 6 + 4 * a ^ 8 * u ^ 4 - 8 * a ^ 8 * u ^ 6
      + 4 * a ^ 8 * u ^ 8
    let C12 := 200 - 400 * u ^ 2 + 600 * u ^ 4 - 400 * u ^ 6 + 100 * u ^ 8
      - 200 * a ^ 2 + 400 * a ^ 2 * u ^ 2 - 600 * a ^ 2 * u ^ 4 + 400 * a ^ 2 * u ^ 6
      - 100 * a ^ 2 * u ^ 8 + 90 * a ^ 4 - 180 * a ^ 4 * u ^ 2 + 270 * a ^ 4 * u ^ 4
      - 180 * a ^ 4 * u ^ 6 + 45 * a ^ 4 * u ^ 8 - 20 * a ^ 6 + 40 * a ^ 6 * u ^ 2
      - 60 * a ^ 6 * u ^ 4 + 40 * a ^ 6 * u ^ 6 - 10 * a ^ 6 * u ^ 8 + 2 * a ^ 8
      - 4 * a ^ 8 * u ^ 2 + 6 * a ^ 8 * u ^ 4 - 4 * a ^ 8 * u ^ 6 + a ^ 8 * u ^ 8
    (2 * (a * u * (1 + u ^ 2 + 2 * α * (1 - u ^ 2)) / 2) ^ 2
      + ((s2 * (1 + u ^ 2) ^ 2 + 4 * α * s2 * (1 - u ^ 4) + β * (1 - u ^ 2) ^ 2) / 4) ^ 2 - 1)
    + (((s2 + 4 * α * s2 + β) / 4) ^ 2 - 1) =
      (ζ * (s1 * s2 - (1 - 3 / 2 * a ^ 2 - a ^ 4)) + a ^ 4 * R_alphaRight (a ^ 2) (u ^ 2)) /
        (100 * (1 - a ^ 2) ^ 2)
      + (C22 * (s2 ^ 2 - (1 - 2 * a ^ 2)) + C12 * (s1 ^ 2 - (1 - a ^ 2))) /
        (100 * (1 - a ^ 2) ^ 2) := by
  dsimp only [R_alphaRight]; field_simp; ring

private lemma quad_pos_of_disc_neg {A B C v w : ℝ} (hA : 0 < A) (hdisc : B ^ 2 < 4 * A * C)
    (hvw : v ≠ 0 ∨ w ≠ 0) :
    0 < A * v ^ 2 + B * w * v + C * w ^ 2 := by
  have hid : 4 * A * (A * v ^ 2 + B * w * v + C * w ^ 2) =
      (2 * A * v + B * w) ^ 2 + (4 * A * C - B ^ 2) * w ^ 2 := by ring
  have hpos : 0 < 4 * A * (A * v ^ 2 + B * w * v + C * w ^ 2) := by
    rw [hid]
    rcases eq_or_ne w 0 with rfl | hw
    · have hv : v ≠ 0 := hvw.resolve_right (not_not.mpr rfl)
      have : (2 * A * v + B * 0) ^ 2 + (4 * A * C - B ^ 2) * 0 ^ 2 = (2 * A * v) ^ 2 := by ring
      rw [this]; positivity
    · have : 0 < (4 * A * C - B ^ 2) * w ^ 2 := by
        have : 0 < 4 * A * C - B ^ 2 := by linarith
        positivity
      have : 0 ≤ (2 * A * v + B * w) ^ 2 := sq_nonneg _
      linarith
  nlinarith

private lemma alphaRight_R_pos {x w : ℝ} (hx : 0 < x) (hy : 0 ≤ 1 - 2 * x)
    (hw : 0 ≤ w) (hv : 0 ≤ 1 - w) : 0 < R_alphaRight x w := by
  dsimp only [R_alphaRight]; set v := 1 - w; set y := 1 - 2 * x
  have hvw : v ≠ 0 ∨ w ≠ 0 := by
    by_cases hw0 : w = 0
    · left; dsimp only [v]; linarith
    · right; exact hw0
  have hq0 := quad_pos_of_disc_neg (A := 90) (B := -40) (C := 220)
    (by norm_num) (by norm_num) hvw
  have hq1 := quad_pos_of_disc_neg (A := 610) (B := -360) (C := 1460)
    (by norm_num) (by norm_num) hvw
  have hq2 := quad_pos_of_disc_neg (A := 1522) (B := -1292) (C := 3480)
    (by norm_num) (by norm_num) hvw
  have hq3 := quad_pos_of_disc_neg (A := 1646) (B := -2096) (C := 3448)
    (by norm_num) (by norm_num) hvw
  have hq4 := quad_pos_of_disc_neg (A := 644) (B := -1268) (C := 1136)
    (by norm_num) (by norm_num) hvw
  have hsplit :
      (90 * y ^ 4 + 610 * x * y ^ 3 + 1522 * x ^ 2 * y ^ 2 + 1646 * x ^ 3 * y + 644 * x ^ 4) * v ^ 4
      + (-40 * y ^ 4 - 360 * x * y ^ 3 - 1292 * x ^ 2 * y ^ 2 - 2096 * x ^ 3 * y - 1268 * x ^ 4) *
        w * v ^ 3
      + (220 * y ^ 4 + 1460 * x * y ^ 3 + 3480 * x ^ 2 * y ^ 2 + 3448 * x ^ 3 * y + 1136 * x ^ 4) *
        w ^ 2 * v ^ 2
      + (220 * y ^ 4 + 1460 * x * y ^ 3 + 3564 * x ^ 2 * y ^ 2 + 3772 * x ^ 3 * y + 1448 * x ^ 4) *
        w ^ 3 * v
      + (45 * y ^ 4 + 305 * x * y ^ 3 + 761 * x ^ 2 * y ^ 2 + 823 * x ^ 3 * y + 322 * x ^ 4) *
        w ^ 4 =
      v ^ 2 * (y ^ 4 * (90 * v ^ 2 + (-40) * w * v + 220 * w ^ 2)
        + x * y ^ 3 * (610 * v ^ 2 + (-360) * w * v + 1460 * w ^ 2)
        + x ^ 2 * y ^ 2 * (1522 * v ^ 2 + (-1292) * w * v + 3480 * w ^ 2)
        + x ^ 3 * y * (1646 * v ^ 2 + (-2096) * w * v + 3448 * w ^ 2)
        + x ^ 4 * (644 * v ^ 2 + (-1268) * w * v + 1136 * w ^ 2))
      + (220 * y ^ 4 + 1460 * x * y ^ 3 + 3564 * x ^ 2 * y ^ 2 + 3772 * x ^ 3 * y + 1448 * x ^ 4) *
        w ^ 3 * v
      + (45 * y ^ 4 + 305 * x * y ^ 3 + 761 * x ^ 2 * y ^ 2 + 823 * x ^ 3 * y + 322 * x ^ 4) *
        w ^ 4 := by
    ring
  rw [hsplit]
  have h1 : 0 ≤ v ^ 2 * (y ^ 4 * (90 * v ^ 2 + (-40) * w * v + 220 * w ^ 2)
      + x * y ^ 3 * (610 * v ^ 2 + (-360) * w * v + 1460 * w ^ 2)
      + x ^ 2 * y ^ 2 * (1522 * v ^ 2 + (-1292) * w * v + 3480 * w ^ 2)
      + x ^ 3 * y * (1646 * v ^ 2 + (-2096) * w * v + 3448 * w ^ 2)
      + x ^ 4 * (644 * v ^ 2 + (-1268) * w * v + 1136 * w ^ 2)) := by positivity
  have h2 : 0 ≤
      (220 * y ^ 4 + 1460 * x * y ^ 3 + 3564 * x ^ 2 * y ^ 2 + 3772 * x ^ 3 * y + 1448 * x ^ 4) *
        w ^ 3 * v := by positivity
  have h3 : 0 ≤
      (45 * y ^ 4 + 305 * x * y ^ 3 + 761 * x ^ 2 * y ^ 2 + 823 * x ^ 3 * y + 322 * x ^ 4) *
        w ^ 4 := by positivity
  rcases eq_or_lt_of_le hv with hv0 | hv_pos
  · have hw1 : w = 1 := by dsimp only [v] at hv0; linarith
    have : 0 <
        (45 * y ^ 4 + 305 * x * y ^ 3 + 761 * x ^ 2 * y ^ 2 + 823 * x ^ 3 * y + 322 * x ^ 4) *
          w ^ 4 := by rw [hw1]; positivity
    linarith
  · have hpos1 : 0 < v ^ 2 * (y ^ 4 * (90 * v ^ 2 + (-40) * w * v + 220 * w ^ 2)
        + x * y ^ 3 * (610 * v ^ 2 + (-360) * w * v + 1460 * w ^ 2)
        + x ^ 2 * y ^ 2 * (1522 * v ^ 2 + (-1292) * w * v + 3480 * w ^ 2)
        + x ^ 3 * y * (1646 * v ^ 2 + (-2096) * w * v + 3448 * w ^ 2)
        + x ^ 4 * (644 * v ^ 2 + (-1268) * w * v + 1136 * w ^ 2)) := by positivity
    linarith

private lemma centerMatchedDiag_alphaRight_add_zero_pos {a : ℝ}
    (ha : IsAdmissibleSquareParam a) {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    0 < diagonalError a (alphaRight a) (equalCenterBeta a (alphaRight a)) u +
      diagonalError a (alphaRight a) (equalCenterBeta a (alphaRight a)) 0 := by
  have ha0 : 0 < a := ha.pos; have ha1 : 0 < 1 - a ^ 2 := ha.one_sub_sq_pos
  let s1 := Real.sqrt (1 - a ^ 2); let s2 := Real.sqrt (1 - 2 * a ^ 2)
  have hs1_sq : s1 ^ 2 = 1 - a ^ 2 := Real.sq_sqrt ha.one_sub_sq_nonneg
  have hs2_sq : s2 ^ 2 = 1 - 2 * a ^ 2 := Real.sq_sqrt ha.one_sub_two_sq_nonneg
  have hid := poly_id_alphaRight a u s1 s2 ha1.ne'
  dsimp only at hid; rw [hs2_sq, hs1_sq, sub_self, sub_self] at hid
  simp only [mul_zero, add_zero, zero_div] at hid
  have hsum_eq : diagonalError a (alphaRight a) (equalCenterBeta a (alphaRight a)) u +
      diagonalError a (alphaRight a) (equalCenterBeta a (alphaRight a)) 0 =
      (4 * (10 - 5 * a ^ 2 + a ^ 4) * u ^ 2 * (1 - u ^ 2) ^ 2 *
          (5 * (2 - a ^ 2 - u ^ 2) + a ^ 4 * (1 - u ^ 2)) *
          (s1 * s2 - (1 - 3 / 2 * a ^ 2 - a ^ 4)) +
        a ^ 4 * R_alphaRight (a ^ 2) (u ^ 2)) / (100 * (1 - a ^ 2) ^ 2) := by
    rw [diagonalError_apply, diagonalError_apply, equalCenterBeta_apply, alphaRight_apply]
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0),
      mul_zero, zero_mul, zero_div, add_zero, zero_add, sub_zero, one_pow, mul_one]
    dsimp only [s1, s2] at hid; exact hid
  rw [hsum_eq]
  have hw_nonneg : 0 ≤ u ^ 2 := sq_nonneg u
  have hv_nonneg : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have h1 : 0 ≤ 10 - 5 * a ^ 2 + a ^ 4 := by nlinarith [ha.sq_le_half]
  have h2 : 0 ≤ 2 - a ^ 2 - u ^ 2 := by nlinarith [ha.sq_le_half, hu.1, hu.2]
  have hrad : 0 ≤ s1 * s2 - (1 - 3 / 2 * a ^ 2 - a ^ 4) := by
    have hs1_nonneg : 0 ≤ s1 := Real.sqrt_nonneg _
    have hs2_nonneg : 0 ≤ s2 := Real.sqrt_nonneg _
    have hprod_nonneg : 0 ≤ s1 * s2 := mul_nonneg hs1_nonneg hs2_nonneg
    rcases le_or_gt (1 - 3 / 2 * a ^ 2 - a ^ 4) 0 with hle0 | hgt0
    · linarith
    · have hsq_diff : (s1 * s2) ^ 2 - (1 - 3 / 2 * a ^ 2 - a ^ 4) ^ 2 =
          a ^ 4 * ((1 - 2 * a ^ 2) + (3 - 4 * a ^ 2 - 4 * a ^ 4) / 4) := by
        have : (s1 * s2) ^ 2 = s1 ^ 2 * s2 ^ 2 := by ring
        rw [this, hs1_sq, hs2_sq]; ring
      have hpoly_nonneg : 0 ≤ (1 - 2 * a ^ 2) + (3 - 4 * a ^ 2 - 4 * a ^ 4) / 4 := by
        have : 0 ≤ 1 - 2 * a ^ 2 := ha.one_sub_two_sq_nonneg
        have : 0 ≤ 3 - 4 * a ^ 2 - 4 * a ^ 4 := by nlinarith [ha.sq_le_half]
        linarith
      have hsq_le : (1 - 3 / 2 * a ^ 2 - a ^ 4) ^ 2 ≤ (s1 * s2) ^ 2 := by
        have : 0 ≤ a ^ 4 * ((1 - 2 * a ^ 2) + (3 - 4 * a ^ 2 - 4 * a ^ 4) / 4) := by positivity
        linarith
      have hsum_pos : 0 < s1 * s2 + (1 - 3 / 2 * a ^ 2 - a ^ 4) := by linarith
      have hfac : 0 ≤ (s1 * s2 - (1 - 3 / 2 * a ^ 2 - a ^ 4)) *
          (s1 * s2 + (1 - 3 / 2 * a ^ 2 - a ^ 4)) := by
        have : (s1 * s2 - (1 - 3 / 2 * a ^ 2 - a ^ 4)) *
            (s1 * s2 + (1 - 3 / 2 * a ^ 2 - a ^ 4)) =
            (s1 * s2) ^ 2 - (1 - 3 / 2 * a ^ 2 - a ^ 4) ^ 2 := by ring
        linarith
      rcases le_or_gt 0 (s1 * s2 - (1 - 3 / 2 * a ^ 2 - a ^ 4)) with hge | hlt
      · exact hge
      · exfalso; have := mul_neg_of_neg_of_pos hlt hsum_pos; linarith
  have hterm1 : 0 ≤ 4 * (10 - 5 * a ^ 2 + a ^ 4) * u ^ 2 * (1 - u ^ 2) ^ 2 *
      (5 * (2 - a ^ 2 - u ^ 2) + a ^ 4 * (1 - u ^ 2)) *
      (s1 * s2 - (1 - 3 / 2 * a ^ 2 - a ^ 4)) := by positivity
  have hR := alphaRight_R_pos (sq_pos_of_pos ha0) ha.one_sub_two_sq_nonneg hw_nonneg hv_nonneg
  positivity

/-! ### Center-Matched Monotonicity and Bracket Existence -/

private lemma centerMatchedDiag_strictMono_nonneg {a t₁ t₂ u : ℝ}
    (ha : IsAdmissibleSquareParam a) (ht₁ : 0 ≤ t₁) (hlt : t₁ < t₂)
    (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    diagonalError a t₁ (equalCenterBeta a t₁) u <
      diagonalError a t₂ (equalCenterBeta a t₂) u := by
  let s1 := Real.sqrt (1 - a ^ 2); let s2 := Real.sqrt (1 - 2 * a ^ 2)
  have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr ha.one_sub_sq_pos
  have hs2_nonneg : 0 ≤ s2 := Real.sqrt_nonneg _
  have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
  have hdecomp : ∀ t : ℝ,
      s2 * (1 + u ^ 2) ^ 2 + 4 * t * s2 * (1 - u ^ 4) +
        equalCenterBeta a t * (1 - u ^ 2) ^ 2 =
      (4 * s2 * u ^ 2 + 2 * s1 * (1 - u ^ 2) ^ 2)
        + 4 * t * (1 - u ^ 2) * (s1 * (1 - u ^ 2) + 2 * s2 * u ^ 2) := by
    intro t; rw [equalCenterBeta_apply]; dsimp only [s1, s2]; ring
  have hB_pos : ∀ t ≥ 0, 0 < s2 * (1 + u ^ 2) ^ 2 + 4 * t * s2 * (1 - u ^ 4) +
      equalCenterBeta a t * (1 - u ^ 2) ^ 2 := by
    intro t ht; rw [hdecomp]; positivity
  have hB_lt : s2 * (1 + u ^ 2) ^ 2 + 4 * t₁ * s2 * (1 - u ^ 4) +
      equalCenterBeta a t₁ * (1 - u ^ 2) ^ 2 <
      s2 * (1 + u ^ 2) ^ 2 + 4 * t₂ * s2 * (1 - u ^ 4) +
      equalCenterBeta a t₂ * (1 - u ^ 2) ^ 2 := by
    rw [hdecomp t₁, hdecomp t₂]
    have hcoeff : 0 < 4 * (1 - u ^ 2) * (s1 * (1 - u ^ 2) + 2 * s2 * u ^ 2) := by
      have : 0 < s1 * (1 - u ^ 2) := by positivity
      have : 0 ≤ 2 * s2 * u ^ 2 := by positivity
      nlinarith
    nlinarith
  have hA_sq : 2 * (a * u * (1 + u ^ 2 + 2 * t₁ * (1 - u ^ 2)) / 2) ^ 2 ≤
      2 * (a * u * (1 + u ^ 2 + 2 * t₂ * (1 - u ^ 2)) / 2) ^ 2 := by
    have hrew : ∀ t : ℝ, 2 * (a * u * (1 + u ^ 2 + 2 * t * (1 - u ^ 2)) / 2) ^ 2 =
        (a ^ 2 * u ^ 2 / 2) * (1 + u ^ 2 + 2 * t * (1 - u ^ 2)) ^ 2 := fun t ↦ by ring
    rw [hrew t₁, hrew t₂]
    have hbase1 : 0 ≤ 1 + u ^ 2 + 2 * t₁ * (1 - u ^ 2) := by positivity
    have hbase_lt : 1 + u ^ 2 + 2 * t₁ * (1 - u ^ 2) ≤ 1 + u ^ 2 + 2 * t₂ * (1 - u ^ 2) := by
      nlinarith
    have hsq_le : (1 + u ^ 2 + 2 * t₁ * (1 - u ^ 2)) ^ 2 ≤
        (1 + u ^ 2 + 2 * t₂ * (1 - u ^ 2)) ^ 2 := by nlinarith
    have hcoeff : 0 ≤ a ^ 2 * u ^ 2 / 2 := by positivity
    nlinarith
  have hB_sq : ((s2 * (1 + u ^ 2) ^ 2 + 4 * t₁ * s2 * (1 - u ^ 4) +
      equalCenterBeta a t₁ * (1 - u ^ 2) ^ 2) / 4) ^ 2 <
      ((s2 * (1 + u ^ 2) ^ 2 + 4 * t₂ * s2 * (1 - u ^ 4) +
      equalCenterBeta a t₂ * (1 - u ^ 2) ^ 2) / 4) ^ 2 := by
    have h1 := hB_pos t₁ ht₁; have h2 := lt_trans h1 hB_lt; nlinarith
  rw [diagonalError_apply, diagonalError_apply]; dsimp only [s1, s2] at hA_sq hB_sq; linarith

private lemma centerMatchedDiag_mono_nonneg {a t₁ t₂ : ℝ} (ha : IsAdmissibleSquareParam a)
    (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    diagonalError a t₁ (equalCenterBeta a t₁) u ≤
      diagonalError a t₂ (equalCenterBeta a t₂) u := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact even_le_on_Icc (diagonalError_neg a t₁ _) (diagonalError_neg a t₂ _)
      (le_of_lt (centerMatchedDiag_strictMono_nonneg ha ht₁ hlt ⟨by norm_num, by norm_num⟩))
      (by rw [diagonalError_one ha, diagonalError_one ha])
      (fun v hv ↦ le_of_lt (centerMatchedDiag_strictMono_nonneg ha ht₁ hlt
        ⟨by linarith [hv.1], hv.2⟩)) u hu

private lemma sSup_centerMatchedDiag_eq_sideError_zero {a α : ℝ} (ha : IsAdmissibleSquareParam a)
    (hα : 0 < α) (hs0 : 0 ≤ sideError a α 0) :
    sSup ((diagonalError a α (equalCenterBeta a α)) '' Set.Icc (-1 : ℝ) 1) =
      sideError a α 0 := by
  have hβ : 0 < equalCenterBeta a α := equalCenterBeta_pos ha (le_of_lt hα)
  have heq : diagonalError a α (equalCenterBeta a α) 0 = sideError a α 0 :=
    (diagonalError_zero_eq_sideError_zero_iff ha (le_of_lt hα) hβ).mpr rfl
  refine le_antisymm ?_ ?_
  · refine csSup_le (unitIcc_nonempty.image _) ?_
    rintro _ ⟨u, hu, rfl⟩; exact (max_sideError_diagonalError_of_eq_nonneg ha hα hβ heq hs0 u hu).2
  · rw [← heq]
    exact apply_le_sSup (continuous_diagonalError a α (equalCenterBeta a α)) 0
      ⟨by norm_num, by norm_num⟩

private lemma exists_equioscillating_bracket_alpha {a : ℝ} (ha : IsAdmissibleSquareParam a) :
    ∃ αStar ∈ Set.Ioo (alphaLeft a) (alphaRight a),
      sInf ((diagonalError a αStar (equalCenterBeta a αStar)) '' Set.Icc (-1 : ℝ) 1) +
        sSup ((diagonalError a αStar (equalCenterBeta a αStar)) '' Set.Icc (-1 : ℝ) 1) = 0 := by
  have hlr : alphaLeft a < alphaRight a := alphaLeft_lt_alphaRight ha
  have hαl_pos : 0 < alphaLeft a := by linarith [half_lt_alphaLeft ha]
  have hαr_pos : 0 < alphaRight a := lt_trans hαl_pos hlr
  let φ : ℝ → ℝ := fun t ↦
    sInf ((diagonalError a t (equalCenterBeta a t)) '' Set.Icc (-1 : ℝ) 1) +
      sSup ((diagonalError a t (equalCenterBeta a t)) '' Set.Icc (-1 : ℝ) 1)
  have hunc : Continuous (fun q : ℝ × ℝ ↦ diagonalError a q.2 (equalCenterBeta a q.2) q.1) := by
    simp_rw [diagonalError_apply, equalCenterBeta_apply]; fun_prop
  have hcont : Continuous φ := (continuous_sInf_Icc hunc).add (continuous_sSup_Icc hunc)
  have hφ_l : φ (alphaLeft a) < 0 := by
    dsimp only [φ]
    have hM := sSup_centerMatchedDiag_eq_sideError_zero ha hαl_pos
      (le_of_lt (sideError_alphaLeft_zero_pos ha))
    have hd0 : diagonalError a (alphaLeft a) (equalCenterBeta a (alphaLeft a)) 0 =
        sideError a (alphaLeft a) 0 :=
      (diagonalError_zero_eq_sideError_zero_iff ha (le_of_lt hαl_pos)
        (equalCenterBeta_pos ha (le_of_lt hαl_pos))).mpr rfl
    have hm :=
      sInf_le_apply (continuous_diagonalError a (alphaLeft a) (equalCenterBeta a (alphaLeft a)))
        (3 / 4) ⟨by norm_num, by norm_num⟩
    have hneg := centerMatchedDiag_alphaLeft_three_quarters_add_zero_neg ha
    linarith
  have hφ_r : 0 < φ (alphaRight a) := by
    dsimp only [φ]
    have hM := sSup_centerMatchedDiag_eq_sideError_zero ha hαr_pos
      (le_of_lt (sideError_alphaRight_zero_pos ha))
    have hd0 : diagonalError a (alphaRight a) (equalCenterBeta a (alphaRight a)) 0 =
        sideError a (alphaRight a) 0 :=
      (diagonalError_zero_eq_sideError_zero_iff ha (le_of_lt hαr_pos)
        (equalCenterBeta_pos ha (le_of_lt hαr_pos))).mpr rfl
    obtain ⟨u₀, hu₀, hmin⟩ := exists_mem_Icc_eq_sInf
      (continuous_diagonalError a (alphaRight a) (equalCenterBeta a (alphaRight a)))
    have hpos := centerMatchedDiag_alphaRight_add_zero_pos ha hu₀
    linarith
  obtain ⟨αStar, hmem, hzero⟩ := intermediate_value_Icc (le_of_lt hlr) hcont.continuousOn
    ⟨le_of_lt hφ_l, le_of_lt hφ_r⟩
  refine ⟨αStar, ⟨?_, ?_⟩, hzero⟩
  · rcases eq_or_lt_of_le hmem.1 with rfl | hlt
    · linarith
    · exact hlt
  · rcases eq_or_lt_of_le hmem.2 with rfl | hlt
    · linarith
    · exact hlt

private lemma diagonalError_le_of_alpha_le_z_le {a α₁ β₁ α₂ β₂ u : ℝ}
    (ha : IsAdmissibleSquareParam a) (hα₁ : 0 < α₁) (hα12 : α₁ ≤ α₂)
    (hβ₁ : 0 < β₁)
    (hZ0 : Real.sqrt (1 - 2 * a ^ 2) * (1 + 4 * α₁) + β₁ ≤
      Real.sqrt (1 - 2 * a ^ 2) * (1 + 4 * α₂) + β₂)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    diagonalError a α₁ β₁ u ≤ diagonalError a α₂ β₂ u := by
  have _ := ha
  rw [diagonalError_apply, diagonalError_apply]
  have hs2 : 0 ≤ Real.sqrt (1 - 2 * a ^ 2) := Real.sqrt_nonneg _
  have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
  have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hA_sq : 2 * (a * u * (1 + u ^ 2 + 2 * α₁ * (1 - u ^ 2)) / 2) ^ 2 ≤
      2 * (a * u * (1 + u ^ 2 + 2 * α₂ * (1 - u ^ 2)) / 2) ^ 2 := by
    have hrew : ∀ t : ℝ, 2 * (a * u * (1 + u ^ 2 + 2 * t * (1 - u ^ 2)) / 2) ^ 2 =
        (a ^ 2 * u ^ 2 / 2) * (1 + u ^ 2 + 2 * t * (1 - u ^ 2)) ^ 2 := fun t ↦ by ring
    rw [hrew α₁, hrew α₂]
    have hb1 : 0 ≤ 1 + u ^ 2 + 2 * α₁ * (1 - u ^ 2) := by positivity
    have hb_le : 1 + u ^ 2 + 2 * α₁ * (1 - u ^ 2) ≤ 1 + u ^ 2 + 2 * α₂ * (1 - u ^ 2) := by
      nlinarith
    have hsq : (1 + u ^ 2 + 2 * α₁ * (1 - u ^ 2)) ^ 2 ≤
        (1 + u ^ 2 + 2 * α₂ * (1 - u ^ 2)) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  have hZ_id : ∀ t b : ℝ,
      Real.sqrt (1 - 2 * a ^ 2) * (1 + u ^ 2) ^ 2 +
        4 * t * Real.sqrt (1 - 2 * a ^ 2) * (1 - u ^ 4) + b * (1 - u ^ 2) ^ 2 =
      (Real.sqrt (1 - 2 * a ^ 2) * (1 + 4 * t) + b) * (1 - u ^ 2) ^ 2 +
        4 * Real.sqrt (1 - 2 * a ^ 2) * u ^ 2 * (1 + 2 * t * (1 - u ^ 2)) := fun t b ↦ by ring
  have hZ1_nonneg : 0 ≤ Real.sqrt (1 - 2 * a ^ 2) * (1 + u ^ 2) ^ 2 +
      4 * α₁ * Real.sqrt (1 - 2 * a ^ 2) * (1 - u ^ 4) + β₁ * (1 - u ^ 2) ^ 2 := by
    rw [hZ_id]; positivity
  have hZ_le : Real.sqrt (1 - 2 * a ^ 2) * (1 + u ^ 2) ^ 2 +
      4 * α₁ * Real.sqrt (1 - 2 * a ^ 2) * (1 - u ^ 4) + β₁ * (1 - u ^ 2) ^ 2 ≤
      Real.sqrt (1 - 2 * a ^ 2) * (1 + u ^ 2) ^ 2 +
      4 * α₂ * Real.sqrt (1 - 2 * a ^ 2) * (1 - u ^ 4) + β₂ * (1 - u ^ 2) ^ 2 := by
    rw [hZ_id α₁ β₁, hZ_id α₂ β₂]
    have ht1 : (Real.sqrt (1 - 2 * a ^ 2) * (1 + 4 * α₁) + β₁) * (1 - u ^ 2) ^ 2 ≤
        (Real.sqrt (1 - 2 * a ^ 2) * (1 + 4 * α₂) + β₂) * (1 - u ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_right hZ0 (sq_nonneg _)
    have ht2 : 4 * Real.sqrt (1 - 2 * a ^ 2) * u ^ 2 * (1 + 2 * α₁ * (1 - u ^ 2)) ≤
        4 * Real.sqrt (1 - 2 * a ^ 2) * u ^ 2 * (1 + 2 * α₂ * (1 - u ^ 2)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    linarith
  have hZ_sq :
      ((Real.sqrt (1 - 2 * a ^ 2) * (1 + u ^ 2) ^ 2 +
          4 * α₁ * Real.sqrt (1 - 2 * a ^ 2) * (1 - u ^ 4) + β₁ * (1 - u ^ 2) ^ 2) / 4) ^ 2 ≤
      ((Real.sqrt (1 - 2 * a ^ 2) * (1 + u ^ 2) ^ 2 +
          4 * α₂ * Real.sqrt (1 - 2 * a ^ 2) * (1 - u ^ 4) + β₂ * (1 - u ^ 2) ^ 2) / 4) ^ 2 := by
    gcongr
  linarith

private lemma diagonalError_lt_of_alpha_lt_z_le {a α₁ β₁ α₂ β₂ u : ℝ}
    (ha : IsAdmissibleSquareParam a) (hα₁ : 0 < α₁) (hα12 : α₁ < α₂)
    (hβ₁ : 0 < β₁)
    (hZ0 : Real.sqrt (1 - 2 * a ^ 2) * (1 + 4 * α₁) + β₁ ≤
      Real.sqrt (1 - 2 * a ^ 2) * (1 + 4 * α₂) + β₂)
    (hu : u ∈ Set.Ioo (-1 : ℝ) 1) (hu0 : u ≠ 0) :
    diagonalError a α₁ β₁ u < diagonalError a α₂ β₂ u := by
  rw [diagonalError_apply, diagonalError_apply]
  have ha0 : 0 < a := ha.pos
  have hs2 : 0 ≤ Real.sqrt (1 - 2 * a ^ 2) := Real.sqrt_nonneg _
  have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero hu0
  have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hA_lt : 2 * (a * u * (1 + u ^ 2 + 2 * α₁ * (1 - u ^ 2)) / 2) ^ 2 <
      2 * (a * u * (1 + u ^ 2 + 2 * α₂ * (1 - u ^ 2)) / 2) ^ 2 := by
    have hrew : ∀ t : ℝ, 2 * (a * u * (1 + u ^ 2 + 2 * t * (1 - u ^ 2)) / 2) ^ 2 =
        (a ^ 2 * u ^ 2 / 2) * (1 + u ^ 2 + 2 * t * (1 - u ^ 2)) ^ 2 := fun t ↦ by ring
    rw [hrew α₁, hrew α₂]
    have hb1 : 0 < 1 + u ^ 2 + 2 * α₁ * (1 - u ^ 2) := by positivity
    have hb_lt : 1 + u ^ 2 + 2 * α₁ * (1 - u ^ 2) < 1 + u ^ 2 + 2 * α₂ * (1 - u ^ 2) := by
      nlinarith
    have hsq : (1 + u ^ 2 + 2 * α₁ * (1 - u ^ 2)) ^ 2 <
        (1 + u ^ 2 + 2 * α₂ * (1 - u ^ 2)) ^ 2 := by nlinarith
    exact mul_lt_mul_of_pos_left hsq (by positivity)
  have hZ_id : ∀ t b : ℝ,
      Real.sqrt (1 - 2 * a ^ 2) * (1 + u ^ 2) ^ 2 +
        4 * t * Real.sqrt (1 - 2 * a ^ 2) * (1 - u ^ 4) + b * (1 - u ^ 2) ^ 2 =
      (Real.sqrt (1 - 2 * a ^ 2) * (1 + 4 * t) + b) * (1 - u ^ 2) ^ 2 +
        4 * Real.sqrt (1 - 2 * a ^ 2) * u ^ 2 * (1 + 2 * t * (1 - u ^ 2)) := fun t b ↦ by ring
  have hZ1_nonneg : 0 ≤ Real.sqrt (1 - 2 * a ^ 2) * (1 + u ^ 2) ^ 2 +
      4 * α₁ * Real.sqrt (1 - 2 * a ^ 2) * (1 - u ^ 4) + β₁ * (1 - u ^ 2) ^ 2 := by
    rw [hZ_id]; positivity
  have hZ_le : Real.sqrt (1 - 2 * a ^ 2) * (1 + u ^ 2) ^ 2 +
      4 * α₁ * Real.sqrt (1 - 2 * a ^ 2) * (1 - u ^ 4) + β₁ * (1 - u ^ 2) ^ 2 ≤
      Real.sqrt (1 - 2 * a ^ 2) * (1 + u ^ 2) ^ 2 +
      4 * α₂ * Real.sqrt (1 - 2 * a ^ 2) * (1 - u ^ 4) + β₂ * (1 - u ^ 2) ^ 2 := by
    rw [hZ_id α₁ β₁, hZ_id α₂ β₂]
    have ht1 : (Real.sqrt (1 - 2 * a ^ 2) * (1 + 4 * α₁) + β₁) * (1 - u ^ 2) ^ 2 ≤
        (Real.sqrt (1 - 2 * a ^ 2) * (1 + 4 * α₂) + β₂) * (1 - u ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_right hZ0 (sq_nonneg _)
    have ht2 : 4 * Real.sqrt (1 - 2 * a ^ 2) * u ^ 2 * (1 + 2 * α₁ * (1 - u ^ 2)) ≤
        4 * Real.sqrt (1 - 2 * a ^ 2) * u ^ 2 * (1 + 2 * α₂ * (1 - u ^ 2)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    linarith
  have hZ_sq :
      ((Real.sqrt (1 - 2 * a ^ 2) * (1 + u ^ 2) ^ 2 +
          4 * α₁ * Real.sqrt (1 - 2 * a ^ 2) * (1 - u ^ 4) + β₁ * (1 - u ^ 2) ^ 2) / 4) ^ 2 ≤
      ((Real.sqrt (1 - 2 * a ^ 2) * (1 + u ^ 2) ^ 2 +
          4 * α₂ * Real.sqrt (1 - 2 * a ^ 2) * (1 - u ^ 4) + β₂ * (1 - u ^ 2) ^ 2) / 4) ^ 2 := by
    gcongr
  linarith

private lemma optimal_angle_bracket_strict_other {a αStar : ℝ}
    (ha : IsAdmissibleSquareParam a)
    (hmem : αStar ∈ Set.Ioo (alphaLeft a) (alphaRight a))
    (hs_αStar_pos : 0 < sideError a αStar 0)
    (hd_αStar_0 : diagonalError a αStar (equalCenterBeta a αStar) 0 = sideError a αStar 0)
    (hex_min_Star : ∃ u₀ ∈ Set.Ioo (-1 : ℝ) 1,
      diagonalError a αStar (equalCenterBeta a αStar) u₀ = -sideError a αStar 0)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hne : (α, β) ≠ (αStar, equalCenterBeta a αStar)) :
    sideError a αStar 0 < angleMaxSimplifiedError a α β := by
  have hαl_pos : 0 < alphaLeft a := by linarith [half_lt_alphaLeft ha]
  have hαr_pos : 0 < alphaRight a := lt_trans hαl_pos (alphaLeft_lt_alphaRight ha)
  have hαStar_pos : 0 < αStar := lt_trans hαl_pos hmem.1
  let βStar := equalCenterBeta a αStar
  have hβStar_pos : 0 < βStar := equalCenterBeta_pos ha (le_of_lt hαStar_pos)
  -- Case 1: sideError a α 0 ≤ 0
  rcases le_or_gt (sideError a α 0) 0 with hs0_le | hs0_pos
  · have ha1 : 0 < 1 - a ^ 2 := ha.one_sub_sq_pos
    let s1 := Real.sqrt (1 - a ^ 2); let s2 := Real.sqrt (1 - 2 * a ^ 2)
    have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr ha1
    have hs1_sq : s1 ^ 2 = 1 - a ^ 2 := Real.sq_sqrt ha.one_sub_sq_nonneg
    let α₀ := zeroCenterAlpha a
    have hα₀_pos : 0 < α₀ := zeroCenterAlpha_pos ha
    have hs_α₀ : sideError a α₀ 0 = 0 := sideError_zeroCenterAlpha_zero ha
    have hα_le_α₀ : α ≤ α₀ := by
      by_contra hgt; push Not at hgt
      linarith [strictMonoOn_sideError_alpha ha (u := 0) ⟨by norm_num, by norm_num⟩
        hα₀_pos hα hgt]
    have hα₀_lt_Star : α₀ < αStar := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hlt
      · linarith
      · linarith [strictMonoOn_sideError_alpha ha (u := 0) ⟨by norm_num, by norm_num⟩
          hαStar_pos hα₀_pos hlt]
    rcases le_or_gt (diagonalError a α β 0) 0 with hd0_le | hd0_pos
    · let β₀ := equalCenterBeta a α₀
      have hβ₀_pos : 0 < β₀ := equalCenterBeta_pos ha (le_of_lt hα₀_pos)
      have hZ_α : s2 * (1 + 4 * α) + β ≤ 4 := by
        rw [diagonalError_zero] at hd0_le
        have hs2 : 0 ≤ s2 := Real.sqrt_nonneg _
        have hpos : 0 < (s2 * (1 + 4 * α) + β) / 4 := by positivity
        have : ((s2 * (1 + 4 * α) + β) / 4) ^ 2 ≤ 1 ^ 2 := by linarith
        nlinarith
      have hZ_α₀ : s2 * (1 + 4 * α₀) + β₀ = 4 := by
        have hd0₀ : diagonalError a α₀ β₀ 0 = 0 := by
          rw [(diagonalError_zero_eq_sideError_zero_iff ha (le_of_lt hα₀_pos) hβ₀_pos).mpr rfl,
            hs_α₀]
        rw [diagonalError_zero] at hd0₀
        have hs2 : 0 ≤ s2 := Real.sqrt_nonneg _
        have hpos : 0 < (s2 * (1 + 4 * α₀) + β₀) / 4 := by positivity
        have hsq : ((s2 * (1 + 4 * α₀) + β₀) / 4) ^ 2 = 1 ^ 2 := by linarith
        have h1 := (sq_eq_sq₀ (le_of_lt hpos) zero_le_one).mp hsq
        linarith
      obtain ⟨u₀, hu₀_ioo, hmin_Star⟩ := hex_min_Star
      have hu₀ : u₀ ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_of_lt hu₀_ioo.1, le_of_lt hu₀_ioo.2⟩
      have hle1 := diagonalError_le_of_alpha_le_z_le (β₂ := β₀) ha hα hα_le_α₀ hβ
        (by dsimp only [s2] at hZ_α hZ_α₀; linarith) hu₀
      have hstrict := centerMatchedDiag_strictMono_nonneg ha (le_of_lt hα₀_pos) hα₀_lt_Star hu₀_ioo
      have hbound := diagonalError_le_angleMaxSimplifiedError ha (α := α) (β := β) u₀ hu₀
      linarith [neg_le_abs (diagonalError a α β u₀)]
    · rcases lt_or_ge (sideError a αStar 0) (diagonalError a α β 0) with hgt_Star | hle_Star
      · have hbound := diagonalError_le_angleMaxSimplifiedError ha (α := α) (β := β) 0
          ⟨by norm_num, by norm_num⟩
        linarith [le_abs_self (diagonalError a α β 0)]
      · let r₁ := Real.sqrt (1 + diagonalError a α β 0)
        let α' := (2 * r₁ * s1 - 1 + a ^ 2) / (2 * (1 - a ^ 2)); let β' := equalCenterBeta a α'
        have hr₁_gt1 : 1 < r₁ := by
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ < Real.sqrt (1 + diagonalError a α β 0) :=
              Real.sqrt_lt_sqrt zero_le_one (by linarith)
        have hr₁_sq : r₁ ^ 2 = 1 + diagonalError a α β 0 := Real.sq_sqrt (by linarith)
        have hα'_pos : 0 < α' := by
          dsimp only [α']
          have : 1 - a ^ 2 < 2 * r₁ * s1 := by
            have : (1 - a ^ 2) ^ 2 < (2 * r₁ * s1) ^ 2 := by
              rw [mul_pow, mul_pow, hs1_sq]; have : 1 < r₁ ^ 2 := by nlinarith
              nlinarith [sq_pos_of_pos ha.pos]
            nlinarith
          have hnum : 0 < 2 * r₁ * s1 - 1 + a ^ 2 := by linarith
          positivity
        have hs'_eq : sideError a α' 0 = diagonalError a α β 0 := by
          rw [sideError_zero]
          have h12 : 1 + 2 * α' = 2 * r₁ * s1 / (1 - a ^ 2) := by
            dsimp only [α']; have h1a : 1 - a ^ 2 ≠ 0 := ha1.ne'; field_simp; ring
          rw [h12]; have h1a : 1 - a ^ 2 ≠ 0 := ha1.ne'
          calc (1 - a ^ 2) * (2 * r₁ * s1 / (1 - a ^ 2) / 2) ^ 2 - 1
              = r₁ ^ 2 * s1 ^ 2 / (1 - a ^ 2) - 1 := by field_simp
            _ = r₁ ^ 2 * (1 - a ^ 2) / (1 - a ^ 2) - 1 := by rw [hs1_sq]
            _ = r₁ ^ 2 - 1 := by field_simp
            _ = diagonalError a α β 0 := by linarith
        have hβ'_pos : 0 < β' := equalCenterBeta_pos ha (le_of_lt hα'_pos)
        have hα'_le_Star : α' ≤ αStar := by
          by_contra hgt; push Not at hgt
          linarith [strictMonoOn_sideError_alpha ha (u := 0) ⟨by norm_num, by norm_num⟩
            hαStar_pos hα'_pos hgt]
        have hα₀_lt_α' : α₀ < α' := by
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with h_eq | hlt
          · rw [h_eq] at hs'_eq; linarith
          · linarith [strictMonoOn_sideError_alpha ha (u := 0) ⟨by norm_num, by norm_num⟩
              hα'_pos hα₀_pos hlt]
        have hZ_eq : s2 * (1 + 4 * α) + β = s2 * (1 + 4 * α') + β' := by
          have hd0' : diagonalError a α' β' 0 = diagonalError a α β 0 := by
            rw [(diagonalError_zero_eq_sideError_zero_iff ha (le_of_lt hα'_pos) hβ'_pos).mpr rfl,
              hs'_eq]
          rw [diagonalError_zero, diagonalError_zero] at hd0'
          have hs2 : 0 ≤ s2 := Real.sqrt_nonneg _
          have hA : 0 < (s2 * (1 + 4 * α) + β) / 4 := by positivity
          have hB : 0 < (s2 * (1 + 4 * α') + β') / 4 := by positivity
          have hsq : ((s2 * (1 + 4 * α) + β) / 4) ^ 2 = ((s2 * (1 + 4 * α') + β') / 4) ^ 2 := by
            linarith
          linarith [(sq_eq_sq₀ (le_of_lt hA) (le_of_lt hB)).mp hsq]
        obtain ⟨u₀, hu₀_ioo, hmin_Star⟩ := hex_min_Star
        have hu₀ : u₀ ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_of_lt hu₀_ioo.1, le_of_lt hu₀_ioo.2⟩
        have hu₀_ne : u₀ ≠ 0 := by
          rintro rfl; change diagonalError a αStar βStar 0 = -sideError a αStar 0 at hmin_Star
          linarith
        have hlt1 := diagonalError_lt_of_alpha_lt_z_le (β₂ := β') ha hα
          (lt_of_le_of_lt hα_le_α₀ hα₀_lt_α') hβ
          (by dsimp only [s2] at hZ_eq; linarith) hu₀_ioo hu₀_ne
        have hle2 := centerMatchedDiag_mono_nonneg ha (le_of_lt hα'_pos) hα'_le_Star hu₀
        have hbound := diagonalError_le_angleMaxSimplifiedError ha (α := α) (β := β) u₀ hu₀
        linarith [neg_le_abs (diagonalError a α β u₀)]
  -- Case 2: 0 < sideError a α 0
  rcases lt_trichotomy α αStar with hα_lt | hα_eq | hα_gt
  · let β' := equalCenterBeta a α
    have hβ' : 0 < β' := equalCenterBeta_pos ha (le_of_lt hα)
    rcases lt_trichotomy (diagonalError a α β 0) (sideError a α 0) with hd_lt | hd_eq | hd_gt
    · have hβ_lt : β < β' :=
        (diagonalError_zero_lt_sideError_zero_iff ha (le_of_lt hα) hβ).mp hd_lt
      obtain ⟨u₀, hu₀_ioo, hmin_Star⟩ := hex_min_Star
      have hu₀ : u₀ ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_of_lt hu₀_ioo.1, le_of_lt hu₀_ioo.2⟩
      have hle := centerMatchedDiag_mono_nonneg ha (le_of_lt hα) (le_of_lt hα_lt) hu₀
      have hstrict := strictMonoOn_diagonalError_beta_Ioo (a := a) hα hβ hβ_lt hu₀_ioo
      have hbound := diagonalError_le_angleMaxSimplifiedError ha (α := α) (β := β) u₀ hu₀
      linarith [neg_le_abs (diagonalError a α β u₀)]
    · have hβ_eq : β = β' :=
        (diagonalError_zero_eq_sideError_zero_iff ha (le_of_lt hα) hβ).mp hd_eq
      obtain ⟨u₀, hu₀_ioo, hmin_Star⟩ := hex_min_Star
      have hu₀ : u₀ ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_of_lt hu₀_ioo.1, le_of_lt hu₀_ioo.2⟩
      have hstrict : diagonalError a α β u₀ < diagonalError a αStar βStar u₀ := by
        rw [hβ_eq]; exact centerMatchedDiag_strictMono_nonneg ha (le_of_lt hα) hα_lt hu₀_ioo
      have hbound := diagonalError_le_angleMaxSimplifiedError ha (α := α) (β := β) u₀ hu₀
      linarith [neg_le_abs (diagonalError a α β u₀)]
    · have ha1 : 0 < 1 - a ^ 2 := ha.one_sub_sq_pos
      let s1 := Real.sqrt (1 - a ^ 2); let r₁ := Real.sqrt (1 + diagonalError a α β 0)
      let α' := (2 * r₁ * s1 - 1 + a ^ 2) / (2 * (1 - a ^ 2)); let β' := equalCenterBeta a α'
      have hr₁_gt1 : 1 < r₁ := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ < Real.sqrt (1 + diagonalError a α β 0) :=
            Real.sqrt_lt_sqrt zero_le_one (by linarith)
      have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr ha1
      have hs1_sq : s1 ^ 2 = 1 - a ^ 2 := Real.sq_sqrt ha.one_sub_sq_nonneg
      have hr₁_sq : r₁ ^ 2 = 1 + diagonalError a α β 0 := Real.sq_sqrt (by linarith)
      have hα'_pos : 0 < α' := by
        dsimp only [α']
        have : 1 - a ^ 2 < 2 * r₁ * s1 := by
          have : (1 - a ^ 2) ^ 2 < (2 * r₁ * s1) ^ 2 := by
            rw [mul_pow, mul_pow, hs1_sq]; have : 1 < r₁ ^ 2 := by nlinarith
            nlinarith [sq_pos_of_pos ha.pos]
          nlinarith
        have hnum : 0 < 2 * r₁ * s1 - 1 + a ^ 2 := by linarith
        positivity
      have hs'_eq : sideError a α' 0 = diagonalError a α β 0 := by
        rw [sideError_zero]
        have h12 : 1 + 2 * α' = 2 * r₁ * s1 / (1 - a ^ 2) := by
          dsimp only [α']; have h1a : 1 - a ^ 2 ≠ 0 := ha1.ne'; field_simp; ring
        rw [h12]; have h1a : 1 - a ^ 2 ≠ 0 := ha1.ne'
        calc (1 - a ^ 2) * (2 * r₁ * s1 / (1 - a ^ 2) / 2) ^ 2 - 1
            = r₁ ^ 2 * s1 ^ 2 / (1 - a ^ 2) - 1 := by field_simp
          _ = r₁ ^ 2 * (1 - a ^ 2) / (1 - a ^ 2) - 1 := by rw [hs1_sq]
          _ = r₁ ^ 2 - 1 := by field_simp
          _ = diagonalError a α β 0 := by linarith
      have hβ'_pos : 0 < β' := equalCenterBeta_pos ha (le_of_lt hα'_pos)
      have hd'_eq : diagonalError a α' β' 0 = diagonalError a α β 0 := by
        rw [(diagonalError_zero_eq_sideError_zero_iff ha (le_of_lt hα'_pos) hβ'_pos).mpr rfl,
          hs'_eq]
      have hα_lt_32 : α < 3 / 2 := by linarith [hα_lt, hmem.2, alphaRight_lt_three_halves ha]
      rcases lt_trichotomy α' αStar with hα'_lt | hα'_eq | hα'_gt
      · obtain ⟨u₀, hu₀_ioo, hmin_Star⟩ := hex_min_Star
        have hu₀ : u₀ ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_of_lt hu₀_ioo.1, le_of_lt hu₀_ioo.2⟩
        have h38 := (greatergraph1 ha hα hβ hα'_pos hβ'_pos hd_gt (le_of_lt hs0_pos)
          hs'_eq hd'_eq u₀ hu₀).1
        have hstrict := centerMatchedDiag_strictMono_nonneg ha (le_of_lt hα'_pos) hα'_lt hu₀_ioo
        have hbound := diagonalError_le_angleMaxSimplifiedError ha (α := α) (β := β) u₀ hu₀
        linarith [neg_le_abs (diagonalError a α β u₀)]
      · obtain ⟨u₀, hu₀_ioo, hmin_Star⟩ := hex_min_Star
        rw [← hα'_eq] at hmin_Star hd_αStar_0
        have habs_mem : |u₀| ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨abs_pos.mpr (by rintro rfl; linarith [hd_αStar_0]), abs_lt.mpr hu₀_ioo⟩
        have hstrict := greatergraph1_strict ha hα hβ hα'_pos hβ'_pos hd_gt (le_of_lt hs0_pos)
          hs'_eq hd'_eq hα_lt_32 habs_mem
        have hd_abs_Star : diagonalError a α' β' |u₀| = -sideError a αStar 0 := by
          rw [diagonalError_abs, hmin_Star, hα'_eq]
        have hbound := diagonalError_le_angleMaxSimplifiedError ha (α := α) (β := β) |u₀|
          ⟨by linarith [habs_mem.1], le_of_lt habs_mem.2⟩
        linarith [neg_le_abs (diagonalError a α β |u₀|)]
      · have hlt_s := strictMonoOn_sideError_alpha ha (u := 0) ⟨by norm_num, by norm_num⟩
          hαStar_pos hα'_pos hα'_gt
        have hbound := diagonalError_le_angleMaxSimplifiedError ha (α := α) (β := β) 0
          ⟨by norm_num, by norm_num⟩
        linarith [le_abs_self (diagonalError a α β 0)]
  · subst hα_eq
    have hβ_ne : β ≠ βStar := fun h ↦ hne (Prod.ext rfl h)
    rcases lt_or_gt_of_ne hβ_ne with hβ_lt | hβ_gt
    · obtain ⟨u₀, hu₀_ioo, hmin_Star⟩ := hex_min_Star
      have hu₀ : u₀ ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_of_lt hu₀_ioo.1, le_of_lt hu₀_ioo.2⟩
      have hstrict := strictMonoOn_diagonalError_beta_Ioo (a := a) hαStar_pos hβ hβ_lt hu₀_ioo
      have hbound := diagonalError_le_angleMaxSimplifiedError ha (α := α) (β := β) u₀ hu₀
      linarith [neg_le_abs (diagonalError a α β u₀)]
    · have hstrict := strictMonoOn_diagonalError_beta (a := a) hαStar_pos (u := 0)
        ⟨by norm_num, by norm_num⟩ hβStar_pos hβ hβ_gt
      have hbound := diagonalError_le_angleMaxSimplifiedError ha (α := α) (β := β) 0
        ⟨by norm_num, by norm_num⟩
      linarith [le_abs_self (diagonalError a α β 0)]
  · have hlt_s := strictMonoOn_sideError_alpha ha (u := 0) ⟨by norm_num, by norm_num⟩
      hαStar_pos hα hα_gt
    have hbound := sideError_le_angleMaxSimplifiedError ha (α := α) (β := β) 0
      ⟨by norm_num, by norm_num⟩
    linarith [le_abs_self (sideError a α 0)]

/-- Classification of the unique optimal parameter pair `(α*, β_0(α*))` with `α* ∈ (α_l, α_r)`
minimizing `angleMaxSimplifiedError` on `∠`. -/
lemma optimal_angle_bracket_classification {a : ℝ} (ha : IsAdmissibleSquareParam a) :
    ∃ αStar ∈ Set.Ioo (alphaLeft a) (alphaRight a),
      let βStar := equalCenterBeta a αStar
      IsOptimalAnglePair a αStar βStar ∧
      angleMaxSimplifiedError a αStar βStar = sideError a αStar 0 ∧
      ∀ α > 0, ∀ β > 0, (α, β) ≠ (αStar, βStar) →
        sideError a αStar 0 < angleMaxSimplifiedError a α β := by
  obtain ⟨αStar, hmem, hequiosc⟩ := exists_equioscillating_bracket_alpha ha
  have hαl_pos : 0 < alphaLeft a := by linarith [half_lt_alphaLeft ha]
  have hαStar_pos : 0 < αStar := lt_trans hαl_pos hmem.1
  let βStar := equalCenterBeta a αStar
  have hβStar_pos : 0 < βStar := equalCenterBeta_pos ha (le_of_lt hαStar_pos)
  have hs_αStar_pos : 0 < sideError a αStar 0 := by
    have hlt := strictMonoOn_sideError_alpha ha (u := 0) ⟨by norm_num, by norm_num⟩
      hαl_pos hαStar_pos hmem.1
    dsimp only at hlt; linarith [sideError_alphaLeft_zero_pos ha]
  have hd_αStar_0 : diagonalError a αStar βStar 0 = sideError a αStar 0 :=
    (diagonalError_zero_eq_sideError_zero_iff ha (le_of_lt hαStar_pos) hβStar_pos).mpr rfl
  have hMd_Star : sSup ((diagonalError a αStar βStar) '' Set.Icc (-1 : ℝ) 1) =
      sideError a αStar 0 :=
    sSup_centerMatchedDiag_eq_sideError_zero ha hαStar_pos (le_of_lt hs_αStar_pos)
  have hmd_Star : sInf ((diagonalError a αStar βStar) '' Set.Icc (-1 : ℝ) 1) =
      -sideError a αStar 0 := by
    change sInf ((diagonalError a αStar βStar) '' Set.Icc (-1 : ℝ) 1) +
      sSup ((diagonalError a αStar βStar) '' Set.Icc (-1 : ℝ) 1) = 0 at hequiosc
    linarith
  have hMs_Star : sSup ((sideError a αStar) '' Set.Icc (-1 : ℝ) 1) = sideError a αStar 0 := by
    rw [sSup_sideError_eq_max ha, max_eq_left (le_of_lt hs_αStar_pos)]
  have hms_ge_md : sInf ((diagonalError a αStar βStar) '' Set.Icc (-1 : ℝ) 1) ≤
      sInf ((sideError a αStar) '' Set.Icc (-1 : ℝ) 1) := by
    rcases le_or_gt αStar (1 / (2 * (1 - a ^ 2))) with hα_le | hα_gt
    · have h2a : 2 - 2 * a ^ 2 = 2 * (1 - a ^ 2) := by ring
      refine sInf_le_sInf_of_forall_le (continuous_diagonalError a αStar βStar)
        (continuous_sideError a αStar) (fun u hu ↦ diagonalError_le_sideError ha
          ⟨by linarith [half_lt_alphaLeft ha, hmem.1], by rw [h2a]; exact hα_le⟩
          hβStar_pos (le_of_eq hd_αStar_0) hu)
    · have ha1 := ha.one_sub_sq_pos
      have hup_pos : 0 < 1 / (2 * (1 - a ^ 2)) := by positivity
      have hms0 : 0 ≤ sInf ((sideError a αStar) '' Set.Icc (-1 : ℝ) 1) := by
        refine le_csInf (unitIcc_nonempty.image _) ?_
        rintro _ ⟨u, hu, rfl⟩
        have hle := even_le_on_Icc (sideError_neg a (1 / (2 * (1 - a ^ 2)))) (sideError_neg a αStar)
          (le_of_lt (strictMonoOn_sideError_Ioo ha hup_pos hα_gt (u := 0)
            ⟨by norm_num, by norm_num⟩))
          (by rw [sideError_one, sideError_one])
          (fun v hv ↦ le_of_lt (strictMonoOn_sideError_Ioo ha hup_pos hα_gt
            ⟨by linarith [hv.1], hv.2⟩)) u hu
        rw [sideError_upperEndpoint ha] at hle
        have : 0 ≤ a ^ 4 * (1 - u ^ 2) ^ 2 / (4 * (1 - a ^ 2)) := by positivity
        linarith
      linarith
  have hE_Star : angleMaxSimplifiedError a αStar βStar = sideError a αStar 0 := by
    rw [angleMaxSimplifiedError_eq_max_four ha, hMs_Star, hMd_Star, hmd_Star, neg_neg,
      max_self, max_eq_right (show -sInf ((sideError a αStar) '' Set.Icc (-1 : ℝ) 1) ≤
        sideError a αStar 0 by linarith), max_self]
  have hex_min_Star : ∃ u₀ ∈ Set.Ioo (-1 : ℝ) 1,
      diagonalError a αStar βStar u₀ = -sideError a αStar 0 := by
    obtain ⟨u₀, hu₀, hmin⟩ := exists_Ioo_sInf_Icc (continuous_diagonalError a αStar βStar)
      (by rw [diagonalError_neg, diagonalError_one ha, hmd_Star]; linarith)
      (by rw [diagonalError_one ha, hmd_Star]; linarith)
    exact ⟨u₀, hu₀, hmin.trans hmd_Star⟩
  have hstrict_other : ∀ α > 0, ∀ β > 0, (α, β) ≠ (αStar, βStar) →
      sideError a αStar 0 < angleMaxSimplifiedError a α β := fun α hα β hβ hne ↦
    optimal_angle_bracket_strict_other ha hmem hs_αStar_pos hd_αStar_0 hex_min_Star hα hβ hne
  refine ⟨αStar, hmem, ?_, hE_Star, hstrict_other⟩
  rw [isOptimalAnglePair_iff, hE_Star]
  refine ⟨hαStar_pos, hβStar_pos, fun α' hα' β' hβ' ↦ ?_⟩
  by_cases heq : (α', β') = (αStar, βStar)
  · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact le_of_eq hE_Star.symm
  · exact le_of_lt (hstrict_other α' hα' β' hβ' heq)

/-- Existence of an optimal parameter pair `(α*, β*) ∈ (0, ∞)^2` minimizing the maximum
simplified radial error on `∠`. -/
lemma exists_optimal_angle_pair {a : ℝ} (ha : IsAdmissibleSquareParam a) :
    ∃ αStar βStar, IsOptimalAnglePair a αStar βStar := by
  obtain ⟨αStar, _, hopt, _, _⟩ := optimal_angle_bracket_classification ha
  exact ⟨αStar, equalCenterBeta a αStar, hopt⟩

/-- Every optimal parameter pair `(α*, β*)` on `∠` lies on the center-matching curve
`β* = β_0(α*)` with `α* ∈ (α_l, α_r)`. -/
lemma optimal_angle_pair_mem_bracket {a αStar βStar : ℝ} (ha : IsAdmissibleSquareParam a)
    (hopt : IsOptimalAnglePair a αStar βStar) :
    βStar = equalCenterBeta a αStar ∧ alphaLeft a < αStar ∧ αStar < alphaRight a := by
  obtain ⟨α₀, hmem, _, hE₀, hstrict⟩ := optimal_angle_bracket_classification ha
  rw [isOptimalAnglePair_iff] at hopt
  rcases hopt with ⟨hα, hβ, hmin⟩
  have hle : angleMaxSimplifiedError a αStar βStar ≤ sideError a α₀ 0 := by
    rw [← hE₀]
    exact hmin α₀ (by linarith [half_lt_alphaLeft ha, hmem.1])
      (equalCenterBeta a α₀) (equalCenterBeta_pos ha (by linarith [half_lt_alphaLeft ha, hmem.1]))
  have heq : (αStar, βStar) = (α₀, equalCenterBeta a α₀) := by
    by_contra hne
    linarith [hstrict αStar hα βStar hβ hne]
  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
  exact ⟨rfl, hmem.1, hmem.2⟩

end Papers.arxiv_2303_04434
