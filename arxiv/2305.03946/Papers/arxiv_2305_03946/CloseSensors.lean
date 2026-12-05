module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nonthaphat Wongwattanakij, Nattawut
   Phetmak, Chaiporn Jaikaeo, Jittat Fakcharoenphol, "An Improved PTAS for Covering Targets with
   Mobile Sensors", arXiv:2305.03946, https://arxiv.org/abs/2305.03946. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03946.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Papers.arxiv_2305_03946.GeometricLemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Additional Covered Angles and Close-Sensor Bound

This module completes the close-sensor analysis of Section 5 and Appendix B of Wongwattanakij,
Phetmak, Jaikaeo, and Fakcharoenphol (`arXiv:2305.03946`):

- **Lemma 5.7 (`lemma:additional-angles`, `main.tex:732-735, 1070-1083`)**: `additional_angles` —
  in any optimal solution, two sensors `s, s'` originating from station `p` at distances
  `0 < a' ≤ a / 2 ≤ r / 4` satisfy: (1) `C_{s'} \ (C_p ∪ C_s)` is preconnected; (2) the angle
  between `s - p` and `s' - p` is at least `coveredHalfAngle r a ≥ arccos(13/20)`; and (3) `s'`
  covers at least `arccos(13/20)` of additional angle at radius `a' / 2`.
- **Lemma 5.3 (`lemma:close-sensor-bound`, `main.tex:582-585, 739-758`)**: `close_sensor_bound` —
  in any optimal solution, the number of sensors originating from a given station `p` at distance
  at most `r / 2` is at most a universal constant (explicitly `193`).
-/

public section

namespace Papers.arxiv_2305_03946

section TwoRegionReplacement

/-- In the canonical two-region case (`a * x' - 2 * h * y' ≥ a'²`), the two explicit sensors
`q₁ = (71/100) * (a'/r) * (a/2, h)` and `q₂ = (28/100) * (a'/r) * (a/2, -h)` have total
distance `(99/100) * a' < a'` from `0` and cover `C_{s'} \ (C_0 ∪ C_s)`. -/
private theorem canonical_two_regions_covered_cheaper {r a a' x' y' : ℝ}
    (hr : 0 < r) (ha'_pos : 0 < a') (ha'_le : a' ≤ a / 2) (ha_le : a ≤ r / 2)
    (hy' : 0 ≤ y') (hs' : x' ^ 2 + y' ^ 2 = a' ^ 2)
    (hu_minus : a' ^ 2 ≤ a * x' - 2 * Real.sqrt (r ^ 2 - a ^ 2 / 4) * y') :
    ∃ q₁ q₂ : Point2, dist q₁ 0 + dist q₂ 0 < a' ∧
      ∀ t ∈ Metric.closedBall (mkPoint x' y') r \
        (Metric.closedBall 0 r ∪ Metric.closedBall (mkPoint a 0) r),
        dist q₁ t ≤ r ∨ dist q₂ t ≤ r := by
  set h := Real.sqrt (r ^ 2 - a ^ 2 / 4)
  have ha_pos : 0 < a := by linarith only [ha'_pos, ha'_le]
  have hh_sq : h ^ 2 = r ^ 2 - a ^ 2 / 4 := Real.sq_sqrt (by nlinarith only [hr, ha_pos, ha_le])
  have hh_pos : 0 < h := by
    have : 0 < h ^ 2 := by nlinarith only [hh_sq, hr, ha_pos, ha_le]
    nlinarith only [this, Real.sqrt_nonneg (r ^ 2 - a ^ 2 / 4)]
  have h2h_ge : 193 / 100 * r ≤ 2 * h := by
    have : (193 / 100 * r) ^ 2 ≤ (2 * h) ^ 2 := by nlinarith only [hh_sq, ha_le, ha_pos, hr]
    nlinarith only [this, hh_pos, hr]
  set d1 := 71 / 100 * a'
  set d2 := 28 / 100 * a'
  have hd1_pos : 0 < d1 := by dsimp only [d1]; positivity
  have hd2_pos : 0 < d2 := by dsimp only [d2]; positivity
  let q₁ := mkPoint (d1 / r * (a / 2)) (d1 / r * h)
  let q₂ := mkPoint (d2 / r * (a / 2)) (-(d2 / r * h))
  have hq₁_dist : dist q₁ 0 = d1 := by
    have hsq : dist q₁ 0 ^ 2 = d1 ^ 2 := by
      rw [dist_sq_eq]; simp only [q₁, mkPoint_zero, mkPoint_one, PiLp.zero_apply, sub_zero]
      have h1 : (d1 / r * (a / 2)) ^ 2 + (d1 / r * h) ^ 2 =
          (d1 / r) ^ 2 * (a ^ 2 / 4 + h ^ 2) := by ring
      rw [h1, hh_sq]
      field_simp [hr.ne']
      ring
    nlinarith only [hsq, hd1_pos, dist_nonneg (x := q₁) (y := 0)]
  have hq₂_dist : dist q₂ 0 = d2 := by
    have hsq : dist q₂ 0 ^ 2 = d2 ^ 2 := by
      rw [dist_sq_eq]; simp only [q₂, mkPoint_zero, mkPoint_one, PiLp.zero_apply, sub_zero]
      have h1 : (d2 / r * (a / 2)) ^ 2 + (-(d2 / r * h)) ^ 2 =
          (d2 / r) ^ 2 * (a ^ 2 / 4 + h ^ 2) := by ring
      rw [h1, hh_sq]
      field_simp [hr.ne']
      ring
    nlinarith only [hsq, hd2_pos, dist_nonneg (x := q₂) (y := 0)]
  have hsum_lt : dist q₁ 0 + dist q₂ 0 < a' := by
    rw [hq₁_dist, hq₂_dist]; dsimp only [d1, d2]; linarith only [ha'_pos]
  refine ⟨q₁, q₂, hsum_lt, fun t ht ↦ ?_⟩
  have h1 : dist t (mkPoint x' y') ≤ r := Metric.mem_closedBall.mp ht.1
  have h2 : r < dist t 0 := by
    by_contra hle; push Not at hle; exact ht.2 (Or.inl (Metric.mem_closedBall.mpr hle))
  have h3 : r < dist t (mkPoint a 0) := by
    by_contra hle; push Not at hle; exact ht.2 (Or.inr (Metric.mem_closedBall.mpr hle))
  have hcb := canonical_two_regions_bound hr ha'_pos ha'_le ha_le hy' hs' hu_minus h1 h2 h3
  have hx'_le : x' ≤ a' := by nlinarith only [hs', ha'_pos]
  have hx'_pos : 0 < x' := by nlinarith only [hu_minus, hh_pos, hy', ha'_pos, ha_pos]
  have ht_in_sq : (t 0 - x') ^ 2 + (t 1 - y') ^ 2 ≤ r ^ 2 := by
    have h1' := (dist_le_iff_sq_le hr.le).mp h1
    simpa only [mkPoint_zero, mkPoint_one] using h1'
  have ht_0_sq : r ^ 2 < t 0 ^ 2 + t 1 ^ 2 := by
    have := dist_sq_eq t 0; simp only [PiLp.zero_apply, sub_zero] at this
    nlinarith only [this, h2, hr]
  have ht_s_sq : r ^ 2 < (t 0 - a) ^ 2 + t 1 ^ 2 := by
    have := dist_sq_eq t (mkPoint a 0); simp only [mkPoint_zero, mkPoint_one, sub_zero] at this
    nlinarith only [this, h3, hr]
  have hdot_in : a' ^ 2 < 2 * t 0 * x' + 2 * t 1 * y' := by
    nlinarith only [ht_in_sq, ht_0_sq, hs']
  have hdot_s : 2 * (t 0 - a) * (a - x') < 2 * t 1 * y' := by
    have hsub : 2 * t 0 * (a - x') - 2 * t 1 * y' < a ^ 2 - a' ^ 2 := by
      nlinarith only [ht_in_sq, ht_s_sq, hs']
    have hident : 2 * (t 0 - a) * (a - x') - 2 * t 1 * y' =
        (2 * t 0 * (a - x') - 2 * t 1 * y' - (a ^ 2 - a' ^ 2)) - (a - x') ^ 2 - y' ^ 2 := by
      nlinarith only [hs']
    nlinarith only [hsub, hident, sq_nonneg (a - x'), sq_nonneg y']
  by_cases ht1 : 0 < t 1
  · left
    rw [dist_le_iff_sq_le hr.le]
    have hnorm_le : t 0 ^ 2 + t 1 ^ 2 ≤ (r + a' / 2) ^ 2 := by
      have := dist_sq_eq t 0; simp only [PiLp.zero_apply, sub_zero] at this
      nlinarith only [this, hcb.1, h2, hr, ha'_pos]
    have ht1_le : t 1 ≤ 9 / 8 * r := by
      have : t 1 ≤ r + a' / 2 := by nlinarith only [hnorm_le, ht1, hr, ha'_pos]
      linarith only [this, ha'_le, ha_le]
    have hy'x' : 100 * y' ≤ 26 * x' := by
      have h1' : 2 * h * y' ≤ a * x' := by nlinarith only [hu_minus, ha'_pos]
      have h2' : 193 / 100 * r * y' ≤ r / 2 * x' := by
        nlinarith only [h1', h2h_ge, hy', ha_le, hx'_pos]
      have h3' : r * (193 / 100 * y' - 1 / 2 * x') ≤ 0 := by linarith only [h2']
      have h4' : 193 / 100 * y' ≤ 1 / 2 * x' := by nlinarith only [h3', hr]
      linarith only [h4', hy', hx'_pos]
    have ht0_lo : -(3 / 10) * r < t 0 := by
      have h1' : 0 < t 0 * x' + t 1 * y' := by nlinarith only [hdot_in, ha'_pos]
      have h2' : 100 * (t 1 * y') ≤ 26 * (t 1 * x') := by nlinarith only [hy'x', ht1]
      have h3' : 26 * t 1 < 30 * r := by nlinarith only [ht1_le, hr]
      nlinarith only [h1', h2', h3', hx'_pos]
    have ht0_hi : t 0 - a < 3 / 10 * r := by
      have h1' : a * (t 0 - a) < 2 * t 1 * y' := by
        have hax : a / 2 ≤ a - x' := by linarith only [hx'_le, ha'_le]
        by_cases hta : 0 ≤ t 0 - a
        · nlinarith only [hdot_s, hax, hta]
        · nlinarith only [hta, ha_pos, ht1, hy']
      have hy'_ub : 2 * h * y' ≤ a * a' := by nlinarith only [hu_minus, hx'_le, ha_pos, ha'_pos]
      have h2' : 2 * h * (a * (t 0 - a)) < 2 * t 1 * (a * a') := by
        nlinarith only [h1', hy'_ub, hh_pos, ht1]
      have h3' : 2 * h * (t 0 - a) < 2 * t 1 * a' := by nlinarith only [h2', ha_pos]
      have h4' : 2 * t 1 * a' ≤ 2 * (9 / 8 * r) * (r / 4) := by
        nlinarith only [ht1_le, ha'_le, ha_le, ht1, ha'_pos]
      by_cases hta : 0 ≤ t 0 - a
      · nlinarith only [h3', h4', h2h_ge, hta, hr]
      · linarith only [hta, hr]
    have hdot_q1 : 1683 / 1000 * r ^ 2 ≤ a * t 0 + 2 * h * t 1 := by
      by_cases hxmid : t 0 ≤ a / 2
      · have hxsq : t 0 ^ 2 ≤ (3 / 10 * r) ^ 2 := by
          have : t 0 ≤ 3 / 10 * r := by linarith only [hxmid, ha_le, hr]
          nlinarith only [ht0_lo, this]
        have hy_gt : 95 / 100 * r < t 1 := by
          have : (95 / 100 * r) ^ 2 < t 1 ^ 2 := by nlinarith only [ht_0_sq, hxsq, hr]
          nlinarith only [this, ht1, hr]
        have hax : -(3 / 20) * r ^ 2 ≤ a * t 0 := by
          by_cases ht0nn : 0 ≤ t 0
          · nlinarith only [ha_pos, ht0nn, hr]
          · nlinarith only [ht0_lo, ha_le, ht0nn, hr]
        have h2hy : 18335 / 10000 * r ^ 2 ≤ 2 * h * t 1 := by
          nlinarith only [h2h_ge, hy_gt, hr, ht1]
        linarith only [hax, h2hy, sq_nonneg r]
      · push Not at hxmid
        have hxsq : (t 0 - a) ^ 2 ≤ (3 / 10 * r) ^ 2 := by
          have hlo : -(3 / 10 * r) ≤ t 0 - a := by linarith only [hxmid, ha_le, hr]
          nlinarith only [hlo, ht0_hi]
        have hy_gt : 95 / 100 * r < t 1 := by
          have : (95 / 100 * r) ^ 2 < t 1 ^ 2 := by nlinarith only [ht_s_sq, hxsq, hr]
          nlinarith only [this, ht1, hr]
        have hax : 0 ≤ a * t 0 := by nlinarith only [hxmid, ha_pos]
        have h2hy : 18335 / 10000 * r ^ 2 ≤ 2 * h * t 1 := by
          nlinarith only [h2h_ge, hy_gt, hr, ht1]
        linarith only [hax, h2hy, sq_nonneg r]
    have hq1_sq : (q₁ 0 - t 0) ^ 2 + (q₁ 1 - t 1) ^ 2 =
        (t 0 ^ 2 + t 1 ^ 2) + d1 ^ 2 - d1 / r * (a * t 0 + 2 * h * t 1) := by
      have hq1_0 : q₁ 0 ^ 2 + q₁ 1 ^ 2 = d1 ^ 2 := by
        have := dist_sq_eq q₁ 0
        simp only [PiLp.zero_apply, sub_zero] at this
        rw [hq₁_dist] at this
        exact this.symm
      have hq1_dot : 2 * q₁ 0 * t 0 + 2 * q₁ 1 * t 1 = d1 / r * (a * t 0 + 2 * h * t 1) := by
        simp only [q₁, mkPoint_zero, mkPoint_one]; ring
      nlinarith only [hq1_0, hq1_dot]
    rw [hq1_sq]
    have hgap : (r + a' / 2) ^ 2 - r ^ 2 ≤ 17 / 16 * r * a' := by
      nlinarith only [ha'_pos, ha'_le, ha_le]
    have hterm : 17 / 16 * r * a' + d1 ^ 2 ≤ d1 / r * (a * t 0 + 2 * h * t 1) := by
      have hm : d1 / r * (1683 / 1000 * r ^ 2) ≤ d1 / r * (a * t 0 + 2 * h * t 1) :=
        mul_le_mul_of_nonneg_left hdot_q1 (by positivity)
      have hsimp : d1 / r * (1683 / 1000 * r ^ 2) = 71 / 100 * (1683 / 1000) * r * a' := by
        dsimp only [d1]; field_simp [hr.ne']
      have hd1sq : d1 ^ 2 ≤ (71 / 100) ^ 2 * (r / 4) * a' := by
        dsimp only [d1]; nlinarith only [ha'_pos, ha'_le, ha_le]
      nlinarith only [hm, hsimp, hd1sq, hr, ha'_pos]
    linarith only [hnorm_le, hgap, hterm]
  · push Not at ht1
    right
    rw [dist_le_iff_sq_le hr.le]
    have hnorm_lt : t 0 ^ 2 + t 1 ^ 2 - r ^ 2 < 1 / 2 * r * a' := by
      have hsq : t 0 ^ 2 + t 1 ^ 2 = dist t 0 ^ 2 := by
        have := dist_sq_eq t 0; simp only [PiLp.zero_apply, sub_zero] at this; exact this.symm
      have hlt := hcb.2 ht1
      nlinarith only [hsq, hlt, ha_le, ha'_pos]
    have ht0_pos : 0 < t 0 := by nlinarith only [hdot_in, ht1, hy', ha'_pos, hx'_pos]
    have ht0_lt : t 0 < a := by
      have hax : 0 < a - x' := by linarith only [hx'_le, ha'_le, ha'_pos]
      nlinarith only [hdot_s, ht1, hy', hax]
    have hdot_q2 : 15 / 8 * r ^ 2 ≤ a * t 0 + 2 * h * (-t 1) := by
      have hneg_y : h < -t 1 := by
        by_cases hxmid : t 0 ≤ a / 2
        · have : h ^ 2 < (-t 1) ^ 2 := by nlinarith only [ht_0_sq, hh_sq, ht0_pos, hxmid]
          nlinarith only [this, hh_pos, ht1]
        · have : h ^ 2 < (-t 1) ^ 2 := by nlinarith only [ht_s_sq, hh_sq, hxmid, ht0_lt]
          nlinarith only [this, hh_pos, ht1]
      have h2h2 : 15 / 8 * r ^ 2 ≤ 2 * h ^ 2 := by nlinarith only [hh_sq, ha_le, ha_pos]
      nlinarith only [hneg_y, h2h2, ha_pos, ht0_pos, hh_pos]
    have hq2_sq : (q₂ 0 - t 0) ^ 2 + (q₂ 1 - t 1) ^ 2 =
        (t 0 ^ 2 + t 1 ^ 2) + d2 ^ 2 - d2 / r * (a * t 0 + 2 * h * (-t 1)) := by
      have hq2_0 : q₂ 0 ^ 2 + q₂ 1 ^ 2 = d2 ^ 2 := by
        have := dist_sq_eq q₂ 0
        simp only [PiLp.zero_apply, sub_zero] at this
        rw [hq₂_dist] at this
        exact this.symm
      have hq2_dot : 2 * q₂ 0 * t 0 + 2 * q₂ 1 * t 1 = d2 / r * (a * t 0 + 2 * h * (-t 1)) := by
        simp only [q₂, mkPoint_zero, mkPoint_one]; ring
      nlinarith only [hq2_0, hq2_dot]
    rw [hq2_sq]
    have hterm : 1 / 2 * r * a' + d2 ^ 2 ≤ d2 / r * (a * t 0 + 2 * h * (-t 1)) := by
      have hm : d2 / r * (15 / 8 * r ^ 2) ≤ d2 / r * (a * t 0 + 2 * h * (-t 1)) :=
        mul_le_mul_of_nonneg_left hdot_q2 (by positivity)
      have hsimp : d2 / r * (15 / 8 * r ^ 2) = 28 / 100 * (15 / 8) * r * a' := by
        dsimp only [d2]; field_simp [hr.ne']
      have hd2sq : d2 ^ 2 ≤ (28 / 100) ^ 2 * (r / 4) * a' := by
        dsimp only [d2]; nlinarith only [ha'_pos, ha'_le, ha_le]
      nlinarith only [hm, hsimp, hd2sq, hr, ha'_pos]
    linarith only [hnorm_lt, hterm]

end TwoRegionReplacement

section AdditionalAnglesAndCloseBound

/-- Half-angle covered at radius `r + a / 2` by a sensor at distance `a` from station `p`. -/
noncomputable def coveredHalfAngle (r a : ℝ) : ℝ :=
  Real.arccos ((r + 5 * a / 4) / (2 * r + a))

/-- Angle $\in [0, \pi]$ between two nonzero planar vectors `u` and `v`. -/
noncomputable def rayAngle (u v : Point2) : ℝ :=
  Real.arccos ((u 0 * v 0 + u 1 * v 1) / (‖u‖ * ‖v‖))

/-- `coveredHalfAngle r a` is always at least `arccos (13 / 20)` for `0 ≤ a ≤ r / 2`. -/
theorem arccos_le_coveredHalfAngle {r a : ℝ} (hr : 0 < r) (ha0 : 0 ≤ a) (ha : a ≤ r / 2) :
    Real.arccos (13 / 20) ≤ coveredHalfAngle r a := by
  unfold coveredHalfAngle
  have hden : 0 < 2 * r + a := by linarith only [hr, ha0]
  have hle : (r + 5 * a / 4) / (2 * r + a) ≤ 13 / 20 := by
    rw [div_le_iff₀ hden]
    linarith only [ha]
  exact Real.arccos_le_arccos hle

/-- **Lemma 5.7 (`lemma:additional-angles`, `main.tex:732-735, 1070-1083`)**:
In any optimal solution `S`, consider two sensors `s, s' ∈ S` originating from station `p` at
distances `a = dist s p` and `a' = dist s' p` satisfying `0 < a' ≤ a / 2` and `a ≤ r / 2`.
Then:
1. `C_{s'} \ (C_p ∪ C_s)` is preconnected (consists of a single region);
2. the angle between `s - p` and `s' - p` is at least `coveredHalfAngle r a ≥ arccos(13/20)`;
3. the additional angle covered by `s'` at radius `a' / 2` outside the covered interval of `s`
   at radius `a / 2` is at least `arccos(13/20)`. -/
theorem additional_angles {I : MMTCInstance} {S : Finset Point2} (hopt : IsOptimal I S)
    {p s s' : Point2} (hp : p ∈ I.stations) (hs : s ∈ S) (hs' : s' ∈ S)
    (hs'_orig : stationDist I.stations I.stations_nonempty s' = dist s' p)
    (ha'_pos : 0 < dist s' p) (ha'_le : dist s' p ≤ dist s p / 2)
    (ha_le : dist s p ≤ I.radius / 2) :
    IsPreconnected
      (Metric.closedBall s' I.radius \
        (Metric.closedBall p I.radius ∪ Metric.closedBall s I.radius)) ∧
    coveredHalfAngle I.radius (dist s p) ≤ rayAngle (s - p) (s' - p) ∧
    Real.arccos (13 / 20) ≤
      min (2 * coveredHalfAngle I.radius (dist s' p))
        (rayAngle (s - p) (s' - p) + coveredHalfAngle I.radius (dist s' p) -
          coveredHalfAngle I.radius (dist s p)) := by
  classical
  set r := I.radius
  have hr : 0 < r := I.radius_pos
  set a := dist s p
  set a' := dist s' p
  have ha_pos : 0 < a := by linarith only [ha'_pos, ha'_le]
  have hs'_ne_s : s' ≠ s := by
    intro heq
    have h1 : a' = a := by dsimp only [a, a']; rw [heq]
    linarith only [h1, ha'_pos, ha'_le]
  let Φ : Point2 → Point2 := fun q ↦
    if 0 ≤ alignFrame p s s' 1 then alignFrame p s q else reflectY (alignFrame p s q)
  let Ψ : Point2 → Point2 := fun w ↦
    if 0 ≤ alignFrame p s s' 1 then unalignFrame p s w else unalignFrame p s (reflectY w)
  have hΦ_dist : ∀ q₁ q₂ : Point2, dist (Φ q₁) (Φ q₂) = dist q₁ q₂ := by
    intro q₁ q₂; dsimp only [Φ]; split_ifs
    · exact dist_alignFrame ha_pos q₁ q₂
    · rw [dist_reflectY, dist_alignFrame ha_pos]
  have hΦΨ : ∀ w : Point2, Φ (Ψ w) = w := by
    intro w; dsimp only [Φ, Ψ]; split_ifs
    · exact alignFrame_unalignFrame ha_pos w
    · rw [alignFrame_unalignFrame ha_pos, reflectY_invol]
  have hΨΦ : ∀ q : Point2, Ψ (Φ q) = q := by
    intro q; dsimp only [Φ, Ψ]; split_ifs
    · exact unalignFrame_alignFrame ha_pos q
    · rw [reflectY_invol, unalignFrame_alignFrame ha_pos]
  have hΦ_p : Φ p = 0 := by
    dsimp only [Φ]; split_ifs
    · exact alignFrame_self p s
    · rw [alignFrame_self]; apply point2_ext <;> simp
  have hΦ_s : Φ s = mkPoint a 0 := by
    dsimp only [Φ]; split_ifs
    · exact alignFrame_s ha_pos
    · rw [alignFrame_s ha_pos]; apply point2_ext <;> simp [a]
  have hΦ_s'_y : 0 ≤ Φ s' 1 := by
    dsimp only [Φ]; split_ifs with h
    · exact h
    · simp only [reflectY_one]; linarith only [lt_of_not_ge h]
  set x' := Φ s' 0
  set y' := Φ s' 1
  have hs'_eq : Φ s' = mkPoint x' y' := point2_ext rfl rfl
  have hs'_sq : x' ^ 2 + y' ^ 2 = a' ^ 2 := by
    have h1 : dist (Φ s') 0 = a' := by rw [← hΦ_p, hΦ_dist]
    have h2 := dist_sq_eq (Φ s') 0
    simp only [PiLp.zero_apply, sub_zero] at h2
    rw [h1] at h2
    exact h2.symm
  -- Step 1: Rule out the two-region condition a'² ≤ a * x' - 2 * h * y'
  set h := Real.sqrt (r ^ 2 - a ^ 2 / 4)
  have hnot_two : a * x' - 2 * h * y' < a' ^ 2 := by
    by_contra hge
    push Not at hge
    obtain ⟨q₁, q₂, hq_cost, hq_cov⟩ :=
      canonical_two_regions_covered_cheaper hr ha'_pos ha'_le ha_le hΦ_s'_y hs'_sq hge
    let S' : Finset Point2 := insert p (insert (Ψ q₁) (insert (Ψ q₂) (S.erase s')))
    have hS'_feas : IsFeasible I S' := by
      rw [isFeasible_iff]
      intro t ht
      obtain ⟨u, huS, hut⟩ := (isFeasible_iff.mp hopt.feasible) t ht
      by_cases hus' : u = s'
      · subst hus'
        by_cases htp : dist t p ≤ r
        · exact ⟨p, Finset.mem_insert_self _ _, by simpa [dist_comm] using htp⟩
        by_cases hts : dist t s ≤ r
        · refine ⟨s, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hs'_ne_s.symm, hs⟩))), ?_⟩
          simpa [dist_comm] using hts
        push Not at htp hts
        have hΦt_mem : Φ t ∈ Metric.closedBall (mkPoint x' y') r \
            (Metric.closedBall 0 r ∪ Metric.closedBall (mkPoint a 0) r) := by
          refine ⟨Metric.mem_closedBall.mpr ?_, ?_⟩
          · rw [← hs'_eq, hΦ_dist, dist_comm]; exact hut
          · rintro (hc | hc)
            · rw [Metric.mem_closedBall, ← hΦ_p, hΦ_dist] at hc; linarith only [hc, htp]
            · rw [Metric.mem_closedBall, ← hΦ_s, hΦ_dist] at hc; linarith only [hc, hts]
        rcases hq_cov (Φ t) hΦt_mem with hc1 | hc2
        · refine ⟨Ψ q₁, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_⟩
          rw [← hΦ_dist, hΦΨ]; exact hc1
        · refine ⟨Ψ q₂, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_self _ _)), ?_⟩
          rw [← hΦ_dist, hΦΨ]; exact hc2
      · exact ⟨u, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hus', huS⟩))), hut⟩
    have hcost_S' : totalCost I S' < totalCost I S := by
      have h1 := totalCost_insert_station I (insert (Ψ q₁) (insert (Ψ q₂) (S.erase s'))) hp
      have h2 := totalCost_insert_le I (insert (Ψ q₂) (S.erase s')) (Ψ q₁)
      have h3 := totalCost_insert_le I (S.erase s') (Ψ q₂)
      have h4 : stationDist I.stations I.stations_nonempty (Ψ q₁) ≤ dist q₁ 0 := by
        calc stationDist I.stations I.stations_nonempty (Ψ q₁)
            ≤ dist (Ψ q₁) p := stationDist_le hp
          _ = dist q₁ 0 := by rw [← hΦ_dist, hΦΨ, hΦ_p]
      have h5 : stationDist I.stations I.stations_nonempty (Ψ q₂) ≤ dist q₂ 0 := by
        calc stationDist I.stations I.stations_nonempty (Ψ q₂)
            ≤ dist (Ψ q₂) p := stationDist_le hp
          _ = dist q₂ 0 := by rw [← hΦ_dist, hΦΨ, hΦ_p]
      have h6 := totalCost_erase I hs'
      rw [hs'_orig] at h6
      linarith only [h1, h2, h3, h4, h5, h6, hq_cost]
    linarith only [hcost_S', hopt.cost_le hS'_feas]
  have hpre : IsPreconnected
      (Metric.closedBall s' r \ (Metric.closedBall p r ∪ Metric.closedBall s r)) := by
    by_contra hdisc
    have hΨ_cont : Continuous Ψ := by
      dsimp only [Ψ]; split_ifs
      · exact continuous_unalignFrame p s
      · exact (continuous_unalignFrame p s).comp continuous_reflectY
    have himg : Φ '' (Metric.closedBall s' r \ (Metric.closedBall p r ∪ Metric.closedBall s r)) =
        Metric.closedBall (mkPoint x' y') r \
          (Metric.closedBall 0 r ∪ Metric.closedBall (mkPoint a 0) r) := by
      ext w; constructor
      · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
        refine ⟨Metric.mem_closedBall.mpr
          (by rw [← hs'_eq, hΦ_dist]; exact Metric.mem_closedBall.mp h1), ?_⟩
        rintro (hc | hc)
        · apply h2; left; rw [Metric.mem_closedBall] at hc ⊢; rwa [← hΦ_p, hΦ_dist] at hc
        · apply h2; right; rw [Metric.mem_closedBall] at hc ⊢; rwa [← hΦ_s, hΦ_dist] at hc
      · rintro ⟨h1, h2⟩
        refine ⟨Ψ w, ⟨Metric.mem_closedBall.mpr
          (by rw [← hΦ_dist, hΦΨ, hs'_eq]; exact Metric.mem_closedBall.mp h1), ?_⟩, hΦΨ w⟩
        rintro (hc | hc)
        · apply h2; left; rw [Metric.mem_closedBall] at hc ⊢
          rw [← hΦ_dist, hΦΨ, hΦ_p] at hc; exact hc
        · apply h2; right; rw [Metric.mem_closedBall] at hc ⊢
          rw [← hΦ_dist, hΦΨ, hΦ_s] at hc; exact hc
    have hdisc' : ¬ IsPreconnected (Metric.closedBall (mkPoint x' y') r \
        (Metric.closedBall 0 r ∪ Metric.closedBall (mkPoint a 0) r)) := by
      intro hp'
      apply hdisc
      have : Ψ '' (Metric.closedBall (mkPoint x' y') r \
          (Metric.closedBall 0 r ∪ Metric.closedBall (mkPoint a 0) r)) =
          Metric.closedBall s' r \ (Metric.closedBall p r ∪ Metric.closedBall s r) := by
        rw [← himg, Set.image_image]; simp [hΨΦ]
      rw [← this]
      exact hp'.image Ψ hΨ_cont.continuousOn
    have hu := u_minus_in_of_not_isPreconnected hr ha'_pos ha'_le ha_le hs'_sq hdisc'
    linarith only [hu, hnot_two]
  -- Step 2: Prove x' / a' ≤ (r + 5a/4) / (2r + a), i.e., angle ≥ coveredHalfAngle r a
  have hcos_eq : ((s - p) 0 * (s' - p) 0 + (s - p) 1 * (s' - p) 1) / (‖s - p‖ * ‖s' - p‖) =
      x' / a' := by
    have hns : ‖s - p‖ = a := (dist_eq_norm s p).symm
    have hns' : ‖s' - p‖ = a' := (dist_eq_norm s' p).symm
    rw [hns, hns']
    have hx'_val : x' = ((s 0 - p 0) * (s' 0 - p 0) + (s 1 - p 1) * (s' 1 - p 1)) / a := by
      dsimp only [x', Φ]
      split_ifs <;> simp only [a, reflectY_zero, alignFrame_zero]
    rw [hx'_val]
    change ((s 0 - p 0) * (s' 0 - p 0) + (s 1 - p 1) * (s' 1 - p 1)) / (a * a') =
      ((s 0 - p 0) * (s' 0 - p 0) + (s 1 - p 1) * (s' 1 - p 1)) / a / a'
    rw [div_div]
  have hcos_bound : x' / a' ≤ (r + 5 * a / 4) / (2 * r + a) := by
    by_contra hgt
    push Not at hgt
    set c_crit := ((r + a') ^ 2 + a ^ 2 - r ^ 2) / (2 * a * (r + a'))
    have hc_le : c_crit ≤ (r + 5 * a / 4) / (2 * r + a) := by
      dsimp only [c_crit]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hdiff : (r + 5 * a / 4) * (2 * a * (r + a')) -
          ((r + a') ^ 2 + a ^ 2 - r ^ 2) * (2 * r + a) =
          (a - 2 * a') * (2 * r ^ 2 + 1 / 2 * a * r + a' * r + 1 / 2 * a * a' - a ^ 2) := by ring
      have h1 : 0 ≤ a - 2 * a' := by linarith only [ha'_le]
      have h2 : 0 ≤ 2 * r ^ 2 + 1 / 2 * a * r + a' * r + 1 / 2 * a * a' - a ^ 2 := by
        nlinarith only [hr, ha_pos, ha_le, ha'_pos]
      nlinarith only [hdiff, h1, h2]
    have hc_pos : 0 < c_crit := by
      dsimp only [c_crit]
      have : 0 < (r + a') ^ 2 + a ^ 2 - r ^ 2 := by nlinarith only [hr, ha'_pos, ha_pos]
      positivity
    have hc_lt_1 : c_crit < 1 := by
      have h13 : (r + 5 * a / 4) / (2 * r + a) ≤ 13 / 20 := by
        rw [div_le_iff₀ (by positivity)]; linarith only [ha_le]
      linarith only [hc_le, h13]
    have hx'_gt : c_crit < x' / a' := lt_of_le_of_lt hc_le hgt
    have hx'_pos : 0 < x' := by
      have : 0 < x' / a' := lt_trans hc_pos hx'_gt
      exact (div_pos_iff_of_pos_right ha'_pos).mp this
    set s_crit := Real.sqrt (1 - c_crit ^ 2)
    have hsc_sq : s_crit ^ 2 = 1 - c_crit ^ 2 := Real.sq_sqrt (by nlinarith only [hc_pos, hc_lt_1])
    have hsc_pos : 0 < s_crit := Real.sqrt_pos.mpr (by nlinarith only [hc_pos, hc_lt_1])
    let s_rot : Point2 := mkPoint (a' * c_crit) (a' * s_crit)
    have hs_rot_norm : dist s_rot 0 = a' := by
      have hsq : dist s_rot 0 ^ 2 = a' ^ 2 := by
        rw [dist_sq_eq]; simp only [s_rot, mkPoint_zero, mkPoint_one, PiLp.zero_apply, sub_zero]
        nlinarith only [hsc_sq]
      nlinarith only [hsq, ha'_pos, dist_nonneg (x := s_rot) (y := 0)]
    have hstrict_cov : ∀ w ∈ Metric.closedBall (mkPoint x' y') r \
        (Metric.closedBall 0 r ∪ Metric.closedBall (mkPoint a 0) r),
        dist w s_rot < r := by
      intro w hw
      have hw1 : (w 0 - x') ^ 2 + (w 1 - y') ^ 2 ≤ r ^ 2 := by
        have hw1' := (dist_le_iff_sq_le hr.le).mp (Metric.mem_closedBall.mp hw.1)
        simpa only [mkPoint_zero, mkPoint_one] using hw1'
      have hw0 : r < dist w 0 := by
        by_contra hle; push Not at hle; exact hw.2 (Or.inl (Metric.mem_closedBall.mpr hle))
      have hws : r < dist w (mkPoint a 0) := by
        by_contra hle; push Not at hle; exact hw.2 (Or.inr (Metric.mem_closedBall.mpr hle))
      have hw0_sq : r ^ 2 < w 0 ^ 2 + w 1 ^ 2 := by
        have := dist_sq_eq w 0; simp only [PiLp.zero_apply, sub_zero] at this
        nlinarith only [this, hw0, hr]
      have hws_sq : r ^ 2 < (w 0 - a) ^ 2 + w 1 ^ 2 := by
        have := dist_sq_eq w (mkPoint a 0); simp only [mkPoint_zero, mkPoint_one, sub_zero] at this
        nlinarith only [this, hws, hr]
      have hw1_pos : 0 < w 1 := by
        by_contra hle; push Not at hle
        have hdot_in : a' ^ 2 < 2 * w 0 * x' + 2 * w 1 * y' := by
          nlinarith only [hw1, hw0_sq, hs'_sq]
        have hdot_s : 2 * w 0 * (a - x') - 2 * w 1 * y' < a ^ 2 - a' ^ 2 := by
          nlinarith only [hw1, hws_sq, hs'_sq]
        have hw0_pos : 0 < w 0 := by nlinarith only [hdot_in, hle, hΦ_s'_y, ha'_pos, hx'_pos]
        have hw0_lt : w 0 < a := by
          have hax : a / 2 ≤ a - x' := by
            have : x' ≤ a' := by nlinarith only [hs'_sq, ha'_pos]
            linarith only [this, ha'_le]
          nlinarith only [hdot_s, hle, hΦ_s'_y, hax, ha_pos, ha'_pos]
        have hh_sq : h ^ 2 = r ^ 2 - a ^ 2 / 4 :=
          Real.sq_sqrt (by nlinarith only [hr, ha_pos, ha_le])
        have hh_pos : 0 < h := Real.sqrt_pos.mpr (by nlinarith only [hr, ha_pos, ha_le])
        have hwy_lt : w 1 < -h := by
          by_cases hxmid : w 0 ≤ a / 2
          · have : h ^ 2 < (-w 1) ^ 2 := by nlinarith only [hw0_sq, hh_sq, hw0_pos, hxmid]
            nlinarith only [this, hh_pos, hle]
          · have : h ^ 2 < (-w 1) ^ 2 := by nlinarith only [hws_sq, hh_sq, hxmid, hw0_lt]
            nlinarith only [this, hh_pos, hle]
        by_cases hxmid : w 0 ≤ a / 2
        · nlinarith only [hdot_in, hxmid, hwy_lt, hx'_pos, hΦ_s'_y, hnot_two]
        · have hax : 0 < a - x' := by
            have : x' ≤ a' := by nlinarith only [hs'_sq, ha'_pos]
            linarith only [this, ha'_le, ha'_pos]
          nlinarith only [hdot_s, hxmid, hwy_lt, hax, hΦ_s'_y, hnot_two]
      set R := dist w 0
      have hR_sq : w 0 ^ 2 + w 1 ^ 2 = R ^ 2 := by
        have := dist_sq_eq w 0; simp only [PiLp.zero_apply, sub_zero] at this; exact this.symm
      have hR_le : R ≤ r + a' := by
        have htri := dist_triangle w (mkPoint x' y') 0
        have hs'0 : dist (mkPoint x' y') 0 = a' := by
          have := dist_sq_eq (mkPoint x' y') 0
          simp only [mkPoint_zero, mkPoint_one, PiLp.zero_apply, sub_zero] at this
          nlinarith only [this, hs'_sq, ha'_pos, dist_nonneg (x := mkPoint x' y') (y := 0)]
        have hwin : dist w (mkPoint x' y') ≤ r := Metric.mem_closedBall.mp hw.1
        linarith only [htri, hwin, hs'0]
      have hw0_lt_crit : w 0 < R * c_crit := by
        have h1 : 2 * a * w 0 < R ^ 2 + a ^ 2 - r ^ 2 := by nlinarith only [hws_sq, hR_sq]
        have h2 : (R ^ 2 + a ^ 2 - r ^ 2) * (r + a') ≤ ((r + a') ^ 2 + a ^ 2 - r ^ 2) * R := by
          have hfact : ((r + a') ^ 2 + a ^ 2 - r ^ 2) * R - (R ^ 2 + a ^ 2 - r ^ 2) * (r + a') =
              (r + a' - R) * (R * (r + a') + r ^ 2 - a ^ 2) := by ring
          have hnn1 : 0 ≤ r + a' - R := by linarith only [hR_le]
          have hnn2 : 0 ≤ R * (r + a') + r ^ 2 - a ^ 2 := by
            nlinarith only [hw0, hr, ha'_pos, ha_le, ha_pos]
          nlinarith only [hfact, hnn1, hnn2]
        have h3 : 2 * a * (r + a') * w 0 < ((r + a') ^ 2 + a ^ 2 - r ^ 2) * R := by
          nlinarith only [h1, h2, hr, ha'_pos]
        dsimp only [c_crit]
        have hden : 0 < 2 * a * (r + a') := by positivity
        rw [mul_div_assoc', lt_div_iff₀ hden]
        linarith only [h3]
      have hdot_lt : w 0 * x' + w 1 * y' < w 0 * (a' * c_crit) + w 1 * (a' * s_crit) := by
        have hx'c : a' * c_crit < x' := by
          have h1 := (lt_div_iff₀ ha'_pos).mp hx'_gt
          linarith only [h1]
        have hsy : y' < a' * s_crit := by
          have hsq : y' ^ 2 < (a' * s_crit) ^ 2 := by
            have h1 : (a' * c_crit) ^ 2 < x' ^ 2 := by
              nlinarith only [hx'c, mul_pos ha'_pos hc_pos]
            nlinarith only [hs'_sq, hsc_sq, h1]
          have ha's_pos : 0 < a' * s_crit := mul_pos ha'_pos hsc_pos
          nlinarith only [hsq, hΦ_s'_y, ha's_pos]
        have h1 : x' ^ 2 - (a' * c_crit) ^ 2 = (a' * s_crit) ^ 2 - y' ^ 2 := by
          nlinarith only [hs'_sq, hsc_sq]
        have h2 : (x' - a' * c_crit) * (x' + a' * c_crit) =
            (a' * s_crit - y') * (a' * s_crit + y') := by linarith only [h1]
        have hpos_dx : 0 < x' - a' * c_crit := by linarith only [hx'c]
        have hpos_dy : 0 < a' * s_crit - y' := by linarith only [hsy]
        have hslope : w 0 * (a' * s_crit + y') < w 1 * (x' + a' * c_crit) := by
          by_cases hw0_nn : 0 ≤ w 0
          · have hwy : R * s_crit < w 1 := by
              have : (R * s_crit) ^ 2 < w 1 ^ 2 := by
                nlinarith only [hR_sq, hsc_sq, hw0_lt_crit, hw0_nn]
              nlinarith only [this, hw1_pos, mul_pos (lt_trans hr hw0) hsc_pos]
            have hA : w 0 * (a' * s_crit) < w 1 * (a' * c_crit) := by
              have hm1 : w 0 * s_crit < R * c_crit * s_crit :=
                mul_lt_mul_of_pos_right hw0_lt_crit hsc_pos
              have hm2 : R * s_crit * c_crit < w 1 * c_crit :=
                mul_lt_mul_of_pos_right hwy hc_pos
              nlinarith only [hm1, hm2, ha'_pos]
            have hB : w 0 * y' < w 1 * x' := by
              have hm1 : w 0 * y' ≤ w 0 * (a' * s_crit) :=
                mul_le_mul_of_nonneg_left hsy.le hw0_nn
              have hm2 : w 1 * (a' * c_crit) < w 1 * x' :=
                mul_lt_mul_of_pos_left hx'c hw1_pos
              linarith only [hm1, hA, hm2]
            linarith only [hA, hB]
          · push Not at hw0_nn
            have h1' : w 0 * (a' * s_crit + y') < 0 :=
              mul_neg_of_neg_of_pos hw0_nn (by linarith only [mul_pos ha'_pos hsc_pos, hΦ_s'_y])
            have h2' : 0 < w 1 * (x' + a' * c_crit) :=
              mul_pos hw1_pos (by linarith only [hx'_pos, mul_pos ha'_pos hc_pos])
            linarith only [h1', h2']
        have hprod : (x' + a' * c_crit) * (w 0 * (x' - a' * c_crit)) <
            (x' + a' * c_crit) * (w 1 * (a' * s_crit - y')) := by
          have hrew : (x' + a' * c_crit) * (w 0 * (x' - a' * c_crit)) =
              w 0 * (a' * s_crit + y') * (a' * s_crit - y') := by
            calc (x' + a' * c_crit) * (w 0 * (x' - a' * c_crit))
                = w 0 * ((x' - a' * c_crit) * (x' + a' * c_crit)) := by ring
              _ = w 0 * ((a' * s_crit - y') * (a' * s_crit + y')) := by rw [h2]
              _ = w 0 * (a' * s_crit + y') * (a' * s_crit - y') := by ring
          rw [hrew]
          have hm := mul_lt_mul_of_pos_right hslope hpos_dy
          linarith only [hm]
        have hsum_pos : 0 < x' + a' * c_crit := by linarith only [hx'_pos, mul_pos ha'_pos hc_pos]
        nlinarith only [hprod, hsum_pos]
      have hsq_rot : dist w s_rot ^ 2 < r ^ 2 := by
        rw [dist_sq_eq]; simp only [s_rot, mkPoint_zero, mkPoint_one]
        have h1' : (w 0 - a' * c_crit) ^ 2 + (w 1 - a' * s_crit) ^ 2 =
            w 0 ^ 2 + w 1 ^ 2 + a' ^ 2 - 2 * (w 0 * (a' * c_crit) + w 1 * (a' * s_crit)) := by
          nlinarith only [hsc_sq]
        have h2' : (w 0 - x') ^ 2 + (w 1 - y') ^ 2 =
            w 0 ^ 2 + w 1 ^ 2 + a' ^ 2 - 2 * (w 0 * x' + w 1 * y') := by
          nlinarith only [hs'_sq]
        nlinarith only [h1', h2', hw1, hdot_lt]
      nlinarith only [hsq_rot, hr, dist_nonneg (x := w) (y := s_rot)]
    let U_rem : Finset Point2 :=
      I.targets.filter (fun t ↦ dist s' t ≤ r ∧ r < dist t p ∧ r < dist t s)
    by_cases hU : U_rem = ∅
    · let S' : Finset Point2 := insert p (S.erase s')
      have hS'_feas : IsFeasible I S' := by
        rw [isFeasible_iff]
        intro t ht
        obtain ⟨u, huS, hut⟩ := (isFeasible_iff.mp hopt.feasible) t ht
        by_cases hus' : u = s'
        · subst hus'
          by_cases htp : dist t p ≤ r
          · exact ⟨p, Finset.mem_insert_self _ _, by simpa [dist_comm] using htp⟩
          by_cases hts : dist t s ≤ r
          · exact ⟨s, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hs'_ne_s.symm, hs⟩),
              by simpa [dist_comm] using hts⟩
          push Not at htp hts
          exfalso
          have hmem : t ∈ U_rem := Finset.mem_filter.mpr ⟨ht, hut, htp, hts⟩
          rw [hU] at hmem
          exact Finset.notMem_empty t hmem
        · exact ⟨u, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hus', huS⟩), hut⟩
      have hcost_S' : totalCost I S' < totalCost I S := by
        have h1 := totalCost_insert_station I (S.erase s') hp
        have h2 := totalCost_erase I hs'
        rw [hs'_orig] at h2
        linarith only [h1, h2, ha'_pos]
      linarith only [hcost_S', hopt.cost_le hS'_feas]
    · have hUne : U_rem.Nonempty := Finset.nonempty_iff_ne_empty.mpr hU
      have hU_strict : ∀ t ∈ U_rem, dist (Φ t) s_rot < r := by
        intro t ht
        obtain ⟨_, hst, htp, hts⟩ := Finset.mem_filter.mp ht
        apply hstrict_cov (Φ t)
        refine ⟨Metric.mem_closedBall.mpr ?_, ?_⟩
        · rw [← hs'_eq, hΦ_dist, dist_comm]; exact hst
        · rintro (hc | hc)
          · rw [Metric.mem_closedBall, ← hΦ_p, hΦ_dist] at hc; linarith only [hc, htp]
          · rw [Metric.mem_closedBall, ← hΦ_s, hΦ_dist] at hc; linarith only [hc, hts]
      let η : ℝ := U_rem.inf' hUne (fun t ↦ r - dist (Φ t) s_rot)
      have hη_pos : 0 < η := by
        rw [Finset.lt_inf'_iff]
        intro t ht
        linarith only [hU_strict t ht]
      let δ_sh : ℝ := min (1 / 2) (η / (2 * a'))
      have hδ_pos : 0 < δ_sh := lt_min (by norm_num) (by positivity)
      have hδ_le_half : δ_sh ≤ 1 / 2 := min_le_left _ _
      have hδ_le_eta : δ_sh * a' ≤ η / 2 := by
        have := min_le_right (1 / 2) (η / (2 * a'))
        have hm := mul_le_mul_of_nonneg_right this ha'_pos.le
        have : η / (2 * a') * a' = η / 2 := by field_simp [ha'_pos.ne']
        linarith only [hm, this]
      let s_shr : Point2 := (1 - δ_sh) • s_rot
      have hs_shr_norm : dist s_shr 0 < a' := by
        have h1 : dist s_shr 0 = (1 - δ_sh) * a' := by
          have hnn : 0 ≤ 1 - δ_sh := by linarith only [hδ_le_half]
          simp only [s_shr, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hnn]
          rw [← dist_zero_right, hs_rot_norm]
        nlinarith only [h1, hδ_pos, ha'_pos]
      have hs_shr_step : dist s_rot s_shr ≤ η / 2 := by
        have h1 : s_rot - s_shr = δ_sh • s_rot := by simp only [s_shr]; module
        rw [dist_eq_norm, h1, norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ_pos.le,
          ← dist_zero_right, hs_rot_norm]
        exact hδ_le_eta
      let S' : Finset Point2 := insert p (insert (Ψ s_shr) (S.erase s'))
      have hS'_feas : IsFeasible I S' := by
        rw [isFeasible_iff]
        intro t ht
        obtain ⟨u, huS, hut⟩ := (isFeasible_iff.mp hopt.feasible) t ht
        by_cases hus' : u = s'
        · subst hus'
          by_cases htp : dist t p ≤ r
          · exact ⟨p, Finset.mem_insert_self _ _, by simpa [dist_comm] using htp⟩
          by_cases hts : dist t s ≤ r
          · exact ⟨s, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨hs'_ne_s.symm, hs⟩)), by simpa [dist_comm] using hts⟩
          push Not at htp hts
          have htU : t ∈ U_rem := Finset.mem_filter.mpr ⟨ht, hut, htp, hts⟩
          have hη_le : η ≤ r - dist (Φ t) s_rot := Finset.inf'_le _ htU
          refine ⟨Ψ s_shr, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_⟩
          rw [← hΦ_dist, hΦΨ, dist_comm]
          have htri := dist_triangle (Φ t) s_rot s_shr
          linarith only [htri, hη_le, hs_shr_step, hη_pos]
        · exact ⟨u, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨hus', huS⟩)), hut⟩
      have hcost_S' : totalCost I S' < totalCost I S := by
        have h1 := totalCost_insert_station I (insert (Ψ s_shr) (S.erase s')) hp
        have h2 := totalCost_insert_le I (S.erase s') (Ψ s_shr)
        have h3 : stationDist I.stations I.stations_nonempty (Ψ s_shr) ≤ dist s_shr 0 := by
          calc stationDist I.stations I.stations_nonempty (Ψ s_shr)
              ≤ dist (Ψ s_shr) p := stationDist_le hp
            _ = dist s_shr 0 := by rw [← hΦ_dist, hΦΨ, hΦ_p]
        have h4 := totalCost_erase I hs'
        rw [hs'_orig] at h4
        linarith only [h1, h2, h3, h4, hs_shr_norm]
      linarith only [hcost_S', hopt.cost_le hS'_feas]
  have hang_ge : coveredHalfAngle r a ≤ rayAngle (s - p) (s' - p) := by
    unfold coveredHalfAngle rayAngle
    rw [hcos_eq]
    exact Real.arccos_le_arccos hcos_bound
  have harc_le : Real.arccos (13 / 20) ≤ coveredHalfAngle r a' :=
    arccos_le_coveredHalfAngle hr ha'_pos.le (by linarith only [ha'_le, ha_le, hr])
  refine ⟨hpre, hang_ge, ?_⟩
  apply le_min
  · linarith only [harc_le, Real.arccos_nonneg (13 / 20)]
  · linarith only [hang_ge, harc_le]

/-- Octant index in `Fin 8` for a planar vector, used for elementary pigeonhole angle packing. -/
private noncomputable def octantIndex (v : Point2) : Fin 8 :=
  let sx : Bool := decide (0 ≤ v 0)
  let sy : Bool := decide (0 ≤ v 1)
  let diag : Bool := decide (|v 1| ≤ |v 0|)
  match sx, sy, diag with
  | true,  true,  true  => 0
  | true,  true,  false => 1
  | false, true,  false => 2
  | false, true,  true  => 3
  | false, false, true  => 4
  | false, false, false => 5
  | true,  false, false => 6
  | true,  false, true  => 7

private theorem same_sign_abs_mul {x y : ℝ} (h : (0 ≤ x ↔ 0 ≤ y)) : |x| * |y| = x * y := by
  by_cases hx : 0 ≤ x
  · have hy : 0 ≤ y := h.mp hx
    rw [abs_of_nonneg hx, abs_of_nonneg hy]
  · have hy : ¬ 0 ≤ y := fun hy ↦ hx (h.mpr hy)
    rw [abs_of_neg (lt_of_not_ge hx), abs_of_neg (lt_of_not_ge hy)]
    ring

/-- Two nonzero vectors in the same octant satisfy `⟨u, v⟩ / (‖u‖ * ‖v‖) > 13 / 20` (in fact
`≥ 1 / √2`). -/
private theorem dot_gt_of_same_octant {u v : Point2} (hu : u ≠ 0) (hv : v ≠ 0)
    (hoct : octantIndex u = octantIndex v) :
    13 / 20 < (u 0 * v 0 + u 1 * v 1) / (‖u‖ * ‖v‖) := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := (norm_sq_eq u).symm
  have hv_sq : v 0 ^ 2 + v 1 ^ 2 = ‖v‖ ^ 2 := (norm_sq_eq v).symm
  have hcore : ∀ (a₁ b₁ a₂ b₂ : ℝ), 0 ≤ b₁ → b₁ ≤ a₁ → 0 ≤ b₂ → b₂ ≤ a₂ →
      0 < a₁ ^ 2 + b₁ ^ 2 → 0 < a₂ ^ 2 + b₂ ^ 2 →
      (13 / 20) ^ 2 * ((a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2)) < (a₁ * a₂ + b₁ * b₂) ^ 2 ∧
      0 ≤ a₁ * a₂ + b₁ * b₂ := by
    intro a₁ b₁ a₂ b₂ hb₁ hba₁ hb₂ hba₂ hp₁ hp₂
    have hident : (a₁ * a₂ + b₁ * b₂) ^ 2 - 1 / 2 * ((a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2)) =
        1 / 2 * (a₁ ^ 2 - b₁ ^ 2) * (a₂ ^ 2 - b₂ ^ 2) + 2 * a₁ * a₂ * b₁ * b₂ := by ring
    have ha₁ : 0 ≤ a₁ := le_trans hb₁ hba₁
    have ha₂ : 0 ≤ a₂ := le_trans hb₂ hba₂
    have h1 : 0 ≤ a₁ ^ 2 - b₁ ^ 2 := by nlinarith only [hb₁, hba₁]
    have h2 : 0 ≤ a₂ ^ 2 - b₂ ^ 2 := by nlinarith only [hb₂, hba₂]
    have h3 : 0 ≤ 2 * a₁ * a₂ * b₁ * b₂ := by positivity
    have hhalf : 1 / 2 * ((a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2)) ≤ (a₁ * a₂ + b₁ * b₂) ^ 2 := by
      nlinarith only [hident, h1, h2, h3]
    have hstrict : (13 / 20) ^ 2 * ((a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2)) <
        1 / 2 * ((a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2)) := by
      have hprod : 0 < (a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2) := mul_pos hp₁ hp₂
      nlinarith only [hprod]
    exact ⟨lt_of_lt_of_le hstrict hhalf, by positivity⟩
  rw [lt_div_iff₀ (mul_pos hu_pos hv_pos)]
  have hbits : (0 ≤ u 0 ↔ 0 ≤ v 0) ∧ (0 ≤ u 1 ↔ 0 ≤ v 1) ∧ (|u 1| ≤ |u 0| ↔ |v 1| ≤ |v 0|) := by
    unfold octantIndex at hoct
    by_cases h1 : 0 ≤ u 0 <;> by_cases h2 : 0 ≤ u 1 <;> by_cases h3 : |u 1| ≤ |u 0| <;>
    by_cases h4 : 0 ≤ v 0 <;> by_cases h5 : 0 ≤ v 1 <;> by_cases h6 : |v 1| ≤ |v 0| <;>
    simp only [h1, h2, h3, h4, h5, h6, decide_true, decide_false] at hoct <;>
    first
    | exact absurd hoct (by decide)
    | exact ⟨⟨fun _ ↦ h4, fun _ ↦ h1⟩, ⟨fun _ ↦ h5, fun _ ↦ h2⟩, ⟨fun _ ↦ h6, fun _ ↦ h3⟩⟩
    | exact ⟨⟨fun _ ↦ h4, fun _ ↦ h1⟩, ⟨fun _ ↦ h5, fun _ ↦ h2⟩,
        ⟨fun h ↦ absurd h h3, fun h ↦ absurd h h6⟩⟩
    | exact ⟨⟨fun _ ↦ h4, fun _ ↦ h1⟩, ⟨fun h ↦ absurd h h2, fun h ↦ absurd h h5⟩,
        ⟨fun _ ↦ h6, fun _ ↦ h3⟩⟩
    | exact ⟨⟨fun _ ↦ h4, fun _ ↦ h1⟩, ⟨fun h ↦ absurd h h2, fun h ↦ absurd h h5⟩,
        ⟨fun h ↦ absurd h h3, fun h ↦ absurd h h6⟩⟩
    | exact ⟨⟨fun h ↦ absurd h h1, fun h ↦ absurd h h4⟩, ⟨fun _ ↦ h5, fun _ ↦ h2⟩,
        ⟨fun _ ↦ h6, fun _ ↦ h3⟩⟩
    | exact ⟨⟨fun h ↦ absurd h h1, fun h ↦ absurd h h4⟩, ⟨fun _ ↦ h5, fun _ ↦ h2⟩,
        ⟨fun h ↦ absurd h h3, fun h ↦ absurd h h6⟩⟩
    | exact ⟨⟨fun h ↦ absurd h h1, fun h ↦ absurd h h4⟩,
        ⟨fun h ↦ absurd h h2, fun h ↦ absurd h h5⟩, ⟨fun _ ↦ h6, fun _ ↦ h3⟩⟩
    | exact ⟨⟨fun h ↦ absurd h h1, fun h ↦ absurd h h4⟩,
        ⟨fun h ↦ absurd h h2, fun h ↦ absurd h h5⟩, ⟨fun h ↦ absurd h h3, fun h ↦ absurd h h6⟩⟩
  have habs_eq : |u 0| * |v 0| + |u 1| * |v 1| = u 0 * v 0 + u 1 * v 1 := by
    rw [same_sign_abs_mul hbits.1, same_sign_abs_mul hbits.2.1]
  have hau : |u 0| ^ 2 + |u 1| ^ 2 = ‖u‖ ^ 2 := by rw [sq_abs, sq_abs, hu_sq]
  have hav : |v 0| ^ 2 + |v 1| ^ 2 = ‖v‖ ^ 2 := by rw [sq_abs, sq_abs, hv_sq]
  have hres : (13 / 20) ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2) < (u 0 * v 0 + u 1 * v 1) ^ 2 ∧
      0 ≤ u 0 * v 0 + u 1 * v 1 := by
    by_cases hdu : |u 1| ≤ |u 0|
    · have hdv : |v 1| ≤ |v 0| := hbits.2.2.mp hdu
      have hc := hcore |u 0| |u 1| |v 0| |v 1| (abs_nonneg _) hdu (abs_nonneg _) hdv
        (by rw [hau]; positivity) (by rw [hav]; positivity)
      rwa [hau, hav, habs_eq] at hc
    · have hdu' : |u 0| ≤ |u 1| := le_of_not_ge hdu
      have hdv' : |v 0| ≤ |v 1| := le_of_not_ge (fun h ↦ hdu (hbits.2.2.mpr h))
      have hc := hcore |u 1| |u 0| |v 1| |v 0| (abs_nonneg _) hdu' (abs_nonneg _) hdv'
        (by linarith only [hau, sq_pos_of_pos hu_pos])
        (by linarith only [hav, sq_pos_of_pos hv_pos])
      have hswap : |u 1| * |v 1| + |u 0| * |v 0| = u 0 * v 0 + u 1 * v 1 := by
        linarith only [habs_eq]
      have hau' : |u 1| ^ 2 + |u 0| ^ 2 = ‖u‖ ^ 2 := by linarith only [hau]
      have hav' : |v 1| ^ 2 + |v 0| ^ 2 = ‖v‖ ^ 2 := by linarith only [hav]
      rwa [hau', hav', hswap] at hc
  nlinarith only [hres.1, hres.2, hu_pos, hv_pos]

/-- Strong induction helper: greedy peeling of positive-distance close sensors into at most `8`
levels of size `≤ 24`. -/
private theorem close_pos_sensor_bound_aux {I : MMTCInstance} {S : Finset Point2}
    (hopt : IsOptimal I S) {p : Point2} (hp : p ∈ I.stations) :
    ∀ (n : ℕ) (R : Finset Point2) (used : Finset (Fin 8)),
      R.card ≤ n → R ⊆ S →
      (∀ s ∈ R, stationDist I.stations I.stations_nonempty s = dist s p ∧
        0 < dist s p ∧ dist s p ≤ I.radius / 2) →
      (∀ s ∈ R, octantIndex (s - p) ∉ used) →
      R.card ≤ 24 * (8 - used.card) := by
  classical
  intro n
  induction n with
  | zero =>
    intro R used hR _ _ _
    omega
  | succ m ih =>
    intro R used hRcard hRS hR hno
    by_cases hRe : R = ∅
    · simp [hRe]
    have hRne : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr hRe
    obtain ⟨s₁, hs₁R, hs₁max⟩ := Finset.exists_max_image R (fun s ↦ dist s p) hRne
    set a₁ := dist s₁ p
    have ha₁_pos : 0 < a₁ := (hR s₁ hs₁R).2.1
    have ha₁_le : a₁ ≤ I.radius / 2 := (hR s₁ hs₁R).2.2
    let L₁ : Finset Point2 := R.filter (fun s ↦ a₁ / 2 < dist s p)
    let R' : Finset Point2 := R.filter (fun s ↦ dist s p ≤ a₁ / 2)
    have hL₁_card : L₁.card ≤ 24 := by
      apply ring_sensor_bound hopt hp ha₁_pos ha₁_le (Finset.filter_subset _ R |>.trans hRS)
      intro s hs
      obtain ⟨hsR, hgt⟩ := Finset.mem_filter.mp hs
      exact ⟨(hR s hsR).1, hgt.le, hs₁max s hsR⟩
    have hR_split : R.card = L₁.card + R'.card := by
      have h1 : L₁ ∪ R' = R := by
        ext s; simp only [L₁, R', Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          by_cases hgt : a₁ / 2 < dist s p
          · exact Or.inl ⟨h, hgt⟩
          · exact Or.inr ⟨h, le_of_not_gt hgt⟩
      have h2 : Disjoint L₁ R' := by
        rw [Finset.disjoint_left]
        intro s h1 h2
        linarith only [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
      rw [← h1, Finset.card_union_of_disjoint h2]
    have hs₁_in_L₁ : s₁ ∈ L₁ := Finset.mem_filter.mpr ⟨hs₁R, by linarith only [ha₁_pos]⟩
    have hR'_lt : R'.card ≤ m := by
      have hL₁_pos : 1 ≤ L₁.card := Finset.card_pos.mpr ⟨s₁, hs₁_in_L₁⟩
      omega
    let oct₁ := octantIndex (s₁ - p)
    have hoct₁_not : oct₁ ∉ used := hno s₁ hs₁R
    let used' := insert oct₁ used
    have hused'_card : used'.card = used.card + 1 := Finset.card_insert_of_notMem hoct₁_not
    have hused'_le : used'.card ≤ 8 := by
      have := Finset.card_le_univ used'
      simpa using this
    have hR'_no : ∀ s ∈ R', octantIndex (s - p) ∉ used' := by
      intro s hs hmem
      obtain ⟨hsR, hle⟩ := Finset.mem_filter.mp hs
      rcases Finset.mem_insert.mp hmem with heq | hold
      · have hang := (additional_angles hopt hp (hRS hs₁R) (hRS hsR) (hR s hsR).1
          (hR s hsR).2.1 hle ha₁_le).2.1
        have harc := arccos_le_coveredHalfAngle I.radius_pos ha₁_pos.le ha₁_le
        have hdot_le : ((s₁ - p) 0 * (s - p) 0 + (s₁ - p) 1 * (s - p) 1) /
            (‖s₁ - p‖ * ‖s - p‖) ≤ 13 / 20 := by
          have h1 : Real.arccos (13 / 20) ≤ rayAngle (s₁ - p) (s - p) := le_trans harc hang
          unfold rayAngle at h1
          have hcos := Real.strictAntiOn_cos.antitoneOn
            ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
            ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ h1
          set ratio := ((s₁ - p) 0 * (s - p) 0 + (s₁ - p) 1 * (s - p) 1) /
            (‖s₁ - p‖ * ‖s - p‖)
          have hcs : -1 ≤ ratio ∧ ratio ≤ 1 := by
            have hcs2 : ((s₁ - p) 0 * (s - p) 0 + (s₁ - p) 1 * (s - p) 1) ^ 2 ≤
                (‖s₁ - p‖ * ‖s - p‖) ^ 2 := by
              have h1' := norm_sq_eq (s₁ - p)
              have h2' := norm_sq_eq (s - p)
              nlinarith only [h1', h2',
                sq_nonneg ((s₁ - p) 0 * (s - p) 1 - (s₁ - p) 1 * (s - p) 0)]
            have hnp : 0 < ‖s₁ - p‖ * ‖s - p‖ := by
              rw [← dist_eq_norm, ← dist_eq_norm]
              exact mul_pos ha₁_pos (hR s hsR).2.1
            dsimp only [ratio]
            constructor
            · rw [le_div_iff₀ hnp]; nlinarith only [hcs2, hnp]
            · rw [div_le_iff₀ hnp]; nlinarith only [hcs2, hnp]
          rw [Real.cos_arccos hcs.1 hcs.2, Real.cos_arccos (by norm_num) (by norm_num)] at hcos
          exact hcos
        have hne1 : s₁ - p ≠ 0 := by rw [sub_ne_zero]; exact dist_pos.mp ha₁_pos
        have hne2 : s - p ≠ 0 := by rw [sub_ne_zero]; exact dist_pos.mp (hR s hsR).2.1
        have hdot_gt := dot_gt_of_same_octant hne1 hne2 heq.symm
        linarith only [hdot_le, hdot_gt]
      · exact hno s hsR hold
    have hR'_bound := ih R' used' hR'_lt (Finset.filter_subset _ R |>.trans hRS)
      (fun s hs ↦ hR s (Finset.mem_filter.mp hs).1) hR'_no
    omega

/-- **Lemma 5.3 (`lemma:close-sensor-bound`, `main.tex:582-585, 739-758`)**:
In any optimal solution `S`, the number of sensors originating from a particular station `p`
whose moving distances are at most `r / 2` is at most a universal constant (explicitly `193`:
at most `1` sensor at `p` itself, plus at most `8` angularly separated levels of at most `24`
sensors each). -/
theorem close_sensor_bound {I : MMTCInstance} {S : Finset Point2} (hopt : IsOptimal I S)
    {p : Point2} (hp : p ∈ I.stations) {R : Finset Point2} (hRS : R ⊆ S)
    (hR : ∀ s ∈ R, stationDist I.stations I.stations_nonempty s = dist s p ∧
      dist s p ≤ I.radius / 2) :
    R.card ≤ 193 := by
  classical
  let Rpos : Finset Point2 := R.filter (fun s ↦ 0 < dist s p)
  have hRpos_bound : Rpos.card ≤ 192 := by
    have h := close_pos_sensor_bound_aux hopt hp Rpos.card Rpos ∅ le_rfl
      (Finset.filter_subset _ R |>.trans hRS)
      (fun s hs ↦ by
        obtain ⟨hsR, hpos⟩ := Finset.mem_filter.mp hs
        exact ⟨(hR s hsR).1, hpos, (hR s hsR).2⟩)
      (fun _ _ ↦ Finset.notMem_empty _)
    simpa using h
  have hsub : R ⊆ insert p Rpos := by
    intro s hs
    by_cases hsp : s = p
    · rw [hsp]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hs, dist_pos.mpr hsp⟩)
  calc R.card
      ≤ (insert p Rpos).card := Finset.card_le_card hsub
    _ ≤ Rpos.card + 1 := Finset.card_insert_le _ _
    _ ≤ 193 := by omega

end AdditionalAnglesAndCloseBound

end Papers.arxiv_2305_03946
