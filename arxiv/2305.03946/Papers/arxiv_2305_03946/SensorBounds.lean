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

import Papers.arxiv_2305_03946.CloseSensors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Far-Sensor, Square, Strip, and Cell Sensor Bounds

This module formalizes Lemmas 5.1 and 5.2 of Wongwattanakij, Phetmak, Jaikaeo, and
Fakcharoenphol (`arXiv:2305.03946`, Section 5) together with the repaired $O(m^2 + k)$ cell
sensor bound (Section 3.3.2, `main.tex:323`) and the formalization-note counterexample for the
$\sqrt{r/2}$ scale typo (`main.tex:536, 542`):

- **Lemma 5.2 (`lemma:far-sensor-bound`, `main.tex:541-578`)**: `far_sensor_bound` — in any
  optimal solution, a square of side length $r/\sqrt{2}$ contains at most $126$ far sensors
  (sensors whose moving distance is at least $r/2$).
- **Scale-typo counterexample (`main.tex:536, 542`)**: `counterexample_sqrt_r_over_2_side_length`
  — for literal side length $\sqrt{r/2}$, the number of far sensors in a single square is
  unbounded as $r \to 0^+$ (coinciding with $r/\sqrt{2}$ at $r = 1$).
- **Lemma 5.1 (`lemma:sensor-bound`, `main.tex:534-537`)**:
  - `square_sensor_bound`: at most $126 + 193 k$ sensors in any square of side $r/\sqrt{2}$.
  - `strip_sensor_bound`: at most $756 m + 193 k$ sensors in any vertical strip of size
    $r \times 2mr$.
  - `expanded_strip_sensor_bound`: at most $2268 (m + 1) + 193 k$ sensors covering any target in
    a width-$2r$ vertical strip of height $2mr$ (used for the dynamic programming state bound).
- **Repaired cell sensor bound (`main.tex:323`)**: `cell_sensor_bound` — at most
  $1134 m^2 + 193 k$ sensors in any $2mr \times 2mr$ cell.
-/

public section

namespace Papers.arxiv_2305_03946

section FarSensorBound

/-- The 21 integer offsets `(i, j)` with `|i| ≤ 2`, `|j| ≤ 2`, and `|i| + |j| ≤ 3` corresponding
to the central square `q` and its 20 adjacent squares in Figure 4 (`main.tex:549-575`). -/
private def adj21Offset (idx : Fin 21) : ℤ × ℤ :=
  match idx.1 with
  | 0  => (0, 0)
  | 1  => (-2, -1) | 2  => (-2, 0)  | 3  => (-2, 1)
  | 4  => (-1, -2) | 5  => (-1, -1) | 6  => (-1, 0) | 7  => (-1, 1) | 8  => (-1, 2)
  | 9  => (0, -2)  | 10 => (0, -1)  | 11 => (0, 1)  | 12 => (0, 2)
  | 13 => (1, -2)  | 14 => (1, -1)  | 15 => (1, 0)  | 16 => (1, 1)  | 17 => (1, 2)
  | 18 => (2, -1)  | 19 => (2, 0)   | _  => (2, 1)

private theorem adj21Offset_bounds (idx : Fin 21) :
    ((|(adj21Offset idx).1| : ℤ) ≤ 2 ∧ (|(adj21Offset idx).2| : ℤ) ≤ 2 ∧
      |(adj21Offset idx).1| + |(adj21Offset idx).2| ≤ 3) := by
  fin_cases idx <;> decide

private theorem exists_adj21Offset {i j : ℤ} (hi : |i| ≤ 2) (hj : |j| ≤ 2)
    (hsum : |i| + |j| ≤ 3) : ∃ idx : Fin 21, adj21Offset idx = (i, j) := by
  rw [abs_le] at hi hj
  have hi_cases : i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hj_cases : j = -2 ∨ j = -1 ∨ j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hi_cases with rfl | rfl | rfl | rfl | rfl <;>
  rcases hj_cases with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (exfalso; revert hsum; decide)
    | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
    | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩ | exact ⟨7, rfl⟩
    | exact ⟨8, rfl⟩ | exact ⟨9, rfl⟩ | exact ⟨10, rfl⟩ | exact ⟨11, rfl⟩
    | exact ⟨12, rfl⟩ | exact ⟨13, rfl⟩ | exact ⟨14, rfl⟩ | exact ⟨15, rfl⟩
    | exact ⟨16, rfl⟩ | exact ⟨17, rfl⟩ | exact ⟨18, rfl⟩ | exact ⟨19, rfl⟩
    | exact ⟨20, rfl⟩

/-- Every real number `u` with `|u| < 2.5` lies within `0.5` of an integer `i` with `|i| ≤ 2`,
and `|i| = 2` only when `1.5 < |u|`. -/
private theorem exists_int_round_two {u : ℝ} (hu : |u| < 5 / 2) :
    ∃ i : ℤ, |i| ≤ 2 ∧ |u - (i : ℝ)| ≤ 1 / 2 ∧ (|i| = 2 → 3 / 2 < |u|) := by
  rw [abs_lt] at hu
  by_cases h1 : u < -(3 / 2)
  · refine ⟨-2, by decide, ?_, fun _ ↦ ?_⟩
    · rw [abs_le]; norm_num; constructor <;> linarith only [hu.1, h1]
    · rw [abs_of_neg (by linarith only [h1])]; linarith only [h1]
  by_cases h2 : u ≤ -(1 / 2)
  · refine ⟨-1, by decide, ?_, fun h ↦ absurd h (by decide)⟩
    rw [abs_le]; norm_num; constructor <;> linarith only [h1, h2]
  by_cases h3 : u ≤ 1 / 2
  · refine ⟨0, by decide, ?_, fun h ↦ absurd h (by decide)⟩
    rw [abs_le]; norm_num; constructor <;> linarith only [h2, h3]
  by_cases h4 : u ≤ 3 / 2
  · refine ⟨1, by decide, ?_, fun h ↦ absurd h (by decide)⟩
    rw [abs_le]; norm_num; constructor <;> linarith only [h3, h4]
  · refine ⟨2, by decide, ?_, fun _ ↦ ?_⟩
    · rw [abs_le]; norm_num; constructor <;> linarith only [h4, hu.2]
    · rw [abs_of_pos (by linarith only [h4])]; linarith only [h4]

/-- **Lemma 5.2 (`lemma:far-sensor-bound`, `main.tex:541-578`)**:
In any optimal solution `S`, the number of sensors in a square `q` of side length `r / √2` whose
moving distances are at least `r / 2` is at most a universal constant (explicitly `126`). -/
theorem far_sensor_bound {I : MMTCInstance} {S : Finset Point2} (hopt : IsOptimal I S)
    (x₀ y₀ : ℝ) {R : Finset Point2} (hRS : R ⊆ S)
    (hR_sq : ∀ s ∈ R, s ∈ closedSquare x₀ y₀ (I.radius / Real.sqrt 2))
    (hR_far : ∀ s ∈ R, I.radius / 2 ≤ stationDist I.stations I.stations_nonempty s) :
    R.card ≤ 126 := by
  classical
  set r := I.radius
  have hr : 0 < r := I.radius_pos
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  set sd := r / Real.sqrt 2
  have hsd_pos : 0 < sd := div_pos hr hsq2_pos
  have hsd_sq : 2 * sd ^ 2 = r ^ 2 := by
    dsimp only [sd]; field_simp [hsq2_pos.ne']; nlinarith only [hsq2]
  by_contra hgt
  push Not at hgt
  -- Pick 21 sensors in R and map them bijectively to the 21 square centers
  obtain ⟨R21, hR21_sub, hR21_card⟩ := Finset.exists_subset_card_eq (by omega : 21 ≤ R.card)
  let e : Fin 21 ≃ R21 := (Fintype.equivOfCardEq (by simp [hR21_card]))
  let cx := x₀ + sd / 2
  let cy := y₀ + sd / 2
  let center (idx : Fin 21) : Point2 :=
    mkPoint (cx + ((adj21Offset idx).1 : ℝ) * sd) (cy + ((adj21Offset idx).2 : ℝ) * sd)
  let Q : Finset Point2 := Finset.univ.image center
  let S' : Finset Point2 := (S \ R) ∪ Q
  -- Step 1: Moving any sensor in q to any of the 21 centers costs at most (5/2) * r
  have hmove_bound : ∀ (idx : Fin 21) (s : Point2),
      s ∈ closedSquare x₀ y₀ sd → dist (center idx) s ≤ 5 / 2 * r := by
    intro idx s hs
    obtain ⟨hx1, hx2, hy1, hy2⟩ := mem_closedSquare_iff.mp hs
    have hscx : |s 0 - cx| ≤ sd / 2 := by
      rw [abs_le]; dsimp only [cx]; constructor <;> linarith only [hx1, hx2]
    have hscy : |s 1 - cy| ≤ sd / 2 := by
      rw [abs_le]; dsimp only [cy]; constructor <;> linarith only [hy1, hy2]
    have hbd := adj21Offset_bounds idx
    have hi_le : (|(adj21Offset idx).1| : ℝ) ≤ 2 := by exact_mod_cast hbd.1
    have hj_le : (|(adj21Offset idx).2| : ℝ) ≤ 2 := by exact_mod_cast hbd.2.1
    have hsum_le : (|(adj21Offset idx).1| : ℝ) + (|(adj21Offset idx).2| : ℝ) ≤ 3 := by
      exact_mod_cast hbd.2.2
    have hdx : |center idx 0 - s 0| ≤ (|(adj21Offset idx).1| : ℝ) * sd + sd / 2 := by
      simp only [center, mkPoint_zero]
      have htri := abs_add_le (((adj21Offset idx).1 : ℝ) * sd) (cx - s 0)
      have h1 : cx + ((adj21Offset idx).1 : ℝ) * sd - s 0 =
          ((adj21Offset idx).1 : ℝ) * sd + (cx - s 0) := by ring
      rw [h1]
      have h2 : |((adj21Offset idx).1 : ℝ) * sd| = (|(adj21Offset idx).1| : ℝ) * sd := by
        rw [abs_mul, abs_of_pos hsd_pos]
      have h3 : |cx - s 0| ≤ sd / 2 := by rwa [abs_sub_comm]
      linarith only [htri, h2, h3]
    have hdy : |center idx 1 - s 1| ≤ (|(adj21Offset idx).2| : ℝ) * sd + sd / 2 := by
      simp only [center, mkPoint_one]
      have htri := abs_add_le (((adj21Offset idx).2 : ℝ) * sd) (cy - s 1)
      have h1 : cy + ((adj21Offset idx).2 : ℝ) * sd - s 1 =
          ((adj21Offset idx).2 : ℝ) * sd + (cy - s 1) := by ring
      rw [h1]
      have h2 : |((adj21Offset idx).2 : ℝ) * sd| = (|(adj21Offset idx).2| : ℝ) * sd := by
        rw [abs_mul, abs_of_pos hsd_pos]
      have h3 : |cy - s 1| ≤ sd / 2 := by rwa [abs_sub_comm]
      linarith only [htri, h2, h3]
    rw [dist_le_iff_sq_le (by positivity)]
    have hdx_sq : (center idx 0 - s 0) ^ 2 ≤
        ((|(adj21Offset idx).1| : ℝ) + 1 / 2) ^ 2 * sd ^ 2 := by
      rw [← sq_abs (center idx 0 - s 0)]
      have h1 : |center idx 0 - s 0| ≤ ((|(adj21Offset idx).1| : ℝ) + 1 / 2) * sd := by
        linarith only [hdx]
      nlinarith only [h1, abs_nonneg (center idx 0 - s 0), hsd_pos]
    have hdy_sq : (center idx 1 - s 1) ^ 2 ≤
        ((|(adj21Offset idx).2| : ℝ) + 1 / 2) ^ 2 * sd ^ 2 := by
      rw [← sq_abs (center idx 1 - s 1)]
      have h1 : |center idx 1 - s 1| ≤ ((|(adj21Offset idx).2| : ℝ) + 1 / 2) * sd := by
        linarith only [hdy]
      nlinarith only [h1, abs_nonneg (center idx 1 - s 1), hsd_pos]
    have hsum_sq : ((|(adj21Offset idx).1| : ℝ) + 1 / 2) ^ 2 +
        ((|(adj21Offset idx).2| : ℝ) + 1 / 2) ^ 2 ≤ 25 / 2 := by
      have ha_nn : (0 : ℝ) ≤ (|(adj21Offset idx).1| : ℝ) := by positivity
      have hb_nn : (0 : ℝ) ≤ (|(adj21Offset idx).2| : ℝ) := by positivity
      nlinarith only [hi_le, hj_le, hsum_le, ha_nn, hb_nn]
    nlinarith only [hdx_sq, hdy_sq, hsum_sq, hsd_sq, sq_nonneg sd]
  -- Step 2: Every target covered by any sensor in q is covered by one of the 21 centers
  have hQ_cover : ∀ s ∈ R, ∀ t : Point2, dist s t ≤ r → CoversTarget r Q t := by
    intro s hsR t hst
    obtain ⟨hx1, hx2, hy1, hy2⟩ := mem_closedSquare_iff.mp (hR_sq s hsR)
    have hscx : |s 0 - cx| ≤ sd / 2 := by
      rw [abs_le]; dsimp only [cx]; constructor <;> linarith only [hx1, hx2]
    have hscy : |s 1 - cy| ≤ sd / 2 := by
      rw [abs_le]; dsimp only [cy]; constructor <;> linarith only [hy1, hy2]
    have hsq_st : (t 0 - s 0) ^ 2 + (t 1 - s 1) ^ 2 ≤ 2 * sd ^ 2 := by
      have h1 := (dist_le_iff_sq_le hr.le).mp hst
      nlinarith only [h1, hsd_sq]
    have hts_x : |t 0 - s 0| < 2 * sd := by
      have h1 : (t 0 - s 0) ^ 2 ≤ 2 * sd ^ 2 := by nlinarith only [hsq_st, sq_nonneg (t 1 - s 1)]
      have h2 : |t 0 - s 0| ^ 2 < (2 * sd) ^ 2 := by rw [sq_abs]; nlinarith only [h1, hsd_pos]
      nlinarith only [h2, abs_nonneg (t 0 - s 0), hsd_pos]
    have hts_y : |t 1 - s 1| < 2 * sd := by
      have h1 : (t 1 - s 1) ^ 2 ≤ 2 * sd ^ 2 := by nlinarith only [hsq_st, sq_nonneg (t 0 - s 0)]
      have h2 : |t 1 - s 1| ^ 2 < (2 * sd) ^ 2 := by rw [sq_abs]; nlinarith only [h1, hsd_pos]
      nlinarith only [h2, abs_nonneg (t 1 - s 1), hsd_pos]
    set u := (t 0 - cx) / sd
    set v := (t 1 - cy) / sd
    have hu_lt : |u| < 5 / 2 := by
      dsimp only [u]; rw [abs_div, abs_of_pos hsd_pos, div_lt_iff₀ hsd_pos]
      have htri := abs_add_le (t 0 - s 0) (s 0 - cx)
      have h1 : t 0 - cx = (t 0 - s 0) + (s 0 - cx) := by ring
      rw [h1]; linarith only [htri, hts_x, hscx]
    have hv_lt : |v| < 5 / 2 := by
      dsimp only [v]; rw [abs_div, abs_of_pos hsd_pos, div_lt_iff₀ hsd_pos]
      have htri := abs_add_le (t 1 - s 1) (s 1 - cy)
      have h1 : t 1 - cy = (t 1 - s 1) + (s 1 - cy) := by ring
      rw [h1]; linarith only [htri, hts_y, hscy]
    obtain ⟨i, hi_le, hui, hi2⟩ := exists_int_round_two hu_lt
    obtain ⟨j, hj_le, hvj, hj2⟩ := exists_int_round_two hv_lt
    have hsum_le : |i| + |j| ≤ 3 := by
      by_contra hgt3
      have hi_eq : |i| = 2 := by omega
      have hj_eq : |j| = 2 := by omega
      have hu_gt : 3 / 2 * sd < |t 0 - cx| := by
        have := hi2 hi_eq
        dsimp only [u] at this
        rw [abs_div, abs_of_pos hsd_pos, lt_div_iff₀ hsd_pos] at this
        exact this
      have hv_gt : 3 / 2 * sd < |t 1 - cy| := by
        have := hj2 hj_eq
        dsimp only [v] at this
        rw [abs_div, abs_of_pos hsd_pos, lt_div_iff₀ hsd_pos] at this
        exact this
      have hdx_gt : sd < |t 0 - s 0| := by
        have htri := abs_add_le (t 0 - s 0) (s 0 - cx)
        have h1 : t 0 - cx = (t 0 - s 0) + (s 0 - cx) := by ring
        rw [h1] at hu_gt
        linarith only [htri, hu_gt, hscx]
      have hdy_gt : sd < |t 1 - s 1| := by
        have htri := abs_add_le (t 1 - s 1) (s 1 - cy)
        have h1 : t 1 - cy = (t 1 - s 1) + (s 1 - cy) := by ring
        rw [h1] at hv_gt
        linarith only [htri, hv_gt, hscy]
      have h1 : sd ^ 2 < (t 0 - s 0) ^ 2 := by
        rw [← sq_abs (t 0 - s 0)]; nlinarith only [hdx_gt, hsd_pos]
      have h2 : sd ^ 2 < (t 1 - s 1) ^ 2 := by
        rw [← sq_abs (t 1 - s 1)]; nlinarith only [hdy_gt, hsd_pos]
      linarith only [h1, h2, hsq_st]
    obtain ⟨idx, hidx⟩ := exists_adj21Offset hi_le hj_le hsum_le
    rw [coversTarget_iff]
    refine ⟨center idx, Finset.mem_image_of_mem _ (Finset.mem_univ idx), ?_⟩
    rw [dist_le_iff_sq_le hr.le]
    simp only [center, hidx, mkPoint_zero, mkPoint_one]
    have hx_diff : |cx + (i : ℝ) * sd - t 0| ≤ sd / 2 := by
      rw [abs_sub_comm]
      have h1 : t 0 - (cx + (i : ℝ) * sd) = (u - (i : ℝ)) * sd := by
        dsimp only [u]; field_simp [hsd_pos.ne']; ring
      rw [h1, abs_mul, abs_of_pos hsd_pos]
      nlinarith only [hui, hsd_pos]
    have hy_diff : |cy + (j : ℝ) * sd - t 1| ≤ sd / 2 := by
      rw [abs_sub_comm]
      have h1 : t 1 - (cy + (j : ℝ) * sd) = (v - (j : ℝ)) * sd := by
        dsimp only [v]; field_simp [hsd_pos.ne']; ring
      rw [h1, abs_mul, abs_of_pos hsd_pos]
      nlinarith only [hvj, hsd_pos]
    have h1 : (cx + (i : ℝ) * sd - t 0) ^ 2 ≤ (sd / 2) ^ 2 := by
      rw [← sq_abs]; nlinarith only [hx_diff, abs_nonneg (cx + (i : ℝ) * sd - t 0), hsd_pos]
    have h2 : (cy + (j : ℝ) * sd - t 1) ^ 2 ≤ (sd / 2) ^ 2 := by
      rw [← sq_abs]; nlinarith only [hy_diff, abs_nonneg (cy + (j : ℝ) * sd - t 1), hsd_pos]
    nlinarith only [h1, h2, hsd_sq]
  -- Step 3: S' is feasible and strictly cheaper than S!
  have hS'_feas : IsFeasible I S' := by
    rw [isFeasible_iff]
    intro t ht
    obtain ⟨s, hsS, hst⟩ := (isFeasible_iff.mp hopt.feasible) t ht
    by_cases hsR : s ∈ R
    · obtain ⟨q', hq'Q, hq't⟩ := coversTarget_iff.mp (hQ_cover s hsR t hst)
      exact ⟨q', Finset.mem_union_right _ hq'Q, hq't⟩
    · exact ⟨s, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hsS, hsR⟩), hst⟩
  have hQ_cost : totalCost I Q ≤ totalCost I R21 + 105 / 2 * r := by
    have hsum1 : totalCost I Q ≤
        ∑ idx : Fin 21, stationDist I.stations I.stations_nonempty (center idx) := by
      rw [totalCost_eq_sum]
      exact Finset.sum_image_le_of_nonneg (fun _ _ ↦ stationDist_nonneg _)
    have hsum2 : ∑ idx : Fin 21, stationDist I.stations I.stations_nonempty (center idx) ≤
        ∑ idx : Fin 21,
          (stationDist I.stations I.stations_nonempty (e idx).1 + 5 / 2 * r) := by
      apply Finset.sum_le_sum
      intro idx _
      have htri := stationDist_le_add_dist I.stations I.stations_nonempty (center idx) (e idx).1
      have hmv := hmove_bound idx (e idx).1 (hR_sq (e idx).1 (hR21_sub (e idx).2))
      linarith only [htri, hmv]
    have hsum3 : ∑ idx : Fin 21, stationDist I.stations I.stations_nonempty (e idx).1 =
        totalCost I R21 := by
      rw [totalCost_eq_sum, ← Finset.sum_attach R21]
      exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
    rw [Finset.sum_add_distrib, hsum3] at hsum2
    have hconst : ∑ _idx : Fin 21, (5 / 2 * r) = 105 / 2 * r := by simp; ring
    linarith only [hsum1, hsum2, hconst]
  have hrem_cost : 53 * r ≤ totalCost I (R \ R21) := by
    have hcard_rem : 106 ≤ (R \ R21).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hR21_sub, hR21_card]
      omega
    have hcard_r : (106 : ℝ) ≤ ((R \ R21).card : ℝ) := by exact_mod_cast hcard_rem
    rw [totalCost_eq_sum]
    have hsum : ∑ _s ∈ R \ R21, (r / 2) ≤
        ∑ s ∈ R \ R21, stationDist I.stations I.stations_nonempty s := by
      apply Finset.sum_le_sum
      intro s hs
      exact hR_far s (Finset.mem_sdiff.mp hs).1
    simp only [Finset.sum_const, nsmul_eq_mul] at hsum
    nlinarith only [hsum, hcard_r, hr]
  have hR_split := totalCost_sdiff_add I hR21_sub
  have hS_split := totalCost_sdiff_add I hRS
  have hS'_cost : totalCost I S' ≤ totalCost I (S \ R) + totalCost I Q :=
    totalCost_union_le I (S \ R) Q
  have hopt_le : totalCost I S ≤ totalCost I S' := hopt.cost_le hS'_feas
  linarith only [hQ_cost, hrem_cost, hR_split, hS_split, hS'_cost, hopt_le, hr]

/-- **Formalization note counterexample (`main.tex:536, 542`)**:
If the square side length is taken literally as $\sqrt{r/2}$ (rather than $r/\sqrt{2}$), the
number of far sensors inside a single square in an optimal solution is unbounded as $r \to 0^+$.
For every `N : ℕ`, there exists `r > 0` and a 1-station instance whose every optimal solution
places at least `N` far sensors (distance `≥ r / 2`) inside `[0, √(r/2)]²`. -/
theorem counterexample_sqrt_r_over_2_side_length (N : ℕ) :
    ∃ (r : ℝ) (_ : 0 < r) (I : MMTCInstance),
      I.radius = r ∧ I.stations.card = 1 ∧
      ∀ S : Finset Point2, IsOptimal I S →
        ∃ R ⊆ S, N ≤ R.card ∧
          (∀ s ∈ R, s ∈ closedSquare 0 0 (Real.sqrt (r / 2)) ∧
            r / 2 ≤ stationDist I.stations I.stations_nonempty s) := by
  classical
  let K : ℝ := 3 * ((N : ℝ) + 1)
  have hK_pos : 0 < K := by positivity
  let r : ℝ := 1 / (2 * K ^ 2)
  have hr : 0 < r := by positivity
  have hsqrt_eq : Real.sqrt (r / 2) = 1 / (2 * K) := by
    have h1 : r / 2 = (1 / (2 * K)) ^ 2 := by dsimp only [r]; field_simp [hK_pos.ne']
    rw [h1, Real.sqrt_sq (by positivity)]
  have h3Nr_le : 3 * ((N : ℝ) + 1) * r ≤ Real.sqrt (r / 2) := by
    rw [hsqrt_eq]
    dsimp only [r, K]
    have hpos : (0 : ℝ) < 3 * ((N : ℝ) + 1) := by positivity
    field_simp [hpos.ne']
    norm_num
  let p : Point2 := mkPoint 0 (-r)
  let tgt (i : Fin N) : Point2 := mkPoint (r + 3 * (i : ℝ) * r) r
  have htgt_inj : Function.Injective tgt := by
    intro i j heq
    have h0 := congrArg (fun q : Point2 ↦ q 0) heq
    simp only [tgt, mkPoint_zero] at h0
    have hij : (i : ℝ) = (j : ℝ) := by nlinarith only [h0, hr]
    exact Fin.ext (Nat.cast_injective hij)
  let I : MMTCInstance :=
    { targets := Finset.univ.image tgt
      stations := {p}
      stations_nonempty := Finset.singleton_nonempty p
      radius := r
      radius_pos := hr }
  refine ⟨r, hr, I, rfl, Finset.card_singleton p, fun S hopt ↦ ?_⟩
  have hcov : ∀ i : Fin N, ∃ s ∈ S, dist s (tgt i) ≤ r := fun i ↦
    (isFeasible_iff.mp hopt.feasible) (tgt i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  choose f hf_mem hf_dist using hcov
  have hf_inj : Function.Injective f := by
    intro i j heq
    by_contra hne
    have h1 : dist (tgt i) (tgt j) ≤ 2 * r := by
      calc dist (tgt i) (tgt j)
          ≤ dist (tgt i) (f i) + dist (f i) (tgt j) := dist_triangle _ _ _
        _ = dist (f i) (tgt i) + dist (f j) (tgt j) := by rw [dist_comm (tgt i), heq]
        _ ≤ r + r := add_le_add (hf_dist i) (hf_dist j)
        _ = 2 * r := by ring
    have hij_ge : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
      have hne_n : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne_n with hlt | hgt
      · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith only [this])]; linarith only [this]
      · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith only [this])]; linarith only [this]
    have h2 : 3 * r ≤ dist (tgt i) (tgt j) := by
      have hsq : dist (tgt i) (tgt j) ^ 2 = (3 * r) ^ 2 * |(i : ℝ) - (j : ℝ)| ^ 2 := by
        rw [dist_sq_eq]
        simp only [tgt, mkPoint_zero, mkPoint_one, sub_self, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, add_zero]
        rw [sq_abs]
        ring
      have hsq1 : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| ^ 2 := by nlinarith only [hij_ge]
      have hge : (3 * r) ^ 2 ≤ dist (tgt i) (tgt j) ^ 2 := by
        nlinarith only [hsq, hsq1, sq_nonneg (3 * r)]
      nlinarith only [hge, hr, dist_nonneg (x := tgt i) (y := tgt j)]
    linarith only [h1, h2, hr]
  let R : Finset Point2 := Finset.univ.image f
  refine ⟨R, fun s hs ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs; exact hf_mem i, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  · intro s hs
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
    have hsq := (dist_le_iff_sq_le hr.le).mp (hf_dist i)
    simp only [tgt, mkPoint_zero, mkPoint_one] at hsq
    have hdx : |f i 0 - (r + 3 * (i : ℝ) * r)| ≤ r := by
      have : (f i 0 - (r + 3 * (i : ℝ) * r)) ^ 2 ≤ r ^ 2 := by
        nlinarith only [hsq, sq_nonneg (f i 1 - r)]
      rw [← sq_abs] at this
      nlinarith only [this, abs_nonneg (f i 0 - (r + 3 * (i : ℝ) * r)), hr]
    have hdy : |f i 1 - r| ≤ r := by
      have : (f i 1 - r) ^ 2 ≤ r ^ 2 := by
        nlinarith only [hsq, sq_nonneg (f i 0 - (r + 3 * (i : ℝ) * r))]
      rw [← sq_abs] at this
      nlinarith only [this, abs_nonneg (f i 1 - r), hr]
    rw [abs_le] at hdx hdy
    have hi_nn : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    have hi_le : (i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast i.2
    constructor
    · rw [mem_closedSquare_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · nlinarith only [hdx.1, hi_nn, hr]
      · have : 2 * r + 3 * (i : ℝ) * r ≤ 3 * ((N : ℝ) + 1) * r := by
          nlinarith only [hi_le, hr]
        linarith only [hdx.2, this, h3Nr_le]
      · linarith only [hdy.1]
      · have : 2 * r ≤ 3 * ((N : ℝ) + 1) * r := by nlinarith only [hr, Nat.cast_nonneg (α := ℝ) N]
        linarith only [hdy.2, this, h3Nr_le]
    · have hst : stationDist I.stations I.stations_nonempty (f i) = dist (f i) p := by
        obtain ⟨q, hq, heq⟩ := exists_nearest_station I.stations I.stations_nonempty (f i)
        have : q = p := Finset.mem_singleton.mp hq
        rw [heq, this]
      rw [hst]
      have hsqp := dist_sq_eq (f i) p
      simp only [p, mkPoint_zero, mkPoint_one, sub_neg_eq_add] at hsqp
      have hge : r ^ 2 ≤ dist (f i) p ^ 2 := by
        nlinarith only [hsqp, hdy.1, sq_nonneg (f i 0 - 0), hr]
      nlinarith only [hge, hr, dist_nonneg (x := f i) (y := p)]

end FarSensorBound

section TotalSensorBounds

/-- Bound on all close sensors (distance `≤ r / 2` from nearest station) in any optimal solution
across the entire plane: at most `193 * k`. -/
theorem total_close_sensor_bound {I : MMTCInstance} {S : Finset Point2} (hopt : IsOptimal I S)
    {R : Finset Point2} (hRS : R ⊆ S)
    (hR : ∀ s ∈ R, stationDist I.stations I.stations_nonempty s ≤ I.radius / 2) :
    R.card ≤ 193 * I.stations.card := by
  classical
  have hsub : R ⊆ I.stations.biUnion (fun p ↦
      R.filter (fun s ↦ stationDist I.stations I.stations_nonempty s = dist s p)) := by
    intro s hs
    obtain ⟨p, hp, hdist⟩ := exists_nearest_station I.stations I.stations_nonempty s
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hs, hdist⟩⟩
  calc R.card
      ≤ (I.stations.biUnion (fun p ↦
          R.filter (fun s ↦ stationDist I.stations I.stations_nonempty s = dist s p))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ p ∈ I.stations,
          (R.filter (fun s ↦ stationDist I.stations I.stations_nonempty s = dist s p)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ I.stations, 193 := by
        apply Finset.sum_le_sum
        intro p hp
        apply close_sensor_bound hopt hp ((Finset.filter_subset _ R).trans hRS)
        intro s hs
        obtain ⟨hsR, hdist⟩ := Finset.mem_filter.mp hs
        exact ⟨hdist, hdist ▸ hR s hsR⟩
    _ = 193 * I.stations.card := by simp [mul_comm]

/-- **Lemma 5.1, Part 1 (`lemma:sensor-bound`, `main.tex:534-537`)**:
In any optimal solution `S`, the number of sensors in any square of side length `r / √2` is at
most `126 + 193 * k` (`= O(1) + O(k) = O(k)`). -/
theorem square_sensor_bound {I : MMTCInstance} {S : Finset Point2} (hopt : IsOptimal I S)
    (x₀ y₀ : ℝ) {R : Finset Point2} (hRS : R ⊆ S)
    (hR : ∀ s ∈ R, s ∈ closedSquare x₀ y₀ (I.radius / Real.sqrt 2)) :
    R.card ≤ 126 + 193 * I.stations.card := by
  classical
  let Rfar := R.filter (fun s ↦ I.radius / 2 ≤ stationDist I.stations I.stations_nonempty s)
  let Rclose := R.filter (fun s ↦ stationDist I.stations I.stations_nonempty s < I.radius / 2)
  have hsub : R ⊆ Rfar ∪ Rclose := by
    intro s hs
    by_cases h : I.radius / 2 ≤ stationDist I.stations I.stations_nonempty s
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs, lt_of_not_ge h⟩)
  have hfar : Rfar.card ≤ 126 :=
    far_sensor_bound hopt x₀ y₀ ((Finset.filter_subset _ R).trans hRS)
      (fun s hs ↦ hR s (Finset.mem_filter.mp hs).1)
      (fun s hs ↦ (Finset.mem_filter.mp hs).2)
  have hclose : Rclose.card ≤ 193 * I.stations.card :=
    total_close_sensor_bound hopt ((Finset.filter_subset _ R).trans hRS)
      (fun s hs ↦ (Finset.mem_filter.mp hs).2.le)
  calc R.card
      ≤ (Rfar ∪ Rclose).card := Finset.card_le_card hsub
    _ ≤ Rfar.card + Rclose.card := Finset.card_union_le _ _
    _ ≤ 126 + 193 * I.stations.card := Nat.add_le_add hfar hclose

private lemma exists_tile_index {x₀ x sd : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hxlo : x₀ ≤ x) (hxhi : x ≤ x₀ + (n : ℝ) * sd) :
    ∃ i : Fin n, x₀ + (i.1 : ℝ) * sd ≤ x ∧ x ≤ x₀ + ((i.1 : ℝ) + 1) * sd := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      refine ⟨⟨0, Nat.zero_lt_succ 0⟩, ?_, ?_⟩
      · simpa using hxlo
      · simpa using hxhi
    · by_cases hle : x ≤ x₀ + (m : ℝ) * sd
      · obtain ⟨⟨i, hi⟩, hlo, hhi⟩ := ih (Nat.one_le_iff_ne_zero.mpr hm) hle
        exact ⟨⟨i, Nat.lt_succ_of_lt hi⟩, hlo, hhi⟩
      · refine ⟨⟨m, Nat.lt_succ_self m⟩, le_of_not_ge hle, ?_⟩
        simpa [Nat.cast_succ] using hxhi

/-- Grid-tiling helper: any closed rectangle of dimensions `(nx * (r / √2)) × (ny * (r / √2))`
with `1 ≤ nx` and `1 ≤ ny` contains at most `126 * (nx * ny) + 193 * k` sensors in any optimal
solution. -/
theorem rect_sensor_bound {I : MMTCInstance} {S : Finset Point2} (hopt : IsOptimal I S)
    (x₀ y₀ : ℝ) {nx ny : ℕ} (hnx : 1 ≤ nx) (hny : 1 ≤ ny) {R : Finset Point2} (hRS : R ⊆ S)
    (hR : ∀ s ∈ R, s ∈ closedVerticalStrip x₀ y₀
      ((nx : ℝ) * (I.radius / Real.sqrt 2)) ((ny : ℝ) * (I.radius / Real.sqrt 2))) :
    R.card ≤ 126 * (nx * ny) + 193 * I.stations.card := by
  classical
  set sd := I.radius / Real.sqrt 2
  let Rfar := R.filter (fun s ↦ I.radius / 2 ≤ stationDist I.stations I.stations_nonempty s)
  let Rclose := R.filter (fun s ↦ stationDist I.stations I.stations_nonempty s < I.radius / 2)
  have hsub : R ⊆ Rfar ∪ Rclose := by
    intro s hs
    by_cases h : I.radius / 2 ≤ stationDist I.stations I.stations_nonempty s
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs, lt_of_not_ge h⟩)
  have hclose : Rclose.card ≤ 193 * I.stations.card :=
    total_close_sensor_bound hopt ((Finset.filter_subset _ R).trans hRS)
      (fun s hs ↦ (Finset.mem_filter.mp hs).2.le)
  have hfar : Rfar.card ≤ 126 * (nx * ny) := by
    let tile : Fin nx × Fin ny → Finset Point2 := fun idx ↦
      Rfar.filter (fun s ↦ s ∈ closedSquare (x₀ + (idx.1.1 : ℝ) * sd)
        (y₀ + (idx.2.1 : ℝ) * sd) sd)
    have hcover : Rfar ⊆ Finset.univ.biUnion tile := by
      intro s hs
      have hmem := mem_closedVerticalStrip_iff.mp (hR s (Finset.mem_filter.mp hs).1)
      obtain ⟨ix, hixlo, hixhi⟩ := exists_tile_index hnx hmem.1 hmem.2.1
      obtain ⟨iy, hiylo, hiyhi⟩ := exists_tile_index hny hmem.2.2.1 hmem.2.2.2
      refine Finset.mem_biUnion.mpr ⟨(ix, iy), Finset.mem_univ _, Finset.mem_filter.mpr ⟨hs, ?_⟩⟩
      rw [mem_closedSquare_iff]
      refine ⟨hixlo, ?_, hiylo, ?_⟩ <;> linarith
    calc Rfar.card
        ≤ (Finset.univ.biUnion tile).card := Finset.card_le_card hcover
      _ ≤ ∑ idx : Fin nx × Fin ny, (tile idx).card := Finset.card_biUnion_le
      _ ≤ ∑ _idx : Fin nx × Fin ny, 126 := by
          apply Finset.sum_le_sum
          intro idx _
          apply far_sensor_bound hopt (x₀ + (idx.1.1 : ℝ) * sd) (y₀ + (idx.2.1 : ℝ) * sd)
            (((Finset.filter_subset _ Rfar).trans (Finset.filter_subset _ R)).trans hRS)
          · exact fun s hs ↦ (Finset.mem_filter.mp hs).2
          · exact fun s hs ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
      _ = 126 * (nx * ny) := by
          simp [Finset.sum_const, Fintype.card_prod, Fintype.card_fin, mul_comm]
  calc R.card
      ≤ (Rfar ∪ Rclose).card := Finset.card_le_card hsub
    _ ≤ Rfar.card + Rclose.card := Finset.card_union_le _ _
    _ ≤ 126 * (nx * ny) + 193 * I.stations.card := Nat.add_le_add hfar hclose

/-- Any sensor covering a target in a half-open vertical strip `[x₀, x₀ + w) × [y₀, y₀ + h)`
lies in the expanded closed strip `[x₀ - r, x₀ + w + r] × [y₀ - r, y₀ + h + r]`. -/
theorem mem_expanded_strip_of_covers {r x₀ y₀ w h : ℝ} (hr : 0 < r) {s t : Point2}
    (ht : t ∈ verticalStrip x₀ y₀ w h) (hcov : dist s t ≤ r) :
    s ∈ closedVerticalStrip (x₀ - r) (y₀ - r) (w + 2 * r) (h + 2 * r) := by
  have hmem := mem_verticalStrip_iff.mp ht
  have hsq : (s 0 - t 0) ^ 2 + (s 1 - t 1) ^ 2 ≤ r ^ 2 :=
    (dist_le_iff_sq_le hr.le).mp hcov
  have hdx : (s 0 - t 0) ^ 2 ≤ r ^ 2 := by nlinarith only [hsq, sq_nonneg (s 1 - t 1)]
  have hdy : (s 1 - t 1) ^ 2 ≤ r ^ 2 := by nlinarith only [hsq, sq_nonneg (s 0 - t 0)]
  have hxabs : -r ≤ s 0 - t 0 ∧ s 0 - t 0 ≤ r := by
    constructor <;> nlinarith only [hdx, hr]
  have hyabs : -r ≤ s 1 - t 1 ∧ s 1 - t 1 ≤ r := by
    constructor <;> nlinarith only [hdy, hr]
  rw [mem_closedVerticalStrip_iff]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **Lemma 5.1, Part 2 (`lemma:sensor-bound`, `main.tex:534-537`)**:
In any optimal solution `S`, the number of sensors in any `r × 2mr` strip (`m ≥ 1`) is at most
`756 * m + 193 * k` (`= O(m + k)`). -/
theorem strip_sensor_bound {I : MMTCInstance} {S : Finset Point2} (hopt : IsOptimal I S)
    (x₀ y₀ : ℝ) {m : ℕ} (hm : 1 ≤ m) {R : Finset Point2} (hRS : R ⊆ S)
    (hR : ∀ s ∈ R, s ∈ closedVerticalStrip x₀ y₀ I.radius (2 * (m : ℝ) * I.radius)) :
    R.card ≤ 756 * m + 193 * I.stations.card := by
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_le : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hr : 0 < I.radius := I.radius_pos
  have hw : I.radius ≤ ((2 : ℕ) : ℝ) * (I.radius / Real.sqrt 2) := by
    rw [Nat.cast_ofNat, mul_div_assoc', le_div_iff₀ hsqrt_pos]
    nlinarith only [hsqrt_le, hr]
  have hh : 2 * (m : ℝ) * I.radius ≤ ((3 * m : ℕ) : ℝ) * (I.radius / Real.sqrt 2) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc', le_div_iff₀ hsqrt_pos]
    have hmr : 0 ≤ (m : ℝ) * I.radius := mul_nonneg (Nat.cast_nonneg m) hr.le
    nlinarith only [hsqrt_le, hmr]
  have hR' : ∀ s ∈ R, s ∈ closedVerticalStrip x₀ y₀
      (((2 : ℕ) : ℝ) * (I.radius / Real.sqrt 2))
      (((3 * m : ℕ) : ℝ) * (I.radius / Real.sqrt 2)) := by
    intro s hs
    have hmem := mem_closedVerticalStrip_iff.mp (hR s hs)
    rw [mem_closedVerticalStrip_iff]
    exact ⟨hmem.1, by linarith, hmem.2.2.1, by linarith⟩
  have hbound := rect_sensor_bound hopt x₀ y₀ (nx := 2) (ny := 3 * m) (by omega) (by omega) hRS hR'
  have hmul : 126 * (2 * (3 * m)) = 756 * m := by ring
  omega

/-- Expanded strip sensor bound for width-`2r` DP strips: in any optimal solution `S`, the number
of sensors inside a `4r × (2m + 2)r` closed rectangle (which contains every sensor covering a
target inside a `2r × 2mr` strip) is at most `2268 * (m + 1) + 193 * k` (`= O(m + k)`). -/
theorem expanded_strip_sensor_bound {I : MMTCInstance} {S : Finset Point2} (hopt : IsOptimal I S)
    (x₀ y₀ : ℝ) (m : ℕ) {R : Finset Point2} (hRS : R ⊆ S)
    (hR : ∀ s ∈ R, s ∈ closedVerticalStrip x₀ y₀ (4 * I.radius)
      ((2 * (m : ℝ) + 2) * I.radius)) :
    R.card ≤ 2268 * (m + 1) + 193 * I.stations.card := by
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_le : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hr : 0 < I.radius := I.radius_pos
  have hw : 4 * I.radius ≤ ((6 : ℕ) : ℝ) * (I.radius / Real.sqrt 2) := by
    rw [Nat.cast_ofNat, mul_div_assoc', le_div_iff₀ hsqrt_pos]
    nlinarith only [hsqrt_le, hr]
  have hh : (2 * (m : ℝ) + 2) * I.radius ≤
      ((3 * (m + 1) : ℕ) : ℝ) * (I.radius / Real.sqrt 2) := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, mul_div_assoc',
      le_div_iff₀ hsqrt_pos]
    have hmr : 0 ≤ ((m : ℝ) + 1) * I.radius := by positivity
    nlinarith only [hsqrt_le, hmr]
  have hR' : ∀ s ∈ R, s ∈ closedVerticalStrip x₀ y₀
      (((6 : ℕ) : ℝ) * (I.radius / Real.sqrt 2))
      (((3 * (m + 1) : ℕ) : ℝ) * (I.radius / Real.sqrt 2)) := by
    intro s hs
    have hmem := mem_closedVerticalStrip_iff.mp (hR s hs)
    rw [mem_closedVerticalStrip_iff]
    exact ⟨hmem.1, by linarith, hmem.2.2.1, by linarith⟩
  have hbound := rect_sensor_bound hopt x₀ y₀ (nx := 6) (ny := 3 * (m + 1))
    (by omega) (by omega) hRS hR'
  have hmul : 126 * (6 * (3 * (m + 1))) = 2268 * (m + 1) := by ring
  omega

/-- **Repaired Lemma 3.2 (`lemma:box`, `main.tex:314-316`, repaired per `sect:counter`)**:
In any optimal solution `S`, the number of sensors inside any `2mr × 2mr` cell (`m ≥ 1`) is at
most `1134 * m ^ 2 + 193 * k` (`= O(m² + k)`). -/
theorem cell_sensor_bound {I : MMTCInstance} {S : Finset Point2} (hopt : IsOptimal I S)
    (x₀ y₀ : ℝ) {m : ℕ} (hm : 1 ≤ m) {R : Finset Point2} (hRS : R ⊆ S)
    (hR : ∀ s ∈ R, s ∈ closedSquare x₀ y₀ (2 * (m : ℝ) * I.radius)) :
    R.card ≤ 1134 * m ^ 2 + 193 * I.stations.card := by
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_le : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hr : 0 < I.radius := I.radius_pos
  have hside : 2 * (m : ℝ) * I.radius ≤ ((3 * m : ℕ) : ℝ) * (I.radius / Real.sqrt 2) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc', le_div_iff₀ hsqrt_pos]
    have hmr : 0 ≤ (m : ℝ) * I.radius := mul_nonneg (Nat.cast_nonneg m) hr.le
    nlinarith only [hsqrt_le, hmr]
  have hR' : ∀ s ∈ R, s ∈ closedVerticalStrip x₀ y₀
      (((3 * m : ℕ) : ℝ) * (I.radius / Real.sqrt 2))
      (((3 * m : ℕ) : ℝ) * (I.radius / Real.sqrt 2)) := by
    intro s hs
    have hmem := mem_closedSquare_iff.mp (hR s hs)
    rw [mem_closedVerticalStrip_iff]
    exact ⟨hmem.1, by linarith, hmem.2.2.1, by linarith⟩
  have hbound := rect_sensor_bound hopt x₀ y₀ (nx := 3 * m) (ny := 3 * m)
    (by omega) (by omega) hRS hR'
  have hmul : 126 * (3 * m * (3 * m)) = 1134 * m ^ 2 := by ring
  omega

/-- Sensors covering targets inside a `2mr × 2mr` cell lie in an expanded `(2m + 2)r × (2m + 2)r`
square and therefore number at most `1134 * (m + 1) ^ 2 + 193 * k` in any optimal solution. -/
theorem expanded_cell_sensor_bound {I : MMTCInstance} {S : Finset Point2} (hopt : IsOptimal I S)
    (x₀ y₀ : ℝ) (m : ℕ) {R : Finset Point2} (hRS : R ⊆ S)
    (hR : ∀ s ∈ R, ∃ t ∈ halfOpenSquare x₀ y₀ (2 * (m : ℝ) * I.radius),
      dist s t ≤ I.radius) :
    R.card ≤ 1134 * (m + 1) ^ 2 + 193 * I.stations.card := by
  have hRsq : ∀ s ∈ R, s ∈ closedSquare (x₀ - I.radius) (y₀ - I.radius)
      (2 * ((m + 1 : ℕ) : ℝ) * I.radius) := by
    intro s hs
    obtain ⟨t, ht, hcov⟩ := hR s hs
    have ht' : t ∈ verticalStrip x₀ y₀ (2 * (m : ℝ) * I.radius) (2 * (m : ℝ) * I.radius) := by
      rw [mem_verticalStrip_iff]
      exact mem_halfOpenSquare_iff.mp ht
    have hexp := mem_expanded_strip_of_covers I.radius_pos ht' hcov
    rw [mem_closedVerticalStrip_iff] at hexp
    rw [mem_closedSquare_iff]
    have hcast : 2 * ((m + 1 : ℕ) : ℝ) * I.radius = 2 * (m : ℝ) * I.radius + 2 * I.radius := by
      push_cast
      ring
    rw [hcast]
    exact hexp
  exact cell_sensor_bound hopt (x₀ - I.radius) (y₀ - I.radius) (Nat.succ_pos m) hRS hRsq

end TotalSensorBounds

end Papers.arxiv_2305_03946
