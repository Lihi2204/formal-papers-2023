module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrique G. Alvarado, Louisa Catalano, Tomás
   Merchán, Lisa Naples, "Asymptotics of maximum distance minimizers", arXiv:2309.08055,
   https://arxiv.org/abs/2309.08055, DOI: https://doi.org/10.1007/s10231-026-01702-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08055.VonKochCurve

import Mathlib.Analysis.Normed.Module.Convex

/-!
# Multi-Scale Maximum Distance Bounds for Neighborhoods of the von Koch Snowflake

Establishes unit-scale, self-similar multi-scale, and sharp power-law asymptotic bounds for the
Maximum Distance Problem infimum `mdpInfimum (Metric.cthickening r vonKochSnowflake) r` of closed
`r`-neighborhoods of the `1/3`-von Koch curve `vonKochSnowflake` (`S ⊆ ℝ²`).

## Main declarations
- `Papers.arxiv_2309_08055.rectBoundary`,
  `Papers.arxiv_2309_08055.cthickening_vonKochSnowflake_subset_rectBoundary`,
  `Papers.arxiv_2309_08055.mdpInfimum_cthickening_vonKochSnowflake_unit_scale`: rectangular
  boundary curve `∂([0, a] × [0, b])` and unit-scale estimate `1 ≤ Λ(B(S, r), r) ≤ 3`.
- `Papers.arxiv_2309_08055.snowflakeScaleExp`,
  `Papers.arxiv_2309_08055.snowflakeScaleExp_spec`,
  `Papers.arxiv_2309_08055.exists_snowflake_scale`: small-scale rescaling exponent `k_r ≥ 1`
  placing `r' = 3 ^ k_r * r` inside `[1 / 3, 1)`.
- `Papers.arxiv_2309_08055.vonKochRectNet`,
  `Papers.arxiv_2309_08055.mdpInfimum_cthickening_vonKochSnowflake_scale_bounds`,
  `Papers.arxiv_2309_08055.exists_mdpInfimum_cthickening_vonKochSnowflake_scale`: self-similar
  rectangular networks, disjoint sub-piece length bounds, and two-sided `(4 / 3) ^ k_r` scaling.
- `Papers.arxiv_2309_08055.rpow_four_thirds_neg_logb_three`,
  `Papers.arxiv_2309_08055.mdpInfimum_cthickening_vonKochSnowflake_bounds`,
  `Papers.arxiv_2309_08055.exists_mdpInfimum_cthickening_vonKochSnowflake_bounds`: sharp
  asymptotic law `C⁻¹ * r ^ ((α - 1) / α) ≤ Λ(B(S, r), r) ≤ C * r ^ ((α - 1) / α)` for `0 < r < 1`
  with `α = Real.logb 4 3`.

## Source correspondence
Formalizes Section 3.2 of `arXiv:2309.08055`
(`AsymptoticsPaper.tex`, lines 570–694):
- `\label{SnoflakeUnitScale}` (lines 587–597): `rectBoundary`,
  `isRectifiableCurve_rectBoundary`, `toReal_hausdorffMeasure_rectBoundary_le`,
  `cthickening_vonKochSnowflake_subset_rectBoundary`,
  `mdpInfimum_cthickening_vonKochSnowflake_of_one_third_le`,
  `mdpInfimum_cthickening_vonKochSnowflake_unit_scale`.
- `\label{claim:k_r}` (lines 601–606, 677–680): `snowflakeScaleExp`,
  `one_le_snowflakeScaleExp`, `snowflakeScaleExp_bounds`, `snowflakeScaleExp_spec`,
  `exists_snowflake_scale`, `snowflakeScaleExp_eq_sSup_add_one`.
- `\label{lem: snowflake}` (lines 608–656): `vonKochRectNet`,
  `sum_hausdorffMeasure_vonKochSubpiece_hit_le`,
  `mdpInfimum_cthickening_vonKochSnowflake_scale_bounds`,
  `exists_mdpInfimum_cthickening_vonKochSnowflake_scale`.
- `\label{cor: snowflake corollary}` (lines 519–526, 665–693):
  `rpow_four_thirds_neg_logb_three`, `mdpInfimum_cthickening_vonKochSnowflake_bounds`,
  `exists_mdpInfimum_cthickening_vonKochSnowflake_bounds`.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2309_08055
open Set Metric MeasureTheory MeasureTheory.Measure EuclideanGeometry
open scoped ENNReal NNReal

/-! ### Unit-scale bounds via the bounding-rectangle boundary -/

/-- The boundary `∂([0, a] × [0, b])` in `ℝ²` as the union of its four closed edge segments. -/
def rectBoundary (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (segment ℝ (planarPt 0 0) (planarPt a 0) ∪ segment ℝ (planarPt a 0) (planarPt a b)) ∪
    (segment ℝ (planarPt 0 b) (planarPt a b) ∪ segment ℝ (planarPt 0 0) (planarPt 0 b))

/-- Definitional unfolding of `rectBoundary`. -/
theorem rectBoundary_def (a b : ℝ) :
    rectBoundary a b =
      (segment ℝ (planarPt 0 0) (planarPt a 0) ∪ segment ℝ (planarPt a 0) (planarPt a b)) ∪
        (segment ℝ (planarPt 0 b) (planarPt a b) ∪ segment ℝ (planarPt 0 0) (planarPt 0 b)) := by
  rfl

/-- `(0, 0)` belongs to `rectBoundary a b`. -/
theorem zero_mem_rectBoundary (a b : ℝ) : (0 : EuclideanSpace ℝ (Fin 2)) ∈ rectBoundary a b :=
  Or.inl (Or.inl (planarPt_zero_zero ▸ left_mem_segment ℝ (planarPt 0 0) (planarPt a 0)))

/-- `(a, 0)` belongs to `rectBoundary a b`. -/
theorem planarPt_right_mem_rectBoundary (a b : ℝ) : planarPt a 0 ∈ rectBoundary a b :=
  Or.inl (Or.inl (right_mem_segment ℝ (planarPt 0 0) (planarPt a 0)))

/-- `vonKochRight` (`(1, 0)`) belongs to `rectBoundary 1 b`. -/
theorem vonKochRight_mem_rectBoundary (b : ℝ) : vonKochRight ∈ rectBoundary 1 b := by
  have heq : planarPt 1 0 = vonKochRight := by ext i; fin_cases i <;> simp
  exact heq ▸ planarPt_right_mem_rectBoundary 1 b

/-- `rectBoundary a b` is a rectifiable curve for all `a, b : ℝ`. -/
theorem isRectifiableCurve_rectBoundary (a b : ℝ) : IsRectifiableCurve (rectBoundary a b) := by
  have h12 : IsRectifiableCurve
      (segment ℝ (planarPt 0 0) (planarPt a 0) ∪ segment ℝ (planarPt a 0) (planarPt a b)) :=
    (isRectifiableCurve_segment _ _).union (isRectifiableCurve_segment _ _)
      ⟨planarPt a 0, right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
  have h34 : IsRectifiableCurve
      (segment ℝ (planarPt 0 b) (planarPt a b) ∪ segment ℝ (planarPt 0 0) (planarPt 0 b)) :=
    (isRectifiableCurve_segment _ _).union (isRectifiableCurve_segment _ _)
      ⟨planarPt 0 b, left_mem_segment ℝ _ _, right_mem_segment ℝ _ _⟩
  exact h12.union h34
    ⟨planarPt 0 0, Or.inl (left_mem_segment ℝ _ _), Or.inr (left_mem_segment ℝ _ _)⟩

/-- For `0 ≤ a` and `0 ≤ b`, `μH[1] (rectBoundary a b) ≤ ENNReal.ofReal (2 * (a + b))`. -/
theorem hausdorffMeasure_rectBoundary_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    μH[1] (rectBoundary a b) ≤ ENNReal.ofReal (2 * (a + b)) := by
  have hd1 : dist (planarPt 0 0) (planarPt a 0) = a := by
    rw [dist_planarPt_eq, show (0 - a) ^ 2 + (0 - 0 : ℝ) ^ 2 = a ^ 2 by ring, Real.sqrt_sq ha]
  have hd2 : dist (planarPt a 0) (planarPt a b) = b := by
    rw [dist_planarPt_eq, show (a - a : ℝ) ^ 2 + (0 - b) ^ 2 = b ^ 2 by ring, Real.sqrt_sq hb]
  have hd3 : dist (planarPt 0 b) (planarPt a b) = a := by
    rw [dist_planarPt_eq, show (0 - a) ^ 2 + (b - b : ℝ) ^ 2 = a ^ 2 by ring, Real.sqrt_sq ha]
  have hd4 : dist (planarPt 0 0) (planarPt 0 b) = b := by
    rw [dist_planarPt_eq, show (0 - 0 : ℝ) ^ 2 + (0 - b) ^ 2 = b ^ 2 by ring, Real.sqrt_sq hb]
  calc
    μH[1] (rectBoundary a b)
      ≤ (μH[1] (segment ℝ (planarPt 0 0) (planarPt a 0)) +
          μH[1] (segment ℝ (planarPt a 0) (planarPt a b))) +
        (μH[1] (segment ℝ (planarPt 0 b) (planarPt a b)) +
          μH[1] (segment ℝ (planarPt 0 0) (planarPt 0 b))) :=
      (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) (measure_union_le _ _))
    _ = (ENNReal.ofReal a + ENNReal.ofReal b) + (ENNReal.ofReal a + ENNReal.ofReal b) := by
      simp only [hausdorffMeasure_segment, edist_dist, hd1, hd2, hd3, hd4]
    _ = ENNReal.ofReal (2 * (a + b)) := by
      rw [← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_add (add_nonneg ha hb) (add_nonneg ha hb)]
      congr 1; ring

/-- For `0 ≤ a` and `0 ≤ b`, `(μH[1] (rectBoundary a b)).toReal ≤ 2 * (a + b)`. -/
theorem toReal_hausdorffMeasure_rectBoundary_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (μH[1] (rectBoundary a b)).toReal ≤ 2 * (a + b) :=
  ENNReal.toReal_le_of_le_ofReal (by positivity) (hausdorffMeasure_rectBoundary_le ha hb)

private theorem mem_horiz_segment {t c : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    planarPt t c ∈ segment ℝ (planarPt 0 c) (planarPt 1 c) := by
  refine ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, by ring, ?_⟩
  ext i; fin_cases i
  · simp [PiLp.add_apply, PiLp.smul_apply]
  · simp [PiLp.add_apply, PiLp.smul_apply]; ring

private theorem mem_vert_segment {c t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 3)) :
    planarPt c t ∈ segment ℝ (planarPt c 0) (planarPt c (1 / 3)) := by
  refine ⟨1 - 3 * t, 3 * t, by linarith [ht.2], by linarith [ht.1], by ring, ?_⟩
  ext i; fin_cases i
  · simp [PiLp.add_apply, PiLp.smul_apply]; ring
  · simp [PiLp.add_apply, PiLp.smul_apply]; ring

private theorem clamp_mem_Icc_and_sq_le {a b u v : ℝ} (hab : a ≤ b) (hv : v ∈ Set.Icc a b) :
    max a (min b u) ∈ Set.Icc a b ∧ (u - max a (min b u)) ^ 2 ≤ (u - v) ^ 2 := by
  refine ⟨⟨le_max_left a _, max_le hab (min_le_left b u)⟩, ?_⟩
  rcases lt_or_ge u a with hua | hau
  · rw [max_eq_left (min_le_of_right_le hua.le)]; nlinarith [hv.1]
  · rcases le_or_gt u b with hub | hbu
    · rw [min_eq_right hub, max_eq_right hau]; nlinarith [sq_nonneg (u - v)]
    · rw [min_eq_left hbu.le, max_eq_right hab]; nlinarith [hv.2]

/-- For `1 / 3 ≤ r`, `Metric.cthickening r vonKochSnowflake` is contained in
`Metric.cthickening r (rectBoundary 1 (1 / 3))`. -/
theorem cthickening_vonKochSnowflake_subset_rectBoundary {r : ℝ} (hr : 1 / 3 ≤ r) :
    Metric.cthickening r vonKochSnowflake ⊆ Metric.cthickening r (rectBoundary 1 (1 / 3)) := by
  have hr0 : 0 ≤ r := by linarith
  intro z hz
  rw [cthickening_eq_setOf_exists_dist_le isCompact_vonKochSnowflake hr0] at hz
  rw [cthickening_eq_setOf_exists_dist_le (isRectifiableCurve_rectBoundary 1 (1 / 3)).isCompact hr0]
  obtain ⟨s, hs, hzs⟩ := hz
  obtain ⟨hs0, hs1⟩ := coords_mem_Icc_of_mem_vonKochSnowflake hs
  have hz_eq : z = planarPt (z 0) (z 1) := by ext i; fin_cases i <;> simp
  have hs_eq : s = planarPt (s 0) (s 1) := by ext i; fin_cases i <;> simp
  by_cases hz_in : z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 ∈ Set.Icc (0 : ℝ) (1 / 3)
  · refine ⟨planarPt (z 0) 0, Or.inl (Or.inl (mem_horiz_segment hz_in.1)), ?_⟩
    rw [hz_eq, dist_planarPt_eq]
    simp only [planarPt_zero_coord, sub_self, sub_zero]
    rw [show (0 : ℝ) ^ 2 + z 1 ^ 2 = z 1 ^ 2 by ring, Real.sqrt_sq hz_in.2.1]
    exact hz_in.2.2.trans hr
  · let x' := max 0 (min 1 (z 0))
    let y' := max 0 (min (1 / 3) (z 1))
    obtain ⟨hx', hsq0⟩ := clamp_mem_Icc_and_sq_le zero_le_one hs0
    obtain ⟨hy', hsq1⟩ := clamp_mem_Icc_and_sq_le (by norm_num : (0 : ℝ) ≤ 1 / 3) hs1
    refine ⟨planarPt x' y', ?_, ?_⟩
    · rcases lt_or_ge (z 0) 0 with hxlt | hxge
      · have hx0 : x' = 0 := max_eq_left (min_le_of_right_le hxlt.le)
        exact hx0 ▸ Or.inr (Or.inr (mem_vert_segment hy'))
      · rcases lt_or_ge 1 (z 0) with hxgt | hxle
        · have hx1 : x' = 1 := by dsimp [x']; rw [min_eq_left hxgt.le, max_eq_right zero_le_one]
          rw [hx1]; exact Or.inl (Or.inr (mem_vert_segment hy'))
        · rcases lt_or_ge (z 1) 0 with hylt | hyge
          · have hy0 : y' = 0 := max_eq_left (min_le_of_right_le hylt.le)
            exact hy0 ▸ Or.inl (Or.inl (mem_horiz_segment hx'))
          · have hygt : 1 / 3 < z 1 := by
              by_contra hle; exact hz_in ⟨⟨hxge, hxle⟩, ⟨hyge, not_lt.mp hle⟩⟩
            have hy1 : y' = 1 / 3 := by
              dsimp [y']; rw [min_eq_left hygt.le, max_eq_right (by positivity)]
            exact hy1 ▸ Or.inr (Or.inl (mem_horiz_segment hx'))
    · refine ( ?_ : dist z (planarPt x' y') ≤ dist z s).trans hzs
      rw [hz_eq, hs_eq, dist_planarPt_eq, dist_planarPt_eq]
      exact Real.sqrt_le_sqrt (add_le_add hsq0 hsq1)

/-- For all `1 / 3 ≤ r`, `1 ≤ Λ(B(S, r), r) ≤ 3`. -/
theorem mdpInfimum_cthickening_vonKochSnowflake_of_one_third_le {r : ℝ} (hr : 1 / 3 ≤ r) :
    1 ≤ mdpInfimum (Metric.cthickening r vonKochSnowflake) r ∧
      mdpInfimum (Metric.cthickening r vonKochSnowflake) r ≤ 3 := by
  have hr_pos : 0 < r := by linarith
  refine ⟨diam_vonKochSnowflake ▸ diam_le_mdpInfimum_cthickening isCompact_vonKochSnowflake hr_pos,
    ?_⟩
  have hrect := isRectifiableCurve_rectBoundary 1 (1 / 3)
  calc
    mdpInfimum (Metric.cthickening r vonKochSnowflake) r
      ≤ mdpInfimum (Metric.cthickening r (rectBoundary 1 (1 / 3))) r :=
        mdpInfimum_mono_set (cthickening_vonKochSnowflake_subset_rectBoundary hr)
          hrect.isBounded.cthickening hr_pos
    _ ≤ (μH[1] (rectBoundary 1 (1 / 3))).toReal := mdpInfimum_le_of_mem hrect Subset.rfl
    _ ≤ 2 * (1 + 1 / 3) := toReal_hausdorffMeasure_rectBoundary_le zero_le_one (by positivity)
    _ ≤ 3 := by norm_num

/-- Unit-scale bounds `1 ≤ Λ(B(S, r), r) ≤ 3` for `r ∈ Set.Ico (1 / 3) 1`. -/
theorem mdpInfimum_cthickening_vonKochSnowflake_unit_scale {r : ℝ} (hr : r ∈ Set.Ico (1 / 3) 1) :
    1 ≤ mdpInfimum (Metric.cthickening r vonKochSnowflake) r ∧
      mdpInfimum (Metric.cthickening r vonKochSnowflake) r ≤ 3 :=
  mdpInfimum_cthickening_vonKochSnowflake_of_one_third_le hr.1

/-! ### Small-scale rescaling exponent `snowflakeScaleExp` -/

/-- The positive integer rescaling exponent `k_r := ⌈-log_3(r) - 1⌉₊` for `0 < r < 1 / 3`. -/
noncomputable def snowflakeScaleExp (r : ℝ) : ℕ :=
  ⌈-Real.logb 3 r - 1⌉.toNat

/-- Definitional unfolding of `snowflakeScaleExp`. -/
theorem snowflakeScaleExp_def (r : ℝ) : snowflakeScaleExp r = ⌈-Real.logb 3 r - 1⌉.toNat := by rfl

/-- For `0 < r < 1 / 3`, `1 ≤ snowflakeScaleExp r` and `-log_3(r) - 1 ≤ k_r < -log_3(r)`. -/
theorem snowflakeScaleExp_bounds {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1 / 3) :
    1 ≤ snowflakeScaleExp r ∧
      -Real.logb 3 r - 1 ≤ (snowflakeScaleExp r : ℝ) ∧
      (snowflakeScaleExp r : ℝ) < -Real.logb 3 r := by
  have hlog : Real.logb 3 r < -1 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) hr₀]
    simpa [Real.rpow_neg_one] using hr₁
  let u : ℝ := -Real.logb 3 r - 1
  have hu_pos : 0 < u := by dsimp [u]; linarith
  have hceil_pos : (0 : ℤ) < ⌈u⌉ := Int.ceil_pos.mpr hu_pos
  have hcast_int : ((⌈u⌉.toNat : ℤ) : ℝ) = (⌈u⌉ : ℝ) := by
    rw [Int.toNat_of_nonneg hceil_pos.le]
  have hcast : (snowflakeScaleExp r : ℝ) = (⌈u⌉ : ℝ) := by
    simpa [snowflakeScaleExp_def, u] using hcast_int
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (1 : ℤ) ≤ ⌈u⌉ := hceil_pos
    have : 1 ≤ ⌈u⌉.toNat := by omega
    simpa [snowflakeScaleExp_def, u] using this
  · rw [hcast]; exact Int.le_ceil u
  · rw [hcast]; linarith [Int.ceil_lt_add_one u]

/-- For `0 < r < 1 / 3`, `1 ≤ snowflakeScaleExp r`. -/
theorem one_le_snowflakeScaleExp {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1 / 3) :
    1 ≤ snowflakeScaleExp r :=
  (snowflakeScaleExp_bounds hr₀ hr₁).1

/-- For `0 < r < 1 / 3`, `(3 : ℝ) ^ (snowflakeScaleExp r) * r ∈ [1 / 3, 1)`. -/
theorem snowflakeScaleExp_spec {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1 / 3) :
    1 / 3 ≤ (3 : ℝ) ^ snowflakeScaleExp r * r ∧ (3 : ℝ) ^ snowflakeScaleExp r * r < 1 := by
  obtain ⟨_, hlo, hhi⟩ := snowflakeScaleExp_bounds hr₀ hr₁
  have h3_neg : (3 : ℝ) ^ (-Real.logb 3 r) = r⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.rpow_logb (by norm_num) (by norm_num) hr₀]
  have hpow_eq : (3 : ℝ) ^ snowflakeScaleExp r = (3 : ℝ) ^ (snowflakeScaleExp r : ℝ) :=
    (Real.rpow_natCast 3 _).symm
  constructor
  · have hle := Real.rpow_le_rpow_of_exponent_le (x := (3 : ℝ)) (by norm_num) hlo
    have hlhs : (3 : ℝ) ^ (-Real.logb 3 r - 1) * r = 1 / 3 := by
      rw [sub_eq_add_neg, Real.rpow_add (by positivity), h3_neg, Real.rpow_neg_one]
      field_simp [hr₀.ne']
    rw [hpow_eq, ← hlhs]
    exact mul_le_mul_of_nonneg_right hle hr₀.le
  · have hlt := Real.rpow_lt_rpow_of_exponent_lt (x := (3 : ℝ)) (by norm_num) hhi
    rw [hpow_eq, ← inv_mul_cancel₀ hr₀.ne', ← h3_neg]
    exact mul_lt_mul_of_pos_right hlt hr₀

/-- Existence of the positive integer rescaling exponent `k_r` for `0 < r < 1 / 3`. -/
theorem exists_snowflake_scale {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1 / 3) :
    ∃ k : ℕ, 1 ≤ k ∧ 1 / 3 ≤ (3 : ℝ) ^ k * r ∧ (3 : ℝ) ^ k * r < 1 :=
  ⟨snowflakeScaleExp r, one_le_snowflakeScaleExp hr₀ hr₁, (snowflakeScaleExp_spec hr₀ hr₁).1,
    (snowflakeScaleExp_spec hr₀ hr₁).2⟩

/-- For `0 < r < 1 / 3`, `snowflakeScaleExp r` coincides with the integer supremum formula
`sSup {k : ℤ | (3 : ℝ) ^ k * r < 1 / 3} + 1`. -/
theorem snowflakeScaleExp_eq_sSup_add_one {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1 / 3) :
    (snowflakeScaleExp r : ℤ) = sSup {k : ℤ | (3 : ℝ) ^ k * r < 1 / 3} + 1 := by
  let u : ℝ := -Real.logb 3 r - 1
  have hlog : Real.logb 3 r < -1 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) hr₀]; simpa [Real.rpow_neg_one] using hr₁
  have hceil_pos : (0 : ℤ) < ⌈u⌉ := Int.ceil_pos.mpr (by dsimp [u]; linarith)
  have h3_u : (3 : ℝ) ^ u * r = 1 / 3 := by
    dsimp [u]
    rw [sub_eq_add_neg, Real.rpow_add (by positivity), Real.rpow_neg (by positivity),
      Real.rpow_logb (by norm_num) (by norm_num) hr₀, Real.rpow_neg_one]
    field_simp [hr₀.ne']
  have hset : {k : ℤ | (3 : ℝ) ^ k * r < 1 / 3} = Set.Iic (⌈u⌉ - 1) := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_Iic]
    rw [← h3_u, mul_lt_mul_iff_left₀ hr₀, ← Real.rpow_intCast,
      Real.rpow_lt_rpow_left_iff (by norm_num), ← Int.lt_ceil]
    omega
  rw [snowflakeScaleExp_def, Int.toNat_of_nonneg hceil_pos.le, hset, csSup_Iic]; ring

/-! ### Self-similar rectangular networks and two-sided `(4 / 3) ^ k_r` scaling -/

/-- Level-`k` self-similar union of `4 ^ k` rescaled `[0, 1] × [0, 1 / 3]` boundaries. -/
noncomputable def vonKochRectNet : ℕ → Set (EuclideanSpace ℝ (Fin 2))
  | 0 => rectBoundary 1 (1 / 3)
  | k + 1 => ⋃ i : Fin 4, vonKochMap i '' vonKochRectNet k

@[simp] theorem vonKochRectNet_zero : vonKochRectNet 0 = rectBoundary 1 (1 / 3) := by rfl
/-- Step unfolding of `vonKochRectNet (k + 1)`. -/
theorem vonKochRectNet_succ (k : ℕ) :
    vonKochRectNet (k + 1) = ⋃ i : Fin 4, vonKochMap i '' vonKochRectNet k := by rfl

private theorem zero_mem_vonKochRectNet (k : ℕ) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ vonKochRectNet k := by
  induction k with
  | zero => exact zero_mem_rectBoundary 1 (1 / 3)
  | succ _ ih => exact mem_iUnion.mpr ⟨0, 0, ih, vonKochMap_zero_zero⟩
private theorem vonKochRight_mem_vonKochRectNet (k : ℕ) : vonKochRight ∈ vonKochRectNet k := by
  induction k with
  | zero => exact vonKochRight_mem_rectBoundary (1 / 3)
  | succ _ ih => exact mem_iUnion.mpr ⟨3, vonKochRight, ih, vonKochMap_three_right⟩

/-- Every `vonKochRectNet k` has `μH[1] (vonKochRectNet k) ≤ ENNReal.ofReal (3 * (4 / 3) ^ k)`. -/
theorem hausdorffMeasure_vonKochRectNet_le (k : ℕ) :
    μH[1] (vonKochRectNet k) ≤ ENNReal.ofReal (3 * (4 / 3 : ℝ) ^ k) := by
  induction k with
  | zero =>
    refine (hausdorffMeasure_rectBoundary_le zero_le_one (by positivity)).trans ?_
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  | succ k ih =>
    have hc : ((1 / 3 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / 3) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      norm_num
    calc
      μH[1] (vonKochRectNet (k + 1))
        ≤ ∑ i : Fin 4, μH[1] (vonKochMap i '' vonKochRectNet k) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _i : Fin 4, ENNReal.ofReal (1 / 3) * ENNReal.ofReal (3 * (4 / 3 : ℝ) ^ k) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        calc
          μH[1] (vonKochMap i '' vonKochRectNet k)
            ≤ ((1 / 3 : ℝ≥0) : ℝ≥0∞) ^ (1 : ℝ) * μH[1] (vonKochRectNet k) :=
              (lipschitzWith_vonKochMap i).hausdorffMeasure_image_le zero_le_one _
          _ ≤ ENNReal.ofReal (1 / 3) * ENNReal.ofReal (3 * (4 / 3 : ℝ) ^ k) := by
              rw [ENNReal.rpow_one, hc]; exact mul_le_mul_of_nonneg_left ih zero_le
      _ = ENNReal.ofReal (3 * (4 / 3 : ℝ) ^ (k + 1)) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          Nat.cast_ofNat, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; rw [pow_succ]; ring

/-- Every `vonKochRectNet k` is a rectifiable curve. -/
theorem isRectifiableCurve_vonKochRectNet (k : ℕ) : IsRectifiableCurve (vonKochRectNet k) := by
  induction k with
  | zero => exact isRectifiableCurve_rectBoundary 1 (1 / 3)
  | succ k ih =>
    rw [isRectifiableCurve_iff]
    exact ⟨⟨0, zero_mem_vonKochRectNet (k + 1)⟩,
      isCompact_iUnion fun i ↦ ih.isCompact.image (continuous_vonKochMap i),
      isConnected_iUnion_vonKochMap ih.isConnected (zero_mem_vonKochRectNet k)
        (vonKochRight_mem_vonKochRectNet k),
      (hausdorffMeasure_vonKochRectNet_le (k + 1)).trans_lt ENNReal.ofReal_lt_top⟩

/-- `(μH[1] (vonKochRectNet k)).toReal ≤ 3 * (4 / 3 : ℝ) ^ k`. -/
theorem toReal_hausdorffMeasure_vonKochRectNet_le (k : ℕ) :
    (μH[1] (vonKochRectNet k)).toReal ≤ 3 * (4 / 3 : ℝ) ^ k :=
  ENNReal.toReal_le_of_le_ofReal (by positivity) (hausdorffMeasure_vonKochRectNet_le k)

/-- When `1 / 3 ≤ (3 : ℝ) ^ k * r`, `vonKochRectNet k` covers
`Metric.cthickening r vonKochSnowflake` within radius `r`. -/
theorem cthickening_vonKochSnowflake_subset_vonKochRectNet (k : ℕ) {r : ℝ}
    (hr : 1 / 3 ≤ (3 : ℝ) ^ k * r) :
    Metric.cthickening r vonKochSnowflake ⊆ Metric.cthickening r (vonKochRectNet k) := by
  induction k generalizing r with
  | zero => rw [pow_zero, one_mul] at hr; exact cthickening_vonKochSnowflake_subset_rectBoundary hr
  | succ k ih =>
    have hr_pos : 0 < r := by
      have hpos : (0 : ℝ) < (3 : ℝ) ^ (k + 1) := by positivity
      nlinarith
    have hih := ih (r := 3 * r) (by rw [pow_succ] at hr; linarith)
    intro z hz
    rw [cthickening_eq_setOf_exists_dist_le isCompact_vonKochSnowflake hr_pos.le] at hz
    rw [cthickening_eq_setOf_exists_dist_le
      (isRectifiableCurve_vonKochRectNet (k + 1)).isCompact hr_pos.le]
    obtain ⟨s, hs, hzs⟩ := hz
    rw [vonKochSnowflake_eq_iUnion] at hs
    rcases mem_iUnion.mp hs with ⟨i, s₀, hs₀, rfl⟩
    let x₀ : EuclideanSpace ℝ (Fin 2) :=
      (planarRot (vonKochAngle i)).symm ((3 : ℝ) • (z - vonKochShift i))
    have hx₀_eq : vonKochMap i x₀ = z := by
      rw [vonKochMap_def, LinearIsometryEquiv.apply_symm_apply, smul_smul,
        show (1 / 3 : ℝ) * 3 = 1 by ring, one_smul, sub_add_cancel]
    have hx₀_dist : dist x₀ s₀ ≤ 3 * r := by
      have hd := hzs; rw [← hx₀_eq, dist_vonKochMap] at hd; linarith
    have hx₀_mem : x₀ ∈ Metric.cthickening (3 * r) (vonKochRectNet k) :=
      hih (mem_cthickening_of_dist_le x₀ s₀ (3 * r) vonKochSnowflake hs₀ hx₀_dist)
    rw [cthickening_eq_setOf_exists_dist_le (isRectifiableCurve_vonKochRectNet k).isCompact
      (by positivity)] at hx₀_mem
    obtain ⟨q₀, hq₀, hxq⟩ := hx₀_mem
    refine ⟨vonKochMap i q₀, mem_iUnion.mpr ⟨i, q₀, hq₀, rfl⟩, ?_⟩
    rw [← hx₀_eq, dist_vonKochMap]; linarith

/-- Disjoint-slice measure sum for the `r`-ball hit sets `Γ_{A_{j, 2}}` (`3 ≤ k`, `0 ≤ r`,
`(3 : ℝ) ^ k * r < 1`) on any closed curve `Γ`. -/
theorem sum_hausdorffMeasure_vonKochSubpiece_hit_le {k : ℕ} (hk : 3 ≤ k) {r : ℝ} (hr₀ : 0 ≤ r)
    (hr₁ : (3 : ℝ) ^ k * r < 1) {Γ : Set (EuclideanSpace ℝ (Fin 2))} (hΓ : IsClosed Γ) :
    ∑ j : Fin (4 ^ (k - 2)),
        μH[1] {x ∈ Γ | (Metric.closedBall x r ∩ vonKochSubpiece k j 1).Nonempty} ≤ μH[1] Γ := by
  let H : Fin (4 ^ (k - 2)) → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun j ↦ {x ∈ Γ | (Metric.closedBall x r ∩ vonKochSubpiece k j 1).Nonempty}
  have hH_eq : ∀ j, H j = Γ ∩ Metric.cthickening r (vonKochSubpiece k j 1) := fun j ↦ by
    ext x; rw [cthickening_eq_setOf_exists_dist_le (isCompact_vonKochSubpiece k j 1) hr₀]
    simp only [H, Set.mem_ofPred_eq, mem_inter_iff, Set.Nonempty, mem_closedBall]
    exact ⟨fun ⟨hx, y, hxy, hy⟩ ↦ ⟨hx, y, hy, by rwa [dist_comm]⟩,
      fun ⟨hx, y, hy, hxy⟩ ↦ ⟨hx, y, by rwa [dist_comm], hy⟩⟩
  have hmeas : ∀ j ∈ (Finset.univ : Finset (Fin (4 ^ (k - 2)))), MeasurableSet (H j) :=
    fun j _ ↦ by rw [hH_eq j]; exact (hΓ.inter isClosed_cthickening).measurableSet
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (4 ^ (k - 2))))) H := by
    intro j _ m _ hjm
    change Disjoint (H j) (H m); rw [Set.disjoint_iff_inter_eq_empty]
    refine subset_empty_iff.mp ((inter_subset_inter_right _ ?_).trans_eq
      (vonKochSubpiece_inter_vonKochGroup_eq_empty hk hr₁ Γ hjm))
    rintro x ⟨hxΓ, p, hpx, hp⟩
    exact ⟨hxΓ, p, hpx, vonKochSubpiece_subset_vonKochGroup k m 1 hp⟩
  rw [← measure_biUnion_finset hdisj hmeas]
  exact measure_mono (iUnion₂_subset fun j _ x hx ↦ hx.1)

private theorem three_sqrt_three_gt_five : (5 : ℝ) < 3 * Real.sqrt 3 := by
  have hsq : (5 : ℝ) ^ 2 < (3 * Real.sqrt 3) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [Real.sqrt_nonneg 3]

private theorem dist_vonKochSubpiece_gt_five_halves_mul {k : ℕ} (hk : 3 ≤ k) {r : ℝ}
    (hr₁ : (3 : ℝ) ^ k * r < 1) {j m : Fin (4 ^ (k - 2))} (hjm : j ≠ m)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ vonKochSubpiece k j 1)
    (hq : q ∈ vonKochGroup k m) : (5 / 2 : ℝ) * r < dist p q := by
  have hsep := dist_vonKochSubpiece_one_vonKochGroup_ge hk hjm hp hq
  set s := k - 1; have hk' : k = s + 1 := by omega
  have hmul' : (3 : ℝ) ^ s * (3 : ℝ)⁻¹ ^ s = 1 := by rw [← mul_pow]; norm_num
  have h3k : (3 : ℝ) ^ k * (Real.sqrt 3 / 2 * (3 : ℝ)⁻¹ ^ s) = 3 * Real.sqrt 3 / 2 := by
    rw [hk', pow_succ]; linear_combination (3 * Real.sqrt 3 / 2) * hmul'
  have hpos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
  by_contra! hle
  have hineq : 3 * Real.sqrt 3 / 2 ≤ (5 / 2 : ℝ) * ((3 : ℝ) ^ k * r) := by
    calc
      3 * Real.sqrt 3 / 2 = (3 : ℝ) ^ k * (Real.sqrt 3 / 2 * (3 : ℝ)⁻¹ ^ s) := h3k.symm
      _ ≤ (3 : ℝ) ^ k * ((5 / 2 : ℝ) * r) :=
        mul_le_mul_of_nonneg_left (hsep.trans hle) hpos.le
      _ = (5 / 2 : ℝ) * ((3 : ℝ) ^ k * r) := by ring
  linarith [three_sqrt_three_gt_five]

private theorem mdpInfimum_vonKochSnowflake_lower_of_three_le {k : ℕ} (hk : 3 ≤ k) {r : ℝ}
    (hr₀ : 0 < r) (hr_lo : 1 / 3 ≤ (3 : ℝ) ^ k * r) (hr_hi : (3 : ℝ) ^ k * r < 1) :
    (1 / 192 : ℝ) * (4 / 3 : ℝ) ^ k ≤ mdpInfimum (Metric.cthickening r vonKochSnowflake) r := by
  rw [le_mdpInfimum_iff_of_isBounded isCompact_vonKochSnowflake.isBounded.cthickening hr₀]
  intro Γ hΓ hcov
  let Γj : Fin (4 ^ (k - 2)) → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun j ↦ Γ ∩ Metric.cthickening ((5 / 4) * r) (vonKochSubpiece k j 1)
  have hmeas : ∀ j ∈ (Finset.univ : Finset (Fin (4 ^ (k - 2)))), MeasurableSet (Γj j) :=
    fun j _ ↦ (hΓ.isClosed.inter isClosed_cthickening).measurableSet
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (4 ^ (k - 2))))) Γj := by
    intro j _ m _ hjm
    change Disjoint (Γj j) (Γj m)
    rw [Set.disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]
    rintro x ⟨⟨_, hxj⟩, ⟨_, hxm⟩⟩
    rw [cthickening_eq_setOf_exists_dist_le (isCompact_vonKochSubpiece k j 1)
      (by positivity)] at hxj
    rw [cthickening_eq_setOf_exists_dist_le (isCompact_vonKochSubpiece k m 1)
      (by positivity)] at hxm
    obtain ⟨p, hp, hxp⟩ := hxj; obtain ⟨q, hq, hxq⟩ := hxm
    have hgt := dist_vonKochSubpiece_gt_five_halves_mul hk hr_hi hjm hp
      (vonKochSubpiece_subset_vonKochGroup k m 1 hq)
    have htri := dist_triangle p x q
    rw [dist_comm p x] at htri; linarith
  have hslice : ∀ j : Fin (4 ^ (k - 2)), ENNReal.ofReal (r / 4) ≤ μH[1] (Γj j) := fun j ↦ by
    let A := vonKochSubpiece k j 1
    rcases vonKochSubpiece_nonempty k j 1 with ⟨p₀, hp₀⟩
    have hAne : A.Nonempty := ⟨p₀, hp₀⟩
    have hp₀_cov : p₀ ∈ Metric.cthickening r Γ :=
      hcov (self_subset_cthickening _ (vonKochSubpiece_subset_vonKochSnowflake k j 1 hp₀))
    rw [cthickening_eq_setOf_exists_dist_le hΓ.isCompact hr₀.le] at hp₀_cov
    obtain ⟨x₀, hx₀, hpx₀⟩ := hp₀_cov
    have hx₀_le : Metric.infDist x₀ A ≤ r :=
      (Metric.infDist_le_dist_of_mem hp₀).trans (by rwa [dist_comm])
    have hcard : 2 ≤ 4 ^ (k - 2) := by
      have : 4 ^ 1 ≤ 4 ^ (k - 2) := Nat.pow_le_pow_right (by positivity) (by omega)
      omega
    let m : Fin (4 ^ (k - 2)) := if j.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hjm : j ≠ m := by
      intro heq; have hv := congrArg Fin.val heq
      by_cases hj0 : j.1 = 0 <;> simp [m, hj0] at hv
    obtain ⟨q₀, hq₀⟩ := vonKochSubpiece_nonempty k m 1
    have hq₀_cov : q₀ ∈ Metric.cthickening r Γ :=
      hcov (self_subset_cthickening _ (vonKochSubpiece_subset_vonKochSnowflake k m 1 hq₀))
    rw [cthickening_eq_setOf_exists_dist_le hΓ.isCompact hr₀.le] at hq₀_cov
    obtain ⟨x₁, hx₁, hqx₁⟩ := hq₀_cov
    have hx₁_ge : (3 / 2 : ℝ) * r ≤ Metric.infDist x₁ A := by
      rw [Metric.le_infDist hAne]; intro p hp
      have hgt := dist_vonKochSubpiece_gt_five_halves_mul hk hr_hi hjm hp
        (vonKochSubpiece_subset_vonKochGroup k m 1 hq₀)
      have htri := dist_triangle p x₁ q₀
      rw [dist_comm x₁ q₀, dist_comm p x₁] at htri; linarith
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Metric.infDist x A
    have hglip : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
      exact ⟨by linarith [Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := A),
        dist_comm x y],
        by linarith [Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := A)]⟩
    have hIcc_Γ : Set.Icc r ((5 / 4) * r) ⊆ g '' Γ :=
      (Set.Icc_subset_Icc hx₀_le (by dsimp [g]; linarith)).trans
        ((hΓ.isPreconnected.image g hglip.continuous.continuousOn).Icc_subset
          (mem_image_of_mem g hx₀) (mem_image_of_mem g hx₁))
    have hIcc_Γj : Set.Icc r ((5 / 4) * r) ⊆ g '' (Γj j) := fun y hy ↦ by
      obtain ⟨x, hxΓ, rfl⟩ := hIcc_Γ hy
      refine ⟨x, ⟨hxΓ, ?_⟩, rfl⟩
      rw [cthickening_eq_setOf_infDist_le hAne (by positivity)]
      exact hy.2
    calc
      ENNReal.ofReal (r / 4) = ENNReal.ofReal ((5 / 4) * r - r) := by congr 1; ring
      _ = volume (Set.Icc r ((5 / 4) * r)) := Real.volume_Icc.symm
      _ = μH[1] (Set.Icc r ((5 / 4) * r)) := hausdorffMeasure_real.symm ▸ rfl
      _ ≤ μH[1] (g '' Γj j) := measure_mono hIcc_Γj
      _ ≤ (1 : ℝ≥0∞) ^ (1 : ℝ) * μH[1] (Γj j) := hglip.hausdorffMeasure_image_le zero_le_one _
      _ = μH[1] (Γj j) := by simp
  have hsum : ENNReal.ofReal ((4 : ℝ) ^ (k - 2) * (r / 4)) ≤ μH[1] Γ := by
    calc
      ENNReal.ofReal ((4 : ℝ) ^ (k - 2) * (r / 4))
        = ∑ _j ∈ (Finset.univ : Finset (Fin (4 ^ (k - 2)))), ENNReal.ofReal (r / 4) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), Nat.cast_pow,
            Nat.cast_ofNat]
      _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin (4 ^ (k - 2)))), μH[1] (Γj j) :=
          Finset.sum_le_sum fun j _ ↦ hslice j
      _ = μH[1] (⋃ j ∈ (Finset.univ : Finset (Fin (4 ^ (k - 2)))), Γj j) :=
          (measure_biUnion_finset hdisj hmeas).symm
      _ ≤ μH[1] Γ := measure_mono (iUnion₂_subset fun j _ x hx ↦ hx.1)
  have hreal : (4 : ℝ) ^ (k - 2) * (r / 4) ≤ (μH[1] Γ).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hΓ.hausdorffMeasure_ne_top).mp hsum
  have hr_ge : (1 / 3 : ℝ) * (3 : ℝ)⁻¹ ^ k ≤ r := by
    have hmul : (3 : ℝ)⁻¹ ^ k * ((3 : ℝ) ^ k * r) = r := by
      rw [← mul_assoc, ← mul_pow]; norm_num
    calc
      (1 / 3 : ℝ) * (3 : ℝ)⁻¹ ^ k = (3 : ℝ)⁻¹ ^ k * (1 / 3) := mul_comm _ _
      _ ≤ (3 : ℝ)⁻¹ ^ k * ((3 : ℝ) ^ k * r) := mul_le_mul_of_nonneg_left hr_lo (by positivity)
      _ = r := hmul
  have h43 : (1 / 192 : ℝ) * (4 / 3 : ℝ) ^ k =
      (4 : ℝ) ^ (k - 2) * ((1 / 12) * (3 : ℝ)⁻¹ ^ k) := by
    set s := k - 2; have hk2 : k = s + 2 := by omega
    rw [hk2, div_eq_mul_inv (4 : ℝ) 3, mul_pow, pow_add]; ring
  calc
    (1 / 192 : ℝ) * (4 / 3 : ℝ) ^ k
      = (4 : ℝ) ^ (k - 2) * ((1 / 12) * (3 : ℝ)⁻¹ ^ k) := h43
    _ ≤ (4 : ℝ) ^ (k - 2) * (r / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ (μH[1] Γ).toReal := hreal

/-- Explicit two-sided `(4 / 3) ^ k_r` scaling bounds for `Λ(B(S, r), r)` with constant `576` on
`0 < r < 1 / 3`. -/
theorem mdpInfimum_cthickening_vonKochSnowflake_scale_bounds {r : ℝ} (hr₀ : 0 < r)
    (hr₁ : r < 1 / 3) :
    let k := snowflakeScaleExp r
    let r' := (3 : ℝ) ^ k * r
    (576 : ℝ)⁻¹ * mdpInfimum (Metric.cthickening r' vonKochSnowflake) r' * (4 / 3 : ℝ) ^ k ≤
        mdpInfimum (Metric.cthickening r vonKochSnowflake) r ∧
      mdpInfimum (Metric.cthickening r vonKochSnowflake) r ≤
        576 * mdpInfimum (Metric.cthickening r' vonKochSnowflake) r' * (4 / 3 : ℝ) ^ k := by
  dsimp only
  set k := snowflakeScaleExp r
  set r' := (3 : ℝ) ^ k * r
  obtain ⟨hr'_lo, hr'_hi⟩ := snowflakeScaleExp_spec hr₀ hr₁
  obtain ⟨hunit_lo, hunit_hi⟩ := mdpInfimum_cthickening_vonKochSnowflake_of_one_third_le hr'_lo
  constructor
  · by_cases hk3 : 3 ≤ k
    · have hlo := mdpInfimum_vonKochSnowflake_lower_of_three_le hk3 hr₀ hr'_lo hr'_hi
      have hpow_nn : (0 : ℝ) ≤ (4 / 3 : ℝ) ^ k := by positivity
      nlinarith
    · have hk_le : k ≤ 2 := by omega
      have hpow_le : (4 / 3 : ℝ) ^ k ≤ (4 / 3 : ℝ) ^ 2 :=
        pow_le_pow_right₀ (by norm_num) hk_le
      have hdiam := diam_vonKochSnowflake ▸
        diam_le_mdpInfimum_cthickening isCompact_vonKochSnowflake hr₀
      have hpow_nn : (0 : ℝ) ≤ (4 / 3 : ℝ) ^ k := by positivity
      have hmdp_nn : 0 ≤ mdpInfimum (Metric.cthickening r' vonKochSnowflake) r' := by linarith
      nlinarith [show (4 / 3 : ℝ) ^ 2 = 16 / 9 by norm_num]
  · have hrect := isRectifiableCurve_vonKochRectNet k
    have hcov := cthickening_vonKochSnowflake_subset_vonKochRectNet k hr'_lo
    have hub : mdpInfimum (Metric.cthickening r vonKochSnowflake) r ≤ 3 * (4 / 3 : ℝ) ^ k :=
      (mdpInfimum_mono_set hcov hrect.isBounded.cthickening hr₀).trans
        ((mdpInfimum_le_of_mem hrect Subset.rfl).trans
          (toReal_hausdorffMeasure_vonKochRectNet_le k))
    have hpow_nn : (0 : ℝ) ≤ (4 / 3 : ℝ) ^ k := by positivity
    nlinarith

/-- Self-similar two-sided `(4 / 3) ^ k_r` scaling of `Λ(B(S, r), r)` for `0 < r < 1 / 3`. -/
theorem exists_mdpInfimum_cthickening_vonKochSnowflake_scale :
    ∃ C > 1, ∀ r, 0 < r → r < 1 / 3 →
      let k := snowflakeScaleExp r
      let r' := (3 : ℝ) ^ k * r
      C⁻¹ * mdpInfimum (Metric.cthickening r' vonKochSnowflake) r' * (4 / 3 : ℝ) ^ k ≤
          mdpInfimum (Metric.cthickening r vonKochSnowflake) r ∧
        mdpInfimum (Metric.cthickening r vonKochSnowflake) r ≤
          C * mdpInfimum (Metric.cthickening r' vonKochSnowflake) r' * (4 / 3 : ℝ) ^ k :=
  ⟨576, by norm_num, fun _ hr₀ hr₁ ↦ mdpInfimum_cthickening_vonKochSnowflake_scale_bounds hr₀ hr₁⟩

/-! ### Sharp asymptotic power law `r ^ ((α - 1) / α)` on `(0, 1)` -/

/-- Exact change-of-base power identity `(4 / 3) ^ (-log_3 r) = r ^ ((α - 1) / α)` for `0 < r` and
`α = log_4 3`. -/
theorem rpow_four_thirds_neg_logb_three {r : ℝ} (hr : 0 < r) :
    (4 / 3 : ℝ) ^ (-Real.logb 3 r) = r ^ ((Real.logb 4 3 - 1) / Real.logb 4 3) := by
  have hlog3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hlog4 : Real.log 4 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4 / 3), Real.rpow_def_of_pos hr]
  congr 1
  rw [Real.log_div (by norm_num) (by norm_num), Real.logb, Real.logb]
  field_simp
  ring

/-- Explicit two-sided power-law bounds for `Λ(B(S, r), r)` on `0 < r < 1` with constant `768` and
exponent `(α - 1) / α` (`α = log_4 3`). -/
theorem mdpInfimum_cthickening_vonKochSnowflake_bounds {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    (768 : ℝ)⁻¹ * r ^ ((Real.logb 4 3 - 1) / Real.logb 4 3) ≤
        mdpInfimum (Metric.cthickening r vonKochSnowflake) r ∧
      mdpInfimum (Metric.cthickening r vonKochSnowflake) r ≤
        768 * r ^ ((Real.logb 4 3 - 1) / Real.logb 4 3) := by
  set α := Real.logb 4 3
  have hpow_eq := rpow_four_thirds_neg_logb_three hr₀
  rcases lt_or_ge r (1 / 3) with hsmall | hlarge
  · obtain ⟨hscale_lo, hscale_hi⟩ := mdpInfimum_cthickening_vonKochSnowflake_scale_bounds hr₀ hsmall
    obtain ⟨_, hk_lo, hk_hi⟩ := snowflakeScaleExp_bounds hr₀ hsmall
    obtain ⟨hunit_lo, hunit_hi⟩ := mdpInfimum_cthickening_vonKochSnowflake_of_one_third_le
      (snowflakeScaleExp_spec hr₀ hsmall).1
    set k := snowflakeScaleExp r
    have hk_rpow : (4 / 3 : ℝ) ^ k = (4 / 3 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast _ _).symm
    have hhi_pow : (4 / 3 : ℝ) ^ k ≤ r ^ ((α - 1) / α) := by
      rw [hk_rpow, ← hpow_eq]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_hi.le
    have hlo_pow : (3 / 4 : ℝ) * r ^ ((α - 1) / α) ≤ (4 / 3 : ℝ) ^ k := by
      have h1 := Real.rpow_le_rpow_of_exponent_le (x := (4 / 3 : ℝ)) (by norm_num) hk_lo
      have hlhs : (4 / 3 : ℝ) ^ (-Real.logb 3 r - 1) = (3 / 4 : ℝ) * r ^ ((α - 1) / α) := by
        rw [sub_eq_add_neg, Real.rpow_add (by norm_num), hpow_eq, Real.rpow_neg_one]; ring
      rwa [← hk_rpow, hlhs] at h1
    have hpos_rpow : 0 ≤ r ^ ((α - 1) / α) := Real.rpow_nonneg hr₀.le _
    have hpos_43 : 0 ≤ (4 / 3 : ℝ) ^ k := by positivity
    refine ⟨by nlinarith, ?_⟩
    have hrect := isRectifiableCurve_vonKochRectNet k
    have hcov := cthickening_vonKochSnowflake_subset_vonKochRectNet k
      (snowflakeScaleExp_spec hr₀ hsmall).1
    have hub : mdpInfimum (Metric.cthickening r vonKochSnowflake) r ≤ 3 * (4 / 3 : ℝ) ^ k :=
      (mdpInfimum_mono_set hcov hrect.isBounded.cthickening hr₀).trans
        ((mdpInfimum_le_of_mem hrect Subset.rfl).trans
          (toReal_hausdorffMeasure_vonKochRectNet_le k))
    linarith
  · obtain ⟨hunit_lo, hunit_hi⟩ := mdpInfimum_cthickening_vonKochSnowflake_of_one_third_le hlarge
    have hlog_neg : Real.logb 3 r < 0 := Real.logb_neg (by norm_num) hr₀ hr₁
    have hlog_ge : -1 ≤ Real.logb 3 r := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hr₀]
      simpa [Real.rpow_neg_one] using hlarge
    have hrpow_ge_one : 1 ≤ r ^ ((α - 1) / α) := by
      rw [← hpow_eq]
      have h := Real.rpow_le_rpow_of_exponent_le (x := (4 / 3 : ℝ)) (y := 0)
        (z := -Real.logb 3 r) (by norm_num) (by linarith)
      rwa [Real.rpow_zero] at h
    have hrpow_le : r ^ ((α - 1) / α) ≤ 4 / 3 := by
      rw [← hpow_eq]
      have h := Real.rpow_le_rpow_of_exponent_le (x := (4 / 3 : ℝ)) (y := -Real.logb 3 r)
        (z := 1) (by norm_num) (by linarith)
      rwa [Real.rpow_one] at h
    exact ⟨by linarith, by linarith⟩

/-- Power-law asymptotics of `Λ(B(S, r), r)` on `0 < r < 1` for the `1/3`-von Koch snowflake `S`
with exponent `(α - 1) / α`, `α = log_4(3)`. -/
theorem exists_mdpInfimum_cthickening_vonKochSnowflake_bounds :
    ∃ C > 1, ∀ r, 0 < r → r < 1 →
      C⁻¹ * r ^ ((Real.logb 4 3 - 1) / Real.logb 4 3) ≤
          mdpInfimum (Metric.cthickening r vonKochSnowflake) r ∧
        mdpInfimum (Metric.cthickening r vonKochSnowflake) r ≤
          C * r ^ ((Real.logb 4 3 - 1) / Real.logb 4 3) :=
  ⟨768, by norm_num, fun _ hr₀ hr₁ ↦ mdpInfimum_cthickening_vonKochSnowflake_bounds hr₀ hr₁⟩

end Papers.arxiv_2309_08055
