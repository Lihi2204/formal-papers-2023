module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guilherme D. da Fonseca, Yan Gerard,
   Bastien Rivier, "Short Flip Sequences to Untangle Segments in the Plane", arXiv:2307.00853,
   https://arxiv.org/abs/2307.00853. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00853.RemovalTwoOutsideTTI

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 3.4 (`TTO` Case): Geometric Barriers and Farthest-First `CC` Loop

This module establishes the self-contained geometric building blocks for the `TTO` case
(`Disjoint (openSegment ℝ q q') (convexHull ℝ C)`) of Theorem 3.4 (`thm:2OutsideR`):

1. `exists_extreme_sep_TTO` & `not_neg_param_of_sep`: WLOG `q'` is strictly separated from
   `insert q C`, ruling out negative line parameters `λ ≤ 0` on `lineThrough q' r`.
2. `isCTO_of_segCross_CTO`: crossing a `CTO`-segment `s(q', r)` forces `s(q, r)` to be `CTO`.
3. `isCTO_of_lineCross_beyond`: if a `q`-segment crosses a `CTI` line `lineThrough q' r` beyond `r`
   (`λ > 1`), then `s(q, r)` is `CTO`.
4. `not_segCross_closest_flip`: flipping `s(q, p)` with the closest `q'`-crossing `s(q', r₁)` makes
   `s(q, r₁)` avoid all remaining `q'`-segments.
5. `disjoint_Qactive_of_q_seg` & `disjoint_Qactive_of_cc_not_mem_Cact`: Quadrant Barrier lemmas for
   `Q_active(lineThrough q p₀, lineThrough q' r_far)`.
6. `stepA_farthest_outside`: active-set farthest-first `CC` loop stopping only when `s(q, p')` is
   crossing-free or its globally farthest crossing is a `q'`-segment `s(q', r_far) ∈ S_T`.
-/

public section

namespace Papers.arxiv_2307_00853

open scoped RealInnerProductSpace

/-! ### Extreme Separation and Negative-Parameter Exclusion -/

/-- From `TTO` disjointness `Disjoint (openSegment ℝ q q') (convexHull ℝ C)` and
`q, q' ∉ convexHull ℝ C`, `segment ℝ q q'` is disjoint from `convexHull ℝ C`, so there is a
separating normal `v` separating either `q'` from `insert q C` or `q` from `insert q' C`. -/
theorem exists_extreme_sep_TTO {C : Finset Point} {q q' : Point}
    (hq_out : q ∉ convexHull ℝ (C : Set Point))
    (hq'_out : q' ∉ convexHull ℝ (C : Set Point)) (hqq' : q ≠ q')
    (hTTO : Disjoint (openSegment ℝ q q') (convexHull ℝ (C : Set Point))) :
    (∃ v : Point, ∀ x ∈ insert q C, inner ℝ v x < inner ℝ v q') ∨
    (∃ v : Point, ∀ x ∈ insert q' C, inner ℝ v x < inner ℝ v q) := by
  have hseg_disj : Disjoint (segment ℝ q q') (convexHull ℝ (C : Set Point)) := by
    rw [Set.disjoint_left]
    intro x hx_seg hx_hull
    rcases (mem_segment_iff_eq_or_mem_openSegment.mp hx_seg) with rfl | rfl | hx_open
    · exact hq_out hx_hull
    · exact hq'_out hx_hull
    · exact Set.disjoint_left.mp hTTO hx_open hx_hull
  obtain ⟨v, _, c, hcq, hcq', hne, hC⟩ := exists_sep_TTO hqq' hseg_disj
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left
    refine ⟨v, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxC
    · exact hlt
    · exact (hC x hxC).trans hcq'
  · right
    refine ⟨v, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxC
    · exact hgt
    · exact (hC x hxC).trans hcq
where
  mem_segment_iff_eq_or_mem_openSegment {a b x : Point} :
      x ∈ segment ℝ a b ↔ x = a ∨ x = b ∨ x ∈ openSegment ℝ a b := by
    constructor
    · rintro ⟨t₁, t₂, ht₁, ht₂, hsum, rfl⟩
      rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
      · right; left; have ht₂' : t₂ = 1 := by linarith
        rw [ht₂', zero_smul, one_smul, zero_add]
      · rcases eq_or_lt_of_le ht₂ with rfl | ht₂_pos
        · left; have ht₁' : t₁ = 1 := by linarith
          rw [ht₁', one_smul, zero_smul, add_zero]
        · right; right; exact ⟨t₁, t₂, ht₁_pos, ht₂_pos, hsum, rfl⟩
    · rintro (h | h | hx)
      · rw [h]; exact left_mem_segment ℝ a b
      · rw [h]; exact right_mem_segment ℝ a b
      · exact openSegment_subset_segment ℝ a b hx

/-- If `v` strictly separates `q'` from `insert q C`, then no segment `s(q, w)` (`w ∈ C`) can hit
`lineThrough q' r` (`r ∈ C`) at parameter `lam ≤ 0`. -/
theorem not_neg_param_of_sep {C : Finset Point} {q q' r w v : Point}
    (hsep : ∀ x ∈ insert q C, inner ℝ v x < inner ℝ v q')
    (hrC : r ∈ C) (hwC : w ∈ C) {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (heq : (1 - α) • q + α • w = (1 - lam) • q' + lam • r) :
    0 < lam := by
  by_contra hle; push Not at hle
  have hq_lt : inner ℝ v q < inner ℝ v q' := hsep q (Finset.mem_insert_self _ _)
  have hw_lt : inner ℝ v w < inner ℝ v q' := hsep w (Finset.mem_insert_of_mem hwC)
  have hr_lt : inner ℝ v r < inner ℝ v q' := hsep r (Finset.mem_insert_of_mem hrC)
  have hinner := congrArg (inner ℝ v) heq
  rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
    inner_smul_right, inner_smul_right] at hinner
  have hlhs : (1 - α) * inner ℝ v q + α * inner ℝ v w < inner ℝ v q' := by nlinarith
  have hrhs : inner ℝ v q' ≤ (1 - lam) * inner ℝ v q' + lam * inner ℝ v r := by nlinarith
  linarith

/-- If `q' ∉ convexHull ℝ C`, then no point `m ∈ convexHull ℝ C` lies on `(1 - lam) • q' + lam • r`
(`r ∈ C`) with `lam ≤ 0`. -/
theorem not_neg_param_of_convexHull {C : Finset Point} {q' r m : Point}
    (hq'_out : q' ∉ convexHull ℝ (C : Set Point)) (hrC : r ∈ C)
    (hm_hull : m ∈ convexHull ℝ (C : Set Point)) {lam : ℝ}
    (heq : m = (1 - lam) • q' + lam • r) :
    0 < lam := by
  by_contra hle; push Not at hle
  have hden : 0 < 1 - lam := by linarith
  have hq'_eq : q' = (1 / (1 - lam)) • m + ((-lam) / (1 - lam)) • r := by
    ext i
    have hi := congrArg (fun pt : Point ↦ pt i) heq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
    field_simp [hden.ne']; linarith
  have hq'_hull : q' ∈ convexHull ℝ (C : Set Point) := by
    rw [hq'_eq]
    exact convex_convexHull ℝ _ hm_hull (subset_convexHull ℝ _ (Finset.mem_coe.mpr hrC))
      (div_nonneg zero_le_one hden.le) (div_nonneg (by linarith) hden.le)
      (by field_simp [hden.ne']; ring)
  exact hq'_out hq'_hull

/-! ### `CTO` Preservation Under Crossings and Beyond-`r` Line Blockers -/

/-- If `p, r ∈ C`, `s(q, p)` crosses `s(q', r)`, and `s(q', r)` is `CTO`
(`Disjoint (openSegment ℝ q' r) (convexHull ℝ C)`), then `s(q, r)` is also `CTO`. -/
theorem isCTO_of_segCross_CTO {C : Finset Point} {q q' p r : Point}
    (hpC : p ∈ C) (hcr : SegCross s(q, p) s(q', r))
    (hCTO : Disjoint (openSegment ℝ q' r) (convexHull ℝ (C : Set Point))) :
    Disjoint (openSegment ℝ q r) (convexHull ℝ (C : Set Point)) := by
  rw [Set.disjoint_left]
  intro z hz_open hz_hull
  obtain ⟨a₁, a, ha₁0, ha0, hasum, hz_eq⟩ := hz_open
  have ha1 : a < 1 := by linarith
  have ha₁_eq : a₁ = 1 - a := by linarith
  subst ha₁_eq
  obtain ⟨t, u, ht0, ht1, hu0, hu1, hm_eq⟩ := ((segCross_mk ..).mp hcr).exists_inter_params
  set D : ℝ := 1 - a * t
  have hD_pos : 0 < D := by
    have : a * t < 1 * 1 := mul_lt_mul ha1 ht1.le ht0 zero_le_one
    dsimp only [D]; linarith
  set wz : ℝ := (1 - t) / D
  set wp : ℝ := ((1 - a) * t) / D
  set wq' : ℝ := ((1 - a) * (1 - u)) / D
  set wr : ℝ := ((1 - a) * u + a * (1 - t)) / D
  have hwz0 : 0 ≤ wz := div_nonneg (by linarith) hD_pos.le
  have hwp0 : 0 ≤ wp := div_nonneg (mul_nonneg (by linarith) ht0.le) hD_pos.le
  have hwq'0 : 0 < wq' := div_pos (mul_pos (by linarith) (by linarith)) hD_pos
  have hwr0 : 0 < wr :=
    div_pos (add_pos (mul_pos (by linarith) hu0) (mul_pos ha0 (by linarith))) hD_pos
  have hsum1 : wz + wp = 1 := by
    dsimp only [wz, wp]; field_simp [hD_pos.ne']; dsimp only [D]; ring
  have hsum2 : wq' + wr = 1 := by
    dsimp only [wq', wr]; field_simp [hD_pos.ne']; dsimp only [D]; ring
  have hpt_eq : wz • z + wp • p = wq' • q' + wr • r := by
    ext i
    have hzi := congrArg (fun pt : Point ↦ pt i) hz_eq
    have hmi := congrArg (fun pt : Point ↦ pt i) hm_eq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hzi hmi ⊢
    dsimp only [wz, wp, wq', wr]
    field_simp [hD_pos.ne']
    linear_combination -(1 - t) * hzi + (1 - a) * hmi
  have hmem_open : wz • z + wp • p ∈ openSegment ℝ q' r := by
    rw [hpt_eq]; exact ⟨wq', wr, hwq'0, hwr0, hsum2, rfl⟩
  have hmem_hull : wz • z + wp • p ∈ convexHull ℝ (C : Set Point) :=
    convex_convexHull ℝ _ hz_hull (subset_convexHull ℝ _ (Finset.mem_coe.mpr hpC)) hwz0 hwp0 hsum1
  exact Set.disjoint_left.mp hCTO hmem_open hmem_hull

/-- If `C` is in convex position, `s(q', r)` is `CTI`, and some `s(q, w)` (`w ∈ C`, `w ≠ r`) hits
`lineThrough q' r` beyond `r` (`1 < lam`), then `s(q, r)` is `CTO`. -/
theorem isCTO_of_lineCross_beyond {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C) {q q' r w : Point}
    (hrC : r ∈ C) (hwC : w ∈ C) (hwr : w ≠ r)
    (hCTI : (openSegment ℝ q' r ∩ convexHull ℝ (C : Set Point)).Nonempty)
    {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam1 : 1 < lam)
    (heq : (1 - α) • q + α • w = (1 - lam) • q' + lam • r) :
    Disjoint (openSegment ℝ q r) (convexHull ℝ (C : Set Point)) := by
  rw [Set.disjoint_left]
  intro y₁ hy₁_open hy₁_hull
  obtain ⟨t₁, t, ht₁0, ht0, htsum, hy₁_eq⟩ := hy₁_open
  have ht1 : t < 1 := by linarith
  have ht₁_eq : t₁ = 1 - t := by linarith
  subst ht₁_eq
  obtain ⟨y₀, ⟨s₁, s, hs₁0, hs0, hssum, hy₀_eq⟩, hy₀_hull⟩ := hCTI
  have hs1 : s < 1 := by linarith
  have hs₁_eq : s₁ = 1 - s := by linarith
  subst hs₁_eq
  set A : ℝ := (1 - α) * (1 - s)
  set B : ℝ := (1 - t) * (lam - 1)
  set E : ℝ := (1 - t) * α * (1 - s)
  have hA : 0 < A := mul_pos (by linarith) (by linarith)
  have hB : 0 < B := mul_pos (by linarith) (by linarith)
  have hE : 0 < E := mul_pos (mul_pos (by linarith) hα0) (by linarith)
  have hAB : 0 < A + B := add_pos hA hB
  set D : ℝ := A + B + E
  have hD : 0 < D := add_pos hAB hE
  set z_hull : Point := (A / (A + B)) • y₁ + (B / (A + B)) • y₀
  have hz_hull : z_hull ∈ convexHull ℝ (C : Set Point) :=
    convex_convexHull ℝ _ hy₁_hull hy₀_hull (div_nonneg hA.le hAB.le) (div_nonneg hB.le hAB.le)
      (by field_simp [hAB.ne'])
  have hr_eq : ((A + B) / D) • z_hull + (E / D) • w = r := by
    ext i
    have h1 := congrArg (fun pt : Point ↦ pt i) hy₁_eq
    have h0 := congrArg (fun pt : Point ↦ pt i) hy₀_eq
    have he := congrArg (fun pt : Point ↦ pt i) heq
    simp only [z_hull, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 h0 he ⊢
    have hABne : A + B ≠ 0 := hAB.ne'
    have hDne : D ≠ 0 := hD.ne'
    field_simp [hABne, hDne]
    dsimp only [D, A, B, E]
    linear_combination
      -(1 - α) * (1 - s) * h1 - (1 - t) * (lam - 1) * h0 + (1 - t) * (1 - s) * he
  have hz_ne_r : z_hull ≠ r := by
    intro hzr
    rw [hzr] at hr_eq
    have hsub : (E / D) • (w - r) = 0 := by
      ext i
      have hi := congrArg (fun pt : Point ↦ pt i) hr_eq
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
        smul_eq_mul] at hi ⊢
      have hDne : D ≠ 0 := hD.ne'
      field_simp [hDne] at hi ⊢
      dsimp only [D] at hi ⊢
      linarith
    rcases smul_eq_zero.mp hsub with h0 | h0
    · exact absurd h0 (div_pos hE hD).ne'
    · exact hwr (sub_eq_zero.mp h0)
  have hr_open : r ∈ openSegment ℝ z_hull w :=
    ⟨(A + B) / D, E / D, div_pos hAB hD, div_pos hE hD,
      by rw [← add_div]; exact div_self hD.ne', hr_eq⟩
  have hw_hull : w ∈ convexHull ℝ ((C : Set Point) \ {r}) :=
    subset_convexHull ℝ _ ⟨Finset.mem_coe.mpr hwC, hwr⟩
  exact notMem_openSegment_convexHull_of_isInConvexPosition hconv hrC hz_hull hz_ne_r hw_hull
    hr_open

/-! ### Closest `q'`-Crossing Flip Protection -/

/-- If `s(q, p)` crosses `s(q', r₁)` at `t₁ ∈ (0, 1)` along `q → p`, and no `q'`-segment `s(q', w)`
crosses `s(q, p)` at a strictly smaller parameter `t < t₁`, then `s(q, r₁)` does not cross
`s(q', w)`. -/
theorem not_segCross_closest_flip {q q' p r₁ w : Point}
    {t₁ u₁ : ℝ} (ht₁0 : 0 < t₁) (ht₁1 : t₁ < 1) (hu₁0 : 0 < u₁) (hu₁1 : u₁ < 1)
    (hx₁_eq : (1 - t₁) • q + t₁ • p = (1 - u₁) • q' + u₁ • r₁)
    (hmin : ∀ t u : ℝ, 0 < t → t < 1 → 0 < u → u < 1 →
      (1 - t) • q + t • p = (1 - u) • q' + u • w → t₁ ≤ t) :
    ¬ SegCross s(q, r₁) s(q', w) := by
  intro hcr
  obtain ⟨a, b, ha0, ha1, hb0, hb1, hy_eq⟩ := ((segCross_mk ..).mp hcr).exists_inter_params
  set D : ℝ := (1 - a) + a / u₁
  have hD_pos : 0 < D := add_pos (by linarith) (div_pos ha0 hu₁0)
  have hD_eq : (1 - b + a * (1 - u₁) / u₁) + b = D := by
    dsimp only [D]; field_simp [hu₁0.ne']; ring
  set lam : ℝ := (a / u₁) / D
  have hlam0 : 0 < lam := div_pos (div_pos ha0 hu₁0) hD_pos
  have hlam1 : lam < 1 := by
    dsimp only [lam, D]; rw [div_lt_one hD_pos]; linarith
  set t' : ℝ := lam * t₁
  set u' : ℝ := b / D
  have ht'0 : 0 < t' := mul_pos hlam0 ht₁0
  have ht'1 : t' < t₁ := mul_lt_of_lt_one_left ht₁0 hlam1
  have hu'0 : 0 < u' := div_pos hb0 hD_pos
  have hu'1 : u' < 1 := by
    dsimp only [u']; rw [div_lt_one hD_pos, ← hD_eq]
    have : 0 < a * (1 - u₁) / u₁ := div_pos (mul_pos ha0 (by linarith)) hu₁0
    linarith
  have hm_eq : (1 - t') • q + t' • p = (1 - u') • q' + u' • w := by
    ext i
    have hx := congrArg (fun pt : Point ↦ pt i) hx₁_eq
    have hy := congrArg (fun pt : Point ↦ pt i) hy_eq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    dsimp only [t', u', lam, D]
    have hDne : D ≠ 0 := hD_pos.ne'
    have hu₁ne : u₁ ≠ 0 := hu₁0.ne'
    have hD_raw : (1 - a) * u₁ + a ≠ 0 := by nlinarith
    field_simp [hu₁ne, hD_raw]
    linear_combination a * hx + u₁ * hy
  have hle := hmin t' u' ht'0 (ht'1.trans ht₁1) hu'0 hu'1 hm_eq
  linarith

/-! ### Quadrant Barrier for `Q_active(lineThrough q p₀, lineThrough q' r_far)` -/

/-- If `q'` is strictly separated from `insert q C`, `s(q, p₀)` crosses `s(q', r_far)`, and
`s(q, w)` (`w ∈ C`) does not cross `s(q', r_far)`, then no point of `openSegment ℝ q w` lies in
the active quadrant `Q_active` (strictly on the `q'`-side of `lineThrough q p₀` and strictly on
the `p₀`-side of `lineThrough q' r_far`). -/
theorem disjoint_Qactive_of_q_seg {C : Finset Point} {P : Finset Point}
    {q q' p₀ r_far w v : Point}
    (hP : P = insert q (insert q' C))
    (hgen : EuclideanSpace.InAffineGeneralPosition (P : Set Point))
    (hsep : ∀ x ∈ insert q C, inner ℝ v x < inner ℝ v q')
    (hq_out : q ∉ convexHull ℝ (C : Set Point))
    (hq'_out : q' ∉ convexHull ℝ (C : Set Point))
    (hrC : r_far ∈ C) (hwC : w ∈ C)
    (hcr_far : SegCross s(q, p₀) s(q', r_far))
    (hno_qw : ¬ SegCross s(q, w) s(q', r_far))
    {sgn₁ sgn₂ : ℝ} (hsgn₁_q' : 0 < sgn₁ * orient q p₀ q')
    (hsgn₂_p₀ : 0 < sgn₂ * orient q' r_far p₀)
    {y : Point} (hy_open : y ∈ openSegment ℝ q w) :
    ¬ (0 < sgn₁ * orient q p₀ y ∧ 0 < sgn₂ * orient q' r_far y) := by
  rintro ⟨hy1, hy2⟩
  obtain ⟨a₁, a, ha₁0, ha0, hasum, hy_eq⟩ := hy_open
  have ha1 : a < 1 := by linarith
  have ha₁_eq : a₁ = 1 - a := by linarith
  subst ha₁_eq
  have hcr_pc : ProperCross q p₀ q' r_far := (segCross_mk ..).mp hcr_far
  have hsgn₂_q : sgn₂ * orient q' r_far q < 0 := by
    have hmul : (sgn₂ * orient q' r_far q) * (sgn₂ * orient q' r_far p₀) < 0 := by
      have hs₂ne : sgn₂ ≠ 0 := fun h ↦ by rw [h, zero_mul] at hsgn₂_p₀; exact lt_irrefl 0 hsgn₂_p₀
      have hsq : 0 < sgn₂ * sgn₂ := mul_self_pos.mpr hs₂ne
      calc (sgn₂ * orient q' r_far q) * (sgn₂ * orient q' r_far p₀)
          = (sgn₂ * sgn₂) * (orient q' r_far q * orient q' r_far p₀) := by ring
        _ < 0 := mul_neg_of_pos_of_neg hsq hcr_pc.right_lt
    nlinarith
  have hsgn₁_r : sgn₁ * orient q p₀ r_far < 0 := by
    have hmul : (sgn₁ * orient q p₀ q') * (sgn₁ * orient q p₀ r_far) < 0 := by
      have hs₁ne : sgn₁ ≠ 0 := fun h ↦ by rw [h, zero_mul] at hsgn₁_q'; exact lt_irrefl 0 hsgn₁_q'
      have hsq : 0 < sgn₁ * sgn₁ := mul_self_pos.mpr hs₁ne
      calc (sgn₁ * orient q p₀ q') * (sgn₁ * orient q p₀ r_far)
          = (sgn₁ * sgn₁) * (orient q p₀ q' * orient q p₀ r_far) := by ring
        _ < 0 := mul_neg_of_pos_of_neg hsq hcr_pc.left_lt
    nlinarith
  -- Since `q` is on the `< 0` side and `y` is on the `> 0` side of `lineThrough q' r_far`,
  -- `openSegment ℝ q y ⊆ openSegment ℝ q w` hits `lineThrough q' r_far` at `z`!
  set den : ℝ := sgn₂ * orient q' r_far y - sgn₂ * orient q' r_far q
  have hden : 0 < den := by dsimp only [den]; linarith
  set β : ℝ := (-(sgn₂ * orient q' r_far q)) / den
  have hβ0 : 0 < β := div_pos (by linarith) hden
  have hβ1 : β < 1 := by dsimp only [β, den]; rw [div_lt_one hden]; linarith
  set z : Point := (1 - β) • q + β • y
  have hz_qw : z = (1 - β * a) • q + (β * a) • w := by
    dsimp only [z]; rw [← hy_eq]; ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hβa0 : 0 < β * a := mul_pos hβ0 ha0
  have hβa1 : β * a < 1 := by nlinarith
  have hz_or2 : orient q' r_far z = 0 := by
    have hs₂ne : sgn₂ ≠ 0 := fun h ↦ by rw [h, zero_mul] at hsgn₂_p₀; exact lt_irrefl 0 hsgn₂_p₀
    have h0 : sgn₂ * orient q' r_far z = 0 := by
      dsimp only [z]; rw [orient_affine_comb]
      have h1 : sgn₂ * ((1 - β) * orient q' r_far q + β * orient q' r_far y) =
          (1 - β) * (sgn₂ * orient q' r_far q) + β * (sgn₂ * orient q' r_far y) := by ring
      rw [h1]; dsimp only [β]; field_simp [hden.ne']; dsimp only [den]; ring
    exact (mul_eq_zero.mp h0).resolve_left hs₂ne
  have hq'_ne_r : q' ≠ r_far := fun h ↦ by
    subst h; exact hq'_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr hrC))
  obtain ⟨lam, hlam_eq⟩ := exists_affine_param_of_orient_eq_zero hq'_ne_r hz_or2
  have hlam0 : 0 < lam :=
    not_neg_param_of_sep hsep hrC hwC hβa0 hβa1 (hz_qw.symm.trans hlam_eq)
  have hz_or1_pos : 0 < sgn₁ * orient q p₀ z := by
    dsimp only [z]; rw [orient_affine_comb, orient_self_left]; nlinarith
  have hlam1 : lam < 1 := by
    have hz_or1_eq : sgn₁ * orient q p₀ z =
        (1 - lam) * (sgn₁ * orient q p₀ q') + lam * (sgn₁ * orient q p₀ r_far) := by
      rw [hlam_eq, orient_affine_comb]; ring
    nlinarith
  -- Thus `s(q, w)` crosses `s(q', r_far)` at `z`, contradicting `hno_qw`!
  have hq_ne_w : q ≠ w := fun h ↦ by
    subst h; exact hq_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr hwC))
  have hne_seg : s(q, w) ≠ s(q', r_far) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨hqq', _⟩ | ⟨hqr, _⟩
    · exact (hsep q (Finset.mem_insert_self _ _)).ne (congrArg (inner ℝ v) hqq')
    · exact hq_out (hqr ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hrC))
  have hqP : q ∈ (P : Set Point) := Finset.mem_coe.mpr (by rw [hP]; simp)
  have hq'P : q' ∈ (P : Set Point) := Finset.mem_coe.mpr (by rw [hP]; simp)
  have hwP : w ∈ (P : Set Point) := Finset.mem_coe.mpr (by
    rw [hP]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwC))
  have hrP : r_far ∈ (P : Set Point) := Finset.mem_coe.mpr (by
    rw [hP]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hrC))
  exact hno_qw (segCross_of_inter_params_gen hgen hqP hwP hq'P hrP hq_ne_w hq'_ne_r hne_seg
    hβa0 hβa1 hlam0 hlam1 (hz_qw.symm.trans hlam_eq))

/-- Quadrant Barrier for inactive `CC`-segments: if `s(q, p₀)` is `CTI`, crosses `s(q', r_far)`
at `t_far ∈ (0, 1)`, and `s(u, v)` (`u, v ∈ C`, `u ≠ v`) crosses neither `s(q', r_far)` nor
`s(q, p₀)` at any `t > t_far`, AND not both `u, v` belong to
`C_act = {x ∈ C | 0 ≤ sgn₁ * orient q p₀ x ∧ 0 < sgn₂ * orient q' r_far x}`, then
`openSegment ℝ u v` is completely disjoint from `Q_active`. -/
theorem disjoint_Qactive_of_cc_not_mem_Cact {C : Finset Point} {P : Finset Point}
    {q q' p₀ r_far u v : Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C)
    (hP : P = insert q (insert q' C))
    (hgen : EuclideanSpace.InAffineGeneralPosition (P : Set Point))
    (hq_out : q ∉ convexHull ℝ (C : Set Point))
    (hq'_out : q' ∉ convexHull ℝ (C : Set Point))
    (hp₀C : p₀ ∈ C) (hrC : r_far ∈ C) (huC : u ∈ C) (hvC : v ∈ C) (huv : u ≠ v)
    (hCTI_p₀ : (openSegment ℝ q p₀ ∩ convexHull ℝ (C : Set Point)).Nonempty)
    {t_far u_far : ℝ} (htf0 : 0 < t_far) (htf1 : t_far < 1)
    (huf0 : 0 < u_far) (huf1 : u_far < 1)
    (hxfar_eq : (1 - t_far) • q + t_far • p₀ = (1 - u_far) • q' + u_far • r_far)
    (hcr_far : SegCross s(q, p₀) s(q', r_far))
    (hno_r : ¬ SegCross s(u, v) s(q', r_far))
    (hno_after : ∀ t δ : ℝ, 0 < t → t < 1 → 0 < δ → δ < 1 →
      (1 - t) • q + t • p₀ = (1 - δ) • u + δ • v → t ≤ t_far)
    {sgn₁ sgn₂ : ℝ} (hsgn₁_q' : 0 < sgn₁ * orient q p₀ q')
    (hsgn₂_p₀ : 0 < sgn₂ * orient q' r_far p₀)
    (hnot_both : ¬ ((0 ≤ sgn₁ * orient q p₀ u ∧ 0 < sgn₂ * orient q' r_far u) ∧
                    (0 ≤ sgn₁ * orient q p₀ v ∧ 0 < sgn₂ * orient q' r_far v)))
    {y : Point} (hy_open : y ∈ openSegment ℝ u v) :
    ¬ (0 < sgn₁ * orient q p₀ y ∧ 0 < sgn₂ * orient q' r_far y) := by
  rintro ⟨hy1, hy2⟩
  have hcr_pc : ProperCross q p₀ q' r_far := (segCross_mk ..).mp hcr_far
  have hs₁ne : sgn₁ ≠ 0 := fun h ↦ by rw [h, zero_mul] at hsgn₁_q'; exact lt_irrefl 0 hsgn₁_q'
  have hs₂ne : sgn₂ ≠ 0 := fun h ↦ by rw [h, zero_mul] at hsgn₂_p₀; exact lt_irrefl 0 hsgn₂_p₀
  have hsgn₁_r : sgn₁ * orient q p₀ r_far < 0 := by
    have hsq : 0 < sgn₁ * sgn₁ := mul_self_pos.mpr hs₁ne
    have hmul : (sgn₁ * orient q p₀ q') * (sgn₁ * orient q p₀ r_far) < 0 := by
      calc (sgn₁ * orient q p₀ q') * (sgn₁ * orient q p₀ r_far)
          = (sgn₁ * sgn₁) * (orient q p₀ q' * orient q p₀ r_far) := by ring
        _ < 0 := mul_neg_of_pos_of_neg hsq hcr_pc.left_lt
    nlinarith
  have hsgn₂_q : sgn₂ * orient q' r_far q < 0 := by
    have hsq : 0 < sgn₂ * sgn₂ := mul_self_pos.mpr hs₂ne
    have hmul : (sgn₂ * orient q' r_far q) * (sgn₂ * orient q' r_far p₀) < 0 := by
      calc (sgn₂ * orient q' r_far q) * (sgn₂ * orient q' r_far p₀)
          = (sgn₂ * sgn₂) * (orient q' r_far q * orient q' r_far p₀) := by ring
        _ < 0 := mul_neg_of_pos_of_neg hsq hcr_pc.right_lt
    nlinarith
  have hq_ne_p₀ : q ≠ p₀ := fun h ↦ by
    subst h; exact hq_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr hp₀C))
  have hq'_ne_r : q' ≠ r_far := fun h ↦ by
    subst h; exact hq'_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr hrC))
  have hq'P : q' ∈ (P : Set Point) := Finset.mem_coe.mpr (by rw [hP]; simp)
  have hrP : r_far ∈ (P : Set Point) := Finset.mem_coe.mpr (by
    rw [hP]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hrC))
  have huP : u ∈ (P : Set Point) := Finset.mem_coe.mpr (by
    rw [hP]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huC))
  have hvP : v ∈ (P : Set Point) := Finset.mem_coe.mpr (by
    rw [hP]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvC))
  have hne_uv_q'r : s(u, v) ≠ s(q', r_far) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact hq'_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr huC))
    · exact hq'_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr hvC))
  -- Helper 1: any point `z ∈ openSegment ℝ u v` on `lineThrough q' r_far` with
  -- `0 < sgn₁ * orient q p₀ z` contradicts `hno_r`!
  have hcontra_L₂ : ∀ z ∈ openSegment ℝ u v, orient q' r_far z = 0 →
      0 < sgn₁ * orient q p₀ z → False := by
    intro z hz_open hz_or2 hz_or1
    obtain ⟨δ₁, δ, hδ₁0, hδ0, hδsum, hz_eq⟩ := hz_open
    have hδ1 : δ < 1 := by linarith
    have hδ₁_eq : δ₁ = 1 - δ := by linarith
    subst hδ₁_eq
    have hz_hull : z ∈ convexHull ℝ (C : Set Point) := by
      rw [← hz_eq]
      exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (Finset.mem_coe.mpr huC))
        (subset_convexHull ℝ _ (Finset.mem_coe.mpr hvC)) (by linarith) hδ0.le (by ring)
    obtain ⟨lam, hlam_eq⟩ := exists_affine_param_of_orient_eq_zero hq'_ne_r hz_or2
    have hlam0 : 0 < lam := not_neg_param_of_convexHull hq'_out hrC hz_hull hlam_eq
    have hlam1 : lam < 1 := by
      have h1 : sgn₁ * orient q p₀ z =
          (1 - lam) * (sgn₁ * orient q p₀ q') + lam * (sgn₁ * orient q p₀ r_far) := by
        rw [hlam_eq, orient_affine_comb]; ring
      nlinarith
    exact hno_r (segCross_of_inter_params_gen hgen huP hvP hq'P hrP huv hq'_ne_r hne_uv_q'r
      hδ0 hδ1 hlam0 hlam1 (hz_eq.trans hlam_eq))
  -- Helper 2: any point `m ∈ openSegment ℝ u v` on `lineThrough q p₀` satisfies `0 < t ≤ t_far`!
  have hL₁_le_tfar : ∀ m ∈ openSegment ℝ u v, orient q p₀ m = 0 →
      ∃ t : ℝ, 0 < t ∧ t ≤ t_far ∧ m = (1 - t) • q + t • p₀ := by
    intro m hm_open hm_or1
    obtain ⟨δ₁, δ, hδ₁0, hδ0, hδsum, hm_eq⟩ := hm_open
    have hδ1 : δ < 1 := by linarith
    have hδ₁_eq : δ₁ = 1 - δ := by linarith
    subst hδ₁_eq
    have hm_hull : m ∈ convexHull ℝ (C : Set Point) := by
      rw [← hm_eq]
      exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (Finset.mem_coe.mpr huC))
        (subset_convexHull ℝ _ (Finset.mem_coe.mpr hvC)) (by linarith) hδ0.le (by ring)
    obtain ⟨t, ht_eq⟩ := exists_affine_param_of_orient_eq_zero hq_ne_p₀ hm_or1
    have ht0 : 0 < t := not_neg_param_of_convexHull hq_out hp₀C hm_hull ht_eq
    have ht1 : t < 1 := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hgt
      · simp only [sub_self, zero_smul, one_smul, zero_add] at ht_eq
        have hup₀ : u ≠ p₀ := fun h ↦ by
          subst h; rw [← hm_eq] at ht_eq
          have : δ • (v - u) = 0 := by
            ext i; have hi := congrArg (fun pt : Point ↦ pt i) ht_eq
            simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
              smul_eq_mul] at hi ⊢; linarith
          rcases smul_eq_zero.mp this with h0 | h0
          · linarith
          · exact huv (sub_eq_zero.mp h0).symm
        have hvp₀ : v ≠ p₀ := fun h ↦ by
          subst h; rw [← hm_eq] at ht_eq
          have : (1 - δ) • (u - v) = 0 := by
            ext i; have hi := congrArg (fun pt : Point ↦ pt i) ht_eq
            simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
              smul_eq_mul] at hi ⊢; linarith
          rcases smul_eq_zero.mp this with h0 | h0
          · linarith
          · exact huv (sub_eq_zero.mp h0)
        have hp₀_in : p₀ ∈ convexHull ℝ ((C : Set Point) \ {p₀}) := by
          have hm_in : (1 - δ) • u + δ • v ∈ convexHull ℝ ((C : Set Point) \ {p₀}) :=
            convex_convexHull ℝ ((C : Set Point) \ {p₀})
              (subset_convexHull ℝ ((C : Set Point) \ {p₀}) ⟨Finset.mem_coe.mpr huC, hup₀⟩)
              (subset_convexHull ℝ ((C : Set Point) \ {p₀}) ⟨Finset.mem_coe.mpr hvC, hvp₀⟩)
              (by linarith) hδ0.le (by ring)
          rwa [hm_eq, ht_eq] at hm_in
        exact (EuclideanGeometry.isInConvexPosition_iff.mp hconv p₀ hp₀C) hp₀_in
      · obtain ⟨z₀, ⟨α₁, α₂, hα₁0, hα₂0, hαsum, hz₀_eq⟩, hz₀_hull⟩ := hCTI_p₀
        have hα₂_lt1 : α₂ < 1 := by linarith
        have hz₀_ne : z₀ ≠ p₀ := by
          intro h; rw [← hz₀_eq] at h
          have : α₁ • (q - p₀) = 0 := by
            ext i; have hi := congrArg (fun pt : Point ↦ pt i) h
            simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
              smul_eq_mul] at hi ⊢
            linear_combination hi - p₀ i * hαsum
          rcases smul_eq_zero.mp this with h0 | h0
          · linarith
          · exact hq_ne_p₀ (sub_eq_zero.mp h0)
        have hden : 0 < t - α₂ := by linarith
        have hp₀_open : p₀ ∈ openSegment ℝ z₀ m := by
          refine ⟨(t - 1) / (t - α₂), (1 - α₂) / (t - α₂),
            div_pos (by linarith) hden, div_pos (by linarith) hden,
            by field_simp [hden.ne']; ring, ?_⟩
          rw [← hz₀_eq, ht_eq]; ext i
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [hden.ne']; linear_combination ((t - 1) * q i) * hαsum
        have hup₀ : u ≠ p₀ := fun h ↦ by
          have hm_p₀ : orient q p₀ m = 0 := hm_or1
          rw [← hm_eq, h, orient_affine_comb, orient_self_right, mul_zero, zero_add] at hm_p₀
          have hor_v : orient q p₀ v = 0 := (mul_eq_zero.mp hm_p₀).resolve_left hδ0.ne'
          have h1 : orient q p₀ y = 0 := by
            obtain ⟨b₁, b₂, _, _, hsum_b, hy_eq⟩ := hy_open
            rw [← hy_eq, h, orient_comb₂ _ _ _ _ hsum_b, orient_self_right, hor_v]; ring
          rw [h1, mul_zero] at hy1; exact lt_irrefl 0 hy1
        have hvp₀ : v ≠ p₀ := fun h ↦ by
          have hm_p₀ : orient q p₀ m = 0 := hm_or1
          rw [← hm_eq, h, orient_affine_comb, orient_self_right, mul_zero, add_zero] at hm_p₀
          have hor_u : orient q p₀ u = 0 := (mul_eq_zero.mp hm_p₀).resolve_left (by linarith)
          have h1 : orient q p₀ y = 0 := by
            obtain ⟨b₁, b₂, _, _, hsum_b, hy_eq⟩ := hy_open
            rw [← hy_eq, h, orient_comb₂ _ _ _ _ hsum_b, hor_u, orient_self_right]; ring
          rw [h1, mul_zero] at hy1; exact lt_irrefl 0 hy1
        have hm_hull' : m ∈ convexHull ℝ ((C : Set Point) \ {p₀}) := by
          rw [← hm_eq]
          exact convex_convexHull ℝ ((C : Set Point) \ {p₀})
            (subset_convexHull ℝ ((C : Set Point) \ {p₀}) ⟨Finset.mem_coe.mpr huC, hup₀⟩)
            (subset_convexHull ℝ ((C : Set Point) \ {p₀}) ⟨Finset.mem_coe.mpr hvC, hvp₀⟩)
            (by linarith) hδ0.le (by ring)
        exact notMem_openSegment_convexHull_of_isInConvexPosition hconv hp₀C hz₀_hull hz₀_ne
          hm_hull' hp₀_open
    exact ⟨t, ht0, hno_after t δ ht0 ht1 hδ0 hδ1 (ht_eq.symm.trans hm_eq.symm), ht_eq⟩
  -- Now rule out BOTH ways an endpoint `a ∈ {u, v}` can fail `C_act`!
  -- Helper 3: if `a ∈ {u, v}` fails `C_act`, then `openSegment ℝ y a ⊆ openSegment ℝ u v`!
  have hkill_endpoint : ∀ a : Point, a ∈ ({u, v} : Set Point) →
      ¬ (0 ≤ sgn₁ * orient q p₀ a ∧ 0 < sgn₂ * orient q' r_far a) →
      (∀ w ∈ openSegment ℝ y a, w ∈ openSegment ℝ u v) → False := by
    intro a _ hnot_act hsub_open
    by_cases ha1 : sgn₁ * orient q p₀ a < 0
    · -- `a` is strictly on the `< 0` side of `L₁`, while `y` is strictly on the `> 0` side!
      set den : ℝ := sgn₁ * orient q p₀ y - sgn₁ * orient q p₀ a
      have hden : 0 < den := by dsimp only [den]; linarith
      set γ : ℝ := (sgn₁ * orient q p₀ y) / den
      have hγ0 : 0 < γ := div_pos hy1 hden
      have hγ1 : γ < 1 := by dsimp only [γ, den]; rw [div_lt_one hden]; linarith
      set m : Point := (1 - γ) • y + γ • a
      have hm_open : m ∈ openSegment ℝ u v :=
        hsub_open m ⟨1 - γ, γ, by linarith, hγ0, by ring, rfl⟩
      have hm_or1 : orient q p₀ m = 0 := by
        have h0 : sgn₁ * orient q p₀ m = 0 := by
          dsimp only [m]; rw [orient_affine_comb]
          have h1 : sgn₁ * ((1 - γ) * orient q p₀ y + γ * orient q p₀ a) =
              (1 - γ) * (sgn₁ * orient q p₀ y) + γ * (sgn₁ * orient q p₀ a) := by ring
          rw [h1]; dsimp only [γ]; field_simp [hden.ne']; dsimp only [den]; ring
        exact (mul_eq_zero.mp h0).resolve_left hs₁ne
      obtain ⟨t, ht0, ht_le, hm_eq⟩ := hL₁_le_tfar m hm_open hm_or1
      -- Since `t ≤ t_far`, `sgn₂ * orient q' r_far m ≤ 0`!
      have hxfar_or2 : orient q' r_far ((1 - t_far) • q + t_far • p₀) = 0 := by
        rw [hxfar_eq, orient_affine_comb, orient_self_left, orient_self_right]; ring
      have hm_or2_le : sgn₂ * orient q' r_far m ≤ 0 := by
        have h0 : (1 - t_far) * (sgn₂ * orient q' r_far q) +
            t_far * (sgn₂ * orient q' r_far p₀) = 0 := by
          have := congrArg (sgn₂ * ·) hxfar_or2
          rw [orient_affine_comb] at this; linarith
        have h1 : sgn₂ * orient q' r_far m =
            (1 - t) * (sgn₂ * orient q' r_far q) + t * (sgn₂ * orient q' r_far p₀) := by
          rw [hm_eq, orient_affine_comb]; ring
        nlinarith
      rcases eq_or_lt_of_le hm_or2_le with hm_eq0 | hm_lt0
      · -- `m = x_far`, so `t = t_far` and `s(u, v)` crosses `s(q', r_far)` at `x_far`!
        have hm_or2 : orient q' r_far m = 0 := (mul_eq_zero.mp hm_eq0).resolve_left hs₂ne
        obtain ⟨δ₁, δ, hδ₁0, hδ0, hδsum, hm_uv⟩ := hm_open
        have hδ1 : δ < 1 := by linarith
        have hδ₁_eq : δ₁ = 1 - δ := by linarith
        subst hδ₁_eq
        have ht_eq_tf : t = t_far := by
          have h0 : (1 - t_far) * (sgn₂ * orient q' r_far q) +
              t_far * (sgn₂ * orient q' r_far p₀) = 0 := by
            have := congrArg (sgn₂ * ·) hxfar_or2
            rw [orient_affine_comb] at this; linarith
          have h1 : (1 - t) * (sgn₂ * orient q' r_far q) +
              t * (sgn₂ * orient q' r_far p₀) = 0 := by
            rw [hm_eq, orient_affine_comb] at hm_eq0; linarith
          nlinarith
        rw [ht_eq_tf, hxfar_eq] at hm_eq
        exact hno_r (segCross_of_inter_params_gen hgen huP hvP hq'P hrP huv hq'_ne_r hne_uv_q'r
          hδ0 hδ1 huf0 huf1 (hm_uv.trans hm_eq))
      · -- `sgn₂ * orient q' r_far m < 0` and `0 < sgn₂ * orient q' r_far y`, so
        -- `openSegment ℝ y m ⊆ openSegment ℝ y a ⊆ openSegment ℝ u v` crosses `L₂` strictly on
        -- the `> 0` side of `L₁`!
        set den2 : ℝ := sgn₂ * orient q' r_far y - sgn₂ * orient q' r_far m
        have hden2 : 0 < den2 := by dsimp only [den2]; linarith
        set θ : ℝ := (sgn₂ * orient q' r_far y) / den2
        have hθ0 : 0 < θ := div_pos hy2 hden2
        have hθ1 : θ < 1 := by dsimp only [θ, den2]; rw [div_lt_one hden2]; linarith
        set z : Point := (1 - θ) • y + θ • m
        have hz_open : z ∈ openSegment ℝ u v := by
          refine hsub_open z ⟨1 - θ * γ, θ * γ, by nlinarith, mul_pos hθ0 hγ0, by ring, ?_⟩
          dsimp only [z, m]; ext i
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have hz_or2 : orient q' r_far z = 0 := by
          have h0 : sgn₂ * orient q' r_far z = 0 := by
            dsimp only [z]; rw [orient_affine_comb]
            have h1 : sgn₂ * ((1 - θ) * orient q' r_far y + θ * orient q' r_far m) =
                (1 - θ) * (sgn₂ * orient q' r_far y) + θ * (sgn₂ * orient q' r_far m) := by ring
            rw [h1]; dsimp only [θ]; field_simp [hden2.ne']; dsimp only [den2]; ring
          exact (mul_eq_zero.mp h0).resolve_left hs₂ne
        have hz_or1 : 0 < sgn₁ * orient q p₀ z := by
          dsimp only [z]; rw [orient_affine_comb, hm_or1, mul_zero, add_zero]
          have : sgn₁ * ((1 - θ) * orient q p₀ y) = (1 - θ) * (sgn₁ * orient q p₀ y) := by ring
          rw [this]; exact mul_pos (by linarith) hy1
        exact hcontra_L₂ z hz_open hz_or2 hz_or1
    · -- `0 ≤ sgn₁ * orient q p₀ a`, so `sgn₂ * orient q' r_far a ≤ 0`!
      push Not at ha1
      have ha2 : sgn₂ * orient q' r_far a ≤ 0 := by
        by_contra hpos; push Not at hpos; exact hnot_act ⟨ha1, hpos⟩
      -- Note `a ≠ r_far` because `sgn₁ * orient q p₀ r_far < 0 ≤ sgn₁ * orient q p₀ a`!
      have ha_ne_r : a ≠ r_far := fun h ↦ by rw [h] at ha1; linarith
      have ha2_lt : sgn₂ * orient q' r_far a < 0 := by
        refine lt_of_le_of_ne ha2 (fun h0 ↦ ?_)
        have hor0 : orient q' r_far a = 0 := (mul_eq_zero.mp h0).resolve_left hs₂ne
        have haC : a ∈ C := by
          rcases ‹a ∈ ({u, v} : Set Point)› with rfl | rfl <;> assumption
        have hq'_ne_a : q' ≠ a := fun h ↦ by
          subst h; exact hq'_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr haC))
        have haP : a ∈ (P : Set Point) := Finset.mem_coe.mpr (by
          rw [hP]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem haC))
        exact orient_ne_zero_of_inAffineGeneralPosition hgen hq'P hrP haP hq'_ne_r hq'_ne_a
          ha_ne_r.symm hor0
      -- `y` has `> 0` and `a` has `< 0` on `L₂`, so `openSegment ℝ y a` crosses `L₂` strictly on
      -- the `> 0` side of `L₁`!
      set den2 : ℝ := sgn₂ * orient q' r_far y - sgn₂ * orient q' r_far a
      have hden2 : 0 < den2 := by dsimp only [den2]; linarith
      set θ : ℝ := (sgn₂ * orient q' r_far y) / den2
      have hθ0 : 0 < θ := div_pos hy2 hden2
      have hθ1 : θ < 1 := by dsimp only [θ, den2]; rw [div_lt_one hden2]; linarith
      set z : Point := (1 - θ) • y + θ • a
      have hz_open : z ∈ openSegment ℝ u v :=
        hsub_open z ⟨1 - θ, θ, by linarith, hθ0, by ring, rfl⟩
      have hz_or2 : orient q' r_far z = 0 := by
        have h0 : sgn₂ * orient q' r_far z = 0 := by
          dsimp only [z]; rw [orient_affine_comb]
          have h1 : sgn₂ * ((1 - θ) * orient q' r_far y + θ * orient q' r_far a) =
              (1 - θ) * (sgn₂ * orient q' r_far y) + θ * (sgn₂ * orient q' r_far a) := by ring
          rw [h1]; dsimp only [θ]; field_simp [hden2.ne']; dsimp only [den2]; ring
        exact (mul_eq_zero.mp h0).resolve_left hs₂ne
      have hz_or1 : 0 < sgn₁ * orient q p₀ z := by
        dsimp only [z]; rw [orient_affine_comb]
        have : sgn₁ * ((1 - θ) * orient q p₀ y + θ * orient q p₀ a) =
            (1 - θ) * (sgn₁ * orient q p₀ y) + θ * (sgn₁ * orient q p₀ a) := by ring
        rw [this]; nlinarith
      exact hcontra_L₂ z hz_open hz_or2 hz_or1
  obtain ⟨b₁, b, hb₁0, hb0, hbsum, hy_uv⟩ := hy_open
  have hb1 : b < 1 := by linarith
  have hb₁_eq : b₁ = 1 - b := by linarith
  subst hb₁_eq
  by_cases hu_act : 0 ≤ sgn₁ * orient q p₀ u ∧ 0 < sgn₂ * orient q' r_far u
  · have hv_not : ¬ (0 ≤ sgn₁ * orient q p₀ v ∧ 0 < sgn₂ * orient q' r_far v) :=
      fun hv_act ↦ hnot_both ⟨hu_act, hv_act⟩
    refine hkill_endpoint v (by simp) hv_not (fun w hw ↦ ?_)
    obtain ⟨c₁, c, hc₁0, hc0, hcsum, hw_eq⟩ := hw
    have hc1 : c < 1 := by linarith
    have hc₁_eq : c₁ = 1 - c := by linarith
    subst hc₁_eq
    refine ⟨(1 - c) * (1 - b), (1 - c) * b + c,
      mul_pos (by linarith) (by linarith), add_pos (mul_pos (by linarith) hb0) hc0,
      by ring, ?_⟩
    rw [← hw_eq, ← hy_uv]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · refine hkill_endpoint u (by simp) hu_act (fun w hw ↦ ?_)
    obtain ⟨c₁, c, hc₁0, hc0, hcsum, hw_eq⟩ := hw
    have hc1 : c < 1 := by linarith
    have hc₁_eq : c₁ = 1 - c := by linarith
    subst hc₁_eq
    refine ⟨(1 - c) * (1 - b) + c, (1 - c) * b,
      add_pos (mul_pos (by linarith) (by linarith)) hc0, mul_pos (by linarith) hb0,
      by ring, ?_⟩
    rw [← hw_eq, ← hy_uv]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-! ### Active-Set Farthest-First `CC` Loop (`stepA_farthest_outside`) -/

/-- General active-set farthest-first `CC` loop for two points outside `convexHull ℝ C`.
Unlike `stepA_cc_loop_outside`, this loop keeps flipping `s(q, p₁)` with its globally farthest
crossing whenever that crossing is in `S_act` (`CC`), terminating ONLY when either:
1. `s(q, p')` crosses zero segments of `S_act' + S_inact + S_T`, OR
2. the globally farthest crossing of `s(q, p')` across ALL of `S_act' + S_inact + S_T` is a
   `q'`-segment `s(q', r_far) ∈ S_T` (so zero `CC`-segments cross `s(q, p')` beyond `t_far`). -/
theorem stepA_farthest_outside {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C) {q q' : Point}
    (hq_out : q ∉ convexHull ℝ (C : Set Point)) (hq'_out : q' ∉ convexHull ℝ (C : Set Point))
    {P : Finset Point} (hP : P = insert q (insert q' C))
    (hgen : EuclideanSpace.InAffineGeneralPosition (P : Set Point)) :
    ∀ (m : ℕ) (C_act : Finset Point) (S_act S_inact S_T : Multiset (Sym2 Point)) (p₁ : Point),
      S_act.card ≤ m → C_act ⊆ C → p₁ ∈ C_act →
      IsValidMultigraph C_act S_act →
      IsValidMultigraph C S_inact →
      IsValidMultigraph P S_T →
      (∀ s ∈ S_T, q ∈ s ∨ q' ∈ s) →
      CrossingFree (S_act + S_inact + S_T) →
      (∀ s ∈ S_inact, ∀ p ∈ C_act, ¬ SegCross s(q, p) s) →
      (∀ a ∈ C_act, ∀ b ∈ C_act, ∀ s ∈ S_inact, ¬ SegCross s(a, b) s) →
      ReachableR
        (fun W ↦ ∃ (p' : Point) (S_act' : Multiset (Sym2 Point)),
          W = s(q, p') ::ₘ (S_act' + S_inact + S_T) ∧ p' ∈ C_act ∧
          IsValidMultigraph C_act S_act' ∧ S_act'.card = S_act.card ∧
          CrossingFree (S_act' + S_inact + S_T) ∧
          ((∀ s ∈ S_act' + S_inact + S_T, ¬ SegCross s(q, p') s) ∨
            ∃ (r : Point) (tStar uStar : ℝ), r ∈ C ∧ s(q', r) ∈ S_T ∧
              SegCross s(q, p') s(q', r) ∧
              0 < tStar ∧ tStar < 1 ∧ 0 < uStar ∧ uStar < 1 ∧
              (1 - tStar) • q + tStar • p' = (1 - uStar) • q' + uStar • r ∧
              ∀ s ∈ S_act' + S_inact + S_T, ∀ a b : Point, s = s(a, b) →
                ∀ t u : ℝ, 0 < t → t < 1 → 0 < u → u < 1 →
                  (1 - t) • q + t • p' = (1 - u) • a + u • b → t ≤ tStar))
        (s(q, p₁) ::ₘ (S_act + S_inact + S_T)) m := by
  classical
  intro m
  induction m with
  | zero =>
    intro C_act S_act S_inact S_T p₁ hcard hCsub hp₁ hvAct hvInact hvT hT_inc hcf hInact_q _
    have hAct0 : S_act = 0 := Multiset.card_eq_zero.mp (by omega)
    subst hAct0
    have hp₁C : p₁ ∈ C := hCsub hp₁
    have hqp₁ : q ≠ p₁ := fun h ↦ by
      subst h; exact hq_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr hp₁C))
    let crossFinset : Finset (Sym2 Point) :=
      S_T.toFinset.filter (fun s ↦ SegCross s(q, p₁) s)
    by_cases hcf_ne : crossFinset.Nonempty
    · let tParam : Sym2 Point → ℝ := fun r ↦
        if h : SegCross s(q, p₁) r then
          let a := r.out.1
          let b := r.out.2
          have hab : s(a, b) = r := Quot.out_eq r
          have hpc : ProperCross q p₁ a b := (segCross_mk ..).mp (hab.symm ▸ h)
          hpc.exists_inter_params.choose
        else 0
      have htParam_spec : ∀ r, (h : SegCross s(q, p₁) r) →
          ∃ u : ℝ, 0 < tParam r ∧ tParam r < 1 ∧ 0 < u ∧ u < 1 ∧
            (1 - tParam r) • q + tParam r • p₁ = (1 - u) • r.out.1 + u • r.out.2 := by
        intro r h; dsimp only [tParam]; split_ifs
        have hab : s(r.out.1, r.out.2) = r := Quot.out_eq r
        exact ((segCross_mk ..).mp (hab.symm ▸ h)).exists_inter_params.choose_spec
      obtain ⟨sStar, hsStar_cf, hsStar_max⟩ := crossFinset.exists_max_image tParam hcf_ne
      have hsStar_T : sStar ∈ S_T := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hsStar_cf).1
      have hsStar_cr : SegCross s(q, p₁) sStar := (Finset.mem_filter.mp hsStar_cf).2
      obtain ⟨uStar, ht0, ht1, hu0, hu1, hx_eq⟩ := htParam_spec sStar hsStar_cr
      set tStar := tParam sStar
      set a₀ := sStar.out.1
      set b₀ := sStar.out.2
      have hsStar_eq : s(a₀, b₀) = sStar := Quot.out_eq sStar
      have hsStar_T' : s(a₀, b₀) ∈ S_T := hsStar_eq.symm ▸ hsStar_T
      have hsStar_cr' : SegCross s(q, p₁) s(a₀, b₀) := hsStar_eq.symm ▸ hsStar_cr
      have ha₀_ne_q : a₀ ≠ q := fun h ↦ by
        subst h; exact not_segCross_of_shared_endpoint (p := a₀) (by simp) (by simp) hsStar_cr'
      have hb₀_ne_q : b₀ ≠ q := fun h ↦ by
        subst h; exact not_segCross_of_shared_endpoint (p := b₀) (by simp) (by simp) hsStar_cr'
      have hq's : q' ∈ s(a₀, b₀) := (hT_inc s(a₀, b₀) hsStar_T').resolve_left (by
        simp only [Sym2.mem_iff]; push Not; exact ⟨ha₀_ne_q.symm, hb₀_ne_q.symm⟩)
      have hne_ab₀ : a₀ ≠ b₀ := Sym2.mk_isDiag_iff.not.mp (hvT.not_isDiag hsStar_T')
      have hvAll : IsValidMultigraph P (0 + S_inact + S_T) := by
        rw [isValidMultigraph_iff]
        refine ⟨hgen, fun s hs ↦ ?_⟩
        rw [zero_add] at hs
        rcases Multiset.mem_add.mp hs with hsI | hsT
        · exact ⟨hvInact.not_isDiag hsI, fun x hx ↦ by
            rw [hP]; exact Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (hvInact.mem_endpoints hsI hx))⟩
        · exact ⟨hvT.not_isDiag hsT, fun x hx ↦ hvT.mem_endpoints hsT hx⟩
      have hmax_all : ∀ s ∈ 0 + S_inact + S_T, ∀ a b : Point, s = s(a, b) →
          ∀ t u : ℝ, 0 < t → t < 1 → 0 < u → u < 1 →
            (1 - t) • q + t • p₁ = (1 - u) • a + u • b → t ≤ tStar := by
        intro s hs a b hab t u ht0' ht1' hu0' hu1' hxeq'
        have hs_qp1_not_mem : s(q, p₁) ∉ 0 + S_inact + S_T := fun hmem ↦
          crossingFree_iff.mp hcf _ hmem _ (Multiset.mem_add.mpr (Or.inr hsStar_T)) hsStar_cr
        have hcr_s : SegCross s(q, p₁) s := by
          rw [hab]
          exact segCross_of_inter_params_gen hgen
            (Finset.mem_coe.mpr (by rw [hP]; simp))
            (Finset.mem_coe.mpr (by
              rw [hP]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp₁C)))
            (Finset.mem_coe.mpr (hvAll.mem_endpoints (hab ▸ hs) (by simp)))
            (Finset.mem_coe.mpr (hvAll.mem_endpoints (hab ▸ hs) (by simp)))
            hqp₁ (Sym2.mk_isDiag_iff.not.mp (hvAll.not_isDiag (hab ▸ hs)))
            (fun h ↦ hs_qp1_not_mem (h ▸ hab ▸ hs)) ht0' ht1' hu0' hu1' hxeq'
        rw [zero_add] at hs
        have hsT : s ∈ S_T := (Multiset.mem_add.mp hs).resolve_left
          (fun hsIn ↦ hInact_q s hsIn p₁ hp₁ hcr_s)
        obtain ⟨u'', _, _, _, _, hxeq''⟩ := htParam_spec s hcr_s
        have hcr_ab : ProperCross q p₁ a b := (segCross_mk ..).mp (hab ▸ hcr_s)
        have huniq : ∀ t₁ t₂ u₁ u₂ : ℝ,
            (1 - t₁) • q + t₁ • p₁ = (1 - u₁) • a + u₁ • b →
            (1 - t₂) • q + t₂ • p₁ = (1 - u₂) • a + u₂ • b → t₁ = t₂ := by
          intro t₁ t₂ u₁ u₂ h1 h2
          have hor1 := congrArg (fun pt ↦ orient a b pt) h1
          have hor2 := congrArg (fun pt ↦ orient a b pt) h2
          rw [orient_affine_comb, orient_affine_comb, orient_self_left,
            orient_self_right] at hor1 hor2
          have hne : orient a b p₁ - orient a b q ≠ 0 := fun hz ↦ by
            have heq : orient a b p₁ = orient a b q := sub_eq_zero.mp hz
            have hlt := hcr_ab.right_lt; rw [heq] at hlt; nlinarith [sq_nonneg (orient a b q)]
          exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_right hne)
        have heq_t : t = tParam s := by
          have hab_eq : (a = s.out.1 ∧ b = s.out.2) ∨ (a = s.out.2 ∧ b = s.out.1) :=
            Sym2.eq_iff.mp (hab.symm.trans (Quot.out_eq s).symm)
          rcases hab_eq with ⟨ha_eq, hb_eq⟩ | ⟨ha_eq, hb_eq⟩
          · refine huniq t (tParam s) u u'' hxeq' ?_
            rw [ha_eq, hb_eq]; exact hxeq''
          · refine huniq t (tParam s) u (1 - u'') hxeq' ?_
            rw [hxeq'', ha_eq, hb_eq]
            ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [heq_t]
        exact hsStar_max s (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hsT, hcr_s⟩)
      refine ReachableR.done ⟨p₁, 0, rfl, hp₁, hvAct, rfl, hcf, Or.inr ?_⟩
      simp only [Sym2.mem_iff] at hq's
      rcases hq's with hq'a | hq'b
      · have hb₀P : b₀ ∈ insert q (insert q' C) := hP ▸ hvT.mem_endpoints hsStar_T' (by simp)
        have hb₀C : b₀ ∈ C := by
          rcases Finset.mem_insert.mp hb₀P with rfl | hb'
          · exact absurd rfl hb₀_ne_q
          · rcases Finset.mem_insert.mp hb' with hb_q' | hbC
            · exact absurd (hq'a.symm.trans hb_q'.symm) hne_ab₀
            · exact hbC
        rw [← hq'a] at hsStar_T' hsStar_cr' hx_eq
        exact ⟨b₀, tStar, uStar, hb₀C, hsStar_T', hsStar_cr', ht0, ht1, hu0, hu1, hx_eq, hmax_all⟩
      · have ha₀P : a₀ ∈ insert q (insert q' C) := hP ▸ hvT.mem_endpoints hsStar_T' (by simp)
        have ha₀C : a₀ ∈ C := by
          rcases Finset.mem_insert.mp ha₀P with rfl | ha'
          · exact absurd rfl ha₀_ne_q
          · rcases Finset.mem_insert.mp ha' with ha_q' | haC
            · exact absurd (ha_q'.trans hq'b) hne_ab₀
            · exact haC
        rw [← hq'b, Sym2.eq_swap (a := a₀) (b := q')] at hsStar_T' hsStar_cr'
        refine ⟨a₀, tStar, 1 - uStar, ha₀C, hsStar_T', hsStar_cr', ht0, ht1, by linarith,
          by linarith, ?_, hmax_all⟩
        rw [hx_eq, ← hq'b]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hcf_ne
      refine ReachableR.done ⟨p₁, 0, rfl, hp₁, hvAct, rfl, hcf, Or.inl ?_⟩
      intro s hs; rw [zero_add] at hs
      rcases Multiset.mem_add.mp hs with hIn | hT
      · exact hInact_q s hIn p₁ hp₁
      · intro hcr
        have hmem : s ∈ crossFinset := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hT, hcr⟩
        rw [hcf_ne] at hmem; exact Finset.notMem_empty _ hmem
  | succ m ih =>
    intro C_act S_act S_inact S_T p₁ hcard hCsub hp₁ hvAct hvInact hvT hT_inc hcf hInact_q hInact_cc
    have hp₁C : p₁ ∈ C := hCsub hp₁
    have hqp₁ : q ≠ p₁ := fun h ↦ by
      subst h; exact hq_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr hp₁C))
    let crossFinset : Finset (Sym2 Point) :=
      (S_act + S_T).toFinset.filter (fun s ↦ SegCross s(q, p₁) s)
    by_cases hcf_ne : crossFinset.Nonempty
    · let tParam : Sym2 Point → ℝ := fun r ↦
        if h : SegCross s(q, p₁) r then
          let a := r.out.1
          let b := r.out.2
          have hab : s(a, b) = r := Quot.out_eq r
          have hpc : ProperCross q p₁ a b := (segCross_mk ..).mp (hab.symm ▸ h)
          hpc.exists_inter_params.choose
        else 0
      have htParam_spec : ∀ r, (h : SegCross s(q, p₁) r) →
          ∃ u : ℝ, 0 < tParam r ∧ tParam r < 1 ∧ 0 < u ∧ u < 1 ∧
            (1 - tParam r) • q + tParam r • p₁ = (1 - u) • r.out.1 + u • r.out.2 := by
        intro r h; dsimp only [tParam]; split_ifs
        have hab : s(r.out.1, r.out.2) = r := Quot.out_eq r
        exact ((segCross_mk ..).mp (hab.symm ▸ h)).exists_inter_params.choose_spec
      obtain ⟨sStar, hsStar_cf, hsStar_max⟩ := crossFinset.exists_max_image tParam hcf_ne
      have hsStar_mem_sum : sStar ∈ S_act + S_T :=
        Multiset.mem_toFinset.mp (Finset.mem_filter.mp hsStar_cf).1
      have hsStar_cr : SegCross s(q, p₁) sStar := (Finset.mem_filter.mp hsStar_cf).2
      obtain ⟨uStar, ht0, ht1, hu0, hu1, hx_eq⟩ := htParam_spec sStar hsStar_cr
      set tStar := tParam sStar
      set p₂ := sStar.out.1
      set p₃ := sStar.out.2
      have hsStar_eq : s(p₂, p₃) = sStar := Quot.out_eq sStar
      have hsStar_all : sStar ∈ S_act + S_inact + S_T := by
        rcases Multiset.mem_add.mp hsStar_mem_sum with hA | hT
        · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hA)))
        · exact Multiset.mem_add.mpr (Or.inr hT)
      have hvAll : IsValidMultigraph P (S_act + S_inact + S_T) := by
        rw [isValidMultigraph_iff]
        refine ⟨hgen, fun s hs ↦ ?_⟩
        rcases Multiset.mem_add.mp hs with hs1 | hsT
        · rcases Multiset.mem_add.mp hs1 with hsA | hsI
          · exact ⟨hvAct.not_isDiag hsA, fun x hx ↦ by
              rw [hP]; exact Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (hCsub (hvAct.mem_endpoints hsA hx)))⟩
          · exact ⟨hvInact.not_isDiag hsI, fun x hx ↦ by
              rw [hP]; exact Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (hvInact.mem_endpoints hsI hx))⟩
        · exact ⟨hvT.not_isDiag hsT, fun x hx ↦ hvT.mem_endpoints hsT hx⟩
      have hmax_all : ∀ r ∈ S_act + S_inact + S_T, ∀ a b : Point, r = s(a, b) →
          ∀ t u : ℝ, 0 < t → t < 1 → 0 < u → u < 1 →
            (1 - t) • q + t • p₁ = (1 - u) • a + u • b → t ≤ tStar := by
        intro r hr a b hab t u ht0' ht1' hu0' hu1' hxeq'
        have hs_qp1_not_mem : s(q, p₁) ∉ S_act + S_inact + S_T := fun hmem ↦
          crossingFree_iff.mp hcf _ hmem _ hsStar_all hsStar_cr
        have hcr_r : SegCross s(q, p₁) r := by
          rw [hab]
          exact segCross_of_inter_params_gen hgen
            (Finset.mem_coe.mpr (by rw [hP]; simp))
            (Finset.mem_coe.mpr (by
              rw [hP]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp₁C)))
            (Finset.mem_coe.mpr (hvAll.mem_endpoints (hab ▸ hr) (by simp)))
            (Finset.mem_coe.mpr (hvAll.mem_endpoints (hab ▸ hr) (by simp)))
            hqp₁ (Sym2.mk_isDiag_iff.not.mp (hvAll.not_isDiag (hab ▸ hr)))
            (fun h ↦ hs_qp1_not_mem (h ▸ hab ▸ hr)) ht0' ht1' hu0' hu1' hxeq'
        have hr_sum : r ∈ S_act + S_T := by
          rcases Multiset.mem_add.mp hr with hr1 | hrT
          · rcases Multiset.mem_add.mp hr1 with hrA | hrIn
            · exact Multiset.mem_add.mpr (Or.inl hrA)
            · exact absurd hcr_r (hInact_q r hrIn p₁ hp₁)
          · exact Multiset.mem_add.mpr (Or.inr hrT)
        obtain ⟨u'', _, _, _, _, hxeq''⟩ := htParam_spec r hcr_r
        have hcr_ab : ProperCross q p₁ a b := (segCross_mk ..).mp (hab ▸ hcr_r)
        have huniq : ∀ t₁ t₂ u₁ u₂ : ℝ,
            (1 - t₁) • q + t₁ • p₁ = (1 - u₁) • a + u₁ • b →
            (1 - t₂) • q + t₂ • p₁ = (1 - u₂) • a + u₂ • b → t₁ = t₂ := by
          intro t₁ t₂ u₁ u₂ h1 h2
          have hor1 := congrArg (fun pt ↦ orient a b pt) h1
          have hor2 := congrArg (fun pt ↦ orient a b pt) h2
          rw [orient_affine_comb, orient_affine_comb, orient_self_left,
            orient_self_right] at hor1 hor2
          have hne : orient a b p₁ - orient a b q ≠ 0 := fun hz ↦ by
            have heq : orient a b p₁ = orient a b q := sub_eq_zero.mp hz
            have hlt := hcr_ab.right_lt; rw [heq] at hlt; nlinarith [sq_nonneg (orient a b q)]
          exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_right hne)
        have heq_t : t = tParam r := by
          have hab_eq : (a = r.out.1 ∧ b = r.out.2) ∨ (a = r.out.2 ∧ b = r.out.1) :=
            Sym2.eq_iff.mp (hab.symm.trans (Quot.out_eq r).symm)
          rcases hab_eq with ⟨ha_eq, hb_eq⟩ | ⟨ha_eq, hb_eq⟩
          · refine huniq t (tParam r) u u'' hxeq' ?_
            rw [ha_eq, hb_eq]; exact hxeq''
          · refine huniq t (tParam r) u (1 - u'') hxeq' ?_
            rw [hxeq'', ha_eq, hb_eq]
            ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [heq_t]
        exact hsStar_max r (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hr_sum, hcr_r⟩)
      by_cases hsStar_T : sStar ∈ S_T
      · -- Globally farthest crossing is in `S_T` → stop and return it!
        have hsStar_T' : s(p₂, p₃) ∈ S_T := hsStar_eq.symm ▸ hsStar_T
        have hsStar_cr' : SegCross s(q, p₁) s(p₂, p₃) := hsStar_eq.symm ▸ hsStar_cr
        have hp₂_ne_q : p₂ ≠ q := fun h ↦ by
          subst h; exact not_segCross_of_shared_endpoint (p := p₂) (by simp) (by simp) hsStar_cr'
        have hp₃_ne_q : p₃ ≠ q := fun h ↦ by
          subst h; exact not_segCross_of_shared_endpoint (p := p₃) (by simp) (by simp) hsStar_cr'
        have hq's : q' ∈ s(p₂, p₃) := (hT_inc s(p₂, p₃) hsStar_T').resolve_left (by
          simp only [Sym2.mem_iff]; push Not; exact ⟨hp₂_ne_q.symm, hp₃_ne_q.symm⟩)
        have hne_p₂₃ : p₂ ≠ p₃ := Sym2.mk_isDiag_iff.not.mp (hvT.not_isDiag hsStar_T')
        refine ReachableR.done ⟨p₁, S_act, rfl, hp₁, hvAct, rfl, hcf, Or.inr ?_⟩
        simp only [Sym2.mem_iff] at hq's
        rcases hq's with hq'a | hq'b
        · have hp₃P : p₃ ∈ insert q (insert q' C) := hP ▸ hvT.mem_endpoints hsStar_T' (by simp)
          have hp₃C : p₃ ∈ C := by
            rcases Finset.mem_insert.mp hp₃P with rfl | hp'
            · exact absurd rfl hp₃_ne_q
            · rcases Finset.mem_insert.mp hp' with hp_q' | hpC
              · exact absurd (hq'a.symm.trans hp_q'.symm) hne_p₂₃
              · exact hpC
          rw [← hq'a] at hsStar_T' hsStar_cr' hx_eq
          exact ⟨p₃, tStar, uStar, hp₃C, hsStar_T', hsStar_cr', ht0, ht1, hu0, hu1, hx_eq, hmax_all⟩
        · have hp₂P : p₂ ∈ insert q (insert q' C) := hP ▸ hvT.mem_endpoints hsStar_T' (by simp)
          have hp₂C : p₂ ∈ C := by
            rcases Finset.mem_insert.mp hp₂P with rfl | hp'
            · exact absurd rfl hp₂_ne_q
            · rcases Finset.mem_insert.mp hp' with hp_q' | hpC
              · exact absurd (hp_q'.trans hq'b) hne_p₂₃
              · exact hpC
          rw [← hq'b, Sym2.eq_swap (a := p₂) (b := q')] at hsStar_T' hsStar_cr'
          refine ⟨p₂, tStar, 1 - uStar, hp₂C, hsStar_T', hsStar_cr', ht0, ht1, by linarith,
            by linarith, ?_, hmax_all⟩
          rw [hx_eq, ← hq'b]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · -- Globally farthest crossing is in `S_act` (`CC`) → flip and recurse!
        have hsStar_act : sStar ∈ S_act :=
          (Multiset.mem_add.mp hsStar_mem_sum).resolve_right hsStar_T
        have hsStar_mem : s(p₂, p₃) ∈ S_act := hsStar_eq.symm ▸ hsStar_act
        have hcr_star_seg : SegCross s(q, p₁) s(p₂, p₃) := hsStar_eq.symm ▸ hsStar_cr
        have hcr_star : ProperCross q p₁ p₂ p₃ := (segCross_mk ..).mp hcr_star_seg
        have hp₂_act : p₂ ∈ C_act := hvAct.mem_endpoints hsStar_mem (by simp)
        have hp₃_act : p₃ ∈ C_act := hvAct.mem_endpoints hsStar_mem (by simp)
        set R := S_act.erase s(p₂, p₃)
        have hAct_eq : S_act = s(p₂, p₃) ::ₘ R := (Multiset.cons_erase hsStar_mem).symm
        have hR_card : R.card ≤ m := by
          have := congrArg Multiset.card hAct_eq; rw [Multiset.card_cons] at this; omega
        have hStep_eq : s(q, p₁) ::ₘ (S_act + S_inact + S_T) =
            s(q, p₁) ::ₘ s(p₂, p₃) ::ₘ (R + S_inact + S_T) := by
          rw [hAct_eq, Multiset.cons_add, Multiset.cons_add]
        refine ReachableR.step hStep_eq hcr_star_seg (fun t₁ t₂ hf ↦ ?_)
        have hcfAct : CrossingFree S_act := by
          rw [crossingFree_iff]; intro a ha b hb
          exact crossingFree_iff.mp hcf a
            (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl ha)))) b
            (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hb))))
        have hbranch : ∀ (pa pb : Point) (u' : ℝ),
            (pa = p₂ ∧ pb = p₃ ∧ u' = uStar) ∨ (pa = p₃ ∧ pb = p₂ ∧ u' = 1 - uStar) →
            ({t₁, t₂} : Multiset (Sym2 Point)) = {s(p₁, pa), s(q, pb)} →
            ReachableR
              (fun W ↦ ∃ (p' : Point) (S_act' : Multiset (Sym2 Point)),
                W = s(q, p') ::ₘ (S_act' + S_inact + S_T) ∧ p' ∈ C_act ∧
                IsValidMultigraph C_act S_act' ∧ S_act'.card = S_act.card ∧
                CrossingFree (S_act' + S_inact + S_T) ∧
                ((∀ s ∈ S_act' + S_inact + S_T, ¬ SegCross s(q, p') s) ∨
                  ∃ (r : Point) (tS uS : ℝ), r ∈ C ∧ s(q', r) ∈ S_T ∧
                    SegCross s(q, p') s(q', r) ∧
                    0 < tS ∧ tS < 1 ∧ 0 < uS ∧ uS < 1 ∧
                    (1 - tS) • q + tS • p' = (1 - uS) • q' + uS • r ∧
                    ∀ s ∈ S_act' + S_inact + S_T, ∀ a b : Point, s = s(a, b) →
                      ∀ t u : ℝ, 0 < t → t < 1 → 0 < u → u < 1 →
                        (1 - t) • q + t • p' = (1 - u) • a + u • b → t ≤ tS))
              (t₁ ::ₘ t₂ ::ₘ (R + S_inact + S_T)) m := by
          intro pa pb u' hpab hout
          have hpa_act : pa ∈ C_act := by
            rcases hpab with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
          have hpb_act : pb ∈ C_act := by
            rcases hpab with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
          have hcr_ab : ProperCross q p₁ pa pb := by
            rcases hpab with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
            · exact hcr_star
            · exact hcr_star.swap_right
          have h_ab_act : s(pa, pb) ∈ S_act := by
            rcases hpab with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
            · exact hsStar_mem
            · rwa [Sym2.eq_swap]
          have h_ab_all : s(pa, pb) ∈ S_act + S_inact + S_T :=
            Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl h_ab_act)))
          have hu'0 : 0 < u' := by rcases hpab with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> linarith
          have hu'1 : u' < 1 := by rcases hpab with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> linarith
          have hx'_eq : (1 - tStar) • q + tStar • p₁ = (1 - u') • pa + u' • pb := by
            rcases hpab with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
            · exact hx_eq
            · rw [hx_eq]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          have hno_new_cc : ∀ r ∈ R + S_inact + S_T, ¬ SegCross s(p₁, pa) r := by
            intro r hr
            have hrew_er : R + S_inact + S_T = (S_act + S_inact + S_T).erase s(pa, pb) := by
              have h1 : S_act = s(pa, pb) ::ₘ R := by
                rcases hpab with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
                · exact hAct_eq
                · rw [Sym2.eq_swap]; exact hAct_eq
              rw [h1, Multiset.cons_add, Multiset.cons_add, Multiset.erase_cons_head]
            rw [hrew_er] at hr
            exact not_segCross_new_cc_of_farthest_outside hconv hq_out hq'_out hp₁C (hCsub hpa_act)
              (hCsub hpb_act) hP hvAll hcf h_ab_all ht0 ht1 hu'0 hu'1 hx'_eq hcr_ab hmax_all r hr
          have hmax_act : ∀ r ∈ S_act, ∀ a b : Point, r = s(a, b) →
              ∀ t u : ℝ, 0 < t → t < 1 → 0 < u → u < 1 →
                (1 - t) • q + t • p₁ = (1 - u) • a + u • b → t ≤ tStar := fun r hr ↦
            hmax_all r (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hr))))
          obtain ⟨hno_line, hsame_qb⟩ := farthestFirst_flip_step (hconv.subset hCsub) hp₁ hpa_act
            hpb_act hvAct hcfAct h_ab_act ht0 ht1 hu'0 hu'1 hx'_eq hcr_ab hmax_act
          have hpa_ne : p₁ ≠ pa := fun h ↦ by
            subst h; have := hcr_ab.left_lt; rw [orient_self_right, zero_mul] at this
            exact lt_irrefl 0 this
          obtain ⟨v₀, hv₀_ne, c₀, hnorm₀⟩ := (isLine_lineThrough hpa_ne).exists_normal
          have hq_ne_c : inner ℝ v₀ q ≠ c₀ := fun heq ↦ by
            have h0 := (mem_lineThrough_iff_orient_eq_zero hpa_ne).mp ((hnorm₀ q).mpr heq)
            rw [h0, zero_mul] at hsame_qb; exact lt_irrefl 0 hsame_qb
          set eps : ℝ := if c₀ < inner ℝ v₀ q then 1 else -1
          have heps_ne : eps ≠ 0 := by dsimp only [eps]; split_ifs <;> norm_num
          set v : Point := eps • v₀
          set c : ℝ := eps * c₀
          have hv_ne : v ≠ 0 := smul_ne_zero heps_ne hv₀_ne
          have hnorm : ∀ x : Point, x ∈ lineThrough p₁ pa ↔ inner ℝ v x = c := fun x ↦ by
            dsimp only [v, c]; rw [real_inner_smul_left, mul_right_inj' heps_ne]; exact hnorm₀ x
          have hq_gt : c < inner ℝ v q := by
            dsimp only [v, c, eps]; rw [real_inner_smul_left]
            split_ifs with h
            · linarith
            · have : inner ℝ v₀ q < c₀ := lt_of_le_of_ne (not_lt.mp h) hq_ne_c
              linarith
          have hpb_gt : c < inner ℝ v pb := by
            have hlc_not : ¬ LineCrossSeg (lineThrough p₁ pa) s(q, pb) := by
              rw [lineCrossSeg_lineThrough_iff hpa_ne]; linarith
            have hprod : 0 ≤ (inner ℝ v q - c) * (inner ℝ v pb - c) := by
              by_contra hlt; push Not at hlt
              exact hlc_not ((lineCrossSeg_iff_of_normal hnorm q pb).mpr hlt)
            have hpb_ne : inner ℝ v pb ≠ c := fun heq ↦ by
              have h0 := (mem_lineThrough_iff_orient_eq_zero hpa_ne).mp ((hnorm pb).mpr heq)
              rw [h0, mul_zero] at hsame_qb; exact lt_irrefl 0 hsame_qb
            exact lt_of_le_of_ne (by nlinarith) hpb_ne.symm
          have hp₁_eq : inner ℝ v p₁ = c :=
            (hnorm p₁).mp ((mem_lineThrough_iff_orient_eq_zero hpa_ne).mpr (orient_self_left _ _))
          have hpa_eq : inner ℝ v pa = c :=
            (hnorm pa).mp ((mem_lineThrough_iff_orient_eq_zero hpa_ne).mpr (orient_self_right _ _))
          let R₁ := R.filter (fun s ↦ ∀ p ∈ s, inner ℝ v p ≤ c)
          let R₂ := R.filter (fun s ↦ ¬ ∀ p ∈ s, inner ℝ v p ≤ c)
          have hR_split : R = R₁ + R₂ := (Multiset.filter_add_not _ R).symm
          let C_act' := C_act.filter (fun p ↦ c ≤ inner ℝ v p)
          have hC'_sub : C_act' ⊆ C_act := Finset.filter_subset _ _
          have hpb_C' : pb ∈ C_act' := Finset.mem_filter.mpr ⟨hpb_act, hpb_gt.le⟩
          have hR₂_card : R₂.card ≤ m :=
            (Multiset.card_le_card (Multiset.filter_le _ R)).trans hR_card
          have hR_sub : R ≤ S_act := by rw [hAct_eq]; exact Multiset.le_cons_self _ _
          have hR₂_ge : ∀ s ∈ R₂, ∀ p ∈ s, c ≤ inner ℝ v p := by
            intro s hs p hp
            have hsR := (Multiset.mem_filter.mp hs).1
            have hnotle := (Multiset.mem_filter.mp hs).2
            push Not at hnotle
            obtain ⟨y, hys, hygt⟩ := hnotle
            induction s using Sym2.ind with | _ a b =>
            have hno_lc := hno_line s(a, b) (Multiset.mem_of_le hR_sub hsR)
            have hprod : 0 ≤ (inner ℝ v a - c) * (inner ℝ v b - c) := by
              by_contra hlt; push Not at hlt
              exact hno_lc ((lineCrossSeg_iff_of_normal hnorm a b).mpr hlt)
            simp only [Sym2.mem_iff] at hys hp
            rcases hys with rfl | rfl <;> rcases hp with rfl | rfl <;> nlinarith
          have hvR₂ : IsValidMultigraph C_act' R₂ := by
            rw [isValidMultigraph_iff]
            exact ⟨hvAct.generalPosition.subset (Finset.coe_subset.mpr hC'_sub), fun s hs ↦
              ⟨hvAct.not_isDiag (Multiset.mem_of_le hR_sub (Multiset.mem_filter.mp hs).1),
                fun x hx ↦ Finset.mem_filter.mpr
                  ⟨hvAct.mem_endpoints (Multiset.mem_of_le hR_sub (Multiset.mem_filter.mp hs).1)
                    hx, hR₂_ge s hs x hx⟩⟩⟩
          let S_inact' := s(p₁, pa) ::ₘ (R₁ + S_inact)
          have hvInact' : IsValidMultigraph C S_inact' := by
            rw [isValidMultigraph_iff]
            refine ⟨hvInact.generalPosition, fun s hs ↦ ?_⟩
            rcases Multiset.mem_cons.mp hs with rfl | hs'
            · refine ⟨Sym2.mk_isDiag_iff.not.mpr hpa_ne, fun x hx ↦ ?_⟩
              simp only [Sym2.mem_iff] at hx
              rcases hx with rfl | rfl
              · exact hp₁C
              · exact hCsub hpa_act
            · rcases Multiset.mem_add.mp hs' with hsR₁ | hsIn
              · exact ⟨hvAct.not_isDiag (Multiset.mem_of_le hR_sub (Multiset.mem_filter.mp hsR₁).1),
                  fun x hx ↦ hCsub (hvAct.mem_endpoints
                    (Multiset.mem_of_le hR_sub (Multiset.mem_filter.mp hsR₁).1) hx)⟩
              · exact ⟨hvInact.not_isDiag hsIn, fun x hx ↦ hvInact.mem_endpoints hsIn hx⟩
          have hcf_next : CrossingFree (R₂ + S_inact' + S_T) := by
            have hrew : R₂ + S_inact' + S_T = s(p₁, pa) ::ₘ (R + S_inact + S_T) := by
              dsimp only [S_inact']
              rw [hR_split, Multiset.add_cons, Multiset.cons_add]
              congr 1; ac_rfl
            rw [hrew, crossingFree_iff]
            intro a ha b hb
            rcases Multiset.mem_cons.mp ha with rfl | ha' <;>
              rcases Multiset.mem_cons.mp hb with rfl | hb'
            · exact not_segCross_self _
            · exact hno_new_cc b hb'
            · exact fun hc ↦ hno_new_cc a ha' hc.symm
            · exact crossingFree_iff.mp hcf a
                (Multiset.mem_of_le (Multiset.add_le_add_right
                  (Multiset.add_le_add_right hR_sub)) ha')
                b (Multiset.mem_of_le (Multiset.add_le_add_right
                  (Multiset.add_le_add_right hR_sub)) hb')
          let P₁_l := C.filter (fun x ↦ inner ℝ v x ≤ c)
          let P₂_l := insert q C_act'
          have hind_line : IndepSubsets P₁_l P₂_l :=
            indepSubsets_of_line hv_ne c
              (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
              (fun x hx ↦ by
                rcases Finset.mem_insert.mp hx with rfl | hx'
                · exact hq_gt.le
                · exact (Finset.mem_filter.mp hx').2)
          have hsep_line : ∀ a ∈ P₁_l, ∀ b ∈ P₁_l, ∀ d ∈ P₂_l, ∀ e ∈ P₂_l,
              ¬ SegCross s(a, b) s(d, e) := by
            intro a ha b hb d hd e he hcr
            have hv1 : IsValidMultigraph P₁_l {s(a, b)} := by
              rw [isValidMultigraph_iff]
              refine ⟨hvInact.generalPosition.subset (Finset.coe_subset.mpr
                (Finset.filter_subset _ _)), fun s hs ↦ ?_⟩
              rw [Multiset.mem_singleton.mp hs]
              refine ⟨hcr.not_isDiag_left, fun z hz ↦ ?_⟩
              simp only [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption
            have hv2 : IsValidMultigraph P₂_l {s(d, e)} := by
              rw [isValidMultigraph_iff]
              refine ⟨hgen.subset (Finset.coe_subset.mpr (fun x hx ↦ by
                rw [hP]
                rcases Finset.mem_insert.mp hx with rfl | hx'
                · simp
                · exact Finset.mem_insert_of_mem
                    (Finset.mem_insert_of_mem (hCsub (hC'_sub hx'))))),
                fun s hs ↦ ?_⟩
              rw [Multiset.mem_singleton.mp hs]
              refine ⟨hcr.not_isDiag_right, fun z hz ↦ ?_⟩
              simp only [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption
            exact hind_line.not_segCross hv1 hv2 (Multiset.mem_singleton_self _)
              (Multiset.mem_singleton_self _) hcr
          have hInact'_q : ∀ s ∈ S_inact', ∀ p ∈ C_act', ¬ SegCross s(q, p) s := by
            intro s hs p hp
            rcases Multiset.mem_cons.mp hs with rfl | hs'
            · exact fun hc ↦ hsep_line
                p₁ (Finset.mem_filter.mpr ⟨hp₁C, hp₁_eq.le⟩)
                pa (Finset.mem_filter.mpr ⟨hCsub hpa_act, hpa_eq.le⟩)
                q (Finset.mem_insert_self _ _) p (Finset.mem_insert_of_mem hp) hc.symm
            · rcases Multiset.mem_add.mp hs' with hsR₁ | hsIn
              · induction s using Sym2.ind with | _ a b =>
                have haC := hCsub (hvAct.mem_endpoints
                  (Multiset.mem_of_le hR_sub (Multiset.mem_filter.mp hsR₁).1)
                  (by simp : a ∈ s(a, b)))
                have hbC := hCsub (hvAct.mem_endpoints
                  (Multiset.mem_of_le hR_sub (Multiset.mem_filter.mp hsR₁).1)
                  (by simp : b ∈ s(a, b)))
                exact fun hc ↦ hsep_line
                  a (Finset.mem_filter.mpr ⟨haC, (Multiset.mem_filter.mp hsR₁).2 a (by simp)⟩)
                  b (Finset.mem_filter.mpr ⟨hbC, (Multiset.mem_filter.mp hsR₁).2 b (by simp)⟩)
                  q (Finset.mem_insert_self _ _) p (Finset.mem_insert_of_mem hp) hc.symm
              · exact hInact_q s hsIn p (hC'_sub hp)
          have hInact'_cc : ∀ a ∈ C_act', ∀ b ∈ C_act', ∀ s ∈ S_inact', ¬ SegCross s(a, b) s := by
            intro a ha b hb s hs
            rcases Multiset.mem_cons.mp hs with rfl | hs'
            · exact fun hc ↦ hsep_line
                p₁ (Finset.mem_filter.mpr ⟨hp₁C, hp₁_eq.le⟩)
                pa (Finset.mem_filter.mpr ⟨hCsub hpa_act, hpa_eq.le⟩)
                a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hc.symm
            · rcases Multiset.mem_add.mp hs' with hsR₁ | hsIn
              · induction s using Sym2.ind with | _ u v' =>
                have huC := hCsub (hvAct.mem_endpoints
                  (Multiset.mem_of_le hR_sub (Multiset.mem_filter.mp hsR₁).1)
                  (by simp : u ∈ s(u, v')))
                have hvC := hCsub (hvAct.mem_endpoints
                  (Multiset.mem_of_le hR_sub (Multiset.mem_filter.mp hsR₁).1)
                  (by simp : v' ∈ s(u, v')))
                exact fun hc ↦ hsep_line
                  u (Finset.mem_filter.mpr ⟨huC, (Multiset.mem_filter.mp hsR₁).2 u (by simp)⟩)
                  v' (Finset.mem_filter.mpr ⟨hvC, (Multiset.mem_filter.mp hsR₁).2 v' (by simp)⟩)
                  a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hc.symm
              · exact hInact_cc a (hC'_sub ha) b (hC'_sub hb) s hsIn
          have hpair : (t₁ ::ₘ t₂ ::ₘ 0 : Multiset (Sym2 Point)) =
              s(q, pb) ::ₘ s(p₁, pa) ::ₘ 0 := hout.trans (Multiset.pair_comm s(p₁, pa) s(q, pb))
          have hW_rew : t₁ ::ₘ t₂ ::ₘ (R + S_inact + S_T) =
              s(q, pb) ::ₘ (R₂ + S_inact' + S_T) := by
            have h1 : t₁ ::ₘ t₂ ::ₘ (R + S_inact + S_T) =
                (t₁ ::ₘ t₂ ::ₘ 0) + (R + S_inact + S_T) := by
              rw [Multiset.cons_add, Multiset.cons_add, Multiset.zero_add]
            rw [h1, hpair]
            dsimp only [S_inact']
            rw [hR_split, Multiset.cons_add, Multiset.cons_add, Multiset.zero_add,
              Multiset.add_cons, Multiset.cons_add]
            congr 1; congr 1; ac_rfl
          rw [hW_rew]
          refine (ih C_act' R₂ S_inact' S_T pb hR₂_card (hC'_sub.trans hCsub) hpb_C'
            hvR₂ hvInact' hvT hT_inc hcf_next hInact'_q hInact'_cc).mono_pred (fun W hW ↦ ?_)
          rcases hW with ⟨p', R₂', rfl, hp'C', hvR₂', hcardR₂', hcfR₂', hterm⟩
          have hrew' : R₂' + (s(p₁, pa) ::ₘ R₁) + S_inact + S_T = R₂' + S_inact' + S_T := by
            dsimp only [S_inact']
            rw [Multiset.add_cons, Multiset.cons_add, Multiset.cons_add, Multiset.add_cons,
              Multiset.cons_add]
            congr 1; ac_rfl
          refine ⟨p', R₂' + (s(p₁, pa) ::ₘ R₁), ?_, hC'_sub hp'C', ?_, ?_, ?_, ?_⟩
          · rw [hrew']
          · rw [isValidMultigraph_iff]
            refine ⟨hvAct.generalPosition, fun s hs ↦ ?_⟩
            rcases Multiset.mem_add.mp hs with h1 | h2
            · exact ⟨hvR₂'.not_isDiag h1, fun x hx ↦ hC'_sub (hvR₂'.mem_endpoints h1 hx)⟩
            · rcases Multiset.mem_cons.mp h2 with rfl | h2'
              · refine ⟨Sym2.mk_isDiag_iff.not.mpr hpa_ne, fun x hx ↦ ?_⟩
                simp only [Sym2.mem_iff] at hx
                rcases hx with rfl | rfl <;> assumption
              · exact ⟨hvAct.not_isDiag (Multiset.mem_of_le hR_sub (Multiset.mem_filter.mp h2').1),
                  fun x hx ↦ hvAct.mem_endpoints
                    (Multiset.mem_of_le hR_sub (Multiset.mem_filter.mp h2').1) hx⟩
          · rw [Multiset.card_add, Multiset.card_cons, hcardR₂', hAct_eq, Multiset.card_cons,
              hR_split, Multiset.card_add]
            omega
          · rwa [hrew']
          · rwa [hrew']
        rcases isFlipOutcome_pair_eq hf with h1 | h2
        · exact hbranch p₃ p₂ (1 - uStar) (Or.inr ⟨rfl, rfl, rfl⟩)
            (h1.trans (Multiset.pair_comm _ _))
        · exact hbranch p₂ p₃ uStar (Or.inl ⟨rfl, rfl, rfl⟩)
            (h2.trans (Multiset.pair_comm _ _))
    · rw [Finset.not_nonempty_iff_eq_empty] at hcf_ne
      refine ReachableR.done ⟨p₁, S_act, rfl, hp₁, hvAct, rfl, hcf, Or.inl ?_⟩
      intro s hs
      rcases Multiset.mem_add.mp hs with hs1 | hsT
      · rcases Multiset.mem_add.mp hs1 with hsA | hsIn
        · intro hcr
          have hmem : s ∈ crossFinset :=
            Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl hsA)),
              hcr⟩
          rw [hcf_ne] at hmem; exact Finset.notMem_empty _ hmem
        · exact hInact_q s hsIn p₁ hp₁
      · intro hcr
        have hmem : s ∈ crossFinset :=
          Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inr hsT)), hcr⟩
        rw [hcf_ne] at hmem; exact Finset.notMem_empty _ hmem

end Papers.arxiv_2307_00853
