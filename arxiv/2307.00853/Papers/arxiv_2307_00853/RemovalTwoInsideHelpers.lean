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

public import Papers.arxiv_2307_00853.RemovalOneInOneOutHelpers

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.3 (Part 1): Phases 1–3 of Theorem 3.5 (`thm:2InsideR`)

This module establishes the geometric infrastructure and first three phases of
**Theorem 3.5 (`thm:2InsideR`)** for `P = C ∪ {q, q'}` with `C` in convex position and
`q, q' ∈ convexHull ℝ C \ C`:

1. **Extreme-point & half-set convexity**: `notMem_convexHull_of_subset_convexHull_ne` and
   `isInConvexPosition_half_union` show that both `{c ∈ C | 0 < sgn * orient q q' c} ∪ {q, q'}`
   are in convex position.
2. **Chord-line crossing equivalence**: `segCross_iff_lineCrossSeg_of_chord_in_conv` and
   `chord_segCross_flip_le` (via Lemma 1.1).
3. **Outermost cap geometry**: `not_orient_zero_both_of_outermost`, `same_side_of_outermost`,
   `cap_same_side_of_outermost`, `not_segCross_cap_chord`, and `mem_outCap_and_no_cross_of_flip_ct`.
4. **Phases 1–2 (`phase12_2InsideR`)** and **Phase 3 (`phase3_outermost_loop`)**: untangling
   `CT × CT`, `CC × CC`, and all outermost `CC × CT` crossings in at most
   `3 * d n + 2 * t * n` removal-choice flips.
-/

public section

namespace Papers.arxiv_2307_00853

/-! ### Extreme-Point Barrier & Half-Set Convexity -/

/-- Linearity of `orient a b ·` on affine combinations `∑ y ∈ E, w y • y` with
`∑ y ∈ E, w y = 1`. -/
theorem orient_finset_sum (a b : Point) (E : Finset Point) (w : Point → ℝ)
    (hw1 : ∑ y ∈ E, w y = 1) :
    orient a b (∑ y ∈ E, w y • y) = ∑ y ∈ E, w y * orient a b y := by
  have hcoord : ∀ i : Fin 2, (∑ y ∈ E, w y • y) i = ∑ y ∈ E, w y * y i := fun i ↦ by
    classical
    clear hw1
    induction E using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, ih]
  simp only [orient_eq, hcoord]
  have h1 : (∑ y ∈ E, w y * y 1) - a 1 = ∑ y ∈ E, w y * (y 1 - a 1) := by
    calc (∑ y ∈ E, w y * y 1) - a 1
        = (∑ y ∈ E, w y * y 1) - (∑ y ∈ E, w y) * a 1 := by rw [hw1, one_mul]
      _ = (∑ y ∈ E, w y * y 1) - ∑ y ∈ E, w y * a 1 := by rw [Finset.sum_mul]
      _ = ∑ y ∈ E, (w y * y 1 - w y * a 1) := (Finset.sum_sub_distrib _ _).symm
      _ = ∑ y ∈ E, w y * (y 1 - a 1) := Finset.sum_congr rfl (fun y _ ↦ by ring)
  have h0 : (∑ y ∈ E, w y * y 0) - a 0 = ∑ y ∈ E, w y * (y 0 - a 0) := by
    calc (∑ y ∈ E, w y * y 0) - a 0
        = (∑ y ∈ E, w y * y 0) - (∑ y ∈ E, w y) * a 0 := by rw [hw1, one_mul]
      _ = (∑ y ∈ E, w y * y 0) - ∑ y ∈ E, w y * a 0 := by rw [Finset.sum_mul]
      _ = ∑ y ∈ E, (w y * y 0 - w y * a 0) := (Finset.sum_sub_distrib _ _).symm
      _ = ∑ y ∈ E, w y * (y 0 - a 0) := Finset.sum_congr rfl (fun y _ ↦ by ring)
  rw [h1, h0, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun y _ ↦ by ring)

/-- Extreme-point barrier for a convex-position finite set `C`: if `x ∈ C` and `A` is a finite set
of points in `convexHull ℝ C` none of which equals `x`, then `x ∉ convexHull ℝ A`. -/
theorem notMem_convexHull_of_subset_convexHull_ne {C A : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C) {x : Point} (hxC : x ∈ C)
    (hA_sub : ∀ y ∈ A, y ∈ convexHull ℝ (C : Set Point))
    (hA_ne : ∀ y ∈ A, y ≠ x) :
    x ∉ convexHull ℝ (A : Set Point) := by
  classical
  intro hxA
  obtain ⟨w, hw0, hw1, hw_comb⟩ := (Finset.mem_convexHull' (s := A) (x := x)).mp hxA
  have hrep : ∀ y ∈ A, ∃ f : Point → ℝ, (∀ c ∈ C, 0 ≤ f c) ∧ ∑ c ∈ C, f c = 1 ∧
      ∑ c ∈ C, f c • c = y ∧ f x < 1 := by
    intro y hyA
    obtain ⟨f, hf0, hf1, hf_comb⟩ := (Finset.mem_convexHull' (s := C) (x := y)).mp (hA_sub y hyA)
    have hfx_lt : f x < 1 := lt_of_le_of_ne
      (by have := Finset.single_le_sum (fun c hc ↦ hf0 c hc) hxC; linarith)
      (fun h1 ↦ hA_ne y hyA (by
        rw [← hf_comb, Finset.sum_eq_single x]
        · rw [h1, one_smul]
        · intro c hc hcx
          have hle : f c + f x ≤ ∑ z ∈ C, f z := by
            have := Finset.sum_le_sum_of_subset_of_nonneg
              (show ({c, x} : Finset Point) ⊆ C by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl <;> assumption)
              (fun z hz _ ↦ hf0 z hz)
            rwa [Finset.sum_pair hcx] at this
          rw [show f c = 0 by linarith [hf0 c hc], zero_smul]
        · intro h; exact absurd hxC h))
    exact ⟨f, hf0, hf1, hf_comb, hfx_lt⟩
  let g : Point → Point → ℝ := fun y ↦ if hy : y ∈ A then (hrep y hy).choose else fun _ ↦ 0
  have hg_spec : ∀ y (hy : y ∈ A), (∀ c ∈ C, 0 ≤ g y c) ∧ ∑ c ∈ C, g y c = 1 ∧
      ∑ c ∈ C, g y c • c = y ∧ g y x < 1 := fun y hy ↦ by
    simp only [g, hy, ↓reduceDIte]; exact (hrep y hy).choose_spec
  let α : Point → ℝ := fun c ↦ ∑ y ∈ A, w y * g y c
  have hα0 : ∀ c ∈ C, 0 ≤ α c := fun c hc ↦
    Finset.sum_nonneg (fun y hy ↦ mul_nonneg (hw0 y hy) ((hg_spec y hy).1 c hc))
  have hα1 : ∑ c ∈ C, α c = 1 := by
    dsimp only [α]
    rw [Finset.sum_comm]
    calc ∑ y ∈ A, ∑ c ∈ C, w y * g y c
        = ∑ y ∈ A, w y * ∑ c ∈ C, g y c := by
          refine Finset.sum_congr rfl (fun y _ ↦ (Finset.mul_sum ..).symm)
      _ = ∑ y ∈ A, w y := by
          refine Finset.sum_congr rfl (fun y hy ↦ by rw [(hg_spec y hy).2.1, mul_one])
      _ = 1 := hw1
  have hα_comb : ∑ c ∈ C, α c • c = x := by
    dsimp only [α]
    have h1 : ∑ c ∈ C, (∑ y ∈ A, w y * g y c) • c = ∑ y ∈ A, w y • ∑ c ∈ C, g y c • c := by
      simp_rw [Finset.sum_smul, Finset.smul_sum, mul_smul]
      exact Finset.sum_comm
    rw [h1]
    calc ∑ y ∈ A, w y • ∑ c ∈ C, g y c • c
        = ∑ y ∈ A, w y • y := Finset.sum_congr rfl (fun y hy ↦ by rw [(hg_spec y hy).2.2.1])
      _ = x := hw_comb
  have hαx_lt : α x < 1 := by
    have hAne : ∃ y₀ ∈ A, 0 < w y₀ := by
      by_contra hall; push Not at hall
      have h0 : ∑ y ∈ A, w y = 0 :=
        Finset.sum_eq_zero (fun y hy ↦ le_antisymm (hall y hy) (hw0 y hy))
      linarith
    obtain ⟨y₀, hy₀, hwy₀⟩ := hAne
    have hlt : ∑ y ∈ A, w y * g y x < ∑ y ∈ A, w y * 1 :=
      Finset.sum_lt_sum (fun y hy ↦ mul_le_mul_of_nonneg_left (hg_spec y hy).2.2.2.le (hw0 y hy))
        ⟨y₀, hy₀, mul_lt_mul_of_pos_left (hg_spec y₀ hy₀).2.2.2 hwy₀⟩
    simpa only [mul_one, hw1] using hlt
  have hden : 0 < 1 - α x := by linarith
  apply (EuclideanGeometry.isInConvexPosition_iff.mp hconv) x hxC
  rw [← Finset.coe_erase, Finset.mem_convexHull']
  refine ⟨fun c ↦ α c / (1 - α x),
    fun c hc ↦ div_nonneg (hα0 c (Finset.mem_of_mem_erase hc)) hden.le, ?_, ?_⟩
  · rw [← Finset.sum_div]
    have hsum := Finset.add_sum_erase C α hxC; rw [hα1] at hsum
    rw [show ∑ c ∈ C.erase x, α c = 1 - α x by linarith, div_self hden.ne']
  · have h1 := Finset.add_sum_erase C (fun c ↦ α c • c) hxC
    rw [hα_comb] at h1
    have h2 : ∑ c ∈ C.erase x, α c • c = (1 - α x) • x := by
      rw [sub_smul, one_smul]; exact eq_sub_of_add_eq' h1
    have h3 : ∑ c ∈ C.erase x, (α c / (1 - α x)) • c =
        (1 - α x)⁻¹ • ∑ c ∈ C.erase x, α c • c := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl (fun c _ ↦ by rw [div_eq_inv_mul, mul_smul])
    rw [h3, h2, inv_smul_smul₀ hden.ne']

/-- Half-set convexity: if `C` is in convex position, `q, q' ∈ convexHull ℝ C` with `q ≠ q'`, and
`H = C.filter (fun c ↦ 0 < sgn * orient q q' c)`, then `insert q (insert q' H)` is in convex
position. -/
theorem isInConvexPosition_half_union {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C)
    {q q' : Point} (hq_in : q ∈ convexHull ℝ (C : Set Point))
    (hq'_in : q' ∈ convexHull ℝ (C : Set Point)) (hqq' : q ≠ q') (sgn : ℝ)
    [DecidablePred (fun c : Point ↦ 0 < sgn * orient q q' c)] :
    EuclideanGeometry.IsInConvexPosition
      (insert q (insert q' (C.filter (fun c ↦ 0 < sgn * orient q q' c)))) := by
  classical
  set H : Finset Point := C.filter (fun c ↦ 0 < sgn * orient q q' c)
  rw [EuclideanGeometry.isInConvexPosition_iff]
  intro x hx hx_mem
  have hmem_hull : ∀ y ∈ insert q (insert q' H), y ∈ convexHull ℝ (C : Set Point) := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact hq_in
    · rcases Finset.mem_insert.mp hy' with rfl | hyH
      · exact hq'_in
      · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_filter.mp hyH).1)
  rcases Finset.mem_insert.mp hx with hxq | hx'
  · rw [hxq] at hx_mem
    rw [← Finset.coe_erase, Finset.mem_convexHull'] at hx_mem
    obtain ⟨w, hw0, hw1, hw_comb⟩ := hx_mem
    set E := (insert q (insert q' H)).erase q
    have hE_or : ∀ y ∈ E, 0 ≤ sgn * orient q q' y := by
      intro y hy
      have hy' := Finset.mem_of_mem_erase hy
      rcases Finset.mem_insert.mp hy' with rfl | hy''
      · exact absurd rfl (Finset.ne_of_mem_erase hy)
      · rcases Finset.mem_insert.mp hy'' with rfl | hyH
        · rw [orient_self_right, mul_zero]
        · exact (Finset.mem_filter.mp hyH).2.le
    have hsum_or : ∑ y ∈ E, w y * (sgn * orient q q' y) = 0 := by
      have hlin : orient q q' (∑ y ∈ E, w y • y) = ∑ y ∈ E, w y * orient q q' y :=
        orient_finset_sum q q' E w hw1
      rw [hw_comb, orient_self_left] at hlin
      calc ∑ y ∈ E, w y * (sgn * orient q q' y)
          = sgn * ∑ y ∈ E, w y * orient q q' y := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ ↦ by ring)
        _ = 0 := by rw [← hlin, mul_zero]
    have hw_zero : ∀ y ∈ E, y ≠ q' → w y = 0 := by
      intro y hy hyq'
      have hyH : y ∈ H := by
        have hy' := Finset.mem_of_mem_erase hy
        rcases Finset.mem_insert.mp hy' with rfl | hy''
        · exact absurd rfl (Finset.ne_of_mem_erase hy)
        · rcases Finset.mem_insert.mp hy'' with rfl | hyH
          · exact absurd rfl hyq'
          · exact hyH
      have hterm0 : w y * (sgn * orient q q' y) = 0 := by
        have hle := Finset.single_le_sum (fun z hz ↦ mul_nonneg (hw0 z hz) (hE_or z hz)) hy
        linarith [mul_nonneg (hw0 y hy) (hE_or y hy)]
      exact (mul_eq_zero.mp hterm0).resolve_right (Finset.mem_filter.mp hyH).2.ne'
    have hq'_E : q' ∈ E := Finset.mem_erase.mpr ⟨hqq'.symm,
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
    have hwq'1 : w q' = 1 := by
      rw [← hw1, Finset.sum_eq_single q' (fun y hy hyne ↦ hw_zero y hy hyne)
        (fun h ↦ absurd hq'_E h)]
    have hq_eq : q = q' := by
      rw [← hw_comb, Finset.sum_eq_single q'
        (fun y hy hyne ↦ by rw [hw_zero y hy hyne, zero_smul])
        (fun h ↦ absurd hq'_E h), hwq'1, one_smul]
    exact hqq' hq_eq
  · rcases Finset.mem_insert.mp hx' with hxq' | hxH
    · rw [hxq'] at hx_mem
      rw [← Finset.coe_erase, Finset.mem_convexHull'] at hx_mem
      obtain ⟨w, hw0, hw1, hw_comb⟩ := hx_mem
      set E := (insert q (insert q' H)).erase q'
      have hE_or : ∀ y ∈ E, 0 ≤ sgn * orient q q' y := by
        intro y hy
        have hy' := Finset.mem_of_mem_erase hy
        rcases Finset.mem_insert.mp hy' with rfl | hy''
        · rw [orient_self_left, mul_zero]
        · rcases Finset.mem_insert.mp hy'' with rfl | hyH
          · exact absurd rfl (Finset.ne_of_mem_erase hy)
          · exact (Finset.mem_filter.mp hyH).2.le
      have hsum_or : ∑ y ∈ E, w y * (sgn * orient q q' y) = 0 := by
        have hlin : orient q q' (∑ y ∈ E, w y • y) = ∑ y ∈ E, w y * orient q q' y :=
          orient_finset_sum q q' E w hw1
        rw [hw_comb, orient_self_right] at hlin
        calc ∑ y ∈ E, w y * (sgn * orient q q' y)
            = sgn * ∑ y ∈ E, w y * orient q q' y := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ ↦ by ring)
          _ = 0 := by rw [← hlin, mul_zero]
      have hw_zero : ∀ y ∈ E, y ≠ q → w y = 0 := by
        intro y hy hyq
        have hyH : y ∈ H := by
          have hy' := Finset.mem_of_mem_erase hy
          rcases Finset.mem_insert.mp hy' with rfl | hy''
          · exact absurd rfl hyq
          · rcases Finset.mem_insert.mp hy'' with rfl | hyH
            · exact absurd rfl (Finset.ne_of_mem_erase hy)
            · exact hyH
        have hterm0 : w y * (sgn * orient q q' y) = 0 := by
          have hle := Finset.single_le_sum (fun z hz ↦ mul_nonneg (hw0 z hz) (hE_or z hz)) hy
          linarith [mul_nonneg (hw0 y hy) (hE_or y hy)]
        exact (mul_eq_zero.mp hterm0).resolve_right (Finset.mem_filter.mp hyH).2.ne'
      have hq_E : q ∈ E := Finset.mem_erase.mpr ⟨hqq', Finset.mem_insert_self _ _⟩
      have hwq1 : w q = 1 := by
        rw [← hw1, Finset.sum_eq_single q (fun y hy hyne ↦ hw_zero y hy hyne)
          (fun h ↦ absurd hq_E h)]
      have hq'_eq : q' = q := by
        rw [← hw_comb, Finset.sum_eq_single q
          (fun y hy hyne ↦ by rw [hw_zero y hy hyne, zero_smul])
          (fun h ↦ absurd hq_E h), hwq1, one_smul]
      exact hqq' hq'_eq.symm
    · rw [← Finset.coe_erase] at hx_mem
      exact notMem_convexHull_of_subset_convexHull_ne hconv (Finset.mem_filter.mp hxH).1
        (fun y hy ↦ hmem_hull y (Finset.mem_of_mem_erase hy))
        (fun y hy ↦ Finset.ne_of_mem_erase hy) hx_mem

/-! ### Chord-Line Equivalence & Lemma 1.1 Crossing Bound -/

/-- For a chord `s(a, b)` (`a, b ∈ C`, `a ≠ b`) of a convex-position set `C` and any segment
`s(x, y)` with endpoints in `convexHull ℝ C`, `SegCross s(a, b) s(x, y)` holds iff
`LineCrossSeg (lineThrough a b) s(x, y)`. -/
theorem segCross_iff_lineCrossSeg_of_chord_in_conv {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C)
    {a b x y : Point} (haC : a ∈ C) (hbC : b ∈ C) (hab : a ≠ b)
    (hx : x ∈ convexHull ℝ (C : Set Point)) (hy : y ∈ convexHull ℝ (C : Set Point)) :
    SegCross s(a, b) s(x, y) ↔ LineCrossSeg (lineThrough a b) s(x, y) := by
  classical
  constructor
  · intro hcr
    exact (lineCrossSeg_lineThrough_iff hab x y).mpr ((segCross_mk ..).mp hcr).left_lt
  · intro hlc
    rw [lineCrossSeg_lineThrough_iff hab] at hlc
    have hor_x_ne : orient a b x ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at hlc; exact lt_irrefl 0 hlc
    have hor_y_ne : orient a b y ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hlc; exact lt_irrefl 0 hlc
    have hden_ne : orient a b x - orient a b y ≠ 0 := fun h0 ↦ by
      have : orient a b x = orient a b y := sub_eq_zero.mp h0
      rw [this] at hlc; nlinarith [mul_self_nonneg (orient a b y)]
    set t := orient a b x / (orient a b x - orient a b y)
    have ht0 : 0 < t := by
      dsimp only [t]
      rcases lt_or_gt_of_ne hor_x_ne with hx_neg | hx_pos
      · exact div_pos_of_neg_of_neg hx_neg (by nlinarith)
      · exact div_pos hx_pos (by nlinarith)
    have ht1 : t < 1 := by
      dsimp only [t]
      rcases lt_or_gt_of_ne hor_x_ne with hx_neg | hx_pos
      · rw [div_lt_one_of_neg (by nlinarith)]; nlinarith
      · rw [div_lt_one (by nlinarith)]; nlinarith
    set z : Point := (1 - t) • x + t • y
    have hz_conv : z ∈ convexHull ℝ (C : Set Point) :=
      convex_convexHull ℝ _ hx hy (by linarith) ht0.le (by ring)
    have hz_xy : z ∈ convexHull ℝ (({x, y} : Finset Point) : Set Point) :=
      convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)) (by linarith) ht0.le (by ring)
    have hz_or0 : orient a b z = 0 := by
      dsimp only [z]; rw [orient_affine_comb]; dsimp only [t]; field_simp [hden_ne]; ring
    obtain ⟨u, hu_eq⟩ := exists_affine_param_of_orient_eq_zero hab hz_or0
    have hxa : x ≠ a := fun h ↦ hor_x_ne (by rw [h, orient_self_left])
    have hya : y ≠ a := fun h ↦ hor_y_ne (by rw [h, orient_self_left])
    have hxb : x ≠ b := fun h ↦ hor_x_ne (by rw [h, orient_self_right])
    have hyb : y ≠ b := fun h ↦ hor_y_ne (by rw [h, orient_self_right])
    have hu0 : 0 < u := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · simp only [sub_zero, one_smul, zero_smul, add_zero] at hu_eq
        exact notMem_convexHull_of_subset_convexHull_ne hconv haC
          (fun w hw ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> assumption)
          (fun w hw ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> assumption)
          (hu_eq ▸ hz_xy)
      · have hza : z ≠ a := fun h ↦ by
          have h1 : u • (b - a) = 0 := by
            have h2 : (1 - u) • a + u • b - a = u • (b - a) := by
              ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
            rw [← h2, hu_eq.symm.trans h, sub_self]
          rcases smul_eq_zero.mp h1 with hu0' | hba0
          · linarith
          · exact hab (sub_eq_zero.mp hba0).symm
        have ha_mem : a ∈ openSegment ℝ z b := by
          refine ⟨1 / (1 - u), -u / (1 - u), div_pos one_pos (by linarith),
            div_pos (by linarith) (by linarith), by field_simp [(show 1 - u ≠ 0 by linarith)]; ring,
            ?_⟩
          rw [hu_eq]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [(show 1 - u ≠ 0 by linarith)]; ring
        exact notMem_openSegment_convexHull_of_isInConvexPosition hconv haC hz_conv hza
          (subset_convexHull ℝ _ ⟨Finset.mem_coe.mpr hbC, hab.symm⟩) ha_mem
    have hu1 : u < 1 := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hgt
      · simp only [sub_self, zero_smul, one_smul, zero_add] at hu_eq
        exact notMem_convexHull_of_subset_convexHull_ne hconv hbC
          (fun w hw ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> assumption)
          (fun w hw ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> assumption)
          (hu_eq ▸ hz_xy)
      · have hzb : z ≠ b := fun h ↦ by
          have h1 : (1 - u) • (a - b) = 0 := by
            have h2 : (1 - u) • a + u • b - b = (1 - u) • (a - b) := by
              ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
            rw [← h2, hu_eq.symm.trans h, sub_self]
          rcases smul_eq_zero.mp h1 with hu1' | hab0
          · linarith
          · exact hab (sub_eq_zero.mp hab0)
        have hb_mem : b ∈ openSegment ℝ z a := by
          refine ⟨1 / u, (u - 1) / u, div_pos one_pos (by linarith),
            div_pos (by linarith) (by linarith), by field_simp [(show u ≠ 0 by linarith)]; ring, ?_⟩
          rw [hu_eq]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [(show u ≠ 0 by linarith)]; ring
        exact notMem_openSegment_convexHull_of_isInConvexPosition hconv hbC hz_conv hzb
          (subset_convexHull ℝ _ ⟨Finset.mem_coe.mpr haC, hab⟩) hb_mem
    rw [segCross_mk]
    exact properCross_of_inter_params hu0 hu1 ht0 ht1 hu_eq.symm hor_x_ne

/-- Helper to extract the two ordered elements from an unordered pair equality. -/
theorem eq_pair_or_swap {α : Type*} {a b x y : α}
    (h : ({a, b} : Multiset α) = {x, y}) : (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  have h' : a ::ₘ {b} = x ::ₘ {y} := h
  have ha : a ∈ (x ::ₘ {y} : Multiset α) := by rw [← h']; simp
  rcases Multiset.mem_cons.mp ha with rfl | ha'
  · left; exact ⟨rfl, Multiset.singleton_inj.mp ((Multiset.cons_inj_right a).mp h')⟩
  · right
    have hay : a = y := Multiset.mem_singleton.mp ha'
    subst hay
    have h'' : a ::ₘ {b} = a ::ₘ {x} := h'.trans (Multiset.pair_comm x a)
    exact ⟨rfl, Multiset.singleton_inj.mp ((Multiset.cons_inj_right a).mp h'')⟩

/-- Crossing-count monotonicity for any chord `s(a, b)` of convex `C` across ANY flip on
`convexHull ℝ C`: direct corollary of Lemma 1.1 (`IsFlipOutcome.linePotential_le`) and
`segCross_iff_lineCrossSeg_of_chord_in_conv`. -/
theorem chord_segCross_flip_le {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C)
    {a b : Point} (haC : a ∈ C) (hbC : b ∈ C) (hab : a ≠ b)
    {s₁ s₂ t₁ t₂ : Sym2 Point} (hf : IsFlipOutcome s₁ s₂ t₁ t₂)
    (h1 : ∀ z ∈ s₁, z ∈ convexHull ℝ (C : Set Point))
    (h2 : ∀ z ∈ s₂, z ∈ convexHull ℝ (C : Set Point))
    [Decidable (SegCross s(a, b) t₁)] [Decidable (SegCross s(a, b) t₂)]
    [Decidable (SegCross s(a, b) s₁)] [Decidable (SegCross s(a, b) s₂)] :
    (if SegCross s(a, b) t₁ then 1 else 0) + (if SegCross s(a, b) t₂ then 1 else 0) ≤
    (if SegCross s(a, b) s₁ then 1 else 0) + (if SegCross s(a, b) s₂ then 1 else 0) := by
  classical
  have hconv_pair : (∀ z ∈ t₁, z ∈ convexHull ℝ (C : Set Point)) ∧
      (∀ z ∈ t₂, z ∈ convexHull ℝ (C : Set Point)) := by
    induction s₁ using Sym2.ind with | _ u₁ u₂ =>
    induction s₂ using Sym2.ind with | _ v₁ v₂ =>
    have hu1 : u₁ ∈ convexHull ℝ (C : Set Point) := h1 u₁ (by simp)
    have hu2 : u₂ ∈ convexHull ℝ (C : Set Point) := h1 u₂ (by simp)
    have hv1 : v₁ ∈ convexHull ℝ (C : Set Point) := h2 v₁ (by simp)
    have hv2 : v₂ ∈ convexHull ℝ (C : Set Point) := h2 v₂ (by simp)
    rcases isFlipOutcome_pair_eq hf with hp | hp <;>
      rcases eq_pair_or_swap hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨fun z hz ↦ by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption,
        fun z hz ↦ by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption⟩
  have hiff : ∀ s : Sym2 Point, (∀ z ∈ s, z ∈ convexHull ℝ (C : Set Point)) →
      (SegCross s(a, b) s ↔ LineCrossSeg (lineThrough a b) s) := fun s hs ↦ by
    induction s using Sym2.ind with | _ x y =>
    exact segCross_iff_lineCrossSeg_of_chord_in_conv hconv haC hbC hab (hs x (by simp))
      (hs y (by simp))
  have hlp := hf.linePotential_le (isLine_lineThrough hab) 0
  rw [linePotential_cons, linePotential_cons, linePotential_cons, linePotential_cons,
    linePotential_zero, add_zero, add_zero] at hlp
  have hite : ∀ {P Q : Prop} [Decidable P] [Decidable Q], (P ↔ Q) →
      (if P then (1 : ℕ) else 0) = (if Q then 1 else 0) := by
    intro P Q _ _ h; by_cases hp : P
    · simp [hp, h.mp hp]
    · simp [hp, mt h.mpr hp]
  rw [hite (hiff t₁ hconv_pair.1), hite (hiff t₂ hconv_pair.2),
    hite (hiff s₁ h1), hite (hiff s₂ h2)]
  exact hlp

/-! ### Outermost Chords, Caps, and Out-Depth -/

/-- A segment `s(a, b)` is outermost relative to `q, q'` if both endpoints lie strictly on the same
side of `lineThrough q q'`. -/
def isOutermost (q q' : Point) (s : Sym2 Point) : Prop :=
  Sym2.lift ⟨fun a b ↦ 0 < orient q q' a * orient q q' b,
    fun a b ↦ by dsimp only; exact propext (by rw [mul_comm])⟩ s

/-- Evaluation of `isOutermost` on `s(a, b)`. -/
@[simp]
theorem isOutermost_mk (q q' a b : Point) :
    isOutermost q q' s(a, b) ↔ 0 < orient q q' a * orient q q' b := by
  rfl

/-- The outer cap of chord `s(a, b)` relative to `q`: vertices of `C` strictly on the side of
`lineThrough a b` opposite `q`. -/
noncomputable def outCap (C : Finset Point) (q a b : Point) : Finset Point := by
  classical exact C.filter (fun c ↦ orient a b c * orient a b q < 0)

/-- Membership in `outCap`. -/
theorem mem_outCap_iff {C : Finset Point} {q a b c : Point} :
    c ∈ outCap C q a b ↔ c ∈ C ∧ orient a b c * orient a b q < 0 := by
  classical
  simp only [outCap, Finset.mem_filter]

/-- `outCap` is symmetric in `a` and `b`. -/
theorem outCap_symm (C : Finset Point) (q a b : Point) : outCap C q b a = outCap C q a b := by
  ext c
  simp only [mem_outCap_iff, orient_swap_left a b, neg_mul_neg]

/-- The out-depth of a segment `s` relative to `(C, q)` is the cardinality of its outer cap. -/
noncomputable def outDepth (C : Finset Point) (q : Point) (s : Sym2 Point) : ℕ :=
  Sym2.lift ⟨fun a b ↦ (outCap C q a b).card, fun a b ↦ by dsimp only; rw [outCap_symm]⟩ s

/-- Evaluation of `outDepth` on `s(a, b)`. -/
@[simp]
theorem outDepth_mk (C : Finset Point) (q a b : Point) :
    outDepth C q s(a, b) = (outCap C q a b).card := by
  rfl

/-- Total number of crossings between outermost segments of `CC` and segments of `CT`. -/
noncomputable def chiOuter (q q' : Point) (CC CT : Multiset (Sym2 Point)) : ℕ := by
  classical exact ((CC.filter (isOutermost q q')).map (fun r ↦ (CT.filter (SegCross r)).card)).sum

/-- `chiOuter` on `0` is `0`. -/
@[simp]
theorem chiOuter_zero (q q' : Point) (CT : Multiset (Sym2 Point)) :
    chiOuter q q' 0 CT = 0 := by
  classical
  simp [chiOuter]

/-- `chiOuter` with empty `CT` is `0`. -/
@[simp]
theorem chiOuter_zero_right (q q' : Point) (CC : Multiset (Sym2 Point)) :
    chiOuter q q' CC 0 = 0 := by
  classical
  unfold chiOuter
  induction CC using Multiset.induction_on with
  | empty => simp
  | cons r R ih =>
    rw [Multiset.filter_cons]
    split_ifs <;> simp

/-- `chiOuter` expansion on `r ::ₘ R`. -/
theorem chiOuter_cons (q q' : Point) (r : Sym2 Point) (R CT : Multiset (Sym2 Point))
    [Decidable (isOutermost q q' r)] [DecidablePred (SegCross r)] :
    chiOuter q q' (r ::ₘ R) CT =
      (if isOutermost q q' r then (CT.filter (SegCross r)).card else 0) + chiOuter q q' R CT := by
  classical
  unfold chiOuter
  rw [Multiset.filter_cons]
  split_ifs with h
  · rw [Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton]
    congr 1; congr 1
    ext s; simp [Multiset.count_filter]
  · simp only [zero_add]

/-- Monotonicity of `chiOuter` when every `r ∈ R` has non-increasing crossing count against `CT`. -/
theorem chiOuter_le_of_forall_card_le {q q' : Point} {R CT₁ CT₂ : Multiset (Sym2 Point)}
    (hle : ∀ r ∈ R, isOutermost q q' r →
      (@Multiset.filter _ (SegCross r) (Classical.decPred _) CT₁).card ≤
        (@Multiset.filter _ (SegCross r) (Classical.decPred _) CT₂).card) :
    chiOuter q q' R CT₁ ≤ chiOuter q q' R CT₂ := by
  classical
  induction R using Multiset.induction_on with
  | empty => simp
  | cons r R ih =>
    rw [chiOuter_cons, chiOuter_cons]
    have hrest : chiOuter q q' R CT₁ ≤ chiOuter q q' R CT₂ :=
      ih (fun s hs hms ↦ hle s (Multiset.mem_cons_of_mem hs) hms)
    split_ifs with hr
    · exact Nat.add_le_add (hle r (Multiset.mem_cons_self _ _) hr) hrest
    · exact Nat.add_le_add_left hrest 0

/-- Upper bound `chiOuter q q' CC CT ≤ CC.card * CT.card`. -/
theorem chiOuter_le_mul (q q' : Point) (CC CT : Multiset (Sym2 Point)) :
    chiOuter q q' CC CT ≤ CC.card * CT.card := by
  classical
  induction CC using Multiset.induction_on with
  | empty => simp
  | cons r R ih =>
    rw [chiOuter_cons, Multiset.card_cons, Nat.add_mul, Nat.one_mul]
    have h1 : (if isOutermost q q' r then (CT.filter (SegCross r)).card else 0) ≤ CT.card := by
      split_ifs
      · exact Multiset.card_le_card (Multiset.filter_le _ _)
      · exact Nat.zero_le _
    omega

/-- When `chiOuter q q' CC CT = 0`, no outermost segment of `CC` crosses any segment of `CT`. -/
theorem not_segCross_of_chiOuter_eq_zero {q q' : Point} {CC CT : Multiset (Sym2 Point)}
    (h0 : chiOuter q q' CC CT = 0) {r s : Sym2 Point} (hr : r ∈ CC)
    (hout : isOutermost q q' r) (hs : s ∈ CT) : ¬ SegCross r s := by
  classical
  intro hcr
  have hCC : CC = r ::ₘ CC.erase r := (Multiset.cons_erase hr).symm
  rw [hCC, chiOuter_cons] at h0
  simp only [hout, ↓reduceIte] at h0
  have hpos : 0 < (CT.filter (SegCross r)).card :=
    Multiset.card_pos_iff_exists_mem.mpr ⟨s, Multiset.mem_filter.mpr ⟨hs, hcr⟩⟩
  omega

/-- Key separation barrier for an outermost chord `s(a, b)` (`a, b ∈ C`,
`0 < orient q q' a * orient q q' b`): no point `z ∈ convexHull ℝ C` can satisfy both
`orient a b z = 0` and `orient q q' z = 0`. -/
theorem not_orient_zero_both_of_outermost {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C)
    {q q' a b z : Point} (haC : a ∈ C) (hbC : b ∈ C) (hab : a ≠ b)
    (hout : 0 < orient q q' a * orient q q' b) (hz : z ∈ convexHull ℝ (C : Set Point))
    (hz_ab : orient a b z = 0) (hz_qq' : orient q q' z = 0) : False := by
  obtain ⟨u, hu_eq⟩ := exists_affine_param_of_orient_eq_zero hab hz_ab
  have hor_comb : (1 - u) * orient q q' a + u * orient q q' b = 0 := by
    have h := congrArg (orient q q') hu_eq
    rw [orient_affine_comb, hz_qq'] at h
    exact h.symm
  have hu_out : u < 0 ∨ 1 < u := by
    by_contra hmid; push Not at hmid
    have ha_ne : orient q q' a ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at hout; exact lt_irrefl 0 hout
    rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
    · have hb_neg : orient q q' b < 0 := by nlinarith
      rcases eq_or_lt_of_le hmid.1 with rfl | hu0 <;> nlinarith [hmid.1, hmid.2]
    · have hb_pos : 0 < orient q q' b := by nlinarith
      rcases eq_or_lt_of_le hmid.1 with rfl | hu0 <;> nlinarith [hmid.1, hmid.2]
  rcases hu_out with hlt | hgt
  · have hza : z ≠ a := fun h ↦ by
      have : orient q q' a = 0 := by rw [← h]; exact hz_qq'
      rw [this, zero_mul] at hout; exact lt_irrefl 0 hout
    have ha_mem : a ∈ openSegment ℝ z b := by
      refine ⟨1 / (1 - u), -u / (1 - u), div_pos one_pos (by linarith),
        div_pos (by linarith) (by linarith), by field_simp [(show 1 - u ≠ 0 by linarith)]; ring, ?_⟩
      rw [hu_eq]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [(show 1 - u ≠ 0 by linarith)]; ring
    exact notMem_openSegment_convexHull_of_isInConvexPosition hconv haC hz hza
      (subset_convexHull ℝ _ ⟨Finset.mem_coe.mpr hbC, hab.symm⟩) ha_mem
  · have hzb : z ≠ b := fun h ↦ by
      have : orient q q' b = 0 := by rw [← h]; exact hz_qq'
      rw [this, mul_zero] at hout; exact lt_irrefl 0 hout
    have hb_mem : b ∈ openSegment ℝ z a := by
      refine ⟨1 / u, (u - 1) / u, div_pos one_pos (by linarith),
        div_pos (by linarith) (by linarith), by field_simp [(show u ≠ 0 by linarith)]; ring, ?_⟩
      rw [hu_eq]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [(show u ≠ 0 by linarith)]; ring
    exact notMem_openSegment_convexHull_of_isInConvexPosition hconv hbC hz hzb
      (subset_convexHull ℝ _ ⟨Finset.mem_coe.mpr haC, hab⟩) hb_mem

/-- For an outermost chord `s(a, b)` of convex `C`, both `q` and `q'` (inside `convexHull ℝ C`)
lie on the same strict side of `lineThrough a b`. -/
theorem same_side_of_outermost {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C)
    {q q' : Point} (hq_in : q ∈ convexHull ℝ (C : Set Point))
    (hq'_in : q' ∈ convexHull ℝ (C : Set Point))
    (hgen : EuclideanSpace.InAffineGeneralPosition ((insert q (insert q' C) : Finset Point) :
      Set Point))
    {a b : Point} (haC : a ∈ C) (hbC : b ∈ C) (hab : a ≠ b)
    (hout : 0 < orient q q' a * orient q q' b) :
    0 < orient a b q * orient a b q' := by
  have ha_neq : a ≠ q := fun h ↦ by
    rw [h, orient_self_left, zero_mul] at hout; exact lt_irrefl 0 hout
  have hb_neq : b ≠ q := fun h ↦ by
    rw [h, orient_self_left, mul_zero] at hout; exact lt_irrefl 0 hout
  have ha_neq' : a ≠ q' := fun h ↦ by
    rw [h, orient_self_right, zero_mul] at hout; exact lt_irrefl 0 hout
  have hb_neq' : b ≠ q' := fun h ↦ by
    rw [h, orient_self_right, mul_zero] at hout; exact lt_irrefl 0 hout
  have hor_q_ne : orient a b q ≠ 0 :=
    orient_ne_zero_of_inAffineGeneralPosition hgen
      (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem haC)))
      (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hbC)))
      (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)) hab ha_neq hb_neq
  have hor_q'_ne : orient a b q' ≠ 0 :=
    orient_ne_zero_of_inAffineGeneralPosition hgen
      (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem haC)))
      (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hbC)))
      (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      hab ha_neq' hb_neq'
  by_contra hle; push Not at hle
  have hlt : orient a b q * orient a b q' < 0 :=
    lt_of_le_of_ne hle (mul_ne_zero hor_q_ne hor_q'_ne)
  have hden : orient a b q - orient a b q' ≠ 0 := fun h0 ↦ by
    have := sub_eq_zero.mp h0; rw [this] at hlt; nlinarith [mul_self_nonneg (orient a b q')]
  set t := orient a b q / (orient a b q - orient a b q')
  have ht0 : 0 < t := by
    dsimp only [t]; rcases lt_or_gt_of_ne hor_q_ne with h | h
    · exact div_pos_of_neg_of_neg h (by nlinarith)
    · exact div_pos h (by nlinarith)
  have ht1 : t < 1 := by
    dsimp only [t]; rcases lt_or_gt_of_ne hor_q_ne with h | h
    · rw [div_lt_one_of_neg (by nlinarith)]; nlinarith
    · rw [div_lt_one (by nlinarith)]; nlinarith
  set z : Point := (1 - t) • q + t • q'
  have hz_conv : z ∈ convexHull ℝ (C : Set Point) :=
    convex_convexHull ℝ _ hq_in hq'_in (by linarith) ht0.le (by ring)
  have hz_ab : orient a b z = 0 := by
    dsimp only [z]; rw [orient_affine_comb]; dsimp only [t]; field_simp [hden]; ring
  have hz_qq' : orient q q' z = 0 := by
    dsimp only [z]; rw [orient_affine_comb, orient_self_left, orient_self_right]; ring
  exact not_orient_zero_both_of_outermost hconv haC hbC hab hout hz_conv hz_ab hz_qq'

/-- Every point `c ∈ outCap C q a b` of an outermost chord `s(a, b)` lies on the same strict side
of `lineThrough q q'` as `a` and `b`. -/
theorem cap_same_side_of_outermost {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C)
    {q q' : Point} (hq_in : q ∈ convexHull ℝ (C : Set Point))
    (hq'_in : q' ∈ convexHull ℝ (C : Set Point)) (hqq' : q ≠ q')
    (hgen : EuclideanSpace.InAffineGeneralPosition ((insert q (insert q' C) : Finset Point) :
      Set Point))
    {a b c : Point} (haC : a ∈ C) (hbC : b ∈ C) (hcC : c ∈ C) (hab : a ≠ b)
    (hout : 0 < orient q q' a * orient q q' b)
    (hcap : orient a b c * orient a b q < 0) :
    0 < orient q q' a * orient q q' c := by
  have hsame := same_side_of_outermost hconv hq_in hq'_in hgen haC hbC hab hout
  have hcq : c ≠ q := fun h ↦ by
    rw [h] at hcap; nlinarith [mul_self_nonneg (orient a b q)]
  have hcq' : c ≠ q' := fun h ↦ by
    rw [h] at hcap; nlinarith [mul_self_nonneg (orient a b q')]
  have hor_a_ne : orient q q' a ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hout; exact lt_irrefl 0 hout
  have hor_c_ne : orient q q' c ≠ 0 :=
    orient_ne_zero_of_inAffineGeneralPosition hgen
      (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
      (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hcC)))
      hqq' hcq.symm hcq'.symm
  by_contra hle; push Not at hle
  have hlt : orient q q' a * orient q q' c < 0 :=
    lt_of_le_of_ne hle (mul_ne_zero hor_a_ne hor_c_ne)
  have hden1 : orient q q' a - orient q q' c ≠ 0 := fun h0 ↦ by
    have := sub_eq_zero.mp h0; rw [this] at hlt; nlinarith [mul_self_nonneg (orient q q' c)]
  set α := orient q q' a / (orient q q' a - orient q q' c)
  have hα0 : 0 < α := by
    dsimp only [α]; rcases lt_or_gt_of_ne hor_a_ne with h | h
    · exact div_pos_of_neg_of_neg h (by nlinarith)
    · exact div_pos h (by nlinarith)
  have hα1 : α < 1 := by
    dsimp only [α]; rcases lt_or_gt_of_ne hor_a_ne with h | h
    · rw [div_lt_one_of_neg (by nlinarith)]; nlinarith
    · rw [div_lt_one (by nlinarith)]; nlinarith
  set u : Point := (1 - α) • a + α • c
  have hu_conv : u ∈ convexHull ℝ (C : Set Point) :=
    convex_convexHull ℝ _ (subset_convexHull ℝ _ (Finset.mem_coe.mpr haC))
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr hcC)) (by linarith) hα0.le (by ring)
  have hu_qq' : orient q q' u = 0 := by
    dsimp only [u]; rw [orient_affine_comb]; dsimp only [α]; field_simp [hden1]; ring
  have hu_ab : orient a b u = α * orient a b c := by
    dsimp only [u]; rw [orient_affine_comb, orient_self_left]; ring
  have huq_lt : orient a b u * orient a b q < 0 := by
    rw [hu_ab, mul_assoc]; exact mul_neg_of_pos_of_neg hα0 hcap
  have hor_u_ne : orient a b u ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at huq_lt; exact lt_irrefl 0 huq_lt
  have hden2 : orient a b u - orient a b q ≠ 0 := fun h0 ↦ by
    have := sub_eq_zero.mp h0; rw [this] at huq_lt; nlinarith [mul_self_nonneg (orient a b q)]
  set β := orient a b u / (orient a b u - orient a b q)
  have hβ0 : 0 < β := by
    dsimp only [β]; rcases lt_or_gt_of_ne hor_u_ne with h | h
    · exact div_pos_of_neg_of_neg h (by nlinarith)
    · exact div_pos h (by nlinarith)
  have hβ1 : β < 1 := by
    dsimp only [β]; rcases lt_or_gt_of_ne hor_u_ne with h | h
    · rw [div_lt_one_of_neg (by nlinarith)]; nlinarith
    · rw [div_lt_one (by nlinarith)]; nlinarith
  set z : Point := (1 - β) • u + β • q
  have hz_conv : z ∈ convexHull ℝ (C : Set Point) :=
    convex_convexHull ℝ _ hu_conv hq_in (by linarith) hβ0.le (by ring)
  have hz_ab : orient a b z = 0 := by
    dsimp only [z]; rw [orient_affine_comb]; dsimp only [β]; field_simp [hden2]; ring
  have hz_qq' : orient q q' z = 0 := by
    dsimp only [z]; rw [orient_affine_comb, hu_qq', orient_self_left]; ring
  exact not_orient_zero_both_of_outermost hconv haC hbC hab hout hz_conv hz_ab hz_qq'

/-- If `s(a, b)` is outermost and crosses `s(q'', w)` (`q'' ∈ {q, q'}`, `w ∈ C`), then
`w ∈ outCap C q a b`. -/
theorem mem_outCap_of_segCross_outermost {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C)
    {q q' : Point} (hq_in : q ∈ convexHull ℝ (C : Set Point))
    (hq'_in : q' ∈ convexHull ℝ (C : Set Point))
    (hgen : EuclideanSpace.InAffineGeneralPosition ((insert q (insert q' C) : Finset Point) :
      Set Point))
    {a b q'' w : Point} (haC : a ∈ C) (hbC : b ∈ C) (hwC : w ∈ C)
    (hq'' : q'' = q ∨ q'' = q') (hout : 0 < orient q q' a * orient q q' b)
    (hcr : SegCross s(a, b) s(q'', w)) :
    w ∈ outCap C q a b := by
  have hab : a ≠ b := fun h ↦ by subst h; exact hcr.not_isDiag_left (Sym2.mk_isDiag_iff.mpr rfl)
  have hsame := same_side_of_outermost hconv hq_in hq'_in hgen haC hbC hab hout
  have hlt : orient a b q'' * orient a b w < 0 := ((segCross_mk ..).mp hcr).left_lt
  rw [mem_outCap_iff]
  refine ⟨hwC, ?_⟩
  rcases hq'' with hq'' | hq''
  · rw [hq''] at hlt; linarith
  · rw [hq''] at hlt
    have hq'_ne : orient a b q' ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hlt; linarith
    have hmul : (orient a b q' * orient a b w) * (orient a b q * orient a b q') < 0 :=
      mul_neg_of_neg_of_pos hlt hsame
    have heq : (orient a b q' * orient a b w) * (orient a b q * orient a b q') =
        (orient a b q' * orient a b q') * (orient a b w * orient a b q) := by ring
    rw [heq] at hmul
    exact (mul_neg_iff.mp hmul).resolve_right (fun h ↦ by nlinarith [mul_self_pos.mpr hq'_ne]) |>.2

/-- Cap nesting lemma: if `p, p', u, v ∈ C` with `u ≠ v`, `f(u) < 0` and `f(v) ≤ 0` where
`f(z) = orient p p' z * orient p p' q` (and `orient p p' q ≠ 0`), then every `c ∈ C` with
`orient u v c * orient u v q < 0` satisfies `f(c) < 0`, i.e., `outCap C q u v ⊆ outCap C q p p'`. -/
theorem outCap_subset_of_endpoints_in_cap {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C)
    {q p p' u v : Point} (hq_in : q ∈ convexHull ℝ (C : Set Point))
    (huC : u ∈ C) (hvC : v ∈ C) (huv : u ≠ v)
    (hpq_ne : orient p p' q ≠ 0)
    (hu_neg : orient p p' u * orient p p' q < 0)
    (hv_le : orient p p' v * orient p p' q ≤ 0) :
    outCap C q u v ⊆ outCap C q p p' := by
  have _ := hpq_ne
  intro c hc
  obtain ⟨hcC, hcap_c⟩ := mem_outCap_iff.mp hc
  rw [mem_outCap_iff]
  refine ⟨hcC, ?_⟩
  by_contra hge; push Not at hge
  have hlc : LineCrossSeg (lineThrough u v) s(c, q) :=
    (lineCrossSeg_lineThrough_iff huv c q).mpr hcap_c
  have hcr : SegCross s(u, v) s(c, q) :=
    (segCross_iff_lineCrossSeg_of_chord_in_conv hconv huC hvC huv
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr hcC)) hq_in).mpr hlc
  obtain ⟨α, t, hα0, hα1, ht0, ht1, hm_eq⟩ := ((segCross_mk ..).mp hcr).exists_inter_params
  have h1 := congrArg (fun z ↦ orient p p' z * orient p p' q) hm_eq
  simp only [orient_affine_comb] at h1
  have hLHS : ((1 - α) * orient p p' u + α * orient p p' v) * orient p p' q < 0 := by
    have : ((1 - α) * orient p p' u + α * orient p p' v) * orient p p' q =
        (1 - α) * (orient p p' u * orient p p' q) + α * (orient p p' v * orient p p' q) := by ring
    rw [this]; nlinarith
  have hRHS : 0 < ((1 - t) * orient p p' c + t * orient p p' q) * orient p p' q := by
    have : ((1 - t) * orient p p' c + t * orient p p' q) * orient p p' q =
        (1 - t) * (orient p p' c * orient p p' q) + t * (orient p p' q * orient p p' q) := by ring
    rw [this]; nlinarith [mul_self_pos.mpr hpq_ne]
  linarith

/-- Cap-chord non-crossing lemma for Phase 3: if `s(p, p') ∈ CC` minimizes `outDepth C q` among
outermost segments in crossing-free `CC` that cross `CT`, and `s(q_w, w) ∈ CT` has
`w ∈ outCap C q p p'`, then `s(p, w)` crosses zero segments of `CC.erase s(p, p')`. -/
theorem not_segCross_cap_chord {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C)
    {q q' : Point} (hq_in : q ∈ convexHull ℝ (C : Set Point))
    (hq'_in : q' ∈ convexHull ℝ (C : Set Point)) (hqq' : q ≠ q')
    (hgen : EuclideanSpace.InAffineGeneralPosition ((insert q (insert q' C) : Finset Point) :
      Set Point))
    {CC CT : Multiset (Sym2 Point)} (hvCC : IsValidMultigraph C CC) (hcfCC : CrossingFree CC)
    {p p' q_w w : Point} (hpC : p ∈ C) (hp'C : p' ∈ C) (hpp' : p ≠ p')
    (hs_mem : s(p, p') ∈ CC) (hout : isOutermost q q' s(p, p'))
    (hmin : ∀ r ∈ CC, isOutermost q q' r → (∃ s ∈ CT, SegCross r s) →
      outDepth C q s(p, p') ≤ outDepth C q r)
    (hq_w : q_w = q ∨ q_w = q') (hw_cap : w ∈ outCap C q p p') (hct_w : s(q_w, w) ∈ CT)
    {r : Sym2 Point} (hr : r ∈ CC.erase s(p, p')) :
    ¬ SegCross s(p, w) r := by
  intro hcr_r
  have hrCC : r ∈ CC := Multiset.mem_of_mem_erase hr
  have hno_pp' : ¬ SegCross s(p, p') r := crossingFree_iff.mp hcfCC _ hs_mem _ hrCC
  obtain ⟨hwC, hw_neg⟩ := mem_outCap_iff.mp hw_cap
  have hp_neq : p ≠ q := fun h ↦ by
    rw [isOutermost_mk, h, orient_self_left, zero_mul] at hout; linarith
  have hp'_neq : p' ≠ q := fun h ↦ by
    rw [isOutermost_mk, h, orient_self_left, mul_zero] at hout; linarith
  have hpq_ne : orient p p' q ≠ 0 :=
    orient_ne_zero_of_inAffineGeneralPosition hgen
      (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hpC)))
      (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp'C)))
      (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)) hpp' hp_neq hp'_neq
  induction r using Sym2.ind with | _ u₀ v₀ =>
  have hu₀C : u₀ ∈ C := hvCC.mem_endpoints hrCC (by simp)
  have hv₀C : v₀ ∈ C := hvCC.mem_endpoints hrCC (by simp)
  have huv_contra : ∀ u v : Point, s(u, v) ∈ CC → u ∈ C → v ∈ C →
      SegCross s(p, w) s(u, v) → ¬ SegCross s(p, p') s(u, v) →
      orient p p' u * orient p p' q < 0 → False := by
    intro u v huvCC huC hvC hcr_uv hno_uv hu_neg
    have huv : u ≠ v :=
      fun h ↦ by subst h; exact hcr_uv.not_isDiag_right (Sym2.mk_isDiag_iff.mpr rfl)
    have hv_le : orient p p' v * orient p p' q ≤ 0 := by
      by_contra hv_pos; push Not at hv_pos
      apply hno_uv
      refine (segCross_iff_lineCrossSeg_of_chord_in_conv hconv hpC hp'C hpp'
        (subset_convexHull ℝ _ (Finset.mem_coe.mpr huC))
        (subset_convexHull ℝ _ (Finset.mem_coe.mpr hvC))).mpr ?_
      rw [lineCrossSeg_lineThrough_iff hpp']
      have hmul : (orient p p' u * orient p p' q) * (orient p p' v * orient p p' q) < 0 :=
        mul_neg_of_neg_of_pos hu_neg hv_pos
      have heq : (orient p p' u * orient p p' q) * (orient p p' v * orient p p' q) =
          (orient p p' q * orient p p' q) * (orient p p' u * orient p p' v) := by ring
      rw [heq] at hmul
      exact (mul_neg_iff.mp hmul).resolve_right
        (fun h ↦ by nlinarith [mul_self_pos.mpr hpq_ne]) |>.2
    have hu_out : 0 < orient q q' p * orient q q' u :=
      cap_same_side_of_outermost hconv hq_in hq'_in hqq' hgen hpC hp'C huC hpp' hout hu_neg
    have hv_out : 0 < orient q q' p * orient q q' v := by
      rcases lt_or_eq_of_le hv_le with hv_neg | hv_eq
      · exact cap_same_side_of_outermost hconv hq_in hq'_in hqq' hgen hpC hp'C hvC hpp' hout hv_neg
      · have hor_v0 : orient p p' v = 0 := (mul_eq_zero.mp hv_eq).resolve_right hpq_ne
        have hv_ne_p : v ≠ p := fun h ↦ by
          subst h; exact not_segCross_of_shared_endpoint (p := v) (by simp) (by simp) hcr_uv
        have hv_eq_p' : v = p' := by
          by_contra hv_ne_p'
          exact orient_ne_zero_of_inAffineGeneralPosition hgen
            (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hpC)))
            (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp'C)))
            (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvC)))
            hpp' hv_ne_p.symm (Ne.symm hv_ne_p') hor_v0
        rw [hv_eq_p']; exact hout
    have huv_out : isOutermost q q' s(u, v) := by
      rw [isOutermost_mk]
      have hp_ne0 : orient q q' p ≠ 0 := fun h0 ↦ by
        rw [isOutermost_mk, h0, zero_mul] at hout; linarith
      have hmul := mul_pos hu_out hv_out
      have heq : (orient q q' p * orient q q' u) * (orient q q' p * orient q q' v) =
          (orient q q' p * orient q q' p) * (orient q q' u * orient q q' v) := by ring
      rw [heq] at hmul
      exact (mul_pos_iff.mp hmul).resolve_right
        (fun h ↦ by nlinarith [mul_self_pos.mpr hp_ne0]) |>.2
    have hup_same : 0 < orient u v p * orient u v q := by
      have hu_neq : u ≠ q := fun h ↦ by
        rw [isOutermost_mk, h, orient_self_left, zero_mul] at huv_out; linarith
      have hv_neq : v ≠ q := fun h ↦ by
        rw [isOutermost_mk, h, orient_self_left, mul_zero] at huv_out; linarith
      have hor_q_ne : orient u v q ≠ 0 :=
        orient_ne_zero_of_inAffineGeneralPosition hgen
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huC)))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvC)))
          (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)) huv hu_neq hv_neq
      have hor_p_ne : orient u v p ≠ 0 := fun h0 ↦ by
        have := ((segCross_mk ..).mp hcr_uv).right_lt; rw [h0, zero_mul] at this; linarith
      by_contra hle; push Not at hle
      have hlt : orient u v p * orient u v q < 0 :=
        lt_of_le_of_ne hle (mul_ne_zero hor_p_ne hor_q_ne)
      have hcr_pq : SegCross s(u, v) s(p, q) :=
        (segCross_iff_lineCrossSeg_of_chord_in_conv hconv huC hvC huv
          (subset_convexHull ℝ _ (Finset.mem_coe.mpr hpC)) hq_in).mpr
          ((lineCrossSeg_lineThrough_iff huv p q).mpr hlt)
      obtain ⟨α, t, hα0, hα1, ht0, ht1, hm_eq⟩ := ((segCross_mk ..).mp hcr_pq).exists_inter_params
      have h1 := congrArg (fun z ↦ orient p p' z * orient p p' q) hm_eq
      simp only [orient_affine_comb, orient_self_left, mul_zero, zero_add] at h1
      have hLHS : ((1 - α) * orient p p' u + α * orient p p' v) * orient p p' q < 0 := by
        have : ((1 - α) * orient p p' u + α * orient p p' v) * orient p p' q =
            (1 - α) * (orient p p' u * orient p p' q) + α * (orient p p' v * orient p p' q) := by
          ring
        rw [this]; nlinarith
      have hRHS : 0 < (t * orient p p' q) * orient p p' q := by
        rw [mul_assoc]; exact mul_pos ht0 (mul_self_pos.mpr hpq_ne)
      linarith
    have hcr_w : SegCross s(u, v) s(q_w, w) := by
      have hsame_uv := same_side_of_outermost hconv hq_in hq'_in hgen huC hvC huv huv_out
      have hpw_neg : orient u v p * orient u v w < 0 := ((segCross_mk ..).mp hcr_uv).right_lt
      have hor_p_ne : orient u v p ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hpw_neg; linarith
      have hwq_neg : orient u v w * orient u v q < 0 := by
        have hmul := mul_neg_of_neg_of_pos hpw_neg hup_same
        have heq : (orient u v p * orient u v w) * (orient u v p * orient u v q) =
            (orient u v p * orient u v p) * (orient u v w * orient u v q) := by ring
        rw [heq] at hmul
        exact (mul_neg_iff.mp hmul).resolve_right
          (fun h ↦ by nlinarith [mul_self_pos.mpr hor_p_ne]) |>.2
      have hqw_neg : orient u v q_w * orient u v w < 0 := by
        rcases hq_w with hq_w | hq_w
        · rw [hq_w]; linarith
        · rw [hq_w]
          have hq_ne : orient u v q ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hwq_neg; linarith
          have hmul := mul_neg_of_neg_of_pos hwq_neg hsame_uv
          have heq : (orient u v w * orient u v q) * (orient u v q * orient u v q') =
              (orient u v q * orient u v q) * (orient u v q' * orient u v w) := by ring
          rw [heq] at hmul
          exact (mul_neg_iff.mp hmul).resolve_right
            (fun h ↦ by nlinarith [mul_self_pos.mpr hq_ne]) |>.2
      have hq_w_in : q_w ∈ convexHull ℝ (C : Set Point) := by
        rcases hq_w with rfl | rfl <;> assumption
      exact (segCross_iff_lineCrossSeg_of_chord_in_conv hconv huC hvC huv hq_w_in
        (subset_convexHull ℝ _ (Finset.mem_coe.mpr hwC))).mpr
        ((lineCrossSeg_lineThrough_iff huv q_w w).mpr hqw_neg)
    have hsub : outCap C q u v ⊆ outCap C q p p' :=
      outCap_subset_of_endpoints_in_cap hconv hq_in huC hvC huv hpq_ne hu_neg hv_le
    have hssub : outCap C q u v ⊂ outCap C q p p' :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ by
        have hu_mem : u ∈ outCap C q p p' := mem_outCap_iff.mpr ⟨huC, hu_neg⟩
        rw [← heq, mem_outCap_iff, orient_self_left, zero_mul] at hu_mem
        exact lt_irrefl 0 hu_mem.2⟩
    have hlt_depth : outDepth C q s(u, v) < outDepth C q s(p, p') := Finset.card_lt_card hssub
    have hle_depth := hmin s(u, v) huvCC huv_out ⟨s(q_w, w), hct_w, hcr_w⟩
    omega
  obtain ⟨t, α, ht0, ht1, hα0, hα1, hm_eq⟩ := ((segCross_mk ..).mp hcr_r).exists_inter_params
  have h1 := congrArg (fun z ↦ orient p p' z * orient p p' q) hm_eq
  simp only [orient_affine_comb, orient_self_left, mul_zero, zero_add] at h1
  have hLHS : (t * orient p p' w) * orient p p' q < 0 := by
    rw [mul_assoc]; exact mul_neg_of_pos_of_neg ht0 hw_neg
  have hRHS : (1 - α) * (orient p p' u₀ * orient p p' q) +
      α * (orient p p' v₀ * orient p p' q) < 0 := by
    have : ((1 - α) * orient p p' u₀ + α * orient p p' v₀) * orient p p' q =
        (1 - α) * (orient p p' u₀ * orient p p' q) + α * (orient p p' v₀ * orient p p' q) := by ring
    linarith
  by_cases hu0_neg : orient p p' u₀ * orient p p' q < 0
  · exact huv_contra u₀ v₀ hrCC hu₀C hv₀C hcr_r hno_pp' hu0_neg
  · have hv0_neg : orient p p' v₀ * orient p p' q < 0 := by nlinarith
    rw [Sym2.eq_swap (a := u₀) (b := v₀)] at hrCC hcr_r hno_pp'
    exact huv_contra v₀ u₀ hrCC hv₀C hu₀C hcr_r hno_pp' hv0_neg

/-- Geometric core of Phase 3 Subcase B2: if `s(p, p')` is outermost, `s(p, p')` crosses
`s(q'', p'')` (`q'' ∈ {q, q'}`), `s(q'', p')` crosses `s(q_other, w)` (`q_other` the other point of
`{q, q'}`), and `¬ SegCross s(q'', p'') s(q_other, w)`, then `w ∈ outCap C q p p'` and
`¬ SegCross s(p, p'') s(p', w)`. -/
theorem mem_outCap_and_no_cross_of_flip_ct {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C)
    {q q' : Point} (hq_in : q ∈ convexHull ℝ (C : Set Point))
    (hq'_in : q' ∈ convexHull ℝ (C : Set Point)) (hqq' : q ≠ q')
    (hgen : EuclideanSpace.InAffineGeneralPosition ((insert q (insert q' C) : Finset Point) :
      Set Point))
    {p p' p'' w q'' q_other : Point}
    (hpC : p ∈ C) (hp'C : p' ∈ C) (hp''C : p'' ∈ C) (hwC : w ∈ C)
    (hq_pair : (q'' = q ∧ q_other = q') ∨ (q'' = q' ∧ q_other = q))
    (hout : isOutermost q q' s(p, p'))
    (hcr1 : ProperCross p p' q'' p'')
    (hcr2 : ProperCross q'' p' q_other w)
    (hno : ¬ SegCross s(q'', p'') s(q_other, w)) :
    w ∈ outCap C q p p' ∧ ¬ SegCross s(p, p'') s(p', w) := by
  classical
  have hpp' : p ≠ p' := fun h ↦ by
    subst h; exact ((segCross_mk ..).mpr hcr1).not_isDiag_left (Sym2.mk_isDiag_iff.mpr rfl)
  have hq''_in : q'' ∈ convexHull ℝ (C : Set Point) := by
    rcases hq_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hqo_in : q_other ∈ convexHull ℝ (C : Set Point) := by
    rcases hq_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hq''_mem : q'' ∈ insert q (insert q' C) := by
    rcases hq_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hqo_mem : q_other ∈ insert q (insert q' C) := by
    rcases hq_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hq''_ne_qo : q'' ≠ q_other := by
    rcases hq_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hqq'
    · exact hqq'.symm
  have hp''_cap : p'' ∈ outCap C q p p' :=
    mem_outCap_of_segCross_outermost hconv hq_in hq'_in hgen hpC hp'C hp''C
      (by rcases hq_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp) hout ((segCross_mk ..).mpr hcr1)
  have hout' : 0 < orient q'' q_other p * orient q'' q_other p' := by
    rcases hq_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact hout
    · rw [h1, h2, orient_swap_left q q' p, orient_swap_left q q' p', neg_mul_neg]; exact hout
  have hp''_same : 0 < orient q'' q_other p * orient q'' q_other p'' := by
    have h := cap_same_side_of_outermost hconv hq_in hq'_in hqq' hgen hpC hp'C hp''C hpp' hout
      (mem_outCap_iff.mp hp''_cap).2
    rcases hq_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact h
    · rw [h1, h2, orient_swap_left q q' p, orient_swap_left q q' p'', neg_mul_neg]; exact h
  by_cases hwp'' : w = p''
  · subst hwp''
    exact ⟨hp''_cap, not_segCross_of_shared_endpoint (p := w) (by simp) (by simp)⟩
  have hmain : ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) → 0 < sgn * orient q'' q_other p →
      w ∈ outCap C q p p' ∧ ¬ SegCross s(p, p'') s(p', w) := by
    intro sgn hsgn hp_sgn
    have hsq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> ring
    have hp'_sgn : 0 < sgn * orient q'' q_other p' := by
      have hmul : 0 < (sgn * orient q'' q_other p) * (sgn * orient q'' q_other p') := by
        calc (sgn * orient q'' q_other p) * (sgn * orient q'' q_other p')
            = (sgn * sgn) * (orient q'' q_other p * orient q'' q_other p') := by ring
          _ = orient q'' q_other p * orient q'' q_other p' := by rw [hsq, one_mul]
          _ > 0 := hout'
      exact pos_of_mul_pos_right hmul hp_sgn.le
    have hp''_sgn : 0 < sgn * orient q'' q_other p'' := by
      have hmul : 0 < (sgn * orient q'' q_other p) * (sgn * orient q'' q_other p'') := by
        calc (sgn * orient q'' q_other p) * (sgn * orient q'' q_other p'')
            = (sgn * sgn) * (orient q'' q_other p * orient q'' q_other p'') := by ring
          _ = orient q'' q_other p * orient q'' q_other p'' := by rw [hsq, one_mul]
          _ > 0 := hp''_same
      exact pos_of_mul_pos_right hmul hp_sgn.le
    have hw_sgn : 0 < sgn * orient q'' q_other w :=
      (cot_q_lt_of_properCross hcr2 hp'_sgn).1
    have hq''p'' : q'' ≠ p'' := fun h ↦ by
      subst h; rw [orient_self_left, mul_zero] at hp''_sgn; linarith
    have hp''_ne_qo : p'' ≠ q_other := fun h ↦ by
      subst h; rw [orient_self_right, mul_zero] at hp''_sgn; linarith
    have hp''_ne_p' : p'' ≠ p' := fun h ↦ by
      subst h; exact not_segCross_of_shared_endpoint (p := p'') (by simp) (by simp)
        ((segCross_mk ..).mpr hcr1)
    have hp'_ne_w : p' ≠ w := fun h ↦ by
      subst h; exact not_segCross_of_shared_endpoint (p := p') (by simp) (by simp)
        ((segCross_mk ..).mpr hcr2)
    have hq''_ne_w : q'' ≠ w := fun h ↦ by
      subst h; exact not_segCross_of_shared_endpoint (p := q'') (by simp) (by simp)
        ((segCross_mk ..).mpr hcr2)
    -- `g(z) := -sgn * orient q'' p'' z`: note `g(q_other) > 0`!
    have hg_qo : 0 < -sgn * orient q'' p'' q_other := by
      rw [orient_swap_right q'' q_other p'']; linarith
    obtain ⟨ls, μs, hl0, hl1, hμ0, hμ1, hy_eq⟩ := hcr2.exists_inter_params
    set yStar : Point := (1 - ls) • q'' + ls • p'
    have hyStar_eq : yStar = (1 - μs) • q_other + μs • w := hy_eq
    -- Helper: if `z ∈ openSegment q_other w` satisfies `orient q'' p'' z = 0`, `sgn * orient q''
    -- q_other z > 0`, and `z ∈ convexHull ℝ A` for a finite `A ⊆ convexHull ℝ C` not containing
    -- `p''`,
    -- we get `SegCross s(q'', p'') s(q_other, w)`, contradicting `hno`!
    have hcross_of_zero : ∀ (z : Point) (δ : ℝ) (A : Finset Point),
        0 < δ → δ < 1 → z = (1 - δ) • q_other + δ • w →
        orient q'' p'' z = 0 → 0 < sgn * orient q'' q_other z →
        z ∈ convexHull ℝ (A : Set Point) → q'' ∈ A →
        (∀ x ∈ A, x ∈ convexHull ℝ (C : Set Point)) → (∀ x ∈ A, x ≠ p'') → False := by
      intro z δ A hδ0 hδ1 hz_qw hz_0 hz_sgn hz_A hq''A hA_sub hA_ne
      obtain ⟨t, ht_eq⟩ := exists_affine_param_of_orient_eq_zero hq''p'' hz_0
      have ht_pos : 0 < t := by
        have h1 := congrArg (fun pt ↦ sgn * orient q'' q_other pt) ht_eq
        simp only [orient_affine_comb, orient_self_left, mul_zero, zero_add] at h1
        have h2 : t * (sgn * orient q'' q_other p'') = sgn * orient q'' q_other z := by linarith
        exact pos_of_mul_pos_left (by linarith) hp''_sgn.le
      have ht_lt1 : t < 1 := by
        by_contra hge; push Not at hge
        have hp''_comb : p'' = (1 - 1 / t) • q'' + (1 / t) • z := by
          rw [ht_eq]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [ht_pos.ne']; ring
        have h1t0 : 0 ≤ 1 / t := div_nonneg zero_le_one ht_pos.le
        have h1t1 : 0 ≤ 1 - 1 / t := by
          have : 1 / t ≤ 1 := (div_le_one ht_pos).mpr hge; linarith
        have hp''_A : p'' ∈ convexHull ℝ (A : Set Point) := by
          rw [hp''_comb]
          exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (Finset.mem_coe.mpr hq''A)) hz_A
            h1t1 h1t0 (by ring)
        exact notMem_convexHull_of_subset_convexHull_ne hconv hp''C hA_sub hA_ne hp''_A
      apply hno; rw [segCross_mk]
      exact properCross_of_inter_params ht_pos ht_lt1 hδ0 hδ1 (ht_eq.symm.trans hz_qw)
        (fun h0 ↦ by rw [h0, mul_zero] at hg_qo; linarith)
    have hg_p' : 0 < -sgn * orient q'' p'' p' := by
      have hp'_ne0 : orient q'' p'' p' ≠ 0 := fun h0 ↦ by
        have := hcr1.right_lt; rw [h0, mul_zero] at this; linarith
      by_contra hle; push Not at hle
      have hneg : -sgn * orient q'' p'' p' < 0 := by
        have hsne : -sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
        exact lt_of_le_of_ne hle (mul_ne_zero hsne hp'_ne0)
      have hy_neg : -sgn * orient q'' p'' yStar < 0 := by
        dsimp only [yStar]; rw [orient_affine_comb, orient_self_left]
        nlinarith
      set a1 := -sgn * orient q'' p'' q_other
      set a2 := -sgn * orient q'' p'' yStar
      set α := a1 / (a1 - a2)
      have hden : 0 < a1 - a2 := by linarith
      have hα0 : 0 < α := div_pos hg_qo hden
      have hα1 : α < 1 := (div_lt_one hden).mpr (by linarith)
      set z := (1 - α) • q_other + α • yStar
      have hz_0 : orient q'' p'' z = 0 := by
        have hsne : -sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
        have h1 : -sgn * orient q'' p'' z = (1 - α) * a1 + α * a2 := by
          dsimp only [z, a1, a2]; rw [orient_affine_comb]; ring
        have h2 : (1 - α) * a1 + α * a2 = 0 := by
          dsimp only [α]; field_simp [hden.ne']; ring
        exact (mul_eq_zero.mp (h1.trans h2)).resolve_left hsne
      have hz_sgn : 0 < sgn * orient q'' q_other z := by
        dsimp only [z, yStar]
        rw [orient_affine_comb, orient_self_right, orient_affine_comb, orient_self_left]
        have : sgn * ((1 - α) * 0 + α * ((1 - ls) * 0 + ls * orient q'' q_other p')) =
            α * ls * (sgn * orient q'' q_other p') := by ring
        rw [this]; positivity
      have hz_qw : z = (1 - α * μs) • q_other + (α * μs) • w := by
        dsimp only [z]; rw [hyStar_eq]
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hz_A : z ∈ convexHull ℝ (({q'', q_other, p'} : Finset Point) : Set Point) := by
        have hy_A : yStar ∈ convexHull ℝ (({q'', q_other, p'} : Finset Point) : Set Point) :=
          convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp))
            (subset_convexHull ℝ _ (by simp)) (by linarith) hl0.le (by ring)
        exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp)) hy_A
          (by linarith) hα0.le (by ring)
      exact hcross_of_zero z (α * μs) {q'', q_other, p'} (mul_pos hα0 hμ0)
        ((mul_lt_of_lt_one_right hα0 hμ1).trans hα1) hz_qw hz_0 hz_sgn hz_A (by simp)
        (fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hq''_in
          · exact hqo_in
          · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hp'C))
        (fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hq''p''
          · exact hp''_ne_qo.symm
          · exact hp''_ne_p'.symm)
    have hg_w : 0 < -sgn * orient q'' p'' w := by
      have hw_ne0 : orient q'' p'' w ≠ 0 :=
        orient_ne_zero_of_inAffineGeneralPosition hgen
          (Finset.mem_coe.mpr hq''_mem)
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp''C)))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwC)))
          hq''p'' hq''_ne_w (Ne.symm hwp'')
      by_contra hle; push Not at hle
      have hneg : -sgn * orient q'' p'' w < 0 := by
        have hsne : -sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
        exact lt_of_le_of_ne hle (mul_ne_zero hsne hw_ne0)
      have hy_pos : 0 < -sgn * orient q'' p'' yStar := by
        dsimp only [yStar]; rw [orient_affine_comb, orient_self_left]
        have : -sgn * ((1 - ls) * 0 + ls * orient q'' p'' p') =
            ls * (-sgn * orient q'' p'' p') := by ring
        rw [this]; exact mul_pos hl0 hg_p'
      set a1 := -sgn * orient q'' p'' yStar
      set a2 := -sgn * orient q'' p'' w
      set α := a1 / (a1 - a2)
      have hden : 0 < a1 - a2 := by linarith
      have hα0 : 0 < α := div_pos hy_pos hden
      have hα1 : α < 1 := (div_lt_one hden).mpr (by linarith)
      set z := (1 - α) • yStar + α • w
      have hz_0 : orient q'' p'' z = 0 := by
        have hsne : -sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
        have h1 : -sgn * orient q'' p'' z = (1 - α) * a1 + α * a2 := by
          dsimp only [z, a1, a2]; rw [orient_affine_comb]; ring
        have h2 : (1 - α) * a1 + α * a2 = 0 := by
          dsimp only [α]; field_simp [hden.ne']; ring
        exact (mul_eq_zero.mp (h1.trans h2)).resolve_left hsne
      have hz_sgn : 0 < sgn * orient q'' q_other z := by
        dsimp only [z, yStar]
        rw [orient_affine_comb, orient_affine_comb, orient_self_left]
        have h1 : 0 < (1 - α) * ls * (sgn * orient q'' q_other p') := by
          have : 0 < 1 - α := by linarith
          positivity
        have h2 : 0 < α * (sgn * orient q'' q_other w) := mul_pos hα0 hw_sgn
        linarith
      set δ := (1 - α) * μs + α
      have hδ0 : 0 < δ := add_pos (mul_pos (by linarith) hμ0) hα0
      have hδ1 : δ < 1 := by
        have := mul_lt_of_lt_one_right (show 0 < 1 - α by linarith) hμ1; dsimp only [δ]; linarith
      have hz_qw : z = (1 - δ) • q_other + δ • w := by
        dsimp only [z, δ]; rw [hyStar_eq]
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hz_A : z ∈ convexHull ℝ (({q'', p', w} : Finset Point) : Set Point) := by
        have hy_A : yStar ∈ convexHull ℝ (({q'', p', w} : Finset Point) : Set Point) :=
          convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp))
            (subset_convexHull ℝ _ (by simp)) (by linarith) hl0.le (by ring)
        exact convex_convexHull ℝ _ hy_A (subset_convexHull ℝ _ (by simp))
          (by linarith) hα0.le (by ring)
      exact hcross_of_zero z δ {q'', p', w} hδ0 hδ1 hz_qw hz_0 hz_sgn hz_A (by simp)
        (fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hq''_in
          · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hp'C)
          · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hwC))
        (fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hq''p''
          · exact hp''_ne_p'.symm
          · exact hwp'')
    have hg_p : -sgn * orient q'' p'' p < 0 := by
      have hmul : (-sgn * orient q'' p'' p) * (-sgn * orient q'' p'' p') < 0 := by
        calc (-sgn * orient q'' p'' p) * (-sgn * orient q'' p'' p')
            = (sgn * sgn) * (orient q'' p'' p * orient q'' p'' p') := by ring
          _ = orient q'' p'' p * orient q'' p'' p' := by rw [hsq, one_mul]
          _ < 0 := hcr1.right_lt
      nlinarith
    have hno_cross : ¬ SegCross s(p, p'') s(p', w) := by
      intro hcr_pp
      obtain ⟨α, β, hα0, hα1, hβ0, hβ1, hm_eq⟩ := ((segCross_mk ..).mp hcr_pp).exists_inter_params
      have h1 := congrArg (fun z ↦ -sgn * orient q'' p'' z) hm_eq
      simp only [orient_affine_comb, orient_self_right, mul_zero, add_zero] at h1
      have hLHS : -sgn * ((1 - α) * orient q'' p'' p) < 0 := by
        have : -sgn * ((1 - α) * orient q'' p'' p) = (1 - α) * (-sgn * orient q'' p'' p) := by ring
        rw [this]; exact mul_neg_of_pos_of_neg (by linarith) hg_p
      have hRHS : 0 < -sgn * ((1 - β) * orient q'' p'' p' + β * orient q'' p'' w) := by
        have : -sgn * ((1 - β) * orient q'' p'' p' + β * orient q'' p'' w) =
            (1 - β) * (-sgn * orient q'' p'' p') + β * (-sgn * orient q'' p'' w) := by ring
        rw [this]; linarith [mul_pos (show 0 < 1 - β by linarith) hg_p', mul_pos hβ0 hg_w]
      linarith
    refine ⟨?_, hno_cross⟩
    -- Prove `w ∈ outCap C q p p'` via `△(q'', p', xStar)`!
    rw [mem_outCap_iff]
    refine ⟨hwC, ?_⟩
    have hsame_pp' := same_side_of_outermost hconv hq_in hq'_in hgen hpC hp'C hpp' hout
    -- Show `orient p p' w * orient p p' q'' < 0`!
    suffices hlt_q'' : orient p p' w * orient p p' q'' < 0 by
      rcases hq_pair with ⟨hq1, _⟩ | ⟨hq1, _⟩
      · rw [hq1] at hlt_q''; exact hlt_q''
      · rw [hq1] at hlt_q''
        have hq'_ne : orient p p' q' ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hlt_q''; linarith
        have hmul := mul_neg_of_neg_of_pos hlt_q'' hsame_pp'
        have heq : (orient p p' w * orient p p' q') * (orient p p' q * orient p p' q') =
            (orient p p' q' * orient p p' q') * (orient p p' w * orient p p' q) := by ring
        rw [heq] at hmul
        exact (mul_neg_iff.mp hmul).resolve_right
          (fun h ↦ by nlinarith [mul_self_pos.mpr hq'_ne]) |>.2
    by_contra hge; push Not at hge
    obtain ⟨uStar, tStar, hu0, hu1, ht0, ht1, hx_eq⟩ := hcr1.exists_inter_params
    set xStar : Point := (1 - uStar) • p + uStar • p'
    have hxStar_eq : xStar = (1 - tStar) • q'' + tStar • p'' := hx_eq
    have hxStar_in : xStar ∈ convexHull ℝ (C : Set Point) :=
      convex_convexHull ℝ _ (subset_convexHull ℝ _ (Finset.mem_coe.mpr hpC))
        (subset_convexHull ℝ _ (Finset.mem_coe.mpr hp'C)) (by linarith) hu0.le (by ring)
    have hw_ne_xStar : w ≠ xStar := fun h ↦
      notMem_openSegment_convexHull_of_isInConvexPosition hconv hwC
        (subset_convexHull ℝ _ (Finset.mem_coe.mpr hpC))
        (fun heq ↦ by subst heq; linarith)
        (subset_convexHull ℝ _ ⟨Finset.mem_coe.mpr hp'C, hp'_ne_w⟩)
        ⟨1 - uStar, uStar, by linarith, hu0, by ring, h.symm⟩
    -- Evaluate orientations of `w` in `△(q'', p', xStar)`!
    have htot_sgn : 0 < sgn * orient q'' p' xStar := by
      rw [hxStar_eq, orient_affine_comb, orient_self_left]
      have hswap : orient q'' p' p'' = -orient q'' p'' p' := orient_swap_right q'' p'' p'
      have : sgn * ((1 - tStar) * 0 + tStar * orient q'' p' p'') =
          tStar * (-sgn * orient q'' p'' p') := by rw [hswap]; ring
      rw [this]; exact mul_pos ht0 hg_p'
    have h1_sgn : 0 ≤ sgn * orient p' xStar w := by
      have h_x : ∀ z : Point, orient p' xStar z = -(1 - uStar) * orient p p' z := fun z ↦ by
        rw [orient_cycle z p' xStar]
        dsimp only [xStar]
        rw [orient_affine_comb, orient_self_right, mul_zero, add_zero]
        have hcyc : orient z p' p = -orient p p' z := by simp only [orient_eq]; ring
        rw [hcyc]; ring
      have h_q'' : orient p' xStar q'' = orient q'' p' xStar := by simp only [orient_eq]; ring
      have hq''_pos : 0 < sgn * (-(1 - uStar) * orient p p' q'') := by
        rw [← h_x q'', h_q'']; exact htot_sgn
      have hmul : 0 ≤ (sgn * (-(1 - uStar) * orient p p' q'')) * (sgn * orient p' xStar w) := by
        rw [h_x w]
        have heq : (sgn * (-(1 - uStar) * orient p p' q'')) *
            (sgn * (-(1 - uStar) * orient p p' w)) =
            (sgn * sgn) * ((1 - uStar) ^ 2 * (orient p p' w * orient p p' q'')) := by ring
        rw [heq, hsq, one_mul]
        exact mul_nonneg (sq_nonneg _) hge
      exact nonneg_of_mul_nonneg_right hmul hq''_pos
    have h2_sgn : 0 ≤ sgn * orient xStar q'' w := by
      rw [← orient_cycle xStar q'' w, hxStar_eq, orient_affine_comb]
      have hq0 : orient q'' w q'' = 0 := orient_self_left q'' w
      have hsw : orient q'' w p'' = -orient q'' p'' w := orient_swap_right q'' p'' w
      rw [hq0, hsw]
      have : sgn * ((1 - tStar) * 0 + tStar * -orient q'' p'' w) =
          tStar * (-sgn * orient q'' p'' w) := by ring
      rw [this]; exact (mul_pos ht0 hg_w).le
    have h3_sgn : 0 ≤ sgn * orient q'' p' w := by
      have hqo_neg : sgn * orient q'' p' q_other < 0 := by
        rw [orient_swap_right]; linarith
      have hmul : (sgn * orient q'' p' q_other) * (sgn * orient q'' p' w) < 0 := by
        calc (sgn * orient q'' p' q_other) * (sgn * orient q'' p' w)
            = (sgn * sgn) * (orient q'' p' q_other * orient q'' p' w) := by ring
          _ = orient q'' p' q_other * orient q'' p' w := by rw [hsq, one_mul]
          _ < 0 := hcr2.left_lt
      nlinarith
    have hw_tri : w ∈ convexHull ℝ (({q'', p', xStar} : Finset Point) : Set Point) := by
      have hset : (({q'', p', xStar} : Finset Point) : Set Point) = {q'', p', xStar} := by simp
      rw [hset]
      rcases hsgn with rfl | rfl
      · exact mem_convexHull_triple_of_orient_nonneg (by linarith)
          (by have : orient w p' xStar = orient p' xStar w := by simp only [orient_eq]; ring
              linarith)
          (by have : orient q'' w xStar = orient xStar q'' w := by simp only [orient_eq]; ring
              linarith)
          (by linarith)
      · have hm := mem_convexHull_triple_of_orient_nonneg
          (a := p') (b := q'') (c := xStar) (p := w)
          (by rw [orient_swap_left]; linarith)
          (by have : orient w q'' xStar = -orient xStar q'' w := by simp only [orient_eq]; ring
              linarith)
          (by have : orient p' w xStar = -orient p' xStar w := orient_swap_right ..; linarith)
          (by rw [orient_swap_left]; linarith)
        have hswap_set : ({p', q'', xStar} : Set Point) = {q'', p', xStar} := by
          ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        rwa [hswap_set] at hm
    exact notMem_convexHull_of_subset_convexHull_ne hconv hwC
      (fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hq''_in
        · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hp'C)
        · exact hxStar_in)
      (fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hq''_ne_w
        · exact hp'_ne_w
        · exact hw_ne_xStar.symm)
      hw_tri
  have hor_p_ne : orient q'' q_other p ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hout'; exact lt_irrefl 0 hout'
  rcases lt_or_gt_of_ne hor_p_ne with hneg | hpos
  · exact hmain (-1) (Or.inr rfl) (by linarith)
  · exact hmain 1 (Or.inl rfl) (by linarith)

/-! ### Phase 3: Eliminating All Outermost `CC × CT` Crossings -/

/-- Predicate for a `CT`-segment on `(C, q, q')`. -/
def isCTSeg (C : Finset Point) (q q' : Point) (s : Sym2 Point) : Prop :=
  ∃ q'' c : Point, (q'' = q ∨ q'' = q') ∧ c ∈ C ∧ s = s(q'', c)

/-- Characterization of `isCTSeg`. -/
theorem isCTSeg_iff {C : Finset Point} {q q' : Point} {s : Sym2 Point} :
    isCTSeg C q q' s ↔ ∃ q'' c : Point, (q'' = q ∨ q'' = q') ∧ c ∈ C ∧ s = s(q'', c) :=
  Iff.rfl

/-- Predicate for a `TT`-segment on `(q, q')`. -/
def isTTSeg (q q' : Point) (s : Sym2 Point) : Prop :=
  s = s(q, q')

/-- Characterization of `isTTSeg`. -/
theorem isTTSeg_iff {q q' : Point} {s : Sym2 Point} :
    isTTSeg q q' s ↔ s = s(q, q') :=
  Iff.rfl

/-- Every endpoint of a `CT`-segment lies in `convexHull ℝ C` when `q, q' ∈ convexHull ℝ C`. -/
theorem mem_convexHull_of_isCTSeg {C : Finset Point} {q q' : Point}
    (hq_in : q ∈ convexHull ℝ (C : Set Point)) (hq'_in : q' ∈ convexHull ℝ (C : Set Point))
    {s : Sym2 Point} (hs : isCTSeg C q q' s) {z : Point} (hz : z ∈ s) :
    z ∈ convexHull ℝ (C : Set Point) := by
  obtain ⟨q'', c, hq'', hcC, rfl⟩ := hs
  rcases Sym2.mem_iff.mp hz with rfl | rfl
  · rcases hq'' with rfl | rfl <;> assumption
  · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hcC)



end Papers.arxiv_2307_00853
