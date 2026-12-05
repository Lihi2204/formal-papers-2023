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

public import Papers.arxiv_2307_00853.RemovalTwoInsideHelpers

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.3 (Part 3): Phase 4 Ear-Flip Loop for Theorem 3.5 (`thm:2InsideR`)

This module establishes **Phase 4 (`phase4_ear_loop`)** of **Theorem 3.5 (`thm:2InsideR`)**:
starting from locked outermost `CC`-segments (`Locked`), crossing-free line-crossing `CC`-segments
(`CC_lc`), and `CT`-segments (`CT`), eliminates all crossings inside `CC_lc + CT` without ever
introducing crossings on `Locked` or inside `CC_lc`.

The proof uses a zero-while-loop ear flip: pick a crossing pair in `CC_lc + CT` maximizing
`|orient q q' c|` and breaking ties by minimizing `outDepth C q s(p₁, p₂)` of the upper chord.
Every newly created outermost chord is immediately crossing-free and locked, and the potential
`Phi = (2 * tBound + 1) * (CC_lc.card + centralCount) + chiCross CC_lc CT + chiCross CT CT`
strictly decreases on every flip outcome.
-/

public section

namespace Papers.arxiv_2307_00853

/-! ### Universal Triangle Third-Side Crossing Lemma & Phase 4 Definitions -/

/-- Universal triangle third-side lemma: if a segment `s(x, y)` has neither endpoint in
`convexHull ℝ {u, v, w}`, does not pass through `u` (`orient x y u ≠ 0`), and crosses neither
`s(u, v)` nor `s(u, w)`, then it cannot cross the third side `s(v, w)`. -/
theorem not_segCross_third_side_of_triangle {u v w x y : Point}
    (hx_out : x ∉ convexHull ℝ ({u, v, w} : Set Point))
    (hy_out : y ∉ convexHull ℝ ({u, v, w} : Set Point))
    (hu_ne0 : orient x y u ≠ 0)
    (hno_uv : ¬ SegCross s(u, v) s(x, y))
    (hno_uw : ¬ SegCross s(u, w) s(x, y)) :
    ¬ SegCross s(v, w) s(x, y) := by
  intro hcr_vw
  have hcr : ProperCross v w x y := (segCross_mk ..).mp hcr_vw
  obtain ⟨α, tm, hα0, hα1, htm0, htm1, hm_eq⟩ := hcr.exists_inter_params
  set m : Point := (1 - α) • v + α • w
  have hm_xy : m = (1 - tm) • x + tm • y := hm_eq
  have hm_conv : m ∈ convexHull ℝ ({u, v, w} : Set Point) :=
    convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) (by linarith) hα0.le (by ring)
  have hxy_ne : x ≠ y := fun h ↦ by
    subst h; rw [orient_self_fst] at hu_ne0; exact hu_ne0 rfl
  have hside : ∀ b : Point, b ∈ ({v, w} : Set Point) → orient x y u * orient x y b < 0 →
      ¬ SegCross s(u, b) s(x, y) → False := by
    intro b hb hmul hno_ub
    have hub_ne0 : orient x y b ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hmul; linarith
    have hden : orient x y u - orient x y b ≠ 0 := fun h0 ↦ by
      have := sub_eq_zero.mp h0; rw [this] at hmul; nlinarith [mul_self_nonneg (orient x y b)]
    set β := orient x y u / (orient x y u - orient x y b)
    have hβ0 : 0 < β := by
      dsimp only [β]; rcases lt_or_gt_of_ne hu_ne0 with h | h
      · exact div_pos_of_neg_of_neg h (by nlinarith)
      · exact div_pos h (by nlinarith)
    have hβ1 : β < 1 := by
      dsimp only [β]; rcases lt_or_gt_of_ne hu_ne0 with h | h
      · rw [div_lt_one_of_neg (by nlinarith)]; nlinarith
      · rw [div_lt_one (by nlinarith)]; nlinarith
    set z : Point := (1 - β) • u + β • b
    have hz_conv : z ∈ convexHull ℝ ({u, v, w} : Set Point) :=
      convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by rcases hb with rfl | rfl <;> simp))
        (by linarith) hβ0.le (by ring)
    have hz_or0 : orient x y z = 0 := by
      dsimp only [z]; rw [orient_affine_comb]; dsimp only [β]; field_simp [hden]; ring
    obtain ⟨tz, htz_eq⟩ := exists_affine_param_of_orient_eq_zero hxy_ne hz_or0
    by_cases htz0 : tz ≤ 0
    · apply hx_out
      have hden' : 0 < tm - tz := by linarith
      set r := tm / (tm - tz)
      have hr0 : 0 ≤ r := div_nonneg htm0.le hden'.le
      have hr1 : r ≤ 1 := (div_le_one hden').mpr (by linarith)
      have hx_comb : x = r • z + (1 - r) • m := by
        rw [htz_eq, hm_xy]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        dsimp only [r]; field_simp [hden'.ne']; ring
      rw [hx_comb]
      exact convex_convexHull ℝ _ hz_conv hm_conv hr0 (by linarith) (by ring)
    · push Not at htz0
      by_cases htz1 : tz < 1
      · apply hno_ub; rw [segCross_mk]
        exact (properCross_of_inter_params htz0 htz1 hβ0 hβ1 htz_eq.symm hu_ne0).symm
      · push Not at htz1
        apply hy_out
        have hden' : 0 < tz - tm := by linarith
        set r := (1 - tm) / (tz - tm)
        have hr0 : 0 ≤ r := div_nonneg (by linarith) hden'.le
        have hr1 : r ≤ 1 := (div_le_one hden').mpr (by linarith)
        have hy_comb : y = r • z + (1 - r) • m := by
          rw [htz_eq, hm_xy]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          dsimp only [r]; field_simp [hden'.ne']; ring
        rw [hy_comb]
        exact convex_convexHull ℝ _ hz_conv hm_conv hr0 (by linarith) (by ring)
  have hv_ne0 : orient x y v ≠ 0 := fun h0 ↦ by
    have := hcr.right_lt; rw [h0, zero_mul] at this; linarith
  rcases lt_or_gt_of_ne (mul_ne_zero hu_ne0 hv_ne0) with hneg | hpos
  · exact hside v (Or.inl rfl) hneg hno_uv
  · exact hside w (Or.inr rfl) (by nlinarith [hcr.right_lt, mul_self_pos.mpr hv_ne0]) hno_uw

/-- Vertex-sharing sub-segment crossing lemma: if `c = (1 - u) • a + u • b` (`0 < u < 1`) and
`s(a, z)` crosses `s(b, d)`, then `s(a, z)` crosses `s(c, d)`. -/
theorem segCross_sub_of_shared_vertex {a b c d z : Point} {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) (hc : c = (1 - u) • a + u • b)
    (hcr : SegCross s(b, d) s(a, z)) : SegCross s(c, d) s(a, z) := by
  have hcr' : ProperCross b d a z := (segCross_mk ..).mp hcr
  obtain ⟨β, α, hβ0, hβ1, hα0, hα1, hm_eq⟩ := hcr'.exists_inter_params
  rw [segCross_mk, properCross_iff]
  refine ⟨?_, ?_⟩
  · -- Show `orient c d a * orient c d z < 0`:
    have hcd_a : orient c d a = u * orient b d a := by
      rw [orient_cycle a c d, orient_swap_right a d c, hc, orient_affine_comb, orient_self_left]
      have h1 : orient a d b = -orient b d a := by simp only [orient_eq]; ring
      rw [h1]; ring
    have hcd_b : orient c d b = -(1 - u) * orient b d a := by
      rw [orient_cycle b c d, orient_swap_right b d c, hc, orient_affine_comb, orient_self_left]
      ring
    have hcd_m : orient c d ((1 - β) • b + β • d) = (1 - β) * orient c d b := by
      rw [orient_affine_comb, orient_self_right]; ring
    have hcd_m2 : orient c d ((1 - α) • a + α • z) = (1 - α) * orient c d a + α * orient c d z := by
      rw [orient_affine_comb]
    have hrel : α * orient c d z = -((1 - β) * (1 - u) + (1 - α) * u) * orient b d a := by
      have h1 := hcd_m.symm.trans (congrArg (orient c d) hm_eq |>.trans hcd_m2)
      rw [hcd_a, hcd_b] at h1; linarith
    have hba_ne : orient b d a ≠ 0 := fun h0 ↦ by
      have := hcr'.left_lt; rw [h0, zero_mul] at this; linarith
    have hcoeff : 0 < (1 - β) * (1 - u) + (1 - α) * u :=
      add_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) hu0)
    have hmul : α * (orient c d a * orient c d z) =
        -(u * ((1 - β) * (1 - u) + (1 - α) * u)) * (orient b d a * orient b d a) := by
      rw [hcd_a]; linear_combination u * orient b d a * hrel
    have hneg : α * (orient c d a * orient c d z) < 0 := by
      rw [hmul]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hu0 hcoeff)) (mul_self_pos.mpr hba_ne)
    exact (mul_neg_iff.mp hneg).resolve_right (fun h ↦ by linarith) |>.2
  · -- Show `orient a z c * orient a z d < 0`:
    have haz_c : orient a z c = u * orient a z b := by
      rw [hc, orient_affine_comb, orient_self_left]; ring
    rw [haz_c, mul_assoc]
    exact mul_neg_of_pos_of_neg hu0 hcr'.right_lt

/-- A segment `s(a, b)` crosses `lineThrough q q'` strictly
(`orient q q' a * orient q q' b < 0`). -/
def isLineCrossCC (q q' : Point) (s : Sym2 Point) : Prop :=
  Sym2.lift ⟨fun a b ↦ orient q q' a * orient q q' b < 0,
    fun a b ↦ by dsimp only; exact propext (by rw [mul_comm])⟩ s

/-- Evaluation of `isLineCrossCC` on `s(a, b)`. -/
@[simp]
theorem isLineCrossCC_mk (q q' a b : Point) :
    isLineCrossCC q q' s(a, b) ↔ orient q q' a * orient q q' b < 0 := by
  rfl

/-- Number of central segments in `M` (those crossing `s(q, q')`). -/
noncomputable def centralCount (q q' : Point) (M : Multiset (Sym2 Point)) : ℕ := by
  classical exact (M.filter (fun s ↦ SegCross s s(q, q'))).card

/-- `centralCount` on `0` is `0`. -/
@[simp]
theorem centralCount_zero (q q' : Point) : centralCount q q' 0 = 0 := by
  classical
  simp [centralCount]

/-- `centralCount` expansion on `r ::ₘ R`. -/
theorem centralCount_cons (q q' : Point) (r : Sym2 Point) (R : Multiset (Sym2 Point))
    [Decidable (SegCross r s(q, q'))] :
    centralCount q q' (r ::ₘ R) =
      (if SegCross r s(q, q') then 1 else 0) + centralCount q q' R := by
  classical
  unfold centralCount
  rw [Multiset.filter_cons, Multiset.card_add]
  split_ifs <;> simp

/-- `centralCount q q' M ≤ M.card`. -/
theorem centralCount_le_card (q q' : Point) (M : Multiset (Sym2 Point)) :
    centralCount q q' M ≤ M.card := by
  classical
  exact Multiset.card_le_card (Multiset.filter_le _ _)

/-- Ordered crossing-pair count between two multisets `M₁` and `M₂`. -/
noncomputable def chiCross (M₁ M₂ : Multiset (Sym2 Point)) : ℕ := by
  classical exact (M₁.map (fun r ↦ (M₂.filter (SegCross r)).card)).sum

/-- `chiCross` on `0` on the left is `0`. -/
@[simp]
theorem chiCross_zero_left (M₂ : Multiset (Sym2 Point)) : chiCross 0 M₂ = 0 := by
  classical
  simp [chiCross]

/-- `chiCross` on `0` on the right is `0`. -/
@[simp]
theorem chiCross_zero_right (M₁ : Multiset (Sym2 Point)) : chiCross M₁ 0 = 0 := by
  classical
  unfold chiCross
  induction M₁ using Multiset.induction_on with
  | empty => simp
  | cons r R ih => simp

/-- `chiCross` expansion on `r ::ₘ R` on the left. -/
theorem chiCross_cons_left (r : Sym2 Point) (R M₂ : Multiset (Sym2 Point))
    [DecidablePred (SegCross r)] :
    chiCross (r ::ₘ R) M₂ = (M₂.filter (SegCross r)).card + chiCross R M₂ := by
  classical
  unfold chiCross
  rw [Multiset.map_cons, Multiset.sum_cons]
  congr 1; congr 1
  ext s; simp [Multiset.count_filter]

/-- `chiCross` expansion on `s ::ₘ M₂` on the right. -/
theorem chiCross_cons_right (M₁ : Multiset (Sym2 Point)) (s : Sym2 Point)
    (M₂ : Multiset (Sym2 Point)) [DecidablePred (SegCross s)] :
    chiCross M₁ (s ::ₘ M₂) = (M₁.filter (SegCross s)).card + chiCross M₁ M₂ := by
  classical
  induction M₁ using Multiset.induction_on with
  | empty => simp
  | cons r R ih =>
    rw [chiCross_cons_left, chiCross_cons_left, ih, Multiset.filter_cons, Multiset.filter_cons]
    have hcomm : SegCross r s ↔ SegCross s r := segCross_comm r s
    by_cases h : SegCross r s
    · simp only [h, hcomm.mp h, ↓reduceIte, Multiset.card_add, Multiset.card_singleton]; omega
    · simp only [h, mt hcomm.mpr h, ↓reduceIte, zero_add]; omega

/-- Monotonicity of `chiCross` when every `r ∈ R` has non-increasing crossing count against `M`. -/
theorem chiCross_le_of_forall_card_le {R M₁ M₂ : Multiset (Sym2 Point)}
    (hle : ∀ r ∈ R,
      (@Multiset.filter _ (SegCross r) (Classical.decPred _) M₁).card ≤
        (@Multiset.filter _ (SegCross r) (Classical.decPred _) M₂).card) :
    chiCross R M₁ ≤ chiCross R M₂ := by
  classical
  induction R using Multiset.induction_on with
  | empty => simp
  | cons r R ih =>
    rw [chiCross_cons_left, chiCross_cons_left]
    exact Nat.add_le_add (hle r (Multiset.mem_cons_self _ _))
      (ih (fun s hs ↦ hle s (Multiset.mem_cons_of_mem hs)))

/-- Upper bound `chiCross M₁ M₂ ≤ M₁.card * M₂.card`. -/
theorem chiCross_le_mul (M₁ M₂ : Multiset (Sym2 Point)) :
    chiCross M₁ M₂ ≤ M₁.card * M₂.card := by
  classical
  induction M₁ using Multiset.induction_on with
  | empty => simp
  | cons r R ih =>
    rw [chiCross_cons_left, Multiset.card_cons, Nat.add_mul, Nat.one_mul]
    have h1 : (M₂.filter (SegCross r)).card ≤ M₂.card :=
      Multiset.card_le_card (Multiset.filter_le _ _)
    omega

/-- `chiCross M M = 0` when `CrossingFree M`. -/
theorem chiCross_eq_zero_of_crossingFree {M : Multiset (Sym2 Point)} (hcf : CrossingFree M) :
    chiCross M M = 0 := by
  classical
  have hle : chiCross M M ≤ chiCross M 0 := by
    refine chiCross_le_of_forall_card_le (fun r hr ↦ ?_)
    rw [Multiset.filter_zero, Multiset.card_zero, Nat.le_zero, Multiset.card_eq_zero]
    exact Multiset.filter_eq_nil.mpr (fun s hs ↦ crossingFree_iff.mp hcf r hr s hs)
  rw [chiCross_zero_right] at hle
  omega

/-- Phase 4 potential function. -/
noncomputable def phase4Phi (tBound : ℕ) (q q' : Point)
    (CC_lc CT : Multiset (Sym2 Point)) : ℕ :=
  (2 * tBound + 1) * (CC_lc.card + centralCount q q' CC_lc) +
    chiCross CC_lc CT + chiCross CT CT

/-- Formula characterizing `phase4Phi`. -/
theorem phase4Phi_eq (tBound : ℕ) (q q' : Point) (CC_lc CT : Multiset (Sym2 Point)) :
    phase4Phi tBound q q' CC_lc CT =
      (2 * tBound + 1) * (CC_lc.card + centralCount q q' CC_lc) +
        chiCross CC_lc CT + chiCross CT CT := by
  rfl

/-! ### Phase 4 Ear Chord & Outcome 2B Geometry -/

/-- Upper endpoint of a segment `s ∈ CC_lc + CT` on the `sgn`-positive side of
`lineThrough q q'`. -/
theorem exists_upper_endpoint_of_cross {C : Finset Point}
    {q q' : Point} (hq_notC : q ∉ C) (hq'_notC : q' ∉ C)
    {s : Sym2 Point}
    (hs : (∃ a b : Point, a ∈ C ∧ b ∈ C ∧ isLineCrossCC q q' s(a, b) ∧ s = s(a, b)) ∨
          isCTSeg C q q' s)
    {x y : Point} (hs_eq : s = s(x, y))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (hc_pos : 0 < sgn * orient q q' ((1 - t) • x + t • y)) :
    ∃ x_lo p_hi : Point, s = s(x_lo, p_hi) ∧ p_hi ∈ C ∧
      sgn * orient q q' ((1 - t) • x + t • y) < sgn * orient q q' p_hi ∧
      sgn * orient q q' x_lo ≤ 0 ∧
      (∀ z ∈ s(x_lo, p_hi), z ∈ insert q (insert q' C)) := by
  have hsq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> ring
  set c := (1 - t) • x + t • y
  rw [isCTSeg_iff] at hs
  rcases hs with ⟨a, b, haC, hbC, hlc, rfl⟩ | ⟨q₁, p₁, hq₁, hp₁C, rfl⟩
  · have hor_mul : (sgn * orient q q' a) * (sgn * orient q q' b) < 0 := by
      have : (sgn * orient q q' a) * (sgn * orient q q' b) =
          (sgn * sgn) * (orient q q' a * orient q q' b) := by ring
      rw [this, hsq, one_mul]; exact hlc
    have hc_comb : ∃ u : ℝ, 0 < u ∧ u < 1 ∧ c = (1 - u) • a + u • b := by
      rcases Sym2.eq_iff.mp hs_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨t, ht0, ht1, rfl⟩
      · refine ⟨1 - t, by linarith, by linarith, ?_⟩
        dsimp only [c]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    obtain ⟨u, hu0, hu1, hc_eq⟩ := hc_comb
    have hc_or : sgn * orient q q' c =
        (1 - u) * (sgn * orient q q' a) + u * (sgn * orient q q' b) := by
      rw [hc_eq, orient_affine_comb]; ring
    have ha_ne0 : sgn * orient q q' a ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hor_mul; linarith
    rcases lt_or_gt_of_ne ha_ne0 with ha_neg | ha_pos
    · have hb_pos : 0 < sgn * orient q q' b := by nlinarith
      refine ⟨a, b, rfl, hbC, ?_, ha_neg.le, fun z hz ↦ by
        rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp [haC, hbC]⟩
      have h1 : (1 - u) * (sgn * orient q q' a) < 0 := mul_neg_of_pos_of_neg (by linarith) ha_neg
      have h2 : u * (sgn * orient q q' b) < sgn * orient q q' b := mul_lt_of_lt_one_left hb_pos hu1
      linarith
    · have hb_neg : sgn * orient q q' b < 0 := by nlinarith
      refine ⟨b, a, Sym2.eq_swap, haC, ?_, hb_neg.le, fun z hz ↦ by
        rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp [haC, hbC]⟩
      have h1 : u * (sgn * orient q q' b) < 0 := mul_neg_of_pos_of_neg hu0 hb_neg
      have h2 : (1 - u) * (sgn * orient q q' a) < sgn * orient q q' a :=
        mul_lt_of_lt_one_left ha_pos (by linarith)
      linarith
  · have hq₁0 : orient q q' q₁ = 0 := by
      rcases hq₁ with hq₁ | hq₁ <;> rw [hq₁]
      · exact orient_self_left q q'
      · exact orient_self_right q q'
    have hc_comb : ∃ u : ℝ, 0 < u ∧ u < 1 ∧ c = (1 - u) • q₁ + u • p₁ := by
      rcases Sym2.eq_iff.mp hs_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨t, ht0, ht1, rfl⟩
      · refine ⟨1 - t, by linarith, by linarith, ?_⟩
        dsimp only [c]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    obtain ⟨u, hu0, hu1, hc_eq⟩ := hc_comb
    have hc_or : sgn * orient q q' c = u * (sgn * orient q q' p₁) := by
      rw [hc_eq, orient_affine_comb, hq₁0]; ring
    have hp₁_pos : 0 < sgn * orient q q' p₁ := pos_of_mul_pos_right (by linarith) hu0.le
    have hlt : sgn * orient q q' c < sgn * orient q q' p₁ := by
      rw [hc_or]; exact mul_lt_of_lt_one_left hp₁_pos hu1
    have _ := hq_notC; have _ := hq'_notC
    refine ⟨q₁, p₁, rfl, hp₁C, hlt, by rw [hq₁0, mul_zero], fun z hz ↦ by
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · rcases hq₁ with rfl | rfl <;> simp
      · simp [hp₁C]⟩

/-- **Phase 4 Ear-Chord Non-Crossing Lemma**: If `s₁ = s(x₁, p₁)` and `s₂ = s(x₂, p₂)` in `M`
(where `M = CC_lc + CT`) cross at `c` with `hMax = sgn * orient q q' c > 0`, maximizing
`|orient q q' c|` over all crossings in `M`, and minimizing `outDepth C q s(p₁, p₂)` among ties
at `hMax`, then `s(p₁, p₂)` is outermost and crosses ZERO segments of `M` (and ZERO segments of any
`Locked` multiset that crosses no segment of `M`). -/
theorem not_segCross_ear_chord {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C)
    {q q' : Point} (hq_in : q ∈ convexHull ℝ (C : Set Point))
    (hq'_in : q' ∈ convexHull ℝ (C : Set Point)) (hqq' : q ≠ q')
    (hq_notC : q ∉ C) (hq'_notC : q' ∉ C)
    (hgen : EuclideanSpace.InAffineGeneralPosition ((insert q (insert q' C) : Finset Point) :
      Set Point))
    {M : Multiset (Sym2 Point)}
    (hM_kind : ∀ s ∈ M,
      (∃ a b : Point, a ∈ C ∧ b ∈ C ∧ isLineCrossCC q q' s(a, b) ∧ s = s(a, b)) ∨
      isCTSeg C q q' s)
    {x₁ p₁ x₂ p₂ : Point}
    (hs₁M : s(x₁, p₁) ∈ M) (hs₂M : s(x₂, p₂) ∈ M)
    (hp₁C : p₁ ∈ C) (hp₂C : p₂ ∈ C)
    (hcr12 : ProperCross x₁ p₁ x₂ p₂)
    {t₁ t₂ : ℝ} (ht₁0 : 0 < t₁) (ht₁1 : t₁ < 1) (ht₂0 : 0 < t₂) (ht₂1 : t₂ < 1)
    (hc_eq : (1 - t₁) • x₁ + t₁ • p₁ = (1 - t₂) • x₂ + t₂ • p₂)
    {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (hc_pos : 0 < sgn * orient q q' ((1 - t₁) • x₁ + t₁ • p₁))
    (hp₁_gt : sgn * orient q q' ((1 - t₁) • x₁ + t₁ • p₁) < sgn * orient q q' p₁)
    (hp₂_gt : sgn * orient q q' ((1 - t₁) • x₁ + t₁ • p₁) < sgn * orient q q' p₂)
    (hx₁_le : sgn * orient q q' x₁ ≤ 0)
    (hmax_h : ∀ r₁ ∈ M, ∀ r₂ ∈ M, ∀ a₁ b₁ a₂ b₂ : Point,
      r₁ = s(a₁, b₁) → r₂ = s(a₂, b₂) → ProperCross a₁ b₁ a₂ b₂ →
      ∀ u₁ u₂ : ℝ, 0 < u₁ → u₁ < 1 → 0 < u₂ → u₂ < 1 →
        (1 - u₁) • a₁ + u₁ • b₁ = (1 - u₂) • a₂ + u₂ • b₂ →
        |orient q q' ((1 - u₁) • a₁ + u₁ • b₁)| ≤ sgn * orient q q' ((1 - t₁) • x₁ + t₁ • p₁))
    (hmin_d : ∀ r ∈ M, ∀ x_r p_r : Point, r = s(x_r, p_r) → p_r ∈ C →
      ProperCross x₁ p₁ x_r p_r →
      0 < sgn * orient q q' p_r →
      (∃ u₁ u₂ : ℝ, 0 < u₁ ∧ u₁ < 1 ∧ 0 < u₂ ∧ u₂ < 1 ∧
        (1 - u₁) • x₁ + u₁ • p₁ = (1 - u₂) • x_r + u₂ • p_r ∧
        (1 - u₁) • x₁ + u₁ • p₁ = (1 - t₁) • x₁ + t₁ • p₁) →
      outDepth C q s(p₁, p₂) ≤ outDepth C q s(p₁, p_r)) :
    isOutermost q q' s(p₁, p₂) ∧
    (∀ r ∈ M, ¬ SegCross s(p₁, p₂) r) ∧
    (∀ r : Sym2 Point, (∀ z ∈ r, z ∈ C) → (∀ s ∈ M, ¬ SegCross r s) → ¬ SegCross s(p₁, p₂) r) := by
  classical
  set c : Point := (1 - t₁) • x₁ + t₁ • p₁
  have hsq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> ring
  have hp₁_pos : 0 < sgn * orient q q' p₁ := lt_trans hc_pos hp₁_gt
  have hp₂_pos : 0 < sgn * orient q q' p₂ := lt_trans hc_pos hp₂_gt
  have hout : isOutermost q q' s(p₁, p₂) := by
    rw [isOutermost_mk]
    have hmul := mul_pos hp₁_pos hp₂_pos
    have heq : (sgn * orient q q' p₁) * (sgn * orient q q' p₂) =
        (sgn * sgn) * (orient q q' p₁ * orient q q' p₂) := by ring
    rwa [heq, hsq, one_mul] at hmul
  have hp₁₂ : p₁ ≠ p₂ := fun h ↦ by
    subst h; exact not_segCross_of_shared_endpoint (p := p₁) (by simp) (by simp)
      ((segCross_mk ..).mpr hcr12)
  have hx₁_in : x₁ ∈ convexHull ℝ (C : Set Point) := by
    have hmk1 := hM_kind s(x₁, p₁) hs₁M; rw [isCTSeg_iff] at hmk1
    rcases hmk1 with ⟨a, b, haC, hbC, _, heq⟩ | ⟨q₁, c₁, hq₁, hc₁, heq⟩
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr haC)
      · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hbC)
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hq₁ with rfl | rfl <;> assumption
      · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hc₁)
  have hc_in : c ∈ convexHull ℝ (C : Set Point) :=
    convex_convexHull ℝ _ hx₁_in (subset_convexHull ℝ _ (Finset.mem_coe.mpr hp₁C))
      (by linarith) ht₁0.le (by ring)
  have hc_notC : ∀ w ∈ C, w ≠ c := fun w hwC h ↦ by
    by_cases hwx₁ : w = x₁
    · subst hwx₁
      dsimp only [c] at h
      have h1 : t₁ • (p₁ - w) = 0 := by
        have h2 : (1 - t₁) • w + t₁ • p₁ - w = t₁ • (p₁ - w) := by
          ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [← h2, ← h, sub_self]
      rcases smul_eq_zero.mp h1 with h0 | h0
      · linarith
      · exact ((segCross_mk ..).mpr hcr12).not_isDiag_left
          (Sym2.mk_isDiag_iff.mpr (sub_eq_zero.mp h0).symm)
    · by_cases hwp₁ : w = p₁
      · subst hwp₁
        dsimp only [c] at h
        have h1 : (1 - t₁) • (x₁ - w) = 0 := by
          have h2 : (1 - t₁) • x₁ + t₁ • w - w = (1 - t₁) • (x₁ - w) := by
            ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          rw [← h2, ← h, sub_self]
        rcases smul_eq_zero.mp h1 with h0 | h0
        · linarith
        · exact ((segCross_mk ..).mpr hcr12).not_isDiag_left
            (Sym2.mk_isDiag_iff.mpr (sub_eq_zero.mp h0))
      · exact notMem_openSegment_convexHull_of_isInConvexPosition hconv hwC hx₁_in (Ne.symm hwx₁)
          (subset_convexHull ℝ _ ⟨Finset.mem_coe.mpr hp₁C, Ne.symm hwp₁⟩)
          ⟨1 - t₁, t₁, by linarith, ht₁0, by ring, h.symm⟩
  -- Every point `z ∈ convexHull {c, p₁, p₂}` has `sgn * orient q q' z ≥ sgn * orient q q' c > 0`!
  have htri_ge : ∀ z ∈ convexHull ℝ ({c, p₁, p₂} : Set Point),
      sgn * orient q q' c ≤ sgn * orient q q' z := by
    let S_half : Set Point := {z : Point | sgn * orient q q' c ≤ sgn * orient q q' z}
    have hconv_half : Convex ℝ S_half := by
      intro a ha b hb c₁ c₂ hc₁ hc₂ hsum
      change sgn * orient q q' c ≤ sgn * orient q q' a at ha
      change sgn * orient q q' c ≤ sgn * orient q q' b at hb
      change sgn * orient q q' c ≤ sgn * orient q q' (c₁ • a + c₂ • b)
      rw [orient_comb₂ _ _ _ _ hsum]
      nlinarith
    apply convexHull_min _ hconv_half
    intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    change sgn * orient q q' c ≤ sgn * orient q q' z
    rcases hz with rfl | rfl | rfl
    · exact le_rfl
    · exact hp₁_gt.le
    · exact hp₂_gt.le
  -- Neither endpoint of any segment `s(u, v)` on `insert q (insert q' C)` crossing `s(p₁, p₂)` lies
  -- in `convexHull {c, p₁, p₂}`!
  have hend_out : ∀ w : Point, w ∈ insert q (insert q' C) → w ≠ p₁ → w ≠ p₂ →
      w ∉ convexHull ℝ ({c, p₁, p₂} : Set Point) := by
    intro w hw hwp₁ hwp₂ hmem
    rcases Finset.mem_insert.mp hw with hwq | hw'
    · rw [hwq] at hmem
      have := htri_ge q hmem; rw [orient_self_left, mul_zero] at this; linarith
    · rcases Finset.mem_insert.mp hw' with hwq' | hwC
      · rw [hwq'] at hmem
        have := htri_ge q' hmem; rw [orient_self_right, mul_zero] at this; linarith
      · have hfin : ({c, p₁, p₂} : Set Point) = (({c, p₁, p₂} : Finset Point) : Set Point) := by
          simp
        rw [hfin] at hmem
        exact notMem_convexHull_of_subset_convexHull_ne hconv hwC
          (fun y hy ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl
            · exact hc_in
            · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hp₁C)
            · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hp₂C))
          (fun y hy ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl
            · exact (hc_notC w hwC).symm
            · exact hwp₁.symm
            · exact hwp₂.symm)
          hmem
  -- Core contradiction helper: if `s(u, v)` crosses `s(p₁, p₂)` and has endpoints in `insert q
  -- (insert q' C)`, then EITHER `orient u v c = 0` (with `c ∈ openSegment u v`), OR `s(u, v)`
  -- crosses `s(c, p₁)` or `s(c, p₂)`!
  have hcross_boundary : ∀ u v : Point,
      u ∈ insert q (insert q' C) → v ∈ insert q (insert q' C) →
      SegCross s(p₁, p₂) s(u, v) →
      (orient u v c = 0 ∧ ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ c = (1 - δ) • u + δ • v) ∨
      SegCross s(c, p₁) s(u, v) ∨ SegCross s(c, p₂) s(u, v) := by
    intro u v huP hvP hcr_r
    have hup₁ : u ≠ p₁ := fun h ↦ by
      subst h; exact not_segCross_of_shared_endpoint (p := u) (by simp) (by simp) hcr_r
    have hup₂ : u ≠ p₂ := fun h ↦ by
      subst h; exact not_segCross_of_shared_endpoint (p := u) (by simp) (by simp) hcr_r
    have hvp₁ : v ≠ p₁ := fun h ↦ by
      subst h; exact not_segCross_of_shared_endpoint (p := v) (by simp) (by simp) hcr_r
    have hvp₂ : v ≠ p₂ := fun h ↦ by
      subst h; exact not_segCross_of_shared_endpoint (p := v) (by simp) (by simp) hcr_r
    have hu_out := hend_out u huP hup₁ hup₂
    have hv_out := hend_out v hvP hvp₁ hvp₂
    by_cases hc0 : orient u v c = 0
    · left
      refine ⟨hc0, ?_⟩
      obtain ⟨α, γ, hα0, hα1, hγ0, hγ1, hm_eq⟩ := ((segCross_mk ..).mp hcr_r).exists_inter_params
      set m := (1 - α) • p₁ + α • p₂
      have hm_conv : m ∈ convexHull ℝ ({c, p₁, p₂} : Set Point) :=
        convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp)) (by linarith) hα0.le (by ring)
      have huv_ne : u ≠ v := fun h ↦ by
        subst h; exact hcr_r.not_isDiag_right (Sym2.mk_isDiag_iff.mpr rfl)
      obtain ⟨δ, hδ_eq⟩ := exists_affine_param_of_orient_eq_zero huv_ne hc0
      have hδ0 : 0 < δ := by
        by_contra hle; push Not at hle
        apply hu_out
        have hden : 0 < γ - δ := by linarith
        set r := γ / (γ - δ)
        have hu_comb : u = r • c + (1 - r) • m := by
          rw [hδ_eq, hm_eq]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          dsimp only [r]; field_simp [hden.ne']; ring
        have hle1 : r ≤ 1 := (div_le_one hden).mpr (by linarith)
        rw [hu_comb]
        exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp)) hm_conv
          (div_nonneg hγ0.le hden.le) (by linarith) (by ring)
      have hδ1 : δ < 1 := by
        by_contra hge; push Not at hge
        apply hv_out
        have hden : 0 < δ - γ := by linarith
        set r := (1 - γ) / (δ - γ)
        have hv_comb : v = r • c + (1 - r) • m := by
          rw [hδ_eq, hm_eq]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          dsimp only [r]; field_simp [hden.ne']; ring
        rw [hv_comb]
        exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp)) hm_conv
          (div_nonneg (by linarith) hden.le)
          (by have := (div_le_one hden).mpr (by linarith : 1 - γ ≤ δ - γ); linarith) (by ring)
      exact ⟨δ, hδ0, hδ1, hδ_eq⟩
    · right
      by_contra hboth; push Not at hboth
      exact not_segCross_third_side_of_triangle hu_out hv_out hc0 hboth.1 hboth.2 hcr_r
  -- Crossing `s(c, p₁)` or `s(c, p₂)` implies crossing `s(x₁, p₁)` or `s(x₂, p₂)` at height `>
  -- hMax`!
  have hlift_cp : ∀ (xi pi : Point) (ti : ℝ) (hti0 : 0 < ti) (hti1 : ti < 1)
      (hc_i : c = (1 - ti) • xi + ti • pi) (hpi_gt : sgn * orient q q' c < sgn * orient q q' pi)
      {u v : Point}, SegCross s(c, pi) s(u, v) →
      ProperCross xi pi u v ∧
      ∃ tNew δ : ℝ, 0 < tNew ∧ tNew < 1 ∧ 0 < δ ∧ δ < 1 ∧
        (1 - tNew) • xi + tNew • pi = (1 - δ) • u + δ • v ∧
        sgn * orient q q' c < |orient q q' ((1 - tNew) • xi + tNew • pi)| := by
    intro xi pi ti hti0 hti1 hc_i hpi_gt u v hcr_cp
    obtain ⟨β, δ, hβ0, hβ1, hδ0, hδ1, hy_eq⟩ := ((segCross_mk ..).mp hcr_cp).exists_inter_params
    set tNew := (1 - β) * ti + β
    have htNew0 : 0 < tNew := add_pos (mul_pos (by linarith) hti0) hβ0
    have htNew1 : tNew < 1 := by
      have := mul_lt_of_lt_one_right (show 0 < 1 - β by linarith) hti1; dsimp only [tNew]; linarith
    have hy_xi : (1 - tNew) • xi + tNew • pi = (1 - δ) • u + δ • v := by
      rw [← hy_eq, hc_i]; dsimp only [tNew]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hor_u_ne : orient xi pi u ≠ 0 := fun h0 ↦ by
      have h1 : orient c pi u = (1 - ti) * orient xi pi u := by
        rw [hc_i]; simp only [orient_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [h0, mul_zero] at h1
      have := ((segCross_mk ..).mp hcr_cp).left_lt; rw [h1, zero_mul] at this; linarith
    have hcr_xi : ProperCross xi pi u v :=
      properCross_of_inter_params htNew0 htNew1 hδ0 hδ1 hy_xi hor_u_ne
    have hgt : sgn * orient q q' c < sgn * orient q q' ((1 - tNew) • xi + tNew • pi) := by
      have h_eq : (1 - tNew) • xi + tNew • pi = (1 - β) • c + β • pi := hy_xi.trans hy_eq.symm
      rw [h_eq, orient_affine_comb q q' c pi β]
      have h1 : sgn * ((1 - β) * orient q q' c + β * orient q q' pi) =
          (1 - β) * (sgn * orient q q' c) + β * (sgn * orient q q' pi) := by ring
      rw [h1]; nlinarith
    have habs : |orient q q' ((1 - tNew) • xi + tNew • pi)| =
        sgn * orient q q' ((1 - tNew) • xi + tNew • pi) := by
      rcases hsgn with rfl | rfl
      · simp only [one_mul] at hc_pos hgt ⊢; exact abs_of_pos (lt_trans hc_pos hgt)
      · have hneg : orient q q' ((1 - tNew) • xi + tNew • pi) < 0 := by linarith
        rw [abs_of_neg hneg]; ring
    exact ⟨hcr_xi, tNew, δ, htNew0, htNew1, hδ0, hδ1, hy_xi, by linarith⟩
  -- Passing through `c` while crossing `s(p₁, p₂)` implies `ProperCross x₁ p₁ u v` at `c`!
  have hcross_at_c : ∀ {u v : Point}, SegCross s(p₁, p₂) s(u, v) →
      orient u v c = 0 → ∀ {δ : ℝ}, 0 < δ → δ < 1 → c = (1 - δ) • u + δ • v →
      ProperCross x₁ p₁ u v := by
    intro u v hcr_r hc0 δ hδ0 hδ1 hc_uv
    have hor_u_ne : orient x₁ p₁ u ≠ 0 := by
      intro h0
      have h1 := congrArg (orient x₁ p₁) hc_uv
      have hc_x₁p₁ : orient x₁ p₁ c = 0 := by
        dsimp only [c]; rw [orient_affine_comb, orient_self_left, orient_self_right]; ring
      rw [hc_x₁p₁, orient_affine_comb, h0, mul_zero, zero_add] at h1
      have hv0 : orient x₁ p₁ v = 0 := (mul_eq_zero.mp h1.symm).resolve_left hδ0.ne'
      -- Then `u` and `v` both lie on `lineThrough x₁ p₁`, so `orient u v p₁ = 0`!
      have hx₁p₁_ne : x₁ ≠ p₁ := fun h ↦ by
        subst h; exact ((segCross_mk ..).mpr hcr12).not_isDiag_left (Sym2.mk_isDiag_iff.mpr rfl)
      have hp₁_uv0 : orient u v p₁ = 0 := by
        obtain ⟨tu, rfl⟩ := exists_affine_param_of_orient_eq_zero hx₁p₁_ne h0
        obtain ⟨tv, rfl⟩ := exists_affine_param_of_orient_eq_zero hx₁p₁_ne hv0
        simp only [orient_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have := ((segCross_mk ..).mp hcr_r).right_lt; rw [hp₁_uv0, zero_mul] at this; linarith
    exact properCross_of_inter_params ht₁0 ht₁1 hδ0 hδ1 hc_uv hor_u_ne
  refine ⟨hout, fun r hrM hcr_r ↦ ?_, fun r hrC hnoM hcr_r ↦ ?_⟩
  · -- Part 1: `r ∈ M` cannot cross `s(p₁, p₂)`!
    induction r using Sym2.ind with | _ u v =>
    have huvP : u ∈ insert q (insert q' C) ∧ v ∈ insert q (insert q' C) := by
      have hmkr := hM_kind s(u, v) hrM; rw [isCTSeg_iff] at hmkr
      rcases hmkr with ⟨a, b, haC, hbC, _, heq⟩ | ⟨q₁, c₁, hq₁, hc₁, heq⟩
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact ⟨by simp [haC, hbC], by simp [haC, hbC]⟩
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨by rcases hq₁ with rfl | rfl <;> simp, by simp [hc₁]⟩
        · exact ⟨by simp [hc₁], by rcases hq₁ with rfl | rfl <;> simp⟩
    rcases hcross_boundary u v huvP.1 huvP.2 hcr_r with ⟨hc0, δ, hδ0, hδ1, hc_uv⟩ | hcp1 | hcp2
    · -- `s(u, v)` passes through `c`! Contradicts `hmin_d`!
      have hcr_x₁ := hcross_at_c hcr_r hc0 hδ0 hδ1 hc_uv
      obtain ⟨x_r, p_r, hr_eq, hp_rC, hp_r_gt, hx_r_le, _⟩ :=
        exists_upper_endpoint_of_cross hq_notC hq'_notC (hM_kind s(u, v) hrM) rfl hδ0 hδ1 hsgn
          (by rwa [← hc_uv])
      have hcr_x₁' : ProperCross x₁ p₁ x_r p_r := by
        rcases Sym2.eq_iff.mp hr_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hcr_x₁
        · exact hcr_x₁.swap_right
      have hδ_r : ∃ u₂ : ℝ, 0 < u₂ ∧ u₂ < 1 ∧ c = (1 - u₂) • x_r + u₂ • p_r := by
        rcases Sym2.eq_iff.mp hr_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨δ, hδ0, hδ1, hc_uv⟩
        · refine ⟨1 - δ, by linarith, by linarith, ?_⟩
          rw [hc_uv]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      obtain ⟨u₂, hu₂0, hu₂1, hc_xr⟩ := hδ_r
      have hmin_le := hmin_d s(u, v) hrM x_r p_r hr_eq hp_rC hcr_x₁'
        (lt_trans hc_pos (by rwa [← hc_uv] at hp_r_gt))
        ⟨t₁, u₂, ht₁0, ht₁1, hu₂0, hu₂1, hc_xr, rfl⟩
      -- Show `p_r ∈ outCap C q p₁ p₂`!
      have hcr_r' : ProperCross p₁ p₂ x_r p_r := by
        rw [hr_eq] at hcr_r; exact (segCross_mk ..).mp hcr_r
      have hp_r_cap : p_r ∈ outCap C q p₁ p₂ := by
        rw [mem_outCap_iff]
        refine ⟨hp_rC, ?_⟩
        -- `c` lies on the same side of `lineThrough p₁ p₂` as `q`!
        -- Wait: `x₁` has `sgn * orient q q' x₁ ≤ 0`, while `p₁, p₂` have `> 0`, so `q, q', x₁`
        -- ALL lie on the SAME strict side of `lineThrough p₁ p₂`!
        -- Let's check: `c ∈ openSegment x_r p_r` and `m ∈ openSegment p₁ p₂ ∩ openSegment x_r p_r`
        -- with `sgn * orient q q' m > sgn * orient q q' c ≥ sgn * orient q q' x_r`, so `m` lies
        -- strictly between `c` and `p_r`! Hence `orient p₁ p₂ c * orient p₁ p₂ p_r < 0`!
        -- And `orient p₁ p₂ c` has the SAME sign as `orient p₁ p₂ q` (since `s(p₁, p₂)` is
        -- outermost and `orient q q' c` is strictly between `0` and `orient q q' p₁, p₂`? Wait:
        -- `x₁` has `sgn * orient q q' x₁ ≤ 0`, so `orient p₁ p₂ x₁ * orient p₁ p₂ q > 0`!)
        have hp₁_neq : p₁ ≠ q := fun h ↦ hq_notC (h ▸ hp₁C)
        have hp₂_neq : p₂ ≠ q := fun h ↦ hq_notC (h ▸ hp₂C)
        have hpq_ne : orient p₁ p₂ q ≠ 0 :=
          orient_ne_zero_of_inAffineGeneralPosition hgen
            (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp₁C)))
            (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp₂C)))
            (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)) hp₁₂ hp₁_neq hp₂_neq
        have hx₁_same_q : 0 < orient p₁ p₂ x₁ * orient p₁ p₂ q := by
          have hx₁_ne0 : orient p₁ p₂ x₁ ≠ 0 := fun h0 ↦ by
            have hc_p₁p₂ : orient p₁ p₂ c = (1 - t₁) * orient p₁ p₂ x₁ := by
              dsimp only [c]; rw [orient_affine_comb, orient_self_left]; ring
            rw [h0, mul_zero] at hc_p₁p₂
            have h2 := congrArg (orient p₁ p₂) hc_xr
            rw [hc_p₁p₂, orient_affine_comb] at h2
            -- `orient p₁ p₂ x_r` and `orient p₁ p₂ p_r` have opposite signs, yet `(1-u₂)*a + u₂*b =
            -- 0`
            -- Wait: if `orient p₁ p₂ x₁ = 0`, then `c ∈ lineThrough p₁ p₂`, contradicting
            -- `orient x₁ p₁ p₂ ≠ 0`? Wait: `orient p₁ p₂ x₁ = orient x₁ p₁ p₂`!
            -- And `s(x₁, p₁)` crosses `s(x₂, p₂)`, so `orient x₁ p₁ p₂ ≠ 0`!
            have hsw : orient x₁ p₁ p₂ = orient p₁ p₂ x₁ := by simp only [orient_eq]; ring
            have := hcr12.left_lt; rw [hsw, h0, mul_zero] at this; linarith
          by_contra hle; push Not at hle
          have hlt : orient p₁ p₂ x₁ * orient p₁ p₂ q < 0 :=
            lt_of_le_of_ne hle (mul_ne_zero hx₁_ne0 hpq_ne)
          -- Then `openSegment x₁ q` crosses `lineThrough p₁ p₂` at `z ∈ convexHull ℝ C`, and
          -- wait: `sgn * orient q q' x₁ ≤ 0` and `sgn * orient q q' q = 0`, so
          -- `sgn * orient q q' z ≤ 0`, contradicting `z ∈ openSegment p₁ p₂` (where `> 0`)!
          have hcr_x₁q : SegCross s(p₁, p₂) s(x₁, q) :=
            (segCross_iff_lineCrossSeg_of_chord_in_conv hconv hp₁C hp₂C hp₁₂ hx₁_in hq_in).mpr
              ((lineCrossSeg_lineThrough_iff hp₁₂ x₁ q).mpr hlt)
          obtain ⟨α, β, hα0, hα1, hβ0, hβ1, hz_eq⟩ :=
            ((segCross_mk ..).mp hcr_x₁q).exists_inter_params
          have h1 := congrArg (fun z ↦ sgn * orient q q' z) hz_eq
          simp only [orient_affine_comb, orient_self_left, mul_zero, add_zero] at h1
          have hLHS : 0 < sgn * ((1 - α) * orient q q' p₁ + α * orient q q' p₂) := by
            have : sgn * ((1 - α) * orient q q' p₁ + α * orient q q' p₂) =
                (1 - α) * (sgn * orient q q' p₁) + α * (sgn * orient q q' p₂) := by ring
            rw [this]; linarith [mul_pos (show 0 < 1 - α by linarith) hp₁_pos, mul_pos hα0 hp₂_pos]
          have hRHS : sgn * ((1 - β) * orient q q' x₁) ≤ 0 := by
            have : sgn * ((1 - β) * orient q q' x₁) = (1 - β) * (sgn * orient q q' x₁) := by ring
            rw [this]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hx₁_le
          linarith
        -- Now show `orient p₁ p₂ p_r * orient p₁ p₂ x_r < 0` AND `0 < orient p₁ p₂ x_r * orient p₁
        -- p₂ q`!
        have hx_r_in : x_r ∈ convexHull ℝ (C : Set Point) := by
          have hmkr := hM_kind s(u, v) hrM; rw [isCTSeg_iff] at hmkr
          rcases hmkr with ⟨a, b, haC, hbC, _, heq⟩ | ⟨q₁, c₁, hq₁, hc₁, heq⟩
          · rw [hr_eq] at heq
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr haC)
            · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hbC)
          · rw [hr_eq] at heq
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hq₁ with rfl | rfl <;> assumption
            · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hc₁)
        have hx_r_same_q : 0 < orient p₁ p₂ x_r * orient p₁ p₂ q := by
          have hx_r_ne0 : orient p₁ p₂ x_r ≠ 0 := fun h0 ↦ by
            have := hcr_r'.left_lt; rw [h0, zero_mul] at this; linarith
          by_contra hle; push Not at hle
          have hlt : orient p₁ p₂ x_r * orient p₁ p₂ q < 0 :=
            lt_of_le_of_ne hle (mul_ne_zero hx_r_ne0 hpq_ne)
          have hcr_xrq : SegCross s(p₁, p₂) s(x_r, q) :=
            (segCross_iff_lineCrossSeg_of_chord_in_conv hconv hp₁C hp₂C hp₁₂ hx_r_in hq_in).mpr
              ((lineCrossSeg_lineThrough_iff hp₁₂ x_r q).mpr hlt)
          obtain ⟨α, β, hα0, hα1, hβ0, hβ1, hz_eq⟩ :=
            ((segCross_mk ..).mp hcr_xrq).exists_inter_params
          have h1 := congrArg (fun z ↦ sgn * orient q q' z) hz_eq
          simp only [orient_affine_comb, orient_self_left, mul_zero, add_zero] at h1
          have hLHS : 0 < sgn * ((1 - α) * orient q q' p₁ + α * orient q q' p₂) := by
            have : sgn * ((1 - α) * orient q q' p₁ + α * orient q q' p₂) =
                (1 - α) * (sgn * orient q q' p₁) + α * (sgn * orient q q' p₂) := by ring
            rw [this]; linarith [mul_pos (show 0 < 1 - α by linarith) hp₁_pos, mul_pos hα0 hp₂_pos]
          have hRHS : sgn * ((1 - β) * orient q q' x_r) ≤ 0 := by
            have : sgn * ((1 - β) * orient q q' x_r) = (1 - β) * (sgn * orient q q' x_r) := by ring
            rw [this]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hx_r_le
          linarith
        have hmul := mul_neg_of_neg_of_pos hcr_r'.left_lt hx_r_same_q
        have hx_r_ne0 : orient p₁ p₂ x_r ≠ 0 := fun h0 ↦ by
          have := hcr_r'.left_lt; rw [h0, zero_mul] at this; linarith
        have heq : (orient p₁ p₂ x_r * orient p₁ p₂ p_r) * (orient p₁ p₂ x_r * orient p₁ p₂ q) =
            (orient p₁ p₂ x_r * orient p₁ p₂ x_r) * (orient p₁ p₂ p_r * orient p₁ p₂ q) := by ring
        rw [heq] at hmul
        exact (mul_neg_iff.mp hmul).resolve_right
          (fun h ↦ by nlinarith [mul_self_pos.mpr hx_r_ne0]) |>.2
      have hp₁_ne_pr : p₁ ≠ p_r := fun h ↦ by
        subst h; have := hcr_r'.left_lt; rw [orient_self_left, mul_zero] at this; linarith
      have hpq_ne : orient p₁ p₂ q ≠ 0 :=
        orient_ne_zero_of_inAffineGeneralPosition hgen
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp₁C)))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp₂C)))
          (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)) hp₁₂
          (fun h ↦ hq_notC (h ▸ hp₁C)) (fun h ↦ hq_notC (h ▸ hp₂C))
      have hcap_sub : outCap C q p₁ p_r ⊆ outCap C q p₁ p₂ := by
        rw [← outCap_symm]
        exact outCap_subset_of_endpoints_in_cap hconv hq_in hp_rC hp₁C hp₁_ne_pr.symm hpq_ne
          (mem_outCap_iff.mp hp_r_cap).2 (by rw [orient_self_left, zero_mul])
      have hssub : outCap C q p₁ p_r ⊂ outCap C q p₁ p₂ :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hcap_sub, fun heq ↦ by
          rw [← heq, mem_outCap_iff, orient_self_right, zero_mul] at hp_r_cap
          exact lt_irrefl 0 hp_r_cap.2⟩
      have hlt_d : outDepth C q s(p₁, p_r) < outDepth C q s(p₁, p₂) := by
        rw [outDepth_mk, outDepth_mk]; exact Finset.card_lt_card hssub
      omega
    · -- `s(u, v)` crosses `s(c, p₁)` → height `> hMax`!
      obtain ⟨hcr_1, tNew, δ, htN0, htN1, hδ0, hδ1, hy_eq, hgt⟩ :=
        hlift_cp x₁ p₁ t₁ ht₁0 ht₁1 rfl hp₁_gt hcp1
      have hle := hmax_h s(x₁, p₁) hs₁M s(u, v) hrM x₁ p₁ u v rfl rfl hcr_1
        tNew δ htN0 htN1 hδ0 hδ1 hy_eq
      linarith
    · -- `s(u, v)` crosses `s(c, p₂)` → height `> hMax`!
      obtain ⟨hcr_2, tNew, δ, htN0, htN1, hδ0, hδ1, hy_eq, hgt⟩ :=
        hlift_cp x₂ p₂ t₂ ht₂0 ht₂1 hc_eq hp₂_gt hcp2
      have hle := hmax_h s(x₂, p₂) hs₂M s(u, v) hrM x₂ p₂ u v rfl rfl hcr_2
        tNew δ htN0 htN1 hδ0 hδ1 hy_eq
      linarith
  · -- Part 2: any `CC`-segment `r` crossing no segment of `M` cannot cross `s(p₁, p₂)`!
    induction r using Sym2.ind with | _ u v =>
    have huP : u ∈ insert q (insert q' C) := by simp [hrC u (by simp)]
    have hvP : v ∈ insert q (insert q' C) := by simp [hrC v (by simp)]
    rcases hcross_boundary u v huP hvP hcr_r with ⟨hc0, δ, hδ0, hδ1, hc_uv⟩ | hcp1 | hcp2
    · exact hnoM s(x₁, p₁) hs₁M ((segCross_mk ..).mpr (hcross_at_c hcr_r hc0 hδ0 hδ1 hc_uv)).symm
    · exact hnoM s(x₁,
      p₁) hs₁M ((segCross_mk ..).mpr (hlift_cp x₁ p₁ t₁ ht₁0 ht₁1 rfl hp₁_gt hcp1).1).symm
    · exact hnoM s(x₂,
      p₂) hs₂M ((segCross_mk ..).mpr (hlift_cp x₂ p₂ t₂ ht₂0 ht₂1 hc_eq hp₂_gt hcp2).1).symm

/-- **Outcome 2B Geometry Lemma**: When `s(a, b) ∈ CC_lc` (`sgn * orient q q' a > 0`,
`sgn * orient q q' b < 0`) crosses `s(q₁, p₂) ∈ CT` (`q₁ ∈ {q, q'}`, `sgn * orient q q' p₂ > 0`)
at `c` with `sgn * orient q q' c > 0`, and `s(a, p₂)` crosses zero segments of `CC_r` and `CT_r`:
1. `isLineCrossCC q q' s(b, p₂)` and `SegCross s(b, p₂) s(q, q') → SegCross s(a, b) s(q, q')`.
2. `s(b, p₂)` crosses zero segments of `CC_r`.
3. Every `s ∈ CT_r` crossing `s(q₁, a)` already crosses `s(q₁, p₂)`.
4. Either every `s ∈ CT_r` crossing `s(b, p₂)` already crosses `s(a, b)`, OR
   `SegCross s(a, b) s(q, q') ∧ ¬ SegCross s(b, p₂) s(q, q')` (central becomes peripheral!). -/
theorem phase4_outcome2B_geom {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C)
    {q q' : Point} (hq_in : q ∈ convexHull ℝ (C : Set Point))
    (hq'_in : q' ∈ convexHull ℝ (C : Set Point)) (hqq' : q ≠ q')
    (hq_notC : q ∉ C) (hq'_notC : q' ∉ C)
    (hgen : EuclideanSpace.InAffineGeneralPosition ((insert q (insert q' C) : Finset Point) :
      Set Point))
    {a b q₁ q_other p₂ : Point}
    (haC : a ∈ C) (hbC : b ∈ C) (hp₂C : p₂ ∈ C)
    (hq_pair : (q₁ = q ∧ q_other = q') ∨ (q₁ = q' ∧ q_other = q))
    (hcr : ProperCross a b q₁ p₂)
    {uStar tStar : ℝ} (hu0 : 0 < uStar) (hu1 : uStar < 1) (ht0 : 0 < tStar) (ht1 : tStar < 1)
    (hc_eq : (1 - uStar) • a + uStar • b = (1 - tStar) • q₁ + tStar • p₂)
    {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (ha_pos : 0 < sgn * orient q q' a) (hb_neg : sgn * orient q q' b < 0)
    (hp₂_pos : 0 < sgn * orient q q' p₂)
    (hc_pos : 0 < sgn * orient q q' ((1 - uStar) • a + uStar • b))
    {CC_r CT_r : Multiset (Sym2 Point)}
    (hvCC_r : IsValidMultigraph C CC_r)
    (hno_ab_CC : ∀ r ∈ CC_r, ¬ SegCross s(a, b) r)
    (hno_ear_CC : ∀ r ∈ CC_r, ¬ SegCross s(a, p₂) r)
    (hno_cp₂_CC : ∀ r ∈ CC_r, ¬ SegCross s((1 - uStar) • a + uStar • b, p₂) r)
    (hCT_r : ∀ s ∈ CT_r, isCTSeg C q q' s)
    (hno_ear_CT : ∀ s ∈ CT_r, ¬ SegCross s(a, p₂) s)
    (hno_cp₂_CT : ∀ s ∈ CT_r, ¬ SegCross s((1 - uStar) • a + uStar • b, p₂) s)
    (hno_ca_CT : ∀ s ∈ CT_r, ¬ SegCross s((1 - uStar) • a + uStar • b, a) s) :
    isLineCrossCC q q' s(b, p₂) ∧
    (SegCross s(b, p₂) s(q, q') → SegCross s(a, b) s(q, q')) ∧
    (∀ r ∈ CC_r, ¬ SegCross s(b, p₂) r) ∧
    (∀ s ∈ CT_r, SegCross s(q₁, a) s → SegCross s(q₁, p₂) s) ∧
    ((∀ s ∈ CT_r, SegCross s(b, p₂) s → SegCross s(a, b) s) ∨
      (SegCross s(a, b) s(q, q') ∧ ¬ SegCross s(b, p₂) s(q, q'))) := by
  classical
  have hsq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> ring
  have hq₁_ne_qo : q₁ ≠ q_other := by
    rcases hq_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hqq'; exact hqq'.symm]
  have hq₁_in : q₁ ∈ convexHull ℝ (C : Set Point) := by
    rcases hq_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hq₁_mem : q₁ ∈ insert q (insert q' C) := by
    rcases hq_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hqo_mem : q_other ∈ insert q (insert q' C) := by
    rcases hq_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hqq'_eq : s(q₁, q_other) = s(q, q') := by
    rcases hq_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Sym2.eq_swap]
  have hq₁_0 : orient q q' q₁ = 0 := by
    rcases hq_pair with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
    · exact orient_self_left q q'
    · exact orient_self_right q q'
  have hqo_0 : orient q q' q_other = 0 := by
    rcases hq_pair with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2]
    · exact orient_self_right q q'
    · exact orient_self_left q q'
  have hor_q₁qo_eq : ∀ z : Point, orient q₁ q_other z = 0 ↔ orient q q' z = 0 := fun z ↦ by
    rcases hq_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, orient_swap_left]; constructor <;> intro h <;> linarith
  -- (1) `isLineCrossCC q q' s(b, p₂)`!
  have hlc_bp₂ : isLineCrossCC q q' s(b, p₂) := by
    rw [isLineCrossCC_mk]
    have hmul := mul_neg_of_neg_of_pos hb_neg hp₂_pos
    have heq : (sgn * orient q q' b) * (sgn * orient q q' p₂) =
        (sgn * sgn) * (orient q q' b * orient q q' p₂) := by ring
    rwa [heq, hsq, one_mul] at hmul
  -- Construct `x₁ ∈ openSegment a b ∩ lineThrough q q'` and `x₂ ∈ openSegment p₂ b ∩ lineThrough q
  -- q'`
  -- satisfying `x₁ = (1 - δ) • q₁ + δ • x₂` (`0 < δ < 1`)!
  set oa := sgn * orient q q' a
  set ob := sgn * orient q q' b
  have hden1 : 0 < oa - ob := by linarith
  set α₁ := oa / (oa - ob)
  have hα₁0 : 0 < α₁ := div_pos ha_pos hden1
  have hα₁1 : α₁ < 1 := (div_lt_one hden1).mpr (by linarith)
  set x₁ : Point := (1 - α₁) • a + α₁ • b
  have hx₁_or : orient q q' x₁ = 0 := by
    have hsne : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
    have h1 : sgn * orient q q' x₁ = (1 - α₁) * oa + α₁ * ob := by
      dsimp only [x₁, oa, ob]; rw [orient_affine_comb]; ring
    have h2 : (1 - α₁) * oa + α₁ * ob = 0 := by
      dsimp only [α₁]; field_simp [hden1.ne']; ring
    exact (mul_eq_zero.mp (h1.trans h2)).resolve_left hsne
  have hu_lt_α₁ : uStar < α₁ := by
    have h1 : (1 - uStar) * oa + uStar * ob > 0 := by
      have : (1 - uStar) * oa + uStar * ob = sgn * orient q q' ((1 - uStar) • a + uStar • b) := by
        dsimp only [oa, ob]; rw [orient_affine_comb]; ring
      linarith
    have h2 : (α₁ - uStar) * (oa - ob) = (1 - uStar) * oa + uStar * ob := by
      dsimp only [α₁]; field_simp [hden1.ne']; ring
    have hpos : 0 < (α₁ - uStar) * (oa - ob) := by linarith
    have : 0 < α₁ - uStar := pos_of_mul_pos_left hpos hden1.le
    linarith
  set γ := (α₁ - uStar) / (1 - uStar)
  have hγ0 : 0 < γ := div_pos (by linarith) (by linarith)
  have hγ1 : γ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  set δ := (1 - γ) * tStar + γ
  have hδ0 : 0 < δ := add_pos (mul_pos (by linarith) ht0) hγ0
  have hδ1 : δ < 1 := by
    have := mul_lt_of_lt_one_right (show 0 < 1 - γ by linarith) ht1; dsimp only [δ]; linarith
  set ρ := γ / δ
  have hρ0 : 0 < ρ := div_pos hγ0 hδ0
  have hρ1 : ρ < 1 := (div_lt_one hδ0).mpr (by
    have := mul_pos (show 0 < 1 - γ by linarith) ht0; dsimp only [δ]; linarith)
  set x₂ : Point := (1 - ρ) • p₂ + ρ • b
  have hx₁_eq_comb : x₁ = (1 - δ) • q₁ + δ • x₂ := by
    have hx₁_cb : x₁ = (1 - γ) • ((1 - uStar) • a + uStar • b) + γ • b := by
      dsimp only [x₁, γ]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [(show 1 - uStar ≠ 0 by linarith)]; ring
    rw [hx₁_cb, hc_eq]; dsimp only [x₂, δ, ρ]
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hδ0.ne']; ring
  have hx₂_or : orient q q' x₂ = 0 := by
    have h1 := congrArg (orient q q') hx₁_eq_comb
    rw [hx₁_or, orient_affine_comb, hq₁_0, mul_zero, zero_add] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hδ0.ne'
  obtain ⟨l₁, hl₁_eq⟩ :=
    exists_affine_param_of_orient_eq_zero hq₁_ne_qo ((hor_q₁qo_eq x₁).mpr hx₁_or)
  obtain ⟨l₂, hl₂_eq⟩ :=
    exists_affine_param_of_orient_eq_zero hq₁_ne_qo ((hor_q₁qo_eq x₂).mpr hx₂_or)
  have hl_rel : l₁ = δ * l₂ := by
    have h1 : (1 - l₁) • q₁ + l₁ • q_other = (1 - δ * l₂) • q₁ + (δ * l₂) • q_other := by
      rw [← hl₁_eq, hx₁_eq_comb, hl₂_eq]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have h2 : (l₁ - δ * l₂) • (q_other - q₁) = 0 := by
      ext i
      have hi := congrArg (fun pt : Point ↦ pt i) h1
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.zero_apply] at hi ⊢
      linarith
    rcases smul_eq_zero.mp h2 with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact absurd (sub_eq_zero.mp h0).symm hq₁_ne_qo
  -- Characterize `SegCross s(a, b) s(q, q')` via `l₁ ∈ (0, 1)` and `SegCross s(b, p₂) s(q, q')`
  -- via `l₂ ∈ (0, 1)`!
  have hab_ne : a ≠ b := fun h ↦ by
    subst h; exact ((segCross_mk ..).mpr hcr).not_isDiag_left (Sym2.mk_isDiag_iff.mpr rfl)
  have hbp₂_ne : b ≠ p₂ := fun h ↦ by
    subst h; exact not_segCross_of_shared_endpoint (p :=
      b) (by simp) (by simp) ((segCross_mk ..).mpr hcr)
  have hcent_ab_iff : SegCross s(a, b) s(q, q') ↔ 0 < l₁ ∧ l₁ < 1 := by
    rw [← hqq'_eq, segCross_mk]
    constructor
    · intro hcab
      obtain ⟨α, l, hα0, hα1, hl0, hl1, hm_eq⟩ := hcab.exists_inter_params
      have hm_or : orient q q' ((1 - α) • a + α • b) = 0 := by
        rw [hm_eq, orient_affine_comb, hq₁_0, hqo_0]; ring
      have hα_eq : α = α₁ := by
        have h1 : (1 - α) * oa + α * ob = 0 := by
          have : sgn * orient q q' ((1 - α) • a + α • b) = (1 - α) * oa + α * ob := by
            dsimp only [oa, ob]; rw [orient_affine_comb]; ring
          rw [← this, hm_or, mul_zero]
        have h2 : (α - α₁) * (oa - ob) = 0 := by
          dsimp only [α₁]; field_simp [hden1.ne']; linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hden1.ne')
      have hl_eq : l = l₁ := by
        have h1 : (1 - l) • q₁ + l • q_other = (1 - l₁) • q₁ + l₁ • q_other := by
          rw [← hm_eq, hα_eq, ← hl₁_eq]
        have h2 : (l - l₁) • (q_other - q₁) = 0 := by
          ext i
          have hi := congrArg (fun pt : Point ↦ pt i) h1
          simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            PiLp.zero_apply] at hi ⊢
          linarith
        rcases smul_eq_zero.mp h2 with h0 | h0
        · exact sub_eq_zero.mp h0
        · exact absurd (sub_eq_zero.mp h0).symm hq₁_ne_qo
      rw [← hl_eq]; exact ⟨hl0, hl1⟩
    · rintro ⟨hl0, hl1⟩
      exact properCross_of_inter_params hα₁0 hα₁1 hl0 hl1 hl₁_eq
        (fun h0 ↦ by have := hcr.left_lt; rw [h0, zero_mul] at this; linarith)
  have hcent_bp₂_iff : SegCross s(b, p₂) s(q, q') ↔ 0 < l₂ ∧ l₂ < 1 := by
    rw [← hqq'_eq, Sym2.eq_swap (a := b) (b := p₂), segCross_mk]
    have hne_bp₂_q₁ : orient p₂ b q₁ ≠ 0 :=
      orient_ne_zero_of_inAffineGeneralPosition hgen
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp₂C)))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hbC)))
        (Finset.mem_coe.mpr hq₁_mem) hbp₂_ne.symm
        (fun h ↦ by rcases hq_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hq_notC (h ▸ hp₂C);
          exact hq'_notC (h ▸ hp₂C)])
        (fun h ↦ by rcases hq_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hq_notC (h ▸ hbC);
          exact hq'_notC (h ▸ hbC)])
    constructor
    · intro hcbp
      obtain ⟨r, l, hr0, hr1, hl0, hl1, hm_eq⟩ := hcbp.exists_inter_params
      have hm_or : orient q q' ((1 - r) • p₂ + r • b) = 0 := by
        rw [hm_eq, orient_affine_comb, hq₁_0, hqo_0]; ring
      have hr_eq : r = ρ := by
        have hden2 : 0 < sgn * orient q q' p₂ - ob := by linarith
        have h1 : (1 - r) * (sgn * orient q q' p₂) + r * ob = 0 := by
          have : sgn * orient q q' ((1 - r) • p₂ + r • b) =
              (1 - r) * (sgn * orient q q' p₂) + r * ob := by
            dsimp only [ob]; rw [orient_affine_comb]; ring
          rw [← this, hm_or, mul_zero]
        have h2 : (1 - ρ) * (sgn * orient q q' p₂) + ρ * ob = 0 := by
          have : sgn * orient q q' x₂ = (1 - ρ) * (sgn * orient q q' p₂) + ρ * ob := by
            dsimp only [x₂, ob]; rw [orient_affine_comb]; ring
          rw [← this, hx₂_or, mul_zero]
        have h3 : (r - ρ) * (sgn * orient q q' p₂ - ob) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hden2.ne')
      have hl_eq : l = l₂ := by
        have h1 : (1 - l) • q₁ + l • q_other = (1 - l₂) • q₁ + l₂ • q_other := by
          rw [← hm_eq, hr_eq, ← hl₂_eq]
        have h2 : (l - l₂) • (q_other - q₁) = 0 := by
          ext i
          have hi := congrArg (fun pt : Point ↦ pt i) h1
          simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            PiLp.zero_apply] at hi ⊢
          linarith
        rcases smul_eq_zero.mp h2 with h0 | h0
        · exact sub_eq_zero.mp h0
        · exact absurd (sub_eq_zero.mp h0).symm hq₁_ne_qo
      rw [← hl_eq]; exact ⟨hl0, hl1⟩
    · rintro ⟨hl0, hl1⟩
      exact properCross_of_inter_params hρ0 hρ1 hl0 hl1 hl₂_eq hne_bp₂_q₁
  have hcent_imp : SegCross s(b, p₂) s(q, q') → SegCross s(a, b) s(q, q') := fun h ↦ by
    obtain ⟨hl20, hl21⟩ := hcent_bp₂_iff.mp h
    rw [hcent_ab_iff, hl_rel]
    exact ⟨mul_pos hδ0 hl20, (mul_lt_of_lt_one_right hδ0 hl21).trans hδ1⟩
  -- (2) `s(b, p₂)` crosses 0 segments of `CC_r`!
  have hno_bp₂_CC : ∀ r ∈ CC_r, ¬ SegCross s(b, p₂) r := by
    intro r hr hcr_r
    induction r using Sym2.ind with | _ u v =>
    have huC : u ∈ C := hvCC_r.mem_endpoints hr (by simp)
    have hvC : v ∈ C := hvCC_r.mem_endpoints hr (by simp)
    have huv : u ≠ v := fun h ↦ hvCC_r.not_isDiag hr (Sym2.mk_isDiag_iff.mpr h)
    have hno_ab : ¬ SegCross s(a, b) s(u, v) := hno_ab_CC _ hr
    have hno_ap₂ : ¬ SegCross s(a, p₂) s(u, v) := hno_ear_CC _ hr
    by_cases hua : u = a
    · subst hua
      exact hno_cp₂_CC s(u, v) hr (segCross_sub_of_shared_vertex hu0 hu1 rfl hcr_r)
    by_cases hva : v = a
    · subst hva
      rw [Sym2.eq_swap (a := u) (b := v)] at hcr_r hr
      exact hno_cp₂_CC s(v, u) hr (segCross_sub_of_shared_vertex hu0 hu1 rfl hcr_r)
    have hub : u ≠ b := fun h ↦ by
      subst h; exact not_segCross_of_shared_endpoint (p := u) (by simp) (by simp) hcr_r
    have hup₂ : u ≠ p₂ := fun h ↦ by
      subst h; exact not_segCross_of_shared_endpoint (p := u) (by simp) (by simp) hcr_r
    have hvb : v ≠ b := fun h ↦ by
      subst h; exact not_segCross_of_shared_endpoint (p := v) (by simp) (by simp) hcr_r
    have hvp₂ : v ≠ p₂ := fun h ↦ by
      subst h; exact not_segCross_of_shared_endpoint (p := v) (by simp) (by simp) hcr_r
    have hu_out : u ∉ convexHull ℝ ({a, b, p₂} : Set Point) := by
      have hfin : ({a, b, p₂} : Set Point) = (({a, b, p₂} : Finset Point) : Set Point) := by simp
      rw [hfin]
      exact notMem_convexHull_of_subset_convexHull_ne hconv huC
        (fun z hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;>
            exact subset_convexHull ℝ _ (Finset.mem_coe.mpr ‹_›))
        (fun z hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> exact Ne.symm ‹_›)
    have hv_out : v ∉ convexHull ℝ ({a, b, p₂} : Set Point) := by
      have hfin : ({a, b, p₂} : Set Point) = (({a, b, p₂} : Finset Point) : Set Point) := by simp
      rw [hfin]
      exact notMem_convexHull_of_subset_convexHull_ne hconv hvC
        (fun z hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;>
            exact subset_convexHull ℝ _ (Finset.mem_coe.mpr ‹_›))
        (fun z hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> exact Ne.symm ‹_›)
    have ha_ne0 : orient u v a ≠ 0 :=
      orient_ne_zero_of_inAffineGeneralPosition hgen
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huC)))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvC)))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem haC)))
        huv hua hva
    exact not_segCross_third_side_of_triangle hu_out hv_out ha_ne0 hno_ab hno_ap₂ hcr_r
  -- (3) Every `s ∈ CT_r` crossing `s(q₁, a)` already crosses `s(q₁, p₂)`!
  have hct_q₁a : ∀ s ∈ CT_r, SegCross s(q₁, a) s → SegCross s(q₁, p₂) s := by
    intro s hs hcr_s
    obtain ⟨q_s, w, hqs, hwC, rfl⟩ := isCTSeg_iff.mp (hCT_r s hs)
    by_cases hq_eq : q_s = q₁
    · subst hq_eq; exact absurd hcr_s (not_segCross_of_shared_endpoint (p :=
      q_s) (by simp) (by simp))
    have hq_qo : q_s = q_other := by
      rcases hq_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hqs with rfl | rfl
      · exact absurd rfl hq_eq
      · rfl
      · rfl
      · exact absurd rfl hq_eq
    subst hq_qo
    by_cases hwp₂ : w = p₂
    · subst hwp₂
      exfalso
      have hc_p₂q₁ : (1 - uStar) • a + uStar • b = (1 - (1 - tStar)) • w + (1 - tStar) • q₁ := by
        rw [hc_eq]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [Sym2.eq_swap (a := q_s) (b := w)] at hcr_s hs
      exact hno_ca_CT _ hs (segCross_sub_of_shared_vertex (by linarith) (by linarith) hc_p₂q₁ hcr_s)
    by_contra hno_q₁p₂
    have hwa : w ≠ a := fun h ↦ by
      subst h; exact not_segCross_of_shared_endpoint (p := w) (by simp) (by simp) hcr_s
    have hw_ne_q₁ : w ≠ q₁ := fun h ↦ by
      rcases hq_pair with ⟨rfl, _⟩ | ⟨rfl,
        _⟩ <;> [exact hq_notC (h ▸ hwC); exact hq'_notC (h ▸ hwC)]
    have hq_out : q_s ∉ convexHull ℝ ({p₂, q₁, a} : Set Point) := by
      intro hmem
      have hfin : ({p₂, q₁, a} : Set Point) = (({p₂, q₁, a} : Finset Point) : Set Point) := by simp
      rw [hfin, Finset.mem_convexHull'] at hmem
      obtain ⟨wt, hwt0, hwt1, hwt_comb⟩ := hmem
      set T : Finset Point := {p₂, q₁, a}
      have hlin : ∑ y ∈ T, wt y * (sgn * orient q q' y) = 0 := by
        have h1 := orient_finset_sum q q' T wt hwt1
        rw [hwt_comb, hqo_0] at h1
        calc ∑ y ∈ T, wt y * (sgn * orient q q' y)
            = sgn * ∑ y ∈ T, wt y * orient q q' y := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ ↦ by ring)
          _ = 0 := by rw [← h1, mul_zero]
      have hnonneg : ∀ y ∈ T, 0 ≤ wt y * (sgn * orient q q' y) := fun y hy ↦ by
        have hwy := hwt0 y hy
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact mul_nonneg hwy hp₂_pos.le
        · rw [hq₁_0, mul_zero, mul_zero]
        · exact mul_nonneg hwy ha_pos.le
      have hwt_zero : ∀ y ∈ T, y ≠ q₁ → wt y = 0 := fun y hy hyne ↦ by
        have h0 : wt y * (sgn * orient q q' y) = 0 := by
          have hle := Finset.single_le_sum hnonneg hy; linarith [hnonneg y hy]
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact (mul_eq_zero.mp h0).resolve_right hp₂_pos.ne'
        · exact absurd rfl hyne
        · exact (mul_eq_zero.mp h0).resolve_right ha_pos.ne'
      have hq₁T : q₁ ∈ T := by simp [T]
      have hwtq₁ : wt q₁ = 1 := by
        rw [← hwt1, Finset.sum_eq_single q₁ (fun y hy hyne ↦ hwt_zero y hy hyne)
          (fun h ↦ absurd hq₁T h)]
      have heq : q_s = q₁ := by
        rw [← hwt_comb, Finset.sum_eq_single q₁
          (fun y hy hyne ↦ by rw [hwt_zero y hy hyne, zero_smul])
          (fun h ↦ absurd hq₁T h), hwtq₁, one_smul]
      exact hq_eq heq
    have hw_out : w ∉ convexHull ℝ ({p₂, q₁, a} : Set Point) := by
      have hfin : ({p₂, q₁, a} : Set Point) = (({p₂, q₁, a} : Finset Point) : Set Point) := by simp
      rw [hfin]
      exact notMem_convexHull_of_subset_convexHull_ne hconv hwC
        (fun z hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hp₂C)
          · exact hq₁_in
          · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr haC))
        (fun z hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> exact Ne.symm ‹_›)
    have hq_ne_w : q_s ≠ w := fun h ↦ by
      rcases hqs with rfl | rfl <;> [exact hq_notC (h ▸ hwC); exact hq'_notC (h ▸ hwC)]
    have hq_ne_p₂ : q_s ≠ p₂ := fun h ↦ by
      rcases hqs with rfl | rfl <;> [exact hq_notC (h ▸ hp₂C); exact hq'_notC (h ▸ hp₂C)]
    have hp₂_ne0 : orient q_s w p₂ ≠ 0 :=
      orient_ne_zero_of_inAffineGeneralPosition hgen
        (Finset.mem_coe.mpr hqo_mem)
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwC)))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp₂C)))
        hq_ne_w hq_ne_p₂ hwp₂
    have hno_p₂q₁ : ¬ SegCross s(p₂, q₁) s(q_s, w) := by rwa [Sym2.eq_swap (a := p₂) (b := q₁)]
    have hno_p₂a : ¬ SegCross s(p₂, a) s(q_s, w) := by
      rw [Sym2.eq_swap (a := p₂) (b := a)]; exact hno_ear_CT _ hs
    exact not_segCross_third_side_of_triangle hq_out hw_out hp₂_ne0 hno_p₂q₁ hno_p₂a hcr_s
  -- (4) Either every `s ∈ CT_r` crossing `s(b, p₂)` already crosses `s(a, b)`, OR `q_other ∈
  -- convexHull {a, b, p₂}`, in which case `s(a, b)` is central and `s(b, p₂)` is peripheral!
  refine ⟨hlc_bp₂, hcent_imp, hno_bp₂_CC, hct_q₁a, ?_⟩
  by_cases hqo_tri : q_other ∈ convexHull ℝ ({a, b, p₂} : Set Point)
  · right
    have hfin : ({a, b, p₂} : Set Point) = (({a, b, p₂} : Finset Point) : Set Point) := by simp
    rw [hfin, Finset.mem_convexHull'] at hqo_tri
    obtain ⟨wt, hwt0, hwt1, hwt_comb⟩ := hqo_tri
    set T : Finset Point := {a, b, p₂}
    have hab_ne' : a ≠ b := hab_ne
    have hap₂_ne : a ≠ p₂ := fun h ↦ by
      subst h; exact not_segCross_of_shared_endpoint (p :=
        a) (by simp) (by simp) ((segCross_mk ..).mpr hcr)
    have hbp₂_ne' : b ≠ p₂ := hbp₂_ne
    have hwa0 : 0 ≤ wt a := hwt0 a (by simp [T])
    have hwb0 : 0 ≤ wt b := hwt0 b (by simp [T])
    have hwp0 : 0 ≤ wt p₂ := hwt0 p₂ (by simp [T])
    have hsum3 : wt a + wt b + wt p₂ = 1 := by
      have h1 : T = insert a (insert b {p₂}) := rfl
      rw [h1, Finset.sum_insert (by simp [hab_ne', hap₂_ne]),
        Finset.sum_insert (by simp [hbp₂_ne']), Finset.sum_singleton] at hwt1
      linarith
    have hcomb3 : wt a • a + wt b • b + wt p₂ • p₂ = q_other := by
      have h1 : T = insert a (insert b {p₂}) := rfl
      rw [h1, Finset.sum_insert (by simp [hab_ne', hap₂_ne]),
        Finset.sum_insert (by simp [hbp₂_ne']), Finset.sum_singleton] at hwt_comb
      simpa only [add_assoc] using hwt_comb
    set c₁ := wt a / (1 - α₁)
    set c₂ := wt p₂ / (1 - ρ)
    have hc₁0 : 0 ≤ c₁ := div_nonneg hwa0 (by linarith)
    have hc₂0 : 0 ≤ c₂ := div_nonneg hwp0 (by linarith)
    have hwb_eq : wt b = c₁ * α₁ + c₂ * ρ := by
      have h1 := congrArg (fun z ↦ sgn * orient q q' z) hcomb3
      have hsum_or : orient q q' (wt a • a + wt b • b + wt p₂ • p₂) =
          wt a * orient q q' a + wt b * orient q q' b + wt p₂ * orient q q' p₂ := by
        have hlin := orient_finset_sum q q' T wt hwt1
        have h1' : T = insert a (insert b {p₂}) := rfl
        rw [h1', Finset.sum_insert (by simp [hab_ne', hap₂_ne]),
          Finset.sum_insert (by simp [hbp₂_ne']), Finset.sum_singleton,
          Finset.sum_insert (by simp [hab_ne', hap₂_ne]),
          Finset.sum_insert (by simp [hbp₂_ne']), Finset.sum_singleton] at hlin
        simpa only [add_assoc] using hlin
      rw [hsum_or, hqo_0, mul_zero] at h1
      have ha_ob : (1 - α₁) * oa + α₁ * ob = 0 := by
        have : sgn * orient q q' x₁ = (1 - α₁) * oa + α₁ * ob := by
          dsimp only [x₁, oa, ob]; rw [orient_affine_comb]; ring
        rw [← this, hx₁_or, mul_zero]
      have hp_ob : (1 - ρ) * (sgn * orient q q' p₂) + ρ * ob = 0 := by
        have : sgn * orient q q' x₂ = (1 - ρ) * (sgn * orient q q' p₂) + ρ * ob := by
          dsimp only [x₂, ob]; rw [orient_affine_comb]; ring
        rw [← this, hx₂_or, mul_zero]
      have hmul_b : (wt b - c₁ * α₁ - c₂ * ρ) * ob = 0 := by
        dsimp only [c₁, c₂]
        have hne1 : 1 - α₁ ≠ 0 := by linarith
        have hne2 : 1 - ρ ≠ 0 := by linarith
        have ha_eq : oa = -(α₁ / (1 - α₁)) * ob := by field_simp [hne1]; linarith
        have hp_eq : sgn * orient q q' p₂ = -(ρ / (1 - ρ)) * ob := by field_simp [hne2]; linarith
        have h1' : wt a * oa + wt b * ob + wt p₂ * (sgn * orient q q' p₂) = 0 := by
          dsimp only [oa, ob]; linarith
        rw [ha_eq, hp_eq] at h1'
        field_simp [hne1, hne2] at h1' ⊢
        linarith
      exact sub_eq_zero.mp (by
        have := (mul_eq_zero.mp hmul_b).resolve_right hb_neg.ne; linarith)
    have hc_sum : c₁ + c₂ = 1 := by
      have h1 : c₁ * (1 - α₁) = wt a := div_mul_cancel₀ _ (by linarith)
      have h2 : c₂ * (1 - ρ) = wt p₂ := div_mul_cancel₀ _ (by linarith)
      linarith
    have hqo_comb : q_other = c₁ • x₁ + c₂ • x₂ := by
      rw [← hcomb3, hwb_eq]; dsimp only [x₁, x₂, c₁, c₂]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [(show 1 - α₁ ≠ 0 by linarith), (show 1 - ρ ≠ 0 by linarith)]; ring
    have hl_comb : c₁ * l₁ + c₂ * l₂ = 1 := by
      have h1 : (1 - (c₁ * l₁ + c₂ * l₂)) • q₁ + (c₁ * l₁ + c₂ * l₂) • q_other = q_other := by
        have h2 : c₁ • x₁ + c₂ • x₂ =
            (1 - (c₁ * l₁ + c₂ * l₂)) • q₁ + (c₁ * l₁ + c₂ * l₂) • q_other := by
          rw [hl₁_eq, hl₂_eq]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          linear_combination hc_sum * q₁ i
        rw [← h2, ← hqo_comb]
      have h2 : (1 - (c₁ * l₁ + c₂ * l₂)) • (q₁ - q_other) = 0 := by
        ext i
        have hi := congrArg (fun pt : Point ↦ pt i) h1
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.zero_apply] at hi ⊢
        linarith
      rcases smul_eq_zero.mp h2 with h0 | h0
      · linarith
      · exact absurd (sub_eq_zero.mp h0) hq₁_ne_qo
    have hl₁_ne1 : l₁ ≠ 1 := fun h1 ↦ by
      rw [h1, sub_self, zero_smul, one_smul, zero_add] at hl₁_eq
      have hor0 : orient a b q_other = 0 := by
        rw [← hl₁_eq]; dsimp only [x₁]; rw [orient_affine_comb, orient_self_left, orient_self_right]
        ring
      exact orient_ne_zero_of_inAffineGeneralPosition hgen
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem haC)))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hbC)))
        (Finset.mem_coe.mpr hqo_mem) hab_ne
        (fun h ↦ by rcases hq_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact hq'_notC (h ▸ haC);
          exact hq_notC (h ▸ haC)])
        (fun h ↦ by rcases hq_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact hq'_notC (h ▸ hbC);
          exact hq_notC (h ▸ hbC)]) hor0
    have hl₂_ne1 : l₂ ≠ 1 := fun h1 ↦ by
      rw [h1, sub_self, zero_smul, one_smul, zero_add] at hl₂_eq
      have hor0 : orient p₂ b q_other = 0 := by
        rw [← hl₂_eq]; dsimp only [x₂]; rw [orient_affine_comb, orient_self_left, orient_self_right]
        ring
      exact orient_ne_zero_of_inAffineGeneralPosition hgen
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp₂C)))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hbC)))
        (Finset.mem_coe.mpr hqo_mem) hbp₂_ne.symm
        (fun h ↦ by rcases hq_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact hq'_notC (h ▸ hp₂C);
          exact hq_notC (h ▸ hp₂C)])
        (fun h ↦ by rcases hq_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact hq'_notC (h ▸ hbC);
          exact hq_notC (h ▸ hbC)]) hor0
    have hl₂_pos : 0 < l₂ := by
      by_contra hle; push Not at hle
      have hl₁_le0 : l₁ ≤ 0 := by rw [hl_rel]; exact mul_nonpos_of_nonneg_of_nonpos hδ0.le hle
      have h1 : c₁ * l₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc₁0 hl₁_le0
      have h2 : c₂ * l₂ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc₂0 hle
      linarith
    have hl₁_lt_l₂ : l₁ < l₂ := by rw [hl_rel]; exact mul_lt_of_lt_one_left hl₂_pos hδ1
    have hl₁_lt1 : l₁ < 1 := by
      have h1 : c₂ * l₁ ≤ c₂ * l₂ := mul_le_mul_of_nonneg_left hl₁_lt_l₂.le hc₂0
      have h2 : c₁ * l₁ + c₂ * l₁ = l₁ := by rw [← add_mul, hc_sum, one_mul]
      have : l₁ ≤ 1 := by linarith
      exact lt_of_le_of_ne this hl₁_ne1
    have hl₂_gt1 : 1 < l₂ := by
      have h1 : c₁ * l₁ ≤ c₁ * l₂ := mul_le_mul_of_nonneg_left hl₁_lt_l₂.le hc₁0
      have h2 : c₁ * l₂ + c₂ * l₂ = l₂ := by rw [← add_mul, hc_sum, one_mul]
      have : 1 ≤ l₂ := by linarith
      exact lt_of_le_of_ne this hl₂_ne1.symm
    rw [hcent_ab_iff, hcent_bp₂_iff]
    exact ⟨⟨by rw [hl_rel]; exact mul_pos hδ0 hl₂_pos, hl₁_lt1⟩, fun h ↦ by linarith [h.2]⟩
  · left
    intro s hs hcr_s
    obtain ⟨q_s, w, hqs, hwC, rfl⟩ := isCTSeg_iff.mp (hCT_r s hs)
    by_cases hwa : w = a
    · subst hwa
      exfalso
      rw [Sym2.eq_swap (a := q_s) (b := w)] at hcr_s hs
      exact hno_cp₂_CT _ hs (segCross_sub_of_shared_vertex hu0 hu1 rfl hcr_s)
    by_contra hno_ab
    have hwb : w ≠ b := fun h ↦ by
      subst h; exact not_segCross_of_shared_endpoint (p := w) (by simp) (by simp) hcr_s
    have hwp₂ : w ≠ p₂ := fun h ↦ by
      subst h; exact not_segCross_of_shared_endpoint (p := w) (by simp) (by simp) hcr_s
    have hqs_out : q_s ∉ convexHull ℝ ({a, b, p₂} : Set Point) := by
      rcases hq_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hqs with rfl | rfl
      · -- `q₁ ∉ convexHull {a, b, p₂}` since `orient a b q₁ * orient a b p₂ < 0`!
        intro hmem
        have hfin : ({a, b, p₂} : Set Point) = (({a, b, p₂} : Finset Point) : Set Point) := by simp
        rw [hfin, Finset.mem_convexHull'] at hmem
        obtain ⟨wt, hwt0, hwt1, hwt_comb⟩ := hmem
        have hlin := orient_finset_sum a b {a, b, p₂} wt hwt1
        rw [hwt_comb] at hlin
        have hsum_eq : ∑ y ∈ ({a, b, p₂} : Finset Point), wt y * orient a b y =
            wt p₂ * orient a b p₂ := by
          rw [Finset.sum_insert (by simp [hab_ne, show a ≠ p₂ from fun h ↦ by
              subst h; exact not_segCross_of_shared_endpoint (p := a) (by simp) (by simp)
                ((segCross_mk ..).mpr hcr)]),
            Finset.sum_insert (by simp [hbp₂_ne]), Finset.sum_singleton,
            orient_self_left, orient_self_right, mul_zero, mul_zero, zero_add, zero_add]
        rw [hsum_eq] at hlin
        have hmul : orient a b q_s * orient a b p₂ = wt p₂ * (orient a b p₂ * orient a b p₂) := by
          rw [hlin]; ring
        have hnonneg : 0 ≤ orient a b q_s * orient a b p₂ := by
          rw [hmul]; exact mul_nonneg (hwt0 p₂ (by simp)) (mul_self_nonneg _)
        linarith [hcr.left_lt]
      · exact hqo_tri
      · exact hqo_tri
      · intro hmem
        have hfin : ({a, b, p₂} : Set Point) = (({a, b, p₂} : Finset Point) : Set Point) := by simp
        rw [hfin, Finset.mem_convexHull'] at hmem
        obtain ⟨wt, hwt0, hwt1, hwt_comb⟩ := hmem
        have hlin := orient_finset_sum a b {a, b, p₂} wt hwt1
        rw [hwt_comb] at hlin
        have hsum_eq : ∑ y ∈ ({a, b, p₂} : Finset Point), wt y * orient a b y =
            wt p₂ * orient a b p₂ := by
          rw [Finset.sum_insert (by simp [hab_ne, show a ≠ p₂ from fun h ↦ by
              subst h; exact not_segCross_of_shared_endpoint (p := a) (by simp) (by simp)
                ((segCross_mk ..).mpr hcr)]),
            Finset.sum_insert (by simp [hbp₂_ne]), Finset.sum_singleton,
            orient_self_left, orient_self_right, mul_zero, mul_zero, zero_add, zero_add]
        rw [hsum_eq] at hlin
        have hmul : orient a b q_s * orient a b p₂ = wt p₂ * (orient a b p₂ * orient a b p₂) := by
          rw [hlin]; ring
        have hnonneg : 0 ≤ orient a b q_s * orient a b p₂ := by
          rw [hmul]; exact mul_nonneg (hwt0 p₂ (by simp)) (mul_self_nonneg _)
        linarith [hcr.left_lt]
    have hw_out : w ∉ convexHull ℝ ({a, b, p₂} : Set Point) := by
      have hfin : ({a, b, p₂} : Set Point) = (({a, b, p₂} : Finset Point) : Set Point) := by simp
      rw [hfin]
      exact notMem_convexHull_of_subset_convexHull_ne hconv hwC
        (fun z hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;>
            exact subset_convexHull ℝ _ (Finset.mem_coe.mpr ‹_›))
        (fun z hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> exact Ne.symm ‹_›)
    have hqs_mem : q_s ∈ insert q (insert q' C) := by rcases hqs with rfl | rfl <;> simp
    have hqs_ne_w : q_s ≠ w := fun h ↦ by
      rcases hqs with rfl | rfl <;> [exact hq_notC (h ▸ hwC); exact hq'_notC (h ▸ hwC)]
    have hqs_ne_a : q_s ≠ a := fun h ↦ by
      rcases hqs with rfl | rfl <;> [exact hq_notC (h ▸ haC); exact hq'_notC (h ▸ haC)]
    have ha_ne0 : orient q_s w a ≠ 0 :=
      orient_ne_zero_of_inAffineGeneralPosition hgen
        (Finset.mem_coe.mpr hqs_mem)
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwC)))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem haC)))
        hqs_ne_w hqs_ne_a hwa
    exact not_segCross_third_side_of_triangle hqs_out hw_out ha_ne0 hno_ab (hno_ear_CT _ hs) hcr_s

end Papers.arxiv_2307_00853
