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

public import Papers.arxiv_2307_00853.ConvexOrder

import Papers.arxiv_2307_00853.InsertionChoice
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Removal Choice in Convex Position (Section 3.1) and Convex Flip Safety

This file formalizes **Theorem 3.1 (`thm:convexR`)** of da Fonseca–Gerard–Rivier
(`arXiv:2307.00853`), together with shared geometric helper lemmas used across Sections 3 and 4:

* `notMem_interior_convexHull_of_forall_inner_ge` and `notMem_interior_quad_left`;
* `lineCrossSeg_lineThrough_iff_segCross_of_convex`: for points in convex position, a chord
  crosses `lineThrough p₁ p₂` iff it crosses `s(p₁, p₂)`;
* `not_segCross_flip_q_cc`: universal safety of `q`-incident segments under `q × CC` flips;
* **Theorem 3.1 (`thm:convexR`)**: `O(n log |C|) = O(n log n)` untangle sequence using only
  removal choice via the crossing-depth potential `δ_×`.

## Main results

* `Papers.arxiv_2307_00853.notMem_interior_convexHull_of_forall_inner_ge`
* `Papers.arxiv_2307_00853.notMem_interior_quad_left`
* `Papers.arxiv_2307_00853.lineCrossSeg_lineThrough_iff_segCross_of_convex`
* `Papers.arxiv_2307_00853.not_segCross_flip_q_cc`
* `Papers.arxiv_2307_00853.thm_convexR` (Theorem 3.1 / `thm:convexR`)
* `Papers.arxiv_2307_00853.thm_convexR_nlogn` (Theorem 3.1 / `thm:convexR`, `O(n log n)`)
* `Papers.arxiv_2307_00853.isConvexUntangleBoundR_nlogn`
-/

public section

namespace Papers.arxiv_2307_00853

open scoped RealInnerProductSpace

/-! ### Convex Geometry Helpers -/

/-- If a nonzero normal `v` satisfies `inner ℝ v x ≥ inner ℝ v a` for every `x ∈ S`, then `a`
cannot lie in the topological interior of `convexHull ℝ S`. -/
theorem notMem_interior_convexHull_of_forall_inner_ge {S : Set Point} {v a : Point}
    (hv : v ≠ 0) (hge : ∀ x ∈ S, inner ℝ v a ≤ inner ℝ v x) :
    a ∉ interior (convexHull ℝ S) := by
  intro ha
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior a ha
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let x : Point := a - (ε / (2 * ‖v‖)) • v
  have hx_ball : x ∈ Metric.ball a ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : x - a = -(ε / (2 * ‖v‖)) • v := by
      dsimp only [x]; abel_nf; simp [neg_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hε (by positivity))]
    calc (ε / (2 * ‖v‖)) * ‖v‖ = ε / 2 := by field_simp [hnorm.ne']
      _ < ε := by linarith
  have hx_hull : x ∈ convexHull ℝ S := interior_subset (hball hx_ball)
  have hx_ge : inner ℝ v a ≤ inner ℝ v x := inner_ge_of_mem_convexHull hge hx_hull
  have hvv : 0 < inner ℝ v v := by
    rw [real_inner_self_eq_norm_sq]; positivity
  have hx_val : inner ℝ v x = inner ℝ v a - (ε / (2 * ‖v‖)) * inner ℝ v v := by
    dsimp only [x]
    rw [inner_sub_right, real_inner_smul_right]
  have hpos : 0 < (ε / (2 * ‖v‖)) * inner ℝ v v := mul_pos (div_pos hε (by positivity)) hvv
  linarith

/-- Any vertex of a strictly crossing quadrilateral lies outside the interior of its convex hull. -/
theorem notMem_interior_quad_left {a b c d : Point} (hcr : ProperCross a b c d) :
    a ∉ interior (convexHull ℝ ({a, b, c, d} : Set Point)) := by
  have hac_ne : a ≠ c := fun h ↦ by
    subst h; have := hcr.left_lt; rw [orient_self_left, zero_mul] at this; exact lt_irrefl 0 this
  have hor_ne : orient a b c ≠ 0 := fun h0 ↦ by
    have := hcr.left_lt; rw [h0, zero_mul] at this; exact lt_irrefl 0 this
  rcases lt_or_gt_of_ne hor_ne with hneg | hpos
  · have hquad := hcr.swap_right.quad_orients_of_pos (by have := hcr.left_lt; nlinarith)
    have hacb : 0 < orient a c b := by rw [orient_swap_right]; linarith
    have hacd : 0 < orient a c d := by
      have heq : orient a c d = -orient d c a := by simp only [orient_eq]; ring
      linarith [hquad.2.1]
    refine notMem_interior_convexHull_of_forall_inner_ge (edgeNormal_ne_zero hac_ne)
      (fun x hx ↦ ?_)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    have h1 := inner_edgeNormal a c x
    rcases hx with rfl | rfl | rfl | rfl
    · exact le_rfl
    · linarith
    · rw [orient_self_right] at h1; linarith
    · linarith
  · have hquad := hcr.quad_orients_of_pos hpos
    have hacb : orient a c b < 0 := by rw [orient_swap_right]; linarith
    have hacd : orient a c d < 0 := by
      have heq : orient a c d = orient c d a := by simp only [orient_eq]; ring
      linarith [hquad.2.1]
    refine notMem_interior_convexHull_of_forall_inner_ge (v := -edgeNormal a c)
      (neg_ne_zero.mpr (edgeNormal_ne_zero hac_ne)) (fun x hx ↦ ?_)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    have h1 := inner_edgeNormal a c x
    rw [inner_neg_left, inner_neg_left]
    rcases hx with rfl | rfl | rfl | rfl
    · exact le_rfl
    · linarith
    · rw [orient_self_right] at h1; linarith
    · linarith

/-- For four points `p₁, p₂, u, v` in a convex-position set `C` in general position, the line
through `p₁, p₂` crosses `s(u, v)` if and only if the segments `s(p₁, p₂)` and `s(u, v)` cross. -/
theorem lineCrossSeg_lineThrough_iff_segCross_of_convex {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C)
    (hgen : EuclideanSpace.InAffineGeneralPosition (C : Set Point))
    {p₁ p₂ u v : Point} (hp₁ : p₁ ∈ C) (hp₂ : p₂ ∈ C) (hu : u ∈ C) (hv : v ∈ C)
    (hp₁₂ : p₁ ≠ p₂) :
    LineCrossSeg (lineThrough p₁ p₂) s(u, v) ↔ SegCross s(p₁, p₂) s(u, v) := by
  constructor
  · intro hlc
    rw [lineCrossSeg_lineThrough_iff hp₁₂] at hlc
    obtain ⟨e, heinj, heimg, heccw⟩ := exists_convex_ccw_order hconv hgen
    have hidx : ∀ x ∈ C, ∃ i : Fin C.card, e i = x := fun x hx ↦ by
      rw [← heimg, Finset.mem_image] at hx
      obtain ⟨i, _, hi⟩ := hx
      exact ⟨i, hi⟩
    obtain ⟨ip₁, rfl⟩ := hidx p₁ hp₁
    obtain ⟨ip₂, rfl⟩ := hidx p₂ hp₂
    obtain ⟨iu, rfl⟩ := hidx u hu
    obtain ⟨iv, rfl⟩ := hidx v hv
    have hp_ne : ip₁ ≠ ip₂ := fun h ↦ hp₁₂ (congrArg e h)
    have hsign : ∀ {a b x : Fin C.card}, a < b → x ≠ a → x ≠ b →
        ((a < x ∧ x < b) → orient (e a) (e b) (e x) < 0) ∧
        ((x < a ∨ b < x) → 0 < orient (e a) (e b) (e x)) := by
      intro a b x hab hxa hxb
      refine ⟨fun ⟨hax, hxb'⟩ ↦ ?_, fun h ↦ ?_⟩
      · have := heccw a x b hax hxb'
        rw [orient_swap_right]; linarith
      · rcases h with hxa' | hbx
        · have := heccw x a b hxa' hab
          have heq : orient (e a) (e b) (e x) = orient (e x) (e a) (e b) := by
            simp only [orient_eq]; ring
          linarith
        · exact heccw a b x hab hbx
    have hcore : ∀ {a b c d : Fin C.card}, a < b → c < d →
        orient (e a) (e b) (e c) * orient (e a) (e b) (e d) < 0 →
        SegCross s(e a, e b) s(e c, e d) := by
      intro a b c d hab hcd hmul
      have hca : c ≠ a := fun h ↦ by
        subst h; rw [orient_self_left, zero_mul] at hmul; exact lt_irrefl 0 hmul
      have hcb : c ≠ b := fun h ↦ by
        subst h; rw [orient_self_right, zero_mul] at hmul; exact lt_irrefl 0 hmul
      have hda : d ≠ a := fun h ↦ by
        subst h; rw [orient_self_left, mul_zero] at hmul; exact lt_irrefl 0 hmul
      have hdb : d ≠ b := fun h ↦ by
        subst h; rw [orient_self_right, mul_zero] at hmul; exact lt_irrefl 0 hmul
      rw [segCross_convex_iff heccw hab hcd]
      rcases lt_or_gt_of_ne hca with hca' | hac
      · right
        refine ⟨hca', ?_, ?_⟩
        · by_contra hnot
          have hda' : d < a := lt_of_le_of_ne (not_lt.mp hnot) hda
          have h1 := (hsign hab hca hcb).2 (Or.inl hca')
          have h2 := (hsign hab hda hdb).2 (Or.inl hda')
          nlinarith
        · by_contra hnot
          have hbd : b < d := lt_of_le_of_ne (not_lt.mp hnot) hdb.symm
          have h1 := (hsign hab hca hcb).2 (Or.inl hca')
          have h2 := (hsign hab hda hdb).2 (Or.inr hbd)
          nlinarith
      · rcases lt_or_gt_of_ne hcb with hcb' | hbc
        · left
          refine ⟨hac, hcb', ?_⟩
          by_contra hnot
          have hdb' : d < b := lt_of_le_of_ne (not_lt.mp hnot) hdb
          have h1 := (hsign hab hca hcb).1 ⟨hac, hcb'⟩
          have h2 := (hsign hab hda hdb).1 ⟨hac.trans hcd, hdb'⟩
          nlinarith
        · exfalso
          have h1 := (hsign hab hca hcb).2 (Or.inr hbc)
          have h2 := (hsign hab hda hdb).2 (Or.inr (hbc.trans hcd))
          nlinarith
    have huv_ne : iu ≠ iv := fun h ↦ by
      subst h; nlinarith [sq_nonneg (orient (e ip₁) (e ip₂) (e iu))]
    rcases lt_or_gt_of_ne hp_ne with hp1 | hp2 <;> rcases lt_or_gt_of_ne huv_ne with hu1 | hu2
    · exact hcore hp1 hu1 hlc
    · rw [Sym2.eq_swap (a := e iu) (b := e iv)]
      exact hcore hp1 hu2 (by rwa [mul_comm])
    · rw [Sym2.eq_swap (a := e ip₁) (b := e ip₂)]
      have hlc' : orient (e ip₂) (e ip₁) (e iu) * orient (e ip₂) (e ip₁) (e iv) < 0 := by
        rw [orient_swap_left (e ip₁) (e ip₂) (e iu), orient_swap_left (e ip₁) (e ip₂) (e iv),
          neg_mul_neg]
        exact hlc
      exact hcore hp2 hu1 hlc'
    · rw [Sym2.eq_swap (a := e ip₁) (b := e ip₂), Sym2.eq_swap (a := e iu) (b := e iv)]
      have hlc' : orient (e ip₂) (e ip₁) (e iv) * orient (e ip₂) (e ip₁) (e iu) < 0 := by
        rw [orient_swap_left (e ip₁) (e ip₂) (e iv), orient_swap_left (e ip₁) (e ip₂) (e iu),
          neg_mul_neg, mul_comm]
        exact hlc
      exact hcore hp2 hu2 hlc'
  · exact SegCross.lineCrossSeg_left

/-- Universal safety of a `q`-incident segment `s(q, r)` (`r ∈ C`) under a flip between `s(q, a)`
and a `CC`-segment `s(b, c)` (`a, b, c ∈ C`): if `C` is in convex position and `s(q, r)` does not
cross `s(b, c)`, then `s(q, r)` crosses neither flip outcome `t₁, t₂` (regardless of whether `q`
lies inside or outside `conv(C)`). -/
theorem not_segCross_flip_q_cc {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C)
    {q a b c r : Point} (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) (hr : r ∈ C)
    {t₁ t₂ : Sym2 Point} (hflip : IsFlipOutcome s(q, a) s(b, c) t₁ t₂)
    (hno : ¬ SegCross s(q, r) s(b, c)) :
    ¬ SegCross s(q, r) t₁ ∧ ¬ SegCross s(q, r) t₂ := by
  have hcr : ProperCross q a b c := (segCross_mk ..).mp hflip.segCross
  by_cases hsame : 0 ≤ orient b c q * orient b c r
  · have hno_side : ∀ x ∈ ({b, c} : Set Point), ¬ SegCross s(q, r) s(a, x) := by
      intro x hx hcr_ax
      have hcr' : ProperCross q r a x := (segCross_mk ..).mp hcr_ax
      obtain ⟨t, u, ht0, ht1, hu0, hu1, hxeq⟩ := hcr'.exists_inter_params
      have hqb_a : orient b c q * orient b c a < 0 := hcr.right_lt
      have hox : orient b c x = 0 := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · exact orient_self_left x c
        · exact orient_self_right b x
      have hlin : (1 - t) * orient b c q + t * orient b c r =
          (1 - u) * orient b c a + u * orient b c x := by
        have h1 := congrArg (fun p ↦ orient b c p) hxeq
        rw [orient_affine_comb, orient_affine_comb] at h1
        exact h1
      rw [hox, mul_zero, add_zero] at hlin
      have hq_ne : orient b c q ≠ 0 := fun h0 ↦ by
        rw [h0, zero_mul] at hqb_a; exact lt_irrefl 0 hqb_a
      rcases lt_or_gt_of_ne hq_ne with hq_neg | hq_pos
      · have hr_le : orient b c r ≤ 0 := nonpos_of_mul_nonneg_right hsame hq_neg
        have ha_pos : 0 < orient b c a := by nlinarith
        nlinarith
      · have hr_ge : 0 ≤ orient b c r := nonneg_of_mul_nonneg_right hsame hq_pos
        have ha_neg : orient b c a < 0 := by nlinarith
        nlinarith
    have hcheck : ∀ t, t ∈ ({t₁, t₂} : Multiset (Sym2 Point)) → ¬ SegCross s(q, r) t := by
      intro t ht
      rcases isFlipOutcome_pair_eq hflip with h1 | h2
      · rw [h1] at ht
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact not_segCross_of_shared_endpoint (p := q) (by simp) (by simp)
        · exact hno_side c (by simp)
      · rw [h2] at ht
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact not_segCross_of_shared_endpoint (p := q) (by simp) (by simp)
        · exact hno_side b (by simp)
    exact ⟨hcheck t₁ (by simp), hcheck t₂ (by simp)⟩
  · push Not at hsame
    have hq_not_int : q ∉ interior (convexHull ℝ ({q, a, b, c} : Set Point)) :=
      notMem_interior_quad_left hcr
    have hr_not_int : r ∉ interior (convexHull ℝ ({q, a, b, c} : Set Point)) := by
      by_cases hra : r = a
      · rw [hra]
        have hswap : ({a, q, b, c} : Set Point) = {q, a, b, c} := by
          ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        rw [← hswap]
        exact notMem_interior_quad_left hcr.swap_left
      · have hrb : r ≠ b := fun h ↦ by
          subst h; rw [orient_self_left, mul_zero] at hsame; exact lt_irrefl 0 hsame
        have hrc : r ≠ c := fun h ↦ by
          subst h; rw [orient_self_right, mul_zero] at hsame; exact lt_irrefl 0 hsame
        intro hr_int
        have hr_hull : r ∈ convexHull ℝ ({q, a, b, c} : Set Point) := interior_subset hr_int
        have hr_tri : r ∈ convexHull ℝ ({a, b, c} : Set Point) := by
          have hor_ne : orient q a b ≠ 0 := fun h0 ↦ by
            have := hcr.left_lt; rw [h0, zero_mul] at this; exact lt_irrefl 0 this
          rcases lt_or_gt_of_ne hor_ne with hneg | hpos
          · have hquad := hcr.swap_right.quad_orients_of_pos (by have := hcr.left_lt; nlinarith)
            have h_acb : 0 < orient a c b := by
              have heq : orient a c b = orient c b a := by simp only [orient_eq]; ring
              linarith [hquad.2.2]
            have h_cbr : 0 < orient c b r := by
              have h1 : orient b c q = -orient c b q := orient_swap_left c b q
              have h2 : orient b c r = -orient c b r := orient_swap_left c b r
              nlinarith [hquad.2.1]
            have h_acr : 0 ≤ orient a c r := by
              have hge := inner_ge_of_mem_convexHull (v := edgeNormal a c)
                (c := inner ℝ (edgeNormal a c) a) (fun x hx ↦ by
                  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
                  rcases hx with rfl | rfl | rfl | rfl
                  · have h1 := inner_edgeNormal a c x
                    have h2 : orient a c x = orient x a c := by simp only [orient_eq]; ring
                    have hqac : 0 < orient x a c := by nlinarith [hcr.left_lt]
                    linarith
                  · exact le_rfl
                  · have h1 := inner_edgeNormal a c x; linarith
                  · have h1 := inner_edgeNormal a x x; rw [orient_self_right] at h1; linarith)
                hr_hull
              linarith [inner_edgeNormal a c r]
            have h_bar : 0 ≤ orient b a r := by
              have hge := inner_ge_of_mem_convexHull (v := edgeNormal b a)
                (c := inner ℝ (edgeNormal b a) b) (fun x hx ↦ by
                  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
                  rcases hx with rfl | rfl | rfl | rfl
                  · have h1 := inner_edgeNormal b a x
                    have h2 : orient b a x = -orient x a b := by simp only [orient_eq]; ring
                    linarith
                  · have h1 := inner_edgeNormal b x x; rw [orient_self_right] at h1; linarith
                  · exact le_rfl
                  · have h1 := inner_edgeNormal b a x
                    have h2 : orient b a x = orient x b a := by simp only [orient_eq]; ring
                    linarith [hquad.2.2]) hr_hull
              linarith [inner_edgeNormal b a r]
            have h1' : 0 ≤ orient r c b := by
              have : orient r c b = orient c b r := by simp only [orient_eq]; ring
              linarith
            have h2' : 0 ≤ orient a r b := by
              have : orient a r b = orient b a r := by simp only [orient_eq]; ring
              linarith
            have hmem' := mem_convexHull_triple_of_orient_nonneg h_acb h1' h2' h_acr
            have hset : ({a, c, b} : Set Point) = {a, b, c} := by
              ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
            rwa [hset] at hmem'
          · have hquad := hcr.quad_orients_of_pos hpos
            have h_abc : 0 < orient a b c := by
              have heq : orient a b c = orient b c a := by simp only [orient_eq]; ring
              linarith [hquad.2.2]
            have h_bcr : 0 < orient b c r := by nlinarith [hquad.2.1]
            have h_abr : 0 ≤ orient a b r := by
              have hge := inner_ge_of_mem_convexHull (v := edgeNormal a b)
                (c := inner ℝ (edgeNormal a b) a) (fun x hx ↦ by
                  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
                  rcases hx with rfl | rfl | rfl | rfl
                  · have h1 := inner_edgeNormal a b x
                    have h2 : orient a b x = orient x a b := by simp only [orient_eq]; ring
                    linarith
                  · exact le_rfl
                  · have h1 := inner_edgeNormal a x x; rw [orient_self_right] at h1; linarith
                  · have h1 := inner_edgeNormal a b x; linarith) hr_hull
              linarith [inner_edgeNormal a b r]
            have h_car : 0 ≤ orient c a r := by
              have hge := inner_ge_of_mem_convexHull (v := edgeNormal c a)
                (c := inner ℝ (edgeNormal c a) c) (fun x hx ↦ by
                  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
                  rcases hx with rfl | rfl | rfl | rfl
                  · have h1 := inner_edgeNormal c a x
                    have h2 : orient c a x = -orient x a c := by simp only [orient_eq]; ring
                    linarith [hquad.1]
                  · have h1 := inner_edgeNormal c x x; rw [orient_self_right] at h1; linarith
                  · have h1 := inner_edgeNormal c a x
                    have h2 : orient c a x = orient x c a := by simp only [orient_eq]; ring
                    linarith [hquad.2.2]
                  · exact le_rfl) hr_hull
              linarith [inner_edgeNormal c a r]
            have h1' : 0 ≤ orient r b c := by
              have : orient r b c = orient b c r := by simp only [orient_eq]; ring
              linarith
            have h2' : 0 ≤ orient a r c := by
              have : orient a r c = orient c a r := by simp only [orient_eq]; ring
              linarith
            exact mem_convexHull_triple_of_orient_nonneg h_abc h1' h2' h_abr
        have hsub : ({a, b, c} : Set Point) ⊆ (C : Set Point) \ {r} := by
          intro x hx
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl | rfl
          · exact ⟨Finset.mem_coe.mpr ha, fun h ↦ hra (Set.mem_singleton_iff.mp h).symm⟩
          · exact ⟨Finset.mem_coe.mpr hb, fun h ↦ hrb (Set.mem_singleton_iff.mp h).symm⟩
          · exact ⟨Finset.mem_coe.mpr hc, fun h ↦ hrc (Set.mem_singleton_iff.mp h).symm⟩
        exact (EuclideanGeometry.isInConvexPosition_iff.mp hconv r hr)
          (convexHull_mono hsub hr_tri)
    refine hflip.not_segCross_of_not_mem_interior
      (not_segCross_of_shared_endpoint (p := q) (by simp) (by simp)) hno
      (fun a' b' c' d' hs₁ hs₂ p hp ↦ ?_)
    have hset : ({a', b', c', d'} : Set Point) = {q, a, b, c} := by
      rcases Sym2.eq_iff.mp hs₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases Sym2.eq_iff.mp hs₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      · ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      · ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]
    simp only [Sym2.mem_iff] at hp
    rcases hp with rfl | rfl
    · exact hq_not_int
    · exact hr_not_int

/-! ### Theorem 3.1 (`thm:convexR`): Convex Removal Choice -/

/-- Predicate asserting that segment `s` crosses at least one segment in `S`. -/
private def HasCrossing (S : Multiset (Sym2 Point)) (s : Sym2 Point) : Prop :=
  ∃ t ∈ S, SegCross s t

/-- Number of segments in `S` that participate in at least one crossing in `S`. -/
private noncomputable def crossingSegCount (S : Multiset (Sym2 Point)) : ℕ := by
  classical
  exact (S.filter (HasCrossing S)).card

/-- Indices of vertices in a CCW convex enumeration `e` that are endpoints of at least one
crossing segment in `S`. -/
private noncomputable def activeCrossIdx {m : ℕ} (e : Fin m → Point)
    (S : Multiset (Sym2 Point)) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun i ↦ ∃ s ∈ S, e i ∈ s ∧ HasCrossing S s)

/-- Crossing depth `δ_×(e a, e b)` for indices `a, b : Fin m`. -/
private noncomputable def idxCrossDepth {m : ℕ} (e : Fin m → Point)
    (S : Multiset (Sym2 Point)) (a b : Fin m) : ℕ := by
  classical
  exact ((activeCrossIdx e S).filter (fun i ↦ min a b < i ∧ i < max a b)).card

/-- Crossing depth `δ_×(s)` of a segment `s` in a CCW convex enumeration `e`. -/
private noncomputable def segCrossDepth {m : ℕ} (e : Fin m → Point)
    (S : Multiset (Sym2 Point)) (s : Sym2 Point) : ℕ := by
  classical
  exact Sym2.lift ⟨fun p q ↦
    if h : (∃ i : Fin m, e i = p) ∧ (∃ j : Fin m, e j = q) then
      idxCrossDepth e S h.1.choose h.2.choose
    else 0,
    fun p q ↦ by
      by_cases hp : ∃ i : Fin m, e i = p <;> by_cases hq : ∃ j : Fin m, e j = q
      · simp only [hp, hq, and_self, ↓reduceDIte, idxCrossDepth, min_comm, max_comm]
      · simp only [hp, hq, and_false, false_and, ↓reduceDIte]
      · simp only [hp, hq, and_false, false_and, ↓reduceDIte]
      · simp only [hp, hq, and_self, ↓reduceDIte]⟩ s

private theorem segCrossDepth_mk {m : ℕ} {e : Fin m → Point} (hinj : Function.Injective e)
    (S : Multiset (Sym2 Point)) (a b : Fin m) :
    segCrossDepth e S s(e a, e b) = idxCrossDepth e S a b := by
  classical
  have ha : ∃ i : Fin m, e i = e a := ⟨a, rfl⟩
  have hb : ∃ j : Fin m, e j = e b := ⟨b, rfl⟩
  have h1 : ha.choose = a := hinj ha.choose_spec
  have h2 : hb.choose = b := hinj hb.choose_spec
  simp only [segCrossDepth, Sym2.lift_mk, ha, hb, and_self, ↓reduceDIte, h1, h2]

private theorem segCrossDepth_le {m : ℕ} (e : Fin m → Point) (W : Multiset (Sym2 Point))
    (s : Sym2 Point) : segCrossDepth e W s ≤ m := by
  classical
  induction s using Sym2.ind with | _ p q =>
  simp only [segCrossDepth, Sym2.lift_mk]
  split_ifs
  · calc idxCrossDepth e W _ _
        ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = m := Finset.card_fin m
  · exact Nat.zero_le _

/-- Minimum crossing depth among crossing segments of `W` (`0` if `W` is crossing-free). -/
private noncomputable def minCrossDepth {m : ℕ} (e : Fin m → Point)
    (W : Multiset (Sym2 Point)) : ℕ := by
  classical
  let D := (W.filter (HasCrossing W)).toFinset.image (segCrossDepth e W)
  exact if h : D.Nonempty then D.min' h else 0

private theorem minCrossDepth_le {m : ℕ} (e : Fin m → Point) (W : Multiset (Sym2 Point)) :
    minCrossDepth e W ≤ max 1 m := by
  classical
  dsimp only [minCrossDepth]
  split_ifs with hne
  · obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne)
    rw [← hs]
    exact (segCrossDepth_le e W s).trans (le_max_right 1 m)
  · exact Nat.zero_le _

/-- Potential function for Theorem 3.1 (`thm:convexR`). -/
private noncomputable def convexRPot {m : ℕ} (e : Fin m → Point)
    (W : Multiset (Sym2 Point)) : ℕ :=
  let L := Nat.log 2 (max 1 m) + 1
  if crossingSegCount W = 0 then 0
  else (crossingSegCount W - 1) * L + (Nat.log 2 (minCrossDepth e W) + 1)

private theorem crossingSegCount_eq_zero_iff (S : Multiset (Sym2 Point)) :
    crossingSegCount S = 0 ↔ CrossingFree S := by
  classical
  rw [crossingSegCount, Multiset.card_eq_zero, Multiset.filter_eq_nil, crossingFree_iff]
  constructor
  · intro h s hs t ht hcr
    exact h s hs ⟨t, ht, hcr⟩
  · intro h s hs ⟨t, ht, hcr⟩
    exact h s hs t ht hcr

/-- In convex position, a flip never introduces a crossing on a segment that was previously
crossing-free, so `activeCrossIdx` and `crossingSegCount` are monotone non-increasing. -/
private theorem convex_flip_monotone {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C)
    {e : Fin C.card → Point}
    {R : Multiset (Sym2 Point)} {s₁ s₂ t₁ t₂ : Sym2 Point}
    (hv : IsValidMultigraph C (s₁ ::ₘ s₂ ::ₘ R))
    (hf : IsFlipOutcome s₁ s₂ t₁ t₂) :
    (∀ x ∈ R, HasCrossing (t₁ ::ₘ t₂ ::ₘ R) x → HasCrossing (s₁ ::ₘ s₂ ::ₘ R) x) ∧
    activeCrossIdx e (t₁ ::ₘ t₂ ::ₘ R) ⊆ activeCrossIdx e (s₁ ::ₘ s₂ ::ₘ R) ∧
    crossingSegCount (t₁ ::ₘ t₂ ::ₘ R) ≤ crossingSegCount (s₁ ::ₘ s₂ ::ₘ R) ∧
    ((¬ HasCrossing (t₁ ::ₘ t₂ ::ₘ R) t₁ ∨ ¬ HasCrossing (t₁ ::ₘ t₂ ::ₘ R) t₂) →
      crossingSegCount (t₁ ::ₘ t₂ ::ₘ R) + 1 ≤ crossingSegCount (s₁ ::ₘ s₂ ::ₘ R)) := by
  classical
  set S := s₁ ::ₘ s₂ ::ₘ R
  set S' := t₁ ::ₘ t₂ ::ₘ R
  have hnot_int_of_R : ∀ x ∈ R, ∀ a b c d : Point, s₁ = s(a, b) → s₂ = s(c, d) →
      ∀ p ∈ x, p ∉ interior (convexHull ℝ ({a, b, c, d} : Set Point)) := by
    intro x hxR a b c d hs₁ hs₂ p hp
    have hpC : p ∈ C := hv.mem_endpoints (by simp [S, hxR]) hp
    have hsub : ({a, b, c, d} : Set Point) ⊆ (C : Set Point) := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact Finset.mem_coe.mpr (hv.mem_endpoints (s := s₁) (by simp [S]) (by rw [hs₁]; simp))
      · exact Finset.mem_coe.mpr (hv.mem_endpoints (s := s₁) (by simp [S]) (by rw [hs₁]; simp))
      · exact Finset.mem_coe.mpr (hv.mem_endpoints (s := s₂) (by simp [S]) (by rw [hs₂]; simp))
      · exact Finset.mem_coe.mpr (hv.mem_endpoints (s := s₂) (by simp [S]) (by rw [hs₂]; simp))
    exact notMem_interior_convexHull_of_isInConvexPosition hconv hsub hpC
  have hR_mono : ∀ x ∈ R, HasCrossing S' x → HasCrossing S x := by
    intro x hxR ⟨y, hyS', hcr_xy⟩
    rcases Multiset.mem_cons.mp hyS' with rfl | hy1
    · by_contra hno
      unfold HasCrossing at hno; push Not at hno
      exact (hf.not_segCross_of_not_mem_interior
        (fun hc ↦ hno s₁ (by simp [S]) hc) (fun hc ↦ hno s₂ (by simp [S]) hc)
        (hnot_int_of_R x hxR)).1 hcr_xy
    · rcases Multiset.mem_cons.mp hy1 with rfl | hyR
      · by_contra hno
        unfold HasCrossing at hno; push Not at hno
        exact (hf.not_segCross_of_not_mem_interior
          (fun hc ↦ hno s₁ (by simp [S]) hc) (fun hc ↦ hno s₂ (by simp [S]) hc)
          (hnot_int_of_R x hxR)).2 hcr_xy
      · exact ⟨y, by simp [S, hyR], hcr_xy⟩
  have hact_sub : activeCrossIdx e S' ⊆ activeCrossIdx e S := by
    intro i hi
    simp only [activeCrossIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    obtain ⟨x, hxS', hix, hcr_x⟩ := hi
    rcases Multiset.mem_cons.mp hxS' with rfl | hx1
    · rcases (hf.out_nondeg_and_mem (Or.inl rfl)).2 (e i) hix with h1 | h2
      · exact ⟨s₁, by simp [S], h1, ⟨s₂, by simp [S], hf.segCross⟩⟩
      · exact ⟨s₂, by simp [S], h2, ⟨s₁, by simp [S], hf.segCross.symm⟩⟩
    · rcases Multiset.mem_cons.mp hx1 with rfl | hxR
      · rcases (hf.out_nondeg_and_mem (Or.inr rfl)).2 (e i) hix with h1 | h2
        · exact ⟨s₁, by simp [S], h1, ⟨s₂, by simp [S], hf.segCross⟩⟩
        · exact ⟨s₂, by simp [S], h2, ⟨s₁, by simp [S], hf.segCross.symm⟩⟩
      · exact ⟨x, by simp [S, hxR], hix, hR_mono x hxR hcr_x⟩
  have hR_card : (R.filter (HasCrossing S')).card ≤ (R.filter (HasCrossing S)).card := by
    apply Multiset.card_le_card
    rw [Multiset.le_iff_count]
    intro x
    simp only [Multiset.count_filter]
    split_ifs with h1 h2
    · exact le_rfl
    · by_cases hxR : x ∈ R
      · exact absurd (hR_mono x hxR h1) h2
      · simp [Multiset.count_eq_zero.mpr hxR]
    · exact Nat.zero_le _
    · exact le_rfl
  have hS_cnt : crossingSegCount S = (R.filter (HasCrossing S)).card + 2 := by
    have hs₁ : HasCrossing S s₁ := ⟨s₂, by simp [S], hf.segCross⟩
    have hs₂ : HasCrossing S s₂ := ⟨s₁, by simp [S], hf.segCross.symm⟩
    simp only [crossingSegCount, S, Multiset.filter_cons, hs₁, hs₂, ↓reduceIte,
      Multiset.card_add, Multiset.card_singleton]
    omega
  have hS'_cnt : crossingSegCount S' =
      (if HasCrossing S' t₁ then 1 else 0) + (if HasCrossing S' t₂ then 1 else 0) +
        (R.filter (HasCrossing S')).card := by
    simp only [crossingSegCount, S', Multiset.filter_cons]
    split_ifs <;> simp <;> omega
  refine ⟨hR_mono, hact_sub, ?_, fun hnot ↦ ?_⟩
  · rw [hS_cnt, hS'_cnt]; split_ifs <;> omega
  · rw [hS_cnt, hS'_cnt]
    rcases hnot with h1 | h2
    · simp only [h1, ↓reduceIte]; split_ifs <;> omega
    · simp only [h2, ↓reduceIte]; split_ifs <;> omega

/-- If `segCrossDepth e S s = 0` for a valid chord `s ∈ S`, then `s` has no crossing in `S`. -/
private theorem not_hasCrossing_of_segCrossDepth_eq_zero {C : Finset Point}
    {e : Fin C.card → Point} (heinj : Function.Injective e)
    (heimg : Finset.univ.image e = C)
    (heccw : ∀ i j k : Fin C.card, i < j → j < k → 0 < orient (e i) (e j) (e k))
    {S : Multiset (Sym2 Point)} (hv : IsValidMultigraph C S)
    {s : Sym2 Point} (hs : s ∈ S) (h0 : segCrossDepth e S s = 0) :
    ¬ HasCrossing S s := by
  classical
  rintro ⟨t, ht, hcr⟩
  have hidx : ∀ x ∈ C, ∃ i : Fin C.card, e i = x := fun x hx ↦ by
    rw [← heimg, Finset.mem_image] at hx
    obtain ⟨i, _, hi⟩ := hx; exact ⟨i, hi⟩
  induction s using Sym2.ind with | _ p₁ p₂ =>
  induction t using Sym2.ind with | _ q₁ q₂ =>
  obtain ⟨ia, rfl⟩ := hidx p₁ (hv.mem_endpoints hs (by simp))
  obtain ⟨ib, rfl⟩ := hidx p₂ (hv.mem_endpoints hs (by simp))
  obtain ⟨ic, rfl⟩ := hidx q₁ (hv.mem_endpoints ht (by simp))
  obtain ⟨id', rfl⟩ := hidx q₂ (hv.mem_endpoints ht (by simp))
  rw [segCrossDepth_mk heinj] at h0
  have hab : ia ≠ ib := fun h ↦ hcr.not_isDiag_left (Sym2.mk_isDiag_iff.mpr (congrArg e h))
  have hcd : ic ≠ id' := fun h ↦ hcr.not_isDiag_right (Sym2.mk_isDiag_iff.mpr (congrArg e h))
  have hcheck : ∀ {a b c d : Fin C.card}, a < b → c < d →
      SegCross s(e a, e b) s(e c, e d) →
      s(e c, e d) ∈ S → s(e a, e b) ∈ S →
      0 < idxCrossDepth e S a b := by
    intro a b c d hlt1 hlt2 hcr' hcdS habS
    have hcr_ord := (segCross_convex_iff heccw hlt1 hlt2).mp hcr'
    have hact : ∀ k, k ∈ ({c, d} : Set (Fin C.card)) → k ∈ activeCrossIdx e S := by
      intro k hk
      simp only [activeCrossIdx, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨s(e c, e d), hcdS, ?_, ⟨s(e a, e b), habS, hcr'.symm⟩⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
      rcases hk with rfl | rfl <;> simp
    rw [idxCrossDepth, Finset.card_pos]
    rcases hcr_ord with ⟨hac, hcb, _⟩ | ⟨_, had, hdb⟩
    · refine ⟨c, Finset.mem_filter.mpr ⟨hact c (by simp), ?_, ?_⟩⟩
      · rwa [min_eq_left hlt1.le]
      · rwa [max_eq_right hlt1.le]
    · refine ⟨d, Finset.mem_filter.mpr ⟨hact d (by simp), ?_, ?_⟩⟩
      · rwa [min_eq_left hlt1.le]
      · rwa [max_eq_right hlt1.le]
  have hsym : idxCrossDepth e S ia ib = idxCrossDepth e S ib ia := by
    simp only [idxCrossDepth, min_comm, max_comm]
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hcd with h2 | h2
  · have := hcheck h1 h2 hcr ht hs; omega
  · rw [Sym2.eq_swap (a := e ic) (b := e id')] at hcr ht
    have := hcheck h1 h2 hcr ht hs; omega
  · rw [Sym2.eq_swap (a := e ia) (b := e ib)] at hcr hs
    have := hcheck h1 h2 hcr ht hs; omega
  · rw [Sym2.eq_swap (a := e ia) (b := e ib)] at hcr hs
    rw [Sym2.eq_swap (a := e ic) (b := e id')] at hcr ht
    have := hcheck h1 h2 hcr ht hs; omega

/-- Single removal-choice step for Theorem 3.1 (`thm:convexR`): if `W` is not crossing-free, there
exists a crossing pair `(s₁, s₂)` in `W` such that **both** flip outcomes strictly decrease
`convexRPot e`. -/
private theorem exists_convexR_flip_step {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C)
    {e : Fin C.card → Point} (heinj : Function.Injective e)
    (heimg : Finset.univ.image e = C)
    (heccw : ∀ i j k : Fin C.card, i < j → j < k → 0 < orient (e i) (e j) (e k))
    {W : Multiset (Sym2 Point)} (hW : IsValidMultigraph C W) (hnotcf : ¬ CrossingFree W) :
    ∃ R s₁ s₂, W = s₁ ::ₘ s₂ ::ₘ R ∧ SegCross s₁ s₂ ∧
      ∀ t₁ t₂, IsFlipOutcome s₁ s₂ t₁ t₂ →
        convexRPot e (t₁ ::ₘ t₂ ::ₘ R) + 1 ≤ convexRPot e W := by
  classical
  have hidx : ∀ x ∈ C, ∃ i : Fin C.card, e i = x := fun x hx ↦ by
    rw [← heimg, Finset.mem_image] at hx
    obtain ⟨i, _, hi⟩ := hx; exact ⟨i, hi⟩
  have hcnt_ne : crossingSegCount W ≠ 0 := by rwa [Ne, crossingSegCount_eq_zero_iff]
  have hDne : ((W.filter (HasCrossing W)).toFinset.image (segCrossDepth e W)).Nonempty := by
    have hne_f : (W.filter (HasCrossing W)).toFinset.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply hcnt_ne
      rw [crossingSegCount, Multiset.card_eq_zero]
      by_contra hnil
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hnil
      have : x ∈ (W.filter (HasCrossing W)).toFinset := Multiset.mem_toFinset.mpr hx
      rw [hemp] at this; exact Finset.notMem_empty x this
    exact hne_f.image _
  set d₀ := minCrossDepth e W
  have hd₀_mem : d₀ ∈ (W.filter (HasCrossing W)).toFinset.image (segCrossDepth e W) := by
    dsimp only [d₀, minCrossDepth]
    split_ifs
    exact Finset.min'_mem _ hDne
  obtain ⟨s₁, hs₁_mem, hs₁_depth⟩ := Finset.mem_image.mp hd₀_mem
  rw [Multiset.mem_toFinset, Multiset.mem_filter] at hs₁_mem
  obtain ⟨hs₁W, hs₁_cr⟩ := hs₁_mem
  have hd₀_pos : 1 ≤ d₀ := by
    by_contra hlt
    have h0 : segCrossDepth e W s₁ = 0 := by omega
    exact not_hasCrossing_of_segCrossDepth_eq_zero heinj heimg heccw hW hs₁W h0 hs₁_cr
  have hd₀_min : ∀ s ∈ W, HasCrossing W s → d₀ ≤ segCrossDepth e W s := by
    intro s hsW hscr
    dsimp only [d₀, minCrossDepth]
    split_ifs
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _
      (Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hsW, hscr⟩)))
  obtain ⟨a, b, hab, hs₁_eq⟩ : ∃ a b : Fin C.card, a < b ∧ s₁ = s(e a, e b) := by
    induction s₁ using Sym2.ind with | _ p₁ p₂ =>
    obtain ⟨ia, rfl⟩ := hidx p₁ (hW.mem_endpoints hs₁W (by simp))
    obtain ⟨ib, rfl⟩ := hidx p₂ (hW.mem_endpoints hs₁W (by simp))
    have hne : ia ≠ ib := fun h ↦ hW.not_isDiag hs₁W (Sym2.mk_isDiag_iff.mpr (congrArg e h))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨ia, ib, hlt, rfl⟩
    · exact ⟨ib, ia, hgt, Sym2.eq_swap⟩
  subst hs₁_eq
  set A := (activeCrossIdx e W).filter (fun i ↦ a < i ∧ i < b)
  have hA_card : A.card = d₀ := by
    rw [← hs₁_depth, segCrossDepth_mk heinj, idxCrossDepth,
      min_eq_left hab.le, max_eq_right hab.le]
  let emb := A.orderEmbOfFin hA_card
  let midIdx : Fin d₀ := ⟨d₀ / 2, by omega⟩
  let q : Fin C.card := emb midIdx
  have hqA : q ∈ A := Finset.orderEmbOfFin_mem A hA_card midIdx
  have hq_act : q ∈ activeCrossIdx e W := (Finset.mem_filter.mp hqA).1
  have haq : a < q := (Finset.mem_filter.mp hqA).2.1
  have hqb : q < b := (Finset.mem_filter.mp hqA).2.2
  have hleft_le : ((activeCrossIdx e W).filter (fun i ↦ a < i ∧ i < q)).card ≤ d₀ / 2 := by
    have hsub : (activeCrossIdx e W).filter (fun i ↦ a < i ∧ i < q) ⊆
        (Finset.Iio midIdx).image emb := by
      intro i hi
      have hiA : i ∈ A := Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2.1,
          (Finset.mem_filter.mp hi).2.2.trans hqb⟩
      have hi_rg : i ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hiA
      obtain ⟨j, rfl⟩ := hi_rg
      exact Finset.mem_image.mpr
        ⟨j, Finset.mem_Iio.mpr (emb.lt_iff_lt.mp (Finset.mem_filter.mp hi).2.2), rfl⟩
    calc ((activeCrossIdx e W).filter (fun i ↦ a < i ∧ i < q)).card
        ≤ ((Finset.Iio midIdx).image emb).card := Finset.card_le_card hsub
      _ ≤ (Finset.Iio midIdx).card := Finset.card_image_le
      _ = d₀ / 2 := Fin.card_Iio midIdx
  have hright_le : ((activeCrossIdx e W).filter (fun i ↦ q < i ∧ i < b)).card ≤ d₀ / 2 := by
    have hsub : (activeCrossIdx e W).filter (fun i ↦ q < i ∧ i < b) ⊆
        (Finset.Ioi midIdx).image emb := by
      intro i hi
      have hiA : i ∈ A := Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hi).1, haq.trans (Finset.mem_filter.mp hi).2.1,
          (Finset.mem_filter.mp hi).2.2⟩
      have hi_rg : i ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hiA
      obtain ⟨j, rfl⟩ := hi_rg
      exact Finset.mem_image.mpr
        ⟨j, Finset.mem_Ioi.mpr (emb.lt_iff_lt.mp (Finset.mem_filter.mp hi).2.1), rfl⟩
    calc ((activeCrossIdx e W).filter (fun i ↦ q < i ∧ i < b)).card
        ≤ ((Finset.Ioi midIdx).image emb).card := Finset.card_le_card hsub
      _ ≤ (Finset.Ioi midIdx).card := Finset.card_image_le
      _ ≤ d₀ / 2 := by rw [Fin.card_Ioi]; dsimp only [midIdx]; omega
  simp only [activeCrossIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hq_act
  obtain ⟨s₂, hs₂W, hqs₂, hs₂_cr⟩ := hq_act
  obtain ⟨c, hqc, hs₂_eq⟩ : ∃ c : Fin C.card, c ≠ q ∧ s₂ = s(e q, e c) := by
    induction s₂ using Sym2.ind with | _ p₁ p₂ =>
    simp only [Sym2.mem_iff] at hqs₂
    rcases hqs₂ with h1 | h2
    · obtain ⟨ic, rfl⟩ := hidx p₂ (hW.mem_endpoints hs₂W (by simp))
      exact ⟨ic, fun h ↦ by subst h; exact hW.not_isDiag hs₂W (Sym2.mk_isDiag_iff.mpr h1.symm),
        by rw [h1]⟩
    · obtain ⟨ic, rfl⟩ := hidx p₁ (hW.mem_endpoints hs₂W (by simp))
      exact ⟨ic, fun h ↦ by subst h; exact hW.not_isDiag hs₂W (Sym2.mk_isDiag_iff.mpr h2),
        by rw [h2, Sym2.eq_swap]⟩
  subst hs₂_eq
  have hcr12 : SegCross s(e a, e b) s(e q, e c) := by
    by_contra hnotcr
    have hc_in : a ≤ c ∧ c ≤ b := by
      constructor
      · by_contra hca; push Not at hca
        have hcr' : SegCross s(e a, e b) s(e c, e q) :=
          (segCross_convex_iff heccw hab (hca.trans haq)).mpr (Or.inr ⟨hca, haq, hqb⟩)
        rw [Sym2.eq_swap (a := e c) (b := e q)] at hcr'; exact hnotcr hcr'
      · by_contra hbc; push Not at hbc
        exact hnotcr ((segCross_convex_iff heccw hab (hqb.trans hbc)).mpr (Or.inl ⟨haq, hqb, hbc⟩))
    have hssub : (activeCrossIdx e W).filter (fun i ↦ min q c < i ∧ i < max q c) ⊂ A := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun i hi ↦ ?_, fun heq ↦ ?_⟩
      · have hi' := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨hi'.1, lt_of_le_of_lt (le_min haq.le hc_in.1) hi'.2.1,
          lt_of_lt_of_le hi'.2.2 (max_le hqb.le hc_in.2)⟩
      · have hq_in : q ∈ (activeCrossIdx e W).filter (fun i ↦ min q c < i ∧ i < max q c) :=
          heq.symm ▸ hqA
        have hlt := (Finset.mem_filter.mp hq_in).2
        rcases lt_or_gt_of_ne hqc with hlt' | hgt'
        · rw [max_eq_left hlt'.le] at hlt; exact lt_irrefl q hlt.2
        · rw [min_eq_left hgt'.le] at hlt; exact lt_irrefl q hlt.1
    have hlt_card : segCrossDepth e W s(e q, e c) < d₀ := by
      rw [segCrossDepth_mk heinj, idxCrossDepth, ← hA_card]
      exact Finset.card_lt_card hssub
    have := hd₀_min s(e q, e c) hs₂W hs₂_cr; omega
  have hs₂' : s(e q, e c) ∈ W.erase s(e a, e b) :=
    (Multiset.mem_erase_of_ne hcr12.ne.symm).mpr hs₂W
  set R := (W.erase s(e a, e b)).erase s(e q, e c)
  have hW_eq : W = s(e a, e b) ::ₘ s(e q, e c) ::ₘ R := by
    rw [Multiset.cons_erase hs₂', Multiset.cons_erase hs₁W]
  refine ⟨R, s(e a, e b), s(e q, e c), hW_eq, hcr12, fun t₁ t₂ hf ↦ ?_⟩
  set W' := t₁ ::ₘ t₂ ::ₘ R
  have hW'_val : IsValidMultigraph C W' := by rw [hW_eq] at hW; exact hf.validMultigraph hW
  have hmono := convex_flip_monotone hconv (e := e) (hW_eq ▸ hW) hf
  have hex_half : ∃ t, (t = t₁ ∨ t = t₂) ∧ segCrossDepth e W' t ≤ d₀ / 2 := by
    have hmem_pair : ∀ x : Sym2 Point, x ∈ ({t₁, t₂} : Multiset (Sym2 Point)) →
        x = t₁ ∨ x = t₂ := by
      intro x hx
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      exact hx
    rcases isFlipOutcome_pair_eq hf with h1 | h2
    · refine ⟨s(e a, e q), hmem_pair _ (h1 ▸ by simp), ?_⟩
      rw [segCrossDepth_mk heinj, idxCrossDepth, min_eq_left haq.le, max_eq_right haq.le]
      have hsub : (activeCrossIdx e W').filter (fun i ↦ a < i ∧ i < q) ⊆
          (activeCrossIdx e W).filter (fun i ↦ a < i ∧ i < q) := fun i hi ↦ by
        rw [hW_eq]; exact Finset.mem_filter.mpr
          ⟨hmono.2.1 (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
      exact (Finset.card_le_card hsub).trans hleft_le
    · refine ⟨s(e b, e q), hmem_pair _ (h2 ▸ by simp), ?_⟩
      rw [segCrossDepth_mk heinj, idxCrossDepth, min_eq_right hqb.le, max_eq_left hqb.le]
      have hsub : (activeCrossIdx e W').filter (fun i ↦ q < i ∧ i < b) ⊆
          (activeCrossIdx e W).filter (fun i ↦ q < i ∧ i < b) := fun i hi ↦ by
        rw [hW_eq]; exact Finset.mem_filter.mpr
          ⟨hmono.2.1 (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
      exact (Finset.card_le_card hsub).trans hright_le
  set L := Nat.log 2 (max 1 C.card) + 1
  have hΦW_eq : convexRPot e W = (crossingSegCount W - 1) * L + (Nat.log 2 d₀ + 1) := by
    dsimp only [convexRPot, d₀, L]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcnt_ne)]
  by_cases hcnt0' : crossingSegCount W' = 0
  · have hΦ0 : convexRPot e W' = 0 := by
      dsimp only [convexRPot]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcnt0' h)]
    rw [hΦ0, hΦW_eq]; omega
  · have hΦW'_eq : convexRPot e W' =
        (crossingSegCount W' - 1) * L + (Nat.log 2 (minCrossDepth e W') + 1) := by
      dsimp only [convexRPot, L]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcnt0')]
    obtain ⟨t, ht_eq, ht_dep⟩ := hex_half
    have htW' : t ∈ W' := by rcases ht_eq with rfl | rfl <;> simp [W']
    by_cases ht_cr : HasCrossing W' t
    · have hDne' :
          ((W'.filter (HasCrossing W')).toFinset.image (segCrossDepth e W')).Nonempty :=
        ⟨segCrossDepth e W' t, Finset.mem_image_of_mem _
          (Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨htW', ht_cr⟩))⟩
      have hmin_le : minCrossDepth e W' ≤ d₀ / 2 := by
        have h1 : minCrossDepth e W' ≤ segCrossDepth e W' t := by
          dsimp only [minCrossDepth]
          split_ifs
          exact Finset.min'_le _ _ (Finset.mem_image_of_mem _
            (Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨htW', ht_cr⟩)))
        exact h1.trans ht_dep
      have hmin_pos : 1 ≤ minCrossDepth e W' := by
        by_contra hlt
        have h0 : minCrossDepth e W' = 0 := by omega
        have hmem' : 0 ∈ (W'.filter (HasCrossing W')).toFinset.image (segCrossDepth e W') := by
          rw [← h0]; dsimp only [minCrossDepth]
          split_ifs
          exact Finset.min'_mem _ hDne'
        obtain ⟨x, hx, hx0⟩ := Finset.mem_image.mp hmem'
        rw [Multiset.mem_toFinset, Multiset.mem_filter] at hx
        exact not_hasCrossing_of_segCrossDepth_eq_zero heinj heimg heccw hW'_val hx.1 hx0 hx.2
      have hlog_lt : Nat.log 2 (minCrossDepth e W') + 1 ≤ Nat.log 2 d₀ := by
        have h1 : Nat.log 2 (minCrossDepth e W') ≤ Nat.log 2 (d₀ / 2) := Nat.log_mono_right hmin_le
        have h2 : 2 ≤ d₀ := by omega
        have h3 : Nat.log 2 d₀ = Nat.log 2 (d₀ / 2) + 1 := Nat.log_of_one_lt_of_le (by omega) h2
        omega
      have hcnt_le : crossingSegCount W' ≤ crossingSegCount W := by rw [hW_eq]; exact hmono.2.2.1
      rw [hΦW'_eq, hΦW_eq]
      have hmul_le : (crossingSegCount W' - 1) * L ≤ (crossingSegCount W - 1) * L :=
        Nat.mul_le_mul_right L (by omega)
      omega
    · have hcnt_lt : crossingSegCount W' + 1 ≤ crossingSegCount W := by
        rw [hW_eq]; apply hmono.2.2.2
        rcases ht_eq with rfl | rfl
        · exact Or.inl ht_cr
        · exact Or.inr ht_cr
      have hlog_le : Nat.log 2 (minCrossDepth e W') + 1 ≤ L := by
        have := Nat.log_mono_right (b := 2) (minCrossDepth_le e W')
        dsimp only [L]; omega
      rw [hΦW'_eq, hΦW_eq]
      have hmul_le : (crossingSegCount W' - 1) * L + L ≤ (crossingSegCount W - 1) * L := by
        calc (crossingSegCount W' - 1) * L + L
            = ((crossingSegCount W' - 1) + 1) * L := by ring
          _ ≤ (crossingSegCount W - 1) * L := Nat.mul_le_mul_right L (by omega)
      omega

/-- **Theorem 3.1 (`thm:convexR`)**: Every valid multigraph `(C, S)` with `C` in convex position
can be untangled in at most `S.card * (Nat.log 2 (max 1 C.card) + 1)` flips using only removal
choice. -/
theorem thm_convexR {C : Finset Point} (hconv : EuclideanGeometry.IsInConvexPosition C)
    {S : Multiset (Sym2 Point)} (hv : IsValidMultigraph C S) :
    UntangleR S (S.card * (Nat.log 2 (max 1 C.card) + 1)) := by
  classical
  obtain ⟨e, heinj, heimg, heccw⟩ := exists_convex_ccw_order hconv hv.generalPosition
  have hmain : ∀ (k : ℕ) (W : Multiset (Sym2 Point)),
      IsValidMultigraph C W → convexRPot e W ≤ k → UntangleR W k := by
    intro k
    induction k with
    | zero =>
      intro W _ hΦ
      have hcnt0 : crossingSegCount W = 0 := by
        by_contra hne
        have hpos : 0 < convexRPot e W := by
          dsimp only [convexRPot]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]; omega
        omega
      exact ReachableR.done ((crossingSegCount_eq_zero_iff W).mp hcnt0)
    | succ k ih =>
      intro W hW hΦ
      by_cases hcf : CrossingFree W
      · exact ReachableR.done hcf
      · obtain ⟨R, s₁, s₂, hW_eq, hcr, hstep⟩ :=
          exists_convexR_flip_step hconv heinj heimg heccw hW hcf
        refine ReachableR.step hW_eq hcr (fun t₁ t₂ hf ↦ ?_)
        have hW' : IsValidMultigraph C (t₁ ::ₘ t₂ ::ₘ R) := by
          rw [hW_eq] at hW; exact hf.validMultigraph hW
        exact ih _ hW' (by have := hstep t₁ t₂ hf; omega)
  set L := Nat.log 2 (max 1 C.card) + 1
  refine hmain (S.card * L) S hv ?_
  dsimp only [convexRPot]
  split_ifs with h0
  · exact Nat.zero_le _
  · have hcnt_le : crossingSegCount S ≤ S.card :=
      Multiset.card_le_card (Multiset.filter_le _ _)
    have hlog_le : Nat.log 2 (minCrossDepth e S) + 1 ≤ L := by
      have := Nat.log_mono_right (b := 2) (minCrossDepth_le e S)
      dsimp only [L]; omega
    have hmul : (crossingSegCount S - 1) * L + L ≤ S.card * L := by
      calc (crossingSegCount S - 1) * L + L
          = ((crossingSegCount S - 1) + 1) * L := by ring
        _ ≤ S.card * L := Nat.mul_le_mul_right L (by omega)
    dsimp only [L] at hmul hlog_le ⊢
    omega

/-- **Theorem 3.1 (`thm:convexR`, `O(n log n)` form)**: Restricting to the `≤ 2 n` active endpoints
of `S` yields an `O(n log n)` removal-choice untangling bound independent of `|C|`. -/
theorem thm_convexR_nlogn {C : Finset Point} (hconv : EuclideanGeometry.IsInConvexPosition C)
    {S : Multiset (Sym2 Point)} (hv : IsValidMultigraph C S) :
    UntangleR S (S.card * (Nat.log 2 (max 1 (2 * S.card)) + 1)) := by
  have hsub : activeVertices S ⊆ C := activeVertices_subset hv
  have hconv_act : EuclideanGeometry.IsInConvexPosition (activeVertices S) := hconv.subset hsub
  have hv_act : IsValidMultigraph (activeVertices S) S := hv.on_activeVertices
  refine (thm_convexR hconv_act hv_act).mono_budget ?_
  have hcard : max 1 (activeVertices S).card ≤ max 1 (2 * S.card) :=
    max_le_max_left 1 (card_activeVertices_le S)
  exact Nat.mul_le_mul_left S.card (Nat.add_le_add_right (Nat.log_mono_right hcard) 1)

/-- Concrete `IsConvexUntangleBoundR` witness `d_conv(n) = n * (Nat.log 2 (max 1 (2 * n)) + 1)`. -/
theorem isConvexUntangleBoundR_nlogn :
    IsConvexUntangleBoundR (fun n ↦ n * (Nat.log 2 (max 1 (2 * n)) + 1)) := by
  rw [isConvexUntangleBoundR_iff]
  intro C S hconv hv n hcard
  refine (thm_convexR_nlogn hconv hv).mono_budget ?_
  exact Nat.mul_le_mul hcard
    (Nat.add_le_add_right (Nat.log_mono_right (max_le_max_left 1 (by omega))) 1)

end Papers.arxiv_2307_00853
