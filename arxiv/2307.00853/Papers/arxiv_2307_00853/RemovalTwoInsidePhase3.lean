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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3.3 (Part 2): Phases 1–3 Loops for Theorem 3.5 (`thm:2InsideR`)

This module establishes:
1. **Phase 3 (`phase3_outermost_loop`)**: eliminates all crossings between outermost `CC`-segments
   and `CT`-segments in at most `2 * chiOuter q q' CC CT` removal-choice flips.
2. **Phases 1–2 (`phase12_2InsideR`)**: untangles `CT_pos`, `CT_neg`, and `CC` in at most
   `3 * d S.card` removal-choice flips.
-/

public section

namespace Papers.arxiv_2307_00853

private theorem crossingFree_cons_of {s : Sym2 Point} {S : Multiset (Sym2 Point)}
    (hcf : CrossingFree S) (hno : ∀ r ∈ S, ¬ SegCross s r) : CrossingFree (s ::ₘ S) := by
  rw [crossingFree_iff]
  intro a ha b hb
  rcases Multiset.mem_cons.mp ha with rfl | ha' <;>
    rcases Multiset.mem_cons.mp hb with rfl | hb'
  · exact not_segCross_self _
  · exact hno b hb'
  · exact fun h ↦ hno a ha' h.symm
  · exact crossingFree_iff.mp hcf a ha' b hb'

/-- **Phase 3 (`phase3_outermost_loop`)**: Starting from crossing-free `CC` on `C` and
crossing-free `CT` on `(C, {q, q'})`, eliminates all crossings between outermost `CC`-segments and
`CT`-segments in at most `2 * chiOuter q q' CC CT` removal-choice flips, producing `CC' + CT' + TT'`
with `CC'` and `CT'` crossing-free, `chiOuter q q' CC' CT' = 0`, `CT'.card ≤ CT.card`, and
`CT'.card + TT'.card ≤ CT.card`. -/
theorem phase3_outermost_loop {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C)
    {q q' : Point} (hq_in : q ∈ convexHull ℝ (C : Set Point))
    (hq'_in : q' ∈ convexHull ℝ (C : Set Point)) (hqq' : q ≠ q')
    (hq_notC : q ∉ C) (hq'_notC : q' ∉ C)
    (hgen : EuclideanSpace.InAffineGeneralPosition ((insert q (insert q' C) : Finset Point) :
      Set Point)) :
    ∀ (k : ℕ) (CC CT : Multiset (Sym2 Point)),
      chiOuter q q' CC CT ≤ k →
      IsValidMultigraph C CC → CrossingFree CC →
      (∀ s ∈ CT, isCTSeg C q q' s) → CrossingFree CT →
      ReachableR
        (fun W ↦ ∃ CC' CT' TT' : Multiset (Sym2 Point),
          W = CC' + CT' + TT' ∧
          IsValidMultigraph C CC' ∧ CrossingFree CC' ∧
          (∀ s ∈ CT', isCTSeg C q q' s) ∧ CrossingFree CT' ∧
          (∀ s ∈ TT', isTTSeg q q' s) ∧
          chiOuter q q' CC' CT' = 0 ∧
          CT'.card ≤ CT.card ∧ CT'.card + TT'.card ≤ CT.card)
        (CC + CT) (2 * k) := by
  classical
  intro k
  induction k with
  | zero =>
    intro CC CT hchi hvCC hcfCC hCT hcfCT
    exact ReachableR.done ⟨CC, CT, 0, by simp, hvCC, hcfCC, hCT, hcfCT,
      fun _ h ↦ absurd h (Multiset.notMem_zero _), Nat.eq_zero_of_le_zero hchi, le_rfl, by simp⟩
  | succ k ih =>
    intro CC CT hchi hvCC hcfCC hCT hcfCT
    by_cases hchi0 : chiOuter q q' CC CT = 0
    · exact ReachableR.done ⟨CC, CT, 0, by simp, hvCC, hcfCC, hCT, hcfCT,
        fun _ h ↦ absurd h (Multiset.notMem_zero _), hchi0, le_rfl, by simp⟩
    -- There exists an outermost `r ∈ CC` crossing some `s ∈ CT`.
    let outCross : Finset (Sym2 Point) :=
      CC.toFinset.filter (fun r ↦ isOutermost q q' r ∧ ∃ s ∈ CT, SegCross r s)
    have hne_oc : outCross.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : chiOuter q q' CC CT = 0 := by
        have hle0 : chiOuter q q' CC CT ≤ chiOuter q q' CC 0 := by
          refine chiOuter_le_of_forall_card_le (fun r hr hro ↦ ?_)
          rw [Multiset.filter_zero, Multiset.card_zero]
          have hno : ∀ s ∈ CT, ¬ SegCross r s := fun s hs hcr ↦ by
            have : r ∈ outCross := Finset.mem_filter.mpr
              ⟨Multiset.mem_toFinset.mpr hr, hro, s, hs, hcr⟩
            rw [hempty] at this; exact Finset.notMem_empty _ this
          have hfilt : CT.filter (SegCross r) = 0 :=
            Multiset.filter_eq_nil.mpr (fun s hs ↦ hno s hs)
          rw [hfilt, Multiset.card_zero]
        rw [chiOuter_zero_right] at hle0; omega
      exact hchi0 h0
    obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := Finset.exists_min_image outCross (outDepth C q) hne_oc
    obtain ⟨hs₀_toFin, hs₀_out, hs₀_ex⟩ := Finset.mem_filter.mp hs₀_mem
    have hs₀CC : s₀ ∈ CC := Multiset.mem_toFinset.mp hs₀_toFin
    have hmin_s₀ : ∀ r ∈ CC, isOutermost q q' r → (∃ s ∈ CT, SegCross r s) →
        outDepth C q s₀ ≤ outDepth C q r := fun r hr hro hex ↦
      hs₀_min r (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hr, hro, hex⟩)
    -- Unpack `s₀ = s(p, p')`.
    obtain ⟨p, p', hs₀_eq⟩ : ∃ p p' : Point, s₀ = s(p, p') := by
      induction s₀ using Sym2.ind with | _ a b => exact ⟨a, b, rfl⟩
    subst hs₀_eq
    have hpC : p ∈ C := hvCC.mem_endpoints hs₀CC (by simp)
    have hp'C : p' ∈ C := hvCC.mem_endpoints hs₀CC (by simp)
    have hpp' : p ≠ p' := by
      obtain ⟨s, _, hcr⟩ := hs₀_ex
      exact fun h ↦ hcr.not_isDiag_left (Sym2.mk_isDiag_iff.mpr h)
    -- Pick `s₁ ∈ CT` crossing `s(p, p')` minimizing parameter `u` along `p → p'` (equivalently
    -- maximizing `1 - u` along `p' → p`).
    let crossCT : Finset (Sym2 Point) := CT.toFinset.filter (fun s ↦ SegCross s(p, p') s)
    have hne_cCT : crossCT.Nonempty := by
      obtain ⟨s, hsCT, hcr⟩ := hs₀_ex
      exact ⟨s, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hsCT, hcr⟩⟩
    let uParam (s : Sym2 Point) : ℝ :=
      if h : ∃ u : ℝ, 0 < u ∧ u < 1 ∧ ∃ a b : Point, s = s(a, b) ∧
          ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (1 - u) • p + u • p' = (1 - t) • a + t • b then
        h.choose
      else 0
    have huParam_spec : ∀ s ∈ crossCT,
        0 < uParam s ∧ uParam s < 1 ∧ ∃ a b : Point, s = s(a, b) ∧
          ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (1 - uParam s) • p + uParam s • p' = (1 - t) • a + t • b := by
      intro s hs
      have hcr : SegCross s(p, p') s := (Finset.mem_filter.mp hs).2
      have hex : ∃ u : ℝ, 0 < u ∧ u < 1 ∧ ∃ a b : Point, s = s(a, b) ∧
          ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (1 - u) • p + u • p' = (1 - t) • a + t • b := by
        induction s using Sym2.ind with | _ a b =>
        obtain ⟨u, t, hu0, hu1, ht0, ht1, hxeq⟩ := ((segCross_mk ..).mp hcr).exists_inter_params
        exact ⟨u, hu0, hu1, a, b, rfl, t, ht0, ht1, hxeq⟩
      simp only [uParam, hex, ↓reduceDIte]; exact hex.choose_spec
    have huParam_uniq : ∀ {s : Sym2 Point} {a b : Point}, s = s(a, b) →
        SegCross s(p, p') s →
        ∀ {u₁ t₁ u₂ t₂ : ℝ},
          (1 - u₁) • p + u₁ • p' = (1 - t₁) • a + t₁ • b →
          (1 - u₂) • p + u₂ • p' = (1 - t₂) • a + t₂ • b → u₁ = u₂ := by
      intro s a b hs hcr u₁ t₁ u₂ t₂ h1 h2
      rw [hs] at hcr
      have hcr' : ProperCross p p' a b := (segCross_mk ..).mp hcr
      have hden : orient a b p' - orient a b p ≠ 0 := fun h0 ↦ by
        have heq : orient a b p' = orient a b p := sub_eq_zero.mp h0
        have := hcr'.right_lt; rw [heq] at this; nlinarith [mul_self_nonneg (orient a b p)]
      have hor : ∀ u t : ℝ, (1 - u) • p + u • p' = (1 - t) • a + t • b →
          orient a b p + u * (orient a b p' - orient a b p) = 0 := fun u t heq ↦ by
        have h := congrArg (orient a b) heq
        rw [orient_affine_comb, orient_affine_comb, orient_self_left, orient_self_right] at h
        linarith
      have e1 := hor u₁ t₁ h1; have e2 := hor u₂ t₂ h2
      have : (u₁ - u₂) * (orient a b p' - orient a b p) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hden)
    obtain ⟨s₁, hs₁_mem, hs₁_min⟩ := Finset.exists_min_image crossCT uParam hne_cCT
    have hs₁CT : s₁ ∈ CT := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hs₁_mem).1
    have hcr_01 : SegCross s(p, p') s₁ := (Finset.mem_filter.mp hs₁_mem).2
    obtain ⟨q'', p'', hq'', hp''C, hs₁_eq⟩ := isCTSeg_iff.mp (hCT s₁ hs₁CT)
    subst hs₁_eq
    have hcr1 : ProperCross p p' q'' p'' := (segCross_mk ..).mp hcr_01
    obtain ⟨uStar, tStar, hu0, hu1, ht0, ht1, hx_eq⟩ := hcr1.exists_inter_params
    have huStar_eq : uParam s(q'', p'') = uStar := by
      obtain ⟨_, _, a, b, hab, t', _, _, hxeq'⟩ := huParam_spec s(q'', p'') hs₁_mem
      rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huParam_uniq rfl hcr_01 hxeq' hx_eq
      · exact huParam_uniq rfl hcr_01 (t₁ := 1 - t') (by
          rw [hxeq']; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring) hx_eq
    -- Maximality of `1 - uStar` along `p' → p` for `not_segCross_triangle_exit`!
    have hmax_p'p : ∀ r ∈ CT, ∀ c d : Point, r = s(c, d) →
        ∀ t u' : ℝ, 0 < t → t < 1 → 0 < u' → u' < 1 →
          (1 - t) • p' + t • p = (1 - u') • c + u' • d → t ≤ 1 - uStar := by
      intro r hrCT c d hrcd t u' ht'0 ht'1 hu'0 hu'1 hm_eq
      have hcd_mem : c ∈ insert q (insert q' C) ∧ d ∈ insert q (insert q' C) ∧ c ≠ d := by
        obtain ⟨q_r, c_r, hq_r, hc_r, hr_eq⟩ := isCTSeg_iff.mp (hCT r hrCT)
        rw [hr_eq] at hrcd
        have hq_r_ne : q_r ≠ c_r := fun h ↦ by
          rcases hq_r with rfl | rfl
          · exact hq_notC (h ▸ hc_r)
          · exact hq'_notC (h ▸ hc_r)
        rcases Sym2.eq_iff.mp hrcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨by rcases hq_r with rfl | rfl <;> simp, by simp [hc_r], hq_r_ne⟩
        · exact ⟨by simp [hc_r], by rcases hq_r with rfl | rfl <;> simp, hq_r_ne.symm⟩
      have hne_s : s(p, p') ≠ s(c, d) := fun h ↦ by
        obtain ⟨q_r, c_r, hq_r, _, hr_eq⟩ := isCTSeg_iff.mp (hCT r hrCT)
        rw [hr_eq] at hrcd
        have hq_in_pp' : q_r ∈ s(p, p') := by
          have : q_r ∈ s(c, d) := by rw [← hrcd]; simp
          rwa [← h] at this
        rcases Sym2.mem_iff.mp hq_in_pp' with h1 | h1 <;> rcases hq_r with rfl | rfl
        · exact hq_notC (h1 ▸ hpC)
        · exact hq'_notC (h1 ▸ hpC)
        · exact hq_notC (h1 ▸ hp'C)
        · exact hq'_notC (h1 ▸ hp'C)
      have hm_eq' : (1 - (1 - t)) • p + (1 - t) • p' = (1 - u') • c + u' • d := by
        rw [← hm_eq]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hcr_r : SegCross s(p, p') r := by
        rw [hrcd]
        exact segCross_of_inter_params_gen hgen
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hpC)))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp'C)))
          (Finset.mem_coe.mpr hcd_mem.1) (Finset.mem_coe.mpr hcd_mem.2.1)
          hpp' hcd_mem.2.2 hne_s (by linarith) (by linarith) hu'0 hu'1 hm_eq'
      have hr_cCT : r ∈ crossCT := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hrCT, hcr_r⟩
      have hmin_r := hs₁_min r hr_cCT
      obtain ⟨_, _, c', d', hcd', u'', _, _, hxeq''⟩ := huParam_spec r hr_cCT
      have hu_eq_r : uParam r = 1 - t := by
        rw [hrcd] at hcd' hcr_r
        rcases Sym2.eq_iff.mp hcd' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huParam_uniq rfl hcr_r hxeq'' hm_eq'
        · exact huParam_uniq rfl hcr_r (t₁ := 1 - u'') (by
            rw [hxeq'']; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
            hm_eq'
      linarith
    -- Flip `s(p, p')` and `s(q'', p'')`!
    set CC_r := CC.erase s(p, p')
    set CT_r := CT.erase s(q'', p'')
    have hsplit : CC + CT = s(p, p') ::ₘ s(q'', p'') ::ₘ (CC_r + CT_r) := by
      have h1 : CC = s(p, p') ::ₘ CC_r := (Multiset.cons_erase hs₀CC).symm
      have h2 : CT = s(q'', p'') ::ₘ CT_r := (Multiset.cons_erase hs₁CT).symm
      rw [h1, h2, Multiset.cons_add, Multiset.add_cons, Multiset.cons_swap]
    have hs₀_out' : 0 < orient q q' p * orient q q' p' := (isOutermost_mk ..).mp hs₀_out
    have hp''_cap : p'' ∈ outCap C q p p' :=
      mem_outCap_of_segCross_outermost hconv hq_in hq'_in hgen hpC hp'C hp''C hq'' hs₀_out' hcr_01
    have hp''_out : 0 < orient q q' p * orient q q' p'' :=
      cap_same_side_of_outermost hconv hq_in hq'_in hqq' hgen hpC hp'C hp''C hpp' hs₀_out'
        (mem_outCap_iff.mp hp''_cap).2
    have hp''_out' : 0 < orient q q' p' * orient q q' p'' := by
      have hp_ne0 : orient q q' p ≠ 0 := fun h0 ↦ by
        rw [isOutermost_mk, h0, zero_mul] at hs₀_out; linarith
      have hmul := mul_pos hs₀_out' hp''_out
      have heq : (orient q q' p * orient q q' p') * (orient q q' p * orient q q' p'') =
          (orient q q' p * orient q q' p) * (orient q q' p' * orient q q' p'') := by ring
      rw [heq] at hmul
      exact (mul_pos_iff.mp hmul).resolve_right
        (fun h ↦ by nlinarith [mul_self_pos.mpr hp_ne0]) |>.2
    have hq''_in : q'' ∈ convexHull ℝ (C : Set Point) := by
      rcases hq'' with rfl | rfl <;> assumption
    have hpp'_conv : ∀ z ∈ s(p, p'), z ∈ convexHull ℝ (C : Set Point) := fun z hz ↦ by
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hpC)
      · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hp'C)
    have hqp''_conv : ∀ z ∈ s(q'', p''), z ∈ convexHull ℝ (C : Set Point) := fun z hz ↦
      mem_convexHull_of_isCTSeg hq_in hq'_in (hCT s(q'', p'') hs₁CT) hz
    have hpq_ne : orient p p' q ≠ 0 :=
      orient_ne_zero_of_inAffineGeneralPosition hgen
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hpC)))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp'C)))
        (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)) hpp'
        (fun h ↦ hq_notC (h ▸ hpC)) (fun h ↦ hq_notC (h ▸ hp'C))
    have hsame_pp' := same_side_of_outermost hconv hq_in hq'_in hgen hpC hp'C hpp' hs₀_out'
    have hCC_r_valid : IsValidMultigraph C CC_r :=
      hvCC.mono_segments (Multiset.erase_le _ _)
    have hCC_r_cf : CrossingFree CC_r :=
      hcfCC.mono (Multiset.erase_le _ _)
    have hCT_r_cf : CrossingFree CT_r :=
      hcfCT.mono (Multiset.erase_le _ _)
    have hCT_r_isCT : ∀ s ∈ CT_r, isCTSeg C q q' s :=
      fun s hs ↦ hCT s (Multiset.mem_of_mem_erase hs)
    have hxStar_in : (1 - uStar) • p + uStar • p' ∈ convexHull ℝ (C : Set Point) :=
      convex_convexHull ℝ _ (subset_convexHull ℝ _ (Finset.mem_coe.mpr hpC))
        (subset_convexHull ℝ _ (Finset.mem_coe.mpr hp'C)) (by linarith) hu0.le (by ring)
    have hxStar_notC : ∀ c ∈ C, c ≠ (1 - uStar) • p + uStar • p' := fun c hc h ↦ by
      by_cases hcp : c = p
      · subst hcp
        have : uStar • (p' - c) = 0 := by
          have h1 : (1 - uStar) • c + uStar • p' - c = uStar • (p' - c) := by
            ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          rw [← h1, ← h, sub_self]
        rcases smul_eq_zero.mp this with h0 | h0
        · linarith
        · exact hpp' (sub_eq_zero.mp h0).symm
      · by_cases hcp' : c = p'
        · subst hcp'
          have : (1 - uStar) • (p - c) = 0 := by
            have h1 : (1 - uStar) • p + uStar • c - c = (1 - uStar) • (p - c) := by
              ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
            rw [← h1, ← h, sub_self]
          rcases smul_eq_zero.mp this with h0 | h0
          · linarith
          · exact hpp' (sub_eq_zero.mp h0)
        · exact notMem_openSegment_convexHull_of_isInConvexPosition hconv hc
            (subset_convexHull ℝ _ (Finset.mem_coe.mpr hpC)) (Ne.symm hcp)
            (subset_convexHull ℝ _ ⟨Finset.mem_coe.mpr hp'C, Ne.symm hcp'⟩)
            ⟨1 - uStar, uStar, by linarith, hu0, by ring, h.symm⟩
    have hx_eq_rev : (1 - (1 - uStar)) • p' + (1 - uStar) • p =
        (1 - tStar) • q'' + tStar • p'' := by
      rw [← hx_eq]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    -- Apply Flip 1!
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
    refine ReachableR.step hsplit hcr_01 (fun t₁ t₂ hf1 ↦ ?_)
    have hmon_CCr : ∀ r ∈ CC_r, ∀ s_new : Sym2 Point,
        (s_new = t₁ ∨ s_new = t₂) →
        (if SegCross r s_new then 1 else 0) ≤ (if SegCross r s(q'', p'') then 1 else 0) := by
      intro r hr s_new hs_new
      have hrCC : r ∈ CC := Multiset.mem_of_mem_erase hr
      have hno_r : ¬ SegCross r s(p, p') := crossingFree_iff.mp hcfCC _ hrCC _ hs₀CC
      induction r using Sym2.ind with | _ a b =>
      have haC : a ∈ C := hvCC.mem_endpoints hrCC (by simp)
      have hbC : b ∈ C := hvCC.mem_endpoints hrCC (by simp)
      have hab : a ≠ b := fun h ↦ by
        subst h; exact hvCC.not_isDiag hrCC (Sym2.mk_isDiag_iff.mpr rfl)
      have hfl := chord_segCross_flip_le hconv haC hbC hab hf1 hpp'_conv hqp''_conv
      simp only [hno_r, ↓reduceIte, zero_add] at hfl
      rcases hs_new with rfl | rfl <;> omega
    rcases isFlipOutcome_pair_eq hf1 with hpairA | hpairB
    · -- **Outcome A**: `{t₁, t₂} = {s(p, q''), s(p', p'')}`!
      have hstateA : t₁ ::ₘ t₂ ::ₘ (CC_r + CT_r) =
          (s(p', p'') ::ₘ CC_r) + (s(q'', p) ::ₘ CT_r) := by
        have hperm : ({t₁, t₂} : Multiset (Sym2 Point)) = {s(p', p''), s(q'', p)} := by
          rw [hpairA, Sym2.eq_swap (a := p) (b := q'')]
          exact Multiset.pair_comm _ _
        rcases eq_pair_or_swap hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [Multiset.cons_add, Multiset.add_cons]
        · rw [Multiset.cons_swap, Multiset.cons_add, Multiset.add_cons]
      rw [hstateA]
      -- (1) `s(p', p'')` crosses 0 segments of `CC_r`!
      have hno_ccA : ∀ r ∈ CC_r, ¬ SegCross s(p', p'') r := fun r hr ↦ by
        have hmem_sw : s(p', p) ∈ CC := by rwa [Sym2.eq_swap (a := p') (b := p)]
        have hout_sw : isOutermost q q' s(p', p) := by rwa [Sym2.eq_swap (a := p') (b := p)]
        have hmin_sw : ∀ r' ∈ CC, isOutermost q q' r' → (∃ s ∈ CT, SegCross r' s) →
            outDepth C q s(p', p) ≤ outDepth C q r' := by
          rw [Sym2.eq_swap (a := p') (b := p)]; exact hmin_s₀
        have hcap_sw : p'' ∈ outCap C q p' p := by rwa [outCap_symm]
        have hr_sw : r ∈ CC.erase s(p', p) := by rwa [Sym2.eq_swap (a := p') (b := p)]
        exact not_segCross_cap_chord hconv hq_in hq'_in hqq' hgen hvCC hcfCC hp'C hpC hpp'.symm
          hmem_sw hout_sw hmin_sw hq'' hcap_sw hs₁CT hr_sw
      -- (2) `s(q'', p)` crosses 0 segments of `CT_r` (by `not_segCross_triangle_exit`)!
      have hno_ctA : ∀ s ∈ CT_r, ¬ SegCross s(q'', p) s := by
        intro s hs
        obtain ⟨q_s, c_s, hq_s, hc_s, rfl⟩ := isCTSeg_iff.mp (hCT_r_isCT s hs)
        rw [Sym2.eq_swap (a := q'') (b := p)]
        refine not_segCross_triangle_exit hcfCT hs₁CT hs (by linarith) (by linarith) ht0 ht1
          hx_eq_rev hcr1.swap_left hmax_p'p ?_ ?_
        · intro hne_p hne_q'' hmem
          -- `q_s ∈ {q, q'} \ {q''}` cannot lie in `convexHull {p, q'', xStar}` since
          -- `orient q q' q_s = 0` while `p, xStar` have same strict sign of `orient q q'`!
          have hfin : ({p, q'', (1 - (1 - uStar)) • p' + (1 - uStar) • p} : Set Point) =
              (({p, q'', (1 - uStar) • p + uStar • p'} : Finset Point) : Set Point) := by
            have heq : (1 - (1 - uStar)) • p' + (1 - uStar) • p =
                (1 - uStar) • p + uStar • p' := by
              ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
            rw [heq]; simp
          rw [hfin, Finset.mem_convexHull'] at hmem
          obtain ⟨w, hw0, hw1, hw_comb⟩ := hmem
          set xS := (1 - uStar) • p + uStar • p'
          set T : Finset Point := {p, q'', xS}
          have hp_or_ne : orient q q' p ≠ 0 := fun h0 ↦ by
            rw [isOutermost_mk, h0, zero_mul] at hs₀_out; linarith
          have hxS_same : 0 < orient q q' p * orient q q' xS := by
            dsimp only [xS]; rw [orient_affine_comb]
            have : orient q q' p * ((1 - uStar) * orient q q' p + uStar * orient q q' p') =
                (1 - uStar) * (orient q q' p * orient q q' p) +
                uStar * (orient q q' p * orient q q' p') := by ring
            rw [this]; nlinarith [mul_self_pos.mpr hp_or_ne]
          have hqs_0 : orient q q' q_s = 0 := by
            rcases hq_s with hq_s | hq_s <;> rw [hq_s]
            · exact orient_self_left q q'
            · exact orient_self_right q q'
          have hq''_0 : orient q q' q'' = 0 := by
            rcases hq'' with hq'' | hq'' <;> rw [hq'']
            · exact orient_self_left q q'
            · exact orient_self_right q q'
          have hlin : ∑ y ∈ T, w y * (orient q q' p * orient q q' y) = 0 := by
            have h1 := orient_finset_sum q q' T w hw1
            rw [hw_comb, hqs_0] at h1
            calc ∑ y ∈ T, w y * (orient q q' p * orient q q' y)
                = orient q q' p * ∑ y ∈ T, w y * orient q q' y := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ ↦ by ring)
              _ = 0 := by rw [← h1, mul_zero]
          have hnonneg : ∀ y ∈ T, 0 ≤ w y * (orient q q' p * orient q q' y) := fun y hy ↦ by
            have hw_y := hw0 y hy
            simp only [T, Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl
            · exact mul_nonneg hw_y (mul_self_nonneg _)
            · rw [hq''_0, mul_zero, mul_zero]
            · exact mul_nonneg hw_y hxS_same.le
          have hw_zero : ∀ y ∈ T, y ≠ q'' → w y = 0 := fun y hy hyne ↦ by
            have ht0' : w y * (orient q q' p * orient q q' y) = 0 := by
              have hle := Finset.single_le_sum hnonneg hy; linarith [hnonneg y hy]
            simp only [T, Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl
            · exact (mul_eq_zero.mp ht0').resolve_right (mul_self_pos.mpr hp_or_ne).ne'
            · exact absurd rfl hyne
            · exact (mul_eq_zero.mp ht0').resolve_right hxS_same.ne'
          have hq''T : q'' ∈ T := by simp [T]
          have hwq1 : w q'' = 1 := by
            rw [← hw1, Finset.sum_eq_single q'' (fun y hy hyne ↦ hw_zero y hy hyne)
              (fun h ↦ absurd hq''T h)]
          have hqs_eq : q_s = q'' := by
            rw [← hw_comb, Finset.sum_eq_single q''
              (fun y hy hyne ↦ by rw [hw_zero y hy hyne, zero_smul])
              (fun h ↦ absurd hq''T h), hwq1, one_smul]
          exact hne_q'' hqs_eq
        · intro hne_p hne_q'' hmem
          have hfin : ({p, q'', (1 - (1 - uStar)) • p' + (1 - uStar) • p} : Set Point) =
              (({p, q'', (1 - uStar) • p + uStar • p'} : Finset Point) : Set Point) := by
            have heq : (1 - (1 - uStar)) • p' + (1 - uStar) • p =
                (1 - uStar) • p + uStar • p' := by
              ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
            rw [heq]; simp
          rw [hfin] at hmem
          exact notMem_convexHull_of_subset_convexHull_ne hconv hc_s
            (fun y hy ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl | rfl
              · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hpC)
              · exact hq''_in
              · exact hxStar_in)
            (fun y hy ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl | rfl
              · exact hne_p.symm
              · exact hne_q''.symm
              · exact (hxStar_notC c_s hc_s).symm)
            hmem
      -- (3) `chiOuter` strictly drops: `chiOuter q q' (s(p', p'') ::ₘ CC_r) (s(q'', p) ::ₘ CT_r) ≤
      -- k`!
      have hchi_drop : chiOuter q q' (s(p', p'') ::ₘ CC_r) (s(q'', p) ::ₘ CT_r) ≤ k := by
        have hCT_r_le : ∀ r ∈ CC_r, isOutermost q q' r →
            ((s(q'', p) ::ₘ CT_r).filter (SegCross r)).card ≤ (CT.filter (SegCross r)).card := by
          intro r hr _
          rw [show CT = s(q'', p'') ::ₘ CT_r from (Multiset.cons_erase hs₁CT).symm]
          rw [Multiset.filter_cons, Multiset.filter_cons]
          have h1 : (if SegCross r s(q'', p) then 1 else 0) ≤
              (if SegCross r s(q'', p'') then 1 else 0) := by
            have hmem_t : s(q'', p) = t₁ ∨ s(q'', p) = t₂ := by
              have hmem : s(q'', p) ∈ ({t₁, t₂} : Multiset (Sym2 Point)) := by
                rw [hpairA, Sym2.eq_swap (a := p) (b := q'')]; simp
              simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
                Multiset.mem_singleton] at hmem
              exact hmem
            exact hmon_CCr r hr s(q'', p) hmem_t
          split_ifs at h1 ⊢ <;> simp only [Multiset.card_add, Multiset.card_singleton,
            zero_add] <;> omega
        have hrest_le : chiOuter q q' CC_r (s(q'', p) ::ₘ CT_r) ≤ chiOuter q q' CC_r CT :=
          chiOuter_le_of_forall_card_le hCT_r_le
        have hno_self : ¬ SegCross s(p', p'') s(q'', p) := by
          have hno_t := hf1.not_segCross_out
          have hperm : ({t₁, t₂} : Multiset (Sym2 Point)) = {s(p', p''), s(q'', p)} := by
            rw [hpairA, Sym2.eq_swap (a := p) (b := q'')]
            exact Multiset.pair_comm _ _
          rcases eq_pair_or_swap hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hno_t
          · exact fun h ↦ hno_t h.symm
        have hnew_lt : ((s(q'', p) ::ₘ CT_r).filter (SegCross s(p', p''))).card <
            (CT.filter (SegCross s(p, p'))).card := by
          rw [Multiset.filter_cons]; simp only [hno_self, ↓reduceIte, zero_add]
          rw [show CT = s(q'', p'') ::ₘ CT_r from (Multiset.cons_erase hs₁CT).symm,
            Multiset.filter_cons]; simp only [hcr_01, ↓reduceIte, Multiset.card_add,
              Multiset.card_singleton]
          have hsub_f : CT_r.filter (SegCross s(p', p'')) ≤ CT_r.filter (SegCross s(p, p')) := by
            refine Multiset.le_iff_count.mpr (fun s ↦ ?_)
            by_cases hs_in : s ∈ CT_r
            · simp only [Multiset.count_filter]
              split_ifs with h1 h2
              · exact le_rfl
              · exfalso; apply h2
                obtain ⟨q_s, c_s, hq_s, hc_s, rfl⟩ := isCTSeg_iff.mp (hCT_r_isCT s hs_in)
                have hp'p'' : p' ≠ p'' := fun h ↦ by
                  subst h; exact h1.not_isDiag_left (Sym2.mk_isDiag_iff.mpr rfl)
                have hc_cap1 : c_s ∈ outCap C q p' p'' :=
                  mem_outCap_of_segCross_outermost hconv hq_in hq'_in hgen hp'C hp''C hc_s
                    hq_s hp''_out' h1
                have hcap_sub : outCap C q p' p'' ⊆ outCap C q p p' := by
                  rw [← outCap_symm]
                  exact outCap_subset_of_endpoints_in_cap hconv hq_in hp''C hp'C hp'p''.symm hpq_ne
                    (mem_outCap_iff.mp hp''_cap).2 (by rw [orient_self_right, zero_mul])
                have hc_cap0 := (mem_outCap_iff.mp (hcap_sub hc_cap1)).2
                have hqs_in : q_s ∈ convexHull ℝ (C : Set Point) := by
                  rcases hq_s with rfl | rfl <;> assumption
                have hneg_qs : orient p p' q_s * orient p p' c_s < 0 := by
                  rcases hq_s with hq_s | hq_s
                  · rw [hq_s]; linarith
                  · rw [hq_s]
                    have hmul := mul_neg_of_neg_of_pos hc_cap0 hsame_pp'
                    have heq : (orient p p' c_s * orient p p' q) *
                        (orient p p' q * orient p p' q') =
                        (orient p p' q * orient p p' q) *
                        (orient p p' q' * orient p p' c_s) := by ring
                    rw [heq] at hmul
                    exact (mul_neg_iff.mp hmul).resolve_right
                      (fun h ↦ by nlinarith [mul_self_pos.mpr hpq_ne]) |>.2
                exact (segCross_iff_lineCrossSeg_of_chord_in_conv hconv hpC hp'C hpp' hqs_in
                  (subset_convexHull ℝ _ (Finset.mem_coe.mpr hc_s))).mpr
                  ((lineCrossSeg_lineThrough_iff hpp' q_s c_s).mpr hneg_qs)
              · exact Nat.zero_le _
              · exact le_rfl
            · rw [Multiset.count_eq_zero_of_notMem (fun h ↦ hs_in (Multiset.mem_of_mem_filter h))]
              exact Nat.zero_le _
          have := Multiset.card_le_card hsub_f; omega
        have hCC_eq : CC = s(p, p') ::ₘ CC_r := (Multiset.cons_erase hs₀CC).symm
        have hp''_out'_m : isOutermost q q' s(p', p'') := (isOutermost_mk ..).mpr hp''_out'
        rw [hCC_eq, chiOuter_cons] at hchi; simp only [hs₀_out, ↓reduceIte] at hchi
        rw [chiOuter_cons]; simp only [hp''_out'_m, ↓reduceIte]
        omega
      have hvCC' : IsValidMultigraph C (s(p', p'') ::ₘ CC_r) := by
        rw [isValidMultigraph_iff]
        refine ⟨hvCC.generalPosition, fun s hs ↦ ?_⟩
        rcases Multiset.mem_cons.mp hs with rfl | hr
        · refine ⟨?_, fun p0 hp0 ↦ by rcases Sym2.mem_iff.mp hp0 with rfl | rfl <;> assumption⟩
          rw [Sym2.mk_isDiag_iff]
          exact fun h ↦ not_segCross_of_shared_endpoint (p := p') (by simp)
            (by rw [← h]; simp) hcr_01
        · exact ⟨hCC_r_valid.not_isDiag hr, fun p0 hp0 ↦ hCC_r_valid.mem_endpoints hr hp0⟩
      have hcfCC' : CrossingFree (s(p', p'') ::ₘ CC_r) :=
        crossingFree_cons_of hCC_r_cf hno_ccA
      have hCT' : ∀ s ∈ s(q'', p) ::ₘ CT_r, isCTSeg C q q' s := fun s hs ↦ by
        rcases Multiset.mem_cons.mp hs with rfl | hr
        · exact isCTSeg_iff.mpr ⟨q'', p, hq'', hpC, rfl⟩
        · exact hCT_r_isCT s hr
      have hcfCT' : CrossingFree (s(q'', p) ::ₘ CT_r) :=
        crossingFree_cons_of hCT_r_cf hno_ctA
      have hcard_eq : (s(q'', p) ::ₘ CT_r).card = CT.card := by
        rw [show CT = s(q'', p'') ::ₘ CT_r from (Multiset.cons_erase hs₁CT).symm,
          Multiset.card_cons, Multiset.card_cons]
      exact ((ih (s(p', p'') ::ₘ CC_r) (s(q'',
        p) ::ₘ CT_r) hchi_drop hvCC' hcfCC' hCT' hcfCT').mono_pred
        (fun W ⟨CC', CT', TT', hW, hv', hcf', hct', hcfct', htt', h0, hc1, hc2⟩ ↦
          ⟨CC', CT', TT', hW, hv', hcf', hct', hcfct', htt', h0, hcard_eq ▸ hc1,
            hcard_eq ▸ hc2⟩)).mono_budget (by omega)
    · -- **Outcome B**: `{t₁, t₂} = {s(p, p''), s(p', q'')}`!
      have hstateB : t₁ ::ₘ t₂ ::ₘ (CC_r + CT_r) =
          (s(p, p'') ::ₘ CC_r) + (s(q'', p') ::ₘ CT_r) := by
        have hperm : ({t₁, t₂} : Multiset (Sym2 Point)) = {s(p, p''), s(q'', p')} := by
          rw [hpairB, Sym2.eq_swap (a := p') (b := q'')]
        rcases eq_pair_or_swap hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [Multiset.cons_add, Multiset.add_cons]
        · rw [Multiset.cons_swap, Multiset.cons_add, Multiset.add_cons]
      rw [hstateB]
      -- (1) `s(p, p'')` crosses 0 segments of `CC_r`!
      have hno_ccB : ∀ r ∈ CC_r, ¬ SegCross s(p, p'') r := fun r hr ↦
        not_segCross_cap_chord hconv hq_in hq'_in hqq' hgen hvCC hcfCC hpC hp'C hpp'
          hs₀CC hs₀_out hmin_s₀ hq'' hp''_cap hs₁CT hr
      -- (2) `s(p, p'')` crosses 0 segments of `CT_r` (by `not_segCross_triangle_exit`)!
      have hno_ct_pp'' : ∀ s ∈ CT_r, ¬ SegCross s(p, p'') s := by
        intro s hs
        obtain ⟨q_s, c_s, hq_s, hc_s, rfl⟩ := isCTSeg_iff.mp (hCT_r_isCT s hs)
        have hx_eq_B : (1 - (1 - uStar)) • p' + (1 - uStar) • p =
            (1 - (1 - tStar)) • p'' + (1 - tStar) • q'' := by
          have h1 : (1 - (1 - uStar)) • p' + (1 - uStar) • p = (1 - uStar) • p + uStar • p' := by
            ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          rw [h1, hx_eq]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have hs₁CT_sw : s(p'', q'') ∈ CT := by rwa [Sym2.eq_swap (a := p'') (b := q'')]
        have hs_sw : s(q_s, c_s) ∈ CT.erase s(p'', q'') := by
          rwa [Sym2.eq_swap (a := p'') (b := q'')]
        refine not_segCross_triangle_exit hcfCT hs₁CT_sw hs_sw (by linarith) (by linarith)
          (by linarith) (by linarith) hx_eq_B hcr1.swap_left.swap_right hmax_p'p ?_ ?_
        · intro _ _ hmem
          -- `q_s ∈ {q, q'}` has `orient p p' q_s * orient p p' q > 0`, whereas `p, p'', xStar`
          -- all have `≤ 0`!
          have hfin : ({p, p'', (1 - (1 - uStar)) • p' + (1 - uStar) • p} : Set Point) =
              (({p, p'', (1 - uStar) • p + uStar • p'} : Finset Point) : Set Point) := by
            have heq : (1 - (1 - uStar)) • p' + (1 - uStar) • p =
                (1 - uStar) • p + uStar • p' := by
              ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
            rw [heq]; simp
          rw [hfin, Finset.mem_convexHull'] at hmem
          obtain ⟨w, hw0, hw1, hw_comb⟩ := hmem
          set xS := (1 - uStar) • p + uStar • p'
          set T : Finset Point := {p, p'', xS}
          have hxS_0 : orient p p' xS = 0 := by
            dsimp only [xS]; rw [orient_affine_comb, orient_self_left, orient_self_right]; ring
          have hle0 : orient p p' q_s * orient p p' q ≤ 0 := by
            have hlin := orient_finset_sum p p' T w hw1
            rw [hw_comb] at hlin
            rw [hlin, Finset.sum_mul]
            refine Finset.sum_nonpos (fun y hy ↦ ?_)
            rw [mul_assoc]
            apply mul_nonpos_of_nonneg_of_nonpos (hw0 y hy)
            simp only [T, Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl
            · rw [orient_self_left, zero_mul]
            · exact (mem_outCap_iff.mp hp''_cap).2.le
            · rw [hxS_0, zero_mul]
          rcases hq_s with rfl | rfl
          · linarith [mul_self_pos.mpr hpq_ne]
          · linarith [hsame_pp']
        · intro hne_p hne_p'' hmem
          have hfin : ({p, p'', (1 - (1 - uStar)) • p' + (1 - uStar) • p} : Set Point) =
              (({p, p'', (1 - uStar) • p + uStar • p'} : Finset Point) : Set Point) := by
            have heq : (1 - (1 - uStar)) • p' + (1 - uStar) • p =
                (1 - uStar) • p + uStar • p' := by
              ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
            rw [heq]; simp
          rw [hfin] at hmem
          exact notMem_convexHull_of_subset_convexHull_ne hconv hc_s
            (fun y hy ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl | rfl
              · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hpC)
              · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hp''C)
              · exact hxStar_in)
            (fun y hy ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl | rfl
              · exact hne_p.symm
              · exact hne_p''.symm
              · exact (hxStar_notC c_s hc_s).symm)
            hmem
      have hno_selfB : ¬ SegCross s(p, p'') s(q'', p') := by
        have hno_t := hf1.not_segCross_out
        have hperm : ({t₁, t₂} : Multiset (Sym2 Point)) = {s(p, p''), s(q'', p')} := by
          rw [hpairB, Sym2.eq_swap (a := p') (b := q'')]
        rcases eq_pair_or_swap hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hno_t
        · exact fun h ↦ hno_t h.symm
      have hvCC_B : IsValidMultigraph C (s(p, p'') ::ₘ CC_r) := by
        rw [isValidMultigraph_iff]
        refine ⟨hvCC.generalPosition, fun s hs ↦ ?_⟩
        rcases Multiset.mem_cons.mp hs with rfl | hr
        · refine ⟨?_, fun p0 hp0 ↦ by rcases Sym2.mem_iff.mp hp0 with rfl | rfl <;> assumption⟩
          rw [Sym2.mk_isDiag_iff]
          exact fun h ↦ not_segCross_of_shared_endpoint (p := p) (by simp)
            (by rw [← h]; simp) hcr_01
        · exact ⟨hCC_r_valid.not_isDiag hr, fun p0 hp0 ↦ hCC_r_valid.mem_endpoints hr hp0⟩
      have hcfCC_B : CrossingFree (s(p, p'') ::ₘ CC_r) :=
        crossingFree_cons_of hCC_r_cf hno_ccB
      have hcard_B : (s(q'', p') ::ₘ CT_r).card = CT.card := by
        rw [show CT = s(q'', p'') ::ₘ CT_r from (Multiset.cons_erase hs₁CT).symm,
          Multiset.card_cons, Multiset.card_cons]
      have hqp'_le_r : ∀ r ∈ CC_r,
          (if SegCross r s(q'', p') then 1 else 0) ≤
          (if SegCross r s(q'', p'') then 1 else 0) := fun r hr ↦ by
        have hmem_t : s(q'', p') = t₁ ∨ s(q'', p') = t₂ := by
          have hmem : s(q'', p') ∈ ({t₁, t₂} : Multiset (Sym2 Point)) := by
            rw [hpairB, Sym2.eq_swap (a := p') (b := q'')]; simp
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
          exact hmem
        exact hmon_CCr r hr s(q'', p') hmem_t
      have hchi_pp''_0 : ((s(q'', p') ::ₘ CT_r).filter (SegCross s(p, p''))).card = 0 := by
        rw [Multiset.filter_cons]; simp only [hno_selfB, ↓reduceIte, zero_add,
          Multiset.card_eq_zero]
        exact Multiset.filter_eq_nil.mpr (fun s hs ↦ hno_ct_pp'' s hs)
      have hp''_out_m : isOutermost q q' s(p, p'') := (isOutermost_mk ..).mpr hp''_out
      by_cases hcf_qp' : ∀ s ∈ CT_r, ¬ SegCross s(q'', p') s
      · -- **Subcase B1**: `s(q'', p')` crosses 0 segments of `CT_r`! Done in 1 flip!
        have hchi_dropB1 : chiOuter q q' (s(p, p'') ::ₘ CC_r) (s(q'', p') ::ₘ CT_r) ≤ k := by
          have hrest_le : chiOuter q q' CC_r (s(q'', p') ::ₘ CT_r) ≤ chiOuter q q' CC_r CT := by
            refine chiOuter_le_of_forall_card_le (fun r hr _ ↦ ?_)
            rw [show CT = s(q'', p'') ::ₘ CT_r from (Multiset.cons_erase hs₁CT).symm,
              Multiset.filter_cons, Multiset.filter_cons]
            have h1 := hqp'_le_r r hr
            split_ifs at h1 ⊢ <;> simp only [Multiset.card_add, Multiset.card_singleton,
              zero_add] <;> omega
          have hCC_eq : CC = s(p, p') ::ₘ CC_r := (Multiset.cons_erase hs₀CC).symm
          rw [hCC_eq, chiOuter_cons] at hchi; simp only [hs₀_out, ↓reduceIte] at hchi
          rw [chiOuter_cons]; simp only [hp''_out_m, ↓reduceIte, hchi_pp''_0, zero_add]
          have hpos : 0 < (CT.filter (SegCross s(p, p'))).card :=
            Multiset.card_pos_iff_exists_mem.mpr ⟨_, Multiset.mem_filter.mpr ⟨hs₁CT, hcr_01⟩⟩
          omega
        have hCT_B1 : ∀ s ∈ s(q'', p') ::ₘ CT_r, isCTSeg C q q' s := fun s hs ↦ by
          rcases Multiset.mem_cons.mp hs with rfl | hr
          · exact isCTSeg_iff.mpr ⟨q'', p', hq'', hp'C, rfl⟩
          · exact hCT_r_isCT s hr
        exact ((ih (s(p, p'') ::ₘ CC_r) (s(q'', p') ::ₘ CT_r) hchi_dropB1 hvCC_B hcfCC_B
          hCT_B1 (crossingFree_cons_of hCT_r_cf hcf_qp')).mono_pred
          (fun W ⟨CC', CT', TT', hW, hv', hcf', hct', hcfct', htt', h0, hc1, hc2⟩ ↦
            ⟨CC', CT', TT', hW, hv', hcf', hct', hcfct', htt', h0, hcard_B ▸ hc1,
              hcard_B ▸ hc2⟩)).mono_budget (by omega)
      · -- **Subcase B2**: `s(q'', p')` crosses some segment of `CT_r`. Pick the one closest to
        -- `q''` along `q'' → p'`, and perform Flip 2!
        push Not at hcf_qp'
        let crossCT2 : Finset (Sym2 Point) := CT_r.toFinset.filter (fun s ↦ SegCross s(q'', p') s)
        have hne_cCT2 : crossCT2.Nonempty := by
          obtain ⟨s, hs, hcr⟩ := hcf_qp'
          exact ⟨s, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hs, hcr⟩⟩
        let lParam (s : Sym2 Point) : ℝ :=
          if h : ∃ l : ℝ, 0 < l ∧ l < 1 ∧ ∃ a b : Point, s = s(a, b) ∧
              ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧ (1 - l) • q'' + l • p' = (1 - μ) • a + μ • b then
            h.choose
          else 0
        have hlParam_spec : ∀ s ∈ crossCT2,
            0 < lParam s ∧ lParam s < 1 ∧ ∃ a b : Point, s = s(a, b) ∧
              ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧
                (1 - lParam s) • q'' + lParam s • p' = (1 - μ) • a + μ • b := by
          intro s hs
          have hcr : SegCross s(q'', p') s := (Finset.mem_filter.mp hs).2
          have hex : ∃ l : ℝ, 0 < l ∧ l < 1 ∧ ∃ a b : Point, s = s(a, b) ∧
              ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧ (1 - l) • q'' + l • p' = (1 - μ) • a + μ • b := by
            induction s using Sym2.ind with | _ a b =>
            obtain ⟨l, μ, hl0, hl1, hμ0, hμ1, hxeq⟩ := ((segCross_mk ..).mp hcr).exists_inter_params
            exact ⟨l, hl0, hl1, a, b, rfl, μ, hμ0, hμ1, hxeq⟩
          simp only [lParam, hex, ↓reduceDIte]; exact hex.choose_spec
        have hlParam_uniq : ∀ {s : Sym2 Point} {a b : Point}, s = s(a, b) →
            SegCross s(q'', p') s →
            ∀ {l₁ μ₁ l₂ μ₂ : ℝ},
              (1 - l₁) • q'' + l₁ • p' = (1 - μ₁) • a + μ₁ • b →
              (1 - l₂) • q'' + l₂ • p' = (1 - μ₂) • a + μ₂ • b → l₁ = l₂ := by
          intro s a b hs hcr l₁ μ₁ l₂ μ₂ h1 h2
          rw [hs] at hcr
          have hcr' : ProperCross q'' p' a b := (segCross_mk ..).mp hcr
          have hden : orient a b p' - orient a b q'' ≠ 0 := fun h0 ↦ by
            have heq : orient a b p' = orient a b q'' := sub_eq_zero.mp h0
            have := hcr'.right_lt; rw [heq] at this; nlinarith [mul_self_nonneg (orient a b q'')]
          have hor : ∀ l μ : ℝ, (1 - l) • q'' + l • p' = (1 - μ) • a + μ • b →
              orient a b q'' + l * (orient a b p' - orient a b q'') = 0 := fun l μ heq ↦ by
            have h := congrArg (orient a b) heq
            rw [orient_affine_comb, orient_affine_comb, orient_self_left, orient_self_right] at h
            linarith
          have e1 := hor l₁ μ₁ h1; have e2 := hor l₂ μ₂ h2
          have : (l₁ - l₂) * (orient a b p' - orient a b q'') = 0 := by linarith
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hden)
        obtain ⟨s₂, hs₂_mem, hs₂_min⟩ := Finset.exists_min_image crossCT2 lParam hne_cCT2
        have hs₂CT_r : s₂ ∈ CT_r := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hs₂_mem).1
        have hcr_2 : SegCross s(q'', p') s₂ := (Finset.mem_filter.mp hs₂_mem).2
        obtain ⟨q_other, w, hqo_or, hwC, hs₂_eq⟩ := isCTSeg_iff.mp (hCT_r_isCT s₂ hs₂CT_r)
        subst hs₂_eq
        have hcr2 : ProperCross q'' p' q_other w := (segCross_mk ..).mp hcr_2
        have hq_pair : (q'' = q ∧ q_other = q') ∨ (q'' = q' ∧ q_other = q) := by
          have hne_q : q'' ≠ q_other := fun h ↦ by
            subst h; exact not_segCross_of_shared_endpoint (p := q'') (by simp) (by simp) hcr_2
          rcases hq'' with rfl | rfl <;> rcases hqo_or with rfl | rfl
          · exact absurd rfl hne_q
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl hne_q
        have hno_12 : ¬ SegCross s(q'', p'') s(q_other, w) :=
          crossingFree_iff.mp hcfCT _ hs₁CT _ (Multiset.mem_of_mem_erase hs₂CT_r)
        have ⟨hw_cap, hno_pp''_p'w⟩ :=
          mem_outCap_and_no_cross_of_flip_ct hconv hq_in hq'_in hqq' hgen hpC hp'C hp''C hwC
            hq_pair hs₀_out hcr1 hcr2 hno_12
        obtain ⟨lStar, μStar, hl0, hl1, hμ0, hμ1, hy_eq⟩ := hcr2.exists_inter_params
        have hlStar_eq : lParam s(q_other, w) = lStar := by
          obtain ⟨_, _, a, b, hab, μ', _, _, hxeq'⟩ := hlParam_spec s(q_other, w) hs₂_mem
          rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hlParam_uniq rfl hcr_2 hxeq' hy_eq
          · exact hlParam_uniq rfl hcr_2 (μ₁ := 1 - μ') (by
              rw [hxeq']; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
              hy_eq
        set CT_r' := CT_r.filter (fun r ↦ r ≠ s(q'', p'))
        have hmax_p'q'' : ∀ r ∈ CT_r', ∀ c d : Point, r = s(c, d) →
            ∀ t u' : ℝ, 0 < t → t < 1 → 0 < u' → u' < 1 →
              (1 - t) • p' + t • q'' = (1 - u') • c + u' • d → t ≤ 1 - lStar := by
          intro r hrCTr' c d hrcd t u' ht'0 ht'1 hu'0 hu'1 hm_eq
          have hrCTr : r ∈ CT_r := (Multiset.mem_filter.mp hrCTr').1
          have hne_s : s(q'', p') ≠ s(c, d) := fun h ↦
            (Multiset.mem_filter.mp hrCTr').2 (hrcd.trans h.symm)
          obtain ⟨q_r, c_r, hq_r, hc_r, hr_eq⟩ := isCTSeg_iff.mp (hCT_r_isCT r hrCTr)
          have hcd_mem : c ∈ insert q (insert q' C) ∧ d ∈ insert q (insert q' C) ∧ c ≠ d := by
            rw [hr_eq] at hrcd
            have hq_r_ne : q_r ≠ c_r := fun h ↦ by
              rcases hq_r with rfl | rfl
              · exact hq_notC (h ▸ hc_r)
              · exact hq'_notC (h ▸ hc_r)
            rcases Sym2.eq_iff.mp hrcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨by rcases hq_r with rfl | rfl <;> simp, by simp [hc_r], hq_r_ne⟩
            · exact ⟨by simp [hc_r], by rcases hq_r with rfl | rfl <;> simp, hq_r_ne.symm⟩
          have hq''p' : q'' ≠ p' := fun h ↦ by
            rcases hq'' with rfl | rfl
            · exact hq_notC (h ▸ hp'C)
            · exact hq'_notC (h ▸ hp'C)
          have hm_eq' : (1 - (1 - t)) • q'' + (1 - t) • p' = (1 - u') • c + u' • d := by
            rw [← hm_eq]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          have hcr_r : SegCross s(q'', p') r := by
            rw [hrcd]
            exact segCross_of_inter_params_gen hgen
              (Finset.mem_coe.mpr (by rcases hq'' with rfl | rfl <;> simp))
              (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp'C)))
              (Finset.mem_coe.mpr hcd_mem.1) (Finset.mem_coe.mpr hcd_mem.2.1)
              hq''p' hcd_mem.2.2 hne_s (by linarith) (by linarith) hu'0 hu'1 hm_eq'
          have hr_cCT : r ∈ crossCT2 :=
            Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hrCTr, hcr_r⟩
          have hmin_r := hs₂_min r hr_cCT
          obtain ⟨_, _, c', d', hcd', u'', _, _, hxeq''⟩ := hlParam_spec r hr_cCT
          have hl_eq_r : lParam r = 1 - t := by
            rw [hrcd] at hcd' hcr_r
            rcases Sym2.eq_iff.mp hcd' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hlParam_uniq rfl hcr_r hxeq'' hm_eq'
            · exact hlParam_uniq rfl hcr_r (μ₁ := 1 - u'') (by
                rw [hxeq'']; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
                hm_eq'
          linarith
        -- Perform Flip 2 on `s(q'', p')` and `s(q_other, w)`!
        set CT_rr := CT_r.erase s(q_other, w)
        have hsplit2 : (s(p, p'') ::ₘ CC_r) + (s(q'', p') ::ₘ CT_r) =
            s(q'', p') ::ₘ s(q_other, w) ::ₘ ((s(p, p'') ::ₘ CC_r) + CT_rr) := by
          have h2 : CT_r = s(q_other, w) ::ₘ CT_rr := (Multiset.cons_erase hs₂CT_r).symm
          rw [h2, Multiset.add_cons, Multiset.add_cons, Multiset.cons_swap]
        refine ReachableR.step hsplit2 hcr_2 (fun u₁ u₂ hf2 ↦ ?_)
        have hqp'_conv : ∀ z ∈ s(q'', p'), z ∈ convexHull ℝ (C : Set Point) := fun z hz ↦ by
          rcases Sym2.mem_iff.mp hz with rfl | rfl
          · exact hq''_in
          · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hp'C)
        have hqw_conv : ∀ z ∈ s(q_other, w), z ∈ convexHull ℝ (C : Set Point) := fun z hz ↦
          mem_convexHull_of_isCTSeg hq_in hq'_in (hCT_r_isCT s(q_other, w) hs₂CT_r) hz
        rcases isFlipOutcome_pair_eq hf2 with hpair2A | hpair2B
        · -- **Choice 2 (`{u₁, u₂} = {s(q'', q_other), s(p', w)}`)**: adds `s(q, q')` to `TT`,
          -- `s(p', w)` to `CC`, and `CT_rr` has 2 fewer segments!
          have hqq'_eq : s(q'', q_other) = s(q, q') := by
            rcases hq_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact Sym2.eq_swap
          have hstate2A : u₁ ::ₘ u₂ ::ₘ ((s(p, p'') ::ₘ CC_r) + CT_rr) =
              ((s(p', w) ::ₘ s(p, p'') ::ₘ CC_r) + CT_rr) + {s(q, q')} := by
            have hperm : ({u₁, u₂} : Multiset (Sym2 Point)) = {s(p', w), s(q, q')} := by
              rw [hpair2A, hqq'_eq]; exact Multiset.pair_comm _ _
            have hrhs : ((s(p', w) ::ₘ s(p, p'') ::ₘ CC_r) + CT_rr) + {s(q, q')} =
                s(q, q') ::ₘ s(p', w) ::ₘ ((s(p, p'') ::ₘ CC_r) + CT_rr) := by
              rw [add_comm _ {s(q, q')}, Multiset.singleton_add, Multiset.cons_add]
            rw [hrhs]
            rcases eq_pair_or_swap hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Multiset.cons_swap _ _ _
            · rfl
          rw [hstate2A]
          -- `s(p', w)` crosses 0 segments of `CC_r` (by `not_segCross_cap_chord`) and 0 of `s(p,
          -- p'')`!
          have hno_p'w_CCr : ∀ r ∈ CC_r, ¬ SegCross s(p', w) r := fun r hr ↦ by
            have hmem_sw : s(p', p) ∈ CC := by rwa [Sym2.eq_swap (a := p') (b := p)]
            have hout_sw : isOutermost q q' s(p', p) := by rwa [Sym2.eq_swap (a := p') (b := p)]
            have hmin_sw : ∀ r' ∈ CC, isOutermost q q' r' → (∃ s ∈ CT, SegCross r' s) →
                outDepth C q s(p', p) ≤ outDepth C q r' := by
              rw [Sym2.eq_swap (a := p') (b := p)]; exact hmin_s₀
            have hcap_sw : w ∈ outCap C q p' p := by rwa [outCap_symm]
            have hr_sw : r ∈ CC.erase s(p', p) := by rwa [Sym2.eq_swap (a := p') (b := p)]
            exact not_segCross_cap_chord hconv hq_in hq'_in hqq' hgen hvCC hcfCC hp'C hpC hpp'.symm
              hmem_sw hout_sw hmin_sw hqo_or hcap_sw (Multiset.mem_of_mem_erase hs₂CT_r) hr_sw
          have hno_p'w : ∀ r ∈ s(p, p'') ::ₘ CC_r, ¬ SegCross s(p', w) r := fun r hr ↦ by
            rcases Multiset.mem_cons.mp hr with rfl | hr'
            · exact fun h ↦ hno_pp''_p'w h.symm
            · exact hno_p'w_CCr r hr'
          have hw_out' : 0 < orient q q' p' * orient q q' w := by
            have hw_out := cap_same_side_of_outermost hconv hq_in hq'_in hqq' hgen hpC hp'C hwC hpp'
              hs₀_out' (mem_outCap_iff.mp hw_cap).2
            have hp_ne0 : orient q q' p ≠ 0 := fun h0 ↦ by
              rw [isOutermost_mk, h0, zero_mul] at hs₀_out; linarith
            have hmul := mul_pos hs₀_out' hw_out
            have heq : (orient q q' p * orient q q' p') * (orient q q' p * orient q q' w) =
                (orient q q' p * orient q q' p) * (orient q q' p' * orient q q' w) := by ring
            rw [heq] at hmul
            exact (mul_pos_iff.mp hmul).resolve_right
              (fun h ↦ by nlinarith [mul_self_pos.mpr hp_ne0]) |>.2
          have hchi_drop2A : chiOuter q q' (s(p', w) ::ₘ s(p, p'') ::ₘ CC_r) CT_rr ≤ k := by
            have hrest_le : chiOuter q q' CC_r CT_rr ≤ chiOuter q q' CC_r CT :=
              chiOuter_le_of_forall_card_le (fun r _ _ ↦ Multiset.card_le_card
                (Multiset.filter_le_filter _
                  ((Multiset.erase_le _ _).trans (Multiset.erase_le _ _))))
            have hpp''_0 : (CT_rr.filter (SegCross s(p, p''))).card = 0 :=
              Multiset.card_eq_zero.mpr (Multiset.filter_eq_nil.mpr (fun s hs ↦
                hno_ct_pp'' s (Multiset.mem_of_mem_erase hs)))
            have hp'w_lt : (CT_rr.filter (SegCross s(p', w))).card <
                (CT.filter (SegCross s(p, p'))).card := by
              rw [show CT = s(q'', p'') ::ₘ CT_r from (Multiset.cons_erase hs₁CT).symm,
                Multiset.filter_cons]; simp only [hcr_01, ↓reduceIte, Multiset.card_add,
                  Multiset.card_singleton]
              have hsub_f : CT_rr.filter (SegCross s(p', w)) ≤ CT_r.filter (SegCross s(p, p')) := by
                refine (Multiset.filter_le_filter _ (Multiset.erase_le _ _)).trans ?_
                refine Multiset.le_iff_count.mpr (fun s ↦ ?_)
                by_cases hs_in : s ∈ CT_r
                · simp only [Multiset.count_filter]
                  split_ifs with h1 h2
                  · exact le_rfl
                  · exfalso; apply h2
                    obtain ⟨q_s, c_s, hq_s, hc_s, rfl⟩ := isCTSeg_iff.mp (hCT_r_isCT s hs_in)
                    have hp'w : p' ≠ w := fun h ↦ by
                      subst h; exact h1.not_isDiag_left (Sym2.mk_isDiag_iff.mpr rfl)
                    have hc_cap1 : c_s ∈ outCap C q p' w :=
                      mem_outCap_of_segCross_outermost hconv hq_in hq'_in hgen hp'C hwC hc_s
                        hq_s hw_out' h1
                    have hcap_sub : outCap C q p' w ⊆ outCap C q p p' := by
                      rw [← outCap_symm]
                      exact outCap_subset_of_endpoints_in_cap hconv hq_in hwC hp'C hp'w.symm hpq_ne
                        (mem_outCap_iff.mp hw_cap).2 (by rw [orient_self_right, zero_mul])
                    have hc_cap0 := (mem_outCap_iff.mp (hcap_sub hc_cap1)).2
                    have hqs_in : q_s ∈ convexHull ℝ (C : Set Point) := by
                      rcases hq_s with rfl | rfl <;> assumption
                    have hneg_qs : orient p p' q_s * orient p p' c_s < 0 := by
                      rcases hq_s with hq_s | hq_s
                      · rw [hq_s]; linarith
                      · rw [hq_s]
                        have hmul := mul_neg_of_neg_of_pos hc_cap0 hsame_pp'
                        have heq : (orient p p' c_s * orient p p' q) *
                            (orient p p' q * orient p p' q') =
                            (orient p p' q * orient p p' q) *
                            (orient p p' q' * orient p p' c_s) := by ring
                        rw [heq] at hmul
                        exact (mul_neg_iff.mp hmul).resolve_right
                          (fun h ↦ by nlinarith [mul_self_pos.mpr hpq_ne]) |>.2
                    exact (segCross_iff_lineCrossSeg_of_chord_in_conv hconv hpC hp'C hpp' hqs_in
                      (subset_convexHull ℝ _ (Finset.mem_coe.mpr hc_s))).mpr
                      ((lineCrossSeg_lineThrough_iff hpp' q_s c_s).mpr hneg_qs)
                  · exact Nat.zero_le _
                  · exact le_rfl
                · rw [Multiset.count_eq_zero_of_notMem
                    (fun h ↦ hs_in (Multiset.mem_of_mem_filter h))]
                  exact Nat.zero_le _
              have := Multiset.card_le_card hsub_f; omega
            have hCC_eq : CC = s(p, p') ::ₘ CC_r := (Multiset.cons_erase hs₀CC).symm
            have hw_out'_m : isOutermost q q' s(p', w) := (isOutermost_mk ..).mpr hw_out'
            rw [hCC_eq, chiOuter_cons] at hchi; simp only [hs₀_out, ↓reduceIte] at hchi
            rw [chiOuter_cons, chiOuter_cons]; simp only [hw_out'_m, hp''_out_m, ↓reduceIte,
              hpp''_0, zero_add]
            omega
          have hvCC_2A : IsValidMultigraph C (s(p', w) ::ₘ s(p, p'') ::ₘ CC_r) := by
            rw [isValidMultigraph_iff]
            refine ⟨hvCC.generalPosition, fun s hs ↦ ?_⟩
            rcases Multiset.mem_cons.mp hs with rfl | hr
            · refine ⟨?_, fun p0 hp0 ↦ by rcases Sym2.mem_iff.mp hp0 with rfl | rfl <;> assumption⟩
              rw [Sym2.mk_isDiag_iff]
              exact fun h ↦ not_segCross_of_shared_endpoint (p := p') (by simp)
                (by rw [← h]; simp) hcr_2
            · exact ⟨hvCC_B.not_isDiag hr, fun p0 hp0 ↦ hvCC_B.mem_endpoints hr hp0⟩
          have hCT_rr_card : CT_rr.card + 2 = CT.card := by
            rw [show CT = s(q'', p'') ::ₘ CT_r from (Multiset.cons_erase hs₁CT).symm,
              show CT_r = s(q_other, w) ::ₘ CT_rr from (Multiset.cons_erase hs₂CT_r).symm,
              Multiset.card_cons, Multiset.card_cons]
          have hsub := ih (s(p', w) ::ₘ s(p, p'') ::ₘ CC_r) CT_rr hchi_drop2A hvCC_2A
            (crossingFree_cons_of hcfCC_B hno_p'w)
            (fun s hs ↦ hCT_r_isCT s (Multiset.mem_of_mem_erase hs))
            (hCT_r_cf.mono (Multiset.erase_le _ _))
          exact (hsub.add_right (U := {s(q, q')})).mono_pred
            (fun W ⟨W', hW, CC', CT', TT', hW', hv', hcf', hct', hcfct', htt', h0, hc1, hc2⟩ ↦
              ⟨CC', CT', s(q, q') ::ₘ TT', by
                rw [hW, hW', add_comm _ {s(q, q')}, Multiset.singleton_add, Multiset.add_cons],
                hv', hcf', hct', hcfct', fun s hs ↦ by
                  rcases Multiset.mem_cons.mp hs with rfl | hs'
                  · exact isTTSeg_iff.mpr rfl
                  · exact htt' s hs',
                h0, by omega, by rw [Multiset.card_cons]; omega⟩)
        · -- **Choice 1 (`{u₁, u₂} = {s(q'', w), s(p', q_other)}`)**: restores `CT` crossing-free!
          have hstate2B : u₁ ::ₘ u₂ ::ₘ ((s(p, p'') ::ₘ CC_r) + CT_rr) =
              (s(p, p'') ::ₘ CC_r) + (s(q'', w) ::ₘ s(q_other, p') ::ₘ CT_rr) := by
            have hperm : ({u₁, u₂} : Multiset (Sym2 Point)) = {s(q'', w), s(q_other, p')} := by
              rw [hpair2B, Sym2.eq_swap (a := p') (b := q_other)]
            rcases eq_pair_or_swap hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [Multiset.add_cons, Multiset.add_cons]
            · rw [Multiset.cons_swap, Multiset.add_cons, Multiset.add_cons]
          rw [hstate2B]
          -- (1) `s(q'', w)` and `s(q_other, p')` do not cross each other!
          have hno_2B_self : ¬ SegCross s(q'', w) s(q_other, p') := by
            have hno_u := hf2.not_segCross_out
            have hperm : ({u₁, u₂} : Multiset (Sym2 Point)) = {s(q'', w), s(q_other, p')} := by
              rw [hpair2B, Sym2.eq_swap (a := p') (b := q_other)]
            rcases eq_pair_or_swap hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hno_u
            · exact fun h ↦ hno_u h.symm
          -- (2) Neither `s(q'', w)` nor `s(q_other, p')` crosses any `s ∈ CT_rr`!
          have hno_2B_CT : ∀ s ∈ CT_rr,
              ¬ SegCross s(q'', w) s ∧ ¬ SegCross s(q_other, p') s := by
            intro s hs
            obtain ⟨q_s, c_s, hq_s, hc_s, rfl⟩ :=
              isCTSeg_iff.mp (hCT_r_isCT s (Multiset.mem_of_mem_erase hs))
            by_cases hqs_eq : q_s = q''
            · subst hqs_eq
              -- Use `not_segCross_flip_q_any`!
              have hno_qw : ¬ SegCross s(q_s, c_s) s(q_other, w) :=
                crossingFree_iff.mp hCT_r_cf _ (Multiset.mem_of_mem_erase hs) _ hs₂CT_r
              have ⟨h1, h2⟩ := not_segCross_flip_q_any hcr2 hno_qw hf2
              have hperm : ({u₁, u₂} : Multiset (Sym2 Point)) = {s(q_s, w), s(q_other, p')} := by
                rw [hpair2B, Sym2.eq_swap (a := p') (b := q_other)]
              rcases eq_pair_or_swap hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨fun h ↦ h1 h.symm, fun h ↦ h2 h.symm⟩
              · exact ⟨fun h ↦ h2 h.symm, fun h ↦ h1 h.symm⟩
            · have hqs_qo : q_s = q_other := by
                rcases hq_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hq_s with rfl | rfl
                · exact absurd rfl hqs_eq
                · rfl
                · rfl
                · exact absurd rfl hqs_eq
              subst hqs_qo
              refine ⟨?_, not_segCross_of_shared_endpoint (p := q_s) (by simp) (by simp)⟩
              -- Prove `¬ SegCross s(q'', w) s(q_s, c_s)` via `not_segCross_triangle_exit` on
              -- `CT_r'`!
              by_cases hcw : c_s = w
              · subst hcw; exact not_segCross_of_shared_endpoint (p := c_s) (by simp) (by simp)
              have hne_s2 : s(q_s, w) ≠ s(q'', p') := fun h ↦ hcr_2.ne h.symm
              have hs₂_in' : s(w, q_s) ∈ CT_r' := by
                rw [Sym2.eq_swap (a := w) (b := q_s)]
                exact Multiset.mem_filter.mpr ⟨hs₂CT_r, hne_s2⟩
              have hne_s_eq : s(q_s, c_s) ≠ s(w, q_s) := fun h ↦ by
                have hmem : c_s ∈ s(w, q_s) := by rw [← h]; simp
                rcases Sym2.mem_iff.mp hmem with rfl | rfl
                · exact hcw rfl
                · rcases hq_s with rfl | rfl
                  · exact hq_notC hc_s
                  · exact hq'_notC hc_s
              have hs_in' : s(q_s, c_s) ∈ CT_r'.erase s(w, q_s) := by
                have hne_s : s(q_s, c_s) ≠ s(q'', p') := fun h ↦ by
                  have : q'' ∈ s(q_s, c_s) := by rw [h]; simp
                  rcases Sym2.mem_iff.mp this with h1 | h1
                  · exact hqs_eq h1.symm
                  · rcases hq'' with rfl | rfl
                    · exact hq_notC (h1 ▸ hc_s)
                    · exact hq'_notC (h1 ▸ hc_s)
                exact (Multiset.mem_erase_of_ne hne_s_eq).mpr
                  (Multiset.mem_filter.mpr ⟨Multiset.mem_of_mem_erase hs, hne_s⟩)
              have hy_eq_rev : (1 - (1 - lStar)) • p' + (1 - lStar) • q'' =
                  (1 - (1 - μStar)) • w + (1 - μStar) • q_s := by
                have h1 : (1 - (1 - lStar)) • p' + (1 - lStar) • q'' =
                    (1 - lStar) • q'' + lStar • p' := by
                  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
                rw [h1, hy_eq]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                ring
              have hyStar_in : (1 - lStar) • q'' + lStar • p' ∈ convexHull ℝ (C : Set Point) :=
                convex_convexHull ℝ _ hq''_in (subset_convexHull ℝ _ (Finset.mem_coe.mpr hp'C))
                  (by linarith) hl0.le (by ring)
              have hcs_ne_yStar : c_s ≠ (1 - lStar) • q'' + lStar • p' := fun h ↦ by
                by_cases hcp' : c_s = p'
                · subst hcp'
                  have h1 : (1 - lStar) • (q'' - c_s) = 0 := by
                    have h2 : (1 - lStar) • q'' + lStar • c_s - c_s =
                        (1 - lStar) • (q'' - c_s) := by
                      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
                        smul_eq_mul]; ring
                    rw [← h2, ← h, sub_self]
                  rcases smul_eq_zero.mp h1 with h0 | h0
                  · linarith
                  · have hqeq : q'' = c_s := sub_eq_zero.mp h0
                    rcases hq'' with rfl | rfl
                    · exact hq_notC (hqeq ▸ hc_s)
                    · exact hq'_notC (hqeq ▸ hc_s)
                · exact notMem_openSegment_convexHull_of_isInConvexPosition hconv hc_s hq''_in
                    (fun h1 ↦ by rcases hq'' with rfl | rfl <;> [exact hq_notC (h1 ▸ hc_s);
                      exact hq'_notC (h1 ▸ hc_s)])
                    (subset_convexHull ℝ _ ⟨Finset.mem_coe.mpr hp'C, Ne.symm hcp'⟩)
                    ⟨1 - lStar, lStar, by linarith, hl0, by ring, h.symm⟩
              refine not_segCross_triangle_exit (hCT_r_cf.mono (Multiset.filter_le _ _))
                hs₂_in' hs_in' (by linarith) (by linarith) (by linarith) (by linarith) hy_eq_rev
                hcr2.swap_left.swap_right hmax_p'q'' ?_ ?_
              · intro _ _ hmem
                have hpa_ne : orient q'' w ((1 - (1 - lStar)) • p' + (1 - lStar) • q'') ≠ 0 := by
                  have h1 : (1 - (1 - lStar)) • p' + (1 - lStar) • q'' =
                      (1 - lStar) • q'' + lStar • p' := by
                    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
                  rw [h1, orient_affine_comb, orient_self_left, mul_zero, zero_add]
                  intro h0
                  have hp'0 : orient q'' w p' = 0 := (mul_eq_zero.mp h0).resolve_left hl0.ne'
                  have hsw : orient q'' p' w = 0 := by rw [orient_swap_right]; linarith
                  have := hcr2.left_lt; rw [hsw, mul_zero] at this; linarith
                exact notMem_tri_other_endpoint (by linarith) (by linarith) hy_eq_rev hpa_ne hmem
              · intro hne_q'' hne_w hmem
                have hfin : ({q'', w, (1 - (1 - lStar)) • p' + (1 - lStar) • q''} : Set Point) =
                    (({q'', w, (1 - lStar) • q'' + lStar • p'} : Finset Point) : Set Point) := by
                  have heq : (1 - (1 - lStar)) • p' + (1 - lStar) • q'' =
                      (1 - lStar) • q'' + lStar • p' := by
                    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
                  rw [heq]; simp
                rw [hfin] at hmem
                exact notMem_convexHull_of_subset_convexHull_ne hconv hc_s
                  (fun y hy ↦ by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                    rcases hy with rfl | rfl | rfl
                    · exact hq''_in
                    · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hwC)
                    · exact hyStar_in)
                  (fun y hy ↦ by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                    rcases hy with rfl | rfl | rfl
                    · exact hne_q''.symm
                    · exact hne_w.symm
                    · exact hcs_ne_yStar.symm)
                  hmem
          -- (3) `chiOuter` strictly drops: `chiOuter q q' (s(p, p'') ::ₘ CC_r) CT_new ≤ k`!
          set CT_new := s(q'', w) ::ₘ s(q_other, p') ::ₘ CT_rr
          have hfl2_chord : ∀ a b : Point, a ∈ C → b ∈ C → a ≠ b →
              (if SegCross s(a, b) s(q'', w) then 1 else 0) +
              (if SegCross s(a, b) s(q_other, p') then 1 else 0) ≤
              (if SegCross s(a, b) s(q'', p') then 1 else 0) +
              (if SegCross s(a, b) s(q_other, w) then 1 else 0) := by
            intro a b haC hbC hab
            have hfl := chord_segCross_flip_le hconv haC hbC hab hf2 hqp'_conv hqw_conv
            have hperm : ({u₁, u₂} : Multiset (Sym2 Point)) = {s(q'', w), s(q_other, p')} := by
              rw [hpair2B, Sym2.eq_swap (a := p') (b := q_other)]
            rcases eq_pair_or_swap hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hfl
            · omega
          have hchi_drop2B : chiOuter q q' (s(p, p'') ::ₘ CC_r) CT_new ≤ k := by
            have hrest_le : chiOuter q q' CC_r CT_new ≤ chiOuter q q' CC_r CT := by
              refine chiOuter_le_of_forall_card_le (fun r hr _ ↦ ?_)
              have hrCC : r ∈ CC := Multiset.mem_of_mem_erase hr
              induction r using Sym2.ind with | _ a b =>
              have haC : a ∈ C := hvCC.mem_endpoints hrCC (by simp)
              have hbC : b ∈ C := hvCC.mem_endpoints hrCC (by simp)
              have hab : a ≠ b := fun h ↦ by
                subst h; exact hvCC.not_isDiag hrCC (Sym2.mk_isDiag_iff.mpr rfl)
              have h1 := hqp'_le_r s(a, b) hr
              have h2 := hfl2_chord a b haC hbC hab
              rw [show CT = s(q'', p'') ::ₘ CT_r from (Multiset.cons_erase hs₁CT).symm,
                show CT_r = s(q_other, w) ::ₘ CT_rr from (Multiset.cons_erase hs₂CT_r).symm]
              dsimp only [CT_new]
              simp only [Multiset.filter_cons]
              split_ifs at h1 h2 ⊢ <;> simp only [Multiset.card_add, Multiset.card_singleton,
                zero_add] <;> omega
            have hpp''_ne : p ≠ p'' := fun h ↦ by
              subst h; exact not_segCross_of_shared_endpoint (p := p) (by simp) (by simp) hcr_01
            have hpp''_2B : (CT_new.filter (SegCross s(p, p''))).card = 0 := by
              have hfl := hfl2_chord p p'' hpC hp''C hpp''_ne
              have hno_qw : ¬ SegCross s(p, p'') s(q_other, w) := hno_ct_pp'' _ hs₂CT_r
              simp only [hno_selfB, hno_qw, ↓reduceIte] at hfl
              have hno1 : ¬ SegCross s(p, p'') s(q'', w) := by
                intro hc; simp only [hc, ↓reduceIte] at hfl; omega
              have hno2 : ¬ SegCross s(p, p'') s(q_other, p') := by
                intro hc; simp only [hc, ↓reduceIte] at hfl; omega
              dsimp only [CT_new]
              rw [Multiset.filter_cons, Multiset.filter_cons]; simp only [hno1, hno2, ↓reduceIte,
                zero_add, Multiset.card_eq_zero]
              exact Multiset.filter_eq_nil.mpr (fun s hs ↦
                hno_ct_pp'' s (Multiset.mem_of_mem_erase hs))
            have hCC_eq : CC = s(p, p') ::ₘ CC_r := (Multiset.cons_erase hs₀CC).symm
            rw [hCC_eq, chiOuter_cons] at hchi; simp only [hs₀_out, ↓reduceIte] at hchi
            rw [chiOuter_cons]; simp only [hp''_out_m, ↓reduceIte, hpp''_2B, zero_add]
            have hpos : 0 < (CT.filter (SegCross s(p, p'))).card :=
              Multiset.card_pos_iff_exists_mem.mpr ⟨_, Multiset.mem_filter.mpr ⟨hs₁CT, hcr_01⟩⟩
            omega
          have hCT_new : ∀ s ∈ CT_new, isCTSeg C q q' s := fun s hs ↦ by
            rcases Multiset.mem_cons.mp hs with rfl | hs'
            · exact isCTSeg_iff.mpr ⟨q'', w, hq'', hwC, rfl⟩
            · rcases Multiset.mem_cons.mp hs' with rfl | hs''
              · exact isCTSeg_iff.mpr ⟨q_other, p', hqo_or, hp'C, rfl⟩
              · exact hCT_r_isCT s (Multiset.mem_of_mem_erase hs'')
          have hcfCT_new : CrossingFree CT_new := by
            refine crossingFree_cons_of (crossingFree_cons_of
              (hCT_r_cf.mono (Multiset.erase_le _ _)) (fun s hs ↦ (hno_2B_CT s hs).2))
              (fun s hs ↦ ?_)
            rcases Multiset.mem_cons.mp hs with rfl | hs'
            · exact hno_2B_self
            · exact (hno_2B_CT s hs').1
          have hcard_new : CT_new.card = CT.card := by
            rw [show CT = s(q'', p'') ::ₘ CT_r from (Multiset.cons_erase hs₁CT).symm,
              show CT_r = s(q_other, w) ::ₘ CT_rr from (Multiset.cons_erase hs₂CT_r).symm]
            dsimp only [CT_new]
            simp only [Multiset.card_cons]
          exact (ih (s(p,
            p'') ::ₘ CC_r) CT_new hchi_drop2B hvCC_B hcfCC_B hCT_new hcfCT_new).mono_pred
            (fun W ⟨CC', CT', TT', hW, hv', hcf', hct', hcfct', htt', h0, hc1, hc2⟩ ↦
              ⟨CC', CT', TT', hW, hv', hcf', hct', hcfct', htt', h0,
                hcard_new ▸ hc1, hcard_new ▸ hc2⟩)

end Papers.arxiv_2307_00853
