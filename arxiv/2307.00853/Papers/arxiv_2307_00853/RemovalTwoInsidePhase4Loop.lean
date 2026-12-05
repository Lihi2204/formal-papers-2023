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

public import Papers.arxiv_2307_00853.RemovalTwoInsidePhase4

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3.3 (Part 3b): Phase 4 Ear-Flip Induction for Theorem 3.5 (`thm:2InsideR`)

This module proves **`phase4_ear_loop`**, completing Phase 4 in at most
`phase4Phi tBound q q' CC_lc CT` removal-choice flips while leaving `Locked + CC_lc' + CT'`
completely crossing-free and preserving `CT'.card + TT'.card ≤ CT.card`.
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

/-- Uniqueness of the intersection point of two crossing segments. -/
theorem inter_point_unique {a b c d : Point} (hcr : ProperCross a b c d)
    {t₁ u₁ t₂ u₂ : ℝ}
    (h1 : (1 - t₁) • a + t₁ • b = (1 - u₁) • c + u₁ • d)
    (h2 : (1 - t₂) • a + t₂ • b = (1 - u₂) • c + u₂ • d) :
    (1 - t₁) • a + t₁ • b = (1 - t₂) • a + t₂ • b := by
  have hden : orient c d b - orient c d a ≠ 0 := fun h0 ↦ by
    have heq : orient c d b = orient c d a := sub_eq_zero.mp h0
    have := hcr.right_lt; rw [heq] at this; nlinarith [mul_self_nonneg (orient c d a)]
  have hor : ∀ t u : ℝ, (1 - t) • a + t • b = (1 - u) • c + u • d →
      orient c d a + t * (orient c d b - orient c d a) = 0 := fun t u heq ↦ by
    have h := congrArg (orient c d) heq
    rw [orient_affine_comb, orient_affine_comb, orient_self_left, orient_self_right] at h
    linarith
  have e1 := hor t₁ u₁ h1; have e2 := hor t₂ u₂ h2
  have ht : t₁ = t₂ := sub_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_right hden)
  rw [ht]

/-- Crossing-count monotonicity for a `CT`-segment against a `CT × CT` flip (`{s(q₁, p₁), s(q₂, p₂)}
→ {s(q₁, p₂), s(q₂, p₁)}`): every other `CT`-segment `r` crosses at most as many of the outputs as
of the inputs. -/
theorem ct_segCross_ct_flip_le {C : Finset Point} {q q' q₁ q₂ p₁ p₂ : Point}
    (hq_pair : (q₁ = q ∧ q₂ = q') ∨ (q₁ = q' ∧ q₂ = q))
    (hcr : ProperCross q₁ p₁ q₂ p₂)
    {t₁ t₂ : Sym2 Point} (hf : IsFlipOutcome s(q₁, p₁) s(q₂, p₂) t₁ t₂)
    (hpair : ({t₁, t₂} : Multiset (Sym2 Point)) = {s(q₁, p₂), s(q₂, p₁)})
    {r : Sym2 Point} (hr : isCTSeg C q q' r)
    [Decidable (SegCross r s(q₁, p₂))] [Decidable (SegCross r s(q₂, p₁))]
    [Decidable (SegCross r s(q₁, p₁))] [Decidable (SegCross r s(q₂, p₂))] :
    (if SegCross r s(q₁, p₂) then 1 else 0) + (if SegCross r s(q₂, p₁) then 1 else 0) ≤
    (if SegCross r s(q₁, p₁) then 1 else 0) + (if SegCross r s(q₂, p₂) then 1 else 0) := by
  obtain ⟨q_r, c_r, hq_r, _, rfl⟩ := isCTSeg_iff.mp hr
  have hcase : q_r = q₁ ∨ q_r = q₂ := by
    rcases hq_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hq_r with rfl | rfl <;> simp
  rcases hcase with rfl | rfl
  · have hno1 : ¬ SegCross s(q_r, c_r) s(q_r, p₂) :=
      not_segCross_of_shared_endpoint (p := q_r) (by simp) (by simp)
    by_cases hcr2 : SegCross s(q_r, c_r) s(q₂, p₂)
    · simp only [hno1, hcr2, ↓reduceIte]; split_ifs <;> omega
    · have ⟨h1, h2⟩ := not_segCross_flip_q_any hcr hcr2 hf
      have hno2 : ¬ SegCross s(q_r, c_r) s(q₂, p₁) := by
        rcases eq_pair_or_swap hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h2
        · exact h1
      simp only [hno1, hno2, ↓reduceIte]; omega
  · have hno2 : ¬ SegCross s(q_r, c_r) s(q_r, p₁) :=
      not_segCross_of_shared_endpoint (p := q_r) (by simp) (by simp)
    by_cases hcr1 : SegCross s(q_r, c_r) s(q₁, p₁)
    · simp only [hno2, hcr1, ↓reduceIte]; split_ifs <;> omega
    · have hf_sw : IsFlipOutcome s(q_r, p₂) s(q₁, p₁) t₁ t₂ := hf.symm_in
      have ⟨h1, h2⟩ := not_segCross_flip_q_any hcr.symm hcr1 hf_sw
      have hno1 : ¬ SegCross s(q_r, c_r) s(q₁, p₂) := by
        rcases eq_pair_or_swap hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h1
        · exact h2
      simp only [hno1, hno2, ↓reduceIte]; omega

/-- **Phase 4 (`phase4_ear_loop`)**: Eliminates all crossings in `CC_lc + CT` without ever
introducing crossings on `Locked` or inside `CC_lc`, in at most
`phase4Phi tBound q q' CC_lc CT` removal-choice flips. -/
theorem phase4_ear_loop {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C)
    {q q' : Point} (hq_in : q ∈ convexHull ℝ (C : Set Point))
    (hq'_in : q' ∈ convexHull ℝ (C : Set Point)) (hqq' : q ≠ q')
    (hq_notC : q ∉ C) (hq'_notC : q' ∉ C)
    (hgen : EuclideanSpace.InAffineGeneralPosition ((insert q (insert q' C) : Finset Point) :
      Set Point))
    (tBound : ℕ) :
    ∀ (k : ℕ) (Locked CC_lc CT : Multiset (Sym2 Point)),
      phase4Phi tBound q q' CC_lc CT ≤ k →
      IsValidMultigraph C Locked → CrossingFree Locked →
      (∀ r ∈ Locked, isOutermost q q' r) →
      IsValidMultigraph C CC_lc → CrossingFree CC_lc →
      (∀ s ∈ CC_lc, isLineCrossCC q q' s) →
      (∀ s ∈ CT, isCTSeg C q q' s) → CT.card ≤ tBound →
      (∀ r ∈ Locked, ∀ s ∈ CC_lc, ¬ SegCross r s) →
      (∀ r ∈ Locked, ∀ s ∈ CT, ¬ SegCross r s) →
      ReachableR
        (fun W ↦ ∃ Locked' CC_lc' CT' TT' : Multiset (Sym2 Point),
          W = Locked' + CC_lc' + CT' + TT' ∧
          IsValidMultigraph C Locked' ∧
          IsValidMultigraph C CC_lc' ∧
          (∀ s ∈ CT', isCTSeg C q q' s) ∧
          (∀ s ∈ TT', isTTSeg q q' s) ∧
          CrossingFree (Locked' + CC_lc' + CT') ∧
          CT'.card + TT'.card ≤ CT.card)
        (Locked + CC_lc + CT) k := by
  classical
  intro k
  induction k with
  | zero =>
    intro Locked CC_lc CT hphi hvL hcfL _ hvCC hcfCC _ hCT _ hno_LC hno_LT
    have hphi0 : phase4Phi tBound q q' CC_lc CT = 0 := Nat.eq_zero_of_le_zero hphi
    have hchi1 : chiCross CC_lc CT = 0 := by rw [phase4Phi_eq] at hphi0; omega
    have hchi2 : chiCross CT CT = 0 := by rw [phase4Phi_eq] at hphi0; omega
    have hno_CT_CT : CrossingFree CT := by
      rw [crossingFree_iff]; intro s₁ hs₁ s₂ hs₂ hcr
      have hCTeq : CT = s₁ ::ₘ CT.erase s₁ := (Multiset.cons_erase hs₁).symm
      rw [hCTeq, chiCross_cons_left] at hchi2
      have hpos : 0 < (CT.filter (SegCross s₁)).card :=
        Multiset.card_pos_iff_exists_mem.mpr ⟨s₂, Multiset.mem_filter.mpr ⟨hs₂, hcr⟩⟩
      rw [hCTeq] at hpos; omega
    have hno_CC_CT : ∀ s₁ ∈ CC_lc, ∀ s₂ ∈ CT, ¬ SegCross s₁ s₂ := fun s₁ hs₁ s₂ hs₂ hcr ↦ by
      have hCCeq : CC_lc = s₁ ::ₘ CC_lc.erase s₁ := (Multiset.cons_erase hs₁).symm
      rw [hCCeq, chiCross_cons_left] at hchi1
      have hpos : 0 < (CT.filter (SegCross s₁)).card :=
        Multiset.card_pos_iff_exists_mem.mpr ⟨s₂, Multiset.mem_filter.mpr ⟨hs₂, hcr⟩⟩
      omega
    have hcfAll : CrossingFree (Locked + CC_lc + CT) := by
      rw [crossingFree_iff]
      intro a ha b hb
      rcases Multiset.mem_add.mp ha with ha1 | haT <;>
        rcases Multiset.mem_add.mp hb with hb1 | hbT
      · rcases Multiset.mem_add.mp ha1 with haL | haC <;>
          rcases Multiset.mem_add.mp hb1 with hbL | hbC
        · exact crossingFree_iff.mp hcfL a haL b hbL
        · exact hno_LC a haL b hbC
        · exact fun h ↦ hno_LC b hbL a haC h.symm
        · exact crossingFree_iff.mp hcfCC a haC b hbC
      · rcases Multiset.mem_add.mp ha1 with haL | haC
        · exact hno_LT a haL b hbT
        · exact hno_CC_CT a haC b hbT
      · rcases Multiset.mem_add.mp hb1 with hbL | hbC
        · exact fun h ↦ hno_LT b hbL a haT h.symm
        · exact fun h ↦ hno_CC_CT b hbC a haT h.symm
      · exact crossingFree_iff.mp hno_CT_CT a haT b hbT
    exact ReachableR.done ⟨Locked, CC_lc, CT, 0, by simp, hvL, hvCC, hCT,
      fun _ h ↦ absurd h (Multiset.notMem_zero _), hcfAll, by simp⟩
  | succ k ih =>
    intro Locked CC_lc CT hphi hvL hcfL hL_out hvCC hcfCC hCC_lc hCT hCT_card hno_LC hno_LT
    set M := CC_lc + CT
    by_cases hcfM : CrossingFree M
    · have hcfAll : CrossingFree (Locked + CC_lc + CT) := by
        rw [crossingFree_iff]
        intro a ha b hb
        have hM_mem : ∀ x, x ∈ Locked + CC_lc + CT → x ∈ Locked ∨ x ∈ M := fun x hx ↦ by
          rcases Multiset.mem_add.mp hx with h1 | hT
          · rcases Multiset.mem_add.mp h1 with hL | hC
            · exact Or.inl hL
            · exact Or.inr (Multiset.mem_add.mpr (Or.inl hC))
          · exact Or.inr (Multiset.mem_add.mpr (Or.inr hT))
        have hno_LM : ∀ x ∈ Locked, ∀ y ∈ M, ¬ SegCross x y := fun x hx y hy ↦ by
          rcases Multiset.mem_add.mp hy with hC | hT
          · exact hno_LC x hx y hC
          · exact hno_LT x hx y hT
        rcases hM_mem a ha with haL | haM <;> rcases hM_mem b hb with hbL | hbM
        · exact crossingFree_iff.mp hcfL a haL b hbL
        · exact hno_LM a haL b hbM
        · exact fun h ↦ hno_LM b hbL a haM h.symm
        · exact crossingFree_iff.mp hcfM a haM b hbM
      exact ReachableR.done ⟨Locked, CC_lc, CT, 0, by simp, hvL, hvCC, hCT,
        fun _ h ↦ absurd h (Multiset.notMem_zero _), hcfAll, by simp⟩
    -- `M` has a crossing pair! Pick one maximizing `|orient q q' c|` and breaking ties by
    -- minimizing `outDepth C q s(p₁, p₂)`.
    have hM_kind : ∀ s ∈ M,
        (∃ a b : Point, a ∈ C ∧ b ∈ C ∧ isLineCrossCC q q' s(a, b) ∧ s = s(a, b)) ∨
        isCTSeg C q q' s := fun s hs ↦ by
      rcases Multiset.mem_add.mp hs with hC | hT
      · left
        induction s using Sym2.ind with | _ a b =>
        exact ⟨a, b, hvCC.mem_endpoints hC (by simp), hvCC.mem_endpoints hC (by simp),
          hCC_lc s(a, b) hC, rfl⟩
      · exact Or.inr (hCT s hT)
    let crossPairs : Finset (Sym2 Point × Sym2 Point) :=
      (M.toFinset ×ˢ M.toFinset).filter (fun pr ↦ SegCross pr.1 pr.2)
    have hne_cp : crossPairs.Nonempty := by
      rw [crossingFree_iff] at hcfM; push Not at hcfM
      obtain ⟨s₁, hs₁, s₂, hs₂, hcr⟩ := hcfM
      exact ⟨(s₁, s₂), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Multiset.mem_toFinset.mpr hs₁, Multiset.mem_toFinset.mpr hs₂⟩,
          hcr⟩⟩
    let interPt (pr : Sym2 Point × Sym2 Point) : Point :=
      if h : ∃ c : Point, ∃ a b d e : Point, pr.1 = s(a, b) ∧ pr.2 = s(d, e) ∧
          ∃ t u : ℝ, 0 < t ∧ t < 1 ∧ 0 < u ∧ u < 1 ∧
            c = (1 - t) • a + t • b ∧ c = (1 - u) • d + u • e then
        h.choose
      else 0
    have hinterPt_spec : ∀ pr ∈ crossPairs,
        ∃ a b d e : Point, pr.1 = s(a, b) ∧ pr.2 = s(d, e) ∧
          ∃ t u : ℝ, 0 < t ∧ t < 1 ∧ 0 < u ∧ u < 1 ∧
            interPt pr = (1 - t) • a + t • b ∧ interPt pr = (1 - u) • d + u • e := by
      intro pr hpr
      have hcr : SegCross pr.1 pr.2 := (Finset.mem_filter.mp hpr).2
      have hex : ∃ c : Point, ∃ a b d e : Point, pr.1 = s(a, b) ∧ pr.2 = s(d, e) ∧
          ∃ t u : ℝ, 0 < t ∧ t < 1 ∧ 0 < u ∧ u < 1 ∧
            c = (1 - t) • a + t • b ∧ c = (1 - u) • d + u • e := by
        rcases pr with ⟨s₁, s₂⟩
        induction s₁ using Sym2.ind with | _ a b =>
        induction s₂ using Sym2.ind with | _ d e =>
        obtain ⟨t, u, ht0, ht1, hu0, hu1, heq⟩ := ((segCross_mk ..).mp hcr).exists_inter_params
        exact ⟨(1 - t) • a + t • b, a, b, d, e, rfl, rfl, t, u, ht0, ht1, hu0, hu1, rfl, heq⟩
      simp only [interPt, hex, ↓reduceDIte]
      exact hex.choose_spec
    have hinterPt_eq : ∀ {s₁ s₂ : Sym2 Point} {a b d e : Point},
        s₁ = s(a, b) → s₂ = s(d, e) → SegCross s₁ s₂ →
        s₁ ∈ M → s₂ ∈ M →
        ∀ {t u : ℝ}, 0 < t → t < 1 → 0 < u → u < 1 →
          (1 - t) • a + t • b = (1 - u) • d + u • e →
          interPt (s₁, s₂) = (1 - t) • a + t • b := by
      intro s₁ s₂ a b d e h1 h2 hcr hs₁M hs₂M t u ht0 ht1 hu0 hu1 heq
      have hpr : (s₁, s₂) ∈ crossPairs := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Multiset.mem_toFinset.mpr hs₁M, Multiset.mem_toFinset.mpr hs₂M⟩,
          hcr⟩
      obtain ⟨a', b', d', e', h1', h2', t', u', ht'0, ht'1, hu'0, hu'1, hc1, hc2⟩ :=
        hinterPt_spec (s₁, s₂) hpr
      rw [h1] at h1' hcr; rw [h2] at h2' hcr
      have hcr' : ProperCross a b d e := (segCross_mk ..).mp hcr
      have hcomb1 : ∃ t'' : ℝ, interPt (s₁, s₂) = (1 - t'') • a + t'' • b := by
        rcases Sym2.eq_iff.mp h1' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨t', hc1⟩
        · refine ⟨1 - t', ?_⟩
          rw [hc1]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hcomb2 : ∃ u'' : ℝ, interPt (s₁, s₂) = (1 - u'') • d + u'' • e := by
        rcases Sym2.eq_iff.mp h2' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨u', hc2⟩
        · refine ⟨1 - u', ?_⟩
          rw [hc2]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      obtain ⟨t'', ht''⟩ := hcomb1; obtain ⟨u'', hu''⟩ := hcomb2
      rw [ht'']
      exact inter_point_unique hcr' (ht''.symm.trans hu'') heq
    -- Every crossing point in `crossPairs` has `0 < |orient q q' (interPt pr)|`!
    have hheight_pos : ∀ pr ∈ crossPairs, 0 < |orient q q' (interPt pr)| := by
      intro pr hpr
      obtain ⟨hprod, hcr⟩ := Finset.mem_filter.mp hpr
      obtain ⟨hs1f, hs2f⟩ := Finset.mem_product.mp hprod
      have hs1M := Multiset.mem_toFinset.mp hs1f
      have hs2M := Multiset.mem_toFinset.mp hs2f
      obtain ⟨a, b, d, e, h1, h2, t, u, ht0, ht1, hu0, hu1, hc1, hc2⟩ := hinterPt_spec pr hpr
      have hct_one : pr.1 ∈ CT ∨ pr.2 ∈ CT := by
        rcases Multiset.mem_add.mp hs1M with h1C | h1T
        · rcases Multiset.mem_add.mp hs2M with h2C | h2T
          · exact absurd hcr (crossingFree_iff.mp hcfCC _ h1C _ h2C)
          · exact Or.inr h2T
        · exact Or.inl h1T
      have hne0_of_ct : ∀ {s : Sym2 Point} {x y : Point} {r : ℝ}, s ∈ CT → s = s(x, y) →
          0 < r → r < 1 → orient q q' ((1 - r) • x + r • y) ≠ 0 := by
        intro s x y r hsT hsxy hr0 hr1
        obtain ⟨q₁, c₁, hq₁, hc₁, hs_eq⟩ := isCTSeg_iff.mp (hCT s hsT)
        rw [hs_eq] at hsxy
        have hc₁_ne0 : orient q q' c₁ ≠ 0 :=
          orient_ne_zero_of_inAffineGeneralPosition hgen
            (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
            (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
            (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hc₁)))
            hqq' (fun h ↦ hq_notC (h ▸ hc₁)) (fun h ↦ hq'_notC (h ▸ hc₁))
        have hq₁0 : orient q q' q₁ = 0 := by
          rcases hq₁ with hq₁ | hq₁ <;> rw [hq₁]
          · exact orient_self_left q q'
          · exact orient_self_right q q'
        rw [orient_affine_comb]
        rcases Sym2.eq_iff.mp hsxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hq₁0, mul_zero, zero_add]; exact mul_ne_zero hr0.ne' hc₁_ne0
        · rw [hq₁0, mul_zero, add_zero]; exact mul_ne_zero (by linarith) hc₁_ne0
      rw [abs_pos]
      rcases hct_one with h1T | h2T
      · rw [hc1]; exact hne0_of_ct h1T h1 ht0 ht1
      · rw [hc2]; exact hne0_of_ct h2T h2 hu0 hu1
    let heightFn (pr : Sym2 Point × Sym2 Point) : ℝ := |orient q q' (interPt pr)|
    obtain ⟨pr_max, hpr_max_mem, hpr_max⟩ := Finset.exists_max_image crossPairs heightFn hne_cp
    set maxH := heightFn pr_max
    let maxPairs : Finset (Sym2 Point × Sym2 Point) :=
      crossPairs.filter (fun pr ↦ heightFn pr = maxH)
    have hne_mp : maxPairs.Nonempty := ⟨pr_max, Finset.mem_filter.mpr ⟨hpr_max_mem, rfl⟩⟩
    let upPt (s : Sym2 Point) (sgn : ℝ) : Point :=
      if h : ∃ p ∈ C, p ∈ s ∧ 0 < sgn * orient q q' p then h.choose else 0
    have hupPt_eq : ∀ {s : Sym2 Point} {x_lo p_hi : Point} {sgn : ℝ},
        s = s(x_lo, p_hi) → p_hi ∈ C → 0 < sgn * orient q q' p_hi →
        sgn * orient q q' x_lo ≤ 0 → upPt s sgn = p_hi := by
      intro s x_lo p_hi sgn hs hpC hp_pos hx_le
      have hex : ∃ p ∈ C, p ∈ s ∧ 0 < sgn * orient q q' p := ⟨p_hi, hpC, by rw [hs]; simp, hp_pos⟩
      simp only [upPt, hex, ↓reduceDIte]
      have hspec := hex.choose_spec
      have hmem_s : hex.choose ∈ s(x_lo, p_hi) := hs ▸ hspec.2.1
      rcases Sym2.mem_iff.mp hmem_s with h1 | h1
      · exfalso; rw [h1] at hspec; linarith
      · exact h1
    let pairDepth (pr : Sym2 Point × Sym2 Point) : ℕ :=
      let sgn : ℝ := if 0 < orient q q' (interPt pr) then 1 else -1
      outDepth C q s(upPt pr.1 sgn, upPt pr.2 sgn)
    obtain ⟨pr₀, hpr₀_mp, hpr₀_min⟩ := Finset.exists_min_image maxPairs pairDepth hne_mp
    obtain ⟨hpr₀_cp, hpr₀_h⟩ := Finset.mem_filter.mp hpr₀_mp
    obtain ⟨hpr₀_prod, hcr₀⟩ := Finset.mem_filter.mp hpr₀_cp
    obtain ⟨hs₁f, hs₂f⟩ := Finset.mem_product.mp hpr₀_prod
    have hs₁M : pr₀.1 ∈ M := Multiset.mem_toFinset.mp hs₁f
    have hs₂M : pr₀.2 ∈ M := Multiset.mem_toFinset.mp hs₂f
    obtain ⟨a₀, b₀, d₀, e₀, h1₀, h2₀, t₀, u₀, ht₀0, ht₀1, hu₀0, hu₀1, hc1₀, hc2₀⟩ :=
      hinterPt_spec pr₀ hpr₀_cp
    set sgn : ℝ := if 0 < orient q q' (interPt pr₀) then 1 else -1
    have hsgn : sgn = 1 ∨ sgn = -1 := by dsimp only [sgn]; split_ifs <;> simp
    have hc₀_pos : 0 < sgn * orient q q' (interPt pr₀) := by
      have hpos := hheight_pos pr₀ hpr₀_cp
      dsimp only [sgn]
      split_ifs with h
      · linarith
      · have hneg : orient q q' (interPt pr₀) < 0 := by
          rcases lt_or_gt_of_ne (abs_pos.mp hpos) with hlt | hgt
          · exact hlt
          · exact absurd hgt h
        linarith
    have hc₀_abs : sgn * orient q q' (interPt pr₀) = maxH := by
      rw [← hpr₀_h]; dsimp only [heightFn, sgn]
      split_ifs with h
      · rw [one_mul, abs_of_pos h]
      · have hneg : orient q q' (interPt pr₀) < 0 := by
          rcases lt_or_gt_of_ne (abs_pos.mp (hheight_pos pr₀ hpr₀_cp)) with hlt | hgt
          · exact hlt
          · exact absurd hgt h
        rw [abs_of_neg hneg]; ring
    obtain ⟨x₁, p₁, hs₁_eq, hp₁C, hp₁_gt, hx₁_le, _⟩ :=
      exists_upper_endpoint_of_cross hq_notC hq'_notC (hM_kind pr₀.1 hs₁M) h1₀ ht₀0 ht₀1 hsgn
        (by rwa [← hc1₀])
    obtain ⟨x₂, p₂, hs₂_eq, hp₂C, hp₂_gt, hx₂_le, _⟩ :=
      exists_upper_endpoint_of_cross hq_notC hq'_notC (hM_kind pr₀.2 hs₂M) h2₀ hu₀0 hu₀1 hsgn
        (by rwa [← hc2₀])
    have hc_t1 : ∃ t₁ : ℝ, 0 < t₁ ∧ t₁ < 1 ∧ interPt pr₀ = (1 - t₁) • x₁ + t₁ • p₁ := by
      rw [h1₀] at hs₁_eq
      rcases Sym2.eq_iff.mp hs₁_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨t₀, ht₀0, ht₀1, hc1₀⟩
      · refine ⟨1 - t₀, by linarith, by linarith, ?_⟩
        rw [hc1₀]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hc_t2 : ∃ t₂ : ℝ, 0 < t₂ ∧ t₂ < 1 ∧ interPt pr₀ = (1 - t₂) • x₂ + t₂ • p₂ := by
      rw [h2₀] at hs₂_eq
      rcases Sym2.eq_iff.mp hs₂_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨u₀, hu₀0, hu₀1, hc2₀⟩
      · refine ⟨1 - u₀, by linarith, by linarith, ?_⟩
        rw [hc2₀]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    obtain ⟨t₁, ht₁0, ht₁1, hc_eq1⟩ := hc_t1
    obtain ⟨t₂, ht₂0, ht₂1, hc_eq2⟩ := hc_t2
    have hcr12 : ProperCross x₁ p₁ x₂ p₂ := by
      rw [hs₁_eq, hs₂_eq] at hcr₀; exact (segCross_mk ..).mp hcr₀
    have hmax_h : ∀ r₁ ∈ M, ∀ r₂ ∈ M, ∀ a₁ b₁ a₂ b₂ : Point,
        r₁ = s(a₁, b₁) → r₂ = s(a₂, b₂) → ProperCross a₁ b₁ a₂ b₂ →
        ∀ u₁ u₂ : ℝ, 0 < u₁ → u₁ < 1 → 0 < u₂ → u₂ < 1 →
          (1 - u₁) • a₁ + u₁ • b₁ = (1 - u₂) • a₂ + u₂ • b₂ →
          |orient q q' ((1 - u₁) • a₁ + u₁ • b₁)| ≤
            sgn * orient q q' ((1 - t₁) • x₁ + t₁ • p₁) := by
      intro r₁ hr₁ r₂ hr₂ a₁ b₁ a₂ b₂ h1 h2 hcr_r u₁ u₂ hu₁0 hu₁1 hu₂0 hu₂1 heq
      have hcr_s : SegCross r₁ r₂ := by rw [h1, h2, segCross_mk]; exact hcr_r
      have hpr_mem : (r₁, r₂) ∈ crossPairs := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Multiset.mem_toFinset.mpr hr₁, Multiset.mem_toFinset.mpr hr₂⟩,
          hcr_s⟩
      have hpt := hinterPt_eq h1 h2 hcr_s hr₁ hr₂ hu₁0 hu₁1 hu₂0 hu₂1 heq
      have hle := hpr_max (r₁, r₂) hpr_mem
      rw [← hc_eq1, hc₀_abs]
      simpa only [heightFn, hpt] using hle
    have hmin_d : ∀ r ∈ M, ∀ x_r p_r : Point, r = s(x_r, p_r) → p_r ∈ C →
        ProperCross x₁ p₁ x_r p_r → 0 < sgn * orient q q' p_r →
        (∃ u₁ u₂ : ℝ, 0 < u₁ ∧ u₁ < 1 ∧ 0 < u₂ ∧ u₂ < 1 ∧
          (1 - u₁) • x₁ + u₁ • p₁ = (1 - u₂) • x_r + u₂ • p_r ∧
          (1 - u₁) • x₁ + u₁ • p₁ = (1 - t₁) • x₁ + t₁ • p₁) →
        outDepth C q s(p₁, p₂) ≤ outDepth C q s(p₁, p_r) := by
      intro r hrM x_r p_r hr_eq hp_rC hcr_r hp_r_pos ⟨u₁, u₂, hu₁0, hu₁1, hu₂0, hu₂1, hm_eq, hm_c⟩
      have hcr_s : SegCross pr₀.1 r := by rw [hs₁_eq, hr_eq, segCross_mk]; exact hcr_r
      have hpr_cp : (pr₀.1, r) ∈ crossPairs := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hs₁f, Multiset.mem_toFinset.mpr hrM⟩, hcr_s⟩
      have hpt : interPt (pr₀.1, r) = interPt pr₀ := by
        rw [hinterPt_eq hs₁_eq hr_eq hcr_s hs₁M hrM hu₁0 hu₁1 hu₂0 hu₂1 hm_eq, hm_c, ← hc_eq1]
      have hpr_mp : (pr₀.1, r) ∈ maxPairs := Finset.mem_filter.mpr
        ⟨hpr_cp, by dsimp only [heightFn]; rw [hpt]; exact hpr₀_h⟩
      have hle := hpr₀_min (pr₀.1, r) hpr_mp
      have hup1 : upPt pr₀.1 sgn = p₁ :=
        hupPt_eq hs₁_eq hp₁C (lt_trans hc₀_pos (hc1₀ ▸ hp₁_gt)) hx₁_le
      have hup2 : upPt pr₀.2 sgn = p₂ :=
        hupPt_eq hs₂_eq hp₂C (lt_trans hc₀_pos (hc2₀ ▸ hp₂_gt)) hx₂_le
      have hx_r_le : sgn * orient q q' x_r ≤ 0 := by
        obtain ⟨x_r', p_r', hr_eq', hp_r'C, hp_r'_gt, hx_r'_le, _⟩ :=
          exists_upper_endpoint_of_cross hq_notC hq'_notC (hM_kind r hrM) hr_eq hu₂0 hu₂1 hsgn
            (by rw [← hm_eq, hm_c, ← hc_eq1]; exact hc₀_pos)
        rw [hr_eq] at hr_eq'
        rcases Sym2.eq_iff.mp hr_eq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hx_r'_le
        · exfalso; linarith
      have hup_r : upPt r sgn = p_r := hupPt_eq hr_eq hp_rC hp_r_pos hx_r_le
      have hpd0 : pairDepth pr₀ = outDepth C q s(p₁, p₂) := by
        dsimp only [pairDepth]; rw [hup1, hup2]
      have hpdr : pairDepth (pr₀.1, r) = outDepth C q s(p₁, p_r) := by
        dsimp only [pairDepth]; rw [hpt]; change outDepth C q s(upPt pr₀.1 sgn, upPt r sgn) = _
        rw [hup1, hup_r]
      omega
    have ⟨hout_ear, hno_ear_M, hno_ear_CC⟩ :=
      not_segCross_ear_chord hconv hq_in hq'_in hqq' hq_notC hq'_notC hgen hM_kind
        (hs₁_eq ▸ hs₁M) (hs₂_eq ▸ hs₂M) hp₁C hp₂C hcr12 ht₁0 ht₁1 ht₂0 ht₂1
        (hc_eq1.symm.trans hc_eq2) hsgn (hc_eq1 ▸ hc₀_pos) (hc_eq1 ▸ hc1₀ ▸ hp₁_gt)
        (hc_eq1 ▸ hc2₀ ▸ hp₂_gt) hx₁_le hmax_h hmin_d
    have hno_ear_L : ∀ r ∈ Locked, ¬ SegCross s(p₁, p₂) r := fun r hr ↦
      hno_ear_CC r (fun z hz ↦ hvL.mem_endpoints hr hz) (fun s hs ↦ by
        rcases Multiset.mem_add.mp hs with hC | hT
        · exact hno_LC r hr s hC
        · exact hno_LT r hr s hT)
    -- Helper: crossing `s(c, p_i)` contradicts `hmax_h`!
    have hno_sub_M : ∀ (xi pi : Point) (ti : ℝ) (hti0 : 0 < ti) (hti1 : ti < 1)
        (hsM : s(xi, pi) ∈ M) (hc_i : (1 - t₁) • x₁ + t₁ • p₁ = (1 - ti) • xi + ti • pi)
        (hpi_gt : sgn * orient q q' ((1 - t₁) • x₁ + t₁ • p₁) < sgn * orient q q' pi)
        {r : Sym2 Point}, r ∈ M → ¬ SegCross s((1 - t₁) • x₁ + t₁ • p₁, pi) r := by
      intro xi pi ti hti0 hti1 hsM hc_i hpi_gt r hrM hcr_sub
      induction r using Sym2.ind with | _ u v =>
      obtain ⟨β, δ, hβ0, hβ1, hδ0, hδ1, hy_eq⟩ := ((segCross_mk ..).mp hcr_sub).exists_inter_params
      set tNew := (1 - β) * ti + β
      have htNew0 : 0 < tNew := add_pos (mul_pos (by linarith) hti0) hβ0
      have htNew1 : tNew < 1 := by
        have := mul_lt_of_lt_one_right (show 0 < 1 -
          β by linarith) hti1; dsimp only [tNew]; linarith
      have hy_xi : (1 - tNew) • xi + tNew • pi = (1 - δ) • u + δ • v := by
        rw [← hy_eq, hc_i]; dsimp only [tNew]
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hor_u_ne : orient xi pi u ≠ 0 := fun h0 ↦ by
        have h1 : orient ((1 - t₁) • x₁ + t₁ • p₁) pi u = (1 - ti) * orient xi pi u := by
          rw [hc_i]; simp only [orient_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [h0, mul_zero] at h1
        have := ((segCross_mk ..).mp hcr_sub).left_lt; rw [h1, zero_mul] at this; linarith
      have hcr_xi := properCross_of_inter_params htNew0 htNew1 hδ0 hδ1 hy_xi hor_u_ne
      have hgt : sgn * orient q q' ((1 - t₁) • x₁ + t₁ • p₁) <
          sgn * orient q q' ((1 - tNew) • xi + tNew • pi) := by
        have h_eq : (1 - tNew) • xi + tNew • pi =
            (1 - β) • ((1 - t₁) • x₁ + t₁ • p₁) + β • pi := hy_xi.trans hy_eq.symm
        rw [h_eq, orient_affine_comb q q' ((1 - t₁) • x₁ + t₁ • p₁) pi β]
        have : sgn * ((1 - β) * orient q q' ((1 - t₁) • x₁ + t₁ • p₁) + β * orient q q' pi) =
            (1 - β) * (sgn * orient q q' ((1 - t₁) • x₁ + t₁ • p₁)) +
            β * (sgn * orient q q' pi) := by ring
        rw [this]; nlinarith
      have habs : |orient q q' ((1 - tNew) • xi + tNew • pi)| =
          sgn * orient q q' ((1 - tNew) • xi + tNew • pi) := by
        rcases hsgn with hsgn | hsgn <;> rw [hsgn] at hgt ⊢
        · simp only [one_mul] at hgt ⊢
          have hc_pos' : 0 < orient q q' ((1 - t₁) • x₁ + t₁ • p₁) := by
            have := hc_eq1 ▸ hc₀_pos; rw [hsgn, one_mul] at this; exact this
          exact abs_of_pos (lt_trans hc_pos' hgt)
        · have hneg : orient q q' ((1 - tNew) • xi + tNew • pi) < 0 := by
            have := hc_eq1 ▸ hc₀_pos; rw [hsgn] at this; linarith
          rw [abs_of_neg hneg]; ring
      have hle := hmax_h s(xi, pi) hsM s(u, v) hrM xi pi u v rfl rfl hcr_xi tNew δ
        htNew0 htNew1 hδ0 hδ1 hy_xi
      linarith
    -- Now split into **Case 1 (`CT × CT`)** vs **Case 2 (`CC_lc × CT`)**!
    have hs1_or : s(x₁, p₁) ∈ CC_lc ∨ s(x₁, p₁) ∈ CT := Multiset.mem_add.mp (hs₁_eq ▸ hs₁M)
    have hs2_or : s(x₂, p₂) ∈ CC_lc ∨ s(x₂, p₂) ∈ CT := Multiset.mem_add.mp (hs₂_eq ▸ hs₂M)
    -- Helper for **Case 2**: `s(a, b) ∈ CC_lc` (`b` lower, `a` upper) and `s(q₁, p_c) ∈ CT`!
    have hcase_cc_ct : ∀ (b a q₁ p_c : Point) (uS tS : ℝ),
        s(b, a) ∈ CC_lc → s(q₁, p_c) ∈ CT →
        a ∈ C → b ∈ C → p_c ∈ C → (q₁ = q ∨ q₁ = q') →
        ProperCross b a q₁ p_c →
        0 < uS → uS < 1 → 0 < tS → tS < 1 →
        (1 - uS) • b + uS • a = (1 - tS) • q₁ + tS • p_c →
        (1 - uS) • b + uS • a = (1 - t₁) • x₁ + t₁ • p₁ →
        0 < sgn * orient q q' a → sgn * orient q q' b < 0 → 0 < sgn * orient q q' p_c →
        isOutermost q q' s(a, p_c) →
        (∀ r ∈ M, ¬ SegCross s(a, p_c) r) →
        (∀ r ∈ Locked, ¬ SegCross s(a, p_c) r) →
        (∀ r ∈ M, ¬ SegCross s((1 - uS) • b + uS • a, p_c) r) →
        (∀ r ∈ M, ¬ SegCross s((1 - uS) • b + uS • a, a) r) →
        ReachableR
          (fun W ↦ ∃ Locked' CC_lc' CT' TT' : Multiset (Sym2 Point),
            W = Locked' + CC_lc' + CT' + TT' ∧
            IsValidMultigraph C Locked' ∧ IsValidMultigraph C CC_lc' ∧
            (∀ s ∈ CT', isCTSeg C q q' s) ∧ (∀ s ∈ TT', isTTSeg q q' s) ∧
            CrossingFree (Locked' + CC_lc' + CT') ∧ CT'.card + TT'.card ≤ CT.card)
          (Locked + CC_lc + CT) (k + 1) := by
      intro b a q₁ p_c uS tS hs_cc hs_ct haC hbC hpC hq₁ hcr_cc huS0 huS1 htS0 htS1
        hc_cc hc_eq_c ha_p hb_n hp_p hout_ap hno_ap_M hno_ap_L hno_cp hno_ca
      set CC_r := CC_lc.erase s(b, a)
      set CT_r := CT.erase s(q₁, p_c)
      have hCC_eq : CC_lc = s(b, a) ::ₘ CC_r := (Multiset.cons_erase hs_cc).symm
      have hCT_eq : CT = s(q₁, p_c) ::ₘ CT_r := (Multiset.cons_erase hs_ct).symm
      have hsplit : Locked + CC_lc + CT = s(b, a) ::ₘ s(q₁, p_c) ::ₘ (Locked + CC_r + CT_r) := by
        rw [hCC_eq, hCT_eq]; simp only [Multiset.add_cons, Multiset.cons_add]
        exact Multiset.cons_swap _ _ _
      have hcr_s : SegCross s(b, a) s(q₁, p_c) := (segCross_mk ..).mpr hcr_cc
      refine ReachableR.step hsplit hcr_s (fun t1 t2 hf ↦ ?_)
      have hba_conv : ∀ z ∈ s(b, a), z ∈ convexHull ℝ (C : Set Point) := fun z hz ↦ by
        rcases Sym2.mem_iff.mp hz with rfl | rfl <;>
          exact subset_convexHull ℝ _ (Finset.mem_coe.mpr ‹_›)
      have hqp_conv : ∀ z ∈ s(q₁, p_c), z ∈ convexHull ℝ (C : Set Point) := fun z hz ↦
        mem_convexHull_of_isCTSeg hq_in hq'_in (isCTSeg_iff.mpr ⟨q₁, p_c, hq₁, hpC, rfl⟩) hz
      have hno_Lock_t : ∀ r ∈ Locked, ¬ SegCross r t1 ∧ ¬ SegCross r t2 := fun r hr ↦ by
        induction r using Sym2.ind with | _ u v =>
        have huC : u ∈ C := hvL.mem_endpoints hr (by simp)
        have hvC : v ∈ C := hvL.mem_endpoints hr (by simp)
        have huv : u ≠ v := fun h ↦ hvL.not_isDiag hr (Sym2.mk_isDiag_iff.mpr h)
        have hfl := chord_segCross_flip_le hconv huC hvC huv hf hba_conv hqp_conv
        have h1 : ¬ SegCross s(u, v) s(b, a) := hno_LC _ hr _ hs_cc
        have h2 : ¬ SegCross s(u, v) s(q₁, p_c) := hno_LT _ hr _ hs_ct
        simp only [h1, h2, ↓reduceIte] at hfl
        exact ⟨fun hc ↦ by simp only [hc, ↓reduceIte] at hfl; omega,
          fun hc ↦ by simp only [hc, ↓reduceIte] at hfl; omega⟩
      have hmon_CCr : ∀ r ∈ CC_r, ∀ s_new : Sym2 Point, (s_new = t1 ∨ s_new = t2) →
          (if SegCross r s_new then 1 else 0) ≤ (if SegCross r s(q₁, p_c) then 1 else 0) := by
        intro r hr s_new hs_new
        have hrCC : r ∈ CC_lc := Multiset.mem_of_mem_erase hr
        have hno_r : ¬ SegCross r s(b, a) := crossingFree_iff.mp hcfCC _ hrCC _ hs_cc
        induction r using Sym2.ind with | _ u v =>
        have huC : u ∈ C := hvCC.mem_endpoints hrCC (by simp)
        have hvC : v ∈ C := hvCC.mem_endpoints hrCC (by simp)
        have huv : u ≠ v := fun h ↦ hvCC.not_isDiag hrCC (Sym2.mk_isDiag_iff.mpr h)
        have hfl := chord_segCross_flip_le hconv huC hvC huv hf hba_conv hqp_conv
        simp only [hno_r, ↓reduceIte, zero_add] at hfl
        rcases hs_new with rfl | rfl <;> omega
      rcases isFlipOutcome_pair_eq hf with hpairA | hpairB
      · -- **Outcome 2A**: `{t1, t2} = {s(b, q₁), s(a, p_c)}`! Lock `s(a, p_c)`!
        have hperm : ({t1, t2} : Multiset (Sym2 Point)) = {s(a, p_c), s(q₁, b)} := by
          rw [hpairA, Sym2.eq_swap (a := b) (b := q₁)]; exact Multiset.pair_comm _ _
        have hstate : t1 ::ₘ t2 ::ₘ (Locked + CC_r + CT_r) =
            (s(a, p_c) ::ₘ Locked) + CC_r + (s(q₁, b) ::ₘ CT_r) := by
          rcases eq_pair_or_swap hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [Multiset.cons_add, Multiset.cons_add, Multiset.add_cons]
          · rw [Multiset.cons_swap, Multiset.cons_add, Multiset.cons_add, Multiset.add_cons]
        rw [hstate]
        have hno_self : ¬ SegCross s(a, p_c) s(q₁, b) := by
          rcases eq_pair_or_swap hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hf.not_segCross_out
          · exact fun h ↦ hf.not_segCross_out h.symm
        have hCT'_card : (s(q₁, b) ::ₘ CT_r).card = CT.card := by
          rw [hCT_eq, Multiset.card_cons, Multiset.card_cons]
        -- Potential drops because `CC_r.card = CC_lc.card - 1` absorbs `≤ 2 * CT_r.card`!
        have hphi_drop : phase4Phi tBound q q' CC_r (s(q₁, b) ::ₘ CT_r) ≤ k := by
          have hcent_le : centralCount q q' CC_r ≤ centralCount q q' CC_lc := by
            rw [hCC_eq, centralCount_cons]; omega
          have hchi_cc_le : chiCross CC_r (s(q₁, b) ::ₘ CT_r) ≤ chiCross CC_lc CT := by
            rw [hCC_eq, chiCross_cons_left]
            have hle : chiCross CC_r (s(q₁, b) ::ₘ CT_r) ≤ chiCross CC_r CT := by
              refine chiCross_le_of_forall_card_le (fun r hr ↦ ?_)
              rw [hCT_eq, Multiset.filter_cons, Multiset.filter_cons]
              have hmem : s(q₁, b) = t1 ∨ s(q₁, b) = t2 := by
                rcases eq_pair_or_swap hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
              have h1 := hmon_CCr r hr s(q₁, b) hmem
              split_ifs at h1 ⊢ <;> simp only [Multiset.card_add, Multiset.card_singleton,
                zero_add] <;> omega
            omega
          have hchi_ct_le : chiCross (s(q₁, b) ::ₘ CT_r) (s(q₁, b) ::ₘ CT_r) ≤
              chiCross CT CT + 2 * CT_r.card := by
            rw [chiCross_cons_left, chiCross_cons_right, Multiset.filter_cons]
            simp only [not_segCross_self, ↓reduceIte, zero_add]
            have h1 : (CT_r.filter (SegCross s(q₁, b))).card ≤ CT_r.card :=
              Multiset.card_le_card (Multiset.filter_le _ _)
            have h2 : chiCross CT_r CT_r ≤ chiCross CT CT := by
              rw [hCT_eq, chiCross_cons_left, chiCross_cons_right]; omega
            omega
          have hCC_card : CC_lc.card = CC_r.card + 1 := by rw [hCC_eq, Multiset.card_cons]
          have hCT_r_lt : CT_r.card < tBound := by
            rw [hCT_eq, Multiset.card_cons] at hCT_card; omega
          rw [phase4Phi_eq] at hphi ⊢
          rw [hCC_card] at hphi
          have hmul_le : (2 * tBound + 1) * (CC_r.card + centralCount q q' CC_r) +
              (2 * tBound + 1) ≤ (2 * tBound + 1) * (CC_r.card + 1 + centralCount q q' CC_lc) := by
            have hle' : CC_r.card + centralCount q q' CC_r + 1 ≤
                CC_r.card + 1 + centralCount q q' CC_lc := by omega
            calc (2 * tBound + 1) * (CC_r.card + centralCount q q' CC_r) + (2 * tBound + 1)
                = (2 * tBound + 1) * (CC_r.card + centralCount q q' CC_r + 1) := by ring
              _ ≤ (2 * tBound + 1) * (CC_r.card + 1 + centralCount q q' CC_lc) :=
                Nat.mul_le_mul_left _ hle'
          omega
        have hvL' : IsValidMultigraph C (s(a, p_c) ::ₘ Locked) := by
          rw [isValidMultigraph_iff]
          refine ⟨hvL.generalPosition, fun s hs ↦ ?_⟩
          rcases Multiset.mem_cons.mp hs with rfl | hr
          · refine ⟨?_, fun z hz ↦ by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption⟩
            rw [Sym2.mk_isDiag_iff]
            exact fun h ↦ not_segCross_of_shared_endpoint (p := a) (by simp) (by rw [← h]; simp)
              hcr_s
          · exact ⟨hvL.not_isDiag hr, fun z hz ↦ hvL.mem_endpoints hr hz⟩
        have hno_L'_CC : ∀ r ∈ s(a, p_c) ::ₘ Locked, ∀ s ∈ CC_r, ¬ SegCross r s :=
          fun r hr s hs ↦ by
          rcases Multiset.mem_cons.mp hr with rfl | hrL
          · exact hno_ap_M s (Multiset.mem_add.mpr (Or.inl (Multiset.mem_of_mem_erase hs)))
          · exact hno_LC r hrL s (Multiset.mem_of_mem_erase hs)
        have hno_L'_CT : ∀ r ∈ s(a, p_c) ::ₘ Locked, ∀ s ∈ s(q₁, b) ::ₘ CT_r, ¬ SegCross r s := by
          intro r hr s hs
          rcases Multiset.mem_cons.mp hr with rfl | hrL
          · rcases Multiset.mem_cons.mp hs with rfl | hsT
            · exact hno_self
            · exact hno_ap_M s (Multiset.mem_add.mpr (Or.inr (Multiset.mem_of_mem_erase hsT)))
          · rcases Multiset.mem_cons.mp hs with rfl | hsT
            · rcases eq_pair_or_swap hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact (hno_Lock_t r hrL).2
              · exact (hno_Lock_t r hrL).1
            · exact hno_LT r hrL s (Multiset.mem_of_mem_erase hsT)
        exact (ih (s(a, p_c) ::ₘ Locked) CC_r (s(q₁, b) ::ₘ CT_r) hphi_drop hvL'
          (crossingFree_cons_of hcfL (fun r hr ↦ hno_ap_L r hr))
          (fun r hr ↦ by
            rcases Multiset.mem_cons.mp hr with rfl | hrL
            · exact hout_ap
            · exact hL_out r hrL)
          (hvCC.mono_segments (Multiset.erase_le _ _)) (hcfCC.mono (Multiset.erase_le _ _))
          (fun s hs ↦ hCC_lc s (Multiset.mem_of_mem_erase hs))
          (fun s hs ↦ by
            rcases Multiset.mem_cons.mp hs with rfl | hsT
            · exact isCTSeg_iff.mpr ⟨q₁, b, hq₁, hbC, rfl⟩
            · exact hCT s (Multiset.mem_of_mem_erase hsT))
          (by omega) hno_L'_CC hno_L'_CT).mono_pred
          (fun W ⟨L', C', T', TT', hW, hv1, hv2, hct', htt', hcf', hc⟩ ↦
            ⟨L', C', T', TT', hW, hv1, hv2, hct', htt', hcf', hCT'_card ▸ hc⟩)
      · -- **Outcome 2B**: `{t1, t2} = {s(b, p_c), s(a, q₁)}`!
        have hperm : ({t1, t2} : Multiset (Sym2 Point)) = {s(b, p_c), s(q₁, a)} := by
          rw [hpairB, Sym2.eq_swap (a := a) (b := q₁)]
        have hstate : t1 ::ₘ t2 ::ₘ (Locked + CC_r + CT_r) =
            Locked + (s(b, p_c) ::ₘ CC_r) + (s(q₁, a) ::ₘ CT_r) := by
          rcases eq_pair_or_swap hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp only [Multiset.add_cons, Multiset.cons_add]; exact Multiset.cons_swap _ _ _
          · simp only [Multiset.add_cons, Multiset.cons_add]
        rw [hstate]
        have hno_self : ¬ SegCross s(b, p_c) s(q₁, a) := by
          rcases eq_pair_or_swap hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hf.not_segCross_out
          · exact fun h ↦ hf.not_segCross_out h.symm
        obtain ⟨q_other, hq_pair⟩ : ∃ q_other : Point,
            (q₁ = q ∧ q_other = q') ∨ (q₁ = q' ∧ q_other = q) := by
          rcases hq₁ with rfl | rfl
          · exact ⟨q', Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨q, Or.inr ⟨rfl, rfl⟩⟩
        have hc_sw : (1 - (1 - uS)) • a + (1 - uS) • b = (1 - tS) • q₁ + tS • p_c := by
          rw [← hc_cc]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have hc_sw_eq : (1 - (1 - uS)) • a + (1 - uS) • b = (1 - uS) • b + uS • a := by
          ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have ⟨hlc_bp, hcent_imp, hno_bp_CC, hct_q₁a, hbp_or_cent⟩ :=
          phase4_outcome2B_geom (CC_r := CC_r) (CT_r := CT_r)
            hconv hq_in hq'_in hqq' hq_notC hq'_notC hgen haC hbC hpC
            hq_pair hcr_cc.swap_left (by linarith) (by linarith) htS0 htS1 hc_sw hsgn
            ha_p hb_n hp_p (by rw [hc_sw_eq, hc_eq_c, ← hc_eq1]; exact hc₀_pos)
            (hvCC.mono_segments (Multiset.erase_le _ _))
            (fun r hr ↦ by
              rw [Sym2.eq_swap (a := a) (b := b)]
              exact crossingFree_iff.mp hcfCC _ hs_cc _ (Multiset.mem_of_mem_erase hr))
            (fun r hr ↦ hno_ap_M r (Multiset.mem_add.mpr (Or.inl (Multiset.mem_of_mem_erase hr))))
            (fun r hr ↦ by
              rw [hc_sw_eq]
              exact hno_cp r (Multiset.mem_add.mpr (Or.inl (Multiset.mem_of_mem_erase hr))))
            (fun s hs ↦ hCT s (Multiset.mem_of_mem_erase hs))
            (fun s hs ↦ hno_ap_M s (Multiset.mem_add.mpr (Or.inr (Multiset.mem_of_mem_erase hs))))
            (fun s hs ↦ by
              rw [hc_sw_eq]
              exact hno_cp s (Multiset.mem_add.mpr (Or.inr (Multiset.mem_of_mem_erase hs))))
            (fun s hs ↦ by
              rw [hc_sw_eq]
              exact hno_ca s (Multiset.mem_add.mpr (Or.inr (Multiset.mem_of_mem_erase hs))))
        have hCT'_card : (s(q₁, a) ::ₘ CT_r).card = CT.card := by
          rw [hCT_eq, Multiset.card_cons, Multiset.card_cons]
        have hCC'_card : (s(b, p_c) ::ₘ CC_r).card = CC_lc.card := by
          rw [hCC_eq, Multiset.card_cons, Multiset.card_cons]
        -- `chiCross CT' CT' ≤ chiCross CT CT`!
        have hchi_ct_le : chiCross (s(q₁, a) ::ₘ CT_r) (s(q₁, a) ::ₘ CT_r) ≤ chiCross CT CT := by
          rw [hCT_eq, chiCross_cons_left, chiCross_cons_right, chiCross_cons_left,
            chiCross_cons_right, Multiset.filter_cons, Multiset.filter_cons]
          simp only [not_segCross_self, ↓reduceIte, zero_add]
          have hsub : CT_r.filter (SegCross s(q₁, a)) ≤ CT_r.filter (SegCross s(q₁, p_c)) := by
            refine Multiset.le_iff_count.mpr (fun s ↦ ?_)
            by_cases hs : s ∈ CT_r
            · simp only [Multiset.count_filter]
              split_ifs with h1 h2
              · exact le_rfl
              · exact absurd (hct_q₁a s hs h1) h2
              · exact Nat.zero_le _
              · exact le_rfl
            · rw [Multiset.count_eq_zero_of_notMem (fun h ↦ hs (Multiset.mem_of_mem_filter h))]
              exact Nat.zero_le _
          have := Multiset.card_le_card hsub; omega
        -- `chiCross CC_r CT' ≤ chiCross CC_r CT`!
        have hchi_ccr_le : chiCross CC_r (s(q₁, a) ::ₘ CT_r) ≤ chiCross CC_r CT := by
          refine chiCross_le_of_forall_card_le (fun r hr ↦ ?_)
          rw [hCT_eq, Multiset.filter_cons, Multiset.filter_cons]
          have hmem : s(q₁, a) = t1 ∨ s(q₁, a) = t2 := by
            rcases eq_pair_or_swap hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
          have h1 := hmon_CCr r hr s(q₁, a) hmem
          split_ifs at h1 ⊢ <;> simp only [Multiset.card_add, Multiset.card_singleton,
            zero_add] <;> omega
        -- Show `phase4Phi` strictly drops!
        have hphi_drop : phase4Phi tBound q q' (s(b, p_c) ::ₘ CC_r) (s(q₁, a) ::ₘ CT_r) ≤ k := by
          rw [phase4Phi_eq] at hphi ⊢
          rw [hCC'_card]
          rcases hbp_or_cent with hsub_bp | ⟨hcent_ab, hnocent_bp⟩
          · -- Subcase 2B-i: `centralCount` non-increasing, and
            -- `chi(s(b, p_c), CT') < chi(s(b, a), CT)`!
            have hcent_le : centralCount q q' (s(b, p_c) ::ₘ CC_r) ≤ centralCount q q' CC_lc := by
              rw [hCC_eq, centralCount_cons, centralCount_cons]
              have hsw_cent : SegCross s(b, a) s(q, q') ↔ SegCross s(a, b) s(q, q') := by
                rw [Sym2.eq_swap (a := b) (b := a)]
              split_ifs with h1 h2
              · omega
              · exact absurd (hsw_cent.mpr (hcent_imp h1)) h2
              · omega
              · omega
            have hbp_lt : ((s(q₁, a) ::ₘ CT_r).filter (SegCross s(b, p_c))).card <
                (CT.filter (SegCross s(b, a))).card := by
              rw [Multiset.filter_cons, hCT_eq, Multiset.filter_cons]
              simp only [hno_self, hcr_s, ↓reduceIte, zero_add, Multiset.card_add,
                Multiset.card_singleton]
              have hsub : CT_r.filter (SegCross s(b, p_c)) ≤ CT_r.filter (SegCross s(b, a)) := by
                refine Multiset.le_iff_count.mpr (fun s ↦ ?_)
                by_cases hs : s ∈ CT_r
                · simp only [Multiset.count_filter]
                  split_ifs with h1 h2
                  · exact le_rfl
                  · exfalso; apply h2
                    rw [Sym2.eq_swap (a := b) (b := a)]; exact hsub_bp s hs h1
                  · exact Nat.zero_le _
                  · exact le_rfl
                · rw [Multiset.count_eq_zero_of_notMem (fun h ↦ hs (Multiset.mem_of_mem_filter h))]
                  exact Nat.zero_le _
              have := Multiset.card_le_card hsub; omega
            have hchi_lt : chiCross (s(b, p_c) ::ₘ CC_r) (s(q₁,
              a) ::ₘ CT_r) < chiCross CC_lc CT := by
              rw [chiCross_cons_left, hCC_eq, chiCross_cons_left]; omega
            have hmul_le := Nat.mul_le_mul_left (2 * tBound + 1)
              (Nat.add_le_add_left hcent_le CC_lc.card)
            omega
          · -- Subcase 2B-ii: `centralCount` strictly drops by 1 (absorbs `≤ CT_r.card < tBound`)!
            have hcent_drop : centralCount q q' (s(b, p_c) ::ₘ CC_r) + 1 =
              centralCount q q' CC_lc := by
              rw [hCC_eq, centralCount_cons, centralCount_cons]
              have hcent_ba : SegCross s(b, a) s(q, q') := by
                rwa [Sym2.eq_swap (a := b) (b := a)]
              simp only [hnocent_bp, hcent_ba, ↓reduceIte]; omega
            have hbp_le : ((s(q₁, a) ::ₘ CT_r).filter (SegCross s(b, p_c))).card ≤ CT_r.card := by
              rw [Multiset.filter_cons]; simp only [hno_self, ↓reduceIte, zero_add]
              exact Multiset.card_le_card (Multiset.filter_le _ _)
            have hchi_le : chiCross (s(b, p_c) ::ₘ CC_r) (s(q₁, a) ::ₘ CT_r) ≤
                chiCross CC_lc CT + CT_r.card := by
              rw [chiCross_cons_left, hCC_eq, chiCross_cons_left]; omega
            have hCT_r_lt : CT_r.card < tBound := by
              rw [hCT_eq, Multiset.card_cons] at hCT_card; omega
            have hmul_eq : (2 * tBound + 1) * (CC_lc.card + centralCount q q' CC_lc) =
                (2 * tBound + 1) * (CC_lc.card + centralCount q q' (s(b, p_c) ::ₘ CC_r)) +
                (2 * tBound + 1) := by
              rw [← hcent_drop]; ring
            omega
        have hvCC' : IsValidMultigraph C (s(b, p_c) ::ₘ CC_r) := by
          rw [isValidMultigraph_iff]
          refine ⟨hvCC.generalPosition, fun s hs ↦ ?_⟩
          rcases Multiset.mem_cons.mp hs with rfl | hr
          · refine ⟨?_, fun z hz ↦ by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption⟩
            rw [Sym2.mk_isDiag_iff]
            exact fun h ↦ not_segCross_of_shared_endpoint (p := b) (by simp) (by rw [← h]; simp)
              hcr_s
          · exact ⟨hvCC.not_isDiag (Multiset.mem_of_mem_erase hr),
              fun z hz ↦ hvCC.mem_endpoints (Multiset.mem_of_mem_erase hr) hz⟩
        have hno_L_CC' : ∀ r ∈ Locked, ∀ s ∈ s(b, p_c) ::ₘ CC_r, ¬ SegCross r s :=
          fun r hr s hs ↦ by
          rcases Multiset.mem_cons.mp hs with rfl | hs'
          · rcases eq_pair_or_swap hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (hno_Lock_t r hr).1
            · exact (hno_Lock_t r hr).2
          · exact hno_LC r hr s (Multiset.mem_of_mem_erase hs')
        have hno_L_CT' : ∀ r ∈ Locked, ∀ s ∈ s(q₁, a) ::ₘ CT_r, ¬ SegCross r s := fun r hr s hs ↦ by
          rcases Multiset.mem_cons.mp hs with rfl | hs'
          · rcases eq_pair_or_swap hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (hno_Lock_t r hr).2
            · exact (hno_Lock_t r hr).1
          · exact hno_LT r hr s (Multiset.mem_of_mem_erase hs')
        exact (ih Locked (s(b, p_c) ::ₘ CC_r) (s(q₁, a) ::ₘ CT_r) hphi_drop hvL hcfL hL_out hvCC'
          (crossingFree_cons_of (hcfCC.mono (Multiset.erase_le _ _)) hno_bp_CC)
          (fun s hs ↦ by
            rcases Multiset.mem_cons.mp hs with rfl | hs'
            · exact hlc_bp
            · exact hCC_lc s (Multiset.mem_of_mem_erase hs'))
          (fun s hs ↦ by
            rcases Multiset.mem_cons.mp hs with rfl | hs'
            · exact isCTSeg_iff.mpr ⟨q₁, a, hq₁, haC, rfl⟩
            · exact hCT s (Multiset.mem_of_mem_erase hs'))
          (by omega) hno_L_CC' hno_L_CT').mono_pred
          (fun W ⟨L', C', T', TT', hW, hv1, hv2, hct', htt', hcf', hc⟩ ↦
            ⟨L', C', T', TT', hW, hv1, hv2, hct', htt', hcf', hCT'_card ▸ hc⟩)
    -- Dispatch on `(hs1_or, hs2_or)`:
    rcases hs1_or with hs1C | hs1T <;> rcases hs2_or with hs2C | hs2T
    · exact absurd ((segCross_mk ..).mpr hcr12) (crossingFree_iff.mp hcfCC _ hs1C _ hs2C)
    · -- Case 2a: `s(x₁, p₁) ∈ CC_lc`, `s(x₂, p₂) ∈ CT`!
      have hx₁C : x₁ ∈ C := hvCC.mem_endpoints hs1C (by simp)
      have hx₁_neg : sgn * orient q q' x₁ < 0 := by
        have hlc := hCC_lc _ hs1C
        rw [isLineCrossCC_mk] at hlc
        have hsq : sgn * sgn = 1 := by rcases hsgn with hsgn | hsgn <;> rw [hsgn] <;> ring
        have hmul : (sgn * orient q q' x₁) * (sgn * orient q q' p₁) < 0 := by
          calc (sgn * orient q q' x₁) * (sgn * orient q q' p₁)
              = (sgn * sgn) * (orient q q' x₁ * orient q q' p₁) := by ring
            _ = orient q q' x₁ * orient q q' p₁ := by rw [hsq, one_mul]
            _ < 0 := hlc
        have hp₁_pos : 0 < sgn * orient q q' p₁ :=
          lt_trans (hc_eq1 ▸ hc₀_pos) (hc_eq1 ▸ hc1₀ ▸ hp₁_gt)
        nlinarith
      have hx₂_q : x₂ = q ∨ x₂ = q' := by
        obtain ⟨q_s, c_s, hq_s, hc_s, heq⟩ := isCTSeg_iff.mp (hCT _ hs2T)
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hq_s
        · exfalso
          rcases hq_s with rfl | rfl <;> [exact hq_notC hp₂C; exact hq'_notC hp₂C]
      exact hcase_cc_ct x₁ p₁ x₂ p₂ t₁ t₂ hs1C hs2T hp₁C hx₁C hp₂C hx₂_q hcr12 ht₁0 ht₁1 ht₂0 ht₂1
        (hc_eq1.symm.trans hc_eq2) rfl
        (lt_trans (hc_eq1 ▸ hc₀_pos) (hc_eq1 ▸ hc1₀ ▸ hp₁_gt)) hx₁_neg
        (lt_trans (hc_eq1 ▸ hc₀_pos) (hc_eq1 ▸ hc2₀ ▸ hp₂_gt))
        hout_ear hno_ear_M hno_ear_L
        (fun r hr ↦ hno_sub_M x₂ p₂ t₂ ht₂0 ht₂1 (hs₂_eq ▸ hs₂M) (hc_eq1.symm.trans hc_eq2)
          (hc_eq1 ▸ hc2₀ ▸ hp₂_gt) hr)
        (fun r hr ↦ hno_sub_M x₁ p₁ t₁ ht₁0 ht₁1 (hs₁_eq ▸ hs₁M) rfl (hc_eq1 ▸ hc1₀ ▸ hp₁_gt) hr)
    · -- Case 2b: `s(x₂, p₂) ∈ CC_lc`, `s(x₁, p₁) ∈ CT`!
      have hx₂C : x₂ ∈ C := hvCC.mem_endpoints hs2C (by simp)
      have hx₂_neg : sgn * orient q q' x₂ < 0 := by
        have hlc := hCC_lc _ hs2C
        rw [isLineCrossCC_mk] at hlc
        have hsq : sgn * sgn = 1 := by rcases hsgn with hsgn | hsgn <;> rw [hsgn] <;> ring
        have hmul : (sgn * orient q q' x₂) * (sgn * orient q q' p₂) < 0 := by
          calc (sgn * orient q q' x₂) * (sgn * orient q q' p₂)
              = (sgn * sgn) * (orient q q' x₂ * orient q q' p₂) := by ring
            _ = orient q q' x₂ * orient q q' p₂ := by rw [hsq, one_mul]
            _ < 0 := hlc
        have hp₂_pos : 0 < sgn * orient q q' p₂ :=
          lt_trans (hc_eq1 ▸ hc₀_pos) (hc_eq1 ▸ hc2₀ ▸ hp₂_gt)
        nlinarith
      have hx₁_q : x₁ = q ∨ x₁ = q' := by
        obtain ⟨q_s, c_s, hq_s, hc_s, heq⟩ := isCTSeg_iff.mp (hCT _ hs1T)
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hq_s
        · exfalso
          rcases hq_s with rfl | rfl <;> [exact hq_notC hp₁C; exact hq'_notC hp₁C]
      have hout_sw : isOutermost q q' s(p₂, p₁) := by rwa [Sym2.eq_swap (a := p₂) (b := p₁)]
      exact hcase_cc_ct x₂ p₂ x₁ p₁ t₂ t₁ hs2C hs1T hp₂C hx₂C hp₁C hx₁_q hcr12.symm
        ht₂0 ht₂1 ht₁0 ht₁1
        (hc_eq2.symm.trans hc_eq1) (hc_eq2.symm.trans hc_eq1)
        (lt_trans (hc_eq1 ▸ hc₀_pos) (hc_eq1 ▸ hc2₀ ▸ hp₂_gt)) hx₂_neg
        (lt_trans (hc_eq1 ▸ hc₀_pos) (hc_eq1 ▸ hc1₀ ▸ hp₁_gt))
        hout_sw
        (fun r hr ↦ by rw [Sym2.eq_swap (a := p₂) (b := p₁)]; exact hno_ear_M r hr)
        (fun r hr ↦ by rw [Sym2.eq_swap (a := p₂) (b := p₁)]; exact hno_ear_L r hr)
        (fun r hr ↦ by
          rw [hc_eq2.symm.trans hc_eq1]
          exact hno_sub_M x₁ p₁ t₁ ht₁0 ht₁1 (hs₁_eq ▸ hs₁M) rfl (hc_eq1 ▸ hc1₀ ▸ hp₁_gt) hr)
        (fun r hr ↦ by
          rw [hc_eq2.symm.trans hc_eq1]
          exact hno_sub_M x₂ p₂ t₂ ht₂0 ht₂1 (hs₂_eq ▸ hs₂M) (hc_eq1.symm.trans hc_eq2)
            (hc_eq1 ▸ hc2₀ ▸ hp₂_gt) hr)
    · -- **Case 1**: Both `s(x₁, p₁) ∈ CT` and `s(x₂, p₂) ∈ CT`!
      have hx₁_q : x₁ = q ∨ x₁ = q' := by
        obtain ⟨q_s, c_s, hq_s, hc_s, heq⟩ := isCTSeg_iff.mp (hCT _ hs1T)
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hq_s
        · exfalso; rcases hq_s with rfl | rfl <;> [exact hq_notC hp₁C; exact hq'_notC hp₁C]
      have hx₂_q : x₂ = q ∨ x₂ = q' := by
        obtain ⟨q_s, c_s, hq_s, hc_s, heq⟩ := isCTSeg_iff.mp (hCT _ hs2T)
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hq_s
        · exfalso; rcases hq_s with rfl | rfl <;> [exact hq_notC hp₂C; exact hq'_notC hp₂C]
      have hx12_ne : x₁ ≠ x₂ := fun h ↦ by
        subst h; exact not_segCross_of_shared_endpoint (p := x₁) (by simp) (by simp)
          ((segCross_mk ..).mpr hcr12)
      have hq_pair : (x₁ = q ∧ x₂ = q') ∨ (x₁ = q' ∧ x₂ = q) := by
        rcases hx₁_q with rfl | rfl <;> rcases hx₂_q with rfl | rfl
        · exact absurd rfl hx12_ne
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd rfl hx12_ne
      have hs1_ne_s2 : s(x₁, p₁) ≠ s(x₂, p₂) := ((segCross_mk ..).mpr hcr12).ne
      set CT_r := (CT.erase s(x₁, p₁)).erase s(x₂, p₂)
      have hs2_er : s(x₂, p₂) ∈ CT.erase s(x₁, p₁) :=
        (Multiset.mem_erase_of_ne hs1_ne_s2.symm).mpr hs2T
      have hCT_eq : CT = s(x₁, p₁) ::ₘ s(x₂, p₂) ::ₘ CT_r := by
        rw [Multiset.cons_erase hs2_er, Multiset.cons_erase hs1T]
      have hsplit : Locked + CC_lc + CT =
          s(x₁, p₁) ::ₘ s(x₂, p₂) ::ₘ (Locked + CC_lc + CT_r) := by
        rw [hCT_eq, Multiset.add_cons, Multiset.add_cons]
      have hcr_s : SegCross s(x₁, p₁) s(x₂, p₂) := (segCross_mk ..).mpr hcr12
      refine ReachableR.step hsplit hcr_s (fun t1 t2 hf ↦ ?_)
      have h1_conv : ∀ z ∈ s(x₁, p₁), z ∈ convexHull ℝ (C : Set Point) := fun z hz ↦
        mem_convexHull_of_isCTSeg hq_in hq'_in (isCTSeg_iff.mpr ⟨x₁, p₁, hx₁_q, hp₁C, rfl⟩) hz
      have h2_conv : ∀ z ∈ s(x₂, p₂), z ∈ convexHull ℝ (C : Set Point) := fun z hz ↦
        mem_convexHull_of_isCTSeg hq_in hq'_in (isCTSeg_iff.mpr ⟨x₂, p₂, hx₂_q, hp₂C, rfl⟩) hz
      have hno_Lock_t : ∀ r ∈ Locked, ¬ SegCross r t1 ∧ ¬ SegCross r t2 := fun r hr ↦ by
        induction r using Sym2.ind with | _ u v =>
        have huC : u ∈ C := hvL.mem_endpoints hr (by simp)
        have hvC : v ∈ C := hvL.mem_endpoints hr (by simp)
        have huv : u ≠ v := fun h ↦ hvL.not_isDiag hr (Sym2.mk_isDiag_iff.mpr h)
        have hfl := chord_segCross_flip_le hconv huC hvC huv hf h1_conv h2_conv
        have h1 : ¬ SegCross s(u, v) s(x₁, p₁) := hno_LT _ hr _ hs1T
        have h2 : ¬ SegCross s(u, v) s(x₂, p₂) := hno_LT _ hr _ hs2T
        simp only [h1, h2, ↓reduceIte] at hfl
        exact ⟨fun hc ↦ by simp only [hc, ↓reduceIte] at hfl; omega,
          fun hc ↦ by simp only [hc, ↓reduceIte] at hfl; omega⟩
      rcases isFlipOutcome_pair_eq hf with hpair1A | hpair1B
      · -- **Outcome 1A**: `{t1, t2} = {s(x₁, x₂), s(p₁, p₂)}`! Move `s(q, q')` to `TT`, lock ear!
        have hqq'_eq : s(x₁, x₂) = s(q, q') := by
          rcases hq_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Sym2.eq_swap]
        have hperm : ({t1, t2} : Multiset (Sym2 Point)) = {s(p₁, p₂), s(q, q')} := by
          rw [hpair1A, hqq'_eq]; exact Multiset.pair_comm _ _
        have hstate : t1 ::ₘ t2 ::ₘ (Locked + CC_lc + CT_r) =
            ((s(p₁, p₂) ::ₘ Locked) + CC_lc + CT_r) + {s(q, q')} := by
          have hrhs : ((s(p₁, p₂) ::ₘ Locked) + CC_lc + CT_r) + {s(q, q')} =
              s(q, q') ::ₘ s(p₁, p₂) ::ₘ (Locked + CC_lc + CT_r) := by
            rw [add_comm _ {s(q, q')}, Multiset.singleton_add, Multiset.cons_add, Multiset.cons_add]
          rw [hrhs]
          rcases eq_pair_or_swap hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Multiset.cons_swap _ _ _
          · rfl
        rw [hstate]
        have hphi_drop : phase4Phi tBound q q' CC_lc CT_r ≤ k := by
          have h1 : chiCross CC_lc CT_r ≤ chiCross CC_lc CT := by
            rw [hCT_eq, chiCross_cons_right, chiCross_cons_right]; omega
          have h2 : chiCross CT_r CT_r < chiCross CT CT := by
            rw [hCT_eq, chiCross_cons_left, chiCross_cons_right, chiCross_cons_left,
              chiCross_cons_right, Multiset.filter_cons, Multiset.filter_cons]
            simp only [not_segCross_self, hcr_s, ↓reduceIte, Multiset.card_add,
              Multiset.card_singleton, zero_add]
            omega
          rw [phase4Phi_eq] at hphi ⊢; omega
        have hvL' : IsValidMultigraph C (s(p₁, p₂) ::ₘ Locked) := by
          rw [isValidMultigraph_iff]
          refine ⟨hvL.generalPosition, fun s hs ↦ ?_⟩
          rcases Multiset.mem_cons.mp hs with rfl | hr
          · refine ⟨?_, fun z hz ↦ by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption⟩
            rw [Sym2.mk_isDiag_iff]
            exact fun h ↦ not_segCross_of_shared_endpoint (p := p₁) (by simp) (by rw [← h]; simp)
              hcr_s
          · exact ⟨hvL.not_isDiag hr, fun z hz ↦ hvL.mem_endpoints hr hz⟩
        have hCT_r_card : CT_r.card + 2 = CT.card := by
          rw [hCT_eq, Multiset.card_cons, Multiset.card_cons]
        have hsub := ih (s(p₁, p₂) ::ₘ Locked) CC_lc CT_r hphi_drop hvL'
          (crossingFree_cons_of hcfL (fun r hr ↦ hno_ear_L r hr))
          (fun r hr ↦ by
            rcases Multiset.mem_cons.mp hr with rfl | hrL
            · exact hout_ear
            · exact hL_out r hrL)
          hvCC hcfCC hCC_lc
          (fun s hs ↦ hCT s (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hs)))
          (by omega)
          (fun r hr s hs ↦ by
            rcases Multiset.mem_cons.mp hr with rfl | hrL
            · exact hno_ear_M s (Multiset.mem_add.mpr (Or.inl hs))
            · exact hno_LC r hrL s hs)
          (fun r hr s hs ↦ by
            rcases Multiset.mem_cons.mp hr with rfl | hrL
            · exact hno_ear_M s (Multiset.mem_add.mpr
                (Or.inr (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hs))))
            · exact hno_LT r hrL s (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hs)))
        exact (hsub.add_right (U := {s(q, q')})).mono_pred
          (fun W ⟨W', hW, L', C', T', TT', hW', hv1, hv2, hct', htt', hcf', hc⟩ ↦
            ⟨L', C', T', s(q, q') ::ₘ TT', by
              rw [hW, hW', add_comm _ {s(q, q')}, Multiset.singleton_add, Multiset.add_cons],
              hv1, hv2, hct', fun s hs ↦ by
                rcases Multiset.mem_cons.mp hs with rfl | hs'
                · exact isTTSeg_iff.mpr rfl
                · exact htt' s hs',
              hcf', by rw [Multiset.card_cons]; omega⟩)
      · -- **Outcome 1B**: `{t1, t2} = {s(x₁, p₂), s(x₂, p₁)}`!
        have hperm : ({t1, t2} : Multiset (Sym2 Point)) = {s(x₁, p₂), s(x₂, p₁)} := by
          rw [hpair1B, Sym2.eq_swap (a := p₁) (b := x₂)]
        set CT_new := s(x₁, p₂) ::ₘ s(x₂, p₁) ::ₘ CT_r
        have hstate : t1 ::ₘ t2 ::ₘ (Locked + CC_lc + CT_r) = Locked + CC_lc + CT_new := by
          dsimp only [CT_new]
          rcases eq_pair_or_swap hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [Multiset.add_cons, Multiset.add_cons]
          · rw [Multiset.cons_swap, Multiset.add_cons, Multiset.add_cons]
        rw [hstate]
        have hno_self : ¬ SegCross s(x₁, p₂) s(x₂, p₁) := by
          rcases eq_pair_or_swap hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hf.not_segCross_out
          · exact fun h ↦ hf.not_segCross_out h.symm
        have hCT_new_card : CT_new.card = CT.card := by
          rw [hCT_eq]; dsimp only [CT_new]; simp only [Multiset.card_cons]
        have hphi_drop : phase4Phi tBound q q' CC_lc CT_new ≤ k := by
          have h1 : chiCross CC_lc CT_new ≤ chiCross CC_lc CT := by
            refine chiCross_le_of_forall_card_le (fun r hr ↦ ?_)
            induction r using Sym2.ind with | _ u v =>
            have huC : u ∈ C := hvCC.mem_endpoints hr (by simp)
            have hvC : v ∈ C := hvCC.mem_endpoints hr (by simp)
            have huv : u ≠ v := fun h ↦ hvCC.not_isDiag hr (Sym2.mk_isDiag_iff.mpr h)
            have hfl := chord_segCross_flip_le hconv huC hvC huv hf h1_conv h2_conv
            have hfl' : (if SegCross s(u, v) s(x₁, p₂) then 1 else 0) +
                (if SegCross s(u, v) s(x₂, p₁) then 1 else 0) ≤
                (if SegCross s(u, v) s(x₁, p₁) then 1 else 0) +
                (if SegCross s(u, v) s(x₂, p₂) then 1 else 0) := by
              rcases eq_pair_or_swap hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hfl
              · omega
            rw [hCT_eq]; dsimp only [CT_new]
            simp only [Multiset.filter_cons]
            split_ifs at hfl' ⊢ <;> simp only [Multiset.card_add, Multiset.card_singleton,
              zero_add] <;> omega
          have h2 : chiCross CT_new CT_new < chiCross CT CT := by
            have hsum_r : ∀ r ∈ CT_r,
                (if SegCross r s(x₁, p₂) then 1 else 0) + (if SegCross r s(x₂, p₁) then 1 else 0) ≤
                (if SegCross r s(x₁, p₁) then 1 else 0) + (if SegCross r s(x₂, p₂) then 1 else 0) :=
              fun r hr ↦ ct_segCross_ct_flip_le hq_pair hcr12 hf hperm
                (hCT r (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hr)))
            have htot_r : (CT_r.filter (SegCross s(x₁, p₂))).card +
                (CT_r.filter (SegCross s(x₂, p₁))).card ≤
                (CT_r.filter (SegCross s(x₁, p₁))).card +
                (CT_r.filter (SegCross s(x₂, p₂))).card := by
              suffices hgen_r : ∀ R : Multiset (Sym2 Point),
                  (∀ r ∈ R,
                    (if SegCross r s(x₁, p₂) then 1 else 0) +
                    (if SegCross r s(x₂, p₁) then 1 else 0) ≤
                    (if SegCross r s(x₁, p₁) then 1 else 0) +
                    (if SegCross r s(x₂, p₂) then 1 else 0)) →
                  (R.filter (SegCross s(x₁, p₂))).card +
                  (R.filter (SegCross s(x₂, p₁))).card ≤
                  (R.filter (SegCross s(x₁, p₁))).card +
                  (R.filter (SegCross s(x₂, p₂))).card from hgen_r CT_r hsum_r
              intro R
              induction R using Multiset.induction_on with
              | empty => intro _; simp
              | cons r R ihR =>
                intro hsr
                have hr := hsr r (Multiset.mem_cons_self _ _)
                have hR := ihR (fun s hs ↦ hsr s (Multiset.mem_cons_of_mem hs))
                simp only [Multiset.filter_cons]
                have c1 : SegCross s(x₁, p₂) r ↔ SegCross r s(x₁, p₂) := segCross_comm ..
                have c2 : SegCross s(x₂, p₁) r ↔ SegCross r s(x₂, p₁) := segCross_comm ..
                have c3 : SegCross s(x₁, p₁) r ↔ SegCross r s(x₁, p₁) := segCross_comm ..
                have c4 : SegCross s(x₂, p₂) r ↔ SegCross r s(x₂, p₂) := segCross_comm ..
                simp only [c1, c2, c3, c4]
                split_ifs at hr ⊢ <;> simp only [Multiset.card_add, Multiset.card_singleton,
                  zero_add] <;> omega
            rw [hCT_eq]; dsimp only [CT_new]
            rw [chiCross_cons_left, chiCross_cons_right, chiCross_cons_left, chiCross_cons_right,
              chiCross_cons_left, chiCross_cons_right, chiCross_cons_left, chiCross_cons_right]
            simp only [Multiset.filter_cons, not_segCross_self, hno_self,
              hcr_s, ↓reduceIte, Multiset.card_add, Multiset.card_singleton, zero_add]
            omega
          rw [phase4Phi_eq] at hphi ⊢; omega
        have hno_L_CT' : ∀ r ∈ Locked, ∀ s ∈ CT_new, ¬ SegCross r s := fun r hr s hs ↦ by
          rcases Multiset.mem_cons.mp hs with rfl | hs'
          · rcases eq_pair_or_swap hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (hno_Lock_t r hr).1
            · exact (hno_Lock_t r hr).2
          · rcases Multiset.mem_cons.mp hs' with rfl | hs''
            · rcases eq_pair_or_swap hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact (hno_Lock_t r hr).2
              · exact (hno_Lock_t r hr).1
            · exact hno_LT r hr s (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hs''))
        exact (ih Locked CC_lc CT_new hphi_drop hvL hcfL hL_out hvCC hcfCC hCC_lc
          (fun s hs ↦ by
            rcases Multiset.mem_cons.mp hs with rfl | hs'
            · exact isCTSeg_iff.mpr ⟨x₁, p₂, hx₁_q, hp₂C, rfl⟩
            · rcases Multiset.mem_cons.mp hs' with rfl | hs''
              · exact isCTSeg_iff.mpr ⟨x₂, p₁, hx₂_q, hp₁C, rfl⟩
              · exact hCT s (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hs'')))
          (by omega) hno_LC hno_L_CT').mono_pred
          (fun W ⟨L', C', T', TT', hW, hv1, hv2, hct', htt', hcf', hc⟩ ↦
            ⟨L', C', T', TT', hW, hv1, hv2, hct', htt', hcf', hCT_new_card ▸ hc⟩)

end Papers.arxiv_2307_00853
