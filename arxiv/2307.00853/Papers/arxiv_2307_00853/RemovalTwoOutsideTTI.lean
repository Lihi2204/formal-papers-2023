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

public import Papers.arxiv_2307_00853.RemovalTwoTTIStepA

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Theorem 3.4 (`TTI` Case): Main Inductive Proof

This module proves:
1. `segCross_max_of_lineCross_TTI`: when `s(q_a, p)` crosses `lineThrough q_b x_max` (for the
   maximizing `CTI'`-segment `s(q_b, x_max)`) and crosses some `s(q_b, r)` on the same side of
   `lineThrough q_a q_b`, `s(q_a, p)` properly crosses `s(q_b, x_max)`.
2. `ReachableR.and_card_and_degSum`: removal-choice flip sequences preserve both segment count and
   total degree sum on any subset `T`.
3. `thm_2OutsideR_TTI`: complete `O(2^t · d_conv(n))` removal-choice untangling in the `TTI` case
   `(openSegment ℝ q q' ∩ convexHull ℝ C).Nonempty`.
-/

public section

namespace Papers.arxiv_2307_00853

/-! ### Crossing the Maximizing `CTI'`-Segment -/

/-- When `s(q_a, p)` crosses `lineThrough q_b x_max` (where `s(q_b, x_max)` maximizes
`sgn * orient q_a q_b x > 0` on the `+`-side of `lineThrough q_a q_b`) AND `s(q_a, p)` crosses
some `s(q_b, r)` with `0 < sgn * orient q_a q_b r`, `s(q_a, p)` MUST properly cross
`s(q_b, x_max)` itself. -/
theorem segCross_max_of_lineCross_TTI {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C) {q_a q_b p x_max r : Point}
    (hqb_out : q_b ∉ convexHull ℝ (C : Set Point))
    (hpC : p ∈ C) (hx_maxC : x_max ∈ C) (hrC : r ∈ C)
    (hTTI : (openSegment ℝ q_a q_b ∩ convexHull ℝ (C : Set Point)).Nonempty)
    (hCTI_max : (openSegment ℝ q_b x_max ∩ convexHull ℝ (C : Set Point)).Nonempty)
    (sgn : ℝ)
    (hp_pos : 0 < sgn * orient q_a q_b p)
    (hx_pos : 0 < sgn * orient q_a q_b x_max)
    (hr_le : sgn * orient q_a q_b r ≤ sgn * orient q_a q_b x_max)
    (hcr_r : SegCross s(q_a, p) s(q_b, r))
    (hlc : LineCrossSeg (lineThrough q_b x_max) s(q_a, p))
    (hnot_col : orient q_a p x_max ≠ 0) :
    SegCross s(q_a, p) s(q_b, x_max) := by
  have hqb_ne_x : q_b ≠ x_max := fun h ↦ by
    subst h; exact hqb_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr hx_maxC))
  rw [lineCrossSeg_lineThrough_iff hqb_ne_x] at hlc
  set α := (-orient q_b x_max q_a) / (orient q_b x_max p - orient q_b x_max q_a)
  have hden_ne : orient q_b x_max p - orient q_b x_max q_a ≠ 0 := fun h0 ↦ by
    have heq : orient q_b x_max p = orient q_b x_max q_a := sub_eq_zero.mp h0
    rw [heq] at hlc; nlinarith [sq_nonneg (orient q_b x_max q_a)]
  have hα0 : 0 < α := by
    dsimp only [α]
    rcases lt_or_gt_of_ne (show orient q_b x_max q_a ≠ 0 from fun h ↦ by
        rw [h, zero_mul] at hlc; exact lt_irrefl 0 hlc) with h1 | h1
    · exact div_pos (by linarith) (by nlinarith)
    · exact div_pos_of_neg_of_neg (by linarith) (by nlinarith)
  have hα1 : α < 1 := by
    dsimp only [α]
    rcases lt_or_gt_of_ne (show orient q_b x_max q_a ≠ 0 from fun h ↦ by
        rw [h, zero_mul] at hlc; exact lt_irrefl 0 hlc) with h1 | h1
    · exact (div_lt_one (by nlinarith)).mpr (by nlinarith)
    · rw [div_lt_one_of_neg (by nlinarith)]; nlinarith
  set z : Point := (1 - α) • q_a + α • p
  have hz_or : orient q_b x_max z = 0 := by
    dsimp only [z]; rw [orient_affine_comb]; dsimp only [α]; field_simp [hden_ne]; ring
  obtain ⟨lam, hlam_eq⟩ := exists_affine_param_of_orient_eq_zero hqb_ne_x hz_or
  have hTTI' : (openSegment ℝ q_b q_a ∩ convexHull ℝ (C : Set Point)).Nonempty := by
    rw [openSegment_symm]; exact hTTI
  by_cases hlam0 : lam ≤ 0
  · exact False.elim (not_neg_param_of_TTI hqb_out hx_maxC hpC hTTI' hlam0 hα0 hα1 hlam_eq.symm)
  · push Not at hlam0
    by_cases hlam1 : lam < 1
    · rw [segCross_mk]
      have hqa_p_qb_ne : orient q_a p q_b ≠ 0 := fun h0 ↦ by
        have h' : orient q_a q_b p = 0 := by rw [orient_swap_right]; linarith
        rw [h', mul_zero] at hp_pos; exact lt_irrefl 0 hp_pos
      exact properCross_of_inter_params hα0 hα1 hlam0 hlam1 hlam_eq hqa_p_qb_ne
    · push Not at hlam1
      by_cases hrx : r = x_max
      · rwa [← hrx]
      · exfalso
        have hlam_gt1 : 1 < lam := by
          rcases lt_or_eq_of_le hlam1 with hgt | heq1
          · exact hgt
          · exfalso
            rw [← heq1, sub_self, zero_smul, one_smul, zero_add] at hlam_eq
            have hor_x : orient q_a p x_max = 0 := by
              rw [← hlam_eq]; dsimp only [z]
              rw [orient_affine_comb, orient_self_left, orient_self_right]; ring
            exact hnot_col hor_x
        obtain ⟨β, γ, hβ0, hβ1, hγ0, hγ1, hm_eq⟩ :=
          ((segCross_mk ..).mp hcr_r).exists_inter_params
        set m : Point := (1 - β) • q_a + β • p
        have hm_qbr : m = (1 - γ) • q_b + γ • r := hm_eq
        have hz_ab1 : sgn * orient q_a q_b z = α * (sgn * orient q_a q_b p) := by
          dsimp only [z]; rw [orient_affine_comb, orient_self_left]; ring
        have hz_ab2 : sgn * orient q_a q_b z = lam * (sgn * orient q_a q_b x_max) := by
          rw [hlam_eq, orient_affine_comb, orient_self_right]; ring
        have hm_ab1 : sgn * orient q_a q_b m = β * (sgn * orient q_a q_b p) := by
          dsimp only [m]; rw [orient_affine_comb, orient_self_left]; ring
        have hm_ab2 : sgn * orient q_a q_b m = γ * (sgn * orient q_a q_b r) := by
          rw [hm_qbr, orient_affine_comb, orient_self_right]; ring
        by_cases hβα : α ≤ β
        · have h1 : lam * (sgn * orient q_a q_b x_max) ≤ γ * (sgn * orient q_a q_b r) := by
            have hle1 : α * (sgn * orient q_a q_b p) ≤ β * (sgn * orient q_a q_b p) :=
              mul_le_mul_of_nonneg_right hβα hp_pos.le
            linarith
          have h2 : sgn * orient q_a q_b x_max < lam * (sgn * orient q_a q_b x_max) :=
            lt_mul_of_one_lt_left hx_pos hlam_gt1
          have hr_pos : 0 < sgn * orient q_a q_b r := by
            have : 0 < γ * (sgn * orient q_a q_b r) := by linarith
            exact pos_of_mul_pos_right this hγ0.le
          have h3 : γ * (sgn * orient q_a q_b r) < sgn * orient q_a q_b r :=
            mul_lt_of_lt_one_left hr_pos hγ1
          linarith
        · push Not at hβα
          have hm_qbx : orient q_b x_max m = ((α - β) / α) * orient q_b x_max q_a := by
            have h1 : m = ((α - β) / α) • q_a + (β / α) • z := by
              dsimp only [m, z]; ext i
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              field_simp [hα0.ne']; ring
            rw [h1, orient_comb₂ _ _ _ _ (by field_simp [hα0.ne']; ring), hz_or]; ring
          have hm_qbx2 : orient q_b x_max m = γ * orient q_b x_max r := by
            rw [hm_qbr, orient_affine_comb, orient_self_left]; ring
          have hpr_sep : orient q_b x_max p * orient q_b x_max r < 0 := by
            have hr_eq : orient q_b x_max r = ((α - β) / (α * γ)) * orient q_b x_max q_a := by
              have hne : γ ≠ 0 := hγ0.ne'
              have hne' : α ≠ 0 := hα0.ne'
              have hcomb := hm_qbx.symm.trans hm_qbx2
              field_simp [hne, hne'] at hcomb ⊢; linarith
            rw [hr_eq]
            have hpos : 0 < (α - β) / (α * γ) := div_pos (by linarith) (mul_pos hα0 hγ0)
            have : orient q_b x_max p * (((α - β) / (α * γ)) * orient q_b x_max q_a) =
                ((α - β) / (α * γ)) * (orient q_b x_max q_a * orient q_b x_max p) := by ring
            rw [this]; exact mul_neg_of_pos_of_neg hpos hlc
          set δ := (-orient q_b x_max p) / (orient q_b x_max r - orient q_b x_max p)
          have hden_pr : orient q_b x_max r - orient q_b x_max p ≠ 0 := fun h0 ↦ by
            have heq : orient q_b x_max r = orient q_b x_max p := sub_eq_zero.mp h0
            rw [heq] at hpr_sep; nlinarith [sq_nonneg (orient q_b x_max p)]
          have hδ0 : 0 < δ := by
            dsimp only [δ]
            rcases lt_or_gt_of_ne (show orient q_b x_max p ≠ 0 from fun h ↦ by
                rw [h, zero_mul] at hpr_sep; exact lt_irrefl 0 hpr_sep) with h1 | h1
            · exact div_pos (by linarith) (by nlinarith)
            · exact div_pos_of_neg_of_neg (by linarith) (by nlinarith)
          have hδ1 : δ < 1 := by
            dsimp only [δ]
            rcases lt_or_gt_of_ne (show orient q_b x_max p ≠ 0 from fun h ↦ by
                rw [h, zero_mul] at hpr_sep; exact lt_irrefl 0 hpr_sep) with h1 | h1
            · exact (div_lt_one (by nlinarith)).mpr (by nlinarith)
            · rw [div_lt_one_of_neg (by nlinarith)]; nlinarith
          set w : Point := (1 - δ) • p + δ • r
          have hw_qbx : orient q_b x_max w = 0 := by
            dsimp only [w]; rw [orient_affine_comb]; dsimp only [δ]; field_simp [hden_pr]; ring
          obtain ⟨μ, hμ_eq⟩ := exists_affine_param_of_orient_eq_zero hqb_ne_x hw_qbx
          have hqap_qb_ne : orient q_a p q_b ≠ 0 := fun h0 ↦ by
            have h' : orient q_a q_b p = 0 := by rw [orient_swap_right]; linarith
            rw [h', mul_zero] at hp_pos; exact lt_irrefl 0 hp_pos
          have hqap_z : orient q_a p z = 0 := by
            dsimp only [z]; rw [orient_affine_comb, orient_self_left, orient_self_right]; ring
          have hqap_x : orient q_a p x_max = ((lam - 1) / lam) * orient q_a p q_b := by
            have h1 := hqap_z; rw [hlam_eq, orient_affine_comb] at h1
            field_simp [hlam0.ne']; linarith
          have hqap_w1 : orient q_a p w = δ * orient q_a p r := by
            dsimp only [w]; rw [orient_affine_comb, orient_self_right]; ring
          have hqap_w2 : orient q_a p w = ((lam - μ) / lam) * orient q_a p q_b := by
            rw [hμ_eq, orient_affine_comb, hqap_x]; field_simp [hlam0.ne']; ring
          have hqap_mul : orient q_a p q_b * orient q_a p r < 0 :=
            ((segCross_mk ..).mp hcr_r).left_lt
          have hμ_gt_lam : lam < μ := by
            have hprod : ((lam - μ) / lam) * (orient q_a p q_b * orient q_a p q_b) =
                δ * (orient q_a p q_b * orient q_a p r) := by
              have := congrArg (orient q_a p q_b * ·) (hqap_w2.symm.trans hqap_w1)
              linarith
            have hneg : ((lam - μ) / lam) * (orient q_a p q_b * orient q_a p q_b) < 0 := by
              rw [hprod]; exact mul_neg_of_pos_of_neg hδ0 hqap_mul
            have hfrac_neg : (lam - μ) / lam < 0 := by
              nlinarith [mul_self_pos.mpr hqap_qb_ne]
            have hsub_neg : lam - μ < 0 := by
              have := mul_neg_of_neg_of_pos hfrac_neg hlam0
              rwa [div_mul_cancel₀ _ hlam0.ne'] at this
            linarith
          have hp_ne_x : p ≠ x_max := fun h ↦ by
            subst h; rw [orient_self_right, mul_zero] at hlc; exact lt_irrefl 0 hlc
          have hw_hull : w ∈ convexHull ℝ ((C : Set Point) \ {x_max}) :=
            convex_convexHull ℝ _
              (subset_convexHull ℝ ((C : Set Point) \ {x_max}) ⟨Finset.mem_coe.mpr hpC, hp_ne_x⟩)
              (subset_convexHull ℝ ((C : Set Point) \ {x_max}) ⟨Finset.mem_coe.mpr hrC, hrx⟩)
              (by linarith) hδ0.le (by ring)
          obtain ⟨z₀, ⟨s₁, s₂, hs₁0, hs₂0, hssum, hz₀_eq⟩, hz₀_hull⟩ := hCTI_max
          have hz₀_ne_x : z₀ ≠ x_max := by
            intro h; rw [← hz₀_eq] at h
            have h1 : s₁ • (q_b - x_max) = 0 := by
              ext i; have hi := congrArg (fun pt : Point ↦ pt i) h
              simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
                smul_eq_mul] at hi ⊢
              linear_combination hi - x_max i * hssum
            rcases smul_eq_zero.mp h1 with h0 | h0
            · linarith
            · exact hqb_ne_x (sub_eq_zero.mp h0)
          have hden : 0 < μ - s₂ := by linarith
          have hx_seg : x_max ∈ openSegment ℝ z₀ w := by
            refine ⟨(μ - 1) / (μ - s₂), (1 - s₂) / (μ - s₂),
              div_pos (by linarith) hden, div_pos (by linarith) hden,
              by field_simp [hden.ne']; ring, ?_⟩
            rw [← hz₀_eq, hμ_eq]; ext i
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            field_simp [hden.ne']
            linear_combination ((μ - 1) * q_b i) * hssum
          exact notMem_openSegment_convexHull_of_isInConvexPosition hconv hx_maxC hz₀_hull hz₀_ne_x
            hw_hull hx_seg

/-! ### Degree-Sum Preservation and Budget Arithmetic for `TTI` -/

/-- Any removal-choice flip sequence preserves both segment cardinality and `degSum T`. -/
theorem ReachableR.and_card_and_degSum {Q : Multiset (Sym2 Point) → Prop}
    {S : Multiset (Sym2 Point)} {k : ℕ} (T : Finset Point) (h : ReachableR Q S k) :
    ReachableR (fun W ↦ Q W ∧ W.card = S.card ∧ degSum T W = degSum T S) S k := by
  induction h with
  | done hQ => exact ReachableR.done ⟨hQ, rfl, rfl⟩
  | @step S R s₁ s₂ k hS hcr _ ih =>
    refine ReachableR.step hS hcr (fun t₁ t₂ hf ↦ ?_)
    refine (ih t₁ t₂ hf).mono_pred (fun W ⟨hQW, hcard, hdeg⟩ ↦ ⟨hQW, ?_, ?_⟩)
    · rw [hcard, hS, Multiset.card_cons, Multiset.card_cons,
        Multiset.card_cons, Multiset.card_cons]
    · rw [hdeg, hS, degSum_eq_sum, degSum_eq_sum]
      exact Finset.sum_congr rfl (fun p _ ↦ hf.vertexDegree_eq R p)

/-- Explicit `O(2^w · d(n))` budget function for the `TTI` case of Theorem 3.4. -/
def fTTI (d : ℕ → ℕ) (n w : ℕ) : ℕ :=
  if w = 0 then d n else (14 * 2 ^ w - 24) * d n

private theorem fTTI_mono (d : ℕ → ℕ) (n : ℕ) {a b : ℕ} (hab : a ≤ b) :
    fTTI d n a ≤ fTTI d n b := by
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 0
    · subst hb; exact le_rfl
    · simp only [fTTI, ↓reduceIte, hb]
      have hpow : 2 ≤ 2 ^ b := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc d n = 1 * d n := (one_mul _).symm
        _ ≤ (14 * 2 ^ b - 24) * d n := Nat.mul_le_mul_right _ (by omega)
  · have hb : b ≠ 0 := by omega
    simp only [fTTI, ha, hb, ↓reduceIte]
    have hpow : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hab
    exact Nat.mul_le_mul_right _ (by omega)

private theorem fTTI_le (d : ℕ → ℕ) (n t : ℕ) : fTTI d n t ≤ 14 * 2 ^ t * d n := by
  by_cases ht : t = 0
  · subst ht; simp only [fTTI, ↓reduceIte, pow_zero, mul_one]
    exact Nat.le_mul_of_pos_left _ (by norm_num)
  · simp only [fTTI, ht, ↓reduceIte]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

private theorem pow_two_add_le {a b w : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ w) :
    2 ^ a + 2 ^ b ≤ 2 + 2 ^ (w - 1) := by
  have ha2 : 2 ≤ 2 ^ a := by simpa using Nat.pow_le_pow_right (n := 2) (by norm_num) ha
  have hb2 : 2 ≤ 2 ^ b := by simpa using Nat.pow_le_pow_right (n := 2) (by norm_num) hb
  have hpow_le : 2 ^ (a + b) ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hab
  have h2w : 2 * 2 ^ (w - 1) = 2 ^ w := by
    cases w with | zero => omega | succ k => simp [pow_succ, mul_comm]
  have hprod : 2 * (2 ^ a + 2 ^ b) ≤ 2 ^ (a + b) + 4 := by
    rw [pow_add]
    zify at ha2 hb2 ⊢
    nlinarith
  omega

private theorem fTTI_split_le {d : ℕ → ℕ} {n w a b : ℕ} (hn2 : 2 ≤ n) (hdn : n / 2 ≤ d n)
    (hw : 2 ≤ w) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ w) :
    fTTI d n (w - 1) + n + 1 + fTTI d n a + fTTI d n b ≤ fTTI d n w := by
  have hw1 : w - 1 ≠ 0 := by omega
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hw0 : w ≠ 0 := by omega
  simp only [fTTI, hw1, ha0, hb0, hw0, ↓reduceIte]
  have hsum := pow_two_add_le ha hb hab
  have h2w : 2 * 2 ^ (w - 1) = 2 ^ w := by
    cases w with | zero => omega | succ k => simp [pow_succ, mul_comm]
  have hpa : 2 ≤ 2 ^ a := by simpa using Nat.pow_le_pow_right (n := 2) (by norm_num) ha
  have hpb : 2 ≤ 2 ^ b := by simpa using Nat.pow_le_pow_right (n := 2) (by norm_num) hb
  have hpw1 : 2 ≤ 2 ^ (w - 1) := by
    simpa using Nat.pow_le_pow_right (n := 2) (by norm_num) (by omega : 1 ≤ w - 1)
  have hpw : 4 ≤ 2 ^ w := by omega
  have hn4 : n + 1 ≤ 4 * d n := by omega
  have hcoef : (14 * 2 ^ (w - 1) - 24) + (14 * 2 ^ a - 24) + (14 * 2 ^ b - 24) + 4 ≤
      14 * 2 ^ w - 24 := by omega
  calc (14 * 2 ^ (w - 1) - 24) * d n + n + 1 + (14 * 2 ^ a - 24) * d n +
        (14 * 2 ^ b - 24) * d n
      ≤ (14 * 2 ^ (w - 1) - 24) * d n + 4 * d n + (14 * 2 ^ a - 24) * d n +
        (14 * 2 ^ b - 24) * d n := by omega
    _ = ((14 * 2 ^ (w - 1) - 24) + (14 * 2 ^ a - 24) + (14 * 2 ^ b - 24) + 4) * d n := by ring
    _ ≤ (14 * 2 ^ w - 24) * d n := Nat.mul_le_mul_right _ hcoef

private theorem fTTI_two_prev_le {d : ℕ → ℕ} {n w : ℕ} (hn2 : 2 ≤ n) (hdn : n / 2 ≤ d n)
    (hw : 2 ≤ w) :
    fTTI d n (w - 1) + n + 1 + fTTI d n (w - 1) + n ≤ fTTI d n w := by
  have hw1 : w - 1 ≠ 0 := by omega
  have hw0 : w ≠ 0 := by omega
  simp only [fTTI, hw1, hw0, ↓reduceIte]
  have h2w : 2 * 2 ^ (w - 1) = 2 ^ w := by
    cases w with | zero => omega | succ k => simp [pow_succ, mul_comm]
  have hpw1 : 2 ≤ 2 ^ (w - 1) := by
    simpa using Nat.pow_le_pow_right (n := 2) (by norm_num) (by omega : 1 ≤ w - 1)
  have hpw : 4 ≤ 2 ^ w := by omega
  have h2n : 2 * n + 1 ≤ 7 * d n := by omega
  have hcoef : 2 * (14 * 2 ^ (w - 1) - 24) + 7 ≤ 14 * 2 ^ w - 24 := by omega
  calc (14 * 2 ^ (w - 1) - 24) * d n + n + 1 + (14 * 2 ^ (w - 1) - 24) * d n + n
      ≤ 2 * ((14 * 2 ^ (w - 1) - 24) * d n) + 7 * d n := by omega
    _ = (2 * (14 * 2 ^ (w - 1) - 24) + 7) * d n := by ring
    _ ≤ (14 * 2 ^ w - 24) * d n := Nat.mul_le_mul_right _ hcoef

private theorem nat_le_two_pow_pred (t : ℕ) (ht : 1 ≤ t) : t ≤ 2 ^ (t - 1) := by
  induction t with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ j =>
      have h := ih (by omega)
      simp only [Nat.add_sub_cancel, pow_succ] at h ⊢
      omega

private theorem fTTI_top_TT_le {d : ℕ → ℕ} {n t m : ℕ} (hn2 : 2 ≤ n) (hdn : n / 2 ≤ d n)
    (hm1 : 1 ≤ m) (hmt : m ≤ t) :
    fTTI d n (t - m) + m * n ≤ fTTI d n t := by
  have hn3 : n ≤ 3 * d n := by omega
  by_cases ht1 : t = 1
  · have hm_eq : m = 1 := by omega
    subst ht1; subst hm_eq
    simp only [Nat.sub_self, one_mul, fTTI, ↓reduceIte, one_ne_zero]
    omega
  · have ht2 : 2 ≤ t := by omega
    have htm_le : fTTI d n (t - m) ≤ fTTI d n (t - 1) := fTTI_mono d n (by omega)
    have ht_pow : t ≤ 2 ^ (t - 1) := nat_le_two_pow_pred t (by omega)
    have hmn : m * n ≤ 3 * 2 ^ (t - 1) * d n := by
      calc m * n ≤ t * (3 * d n) := Nat.mul_le_mul hmt hn3
        _ ≤ 2 ^ (t - 1) * (3 * d n) := Nat.mul_le_mul_right _ ht_pow
        _ = 3 * 2 ^ (t - 1) * d n := by ring
    have ht1_ne : t - 1 ≠ 0 := by omega
    have ht0_ne : t ≠ 0 := by omega
    have h2t : 2 * 2 ^ (t - 1) = 2 ^ t := by
      cases t with | zero => omega | succ k => simp [pow_succ, mul_comm]
    have hpt1 : 2 ≤ 2 ^ (t - 1) := by
      simpa using Nat.pow_le_pow_right (n := 2) (by norm_num) (by omega : 1 ≤ t - 1)
    have hpt : 4 ≤ 2 ^ t := by omega
    have hcoef : (14 * 2 ^ (t - 1) - 24) + 3 * 2 ^ (t - 1) ≤ 14 * 2 ^ t - 24 := by omega
    calc fTTI d n (t - m) + m * n
        ≤ fTTI d n (t - 1) + 3 * 2 ^ (t - 1) * d n := Nat.add_le_add htm_le hmn
      _ = ((14 * 2 ^ (t - 1) - 24) + 3 * 2 ^ (t - 1)) * d n := by
          simp only [fTTI, ht1_ne, ↓reduceIte]; ring
      _ ≤ (14 * 2 ^ t - 24) * d n := Nat.mul_le_mul_right _ hcoef
      _ = fTTI d n t := by simp only [fTTI, ht0_ne, ↓reduceIte]

/-! ### Helper Lemmas on `degSum {q, q'}` -/

private theorem degSum_pair_eq {q q' : Point} (hqq' : q ≠ q') (S : Multiset (Sym2 Point)) :
    degSum ({q, q'} : Finset Point) S = vertexDegree S q + vertexDegree S q' := by
  rw [degSum_eq_sum, Finset.sum_pair hqq']

private theorem degSum_pair_cons_CT {C : Finset Point} {q q' q_a p : Point}
    (hq_out : q ∉ convexHull ℝ (C : Set Point))
    (hq'_out : q' ∉ convexHull ℝ (C : Set Point))
    (hqq' : q ≠ q') (hqa : q_a = q ∨ q_a = q') (hpC : p ∈ C) (R : Multiset (Sym2 Point)) :
    degSum ({q, q'} : Finset Point) (s(q_a, p) ::ₘ R) =
      1 + degSum ({q, q'} : Finset Point) R := by
  classical
  have hpq : p ≠ q := fun h ↦ by
    subst h; exact hq_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr hpC))
  have hpq' : p ≠ q' := fun h ↦ by
    subst h; exact hq'_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr hpC))
  rw [degSum_pair_eq hqq', degSum_pair_eq hqq', vertexDegree_cons, vertexDegree_cons]
  rcases hqa with rfl | rfl
  · simp [Sym2.mem_iff, hqq'.symm, hpq'.symm]; omega
  · simp [Sym2.mem_iff, hqq', hpq.symm]; omega

private theorem degSum_pair_cons_TT {q q' : Point} (hqq' : q ≠ q') (R : Multiset (Sym2 Point)) :
    degSum ({q, q'} : Finset Point) (s(q, q') ::ₘ R) =
      2 + degSum ({q, q'} : Finset Point) R := by
  classical
  rw [degSum_pair_eq hqq', degSum_pair_eq hqq', vertexDegree_cons, vertexDegree_cons]
  simp [Sym2.mem_iff]; omega

private theorem degSum_pair_cons_CC {C : Finset Point} {q q' a b : Point}
    (hq_out : q ∉ convexHull ℝ (C : Set Point)) (hq'_out : q' ∉ convexHull ℝ (C : Set Point))
    (hqq' : q ≠ q') (haC : a ∈ C) (hbC : b ∈ C) (R : Multiset (Sym2 Point)) :
    degSum ({q, q'} : Finset Point) (s(a, b) ::ₘ R) = degSum ({q, q'} : Finset Point) R := by
  classical
  have haq : a ≠ q := fun h ↦ by
    subst h; exact hq_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr haC))
  have hbq : b ≠ q := fun h ↦ by
    subst h; exact hq_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr hbC))
  have haq' : a ≠ q' := fun h ↦ by
    subst h; exact hq'_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr haC))
  have hbq' : b ≠ q' := fun h ↦ by
    subst h; exact hq'_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr hbC))
  rw [degSum_pair_eq hqq', degSum_pair_eq hqq', vertexDegree_cons, vertexDegree_cons]
  simp [Sym2.mem_iff, haq.symm, hbq.symm, haq'.symm, hbq'.symm]

/-! ### Complete `TTI` Case of Theorem 3.4 (`thm:2OutsideR`) -/

/-- Phase 3 of `thm_2OutsideR_TTI`: given `s(q_a, p') ::ₘ S₂` with `CrossingFree S₂`,
no `s(q_a, q_b)`, no `CTO'`-segments, and `SegCross s(q_a, p') s(q_b, r)` for `s(q_b, r) ∈ S₂`,
untangles `s(q_a, p') ::ₘ S₂` within `fTTI d n w - fTTI d n (w - 1) - n` flips using `ih`. -/
private theorem tti_phase3_step {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C)
    {q q' q_a q_b p' r : Point}
    (hq_out : q ∉ convexHull ℝ (C : Set Point))
    (hq'_out : q' ∉ convexHull ℝ (C : Set Point)) (hqq' : q ≠ q')
    (hTTI : (openSegment ℝ q q' ∩ convexHull ℝ (C : Set Point)).Nonempty)
    {P : Finset Point} (hP : P = insert q (insert q' C))
    (hgen : EuclideanSpace.InAffineGeneralPosition (P : Set Point))
    {d : ℕ → ℕ} {n w : ℕ} (hn2 : 2 ≤ n) (hdn : n / 2 ≤ d n) (hw2 : 2 ≤ w)
    (hqa_or : q_a = q ∨ q_a = q') (hqb_or : q_b = q ∨ q_b = q')
    (hq_b_def : q_b = if q_a = q then q' else q)
    (hqa_qb_ne : q_a ≠ q_b)
    (hqa_out : q_a ∉ convexHull ℝ (C : Set Point))
    (hqb_out : q_b ∉ convexHull ℝ (C : Set Point))
    (hP_ab : P = insert q_a (insert q_b C))
    (hTTI_ab : (openSegment ℝ q_a q_b ∩ convexHull ℝ (C : Set Point)).Nonempty)
    (hp'C : p' ∈ C) (hrC : r ∈ C)
    {S₂ : Multiset (Sym2 Point)} (hvS₂ : IsValidMultigraph P S₂) (hcfS₂ : CrossingFree S₂)
    (hS₂_card_lt : S₂.card + 1 ≤ n)
    (hdegS₂_le : degSum ({q, q'} : Finset Point) S₂ ≤ w - 1)
    (hnoTT_S₂ : s(q_a, q_b) ∉ S₂)
    (hnoCTO_S₂ : ∀ s ∈ S₂, ∀ qc ∈ ({q_a, q_b} : Finset Point), ∀ x ∈ C, s = s(qc, x) →
      (openSegment ℝ qc x ∩ convexHull ℝ (C : Set Point)).Nonempty)
    (hqbr_S₂ : s(q_b, r) ∈ S₂) (hcr_r : SegCross s(q_a, p') s(q_b, r))
    (ih : ∀ m < w, ∀ M : Multiset (Sym2 Point), M.card ≤ n → IsValidMultigraph P M →
      degSum ({q, q'} : Finset Point) M ≤ m → UntangleR M (fTTI d n m)) :
    UntangleR (s(q_a, p') ::ₘ S₂) (fTTI d n w - fTTI d n (w - 1) - n) := by
  classical
  set remBudget := fTTI d n w - fTTI d n (w - 1)
  set remBudget2 := remBudget - n
  -- Deduce `p'` and `r` lie on the SAME strict side of `lineThrough q_a q_b`!
  obtain ⟨t_r, u_r, ht_r0, _, hu_r0, _, hm_r_eq⟩ :=
    ((segCross_mk ..).mp hcr_r).exists_inter_params
  have hp'_or_ne : orient q_a q_b p' ≠ 0 := by
    have hp'P : p' ∈ (P : Set Point) := Finset.mem_coe.mpr
      (by rw [hP_ab]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp'C))
    exact orient_ne_zero_of_inAffineGeneralPosition hgen
      (Finset.mem_coe.mpr (by rw [hP_ab]; simp)) (Finset.mem_coe.mpr (by rw [hP_ab]; simp)) hp'P
      hqa_qb_ne (fun h ↦ hqa_out (h ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hp'C)))
      (fun h ↦ hqb_out (h ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hp'C)))
  set sgn : ℝ := if 0 < orient q_a q_b p' then 1 else -1
  have hp'_pos : 0 < sgn * orient q_a q_b p' := by
    dsimp only [sgn]; split_ifs with h
    · linarith
    · have : orient q_a q_b p' < 0 := lt_of_le_of_ne (not_lt.mp h) hp'_or_ne
      linarith
  have hr_pos : 0 < sgn * orient q_a q_b r := by
    have h1 : orient q_a q_b ((1 - t_r) • q_a + t_r • p') =
        orient q_a q_b ((1 - u_r) • q_b + u_r • r) := congrArg (orient q_a q_b) hm_r_eq
    rw [orient_affine_comb, orient_affine_comb, orient_self_left, orient_self_right] at h1
    have h2 : t_r * (sgn * orient q_a q_b p') = u_r * (sgn * orient q_a q_b r) := by
      have := congrArg (sgn * ·) h1; linarith
    have hpos : 0 < u_r * (sgn * orient q_a q_b r) := by
      rw [← h2]; exact mul_pos ht_r0 hp'_pos
    exact pos_of_mul_pos_right hpos hu_r0.le
  -- Maximize `sgn * orient q_a q_b x` over all `CT`-segments of `S₂` on the `sgn`-side!
  let candC : Finset Point := C.filter (fun x ↦
    0 < sgn * orient q_a q_b x ∧ (s(q_a, x) ∈ S₂ ∨ s(q_b, x) ∈ S₂))
  have hcand_ne : candC.Nonempty :=
    ⟨r, Finset.mem_filter.mpr ⟨hrC, hr_pos, Or.inr hqbr_S₂⟩⟩
  obtain ⟨x_max, hx_max_mem, hx_max_ge⟩ :=
    candC.exists_max_image (fun x ↦ sgn * orient q_a q_b x) hcand_ne
  have hx_maxC : x_max ∈ C := (Finset.mem_filter.mp hx_max_mem).1
  have hx_max_pos : 0 < sgn * orient q_a q_b x_max := (Finset.mem_filter.mp hx_max_mem).2.1
  have hx_max_S₂ : s(q_a, x_max) ∈ S₂ ∨ s(q_b, x_max) ∈ S₂ :=
    (Finset.mem_filter.mp hx_max_mem).2.2
  have hmax_all : ∀ s ∈ S₂, ∀ qc ∈ ({q_a, q_b} : Finset Point), ∀ y ∈ C, s = s(qc, y) →
      0 < sgn * orient q_a q_b y → sgn * orient q_a q_b y ≤ sgn * orient q_a q_b x_max := by
    intro s hs qc hqc y hyC hseq hypos
    refine hx_max_ge y (Finset.mem_filter.mpr ⟨hyC, hypos, ?_⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqc
    rcases hqc with rfl | rfl <;> [left; right] <;> rwa [← hseq]
  obtain ⟨q_c, hqc_or, hs_max_S₂⟩ : ∃ q_c, (q_c = q_a ∨ q_c = q_b) ∧ s(q_c, x_max) ∈ S₂ := by
    rcases hx_max_S₂ with h1 | h2
    · exact ⟨q_a, Or.inl rfl, h1⟩
    · exact ⟨q_b, Or.inr rfl, h2⟩
  have hqc_out : q_c ∉ convexHull ℝ (C : Set Point) := by
    rcases hqc_or with rfl | rfl <;> assumption
  have hqc_ne_x : q_c ≠ x_max := fun h ↦ by
    subst h; exact hqc_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr hx_maxC))
  have hlp0 : linePotential (lineThrough q_c x_max) S₂ = 0 :=
    linePotential_zero_of_max_TTI hconv hqa_out hqb_out hTTI_ab hP_ab hvS₂ hcfS₂ hnoTT_S₂
      hnoCTO_S₂ hqc_or hx_maxC hs_max_S₂ sgn hx_max_pos hmax_all
  -- Branch on whether `lineThrough q_c x_max` crosses `s(q_a, p')`!
  by_cases hlc_ap : LineCrossSeg (lineThrough q_c x_max) s(q_a, p')
  · -- Case 3b: `lineThrough q_c x_max` crosses `s(q_a, p')`, so `q_c = q_b` and
    -- `SegCross s(q_a, p') s(q_b, x_max)`!
    have hqc_eq_qb : q_c = q_b := by
      rcases hqc_or with rfl | rfl
      · exfalso
        rw [lineCrossSeg_lineThrough_iff hqc_ne_x, orient_self_left, zero_mul] at hlc_ap
        exact lt_irrefl 0 hlc_ap
      · rfl
    subst q_c
    have hCTI_max : (openSegment ℝ q_b x_max ∩ convexHull ℝ (C : Set Point)).Nonempty :=
      hnoCTO_S₂ s(q_b, x_max) hs_max_S₂ q_b (by simp) x_max hx_maxC rfl
    have hr_le : sgn * orient q_a q_b r ≤ sgn * orient q_a q_b x_max :=
      hmax_all s(q_b, r) hqbr_S₂ q_b (by simp) r hrC rfl hr_pos
    have hnot_col : orient q_a p' x_max ≠ 0 := by
      have hp'_ne_x : p' ≠ x_max := fun h ↦ by
        subst h
        rw [lineCrossSeg_lineThrough_iff hqc_ne_x, orient_self_right, mul_zero] at hlc_ap
        exact lt_irrefl 0 hlc_ap
      have hqa_ne_p' : q_a ≠ p' := fun h ↦ by
        subst h; exact hqa_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr hp'C))
      have hqa_ne_x : q_a ≠ x_max := fun h ↦ by
        subst h; exact hqa_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr hx_maxC))
      exact orient_ne_zero_of_inAffineGeneralPosition hgen
        (Finset.mem_coe.mpr (by rw [hP_ab]; simp))
        (Finset.mem_coe.mpr (by
          rw [hP_ab]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp'C)))
        (Finset.mem_coe.mpr (by
          rw [hP_ab]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx_maxC)))
        hqa_ne_p' hqa_ne_x hp'_ne_x
    have hcr_max : SegCross s(q_a, p') s(q_b, x_max) :=
      segCross_max_of_lineCross_TTI hconv hqb_out hp'C hx_maxC hrC hTTI_ab hCTI_max sgn
        hp'_pos hx_max_pos hr_le hcr_r hlc_ap hnot_col
    -- Perform 1 flip of `s(q_a, p')` and `s(q_b, x_max)`!
    set R := S₂.erase s(q_b, x_max)
    have hS₂_eq : S₂ = s(q_b, x_max) ::ₘ R := (Multiset.cons_erase hs_max_S₂).symm
    have hStep_eq : s(q_a, p') ::ₘ S₂ = s(q_a, p') ::ₘ s(q_b, x_max) ::ₘ R := by rw [hS₂_eq]
    have hrem2_ge1 : 1 ≤ remBudget2 := by
      have hle2 := fTTI_two_prev_le hn2 hdn hw2; omega
    set remBudget3 := remBudget2 - 1
    have hrem2_eq : remBudget2 = remBudget3 + 1 := by omega
    rw [hrem2_eq]
    refine ReachableR.step hStep_eq hcr_max (fun t₁ t₂ hf ↦ ?_)
    have hvR : IsValidMultigraph P R := by
      rw [isValidMultigraph_iff]
      exact ⟨hgen, fun s hs ↦ ⟨hvS₂.not_isDiag (Multiset.mem_of_mem_erase hs),
        fun z hz ↦ hvS₂.mem_endpoints (Multiset.mem_of_mem_erase hs) hz⟩⟩
    have hR_card : R.card + 2 ≤ n := by
      have := congrArg Multiset.card hS₂_eq; rw [Multiset.card_cons] at this; omega
    have hdegR : degSum ({q, q'} : Finset Point) R ≤ w - 2 := by
      have := degSum_pair_cons_CT hq_out hq'_out hqq' hqb_or hx_maxC R
      rw [← hS₂_eq] at this; omega
    rcases isFlipOutcome_pair_eq hf with hout1 | hout2
    · -- Outcome 1: `{s(q_a, q_b), s(p', x_max)}`!
      -- Untangle `s(p', x_max) ::ₘ R` (`degSum ≤ w - 2`), then insert `s(q, q')` in `≤ n`!
      have hpair1 : (t₁ ::ₘ t₂ ::ₘ 0 : Multiset (Sym2 Point)) =
          s(q_a, q_b) ::ₘ s(p', x_max) ::ₘ 0 := hout1
      have hqq'_ab : s(q_a, q_b) = s(q, q') := by
        rcases hqa_or with rfl | rfl
        · rw [hq_b_def]; simp
        · rw [hq_b_def]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hqq'.symm), Sym2.eq_swap]
      have hrew_out1 : t₁ ::ₘ t₂ ::ₘ R = (s(p', x_max) ::ₘ R) + {s(q, q')} := by
        have h1 : t₁ ::ₘ t₂ ::ₘ R = (t₁ ::ₘ t₂ ::ₘ 0) + R := by
          rw [Multiset.cons_add, Multiset.cons_add, Multiset.zero_add]
        rw [h1, hpair1, hqq'_ab, Multiset.cons_add, Multiset.cons_add, Multiset.zero_add,
          add_comm, Multiset.singleton_add, Multiset.cons_swap]
      rw [hrew_out1]
      have hp'_ne_x : p' ≠ x_max := fun h ↦ by
        subst h
        rw [lineCrossSeg_lineThrough_iff hqc_ne_x, orient_self_right, mul_zero] at hlc_ap
        exact lt_irrefl 0 hlc_ap
      have hv_pxR : IsValidMultigraph P (s(p', x_max) ::ₘ R) := by
        rw [isValidMultigraph_iff]
        refine ⟨hgen, fun s hs ↦ ?_⟩
        rcases Multiset.mem_cons.mp hs with rfl | hs'
        · refine ⟨Sym2.mk_isDiag_iff.not.mpr hp'_ne_x, fun z hz ↦ ?_⟩
          simp only [Sym2.mem_iff] at hz
          rcases hz with rfl | rfl <;>
            (rw [hP]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ‹_›))
        · exact ⟨hvR.not_isDiag hs', fun z hz ↦ hvR.mem_endpoints hs' hz⟩
      have hdeg_pxR : degSum ({q, q'} : Finset Point) (s(p', x_max) ::ₘ R) ≤ w - 2 := by
        rw [degSum_pair_cons_CC hq_out hq'_out hqq' hp'C hx_maxC R]; exact hdegR
      have hpxR_card : (s(p', x_max) ::ₘ R).card ≤ n := by
        rw [Multiset.card_cons]; omega
      have hsub := ((ih (w - 2) (by omega) (s(p', x_max) ::ₘ R) hpxR_card hv_pxR
        hdeg_pxR).and_valid hv_pxR).and_card_and_degSum ({q, q'} : Finset Point)
      refine ((hsub.add_right (U := {s(q, q')})).trans (k₂ := n) (fun W₃ hW₃ ↦ ?_)).mono_budget ?_
      · rcases hW₃ with ⟨W₀, rfl, ⟨⟨hcfW₀, hvW₀⟩, hcardW₀, _⟩⟩
        rw [add_comm, Multiset.singleton_add]
        have hvW : IsValidMultigraph P (s(q, q') ::ₘ W₀) := by
          rw [isValidMultigraph_iff]
          refine ⟨hgen, fun r hr ↦ ?_⟩
          rcases Multiset.mem_cons.mp hr with rfl | hr'
          · refine ⟨Sym2.mk_isDiag_iff.not.mpr hqq', fun z hz ↦ ?_⟩
            simp only [Sym2.mem_iff] at hz
            rcases hz with rfl | rfl <;> (rw [hP]; simp)
          · exact ⟨hvW₀.not_isDiag hr', fun z hz ↦ hvW₀.mem_endpoints hr' hz⟩
        exact untangleR_TT_cons_of_TTI hconv hq_out hq'_out hqq' hTTI hP n W₀ (by omega) hvW
          hcfW₀
      · have hle1 : fTTI d n (w - 2) ≤ fTTI d n (w - 1) := fTTI_mono d n (by omega)
        have hle2 := fTTI_two_prev_le hn2 hdn hw2
        omega
    · -- Outcome 2: `{s(q_a, x_max), s(p', q_b)}`! Split across `lineThrough q_b x_max`!
      obtain ⟨v₀, hv₀_ne, c₀, hnorm₀⟩ := (isLine_lineThrough hqc_ne_x).exists_normal
      have hsep : (inner ℝ v₀ q_a - c₀) * (inner ℝ v₀ p' - c₀) < 0 :=
        (lineCrossSeg_iff_of_normal hnorm₀ q_a p').mp hlc_ap
      set eps : ℝ := if inner ℝ v₀ q_a < c₀ then 1 else -1
      have heps_ne : eps ≠ 0 := by dsimp only [eps]; split_ifs <;> norm_num
      set v : Point := eps • v₀
      set c : ℝ := eps * c₀
      have hv_ne : v ≠ 0 := smul_ne_zero heps_ne hv₀_ne
      have hnorm : ∀ x : Point, x ∈ lineThrough q_b x_max ↔ inner ℝ v x = c := fun x ↦ by
        dsimp only [v, c]; rw [real_inner_smul_left, mul_right_inj' heps_ne]; exact hnorm₀ x
      have hqa_lt : inner ℝ v q_a < c := by
        dsimp only [v, c, eps]; rw [real_inner_smul_left]
        split_ifs with h
        · linarith
        · have hne : inner ℝ v₀ q_a ≠ c₀ := fun heq ↦ by
            rw [heq, sub_self, zero_mul] at hsep; exact lt_irrefl 0 hsep
          have : c₀ < inner ℝ v₀ q_a := lt_of_le_of_ne (not_lt.mp h) hne.symm
          linarith
      have hp'_gt : c < inner ℝ v p' := by
        have hmul : (inner ℝ v q_a - c) * (inner ℝ v p' - c) < 0 :=
          (lineCrossSeg_iff_of_normal hnorm q_a p').mp hlc_ap
        nlinarith
      have hqb_eq : inner ℝ v q_b = c :=
        (hnorm q_b).mp ((mem_lineThrough_iff_orient_eq_zero hqc_ne_x).mpr (orient_self_left _ _))
      have hx_eq : inner ℝ v x_max = c :=
        (hnorm x_max).mp
          ((mem_lineThrough_iff_orient_eq_zero hqc_ne_x).mpr (orient_self_right _ _))
      let R₁ := R.filter (fun s ↦ ∀ x ∈ s, inner ℝ v x ≤ c)
      let R₂ := R.filter (fun s ↦ ¬ ∀ x ∈ s, inner ℝ v x ≤ c)
      have hR_sp : R = R₁ + R₂ := (Multiset.filter_add_not _ R).symm
      let P₁ := P.filter (fun x ↦ inner ℝ v x ≤ c)
      let P₂ := P.filter (fun x ↦ c ≤ inner ℝ v x)
      have hind : IndepSubsets P₁ P₂ :=
        indepSubsets_of_line hv_ne c (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
          (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
      have hR₂_ge : ∀ s ∈ R₂, ∀ x ∈ s, c ≤ inner ℝ v x := by
        intro s hs x hx
        have hsR := (Multiset.mem_filter.mp hs).1
        have hnotle := (Multiset.mem_filter.mp hs).2
        push Not at hnotle
        obtain ⟨y, hys, hygt⟩ := hnotle
        induction s using Sym2.ind with | _ a b =>
        have hno_lc := (linePotential_eq_zero_iff ..).mp hlp0 s(a, b)
          (Multiset.mem_of_mem_erase hsR)
        have hprod : 0 ≤ (inner ℝ v a - c) * (inner ℝ v b - c) := by
          by_contra hlt; push Not at hlt
          exact hno_lc ((lineCrossSeg_iff_of_normal hnorm a b).mpr hlt)
        simp only [Sym2.mem_iff] at hys hx
        rcases hys with rfl | rfl <;> rcases hx with rfl | rfl <;> nlinarith
      have hqa_ne_x : q_a ≠ x_max := fun h ↦ by
        subst h; exact hqa_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr hx_maxC))
      have hqb_ne_p' : q_b ≠ p' := fun h ↦ by
        subst h; exact hqb_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr hp'C))
      have hv1_P₁ : IsValidMultigraph P₁ (s(q_a, x_max) ::ₘ R₁) := by
        rw [isValidMultigraph_iff]
        refine ⟨hgen.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)), fun s hs ↦ ?_⟩
        rcases Multiset.mem_cons.mp hs with rfl | hs'
        · refine ⟨Sym2.mk_isDiag_iff.not.mpr hqa_ne_x, fun z hz ↦ ?_⟩
          simp only [Sym2.mem_iff] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨by rw [hP_ab]; simp, hqa_lt.le⟩
          · exact Finset.mem_filter.mpr
              ⟨(by rw [hP_ab]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx_maxC)),
                hx_eq.le⟩
        · exact ⟨hvR.not_isDiag (Multiset.mem_filter.mp hs').1, fun z hz ↦
            Finset.mem_filter.mpr ⟨hvR.mem_endpoints (Multiset.mem_filter.mp hs').1 hz,
              (Multiset.mem_filter.mp hs').2 z hz⟩⟩
      have hv2_P₂ : IsValidMultigraph P₂ (s(q_b, p') ::ₘ R₂) := by
        rw [isValidMultigraph_iff]
        refine ⟨hgen.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)), fun s hs ↦ ?_⟩
        rcases Multiset.mem_cons.mp hs with rfl | hs'
        · refine ⟨Sym2.mk_isDiag_iff.not.mpr hqb_ne_p', fun z hz ↦ ?_⟩
          simp only [Sym2.mem_iff] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨by rw [hP_ab]; simp, hqb_eq.ge⟩
          · exact Finset.mem_filter.mpr
              ⟨(by rw [hP_ab]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp'C)),
                hp'_gt.le⟩
        · exact ⟨hvR.not_isDiag (Multiset.mem_filter.mp hs').1, fun z hz ↦
            Finset.mem_filter.mpr ⟨hvR.mem_endpoints (Multiset.mem_filter.mp hs').1 hz,
              hR₂_ge s hs' z hz⟩⟩
      have hv1_P : IsValidMultigraph P (s(q_a, x_max) ::ₘ R₁) := by
        rw [isValidMultigraph_iff]
        exact ⟨hgen, fun s hs ↦ ⟨hv1_P₁.not_isDiag hs, fun z hz ↦
          Finset.filter_subset _ P (hv1_P₁.mem_endpoints hs hz)⟩⟩
      have hv2_P : IsValidMultigraph P (s(q_b, p') ::ₘ R₂) := by
        rw [isValidMultigraph_iff]
        exact ⟨hgen, fun s hs ↦ ⟨hv2_P₂.not_isDiag hs, fun z hz ↦
          Finset.filter_subset _ P (hv2_P₂.mem_endpoints hs hz)⟩⟩
      set w₁ := degSum ({q, q'} : Finset Point) (s(q_a, x_max) ::ₘ R₁)
      set w₂ := degSum ({q, q'} : Finset Point) (s(q_b, p') ::ₘ R₂)
      have hw₁_ge1 : 1 ≤ w₁ := by
        dsimp only [w₁]; rw [degSum_pair_cons_CT hq_out hq'_out hqq' hqa_or hx_maxC R₁]; omega
      have hw₂_ge1 : 1 ≤ w₂ := by
        dsimp only [w₂]; rw [degSum_pair_cons_CT hq_out hq'_out hqq' hqb_or hp'C R₂]; omega
      have hw₁₂_sum : w₁ + w₂ ≤ w := by
        dsimp only [w₁, w₂]
        rw [degSum_pair_cons_CT hq_out hq'_out hqq' hqa_or hx_maxC R₁,
          degSum_pair_cons_CT hq_out hq'_out hqq' hqb_or hp'C R₂]
        have hsum : degSum ({q, q'} : Finset Point) R₁ + degSum ({q, q'} : Finset Point) R₂ =
            degSum ({q, q'} : Finset Point) R := by rw [← degSum_add, ← hR_sp]
        omega
      have h1_card : (s(q_a, x_max) ::ₘ R₁).card ≤ n := by
        have : R₁.card ≤ R.card := Multiset.card_le_card (Multiset.filter_le _ R)
        rw [Multiset.card_cons]; omega
      have h2_card : (s(q_b, p') ::ₘ R₂).card ≤ n := by
        have : R₂.card ≤ R.card := Multiset.card_le_card (Multiset.filter_le _ R)
        rw [Multiset.card_cons]; omega
      have hu1 := ih w₁ (by omega) (s(q_a, x_max) ::ₘ R₁) h1_card hv1_P le_rfl
      have hu2 := ih w₂ (by omega) (s(q_b, p') ::ₘ R₂) h2_card hv2_P le_rfl
      have hcomb := untangleR_add_of_indep hind hv1_P₁ hv2_P₂ hu1 hu2
      have hpair2 : (t₁ ::ₘ t₂ ::ₘ 0 : Multiset (Sym2 Point)) =
          s(q_a, x_max) ::ₘ s(q_b, p') ::ₘ 0 := by
        rw [Sym2.eq_swap (a := p') (b := q_b)] at hout2
        exact hout2
      have hrew_out2 : t₁ ::ₘ t₂ ::ₘ R =
          (s(q_a, x_max) ::ₘ R₁) + (s(q_b, p') ::ₘ R₂) := by
        have h1 : t₁ ::ₘ t₂ ::ₘ R = (t₁ ::ₘ t₂ ::ₘ 0) + R := by
          rw [Multiset.cons_add, Multiset.cons_add, Multiset.zero_add]
        rw [h1, hpair2, hR_sp, Multiset.cons_add, Multiset.cons_add, Multiset.zero_add,
          Multiset.cons_add, Multiset.add_cons, Multiset.cons_swap]
      rw [hrew_out2]
      refine hcomb.mono_budget ?_
      have hsp := fTTI_split_le hn2 hdn hw2 hw₁_ge1 hw₂_ge1 hw₁₂_sum
      omega
  · -- Case 3a: `¬ LineCrossSeg (lineThrough q_c x_max) s(q_a, p')`!
    -- Split `s(q_a, p') ::ₘ S₂` along `lineThrough q_c x_max`!
    obtain ⟨v₀, hv₀_ne, c₀, hnorm₀⟩ := (isLine_lineThrough hqc_ne_x).exists_normal
    have hnonneg : 0 ≤ (inner ℝ v₀ q_a - c₀) * (inner ℝ v₀ p' - c₀) := by
      by_contra hlt; push Not at hlt
      exact hlc_ap ((lineCrossSeg_iff_of_normal hnorm₀ q_a p').mpr hlt)
    set eps : ℝ := if inner ℝ v₀ q_a < c₀ ∨ inner ℝ v₀ p' < c₀ then -1 else 1
    have heps_ne : eps ≠ 0 := by dsimp only [eps]; split_ifs <;> norm_num
    set v : Point := eps • v₀
    set c : ℝ := eps * c₀
    have hv_ne : v ≠ 0 := smul_ne_zero heps_ne hv₀_ne
    have hnorm : ∀ x : Point, x ∈ lineThrough q_c x_max ↔ inner ℝ v x = c := fun x ↦ by
      dsimp only [v, c]; rw [real_inner_smul_left, mul_right_inj' heps_ne]; exact hnorm₀ x
    have hqa_ge : c ≤ inner ℝ v q_a := by
      dsimp only [v, c, eps]; rw [real_inner_smul_left]
      split_ifs with h
      · rcases h with h1 | h2 <;> nlinarith
      · push Not at h; linarith
    have hp'_ge : c ≤ inner ℝ v p' := by
      dsimp only [v, c, eps]; rw [real_inner_smul_left]
      split_ifs with h
      · rcases h with h1 | h2 <;> nlinarith
      · push Not at h; linarith
    have hqc_eq : inner ℝ v q_c = c :=
      (hnorm q_c).mp ((mem_lineThrough_iff_orient_eq_zero hqc_ne_x).mpr (orient_self_left _ _))
    have hx_eq : inner ℝ v x_max = c :=
      (hnorm x_max).mp
        ((mem_lineThrough_iff_orient_eq_zero hqc_ne_x).mpr (orient_self_right _ _))
    let W_le := S₂.filter (fun s ↦ ∀ x ∈ s, inner ℝ v x ≤ c)
    let W_gt := S₂.filter (fun s ↦ ¬ ∀ x ∈ s, inner ℝ v x ≤ c)
    have hS₂_sp : S₂ = W_le + W_gt := (Multiset.filter_add_not _ S₂).symm
    let P₁ := P.filter (fun x ↦ inner ℝ v x ≤ c)
    let P₂ := P.filter (fun x ↦ c ≤ inner ℝ v x)
    have hind : IndepSubsets P₁ P₂ :=
      indepSubsets_of_line hv_ne c (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
        (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
    have hs_max_Wle : s(q_c, x_max) ∈ W_le := by
      refine Multiset.mem_filter.mpr ⟨hs_max_S₂, fun z hz ↦ ?_⟩
      simp only [Sym2.mem_iff] at hz
      rcases hz with rfl | rfl <;> linarith
    have hWgt_ge : ∀ s ∈ W_gt, ∀ x ∈ s, c ≤ inner ℝ v x := by
      intro s hs x hx
      have hsS₂ := (Multiset.mem_filter.mp hs).1
      have hnotle := (Multiset.mem_filter.mp hs).2
      push Not at hnotle
      obtain ⟨y, hys, hygt⟩ := hnotle
      induction s using Sym2.ind with | _ a b =>
      have hno_lc := (linePotential_eq_zero_iff ..).mp hlp0 s(a, b) hsS₂
      have hprod : 0 ≤ (inner ℝ v a - c) * (inner ℝ v b - c) := by
        by_contra hlt; push Not at hlt
        exact hno_lc ((lineCrossSeg_iff_of_normal hnorm a b).mpr hlt)
      simp only [Sym2.mem_iff] at hys hx
      rcases hys with rfl | rfl <;> rcases hx with rfl | rfl <;> nlinarith
    have hv_Wle : IsValidMultigraph P₁ W_le := by
      rw [isValidMultigraph_iff]
      exact ⟨hgen.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)), fun s hs ↦
        ⟨hvS₂.not_isDiag (Multiset.mem_filter.mp hs).1, fun z hz ↦
          Finset.mem_filter.mpr ⟨hvS₂.mem_endpoints (Multiset.mem_filter.mp hs).1 hz,
            (Multiset.mem_filter.mp hs).2 z hz⟩⟩⟩
    have hqa_ne_p' : q_a ≠ p' := fun h ↦ by
      subst h; exact hqa_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr hp'C))
    have hv_Wgt : IsValidMultigraph P₂ (s(q_a, p') ::ₘ W_gt) := by
      rw [isValidMultigraph_iff]
      refine ⟨hgen.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)), fun s hs ↦ ?_⟩
      rcases Multiset.mem_cons.mp hs with rfl | hs'
      · refine ⟨Sym2.mk_isDiag_iff.not.mpr hqa_ne_p', fun z hz ↦ ?_⟩
        simp only [Sym2.mem_iff] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨by rw [hP_ab]; simp, hqa_ge⟩
        · exact Finset.mem_filter.mpr
            ⟨(by rw [hP_ab]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp'C)),
              hp'_ge⟩
      · exact ⟨hvS₂.not_isDiag (Multiset.mem_filter.mp hs').1, fun z hz ↦
          Finset.mem_filter.mpr ⟨hvS₂.mem_endpoints (Multiset.mem_filter.mp hs').1 hz,
            hWgt_ge s hs' z hz⟩⟩
    have hv_Wgt_P : IsValidMultigraph P (s(q_a, p') ::ₘ W_gt) := by
      rw [isValidMultigraph_iff]
      exact ⟨hgen, fun s hs ↦ ⟨hv_Wgt.not_isDiag hs, fun z hz ↦
        Finset.filter_subset _ P (hv_Wgt.mem_endpoints hs hz)⟩⟩
    have hcf_Wle : CrossingFree W_le := by
      rw [crossingFree_iff]; intro a ha b hb
      exact crossingFree_iff.mp hcfS₂ a (Multiset.mem_filter.mp ha).1 b
        (Multiset.mem_filter.mp hb).1
    have hqc_in_qq' : q_c = q ∨ q_c = q' := by
      rcases hqc_or with rfl | rfl
      · exact hqa_or
      · exact hqb_or
    have hWle_deg_pos : 1 ≤ degSum ({q, q'} : Finset Point) W_le := by
      have h1 := Multiset.cons_erase hs_max_Wle
      have h2 := degSum_pair_cons_CT hq_out hq'_out hqq' hqc_in_qq' hx_maxC
        (W_le.erase s(q_c, x_max))
      rw [h1] at h2; omega
    have hdeg_Wgt : degSum ({q, q'} : Finset Point) (s(q_a, p') ::ₘ W_gt) ≤ w - 1 := by
      rw [degSum_pair_cons_CT hq_out hq'_out hqq' hqa_or hp'C W_gt]
      have hsum : degSum ({q, q'} : Finset Point) W_le + degSum ({q, q'} : Finset Point) W_gt =
          degSum ({q, q'} : Finset Point) S₂ := by rw [← degSum_add, ← hS₂_sp]
      omega
    have hWgt_card : (s(q_a, p') ::ₘ W_gt).card ≤ n := by
      have : W_gt.card ≤ S₂.card := Multiset.card_le_card (Multiset.filter_le _ S₂)
      rw [Multiset.card_cons]; omega
    have hIH := ih (w - 1) (by omega) (s(q_a, p') ::ₘ W_gt) hWgt_card hv_Wgt_P hdeg_Wgt
    have hcomb := untangleR_add_of_indep hind hv_Wle hv_Wgt
      (ReachableR.done hcf_Wle : UntangleR W_le 0) hIH
    rw [zero_add] at hcomb
    have hrew : W_le + (s(q_a, p') ::ₘ W_gt) = s(q_a, p') ::ₘ S₂ := by
      rw [Multiset.add_cons, ← hS₂_sp]
    rw [hrew] at hcomb
    refine hcomb.mono_budget ?_
    have hle2 := fTTI_two_prev_le hn2 hdn hw2
    omega

/-- Core strong induction on `degSum {q, q'} M` for `thm_2OutsideR_TTI`. -/
private theorem thm_2OutsideR_TTI_degSum {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C)
    {q q' : Point} (hq_out : q ∉ convexHull ℝ (C : Set Point))
    (hq'_out : q' ∉ convexHull ℝ (C : Set Point)) (hqq' : q ≠ q')
    (hTTI : (openSegment ℝ q q' ∩ convexHull ℝ (C : Set Point)).Nonempty)
    {P : Finset Point} (hP : P = insert q (insert q' C))
    (hgen : EuclideanSpace.InAffineGeneralPosition (P : Set Point))
    {d : ℕ → ℕ} (hd : IsConvexUntangleBoundR d)
    {n : ℕ} (hn2 : 2 ≤ n) (hdn : n / 2 ≤ d n) :
    ∀ (w : ℕ) (M : Multiset (Sym2 Point)),
      M.card ≤ n → IsValidMultigraph P M →
      degSum ({q, q'} : Finset Point) M ≤ w →
      UntangleR M (fTTI d n w) := by
  classical
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro M hMcard hvM hdegM
    -- Case `w = 0`: pure `CC`-multigraph!
    by_cases hw0 : w = 0
    · subst hw0
      have hdeg0 : degSum ({q, q'} : Finset Point) M = 0 := by omega
      rw [degSum_pair_eq hqq'] at hdeg0
      have hnq : ∀ s ∈ M, q ∉ s := fun s hs hqs ↦ by
        have hpos : 0 < vertexDegree M q := by
          rw [vertexDegree_eq_card_filter]
          exact Multiset.card_pos_iff_exists_mem.mpr ⟨s, Multiset.mem_filter.mpr ⟨hs, hqs⟩⟩
        omega
      have hnq' : ∀ s ∈ M, q' ∉ s := fun s hs hq's ↦ by
        have hpos : 0 < vertexDegree M q' := by
          rw [vertexDegree_eq_card_filter]
          exact Multiset.card_pos_iff_exists_mem.mpr ⟨s, Multiset.mem_filter.mpr ⟨hs, hq's⟩⟩
        omega
      have hvC : IsValidMultigraph C M := by
        rw [isValidMultigraph_iff]
        refine ⟨hgen.subset (Finset.coe_subset.mpr (by
          rw [hP]; exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _))),
          fun s hs ↦ ⟨hvM.not_isDiag hs, fun x hx ↦ ?_⟩⟩
        have hxP : x ∈ insert q (insert q' C) := hP ▸ hvM.mem_endpoints hs hx
        rcases Finset.mem_insert.mp hxP with rfl | hxP'
        · exact absurd hx (hnq s hs)
        · rcases Finset.mem_insert.mp hxP' with rfl | hxC
          · exact absurd hx (hnq' s hs)
          · exact hxC
      simpa only [fTTI, ↓reduceIte] using hd.untangleR hconv hvC hMcard
    -- Case `w = 1`: at most 1 `CT`-segment and 0 `TT`-segments!
    by_cases hw1 : w = 1
    · subst hw1
      by_cases hdeg0 : degSum ({q, q'} : Finset Point) M = 0
      · exact (ih 0 (by omega) M hMcard hvM (by omega)).mono_budget (fTTI_mono d n (by omega))
      · have hnoTT : s(q, q') ∉ M := fun hmem ↦ by
          have h1 := Multiset.cons_erase hmem
          have h2 := degSum_pair_cons_TT hqq' (M.erase s(q, q'))
          rw [h1] at h2; omega
        have hex_CT : ∃ qa ∈ ({q, q'} : Finset Point), ∃ p ∈ C, s(qa, p) ∈ M := by
          have hpos : 0 < vertexDegree M q + vertexDegree M q' := by
            rw [← degSum_pair_eq hqq']; omega
          have hex1 : ∃ qa, (qa = q ∨ qa = q') ∧ 0 < vertexDegree M qa := by
            by_cases h1 : 0 < vertexDegree M q
            · exact ⟨q, Or.inl rfl, h1⟩
            · exact ⟨q', Or.inr rfl, by omega⟩
          obtain ⟨qa, hqa_or, hqa_pos⟩ := hex1
          rw [vertexDegree_eq_card_filter] at hqa_pos
          obtain ⟨s, hs⟩ := Multiset.card_pos_iff_exists_mem.mp hqa_pos
          have hsM := (Multiset.mem_filter.mp hs).1
          have hqas := (Multiset.mem_filter.mp hs).2
          induction s using Sym2.ind with | _ a b =>
          have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp (hvM.not_isDiag hsM)
          simp only [Sym2.mem_iff] at hqas
          have hother : ∀ x : Point, s(qa, x) ∈ M → qa ≠ x → x ∈ C := by
            intro x hxM hne
            have hxP : x ∈ insert q (insert q' C) := hP ▸ hvM.mem_endpoints hxM (by simp)
            rcases Finset.mem_insert.mp hxP with rfl | hxP'
            · rcases hqa_or with rfl | rfl
              · exact absurd rfl hne
              · rw [Sym2.eq_swap] at hxM; exact absurd hxM hnoTT
            · rcases Finset.mem_insert.mp hxP' with rfl | hxC
              · rcases hqa_or with rfl | rfl
                · exact absurd hxM hnoTT
                · exact absurd rfl hne
              · exact hxC
          rcases hqas with h1 | h2
          · subst h1
            exact ⟨qa, by rcases hqa_or with rfl | rfl <;> simp, b, hother b hsM hab, hsM⟩
          · subst h2
            rw [Sym2.eq_swap] at hsM
            exact ⟨qa, by rcases hqa_or with rfl | rfl <;> simp, a, hother a hsM hab.symm, hsM⟩
        obtain ⟨qa, hqa_in, p, hpC, hqap_M⟩ := hex_CT
        have hqa_or : qa = q ∨ qa = q' := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hqa_in; exact hqa_in
        set M_CC := M.erase s(qa, p)
        have hM_eq : M = s(qa, p) ::ₘ M_CC := (Multiset.cons_erase hqap_M).symm
        have hdeg_CC : degSum ({q, q'} : Finset Point) M_CC = 0 := by
          have := degSum_pair_cons_CT hq_out hq'_out hqq' hqa_or hpC M_CC
          rw [← hM_eq] at this; omega
        have hCC_card : M_CC.card ≤ n := by
          have := congrArg Multiset.card hM_eq; rw [Multiset.card_cons] at this; omega
        have hvCC : IsValidMultigraph C M_CC := by
          rw [degSum_pair_eq hqq'] at hdeg_CC
          rw [isValidMultigraph_iff]
          refine ⟨hgen.subset (Finset.coe_subset.mpr (by
            rw [hP]; exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _))),
            fun s hs ↦ ⟨hvM.not_isDiag (Multiset.mem_of_mem_erase hs), fun x hx ↦ ?_⟩⟩
          have hxP : x ∈ insert q (insert q' C) :=
            hP ▸ hvM.mem_endpoints (Multiset.mem_of_mem_erase hs) hx
          rcases Finset.mem_insert.mp hxP with hxq | hxP'
          · exfalso
            have : 0 < vertexDegree M_CC q := by
              rw [vertexDegree_eq_card_filter]
              exact Multiset.card_pos_iff_exists_mem.mpr
                ⟨s, Multiset.mem_filter.mpr ⟨hs, hxq ▸ hx⟩⟩
            omega
          · rcases Finset.mem_insert.mp hxP' with hxq' | hxC
            · exfalso
              have : 0 < vertexDegree M_CC q' := by
                rw [vertexDegree_eq_card_filter]
                exact Multiset.card_pos_iff_exists_mem.mpr
                  ⟨s, Multiset.mem_filter.mpr ⟨hs, hxq' ▸ hx⟩⟩
              omega
            · exact hxC
        have hstep1 := ((hd.untangleR hconv hvCC hCC_card).and_valid hvCC).and_card_and_degSum
          ({q, q'} : Finset Point)
        have hstep1' := hstep1.add_right (U := {s(qa, p)})
        have hrew1 : M_CC + {s(qa, p)} = M := by
          rw [hM_eq, add_comm, Multiset.singleton_add]
        rw [hrew1] at hstep1'
        have hqa_out : qa ∉ convexHull ℝ (C : Set Point) := by
          rcases hqa_or with rfl | rfl <;> assumption
        have hqa_ne_p : qa ≠ p := fun h ↦ by
          subst h; exact hqa_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr hpC))
        have hgen_qa :
            EuclideanSpace.InAffineGeneralPosition ((insert qa C : Finset Point) : Set Point) :=
          hgen.subset (Finset.coe_subset.mpr (by
            rw [hP]; intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxC
            · rcases hqa_or with rfl | rfl <;> simp
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxC)))
        refine (hstep1'.trans (k₂ := n) (fun W hW ↦ ?_)).mono_budget ?_
        · rcases hW with ⟨W₀, rfl, ⟨⟨hcfW₀, hvW₀⟩, hcardW₀, _⟩⟩
          rw [add_comm, Multiset.singleton_add]
          exact (lem_farthestFirst hconv hgen_qa hpC hqa_ne_p hvW₀ hcfW₀).mono_budget
            (by omega)
        · simp only [fTTI, one_ne_zero, ↓reduceIte]; omega
    -- Now `w ≥ 2`!
    have hw2 : 2 ≤ w := by omega
    -- Subcase A: `M` contains a `CTO'`-segment (uncrossable in `P`)!
    by_cases hCTO : ∃ s ∈ M, ∃ qa ∈ ({q, q'} : Finset Point), ∃ x ∈ C, s = s(qa, x) ∧
        Disjoint (openSegment ℝ qa x) (convexHull ℝ (C : Set Point))
    · obtain ⟨s, hsM, qa, hqa_in, x, hxC, rfl, hdisj⟩ := hCTO
      have hqa_or : qa = q ∨ qa = q' := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hqa_in; exact hqa_in
      have hunc : IsUncrossable P s(qa, x) := by
        rcases hqa_or with rfl | rfl
        · exact isUncrossable_CTO_of_TTI hP hTTI hdisj
        · have hP' : P = insert qa (insert q C) := by rw [hP, Finset.insert_comm]
          have hTTI' : (openSegment ℝ qa q ∩ convexHull ℝ (C : Set Point)).Nonempty := by
            rw [openSegment_symm]; exact hTTI
          exact isUncrossable_CTO_of_TTI hP' hTTI' hdisj
      set M' := M.erase s(qa, x)
      have hM_eq : M = s(qa, x) ::ₘ M' := (Multiset.cons_erase hsM).symm
      have hM'_card : M'.card ≤ n := by
        have := congrArg Multiset.card hM_eq; rw [Multiset.card_cons] at this; omega
      have hvM' : IsValidMultigraph P M' := by
        rw [isValidMultigraph_iff]
        exact ⟨hgen, fun r hr ↦ ⟨hvM.not_isDiag (Multiset.mem_of_mem_erase hr),
          fun z hz ↦ hvM.mem_endpoints (Multiset.mem_of_mem_erase hr) hz⟩⟩
      have hdegM' : degSum ({q, q'} : Finset Point) M' ≤ w - 1 := by
        have := degSum_pair_cons_CT hq_out hq'_out hqq' hqa_or hxC M'
        rw [← hM_eq] at this; omega
      rw [hM_eq]
      exact (untangleR_cons_of_uncrossable hvM' hunc
        (ih (w - 1) (by omega) M' hM'_card hvM' hdegM')).mono_budget (fTTI_mono d n (by omega))
    -- Subcase B: `M` contains `s(q, q')`!
    by_cases hTT_mem : s(q, q') ∈ M
    · set M' := M.erase s(q, q')
      have hM_eq : M = s(q, q') ::ₘ M' := (Multiset.cons_erase hTT_mem).symm
      have hM'_card : M'.card ≤ n := by
        have := congrArg Multiset.card hM_eq; rw [Multiset.card_cons] at this; omega
      have hvM' : IsValidMultigraph P M' := by
        rw [isValidMultigraph_iff]
        exact ⟨hgen, fun r hr ↦ ⟨hvM.not_isDiag (Multiset.mem_of_mem_erase hr),
          fun z hz ↦ hvM.mem_endpoints (Multiset.mem_of_mem_erase hr) hz⟩⟩
      have hdegM' : degSum ({q, q'} : Finset Point) M' ≤ w - 2 := by
        have := degSum_pair_cons_TT hqq' M'
        rw [← hM_eq] at this; omega
      have hstep1 :=
        ((ih (w - 2) (by omega) M' hM'_card hvM' hdegM').and_valid hvM').and_card_and_degSum
          ({q, q'} : Finset Point)
      have hstep1' := hstep1.add_right (U := {s(q, q')})
      have hrew : M' + {s(q, q')} = M := by rw [hM_eq, add_comm, Multiset.singleton_add]
      rw [hrew] at hstep1'
      refine (hstep1'.trans (k₂ := n) (fun W hW ↦ ?_)).mono_budget ?_
      · rcases hW with ⟨W₀, rfl, ⟨⟨hcfW₀, hvW₀⟩, hcardW₀, _⟩⟩
        rw [add_comm, Multiset.singleton_add]
        have hvW : IsValidMultigraph P (s(q, q') ::ₘ W₀) := by
          rw [isValidMultigraph_iff]
          refine ⟨hgen, fun r hr ↦ ?_⟩
          rcases Multiset.mem_cons.mp hr with rfl | hr'
          · exact ⟨hvM.not_isDiag hTT_mem, fun z hz ↦ hvM.mem_endpoints hTT_mem hz⟩
          · exact ⟨hvW₀.not_isDiag hr', fun z hz ↦ hvW₀.mem_endpoints hr' hz⟩
        exact untangleR_TT_cons_of_TTI hconv hq_out hq'_out hqq' hTTI hP n W₀ (by omega) hvW hcfW₀
      · have hle1 : fTTI d n (w - 2) ≤ fTTI d n (w - 1) := fTTI_mono d n (by omega)
        have hle2 := fTTI_two_prev_le hn2 hdn hw2
        omega
    -- Subcase C: `M` has NO `CTO'`-segment and NO `s(q, q')`!
    -- If `degSum {q, q'} M = 0`, already handled by `ih 0`!
    by_cases hdeg0 : degSum ({q, q'} : Finset Point) M = 0
    · exact (ih 0 (by omega) M hMcard hvM (by omega)).mono_budget (fTTI_mono d n (by omega))
    -- Otherwise pick a `CT`-segment `s(q_a, p₁) ∈ M`!
    have hex_CT : ∃ qa, (qa = q ∨ qa = q') ∧ ∃ p ∈ C, s(qa, p) ∈ M := by
      have hpos : 0 < vertexDegree M q + vertexDegree M q' := by
        rw [← degSum_pair_eq hqq']; omega
      have hex1 : ∃ qa, (qa = q ∨ qa = q') ∧ 0 < vertexDegree M qa := by
        by_cases h1 : 0 < vertexDegree M q
        · exact ⟨q, Or.inl rfl, h1⟩
        · exact ⟨q', Or.inr rfl, by omega⟩
      obtain ⟨qa, hqa_or, hqa_pos⟩ := hex1
      rw [vertexDegree_eq_card_filter] at hqa_pos
      obtain ⟨s, hs⟩ := Multiset.card_pos_iff_exists_mem.mp hqa_pos
      have hsM := (Multiset.mem_filter.mp hs).1
      have hqas := (Multiset.mem_filter.mp hs).2
      induction s using Sym2.ind with | _ a b =>
      have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp (hvM.not_isDiag hsM)
      simp only [Sym2.mem_iff] at hqas
      have hother : ∀ x : Point, s(qa, x) ∈ M → qa ≠ x → x ∈ C := by
        intro x hxM hne
        have hxP : x ∈ insert q (insert q' C) := hP ▸ hvM.mem_endpoints hxM (by simp)
        rcases Finset.mem_insert.mp hxP with rfl | hxP'
        · rcases hqa_or with rfl | rfl
          · exact absurd rfl hne
          · rw [Sym2.eq_swap] at hxM; exact absurd hxM hTT_mem
        · rcases Finset.mem_insert.mp hxP' with rfl | hxC
          · rcases hqa_or with rfl | rfl
            · exact absurd hxM hTT_mem
            · exact absurd rfl hne
          · exact hxC
      rcases hqas with h1 | h2
      · subst h1; exact ⟨qa, hqa_or, b, hother b hsM hab, hsM⟩
      · subst h2; rw [Sym2.eq_swap] at hsM; exact ⟨qa, hqa_or, a, hother a hsM hab.symm, hsM⟩
    obtain ⟨q_a, hqa_or, p₁, hp₁C, hs₀_M⟩ := hex_CT
    set q_b : Point := if q_a = q then q' else q
    have hqa_qb_ne : q_a ≠ q_b := by
      rcases hqa_or with rfl | rfl
      · dsimp only [q_b]; simp [hqq']
      · dsimp only [q_b]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hqq'.symm)]; exact hqq'.symm
    have hqa_out : q_a ∉ convexHull ℝ (C : Set Point) := by
      rcases hqa_or with rfl | rfl <;> assumption
    have hqb_out : q_b ∉ convexHull ℝ (C : Set Point) := by
      rcases hqa_or with rfl | rfl
      · dsimp only [q_b]; simp [hq'_out]
      · dsimp only [q_b]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hqq'.symm)]; exact hq_out
    have hP_ab : P = insert q_a (insert q_b C) := by
      rcases hqa_or with rfl | rfl
      · dsimp only [q_b]; simpa using hP
      · dsimp only [q_b]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hqq'.symm), hP, Finset.insert_comm]
    have hTTI_ab : (openSegment ℝ q_a q_b ∩ convexHull ℝ (C : Set Point)).Nonempty := by
      rcases hqa_or with rfl | rfl
      · dsimp only [q_b]; simpa using hTTI
      · dsimp only [q_b]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hqq'.symm), openSegment_symm]; exact hTTI
    have hpair_ab : ({q_a, q_b} : Finset Point) = {q, q'} := by
      rcases hqa_or with rfl | rfl
      · dsimp only [q_b]; simp
      · dsimp only [q_b]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hqq'.symm), Finset.pair_comm]
    have hqb_or : q_b = q ∨ q_b = q' := by
      rcases hqa_or with rfl | rfl
      · dsimp only [q_b]; simp
      · dsimp only [q_b]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hqq'.symm)]; exact Or.inl rfl
    set M_rest := M.erase s(q_a, p₁)
    have hM_eq : M = s(q_a, p₁) ::ₘ M_rest := (Multiset.cons_erase hs₀_M).symm
    have hMrest_card : M_rest.card ≤ n := by
      have := congrArg Multiset.card hM_eq; rw [Multiset.card_cons] at this; omega
    have hvRest : IsValidMultigraph P M_rest := by
      rw [isValidMultigraph_iff]
      exact ⟨hgen, fun r hr ↦ ⟨hvM.not_isDiag (Multiset.mem_of_mem_erase hr),
        fun z hz ↦ hvM.mem_endpoints (Multiset.mem_of_mem_erase hr) hz⟩⟩
    have hdegRest : degSum ({q, q'} : Finset Point) M_rest ≤ w - 1 := by
      have := degSum_pair_cons_CT hq_out hq'_out hqq' hqa_or hp₁C M_rest
      rw [← hM_eq] at this; omega
    -- Phase 1: Untangle `M_rest` in `fTTI d n (w - 1)` flips!
    have hPh1 := ((ih (w - 1) (by omega) M_rest hMrest_card hvRest hdegRest).and_valid
      hvRest).and_card_and_degSum ({q, q'} : Finset Point)
    have hPh1' := hPh1.add_right (U := {s(q_a, p₁)})
    have hrew_M : M_rest + {s(q_a, p₁)} = M := by rw [hM_eq, add_comm, Multiset.singleton_add]
    rw [hrew_M] at hPh1'
    -- Total remaining budget after Phase 1: `n + 1 + fTTI d n (w - 1) + n`?
    -- Wait: in Outcome 2 we need `fTTI d n a + fTTI d n b` (`a + b ≤ w`), NOT `fTTI d n (w - 1)`!
    -- So budget directly against `fTTI d n w - fTTI d n (w - 1)`!
    set remBudget := fTTI d n w - fTTI d n (w - 1)
    have hbudget_sum : fTTI d n (w - 1) + remBudget = fTTI d n w :=
      Nat.add_sub_of_le (fTTI_mono d n (by omega))
    rw [← hbudget_sum]
    refine hPh1'.trans (fun W₁ hW₁ ↦ ?_)
    rcases hW₁ with ⟨S₁, rfl, ⟨⟨hcfS₁, hvS₁⟩, hcardS₁, hdegS₁⟩⟩
    rw [add_comm, Multiset.singleton_add]
    have hS₁_card_lt : S₁.card + 1 ≤ n := by
      have := congrArg Multiset.card hM_eq; rw [Multiset.card_cons] at this; omega
    have hdegS₁_le : degSum ({q, q'} : Finset Point) S₁ ≤ w - 1 := by omega
    have hv_cons₁ : IsValidMultigraph P (s(q_a, p₁) ::ₘ S₁) := by
      rw [isValidMultigraph_iff]
      refine ⟨hgen, fun r hr ↦ ?_⟩
      rcases Multiset.mem_cons.mp hr with rfl | hr'
      · exact ⟨hvM.not_isDiag hs₀_M, fun z hz ↦ hvM.mem_endpoints hs₀_M hz⟩
      · exact ⟨hvS₁.not_isDiag hr', fun z hz ↦ hvS₁.mem_endpoints hr' hz⟩
    -- If `S₁` contains `s(q, q')`: strip it, untangle the rest (`degSum ≤ w - 2`), then insert!
    by_cases hTT_S₁ : s(q, q') ∈ S₁
    · set S₁' := S₁.erase s(q, q')
      have hS₁_eq : S₁ = s(q, q') ::ₘ S₁' := (Multiset.cons_erase hTT_S₁).symm
      have hrew_tt : s(q_a, p₁) ::ₘ S₁ = s(q, q') ::ₘ (s(q_a, p₁) ::ₘ S₁') := by
        rw [hS₁_eq, Multiset.cons_swap]
      have hv_sub : IsValidMultigraph P (s(q_a, p₁) ::ₘ S₁') := by
        rw [isValidMultigraph_iff]
        refine ⟨hgen, fun r hr ↦ ?_⟩
        rcases Multiset.mem_cons.mp hr with rfl | hr'
        · exact ⟨hvM.not_isDiag hs₀_M, fun z hz ↦ hvM.mem_endpoints hs₀_M hz⟩
        · exact ⟨hvS₁.not_isDiag (Multiset.mem_of_mem_erase hr'),
            fun z hz ↦ hvS₁.mem_endpoints (Multiset.mem_of_mem_erase hr') hz⟩
      have hsub_card : (s(q_a, p₁) ::ₘ S₁').card ≤ n := by
        have := congrArg Multiset.card hS₁_eq; rw [Multiset.card_cons] at this ⊢; omega
      have hdeg_sub : degSum ({q, q'} : Finset Point) (s(q_a, p₁) ::ₘ S₁') ≤ w - 2 := by
        have h1 := degSum_pair_cons_TT hqq' S₁'
        have h2 := degSum_pair_cons_CT hq_out hq'_out hqq' hqa_or hp₁C S₁'
        rw [← hS₁_eq] at h1; omega
      have hstep_sub := ((ih (w - 2) (by omega) (s(q_a, p₁) ::ₘ S₁') hsub_card hv_sub
        hdeg_sub).and_valid hv_sub).and_card_and_degSum ({q, q'} : Finset Point)
      have hstep_sub' := hstep_sub.add_right (U := {s(q, q')})
      have hrew2 : (s(q_a, p₁) ::ₘ S₁') + {s(q, q')} = s(q_a, p₁) ::ₘ S₁ := by
        rw [hrew_tt, add_comm, Multiset.singleton_add]
      rw [hrew2] at hstep_sub'
      refine (hstep_sub'.trans (k₂ := n) (fun W₂ hW₂ ↦ ?_)).mono_budget ?_
      · rcases hW₂ with ⟨W₀, rfl, ⟨⟨hcfW₀, hvW₀⟩, hcardW₀, _⟩⟩
        rw [add_comm, Multiset.singleton_add]
        have hvW : IsValidMultigraph P (s(q, q') ::ₘ W₀) := by
          rw [isValidMultigraph_iff]
          refine ⟨hgen, fun r hr ↦ ?_⟩
          rcases Multiset.mem_cons.mp hr with rfl | hr'
          · exact ⟨hvS₁.not_isDiag hTT_S₁, fun z hz ↦ hvS₁.mem_endpoints hTT_S₁ hz⟩
          · exact ⟨hvW₀.not_isDiag hr', fun z hz ↦ hvW₀.mem_endpoints hr' hz⟩
        exact untangleR_TT_cons_of_TTI hconv hq_out hq'_out hqq' hTTI hP n W₀ (by omega) hvW hcfW₀
      · have hle1 : fTTI d n (w - 2) ≤ fTTI d n (w - 1) := fTTI_mono d n (by omega)
        have hle2 := fTTI_two_prev_le hn2 hdn hw2
        omega
    -- If `S₁` contains a `CTO'`-segment: strip it (uncrossable!), call `ih (w - 1)`!
    by_cases hCTO_S₁ : ∃ s ∈ S₁, ∃ qc ∈ ({q, q'} : Finset Point), ∃ x ∈ C, s = s(qc, x) ∧
        Disjoint (openSegment ℝ qc x) (convexHull ℝ (C : Set Point))
    · obtain ⟨s, hsS₁, qc, hqc_in, x, hxC, rfl, hdisj⟩ := hCTO_S₁
      have hqc_or : qc = q ∨ qc = q' := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hqc_in; exact hqc_in
      have hunc : IsUncrossable P s(qc, x) := by
        rcases hqc_or with rfl | rfl
        · exact isUncrossable_CTO_of_TTI hP hTTI hdisj
        · have hP' : P = insert qc (insert q C) := by rw [hP, Finset.insert_comm]
          have hTTI' : (openSegment ℝ qc q ∩ convexHull ℝ (C : Set Point)).Nonempty := by
            rw [openSegment_symm]; exact hTTI
          exact isUncrossable_CTO_of_TTI hP' hTTI' hdisj
      set S₁' := S₁.erase s(qc, x)
      have hS₁_eq : S₁ = s(qc, x) ::ₘ S₁' := (Multiset.cons_erase hsS₁).symm
      have hrew_cto : s(q_a, p₁) ::ₘ S₁ = s(qc, x) ::ₘ (s(q_a, p₁) ::ₘ S₁') := by
        rw [hS₁_eq, Multiset.cons_swap]
      have hv_sub : IsValidMultigraph P (s(q_a, p₁) ::ₘ S₁') := by
        rw [isValidMultigraph_iff]
        refine ⟨hgen, fun r hr ↦ ?_⟩
        rcases Multiset.mem_cons.mp hr with rfl | hr'
        · exact ⟨hvM.not_isDiag hs₀_M, fun z hz ↦ hvM.mem_endpoints hs₀_M hz⟩
        · exact ⟨hvS₁.not_isDiag (Multiset.mem_of_mem_erase hr'),
            fun z hz ↦ hvS₁.mem_endpoints (Multiset.mem_of_mem_erase hr') hz⟩
      have hsub_card : (s(q_a, p₁) ::ₘ S₁').card ≤ n := by
        have := congrArg Multiset.card hS₁_eq; rw [Multiset.card_cons] at this ⊢; omega
      have hdeg_sub : degSum ({q, q'} : Finset Point) (s(q_a, p₁) ::ₘ S₁') ≤ w - 1 := by
        have h1 := degSum_pair_cons_CT hq_out hq'_out hqq' hqc_or hxC S₁'
        have h2 := degSum_pair_cons_CT hq_out hq'_out hqq' hqa_or hp₁C S₁'
        rw [← hS₁_eq] at h1; omega
      rw [hrew_cto]
      refine (untangleR_cons_of_uncrossable hv_sub hunc
        (ih (w - 1) (by omega) (s(q_a, p₁) ::ₘ S₁') hsub_card hv_sub hdeg_sub)).mono_budget ?_
      have hle2 := fTTI_two_prev_le hn2 hdn hw2
      omega
    -- Now `S₁` has NO `s(q, q')` and NO `CTO'`-segments!
    push Not at hCTO_S₁
    -- Split `S₁ = S_CC + S_T` and run Phase 2 (`stepA_cc_loop_outside`) in `≤ n` flips!
    let S_CC := S₁.filter (fun s ↦ q_a ∉ s ∧ q_b ∉ s)
    let S_T := S₁.filter (fun s ↦ ¬ (q_a ∉ s ∧ q_b ∉ s))
    have hS₁_sp : S₁ = S_CC + S_T := (Multiset.filter_add_not _ S₁).symm
    have hSCC_card : S_CC.card ≤ n := by
      have : S_CC.card ≤ S₁.card := Multiset.card_le_card (Multiset.filter_le _ S₁); omega
    have hvCC : IsValidMultigraph C S_CC := by
      rw [isValidMultigraph_iff]
      refine ⟨hgen.subset (Finset.coe_subset.mpr (by
        rw [hP]; exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _))),
        fun s hs ↦ ?_⟩
      have hsS₁ := (Multiset.mem_filter.mp hs).1
      have ⟨hnqa, hnqb⟩ := (Multiset.mem_filter.mp hs).2
      refine ⟨hvS₁.not_isDiag hsS₁, fun x hx ↦ ?_⟩
      have hxP : x ∈ insert q_a (insert q_b C) := hP_ab ▸ hvS₁.mem_endpoints hsS₁ hx
      rcases Finset.mem_insert.mp hxP with rfl | hxP'
      · exact absurd hx hnqa
      · rcases Finset.mem_insert.mp hxP' with rfl | hxC
        · exact absurd hx hnqb
        · exact hxC
    have hvT : IsValidMultigraph P S_T := by
      rw [isValidMultigraph_iff]
      exact ⟨hgen, fun s hs ↦ ⟨hvS₁.not_isDiag (Multiset.mem_filter.mp hs).1,
        fun x hx ↦ hvS₁.mem_endpoints (Multiset.mem_filter.mp hs).1 hx⟩⟩
    have hT_inc : ∀ s ∈ S_T, q_a ∈ s ∨ q_b ∈ s := fun s hs ↦ by
      have hnot := (Multiset.mem_filter.mp hs).2
      tauto
    have hStepA := stepA_cc_loop_outside hconv hqa_out hqb_out hqa_qb_ne hP_ab hgen n S_CC S_T
      p₁ hSCC_card hp₁C hvCC hvT hT_inc (hS₁_sp ▸ hcfS₁)
    rw [← hS₁_sp] at hStepA
    have hrem_ge_n : n ≤ remBudget := by
      have hle2 := fTTI_two_prev_le hn2 hdn hw2; omega
    set remBudget2 := remBudget - n
    have hrem_split : n + remBudget2 = remBudget := Nat.add_sub_of_le hrem_ge_n
    rw [← hrem_split]
    refine hStepA.trans (fun W₂ hW₂ ↦ ?_)
    rcases hW₂ with ⟨p', S_CC', rfl, hp'C, hvCC', hcardCC', hcfS₂, hterm⟩
    set S₂ := S_CC' + S_T
    -- If `s(q_a, p')` crosses nothing in `S₂`: DONE!
    rcases hterm with hdone | ⟨r, hrC, hqbr_T, hcr_r⟩
    · refine (ReachableR.done ?_).mono_budget (Nat.zero_le _)
      rw [crossingFree_iff]; intro a ha b hb
      rcases Multiset.mem_cons.mp ha with rfl | ha' <;>
        rcases Multiset.mem_cons.mp hb with rfl | hb'
      · exact not_segCross_self _
      · exact hdone b hb'
      · exact fun hc ↦ hdone a ha' hc.symm
      · exact crossingFree_iff.mp hcfS₂ a ha' b hb'
    -- Otherwise `s(q_a, p')` crosses `s(q_b, r) ∈ S_T`!
    have hvS₂ : IsValidMultigraph P S₂ := by
      rw [isValidMultigraph_iff]
      refine ⟨hgen, fun s hs ↦ ?_⟩
      rcases Multiset.mem_add.mp hs with hsC | hsT
      · exact ⟨hvCC'.not_isDiag hsC, fun x hx ↦ by
          rw [hP]; exact Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (hvCC'.mem_endpoints hsC hx))⟩
      · exact ⟨hvT.not_isDiag hsT, fun x hx ↦ hvT.mem_endpoints hsT hx⟩
    have hS₂_card : S₂.card = S₁.card := by
      dsimp only [S₂]; rw [Multiset.card_add, hcardCC', ← Multiset.card_add, ← hS₁_sp]
    have hdeg_CC_zero : ∀ M_c : Multiset (Sym2 Point), IsValidMultigraph C M_c →
        degSum ({q, q'} : Finset Point) M_c = 0 := by
      intro M_c hvMc
      rw [degSum_pair_eq hqq']
      have h1 : vertexDegree M_c q = 0 := by
        rw [vertexDegree_eq_card_filter, Multiset.card_eq_zero, Multiset.filter_eq_nil]
        intro s hs hqs
        exact hq_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hvMc.mem_endpoints hs hqs)))
      have h2 : vertexDegree M_c q' = 0 := by
        rw [vertexDegree_eq_card_filter, Multiset.card_eq_zero, Multiset.filter_eq_nil]
        intro s hs hq's
        exact hq'_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hvMc.mem_endpoints hs hq's)))
      omega
    have hdegS₂ : degSum ({q, q'} : Finset Point) S₂ = degSum ({q, q'} : Finset Point) S₁ := by
      dsimp only [S₂]
      rw [degSum_add, hdeg_CC_zero S_CC' hvCC', zero_add, hS₁_sp, degSum_add,
        hdeg_CC_zero S_CC hvCC, zero_add]
    have hnoTT_S₂ : s(q_a, q_b) ∉ S₂ := by
      intro hmem
      have hmem_T : s(q_a, q_b) ∈ S_T := by
        rcases Multiset.mem_add.mp hmem with hC | hT
        · exact False.elim (hqa_out (subset_convexHull ℝ _
            (Finset.mem_coe.mpr (hvCC'.mem_endpoints hC (by simp)))))
        · exact hT
      have hmem_S₁ : s(q_a, q_b) ∈ S₁ := (Multiset.mem_filter.mp hmem_T).1
      rcases hqa_or with rfl | rfl
      · dsimp only [q_b] at hmem_S₁; simp only [↓reduceIte] at hmem_S₁; exact hTT_S₁ hmem_S₁
      · dsimp only [q_b] at hmem_S₁
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hqq'.symm), Sym2.eq_swap] at hmem_S₁
        exact hTT_S₁ hmem_S₁
    have hnoCTO_S₂ : ∀ s ∈ S₂, ∀ qc ∈ ({q_a, q_b} : Finset Point), ∀ x ∈ C, s = s(qc, x) →
        (openSegment ℝ qc x ∩ convexHull ℝ (C : Set Point)).Nonempty := by
      intro s hs qc hqc x hxC hseq
      have hsT : s ∈ S_T := by
        rcases Multiset.mem_add.mp hs with hC | hT
        · exfalso
          have hqc_out : qc ∉ convexHull ℝ (C : Set Point) := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hqc
            rcases hqc with rfl | rfl <;> assumption
          exact hqc_out (subset_convexHull ℝ _
            (Finset.mem_coe.mpr (hvCC'.mem_endpoints (hseq ▸ hC) (by simp))))
        · exact hT
      have hsS₁ : s ∈ S₁ := (Multiset.mem_filter.mp hsT).1
      rw [hpair_ab] at hqc
      exact Set.not_disjoint_iff_nonempty_inter.mp (hCTO_S₁ s hsS₁ qc hqc x hxC hseq)
    exact tti_phase3_step hconv hq_out hq'_out hqq' hTTI hP hgen hn2 hdn hw2 hqa_or hqb_or
      rfl hqa_qb_ne hqa_out hqb_out hP_ab hTTI_ab hp'C hrC hvS₂ hcfS₂ (by omega) (by omega)
      hnoTT_S₂ hnoCTO_S₂ (Multiset.mem_add.mpr (Or.inr hqbr_T)) hcr_r ih

/-- **Theorem 3.4 (`TTI` case)**: Given `C` in convex position, two distinct points
`q, q' ∉ convexHull ℝ C` such that `openSegment ℝ q q'` meets `convexHull ℝ C`, and any valid
multigraph `S` on `P = insert q (insert q' C)` with `S.card ≤ n`, there is a removal-choice
untangling sequence of length at most `14 * 2 ^ (tSegCount {q, q'} S) * d n` for any convex
removal-choice bound `d`. -/
theorem thm_2OutsideR_TTI {C : Finset Point} (hconv : EuclideanGeometry.IsInConvexPosition C)
    {q q' : Point} (hq_out : q ∉ convexHull ℝ (C : Set Point))
    (hq'_out : q' ∉ convexHull ℝ (C : Set Point)) (hqq' : q ≠ q')
    (hTTI : (openSegment ℝ q q' ∩ convexHull ℝ (C : Set Point)).Nonempty)
    {P : Finset Point} (hP : P = insert q (insert q' C))
    {d : ℕ → ℕ} (hd : IsConvexUntangleBoundR d)
    {S : Multiset (Sym2 Point)} (hv : IsValidMultigraph P S)
    {n : ℕ} (hcard : S.card ≤ n) :
    UntangleR S (14 * 2 ^ (tSegCount ({q, q'} : Finset Point) S) * d n) := by
  classical
  -- Base case `S.card ≤ 1`: already crossing-free in `0` flips!
  by_cases hS1 : S.card ≤ 1
  · refine (ReachableR.done ?_).mono_budget (Nat.zero_le _)
    rw [crossingFree_iff]; intro a ha b hb
    have hab : a = b := by
      have h1 := Multiset.cons_erase ha
      have hcard0 : (S.erase a).card = 0 := by
        have := congrArg Multiset.card h1; rw [Multiset.card_cons] at this; omega
      have hnil : S.erase a = 0 := Multiset.card_eq_zero.mp hcard0
      rw [← h1, hnil] at hb
      exact (Multiset.mem_singleton.mp hb).symm
    rw [hab]; exact not_segCross_self _
  have hn2 : 2 ≤ n := by omega
  have hdn : n / 2 ≤ d n := half_le_of_isConvexUntangleBoundR hd n
  have hgen : EuclideanSpace.InAffineGeneralPosition (P : Set Point) := hv.generalPosition
  -- Core strong induction on `w` bounding `degSum {q, q'} S`.
  -- Top-level: strip all `m` copies of `s(q, q')` first so `degSum {q, q'} S_noTT = t - m`!
  let S_TT := S.filter (fun s ↦ s = s(q, q'))
  let S_noTT := S.filter (fun s ↦ s ≠ s(q, q'))
  have hS_sp : S = S_TT + S_noTT := (Multiset.filter_add_not _ S).symm
  have hnoTT_card : S_noTT.card ≤ n :=
    (Multiset.card_le_card (Multiset.filter_le _ S)).trans hcard
  have hv_noTT : IsValidMultigraph P S_noTT := by
    rw [isValidMultigraph_iff]
    exact ⟨hgen, fun s hs ↦ ⟨hv.not_isDiag (Multiset.mem_filter.mp hs).1,
      fun x hx ↦ hv.mem_endpoints (Multiset.mem_filter.mp hs).1 hx⟩⟩
  have hdeg_eq_tSeg : degSum ({q, q'} : Finset Point) S_noTT =
      tSegCount ({q, q'} : Finset Point) S_noTT := by
    rw [degSum_pair_eq hqq', vertexDegree_eq_card_filter, vertexDegree_eq_card_filter,
      tSegCount_eq_card_filter]
    have hdisj : Disjoint (S_noTT.filter (fun s ↦ q ∈ s)) (S_noTT.filter (fun s ↦ q' ∈ s)) := by
      rw [Multiset.disjoint_left]
      intro s hs1 hs2
      have hs_ne : s ≠ s(q, q') := (Multiset.mem_filter.mp (Multiset.mem_filter.mp hs1).1).2
      have hqs := (Multiset.mem_filter.mp hs1).2
      have hq's := (Multiset.mem_filter.mp hs2).2
      induction s using Sym2.ind with | _ a b =>
      simp only [Sym2.mem_iff] at hqs hq's
      rcases hqs with rfl | rfl <;> rcases hq's with rfl | rfl
      · exact hqq' rfl
      · exact hs_ne rfl
      · exact hs_ne Sym2.eq_swap
      · exact hqq' rfl
    have hsum : ∀ (A : Multiset (Sym2 Point)),
        Disjoint (A.filter (fun s ↦ q ∈ s)) (A.filter (fun s ↦ q' ∈ s)) →
        (A.filter (fun s ↦ q ∈ s)) + (A.filter (fun s ↦ q' ∈ s)) =
          A.filter (fun s ↦ ∃ p ∈ ({q, q'} : Finset Point), p ∈ s) := by
      intro A hAd
      ext s
      rw [Multiset.count_add, Multiset.count_filter, Multiset.count_filter, Multiset.count_filter]
      by_cases hmem : s ∈ A
      · by_cases h1 : q ∈ s <;> by_cases h2 : q' ∈ s
        · exact False.elim (Multiset.disjoint_left.mp hAd
            (Multiset.mem_filter.mpr ⟨hmem, h1⟩) (Multiset.mem_filter.mpr ⟨hmem, h2⟩))
        · have hex : ∃ p ∈ ({q, q'} : Finset Point), p ∈ s := ⟨q, by simp, h1⟩
          simp only [h1, h2, hex, ↓reduceIte, add_zero]
        · have hex : ∃ p ∈ ({q, q'} : Finset Point), p ∈ s := ⟨q', by simp, h2⟩
          simp only [h1, h2, hex, ↓reduceIte, zero_add]
        · have hnex : ¬ ∃ p ∈ ({q, q'} : Finset Point), p ∈ s := by
            rintro ⟨p, hp, hps⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl <;> contradiction
          simp only [h1, h2, hnex, ↓reduceIte, add_zero]
      · have h0 : Multiset.count s A = 0 := Multiset.count_eq_zero.mpr hmem
        simp only [h0, ite_self, add_zero]
    rw [← Multiset.card_add, hsum S_noTT hdisj]
  -- Wait: rewrite `hdeg_eq_tSeg` cleanly without the `by_cases hmem` dead branch!
  have hTT_tSeg : tSegCount ({q, q'} : Finset Point) S_TT = S_TT.card := by
    rw [tSegCount_eq_card_filter]
    have hfilt : S_TT.filter (fun s ↦ ∃ p ∈ ({q, q'} : Finset Point), p ∈ s) = S_TT := by
      rw [Multiset.filter_eq_self]
      intro s hs
      have hseq : s = s(q, q') := (Multiset.mem_filter.mp hs).2
      exact ⟨q, by simp, by rw [hseq]; simp⟩
    rw [hfilt]
  have ht_split : tSegCount ({q, q'} : Finset Point) S =
      S_TT.card + tSegCount ({q, q'} : Finset Point) S_noTT := by
    rw [hS_sp, tSegCount_eq_card_filter, Multiset.filter_add, Multiset.card_add,
      ← tSegCount_eq_card_filter, ← tSegCount_eq_card_filter, hTT_tSeg]
  set t := tSegCount ({q, q'} : Finset Point) S
  set m := S_TT.card
  -- Helper: insert `L` copies of `s(q, q')` onto a crossing-free `W₀` in `L.card * n` flips!
  have hloop_TT : ∀ (L W₀ : Multiset (Sym2 Point)),
      (∀ s ∈ L, s = s(q, q')) →
      IsValidMultigraph P W₀ → CrossingFree W₀ → (L + W₀).card ≤ n →
      UntangleR (L + W₀) (L.card * n) := by
    intro L
    induction L using Multiset.induction_on with
    | empty =>
      intro W₀ _ _ hcfW₀ _
      rw [Multiset.zero_add, Multiset.card_zero, zero_mul]
      exact ReachableR.done hcfW₀
    | @cons s L' ihL =>
      intro W₀ hL hvW₀ hcfW₀ hcardLW
      have hs_eq : s = s(q, q') := hL s (Multiset.mem_cons_self _ _)
      subst hs_eq
      have hL' : ∀ r ∈ L', r = s(q, q') := fun r hr ↦ hL r (Multiset.mem_cons_of_mem hr)
      have hv_cons : IsValidMultigraph P (s(q, q') ::ₘ W₀) := by
        rw [isValidMultigraph_iff]
        refine ⟨hgen, fun r hr ↦ ?_⟩
        rcases Multiset.mem_cons.mp hr with rfl | hr'
        · refine ⟨Sym2.mk_isDiag_iff.not.mpr hqq', fun z hz ↦ ?_⟩
          simp only [Sym2.mem_iff] at hz
          rcases hz with rfl | rfl <;> (rw [hP]; simp)
        · exact ⟨hvW₀.not_isDiag hr', fun z hz ↦ hvW₀.mem_endpoints hr' hz⟩
      have hW₀_card : W₀.card ≤ n := by
        rw [Multiset.cons_add, Multiset.card_cons, Multiset.card_add] at hcardLW; omega
      have hstep := ((untangleR_TT_cons_of_TTI hconv hq_out hq'_out hqq' hTTI hP n W₀ hW₀_card
        hv_cons hcfW₀).and_valid hv_cons).and_card_and_degSum ({q, q'} : Finset Point)
      have hstep' := hstep.add_right (U := L')
      have hrew : (s(q, q') ::ₘ W₀) + L' = (s(q, q') ::ₘ L') + W₀ := by
        rw [Multiset.cons_add, Multiset.cons_add]; congr 1; exact add_comm _ _
      rw [hrew] at hstep'
      have hmul_eq : (s(q, q') ::ₘ L').card * n = n + L'.card * n := by
        rw [Multiset.card_cons]; ring
      rw [hmul_eq]
      refine hstep'.trans (fun W₁ hW₁ ↦ ?_)
      rcases hW₁ with ⟨W₂, rfl, ⟨⟨hcfW₂, hvW₂⟩, hcardW₂, _⟩⟩
      rw [add_comm]
      exact ihL W₂ hL' hvW₂ hcfW₂ (by
        rw [Multiset.card_add, hcardW₂, Multiset.card_cons]
        rw [Multiset.cons_add, Multiset.card_cons, Multiset.card_add] at hcardLW
        omega)
  by_cases hm0 : m = 0
  · have hSTT0 : S_TT = 0 := Multiset.card_eq_zero.mp hm0
    have hS_eq : S = S_noTT := by rw [hS_sp, hSTT0, zero_add]
    have hdeg_S : degSum ({q, q'} : Finset Point) S = t := by
      rw [hS_eq, hdeg_eq_tSeg]; dsimp only [t]; rw [hS_eq]
    exact (thm_2OutsideR_TTI_degSum hconv hq_out hq'_out hqq' hTTI hP hgen hd hn2 hdn t S
      hcard hv (by omega)).mono_budget (fTTI_le d n t)
  · have hm1 : 1 ≤ m := by omega
    have hmt : m ≤ t := by omega
    have hdeg_noTT : degSum ({q, q'} : Finset Point) S_noTT ≤ t - m := by omega
    have hstep1 := ((thm_2OutsideR_TTI_degSum hconv hq_out hq'_out hqq' hTTI hP hgen hd hn2 hdn
      (t - m) S_noTT hnoTT_card hv_noTT hdeg_noTT).and_valid
      hv_noTT).and_card_and_degSum ({q, q'} : Finset Point)
    have hstep1' := hstep1.add_right (U := S_TT)
    have hrew : S_noTT + S_TT = S := by rw [add_comm, ← hS_sp]
    rw [hrew] at hstep1'
    refine (hstep1'.trans (fun W₁ hW₁ ↦ ?_)).mono_budget
      ((fTTI_top_TT_le hn2 hdn hm1 hmt).trans (fTTI_le d n t))
    rcases hW₁ with ⟨W₀, rfl, ⟨⟨hcfW₀, hvW₀⟩, hcardW₀, _⟩⟩
    rw [add_comm]
    refine hloop_TT S_TT W₀ (fun s hs ↦ (Multiset.mem_filter.mp hs).2) hvW₀ hcfW₀ ?_
    rw [Multiset.card_add, hcardW₀, ← Multiset.card_add, ← hS_sp]
    exact hcard

end Papers.arxiv_2307_00853
