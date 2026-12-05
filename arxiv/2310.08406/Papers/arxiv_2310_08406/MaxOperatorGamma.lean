module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Numair Sani, Atalanti A. Mastakouri,
   "Tightening Bounds on Probabilities of Causation By Merging Datasets", arXiv:2310.08406 (v1),
   https://arxiv.org/abs/2310.08406. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08406.GammaOperators

/-!
# Exact Minimax Attainment for $\Gamma$

This module proves the constructive minimax attainment theorem for $\Gamma(z)$ over the
compatible conditional set `IsCompatibleCond N qx py pT10 pT11 pE` for all $N : \mathbb{N}$
and $q_x \in (0, 1)$, handling $q_x > 1 - q_x$, $q_x = 1 - q_x$, and $q_x < 1 - q_x$ via
Boolean flip symmetry in `arXiv:2310.08406v1`.

## Main declarations

- `exists_isCompatibleCond_gammaOfCond_eq`

## Source correspondence

- `Appendix/appendix_main.tex`: Theorem 1 and Theorem 2 upper-bound minimax attainment
  (L752--1051, L1161--1403) and Theorem 3/6 generalization to arbitrary $q_x \in (0, 1)$.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2310_08406

public section

section GammaMinimax

private lemma exists_gamma_eq_of_gt {N : ℕ} {qx : ℝ} {py : Fin (N + 1) → ℝ}
    {pT10 pT11 : ℝ} {pE : Fin (N + 1) → ℝ} {z₀ : Bool → Fin (N + 1) → ℝ}
    (hq_gt : 1 - qx < qx) (hq1 : qx < 1)
    (hpy : ∀ i, 0 < py i) (hsum_py : ∑ i : Fin (N + 1), py i = 1)
    (hz₀ : IsCompatibleCond N qx py pT10 pT11 pE z₀) :
    ∃ z : Bool → Fin (N + 1) → ℝ, IsCompatibleCond N qx py pT10 pT11 pE z ∧
      gammaOfCond N py z =
        max (∑ i : Fin (N + 1), phiTerm qx (py i) (pE i))
          (pT11 + pT10 - 1 + ∑ i : Fin (N + 1), thetaTerm qx (py i) (pE i)) := by
  have hq0 : 0 < qx := by linarith
  have h1qx : 0 < 1 - qx := sub_pos.mpr hq1
  have hd : 0 < qx - (1 - qx) := sub_pos.mpr hq_gt
  have hcompat := compatibility_identity hz₀
  have hv₀ := freeParamValid_of_isCompatibleCond hq0 hq1 (hpy 0) hz₀
  rw [freeParamValid_iff, freeParamSumBounds_iff] at hv₀
  rw [isCompatibleCond_iff] at hz₀
  have hz01 := hz₀.1
  have hpE_01 : ∀ i, 0 ≤ pE i ∧ pE i ≤ 1 := fun i ↦ by
    have hE := hz₀.2.2.2 i
    exact ⟨by nlinarith [(hz01 true i).1, (hz01 false i).1],
      by nlinarith [(hz01 true i).2, (hz01 false i).2]⟩
  let l : Fin N → ℝ := fun n ↦ max 0 ((pE n.succ - (1 - qx)) / qx)
  let u : Fin N → ℝ := fun n ↦ min 1 (pE n.succ / qx)
  let ws : Fin N → ℝ := fun n ↦ min 1 (max 0 ((pE n.succ - (1 - qx)) / (qx - (1 - qx))))
  have hl_ws : ∀ n, l n ≤ ws n := fun n ↦ by
    dsimp [l, ws]
    refine le_min ?_ ?_
    · refine max_le zero_le_one ((div_le_one hq0).mpr ?_)
      linarith [(hpE_01 n.succ).2]
    · by_cases hp : 1 - qx < pE n.succ
      · exact max_le_max le_rfl (gamma_succ_indivLo_lt_thresh hq_gt hq1 hp).le
      · push Not at hp
        have h1 : (pE n.succ - (1 - qx)) / qx ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) hq0.le
        rw [max_eq_left h1]
        exact le_max_left 0 _
  have hws_u : ∀ n, ws n ≤ u n := fun n ↦ by
    dsimp [ws, u]
    refine le_min (min_le_left _ _) ?_
    by_cases hp : pE n.succ < qx
    · refine min_le_of_right_le (max_le (div_nonneg (hpE_01 n.succ).1 hq0.le) ?_)
      exact (gamma_succ_pEi_div_lt_thresh hq_gt hq0 hq1 hp).le
    · push Not at hp
      have h1 : 1 ≤ pE n.succ / qx := (one_le_div hq0).mpr hp
      exact (min_le_left _ _).trans h1
  let w₀ : Fin N → ℝ := fun n ↦ z₀ true n.succ
  have hw₀_lu : ∀ n, l n ≤ w₀ n ∧ w₀ n ≤ u n := fun n ↦ by
    have hn := hv₀.2 n
    rw [freeParamIndivBounds_iff] at hn
    exact hn
  let W_star : ℝ := ∑ n : Fin N, py n.succ * ws n
  let W_lo : ℝ := ∑ n : Fin N, py n.succ * l n
  let W_hi : ℝ := ∑ n : Fin N, py n.succ * u n
  let W_z0 : ℝ := ∑ n : Fin N, py n.succ * w₀ n
  have hW_lo_z0 : W_lo ≤ W_z0 :=
    Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (hw₀_lu n).1 (hpy n.succ).le
  have hW_z0_hi : W_z0 ≤ W_hi :=
    Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (hw₀_lu n).2 (hpy n.succ).le
  have hW_lo_star : W_lo ≤ W_star :=
    Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (hl_ws n) (hpy n.succ).le
  have hW_star_hi : W_star ≤ W_hi :=
    Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (hws_u n) (hpy n.succ).le
  let L : ℝ := max ((pT11 * qx - pE 0 * py 0) / qx) (pT11 - py 0)
  let U : ℝ := min (((1 - qx) * py 0 + pT11 * qx - pE 0 * py 0) / qx) pT11
  have hL_z0 : L ≤ W_z0 := hv₀.1.1
  have hz0_U : W_z0 ≤ U := hv₀.1.2
  have hL_U : L ≤ U := hL_z0.trans hz0_U
  have hWlo_U : W_lo ≤ U := hW_lo_z0.trans hz0_U
  have hL_Whi : L ≤ W_hi := hL_z0.trans hW_z0_hi
  let w0_star : ℝ := min 1 (max 0 ((pE 0 - (1 - qx)) / (qx - (1 - qx))))
  let W_cap : ℝ := pT11 - py 0 * w0_star
  set A : ℝ := ∑ i : Fin (N + 1), phiTerm qx (py i) (pE i)
  set B : ℝ := pT11 + pT10 - 1 + ∑ i : Fin (N + 1), thetaTerm qx (py i) (pE i)
  have hM_eq : max (1 - qx) qx = qx := max_eq_right hq_gt.le
  have hm_eq : min (1 - qx) qx = 1 - qx := min_eq_left hq_gt.le
  have hclamp_id (x : ℝ) :
      (qx - (1 - qx)) * min 1 (max 0 (x / (qx - (1 - qx)))) =
        max 0 x - max 0 (x - (qx - (1 - qx))) := by
    by_cases h0 : x ≤ 0
    · have h1 : x / (qx - (1 - qx)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h0 hd.le
      rw [max_eq_left h1, min_eq_right zero_le_one, mul_zero, max_eq_left h0,
        max_eq_left (by linarith), sub_zero]
    · push Not at h0
      by_cases h1 : x ≤ qx - (1 - qx)
      · have hpos : 0 < x / (qx - (1 - qx)) := div_pos h0 hd
        have hle : x / (qx - (1 - qx)) ≤ 1 := (div_le_one hd).mpr h1
        rw [max_eq_right hpos.le, min_eq_right hle, mul_div_cancel₀ _ (ne_of_gt hd),
          max_eq_right h0.le, max_eq_left (sub_nonpos.mpr h1), sub_zero]
      · push Not at h1
        have hge : 1 ≤ x / (qx - (1 - qx)) := (one_le_div hd).mpr h1.le
        rw [max_eq_right (zero_le_one.trans hge), min_eq_left hge, mul_one,
          max_eq_right h0.le, max_eq_right (sub_nonneg.mpr h1.le)]
        ring
  have hBA_diff : (1 - qx) * (B - A) = (qx - (1 - qx)) * (W_star - W_cap) := by
    have hphi_eq (i : Fin (N + 1)) :
        (1 - qx) * phiTerm qx (py i) (pE i) = py i * max 0 (pE i - qx) := by
      rw [phiTerm_eq_max, hM_eq, hm_eq]
      field_simp [ne_of_gt h1qx]
    have htheta_eq (i : Fin (N + 1)) :
        (1 - qx) * thetaTerm qx (py i) (pE i) = py i * max 0 ((1 - qx) - pE i) := by
      rw [thetaTerm_eq_max, hm_eq]
      field_simp [ne_of_gt h1qx]
    have hmax_split (x : ℝ) : x + max 0 (-x) = max 0 x := by
      rcases le_total 0 x with h | h
      · rw [max_eq_left (by linarith), max_eq_right h, add_zero]
      · rw [max_eq_right (by linarith), max_eq_left h]; ring
    have hsum_theta : (1 - qx) * B =
        (∑ i : Fin (N + 1), py i * max 0 (pE i - (1 - qx))) - pT11 * (qx - (1 - qx)) := by
      rw [show B = (pT11 + pT10 - 1) + ∑ i, thetaTerm qx (py i) (pE i) from rfl,
        mul_add, Finset.mul_sum]
      simp_rw [htheta_eq]
      have hid : (1 - qx) * (pT11 + pT10 - 1) =
          (∑ i : Fin (N + 1), py i * (pE i - (1 - qx))) - pT11 * (qx - (1 - qx)) := by
        have hs : ∑ i : Fin (N + 1), py i * (pE i - (1 - qx)) =
            (∑ i : Fin (N + 1), py i * pE i) - (1 - qx) * ∑ i : Fin (N + 1), py i := by
          calc ∑ i : Fin (N + 1), py i * (pE i - (1 - qx))
              = ∑ i : Fin (N + 1), py i * pE i - ∑ i : Fin (N + 1), py i * (1 - qx) := by
                  simp_rw [mul_sub, Finset.sum_sub_distrib]
            _ = (∑ i : Fin (N + 1), py i * pE i) - (1 - qx) * ∑ i : Fin (N + 1), py i := by
                  rw [← Finset.sum_mul, mul_comm _ (1 - qx)]
        rw [hs, ← hcompat, hsum_py]
        ring
      rw [hid, sub_add_eq_add_sub, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi := hmax_split (pE i - (1 - qx))
      rw [neg_sub] at hi
      rw [← mul_add, hi]
    have hsum_phi : (1 - qx) * A = ∑ i : Fin (N + 1), py i * max 0 (pE i - qx) := by
      rw [show A = ∑ i, phiTerm qx (py i) (pE i) from rfl, Finset.mul_sum]
      simp_rw [hphi_eq]
    have hclamp_i (i : Fin (N + 1)) :
        (qx - (1 - qx)) * min 1 (max 0 ((pE i - (1 - qx)) / (qx - (1 - qx)))) =
          max 0 (pE i - (1 - qx)) - max 0 (pE i - qx) := by
      simpa [sub_sub_sub_cancel_right] using hclamp_id (pE i - (1 - qx))
    rw [mul_sub, hsum_theta, hsum_phi, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hW_eq : (qx - (1 - qx)) * W_star =
        ∑ n : Fin N, py n.succ * (max 0 (pE n.succ - (1 - qx)) - max 0 (pE n.succ - qx)) := by
      rw [show W_star = ∑ n : Fin N, py n.succ * ws n from rfl, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      calc (qx - (1 - qx)) * (py n.succ * ws n)
          = py n.succ * ((qx - (1 - qx)) * ws n) := by ring
        _ = py n.succ * (max 0 (pE n.succ - (1 - qx)) - max 0 (pE n.succ - qx)) := by
              rw [hclamp_i n.succ]
    have hw0_eq : (qx - (1 - qx)) * (py 0 * w0_star) =
        py 0 * (max 0 (pE 0 - (1 - qx)) - max 0 (pE 0 - qx)) := by
      calc (qx - (1 - qx)) * (py 0 * w0_star)
          = py 0 * ((qx - (1 - qx)) * w0_star) := by ring
        _ = py 0 * (max 0 (pE 0 - (1 - qx)) - max 0 (pE 0 - qx)) := by rw [hclamp_i 0]
    rw [show (qx - (1 - qx)) * (W_star - W_cap) =
        (qx - (1 - qx)) * W_star - (qx - (1 - qx)) * pT11 +
          (qx - (1 - qx)) * (py 0 * w0_star) by dsimp [W_cap]; ring]
    rw [hW_eq, hw0_eq]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    ring
  have hWcap_le_U : W_cap ≤ U := by
    refine le_min ?_ ?_
    · by_cases hp : pE 0 ≤ 1 - qx
      · have hw : w0_star = 0 := by
          dsimp [w0_star]
          rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp) hd.le),
            min_eq_right zero_le_one]
        have hcap : W_cap = pT11 := by dsimp [W_cap]; rw [hw, mul_zero, sub_zero]
        rw [hcap, le_div_iff₀ hq0]
        have hm := mul_le_mul_of_nonneg_right hp (hpy 0).le
        linarith only [hm]
      · push Not at hp
        by_cases hq : pE 0 < qx
        · have hw : w0_star = (pE 0 - (1 - qx)) / (qx - (1 - qx)) := by
            dsimp [w0_star]
            rw [max_eq_right (div_nonneg (sub_pos.mpr hp).le hd.le),
              min_eq_right ((div_le_one hd).mpr (by linarith only [hq]))]
          have hcap : W_cap = py 0 * ((1 - qx) - pE 0) / (qx - (1 - qx)) + pT11 := by
            dsimp [W_cap]; rw [hw]; ring
          rw [hcap]
          exact (gamma_y0_thresh_lt_sumHi hq_gt hq0 hq1 (hpy 0) hp).le
        · push Not at hq
          have hw : w0_star = 1 := by
            dsimp [w0_star]
            have hge : 1 ≤ (pE 0 - (1 - qx)) / (qx - (1 - qx)) :=
              (one_le_div hd).mpr (by linarith only [hq])
            rw [max_eq_right (zero_le_one.trans hge), min_eq_left hge]
          have hcap : W_cap = pT11 - py 0 := by dsimp [W_cap]; rw [hw, mul_one]
          rw [hcap, le_div_iff₀ hq0]
          have hm := mul_le_mul_of_nonneg_right (hpE_01 0).2 (hpy 0).le
          linarith only [hm]
    · have hw0 : 0 ≤ w0_star := by dsimp [w0_star]; exact le_min zero_le_one (le_max_left 0 _)
      dsimp [W_cap]
      have hm := mul_nonneg (hpy 0).le hw0
      linarith only [hm]
  have hL_le_Wcap : L ≤ W_cap := by
    by_cases hp : pE 0 ≤ 1 - qx
    · have hw : w0_star = 0 := by
        dsimp [w0_star]
        rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp) hd.le),
          min_eq_right zero_le_one]
      have hcap : W_cap = pT11 := by dsimp [W_cap]; rw [hw, mul_zero, sub_zero]
      rw [hcap]
      exact hL_U.trans (min_le_right _ _)
    · push Not at hp
      by_cases hq : pE 0 < qx
      · have hw : w0_star = (pE 0 - (1 - qx)) / (qx - (1 - qx)) := by
          dsimp [w0_star]
          rw [max_eq_right (div_nonneg (sub_pos.mpr hp).le hd.le),
            min_eq_right ((div_le_one hd).mpr (by linarith only [hq]))]
        have hcap : W_cap = py 0 * ((1 - qx) - pE 0) / (qx - (1 - qx)) + pT11 := by
          dsimp [W_cap]; rw [hw]; ring
        rw [hcap]
        refine max_le (gamma_y0_sumLo_lt_thresh hq_gt hq0 hq1 (hpy 0) hq).le ?_
        have h1 : -1 ≤ ((1 - qx) - pE 0) / (qx - (1 - qx)) := by
          rw [le_div_iff₀ hd]; linarith only [hq]
        have hm := mul_le_mul_of_nonneg_left h1 (hpy 0).le
        linarith only [hm, show py 0 * ((1 - qx) - pE 0) / (qx - (1 - qx)) =
          py 0 * (((1 - qx) - pE 0) / (qx - (1 - qx))) from by ring]
      · push Not at hq
        have hw : w0_star = 1 := by
          dsimp [w0_star]
          have hge : 1 ≤ (pE 0 - (1 - qx)) / (qx - (1 - qx)) :=
            (one_le_div hd).mpr (by linarith only [hq])
          rw [max_eq_right (zero_le_one.trans hge), min_eq_left hge]
        have hcap : W_cap = pT11 - py 0 := by dsimp [W_cap]; rw [hw, mul_one]
        rw [hcap]
        refine max_le ((div_le_iff₀ hq0).mpr ?_) le_rfl
        have hm := mul_le_mul_of_nonneg_right hq (hpy 0).le
        linarith only [hm]
  have hgn_phi {w : Fin N → ℝ} (hw : ∀ n, ws n ≤ w n ∧ w n ≤ u n) (n : Fin N) :
      py n.succ * max 0 (condOfFreeParam N qx py pT11 pE w true n.succ -
          (1 - condOfFreeParam N qx py pT11 pE w false n.succ)) =
        phiTerm qx (py n.succ) (pE n.succ) := by
    have hr := isRrefSolution_condOfFreeParam N qx py pT11 pE w
    rw [gamma_succ_eq_freeParam (ne_of_gt h1qx) hr n, condOfFreeParam_true_succ]
    rw [phiTerm_eq_max, hM_eq, hm_eq]
    by_cases hR : qx ≤ pE n.succ
    · have hws1 : ws n = 1 := by
        dsimp [ws]
        have hge : 1 ≤ (pE n.succ - (1 - qx)) / (qx - (1 - qx)) :=
          (one_le_div hd).mpr (by linarith only [hR])
        rw [max_eq_right (zero_le_one.trans hge), min_eq_left hge]
      have hu1 : u n = 1 := by
        dsimp [u]; exact min_eq_left ((one_le_div hq0).mpr hR)
      have hwn1 : w n = 1 := le_antisymm ((hw n).2.trans hu1.le) (hws1.symm.le.trans (hw n).1)
      have harg : 1 * (1 - qx / (1 - qx)) + (pE n.succ - (1 - qx)) / (1 - qx) =
          (pE n.succ - qx) / (1 - qx) := by
        field_simp [ne_of_gt h1qx]; ring
      rw [hwn1, harg, max_eq_right (div_nonneg (sub_nonneg.mpr hR) h1qx.le),
        max_eq_right (sub_nonneg.mpr hR), mul_div_assoc]
    · push Not at hR
      have harg_le : w n * (1 - qx / (1 - qx)) + (pE n.succ - (1 - qx)) / (1 - qx) ≤ 0 := by
        have hslope : 1 - qx / (1 - qx) ≤ 0 := by
          rw [sub_nonpos, le_div_iff₀ h1qx]; linarith only [hq_gt]
        by_cases hp : 1 - qx < pE n.succ
        · have hws_eq : ws n = (pE n.succ - (1 - qx)) / (qx - (1 - qx)) := by
            dsimp [ws]
            rw [max_eq_right (div_nonneg (sub_pos.mpr hp).le hd.le),
              min_eq_right ((div_le_one hd).mpr (by linarith only [hR]))]
          have hmul : w n * (1 - qx / (1 - qx)) ≤ ws n * (1 - qx / (1 - qx)) :=
            mul_le_mul_of_nonpos_right (hw n).1 hslope
          have hzero : ws n * (1 - qx / (1 - qx)) + (pE n.succ - (1 - qx)) / (1 - qx) = 0 := by
            rw [hws_eq]; field_simp [ne_of_gt h1qx, ne_of_gt hd]; ring
          linarith only [hmul, hzero]
        · push Not at hp
          have hws0 : ws n = 0 := by
            dsimp [ws]
            rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith only [hp]) hd.le),
              min_eq_right zero_le_one]
          have hwn0 : 0 ≤ w n := hws0.symm.le.trans (hw n).1
          have hconst : (pE n.succ - (1 - qx)) / (1 - qx) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith only [hp]) h1qx.le
          have hm : w n * (1 - qx / (1 - qx)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hwn0 hslope
          linarith only [hm, hconst]
      rw [max_eq_left harg_le, max_eq_left (sub_nonpos.mpr hR.le), mul_zero, zero_div]
  have hgn_theta {w : Fin N → ℝ} (hw : ∀ n, l n ≤ w n ∧ w n ≤ ws n) (n : Fin N) :
      py n.succ * max 0 (condOfFreeParam N qx py pT11 pE w true n.succ -
          (1 - condOfFreeParam N qx py pT11 pE w false n.succ)) =
        py n.succ * (condOfFreeParam N qx py pT11 pE w true n.succ -
          (1 - condOfFreeParam N qx py pT11 pE w false n.succ)) +
        thetaTerm qx (py n.succ) (pE n.succ) := by
    have hr := isRrefSolution_condOfFreeParam N qx py pT11 pE w
    rw [gamma_succ_eq_freeParam (ne_of_gt h1qx) hr n, condOfFreeParam_true_succ, thetaTerm_eq_max,
      hm_eq]
    by_cases hL : pE n.succ ≤ 1 - qx
    · have hl0 : l n = 0 := by
        dsimp [l]
        exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith only [hL]) hq0.le)
      have hws0 : ws n = 0 := by
        dsimp [ws]
        rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith only [hL]) hd.le),
          min_eq_right zero_le_one]
      have hwn0 : w n = 0 := le_antisymm ((hw n).2.trans hws0.le) (hl0.symm.le.trans (hw n).1)
      have hneg : (pE n.succ - (1 - qx)) / (1 - qx) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith only [hL]) h1qx.le
      rw [hwn0, zero_mul, zero_add, max_eq_left hneg, mul_zero,
        max_eq_right (sub_nonneg.mpr hL)]
      field_simp [ne_of_gt h1qx]
      ring
    · push Not at hL
      have harg_ge : 0 ≤ w n * (1 - qx / (1 - qx)) + (pE n.succ - (1 - qx)) / (1 - qx) := by
        have hwn_le : w n ≤ (pE n.succ - (1 - qx)) / (qx - (1 - qx)) := by
          by_cases hR : qx ≤ pE n.succ
          · exact (hw n).2.trans
              ((min_le_left _ _).trans ((one_le_div hd).mpr (by linarith only [hR])))
          · push Not at hR
            have hws_eq : ws n = (pE n.succ - (1 - qx)) / (qx - (1 - qx)) := by
              dsimp [ws]
              rw [max_eq_right (div_nonneg (sub_pos.mpr hL).le hd.le),
                min_eq_right ((div_le_one hd).mpr (by linarith only [hR]))]
            exact (hw n).2.trans hws_eq.le
        have hpos := (gamma_succ_nonneg_iff hq_gt hq1 hr n).mpr
          (by rw [condOfFreeParam_true_succ]; exact hwn_le)
        rw [gamma_succ_eq_freeParam (ne_of_gt h1qx) hr n, condOfFreeParam_true_succ] at hpos
        exact hpos
      rw [max_eq_right harg_ge, max_eq_left (sub_nonpos.mpr hL.le), mul_zero, zero_div, add_zero]
  by_cases hbranch : W_star ≤ W_cap
  · set T : ℝ := max L W_star
    have hT_ge : W_star ≤ T := le_max_right _ _
    have hT_le : T ≤ W_hi := max_le hL_Whi hW_star_hi
    rcases convexInterpExists py ws u hws_u T hT_ge hT_le with ⟨w, hw_lu, hw_sum⟩
    have hw_valid : FreeParamValid N qx py pT11 pE w := by
      rw [freeParamValid_iff, freeParamSumBounds_iff]
      refine ⟨⟨by rw [hw_sum]; exact le_max_left _ _,
          by rw [hw_sum]; exact max_le hL_U (hbranch.trans hWcap_le_U)⟩, fun n ↦ ?_⟩
      rw [freeParamIndivBounds_iff]
      exact ⟨(hl_ws n).trans (hw_lu n).1, (hw_lu n).2⟩
    have hcomp := isCompatibleCond_condOfFreeParam hq0 hq1 (hpy 0) hcompat hw_valid
    have hr := isRrefSolution_condOfFreeParam N qx py pT11 pE w
    refine ⟨condOfFreeParam N qx py pT11 pE w, hcomp, ?_⟩
    have hBA_le : B ≤ A := by
      have hneg : (1 - qx) * (B - A) ≤ 0 := by
        rw [hBA_diff]; exact mul_nonpos_of_nonneg_of_nonpos hd.le (sub_nonpos.mpr hbranch)
      linarith only [nonpos_of_mul_nonpos_right hneg h1qx]
    rw [max_eq_left hBA_le, gammaOfCond_def, Fin.sum_univ_succ]
    have hsum_succ :
        ∑ n : Fin N, py n.succ * max 0 (condOfFreeParam N qx py pT11 pE w true n.succ -
            (1 - condOfFreeParam N qx py pT11 pE w false n.succ)) =
          ∑ n : Fin N, phiTerm qx (py n.succ) (pE n.succ) :=
      Finset.sum_congr rfl fun n _ ↦ hgn_phi hw_lu n
    have hg0 : py 0 * max 0 (condOfFreeParam N qx py pT11 pE w true 0 -
        (1 - condOfFreeParam N qx py pT11 pE w false 0)) = phiTerm qx (py 0) (pE 0) := by
      by_cases hR : qx ≤ pE 0
      · have hw0_1 : w0_star = 1 := by
          dsimp [w0_star]
          have hge : 1 ≤ (pE 0 - (1 - qx)) / (qx - (1 - qx)) :=
            (one_le_div hd).mpr (by linarith only [hR])
          rw [max_eq_right (zero_le_one.trans hge), min_eq_left hge]
        have hcap : W_cap = pT11 - py 0 := by dsimp [W_cap]; rw [hw0_1, mul_one]
        have hL_eq : L = pT11 - py 0 := by
          dsimp [L]
          refine max_eq_right ((div_le_iff₀ hq0).mpr ?_)
          have hm := mul_le_mul_of_nonneg_right hR (hpy 0).le
          linarith only [hm]
        have hT_eq : T = pT11 - py 0 := le_antisymm (max_le (hL_le_Wcap.trans hcap.le)
          (hbranch.trans hcap.le)) (hL_eq.symm.le.trans (le_max_left _ _))
        rw [gamma_y0_eq_freeParam (ne_of_gt h1qx) (ne_of_gt (hpy 0)) hr]
        simp only [condOfFreeParam_true_succ]
        rw [hw_sum, hT_eq, phiTerm_eq_max, hM_eq, hm_eq]
        have harg : (pE 0 - (1 - qx)) / (1 - qx) + ((pT11 - py 0 - pT11) / py 0) *
            (qx / (1 - qx) - 1) = (pE 0 - qx) / (1 - qx) := by
          field_simp [ne_of_gt h1qx, ne_of_gt (hpy 0)]; ring
        rw [harg, max_eq_right (div_nonneg (sub_nonneg.mpr hR) h1qx.le),
          max_eq_right (sub_nonneg.mpr hR), mul_div_assoc]
      · push Not at hR
        have harg_le : condOfFreeParam N qx py pT11 pE w true 0 -
            (1 - condOfFreeParam N qx py pT11 pE w false 0) ≤ 0 := by
          rw [gamma_y0_eq_freeParam (ne_of_gt h1qx) (ne_of_gt (hpy 0)) hr]
          simp only [condOfFreeParam_true_succ]
          rw [hw_sum]
          have hT_le_th : T ≤ py 0 * ((1 - qx) - pE 0) / (qx - (1 - qx)) + pT11 := by
            by_cases hp : pE 0 ≤ 1 - qx
            · have hw0_0 : w0_star = 0 := by
                dsimp [w0_star]
                rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith only [hp]) hd.le),
                  min_eq_right zero_le_one]
              have hcap : W_cap = pT11 := by dsimp [W_cap]; rw [hw0_0, mul_zero, sub_zero]
              exact (max_le (hL_le_Wcap.trans hcap.le) (hbranch.trans hcap.le)).trans
                (gamma_y0_pT11_le_thresh hq_gt (hpy 0).le hp)
            · push Not at hp
              have hw0_m : w0_star = (pE 0 - (1 - qx)) / (qx - (1 - qx)) := by
                dsimp [w0_star]
                rw [max_eq_right (div_nonneg (sub_pos.mpr hp).le hd.le),
                  min_eq_right ((div_le_one hd).mpr (by linarith only [hR]))]
              have hcap : W_cap = py 0 * ((1 - qx) - pE 0) / (qx - (1 - qx)) + pT11 := by
                dsimp [W_cap]; rw [hw0_m]; ring
              exact max_le (hL_le_Wcap.trans hcap.le) (hbranch.trans hcap.le)
          have hident : (1 - qx) * py 0 * ((pE 0 - (1 - qx)) / (1 - qx) +
              ((T - pT11) / py 0) * (qx / (1 - qx) - 1)) =
              (qx - (1 - qx)) * (T - (py 0 * ((1 - qx) - pE 0) / (qx - (1 - qx)) + pT11)) := by
            field_simp [ne_of_gt h1qx, ne_of_gt (hpy 0), ne_of_gt hd]; ring
          have hm : (1 - qx) * py 0 * ((pE 0 - (1 - qx)) / (1 - qx) +
              ((T - pT11) / py 0) * (qx / (1 - qx) - 1)) ≤ 0 := by
            rw [hident]; exact mul_nonpos_of_nonneg_of_nonpos hd.le (sub_nonpos.mpr hT_le_th)
          exact nonpos_of_mul_nonpos_right hm (mul_pos h1qx (hpy 0))
        rw [max_eq_left harg_le, mul_zero, phiTerm_eq_zero_of_le (by rw [hM_eq]; exact hR.le)]
    rw [hg0, hsum_succ]
    exact (Fin.sum_univ_succ (f := fun i ↦ phiTerm qx (py i) (pE i))).symm
  · push Not at hbranch
    set T : ℝ := max W_lo W_cap
    have hT_ge_lo : W_lo ≤ T := le_max_left _ _
    have hT_le_star : T ≤ W_star := max_le hW_lo_star hbranch.le
    rcases convexInterpExists py l ws hl_ws T hT_ge_lo hT_le_star with ⟨w, hw_lu, hw_sum⟩
    have hw_valid : FreeParamValid N qx py pT11 pE w := by
      rw [freeParamValid_iff, freeParamSumBounds_iff]
      refine ⟨⟨by rw [hw_sum]; exact (hL_le_Wcap.trans (le_max_right _ _)),
          by rw [hw_sum]; exact max_le hWlo_U hWcap_le_U⟩, fun n ↦ ?_⟩
      rw [freeParamIndivBounds_iff]
      exact ⟨(hw_lu n).1, (hw_lu n).2.trans (hws_u n)⟩
    have hcomp := isCompatibleCond_condOfFreeParam hq0 hq1 (hpy 0) hcompat hw_valid
    have hr := isRrefSolution_condOfFreeParam N qx py pT11 pE w
    refine ⟨condOfFreeParam N qx py pT11 pE w, hcomp, ?_⟩
    have hAB_lt : A ≤ B := by
      have hpos : 0 < (1 - qx) * (B - A) := by
        rw [hBA_diff]; exact mul_pos hd (sub_pos.mpr hbranch)
      linarith only [pos_of_mul_pos_right hpos h1qx.le]
    rw [max_eq_right hAB_lt, gammaOfCond_def, Fin.sum_univ_succ]
    have hsum_succ :
        ∑ n : Fin N, py n.succ * max 0 (condOfFreeParam N qx py pT11 pE w true n.succ -
            (1 - condOfFreeParam N qx py pT11 pE w false n.succ)) =
          ∑ n : Fin N, (py n.succ * (condOfFreeParam N qx py pT11 pE w true n.succ -
            (1 - condOfFreeParam N qx py pT11 pE w false n.succ)) +
            thetaTerm qx (py n.succ) (pE n.succ)) :=
      Finset.sum_congr rfl fun n _ ↦ hgn_theta hw_lu n
    have hg0 : py 0 * max 0 (condOfFreeParam N qx py pT11 pE w true 0 -
        (1 - condOfFreeParam N qx py pT11 pE w false 0)) =
        py 0 * (condOfFreeParam N qx py pT11 pE w true 0 -
          (1 - condOfFreeParam N qx py pT11 pE w false 0)) + thetaTerm qx (py 0) (pE 0) := by
      by_cases hp : pE 0 ≤ 1 - qx
      · have hw0_0 : w0_star = 0 := by
          dsimp [w0_star]
          rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith only [hp]) hd.le),
            min_eq_right zero_le_one]
        have hcap : W_cap = pT11 := by dsimp [W_cap]; rw [hw0_0, mul_zero, sub_zero]
        have hU_eq : U = pT11 := by
          dsimp [U]
          refine min_eq_right ((le_div_iff₀ hq0).mpr ?_)
          have hm := mul_le_mul_of_nonneg_right hp (hpy 0).le
          linarith only [hm]
        have hT_eq : T = pT11 := le_antisymm
          (max_le (hWlo_U.trans hU_eq.le) hcap.le) (hcap.symm.le.trans (le_max_right _ _))
        rw [gamma_y0_eq_freeParam (ne_of_gt h1qx) (ne_of_gt (hpy 0)) hr]
        simp only [condOfFreeParam_true_succ]
        rw [hw_sum, hT_eq, thetaTerm_eq_max, hm_eq]
        have harg : (pE 0 - (1 - qx)) / (1 - qx) + ((pT11 - pT11) / py 0) *
            (qx / (1 - qx) - 1) = (pE 0 - (1 - qx)) / (1 - qx) := by ring
        rw [harg, max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith only [hp]) h1qx.le),
          max_eq_right (sub_nonneg.mpr hp), mul_zero]
        field_simp [ne_of_gt h1qx]; ring
      · push Not at hp
        have harg_ge : 0 ≤ condOfFreeParam N qx py pT11 pE w true 0 -
            (1 - condOfFreeParam N qx py pT11 pE w false 0) := by
          refine (gamma_y0_nonneg_iff hq_gt hq1 (hpy 0) hr).mpr ?_
          simp only [condOfFreeParam_true_succ]
          rw [hw_sum]
          have hth_le_cap : py 0 * ((1 - qx) - pE 0) / (qx - (1 - qx)) + pT11 ≤ W_cap := by
            by_cases hq : pE 0 < qx
            · have hw0_m : w0_star = (pE 0 - (1 - qx)) / (qx - (1 - qx)) := by
                dsimp [w0_star]
                rw [max_eq_right (div_nonneg (sub_pos.mpr hp).le hd.le),
                  min_eq_right ((div_le_one hd).mpr (by linarith only [hq]))]
              exact le_of_eq (by dsimp [W_cap]; rw [hw0_m]; ring)
            · push Not at hq
              have hw0_1 : w0_star = 1 := by
                dsimp [w0_star]
                have hge : 1 ≤ (pE 0 - (1 - qx)) / (qx - (1 - qx)) :=
                  (one_le_div hd).mpr (by linarith only [hq])
                rw [max_eq_right (zero_le_one.trans hge), min_eq_left hge]
              have hcap : W_cap = pT11 - py 0 := by dsimp [W_cap]; rw [hw0_1, mul_one]
              rw [hcap]
              exact gamma_y0_lowerSum_ge_thresh hq_gt (hpy 0).le hq
          exact hth_le_cap.trans (le_max_right _ _)
        rw [max_eq_right harg_ge, thetaTerm_eq_zero_of_le (by rw [hm_eq]; exact hp.le), add_zero]
    rw [hg0, hsum_succ, Finset.sum_add_distrib]
    have hid :
        py 0 * (condOfFreeParam N qx py pT11 pE w true 0 -
            (1 - condOfFreeParam N qx py pT11 pE w false 0)) +
          ∑ n : Fin N, py n.succ * (condOfFreeParam N qx py pT11 pE w true n.succ -
            (1 - condOfFreeParam N qx py pT11 pE w false n.succ)) = pT11 + pT10 - 1 := by
      rw [← Fin.sum_univ_succ (f := fun i ↦
        py i * (condOfFreeParam N qx py pT11 pE w true i -
          (1 - condOfFreeParam N qx py pT11 pE w false i)))]
      rw [isCompatibleCond_iff] at hcomp
      have h1 : ∑ i : Fin (N + 1), py i * (1 - condOfFreeParam N qx py pT11 pE w false i) =
          1 - pT10 := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hsum_py, hcomp.2.1]
      have h2 : ∑ i : Fin (N + 1), py i * (condOfFreeParam N qx py pT11 pE w true i -
            (1 - condOfFreeParam N qx py pT11 pE w false i)) =
          ∑ i : Fin (N + 1), py i * condOfFreeParam N qx py pT11 pE w true i -
            ∑ i : Fin (N + 1), py i * (1 - condOfFreeParam N qx py pT11 pE w false i) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [h2, hcomp.2.2.1, h1]
      ring
    dsimp only [B]
    rw [Fin.sum_univ_succ (f := fun i ↦ thetaTerm qx (py i) (pE i))]
    linarith only [hid]

/-- Exact minimax attainment for $\Gamma(z)$ over all $N : \mathbb{N}$ and all $q_x \in (0, 1)$,
covering all three regimes $q_x > 1 - q_x$, $q_x = 1 - q_x$, and $q_x < 1 - q_x$. -/
theorem exists_isCompatibleCond_gammaOfCond_eq {N : ℕ} {qx : ℝ} {py : Fin (N + 1) → ℝ}
    {pT10 pT11 : ℝ} {pE : Fin (N + 1) → ℝ} {z₀ : Bool → Fin (N + 1) → ℝ}
    (hq0 : 0 < qx) (hq1 : qx < 1)
    (hpy : ∀ i, 0 < py i) (hsum_py : ∑ i : Fin (N + 1), py i = 1)
    (hz₀ : IsCompatibleCond N qx py pT10 pT11 pE z₀) :
    ∃ z : Bool → Fin (N + 1) → ℝ, IsCompatibleCond N qx py pT10 pT11 pE z ∧
      gammaOfCond N py z =
        max (∑ i : Fin (N + 1), phiTerm qx (py i) (pE i))
          (pT11 + pT10 - 1 + ∑ i : Fin (N + 1), thetaTerm qx (py i) (pE i)) := by
  rcases lt_trichotomy (1 - qx) qx with hgt | heq | hlt
  · exact exists_gamma_eq_of_gt hgt hq1 hpy hsum_py hz₀
  · have hq_half : qx = 1 / 2 := by linarith
    refine ⟨z₀, hz₀, ?_⟩
    have hM : max (1 - qx) qx = 1 / 2 := by rw [hq_half]; norm_num
    have hm : min (1 - qx) qx = 1 / 2 := by rw [hq_half]; norm_num
    have hge := max_phi_theta_le_gammaOfCond hq0 hq1 (fun i ↦ (hpy i).le) hsum_py hz₀
    refine le_antisymm ?_ hge
    have hgam : gammaOfCond N py z₀ = ∑ i : Fin (N + 1), phiTerm qx (py i) (pE i) := by
      rw [gammaOfCond_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [phiTerm_eq_max, hM, hm]
      have hE := (isCompatibleCond_iff N qx py pT10 pT11 pE z₀).mp hz₀ |>.2.2.2 i
      rw [hq_half] at hE
      have harg : z₀ true i - (1 - z₀ false i) = (pE i - 1 / 2) / (1 / 2) := by linarith
      rw [harg]
      by_cases hp : 1 / 2 ≤ pE i
      · rw [max_eq_right (div_nonneg (sub_nonneg.mpr hp) (by norm_num)),
          max_eq_right (sub_nonneg.mpr hp), mul_div_assoc]
      · push Not at hp
        rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)),
          max_eq_left (sub_nonpos.mpr hp.le), mul_zero, zero_div]
    rw [hgam]; exact le_max_left _ _
  · let z₀' : Bool → Fin (N + 1) → ℝ := fun b i ↦ z₀ (!b) i
    have hz₀' : IsCompatibleCond N (1 - qx) py pT11 pT10 pE z₀' := by
      rw [isCompatibleCond_iff] at hz₀ ⊢
      refine ⟨fun b i ↦ hz₀.1 (!b) i, hz₀.2.2.1, hz₀.2.1, fun i ↦ ?_⟩
      simpa [z₀', sub_sub_cancel, add_comm] using hz₀.2.2.2 i
    rcases exists_gamma_eq_of_gt (qx := 1 - qx) (by linarith : 1 - (1 - qx) < 1 - qx)
        (by linarith) hpy hsum_py hz₀' with ⟨z', hz', hgam'⟩
    let z : Bool → Fin (N + 1) → ℝ := fun b i ↦ z' (!b) i
    have hz : IsCompatibleCond N qx py pT10 pT11 pE z := by
      rw [isCompatibleCond_iff] at hz' ⊢
      refine ⟨fun b i ↦ hz'.1 (!b) i, hz'.2.2.1, hz'.2.1, fun i ↦ ?_⟩
      simpa [z, sub_sub_cancel, add_comm] using hz'.2.2.2 i
    have hgam_eq : gammaOfCond N py z = gammaOfCond N py z' := by
      rw [gammaOfCond_def, gammaOfCond_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [z]; simp only [Bool.not_true, Bool.not_false]; congr 2; ring
    have hphi_eq : (∑ i, phiTerm (1 - qx) (py i) (pE i)) = ∑ i, phiTerm qx (py i) (pE i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [phiTerm_eq_max, phiTerm_eq_max, sub_sub_cancel, max_comm qx (1 - qx),
        min_comm qx (1 - qx)]
    have htheta_eq :
        (∑ i, thetaTerm (1 - qx) (py i) (pE i)) = ∑ i, thetaTerm qx (py i) (pE i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [thetaTerm_eq_max, thetaTerm_eq_max, sub_sub_cancel, min_comm qx (1 - qx)]
    refine ⟨z, hz, ?_⟩
    rw [hgam_eq, hgam', hphi_eq, htheta_eq, add_comm pT10 pT11]

end GammaMinimax

end

end Papers.arxiv_2310_08406
