module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengzi Amy Guo, Donghao Ying, Javad Lavaei,
   Zuo-Jun Max Shen, "No-Regret Learning in Dynamic Competition with Reference Effects Under
   Logit Demand", arXiv:2305.17567 (v1), https://arxiv.org/abs/2305.17567v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_17567/README.md.
-/

public import Papers.arxiv_2305_17567.LyapunovH
public import Papers.arxiv_2305_17567.GlobalConvergenceStep

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Global Convergence of OPGA — Part 1 Quadrant-Escape Lemma

This module formalizes the quadrant-escape lemma (`appendix/appendix_C.tex:120-139`) used in
**Part 1** of **Theorem 4.1** of Guo, Ying, Lavaei, and
Shen (`arXiv:2305.17567v1`): if the OPGA price path never enters $N^1_{\epsilon_0}$ after $T_0$
and never settles into a constant quadrant sign configuration, it must jump from $N_1 \cup N_3$ to
$N_2 \cup N_4$.

## Main declarations

- `Papers.arxiv_2305_17567.DuopolyMarket.exists_jump_13_to_24`:
  Existence of a jumping period $T_1 \ge T_0$ with $\mathbf{p}^{T_1} \in N_1 \cup N_3$ and
  $\mathbf{p}^{T_1 + 1} \in N_2 \cup N_4$.

## Source correspondence

- Appendix C (`appendix/appendix_C.tex:120-139`): Quadrant-escape argument for Part 1.

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2305_17567

namespace DuopolyMarket

section Part1Jump

variable (m : DuopolyMarket)

private theorem summable_of_step_descent {eta : ℕ → ℝ} (heta_nonneg : ∀ t, 0 ≤ eta t)
    (T1 : ℕ) {c : ℝ} (f : ℕ → ℝ) (hc : 0 < c)
    (hf_nonneg : ∀ t ≥ T1, 0 ≤ f t) (hf_step : ∀ t ≥ T1, f (t + 1) ≤ f t - c * eta t) :
    Summable eta := by
  have hsum_le : ∀ k : ℕ, (∑ j ∈ Finset.range k, eta (j + T1)) ≤ f T1 / c := by
    intro k
    have htel : c * (∑ j ∈ Finset.range k, eta (j + T1)) ≤ f T1 - f (k + T1) := by
      induction k with
      | zero => simp
      | succ k ih =>
          rw [Finset.sum_range_succ, mul_add]
          have hstep := hf_step (k + T1) (Nat.le_add_left T1 k)
          have hadd : k + T1 + 1 = k + 1 + T1 := by omega
          rw [hadd] at hstep
          linarith
    rw [le_div_iff₀ hc, mul_comm]
    have hnn := hf_nonneg (k + T1) (Nat.le_add_left T1 k)
    linarith
  have hsum_shift : Summable (fun j ↦ eta (j + T1)) :=
    summable_of_sum_range_le (fun j ↦ heta_nonneg (j + T1)) hsum_le
  exact (summable_nat_add_iff T1).mp hsum_shift

private theorem not_eventually_inQuad24 (hsne : m.sne ∈ m.priceBox)
    {eps0 M0 M_core : ℝ} (heps0 : 0 < eps0)
    (hMcore_pos : 0 < M_core) (hMcore_M0 : M_core ≤ M0)
    (hM0 : ∀ p ∈ m.priceBox, eps0 ≤ m.weightedL1Dist p → M0 ≤ m.lyapG p)
    {eta : ℕ → ℝ} {p0 r0 : PriceVec} (hp0 : p0 ∈ m.priceBox)
    (heta_nonneg : ∀ t, 0 ≤ eta t) (heta_div : ¬ Summable eta) (T0 : ℕ)
    (heta_le_eps0 : ∀ t ≥ T0, eta t * m.mgBound ≤ eps0 / 4)
    (hr_le_Mcore : ∀ t ≥ T0,
      2 * m.lrConst * ‖m.opgaRef eta p0 r0 t - m.opgaPrice eta p0 r0 t‖ ≤ M_core / 2)
    (hnever : ∀ t ≥ T0, eps0 ≤ m.weightedL1Dist (m.opgaPrice eta p0 r0 t))
    (h_cross_axis_drop : ∀ (i : Firm) (t : ℕ), T0 ≤ t →
      Real.sign (m.sne i.other - m.opgaPrice eta p0 r0 (t + 1) i.other) =
        Real.sign (m.sne i.other - m.opgaPrice eta p0 r0 t i.other) →
      m.opgaPrice eta p0 r0 (t + 1) i = m.sne i →
      m.sne i ≠ m.opgaPrice eta p0 r0 t i →
      m.weightedL1Dist (m.opgaPrice eta p0 r0 (t + 1)) ≤
        m.weightedL1Dist (m.opgaPrice eta p0 r0 t) - (M_core / 2) * eta t) :
    ¬ ∃ T1 ≥ T0, ∀ t ≥ T1,
      m.InQuad₂ (m.opgaPrice eta p0 r0 t) ∨
        m.InQuad₄ (m.opgaPrice eta p0 r0 t) := by
  have hmg := m.mgBound_pos
  let p : ℕ → PriceVec := m.opgaPrice eta p0 r0
  let r : ℕ → PriceVec := m.opgaRef eta p0 r0
  have hp_box : ∀ t, p t ∈ m.priceBox := m.opgaPrice_mem_priceBox eta hp0
  have hr_le_M0 : ∀ t ≥ T0, 2 * m.lrConst * ‖r t - p t‖ ≤ M0 / 2 := fun t ht ↦
    (hr_le_Mcore t ht).trans (div_le_div_of_nonneg_right hMcore_M0 zero_le_two)
  rintro ⟨T1, hT1, h24⟩
  have h_no_2_to_4 : ∀ s ≥ T1,
      (m.InQuad₂ (p s) ↔ m.InQuad₂ (p (s + 1))) := by
    intro s hs
    rcases h24 s hs with ⟨_, hHs, hLs⟩ | ⟨_, hHs, hLs⟩ <;>
    rcases h24 (s + 1) (Nat.le_succ_of_le hs) with ⟨_, hHs1, hLs1⟩ | ⟨_, hHs1, hLs1⟩
    · exact iff_of_true ⟨hp_box s, hHs, hLs⟩ ⟨hp_box (s + 1), hHs1, hLs1⟩
    · exfalso
      have hL_cross :
          Real.sign (m.sne .L - p (s + 1) .L) ≠ Real.sign (m.sne .L - p s .L) := by
        rw [Real.sign_of_pos (sub_pos.mpr hLs1), Real.sign_of_neg (sub_neg.mpr hLs)]; norm_num
      have hL_bnd := m.coordWeightedDist_opgaNextPrice_le_of_sign_ne .L
        (heta_nonneg s) (hp_box s) (r := r s)
        (by dsimp only [p, r] at hL_cross ⊢; rwa [← opgaPrice_succ])
      rw [← opgaPrice_succ] at hL_bnd
      have hH_bnd : m.coordWeightedDist .H (p (s + 1)) ≤ eta s * m.mgBound := by
        rcases eq_or_lt_of_le hHs1 with heq1 | hgt1
        · rw [coordWeightedDist_def]; dsimp only [p]
          rw [← heq1, sub_self, abs_zero, zero_div]
          exact mul_nonneg (heta_nonneg s) hmg.le
        · dsimp only [p, r]; rw [opgaPrice_succ]
          apply m.coordWeightedDist_opgaNextPrice_le_of_sign_ne .H
            (heta_nonneg s) (hp_box s) (r := r s)
          rw [← opgaPrice_succ]
          change Real.sign (m.sne .H - p (s + 1) .H) ≠ Real.sign (m.sne .H - p s .H)
          rcases eq_or_lt_of_le hHs with heq0 | hlt0
          · rw [heq0, sub_self, Real.sign_zero, Real.sign_of_neg (sub_neg.mpr hgt1)]; norm_num
          · rw [Real.sign_of_pos (sub_pos.mpr hlt0), Real.sign_of_neg (sub_neg.mpr hgt1)]; norm_num
      have hdist : m.weightedL1Dist (p (s + 1)) < eps0 := by
        rw [m.weightedL1Dist_eq_self_add_other .H]
        simp only [Firm.other_H]
        linarith [heta_le_eps0 s (hT1.trans hs), heps0]
      exact not_le_of_gt hdist (hnever (s + 1) (Nat.le_succ_of_le (hT1.trans hs)))
    · exfalso
      have hL_cross :
          Real.sign (m.sne .L - p (s + 1) .L) ≠ Real.sign (m.sne .L - p s .L) := by
        rw [Real.sign_of_neg (sub_neg.mpr hLs1), Real.sign_of_pos (sub_pos.mpr hLs)]; norm_num
      have hL_bnd := m.coordWeightedDist_opgaNextPrice_le_of_sign_ne .L
        (heta_nonneg s) (hp_box s) (r := r s)
        (by dsimp only [p, r] at hL_cross ⊢; rwa [← opgaPrice_succ])
      rw [← opgaPrice_succ] at hL_bnd
      have hH_bnd : m.coordWeightedDist .H (p (s + 1)) ≤ eta s * m.mgBound := by
        rcases eq_or_lt_of_le hHs1 with heq1 | hlt1
        · rw [coordWeightedDist_def]; dsimp only [p]
          rw [heq1, sub_self, abs_zero, zero_div]
          exact mul_nonneg (heta_nonneg s) hmg.le
        · dsimp only [p, r]; rw [opgaPrice_succ]
          apply m.coordWeightedDist_opgaNextPrice_le_of_sign_ne .H
            (heta_nonneg s) (hp_box s) (r := r s)
          rw [← opgaPrice_succ]
          change Real.sign (m.sne .H - p (s + 1) .H) ≠ Real.sign (m.sne .H - p s .H)
          rcases eq_or_lt_of_le hHs with heq0 | hgt0
          · rw [← heq0, sub_self, Real.sign_zero, Real.sign_of_pos (sub_pos.mpr hlt1)]; norm_num
          · rw [Real.sign_of_neg (sub_neg.mpr hgt0), Real.sign_of_pos (sub_pos.mpr hlt1)]; norm_num
      have hdist : m.weightedL1Dist (p (s + 1)) < eps0 := by
        rw [m.weightedL1Dist_eq_self_add_other .H]
        simp only [Firm.other_H]
        linarith [heta_le_eps0 s (hT1.trans hs), heps0]
      exact not_le_of_gt hdist (hnever (s + 1) (Nat.le_succ_of_le (hT1.trans hs)))
    · refine iff_of_false (fun h ↦ ?_) (fun h ↦ ?_) <;> linarith [h.2.2]
  rcases h24 T1 (le_refl T1) with h_in2 | h_in4
  · have h_all2 : ∀ t ≥ T1, m.InQuad₂ (p t) := by
      intro t ht
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
      induction k with
      | zero => simpa using h_in2
      | succ k ih =>
          rw [← add_assoc]
          exact (h_no_2_to_4 (T1 + k) (Nat.le_add_right T1 k)).mp (ih (Nat.le_add_right T1 k))
    apply heta_div
    refine summable_of_step_descent heta_nonneg T1 (fun t ↦ m.weightedL1Dist (p t))
      (half_pos hMcore_pos) (fun t _ ↦ m.weightedL1Dist_nonneg _) (fun t ht ↦ ?_)
    obtain ⟨_, hHt, hLt⟩ := h_all2 t ht
    obtain ⟨_, hHt1, hLt1⟩ := h_all2 (t + 1) (Nat.le_succ_of_le ht)
    have hL_same : Real.sign (m.sne .L - p (t + 1) .L) = Real.sign (m.sne .L - p t .L) := by
      rw [Real.sign_of_neg (sub_neg.mpr hLt1), Real.sign_of_neg (sub_neg.mpr hLt)]
    rcases eq_or_lt_of_le hHt with hHeq | hHlt
    · rcases eq_or_lt_of_le hHt1 with hH1eq | hH1lt
      · have hH_same :
            Real.sign (m.sne .H - p (t + 1) .H) = Real.sign (m.sne .H - p t .H) := by
          rw [hHeq, hH1eq]
        have hle := m.weightedL1Dist_opgaNextPrice_le_of_same_sign hsne
          (p := p t) (r := r t) (heta_nonneg t)
          (by dsimp only [p, r] at hH_same ⊢; rwa [← opgaPrice_succ])
          (by dsimp only [p, r] at hL_same ⊢; rwa [← opgaPrice_succ])
        dsimp only [p, r] at hle ⊢
        rw [← opgaPrice_succ] at hle
        have hg := hM0 (p t) (hp_box t) (hnever t (hT1.trans ht))
        have hr := hr_le_M0 t (hT1.trans ht)
        have hm : M_core ≤ M0 := hMcore_M0
        nlinarith [heta_nonneg t]
      · have cL := m.coordWeightedDist_opgaNextPrice_le_of_same_sign hsne .L
          (p := p t) (r := r t) (heta_nonneg t)
          (by dsimp only [p, r]; rwa [← opgaPrice_succ])
        rw [← opgaPrice_succ] at cL
        have hβH : 0 < m.b .H + m.c .H := m.beta_pos .H
        have cH : m.coordWeightedDist .H (p (t + 1)) ≤
            eta t * (-m.scaledGrad .H (p t) (p t) + m.lrConst * ‖r t - p t‖) := by
          simp only [coordWeightedDist_def]
          rw [div_le_iff₀ hβH, abs_of_pos (sub_pos.mpr hH1lt)]
          have hstep_H : m.sne .H - p (t + 1) .H ≤
              -eta t * ((m.b .H + m.c .H) * m.scaledGrad .H (p t) (r t)) := by
            set z := p t .H + eta t * ((m.b .H + m.c .H) * m.scaledGrad .H (p t) (r t))
            have hp1 : p (t + 1) .H = m.projPrice z := by
              dsimp only [p, r]; rw [opgaPrice_succ, opgaNextPrice_apply]
            rcases le_or_gt z m.pMax with hz_le | hz_gt
            · have hz_le_p1 : z ≤ p (t + 1) .H := by
                rw [hp1]
                rcases le_total z m.pMin with hmin | hmin
                · rw [m.projPrice_of_le_left hmin]; exact hmin
                · rw [m.projPrice_of_mem ⟨hmin, hz_le⟩]
              dsimp only [z] at hz_le_p1
              linarith
            · rw [hp1, m.projPrice_of_right_le hz_gt.le] at hH1lt
              linarith [(hsne .H).2]
          have hlip_H :=
            (abs_le.mp (m.abs_scaledGrad_sub_scaledGrad_ref_le .H (p t) (r t) (p t))).1
          have hmul : -eta t * ((m.b .H + m.c .H) * m.scaledGrad .H (p t) (r t)) ≤
              eta t * (-m.scaledGrad .H (p t) (p t) + m.lrConst * ‖r t - p t‖) *
                (m.b .H + m.c .H) := by
            have h1 : -m.scaledGrad .H (p t) (r t) ≤
                -m.scaledGrad .H (p t) (p t) + m.lrConst * ‖r t - p t‖ := by linarith
            nlinarith [mul_nonneg (heta_nonneg t) hβH.le]
          linarith
        have hgH_pos : 0 < m.scaledGrad .H (p t) (p t) := by
          have hsne0 := m.scaledGrad_sne .H
          have hmon := m.scaledGrad_self_strictMono_other .H
            (p := m.sne) (q := p t) hHeq.symm hLt
          linarith
        have hlyap_eq : m.lyapG (p t) = m.signGrad .L (p t) := by
          rw [m.lyapG_eq_self_add_other .H (p t)]
          simp [signGrad_def, hHeq]
        have hg := hM0 (p t) (hp_box t) (hnever t (hT1.trans ht))
        rw [hlyap_eq] at hg
        have hr := hr_le_M0 t (hT1.trans ht)
        have hm : M_core ≤ M0 := hMcore_M0
        rw [m.weightedL1Dist_eq_self_add_other .H,
          m.weightedL1Dist_eq_self_add_other .H]
        simp only [Firm.other_H, coordWeightedDist_def, hHeq, sub_self,
          abs_zero, zero_div, zero_add] at cH cL ⊢
        nlinarith [heta_nonneg t]
    · rcases eq_or_lt_of_le hHt1 with hH1eq | hH1lt
      · exact h_cross_axis_drop .H t (hT1.trans ht) hL_same hH1eq hHlt.ne'
      · have hH_same :
            Real.sign (m.sne .H - p (t + 1) .H) = Real.sign (m.sne .H - p t .H) := by
          rw [Real.sign_of_pos (sub_pos.mpr hH1lt), Real.sign_of_pos (sub_pos.mpr hHlt)]
        have hle := m.weightedL1Dist_opgaNextPrice_le_of_same_sign hsne
          (p := p t) (r := r t) (heta_nonneg t)
          (by dsimp only [p, r] at hH_same ⊢; rwa [← opgaPrice_succ])
          (by dsimp only [p, r] at hL_same ⊢; rwa [← opgaPrice_succ])
        dsimp only [p, r] at hle ⊢
        rw [← opgaPrice_succ] at hle
        have hg := hM0 (p t) (hp_box t) (hnever t (hT1.trans ht))
        have hr := hr_le_M0 t (hT1.trans ht)
        have hm : M_core ≤ M0 := hMcore_M0
        nlinarith [heta_nonneg t]
  · have h_all4 : ∀ t ≥ T1, m.InQuad₄ (p t) := by
      intro t ht
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
      induction k with
      | zero => simpa using h_in4
      | succ k ih =>
          rw [← add_assoc]
          have hnot2 : ¬ m.InQuad₂ (p (T1 + k)) := fun h ↦ by
            have := ih (Nat.le_add_right T1 k)
            linarith [h.2.2, this.2.2]
          have hnot2' : ¬ m.InQuad₂ (p (T1 + k + 1)) :=
            mt (h_no_2_to_4 (T1 + k) (Nat.le_add_right T1 k)).mpr hnot2
          exact (h24 (T1 + k + 1) (by omega)).resolve_left hnot2'
    apply heta_div
    refine summable_of_step_descent heta_nonneg T1 (fun t ↦ m.weightedL1Dist (p t))
      (half_pos hMcore_pos) (fun t _ ↦ m.weightedL1Dist_nonneg _) (fun t ht ↦ ?_)
    obtain ⟨_, hHt, hLt⟩ := h_all4 t ht
    obtain ⟨_, hHt1, hLt1⟩ := h_all4 (t + 1) (Nat.le_succ_of_le ht)
    have hL_same : Real.sign (m.sne .L - p (t + 1) .L) = Real.sign (m.sne .L - p t .L) := by
      rw [Real.sign_of_pos (sub_pos.mpr hLt1), Real.sign_of_pos (sub_pos.mpr hLt)]
    rcases eq_or_lt_of_le hHt with hHeq | hHgt
    · rcases eq_or_lt_of_le hHt1 with hH1eq | hH1gt
      · have hH_same :
            Real.sign (m.sne .H - p (t + 1) .H) = Real.sign (m.sne .H - p t .H) := by
          rw [← hHeq, ← hH1eq]
        have hle := m.weightedL1Dist_opgaNextPrice_le_of_same_sign hsne
          (p := p t) (r := r t) (heta_nonneg t)
          (by dsimp only [p, r] at hH_same ⊢; rwa [← opgaPrice_succ])
          (by dsimp only [p, r] at hL_same ⊢; rwa [← opgaPrice_succ])
        dsimp only [p, r] at hle ⊢
        rw [← opgaPrice_succ] at hle
        have hg := hM0 (p t) (hp_box t) (hnever t (hT1.trans ht))
        have hr := hr_le_M0 t (hT1.trans ht)
        have hm : M_core ≤ M0 := hMcore_M0
        nlinarith [heta_nonneg t]
      · have cL := m.coordWeightedDist_opgaNextPrice_le_of_same_sign hsne .L
          (p := p t) (r := r t) (heta_nonneg t)
          (by dsimp only [p, r]; rwa [← opgaPrice_succ])
        rw [← opgaPrice_succ] at cL
        have hβH : 0 < m.b .H + m.c .H := m.beta_pos .H
        have cH : m.coordWeightedDist .H (p (t + 1)) ≤
            eta t * (m.scaledGrad .H (p t) (p t) + m.lrConst * ‖r t - p t‖) := by
          simp only [coordWeightedDist_def]
          rw [div_le_iff₀ hβH, abs_of_neg (sub_neg.mpr hH1gt), neg_sub]
          have hstep_H : p (t + 1) .H - m.sne .H ≤
              eta t * ((m.b .H + m.c .H) * m.scaledGrad .H (p t) (r t)) := by
            set z := p t .H + eta t * ((m.b .H + m.c .H) * m.scaledGrad .H (p t) (r t))
            have hp1 : p (t + 1) .H = m.projPrice z := by
              dsimp only [p, r]; rw [opgaPrice_succ, opgaNextPrice_apply]
            rcases lt_or_ge z m.pMin with hz_lt | hz_ge
            · rw [hp1, m.projPrice_of_le_left hz_lt.le] at hH1gt
              linarith [(hsne .H).1]
            · have hp1_le_z : p (t + 1) .H ≤ z := by
                rw [hp1]
                rcases le_total m.pMax z with hmax | hmax
                · rw [m.projPrice_of_right_le hmax]; exact hmax
                · rw [m.projPrice_of_mem ⟨hz_ge, hmax⟩]
              dsimp only [z] at hp1_le_z
              linarith
          have hlip_H :=
            (abs_le.mp (m.abs_scaledGrad_sub_scaledGrad_ref_le .H (p t) (r t) (p t))).2
          have hmul : eta t * ((m.b .H + m.c .H) * m.scaledGrad .H (p t) (r t)) ≤
              eta t * (m.scaledGrad .H (p t) (p t) + m.lrConst * ‖r t - p t‖) *
                (m.b .H + m.c .H) := by
            have h1 : m.scaledGrad .H (p t) (r t) ≤
                m.scaledGrad .H (p t) (p t) + m.lrConst * ‖r t - p t‖ := by linarith
            nlinarith [mul_nonneg (heta_nonneg t) hβH.le]
          linarith
        have hgH_neg : m.scaledGrad .H (p t) (p t) < 0 := by
          have hsne0 := m.scaledGrad_sne .H
          have hmon := m.scaledGrad_self_strictMono_other .H
            (p := p t) (q := m.sne) hHeq.symm hLt
          linarith
        have hlyap_eq : m.lyapG (p t) = m.signGrad .L (p t) := by
          rw [m.lyapG_eq_self_add_other .H (p t)]
          simp [signGrad_def, ← hHeq]
        have hg := hM0 (p t) (hp_box t) (hnever t (hT1.trans ht))
        rw [hlyap_eq] at hg
        have hr := hr_le_M0 t (hT1.trans ht)
        have hm : M_core ≤ M0 := hMcore_M0
        rw [m.weightedL1Dist_eq_self_add_other .H,
          m.weightedL1Dist_eq_self_add_other .H]
        simp only [Firm.other_H, coordWeightedDist_def, ← hHeq, sub_self,
          abs_zero, zero_div, zero_add] at cH cL ⊢
        nlinarith [heta_nonneg t]
    · rcases eq_or_lt_of_le hHt1 with hH1eq | hH1gt
      · dsimp only [p] at hHgt
        exact h_cross_axis_drop .H t (hT1.trans ht) hL_same hH1eq.symm hHgt.ne
      · have hH_same :
            Real.sign (m.sne .H - p (t + 1) .H) = Real.sign (m.sne .H - p t .H) := by
          rw [Real.sign_of_neg (sub_neg.mpr hH1gt), Real.sign_of_neg (sub_neg.mpr hHgt)]
        have hle := m.weightedL1Dist_opgaNextPrice_le_of_same_sign hsne
          (p := p t) (r := r t) (heta_nonneg t)
          (by dsimp only [p, r] at hH_same ⊢; rwa [← opgaPrice_succ])
          (by dsimp only [p, r] at hL_same ⊢; rwa [← opgaPrice_succ])
        dsimp only [p, r] at hle ⊢
        rw [← opgaPrice_succ] at hle
        have hg := hM0 (p t) (hp_box t) (hnever t (hT1.trans ht))
        have hr := hr_le_M0 t (hT1.trans ht)
        have hm : M_core ≤ M0 := hMcore_M0
        nlinarith [heta_nonneg t]

private theorem not_eventually_inQuad13 (hsne : m.sne ∈ m.priceBox)
    {eps0 M0 Mbnd1 Mbnd3 M_core : ℝ} (heps0 : 0 < eps0)
    (hMcore_pos : 0 < M_core)
    (hMcore_M0 : M_core ≤ M0) (hMcore_Mbnd1 : M_core ≤ Mbnd1) (hMcore_Mbnd3 : M_core ≤ Mbnd3)
    (hM0 : ∀ p ∈ m.priceBox, eps0 ≤ m.weightedL1Dist p → M0 ≤ m.lyapG p)
    (hMbnd1 : ∀ p ∈ m.priceBox, m.sne .H ≤ p .H → p .L = m.sne .L →
      eps0 ≤ m.weightedL1Dist p → Mbnd1 ≤ m.signGrad .H p - m.scaledGrad .L p p)
    (hMbnd3 : ∀ p ∈ m.priceBox, p .H ≤ m.sne .H → p .L = m.sne .L →
      eps0 ≤ m.weightedL1Dist p → Mbnd3 ≤ m.signGrad .H p + m.scaledGrad .L p p)
    {eta : ℕ → ℝ} {p0 r0 : PriceVec} (hp0 : p0 ∈ m.priceBox)
    (heta_nonneg : ∀ t, 0 ≤ eta t) (heta_div : ¬ Summable eta) (T0 : ℕ)
    (heta_le_eps0 : ∀ t ≥ T0, eta t * m.mgBound ≤ eps0 / 4)
    (hr_le_Mcore : ∀ t ≥ T0,
      2 * m.lrConst * ‖m.opgaRef eta p0 r0 t - m.opgaPrice eta p0 r0 t‖ ≤ M_core / 2)
    (hnever : ∀ t ≥ T0, eps0 ≤ m.weightedL1Dist (m.opgaPrice eta p0 r0 t))
    (h_cross_axis_drop : ∀ (i : Firm) (t : ℕ), T0 ≤ t →
      Real.sign (m.sne i.other - m.opgaPrice eta p0 r0 (t + 1) i.other) =
        Real.sign (m.sne i.other - m.opgaPrice eta p0 r0 t i.other) →
      m.opgaPrice eta p0 r0 (t + 1) i = m.sne i →
      m.sne i ≠ m.opgaPrice eta p0 r0 t i →
      m.weightedL1Dist (m.opgaPrice eta p0 r0 (t + 1)) ≤
        m.weightedL1Dist (m.opgaPrice eta p0 r0 t) - (M_core / 2) * eta t) :
    ¬ ∃ T1 ≥ T0, ∀ t ≥ T1,
      m.InQuad₁ (m.opgaPrice eta p0 r0 t) ∨
        m.InQuad₃ (m.opgaPrice eta p0 r0 t) := by
  have hmg := m.mgBound_pos
  let p : ℕ → PriceVec := m.opgaPrice eta p0 r0
  let r : ℕ → PriceVec := m.opgaRef eta p0 r0
  have hp_box : ∀ t, p t ∈ m.priceBox := m.opgaPrice_mem_priceBox eta hp0
  have hr_le_M0 : ∀ t ≥ T0, 2 * m.lrConst * ‖r t - p t‖ ≤ M0 / 2 := fun t ht ↦
    (hr_le_Mcore t ht).trans (div_le_div_of_nonneg_right hMcore_M0 zero_le_two)
  have hr_le_Mbnd1 : ∀ t ≥ T0, 2 * m.lrConst * ‖r t - p t‖ ≤ Mbnd1 / 2 := fun t ht ↦
    (hr_le_Mcore t ht).trans (div_le_div_of_nonneg_right hMcore_Mbnd1 zero_le_two)
  have hr_le_Mbnd3 : ∀ t ≥ T0, 2 * m.lrConst * ‖r t - p t‖ ≤ Mbnd3 / 2 := fun t ht ↦
    (hr_le_Mcore t ht).trans (div_le_div_of_nonneg_right hMcore_Mbnd3 zero_le_two)
  rintro ⟨T1, hT1, h13⟩
  have h_no_1_to_3 : ∀ s ≥ T1,
      (m.InQuad₁ (p s) ↔ m.InQuad₁ (p (s + 1))) := by
    intro s hs
    rcases h13 s hs with ⟨_, hHs, hLs⟩ | ⟨_, hHs, hLs⟩ <;>
    rcases h13 (s + 1) (Nat.le_succ_of_le hs) with ⟨_, hHs1, hLs1⟩ | ⟨_, hHs1, hLs1⟩
    · exact iff_of_true ⟨hp_box s, hHs, hLs⟩ ⟨hp_box (s + 1), hHs1, hLs1⟩
    · exfalso
      have hH_cross :
          Real.sign (m.sne .H - p (s + 1) .H) ≠ Real.sign (m.sne .H - p s .H) := by
        rw [Real.sign_of_neg (sub_neg.mpr hHs), Real.sign_of_pos (sub_pos.mpr hHs1)]; norm_num
      have hH_bnd := m.coordWeightedDist_opgaNextPrice_le_of_sign_ne .H
        (heta_nonneg s) (hp_box s) (r := r s)
        (by dsimp only [p, r] at hH_cross ⊢; rwa [← opgaPrice_succ])
      rw [← opgaPrice_succ] at hH_bnd
      have hL_bnd : m.coordWeightedDist .L (p (s + 1)) ≤ eta s * m.mgBound := by
        rcases eq_or_lt_of_le hLs1 with heq1 | hlt1
        · rw [coordWeightedDist_def]; dsimp only [p]
          rw [heq1, sub_self, abs_zero, zero_div]
          exact mul_nonneg (heta_nonneg s) hmg.le
        · dsimp only [p, r]; rw [opgaPrice_succ]
          apply m.coordWeightedDist_opgaNextPrice_le_of_sign_ne .L
            (heta_nonneg s) (hp_box s) (r := r s)
          rw [← opgaPrice_succ]
          change Real.sign (m.sne .L - p (s + 1) .L) ≠ Real.sign (m.sne .L - p s .L)
          rcases eq_or_lt_of_le hLs with heq0 | hgt0
          · rw [← heq0, sub_self, Real.sign_zero, Real.sign_of_pos (sub_pos.mpr hlt1)]; norm_num
          · rw [Real.sign_of_neg (sub_neg.mpr hgt0), Real.sign_of_pos (sub_pos.mpr hlt1)]; norm_num
      have hdist : m.weightedL1Dist (p (s + 1)) < eps0 := by
        rw [m.weightedL1Dist_eq_self_add_other .H]
        simp only [Firm.other_H]
        linarith [heta_le_eps0 s (hT1.trans hs), heps0]
      exact not_le_of_gt hdist (hnever (s + 1) (Nat.le_succ_of_le (hT1.trans hs)))
    · exfalso
      have hH_cross :
          Real.sign (m.sne .H - p (s + 1) .H) ≠ Real.sign (m.sne .H - p s .H) := by
        rw [Real.sign_of_pos (sub_pos.mpr hHs), Real.sign_of_neg (sub_neg.mpr hHs1)]; norm_num
      have hH_bnd := m.coordWeightedDist_opgaNextPrice_le_of_sign_ne .H
        (heta_nonneg s) (hp_box s) (r := r s)
        (by dsimp only [p, r] at hH_cross ⊢; rwa [← opgaPrice_succ])
      rw [← opgaPrice_succ] at hH_bnd
      have hL_bnd : m.coordWeightedDist .L (p (s + 1)) ≤ eta s * m.mgBound := by
        rcases eq_or_lt_of_le hLs1 with heq1 | hgt1
        · rw [coordWeightedDist_def]; dsimp only [p]
          rw [← heq1, sub_self, abs_zero, zero_div]
          exact mul_nonneg (heta_nonneg s) hmg.le
        · dsimp only [p, r]; rw [opgaPrice_succ]
          apply m.coordWeightedDist_opgaNextPrice_le_of_sign_ne .L
            (heta_nonneg s) (hp_box s) (r := r s)
          rw [← opgaPrice_succ]
          change Real.sign (m.sne .L - p (s + 1) .L) ≠ Real.sign (m.sne .L - p s .L)
          rcases eq_or_lt_of_le hLs with heq0 | hlt0
          · rw [heq0, sub_self, Real.sign_zero, Real.sign_of_neg (sub_neg.mpr hgt1)]; norm_num
          · rw [Real.sign_of_pos (sub_pos.mpr hlt0), Real.sign_of_neg (sub_neg.mpr hgt1)]; norm_num
      have hdist : m.weightedL1Dist (p (s + 1)) < eps0 := by
        rw [m.weightedL1Dist_eq_self_add_other .H]
        simp only [Firm.other_H]
        linarith [heta_le_eps0 s (hT1.trans hs), heps0]
      exact not_le_of_gt hdist (hnever (s + 1) (Nat.le_succ_of_le (hT1.trans hs)))
    · refine iff_of_false (fun h ↦ ?_) (fun h ↦ ?_) <;> linarith [h.2.1]
  rcases h13 T1 (le_refl T1) with h_in1 | h_in3
  · have h_all1 : ∀ t ≥ T1, m.InQuad₁ (p t) := by
      intro t ht
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
      induction k with
      | zero => simpa using h_in1
      | succ k ih =>
          rw [← add_assoc]
          exact (h_no_1_to_3 (T1 + k) (Nat.le_add_right T1 k)).mp (ih (Nat.le_add_right T1 k))
    apply heta_div
    refine summable_of_step_descent heta_nonneg T1 (fun t ↦ m.weightedL1Dist (p t))
      (half_pos hMcore_pos) (fun t _ ↦ m.weightedL1Dist_nonneg _) (fun t ht ↦ ?_)
    obtain ⟨_, hHt, hLt⟩ := h_all1 t ht
    obtain ⟨_, hHt1, hLt1⟩ := h_all1 (t + 1) (Nat.le_succ_of_le ht)
    have hH_same : Real.sign (m.sne .H - p (t + 1) .H) = Real.sign (m.sne .H - p t .H) := by
      rw [Real.sign_of_neg (sub_neg.mpr hHt1), Real.sign_of_neg (sub_neg.mpr hHt)]
    rcases eq_or_lt_of_le hLt with hLeq | hLgt
    · rcases eq_or_lt_of_le hLt1 with hL1eq | hL1gt
      · have hL_same :
            Real.sign (m.sne .L - p (t + 1) .L) = Real.sign (m.sne .L - p t .L) := by
          rw [← hLeq, ← hL1eq]
        have hle := m.weightedL1Dist_opgaNextPrice_le_of_same_sign hsne
          (p := p t) (r := r t) (heta_nonneg t)
          (by dsimp only [p, r] at hH_same ⊢; rwa [← opgaPrice_succ])
          (by dsimp only [p, r] at hL_same ⊢; rwa [← opgaPrice_succ])
        dsimp only [p, r] at hle ⊢
        rw [← opgaPrice_succ] at hle
        have hg := hM0 (p t) (hp_box t) (hnever t (hT1.trans ht))
        have hr := hr_le_M0 t (hT1.trans ht)
        have hm : M_core ≤ M0 := hMcore_M0
        nlinarith [heta_nonneg t]
      · have cH := m.coordWeightedDist_opgaNextPrice_le_of_same_sign hsne .H
          (p := p t) (r := r t) (heta_nonneg t)
          (by dsimp only [p, r]; rwa [← opgaPrice_succ])
        rw [← opgaPrice_succ] at cH
        have hβL : 0 < m.b .L + m.c .L := m.beta_pos .L
        have cL : m.coordWeightedDist .L (p (t + 1)) ≤
            eta t * (m.scaledGrad .L (p t) (p t) + m.lrConst * ‖r t - p t‖) := by
          simp only [coordWeightedDist_def]
          rw [div_le_iff₀ hβL, abs_of_neg (sub_neg.mpr hL1gt), neg_sub]
          have hstep_L : p (t + 1) .L - m.sne .L ≤
              eta t * ((m.b .L + m.c .L) * m.scaledGrad .L (p t) (r t)) := by
            set z := p t .L + eta t * ((m.b .L + m.c .L) * m.scaledGrad .L (p t) (r t))
            have hp1 : p (t + 1) .L = m.projPrice z := by
              dsimp only [p, r]; rw [opgaPrice_succ, opgaNextPrice_apply]
            rcases lt_or_ge z m.pMin with hz_lt | hz_ge
            · rw [hp1, m.projPrice_of_le_left hz_lt.le] at hL1gt
              linarith [(hsne .L).1]
            · have hp1_le_z : p (t + 1) .L ≤ z := by
                rw [hp1]
                rcases le_total m.pMax z with hmax | hmax
                · rw [m.projPrice_of_right_le hmax]; exact hmax
                · rw [m.projPrice_of_mem ⟨hz_ge, hmax⟩]
              dsimp only [z] at hp1_le_z
              linarith
          have hlip_L :=
            (abs_le.mp (m.abs_scaledGrad_sub_scaledGrad_ref_le .L (p t) (r t) (p t))).2
          have hmul : eta t * ((m.b .L + m.c .L) * m.scaledGrad .L (p t) (r t)) ≤
              eta t * (m.scaledGrad .L (p t) (p t) + m.lrConst * ‖r t - p t‖) *
                (m.b .L + m.c .L) := by
            have h1 : m.scaledGrad .L (p t) (r t) ≤
                m.scaledGrad .L (p t) (p t) + m.lrConst * ‖r t - p t‖ := by linarith
            nlinarith [mul_nonneg (heta_nonneg t) hβL.le]
          linarith
        have hbnd := hMbnd1 (p t) (hp_box t) hHt.le hLeq.symm (hnever t (hT1.trans ht))
        have hr := hr_le_Mbnd1 t (hT1.trans ht)
        have hm : M_core ≤ Mbnd1 := hMcore_Mbnd1
        rw [m.weightedL1Dist_eq_self_add_other .H,
          m.weightedL1Dist_eq_self_add_other .H]
        simp only [Firm.other_H, coordWeightedDist_def, ← hLeq, sub_self,
          abs_zero, zero_div, add_zero] at cH cL ⊢
        nlinarith [heta_nonneg t]
    · rcases eq_or_lt_of_le hLt1 with hL1eq | hL1gt
      · dsimp only [p] at hLgt
        exact h_cross_axis_drop .L t (hT1.trans ht) hH_same hL1eq.symm hLgt.ne
      · have hL_same :
            Real.sign (m.sne .L - p (t + 1) .L) = Real.sign (m.sne .L - p t .L) := by
          rw [Real.sign_of_neg (sub_neg.mpr hL1gt), Real.sign_of_neg (sub_neg.mpr hLgt)]
        have hle := m.weightedL1Dist_opgaNextPrice_le_of_same_sign hsne
          (p := p t) (r := r t) (heta_nonneg t)
          (by dsimp only [p, r] at hH_same ⊢; rwa [← opgaPrice_succ])
          (by dsimp only [p, r] at hL_same ⊢; rwa [← opgaPrice_succ])
        dsimp only [p, r] at hle ⊢
        rw [← opgaPrice_succ] at hle
        have hg := hM0 (p t) (hp_box t) (hnever t (hT1.trans ht))
        have hr := hr_le_M0 t (hT1.trans ht)
        have hm : M_core ≤ M0 := hMcore_M0
        nlinarith [heta_nonneg t]
  · have h_all3 : ∀ t ≥ T1, m.InQuad₃ (p t) := by
      intro t ht
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
      induction k with
      | zero => simpa using h_in3
      | succ k ih =>
          rw [← add_assoc]
          have hnot1 : ¬ m.InQuad₁ (p (T1 + k)) := fun h ↦ by
            have := ih (Nat.le_add_right T1 k)
            linarith [h.2.1, this.2.1]
          have hnot1' : ¬ m.InQuad₁ (p (T1 + k + 1)) :=
            mt (h_no_1_to_3 (T1 + k) (Nat.le_add_right T1 k)).mpr hnot1
          exact (h13 (T1 + k + 1) (by omega)).resolve_left hnot1'
    apply heta_div
    refine summable_of_step_descent heta_nonneg T1 (fun t ↦ m.weightedL1Dist (p t))
      (half_pos hMcore_pos) (fun t _ ↦ m.weightedL1Dist_nonneg _) (fun t ht ↦ ?_)
    obtain ⟨_, hHt, hLt⟩ := h_all3 t ht
    obtain ⟨_, hHt1, hLt1⟩ := h_all3 (t + 1) (Nat.le_succ_of_le ht)
    have hH_same : Real.sign (m.sne .H - p (t + 1) .H) = Real.sign (m.sne .H - p t .H) := by
      rw [Real.sign_of_pos (sub_pos.mpr hHt1), Real.sign_of_pos (sub_pos.mpr hHt)]
    rcases eq_or_lt_of_le hLt with hLeq | hLlt
    · rcases eq_or_lt_of_le hLt1 with hL1eq | hL1lt
      · have hL_same :
            Real.sign (m.sne .L - p (t + 1) .L) = Real.sign (m.sne .L - p t .L) := by
          rw [hLeq, hL1eq]
        have hle := m.weightedL1Dist_opgaNextPrice_le_of_same_sign hsne
          (p := p t) (r := r t) (heta_nonneg t)
          (by dsimp only [p, r] at hH_same ⊢; rwa [← opgaPrice_succ])
          (by dsimp only [p, r] at hL_same ⊢; rwa [← opgaPrice_succ])
        dsimp only [p, r] at hle ⊢
        rw [← opgaPrice_succ] at hle
        have hg := hM0 (p t) (hp_box t) (hnever t (hT1.trans ht))
        have hr := hr_le_M0 t (hT1.trans ht)
        have hm : M_core ≤ M0 := hMcore_M0
        nlinarith [heta_nonneg t]
      · have cH := m.coordWeightedDist_opgaNextPrice_le_of_same_sign hsne .H
          (p := p t) (r := r t) (heta_nonneg t) (by rwa [← opgaPrice_succ])
        rw [← opgaPrice_succ] at cH
        have hβL : 0 < m.b .L + m.c .L := m.beta_pos .L
        have cL : m.coordWeightedDist .L (p (t + 1)) ≤
            eta t * (-m.scaledGrad .L (p t) (p t) + m.lrConst * ‖r t - p t‖) := by
          simp only [coordWeightedDist_def]
          rw [div_le_iff₀ hβL, abs_of_pos (sub_pos.mpr hL1lt)]
          have hstep_L : m.sne .L - p (t + 1) .L ≤
              -eta t * ((m.b .L + m.c .L) * m.scaledGrad .L (p t) (r t)) := by
            set z := p t .L + eta t * ((m.b .L + m.c .L) * m.scaledGrad .L (p t) (r t))
            have hp1 : p (t + 1) .L = m.projPrice z := by
              dsimp only [p, r]; rw [opgaPrice_succ, opgaNextPrice_apply]
            rcases le_or_gt z m.pMax with hz_le | hz_gt
            · have hz_le_p1 : z ≤ p (t + 1) .L := by
                rw [hp1]
                rcases le_total z m.pMin with hmin | hmin
                · rw [m.projPrice_of_le_left hmin]; exact hmin
                · rw [m.projPrice_of_mem ⟨hmin, hz_le⟩]
              dsimp only [z] at hz_le_p1
              linarith
            · rw [hp1, m.projPrice_of_right_le hz_gt.le] at hL1lt
              linarith [(hsne .L).2]
          have hlip_L :=
            (abs_le.mp (m.abs_scaledGrad_sub_scaledGrad_ref_le .L (p t) (r t) (p t))).1
          have hmul : -eta t * ((m.b .L + m.c .L) * m.scaledGrad .L (p t) (r t)) ≤
              eta t * (-m.scaledGrad .L (p t) (p t) + m.lrConst * ‖r t - p t‖) *
                (m.b .L + m.c .L) := by
            have h1 : -m.scaledGrad .L (p t) (r t) ≤
                -m.scaledGrad .L (p t) (p t) + m.lrConst * ‖r t - p t‖ := by linarith
            nlinarith [mul_nonneg (heta_nonneg t) hβL.le]
          linarith
        have hbnd := hMbnd3 (p t) (hp_box t) hHt.le hLeq (hnever t (hT1.trans ht))
        have hr := hr_le_Mbnd3 t (hT1.trans ht)
        have hm : M_core ≤ Mbnd3 := hMcore_Mbnd3
        rw [m.weightedL1Dist_eq_self_add_other .H,
          m.weightedL1Dist_eq_self_add_other .H]
        simp only [Firm.other_H, coordWeightedDist_def, hLeq, sub_self,
          abs_zero, zero_div, add_zero] at cH cL ⊢
        nlinarith [heta_nonneg t]
    · rcases eq_or_lt_of_le hLt1 with hL1eq | hL1lt
      · exact h_cross_axis_drop .L t (hT1.trans ht) hH_same hL1eq hLlt.ne'
      · have hL_same :
            Real.sign (m.sne .L - p (t + 1) .L) = Real.sign (m.sne .L - p t .L) := by
          rw [Real.sign_of_pos (sub_pos.mpr hL1lt), Real.sign_of_pos (sub_pos.mpr hLlt)]
        have hle := m.weightedL1Dist_opgaNextPrice_le_of_same_sign hsne
          (p := p t) (r := r t) (heta_nonneg t)
          (by dsimp only [p, r] at hH_same ⊢; rwa [← opgaPrice_succ])
          (by dsimp only [p, r] at hL_same ⊢; rwa [← opgaPrice_succ])
        dsimp only [p, r] at hle ⊢
        rw [← opgaPrice_succ] at hle
        have hg := hM0 (p t) (hp_box t) (hnever t (hT1.trans ht))
        have hr := hr_le_M0 t (hT1.trans ht)
        have hm : M_core ≤ M0 := hMcore_M0
        nlinarith [heta_nonneg t]

/-- If the OPGA price trajectory never visits the $\epsilon_0$-ball in weighted $\ell_1$ distance
after $T_0$ under non-summable step-sizes, it cannot remain forever in $N_1 \cup N_3$ or
$N_2 \cup N_4$, and therefore must jump from $N_1 \cup N_3$ to $N_2 \cup N_4$. -/
theorem exists_jump_13_to_24 (hsne : m.sne ∈ m.priceBox)
    {eps0 M0 Mbnd1 Mbnd3 M_core : ℝ} (heps0 : 0 < eps0)
    (hMcore_pos : 0 < M_core)
    (hMcore_M0 : M_core ≤ M0) (hMcore_Mbnd1 : M_core ≤ Mbnd1) (hMcore_Mbnd3 : M_core ≤ Mbnd3)
    (hM0 : ∀ p ∈ m.priceBox, eps0 ≤ m.weightedL1Dist p → M0 ≤ m.lyapG p)
    (hMbnd1 : ∀ p ∈ m.priceBox, m.sne .H ≤ p .H → p .L = m.sne .L →
      eps0 ≤ m.weightedL1Dist p → Mbnd1 ≤ m.signGrad .H p - m.scaledGrad .L p p)
    (hMbnd3 : ∀ p ∈ m.priceBox, p .H ≤ m.sne .H → p .L = m.sne .L →
      eps0 ≤ m.weightedL1Dist p → Mbnd3 ≤ m.signGrad .H p + m.scaledGrad .L p p)
    {eta : ℕ → ℝ} {p0 r0 : PriceVec} (hp0 : p0 ∈ m.priceBox)
    (heta_nonneg : ∀ t, 0 ≤ eta t) (heta_div : ¬ Summable eta) (T0 : ℕ)
    (heta_le_eps0 : ∀ t ≥ T0, eta t * m.mgBound ≤ eps0 / 4)
    (hr_le_Mcore : ∀ t ≥ T0,
      2 * m.lrConst * ‖m.opgaRef eta p0 r0 t - m.opgaPrice eta p0 r0 t‖ ≤ M_core / 2)
    (hnever : ∀ t ≥ T0, eps0 ≤ m.weightedL1Dist (m.opgaPrice eta p0 r0 t))
    (h_cross_axis_drop : ∀ (i : Firm) (t : ℕ), T0 ≤ t →
      Real.sign (m.sne i.other - m.opgaPrice eta p0 r0 (t + 1) i.other) =
        Real.sign (m.sne i.other - m.opgaPrice eta p0 r0 t i.other) →
      m.opgaPrice eta p0 r0 (t + 1) i = m.sne i →
      m.sne i ≠ m.opgaPrice eta p0 r0 t i →
      m.weightedL1Dist (m.opgaPrice eta p0 r0 (t + 1)) ≤
        m.weightedL1Dist (m.opgaPrice eta p0 r0 t) - (M_core / 2) * eta t) :
    ∃ T1 ≥ T0,
      (m.InQuad₁ (m.opgaPrice eta p0 r0 T1) ∨
        m.InQuad₃ (m.opgaPrice eta p0 r0 T1)) ∧
      (m.InQuad₂ (m.opgaPrice eta p0 r0 (T1 + 1)) ∨
        m.InQuad₄ (m.opgaPrice eta p0 r0 (T1 + 1))) := by
  let p : ℕ → PriceVec := m.opgaPrice eta p0 r0
  have hp_box : ∀ t, p t ∈ m.priceBox := m.opgaPrice_mem_priceBox eta hp0
  have h_not_event_24 := m.not_eventually_inQuad24 hsne heps0 hMcore_pos hMcore_M0 hM0
    hp0 heta_nonneg heta_div T0 heta_le_eps0 hr_le_Mcore hnever h_cross_axis_drop
  have h_not_event_13 := m.not_eventually_inQuad13 hsne heps0 hMcore_pos
    hMcore_M0 hMcore_Mbnd1 hMcore_Mbnd3 hM0 hMbnd1 hMbnd3
    hp0 heta_nonneg heta_div T0 heta_le_eps0 hr_le_Mcore hnever h_cross_axis_drop
  classical
  push Not at h_not_event_13 h_not_event_24
  obtain ⟨T1, hT1, h_not_24⟩ := h_not_event_24 T0 (le_refl T0)
  have h_in_13 : m.InQuad₁ (p T1) ∨ m.InQuad₃ (p T1) := by
    have hne_T1 : p T1 ≠ m.sne := fun h ↦ by
      dsimp only [p] at h
      have hd := m.weightedL1Dist_sne; rw [← h] at hd; linarith [hnever T1 hT1, heps0]
    rcases m.mem_quadrants_of_ne (hp_box T1) hne_T1 with h1 | h2 | h3 | h4
    · exact Or.inl h1
    · exact absurd h2 h_not_24.1
    · exact Or.inr h3
    · exact absurd h4 h_not_24.2
  have h_ex_24 : ∃ k : ℕ, m.InQuad₂ (p (T1 + k)) ∨ m.InQuad₄ (p (T1 + k)) := by
    obtain ⟨T2, hT2, h_not_13⟩ := h_not_event_13 T1 hT1
    refine ⟨T2 - T1, ?_⟩
    have heq : T1 + (T2 - T1) = T2 := Nat.add_sub_of_le hT2
    rw [heq]
    have hne_T2 : p T2 ≠ m.sne := fun h ↦ by
      dsimp only [p] at h
      have hd := m.weightedL1Dist_sne; rw [← h] at hd
      linarith [hnever T2 (hT1.trans hT2), heps0]
    rcases m.mem_quadrants_of_ne (hp_box T2) hne_T2 with h1 | h2 | h3 | h4
    · exact absurd h1 h_not_13.1
    · exact Or.inl h2
    · exact absurd h3 h_not_13.2
    · exact Or.inr h4
  let k0 := Nat.find h_ex_24
  have hk0_spec : m.InQuad₂ (p (T1 + k0)) ∨ m.InQuad₄ (p (T1 + k0)) :=
    Nat.find_spec h_ex_24
  have hk0_pos : 0 < k0 := by
    by_contra hk0_z
    have hk0_0 : k0 = 0 := Nat.eq_zero_of_not_pos hk0_z
    rw [hk0_0, add_zero] at hk0_spec
    rcases hk0_spec with h2 | h4
    · exact h_not_24.1 h2
    · exact h_not_24.2 h4
  refine ⟨T1 + (k0 - 1), Nat.le_add_right_of_le hT1, ?_, ?_⟩
  · have hlt : k0 - 1 < k0 := Nat.sub_lt hk0_pos Nat.one_pos
    have hnot := Nat.find_min h_ex_24 hlt
    have hne : p (T1 + (k0 - 1)) ≠ m.sne := fun h ↦ by
      dsimp only [p] at h
      have hd := m.weightedL1Dist_sne; rw [← h] at hd
      linarith [hnever (T1 + (k0 - 1)) (Nat.le_add_right_of_le hT1), heps0]
    rcases m.mem_quadrants_of_ne (hp_box _) hne with h1 | h2 | h3 | h4
    · exact Or.inl h1
    · exact absurd (Or.inl h2) hnot
    · exact Or.inr h3
    · exact absurd (Or.inr h4) hnot
  · have heq : T1 + (k0 - 1) + 1 = T1 + k0 := by omega
    rw [heq]
    exact hk0_spec

end Part1Jump

end DuopolyMarket

end Papers.arxiv_2305_17567
