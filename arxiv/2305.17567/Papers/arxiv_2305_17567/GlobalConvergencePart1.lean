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
public import Papers.arxiv_2305_17567.GlobalConvergencePart1Jump

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Global Convergence of OPGA — Part 1 (Infinitely Often Entry into $N^1_\epsilon$)

This module formalizes **Part 1** of the proof of
**Theorem 4.1**
and the corresponding neighborhood-entry property in **Remark 4.1** of
Guo, Ying, Lavaei, and Shen (`arXiv:2305.17567v1`, `sec/4_convergence.tex:5-60`,
`appendix/appendix_C.tex:1-320`).

For any $\epsilon_0 > 0$, we construct explicit thresholds $\delta_\eta > 0$ and $\delta_r > 0$
such that whenever the non-increasing, non-summable step-size sequence $\{\eta^t\}$ and reference
price path $\{\mathbf{r}^t\}$ satisfy $\eta^t \le \delta_\eta$ and
$\|\mathbf{r}^t - \mathbf{p}^t\|_2 \le \delta_r$ for all $t \ge T_0$, the OPGA price path
$\{\mathbf{p}^t\}$ must visit the weighted $\ell_1$-neighborhood
$$N^1_{\epsilon_0} = \{\mathbf{p} \in \mathcal{P}^2 \mid \varepsilon(\mathbf{p}) < \epsilon_0\}$$
at some period $t \ge T_0$. Under diminishing step-sizes ($\eta^t \to 0$, $\sum_t \eta^t = \infty$),
this implies $\mathbf{p}^t \in N^1_{\epsilon_0}$ infinitely often.

## Main declarations

- `Papers.arxiv_2305_17567.DuopolyMarket.exists_part1_thresholds`:
  Uniform threshold lemma for Part 1 of Theorem 4.1 and Remark 4.1.
- `Papers.arxiv_2305_17567.DuopolyMarket.frequently_weightedL1Dist_lt`:
  Infinitely-often entry of OPGA prices into $N^1_{\epsilon_0}$ under diminishing step-sizes.

## Source correspondence

- Section 4 (`sec/4_convergence.tex:5-31, 55-60`): Part 1 of Theorem 4.1 and Remark 4.1.
- Appendix C (`appendix/appendix_C.tex:1-320`): Quadrant oscillation and strong induction
  along boundary neighborhoods $\widehat{N}_{\epsilon_1}$.

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2305_17567

namespace DuopolyMarket

section Part1Threshold

variable (m : DuopolyMarket)

private theorem summable_of_descent {eta : ℕ → ℝ} (heta_nonneg : ∀ t, 0 ≤ eta t)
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

private theorem signGrad_ge_lrConst_scenario1
    {eps1 : ℝ} (heps1 : 0 < eps1) (hpmax : 0 < m.pMax)
    {eta : ℕ → ℝ} (heta_nonneg : ∀ s, 0 ≤ eta s)
    {p0 r0 : PriceVec} (hp0 : p0 ∈ m.priceBox) {T1 t : ℕ}
    (hT1_13 : m.InQuad₁ (m.opgaPrice eta p0 r0 T1) ∨
      m.InQuad₃ (m.opgaPrice eta p0 r0 T1))
    (i : Firm)
    (hi_cross : Real.sign (m.sne i - m.opgaPrice eta p0 r0 (T1 + 1) i) ≠
      Real.sign (m.sne i - m.opgaPrice eta p0 r0 T1 i))
    (hi_T1_small : m.coordWeightedDist i (m.opgaPrice eta p0 r0 T1) ≤ eps1 / 4)
    (hi_big : (3 / 4) * eps1 ≤ m.coordWeightedDist i (m.opgaPrice eta p0 r0 t))
    (ho_sign_k : Real.sign (m.sne i.other - m.opgaPrice eta p0 r0 t i.other) =
      Real.sign (m.sne i.other - m.opgaPrice eta p0 r0 T1 i.other))
    (ho_le_k : m.coordWeightedDist i.other (m.opgaPrice eta p0 r0 t) ≤
      m.coordWeightedDist i.other (m.opgaPrice eta p0 r0 T1))
    (hsame_T1 : Real.sign (m.sne i - m.opgaPrice eta p0 r0 t i) =
      Real.sign (m.sne i - m.opgaPrice eta p0 r0 T1 i))
    (hr1 : 2 * m.lrConst * ‖m.opgaRef eta p0 r0 T1 - m.opgaPrice eta p0 r0 T1‖ ≤
      (eps1 / 2) / m.pMax ^ 2)
    (hr2 : 2 * m.lrConst * ‖m.opgaRef eta p0 r0 t - m.opgaPrice eta p0 r0 t‖ ≤
      (eps1 / 2) / m.pMax ^ 2) :
    0 ≤ m.signGrad i (m.opgaPrice eta p0 r0 t) -
      m.lrConst * ‖m.opgaRef eta p0 r0 t - m.opgaPrice eta p0 r0 t‖ := by
  let p : ℕ → PriceVec := m.opgaPrice eta p0 r0
  let r : ℕ → PriceVec := m.opgaRef eta p0 r0
  have hp_box : ∀ s, p s ∈ m.priceBox := m.opgaPrice_mem_priceBox eta hp0
  change m.InQuad₁ (p T1) ∨ m.InQuad₃ (p T1) at hT1_13
  change Real.sign (m.sne i - p (T1 + 1) i) ≠
    Real.sign (m.sne i - p T1 i) at hi_cross
  change m.coordWeightedDist i (p T1) ≤ eps1 / 4 at hi_T1_small
  change (3 / 4) * eps1 ≤ m.coordWeightedDist i (p t) at hi_big
  change Real.sign (m.sne i.other - p t i.other) =
    Real.sign (m.sne i.other - p T1 i.other) at ho_sign_k
  change m.coordWeightedDist i.other (p t) ≤
    m.coordWeightedDist i.other (p T1) at ho_le_k
  change Real.sign (m.sne i - p t i) = Real.sign (m.sne i - p T1 i) at hsame_T1
  change 2 * m.lrConst * ‖r T1 - p T1‖ ≤ (eps1 / 2) / m.pMax ^ 2 at hr1
  change 2 * m.lrConst * ‖r t - p t‖ ≤ (eps1 / 2) / m.pMax ^ 2 at hr2
  change 0 ≤ m.signGrad i (p t) - m.lrConst * ‖r t - p t‖
  have hquad13_t : m.InQuad₁ (p t) ∨ m.InQuad₃ (p t) := by
    rcases hT1_13 with ⟨_, hH1, hL1⟩ | ⟨_, hH1, hL1⟩
    · refine Or.inl ⟨hp_box t, ?_, ?_⟩
      · have hH_s : Real.sign (m.sne .H - p t .H) = -1 := by
          cases i
          · rw [hsame_T1, Real.sign_of_neg (sub_neg.mpr hH1)]
          · simp only [Firm.other_L] at ho_sign_k
            rw [ho_sign_k, Real.sign_of_neg (sub_neg.mpr hH1)]
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq, sub_self, Real.sign_zero] at hH_s; norm_num at hH_s
        · rw [Real.sign_of_pos (sub_pos.mpr hlt)] at hH_s; norm_num at hH_s
      · have hL_s : Real.sign (m.sne .L - p t .L) ≤ 0 := by
          have hL1_s : Real.sign (m.sne .L - p T1 .L) ≤ 0 := by
            rcases eq_or_lt_of_le hL1 with heq | hgt
            · rw [← heq, sub_self, Real.sign_zero]
            · rw [Real.sign_of_neg (sub_neg.mpr hgt)]; norm_num
          cases i
          · simp only [Firm.other_H] at ho_sign_k
            rwa [ho_sign_k]
          · rwa [hsame_T1]
        by_contra hlt; push Not at hlt
        rw [Real.sign_of_pos (sub_pos.mpr hlt)] at hL_s; norm_num at hL_s
    · refine Or.inr ⟨hp_box t, ?_, ?_⟩
      · have hH_s : Real.sign (m.sne .H - p t .H) = 1 := by
          cases i
          · rw [hsame_T1, Real.sign_of_pos (sub_pos.mpr hH1)]
          · simp only [Firm.other_L] at ho_sign_k
            rw [ho_sign_k, Real.sign_of_pos (sub_pos.mpr hH1)]
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with heq | hgt
        · rw [← heq, sub_self, Real.sign_zero] at hH_s; norm_num at hH_s
        · rw [Real.sign_of_neg (sub_neg.mpr hgt)] at hH_s; norm_num at hH_s
      · have hL_s : 0 ≤ Real.sign (m.sne .L - p t .L) := by
          have hL1_s : 0 ≤ Real.sign (m.sne .L - p T1 .L) := by
            rcases eq_or_lt_of_le hL1 with heq | hlt
            · rw [heq, sub_self, Real.sign_zero]
            · rw [Real.sign_of_pos (sub_pos.mpr hlt)]; norm_num
          cases i
          · simp only [Firm.other_H] at ho_sign_k
            rwa [ho_sign_k]
          · rwa [hsame_T1]
        by_contra hgt; push Not at hgt
        rw [Real.sign_of_neg (sub_neg.mpr hgt)] at hL_s; norm_num at hL_s
  set p_mid := updatePriceVec (p t) i.other (p T1 i.other)
  have hpmid_i : p_mid i = p t i := by
    dsimp only [p_mid]
    rw [updatePriceVec_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm (Firm.other_ne i)))]
  have hpmid_box : p_mid ∈ m.priceBox := by
    intro j; rcases Firm.eq_or_eq_other j i with hj | hj
    · rw [hj, hpmid_i]; exact hp_box t i
    · rw [hj]; simpa [p_mid] using hp_box T1 i.other
  have ho_abs_le : |m.sne i.other - p t i.other| ≤
      |m.sne i.other - p T1 i.other| := by
    have hβo : 0 < m.b i.other + m.c i.other := m.beta_pos i.other
    simp only [coordWeightedDist_def] at ho_le_k
    exact (div_le_div_iff_of_pos_right hβo).mp ho_le_k
  have hpmid_quad13 : m.InQuad₁ p_mid ∨ m.InQuad₃ p_mid := by
    rcases hquad13_t with ⟨_, hHt, hLt⟩ | ⟨_, hHt, hLt⟩
    · rcases hT1_13 with ⟨_, hH1, hL1⟩ | ⟨_, hH1, _⟩
      · refine Or.inl ⟨hpmid_box, ?_, ?_⟩
        · cases i <;> simp [p_mid, updatePriceVec_apply, hHt, hH1]
        · cases i <;> simp [p_mid, updatePriceVec_apply, hLt, hL1]
      · exfalso
        cases i
        · simp only [Real.sign_of_neg (sub_neg.mpr hHt),
            Real.sign_of_pos (sub_pos.mpr hH1)] at hsame_T1
          norm_num at hsame_T1
        · simp only [Firm.other_L, Real.sign_of_neg (sub_neg.mpr hHt),
            Real.sign_of_pos (sub_pos.mpr hH1)] at ho_sign_k
          norm_num at ho_sign_k
    · rcases hT1_13 with ⟨_, hH1, _⟩ | ⟨_, hH1, hL1⟩
      · exfalso
        cases i
        · simp only [Real.sign_of_pos (sub_pos.mpr hHt),
            Real.sign_of_neg (sub_neg.mpr hH1)] at hsame_T1
          norm_num at hsame_T1
        · simp only [Firm.other_L, Real.sign_of_pos (sub_pos.mpr hHt),
            Real.sign_of_neg (sub_neg.mpr hH1)] at ho_sign_k
          norm_num at ho_sign_k
      · refine Or.inr ⟨hpmid_box, ?_, ?_⟩
        · cases i <;> simp [p_mid, updatePriceVec_apply, hHt, hH1]
        · cases i <;> simp [p_mid, updatePriceVec_apply, hLt, hL1]
  have hanti_o := m.signGrad_anti_other_of_quad13 i
    hquad13_t hpmid_quad13 hpmid_i.symm
    (by simpa [p_mid] using ho_abs_le)
  have hi_same_prod : 0 < (m.sne i - p T1 i) * (m.sne i - p_mid i) := by
    rw [hpmid_i]
    have hi_ne : m.sne i - p t i ≠ 0 := by
      intro h0
      simp [coordWeightedDist_def, h0] at hi_big
      linarith
    rcases lt_or_gt_of_ne hi_ne with h2 | h2
    · have h1 : m.sne i - p T1 i < 0 := by
        by_contra h1; push Not at h1
        rcases eq_or_lt_of_le h1 with heq | hgt
        · rw [Real.sign_of_neg h2, ← heq, Real.sign_zero] at hsame_T1; norm_num at hsame_T1
        · rw [Real.sign_of_neg h2, Real.sign_of_pos hgt] at hsame_T1; norm_num at hsame_T1
      exact mul_pos_of_neg_of_neg h1 h2
    · have h1 : 0 < m.sne i - p T1 i := by
        by_contra h1; push Not at h1
        rcases eq_or_lt_of_le h1 with heq | hlt
        · rw [Real.sign_of_pos h2, heq, Real.sign_zero] at hsame_T1; norm_num at hsame_T1
        · rw [Real.sign_of_pos h2, Real.sign_of_neg hlt] at hsame_T1; norm_num at hsame_T1
      exact mul_pos h1 h2
  have hβi : 0 < m.b i + m.c i := m.beta_pos i
  have hi_abs_le : |m.sne i - p T1 i| ≤ |m.sne i - p_mid i| := by
    rw [hpmid_i]
    simp only [coordWeightedDist_def] at hi_T1_small hi_big
    rw [div_le_iff₀ hβi] at hi_T1_small
    rw [le_div_iff₀ hβi] at hi_big
    nlinarith
  have hsep := m.signGrad_sub_ge_price_sub_div i (hp_box T1) hpmid_box
    (by simp [p_mid]) hi_same_prod hi_abs_le
  have hdiff_i : (eps1 / 2) / m.pMax ^ 2 ≤
      |p_mid i - p T1 i| / ((m.b i + m.c i) * m.pMax ^ 2) := by
    rw [hpmid_i]
    simp only [coordWeightedDist_def] at hi_T1_small hi_big
    rw [div_le_iff₀ hβi] at hi_T1_small
    rw [le_div_iff₀ hβi] at hi_big
    have habs_diff : (m.b i + m.c i) * (eps1 / 2) ≤ |p t i - p T1 i| := by
      have htri : |m.sne i - p t i| ≤
          |m.sne i - p T1 i| + |p t i - p T1 i| := by
        have heq : m.sne i - p t i =
            (m.sne i - p T1 i) - (p t i - p T1 i) := by ring
        rw [heq]; exact abs_sub _ _
      nlinarith
    have heq : (eps1 / 2) / m.pMax ^ 2 =
        ((m.b i + m.c i) * (eps1 / 2)) / ((m.b i + m.c i) * m.pMax ^ 2) := by
      field_simp [hβi.ne', hpmax.ne']
    rw [heq]
    exact div_le_div_of_nonneg_right habs_diff (by positivity)
  have hT1_lb := m.signGrad_ge_neg_lrConst_of_sign_ne i
    (heta_nonneg T1) (hp_box T1) (by dsimp only [p, r] at hi_cross ⊢; rwa [← opgaPrice_succ])
  linarith

private theorem signGrad_ge_lrConst_axis_L (hsne : m.sne ∈ m.priceBox)
    {eps0 eps1 Meps1 : ℝ} (heps1 : 0 < eps1) (heps1_le_eps0 : eps1 ≤ eps0 / 4)
    (hMeps1_pos : 0 < Meps1)
    (hMeps1 : ∀ q ∈ m.priceBox, eps1 / 2 ≤ m.weightedL1Dist q → Meps1 ≤ m.lyapG q)
    (hpmax : 0 < m.pMax)
    {eta : ℕ → ℝ} (heta_nonneg : ∀ s, 0 ≤ eta s)
    {p0 r0 : PriceVec} (hp0 : p0 ∈ m.priceBox) {T1 t : ℕ}
    (hT1_13 : m.InQuad₁ (m.opgaPrice eta p0 r0 T1) ∨
      m.InQuad₃ (m.opgaPrice eta p0 r0 T1))
    (hT1_24 : m.InQuad₂ (m.opgaPrice eta p0 r0 (T1 + 1)) ∨
      m.InQuad₄ (m.opgaPrice eta p0 r0 (T1 + 1)))
    (heq1 : m.opgaPrice eta p0 r0 T1 .L = m.sne .L)
    (hi_cross : Real.sign (m.sne .L - m.opgaPrice eta p0 r0 (T1 + 1) .L) ≠
      Real.sign (m.sne .L - m.opgaPrice eta p0 r0 T1 .L))
    (ho_same : Real.sign (m.sne Firm.L.other - m.opgaPrice eta p0 r0 (T1 + 1) Firm.L.other) =
      Real.sign (m.sne Firm.L.other - m.opgaPrice eta p0 r0 T1 Firm.L.other))
    (hi_k : m.coordWeightedDist .L (m.opgaPrice eta p0 r0 t) < eps1)
    (hi_big : (3 / 4) * eps1 ≤ m.coordWeightedDist .L (m.opgaPrice eta p0 r0 t))
    (ho_sign_k : Real.sign (m.sne Firm.L.other - m.opgaPrice eta p0 r0 t Firm.L.other) =
      Real.sign (m.sne Firm.L.other - m.opgaPrice eta p0 r0 T1 Firm.L.other))
    (ho_le_k : m.coordWeightedDist Firm.L.other (m.opgaPrice eta p0 r0 t) ≤
      m.coordWeightedDist Firm.L.other (m.opgaPrice eta p0 r0 T1))
    (htot_t : eps0 ≤ m.weightedL1Dist (m.opgaPrice eta p0 r0 t))
    (hr_Meps1 : m.lrConst * ‖m.opgaRef eta p0 r0 t - m.opgaPrice eta p0 r0 t‖ ≤ Meps1 / 2)
    (hr1 : 2 * m.lrConst * ‖m.opgaRef eta p0 r0 T1 - m.opgaPrice eta p0 r0 T1‖ ≤
      (eps1 / 2) / m.pMax ^ 2)
    (hr2 : 2 * m.lrConst * ‖m.opgaRef eta p0 r0 t - m.opgaPrice eta p0 r0 t‖ ≤
      (eps1 / 2) / m.pMax ^ 2) :
    0 ≤ m.signGrad .L (m.opgaPrice eta p0 r0 t) -
      m.lrConst * ‖m.opgaRef eta p0 r0 t - m.opgaPrice eta p0 r0 t‖ := by
  let p : ℕ → PriceVec := m.opgaPrice eta p0 r0
  let r : ℕ → PriceVec := m.opgaRef eta p0 r0
  have hp_box : ∀ s, p s ∈ m.priceBox := m.opgaPrice_mem_priceBox eta hp0
  change m.InQuad₁ (p T1) ∨ m.InQuad₃ (p T1) at hT1_13
  change m.InQuad₂ (p (T1 + 1)) ∨ m.InQuad₄ (p (T1 + 1)) at hT1_24
  change p T1 .L = m.sne .L at heq1
  change Real.sign (m.sne .L - p (T1 + 1) .L) ≠
    Real.sign (m.sne .L - p T1 .L) at hi_cross
  change Real.sign (m.sne Firm.L.other - p (T1 + 1) Firm.L.other) =
    Real.sign (m.sne Firm.L.other - p T1 Firm.L.other) at ho_same
  change m.coordWeightedDist .L (p t) < eps1 at hi_k
  change (3 / 4) * eps1 ≤ m.coordWeightedDist .L (p t) at hi_big
  change Real.sign (m.sne Firm.L.other - p t Firm.L.other) =
    Real.sign (m.sne Firm.L.other - p T1 Firm.L.other) at ho_sign_k
  change m.coordWeightedDist Firm.L.other (p t) ≤
    m.coordWeightedDist Firm.L.other (p T1) at ho_le_k
  change eps0 ≤ m.weightedL1Dist (p t) at htot_t
  change m.lrConst * ‖r t - p t‖ ≤ Meps1 / 2 at hr_Meps1
  change 2 * m.lrConst * ‖r T1 - p T1‖ ≤ (eps1 / 2) / m.pMax ^ 2 at hr1
  change 2 * m.lrConst * ‖r t - p t‖ ≤ (eps1 / 2) / m.pMax ^ 2 at hr2
  change 0 ≤ m.signGrad .L (p t) - m.lrConst * ‖r t - p t‖
  have hβL : 0 < m.b .L + m.c .L := m.beta_pos .L
  have hL_ne_t : m.sne .L - p t .L ≠ 0 := by
    intro h0; simp [coordWeightedDist_def, h0] at hi_big; linarith
  set p_mid := updatePriceVec (p t) .H (p T1 .H)
  have hpmid_L : p_mid .L = p t .L := by
    simp [p_mid, updatePriceVec_apply]
  have hpmid_box : p_mid ∈ m.priceBox := by
    intro j; cases j
    · simpa [p_mid] using hp_box T1 .H
    · rw [hpmid_L]; exact hp_box t .L
  have ho_abs_le : |m.sne .H - p t .H| ≤ |m.sne .H - p T1 .H| := by
    have hβH : 0 < m.b .H + m.c .H := m.beta_pos .H
    have ho' := ho_le_k
    simp only [Firm.other_L, coordWeightedDist_def] at ho'
    exact (div_le_div_iff_of_pos_right hβH).mp ho'
  have hL1_ne : p (T1 + 1) .L ≠ m.sne .L := by
    intro h0
    apply hi_cross
    rw [h0, heq1]
  rcases lt_or_gt_of_ne hL_ne_t with hL_gt | hL_lt
  · rcases lt_trichotomy (p t .H) (m.sne .H) with hH_lt | hH_eq | hH_gt
    · set pb := updatePriceVec (p t) .H (m.sne .H)
      have hpb_L : pb .L = p t .L := by simp [pb, updatePriceVec_apply]
      have hpb_box : pb ∈ m.priceBox := by
        intro j; cases j
        · simpa [pb] using hsne .H
        · rw [hpb_L]; exact hp_box t .L
      have hmono_o : m.signGrad .L pb ≤ m.signGrad .L (p t) := by
        rw [signGrad_def, signGrad_def, hpb_L, Real.sign_of_neg hL_gt]
        have hmon := m.scaledGrad_self_strictMono_other .L
          (p := p t) (q := pb) hpb_L.symm (by simp [pb, hH_lt])
        linarith
      have hlyap_pb : m.lyapG pb = m.signGrad .L pb := by
        rw [m.lyapG_eq_self_add_other .L pb]
        simp [signGrad_def, pb]
      have hdist_pb : eps1 / 2 ≤ m.weightedL1Dist pb := by
        rw [m.weightedL1Dist_eq_self_add_other .L]
        simp only [pb, hpb_L, Firm.other_L, coordWeightedDist_def,
          updatePriceVec_self, sub_self, abs_zero, zero_div, add_zero] at hi_big ⊢
        linarith
      have hMe1 := hMeps1 pb hpb_box hdist_pb
      have hr := hr_Meps1
      linarith
    · exfalso
      have htot := htot_t
      rw [m.weightedL1Dist_eq_self_add_other .L] at htot
      simp only [Firm.other_L, coordWeightedDist_def, hH_eq, sub_self,
        abs_zero, zero_div, add_zero] at htot hi_k
      linarith [heps1_le_eps0]
    · have hquad13_t : m.InQuad₁ (p t) ∨ m.InQuad₃ (p t) :=
        Or.inl ⟨hp_box t, hH_gt, (sub_neg.mp hL_gt).le⟩
      have hH1_gt : m.sne .H < p T1 .H := by
        rcases hT1_13 with ⟨_, hH1, _⟩ | ⟨_, hH1, _⟩
        · exact hH1
        · exfalso
          have ho' := ho_sign_k
          simp only [Firm.other_L, Real.sign_of_neg (sub_neg.mpr hH_gt),
            Real.sign_of_pos (sub_pos.mpr hH1)] at ho'
          norm_num at ho'
      have hpmid_quad13 : m.InQuad₁ p_mid ∨ m.InQuad₃ p_mid :=
        Or.inl ⟨hpmid_box, by simp [p_mid, hH1_gt],
          by rw [hpmid_L]; exact (sub_neg.mp hL_gt).le⟩
      have hanti_o := m.signGrad_anti_other_of_quad13 .L
        hquad13_t hpmid_quad13 hpmid_L.symm
        (by simpa [p_mid, Firm.other_L] using ho_abs_le)
      have hL_sub_ge :
          (m.b .L + m.c .L) * ((3 / 4) * eps1) ≤ p t .L - m.sne .L := by
        have hb := hi_big
        simp only [coordWeightedDist_def] at hb
        rw [le_div_iff₀ hβL, abs_of_neg hL_gt] at hb
        linarith
      set q_mid := updatePriceVec p_mid .L
        (m.sne .L + (m.b .L + m.c .L) * (eps1 / 4))
      have hqmid_H : q_mid .H = p T1 .H := by
        simp [q_mid, p_mid, updatePriceVec_apply]
      have hqmid_box : q_mid ∈ m.priceBox := by
        intro j; cases j
        · rw [hqmid_H]; exact hp_box T1 .H
        · constructor
          · simp only [q_mid, updatePriceVec_self]
            have := (hsne .L).1
            have : 0 ≤ (m.b .L + m.c .L) * (eps1 / 4) := by positivity
            linarith
          · simp only [q_mid, updatePriceVec_self]
            have := (hp_box t .L).2
            have : 0 ≤ (m.b .L + m.c .L) * (eps1 / 2) := by positivity
            linarith
      have hq_gt : m.sne .L < q_mid .L := by
        simp only [q_mid, updatePriceVec_self, lt_add_iff_pos_right]; positivity
      have hq_lt_p : q_mid .L < p_mid .L := by
        rw [hpmid_L]; simp [q_mid]; linarith [mul_pos hβL heps1]
      have hsame_q : 0 < (m.sne .L - q_mid .L) * (m.sne .L - p_mid .L) :=
        mul_pos_of_neg_of_neg (sub_neg.mpr hq_gt) (by rw [hpmid_L]; exact hL_gt)
      have habs_q : |m.sne .L - q_mid .L| ≤ |m.sne .L - p_mid .L| := by
        rw [abs_of_neg (sub_neg.mpr hq_gt),
          abs_of_neg (by rw [hpmid_L]; exact hL_gt)]
        linarith
      have hsep := m.signGrad_sub_ge_price_sub_div .L hqmid_box hpmid_box
        (by simp [q_mid, p_mid, updatePriceVec_apply]) hsame_q habs_q
      have hdiff_q : (eps1 / 2) / m.pMax ^ 2 ≤
          |p_mid .L - q_mid .L| / ((m.b .L + m.c .L) * m.pMax ^ 2) := by
        have habs_diff : (m.b .L + m.c .L) * (eps1 / 2) ≤ |p_mid .L - q_mid .L| := by
          rw [abs_of_pos (sub_pos.mpr hq_lt_p), hpmid_L]
          simp [q_mid]; linarith
        have heq : (eps1 / 2) / m.pMax ^ 2 =
            ((m.b .L + m.c .L) * (eps1 / 2)) / ((m.b .L + m.c .L) * m.pMax ^ 2) := by
          field_simp [hβL.ne', hpmax.ne']
        rw [heq]
        exact div_le_div_of_nonneg_right habs_diff (by positivity)
      have hgrad_q : -m.scaledGrad .L (p T1) (p T1) ≤ m.signGrad .L q_mid := by
        simp only [signGrad_def, Real.sign_of_neg (sub_neg.mpr hq_gt), neg_one_mul]
        have hanti := m.scaledGrad_self_strictAnti_self .L
          (p := p T1) (q := q_mid)
          (m.coord_pos_of_mem_priceBox (hp_box T1) .L)
          (by simp [Firm.other_L, hqmid_H]) (by rwa [heq1])
        linarith
      have hT1_grad :
          m.scaledGrad .L (p T1) (p T1) ≤ m.lrConst * ‖r T1 - p T1‖ := by
        have hT1_lt : p (T1 + 1) .L < p T1 .L := by
          rcases lt_or_gt_of_ne hL1_ne with h1 | h1
          · rwa [heq1]
          · exfalso
            rcases hT1_24 with ⟨_, hH2, _⟩ | ⟨_, _, hL4⟩
            · rcases hT1_13 with ⟨_, hH1, _⟩ | ⟨_, hH1, _⟩
              · have ho' := ho_same
                simp only [Firm.other_L] at ho'
                rw [Real.sign_of_neg (sub_neg.mpr hH1)] at ho'
                rcases eq_or_lt_of_le hH2 with heqH | hltH
                · rw [heqH, sub_self, Real.sign_zero] at ho'; norm_num at ho'
                · rw [Real.sign_of_pos (sub_pos.mpr hltH)] at ho'; norm_num at ho'
              · linarith
            · linarith
        have hstep : m.scaledGrad .L (p T1) (r T1) ≤ 0 := by
          by_contra hpos_g; push Not at hpos_g
          have hproj_ge : p T1 .L ≤ p (T1 + 1) .L := by
            dsimp only [p, r]
            rw [opgaPrice_succ, opgaNextPrice_apply]
            set z := p T1 .L +
              eta T1 * ((m.b .L + m.c .L) * m.scaledGrad .L (p T1) (r T1))
            have hle_sum : p T1 .L ≤ z := by
              have : 0 ≤
                  eta T1 * ((m.b .L + m.c .L) * m.scaledGrad .L (p T1) (r T1)) :=
                mul_nonneg (heta_nonneg T1) (mul_nonneg hβL.le hpos_g.le)
              dsimp only [z]; linarith
            rcases le_total z m.pMax with hz | hz
            · rw [m.projPrice_of_mem ⟨(hp_box T1 .L).1.trans hle_sum, hz⟩]
              exact hle_sum
            · rw [m.projPrice_of_right_le hz]
              exact (hp_box T1 .L).2
          linarith
        have hlip := (abs_le.mp (m.abs_scaledGrad_sub_scaledGrad_ref_le .L
          (p T1) (p T1) (r T1))).2
        rw [norm_sub_rev] at hlip
        linarith
      linarith
  · rcases lt_trichotomy (p t .H) (m.sne .H) with hH_lt | hH_eq | hH_gt
    · have hquad13_t : m.InQuad₁ (p t) ∨ m.InQuad₃ (p t) :=
        Or.inr ⟨hp_box t, hH_lt, (sub_pos.mp hL_lt).le⟩
      have hH1_lt : p T1 .H < m.sne .H := by
        rcases hT1_13 with ⟨_, hH1, _⟩ | ⟨_, hH1, _⟩
        · exfalso
          have ho' := ho_sign_k
          simp only [Firm.other_L, Real.sign_of_pos (sub_pos.mpr hH_lt),
            Real.sign_of_neg (sub_neg.mpr hH1)] at ho'
          norm_num at ho'
        · exact hH1
      have hpmid_quad13 : m.InQuad₁ p_mid ∨ m.InQuad₃ p_mid :=
        Or.inr ⟨hpmid_box, by simp [p_mid, hH1_lt],
          by rw [hpmid_L]; exact (sub_pos.mp hL_lt).le⟩
      have hanti_o := m.signGrad_anti_other_of_quad13 .L
        hquad13_t hpmid_quad13 hpmid_L.symm
        (by simpa [p_mid, Firm.other_L] using ho_abs_le)
      have hL_sub_ge :
          (m.b .L + m.c .L) * ((3 / 4) * eps1) ≤ m.sne .L - p t .L := by
        have hb := hi_big
        simp only [coordWeightedDist_def] at hb
        rw [le_div_iff₀ hβL, abs_of_pos hL_lt] at hb
        linarith
      set q_mid := updatePriceVec p_mid .L
        (m.sne .L - (m.b .L + m.c .L) * (eps1 / 4))
      have hqmid_H : q_mid .H = p T1 .H := by
        simp [q_mid, p_mid, updatePriceVec_apply]
      have hqmid_box : q_mid ∈ m.priceBox := by
        intro j; cases j
        · rw [hqmid_H]; exact hp_box T1 .H
        · constructor
          · simp only [q_mid, updatePriceVec_self]
            have := (hp_box t .L).1
            have : 0 ≤ (m.b .L + m.c .L) * (eps1 / 2) := by positivity
            linarith
          · simp only [q_mid, updatePriceVec_self]
            have := (hsne .L).2
            have : 0 ≤ (m.b .L + m.c .L) * (eps1 / 4) := by positivity
            linarith
      have hq_lt : q_mid .L < m.sne .L := by
        simp only [q_mid, updatePriceVec_self, sub_lt_self_iff]; positivity
      have hp_lt_q : p_mid .L < q_mid .L := by
        rw [hpmid_L]; simp [q_mid]; linarith [mul_pos hβL heps1]
      have hsame_q : 0 < (m.sne .L - q_mid .L) * (m.sne .L - p_mid .L) :=
        mul_pos (sub_pos.mpr hq_lt) (by rw [hpmid_L]; exact hL_lt)
      have habs_q : |m.sne .L - q_mid .L| ≤ |m.sne .L - p_mid .L| := by
        rw [abs_of_pos (sub_pos.mpr hq_lt),
          abs_of_pos (by rw [hpmid_L]; exact hL_lt)]
        linarith
      have hsep := m.signGrad_sub_ge_price_sub_div .L hqmid_box hpmid_box
        (by simp [q_mid, p_mid, updatePriceVec_apply]) hsame_q habs_q
      have hdiff_q : (eps1 / 2) / m.pMax ^ 2 ≤
          |p_mid .L - q_mid .L| / ((m.b .L + m.c .L) * m.pMax ^ 2) := by
        have habs_diff : (m.b .L + m.c .L) * (eps1 / 2) ≤ |p_mid .L - q_mid .L| := by
          rw [abs_of_neg (sub_neg.mpr hp_lt_q), hpmid_L]
          simp [q_mid]; linarith
        have heq : (eps1 / 2) / m.pMax ^ 2 =
            ((m.b .L + m.c .L) * (eps1 / 2)) / ((m.b .L + m.c .L) * m.pMax ^ 2) := by
          field_simp [hβL.ne', hpmax.ne']
        rw [heq]
        exact div_le_div_of_nonneg_right habs_diff (by positivity)
      have hgrad_q : m.scaledGrad .L (p T1) (p T1) ≤ m.signGrad .L q_mid := by
        simp only [signGrad_def, Real.sign_of_pos (sub_pos.mpr hq_lt), one_mul]
        have hanti := m.scaledGrad_self_strictAnti_self .L
          (p := q_mid) (q := p T1)
          (m.coord_pos_of_mem_priceBox hqmid_box .L)
          (by simp [Firm.other_L, hqmid_H]) (by rwa [heq1])
        linarith
      have hT1_grad :
          -m.lrConst * ‖r T1 - p T1‖ ≤ m.scaledGrad .L (p T1) (p T1) := by
        have hT1_gt : p T1 .L < p (T1 + 1) .L := by
          rcases lt_or_gt_of_ne hL1_ne with h1 | h1
          · exfalso
            rcases hT1_24 with ⟨_, _, hL2⟩ | ⟨_, hH4, _⟩
            · linarith
            · rcases hT1_13 with ⟨_, hH1, _⟩ | ⟨_, hH1, _⟩
              · linarith
              · have ho' := ho_same
                simp only [Firm.other_L] at ho'
                rw [Real.sign_of_pos (sub_pos.mpr hH1)] at ho'
                rcases eq_or_lt_of_le hH4 with heqH | hgtH
                · rw [heqH, sub_self, Real.sign_zero] at ho'; norm_num at ho'
                · rw [Real.sign_of_neg (sub_neg.mpr hgtH)] at ho'; norm_num at ho'
          · rwa [heq1]
        have hstep : 0 ≤ m.scaledGrad .L (p T1) (r T1) := by
          by_contra hneg_g; push Not at hneg_g
          have hproj_le : p (T1 + 1) .L ≤ p T1 .L := by
            dsimp only [p, r]
            rw [opgaPrice_succ, opgaNextPrice_apply]
            set z := p T1 .L +
              eta T1 * ((m.b .L + m.c .L) * m.scaledGrad .L (p T1) (r T1))
            have hle_sum : z ≤ p T1 .L := by
              have : eta T1 *
                  ((m.b .L + m.c .L) * m.scaledGrad .L (p T1) (r T1)) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos
                  (heta_nonneg T1) (mul_nonpos_of_nonneg_of_nonpos hβL.le hneg_g.le)
              dsimp only [z]; linarith
            rcases le_total z m.pMin with hz | hz
            · rw [m.projPrice_of_le_left hz]
              exact (hp_box T1 .L).1
            · rw [m.projPrice_of_mem ⟨hz, hle_sum.trans (hp_box T1 .L).2⟩]
              exact hle_sum
          linarith
        have hlip := (abs_le.mp (m.abs_scaledGrad_sub_scaledGrad_ref_le .L
          (p T1) (p T1) (r T1))).1
        rw [norm_sub_rev] at hlip
        linarith
      linarith
    · exfalso
      have htot := htot_t
      rw [m.weightedL1Dist_eq_self_add_other .L] at htot
      simp only [Firm.other_L, coordWeightedDist_def, hH_eq, sub_self,
        abs_zero, zero_div, add_zero] at htot hi_k
      linarith [heps1_le_eps0]
    · set pb := updatePriceVec (p t) .H (m.sne .H)
      have hpb_L : pb .L = p t .L := by simp [pb, updatePriceVec_apply]
      have hpb_box : pb ∈ m.priceBox := by
        intro j; cases j
        · simpa [pb] using hsne .H
        · rw [hpb_L]; exact hp_box t .L
      have hmono_o : m.signGrad .L pb ≤ m.signGrad .L (p t) := by
        rw [signGrad_def, signGrad_def, hpb_L, Real.sign_of_pos hL_lt]
        have hmon := m.scaledGrad_self_strictMono_other .L
          (p := pb) (q := p t) hpb_L (by simp [pb, hH_gt])
        linarith
      have hlyap_pb : m.lyapG pb = m.signGrad .L pb := by
        rw [m.lyapG_eq_self_add_other .L pb]
        simp [signGrad_def, pb]
      have hdist_pb : eps1 / 2 ≤ m.weightedL1Dist pb := by
        rw [m.weightedL1Dist_eq_self_add_other .L]
        simp only [pb, hpb_L, Firm.other_L, coordWeightedDist_def,
          updatePriceVec_self, sub_self, abs_zero, zero_div, add_zero] at hi_big ⊢
        linarith
      have hMe1 := hMeps1 pb hpb_box hdist_pb
      have hr := hr_Meps1
      linarith

private theorem signGrad_ge_lrConst_nonaxis_scenario2 (hsne : m.sne ∈ m.priceBox)
    {eps0 eps1 Meps1 : ℝ} (heps1 : 0 < eps1) (heps1_le_eps0 : eps1 ≤ eps0 / 4)
    (hMeps1_pos : 0 < Meps1)
    (hMeps1 : ∀ q ∈ m.priceBox, eps1 / 2 ≤ m.weightedL1Dist q → Meps1 ≤ m.lyapG q)
    {eta : ℕ → ℝ} {p0 r0 : PriceVec} (hp0 : p0 ∈ m.priceBox) {T1 t : ℕ}
    (hT1_13 : m.InQuad₁ (m.opgaPrice eta p0 r0 T1) ∨
      m.InQuad₃ (m.opgaPrice eta p0 r0 T1))
    (i : Firm)
    (haxis_L : ¬ (i = .L ∧ m.opgaPrice eta p0 r0 T1 .L = m.sne .L))
    (hsame_T1 : Real.sign (m.sne i - m.opgaPrice eta p0 r0 t i) ≠
      Real.sign (m.sne i - m.opgaPrice eta p0 r0 T1 i))
    (hi_k : m.coordWeightedDist i (m.opgaPrice eta p0 r0 t) < eps1)
    (hi_big : (3 / 4) * eps1 ≤ m.coordWeightedDist i (m.opgaPrice eta p0 r0 t))
    (ho_sign_k : Real.sign (m.sne i.other - m.opgaPrice eta p0 r0 t i.other) =
      Real.sign (m.sne i.other - m.opgaPrice eta p0 r0 T1 i.other))
    (htot_t : eps0 ≤ m.weightedL1Dist (m.opgaPrice eta p0 r0 t))
    (hr_Meps1 : m.lrConst * ‖m.opgaRef eta p0 r0 t - m.opgaPrice eta p0 r0 t‖ ≤ Meps1 / 2) :
    0 ≤ m.signGrad i (m.opgaPrice eta p0 r0 t) -
      m.lrConst * ‖m.opgaRef eta p0 r0 t - m.opgaPrice eta p0 r0 t‖ := by
  let p : ℕ → PriceVec := m.opgaPrice eta p0 r0
  let r : ℕ → PriceVec := m.opgaRef eta p0 r0
  have hp_box : ∀ s, p s ∈ m.priceBox := m.opgaPrice_mem_priceBox eta hp0
  change m.InQuad₁ (p T1) ∨ m.InQuad₃ (p T1) at hT1_13
  change ¬ (i = .L ∧ p T1 .L = m.sne .L) at haxis_L
  change Real.sign (m.sne i - p t i) ≠ Real.sign (m.sne i - p T1 i) at hsame_T1
  change m.coordWeightedDist i (p t) < eps1 at hi_k
  change (3 / 4) * eps1 ≤ m.coordWeightedDist i (p t) at hi_big
  change Real.sign (m.sne i.other - p t i.other) =
    Real.sign (m.sne i.other - p T1 i.other) at ho_sign_k
  change eps0 ≤ m.weightedL1Dist (p t) at htot_t
  change m.lrConst * ‖r t - p t‖ ≤ Meps1 / 2 at hr_Meps1
  change 0 ≤ m.signGrad i (p t) - m.lrConst * ‖r t - p t‖
  have hquad24_t : m.InQuad₂ (p t) ∨ m.InQuad₄ (p t) := by
    rcases hT1_13 with ⟨_, hH1, hL1⟩ | ⟨_, hH1, hL1⟩
    · cases i
      · have hH_lt : p t .H < m.sne .H := by
          by_contra hle; push Not at hle
          rcases eq_or_lt_of_le hle with heq | hgt
          · simp [coordWeightedDist_def, ← heq] at hi_big; linarith
          · exact hsame_T1 ((Real.sign_of_neg (sub_neg.mpr hgt)).trans
              (Real.sign_of_neg (sub_neg.mpr hH1)).symm)
        have hL_gt : m.sne .L < p t .L := by
          have hL1_s : Real.sign (m.sne .L - p T1 .L) ≤ 0 := by
            rcases eq_or_lt_of_le hL1 with heq | hgt
            · rw [← heq, sub_self, Real.sign_zero]
            · rw [Real.sign_of_neg (sub_neg.mpr hgt)]; norm_num
          have ho' := ho_sign_k
          simp only [Firm.other_H] at ho'
          rw [← ho'] at hL1_s
          by_contra hle; push Not at hle
          rcases eq_or_lt_of_le hle with heq | hlt
          · have htot := htot_t
            rw [m.weightedL1Dist_eq_self_add_other .H] at htot
            simp only [Firm.other_H, coordWeightedDist_def, ← heq, sub_self,
              abs_zero, zero_div, add_zero] at htot hi_k
            linarith [heps1_le_eps0]
          · rw [Real.sign_of_pos (sub_pos.mpr hlt)] at hL1_s; norm_num at hL1_s
        exact Or.inl ⟨hp_box t, hH_lt.le, hL_gt⟩
      · have hL_ne_T1 : p T1 .L ≠ m.sne .L := fun h ↦ haxis_L ⟨rfl, h⟩
        have hgt1 : m.sne .L < p T1 .L := lt_of_le_of_ne hL1 (Ne.symm hL_ne_T1)
        have hL_lt : p t .L < m.sne .L := by
          by_contra hle; push Not at hle
          rcases eq_or_lt_of_le hle with heq | hgt
          · simp [coordWeightedDist_def, ← heq] at hi_big; linarith
          · exact hsame_T1 ((Real.sign_of_neg (sub_neg.mpr hgt)).trans
              (Real.sign_of_neg (sub_neg.mpr hgt1)).symm)
        have hH_gt : m.sne .H < p t .H := by
          have hHs : Real.sign (m.sne .H - p t .H) = -1 := by
            have ho' := ho_sign_k
            simp only [Firm.other_L] at ho'
            rw [ho', Real.sign_of_neg (sub_neg.mpr hH1)]
          by_contra hle; push Not at hle
          rcases eq_or_lt_of_le hle with heq | hlt
          · rw [heq, sub_self, Real.sign_zero] at hHs; norm_num at hHs
          · rw [Real.sign_of_pos (sub_pos.mpr hlt)] at hHs; norm_num at hHs
        exact Or.inr ⟨hp_box t, hH_gt.le, hL_lt⟩
    · cases i
      · have hH_gt : m.sne .H < p t .H := by
          by_contra hle; push Not at hle
          rcases eq_or_lt_of_le hle with heq | hlt
          · simp [coordWeightedDist_def, ← heq] at hi_big; linarith
          · exact hsame_T1 ((Real.sign_of_pos (sub_pos.mpr hlt)).trans
              (Real.sign_of_pos (sub_pos.mpr hH1)).symm)
        have hL_lt : p t .L < m.sne .L := by
          have hL1_s : 0 ≤ Real.sign (m.sne .L - p T1 .L) := by
            rcases eq_or_lt_of_le hL1 with heq | hlt
            · rw [heq, sub_self, Real.sign_zero]
            · rw [Real.sign_of_pos (sub_pos.mpr hlt)]; norm_num
          have ho' := ho_sign_k
          simp only [Firm.other_H] at ho'
          rw [← ho'] at hL1_s
          by_contra hle; push Not at hle
          rcases eq_or_lt_of_le hle with heq | hgt
          · have htot := htot_t
            rw [m.weightedL1Dist_eq_self_add_other .H] at htot
            simp only [Firm.other_H, coordWeightedDist_def, heq, sub_self,
              abs_zero, zero_div, add_zero] at htot hi_k
            linarith [heps1_le_eps0]
          · rw [Real.sign_of_neg (sub_neg.mpr hgt)] at hL1_s; norm_num at hL1_s
        exact Or.inr ⟨hp_box t, hH_gt.le, hL_lt⟩
      · have hL_ne_T1 : p T1 .L ≠ m.sne .L := fun h ↦ haxis_L ⟨rfl, h⟩
        have hlt1 : p T1 .L < m.sne .L := lt_of_le_of_ne hL1 hL_ne_T1
        have hL_gt : m.sne .L < p t .L := by
          by_contra hle; push Not at hle
          rcases eq_or_lt_of_le hle with heq | hlt
          · simp [coordWeightedDist_def, ← heq] at hi_big; linarith
          · exact hsame_T1 ((Real.sign_of_pos (sub_pos.mpr hlt)).trans
              (Real.sign_of_pos (sub_pos.mpr hlt1)).symm)
        have hH_lt : p t .H < m.sne .H := by
          have hHs : Real.sign (m.sne .H - p t .H) = 1 := by
            have hHs' := ho_sign_k
            simp only [Firm.other_L] at hHs'
            rw [hHs', Real.sign_of_pos (sub_pos.mpr hH1)]
          by_contra hle; push Not at hle
          rcases eq_or_lt_of_le hle with heq | hgt
          · rw [heq, sub_self, Real.sign_zero] at hHs; norm_num at hHs
          · rw [Real.sign_of_neg (sub_neg.mpr hgt)] at hHs; norm_num at hHs
        exact Or.inl ⟨hp_box t, hH_lt.le, hL_gt⟩
  set pb := updatePriceVec (p t) i.other (m.sne i.other)
  have hpb_i : pb i = p t i := by
    dsimp only [pb]
    rw [updatePriceVec_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm (Firm.other_ne i)))]
  have hpb_box : pb ∈ m.priceBox := by
    intro j; rcases Firm.eq_or_eq_other j i with hj | hj
    · rw [hj, hpb_i]; exact hp_box t i
    · rw [hj]; simpa [pb] using hsne i.other
  have hmono_o : m.signGrad i pb ≤ m.signGrad i (p t) := by
    rw [signGrad_def, signGrad_def, hpb_i]
    have hi_ne : p t i ≠ m.sne i := by
      intro h0; simp [coordWeightedDist_def, h0] at hi_big; linarith
    rcases hquad24_t with ⟨_, hHt, hLt⟩ | ⟨_, hHt, hLt⟩
    · cases i
      · have hHlt : p t .H < m.sne .H := lt_of_le_of_ne hHt hi_ne
        rw [Real.sign_of_pos (sub_pos.mpr hHlt)]
        have hmon := m.scaledGrad_self_strictMono_other .H
          (p := pb) (q := p t) hpb_i (by simp [pb, hLt])
        linarith
      · rw [Real.sign_of_neg (sub_neg.mpr hLt)]
        rcases eq_or_lt_of_le hHt with hHeq | hHlt
        · have hpq : p t = pb := by
            ext j; cases j
            · simp [pb, hHeq]
            · exact hpb_i.symm
          rw [hpq]
        · have hmon := m.scaledGrad_self_strictMono_other .L
            (p := p t) (q := pb) hpb_i.symm (by simp [pb, hHlt])
          linarith
    · cases i
      · have hHgt : m.sne .H < p t .H := lt_of_le_of_ne hHt (Ne.symm hi_ne)
        rw [Real.sign_of_neg (sub_neg.mpr hHgt)]
        have hmon := m.scaledGrad_self_strictMono_other .H
          (p := p t) (q := pb) hpb_i.symm (by simp [pb, hLt])
        linarith
      · rw [Real.sign_of_pos (sub_pos.mpr hLt)]
        rcases eq_or_lt_of_le hHt with hHeq | hHgt
        · have hpq : pb = p t := by
            ext j; cases j
            · simp [pb, hHeq]
            · exact hpb_i
          rw [hpq]
        · have hmon := m.scaledGrad_self_strictMono_other .L
            (p := pb) (q := p t) hpb_i (by simp [pb, hHgt])
          linarith
  have hlyap_pb : m.lyapG pb = m.signGrad i pb := by
    rw [m.lyapG_eq_self_add_other i pb]
    simp [signGrad_def, pb]
  have hdist_pb : eps1 / 2 ≤ m.weightedL1Dist pb := by
    rw [m.weightedL1Dist_eq_self_add_other i]
    simp only [pb, hpb_i, coordWeightedDist_def,
      updatePriceVec_self, sub_self, abs_zero, zero_div, add_zero] at hi_big ⊢
    linarith
  have hMe1 := hMeps1 pb hpb_box hdist_pb
  have hr := hr_Meps1
  linarith

private theorem part1_post_jump_contradiction (hsne : m.sne ∈ m.priceBox)
    {eps0 : ℝ}
    {Mhalf : ℝ} (hMhalf_pos : 0 < Mhalf)
    (hMhalf : ∀ p ∈ m.priceBox, eps0 / 2 ≤ m.weightedL1Dist p → Mhalf ≤ m.lyapG p)
    {K_cross : ℝ} (hK_pos : 0 < K_cross)
    {eps1 : ℝ} (heps1 : 0 < eps1)
    (hK_def : K_cross = m.b .H * (m.b .H + m.c .H) + m.b .L * (m.b .L + m.c .L))
    (heps1_le_eps0 : eps1 ≤ eps0 / 4)
    (heps1_le_Mhalf : eps1 ≤ Mhalf / K_cross)
    {Meps1 : ℝ} (hMeps1_pos : 0 < Meps1)
    (hMeps1 : ∀ p ∈ m.priceBox, eps1 / 2 ≤ m.weightedL1Dist p → Meps1 ≤ m.lyapG p)
    (hpmax : 0 < m.pMax)
    {eta : ℕ → ℝ} (heta_nonneg : ∀ t, 0 ≤ eta t) (heta_div : ¬ Summable eta)
    (T0 : ℕ) (p0 r0 : PriceVec)
    (hp0 : p0 ∈ m.priceBox)
    (heta_le_eps0 : ∀ t ≥ T0, eta t * m.mgBound ≤ eps0 / 4)
    (heta_le_eps1 : ∀ t ≥ T0, eta t * m.mgBound ≤ eps1 / 4)
    (hr_le_Mhalf : ∀ t ≥ T0,
      m.lrConst * ‖m.opgaRef eta p0 r0 t - m.opgaPrice eta p0 r0 t‖ ≤ Mhalf / 4)
    (hr_le_Meps1 : ∀ t ≥ T0,
      m.lrConst * ‖m.opgaRef eta p0 r0 t - m.opgaPrice eta p0 r0 t‖ ≤ Meps1 / 2)
    (hr_le_pmax : ∀ t ≥ T0,
      2 * m.lrConst * ‖m.opgaRef eta p0 r0 t - m.opgaPrice eta p0 r0 t‖ ≤ (eps1 / 2) / m.pMax ^ 2)
    (hnever : ∀ t ≥ T0, eps0 ≤ m.weightedL1Dist (m.opgaPrice eta p0 r0 t))
    (h_jump_13_to_24 : ∃ T1 ≥ T0,
      (m.InQuad₁ (m.opgaPrice eta p0 r0 T1) ∨ m.InQuad₃ (m.opgaPrice eta p0 r0 T1)) ∧
      (m.InQuad₂ (m.opgaPrice eta p0 r0 (T1 + 1)) ∨
        m.InQuad₄ (m.opgaPrice eta p0 r0 (T1 + 1)))) : False := by
  let p : ℕ → PriceVec := m.opgaPrice eta p0 r0
  let r : ℕ → PriceVec := m.opgaRef eta p0 r0
  have hp_box : ∀ t, p t ∈ m.priceBox := m.opgaPrice_mem_priceBox eta hp0
  obtain ⟨T1, hT1, hT1_13, hT1_24⟩ := h_jump_13_to_24
  change m.InQuad₁ (p T1) ∨ m.InQuad₃ (p T1) at hT1_13
  change m.InQuad₂ (p (T1 + 1)) ∨ m.InQuad₄ (p (T1 + 1)) at hT1_24
  have h_pivot : ∃ i : Firm,
      Real.sign (m.sne i - p (T1 + 1) i) ≠ Real.sign (m.sne i - p T1 i) ∧
      Real.sign (m.sne i.other - p (T1 + 1) i.other) =
        Real.sign (m.sne i.other - p T1 i.other) := by
    rcases hT1_13 with ⟨_, hHT1, hLT1⟩ | ⟨_, hHT1, hLT1⟩ <;>
    rcases hT1_24 with ⟨_, hHT1', hLT1'⟩ | ⟨_, hHT1', hLT1'⟩
    · have hH_ne : Real.sign (m.sne .H - p (T1 + 1) .H) ≠ Real.sign (m.sne .H - p T1 .H) := by
        rw [Real.sign_of_neg (sub_neg.mpr hHT1)]
        rcases eq_or_lt_of_le hHT1' with heq | hlt
        · rw [heq, sub_self, Real.sign_zero]; norm_num
        · rw [Real.sign_of_pos (sub_pos.mpr hlt)]; norm_num
      have hLT1_gt : m.sne .L < p T1 .L := by
        rcases eq_or_lt_of_le hLT1 with heq | hgt
        · exfalso
          have cH := m.coordWeightedDist_opgaNextPrice_le_of_sign_ne .H
            (heta_nonneg T1) (hp_box T1) (r := r T1)
            (by dsimp only [p, r] at hH_ne ⊢; rwa [← opgaPrice_succ])
          have cL := m.coordWeightedDist_opgaNextPrice_le_add .L
            (heta_nonneg T1) (hp_box T1) (r := r T1)
          rw [← opgaPrice_succ] at cH cL
          have hdist : m.weightedL1Dist (p (T1 + 1)) < eps0 := by
            rw [m.weightedL1Dist_eq_self_add_other .H]
            dsimp only [p] at heq cH cL ⊢
            simp only [Firm.other_H, coordWeightedDist_def, ← heq, sub_self, abs_zero,
              zero_div, zero_add] at cH cL ⊢
            linarith [heta_le_eps0 T1 hT1]
          exact not_le_of_gt hdist (hnever (T1 + 1) (Nat.le_succ_of_le hT1))
        · exact hgt
      exact ⟨.H, hH_ne, by
        simp only [Firm.other_H]
        rw [Real.sign_of_neg (sub_neg.mpr hLT1'), Real.sign_of_neg (sub_neg.mpr hLT1_gt)]⟩
    · have hL_ne : Real.sign (m.sne .L - p (T1 + 1) .L) ≠ Real.sign (m.sne .L - p T1 .L) := by
        rw [Real.sign_of_pos (sub_pos.mpr hLT1')]
        rcases eq_or_lt_of_le hLT1 with heq | hgt
        · rw [← heq, sub_self, Real.sign_zero]; norm_num
        · rw [Real.sign_of_neg (sub_neg.mpr hgt)]; norm_num
      have hHT1'_gt : m.sne .H < p (T1 + 1) .H := by
        rcases eq_or_lt_of_le hHT1' with heq | hgt
        · exfalso
          have cL := m.coordWeightedDist_opgaNextPrice_le_of_sign_ne .L
            (heta_nonneg T1) (hp_box T1) (r := r T1)
            (by dsimp only [p, r] at hL_ne ⊢; rwa [← opgaPrice_succ])
          rw [← opgaPrice_succ] at cL
          have hdist : m.weightedL1Dist (p (T1 + 1)) < eps0 := by
            rw [m.weightedL1Dist_eq_self_add_other .H]
            dsimp only [p] at heq cL ⊢
            simp only [Firm.other_H, coordWeightedDist_def, ← heq, sub_self, abs_zero,
              zero_div, zero_add] at cL ⊢
            linarith [heta_le_eps0 T1 hT1]
          exact not_le_of_gt hdist (hnever (T1 + 1) (Nat.le_succ_of_le hT1))
        · exact hgt
      exact ⟨.L, hL_ne, by
        simp only [Firm.other_L]
        rw [Real.sign_of_neg (sub_neg.mpr hHT1'_gt), Real.sign_of_neg (sub_neg.mpr hHT1)]⟩
    · have hL_ne : Real.sign (m.sne .L - p (T1 + 1) .L) ≠ Real.sign (m.sne .L - p T1 .L) := by
        rw [Real.sign_of_neg (sub_neg.mpr hLT1')]
        rcases eq_or_lt_of_le hLT1 with heq | hlt
        · rw [heq, sub_self, Real.sign_zero]; norm_num
        · rw [Real.sign_of_pos (sub_pos.mpr hlt)]; norm_num
      have hHT1'_lt : p (T1 + 1) .H < m.sne .H := by
        rcases eq_or_lt_of_le hHT1' with heq | hlt
        · exfalso
          have cL := m.coordWeightedDist_opgaNextPrice_le_of_sign_ne .L
            (heta_nonneg T1) (hp_box T1) (r := r T1)
            (by dsimp only [p, r] at hL_ne ⊢; rwa [← opgaPrice_succ])
          rw [← opgaPrice_succ] at cL
          have hdist : m.weightedL1Dist (p (T1 + 1)) < eps0 := by
            rw [m.weightedL1Dist_eq_self_add_other .H]
            dsimp only [p] at heq cL ⊢
            simp only [Firm.other_H, coordWeightedDist_def, heq, sub_self, abs_zero,
              zero_div, zero_add] at cL ⊢
            linarith [heta_le_eps0 T1 hT1]
          exact not_le_of_gt hdist (hnever (T1 + 1) (Nat.le_succ_of_le hT1))
        · exact hlt
      exact ⟨.L, hL_ne, by
        simp only [Firm.other_L]
        rw [Real.sign_of_pos (sub_pos.mpr hHT1'_lt), Real.sign_of_pos (sub_pos.mpr hHT1)]⟩
    · have hH_ne : Real.sign (m.sne .H - p (T1 + 1) .H) ≠ Real.sign (m.sne .H - p T1 .H) := by
        rw [Real.sign_of_pos (sub_pos.mpr hHT1)]
        rcases eq_or_lt_of_le hHT1' with heq | hgt
        · rw [← heq, sub_self, Real.sign_zero]; norm_num
        · rw [Real.sign_of_neg (sub_neg.mpr hgt)]; norm_num
      have hLT1_lt : p T1 .L < m.sne .L := by
        rcases eq_or_lt_of_le hLT1 with heq | hlt
        · exfalso
          have cH := m.coordWeightedDist_opgaNextPrice_le_of_sign_ne .H
            (heta_nonneg T1) (hp_box T1) (r := r T1)
            (by dsimp only [p, r] at hH_ne ⊢; rwa [← opgaPrice_succ])
          have cL := m.coordWeightedDist_opgaNextPrice_le_add .L
            (heta_nonneg T1) (hp_box T1) (r := r T1)
          rw [← opgaPrice_succ] at cH cL
          have hdist : m.weightedL1Dist (p (T1 + 1)) < eps0 := by
            rw [m.weightedL1Dist_eq_self_add_other .H]
            dsimp only [p] at heq cH cL ⊢
            simp only [Firm.other_H, coordWeightedDist_def, heq, sub_self, abs_zero,
              zero_div, zero_add] at cH cL ⊢
            linarith [heta_le_eps0 T1 hT1]
          exact not_le_of_gt hdist (hnever (T1 + 1) (Nat.le_succ_of_le hT1))
        · exact hlt
      exact ⟨.H, hH_ne, by
        simp only [Firm.other_H]
        rw [Real.sign_of_pos (sub_pos.mpr hLT1'), Real.sign_of_pos (sub_pos.mpr hLT1_lt)]⟩
  obtain ⟨i, hi_cross, ho_same⟩ := h_pivot
  have hi_T1_small : m.coordWeightedDist i (p T1) ≤ eps1 / 4 := by
    have h1 : m.coordWeightedDist i (p T1) ≤ eta T1 * m.mgBound := by
      by_contra hbig; push Not at hbig
      have h := m.sign_opgaNextPrice_eq_of_gt i (heta_nonneg T1) (hp_box T1) (r := r T1) hbig
      dsimp only [p, r] at h hi_cross
      rw [← opgaPrice_succ] at h
      exact hi_cross h
    linarith [heta_le_eps1 T1 hT1]
  have h_strong : ∀ k : ℕ,
      m.coordWeightedDist i (p (T1 + k)) < eps1 ∧
      Real.sign (m.sne i.other - p (T1 + k) i.other) = Real.sign (m.sne i.other - p T1 i.other) ∧
      m.coordWeightedDist i.other (p (T1 + k)) ≤ m.coordWeightedDist i.other (p T1) := by
    intro k
    induction k with
    | zero =>
        rw [add_zero]
        exact ⟨by linarith, rfl, le_refl _⟩
    | succ k ih =>
        obtain ⟨hi_k, ho_sign_k, ho_le_k⟩ := ih
        set t := T1 + k
        have ht : T0 ≤ t := Nat.le_add_right_of_le hT1
        have hadd : T1 + (k + 1) = t + 1 := by ring
        rw [hadd]
        have ho_big : (3 / 4) * eps0 ≤ m.coordWeightedDist i.other (p t) := by
          have htot := hnever t ht
          rw [m.weightedL1Dist_eq_self_add_other i] at htot
          linarith [heps1_le_eps0]
        have ho_step_same : Real.sign (m.sne i.other - p (t + 1) i.other) =
            Real.sign (m.sne i.other - p t i.other) := by
          dsimp only [p]
          rw [opgaPrice_succ]
          apply m.sign_opgaNextPrice_eq_of_gt i.other (heta_nonneg t) (hp_box t) (r := r t)
          linarith [heta_le_eps0 t ht]
        have ho_descent : m.coordWeightedDist i.other (p (t + 1)) ≤
            m.coordWeightedDist i.other (p t) - (Mhalf / 2) * eta t := by
          have co := m.coordWeightedDist_opgaNextPrice_le_of_same_sign hsne i.other
            (heta_nonneg t) (r := r t) (by rwa [← opgaPrice_succ])
          rw [← opgaPrice_succ] at co
          have hgb := m.signGrad_ge_boundary_sub i.other (p t)
          rw [Firm.other_other] at hgb
          have hbnd_dist : eps0 / 2 ≤
              m.weightedL1Dist (updatePriceVec (p t) i (m.sne i)) := by
            rw [m.weightedL1Dist_eq_self_add_other i.other, Firm.other_other]
            simp only [coordWeightedDist_def, updatePriceVec_other,
              updatePriceVec_self, sub_self, abs_zero, zero_div, add_zero] at ho_big ⊢
            linarith
          have hbnd_box : updatePriceVec (p t) i (m.sne i) ∈ m.priceBox := by
            intro j
            rcases Firm.eq_or_eq_other j i with hj | hj
            · rw [hj]; simpa using hsne i
            · rw [hj]; simpa using hp_box t i.other
          have hlyap_b := hMhalf _ hbnd_box hbnd_dist
          have hcross_i : (1 / 4) * m.b i * (m.b i + m.c i) *
              m.coordWeightedDist i (p t) ≤ Mhalf / 4 := by
            have hKi : m.b i * (m.b i + m.c i) ≤ K_cross := by
              rw [hK_def]
              cases i
              · linarith [mul_pos (m.hb .L) (m.beta_pos .L)]
              · linarith [mul_pos (m.hb .H) (m.beta_pos .H)]
            have h1 : m.b i * (m.b i + m.c i) *
                m.coordWeightedDist i (p t) ≤ K_cross * eps1 :=
              mul_le_mul hKi hi_k.le (m.coordWeightedDist_nonneg i _) (by positivity)
            have h2 : K_cross * eps1 ≤ Mhalf := by
              rw [mul_comm]
              exact (le_div_iff₀ hK_pos).mp heps1_le_Mhalf
            linarith
          have hr := hr_le_Mhalf t ht
          nlinarith [heta_nonneg t]
        have ho_le_k1 : m.coordWeightedDist i.other (p (t + 1)) ≤
            m.coordWeightedDist i.other (p T1) := by
          have : 0 ≤ (Mhalf / 2) * eta t := mul_nonneg (half_pos hMhalf_pos).le (heta_nonneg t)
          linarith
        refine ⟨?_, ho_step_same.trans ho_sign_k, ho_le_k1⟩
        by_cases hcase1 : m.coordWeightedDist i (p t) < eps1 - eta t * m.mgBound
        · have cadd := m.coordWeightedDist_opgaNextPrice_le_add i
            (heta_nonneg t) (hp_box t) (r := r t)
          rw [← opgaPrice_succ] at cadd
          linarith
        · push Not at hcase1
          have hi_big : (3 / 4) * eps1 ≤ m.coordWeightedDist i (p t) := by
            linarith [heta_le_eps1 t ht]
          have hi_step_same : Real.sign (m.sne i - p (t + 1) i) =
              Real.sign (m.sne i - p t i) := by
            dsimp only [p]
            rw [opgaPrice_succ]
            apply m.sign_opgaNextPrice_eq_of_gt i (heta_nonneg t) (hp_box t) (r := r t)
            linarith [heta_le_eps1 t ht]
          have ci := m.coordWeightedDist_opgaNextPrice_le_of_same_sign hsne i
            (heta_nonneg t) (r := r t) (by rwa [← opgaPrice_succ])
          rw [← opgaPrice_succ] at ci
          have hgrad_nonneg : 0 ≤ m.signGrad i (p t) - m.lrConst * ‖r t - p t‖ := by
            by_cases hsame_T1 : Real.sign (m.sne i - p t i) = Real.sign (m.sne i - p T1 i)
            · exact m.signGrad_ge_lrConst_scenario1 heps1 hpmax heta_nonneg hp0 hT1_13 i
                hi_cross hi_T1_small hi_big ho_sign_k ho_le_k hsame_T1
                (hr_le_pmax T1 hT1) (hr_le_pmax t ht)
            · by_cases haxis_L : i = .L ∧ p T1 .L = m.sne .L
              · rcases haxis_L with ⟨rfl, heq1⟩
                exact m.signGrad_ge_lrConst_axis_L hsne heps1 heps1_le_eps0 hMeps1_pos hMeps1
                  hpmax heta_nonneg hp0 hT1_13 hT1_24 heq1 hi_cross ho_same hi_k hi_big ho_sign_k
                  ho_le_k (hnever t ht) (hr_le_Meps1 t ht)
                  (hr_le_pmax T1 hT1) (hr_le_pmax t ht)
              · exact m.signGrad_ge_lrConst_nonaxis_scenario2 hsne heps1 heps1_le_eps0 hMeps1_pos
                  hMeps1 hp0 hT1_13 i haxis_L hsame_T1 hi_k hi_big ho_sign_k
                  (hnever t ht) (hr_le_Meps1 t ht)
          have : 0 ≤ eta t * (m.signGrad i (p t) - m.lrConst * ‖r t - p t‖) :=
            mul_nonneg (heta_nonneg t) hgrad_nonneg
          linarith
  apply heta_div
  refine summable_of_descent heta_nonneg T1 (fun t ↦ m.coordWeightedDist i.other (p t))
    (half_pos hMhalf_pos) (fun t _ ↦ m.coordWeightedDist_nonneg i.other _) (fun t ht ↦ ?_)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  obtain ⟨hi_k, _, _⟩ := h_strong k
  have ho_big : (3 / 4) * eps0 ≤ m.coordWeightedDist i.other (p (T1 + k)) := by
    have htot := hnever (T1 + k) (Nat.le_add_right_of_le hT1)
    rw [m.weightedL1Dist_eq_self_add_other i] at htot
    linarith [heps1_le_eps0]
  have ho_step_same : Real.sign (m.sne i.other - p (T1 + k + 1) i.other) =
      Real.sign (m.sne i.other - p (T1 + k) i.other) := by
    dsimp only [p]
    rw [opgaPrice_succ]
    apply m.sign_opgaNextPrice_eq_of_gt i.other
      (heta_nonneg (T1 + k)) (hp_box (T1 + k)) (r := r (T1 + k))
    linarith [heta_le_eps0 (T1 + k) (Nat.le_add_right_of_le hT1)]
  have co := m.coordWeightedDist_opgaNextPrice_le_of_same_sign hsne i.other
    (heta_nonneg (T1 + k)) (r := r (T1 + k)) (by rwa [← opgaPrice_succ])
  rw [← opgaPrice_succ] at co
  have hgb := m.signGrad_ge_boundary_sub i.other (p (T1 + k))
  rw [Firm.other_other] at hgb
  have hbnd_dist : eps0 / 2 ≤
      m.weightedL1Dist (updatePriceVec (p (T1 + k)) i (m.sne i)) := by
    rw [m.weightedL1Dist_eq_self_add_other i.other, Firm.other_other]
    simp only [coordWeightedDist_def, updatePriceVec_other,
      updatePriceVec_self, sub_self, abs_zero, zero_div, add_zero] at ho_big ⊢
    linarith
  have hbnd_box : updatePriceVec (p (T1 + k)) i (m.sne i) ∈ m.priceBox := by
    intro j
    rcases Firm.eq_or_eq_other j i with hj | hj
    · rw [hj]; simpa using hsne i
    · rw [hj]; simpa using hp_box (T1 + k) i.other
  have hlyap_b := hMhalf _ hbnd_box hbnd_dist
  have hcross_i : (1 / 4) * m.b i * (m.b i + m.c i) *
      m.coordWeightedDist i (p (T1 + k)) ≤ Mhalf / 4 := by
    have hKi : m.b i * (m.b i + m.c i) ≤ K_cross := by
      rw [hK_def]
      cases i
      · linarith [mul_pos (m.hb .L) (m.beta_pos .L)]
      · linarith [mul_pos (m.hb .H) (m.beta_pos .H)]
    have h1 : m.b i * (m.b i + m.c i) *
        m.coordWeightedDist i (p (T1 + k)) ≤ K_cross * eps1 :=
      mul_le_mul hKi hi_k.le (m.coordWeightedDist_nonneg i _) (by positivity)
    have h2 : K_cross * eps1 ≤ Mhalf := by
      rw [mul_comm]
      exact (le_div_iff₀ hK_pos).mp heps1_le_Mhalf
    linarith
  have hr := hr_le_Mhalf (T1 + k) (Nat.le_add_right_of_le hT1)
  nlinarith [heta_nonneg (T1 + k)]

/-- For every $\epsilon_0 > 0$, there exist uniform thresholds $\delta_\eta > 0$ and
$\delta_r > 0$ such that for any non-negative, non-summable step-size sequence
$\{\eta^t\}_{t \ge 0}$, any initial price $\mathbf{p}^0 \in \mathcal{P}^2$, and any initial
reference price $\mathbf{r}^0$, if $\eta^t \le \delta_\eta$ and
$\|\mathbf{r}^t - \mathbf{p}^t\|_2 \le \delta_r$ for all $t \ge T_0$, then there exists $t \ge T_0$
with $\varepsilon(\mathbf{p}^t) < \epsilon_0$. -/
theorem exists_part1_thresholds (hsne : m.sne ∈ m.priceBox) {eps0 : ℝ} (heps0 : 0 < eps0) :
    ∃ delta_eta > 0, ∃ delta_r > 0,
      ∀ (eta : ℕ → ℝ) (p0 r0 : PriceVec) (T0 : ℕ),
        p0 ∈ m.priceBox → (∀ t, 0 ≤ eta t) → ¬ Summable eta →
        (∀ t ≥ T0,
          eta t ≤ delta_eta ∧ ‖m.opgaRef eta p0 r0 t - m.opgaPrice eta p0 r0 t‖ ≤ delta_r) →
        ∃ t ≥ T0, m.weightedL1Dist (m.opgaPrice eta p0 r0 t) < eps0 := by
  obtain ⟨M0, hM0_pos, hM0⟩ := m.exists_lyapG_lowerBound heps0
  obtain ⟨Mhalf, hMhalf_pos, hMhalf⟩ := m.exists_lyapG_lowerBound (half_pos heps0)
  obtain ⟨Mbnd1, hMbnd1_pos, hMbnd1⟩ := m.exists_boundary_grad_gap_quad1 heps0
  obtain ⟨Mbnd3, hMbnd3_pos, hMbnd3⟩ := m.exists_boundary_grad_gap_quad3 heps0
  let K_cross := m.b .H * (m.b .H + m.c .H) + m.b .L * (m.b .L + m.c .L)
  have hK_pos : 0 < K_cross := by
    have := m.hb .H; have := m.hb .L; have := m.beta_pos .H; have := m.beta_pos .L
    positivity
  let eps1 := min (eps0 / 4) (Mhalf / K_cross)
  have heps1 : 0 < eps1 := lt_min (by linarith) (div_pos hMhalf_pos hK_pos)
  obtain ⟨Meps1, hMeps1_pos, hMeps1⟩ := m.exists_lyapG_lowerBound (half_pos heps1)
  have hmg := m.mgBound_pos
  have hlr := m.lrConst_pos
  have hpmax : 0 < m.pMax := lt_of_lt_of_le m.hpMin m.hp
  let delta_eta := min (eps0 / (4 * m.mgBound)) (eps1 / (4 * m.mgBound))
  have hde_pos : 0 < delta_eta := lt_min (by positivity) (by positivity)
  let M_core := min (min M0 Mhalf) (min Mbnd1 Mbnd3)
  have hMcore_pos : 0 < M_core :=
    lt_min (lt_min hM0_pos hMhalf_pos) (lt_min hMbnd1_pos hMbnd3_pos)
  let delta_r := min (M_core / (4 * m.lrConst))
    (min (Meps1 / (2 * m.lrConst)) ((eps1 / 2) / (2 * m.pMax ^ 2 * m.lrConst)))
  have hdr_pos : 0 < delta_r :=
    lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨delta_eta, hde_pos, delta_r, hdr_pos, ?_⟩
  intro eta p0 r0 T0 hp0 heta_nonneg heta_div htail
  by_contra hnever
  push Not at hnever
  let p : ℕ → PriceVec := m.opgaPrice eta p0 r0
  let r : ℕ → PriceVec := m.opgaRef eta p0 r0
  have hp_box : ∀ t, p t ∈ m.priceBox := m.opgaPrice_mem_priceBox eta hp0
  have heta_le_eps0 : ∀ t ≥ T0, eta t * m.mgBound ≤ eps0 / 4 := by
    intro t ht
    have h1 : eta t ≤ eps0 / (4 * m.mgBound) := (htail t ht).1.trans (min_le_left _ _)
    calc
      eta t * m.mgBound ≤ (eps0 / (4 * m.mgBound)) * m.mgBound :=
        mul_le_mul_of_nonneg_right h1 hmg.le
      _ = eps0 / 4 := by field_simp [hmg.ne']
  have heta_le_eps1 : ∀ t ≥ T0, eta t * m.mgBound ≤ eps1 / 4 := by
    intro t ht
    have h1 : eta t ≤ eps1 / (4 * m.mgBound) := (htail t ht).1.trans (min_le_right _ _)
    calc
      eta t * m.mgBound ≤ (eps1 / (4 * m.mgBound)) * m.mgBound :=
        mul_le_mul_of_nonneg_right h1 hmg.le
      _ = eps1 / 4 := by field_simp [hmg.ne']
  have hr_le_Mcore : ∀ t ≥ T0, 2 * m.lrConst * ‖r t - p t‖ ≤ M_core / 2 := by
    intro t ht
    have h1 : ‖r t - p t‖ ≤ M_core / (4 * m.lrConst) :=
      (htail t ht).2.trans (min_le_left _ _)
    calc
      2 * m.lrConst * ‖r t - p t‖ ≤ 2 * m.lrConst * (M_core / (4 * m.lrConst)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = M_core / 2 := by field_simp [hlr.ne']; ring
  have hr_le_Mhalf : ∀ t ≥ T0, m.lrConst * ‖r t - p t‖ ≤ Mhalf / 4 := by
    intro t ht
    have h1 := hr_le_Mcore t ht
    have h2 : M_core ≤ Mhalf := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hr_le_Meps1 : ∀ t ≥ T0, m.lrConst * ‖r t - p t‖ ≤ Meps1 / 2 := by
    intro t ht
    have h1 : ‖r t - p t‖ ≤ Meps1 / (2 * m.lrConst) :=
      (htail t ht).2.trans ((min_le_right _ _).trans (min_le_left _ _))
    calc
      m.lrConst * ‖r t - p t‖ ≤ m.lrConst * (Meps1 / (2 * m.lrConst)) :=
        mul_le_mul_of_nonneg_left h1 hlr.le
      _ = Meps1 / 2 := by field_simp [hlr.ne']
  have hr_le_pmax : ∀ t ≥ T0, 2 * m.lrConst * ‖r t - p t‖ ≤ (eps1 / 2) / m.pMax ^ 2 := by
    intro t ht
    have h1 : ‖r t - p t‖ ≤ (eps1 / 2) / (2 * m.pMax ^ 2 * m.lrConst) :=
      (htail t ht).2.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc
      2 * m.lrConst * ‖r t - p t‖ ≤ 2 * m.lrConst * ((eps1 / 2) / (2 * m.pMax ^ 2 * m.lrConst)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (eps1 / 2) / m.pMax ^ 2 := by field_simp [hlr.ne', hpmax.ne']
  have h_cross_axis_drop : ∀ (i : Firm) (t : ℕ), T0 ≤ t →
      Real.sign (m.sne i.other - p (t + 1) i.other) = Real.sign (m.sne i.other - p t i.other) →
      p (t + 1) i = m.sne i →
      m.sne i ≠ p t i →
      m.weightedL1Dist (p (t + 1)) ≤
        m.weightedL1Dist (p t) - (M_core / 2) * eta t := by
    intro i t ht ho_same hi1eq hi_ne
    have hi_cross : Real.sign (m.sne i - p (t + 1) i) ≠ Real.sign (m.sne i - p t i) := by
      rw [hi1eq, sub_self, Real.sign_zero]
      intro h0
      rcases lt_trichotomy (m.sne i - p t i) 0 with h1 | h1 | h1
      · rw [Real.sign_of_neg h1] at h0; norm_num at h0
      · exact hi_ne (sub_eq_zero.mp h1)
      · rw [Real.sign_of_pos h1] at h0; norm_num at h0
    have co := m.coordWeightedDist_opgaNextPrice_le_of_same_sign hsne i.other
      (heta_nonneg t) (r := r t) (by dsimp only [p] at ho_same ⊢; rwa [← opgaPrice_succ])
    rw [← opgaPrice_succ] at co
    have hi_small : m.coordWeightedDist i (p t) ≤ eps1 / 4 := by
      have h1 : m.coordWeightedDist i (p t) ≤ eta t * m.mgBound := by
        by_contra hbig; push Not at hbig
        have h := m.sign_opgaNextPrice_eq_of_gt i (heta_nonneg t) (hp_box t) (r := r t) hbig
        dsimp only [p, r] at h hi_cross
        rw [← opgaPrice_succ] at h
        exact hi_cross h
      linarith [heta_le_eps1 t ht]
    have ho_big : eps0 / 2 ≤ m.coordWeightedDist i.other (p t) := by
      have htot : eps0 ≤ m.weightedL1Dist (p t) := hnever t ht
      rw [m.weightedL1Dist_eq_self_add_other i] at htot
      linarith [min_le_left (eps0 / 4) (Mhalf / K_cross)]
    have hgb := m.signGrad_ge_boundary_sub i.other (p t)
    rw [Firm.other_other] at hgb
    have hbnd_dist : eps0 / 2 ≤
        m.weightedL1Dist (updatePriceVec (p t) i (m.sne i)) := by
      rw [m.weightedL1Dist_eq_self_add_other i.other, Firm.other_other]
      simp only [coordWeightedDist_def, updatePriceVec_other,
        updatePriceVec_self, sub_self, abs_zero, zero_div, add_zero] at ho_big ⊢
      exact ho_big
    have hbnd_box : updatePriceVec (p t) i (m.sne i) ∈ m.priceBox := by
      intro j; rcases Firm.eq_or_eq_other j i with hj | hj
      · rw [hj]; simpa using hsne i
      · rw [hj]; simpa using hp_box t i.other
    have hlyap_b := hMhalf _ hbnd_box hbnd_dist
    have hcross_i : (1 / 4) * m.b i * (m.b i + m.c i) *
        m.coordWeightedDist i (p t) ≤ Mhalf / 4 := by
      have hKi : m.b i * (m.b i + m.c i) ≤ K_cross := by
        dsimp only [K_cross]
        cases i
        · linarith [mul_pos (m.hb .L) (m.beta_pos .L)]
        · linarith [mul_pos (m.hb .H) (m.beta_pos .H)]
      have h1 : m.b i * (m.b i + m.c i) *
          m.coordWeightedDist i (p t) ≤ K_cross * (eps1 / 4) :=
        mul_le_mul hKi hi_small (m.coordWeightedDist_nonneg i _) (by positivity)
      have h2 : K_cross * eps1 ≤ Mhalf := by
        have he1 : eps1 ≤ Mhalf / K_cross := min_le_right _ _
        rw [mul_comm]
        exact (le_div_iff₀ hK_pos).mp he1
      linarith
    have hr := hr_le_Mhalf t ht
    have hm : M_core ≤ Mhalf := (min_le_left _ _).trans (min_le_right _ _)
    rw [m.weightedL1Dist_eq_self_add_other i.other,
      m.weightedL1Dist_eq_self_add_other i.other]
    dsimp only [p] at hi1eq co ⊢
    simp only [Firm.other_other, coordWeightedDist_def, hi1eq, sub_self,
      abs_zero, zero_div, add_zero] at co ⊢
    have hi_nonneg : 0 ≤ |m.sne i - m.opgaPrice eta p0 r0 t i| / (m.b i + m.c i) := by
      simpa [coordWeightedDist_def] using m.coordWeightedDist_nonneg i (m.opgaPrice eta p0 r0 t)
    nlinarith [heta_nonneg t]
  have h_jump_13_to_24 := m.exists_jump_13_to_24 hsne heps0 hMcore_pos
    ((min_le_left _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _))
    hM0 hMbnd1 hMbnd3 hp0 heta_nonneg heta_div T0
    heta_le_eps0 hr_le_Mcore hnever h_cross_axis_drop
  exact m.part1_post_jump_contradiction hsne hMhalf_pos hMhalf hK_pos
    (eps1 := eps1) heps1 rfl (min_le_left _ _) (min_le_right _ _)
    hMeps1_pos hMeps1 hpmax heta_nonneg heta_div T0 p0 r0 hp0
    heta_le_eps0 heta_le_eps1 hr_le_Mhalf hr_le_Meps1 hr_le_pmax hnever h_jump_13_to_24

/-- Under non-increasing, non-summable diminishing step-sizes ($\eta^t \to 0$,
$\sum_t \eta^t = \infty$) and $\mathbf{p}^0 \in \mathcal{P}^2$, for every $\epsilon_0 > 0$
the OPGA price trajectory enters $N^1_{\epsilon_0}$ infinitely often. -/
theorem frequently_weightedL1Dist_lt (hsne : m.sne ∈ m.priceBox)
    {eta : ℕ → ℝ} {p0 r0 : PriceVec} (hp0 : p0 ∈ m.priceBox)
    (heta_anti : Antitone eta) (heta_tendsto : Filter.Tendsto eta Filter.atTop (nhds 0))
    (heta_div : ¬ Summable eta) {eps0 : ℝ} (heps0 : 0 < eps0) :
    ∃ᶠ t in Filter.atTop, m.weightedL1Dist (m.opgaPrice eta p0 r0 t) < eps0 := by
  have heta_nonneg : ∀ t, 0 ≤ eta t := fun t ↦
    le_of_tendsto heta_tendsto (Filter.eventually_atTop.mpr ⟨t, fun _ hs ↦ heta_anti hs⟩)
  obtain ⟨delta_eta, hde_pos, delta_r, hdr_pos, hthresh⟩ := m.exists_part1_thresholds hsne heps0
  have hev_eta : ∀ᶠ t in Filter.atTop, eta t ≤ delta_eta := by
    have hmem : Set.Iic delta_eta ∈ nhds (0 : ℝ) := Iic_mem_nhds hde_pos
    exact heta_tendsto hmem
  have hrp_tendsto : Filter.Tendsto
      (fun t ↦ ‖m.opgaRef eta p0 r0 t - m.opgaPrice eta p0 r0 t‖) Filter.atTop (nhds 0) := by
    simpa using (m.tendsto_refPrice_sub_price_zero eta p0 r0 hp0 heta_tendsto).norm
  have hev_r : ∀ᶠ t in Filter.atTop,
      ‖m.opgaRef eta p0 r0 t - m.opgaPrice eta p0 r0 t‖ ≤ delta_r :=
    hrp_tendsto (Iic_mem_nhds hdr_pos)
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp hev_eta
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp hev_r
  let T0 := max N (max N1 N2)
  obtain ⟨t, ht_ge, ht_lt⟩ := hthresh eta p0 r0 T0 hp0 heta_nonneg heta_div
    (fun s hs ↦ ⟨hN1 s ((le_max_left _ _).trans ((le_max_right _ _).trans hs)),
      hN2 s ((le_max_right _ _).trans ((le_max_right _ _).trans hs))⟩)
  exact ⟨t, (le_max_left _ _).trans ht_ge, ht_lt⟩

end Part1Threshold

end DuopolyMarket

end Papers.arxiv_2305_17567
