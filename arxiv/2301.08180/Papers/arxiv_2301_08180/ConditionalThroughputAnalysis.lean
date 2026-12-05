module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wolfgang König and Charles Kwofie,
"The throughput in multi-channel (slotted) ALOHA: large deviations and analysis of bad events",
arXiv:2301.08180 (v1), https://arxiv.org/abs/2301.08180.
Original paper copyright (c) 2023 Wolfgang König and Charles Kwofie, licensed under Creative
Commons Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors or copyright holders is implied.
See Papers/arxiv_2301_08180/README.md. -/

public import Papers.arxiv_2301_08180.ConditionalThroughput

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Conditional Attempt-Rate Monotonicity, Optimal-`p_*` Analysis, and Errata

Complete analysis of the conditional attempt rate `a_p(s) = alohaMinAttemptRate b p κ s` around
the typical throughput `s_p = alohaThroughputIB b p κ` from Wolfgang König and Charles Kwofie,
*The throughput in multi-channel (slotted) ALOHA: large deviations and analysis of bad events*
(`arXiv:2301.08180v1`, `main.tex`). All results are proved under
standard Lean axioms.

## Main declarations

- **Non-optimal `p ≠ p_*` (`Theorem 1.15` `\eqref{psmall}`–`\eqref{plarge}`, `Lemma 3.1`)**:
  `deriv_alohaThroughputIB_pos_of_lt`, `deriv_alohaThroughputIB_neg_of_gt`,
  `deriv_alohaMinAttemptRate_throughput_pos_of_lt`,
  `eventually_alohaMinAttemptRate_lt_and_gt_of_lt`,
  `not_deriv_alohaMinAttemptRate_throughput_neg_of_lt`,
  `deriv_alohaMinAttemptRate_throughput_neg_of_gt`,
  `eventually_alohaMinAttemptRate_gt_and_lt_of_gt`,
  `not_deriv_alohaMinAttemptRate_throughput_pos_of_gt`.
- **Optimal `p = p_*` at `κ = 1` (`Theorem 1.15`, `Lemma 3.1`)**: `alohaThroughputIB_optimal_one`,
  `alohaMinAttemptRate_eq_one_at_optimal_one`, `not_alohaMinAttemptRate_gt_at_optimal_one`,
  `not_forall_alohaMinAttemptRate_gt_thm115_at_one`,
  `not_forall_alohaMinAttemptRate_gt_lem31_at_one`, `zero_mem_optimal_domain_at_one`.
- **Optimal `p = p_*` for `2 ≤ κ` and `Lemma 3.1` domain errata**:
  `one_lt_alohaOptimalAttemptRate_of_two_le`, `factorial_lt_alohaOptimalAttemptRate_pow_of_two_le`,
  `alohaTiltedDerivB_zero_sub_mul_eq`, `alohaTiltedDerivB_zero_sub_mul_gt_zero_of_two_le`,
  `alohaMinAttemptRate_gt_at_optimal_of_two_le`, `alohaMinAttemptRate_gt_at_optimal_Icc_of_two_le`,
  `alohaThroughputIB_lt_mul`, `alohaJointRateLIB_eq_top_of_gt`, `alohaSuccessRateLIB_eq_top_of_gt`,
  `alohaMinAttemptRate_eq_zero_of_gt`, `not_alohaMinAttemptRate_gt_at_throughput`,
  `not_alohaMinAttemptRate_gt_above_kappa`, `not_forall_alohaMinAttemptRate_gt_above_kappa`,
  `nonempty_optimal_domain_of_two_le`.

## Source correspondence

- `main.tex`, §1.4.4 (`Theorem 1.15`, `\eqref{psmall}`, `\eqref{plarge}`) and §3.2 (`Lemma 3.1`,
  `\eqref{a2}`, `main.tex:771–889`): local monotonicity of `a_p(s)` near `s_p`
  for `p ≠ p_*` and global minimality of `a_{p_*}(s_{p_*})` for `2 ≤ κ`.

## Formalization Notes

- **`Lemma 3.1` (`main.tex:771`)**: The lemma statement writes `a_p'(s_p) < 0` for `p < p_*` and
  `a_p'(s_p) > 0` for `p > p_*`, inverting the actual derivative signs proved at `main.tex:861`;
  disproved in `not_deriv_alohaMinAttemptRate_throughput_neg_of_lt` and
  `not_deriv_alohaMinAttemptRate_throughput_pos_of_gt`.
- **`Theorem 1.15` (`main.tex:523`) and `Lemma 3.1` (`main.tex:773`) at `κ = 1`**: When `κ = 1`,
  `b p_* = 1` and `a_{p_*}(s) = 1 = a_{p_*}(s_{p_*})` identically for all `s ∈ [0, 1)`; disproved
  in `not_alohaMinAttemptRate_gt_at_optimal_one`,
  `not_forall_alohaMinAttemptRate_gt_thm115_at_one`, and
  `not_forall_alohaMinAttemptRate_gt_lem31_at_one`.
- **`Lemma 3.1` (`main.tex:773`) domain `[0, b] \ {b p_*}`**: Even for `2 ≤ κ`, the claimed range
  `s ∈ [0, b] \ {b p_*}` fails at `s = s_{p_*}` whenever `s_{p_*} ≤ b` (since `s_{p_*} < b p_*`, so
  `s_{p_*}` is not excluded; `not_alohaMinAttemptRate_gt_at_throughput`) and fails on `(κ, b]`
  whenever `b > κ` (where `alohaSuccessRateLIB` and `alohaJointRateLIB` equal `⊤` and
  `a_{p_*}(s) = 0 < b p_*`; `not_alohaMinAttemptRate_gt_above_kappa`,
  `not_forall_alohaMinAttemptRate_gt_above_kappa`). The sharp statement holds for `2 ≤ κ` on
  `[0, κ) \ {s_{p_*}}` (`alohaMinAttemptRate_gt_at_optimal_of_two_le`), hence in particular on
  `[0, p_* b] \ {s_{p_*}} ⊆ [0, κ) \ {s_{p_*}}`
  (`alohaMinAttemptRate_gt_at_optimal_Icc_of_two_le`). -/

public section
noncomputable section

namespace Papers.arxiv_2301_08180

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped Topology

/-! ### 1. Non-optimal `p ≠ p_*` derivative signs and local neighborhood behavior -/

private lemma throughputDerivFactor_div_pow {κ : ℕ} {a : ℝ} (ha : 0 < a) :
    (∑ i ∈ Finset.range κ, a ^ i / (i.factorial : ℝ) - a ^ κ / ((κ - 1).factorial : ℝ)) /
        a ^ κ =
      (∑ i ∈ Finset.range κ, (i.factorial : ℝ)⁻¹ * (a ^ (κ - i))⁻¹) -
        ((κ - 1).factorial : ℝ)⁻¹ := by
  have hpow : a ^ κ ≠ 0 := (pow_pos ha κ).ne'
  rw [sub_div, div_div, mul_comm ((κ - 1).factorial : ℝ) (a ^ κ), ← div_div, div_self hpow,
    one_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ κ := (Finset.mem_range.mp hi).le
  rw [← pow_sub_mul_pow a hik, mul_comm (a ^ (κ - i)) (a ^ i)]
  have h1 : a ^ i ≠ 0 := (pow_pos ha i).ne'
  have h2 : a ^ (κ - i) ≠ 0 := (pow_pos ha (κ - i)).ne'
  have h3 : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  field_simp [h1, h2, h3]

private lemma throughputDerivFactor_div_pow_lt {κ : ℕ} (hκ : 1 ≤ κ) {a b' : ℝ}
    (ha : 0 < a) (hab : a < b') :
    (∑ i ∈ Finset.range κ, b' ^ i / (i.factorial : ℝ) - b' ^ κ / ((κ - 1).factorial : ℝ)) /
        b' ^ κ <
      (∑ i ∈ Finset.range κ, a ^ i / (i.factorial : ℝ) - a ^ κ / ((κ - 1).factorial : ℝ)) /
        a ^ κ := by
  have hb' : 0 < b' := ha.trans hab
  rw [throughputDerivFactor_div_pow ha, throughputDerivFactor_div_pow hb', sub_lt_sub_iff_right]
  refine Finset.sum_lt_sum (fun i hi ↦ ?_) ⟨0, Finset.mem_range.mpr hκ, ?_⟩
  · have hki : κ - i ≠ 0 := Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi)
    have hpow_lt : a ^ (κ - i) < b' ^ (κ - i) := pow_lt_pow_left₀ hab ha.le hki
    have hinv_lt : (b' ^ (κ - i))⁻¹ < (a ^ (κ - i))⁻¹ := inv_strictAnti₀ (pow_pos ha _) hpow_lt
    exact (mul_lt_mul_of_pos_left hinv_lt (by positivity)).le
  · have hpow_lt : a ^ (κ - 0) < b' ^ (κ - 0) :=
      pow_lt_pow_left₀ hab ha.le (Nat.pos_iff_ne_zero.mp hκ)
    have hinv_lt : (b' ^ (κ - 0))⁻¹ < (a ^ (κ - 0))⁻¹ := inv_strictAnti₀ (pow_pos ha _) hpow_lt
    exact mul_lt_mul_of_pos_left hinv_lt (by positivity)

private lemma throughputDerivFactor_at_opt {κ : ℕ} (hκ : 1 ≤ κ) :
    (∑ i ∈ Finset.range κ, (alohaOptimalAttemptRate κ) ^ i / (i.factorial : ℝ) -
      (alohaOptimalAttemptRate κ) ^ κ / ((κ - 1).factorial : ℝ)) /
        (alohaOptimalAttemptRate κ) ^ κ = 0 := by
  rw [sub_eq_zero.mpr (alohaOptimalAttemptRate_eq hκ).symm, zero_div]

private lemma throughputDerivFactor_pos_of_lt {κ : ℕ} (hκ : 1 ≤ κ) {a : ℝ}
    (ha₀ : 0 < a) (ha : a < alohaOptimalAttemptRate κ) :
    0 < ∑ i ∈ Finset.range κ, a ^ i / (i.factorial : ℝ) - a ^ κ / ((κ - 1).factorial : ℝ) := by
  have hlt := throughputDerivFactor_div_pow_lt hκ ha₀ ha
  rw [throughputDerivFactor_at_opt hκ] at hlt
  exact (div_pos_iff_of_pos_right (pow_pos ha₀ κ)).mp hlt

private lemma throughputDerivFactor_neg_of_gt {κ : ℕ} (hκ : 1 ≤ κ) {a : ℝ}
    (ha : alohaOptimalAttemptRate κ < a) :
    ∑ i ∈ Finset.range κ, a ^ i / (i.factorial : ℝ) - a ^ κ / ((κ - 1).factorial : ℝ) < 0 := by
  have ha_opt : 0 < alohaOptimalAttemptRate κ := alohaOptimalAttemptRate_pos hκ
  have ha₀ : 0 < a := ha_opt.trans ha
  have hlt := throughputDerivFactor_div_pow_lt hκ ha_opt ha
  rw [throughputDerivFactor_at_opt hκ] at hlt
  exact (div_neg_iff.mp hlt).elim (fun h ↦ absurd h.2 (pow_pos ha₀ κ).not_gt) fun h ↦ h.1

private lemma lt_alohaOptimalAttemptRate_of_throughputDerivFactor_pos {κ : ℕ} (hκ : 1 ≤ κ)
    {a : ℝ} (ha₀ : 0 < a)
    (hpos : 0 < ∑ i ∈ Finset.range κ, a ^ i / (i.factorial : ℝ) -
      a ^ κ / ((κ - 1).factorial : ℝ)) :
    a < alohaOptimalAttemptRate κ := by
  by_contra hle
  rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hgt
  · linarith [alohaOptimalAttemptRate_eq hκ]
  · linarith [throughputDerivFactor_neg_of_gt hκ hgt]

/-- Strict positivity of `(d/dp) alohaThroughputIB b p κ` for `0 < p < alohaOptimalProb b κ`. -/
theorem deriv_alohaThroughputIB_pos_of_lt {b p : ℝ} (hb : 0 < b) {κ : ℕ} (hκ : 1 ≤ κ)
    (hp₀ : 0 < p) (hp : p < alohaOptimalProb b κ) :
    0 < deriv (fun p' ↦ alohaThroughputIB b p' κ) p := by
  rw [(hasDerivAt_alohaThroughputIB b p hκ).deriv]
  have hbp_lt : b * p < alohaOptimalAttemptRate κ := by
    simpa [mul_alohaOptimalProb hb.ne' κ] using mul_lt_mul_of_pos_left hp hb
  exact mul_pos (mul_pos hb (Real.exp_pos _))
    (throughputDerivFactor_pos_of_lt hκ (mul_pos hb hp₀) hbp_lt)

/-- Strict negativity of `(d/dp) alohaThroughputIB b p κ` for `alohaOptimalProb b κ < p`. -/
theorem deriv_alohaThroughputIB_neg_of_gt {b p : ℝ} (hb : 0 < b) {κ : ℕ} (hκ : 1 ≤ κ)
    (hp : alohaOptimalProb b κ < p) :
    deriv (fun p' ↦ alohaThroughputIB b p' κ) p < 0 := by
  rw [(hasDerivAt_alohaThroughputIB b p hκ).deriv]
  have hbp_gt : alohaOptimalAttemptRate κ < b * p := by
    simpa [mul_alohaOptimalProb hb.ne' κ] using mul_lt_mul_of_pos_left hp hb
  exact mul_neg_of_pos_of_neg (mul_pos hb (Real.exp_pos _))
    (throughputDerivFactor_neg_of_gt hκ hbp_gt)

private lemma eventually_lt_and_gt_of_hasDerivAt_pos {f : ℝ → ℝ} {d s₀ : ℝ}
    (hf : HasDerivAt f d s₀) (hd : 0 < d) :
    ∀ᶠ s in 𝓝 s₀, (s < s₀ → f s < f s₀) ∧ (s₀ < s → f s₀ < f s) := by
  have hlim : Tendsto (fun s : ℝ ↦ (f s - f s₀) / (s - s₀)) (𝓝[≠] s₀) (𝓝 d) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hf).congr fun s ↦ ?_
    rw [slope_def_field]
  have hev : ∀ᶠ s in 𝓝 s₀, s ≠ s₀ → 0 < (f s - f s₀) / (s - s₀) :=
    eventually_nhdsWithin_iff.mp (hlim.eventually (Ioi_mem_nhds hd))
  filter_upwards [hev] with s hs
  refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · have hmul : ((f s - f s₀) / (s - s₀)) * (s - s₀) < 0 :=
      mul_neg_of_pos_of_neg (hs hlt.ne) (sub_neg.mpr hlt)
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne)] at hmul
    linarith
  · have hmul : 0 < ((f s - f s₀) / (s - s₀)) * (s - s₀) :=
      mul_pos (hs hgt.ne') (sub_pos.mpr hgt)
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')] at hmul
    linarith

private lemma eventually_gt_and_lt_of_hasDerivAt_neg {f : ℝ → ℝ} {d s₀ : ℝ}
    (hf : HasDerivAt f d s₀) (hd : d < 0) :
    ∀ᶠ s in 𝓝 s₀, (s < s₀ → f s₀ < f s) ∧ (s₀ < s → f s < f s₀) := by
  filter_upwards [eventually_lt_and_gt_of_hasDerivAt_pos hf.neg (neg_pos.mpr hd)] with s hs
  refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · have h := hs.1 hlt
    dsimp only [Pi.neg_apply] at h
    linarith
  · have h := hs.2 hgt
    dsimp only [Pi.neg_apply] at h
    linarith

/-- For `0 < p < alohaOptimalProb b κ`, `a_p'(s_p) > 0`. -/
theorem deriv_alohaMinAttemptRate_throughput_pos_of_lt {b p : ℝ} (hb : 0 < b) {κ : ℕ}
    (hκ : 1 ≤ κ) (hp₀ : 0 < p) (hp : p < alohaOptimalProb b κ) :
    0 < deriv (alohaMinAttemptRate b p κ) (alohaThroughputIB b p κ) := by
  rw [deriv_alohaMinAttemptRate_throughput hb hp₀ hκ]
  exact mul_pos (div_pos hp₀ (alohaTiltedDerivCC_pos hb hp₀ hκ 0 0))
    (deriv_alohaThroughputIB_pos_of_lt hb hκ hp₀ hp)

/-- For `0 < p < alohaOptimalProb b κ`, in a neighborhood of `s_p`, `a_p(s) < a_p(s_p)` for
`s < s_p` and `a_p(s_p) < a_p(s)` for `s_p < s`. -/
theorem eventually_alohaMinAttemptRate_lt_and_gt_of_lt {b p : ℝ} (hb : 0 < b) {κ : ℕ}
    (hκ : 1 ≤ κ) (hp₀ : 0 < p) (hp : p < alohaOptimalProb b κ) :
    ∀ᶠ s in 𝓝 (alohaThroughputIB b p κ),
      (s < alohaThroughputIB b p κ →
        alohaMinAttemptRate b p κ s < alohaMinAttemptRate b p κ (alohaThroughputIB b p κ)) ∧
      (alohaThroughputIB b p κ < s →
        alohaMinAttemptRate b p κ (alohaThroughputIB b p κ) < alohaMinAttemptRate b p κ s) := by
  have hmem := alohaThroughputIB_mem_Ioo hb hp₀ hκ
  have hderiv := hasDerivAt_alohaMinAttemptRate hb hp₀ hκ hmem.1 hmem.2
  have hpos : 0 < deriv (alohaMinAttemptRate b p κ) (alohaThroughputIB b p κ) :=
    deriv_alohaMinAttemptRate_throughput_pos_of_lt hb hκ hp₀ hp
  rw [hderiv.deriv] at hpos
  exact eventually_lt_and_gt_of_hasDerivAt_pos hderiv hpos

/-- Erratum disproof for `p < p_*`: `a_p'(s_p) < 0` fails because `a_p'(s_p) > 0`. -/
theorem not_deriv_alohaMinAttemptRate_throughput_neg_of_lt {b p : ℝ} (hb : 0 < b) {κ : ℕ}
    (hκ : 1 ≤ κ) (hp₀ : 0 < p) (hp : p < alohaOptimalProb b κ) :
    ¬ (deriv (alohaMinAttemptRate b p κ) (alohaThroughputIB b p κ) < 0) :=
  not_lt.mpr (deriv_alohaMinAttemptRate_throughput_pos_of_lt hb hκ hp₀ hp).le

/-- For `alohaOptimalProb b κ < p`, `a_p'(s_p) < 0`. -/
theorem deriv_alohaMinAttemptRate_throughput_neg_of_gt {b p : ℝ} (hb : 0 < b) {κ : ℕ}
    (hκ : 1 ≤ κ) (hp : alohaOptimalProb b κ < p) :
    deriv (alohaMinAttemptRate b p κ) (alohaThroughputIB b p κ) < 0 := by
  have hp₀ : 0 < p := (alohaOptimalProb_pos hb hκ).trans hp
  rw [deriv_alohaMinAttemptRate_throughput hb hp₀ hκ]
  exact mul_neg_of_pos_of_neg (div_pos hp₀ (alohaTiltedDerivCC_pos hb hp₀ hκ 0 0))
    (deriv_alohaThroughputIB_neg_of_gt hb hκ hp)

/-- For `alohaOptimalProb b κ < p`, in a neighborhood of `s_p`, `a_p(s_p) < a_p(s)` for
`s < s_p` and `a_p(s) < a_p(s_p)` for `s_p < s`. -/
theorem eventually_alohaMinAttemptRate_gt_and_lt_of_gt {b p : ℝ} (hb : 0 < b) {κ : ℕ}
    (hκ : 1 ≤ κ) (hp : alohaOptimalProb b κ < p) :
    ∀ᶠ s in 𝓝 (alohaThroughputIB b p κ),
      (s < alohaThroughputIB b p κ →
        alohaMinAttemptRate b p κ (alohaThroughputIB b p κ) < alohaMinAttemptRate b p κ s) ∧
      (alohaThroughputIB b p κ < s →
        alohaMinAttemptRate b p κ s < alohaMinAttemptRate b p κ (alohaThroughputIB b p κ)) := by
  have hp₀ : 0 < p := (alohaOptimalProb_pos hb hκ).trans hp
  have hmem := alohaThroughputIB_mem_Ioo hb hp₀ hκ
  have hderiv := hasDerivAt_alohaMinAttemptRate hb hp₀ hκ hmem.1 hmem.2
  have hneg : deriv (alohaMinAttemptRate b p κ) (alohaThroughputIB b p κ) < 0 :=
    deriv_alohaMinAttemptRate_throughput_neg_of_gt hb hκ hp
  rw [hderiv.deriv] at hneg
  exact eventually_gt_and_lt_of_hasDerivAt_neg hderiv hneg

/-- Erratum disproof for `p_* < p`: `0 < a_p'(s_p)` fails because `a_p'(s_p) < 0`. -/
theorem not_deriv_alohaMinAttemptRate_throughput_pos_of_gt {b p : ℝ} (hb : 0 < b) {κ : ℕ}
    (hκ : 1 ≤ κ) (hp : alohaOptimalProb b κ < p) :
    ¬ (0 < deriv (alohaMinAttemptRate b p κ) (alohaThroughputIB b p κ)) :=
  not_lt.mpr (deriv_alohaMinAttemptRate_throughput_neg_of_gt hb hκ hp).le

/-! ### 2. Optimal `p = p_*` at `κ = 1`: constant attempt rate and errata disproofs -/

/-- At `κ = 1` and `p = alohaOptimalProb b 1`, the typical throughput equals `exp (-1)`. -/
theorem alohaThroughputIB_optimal_one {b : ℝ} (hb : 0 < b) :
    alohaThroughputIB b (alohaOptimalProb b 1) 1 = Real.exp (-1) := by
  rw [alohaThroughputIB_eq_mul_sum_range b _ le_rfl, mul_alohaOptimalProb hb.ne' 1,
    alohaOptimalAttemptRate_one]
  simp

/-- At `κ = 1` and `p = alohaOptimalProb b 1`, `a_{p_*}(s) = 1` identically on `[0, 1)`. -/
theorem alohaMinAttemptRate_eq_one_at_optimal_one {b s : ℝ} (hb : 0 < b) (hs₀ : 0 ≤ s)
    (hs₁ : s < 1) : alohaMinAttemptRate b (alohaOptimalProb b 1) 1 s = 1 := by
  let p := alohaOptimalProb b 1
  have hp₀ : 0 < p := alohaOptimalProb_pos hb le_rfl
  have hbp : b * p = 1 := by
    rw [mul_alohaOptimalProb hb.ne' 1, alohaOptimalAttemptRate_one]
  rcases eq_or_lt_of_le hs₀ with rfl | hs_pos
  · rw [alohaMinAttemptRate_zero hb hp₀ 1, alohaThroughputIB_optimal_one hb, hbp]
    have hzero_eq : alohaZeroSuccessProb b p 1 = 1 - Real.exp (-1) := by
      rw [alohaZeroSuccessProb_eq_one_sub, Finset.Icc_self, Finset.sum_singleton,
        poissonMeasure_real_singleton, Real.coe_toNNReal _ (mul_pos hb hp₀).le, hbp]
      simp
    have hzero_pos : 0 < alohaZeroSuccessProb b p 1 := alohaZeroSuccessProb_pos hb.le hp₀.le 1
    rw [hzero_eq] at hzero_pos ⊢
    exact div_self hzero_pos.ne'
  · have hκ₁ : (s : ℝ) < ((1 : ℕ) : ℝ) := by simpa using hs₁
    rw [alohaMinAttemptRate_eq_alohaTiltedDerivB hb hp₀ le_rfl hs_pos hκ₁]
    set C := alohaSuccessTilt b p 1 s
    have hIic1 : Finset.Iic (1 : ℕ) = {0, 1} := by decide
    have hZ_eq : alohaTiltedPartition b p 1 0 C =
        1 + (poissonMeasure (Real.toNNReal (b * p))).real {1} * (Real.exp C - 1) := by
      rw [alohaTiltedPartition_eq_exp_add_sum]
      simp only [hIic1, zero_add, zero_mul, Real.exp_zero, sub_self, mul_zero,
        Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), Finset.sum_singleton,
        Nat.cast_zero, zero_add, Nat.cast_one, mul_one]
    have hnum_eq :
        (Real.toNNReal (b * p) : ℝ) * Real.exp 0 *
          Real.exp ((Real.toNNReal (b * p) : ℝ) * (Real.exp 0 - 1)) +
          ∑ k ∈ Finset.Iic (1 : ℕ),
            (k : ℝ) * (poissonMeasure (Real.toNNReal (b * p))).real {k} *
              (Real.exp ((0 + C) * (k : ℝ)) - Real.exp (0 * (k : ℝ))) =
          alohaTiltedPartition b p 1 0 C := by
      rw [hZ_eq, Real.coe_toNNReal _ (mul_pos hb hp₀).le, hbp]
      simp only [hIic1, Real.exp_zero, sub_self, mul_zero, mul_one, one_mul, zero_add,
        Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), Finset.sum_singleton,
        Nat.cast_zero, zero_mul, Nat.cast_one]
    rw [alohaTiltedDerivB_def, hnum_eq]
    exact div_self (alohaTiltedPartition_pos b p 1 0 C).ne'

/-- Pointwise erratum disproof at `κ = 1`: `a_{p_*}(s_{p_*}) < a_{p_*}(s)` fails for every
`s ∈ [0, 1) \ {s_{p_*}}`. -/
theorem not_alohaMinAttemptRate_gt_at_optimal_one {b s : ℝ} (hb : 0 < b)
    (hs : s ∈ Set.Ico 0 1 \ {alohaThroughputIB b (alohaOptimalProb b 1) 1}) :
    ¬ (alohaMinAttemptRate b (alohaOptimalProb b 1) 1
        (alohaThroughputIB b (alohaOptimalProb b 1) 1) <
      alohaMinAttemptRate b (alohaOptimalProb b 1) 1 s) := by
  have hp₀ : 0 < alohaOptimalProb b 1 := alohaOptimalProb_pos hb le_rfl
  rw [alohaMinAttemptRate_throughput hb hp₀ le_rfl, mul_alohaOptimalProb hb.ne' 1,
    alohaOptimalAttemptRate_one, alohaMinAttemptRate_eq_one_at_optimal_one hb hs.1.1 hs.1.2]
  exact lt_irrefl 1

/-- Non-vacuity of the optimal-`p_*` domain `[0, p_* b] \ {s_{p_*}}` at `κ = 1`. -/
theorem zero_mem_optimal_domain_at_one {b : ℝ} (hb : 0 < b) :
    (0 : ℝ) ∈ Set.Icc 0 (alohaOptimalProb b 1 * b) \
      {alohaThroughputIB b (alohaOptimalProb b 1) 1} ∧
    alohaThroughputIB b (alohaOptimalProb b 1) 1 ∈ Set.Ioo 0 (alohaOptimalProb b 1 * b) := by
  have hbp : alohaOptimalProb b 1 * b = 1 := by
    rw [mul_comm, mul_alohaOptimalProb hb.ne' 1, alohaOptimalAttemptRate_one]
  rw [hbp, alohaThroughputIB_optimal_one hb]
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  exact ⟨⟨⟨le_rfl, zero_le_one⟩, fun h ↦ hexp_pos.ne h⟩, hexp_pos, hexp_lt⟩

/-- Erratum disproof at `κ = 1`: `a_{p_*}(s) > a_{p_*}(s_{p_*})` fails on `[0, p_* b] \ {s_{p_*}}`
for every `0 < b`, witnessed by `s = 0`. -/
theorem not_forall_alohaMinAttemptRate_gt_thm115_at_one {b : ℝ} (hb : 0 < b) :
    ¬ ∀ s ∈ Set.Icc 0 (alohaOptimalProb b 1 * b) \
        {alohaThroughputIB b (alohaOptimalProb b 1) 1},
      alohaMinAttemptRate b (alohaOptimalProb b 1) 1
        (alohaThroughputIB b (alohaOptimalProb b 1) 1) <
      alohaMinAttemptRate b (alohaOptimalProb b 1) 1 s := by
  intro h
  have hmem := (zero_mem_optimal_domain_at_one hb).1
  have h0 : (0 : ℝ) ∈ Set.Ico 0 1 \ {alohaThroughputIB b (alohaOptimalProb b 1) 1} :=
    ⟨⟨le_rfl, zero_lt_one⟩, hmem.2⟩
  exact not_alohaMinAttemptRate_gt_at_optimal_one hb h0 (h 0 hmem)

/-- Erratum disproof at `κ = 1`: `a_{p_*}(s) > a_{p_*}(s_{p_*})` fails on `[0, b] \ {b p_*}` for
every `0 < b`, witnessed by `s = 0`. -/
theorem not_forall_alohaMinAttemptRate_gt_lem31_at_one {b : ℝ} (hb : 0 < b) :
    ¬ ∀ s ∈ Set.Icc 0 b \ {b * alohaOptimalProb b 1},
      alohaMinAttemptRate b (alohaOptimalProb b 1) 1
        (alohaThroughputIB b (alohaOptimalProb b 1) 1) <
      alohaMinAttemptRate b (alohaOptimalProb b 1) 1 s := by
  intro h
  have hbp : b * alohaOptimalProb b 1 = 1 := by
    rw [mul_alohaOptimalProb hb.ne' 1, alohaOptimalAttemptRate_one]
  have hmem : (0 : ℝ) ∈ Set.Icc 0 b \ {b * alohaOptimalProb b 1} :=
    ⟨⟨le_rfl, hb.le⟩, by simp [hbp]⟩
  have h0 : (0 : ℝ) ∈ Set.Ico 0 1 \ {alohaThroughputIB b (alohaOptimalProb b 1) 1} :=
    ⟨⟨le_rfl, zero_lt_one⟩, (zero_mem_optimal_domain_at_one hb).1.2⟩
  exact not_alohaMinAttemptRate_gt_at_optimal_one hb h0 (h 0 hmem)

/-! ### 3. Optimal `p = p_*` for `2 ≤ κ`, sharp domain repair, and `Lemma 3.1` errata -/

/-- Strict lower bound `1 < alohaOptimalAttemptRate κ` for all `2 ≤ κ`. -/
theorem one_lt_alohaOptimalAttemptRate_of_two_le {κ : ℕ} (hκ : 2 ≤ κ) :
    1 < alohaOptimalAttemptRate κ := by
  rcases eq_or_lt_of_le hκ with rfl | hκ₃
  · have h2 := sub_one_lt_alohaOptimalAttemptRate_of_le_three (κ := 2) (by decide) (by decide)
    norm_num at h2
    exact h2
  · have hlow := rpow_sub_one_div_le_alohaOptimalAttemptRate (κ := κ) (i := 1) (by omega)
    have hκ1 : (2 : ℝ) ≤ ((κ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ κ - 1)
    have hexp : 0 < 1 - 1 / ((κ - 1 : ℕ) : ℝ) := by
      have : 1 / ((κ - 1 : ℕ) : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hκ1
      linarith
    have hpow : (1 : ℝ) < (((1 : ℕ) : ℝ) + 1) ^ (1 - 1 / ((κ - 1 : ℕ) : ℝ)) :=
      Real.one_lt_rpow (by norm_num) hexp
    exact hpow.trans_le hlow

private lemma nat_factorial_le_pow (i : ℕ) : i.factorial ≤ i ^ i := by
  induction i with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left (k + 1) (ih.trans (Nat.pow_le_pow_left (Nat.le_succ k) k))

private lemma nat_factorial_mul_pow_le {i κ : ℕ} (hi : i ≤ κ) :
    i.factorial * (i + 1) ^ (κ - i) ≤ κ.factorial := by
  induction κ, hi using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [show k + 1 - i = (k - i) + 1 by omega, pow_succ, ← mul_assoc, Nat.factorial_succ,
      mul_comm (k + 1) k.factorial]
    exact Nat.mul_le_mul ih (by omega)

private lemma nat_factorial_pow_lt_of_lt {i κ : ℕ} (hi₀ : 1 ≤ i) (hiκ : i < κ) :
    i.factorial ^ κ < κ.factorial ^ i := by
  have h1 : i.factorial ^ (κ - i) ≤ i ^ (i * (κ - i)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (nat_factorial_le_pow i) (κ - i)
  have h2 : i ^ (i * (κ - i)) < (i + 1) ^ (i * (κ - i)) :=
    Nat.pow_lt_pow_left (Nat.lt_succ_self i) (Nat.mul_ne_zero (by omega) (by omega))
  have h3 : (i.factorial * (i + 1) ^ (κ - i)) ^ i ≤ κ.factorial ^ i :=
    Nat.pow_le_pow_left (nat_factorial_mul_pow_le hiκ.le) i
  calc i.factorial ^ κ
      = i.factorial ^ i * i.factorial ^ (κ - i) := by
          rw [← pow_add, Nat.add_sub_of_le hiκ.le]
    _ ≤ i.factorial ^ i * i ^ (i * (κ - i)) :=
          Nat.mul_le_mul_left _ h1
    _ < i.factorial ^ i * (i + 1) ^ (i * (κ - i)) :=
          Nat.mul_lt_mul_of_pos_left h2 (pow_pos (Nat.factorial_pos i) i)
    _ = (i.factorial * (i + 1) ^ (κ - i)) ^ i := by
          rw [mul_pow, mul_comm i (κ - i), pow_mul]
    _ ≤ κ.factorial ^ i := h3

/-- Strict factorial bound `κ! < (alohaOptimalAttemptRate κ) ^ κ` for all `2 ≤ κ`. -/
theorem factorial_lt_alohaOptimalAttemptRate_pow_of_two_le {κ : ℕ} (hκ : 2 ≤ κ) :
    (κ.factorial : ℝ) < (alohaOptimalAttemptRate κ) ^ κ := by
  have hκ₁ : 1 ≤ κ := by omega
  have hfac_pos : (0 : ℝ) < (κ.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos κ)
  have hκ_pos : (0 : ℝ) < (κ : ℝ) := Nat.cast_pos.mpr hκ₁
  set a : ℝ := (κ.factorial : ℝ) ^ (1 / (κ : ℝ))
  have ha₀ : 0 < a := Real.rpow_pos_of_pos hfac_pos _
  have ha_pow : a ^ κ = (κ.factorial : ℝ) := by
    rw [← Real.rpow_natCast a κ, ← Real.rpow_mul hfac_pos.le,
      one_div_mul_cancel hκ_pos.ne', Real.rpow_one]
  have hterm_gt : ∀ i ∈ Finset.range κ, 1 ≤ i → 1 < a ^ i / (i.factorial : ℝ) := by
    intro i hi hi₀
    have hnat : (i.factorial : ℝ) ^ κ < (κ.factorial : ℝ) ^ i := by
      exact_mod_cast nat_factorial_pow_lt_of_lt hi₀ (Finset.mem_range.mp hi)
    have hpow_gt : 1 < (a ^ i / (i.factorial : ℝ)) ^ κ := by
      rw [div_pow, ← pow_mul, mul_comm i κ, pow_mul, ha_pow]
      exact (one_lt_div (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos i)) κ)).mpr hnat
    by_contra hle
    exact hpow_gt.not_ge (pow_le_one₀ (by positivity) (not_lt.mp hle))
  have hterm_ge : ∀ i ∈ Finset.range κ, (1 : ℝ) ≤ a ^ i / (i.factorial : ℝ) := fun i hi ↦ by
    rcases Nat.eq_zero_or_pos i with rfl | hi₀
    · simp
    · exact (hterm_gt i hi hi₀).le
  have hsum_gt : (κ : ℝ) < ∑ i ∈ Finset.range κ, a ^ i / (i.factorial : ℝ) := by
    have h1 : (κ : ℝ) = ∑ _ ∈ Finset.range κ, (1 : ℝ) := by simp
    rw [h1]
    exact Finset.sum_lt_sum hterm_ge
      ⟨1, Finset.mem_range.mpr hκ, hterm_gt 1 (Finset.mem_range.mpr hκ) le_rfl⟩
  have hdiv_eq : a ^ κ / ((κ - 1).factorial : ℝ) = (κ : ℝ) := by
    rw [ha_pow]
    have hκ_eq : κ.factorial = κ * (κ - 1).factorial := by
      conv_lhs => rw [← Nat.sub_add_cancel hκ₁, Nat.factorial_succ, Nat.sub_add_cancel hκ₁]
    rw [hκ_eq, Nat.cast_mul, mul_div_cancel_right₀ _
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (κ - 1)))]
  have ha_lt : a < alohaOptimalAttemptRate κ :=
    lt_alohaOptimalAttemptRate_of_throughputDerivFactor_pos hκ₁ ha₀ (by linarith)
  rw [← ha_pow]
  exact pow_lt_pow_left₀ ha_lt ha₀.le (by omega)

/-- Difference identity `∂_B φ(0, C) - b p = (∑_{k ≤ κ} q_k (e^{C k} - 1)(k - b p)) / Z(0, C)`. -/
theorem alohaTiltedDerivB_zero_sub_mul_eq {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p) (κ : ℕ)
    (C : ℝ) :
    alohaTiltedDerivB b p κ 0 C - b * p =
      (∑ k ∈ Finset.Iic κ,
        (poissonMeasure (Real.toNNReal (b * p))).real {k} *
          (Real.exp (C * (k : ℝ)) - 1) * ((k : ℝ) - b * p)) /
        alohaTiltedPartition b p κ 0 C := by
  have hZ_pos : 0 < alohaTiltedPartition b p κ 0 C := alohaTiltedPartition_pos b p κ 0 C
  have hr : (Real.toNNReal (b * p) : ℝ) = b * p := Real.coe_toNNReal _ (mul_nonneg hb hp)
  have hZ_eq : alohaTiltedPartition b p κ 0 C =
      1 + ∑ k ∈ Finset.Iic κ, (poissonMeasure (Real.toNNReal (b * p))).real {k} *
        (Real.exp (C * (k : ℝ)) - 1) := by
    rw [alohaTiltedPartition_eq_exp_add_sum]
    simp only [zero_mul, Real.exp_zero, sub_self, mul_zero, zero_add]
  rw [alohaTiltedDerivB_def, div_sub' hZ_pos.ne']
  congr 1
  rw [hZ_eq, hr]
  simp only [zero_add, zero_mul, Real.exp_zero, sub_self, mul_zero, mul_one]
  rw [add_mul, one_mul, Finset.sum_mul, add_sub_add_comm, sub_self, zero_add,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- For `2 ≤ κ`, `p = alohaOptimalProb b κ`, and every `C ≠ 0`, `∂_B φ(0, C) > b * p_*`. -/
theorem alohaTiltedDerivB_zero_sub_mul_gt_zero_of_two_le {b : ℝ} (hb : 0 < b) {κ : ℕ}
    (hκ : 2 ≤ κ) {C : ℝ} (hC : C ≠ 0) :
    0 < alohaTiltedDerivB b (alohaOptimalProb b κ) κ 0 C - b * alohaOptimalProb b κ := by
  let p := alohaOptimalProb b κ
  have hκ₁ : 1 ≤ κ := by omega
  have hp₀ : 0 < p := alohaOptimalProb_pos hb hκ₁
  have hbp : b * p = alohaOptimalAttemptRate κ := mul_alohaOptimalProb hb.ne' κ
  let q := fun k : ℕ ↦ (poissonMeasure (Real.toNNReal (b * p))).real {k}
  let g : ℝ → ℝ := fun C' ↦ ∑ k ∈ Finset.Iic κ, q k * (Real.exp (C' * (k : ℝ)) - 1) *
    ((k : ℝ) - b * p)
  have hg_deriv : ∀ C' : ℝ,
      HasDerivAt g (∑ k ∈ Finset.Iic κ, (k : ℝ) * q k * Real.exp (C' * (k : ℝ)) *
        ((k : ℝ) - b * p)) C' := by
    intro C'
    convert HasDerivAt.fun_sum fun k (_ : k ∈ Finset.Iic κ) ↦
      (((((hasDerivAt_id' C').mul_const (k : ℝ)).exp).sub_const 1).const_mul (q k)).mul_const
        ((k : ℝ) - b * p) using 1
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [one_mul]; ring
  have hsum_zero : ∑ k ∈ Finset.Iic κ, (k : ℝ) * q k * ((k : ℝ) - b * p) = 0 := by
    have hbc0 : alohaTiltedDerivBC b p κ 0 0 = 0 := by
      rw [alohaTiltedDerivBC_zero_zero hb hp₀ hκ₁, (hasDerivAt_alohaThroughputIB b p hκ₁).deriv,
        hbp, sub_eq_zero.mpr (alohaOptimalAttemptRate_eq hκ₁).symm]
      ring
    have hbc_eq : alohaTiltedDerivBC b p κ 0 0 =
        ∑ k ∈ Finset.Iic κ, (k : ℝ) * q k * ((k : ℝ) - b * p) := by
      rw [alohaTiltedDerivBC_zero hb.le hp₀.le κ 0, alohaTiltedPartition_zero_zero]
      simp only [zero_mul, Real.exp_zero, mul_one, sub_self, mul_zero, Finset.sum_const_zero,
        add_zero, one_pow, div_one, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    exact hbc_eq.symm.trans hbc0
  have ha_gt1 : (1 : ℝ) < b * p := by rw [hbp]; exact one_lt_alohaOptimalAttemptRate_of_two_le hκ
  have hr : 0 < Real.toNNReal (b * p) := Real.toNNReal_pos.mpr (mul_pos hb hp₀)
  have hq1_pos : 0 < q 1 := poissonMeasure_real_singleton_pos 1 hr
  have hdiff : ∀ C' : ℝ,
      ∑ k ∈ Finset.Iic κ, (k : ℝ) * q k * Real.exp (C' * (k : ℝ)) * ((k : ℝ) - b * p) =
      ∑ k ∈ Finset.Iic κ, (k : ℝ) * q k * (Real.exp (C' * (k : ℝ)) -
        Real.exp (C' * (b * p))) * ((k : ℝ) - b * p) := fun C' ↦ by
    have hzero : Real.exp (C' * (b * p)) *
        ∑ k ∈ Finset.Iic κ, (k : ℝ) * q k * ((k : ℝ) - b * p) = 0 := by
      rw [hsum_zero, mul_zero]
    rw [← sub_zero (∑ k ∈ Finset.Iic κ, (k : ℝ) * q k * Real.exp (C' * (k : ℝ)) *
      ((k : ℝ) - b * p)), ← hzero, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hg0 : g 0 = 0 := by simp [g]
  have hg_pos : 0 < g C := by
    rcases lt_or_gt_of_ne hC with hC_neg | hC_pos
    · have hanti : StrictAntiOn g (Set.Iic 0) := by
        refine strictAntiOn_of_deriv_neg (convex_Iic 0)
          (fun C' _ ↦ (hg_deriv C').continuousAt.continuousWithinAt) fun C' hC' ↦ ?_
        rw [interior_Iic] at hC'
        rw [(hg_deriv C').deriv, hdiff]
        have hle0 : ∀ k ∈ Finset.Iic κ,
            (k : ℝ) * q k * (Real.exp (C' * (k : ℝ)) - Real.exp (C' * (b * p))) *
              ((k : ℝ) - b * p) ≤ 0 := fun k _ ↦ by
          have hk0 : 0 ≤ (k : ℝ) * q k := mul_nonneg (Nat.cast_nonneg k) measureReal_nonneg
          have hsign : (Real.exp (C' * (k : ℝ)) - Real.exp (C' * (b * p))) *
              ((k : ℝ) - b * p) ≤ 0 := by
            rcases le_total (k : ℝ) (b * p) with hle | hge
            · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (Real.exp_le_exp.mpr
                (mul_le_mul_of_nonpos_left hle hC'.le))) (sub_nonpos.mpr hle)
            · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.exp_le_exp.mpr
                (mul_le_mul_of_nonpos_left hge hC'.le))) (sub_nonneg.mpr hge)
          simpa [mul_assoc] using mul_nonpos_of_nonneg_of_nonpos hk0 hsign
        have hlt1 : ((1 : ℕ) : ℝ) * q 1 *
            (Real.exp (C' * ((1 : ℕ) : ℝ)) - Real.exp (C' * (b * p))) *
              (((1 : ℕ) : ℝ) - b * p) < 0 := by
          have hexp : 0 < Real.exp (C' * (1 : ℝ)) - Real.exp (C' * (b * p)) :=
            sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left ha_gt1 hC'))
          simpa using mul_neg_of_pos_of_neg (mul_pos hq1_pos hexp) (sub_neg.mpr ha_gt1)
        simpa using Finset.sum_lt_sum (fun k hk ↦ hle0 k hk)
          ⟨1, Finset.mem_Iic.mpr hκ₁, hlt1⟩
      rw [← hg0]
      exact hanti hC_neg.le le_rfl hC_neg
    · have hmono : StrictMonoOn g (Set.Ici 0) := by
        refine strictMonoOn_of_deriv_pos (convex_Ici 0)
          (fun C' _ ↦ (hg_deriv C').continuousAt.continuousWithinAt) fun C' hC' ↦ ?_
        rw [interior_Ici] at hC'
        rw [(hg_deriv C').deriv, hdiff]
        have hge0 : ∀ k ∈ Finset.Iic κ,
            0 ≤ (k : ℝ) * q k * (Real.exp (C' * (k : ℝ)) - Real.exp (C' * (b * p))) *
              ((k : ℝ) - b * p) := fun k _ ↦ by
          have hk0 : 0 ≤ (k : ℝ) * q k := mul_nonneg (Nat.cast_nonneg k) measureReal_nonneg
          have hsign : 0 ≤ (Real.exp (C' * (k : ℝ)) - Real.exp (C' * (b * p))) *
              ((k : ℝ) - b * p) := by
            rcases le_total (k : ℝ) (b * p) with hle | hge
            · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_left hle hC'.le))) (sub_nonpos.mpr hle)
            · exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_left hge hC'.le))) (sub_nonneg.mpr hge)
          simpa [mul_assoc] using mul_nonneg hk0 hsign
        have hgt1 : 0 < ((1 : ℕ) : ℝ) * q 1 *
            (Real.exp (C' * ((1 : ℕ) : ℝ)) - Real.exp (C' * (b * p))) *
              (((1 : ℕ) : ℝ) - b * p) := by
          have hexp : Real.exp (C' * (1 : ℝ)) - Real.exp (C' * (b * p)) < 0 :=
            sub_neg.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left ha_gt1 hC'))
          simpa [mul_assoc] using mul_pos hq1_pos
            (mul_pos_of_neg_of_neg hexp (sub_neg.mpr ha_gt1))
        exact Finset.sum_pos' (fun k hk ↦ hge0 k hk) ⟨1, Finset.mem_Iic.mpr hκ₁, hgt1⟩
      rw [← hg0]
      exact hmono le_rfl hC_pos.le hC_pos
  rw [alohaTiltedDerivB_zero_sub_mul_eq hb.le hp₀.le κ C]
  exact div_pos hg_pos (alohaTiltedPartition_pos b p κ 0 C)

private lemma alohaThroughputIB_eq_mul_sum_poisson {b p : ℝ} (hb : 0 < b) (hp : 0 < p) {κ : ℕ}
    (hκ : 1 ≤ κ) :
    alohaThroughputIB b p κ =
      b * p * ∑ i ∈ Finset.range κ, (poissonMeasure (Real.toNNReal (b * p))).real {i} := by
  rw [alohaThroughputIB_eq_mul_sum_range b p hκ, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [poissonMeasure_real_singleton, Real.coe_toNNReal _ (mul_pos hb hp).le]; ring

/-- Sharp optimal-`p_*` theorem for `2 ≤ κ`: `a_{p_*}(s_{p_*}) < a_{p_*}(s)` for every
`s ∈ [0, κ) \ {s_{p_*}}`. -/
theorem alohaMinAttemptRate_gt_at_optimal_of_two_le {b s : ℝ} (hb : 0 < b) {κ : ℕ}
    (hκ : 2 ≤ κ)
    (hs : s ∈ Set.Ico 0 (κ : ℝ) \ {alohaThroughputIB b (alohaOptimalProb b κ) κ}) :
    alohaMinAttemptRate b (alohaOptimalProb b κ) κ
        (alohaThroughputIB b (alohaOptimalProb b κ) κ) <
      alohaMinAttemptRate b (alohaOptimalProb b κ) κ s := by
  let p := alohaOptimalProb b κ
  have hκ₁ : 1 ≤ κ := by omega
  have hp₀ : 0 < p := alohaOptimalProb_pos hb hκ₁
  rw [alohaMinAttemptRate_throughput hb hp₀ hκ₁]
  rcases eq_or_lt_of_le hs.1.1 with rfl | hs_pos
  · rw [← sub_pos, alohaMinAttemptRate_zero_sub hb hp₀ κ]
    let r := Real.toNNReal (b * p)
    let q := fun k : ℕ ↦ (poissonMeasure r).real {k}
    have hbp : b * p = alohaOptimalAttemptRate κ := mul_alohaOptimalProb hb.ne' κ
    have hsplit1 : (∑ k ∈ Finset.Iic κ, q k) = q 0 + ∑ k ∈ Finset.Icc 1 κ, q k := by
      have hIic0 : Finset.Iic κ = insert 0 (Finset.Icc 1 κ) := by
        ext k; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hIic0, Finset.sum_insert (by simp)]
    have hsplit2 : (∑ k ∈ Finset.Iic κ, q k) = (∑ k ∈ Finset.range κ, q k) + q κ := by
      rw [← Nat.range_succ_eq_Iic, Finset.sum_range_succ]
    have hnum_eq :
        b * p * (∑ k ∈ Finset.Icc 1 κ, q k) - alohaThroughputIB b p κ = b * p * (q κ - q 0) := by
      rw [alohaThroughputIB_eq_mul_sum_poisson hb hp₀ hκ₁]
      change b * p * (∑ k ∈ Finset.Icc 1 κ, q k) - b * p * ∑ i ∈ Finset.range κ, q i = _
      rw [show ∑ k ∈ Finset.Icc 1 κ, q k = (∑ k ∈ Finset.range κ, q k) + q κ - q 0 by linarith]
      ring
    have hq_lt : q 0 < q κ := by
      dsimp only [q, r]
      rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton,
        Real.coe_toNNReal _ (mul_pos hb hp₀).le, hbp, pow_zero, Nat.factorial_zero, Nat.cast_one,
        mul_one, div_one]
      have hdiv : 1 < (alohaOptimalAttemptRate κ) ^ κ / (κ.factorial : ℝ) :=
        (one_lt_div (Nat.cast_pos.mpr (Nat.factorial_pos κ))).mpr
          (factorial_lt_alohaOptimalAttemptRate_pow_of_two_le hκ)
      simpa [mul_div_assoc] using
        mul_lt_mul_of_pos_left hdiv (Real.exp_pos (-alohaOptimalAttemptRate κ))
    rw [hnum_eq]
    exact div_pos (mul_pos (mul_pos hb hp₀) (sub_pos.mpr hq_lt))
      (alohaZeroSuccessProb_pos hb.le hp₀.le κ)
  · rw [alohaMinAttemptRate_eq_alohaTiltedDerivB hb hp₀ hκ₁ hs_pos hs.1.2, ← sub_pos]
    exact alohaTiltedDerivB_zero_sub_mul_gt_zero_of_two_le hb hκ
      (alohaSuccessTilt_ne_zero hb hp₀ hκ₁ hs_pos hs.1.2 hs.2)

/-- Specialization of the sharp `2 ≤ κ` theorem to `[0, p_* b] \ {s_{p_*}} ⊆ [0, κ) \ {s_{p_*}}`.
-/
theorem alohaMinAttemptRate_gt_at_optimal_Icc_of_two_le {b s : ℝ} (hb : 0 < b) {κ : ℕ}
    (hκ : 2 ≤ κ)
    (hs : s ∈ Set.Icc 0 (alohaOptimalProb b κ * b) \
      {alohaThroughputIB b (alohaOptimalProb b κ) κ}) :
    alohaMinAttemptRate b (alohaOptimalProb b κ) κ
        (alohaThroughputIB b (alohaOptimalProb b κ) κ) <
      alohaMinAttemptRate b (alohaOptimalProb b κ) κ s := by
  have hlt : alohaOptimalProb b κ * b < (κ : ℝ) := by
    rw [mul_comm, mul_alohaOptimalProb hb.ne' κ]
    exact alohaOptimalAttemptRate_lt hκ
  exact alohaMinAttemptRate_gt_at_optimal_of_two_le hb hκ
    ⟨⟨hs.1.1, hs.1.2.trans_lt hlt⟩, hs.2⟩

/-- Strict upper bound `alohaThroughputIB b p κ < b * p` for `0 < b`, `0 < p`, and `1 ≤ κ`. -/
theorem alohaThroughputIB_lt_mul {b p : ℝ} (hb : 0 < b) (hp : 0 < p) {κ : ℕ} (hκ : 1 ≤ κ) :
    alohaThroughputIB b p κ < b * p := by
  let r := Real.toNNReal (b * p)
  have hr : 0 < r := Real.toNNReal_pos.mpr (mul_pos hb hp)
  let q := fun k : ℕ ↦ (poissonMeasure r).real {k}
  have hsum_lt1 : ∑ i ∈ Finset.range κ, q i < 1 := by
    have hsplit : ∑ i ∈ Finset.range κ, q i + q κ = ∑ k ∈ Finset.Iic κ, q k := by
      rw [← Nat.range_succ_eq_Iic, Finset.sum_range_succ]
    have hle1 : ∑ k ∈ Finset.Iic κ, q k ≤ 1 := by
      dsimp only [q]
      rw [sum_measureReal_singleton]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have hqκ : 0 < q κ := poissonMeasure_real_singleton_pos κ hr
    linarith
  rw [alohaThroughputIB_eq_mul_sum_poisson hb hp hκ]
  exact mul_lt_of_lt_one_right (mul_pos hb hp) hsum_lt1

/-- Infeasibility of `alohaJointRateLIB` above `κ`: `alohaJointRateLIB b p κ a s = ⊤` for
`κ < s`. -/
theorem alohaJointRateLIB_eq_top_of_gt (b p : ℝ) {κ : ℕ} {a s : ℝ} (hs : (κ : ℝ) < s) :
    alohaJointRateLIB b p κ a s = ⊤ := by
  rw [alohaJointRateLIB_eq_iInf]
  refine iInf_eq_top.mpr fun μ ↦ iInf_eq_top.mpr fun ⟨_, _, hμ_s⟩ ↦ ?_
  have hle : ∑ k ∈ Finset.Iic κ, (k : ℝ) * (μ : Measure ℕ).real {k} ≤ (κ : ℝ) := by
    calc ∑ k ∈ Finset.Iic κ, (k : ℝ) * (μ : Measure ℕ).real {k}
        ≤ ∑ k ∈ Finset.Iic κ, (κ : ℝ) * (μ : Measure ℕ).real {k} :=
          Finset.sum_le_sum fun k hk ↦
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_Iic.mp hk)) measureReal_nonneg
      _ = (κ : ℝ) * ∑ k ∈ Finset.Iic κ, (μ : Measure ℕ).real {k} := (Finset.mul_sum _ _ _).symm
      _ ≤ (κ : ℝ) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg κ)
          rw [sum_measureReal_singleton]
          exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      _ = (κ : ℝ) := mul_one _
  linarith

/-- Infeasibility of `alohaSuccessRateLIB` above `κ`: `alohaSuccessRateLIB b p κ s = ⊤` for
`κ < s`. -/
theorem alohaSuccessRateLIB_eq_top_of_gt (b p : ℝ) {κ : ℕ} {s : ℝ} (hs : (κ : ℝ) < s) :
    alohaSuccessRateLIB b p κ s = ⊤ := by
  rw [alohaSuccessRateLIB_def]
  exact iInf_eq_top.mpr fun a ↦ alohaJointRateLIB_eq_top_of_gt b p hs

/-- Fallback value `alohaMinAttemptRate b p κ s = 0` when `κ < s` (infeasible throughput). -/
theorem alohaMinAttemptRate_eq_zero_of_gt (b p : ℝ) {κ : ℕ} {s : ℝ} (hs : (κ : ℝ) < s) :
    alohaMinAttemptRate b p κ s = 0 := by
  have hno : ¬ ∃ a : ℝ, alohaJointRateLIB b p κ a s = alohaSuccessRateLIB b p κ s ∧
      alohaJointRateLIB b p κ a s ≠ ⊤ := by
    rintro ⟨a, _, hne⟩
    exact hne (alohaJointRateLIB_eq_top_of_gt b p hs)
  rw [alohaMinAttemptRate_def, dite_eq_right hno]

/-- Erratum disproof (i) for the domain `[0, b] \ {b p_*}`: whenever `s_{p_*} ≤ b`,
`s_{p_*} ∈ [0, b] \ {b p_*}` because `s_{p_*} < b p_*`, yet `a_{p_*}(s_{p_*}) < a_{p_*}(s_{p_*})`
fails. -/
theorem not_alohaMinAttemptRate_gt_at_throughput {b : ℝ} (hb : 0 < b) {κ : ℕ} (hκ : 1 ≤ κ)
    (hsb : alohaThroughputIB b (alohaOptimalProb b κ) κ ≤ b) :
    ¬ ∀ s ∈ Set.Icc 0 b \ {b * alohaOptimalProb b κ},
      alohaMinAttemptRate b (alohaOptimalProb b κ) κ
          (alohaThroughputIB b (alohaOptimalProb b κ) κ) <
        alohaMinAttemptRate b (alohaOptimalProb b κ) κ s := by
  intro h
  let s₀ := alohaThroughputIB b (alohaOptimalProb b κ) κ
  have hp₀ : 0 < alohaOptimalProb b κ := alohaOptimalProb_pos hb hκ
  have hs₀_pos : 0 < s₀ := (alohaThroughputIB_mem_Ioo hb hp₀ hκ).1
  have hs₀_ne : s₀ ≠ b * alohaOptimalProb b κ :=
    (alohaThroughputIB_lt_mul hb hp₀ hκ).ne
  have hmem : s₀ ∈ Set.Icc 0 b \ {b * alohaOptimalProb b κ} := ⟨⟨hs₀_pos.le, hsb⟩, hs₀_ne⟩
  exact lt_irrefl _ (h s₀ hmem)

/-- Erratum disproof (ii) for the domain `[0, b] \ {b p_*}`: for every `s ∈ (κ, b]`,
`s ∈ [0, b] \ {b p_*}` and `a_{p_*}(s) = 0 < b p_* = a_{p_*}(s_{p_*})`. -/
theorem not_alohaMinAttemptRate_gt_above_kappa {b s : ℝ} (hb : 0 < b) {κ : ℕ} (hκ : 1 ≤ κ)
    (hsκ : (κ : ℝ) < s) (hsb : s ≤ b) :
    s ∈ Set.Icc 0 b \ {b * alohaOptimalProb b κ} ∧
      alohaMinAttemptRate b (alohaOptimalProb b κ) κ s <
        alohaMinAttemptRate b (alohaOptimalProb b κ) κ
          (alohaThroughputIB b (alohaOptimalProb b κ) κ) ∧
      ¬ (alohaMinAttemptRate b (alohaOptimalProb b κ) κ
          (alohaThroughputIB b (alohaOptimalProb b κ) κ) <
        alohaMinAttemptRate b (alohaOptimalProb b κ) κ s) := by
  have hp₀ : 0 < alohaOptimalProb b κ := alohaOptimalProb_pos hb hκ
  have ha_le : b * alohaOptimalProb b κ ≤ (κ : ℝ) := by
    rw [mul_alohaOptimalProb hb.ne' κ]
    exact alohaOptimalAttemptRate_le hκ
  have hmem : s ∈ Set.Icc 0 b \ {b * alohaOptimalProb b κ} :=
    ⟨⟨(Nat.cast_nonneg κ).trans hsκ.le, hsb⟩, fun h ↦ by
      rw [Set.mem_singleton_iff] at h
      linarith⟩
  have h0 : alohaMinAttemptRate b (alohaOptimalProb b κ) κ s = 0 :=
    alohaMinAttemptRate_eq_zero_of_gt b (alohaOptimalProb b κ) hsκ
  have hval : 0 < alohaMinAttemptRate b (alohaOptimalProb b κ) κ
      (alohaThroughputIB b (alohaOptimalProb b κ) κ) := by
    rw [alohaMinAttemptRate_throughput hb hp₀ hκ]
    exact mul_pos hb hp₀
  have hlt : alohaMinAttemptRate b (alohaOptimalProb b κ) κ s <
      alohaMinAttemptRate b (alohaOptimalProb b κ) κ
        (alohaThroughputIB b (alohaOptimalProb b κ) κ) := by
    rwa [h0]
  exact ⟨hmem, hlt, not_lt.mpr hlt.le⟩

/-- Universal erratum disproof (ii) on `[0, b] \ {b p_*}`: whenever `κ < b`, `s = b` belongs to
`[0, b] \ {b p_*}` and violates `a_{p_*}(s) > a_{p_*}(s_{p_*})`. -/
theorem not_forall_alohaMinAttemptRate_gt_above_kappa {b : ℝ} (hb : 0 < b) {κ : ℕ} (hκ : 1 ≤ κ)
    (hbκ : (κ : ℝ) < b) :
    ¬ ∀ s ∈ Set.Icc 0 b \ {b * alohaOptimalProb b κ},
      alohaMinAttemptRate b (alohaOptimalProb b κ) κ
          (alohaThroughputIB b (alohaOptimalProb b κ) κ) <
        alohaMinAttemptRate b (alohaOptimalProb b κ) κ s := by
  intro h
  obtain ⟨hmem, _, hnot⟩ := not_alohaMinAttemptRate_gt_above_kappa hb hκ hbκ le_rfl
  exact hnot (h b hmem)

/-- Non-vacuity of the sharp `2 ≤ κ` domain `[0, p_* b] \ {s_{p_*}}` and interior membership
`s_{p_*} ∈ (0, p_* b)`. -/
theorem nonempty_optimal_domain_of_two_le {b : ℝ} (hb : 0 < b) {κ : ℕ} (hκ : 2 ≤ κ) :
    (0 : ℝ) ∈ Set.Icc 0 (alohaOptimalProb b κ * b) \
      {alohaThroughputIB b (alohaOptimalProb b κ) κ} ∧
    alohaOptimalProb b κ * b ∈ Set.Icc 0 (alohaOptimalProb b κ * b) \
      {alohaThroughputIB b (alohaOptimalProb b κ) κ} ∧
    alohaThroughputIB b (alohaOptimalProb b κ) κ ∈ Set.Ioo 0 (alohaOptimalProb b κ * b) := by
  have hκ₁ : 1 ≤ κ := by omega
  have hp₀ : 0 < alohaOptimalProb b κ := alohaOptimalProb_pos hb hκ₁
  have hs_pos : 0 < alohaThroughputIB b (alohaOptimalProb b κ) κ :=
    (alohaThroughputIB_mem_Ioo hb hp₀ hκ₁).1
  have hs_lt : alohaThroughputIB b (alohaOptimalProb b κ) κ < alohaOptimalProb b κ * b := by
    rw [mul_comm]
    exact alohaThroughputIB_lt_mul hb hp₀ hκ₁
  have hbp_pos : 0 < alohaOptimalProb b κ * b := mul_pos hp₀ hb
  exact ⟨⟨⟨le_rfl, hbp_pos.le⟩, hs_pos.ne⟩, ⟨⟨hbp_pos.le, le_rfl⟩, hs_lt.ne'⟩, hs_pos, hs_lt⟩

end Papers.arxiv_2301_08180
