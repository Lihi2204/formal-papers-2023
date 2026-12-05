module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin-Martin Aigner, Andreas Bärmann,
   Kristin Braun, Frauke Liers, Sebastian Pokutta, Oskar Schneider, Kartikey Sharma, Sebastian
   Tschuppik, "Data-driven Distributionally Robust Optimization over Time", arXiv:2304.05377v1,
   https://arxiv.org/abs/2304.05377. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_05377.AmbiguitySets

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Probability.Independence.InfinitePi

/-!
# Confidence-Interval Path-Length Bounds and Erratum 1 Analysis

This module formalizes Section 3.2 and Appendix A.2 of Aigner et al.
(*Data-driven Distributionally Robust Optimization over Time*, `arXiv:2304.05377v1`) for
confidence-interval ambiguity sets, together with explicit Lean counterexamples to Erratum 1:

1. **Repaired Gaussian tail and interval diameter bounds**: `lemma_bounded_tail_gaussian` and
   `lemma_shrinking_interval` (plus supremum-diameter `sSup_l2Norm_ciAmbiguitySet_le`) restore the
   missing $\sqrt{6\delta}$ denominator in the logarithmic factor.
2. **Analytic path-length bounds and growth rates**: `ciPathBound` (`o(T)` via
   `ciPathBound_div_tendsto_zero`) and `ciLinearPathBound`, with nonnegativity lemmas.
3. **High-probability path-length bounds**: `lemma_shrinking_difference_ci`,
   `lemma_all_path_lengths_ci`, `thm_path_length_bounds_ci`, and
   `thm_path_length_bounds_ci_infinite`.
4. **Erratum 1 counterexamples**: `erratum_bounded_tail_gaussian_counterexample`,
   `erratum_shrinking_interval_counterexample`, and `erratum_ci_path_lengths_counterexample` on a
   genuine i.i.d. uniform binary data stream.

## Main declarations

- `Papers.«arxiv-2304.05377».lemma_bounded_tail_gaussian`,
  `Papers.«arxiv-2304.05377».lemma_shrinking_interval`,
  `Papers.«arxiv-2304.05377».sSup_l2Norm_ciAmbiguitySet_le`,
  `Papers.«arxiv-2304.05377».l2Norm_sub_center_ciAmbiguitySet_le`
- `Papers.«arxiv-2304.05377».ciPathBound`, `Papers.«arxiv-2304.05377».ciPathBound_def`,
  `Papers.«arxiv-2304.05377».ciPathBound_nonneg`,
  `Papers.«arxiv-2304.05377».ciPathBound_div_tendsto_zero`,
  `Papers.«arxiv-2304.05377».ciLinearPathBound`,
  `Papers.«arxiv-2304.05377».ciLinearPathBound_def`,
  `Papers.«arxiv-2304.05377».ciLinearPathBound_nonneg`
- `Papers.«arxiv-2304.05377».lemma_shrinking_difference_ci`,
  `Papers.«arxiv-2304.05377».lemma_all_path_lengths_ci`,
  `Papers.«arxiv-2304.05377».thm_path_length_bounds_ci`,
  `Papers.«arxiv-2304.05377».thm_path_length_bounds_ci_infinite`
- `Papers.«arxiv-2304.05377».erratum_bounded_tail_gaussian_counterexample`,
  `Papers.«arxiv-2304.05377».erratum_shrinking_interval_counterexample`,
  `Papers.«arxiv-2304.05377».erratum_ci_path_lengths_counterexample`

## Source correspondence

Anchored to `dro_via_online_learning.tex` Section 3.2 and
`extension.tex` Appendix A.2 (all theorems formalized under standard Lean axioms):

- `lemma:bounded_tail_gaussian`: `lemma_bounded_tail_gaussian` (repaired) and
  `erratum_bounded_tail_gaussian_counterexample`
- `Lemma:shrinking_interval`: `lemma_shrinking_interval` (repaired) and
  `erratum_shrinking_interval_counterexample`
- `lemma:shrinking_difference`: `lemma_shrinking_difference_ci` (and unconditional empirical
  `lemma_shrinking_difference_ci_seq` in `OnlineRegretBounds.lean`, repaired)
- `lemma:all_path_lengths` (1), `thm:path_length_bounds` (1): `lemma_all_path_lengths_ci`,
  `thm_path_length_bounds_ci`, `thm_path_length_bounds_ci_infinite`,
  `erratum_ci_path_lengths_counterexample` (and unconditional empirical `*_ci_seq` versions in
  `OnlineRegretBounds.lean`)

## Formalization notes

1. **Note 1 (Confidence-interval tail factor $\sqrt{6\delta}$)**: In `extension.tex`
   (Lemma 6.5), the preprint asserts $\pi^2 t^2 - 3\delta \ge 1$ and
   concludes $z_{\delta_t / 2}^2 \le 4 \log(\pi t)$ without the denominator $\sqrt{6\delta}$; this
   propagates to Lemma 6.7, Lemma 6.6, Lemma 3.3(1), and Theorem 6.11(1). Disproved on
   genuine carriers in `erratum_bounded_tail_gaussian_counterexample`,
   `erratum_shrinking_interval_counterexample`, and `erratum_ci_path_lengths_counterexample`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2304_05377

/-! ### 1. Private Analytic Helpers -/

section AnalyticHelpers

private lemma sum_Icc_inv_le_one_add_log (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ ≤ 1 + Real.log (n : ℝ) := by
  have hharm := harmonic_le_one_add_log n
  have hcast : (harmonic n : ℝ) = ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ := by
    rw [harmonic_eq_sum_Icc]
    simp
  rwa [← hcast]

private lemma sum_Icc_sub_one_inv_le_one_add_log {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 2 T, ((t - 1 : ℕ) : ℝ)⁻¹ ≤ 1 + Real.log (T : ℝ) := by
  rcases eq_or_lt_of_le hT with rfl | hT2
  · simp
  · have hbij :
        ∑ t ∈ Finset.Icc 2 T, ((t - 1 : ℕ) : ℝ)⁻¹ =
          ∑ k ∈ Finset.Icc 1 (T - 1), (k : ℝ)⁻¹ := by
      refine Finset.sum_bij (fun t _ ↦ t - 1) ?_ ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_Icc] at ht ⊢
        omega
      · intro t₁ ht₁ t₂ ht₂ heq
        rw [Finset.mem_Icc] at ht₁ ht₂
        omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
      · intro _ _
        rfl
    have h1 : 1 ≤ T - 1 := by omega
    have hlog : Real.log ((T - 1 : ℕ) : ℝ) ≤ Real.log (T : ℝ) :=
      Real.log_le_log (by exact_mod_cast h1) (by exact_mod_cast Nat.sub_le T 1)
    rw [hbij]
    exact (sum_Icc_inv_le_one_add_log (T - 1)).trans (by linarith)

private lemma sum_range_inv_sqrt_le (n : ℕ) :
    ∑ k ∈ Finset.range n, (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ ≤
      if n = 0 then 0 else 2 * Real.sqrt (n : ℝ) - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k))]
    have hkn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hs_pos : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1
    have hs_le : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp only [zero_add, Nat.cast_one, Real.sqrt_one, inv_one]
      norm_num
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk_pos.ne')] at ih
      have hdiff_prod :
          (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
            (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) = 1 := by
        have hsq1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = (k : ℝ) + 1 := by
          rw [Real.sq_sqrt hk1.le]
          push_cast
          ring
        have hsq0 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hkn
        linear_combination hsq1 - hsq0
      have hsum_le :
          Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) ≤
            2 * Real.sqrt ((k + 1 : ℕ) : ℝ) := by linarith
      have hstep :
          (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ ≤
            2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
        have h1 : 1 ≤ 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) *
            (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
          calc (1 : ℝ) = (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
                (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) := hdiff_prod.symm
            _ ≤ (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
                (2 * Real.sqrt ((k + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hsum_le (sub_nonneg.mpr hs_le)
            _ = 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) *
                (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by ring
        rw [← one_div, div_le_iff₀ hs_pos]
        linarith
      linarith

private lemma sum_Icc_sub_one_inv_sqrt_le {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 2 T, (Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹ ≤ 2 * Real.sqrt (T : ℝ) := by
  rcases eq_or_lt_of_le hT with rfl | hT2
  · simp
  · have hbij :
        ∑ t ∈ Finset.Icc 2 T, (Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹ =
          ∑ k ∈ Finset.range (T - 1), (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ := by
      refine Finset.sum_bij (fun t _ ↦ t - 2) ?_ ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_Icc] at ht
        rw [Finset.mem_range]
        omega
      · intro t₁ ht₁ t₂ ht₂ heq
        rw [Finset.mem_Icc] at ht₁ ht₂
        omega
      · intro k hk
        rw [Finset.mem_range] at hk
        exact ⟨k + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro t ht
        rw [Finset.mem_Icc] at ht
        have heq : t - 2 + 1 = t - 1 := by omega
        rw [heq]
    rw [hbij]
    have h0 : T - 1 ≠ 0 := by omega
    have hbase := sum_range_inv_sqrt_le (T - 1)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0)] at hbase
    have hle : Real.sqrt ((T - 1 : ℕ) : ℝ) ≤ Real.sqrt (T : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le T 1)
    linarith

private lemma log_mul_div_antitoneOn {a : ℝ} (ha : Real.exp 1 ≤ 3 * a) :
    AntitoneOn (fun u : ℝ ↦ Real.log (a * u) / u) (Set.Ici 3) := by
  have ha_pos : 0 < a := by
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    linarith
  have hcont : ContinuousOn (fun u : ℝ ↦ Real.log (a * u) / u) (Set.Ici 3) := by
    intro u hu
    have hu0 : u ≠ 0 := by
      rw [Set.mem_Ici] at hu
      linarith
    exact (((continuousAt_const.mul continuousAt_id).log (mul_ne_zero ha_pos.ne' hu0)).div
      continuousAt_id hu0).continuousWithinAt
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 3) hcont (f' := fun u ↦
    (1 - Real.log (a * u)) / u ^ 2) ?_ ?_
  · intro u hu
    rw [interior_Ici, Set.mem_Ioi] at hu
    have hu0 : u ≠ 0 := by linarith
    have hau0 : a * u ≠ 0 := mul_ne_zero ha_pos.ne' hu0
    have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log (a * t)) (1 / u) u := by
      have hlin : HasDerivAt (fun t : ℝ ↦ a * t) a u := by
        simpa using (hasDerivAt_id u).const_mul a
      have hc := (Real.hasDerivAt_log hau0).comp u hlin
      refine hc.congr_deriv ?_
      field_simp [ha_pos.ne', hu0]
    refine ((hd_log.div (hasDerivAt_id' u) hu0).congr_deriv ?_).hasDerivWithinAt
    field_simp [hu0]
  · intro u hu
    rw [interior_Ici, Set.mem_Ioi] at hu
    have hexp : Real.exp 1 ≤ a * u := ha.trans (by nlinarith)
    have hlog : 1 ≤ Real.log (a * u) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hexp
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlog) (sq_nonneg u)

/-- Monotonicity of `n ↦ log (a * n) / n` on `{n : ℕ | 2 ≤ n}` when `9 / 8 ≤ a`. -/
theorem log_mul_div_le_of_le {a : ℝ} (ha : 9 / 8 ≤ a) {m n : ℕ} (hm : 2 ≤ m)
    (hmn : m ≤ n) :
    Real.log (a * (n : ℝ)) / (n : ℝ) ≤ Real.log (a * (m : ℝ)) / (m : ℝ) := by
  have ha_pos : 0 < a := by linarith
  have hexp3 : Real.exp 1 ≤ 3 * a := by
    have he := Real.exp_one_lt_d9
    linarith
  have hanti := log_mul_div_antitoneOn hexp3
  have h3_le : ∀ {k : ℕ}, 3 ≤ k →
      Real.log (a * (k : ℝ)) / (k : ℝ) ≤ Real.log (a * 3) / 3 := fun {k} hk ↦
    hanti (by simp : (3 : ℝ) ∈ Set.Ici 3) (by rw [Set.mem_Ici]; exact_mod_cast hk)
      (by exact_mod_cast hk)
  have h3_to_2 : Real.log (a * 3) / 3 ≤ Real.log (a * 2) / 2 := by
    have hpow : (a * 3) ^ 2 ≤ (a * 2) ^ 3 := by
      have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
      nlinarith
    have hlog_pow : Real.log ((a * 3) ^ 2) ≤ Real.log ((a * 2) ^ 3) :=
      Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog_pow
    push_cast at hlog_pow
    linarith
  rcases Nat.lt_or_ge m 3 with hm2 | hm3
  · have hm_eq : m = 2 := by omega
    subst hm_eq
    rcases Nat.lt_or_ge n 3 with hn2 | hn3
    · have hn_eq : n = 2 := by omega
      subst hn_eq
      exact le_rfl
    · exact (h3_le hn3).trans (by norm_num at h3_to_2 ⊢; exact h3_to_2)
  · have hn3 : 3 ≤ n := hm3.trans hmn
    exact hanti (by rw [Set.mem_Ici]; exact_mod_cast hm3)
      (by rw [Set.mem_Ici]; exact_mod_cast hn3) (by exact_mod_cast hmn)

private lemma log_inv_deltaSeq_one_eq {δ : ℝ} (hδ : 0 < δ) {t : ℕ} (ht : 1 ≤ t) :
    Real.log (1 / deltaSeq δ t) = 2 * Real.log (Real.pi * (t : ℝ) / Real.sqrt (6 * δ)) := by
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  have harg : 1 / deltaSeq δ t = (Real.pi * (t : ℝ) / Real.sqrt (6 * δ)) ^ 2 := by
    rw [deltaSeq_def, div_pow, Real.sq_sqrt (by positivity)]
    field_simp [hδ.ne', ht_pos.ne', Real.pi_ne_zero]
  rw [harg, Real.log_pow]
  norm_num

/-- Lower bound `9 / 8 ≤ π / √(6 δ)` for `0 < δ < 1`. -/
theorem nine_div_eight_le_pi_div_sqrt_six_mul {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    9 / 8 ≤ Real.pi / Real.sqrt (6 * δ) := by
  have hs6_pos : 0 < Real.sqrt (6 * δ) := Real.sqrt_pos.mpr (by positivity)
  rw [le_div_iff₀ hs6_pos]
  have hs_le : Real.sqrt (6 * δ) ≤ Real.sqrt 6 := Real.sqrt_le_sqrt (by linarith)
  have hsq : (9 / 8 * Real.sqrt 6) ^ 2 < (Real.pi) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have hpi := Real.pi_gt_three
    nlinarith
  have hlt : 9 / 8 * Real.sqrt 6 < Real.pi := by nlinarith [Real.pi_pos, Real.sqrt_nonneg 6]
  nlinarith

/-- Lower bound `1 / 8 ≤ log (π / √(6 δ))` for `0 < δ < 1`. -/
theorem one_div_eight_le_log_pi_div_sqrt_six_mul {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 / 8 ≤ Real.log (Real.pi / Real.sqrt (6 * δ)) := by
  have hpow : Real.exp 1 ≤ (Real.pi / Real.sqrt (6 * δ)) ^ 8 := by
    have hge : Real.pi / Real.sqrt 6 ≤ Real.pi / Real.sqrt (6 * δ) :=
      div_le_div_of_nonneg_left Real.pi_pos.le (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by linarith))
    have hsq_ge : (3 / 2 : ℝ) ≤ (Real.pi / Real.sqrt 6) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num), le_div_iff₀ (by norm_num)]
      have hpi := Real.pi_gt_three
      nlinarith
    have h8_ge : (81 / 16 : ℝ) ≤ (Real.pi / Real.sqrt 6) ^ 8 := by
      have hpow4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 2) hsq_ge 4
      rw [← pow_mul] at hpow4
      norm_num at hpow4
      exact hpow4
    have h8_le := pow_le_pow_left₀ (by positivity) hge 8
    have he := Real.exp_one_lt_d9
    linarith
  have hlog : 1 ≤ 8 * Real.log (Real.pi / Real.sqrt (6 * δ)) := by
    have h := Real.log_le_log (Real.exp_pos 1) hpow
    rwa [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at h
  linarith

private lemma tendsto_log_sq_div_nat_atTop :
    Tendsto (fun T : ℕ ↦ Real.log (T : ℝ) ^ 2 / (T : ℝ)) atTop (𝓝 0) := by
  have hlo := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  have hsq : Tendsto (fun x : ℝ ↦ (Real.log x / x ^ (1 / 2 : ℝ)) ^ 2) atTop (𝓝 (0 ^ 2)) :=
    hlo.tendsto_div_nhds_zero.pow 2
  rw [zero_pow two_ne_zero] at hsq
  refine (hsq.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  dsimp only [Function.comp_def]
  rw [div_pow, ← Real.rpow_natCast ((T : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hT_pos.le]
  norm_num

private lemma tendsto_log_div_nat_atTop :
    Tendsto (fun T : ℕ ↦ Real.log (T : ℝ) / (T : ℝ)) atTop (𝓝 0) := by
  have hlo := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)
  refine (hlo.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards with T
  simp

private lemma tendsto_log_mul_add_div_atTop (A B : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℕ ↦ A * Real.log (c * (T : ℝ)) * (B + Real.log (T : ℝ)) / (T : ℝ))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun T : ℕ ↦ A * Real.log c * B * ((1 : ℝ) / (T : ℝ))) atTop (𝓝 0) := by
    have h0 := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using (tendsto_const_nhds (x := A * Real.log c * B)).mul h0
  have h2 : Tendsto (fun T : ℕ ↦ A * (Real.log c + B) * (Real.log (T : ℝ) / (T : ℝ)))
      atTop (𝓝 0) := by
    simpa using tendsto_log_div_nat_atTop.const_mul (A * (Real.log c + B))
  have h3 : Tendsto (fun T : ℕ ↦ A * (Real.log (T : ℝ) ^ 2 / (T : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_log_sq_div_nat_atTop.const_mul A
  have hsum := (h1.add h2).add h3
  rw [add_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  rw [Real.log_mul hc.ne' hT_pos.ne']
  ring

private lemma fin2_uniform_iid_space :
    ∃ (μ : Measure (ℕ → Fin 2)) (_ : IsProbabilityMeasure μ),
      (∀ k : ℕ, Measurable (fun ω : ℕ → Fin 2 ↦ ω k)) ∧
      iIndepFun (fun k (ω : ℕ → Fin 2) ↦ ω k) μ ∧
      (![(1 / 2 : ℝ), 1 / 2] ∈ probSimplex (Fin 2)) ∧
      (∀ k (s : Fin 2), μ.real {ω | ω k = s} = (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) s) := by
  let ν : Measure (Fin 2) := MeasureTheory.uniformProbMeasure (id : Fin 2 → Fin 2)
  have hν_prob : IsProbabilityMeasure ν :=
    MeasureTheory.isProbabilityMeasure_uniformProbMeasure id
  let μ : Measure (ℕ → Fin 2) := Measure.infinitePi (fun _ : ℕ ↦ ν)
  have hν_sing : ∀ s : Fin 2, ν.real {s} = 1 / 2 := fun s ↦ by
    dsimp only [ν]
    rw [measureReal_def, MeasureTheory.uniformProbMeasure_def,
      MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
    fin_cases s <;> simp
  have hindep : iIndepFun (fun k (ω : ℕ → Fin 2) ↦ ω k) μ :=
    iIndepFun_infinitePi (X := fun _ (s : Fin 2) ↦ s) (fun _ ↦ measurable_id)
  have hpStar : (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) ∈ probSimplex (Fin 2) := by
    refine ⟨fun s ↦ by fin_cases s <;> norm_num, ?_⟩
    norm_num [Fin.sum_univ_two]
  have hlaw : ∀ k (s : Fin 2),
      μ.real {ω | ω k = s} = (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) s := fun k s ↦ by
    have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) k
    have hpre : ({ω : ℕ → Fin 2 | ω k = s} : Set (ℕ → Fin 2)) =
        (fun ω : ℕ → Fin 2 ↦ ω k) ⁻¹' ({s} : Set (Fin 2)) := by rfl
    rw [hpre, measureReal_def,
      hmp.measure_preimage (measurableSet_singleton s).nullMeasurableSet,
      ← measureReal_def, hν_sing s]
    fin_cases s <;> norm_num
  exact ⟨μ, inferInstance, fun k ↦ measurable_pi_apply k, hindep, hpStar, hlaw⟩

end AnalyticHelpers

/-! ### 2. Part A: Confidence-Interval Bounds (Repaired) and Erratum 1 Disproofs -/

section ConfidenceIntervalPathLengths

/-- **Repaired Gaussian tail quantile bound** (`\label{lemma:bounded_tail_gaussian}`):
for `0 < δ < 1` and `1 ≤ t`, the squared upper `(1 - deltaSeq δ t / 2)` standard normal quantile
satisfies `z_{δ_t / 2}^2 ≤ 4 log (π t / √(6 δ))`. -/
theorem lemma_bounded_tail_gaussian {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {t : ℕ} (ht : 1 ≤ t) :
    stdNormQuantile (1 - deltaSeq δ t / 2) ^ 2 ≤
      4 * Real.log (Real.pi * (t : ℝ) / Real.sqrt (6 * δ)) := by
  have hd0 : 0 < deltaSeq δ t := deltaSeq_pos hδ0 ht
  have hd1 : deltaSeq δ t < 1 := deltaSeq_lt_one hδ1 ht
  have hsq := stdNormQuantile_sq_le hd0 hd1
  rw [log_inv_deltaSeq_one_eq hδ0 ht] at hsq
  linarith

/-- **Repaired shrinking confidence-interval diameter bound** (`\label{Lemma:shrinking_interval}`):
for `0 < δ < 1` and `1 ≤ t`, any `x, y ∈ ciAmbiguitySet pHat δ t` satisfy
`l2Norm (x - y) ≤ √(4 |S| log (π t / √(6 δ)) / t)`. -/
theorem lemma_shrinking_interval {S : Type*} [Fintype S] (pHat : S → ℝ) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {t : ℕ} (ht : 1 ≤ t) :
    ∀ x ∈ ciAmbiguitySet pHat δ t, ∀ y ∈ ciAmbiguitySet pHat δ t,
      l2Norm (x - y) ≤
        Real.sqrt (4 * (Fintype.card S : ℝ) *
          Real.log (Real.pi * (t : ℝ) / Real.sqrt (6 * δ)) / (t : ℝ)) := by
  intro x hx y hy
  have ht0 : t ≠ 0 := by omega
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  have hbox : ∀ p ∈ ciAmbiguitySet pHat δ t, ∀ s,
      ciLower pHat δ t s ≤ p s ∧ p s ≤ ciUpper pHat δ t s := fun p hp s ↦ by
    rw [ciAmbiguitySet_def, ite_eq_right_iff.mpr (fun h ↦ absurd h ht0),
      mem_boxAmbiguitySet_iff] at hp
    exact hp.2 s
  have hcoord : ∀ s : S,
      (x s - y s) ^ 2 ≤ stdNormQuantile (1 - deltaSeq δ t / 2) ^ 2 / (t : ℝ) := by
    intro s
    have hxs := hbox x hx s
    have hys := hbox y hy s
    have hdiff : |x s - y s| ≤ 2 * ciRadius δ t := by
      rw [abs_le]
      rw [ciLower_apply, ciUpper_apply] at hxs hys
      exact ⟨by linarith, by linarith⟩
    have hrad : 2 * ciRadius δ t = stdNormQuantile (1 - deltaSeq δ t / 2) / Real.sqrt (t : ℝ) := by
      rw [ciRadius_def, ite_eq_right_iff.mpr (fun h ↦ absurd h ht0)]
      ring
    rw [hrad] at hdiff
    have hsq : |x s - y s| ^ 2 ≤ (stdNormQuantile (1 - deltaSeq δ t / 2) / Real.sqrt (t : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    rw [sq_abs, div_pow, Real.sq_sqrt ht_pos.le] at hsq
    exact hsq
  have hsum_sq :
      ∑ s : S, (x s - y s) ^ 2 ≤
        (Fintype.card S : ℝ) * (stdNormQuantile (1 - deltaSeq δ t / 2) ^ 2 / (t : ℝ)) := by
    calc ∑ s : S, (x s - y s) ^ 2
        ≤ ∑ _s : S, (stdNormQuantile (1 - deltaSeq δ t / 2) ^ 2 / (t : ℝ)) :=
          Finset.sum_le_sum fun s _ ↦ hcoord s
      _ = (Fintype.card S : ℝ) * (stdNormQuantile (1 - deltaSeq δ t / 2) ^ 2 / (t : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have htail := lemma_bounded_tail_gaussian hδ0 hδ1 ht
  rw [l2Norm_def]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ s : S, (x s - y s) ^ 2
      ≤ (Fintype.card S : ℝ) * (stdNormQuantile (1 - deltaSeq δ t / 2) ^ 2 / (t : ℝ)) := hsum_sq
    _ ≤ (Fintype.card S : ℝ) *
          (4 * Real.log (Real.pi * (t : ℝ) / Real.sqrt (6 * δ)) / (t : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right htail ht_pos.le) (Nat.cast_nonneg _)
    _ = 4 * (Fintype.card S : ℝ) *
          Real.log (Real.pi * (t : ℝ) / Real.sqrt (6 * δ)) / (t : ℝ) := by ring

/-- Supremum-diameter version of `lemma_shrinking_interval`. -/
theorem sSup_l2Norm_ciAmbiguitySet_le {S : Type*} [Fintype S] (pHat : S → ℝ) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {t : ℕ} (ht : 1 ≤ t) :
    sSup {d : ℝ | ∃ x ∈ ciAmbiguitySet pHat δ t,
        ∃ y ∈ ciAmbiguitySet pHat δ t, d = l2Norm (x - y)} ≤
      Real.sqrt (4 * (Fintype.card S : ℝ) *
        Real.log (Real.pi * (t : ℝ) / Real.sqrt (6 * δ)) / (t : ℝ)) := by
  let D : Set ℝ :=
    {d : ℝ | ∃ x ∈ ciAmbiguitySet pHat δ t, ∃ y ∈ ciAmbiguitySet pHat δ t, d = l2Norm (x - y)}
  by_cases hD : D.Nonempty
  · refine csSup_le hD ?_
    rintro d ⟨x, hx, y, hy, rfl⟩
    exact lemma_shrinking_interval pHat hδ0 hδ1 ht x hx y hy
  · rw [Set.not_nonempty_iff_eq_empty] at hD
    simp only [D, hD, Real.sSup_empty]
    exact Real.sqrt_nonneg _

/-- Repaired quadratic path-length bound `h(T)` for confidence-interval ambiguity sets:
`8 |S| log (π T / √(6 δ)) * (2 + log T)`. -/
def ciPathBound (S : Type*) [Fintype S] (δ : ℝ) (T : ℕ) : ℝ :=
  8 * (Fintype.card S : ℝ) * Real.log (Real.pi * (T : ℝ) / Real.sqrt (6 * δ)) *
    (2 + Real.log (T : ℝ))

/-- Definitional equation for `ciPathBound`. -/
theorem ciPathBound_def (S : Type*) [Fintype S] (δ : ℝ) (T : ℕ) :
    ciPathBound S δ T =
      8 * (Fintype.card S : ℝ) * Real.log (Real.pi * (T : ℝ) / Real.sqrt (6 * δ)) *
        (2 + Real.log (T : ℝ)) := by rfl

/-- Nonnegativity of `ciPathBound S δ T` for `0 < δ < 1` and `1 ≤ T`. -/
theorem ciPathBound_nonneg (S : Type*) [Fintype S] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {T : ℕ} (hT : 1 ≤ T) : 0 ≤ ciPathBound S δ T := by
  have hlog_c : 0 ≤ Real.log (Real.pi * (T : ℝ) / Real.sqrt (6 * δ)) := by
    have h1 := one_div_eight_le_log_pi_div_sqrt_six_mul hδ0 hδ1
    have hle : Real.pi / Real.sqrt (6 * δ) ≤ Real.pi * (T : ℝ) / Real.sqrt (6 * δ) :=
      div_le_div_of_nonneg_right (le_mul_of_one_le_right Real.pi_pos.le (by exact_mod_cast hT))
        (Real.sqrt_nonneg _)
    linarith [Real.log_le_log (div_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity))) hle]
  have hlogT : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast hT)
  rw [ciPathBound_def]
  positivity

/-- Sublinear growth `ciPathBound S δ T / T → 0` as `T → ∞`. -/
theorem ciPathBound_div_tendsto_zero (S : Type*) [Fintype S] {δ : ℝ} (hδ0 : 0 < δ) :
    Tendsto (fun T : ℕ ↦ ciPathBound S δ T / (T : ℝ)) atTop (𝓝 0) := by
  have heq : (fun T : ℕ ↦ ciPathBound S δ T / (T : ℝ)) =
      fun T : ℕ ↦ (8 * (Fintype.card S : ℝ)) *
        Real.log ((Real.pi / Real.sqrt (6 * δ)) * (T : ℝ)) * (2 + Real.log (T : ℝ)) / (T : ℝ) := by
    ext T
    rw [ciPathBound_def, div_mul_eq_mul_div]
  rw [heq]
  exact tendsto_log_mul_add_div_atTop (8 * (Fintype.card S : ℝ)) 2
    (div_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity)))

/-- Repaired linear path-length bound `h'(T)` for confidence-interval ambiguity sets:
`8 √(|S| T log (π T / √(6 δ)))`. -/
def ciLinearPathBound (S : Type*) [Fintype S] (δ : ℝ) (T : ℕ) : ℝ :=
  8 * Real.sqrt ((Fintype.card S : ℝ) * (T : ℝ) *
    Real.log (Real.pi * (T : ℝ) / Real.sqrt (6 * δ)))

/-- Definitional equation for `ciLinearPathBound`. -/
theorem ciLinearPathBound_def (S : Type*) [Fintype S] (δ : ℝ) (T : ℕ) :
    ciLinearPathBound S δ T =
      8 * Real.sqrt ((Fintype.card S : ℝ) * (T : ℝ) *
        Real.log (Real.pi * (T : ℝ) / Real.sqrt (6 * δ))) := by rfl

/-- Nonnegativity of `ciLinearPathBound S δ T`. -/
theorem ciLinearPathBound_nonneg (S : Type*) [Fintype S] (δ : ℝ) (T : ℕ) :
    0 ≤ ciLinearPathBound S δ T := by
  rw [ciLinearPathBound_def]
  positivity

/-- On a singleton or empty state space (`|S| ≤ 1`), any two distributions in `probSimplex S`
have zero $\ell_2$-distance. -/
theorem l2Norm_sub_eq_zero_of_card_le_one {S : Type*} [Fintype S] (hS : Fintype.card S ≤ 1)
    {x y : S → ℝ} (hx : x ∈ probSimplex S) (hy : y ∈ probSimplex S) :
    l2Norm (x - y) = 0 := by
  have hsub : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp hS
  have heq : x = y := funext fun s ↦ by
    have hs : ∀ f : S → ℝ, f s = ∑ t : S, f t := fun f ↦
      (Finset.sum_eq_single s (fun t _ hts ↦ absurd (Subsingleton.elim t s) hts)
        (fun h ↦ absurd (Finset.mem_univ s) h)).symm
    rw [hs x, hs y, hx.2, hy.2]
  simp [heq]

/-- Initial consecutive confidence-interval distance bound (`t = 1`). -/
theorem ci_shrinking_diff_one_le {S : Type*} [Fintype S] (pHat : ℕ → S → ℝ) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {x y : S → ℝ}
    (hx : x ∈ ciAmbiguitySet (pHat 0) δ 0) (hy : y ∈ ciAmbiguitySet (pHat 1) δ 1) :
    l2Norm (x - y) ≤
      Real.sqrt (16 * (Fintype.card S : ℝ) * Real.log (Real.pi / Real.sqrt (6 * δ))) := by
  have hx0 : x ∈ probSimplex S := ciAmbiguitySet_subset_probSimplex _ _ _ hx
  have hy1 : y ∈ probSimplex S := ciAmbiguitySet_subset_probSimplex _ _ _ hy
  by_cases hS : Fintype.card S ≤ 1
  · rw [l2Norm_sub_eq_zero_of_card_le_one hS hx0 hy1]
    exact Real.sqrt_nonneg _
  · have hS2 : (2 : ℝ) ≤ Fintype.card S := by exact_mod_cast (by omega : 2 ≤ Fintype.card S)
    have hlog := one_div_eight_le_log_pi_div_sqrt_six_mul hδ0 hδ1
    exact (l2Norm_sub_le_sqrt_two hx0 hy1).trans (Real.sqrt_le_sqrt (by nlinarith))

private lemma ci_shrinking_diff_step_le {S : Type*} [Fintype S] (pHat : ℕ → S → ℝ)
    {pStar : S → ℝ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {t : ℕ} (ht : 2 ≤ t)
    (hp1 : pStar ∈ ciAmbiguitySet (pHat (t - 1)) δ (t - 1))
    (hp2 : pStar ∈ ciAmbiguitySet (pHat t) δ t) {x y : S → ℝ}
    (hx : x ∈ ciAmbiguitySet (pHat (t - 1)) δ (t - 1))
    (hy : y ∈ ciAmbiguitySet (pHat t) δ t) :
    l2Norm (x - y) ≤
      Real.sqrt (16 * (Fintype.card S : ℝ) *
        Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)) / ((t - 1 : ℕ) : ℝ)) := by
  have hx_simp := ciAmbiguitySet_subset_probSimplex _ _ _ hx
  have hy_simp := ciAmbiguitySet_subset_probSimplex _ _ _ hy
  by_cases hS : Fintype.card S ≤ 1
  · rw [l2Norm_sub_eq_zero_of_card_le_one hS hx_simp hy_simp]
    exact Real.sqrt_nonneg _
  · have hS2 : (2 : ℝ) ≤ Fintype.card S := by exact_mod_cast (by omega : 2 ≤ Fintype.card S)
    rcases eq_or_lt_of_le ht with rfl | ht3
    · have hlog := one_div_eight_le_log_pi_div_sqrt_six_mul hδ0 hδ1
      refine (l2Norm_sub_le_sqrt_two hx_simp hy_simp).trans (Real.sqrt_le_sqrt ?_)
      simp only [Nat.reduceSub, Nat.cast_one, mul_one, div_one]
      nlinarith
    · have ht1_ge2 : 2 ≤ t - 1 := by omega
      have ht1_pos : 1 ≤ t - 1 := by omega
      have ht_pos : 1 ≤ t := by omega
      let R : ℝ :=
        Real.sqrt (4 * (Fintype.card S : ℝ) *
          Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)) / ((t - 1 : ℕ) : ℝ))
      have h1 : l2Norm (x - pStar) ≤ R :=
        lemma_shrinking_interval (pHat (t - 1)) hδ0 hδ1 ht1_pos x hx pStar hp1
      have h2_raw := lemma_shrinking_interval (pHat t) hδ0 hδ1 ht_pos pStar hp2 y hy
      have hmono := log_mul_div_le_of_le (nine_div_eight_le_pi_div_sqrt_six_mul hδ0 hδ1)
        ht1_ge2 (by omega : t - 1 ≤ t)
      have hmono' :
          Real.log (Real.pi * (t : ℝ) / Real.sqrt (6 * δ)) / (t : ℝ) ≤
            Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)) / ((t - 1 : ℕ) : ℝ) := by
        simpa [mul_div_right_comm] using hmono
      have h2 : l2Norm (pStar - y) ≤ R := by
        refine h2_raw.trans (Real.sqrt_le_sqrt ?_)
        have hmul := mul_le_mul_of_nonneg_left hmono'
          (show (0 : ℝ) ≤ 4 * Fintype.card S by positivity)
        simpa [mul_div_assoc'] using hmul
      have htri : l2Norm (x - y) ≤ 2 * R := by
        linarith [l2Norm_sub_le x pStar y, h1, h2]
      have hR_eq : 2 * R =
          Real.sqrt (16 * (Fintype.card S : ℝ) *
            Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)) / ((t - 1 : ℕ) : ℝ)) := by
        dsimp only [R]
        have hsqrt4 : (2 : ℝ) = Real.sqrt 4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [hsqrt4, ← Real.sqrt_mul (by norm_num)]
        congr 1
        ring
      linarith

/-- Deterministic summation of per-round confidence-interval step bounds into `ciPathBound`. -/
theorem ci_quad_path_le_of_step {S : Type*} [Fintype S] (pHat : ℕ → S → ℝ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {T : ℕ} (hT : 1 ≤ T)
    (hstep : ∀ t ∈ Finset.Icc 2 T,
      ∀ x ∈ ciAmbiguitySet (pHat (t - 1)) δ (t - 1),
        ∀ y ∈ ciAmbiguitySet (pHat t) δ t,
          l2Norm (x - y) ≤
            Real.sqrt (16 * (Fintype.card S : ℝ) *
              Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)) / ((t - 1 : ℕ) : ℝ)))
    {pt qt : ℕ → EuclideanSpace ℝ S}
    (hmem : ∀ t ∈ Finset.Icc 1 T,
      WithLp.ofLp (pt t) ∈ ciAmbiguitySet (pHat (t - 1)) δ (t - 1) ∧
        WithLp.ofLp (qt t) ∈ ciAmbiguitySet (pHat t) δ t) :
    ∑ t ∈ Finset.Icc 1 T, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2 ≤ ciPathBound S δ T := by
  have h1_mem := hmem 1 (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩)
  have h1_norm := ci_shrinking_diff_one_le pHat hδ0 hδ1 h1_mem.1 h1_mem.2
  have hlogT_nn : 0 ≤ Real.log (Real.pi * (T : ℝ) / Real.sqrt (6 * δ)) := by
    have h18 := one_div_eight_le_log_pi_div_sqrt_six_mul hδ0 hδ1
    have hle : Real.pi / Real.sqrt (6 * δ) ≤ Real.pi * (T : ℝ) / Real.sqrt (6 * δ) :=
      div_le_div_of_nonneg_right (le_mul_of_one_le_right Real.pi_pos.le (by exact_mod_cast hT))
        (Real.sqrt_nonneg _)
    linarith [Real.log_le_log (div_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity))) hle]
  have h1_sq : (1 / 2 : ℝ) * ‖pt 1 - qt 1‖ ^ 2 ≤
      8 * (Fintype.card S : ℝ) * Real.log (Real.pi * (T : ℝ) / Real.sqrt (6 * δ)) := by
    rw [norm_eq_l2Norm, WithLp.ofLp_sub]
    have hlog1 : Real.log (Real.pi / Real.sqrt (6 * δ)) ≤
        Real.log (Real.pi * (T : ℝ) / Real.sqrt (6 * δ)) :=
      Real.log_le_log (div_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity)))
        (div_le_div_of_nonneg_right (le_mul_of_one_le_right Real.pi_pos.le (by exact_mod_cast hT))
          (Real.sqrt_nonneg _))
    have hlog0 : 0 ≤ Real.log (Real.pi / Real.sqrt (6 * δ)) := by
      linarith [one_div_eight_le_log_pi_div_sqrt_six_mul hδ0 hδ1]
    have hsq1 : l2Norm (WithLp.ofLp (pt 1) - WithLp.ofLp (qt 1)) ^ 2 ≤
        16 * (Fintype.card S : ℝ) * Real.log (Real.pi / Real.sqrt (6 * δ)) :=
      (pow_le_pow_left₀ (l2Norm_nonneg _) h1_norm 2).trans_eq (Real.sq_sqrt (by positivity))
    have hmul := mul_le_mul_of_nonneg_left hlog1 (show (0 : ℝ) ≤ 8 * Fintype.card S by positivity)
    linarith
  have htail_term : ∀ t ∈ Finset.Icc 2 T, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2 ≤
      8 * (Fintype.card S : ℝ) * Real.log (Real.pi * (T : ℝ) / Real.sqrt (6 * δ)) *
        ((t - 1 : ℕ) : ℝ)⁻¹ := fun t ht ↦ by
    have ht2 : 2 ≤ t := (Finset.mem_Icc.mp ht).1
    have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
    have hmt := hmem t (Finset.mem_Icc.mpr ⟨by omega, htT⟩)
    have hnorm := hstep t ht _ hmt.1 _ hmt.2
    rw [norm_eq_l2Norm, WithLp.ofLp_sub]
    have ht1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ t - 1)
    have hlog_pos : 0 ≤ Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)) := by
      have h18 := one_div_eight_le_log_pi_div_sqrt_six_mul hδ0 hδ1
      have hle : Real.pi / Real.sqrt (6 * δ) ≤
          Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ) :=
        div_le_div_of_nonneg_right
          (le_mul_of_one_le_right Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ t - 1)))
          (Real.sqrt_nonneg _)
      linarith [Real.log_le_log (div_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity))) hle]
    have hsq : l2Norm (WithLp.ofLp (pt t) - WithLp.ofLp (qt t)) ^ 2 ≤
        16 * (Fintype.card S : ℝ) *
          Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)) / ((t - 1 : ℕ) : ℝ) :=
      (pow_le_pow_left₀ (l2Norm_nonneg _) hnorm 2).trans_eq (Real.sq_sqrt (by positivity))
    have hlog_le : Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)) ≤
        Real.log (Real.pi * (T : ℝ) / Real.sqrt (6 * δ)) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : t - 1 ≤ T)) Real.pi_pos.le)
        (Real.sqrt_nonneg _))
    calc (1 / 2 : ℝ) * l2Norm (WithLp.ofLp (pt t) - WithLp.ofLp (qt t)) ^ 2
        ≤ (1 / 2 : ℝ) * (16 * (Fintype.card S : ℝ) *
            Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)) /
            ((t - 1 : ℕ) : ℝ)) := by linarith
      _ = 8 * (Fintype.card S : ℝ) *
            Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)) *
            ((t - 1 : ℕ) : ℝ)⁻¹ := by ring
      _ ≤ 8 * (Fintype.card S : ℝ) *
            Real.log (Real.pi * (T : ℝ) / Real.sqrt (6 * δ)) * ((t - 1 : ℕ) : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (by positivity))
            (inv_nonneg.mpr ht1_pos.le)
  have hsplit : Finset.Icc 1 T = insert 1 (Finset.Icc 2 T) := by
    ext t
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp : (1 : ℕ) ∉ Finset.Icc 2 T)]
  have hsum_tail :
      ∑ t ∈ Finset.Icc 2 T, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2 ≤
        8 * (Fintype.card S : ℝ) * Real.log (Real.pi * (T : ℝ) / Real.sqrt (6 * δ)) *
          (1 + Real.log (T : ℝ)) := by
    calc ∑ t ∈ Finset.Icc 2 T, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2
        ≤ ∑ t ∈ Finset.Icc 2 T, 8 * (Fintype.card S : ℝ) *
            Real.log (Real.pi * (T : ℝ) / Real.sqrt (6 * δ)) * ((t - 1 : ℕ) : ℝ)⁻¹ :=
          Finset.sum_le_sum htail_term
      _ = 8 * (Fintype.card S : ℝ) * Real.log (Real.pi * (T : ℝ) / Real.sqrt (6 * δ)) *
            ∑ t ∈ Finset.Icc 2 T, ((t - 1 : ℕ) : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ 8 * (Fintype.card S : ℝ) * Real.log (Real.pi * (T : ℝ) / Real.sqrt (6 * δ)) *
            (1 + Real.log (T : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_sub_one_inv_le_one_add_log hT) (by positivity)
  rw [ciPathBound_def]
  linarith

/-- Deterministic summation of per-round confidence-interval step bounds into
`ciLinearPathBound`. -/
theorem ci_linear_path_le_of_step {S : Type*} [Fintype S] (pHat : ℕ → S → ℝ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {T : ℕ} (hT : 1 ≤ T)
    (hstep : ∀ t ∈ Finset.Icc 2 T,
      ∀ x ∈ ciAmbiguitySet (pHat (t - 1)) δ (t - 1),
        ∀ y ∈ ciAmbiguitySet (pHat t) δ t,
          l2Norm (x - y) ≤
            Real.sqrt (16 * (Fintype.card S : ℝ) *
              Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)) / ((t - 1 : ℕ) : ℝ)))
    {pt qt : ℕ → EuclideanSpace ℝ S}
    (hmem : ∀ t ∈ Finset.Icc 2 T,
      WithLp.ofLp (pt t) ∈ ciAmbiguitySet (pHat (t - 1)) δ (t - 1) ∧
        WithLp.ofLp (qt t) ∈ ciAmbiguitySet (pHat t) δ t) :
    ∑ t ∈ Finset.Icc 2 T, ‖pt t - qt t‖ ≤ ciLinearPathBound S δ T := by
  have hlogT_nn : 0 ≤ Real.log (Real.pi * (T : ℝ) / Real.sqrt (6 * δ)) := by
    have h18 := one_div_eight_le_log_pi_div_sqrt_six_mul hδ0 hδ1
    have hle : Real.pi / Real.sqrt (6 * δ) ≤ Real.pi * (T : ℝ) / Real.sqrt (6 * δ) :=
      div_le_div_of_nonneg_right (le_mul_of_one_le_right Real.pi_pos.le (by exact_mod_cast hT))
        (Real.sqrt_nonneg _)
    linarith [Real.log_le_log (div_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity))) hle]
  have hterm : ∀ t ∈ Finset.Icc 2 T, ‖pt t - qt t‖ ≤
      4 * Real.sqrt ((Fintype.card S : ℝ) * Real.log (Real.pi * (T : ℝ) / Real.sqrt (6 * δ))) *
        (Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹ := fun t ht ↦ by
    have ht2 : 2 ≤ t := (Finset.mem_Icc.mp ht).1
    have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
    have hmt := hmem t ht
    have hnorm := hstep t ht _ hmt.1 _ hmt.2
    rw [norm_eq_l2Norm, WithLp.ofLp_sub]
    have ht1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ t - 1)
    have hlog_le : Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)) ≤
        Real.log (Real.pi * (T : ℝ) / Real.sqrt (6 * δ)) :=
      Real.log_le_log (div_pos (mul_pos Real.pi_pos ht1_pos) (Real.sqrt_pos.mpr (by positivity)))
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : t - 1 ≤ T)) Real.pi_pos.le)
          (Real.sqrt_nonneg _))
    have hlog_nn : 0 ≤ (Fintype.card S : ℝ) * Real.log (Real.pi * (T : ℝ) / Real.sqrt (6 * δ)) :=
      mul_nonneg (Nat.cast_nonneg _) hlogT_nn
    refine hnorm.trans ((Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog_le (by positivity)) (Nat.cast_nonneg _))).trans_eq ?_)
    have hsqrt16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [mul_assoc (16 : ℝ), Real.sqrt_div (mul_nonneg (by norm_num) hlog_nn),
      Real.sqrt_mul (by norm_num), hsqrt16, div_eq_mul_inv]
  calc ∑ t ∈ Finset.Icc 2 T, ‖pt t - qt t‖
      ≤ ∑ t ∈ Finset.Icc 2 T,
          4 * Real.sqrt ((Fintype.card S : ℝ) * Real.log (Real.pi * (T : ℝ) / Real.sqrt (6 * δ))) *
            (Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹ := Finset.sum_le_sum hterm
    _ = 4 * Real.sqrt ((Fintype.card S : ℝ) * Real.log (Real.pi * (T : ℝ) / Real.sqrt (6 * δ))) *
          ∑ t ∈ Finset.Icc 2 T, (Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ 4 * Real.sqrt ((Fintype.card S : ℝ) * Real.log (Real.pi * (T : ℝ) / Real.sqrt (6 * δ))) *
          (2 * Real.sqrt (T : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_Icc_sub_one_inv_sqrt_le hT) (by positivity)
    _ = ciLinearPathBound S δ T := by
        rw [ciLinearPathBound_def]
        have h1 : (Fintype.card S : ℝ) * (T : ℝ) *
            Real.log (Real.pi * (T : ℝ) / Real.sqrt (6 * δ)) =
            ((Fintype.card S : ℝ) * Real.log (Real.pi * (T : ℝ) / Real.sqrt (6 * δ))) *
              (T : ℝ) := by ring
        rw [h1, Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) hlogT_nn)]
        ring

/-- Distance from any `p ∈ ciAmbiguitySet pHat δ t` (`t ≥ 1`) to the interval center `pHat`. -/
theorem l2Norm_sub_center_ciAmbiguitySet_le {S : Type*} [Fintype S] (pHat : S → ℝ) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {t : ℕ} (ht : 1 ≤ t) {p : S → ℝ}
    (hp : p ∈ ciAmbiguitySet pHat δ t) :
    l2Norm (p - pHat) ≤
      Real.sqrt ((Fintype.card S : ℝ) *
        Real.log (Real.pi * (t : ℝ) / Real.sqrt (6 * δ)) / (t : ℝ)) := by
  have ht0 : t ≠ 0 := by omega
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  rw [ciAmbiguitySet_def, ite_eq_right_iff.mpr (fun h ↦ absurd h ht0),
    mem_boxAmbiguitySet_iff] at hp
  have hcoord : ∀ s : S,
      (p s - pHat s) ^ 2 ≤ stdNormQuantile (1 - deltaSeq δ t / 2) ^ 2 / (4 * (t : ℝ)) := by
    intro s
    have hps := hp.2 s
    rw [ciLower_apply, ciUpper_apply] at hps
    have habs : |p s - pHat s| ≤ ciRadius δ t := abs_le.mpr ⟨by linarith, by linarith⟩
    have hrad : ciRadius δ t =
        stdNormQuantile (1 - deltaSeq δ t / 2) / (2 * Real.sqrt (t : ℝ)) := by
      rw [ciRadius_def, ite_eq_right_iff.mpr (fun h ↦ absurd h ht0)]
    rw [hrad] at habs
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs, div_pow, mul_pow, Real.sq_sqrt ht_pos.le] at hsq
    exact hsq.trans_eq (by ring)
  have htail := lemma_bounded_tail_gaussian hδ0 hδ1 ht
  rw [l2Norm_def]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ s : S, (p s - pHat s) ^ 2
      ≤ ∑ _s : S, (stdNormQuantile (1 - deltaSeq δ t / 2) ^ 2 / (4 * (t : ℝ))) :=
        Finset.sum_le_sum fun s _ ↦ hcoord s
    _ = (Fintype.card S : ℝ) * (stdNormQuantile (1 - deltaSeq δ t / 2) ^ 2 / (4 * (t : ℝ))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card S : ℝ) *
          (4 * Real.log (Real.pi * (t : ℝ) / Real.sqrt (6 * δ)) / (4 * (t : ℝ))) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right htail (by positivity))
          (Nat.cast_nonneg _)
    _ = (Fintype.card S : ℝ) *
          Real.log (Real.pi * (t : ℝ) / Real.sqrt (6 * δ)) / (t : ℝ) := by ring

/-- **Repaired consecutive confidence-interval distance bound**
(`\label{lemma:shrinking_difference}`): assuming individual containment probabilities
`1 - deltaSeq δ t` for `1 ≤ t ≤ T` and `pStar ∈ probSimplex S`, with probability at least `1 - δ`
all consecutive points `x ∈ P_{t-1}` and `y ∈ P_t` obey the repaired $\ell_2$-distance bounds. -/
theorem lemma_shrinking_difference_ci {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {pHat : ℕ → Ω → S → ℝ} {pStar : S → ℝ}
    (hpStar : pStar ∈ probSimplex S) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (T : ℕ)
    (hmeas : ∀ t ∈ Finset.Icc 1 T, NullMeasurableSet {ω | pStar ∈ ciAmbiguitySet (pHat t ω) δ t} μ)
    (hPt : ∀ t ∈ Finset.Icc 1 T,
      1 - deltaSeq δ t ≤ μ.real {ω | pStar ∈ ciAmbiguitySet (pHat t ω) δ t}) :
    1 - δ ≤ μ.real {ω |
      (∀ x ∈ ciAmbiguitySet (pHat 0 ω) δ 0, ∀ y ∈ ciAmbiguitySet (pHat 1 ω) δ 1,
        l2Norm (x - y) ≤
          Real.sqrt (16 * (Fintype.card S : ℝ) * Real.log (Real.pi / Real.sqrt (6 * δ)))) ∧
      (∀ t ∈ Finset.Icc 2 T,
        ∀ x ∈ ciAmbiguitySet (pHat (t - 1) ω) δ (t - 1),
          ∀ y ∈ ciAmbiguitySet (pHat t ω) δ t,
            l2Norm (x - y) ≤
              Real.sqrt (16 * (Fintype.card S : ℝ) *
                Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)) /
                ((t - 1 : ℕ) : ℝ)))} := by
  have hu := lemma_union_bound_finite hδ0.le T (fun ω ↦ ciAmbiguitySet_zero (pHat 0 ω) δ)
    hpStar hmeas hPt
  refine hu.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  refine ⟨fun x hx y hy ↦ ci_shrinking_diff_one_le (fun t ↦ pHat t ω) hδ0 hδ1 hx hy, ?_⟩
  intro t ht x hx y hy
  have ht2 : 2 ≤ t := (Finset.mem_Icc.mp ht).1
  have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
  exact ci_shrinking_diff_step_le (fun s ↦ pHat s ω) hδ0 hδ1 ht2
    (hω (t - 1) (by omega)) (hω t htT) hx hy

/-- **Repaired quadratic path-length bound for confidence intervals**
(`\label{lemma:all_path_lengths}`, item 1). -/
theorem lemma_all_path_lengths_ci {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {pHat : ℕ → Ω → S → ℝ} {pStar : S → ℝ}
    (hpStar : pStar ∈ probSimplex S) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {T : ℕ} (hT : 1 ≤ T)
    (hmeas : ∀ t ∈ Finset.Icc 1 T, NullMeasurableSet {ω | pStar ∈ ciAmbiguitySet (pHat t ω) δ t} μ)
    (hPt : ∀ t ∈ Finset.Icc 1 T,
      1 - deltaSeq δ t ≤ μ.real {ω | pStar ∈ ciAmbiguitySet (pHat t ω) δ t}) :
    1 - δ ≤ μ.real {ω | ∀ (pt qt : ℕ → EuclideanSpace ℝ S),
      (∀ t ∈ Finset.Icc 1 T,
        WithLp.ofLp (pt t) ∈ ciAmbiguitySet (pHat (t - 1) ω) δ (t - 1) ∧
          WithLp.ofLp (qt t) ∈ ciAmbiguitySet (pHat t ω) δ t) →
        ∑ t ∈ Finset.Icc 1 T, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2 ≤ ciPathBound S δ T} := by
  have hu := lemma_union_bound_finite hδ0.le T (fun ω ↦ ciAmbiguitySet_zero (pHat 0 ω) δ)
    hpStar hmeas hPt
  refine hu.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  intro pt qt hmem
  exact ci_quad_path_le_of_step (fun t ↦ pHat t ω) hδ0 hδ1 hT
    (fun t ht _ hx _ hy ↦ ci_shrinking_diff_step_le (fun s ↦ pHat s ω) hδ0 hδ1
      (Finset.mem_Icc.mp ht).1 (hω (t - 1) (by have := (Finset.mem_Icc.mp ht).2; omega))
      (hω t (Finset.mem_Icc.mp ht).2) hx hy) hmem

/-- **Repaired joint path-length bounds for confidence intervals**
(`\label{thm:path_length_bounds}`, item 1). -/
theorem thm_path_length_bounds_ci {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {pHat : ℕ → Ω → S → ℝ} {pStar : S → ℝ}
    (hpStar : pStar ∈ probSimplex S) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {T : ℕ} (hT : 1 ≤ T)
    (hmeas : ∀ t ∈ Finset.Icc 1 T, NullMeasurableSet {ω | pStar ∈ ciAmbiguitySet (pHat t ω) δ t} μ)
    (hPt : ∀ t ∈ Finset.Icc 1 T,
      1 - deltaSeq δ t ≤ μ.real {ω | pStar ∈ ciAmbiguitySet (pHat t ω) δ t}) :
    1 - δ ≤ μ.real {ω |
      (∀ (pt qt : ℕ → EuclideanSpace ℝ S),
        (∀ t ∈ Finset.Icc 1 T,
          WithLp.ofLp (pt t) ∈ ciAmbiguitySet (pHat (t - 1) ω) δ (t - 1) ∧
            WithLp.ofLp (qt t) ∈ ciAmbiguitySet (pHat t ω) δ t) →
          ∑ t ∈ Finset.Icc 1 T, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2 ≤ ciPathBound S δ T) ∧
      (∀ (pt qt : ℕ → EuclideanSpace ℝ S),
        (∀ t ∈ Finset.Icc 2 T,
          WithLp.ofLp (pt t) ∈ ciAmbiguitySet (pHat (t - 1) ω) δ (t - 1) ∧
            WithLp.ofLp (qt t) ∈ ciAmbiguitySet (pHat t ω) δ t) →
          ∑ t ∈ Finset.Icc 2 T, ‖pt t - qt t‖ ≤ ciLinearPathBound S δ T)} := by
  have hu := lemma_union_bound_finite hδ0.le T (fun ω ↦ ciAmbiguitySet_zero (pHat 0 ω) δ)
    hpStar hmeas hPt
  refine hu.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hst : ∀ t ∈ Finset.Icc 2 T, ∀ x ∈ ciAmbiguitySet (pHat (t - 1) ω) δ (t - 1),
      ∀ y ∈ ciAmbiguitySet (pHat t ω) δ t, l2Norm (x - y) ≤
        Real.sqrt (16 * (Fintype.card S : ℝ) *
          Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)) / ((t - 1 : ℕ) : ℝ)) :=
    fun t ht _ hx _ hy ↦ ci_shrinking_diff_step_le (fun s ↦ pHat s ω) hδ0 hδ1
      (Finset.mem_Icc.mp ht).1 (hω (t - 1) (by have := (Finset.mem_Icc.mp ht).2; omega))
      (hω t (Finset.mem_Icc.mp ht).2) hx hy
  exact ⟨fun pt qt hmem ↦ ci_quad_path_le_of_step (fun t ↦ pHat t ω) hδ0 hδ1 hT hst hmem,
    fun pt qt hmem ↦ ci_linear_path_le_of_step (fun t ↦ pHat t ω) hδ0 hδ1 hT hst hmem⟩

/-- **Infinite-horizon repaired path-length bounds for confidence intervals**: holds simultaneously
for all `T ≥ 1` with probability at least `1 - δ`. -/
theorem thm_path_length_bounds_ci_infinite {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {pHat : ℕ → Ω → S → ℝ} {pStar : S → ℝ}
    (hpStar : pStar ∈ probSimplex S) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hmeas : ∀ t : ℕ, 1 ≤ t → NullMeasurableSet {ω | pStar ∈ ciAmbiguitySet (pHat t ω) δ t} μ)
    (hPt : ∀ t : ℕ, 1 ≤ t →
      1 - deltaSeq δ t ≤ μ.real {ω | pStar ∈ ciAmbiguitySet (pHat t ω) δ t}) :
    1 - δ ≤ μ.real {ω | ∀ T : ℕ, 1 ≤ T →
      (∀ (pt qt : ℕ → EuclideanSpace ℝ S),
        (∀ t ∈ Finset.Icc 1 T,
          WithLp.ofLp (pt t) ∈ ciAmbiguitySet (pHat (t - 1) ω) δ (t - 1) ∧
            WithLp.ofLp (qt t) ∈ ciAmbiguitySet (pHat t ω) δ t) →
          ∑ t ∈ Finset.Icc 1 T, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2 ≤ ciPathBound S δ T) ∧
      (∀ (pt qt : ℕ → EuclideanSpace ℝ S),
        (∀ t ∈ Finset.Icc 2 T,
          WithLp.ofLp (pt t) ∈ ciAmbiguitySet (pHat (t - 1) ω) δ (t - 1) ∧
            WithLp.ofLp (qt t) ∈ ciAmbiguitySet (pHat t ω) δ t) →
          ∑ t ∈ Finset.Icc 2 T, ‖pt t - qt t‖ ≤ ciLinearPathBound S δ T)} := by
  have hu := lemma_union_bound_infinite hδ0.le (fun ω ↦ ciAmbiguitySet_zero (pHat 0 ω) δ)
    hpStar hmeas hPt
  refine hu.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  intro T hT
  have hst : ∀ t ∈ Finset.Icc 2 T, ∀ x ∈ ciAmbiguitySet (pHat (t - 1) ω) δ (t - 1),
      ∀ y ∈ ciAmbiguitySet (pHat t ω) δ t, l2Norm (x - y) ≤
        Real.sqrt (16 * (Fintype.card S : ℝ) *
          Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)) / ((t - 1 : ℕ) : ℝ)) :=
    fun t ht _ hx _ hy ↦ ci_shrinking_diff_step_le (fun s ↦ pHat s ω) hδ0 hδ1
      (Finset.mem_Icc.mp ht).1 (hω (t - 1)) (hω t) hx hy
  exact ⟨fun pt qt hmem ↦ ci_quad_path_le_of_step (fun t ↦ pHat t ω) hδ0 hδ1 hT hst hmem,
    fun pt qt hmem ↦ ci_linear_path_le_of_step (fun t ↦ pHat t ω) hδ0 hδ1 hT hst hmem⟩

private lemma sqrt_two_pi_lt_three : Real.sqrt (2 * Real.pi) < 3 := by
  rw [Real.sqrt_lt' (by norm_num)]
  linarith [Real.pi_lt_four]

/-- **Erratum 1 disproof of un-repaired Gaussian tail bound**
(`\label{lemma:bounded_tail_gaussian}`): for `δ = 1 / 1000 ∈ (0, 1)` and `t = 1`,
`4 log (π t) < z_{δ_t / 2}^2`. -/
theorem erratum_bounded_tail_gaussian_counterexample :
    ∃ (δ : ℝ) (t : ℕ), 0 < δ ∧ δ < 1 ∧ 1 ≤ t ∧
      4 * Real.log (Real.pi * (t : ℝ)) < stdNormQuantile (1 - deltaSeq δ t / 2) ^ 2 := by
  refine ⟨1 / 1000, 1, by norm_num, by norm_num, le_rfl, ?_⟩
  have hpi := Real.pi_gt_three
  have hd_lt : deltaSeq (1 / 1000) 1 / 2 < 1 / 3000 := by
    rw [deltaSeq_def]
    simp only [Nat.cast_one, one_pow, mul_one]
    rw [div_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hmills := div_add_one_lt_millsRatio 3
  have hq_gt : 1 / 3000 < gaussianQ 3 := by
    have hφ : 0 < gaussianPDFReal 0 1 3 := gaussianPDFReal_pos 0 1 3 one_ne_zero
    have hm : (3 : ℝ) / 10 < millsRatio 3 := by norm_num at hmills; exact hmills
    have h1 : (3 : ℝ) / 10 * gaussianPDFReal 0 1 3 < gaussianQ 3 := by
      rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal 3]
      exact mul_lt_mul_of_pos_right hm hφ
    have hsp_inv : (1 / 3 : ℝ) < (Real.sqrt (2 * Real.pi))⁻¹ :=
      (one_div (Real.sqrt (2 * Real.pi))).symm ▸
        one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by positivity)) sqrt_two_pi_lt_three
    have hexp5 : Real.exp (9 / 2 : ℝ) < 200 := by
      have hexp_le : Real.exp (9 / 2 : ℝ) ≤ Real.exp 5 := Real.exp_le_exp.mpr (by norm_num)
      have hexp5_eq : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      have he := Real.exp_one_lt_d9
      have hpow : Real.exp 1 ^ 5 < (28 / 10 : ℝ) ^ 5 :=
        pow_lt_pow_left₀ (by linarith) (Real.exp_pos 1).le (by norm_num)
      norm_num at hpow
      linarith
    have hexp_neg : (1 / 200 : ℝ) < Real.exp (-(3 : ℝ) ^ 2 / 2) := by
      rw [show -(3 : ℝ) ^ 2 / 2 = -(9 / 2 : ℝ) by norm_num, Real.exp_neg]
      exact (one_div (Real.exp (9 / 2))).symm ▸
        one_div_lt_one_div_of_lt (Real.exp_pos _) hexp5
    have hφ_gt : (1 / 600 : ℝ) < gaussianPDFReal 0 1 3 := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one,
        show -((3 : ℝ) ^ 2 / 2) = -(3 : ℝ) ^ 2 / 2 by ring]
      nlinarith [Real.exp_pos (-(3 : ℝ) ^ 2 / 2)]
    linarith
  have hd_pos : 0 < deltaSeq (1 / 1000) 1 := deltaSeq_pos (by norm_num) le_rfl
  have hd_lt1 : deltaSeq (1 / 1000) 1 < 1 := deltaSeq_lt_one (by norm_num) le_rfl
  have hQ_eq : gaussianQ (stdNormQuantile (1 - deltaSeq (1 / 1000) 1 / 2)) =
      deltaSeq (1 / 1000) 1 / 2 := by
    rw [stdNormQuantile_def, gaussianQ_quantile_gaussianReal ⟨by linarith, by linarith⟩]
    ring
  have hz_gt : 3 < stdNormQuantile (1 - deltaSeq (1 / 1000) 1 / 2) := by
    by_contra hle
    have hanti := antitone_gaussianQ (not_lt.mp hle)
    rw [hQ_eq] at hanti
    linarith
  have hlog_lt : Real.log (Real.pi * ((1 : ℕ) : ℝ)) < 2 := by
    have he := Real.exp_one_gt_d9
    have hexp2_eq : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    have hexp2 : Real.pi * ((1 : ℕ) : ℝ) < Real.exp 2 := by
      have hpi4 := Real.pi_lt_four
      push_cast
      nlinarith
    have hl := Real.log_lt_log (by positivity) hexp2
    rwa [Real.log_exp] at hl
  have hsq_gt : 9 < stdNormQuantile (1 - deltaSeq (1 / 1000) 1 / 2) ^ 2 := by nlinarith
  push_cast at hlog_lt
  linarith

/-- **Erratum 1 disproof of un-repaired interval diameter bound**
(`\label{Lemma:shrinking_interval}`): for `S = Fin 2`, `pHat = ![1/2, 1/2] ∈ probSimplex (Fin 2)`,
`δ = exp (-60) ∈ (0, 1)`, and `t = 25`, `ciAmbiguitySet pHat δ 25` equals the full simplex and
contains `x = ![1, 0], y = ![0, 1]` violating `‖x - y‖ ≤ √(4 |S| log (π t) / t)`. -/
theorem erratum_shrinking_interval_counterexample :
    ∃ (pHat x y : Fin 2 → ℝ) (δ : ℝ) (t : ℕ),
      pHat ∈ probSimplex (Fin 2) ∧ 0 < δ ∧ δ < 1 ∧ 1 ≤ t ∧
      x ∈ ciAmbiguitySet pHat δ t ∧ y ∈ ciAmbiguitySet pHat δ t ∧
      Real.sqrt (4 * (Fintype.card (Fin 2) : ℝ) * Real.log (Real.pi * (t : ℝ)) / (t : ℝ)) <
        l2Norm (x - y) := by
  let pHat : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let x : Fin 2 → ℝ := ![1, 0]
  let y : Fin 2 → ℝ := ![0, 1]
  let δ : ℝ := Real.exp (-60)
  have hpHat : pHat ∈ probSimplex (Fin 2) := by
    refine ⟨fun s ↦ by fin_cases s <;> norm_num [pHat], ?_⟩
    norm_num [pHat, Fin.sum_univ_two]
  have hδ0 : 0 < δ := Real.exp_pos _
  have hδ1 : δ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hd_lt : deltaSeq δ 25 / 2 < δ := by
    rw [deltaSeq_def]
    have hpi := Real.pi_gt_three
    have hden : (6 : ℝ) < 2 * (Real.pi ^ 2 * ((25 : ℕ) : ℝ) ^ 2) := by push_cast; nlinarith
    rw [div_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hmills := div_add_one_lt_millsRatio 10
  have hq10 : δ < gaussianQ 10 := by
    have hφ : 0 < gaussianPDFReal 0 1 10 := gaussianPDFReal_pos 0 1 10 one_ne_zero
    have hm : (10 : ℝ) / 101 < millsRatio 10 := by norm_num at hmills; exact hmills
    have h1 : (10 : ℝ) / 101 * gaussianPDFReal 0 1 10 < gaussianQ 10 := by
      rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal 10]
      exact mul_lt_mul_of_pos_right hm hφ
    have hsp_inv : (1 / 3 : ℝ) < (Real.sqrt (2 * Real.pi))⁻¹ :=
      (one_div (Real.sqrt (2 * Real.pi))).symm ▸
        one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by positivity)) sqrt_two_pi_lt_three
    have hexp4 : (303 / 10 : ℝ) < Real.exp 4 := by
      have hexp4_eq : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      have he := Real.exp_one_gt_d9
      have hpow : (27 / 10 : ℝ) ^ 4 < Real.exp 1 ^ 4 :=
        pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
      norm_num at hpow
      linarith
    have hexp_neg4 : Real.exp (-4 : ℝ) < 10 / 303 := by
      rw [Real.exp_neg, ← one_div, div_lt_div_iff₀ (Real.exp_pos 4) (by norm_num)]
      linarith
    have hφ_gt : Real.exp (-54 : ℝ) < (10 / 101 : ℝ) * gaussianPDFReal 0 1 10 := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one,
        show -((10 : ℝ) ^ 2 / 2) = (-50 : ℝ) by norm_num,
        show (-54 : ℝ) = -4 + -50 by norm_num, Real.exp_add]
      have he50 : 0 < Real.exp (-50 : ℝ) := Real.exp_pos _
      have hcoef : Real.exp (-4 : ℝ) < (10 / 101 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ := by
        nlinarith
      nlinarith
    have h54 : δ < Real.exp (-54 : ℝ) := Real.exp_lt_exp.mpr (by norm_num)
    linarith
  have hd0 : 0 < deltaSeq δ 25 := deltaSeq_pos hδ0 (by norm_num)
  have hd1 : deltaSeq δ 25 < 1 := deltaSeq_lt_one hδ1 (by norm_num)
  have hQ_eq : gaussianQ (stdNormQuantile (1 - deltaSeq δ 25 / 2)) = deltaSeq δ 25 / 2 := by
    rw [stdNormQuantile_def, gaussianQ_quantile_gaussianReal ⟨by linarith, by linarith⟩]
    ring
  have hz_gt : 10 < stdNormQuantile (1 - deltaSeq δ 25 / 2) := by
    by_contra hle
    have hanti := antitone_gaussianQ (not_lt.mp hle)
    rw [hQ_eq] at hanti
    linarith
  have hrad_gt : 1 < ciRadius δ 25 := by
    rw [ciRadius_def, ite_eq_right_iff.mpr (by norm_num),
      show Real.sqrt ((25 : ℕ) : ℝ) = 5 by
        rw [show ((25 : ℕ) : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    linarith
  have hx_mem : x ∈ ciAmbiguitySet pHat δ 25 := by
    rw [ciAmbiguitySet_def, ite_eq_right_iff.mpr (by norm_num), mem_boxAmbiguitySet_iff]
    refine ⟨⟨fun s ↦ by fin_cases s <;> norm_num [x], by norm_num [x, Fin.sum_univ_two]⟩,
      fun s ↦ ?_⟩
    rw [ciLower_apply, ciUpper_apply]
    fin_cases s <;> simp [pHat, x] <;> constructor <;> linarith
  have hy_mem : y ∈ ciAmbiguitySet pHat δ 25 := by
    rw [ciAmbiguitySet_def, ite_eq_right_iff.mpr (by norm_num), mem_boxAmbiguitySet_iff]
    refine ⟨⟨fun s ↦ by fin_cases s <;> norm_num [y], by norm_num [y, Fin.sum_univ_two]⟩,
      fun s ↦ ?_⟩
    rw [ciLower_apply, ciUpper_apply]
    fin_cases s <;> simp [pHat, y] <;> constructor <;> linarith
  have hnorm_xy : l2Norm (x - y) = Real.sqrt 2 := by
    rw [l2Norm_def, Fin.sum_univ_two]
    norm_num [x, y]
  have hlog_lt : Real.log (Real.pi * ((25 : ℕ) : ℝ)) < 5 := by
    have hexp5_gt : Real.pi * ((25 : ℕ) : ℝ) < Real.exp 5 := by
      have hexp5_eq : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      have he := Real.exp_one_gt_d9
      have hpow : (27 / 10 : ℝ) ^ 5 < Real.exp 1 ^ 5 :=
        pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
      norm_num at hpow
      push_cast
      linarith [Real.pi_lt_four]
    have hl := Real.log_lt_log (by positivity) hexp5_gt
    rwa [Real.log_exp] at hl
  have hlog_nn : 0 ≤ Real.log (Real.pi * ((25 : ℕ) : ℝ)) :=
    Real.log_nonneg (by push_cast; linarith [Real.pi_gt_three])
  refine ⟨pHat, x, y, δ, 25, hpHat, hδ0, hδ1, by norm_num, hx_mem, hy_mem, ?_⟩
  rw [hnorm_xy]
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  simp only [Fintype.card_fin]
  push_cast
  push_cast at hlog_lt hlog_nn
  linarith

/-- **Erratum 1 disproof of un-repaired CI path-length bounds**
(`\label{lemma:shrinking_difference}`, `\label{lemma:all_path_lengths}` (1),
`\label{thm:path_length_bounds}` (1)): on a genuine infinite i.i.d. uniform binary process
`(Ω, μ, X)` with `pStar = ![1/2, 1/2]` and `δ = exp (-4060)`, all confidence sets on `t ≤ 2000`
equal `probSimplex (Fin 2)` (containing `pStar` with probability `1`), yet refutations hold at
`t = 101` and `T = 2000`. -/
theorem erratum_ci_path_lengths_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : ℕ → Ω → Fin 2) (pStar : Fin 2 → ℝ) (δ : ℝ),
      (∀ k, Measurable (X k)) ∧ iIndepFun X μ ∧ pStar ∈ probSimplex (Fin 2) ∧
      (∀ k s, μ.real {ω | X k ω = s} = pStar s) ∧ 0 < δ ∧ δ < 1 ∧
      (∀ t ∈ Finset.Icc 1 2000, ∀ ω,
        ciAmbiguitySet (empiricalDist X t ω) δ t = probSimplex (Fin 2)) ∧
      (∀ t ∈ Finset.Icc 1 2000,
        1 - deltaSeq δ t ≤ μ.real {ω | pStar ∈ ciAmbiguitySet (empiricalDist X t ω) δ t}) ∧
      1 - δ ≤ μ.real {ω | ∀ t ≤ 2000, pStar ∈ ciAmbiguitySet (empiricalDist X t ω) δ t} ∧
      (¬ 1 - δ ≤ μ.real {ω | ∀ t ∈ Finset.Icc 2 2000,
        ∀ x ∈ ciAmbiguitySet (empiricalDist X (t - 1) ω) δ (t - 1),
          ∀ y ∈ ciAmbiguitySet (empiricalDist X t ω) δ t,
            l2Norm (x - y) ≤
              Real.sqrt (16 * (Fintype.card (Fin 2) : ℝ) *
                Real.log (Real.pi * ((t - 1 : ℕ) : ℝ)) / ((t - 1 : ℕ) : ℝ))}) ∧
      (¬ 1 - δ ≤ μ.real {ω | ∀ (pt qt : ℕ → EuclideanSpace ℝ (Fin 2)),
        (∀ t ∈ Finset.Icc 1 2000,
          WithLp.ofLp (pt t) ∈ ciAmbiguitySet (empiricalDist X (t - 1) ω) δ (t - 1) ∧
            WithLp.ofLp (qt t) ∈ ciAmbiguitySet (empiricalDist X t ω) δ t) →
          ∑ t ∈ Finset.Icc 1 2000, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2 ≤
            8 * (Fintype.card (Fin 2) : ℝ) * Real.log (Real.pi * 2000) *
              (2 + Real.log 2000)}) ∧
      (¬ 1 - δ ≤ μ.real {ω | ∀ (pt qt : ℕ → EuclideanSpace ℝ (Fin 2)),
        (∀ t ∈ Finset.Icc 2 2000,
          WithLp.ofLp (pt t) ∈ ciAmbiguitySet (empiricalDist X (t - 1) ω) δ (t - 1) ∧
            WithLp.ofLp (qt t) ∈ ciAmbiguitySet (empiricalDist X t ω) δ t) →
          ∑ t ∈ Finset.Icc 2 2000, ‖pt t - qt t‖ ≤
            8 * Real.sqrt ((Fintype.card (Fin 2) : ℝ) * 2000 * Real.log (Real.pi * 2000))}) := by
  obtain ⟨μ, hμ, hX, hindep, hpStar, hlaw⟩ := fin2_uniform_iid_space
  let pStar : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let X : ℕ → (ℕ → Fin 2) → Fin 2 := fun k ω ↦ ω k
  let δ : ℝ := Real.exp (-4060)
  have hδ0 : 0 < δ := Real.exp_pos _
  have hδ1 : δ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hmills90 := div_add_one_lt_millsRatio 90
  have hq90 : δ < gaussianQ 90 := by
    have hφ : 0 < gaussianPDFReal 0 1 90 := gaussianPDFReal_pos 0 1 90 one_ne_zero
    have hm : (90 : ℝ) / 8101 < millsRatio 90 := by norm_num at hmills90; exact hmills90
    have h1 : (90 : ℝ) / 8101 * gaussianPDFReal 0 1 90 < gaussianQ 90 := by
      rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal 90]
      exact mul_lt_mul_of_pos_right hm hφ
    have hsp_inv : (1 / 3 : ℝ) < (Real.sqrt (2 * Real.pi))⁻¹ :=
      (one_div (Real.sqrt (2 * Real.pi))).symm ▸
        one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by positivity)) sqrt_two_pi_lt_three
    have hexp6 : (300 : ℝ) < Real.exp 6 := by
      have hexp6_eq : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
      have he := Real.exp_one_gt_d9
      have hpow : (27 / 10 : ℝ) ^ 6 < Real.exp 1 ^ 6 :=
        pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
      norm_num at hpow
      linarith
    have hexp_neg6 : Real.exp (-6 : ℝ) < 1 / 300 := by
      rw [Real.exp_neg, ← one_div, div_lt_div_iff₀ (Real.exp_pos 6) (by norm_num)]
      linarith
    have hφ_gt : Real.exp (-4056 : ℝ) < (90 / 8101 : ℝ) * gaussianPDFReal 0 1 90 := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one,
        show -((90 : ℝ) ^ 2 / 2) = (-4050 : ℝ) by norm_num,
        show (-4056 : ℝ) = -6 + -4050 by norm_num, Real.exp_add]
      have he4050 : 0 < Real.exp (-4050 : ℝ) := Real.exp_pos _
      have hcoef : Real.exp (-6 : ℝ) < (90 / 8101 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ := by
        nlinarith
      nlinarith
    have h4056 : δ < Real.exp (-4056 : ℝ) := Real.exp_lt_exp.mpr (by norm_num)
    linarith
  have hfull : ∀ t ∈ Finset.Icc 1 2000, ∀ ω,
      ciAmbiguitySet (empiricalDist X t ω) δ t = probSimplex (Fin 2) := by
    intro t ht ω
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have ht2000 : t ≤ 2000 := (Finset.mem_Icc.mp ht).2
    have ht0 : t ≠ 0 := by omega
    have hd_lt : deltaSeq δ t / 2 < δ := by
      rw [deltaSeq_def]
      have hpi := Real.pi_gt_three
      have ht_ge : (1 : ℝ) ≤ t := by exact_mod_cast ht1
      have htsq : (1 : ℝ) ≤ (t : ℝ) ^ 2 := one_le_pow₀ ht_ge
      have hden : (6 : ℝ) < 2 * (Real.pi ^ 2 * (t : ℝ) ^ 2) := by nlinarith
      rw [div_div, div_lt_iff₀ (by positivity)]
      nlinarith
    have hd0 : 0 < deltaSeq δ t := deltaSeq_pos hδ0 ht1
    have hd1 : deltaSeq δ t < 1 := deltaSeq_lt_one hδ1 ht1
    have hQ_eq : gaussianQ (stdNormQuantile (1 - deltaSeq δ t / 2)) = deltaSeq δ t / 2 := by
      rw [stdNormQuantile_def, gaussianQ_quantile_gaussianReal ⟨by linarith, by linarith⟩]
      ring
    have hz_gt : 90 < stdNormQuantile (1 - deltaSeq δ t / 2) := by
      by_contra hle
      have hanti := antitone_gaussianQ (not_lt.mp hle)
      rw [hQ_eq] at hanti
      linarith
    have hsqrt_lt : 2 * Real.sqrt (t : ℝ) < 90 := by
      have hsqrt2000 : Real.sqrt (t : ℝ) < 45 := by
        rw [Real.sqrt_lt' (by norm_num)]
        have : (t : ℝ) ≤ 2000 := by exact_mod_cast ht2000
        linarith
      linarith
    have hrad_gt : 1 < ciRadius δ t := by
      rw [ciRadius_def, ite_eq_right_iff.mpr (fun h ↦ absurd h ht0), one_lt_div (by positivity)]
      linarith
    rw [ciAmbiguitySet_def, ite_eq_right_iff.mpr (fun h ↦ absurd h ht0)]
    refine Subset.antisymm (boxAmbiguitySet_subset_probSimplex _ _) fun p hp ↦ ⟨hp, fun s ↦ ?_⟩
    have hemp := empiricalDist_mem_probSimplex X ht1 ω
    have hemp0 := hemp.1 s
    have hemp1 := probSimplex_le_one hemp s
    have hp0 := hp.1 s
    have hp1 := probSimplex_le_one hp s
    rw [ciLower_apply, ciUpper_apply]
    exact ⟨by linarith, by linarith⟩
  have hind_cont : ∀ t ∈ Finset.Icc 1 2000,
      1 - deltaSeq δ t ≤ μ.real {ω | pStar ∈ ciAmbiguitySet (empiricalDist X t ω) δ t} := by
    intro t ht
    have heq : {ω | pStar ∈ ciAmbiguitySet (empiricalDist X t ω) δ t} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [hfull t ht ω]
      exact hpStar
    rw [heq, probReal_univ]
    linarith [deltaSeq_pos hδ0 (Finset.mem_Icc.mp ht).1]
  have hunif_cont :
      1 - δ ≤ μ.real {ω | ∀ t ≤ 2000, pStar ∈ ciAmbiguitySet (empiricalDist X t ω) δ t} := by
    have heq : {ω | ∀ t ≤ 2000, pStar ∈ ciAmbiguitySet (empiricalDist X t ω) δ t} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro t ht2000
      rcases Nat.eq_zero_or_pos t with rfl | ht1
      · rw [ciAmbiguitySet_zero]; exact hpStar
      · rw [hfull t (Finset.mem_Icc.mpr ⟨ht1, ht2000⟩) ω]
        exact hpStar
    rw [heq, probReal_univ]
    linarith
  let e0 : Fin 2 → ℝ := ![1, 0]
  let e1 : Fin 2 → ℝ := ![0, 1]
  have he0_simp : e0 ∈ probSimplex (Fin 2) :=
    ⟨fun s ↦ by fin_cases s <;> norm_num [e0], by norm_num [e0, Fin.sum_univ_two]⟩
  have he1_simp : e1 ∈ probSimplex (Fin 2) :=
    ⟨fun s ↦ by fin_cases s <;> norm_num [e1], by norm_num [e1, Fin.sum_univ_two]⟩
  have hnorm_e01 : l2Norm (e0 - e1) = Real.sqrt 2 := by
    rw [l2Norm_def, Fin.sum_univ_two]; norm_num [e0, e1]
  have hpi_lt : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
  have hlog2000 : Real.log (Real.pi * 2000) < 9 := by
    have hexp9_gt : Real.pi * 2000 < Real.exp 9 := by
      have hexp9_eq : Real.exp 9 = Real.exp 1 ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
      have he := Real.exp_one_gt_d9
      have hpow : (27 / 10 : ℝ) ^ 9 < Real.exp 1 ^ 9 :=
        pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
      norm_num at hpow
      linarith
    have hl := Real.log_lt_log (by positivity) hexp9_gt
    rwa [Real.log_exp] at hl
  have hlog2000_plain : Real.log 2000 < 9 :=
    (Real.log_lt_log (by norm_num) (by linarith [Real.pi_gt_three])).trans hlog2000
  have hlog100 : Real.log (Real.pi * 100) < 6 := by
    have hexp6_gt : Real.pi * 100 < Real.exp 6 := by
      have hexp6_eq : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
      have he := Real.exp_one_gt_d9
      have hpow : (27 / 10 : ℝ) ^ 6 < Real.exp 1 ^ 6 :=
        pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
      norm_num at hpow
      linarith
    have hl := Real.log_lt_log (by positivity) hexp6_gt
    rwa [Real.log_exp] at hl
  let pt : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 e0
  let qt : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 e1
  have hpt_qt_norm : ∀ t, ‖pt t - qt t‖ = Real.sqrt 2 := fun _ ↦ by
    rw [norm_eq_l2Norm, WithLp.ofLp_sub]; exact hnorm_e01
  have hpt_qt_sq : ∀ t, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2 = 1 := fun t ↦ by
    rw [hpt_qt_norm t, Real.sq_sqrt (by norm_num)]; norm_num
  have hmem_all : ∀ ω, ∀ t ∈ Finset.Icc 1 2000,
      WithLp.ofLp (pt t) ∈ ciAmbiguitySet (empiricalDist X (t - 1) ω) δ (t - 1) ∧
        WithLp.ofLp (qt t) ∈ ciAmbiguitySet (empiricalDist X t ω) δ t := by
    intro ω t ht
    have ht' := Finset.mem_Icc.mp ht
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_or_lt_of_le ht'.1 with rfl | ht2
      · simp [pt, he0_simp]
      · rw [hfull (t - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) ω]; exact he0_simp
    · rw [hfull t ht ω]; exact he1_simp
  refine ⟨ℕ → Fin 2, inferInstance, μ, hμ, X, pStar, δ, hX, hindep, hpStar, hlaw, hδ0, hδ1,
    hfull, hind_cont, hunif_cont, ?_, ?_, ?_⟩
  · have hemp : {ω | ∀ t ∈ Finset.Icc 2 2000,
        ∀ x ∈ ciAmbiguitySet (empiricalDist X (t - 1) ω) δ (t - 1),
          ∀ y ∈ ciAmbiguitySet (empiricalDist X t ω) δ t,
            l2Norm (x - y) ≤
              Real.sqrt (16 * (Fintype.card (Fin 2) : ℝ) *
                Real.log (Real.pi * ((t - 1 : ℕ) : ℝ)) / ((t - 1 : ℕ) : ℝ))} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_le]
      refine ⟨101, Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩, e0, ?_, e1, ?_, ?_⟩
      · rw [hfull 100 (Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩) ω]; exact he0_simp
      · rw [hfull 101 (Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩) ω]; exact he1_simp
      · rw [hnorm_e01]
        have hlog100_nn : 0 ≤ Real.log (Real.pi * 100) :=
          Real.log_nonneg (by nlinarith [Real.pi_gt_three])
        have hnn : 0 ≤ 16 * (Fintype.card (Fin 2) : ℝ) * Real.log (Real.pi * ((101 - 1 : ℕ) : ℝ)) /
            ((101 - 1 : ℕ) : ℝ) := by
          simp only [Fintype.card_fin]
          norm_num
          exact div_nonneg (mul_nonneg (by norm_num) hlog100_nn) (by norm_num)
        refine Real.sqrt_lt_sqrt hnn ?_
        simp only [Fintype.card_fin]
        norm_num
        linarith
    rw [hemp, measureReal_empty]
    linarith
  · have hemp : {ω | ∀ (pt qt : ℕ → EuclideanSpace ℝ (Fin 2)),
        (∀ t ∈ Finset.Icc 1 2000,
          WithLp.ofLp (pt t) ∈ ciAmbiguitySet (empiricalDist X (t - 1) ω) δ (t - 1) ∧
            WithLp.ofLp (qt t) ∈ ciAmbiguitySet (empiricalDist X t ω) δ t) →
          ∑ t ∈ Finset.Icc 1 2000, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2 ≤
            8 * (Fintype.card (Fin 2) : ℝ) * Real.log (Real.pi * 2000) *
              (2 + Real.log 2000)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_le]
      refine ⟨pt, qt, hmem_all ω, ?_⟩
      have hsum : ∑ t ∈ Finset.Icc 1 2000, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2 = 2000 := by
        simp_rw [hpt_qt_sq]; simp [Finset.sum_const, Nat.card_Icc]
      rw [hsum]
      simp only [Fintype.card_fin]
      push_cast
      have hlog_pos1 : 0 ≤ Real.log (Real.pi * 2000) :=
        Real.log_nonneg (by nlinarith [Real.pi_gt_three])
      have hlog_pos2 : 0 ≤ 2 + Real.log 2000 := by
        linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2000)]
      nlinarith
    rw [hemp, measureReal_empty]
    linarith
  · have hemp : {ω | ∀ (pt qt : ℕ → EuclideanSpace ℝ (Fin 2)),
        (∀ t ∈ Finset.Icc 2 2000,
          WithLp.ofLp (pt t) ∈ ciAmbiguitySet (empiricalDist X (t - 1) ω) δ (t - 1) ∧
            WithLp.ofLp (qt t) ∈ ciAmbiguitySet (empiricalDist X t ω) δ t) →
          ∑ t ∈ Finset.Icc 2 2000, ‖pt t - qt t‖ ≤
            8 * Real.sqrt ((Fintype.card (Fin 2) : ℝ) * 2000 * Real.log (Real.pi * 2000))} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_le]
      refine ⟨pt, qt, fun t ht ↦ hmem_all ω t (Finset.mem_Icc.mpr
        ⟨by linarith [(Finset.mem_Icc.mp ht).1], (Finset.mem_Icc.mp ht).2⟩), ?_⟩
      have hsum : ∑ t ∈ Finset.Icc 2 2000, ‖pt t - qt t‖ = 1999 * Real.sqrt 2 := by
        simp_rw [hpt_qt_norm]; simp [Finset.sum_const, Nat.card_Icc]
      rw [hsum]
      simp only [Fintype.card_fin]
      push_cast
      have hlog_nn : 0 ≤ Real.log (Real.pi * 2000) :=
        Real.log_nonneg (by nlinarith [Real.pi_gt_three])
      have hsq : (8 * Real.sqrt ((2 : ℝ) * 2000 * Real.log (Real.pi * 2000))) ^ 2 <
          (1999 * Real.sqrt 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by norm_num)]
        nlinarith
      nlinarith [Real.sqrt_nonneg ((2 : ℝ) * 2000 * Real.log (Real.pi * 2000)), Real.sqrt_nonneg 2]
    rw [hemp, measureReal_empty]
    linarith

end ConfidenceIntervalPathLengths

end Papers.arxiv_2304_05377

end
