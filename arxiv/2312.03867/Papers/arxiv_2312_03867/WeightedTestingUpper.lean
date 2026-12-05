module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Monteiro Paes, Ananda Theertha
   Suresh, Alex Beutel, Flavio P. Calmon, Ahmad Beirami, "Multi-Group Fairness Evaluation via
   Conditional Value-at-Risk Testing", arXiv:2312.03867 (v2), https://arxiv.org/abs/2312.03867,
   DOI: https://doi.org/10.1109/JSAIT.2024.3397741. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03867.MultinomialFiberBounds
public import Papers.arxiv_2312_03867.MultiGroupTesting
public import PaperLib.InformationTheory.Renyi.Entropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Achievability and Sample Complexity for Weighted-Sampling CVaR Fairness Testing

Formalization of Section 5.3 (`thm:weighted_upper_new`, `cor:samplecomplexityalg`, `eq:renyi`) and
Appendix C (`sec:upper_bound_CVaR`) of `arXiv:2312.03867v2` under i.i.d. weighted sampling:

1. **Theorem 1 (`thm:weighted_upper_new`)**: `weightedUpperConst`, `thm_weighted_upper` for all
   `n ≥ 2`, and `thm_weighted_upper_small_nv` with the sharp Appendix C constants `(256e, 128e)`
   in the small-count regime `∀ g, n * v_g ≤ 1`.
2. **Base-2 Rényi entropy & Corollary 1 (`cor:samplecomplexityalg`, `eq:renyi`)**:
   `renyiEntropyBaseTwo`, `renyiEntropyBaseTwo_eq_pmfRenyiEntropy`, `two_rpow_renyi_two_thirds`,
   `two_rpow_half_renyi_two_thirds_le_sqrt_card`, `tiltedGroupDist`, and
   `cor_sample_complexity_weighted`.

## Source correspondence
* `main.tex`: `\label{thm:weighted_upper_general}`,
  `\label{cor:samplecomplexityalg}`.
* `theoretical.tex`: `\label{sec:upper_bound_CVaR}`.
-/

public section

namespace Papers.arxiv_2312_03867

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Finset

section WeightedSamplingAndTheorem1

private lemma L_mem_Icc {Z : Type*} {L : Z → ℝ} (hL : ∀ z, L z = 0 ∨ L z = 1) (z : Z) :
    L z ∈ Set.Icc (0 : ℝ) 1 := by rcases hL z with h | h <;> rw [h] <;> norm_num

private lemma binomial_sum_eq_one {n : ℕ} (v : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * v ^ k * (1 - v) ^ (n - k) = 1 := by
  rw [Finset.sum_congr rfl fun k _ ↦ show (n.choose k : ℝ) * v ^ k * (1 - v) ^ (n - k) =
      v ^ k * (1 - v) ^ (n - k) * (n.choose k : ℝ) by ring, ← add_pow]; simp

private lemma binomial_prob_ge_two_mono {n : ℕ} (hn : 2 ≤ n) {u v : ℝ}
    (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    1 - (1 - u) ^ n - (n : ℝ) * u * (1 - u) ^ (n - 1) ≤
      1 - (1 - v) ^ n - (n : ℝ) * v * (1 - v) ^ (n - 1) := by
  have hant : AntitoneOn (fun t : ℝ ↦ (1 - t) ^ n + (n : ℝ) * t * (1 - t) ^ (n - 1))
      (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (by fun_prop) (by fun_prop) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have h1 := ((hasDerivAt_id x).const_sub 1).pow n
    have h2 : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * t * (1 - t) ^ (n - 1))
        ((n : ℝ) * (1 - x) ^ (n - 1) -
          (n : ℝ) * ((n : ℝ) - 1) * x * (1 - x) ^ (n - 2)) x := by
      have hmul := ((hasDerivAt_id x).const_mul (n : ℝ)).mul
        (((hasDerivAt_id x).const_sub 1).pow (n - 1))
      refine hmul.congr_deriv ?_
      simp only [id_eq, Pi.pow_apply, mul_one, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
        show n - 1 - 1 = n - 2 by omega]
      ring
    have hd : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ n + (n : ℝ) * t * (1 - t) ^ (n - 1))
        (-((n : ℝ) * ((n : ℝ) - 1) * x * (1 - x) ^ (n - 2))) x := by
      refine (h1.add h2).congr_deriv ?_
      simp only [id_eq]
      ring
    rw [hd.deriv]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := mod_cast hn
    have hnn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) * x * (1 - x) ^ (n - 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hx.1.le)
        (pow_nonneg (sub_nonneg.mpr hx.2.le) (n - 2))
    linarith
  linarith [hant ⟨hu0, huv.trans hv1⟩ ⟨hu0.trans huv, hv1⟩ huv]

private lemma sum_binomial_ge_one {n : ℕ} {v : ℝ} :
    (∑ k ∈ Finset.range (n + 1),
        if 1 ≤ k then (n.choose k : ℝ) * v ^ k * (1 - v) ^ (n - k) else 0) = 1 - (1 - v) ^ n := by
  have hbin := binomial_sum_eq_one (n := n) v; rw [Finset.sum_range_succ'] at hbin ⊢
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, one_mul] at hbin ⊢
  rw [ite_eq_right (by omega : ¬ 1 ≤ 0), add_zero,
    Finset.sum_congr rfl fun k _ ↦ ite_eq_left (Nat.succ_le_succ (Nat.zero_le k))]; linarith

private lemma sum_binomial_ge_two {n : ℕ} (hn : 1 ≤ n) {v : ℝ} :
    (∑ k ∈ Finset.range (n + 1),
        if 2 ≤ k then (n.choose k : ℝ) * v ^ k * (1 - v) ^ (n - k) else 0) =
      1 - (1 - v) ^ n - (n : ℝ) * v * (1 - v) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hbin := binomial_sum_eq_one (n := m + 1) v
  rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hbin ⊢
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, one_mul,
    Nat.add_sub_cancel, Nat.zero_add, Nat.choose_one_right, pow_one, mul_one] at hbin ⊢
  rw [ite_eq_right (by omega : ¬ 2 ≤ 0), ite_eq_right (by omega : ¬ 2 ≤ 0 + 1), add_zero,
    add_zero, Finset.sum_congr rfl fun k _ ↦ ite_eq_left (by omega : 2 ≤ k + 1 + 1)]
  rw [show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring] at hbin ⊢; linarith

private lemma p₁_pos_of_pos {n : ℕ} (hn : 1 ≤ n) {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) :
    0 < 1 - (1 - v) ^ n := by
  linarith [show (1 - v) ^ n ≤ 1 - v by
    simpa only [pow_one] using pow_le_pow_of_le_one (sub_nonneg.mpr hv1) (by linarith) hn]

private lemma p₂_pos_of_pos {n : ℕ} (hn : 2 ≤ n) {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) :
    0 < 1 - (1 - v) ^ n - (n : ℝ) * v * (1 - v) ^ (n - 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := mod_cast (by omega : 0 < n)
  by_cases hnv : (n : ℝ) * v ≤ 1
  · exact lt_of_lt_of_le (by positivity) (binomial_ge_two_lower_bound hn hv0.le hnv)
  · rw [not_le] at hnv
    have hbase := binomial_ge_two_lower_bound hn (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
      (by field_simp [hn_pos.ne']; exact le_rfl)
    exact lt_of_lt_of_le (by positivity) (hbase.trans (binomial_prob_ge_two_mono hn
      (by positivity) ((div_le_iff₀ hn_pos).mpr (by linarith)) hv1))

private lemma iid_group_term_le {n k₀ : ℕ} (hn : 0 < n) {v w pk c : ℝ}
    (hv0 : 0 < v) (hv1 : v ≤ 1) (hp0 : 0 < pk) (hp1 : pk ≤ 1) (hc0 : c ^ 2 ≤ 1)
    (hpk : (∑ k ∈ Finset.range (n + 1),
      if k₀ ≤ k then (n.choose k : ℝ) * v ^ k * (1 - v) ^ (n - k) else 0) = pk) (B : ℕ → ℝ) :
    ((∀ k, k₀ ≤ k → B k ≤ 1 / 4) →
      (w / pk) ^ 2 * ((∑ k ∈ Finset.range (n + 1), if k₀ ≤ k then
          (n.choose k : ℝ) * v ^ k * (1 - v) ^ (n - k) * B k else 0) + c ^ 2 * pk * (1 - pk)) ≤
        (5 / 4 : ℝ) * (w ^ 2 / pk)) ∧
    (∀ C_inv C_tail C_lb : ℝ, (∀ k, k₀ ≤ k → B k ≤ C_inv / ((k : ℝ) + 1)) → 0 ≤ C_inv →
      pk * (1 - pk) ≤ C_tail / ((n : ℝ) * v) → C_lb ≤ pk → 0 < C_lb →
      (w / pk) ^ 2 * ((∑ k ∈ Finset.range (n + 1), if k₀ ≤ k then
          (n.choose k : ℝ) * v ^ k * (1 - v) ^ (n - k) * B k else 0) + c ^ 2 * pk * (1 - pk)) ≤
        ((C_inv + C_tail) / C_lb ^ 2) * (w ^ 2 / ((n : ℝ) * v))) := by
  have hwt (k : ℕ) : 0 ≤ (n.choose k : ℝ) * v ^ k * (1 - v) ^ (n - k) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hv0.le k))
      (pow_nonneg (sub_nonneg.mpr hv1) (n - k))
  refine ⟨fun hB ↦ ?_, fun C_inv C_tail C_lb hB hC_inv htail hlb hC_lb ↦ ?_⟩
  · have hq : (∑ k ∈ Finset.range (n + 1), if k₀ ≤ k then
        (n.choose k : ℝ) * v ^ k * (1 - v) ^ (n - k) * B k else 0) ≤ (1 / 4 : ℝ) * pk := by
      rw [← hpk, Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
      split_ifs with hk
      · exact (mul_le_mul_of_nonneg_left (hB k hk) (hwt k)).trans_eq (mul_comm ..)
      · rw [mul_zero]
    have hmul : c ^ 2 * (pk * (1 - pk)) ≤ 1 * (pk * (1 - pk)) :=
      mul_le_mul_of_nonneg_right hc0 (mul_nonneg hp0.le (sub_nonneg.mpr hp1))
    calc (w / pk) ^ 2 * _ ≤ (w / pk) ^ 2 * ((5 / 4 : ℝ) * pk) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg pk]) (sq_nonneg _)
      _ = (5 / 4 : ℝ) * (w ^ 2 / pk) := by rw [div_pow]; field_simp [hp0.ne']
  · have hn_pos : (0 : ℝ) < (n : ℝ) := mod_cast hn; have hnv_pos := mul_pos hn_pos hv0
    have hq : (∑ k ∈ Finset.range (n + 1), if k₀ ≤ k then
        (n.choose k : ℝ) * v ^ k * (1 - v) ^ (n - k) * B k else 0) ≤ C_inv / ((n : ℝ) * v) := by
      refine (Finset.sum_le_sum (g := fun k : ℕ ↦ (n.choose k : ℝ) * v ^ k *
          (1 - v) ^ (n - k) / ((k : ℝ) + 1) * C_inv) fun k _ ↦ ?_).trans ?_
      · split_ifs with hk
        · exact (mul_le_mul_of_nonneg_left (hB k hk) (hwt k)).trans_eq (by ring)
        · exact mul_nonneg (div_nonneg (hwt k) (by positivity)) hC_inv
      · rw [Finset.sum_congr rfl fun k _ ↦ show (n.choose k : ℝ) * v ^ k * (1 - v) ^ (n - k) /
            ((k : ℝ) + 1) * C_inv = C_inv * ((n.choose k : ℝ) * v ^ k * (1 - v) ^ (n - k) /
            ((k : ℝ) + 1)) by ring, ← Finset.mul_sum, Nat.range_succ_eq_Iic]
        exact (mul_le_mul_of_nonneg_left (binomial_inv_add_one_expectation_le hn hv0 hv1)
          hC_inv).trans_eq (mul_one_div ..)
    have hct_nn : 0 ≤ C_tail / ((n : ℝ) * v) :=
      (mul_nonneg hp0.le (sub_nonneg.mpr hp1)).trans htail
    have h2 : c ^ 2 * pk * (1 - pk) ≤ C_tail / ((n : ℝ) * v) :=
      calc c ^ 2 * pk * (1 - pk) = c ^ 2 * (pk * (1 - pk)) := by ring
        _ ≤ c ^ 2 * (C_tail / ((n : ℝ) * v)) := mul_le_mul_of_nonneg_left htail (sq_nonneg c)
        _ ≤ 1 * (C_tail / ((n : ℝ) * v)) := mul_le_mul_of_nonneg_right hc0 hct_nn
        _ = C_tail / ((n : ℝ) * v) := one_mul _
    have hinv_sq : (1 / pk) ^ 2 ≤ (1 / C_lb) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg zero_le_one hp0.le)
        ((div_le_div_iff₀ hp0 hC_lb).mpr (by linarith)) 2
    calc _ ≤ (w / pk) ^ 2 * ((C_inv + C_tail) / ((n : ℝ) * v)) :=
          mul_le_mul_of_nonneg_left (by linarith [add_div C_inv C_tail ((n : ℝ) * v)])
            (sq_nonneg _)
      _ = w ^ 2 * (1 / pk) ^ 2 * ((C_inv + C_tail) / ((n : ℝ) * v)) := by ring
      _ ≤ w ^ 2 * (1 / C_lb) ^ 2 * ((C_inv + C_tail) / ((n : ℝ) * v)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_sq (sq_nonneg _))
            (by rw [add_div]; exact add_nonneg (div_nonneg hC_inv hnv_pos.le) hct_nn)
      _ = ((C_inv + C_tail) / C_lb ^ 2) * (w ^ 2 / ((n : ℝ) * v)) := by ring

private lemma inv_p₁_p₂_small_nv {n : ℕ} (hn : 2 ≤ n) {v : ℝ} (hv0 : 0 < v)
    (hnv : (n : ℝ) * v ≤ 1) :
    (0 < 1 - (1 - v) ^ n → 1 / (1 - (1 - v) ^ n) ≤ Real.exp 1 / ((n : ℝ) * v)) ∧
    (0 < 1 - (1 - v) ^ n - (n : ℝ) * v * (1 - v) ^ (n - 1) →
      1 / (1 - (1 - v) ^ n - (n : ℝ) * v * (1 - v) ^ (n - 1)) ≤
        4 * Real.exp 1 / ((n : ℝ) ^ 2 * v ^ 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := mod_cast (by omega : 0 < n)
  refine ⟨fun hp₁ ↦ (div_le_div_iff₀ hp₁ (mul_pos hn_pos hv0)).mpr ?_,
    fun hp₂ ↦ (div_le_div_iff₀ hp₂ (mul_pos (sq_pos_of_pos hn_pos) (sq_pos_of_pos hv0))).mpr ?_⟩
  · linarith [(div_le_iff₀ (Real.exp_pos 1)).mp (binomial_ge_one_lower_bound hn hv0.le hnv)]
  · linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < 4 * Real.exp 1)).mp
      (binomial_ge_two_lower_bound hn hv0.le hnv)]

private lemma iid_var_sum_bounds {Z G : Type*} [Fintype Z] [Fintype G]
    (P : PMF Z) (group : Z → G) (hg : ∀ g, 0 < groupMarginal P group g)
    {L : Z → ℝ} (hL : ∀ z, L z = 0 ∨ L z = 1) {w : G → ℝ} (hw : IsProbDist w)
    {n : ℕ} (hn : 2 ≤ n) :
    let v : G → ℝ := groupMarginal P group
    let p₁ : G → ℝ := fun g ↦ 1 - (1 - v g) ^ n
    let p₂ : G → ℝ := fun g ↦ 1 - (1 - v g) ^ n - (n : ℝ) * v g * (1 - v g) ^ (n - 1)
    (∑ ω : Fin n → Z, (iidProductPMF P n ω).toReal *
        (iidFirstOrderSumEst group w p₁ L n ω - avgQualityOfService P group L w) ^ 2 ≤
      (5 / 4 : ℝ) * ∑ g : G, w g ^ 2 / p₁ g) ∧
    (∑ ω : Fin n → Z, (iidProductPMF P n ω).toReal *
        (iidFirstOrderSumEst group w p₁ L n ω - avgQualityOfService P group L w) ^ 2 ≤
      (3 * Real.exp 1 ^ 2 / 2) * ∑ g : G, w g ^ 2 / ((n : ℝ) * v g)) ∧
    (∑ ω : Fin n → Z, (iidProductPMF P n ω).toReal *
        (iidSecondOrderSumEst group w p₂ L n ω - ∑ g : G, w g * condGroupQoS P group L g ^ 2) ^ 2 ≤
      (5 / 4 : ℝ) * ∑ g : G, w g ^ 2 / p₂ g) ∧
    (∑ ω : Fin n → Z, (iidProductPMF P n ω).toReal *
        (iidSecondOrderSumEst group w p₂ L n ω - ∑ g : G, w g * condGroupQoS P group L g ^ 2) ^ 2 ≤
      5 * Real.exp 1 * ∑ g : G, w g ^ 2 / ((n : ℝ) ^ 2 * v g ^ 2) +
        96 * Real.exp 1 ^ 2 * ∑ g : G, w g ^ 2 / ((n : ℝ) * v g)) := by
  classical
  intro v p₁ p₂; have hv : IsProbDist v := isProbDist_groupMarginal P group
  have hn_pos : (0 : ℝ) < (n : ℝ) := mod_cast (by omega : 0 < n)
  have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hp₁_pos (g : G) : 0 < p₁ g := p₁_pos_of_pos (by omega) (hg g) (hv.le_one g)
  have hp₁_le (g : G) : p₁ g ≤ 1 := by
    dsimp [p₁]; linarith [pow_nonneg (sub_nonneg.mpr (hv.le_one g)) n]
  have hp₂_pos (g : G) : 0 < p₂ g := p₂_pos_of_pos hn (hg g) (hv.le_one g)
  have hp₂_le (g : G) : p₂ g ≤ 1 := by
    dsimp [p₂]; linarith [pow_nonneg (sub_nonneg.mpr (hv.le_one g)) n,
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (hv.nonneg g))
        (pow_nonneg (sub_nonneg.mpr (hv.le_one g)) (n - 1))]
  let B₁ : ℕ → ℝ := fun m ↦ min (1 / 4 : ℝ) (1 / (2 * ((m : ℝ) + 1)))
  let B₂ : ℕ → ℝ := fun m ↦ min (1 / 4 : ℝ) (2 / ((m : ℝ) + 1))
  have hcore1 := iid_var_sum_le_of_fiber P group hg n
    (fun g ω ↦ iidFirstOrderGroupEst group L n ω g) (firstOrderGroupEst L)
    (fun γ ω hm g ↦ by
      have ⟨hM, hsum⟩ := (iid_fiber_helpers P group hg L n γ).2 ω hm g
      dsimp only; rw [iidFirstOrderGroupEst_eq, firstOrderGroupEst_def, hM, hsum])
    1 (condGroupQoS P group L) (fun g ↦ (condGroupQoS_mem_Icc (L_mem_Icc hL) g).1)
    (fun m hm z ↦ by rw [firstOrderGroupEst_def, ite_eq_left (by omega)])
    (fun g m hm ↦ by
      rw [expectation_firstOrderGroupEst_fixed _ L hm, ← condGroupQoS_eq_sum_condGroupPMF (hg g)])
    B₁ (fun g m hm ↦ by
      rw [condGroupQoS_eq_sum_condGroupPMF (hg g)]
      have hvf := variance_firstOrderGroupEst_fixed (condGroupPMF P group g (hg g))
        (L_mem_Icc hL) hm
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := mod_cast hm
      exact le_min (hvf.trans (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith))
        (hvf.trans (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith)))
    w p₁ hw.nonneg hp₁_pos fun _ ↦ sum_binomial_ge_one
  simp_rw [← iidFirstOrderSumEst_def, ← avgQualityOfService_def] at hcore1
  have hcore2 := iid_var_sum_le_of_fiber P group hg n
    (fun g ω ↦ iidSecondOrderGroupEst group L n ω g) (secondOrderGroupEst L)
    (fun γ ω hm g ↦ by
      have ⟨hM, hsum⟩ := (iid_fiber_helpers P group hg L n γ).2 ω hm g
      dsimp only; rw [iidSecondOrderGroupEst_eq, secondOrderGroupEst_def, hM, hsum])
    2 (fun g ↦ condGroupQoS P group L g ^ 2) (fun _ ↦ sq_nonneg _)
    (fun m hm z ↦ secondOrderGroupEst_eq_zero_of_le_one L (by omega) z)
    (fun g m hm ↦ by
      rw [expectation_secondOrderGroupEst_fixed _ hL hm,
        ← condGroupQoS_eq_sum_condGroupPMF (hg g)])
    B₂ (fun g m hm ↦ by
      rw [condGroupQoS_eq_sum_condGroupPMF (hg g)]
      refine le_min (variance_secondOrderGroupEst_fixed_le_quarter _ hL hm)
        ((variance_secondOrderGroupEst_fixed_le_inv _ hL hm).trans ?_)
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := mod_cast hm
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith)
    w p₂ hw.nonneg hp₂_pos fun _ ↦ sum_binomial_ge_two (by omega)
  simp_rw [← iidSecondOrderSumEst_def] at hcore2
  have hc1 (g : G) : condGroupQoS P group L g ^ 2 ≤ 1 := by
    have hI := condGroupQoS_mem_Icc (P := P) (group := group) (L_mem_Icc hL) g
    nlinarith [hI.1, hI.2]
  have hc2 (g : G) : (condGroupQoS P group L g ^ 2) ^ 2 ≤ 1 := by
    nlinarith [hc1 g, sq_nonneg (condGroupQoS P group L g)]
  have h1q (g : G) := (iid_group_term_le (k₀ := 1) (by omega) (hg g) (hv.le_one g)
    (hp₁_pos g) (hp₁_le g) (hc1 g) sum_binomial_ge_one B₁ (w := w g)).1
    (fun _ _ ↦ min_le_left _ _)
  have h2q (g : G) := (iid_group_term_le (k₀ := 2) (by omega) (hg g) (hv.le_one g)
    (hp₂_pos g) (hp₂_le g) (hc2 g) (sum_binomial_ge_two (by omega)) B₂ (w := w g)).1
    (fun _ _ ↦ min_le_left _ _)
  refine ⟨hcore1.trans ((Finset.sum_le_sum fun g _ ↦ h1q g).trans_eq (Finset.mul_sum ..).symm),
    hcore1.trans ((Finset.sum_le_sum fun g _ ↦ ?_).trans_eq (Finset.mul_sum ..).symm),
    hcore2.trans ((Finset.sum_le_sum fun g _ ↦ h2q g).trans_eq (Finset.mul_sum ..).symm),
    hcore2.trans ((Finset.sum_le_sum (f := fun g ↦ (w g / p₂ g) ^ 2 *
      ((∑ k ∈ Finset.range (n + 1), if 2 ≤ k then
          (n.choose k : ℝ) * (v g) ^ k * (1 - v g) ^ (n - k) * B₂ k else 0) +
        (condGroupQoS P group L g ^ 2) ^ 2 * p₂ g * (1 - p₂ g)))
      (g := fun g ↦ 5 * Real.exp 1 * (w g ^ 2 / ((n : ℝ) ^ 2 * v g ^ 2)) +
        96 * Real.exp 1 ^ 2 * (w g ^ 2 / ((n : ℝ) * v g))) fun g _ ↦ ?_).trans_eq
      (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]))⟩
  · have hnv_pos := mul_pos hn_pos (hg g)
    by_cases hnv : (n : ℝ) * v g ≤ 1
    · exact (h1q g).trans ((show (5 / 4 : ℝ) * (w g ^ 2 / p₁ g) =
        (5 / 4 : ℝ) * w g ^ 2 * (1 / p₁ g) by ring).trans_le ((mul_le_mul_of_nonneg_left
          ((inv_p₁_p₂_small_nv hn (hg g) hnv).1 (hp₁_pos g)) (by positivity)).trans ((show _ =
          (5 / 4 : ℝ) * Real.exp 1 * (w g ^ 2 / ((n : ℝ) * v g)) by ring).trans_le
          (mul_le_mul_of_nonneg_right (by nlinarith) (div_nonneg (sq_nonneg _) hnv_pos.le)))))
    · rw [not_le] at hnv
      have hbase := binomial_ge_one_lower_bound hn (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
        (by field_simp [hn_pos.ne']; exact le_rfl)
      rw [show (n : ℝ) * (1 / (n : ℝ)) = 1 by field_simp [hn_pos.ne']] at hbase
      have hp₁_lb : 1 / Real.exp 1 ≤ p₁ g := by
        have hpow := pow_le_pow_left₀ (sub_nonneg.mpr (hv.le_one g))
          (sub_le_sub_left ((div_le_iff₀ hn_pos).mpr (by linarith : (1 : ℝ) ≤ v g * (n : ℝ))) 1) n
        dsimp [p₁]; linarith
      refine ((iid_group_term_le (k₀ := 1) (by omega) (hg g) (hv.le_one g) (hp₁_pos g) (hp₁_le g)
        (hc1 g) sum_binomial_ge_one B₁).2 (1 / 2) 1 (1 / Real.exp 1)
        (fun k _ ↦ (min_le_right _ _).trans_eq (by
          have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hk1]))
        (by norm_num) ?_ hp₁_lb (by positivity)).trans_eq
        (by field_simp [(Real.exp_pos 1).ne']; ring)
      rw [show 1 - p₁ g = (1 - v g) ^ n by dsimp [p₁]; ring]
      exact (mul_le_of_le_one_left (pow_nonneg (sub_nonneg.mpr (hv.le_one g)) n)
        (hp₁_le g)).trans (binomial_prob_zero_le_inv (n := n) (by omega) (hg g) (hv.le_one g))
  · have hnv_pos := mul_pos hn_pos (hg g)
    by_cases hnv : (n : ℝ) * v g ≤ 1
    · have h1 : (5 / 4 : ℝ) * (w g ^ 2 / p₂ g) ≤
          5 * Real.exp 1 * (w g ^ 2 / ((n : ℝ) ^ 2 * v g ^ 2)) :=
        (show _ = (5 / 4 : ℝ) * w g ^ 2 * (1 / p₂ g) by ring).trans_le ((mul_le_mul_of_nonneg_left
          ((inv_p₁_p₂_small_nv hn (hg g) hnv).2 (hp₂_pos g)) (by positivity)).trans_eq (by ring))
      linarith [h2q g, show 0 ≤ 96 * Real.exp 1 ^ 2 * (w g ^ 2 / ((n : ℝ) * v g)) by positivity]
    · rw [not_le] at hnv
      have hbase := binomial_ge_two_lower_bound hn (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
        (by field_simp [hn_pos.ne']; exact le_rfl)
      rw [show (n : ℝ) ^ 2 * (1 / (n : ℝ)) ^ 2 = 1 by field_simp [hn_pos.ne']] at hbase
      have hp₂_lb : 1 / (4 * Real.exp 1) ≤ p₂ g := hbase.trans (binomial_prob_ge_two_mono hn
        (by positivity) ((div_le_iff₀ hn_pos).mpr (by linarith : 1 ≤ v g * (n : ℝ))) (hv.le_one g))
      have h2 := (iid_group_term_le (k₀ := 2) (w := w g) (by omega) (hg g) (hv.le_one g)
        (hp₂_pos g) (hp₂_le g) (hc2 g) (sum_binomial_ge_two (by omega)) B₂).2
        2 4 (1 / (4 * Real.exp 1)) (fun k _ ↦ min_le_right _ _) (by norm_num) ?_ hp₂_lb
        (by positivity)
      · rw [show ((2 + 4 : ℝ) / (1 / (4 * Real.exp 1)) ^ 2) = 96 * Real.exp 1 ^ 2 by
          rw [one_div, inv_pow, div_inv_eq_mul]; ring] at h2
        linarith [show 0 ≤ 5 * Real.exp 1 * (w g ^ 2 / ((n : ℝ) ^ 2 * v g ^ 2)) by positivity]
      · rw [show 1 - p₂ g = (1 - v g) ^ n + (n : ℝ) * v g * (1 - v g) ^ (n - 1) by dsimp [p₂]; ring]
        exact (mul_le_of_le_one_left (add_nonneg (pow_nonneg (sub_nonneg.mpr (hv.le_one g)) n)
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (hv.nonneg g))
            (pow_nonneg (sub_nonneg.mpr (hv.le_one g)) (n - 1)))) (hp₂_le g)).trans
          (binomial_prob_le_one_le_four_div hn hnv.le (hv.le_one g))

private lemma iid_testErrorProb_chebyshev_bound {Z G : Type*} [Fintype Z] [Fintype G]
    {α ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hε : 0 < ε)
    {w v : G → ℝ} (hw : IsProbDist w) (hw_le : ∀ g : G, w g ≤ 1 - α)
    {L : Z → ℝ} (hL : ∀ z, L z = 0 ∨ L z = 1) {group : Z → G}
    {P₀ P₁ : PMF Z} (hv₀ : groupMarginal P₀ group = v)
    (hv_pos : ∀ g : G, 0 < v g) (hP₀ : P₀ ∈ nullRegion (fun P ↦ cvarFairness α w P group L))
    (hP₁ : P₁ ∈ altRegion (fun P ↦ cvarFairness α w P group L) ε)
    {n : ℕ} (hn : 2 ≤ n) (V₁ V₂ : ℝ)
    (hV₁ : ∀ P ∈ ({P₀, P₁} : Set (PMF Z)),
      let p₂ : G → ℝ := fun g ↦ 1 - (1 - v g) ^ n - (n : ℝ) * v g * (1 - v g) ^ (n - 1)
      ∑ ω : Fin n → Z, (iidProductPMF P n ω).toReal *
          (iidSecondOrderSumEst group w p₂ L n ω -
            ∑ g : G, w g * condGroupQoS P group L g ^ 2) ^ 2 ≤ V₁)
    (hV₂ : ∀ P ∈ ({P₀, P₁} : Set (PMF Z)),
      let p₁ : G → ℝ := fun g ↦ 1 - (1 - v g) ^ n
      ∑ ω : Fin n → Z, (iidProductPMF P n ω).toReal *
          (iidFirstOrderSumEst group w p₁ L n ω - avgQualityOfService P group L w) ^ 2 ≤ V₂) :
    let p₁ : G → ℝ := fun g ↦ 1 - (1 - v g) ^ n
    let p₂ : G → ℝ := fun g ↦ 1 - (1 - v g) ^ n - (n : ℝ) * v g * (1 - v g) ^ (n - 1)
    testErrorProb P₀ P₁ n (iidCVaRDecisionRule group α ε w p₁ p₂ L n) ≤
      (26 * V₁ + (145 / 2 : ℝ) * V₂) / ((1 - α) ^ 2 * ε ^ 4) := by
  classical
  intro p₁ p₂; have hv : IsProbDist v := hv₀ ▸ isProbDist_groupMarginal P₀ group
  have hp₁_pos (g : G) : 0 < p₁ g := p₁_pos_of_pos (by omega) (hv_pos g) (hv.le_one g)
  have hF₂_nn (ω : Fin n → Z) : 0 ≤ iidFirstOrderSumEst group w p₁ L n ω := by
    rw [iidFirstOrderSumEst_def]
    refine Finset.sum_nonneg fun g _ ↦ mul_nonneg (div_nonneg (hw.nonneg g) (hp₁_pos g).le) ?_
    rw [iidFirstOrderGroupEst_eq]; split_ifs
    · exact le_rfl
    · exact div_nonneg (Finset.sum_nonneg fun i _ ↦ by
        split_ifs <;> [exact (L_mem_Icc hL (ω i)).1; exact le_rfl]) (Nat.cast_nonneg _)
  have hch (P : PMF Z) (hP : P ∈ ({P₀, P₁} : Set (PMF Z))) :=
    chebyshev_cvar_null_alt Finset.univ (fun ω ↦ (iidProductPMF P n ω).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (iidSecondOrderSumEst group w p₂ L n)
      (iidFirstOrderSumEst group w p₁ L n) (fun ω _ ↦ hF₂_nn ω) hα1 hε hw hL (hV₁ P hP) (hV₂ P hP)
  have h0 := (hch P₀ (Set.mem_insert _ _)).1 hw_le (mem_nullRegion_iff.mp hP₀)
  have h1 := (hch P₁ (Set.mem_insert_of_mem _ rfl)).2 hα0 (mem_altRegion_iff.mp hP₁)
  simp_rw [← show ∀ ω, (iidCVaRDecisionRule group α ε w p₁ p₂ L n ω = true) ↔
      (1 - α) * ε ^ 2 / 2 ≤ iidSecondOrderSumEst group w p₂ L n ω -
        iidFirstOrderSumEst group w p₁ L n ω ^ 2 from fun ω ↦ by
      rw [iidCVaRDecisionRule_apply, decide_eq_true_eq, iidCVaRTestEstimator_def]] at h0
  simp_rw [← show ∀ ω, (iidCVaRDecisionRule group α ε w p₁ p₂ L n ω = false) ↔
      iidSecondOrderSumEst group w p₂ L n ω - iidFirstOrderSumEst group w p₁ L n ω ^ 2 <
        (1 - α) * ε ^ 2 / 2 from fun ω ↦ by
      rw [iidCVaRDecisionRule_apply, decide_eq_false_iff_not, not_le,
        iidCVaRTestEstimator_def]] at h1
  rw [testErrorProb_def]
  exact (div_le_div_of_nonneg_right (add_le_add h0 h1) (by positivity)).trans_eq (by ring)

/-- Explicit universal constant `2650 * e^2` for Theorem 1 (`thm:weighted_upper_new`), valid for
all `n ≥ 2`. -/
noncomputable def weightedUpperConst : ℝ := 2650 * Real.exp 1 ^ 2

lemma weightedUpperConst_def : weightedUpperConst = 2650 * Real.exp 1 ^ 2 := by rfl

/-- Positivity of `weightedUpperConst`. -/
lemma weightedUpperConst_pos : 0 < weightedUpperConst := by rw [weightedUpperConst_def]; positivity

private lemma sum_div_sq_eq {G : Type*} [Fintype G] (w v : G → ℝ) (n : ℝ) :
    ∑ g : G, w g ^ 2 / (n ^ 2 * v g ^ 2) = (∑ g : G, w g ^ 2 / v g ^ 2) / n ^ 2 := by
  rw [Finset.sum_div]; exact Finset.sum_congr rfl fun g _ ↦ by rw [div_div, mul_comm (v g ^ 2)]

private lemma sum_div_one_eq {G : Type*} [Fintype G] (w v : G → ℝ) (n : ℝ) :
    ∑ g : G, w g ^ 2 / (n * v g) = (∑ g : G, w g ^ 2 / v g) / n := by
  rw [Finset.sum_div]; exact Finset.sum_congr rfl fun g _ ↦ by rw [div_div, mul_comm (v g)]

/-- **Theorem 1 (`thm:weighted_upper_new`, all `n ≥ 2`)**: under true i.i.d. sampling from `P₀`
(`cvarFairness = 0`) or `P₁` (`cvarFairness ≥ ε`) sharing group marginal `v` (`∀ g, 0 < v g`),
for `n ≥ 2`, `0 ≤ α < 1`, `0 < ε`, and `∀ g, w g ≤ 1 - α`, Algorithm 1 satisfies
`testErrorProb ≤ weightedUpperConst * ((1 / ((1-α)^2 ε^4 n^2)) ∑ w_g^2 / v_g^2 +
  (1 / ((1-α)^2 ε^4 n)) ∑ w_g^2 / v_g)`. -/
theorem thm_weighted_upper {Z G : Type*} [Fintype Z] [Fintype G]
    {α ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hε : 0 < ε)
    {w v : G → ℝ} (hw : IsProbDist w) (hw_le : ∀ g : G, w g ≤ 1 - α)
    {L : Z → ℝ} (hL : ∀ z, L z = 0 ∨ L z = 1) {group : Z → G}
    {P₀ P₁ : PMF Z} (hv₀ : groupMarginal P₀ group = v) (hv₁ : groupMarginal P₁ group = v)
    (hv_pos : ∀ g : G, 0 < v g)
    (hP₀ : P₀ ∈ nullRegion (fun P ↦ cvarFairness α w P group L))
    (hP₁ : P₁ ∈ altRegion (fun P ↦ cvarFairness α w P group L) ε)
    {n : ℕ} (hn : 2 ≤ n) :
    let p₁ : G → ℝ := fun g ↦ 1 - (1 - v g) ^ n
    let p₂ : G → ℝ := fun g ↦ 1 - (1 - v g) ^ n - (n : ℝ) * v g * (1 - v g) ^ (n - 1)
    testErrorProb P₀ P₁ n (iidCVaRDecisionRule group α ε w p₁ p₂ L n) ≤
      weightedUpperConst *
        ((1 / ((1 - α) ^ 2 * ε ^ 4 * (n : ℝ) ^ 2)) * ∑ g : G, w g ^ 2 / v g ^ 2 +
          (1 / ((1 - α) ^ 2 * ε ^ 4 * (n : ℝ))) * ∑ g : G, w g ^ 2 / v g) := by
  intro p₁ p₂
  have hcheb := iid_testErrorProb_chebyshev_bound hα0 hα1 hε hw hw_le hL hv₀ hv_pos hP₀ hP₁ hn
    (5 * Real.exp 1 * ∑ g : G, w g ^ 2 / ((n : ℝ) ^ 2 * v g ^ 2) +
      96 * Real.exp 1 ^ 2 * ∑ g : G, w g ^ 2 / ((n : ℝ) * v g))
    ((3 * Real.exp 1 ^ 2 / 2) * ∑ g : G, w g ^ 2 / ((n : ℝ) * v g))
    (fun P hP ↦ by
      rcases hP with rfl | rfl <;> [have hvP := hv₀; have hvP := hv₁] <;>
        simpa [hvP] using (iid_var_sum_bounds P group (fun g ↦ hvP ▸ hv_pos g) hL hw hn).2.2.2)
    (fun P hP ↦ by
      rcases hP with rfl | rfl <;> [have hvP := hv₀; have hvP := hv₁] <;>
        simpa [hvP] using (iid_var_sum_bounds P group (fun g ↦ hvP ▸ hv_pos g) hL hw hn).2.1)
  dsimp only at hcheb; have hn_pos : (0 : ℝ) < (n : ℝ) := mod_cast (by omega : 0 < n)
  rw [sum_div_sq_eq, sum_div_one_eq] at hcheb
  have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  rw [show weightedUpperConst * ((1 / ((1 - α) ^ 2 * ε ^ 4 * (n : ℝ) ^ 2)) *
        ∑ g : G, w g ^ 2 / v g ^ 2 + (1 / ((1 - α) ^ 2 * ε ^ 4 * (n : ℝ))) *
        ∑ g : G, w g ^ 2 / v g) = (weightedUpperConst * ((∑ g : G, w g ^ 2 / v g ^ 2) /
        (n : ℝ) ^ 2) + weightedUpperConst * ((∑ g : G, w g ^ 2 / v g) / (n : ℝ))) /
        ((1 - α) ^ 2 * ε ^ 4) by field_simp [(sub_pos.mpr hα1).ne', hε.ne', hn_pos.ne']]
  refine hcheb.trans (div_le_div_of_nonneg_right ?_ (by positivity)); rw [weightedUpperConst_def]
  have hS1d : 0 ≤ (∑ g : G, w g ^ 2 / v g ^ 2) / (n : ℝ) ^ 2 :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hS2d : 0 ≤ (∑ g : G, w g ^ 2 / v g) / (n : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun g _ ↦ div_nonneg (sq_nonneg _) (hv_pos g).le) hn_pos.le
  linarith [mul_le_mul_of_nonneg_right (by nlinarith : 130 * Real.exp 1 ≤ 2650 * Real.exp 1 ^ 2)
    hS1d, mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (Real.exp 1)] :
    26 * (96 * Real.exp 1 ^ 2) + 145 / 2 * (3 * Real.exp 1 ^ 2 / 2) ≤ 2650 * Real.exp 1 ^ 2) hS2d]

/-- **Theorem 1 (`thm:weighted_upper_new`, small-count regime `∀ g, n * v_g ≤ 1`)**: sharper
explicit constants `(256 * e, 128 * e)` matching Appendix C (`theoretical.tex:969`). -/
theorem thm_weighted_upper_small_nv {Z G : Type*} [Fintype Z] [Fintype G]
    {α ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hε : 0 < ε)
    {w v : G → ℝ} (hw : IsProbDist w) (hw_le : ∀ g : G, w g ≤ 1 - α)
    {L : Z → ℝ} (hL : ∀ z, L z = 0 ∨ L z = 1) {group : Z → G}
    {P₀ P₁ : PMF Z} (hv₀ : groupMarginal P₀ group = v) (hv₁ : groupMarginal P₁ group = v)
    (hv_pos : ∀ g : G, 0 < v g)
    (hP₀ : P₀ ∈ nullRegion (fun P ↦ cvarFairness α w P group L))
    (hP₁ : P₁ ∈ altRegion (fun P ↦ cvarFairness α w P group L) ε)
    {n : ℕ} (hn : 2 ≤ n) (hnv : ∀ g : G, (n : ℝ) * v g ≤ 1) :
    let p₁ : G → ℝ := fun g ↦ 1 - (1 - v g) ^ n
    let p₂ : G → ℝ := fun g ↦ 1 - (1 - v g) ^ n - (n : ℝ) * v g * (1 - v g) ^ (n - 1)
    testErrorProb P₀ P₁ n (iidCVaRDecisionRule group α ε w p₁ p₂ L n) ≤
      (256 * Real.exp 1 / ((1 - α) ^ 2 * ε ^ 4 * (n : ℝ) ^ 2)) * ∑ g : G, w g ^ 2 / v g ^ 2 +
        (128 * Real.exp 1 / ((1 - α) ^ 2 * ε ^ 4 * (n : ℝ))) * ∑ g : G, w g ^ 2 / v g := by
  intro p₁ p₂; have hv : IsProbDist v := hv₀ ▸ isProbDist_groupMarginal P₀ group
  have hn_pos : (0 : ℝ) < (n : ℝ) := mod_cast (by omega : 0 < n)
  have hp₁_pos (g : G) : 0 < p₁ g := p₁_pos_of_pos (by omega) (hv_pos g) (hv.le_one g)
  have hp₂_pos (g : G) : 0 < p₂ g := p₂_pos_of_pos hn (hv_pos g) (hv.le_one g)
  have hcheb := iid_testErrorProb_chebyshev_bound hα0 hα1 hε hw hw_le hL hv₀ hv_pos hP₀ hP₁ hn
    ((5 / 4 : ℝ) * ∑ g : G, w g ^ 2 / p₂ g) ((5 / 4 : ℝ) * ∑ g : G, w g ^ 2 / p₁ g)
    (fun P hP ↦ by
      rcases hP with rfl | rfl <;> [have hvP := hv₀; have hvP := hv₁] <;>
        simpa [hvP] using (iid_var_sum_bounds P group (fun g ↦ hvP ▸ hv_pos g) hL hw hn).2.2.1)
    (fun P hP ↦ by
      rcases hP with rfl | rfl <;> [have hvP := hv₀; have hvP := hv₁] <;>
        simpa [hvP] using (iid_var_sum_bounds P group (fun g ↦ hvP ▸ hv_pos g) hL hw hn).1)
  dsimp only at hcheb
  have hsum_p₁ : ∑ g : G, w g ^ 2 / p₁ g ≤ Real.exp 1 * ∑ g : G, w g ^ 2 / ((n : ℝ) * v g) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun g _ ↦
      (show w g ^ 2 / p₁ g = w g ^ 2 * (1 / p₁ g) by ring).trans_le
        ((mul_le_mul_of_nonneg_left ((inv_p₁_p₂_small_nv hn (hv_pos g) (hnv g)).1 (hp₁_pos g))
          (sq_nonneg _)).trans_eq (by ring))
  have hsum_p₂ : ∑ g : G, w g ^ 2 / p₂ g ≤
      4 * Real.exp 1 * ∑ g : G, w g ^ 2 / ((n : ℝ) ^ 2 * v g ^ 2) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun g _ ↦
      (show w g ^ 2 / p₂ g = w g ^ 2 * (1 / p₂ g) by ring).trans_le
        ((mul_le_mul_of_nonneg_left ((inv_p₁_p₂_small_nv hn (hv_pos g) (hnv g)).2 (hp₂_pos g))
          (sq_nonneg _)).trans_eq (by ring))
  rw [show (256 * Real.exp 1 / ((1 - α) ^ 2 * ε ^ 4 * (n : ℝ) ^ 2)) * ∑ g : G, w g ^ 2 / v g ^ 2 +
        (128 * Real.exp 1 / ((1 - α) ^ 2 * ε ^ 4 * (n : ℝ))) * ∑ g : G, w g ^ 2 / v g =
      (256 * Real.exp 1 * ∑ g : G, w g ^ 2 / ((n : ℝ) ^ 2 * v g ^ 2) +
        128 * Real.exp 1 * ∑ g : G, w g ^ 2 / ((n : ℝ) * v g)) / ((1 - α) ^ 2 * ε ^ 4) by
    rw [sum_div_sq_eq, sum_div_one_eq]; field_simp [(sub_pos.mpr hα1).ne', hε.ne', hn_pos.ne']]
  have hnn1 : 0 ≤ ∑ g : G, w g ^ 2 / p₂ g :=
    Finset.sum_nonneg fun g _ ↦ div_nonneg (sq_nonneg _) (hp₂_pos g).le
  have hnn2 : 0 ≤ ∑ g : G, w g ^ 2 / p₁ g :=
    Finset.sum_nonneg fun g _ ↦ div_nonneg (sq_nonneg _) (hp₁_pos g).le
  exact hcheb.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))

end WeightedSamplingAndTheorem1

section RenyiEntropyAndCorollary1

/-- Paper's base-2 Rényi entropy `H_ρ(w) = (1 - ρ)⁻¹ log₂(∑_g w_g^ρ)` (`eq:renyi`). -/
noncomputable def renyiEntropyBaseTwo {G : Type*} [Fintype G] (ρ : ℝ) (w : G → ℝ) : ℝ :=
  (1 - ρ)⁻¹ * Real.logb 2 (∑ g : G, w g ^ ρ)

lemma renyiEntropyBaseTwo_def {G : Type*} [Fintype G] (ρ : ℝ) (w : G → ℝ) :
    renyiEntropyBaseTwo ρ w = (1 - ρ)⁻¹ * Real.logb 2 (∑ g : G, w g ^ ρ) := by rfl

/-- Bridge connecting `renyiEntropyBaseTwo` to `InformationTheory.pmfRenyiEntropy`. -/
lemma renyiEntropyBaseTwo_eq_pmfRenyiEntropy {G : Type*} [Fintype G] {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ ≠ 1) {w : G → ℝ} (hw : IsProbDist w) :
    renyiEntropyBaseTwo ρ w =
      (InformationTheory.pmfRenyiEntropy (ENNReal.ofReal ρ) hw.toPMF).toReal / Real.log 2 := by
  have h0 : ENNReal.ofReal ρ ≠ 0 := by simp [hρ0]
  have h1 : ENNReal.ofReal ρ ≠ 1 := fun h ↦ hρ1 <| by
    simpa [ENNReal.toReal_ofReal hρ0.le] using congrArg ENNReal.toReal h
  rw [renyiEntropyBaseTwo_def,
    InformationTheory.pmfRenyiEntropy_fintype h0 h1 ENNReal.ofReal_ne_top hw.toPMF,
    ENNReal.toReal_ofReal]
  · simp only [ENNReal.toReal_ofReal hρ0.le, hw.toReal_toPMF_apply, Real.logb]; ring
  · simp only [ENNReal.toReal_ofReal hρ0.le, hw.toReal_toPMF_apply]
    obtain ⟨g₀, hg₀⟩ := hw.exists_pos
    have hpos : 0 < ∑ g : G, w g ^ ρ := Finset.sum_pos' (fun g _ ↦ Real.rpow_nonneg
      (hw.nonneg g) ρ) ⟨g₀, Finset.mem_univ g₀, Real.rpow_pos_of_pos hg₀ ρ⟩
    rcases lt_or_gt_of_ne hρ1 with hlt | hgt
    · refine mul_nonneg (inv_nonneg.mpr (by linarith)) (Real.log_nonneg ?_)
      rw [← hw.sum_eq_one]; refine Finset.sum_le_sum fun g _ ↦ ?_
      simpa using Real.rpow_le_rpow_of_exponent_ge' (hw.mem_Icc g).1 (hw.mem_Icc g).2 hρ0.le hlt.le
    · refine mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (by linarith))
        (Real.log_nonpos hpos.le ?_)
      rw [← hw.sum_eq_one]; refine Finset.sum_le_sum fun g _ ↦ ?_
      simpa using Real.rpow_le_rpow_of_exponent_ge' (hw.mem_Icc g).1 (hw.mem_Icc g).2
        zero_le_one hgt.le

/-- Power-sum identities for `2^(H_{2/3}(w))`, `2^(H_{2/3}(w)/2)`, and `2^(H_{2/3}(w)/3)`. -/
lemma two_rpow_renyi_two_thirds {G : Type*} [Fintype G] {w : G → ℝ} (hw : IsProbDist w) :
    (2 : ℝ) ^ ((1 / 3 : ℝ) * renyiEntropyBaseTwo (2 / 3) w) = ∑ g : G, w g ^ (2 / 3 : ℝ) ∧
    (2 : ℝ) ^ ((1 / 2 : ℝ) * renyiEntropyBaseTwo (2 / 3) w) =
      (∑ g : G, w g ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) ∧
    (2 : ℝ) ^ renyiEntropyBaseTwo (2 / 3) w = (∑ g : G, w g ^ (2 / 3 : ℝ)) ^ (3 : ℝ) := by
  obtain ⟨g₀, hg₀⟩ := hw.exists_pos
  have hpos : 0 < ∑ g : G, w g ^ (2 / 3 : ℝ) := Finset.sum_pos' (fun g _ ↦ Real.rpow_nonneg
    (hw.nonneg g) _) ⟨g₀, Finset.mem_univ g₀, Real.rpow_pos_of_pos hg₀ _⟩
  have hlb := Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hpos
  rw [renyiEntropyBaseTwo_def, show (1 - (2 / 3 : ℝ))⁻¹ = 3 by norm_num]
  refine ⟨?_, ?_, ?_⟩
  · rw [show (1 / 3 : ℝ) * (3 * Real.logb 2 (∑ g : G, w g ^ (2 / 3 : ℝ))) =
      Real.logb 2 (∑ g : G, w g ^ (2 / 3 : ℝ)) by ring, hlb]
  · rw [show (1 / 2 : ℝ) * (3 * Real.logb 2 (∑ g : G, w g ^ (2 / 3 : ℝ))) =
      Real.logb 2 (∑ g : G, w g ^ (2 / 3 : ℝ)) * (3 / 2 : ℝ) by ring,
      Real.rpow_mul (by norm_num), hlb]
  · rw [mul_comm 3, Real.rpow_mul (by norm_num), hlb]

/-- Cardinality bound `2^(H_{2/3}(w) / 2) ≤ √|𝒢|` (`main.tex:1183`). -/
theorem two_rpow_half_renyi_two_thirds_le_sqrt_card {G : Type*} [Fintype G] {w : G → ℝ}
    (hw : IsProbDist w) :
    (2 : ℝ) ^ ((1 / 2 : ℝ) * renyiEntropyBaseTwo (2 / 3) w) ≤ Real.sqrt (Fintype.card G) := by
  rw [(two_rpow_renyi_two_thirds hw).2.1]
  have hj := Real.rpow_sum_le_const_mul_sum_rpow Finset.univ
    (fun g : G ↦ w g ^ (2 / 3 : ℝ)) (p := (3 / 2 : ℝ)) (by norm_num)
  simp only [Finset.card_univ, abs_of_nonneg (Real.rpow_nonneg (hw.nonneg _) _),
    ← Real.rpow_mul (hw.nonneg _), show (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 by norm_num,
    Real.rpow_one, hw.sum_eq_one, mul_one, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] at hj
  rwa [Real.sqrt_eq_rpow]

/-- Power-tilted group sampling distribution `v_g = w_g^η / ∑_{g'} w_{g'}^η`
(`def:weightedsampling`). -/
noncomputable def powerTiltedGroupDist {G : Type*} [Fintype G] (η : ℝ) (w : G → ℝ) (g : G) :
    ℝ :=
  w g ^ η / ∑ g' : G, w g' ^ η

@[simp] lemma powerTiltedGroupDist_apply {G : Type*} [Fintype G] (η : ℝ) (w : G → ℝ) (g : G) :
    powerTiltedGroupDist η w g = w g ^ η / ∑ g' : G, w g' ^ η := by rfl

/-- `powerTiltedGroupDist η w` is a probability distribution whenever `0 < η` and `w` is. -/
lemma isProbDist_powerTiltedGroupDist {G : Type*} [Fintype G] {η : ℝ} (hη : 0 < η)
    {w : G → ℝ} (hw : IsProbDist w) : IsProbDist (powerTiltedGroupDist η w) := by
  obtain ⟨g₀, hg₀⟩ := hw.exists_pos
  have hpos : 0 < ∑ g : G, w g ^ η := Finset.sum_pos' (fun g _ ↦ Real.rpow_nonneg
    (hw.nonneg g) η) ⟨g₀, Finset.mem_univ g₀,
      Real.zero_rpow hη.ne' ▸ Real.rpow_lt_rpow le_rfl hg₀ hη⟩
  refine isProbDist_iff.mpr ⟨fun g ↦ div_nonneg (Real.rpow_nonneg (hw.nonneg g) η) hpos.le, ?_⟩
  simp_rw [powerTiltedGroupDist_apply, ← Finset.sum_div, div_self hpos.ne']

/-- Optimal `w_g^(2/3)`-tilted group marginal distribution (`cor:samplecomplexityalg`). -/
noncomputable def tiltedGroupDist {G : Type*} [Fintype G] (w : G → ℝ) (g : G) : ℝ :=
  w g ^ (2 / 3 : ℝ) / ∑ g' : G, w g' ^ (2 / 3 : ℝ)

lemma tiltedGroupDist_apply {G : Type*} [Fintype G] (w : G → ℝ) (g : G) :
    tiltedGroupDist w g = w g ^ (2 / 3 : ℝ) / ∑ g' : G, w g' ^ (2 / 3 : ℝ) := by rfl

/-- `tiltedGroupDist` is the `η = 2 / 3` instance of `powerTiltedGroupDist`. -/
lemma tiltedGroupDist_eq_powerTiltedGroupDist {G : Type*} [Fintype G] (w : G → ℝ) :
    tiltedGroupDist w = powerTiltedGroupDist (2 / 3) w := by
  funext g; rw [tiltedGroupDist_apply, powerTiltedGroupDist_apply]

/-- `tiltedGroupDist w` is a probability distribution whenever `w` is. -/
lemma isProbDist_tiltedGroupDist {G : Type*} [Fintype G] {w : G → ℝ} (hw : IsProbDist w) :
    IsProbDist (tiltedGroupDist w) := by
  obtain ⟨g₀, hg₀⟩ := hw.exists_pos
  have hpos : 0 < ∑ g : G, w g ^ (2 / 3 : ℝ) := Finset.sum_pos' (fun g _ ↦ Real.rpow_nonneg
    (hw.nonneg g) _) ⟨g₀, Finset.mem_univ g₀, Real.rpow_pos_of_pos hg₀ _⟩
  refine isProbDist_iff.mpr ⟨fun g ↦ div_nonneg (Real.rpow_nonneg (hw.nonneg g) _) hpos.le, ?_⟩
  simp_rw [tiltedGroupDist_apply, ← Finset.sum_div, div_self hpos.ne']

private lemma ceiling_sample_complexity_aux {C a b c : ℝ} (hC : 1 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 < c) {n : ℕ} (hn : max 2 ⌈200 * C * (a.sqrt / c + b / c ^ 2)⌉₊ ≤ n) :
    C * (a / (c ^ 2 * (n : ℝ) ^ 2) + b / (c ^ 2 * (n : ℝ))) ≤ 1 / 100 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := mod_cast (by omega : 0 < n)
  have hbound : 200 * C * (a.sqrt / c + b / c ^ 2) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (mod_cast (le_max_right _ _).trans hn)
  have h1 : C * a.sqrt / c ≤ (n : ℝ) / 200 := by
    have : 200 * C * (a.sqrt / c) ≤ (n : ℝ) := by nlinarith [div_nonneg hb (sq_pos_of_pos hc).le]
    linarith [show C * a.sqrt / c = 200 * C * (a.sqrt / c) / 200 by ring]
  have h2 : C * b / c ^ 2 ≤ (n : ℝ) / 200 := by
    have : 200 * C * (b / c ^ 2) ≤ (n : ℝ) := by nlinarith [div_nonneg (Real.sqrt_nonneg a) hc.le]
    linarith [show C * b / c ^ 2 = 200 * C * (b / c ^ 2) / 200 by ring]
  have hp1 : C * (a / (c ^ 2 * (n : ℝ) ^ 2)) ≤ 1 / 200 := by
    have hs := pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hc).mp h1) 2
    rw [mul_pow, Real.sq_sqrt ha, mul_pow, div_pow] at hs
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [mul_le_mul_of_nonneg_right hC ha]
  have hp2 : C * (b / (c ^ 2 * (n : ℝ))) ≤ 1 / 200 := by
    have hs := (div_le_iff₀ (sq_pos_of_pos hc)).mp h2
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  linarith [mul_add C (a / (c ^ 2 * (n : ℝ) ^ 2)) (b / (c ^ 2 * (n : ℝ)))]

/-- **Corollary 1 (`cor:samplecomplexityalg`, general & `w^(2/3)`-tilted weighted sampling)**:
under the hypotheses of Theorem 1, `testErrorProb ≤ 1 / 100` (success probability `≥ 0.99`)
holds for explicit `n = O((∑ w_g^2/v_g^2)^(1/2) / ((1-α)ε^2) + (∑ w_g^2/v_g) / ((1-α)^2 ε^4))`,
and at `v = tiltedGroupDist w` for explicit
`n = O(2^((1/2) H_{2/3}(w)) / ((1-α)ε^2) + 2^((1/3) H_{2/3}(w)) / ((1-α)^2 ε^4))`. -/
theorem cor_sample_complexity_weighted {Z G : Type*} [Fintype Z] [Fintype G]
    {α ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hε : 0 < ε)
    {w v : G → ℝ} (hw : IsProbDist w) (hw_le : ∀ g : G, w g ≤ 1 - α)
    {L : Z → ℝ} (hL : ∀ z, L z = 0 ∨ L z = 1) {group : Z → G}
    {P₀ P₁ : PMF Z} (hv₀ : groupMarginal P₀ group = v) (hv₁ : groupMarginal P₁ group = v)
    (hv_pos : ∀ g : G, 0 < v g)
    (hP₀ : P₀ ∈ nullRegion (fun P ↦ cvarFairness α w P group L))
    (hP₁ : P₁ ∈ altRegion (fun P ↦ cvarFairness α w P group L) ε) :
    (∀ {n : ℕ}, max 2 ⌈200 * weightedUpperConst *
        ((∑ g : G, w g ^ 2 / v g ^ 2).sqrt / (ε ^ 2 * (1 - α)) +
          (∑ g : G, w g ^ 2 / v g) / (ε ^ 4 * (1 - α) ^ 2))⌉₊ ≤ n →
      let p₁ : G → ℝ := fun g ↦ 1 - (1 - v g) ^ n
      let p₂ : G → ℝ := fun g ↦ 1 - (1 - v g) ^ n - (n : ℝ) * v g * (1 - v g) ^ (n - 1)
      testErrorProb P₀ P₁ n (iidCVaRDecisionRule group α ε w p₁ p₂ L n) ≤ 1 / 100) ∧
    (v = tiltedGroupDist w → ∀ {n : ℕ},
      max 2 ⌈200 * weightedUpperConst *
        ((2 : ℝ) ^ ((1 / 2 : ℝ) * renyiEntropyBaseTwo (2 / 3) w) / (ε ^ 2 * (1 - α)) +
          (2 : ℝ) ^ ((1 / 3 : ℝ) * renyiEntropyBaseTwo (2 / 3) w) / (ε ^ 4 * (1 - α) ^ 2))⌉₊ ≤ n →
      let p₁ : G → ℝ := fun g ↦ 1 - (1 - v g) ^ n
      let p₂ : G → ℝ := fun g ↦ 1 - (1 - v g) ^ n - (n : ℝ) * v g * (1 - v g) ^ (n - 1)
      testErrorProb P₀ P₁ n (iidCVaRDecisionRule group α ε w p₁ p₂ L n) ≤ 1 / 100) := by
  have hgen {n : ℕ} (hn : max 2 ⌈200 * weightedUpperConst *
      ((∑ g : G, w g ^ 2 / v g ^ 2).sqrt / (ε ^ 2 * (1 - α)) +
        (∑ g : G, w g ^ 2 / v g) / (ε ^ 4 * (1 - α) ^ 2))⌉₊ ≤ n) :
      let p₁ : G → ℝ := fun g ↦ 1 - (1 - v g) ^ n
      let p₂ : G → ℝ := fun g ↦ 1 - (1 - v g) ^ n - (n : ℝ) * v g * (1 - v g) ^ (n - 1)
      testErrorProb P₀ P₁ n (iidCVaRDecisionRule group α ε w p₁ p₂ L n) ≤ 1 / 100 := by
    have hthm := thm_weighted_upper hα0 hα1 hε hw hw_le hL hv₀ hv₁ hv_pos hP₀ hP₁
      ((le_max_left _ _).trans hn); dsimp only at hthm
    have hC1 : 1 ≤ weightedUpperConst := by
      rw [weightedUpperConst_def]; have := Real.one_le_exp zero_le_one
      nlinarith [sq_nonneg (Real.exp 1)]
    have hn' : max 2 ⌈200 * weightedUpperConst *
        ((∑ g : G, w g ^ 2 / v g ^ 2).sqrt / (ε ^ 2 * (1 - α)) +
          (∑ g : G, w g ^ 2 / v g) / (ε ^ 2 * (1 - α)) ^ 2)⌉₊ ≤ n := by
      rw [show (ε ^ 2 * (1 - α)) ^ 2 = ε ^ 4 * (1 - α) ^ 2 by ring]; exact hn
    have haux := ceiling_sample_complexity_aux hC1
      (Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))
      (Finset.sum_nonneg fun g _ ↦ div_nonneg (sq_nonneg _) (hv_pos g).le)
      (mul_pos (sq_pos_of_pos hε) (sub_pos.mpr hα1)) hn'
    refine hthm.trans ((le_of_eq ?_).trans haux); ring
  refine ⟨fun {n} hn ↦ hgen hn, fun hv_eq {n} hn ↦ ?_⟩
  have hw_pos : ∀ g : G, 0 < w g := fun g ↦ by
    by_contra hle; rw [not_lt] at hle
    have hwg0 : w g = 0 := le_antisymm hle (hw.nonneg g)
    have hvg := hv_eq ▸ hv_pos g
    rw [tiltedGroupDist_apply, hwg0, Real.zero_rpow (by norm_num), zero_div] at hvg
    exact lt_irrefl 0 hvg
  refine hgen ((max_le_max_left 2 (Nat.ceil_mono ?_)).trans hn)
  subst hv_eq; set S := ∑ g : G, w g ^ (2 / 3 : ℝ)
  have hS_pos : 0 < S := Finset.sum_pos' (fun g _ ↦ Real.rpow_nonneg (hw.nonneg g) _)
    ⟨hw.nonempty.some, Finset.mem_univ _, Real.rpow_pos_of_pos (hw_pos _) _⟩
  have hsum2 : ∑ g : G, w g ^ 2 / tiltedGroupDist w g ^ 2 = S ^ 3 := by
    simp_rw [tiltedGroupDist_apply, div_pow, div_div_eq_mul_div]
    rw [Finset.sum_congr rfl fun g _ ↦ show w g ^ 2 * S ^ 2 / (w g ^ (2 / 3 : ℝ)) ^ 2 =
        w g ^ (2 / 3 : ℝ) * S ^ 2 by
      rw [← Real.rpow_natCast (w g) 2, ← Real.rpow_natCast (w g ^ (2 / 3 : ℝ)) 2,
        ← Real.rpow_mul (hw.nonneg g), mul_div_right_comm, ← Real.rpow_sub (hw_pos g)]; norm_num,
      ← Finset.sum_mul]; ring
  have hsum1 : ∑ g : G, w g ^ 2 / tiltedGroupDist w g ≤ S := by
    simp_rw [tiltedGroupDist_apply, div_div_eq_mul_div]
    have h43 : ∑ g : G, w g ^ (4 / 3 : ℝ) ≤ 1 := by
      rw [← hw.sum_eq_one]; refine Finset.sum_le_sum fun g _ ↦ ?_
      simpa using Real.rpow_le_rpow_of_exponent_ge' (hw.nonneg g) (hw.le_one g) zero_le_one
        (by norm_num : (1 : ℝ) ≤ 4 / 3)
    rw [Finset.sum_congr rfl fun g _ ↦ show w g ^ 2 * S / w g ^ (2 / 3 : ℝ) =
        w g ^ (4 / 3 : ℝ) * S by
      rw [← Real.rpow_natCast (w g) 2, mul_div_right_comm, ← Real.rpow_sub (hw_pos g)]; norm_num,
      ← Finset.sum_mul]
    exact mul_le_of_le_one_left hS_pos.le h43
  have hrt : (S ^ 3).sqrt = S ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast S 3, ← Real.rpow_mul hS_pos.le]; norm_num
  have hr := two_rpow_renyi_two_thirds hw; rw [hsum2, hrt]
  change _ ≤ 200 * weightedUpperConst *
    ((2 : ℝ) ^ ((1 / 2 : ℝ) * renyiEntropyBaseTwo (2 / 3) w) / (ε ^ 2 * (1 - α)) +
      (2 : ℝ) ^ ((1 / 3 : ℝ) * renyiEntropyBaseTwo (2 / 3) w) / (ε ^ 4 * (1 - α) ^ 2))
  rw [hr.2.1, hr.1]; dsimp [S]; have := weightedUpperConst_pos
  exact mul_le_mul_of_nonneg_left
    (add_le_add_right (div_le_div_of_nonneg_right hsum1 (by positivity)) _) (by positivity)

end RenyiEntropyAndCorollary1

end Papers.arxiv_2312_03867
