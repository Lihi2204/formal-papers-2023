/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On Orlicz classes defined
   in terms of associated weight functions", arXiv:2301.11594, https://arxiv.org/abs/2301.11594,
   DOI: https://doi.org/10.1007/s00605-024-01991-x. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11594.AssociatedNFunction
public import Papers.arxiv_2301_11594.WeightExamples

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Comparison Between Associated $N$-Functions

Formalization of Section 4 (`\label{assoNcomparison}`, lines 555–820) of Gerhard Schindl,
*On Orlicz classes defined in terms of associated weight functions* (`arXiv:2301.11594`,
`Orlicz.tex`).

## Main declarations

* `Theorem \ref{comparisoncharactthm}`: `comparisoncharact_tfae`,
  `comparisoncharact_equal_params`, `comparisoncharact_self`,
  `comparisoncharact_essStronger_tfae`.
* `Theorem \ref{comparisonprop0}`: `comparisonprop0_tfae`.
* `Remark \ref{relationconnectionrem}`: `orliczPreceqC_of_weightDom`,
  `orliczPreceqC_of_weightPreceq`, `orliczEquivC_of_expEquiv`,
  `orliczEquivC_of_quotCong`,
  `exists_strictMono_weightQuot_orliczEquivC`,
  `assocNFunction_weightPow_equiv`, `assocWeight_gevreySeq_asymp`.
* `Theorem \ref{comparisonprop}`, `Corollary \ref{comparisonpropcor}`,
  `Remark \ref{diffrelrem}`: `orliczPreceqC_imp_weight_mul`,
  `orliczPreceqC_iff_weight_mul_of_hasModerateGrowth`,
  `comparisonprop_cor_tfae`,
  `orliczEssStronger_imp_forall_weight_mul`, `diffrel_chain`.
* `Section \ref{sufficiencysection}`: `orliczEquivC_of_tendsto_quotCount_div`,
  `tendsto_quotCount_div_of_interlace`, `orliczEquivC_of_interlace`,
  `tendsto_quotCount_div_tfae_at`, `tendsto_quotCount_div_tfae`.

## Source correspondence

* `Theorem \ref{comparisoncharactthm}` (`\eqref{comparisonlemmaequ}`,
  `\eqref{comparisonlemmaequ1}`): `comparisoncharact_tfae`, `comparisoncharact_equal_params`,
  `comparisoncharact_self`, `comparisoncharact_essStronger_tfae`.
* `Theorem \ref{comparisonprop0}` (`\eqref{comparisonprop0equ}`): `comparisonprop0_tfae`.
* `Remark \ref{relationconnectionrem}` (`\eqref{powersubvarphiequiv}`):
  `orliczPreceqC_of_weightDom`..`assocWeight_gevreySeq_asymp`.
* `Theorem \ref{comparisonprop}` (`\eqref{comparisonpropequ}`),
  `Corollary \ref{comparisonpropcor}`, `Remark \ref{diffrelrem}` (`\eqref{diffrelremequ}`):
  `orliczPreceqC_imp_weight_mul`..`diffrel_chain`.
* `Section \ref{sufficiencysection}` (`\label{comparisonlemma1}`, `\eqref{comparisonlemma1equ}`,
  `\eqref{comparisonlemma2equ}`, `\eqref{comparisonlemma3equ}`, `\eqref{comparisonlemma3equ0}`):
  `orliczEquivC_of_tendsto_quotCount_div`..`tendsto_quotCount_div_tfae`.

## Formalization Notes

* Lines 581–582 invoke `\eqref{rightderrelationstrong}` whose
  quantifier range (`k > 1` vs `k > 0`) is repaired in `orliczEssStronger_iff_rightDeriv`;
  `comparisoncharact_essStronger_tfae` uses `∀ k > 0` uniformly across all equivalent conditions.
* Line 816 (`Lemma \ref{comparisonlemma3}`, `\eqref{comparisonlemma3equ0}`) prints
  `\lceil (j + 1) / c_2 \rceil` as a slip for `\lceil (j + 1) / c_1 \rceil`;
  `tendsto_quotCount_div_tfae` proves the statement with `c₁`.
-/

open Filter Finset MeasureTheory Set Topology

namespace Papers.arxiv_2301_11594

@[expose] public section

section HelperLemmas

private lemma assocWeight_nonneg_of_nonneg {M : ℕ → ℝ} (hM : IsLCWeight M) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ Ultradifferentiable.assocWeight M t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [assocWeight_zero hM.zero_eq]
  · exact hM.1.assocWeight_nonneg hM.2 ht_pos

private lemma quotCount_mono {M : ℕ → ℝ} (hM : IsLCWeight M) {u v : ℝ} (huv : u ≤ v) :
    Ultradifferentiable.quotCount M u ≤ Ultradifferentiable.quotCount M v := by
  rcases Nat.eq_zero_or_pos (Ultradifferentiable.quotCount M u) with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  · exact (hM.1.le_quotCount_iff hM.2 v hpos).mpr
      (((hM.1.le_quotCount_iff hM.2 u hpos).mp le_rfl).trans huv)

private lemma quotCount_tendsto_atTop {M : ℕ → ℝ} (hM : IsLCWeight M) :
    Tendsto (Ultradifferentiable.quotCount M) atTop atTop :=
  tendsto_atTop_atTop.mpr fun K ↦ ⟨Ultradifferentiable.weightQuot M (max K 1), fun t ht ↦
    le_trans (le_max_left K 1) ((hM.1.le_quotCount_iff hM.2 t (le_max_right K 1)).mpr ht)⟩

private lemma quotCount_mem_Ico {M : ℕ → ℝ} (hM : IsLCWeight M) {j₀ : ℕ} (hj₀ : 0 < j₀)
    {t : ℝ} (ht : Ultradifferentiable.weightQuot M j₀ ≤ t) :
    j₀ ≤ Ultradifferentiable.quotCount M t ∧ 1 ≤ Ultradifferentiable.quotCount M t ∧
      Ultradifferentiable.weightQuot M (Ultradifferentiable.quotCount M t) ≤ t ∧
      t < Ultradifferentiable.weightQuot M (Ultradifferentiable.quotCount M t + 1) := by
  let N := Ultradifferentiable.quotCount M t
  have hN_ge : j₀ ≤ N := (hM.1.le_quotCount_iff hM.2 t hj₀).mpr ht
  have hN1 : 1 ≤ N := Nat.lt_of_lt_of_le hj₀ hN_ge
  refine ⟨hN_ge, hN1, (hM.1.le_quotCount_iff hM.2 t hN1).mp le_rfl, ?_⟩
  by_contra hnot; push Not at hnot
  have := (hM.1.le_quotCount_iff hM.2 t (Nat.succ_pos N)).mpr hnot; omega

private lemma quotCount_mul_rpow_imp_weightQuot_ceil {M L : ℕ → ℝ} (hM : IsLCWeight M)
    (hL : IsLCWeight L) (A k t₀ : ℝ) (hA : 0 < A)
    (hle : ∀ t ≥ t₀,
      (Ultradifferentiable.quotCount M t : ℝ) ≤
        A * (Ultradifferentiable.quotCount L (t ^ k) : ℝ)) :
    ∃ j₀ : ℕ, 0 < j₀ ∧ ∀ j ≥ j₀,
      Ultradifferentiable.weightQuot L (Nat.ceil ((j : ℝ) / A)) ≤
        (Ultradifferentiable.weightQuot M j) ^ k := by
  obtain ⟨j₀', hj₀'⟩ := tendsto_atTop_atTop.mp hM.tendsto_weightQuot t₀
  refine ⟨max j₀' 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _), fun j hj ↦ ?_⟩
  have hj1 : 1 ≤ j := (le_max_right _ _).trans hj
  let t := Ultradifferentiable.weightQuot M j
  have ht_ge :=
    (hj₀' (max j₀' 1) (le_max_left _ _)).trans (hM.weightQuot_mono (le_max_right _ _) hj)
  have hjN := (Nat.cast_le.mpr ((hM.1.le_quotCount_iff hM.2 t hj1).mpr le_rfl)).trans (hle t ht_ge)
  exact (hL.1.le_quotCount_iff hL.2 (t ^ k) (Nat.ceil_pos.mpr
    (div_pos (Nat.cast_pos.mpr hj1) hA))).mp (Nat.ceil_le.mpr ((div_le_iff₀' hA).mpr hjN))

private lemma weightQuot_ceil_imp_quotCount_mul_rpow {M L : ℕ → ℝ} (hM : IsLCWeight M)
    (hL : IsLCWeight L) (B k : ℝ) (hB : 0 < B) (hk : 0 < k) (j₀ : ℕ) (hj₀ : 0 < j₀)
    (hle : ∀ j ≥ j₀,
      Ultradifferentiable.weightQuot L (Nat.ceil ((j : ℝ) / B)) ≤
        (Ultradifferentiable.weightQuot M j) ^ k) :
    ∃ t₀ > 0, ∀ t ≥ t₀,
      (Ultradifferentiable.quotCount M t : ℝ) ≤
        B * (Ultradifferentiable.quotCount L (t ^ k) : ℝ) := by
  refine ⟨Ultradifferentiable.weightQuot M j₀, hM.weightQuot_pos j₀, fun t ht ↦ ?_⟩
  obtain ⟨hj_ge, hj1, hqj_le, _⟩ := quotCount_mem_Ico hM hj₀ ht
  let j := Ultradifferentiable.quotCount M t
  have hm_le := (hL.1.le_quotCount_iff hL.2 (t ^ k) (Nat.ceil_pos.mpr
    (div_pos (Nat.cast_pos.mpr hj1) hB))).mpr ((hle j hj_ge).trans
      (Real.rpow_le_rpow (hM.weightQuot_pos j).le hqj_le hk.le))
  exact (div_le_iff₀' hB).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hm_le))

private lemma rightDeriv_mul_iff_quotCount_rpow_at {M L : ℕ → ℝ} (hM : IsLCWeight M)
    (hL : IsLCWeight L) {k : ℝ} (hk : 0 < k) :
    (∃ t₁ > 0, ∀ t ≥ t₁,
      nRightDeriv (assocNFunction M) t ≤ k * nRightDeriv (assocNFunction L) (k * t)) ↔
    (∃ t₀ > 0, ∀ t ≥ t₀,
      (Ultradifferentiable.quotCount M t : ℝ) ≤
        k * (Ultradifferentiable.quotCount L (t ^ k) : ℝ)) := by
  obtain ⟨tM, _, hMt⟩ := assocNFunction_rightDeriv_eq_quotCount hM
  obtain ⟨tL, _, hLt⟩ := assocNFunction_rightDeriv_eq_quotCount hL
  refine ⟨fun ⟨t₁, _, hle⟩ ↦ ?_, fun ⟨t₀, ht₀, hle⟩ ↦ ?_⟩
  · let s₀ := max t₁ (max tM (tL / k))
    refine ⟨Real.exp s₀, Real.exp_pos s₀, fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos s₀) ht
    have hs_ge : s₀ ≤ Real.log t := (Real.le_log_iff_exp_le ht_pos).mpr ht
    have h1 := hle (Real.log t) ((le_max_left _ _).trans hs_ge)
    rwa [hMt _ ((le_max_left _ _).trans ((le_max_right _ _).trans hs_ge)),
      hLt (k * Real.log t) ((div_le_iff₀' hk).mp ((le_max_right _ _).trans
        ((le_max_right _ _).trans hs_ge))),
      Real.exp_log ht_pos, mul_comm k (Real.log t), Real.exp_mul, Real.exp_log ht_pos] at h1
  · refine ⟨max 1 (max tM (max (tL / k) (Real.log t₀))),
      lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun t ht ↦ ?_⟩
    rw [hMt t ((le_max_left _ _).trans ((le_max_right _ _).trans ht)),
      hLt (k * t) ((div_le_iff₀' hk).mp ((le_max_left _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ht)))),
      mul_comm k t, Real.exp_mul]
    exact hle (Real.exp t) ((Real.log_le_iff_le_exp ht₀).mp
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ht))))

end HelperLemmas

section ComparisonCharact

/-- Characterization of `OrliczPreceqC (assocNFunction M) (assocNFunction L)` via the counting
functions, the quotient sequences, and the right-hand derivatives
(`Theorem \ref{comparisoncharactthm}`). -/
theorem comparisoncharact_tfae {M L : ℕ → ℝ} (hM : IsLCWeight M) (hL : IsLCWeight L) :
    [(∃ A ≥ (1 : ℝ), ∃ k > (0 : ℝ), ∃ t₀ > (0 : ℝ), ∀ t ≥ t₀,
        (Ultradifferentiable.quotCount M t : ℝ) ≤
          A * (Ultradifferentiable.quotCount L (t ^ k) : ℝ)),
      (∃ B ≥ (1 : ℝ), ∃ k > (0 : ℝ), ∃ j₀ : ℕ, 0 < j₀ ∧ ∀ j ≥ j₀,
        Ultradifferentiable.weightQuot L (Nat.ceil ((j : ℝ) / B)) ≤
          (Ultradifferentiable.weightQuot M j) ^ k),
      OrliczPreceqC (assocNFunction M) (assocNFunction L),
      (∃ k > (1 : ℝ), ∃ t₁ > (0 : ℝ), ∀ t ≥ t₁,
        nRightDeriv (assocNFunction M) t ≤ k * nRightDeriv (assocNFunction L) (k * t))].TFAE := by
  tfae_have 1 → 2 := fun ⟨A, hA1, k, hk, t₀, _, hle⟩ ↦
    let ⟨j₀, hj₀, hB⟩ :=
      quotCount_mul_rpow_imp_weightQuot_ceil hM hL A k t₀ (lt_of_lt_of_le zero_lt_one hA1) hle
    ⟨A, hA1, k, hk, j₀, hj₀, hB⟩
  tfae_have 2 → 1 := fun ⟨B, hB1, k, hk, j₀, hj₀, hle⟩ ↦
    let ⟨t₀, ht₀, hA⟩ := weightQuot_ceil_imp_quotCount_mul_rpow hM hL B k
      (lt_of_lt_of_le zero_lt_one hB1) hk j₀ hj₀ hle
    ⟨B, hB1, k, hk, t₀, ht₀, hA⟩
  tfae_have 3 → 4 :=
    (orliczPreceqC_iff_rightDeriv (assocNFunction_isNFunction hM)
      (assocNFunction_isNFunction hL)).mp
  tfae_have 4 → 3 :=
    (orliczPreceqC_iff_rightDeriv (assocNFunction_isNFunction hM)
      (assocNFunction_isNFunction hL)).mpr
  tfae_have 4 → 1 := fun ⟨k, hk1, t₁, ht₁, hle⟩ ↦
    let ⟨t₀, ht₀, hqc⟩ :=
      (rightDeriv_mul_iff_quotCount_rpow_at hM hL (zero_lt_one.trans hk1)).mp ⟨t₁, ht₁, hle⟩
    ⟨k, hk1.le, k, zero_lt_one.trans hk1, t₀, ht₀, hqc⟩
  tfae_have 1 → 4 := fun ⟨A, hA1, k, hk, t₀, _, hle⟩ ↦ by
    let k' := max (max A k) 2
    have hk'1 : 1 < k' := lt_of_lt_of_le one_lt_two (le_max_right _ _)
    refine ⟨k', hk'1, (rightDeriv_mul_iff_quotCount_rpow_at hM hL (zero_lt_one.trans hk'1)).mpr
      ⟨max t₀ 1, lt_max_of_lt_right zero_lt_one, fun t ht ↦ ?_⟩⟩
    have hpow : t ^ k ≤ t ^ k' := Real.rpow_le_rpow_of_exponent_le
      ((le_max_right _ _).trans ht) ((le_max_right A k).trans (le_max_left _ _))
    exact (hle t ((le_max_left _ _).trans ht)).trans (mul_le_mul
      ((le_max_left A k).trans (le_max_left _ _)) (Nat.cast_le.mpr (quotCount_mono hL hpow))
      (Nat.cast_nonneg _) (zero_le_one.trans hk'1.le))
  tfae_finish

/-- Simultaneous equal-parameter refinement of `comparisoncharact_tfae`: `A = B = k` can be taken
simultaneously in both the counting-function and weight-quotient inequalities. -/
theorem comparisoncharact_equal_params {M L : ℕ → ℝ} (hM : IsLCWeight M) (hL : IsLCWeight L) :
    OrliczPreceqC (assocNFunction M) (assocNFunction L) ↔
      ∃ k ≥ (1 : ℝ),
        (∃ t₀ > 0, ∀ t ≥ t₀,
          (Ultradifferentiable.quotCount M t : ℝ) ≤
            k * (Ultradifferentiable.quotCount L (t ^ k) : ℝ)) ∧
        (∃ j₀ : ℕ, 0 < j₀ ∧ ∀ j ≥ j₀,
          Ultradifferentiable.weightQuot L (Nat.ceil ((j : ℝ) / k)) ≤
            (Ultradifferentiable.weightQuot M j) ^ k) := by
  have h34 := (comparisoncharact_tfae hM hL).out 3 4
  have h13 := (comparisoncharact_tfae hM hL).out 1 3
  refine ⟨fun hpre ↦ ?_, fun ⟨k, hk1, ⟨t₀, ht₀, hqc⟩, _⟩ ↦
    h13.mp ⟨k, hk1, k, zero_lt_one.trans_le hk1, t₀, ht₀, hqc⟩⟩
  obtain ⟨k, hk1, t₁, ht₁, hle⟩ := h34.mp hpre
  obtain ⟨t₀, ht₀, hqc⟩ :=
    (rightDeriv_mul_iff_quotCount_rpow_at hM hL (zero_lt_one.trans hk1)).mp ⟨t₁, ht₁, hle⟩
  obtain ⟨j₀, hj₀, hqt⟩ :=
    quotCount_mul_rpow_imp_weightQuot_ceil hM hL k k t₀ (zero_lt_one.trans hk1) hqc
  exact ⟨k, hk1.le, ⟨t₀, ht₀, hqc⟩, ⟨j₀, hj₀, hqt⟩⟩

/-- Reflexive specialization of `comparisoncharact_tfae` (`M = L` with `A = B = k = 1`). -/
theorem comparisoncharact_self (M : ℕ → ℝ) :
    (∀ t : ℝ, (Ultradifferentiable.quotCount M t : ℝ) ≤
        1 * (Ultradifferentiable.quotCount M (t ^ (1 : ℝ)) : ℝ)) ∧
      (∀ j : ℕ, 1 ≤ j → Ultradifferentiable.weightQuot M (Nat.ceil ((j : ℝ) / 1)) ≤
        (Ultradifferentiable.weightQuot M j) ^ (1 : ℝ)) :=
  ⟨fun t ↦ by simp, fun j _ ↦ by simp⟩

/-- Four-way characterization of the essentially stronger relation
`OrliczEssStronger (assocNFunction M) (assocNFunction L)` proved via
`orliczEssStronger_iff_rightDeriv`. -/
theorem comparisoncharact_essStronger_tfae {M L : ℕ → ℝ} (hM : IsLCWeight M) (hL : IsLCWeight L) :
    [OrliczEssStronger (assocNFunction M) (assocNFunction L),
      (∀ k > (0 : ℝ), ∃ t₁ > 0, ∀ t ≥ t₁,
        nRightDeriv (assocNFunction M) t ≤ k * nRightDeriv (assocNFunction L) (k * t)),
      (∀ k > (0 : ℝ), ∃ t₀ > 0, ∀ t ≥ t₀,
        (Ultradifferentiable.quotCount M t : ℝ) ≤
          k * (Ultradifferentiable.quotCount L (t ^ k) : ℝ)),
      (∀ k > (0 : ℝ), ∃ j₀ : ℕ, 0 < j₀ ∧ ∀ j ≥ j₀,
        Ultradifferentiable.weightQuot L (Nat.ceil ((j : ℝ) / k)) ≤
          (Ultradifferentiable.weightQuot M j) ^ k)].TFAE := by
  tfae_have 1 → 2 :=
    (orliczEssStronger_iff_rightDeriv (assocNFunction_isNFunction hM)
      (assocNFunction_isNFunction hL)).mp
  tfae_have 2 → 1 :=
    (orliczEssStronger_iff_rightDeriv (assocNFunction_isNFunction hM)
      (assocNFunction_isNFunction hL)).mpr
  tfae_have 2 → 3 := fun h k hk ↦ (rightDeriv_mul_iff_quotCount_rpow_at hM hL hk).mp (h k hk)
  tfae_have 3 → 2 := fun h k hk ↦ (rightDeriv_mul_iff_quotCount_rpow_at hM hL hk).mpr (h k hk)
  tfae_have 3 → 4 := fun h k hk ↦ by
    obtain ⟨t₀, _, hle⟩ := h k hk; exact quotCount_mul_rpow_imp_weightQuot_ceil hM hL k k t₀ hk hle
  tfae_have 4 → 3 := fun h k hk ↦ by
    obtain ⟨j₀, hj₀, hle⟩ := h k hk
    exact weightQuot_ceil_imp_quotCount_mul_rpow hM hL k k hk hk j₀ hj₀ hle
  tfae_finish

end ComparisonCharact

section ComparisonProp0

/-- Three-way characterization of `OrliczPreceq (assocNFunction M) (assocNFunction L)`
(`Theorem \ref{comparisonprop0}`). -/
theorem comparisonprop0_tfae {M L : ℕ → ℝ} (hM : IsLCWeight M) (hL : IsLCWeight L) :
    [OrliczPreceq (assocNFunction M) (assocNFunction L),
      OrliczPreceq (phiAssocWeight M) (phiAssocWeight L),
      ∃ A ≥ (1 : ℝ), ∃ c : ℕ, 0 < c ∧
        ∀ j : ℕ, M j ≤ A * (L (c * j)) ^ ((c : ℝ)⁻¹)].TFAE := by
  tfae_have 1 → 2 := (assocNFunction_orliczPreceq_iff hM hL).mp
  tfae_have 2 → 1 := (assocNFunction_orliczPreceq_iff hM hL).mpr
  tfae_have 2 → 3 := fun ⟨t₀, _, K, hK, hle⟩ ↦ by
    let c : ℕ := Nat.ceil K
    have hc : 0 < c := Nat.ceil_pos.mpr (zero_lt_one.trans_le hK)
    have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
    let D : ℝ := phiAssocWeight L t₀
    have hD : 0 ≤ D := phiAssocWeight_nonneg hL t₀
    have hω_le : ∀ s ≥ 0, Ultradifferentiable.assocWeight L s ≤
        (c : ℝ) * Ultradifferentiable.assocWeight M s + D := fun s hs ↦ by
      rcases le_or_gt s 1 with hs1 | hs1
      · rw [assocWeight_eq_zero_of_le_one hL.1 hs hs1]
        nlinarith [assocWeight_nonneg_of_nonneg hM hs]
      · have hs_pos : 0 < s := zero_lt_one.trans hs1
        have ht0 : 0 ≤ Real.log s := (Real.log_pos hs1).le
        rw [← Real.exp_log hs_pos, ← phiAssocWeight_of_nonneg L ht0,
          ← phiAssocWeight_of_nonneg M ht0]
        rcases le_or_gt (Real.log s) t₀ with htt₀ | htt₀
        · have h1 := phiAssocWeight_monotoneOn hL ht0 (ht0.trans htt₀) htt₀
          have h2 := mul_nonneg hcR.le (phiAssocWeight_nonneg hM (Real.log s))
          dsimp only [D]; linarith
        · have h1 := hle (Real.log s) htt₀.le
          have h2 := mul_le_mul_of_nonneg_right (Nat.le_ceil K)
            (phiAssocWeight_nonneg hM (Real.log s))
          linarith
    let A : ℝ := Real.exp (D / (c : ℝ))
    have hA1 : 1 ≤ A := Real.one_le_exp (div_nonneg hD hcR.le)
    refine ⟨A, hA1, c, hc, fun j ↦ ?_⟩
    rw [weight_eq_sSup_Ici_zero hM j]
    refine csSup_le ⟨1 ^ j / Real.exp (Ultradifferentiable.assocWeight M 1), 1, zero_le_one, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [assocWeight_zero hM.zero_eq, Real.exp_zero, div_one]
      have hpow0 : (0 : ℝ) ^ j ≤ 1 := by cases j <;> simp
      have hL1 := Real.one_le_rpow (hL.one_le (c * j)) (inv_nonneg.mpr hcR.le)
      nlinarith
    · have h_exp_M : Real.exp (-Ultradifferentiable.assocWeight M t) ≤
          A * (Real.exp (-Ultradifferentiable.assocWeight L t)) ^ ((c : ℝ)⁻¹) := by
        have hdiv := div_le_div_of_nonneg_right (hω_le t ht_pos.le) hcR.le
        rw [add_div, mul_div_cancel_left₀ _ hcR.ne'] at hdiv
        have h1 : -Ultradifferentiable.assocWeight M t ≤
            D / (c : ℝ) + (-Ultradifferentiable.assocWeight L t) * (c : ℝ)⁻¹ := by
          rw [← div_eq_mul_inv, neg_div]; linarith
        have h2 := Real.exp_le_exp.mpr h1; rwa [Real.exp_add, Real.exp_mul] at h2
      have ht_eq : t ^ j = (t ^ (c * j)) ^ ((c : ℝ)⁻¹) := by
        rw [← Real.rpow_natCast t j, ← Real.rpow_natCast t (c * j), ← Real.rpow_mul ht_pos.le,
          Nat.cast_mul, mul_comm (c : ℝ) (j : ℝ), mul_assoc, mul_inv_cancel₀ hcR.ne', mul_one]
      have hL_rpow := Real.rpow_le_rpow
        (mul_nonneg (pow_nonneg ht_pos.le _) (Real.exp_pos _).le)
        (hL.1.pow_mul_exp_neg_assocWeight_le hL.2 ht_pos (c * j)) (inv_nonneg.mpr hcR.le)
      calc t ^ j / Real.exp (Ultradifferentiable.assocWeight M t)
          = t ^ j * Real.exp (-Ultradifferentiable.assocWeight M t) := by
            rw [div_eq_mul_inv, Real.exp_neg]
        _ ≤ t ^ j * (A * (Real.exp (-Ultradifferentiable.assocWeight L t)) ^ ((c : ℝ)⁻¹)) :=
            mul_le_mul_of_nonneg_left h_exp_M (pow_nonneg ht_pos.le j)
        _ = A * (t ^ (c * j) * Real.exp (-Ultradifferentiable.assocWeight L t)) ^ ((c : ℝ)⁻¹) := by
            rw [ht_eq, Real.mul_rpow (pow_nonneg ht_pos.le _) (Real.exp_pos _).le]; ring
        _ ≤ A * (L (c * j)) ^ ((c : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hL_rpow (by linarith)
  tfae_have 3 → 2 := fun ⟨A, hA1, c, hc, hle⟩ ↦ by
    have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc; have hA_pos : 0 < A := by linarith
    have hω_bound : ∀ s ≥ 1, Ultradifferentiable.assocWeight L s ≤
        (c : ℝ) * Ultradifferentiable.assocWeight M s +
          ((c : ℝ) * Real.log s + (c : ℝ) * Real.log A) := fun s hs1 ↦ by
      have hs_pos : 0 < s := zero_lt_one.trans_le hs1
      rw [Ultradifferentiable.assocWeight_def]; refine ciSup_le fun k ↦ ?_
      let j := k / c
      have hs_pow : s ^ k ≤ s ^ c * (s ^ j) ^ c :=
        (pow_le_pow_right₀ hs1 ((Nat.lt_mul_div_succ k hc).le.trans
          (by rw [mul_add, mul_one]))).trans_eq (by rw [pow_add, pow_mul', mul_comm (s ^ c)])
      have hM_pow : (M j) ^ c ≤ A ^ c * L k := by
        have hr := Real.rpow_le_rpow (hM.pos j).le (hle j) hcR.le
        rw [Real.mul_rpow hA_pos.le (Real.rpow_nonneg (hL.pos _).le _),
          ← Real.rpow_mul (hL.pos _).le, inv_mul_cancel₀ hcR.ne', Real.rpow_one,
          Real.rpow_natCast, Real.rpow_natCast] at hr
        exact hr.trans (mul_le_mul_of_nonneg_left
          (hL.monotone (Nat.mul_div_le k c)) (pow_nonneg hA_pos.le c))
      have hquot_le : s ^ k / L k ≤ A ^ c * s ^ c * (s ^ j / M j) ^ c := by
        rw [div_pow, mul_div_assoc', div_le_div_iff₀ (hL.pos k) (pow_pos (hM.pos j) c)]
        calc s ^ k * (M j) ^ c ≤ (s ^ c * (s ^ j) ^ c) * (A ^ c * L k) :=
              mul_le_mul hs_pow hM_pow (pow_nonneg (hM.pos j).le c)
                (mul_nonneg (pow_nonneg hs_pos.le c) (pow_nonneg (pow_nonneg hs_pos.le j) c))
          _ = A ^ c * s ^ c * (s ^ j) ^ c * L k := by ring
      have hlog_le := Real.log_le_log (div_pos (pow_pos hs_pos k) (hL.pos k)) hquot_le
      rw [Real.log_mul (mul_pos (pow_pos hA_pos c) (pow_pos hs_pos c)).ne'
            (pow_pos (div_pos (pow_pos hs_pos j) (hM.pos j)) c).ne',
          Real.log_mul (pow_pos hA_pos c).ne' (pow_pos hs_pos c).ne',
          Real.log_pow, Real.log_pow, Real.log_pow] at hlog_le
      linarith [mul_le_mul_of_nonneg_left (hM.1.le_assocWeight hM.2 hs_pos j) hcR.le]
    have ho := ((hasOmega3_iff _).mp hM.isWeightFunW0_assocWeight.2.1).bound (inv_pos.mpr hcR)
    have hA_ev := (hM.1.tendsto_assocWeight_atTop hM.2).eventually_ge_atTop ((c : ℝ) * Real.log A)
    obtain ⟨S, hS⟩ := eventually_atTop.mp ((ho.and hA_ev).and (eventually_ge_atTop (2 : ℝ)))
    have hS2 : 2 ≤ S := (hS S le_rfl).2
    refine ⟨Real.log S, Real.log_pos (by linarith), (c : ℝ) + 2, by linarith, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := (Real.log_pos (by linarith)).le.trans ht
    let s := Real.exp t
    have hs_ge : S ≤ s := (Real.log_le_iff_le_exp (by linarith)).mp ht
    have hs2 : 2 ≤ s := hS2.trans hs_ge
    obtain ⟨⟨hlog_s, hA_s⟩, _⟩ := hS s hs_ge
    rw [Real.norm_of_nonneg (Real.log_pos (by linarith : 1 < s)).le,
      abs_of_pos (by linarith : 0 < s),
      Real.norm_of_nonneg (assocWeight_nonneg_of_nonneg hM (by linarith))] at hlog_s
    have hclog_s : (c : ℝ) * Real.log s ≤ Ultradifferentiable.assocWeight M s := by
      have h := mul_le_mul_of_nonneg_left hlog_s hcR.le
      rwa [← mul_assoc, mul_inv_cancel₀ hcR.ne', one_mul] at h
    rw [phiAssocWeight_of_nonneg L ht0, phiAssocWeight_of_nonneg M ht0]
    linarith [hω_bound s (by linarith : 1 ≤ s)]
  tfae_finish

end ComparisonProp0

section RelationConnection

/-- Pointwise sequence domination `L ≤ M` implies
`OrliczPreceqC (assocNFunction M) (assocNFunction L)` (`Remark \ref{relationconnectionrem} (i)`). -/
theorem orliczPreceqC_of_weightDom {M L : ℕ → ℝ} (hM : IsLCWeight M) (hL : IsLCWeight L)
    (hdom : WeightDom L M) : OrliczPreceqC (assocNFunction M) (assocNFunction L) := by
  refine (assocNFunction_orliczPreceqC_iff hM hL).mpr
    ⟨1, zero_lt_one, 1, zero_lt_one, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  rw [one_mul, phiAssocWeight_of_nonneg M ht0, phiAssocWeight_of_nonneg L ht0]
  rw [Ultradifferentiable.assocWeight_def]
  refine ciSup_le fun j ↦ ?_
  have hdiv : (Real.exp t) ^ j / M j ≤ (Real.exp t) ^ j / L j :=
    div_le_div_of_nonneg_left (pow_nonneg (Real.exp_pos t).le j) (hL.pos j) (hdom j)
  exact (Real.log_le_log (div_pos (pow_pos (Real.exp_pos t) j) (hM.pos j)) hdiv).trans
    (hL.1.le_assocWeight hL.2 (Real.exp_pos t) j)

/-- Exponential weight domination `WeightPreceq L M` yields `ω_M(t) ≤ ω_L(h * t)` for some
`h > 1` and `OrliczPreceqC (assocNFunction M) (assocNFunction L)`
(`Remark \ref{relationconnectionrem} (ii)`). -/
theorem orliczPreceqC_of_weightPreceq {M L : ℕ → ℝ} (hM : IsLCWeight M) (hL : IsLCWeight L)
    (hpre : WeightPreceq L M) :
    (∃ h > (1 : ℝ), ∀ t ≥ 0,
        Ultradifferentiable.assocWeight M t ≤ Ultradifferentiable.assocWeight L (h * t)) ∧
      OrliczPreceqC (assocNFunction M) (assocNFunction L) := by
  obtain ⟨C, hC1, hC⟩ := (weightPreceq_iff_exists_pow hL.pos hM.pos hL.zero_eq hM.zero_eq).mp hpre
  let h : ℝ := max C 2
  have hh1 : 1 < h := lt_of_lt_of_le one_lt_two (le_max_right C 2)
  have hh_pos : 0 < h := zero_lt_one.trans hh1
  have hω : ∀ t ≥ 0,
      Ultradifferentiable.assocWeight M t ≤ Ultradifferentiable.assocWeight L (h * t) := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [mul_zero, assocWeight_zero hM.zero_eq, assocWeight_zero hL.zero_eq]
    · rw [Ultradifferentiable.assocWeight_def]
      refine ciSup_le fun j ↦ ?_
      have hLj : L j ≤ h ^ j * M j := (hC j).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (zero_le_one.trans hC1) (le_max_left C 2) j) (hM.pos j).le)
      have hdiv : t ^ j / M j ≤ (h * t) ^ j / L j := by
        rw [mul_pow, div_le_div_iff₀ (hM.pos j) (hL.pos j)]
        calc t ^ j * L j ≤ t ^ j * (h ^ j * M j) :=
              mul_le_mul_of_nonneg_left hLj (pow_nonneg ht_pos.le j)
          _ = h ^ j * t ^ j * M j := by ring
      exact (Real.log_le_log (div_pos (pow_pos ht_pos j) (hM.pos j)) hdiv).trans
        (hL.1.le_assocWeight hL.2 (mul_pos hh_pos ht_pos) j)
  refine ⟨⟨h, hh1, hω⟩, (assocNFunction_orliczPreceqC_iff hM hL).mpr ?_⟩
  refine ⟨h, hh_pos, max 1 (Real.log h / (h - 1)), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_trans zero_le_one (le_max_left _ _)).trans ht
  have ht_add : t + Real.log h ≤ h * t := by
    have := (div_le_iff₀' (sub_pos.mpr hh1)).mp ((le_max_right _ _).trans ht); linarith
  have ht_add0 : 0 ≤ t + Real.log h := by linarith [Real.log_pos hh1]
  rw [phiAssocWeight_of_nonneg M ht0, phiAssocWeight_of_nonneg L (mul_nonneg hh_pos.le ht0)]
  calc Ultradifferentiable.assocWeight M (Real.exp t)
      ≤ Ultradifferentiable.assocWeight L (h * Real.exp t) := hω (Real.exp t) (Real.exp_pos t).le
    _ = phiAssocWeight L (t + Real.log h) := by
        rw [show h * Real.exp t = Real.exp (t + Real.log h) by
          rw [Real.exp_add, Real.exp_log hh_pos, mul_comm], ← phiAssocWeight_of_nonneg L ht_add0]
    _ ≤ phiAssocWeight L (h * t) :=
        phiAssocWeight_monotoneOn hL ht_add0 (mul_nonneg hh_pos.le ht0) ht_add
    _ = Ultradifferentiable.assocWeight L (Real.exp (h * t)) :=
        phiAssocWeight_of_nonneg L (mul_nonneg hh_pos.le ht0)

/-- Exponential equivalence of weight sequences implies `OrliczEquivC` for their associated
$N$-functions (`Remark \ref{relationconnectionrem} (iii)`). -/
theorem orliczEquivC_of_expEquiv {M L : ℕ → ℝ} (hM : IsLCWeight M) (hL : IsLCWeight L)
    (hexp : Ultradifferentiable.ExpEquiv M L) :
    OrliczEquivC (assocNFunction M) (assocNFunction L) := by
  have hpre := (weightPreceq_and_symm_iff_expEquiv hM.pos hL.pos hM.zero_eq hL.zero_eq).mpr hexp
  exact ⟨(orliczPreceqC_of_weightPreceq hM hL hpre.2).2,
    (orliczPreceqC_of_weightPreceq hL hM hpre.1).2⟩

/-- Quotient congruence `QuotCong M L` implies `OrliczEquivC (assocNFunction M) (assocNFunction L)`.
-/
theorem orliczEquivC_of_quotCong {M L : ℕ → ℝ} (hM : IsLCWeight M) (hL : IsLCWeight L)
    (hcong : QuotCong M L) : OrliczEquivC (assocNFunction M) (assocNFunction L) :=
  orliczEquivC_of_expEquiv hM hL (QuotCong.expEquiv hM.1 hL.1 hcong)

/-- Every `IsLCWeight` sequence `M` is quotient-congruent (and hence yields `OrliczEquivC`
associated $N$-functions) to an `IsLCWeight` sequence `Mtilde` whose quotients are strictly
increasing on `Set.Ici 1` (`Remark \ref{relationconnectionrem} (iii)` &
`Remark \ref{strictincrem}`). -/
theorem exists_strictMono_weightQuot_orliczEquivC {M : ℕ → ℝ} (hM : IsLCWeight M) :
    ∃ Mtilde : ℕ → ℝ, IsLCWeight Mtilde ∧ QuotCong M Mtilde ∧
      StrictMonoOn (Ultradifferentiable.weightQuot Mtilde) (Set.Ici 1) ∧
      OrliczEquivC (assocNFunction M) (assocNFunction Mtilde) := by
  obtain ⟨Mtilde, hMt, hcong, hstrict⟩ := exists_strictMono_weightQuot_quotCong hM
  exact ⟨Mtilde, hMt, hcong, hstrict, orliczEquivC_of_quotCong hM hMt hcong⟩

/-- Power scaling invariance and non-equivalence for `weightPow M ℓ` (`ℓ > 0`)
(`Remark \ref{relationconnectionrem} (iv)`). -/
theorem assocNFunction_weightPow_equiv {M : ℕ → ℝ} (hM : IsLCWeight M) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (∀ t ≥ 0, phiAssocWeight (weightPow M ℓ) t = ℓ * phiAssocWeight M (t / ℓ)) ∧
      OrliczEquivC (phiAssocWeight M) (phiAssocWeight (weightPow M ℓ)) ∧
      OrliczEquivC (assocNFunction M) (assocNFunction (weightPow M ℓ)) ∧
      (ℓ ≠ 1 → ¬ Ultradifferentiable.ExpEquiv M (weightPow M ℓ)) := by
  have hMℓ := isLCWeight_weightPow hM hℓ
  have hphi_eq : ∀ t ≥ 0, phiAssocWeight (weightPow M ℓ) t = ℓ * phiAssocWeight M (t / ℓ) :=
    fun t ht ↦ by
      rw [phiAssocWeight_of_nonneg (weightPow M ℓ) ht,
        ← assocWeight_weightPow hM hℓ (Real.exp_pos t).le,
        phiAssocWeight_of_nonneg M (div_nonneg ht hℓ.le), ← Real.exp_mul, mul_one_div]
  have hconv := (phiAssocWeight_convexOn_univ hM).subset (Set.subset_univ _) (convex_Ici 0)
  have h0 : phiAssocWeight M 0 = 0 := phiAssocWeight_zero hM.1
  have hphi_equiv : OrliczEquivC (phiAssocWeight M) (phiAssocWeight (weightPow M ℓ)) := by
    rcases le_or_gt 1 ℓ with hℓ1 | hℓ1
    · refine ⟨⟨ℓ, hℓ, 1, zero_lt_one, fun t ht ↦ ?_⟩,
        ⟨1, zero_lt_one, 1, zero_lt_one, fun t ht ↦ ?_⟩⟩
      · have ht0 : 0 ≤ ℓ * t := mul_nonneg hℓ.le (zero_le_one.trans ht)
        rw [hphi_eq (ℓ * t) ht0, mul_div_cancel_left₀ t hℓ.ne']
        exact le_mul_of_one_le_left (phiAssocWeight_nonneg hM t) hℓ1
      · rw [one_mul, hphi_eq t (zero_le_one.trans ht)]
        simpa [mul_div_cancel₀ t hℓ.ne'] using
          convexOn_mul_le_mul_of_one_le hconv h0 hℓ1 (div_nonneg (zero_le_one.trans ht) hℓ.le)
    · refine ⟨⟨1, zero_lt_one, 1, zero_lt_one, fun t ht ↦ ?_⟩,
        ⟨ℓ⁻¹, inv_pos.mpr hℓ, 1, zero_lt_one, fun t ht ↦ ?_⟩⟩
      · rw [one_mul, hphi_eq t (zero_le_one.trans ht)]
        simpa [mul_div_cancel₀ t hℓ.ne'] using
          convexOn_mul_le_of_le_one hconv h0 hℓ.le hℓ1.le (div_nonneg (zero_le_one.trans ht) hℓ.le)
      · rw [hphi_eq t (zero_le_one.trans ht), ← div_eq_inv_mul]
        exact mul_le_of_le_one_left (phiAssocWeight_nonneg hM (t / ℓ)) hℓ1.le
  refine ⟨hphi_eq, hphi_equiv, (assocNFunction_orliczEquivC_iff hM hMℓ).mpr hphi_equiv, ?_⟩
  intro hne ⟨C, hC1, hC⟩
  have hC0 : 0 < C := zero_lt_one.trans_le hC1
  have h_contra : ∀ {p : ℝ}, 0 < p →
      (∀ᶠ j : ℕ in atTop, ((M j) ^ ((j : ℝ)⁻¹)) ^ p ≤ C) → False := fun hp hbd ↦ by
    obtain ⟨j, hj1, hj2⟩ := (((tendsto_rpow_atTop hp).comp
      ((Ultradifferentiable.isProperWeight_iff M).mp hM.2)).eventually_gt_atTop C |>.and hbd).exists
    dsimp only [Function.comp_def] at hj1; linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine h_contra (sub_pos.mpr hlt) ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hCj : M j ≤ C ^ j * (M j) ^ ℓ := by
      have h1 := mul_le_mul_of_nonneg_left (hC j).1 (pow_nonneg hC0.le j)
      rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hC0.ne', one_pow, one_mul] at h1
    have hr := Real.rpow_le_rpow (hM.pos j).le hCj (inv_nonneg.mpr (Nat.cast_nonneg j))
    rw [Real.mul_rpow (pow_nonneg hC0.le j) (Real.rpow_nonneg (hM.pos j).le ℓ),
      ← Real.rpow_natCast C j, ← Real.rpow_mul hC0.le, mul_inv_cancel₀ hj0, Real.rpow_one,
      ← Real.rpow_mul (hM.pos j).le, mul_comm ℓ, Real.rpow_mul (hM.pos j).le] at hr
    set x := (M j) ^ ((j : ℝ)⁻¹)
    have hx : 0 < x := Real.rpow_pos_of_pos (hM.pos j) _
    have hsplit : x = x ^ ℓ * x ^ (1 - ℓ) := by
      nth_rw 1 [← Real.rpow_one x]; rw [← Real.rpow_add hx]; ring_nf
    nth_rw 1 [hsplit] at hr; rw [mul_comm C (x ^ ℓ)] at hr
    exact le_of_mul_le_mul_left hr (Real.rpow_pos_of_pos hx ℓ)
  · refine h_contra (sub_pos.mpr hgt) ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hCj := (hC j).2; rw [weightPow_apply] at hCj
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg (hM.pos j).le ℓ) hCj
      (inv_nonneg.mpr (Nat.cast_nonneg j))
    rw [← Real.rpow_mul (hM.pos j).le, mul_comm ℓ, Real.rpow_mul (hM.pos j).le,
      Real.mul_rpow (pow_nonneg hC0.le j) (hM.pos j).le, ← Real.rpow_natCast C j,
      ← Real.rpow_mul hC0.le, mul_inv_cancel₀ hj0, Real.rpow_one] at hr
    set x := (M j) ^ ((j : ℝ)⁻¹)
    have hx : 0 < x := Real.rpow_pos_of_pos (hM.pos j) _
    have hsplit : x ^ ℓ = x * x ^ (ℓ - 1) := by
      nth_rw 2 [← Real.rpow_one x]; rw [← Real.rpow_add hx]; ring_nf
    rw [hsplit, mul_comm C x] at hr; exact le_of_mul_le_mul_left hr hx

private lemma orliczEquiv_of_sandwich {f g : ℝ → ℝ} {a b t₀ : ℝ} (ha : 0 < a) (ht₀ : 0 < t₀)
    (hf : ∀ t ≥ t₀, 0 ≤ f t) (hg : ∀ t ≥ t₀, 0 ≤ g t)
    (hsand : ∀ t ≥ t₀, a * g t ≤ f t ∧ f t ≤ b * g t) : OrliczEquiv f g := by
  refine ⟨⟨t₀, ht₀, max a⁻¹ 1, le_max_right _ _, fun t ht ↦ ?_⟩,
    ⟨t₀, ht₀, max b 1, le_max_right _ _, fun t ht ↦ ?_⟩⟩
  · have hm := mul_le_mul_of_nonneg_right (le_max_left a⁻¹ 1) (hf t ht)
    have h1 := mul_le_mul_of_nonneg_left (hsand t ht).1 (inv_nonneg.mpr ha.le)
    rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul] at h1; exact h1.trans hm
  · exact (hsand t ht).2.trans (mul_le_mul_of_nonneg_right (le_max_left b 1) (hg t ht))

private lemma quotCount_gevreySeq_bounds {s : ℝ} (hs : 0 < s) :
    (∀ u < 1, Ultradifferentiable.quotCount (gevreySeq s) u = 0) ∧
      (∀ u ≥ (1 : ℝ), u ^ s⁻¹ / 2 ≤ (Ultradifferentiable.quotCount (gevreySeq s) u : ℝ) ∧
        (Ultradifferentiable.quotCount (gevreySeq s) u : ℝ) ≤ u ^ s⁻¹) := by
  have hG := isLCWeight_gevreySeq hs
  refine ⟨fun u hu ↦ by_contra fun hne ↦ ?_, fun u hu ↦ ?_⟩
  · have h1 := (hG.1.le_quotCount_iff hG.2 u le_rfl).mp (Nat.pos_of_ne_zero hne)
    rw [weightQuot_gevreySeq s le_rfl, Nat.cast_one, Real.one_rpow] at h1; linarith
  · let N := Ultradifferentiable.quotCount (gevreySeq s) u
    have hN1 : 1 ≤ N :=
      (hG.1.le_quotCount_iff hG.2 u le_rfl).mpr (by rw [weightQuot_gevreySeq s le_rfl]; simpa)
    have hN_le : (N : ℝ) ^ s ≤ u := by
      simpa [weightQuot_gevreySeq s hN1] using (hG.1.le_quotCount_iff hG.2 u hN1).mp le_rfl
    have hupper : (N : ℝ) ≤ u ^ s⁻¹ := by
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg N) s)
        hN_le (inv_pos.mpr hs).le
      rwa [← Real.rpow_mul (Nat.cast_nonneg N), mul_inv_cancel₀ hs.ne', Real.rpow_one] at hr
    have hu_lt_N1 : u < ((N + 1 : ℕ) : ℝ) ^ s := by
      by_contra hnot; push Not at hnot
      have hq1 : Ultradifferentiable.weightQuot (gevreySeq s) (N + 1) ≤ u := by
        rwa [weightQuot_gevreySeq s (Nat.succ_pos N)]
      have := (hG.1.le_quotCount_iff hG.2 u (Nat.succ_pos N)).mpr hq1; omega
    have hu_lt : u ^ s⁻¹ < ((N + 1 : ℕ) : ℝ) := by
      have hr := Real.rpow_lt_rpow (zero_lt_one.trans_le hu).le hu_lt_N1 (inv_pos.mpr hs)
      rwa [← Real.rpow_mul (Nat.cast_nonneg (N + 1)), mul_inv_cancel₀ hs.ne', Real.rpow_one] at hr
    have : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
    push_cast at hu_lt; exact ⟨by linarith, hupper⟩

/-- Asymptotics of `assocWeight (gevreySeq s)`, `phiAssocWeight (gevreySeq s)`, and
`OrliczEquivC` equivalence with non-`ExpEquiv` across Gevrey parameters `s, s' > 0`
(`Remark \ref{relationconnectionrem} (v)`). -/
theorem assocWeight_gevreySeq_asymp {s : ℝ} (hs : 0 < s) :
    OrliczEquiv (Ultradifferentiable.assocWeight (gevreySeq s)) (fun t ↦ t ^ s⁻¹) ∧
      OrliczEquiv (phiAssocWeight (gevreySeq s)) (fun t ↦ Real.exp (t / s)) ∧
      ∀ {s' : ℝ}, 0 < s' →
        OrliczEquivC (assocNFunction (gevreySeq s)) (assocNFunction (gevreySeq s')) ∧
        (s ≠ s' → ¬ Ultradifferentiable.ExpEquiv (gevreySeq s) (gevreySeq s')) := by
  have hG := isLCWeight_gevreySeq hs
  obtain ⟨hqc_zero, hqc_bounds⟩ := quotCount_gevreySeq_bounds hs
  have hω_bounds : ∀ t ≥ (1 : ℝ),
      (s / 2) * (t ^ s⁻¹ - 1) ≤ Ultradifferentiable.assocWeight (gevreySeq s) t ∧
        Ultradifferentiable.assocWeight (gevreySeq s) t ≤ s * (t ^ s⁻¹ - 1) := fun t ht ↦ by
    have hi01 : IntervalIntegrable
        (fun u : ℝ ↦ (Ultradifferentiable.quotCount (gevreySeq s) u : ℝ) / u) volume 0 1 :=
      (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo fun u hu ↦ by
        rw [Set.uIoo_of_le zero_le_one] at hu; simp [hqc_zero u hu.2]
    have hzero01 : ∫ u in (0 : ℝ)..1,
        (Ultradifferentiable.quotCount (gevreySeq s) u : ℝ) / u = 0 := by
      simpa using intervalIntegral.integral_congr_uIoo (μ := volume) (a := (0 : ℝ)) (b := (1 : ℝ))
        (f := fun u : ℝ ↦ (Ultradifferentiable.quotCount (gevreySeq s) u : ℝ) / u)
        (g := fun _ ↦ (0 : ℝ)) fun u hu ↦ by
          rw [Set.uIoo_of_le zero_le_one] at hu; simp [hqc_zero u hu.2]
    have hmono : MonotoneOn
        (fun u : ℝ ↦ (Ultradifferentiable.quotCount (gevreySeq s) u : ℝ)) (Set.uIcc 1 t) :=
      fun _ _ _ _ hab ↦ Nat.cast_le.mpr (quotCount_mono hG hab)
    have hcont : ContinuousOn (fun u : ℝ ↦ u⁻¹) (Set.uIcc 1 t) := by
      rw [Set.uIcc_of_le ht]
      exact continuousOn_inv₀.mono fun u hu ↦ (zero_lt_one.trans_le hu.1).ne'
    have hi1t : IntervalIntegrable
        (fun u : ℝ ↦ (Ultradifferentiable.quotCount (gevreySeq s) u : ℝ) / u) volume 1 t := by
      simpa only [div_eq_mul_inv] using hmono.intervalIntegrable.mul_continuousOn hcont
    have hω_eq : Ultradifferentiable.assocWeight (gevreySeq s) t =
        ∫ u in (1 : ℝ)..t, (Ultradifferentiable.quotCount (gevreySeq s) u : ℝ) / u := by
      rw [assocWeight_eq_integral_quotCount hG (zero_le_one.trans ht),
        ← intervalIntegral.integral_add_adjacent_intervals hi01 hi1t, hzero01, zero_add]
    have hrpow_int : IntervalIntegrable (fun u : ℝ ↦ u ^ (s⁻¹ - 1)) volume 1 t :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith [inv_pos.mpr hs] : -1 < s⁻¹ - 1)
    have hrpow_val : ∫ u in (1 : ℝ)..t, u ^ (s⁻¹ - 1) = s * (t ^ s⁻¹ - 1) := by
      rw [integral_rpow (Or.inl (by linarith [inv_pos.mpr hs] : -1 < s⁻¹ - 1))]
      simp only [sub_add_cancel, Real.one_rpow]
      have hs_inv_ne : s⁻¹ ≠ 0 := (inv_pos.mpr hs).ne'; field_simp [hs_inv_ne]
    refine ⟨?_, ?_⟩
    · rw [show s / 2 * (t ^ s⁻¹ - 1) = (1 / 2 : ℝ) * (s * (t ^ s⁻¹ - 1)) by ring,
        ← hrpow_val, ← intervalIntegral.integral_const_mul, hω_eq]
      refine intervalIntegral.integral_mono_on ht (hrpow_int.const_mul _) hi1t fun u hu ↦ ?_
      have hu_pos : 0 < u := zero_lt_one.trans_le hu.1
      rw [Real.rpow_sub hu_pos, Real.rpow_one, one_div, inv_mul_eq_div, div_div, mul_comm u 2,
        ← div_div]
      exact div_le_div_of_nonneg_right (hqc_bounds u hu.1).1 hu_pos.le
    · rw [← hrpow_val, hω_eq]
      refine intervalIntegral.integral_mono_on ht hi1t hrpow_int fun u hu ↦ ?_
      have hu_pos : 0 < u := zero_lt_one.trans_le hu.1
      rw [Real.rpow_sub hu_pos, Real.rpow_one]
      exact div_le_div_of_nonneg_right (hqc_bounds u hu.1).2 hu_pos.le
  have hω_sandwich : ∀ t ≥ max ((2 : ℝ) ^ s) 1,
      (s / 4) * t ^ s⁻¹ ≤ Ultradifferentiable.assocWeight (gevreySeq s) t ∧
        Ultradifferentiable.assocWeight (gevreySeq s) t ≤ s * t ^ s⁻¹ := fun t ht ↦ by
    have htrpow : 2 ≤ t ^ s⁻¹ := by
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg zero_le_two s) ((le_max_left _ _).trans ht)
        (inv_pos.mpr hs).le
      rwa [← Real.rpow_mul zero_le_two, mul_inv_cancel₀ hs.ne', Real.rpow_one] at hr
    have hsub := hω_bounds t ((le_max_right _ _).trans ht)
    exact ⟨by nlinarith, hsub.2.trans (by nlinarith)⟩
  have hω_equiv : OrliczEquiv (Ultradifferentiable.assocWeight (gevreySeq s)) (fun t ↦ t ^ s⁻¹) :=
    orliczEquiv_of_sandwich (div_pos hs (by norm_num)) (lt_max_of_lt_right zero_lt_one)
      (fun t ht ↦ assocWeight_nonneg_of_nonneg hG ((zero_le_one.trans (le_max_right _ _)).trans ht))
      (fun t ht ↦ Real.rpow_nonneg ((zero_le_one.trans (le_max_right _ _)).trans ht) s⁻¹)
      hω_sandwich
  let t₀ := max 1 (s * Real.log 2)
  have hphi_equiv : OrliczEquiv (phiAssocWeight (gevreySeq s)) (fun t ↦ Real.exp (t / s)) :=
    orliczEquiv_of_sandwich (div_pos hs (by norm_num : (0 : ℝ) < 4))
      (lt_max_of_lt_left zero_lt_one : 0 < t₀)
      (fun t _ ↦ phiAssocWeight_nonneg hG t) (fun t _ ↦ (Real.exp_pos _).le) fun t ht ↦ by
        have ht0 : 0 ≤ t := zero_le_one.trans ((le_max_left 1 (s * Real.log 2)).trans ht)
        have hexp_ge2 : (2 : ℝ) ^ s ≤ Real.exp t := by
          rw [Real.rpow_def_of_pos zero_lt_two, Real.exp_le_exp, mul_comm]
          exact (le_max_right 1 _).trans ht
        simpa [← phiAssocWeight_of_nonneg (gevreySeq s) ht0, ← Real.exp_mul, ← div_eq_mul_inv]
          using hω_sandwich (Real.exp t) (max_le hexp_ge2 (Real.one_le_exp ht0))
  refine ⟨hω_equiv, hphi_equiv, fun {s'} hs' ↦ ?_⟩
  have hpow_eq : gevreySeq s' = weightPow (gevreySeq s) (s' / s) := by
    ext j
    simp only [gevreySeq_apply, weightPow_apply, ← Real.rpow_mul (Nat.cast_nonneg j.factorial)]
    congr 1; field_simp [hs.ne']
  have hwp := assocNFunction_weightPow_equiv hG (div_pos hs' hs); rw [← hpow_eq] at hwp
  refine ⟨hwp.2.2.1, fun hne hexp ↦ hwp.2.2.2 ?_ hexp⟩
  intro hdiv; exact hne ((div_eq_one_iff_eq hs.ne').mp hdiv).symm

end RelationConnection

section ComparisonProp

private lemma assocWeight_le_mul_of_phi_mul {M L : ℕ → ℝ} (hM : IsLCWeight M) (hL : IsLCWeight L)
    {c : ℕ} (hc : 0 < c) {t₀ : ℝ}
    (hle : ∀ t ≥ t₀, phiAssocWeight M t ≤ phiAssocWeight L ((c : ℝ) * t)) :
    ∃ A ≥ (1 : ℝ), ∀ j : ℕ, L j ≤ A * M (c * j) := by
  let D : ℝ := max (phiAssocWeight M t₀) 0
  have hω : ∀ s ≥ 0,
      Ultradifferentiable.assocWeight M s ≤ Ultradifferentiable.assocWeight L (s ^ c) + D :=
    fun s hs ↦ by
      rcases le_or_gt s 1 with hs1 | hs1
      · rw [assocWeight_eq_zero_of_le_one hM.1 hs hs1]
        linarith [assocWeight_nonneg_of_nonneg hL (pow_nonneg hs c),
          le_max_right (phiAssocWeight M t₀) 0]
      · have hs_pos : 0 < s := zero_lt_one.trans hs1
        have ht0 : 0 ≤ Real.log s := (Real.log_pos hs1).le
        have hL_eq : Ultradifferentiable.assocWeight L (s ^ c) =
            phiAssocWeight L ((c : ℝ) * Real.log s) := by
          rw [phiAssocWeight_of_nonneg L (mul_nonneg (Nat.cast_nonneg c) ht0),
            mul_comm, Real.exp_mul, Real.exp_log hs_pos, Real.rpow_natCast]
        rw [show Ultradifferentiable.assocWeight M s = phiAssocWeight M (Real.log s) from by
          rw [phiAssocWeight_of_nonneg M ht0, Real.exp_log hs_pos]]
        rcases le_or_gt (Real.log s) t₀ with htt₀ | htt₀
        · exact (phiAssocWeight_monotoneOn hM ht0 (ht0.trans htt₀) htt₀).trans
            ((le_max_left _ _).trans
              (le_add_of_nonneg_left (assocWeight_nonneg_of_nonneg hL (pow_nonneg hs c))))
        · exact ((hle (Real.log s) htt₀.le).trans_eq hL_eq.symm).trans
            (le_add_of_nonneg_right (le_max_right _ _))
  refine ⟨Real.exp D, Real.one_le_exp (le_max_right _ _), fun j ↦ ?_⟩
  rw [hL.1.weight_duality hL.2 j]
  refine csSup_le ⟨1 ^ j * Real.exp (-Ultradifferentiable.assocWeight L 1), 1, zero_lt_one, rfl⟩ ?_
  rintro _ ⟨s, hs, rfl⟩
  let t : ℝ := s ^ ((c : ℝ)⁻¹); have ht_pos : 0 < t := Real.rpow_pos_of_pos hs _
  have htc : t ^ c = s := by
    dsimp only [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le,
      inv_mul_cancel₀ (Nat.cast_pos.mpr hc).ne', Real.rpow_one]
  have h_exp : Real.exp (-Ultradifferentiable.assocWeight L s) ≤
      Real.exp D * Real.exp (-Ultradifferentiable.assocWeight M t) := by
    have h1 := hω t ht_pos.le; rw [htc] at h1
    have h2 : -Ultradifferentiable.assocWeight L s ≤
        D + -Ultradifferentiable.assocWeight M t := by linarith
    simpa [Real.exp_add] using Real.exp_le_exp.mpr h2
  calc s ^ j * Real.exp (-Ultradifferentiable.assocWeight L s)
      = t ^ (c * j) * Real.exp (-Ultradifferentiable.assocWeight L s) := by rw [← htc, ← pow_mul]
    _ ≤ t ^ (c * j) * (Real.exp D * Real.exp (-Ultradifferentiable.assocWeight M t)) :=
        mul_le_mul_of_nonneg_left h_exp (pow_nonneg ht_pos.le (c * j))
    _ = Real.exp D * (t ^ (c * j) * Real.exp (-Ultradifferentiable.assocWeight M t)) := by ring
    _ ≤ Real.exp D * M (c * j) := mul_le_mul_of_nonneg_left
        (hM.1.pow_mul_exp_neg_assocWeight_le hM.2 ht_pos (c * j)) (Real.exp_pos D).le

private lemma hasModerateGrowth_iter {N : ℕ → ℝ} (hN : Ultradifferentiable.IsWeightSeq N)
    (hmg : Ultradifferentiable.HasModerateGrowth N) :
    ∃ H ≥ (1 : ℝ), ∀ c : ℕ, ∃ B ≥ (1 : ℝ), ∀ j : ℕ, N (c * j) ≤ B ^ j * (N j) ^ c := by
  obtain ⟨H, hH1, hH⟩ := (Ultradifferentiable.hasModerateGrowth_iff N).mp hmg
  refine ⟨H, hH1, fun c ↦ ⟨H ^ (c ^ 2), one_le_pow₀ hH1, fun j ↦ ?_⟩⟩
  induction c with
  | zero => simp [hN.zero_eq]
  | succ m ih =>
    rw [show (m + 1) * j = m * j + j by ring, pow_succ]
    have ih_mul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ih (hN.pos j).le)
      (pow_nonneg (zero_le_one.trans hH1) (m * j + j))
    rw [← mul_assoc] at ih_mul
    have hpow_le : H ^ (m * j + j) * (H ^ m ^ 2) ^ j ≤ (H ^ (m + 1) ^ 2) ^ j := by
      rw [← pow_mul, ← pow_add, ← pow_mul]
      exact pow_le_pow_right₀ hH1 (by nlinarith : m * j + j + m ^ 2 * j ≤ (m + 1) ^ 2 * j)
    calc N (m * j + j)
        ≤ (H ^ (m * j + j) * (H ^ m ^ 2) ^ j) * ((N j) ^ m * N j) :=
          by linarith [(hH (m * j) j).trans ih_mul]
      _ ≤ (H ^ (m + 1) ^ 2) ^ j * ((N j) ^ m * N j) := mul_le_mul_of_nonneg_right hpow_le
          (mul_nonneg (pow_nonneg (hN.pos j).le m) (hN.pos j).le)

private lemma orliczPreceqC_of_weightPow_exp_dom {M L : ℕ → ℝ} (hM : IsLCWeight M)
    (hL : IsLCWeight L) {c : ℕ} (hc : 0 < c) {A B : ℝ} (hA1 : 1 ≤ A) (hB1 : 1 ≤ B)
    (hle : ∀ k : ℕ, L k ≤ A * B ^ k * weightPow M c k) :
    OrliczPreceqC (assocNFunction M) (assocNFunction L) := by
  have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hA_pos : 0 < A := zero_lt_one.trans_le hA1; have hB_pos : 0 < B := zero_lt_one.trans_le hB1
  have hMc := isLCWeight_weightPow hM hcR
  have hω_le : ∀ t ≥ 0, Ultradifferentiable.assocWeight (weightPow M c) t ≤
      Ultradifferentiable.assocWeight L (B * t) + Real.log A := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [mul_zero, assocWeight_zero hMc.zero_eq, assocWeight_zero hL.zero_eq, zero_add]
      exact Real.log_nonneg hA1
    · rw [Ultradifferentiable.assocWeight_def]; refine ciSup_le fun k ↦ ?_
      have hdiv : t ^ k / weightPow M c k ≤ A * ((B * t) ^ k / L k) := by
        rw [mul_pow, mul_div_assoc', div_le_div_iff₀ (hMc.pos k) (hL.pos k)]
        calc t ^ k * L k ≤ t ^ k * (A * B ^ k * weightPow M c k) :=
              mul_le_mul_of_nonneg_left (hle k) (pow_nonneg ht_pos.le k)
          _ = A * (B ^ k * t ^ k) * weightPow M c k := by ring
      have hlog := Real.log_le_log (div_pos (pow_pos ht_pos k) (hMc.pos k)) hdiv
      rw [Real.log_mul hA_pos.ne'
        (div_pos (pow_pos (mul_pos hB_pos ht_pos) k) (hL.pos k)).ne'] at hlog
      linarith [hL.1.le_assocWeight hL.2 (mul_pos hB_pos ht_pos) k]
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((phiAssocWeight_tendsto_atTop hL).eventually_ge_atTop (Real.log A))
  have hphi_pre : OrliczPreceqC (phiAssocWeight (weightPow M c)) (phiAssocWeight L) := by
    refine ⟨4, by norm_num, max 1 (max (Real.log B) (T / 2)),
      lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := (le_trans zero_le_one (le_max_left _ _)).trans ht
    have hadd_le : t + Real.log B ≤ 2 * t := by
      have := (le_max_left (Real.log B) (T / 2)).trans ((le_max_right 1 _).trans ht); linarith
    have h2t_ge : T ≤ 2 * t := by
      have := (le_max_right (Real.log B) (T / 2)).trans ((le_max_right 1 _).trans ht); linarith
    have hL_double : 2 * phiAssocWeight L (2 * t) ≤ phiAssocWeight L (4 * t) := by
      simpa [show 2 * (2 * t) = 4 * t by ring] using convexOn_mul_le_mul_of_one_le
        ((phiAssocWeight_convexOn_univ hL).subset (Set.subset_univ _) (convex_Ici 0))
        (phiAssocWeight_zero hL.1) one_le_two (mul_nonneg zero_le_two ht0)
    calc phiAssocWeight (weightPow M c) t
        = Ultradifferentiable.assocWeight (weightPow M c) (Real.exp t) :=
          phiAssocWeight_of_nonneg (weightPow M c) ht0
      _ ≤ Ultradifferentiable.assocWeight L (B * Real.exp t) + Real.log A :=
          hω_le (Real.exp t) (Real.exp_pos t).le
      _ = phiAssocWeight L (t + Real.log B) + Real.log A := by
          rw [show B * Real.exp t = Real.exp (t + Real.log B) by
            rw [Real.exp_add, Real.exp_log hB_pos, mul_comm],
            ← phiAssocWeight_of_nonneg L (add_nonneg ht0 (Real.log_nonneg hB1))]
      _ ≤ phiAssocWeight L (2 * t) + Real.log A := by
          linarith [phiAssocWeight_monotoneOn hL (add_nonneg ht0 (Real.log_nonneg hB1))
            (mul_nonneg zero_le_two ht0) hadd_le]
      _ ≤ 2 * phiAssocWeight L (2 * t) := by linarith [hT (2 * t) h2t_ge]
      _ ≤ phiAssocWeight L (4 * t) := hL_double
  exact (assocNFunction_orliczPreceqC_iff hM hL).mpr
    ((assocNFunction_weightPow_equiv hM hcR).2.1.1.trans hphi_pre)

/-- Forward implication of `Theorem \ref{comparisonprop}` (`(ii) → (iii)`):
`OrliczPreceqC (assocNFunction M) (assocNFunction L)` implies
`∃ c > 0, ∃ A ≥ 1, ∀ j, L j ≤ A * M (c * j)` (`\eqref{comparisonpropequ}`). -/
theorem orliczPreceqC_imp_weight_mul {M L : ℕ → ℝ} (hM : IsLCWeight M) (hL : IsLCWeight L)
    (hpre : OrliczPreceqC (assocNFunction M) (assocNFunction L)) :
    ∃ c : ℕ, 0 < c ∧ ∃ A ≥ (1 : ℝ), ∀ j : ℕ, L j ≤ A * M (c * j) := by
  obtain ⟨c, hc, _, _, hle⟩ := OrliczPreceqC.exists_nat_pos
    (Or.inr (phiAssocWeight_monotoneOn hL)) ((assocNFunction_orliczPreceqC_iff hM hL).mp hpre)
  exact ⟨c, hc, assocWeight_le_mul_of_phi_mul hM hL hc hle⟩

/-- Full characterization `Theorem \ref{comparisonprop}` under moderate growth on either `M` or `L`.
-/
theorem orliczPreceqC_iff_weight_mul_of_hasModerateGrowth {M L : ℕ → ℝ}
    (hM : IsLCWeight M) (hL : IsLCWeight L)
    (hmg : Ultradifferentiable.HasModerateGrowth M ∨ Ultradifferentiable.HasModerateGrowth L) :
    (∃ c : ℕ, 0 < c ∧ ∃ A ≥ (1 : ℝ), ∀ j : ℕ, L j ≤ A * M (c * j)) ↔
      OrliczPreceqC (assocNFunction M) (assocNFunction L) := by
  refine ⟨?_, orliczPreceqC_imp_weight_mul hM hL⟩
  rintro ⟨c, hc, A, hA1, hle⟩
  rcases hmg with hmgM | hmgL
  · obtain ⟨_, _, hiter⟩ := hasModerateGrowth_iter hM.1 hmgM; obtain ⟨B, hB1, hB⟩ := hiter c
    refine orliczPreceqC_of_weightPow_exp_dom hM hL hc hA1 hB1 fun k ↦ ?_
    calc L k ≤ A * M (c * k) := hle k
      _ ≤ A * (B ^ k * (M k) ^ c) := mul_le_mul_of_nonneg_left (hB k) (zero_le_one.trans hA1)
      _ = A * B ^ k * weightPow M c k := by rw [weightPow_apply, Real.rpow_natCast]; ring
  · obtain ⟨H, hH1, hH⟩ := (Ultradifferentiable.hasModerateGrowth_iff L).mp hmgL
    obtain ⟨_, _, hiter⟩ := hasModerateGrowth_iter hL.1 hmgL; obtain ⟨B₁, hB₁, hB⟩ := hiter c
    let A' := H ^ c * L c * A ^ c; let B' := H ^ c * B₁
    have hA'1 : 1 ≤ A' := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hH1) (hL.one_le c)) (one_le_pow₀ hA1)
    have hB'1 : 1 ≤ B' := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hH1) hB₁
    refine orliczPreceqC_of_weightPow_exp_dom hM hL hc hA'1 hB'1 fun k ↦ ?_
    let j := k / c
    have hL_mg : L (c * j + c) ≤ H ^ (c * j + c) * L c * L (c * j) := by
      have h := hH c (c * j); rwa [add_comm c (c * j)] at h
    have hL_cj : L (c * j) ≤ B₁ ^ j * A ^ c * (M (c * j)) ^ c := (hB j).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
        (by simpa [mul_pow] using pow_le_pow_left₀ (hL.pos j).le (hle j) c)
        (pow_nonneg (zero_le_one.trans hB₁) j))
    have h1 : L k ≤ A' * B' ^ j * (M (c * j)) ^ c := calc
      L k ≤ H ^ (c * j + c) * L c * L (c * j) := (hL.monotone
        ((Nat.lt_mul_div_succ k hc).le.trans (by rw [mul_add, mul_one]))).trans hL_mg
      _ ≤ H ^ (c * j + c) * L c * (B₁ ^ j * A ^ c * (M (c * j)) ^ c) := mul_le_mul_of_nonneg_left
          hL_cj (mul_nonneg (pow_nonneg (zero_le_one.trans hH1) (c * j + c)) (hL.pos c).le)
      _ = A' * B' ^ j * (M (c * j)) ^ c := by
          dsimp only [A', B']; rw [pow_add, pow_mul, mul_pow]; ring
    calc L k ≤ A' * B' ^ j * (M (c * j)) ^ c := h1
      _ ≤ A' * B' ^ k * (M k) ^ c := mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB'1 (Nat.div_le_self k c))
            (zero_le_one.trans hA'1))
          (pow_le_pow_left₀ (hM.pos _).le (hM.monotone (Nat.mul_div_le k c)) c)
          (pow_nonneg (hM.pos _).le c)
          (mul_nonneg (zero_le_one.trans hA'1) (pow_nonneg (zero_le_one.trans hB'1) k))
      _ = A' * B' ^ k * weightPow M c k := by rw [weightPow_apply, Real.rpow_natCast]

/-- Three-way characterization of `OrliczEquivC` under moderate growth on either `M` or `L`
(`Corollary \ref{comparisonpropcor}`). -/
theorem comparisonprop_cor_tfae {M L : ℕ → ℝ} (hM : IsLCWeight M) (hL : IsLCWeight L)
    (hmg : Ultradifferentiable.HasModerateGrowth M ∨ Ultradifferentiable.HasModerateGrowth L) :
    [OrliczEquivC (assocNFunction M) (assocNFunction L),
      OrliczEquivC (phiAssocWeight M) (phiAssocWeight L),
      (∃ c : ℕ, 0 < c ∧ ∃ A ≥ (1 : ℝ), ∀ j : ℕ, M j ≤ A * L (c * j)) ∧
        (∃ d : ℕ, 0 < d ∧ ∃ B ≥ (1 : ℝ), ∀ j : ℕ, L j ≤ B * M (d * j))].TFAE := by
  have hML := orliczPreceqC_iff_weight_mul_of_hasModerateGrowth hM hL hmg
  have hLM := orliczPreceqC_iff_weight_mul_of_hasModerateGrowth hL hM hmg.symm
  tfae_have 1 → 2 := (assocNFunction_orliczEquivC_iff hM hL).mp
  tfae_have 2 → 1 := (assocNFunction_orliczEquivC_iff hM hL).mpr
  tfae_have 1 → 3 := fun h ↦ ⟨hLM.mpr h.2, hML.mpr h.1⟩
  tfae_have 3 → 1 := fun ⟨h1, h2⟩ ↦ ⟨hML.mp h2, hLM.mp h1⟩
  tfae_finish

/-- Strong growth condition for `OrliczEssStronger` (lines 717–720 of `Orlicz.tex`):
`OrliczEssStronger (assocNFunction M) (assocNFunction L)` implies
`∀ c > 0, ∃ A ≥ 1, ∀ j, L j ≤ A * M (c * j)`. -/
theorem orliczEssStronger_imp_forall_weight_mul {M L : ℕ → ℝ}
    (hM : IsLCWeight M) (hL : IsLCWeight L)
    (hstrong : OrliczEssStronger (assocNFunction M) (assocNFunction L)) :
    ∀ c : ℕ, 0 < c → ∃ A ≥ (1 : ℝ), ∀ j : ℕ, L j ≤ A * M (c * j) := fun c hc ↦ by
  obtain ⟨_, _, hle⟩ := ((assocNFunction_orliczEssStronger_iff hM hL).mp hstrong) (c : ℝ)
    (Nat.cast_pos.mpr hc)
  exact assocWeight_le_mul_of_phi_mul hM hL hc hle

/-- Chain of implications relating `comparisonprop0_tfae`, `OrliczPreceq`, `OrliczPreceqC`, and
`orliczPreceqC_imp_weight_mul` (`Remark \ref{diffrelrem}`, `\eqref{diffrelremequ}`). -/
theorem diffrel_chain {M L : ℕ → ℝ} (hM : IsLCWeight M) (hL : IsLCWeight L) :
    ((∃ A ≥ (1 : ℝ), ∃ c : ℕ, 0 < c ∧ ∀ j : ℕ, L j ≤ A * (M (c * j)) ^ ((c : ℝ)⁻¹)) ↔
        OrliczPreceq (assocNFunction L) (assocNFunction M)) ∧
      (OrliczPreceq (assocNFunction L) (assocNFunction M) →
        OrliczPreceqC (assocNFunction M) (assocNFunction L)) ∧
      (OrliczPreceqC (assocNFunction M) (assocNFunction L) →
        ∃ c : ℕ, 0 < c ∧ ∃ A ≥ (1 : ℝ), ∀ j : ℕ, L j ≤ A * M (c * j)) := by
  have h13 := (comparisonprop0_tfae hL hM).out 3 1; have hF_L := assocNFunction_isNFunction hL
  exact ⟨h13, fun hpre ↦ orliczPreceq_imp_orliczPreceqC
    (Or.inl ⟨hF_L.map_zero, hF_L.convexOn.subset (Set.subset_univ _) (convex_Ici 0)⟩) hpre,
    orliczPreceqC_imp_weight_mul hM hL⟩

end ComparisonProp

section SufficiencySection

private lemma quotCount_lt_of_lt_weightQuot {L : ℕ → ℝ} (hL : IsLCWeight L) {t : ℝ}
    {m : ℕ} (hm : 1 ≤ m) (h : t < Ultradifferentiable.weightQuot L m) :
    Ultradifferentiable.quotCount L t < m := by
  by_contra hnot; push Not at hnot
  have := (hL.1.le_quotCount_iff hL.2 t hm).mp hnot; linarith

/-- Asymptotic proportionality of quotient counting functions yields `OrliczEquivC` for both
associated $N$-functions and exponential weight profiles (`Lemma \ref{comparisonlemma1}`,
`\eqref{comparisonlemma1equ}`). -/
theorem orliczEquivC_of_tendsto_quotCount_div {M L : ℕ → ℝ} (hM : IsLCWeight M)
    (hL : IsLCWeight L)
    (hlim : ∃ b > (0 : ℝ), Tendsto (fun t ↦
      (Ultradifferentiable.quotCount M t : ℝ) / (Ultradifferentiable.quotCount L t : ℝ))
      atTop (𝓝 b)) :
    OrliczEquivC (assocNFunction M) (assocNFunction L) ∧
      OrliczEquivC (phiAssocWeight M) (phiAssocWeight L) := by
  obtain ⟨b, hb, hlim⟩ := hlim
  have hFM := assocNFunction_isNFunction hM; have hFL := assocNFunction_isNFunction hL
  obtain ⟨tM, _, hMt⟩ := assocNFunction_rightDeriv_eq_quotCount hM
  obtain ⟨tL, _, hLt⟩ := assocNFunction_rightDeriv_eq_quotCount hL
  have hlim_deriv : Tendsto (fun t ↦ nRightDeriv (assocNFunction M) t /
      nRightDeriv (assocNFunction L) t) atTop (𝓝 b) := by
    refine (hlim.comp Real.tendsto_exp_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop (max tM tL)] with t ht
    dsimp only [Function.comp_def]
    rw [hMt t ((le_max_left _ _).trans ht), hLt t ((le_max_right _ _).trans ht)]
  have hEq := orliczEquivC_of_tendsto_rightDensity_div
    (IsNFunction.isNFunctionRightDensity_nRightDeriv hFM)
    (IsNFunction.isNFunctionRightDensity_nRightDeriv hFL) hb hlim_deriv
  rw [show nFunctionOfRightDensity (nRightDeriv (assocNFunction M)) = assocNFunction M from
        funext fun x ↦ (IsNFunction.eq_nFunctionOfRightDensity_nRightDeriv hFM x).symm,
      show nFunctionOfRightDensity (nRightDeriv (assocNFunction L)) = assocNFunction L from
        funext fun x ↦ (IsNFunction.eq_nFunctionOfRightDensity_nRightDeriv hFL x).symm] at hEq
  exact ⟨hEq, (assocNFunction_orliczEquivC_iff hM hL).mp hEq⟩

/-- Interlacing of jump quotients of `M` by shifted quotients of `L` implies convergence of
`quotCount M t / quotCount L t` to `c⁻¹` (`Lemma \ref{comparisonlemma2}`,
`\eqref{comparisonlemma2equ}`). -/
theorem tendsto_quotCount_div_of_interlace {M L : ℕ → ℝ} (hM : IsLCWeight M) (hL : IsLCWeight L)
    {c : ℕ} (hc : 0 < c)
    (hinter : ∃ j₀ : ℕ, 0 < j₀ ∧ ∃ d : ℕ → ℕ, (∀ j, 0 < d j) ∧
      Tendsto (fun j ↦ (d j : ℝ) / (j : ℝ)) atTop (𝓝 0) ∧
      ∀ j ≥ j₀, Ultradifferentiable.weightQuot M j < Ultradifferentiable.weightQuot M (j + 1) →
        Ultradifferentiable.weightQuot L (c * j) ≤ Ultradifferentiable.weightQuot M j ∧
        Ultradifferentiable.weightQuot M (j + 1) ≤ Ultradifferentiable.weightQuot L (c * j + d j)) :
    Tendsto (fun t ↦ (Ultradifferentiable.quotCount M t : ℝ) /
      (Ultradifferentiable.quotCount L t : ℝ)) atTop (𝓝 ((c : ℝ)⁻¹)) := by
  obtain ⟨j₀, hj₀, d, hd_pos, hd_lim, hstep⟩ := hinter
  have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hlo_lim : Tendsto (fun j : ℕ ↦ ((c : ℝ) + (d j : ℝ) / (j : ℝ))⁻¹) atTop (𝓝 (c : ℝ)⁻¹) := by
    have hsum := tendsto_const_nhds (x := (c : ℝ)).add hd_lim
    rw [add_zero] at hsum; exact hsum.inv₀ hcR.ne'
  have h_sand : ∀ t ≥ Ultradifferentiable.weightQuot M j₀,
      ((c : ℝ) + (d (Ultradifferentiable.quotCount M t) : ℝ) /
        (Ultradifferentiable.quotCount M t : ℝ))⁻¹ ≤
        (Ultradifferentiable.quotCount M t : ℝ) / (Ultradifferentiable.quotCount L t : ℝ) ∧
      (Ultradifferentiable.quotCount M t : ℝ) / (Ultradifferentiable.quotCount L t : ℝ) ≤
        (c : ℝ)⁻¹ := fun t ht ↦ by
    obtain ⟨hN_ge, hN1, hqN, hqN1⟩ := quotCount_mem_Ico hM hj₀ ht
    let N := Ultradifferentiable.quotCount M t
    have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hinterN := hstep N hN_ge (hqN.trans_lt hqN1)
    have hLt_ge : c * N ≤ Ultradifferentiable.quotCount L t :=
      (hL.1.le_quotCount_iff hL.2 t (Nat.mul_pos hc hN1)).mpr (hinterN.1.trans hqN)
    have hLt_lt : Ultradifferentiable.quotCount L t < c * N + d N :=
      quotCount_lt_of_lt_weightQuot hL (Nat.add_pos_right _ (hd_pos N)) (hqN1.trans_le hinterN.2)
    have hLt_pos : 0 < (Ultradifferentiable.quotCount L t : ℝ) := by
      exact_mod_cast (Nat.mul_pos hc hN1).trans_le hLt_ge
    refine ⟨?_, ?_⟩
    · have hdiv_lt : (Ultradifferentiable.quotCount L t : ℝ) < (c : ℝ) * (N : ℝ) + (d N : ℝ) := by
        exact_mod_cast hLt_lt
      rw [show ((c : ℝ) + (d N : ℝ) / (N : ℝ))⁻¹ = (N : ℝ) / ((c : ℝ) * (N : ℝ) + (d N : ℝ)) by
        field_simp [hNR.ne']]
      exact div_le_div_of_nonneg_left hNR.le hLt_pos hdiv_lt.le
    · have hLt_geR : (c : ℝ) * (N : ℝ) ≤ (Ultradifferentiable.quotCount L t : ℝ) := by
        exact_mod_cast hLt_ge
      rw [show (c : ℝ)⁻¹ = (N : ℝ) / ((c : ℝ) * (N : ℝ)) by field_simp [hcR.ne', hNR.ne']]
      exact div_le_div_of_nonneg_left hNR.le (mul_pos hcR hNR) hLt_geR
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlo_lim.comp (quotCount_tendsto_atTop hM))
    tendsto_const_nhds (eventually_atTop.mpr ⟨_, fun t ht ↦ (h_sand t ht).1⟩)
    (eventually_atTop.mpr ⟨_, fun t ht ↦ (h_sand t ht).2⟩)

/-- Combined `Lemma \ref{comparisonlemma1}` + `Lemma \ref{comparisonlemma2}`: existential
interlacing implies `OrliczEquivC (assocNFunction M) (assocNFunction L)`. -/
theorem orliczEquivC_of_interlace {M L : ℕ → ℝ} (hM : IsLCWeight M) (hL : IsLCWeight L)
    (hinter : ∃ c j₀ : ℕ, 0 < c ∧ 0 < j₀ ∧ ∃ d : ℕ → ℕ, (∀ j, 0 < d j) ∧
      Tendsto (fun j ↦ (d j : ℝ) / (j : ℝ)) atTop (𝓝 0) ∧
      ∀ j ≥ j₀, Ultradifferentiable.weightQuot M j < Ultradifferentiable.weightQuot M (j + 1) →
        Ultradifferentiable.weightQuot L (c * j) ≤ Ultradifferentiable.weightQuot M j ∧
        Ultradifferentiable.weightQuot M (j + 1) ≤ Ultradifferentiable.weightQuot L (c * j + d j)) :
    OrliczEquivC (assocNFunction M) (assocNFunction L) := by
  obtain ⟨c, j₀, hc, hj₀, hrest⟩ := hinter
  exact (orliczEquivC_of_tendsto_quotCount_div hM hL ⟨(c : ℝ)⁻¹, inv_pos.mpr (Nat.cast_pos.mpr hc),
    tendsto_quotCount_div_of_interlace hM hL hc ⟨j₀, hj₀, hrest⟩⟩).1

/-- Exact `b`-parameterized characterization of quotient-counting ratio convergence
(`Lemma \ref{comparisonlemma3}`). -/
theorem tendsto_quotCount_div_tfae_at {M L : ℕ → ℝ} (hM : IsLCWeight M) (hL : IsLCWeight L)
    (hstrict : StrictMonoOn (Ultradifferentiable.weightQuot M) (Set.Ici 1))
    {b : ℝ} (hb : 0 < b) :
    [Tendsto (fun t ↦ (Ultradifferentiable.quotCount M t : ℝ) /
        (Ultradifferentiable.quotCount L t : ℝ)) atTop (𝓝 b),
      (∃ d : ℕ, ∀ c₁ c₂ : ℝ, 0 < c₁ → c₁ < b → b < c₂ →
        ∃ j₀ : ℕ, 0 < j₀ ∧ ∀ j ≥ j₀,
          Ultradifferentiable.weightQuot L (Nat.ceil ((j : ℝ) / c₂) - d) ≤
            Ultradifferentiable.weightQuot M j ∧
          Ultradifferentiable.weightQuot M j <
            Ultradifferentiable.weightQuot L (Nat.ceil ((j : ℝ) / c₁) + d)),
      (∀ c₁ c₂ : ℝ, 0 < c₁ → c₁ < b → b < c₂ →
        ∃ j₀ : ℕ, 0 < j₀ ∧ ∃ d : ℕ → ℕ, (∀ j, 0 < d j) ∧
          Tendsto (fun j ↦ (d j : ℝ) / (j : ℝ)) atTop (𝓝 0) ∧
          ∀ j ≥ j₀,
            Ultradifferentiable.weightQuot L (Nat.ceil ((j : ℝ) / c₂) - d j) ≤
              Ultradifferentiable.weightQuot M j ∧
            Ultradifferentiable.weightQuot M j <
              Ultradifferentiable.weightQuot L (Nat.ceil ((j : ℝ) / c₁) + d j))].TFAE := by
  tfae_have 1 → 2 := fun hlim ↦ ⟨1, fun c₁ c₂ hc₁ hc₁b hbc₂ ↦ by
    obtain ⟨T, hT⟩ := eventually_atTop.mp ((hlim.eventually (Ioo_mem_nhds hc₁b hbc₂)).and
      ((quotCount_tendsto_atTop hL).eventually_ge_atTop 1))
    obtain ⟨j₀', hj₀'⟩ := tendsto_atTop_atTop.mp hM.tendsto_weightQuot T
    let j₀ := max j₀' 1
    refine ⟨j₀, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _), fun j hj ↦ ?_⟩
    have hj1 : 1 ≤ j := (le_max_right _ _).trans hj
    let t := Ultradifferentiable.weightQuot M j
    obtain ⟨⟨hlo, hhi⟩, hL1⟩ :=
      hT t ((hj₀' j₀ (le_max_left _ _)).trans (hM.weightQuot_mono (le_max_right _ _) hj))
    have hL_pos : (0 : ℝ) < (Ultradifferentiable.quotCount L t : ℝ) := by exact_mod_cast hL1
    have hM_eq : Ultradifferentiable.quotCount M t = j := quotCount_eq_of_mem_Ico hM hj1 le_rfl
      (hstrict hj1 (Set.mem_Ici.mpr (by omega)) (Nat.lt_succ_self j))
    rw [hM_eq] at hlo hhi
    have hc₁_mul : c₁ * (Ultradifferentiable.quotCount L t : ℝ) < (j : ℝ) :=
      (lt_div_iff₀ hL_pos).mp hlo
    have hlt_ceil : Ultradifferentiable.quotCount L t < Nat.ceil ((j : ℝ) / c₁) + 1 := by
      have h1 : (Ultradifferentiable.quotCount L t : ℝ) < (j : ℝ) / c₁ :=
        (lt_div_iff₀' hc₁).mpr hc₁_mul
      have h2 : (Ultradifferentiable.quotCount L t : ℝ) <
          ((Nat.ceil ((j : ℝ) / c₁) + 1 : ℕ) : ℝ) := by
        have := Nat.le_ceil ((j : ℝ) / c₁); push_cast; linarith
      exact_mod_cast h2
    have hc₂_pos : 0 < c₂ := hb.trans hbc₂
    have hc₂_mul : (j : ℝ) < c₂ * (Ultradifferentiable.quotCount L t : ℝ) :=
      (div_lt_iff₀ hL_pos).mp hhi
    have hceil_sub : Nat.ceil ((j : ℝ) / c₂) - 1 < Ultradifferentiable.quotCount L t := by
      have hdiv_lt : (j : ℝ) / c₂ < (Ultradifferentiable.quotCount L t : ℝ) :=
        (div_lt_iff₀' hc₂_pos).mpr hc₂_mul
      have hceil_lt := Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg j) hc₂_pos.le)
      have hsubR : ((Nat.ceil ((j : ℝ) / c₂) - 1 : ℕ) : ℝ) <
          (Ultradifferentiable.quotCount L t : ℝ) := by
        rw [Nat.cast_sub (Nat.ceil_pos.mpr (div_pos (Nat.cast_pos.mpr hj1) hc₂_pos)),
          Nat.cast_one]; linarith
      exact_mod_cast hsubR
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos (Nat.ceil ((j : ℝ) / c₂) - 1) with h0 | hpos
      · rw [h0, weightQuot_zero_of_ne_zero (hL.ne_zero 0)]; exact hM.one_le_weightQuot j
      · exact (hL.1.le_quotCount_iff hL.2 t hpos).mp hceil_sub.le
    · by_contra hnot; push Not at hnot
      have := (hL.1.le_quotCount_iff hL.2 t (by omega)).mpr hnot; omega⟩
  tfae_have 2 → 3 := fun ⟨d, hd⟩ c₁ c₂ hc₁ hc₁b hbc₂ ↦ by
    obtain ⟨j₀, hj₀, hle⟩ := hd c₁ c₂ hc₁ hc₁b hbc₂
    refine ⟨j₀, hj₀, fun _ ↦ max d 1, fun _ ↦ lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _),
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop, fun j hj ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := hle j hj; refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos (Nat.ceil ((j : ℝ) / c₂) - max d 1) with h0 | hpos
      · rw [h0, weightQuot_zero_of_ne_zero (hL.ne_zero 0)]; exact hM.one_le_weightQuot j
      · exact (hL.weightQuot_mono hpos (Nat.sub_le_sub_left (le_max_left d 1) _)).trans hlo
    · exact hhi.trans_le (hL.weightQuot_mono (le_add_of_le_of_nonneg (Nat.ceil_pos.mpr
        (div_pos (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le hj₀ hj)) hc₁)) (Nat.zero_le _))
        (Nat.add_le_add_left (le_max_left d 1) _))
  tfae_have 3 → 1 := fun h3 ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ by
    let c₁ := max (b / 2) (b - ε / 2); let c₂ := b + ε / 2
    have hc₁_pos : 0 < c₁ := lt_of_lt_of_le (half_pos hb) (le_max_left _ _)
    have hc₁_lt : c₁ < b := max_lt (half_lt_self hb) (by linarith)
    have hbc₂ : b < c₂ := by dsimp only [c₂]; linarith
    have hc₂_pos : 0 < c₂ := hb.trans hbc₂
    obtain ⟨j₀, hj₀, d, hd_pos, hd_lim, hle⟩ := h3 c₁ c₂ hc₁_pos hc₁_lt hbc₂
    let loSeq : ℕ → ℝ := fun j ↦ c₁ / (1 + (j : ℝ)⁻¹ +
      c₁ * ((d (j + 1) : ℝ) / ((j + 1 : ℕ) : ℝ)) * (((j + 1 : ℕ) : ℝ) / (j : ℝ)))
    let hiSeq : ℕ → ℝ := fun j ↦ c₂ / (1 - c₂ * ((d j : ℝ) / (j : ℝ)))
    have h_inv_nat : Tendsto (fun j : ℕ ↦ (j : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h_ratio_one : Tendsto (fun j : ℕ ↦ (((j + 1 : ℕ) : ℝ) / (j : ℝ))) atTop (𝓝 1) := by
      refine Tendsto.congr' (f₁ := fun j : ℕ ↦ 1 + (j : ℝ)⁻¹) ?_
        (by simpa using tendsto_const_nhds (x := (1 : ℝ)).add h_inv_nat)
      filter_upwards [eventually_ge_atTop 1] with j hj
      have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); push_cast; field_simp [hj0]
    have hlo_lim : Tendsto loSeq atTop (𝓝 c₁) := by
      have hden := (tendsto_const_nhds (x := (1 : ℝ)).add h_inv_nat).add
        ((tendsto_const_nhds (x := c₁).mul (hd_lim.comp (tendsto_add_atTop_nat 1))).mul
          h_ratio_one)
      have hdiv : Tendsto loSeq atTop (𝓝 (c₁ / (1 + 0 + c₁ * 0 * 1))) :=
        (tendsto_const_nhds (x := c₁)).div hden (by norm_num)
      simpa using hdiv
    have hhi_lim : Tendsto hiSeq atTop (𝓝 c₂) := by
      have hdiv : Tendsto hiSeq atTop (𝓝 (c₂ / (1 - c₂ * 0))) := (tendsto_const_nhds (x := c₂)).div
        (tendsto_const_nhds (x := (1 : ℝ)).sub (tendsto_const_nhds (x := c₂).mul hd_lim))
        (by norm_num)
      simpa using hdiv
    have h_den_pos_lim : Tendsto (fun j : ℕ ↦ 1 / c₂ - (d j : ℝ) / (j : ℝ)) atTop (𝓝 (1 / c₂)) := by
      simpa using tendsto_const_nhds.sub hd_lim
    have hbc₁_eps : b - ε < c₁ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hc₂_eps : c₂ < b + ε := by dsimp only [c₂]; linarith
    obtain ⟨J, hJ⟩ := eventually_atTop.mp ((eventually_ge_atTop j₀).and
      ((hlo_lim.eventually (Ioi_mem_nhds hbc₁_eps)).and
        ((hhi_lim.eventually (Iio_mem_nhds hc₂_eps)).and
          (h_den_pos_lim.eventually (Ioi_mem_nhds (one_div_pos.mpr hc₂_pos))))))
    refine ⟨Ultradifferentiable.weightQuot M (max J j₀), fun t ht ↦ ?_⟩
    obtain ⟨hj_ge_max, hj1, hq_le, hq_lt⟩ :=
      quotCount_mem_Ico hM (le_trans hj₀ (le_max_right J j₀)) ht
    let j := Ultradifferentiable.quotCount M t; have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
    obtain ⟨hj_ge, hlo_lt, hhi_lt, hden_pos⟩ := hJ j ((le_max_left J j₀).trans hj_ge_max)
    have h_lower_L : (j : ℝ) / c₂ - (d j : ℝ) ≤ (Ultradifferentiable.quotCount L t : ℝ) := by
      have hm_le : Nat.ceil ((j : ℝ) / c₂) - d j ≤ Ultradifferentiable.quotCount L t := by
        rcases Nat.eq_zero_or_pos (Nat.ceil ((j : ℝ) / c₂) - d j) with h0 | hpos
        · rw [h0]; exact Nat.zero_le _
        · exact (hL.1.le_quotCount_iff hL.2 t hpos).mpr ((hle j hj_ge).1.trans hq_le)
      have hsub_le : (Nat.ceil ((j : ℝ) / c₂) : ℝ) - (d j : ℝ) ≤
          ((Nat.ceil ((j : ℝ) / c₂) - d j : ℕ) : ℝ) := by
        by_cases hnat : d j ≤ Nat.ceil ((j : ℝ) / c₂)
        · rw [Nat.cast_sub hnat]
        · push Not at hnat
          have h1' : (Nat.ceil ((j : ℝ) / c₂) : ℝ) < (d j : ℝ) := by exact_mod_cast hnat
          linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil ((j : ℝ) / c₂) - d j)]
      exact ((sub_le_sub_right (Nat.le_ceil _) _).trans hsub_le).trans (Nat.cast_le.mpr hm_le)
    have h_upper_L : (Ultradifferentiable.quotCount L t : ℝ) <
        ((j + 1 : ℕ) : ℝ) / c₁ + (d (j + 1) : ℝ) := by
      have hm_pos : 1 ≤ Nat.ceil (((j + 1 : ℕ) : ℝ) / c₁) + d (j + 1) :=
        (Nat.le_add_left 1 _).trans (Nat.add_le_add_left (hd_pos (j + 1)) _)
      have hlt_L := quotCount_lt_of_lt_weightQuot hL hm_pos
        (hq_lt.trans (hle (j + 1) (hj_ge.trans (Nat.le_succ j))).2)
      have hceil_lt := Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg (j + 1)) hc₁_pos.le)
      have hcast := (Nat.cast_le (α := ℝ)).mpr (Nat.le_sub_one_of_lt hlt_L)
      rw [Nat.cast_sub hm_pos, Nat.cast_add, Nat.cast_one] at hcast; linarith
    have hpos_lo : 0 < (j : ℝ) / c₂ - (d j : ℝ) := by
      have hmul : 0 < (j : ℝ) * (1 / c₂ - (d j : ℝ) / (j : ℝ)) := mul_pos hjR hden_pos
      have heq : (j : ℝ) * (1 / c₂ - (d j : ℝ) / (j : ℝ)) = (j : ℝ) / c₂ - (d j : ℝ) := by
        field_simp [hjR.ne', hc₂_pos.ne']
      linarith
    have h_lo_ratio : loSeq j ≤ (j : ℝ) / (Ultradifferentiable.quotCount L t : ℝ) := by
      have heq : loSeq j = (j : ℝ) / (((j + 1 : ℕ) : ℝ) / c₁ + (d (j + 1) : ℝ)) := by
        dsimp only [loSeq]; have hj10 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hjR.ne', hc₁_pos.ne', hj10]
      exact heq ▸ div_le_div_of_nonneg_left hjR.le (by linarith) h_upper_L.le
    have h_hi_ratio : (j : ℝ) / (Ultradifferentiable.quotCount L t : ℝ) ≤ hiSeq j := by
      have heq : hiSeq j = (j : ℝ) / ((j : ℝ) / c₂ - (d j : ℝ)) := by
        dsimp only [hiSeq]; field_simp [hjR.ne', hc₂_pos.ne']
      exact (div_le_div_of_nonneg_left hjR.le hpos_lo h_lower_L).trans_eq heq.symm
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  tfae_finish

/-- Three-way characterization of `∃ b > 0, quotCount M t / quotCount L t → b`
(`Lemma \ref{comparisonlemma3}`, `\eqref{comparisonlemma3equ}`, `\eqref{comparisonlemma3equ0}`).
-/
theorem tendsto_quotCount_div_tfae {M L : ℕ → ℝ} (hM : IsLCWeight M) (hL : IsLCWeight L)
    (hstrict : StrictMonoOn (Ultradifferentiable.weightQuot M) (Set.Ici 1)) :
    [(∃ b > (0 : ℝ), Tendsto (fun t ↦ (Ultradifferentiable.quotCount M t : ℝ) /
        (Ultradifferentiable.quotCount L t : ℝ)) atTop (𝓝 b)),
      (∃ b > (0 : ℝ), ∃ d : ℕ, ∀ c₁ c₂ : ℝ, 0 < c₁ → c₁ < b → b < c₂ →
        ∃ j₀ : ℕ, 0 < j₀ ∧ ∀ j ≥ j₀,
          Ultradifferentiable.weightQuot L (Nat.ceil ((j : ℝ) / c₂) - d) ≤
            Ultradifferentiable.weightQuot M j ∧
          Ultradifferentiable.weightQuot M j <
            Ultradifferentiable.weightQuot L (Nat.ceil ((j : ℝ) / c₁) + d)),
      (∃ b > (0 : ℝ), ∀ c₁ c₂ : ℝ, 0 < c₁ → c₁ < b → b < c₂ →
        ∃ j₀ : ℕ, 0 < j₀ ∧ ∃ d : ℕ → ℕ, (∀ j, 0 < d j) ∧
          Tendsto (fun j ↦ (d j : ℝ) / (j : ℝ)) atTop (𝓝 0) ∧
          ∀ j ≥ j₀,
            Ultradifferentiable.weightQuot L (Nat.ceil ((j : ℝ) / c₂) - d j) ≤
              Ultradifferentiable.weightQuot M j ∧
            Ultradifferentiable.weightQuot M j <
              Ultradifferentiable.weightQuot L (Nat.ceil ((j : ℝ) / c₁) + d j))].TFAE := by
  tfae_have 1 → 2 := fun ⟨b, hb, h1⟩ ↦
    ⟨b, hb, ((tendsto_quotCount_div_tfae_at hM hL hstrict hb).out 1 2).mp h1⟩
  tfae_have 2 → 3 := fun ⟨b, hb, h2⟩ ↦
    ⟨b, hb, ((tendsto_quotCount_div_tfae_at hM hL hstrict hb).out 2 3).mp h2⟩
  tfae_have 3 → 1 := fun ⟨b, hb, h3⟩ ↦
    ⟨b, hb, ((tendsto_quotCount_div_tfae_at hM hL hstrict hb).out 3 1).mp h3⟩
  tfae_finish

end SufficiencySection

end

end Papers.arxiv_2301_11594
