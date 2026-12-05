module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Fleischhacker, Kasper Green Larsen,
   Maciej Obremski, Mark Simkin, "Invertible Bloom Lookup Tables with Less Memory and
   Randomness", arXiv:2306.07583, https://arxiv.org/abs/2306.07583, DOI:
   https://doi.org/10.4230/LIPIcs.ESA.2024.54. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.KWiseIndependent
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2306_07583.BasicIBLT
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2306_07583.UniqueHashing

/-!
# Stacked IBLT Parameter Schedule, Space Bound, and Correctness (Section 4.1, Theorem 1)

This module formalizes the concrete Stacked IBLT level schedule, space bound, and decoding
correctness proof for Theorem 1 (`thm:mainiblt`, `main.tex:158-160, 415-460`) of Fleischhacker,
Larsen, Obremski, and Simkin (`arXiv:2306.07583`).

## Main definitions

* `Papers.arxiv_2306_07583.stackedColConst`, `stackedTauConst`: explicit universal constants
  (`2 ^ 16` and `2 ^ 18`) for the Stacked IBLT level dimensions.
* `Papers.arxiv_2306_07583.stackedConfig`: unified power-of-two Stacked IBLT level schedule
  handling both `n ≥ τ` (single-row levels `R_i` followed by multi-row groups `G_i`) and `n < τ`
  (multi-row groups starting at `G_{lg(τ/n)}`).
* `Papers.arxiv_2306_07583.stackedIndependence`: required hash independence order
  `⌈log₂(log₂(n) / δ)⌉`.
* `Papers.arxiv_2306_07583.StackedSeed`, `evalStackedHash`: independent per-row seed product
  space and hash evaluation map.

## Main results

* `Papers.arxiv_2306_07583.stackedConfig_totalCells_le`: space bound
  `totalCells ≤ C_space * (n + log₂(1/δ) * log₂(log₂(1/δ)))`.
* `Papers.arxiv_2306_07583.stackedIndependence_le`: independence bound
  `stackedIndependence n δ ≤ 2 * log₂(log₂(n) / δ)`.
* `Papers.arxiv_2306_07583.remSet_empty_prob_ge`: peeling all elements of any key-unique set `R`
  with `#R ≤ n` succeeds with probability at least `1 - δ`.
* `Papers.arxiv_2306_07583.stackedIBLT_main` (**Theorem 1**, `thm:mainiblt`): full correctness,
  space bound, and `O(log₂(log₂(n) / δ))`-wise independence guarantee for the Stacked IBLT.
-/

public section

namespace Papers.arxiv_2306_07583

open Finset Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators

/-- Universal column-oversampling constant `C = 2 ^ 16 > 4 * e * 2 ^ 12`. -/
def stackedColConst : ℕ := 2 ^ 16

/-- Universal threshold constant `C_0 = 2 ^ 18 = 4 * C` defining `τ ≥ C_0 * log₂(1 / δ)`. -/
def stackedTauConst : ℕ := 2 ^ 18

/-- Universal constant in the Stacked IBLT cell-count bound
`O(n + log₂(1/δ) * log₂(log₂(1/δ)))`. -/
def stackedSpaceConst : ℕ := 88 * stackedColConst * stackedTauConst

/-- `stackedSpaceConst` is at least `1`. -/
theorem one_le_stackedSpaceConst : 1 ≤ stackedSpaceConst := by
  simp [stackedSpaceConst, stackedColConst, stackedTauConst]

/-- Exponent `m_n = ⌈log₂ n⌉` rounding threshold `n` up to a power of two `2 ^ m_n`. -/
def stackedExpN (n : ℕ) : ℕ := Nat.clog 2 n

/-- Exponent `m_τ = ⌈log₂ ⌈C_0 * log₂(1/δ)⌉⌉` rounding `τ` up to a power of two `2 ^ m_τ`. -/
noncomputable def stackedExpTau (δ : ℝ) : ℕ :=
  Nat.clog 2 (Nat.ceil ((stackedTauConst : ℝ) * Real.logb 2 (1 / δ)))

/-- Required hash independence `⌈log₂(log₂(n) / δ)⌉` for each row of the Stacked IBLT. -/
noncomputable def stackedIndependence (n : ℕ) (δ : ℝ) : ℕ :=
  Nat.ceil (Real.logb 2 (Real.logb 2 (n : ℝ) / δ))

/-- Unified Stacked IBLT level schedule (`main.tex:419-422`):
has `m_n + 1` levels (`t : Fin (m_n + 1)`), where level `t` handles remaining-set capacity
`2 ^ (m_n - t)`:
- single row with `C * 2 ^ (m_n - t)` columns while `2 ^ (m_n - t) > 2 ^ m_τ`,
- `2 ^ (m_τ - (m_n - t))` rows with `C * 2 ^ (m_n - t)` cols once `2 ^ (m_n - t) ≤ 2 ^ m_τ`. -/
noncomputable def stackedConfig (n : ℕ) (δ : ℝ) : StackedConfig where
  numLevels := stackedExpN n + 1
  rows := fun t =>
    if stackedExpTau δ < stackedExpN n - t.1 then 1
    else 2 ^ (stackedExpTau δ - (stackedExpN n - t.1))
  cols := fun t => stackedColConst * 2 ^ (stackedExpN n - t.1)

/-- Every level of `stackedConfig n δ` has strictly positive column count. -/
theorem stackedConfig_cols_pos (n : ℕ) (δ : ℝ) (t : Fin (stackedConfig n δ).numLevels) :
    0 < (stackedConfig n δ).cols t := by
  simp only [stackedConfig, stackedColConst]
  positivity

/-- Independent per-row seed product space for a Stacked IBLT. -/
abbrev StackedSeed (cfg : StackedConfig)
    (Seed : ∀ t : Fin cfg.numLevels, Fin (cfg.rows t) → Type*) :=
  ∀ t : Fin cfg.numLevels, ∀ r : Fin (cfg.rows t), Seed t r

/-- Realize a `StackedHash K cfg` from a family of per-row hash functions and a joint seed. -/
def evalStackedHash {K : Type*} {cfg : StackedConfig}
    {Seed : ∀ t : Fin cfg.numLevels, Fin (cfg.rows t) → Type*}
    (H : ∀ t : Fin cfg.numLevels, ∀ r : Fin (cfg.rows t), Seed t r → K → Fin (cfg.cols t))
    (ω : StackedSeed cfg Seed) : StackedHash K cfg :=
  fun t r k => H t r (ω t r) k

/-! ### Space and Independence Bounds -/

private lemma two_pow_expN_bounds {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ stackedExpN n ∧ n ≤ 2 ^ stackedExpN n ∧ 2 ^ stackedExpN n < 2 * n := by
  have h1 : 1 ≤ stackedExpN n := by
    unfold stackedExpN
    have : 0 < Nat.clog 2 n := Nat.clog_pos one_lt_two (by omega)
    omega
  have h2 : n ≤ 2 ^ stackedExpN n := Nat.le_pow_clog one_lt_two n
  have h3 : 2 ^ stackedExpN n < 2 * n := by
    have hlt : 2 ^ (stackedExpN n - 1) < n :=
      Nat.pow_pred_clog_lt_self 2 (by omega : 1 < n)
    have hpow : 2 ^ stackedExpN n = 2 * 2 ^ (stackedExpN n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel h1, pow_succ']
    omega
  exact ⟨h1, h2, h3⟩

private lemma expN_le_two_mul_logb {n : ℕ} (hn : 2 ≤ n) :
    (stackedExpN n : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := by
  obtain ⟨h1, _, hlt⟩ := two_pow_expN_bounds hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hn_pos, Real.rpow_one]
    exact_mod_cast hn
  have hpow_lt : ((2 : ℝ) ^ (stackedExpN n - 1 : ℕ)) < (n : ℝ) := by
    have : 2 ^ (stackedExpN n - 1) < n :=
      Nat.pow_pred_clog_lt_self 2 (by omega : 1 < n)
    exact_mod_cast this
  have hsub_lt : ((stackedExpN n - 1 : ℕ) : ℝ) < Real.logb 2 (n : ℝ) := by
    rw [Real.lt_logb_iff_rpow_lt one_lt_two hn_pos, Real.rpow_natCast]
    exact hpow_lt
  rw [Nat.cast_sub h1, Nat.cast_one] at hsub_lt
  linarith

private lemma expTau_bounds {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    let x := Real.logb 2 (1 / δ)
    2 ≤ x ∧
    (stackedTauConst : ℝ) * x ≤ (2 : ℝ) ^ stackedExpTau δ ∧
    ((2 : ℝ) ^ stackedExpTau δ) ≤ 4 * (stackedTauConst : ℝ) * x ∧
    1 ≤ stackedExpTau δ ∧
    (stackedExpTau δ : ℝ) ≤ 20 + Real.logb 2 x := by
  intro x
  have hinv_ge4 : (4 : ℝ) ≤ 1 / δ := by
    rw [le_div_iff₀ hδ0]; linarith
  have hx2 : 2 ≤ x := by
    dsimp only [x]
    rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity)]
    norm_num
    simpa [one_div] using hinv_ge4
  set M : ℕ := Nat.ceil ((stackedTauConst : ℝ) * x)
  have hM_ge : (stackedTauConst : ℝ) * x ≤ (M : ℝ) := Nat.le_ceil _
  have hM_lt : (M : ℝ) < (stackedTauConst : ℝ) * x + 1 := Nat.ceil_lt_add_one (by positivity)
  have hM_ge2 : 2 ≤ M := by
    have : (2 : ℝ) ≤ (M : ℝ) := by
      have htc : (2 : ℝ) ≤ (stackedTauConst : ℝ) := by
        norm_num [stackedTauConst]
      nlinarith
    exact_mod_cast this
  have hm1 : 1 ≤ stackedExpTau δ := by
    change 0 < Nat.clog 2 M
    exact Nat.clog_pos one_lt_two (by omega)
  have hpow_ge : (M : ℝ) ≤ (2 : ℝ) ^ stackedExpTau δ := by
    exact_mod_cast Nat.le_pow_clog one_lt_two M
  have hpow_pred : ((2 : ℝ) ^ (stackedExpTau δ - 1 : ℕ)) < (M : ℝ) := by
    exact_mod_cast Nat.pow_pred_clog_lt_self 2 (by omega : 1 < M)
  have hpow_le : (2 : ℝ) ^ stackedExpTau δ ≤ 4 * (stackedTauConst : ℝ) * x := by
    have h2 : (2 : ℝ) ^ stackedExpTau δ = 2 * (2 : ℝ) ^ (stackedExpTau δ - 1 : ℕ) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ']
    have htc1 : (1 : ℝ) ≤ (stackedTauConst : ℝ) := by norm_num [stackedTauConst]
    nlinarith only [h2, hpow_pred, hM_lt, htc1, hx2]
  have hm_le : (stackedExpTau δ : ℝ) ≤ 20 + Real.logb 2 x := by
    have hM_le2 : (M : ℝ) ≤ (2 : ℝ) ^ (19 : ℕ) * x := by
      have htc : (stackedTauConst : ℝ) = (2 : ℝ) ^ (18 : ℕ) := by norm_num [stackedTauConst]
      rw [htc] at hM_lt
      nlinarith
    have hpred_lt : ((2 : ℝ) ^ (stackedExpTau δ - 1 : ℕ)) < (2 : ℝ) ^ (19 : ℕ) * x :=
      hpow_pred.trans_le hM_le2
    have hlog_lt : ((stackedExpTau δ - 1 : ℕ) : ℝ) < Real.logb 2 ((2 : ℝ) ^ (19 : ℕ) * x) := by
      rw [Real.lt_logb_iff_rpow_lt one_lt_two (by positivity), Real.rpow_natCast]
      exact hpred_lt
    have hlog_mul : Real.logb 2 ((2 : ℝ) ^ (19 : ℕ) * x) = 19 + Real.logb 2 x := by
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
        Real.logb_self_eq_one one_lt_two, mul_one]
      norm_num
    rw [hlog_mul, Nat.cast_sub hm1, Nat.cast_one] at hlog_lt
    linarith
  exact ⟨hx2, hM_ge.trans hpow_ge, hpow_le, hm1, hm_le⟩

/-- **Space bound for the Stacked IBLT (`thm:mainiblt`, `main.tex:421`)**:
for any `n ≥ 2` and `0 < δ ≤ 1/4`, the total number of cells is at most
`stackedSpaceConst * (n + log₂(1/δ) * log₂(log₂(1/δ)))`. -/
theorem stackedConfig_totalCells_le {n : ℕ} {δ : ℝ} (hn : 2 ≤ n) (hδ0 : 0 < δ)
    (hδ4 : δ ≤ 1 / 4) :
    ((stackedConfig n δ).totalCells : ℝ) ≤
      (stackedSpaceConst : ℝ) *
        ((n : ℝ) + Real.logb 2 (1 / δ) * Real.logb 2 (Real.logb 2 (1 / δ))) := by
  classical
  set cfg := stackedConfig n δ
  set m_n := stackedExpN n
  set m_tau := stackedExpTau δ
  set x := Real.logb 2 (1 / δ)
  obtain ⟨_, _, h2mn_lt⟩ := two_pow_expN_bounds hn
  obtain ⟨hx2, _, htau_le, _, hmtau_le⟩ := expTau_bounds hδ0 hδ4
  have hlglg_ge1 : (1 : ℝ) ≤ Real.logb 2 x := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity), Real.rpow_one]
    exact hx2
  -- Split `totalCells` into single-row (`m_tau < m_n - t`) and multi-row (`m_n - t ≤ m_tau`).
  let S_single : Finset (Fin cfg.numLevels) :=
    Finset.univ.filter fun t => m_tau < m_n - t.1
  let S_multi : Finset (Fin cfg.numLevels) :=
    Finset.univ.filter fun t => ¬ m_tau < m_n - t.1
  have hsplit : cfg.totalCells =
      (∑ t ∈ S_single, cfg.rows t * cfg.cols t) +
      (∑ t ∈ S_multi, cfg.rows t * cfg.cols t) := by
    rw [StackedConfig.totalCells_eq,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin cfg.numLevels =>
        m_tau < m_n - t.1)]
  -- Bound single-row levels: `∑ 1 * (C * 2^(m_n - t)) ≤ C * 2^(m_n + 1) ≤ 4 * C * n`.
  have hsingle_le : (∑ t ∈ S_single, cfg.rows t * cfg.cols t) ≤ 4 * stackedColConst * n := by
    have hterm : ∀ t ∈ S_single,
        cfg.rows t * cfg.cols t = stackedColConst * 2 ^ (m_n - t.1) := by
      intro t ht
      have hlt : m_tau < m_n - t.1 := (Finset.mem_filter.mp ht).2
      simp [cfg, stackedConfig, m_n, m_tau, hlt]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hsum_pow : ∑ t ∈ S_single, 2 ^ (m_n - t.1) ≤ ∑ d ∈ Finset.range (m_n + 1), 2 ^ d := by
      have himg : S_single.image (fun t : Fin cfg.numLevels => m_n - t.1) ⊆
          Finset.range (m_n + 1) := by
        intro d hd
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hd
        simp only [mem_range]; omega
      have hinj : Set.InjOn (fun t : Fin cfg.numLevels => m_n - t.1) S_single := by
        intro t₁ _ t₂ _ hEq
        dsimp only at hEq
        have h1 : t₁.1 ≤ m_n := Nat.lt_succ_iff.mp t₁.2
        have h2 : t₂.1 ≤ m_n := Nat.lt_succ_iff.mp t₂.2
        exact Fin.ext (by omega)
      calc ∑ t ∈ S_single, 2 ^ (m_n - t.1)
          = ∑ d ∈ S_single.image (fun t : Fin cfg.numLevels => m_n - t.1), 2 ^ d :=
            (Finset.sum_image (fun a ha b hb h => hinj ha hb h)).symm
        _ ≤ ∑ d ∈ Finset.range (m_n + 1), 2 ^ d :=
            Finset.sum_le_sum_of_subset himg
    have hgeom : ∑ d ∈ Finset.range (m_n + 1), 2 ^ d < 2 ^ (m_n + 1) := by
      have : ∀ k : ℕ, ∑ d ∈ Finset.range k, 2 ^ d + 1 = 2 ^ k := by
        intro k; induction k with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, pow_succ']; omega
      have := this (m_n + 1)
      omega
    have h2 : 2 ^ (m_n + 1) = 2 * 2 ^ m_n := pow_succ' 2 m_n
    calc stackedColConst * ∑ t ∈ S_single, 2 ^ (m_n - t.1)
        ≤ stackedColConst * (2 ^ (m_n + 1)) := Nat.mul_le_mul_left _ (hsum_pow.trans hgeom.le)
      _ = stackedColConst * (2 * 2 ^ m_n) := by rw [h2]
      _ ≤ stackedColConst * (2 * (2 * n)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 h2mn_lt.le)
      _ = 4 * stackedColConst * n := by ring
  -- Bound multi-row levels: each has `C * 2^m_tau` cells, and `#S_multi ≤ m_tau + 1`.
  have hmulti_le :
      ((∑ t ∈ S_multi, cfg.rows t * cfg.cols t : ℕ) : ℝ) ≤
        88 * (stackedColConst : ℝ) * (stackedTauConst : ℝ) * (x * Real.logb 2 x) := by
    have hterm : ∀ t ∈ S_multi, cfg.rows t * cfg.cols t = stackedColConst * 2 ^ m_tau := by
      intro t ht
      have hle : m_n - t.1 ≤ m_tau := not_lt.mp (Finset.mem_filter.mp ht).2
      have hnot : ¬ m_tau < m_n - t.1 := not_lt.mpr hle
      simp only [cfg, stackedConfig, m_n, m_tau, hnot, ↓reduceIte]
      rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel hle]
    have hcard_multi : S_multi.card ≤ m_tau + 1 := by
      have himg : S_multi.image (fun t : Fin cfg.numLevels => m_n - t.1) ⊆
          Finset.range (m_tau + 1) := by
        intro d hd
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hd
        have hle : m_n - t.1 ≤ m_tau := not_lt.mp (Finset.mem_filter.mp ht).2
        simp only [mem_range]; omega
      have hinj : Set.InjOn (fun t : Fin cfg.numLevels => m_n - t.1) S_multi := by
        intro t₁ _ t₂ _ hEq
        dsimp only at hEq
        have h1 : t₁.1 ≤ m_n := Nat.lt_succ_iff.mp t₁.2
        have h2 : t₂.1 ≤ m_n := Nat.lt_succ_iff.mp t₂.2
        exact Fin.ext (by omega)
      calc S_multi.card
          = (S_multi.image (fun t : Fin cfg.numLevels => m_n - t.1)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (m_tau + 1)).card := Finset.card_le_card himg
        _ = m_tau + 1 := Finset.card_range _
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    have hcard_r : (S_multi.card : ℝ) ≤ 22 * Real.logb 2 x := by
      have hc : (S_multi.card : ℝ) ≤ (m_tau : ℝ) + 1 := by exact_mod_cast hcard_multi
      linarith
    calc (S_multi.card : ℝ) * ((stackedColConst : ℝ) * (2 : ℝ) ^ m_tau)
        ≤ (22 * Real.logb 2 x) * ((stackedColConst : ℝ) * (4 * (stackedTauConst : ℝ) * x)) := by
          gcongr
      _ = 88 * (stackedColConst : ℝ) * (stackedTauConst : ℝ) * (x * Real.logb 2 x) := by ring
  rw [hsplit, Nat.cast_add]
  have hs_r : ((∑ t ∈ S_single, cfg.rows t * cfg.cols t : ℕ) : ℝ) ≤
      4 * (stackedColConst : ℝ) * (n : ℝ) := by exact_mod_cast hsingle_le
  have hsc : (stackedSpaceConst : ℝ) = 88 * (stackedColConst : ℝ) * (stackedTauConst : ℝ) := by
    simp [stackedSpaceConst]
  have h4_le : 4 * (stackedColConst : ℝ) ≤ (stackedSpaceConst : ℝ) := by
    rw [hsc]
    have h1 : (1 : ℝ) ≤ (stackedTauConst : ℝ) := by norm_num [stackedTauConst]
    have h2 : (0 : ℝ) ≤ (stackedColConst : ℝ) := by positivity
    nlinarith
  rw [hsc] at h4_le ⊢
  nlinarith

/-- **Independence bound for the Stacked IBLT (`thm:mainiblt`, `main.tex:159, 426`)**:
for `n ≥ 2` and `0 < δ ≤ 1/4`, `stackedIndependence n δ ≤ 2 * log₂(log₂(n) / δ)`. -/
theorem stackedIndependence_le {n : ℕ} {δ : ℝ} (hn : 2 ≤ n) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    (stackedIndependence n δ : ℝ) ≤ 2 * Real.logb 2 (Real.logb 2 (n : ℝ) / δ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hn_pos, Real.rpow_one]
    exact_mod_cast hn
  have harg_ge4 : (4 : ℝ) ≤ Real.logb 2 (n : ℝ) / δ := by
    rw [le_div_iff₀ hδ0]; linarith
  have hlog_ge2 : (2 : ℝ) ≤ Real.logb 2 (Real.logb 2 (n : ℝ) / δ) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity)]
    norm_num; exact harg_ge4
  have hlt := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ Real.logb 2 (Real.logb 2 (n : ℝ) / δ))
  unfold stackedIndependence
  linarith

/-! ### Probabilistic Peeling Analysis (Theorem 1 Proof Core) -/

/-- Helper: bridge `collidingInRow` on a key-unique `Finset (K × V)` to `collidingCount` on
`Fin #R`. -/
private lemma card_collidingInRow_eq_collidingCount {K V : Type*} [DecidableEq K] [DecidableEq V]
    {γ : ℕ} {R : Finset (K × V)} (huniq : UniqueKeys R) :
    ∃ x : Fin R.card → K, Function.Injective x ∧
      (∀ (f : K → Fin γ), (collidingInRow f R).card = collidingCount x f) := by
  let e : Fin R.card ≃ R := R.equivFin.symm
  refine ⟨fun i => (e i).1.1, ?_, ?_⟩
  · intro i j hEq
    exact e.injective (Subtype.ext (huniq.eq_of_fst_eq (e i).2 (e j).2 hEq))
  · intro f
    rw [collidingCount_eq]
    refine Finset.card_bij (fun p hp => e.symm ⟨p, ((mem_collidingInRow_iff f R p).mp hp).1⟩)
      ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpR, q, hqR, hqp, hfq⟩ := (mem_collidingInRow_iff f R p).mp hp
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨e.symm ⟨q, hqR⟩, fun h => hqp (congrArg Subtype.val (e.symm.injective h)), ?_⟩
      simpa using hfq.symm
    · intro p₁ hp₁ p₂ hp₂ hEq
      have h := e.symm.injective hEq
      exact congrArg Subtype.val h
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      obtain ⟨j, hji, hfj⟩ := hi
      refine ⟨(e i).1, ?_, by simp⟩
      rw [mem_collidingInRow_iff]
      exact ⟨(e i).2, (e j).1, (e j).2, fun h => hji (e.injective (Subtype.ext h)), hfj.symm⟩

/-- Per-level failure bound for a single row hash `H_r : Seed → K → Fin γ` applied to a fixed
key-unique set `R` with `#R ≤ cap`. -/
private lemma row_fail_dens_le_of_kWise {ι K V : Type*} [Fintype ι] [DecidableEq K] [DecidableEq V]
    {γ cap k : ℕ} (hcap : 1 ≤ cap) (hγ : stackedColConst * cap ≤ γ)
    {R : Finset (K × V)} (huniq : UniqueKeys R) (hR : R.card ≤ cap)
    {H_r : ι → K → Fin γ} (hh : IsKWiseIndependentHash (2 * k) H_r) :
    (Finset.dens {s : ι | cap < 2 * (collidingInRow (H_r s) R).card} : ℝ) ≤
      4 * ((2 : ℝ) ^ (-12 : ℤ)) ^ (min (k : ℝ) ((cap : ℝ) / (stackedColConst : ℝ))) := by
  classical
  obtain ⟨x, hx, hcard⟩ := card_collidingInRow_eq_collidingCount (γ := γ) huniq
  have hset :
      (Finset.univ.filter fun s : ι => cap < 2 * (collidingInRow (H_r s) R).card) =
      (Finset.univ.filter fun s : ι => (cap : ℝ) < 2 * (collidingCount x (H_r s) : ℝ)) := by
    ext s
    simp only [mem_filter, mem_univ, true_and, hcard]
    exact_mod_cast Iff.rfl
  rw [hset]
  have hC_ge : 4 * Real.exp 1 ≤ (stackedColConst : ℝ) := by
    have he3 := Real.exp_one_lt_three
    norm_num [stackedColConst]; linarith
  have hY : (stackedColConst : ℝ) * (cap : ℝ) ≤ (Fintype.card (Fin γ) : ℝ) := by
    rw [Fintype.card_fin]; exact_mod_cast hγ
  have hcap_pos : (0 : ℝ) < (cap : ℝ) := by exact_mod_cast hcap
  have htail := uniqueHashing_tail_bound hcap_pos (by exact_mod_cast hR) hC_ge hY hx hh
  refine htail.trans ?_
  have hbase : 4 * Real.exp 1 / (stackedColConst : ℝ) ≤ (2 : ℝ) ^ (-12 : ℤ) := by
    have he3 := Real.exp_one_lt_three
    norm_num [stackedColConst]
    linarith
  have hexp_nn : 0 ≤ min (k : ℝ) ((cap : ℝ) / (stackedColConst : ℝ)) := by
    exact le_min (Nat.cast_nonneg k) (by positivity)
  have hpow : (4 * Real.exp 1 / (stackedColConst : ℝ)) ^
        (min (k : ℝ) ((cap : ℝ) / (stackedColConst : ℝ))) ≤
      ((2 : ℝ) ^ (-12 : ℤ)) ^ (min (k : ℝ) ((cap : ℝ) / (stackedColConst : ℝ))) :=
    Real.rpow_le_rpow (by positivity) hbase hexp_nn
  linarith

/-- Per-level failure bound for a single row hash via pairwise Markov (`≤ 1 / 2`). -/
private lemma row_fail_dens_le_half_of_pairwise {ι K V : Type*} [Fintype ι] [DecidableEq K]
    [DecidableEq V] {γ cap : ℕ} (hcap : 1 ≤ cap) (hγ : stackedColConst * cap ≤ γ)
    {R : Finset (K × V)} (huniq : UniqueKeys R) (hR : R.card ≤ cap)
    {H_r : ι → K → Fin γ} (hh : IsKWiseIndependentHash 2 H_r) :
    (Finset.dens {s : ι | cap < 2 * (collidingInRow (H_r s) R).card} : ℝ) ≤ 1 / 2 := by
  classical
  obtain ⟨x, hx, hcard⟩ := card_collidingInRow_eq_collidingCount (γ := γ) huniq
  have hset :
      (Finset.univ.filter fun s : ι => cap < 2 * (collidingInRow (H_r s) R).card) =
      (Finset.univ.filter fun s : ι => (cap : ℝ) < 2 * (collidingCount x (H_r s) : ℝ)) := by
    ext s
    simp only [mem_filter, mem_univ, true_and, hcard]
    exact_mod_cast Iff.rfl
  rw [hset]
  have hC_pos : (0 : ℝ) < (stackedColConst : ℝ) := by norm_num [stackedColConst]
  have hY : (stackedColConst : ℝ) * (cap : ℝ) ≤ (Fintype.card (Fin γ) : ℝ) := by
    rw [Fintype.card_fin]; exact_mod_cast hγ
  have hpw := dens_colliding_gt_half_le_of_pairwise (by exact_mod_cast hcap)
    (by exact_mod_cast hR) hC_pos hY hx hh
  refine hpw.trans ?_
  norm_num [stackedColConst]

/-- Product-density bound for independent rows of a single basic IBLT level:
the probability that `2 * #(collidingInBasic h R) > cap` is at most the product over all rows `r`
of the per-row collision failure probabilities. -/
private lemma level_fail_dens_le_prod {K V : Type*} [DecidableEq K] [DecidableEq V]
    {ρ γ cap : ℕ} {RowSeed : Fin ρ → Type*} [∀ r, Fintype (RowSeed r)]
    (H : ∀ r : Fin ρ, RowSeed r → K → Fin γ) (R : Finset (K × V)) :
    (Finset.dens {ω : ∀ r : Fin ρ, RowSeed r |
      cap < 2 * (collidingInBasic (fun r k => H r (ω r) k) R).card} : ℝ) ≤
    ∏ r : Fin ρ, (Finset.dens {s : RowSeed r |
      cap < 2 * (collidingInRow (H r s) R).card} : ℝ) := by
  classical
  let badRow (r : Fin ρ) : Finset (RowSeed r) :=
    Finset.univ.filter fun s => cap < 2 * (collidingInRow (H r s) R).card
  have hsub :
      (Finset.univ.filter fun ω : ∀ r : Fin ρ, RowSeed r =>
        cap < 2 * (collidingInBasic (fun r k => H r (ω r) k) R).card) ⊆
      Fintype.piFinset badRow := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω
    simp only [Fintype.mem_piFinset, badRow, mem_filter, mem_univ, true_and]
    intro r
    have hle : (collidingInBasic (fun r' k => H r' (ω r') k) R).card ≤
        (collidingInRow (H r (ω r)) R).card :=
      Finset.card_le_card (collidingInBasic_subset_collidingInRow (fun r' => H r' (ω r')) R r)
    omega
  have hdens_le :
      (Finset.dens {ω : ∀ r : Fin ρ, RowSeed r |
        cap < 2 * (collidingInBasic (fun r k => H r (ω r) k) R).card} : ℝ) ≤
      (Finset.dens (Fintype.piFinset badRow) : ℝ) :=
    NNRat.cast_le.mpr (Finset.dens_le_dens hsub)
  refine hdens_le.trans_eq ?_
  simp only [Finset.nnratCast_dens, Fintype.card_piFinset,
    Fintype.card_pi, Nat.cast_prod, Finset.prod_div_distrib]
  rfl

/-- Elementary telescoping sum bound: `∑ d ∈ Icc 1 L, (1 / d^2 : ℝ) ≤ 2`. -/
private lemma sum_inv_sq_le_two (L : ℕ) :
    ∑ d ∈ Finset.Icc 1 L, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rcases Nat.eq_zero_or_pos L with rfl | hLpos
    · norm_num
    · have hsplit : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      -- Better: prove the sharper telescoping bound `∑ d ∈ Icc 1 L, 1/d^2 ≤ 2 - 1/L` for `L ≥ 1`!
      have hsharp : ∀ m : ℕ, 1 ≤ m →
          ∑ d ∈ Finset.Icc 1 m, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 2 - 1 / (m : ℝ) := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ihm =>
          rcases Nat.eq_zero_or_pos m with rfl | hmpos
          · norm_num
          · have hs : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
              ext x; simp only [mem_Icc, mem_insert]; omega
            rw [hs, Finset.sum_insert (by simp)]
            have hprev := ihm hmpos
            have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
            have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤
                1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
              have hdiff : 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) =
                  1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
                push_cast; field_simp [hm_pos.ne']; ring
              rw [hdiff]
              refine one_div_le_one_div_of_le (by positivity) ?_
              push_cast; nlinarith
            linarith
      have h := hsharp (L + 1) (by omega)
      have hpos : (0 : ℝ) < 1 / ((L + 1 : ℕ) : ℝ) := by positivity
      linarith

/-- Elementary inequality: for all real `x ≥ 2`, `2 * (20 + x) ≤ (2 : ℝ) ^ (3 * x)`. -/
private lemma two_mul_twenty_add_le_rpow_three {x : ℝ} (hx : 2 ≤ x) :
    2 * (20 + x) ≤ (2 : ℝ) ^ (3 * x) := by
  have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.exp_one_lt_three
    -- Since `Real.log 2 > 0.693 > 1/2`, verify via `Real.exp (1/2) ≤ 2` (`exp 1 < 4`).
    have hsq : Real.exp (1 / 2) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num; linarith
    have hexp_lt : Real.exp (1 / 2) < 2 := by nlinarith [Real.exp_pos (1 / 2)]
    calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
      _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hexp_lt.le
  have h1 : (64 : ℝ) * (1 + (3 * (x - 2)) * Real.log 2) ≤ (2 : ℝ) ^ (3 * x) := by
    have hsplit : (2 : ℝ) ^ (3 * x) = 64 * (2 : ℝ) ^ (3 * (x - 2)) := by
      rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℝ) by norm_num, ← Real.rpow_add two_pos]
      congr 1; ring
    rw [hsplit, Real.rpow_def_of_pos two_pos]
    have hlin := Real.add_one_le_exp (Real.log 2 * (3 * (x - 2)))
    nlinarith
  nlinarith

/-- Level-wise failure probability bound for level `t : Fin (stackedConfig n δ).numLevels`. -/
private lemma level_budget_bound {K V : Type*} [DecidableEq K] [DecidableEq V]
    {n : ℕ} {δ : ℝ} (hn : 2 ≤ n) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    {Seed : ∀ t : Fin (stackedConfig n δ).numLevels, Fin ((stackedConfig n δ).rows t) → Type*}
    [∀ t r, Fintype (Seed t r)]
    (H : ∀ t : Fin (stackedConfig n δ).numLevels, ∀ r : Fin ((stackedConfig n δ).rows t),
      Seed t r → K → Fin ((stackedConfig n δ).cols t))
    (hH : ∀ t r, IsKWiseIndependentHash (stackedIndependence n δ) (H t r))
    (t : Fin (stackedConfig n δ).numLevels)
    {R : Finset (K × V)} (huniq : UniqueKeys R)
    (hR : R.card ≤ 2 ^ (stackedExpN n - t.1)) :
    let cfg := stackedConfig n δ
    let m_n := stackedExpN n
    let m_tau := stackedExpTau δ
    let nextCap : ℕ := if t.1 < m_n then 2 ^ (m_n - (t.1 + 1)) else 0
    let budget : ℝ :=
      if t.1 = m_n then 0
      else if m_tau < m_n - t.1 then δ / (4 * ((m_n - t.1 - m_tau : ℕ) : ℝ) ^ 2)
      else δ / (2 * (m_tau : ℝ))
    (Finset.dens {ω_t : ∀ r : Fin (cfg.rows t), Seed t r |
      nextCap < (collidingInBasic (fun r k => H t r (ω_t r) k) R).card} : ℝ) ≤ budget := by
  classical
  intro cfg m_n m_tau nextCap budget
  -- Case 0: Last level `t.1 = m_n`, so `R.card ≤ 2 ^ 0 = 1`. Every element hashes uniquely!
  by_cases hlast : t.1 = m_n
  · simp only [budget, hlast, ↓reduceIte]
    have hR1 : R.card ≤ 1 := by simpa [hlast, m_n] using hR
    have hrows_pos : 0 < cfg.rows t := by
      simp only [cfg, stackedConfig]
      split_ifs <;> positivity
    have hempty :
        (Finset.univ.filter fun ω_t : ∀ r : Fin (cfg.rows t), Seed t r =>
          nextCap < (collidingInBasic (fun r k => H t r (ω_t r) k) R).card) = ∅ := by
      ext ω_t
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_lt]
      rw [collidingInBasic_eq_empty_of_card_le_one hrows_pos _ hR1, Finset.card_empty]
      exact Nat.zero_le _
    rw [hempty, Finset.dens_empty]
    simp
  -- Non-final level: `t.1 < m_n`, so `cap := 2 ^ (m_n - t.1) = 2 * nextCap` and `2 ≤ cap`.
  have ht_lt : t.1 < m_n := by have := t.2; dsimp only [cfg, stackedConfig] at this; omega
  have hnext_eq : nextCap = 2 ^ (m_n - (t.1 + 1)) := by simp [nextCap, ht_lt]
  set cap := 2 ^ (m_n - t.1)
  have hcap_eq : cap = 2 * nextCap := by
    rw [hnext_eq]
    have hexp : m_n - t.1 = (m_n - (t.1 + 1)) + 1 := by omega
    dsimp only [cap]; rw [hexp, pow_succ']
  have hcap_ge2 : 2 ≤ cap := by
    have : 1 ≤ m_n - t.1 := by omega
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (m_n - t.1) := Nat.pow_le_pow_right (by omega) this
  -- Rewrite `nextCap < #coll` as `cap < 2 * #coll`.
  have hfilt_eq :
      (Finset.univ.filter fun ω_t : ∀ r : Fin (cfg.rows t), Seed t r =>
        nextCap < (collidingInBasic (fun r k => H t r (ω_t r) k) R).card) =
      (Finset.univ.filter fun ω_t : ∀ r : Fin (cfg.rows t), Seed t r =>
        cap < 2 * (collidingInBasic (fun r k => H t r (ω_t r) k) R).card) := by
    ext ω_t; simp only [mem_filter, mem_univ, true_and]; omega
  rw [hfilt_eq]
  -- Useful parameter bounds on `x = log₂(1/δ)`, `k_wise`, `k = k_wise / 2`, `m_tau`, `m_n`.
  set x := Real.logb 2 (1 / δ)
  set k_wise := stackedIndependence n δ
  set k := k_wise / 2
  obtain ⟨hmn1, _, _⟩ := two_pow_expN_bounds hn
  have hmn_le := expN_le_two_mul_logb hn
  obtain ⟨hx2, htau_ge, _, hmtau1, hmtau_le⟩ := expTau_bounds hδ0 hδ4
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hn_pos, Real.rpow_one]
    exact_mod_cast hn
  have hk_wise_ge_log : Real.logb 2 (Real.logb 2 (n : ℝ) / δ) ≤ (k_wise : ℝ) := Nat.le_ceil _
  have hx_le_kwise : x ≤ (k_wise : ℝ) := by
    have hmono : Real.logb 2 (1 / δ) ≤ Real.logb 2 (Real.logb 2 (n : ℝ) / δ) :=
      Real.logb_le_logb_of_le one_lt_two (by positivity)
        (div_le_div_of_nonneg_right hlogn_ge1 hδ0.le)
    exact hmono.trans hk_wise_ge_log
  have hkwise_ge2 : 2 ≤ k_wise := by
    have : (2 : ℝ) ≤ (k_wise : ℝ) := hx2.trans hx_le_kwise
    exact_mod_cast this
  have hk1 : 1 ≤ k := by omega
  have h3k_ge : k_wise ≤ 3 * k := by omega
  have h2k_le : 2 * k ≤ k_wise := by omega
  have hrow_k : ∀ r : Fin (cfg.rows t), IsKWiseIndependentHash (2 * k) (H t r) := fun r =>
    (hH t r).mono h2k_le
  have h2pow_kwise : Real.logb 2 (n : ℝ) / δ ≤ (2 : ℝ) ^ k_wise := by
    rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow one_lt_two (by positivity)]
    exact hk_wise_ge_log
  have h2pow_12k : (2 : ℝ) ^ (-12 * (k : ℝ)) ≤ (δ / Real.logb 2 (n : ℝ)) ^ 4 := by
    have h12 : (4 * (k_wise : ℝ)) ≤ 12 * (k : ℝ) := by
      have : (k_wise : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast h3k_ge
      linarith
    have hneg : (2 : ℝ) ^ (-12 * (k : ℝ)) ≤ (2 : ℝ) ^ (-(4 * (k_wise : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    refine hneg.trans ?_
    have hinv : (2 : ℝ) ^ (-(4 * (k_wise : ℝ))) = ((2 : ℝ) ^ k_wise)⁻¹ ^ 4 := by
      rw [Real.rpow_neg zero_le_two,
        show (4 : ℝ) * (k_wise : ℝ) = ((k_wise * 4 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, pow_mul, inv_pow]
    rw [hinv]
    have hle : ((2 : ℝ) ^ k_wise)⁻¹ ≤ δ / Real.logb 2 (n : ℝ) := by
      have := inv_anti₀ (by positivity : 0 < Real.logb 2 (n : ℝ) / δ) h2pow_kwise
      rwa [inv_div] at this
    exact pow_le_pow_left₀ (by positivity) hle 4
  -- Apply product density bound across rows of level `t`.
  refine (level_fail_dens_le_prod (H t) R).trans ?_
  simp only [budget, hlast, ↓reduceIte]
  split_ifs with hsingle
  · -- **Case 1: Single-row level (`m_tau < m_n - t.1`)**.
    set d : ℕ := m_n - t.1 - m_tau
    have hd1 : 1 ≤ d := by omega
    have hrows1 : cfg.rows t = 1 := by simp [cfg, stackedConfig, m_n, m_tau, hsingle]
    have hr0_lt : 0 < cfg.rows t := by rw [hrows1]; omega
    let r0 : Fin (cfg.rows t) := ⟨0, hr0_lt⟩
    have hprod_eq :
        ∏ r : Fin (cfg.rows t),
          (Finset.dens {s : Seed t r | cap < 2 * (collidingInRow (H t r s) R).card} : ℝ) =
        (Finset.dens {s : Seed t r0 |
          cap < 2 * (collidingInRow (H t r0 s) R).card} : ℝ) := by
      have hsing : (Finset.univ : Finset (Fin (cfg.rows t))) = {r0} := by
        ext r; simp only [mem_univ, mem_singleton, true_iff, Fin.ext_iff, r0]; omega
      rw [hsing, Finset.prod_singleton]
    rw [hprod_eq]
    have hrow_b := row_fail_dens_le_of_kWise (cap := cap) (k := k) (by omega)
      (by simp [stackedConfig, m_n, cap]) huniq hR (hrow_k r0)
    refine hrow_b.trans ?_
    have hrpow_eq (e : ℝ) : ((2 : ℝ) ^ (-12 : ℤ)) ^ e = (2 : ℝ) ^ (-12 * e) := by
      rw [show ((2 : ℝ) ^ (-12 : ℤ)) = (2 : ℝ) ^ (-12 : ℝ) by norm_num,
        ← Real.rpow_mul zero_le_two]
    rw [hrpow_eq]
    -- Split on the `min (k : ℝ) (cap / stackedColConst)`.
    rcases le_total (k : ℝ) ((cap : ℝ) / (stackedColConst : ℝ)) with hmin | hmin
    · rw [min_eq_left hmin]
      have hd_le_2logn : (d : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := by
        have hd_le : (d : ℝ) ≤ (m_n : ℝ) := by exact_mod_cast (by omega : d ≤ m_n)
        exact hd_le.trans hmn_le
      calc 4 * (2 : ℝ) ^ (-12 * (k : ℝ))
          ≤ 4 * (δ / Real.logb 2 (n : ℝ)) ^ 4 := by gcongr
        _ ≤ δ / (4 * (d : ℝ) ^ 2) := by
            rw [le_div_iff₀ (by positivity)]
            have h1 : (d : ℝ) ^ 2 ≤ 4 * (Real.logb 2 (n : ℝ)) ^ 2 := by
              nlinarith only [hd_le_2logn, hlogn_ge1, Nat.cast_nonneg (α := ℝ) d]
            have h2 : δ ^ 3 ≤ 1 / 64 := by
              have := pow_le_pow_left₀ hδ0.le hδ4 3
              linarith
            have h3 : (4 : ℝ) * (δ / Real.logb 2 (n : ℝ)) ^ 4 * (4 * (d : ℝ) ^ 2) ≤
                (4 : ℝ) * (δ / Real.logb 2 (n : ℝ)) ^ 4 * (16 * (Real.logb 2 (n : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            have h4 : (4 : ℝ) * (δ / Real.logb 2 (n : ℝ)) ^ 4 * (16 * (Real.logb 2 (n : ℝ)) ^ 2) =
                64 * δ ^ 3 * (δ / (Real.logb 2 (n : ℝ)) ^ 2) := by
              field_simp [(by linarith : Real.logb 2 (n : ℝ) ≠ 0)]
              ring
            have h5 : (1 : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ 2 := by nlinarith only [hlogn_ge1]
            have h6 : δ / (Real.logb 2 (n : ℝ)) ^ 2 ≤ δ := div_le_self hδ0.le h5
            have h7 : 64 * δ ^ 3 * (δ / (Real.logb 2 (n : ℝ)) ^ 2) ≤ 1 * δ :=
              mul_le_mul (by linarith) h6 (by positivity) zero_le_one
            linarith
    · rw [min_eq_right hmin]
      -- `cap = 2 ^ (m_tau + d) ≥ 2 ^ d * 4 * stackedColConst * x`, so
      -- `12 * cap / stackedColConst ≥ 48 * 2 ^ d * x ≥ x + 2 * d + 4 ≥ log₂(16 * d^2 / δ)`.
      have hcap_ge : (2 : ℝ) ^ d * (4 * (stackedColConst : ℝ) * x) ≤ (cap : ℝ) := by
        have hexp : m_n - t.1 = d + m_tau := by omega
        have h1 : (cap : ℝ) = (2 : ℝ) ^ d * (2 : ℝ) ^ m_tau := by
          dsimp only [cap]; rw [hexp, pow_add]; push_cast; rfl
        have htc : (stackedTauConst : ℝ) = 4 * (stackedColConst : ℝ) := by
          norm_num [stackedTauConst, stackedColConst]
        rw [h1]
        have := htau_ge
        rw [htc] at this
        gcongr
      have hratio_ge : 48 * (2 : ℝ) ^ d * x ≤ 12 * ((cap : ℝ) / (stackedColConst : ℝ)) := by
        have hcc : (0 : ℝ) < (stackedColConst : ℝ) := by norm_num [stackedColConst]
        rw [mul_div_assoc', le_div_iff₀ hcc]
        nlinarith only [hcap_ge]
      have h2d_ge : (d : ℝ) + 1 ≤ (2 : ℝ) ^ d := by
        have : d + 1 ≤ 2 ^ d := by
          clear hsingle hmin hcap_ge hratio_ge
          induction d with
          | zero => simp
          | succ m ih => rw [pow_succ']; omega
        exact_mod_cast this
      have h2d_sq : (d : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * d) := by
        have hle : (d : ℝ) ≤ (2 : ℝ) ^ d := by linarith
        have hsq : (d : ℝ) ^ 2 ≤ ((2 : ℝ) ^ d) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg d) hle 2
        rwa [← pow_mul, mul_comm d 2] at hsq
      have hexp_ge : x + 2 * (d : ℝ) + 4 ≤ 12 * ((cap : ℝ) / (stackedColConst : ℝ)) := by
        have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        nlinarith only [hratio_ge, h2d_ge, hx2, hd_ge1]
      calc 4 * (2 : ℝ) ^ (-12 * ((cap : ℝ) / (stackedColConst : ℝ)))
          ≤ 4 * (2 : ℝ) ^ (-(x + 2 * (d : ℝ) + 4)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)) (by norm_num)
        _ = (1 / 4 : ℝ) * (2 : ℝ) ^ (-x) * ((2 : ℝ) ^ (2 * d))⁻¹ := by
            rw [show -(x + 2 * (d : ℝ) + 4) = (-4 : ℝ) + (-x) + (-(2 * (d : ℝ))) by ring,
              Real.rpow_add two_pos, Real.rpow_add two_pos,
              Real.rpow_neg zero_le_two (2 * (d : ℝ))]
            have h4 : (4 : ℝ) * (2 : ℝ) ^ (-4 : ℝ) = 1 / 4 := by norm_num
            have h2d : (2 : ℝ) ^ (2 * (d : ℝ)) = (2 : ℝ) ^ (2 * d) := by
              rw [← Real.rpow_natCast]; congr 1; push_cast; ring
            rw [h2d]
            calc (4 : ℝ) * ((2 : ℝ) ^ (-4 : ℝ) * (2 : ℝ) ^ (-x) * ((2 : ℝ) ^ (2 * d))⁻¹)
                = ((4 : ℝ) * (2 : ℝ) ^ (-4 : ℝ)) * (2 : ℝ) ^ (-x) * ((2 : ℝ) ^ (2 * d))⁻¹ := by
                  ring
              _ = (1 / 4 : ℝ) * (2 : ℝ) ^ (-x) * ((2 : ℝ) ^ (2 * d))⁻¹ := by rw [h4]
        _ = (1 / 4 : ℝ) * δ * ((2 : ℝ) ^ (2 * d))⁻¹ := by
            have h2x : (2 : ℝ) ^ (-x) = δ := by
              dsimp only [x]
              rw [Real.rpow_neg zero_le_two, Real.rpow_logb two_pos (by norm_num) (by positivity),
                one_div, inv_inv]
            rw [h2x]
        _ ≤ (1 / 4 : ℝ) * δ * ((d : ℝ) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h2d_sq) (by positivity)
        _ = δ / (4 * (d : ℝ) ^ 2) := by ring
  · -- **Case 2: Multi-row level (`m_n - t.1 ≤ m_tau`, `t.1 < m_n`)**.
    have hle_tau : m_n - t.1 ≤ m_tau := not_lt.mp hsingle
    set ρ := cfg.rows t
    have hρ_eq : ρ = 2 ^ (m_tau - (m_n - t.1)) := by
      simp [ρ, cfg, stackedConfig, m_n, m_tau, hsingle]
    have hρ_pos : 1 ≤ ρ := by rw [hρ_eq]; exact Nat.one_le_two_pow
    have hρ_cap : ρ * cap = 2 ^ m_tau := by
      rw [hρ_eq]; dsimp only [cap]; rw [← pow_add, Nat.sub_add_cancel hle_tau]
    have hmtau_pos : (0 : ℝ) < (m_tau : ℝ) := by exact_mod_cast hmtau1
    have hlogx_le_x : Real.logb 2 x ≤ x := by
      rw [Real.logb_le_iff_le_rpow one_lt_two (by positivity)]
      -- Use `2 ^ x = 4 * 2 ^ (x - 2) ≥ 4 * (1 + (x - 2) * log 2) ≥ 4 + 2 * (x - 2) = 2 * x ≥ x`.
      have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have hsq : Real.exp (1 / 2) ^ 2 < 2 ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_three]
        have hexp_lt : Real.exp (1 / 2) < 2 := by nlinarith [Real.exp_pos (1 / 2)]
        calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
          _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hexp_lt.le
      have hsplit : (2 : ℝ) ^ x = 4 * (2 : ℝ) ^ (x - 2) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add two_pos]
        congr 1; ring
      rw [hsplit, Real.rpow_def_of_pos two_pos]
      have hlin := Real.add_one_le_exp (Real.log 2 * (x - 2))
      nlinarith
    have h2mtau_le_20x : 2 * (m_tau : ℝ) ≤ 2 * (20 + x) := by linarith
    -- Split on whether `cap ≥ stackedColConst` or `cap < stackedColConst`.
    by_cases hcap_big : stackedColConst ≤ cap
    · -- Subcase 2a: `cap ≥ stackedColConst`. Each row fails with probability
      -- `≤ 4 * 2 ^ (-12 * m) ≤ 2 ^ (-10 * m)` where `m = min k (cap / stackedColConst) ≥ 1`.
      set m_exp : ℝ := min (k : ℝ) ((cap : ℝ) / (stackedColConst : ℝ))
      have hm_ge1 : 1 ≤ m_exp := le_min (by exact_mod_cast hk1)
        ((one_le_div (by norm_num [stackedColConst])).mpr (by exact_mod_cast hcap_big))
      have hrow_each (r : Fin ρ) :
          (Finset.dens {s : Seed t r | cap < 2 * (collidingInRow (H t r s) R).card} : ℝ) ≤
            (2 : ℝ) ^ (-10 * m_exp) := by
        have hrb := row_fail_dens_le_of_kWise (cap := cap) (k := k) (by omega)
          (by simp [stackedConfig, m_n, cap]) huniq hR (hrow_k r)
        refine hrb.trans ?_
        have hrpow_eq : ((2 : ℝ) ^ (-12 : ℤ)) ^ m_exp = (2 : ℝ) ^ (-12 * m_exp) := by
          rw [show ((2 : ℝ) ^ (-12 : ℤ)) = (2 : ℝ) ^ (-12 : ℝ) by norm_num,
            ← Real.rpow_mul zero_le_two]
        rw [hrpow_eq, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add two_pos]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      have hprod_le :
          (∏ r : Fin ρ,
            (Finset.dens {s : Seed t r | cap < 2 * (collidingInRow (H t r s) R).card} : ℝ)) ≤
          (2 : ℝ) ^ (-10 * m_exp * (ρ : ℝ)) := by
        calc ∏ r : Fin ρ,
              (Finset.dens {s : Seed t r | cap < 2 * (collidingInRow (H t r s) R).card} : ℝ)
            ≤ ∏ _r : Fin ρ, (2 : ℝ) ^ (-10 * m_exp) := by
              gcongr with r _
              exact hrow_each r
          _ = ((2 : ℝ) ^ (-10 * m_exp)) ^ ρ := by simp
          _ = (2 : ℝ) ^ (-10 * m_exp * (ρ : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      refine hprod_le.trans ?_
      rcases le_total (k : ℝ) ((cap : ℝ) / (stackedColConst : ℝ)) with hmin | hmin
      · -- Branch `m_exp = k`: `2^(-10 * k * ρ) ≤ 2^(-10 * k) ≤ δ / (2 * m_tau)`.
        have hm_eq : m_exp = (k : ℝ) := min_eq_left hmin
        rw [hm_eq]
        have hρ_ge1 : (1 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ_pos
        have h1 : (2 : ℝ) ^ (-10 * (k : ℝ) * (ρ : ℝ)) ≤ (2 : ℝ) ^ (-10 * (k : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
        refine h1.trans ?_
        -- Show `2 * m_tau ≤ 2 ^ (7 * k)` and `2 ^ (-3 * k) ≤ δ`.
        have h3k_del : (2 : ℝ) ^ (-3 * (k : ℝ)) ≤ δ := by
          have hkx : x ≤ 3 * (k : ℝ) := hx_le_kwise.trans (by exact_mod_cast h3k_ge)
          calc (2 : ℝ) ^ (-3 * (k : ℝ)) ≤ (2 : ℝ) ^ (-x) :=
                Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
            _ = δ := by
                dsimp only [x]
                rw [Real.rpow_neg zero_le_two,
                  Real.rpow_logb two_pos (by norm_num) (by positivity), one_div, inv_inv]
        have h7k_mtau : 2 * (m_tau : ℝ) ≤ (2 : ℝ) ^ (7 * (k : ℝ)) := by
          by_cases hk2 : k = 1
          · rw [hk2]; norm_num
            have hkw3 : k_wise ≤ 3 := by omega
            have hx3 : x ≤ 3 := hx_le_kwise.trans (by exact_mod_cast hkw3)
            linarith
          · have hk_ge2 : 2 ≤ k := by omega
            have h7k_ge : 8 + x ≤ 7 * (k : ℝ) := by
              have h1 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge2
              have h2 : x ≤ 3 * (k : ℝ) := hx_le_kwise.trans (by exact_mod_cast h3k_ge)
              linarith
            have h2x_ge : x ≤ (2 : ℝ) ^ x := by
              have := Real.logb_le_iff_le_rpow one_lt_two (by positivity) |>.mp hlogx_le_x
              exact this
            calc 2 * (m_tau : ℝ) ≤ 2 * (20 + x) := h2mtau_le_20x
              _ ≤ 256 * x := by linarith
              _ ≤ (2 : ℝ) ^ (8 : ℝ) * (2 : ℝ) ^ x := by norm_num; linarith
              _ = (2 : ℝ) ^ (8 + x) := (Real.rpow_add two_pos 8 x).symm
              _ ≤ (2 : ℝ) ^ (7 * (k : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_le one_le_two h7k_ge
        rw [le_div_iff₀ (by positivity)]
        calc (2 : ℝ) ^ (-10 * (k : ℝ)) * (2 * (m_tau : ℝ))
            ≤ (2 : ℝ) ^ (-10 * (k : ℝ)) * (2 : ℝ) ^ (7 * (k : ℝ)) := by gcongr
          _ = (2 : ℝ) ^ (-3 * (k : ℝ)) := by rw [← Real.rpow_add two_pos]; congr 1; ring
          _ ≤ δ := h3k_del
      · -- Branch `m_exp = cap / stackedColConst`: `m_exp * ρ = 2^m_tau / stackedColConst ≥ 4 * x`.
        have hm_eq : m_exp = (cap : ℝ) / (stackedColConst : ℝ) := min_eq_right hmin
        rw [hm_eq]
        have hprod_ge : 4 * x ≤ (cap : ℝ) / (stackedColConst : ℝ) * (ρ : ℝ) := by
          have heq : (cap : ℝ) / (stackedColConst : ℝ) * (ρ : ℝ) =
              (2 : ℝ) ^ m_tau / (stackedColConst : ℝ) := by
            have hrc : (ρ : ℝ) * (cap : ℝ) = (2 : ℝ) ^ m_tau := by exact_mod_cast hρ_cap
            rw [div_mul_eq_mul_div, mul_comm (cap : ℝ) (ρ : ℝ), hrc]
          rw [heq, le_div_iff₀ (by norm_num [stackedColConst])]
          have htc : (stackedTauConst : ℝ) = 4 * (stackedColConst : ℝ) := by
            norm_num [stackedTauConst, stackedColConst]
          have htau' : 4 * (stackedColConst : ℝ) * x ≤ (2 : ℝ) ^ m_tau := by
            simpa [m_tau, x, htc] using htau_ge
          linarith
        have h40 : (2 : ℝ) ^ (-10 * ((cap : ℝ) / (stackedColConst : ℝ)) * (ρ : ℝ)) ≤
            (2 : ℝ) ^ (-(4 * x)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
        refine h40.trans ?_
        rw [le_div_iff₀ (by positivity)]
        calc (2 : ℝ) ^ (-(4 * x)) * (2 * (m_tau : ℝ))
            ≤ (2 : ℝ) ^ (-(4 * x)) * (2 : ℝ) ^ (3 * x) := by
              gcongr
              exact h2mtau_le_20x.trans (two_mul_twenty_add_le_rpow_three hx2)
          _ = (2 : ℝ) ^ (-x) := by rw [← Real.rpow_add two_pos]; congr 1; ring
          _ = δ := by
              dsimp only [x]
              rw [Real.rpow_neg zero_le_two,
                Real.rpow_logb two_pos (by norm_num) (by positivity), one_div, inv_inv]
    · -- Subcase 2b: `cap < stackedColConst`. Use pairwise Markov (`≤ 1 / 2` per row), so
      -- failure probability `≤ (1 / 2) ^ ρ`, where `ρ = 2 ^ m_tau / cap ≥ 4 * x`.
      push Not at hcap_big
      have hrow_half (r : Fin ρ) :
          (Finset.dens {s : Seed t r | cap < 2 * (collidingInRow (H t r s) R).card} : ℝ) ≤ 1 / 2 :=
        row_fail_dens_le_half_of_pairwise (by omega) (by simp [stackedConfig, m_n, cap])
          huniq hR ((hH t r).mono hkwise_ge2)
      have hprod_le :
          (∏ r : Fin ρ,
            (Finset.dens {s : Seed t r | cap < 2 * (collidingInRow (H t r s) R).card} : ℝ)) ≤
          (2 : ℝ) ^ (-(ρ : ℝ)) := by
        calc ∏ r : Fin ρ,
              (Finset.dens {s : Seed t r | cap < 2 * (collidingInRow (H t r s) R).card} : ℝ)
            ≤ ∏ _r : Fin ρ, (1 / 2 : ℝ) := by
              gcongr with r _
              exact hrow_half r
          _ = (1 / 2 : ℝ) ^ ρ := by simp
          _ = (2 : ℝ) ^ (-(ρ : ℝ)) := by
              rw [one_div, inv_pow, ← Real.rpow_natCast, Real.rpow_neg zero_le_two]
      refine hprod_le.trans ?_
      have hρ_ge : 4 * x ≤ (ρ : ℝ) := by
        have hrc : (ρ : ℝ) * (cap : ℝ) = (2 : ℝ) ^ m_tau := by exact_mod_cast hρ_cap
        have hcap_lt : (cap : ℝ) < (stackedColConst : ℝ) := by exact_mod_cast hcap_big
        have htc : (stackedTauConst : ℝ) = 4 * (stackedColConst : ℝ) := by
          norm_num [stackedTauConst, stackedColConst]
        have htau' : 4 * (stackedColConst : ℝ) * x ≤ (2 : ℝ) ^ m_tau := by
          simpa [m_tau, x, htc] using htau_ge
        have h1 : 4 * (stackedColConst : ℝ) * x ≤ (ρ : ℝ) * (cap : ℝ) := by linarith
        have h2 : (ρ : ℝ) * (cap : ℝ) ≤ (ρ : ℝ) * (stackedColConst : ℝ) := by gcongr
        have hcc_pos : (0 : ℝ) < (stackedColConst : ℝ) := by norm_num [stackedColConst]
        nlinarith only [h1, h2, hcc_pos]
      calc (2 : ℝ) ^ (-(ρ : ℝ))
          ≤ (2 : ℝ) ^ (-(4 * x)) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        _ ≤ δ / (2 * (m_tau : ℝ)) := by
            rw [le_div_iff₀ (by positivity)]
            calc (2 : ℝ) ^ (-(4 * x)) * (2 * (m_tau : ℝ))
                ≤ (2 : ℝ) ^ (-(4 * x)) * (2 : ℝ) ^ (3 * x) := by
                  gcongr
                  exact h2mtau_le_20x.trans (two_mul_twenty_add_le_rpow_three hx2)
              _ = (2 : ℝ) ^ (-x) := by rw [← Real.rpow_add two_pos]; congr 1; ring
              _ = δ := by
                  dsimp only [x]
                  rw [Real.rpow_neg zero_le_two,
                    Real.rpow_logb two_pos (by norm_num) (by positivity), one_div, inv_inv]

/-- **Core peeling probability theorem for `StackedIBLT`**: for any `n ≥ 2`, `0 < δ ≤ 1/4`,
independent per-row `⌈log₂(log₂(n)/δ)⌉`-wise independent hash families `H`, and any key-unique set
`R` with `#R ≤ n`, iterative peeling empties `R` with probability at least `1 - δ`. -/
theorem remSet_empty_prob_ge {K V : Type*} [DecidableEq K] [DecidableEq V]
    {n : ℕ} {δ : ℝ} (hn : 2 ≤ n) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    {Seed : ∀ t : Fin (stackedConfig n δ).numLevels, Fin ((stackedConfig n δ).rows t) → Type*}
    [∀ t r, Fintype (Seed t r)] [∀ t r, Nonempty (Seed t r)]
    (H : ∀ t : Fin (stackedConfig n δ).numLevels, ∀ r : Fin ((stackedConfig n δ).rows t),
      Seed t r → K → Fin ((stackedConfig n δ).cols t))
    (hH : ∀ t r, IsKWiseIndependentHash (stackedIndependence n δ) (H t r))
    {R : Finset (K × V)} (huniq : UniqueKeys R) (hR : R.card ≤ n) :
    let cfg := stackedConfig n δ
    1 - δ ≤ ((uniformOfFintype (StackedSeed cfg Seed)).toOuterMeasure
      {ω | remSet cfg (evalStackedHash H ω) R cfg.numLevels le_rfl = ∅}).toReal := by
  classical
  intro cfg
  set m_n := stackedExpN n
  set m_tau := stackedExpTau δ
  obtain ⟨_, hn_le, _⟩ := two_pow_expN_bounds hn
  obtain ⟨_, _, _, hmtau1, _⟩ := expTau_bounds hδ0 hδ4
  let cap (t : Fin cfg.numLevels) : ℕ := 2 ^ (m_n - t.1)
  let nextCap (t : Fin cfg.numLevels) : ℕ := if t.1 < m_n then 2 ^ (m_n - (t.1 + 1)) else 0
  let badLevel (t : Fin cfg.numLevels) : Set (StackedSeed cfg Seed) :=
    {ω | (remSet cfg (evalStackedHash H ω) R t.1 (Nat.le_of_lt t.2)).card ≤ cap t ∧
      nextCap t < (remSet cfg (evalStackedHash H ω) R (t.1 + 1) t.2).card}
  -- Step 1: If `remSet numLevels ≠ ∅`, some level `t` violates its capacity invariant.
  have hcov : {ω : StackedSeed cfg Seed |
      remSet cfg (evalStackedHash H ω) R cfg.numLevels le_rfl ≠ ∅} ⊆
      ⋃ t ∈ (Finset.univ : Finset (Fin cfg.numLevels)), badLevel t := by
    intro ω hne
    by_contra hnot
    simp only [Set.mem_iUnion, Finset.mem_univ, badLevel, Set.mem_ofPred_eq,
      not_exists, not_and, not_lt] at hnot
    -- By induction on `m ≤ m_n + 1`, `#(remSet m) ≤ if m ≤ m_n then 2 ^ (m_n - m) else 0`.
    have hind : ∀ m : ℕ, ∀ hm : m ≤ cfg.numLevels,
        (remSet cfg (evalStackedHash H ω) R m hm).card ≤
          if m ≤ m_n then 2 ^ (m_n - m) else 0 := by
      intro m
      induction m with
      | zero =>
        intro _
        simp only [remSet_zero, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
        exact hR.trans hn_le
      | succ m ih =>
        intro hm
        have hm_le : m ≤ m_n := by dsimp only [cfg, stackedConfig] at hm; omega
        have hprev := ih (Nat.le_of_succ_le hm)
        simp only [hm_le, ↓reduceIte] at hprev
        have hstep := hnot ⟨m, hm⟩ trivial hprev
        dsimp only [nextCap] at hstep
        by_cases hlt : m < m_n
        · simp only [hlt, ↓reduceIte] at hstep
          have hle' : m + 1 ≤ m_n := by omega
          simpa [hle'] using hstep
        · simp only [hlt, ↓reduceIte] at hstep
          have hnotle : ¬ m + 1 ≤ m_n := by omega
          simpa [hnotle] using hstep
    have hfinal := hind cfg.numLevels le_rfl
    have hnotle : ¬ cfg.numLevels ≤ m_n := by simp [cfg, stackedConfig, m_n]
    simp only [hnotle, ↓reduceIte, Nat.le_zero, Finset.card_eq_zero] at hfinal
    exact hne hfinal
  -- Step 2: Bound `Pr[badLevel t]` by `budget t` via splitting `StackedSeed` at coordinate `t`.
  let budget (t : Fin cfg.numLevels) : ℝ :=
    if t.1 = m_n then 0
    else if m_tau < m_n - t.1 then δ / (4 * ((m_n - t.1 - m_tau : ℕ) : ℝ) ^ 2)
    else δ / (2 * (m_tau : ℝ))
  have hbad_le (t : Fin cfg.numLevels) :
      ((uniformOfFintype (StackedSeed cfg Seed)).toOuterMeasure (badLevel t)).toReal ≤
        budget t := by
    -- Express the outer measure as the uniform expectation of the indicator.
    have hexp_eq :
        ((uniformOfFintype (StackedSeed cfg Seed)).toOuterMeasure (badLevel t)).toReal =
        (𝔼 ω : StackedSeed cfg Seed, if ω ∈ badLevel t then (1 : ℝ) else 0) := by
      rw [toOuterMeasure_toReal_eq_sum_ite, Fintype.expect_eq_sum_div_card, div_eq_mul_inv,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun ω _ => ?_
      simp only [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, mul_comm]
    rw [hexp_eq]
    -- Split `StackedSeed` into level `t` and all other levels `t' ≠ t` via `Equiv.piSplitAt`.
    let e := Equiv.piSplitAt t (fun t' : Fin cfg.numLevels => ∀ r : Fin (cfg.rows t'), Seed t' r)
    rw [← Fintype.expect_equiv e.symm
      (fun p => if e.symm p ∈ badLevel t then (1 : ℝ) else 0)
      (fun ω => if ω ∈ badLevel t then (1 : ℝ) else 0)
      (fun _ => by simp)]
    rw [Fintype.expect_prod_type, Finset.expect_comm]
    refine Finset.expect_le Finset.univ_nonempty fun ω_rest _ => ?_
    -- `remSet t` depends ONLY on levels `< t`, so it is independent of `ω_t`!
    let dummy : ∀ r : Fin (cfg.rows t), Seed t r := fun r => Classical.choice inferInstance
    let R_t := remSet cfg (evalStackedHash H (e.symm (dummy, ω_rest))) R t.1 (Nat.le_of_lt t.2)
    have hrem_eq (ω_t : ∀ r : Fin (cfg.rows t), Seed t r) :
        remSet cfg (evalStackedHash H (e.symm (ω_t, ω_rest))) R t.1 (Nat.le_of_lt t.2) = R_t := by
      refine remSet_congr_lt cfg _ _ R t.1 (Nat.le_of_lt t.2) fun t' ht' => ?_
      have hne : t' ≠ t := fun h => by rw [h] at ht'; exact lt_irrefl _ ht'
      funext r k
      simp only [evalStackedHash, e, Equiv.piSplitAt_symm_apply, hne, ↓reduceDIte]
    by_cases hcap_ok : R_t.card ≤ cap t
    · have hmem_eq (ω_t : ∀ r : Fin (cfg.rows t), Seed t r) :
          (e.symm (ω_t, ω_rest) ∈ badLevel t) ↔
          nextCap t < (collidingInBasic (fun r k => H t r (ω_t r) k) R_t).card := by
        simp only [badLevel, Set.mem_ofPred_eq, remSet_succ, hrem_eq ω_t, hcap_ok, true_and]
        have hht : evalStackedHash H (e.symm (ω_t, ω_rest)) t = fun r k => H t r (ω_t r) k := by
          funext r k
          simp only [evalStackedHash, e, Equiv.piSplitAt_symm_apply, ↓reduceDIte]
        rw [hht]
      have hite_eq :
          (𝔼 ω_t : ∀ r : Fin (cfg.rows t), Seed t r,
            if e.symm (ω_t, ω_rest) ∈ badLevel t then (1 : ℝ) else 0) =
          (Finset.dens {ω_t : ∀ r : Fin (cfg.rows t), Seed t r |
            nextCap t < (collidingInBasic (fun r k => H t r (ω_t r) k) R_t).card} : ℝ) := by
        rw [← Fintype.expect_boole (𝕜 := ℝ)]
        refine Finset.expect_congr rfl fun ω_t _ => ?_
        simp only [hmem_eq ω_t]
      rw [hite_eq]
      exact level_budget_bound hn hδ0 hδ4 H hH t
        (huniq.subset (remSet_subset cfg _ R t.1 (Nat.le_of_lt t.2))) hcap_ok
    · have hzero : ∀ ω_t : ∀ r : Fin (cfg.rows t), Seed t r,
          (if e.symm (ω_t, ω_rest) ∈ badLevel t then (1 : ℝ) else 0) = 0 := by
        intro ω_t
        have hnotmem : e.symm (ω_t, ω_rest) ∉ badLevel t := by
          intro hmem
          simp only [badLevel, Set.mem_ofPred_eq, hrem_eq ω_t] at hmem
          exact hcap_ok hmem.1
        simp [hnotmem]
      simp only [hzero, Finset.expect_const_zero]
      dsimp only [budget]
      split_ifs <;> positivity
  -- Step 3: Sum `budget t` over all `t : Fin cfg.numLevels`: single-row `< δ/2`, multi-row `≤ δ/2`.
  have hsum_budget : ∑ t : Fin cfg.numLevels, budget t ≤ δ := by
    let S_single := (Finset.univ : Finset (Fin cfg.numLevels)).filter fun t =>
      t.1 ≠ m_n ∧ m_tau < m_n - t.1
    let S_multi := (Finset.univ : Finset (Fin cfg.numLevels)).filter fun t =>
      t.1 ≠ m_n ∧ ¬ m_tau < m_n - t.1
    have hsum_split : ∑ t : Fin cfg.numLevels, budget t =
        (∑ t ∈ S_single, budget t) + (∑ t ∈ S_multi, budget t) := by
      have hdisj : Disjoint S_single S_multi := by
        refine Finset.disjoint_left.mpr fun t h1 h2 => ?_
        simp only [S_single, S_multi, mem_filter] at h1 h2
        exact h2.2.2 h1.2.2
      rw [← Finset.sum_union hdisj]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun t _ hnot => ?_
      simp only [S_single, S_multi, mem_union, mem_filter, mem_univ, true_and] at hnot
      have hlast : t.1 = m_n := by
        by_contra hne
        exact hnot (by by_cases h : m_tau < m_n - t.1 <;> tauto)
      simp [budget, hlast]
    -- Single-row sum: `≤ (δ / 4) * ∑_{d=1}^{m_n} 1/d^2 ≤ (δ / 4) * 2 = δ / 2`.
    have hsingle_sum : ∑ t ∈ S_single, budget t ≤ δ / 2 := by
      have hterm : ∀ t ∈ S_single,
          budget t = (δ / 4) * (1 / ((m_n - t.1 - m_tau : ℕ) : ℝ) ^ 2) := by
        intro t ht
        obtain ⟨hne, hlt⟩ := (Finset.mem_filter.mp ht).2
        simp only [budget, hne, hlt, ↓reduceIte]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hinj : Set.InjOn (fun t : Fin cfg.numLevels => m_n - t.1 - m_tau) S_single := by
        intro t₁ h1 t₂ h2 hEq
        dsimp only at hEq
        have hl1 : m_tau < m_n - t₁.1 := (Finset.mem_filter.mp h1).2.2
        have hl2 : m_tau < m_n - t₂.1 := (Finset.mem_filter.mp h2).2.2
        have hlt1 : t₁.1 ≤ m_n := by have := t₁.2; dsimp only [cfg, stackedConfig] at this; omega
        have hlt2 : t₂.1 ≤ m_n := by have := t₂.2; dsimp only [cfg, stackedConfig] at this; omega
        exact Fin.ext (by omega)
      have himg : S_single.image (fun t : Fin cfg.numLevels => m_n - t.1 - m_tau) ⊆
          Finset.Icc 1 m_n := by
        intro d hd
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hd
        have hl : m_tau < m_n - t.1 := (Finset.mem_filter.mp ht).2.2
        simp only [mem_Icc]; omega
      have hsum_le : ∑ t ∈ S_single, (1 : ℝ) / ((m_n - t.1 - m_tau : ℕ) : ℝ) ^ 2 ≤ 2 := by
        calc ∑ t ∈ S_single, (1 : ℝ) / ((m_n - t.1 - m_tau : ℕ) : ℝ) ^ 2
            = ∑ d ∈ S_single.image (fun t : Fin cfg.numLevels => m_n - t.1 - m_tau),
                (1 : ℝ) / (d : ℝ) ^ 2 :=
              (Finset.sum_image (f := fun d : ℕ => (1 : ℝ) / (d : ℝ) ^ 2)
                (fun a ha b hb h => hinj ha hb h)).symm
          _ ≤ ∑ d ∈ Finset.Icc 1 m_n, (1 : ℝ) / (d : ℝ) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
          _ ≤ 2 := sum_inv_sq_le_two m_n
      nlinarith
    -- Multi-row sum: at most `m_tau` levels (since `t.1 ≠ m_n` and `m_n - t.1 ≤ m_tau` gives
    -- `1 ≤ m_n - t.1 ≤ m_tau`), each contributing `δ / (2 * m_tau)`, so total `≤ δ / 2`.
    have hmulti_sum : ∑ t ∈ S_multi, budget t ≤ δ / 2 := by
      have hterm : ∀ t ∈ S_multi, budget t = δ / (2 * (m_tau : ℝ)) := by
        intro t ht
        obtain ⟨hne, hnot⟩ := (Finset.mem_filter.mp ht).2
        simp only [budget, hne, hnot, ↓reduceIte]
      have hcard : S_multi.card ≤ m_tau := by
        have hinj : Set.InjOn (fun t : Fin cfg.numLevels => m_n - t.1) S_multi := by
          intro t₁ _ t₂ _ hEq
          dsimp only at hEq
          have h1 : t₁.1 ≤ m_n := by have := t₁.2; dsimp only [cfg, stackedConfig] at this; omega
          have h2 : t₂.1 ≤ m_n := by have := t₂.2; dsimp only [cfg, stackedConfig] at this; omega
          exact Fin.ext (by omega)
        have himg : S_multi.image (fun t : Fin cfg.numLevels => m_n - t.1) ⊆
            Finset.Icc 1 m_tau := by
          intro d hd
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hd
          obtain ⟨hne, hnot⟩ := (Finset.mem_filter.mp ht).2
          have h1 : t.1 ≤ m_n := by have := t.2; dsimp only [cfg, stackedConfig] at this; omega
          simp only [mem_Icc]; omega
        calc S_multi.card
            = (S_multi.image (fun t : Fin cfg.numLevels => m_n - t.1)).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.Icc 1 m_tau).card := Finset.card_le_card himg
          _ = m_tau := by simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hmtau_pos : (0 : ℝ) < (m_tau : ℝ) := by exact_mod_cast hmtau1
      have hcard_r : (S_multi.card : ℝ) ≤ (m_tau : ℝ) := by exact_mod_cast hcard
      calc (S_multi.card : ℝ) * (δ / (2 * (m_tau : ℝ)))
          ≤ (m_tau : ℝ) * (δ / (2 * (m_tau : ℝ))) := by gcongr
        _ = δ / 2 := by field_simp [hmtau_pos.ne']
    linarith
  -- Step 4: Union bound and complement.
  have hfail_le :
      ((uniformOfFintype (StackedSeed cfg Seed)).toOuterMeasure
        {ω | remSet cfg (evalStackedHash H ω) R cfg.numLevels le_rfl ≠ ∅}).toReal ≤ δ := by
    calc ((uniformOfFintype (StackedSeed cfg Seed)).toOuterMeasure _).toReal
        ≤ ((uniformOfFintype (StackedSeed cfg Seed)).toOuterMeasure
            (⋃ t ∈ (Finset.univ : Finset (Fin cfg.numLevels)), badLevel t)).toReal :=
          ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono hcov)
      _ ≤ ∑ t : Fin cfg.numLevels,
            ((uniformOfFintype (StackedSeed cfg Seed)).toOuterMeasure (badLevel t)).toReal :=
          toOuterMeasure_toReal_biUnion_finset_le _ Finset.univ badLevel
      _ ≤ ∑ t : Fin cfg.numLevels, budget t := Finset.sum_le_sum fun t _ => hbad_le t
      _ ≤ δ := hsum_budget
  have hcomp := toOuterMeasure_toReal_add_compl (uniformOfFintype (StackedSeed cfg Seed))
    {ω | remSet cfg (evalStackedHash H ω) R cfg.numLevels le_rfl = ∅}
  have hset : ({ω : StackedSeed cfg Seed |
      remSet cfg (evalStackedHash H ω) R cfg.numLevels le_rfl = ∅})ᶜ =
      {ω | remSet cfg (evalStackedHash H ω) R cfg.numLevels le_rfl ≠ ∅} := rfl
  rw [hset] at hcomp
  linarith

/-- **Theorem 1 (`thm:mainiblt`, `main.tex:158-160, 425-460`)**:
Given a threshold `n ≥ 2` and target failure probability `0 < δ ≤ 1/4`, the Stacked IBLT
`stackedConfig n δ` supports `stackedInsert`, `stackedDelete`, and `stackedListEntries` such that:
1. For any key-unique set `S` and deleted subset `S' ⊆ S` with `#(S \ S') ≤ n`, `stackedListEntries`
   recovers `S \ S'` with probability at least `1 - δ` over independent
   `⌈log₂(log₂(n) / δ)⌉`-wise independent per-row hash functions.
2. Total space usage is at most `stackedSpaceConst * (n + log₂(1/δ) * log₂(log₂(1/δ)))` cells.
3. Required hash independence is `stackedIndependence n δ ≤ 2 * log₂(log₂(n) / δ)`. -/
theorem stackedIBLT_main {K V : Type*} [AddCommGroup K] [AddCommGroup V]
    [DecidableEq K] [DecidableEq V]
    {n : ℕ} {δ : ℝ} (hn : 2 ≤ n) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    {Seed : ∀ t : Fin (stackedConfig n δ).numLevels, Fin ((stackedConfig n δ).rows t) → Type*}
    [∀ t r, Fintype (Seed t r)] [∀ t r, Nonempty (Seed t r)]
    (H : ∀ t : Fin (stackedConfig n δ).numLevels, ∀ r : Fin ((stackedConfig n δ).rows t),
      Seed t r → K → Fin ((stackedConfig n δ).cols t))
    (hH : ∀ t r, IsKWiseIndependentHash (stackedIndependence n δ) (H t r))
    {S S' : Finset (K × V)} (huniq : UniqueKeys S) (hsub : S' ⊆ S) (hcard : (S \ S').card ≤ n) :
    let cfg := stackedConfig n δ
    1 - δ ≤ ((uniformOfFintype (StackedSeed cfg Seed)).toOuterMeasure
      {ω | let h := evalStackedHash H ω
           stackedListEntries (stackedDelete (stackedInsert stackedInit S h) S' h) h =
             S \ S'}).toReal ∧
    (cfg.totalCells : ℝ) ≤ (stackedSpaceConst : ℝ) *
      ((n : ℝ) + Real.logb 2 (1 / δ) * Real.logb 2 (Real.logb 2 (1 / δ))) ∧
    (stackedIndependence n δ : ℝ) ≤ 2 * Real.logb 2 (Real.logb 2 (n : ℝ) / δ) := by
  refine ⟨?_, stackedConfig_totalCells_le hn hδ0 hδ4, stackedIndependence_le hn hδ0 hδ4⟩
  have hset :
      {ω : StackedSeed (stackedConfig n δ) Seed |
        let h := evalStackedHash H ω
        stackedListEntries (stackedDelete (stackedInsert stackedInit S h) S' h) h = S \ S'} =
      {ω | remSet (stackedConfig n δ) (evalStackedHash H ω) (S \ S')
          (stackedConfig n δ).numLevels le_rfl = ∅} := by
    ext ω
    exact stackedListEntries_eq_iff hsub (evalStackedHash H ω)
  rw [hset]
  exact remSet_empty_prob_ge hn hδ0 hδ4 H hH (huniq.subset Finset.sdiff_subset) hcard

end Papers.arxiv_2306_07583
