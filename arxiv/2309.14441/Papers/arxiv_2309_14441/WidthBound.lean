module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Ingels, "Revisiting Tree
   Isomorphism: An Algorithmic Bric-à-Brac", arXiv:2309.14441, https://arxiv.org/abs/2309.14441.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2309_14441.PrimesAndSieve
public import Papers.arxiv_2309_14441.TreeCounts

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma 2, Proposition 4 (`prop:k`), Proposition 2 (`width_bound`), and `p_{W(T)} = O(#T)`

This module formalizes Section 3.2(ii) and the analytic portion of Appendix A of Florian Ingels,
*"Revisiting Tree Isomorphism: An Algorithmic Bric-à-Brac"* (`arXiv:2309.14441`):

- **Lemma 2 (`lemma:technical`, `main.tex:754-756`) — Counterexample and Sharp Repair**:
  - `lemma_technical_counterexample_c_zero`: disproves the literal statement at `c = 0` via
    `u_1 = 1`, `u_n = 0` (`n ≥ 2`).
  - `lemma_technical_repaired`: proves the sharp repaired statement for all `c > 0`, `α : ℝ`,
    `d > 1`: if `u_n ~ c * d^n * n^{-α}`, then `∑_{k=1}^n u_k ~ c * (d / (d - 1)) * d^n * n^{-α}`.
- **Proposition 4 (`prop:k`, `main.tex:746-748`) and Otter Derivation (`main.tex:772-781`)**:
  - `minNodesForWidth_ge_mul_sub`: elementary lower bound `(m + 1) * (k - b_m) ≤ t_k`.
  - `prop_k_explicit` & `prop_k_isBigO`: completely unconditional proof of
    `k * (logPos k + logPos (logPos k)) ≤ 8 * t_k` (and `k * (ln k + ln ln k) = O(t_k)`) under
    standard Lean axioms using only `b_m < 4 ^ m`.
  - `otter_implies_prop_k_limit`: the paper's exact asymptotic derivation
    `b_{n+1} * (ln b_{n+1} + ln ln b_{n+1}) / (∑_{i=1}^n i * a_i) → d * ln d` from Otter's
    asymptotic `a_n ~ c * d^n * n^{-3/2}` via `lemma_technical_repaired`.
- **Proposition 2 (`width_bound`, `main.tex:480-482`) and `p_{W(T)} = O(#T)` (`main.tex:557`)**:
  - `prop_width_bound`: universal explicit bound `W(T) * (logPos W(T) + logPos (logPos W(T)))
    ≤ 16 * #T` (and `≤ 8 * #T` for `#T ≥ 2`).
  - `prop_width_bound_log`: `W(T) * (ln W(T) + ln ln W(T)) ≤ 16 * #T` whenever `2 ≤ W(T)`.
  - `nthPrimeOne_treeWidth_le_card`: `p_{W(T)} ≤ 64 * #T` and `p_{W(T)+1} ≤ 128 * #T` for all
    finite rooted trees.

## Main results

- `Papers.arxiv_2309_14441.lemma_technical_counterexample_c_zero`,
  `Papers.arxiv_2309_14441.lemma_technical_repaired`: Lemma 2 disproof & sharp repair.
- `Papers.arxiv_2309_14441.prop_k_explicit`, `Papers.arxiv_2309_14441.prop_k_isBigO`,
  `Papers.arxiv_2309_14441.otter_implies_prop_k_limit`: Proposition 4 (unconditional & Otter).
- `Papers.arxiv_2309_14441.prop_width_bound`, `Papers.arxiv_2309_14441.prop_width_bound_log`,
  `Papers.arxiv_2309_14441.nthPrimeOne_treeWidth_le_card`: Proposition 2 and prime bound.
-/

public section

namespace Papers.arxiv_2309_14441

open SimpleGraph Filter Asymptotics
open scoped Topology

/-! ### 1. Lemma 2 (`lemma:technical`, `main.tex:754-756`): Counterexample and Sharp Repair -/

section Lemma2

/-- **Counterexample to literal Lemma 2 (`lemma:technical`, `main.tex:754-756`) at `c = 0`**:
For `c = 0`, `α = 0`, `d = 2`, the sequence `u_1 = 1` and `u_n = 0` (`n ≥ 2`) satisfies
`u_n ~ 0 * 2^n * n^{-0}`, yet `∑_{k=1}^n u_k = 1` for all `n ≥ 1`, which is not asymptotically
equivalent to `0 * (2 / (2 - 1)) * 2^n * n^{-0} = 0`. -/
theorem lemma_technical_counterexample_c_zero :
    let u : ℕ → ℝ := fun n ↦ if n = 1 then 1 else 0
    (u ~[atTop] fun n : ℕ ↦ (0 : ℝ) * (2 : ℝ) ^ n * (n : ℝ) ^ (-(0 : ℝ))) ∧
    ¬ ((fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, u k) ~[atTop]
        fun n : ℕ ↦
          (0 : ℝ) * ((2 : ℝ) / ((2 : ℝ) - 1)) * (2 : ℝ) ^ n * (n : ℝ) ^ (-(0 : ℝ))) := by
  dsimp only
  simp only [zero_mul]
  constructor
  · change (fun n : ℕ ↦ if n = 1 then (1 : ℝ) else 0) ~[atTop] 0
    rw [isEquivalent_zero_iff_eventually_zero]
    filter_upwards [eventually_ge_atTop 2] with n hn
    simp [show n ≠ 1 by omega]
  · change ¬ ((fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, if k = 1 then (1 : ℝ) else 0) ~[atTop] 0)
    rw [isEquivalent_zero_iff_eventually_zero]
    intro hev
    rw [Filter.EventuallyEq, Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    have h1 := hN (max N 1) (le_max_left _ _)
    have hsum : ∑ k ∈ Finset.Icc 1 (max N 1), (if k = 1 then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_ite_eq']
      simp
    rw [hsum] at h1
    norm_num at h1

/-- For any real exponent `p : ℝ` and ratio `0 < r < 1`, `(n : ℝ) ^ p * r ^ n → 0`. -/
private theorem tendsto_rpow_mul_pow_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (p : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ p * r ^ n) atTop (𝓝 0) := by
  set k : ℕ := Nat.ceil (max 0 p)
  have hpk : p ≤ (k : ℝ) := (le_max_right 0 p).trans (Nat.le_ceil _)
  have hdom : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * r ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one k hr0.le hr1
  refine squeeze_zero' ?_ ?_ hdom
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hrpow_le : (n : ℝ) ^ p ≤ (n : ℝ) ^ k := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hn_ge1 hpk
    exact mul_le_mul_of_nonneg_right hrpow_le (pow_nonneg hr0.le n)

/-- Exact ratio convergence for the model geometric-polynomial sum (`d > 1`, `α : ℝ`):
`((∑_{k=1}^n d^k k^{-α}) / (d^n n^{-α})) → d / (d - 1)` as `n → ∞`. -/
private theorem tendsto_sum_geom_rpow_ratio {d α : ℝ} (hd : 1 < d) :
    Tendsto (fun n : ℕ ↦
      (∑ k ∈ Finset.Icc 1 n, d ^ k * (k : ℝ) ^ (-α)) / (d ^ n * (n : ℝ) ^ (-α)))
      atTop (𝓝 (d / (d - 1))) := by
  have hd_pos : 0 < d := by linarith
  have hd_inv_pos : 0 < d⁻¹ := inv_pos.mpr hd_pos
  have hd_inv_lt : d⁻¹ < 1 := inv_lt_one_of_one_lt₀ hd
  have hgeom_sum : ∑' j : ℕ, (d⁻¹) ^ j = d / (d - 1) := by
    rw [tsum_geometric_of_lt_one hd_inv_pos.le hd_inv_lt]
    field_simp [(sub_ne_zero.mpr hd.ne')]
  have hgeom_summable : Summable (fun j : ℕ ↦ (d⁻¹) ^ j) :=
    summable_geometric_of_lt_one hd_inv_pos.le hd_inv_lt
  have hrew : ∀ n : ℕ, n ≥ 1 →
      (∑ k ∈ Finset.Icc 1 n, d ^ k * (k : ℝ) ^ (-α)) / (d ^ n * (n : ℝ) ^ (-α)) =
      ∑ j ∈ Finset.range n, (d⁻¹) ^ j * (1 - (j : ℝ) / (n : ℝ)) ^ (-α) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [Finset.sum_div]
    refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      simp only [Finset.mem_range]
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      exact ⟨n - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk.1
      have hpow' : d ^ k / d ^ n = (d⁻¹) ^ (n - k) := by
        have hsub : d ^ n = d ^ k * d ^ (n - k) := by
          rw [← pow_add, Nat.add_sub_cancel' hk.2]
        rw [hsub, inv_pow, div_eq_mul_inv, mul_inv, ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero k hd_pos.ne'), one_mul]
      have hrpow :
          (k : ℝ) ^ (-α) / (n : ℝ) ^ (-α) = (1 - ((n - k : ℕ) : ℝ) / (n : ℝ)) ^ (-α) := by
        rw [← Real.div_rpow hk_pos.le hn_pos.le]
        congr 1
        rw [Nat.cast_sub hk.2]
        field_simp [hn_pos.ne']
        ring
      rw [mul_div_mul_comm, hpow', hrpow]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail_tend : Tendsto (fun J ↦ ∑' j : ℕ, (d⁻¹) ^ (j + J)) atTop (𝓝 0) := by
    have : (fun J : ℕ ↦ ∑' j : ℕ, (d⁻¹) ^ (j + J)) = fun J ↦ (d⁻¹) ^ J * (d / (d - 1)) := by
      ext J
      rw [show (fun j : ℕ ↦ (d⁻¹) ^ (j + J)) = fun j ↦ (d⁻¹) ^ J * (d⁻¹) ^ j by
          ext j; rw [pow_add, mul_comm],
        tsum_mul_left, hgeom_sum]
    rw [this]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hd_inv_pos.le hd_inv_lt).mul_const
      (d / (d - 1))
  set Cα : ℝ := max 1 (2 ^ |α|)
  have hCα_pos : 0 < Cα := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCα_ge : ∀ x : ℝ, (1 / 2 : ℝ) ≤ x → x ≤ 1 → x ^ (-α) ≤ Cα := by
    intro x hx1 hx2
    by_cases hα : 0 ≤ α
    · have h1 : x ^ (-α) ≤ (1 / 2 : ℝ) ^ (-α) := by
        rw [Real.rpow_neg (by linarith), Real.rpow_neg (by norm_num)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) α)
          (Real.rpow_le_rpow (by norm_num) hx1 hα)
      have h2 : (1 / 2 : ℝ) ^ (-α) = 2 ^ |α| := by
        rw [abs_of_nonneg hα, one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num),
          inv_inv]
      exact h1.trans (h2 ▸ le_max_right _ _)
    · push Not at hα
      have hneg : 0 ≤ -α := by linarith
      have h1 : x ^ (-α) ≤ (1 : ℝ) ^ (-α) :=
        Real.rpow_le_rpow (by linarith) hx2 hneg
      rw [Real.one_rpow] at h1
      exact h1.trans (le_max_left _ _)
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp htail_tend) (ε / (4 * (Cα + 1))) (by positivity)
  have hJ_tail : ∑' j : ℕ, (d⁻¹) ^ (j + J) < ε / (4 * (Cα + 1)) := by
    have h := hJ J le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity)] at h
    exact h
  have hpref_tend : Tendsto (fun n : ℕ ↦
      ∑ j ∈ Finset.range J, (d⁻¹) ^ j * (1 - (j : ℝ) / (n : ℝ)) ^ (-α))
      atTop (𝓝 (∑ j ∈ Finset.range J, (d⁻¹) ^ j)) := by
    suffices ∀ M : ℕ, Tendsto (fun n : ℕ ↦
        ∑ j ∈ Finset.range M, (d⁻¹) ^ j * (1 - (j : ℝ) / (n : ℝ)) ^ (-α))
        atTop (𝓝 (∑ j ∈ Finset.range M, (d⁻¹) ^ j)) from this J
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
      simp only [Finset.sum_range_succ]
      refine ih.add ?_
      have h1 : Tendsto (fun n : ℕ ↦ 1 - (m : ℝ) / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      simp only [sub_zero] at h1
      have h2 : Tendsto (fun n : ℕ ↦ (1 - (m : ℝ) / (n : ℝ)) ^ (-α)) atTop (𝓝 1) := by
        have h := (Real.continuousAt_rpow_const 1 (-α) (Or.inl one_ne_zero)).tendsto.comp h1
        rw [Real.one_rpow] at h
        exact h
      simpa only [mul_one] using h2.const_mul ((d⁻¹) ^ m)
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hpref_tend) (ε / 4) (by positivity)
  have hsqrt_pos : 0 < √d := Real.sqrt_pos.mpr hd_pos
  have hsqrt_gt1 : 1 < √d := by rw [Real.lt_sqrt zero_le_one]; linarith
  have hfar_tend : Tendsto (fun n : ℕ ↦
      √d * ((n : ℝ) ^ (1 + |α|) * ((√d)⁻¹) ^ n)) atTop (𝓝 0) := by
    have h0 := tendsto_rpow_mul_pow_zero (inv_pos.mpr hsqrt_pos) (inv_lt_one_of_one_lt₀ hsqrt_gt1)
      (1 + |α|)
    simpa using h0.const_mul √d
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hfar_tend) (ε / 4) (by positivity)
  refine ⟨max (max N₁ N₂) (2 * J + 2), fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnJ : 2 * J + 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  rw [hrew n (by omega)]
  -- Split `range n = range J ∪ Ico J (n / 2) ∪ Ico (n / 2) n`.
  set f : ℕ → ℝ := fun j ↦ (d⁻¹) ^ j * (1 - (j : ℝ) / (n : ℝ)) ^ (-α)
  have hsplit1 : ∑ j ∈ Finset.range n, f j =
      (∑ j ∈ Finset.range J, f j) + (∑ j ∈ Finset.Ico J (n / 2), f j) +
      (∑ j ∈ Finset.Ico (n / 2) n, f j) := by
    have h1 : Finset.range n = Finset.range (n / 2) ∪ Finset.Ico (n / 2) n := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have h2 : Finset.range (n / 2) = Finset.range J ∪ Finset.Ico J (n / 2) := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hd1 : Disjoint (Finset.range (n / 2)) (Finset.Ico (n / 2) n) := by
      rw [Finset.disjoint_left]
      intro j ha hb; simp only [Finset.mem_range, Finset.mem_Ico] at ha hb; omega
    have hd2 : Disjoint (Finset.range J) (Finset.Ico J (n / 2)) := by
      rw [Finset.disjoint_left]
      intro j ha hb; simp only [Finset.mem_range, Finset.mem_Ico] at ha hb; omega
    rw [h1, Finset.sum_union hd1, h2, Finset.sum_union hd2]
  have hgeom_split : d / (d - 1) =
      (∑ j ∈ Finset.range J, (d⁻¹) ^ j) + ∑' j : ℕ, (d⁻¹) ^ (j + J) := by
    rw [← hgeom_sum]
    exact (hgeom_summable.sum_add_tsum_nat_add J).symm
  -- Bound part 1: prefix difference `< ε / 4`.
  have hpart1 : |∑ j ∈ Finset.range J, f j - ∑ j ∈ Finset.range J, (d⁻¹) ^ j| < ε / 4 := by
    simpa [Real.dist_eq, f] using hN₁ n hn1
  -- Bound part 2: geometric tail `< ε / 4`.
  have hpart2 : |∑' j : ℕ, (d⁻¹) ^ (j + J)| < ε / 4 := by
    rw [abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity)]
    have hC1 : (1 : ℝ) ≤ Cα + 1 := by linarith
    calc ∑' j : ℕ, (d⁻¹) ^ (j + J) < ε / (4 * (Cα + 1)) := hJ_tail
      _ ≤ ε / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  -- Bound part 3: mid-tail `Ico J (n / 2)` `< ε / 4`.
  have hpart3 : |∑ j ∈ Finset.Ico J (n / 2), f j| < ε / 4 := by
    have hnonneg : ∀ j ∈ Finset.Ico J (n / 2), 0 ≤ f j := fun j hj ↦ by
      have hjlt : j < n := by simp only [Finset.mem_Ico] at hj; omega
      have hpos : 0 < 1 - (j : ℝ) / (n : ℝ) := by
        rw [sub_pos, div_lt_one hn_pos]; exact_mod_cast hjlt
      exact mul_nonneg (pow_nonneg hd_inv_pos.le j) (Real.rpow_nonneg hpos.le (-α))
    rw [abs_of_nonneg (Finset.sum_nonneg hnonneg)]
    have hle_sum : ∑ j ∈ Finset.Ico J (n / 2), f j ≤
        Cα * ∑ j ∈ Finset.Ico J (n / 2), (d⁻¹) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      simp only [Finset.mem_Ico] at hj
      have hhalf : (1 / 2 : ℝ) ≤ 1 - (j : ℝ) / (n : ℝ) := by
        have h2j : (2 : ℝ) * (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * j ≤ n)
        have hdiv : (j : ℝ) / (n : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
        linarith
      have hle1 : 1 - (j : ℝ) / (n : ℝ) ≤ 1 := by
        have : 0 ≤ (j : ℝ) / (n : ℝ) := by positivity
        linarith
      calc f j = (d⁻¹) ^ j * (1 - (j : ℝ) / (n : ℝ)) ^ (-α) := rfl
        _ ≤ (d⁻¹) ^ j * Cα := mul_le_mul_of_nonneg_left (hCα_ge _ hhalf hle1) (by positivity)
        _ = Cα * (d⁻¹) ^ j := mul_comm _ _
    have hsum_tail : ∑ j ∈ Finset.Ico J (n / 2), (d⁻¹) ^ j ≤ ∑' j : ℕ, (d⁻¹) ^ (j + J) := by
      have hshift : ∑ j ∈ Finset.Ico J (n / 2), (d⁻¹) ^ j =
          ∑ j ∈ Finset.range (n / 2 - J), (d⁻¹) ^ (j + J) := by
        refine Finset.sum_bij (fun j _ ↦ j - J) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Ico] at hj₁ hj₂; omega
        · intro k hk; simp only [Finset.mem_range] at hk
          exact ⟨k + J, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; simp only [Finset.mem_Ico] at hj; congr 1; omega
      rw [hshift]
      exact (hgeom_summable.comp_injective (add_left_injective J)).sum_le_tsum
        (Finset.range (n / 2 - J)) (fun _ _ ↦ by positivity)
    calc ∑ j ∈ Finset.Ico J (n / 2), f j
        ≤ Cα * ∑' j : ℕ, (d⁻¹) ^ (j + J) :=
          hle_sum.trans (mul_le_mul_of_nonneg_left hsum_tail hCα_pos.le)
      _ < Cα * (ε / (4 * (Cα + 1))) := mul_lt_mul_of_pos_left hJ_tail hCα_pos
      _ ≤ ε / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  -- Bound part 4: far tail `Ico (n / 2) n` `< ε / 4`.
  have hpart4 : |∑ j ∈ Finset.Ico (n / 2) n, f j| < ε / 4 := by
    have hnonneg : ∀ j ∈ Finset.Ico (n / 2) n, 0 ≤ f j := fun j hj ↦ by
      have hjlt : j < n := (Finset.mem_Ico.mp hj).2
      have hpos : 0 < 1 - (j : ℝ) / (n : ℝ) := by
        rw [sub_pos, div_lt_one hn_pos]; exact_mod_cast hjlt
      exact mul_nonneg (pow_nonneg hd_inv_pos.le j) (Real.rpow_nonneg hpos.le (-α))
    rw [abs_of_nonneg (Finset.sum_nonneg hnonneg)]
    have hterm : ∀ j ∈ Finset.Ico (n / 2) n,
        f j ≤ (d⁻¹) ^ (n / 2) * (n : ℝ) ^ |α| := fun j hj ↦ by
      simp only [Finset.mem_Ico] at hj
      have hinv_le : (d⁻¹) ^ j ≤ (d⁻¹) ^ (n / 2) :=
        pow_le_pow_of_le_one hd_inv_pos.le hd_inv_lt.le hj.1
      have hx_lo : (n : ℝ)⁻¹ ≤ 1 - (j : ℝ) / (n : ℝ) := by
        have hj1 : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ n)
        rw [inv_eq_one_div]
        have : (1 : ℝ) / (n : ℝ) + (j : ℝ) / (n : ℝ) ≤ 1 := by
          rw [← add_div, div_le_one hn_pos]; linarith
        linarith
      have hx_hi : 1 - (j : ℝ) / (n : ℝ) ≤ 1 := by
        have : 0 ≤ (j : ℝ) / (n : ℝ) := by positivity
        linarith
      have hx_pos : 0 < 1 - (j : ℝ) / (n : ℝ) := lt_of_lt_of_le (inv_pos.mpr hn_pos) hx_lo
      have hrpow_le : (1 - (j : ℝ) / (n : ℝ)) ^ (-α) ≤ (n : ℝ) ^ |α| := by
        by_cases hα : 0 ≤ α
        · have h1 : (1 - (j : ℝ) / (n : ℝ)) ^ (-α) ≤ ((n : ℝ)⁻¹) ^ (-α) := by
            rw [Real.rpow_neg hx_pos.le, Real.rpow_neg (inv_pos.mpr hn_pos).le]
            exact inv_anti₀ (Real.rpow_pos_of_pos (inv_pos.mpr hn_pos) α)
              (Real.rpow_le_rpow (inv_pos.mpr hn_pos).le hx_lo hα)
          have h2 : ((n : ℝ)⁻¹) ^ (-α) = (n : ℝ) ^ |α| := by
            rw [abs_of_nonneg hα, Real.inv_rpow hn_pos.le, Real.rpow_neg hn_pos.le, inv_inv]
          exact h1.trans h2.le
        · push Not at hα
          have h1 : (1 - (j : ℝ) / (n : ℝ)) ^ (-α) ≤ (1 : ℝ) ^ (-α) :=
            Real.rpow_le_rpow hx_pos.le hx_hi (by linarith)
          rw [Real.one_rpow] at h1
          exact h1.trans (Real.one_le_rpow hn_ge1 (abs_nonneg α))
      exact mul_le_mul hinv_le hrpow_le (Real.rpow_nonneg hx_pos.le _) (by positivity)
    have hpow_sqrt : (d⁻¹) ^ (n / 2) ≤ √d * ((√d)⁻¹) ^ n := by
      have hsq : (d⁻¹) = ((√d)⁻¹) ^ 2 := by
        rw [inv_pow, Real.sq_sqrt hd_pos.le]
      rw [hsq, ← pow_mul]
      have hexp : n ≤ 2 * (n / 2) + 1 := by omega
      have h1 : ((√d)⁻¹) ^ n ≤ ((√d)⁻¹) ^ (2 * (n / 2)) * 1 := by
        rw [mul_one]
        exact pow_le_pow_of_le_one (inv_pos.mpr hsqrt_pos).le
          (inv_lt_one_of_one_lt₀ hsqrt_gt1).le (by omega)
      have h2 : ((√d)⁻¹) ^ (2 * (n / 2) + 1) ≤ ((√d)⁻¹) ^ n :=
        pow_le_pow_of_le_one (inv_pos.mpr hsqrt_pos).le
          (inv_lt_one_of_one_lt₀ hsqrt_gt1).le hexp
      rw [pow_succ] at h2
      have hmul := mul_le_mul_of_nonneg_left h2 hsqrt_pos.le
      calc ((√d)⁻¹) ^ (2 * (n / 2))
          = √d * (((√d)⁻¹) ^ (2 * (n / 2)) * (√d)⁻¹) := by
            rw [mul_comm √d, mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', mul_one]
        _ ≤ √d * ((√d)⁻¹) ^ n := hmul
    have hcard_le : ((Finset.Ico (n / 2) n).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show (Finset.Ico (n / 2) n).card ≤ n by simp)
    have hsum_le : ∑ j ∈ Finset.Ico (n / 2) n, f j ≤
        √d * ((n : ℝ) ^ (1 + |α|) * ((√d)⁻¹) ^ n) := by
      calc ∑ j ∈ Finset.Ico (n / 2) n, f j
          ≤ ∑ _j ∈ Finset.Ico (n / 2) n, ((d⁻¹) ^ (n / 2) * (n : ℝ) ^ |α|) :=
            Finset.sum_le_sum hterm
        _ = ((Finset.Ico (n / 2) n).card : ℝ) * ((d⁻¹) ^ (n / 2) * (n : ℝ) ^ |α|) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * ((√d * ((√d)⁻¹) ^ n) * (n : ℝ) ^ |α|) := by
            gcongr
        _ = √d * (((n : ℝ) * (n : ℝ) ^ |α|) * ((√d)⁻¹) ^ n) := by ring
        _ = √d * ((n : ℝ) ^ (1 + |α|) * ((√d)⁻¹) ^ n) := by
            rw [Real.rpow_add hn_pos, Real.rpow_one]
    have hlt_far : √d * ((n : ℝ) ^ (1 + |α|) * ((√d)⁻¹) ^ n) < ε / 4 := by
      have h := hN₂ n hn2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      exact h
    exact lt_of_le_of_lt hsum_le hlt_far
  -- Combine all four bounds by triangle inequality.
  rw [Real.dist_eq, hsplit1, hgeom_split]
  have hrearr :
      (∑ j ∈ Finset.range J, f j + ∑ j ∈ Finset.Ico J (n / 2), f j +
        ∑ j ∈ Finset.Ico (n / 2) n, f j) -
        (∑ j ∈ Finset.range J, (d⁻¹) ^ j + ∑' j : ℕ, (d⁻¹) ^ (j + J)) =
      (∑ j ∈ Finset.range J, f j - ∑ j ∈ Finset.range J, (d⁻¹) ^ j) +
        (∑ j ∈ Finset.Ico J (n / 2), f j) + (∑ j ∈ Finset.Ico (n / 2) n, f j) -
        (∑' j : ℕ, (d⁻¹) ^ (j + J)) := by ring
  rw [hrearr]
  have htri1 := abs_sub
    ((∑ j ∈ Finset.range J, f j - ∑ j ∈ Finset.range J, (d⁻¹) ^ j) +
      ∑ j ∈ Finset.Ico J (n / 2), f j + ∑ j ∈ Finset.Ico (n / 2) n, f j)
    (∑' j : ℕ, (d⁻¹) ^ (j + J))
  have htri2 := abs_add_le
    ((∑ j ∈ Finset.range J, f j - ∑ j ∈ Finset.range J, (d⁻¹) ^ j) +
      ∑ j ∈ Finset.Ico J (n / 2), f j)
    (∑ j ∈ Finset.Ico (n / 2) n, f j)
  have htri3 := abs_add_le
    (∑ j ∈ Finset.range J, f j - ∑ j ∈ Finset.range J, (d⁻¹) ^ j)
    (∑ j ∈ Finset.Ico J (n / 2), f j)
  linarith

/-- **Sharp Repair of Lemma 2 (`lemma:technical`, `main.tex:754-756`)**:
For any `c > 0`, `α : ℝ`, and `d > 1`, if `u_n ~ c * d^n * n^{-α}` as `n → ∞`, then
`∑_{k=1}^n u_k ~ c * (d / (d - 1)) * d^n * n^{-α}`. -/
theorem lemma_technical_repaired {u : ℕ → ℝ} {c α d : ℝ}
    (hc : 0 < c) (hd : 1 < d)
    (hu : u ~[atTop] fun n : ℕ ↦ c * d ^ n * (n : ℝ) ^ (-α)) :
    (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, u k) ~[atTop]
      fun n : ℕ ↦ c * (d / (d - 1)) * d ^ n * (n : ℝ) ^ (-α) := by
  have hd_pos : 0 < d := by linarith
  have hfac_pos : 0 < d / (d - 1) := div_pos hd_pos (by linarith)
  let v : ℕ → ℝ := fun n ↦ c * d ^ n * (n : ℝ) ^ (-α)
  have hv_pos : ∀ n ≥ 1, 0 < v n := fun n hn ↦ by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    dsimp only [v]
    positivity
  -- Show `(∑_{k=1}^n u k) / v n → d / (d - 1)`.
  have hratio : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, u k) / v n)
      atTop (𝓝 (d / (d - 1))) := by
    have hv_sum_ratio : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, v k) / v n)
        atTop (𝓝 (d / (d - 1))) := by
      have heq : (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, v k) / v n) =ᶠ[atTop]
          fun n : ℕ ↦
            (∑ k ∈ Finset.Icc 1 n, d ^ k * (k : ℝ) ^ (-α)) / (d ^ n * (n : ℝ) ^ (-α)) := by
        filter_upwards [eventually_ge_atTop 1] with n _
        dsimp only [v]
        simp_rw [mul_assoc c]
        rw [← Finset.mul_sum, mul_div_mul_left _ _ hc.ne']
      exact (tendsto_sum_geom_rpow_ratio hd).congr' heq.symm
    have hv_inv_zero : Tendsto (fun n : ℕ ↦ (v n)⁻¹) atTop (𝓝 0) := by
      have heq : (fun n : ℕ ↦ (v n)⁻¹) =ᶠ[atTop]
          fun n : ℕ ↦ c⁻¹ * ((n : ℝ) ^ α * (d⁻¹) ^ n) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        dsimp only [v]
        rw [mul_inv, mul_inv, inv_pow, Real.rpow_neg hn_pos.le, inv_inv]
        ring
      have h0 :=
        (tendsto_rpow_mul_pow_zero (inv_pos.mpr hd_pos) (inv_lt_one_of_one_lt₀ hd) α).const_mul c⁻¹
      simpa using h0.congr' heq.symm
    have huv_tend : Tendsto (fun n : ℕ ↦ u n / v n) atTop (𝓝 1) := by
      refine (isEquivalent_iff_tendsto_one ?_).mp hu
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact (hv_pos n hn).ne'
    rw [Metric.tendsto_atTop]
    intro ε hε
    set L := d / (d - 1)
    set δ := min (1 : ℝ) (ε / (3 * (L + 1)))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp huv_tend) δ hδ_pos
    set M := max N₀ 1
    set C₀ : ℝ := |∑ k ∈ Finset.Icc 1 (M - 1), (u k - v k)|
    have hconst_tend : Tendsto (fun n : ℕ ↦ C₀ * (v n)⁻¹) atTop (𝓝 0) := by
      simpa using hv_inv_zero.const_mul C₀
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hconst_tend) (ε / 3) (by positivity)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hv_sum_ratio) (min (ε / 3) 1)
      (lt_min (by positivity) zero_lt_one)
    refine ⟨max (max M N₁) N₂, fun n hn ↦ ?_⟩
    have hnM : M ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
    have hvn : 0 < v n := hv_pos n (le_trans (le_max_right _ _) hnM)
    have hdiff_split : ∑ k ∈ Finset.Icc 1 n, (u k - v k) =
        (∑ k ∈ Finset.Icc 1 (M - 1), (u k - v k)) + ∑ k ∈ Finset.Icc M n, (u k - v k) := by
      have hu_set : Finset.Icc 1 n = Finset.Icc 1 (M - 1) ∪ Finset.Icc M n := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]
        have : 1 ≤ M := le_max_right _ _
        omega
      have hdisj : Disjoint (Finset.Icc 1 (M - 1)) (Finset.Icc M n) := by
        rw [Finset.disjoint_left]; intro k ha hb
        simp only [Finset.mem_Icc] at ha hb
        have : 1 ≤ M := le_max_right _ _
        omega
      rw [hu_set, Finset.sum_union hdisj]
    have htail_bound : |∑ k ∈ Finset.Icc M n, (u k - v k)| ≤
        δ * ∑ k ∈ Finset.Icc 1 n, v k := by
      calc |∑ k ∈ Finset.Icc M n, (u k - v k)|
          ≤ ∑ k ∈ Finset.Icc M n, |u k - v k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Icc M n, δ * v k := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            simp only [Finset.mem_Icc] at hk
            have hk0 : N₀ ≤ k := le_trans (le_max_left _ _) hk.1
            have hvk : 0 < v k := hv_pos k (le_trans (le_max_right _ _) hk.1)
            have hdist := hN₀ k hk0
            rw [Real.dist_eq] at hdist
            have hsub : |u k - v k| = |u k / v k - 1| * v k := by
              rw [show u k - v k = (u k / v k - 1) * v k by field_simp [hvk.ne'],
                abs_mul, abs_of_pos hvk]
            rw [hsub]
            exact mul_le_mul_of_nonneg_right hdist.le hvk.le
        _ = δ * ∑ k ∈ Finset.Icc M n, v k := (Finset.mul_sum ..).symm
        _ ≤ δ * ∑ k ∈ Finset.Icc 1 n, v k := by
            refine mul_le_mul_of_nonneg_left ?_ hδ_pos.le
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k hk _ ↦
              (hv_pos k (Finset.mem_Icc.mp hk).1).le
            intro k hk; simp only [Finset.mem_Icc] at hk ⊢
            have : 1 ≤ M := le_max_right _ _
            omega
    have hS_dist := hN₂ n hn2
    rw [Real.dist_eq] at hS_dist
    have hS_lt_eps : |(∑ k ∈ Finset.Icc 1 n, v k) / v n - L| < ε / 3 :=
      lt_of_lt_of_le hS_dist (min_le_left _ _)
    have hS_le_L1 : (∑ k ∈ Finset.Icc 1 n, v k) / v n ≤ L + 1 := by
      have := lt_of_lt_of_le hS_dist (min_le_right _ _)
      linarith [(abs_lt.mp this).2]
    have hconst_lt : C₀ / v n < ε / 3 := by
      have h := hN₁ n hn1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      simpa [div_eq_mul_inv] using h
    have htail_div : |∑ k ∈ Finset.Icc M n, (u k - v k)| / v n ≤ ε / 3 := by
      calc |∑ k ∈ Finset.Icc M n, (u k - v k)| / v n
          ≤ (δ * ∑ k ∈ Finset.Icc 1 n, v k) / v n :=
            div_le_div_of_nonneg_right htail_bound hvn.le
        _ = δ * ((∑ k ∈ Finset.Icc 1 n, v k) / v n) := mul_div_assoc _ _ _
        _ ≤ δ * (L + 1) := mul_le_mul_of_nonneg_left hS_le_L1 hδ_pos.le
        _ ≤ (ε / (3 * (L + 1))) * (L + 1) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = ε / 3 := by field_simp [show L + 1 ≠ 0 by positivity]
    rw [Real.dist_eq]
    have hrew_diff : (∑ k ∈ Finset.Icc 1 n, u k) / v n - L =
        ((∑ k ∈ Finset.Icc 1 n, v k) / v n - L) +
          (∑ k ∈ Finset.Icc 1 (M - 1), (u k - v k)) / v n +
          (∑ k ∈ Finset.Icc M n, (u k - v k)) / v n := by
      have hsum_eq : ∑ k ∈ Finset.Icc 1 n, u k =
          (∑ k ∈ Finset.Icc 1 n, v k) + ∑ k ∈ Finset.Icc 1 n, (u k - v k) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [hsum_eq, hdiff_split]
      field_simp [hvn.ne']
      ring
    rw [hrew_diff]
    have ht1 := abs_add_le
      (((∑ k ∈ Finset.Icc 1 n, v k) / v n - L) +
        (∑ k ∈ Finset.Icc 1 (M - 1), (u k - v k)) / v n)
      ((∑ k ∈ Finset.Icc M n, (u k - v k)) / v n)
    have ht2 := abs_add_le
      ((∑ k ∈ Finset.Icc 1 n, v k) / v n - L)
      ((∑ k ∈ Finset.Icc 1 (M - 1), (u k - v k)) / v n)
    rw [abs_div, abs_of_pos hvn] at ht1 ht2
    linarith
  -- Convert `((∑ u k) / v n) → d / (d - 1)` to `IsEquivalent`.
  refine (isEquivalent_iff_tendsto_one ?_).mpr ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact (mul_pos (mul_pos (mul_pos hc hfac_pos) (pow_pos hd_pos n))
      (Real.rpow_pos_of_pos hn_pos (-α))).ne'
  · have heq : (fun n : ℕ ↦
        (∑ k ∈ Finset.Icc 1 n, u k) / (c * (d / (d - 1)) * d ^ n * (n : ℝ) ^ (-α))) =
        fun n : ℕ ↦ ((∑ k ∈ Finset.Icc 1 n, u k) / v n) / (d / (d - 1)) := by
      ext n
      dsimp only [v]
      rw [div_div]
      congr 1
      ring
    change Tendsto
      (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, u k) / (c * (d / (d - 1)) * d ^ n * (n : ℝ) ^ (-α)))
      atTop (𝓝 1)
    rw [heq]
    simpa [div_self hfac_pos.ne'] using hratio.div_const (d / (d - 1))

end Lemma2

/-! ### 2. Proposition 4 (`prop:k`, `main.tex:746-748`): Unconditional Bound and Otter Derivation -/

section Prop4

/-- Elementary lower bound on `t_k` (`minNodesForWidth k`): for every `k ≥ 1` and every cutoff
`m : ℕ`, `(m + 1) * (k - b_m) ≤ t_k`. -/
theorem minNodesForWidth_ge_mul_sub {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    (m + 1) * (k - cumulTreeCount m) ≤ minNodesForWidth k := by
  obtain ⟨n, ⟨hlo, hhi⟩, _⟩ := existsUnique_cumulTreeCount_bracket hk
  rw [minNodesForWidth_eq_of_bracket hlo hhi]
  rcases le_or_gt n m with hnm | hmn
  · rcases eq_or_lt_of_le hnm with rfl | hlt
    · omega
    · have hle : k ≤ cumulTreeCount m :=
        hhi.trans (cumulTreeCount_strictMono.monotone (by omega))
      have h0 : k - cumulTreeCount m = 0 := Nat.sub_eq_zero_of_le hle
      rw [h0, mul_zero]
      exact Nat.zero_le _
  · have hsplit : Finset.Icc 1 n = Finset.Icc 1 m ∪ Finset.Icc (m + 1) n := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) n) := by
      rw [Finset.disjoint_left]; intro i ha hb; simp only [Finset.mem_Icc] at ha hb; omega
    have hb_diff : cumulTreeCount n - cumulTreeCount m =
        ∑ i ∈ Finset.Icc (m + 1) n, unlabeledTreeCount i := by
      have hsum : cumulTreeCount n =
          cumulTreeCount m + ∑ i ∈ Finset.Icc (m + 1) n, unlabeledTreeCount i := by
        rw [cumulTreeCount_eq_sum, cumulTreeCount_eq_sum, hsplit, Finset.sum_union hdisj]
      omega
    have hsum_ge : (m + 1) * (cumulTreeCount n - cumulTreeCount m) ≤
        ∑ i ∈ Finset.Icc 1 n, i * unlabeledTreeCount i := by
      rw [hb_diff, hsplit, Finset.sum_union hdisj, Finset.mul_sum]
      refine le_trans ?_ (Nat.le_add_left _ _)
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_ge : m + 1 ≤ i := (Finset.mem_Icc.mp hi).1
      exact Nat.mul_le_mul_right _ hi_ge
    have hrem_ge : (m + 1) * (k - cumulTreeCount n) ≤ (n + 1) * (k - cumulTreeCount n) :=
      Nat.mul_le_mul_right _ (by omega)
    have hbm_lt : cumulTreeCount m < cumulTreeCount n := cumulTreeCount_strictMono hmn
    have hadd : (m + 1) * (k - cumulTreeCount m) =
        (m + 1) * (cumulTreeCount n - cumulTreeCount m) + (m + 1) * (k - cumulTreeCount n) := by
      rw [← mul_add]
      congr 1
      omega
    omega

/-- Helper: `logPos (logPos x) ≤ logPos x` for every `x : ℝ`. -/
theorem logPos_logPos_le (x : ℝ) : logPos (logPos x) ≤ logPos x := by
  rw [logPos_eq_max]
  refine max_le (one_le_logPos x) ?_
  exact le_trans (Real.log_le_sub_one_of_pos (logPos_pos x)) (by linarith)

/-- **Unconditional Explicit Proposition 4 (`prop:k`, `main.tex:746-748`)**:
For every `k ≥ 1`, `k * (logPos k + logPos (logPos k)) ≤ 8 * t_k`, proved completely
unconditionally under standard Lean axioms via the elementary Dyck bound `b_m < 4 ^ m`. -/
theorem prop_k_explicit {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * (logPos (k : ℝ) + logPos (logPos (k : ℝ))) ≤ 8 * (minNodesForWidth k : ℝ) := by
  have hll : logPos (logPos (k : ℝ)) ≤ logPos (k : ℝ) := logPos_logPos_le (k : ℝ)
  suffices hmain : (k : ℝ) * logPos (k : ℝ) ≤ 4 * (minNodesForWidth k : ℝ) by
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  rcases lt_or_ge k 8 with hlt | hge
  · have htk : k ≤ minNodesForWidth k := by
      simpa using minNodesForWidth_ge_mul_sub hk 0
    have hlog_le : logPos (k : ℝ) ≤ 3 := by
      rw [logPos_eq_max]
      refine max_le (by norm_num) ?_
      have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ (3 : ℕ) := by exact_mod_cast (by omega : k ≤ 8)
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have h1 := Real.log_le_log hk_pos hk_le
      rw [Real.log_pow] at h1
      have hlog2 := Real.log_two_lt_d9
      norm_num at h1 ⊢
      linarith
    have htkR : (k : ℝ) ≤ (minNodesForWidth k : ℝ) := by exact_mod_cast htk
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  · set m := Nat.log 4 (k / 2)
    have hm1 : 1 ≤ m := by
      have h4 : 4 ≤ k / 2 := by omega
      exact Nat.le_log_of_pow_le (by norm_num) (by simpa using h4)
    have hbm_lt : cumulTreeCount m < 4 ^ m := cumulTreeCount_lt_four_pow m
    have hpow_le : 4 ^ m ≤ k / 2 := Nat.pow_log_le_self 4 (by omega)
    have hsub_ge : k / 2 ≤ k - cumulTreeCount m := by omega
    have htk_nat : (m + 1) * (k / 2) ≤ minNodesForWidth k :=
      (Nat.mul_le_mul_left (m + 1) hsub_ge).trans (minNodesForWidth_ge_mul_sub hk m)
    have htk_real : ((m + 1 : ℕ) : ℝ) * ((k : ℝ) / 2) ≤ (minNodesForWidth k : ℝ) := by
      have h2div : (k : ℝ) / 2 ≤ ((k - cumulTreeCount m : ℕ) : ℝ) := by
        have hnat : k ≤ 2 * (k - cumulTreeCount m) := by omega
        have hR : (k : ℝ) ≤ 2 * ((k - cumulTreeCount m : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hgeR : ((m + 1 : ℕ) : ℝ) * ((k - cumulTreeCount m : ℕ) : ℝ) ≤
          (minNodesForWidth k : ℝ) := by
        exact_mod_cast minNodesForWidth_ge_mul_sub hk m
      exact (mul_le_mul_of_nonneg_left h2div (by positivity)).trans hgeR
    have hlt_pow : k / 2 < 4 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) (k / 2)
    have hk_le_pow : k ≤ 2 * 4 ^ (m + 1) := by omega
    have hlog_le : logPos (k : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by
      rw [logPos_eq_max]
      refine max_le (by exact_mod_cast (by omega : 1 ≤ 2 * (m + 1))) ?_
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hk_leR : (k : ℝ) ≤ (2 : ℝ) ^ (2 * m + 3) := by
        have hnat : k ≤ 2 ^ (2 * m + 3) := by
          calc k ≤ 2 * 4 ^ (m + 1) := hk_le_pow
            _ = 2 * (2 ^ 2) ^ (m + 1) := by norm_num
            _ = 2 ^ (2 * m + 3) := by rw [← pow_mul]; ring
        exact_mod_cast hnat
      have h1 := Real.log_le_log hk_pos hk_leR
      rw [Real.log_pow] at h1
      have hlog2 := Real.log_two_lt_d9
      have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      push_cast at h1 ⊢
      nlinarith
    have hprod : (k : ℝ) * logPos (k : ℝ) ≤ 4 * (((m + 1 : ℕ) : ℝ) * ((k : ℝ) / 2)) := by
      have := mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg (α := ℝ) k)
      linarith
    linarith

/-- **Proposition 4 (`prop:k`, `main.tex:746-748`) in `IsBigO` form**:
`k * (ln k + ln ln k) = O(t_k)` as `k → ∞`, proved unconditionally under standard Lean axioms. -/
theorem prop_k_isBigO :
    (fun k : ℕ ↦ (k : ℝ) * (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)))) =O[atTop]
      (fun k : ℕ ↦ (minNodesForWidth k : ℝ)) := by
  refine IsBigO.of_bound 8 ?_
  filter_upwards [eventually_ge_atTop 3] with k hk
  have hk1 : 1 ≤ k := by omega
  have hlogk_ge1 : (1 : ℝ) ≤ Real.log (k : ℝ) := by
    have he : Real.exp 1 ≤ (k : ℝ) := by
      have h := Real.exp_one_lt_d9
      have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have := Real.log_le_log (Real.exp_pos 1) he
    simpa using this
  have hll_nonneg : 0 ≤ Real.log (Real.log (k : ℝ)) := Real.log_nonneg hlogk_ge1
  have hpos_lhs : 0 ≤ (k : ℝ) * (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ))) := by positivity
  rw [Real.norm_of_nonneg hpos_lhs, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have h1 : Real.log (k : ℝ) ≤ logPos (k : ℝ) := log_le_logPos _
  have h2 : Real.log (Real.log (k : ℝ)) ≤ logPos (logPos (k : ℝ)) := by
    have ha : Real.log (Real.log (k : ℝ)) ≤ Real.log (logPos (k : ℝ)) :=
      Real.log_le_log (by linarith) h1
    exact ha.trans (log_le_logPos _)
  have h3 := prop_k_explicit hk1
  have h4 : (k : ℝ) * (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ))) ≤
      (k : ℝ) * (logPos (k : ℝ) + logPos (logPos (k : ℝ))) :=
    mul_le_mul_of_nonneg_left (add_le_add h1 h2) (Nat.cast_nonneg _)
  exact h4.trans h3

/-- **Appendix A Otter-Asymptotic Derivation (`main.tex:772-781`)**:
Assuming Otter's (1948) asymptotic `a_n ~ c * d^n * n^{-3/2}` with `c > 0` and `d > 1`, Lemma 2
yields `b_n ~ c * (d/(d-1)) * d^n * n^{-3/2}`, `∑_{i=1}^n i * a_i ~ c * (d/(d-1)) * d^n * n^{-1/2}`,
and the exact limit
`(b_{n+1} * (ln b_{n+1} + ln ln b_{n+1})) / (∑_{i=1}^n i * a_i) → d * ln d`. -/
theorem otter_implies_prop_k_limit {c d : ℝ} (hc : 0 < c) (hd : 1 < d)
    (hotter : (fun n : ℕ ↦ (unlabeledTreeCount n : ℝ)) ~[atTop]
      fun n : ℕ ↦ c * d ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ))) :
    Tendsto (fun n : ℕ ↦
      ((cumulTreeCount (n + 1) : ℝ) *
        (Real.log (cumulTreeCount (n + 1) : ℝ) +
          Real.log (Real.log (cumulTreeCount (n + 1) : ℝ)))) /
      (∑ i ∈ Finset.Icc 1 n, ((i * unlabeledTreeCount i : ℕ) : ℝ)))
      atTop (𝓝 (d * Real.log d)) := by
  have hd_pos : 0 < d := by linarith
  have hlogd_pos : 0 < Real.log d := Real.log_pos hd
  have hfac_pos : 0 < c * (d / (d - 1)) := mul_pos hc (div_pos hd_pos (by linarith))
  -- Step 1: `b_n ~ c * (d / (d - 1)) * d^n * n^{-3/2}` by `lemma_technical_repaired`.
  have hb : (fun n : ℕ ↦ (cumulTreeCount n : ℝ)) ~[atTop]
      fun n : ℕ ↦ c * (d / (d - 1)) * d ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have h := lemma_technical_repaired hc hd hotter
    refine h.congr_left ?_
    filter_upwards with n
    rw [cumulTreeCount_eq_sum]
    push_cast
    rfl
  -- Step 2: `i * a_i ~ c * d^i * i^{-1/2}`, hence `∑ i * a_i ~ c * (d/(d-1)) * d^n * n^{-1/2}`.
  have hia : (fun n : ℕ ↦ ((n * unlabeledTreeCount n : ℕ) : ℝ)) ~[atTop]
      fun n : ℕ ↦ c * d ^ n * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hmul := (IsEquivalent.refl (u := fun n : ℕ ↦ (n : ℝ))).mul hotter
    refine (hmul.congr_left ?_).congr_right ?_
    · filter_upwards with n; push_cast; rfl
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      calc (n : ℝ) * (c * d ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ)))
          = c * d ^ n * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
            rw [Real.rpow_one]; ring
        _ = c * d ^ n * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_add hn_pos]; norm_num
  have hsum_ia : (fun n : ℕ ↦ ∑ i ∈ Finset.Icc 1 n, ((i * unlabeledTreeCount i : ℕ) : ℝ)) ~[atTop]
      fun n : ℕ ↦ c * (d / (d - 1)) * d ^ n * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
    lemma_technical_repaired hc hd hia
  -- Step 3: shift `hb` to `n + 1`.
  let g : ℕ → ℝ := fun n ↦ c * (d / (d - 1)) * d ^ (n + 1) * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))
  have hg_pos : ∀ n : ℕ, 0 < g n := fun n ↦ by
    have : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    dsimp only [g]; positivity
  have hb_ratio : Tendsto (fun n : ℕ ↦ (cumulTreeCount (n + 1) : ℝ) / g n) atTop (𝓝 1) := by
    have hb1 : Tendsto (fun n : ℕ ↦
        (cumulTreeCount n : ℝ) / (c * (d / (d - 1)) * d ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ))))
        atTop (𝓝 1) := by
      refine (isEquivalent_iff_tendsto_one ?_).mp hb
      filter_upwards [eventually_ge_atTop 1] with n hn
      have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      positivity
    exact hb1.comp (tendsto_add_atTop_nat 1)
  -- Step 4: `(log b_{n+1} + log log b_{n+1}) / (n + 1) → log d`.
  have hlog_div_n : Tendsto (fun n : ℕ ↦ Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
    have h1 := h0.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    refine h1.congr' ?_
    filter_upwards with n
    simp [Real.rpow_one]
  have hlog_g_div : Tendsto (fun n : ℕ ↦ Real.log (g n) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 (Real.log d)) := by
    have hrew : (fun n : ℕ ↦ Real.log (g n) / ((n + 1 : ℕ) : ℝ)) =
        fun n : ℕ ↦ Real.log (c * (d / (d - 1))) / ((n + 1 : ℕ) : ℝ) + Real.log d -
          (3 / 2 : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
      ext n
      have hnp : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      dsimp only [g]
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul hfac_pos.ne' (pow_pos hd_pos _).ne',
        Real.log_pow, Real.log_rpow hnp]
      field_simp [hnp.ne']
      ring
    rw [hrew]
    have h1 : Tendsto (fun n : ℕ ↦ Real.log (c * (d / (d - 1))) / ((n + 1 : ℕ) : ℝ))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have h3 : Tendsto (fun n : ℕ ↦ (3 / 2 : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))
        atTop (𝓝 0) := by simpa using hlog_div_n.const_mul (3 / 2 : ℝ)
    simpa using (h1.add tendsto_const_nhds).sub h3
  have hlog_b_div : Tendsto (fun n : ℕ ↦ Real.log (cumulTreeCount (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 (Real.log d)) := by
    have hlog_rat : Tendsto (fun n : ℕ ↦
        Real.log ((cumulTreeCount (n + 1) : ℝ) / g n) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have hnum : Tendsto (fun n : ℕ ↦ Real.log ((cumulTreeCount (n + 1) : ℝ) / g n))
          atTop (𝓝 0) := by
        have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hb_ratio
        rw [Real.log_one] at h
        exact h
      have hden : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa [div_eq_mul_inv] using hnum.mul hden
    have hsum := hlog_g_div.add hlog_rat
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards with n
    have hbpos : (0 : ℝ) < (cumulTreeCount (n + 1) : ℝ) := by
      have := le_cumulTreeCount (n + 1)
      exact_mod_cast (by omega : 0 < cumulTreeCount (n + 1))
    rw [Real.log_div hbpos.ne' (hg_pos n).ne']
    ring
  have hloglog_b_div : Tendsto (fun n : ℕ ↦
      Real.log (Real.log (cumulTreeCount (n + 1) : ℝ)) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hnum : Tendsto (fun n : ℕ ↦
        Real.log (Real.log (cumulTreeCount (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ))
        atTop (𝓝 0) := by
      have hl : Tendsto (fun n : ℕ ↦
          Real.log (Real.log (cumulTreeCount (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ)))
          atTop (𝓝 (Real.log (Real.log d))) :=
        (Real.continuousAt_log hlogd_pos.ne').tendsto.comp hlog_b_div
      have hden : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa [div_eq_mul_inv] using hl.mul hden
    have hsum := hnum.add hlog_div_n
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [hlog_b_div.eventually (Ioi_mem_nhds hlogd_pos)] with n hn
    have hnp : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hlb_pos : 0 < Real.log (cumulTreeCount (n + 1) : ℝ) := by
      have h := mul_pos hn hnp
      rwa [div_mul_cancel₀ _ hnp.ne'] at h
    rw [Real.log_div hlb_pos.ne' hnp.ne']
    ring
  -- Step 5: Assemble the full ratio `→ 1 * log d * d * 1 = d * log d`.
  have hsum_inv : Tendsto (fun n : ℕ ↦
      (c * (d / (d - 1)) * d ^ n * (n : ℝ) ^ (-(1 / 2 : ℝ))) /
        (∑ i ∈ Finset.Icc 1 n, ((i * unlabeledTreeCount i : ℕ) : ℝ))) atTop (𝓝 1) := by
    refine (isEquivalent_iff_tendsto_one ?_).mp hsum_ia.symm
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : (0 : ℝ) < ∑ i ∈ Finset.Icc 1 n, ((i * unlabeledTreeCount i : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ ∑ i ∈ Finset.Icc 1 n, ((i * unlabeledTreeCount i : ℕ) : ℝ) := by
        have hmem : (1 : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
        have hle := Finset.single_le_sum (f := fun i : ℕ ↦ ((i * unlabeledTreeCount i : ℕ) : ℝ))
          (fun _ _ ↦ Nat.cast_nonneg _) hmem
        simpa [unlabeledTreeCount_one] using hle
      linarith
    exact hpos.ne'
  have hmid : Tendsto (fun n : ℕ ↦
      (g n * ((n + 1 : ℕ) : ℝ)) / (c * (d / (d - 1)) * d ^ n * (n : ℝ) ^ (-(1 / 2 : ℝ))))
      atTop (𝓝 d) := by
    have hratio_n : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (-(1 / 2 : ℝ)))
        atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        have : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ))⁻¹) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        rw [add_zero] at this
        refine this.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        push_cast
        field_simp [hnp.ne']
      have h2 :=
        (Real.continuousAt_rpow_const 1 (-(1 / 2 : ℝ)) (Or.inl one_ne_zero)).tendsto.comp h1
      rw [Real.one_rpow] at h2
      exact h2
    have hmul := hratio_n.const_mul d
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hnp1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    dsimp only [g]
    have hr1 : ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * ((n + 1 : ℕ) : ℝ) =
        ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
      calc ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * ((n + 1 : ℕ) : ℝ)
          = ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
        _ = ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ) + 1) := (Real.rpow_add hnp1 _ _).symm
        _ = ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by norm_num
    rw [mul_assoc (c * (d / (d - 1)) * d ^ (n + 1)), hr1, pow_succ,
      Real.div_rpow hnp1.le hnp.le]
    field_simp [hfac_pos.ne', (pow_pos hd_pos n).ne', (Real.rpow_pos_of_pos hnp _).ne']
  have hlog_sum := hlog_b_div.add hloglog_b_div
  rw [add_zero] at hlog_sum
  have hfull := ((hb_ratio.mul hlog_sum).mul hmid).mul hsum_inv
  have hlim : 1 * Real.log d * d * 1 = d * Real.log d := by ring
  rw [hlim] at hfull
  refine hfull.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnp1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hgn : g n ≠ 0 := (hg_pos n).ne'
  have hvn : c * (d / (d - 1)) * d ^ n * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≠ 0 := by positivity
  field_simp [hnp1.ne', hgn, hvn]

end Prop4

/-! ### 3. Proposition 2 (`width_bound`, `main.tex:480-482`) and `p_{W(T)} = O(#T)` -/

section Prop2

/-- **Proposition 2 (`width_bound`, `main.tex:480-482`) — Guarded Explicit Form**:
For every finite rooted tree `(T, o)`,
`W(T) * (logPos W(T) + logPos (logPos W(T))) ≤ 16 * #T`
(and `≤ 8 * #T` whenever `2 ≤ #T`). -/
theorem prop_width_bound {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) :
    (treeWidth hT o : ℝ) *
        (logPos (treeWidth hT o : ℝ) + logPos (logPos (treeWidth hT o : ℝ))) ≤
      16 * (Fintype.card V : ℝ) := by
  have h1 := prop_k_explicit (one_le_treeWidth hT o)
  have h2 : minNodesForWidth (treeWidth hT o) ≤ 2 * Fintype.card V := by
    have hcard : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨o⟩
    have hadd := lemma_bound_add_one hT o
    omega
  have h2R : (minNodesForWidth (treeWidth hT o) : ℝ) ≤ 2 * (Fintype.card V : ℝ) := by
    exact_mod_cast h2
  linarith

/-- **Proposition 2 (`width_bound`, `main.tex:480-482`) — Exact `Real.log` Form**:
For every finite rooted tree `(T, o)` with `2 ≤ W(T)`,
`W(T) * (Real.log W(T) + Real.log (Real.log W(T))) ≤ 16 * #T`. -/
theorem prop_width_bound_log {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) (hw : 2 ≤ treeWidth hT o) :
    (treeWidth hT o : ℝ) *
        (Real.log (treeWidth hT o : ℝ) + Real.log (Real.log (treeWidth hT o : ℝ))) ≤
      16 * (Fintype.card V : ℝ) := by
  have hlog_pos : 0 < Real.log (treeWidth hT o : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < treeWidth hT o))
  have h1 : Real.log (treeWidth hT o : ℝ) ≤ logPos (treeWidth hT o : ℝ) := log_le_logPos _
  have h2 : Real.log (Real.log (treeWidth hT o : ℝ)) ≤
      logPos (logPos (treeWidth hT o : ℝ)) :=
    (Real.log_le_log hlog_pos h1).trans (log_le_logPos _)
  calc (treeWidth hT o : ℝ) *
          (Real.log (treeWidth hT o : ℝ) + Real.log (Real.log (treeWidth hT o : ℝ)))
      ≤ (treeWidth hT o : ℝ) *
          (logPos (treeWidth hT o : ℝ) + logPos (logPos (treeWidth hT o : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (Nat.cast_nonneg _)
    _ ≤ 16 * (Fintype.card V : ℝ) := prop_width_bound hT o

/-- **Linear Prime-Width Bound (`main.tex:557`)**:
For every finite rooted tree `(T, o)`, both `p_{W(T)}` and `p_{W(T) + 1}` are linearly bounded in
`#T`: `p_{W(T)} ≤ 64 * #T` and `p_{W(T) + 1} ≤ 128 * #T`. -/
theorem nthPrimeOne_treeWidth_le_card {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) :
    nthPrimeOne (treeWidth hT o) ≤ 64 * Fintype.card V ∧
      nthPrimeOne (treeWidth hT o + 1) ≤ 128 * Fintype.card V := by
  have hw1 : 1 ≤ treeWidth hT o := one_le_treeWidth hT o
  have hp_w : (nthPrimeOne (treeWidth hT o) : ℝ) ≤ 64 * (Fintype.card V : ℝ) := by
    have h1 := nthPrimeOne_le_four_mul_logPos hw1
    have h2 := prop_width_bound hT o
    have hll_nonneg : 0 ≤ (treeWidth hT o : ℝ) * logPos (logPos (treeWidth hT o : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg _) (logPos_pos _).le
    have h3 : (treeWidth hT o : ℝ) * logPos (treeWidth hT o : ℝ) ≤
        16 * (Fintype.card V : ℝ) := by linarith
    linarith
  have hp_w_nat : nthPrimeOne (treeWidth hT o) ≤ 64 * Fintype.card V := by exact_mod_cast hp_w
  have hp_succ : nthPrimeOne (treeWidth hT o + 1) ≤ 128 * Fintype.card V :=
    (nthPrimeOne_succ_le_two_mul hw1).trans (by omega)
  exact ⟨hp_w_nat, hp_succ⟩

end Prop2

end Papers.arxiv_2309_14441
