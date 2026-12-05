module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomislav Došlić, Luka Podrug, "Sweet
   division problems: from chocolate bars to honeycomb strips and back", arXiv:2304.12121,
   https://arxiv.org/abs/2304.12121. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.SingularityTransfer
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Papers.arxiv_2304_12121.Defs
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Basic

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2304_12121.ChocolateBars
import Papers.arxiv_2304_12121.HoneycombStrips

/-!
# Generating Functions, Darboux Singularity Transfer, and Expected Number of Parts

This module formalizes the bivariate and univariate generating functions for divisions of
$2 \times n$ rectangular chocolate bars and length-$n$ honeycomb strips, proves Darboux's
singularity transfer theorem on `PowerSeries.OnOpenDisc` for arbitrary non-natural real exponents,
and derives the asymptotic expected number of pieces in a uniformly random division of each strip
family under standard Lean axioms.

## Main declarations

- **Expected parts**: `rRectTotal_pos`, `dHexTotal_pos`, `rectTotalParts`, `expectedRectParts`,
  `expectedRectParts_eq_sum_div`, `expectedRectParts_eq_uniform_avg`, `hexTotalParts`,
  `expectedHexParts`, `expectedHexParts_eq_sum_div`, `expectedHexParts_eq_uniform_avg`.
- **Darboux singularity transfer**: `oneSubXPow`, `hasFPowerSeriesOnBall_one_sub_rpow`,
  `darboux_singularity_transfer`.
- **Chocolate bar generating functions & asymptotics**: `rectBivariateGF`, `rectUnivariateGF`,
  `rectTotalPartsGF`, `rectBivariateGF_mul_denom`, `rectBivariateGF_eq_mul_inv`,
  `rectUnivariateGF_mul_denom`, `sum_coeff_pderiv_rectBivariateGF`, `rectTotalPartsGF_mul_denom_sq`,
  `rRectTotal_asymptotic`, `rectTotalParts_asymptotic`, `expectedRectParts_asymptotic`.
- **Honeycomb strip generating functions & asymptotics**: `hexBivariateGF`, `hexUnivariateGF`,
  `hexTotalPartsGF`, `hexBivariateGF_mul_denom`, `hexBivariateGF_eq_mul_inv`,
  `hexUnivariateGF_mul_denom`, `sum_coeff_pderiv_hexBivariateGF`, `hexTotalPartsGF_mul_denom_sq`,
  `dHexTotal_asymptotic`, `hexTotalParts_asymptotic`, `expectedHexParts_asymptotic`.

## Source correspondence

Section 3 (`main.tex` lines 712–762, `\label{tm:darboux}`) and Section 4.1 (`main.tex` lines
1134–1158, `\label{exp_hex}`) of `main.tex` (`arXiv:2304.12121v1`).
-/

public section

namespace Papers.arxiv_2304_12121

open Finset Filter Asymptotics SimpleGraph
open scoped Nat Topology Asymptotics PowerSeries

/-! ### 1. Total and Expected Part Counts Under the Equilibrium Assumption -/

private lemma sum_card_parts_compositions {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    ∑ P ∈ G.compositions Finset.univ, #P.parts =
      ∑ k ∈ Finset.range (Fintype.card V + 1), k * #(G.compositionsExact Finset.univ k) := by
  have hmaps : ∀ P ∈ G.compositions (Finset.univ : Finset V),
      #P.parts ∈ Finset.range (#(Finset.univ : Finset V) + 1) :=
    fun P _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le P.card_parts_le_card)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.card_univ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (G.compositions Finset.univ).filter (fun P ↦ #P.parts = k) =
      G.compositionsExact Finset.univ k from (G.compositionsExact_def Finset.univ k).symm,
    Finset.sum_congr rfl fun P hP ↦ (mem_compositionsExact.mp hP).2,
    Finset.sum_const, smul_eq_mul, mul_comm]

/-- For every strip length `n`, there is at least one valid chocolate-bar division. -/
theorem rRectTotal_pos (n : ℕ) : 0 < rRectTotal n := by
  rw [rRectTotal_def]; exact Finset.card_pos.mpr ((chocolateGraph n).compositions_nonempty _)

/-- For every strip length `n`, there is at least one valid honeycomb-strip division. -/
theorem dHexTotal_pos (n : ℕ) : 0 < dHexTotal n := by
  rw [dHexTotal_def]; exact Finset.card_pos.mpr ((honeycombGraph n).compositions_nonempty _)

/-- Total number of pieces summed over all valid divisions of a $2 \times n$ chocolate bar. -/
noncomputable def rectTotalParts (n : ℕ) : ℕ :=
  ∑ P ∈ (chocolateGraph n).compositions Finset.univ, #P.parts

/-- Definitional unfolding of `rectTotalParts`. -/
theorem rectTotalParts_def (n : ℕ) :
    rectTotalParts n = ∑ P ∈ (chocolateGraph n).compositions Finset.univ, #P.parts := by rfl

/-- Grading decomposition $\sum_{P} |P| = \sum_{k=0}^{2n} k \, r_k(n)$ for chocolate bars. -/
theorem rectTotalParts_eq_sum (n : ℕ) :
    rectTotalParts n = ∑ k ∈ Finset.range (2 * n + 1), k * rRect n k := by
  rw [rectTotalParts_def, sum_card_parts_compositions,
    show Fintype.card (Fin n × Fin 2) = 2 * n by simp [Nat.mul_comm]]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [rRect_ofNat]

@[simp]
theorem rectTotalParts_zero : rectTotalParts 0 = 0 := by rw [rectTotalParts_eq_sum]; simp

/-- Expected number of pieces in a uniformly random division of a $2 \times n$ chocolate bar. -/
noncomputable def expectedRectParts (n : ℕ) : ℝ := (rectTotalParts n : ℝ) / (rRectTotal n : ℝ)

/-- Definitional unfolding of `expectedRectParts`. -/
theorem expectedRectParts_def (n : ℕ) :
    expectedRectParts n = (rectTotalParts n : ℝ) / (rRectTotal n : ℝ) := by rfl

/-- Weighted-sum formula $\mathbb{E}[\text{parts}] = (\sum_{k=1}^{2n} k \, r_k(n)) / r(n)$ for a
$2 \times n$ chocolate bar. -/
theorem expectedRectParts_eq_sum_div (n : ℕ) :
    expectedRectParts n =
      (∑ k ∈ Finset.Icc 1 (2 * n), (k : ℝ) * (rRect n k : ℝ)) / (rRectTotal n : ℝ) := by
  rw [expectedRectParts_def, rectTotalParts_eq_sum]; congr 1
  rw [Finset.range_eq_Ico, show Finset.Ico 0 (2 * n + 1) = insert 0 (Finset.Icc 1 (2 * n)) by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp), zero_mul, zero_add]
  push_cast; rfl

/-- Uniform-distribution expectation characterization of `expectedRectParts n` over the finite
set of valid divisions `(chocolateGraph n).compositions Finset.univ`. -/
theorem expectedRectParts_eq_uniform_avg (n : ℕ) :
    expectedRectParts n = (#((chocolateGraph n).compositions Finset.univ) : ℝ)⁻¹ *
      ∑ P ∈ (chocolateGraph n).compositions Finset.univ, (#P.parts : ℝ) := by
  rw [expectedRectParts_def, rectTotalParts_def, rRectTotal_def, div_eq_inv_mul]; push_cast; rfl

/-- Total number of pieces summed over all valid divisions of a length-$n$ honeycomb strip. -/
noncomputable def hexTotalParts (n : ℕ) : ℕ :=
  ∑ P ∈ (honeycombGraph n).compositions Finset.univ, #P.parts

/-- Definitional unfolding of `hexTotalParts`. -/
theorem hexTotalParts_def (n : ℕ) :
    hexTotalParts n = ∑ P ∈ (honeycombGraph n).compositions Finset.univ, #P.parts := by rfl

/-- Grading decomposition $\sum_{P} |P| = \sum_{k=0}^{n} k \, d_k(n)$ for honeycomb strips. -/
theorem hexTotalParts_eq_sum (n : ℕ) :
    hexTotalParts n = ∑ k ∈ Finset.range (n + 1), k * dHex n k := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [hexTotalParts]
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    rw [hexTotalParts_def, sum_card_parts_compositions, Fintype.card_fin]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [dHex_ofNat hn]

@[simp]
theorem hexTotalParts_zero : hexTotalParts 0 = 0 := by rw [hexTotalParts_eq_sum]; simp

/-- Expected number of pieces in a uniformly random division of a length-$n$ honeycomb strip. -/
noncomputable def expectedHexParts (n : ℕ) : ℝ := (hexTotalParts n : ℝ) / (dHexTotal n : ℝ)

/-- Definitional unfolding of `expectedHexParts`. -/
theorem expectedHexParts_def (n : ℕ) :
    expectedHexParts n = (hexTotalParts n : ℝ) / (dHexTotal n : ℝ) := by rfl

/-- Weighted-sum formula $\mathbb{E}[\text{parts}] = (\sum_{k=1}^{n} k \, d_k(n)) / d(n)$ for a
length-$n$ honeycomb strip. -/
theorem expectedHexParts_eq_sum_div (n : ℕ) :
    expectedHexParts n =
      (∑ k ∈ Finset.Icc 1 n, (k : ℝ) * (dHex n k : ℝ)) / (dHexTotal n : ℝ) := by
  rw [expectedHexParts_def, hexTotalParts_eq_sum]; congr 1
  rw [Finset.range_eq_Ico, show Finset.Ico 0 (n + 1) = insert 0 (Finset.Icc 1 n) by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp), zero_mul, zero_add]
  push_cast; rfl

/-- Uniform-distribution expectation characterization of `expectedHexParts n` over the finite
set of valid divisions `(honeycombGraph n).compositions Finset.univ`. -/
theorem expectedHexParts_eq_uniform_avg (n : ℕ) :
    expectedHexParts n = (#((honeycombGraph n).compositions Finset.univ) : ℝ)⁻¹ *
      ∑ P ∈ (honeycombGraph n).compositions Finset.univ, (#P.parts : ℝ) := by
  rw [expectedHexParts_def, hexTotalParts_def, dHexTotal_def, div_eq_inv_mul]; push_cast; rfl

/-! ### 2. Formal Binomial Power Series and Darboux's Singularity Transfer Theorem -/

/-- The real formal binomial power series $(1 - X)^\alpha$ with $n$-th coefficient
`Ring.multichoose (-α) n`. -/
noncomputable def oneSubXPow (α : ℝ) : ℝ⟦X⟧ := PowerSeries.mk fun n ↦ Ring.multichoose (-α) n

@[simp]
theorem coeff_oneSubXPow (α : ℝ) (n : ℕ) :
    PowerSeries.coeff n (oneSubXPow α) = Ring.multichoose (-α) n := PowerSeries.coeff_mk n _

/-- On the open unit interval $|x| < 1$, the real function $x \mapsto (1 - x)^\alpha$ has formal
Taylor series at $0$ given by `oneSubXPow α`. -/
theorem hasFPowerSeriesOnBall_one_sub_rpow (α : ℝ) :
    HasFPowerSeriesOnBall (fun x : ℝ ↦ (1 - x) ^ α)
      (.ofScalars ℝ fun n ↦ PowerSeries.coeff n (oneSubXPow α)) 0 1 := by
  simp only [coeff_oneSubXPow]
  refine (Real.hasFPowerSeriesOnBall_one_div_one_sub_rpow_multichoose (-α)).congr fun x hx ↦ ?_
  rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_one] at hx
  have hpos : 0 < 1 - x := by linarith [(abs_lt.mp hx).2]
  dsimp only; rw [one_div, ← Real.rpow_neg hpos.le, neg_neg]

private lemma oneSubXPow_zero : oneSubXPow 0 = 1 := by
  ext n; rw [coeff_oneSubXPow, neg_zero, PowerSeries.coeff_one]; rcases n with _ | n
  · simp [Ring.multichoose_eq_prod_range_div_factorial]
  · rw [Ring.multichoose_eq_prod_range_div_factorial, Finset.prod_range_succ']; simp
private lemma oneSubXPow_mul_one_sub_X (α : ℝ) :
    oneSubXPow α * (1 - PowerSeries.X) = oneSubXPow (α + 1) := by
  ext n; rw [mul_sub, mul_one, map_sub, coeff_oneSubXPow]; rcases n with _ | n
  · simp [coeff_oneSubXPow, Ring.multichoose_eq_prod_range_div_factorial]
  · rw [PowerSeries.coeff_succ_mul_X, coeff_oneSubXPow, coeff_oneSubXPow,
      Ring.multichoose_eq_prod_range_div_factorial, Ring.multichoose_eq_prod_range_div_factorial,
      Ring.multichoose_eq_prod_range_div_factorial, Finset.prod_range_succ,
      Finset.prod_range_succ' _ n, Nat.factorial_succ, Nat.cast_mul]
    have h1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [show ∏ k ∈ Finset.range n, (-(α + 1) + ((k + 1 : ℕ) : ℝ)) =
        ∏ k ∈ Finset.range n, (-α + (k : ℝ)) from
        Finset.prod_congr rfl fun k _ ↦ by push_cast; ring]; field_simp; push_cast; ring
private lemma oneSubXPow_mul_one_sub_X_pow (α : ℝ) (j : ℕ) :
    oneSubXPow α * (1 - PowerSeries.X) ^ j = oneSubXPow (α + (j : ℝ)) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ← mul_assoc, ih, oneSubXPow_mul_one_sub_X, Nat.cast_succ, add_assoc]
private lemma oneSubXPow_neg_nat_mul_pow (j : ℕ) :
    oneSubXPow (-(j : ℝ)) * (1 - PowerSeries.X) ^ j = 1 := by
  rw [oneSubXPow_mul_one_sub_X_pow, neg_add_cancel, oneSubXPow_zero]
private noncomputable def evalOne (g : ℝ⟦X⟧) : ℝ := ∑' n : ℕ, PowerSeries.coeff n g
private noncomputable def quotOneSub (g : ℝ⟦X⟧) : ℝ⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑' k : ℕ, PowerSeries.coeff (n + 1 + k) g

private lemma eq_C_evalOne_sub_one_sub_X_mul_quotOneSub {g : ℝ⟦X⟧} {R₀ : ℝ}
    (hg : g.OnOpenDisc R₀) (hR₀ : 1 < R₀) :
    g = PowerSeries.C (evalOne g) - (1 - PowerSeries.X) * quotOneSub g := by
  have hsumm : Summable fun n : ℕ ↦ PowerSeries.coeff n g := by
    simpa using hg.summable_coeff_mul_pow (t := (1 : ℝ)) (by simpa using hR₀)
  ext m; rcases m with _ | n
  · rw [map_sub, PowerSeries.coeff_zero_C, sub_mul, one_mul, map_sub,
      PowerSeries.coeff_zero_eq_constantCoeff_apply (PowerSeries.X * _), map_mul,
      PowerSeries.constantCoeff_X, zero_mul, sub_zero, quotOneSub, PowerSeries.coeff_mk, evalOne]
    have h0 := hsumm.tsum_eq_zero_add
    have hshift : (∑' k : ℕ, PowerSeries.coeff (0 + 1 + k) g) =
        ∑' k : ℕ, PowerSeries.coeff (k + 1) g := tsum_congr fun k ↦ by rw [zero_add, add_comm]
    linarith
  · rw [map_sub, PowerSeries.coeff_succ_C, zero_sub, sub_mul, one_mul, map_sub,
      PowerSeries.coeff_succ_X_mul, quotOneSub, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    have h0 := (((summable_nat_add_iff (n + 1)).mpr hsumm).congr fun k ↦ by
      rw [add_comm]).tsum_eq_zero_add
    have hshift : (∑' k : ℕ, PowerSeries.coeff (n + 1 + (k + 1)) g) =
        ∑' k : ℕ, PowerSeries.coeff (n + 1 + 1 + k) g := tsum_congr fun k ↦ by ring_nf
    simp only [add_zero] at h0; linarith

private lemma onOpenDisc_quotOneSub {g : ℝ⟦X⟧} {R₀ : ℝ}
    (hg : g.OnOpenDisc R₀) (hR₀ : 1 < R₀) : (quotOneSub g).OnOpenDisc R₀ := by
  rw [PowerSeries.onOpenDisc_iff]; intro r hr hrR₀
  let s : ℝ := (max r 1 + R₀) / 2
  have hs1 : 1 < s := by have := le_max_right r 1; dsimp [s]; linarith [max_lt hrR₀ hR₀]
  have hrs : r < s := by have := le_max_left r 1; dsimp [s]; linarith [max_lt hrR₀ hR₀]
  have hsR₀ : s < R₀ := by dsimp [s]; linarith [max_lt hrR₀ hR₀]
  have hs_pos : 0 < s := zero_lt_one.trans hs1
  have hsumm_s : Summable fun m : ℕ ↦ ‖PowerSeries.coeff m g‖ * s ^ m :=
    hg.summable_norm_coeff_mul_pow (t := s) (by rwa [abs_of_pos hs_pos])
  let B : ℝ := ∑' m : ℕ, ‖PowerSeries.coeff m g‖ * s ^ m
  have hlim : Tendsto (fun n : ℕ ↦ B * (r / s) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one hs_pos).mpr hrs)).const_mul B
  rw [PowerSeries.isRestricted_iff']
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hlim
  have hsumm_norm : Summable fun k : ℕ ↦ ‖PowerSeries.coeff (n + 1 + k) g‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ by simp [add_comm])
      ((summable_nat_add_iff (n + 1)).mpr
        (hg.summable_norm_coeff_mul_pow (t := 1) (by simpa using hR₀)))
  have hnorm_le : ‖PowerSeries.coeff n (quotOneSub g)‖ ≤
      ∑' k : ℕ, ‖PowerSeries.coeff (n + 1 + k) g‖ := by
    rw [quotOneSub, PowerSeries.coeff_mk]; exact norm_tsum_le_tsum_norm hsumm_norm
  have hmul_s : (∑' k : ℕ, ‖PowerSeries.coeff (n + 1 + k) g‖) * s ^ n ≤ B := by
    rw [← tsum_mul_right]
    have hterm_le : (∑' k : ℕ, ‖PowerSeries.coeff (n + 1 + k) g‖ * s ^ n) ≤
        ∑' k : ℕ, ‖PowerSeries.coeff (k + (n + 1)) g‖ * s ^ (k + (n + 1)) := by
      refine Summable.tsum_le_tsum (fun k ↦ ?_) (hsumm_norm.mul_right (s ^ n))
        ((summable_nat_add_iff (n + 1)).mpr hsumm_s)
      have hle := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs1.le (show n ≤ n + 1 + k by omega))
        (norm_nonneg (PowerSeries.coeff (n + 1 + k) g))
      rwa [show k + (n + 1) = n + 1 + k by omega]
    have hsplit := hsumm_s.sum_add_tsum_nat_add (n + 1)
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (n + 1), ‖PowerSeries.coeff i g‖ * s ^ i :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    exact hterm_le.trans (by linarith)
  calc
    ‖PowerSeries.coeff n (quotOneSub g)‖ * r ^ n
      ≤ (∑' k : ℕ, ‖PowerSeries.coeff (n + 1 + k) g‖) * r ^ n := by gcongr
    _ = ((∑' k : ℕ, ‖PowerSeries.coeff (n + 1 + k) g‖) * s ^ n) * (r / s) ^ n := by
      rw [div_pow r s n, mul_assoc, mul_comm (s ^ n), div_mul_cancel₀ _ (pow_ne_zero n hs_pos.ne')]
    _ ≤ B * (r / s) ^ n := by gcongr

private lemma multichoose_isBigO_rpow (γ : ℝ) :
    (fun n : ℕ ↦ Ring.multichoose γ n) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (γ - 1)) := by
  by_cases hγ : ∃ k : ℕ, γ = -(k : ℝ)
  · rcases hγ with ⟨k, rfl⟩
    refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [eventually_gt_atTop k] with n hn
    have hzero : Ring.multichoose (-(k : ℝ)) n = 0 := by
      rw [Ring.multichoose_eq_prod_range_div_factorial, div_eq_zero_iff]; left
      exact Finset.prod_eq_zero (Finset.mem_range.mpr hn) (neg_add_cancel _)
    simp [hzero]
  · push Not at hγ
    refine (Real.isEquivalent_multichoose hγ).isBigO.trans ?_
    simpa [div_eq_inv_mul] using
      (Asymptotics.isBigO_refl (fun n : ℕ ↦ (n : ℝ) ^ (γ - 1)) atTop).const_mul_left
        (Real.Gamma γ)⁻¹

private lemma exists_multichoose_global_bound (γ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → |Ring.multichoose γ k| ≤ C * (k : ℝ) ^ (γ - 1) := by
  obtain ⟨C₁, hC₁_ev⟩ := (multichoose_isBigO_rpow γ).bound
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hC₁_ev
  let C₂ : ℝ := max (max 0 C₁) (∑ j ∈ Finset.Ico 1 K, |Ring.multichoose γ j| / (j : ℝ) ^ (γ - 1))
  refine ⟨C₂, le_trans (le_max_left 0 C₁) (le_max_left _ _), fun k hk ↦ ?_⟩
  have hrpow_pos : 0 < (k : ℝ) ^ (γ - 1) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) _
  by_cases hkK : K ≤ k
  · have h := hK k hkK; simp only [Real.norm_eq_abs, abs_of_pos hrpow_pos] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      ((le_max_right 0 C₁).trans (le_max_left _ _)) hrpow_pos.le)
  · have hle_sum : |Ring.multichoose γ k| / (k : ℝ) ^ (γ - 1) ≤
        ∑ j ∈ Finset.Ico 1 K, |Ring.multichoose γ j| / (j : ℝ) ^ (γ - 1) :=
      Finset.single_le_sum (f := fun j : ℕ ↦ |Ring.multichoose γ j| / (j : ℝ) ^ (γ - 1))
        (fun j hj ↦ div_nonneg (abs_nonneg _)
          (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Finset.mem_Ico.mp hj).1) (γ - 1)).le)
        (Finset.mem_Ico.mpr ⟨hk, Nat.lt_of_not_ge hkK⟩)
    exact (div_le_iff₀ hrpow_pos).mp (hle_sum.trans (le_max_right _ _))

private lemma tendsto_rpow_mul_pow_lt_one (s : ℝ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ s * q ^ n) atTop (𝓝 0) := by
  rcases hq0.eq_or_lt with rfl | hq
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn; simp [zero_pow hn]
  · refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s (-Real.log q)
        (neg_pos.mpr (Real.log_neg hq hq1))).comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards with n; simp only [Function.comp_apply, neg_neg]
    rw [show Real.log q * (n : ℝ) = (n : ℝ) * Real.log q by ring, Real.exp_nat_mul, Real.exp_log hq]

private lemma isBigO_coeff_oneSubXPow_mul_of_gt_one {β R₀ : ℝ} {q : ℝ⟦X⟧}
    (hβ : 1 < β) (hq : q.OnOpenDisc R₀) (hR₀ : 1 < R₀) :
    (fun n : ℕ ↦ PowerSeries.coeff n (oneSubXPow β * q)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-β - 1)) := by
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := exists_multichoose_global_bound (-β)
  let C₀ : ℝ := max 1 C₁
  have hC₀_pos : 0 ≤ C₀ := le_trans zero_le_one (le_max_left 1 C₁)
  have hu_all : ∀ k : ℕ, |Ring.multichoose (-β) k| ≤ C₀ := fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [Ring.multichoose_eq_prod_range_div_factorial, Finset.range_zero, Finset.prod_empty,
        Nat.factorial_zero, Nat.cast_one, div_one, abs_one]
      exact le_max_left 1 C₁
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hrpow_le : (k : ℝ) ^ (-β - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hk1) (by linarith)
      exact (hC₁ k hk1).trans ((mul_le_mul_of_nonneg_left hrpow_le hC₁_nn).trans
        (by rw [mul_one]; exact le_max_right 1 C₁))
  have hsumm1 : Summable fun m : ℕ ↦ ‖PowerSeries.coeff m q‖ := by
    simpa using hq.summable_norm_coeff_mul_pow (t := 1) (by simpa using hR₀)
  let S : ℝ := ∑' m : ℕ, ‖PowerSeries.coeff m q‖
  let s : ℝ := (1 + R₀) / 2
  have hs1 : 1 < s := by dsimp [s]; linarith
  have hsR₀ : s < R₀ := by dsimp [s]; linarith
  have hs_pos : 0 < s := zero_lt_one.trans hs1
  have hsumm_s : Summable fun m : ℕ ↦ ‖PowerSeries.coeff m q‖ * s ^ m :=
    hq.summable_norm_coeff_mul_pow (t := s) (by rwa [abs_of_pos hs_pos])
  let B : ℝ := ∑' m : ℕ, ‖PowerSeries.coeff m q‖ * s ^ m
  have hv_exp : ∀ m : ℕ, |PowerSeries.coeff m q| ≤ B * (s⁻¹) ^ m := fun m ↦ by
    rw [← Real.norm_eq_abs, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hs_pos m)]
    exact hsumm_s.le_tsum m fun _ _ ↦ by positivity
  let q₀ : ℝ := Real.sqrt s⁻¹
  have hs_inv_pos : 0 < s⁻¹ := inv_pos.mpr hs_pos
  have hs_inv_lt : s⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs1
  have hq₀_pos : 0 < q₀ := Real.sqrt_pos.mpr hs_inv_pos
  have hq₀_lt : q₀ < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hs_inv_lt)
  have hev_q₀ : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (β + 2) * q₀ ^ n ≤ 1 := by
    filter_upwards [(tendsto_rpow_mul_pow_lt_one (β + 2) hq₀_pos.le hq₀_lt).eventually
      (gt_mem_nhds zero_lt_one)] with n hn using hn.le
  refine Asymptotics.IsBigO.of_bound (C₁ * (2 : ℝ) ^ (β + 1) * S + 2 * C₀ * B * q₀⁻¹) ?_
  filter_upwards [eventually_ge_atTop 2, hev_q₀] with n hn2 hqn
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hn_pos _),
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one]
  simp only [coeff_oneSubXPow]
  have htri : |∑ i ∈ Finset.range (n + 1), Ring.multichoose (-β) i * PowerSeries.coeff (n - i) q| ≤
      ∑ m ∈ Finset.range (n + 1), |Ring.multichoose (-β) (n - m)| * |PowerSeries.coeff m q| := by
    rw [← Finset.sum_range_reflect
      (fun i ↦ Ring.multichoose (-β) i * PowerSeries.coeff (n - i) q) (n + 1)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
    have := Finset.mem_range.mp hm
    rw [show n + 1 - 1 - m = n - m by omega, show n - (n - m) = m by omega, abs_mul]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun m ↦ m ≤ n / 2)
    (fun m ↦ |Ring.multichoose (-β) (n - m)| * |PowerSeries.coeff m q|)).symm
  have hlow : ∑ m ∈ (Finset.range (n + 1)).filter (fun m ↦ m ≤ n / 2),
        |Ring.multichoose (-β) (n - m)| * |PowerSeries.coeff m q| ≤
      C₁ * (2 : ℝ) ^ (β + 1) * S * (n : ℝ) ^ (-β - 1) := by
    have hterm : ∀ m ∈ (Finset.range (n + 1)).filter (fun m ↦ m ≤ n / 2),
        |Ring.multichoose (-β) (n - m)| * |PowerSeries.coeff m q| ≤
          (C₁ * (2 : ℝ) ^ (β + 1) * (n : ℝ) ^ (-β - 1)) * ‖PowerSeries.coeff m q‖ := by
      intro m hm
      have hm_le : m ≤ n / 2 := (Finset.mem_filter.mp hm).2
      have hnm_half : (n : ℝ) / 2 ≤ ((n - m : ℕ) : ℝ) := by
        have hcast : (n : ℝ) ≤ 2 * ((n - m : ℕ) : ℝ) := by
          exact_mod_cast (show n ≤ 2 * (n - m) by omega)
        linarith
      have hrpow_le : ((n - m : ℕ) : ℝ) ^ (-β - 1) ≤ (2 : ℝ) ^ (β + 1) * (n : ℝ) ^ (-β - 1) := by
        have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (n : ℝ) / 2) hnm_half
          (by linarith : -β - 1 ≤ 0)
        rwa [Real.div_rpow hn_pos.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
          show -(-β - 1) = β + 1 by ring, mul_comm] at h1
      rw [Real.norm_eq_abs]
      calc
        |Ring.multichoose (-β) (n - m)| * |PowerSeries.coeff m q|
          ≤ (C₁ * ((n - m : ℕ) : ℝ) ^ (-β - 1)) * |PowerSeries.coeff m q| :=
            mul_le_mul_of_nonneg_right (hC₁ (n - m) (by omega)) (abs_nonneg _)
        _ ≤ (C₁ * ((2 : ℝ) ^ (β + 1) * (n : ℝ) ^ (-β - 1))) * |PowerSeries.coeff m q| := by gcongr
        _ = (C₁ * (2 : ℝ) ^ (β + 1) * (n : ℝ) ^ (-β - 1)) * |PowerSeries.coeff m q| := by ring
    have hsum_norm : ∑ m ∈ (Finset.range (n + 1)).filter (fun m ↦ m ≤ n / 2),
        ‖PowerSeries.coeff m q‖ ≤ S := hsumm1.sum_le_tsum _ fun _ _ ↦ norm_nonneg _
    exact (Finset.sum_le_sum hterm).trans (by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hsum_norm (by positivity)).trans_eq (by ring))
  have hhigh : ∑ m ∈ (Finset.range (n + 1)).filter (fun m ↦ ¬m ≤ n / 2),
        |Ring.multichoose (-β) (n - m)| * |PowerSeries.coeff m q| ≤
      2 * C₀ * B * q₀⁻¹ * (n : ℝ) ^ (-β - 1) := by
    have hterm : ∀ m ∈ (Finset.range (n + 1)).filter (fun m ↦ ¬m ≤ n / 2),
        |Ring.multichoose (-β) (n - m)| * |PowerSeries.coeff m q| ≤
          C₀ * B * q₀⁻¹ * q₀ ^ n := by
      intro m hm
      have hm_gt : n / 2 < m := Nat.lt_of_not_ge (Finset.mem_filter.mp hm).2
      have hpow_m : (s⁻¹) ^ m ≤ (s⁻¹) ^ (n / 2) :=
        pow_le_pow_of_le_one hs_inv_pos.le hs_inv_lt.le hm_gt.le
      have hpow_q₀ : (s⁻¹) ^ (n / 2) ≤ q₀⁻¹ * q₀ ^ n := by
        rw [← Real.sq_sqrt hs_inv_pos.le, ← pow_mul]
        refine (pow_le_pow_of_le_one hq₀_pos.le hq₀_lt.le
          (show n - 1 ≤ 2 * (n / 2) by omega)).trans_eq ?_
        conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ', ← mul_assoc,
          inv_mul_cancel₀ hq₀_pos.ne', one_mul]
      calc
        |Ring.multichoose (-β) (n - m)| * |PowerSeries.coeff m q|
          ≤ C₀ * (B * (s⁻¹) ^ m) := mul_le_mul (hu_all _) (hv_exp m) (abs_nonneg _) hC₀_pos
        _ ≤ C₀ * (B * (q₀⁻¹ * q₀ ^ n)) := by gcongr; exact hpow_m.trans hpow_q₀
        _ = C₀ * B * q₀⁻¹ * q₀ ^ n := by ring
    have hcard : (#((Finset.range (n + 1)).filter (fun m ↦ ¬m ≤ n / 2)) : ℝ) ≤ 2 * (n : ℝ) := by
      have hcast : (#((Finset.range (n + 1)).filter (fun m ↦ ¬m ≤ n / 2)) : ℝ) ≤ (n : ℝ) + 1 := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (by simp : #(Finset.range (n + 1)) ≤ n + 1)
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      linarith
    have hnq : (n : ℝ) * q₀ ^ n ≤ (n : ℝ) ^ (-β - 1) := by
      have hid : (n : ℝ) * q₀ ^ n = ((n : ℝ) ^ (β + 2) * q₀ ^ n) * (n : ℝ) ^ (-β - 1) := by
        rw [mul_right_comm, ← Real.rpow_add hn_pos,
          show β + 2 + (-β - 1) = 1 by ring, Real.rpow_one]
      rw [hid]; exact mul_le_of_le_one_left (Real.rpow_pos_of_pos hn_pos _).le hqn
    have hB_nn : 0 ≤ B := tsum_nonneg fun _ ↦ by positivity
    calc
      ∑ m ∈ (Finset.range (n + 1)).filter (fun m ↦ ¬m ≤ n / 2),
          |Ring.multichoose (-β) (n - m)| * |PowerSeries.coeff m q|
        ≤ (#((Finset.range (n + 1)).filter (fun m ↦ ¬m ≤ n / 2)) : ℝ) *
            (C₀ * B * q₀⁻¹ * q₀ ^ n) := by
          simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
      _ ≤ (2 * (n : ℝ)) * (C₀ * B * q₀⁻¹ * q₀ ^ n) := by gcongr
      _ = (2 * C₀ * B * q₀⁻¹) * ((n : ℝ) * q₀ ^ n) := by ring
      _ ≤ (2 * C₀ * B * q₀⁻¹) * (n : ℝ) ^ (-β - 1) := by gcongr
  linarith

private lemma isBigO_rpow_of_le {a b : ℝ} (hab : a ≤ b) :
    (fun n : ℕ ↦ (n : ℝ) ^ a) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ b) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hn_pos a).le,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos hn_pos b).le]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hab

private lemma isLittleO_rpow_of_lt {a b : ℝ} (hab : a < b) :
    (fun n : ℕ ↦ (n : ℝ) ^ a) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ b) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · refine ((tendsto_rpow_neg_atTop (by linarith : 0 < b - a)).comp
      tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp only [Function.comp_apply]
    rw [neg_sub, ← Real.rpow_sub (by positivity : (0 : ℝ) < n)]
  · filter_upwards [eventually_ge_atTop 1] with n hn h0
    exact absurd h0 (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < n) b).ne'

private lemma isBigO_coeff_oneSubXPow_mul :
    ∀ (M : ℕ) {β R₀ : ℝ} {q : ℝ⟦X⟧}, 1 < β + (M : ℝ) → q.OnOpenDisc R₀ → 1 < R₀ →
      (fun n : ℕ ↦ PowerSeries.coeff n (oneSubXPow β * q)) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-β - 1))
  | 0, _, _, _, hβ, hq, hR₀ =>
    isBigO_coeff_oneSubXPow_mul_of_gt_one (by simpa using hβ) hq hR₀
  | M + 1, β, R₀, q, hβ, hq, hR₀ => by
    have hβ' : 1 < (β + 1) + (M : ℝ) := by push_cast at hβ; linarith
    have hih := isBigO_coeff_oneSubXPow_mul M hβ' (onOpenDisc_quotOneSub hq hR₀) hR₀
    have hstep_eq : oneSubXPow β * q =
        PowerSeries.C (evalOne q) * oneSubXPow β - oneSubXPow (β + 1) * quotOneSub q := by
      conv_lhs => rw [eq_C_evalOne_sub_one_sub_X_mul_quotOneSub hq hR₀]
      rw [mul_sub, ← mul_assoc, oneSubXPow_mul_one_sub_X, mul_comm (oneSubXPow β)]
    have hterm1 : (fun n : ℕ ↦ PowerSeries.coeff n (PowerSeries.C (evalOne q) * oneSubXPow β))
        =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-β - 1)) := by
      simpa [PowerSeries.coeff_C_mul] using
        (multichoose_isBigO_rpow (-β)).const_mul_left (evalOne q)
    refine (hterm1.sub (hih.trans (isBigO_rpow_of_le (by linarith)))).congr' ?_ EventuallyEq.rfl
    filter_upwards with n; rw [← map_sub, ← hstep_eq]

/-- **Darboux's singularity transfer theorem**: if a real formal power series `f : ℝ⟦X⟧` factors as
`f = PowerSeries.rescale ω⁻¹ (oneSubXPow α) * h`, where `ω ≠ 0`, `α` is not a natural number,
`h` converges on an open disc of radius `R > ‖ω‖` around `0`, and its analytic evaluation
`∑' k, coeff k h * ω ^ k` at `ω` is nonzero, then
`coeff n f ~ (∑' k, coeff k h * ω ^ k) * n ^ (-α - 1) / (Real.Gamma (-α) * ω ^ n)` as `n → ∞`. -/
theorem darboux_singularity_transfer {f h : ℝ⟦X⟧} {ω R α : ℝ}
    (hω : ω ≠ 0) (hα : ∀ k : ℕ, α ≠ (k : ℝ)) (hh : h.OnOpenDisc R) (hR : ‖ω‖ < R)
    (hhω : (∑' k : ℕ, PowerSeries.coeff k h * ω ^ k) ≠ 0)
    (hf : f = PowerSeries.rescale ω⁻¹ (oneSubXPow α) * h) :
    (fun n : ℕ ↦ PowerSeries.coeff n f) ~[atTop]
      (fun n : ℕ ↦
        (∑' k : ℕ, PowerSeries.coeff k h * ω ^ k) * (n : ℝ) ^ (-α - 1) /
          (Real.Gamma (-α) * ω ^ n)) := by
  have hω_norm : 0 < ‖ω‖ := norm_pos_iff.mpr hω
  let R₀ : ℝ := R / ‖ω‖
  have hR₀ : 1 < R₀ := (lt_div_iff₀ hω_norm).mpr (by linarith)
  let g : ℝ⟦X⟧ := PowerSeries.rescale ω h
  have hg : g.OnOpenDisc R₀ :=
    PowerSeries.OnOpenDisc.rescale (by rwa [mul_div_cancel₀ R hω_norm.ne'])
  have heval : evalOne g = ∑' k : ℕ, PowerSeries.coeff k h * ω ^ k :=
    tsum_congr fun k ↦ by rw [PowerSeries.coeff_rescale, mul_comm]
  have hc : evalOne g ≠ 0 := heval ▸ hhω
  have hnegα : ∀ k : ℕ, -α ≠ -(k : ℝ) := fun k hk ↦ hα k (neg_inj.mp hk)
  let M : ℕ := Nat.ceil (1 - α) + 1
  have hM : 1 < (α + 1) + (M : ℝ) := by
    have := Nat.le_ceil (1 - α); dsimp [M]; push_cast; linarith
  have hr :
      (fun n : ℕ ↦ -PowerSeries.coeff n (oneSubXPow (α + 1) * quotOneSub g) * (ω ^ n)⁻¹) =o[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-α - 1) * (ω ^ n)⁻¹) :=
    ((isBigO_coeff_oneSubXPow_mul M hM (onOpenDisc_quotOneSub hg hR₀) hR₀).trans_isLittleO
      (isLittleO_rpow_of_lt (by linarith))).neg_left.mul_isBigO (Asymptotics.isBigO_refl _ atTop)
  have hresc_f : PowerSeries.rescale ω f = oneSubXPow α * g := by
    rw [hf, map_mul, PowerSeries.rescale_rescale, inv_mul_cancel₀ hω, PowerSeries.rescale_one,
      RingHom.id_apply]
  have hdecomp : oneSubXPow α * g =
      PowerSeries.C (evalOne g) * oneSubXPow α - oneSubXPow (α + 1) * quotOneSub g := by
    conv_lhs => rw [eq_C_evalOne_sub_one_sub_X_mul_quotOneSub hg hR₀]
    rw [mul_sub, ← mul_assoc, oneSubXPow_mul_one_sub_X, mul_comm (oneSubXPow α)]
  have ha : ∀ n : ℕ, PowerSeries.coeff n f =
      evalOne g * Ring.multichoose (-α) n * (ω ^ n)⁻¹ +
        (-PowerSeries.coeff n (oneSubXPow (α + 1) * quotOneSub g) * (ω ^ n)⁻¹) := fun n ↦ by
    have hcn : ω ^ n * PowerSeries.coeff n f = PowerSeries.coeff n (oneSubXPow α * g) := by
      rw [← PowerSeries.coeff_rescale, hresc_f]
    have hfn : PowerSeries.coeff n f = PowerSeries.coeff n (oneSubXPow α * g) * (ω ^ n)⁻¹ := by
      rw [← hcn, mul_right_comm, mul_inv_cancel₀ (pow_ne_zero n hω), one_mul]
    rw [hfn, hdecomp, map_sub, PowerSeries.coeff_C_mul, coeff_oneSubXPow]; ring
  refine (Real.isEquivalent_of_eq_multichoose_mul_inv_pow_add_isLittleO hc hω hnegα ha hr
    |>.congr_right (Eventually.of_forall fun n ↦ ?_))
  dsimp only; rw [heval, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

/-! ### 3. Bivariate-to-Univariate Bridge, Graded Series, and Rational Quadratic Poles -/

private lemma poly_coeff_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → Polynomial R)
    (k : ℕ) : (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by simp

private lemma poly_eval_sum {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → Polynomial R) (x : R) : (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical induction s using Finset.cons_induction <;> simp [*]

private noncomputable def biIdx (n k : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 n + Finsupp.single 1 k
private lemma biIdx_zero (n k : ℕ) : biIdx n k 0 = n := by simp [biIdx]
private lemma biIdx_one (n k : ℕ) : biIdx n k 1 = k := by simp [biIdx]

private noncomputable def toBivariateFun {R : Type*} [CommRing R]
    (f : PowerSeries (Polynomial R)) : MvPowerSeries (Fin 2) R :=
  fun e ↦ (PowerSeries.coeff (e 0) f).coeff (e 1)

private lemma coeff_toBivariateFun {R : Type*} [CommRing R]
    (f : PowerSeries (Polynomial R)) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (toBivariateFun f) = (PowerSeries.coeff (e 0) f).coeff (e 1) := rfl

private noncomputable def toBivariate {R : Type*} [CommRing R] :
    PowerSeries (Polynomial R) →+* MvPowerSeries (Fin 2) R where
  toFun := toBivariateFun
  map_zero' := by apply MvPowerSeries.ext; intro e; simp [coeff_toBivariateFun]
  map_one' := by
    apply MvPowerSeries.ext; intro e
    rw [coeff_toBivariateFun, MvPowerSeries.coeff_one, PowerSeries.coeff_one]
    by_cases he : e = 0
    · subst he; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ (he h).elim]
      by_cases h0 : e 0 = 0
      · have h1 : e 1 ≠ 0 := fun h1 ↦ he (by ext i; fin_cases i <;> assumption)
        simp [h0, Polynomial.coeff_one, h1]
      · simp [h0]
  map_add' f g := by apply MvPowerSeries.ext; intro e; simp [coeff_toBivariateFun]
  map_mul' f g := by
    apply MvPowerSeries.ext; intro e
    rw [coeff_toBivariateFun, MvPowerSeries.coeff_mul, PowerSeries.coeff_mul, poly_coeff_sum]
    simp only [coeff_toBivariateFun, Polynomial.coeff_mul, ← Finset.sum_product']; symm
    refine Finset.sum_bij (fun p _ ↦ ((p.1 0, p.2 0), (p.1 1, p.2 1)))
      (fun p hp ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_) (fun uv huv ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_antidiagonal] at hp
      rw [Finset.mem_product, Finset.mem_antidiagonal, Finset.mem_antidiagonal]
      exact ⟨by simpa using congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) hp,
        by simpa using congrArg (fun d : Fin 2 →₀ ℕ ↦ d 1) hp⟩
    · rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩; simp only [Prod.mk.injEq] at heq ⊢
      exact ⟨by ext i; fin_cases i <;> simp [heq.1.1, heq.2.1],
        by ext i; fin_cases i <;> simp [heq.1.2, heq.2.2]⟩
    · rw [Finset.mem_product, Finset.mem_antidiagonal, Finset.mem_antidiagonal] at huv
      refine ⟨(biIdx uv.1.1 uv.2.1, biIdx uv.1.2 uv.2.2), ?_, by simp [biIdx_zero, biIdx_one]⟩
      rw [Finset.mem_antidiagonal]; ext i; fin_cases i <;> simp [biIdx, huv.1, huv.2]

private lemma coeff_toBivariate {R : Type*} [CommRing R]
    (f : PowerSeries (Polynomial R)) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (toBivariate f) = (PowerSeries.coeff (e 0) f).coeff (e 1) := rfl

private lemma toBivariate_X {R : Type*} [CommRing R] :
    toBivariate (PowerSeries.X : PowerSeries (Polynomial R)) = MvPowerSeries.X 0 := by
  apply MvPowerSeries.ext; intro e
  rw [coeff_toBivariate, PowerSeries.coeff_X, MvPowerSeries.coeff_X]
  by_cases he : e = Finsupp.single 0 1
  · subst he; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (he h).elim]
    by_cases h0 : e 0 = 1
    · have h1 : e 1 ≠ 0 := fun h1 ↦ he (by ext i; fin_cases i <;> simp [h0, h1])
      simp [h0, Polynomial.coeff_one, h1]
    · simp [h0]

private lemma toBivariate_C_X {R : Type*} [CommRing R] :
    toBivariate (PowerSeries.C Polynomial.X : PowerSeries (Polynomial R)) = MvPowerSeries.X 1 := by
  apply MvPowerSeries.ext; intro e
  rw [coeff_toBivariate, PowerSeries.coeff_C, MvPowerSeries.coeff_X]
  by_cases he : e = Finsupp.single 1 1
  · subst he; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (he h).elim]
    by_cases h0 : e 0 = 0
    · have h1 : e 1 ≠ 1 := fun h1 ↦ he (by ext i; fin_cases i <;> simp [h0, h1])
      simp only [h0, ↓reduceIte, Polynomial.coeff_X]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm h1
    · simp [h0]

private noncomputable def evalYOne {R : Type*} [CommRing R] :
    PowerSeries (Polynomial R) →+* R⟦X⟧ := PowerSeries.map (Polynomial.evalRingHom 1)
private noncomputable def derivY {R : Type*} [CommRing R]
    (f : PowerSeries (Polynomial R)) : PowerSeries (Polynomial R) :=
  PowerSeries.mk fun n ↦ Polynomial.derivative (PowerSeries.coeff n f)
private lemma derivY_add {R : Type*} [CommRing R] (f g : PowerSeries (Polynomial R)) :
    derivY (f + g) = derivY f + derivY g := by ext n; simp [derivY]
private lemma derivY_sub {R : Type*} [CommRing R] (f g : PowerSeries (Polynomial R)) :
    derivY (f - g) = derivY f - derivY g := by ext n; simp [derivY]
private lemma derivY_mul {R : Type*} [CommRing R] (f g : PowerSeries (Polynomial R)) :
    derivY (f * g) = derivY f * g + f * derivY g := by
  ext n; simp [derivY, PowerSeries.coeff_mul, Polynomial.derivative_mul, Finset.sum_add_distrib]
private lemma derivY_X {R : Type*} [CommRing R] :
    derivY (PowerSeries.X : PowerSeries (Polynomial R)) = 0 := by
  ext n; simp [derivY, PowerSeries.coeff_X]; split_ifs <;> simp
private lemma derivY_one {R : Type*} [CommRing R] :
    derivY (1 : PowerSeries (Polynomial R)) = 0 := by
  ext n; simp [derivY, PowerSeries.coeff_one]; split_ifs <;> simp
private lemma derivY_C {R : Type*} [CommRing R] (p : Polynomial R) :
    derivY (PowerSeries.C p) = PowerSeries.C (Polynomial.derivative p) := by
  ext n; simp [derivY, PowerSeries.coeff_C]; split_ifs <;> simp

private noncomputable def gradedRowPoly (c : ℕ → ℕ → ℕ) (B : ℕ → ℕ) (n : ℕ) : Polynomial ℤ :=
  if 1 ≤ n then ∑ k ∈ Finset.Icc 1 (B n), Polynomial.monomial k (c n k : ℤ) else 0

private lemma coeff_gradedRowPoly {c : ℕ → ℕ → ℕ} {B : ℕ → ℕ}
    (hvanish : ∀ n k, 1 ≤ n → B n < k → c n k = 0) (n k : ℕ) :
    (gradedRowPoly c B n).coeff k = if 1 ≤ n ∧ 1 ≤ k then (c n k : ℤ) else 0 := by
  dsimp [gradedRowPoly]; split_ifs with hn hnk hnk
  · rw [poly_coeff_sum]; by_cases hkn : k ≤ B n
    · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by
        simp [Polynomial.coeff_monomial, hjk.symm])
        (fun hnot ↦ (hnot (Finset.mem_Icc.mpr ⟨hnk.2, hkn⟩)).elim)]; simp
    · rw [Finset.sum_eq_zero, hvanish n k hn (by omega), Nat.cast_zero]
      intro j hj; have := (Finset.mem_Icc.mp hj).2
      simp [Polynomial.coeff_monomial, show k ≠ j by omega]
  · obtain rfl : k = 0 := by omega
    rw [poly_coeff_sum]; exact Finset.sum_eq_zero fun j hj ↦ by
      have := (Finset.mem_Icc.mp hj).1
      simp [Polynomial.coeff_monomial, show 0 ≠ j by omega]
  · exact absurd hnk.1 hn
  · simp

private lemma eval_one_gradedRowPoly {c : ℕ → ℕ → ℕ} {B : ℕ → ℕ} {tot : ℕ → ℕ}
    (hc0 : ∀ n, 1 ≤ n → c n 0 = 0)
    (htot : ∀ n, 1 ≤ n → tot n = ∑ k ∈ Finset.range (B n + 1), c n k) (n : ℕ) :
    (gradedRowPoly c B n).eval 1 = if 1 ≤ n then (tot n : ℤ) else 0 := by
  dsimp [gradedRowPoly]; split_ifs with hn
  · rw [poly_eval_sum, htot n hn, Finset.range_eq_Ico,
      show Finset.Ico 0 (B n + 1) = insert 0 (Finset.Icc 1 (B n)) by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp), hc0 n hn, zero_add]
    push_cast; exact Finset.sum_congr rfl fun k _ ↦ by simp
  · simp

private lemma eval_one_deriv_gradedRowPoly {c : ℕ → ℕ → ℕ} {B : ℕ → ℕ} {totP : ℕ → ℕ}
    (htot0 : totP 0 = 0)
    (htotP : ∀ n, totP n = ∑ k ∈ Finset.range (B n + 1), k * c n k) (n : ℕ) :
    (Polynomial.derivative (gradedRowPoly c B n)).eval 1 = (totP n : ℤ) := by
  dsimp [gradedRowPoly]; split_ifs with hn
  · rw [map_sum, poly_eval_sum, htotP n, Finset.range_eq_Ico,
      show Finset.Ico 0 (B n + 1) = insert 0 (Finset.Icc 1 (B n)) by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp), zero_mul, zero_add]
    push_cast; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.derivative_monomial, Polynomial.eval_monomial, one_pow]; ring
  · obtain rfl : n = 0 := by omega
    simp [htot0]

private noncomputable def geomSeries (τ : ℝ) : ℝ⟦X⟧ := PowerSeries.mk fun n ↦ τ ^ n
private lemma onOpenDisc_geomSeries (τ : ℝ) : (geomSeries τ).OnOpenDisc ‖τ‖⁻¹ :=
  PowerSeries.onOpenDisc_mk_pow τ

private lemma one_sub_C_mul_X_mul_geomSeries (τ : ℝ) :
    (1 - PowerSeries.C τ * PowerSeries.X) * geomSeries τ = 1 := by
  ext n; rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one]; rcases n with _ | n
  · simp [geomSeries, mul_assoc]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n), mul_assoc,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, geomSeries, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, pow_succ', sub_self]

private lemma rescale_X_eq_C_mul_X (a : ℝ) :
    PowerSeries.rescale a (PowerSeries.X : ℝ⟦X⟧) = PowerSeries.C a * PowerSeries.X := by
  ext n; rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  split_ifs with hn <;> simp [hn]

private lemma rescale_oneSubXPow_neg_nat_mul_pow (a : ℝ) (j : ℕ) :
    PowerSeries.rescale a (oneSubXPow (-(j : ℝ))) *
      (1 - PowerSeries.C a * PowerSeries.X) ^ j = 1 := by
  simpa [map_mul, map_pow, map_sub, rescale_X_eq_C_mul_X] using
    congrArg (PowerSeries.rescale a) (oneSubXPow_neg_nat_mul_pow j)

private noncomputable def evalDisc (ω : ℝ) (f : ℝ⟦X⟧) : ℝ :=
  ∑' k : ℕ, PowerSeries.coeff k f * ω ^ k

private lemma evalDisc_add {ω R : ℝ} {f g : ℝ⟦X⟧}
    (hf : f.OnOpenDisc R) (hg : g.OnOpenDisc R) (hR : ‖ω‖ < R) :
    evalDisc ω (f + g) = evalDisc ω f + evalDisc ω g := by
  simpa [evalDisc, add_mul] using
    (hf.summable_coeff_mul_pow hR).tsum_add (hg.summable_coeff_mul_pow hR)

private lemma evalDisc_mul {ω R : ℝ} {f g : ℝ⟦X⟧}
    (hf : f.OnOpenDisc R) (hg : g.OnOpenDisc R) (hR : ‖ω‖ < R) :
    evalDisc ω (f * g) = evalDisc ω f * evalDisc ω g := by
  dsimp [evalDisc]; rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (hf.summable_norm_coeff_mul_pow' hR) (hg.summable_norm_coeff_mul_pow' hR)]
  refine tsum_congr fun n ↦ ?_; rw [PowerSeries.coeff_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p hp ↦ by rw [← Finset.mem_antidiagonal.mp hp, pow_add]; ring

private lemma evalDisc_pow {ω R : ℝ} {f : ℝ⟦X⟧}
    (hf : f.OnOpenDisc R) (hR : ‖ω‖ < R) (m : ℕ) :
    evalDisc ω (f ^ m) = (evalDisc ω f) ^ m := by
  induction m with
  | zero =>
    dsimp [evalDisc]; rw [pow_zero, pow_zero, tsum_eq_single 0] <;>
      simp +contextual [PowerSeries.coeff_one]
  | succ m ih => rw [pow_succ, pow_succ, evalDisc_mul (hf.pow m) hf hR, ih]

private lemma evalDisc_coe_polynomial (ω : ℝ) (p : Polynomial ℝ) :
    evalDisc ω (p : ℝ⟦X⟧) = p.eval ω := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.coe_add, evalDisc_add (PowerSeries.onOpenDisc_coe p)
      (PowerSeries.onOpenDisc_coe q) (lt_add_of_pos_right ‖ω‖ zero_lt_one),
      hp, hq, Polynomial.eval_add]
  | monomial n a =>
    dsimp [evalDisc]; rw [Polynomial.coe_monomial, tsum_eq_single n]
    · simp [Polynomial.eval_monomial]
    · intro k hk
      rw [PowerSeries.coeff_monomial, ite_eq_right_iff.mpr fun h ↦ (hk h).elim, zero_mul]

private lemma evalDisc_geomSeries {ω τ : ℝ} (h : |τ * ω| < 1) :
    evalDisc ω (geomSeries τ) = (1 - τ * ω)⁻¹ := by
  dsimp [evalDisc, geomSeries]
  rw [show (fun k : ℕ ↦ PowerSeries.coeff k (PowerSeries.mk fun n ↦ τ ^ n) * ω ^ k) =
      fun k : ℕ ↦ (τ * ω) ^ k from funext fun k ↦ by rw [PowerSeries.coeff_mk, mul_pow],
    tsum_geometric_of_abs_lt_one h]

private lemma quadratic_pole_darboux {F : ℝ⟦X⟧} {p : Polynomial ℝ} {ω τ : ℝ} (m : ℕ)
    (hm : 1 ≤ m) (hω : 0 < ω) (hR : ‖ω‖ < ‖τ‖⁻¹) (hτω : |τ * ω| < 1) (hpω : p.eval ω ≠ 0)
    (heq : ((1 - PowerSeries.C ω⁻¹ * PowerSeries.X) *
        (1 - PowerSeries.C τ * PowerSeries.X)) ^ m * F = (p : ℝ⟦X⟧)) :
    (fun n : ℕ ↦ PowerSeries.coeff n F) ~[atTop]
      (fun n : ℕ ↦ (p.eval ω * ((1 - τ * ω)⁻¹) ^ m) * (n : ℝ) ^ ((m : ℝ) - 1) /
        (Real.Gamma (m : ℝ) * ω ^ n)) := by
  let h : ℝ⟦X⟧ := (p : ℝ⟦X⟧) * geomSeries τ ^ m
  have hh_disc : h.OnOpenDisc ‖τ‖⁻¹ :=
    (PowerSeries.onOpenDisc_coe p).mul ((onOpenDisc_geomSeries τ).pow m)
  have hinv1 := rescale_oneSubXPow_neg_nat_mul_pow ω⁻¹ m
  have hinv2 : (1 - PowerSeries.C τ * PowerSeries.X) ^ m * geomSeries τ ^ m = 1 := by
    rw [← mul_pow, one_sub_C_mul_X_mul_geomSeries, one_pow]
  have hF : F = PowerSeries.rescale ω⁻¹ (oneSubXPow (-(m : ℝ))) * h := by
    rw [mul_pow] at heq
    calc
      F = (PowerSeries.rescale ω⁻¹ (oneSubXPow (-(m : ℝ))) *
            (1 - PowerSeries.C ω⁻¹ * PowerSeries.X) ^ m) *
          (((1 - PowerSeries.C τ * PowerSeries.X) ^ m * geomSeries τ ^ m) * F) := by
        rw [hinv1, hinv2, one_mul, one_mul]
      _ = PowerSeries.rescale ω⁻¹ (oneSubXPow (-(m : ℝ))) * geomSeries τ ^ m *
          ((1 - PowerSeries.C ω⁻¹ * PowerSeries.X) ^ m *
            (1 - PowerSeries.C τ * PowerSeries.X) ^ m * F) := by ring
      _ = PowerSeries.rescale ω⁻¹ (oneSubXPow (-(m : ℝ))) * h := by dsimp [h]; rw [heq]; ring
  have heval : (∑' k : ℕ, PowerSeries.coeff k h * ω ^ k) = p.eval ω * ((1 - τ * ω)⁻¹) ^ m := by
    change evalDisc ω h = _
    rw [show h = (p : ℝ⟦X⟧) * geomSeries τ ^ m from rfl,
      evalDisc_mul (PowerSeries.onOpenDisc_coe p) ((onOpenDisc_geomSeries τ).pow m) hR,
      evalDisc_coe_polynomial, evalDisc_pow (onOpenDisc_geomSeries τ) hR m,
      evalDisc_geomSeries hτω]
  have h1_ne : (1 - τ * ω)⁻¹ ≠ 0 := inv_ne_zero (by linarith [(abs_lt.mp hτω).2])
  have hhω : (∑' k : ℕ, PowerSeries.coeff k h * ω ^ k) ≠ 0 :=
    heval ▸ mul_ne_zero hpω (pow_ne_zero m h1_ne)
  have hα : ∀ k : ℕ, -(m : ℝ) ≠ (k : ℝ) := fun k hk ↦ by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith [Nat.cast_nonneg (α := ℝ) k]
  refine (darboux_singularity_transfer hω.ne' hα hh_disc hR hhω hF).congr_right
    (Eventually.of_forall fun n ↦ ?_)
  dsimp only; rw [heval, neg_neg, show (m : ℝ) - 1 = -(-(m : ℝ)) - 1 by ring]

private lemma sum_coeff_pderiv_graded {R : Type*} [CommRing R] {G : MvPowerSeries (Fin 2) R}
    {c : ℕ → ℕ → ℕ} {B totP : ℕ → ℕ}
    (hG : ∀ e, MvPowerSeries.coeff e G = if 1 ≤ e 0 ∧ 1 ≤ e 1 then (c (e 0) (e 1) : R) else 0)
    (hB0 : B 0 = 0) (htot0 : totP 0 = 0)
    (htotP : ∀ n, totP n = ∑ k ∈ Finset.range (B n + 1), k * c n k) (n : ℕ) :
    ∑ k ∈ Finset.range (B n),
        MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 k) (MvPowerSeries.pderiv 1 G) =
      (totP n : R) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [hB0, htot0]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    rw [htotP n, Finset.sum_range_succ', zero_mul, add_zero, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [MvPowerSeries.coeff_pderiv, hG]
    have h0 : ((Finsupp.single 0 n + Finsupp.single 1 k + Finsupp.single 1 1 : Fin 2 →₀ ℕ) 0) =
        n := by simp
    have h1 : ((Finsupp.single 0 n + Finsupp.single 1 k + Finsupp.single 1 1 : Fin 2 →₀ ℕ) 1) =
        k + 1 := by simp
    have h2 : ((Finsupp.single 0 n + Finsupp.single 1 k : Fin 2 →₀ ℕ) 1) = k := by simp
    rw [h0, h1, h2, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hn1, by omega⟩ h]; push_cast; ring

/-! ### 4. Chocolate Bar Generating Functions and Asymptotic Expected Parts -/

/-- Bivariate formal generating function $F(x, y) = \sum_{n \ge 1} \sum_{k \ge 1} r_k(n) x^n y^k$
for $2 \times n$ chocolate bar divisions over a commutative ring `R`. -/
noncomputable def rectBivariateGF (R : Type*) [CommRing R] : MvPowerSeries (Fin 2) R :=
  fun e ↦ if 1 ≤ e 0 ∧ 1 ≤ e 1 then (rRect (e 0) (e 1) : R) else 0

@[simp] theorem coeff_rectBivariateGF (R : Type*) [CommRing R] (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (rectBivariateGF R) =
      if 1 ≤ e 0 ∧ 1 ≤ e 1 then (rRect (e 0) (e 1) : R) else 0 := by rfl

/-- Univariate formal generating function $F(x, 1) = \sum_{n \ge 1} r(n) x^n$ for total
$2 \times n$ chocolate bar divisions. -/
noncomputable def rectUnivariateGF (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if 1 ≤ n then (rRectTotal n : R) else 0

@[simp] theorem coeff_rectUnivariateGF (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.coeff n (rectUnivariateGF R) = if 1 ≤ n then (rRectTotal n : R) else 0 :=
  PowerSeries.coeff_mk n _

/-- Univariate formal generating function $\left.\frac{\partial F(x,y)}{\partial y}\right|_{y=1}
= \sum_{n \ge 1} (\sum_{k=1}^{2n} k \, r_k(n)) x^n$ for total parts across chocolate bar
divisions. -/
noncomputable def rectTotalPartsGF (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (rectTotalParts n : R)

@[simp] theorem coeff_rectTotalPartsGF (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.coeff n (rectTotalPartsGF R) = (rectTotalParts n : R) := PowerSeries.coeff_mk n _

private noncomputable def rectRowPoly (n : ℕ) : Polynomial ℤ :=
  gradedRowPoly (fun n k ↦ rRect n k) (fun n ↦ 2 * n) n
private noncomputable def rectPolySeries : PowerSeries (Polynomial ℤ) := PowerSeries.mk rectRowPoly
private lemma coeff_rectRowPoly (n k : ℕ) :
    (rectRowPoly n).coeff k = if 1 ≤ n ∧ 1 ≤ k then (rRect n k : ℤ) else 0 :=
  coeff_gradedRowPoly (fun _ _ _ hk ↦ rRect_eq_zero_of_two_mul_lt (by omega)) n k
private lemma coeff_rectRowPoly_eq_rRect {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (rectRowPoly n).coeff k = (rRect n k : ℤ) := by
  rw [coeff_rectRowPoly]; rcases k with _ | k
  · simp [rRect_of_pos_zero hn]
  · simp [hn]
private lemma toBivariate_rectPolySeries : toBivariate rectPolySeries = rectBivariateGF ℤ := by
  apply MvPowerSeries.ext; intro e
  rw [coeff_toBivariate, rectPolySeries, PowerSeries.coeff_mk, coeff_rectRowPoly,
    coeff_rectBivariateGF]
private lemma evalYOne_rectPolySeries : evalYOne rectPolySeries = rectUnivariateGF ℤ := by
  ext n; rw [evalYOne, PowerSeries.coeff_map, rectPolySeries, PowerSeries.coeff_mk,
    coeff_rectUnivariateGF, Polynomial.coe_evalRingHom, rectRowPoly]
  exact eval_one_gradedRowPoly (fun m hm ↦ by simpa using rRect_of_pos_zero hm)
    (fun m _ ↦ rRectTotal_eq_sum m) n
private lemma evalYOne_derivY_rectPolySeries :
    evalYOne (derivY rectPolySeries) = rectTotalPartsGF ℤ := by
  ext n; rw [evalYOne, PowerSeries.coeff_map, derivY, PowerSeries.coeff_mk, rectPolySeries,
    PowerSeries.coeff_mk, coeff_rectTotalPartsGF, Polynomial.coe_evalRingHom]
  exact eval_one_deriv_gradedRowPoly rectTotalParts_zero rectTotalParts_eq_sum n

private lemma rectPolySeries_mul_denom :
    (1 - PowerSeries.C (2 + 3 * Polynomial.X + Polynomial.X ^ 2) * PowerSeries.X -
        PowerSeries.C (Polynomial.X ^ 2 + Polynomial.X - 1) * PowerSeries.X ^ 2) * rectPolySeries =
      PowerSeries.C Polynomial.X * PowerSeries.X *
        (1 - PowerSeries.X + PowerSeries.C Polynomial.X +
          PowerSeries.C Polynomial.X * PowerSeries.X) := by
  have hY1 : ∀ {m : ℕ}, 1 ≤ m → ∀ k : ℕ,
      (Polynomial.X * rectRowPoly m).coeff k = (rRect m ((k : ℤ) - 1) : ℤ) := by
    intro m hm k; rcases k with _ | k
    · simp [rRect_of_neg (show (-1 : ℤ) < 0 by omega)]
    · rw [Polynomial.coeff_X_mul, coeff_rectRowPoly_eq_rRect hm]; simp
  have hY2 : ∀ {m : ℕ}, 1 ≤ m → ∀ k : ℕ,
      (Polynomial.X ^ 2 * rectRowPoly m).coeff k = (rRect m ((k : ℤ) - 2) : ℤ) := by
    intro m hm k; rw [sq, mul_assoc]; rcases k with _ | k
    · simp [rRect_of_neg (show (-2 : ℤ) < 0 by omega)]
    · rw [Polynomial.coeff_X_mul, hY1 hm k]; push_cast; ring_nf
  ext n k
  rw [show (1 - PowerSeries.C (2 + 3 * Polynomial.X + Polynomial.X ^ 2) * PowerSeries.X -
          PowerSeries.C (Polynomial.X ^ 2 + Polynomial.X - 1) * PowerSeries.X ^ 2) *
          rectPolySeries =
        rectPolySeries - PowerSeries.C (2 + 3 * Polynomial.X + Polynomial.X ^ 2) *
          (PowerSeries.X * rectPolySeries) - PowerSeries.C (Polynomial.X ^ 2 + Polynomial.X - 1) *
          (PowerSeries.X * (PowerSeries.X * rectPolySeries)) by ring,
    show PowerSeries.C (Polynomial.X : Polynomial ℤ) * PowerSeries.X *
          (1 - PowerSeries.X + PowerSeries.C Polynomial.X +
            PowerSeries.C Polynomial.X * PowerSeries.X) =
        PowerSeries.C (Polynomial.X + Polynomial.X ^ 2) * PowerSeries.X +
          PowerSeries.C (Polynomial.X ^ 2 - Polynomial.X) *
            (PowerSeries.X * PowerSeries.X) by simp only [map_add, map_sub, map_pow]; ring,
    map_sub (PowerSeries.coeff n), map_sub (PowerSeries.coeff n), map_add (PowerSeries.coeff n),
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  rcases n with _ | _ | _ | m
  · simp [rectPolySeries, rectRowPoly, gradedRowPoly]
  · simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X, mul_zero, zero_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply (PowerSeries.X * _), map_mul,
      PowerSeries.constantCoeff_X, rectPolySeries, PowerSeries.coeff_mk, add_zero, sub_zero]
    rw [show rectRowPoly 0 = 0 from rfl, mul_zero, sub_zero,
      coeff_rectRowPoly_eq_rRect le_rfl, PowerSeries.coeff_one_X, mul_one]
    rcases k with _ | _ | _ | k'
    · simp [rRect_of_pos_zero le_rfl, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    · simp [rRect_of_pos_one le_rfl, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    · simp [rRect_one_two, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    · rw [show (k' + 1 + 1 + 1 : ℕ) = k' + 3 by omega]
      have h0 : rRect 1 ((k' : ℤ) + 3) = 0 := rRect_eq_zero_of_two_mul_lt (by omega)
      simp [Polynomial.coeff_X, Polynomial.coeff_X_pow, h0]
  · simp only [PowerSeries.coeff_succ_X_mul, rectPolySeries, PowerSeries.coeff_mk,
      PowerSeries.coeff_X]
    rw [show (0 + 1 + 1 : ℕ) = 2 from rfl, show rectRowPoly 0 = 0 from rfl, mul_zero, sub_zero]
    simp only [show ¬(2 = 1) by omega, ↓reduceIte, mul_zero, zero_add, mul_one,
      add_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_ofNat_mul, hY1 le_rfl k, hY2 le_rfl k,
      coeff_rectRowPoly_eq_rRect (show 1 ≤ 2 by omega), coeff_rectRowPoly_eq_rRect le_rfl]
    clear hY1 hY2; rcases rRect_two_values with ⟨hr21, hr22, hr23, hr24⟩
    have h20 := rRect_of_pos_zero (n := 2) (by omega)
    have h10 := rRect_of_pos_zero (n := 1) le_rfl; have h11 := rRect_of_pos_one (n := 1) le_rfl
    have h12 := rRect_one_two; have h13 : rRect 1 3 = 0 := rRect_eq_zero_of_two_mul_lt (by omega)
    have h14 : rRect 1 4 = 0 := rRect_eq_zero_of_two_mul_lt (by omega)
    have hm1 := rRect_of_neg (n := 1) (k := -1) (by omega)
    have hm2 := rRect_of_neg (n := 1) (k := -2) (by omega)
    rcases k with _ | _ | _ | _ | _ | k' <;>
      try (simp only [Polynomial.coeff_X, Polynomial.coeff_X_pow, Nat.reduceAdd, Nat.reduceEqDiff,
        ↓reduceIte, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Int.reduceSub]; omega)
    rw [show (k' + 1 + 1 + 1 + 1 + 1 : ℕ) = k' + 5 by omega]
    have h2 : rRect 2 ((k' + 5 : ℕ) : ℤ) = 0 := rRect_eq_zero_of_two_mul_lt (by omega)
    have h1a : rRect 1 ((k' + 5 : ℕ) : ℤ) = 0 := rRect_eq_zero_of_two_mul_lt (by omega)
    have h1b : rRect 1 (((k' + 5 : ℕ) : ℤ) - 1) = 0 := rRect_eq_zero_of_two_mul_lt (by omega)
    have h1c : rRect 1 (((k' + 5 : ℕ) : ℤ) - 2) = 0 := rRect_eq_zero_of_two_mul_lt (by omega)
    simp only [Polynomial.coeff_X, Polynomial.coeff_X_pow, show ¬(k' + 5 = 2) by omega,
      ↓reduceIte]; omega
  · simp only [PowerSeries.coeff_succ_X_mul, rectPolySeries, PowerSeries.coeff_mk,
      PowerSeries.coeff_X]
    rw [show m + 1 + 1 + 1 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega]
    simp only [show ¬(m + 3 = 1) by omega, show ¬(m + 2 = 1) by omega, ↓reduceIte, mul_zero,
      add_zero, Polynomial.coeff_zero, add_mul, sub_mul, one_mul, mul_assoc, Polynomial.coeff_add,
      Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul, hY1 (show 1 ≤ m + 2 by omega) k,
      hY2 (show 1 ≤ m + 2 by omega) k, hY1 (show 1 ≤ m + 1 by omega) k,
      hY2 (show 1 ≤ m + 1 by omega) k, coeff_rectRowPoly_eq_rRect (show 1 ≤ m + 3 by omega),
      coeff_rectRowPoly_eq_rRect (show 1 ≤ m + 2 by omega),
      coeff_rectRowPoly_eq_rRect (show 1 ≤ m + 1 by omega)]
    have hrec_m := rRect_recurrence (n := m + 2) (by omega) (k : ℤ)
    rw [show m + 2 + 1 = m + 3 by omega, show m + 2 - 1 = m + 1 by omega] at hrec_m; omega

/-- Rational bivariate generating function identity
$(1 - (2 + 3y + y^2) x - (y^2 + y - 1) x^2) F(x, y) = x y (1 - x + y + x y)$ for $2 \times n$
chocolate bars over any commutative ring `R`. -/
theorem rectBivariateGF_mul_denom (R : Type*) [CommRing R] :
    (1 - (2 + 3 * MvPowerSeries.X 1 + MvPowerSeries.X 1 ^ 2) * MvPowerSeries.X 0 -
        (MvPowerSeries.X 1 ^ 2 + MvPowerSeries.X 1 - 1) * MvPowerSeries.X 0 ^ 2) *
        rectBivariateGF R = MvPowerSeries.X 0 * MvPowerSeries.X 1 *
        (1 - MvPowerSeries.X 0 + MvPowerSeries.X 1 +
          MvPowerSeries.X 0 * MvPowerSeries.X 1) := by
  have hmap_gf : MvPowerSeries.map (Int.castRingHom R) (rectBivariateGF ℤ) = rectBivariateGF R := by
    apply MvPowerSeries.ext; intro e; simp [coeff_rectBivariateGF]
  have hZ := congrArg toBivariate rectPolySeries_mul_denom
  simp only [map_mul, map_add, map_sub, map_one, map_pow, map_ofNat, toBivariate_X,
    toBivariate_C_X, toBivariate_rectPolySeries] at hZ
  have hR := congrArg (MvPowerSeries.map (Int.castRingHom R)) hZ
  simp only [map_mul, map_add, map_sub, map_one, map_pow, map_ofNat, MvPowerSeries.map_X,
    hmap_gf] at hR; rw [hR]; ring

/-- Rational fraction form
$F(x, y) = x y (1 - x + y + x y) (1 - (2 + 3y + y^2) x - (y^2 + y - 1) x^2)^{-1}$ in
`MvPowerSeries (Fin 2) K` over any field `K`. -/
theorem rectBivariateGF_eq_mul_inv (K : Type*) [Field K] :
    rectBivariateGF K = MvPowerSeries.X 0 * MvPowerSeries.X 1 *
      (1 - MvPowerSeries.X 0 + MvPowerSeries.X 1 + MvPowerSeries.X 0 * MvPowerSeries.X 1) *
      (1 - (2 + 3 * MvPowerSeries.X 1 + MvPowerSeries.X 1 ^ 2) * MvPowerSeries.X 0 -
        (MvPowerSeries.X 1 ^ 2 + MvPowerSeries.X 1 - 1) * MvPowerSeries.X 0 ^ 2)⁻¹ := by
  have hc : MvPowerSeries.constantCoeff
      (1 - (2 + 3 * MvPowerSeries.X 1 + MvPowerSeries.X 1 ^ 2) * MvPowerSeries.X 0 -
        (MvPowerSeries.X 1 ^ 2 + MvPowerSeries.X 1 - 1) * MvPowerSeries.X 0 ^ 2 :
        MvPowerSeries (Fin 2) K) ≠ 0 := by simp
  rw [MvPowerSeries.eq_mul_inv_iff_mul_eq hc, mul_comm]; exact rectBivariateGF_mul_denom K

/-- Univariate generating function identity $(1 - 6X - X^2) F(X, 1) = 2X$ for total chocolate bar
divisions over any commutative ring `R`. -/
theorem rectUnivariateGF_mul_denom (R : Type*) [CommRing R] :
    (1 - 6 * PowerSeries.X - PowerSeries.X ^ 2) * rectUnivariateGF R = 2 * PowerSeries.X := by
  have hmap : PowerSeries.map (Int.castRingHom R) (rectUnivariateGF ℤ) = rectUnivariateGF R := by
    ext n; simp [coeff_rectUnivariateGF]
  have hZ := congrArg evalYOne rectPolySeries_mul_denom
  rw [map_mul, evalYOne_rectPolySeries] at hZ
  simp only [evalYOne, map_mul, map_add, map_sub, map_one, map_pow, PowerSeries.map_X,
    PowerSeries.map_C, Polynomial.coe_evalRingHom, Polynomial.eval_X, map_ofNat] at hZ
  have hR := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
  simp only [map_mul, map_add, map_sub, map_one, map_pow, PowerSeries.map_X, map_ofNat, hmap] at hR
  linear_combination hR

/-- Evaluating the formal partial derivative $\partial_y F(x, y)$ at $y = 1$ at $x$-degree $n$
recovers `rectTotalParts n`, linking `MvPowerSeries.pderiv 1 (rectBivariateGF R)` to
`rectTotalPartsGF R`. -/
theorem sum_coeff_pderiv_rectBivariateGF (R : Type*) [CommRing R] (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n),
        MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 k)
          (MvPowerSeries.pderiv 1 (rectBivariateGF R)) =
      PowerSeries.coeff n (rectTotalPartsGF R) := by
  rw [coeff_rectTotalPartsGF]
  exact sum_coeff_pderiv_graded (coeff_rectBivariateGF R) rfl rectTotalParts_zero
    rectTotalParts_eq_sum n

/-- Rational generating function identity
$(1 - 6X - X^2)^2 F_y(X, 1) = -X (X^3 + 3X^2 + 7X - 3)$ for total chocolate bar parts over any
commutative ring `R`. -/
theorem rectTotalPartsGF_mul_denom_sq (R : Type*) [CommRing R] :
    (1 - 6 * PowerSeries.X - PowerSeries.X ^ 2) ^ 2 * rectTotalPartsGF R =
      -PowerSeries.X * (PowerSeries.X ^ 3 + 3 * PowerSeries.X ^ 2 + 7 * PowerSeries.X - 3) := by
  have hmap_u : PowerSeries.map (Int.castRingHom R) (rectUnivariateGF ℤ) = rectUnivariateGF R := by
    ext n; simp [coeff_rectUnivariateGF]
  have hmap_t : PowerSeries.map (Int.castRingHom R) (rectTotalPartsGF ℤ) = rectTotalPartsGF R := by
    ext n; simp [coeff_rectTotalPartsGF]
  have hd := congrArg (fun f ↦ evalYOne (derivY f)) rectPolySeries_mul_denom
  have hd_lhs : derivY ((1 - PowerSeries.C (2 + 3 * Polynomial.X + Polynomial.X ^ 2) * PowerSeries.X
      - PowerSeries.C (Polynomial.X ^ 2 + Polynomial.X - 1) * PowerSeries.X ^ 2) * rectPolySeries) =
      (-PowerSeries.C (3 + 2 * Polynomial.X) * PowerSeries.X -
        PowerSeries.C (2 * Polynomial.X + 1) * PowerSeries.X ^ 2) * rectPolySeries +
        (1 - PowerSeries.C (2 + 3 * Polynomial.X + Polynomial.X ^ 2) * PowerSeries.X -
          PowerSeries.C (Polynomial.X ^ 2 + Polynomial.X - 1) * PowerSeries.X ^ 2) *
          derivY rectPolySeries := by
    rw [derivY_mul, derivY_sub, derivY_sub, derivY_one, derivY_mul, derivY_C, derivY_X,
      derivY_mul, derivY_C,
      show (PowerSeries.X : PowerSeries (Polynomial ℤ)) ^ 2 = PowerSeries.X * PowerSeries.X from
        sq _, derivY_mul, derivY_X,
      show Polynomial.derivative (2 + 3 * Polynomial.X + Polynomial.X ^ 2 : Polynomial ℤ) =
        3 + 2 * Polynomial.X by
        simp [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow],
      show Polynomial.derivative (Polynomial.X ^ 2 + Polynomial.X - 1 : Polynomial ℤ) =
        2 * Polynomial.X + 1 by
        simp [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_pow]]
    ring
  have hd_rhs : derivY (PowerSeries.C (Polynomial.X : Polynomial ℤ) * PowerSeries.X *
      (1 - PowerSeries.X + PowerSeries.C Polynomial.X +
        PowerSeries.C Polynomial.X * PowerSeries.X)) =
      PowerSeries.C (1 + 2 * Polynomial.X) * PowerSeries.X +
        PowerSeries.C (2 * Polynomial.X - 1) * PowerSeries.X ^ 2 := by
    rw [show PowerSeries.C (Polynomial.X : Polynomial ℤ) * PowerSeries.X *
          (1 - PowerSeries.X + PowerSeries.C Polynomial.X +
            PowerSeries.C Polynomial.X * PowerSeries.X) =
        PowerSeries.C (Polynomial.X + Polynomial.X ^ 2) * PowerSeries.X +
          PowerSeries.C (Polynomial.X ^ 2 - Polynomial.X) *
            (PowerSeries.X * PowerSeries.X) by simp only [map_add, map_sub, map_pow]; ring,
      derivY_add, derivY_mul, derivY_C, derivY_X, derivY_mul, derivY_C, derivY_mul, derivY_X,
      show Polynomial.derivative (Polynomial.X + Polynomial.X ^ 2 : Polynomial ℤ) =
        1 + 2 * Polynomial.X by simp [Polynomial.derivative_add, Polynomial.derivative_pow],
      show Polynomial.derivative (Polynomial.X ^ 2 - Polynomial.X : Polynomial ℤ) =
        2 * Polynomial.X - 1 by simp [Polynomial.derivative_sub, Polynomial.derivative_pow]]
    ring
  rw [hd_lhs, hd_rhs, map_add, map_mul, map_mul, evalYOne_rectPolySeries,
    evalYOne_derivY_rectPolySeries] at hd
  simp only [evalYOne, map_add, map_sub, map_mul, map_neg, map_one, map_pow, PowerSeries.map_X,
    PowerSeries.map_C, Polynomial.coe_evalRingHom, Polynomial.eval_X, map_ofNat] at hd
  have hR := congrArg (PowerSeries.map (Int.castRingHom R)) hd
  simp only [map_add, map_sub, map_mul, map_neg, map_one, map_pow, PowerSeries.map_X,
    map_ofNat, hmap_u, hmap_t] at hR
  linear_combination (1 - 6 * PowerSeries.X - PowerSeries.X ^ 2) * hR +
    (5 * PowerSeries.X + 3 * PowerSeries.X ^ 2) * rectUnivariateGF_mul_denom R

private noncomputable def rectOmega : ℝ := Real.sqrt 10 - 3

private lemma rect_omega_props :
    0 < rectOmega ∧ ‖rectOmega‖ < ‖-rectOmega‖⁻¹ ∧ |-rectOmega * rectOmega| < 1 ∧
      (1 - 6 * PowerSeries.X - PowerSeries.X ^ 2 : ℝ⟦X⟧) =
        (1 - PowerSeries.C rectOmega⁻¹ * PowerSeries.X) *
          (1 - PowerSeries.C (-rectOmega) * PowerSeries.X) := by
  have hsq10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by positivity)
  have hgt : 3 < Real.sqrt 10 := by rw [Real.lt_sqrt (by positivity)]; norm_num
  have hlt : Real.sqrt 10 < 4 := by rw [Real.sqrt_lt' (by positivity)]; norm_num
  have hω_pos : 0 < rectOmega := by dsimp [rectOmega]; linarith
  have hω_inv : rectOmega⁻¹ = Real.sqrt 10 + 3 :=
    inv_eq_of_mul_eq_one_right (by dsimp [rectOmega]; nlinarith)
  refine ⟨hω_pos, ?_, ?_, ?_⟩
  · rw [norm_neg, Real.norm_of_nonneg hω_pos.le, hω_inv]; dsimp [rectOmega]; linarith
  · rw [neg_mul, abs_neg, abs_of_pos (mul_pos hω_pos hω_pos)]; dsimp [rectOmega]; nlinarith
  · have heq : (1 - PowerSeries.C rectOmega⁻¹ * PowerSeries.X) *
        (1 - PowerSeries.C (-rectOmega) * PowerSeries.X) =
        1 - PowerSeries.C (rectOmega⁻¹ + (-rectOmega)) * PowerSeries.X +
          PowerSeries.C (rectOmega⁻¹ * (-rectOmega)) * PowerSeries.X ^ 2 := by
      simp only [map_add, map_mul]; ring
    have hsum : rectOmega⁻¹ + (-rectOmega) = 6 := by rw [hω_inv]; dsimp [rectOmega]; ring
    have hprod : rectOmega⁻¹ * (-rectOmega) = -1 := by rw [mul_neg, inv_mul_cancel₀ hω_pos.ne']
    rw [heq, hsum, hprod, map_neg, map_one, map_ofNat PowerSeries.C 6]; ring

/-- Asymptotic behavior $r(n) \sim \frac{\sqrt{10}}{10} (\sqrt{10} - 3)^{-n}$ of total $2 \times n$
chocolate bar divisions via Darboux's theorem at $\alpha = -1$. -/
theorem rRectTotal_asymptotic :
    (fun n : ℕ ↦ (rRectTotal n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ (Real.sqrt 10 / 10) / (Real.sqrt 10 - 3) ^ n) := by
  obtain ⟨hω_pos, hR, hτω, hfac⟩ := rect_omega_props
  have hsq10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by positivity)
  have hcube10 : Real.sqrt 10 ^ 3 = 10 * Real.sqrt 10 := by rw [pow_succ, hsq10]
  let p : Polynomial ℝ := Polynomial.C 2 * Polynomial.X
  have heq : ((1 - PowerSeries.C rectOmega⁻¹ * PowerSeries.X) *
      (1 - PowerSeries.C (-rectOmega) * PowerSeries.X)) ^ 1 * rectUnivariateGF ℝ = (p : ℝ⟦X⟧) := by
    rw [pow_one, ← hfac, show (p : ℝ⟦X⟧) = 2 * PowerSeries.X by
      simp only [p, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]; simp only [map_ofNat]]
    exact rectUnivariateGF_mul_denom ℝ
  have hpω : p.eval rectOmega ≠ 0 := by simp [p, hω_pos.ne']
  have hc_eq : p.eval rectOmega * (1 - -rectOmega * rectOmega)⁻¹ = Real.sqrt 10 / 10 := by
    have h1_ne : 1 - -rectOmega * rectOmega ≠ 0 := by linarith [(abs_lt.mp hτω).2]
    simp only [p, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [← div_eq_mul_inv, div_eq_div_iff h1_ne (by norm_num)]; dsimp [rectOmega]; nlinarith
  refine ((quadratic_pole_darboux 1 le_rfl hω_pos hR hτω hpω heq).congr_left ?_).congr_right ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [coeff_rectUnivariateGF, ite_eq_left_iff.mpr fun h ↦ absurd hn h]
  · filter_upwards [eventually_ge_atTop 1] with n _
    rw [Nat.cast_one, sub_self, Real.rpow_zero, mul_one, Real.Gamma_one, one_mul, pow_one, hc_eq,
      show rectOmega = Real.sqrt 10 - 3 from rfl]

/-- Asymptotic behavior $\sum_{k=1}^{2n} k \, r_k(n) \sim \frac{3\sqrt{10} - 4}{20} n
(\sqrt{10} - 3)^{-n}$ of total chocolate bar pieces via Darboux's theorem at $\alpha = -2$. -/
theorem rectTotalParts_asymptotic :
    (fun n : ℕ ↦ (rectTotalParts n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ (((3 * Real.sqrt 10 - 4) / 20) * (n : ℝ)) / (Real.sqrt 10 - 3) ^ n) := by
  obtain ⟨hω_pos, hR, hτω, hfac⟩ := rect_omega_props
  have hsq10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by positivity)
  have hgt : 3 < Real.sqrt 10 := by rw [Real.lt_sqrt (by positivity)]; norm_num
  have hlt : Real.sqrt 10 < 4 := by rw [Real.sqrt_lt' (by positivity)]; norm_num
  have hcube10 : Real.sqrt 10 ^ 3 = 10 * Real.sqrt 10 := by rw [pow_succ, hsq10]
  have hpow4 : Real.sqrt 10 ^ 4 = 100 := by rw [show 4 = 2 * 2 from rfl, pow_mul, hsq10]; norm_num
  let p : Polynomial ℝ := -Polynomial.X *
    (Polynomial.X ^ 3 + Polynomial.C 3 * Polynomial.X ^ 2 + Polynomial.C 7 * Polynomial.X -
      Polynomial.C 3)
  have heq : ((1 - PowerSeries.C rectOmega⁻¹ * PowerSeries.X) *
      (1 - PowerSeries.C (-rectOmega) * PowerSeries.X)) ^ 2 * rectTotalPartsGF ℝ = (p : ℝ⟦X⟧) := by
    rw [← hfac, show (p : ℝ⟦X⟧) =
      -PowerSeries.X * (PowerSeries.X ^ 3 + 3 * PowerSeries.X ^ 2 + 7 * PowerSeries.X - 3) by
        simp only [p, Polynomial.coe_mul, Polynomial.coe_neg, Polynomial.coe_add,
          Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X]
        simp only [map_ofNat]]
    exact rectTotalPartsGF_mul_denom_sq ℝ
  have hp_val : p.eval rectOmega =
      -rectOmega * (rectOmega ^ 3 + 3 * rectOmega ^ 2 + 7 * rectOmega - 3) := by simp [p]
  have hpω : p.eval rectOmega ≠ 0 := by rw [hp_val]; dsimp [rectOmega]; nlinarith
  have hc_eq : p.eval rectOmega * ((1 - -rectOmega * rectOmega)⁻¹) ^ 2 =
      (3 * Real.sqrt 10 - 4) / 20 := by
    have h1_ne : (1 - -rectOmega * rectOmega) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (by linarith [(abs_lt.mp hτω).2])
    rw [hp_val, inv_pow, ← div_eq_mul_inv, div_eq_div_iff h1_ne (by norm_num)]
    dsimp [rectOmega]; nlinarith
  have hΓ2 : Real.Gamma (2 : ℕ) = 1 := by simp
  refine ((quadratic_pole_darboux 2 (by omega) hω_pos hR hτω hpω heq).congr_left
    (Eventually.of_forall fun n ↦ coeff_rectTotalPartsGF ℝ n)).congr_right ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [hΓ2, Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, one_mul, hc_eq,
    show rectOmega = Real.sqrt 10 - 3 from rfl]

/-- The expected number of parts in a uniformly random division of a $2 \times n$ chocolate bar
behaves asymptotically as $\left(\frac{3}{2} - \sqrt{\frac{2}{5}}\right) n$ as $n \to \infty$. -/
theorem expectedRectParts_asymptotic :
    expectedRectParts ~[atTop] fun n : ℕ ↦ (3 / 2 - Real.sqrt (2 / 5)) * (n : ℝ) := by
  refine ((rectTotalParts_asymptotic.div rRectTotal_asymptotic).congr_left
    (Eventually.of_forall fun n ↦ (expectedRectParts_def n).symm)).congr_right ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  dsimp only [Pi.div_apply]
  have hsq10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by positivity)
  have hgt : 3 < Real.sqrt 10 := by rw [Real.lt_sqrt (by positivity)]; norm_num
  have hω_ne : (Real.sqrt 10 - 3) ^ n ≠ 0 := pow_ne_zero n (by linarith)
  have hc_ne : Real.sqrt 10 ≠ 0 := by positivity
  rw [show Real.sqrt (2 / 5 : ℝ) = Real.sqrt 10 / 5 by
    rw [show (2 / 5 : ℝ) = 10 / 5 ^ 2 by norm_num, Real.sqrt_div (by positivity),
      Real.sqrt_sq (by positivity)]]
  field_simp; nlinarith

/-! ### 5. Honeycomb Strip Generating Functions and Asymptotic Expected Parts -/

/-- Bivariate formal generating function $G(x, y) = \sum_{n \ge 1} \sum_{k \ge 1} d_k(n) x^n y^k$
for honeycomb strip divisions over a commutative ring `R` (`X 0` for $x$, `X 1` for $y$). -/
noncomputable def hexBivariateGF (R : Type*) [CommRing R] : MvPowerSeries (Fin 2) R :=
  fun e ↦ if 1 ≤ e 0 ∧ 1 ≤ e 1 then (dHex (e 0) (e 1) : R) else 0

@[simp]
theorem coeff_hexBivariateGF (R : Type*) [CommRing R] (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (hexBivariateGF R) =
      if 1 ≤ e 0 ∧ 1 ≤ e 1 then (dHex (e 0) (e 1) : R) else 0 := by rfl

/-- Univariate formal generating function $G(x, 1) = \sum_{n \ge 1} d(n) x^n$ for total honeycomb
strip divisions. -/
noncomputable def hexUnivariateGF (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if 1 ≤ n then (dHexTotal n : R) else 0

@[simp]
theorem coeff_hexUnivariateGF (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.coeff n (hexUnivariateGF R) = if 1 ≤ n then (dHexTotal n : R) else 0 :=
  PowerSeries.coeff_mk n _

/-- Univariate formal generating function $\left.\frac{\partial G(x,y)}{\partial y}\right|_{y=1}
= \sum_{n \ge 1} (\sum_{k=1}^n k \, d_k(n)) x^n$ for total parts across honeycomb divisions. -/
noncomputable def hexTotalPartsGF (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (hexTotalParts n : R)

@[simp]
theorem coeff_hexTotalPartsGF (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.coeff n (hexTotalPartsGF R) = (hexTotalParts n : R) := PowerSeries.coeff_mk n _

private noncomputable def hexRowPoly (n : ℕ) : Polynomial ℤ :=
  gradedRowPoly (fun n k ↦ dHex n k) id n
private noncomputable def hexPolySeries : PowerSeries (Polynomial ℤ) := PowerSeries.mk hexRowPoly
private lemma coeff_hexRowPoly (n k : ℕ) :
    (hexRowPoly n).coeff k = if 1 ≤ n ∧ 1 ≤ k then (dHex n k : ℤ) else 0 :=
  coeff_gradedRowPoly (fun _ _ hn hk ↦ dHex_eq_zero_of_lt_of_pos hn (by dsimp at hk; omega)) n k
private lemma toBivariate_hexPolySeries : toBivariate hexPolySeries = hexBivariateGF ℤ := by
  apply MvPowerSeries.ext; intro e
  rw [coeff_toBivariate, hexPolySeries, PowerSeries.coeff_mk, coeff_hexRowPoly,
    coeff_hexBivariateGF]
private lemma evalYOne_hexPolySeries : evalYOne hexPolySeries = hexUnivariateGF ℤ := by
  ext n; rw [evalYOne, PowerSeries.coeff_map, hexPolySeries, PowerSeries.coeff_mk,
    coeff_hexUnivariateGF, Polynomial.coe_evalRingHom, hexRowPoly]
  exact eval_one_gradedRowPoly (fun m hm ↦ by simp [dHex_of_pos_zero hm])
    (fun _ hm ↦ dHexTotal_eq_sum hm) n
private lemma evalYOne_derivY_hexPolySeries :
    evalYOne (derivY hexPolySeries) = hexTotalPartsGF ℤ := by
  ext n; rw [evalYOne, PowerSeries.coeff_map, derivY, PowerSeries.coeff_mk, hexPolySeries,
    PowerSeries.coeff_mk, coeff_hexTotalPartsGF, Polynomial.coe_evalRingHom]
  exact eval_one_deriv_gradedRowPoly hexTotalParts_zero hexTotalParts_eq_sum n

private lemma hexPolySeries_mul_denom :
    (1 - PowerSeries.C (2 + Polynomial.X) * PowerSeries.X + PowerSeries.X ^ 2) * hexPolySeries =
      PowerSeries.C Polynomial.X * PowerSeries.X * (1 - PowerSeries.X) := by
  have hYmul : ∀ (m : ℕ), 1 ≤ m → ∀ (k : ℕ), (Polynomial.X * hexRowPoly m).coeff k =
      if 1 ≤ k then (dHex m ((k : ℤ) - 1) : ℤ) else 0 := by
    intro m hm k; rcases k with _ | k
    · simp
    · rw [Polynomial.coeff_X_mul, coeff_hexRowPoly]; rcases k with _ | k
      · simp [show dHex m 0 = 0 from dHex_of_pos_zero hm]
      · simp [hm]
  ext n k
  rw [show (1 - PowerSeries.C (2 + Polynomial.X) * PowerSeries.X + PowerSeries.X ^ 2) *
        hexPolySeries = hexPolySeries - PowerSeries.C (2 + Polynomial.X) *
          (PowerSeries.X * hexPolySeries) + PowerSeries.X * (PowerSeries.X * hexPolySeries) by ring,
    show PowerSeries.C (Polynomial.X : Polynomial ℤ) * PowerSeries.X * (1 - PowerSeries.X) =
        PowerSeries.C Polynomial.X * (PowerSeries.X - PowerSeries.X * PowerSeries.X) by ring,
    map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, map_sub]
  rcases n with _ | _ | _ | m
  · simp [hexPolySeries, hexRowPoly, gradedRowPoly]
  · simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X, zero_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply (PowerSeries.X * _), map_mul,
      PowerSeries.constantCoeff_X, hexPolySeries, PowerSeries.coeff_mk, sub_zero, add_zero]
    rw [show hexRowPoly 0 = 0 from rfl, mul_zero, sub_zero,
      PowerSeries.coeff_one_X, mul_one, coeff_hexRowPoly, Polynomial.coeff_X]
    split_ifs with h1 h2 h2
    · subst h2; simp
    · exact_mod_cast dHex_eq_zero_of_lt_of_pos le_rfl (k := k) (by omega)
    · exfalso; omega
    · rfl
  · simp only [PowerSeries.coeff_succ_X_mul, hexPolySeries, PowerSeries.coeff_mk,
      PowerSeries.coeff_X]
    rw [show (0 + 1 + 1 : ℕ) = 2 from rfl, show hexRowPoly 0 = 0 from rfl, add_zero]
    simp only [show ¬(2 = 1) by omega, ↓reduceIte, zero_sub, mul_neg, mul_one,
      Polynomial.coeff_neg, Polynomial.coeff_sub, add_mul, two_mul, Polynomial.coeff_add,
      coeff_hexRowPoly, hYmul 1 le_rfl k]
    rcases k with _ | _ | _ | k'
    · simp [Polynomial.coeff_X]
    · simp [Polynomial.coeff_X, show dHex 2 1 = 1 from dHex_of_pos_one (by omega),
        show dHex 1 1 = 1 from dHex_of_pos_one le_rfl,
        show dHex 1 0 = 0 from dHex_of_pos_zero le_rfl]
    · simp [Polynomial.coeff_X, show dHex 2 2 = 1 by simpa using dHex_self (n := 2) (by omega),
        show dHex 1 2 = 0 from dHex_eq_zero_of_lt_of_pos le_rfl (by omega),
        show dHex 1 1 = 1 from dHex_of_pos_one le_rfl]
    · rw [show (k' + 1 + 1 + 1 : ℕ) = k' + 3 by omega]
      have hd2 : dHex 2 ((k' + 3 : ℕ) : ℤ) = 0 := dHex_eq_zero_of_lt_of_pos (by omega) (by omega)
      have hd1a : dHex 1 ((k' + 3 : ℕ) : ℤ) = 0 := dHex_eq_zero_of_lt_of_pos le_rfl (by omega)
      have hd1b : dHex 1 (((k' + 3 : ℕ) : ℤ) - 1) = 0 :=
        dHex_eq_zero_of_lt_of_pos le_rfl (by omega)
      simp only [Polynomial.coeff_X, show ¬(1 = k' + 3) by omega, show 1 ≤ 2 by omega,
        show 1 ≤ 1 by omega, show 1 ≤ k' + 3 by omega, and_self, ↓reduceIte]; omega
  · simp only [PowerSeries.coeff_succ_X_mul, hexPolySeries, PowerSeries.coeff_mk,
      PowerSeries.coeff_X]
    rw [show m + 1 + 1 + 1 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega]
    simp only [show ¬(m + 3 = 1) by omega, show ¬(m + 2 = 1) by omega, ↓reduceIte, sub_zero,
      mul_zero, Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_sub, add_mul,
      two_mul, coeff_hexRowPoly, hYmul (m + 2) (by omega) k]
    rcases k with _ | k
    · simp
    · have hrec := dHex_recurrence (n := m + 2) (by omega) ((k + 1 : ℕ) : ℤ)
      simp only [show 1 ≤ m + 3 by omega, show 1 ≤ m + 2 by omega, show 1 ≤ m + 1 by omega,
        show 1 ≤ k + 1 by omega, and_self, ↓reduceIte]
      rw [show m + 2 + 1 = m + 3 by omega, show m + 2 - 1 = m + 1 by omega] at hrec; omega

/-- Rational bivariate generating function identity
$(1 - (2 + y) x + x^2) G(x, y) = x y (1 + x(y - 1) - x y)$ for honeycomb strips over any
commutative ring `R`. -/
theorem hexBivariateGF_mul_denom (R : Type*) [CommRing R] :
    (1 - (2 + MvPowerSeries.X 1) * MvPowerSeries.X 0 + MvPowerSeries.X 0 ^ 2) *
        hexBivariateGF R = MvPowerSeries.X 0 * MvPowerSeries.X 1 *
        (1 + MvPowerSeries.X 0 * (MvPowerSeries.X 1 - 1) -
          MvPowerSeries.X 0 * MvPowerSeries.X 1) := by
  have hmap_gf : MvPowerSeries.map (Int.castRingHom R) (hexBivariateGF ℤ) = hexBivariateGF R := by
    apply MvPowerSeries.ext; intro e; simp [coeff_hexBivariateGF]
  have hZ := congrArg toBivariate hexPolySeries_mul_denom
  simp only [map_mul, map_add, map_sub, map_one, map_pow, map_ofNat, toBivariate_X,
    toBivariate_C_X, toBivariate_hexPolySeries] at hZ
  have hR := congrArg (MvPowerSeries.map (Int.castRingHom R)) hZ
  simp only [map_mul, map_add, map_sub, map_one, map_pow, map_ofNat, MvPowerSeries.map_X,
    hmap_gf] at hR; rw [hR]; ring

/-- Rational fraction form $G(x, y) = x y (1 + x(y - 1) - x y) (1 - (2 + y) x + x^2)^{-1}$ in
`MvPowerSeries (Fin 2) K` over any field `K`. -/
theorem hexBivariateGF_eq_mul_inv (K : Type*) [Field K] :
    hexBivariateGF K = MvPowerSeries.X 0 * MvPowerSeries.X 1 *
      (1 + MvPowerSeries.X 0 * (MvPowerSeries.X 1 - 1) - MvPowerSeries.X 0 * MvPowerSeries.X 1) *
      (1 - (2 + MvPowerSeries.X 1) * MvPowerSeries.X 0 + MvPowerSeries.X 0 ^ 2)⁻¹ := by
  have hc : MvPowerSeries.constantCoeff
      (1 - (2 + MvPowerSeries.X 1) * MvPowerSeries.X 0 + MvPowerSeries.X 0 ^ 2 :
        MvPowerSeries (Fin 2) K) ≠ 0 := by simp
  rw [MvPowerSeries.eq_mul_inv_iff_mul_eq hc, mul_comm]; exact hexBivariateGF_mul_denom K

/-- Univariate generating function identity $(1 - 3X + X^2) G(X, 1) = X - X^2$ for total honeycomb
strip divisions over any commutative ring `R`. -/
theorem hexUnivariateGF_mul_denom (R : Type*) [CommRing R] :
    (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2) * hexUnivariateGF R =
      PowerSeries.X - PowerSeries.X ^ 2 := by
  have hmap : PowerSeries.map (Int.castRingHom R) (hexUnivariateGF ℤ) = hexUnivariateGF R := by
    ext n; simp [coeff_hexUnivariateGF]
  have hZ := congrArg evalYOne hexPolySeries_mul_denom
  rw [map_mul, evalYOne_hexPolySeries] at hZ
  simp only [evalYOne, map_mul, map_add, map_sub, map_one, map_pow, PowerSeries.map_X,
    PowerSeries.map_C, Polynomial.coe_evalRingHom, Polynomial.eval_X, map_ofNat] at hZ
  have hR := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
  simp only [map_mul, map_add, map_sub, map_one, map_pow, PowerSeries.map_X, map_ofNat, hmap] at hR
  linear_combination hR

/-- Evaluating the formal partial derivative $\partial_y G(x, y)$ at $y = 1$ at $x$-degree $n$
recovers `hexTotalParts n`, linking `MvPowerSeries.pderiv 1 (hexBivariateGF R)` to
`hexTotalPartsGF R`. -/
theorem sum_coeff_pderiv_hexBivariateGF (R : Type*) [CommRing R] (n : ℕ) :
    ∑ k ∈ Finset.range n,
        MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 k)
          (MvPowerSeries.pderiv 1 (hexBivariateGF R)) =
      PowerSeries.coeff n (hexTotalPartsGF R) := by
  rw [coeff_hexTotalPartsGF]
  exact sum_coeff_pderiv_graded (coeff_hexBivariateGF R) rfl hexTotalParts_zero
    hexTotalParts_eq_sum n

/-- Rational generating function identity $(1 - 3X + X^2)^2 G_y(X, 1) = X (1 - X)^3$ for total
honeycomb parts over any commutative ring `R`. -/
theorem hexTotalPartsGF_mul_denom_sq (R : Type*) [CommRing R] :
    (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2) ^ 2 * hexTotalPartsGF R =
      PowerSeries.X * (1 - PowerSeries.X) ^ 3 := by
  have hmap_u : PowerSeries.map (Int.castRingHom R) (hexUnivariateGF ℤ) = hexUnivariateGF R := by
    ext n; simp [coeff_hexUnivariateGF]
  have hmap_t : PowerSeries.map (Int.castRingHom R) (hexTotalPartsGF ℤ) = hexTotalPartsGF R := by
    ext n; simp [coeff_hexTotalPartsGF]
  have hd := congrArg (fun f ↦ evalYOne (derivY f)) hexPolySeries_mul_denom
  have hd_lhs : derivY ((1 - PowerSeries.C (2 + Polynomial.X) * PowerSeries.X + PowerSeries.X ^ 2) *
      hexPolySeries) = -PowerSeries.X * hexPolySeries +
      (1 - PowerSeries.C (2 + Polynomial.X) * PowerSeries.X + PowerSeries.X ^ 2) *
        derivY hexPolySeries := by
    rw [derivY_mul, derivY_add, derivY_sub, derivY_one, derivY_mul, derivY_C, derivY_X,
      show (PowerSeries.X : PowerSeries (Polynomial ℤ)) ^ 2 = PowerSeries.X * PowerSeries.X from
        sq _, derivY_mul, derivY_X]
    simp only [map_add, Polynomial.derivative_ofNat, Polynomial.derivative_X, zero_add, map_one]
    ring
  have hd_rhs : derivY (PowerSeries.C (Polynomial.X : Polynomial ℤ) * PowerSeries.X *
      (1 - PowerSeries.X)) = PowerSeries.X * (1 - PowerSeries.X) := by
    rw [derivY_mul, derivY_mul, derivY_C, derivY_X, derivY_sub, derivY_one, derivY_X,
      Polynomial.derivative_X, map_one]; ring
  rw [hd_lhs, hd_rhs, map_add, map_mul, map_mul, evalYOne_hexPolySeries,
    evalYOne_derivY_hexPolySeries] at hd
  simp only [evalYOne, map_add, map_mul, map_neg, map_sub, map_one, map_pow, PowerSeries.map_X,
    PowerSeries.map_C, Polynomial.coe_evalRingHom, Polynomial.eval_X, map_ofNat] at hd
  have hR := congrArg (PowerSeries.map (Int.castRingHom R)) hd
  simp only [map_add, map_mul, map_neg, map_sub, map_one, map_pow, map_ofNat,
    PowerSeries.map_X, hmap_u, hmap_t] at hR
  linear_combination
    (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2) * hR + PowerSeries.X * hexUnivariateGF_mul_denom R

private noncomputable def hexOmega : ℝ := (3 - Real.sqrt 5) / 2

private lemma hex_omega_props :
    0 < hexOmega ∧ hexOmega < 1 ∧ ‖hexOmega‖ < ‖hexOmega‖⁻¹ ∧ |hexOmega * hexOmega| < 1 ∧
      (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2 : ℝ⟦X⟧) =
        (1 - PowerSeries.C hexOmega⁻¹ * PowerSeries.X) *
          (1 - PowerSeries.C hexOmega * PowerSeries.X) := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by positivity)
  have hgt : 2 < Real.sqrt 5 := by rw [Real.lt_sqrt zero_le_two]; norm_num
  have hlt : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by positivity)]; norm_num
  have hω_pos : 0 < hexOmega := by dsimp [hexOmega]; linarith
  have hω_inv : hexOmega⁻¹ = (3 + Real.sqrt 5) / 2 :=
    inv_eq_of_mul_eq_one_right (by dsimp [hexOmega]; nlinarith)
  refine ⟨hω_pos, by dsimp [hexOmega]; linarith, ?_, ?_, ?_⟩
  · rw [Real.norm_of_nonneg hω_pos.le, hω_inv]; dsimp [hexOmega]; linarith
  · rw [abs_of_pos (mul_pos hω_pos hω_pos)]; dsimp [hexOmega]; nlinarith
  · have heq : (1 - PowerSeries.C hexOmega⁻¹ * PowerSeries.X) *
        (1 - PowerSeries.C hexOmega * PowerSeries.X) =
        1 - PowerSeries.C (hexOmega⁻¹ + hexOmega) * PowerSeries.X +
          PowerSeries.C (hexOmega⁻¹ * hexOmega) * PowerSeries.X ^ 2 := by
      simp only [map_add, map_mul]; ring
    have hsum : hexOmega⁻¹ + hexOmega = 3 := by rw [hω_inv]; dsimp [hexOmega]; ring
    rw [heq, hsum, inv_mul_cancel₀ hω_pos.ne', map_one, one_mul, map_ofNat PowerSeries.C 3]

/-- Asymptotic behavior $d(n) \sim \frac{5 - \sqrt{5}}{10} \left(\frac{3 - \sqrt{5}}{2}\right)^{-n}$
of total honeycomb strip divisions via Darboux's theorem at $\alpha = -1$. -/
theorem dHexTotal_asymptotic :
    (fun n : ℕ ↦ (dHexTotal n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ ((5 - Real.sqrt 5) / 10) / ((3 - Real.sqrt 5) / 2) ^ n) := by
  obtain ⟨hω_pos, hω_lt1, hR, hτω, hfac⟩ := hex_omega_props
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by positivity)
  let p : Polynomial ℝ := Polynomial.X - Polynomial.X ^ 2
  have heq : ((1 - PowerSeries.C hexOmega⁻¹ * PowerSeries.X) *
      (1 - PowerSeries.C hexOmega * PowerSeries.X)) ^ 1 * hexUnivariateGF ℝ = (p : ℝ⟦X⟧) := by
    rw [pow_one, ← hfac, show (p : ℝ⟦X⟧) = PowerSeries.X - PowerSeries.X ^ 2 by simp [p]]
    exact hexUnivariateGF_mul_denom ℝ
  have hpω : p.eval hexOmega ≠ 0 := by
    simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]; nlinarith
  have hc_eq : p.eval hexOmega * (1 - hexOmega * hexOmega)⁻¹ = (5 - Real.sqrt 5) / 10 := by
    have h1_ne : 1 - hexOmega * hexOmega ≠ 0 := by linarith [(abs_lt.mp hτω).2]
    simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← div_eq_mul_inv, div_eq_div_iff h1_ne (by norm_num)]; dsimp [hexOmega]; nlinarith
  refine ((quadratic_pole_darboux 1 le_rfl hω_pos hR hτω hpω heq).congr_left ?_).congr_right ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [coeff_hexUnivariateGF, ite_eq_left_iff.mpr fun h ↦ absurd hn h]
  · filter_upwards [eventually_ge_atTop 1] with n _
    rw [Nat.cast_one, sub_self, Real.rpow_zero, mul_one, Real.Gamma_one, one_mul, pow_one, hc_eq,
      show hexOmega = (3 - Real.sqrt 5) / 2 from rfl]

/-- Asymptotic behavior $\sum_{k=1}^n k \, d_k(n) \sim \frac{\sqrt{5} - 1}{10} n
\left(\frac{3 - \sqrt{5}}{2}\right)^{-n}$ of total honeycomb pieces via Darboux's theorem at
$\alpha = -2$. -/
theorem hexTotalParts_asymptotic :
    (fun n : ℕ ↦ (hexTotalParts n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ (((Real.sqrt 5 - 1) / 10) * (n : ℝ)) / ((3 - Real.sqrt 5) / 2) ^ n) := by
  obtain ⟨hω_pos, hω_lt1, hR, hτω, hfac⟩ := hex_omega_props
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by positivity)
  have hcube5 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, hsq5]
  let p : Polynomial ℝ := Polynomial.X * (1 - Polynomial.X) ^ 3
  have heq : ((1 - PowerSeries.C hexOmega⁻¹ * PowerSeries.X) *
      (1 - PowerSeries.C hexOmega * PowerSeries.X)) ^ 2 * hexTotalPartsGF ℝ = (p : ℝ⟦X⟧) := by
    rw [← hfac, show (p : ℝ⟦X⟧) = PowerSeries.X * (1 - PowerSeries.X) ^ 3 by simp [p]]
    exact hexTotalPartsGF_mul_denom_sq ℝ
  have hp_val : p.eval hexOmega = hexOmega * (1 - hexOmega) ^ 3 := by simp [p]
  have hpω : p.eval hexOmega ≠ 0 := by
    rw [hp_val]; exact mul_ne_zero hω_pos.ne' (pow_ne_zero 3 (by linarith))
  have hc_eq :
      p.eval hexOmega * ((1 - hexOmega * hexOmega)⁻¹) ^ 2 = (Real.sqrt 5 - 1) / 10 := by
    have h1_ne : (1 - hexOmega * hexOmega) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (by linarith [(abs_lt.mp hτω).2])
    rw [hp_val, inv_pow, ← div_eq_mul_inv, div_eq_div_iff h1_ne (by norm_num)]
    dsimp [hexOmega]; nlinarith
  have hΓ2 : Real.Gamma (2 : ℕ) = 1 := by simp
  refine ((quadratic_pole_darboux 2 (by omega) hω_pos hR hτω hpω heq).congr_left
    (Eventually.of_forall fun n ↦ coeff_hexTotalPartsGF ℝ n)).congr_right ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [hΓ2, Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, one_mul, hc_eq,
    show hexOmega = (3 - Real.sqrt 5) / 2 from rfl]

/-- The expected number of pieces in a uniformly random division of a honeycomb strip of length $n$
behaves asymptotically as $\frac{\sqrt{5}}{5} n$ as $n \to \infty$. -/
theorem expectedHexParts_asymptotic :
    expectedHexParts ~[atTop] fun n : ℕ ↦ (Real.sqrt 5 / 5) * (n : ℝ) := by
  refine ((hexTotalParts_asymptotic.div dHexTotal_asymptotic).congr_left
    (Eventually.of_forall fun n ↦ (expectedHexParts_def n).symm)).congr_right ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  dsimp only [Pi.div_apply]
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by positivity)
  have hlt : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by positivity)]; norm_num
  have hω_ne : ((3 - Real.sqrt 5) / 2) ^ n ≠ 0 := pow_ne_zero n (by linarith)
  have h5_ne : 5 - Real.sqrt 5 ≠ 0 := by linarith
  field_simp; nlinarith

end Papers.arxiv_2304_12121
