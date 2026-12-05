module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binghui Peng, Aviad Rubinstein, "Fast swap
   regret minimization and applications to approximate correlated equilibria", arXiv:2310.19647,
   https://arxiv.org/abs/2310.19647. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.StatisticalDistance
public import Mathlib.Basic.Real.Basic

import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Divergence.Pi
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Coin Game Lower Bound (`arXiv:2310.19647`, Section 5.2 & Appendix C.1)

This module formalizes the two-coin game technical component of Peng and Rubinstein
(`arXiv:2310.19647`, Section 5.2 and Appendix C.1):

- **Lemma `lem:tech-opt`** (`twoCoin_optReward_expect`): exact expected weighted reward of the
  biased coin `i*`.
- **Lemma `lem:tv`** (`dist_iid_fair_biased_le`): Pinsker + KL tensorization bound
  `TV(B_{1/2}^h, B_{1/2 + Δ}^h) ≤ 1 / 10` for `Δ ∈ (0, 1 / 20]` and `h ≤ 1 / (400 * Δ^2)`,
  together with the corresponding coin-pair bounds.
- **Lemma `lem:tech-algo`** (`twoCoin_algReward_expect_le`): upper bound on any causal
  algorithm's expected reward in the two-coin game.
- **Lemma `lem:tech`** (`twoCoin_localRegret_expect_ge`): lower bound on the expected swap regret
  of switching between the two coins.
-/

namespace Papers.arxiv_2310_19647

public section

open Finset Function Real
open Cslib.Probability.PMF
open scoped ENNReal

section TwoCoinGame

/-! ### Bernoulli Coin Distributions and Total Variation Bounds (`lem:tv`) -/

/-- Bernoulli distribution on `Bool` with `Pr[true] = p` for `p ∈ [0, 1]`. -/
noncomputable def coinPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) <| by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hp0 (by linarith)]
    simp

theorem coinPMF_true_toReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (coinPMF p hp0 hp1 true).toReal = p := by
  simp [coinPMF, ENNReal.toReal_ofReal hp0]

theorem coinPMF_false_toReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (coinPMF p hp0 hp1 false).toReal = 1 - p := by
  simp [coinPMF, ENNReal.toReal_ofReal (show 0 ≤ 1 - p by linarith)]

theorem coinPMF_support_eq_univ {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (coinPMF p hp0.le hp1.le).support = Set.univ := by
  ext b
  simp only [Set.mem_univ, iff_true, PMF.mem_support_iff, coinPMF, PMF.ofFintype_apply]
  cases b <;> simp [hp0, hp1]

/-- Numerical reward `{0, 1}` of a `Bool` coin outcome. -/
@[expose] def boolReward (b : Bool) : ℝ :=
  if b then 1 else 0

theorem sum_coinPMF_boolReward (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ b : Bool, (coinPMF p hp0 hp1 b).toReal * boolReward b = p := by
  simp [coinPMF_true_toReal, boolReward]

/-- Fair coin `B_{1/2}`. -/
noncomputable def fairCoin : PMF Bool :=
  coinPMF (1 / 2) (by norm_num) (by norm_num)

/-- Biased coin `B_{1/2 + Δ}` for `Δ ∈ (0, 1 / 20]`. -/
noncomputable def biasedCoin (Δ : ℝ) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 20) : PMF Bool :=
  coinPMF (1 / 2 + Δ) (by linarith) (by linarith)

/-- Product distribution on `Bool × Bool` for two independent coins. -/
noncomputable def coinPairPMF (p₁ p₂ : PMF Bool) : PMF (Bool × Bool) :=
  p₁.bind fun b₁ ↦ p₂.map fun b₂ ↦ (b₁, b₂)

theorem coinPairPMF_toReal (p₁ p₂ : PMF Bool) (x : Bool × Bool) :
    (coinPairPMF p₁ p₂ x).toReal = (p₁ x.1).toReal * (p₂ x.2).toReal := by
  rcases x with ⟨b₁, b₂⟩
  rw [coinPairPMF, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  have hterm : ∀ a : Bool,
      (p₁ a * (p₂.map fun b₂' ↦ (a, b₂')) (b₁, b₂)).toReal =
        if a = b₁ then (p₁ b₁).toReal * (p₂ b₂).toReal else 0 := fun a ↦ by
    rw [ENNReal.toReal_mul, PMF.map_apply, tsum_fintype]
    by_cases ha : a = b₁
    · subst ha
      simp
    · simp [ha, Ne.symm ha]
  simp_rw [hterm]
  simp

theorem coinPairPMF_support_eq_univ {p₁ p₂ : PMF Bool}
    (h₁ : p₁.support = Set.univ) (h₂ : p₂.support = Set.univ) :
    (coinPairPMF p₁ p₂).support = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true, PMF.mem_support_iff]
  intro hz
  have htr : (coinPairPMF p₁ p₂ x).toReal = 0 := by rw [hz, ENNReal.toReal_zero]
  rw [coinPairPMF_toReal] at htr
  have hp1 : (p₁ x.1).toReal ≠ 0 :=
    (ENNReal.toReal_pos (by rw [← PMF.mem_support_iff, h₁]; trivial) (PMF.apply_ne_top _ _)).ne'
  have hp2 : (p₂ x.2).toReal ≠ 0 :=
    (ENNReal.toReal_pos (by rw [← PMF.mem_support_iff, h₂]; trivial) (PMF.apply_ne_top _ _)).ne'
  exact mul_ne_zero hp1 hp2 htr

/-- KL divergence bound `KL(B_{1/2} || B_{1/2 + Δ}) ≤ 8 * Δ^2` for `Δ ∈ (0, 1 / 20]`
(`main.tex:1622`). -/
theorem kl_fair_biased_le {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 20) :
    ∑ b : Bool, (fairCoin b).toReal *
      Real.log ((fairCoin b).toReal / (biasedCoin Δ hΔ0 hΔ1 b).toReal) ≤ 8 * Δ ^ 2 := by
  rw [Fintype.sum_bool]
  simp only [fairCoin, biasedCoin, coinPMF_true_toReal, coinPMF_false_toReal]
  have h1 : (0 : ℝ) < 1 / 2 + Δ := by linarith
  have h2 : (0 : ℝ) < 1 / 2 - Δ := by linarith
  have hprod : (0 : ℝ) < 1 - 4 * Δ ^ 2 := by nlinarith
  have hcomb : (1 / 2 : ℝ) * Real.log ((1 / 2) / (1 / 2 + Δ)) +
      (1 - 1 / 2) * Real.log ((1 - 1 / 2) / (1 - (1 / 2 + Δ))) =
      (1 / 2 : ℝ) * Real.log (1 / (1 - 4 * Δ ^ 2)) := by
    have hnorm1 : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
    have hnorm2 : (1 - (1 / 2 + Δ) : ℝ) = 1 / 2 - Δ := by ring
    rw [hnorm1, hnorm2, ← mul_add, ← Real.log_mul (by positivity) (by positivity)]
    congr 2
    rw [div_mul_div_comm]
    have hmul : (1 / 2 + Δ) * (1 / 2 - Δ) = (1 - 4 * Δ ^ 2) / 4 := by ring
    rw [hmul]
    field_simp
    ring
  rw [hcomb]
  have hlog : Real.log (1 / (1 - 4 * Δ ^ 2)) ≤ 1 / (1 - 4 * Δ ^ 2) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have halg : 1 / (1 - 4 * Δ ^ 2) - 1 = 4 * Δ ^ 2 / (1 - 4 * Δ ^ 2) := by
    field_simp
    ring
  have hdenom : (1 / 2 : ℝ) ≤ 1 - 4 * Δ ^ 2 := by nlinarith
  have hdiv : 4 * Δ ^ 2 / (1 - 4 * Δ ^ 2) ≤ 4 * Δ ^ 2 / (1 / 2) :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hdenom
  have h8 : 4 * Δ ^ 2 / (1 / 2 : ℝ) = 8 * Δ ^ 2 := by ring
  nlinarith

private theorem dist_le_one_tenth_of_kl {Δ d : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 20)
    {h : ℕ} (hh : (h : ℝ) ≤ 1 / (400 * Δ ^ 2)) (hd0 : 0 ≤ d)
    (hpinsker : 2 * d ^ 2 ≤ (h : ℝ) * ∑ b : Bool, (fairCoin b).toReal *
      Real.log ((fairCoin b).toReal / (biasedCoin Δ hΔ0 hΔ1 b).toReal)) :
    d ≤ 1 / 10 := by
  have hkl := kl_fair_biased_le hΔ0 hΔ1
  have h1 : (h : ℝ) * (8 * Δ ^ 2) ≤ 1 / 50 := by
    have hm := mul_le_mul_of_nonneg_right hh (show (0 : ℝ) ≤ 8 * Δ ^ 2 by positivity)
    have hsimp : 1 / (400 * Δ ^ 2) * (8 * Δ ^ 2) = 1 / 50 := by field_simp; ring
    linarith
  have h2 : (h : ℝ) * ∑ b : Bool, (fairCoin b).toReal *
      Real.log ((fairCoin b).toReal / (biasedCoin Δ hΔ0 hΔ1 b).toReal) ≤ (h : ℝ) * (8 * Δ ^ 2) :=
    mul_le_mul_of_nonneg_left hkl (Nat.cast_nonneg h)
  nlinarith

/-- **Lemma `lem:tv`** (`arXiv:2310.19647`, Appendix C.1, `main.tex:1607–1623`):
for `Δ ∈ (0, 1 / 20]` and `h ≤ 1 / (400 * Δ^2)`, `TV(B_{1/2}^h, B_{1/2 + Δ}^h) ≤ 1 / 10`. -/
theorem dist_iid_fair_biased_le {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 20)
    {h : ℕ} (hh : (h : ℝ) ≤ 1 / (400 * Δ ^ 2)) :
    dist (iid fairCoin h) (iid (biasedCoin Δ hΔ0 hΔ1) h) ≤ 1 / 10 := by
  rw [iid_eq_pi, iid_eq_pi]
  have hsupp : ∀ _i : Fin h, fairCoin.support ⊆ (biasedCoin Δ hΔ0 hΔ1).support := fun _ ↦ by
    rw [biasedCoin, coinPMF_support_eq_univ (by linarith) (by linarith)]
    exact Set.subset_univ _
  have hpinsker := two_mul_dist_sq_le_sum_mul_log_div
    (p := Cslib.Probability.PMF.pi fun _ : Fin h ↦ fairCoin)
    (q := Cslib.Probability.PMF.pi fun _ : Fin h ↦ biasedCoin Δ hΔ0 hΔ1)
    (support_pi_subset_iff.mpr hsupp)
  rw [sum_mul_log_div_pi hsupp, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hpinsker
  exact dist_le_one_tenth_of_kl hΔ0 hΔ1 hh dist_nonneg hpinsker

/-- Coin-pair version of `lem:tv` (first coin biased):
`TV((B_{1/2} × B_{1/2})^h, (B_{1/2 + Δ} × B_{1/2})^h) ≤ 1 / 10`. -/
theorem dist_iid_fairPair_biasedLeft_le {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 20)
    {h : ℕ} (hh : (h : ℝ) ≤ 1 / (400 * Δ ^ 2)) :
    dist (iid (coinPairPMF fairCoin fairCoin) h)
      (iid (coinPairPMF (biasedCoin Δ hΔ0 hΔ1) fairCoin) h) ≤ 1 / 10 := by
  rw [iid_eq_pi, iid_eq_pi]
  have hfair_supp : fairCoin.support = Set.univ :=
    coinPMF_support_eq_univ (by norm_num) (by norm_num)
  have hbias_supp : (biasedCoin Δ hΔ0 hΔ1).support = Set.univ :=
    coinPMF_support_eq_univ (by linarith) (by linarith)
  have hsupp : ∀ _i : Fin h,
      (coinPairPMF fairCoin fairCoin).support ⊆
        (coinPairPMF (biasedCoin Δ hΔ0 hΔ1) fairCoin).support := fun _ ↦ by
    rw [coinPairPMF_support_eq_univ hbias_supp hfair_supp]
    exact Set.subset_univ _
  have hpinsker := two_mul_dist_sq_le_sum_mul_log_div
    (p := Cslib.Probability.PMF.pi fun _ : Fin h ↦ coinPairPMF fairCoin fairCoin)
    (q := Cslib.Probability.PMF.pi fun _ : Fin h ↦ coinPairPMF (biasedCoin Δ hΔ0 hΔ1) fairCoin)
    (support_pi_subset_iff.mpr hsupp)
  rw [sum_mul_log_div_pi hsupp, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hpinsker
  have hkl_pair : ∑ x : Bool × Bool, (coinPairPMF fairCoin fairCoin x).toReal *
        Real.log ((coinPairPMF fairCoin fairCoin x).toReal /
          (coinPairPMF (biasedCoin Δ hΔ0 hΔ1) fairCoin x).toReal) =
      ∑ b : Bool, (fairCoin b).toReal *
        Real.log ((fairCoin b).toReal / (biasedCoin Δ hΔ0 hΔ1 b).toReal) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun b₁ _ ↦ ?_
    have hinner : ∀ b₂ : Bool,
        (coinPairPMF fairCoin fairCoin (b₁, b₂)).toReal *
          Real.log ((coinPairPMF fairCoin fairCoin (b₁, b₂)).toReal /
            (coinPairPMF (biasedCoin Δ hΔ0 hΔ1) fairCoin (b₁, b₂)).toReal) =
          (fairCoin b₂).toReal * ((fairCoin b₁).toReal *
            Real.log ((fairCoin b₁).toReal / (biasedCoin Δ hΔ0 hΔ1 b₁).toReal)) := fun b₂ ↦ by
      rw [coinPairPMF_toReal, coinPairPMF_toReal]
      have hne : (fairCoin b₂).toReal ≠ 0 := by
        cases b₂ <;> norm_num [fairCoin, coinPMF_true_toReal, coinPMF_false_toReal]
      rw [mul_div_mul_right _ _ hne]
      ring
    simp_rw [hinner, ← sum_mul, sum_toReal, one_mul]
  rw [hkl_pair] at hpinsker
  exact dist_le_one_tenth_of_kl hΔ0 hΔ1 hh dist_nonneg hpinsker

/-- Coin-pair version of `lem:tv` (second coin biased):
`TV((B_{1/2} × B_{1/2})^h, (B_{1/2} × B_{1/2 + Δ})^h) ≤ 1 / 10`. -/
theorem dist_iid_fairPair_biasedRight_le {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 20)
    {h : ℕ} (hh : (h : ℝ) ≤ 1 / (400 * Δ ^ 2)) :
    dist (iid (coinPairPMF fairCoin fairCoin) h)
      (iid (coinPairPMF fairCoin (biasedCoin Δ hΔ0 hΔ1)) h) ≤ 1 / 10 := by
  rw [iid_eq_pi, iid_eq_pi]
  have hfair_supp : fairCoin.support = Set.univ :=
    coinPMF_support_eq_univ (by norm_num) (by norm_num)
  have hbias_supp : (biasedCoin Δ hΔ0 hΔ1).support = Set.univ :=
    coinPMF_support_eq_univ (by linarith) (by linarith)
  have hsupp : ∀ _i : Fin h,
      (coinPairPMF fairCoin fairCoin).support ⊆
        (coinPairPMF fairCoin (biasedCoin Δ hΔ0 hΔ1)).support := fun _ ↦ by
    rw [coinPairPMF_support_eq_univ hfair_supp hbias_supp]
    exact Set.subset_univ _
  have hpinsker := two_mul_dist_sq_le_sum_mul_log_div
    (p := Cslib.Probability.PMF.pi fun _ : Fin h ↦ coinPairPMF fairCoin fairCoin)
    (q := Cslib.Probability.PMF.pi fun _ : Fin h ↦ coinPairPMF fairCoin (biasedCoin Δ hΔ0 hΔ1))
    (support_pi_subset_iff.mpr hsupp)
  rw [sum_mul_log_div_pi hsupp, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hpinsker
  have hkl_pair : ∑ x : Bool × Bool, (coinPairPMF fairCoin fairCoin x).toReal *
        Real.log ((coinPairPMF fairCoin fairCoin x).toReal /
          (coinPairPMF fairCoin (biasedCoin Δ hΔ0 hΔ1) x).toReal) =
      ∑ b : Bool, (fairCoin b).toReal *
        Real.log ((fairCoin b).toReal / (biasedCoin Δ hΔ0 hΔ1 b).toReal) := by
    rw [Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun b₂ _ ↦ ?_
    have hinner : ∀ b₁ : Bool,
        (coinPairPMF fairCoin fairCoin (b₁, b₂)).toReal *
          Real.log ((coinPairPMF fairCoin fairCoin (b₁, b₂)).toReal /
            (coinPairPMF fairCoin (biasedCoin Δ hΔ0 hΔ1) (b₁, b₂)).toReal) =
          (fairCoin b₁).toReal * ((fairCoin b₂).toReal *
            Real.log ((fairCoin b₂).toReal / (biasedCoin Δ hΔ0 hΔ1 b₂).toReal)) := fun b₁ ↦ by
      rw [coinPairPMF_toReal, coinPairPMF_toReal]
      have hne : (fairCoin b₁).toReal ≠ 0 := by
        cases b₁ <;> norm_num [fairCoin, coinPMF_true_toReal, coinPMF_false_toReal]
      rw [mul_div_mul_left _ _ hne]
      ring
    simp_rw [hinner, ← sum_mul, sum_toReal, one_mul]
  rw [hkl_pair] at hpinsker
  exact dist_le_one_tenth_of_kl hΔ0 hΔ1 hh dist_nonneg hpinsker

/-- Sharp `[0, 1]`-bounded expectation difference bound under total variation distance:
`|E_p[f] - E_q[f]| ≤ dist p q` whenever `f a ∈ [0, 1]` for all `a`. -/
theorem abs_sum_mul_sub_le_dist_of_mem_Icc {α : Type*} [Fintype α] (p q : PMF α)
    (f : α → ℝ) (hf : ∀ a, f a ∈ Set.Icc (0 : ℝ) 1) :
    |(∑ a, (p a).toReal * f a) - ∑ a, (q a).toReal * f a| ≤ dist p q := by
  have hshift : (∑ a, (p a).toReal * f a) - ∑ a, (q a).toReal * f a =
      (∑ a, (p a).toReal * (f a - 1 / 2)) - ∑ a, (q a).toReal * (f a - 1 / 2) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_toReal, one_mul]
    ring
  rw [hshift]
  have hbd : ∀ a, |f a - 1 / 2| ≤ 1 / 2 := fun a ↦ by
    rw [abs_le]
    exact ⟨by linarith [(hf a).1], by linarith [(hf a).2]⟩
  have h := abs_sum_mul_sub_le p q (fun a ↦ f a - 1 / 2) hbd
  linarith

/-! ### Two-Coin Game Formalization (`lem:tech-opt`, `lem:tech-algo`, `lem:tech`) -/

/-- A causal online algorithm in the `H`-day two-coin game (`main.tex:1134`): at each day `h`,
based solely on the past outcomes `r 0, ..., r (h - 1)`, it outputs a distribution `p_h ∈ Δ_3`
over coin `0`, coin `1`, and a dummy outside option `2`. -/
structure IsTwoCoinAlg {H : ℕ} (alg : (Fin H → Bool × Bool) → Fin H → Fin 3 → ℝ) : Prop where
  nonneg : ∀ r h a, 0 ≤ alg r h a
  sum_eq_one : ∀ r h, ∑ a : Fin 3, alg r h a = 1
  causal : ∀ r r' h, (∀ s : Fin H, s.1 < h.1 → r s = r' s) → alg r h = alg r' h

theorem IsTwoCoinAlg.pair_sum_mem_Icc {H : ℕ} {alg : (Fin H → Bool × Bool) → Fin H → Fin 3 → ℝ}
    (halg : IsTwoCoinAlg alg) (r : Fin H → Bool × Bool) (h : Fin H) :
    alg r h 0 + alg r h 1 ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 := halg.nonneg r h 0
  have h1 := halg.nonneg r h 1
  have h2 := halg.nonneg r h 2
  have hsum := halg.sum_eq_one r h
  simp only [Fin.sum_univ_three] at hsum
  exact ⟨by linarith, by linarith⟩

theorem IsTwoCoinAlg.coord_mem_Icc {H : ℕ} {alg : (Fin H → Bool × Bool) → Fin H → Fin 3 → ℝ}
    (halg : IsTwoCoinAlg alg) (r : Fin H → Bool × Bool) (h : Fin H) (a : Fin 3) :
    alg r h a ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨halg.nonneg r h a, ?_⟩
  have hle := single_le_sum (f := alg r h) (fun b _ ↦ halg.nonneg r h b) (mem_univ a)
  linarith [halg.sum_eq_one r h]

/-- Distribution of the `H`-day coin outcome sequence `r : Fin H → Bool × Bool` conditioned on
which coin `i* : Fin 2` is biased. -/
noncomputable def twoCoinSeqPMF (Δ : ℝ) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 20) (H : ℕ)
    (iStar : Fin 2) : PMF (Fin H → Bool × Bool) :=
  if iStar = 0 then
    iid (coinPairPMF (biasedCoin Δ hΔ0 hΔ1) fairCoin) H
  else
    iid (coinPairPMF fairCoin (biasedCoin Δ hΔ0 hΔ1)) H

/-- Expectation over the uniform choice `i* ~ Uniform(Fin 2)` and the resulting coin sequence
`r ~ twoCoinSeqPMF Δ H i*`. -/
@[expose] noncomputable def twoCoinExpect (Δ : ℝ) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 20) (H : ℕ)
    (f : Fin 2 → (Fin H → Bool × Bool) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ r, (twoCoinSeqPMF Δ hΔ0 hΔ1 H 0 r).toReal * f 0 r) +
    (1 / 2 : ℝ) * (∑ r, (twoCoinSeqPMF Δ hΔ0 hΔ1 H 1 r).toReal * f 1 r)

/-- Total weighted reward `R_{i*} = ∑_{h < H} (p_h(0) + p_h(1)) r_h(i*)` of the biased coin
(`main.tex:1579`). -/
@[expose] def twoCoinOptReward {H : ℕ} (alg : (Fin H → Bool × Bool) → Fin H → Fin 3 → ℝ)
    (iStar : Fin 2) (r : Fin H → Bool × Bool) : ℝ :=
  ∑ h : Fin H, (alg r h 0 + alg r h 1) * boolReward (if iStar = 0 then (r h).1 else (r h).2)

/-- Total algorithm reward `R_ALG = ∑_{h < H} (p_h(0) r_h(0) + p_h(1) r_h(1))`
(`main.tex:1580`). -/
@[expose] def twoCoinAlgReward {H : ℕ} (alg : (Fin H → Bool × Bool) → Fin H → Fin 3 → ℝ)
    (r : Fin H → Bool × Bool) : ℝ :=
  ∑ h : Fin H, (alg r h 0 * boolReward (r h).1 + alg r h 1 * boolReward (r h).2)

/-- Total probability mass `∑_{h < H} (p_h(0) + p_h(1))` placed on the two coins. -/
@[expose] def twoCoinMass {H : ℕ} (alg : (Fin H → Bool × Bool) → Fin H → Fin 3 → ℝ)
    (r : Fin H → Bool × Bool) : ℝ :=
  ∑ h : Fin H, (alg r h 0 + alg r h 1)

theorem boolReward_nonneg (b : Bool) : 0 ≤ boolReward b := by
  cases b <;> norm_num [boolReward]

theorem boolReward_le_one (b : Bool) : boolReward b ≤ 1 := by
  cases b <;> norm_num [boolReward]

theorem boolReward_mem_Icc (b : Bool) : boolReward b ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨boolReward_nonneg b, boolReward_le_one b⟩

theorem twoCoinExpect_eq (Δ : ℝ) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 20) (H : ℕ)
    (f : Fin 2 → (Fin H → Bool × Bool) → ℝ) :
    twoCoinExpect Δ hΔ0 hΔ1 H f =
      (1 / 2 : ℝ) * (∑ r, (twoCoinSeqPMF Δ hΔ0 hΔ1 H 0 r).toReal * f 0 r) +
        (1 / 2 : ℝ) * (∑ r, (twoCoinSeqPMF Δ hΔ0 hΔ1 H 1 r).toReal * f 1 r) := rfl

theorem twoCoinMass_eq {H : ℕ} (alg : (Fin H → Bool × Bool) → Fin H → Fin 3 → ℝ)
    (r : Fin H → Bool × Bool) :
    twoCoinMass alg r = ∑ h : Fin H, (alg r h 0 + alg r h 1) := rfl

theorem twoCoinOptReward_sub_algReward {H : ℕ}
    (alg : (Fin H → Bool × Bool) → Fin H → Fin 3 → ℝ)
    (iStar : Fin 2) (r : Fin H → Bool × Bool) :
    twoCoinOptReward alg iStar r - twoCoinAlgReward alg r =
      ∑ h : Fin H,
        ((alg r h 0 + alg r h 1) * boolReward (if iStar = 0 then (r h).1 else (r h).2) -
          (alg r h 0 * boolReward (r h).1 + alg r h 1 * boolReward (r h).2)) := by
  simp only [twoCoinOptReward, twoCoinAlgReward, ← sum_sub_distrib]

/-- For an i.i.d. sequence `r ~ iid μ H`, integrating out coordinate `h` when `g` depends only on
coordinates strictly before `h` factors into `E_{r}[g r] * E_{x ~ μ}[v x]`. -/
private theorem sum_iid_causal_mul {α : Type*} [Fintype α] (μ : PMF α) {H : ℕ} (h : Fin H)
    (g : (Fin H → α) → ℝ) (v : α → ℝ)
    (hg : ∀ r r', (∀ s : Fin H, s.1 < h.1 → r s = r' s) → g r = g r') :
    ∑ r : Fin H → α, (iid μ H r).toReal * (g r * v (r h)) =
      (∑ r : Fin H → α, (iid μ H r).toReal * g r) * (∑ x : α, (μ x).toReal * v x) := by
  have hresamp : iid μ H = (iid μ H).bind fun r ↦ μ.map fun x ↦ update r h x := by
    simpa only [PMF.map, Function.comp_def] using (iid_bind_update μ h).symm
  conv_lhs => rw [hresamp]
  rw [sum_bind_mul]
  have hinner : ∀ r : Fin H → α,
      ∑ r' : Fin H → α, ((μ.map fun x ↦ update r h x) r').toReal * (g r' * v (r' h)) =
        g r * ∑ x : α, (μ x).toReal * v x := fun r ↦ by
    rw [sum_map_mul, mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    have hgr : g (update r h x) = g r := hg _ _ fun s hs ↦ update_of_ne (by
      intro heq; subst heq; exact lt_irrefl _ hs) x r
    rw [hgr, update_self]
    ring
  simp_rw [hinner, ← mul_assoc, ← sum_mul]

/-- Prefix projection `r ↦ (r 0, ..., r (h - 1))` maps `iid μ H` to `iid μ h.1`. -/
private theorem iid_map_prefix {α : Type*} [Finite α] (μ : PMF α) {H : ℕ} (h : Fin H) :
    (iid μ H).map (fun r (s : Fin h.1) ↦ r ⟨s.1, lt_trans s.2 h.2⟩) = iid μ h.1 := by
  classical
  have : Fintype α := Fintype.ofFinite α
  ext pref
  let e : Fin H ≃ Fin h.1 ⊕ Fin (H - h.1) :=
    (finCongr (Nat.add_sub_of_le h.2.le).symm).trans finSumFinEquiv.symm
  rw [PMF.map_apply, iid_apply]
  -- Evaluate the sum over all extensions `r` of `pref` via `Fintype.sum_equiv`.
  let splitEquiv : (Fin H → α) ≃ (Fin h.1 → α) × (Fin (H - h.1) → α) :=
    (Equiv.arrowCongr e (Equiv.refl α)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  rw [tsum_fintype]
  have hpush := Fintype.sum_equiv splitEquiv
    (fun r : Fin H → α ↦ if pref = (fun s : Fin h.1 ↦ r ⟨s.1, lt_trans s.2 h.2⟩) then iid μ H r
      else 0)
    (fun pq : (Fin h.1 → α) × (Fin (H - h.1) → α) ↦
      if pref = pq.1 then (∏ s : Fin h.1, μ (pq.1 s)) * (∏ t : Fin (H - h.1), μ (pq.2 t))
      else 0)
    (fun r ↦ by
      have hfst : (splitEquiv r).1 = fun s : Fin h.1 ↦ r ⟨s.1, lt_trans s.2 h.2⟩ := by
        funext s
        simp only [splitEquiv, e, Equiv.trans_apply, Equiv.arrowCongr_apply,
          Equiv.sumArrowEquivProdArrow_apply_fst]
        congr 1
      rw [hfst]
      by_cases hp : pref = fun s : Fin h.1 ↦ r ⟨s.1, lt_trans s.2 h.2⟩
      · simp only [hp, ↓reduceIte, iid_apply]
        have hprod := Fintype.prod_equiv e.symm (fun x : Fin h.1 ⊕ Fin (H - h.1) ↦ μ (r (e.symm x)))
          (fun i : Fin H ↦ μ (r i)) (fun _ ↦ rfl)
        rw [← hprod, Fintype.prod_sum_type]
        refine congrArg₂ (· * ·) ?_ ?_
        · refine prod_congr rfl fun s _ ↦ ?_
          have : e.symm (Sum.inl s) = ⟨s.1, lt_trans s.2 h.2⟩ := by
            ext
            simp [e, finSumFinEquiv]
          rw [this]
        · refine prod_congr rfl fun t _ ↦ ?_
          simp [splitEquiv, e]
      · simp [hp])
  have hsum_tail : ∑ q : Fin (H - h.1) → α, ∏ t : Fin (H - h.1), μ (q t) = 1 := by
    simpa [iid_apply] using (iid μ (H - h.1)).tsum_coe
  have houter : ∀ p : Fin h.1 → α,
      (∑ q : Fin (H - h.1) → α,
        if pref = p then (∏ s : Fin h.1, μ (p s)) * (∏ t : Fin (H - h.1), μ (q t)) else 0) =
      if pref = p then ∏ s : Fin h.1, μ (p s) else 0 := fun p ↦ by
    by_cases hp : pref = p
    · simp only [hp, ↓reduceIte, ← mul_sum, hsum_tail, mul_one]
    · simp [hp]
  refine (sum_congr rfl fun b _ ↦ ?_).trans (hpush.trans ?_)
  · by_cases hp : pref = fun s : Fin h.1 ↦ b ⟨s.1, lt_trans s.2 h.2⟩ <;> simp [hp]
  · rw [Fintype.sum_prod_type]
    simp_rw [houter]
    simp

/-- Extend a prefix `pref : Fin h.1 → Bool × Bool` to `Fin H → Bool × Bool` by padding with
`(false, false)`. -/
private def padPrefix {H : ℕ} (h : Fin H) (pref : Fin h.1 → Bool × Bool) :
    Fin H → Bool × Bool :=
  fun s ↦ if hs : s.1 < h.1 then pref ⟨s.1, hs⟩ else (false, false)

/-- **Lemma `lem:tech-opt`** (`arXiv:2310.19647`, Appendix C.1, `main.tex:1587–1603`):
`E[R_{i*}] = (1/2 + Δ) * ∑_{h < H} E[p_h(0) + p_h(1)]`. -/
theorem twoCoin_optReward_expect {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 20) {H : ℕ}
    {alg : (Fin H → Bool × Bool) → Fin H → Fin 3 → ℝ} (halg : IsTwoCoinAlg alg) :
    twoCoinExpect Δ hΔ0 hΔ1 H (twoCoinOptReward alg) =
      (1 / 2 + Δ) * twoCoinExpect Δ hΔ0 hΔ1 H (fun _ r ↦ twoCoinMass alg r) := by
  have hside : ∀ iStar : Fin 2,
      ∑ r, (twoCoinSeqPMF Δ hΔ0 hΔ1 H iStar r).toReal * twoCoinOptReward alg iStar r =
        (1 / 2 + Δ) * ∑ r, (twoCoinSeqPMF Δ hΔ0 hΔ1 H iStar r).toReal * twoCoinMass alg r := by
    intro iStar
    simp only [twoCoinOptReward, twoCoinMass, mul_sum]
    conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun h _ ↦ ?_
    rw [← mul_sum]
    have hcausal : ∀ r r', (∀ s : Fin H, s.1 < h.1 → r s = r' s) →
        alg r h 0 + alg r h 1 = alg r' h 0 + alg r' h 1 := fun r r' heq ↦ by
      rw [halg.causal r r' h heq]
    fin_cases iStar
    · simp only [Fin.zero_eta, twoCoinSeqPMF, ↓reduceIte]
      rw [sum_iid_causal_mul _ h (fun r ↦ alg r h 0 + alg r h 1) (fun x ↦ boolReward x.1) hcausal]
      have hmean : ∑ x : Bool × Bool,
          (coinPairPMF (biasedCoin Δ hΔ0 hΔ1) fairCoin x).toReal * boolReward x.1 = 1 / 2 + Δ := by
        rw [Fintype.sum_prod_type]
        simp_rw [coinPairPMF_toReal, mul_assoc, ← mul_sum, ← sum_mul, sum_toReal, one_mul]
        exact sum_coinPMF_boolReward _ _ _
      rw [hmean, mul_comm]
    · simp only [Fin.mk_one, twoCoinSeqPMF, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
      rw [sum_iid_causal_mul _ h (fun r ↦ alg r h 0 + alg r h 1) (fun x ↦ boolReward x.2) hcausal]
      have hmean : ∑ x : Bool × Bool,
          (coinPairPMF fairCoin (biasedCoin Δ hΔ0 hΔ1) x).toReal * boolReward x.2 = 1 / 2 + Δ := by
        rw [Fintype.sum_prod_type]
        have h1 : ∀ b₁ : Bool,
            ∑ b₂ : Bool, (coinPairPMF fairCoin (biasedCoin Δ hΔ0 hΔ1) (b₁, b₂)).toReal *
              boolReward b₂ = (fairCoin b₁).toReal * (1 / 2 + Δ) := fun b₁ ↦ by
          simp_rw [coinPairPMF_toReal, mul_assoc]
          rw [← mul_sum, biasedCoin, sum_coinPMF_boolReward]
        simp_rw [h1]
        rw [← sum_mul, sum_toReal, one_mul]
      rw [hmean, mul_comm]
  unfold twoCoinExpect
  rw [hside 0, hside 1]
  ring

/-- **Lemma `lem:tech-algo`** (`arXiv:2310.19647`, Appendix C.1, `main.tex:1627–1676`):
for `Δ ∈ (0, 1 / 20]` and `H ≤ 1 / (400 * Δ^2)`, any causal algorithm satisfies
`E[R_ALG] ≤ (1/2 + Δ/2) * ∑_{h < H} E[p_h(0) + p_h(1)] + (3 / 20) * Δ * H`. -/
theorem twoCoin_algReward_expect_le {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 20)
    {H : ℕ} (hH : (H : ℝ) ≤ 1 / (400 * Δ ^ 2))
    {alg : (Fin H → Bool × Bool) → Fin H → Fin 3 → ℝ} (halg : IsTwoCoinAlg alg) :
    twoCoinExpect Δ hΔ0 hΔ1 H (fun _ r ↦ twoCoinAlgReward alg r) ≤
      (1 / 2 + Δ / 2) * twoCoinExpect Δ hΔ0 hΔ1 H (fun _ r ↦ twoCoinMass alg r) +
        (3 / 20) * Δ * H := by
  let μ₀ := coinPairPMF (biasedCoin Δ hΔ0 hΔ1) fairCoin
  let μ₁ := coinPairPMF fairCoin (biasedCoin Δ hΔ0 hΔ1)
  let μF := coinPairPMF fairCoin fairCoin
  have hmean₀₁ : ∑ x : Bool × Bool, (μ₀ x).toReal * (boolReward x.1 - 1 / 2) = Δ := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ b₁ : Bool,
        ∑ b₂ : Bool, (μ₀ (b₁, b₂)).toReal * (boolReward b₁ - 1 / 2) =
          (biasedCoin Δ hΔ0 hΔ1 b₁).toReal * (boolReward b₁ - 1 / 2) := fun b₁ ↦ by
      simp_rw [μ₀, coinPairPMF_toReal, mul_assoc, ← mul_sum, ← sum_mul, sum_toReal, one_mul]
    simp_rw [h1, mul_sub, sum_sub_distrib, biasedCoin, sum_coinPMF_boolReward, ← sum_mul,
      sum_toReal, one_mul]
    ring
  have hmean₀₂ : ∑ x : Bool × Bool, (μ₀ x).toReal * (boolReward x.2 - 1 / 2) = 0 := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ b₁ : Bool,
        ∑ b₂ : Bool, (μ₀ (b₁, b₂)).toReal * (boolReward b₂ - 1 / 2) = 0 := fun b₁ ↦ by
      simp_rw [μ₀, coinPairPMF_toReal, mul_assoc]
      rw [← mul_sum]
      have hf : ∑ b₂ : Bool, (fairCoin b₂).toReal * (boolReward b₂ - 1 / 2) = 0 := by
        simp_rw [mul_sub, sum_sub_distrib, fairCoin, sum_coinPMF_boolReward, ← sum_mul,
          sum_toReal, one_mul]
        ring
      rw [hf, mul_zero]
    rw [sum_congr rfl fun b₁ _ ↦ h1 b₁, sum_const_zero]
  have hmean₁₁ : ∑ x : Bool × Bool, (μ₁ x).toReal * (boolReward x.1 - 1 / 2) = 0 := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ b₁ : Bool,
        ∑ b₂ : Bool, (μ₁ (b₁, b₂)).toReal * (boolReward b₁ - 1 / 2) =
          (fairCoin b₁).toReal * (boolReward b₁ - 1 / 2) := fun b₁ ↦ by
      simp_rw [μ₁, coinPairPMF_toReal, mul_assoc, ← mul_sum, ← sum_mul, sum_toReal, one_mul]
    simp_rw [h1, mul_sub, sum_sub_distrib, fairCoin, sum_coinPMF_boolReward, ← sum_mul,
      sum_toReal, one_mul]
    ring
  have hmean₁₂ : ∑ x : Bool × Bool, (μ₁ x).toReal * (boolReward x.2 - 1 / 2) = Δ := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ b₁ : Bool,
        ∑ b₂ : Bool, (μ₁ (b₁, b₂)).toReal * (boolReward b₂ - 1 / 2) =
          (fairCoin b₁).toReal * Δ := fun b₁ ↦ by
      simp_rw [μ₁, coinPairPMF_toReal, mul_assoc]
      rw [← mul_sum]
      have hb : ∑ b₂ : Bool, (biasedCoin Δ hΔ0 hΔ1 b₂).toReal * (boolReward b₂ - 1 / 2) = Δ := by
        simp_rw [mul_sub, sum_sub_distrib, biasedCoin, sum_coinPMF_boolReward, ← sum_mul,
          sum_toReal, one_mul]
        ring
      rw [hb]
    simp_rw [h1]
    rw [← sum_mul, sum_toReal, one_mul]
  -- Evaluate the centered reward `E[R_ALG - (1/2) * mass]` per day `h : Fin H`.
  have hday : ∀ h : Fin H,
      (1 / 2 : ℝ) * (∑ r, (iid μ₀ H r).toReal *
          (alg r h 0 * (boolReward (r h).1 - 1 / 2) + alg r h 1 * (boolReward (r h).2 - 1 / 2))) +
        (1 / 2 : ℝ) * (∑ r, (iid μ₁ H r).toReal *
          (alg r h 0 * (boolReward (r h).1 - 1 / 2) + alg r h 1 * (boolReward (r h).2 - 1 / 2))) ≤
      (Δ / 2) * ((1 / 2 : ℝ) * (∑ r, (iid μ₀ H r).toReal * (alg r h 0 + alg r h 1)) +
        (1 / 2 : ℝ) * (∑ r, (iid μ₁ H r).toReal * (alg r h 0 + alg r h 1))) + (3 / 20) * Δ := by
    intro h
    have hh_le : (h.1 : ℝ) ≤ 1 / (400 * Δ ^ 2) :=
      (Nat.cast_le.mpr h.2.le).trans hH
    have hc0 : ∀ r r', (∀ s : Fin H, s.1 < h.1 → r s = r' s) → alg r h 0 = alg r' h 0 :=
      fun r r' heq ↦ congrFun (halg.causal r r' h heq) 0
    have hc1 : ∀ r r', (∀ s : Fin H, s.1 < h.1 → r s = r' s) → alg r h 1 = alg r' h 1 :=
      fun r r' heq ↦ congrFun (halg.causal r r' h heq) 1
    -- Integrate out day `h` on both sides.
    have h0_eq : ∑ r, (iid μ₀ H r).toReal *
          (alg r h 0 * (boolReward (r h).1 - 1 / 2) + alg r h 1 * (boolReward (r h).2 - 1 / 2)) =
        Δ * ∑ r, (iid μ₀ H r).toReal * alg r h 0 := by
      simp_rw [mul_add, sum_add_distrib]
      rw [sum_iid_causal_mul μ₀ h (fun r ↦ alg r h 0) (fun x ↦ boolReward x.1 - 1 / 2) hc0,
        sum_iid_causal_mul μ₀ h (fun r ↦ alg r h 1) (fun x ↦ boolReward x.2 - 1 / 2) hc1,
        hmean₀₁, hmean₀₂]
      ring
    have h1_eq : ∑ r, (iid μ₁ H r).toReal *
          (alg r h 0 * (boolReward (r h).1 - 1 / 2) + alg r h 1 * (boolReward (r h).2 - 1 / 2)) =
        Δ * ∑ r, (iid μ₁ H r).toReal * alg r h 1 := by
      simp_rw [mul_add, sum_add_distrib]
      rw [sum_iid_causal_mul μ₁ h (fun r ↦ alg r h 0) (fun x ↦ boolReward x.1 - 1 / 2) hc0,
        sum_iid_causal_mul μ₁ h (fun r ↦ alg r h 1) (fun x ↦ boolReward x.2 - 1 / 2) hc1,
        hmean₁₁, hmean₁₂]
      ring
    rw [h0_eq, h1_eq]
    -- Reduce expectations of `alg r h` to `iid _ h.1` via `iid_map_prefix`.
    have hproj : ∀ (μ : PMF (Bool × Bool)) (f : (Fin H → Bool × Bool) → ℝ),
        (∀ r r', (∀ s : Fin H, s.1 < h.1 → r s = r' s) → f r = f r') →
        ∑ r : Fin H → Bool × Bool, (iid μ H r).toReal * f r =
          ∑ pref : Fin h.1 → Bool × Bool, (iid μ h.1 pref).toReal * f (padPrefix h pref) := by
      intro μ f hf
      rw [← iid_map_prefix μ h, sum_map_mul]
      refine sum_congr rfl fun r _ ↦ ?_
      congr 1
      refine hf r _ fun s hs ↦ ?_
      simp [padPrefix, hs]
    have htv0 : dist (iid μF h.1) (iid μ₀ h.1) ≤ 1 / 10 :=
      dist_iid_fairPair_biasedLeft_le hΔ0 hΔ1 hh_le
    have htv1 : dist (iid μF h.1) (iid μ₁ h.1) ≤ 1 / 10 :=
      dist_iid_fairPair_biasedRight_le hΔ0 hΔ1 hh_le
    -- Step 1: replace `μ₀` and `μ₁` by `μF` in `E[p_h(0)]` and `E[p_h(1)]`.
    have hbd0 : ∑ r, (iid μ₀ H r).toReal * alg r h 0 ≤
        (∑ r, (iid μF H r).toReal * alg r h 0) + 1 / 10 := by
      rw [hproj μ₀ _ hc0, hproj μF _ hc0]
      have hdiff := abs_sum_mul_sub_le_dist_of_mem_Icc (iid μ₀ h.1) (iid μF h.1)
        (fun pref ↦ alg (padPrefix h pref) h 0) (fun pref ↦ halg.coord_mem_Icc _ h 0)
      rw [dist_comm] at hdiff
      linarith [(abs_le.mp hdiff).2, htv0]
    have hbd1 : ∑ r, (iid μ₁ H r).toReal * alg r h 1 ≤
        (∑ r, (iid μF H r).toReal * alg r h 1) + 1 / 10 := by
      rw [hproj μ₁ _ hc1, hproj μF _ hc1]
      have hdiff := abs_sum_mul_sub_le_dist_of_mem_Icc (iid μ₁ h.1) (iid μF h.1)
        (fun pref ↦ alg (padPrefix h pref) h 1) (fun pref ↦ halg.coord_mem_Icc _ h 1)
      rw [dist_comm] at hdiff
      linarith [(abs_le.mp hdiff).2, htv1]
    -- Step 2: replace `μF` back by `(1/2)(μ₀ + μ₁)` in `E[p_h(0) + p_h(1)]`.
    have hcsum : ∀ r r', (∀ s : Fin H, s.1 < h.1 → r s = r' s) →
        alg r h 0 + alg r h 1 = alg r' h 0 + alg r' h 1 := fun r r' heq ↦ by
      rw [halg.causal r r' h heq]
    have hback0 : ∑ r, (iid μF H r).toReal * (alg r h 0 + alg r h 1) ≤
        (∑ r, (iid μ₀ H r).toReal * (alg r h 0 + alg r h 1)) + 1 / 10 := by
      rw [hproj μF _ hcsum, hproj μ₀ _ hcsum]
      have hdiff := abs_sum_mul_sub_le_dist_of_mem_Icc (iid μF h.1) (iid μ₀ h.1)
        (fun pref ↦ alg (padPrefix h pref) h 0 + alg (padPrefix h pref) h 1)
        (fun pref ↦ halg.pair_sum_mem_Icc _ h)
      linarith [(abs_le.mp hdiff).2, htv0]
    have hback1 : ∑ r, (iid μF H r).toReal * (alg r h 0 + alg r h 1) ≤
        (∑ r, (iid μ₁ H r).toReal * (alg r h 0 + alg r h 1)) + 1 / 10 := by
      rw [hproj μF _ hcsum, hproj μ₁ _ hcsum]
      have hdiff := abs_sum_mul_sub_le_dist_of_mem_Icc (iid μF h.1) (iid μ₁ h.1)
        (fun pref ↦ alg (padPrefix h pref) h 0 + alg (padPrefix h pref) h 1)
        (fun pref ↦ halg.pair_sum_mem_Icc _ h)
      linarith [(abs_le.mp hdiff).2, htv1]
    have hfair_split : (∑ r, (iid μF H r).toReal * alg r h 0) +
        (∑ r, (iid μF H r).toReal * alg r h 1) =
        ∑ r, (iid μF H r).toReal * (alg r h 0 + alg r h 1) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun r _ ↦ by ring
    nlinarith
  -- Sum `hday` over `h : Fin H` and re-add `(1/2) * E[mass]`.
  have hsum_days := sum_le_sum fun h (_ : h ∈ univ) ↦ hday h
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    at hsum_days
  have hdecomp : ∀ (μ : PMF (Bool × Bool)),
      ∑ r, (iid μ H r).toReal * twoCoinAlgReward alg r =
        (∑ h : Fin H, ∑ r, (iid μ H r).toReal *
          (alg r h 0 * (boolReward (r h).1 - 1 / 2) + alg r h 1 * (boolReward (r h).2 - 1 / 2))) +
        (1 / 2 : ℝ) * (∑ h : Fin H, ∑ r, (iid μ H r).toReal * (alg r h 0 + alg r h 1)) := by
    intro μ
    simp only [twoCoinAlgReward, mul_sum]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun h _ ↦ ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun r _ ↦ by ring
  have hmass_eq : ∀ (μ : PMF (Bool × Bool)),
      ∑ r, (iid μ H r).toReal * twoCoinMass alg r =
        ∑ h : Fin H, ∑ r, (iid μ H r).toReal * (alg r h 0 + alg r h 1) := fun μ ↦ by
    simp only [twoCoinMass, mul_sum]
    exact sum_comm
  unfold twoCoinExpect
  have hseq0 : twoCoinSeqPMF Δ hΔ0 hΔ1 H 0 = iid μ₀ H := by simp [twoCoinSeqPMF, μ₀]
  have hseq1 : twoCoinSeqPMF Δ hΔ0 hΔ1 H 1 = iid μ₁ H := by
    simp [twoCoinSeqPMF, μ₁]
  rw [hseq0, hseq1, hdecomp μ₀, hdecomp μ₁, hmass_eq μ₀, hmass_eq μ₁]
  linarith

/-- **Lemma `lem:tech`** (`arXiv:2310.19647`, Section 5.2, `main.tex:1149–1158`):
for `Δ ∈ (0, 1 / 20]` and `H ≤ 1 / (400 * Δ^2)`, any causal algorithm in the two-coin game suffers
expected swap regret between the two coins at least
`Δ * ((1 / 2) * ∑_{h < H} E[p_h(0) + p_h(1)] - (3 / 20) * H)`. -/
theorem twoCoin_localRegret_expect_ge {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 20)
    {H : ℕ} (hH : (H : ℝ) ≤ 1 / (400 * Δ ^ 2))
    {alg : (Fin H → Bool × Bool) → Fin H → Fin 3 → ℝ} (halg : IsTwoCoinAlg alg) :
    Δ * ((1 / 2 : ℝ) * twoCoinExpect Δ hΔ0 hΔ1 H (fun _ r ↦ twoCoinMass alg r) -
        (3 / 20 : ℝ) * H) ≤
      twoCoinExpect Δ hΔ0 hΔ1 H (fun iStar r ↦ twoCoinOptReward alg iStar r -
        twoCoinAlgReward alg r) := by
  have hsub : twoCoinExpect Δ hΔ0 hΔ1 H
        (fun iStar r ↦ twoCoinOptReward alg iStar r - twoCoinAlgReward alg r) =
      twoCoinExpect Δ hΔ0 hΔ1 H (twoCoinOptReward alg) -
        twoCoinExpect Δ hΔ0 hΔ1 H (fun _ r ↦ twoCoinAlgReward alg r) := by
    unfold twoCoinExpect
    simp only [mul_sub, sum_sub_distrib]
    ring
  rw [hsub, twoCoin_optReward_expect hΔ0 hΔ1 halg]
  linarith [twoCoin_algReward_expect_le hΔ0 hΔ1 hH halg]

end TwoCoinGame

end

end Papers.arxiv_2310_19647
