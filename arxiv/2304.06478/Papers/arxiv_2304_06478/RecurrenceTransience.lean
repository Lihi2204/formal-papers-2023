module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iddo Ben-Ari, Rinaldo B. Schinazi, "Can a
   single migrant per generation rescue a dying population?", arXiv:2304.06478,
   https://arxiv.org/abs/2304.06478. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.PotentialTheory
public import Papers.arxiv_2304_06478.BinomialTail
public import Papers.arxiv_2304_06478.Defs

import PaperLib.Probability.MarkovChain.FosterDrift
import PaperLib.Probability.MarkovChain.LyapunovRecurrence
import Mathlib.Data.PNat.Interval

/-!
# Recurrence and Transience Phase Transitions for the Single-Migrant Population Chain

This module establishes the coarse and critical recurrence–transience phase transitions of the
single-migrant demographic Markov chain `migrantKernel c` on `ℕ+` introduced by Ben-Ari and
Schinazi (`arXiv:2304.06478v1`).

Given a mortality sequence `c : ℕ+ → unitInterval` with `0 < c(k) < 1` for every `k : ℕ+`, write
`ρ = lim_{k → ∞} k c(k) ∈ [0, ∞]` when the scaling limit exists:

1. **Coarse phase transition**:
   * When `ρ > 1` (including `ρ = ∞`), linear Foster drift `𝔼_k[X_1] = 1 + k (1 - c(k))` outside a
     finite set implies that every state of `migrantKernel c` is positive recurrent and that
     `migrantKernel c` admits a unique invariant probability measure on `ℕ+`.
   * When `ρ < 1`, the one-step transitions from large states `j` stochastically dominate the
     pushed-forward perturbed Poisson laws `(perturbedPoissonMeasure r ε).map (migrantNextState j)`
     on every upper tail `Set.Ici L`, and `((x : ℝ) + 1) c(x) ≤ 1` holds eventually, making the
     reciprocal `x ↦ 1 / x` exterior-superharmonic and every state transient with `X_n → ∞` almost
     surely.
2. **Critical regime (`c(k) = (1 + η(k)) / k`)**:
   * When `η(k) ≥ 0` (equivalently `k c(k) ≥ 1`), for every `N ≥ 0` the shifted reciprocal
     `t ↦ 1 / (N + X_t)` is a submartingale; when `η(k) ≥ 0` holds eventually, every state of
     `migrantKernel c` is recurrent.
   * When `η(x) ≤ -1 / (1 + x)` (equivalently `(x + 1) c(x) ≤ 1`), the reciprocal `t ↦ 1 / X_t`
     is a supermartingale; when `η(x) ≤ -1 / (1 + x)` holds eventually, every state of
     `migrantKernel c` is transient.

## Main declarations

* `Papers.«arxiv-2304.06478».integral_inv_coe_migrantKernel`,
  `Papers.«arxiv-2304.06478».integral_inv_coe_migrantKernel_le`,
  `Papers.«arxiv-2304.06478».integral_inv_coe_migrantKernel_le_of_mul_le_one`,
  `Papers.«arxiv-2304.06478».transitionOp_inv_coe_migrantKernel_le`,
  `Papers.«arxiv-2304.06478».transitionOp_inv_coe_migrantKernel_le_of_mul_le_one`: exact formula
  `(1 - c(x)^{x + 1}) / ((x + 1)(1 - c(x)))` and superharmonic drift inequalities for the
  reciprocal `y ↦ y⁻¹` under `migrantKernel c`.
* `Papers.«arxiv-2304.06478».migrantNextState_perturbedPoissonMeasure_Ici_le`,
  `Papers.«arxiv-2304.06478».exists_perturbedPoissonMeasure_le_migrantKernel_Ici`: stochastic
  domination of `migrantKernel c j` over `(perturbedPoissonMeasure r ε).map (migrantNextState j)` on
  upper tails `Set.Ici L` in the subcritical regime `ρ < r < 1`.
* `Papers.«arxiv-2304.06478».entranceProb_Iic_migrantKernel_le`,
  `Papers.«arxiv-2304.06478».isTransient_migrantKernel_of_eventually_add_one_mul_le_one`: exterior
  Dirichlet hitting-probability bound `(migrantKernel c).entranceProb (Set.Iic L) x ≤ L / x` and
  resulting transience criterion under eventual `((x : ℝ) + 1) * c(x) ≤ 1`.
* `Papers.«arxiv-2304.06478».isPositiveRecurrent_migrantKernel_of_one_lt`,
  `Papers.«arxiv-2304.06478».existsUnique_invariant_migrantKernel_of_one_lt`,
  `Papers.«arxiv-2304.06478».isPositiveRecurrent_migrantKernel_of_tendsto_real`,
  `Papers.«arxiv-2304.06478».isPositiveRecurrent_migrantKernel_of_tendsto_atTop`: positive
  recurrence and unique stationary probability distribution when `ρ > 1`.
* `Papers.«arxiv-2304.06478».isTransient_migrantKernel_of_lt_one`,
  `Papers.«arxiv-2304.06478».isTransient_migrantKernel_of_tendsto_real`,
  `Papers.«arxiv-2304.06478».ae_tendsto_atTop_migrantKernel_of_lt_one`,
  `Papers.«arxiv-2304.06478».IsMarkovChain.ae_tendsto_atTop_migrantKernel_of_lt_one`: transience
  and almost-sure divergence to `+∞` when `ρ < 1`.
* `Papers.«arxiv-2304.06478».le_integral_one_div_add_migrantKernel`,
  `Papers.«arxiv-2304.06478».submartingale_inv_add_of_one_le_mul`,
  `Papers.«arxiv-2304.06478».submartingale_inv_add_of_eta_nonneg`,
  `Papers.«arxiv-2304.06478».submartingale_inv_add_markovChainLaw_of_eta_nonneg`: shifted-reciprocal
  submartingale property when `η ≥ 0`.
* `Papers.«arxiv-2304.06478».supermartingale_inv_of_add_one_mul_le_one`,
  `Papers.«arxiv-2304.06478».supermartingale_inv_of_eta_le`,
  `Papers.«arxiv-2304.06478».supermartingale_inv_markovChainLaw_of_eta_le`: reciprocal
  supermartingale property when `η(x) ≤ -1 / (1 + x)`.
* `Papers.«arxiv-2304.06478».isRecurrent_migrantKernel_of_eventually_one_le_mul`,
  `Papers.«arxiv-2304.06478».isRecurrent_migrantKernel_of_eta_eventually_nonneg`,
  `Papers.«arxiv-2304.06478».isTransient_migrantKernel_of_eta_eventually_le`: critical-regime
  recurrence and transience criteria.

## Source correspondence

* `main.tex`:
  * Section 2 (`\label{th:transition}`): `isPositiveRecurrent_migrantKernel_of_one_lt`,
    `existsUnique_invariant_migrantKernel_of_one_lt`,
    `isPositiveRecurrent_migrantKernel_of_tendsto_real`,
    `isPositiveRecurrent_migrantKernel_of_tendsto_atTop`,
    `isTransient_migrantKernel_of_lt_one`,
    `isTransient_migrantKernel_of_tendsto_real`,
    `ae_tendsto_atTop_migrantKernel_of_lt_one`,
    `IsMarkovChain.ae_tendsto_atTop_migrantKernel_of_lt_one`.
  * Section 2, line 189 (upper-tail increment domination via `\label{lem:binomial_bound}`):
    `migrantNextState_perturbedPoissonMeasure_Ici_le`,
    `exists_perturbedPoissonMeasure_le_migrantKernel_Ici`.
  * Section 4 (`\label{thm:recurr_crit}`):
    `isRecurrent_migrantKernel_of_eventually_one_le_mul`,
    `isRecurrent_migrantKernel_of_eta_eventually_nonneg`,
    `isTransient_migrantKernel_of_eta_eventually_le`,
    `entranceProb_Iic_migrantKernel_le`,
    `isTransient_migrantKernel_of_eventually_add_one_mul_le_one`.
  * Section 4 (`\label{lem:sub_MG}` and lines 374–385):
    `le_integral_one_div_add_migrantKernel`,
    `submartingale_inv_add_of_one_le_mul`,
    `submartingale_inv_add_of_eta_nonneg`,
    `submartingale_inv_add_markovChainLaw_of_eta_nonneg`,
    `integral_inv_coe_migrantKernel`,
    `integral_inv_coe_migrantKernel_le`,
    `integral_inv_coe_migrantKernel_le_of_mul_le_one`,
    `transitionOp_inv_coe_migrantKernel_le`,
    `transitionOp_inv_coe_migrantKernel_le_of_mul_le_one`,
    `supermartingale_inv_of_add_one_mul_le_one`,
    `supermartingale_inv_of_eta_le`,
    `supermartingale_inv_markovChainLaw_of_eta_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_06478

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal BigOperators Topology unitInterval Papers.arxiv_2304_06478

/-! ### 1. Reciprocal one-step expectation and superharmonic drift -/

/-- Exact one-step expectation of the reciprocal population size under `migrantKernel c x` when
`(c x : ℝ) < 1`:
`∫ y, (y : ℝ)⁻¹ ∂migrantKernel c x = (1 - c(x)^{x + 1}) / ((x + 1)(1 - c(x)))`. -/
theorem integral_inv_coe_migrantKernel {c : ℕ+ → unitInterval} {x : ℕ+}
    (hc : (c x : ℝ) < 1) :
    ∫ y : ℕ+, ((y : ℕ) : ℝ)⁻¹ ∂migrantKernel c x =
      (1 - (c x : ℝ) ^ ((x : ℕ) + 1)) / (((x : ℝ) + 1) * (1 - (c x : ℝ))) := by
  rw [integral_migrantKernel]
  set n : ℕ := (x : ℕ)
  set p : ℝ := (c x : ℝ)
  have h1p : 0 < 1 - p := sub_pos.mpr hc
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hden : ((n : ℝ) + 1) * (1 - p) ≠ 0 := mul_ne_zero hn1.ne' h1p.ne'
  have hreindex :
      ∑ y ∈ Finset.Iic n, Bin(n, c x).real {y} • ((migrantNextState x y : ℕ) : ℝ)⁻¹ =
        ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * p ^ (n - j) * (1 - p) ^ j * (((j + 1 : ℕ) : ℝ))⁻¹ := by
    rw [Nat.range_succ_eq_Iic]
    refine Finset.sum_bij (fun y _ ↦ n - y) (fun y _ ↦ Finset.mem_Iic.mpr (Nat.sub_le n y))
      (fun y₁ hy₁ y₂ hy₂ h ↦ ?_) (fun j hj ↦ ⟨n - j, Finset.mem_Iic.mpr (Nat.sub_le n j), ?_⟩)
      (fun y hy ↦ ?_)
    · have h1 := Finset.mem_Iic.mp hy₁
      have h2 := Finset.mem_Iic.mp hy₂
      omega
    · have hj_le := Finset.mem_Iic.mp hj
      omega
    · have hy_le : y ≤ n := Finset.mem_Iic.mp hy
      have hnxt : (migrantNextState x y : ℕ) = (n - y) + 1 := by
        rw [coe_migrantNextState_of_le hy_le]
        omega
      rw [binomial_real_singleton, hnxt, smul_eq_mul, Nat.choose_symm hy_le,
        Nat.sub_sub_self hy_le]
  rw [hreindex, eq_div_iff hden, Finset.sum_mul]
  have hterm (j : ℕ) :
      (n.choose j : ℝ) * p ^ (n - j) * (1 - p) ^ j * (((j + 1 : ℕ) : ℝ))⁻¹ *
          (((n : ℝ) + 1) * (1 - p)) =
        (1 - p) ^ (j + 1) * p ^ ((n + 1) - (j + 1)) * ((n + 1).choose (j + 1) : ℝ) := by
    have hj1_ne : (((j + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    have hch_nat := Nat.add_one_mul_choose_eq n j
    have hch_real : ((n : ℝ) + 1) * (n.choose j : ℝ) =
        ((n + 1).choose (j + 1) : ℝ) * (((j + 1 : ℕ) : ℝ)) := by
      have hcast : (((n + 1) * n.choose j : ℕ) : ℝ) =
          (((n + 1).choose (j + 1) * (j + 1) : ℕ) : ℝ) := congrArg Nat.cast hch_nat
      simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hcast
    rw [Nat.succ_sub_succ_eq_sub, pow_succ]
    calc
      (n.choose j : ℝ) * p ^ (n - j) * (1 - p) ^ j * (((j + 1 : ℕ) : ℝ))⁻¹ *
          (((n : ℝ) + 1) * (1 - p))
        = (((n : ℝ) + 1) * (n.choose j : ℝ)) * (((j + 1 : ℕ) : ℝ))⁻¹ *
            ((1 - p) ^ j * (1 - p)) * p ^ (n - j) := by ring
      _ = (((n + 1).choose (j + 1) : ℝ) * (((j + 1 : ℕ) : ℝ))) * (((j + 1 : ℕ) : ℝ))⁻¹ *
            ((1 - p) ^ j * (1 - p)) * p ^ (n - j) := by rw [hch_real]
      _ = (1 - p) ^ (j + 1) * p ^ (n - j) * ((n + 1).choose (j + 1) : ℝ) := by
            rw [mul_assoc ((n + 1).choose (j + 1) : ℝ), mul_inv_cancel₀ hj1_ne, mul_one, pow_succ]
            ring
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
  have hbinom :
      ∑ k ∈ Finset.range (n + 2), (1 - p) ^ k * p ^ (n + 1 - k) * ((n + 1).choose k : ℝ) = 1 := by
    rw [← add_pow (1 - p) p (n + 1), sub_add_cancel, one_pow]
  rw [Finset.sum_range_succ' _ (n + 1)] at hbinom
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one]
    at hbinom
  linarith

/-- When `(c x : ℝ) < 1` and `((x : ℝ) + 1) * (c x : ℝ) ≤ 1 + (c x : ℝ) ^ ((x : ℕ) + 1)`, the
one-step expectation of `y ↦ y⁻¹` under `migrantKernel c x` is at most `x⁻¹`. -/
theorem integral_inv_coe_migrantKernel_le {c : ℕ+ → unitInterval} {x : ℕ+}
    (hc : (c x : ℝ) < 1)
    (hle : ((x : ℝ) + 1) * (c x : ℝ) ≤ 1 + (c x : ℝ) ^ ((x : ℕ) + 1)) :
    ∫ y : ℕ+, ((y : ℕ) : ℝ)⁻¹ ∂migrantKernel c x ≤ ((x : ℕ) : ℝ)⁻¹ := by
  rw [integral_inv_coe_migrantKernel hc]
  have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr x.pos
  have hx_ge_one : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast x.pos
  have hp_nonneg : 0 ≤ (c x : ℝ) ^ ((x : ℕ) + 1) := pow_nonneg (c x).2.1 _
  have h1p : 0 < 1 - (c x : ℝ) := sub_pos.mpr hc
  have hden_pos : 0 < ((x : ℝ) + 1) * (1 - (c x : ℝ)) := by positivity
  rw [ ← one_div, div_le_div_iff₀ hden_pos hx_pos]
  nlinarith

private lemma lt_one_of_add_one_mul_le_one {c : ℕ+ → unitInterval} {x : ℕ+}
    (hle : ((x : ℝ) + 1) * (c x : ℝ) ≤ 1) : (c x : ℝ) < 1 := by
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast x.pos
  have hc_nn : 0 ≤ (c x : ℝ) := (c x).2.1
  nlinarith

/-- Corollary of `integral_inv_coe_migrantKernel_le` when `((x : ℝ) + 1) * (c x : ℝ) ≤ 1`
(which automatically implies `(c x : ℝ) < 1`). -/
theorem integral_inv_coe_migrantKernel_le_of_mul_le_one {c : ℕ+ → unitInterval} {x : ℕ+}
    (hle : ((x : ℝ) + 1) * (c x : ℝ) ≤ 1) :
    ∫ y : ℕ+, ((y : ℕ) : ℝ)⁻¹ ∂migrantKernel c x ≤ ((x : ℕ) : ℝ)⁻¹ := by
  refine integral_inv_coe_migrantKernel_le (lt_one_of_add_one_mul_le_one hle) (hle.trans ?_)
  linarith [pow_nonneg (c x).2.1 ((x : ℕ) + 1)]

/-- Extended-nonnegative transition-operator form of `integral_inv_coe_migrantKernel_le`. -/
theorem transitionOp_inv_coe_migrantKernel_le {c : ℕ+ → unitInterval} {x : ℕ+}
    (hc : (c x : ℝ) < 1)
    (hle : ((x : ℝ) + 1) * (c x : ℝ) ≤ 1 + (c x : ℝ) ^ ((x : ℕ) + 1)) :
    (migrantKernel c).transitionOp (fun y : ℕ+ ↦ ((y : ℕ) : ℝ≥0∞)⁻¹) x ≤ ((x : ℕ) : ℝ≥0∞)⁻¹ := by
  have hconv (y : ℕ+) : ((y : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (((y : ℕ) : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr y.pos), ENNReal.ofReal_natCast]
  rw [Kernel.transitionOp_apply]
  simp_rw [hconv]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_migrantKernel c x _)
    (Eventually.of_forall fun y ↦ inv_nonneg.mpr (Nat.cast_nonneg (y : ℕ)))]
  exact ENNReal.ofReal_le_ofReal (integral_inv_coe_migrantKernel_le hc hle)

/-- Extended-nonnegative transition-operator form of
`integral_inv_coe_migrantKernel_le_of_mul_le_one`. -/
theorem transitionOp_inv_coe_migrantKernel_le_of_mul_le_one {c : ℕ+ → unitInterval} {x : ℕ+}
    (hle : ((x : ℝ) + 1) * (c x : ℝ) ≤ 1) :
    (migrantKernel c).transitionOp (fun y : ℕ+ ↦ ((y : ℕ) : ℝ≥0∞)⁻¹) x ≤ ((x : ℕ) : ℝ≥0∞)⁻¹ := by
  refine transitionOp_inv_coe_migrantKernel_le (lt_one_of_add_one_mul_le_one hle) (hle.trans ?_)
  linarith [pow_nonneg (c x).2.1 ((x : ℕ) + 1)]

/-! ### 2. Stochastic domination of `migrantKernel` by `perturbedPoissonMeasure` -/

/-- Whenever `perturbedPoissonPMF r ε` is a valid probability mass function (`0 ≤ r`, `-1 ≤ ε`,
`(1 + ε) r ≤ 1`) dominating `Bin(j, c j)` on `{1, 2, …}`, the pushforward of
`perturbedPoissonMeasure r ε` under `migrantNextState j` is dominated by `migrantKernel c j` on
every upper tail `Set.Ici L`. -/
theorem migrantNextState_perturbedPoissonMeasure_Ici_le
    {c : ℕ+ → unitInterval} {j : ℕ+} {r ε : ℝ}
    (hr : 0 ≤ r) (hε : -1 ≤ ε) (hprod : (1 + ε) * r ≤ 1)
    (hdom : ∀ k : ℕ, 1 ≤ k → Bin((j : ℕ), c j).real {k} ≤ perturbedPoissonPMF r ε k)
    (L : ℕ+) :
    ((perturbedPoissonMeasure r ε).map (migrantNextState j)) (Set.Ici L) ≤
      migrantKernel c j (Set.Ici L) := by
  have hprob_pois : IsProbabilityMeasure (perturbedPoissonMeasure r ε) :=
    isProbabilityMeasure_perturbedPoissonMeasure hr hε hprod
  rw [migrantKernel_apply, Measure.map_apply .of_discrete .of_discrete,
    Measure.map_apply .of_discrete .of_discrete]
  by_cases hLj : j + 1 < L
  · have hemp : migrantNextState j ⁻¹' Set.Ici L = ∅ :=
      Set.eq_empty_of_forall_notMem fun y hy ↦
        (migrantNextState_le_add_one j y).not_gt (hLj.trans_le hy)
    rw [hemp, measure_empty, measure_empty]
  · rcases eq_or_lt_of_le (bot_le : ⊥ ≤ L) with rfl | h1L
    · rw [Set.Ici_bot, Set.preimage_univ, measure_univ, measure_univ]
    · let M : ℕ := (j : ℕ) + 1 - (L : ℕ)
      have hL_ge2 : 2 ≤ (L : ℕ) := by
        change 1 < (L : ℕ) at h1L
        omega
      have hL_le_j1 : (L : ℕ) ≤ (j : ℕ) + 1 := by
        have hle : L ≤ j + 1 := not_lt.mp hLj
        simpa [PNat.add_coe] using (show (L : ℕ) ≤ (j + 1 : ℕ+) from hle)
      have hpre : migrantNextState j ⁻¹' Set.Ici L = Set.Iic M := by
        ext y
        change (L : ℕ) ≤ (migrantNextState j y : ℕ) ↔ y ≤ M
        rw [coe_migrantNextState]
        dsimp only [M]
        omega
      rw [hpre]
      have hcompl_le :
          Bin((j : ℕ), c j) (Set.Iic M)ᶜ ≤ perturbedPoissonMeasure r ε (Set.Iic M)ᶜ := by
        rw [← Measure.tsum_indicator_apply_singleton (Bin((j : ℕ), c j)) (Set.Iic M)ᶜ .of_discrete,
          ← Measure.tsum_indicator_apply_singleton (perturbedPoissonMeasure r ε) (Set.Iic M)ᶜ
            .of_discrete]
        refine tsum_le_tsum fun k ↦ ?_
        by_cases hk : k ∈ (Set.Iic M)ᶜ
        · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk]
          have hk1 : 1 ≤ k := by
            simp only [Set.mem_compl_iff, Set.mem_Iic, not_le] at hk
            omega
          rw [← ENNReal.ofReal_toReal (measure_ne_top (Bin((j : ℕ), c j)) {k}),
            perturbedPoissonMeasure_singleton]
          exact ENNReal.ofReal_le_ofReal (hdom k hk1)
        · rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem hk]
      have hbin_compl := prob_compl_eq_one_sub (μ := Bin((j : ℕ), c j))
        (MeasurableSet.of_discrete : MeasurableSet (Set.Iic M))
      have hpois_compl := prob_compl_eq_one_sub (μ := perturbedPoissonMeasure r ε)
        (MeasurableSet.of_discrete : MeasurableSet (Set.Iic M))
      have hbin_eq : Bin((j : ℕ), c j) (Set.Iic M) = 1 - Bin((j : ℕ), c j) (Set.Iic M)ᶜ := by
        rw [hbin_compl]
        exact (ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one).symm
      have hpois_eq : perturbedPoissonMeasure r ε (Set.Iic M) =
          1 - perturbedPoissonMeasure r ε (Set.Iic M)ᶜ := by
        rw [hpois_compl]
        exact (ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one).symm
      rw [hpois_eq, hbin_eq]
      exact tsub_le_tsub_left hcompl_le 1

/-- When `lim_{k → ∞} k c(k) = ρ < 1` and `r ∈ (ρ, 1)`, there exist `ε > 0` with `(1 + ε) r < 1`
and `J : ℕ+` such that for all `j ≥ J` and all `L : ℕ+`, `migrantKernel c j` dominates
`(perturbedPoissonMeasure r ε).map (migrantNextState j)` on `Set.Ici L`. -/
theorem exists_perturbedPoissonMeasure_le_migrantKernel_Ici
    {c : ℕ+ → unitInterval} {ρ : ℝ≥0∞}
    (hρ : Tendsto (fun k : ℕ+ ↦ ENNReal.ofReal ((k : ℝ) * (c k : ℝ))) atTop (𝓝 ρ))
    {r : ℝ} (hr_gt : ρ < ENNReal.ofReal r) (hr_lt : r < 1) :
    ∃ ε > 0, (1 + ε) * r < 1 ∧ ∃ J : ℕ+, ∀ j : ℕ+, J ≤ j → ∀ L : ℕ+,
      ((perturbedPoissonMeasure r ε).map (migrantNextState j)) (Set.Ici L) ≤
        migrantKernel c j (Set.Ici L) := by
  have hr_pos : 0 < r := by
    by_contra hle
    push Not at hle
    simp [ENNReal.ofReal_of_nonpos hle] at hr_gt
  obtain ⟨ε, hε_pos, hprod, J, hJ⟩ := exists_binomial_le_perturbedPoissonPMF hρ hr_gt hr_lt
  refine ⟨ε, hε_pos, hprod, J, fun j hj L ↦ ?_⟩
  exact migrantNextState_perturbedPoissonMeasure_Ici_le hr_pos.le (by linarith) hprod.le
    (hJ j hj).2 L

/-! ### 3. Eventual-barrier hitting bound and transience criterion -/

/-- Exterior Dirichlet hitting-probability bound: if `((y : ℝ) + 1) * (c y : ℝ) ≤ 1` holds for every
`y > L`, then from every initial state `x : ℕ+`,
`(migrantKernel c).entranceProb (Set.Iic L) x ≤ (L : ℝ≥0∞) / (x : ℝ≥0∞)`. -/
theorem entranceProb_Iic_migrantKernel_le {c : ℕ+ → unitInterval} {L : ℕ+}
    (hc : ∀ y : ℕ+, L < y → ((y : ℝ) + 1) * (c y : ℝ) ≤ 1) (x : ℕ+) :
    (migrantKernel c).entranceProb (Set.Iic L) x ≤ (L : ℝ≥0∞) / (x : ℝ≥0∞) := by
  refine (migrantKernel c).entranceProb_le_of_exterior_dirichlet
    (v := fun y : ℕ+ ↦ (L : ℝ≥0∞) / (y : ℝ≥0∞)) .of_discrete (fun y hy ↦ ?_) (fun y hy ↦ ?_) x
  · have hy0 : ((y : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr y.ne_zero
    have hy_top : ((y : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top (y : ℕ)
    rw [ENNReal.le_div_iff_mul_le (.inl hy0) (.inl hy_top), one_mul]
    exact Nat.cast_le.mpr (show (y : ℕ) ≤ (L : ℕ) from hy)
  · have hy_gt : L < y := not_le.mp hy
    have hy_mul : ((y : ℝ) + 1) * (c y : ℝ) ≤ 1 := hc y hy_gt
    have hv_eq : (fun z : ℕ+ ↦ (L : ℝ≥0∞) / (z : ℝ≥0∞)) =
        (L : ℝ≥0∞) • fun z : ℕ+ ↦ ((z : ℕ) : ℝ≥0∞)⁻¹ :=
      funext fun z ↦ div_eq_mul_inv (L : ℝ≥0∞) ((z : ℕ) : ℝ≥0∞)
    rw [hv_eq, (migrantKernel c).transitionOp_smul (L : ℝ≥0∞) .of_discrete, Pi.smul_apply,
      smul_eq_mul, div_eq_mul_inv]
    exact mul_le_mul_right (transitionOp_inv_coe_migrantKernel_le_of_mul_le_one hy_mul) _

/-- If `0 < c k < 1` for all `k : ℕ+` and `((x : ℝ) + 1) * (c x : ℝ) ≤ 1` holds eventually, then
every state of `migrantKernel c` is transient. -/
theorem isTransient_migrantKernel_of_eventually_add_one_mul_le_one
    {c : ℕ+ → unitInterval} (hc : ∀ k : ℕ+, 0 < (c k : ℝ) ∧ (c k : ℝ) < 1)
    (hev : ∀ᶠ x : ℕ+ in atTop, ((x : ℝ) + 1) * (c x : ℝ) ≤ 1) (x : ℕ+) :
    (migrantKernel c).IsTransient x := by
  rw [Kernel.isTransient_iff]
  intro hrec
  have hirr : (migrantKernel c).IsIrreducible Measure.count := isIrreducible_migrantKernel hc
  obtain ⟨L, hL⟩ := eventually_atTop.mp hev
  have hbar : (migrantKernel c).entranceProb (Set.Iic L) (L + 1) ≤
      (L : ℝ≥0∞) / ((L + 1 : ℕ+) : ℝ≥0∞) :=
    entranceProb_Iic_migrantKernel_le (fun y hy ↦ hL y hy.le) (L + 1)
  have hmono : (migrantKernel c).entranceProb {1} (L + 1) ≤
      (migrantKernel c).entranceProb (Set.Iic L) (L + 1) := by
    rw [Kernel.entranceProb_def, Kernel.entranceProb_def]
    refine measure_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, ne_eq, hittingAfter_eq_top_iff, not_forall, not_not] at hω ⊢
    obtain ⟨n, hn0, hn1⟩ := hω
    exact ⟨n, hn0, Set.mem_singleton_iff.mp hn1 ▸ (bot_le : (1 : ℕ+) ≤ L)⟩
  have hhit_ae := hrec.ae_hittingAfter_ne_top_of_isIrreducible (Measure.dirac (L + 1)) 1
  have hent_one : (migrantKernel c).entranceProb {1} (L + 1) = 1 := by
    rw [Kernel.entranceProb_def]
    exact (prob_compl_eq_zero_iff
      (TauCeti.Probability.measurableSet_hittingAfter_coord_ne_top
        (measurableSet_singleton (1 : ℕ+)) 0)).mp (ae_iff.mp hhit_ae)
  have hlt_one : (L : ℝ≥0∞) / ((L + 1 : ℕ+) : ℝ≥0∞) < 1 := by
    have hne0 : (((L + 1 : ℕ+) : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (L + 1).ne_zero
    have hnetop : (((L + 1 : ℕ+) : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    rw [ENNReal.div_lt_iff (.inl hne0) (.inl hnetop), one_mul]
    exact Nat.cast_lt.mpr (by simp [PNat.add_coe])
  exact ((hent_one ▸ hmono).trans hbar).not_gt hlt_one

/-! ### 4. Coarse phase transition by `ρ = lim_{k → ∞} k c(k)` (`\label{th:transition}`) -/

private lemma summable_and_tsum_real_mul_coe_migrantKernel (c : ℕ+ → unitInterval) (k : ℕ+) :
    Summable (fun y : ℕ+ ↦ (migrantKernel c k).real {y} * (y : ℝ)) ∧
      ∑' y : ℕ+, (migrantKernel c k).real {y} * (y : ℝ) = 1 + (k : ℝ) * (1 - (c k : ℝ)) := by
  have hsumm : Summable fun y : ℕ+ ↦ (migrantKernel c k).real {y} * (y : ℝ) := by
    refine summable_of_ne_finset_zero (s := Finset.Iic (k + 1)) fun y hy ↦ ?_
    have hgt : k + 1 < y := not_le.mp (by simpa only [Finset.mem_Iic] using hy)
    rw [migrantKernel_real_singleton_eq_zero_of_gt c hgt, zero_mul]
  refine ⟨hsumm, ?_⟩
  have hμ_eq : migrantKernel c k =
      Measure.sum fun y : ℕ+ ↦ migrantKernel c k {y} • Measure.dirac y := by
    ext s hs
    rw [Measure.sum_apply _ hs, ← Measure.tsum_indicator_apply_singleton (migrantKernel c k) s hs]
    refine tsum_congr fun y ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    by_cases hy : y ∈ s <;> simp [hy]
  have hint : ∫ y : ℕ+, (y : ℝ) ∂migrantKernel c k =
      ∑' y : ℕ+, (migrantKernel c k).real {y} * (y : ℝ) := by
    conv_lhs => rw [hμ_eq]
    simpa only [Measure.real, smul_eq_mul, id_eq] using
      MeasureTheory.integral_sum_dirac (E := ℝ) (f := fun y : ℕ+ ↦ (y : ℝ)) (x := id)
        (fun y ↦ measure_ne_top (migrantKernel c k) {y})
  rw [← hint, integral_coe_migrantKernel]

/-- **Positive recurrence for `ρ > 1`.** If `0 < c k < 1` for every `k : ℕ+` and
`ENNReal.ofReal (k * c k) → ρ` with `1 < ρ` (finite or `∞`), then every state of `migrantKernel c`
is positive recurrent. -/
theorem isPositiveRecurrent_migrantKernel_of_one_lt
    {c : ℕ+ → unitInterval} {ρ : ℝ≥0∞}
    (hc : ∀ k : ℕ+, 0 < (c k : ℝ) ∧ (c k : ℝ) < 1)
    (hρ : Tendsto (fun k : ℕ+ ↦ ENNReal.ofReal ((k : ℝ) * (c k : ℝ))) atTop (𝓝 ρ))
    (hgt : 1 < ρ) (x : ℕ+) :
    (migrantKernel c).IsPositiveRecurrent x := by
  have hirr : (migrantKernel c).IsIrreducible Measure.count := isIrreducible_migrantKernel hc
  obtain ⟨r, hr1, hrρ⟩ : ∃ r : ℝ, 1 < r ∧ ENNReal.ofReal r < ρ := by
    by_cases htop : ρ = ∞
    · exact ⟨2, by norm_num, htop ▸ ENNReal.ofReal_lt_top⟩
    · have htoReal : 1 < ρ.toReal := by
        by_contra hle
        push Not at hle
        have hle' : ρ ≤ 1 := by
          rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal hle
        exact hgt.not_ge hle'
      have hmid_lt : (1 + ρ.toReal) / 2 < ρ.toReal := by linarith
      refine ⟨(1 + ρ.toReal) / 2, by linarith, ?_⟩
      conv_rhs => rw [← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans htoReal)).mpr hmid_lt
  have hev : ∀ᶠ k : ℕ+ in atTop, r ≤ (k : ℝ) * (c k : ℝ) := by
    filter_upwards [hρ.eventually (lt_mem_nhds hrρ)] with k hk
    by_contra hlt
    push Not at hlt
    exact hk.not_ge (ENNReal.ofReal_le_ofReal hlt.le)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev
  set A : Set ℕ+ := {k : ℕ+ | (k : ℝ) * (c k : ℝ) < r} ∪ {1}
  have hA_fin : A.Finite := by
    refine ((Set.finite_Iio K₀).subset fun k hk ↦ ?_).union (Set.finite_singleton 1)
    exact lt_of_not_ge fun hge ↦ hk.not_ge (hK₀ k hge)
  have hA_ne : A.Nonempty := ⟨1, Or.inr rfl⟩
  refine (migrantKernel c).isPositiveRecurrent_of_foster_real A hA_fin hA_ne (r - 1)
    (sub_pos.mpr hr1) (fun y : ℕ+ ↦ (y : ℝ)) (fun y ↦ Nat.cast_nonneg (y : ℕ))
    (fun k hk ↦ ?_) (fun a _ ↦ (summable_and_tsum_real_mul_coe_migrantKernel c a).1) x
  have hkr : r ≤ (k : ℝ) * (c k : ℝ) := not_lt.mp fun hlt ↦ hk (Or.inl hlt)
  obtain ⟨hsumm, htsum⟩ := summable_and_tsum_real_mul_coe_migrantKernel c k
  refine ⟨hsumm, ?_⟩
  rw [htsum]
  linarith

/-- When `0 < c k < 1` for every `k : ℕ+` and `ENNReal.ofReal (k * c k) → ρ > 1`, `migrantKernel c`
admits a unique invariant probability measure on `ℕ+`. -/
theorem existsUnique_invariant_migrantKernel_of_one_lt
    {c : ℕ+ → unitInterval} {ρ : ℝ≥0∞}
    (hc : ∀ k : ℕ+, 0 < (c k : ℝ) ∧ (c k : ℝ) < 1)
    (hρ : Tendsto (fun k : ℕ+ ↦ ENNReal.ofReal ((k : ℝ) * (c k : ℝ))) atTop (𝓝 ρ))
    (hgt : 1 < ρ) :
    ∃! π : Measure ℕ+, IsProbabilityMeasure π ∧ (migrantKernel c).Invariant π := by
  have hirr : (migrantKernel c).IsIrreducible Measure.count := isIrreducible_migrantKernel hc
  have hpos : (migrantKernel c).IsPositiveRecurrent 1 :=
    isPositiveRecurrent_migrantKernel_of_one_lt hc hρ hgt 1
  refine ⟨(migrantKernel c).excursionProbMeasure 1,
    ⟨hpos.isProbabilityMeasure_excursionProbMeasure, hpos.invariant_excursionProbMeasure⟩,
    fun μ ⟨hprob, hinv⟩ ↦ ?_⟩
  have : IsProbabilityMeasure μ := hprob
  exact hinv.eq_excursionProbMeasure 1

/-- Finite-limit specialization of `isPositiveRecurrent_migrantKernel_of_one_lt` when
`(k : ℝ) * (c k : ℝ) → ρ` in `ℝ` with `1 < ρ`. -/
theorem isPositiveRecurrent_migrantKernel_of_tendsto_real
    {c : ℕ+ → unitInterval} {ρ : ℝ}
    (hc : ∀ k : ℕ+, 0 < (c k : ℝ) ∧ (c k : ℝ) < 1)
    (hρ : Tendsto (fun k : ℕ+ ↦ (k : ℝ) * (c k : ℝ)) atTop (𝓝 ρ))
    (hgt : 1 < ρ) (x : ℕ+) :
    (migrantKernel c).IsPositiveRecurrent x := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans hgt
  have hgt_enn : (1 : ℝ≥0∞) < ENNReal.ofReal ρ := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff hρ_pos).mpr hgt
  exact isPositiveRecurrent_migrantKernel_of_one_lt hc
    ((tendsto_ofReal_mul_nhds_ofReal_iff hρ_pos.le).mpr hρ) hgt_enn x

/-- Infinite-limit specialization of `isPositiveRecurrent_migrantKernel_of_one_lt` when
`(k : ℝ) * (c k : ℝ) → +∞`. -/
theorem isPositiveRecurrent_migrantKernel_of_tendsto_atTop
    {c : ℕ+ → unitInterval}
    (hc : ∀ k : ℕ+, 0 < (c k : ℝ) ∧ (c k : ℝ) < 1)
    (hρ : Tendsto (fun k : ℕ+ ↦ (k : ℝ) * (c k : ℝ)) atTop atTop) (x : ℕ+) :
    (migrantKernel c).IsPositiveRecurrent x :=
  isPositiveRecurrent_migrantKernel_of_one_lt hc (tendsto_ofReal_mul_nhds_top_iff.mpr hρ)
    ENNReal.one_lt_top x

/-- **Transience for `ρ < 1`.** If `0 < c k < 1` for every `k : ℕ+` and
`ENNReal.ofReal (k * c k) → ρ` with `ρ < 1`, then every state of `migrantKernel c` is transient. -/
theorem isTransient_migrantKernel_of_lt_one
    {c : ℕ+ → unitInterval} {ρ : ℝ≥0∞}
    (hc : ∀ k : ℕ+, 0 < (c k : ℝ) ∧ (c k : ℝ) < 1)
    (hρ : Tendsto (fun k : ℕ+ ↦ ENNReal.ofReal ((k : ℝ) * (c k : ℝ))) atTop (𝓝 ρ))
    (hlt : ρ < 1) (x : ℕ+) :
    (migrantKernel c).IsTransient x := by
  have htop : ρ ≠ ∞ := (hlt.trans ENNReal.one_lt_top).ne
  have htoReal_lt : ρ.toReal < 1 := by
    by_contra hge
    push Not at hge
    have hge' : (1 : ℝ≥0∞) ≤ ρ := by
      rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hge
    exact hlt.not_ge hge'
  let r : ℝ := (ρ.toReal + 1) / 2
  have hr_pos : 0 < r := by
    dsimp only [r]
    have hnn : 0 ≤ ρ.toReal := ENNReal.toReal_nonneg
    linarith
  have hr_lt : r < 1 := by
    dsimp only [r]
    linarith
  have hr_gt : ρ < ENNReal.ofReal r := by
    have hlt_r : ρ.toReal < r := by
      dsimp only [r]
      linarith
    rw [← ENNReal.ofReal_toReal htop]
    exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hlt_r
  have hev_r : ∀ᶠ k : ℕ+ in atTop, (k : ℝ) * (c k : ℝ) ≤ r := by
    filter_upwards [hρ.eventually (gt_mem_nhds hr_gt)] with k hk
    exact ((ENNReal.ofReal_lt_ofReal_iff hr_pos).mp hk).le
  obtain ⟨N, hN⟩ := exists_nat_gt (r / (1 - r))
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  have hN_pos : 0 < N := by
    have hpos : (0 : ℝ) < (N : ℝ) := (div_pos hr_pos h1r_pos).trans hN
    exact_mod_cast hpos
  let K₁ : ℕ+ := ⟨N, hN_pos⟩
  have hev_big : ∀ᶠ k : ℕ+ in atTop, K₁ ≤ k := eventually_ge_atTop K₁
  refine isTransient_migrantKernel_of_eventually_add_one_mul_le_one hc ?_ x
  filter_upwards [hev_r, hev_big] with k hkr hkN
  have hNk : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkN
  have hr_le : r ≤ (1 - r) * (k : ℝ) := by
    have h1 : r ≤ (N : ℝ) * (1 - r) := (div_le_iff₀ h1r_pos).mp hN.le
    nlinarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr k.pos
  have hc_le : (c k : ℝ) ≤ 1 - r := by nlinarith
  nlinarith

/-- Real-limit specialization of `isTransient_migrantKernel_of_lt_one` when
`(k : ℝ) * (c k : ℝ) → ρ` in `ℝ` with `ρ < 1`. -/
theorem isTransient_migrantKernel_of_tendsto_real
    {c : ℕ+ → unitInterval} {ρ : ℝ}
    (hc : ∀ k : ℕ+, 0 < (c k : ℝ) ∧ (c k : ℝ) < 1)
    (hρ : Tendsto (fun k : ℕ+ ↦ (k : ℝ) * (c k : ℝ)) atTop (𝓝 ρ))
    (hlt : ρ < 1) (x : ℕ+) :
    (migrantKernel c).IsTransient x := by
  have hρ0 : 0 ≤ ρ :=
    ge_of_tendsto hρ (Eventually.of_forall fun k ↦ mul_nonneg (Nat.cast_nonneg _) (c k).2.1)
  have hlt_enn : ENNReal.ofReal ρ < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hlt
  exact isTransient_migrantKernel_of_lt_one hc
    ((tendsto_ofReal_mul_nhds_ofReal_iff hρ0).mpr hρ) hlt_enn x

/-- Under `markovChainLaw ν (migrantKernel c)` in the subcritical regime `ρ < 1` with
`0 < c k < 1` for all `k`, almost every population trajectory diverges to `+∞`. -/
theorem ae_tendsto_atTop_migrantKernel_of_lt_one
    {c : ℕ+ → unitInterval} {ρ : ℝ≥0∞}
    (hc : ∀ k : ℕ+, 0 < (c k : ℝ) ∧ (c k : ℝ) < 1)
    (hρ : Tendsto (fun k : ℕ+ ↦ ENNReal.ofReal ((k : ℝ) * (c k : ℝ))) atTop (𝓝 ρ))
    (hlt : ρ < 1) (ν : Measure ℕ+) :
    ∀ᵐ ω ∂markovChainLaw ν (migrantKernel c), Tendsto (fun n : ℕ ↦ ω n) atTop atTop :=
  ae_tendsto_atTop_of_forall_isTransient (isTransient_migrantKernel_of_lt_one hc hρ hlt) ν

/-- Filtered-process version of `ae_tendsto_atTop_migrantKernel_of_lt_one` on any finite measure
space. -/
theorem IsMarkovChain.ae_tendsto_atTop_migrantKernel_of_lt_one
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℕ+} {c : ℕ+ → unitInterval} {ρ : ℝ≥0∞} {P : Measure Ω}
    [IsFiniteMeasure P] (hMC : IsMarkovChain ℱ X (migrantKernel c) P)
    (hc : ∀ k : ℕ+, 0 < (c k : ℝ) ∧ (c k : ℝ) < 1)
    (hρ : Tendsto (fun k : ℕ+ ↦ ENNReal.ofReal ((k : ℝ) * (c k : ℝ))) atTop (𝓝 ρ))
    (hlt : ρ < 1) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ X n ω) atTop atTop :=
  Papers.arxiv_2304_06478.IsMarkovChain.ae_tendsto_atTop_of_forall_isTransient hMC
    (isTransient_migrantKernel_of_lt_one hc hρ hlt)

/-! ### 5. Shifted-reciprocal submartingale (`\label{lem:sub_MG}`) and critical supermartingale -/

private lemma one_div_sub_le_one_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 / b - (a - b) / b ^ 2 ≤ 1 / a := by
  have hdiff : 1 / a - (1 / b - (a - b) / b ^ 2) = (a - b) ^ 2 / (a * b ^ 2) := by
    field_simp [ha.ne', hb.ne']
    ring
  have hnn : 0 ≤ (a - b) ^ 2 / (a * b ^ 2) := by positivity
  linarith

/-- One-step subharmonicity of the shifted reciprocal `y ↦ 1 / (N + y)` (`N ≥ 0`) at state `k`
whenever `1 ≤ (k : ℝ) * (c k : ℝ)`. -/
theorem le_integral_one_div_add_migrantKernel {c : ℕ+ → unitInterval} {k : ℕ+}
    (hc : 1 ≤ (k : ℝ) * (c k : ℝ)) {N : ℝ} (hN : 0 ≤ N) :
    1 / (N + (k : ℝ)) ≤ ∫ y : ℕ+, 1 / (N + (y : ℝ)) ∂migrantKernel c k := by
  set μ : ℝ := 1 + (k : ℝ) * (1 - (c k : ℝ))
  set b : ℝ := N + μ
  have h1c_nn : 0 ≤ 1 - (c k : ℝ) := sub_nonneg.mpr (c k).2.2
  have hμ_ge1 : 1 ≤ μ := by
    dsimp only [μ]
    linarith [mul_nonneg (Nat.cast_nonneg (k : ℕ)) h1c_nn]
  have hb_pos : 0 < b := by
    dsimp only [b]
    linarith
  have hpt (y : ℕ+) : 1 / b - ((y : ℝ) - μ) / b ^ 2 ≤ 1 / (N + (y : ℝ)) := by
    have hy_pos : 0 < N + (y : ℝ) := by
      have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast y.pos
      linarith
    have hsub : (N + (y : ℝ)) - b = (y : ℝ) - μ := by
      dsimp only [b]
      ring
    rw [← hsub]
    exact one_div_sub_le_one_div hy_pos hb_pos
  have hint_lhs :
      ∫ y : ℕ+, (1 / b - ((y : ℝ) - μ) / b ^ 2) ∂migrantKernel c k = 1 / b := by
    rw [integral_sub (integrable_migrantKernel c k _) (integrable_migrantKernel c k _),
      integral_const, probReal_univ, one_smul, integral_div,
      integral_sub (integrable_migrantKernel c k _) (integrable_migrantKernel c k _),
      integral_coe_migrantKernel, integral_const, probReal_univ, one_smul]
    dsimp only [μ]
    ring
  have hb_le : b ≤ N + (k : ℝ) := by
    dsimp only [b, μ]
    linarith
  calc
    1 / (N + (k : ℝ)) ≤ 1 / b := one_div_le_one_div_of_le hb_pos hb_le
    _ = ∫ y : ℕ+, (1 / b - ((y : ℝ) - μ) / b ^ 2) ∂migrantKernel c k := hint_lhs.symm
    _ ≤ ∫ y : ℕ+, 1 / (N + (y : ℝ)) ∂migrantKernel c k :=
        integral_mono (integrable_migrantKernel c k _) (integrable_migrantKernel c k _) hpt

/-- Intrinsic `1 ≤ k * c k` form of the shifted-reciprocal submartingale: for any `N ≥ 0` and any
filtered Markov chain `X` with kernel `migrantKernel c` on a finite measure space, if
`1 ≤ (k : ℝ) * (c k : ℝ)` for every `k : ℕ+`, then `t ↦ 1 / (N + X_t)` is a submartingale. -/
theorem submartingale_inv_add_of_one_le_mul
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℕ+} {c : ℕ+ → unitInterval} {P : Measure Ω} [IsFiniteMeasure P]
    (hMC : IsMarkovChain ℱ X (migrantKernel c) P)
    (hc : ∀ k : ℕ+, 1 ≤ (k : ℝ) * (c k : ℝ)) {N : ℝ} (hN : 0 ≤ N) :
    Submartingale (fun t ω ↦ 1 / (N + (X t ω : ℝ))) ℱ P := by
  let u : ℕ+ → ℝ := fun k ↦ 1 / (N + (k : ℝ))
  have hu_bdd : ∀ k : ℕ+, ‖u k‖ ≤ 1 := fun k ↦ by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast k.pos
    have hpos : 0 < N + (k : ℝ) := by linarith
    rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hpos)]
    exact div_le_one_of_le₀ (by linarith) hpos.le
  have hadp : StronglyAdapted ℱ (fun t ω ↦ u (X t ω)) := fun t ↦
    (StronglyMeasurable.of_discrete : StronglyMeasurable u).comp_measurable (hMC.adapted t)
  have hint : ∀ t : ℕ, Integrable (fun ω ↦ u (X t ω)) P := fun t ↦
    ⟨(hadp t).mono (ℱ.le t) |>.aestronglyMeasurable,
      .of_bounded (Eventually.of_forall fun ω ↦ hu_bdd (X t ω))⟩
  refine submartingale_nat hadp hint fun t ↦ ?_
  filter_upwards [hMC.condExp_eq t u .of_discrete ⟨1, hu_bdd⟩] with ω hω
  rw [hω]
  exact le_integral_one_div_add_migrantKernel (hc (X t ω)) hN

/-- **Shifted-reciprocal submartingale.** When `c(k) = (1 + η(k)) / k` with `η(k) ≥ 0` for all
`k : ℕ+`, for every `N ≥ 0` the process `t ↦ 1 / (N + X_t)` is a submartingale with respect to
`(ℱ, P)`. -/
theorem submartingale_inv_add_of_eta_nonneg
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℕ+} {c : ℕ+ → unitInterval} {η : ℕ+ → ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] (hMC : IsMarkovChain ℱ X (migrantKernel c) P)
    (hc_eta : ∀ k : ℕ+, (c k : ℝ) = (1 + η k) / (k : ℝ))
    (hη : ∀ k : ℕ+, 0 ≤ η k) {N : ℝ} (hN : 0 ≤ N) :
    Submartingale (fun t ω ↦ 1 / (N + (X t ω : ℝ))) ℱ P := by
  refine submartingale_inv_add_of_one_le_mul hMC (fun k ↦ ?_) hN
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.ne_zero
  rw [hc_eta k, mul_div_cancel₀ _ hk_ne]
  linarith [hη k]

/-- Canonical path-space version of `submartingale_inv_add_of_eta_nonneg` under
`markovChainLaw ν (migrantKernel c)` relative to `Filtration.piLE`. -/
theorem submartingale_inv_add_markovChainLaw_of_eta_nonneg
    {c : ℕ+ → unitInterval} {η : ℕ+ → ℝ} (ν : Measure ℕ+) [IsFiniteMeasure ν]
    (hc_eta : ∀ k : ℕ+, (c k : ℝ) = (1 + η k) / (k : ℝ))
    (hη : ∀ k : ℕ+, 0 ≤ η k) {N : ℝ} (hN : 0 ≤ N) :
    Submartingale (fun t (ω : ℕ → ℕ+) ↦ 1 / (N + (ω t : ℝ))) Filtration.piLE
      (markovChainLaw ν (migrantKernel c)) :=
  submartingale_inv_add_of_eta_nonneg (isMarkovChain_markovChainLaw ν (migrantKernel c))
    hc_eta hη hN

/-- Intrinsic `((x : ℝ) + 1) * c(x) ≤ 1` form of the reciprocal supermartingale: for any filtered
Markov chain `X` with kernel `migrantKernel c` on a finite measure space, if
`((x : ℝ) + 1) * (c x : ℝ) ≤ 1` for all `x : ℕ+`, then `t ↦ 1 / X_t` is a supermartingale. -/
theorem supermartingale_inv_of_add_one_mul_le_one
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℕ+} {c : ℕ+ → unitInterval} {P : Measure Ω} [IsFiniteMeasure P]
    (hMC : IsMarkovChain ℱ X (migrantKernel c) P)
    (hle : ∀ x : ℕ+, ((x : ℝ) + 1) * (c x : ℝ) ≤ 1) :
    Supermartingale (fun t ω ↦ 1 / (X t ω : ℝ)) ℱ P := by
  let u : ℕ+ → ℝ := fun k ↦ 1 / (k : ℝ)
  have hu_bdd : ∀ k : ℕ+, ‖u k‖ ≤ 1 := fun k ↦ by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast k.pos
    have hpos : (0 : ℝ) < (k : ℝ) := by linarith
    rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hpos)]
    exact div_le_one_of_le₀ hk1 hpos.le
  have hadp : StronglyAdapted ℱ (fun t ω ↦ u (X t ω)) := fun t ↦
    (StronglyMeasurable.of_discrete : StronglyMeasurable u).comp_measurable (hMC.adapted t)
  have hint : ∀ t : ℕ, Integrable (fun ω ↦ u (X t ω)) P := fun t ↦
    ⟨(hadp t).mono (ℱ.le t) |>.aestronglyMeasurable,
      .of_bounded (Eventually.of_forall fun ω ↦ hu_bdd (X t ω))⟩
  refine supermartingale_nat hadp hint fun t ↦ ?_
  filter_upwards [hMC.condExp_eq t u .of_discrete ⟨1, hu_bdd⟩] with ω hω
  rw [hω]
  simpa only [u, one_div] using
    integral_inv_coe_migrantKernel_le_of_mul_le_one (hle (X t ω))

private lemma add_one_mul_le_one_of_eta_le {c : ℕ+ → unitInterval} {η : ℕ+ → ℝ} {x : ℕ+}
    (hc_eta : (c x : ℝ) = (1 + η x) / (x : ℝ))
    (hη : η x ≤ -(1 / (1 + (x : ℝ)))) :
    ((x : ℝ) + 1) * (c x : ℝ) ≤ 1 := by
  have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr x.pos
  have hx1_pos : (0 : ℝ) < 1 + (x : ℝ) := by linarith
  have hmul_eta : (1 + (x : ℝ)) * η x ≤ -1 := by
    have h1 := mul_le_mul_of_nonneg_left hη hx1_pos.le
    have hcancel : (1 + (x : ℝ)) * -(1 / (1 + (x : ℝ))) = -1 := by
      field_simp [hx1_pos.ne']
    linarith
  rw [hc_eta, ← mul_div_assoc, div_le_one hx_pos]
  linarith

/-- **Critical reciprocal supermartingale.** When `c(k) = (1 + η(k)) / k` and
`η(x) ≤ -(1 / (1 + x))` for all `x : ℕ+`, the process `t ↦ 1 / X_t` is a supermartingale with
respect to `(ℱ, P)`. -/
theorem supermartingale_inv_of_eta_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℕ+} {c : ℕ+ → unitInterval} {η : ℕ+ → ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] (hMC : IsMarkovChain ℱ X (migrantKernel c) P)
    (hc_eta : ∀ k : ℕ+, (c k : ℝ) = (1 + η k) / (k : ℝ))
    (hη : ∀ x : ℕ+, η x ≤ -(1 / (1 + (x : ℝ)))) :
    Supermartingale (fun t ω ↦ 1 / (X t ω : ℝ)) ℱ P :=
  supermartingale_inv_of_add_one_mul_le_one hMC
    fun x ↦ add_one_mul_le_one_of_eta_le (hc_eta x) (hη x)

/-- Canonical path-space version of `supermartingale_inv_of_eta_le` under
`markovChainLaw ν (migrantKernel c)` relative to `Filtration.piLE`. -/
theorem supermartingale_inv_markovChainLaw_of_eta_le
    {c : ℕ+ → unitInterval} {η : ℕ+ → ℝ} (ν : Measure ℕ+) [IsFiniteMeasure ν]
    (hc_eta : ∀ k : ℕ+, (c k : ℝ) = (1 + η k) / (k : ℝ))
    (hη : ∀ x : ℕ+, η x ≤ -(1 / (1 + (x : ℝ)))) :
    Supermartingale (fun t (ω : ℕ → ℕ+) ↦ 1 / (ω t : ℝ)) Filtration.piLE
      (markovChainLaw ν (migrantKernel c)) :=
  supermartingale_inv_of_eta_le (isMarkovChain_markovChainLaw ν (migrantKernel c)) hc_eta hη

/-! ### 6. Critical-regime recurrence and transience (`\label{thm:recurr_crit}`) -/

/-- If `0 < c k < 1` for every `k : ℕ+` and `1 ≤ (k : ℝ) * (c k : ℝ)` holds eventually, then every
state of `migrantKernel c` is recurrent. -/
theorem isRecurrent_migrantKernel_of_eventually_one_le_mul
    {c : ℕ+ → unitInterval}
    (hc : ∀ k : ℕ+, 0 < (c k : ℝ) ∧ (c k : ℝ) < 1)
    (hev : ∀ᶠ k : ℕ+ in atTop, 1 ≤ (k : ℝ) * (c k : ℝ)) (x : ℕ+) :
    (migrantKernel c).IsRecurrent x := by
  have hirr : (migrantKernel c).IsIrreducible Measure.count := isIrreducible_migrantKernel hc
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev
  refine (migrantKernel c).isRecurrent_of_lyapunov_real (Set.Iio K₀) (Set.finite_Iio K₀)
    (fun k : ℕ+ ↦ (k : ℝ)) (fun k ↦ Nat.cast_nonneg (k : ℕ)) (fun k hk ↦ ?_) (fun M ↦ ?_) x
  · have hge : K₀ ≤ k := not_lt.mp hk
    have h1 : 1 ≤ (k : ℝ) * (c k : ℝ) := hK₀ k hge
    obtain ⟨hsumm, htsum⟩ := summable_and_tsum_real_mul_coe_migrantKernel c k
    refine ⟨hsumm, ?_⟩
    rw [htsum]
    linarith
  · let K : ℕ+ := ⟨⌈max M 1⌉₊ + 1, Nat.succ_pos _⟩
    refine (Set.finite_Iio K).subset fun k hk ↦ ?_
    change (k : ℕ) < ⌈max M 1⌉₊ + 1
    have hle_ceil : (k : ℝ) ≤ (⌈max M 1⌉₊ : ℝ) :=
      ((show (k : ℝ) ≤ M from hk).trans (le_max_left M 1)).trans (Nat.le_ceil _)
    exact Nat.lt_succ_of_le (Nat.cast_le.mp hle_ceil)

/-- **Critical recurrence criterion.** If `0 < c k < 1` and `c(k) = (1 + η(k)) / k` for all
`k : ℕ+` with `η` eventually nonnegative, then every state of `migrantKernel c` is recurrent. -/
theorem isRecurrent_migrantKernel_of_eta_eventually_nonneg
    {c : ℕ+ → unitInterval} {η : ℕ+ → ℝ}
    (hc : ∀ k : ℕ+, 0 < (c k : ℝ) ∧ (c k : ℝ) < 1)
    (hc_eta : ∀ k : ℕ+, (c k : ℝ) = (1 + η k) / (k : ℝ))
    (hη : ∀ᶠ k : ℕ+ in atTop, 0 ≤ η k) (x : ℕ+) :
    (migrantKernel c).IsRecurrent x := by
  refine isRecurrent_migrantKernel_of_eventually_one_le_mul hc ?_ x
  filter_upwards [hη] with k hk
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.ne_zero
  rw [hc_eta k, mul_div_cancel₀ _ hk_ne]
  linarith

/-- **Critical transience criterion.** If `0 < c k < 1` and `c(k) = (1 + η(k)) / k` for all
`k : ℕ+` with `η(x) ≤ -(1 / (1 + x))` eventually, then every state of `migrantKernel c` is
transient. -/
theorem isTransient_migrantKernel_of_eta_eventually_le
    {c : ℕ+ → unitInterval} {η : ℕ+ → ℝ}
    (hc : ∀ k : ℕ+, 0 < (c k : ℝ) ∧ (c k : ℝ) < 1)
    (hc_eta : ∀ k : ℕ+, (c k : ℝ) = (1 + η k) / (k : ℝ))
    (hη : ∀ᶠ x : ℕ+ in atTop, η x ≤ -(1 / (1 + (x : ℝ)))) (x : ℕ+) :
    (migrantKernel c).IsTransient x := by
  refine isTransient_migrantKernel_of_eventually_add_one_mul_le_one hc ?_ x
  filter_upwards [hη] with k hk
  exact add_one_mul_le_one_of_eta_le (hc_eta k) hk

end Papers.arxiv_2304_06478
