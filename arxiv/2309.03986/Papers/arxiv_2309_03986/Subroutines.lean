module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Banghua Zhu, Ziao Wang, Nadim Ghaddar,
   Jiantao Jiao, Lele Wang, "Noisy Computing of the $\mathsf{OR}$ and $\mathsf{MAX}$ Functions",
   arXiv:2309.03986 (v1), https://arxiv.org/abs/2309.03986. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2309_03986.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Single-Item and Knockout Tournament Subroutines for Noisy OR and MAX

This module formalizes the single-item sequential posterior-thresholding subroutines
(`\textsc{CheckBit}`, Algorithm 1, and `\textsc{NoisyCompare}`, Algorithm 4) and the multi-round
knockout tournament subroutines (`\textsc{Tournament\_OR}`, Algorithm 2, and
`\textsc{Tournament\_Max}`, Algorithm 5) from Banghua Zhu, Ziao Wang, Nadim Ghaddar, Jiantao Jiao,
and Lele Wang, *"Noisy Computing of the $\mathsf{OR}$ and $\mathsf{MAX}$ Functions"*
(`arXiv:2309.03986v1`), in Lean with standard axioms.

## Main declarations

- **Sections 3.2 & 4.2 Single-Item Subroutines (`CheckBit`, `NoisyCompare`)**:
  - `bayesUpdate`, `checkBitPosterior`, `checkBitThreshold`, `gamblerRuinErrorFrom`,
    `gamblerRuinStepsFrom`, `checkBitErrorProb`, `checkBitExpectedQueries`,
    `checkBit_error_and_queries_bounds` (Algorithms 1 & 4, Lemmas 3.1 & 4.1).
- **Sections 3.2 & 4.2 Knockout Tournament Subroutines (`Tournament_OR`, `Tournament_Max`)**:
  - `tournamentActive`, `tournamentPairs`, `tournamentRoundTol`, `tournamentConst`,
    `tournamentMaxErrorBound`, `tournamentMaxExpectedQueries`, `tournamentOrErrorBound`,
    `tournamentOrExpectedQueries`, `tournamentMax_error_and_queries_bounds`,
    `tournamentOr_error_and_queries_bounds` (Algorithms 2 & 5, Lemmas 3.2 & 4.2).

## Source correspondence

- `journal_paper.tex`:
  - Section 3.2 (`\label{alg:checkbit}`, `\label{lemma:check-bit}`, `\label{alg:tournament_or}`,
    `\label{lemma:tournament-or}`): `bayesUpdate`, `checkBitPosterior`, `checkBitThreshold`,
    `checkBitErrorProb`, `checkBitExpectedQueries`, `tournamentOrErrorBound`,
    `tournamentOrExpectedQueries`, `checkBit_error_and_queries_bounds`,
    `tournamentOr_error_and_queries_bounds`.
  - Section 4.2 (`\label{alg:noisycompare}`, `\label{lemma:noisy-compare}`,
    `\label{alg:tournament_max}`, `\label{lemma:tournament}`): `tournamentMaxErrorBound`,
    `tournamentMaxExpectedQueries`, `tournamentMax_error_and_queries_bounds`.

## Formalization Notes

None.
-/

public section

open Real Set

namespace Papers.arxiv_2309_03986

/-! ### Sections 3.2 & 4.2: Subroutines `CheckBit` (Algorithm 1) and `NoisyCompare`
(Algorithm 4) -/

/-- One-step Bayesian posterior update in Line 5 and Line 7 of Algorithm 1 (`\textsc{CheckBit}`,
`\label{alg:checkbit}`) and Algorithm 4 (`\textsc{NoisyCompare}`, `\label{alg:noisycompare}`):
$$\alpha \mapsto \begin{cases}
  \dfrac{(1-p)\alpha}{(1-p)\alpha + p(1-\alpha)}, & \text{if } \mathrm{obs} = \mathrm{true},\\[1ex]
  \dfrac{p\alpha}{p\alpha + (1-p)(1-\alpha)}, & \text{if } \mathrm{obs} = \mathrm{false}.
\end{cases}$$ -/
noncomputable def bayesUpdate (p : ℝ) (obs : Bool) (α : ℝ) : ℝ :=
  if obs then (1 - p) * α / ((1 - p) * α + p * (1 - α))
  else p * α / (p * α + (1 - p) * (1 - α))

/-- Closed-form posterior probability $\alpha_d = \frac{1}{1 + (p / (1-p))^d}$ after a net
observation difference $d = (\#\text{ones}) - (\#\text{zeros}) \in \mathbb{Z}$ starting from prior
$\alpha_0 = 1/2$. -/
noncomputable def checkBitPosterior (p : ℝ) (d : ℤ) : ℝ := 1 / (1 + (p / (1 - p)) ^ d)

/-- At $d = 0$, the posterior equals the initial prior $\alpha_0 = 1/2$ (Line 1 of Algorithm 1 and
Algorithm 4). -/
@[simp, grind =]
theorem checkBitPosterior_zero (p : ℝ) : checkBitPosterior p 0 = 1 / 2 := by
  unfold checkBitPosterior; norm_num

/-- Complement symmetry $\alpha_{-d} = 1 - \alpha_d$ for $p \in (0, 1)$. -/
theorem checkBitPosterior_neg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (d : ℤ) :
    checkBitPosterior p (-d) = 1 - checkBitPosterior p d := by
  unfold checkBitPosterior
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hd_pos : 0 < (p / (1 - p)) ^ d := zpow_pos (div_pos hp0 h1p) d
  have h1d_pos : 0 < 1 + (p / (1 - p)) ^ d := by linarith
  rw [zpow_neg]; field_simp [hd_pos.ne', h1d_pos.ne']; ring

/-- Observing `true` ($1$) advances the posterior state from $d$ to $d + 1$ (Line 5 of Algorithm 1
and Algorithm 4). -/
theorem bayesUpdate_true_checkBitPosterior {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (d : ℤ) :
    bayesUpdate p true (checkBitPosterior p d) = checkBitPosterior p (d + 1) := by
  unfold bayesUpdate checkBitPosterior; simp only [↓reduceIte]
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hrat : 0 < p / (1 - p) := div_pos hp0 h1p
  rw [zpow_add₀ hrat.ne', zpow_one]
  set u : ℝ := (p / (1 - p)) ^ d
  have hu : 0 < u := zpow_pos hrat d
  have h1u : 0 < 1 + u := by linarith
  have hnum : (1 - p) * (1 / (1 + u)) = (1 - p) / (1 + u) := by ring
  have hden : (1 - p) * (1 / (1 + u)) + p * (1 - 1 / (1 + u)) = (1 - p + p * u) / (1 + u) := by
    field_simp [h1u.ne']; ring
  have hrhs : 1 / (1 + u * (p / (1 - p))) = (1 - p) / (1 - p + p * u) := by
    have hpu : 0 < 1 - p + p * u := by positivity
    have h2 : 0 < 1 + u * (p / (1 - p)) := by positivity
    rw [div_eq_div_iff h2.ne' hpu.ne']
    field_simp [h1p.ne']
  rw [hden, hnum, hrhs, div_div_div_cancel_right₀ h1u.ne']

/-- Observing `false` ($0$) moves the posterior state from $d$ to $d - 1$ (Line 7 of Algorithm 1
and Algorithm 4). -/
theorem bayesUpdate_false_checkBitPosterior {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (d : ℤ) :
    bayesUpdate p false (checkBitPosterior p d) = checkBitPosterior p (d - 1) := by
  unfold bayesUpdate checkBitPosterior; simp only [Bool.false_eq_true, ↓reduceIte]
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hrat : 0 < p / (1 - p) := div_pos hp0 h1p
  rw [zpow_sub₀ hrat.ne', zpow_one]
  set u : ℝ := (p / (1 - p)) ^ d
  have hu : 0 < u := zpow_pos hrat d
  have h1u : 0 < 1 + u := by linarith
  have hnum : p * (1 / (1 + u)) = p / (1 + u) := by ring
  have hden : p * (1 / (1 + u)) + (1 - p) * (1 - 1 / (1 + u)) = (p + (1 - p) * u) / (1 + u) := by
    field_simp [h1u.ne']; ring
  have hrhs : 1 / (1 + u / (p / (1 - p))) = p / (p + (1 - p) * u) := by
    have hpu : 0 < p + (1 - p) * u := by positivity
    have h2 : 0 < 1 + u / (p / (1 - p)) := by positivity
    rw [div_eq_div_iff h2.ne' hpu.ne']
    field_simp [hp0.ne', h1p.ne']
  rw [hden, hnum, hrhs, div_div_div_cancel_right₀ h1u.ne']

/-- Integer log-odds stopping threshold
$K(\delta, p) = \left\lceil \dfrac{\log((1-\delta)/\delta)}{\log((1-p)/p)} \right\rceil_+$
for `\textsc{CheckBit}` (Algorithm 1) and `\textsc{NoisyCompare}` (Algorithm 4). -/
noncomputable def checkBitThreshold (δ p : ℝ) : ℕ :=
  ⌈Real.log ((1 - δ) / δ) / Real.log ((1 - p) / p)⌉₊

/-- Definitional unfolding of `checkBitThreshold`. -/
theorem checkBitThreshold_def (δ p : ℝ) :
    checkBitThreshold δ p = ⌈Real.log ((1 - δ) / δ) / Real.log ((1 - p) / p)⌉₊ := by
  unfold checkBitThreshold; rfl

/-- For $\delta \in (0, 1/2)$ and $p \in (0, 1/2)$, the stopping threshold `checkBitThreshold δ p`
is strictly positive ($K \ge 1$). -/
theorem checkBitThreshold_pos {δ p : ℝ} (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2)
    (hp0 : 0 < p) (hp12 : p < 1 / 2) : 0 < checkBitThreshold δ p := by
  unfold checkBitThreshold; rw [Nat.ceil_pos]
  exact div_pos (Real.log_pos ((one_lt_div hδ0).mpr (by linarith)))
    (Real.log_pos ((one_lt_div hp0).mpr (by linarith)))

/-- Upper absorption characterization: for $\delta \in (0, 1/2)$ and $p \in (0, 1/2)$,
$\alpha_d \ge 1 - \delta$ if and only if $d \ge K(\delta, p)$. -/
theorem one_sub_le_checkBitPosterior_iff {δ p : ℝ} (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2)
    (hp0 : 0 < p) (hp12 : p < 1 / 2) (d : ℤ) :
    1 - δ ≤ checkBitPosterior p d ↔ (checkBitThreshold δ p : ℤ) ≤ d := by
  unfold checkBitPosterior checkBitThreshold
  have h1δ : 0 < 1 - δ := by linarith
  have h1p : 0 < 1 - p := by linarith
  have hrat_p : 1 < (1 - p) / p := (one_lt_div hp0).mpr (by linarith)
  have hrat_δ : 1 < (1 - δ) / δ := (one_lt_div hδ0).mpr (by linarith)
  have hlog_p : 0 < Real.log ((1 - p) / p) := Real.log_pos hrat_p
  have hlog_δ : 0 < Real.log ((1 - δ) / δ) := Real.log_pos hrat_δ
  have hpow_pos : 0 < (p / (1 - p)) ^ d := zpow_pos (div_pos hp0 h1p) d
  have hinv_zpow : (p / (1 - p)) ^ d = (((1 - p) / p) ^ d)⁻¹ := by rw [← inv_zpow, inv_div]
  have hr_zpow_pos : 0 < ((1 - p) / p) ^ d := zpow_pos (zero_lt_one.trans hrat_p) d
  have hstep1 : 1 - δ ≤ 1 / (1 + (p / (1 - p)) ^ d) ↔ (1 - δ) / δ ≤ ((1 - p) / p) ^ d := by
    rw [le_div_iff₀ (by linarith : 0 < 1 + (p / (1 - p)) ^ d)]
    have hmul : (1 - δ) * (1 + (p / (1 - p)) ^ d) ≤ 1 ↔ (p / (1 - p)) ^ d ≤ δ / (1 - δ) := by
      rw [le_div_iff₀ h1δ]; constructor <;> intro h <;> linarith
    rw [hmul, hinv_zpow, inv_le_iff_one_le_mul₀ hr_zpow_pos, div_mul_eq_mul_div,
      le_div_iff₀ h1δ, ← div_le_iff₀' hδ0, one_mul]
  have hstep2 : (1 - δ) / δ ≤ ((1 - p) / p) ^ d ↔
      Real.log ((1 - δ) / δ) / Real.log ((1 - p) / p) ≤ (d : ℝ) := by
    rw [← Real.log_le_log_iff (zero_lt_one.trans hrat_δ) hr_zpow_pos, Real.log_zpow,
      div_le_iff₀ hlog_p]
  rw [hstep1, hstep2]
  set q : ℝ := Real.log ((1 - δ) / δ) / Real.log ((1 - p) / p)
  have hq_pos : 0 < q := div_pos hlog_δ hlog_p
  constructor
  · intro hqd
    have hd_nonneg : 0 ≤ d := by
      have : (0 : ℝ) < (d : ℝ) := hq_pos.trans_le hqd
      exact_mod_cast this.le
    lift d to ℕ using hd_nonneg
    exact_mod_cast Nat.ceil_le.mpr (by exact_mod_cast hqd)
  · intro hceil
    have hle : (⌈q⌉₊ : ℝ) ≤ (d : ℝ) := by exact_mod_cast hceil
    exact (Nat.le_ceil q).trans hle

/-- Continuation region characterization: for $\delta \in (0, 1/2)$ and $p \in (0, 1/2)$,
$\alpha_d \in (\delta, 1 - \delta)$ if and only if $|d| < K(\delta, p)$. -/
theorem checkBitPosterior_mem_Ioo_iff {δ p : ℝ} (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2)
    (hp0 : 0 < p) (hp12 : p < 1 / 2) (d : ℤ) :
    checkBitPosterior p d ∈ Set.Ioo δ (1 - δ) ↔ |d| < (checkBitThreshold δ p : ℤ) := by
  have hp1 : p < 1 := by linarith
  have hupper : checkBitPosterior p d < 1 - δ ↔ d < (checkBitThreshold δ p : ℤ) := by
    rw [← not_le, one_sub_le_checkBitPosterior_iff hδ0 hδ12 hp0 hp12 d, not_le]
  have hlower : δ < checkBitPosterior p d ↔ -(checkBitThreshold δ p : ℤ) < d := by
    have hneg := one_sub_le_checkBitPosterior_iff hδ0 hδ12 hp0 hp12 (-d)
    rw [checkBitPosterior_neg hp0 hp1 d] at hneg
    have hle : checkBitPosterior p d ≤ δ ↔ (checkBitThreshold δ p : ℤ) ≤ -d :=
      ⟨fun h ↦ hneg.mp (by linarith), fun h ↦ by linarith [hneg.mpr h]⟩
    rw [← not_le, hle, not_le, neg_lt]
  rw [Set.mem_Ioo, hlower, hupper, abs_lt]

/-- Exact gambler's ruin absorption error probability (hitting $-K$ before $+K$ from state $d$) for
a biased random walk with step $+1$ probability $1 - p$ and step $-1$ probability $p$:
$$e_K(d) = \frac{((1-p)/p)^{-d} - ((1-p)/p)^{-K}}{((1-p)/p)^K - ((1-p)/p)^{-K}}.$$ -/
noncomputable def gamblerRuinErrorFrom (p : ℝ) (K : ℕ) (d : ℤ) : ℝ :=
  (((1 - p) / p) ^ (-d) - ((1 - p) / p) ^ (-(K : ℤ))) /
    (((1 - p) / p) ^ (K : ℤ) - ((1 - p) / p) ^ (-(K : ℤ)))

/-- Definitional unfolding of `gamblerRuinErrorFrom`. -/
theorem gamblerRuinErrorFrom_def (p : ℝ) (K : ℕ) (d : ℤ) :
    gamblerRuinErrorFrom p K d =
      (((1 - p) / p) ^ (-d) - ((1 - p) / p) ^ (-(K : ℤ))) /
        (((1 - p) / p) ^ (K : ℤ) - ((1 - p) / p) ^ (-(K : ℤ))) := by
  unfold gamblerRuinErrorFrom; rfl

/-- Exact gambler's ruin expected number of steps to absorption at $\{-K, +K\}$ from state $d$:
$$s_K(d) = \frac{1}{1 - 2p} \left(
  K \frac{((1-p)/p)^K + ((1-p)/p)^{-K} - 2 ((1-p)/p)^{-d}}{((1-p)/p)^K - ((1-p)/p)^{-K}} - d
\right).$$ -/
noncomputable def gamblerRuinStepsFrom (p : ℝ) (K : ℕ) (d : ℤ) : ℝ :=
  (1 / (1 - 2 * p)) *
    ((K : ℝ) *
      ((((1 - p) / p) ^ (K : ℤ) + ((1 - p) / p) ^ (-(K : ℤ)) - 2 * ((1 - p) / p) ^ (-d)) /
        (((1 - p) / p) ^ (K : ℤ) - ((1 - p) / p) ^ (-(K : ℤ)))) - (d : ℝ))

/-- Definitional unfolding of `gamblerRuinStepsFrom`. -/
theorem gamblerRuinStepsFrom_def (p : ℝ) (K : ℕ) (d : ℤ) :
    gamblerRuinStepsFrom p K d =
      (1 / (1 - 2 * p)) *
        ((K : ℝ) *
          ((((1 - p) / p) ^ (K : ℤ) + ((1 - p) / p) ^ (-(K : ℤ)) -
              2 * ((1 - p) / p) ^ (-d)) /
            (((1 - p) / p) ^ (K : ℤ) - ((1 - p) / p) ^ (-(K : ℤ)))) - (d : ℝ)) := by
  unfold gamblerRuinStepsFrom; rfl

private lemma zpow_sub_zpow_neg_ne_zero {p : ℝ} {K : ℕ} (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (hK : 0 < K) : ((1 - p) / p) ^ (K : ℤ) - ((1 - p) / p) ^ (-(K : ℤ)) ≠ 0 := by
  have hr : 1 < (1 - p) / p := (one_lt_div hp0).mpr (by linarith)
  have h1 : (1 : ℝ) < ((1 - p) / p) ^ (K : ℤ) := one_lt_zpow₀ hr (Nat.cast_pos.mpr hK)
  have h2 : ((1 - p) / p) ^ (-(K : ℤ)) < 1 := by rw [zpow_neg]; exact inv_lt_one_of_one_lt₀ h1
  linarith

/-- Boundary value of `gamblerRuinErrorFrom` at the upper absorbing barrier $d = +K$:
$e_K(K) = 0$. -/
@[simp, grind =]
theorem gamblerRuinErrorFrom_upper (p : ℝ) (K : ℕ) :
    gamblerRuinErrorFrom p K (K : ℤ) = 0 := by simp [gamblerRuinErrorFrom]

/-- Boundary value of `gamblerRuinErrorFrom` at the lower absorbing barrier $d = -K$: $e_K(-K) = 1$
whenever $p \in (0, 1/2)$ and $K > 0$. -/
theorem gamblerRuinErrorFrom_lower {p : ℝ} {K : ℕ} (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (hK : 0 < K) : gamblerRuinErrorFrom p K (-(K : ℤ)) = 1 := by
  unfold gamblerRuinErrorFrom
  rw [neg_neg, div_self (zpow_sub_zpow_neg_ne_zero hp0 hp12 hK)]

/-- Boundary value of `gamblerRuinStepsFrom` at the upper absorbing barrier $d = +K$: $s_K(K) = 0$
whenever $p \in (0, 1/2)$ and $K > 0$. -/
theorem gamblerRuinStepsFrom_upper {p : ℝ} {K : ℕ} (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (hK : 0 < K) : gamblerRuinStepsFrom p K (K : ℤ) = 0 := by
  unfold gamblerRuinStepsFrom
  have hne := zpow_sub_zpow_neg_ne_zero hp0 hp12 hK
  have hnum :
      ((1 - p) / p) ^ (K : ℤ) + ((1 - p) / p) ^ (-(K : ℤ)) - 2 * ((1 - p) / p) ^ (-(K : ℤ)) =
        ((1 - p) / p) ^ (K : ℤ) - ((1 - p) / p) ^ (-(K : ℤ)) := by ring
  rw [hnum, div_self hne, mul_one, Int.cast_natCast, sub_self, mul_zero]

/-- Boundary value of `gamblerRuinStepsFrom` at the lower absorbing barrier $d = -K$: $s_K(-K) = 0$
whenever $p \in (0, 1/2)$ and $K > 0$. -/
theorem gamblerRuinStepsFrom_lower {p : ℝ} {K : ℕ} (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (hK : 0 < K) : gamblerRuinStepsFrom p K (-(K : ℤ)) = 0 := by
  unfold gamblerRuinStepsFrom
  have hne := zpow_sub_zpow_neg_ne_zero hp0 hp12 hK
  rw [neg_neg]
  have hnum :
      ((1 - p) / p) ^ (K : ℤ) + ((1 - p) / p) ^ (-(K : ℤ)) - 2 * ((1 - p) / p) ^ (K : ℤ) =
        -(((1 - p) / p) ^ (K : ℤ) - ((1 - p) / p) ^ (-(K : ℤ))) := by ring
  rw [hnum, neg_div, div_self hne, Int.cast_neg, Int.cast_natCast]; ring

private lemma one_step_harmonic_zpow {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (d : ℤ) :
    (1 - p) * ((1 - p) / p) ^ (-(d + 1)) + p * ((1 - p) / p) ^ (-(d - 1)) =
      ((1 - p) / p) ^ (-d) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hr : ((1 - p) / p) ≠ 0 := (div_pos h1p hp0).ne'
  rw [show -(d + 1) = -d - 1 by omega, show -(d - 1) = -d + 1 by omega,
    zpow_sub₀ hr, zpow_add₀ hr, zpow_one]
  field_simp [hp0.ne', h1p.ne']; ring

/-- Exact one-step Markov harmonic identity for `gamblerRuinErrorFrom`:
$(1 - p) e_K(d + 1) + p e_K(d - 1) = e_K(d)$ for all $d \in \mathbb{Z}$. -/
theorem gamblerRuinErrorFrom_harmonic {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (K : ℕ) (d : ℤ) :
    (1 - p) * gamblerRuinErrorFrom p K (d + 1) + p * gamblerRuinErrorFrom p K (d - 1) =
      gamblerRuinErrorFrom p K d := by
  unfold gamblerRuinErrorFrom
  have h := one_step_harmonic_zpow hp0 hp1 d
  calc
    (1 - p) * ((((1 - p) / p) ^ (-(d + 1)) - ((1 - p) / p) ^ (-(K : ℤ))) /
        (((1 - p) / p) ^ (K : ℤ) - ((1 - p) / p) ^ (-(K : ℤ)))) +
      p * ((((1 - p) / p) ^ (-(d - 1)) - ((1 - p) / p) ^ (-(K : ℤ))) /
        (((1 - p) / p) ^ (K : ℤ) - ((1 - p) / p) ^ (-(K : ℤ))))
      = (((1 - p) * ((1 - p) / p) ^ (-(d + 1)) + p * ((1 - p) / p) ^ (-(d - 1))) -
          ((1 - p) + p) * ((1 - p) / p) ^ (-(K : ℤ))) /
          (((1 - p) / p) ^ (K : ℤ) - ((1 - p) / p) ^ (-(K : ℤ))) := by ring
    _ = (((1 - p) / p) ^ (-d) - ((1 - p) / p) ^ (-(K : ℤ))) /
          (((1 - p) / p) ^ (K : ℤ) - ((1 - p) / p) ^ (-(K : ℤ))) := by rw [h]; ring

/-- Exact one-step Poisson drift identity for `gamblerRuinStepsFrom`:
$1 + (1 - p) s_K(d + 1) + p s_K(d - 1) = s_K(d)$ for all $d \in \mathbb{Z}$ and
$p \in (0, 1/2)$. -/
theorem gamblerRuinStepsFrom_poisson {p : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2) (K : ℕ) (d : ℤ) :
    1 + (1 - p) * gamblerRuinStepsFrom p K (d + 1) + p * gamblerRuinStepsFrom p K (d - 1) =
      gamblerRuinStepsFrom p K d := by
  unfold gamblerRuinStepsFrom
  have hp1 : p < 1 := by linarith
  have h12 : 1 - 2 * p ≠ 0 := by linarith
  have h := one_step_harmonic_zpow hp0 hp1 d
  push_cast
  set D : ℝ := ((1 - p) / p) ^ (K : ℤ) - ((1 - p) / p) ^ (-(K : ℤ))
  set S : ℝ := ((1 - p) / p) ^ (K : ℤ) + ((1 - p) / p) ^ (-(K : ℤ))
  have halg :
      (1 - p) * ((K : ℝ) * ((S - 2 * ((1 - p) / p) ^ (-(d + 1))) / D) - ((d : ℝ) + 1)) +
        p * ((K : ℝ) * ((S - 2 * ((1 - p) / p) ^ (-(d - 1))) / D) - ((d : ℝ) - 1)) =
      (K : ℝ) *
        ((S - 2 * ((1 - p) * ((1 - p) / p) ^ (-(d + 1)) + p * ((1 - p) / p) ^ (-(d - 1)))) / D) -
        (d : ℝ) - (1 - 2 * p) := by ring
  rw [h] at halg
  calc
    1 + (1 - p) * ((1 / (1 - 2 * p)) *
        ((K : ℝ) * ((S - 2 * ((1 - p) / p) ^ (-(d + 1))) / D) - ((d : ℝ) + 1))) +
      p * ((1 / (1 - 2 * p)) *
        ((K : ℝ) * ((S - 2 * ((1 - p) / p) ^ (-(d - 1))) / D) - ((d : ℝ) - 1)))
      = 1 + (1 / (1 - 2 * p)) *
          ((1 - p) * ((K : ℝ) * ((S - 2 * ((1 - p) / p) ^ (-(d + 1))) / D) - ((d : ℝ) + 1)) +
            p * ((K : ℝ) * ((S - 2 * ((1 - p) / p) ^ (-(d - 1))) / D) - ((d : ℝ) - 1))) := by
        ring
    _ = 1 + (1 / (1 - 2 * p)) *
          ((K : ℝ) * ((S - 2 * ((1 - p) / p) ^ (-d)) / D) - (d : ℝ) - (1 - 2 * p)) := by rw [halg]
    _ = (1 / (1 - 2 * p)) * ((K : ℝ) * ((S - 2 * ((1 - p) / p) ^ (-d)) / D) - (d : ℝ)) := by
        field_simp [h12]; ring

/-- Exact error probability of `\textsc{CheckBit}` (Algorithm 1) and `\textsc{NoisyCompare}`
(Algorithm 4) starting from prior $\alpha_0 = 1/2$ ($d = 0$):
$$P_{\mathrm{err}}(\delta, p) = \frac{1}{((1-p)/p)^{K(\delta, p)} + 1}.$$ -/
noncomputable def checkBitErrorProb (δ p : ℝ) : ℝ :=
  1 / (((1 - p) / p) ^ checkBitThreshold δ p + 1)

/-- Definitional unfolding of `checkBitErrorProb`. -/
theorem checkBitErrorProb_def (δ p : ℝ) :
    checkBitErrorProb δ p = 1 / (((1 - p) / p) ^ checkBitThreshold δ p + 1) := by
  unfold checkBitErrorProb; rfl

/-- Exact expected number of queries made by `\textsc{CheckBit}` (Algorithm 1) and
`\textsc{NoisyCompare}` (Algorithm 4) starting from prior $\alpha_0 = 1/2$ ($d = 0$):
$$\mathbb{E}[M](\delta, p) = \frac{K(\delta, p)}{1 - 2p}
  \cdot \frac{((1-p)/p)^{K(\delta, p)} - 1}{((1-p)/p)^{K(\delta, p)} + 1}.$$ -/
noncomputable def checkBitExpectedQueries (δ p : ℝ) : ℝ :=
  (checkBitThreshold δ p : ℝ) / (1 - 2 * p) *
    ((((1 - p) / p) ^ checkBitThreshold δ p - 1) /
      (((1 - p) / p) ^ checkBitThreshold δ p + 1))

/-- Definitional unfolding of `checkBitExpectedQueries`. -/
theorem checkBitExpectedQueries_def (δ p : ℝ) :
    checkBitExpectedQueries δ p =
      (checkBitThreshold δ p : ℝ) / (1 - 2 * p) *
        ((((1 - p) / p) ^ checkBitThreshold δ p - 1) /
          (((1 - p) / p) ^ checkBitThreshold δ p + 1)) := by
  unfold checkBitExpectedQueries; rfl

/-- At $d = 0$, `gamblerRuinErrorFrom p (checkBitThreshold δ p) 0` simplifies to
`checkBitErrorProb δ p`. -/
theorem gamblerRuinErrorFrom_zero_eq_checkBitErrorProb {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2) :
    gamblerRuinErrorFrom p (checkBitThreshold δ p) 0 = checkBitErrorProb δ p := by
  unfold gamblerRuinErrorFrom checkBitErrorProb
  set K : ℕ := checkBitThreshold δ p
  have hK : 0 < K := checkBitThreshold_pos hδ0 hδ12 hp0 hp12
  have hr : 1 < (1 - p) / p := (one_lt_div hp0).mpr (by linarith)
  have hrK_gt1 : 1 < ((1 - p) / p) ^ K := one_lt_pow₀ hr hK.ne'
  have hrK_pos : 0 < ((1 - p) / p) ^ K := zero_lt_one.trans hrK_gt1
  simp only [neg_zero, zpow_zero, zpow_neg, zpow_natCast]
  have hadd_ne : ((1 - p) / p) ^ K + 1 ≠ 0 := by linarith
  have hden_ne : ((1 - p) / p) ^ K - (((1 - p) / p) ^ K)⁻¹ ≠ 0 := by
    simpa [K] using zpow_sub_zpow_neg_ne_zero hp0 hp12 hK
  rw [div_eq_div_iff hden_ne hadd_ne]; field_simp [hrK_pos.ne']; ring

/-- At $d = 0$, `gamblerRuinStepsFrom p (checkBitThreshold δ p) 0` simplifies to
`checkBitExpectedQueries δ p`. -/
theorem gamblerRuinStepsFrom_zero_eq_checkBitExpectedQueries {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2) :
    gamblerRuinStepsFrom p (checkBitThreshold δ p) 0 = checkBitExpectedQueries δ p := by
  unfold gamblerRuinStepsFrom checkBitExpectedQueries
  set K : ℕ := checkBitThreshold δ p
  have hK : 0 < K := checkBitThreshold_pos hδ0 hδ12 hp0 hp12
  have hr : 1 < (1 - p) / p := (one_lt_div hp0).mpr (by linarith)
  have hrK_gt1 : 1 < ((1 - p) / p) ^ K := one_lt_pow₀ hr hK.ne'
  have hrK_pos : 0 < ((1 - p) / p) ^ K := zero_lt_one.trans hrK_gt1
  simp only [neg_zero, zpow_zero, zpow_neg, zpow_natCast, Int.cast_zero, sub_zero]
  have hadd_ne : ((1 - p) / p) ^ K + 1 ≠ 0 := by linarith
  have hden_ne : ((1 - p) / p) ^ K - (((1 - p) / p) ^ K)⁻¹ ≠ 0 := by
    simpa [K] using zpow_sub_zpow_neg_ne_zero hp0 hp12 hK
  have hfrac :
      (((1 - p) / p) ^ K + (((1 - p) / p) ^ K)⁻¹ - 2 * 1) /
        (((1 - p) / p) ^ K - (((1 - p) / p) ^ K)⁻¹) =
      (((1 - p) / p) ^ K - 1) / (((1 - p) / p) ^ K + 1) := by
    rw [div_eq_div_iff hden_ne hadd_ne]; field_simp [hrK_pos.ne']; ring
  rw [hfrac]; ring

/-- **Lemma 3.1 (`\label{lemma:check-bit}`) and Lemma 4.1 (`\label{lemma:noisy-compare}`)**:
for every $\delta \in (0, 1/2)$ and $p \in (0, 1/2)$, the `\textsc{CheckBit}` and
`\textsc{NoisyCompare}` algorithms have error probability at most $\delta$ and expected query
count at most
$$\frac{1}{1 - 2p}\left\lceil \frac{\log\frac{1-\delta}{\delta}}{\log\frac{1-p}{p}} \right\rceil
  \le \frac{\log\frac{1}{\delta}}{D_{\mathsf{KL}}(p \| 1-p)} + \frac{1}{1 - 2p}
  \le \frac{2}{1 - H(p)} + \frac{3\log\frac{1}{\delta}}{D_{\mathsf{KL}}(p \| 1-p)}.$$ -/
theorem checkBit_error_and_queries_bounds {δ p : ℝ} (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2)
    (hp0 : 0 < p) (hp12 : p < 1 / 2) :
    0 ≤ checkBitErrorProb δ p ∧
    checkBitErrorProb δ p ≤ δ ∧
    0 ≤ checkBitExpectedQueries δ p ∧
    checkBitExpectedQueries δ p ≤ (checkBitThreshold δ p : ℝ) / (1 - 2 * p) ∧
    (checkBitThreshold δ p : ℝ) / (1 - 2 * p) ≤
      Real.log (1 / δ) / bscKL p + 1 / (1 - 2 * p) ∧
    checkBitExpectedQueries δ p ≤
      2 / (1 - Real.binEntropy p) + 3 * Real.log (1 / δ) / bscKL p := by
  set K : ℕ := checkBitThreshold δ p
  set r : ℝ := (1 - p) / p
  have h12 : 0 < 1 - 2 * p := by linarith
  have hr : 1 < r := (one_lt_div hp0).mpr (by linarith)
  have hlog_r : 0 < Real.log r := Real.log_pos hr
  have hrat_δ : 1 < (1 - δ) / δ := (one_lt_div hδ0).mpr (by linarith)
  have hlog_δ : 0 < Real.log ((1 - δ) / δ) := Real.log_pos hrat_δ
  have hrK_ge1 : 1 ≤ r ^ K := one_le_pow₀ hr.le
  have hrK_pos : 0 < r ^ K := zero_lt_one.trans_le hrK_ge1
  have herr_nn : 0 ≤ checkBitErrorProb δ p := by unfold checkBitErrorProb; positivity
  have herr_le : checkBitErrorProb δ p ≤ δ := by
    unfold checkBitErrorProb
    have hK_ge : Real.log ((1 - δ) / δ) / Real.log r ≤ (K : ℝ) := Nat.le_ceil _
    have hlog_le : Real.log ((1 - δ) / δ) ≤ Real.log (r ^ K) := by
      rw [Real.log_pow]; exact (div_le_iff₀ hlog_r).mp hK_ge
    have hpow_ge : (1 - δ) / δ ≤ r ^ K :=
      (Real.log_le_log_iff (zero_lt_one.trans hrat_δ) hrK_pos).mp hlog_le
    have hadd_ge : 1 / δ ≤ r ^ K + 1 := by
      have h1 : (1 - δ) / δ + 1 = 1 / δ := by field_simp [hδ0.ne']; ring
      linarith
    rw [div_le_iff₀ (by linarith : 0 < r ^ K + 1), ← div_le_iff₀' hδ0]
    exact hadd_ge
  have hq_nn : 0 ≤ checkBitExpectedQueries δ p := by
    unfold checkBitExpectedQueries
    have hnum_nn : 0 ≤ r ^ K - 1 := sub_nonneg.mpr hrK_ge1
    positivity
  have hq_le_ceil : checkBitExpectedQueries δ p ≤ (K : ℝ) / (1 - 2 * p) := by
    unfold checkBitExpectedQueries
    have hfrac_le1 : (r ^ K - 1) / (r ^ K + 1) ≤ 1 := by
      rw [div_le_one (by linarith : 0 < r ^ K + 1)]; linarith
    have hK_div_nn : 0 ≤ (K : ℝ) / (1 - 2 * p) := by positivity
    calc (K : ℝ) / (1 - 2 * p) * ((r ^ K - 1) / (r ^ K + 1))
      _ ≤ (K : ℝ) / (1 - 2 * p) * 1 := mul_le_mul_of_nonneg_left hfrac_le1 hK_div_nn
      _ = (K : ℝ) / (1 - 2 * p) := mul_one _
  have hceil_le_kl :
      (K : ℝ) / (1 - 2 * p) ≤ Real.log (1 / δ) / bscKL p + 1 / (1 - 2 * p) := by
    have hK_lt : (K : ℝ) < Real.log ((1 - δ) / δ) / Real.log r + 1 :=
      Nat.ceil_lt_add_one (div_pos hlog_δ hlog_r).le
    have hlog_mono : Real.log ((1 - δ) / δ) ≤ Real.log (1 / δ) :=
      Real.log_le_log (zero_lt_one.trans hrat_δ)
        (div_le_div_of_nonneg_right (by linarith) hδ0.le)
    have hkl_eq : (1 - 2 * p) * Real.log r = bscKL p := (bscKL_def p).symm
    calc (K : ℝ) / (1 - 2 * p)
      _ ≤ (Real.log ((1 - δ) / δ) / Real.log r + 1) / (1 - 2 * p) :=
          div_le_div_of_nonneg_right hK_lt.le h12.le
      _ = Real.log ((1 - δ) / δ) / bscKL p + 1 / (1 - 2 * p) := by
          rw [add_div, div_div, ← hkl_eq, mul_comm (1 - 2 * p)]
      _ ≤ Real.log (1 / δ) / bscKL p + 1 / (1 - 2 * p) := by
          gcongr; exact (bscKL_pos hp0 hp12).le
  have hbridge := one_div_one_sub_two_mul_le hp0 hp12 hδ0 hδ12
  have hadd_kl :
      Real.log (1 / δ) / bscKL p + 2 * Real.log (1 / δ) / bscKL p =
        3 * Real.log (1 / δ) / bscKL p := by ring
  refine ⟨herr_nn, herr_le, hq_nn, hq_le_ceil, hceil_le_kl, ?_⟩
  linarith

/-! ### Sections 3.2 & 4.2: Subroutines `Tournament_OR` (Algorithm 2) and `Tournament_Max`
(Algorithm 5) -/

/-- Number of active surviving elements at the start of 0-indexed tournament round $i$, obeying
$r_0 = n$ and $r_{i+1} = \lceil r_i / 2 \rceil = (r_i + 1) / 2$ (Line 17 of Algorithm 2 and
Line 16 of Algorithm 5). -/
def tournamentActive (n : ℕ) : ℕ → ℕ
  | 0 => n
  | i + 1 => (tournamentActive n i + 1) / 2

/-- Base value of `tournamentActive`. -/
@[simp, grind =]
theorem tournamentActive_zero (n : ℕ) : tournamentActive n 0 = n :=
  tournamentActive.eq_1 n

/-- Step recurrence of `tournamentActive`. -/
@[simp, grind =]
theorem tournamentActive_succ (n i : ℕ) :
    tournamentActive n (i + 1) = (tournamentActive n i + 1) / 2 :=
  tournamentActive.eq_2 n i

/-- Number of pairwise comparisons $\lfloor r_i / 2 \rfloor$ performed in 0-indexed tournament
round $i$ (Line 4 of Algorithm 2 and Line 4 of Algorithm 5). -/
def tournamentPairs (n i : ℕ) : ℕ := tournamentActive n i / 2

/-- Definitional unfolding of `tournamentPairs`. -/
theorem tournamentPairs_def (n i : ℕ) :
    tournamentPairs n i = tournamentActive n i / 2 := by
  unfold tournamentPairs; rfl

/-- Per-round error tolerance $\tilde{\delta}_i = \delta^{2(2i+1)}$ in 0-indexed tournament round
$i$ (corresponding to 1-indexed round $i' = i + 1 \in \{1, \ldots, \lceil \log_2 n \rceil\}$ with
$\delta^{2(2i'-1)}$ in Line 3 of Algorithm 2 and Line 3 of Algorithm 5). -/
def tournamentRoundTol (δ : ℝ) (i : ℕ) : ℝ := δ ^ (2 * (2 * i + 1))

/-- Definitional unfolding of `tournamentRoundTol`. -/
theorem tournamentRoundTol_def (δ : ℝ) (i : ℕ) :
    tournamentRoundTol δ i = δ ^ (2 * (2 * i + 1)) := by
  unfold tournamentRoundTol; rfl

/-- Exact binary division identity $\mathrm{tournamentActive}(n, i) - 1 = (n - 1) / 2^i$ for all
$n, i \in \mathbb{N}$. -/
theorem tournamentActive_sub_one (n i : ℕ) :
    tournamentActive n i - 1 = (n - 1) / 2 ^ i := by
  induction i with
  | zero => simp [tournamentActive]
  | succ i ih =>
    have hstep : (tournamentActive n i + 1) / 2 - 1 = (tournamentActive n i - 1) / 2 := by omega
    rw [tournamentActive_succ, hstep, ih, Nat.div_div_eq_div_mul, pow_succ]

/-- Whenever $n \ge 1$, at least one element remains active in every tournament round $i$. -/
theorem one_le_tournamentActive {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    1 ≤ tournamentActive n i := by
  induction i with
  | zero => exact hn
  | succ i ih => unfold tournamentActive; omega

/-- After $L$ tournament rounds with $1 \le n \le 2^L$, exactly $1$ element remains active. -/
theorem tournamentActive_eq_one_of_le_pow {n L : ℕ} (hn : 1 ≤ n) (hL : n ≤ 2 ^ L) :
    tournamentActive n L = 1 := by
  have h1 : 1 ≤ tournamentActive n L := one_le_tournamentActive hn L
  have hsub : tournamentActive n L - 1 = 0 := by
    rw [tournamentActive_sub_one]; exact Nat.div_eq_of_lt (by omega)
  omega

/-- After $\lceil \log_2 n \rceil = \mathrm{Nat.clog}\ 2\ n$ tournament rounds ($n \ge 1$),
exactly $1$ element remains active. -/
theorem tournamentActive_clog {n : ℕ} (hn : 1 ≤ n) :
    tournamentActive n (Nat.clog 2 n) = 1 :=
  tournamentActive_eq_one_of_le_pow hn (Nat.le_pow_clog (by norm_num) n)

/-- Upper bound $\mathrm{tournamentPairs}(n, i) \le n / 2^i$ for all $n, i \in \mathbb{N}$. -/
theorem tournamentPairs_le_div_pow (n i : ℕ) :
    tournamentPairs n i ≤ n / 2 ^ i := by
  unfold tournamentPairs
  have h1 : tournamentActive n i / 2 ≤ tournamentActive n i - 1 := by omega
  rw [tournamentActive_sub_one] at h1
  exact h1.trans (Nat.div_le_div_right (Nat.sub_le n 1))

/-- Real-cast bound $(\mathrm{tournamentPairs}(n, i) : \mathbb{R}) \le (n : \mathbb{R}) / 2^i$. -/
theorem cast_tournamentPairs_le (n i : ℕ) :
    (tournamentPairs n i : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ i := by
  have hnat := tournamentPairs_le_div_pow n i
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  rw [le_div_iff₀ hpow_pos]
  have hmul : tournamentPairs n i * 2 ^ i ≤ n :=
    (Nat.mul_le_mul_right (2 ^ i) hnat).trans (Nat.div_mul_le_self n (2 ^ i))
  exact_mod_cast hmul

/-- For $\delta \in (0, 1/2)$ and $i \in \mathbb{N}$, the round tolerance
`tournamentRoundTol δ i` lies in $(0, 1/2)$ and satisfies
$\mathrm{tournamentRoundTol}(\delta, i) \le \delta \cdot (1/2)^{i+1}$. -/
theorem tournamentRoundTol_bounds {δ : ℝ} (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (i : ℕ) :
    0 < tournamentRoundTol δ i ∧
    tournamentRoundTol δ i ≤ δ * (1 / 2 : ℝ) ^ (i + 1) ∧
    tournamentRoundTol δ i < 1 / 2 := by
  unfold tournamentRoundTol
  have hpos : 0 < δ ^ (2 * (2 * i + 1)) := pow_pos hδ0 _
  have hexp_ge : i + 2 ≤ 2 * (2 * i + 1) := by omega
  have hpow_le : δ ^ (2 * (2 * i + 1)) ≤ δ ^ (i + 2) :=
    pow_le_pow_of_le_one hδ0.le (by linarith) hexp_ge
  have hpow_half : δ ^ (i + 2) ≤ δ * (1 / 2 : ℝ) ^ (i + 1) := by
    rw [show δ ^ (i + 2) = δ * δ ^ (i + 1) by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ0.le hδ12.le (i + 1)) hδ0.le
  have hle : δ ^ (2 * (2 * i + 1)) ≤ δ * (1 / 2 : ℝ) ^ (i + 1) := hpow_le.trans hpow_half
  have hhalf_le1 : (1 / 2 : ℝ) ^ (i + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hlt : δ ^ (2 * (2 * i + 1)) < 1 / 2 := by
    calc δ ^ (2 * (2 * i + 1))
      _ ≤ δ * (1 / 2 : ℝ) ^ (i + 1) := hle
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hhalf_le1 hδ0.le
      _ < 1 / 2 := by linarith
  exact ⟨hpos, hle, hlt⟩

private lemma sum_range_sub_succ (f : ℕ → ℝ) (L : ℕ) :
    (∑ i ∈ Finset.range L, (f i - f (i + 1))) = f 0 - f L := by
  induction L with
  | zero => simp
  | succ L ih => rw [Finset.sum_range_succ, ih]; ring

private lemma sum_inv_two_pow_le_two (L : ℕ) :
    (∑ i ∈ Finset.range L, (1 : ℝ) / (2 : ℝ) ^ i) ≤ 2 := by
  let f : ℕ → ℝ := fun i ↦ 2 / (2 : ℝ) ^ i
  have htele : ∀ i : ℕ, (1 : ℝ) / (2 : ℝ) ^ i = f i - f (i + 1) := fun i ↦ by
    dsimp only [f]
    have hpow : (2 : ℝ) ^ i ≠ 0 := by positivity
    rw [pow_succ]; field_simp [hpow]; ring
  simp_rw [htele]
  rw [sum_range_sub_succ f L]
  have hnn : 0 ≤ f L := by dsimp only [f]; positivity
  have hf0 : f 0 = 2 := by dsimp only [f]; norm_num
  linarith

private lemma sum_mul_inv_two_pow_le_twelve (L : ℕ) :
    (∑ i ∈ Finset.range L, (2 * (2 * (i : ℝ) + 1)) / (2 : ℝ) ^ i) ≤ 12 := by
  let f : ℕ → ℝ := fun i ↦ (8 * (i : ℝ) + 12) / (2 : ℝ) ^ i
  have htele : ∀ i : ℕ, (2 * (2 * (i : ℝ) + 1)) / (2 : ℝ) ^ i = f i - f (i + 1) := fun i ↦ by
    dsimp only [f]
    have hpow : (2 : ℝ) ^ i ≠ 0 := by positivity
    rw [pow_succ, Nat.cast_add, Nat.cast_one]; field_simp [hpow]; ring
  simp_rw [htele]
  rw [sum_range_sub_succ f L]
  have hnn : 0 ≤ f L := by dsimp only [f]; positivity
  have hf0 : f 0 = 12 := by dsimp only [f]; norm_num
  linarith

/-- Union-bound error probability upper bound for `\textsc{Tournament\_Max}` (Algorithm 5) along
the true maximum's comparison path across the $\lceil \log_2 n \rceil$ knockout rounds. -/
noncomputable def tournamentMaxErrorBound (n : ℕ) (δ p : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (Nat.clog 2 n), checkBitErrorProb (tournamentRoundTol δ i) p

/-- Definitional unfolding of `tournamentMaxErrorBound`. -/
theorem tournamentMaxErrorBound_def (n : ℕ) (δ p : ℝ) :
    tournamentMaxErrorBound n δ p =
      ∑ i ∈ Finset.range (Nat.clog 2 n), checkBitErrorProb (tournamentRoundTol δ i) p := by
  unfold tournamentMaxErrorBound; rfl

/-- Expected total number of pairwise comparison queries made by `\textsc{Tournament\_Max}`
(Algorithm 5) across all $\lceil \log_2 n \rceil$ rounds. -/
noncomputable def tournamentMaxExpectedQueries (n : ℕ) (δ p : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (Nat.clog 2 n),
    (tournamentPairs n i : ℝ) * checkBitExpectedQueries (tournamentRoundTol δ i) p

/-- Definitional unfolding of `tournamentMaxExpectedQueries`. -/
theorem tournamentMaxExpectedQueries_def (n : ℕ) (δ p : ℝ) :
    tournamentMaxExpectedQueries n δ p =
      ∑ i ∈ Finset.range (Nat.clog 2 n),
        (tournamentPairs n i : ℝ) * checkBitExpectedQueries (tournamentRoundTol δ i) p := by
  unfold tournamentMaxExpectedQueries; rfl

/-- Error probability upper bound for `\textsc{Tournament\_OR}` (Algorithm 2): at the final
verification step Line 19 (`\textsc{CheckBit}(y, \delta, p)`), on an all-zero input sequence the
single surviving bit is $0$, so an error occurs only if Line 19 errs (probability at most $\delta$);
when at least one input bit is $1$, an error occurs only if either a comparison along a $1$-bit's
tournament path errs or Line 19 errs. -/
noncomputable def tournamentOrErrorBound (n : ℕ) (δ p : ℝ) : ℝ :=
  tournamentMaxErrorBound n (δ / 2) p + checkBitErrorProb (δ / 2) p

/-- Definitional unfolding of `tournamentOrErrorBound`. -/
theorem tournamentOrErrorBound_def (n : ℕ) (δ p : ℝ) :
    tournamentOrErrorBound n δ p =
      tournamentMaxErrorBound n (δ / 2) p + checkBitErrorProb (δ / 2) p := by
  unfold tournamentOrErrorBound; rfl

/-- Expected total number of bit queries made by `\textsc{Tournament\_OR}` (Algorithm 2):
the sum of the tournament round queries plus the final verification call
`\textsc{CheckBit}(y, \delta, p)` on Line 19 (for $n \ge 1$). -/
noncomputable def tournamentOrExpectedQueries (n : ℕ) (δ p : ℝ) : ℝ :=
  if n = 0 then 0 else tournamentMaxExpectedQueries n δ p + checkBitExpectedQueries δ p

/-- Definitional unfolding of `tournamentOrExpectedQueries`. -/
theorem tournamentOrExpectedQueries_def (n : ℕ) (δ p : ℝ) :
    tournamentOrExpectedQueries n δ p =
      if n = 0 then 0 else tournamentMaxExpectedQueries n δ p + checkBitExpectedQueries δ p := by
  unfold tournamentOrExpectedQueries; rfl

/-- Universal constant $C = 20$ in Lemma 3.2 (`\label{lemma:tournament-or}`) and Lemma 4.2
(`\label{lemma:tournament}`). -/
def tournamentConst : ℝ := 20

/-- Definitional unfolding of `tournamentConst`. -/
theorem tournamentConst_def : tournamentConst = 20 := by
  unfold tournamentConst; rfl

/-- `tournamentConst` is strictly positive. -/
theorem tournamentConst_pos : 0 < tournamentConst := by unfold tournamentConst; norm_num

private lemma tournamentMaxExpectedQueries_le_four_add_sixteen (n : ℕ) {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2) :
    tournamentMaxExpectedQueries n δ p ≤
      4 * ((n : ℝ) / (1 - Real.binEntropy p)) +
        16 * ((n : ℝ) * Real.log (1 / δ) / bscKL p) := by
  set L : ℕ := Nat.clog 2 n
  have h12 : 0 < 1 - 2 * p := by linarith
  have hkl : 0 < bscKL p := bscKL_pos hp0 hp12
  have hterm_le : ∀ i ∈ Finset.range L,
      (tournamentPairs n i : ℝ) * checkBitExpectedQueries (tournamentRoundTol δ i) p ≤
        ((n : ℝ) * Real.log (1 / δ) / bscKL p) *
          ((2 * (2 * (i : ℝ) + 1)) / (2 : ℝ) ^ i) +
        ((n : ℝ) / (1 - 2 * p)) * ((1 : ℝ) / (2 : ℝ) ^ i) := by
    intro i _
    have htol := tournamentRoundTol_bounds hδ0 hδ12 i
    have hcb := checkBit_error_and_queries_bounds htol.1 htol.2.2 hp0 hp12
    have hlog_tol :
        Real.log (1 / tournamentRoundTol δ i) = (2 * (2 * (i : ℝ) + 1)) * Real.log (1 / δ) := by
      unfold tournamentRoundTol
      rw [one_div, Real.log_inv, Real.log_pow, one_div, Real.log_inv]; push_cast; ring
    have hcb_le :
        checkBitExpectedQueries (tournamentRoundTol δ i) p ≤
          (2 * (2 * (i : ℝ) + 1)) * Real.log (1 / δ) / bscKL p + 1 / (1 - 2 * p) := by
      have h := hcb.2.2.2.1.trans hcb.2.2.2.2.1
      rwa [hlog_tol] at h
    have hpairs := cast_tournamentPairs_le n i
    calc (tournamentPairs n i : ℝ) * checkBitExpectedQueries (tournamentRoundTol δ i) p
      _ ≤ ((n : ℝ) / (2 : ℝ) ^ i) *
            ((2 * (2 * (i : ℝ) + 1)) * Real.log (1 / δ) / bscKL p + 1 / (1 - 2 * p)) :=
          mul_le_mul hpairs hcb_le hcb.2.2.1 (by positivity)
      _ = ((n : ℝ) * Real.log (1 / δ) / bscKL p) *
            ((2 * (2 * (i : ℝ) + 1)) / (2 : ℝ) ^ i) +
          ((n : ℝ) / (1 - 2 * p)) * ((1 : ℝ) / (2 : ℝ) ^ i) := by ring
  have hsum_le :
      tournamentMaxExpectedQueries n δ p ≤
        12 * ((n : ℝ) * Real.log (1 / δ) / bscKL p) + 2 * ((n : ℝ) / (1 - 2 * p)) := by
    have hlogδ_nn : 0 ≤ (n : ℝ) * Real.log (1 / δ) / bscKL p := by
      have : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
      positivity
    have hn12_nn : 0 ≤ (n : ℝ) / (1 - 2 * p) := by positivity
    calc tournamentMaxExpectedQueries n δ p
      _ ≤ ∑ i ∈ Finset.range L,
            (((n : ℝ) * Real.log (1 / δ) / bscKL p) *
              ((2 * (2 * (i : ℝ) + 1)) / (2 : ℝ) ^ i) +
            ((n : ℝ) / (1 - 2 * p)) * ((1 : ℝ) / (2 : ℝ) ^ i)) := Finset.sum_le_sum hterm_le
      _ = ((n : ℝ) * Real.log (1 / δ) / bscKL p) *
            (∑ i ∈ Finset.range L, (2 * (2 * (i : ℝ) + 1)) / (2 : ℝ) ^ i) +
          ((n : ℝ) / (1 - 2 * p)) *
            (∑ i ∈ Finset.range L, (1 : ℝ) / (2 : ℝ) ^ i) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ ((n : ℝ) * Real.log (1 / δ) / bscKL p) * 12 +
          ((n : ℝ) / (1 - 2 * p)) * 2 :=
          add_le_add
            (mul_le_mul_of_nonneg_left (sum_mul_inv_two_pow_le_twelve L) hlogδ_nn)
            (mul_le_mul_of_nonneg_left (sum_inv_two_pow_le_two L) hn12_nn)
      _ = 12 * ((n : ℝ) * Real.log (1 / δ) / bscKL p) + 2 * ((n : ℝ) / (1 - 2 * p)) := by ring
  have hbridge :
      (n : ℝ) / (1 - 2 * p) ≤
        2 * ((n : ℝ) / (1 - Real.binEntropy p)) +
          2 * ((n : ℝ) * Real.log (1 / δ) / bscKL p) := by
    have h := mul_le_mul_of_nonneg_left (one_div_one_sub_two_mul_le hp0 hp12 hδ0 hδ12)
      (Nat.cast_nonneg n)
    linarith [show (n : ℝ) * (1 / (1 - 2 * p)) = (n : ℝ) / (1 - 2 * p) by ring,
      show (n : ℝ) * (2 / (1 - Real.binEntropy p) + 2 * Real.log (1 / δ) / bscKL p) =
        2 * ((n : ℝ) / (1 - Real.binEntropy p)) +
          2 * ((n : ℝ) * Real.log (1 / δ) / bscKL p) by ring]
  linarith

/-- **Lemma 4.2 (`\label{lemma:tournament}`)**: for any $n \in \mathbb{N}$, $\delta \in (0, 1/2)$,
and $p \in (0, 1/2)$, `\textsc{Tournament\_Max}` (Algorithm 5) has error probability at most
$\delta$ and expected number of queries at most
$$C\left(\frac{n}{1 - H(p)} + \frac{n \log(1/\delta)}{D_{\mathsf{KL}}(p \| 1-p)}\right)$$
with the absolute constant $C = \mathrm{tournamentConst} = 20$. -/
theorem tournamentMax_error_and_queries_bounds (n : ℕ) {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2) :
    0 ≤ tournamentMaxErrorBound n δ p ∧
    tournamentMaxErrorBound n δ p ≤ δ ∧
    0 ≤ tournamentMaxExpectedQueries n δ p ∧
    tournamentMaxExpectedQueries n δ p ≤
      tournamentConst *
        ((n : ℝ) / (1 - Real.binEntropy p) + (n : ℝ) * Real.log (1 / δ) / bscKL p) := by
  set L : ℕ := Nat.clog 2 n
  have herr_nn : 0 ≤ tournamentMaxErrorBound n δ p := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have htol := tournamentRoundTol_bounds hδ0 hδ12 i
    exact (checkBit_error_and_queries_bounds htol.1 htol.2.2 hp0 hp12).1
  have herr_le : tournamentMaxErrorBound n δ p ≤ δ := by
    calc tournamentMaxErrorBound n δ p
      _ ≤ ∑ i ∈ Finset.range L, δ * (1 / 2 : ℝ) ^ (i + 1) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have htol := tournamentRoundTol_bounds hδ0 hδ12 i
          exact (checkBit_error_and_queries_bounds htol.1 htol.2.2 hp0 hp12).2.1.trans htol.2.1
      _ = (δ / 2) * ∑ i ∈ Finset.range L, (1 : ℝ) / (2 : ℝ) ^ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [pow_succ, one_div_pow]; ring
      _ ≤ (δ / 2) * 2 := mul_le_mul_of_nonneg_left (sum_inv_two_pow_le_two L) (by positivity)
      _ = δ := by ring
  have hq_nn : 0 ≤ tournamentMaxExpectedQueries n δ p := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have htol := tournamentRoundTol_bounds hδ0 hδ12 i
    exact mul_nonneg (Nat.cast_nonneg _)
      (checkBit_error_and_queries_bounds htol.1 htol.2.2 hp0 hp12).2.2.1
  have hq_le := tournamentMaxExpectedQueries_le_four_add_sixteen n hδ0 hδ12 hp0 hp12
  have hkl : 0 < bscKL p := bscKL_pos hp0 hp12
  have hent_pos : 0 < 1 - Real.binEntropy p := one_sub_binEntropy_pos p
  have hlogδ_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  have hfirst_nn : 0 ≤ (n : ℝ) / (1 - Real.binEntropy p) := by positivity
  have hsecond_nn : 0 ≤ (n : ℝ) * Real.log (1 / δ) / bscKL p := by positivity
  refine ⟨herr_nn, herr_le, hq_nn, ?_⟩
  unfold tournamentConst; linarith

/-- **Lemma 3.2 (`\label{lemma:tournament-or}`)**: for any $n \in \mathbb{N}$,
$\delta \in (0, 1/2)$, and $p \in (0, 1/2)$, `\textsc{Tournament\_OR}` (Algorithm 2) has error
probability at most $\delta$ (both on all-zero input via `checkBitErrorProb δ p ≤ δ` and on general
input with half tolerance via `tournamentOrErrorBound n δ p ≤ δ`) and expected number of queries at
most
$$C\left(\frac{n}{1 - H(p)} + \frac{n \log(1/\delta)}{D_{\mathsf{KL}}(p \| 1-p)}\right)$$
with the absolute constant $C = \mathrm{tournamentConst} = 20$. -/
theorem tournamentOr_error_and_queries_bounds (n : ℕ) {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2) :
    0 ≤ tournamentOrErrorBound n δ p ∧
    tournamentOrErrorBound n δ p ≤ δ ∧
    checkBitErrorProb δ p ≤ δ ∧
    0 ≤ tournamentOrExpectedQueries n δ p ∧
    tournamentOrExpectedQueries n δ p ≤
      tournamentConst *
        ((n : ℝ) / (1 - Real.binEntropy p) + (n : ℝ) * Real.log (1 / δ) / bscKL p) := by
  have hδ2_pos : 0 < δ / 2 := by linarith
  have hδ2_lt : δ / 2 < 1 / 2 := by linarith
  have hmax_half := tournamentMax_error_and_queries_bounds n hδ2_pos hδ2_lt hp0 hp12
  have hcb_half := checkBit_error_and_queries_bounds hδ2_pos hδ2_lt hp0 hp12
  have hcb := checkBit_error_and_queries_bounds hδ0 hδ12 hp0 hp12
  have hmax := tournamentMax_error_and_queries_bounds n hδ0 hδ12 hp0 hp12
  have herr_nn : 0 ≤ tournamentOrErrorBound n δ p := add_nonneg hmax_half.1 hcb_half.1
  have herr_le : tournamentOrErrorBound n δ p ≤ δ := by
    unfold tournamentOrErrorBound; linarith [hmax_half.2.1, hcb_half.2.1]
  by_cases hn0 : n = 0
  · subst hn0; simp [tournamentOrExpectedQueries, herr_nn, herr_le, hcb.2.1]
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
    have hq_nn : 0 ≤ tournamentOrExpectedQueries n δ p := by
      unfold tournamentOrExpectedQueries; simp only [hn0, ↓reduceIte]
      exact add_nonneg hmax.2.2.1 hcb.2.2.1
    refine ⟨herr_nn, herr_le, hcb.2.1, hq_nn, ?_⟩
    unfold tournamentOrExpectedQueries; simp only [hn0, ↓reduceIte]
    have hkl : 0 < bscKL p := bscKL_pos hp0 hp12
    have hent_pos : 0 < 1 - Real.binEntropy p := one_sub_binEntropy_pos p
    have hlogδ_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
    have hmax_le := tournamentMaxExpectedQueries_le_four_add_sixteen n hδ0 hδ12 hp0 hp12
    have hcb_n :
        checkBitExpectedQueries δ p ≤
          2 * ((n : ℝ) / (1 - Real.binEntropy p)) +
            3 * ((n : ℝ) * Real.log (1 / δ) / bscKL p) := by
      have h1 : 2 / (1 - Real.binEntropy p) ≤ 2 * ((n : ℝ) / (1 - Real.binEntropy p)) := by
        rw [show 2 * ((n : ℝ) / (1 - Real.binEntropy p)) =
          (n : ℝ) * (2 / (1 - Real.binEntropy p)) by ring]
        exact le_mul_of_one_le_left (by positivity) hn1
      have h2 : 3 * Real.log (1 / δ) / bscKL p ≤
          3 * ((n : ℝ) * Real.log (1 / δ) / bscKL p) := by
        rw [show 3 * ((n : ℝ) * Real.log (1 / δ) / bscKL p) =
          (n : ℝ) * (3 * Real.log (1 / δ) / bscKL p) by ring]
        exact le_mul_of_one_le_left (by positivity) hn1
      linarith [hcb.2.2.2.2.2]
    have hfirst_nn : 0 ≤ (n : ℝ) / (1 - Real.binEntropy p) := by positivity
    have hsecond_nn : 0 ≤ (n : ℝ) * Real.log (1 / δ) / bscKL p := by positivity
    unfold tournamentConst; linarith

end Papers.arxiv_2309_03986
