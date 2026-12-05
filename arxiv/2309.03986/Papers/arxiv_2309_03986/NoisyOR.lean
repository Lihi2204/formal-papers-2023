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

public import Papers.arxiv_2309_03986.Basic
public import Papers.arxiv_2309_03986.NoisyORLower
public import Papers.arxiv_2309_03986.Subroutines
public import Papers.arxiv_2309_03986.TournamentSeq

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Upper Bound Cutoffs, Error Bounds, and Asymptotics for `NoisyOR`

This module formalizes the analytical error-probability and expected-query bounds for Section 3.2
(`\textsc{NoisyOR}`, Algorithm 3, Lemmas 3.3 and 3.4) from Banghua Zhu, Ziao Wang, Nadim Ghaddar,
Jiantao Jiao, and Lele Wang, *"Noisy Computing of the $\mathsf{OR}$ and $\mathsf{MAX}$ Functions"*
(`arXiv:2309.03986v1`), in Lean with standard axioms. The explicit `SeqStrategy` realizations
(`noisyOrSeq`, `noisyOrRepairedSeq`, `noisyOrRescaledSeq`), finite-sample guarantees, fixed-`δ`
counterexamples, and Theorem 2.2 summary live in `NoisyORAlgo.lean`.

## Main declarations

- **Error Bounds (Lemma 3.3, `\label{lemma:sno_error}`)**:
  - `noisyOrStage1Cutoff`, `noisyOrOneErrorBound`, `noisyOrZeroErrorBound`,
    `noisyOrOneErrorBound_le_two_mul_delta`, `noisyOr_allZero_tail_regime1`,
    `noisyOr_allZero_tail_regime2`, `noisyOrZeroErrorBound_le_two_mul_delta`,
    `noisyOr_regime1_exp_neg_kl_le_delta`,
    `noisyOr_regime1_exp_neg_kl_le_delta_of_exp_neg_three`,
    `noisyOr_regime2_exp_neg_kl_le_delta`.
- **Query Analysis Bounds & Asymptotics (Lemma 3.4, `\label{lemma:number-queries-or}`)**:
  - `noisyOrExpectedQueriesBound`, `noisyOrRepairedExpectedQueriesBound`,
    `noisyOrExpectedQueries_le_bound`, `noisyOrExpectedQueriesBound_le`,
    `checkBitExpectedQueries_sandwich`.
  - `noisyOr_upper_bound_asymptotic_excess`, `noisyOr_upper_bound_asymptotic_ratio`,
    `noisyOrRepaired_upper_bound_asymptotic_ratio`.

## Source correspondence

- `journal_paper.tex`:
  - Section 2.3 (`\label{thm:or-upper}`, lines 244–250).
  - Section 3.2 (`\label{sec:or-upper}`, `\label{alg:noisyor}`, `\label{lemma:sno_error}`,
    `\label{lemma:number-queries-or}`, lines 381–478).

## Formalization Notes

See `Papers/arxiv-2309.03986/NoisyORAlgo.lean` and `Papers/arxiv-2309.03986/README.md`
(`## Formalization Notes`) for the Algorithm 3 `δ/2` `\textsc{Tournament\_OR}` rescaling and
fixed-`δ` Lemma 3.3 counterexamples.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2309_03986

/-! ### Section 3.2: Proposed `NoisyOR` Algorithm (Algorithm 3), Error Analysis (Lemma 3.3),
and Query Complexity (Lemma 3.4 & Theorem 2.2) -/

/-- Candidate set cutoff $\max\left(\log n, \, n \delta \log(1/\delta)\right)$ in Line 9 of
Algorithm 3 (`\textsc{NoisyOR}`, `\label{alg:noisyor}`). -/
noncomputable def noisyOrStage1Cutoff (n : ℕ) (δ : ℝ) : ℝ :=
  max (Real.log (n : ℝ)) ((n : ℝ) * δ * Real.log (1 / δ))

/-- Definitional unfolding of `noisyOrStage1Cutoff`. -/
theorem noisyOrStage1Cutoff_def (n : ℕ) (δ : ℝ) :
    noisyOrStage1Cutoff n δ = max (Real.log (n : ℝ)) ((n : ℝ) * δ * Real.log (1 / δ)) := by
  unfold noisyOrStage1Cutoff; rfl

/-- Left branch lower bound $\log n \le \mathrm{noisyOrStage1Cutoff}(n, \delta)$. -/
theorem le_noisyOrStage1Cutoff_left (n : ℕ) (δ : ℝ) :
    Real.log (n : ℝ) ≤ noisyOrStage1Cutoff n δ :=
  le_max_left _ _

/-- Right branch lower bound $n \delta \log(1/\delta) \le \mathrm{noisyOrStage1Cutoff}(n, \delta)$.
-/
theorem le_noisyOrStage1Cutoff_right (n : ℕ) (δ : ℝ) :
    (n : ℝ) * δ * Real.log (1 / δ) ≤ noisyOrStage1Cutoff n δ :=
  le_max_right _ _

/-- Nonnegativity of `noisyOrStage1Cutoff n δ` for $\delta \in [0, 1]$. -/
theorem noisyOrStage1Cutoff_nonneg (n : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    0 ≤ noisyOrStage1Cutoff n δ := by
  refine le_trans ?_ (le_noisyOrStage1Cutoff_right n δ)
  rcases hδ0.eq_or_lt with rfl | hδ_pos
  · simp
  · have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ_pos).mpr hδ1)
    positivity

/-- Error probability upper bound of `\textsc{NoisyOR}` (Algorithm 3) on any input sequence
$\mathbf{x}$ with $\mathsf{OR}(\mathbf{x}) = 1$ and active candidate set size $r = |\mathcal{S}|$:
bounded by the union bound of $\mathbb{P}(\mathcal{A}) = \mathrm{checkBitErrorProb}(\delta, p)$
(a true $1$-bit failing to pass Stage 1) and
$\mathbb{P}(\mathcal{E}_1 \mid \mathcal{A}^c) \le \mathrm{tournamentOrErrorBound}(r, \delta, p)$
(`\textsc{Tournament\_OR}` erring on Line 11). -/
noncomputable def noisyOrOneErrorBound (r : ℕ) (δ p : ℝ) : ℝ :=
  checkBitErrorProb δ p + tournamentOrErrorBound r δ p

/-- Definitional unfolding of `noisyOrOneErrorBound`. -/
theorem noisyOrOneErrorBound_def (r : ℕ) (δ p : ℝ) :
    noisyOrOneErrorBound r δ p = checkBitErrorProb δ p + tournamentOrErrorBound r δ p := by
  unfold noisyOrOneErrorBound; rfl

/-- Error probability upper bound of `\textsc{NoisyOR}` (Algorithm 3) on the all-zero input
sequence $\mathbf{x}_0$ ($\mathsf{OR}(\mathbf{x}_0) = 0$): bounded by the union bound of
$\mathbb{P}(\mathcal{B}) \le \mathbb{P}(\mathrm{Binom}(n, \delta) \ge
  \mathrm{noisyOrStage1Cutoff}(n, \delta))$ (Stage 1 candidate count reaching Line 9 threshold)
and $\mathbb{P}(\mathcal{E}_0 \mid \mathcal{B}^c) \le \mathrm{checkBitErrorProb}(\delta, p)$
(`\textsc{Tournament\_OR}` returning $1$ on an all-zero candidate vector in Line 11). -/
noncomputable def noisyOrZeroErrorBound (n : ℕ) (δ p : unitInterval) : ℝ :=
  Bin(n, δ).real {k : ℕ | noisyOrStage1Cutoff n (δ : ℝ) ≤ (k : ℝ)} +
    checkBitErrorProb (δ : ℝ) (p : ℝ)

/-- Definitional unfolding of `noisyOrZeroErrorBound`. -/
theorem noisyOrZeroErrorBound_def (n : ℕ) (δ p : unitInterval) :
    noisyOrZeroErrorBound n δ p =
      Bin(n, δ).real {k : ℕ | noisyOrStage1Cutoff n (δ : ℝ) ≤ (k : ℝ)} +
        checkBitErrorProb (δ : ℝ) (p : ℝ) := by
  unfold noisyOrZeroErrorBound; rfl

/-- **Lemma 3.3, Case 1 (`\label{lemma:sno_error}`, lines 416–420 of `.tex`)**:
for any candidate set size $r \in \mathbb{N}$, $\delta \in (0, 1/2)$, and $p \in (0, 1/2)$,
on an input sequence with $\mathsf{OR}(\mathbf{x}) = 1$, the error probability upper bound
`noisyOrOneErrorBound r δ p` is nonnegative and at most $2\delta$. -/
theorem noisyOrOneErrorBound_le_two_mul_delta (r : ℕ) {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2) :
    0 ≤ noisyOrOneErrorBound r δ p ∧ noisyOrOneErrorBound r δ p ≤ 2 * δ := by
  have hcb := checkBit_error_and_queries_bounds hδ0 hδ12 hp0 hp12
  have htour := tournamentOr_error_and_queries_bounds r hδ0 hδ12 hp0 hp12
  unfold noisyOrOneErrorBound
  exact ⟨add_nonneg hcb.1 htour.1, by linarith [hcb.2.1, htour.2.1]⟩

private lemma mul_log_one_div_le_one_sub {x : ℝ} (hx : 0 < x) :
    x * Real.log (1 / x) ≤ 1 - x := by
  have hlog := Real.log_le_sub_one_of_pos (one_div_pos.mpr hx)
  calc x * Real.log (1 / x)
    _ ≤ x * (1 / x - 1) := mul_le_mul_of_nonneg_left hlog hx.le
    _ = 1 - x := by field_simp [hx.ne']

/-- **Lemma 3.3, Case 2 Regime 1 (`\label{lemma:sno_error}`, lines 431–438 of `.tex`)**:
for $\delta \in (0, 1/\exp 1]$, the Stage 1 false-positive count tail above
$n \delta \log(1/\delta)$ (and hence above `noisyOrStage1Cutoff n δ`) satisfies
$$\mathbb{P}\left(\mathrm{Binom}(n, \delta) \ge \mathrm{noisyOrStage1Cutoff}(n, \delta)\right)
  \le \mathbb{P}\left(\mathrm{Binom}(n, \delta) \ge n \delta \log(1/\delta)\right)
  \le \exp\left(-n D_{\mathsf{KL}}\left(\delta \log(1/\delta) \Big\| \delta\right)\right).$$ -/
theorem noisyOr_allZero_tail_regime1 (n : ℕ) (δ : unitInterval)
    (hδ0 : 0 < (δ : ℝ)) (hδ_exp : (δ : ℝ) ≤ 1 / Real.exp 1) :
    Bin(n, δ).real {k : ℕ | noisyOrStage1Cutoff n (δ : ℝ) ≤ (k : ℝ)} ≤
      Bin(n, δ).real {k : ℕ | (n : ℝ) * ((δ : ℝ) * Real.log (1 / (δ : ℝ))) ≤ (k : ℝ)} ∧
    Bin(n, δ).real {k : ℕ | (n : ℝ) * ((δ : ℝ) * Real.log (1 / (δ : ℝ))) ≤ (k : ℝ)} ≤
      Real.exp
        (-(n : ℝ) *
          InformationTheory.binaryKLDiv ((δ : ℝ) * Real.log (1 / (δ : ℝ))) (δ : ℝ)) := by
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have h1_lt_e : (1 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hδ1 : (δ : ℝ) < 1 := by
    have : 1 / Real.exp 1 < 1 := (div_lt_one hexp_pos).mpr h1_lt_e
    exact hδ_exp.trans_lt this
  have hlog_ge1 : 1 ≤ Real.log (1 / (δ : ℝ)) := by
    have he_le : Real.exp 1 ≤ 1 / (δ : ℝ) := (le_div_iff₀ hδ0).mpr (by
      have := (le_div_iff₀ hexp_pos).mp hδ_exp; linarith)
    have hlog := Real.log_le_log hexp_pos he_le
    rwa [Real.log_exp] at hlog
  have hpq : (δ : ℝ) ≤ (δ : ℝ) * Real.log (1 / (δ : ℝ)) :=
    le_mul_of_one_le_right hδ0.le hlog_ge1
  have hq1 : (δ : ℝ) * Real.log (1 / (δ : ℝ)) ≤ 1 :=
    (mul_log_one_div_le_one_sub hδ0).trans (by linarith)
  refine ⟨measureReal_mono ?_, chernoff_binom_kl_threshold n δ hδ0 hδ1 hpq hq1⟩
  intro k hk
  simp only [Set.mem_ofPred_eq] at hk ⊢
  linarith [le_noisyOrStage1Cutoff_right n (δ : ℝ)]

/-- **Lemma 3.3, Case 2 Regime 2 (`\label{lemma:sno_error}`, lines 440–447 of `.tex`)**:
for $n \ge 1$ and $\delta \in (0, (\log n)/n]$ with $\delta < 1$, the Stage 1 false-positive
count tail above $\log n$ (and hence above `noisyOrStage1Cutoff n δ`) satisfies
$$\mathbb{P}\left(\mathrm{Binom}(n, \delta) \ge \mathrm{noisyOrStage1Cutoff}(n, \delta)\right)
  \le \mathbb{P}\left(\mathrm{Binom}(n, \delta) \ge \log n\right)
  \le \exp\left(-n D_{\mathsf{KL}}\left(\frac{\log n}{n} \Big\| \delta\right)\right).$$ -/
theorem noisyOr_allZero_tail_regime2 {n : ℕ} (hn : 1 ≤ n) (δ : unitInterval)
    (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1)
    (hδ_le : (δ : ℝ) ≤ Real.log (n : ℝ) / (n : ℝ)) :
    Bin(n, δ).real {k : ℕ | noisyOrStage1Cutoff n (δ : ℝ) ≤ (k : ℝ)} ≤
      Bin(n, δ).real {k : ℕ | Real.log (n : ℝ) ≤ (k : ℝ)} ∧
    Bin(n, δ).real {k : ℕ | Real.log (n : ℝ) ≤ (k : ℝ)} ≤
      Real.exp
        (-(n : ℝ) *
          InformationTheory.binaryKLDiv (Real.log (n : ℝ) / (n : ℝ)) (δ : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hq1 : Real.log (n : ℝ) / (n : ℝ) ≤ 1 := by
    have h := mul_log_one_div_le_one_sub (one_div_pos.mpr hn_pos)
    rw [one_div_one_div] at h
    have h2 : (1 : ℝ) - 1 / (n : ℝ) ≤ 1 := sub_le_self 1 (by positivity)
    linarith [show 1 / (n : ℝ) * Real.log (n : ℝ) = Real.log (n : ℝ) / (n : ℝ) by ring]
  have hset :
      {k : ℕ | Real.log (n : ℝ) ≤ (k : ℝ)} =
        {k : ℕ | (n : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) ≤ (k : ℝ)} := by
    ext k; simp [mul_div_cancel₀ _ hn_pos.ne']
  refine ⟨measureReal_mono ?_, ?_⟩
  · intro k hk
    simp only [Set.mem_ofPred_eq] at hk ⊢
    exact (le_noisyOrStage1Cutoff_left n (δ : ℝ)).trans hk
  · rw [hset]
    exact chernoff_binom_kl_threshold n δ hδ0 hδ1 hδ_le hq1

/-- **Lemma 3.3, Case 2 (`\label{lemma:sno_error}`, lines 422–427 of `.tex`)**:
for any $n \in \mathbb{N}$, $\delta, p \in (0, 1/2)$, whenever the Stage 1 cutoff tail event
$\mathcal{B}$ has probability at most $\delta$, the all-zero error bound
`noisyOrZeroErrorBound n δ p` is at most $2\delta$. -/
theorem noisyOrZeroErrorBound_le_two_mul_delta (n : ℕ) (δ p : unitInterval)
    (hδ0 : 0 < (δ : ℝ)) (hδ12 : (δ : ℝ) < 1 / 2)
    (hp0 : 0 < (p : ℝ)) (hp12 : (p : ℝ) < 1 / 2)
    (hB : Bin(n, δ).real {k : ℕ | noisyOrStage1Cutoff n (δ : ℝ) ≤ (k : ℝ)} ≤ (δ : ℝ)) :
    0 ≤ noisyOrZeroErrorBound n δ p ∧ noisyOrZeroErrorBound n δ p ≤ 2 * (δ : ℝ) := by
  have hcb := checkBit_error_and_queries_bounds hδ0 hδ12 hp0 hp12
  unfold noisyOrZeroErrorBound
  exact ⟨add_nonneg measureReal_nonneg hcb.1, by linarith [hcb.2.1]⟩

/-- **Explicit Regime 1 KL lower bound and $o(\delta)$ tail decay** (lines 434–438 of `.tex`):
via `binaryKLDiv_ge_mul_log_div_add_sub`, for $\delta \in (0, 1)$,
$$\delta \log(1/\delta)\left(\log\log(1/\delta) - 1\right) + \delta \le
  D_{\mathsf{KL}}\left(\delta \log(1/\delta) \Big\| \delta\right);$$
consequently, when $1 / (n : \mathbb{R}) \le \delta$ and $\log\log(1/\delta) \ge 2$ (or when
$n \delta \ge 3$ and $\delta \le \exp(-3)$), the Regime 1 Chernoff bound satisfies
$\exp\left(-n D_{\mathsf{KL}}(\delta \log(1/\delta) \| \delta)\right) \le \delta$. -/
theorem noisyOr_regime1_exp_neg_kl_le_delta {n : ℕ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hnδ : 1 ≤ (n : ℝ) * δ)
    (hloglog : 2 ≤ Real.log (Real.log (1 / δ))) :
    Real.exp (-(n : ℝ) * InformationTheory.binaryKLDiv (δ * Real.log (1 / δ)) δ) ≤
      δ * Real.exp (-Real.log (1 / δ) * (Real.log (Real.log (1 / δ)) - 2)) ∧
    Real.exp (-(n : ℝ) * InformationTheory.binaryKLDiv (δ * Real.log (1 / δ)) δ) ≤ δ := by
  set L : ℝ := Real.log (1 / δ)
  have hL_pos : 0 < L := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  set q : ℝ := δ * L
  have hq_pos : 0 < q := mul_pos hδ0 hL_pos
  have hq1 : q ≤ 1 := (mul_log_one_div_le_one_sub hδ0).trans (by linarith)
  have hkl := binaryKLDiv_ge_mul_log_div_add_sub hq_pos.le hq1 hδ0 hδ1
  have hq_div : q / δ = L := mul_div_cancel_left₀ L hδ0.ne'
  rw [hq_div] at hkl
  have halg : q * Real.log L + (δ - q) = δ * (L * (Real.log L - 1) + 1) := by
    dsimp only [q]; ring
  rw [halg] at hkl
  have hn_nn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hmul_n : (n : ℝ) * δ * (L * (Real.log L - 1) + 1) ≤
      (n : ℝ) * InformationTheory.binaryKLDiv q δ := by
    have := mul_le_mul_of_nonneg_left hkl hn_nn
    linarith
  have hterm_pos : 0 ≤ L * (Real.log L - 1) + 1 := by
    have : 0 ≤ Real.log L - 1 := by linarith
    positivity
  have h1_le : L * (Real.log L - 1) + 1 ≤ (n : ℝ) * δ * (L * (Real.log L - 1) + 1) :=
    le_mul_of_one_le_left hterm_pos hnδ
  have hnkl_ge : L + L * (Real.log L - 2) ≤ (n : ℝ) * InformationTheory.binaryKLDiv q δ := by
    linarith
  have hδ_exp : δ = Real.exp (-L) := by
    dsimp only [L]
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ0]
  have hexp1 :
      Real.exp (-(n : ℝ) * InformationTheory.binaryKLDiv q δ) ≤
        δ * Real.exp (-L * (Real.log L - 2)) := by
    calc Real.exp (-(n : ℝ) * InformationTheory.binaryKLDiv q δ)
      _ ≤ Real.exp (-L + -L * (Real.log L - 2)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-L) * Real.exp (-L * (Real.log L - 2)) := Real.exp_add _ _
      _ = δ * Real.exp (-L * (Real.log L - 2)) := by rw [← hδ_exp]
  have hexp_le1 : Real.exp (-L * (Real.log L - 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ L * (Real.log L - 2) := mul_nonneg hL_pos.le (by linarith)
    linarith
  exact ⟨hexp1, hexp1.trans (mul_le_of_le_one_right hδ0.le hexp_le1)⟩

/-- **Explicit Regime 1 bound for $\delta \in (0, \exp(-3)]$ and $n \delta \ge 3$**:
when $\delta \in (0, \exp(-3)]$ and $n \delta \ge 3$, $\log(1/\delta) \ge 3 > \exp 1$, so
$\log L \ge 2 - 3/L$ and $3(L(\log L - 1) + 1) \ge 3L - 6 \ge L$, yielding
$\exp\left(-n D_{\mathsf{KL}}(\delta \log(1/\delta) \| \delta)\right) \le \delta$. -/
theorem noisyOr_regime1_exp_neg_kl_le_delta_of_exp_neg_three {n : ℕ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ_le : δ ≤ Real.exp (-3)) (hnδ : 3 ≤ (n : ℝ) * δ) :
    Real.exp (-(n : ℝ) * InformationTheory.binaryKLDiv (δ * Real.log (1 / δ)) δ) ≤ δ := by
  set L : ℝ := Real.log (1 / δ)
  have h3_le_L : 3 ≤ L := by
    dsimp only [L]
    have h1 : Real.exp 3 ≤ 1 / δ := by
      rw [le_div_iff₀ hδ0]
      calc Real.exp 3 * δ
        _ ≤ Real.exp 3 * Real.exp (-3) :=
            mul_le_mul_of_nonneg_left hδ_le (Real.exp_pos 3).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hlog := Real.log_le_log (Real.exp_pos 3) h1
    rwa [Real.log_exp] at hlog
  have hL_pos : 0 < L := by linarith
  have hδ1 : δ < 1 := by
    have : Real.exp (-3 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    exact hδ_le.trans_lt this
  have hlog3 : 1 ≤ Real.log 3 := by
    have h := Real.log_le_log (Real.exp_pos 1) exp_one_lt_three.le
    rwa [Real.log_exp] at h
  have hlog_div : 1 - 3 / L ≤ Real.log (L / 3) := by
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hL_pos (by norm_num : (0 : ℝ) < 3))
    rwa [inv_div] at h
  have hlogL_ge : 2 - 3 / L ≤ Real.log L := by
    have hL_eq : Real.log L = Real.log 3 + Real.log (L / 3) := by
      rw [← Real.log_mul (by norm_num) (div_pos hL_pos (by norm_num)).ne',
        mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
    linarith
  have h1_le_logL : 1 ≤ Real.log L := by
    have h3_div : 3 / L ≤ 1 := (div_le_one hL_pos).mpr h3_le_L
    linarith
  set q : ℝ := δ * L
  have hq_pos : 0 < q := mul_pos hδ0 hL_pos
  have hq1 : q ≤ 1 := (mul_log_one_div_le_one_sub hδ0).trans (by linarith)
  have hkl := binaryKLDiv_ge_mul_log_div_add_sub hq_pos.le hq1 hδ0 hδ1
  have hq_div : q / δ = L := mul_div_cancel_left₀ L hδ0.ne'
  rw [hq_div] at hkl
  have halg : q * Real.log L + (δ - q) = δ * (L * (Real.log L - 1) + 1) := by
    dsimp only [q]; ring
  rw [halg] at hkl
  have hterm_ge1 : 1 ≤ L * (Real.log L - 1) + 1 := by
    have : 0 ≤ L * (Real.log L - 1) := mul_nonneg hL_pos.le (by linarith)
    linarith
  have hn_nn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hmul_n := mul_le_mul_of_nonneg_left hkl hn_nn
  have hprod : 3 * (L * (Real.log L - 1) + 1) ≤
      (n : ℝ) * (δ * (L * (Real.log L - 1) + 1)) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hnδ (by linarith)
  have h3_lower : L ≤ 3 * (L * (Real.log L - 1) + 1) := by
    have hmul : L * (1 - 3 / L) ≤ L * (Real.log L - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hL_pos.le
    have hcancel : L * (1 - 3 / L) = L - 3 := by
      rw [mul_sub, mul_div_cancel₀ _ hL_pos.ne', mul_one]
    linarith
  have hδ_exp : δ = Real.exp (-L) := by
    dsimp only [L]
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ0]
  calc Real.exp (-(n : ℝ) * InformationTheory.binaryKLDiv q δ)
    _ ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by linarith)
    _ = δ := hδ_exp.symm

/-- **Explicit Regime 2 KL lower bound and $o(\delta)$ tail decay** (lines 442–450 of `.tex`):
via `binaryKLDiv_ge_mul_log_div_add_sub`, for $n \ge 3$ and
$0 < \delta \le 1 / (n : \mathbb{R})$,
$$(\log n)\left(\log\frac{\log n}{n \delta} - 1\right) + n \delta \le
  n D_{\mathsf{KL}}\left(\frac{\log n}{n} \Big\| \delta\right),$$
and when $\log\log n \ge 2$,
$$\exp\left(-n D_{\mathsf{KL}}\left(\frac{\log n}{n} \Big\| \delta\right)\right)
  \le \delta \exp\left(-(\log n)(\log\log n - 2)\right) \le \delta.$$ -/
theorem noisyOr_regime2_exp_neg_kl_le_delta {n : ℕ} {δ : ℝ}
    (hn : 3 ≤ n) (hδ0 : 0 < δ) (hδ_le : δ ≤ 1 / (n : ℝ))
    (hloglogn : 2 ≤ Real.log (Real.log (n : ℝ))) :
    Real.exp (-(n : ℝ) * InformationTheory.binaryKLDiv (Real.log (n : ℝ) / (n : ℝ)) δ) ≤
      δ * Real.exp (-Real.log (n : ℝ) * (Real.log (Real.log (n : ℝ)) - 2)) ∧
    Real.exp (-(n : ℝ) * InformationTheory.binaryKLDiv (Real.log (n : ℝ) / (n : ℝ)) δ) ≤ δ := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hδ1 : δ < 1 := hδ_le.trans_lt ((div_lt_one hn_pos).mpr (by linarith))
  set u : ℝ := Real.log (n : ℝ)
  set L : ℝ := Real.log (1 / δ)
  have hu_ge1 : 1 ≤ u := by
    dsimp only [u]
    have h := Real.log_le_log (Real.exp_pos 1) (exp_one_lt_three.le.trans hn3)
    rwa [Real.log_exp] at h
  have hu_pos : 0 < u := zero_lt_one.trans_le hu_ge1
  have hL_ge_u : u ≤ L := by
    dsimp only [u, L]
    have h1 : (n : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ0).mpr (by
      have := (le_div_iff₀ hn_pos).mp hδ_le; linarith)
    exact Real.log_le_log hn_pos h1
  set q : ℝ := u / (n : ℝ)
  have hq_pos : 0 < q := div_pos hu_pos hn_pos
  have hq1 : q ≤ 1 := by
    have h := mul_log_one_div_le_one_sub (one_div_pos.mpr hn_pos)
    rw [one_div_one_div] at h
    have h2 : (1 : ℝ) - 1 / (n : ℝ) ≤ 1 := sub_le_self 1 (by positivity)
    linarith [show 1 / (n : ℝ) * u = q by dsimp only [q]; ring]
  have hkl := binaryKLDiv_ge_mul_log_div_add_sub hq_pos.le hq1 hδ0 hδ1
  have hmul_n := mul_le_mul_of_nonneg_left hkl hn_pos.le
  have hlog_qp : Real.log (q / δ) = Real.log u - u + L := by
    have hqp : q / δ = u * (n : ℝ)⁻¹ * (1 / δ) := by
      dsimp only [q]; field_simp [hn_pos.ne', hδ0.ne']
    rw [hqp, Real.log_mul (mul_pos hu_pos (inv_pos.mpr hn_pos)).ne' (one_div_pos.mpr hδ0).ne',
      Real.log_mul hu_pos.ne' (inv_pos.mpr hn_pos).ne', Real.log_inv]
    dsimp only [u, L]; ring
  have hlhs :
      (n : ℝ) * (q * Real.log (q / δ) + (δ - q)) =
        L + (u - 1) * (L - u) + u * (Real.log u - 2) + (n : ℝ) * δ := by
    rw [hlog_qp]
    have hnq : (n : ℝ) * q = u := mul_div_cancel₀ u hn_pos.ne'
    calc (n : ℝ) * (q * (Real.log u - u + L) + (δ - q))
      _ = ((n : ℝ) * q) * (Real.log u - u + L - 1) + (n : ℝ) * δ := by ring
      _ = u * (Real.log u - u + L - 1) + (n : ℝ) * δ := by rw [hnq]
      _ = L + (u - 1) * (L - u) + u * (Real.log u - 2) + (n : ℝ) * δ := by ring
  rw [hlhs] at hmul_n
  have hterm1 : 0 ≤ (u - 1) * (L - u) := mul_nonneg (by linarith) (by linarith)
  have hterm2 : 0 ≤ (n : ℝ) * δ := by positivity
  have hδ_exp : δ = Real.exp (-L) := by
    dsimp only [L]
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ0]
  have hexp1 :
      Real.exp (-(n : ℝ) * InformationTheory.binaryKLDiv q δ) ≤
        δ * Real.exp (-u * (Real.log u - 2)) := by
    calc Real.exp (-(n : ℝ) * InformationTheory.binaryKLDiv q δ)
      _ ≤ Real.exp (-L + -u * (Real.log u - 2)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-L) * Real.exp (-u * (Real.log u - 2)) := Real.exp_add _ _
      _ = δ * Real.exp (-u * (Real.log u - 2)) := by rw [← hδ_exp]
  have hexp_le1 : Real.exp (-u * (Real.log u - 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ u * (Real.log u - 2) := mul_nonneg hu_pos.le (by linarith)
    linarith
  exact ⟨hexp1, hexp1.trans (mul_le_of_le_one_right hδ0.le hexp_le1)⟩

/-- Expected query complexity upper bound of `\textsc{NoisyOR}` (Algorithm 3), combining the $n$
Stage 1 calls to `\textsc{CheckBit}` (Line 3) and the Stage 2 call to `\textsc{Tournament\_OR}`
on at most `noisyOrStage1Cutoff n δ` surviving candidates (Line 11). -/
noncomputable def noisyOrExpectedQueriesBound (n : ℕ) (δ p : ℝ) : ℝ :=
  (n : ℝ) * checkBitExpectedQueries δ p +
    tournamentConst *
      (noisyOrStage1Cutoff n δ / (1 - Real.binEntropy p) +
        noisyOrStage1Cutoff n δ * Real.log (1 / δ) / bscKL p)

/-- Definitional unfolding of `noisyOrExpectedQueriesBound`. -/
theorem noisyOrExpectedQueriesBound_def (n : ℕ) (δ p : ℝ) :
    noisyOrExpectedQueriesBound n δ p =
      (n : ℝ) * checkBitExpectedQueries δ p +
        tournamentConst *
          (noisyOrStage1Cutoff n δ / (1 - Real.binEntropy p) +
            noisyOrStage1Cutoff n δ * Real.log (1 / δ) / bscKL p) := by
  unfold noisyOrExpectedQueriesBound; rfl

/-- For any candidate set size $r \in \mathbb{N}$ satisfying
$(r : \mathbb{R}) \le \mathrm{noisyOrStage1Cutoff}(n, \delta)$ on Line 11 of Algorithm 3, the total
expected query count of Stage 1 plus Stage 2 is bounded above by
`noisyOrExpectedQueriesBound n δ p`. -/
theorem noisyOrExpectedQueries_le_bound (n r : ℕ) {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (hr : (r : ℝ) ≤ noisyOrStage1Cutoff n δ) :
    (n : ℝ) * checkBitExpectedQueries δ p + tournamentOrExpectedQueries r δ p ≤
      noisyOrExpectedQueriesBound n δ p := by
  have htour := (tournamentOr_error_and_queries_bounds r hδ0 hδ12 hp0 hp12).2.2.2.2
  have hent_pos : 0 < 1 - Real.binEntropy p := one_sub_binEntropy_pos p
  have hkl_pos : 0 < bscKL p := bscKL_pos hp0 hp12
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  have hC_pos : 0 < tournamentConst := tournamentConst_pos
  unfold noisyOrExpectedQueriesBound
  have hmono :
      tournamentConst *
          ((r : ℝ) / (1 - Real.binEntropy p) + (r : ℝ) * Real.log (1 / δ) / bscKL p) ≤
        tournamentConst *
          (noisyOrStage1Cutoff n δ / (1 - Real.binEntropy p) +
            noisyOrStage1Cutoff n δ * Real.log (1 / δ) / bscKL p) := by
    gcongr
  linarith

/-- **Non-asymptotic upper bound on `noisyOrExpectedQueriesBound`**
(Lemma 3.4, lines 467–477 of `.tex`): for every $n \in \mathbb{N}$, $\delta \in (0, 1/2)$, and
$p \in (0, 1/2)$,
$$\mathrm{noisyOrExpectedQueriesBound}(n, \delta, p) \le
  \frac{n \log(1/\delta)}{D_{\mathsf{KL}}(p \| 1-p)} + \frac{n}{1 - 2p} +
    C\left(\frac{\mathrm{noisyOrStage1Cutoff}(n, \delta)}{1 - H(p)} +
      \frac{\mathrm{noisyOrStage1Cutoff}(n, \delta) \log(1/\delta)}
           {D_{\mathsf{KL}}(p \| 1-p)}\right).$$ -/
theorem noisyOrExpectedQueriesBound_le (n : ℕ) {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2) :
    noisyOrExpectedQueriesBound n δ p ≤
      (n : ℝ) * Real.log (1 / δ) / bscKL p + (n : ℝ) / (1 - 2 * p) +
        tournamentConst *
          (noisyOrStage1Cutoff n δ / (1 - Real.binEntropy p) +
            noisyOrStage1Cutoff n δ * Real.log (1 / δ) / bscKL p) := by
  have hcb := checkBit_error_and_queries_bounds hδ0 hδ12 hp0 hp12
  have h1 : checkBitExpectedQueries δ p ≤ Real.log (1 / δ) / bscKL p + 1 / (1 - 2 * p) :=
    hcb.2.2.2.1.trans hcb.2.2.2.2.1
  have hmul := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
  unfold noisyOrExpectedQueriesBound
  linarith [show (n : ℝ) * (Real.log (1 / δ) / bscKL p + 1 / (1 - 2 * p)) =
    (n : ℝ) * Real.log (1 / δ) / bscKL p + (n : ℝ) / (1 - 2 * p) by ring]

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * √x := by
  have hsq_pos : 0 < √x := Real.sqrt_pos.mpr hx
  have hlog_sq : Real.log x = 2 * Real.log (√x) := by
    conv_lhs => rw [← Real.sq_sqrt hx.le]
    rw [Real.log_pow]; ring
  have hle := Real.log_le_sub_one_of_pos hsq_pos
  linarith

private lemma mul_log_one_div_le_two_mul_sqrt {δ : ℝ} (hδ0 : 0 < δ) :
    δ * Real.log (1 / δ) ≤ 2 * √δ := by
  have h1 : Real.log (1 / δ) ≤ 2 * √(1 / δ) := log_le_two_mul_sqrt (one_div_pos.mpr hδ0)
  have hmul := mul_le_mul_of_nonneg_left h1 hδ0.le
  have hsq : δ * (2 * √(1 / δ)) = 2 * √δ := by
    rw [Real.sqrt_div zero_le_one δ, Real.sqrt_one]
    have hsq_ne : √δ ≠ 0 := (Real.sqrt_pos.mpr hδ0).ne'
    calc δ * (2 * (1 / √δ))
      _ = (√δ) ^ 2 * (2 * (1 / √δ)) := by rw [Real.sq_sqrt hδ0.le]
      _ = 2 * √δ * (√δ / √δ) := by ring
      _ = 2 * √δ := by rw [div_self hsq_ne, mul_one]
  rwa [hsq] at hmul

private lemma tendsto_mul_log_one_div_zero {δ : ℕ → ℝ}
    (hδ0 : ∀ n, 0 < δ n) (hδ1 : ∀ n, δ n < 1) (hδ_lim : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun n ↦ δ n * Real.log (1 / δ n)) atTop (nhds 0) := by
  have hsqrt : Tendsto (fun n ↦ 2 * √(δ n)) atTop (nhds 0) := by
    have h0 : (0 : ℝ) = 2 * √0 := by simp
    rw [h0]
    exact ((Real.continuous_sqrt.tendsto 0).comp hδ_lim).const_mul 2
  refine squeeze_zero (fun n ↦ ?_) (fun n ↦ mul_log_one_div_le_two_mul_sqrt (hδ0 n)) hsqrt
  exact mul_nonneg (hδ0 n).le (Real.log_nonneg ((one_le_div (hδ0 n)).mpr (hδ1 n).le))

private lemma tendsto_log_nat_div_zero :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
  have hsqrt_inv : Tendsto (fun n : ℕ ↦ 2 / √(n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' ?_ ?_ hsqrt_inv
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_nonneg (Real.log_nonneg hn1) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlog := log_le_two_mul_sqrt hn_pos
    have hdiv := div_le_div_of_nonneg_right hlog hn_pos.le
    have hsq_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hsq : 2 * √(n : ℝ) / (n : ℝ) = 2 / √(n : ℝ) := by
      calc 2 * √(n : ℝ) / (n : ℝ)
        _ = 2 * √(n : ℝ) / (√(n : ℝ) * √(n : ℝ)) := by rw [Real.mul_self_sqrt hn_pos.le]
        _ = 2 / √(n : ℝ) := by field_simp [hsq_ne]
    rwa [hsq] at hdiv

private lemma tendsto_noisyOrStage1Cutoff_div_zero {δ : ℕ → ℝ}
    (hδ0 : ∀ n, 0 < δ n) (hδ1 : ∀ n, δ n < 1) (hδ_lim : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ noisyOrStage1Cutoff n (δ n) / (n : ℝ)) atTop (nhds 0) := by
  have hmax : Tendsto (fun n : ℕ ↦ max (Real.log (n : ℝ) / (n : ℝ)) (δ n * Real.log (1 / δ n)))
      atTop (nhds (max 0 0)) :=
    tendsto_log_nat_div_zero.max (tendsto_mul_log_one_div_zero hδ0 hδ1 hδ_lim)
  rw [max_self] at hmax
  refine hmax.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [noisyOrStage1Cutoff_def, div_eq_mul_inv (max _ _),
    max_mul_of_nonneg _ _ (inv_nonneg.mpr hn_pos.le)]
  congr 1; field_simp [hn_pos.ne']

/-- Lower and upper sandwich for `checkBitExpectedQueries δ p` around
$\frac{\log(1/\delta)}{D_{\mathsf{KL}}(p \| 1-p)}$ for $\delta, p \in (0, 1/2)$. -/
theorem checkBitExpectedQueries_sandwich {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2) :
    (1 - 2 * δ) * ((Real.log (1 / δ) - Real.log 2) / bscKL p) ≤
      checkBitExpectedQueries δ p ∧
    checkBitExpectedQueries δ p ≤ Real.log (1 / δ) / bscKL p + 1 / (1 - 2 * p) := by
  have hcb := checkBit_error_and_queries_bounds hδ0 hδ12 hp0 hp12
  refine ⟨?_, hcb.2.2.2.1.trans hcb.2.2.2.2.1⟩
  rw [checkBitExpectedQueries_def]
  set K : ℕ := checkBitThreshold δ p
  set r : ℝ := (1 - p) / p
  have h12 : 0 < 1 - 2 * p := by linarith
  have hr : 1 < r := (one_lt_div hp0).mpr (by linarith)
  have hlog_r : 0 < Real.log r := Real.log_pos hr
  have hkl_pos : 0 < bscKL p := bscKL_pos hp0 hp12
  have hrat_δ : 1 < (1 - δ) / δ := (one_lt_div hδ0).mpr (by linarith)
  have hrK_pos : 0 < r ^ K := pow_pos (zero_lt_one.trans hr) K
  have hK_ge : Real.log ((1 - δ) / δ) / Real.log r ≤ (K : ℝ) := by
    dsimp only [K, r]; rw [checkBitThreshold_def]; exact Nat.le_ceil _
  have hlog_le : Real.log ((1 - δ) / δ) ≤ Real.log (r ^ K) := by
    rw [Real.log_pow]; exact (div_le_iff₀ hlog_r).mp hK_ge
  have hpow_ge : (1 - δ) / δ ≤ r ^ K :=
    (Real.log_le_log_iff (zero_lt_one.trans hrat_δ) hrK_pos).mp hlog_le
  have hadd_ge : 1 / δ ≤ r ^ K + 1 := by
    have h1 : (1 - δ) / δ + 1 = 1 / δ := by field_simp [hδ0.ne']; ring
    linarith
  have hfrac_ge : 1 - 2 * δ ≤ (r ^ K - 1) / (r ^ K + 1) := by
    have hden_pos : 0 < r ^ K + 1 := by linarith
    have hid : (r ^ K - 1) / (r ^ K + 1) = 1 - 2 / (r ^ K + 1) := by
      field_simp [hden_pos.ne']; ring
    have h2 : 2 / (r ^ K + 1) ≤ 2 * δ := by
      rw [div_le_iff₀ hden_pos]
      have hmul := mul_le_mul_of_nonneg_left hadd_ge (by positivity : 0 ≤ 2 * δ)
      have hcancel : 2 * δ * (1 / δ) = 2 := by field_simp [hδ0.ne']
      linarith
    linarith
  have hK_div_ge : (Real.log (1 / δ) - Real.log 2) / bscKL p ≤ (K : ℝ) / (1 - 2 * p) := by
    have hhalf_le : 1 / (2 * δ) ≤ (1 - δ) / δ := by
      rw [div_le_div_iff₀ (by positivity) hδ0]; nlinarith
    have hlog_half : Real.log (1 / δ) - Real.log 2 ≤ Real.log ((1 - δ) / δ) := by
      have h1 : Real.log (1 / (2 * δ)) ≤ Real.log ((1 - δ) / δ) :=
        Real.log_le_log (by positivity) hhalf_le
      have h2 : Real.log (1 / (2 * δ)) = Real.log (1 / δ) - Real.log 2 := by
        rw [one_div, Real.log_inv, Real.log_mul two_ne_zero hδ0.ne', one_div, Real.log_inv]
        ring
      rwa [h2] at h1
    have hkl_eq : (1 - 2 * p) * Real.log r = bscKL p := (bscKL_def p).symm
    calc (Real.log (1 / δ) - Real.log 2) / bscKL p
      _ ≤ Real.log ((1 - δ) / δ) / bscKL p :=
          div_le_div_of_nonneg_right hlog_half hkl_pos.le
      _ = (Real.log ((1 - δ) / δ) / Real.log r) / (1 - 2 * p) := by
          rw [div_div, ← hkl_eq, mul_comm (1 - 2 * p)]
      _ ≤ (K : ℝ) / (1 - 2 * p) := div_le_div_of_nonneg_right hK_ge h12.le
  have h12δ_nn : 0 ≤ 1 - 2 * δ := by linarith
  have hK_nn : 0 ≤ (K : ℝ) / (1 - 2 * p) := by positivity
  calc (1 - 2 * δ) * ((Real.log (1 / δ) - Real.log 2) / bscKL p)
    _ ≤ (1 - 2 * δ) * ((K : ℝ) / (1 - 2 * p)) :=
        mul_le_mul_of_nonneg_left hK_div_ge h12δ_nn
    _ = ((K : ℝ) / (1 - 2 * p)) * (1 - 2 * δ) := mul_comm _ _
    _ ≤ (K : ℝ) / (1 - 2 * p) * ((r ^ K - 1) / (r ^ K + 1)) :=
        mul_le_mul_of_nonneg_left hfrac_ge hK_nn

theorem tendsto_log_one_div_atTop_or {δ : ℕ → ℝ} (hδ0 : ∀ k, 0 < δ k)
    (hδ_lim : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun k ↦ Real.log (1 / δ k)) atTop atTop := by
  have hpos : Tendsto δ atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within δ hδ_lim
      (Eventually.of_forall fun k ↦ hδ0 k)
  have hinv : Tendsto (fun k ↦ (δ k)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp hpos
  have heq : (fun k ↦ Real.log (1 / δ k)) = fun k ↦ Real.log (δ k)⁻¹ := by
    ext k; rw [one_div]
  rw [heq]
  exact Real.tendsto_log_atTop.comp hinv

/-- **Lemma 3.4 & Theorem 2.2 Relative Excess Vanishing (`\label{lemma:number-queries-or}`,
`\label{thm:or-upper}`)**: for fixed $p \in (0, 1/2)$ and any sequence $\delta : \mathbb{N} \to
\mathbb{R}$ with $\delta_n \in (0, 1/2)$ and $\delta_n \to 0$,
$$\lim_{n \to \infty}
  \frac{\mathrm{noisyOrExpectedQueriesBound}(n, \delta_n, p) -
          n \log(1/\delta_n) / D_{\mathsf{KL}}(p \| 1-p)}
       {n \log(1/\delta_n) / D_{\mathsf{KL}}(p \| 1-p)} = 0.$$ -/
theorem noisyOr_upper_bound_asymptotic_excess {p : ℝ} {δ : ℕ → ℝ}
    (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (hδ0 : ∀ n, 0 < δ n) (hδ12 : ∀ n, δ n < 1 / 2)
    (hδ_lim : Tendsto δ atTop (nhds 0)) :
    Tendsto
      (fun n : ℕ ↦
        (noisyOrExpectedQueriesBound n (δ n) p -
            (n : ℝ) * Real.log (1 / δ n) / bscKL p) /
          ((n : ℝ) * Real.log (1 / δ n) / bscKL p))
      atTop (nhds 0) := by
  have hδ1 : ∀ n, δ n < 1 := fun n ↦ (hδ12 n).trans (by norm_num)
  have hlog_top := tendsto_log_one_div_atTop_or hδ0 hδ_lim
  have hcut := tendsto_noisyOrStage1Cutoff_div_zero hδ0 hδ1 hδ_lim
  have hkl_pos : 0 < bscKL p := bscKL_pos hp0 hp12
  have h12_pos : 0 < 1 - 2 * p := by linarith
  have hent_pos : 0 < 1 - Real.binEntropy p := one_sub_binEntropy_pos p
  have hinv_log : Tendsto (fun n ↦ (Real.log (1 / δ n))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hlog_top
  let low : ℕ → ℝ := fun n ↦
    (1 - 2 * δ n) * (1 - Real.log 2 * (Real.log (1 / δ n))⁻¹) - 1
  let high : ℕ → ℝ := fun n ↦
    (bscKL p / (1 - 2 * p)) * (Real.log (1 / δ n))⁻¹ +
      tournamentConst * (noisyOrStage1Cutoff n (δ n) / (n : ℝ)) *
        ((bscKL p / (1 - Real.binEntropy p)) * (Real.log (1 / δ n))⁻¹ + 1)
  have hlow_lim : Tendsto low atTop (nhds 0) := by
    dsimp only [low]
    have h1 : Tendsto (fun n ↦ 1 - 2 * δ n) atTop (nhds (1 - 2 * 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub (hδ_lim.const_mul 2)
    have h2 : Tendsto (fun n ↦ 1 - Real.log 2 * (Real.log (1 / δ n))⁻¹) atTop
        (nhds (1 - Real.log 2 * 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub (hinv_log.const_mul (Real.log 2))
    simpa using (h1.mul h2).sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hhigh_lim : Tendsto high atTop (nhds 0) := by
    dsimp only [high]
    have h1 : Tendsto (fun n ↦ (bscKL p / (1 - 2 * p)) * (Real.log (1 / δ n))⁻¹)
        atTop (nhds 0) := by
      simpa using hinv_log.const_mul (bscKL p / (1 - 2 * p))
    have h2 : Tendsto
        (fun n ↦ (bscKL p / (1 - Real.binEntropy p)) * (Real.log (1 / δ n))⁻¹ + 1)
        atTop (nhds (0 + 1)) := by
      have h2a : Tendsto (fun n ↦ (bscKL p / (1 - Real.binEntropy p)) * (Real.log (1 / δ n))⁻¹)
          atTop (nhds 0) := by
        simpa using hinv_log.const_mul (bscKL p / (1 - Real.binEntropy p))
      exact h2a.add (tendsto_const_nhds (x := (1 : ℝ)))
    have h3 : Tendsto
        (fun n ↦ tournamentConst * (noisyOrStage1Cutoff n (δ n) / (n : ℝ)) *
          ((bscKL p / (1 - Real.binEntropy p)) * (Real.log (1 / δ n))⁻¹ + 1))
        atTop (nhds (tournamentConst * 0 * (0 + 1))) :=
      (hcut.const_mul tournamentConst).mul h2
    simpa using h1.add h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, hlog_top.eventually_gt_atTop 0] with n hn hlog_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsw := (checkBitExpectedQueries_sandwich (hδ0 n) (hδ12 n) hp0 hp12).1
    have hcut_nn : 0 ≤ noisyOrStage1Cutoff n (δ n) :=
      noisyOrStage1Cutoff_nonneg n (hδ0 n).le (hδ1 n).le
    have htour_nn :
        0 ≤ tournamentConst *
          (noisyOrStage1Cutoff n (δ n) / (1 - Real.binEntropy p) +
            noisyOrStage1Cutoff n (δ n) * Real.log (1 / δ n) / bscKL p) := by
      have := tournamentConst_pos
      positivity
    have hnum_ge :
        (n : ℝ) * ((1 - 2 * δ n) * ((Real.log (1 / δ n) - Real.log 2) / bscKL p)) -
          (n : ℝ) * Real.log (1 / δ n) / bscKL p ≤
        noisyOrExpectedQueriesBound n (δ n) p - (n : ℝ) * Real.log (1 / δ n) / bscKL p := by
      unfold noisyOrExpectedQueriesBound
      have hmul := mul_le_mul_of_nonneg_left hsw hn_pos.le
      linarith
    have hden_pos : 0 < (n : ℝ) * Real.log (1 / δ n) / bscKL p := by positivity
    have hdiv := div_le_div_of_nonneg_right hnum_ge hden_pos.le
    have hsim :
        ((n : ℝ) * ((1 - 2 * δ n) * ((Real.log (1 / δ n) - Real.log 2) / bscKL p)) -
            (n : ℝ) * Real.log (1 / δ n) / bscKL p) /
          ((n : ℝ) * Real.log (1 / δ n) / bscKL p) = low n := by
      dsimp only [low]
      field_simp [hn_pos.ne', hkl_pos.ne', hlog_pos.ne']
    rwa [hsim] at hdiv
  · filter_upwards [eventually_ge_atTop 1, hlog_top.eventually_gt_atTop 0] with n hn hlog_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hub := noisyOrExpectedQueriesBound_le n (hδ0 n) (hδ12 n) hp0 hp12
    have hden_pos : 0 < (n : ℝ) * Real.log (1 / δ n) / bscKL p := by positivity
    have hsub :
        noisyOrExpectedQueriesBound n (δ n) p - (n : ℝ) * Real.log (1 / δ n) / bscKL p ≤
          (n : ℝ) / (1 - 2 * p) +
            tournamentConst *
              (noisyOrStage1Cutoff n (δ n) / (1 - Real.binEntropy p) +
                noisyOrStage1Cutoff n (δ n) * Real.log (1 / δ n) / bscKL p) := by linarith
    have hdiv := div_le_div_of_nonneg_right hsub hden_pos.le
    have hsim :
        ((n : ℝ) / (1 - 2 * p) +
            tournamentConst *
              (noisyOrStage1Cutoff n (δ n) / (1 - Real.binEntropy p) +
                noisyOrStage1Cutoff n (δ n) * Real.log (1 / δ n) / bscKL p)) /
          ((n : ℝ) * Real.log (1 / δ n) / bscKL p) = high n := by
      dsimp only [high]
      field_simp [hn_pos.ne', hkl_pos.ne', hlog_pos.ne', h12_pos.ne', hent_pos.ne']
    rwa [hsim] at hdiv

/-- **Lemma 3.4 & Theorem 2.2 Asymptotic $(1 + o(1))$ Ratio (`\label{lemma:number-queries-or}`,
`\label{thm:or-upper}`)**: for fixed $p \in (0, 1/2)$ and any sequence $\delta : \mathbb{N} \to
\mathbb{R}$ with $\delta_n \in (0, 1/2)$ and $\delta_n \to 0$,
$$\lim_{n \to \infty}
  \frac{\mathrm{noisyOrExpectedQueriesBound}(n, \delta_n, p)}
       {n \log(1/\delta_n) / D_{\mathsf{KL}}(p \| 1-p)} = 1.$$ -/
theorem noisyOr_upper_bound_asymptotic_ratio {p : ℝ} {δ : ℕ → ℝ}
    (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (hδ0 : ∀ n, 0 < δ n) (hδ12 : ∀ n, δ n < 1 / 2)
    (hδ_lim : Tendsto δ atTop (nhds 0)) :
    Tendsto
      (fun n : ℕ ↦
        noisyOrExpectedQueriesBound n (δ n) p /
          ((n : ℝ) * Real.log (1 / δ n) / bscKL p))
      atTop (nhds 1) := by
  have hex := noisyOr_upper_bound_asymptotic_excess hp0 hp12 hδ0 hδ12 hδ_lim
  have hlog_top := tendsto_log_one_div_atTop_or hδ0 hδ_lim
  have hkl_pos : 0 < bscKL p := bscKL_pos hp0 hp12
  have hadd : Tendsto
      (fun n : ℕ ↦
        (noisyOrExpectedQueriesBound n (δ n) p -
            (n : ℝ) * Real.log (1 / δ n) / bscKL p) /
          ((n : ℝ) * Real.log (1 / δ n) / bscKL p) + 1)
      atTop (nhds (0 + 1)) := hex.add (tendsto_const_nhds (x := (1 : ℝ)))
  rw [zero_add] at hadd
  refine hadd.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hlog_top.eventually_gt_atTop 0] with n hn hlog_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hden_ne : (n : ℝ) * Real.log (1 / δ n) / bscKL p ≠ 0 := by positivity
  rw [sub_div, div_self hden_ne, sub_add_cancel]

/-- Repaired expected query complexity upper bound for `\textsc{NoisyOR}` (`noisyOrRepairedSeq`,
where Stage 2 uses `tournamentOrRescaledSeq` with tolerance `δ/2`, adding a factor of `2` on the
Stage 2 `o(n log(1/δ))` term). -/
noncomputable def noisyOrRepairedExpectedQueriesBound (n : ℕ) (δ p : ℝ) : ℝ :=
  (n : ℝ) * checkBitExpectedQueries δ p +
    2 * tournamentConst *
      (noisyOrStage1Cutoff n δ / (1 - Real.binEntropy p) +
        noisyOrStage1Cutoff n δ * Real.log (1 / δ) / bscKL p)

/-- Definitional unfolding of `noisyOrRepairedExpectedQueriesBound`. -/
theorem noisyOrRepairedExpectedQueriesBound_def (n : ℕ) (δ p : ℝ) :
    noisyOrRepairedExpectedQueriesBound n δ p =
      (n : ℝ) * checkBitExpectedQueries δ p +
        2 * tournamentConst *
          (noisyOrStage1Cutoff n δ / (1 - Real.binEntropy p) +
            noisyOrStage1Cutoff n δ * Real.log (1 / δ) / bscKL p) := by
  unfold noisyOrRepairedExpectedQueriesBound; rfl

/-- Asymptotic $(1 + o(1))$ ratio for `noisyOrRepairedExpectedQueriesBound` when $\delta_n \to 0^+$
and $p \in (0, 1/2)$ is fixed. -/
theorem noisyOrRepaired_upper_bound_asymptotic_ratio {p : ℝ} {δ : ℕ → ℝ}
    (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (hδ0 : ∀ n, 0 < δ n) (hδ12 : ∀ n, δ n < 1 / 2)
    (hδ_lim : Tendsto δ atTop (nhds 0)) :
    Tendsto
      (fun n : ℕ ↦
        noisyOrRepairedExpectedQueriesBound n (δ n) p /
          ((n : ℝ) * Real.log (1 / δ n) / bscKL p))
      atTop (nhds 1) := by
  have hδ1 : ∀ n, δ n < 1 := fun n ↦ (hδ12 n).trans (by norm_num)
  have hlog_top := tendsto_log_one_div_atTop_or hδ0 hδ_lim
  have hcut := tendsto_noisyOrStage1Cutoff_div_zero hδ0 hδ1 hδ_lim
  have hkl_pos : 0 < bscKL p := bscKL_pos hp0 hp12
  have h12_pos : 0 < 1 - 2 * p := by linarith
  have hent_pos : 0 < 1 - Real.binEntropy p := one_sub_binEntropy_pos p
  have hinv_log : Tendsto (fun n ↦ (Real.log (1 / δ n))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hlog_top
  have hbase := noisyOr_upper_bound_asymptotic_ratio hp0 hp12 hδ0 hδ12 hδ_lim
  let extra : ℕ → ℝ := fun n ↦
    tournamentConst * (noisyOrStage1Cutoff n (δ n) / (n : ℝ)) *
      ((bscKL p / (1 - Real.binEntropy p)) * (Real.log (1 / δ n))⁻¹ + 1)
  have hextra_lim : Tendsto extra atTop (nhds 0) := by
    dsimp only [extra]
    have h2 : Tendsto
        (fun n ↦ (bscKL p / (1 - Real.binEntropy p)) * (Real.log (1 / δ n))⁻¹ + 1)
        atTop (nhds 1) := by
      simpa using (hinv_log.const_mul (bscKL p / (1 - Real.binEntropy p))).add
        (tendsto_const_nhds (x := (1 : ℝ)))
    simpa using (hcut.const_mul tournamentConst).mul h2
  have hsum : Tendsto
      (fun n : ℕ ↦
        noisyOrExpectedQueriesBound n (δ n) p /
            ((n : ℝ) * Real.log (1 / δ n) / bscKL p) + extra n)
      atTop (nhds 1) := by simpa using hbase.add hextra_lim
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hlog_top.eventually_gt_atTop 0] with n hn hlog_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  dsimp only [extra]
  unfold noisyOrRepairedExpectedQueriesBound noisyOrExpectedQueriesBound
  field_simp [hn_pos.ne', hkl_pos.ne', hlog_pos.ne', hent_pos.ne']
  ring


end Papers.arxiv_2309_03986
