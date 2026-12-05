module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-fu Chou, "Early-Stopped Technique for
   BCH Decoding Algorithm Under Tolerant Fault Probability", arXiv:2306.08533 (v1),
   https://arxiv.org/abs/2306.08533. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_08533/README.md.
-/

public import PaperLib.InformationTheory.ChannelCoding.BinarySymmetric

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Binomial-Tail and Relative-Entropy Fault-Probability Approximations

This module formalizes the binomial-tail and base-2 relative-entropy approximations for
undetected error and early-stop decoding malfunction probabilities over a memoryless binary
symmetric channel $\mathrm{BSC}(\varepsilon)$ from Section 2.2 (Equations (2)–(6)) of Hong-fu
Chou, *Early-Stopped Technique for BCH Decoding Algorithm Under Tolerant Fault Probability*
(`arXiv:2306.08533v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_08533.undetectedErrorBinomialApprox`,
  `Papers.arxiv_2306_08533.undetectedErrorBinomialApprox_nonneg`,
  `Papers.arxiv_2306_08533.undetectedErrorBinomialApprox_pos`,
  `Papers.arxiv_2306_08533.undetectedErrorBinomialApprox_le`: Equation (2) binomial-tail
  approximation of the undetected error probability, with nonnegativity, strict positivity, and
  upper bound.
* `Papers.arxiv_2306_08533.condErrorPatternProbApprox`,
  `Papers.arxiv_2306_08533.condErrorPatternProbApprox_two_mul_add_one`,
  `Papers.arxiv_2306_08533.condErrorPatternProbApprox_antitone`,
  `Papers.arxiv_2306_08533.malfunctionBinomialApprox`,
  `Papers.arxiv_2306_08533.malfunctionBinomialApprox_eq_sub`,
  `Papers.arxiv_2306_08533.malfunctionBinomialApprox_eq_sub_undetectedErrorBinomialApprox`,
  `Papers.arxiv_2306_08533.malfunctionBinomialApprox_nonneg`: Equations (3)–(4) conditional
  error-pattern tail probability and binomial-tail early-stop malfunction approximation.
* `Papers.arxiv_2306_08533.relEntropyRate`,
  `Papers.arxiv_2306_08533.malfunctionLambda1`,
  `Papers.arxiv_2306_08533.malfunctionLambda2`,
  `Papers.arxiv_2306_08533.malfunctionKLApprox`: Equations (5)–(6) base-2 Kullback--Leibler
  divergence rate and exponential malfunction approximation.
* `Papers.arxiv_2306_08533.relEntropyRate_eq_bregman_deriv`,
  `Papers.arxiv_2306_08533.relEntropyRate_eq_bregman_deriv_hasDerivAt`,
  `Papers.arxiv_2306_08533.relEntropyRate_missing_deriv_counterexample`,
  `Papers.arxiv_2306_08533.malfunctionBinomialApprox_posSum_le_klApprox`: exact Bregman
  derivative representation of `relEntropyRate`, counterexample for the omitted derivative in
  Equation (6), and Chernoff--Sanov domination of the binomial sum by `malfunctionKLApprox`.

## Source correspondence

Formalizes Equations (2)–(6) of `esbm010821.tex`
(`arXiv:2306.08533v1`), Section 2.2 (lines 116–138).

## Formalization Notes

* **Omitted derivative in the Bregman representation of $E(\lambda, \varepsilon)$ in Eq. (6)**
  (`esbm010821.tex`, line 136): Line 136 prints
  $E(\lambda, \varepsilon) = H(\varepsilon) + (\lambda - \varepsilon)H(\varepsilon) - H(\lambda)$
  instead of $H_2(\varepsilon) + (\lambda - \varepsilon)H_2'(\varepsilon) - H_2(\lambda)$
  with $H_2'(\varepsilon) = \log_2((1 - \varepsilon)/\varepsilon)$
  (`relEntropyRate_eq_bregman_deriv`, `relEntropyRate_eq_bregman_deriv_hasDerivAt`), falsified at
  $(\lambda, \varepsilon) = (1/2, 1/4)$ by `relEntropyRate_missing_deriv_counterexample`.
-/

public section

namespace Papers.arxiv_2306_08533

open scoped BigOperators
open Finset Real

/-! ### 1. Binomial-Tail and Relative-Entropy Fault-Probability Approximations -/

section Definitions

/-- Binomial-tail approximation of the undetected error probability of a binary code of block
length `n`, redundancy `m * t`, and error-correction capability `t` over a binary symmetric
channel with crossover probability `ε`. -/
noncomputable def undetectedErrorBinomialApprox (n m t : ℕ) (ε : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(m * t : ℤ)) * (∑ s ∈ Finset.range (t + 1), (n.choose s : ℝ)) *
    InformationTheory.bscTailProb n ε (t + 1)

/-- Definitional expansion of `undetectedErrorBinomialApprox`. -/
theorem undetectedErrorBinomialApprox_def (n m t : ℕ) (ε : ℝ) :
    undetectedErrorBinomialApprox n m t ε =
      (2 : ℝ) ^ (-(m * t : ℤ)) * (∑ s ∈ Finset.range (t + 1), (n.choose s : ℝ)) *
        InformationTheory.bscTailProb n ε (t + 1) := by
  rfl

/-- Evaluation of `undetectedErrorBinomialApprox` at `m = 0`. -/
@[simp, grind =]
theorem undetectedErrorBinomialApprox_zero_m (n t : ℕ) (ε : ℝ) :
    undetectedErrorBinomialApprox n 0 t ε =
      (∑ s ∈ Finset.range (t + 1), (n.choose s : ℝ)) *
        InformationTheory.bscTailProb n ε (t + 1) := by
  simp [undetectedErrorBinomialApprox_def]

/-- Evaluation of `undetectedErrorBinomialApprox` at `t = 0`. -/
@[simp, grind =]
theorem undetectedErrorBinomialApprox_zero_t (n m : ℕ) (ε : ℝ) :
    undetectedErrorBinomialApprox n m 0 ε = InformationTheory.bscTailProb n ε 1 := by
  simp [undetectedErrorBinomialApprox_def]

/-- Conditional error-pattern tail probability `T_BSC(n, ε; (d' + 2) / 2)` for a code of
minimum Hamming distance `d'` over a binary symmetric channel with crossover probability `ε`. -/
noncomputable def condErrorPatternProbApprox (n d' : ℕ) (ε : ℝ) : ℝ :=
  InformationTheory.bscTailProb n ε ((d' + 2) / 2)

/-- Definitional expansion of `condErrorPatternProbApprox`. -/
theorem condErrorPatternProbApprox_def (n d' : ℕ) (ε : ℝ) :
    condErrorPatternProbApprox n d' ε = InformationTheory.bscTailProb n ε ((d' + 2) / 2) := by
  rfl

/-- Evaluation of `condErrorPatternProbApprox` at `d' = 0`. -/
@[simp, grind =]
theorem condErrorPatternProbApprox_zero (n : ℕ) (ε : ℝ) :
    condErrorPatternProbApprox n 0 ε = InformationTheory.bscTailProb n ε 1 := by
  rw [condErrorPatternProbApprox_def]

/-- At odd minimum distance `d' = 2 * t + 1`, `condErrorPatternProbApprox` reduces to
`InformationTheory.bscTailProb n ε (t + 1)`. -/
@[simp, grind =]
theorem condErrorPatternProbApprox_two_mul_add_one (n t : ℕ) (ε : ℝ) :
    condErrorPatternProbApprox n (2 * t + 1) ε = InformationTheory.bscTailProb n ε (t + 1) := by
  rw [condErrorPatternProbApprox_def, show (2 * t + 1 + 2) / 2 = t + 1 by omega]

/-- Antitonicity of `condErrorPatternProbApprox n d' ε` in `d'` when `0 ≤ ε ≤ 1`. -/
theorem condErrorPatternProbApprox_antitone {n : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Antitone (fun d' ↦ condErrorPatternProbApprox n d' ε) := by
  intro d₁ d₂ hd
  dsimp only
  rw [condErrorPatternProbApprox_def, condErrorPatternProbApprox_def]
  exact InformationTheory.bscTailProb_antitone hε0 hε1 (Nat.div_le_div_right (by omega))

/-- Binomial-tail approximation of the early-stopped decoding malfunction probability for block
length `n`, redundancy `m * t`, correction capability `t`, consecutive-zero threshold `κ`,
summation upper limit `sMax`, and BSC crossover probability `ε`. -/
noncomputable def malfunctionBinomialApprox (n m t κ sMax : ℕ) (ε : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(m * t : ℤ)) *
    ∑ s ∈ Finset.range (sMax + 1),
      (n.choose s : ℝ) *
        (condErrorPatternProbApprox n (s + κ) ε - InformationTheory.bscTailProb n ε (t + 1))

/-- Definitional expansion of `malfunctionBinomialApprox`. -/
theorem malfunctionBinomialApprox_def (n m t κ sMax : ℕ) (ε : ℝ) :
    malfunctionBinomialApprox n m t κ sMax ε =
      (2 : ℝ) ^ (-(m * t : ℤ)) *
        ∑ s ∈ Finset.range (sMax + 1),
          (n.choose s : ℝ) *
            (condErrorPatternProbApprox n (s + κ) ε -
              InformationTheory.bscTailProb n ε (t + 1)) := by
  rfl

/-- Evaluation of `malfunctionBinomialApprox` at `sMax = 0`. -/
@[simp, grind =]
theorem malfunctionBinomialApprox_zero_sMax (n m t κ : ℕ) (ε : ℝ) :
    malfunctionBinomialApprox n m t κ 0 ε =
      (2 : ℝ) ^ (-(m * t : ℤ)) *
        (condErrorPatternProbApprox n κ ε - InformationTheory.bscTailProb n ε (t + 1)) := by
  simp [malfunctionBinomialApprox_def]

/-- Base-2 binary Kullback--Leibler divergence rate `E(lam, ε) = D_2(lam ‖ ε)`. -/
noncomputable def relEntropyRate (lam ε : ℝ) : ℝ :=
  InformationTheory.binKL2 lam ε

/-- Definitional expansion of `relEntropyRate`. -/
theorem relEntropyRate_def (lam ε : ℝ) :
    relEntropyRate lam ε = InformationTheory.binKL2 lam ε := by
  rfl

/-- Diagonal vanishing of `relEntropyRate`. -/
@[simp, grind =]
theorem relEntropyRate_self (ε : ℝ) : relEntropyRate ε ε = 0 := by
  simp [relEntropyRate_def]

/-- Evaluation of `relEntropyRate` at `lam = 0`. -/
@[simp, grind =]
theorem relEntropyRate_zero_left (ε : ℝ) :
    relEntropyRate 0 ε = -Real.logb 2 (1 - ε) := by
  simp [relEntropyRate_def]

/-- Evaluation of `relEntropyRate` at `lam = 1`. -/
@[simp, grind =]
theorem relEntropyRate_one_left (ε : ℝ) : relEntropyRate 1 ε = -Real.logb 2 ε := by
  simp [relEntropyRate_def]

/-- Explicit base-2 logarithm expansion of `relEntropyRate`. -/
theorem relEntropyRate_eq_logb (lam ε : ℝ) :
    relEntropyRate lam ε =
      lam * Real.logb 2 (lam / ε) + (1 - lam) * Real.logb 2 ((1 - lam) / (1 - ε)) := by
  rw [relEntropyRate_def, InformationTheory.binKL2_eq_logb]

/-- First relative-entropy rate argument `λ₁ = (s + κ + 1) / (2 * n)` in the KL malfunction
approximation. -/
noncomputable def malfunctionLambda1 (n s κ : ℕ) : ℝ :=
  ((s + κ + 1 : ℕ) : ℝ) / (2 * (n : ℝ))

/-- Definitional expansion of `malfunctionLambda1`. -/
theorem malfunctionLambda1_def (n s κ : ℕ) :
    malfunctionLambda1 n s κ = ((s + κ + 1 : ℕ) : ℝ) / (2 * (n : ℝ)) := by
  rfl

/-- Evaluation of `malfunctionLambda1` at `s = 0`. -/
@[simp, grind =]
theorem malfunctionLambda1_zero_s (n κ : ℕ) :
    malfunctionLambda1 n 0 κ = ((κ + 1 : ℕ) : ℝ) / (2 * (n : ℝ)) := by
  simp [malfunctionLambda1_def]

/-- Second relative-entropy rate argument `λ₂ = (t + 1) / n` in the KL malfunction
approximation. -/
noncomputable def malfunctionLambda2 (n t : ℕ) : ℝ :=
  ((t + 1 : ℕ) : ℝ) / (n : ℝ)

/-- Definitional expansion of `malfunctionLambda2`. -/
theorem malfunctionLambda2_def (n t : ℕ) :
    malfunctionLambda2 n t = ((t + 1 : ℕ) : ℝ) / (n : ℝ) := by
  rfl

/-- Evaluation of `malfunctionLambda2` at `t = 0`. -/
@[simp, grind =]
theorem malfunctionLambda2_zero_t (n : ℕ) : malfunctionLambda2 n 0 = 1 / (n : ℝ) := by
  simp [malfunctionLambda2_def]

/-- Base-2 relative-entropy exponential approximation of the early-stopped decoding malfunction
probability for block length `n`, redundancy `m * t`, correction capability `t`,
consecutive-zero threshold `κ`, summation upper limit `sMax`, and BSC crossover probability
`ε`. -/
@[irreducible]
noncomputable def malfunctionKLApprox (n m t κ sMax : ℕ) (ε : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(m * t : ℤ)) *
    ∑ s ∈ Finset.range (sMax + 1),
      (n.choose s : ℝ) *
        ((2 : ℝ) ^ (-(n : ℝ) * relEntropyRate (malfunctionLambda1 n s κ) ε) -
          (2 : ℝ) ^ (-(n : ℝ) * relEntropyRate (malfunctionLambda2 n t) ε))

/-- Definitional expansion of `malfunctionKLApprox`. -/
theorem malfunctionKLApprox_def (n m t κ sMax : ℕ) (ε : ℝ) :
    malfunctionKLApprox n m t κ sMax ε =
      (2 : ℝ) ^ (-(m * t : ℤ)) *
        ∑ s ∈ Finset.range (sMax + 1),
          (n.choose s : ℝ) *
            ((2 : ℝ) ^ (-(n : ℝ) * relEntropyRate (malfunctionLambda1 n s κ) ε) -
              (2 : ℝ) ^ (-(n : ℝ) * relEntropyRate (malfunctionLambda2 n t) ε)) := by
  unfold malfunctionKLApprox
  rfl

/-- Evaluation of `malfunctionKLApprox` at `sMax = 0`. -/
@[simp, grind =]
theorem malfunctionKLApprox_zero_sMax (n m t κ : ℕ) (ε : ℝ) :
    malfunctionKLApprox n m t κ 0 ε =
      (2 : ℝ) ^ (-(m * t : ℤ)) *
        ((2 : ℝ) ^ (-(n : ℝ) * relEntropyRate (malfunctionLambda1 n 0 κ) ε) -
          (2 : ℝ) ^ (-(n : ℝ) * relEntropyRate (malfunctionLambda2 n t) ε)) := by
  simp [malfunctionKLApprox_def]

end Definitions

/-! ### 2. Bregman Derivative Identity, Positivity, and Chernoff--KL Domination -/

section IdentitiesAndBounds

/-- Exact Bregman-divergence representation of `relEntropyRate`:
`relEntropyRate lam ε = binEntropy2 ε + (lam - ε) * logb 2 ((1 - ε) / ε) - binEntropy2 lam`. -/
theorem relEntropyRate_eq_bregman_deriv {lam ε : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    relEntropyRate lam ε =
      InformationTheory.binEntropy2 ε +
        (lam - ε) * Real.logb 2 ((1 - ε) / ε) - InformationTheory.binEntropy2 lam := by
  have h1lam : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam1.ne'
  have h1ε : 1 - ε ≠ 0 := sub_ne_zero.mpr hε1.ne'
  rw [relEntropyRate_eq_logb, InformationTheory.binEntropy2_eq_logb,
    InformationTheory.binEntropy2_eq_logb]
  simp_rw [Real.logb]
  rw [Real.log_div hlam0.ne' hε0.ne', Real.log_div h1lam h1ε, Real.log_div h1ε hε0.ne']
  ring

/-- Bregman-divergence representation of `relEntropyRate` written directly with the analytic
derivative `deriv InformationTheory.binEntropy2 ε`. -/
theorem relEntropyRate_eq_bregman_deriv_hasDerivAt {lam ε : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    relEntropyRate lam ε =
      InformationTheory.binEntropy2 ε +
        (lam - ε) * deriv InformationTheory.binEntropy2 ε -
          InformationTheory.binEntropy2 lam := by
  rw [(InformationTheory.hasDerivAt_binEntropy2 hε0.ne' hε1.ne).deriv]
  exact relEntropyRate_eq_bregman_deriv hlam0 hlam1 hε0 hε1

/-- Counterexample showing that omitting the derivative on `H₂(ε)` in the Bregman identity fails
at `lam = 1 / 2`, `ε = 1 / 4`. -/
theorem relEntropyRate_missing_deriv_counterexample :
    InformationTheory.binEntropy2 (1 / 4) +
      (1 / 2 - 1 / 4) * InformationTheory.binEntropy2 (1 / 4) -
      InformationTheory.binEntropy2 (1 / 2) ≠ relEntropyRate (1 / 2) (1 / 4) := by
  rw [relEntropyRate_eq_bregman_deriv (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  intro h
  have hlog : InformationTheory.binEntropy2 (1 / 4) = Real.logb 2 3 := by
    have h1 : (1 - (1 / 4 : ℝ)) / (1 / 4 : ℝ) = 3 := by norm_num
    rw [h1] at h
    linarith
  rw [InformationTheory.binEntropy2_eq_logb] at hlog
  have h14 : (1 - (1 / 4 : ℝ)) = 3 / 4 := by norm_num
  rw [h14, Real.logb, Real.logb, Real.log_div (by norm_num) (by norm_num),
    Real.log_div (by norm_num) (by norm_num), Real.log_one] at hlog
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [hlog4] at hlog
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h78 : ((7 : ℕ) : ℝ) * Real.log 3 = ((8 : ℕ) : ℝ) * Real.log 2 := by
    rw [Real.logb] at hlog
    field_simp [hlog2] at hlog
    norm_num at hlog ⊢
    linarith
  rw [← Real.log_pow, ← Real.log_pow] at h78
  have hpow : (3 : ℝ) ^ 7 = (2 : ℝ) ^ 8 :=
    Real.log_injOn_pos (by norm_num) (by norm_num) h78
  norm_num at hpow

private lemma bscTailProb_pos_of_le {n k : ℕ} {ε : ℝ}
    (hkn : k ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    0 < InformationTheory.bscTailProb n ε k := by
  rw [InformationTheory.bscTailProb_def]
  rcases eq_or_lt_of_le hε1 with rfl | hε1_lt
  · refine Finset.sum_pos' (fun h _ ↦ InformationTheory.bscShellProb_nonneg (by norm_num) le_rfl h)
      ⟨n, Finset.mem_Icc.mpr ⟨hkn, le_rfl⟩, ?_⟩
    simp
  · refine Finset.sum_pos'
      (fun h _ ↦ InformationTheory.bscShellProb_nonneg hε0.le hε1 h)
      ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, hkn⟩, ?_⟩
    rw [InformationTheory.bscShellProb_def]
    have hch : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
    have h1ε : 0 < 1 - ε := sub_pos.mpr hε1_lt
    positivity

/-- Nonnegativity of `undetectedErrorBinomialApprox n m t ε` when `0 ≤ ε ≤ 1`. -/
theorem undetectedErrorBinomialApprox_nonneg {n m t : ℕ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    0 ≤ undetectedErrorBinomialApprox n m t ε := by
  rw [undetectedErrorBinomialApprox_def]
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(m * t : ℤ)) := zpow_nonneg (by norm_num) _
  have hsum : (0 : ℝ) ≤ ∑ s ∈ Finset.range (t + 1), (n.choose s : ℝ) :=
    Finset.sum_nonneg fun s _ ↦ Nat.cast_nonneg _
  have htail : 0 ≤ InformationTheory.bscTailProb n ε (t + 1) :=
    InformationTheory.bscTailProb_nonneg hε0 hε1 (t + 1)
  positivity

/-- Strict positivity of `undetectedErrorBinomialApprox n m t ε` when `t + 1 ≤ n` and
`0 < ε ≤ 1`. -/
theorem undetectedErrorBinomialApprox_pos {n m t : ℕ} {ε : ℝ}
    (htn : t + 1 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    0 < undetectedErrorBinomialApprox n m t ε := by
  rw [undetectedErrorBinomialApprox_def]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(m * t : ℤ)) := zpow_pos (by norm_num) _
  have hsum : (0 : ℝ) < ∑ s ∈ Finset.range (t + 1), (n.choose s : ℝ) :=
    Finset.sum_pos' (fun s _ ↦ Nat.cast_nonneg _)
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos t), by simp⟩
  have htail : 0 < InformationTheory.bscTailProb n ε (t + 1) :=
    bscTailProb_pos_of_le htn hε0 hε1
  positivity

/-- Upper bound on `undetectedErrorBinomialApprox n m t ε` by
`2 ^ (-(m * t : ℤ)) * ∑ s ≤ t, binom n s` when `0 ≤ ε ≤ 1`. -/
theorem undetectedErrorBinomialApprox_le {n m t : ℕ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    undetectedErrorBinomialApprox n m t ε ≤
      (2 : ℝ) ^ (-(m * t : ℤ)) * ∑ s ∈ Finset.range (t + 1), (n.choose s : ℝ) := by
  rw [undetectedErrorBinomialApprox_def]
  have hpre : 0 ≤ (2 : ℝ) ^ (-(m * t : ℤ)) * ∑ s ∈ Finset.range (t + 1), (n.choose s : ℝ) := by
    positivity
  exact mul_le_of_le_one_right hpre (InformationTheory.bscTailProb_le_one hε0 hε1 (t + 1))

/-- Difference form of `malfunctionBinomialApprox` separating the two binomial-tail sums. -/
theorem malfunctionBinomialApprox_eq_sub (n m t κ sMax : ℕ) (ε : ℝ) :
    malfunctionBinomialApprox n m t κ sMax ε =
      (2 : ℝ) ^ (-(m * t : ℤ)) *
        (∑ s ∈ Finset.range (sMax + 1),
          (n.choose s : ℝ) * condErrorPatternProbApprox n (s + κ) ε) -
        (2 : ℝ) ^ (-(m * t : ℤ)) *
          (∑ s ∈ Finset.range (sMax + 1), (n.choose s : ℝ)) *
            InformationTheory.bscTailProb n ε (t + 1) := by
  rw [malfunctionBinomialApprox_def]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- At `sMax = t`, the subtracted term of `malfunctionBinomialApprox` equals
`undetectedErrorBinomialApprox n m t ε`. -/
theorem malfunctionBinomialApprox_eq_sub_undetectedErrorBinomialApprox
    (n m t κ : ℕ) (ε : ℝ) :
    malfunctionBinomialApprox n m t κ t ε =
      (2 : ℝ) ^ (-(m * t : ℤ)) *
        (∑ s ∈ Finset.range (t + 1),
          (n.choose s : ℝ) * condErrorPatternProbApprox n (s + κ) ε) -
        undetectedErrorBinomialApprox n m t ε := by
  rw [malfunctionBinomialApprox_eq_sub, undetectedErrorBinomialApprox_def]

/-- Nonnegativity of `malfunctionBinomialApprox n m t κ sMax ε` whenever `0 ≤ ε ≤ 1` and
`sMax + κ ≤ 2 * t`. -/
theorem malfunctionBinomialApprox_nonneg {n m t κ sMax : ℕ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hst : sMax + κ ≤ 2 * t) :
    0 ≤ malfunctionBinomialApprox n m t κ sMax ε := by
  rw [malfunctionBinomialApprox_def]
  refine mul_nonneg (zpow_nonneg (by norm_num) _) (Finset.sum_nonneg fun s hs ↦ ?_)
  have hs_le : s ≤ sMax := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have hle : s + κ ≤ 2 * t + 1 := by omega
  have hcond : InformationTheory.bscTailProb n ε (t + 1) ≤
      condErrorPatternProbApprox n (s + κ) ε := by
    rw [← condErrorPatternProbApprox_two_mul_add_one n t ε]
    exact condErrorPatternProbApprox_antitone hε0 hε1 hle
  exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hcond)

/-- Bounds `ε ≤ malfunctionLambda1 n s κ < 1` whenever `ε ≤ (κ + 1) / (2 * n)`, `s ≤ sMax`,
and `sMax + κ + 1 < 2 * n`. -/
theorem malfunctionLambda1_bounds {n s κ sMax : ℕ} {ε : ℝ}
    (hεκ : ε ≤ ((κ + 1 : ℕ) : ℝ) / (2 * (n : ℝ)))
    (hs : s ≤ sMax)
    (hsn : sMax + κ + 1 < 2 * n) :
    ε ≤ malfunctionLambda1 n s κ ∧ malfunctionLambda1 n s κ < 1 := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  rw [malfunctionLambda1_def]
  refine ⟨hεκ.trans ?_, ?_⟩
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hden.le
  · rw [div_lt_one hden]
    exact_mod_cast (by omega : s + κ + 1 < 2 * n)

/-- Strict inequality `malfunctionLambda1 n s κ < malfunctionLambda2 n t` whenever `0 < n` and
`s + κ + 1 < 2 * (t + 1)`. -/
theorem malfunctionLambda1_lt_lambda2 {n s κ t : ℕ}
    (hn : 0 < n) (hst : s + κ + 1 < 2 * (t + 1)) :
    malfunctionLambda1 n s κ < malfunctionLambda2 n t := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [malfunctionLambda1_def, malfunctionLambda2_def, div_lt_div_iff₀ (by positivity) hn0]
  calc
    ((s + κ + 1 : ℕ) : ℝ) * (n : ℝ)
        < ((2 * (t + 1) : ℕ) : ℝ) * (n : ℝ) :=
          mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hst) hn0
    _ = ((t + 1 : ℕ) : ℝ) * (2 * (n : ℝ)) := by
          push_cast
          ring

/-- Chernoff--Sanov upper bound on the positive binomial-tail sum in the malfunction
approximation: whenever `0 < ε ≤ (κ + 1) / (2 * n)` and `sMax + κ + 1 < 2 * n`, the binomial
sum is dominated by the `malfunctionLambda1` relative-entropy exponential sum. -/
theorem malfunctionBinomialApprox_posSum_le_klApprox {n m t κ sMax : ℕ} {ε : ℝ}
    (hε0 : 0 < ε)
    (hεκ : ε ≤ ((κ + 1 : ℕ) : ℝ) / (2 * (n : ℝ)))
    (hsn : sMax + κ + 1 < 2 * n) :
    (2 : ℝ) ^ (-(m * t : ℤ)) *
      ∑ s ∈ Finset.range (sMax + 1),
        (n.choose s : ℝ) * condErrorPatternProbApprox n (s + κ) ε ≤
      (2 : ℝ) ^ (-(m * t : ℤ)) *
        ∑ s ∈ Finset.range (sMax + 1),
          (n.choose s : ℝ) *
            (2 : ℝ) ^ (-(n : ℝ) * relEntropyRate (malfunctionLambda1 n s κ) ε) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s hs ↦ ?_) (zpow_nonneg (by norm_num) _)
  have hs_le : s ≤ sMax := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  obtain ⟨hεp, hp1⟩ := malfunctionLambda1_bounds hεκ hs_le hsn
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [condErrorPatternProbApprox_def, relEntropyRate_def]
  refine InformationTheory.bscTailProb_le_two_pow_neg_mul_binKL2 hε0 hεp hp1 ?_
  rw [malfunctionLambda1_def]
  have hmul : (n : ℝ) * (((s + κ + 1 : ℕ) : ℝ) / (2 * (n : ℝ))) =
      ((s + κ + 1 : ℕ) : ℝ) / 2 := by
    field_simp [hn0.ne']
  rw [hmul, div_le_iff₀ (by norm_num)]
  exact_mod_cast (by omega : s + κ + 1 ≤ ((s + κ + 2) / 2) * 2)

end IdentitiesAndBounds

end Papers.arxiv_2306_08533

end
