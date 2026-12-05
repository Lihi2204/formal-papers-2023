module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiangshan Wang, Zheng Peng, "Stochastic Conjugate Frameworks for Nonconvex and Nonsmooth
Optimization", arXiv:2310.13251, https://arxiv.org/abs/2310.13251. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2310_13251.ExtendedWitnesses
public import Papers.arxiv_2310_13251.OuterConvergence
public import Papers.arxiv_2310_13251.SwitchingVariant
public import Papers.arxiv_2310_13251.Witnesses

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.ZeroOne

/-!
# Switching-Variant (`Algorithm 4`) Multi-Epoch Smooth Witness

Non-degenerate, genuinely stochastic (`b = 8 < n = 9`), multi-epoch (`s = 2`, `m = 7`, `t = 2`,
`q = 3`) smooth trajectory witness on `Measure.pi` for `Algorithm 4` (`Theorem 3` literal and
sharpened inner-loop bounds, and `Theorem 4` outer-loop contraction) using interval propagation
and martingale cross-term orthogonality on the `nineQuad` objective.

## Main declarations

* `Papers.arxiv_2310_13251.alg4_smooth_joint_witness`: non-degenerate (`σ = 3 / 5 > 0`, `τ = 10`,
  `h 0 = ∇f(w 0 0)`, `h 1 = v 0 7`, `b = 8 < n = 9`, `s = 2`, `m = 7`, `t = 2`, `q = 3`,
  `0 < β_k`) witness jointly instantiating `theorem3_alg4`, `theorem3_alg4_sharp`, and
  `theorem4_repaired_smooth`.

## Source correspondence

Read against `SCG.tex`:
* Section 5.1 (`Algorithm 4`, `Theorem 3` `\label{theorem3}`, `Theorem 4` `\label{theorem4}`).
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2310_13251

/-! ### Switching-variant (`Algorithm 4`) interval and martingale core (`nineQuad`) -/

section Alg4IntervalAndMartingale

@[irreducible] private def alg4Step (k : ℕ) (b : Fin 9) (s : ℝ × ℝ × ℝ × ℝ × ℝ) :
    ℝ × ℝ × ℝ × ℝ × ℝ :=
  let wNext := s.1 + (1 / 5 : ℝ) * s.2.2.1
  let vNext := s.2.1 + nineQuadBatchAvg b * (wNext - s.1)
  let dNext := if k % 2 = 0 ∧ k ≤ 6 then
    -vNext + ((1 / 4 : ℝ) * betaFR s.2.2.2.1 vNext) * s.2.2.2.2
  else -vNext
  (wNext, vNext, dNext, s.2.1, s.2.2.1)

private lemma alg4Step_eq (k : ℕ) (b : Fin 9) (s : ℝ × ℝ × ℝ × ℝ × ℝ) :
    alg4Step k b s = (s.1 + (1 / 5 : ℝ) * s.2.2.1,
      s.2.1 + nineQuadBatchAvg b * ((s.1 + (1 / 5 : ℝ) * s.2.2.1) - s.1),
      (if k % 2 = 0 ∧ k ≤ 6 then
        -(s.2.1 + nineQuadBatchAvg b * ((s.1 + (1 / 5 : ℝ) * s.2.2.1) - s.1)) +
          ((1 / 4 : ℝ) * betaFR s.2.2.2.1
            (s.2.1 + nineQuadBatchAvg b * ((s.1 + (1 / 5 : ℝ) * s.2.2.1) - s.1))) * s.2.2.2.2
      else -(s.2.1 + nineQuadBatchAvg b * ((s.1 + (1 / 5 : ℝ) * s.2.2.1) - s.1))),
      s.2.1, s.2.2.1) := by rw [alg4Step]

private def alg4EpochState (wInit hInit : ℝ) (bSeq : ℕ → Fin 9) :
    ℕ → ℝ × ℝ × ℝ × ℝ × ℝ
  | 0 => (wInit, nineQuadAvg * wInit, -hInit, 0, 0)
  | k + 1 => alg4Step (k + 1) (bSeq k) (alg4EpochState wInit hInit bSeq k)

private lemma alg4EpochState_zero (wInit hInit : ℝ) (bSeq : ℕ → Fin 9) :
    alg4EpochState wInit hInit bSeq 0 = (wInit, nineQuadAvg * wInit, -hInit, 0, 0) := rfl

private lemma alg4EpochState_succ (wInit hInit : ℝ) (bSeq : ℕ → Fin 9) (k : ℕ) :
    alg4EpochState wInit hInit bSeq (k + 1) =
      alg4Step (k + 1) (bSeq k) (alg4EpochState wInit hInit bSeq k) := rfl

@[irreducible] private def alg4PairStep (e : ℕ) (ω : (Fin 2 × Fin 7) → Fin 9) (p : ℝ × ℝ) :
    ℝ × ℝ :=
  let s := alg4EpochState p.1 p.2 (bSeqOf e ω) 7
  (s.1, s.2.1)

private lemma alg4PairStep_eq (e : ℕ) (ω : (Fin 2 × Fin 7) → Fin 9) (p : ℝ × ℝ) :
    alg4PairStep e ω p = ((alg4EpochState p.1 p.2 (bSeqOf e ω) 7).1,
      (alg4EpochState p.1 p.2 (bSeqOf e ω) 7).2.1) := by rw [alg4PairStep]

private def alg4EpochPair : ℕ → ((Fin 2 × Fin 7) → Fin 9) → ℝ × ℝ
  | 0, _ => (100, nineQuadAvg * 100)
  | e + 1, ω => alg4PairStep e ω (alg4EpochPair e ω)

/-- Iterate sequence `w e k ω` for the `nineQuad` `Alg 4` trajectory (`L = 12 / 5`, `t = 2`). -/
def alg4W (e k : ℕ) (ω : (Fin 2 × Fin 7) → Fin 9) : ℝ :=
  (alg4EpochState (alg4EpochPair e ω).1 (alg4EpochPair e ω).2 (bSeqOf e ω) k).1

/-- SARAH estimator sequence `v e k ω` for the `nineQuad` `Alg 4` trajectory. -/
def alg4V (e k : ℕ) (ω : (Fin 2 × Fin 7) → Fin 9) : ℝ :=
  (alg4EpochState (alg4EpochPair e ω).1 (alg4EpochPair e ω).2 (bSeqOf e ω) k).2.1

/-- Switching search direction `d e k ω` for the `nineQuad` `Alg 4` trajectory. -/
def alg4D (e k : ℕ) (ω : (Fin 2 × Fin 7) → Fin 9) : ℝ :=
  (alg4EpochState (alg4EpochPair e ω).1 (alg4EpochPair e ω).2 (bSeqOf e ω) k).2.2.1

/-- Fletcher–Reeves conjugate parameter `β e k ω` at switching steps `k ∈ {2, 4, 6}`. -/
def alg4Beta (e k : ℕ) (ω : (Fin 2 × Fin 7) → Fin 9) : ℝ :=
  (1 / 4 : ℝ) * betaFR (alg4V e (k - 2) ω) (alg4V e k ω)

/-- Outer iterate `w̃ e ω` (`w̃ 0 = 100`, `w̃ (e + 1) = w e 7`). -/
def alg4WTilde (e : ℕ) (ω : (Fin 2 × Fin 7) → Fin 9) : ℝ := (alg4EpochPair e ω).1

/-- Initial epoch handoff `h e ω` (`h 0 = ∇f (w 0 0)`, `h 1 = v 0 7`). -/
def alg4H (e : ℕ) (ω : (Fin 2 × Fin 7) → Fin 9) : ℝ := (alg4EpochPair e ω).2

private lemma alg4W_zero (e : ℕ) (ω : (Fin 2 × Fin 7) → Fin 9) :
    alg4W e 0 ω = (alg4EpochPair e ω).1 := by
  rw [alg4W, alg4EpochState_zero]

private lemma alg4W_succ (e k : ℕ) (ω : (Fin 2 × Fin 7) → Fin 9) :
    alg4W e (k + 1) ω = alg4W e k ω + (1 / 5 : ℝ) * alg4D e k ω := by
  rw [alg4W, alg4EpochState_succ, alg4Step_eq]; rfl

private lemma alg4V_zero (e : ℕ) (ω : (Fin 2 × Fin 7) → Fin 9) :
    alg4V e 0 ω = nineQuadAvg * alg4W e 0 ω := by
  rw [alg4V, alg4W_zero, alg4EpochState_zero]

private lemma alg4V_succ (e k : ℕ) (ω : (Fin 2 × Fin 7) → Fin 9) :
    alg4V e (k + 1) ω =
      alg4V e k ω + nineQuadBatchAvg (bSeqOf e ω k) * ((1 / 5 : ℝ) * alg4D e k ω) := by
  change (alg4EpochState _ _ _ (k + 1)).2.1 = _
  rw [alg4EpochState_succ, alg4Step_eq]; dsimp only [alg4V, alg4D]; ring

private lemma alg4D_zero (e : ℕ) (ω : (Fin 2 × Fin 7) → Fin 9) :
    alg4D e 0 ω = -alg4H e ω := by
  rw [alg4D, alg4EpochState_zero, alg4H]

private lemma alg4W_zero_seven (ω : (Fin 2 × Fin 7) → Fin 9) :
    alg4W 0 7 ω = (alg4EpochPair 1 ω).1 := by rw [alg4EpochPair, alg4PairStep_eq]; rfl

private lemma alg4V_zero_seven (ω : (Fin 2 × Fin 7) → Fin 9) :
    alg4V 0 7 ω = (alg4EpochPair 1 ω).2 := by rw [alg4EpochPair, alg4PairStep_eq]; rfl

private lemma alg4H_one (ω : (Fin 2 × Fin 7) → Fin 9) : alg4H 1 ω = alg4V 0 7 ω := by
  rw [alg4H, alg4V_zero_seven]

private lemma alg4W_one_zero (ω : (Fin 2 × Fin 7) → Fin 9) : alg4W 1 0 ω = alg4W 0 7 ω := by
  rw [alg4W_zero, alg4W_zero_seven]

private lemma alg4D_one_zero (ω : (Fin 2 × Fin 7) → Fin 9) : alg4D 1 0 ω = -alg4V 0 7 ω := by
  rw [alg4D_zero, alg4H_one]

private lemma alg4V_one_zero (ω : (Fin 2 × Fin 7) → Fin 9) :
    alg4V 1 0 ω = nineQuadAvg * alg4W 0 7 ω := by rw [alg4V_zero, alg4W_one_zero]

private lemma alg4_sarah_err_exact (wInit hInit : ℝ) (bSeq : ℕ → Fin 9) (k : ℕ) :
    (alg4EpochState wInit hInit bSeq k).2.1 - nineQuadAvg * (alg4EpochState wInit hInit bSeq k).1 =
      ∑ j ∈ Finset.range k, (1 / 5 : ℝ) * (nineQuadBatchAvg (bSeq j) - nineQuadAvg) *
        (alg4EpochState wInit hInit bSeq j).2.2.1 := by
  induction k with
  | zero => simp [alg4EpochState_zero]
  | succ k ih =>
    rw [alg4EpochState_succ, alg4Step_eq]; dsimp only
    rw [Finset.sum_range_succ, ← ih]; ring

private lemma alg4D_conj_step {wInit hInit : ℝ} {bSeq : ℕ → Fin 9} {m : ℕ}
    (hm : (m + 2) % 2 = 0 ∧ m + 2 ≤ 6) :
    let s := alg4EpochState wInit hInit bSeq
    (s (m + 2)).2.2.1 = -(s (m + 2)).2.1 +
      ((1 / 4 : ℝ) * betaFR (s m).2.1 (s (m + 2)).2.1) * (s m).2.2.1 := by
  dsimp only
  have h1 : (alg4EpochState wInit hInit bSeq (m + 1)).2.2.2.1 =
      (alg4EpochState wInit hInit bSeq m).2.1 := by rw [alg4EpochState_succ, alg4Step_eq]
  have h2 : (alg4EpochState wInit hInit bSeq (m + 1)).2.2.2.2 =
      (alg4EpochState wInit hInit bSeq m).2.2.1 := by rw [alg4EpochState_succ, alg4Step_eq]
  rw [alg4EpochState_succ, alg4Step_eq]; dsimp only
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h), h1, h2]

private lemma alg4_two_step {wInit hInit : ℝ} {bSeq : ℕ → Fin 9} {k : ℕ}
    (hk_even : k % 2 = 0) (hk4 : k ≤ 4) (hvk : (alg4EpochState wInit hInit bSeq k).2.1 ≠ 0)
    {u uLo uHi r1Lo r1Hi pLo pHi u2Lo u2Hi : ℝ}
    (huHi_b : uHi ≤ -1 / 2) (hu_lo : uLo ≤ u) (hu_hi : u ≤ uHi)
    (hr1Lo : r1Lo ≤ 1 + (1 / 5 : ℝ) * (9 / 4) * uLo) (hr1Lo_pos : 0 < r1Lo)
    (hr1Hi : 1 + (1 / 5 : ℝ) * (44402 / 20000) * uHi ≤ r1Hi)
    (hpLo : pLo ≤ r1Lo * (11 / 20)) (hpLo_pos : 0 < pLo)
    (hpHi : r1Hi * (27799 / 50000) ≤ pHi) (hpHi_half : pHi ≤ 1 / 2)
    (hu2Lo : u2Lo ≤ -1 + (1 / 4 : ℝ) * pHi * uLo) (hu2Hi : -1 + (1 / 4 : ℝ) * pLo * uHi ≤ u2Hi)
    (hdk : (alg4EpochState wInit hInit bSeq k).2.2.1 =
      u * (alg4EpochState wInit hInit bSeq k).2.1) :
    let s := alg4EpochState wInit hInit bSeq k
    let s₁ := alg4EpochState wInit hInit bSeq (k + 1)
    let s₂ := alg4EpochState wInit hInit bSeq (k + 2)
    ∃ r₁ r₂ u₂ : ℝ, r1Lo ≤ r₁ ∧ r₁ ≤ r1Hi ∧ 11 / 20 ≤ r₂ ∧ r₂ ≤ 27799 / 50000 ∧
      pLo ≤ r₁ * r₂ ∧ r₁ * r₂ ≤ pHi ∧
      s₁.2.1 = r₁ * s.2.1 ∧ s₁.2.1 ≠ 0 ∧ s₁.2.2.1 = -s₁.2.1 ∧
      s₂.2.1 = (r₁ * r₂) * s.2.1 ∧ s₂.2.1 ≠ 0 ∧ u2Lo ≤ u₂ ∧ u₂ ≤ u2Hi ∧
      s₂.2.2.1 = u₂ * s₂.2.1 ∧ 0 < (1 / 4 : ℝ) * betaFR s.2.1 s₂.2.1 ∧
      ‖s₂.2.1‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖s.2.1‖ ^ 2 ∧
      |⟪s₂.2.1, s.2.2.1⟫_ℝ| ≤ -(3 / 5 : ℝ) * ⟪s.2.1, s.2.2.1⟫_ℝ := by
  set s := alg4EpochState wInit hInit bSeq k
  have hb₁ := nineQuadBatchAvg_bounds (bSeq k); have hb₂ := nineQuadBatchAvg_bounds (bSeq (k + 1))
  set r₁ := 1 + (1 / 5 : ℝ) * nineQuadBatchAvg (bSeq k) * u
  set r₂ := 1 - (1 / 5 : ℝ) * nineQuadBatchAvg (bSeq (k + 1))
  set u₂ := -1 + (1 / 4 : ℝ) * (r₁ * r₂) * u
  have hr1_lo : r1Lo ≤ r₁ := by dsimp only [r₁]; nlinarith [hb₁.1, hb₁.2, hu_lo, hu_hi, huHi_b]
  have hr1_hi : r₁ ≤ r1Hi := by dsimp only [r₁]; nlinarith [hb₁.1, hb₁.2, hu_lo, hu_hi, huHi_b]
  have hr2_lo : 11 / 20 ≤ r₂ := by dsimp only [r₂]; nlinarith [hb₂.1, hb₂.2]
  have hr2_hi : r₂ ≤ 27799 / 50000 := by dsimp only [r₂]; nlinarith [hb₂.1, hb₂.2]
  have hp_lo : pLo ≤ r₁ * r₂ := by nlinarith [hr1_lo, hr1_hi, hr2_lo, hr2_hi, hr1Lo_pos]
  have hp_hi : r₁ * r₂ ≤ pHi := by nlinarith [hr1_lo, hr1_hi, hr2_lo, hr2_hi, hr1Lo_pos]
  have hu2_lo : u2Lo ≤ u₂ := by dsimp only [u₂]; nlinarith [hp_hi, hu_lo, hu2Lo]
  have hu2_hi : u₂ ≤ u2Hi := by dsimp only [u₂]; nlinarith [hp_lo, hu_hi, hu2Hi, hpLo_pos]
  have hr1_pos : 0 < r₁ := lt_of_lt_of_le hr1Lo_pos hr1_lo
  have hp_pos : 0 < r₁ * r₂ := lt_of_lt_of_le hpLo_pos hp_lo
  have hodd : ¬ ((k + 1) % 2 = 0 ∧ k + 1 ≤ 6) := by omega
  have heven : (k + 2) % 2 = 0 ∧ k + 2 ≤ 6 := by omega
  have hs1_v : (alg4EpochState wInit hInit bSeq (k + 1)).2.1 = r₁ * s.2.1 := by
    rw [alg4EpochState_succ, alg4Step_eq]; dsimp only [s, r₁]; rw [hdk]; ring
  have hs1_d : (alg4EpochState wInit hInit bSeq (k + 1)).2.2.1 = -(r₁ * s.2.1) := by
    rw [alg4EpochState_succ, alg4Step_eq]; dsimp only
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hodd)]; dsimp only [s, r₁]; rw [hdk]; ring
  have hs2_v : (alg4EpochState wInit hInit bSeq (k + 2)).2.1 = (r₁ * r₂) * s.2.1 := by
    rw [alg4EpochState_succ, alg4Step_eq]; dsimp only
    rw [show (alg4EpochState wInit hInit bSeq (k + 1)).1 +
      (1 / 5 : ℝ) * (alg4EpochState wInit hInit bSeq (k + 1)).2.2.1 -
      (alg4EpochState wInit hInit bSeq (k + 1)).1 =
      (1 / 5 : ℝ) * (alg4EpochState wInit hInit bSeq (k + 1)).2.2.1 by ring, hs1_v, hs1_d]
    dsimp only [r₂]; ring
  have hbeta : (1 / 4 : ℝ) * betaFR s.2.1 ((r₁ * r₂) * s.2.1) = (1 / 4 : ℝ) * (r₁ * r₂) ^ 2 := by
    rw [betaFR_def, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
    field_simp [pow_ne_zero 2 hvk]
  have hs2_d : (alg4EpochState wInit hInit bSeq (k + 2)).2.2.1 = u₂ * ((r₁ * r₂) * s.2.1) := by
    rw [alg4D_conj_step heven]; dsimp only [s]; rw [hs2_v, hbeta, hdk]; dsimp only [u₂]; ring
  refine ⟨r₁, r₂, u₂, hr1_lo, hr1_hi, hr2_lo, hr2_hi, hp_lo, hp_hi, hs1_v,
    by rw [hs1_v]; exact mul_ne_zero hr1_pos.ne' hvk, by rw [hs1_v, hs1_d], hs2_v,
    by rw [hs2_v]; exact mul_ne_zero hp_pos.ne' hvk, hu2_lo, hu2_hi, by rw [hs2_v, hs2_d],
    by rw [hs2_v, hbeta]; positivity, ?_, ?_⟩
  · rw [hs2_v, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
    have hp2 : (r₁ * r₂) ^ 2 ≤ 1 / 4 := by nlinarith only [hp_hi, hpHi_half, hp_pos]
    exact mul_le_mul_of_nonneg_right hp2 (sq_nonneg _)
  · rw [hs2_v, hdk]; simp only [RCLike.inner_apply, conj_trivial]
    have hnu : 0 ≤ -u := by linarith
    have hv2 : 0 ≤ s.2.1 ^ 2 := sq_nonneg _
    rw [show u * s.2.1 * ((r₁ * r₂) * s.2.1) = -((r₁ * r₂) * (-u) * s.2.1 ^ 2) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (mul_nonneg hp_pos.le hnu) hv2),
      show -(3 / 5 : ℝ) * (u * s.2.1 * s.2.1) = (3 / 5 : ℝ) * (-u) * s.2.1 ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [hp_hi, hpHi_half]) hnu) hv2

private lemma alg4_two_step_gen {wInit hInit : ℝ} {bSeq : ℕ → Fin 9} {k : ℕ}
    (hk_even : k % 2 = 0) (hk4 : k ≤ 4) (hvk : (alg4EpochState wInit hInit bSeq k).2.1 ≠ 0)
    {u : ℝ} (hu_lo : -6 / 5 ≤ u) (hu_hi : u ≤ -1 / 2)
    (hdk : (alg4EpochState wInit hInit bSeq k).2.2.1 =
      u * (alg4EpochState wInit hInit bSeq k).2.1) :
    let s := alg4EpochState wInit hInit bSeq k
    let s₁ := alg4EpochState wInit hInit bSeq (k + 1)
    let s₂ := alg4EpochState wInit hInit bSeq (k + 2)
    ∃ r₁ r₂ u₂ : ℝ, 23 / 50 ≤ r₁ ∧ r₁ ≤ 77799 / 100000 ∧ 11 / 20 ≤ r₂ ∧ r₂ ≤ 27799 / 50000 ∧
      253 / 1000 ≤ r₁ * r₂ ∧ r₁ * r₂ ≤ 1 / 2 ∧
      s₁.2.1 = r₁ * s.2.1 ∧ s₁.2.1 ≠ 0 ∧ s₁.2.2.1 = -s₁.2.1 ∧
      s₂.2.1 = (r₁ * r₂) * s.2.1 ∧ s₂.2.1 ≠ 0 ∧ -6 / 5 ≤ u₂ ∧ u₂ ≤ -1 / 2 ∧
      s₂.2.2.1 = u₂ * s₂.2.1 ∧ 0 < (1 / 4 : ℝ) * betaFR s.2.1 s₂.2.1 ∧
      ‖s₂.2.1‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖s.2.1‖ ^ 2 ∧
      |⟪s₂.2.1, s.2.2.1⟫_ℝ| ≤ -(3 / 5 : ℝ) * ⟪s.2.1, s.2.2.1⟫_ℝ :=
  alg4_two_step hk_even hk4 hvk (uLo := -6 / 5) (uHi := -1 / 2) (r1Lo := 23 / 50)
    (r1Hi := 77799 / 100000) (pLo := 253 / 1000) (pHi := 1 / 2) (u2Lo := -6 / 5) (u2Hi := -1 / 2)
    le_rfl hu_lo hu_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) le_rfl (by norm_num) (by norm_num) hdk

private lemma alg4_two_step_k24 {bSeq : ℕ → Fin 9} {k : ℕ} (hk_even : k % 2 = 0) (hk4 : k ≤ 4)
    (hvk : (alg4EpochState 100 (nineQuadAvg * 100) bSeq k).2.1 ≠ 0) {u : ℝ}
    (hu_lo : -109 / 100 ≤ u) (hu_hi : u ≤ -107 / 100)
    (hdk : (alg4EpochState 100 (nineQuadAvg * 100) bSeq k).2.2.1 =
      u * (alg4EpochState 100 (nineQuadAvg * 100) bSeq k).2.1) :
    let s := alg4EpochState 100 (nineQuadAvg * 100) bSeq k
    let s₁ := alg4EpochState 100 (nineQuadAvg * 100) bSeq (k + 1)
    let s₂ := alg4EpochState 100 (nineQuadAvg * 100) bSeq (k + 2)
    ∃ r₁ r₂ u₂ : ℝ, 5095 / 10000 ≤ r₁ ∧ r₁ ≤ 5249 / 10000 ∧ 11 / 20 ≤ r₂ ∧ r₂ ≤ 27799 / 50000 ∧
      2802 / 10000 ≤ r₁ * r₂ ∧ r₁ * r₂ ≤ 2919 / 10000 ∧
      s₁.2.1 = r₁ * s.2.1 ∧ s₁.2.1 ≠ 0 ∧ s₁.2.2.1 = -s₁.2.1 ∧
      s₂.2.1 = (r₁ * r₂) * s.2.1 ∧ s₂.2.1 ≠ 0 ∧ -109 / 100 ≤ u₂ ∧ u₂ ≤ -107 / 100 ∧
      s₂.2.2.1 = u₂ * s₂.2.1 ∧ 0 < (1 / 4 : ℝ) * betaFR s.2.1 s₂.2.1 ∧
      ‖s₂.2.1‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖s.2.1‖ ^ 2 ∧
      |⟪s₂.2.1, s.2.2.1⟫_ℝ| ≤ -(3 / 5 : ℝ) * ⟪s.2.1, s.2.2.1⟫_ℝ :=
  alg4_two_step hk_even hk4 hvk (uLo := -109 / 100) (uHi := -107 / 100)
    (r1Lo := 5095 / 10000) (r1Hi := 5249 / 10000) (pLo := 2802 / 10000) (pHi := 2919 / 10000)
    (u2Lo := -109 / 100) (u2Hi := -107 / 100) (by norm_num) hu_lo hu_hi (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hdk

private lemma alg4Epoch_conj_props {wInit hInit : ℝ} {bSeq : ℕ → Fin 9}
    (hv0 : nineQuadAvg * wInit ≠ 0)
    (hu0 : ∃ u : ℝ, -6 / 5 ≤ u ∧ u ≤ -1 / 2 ∧ -hInit = u * (nineQuadAvg * wInit)) :
    let s := alg4EpochState wInit hInit bSeq
    ∀ k ∈ switchingConjSteps 7 2, 0 < (1 / 4 : ℝ) * betaFR (s (k - 2)).2.1 (s k).2.1 ∧
      ‖(s k).2.1‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖(s (k - 2)).2.1‖ ^ 2 ∧
      |⟪(s k).2.1, (s (k - 2)).2.2.1⟫_ℝ| ≤ -(3 / 5 : ℝ) * ⟪(s (k - 2)).2.1, (s (k - 2)).2.2.1⟫_ℝ ∧
      (s (k - 2)).2.2.1 ≠ 0 := by
  rcases hu0 with ⟨u₀, hu0_lo, hu0_hi, hd0⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hv2, hu2_lo, hu2_hi, hd2, hb2, hv2f, hw2⟩ :=
    alg4_two_step_gen (wInit := wInit) (hInit := hInit) (bSeq := bSeq) (k := 0) rfl (by omega)
      hv0 hu0_lo hu0_hi hd0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hv4, hu4_lo, hu4_hi, hd4, hb4, hv4f, hw4⟩ :=
    alg4_two_step_gen (k := 2) rfl (by omega) hv2 hu2_lo hu2_hi hd2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hv6, _, _, _, hb6, hv6f, hw6⟩ :=
    alg4_two_step_gen (k := 4) rfl (by omega) hv4 hu4_lo hu4_hi hd4
  have hd0_ne : (alg4EpochState wInit hInit bSeq 0).2.2.1 ≠ 0 := by
    rw [alg4EpochState_zero]; dsimp only; rw [hd0]
    exact mul_ne_zero (by linarith) hv0
  have hd2_ne : (alg4EpochState wInit hInit bSeq 2).2.2.1 ≠ 0 := by
    rw [hd2]; exact mul_ne_zero (by linarith) hv2
  have hd4_ne : (alg4EpochState wInit hInit bSeq 4).2.2.1 ≠ 0 := by
    rw [hd4]; exact mul_ne_zero (by linarith) hv4
  dsimp only
  intro k hk; rw [mem_switchingConjSteps] at hk
  rcases (by omega : k = 2 ∨ k = 4 ∨ k = 6) with rfl | rfl | rfl
  · exact ⟨hb2, hv2f, hw2, hd0_ne⟩
  · exact ⟨hb4, hv4f, hw4, hd2_ne⟩
  · exact ⟨hb6, hv6f, hw6, hd4_ne⟩

private lemma alg4Epoch0_bounds (ω : (Fin 2 × Fin 7) → Fin 9) :
    (269 / 100 : ℝ) ≤ alg4V 0 7 ω ∧ alg4V 0 7 ω ≤ 308 / 100 ∧
    ∑ k ∈ Finset.range 7, (alg4D 0 k ω) ^ 2 ≤ 73000 ∧ 0 < alg4W 0 7 ω ∧
    (∃ u : ℝ, -6 / 5 ≤ u ∧ u ≤ -1 / 2 ∧ -alg4V 0 7 ω = u * (nineQuadAvg * alg4W 0 7 ω)) ∧
    -⟪alg4V 1 0 ω, alg4D 1 0 ω⟫_ℝ ≤ (1 / (1 - (3 / 5 : ℝ))) * ‖alg4V 1 0 ω‖ ^ 2 := by
  let bSeq := bSeqOf 0 ω; let s := alg4EpochState 100 (nineQuadAvg * 100) bSeq
  let v₀ : ℝ := nineQuadAvg * 100
  have hv0_pos : 0 < v₀ := by dsimp only [v₀]; rw [nineQuadAvg_def]; norm_num
  have hd0_eq : (s 0).2.2.1 = (-1) * (s 0).2.1 := by
    dsimp only [s]; rw [alg4EpochState_zero]; dsimp only; ring
  obtain ⟨r10, p0w, u2, hr10_lo, hr10_hi, _, _, hp0_lo, hp0_hi, hs1_v, _, hs1_d,
      hs2_v, hv2_ne, hu2_lo, hu2_hi, hs2_d, _⟩ :=
    alg4_two_step (wInit := 100) (hInit := nineQuadAvg * 100) (bSeq := bSeq) (k := 0) rfl
      (by omega) hv0_pos.ne' (uLo := -1) (uHi := -1) (r1Lo := 11 / 20)
      (r1Hi := 27799 / 50000) (pLo := 121 / 400) (pHi := 773 / 2500) (u2Lo := -109 / 100)
      (u2Hi := -107 / 100) (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hd0_eq
  obtain ⟨r12, p2w, u4, hr12_lo, hr12_hi, _, _, hp2_lo, hp2_hi, hs3_v, _, hs3_d,
      hs4_v, hv4_ne, hu4_lo, hu4_hi, hs4_d, _⟩ :=
    alg4_two_step_k24 (k := 2) rfl (by omega) hv2_ne hu2_lo hu2_hi hs2_d
  obtain ⟨r14, p4w, u6, hr14_lo, hr14_hi, _, _, hp4_lo, hp4_hi, hs5_v, _, hs5_d,
      hs6_v, _, hu6_lo, hu6_hi, hs6_d, _⟩ :=
    alg4_two_step_k24 (k := 4) rfl (by omega) hv4_ne hu4_lo hu4_hi hs4_d
  have hs0_v : (s 0).2.1 = v₀ := by dsimp only [s]; rw [alg4EpochState_zero]
  have hv2_lo : (121 / 400 : ℝ) * v₀ ≤ (s 2).2.1 := by
    rw [hs2_v, hs0_v]; exact mul_le_mul_of_nonneg_right hp0_lo hv0_pos.le
  have hv2_hi : (s 2).2.1 ≤ (773 / 2500 : ℝ) * v₀ := by
    rw [hs2_v, hs0_v]; exact mul_le_mul_of_nonneg_right hp0_hi hv0_pos.le
  have hp2_pos : 0 ≤ r12 * p2w := (by norm_num : (0 : ℝ) ≤ 2802 / 10000).trans hp2_lo
  have hp4_pos : 0 ≤ r14 * p4w := (by norm_num : (0 : ℝ) ≤ 2802 / 10000).trans hp4_lo
  have hv2_nonneg : 0 ≤ (s 2).2.1 := (mul_nonneg (by norm_num) hv0_pos.le).trans hv2_lo
  have hv4_lo : (2802 / 10000 : ℝ) * ((121 / 400 : ℝ) * v₀) ≤ (s 4).2.1 := by
    rw [hs4_v]
    exact mul_le_mul hp2_lo hv2_lo (mul_nonneg (by norm_num) hv0_pos.le) hp2_pos
  have hv4_nonneg : 0 ≤ (s 4).2.1 :=
    (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) hv0_pos.le)).trans hv4_lo
  have hv4_hi : (s 4).2.1 ≤ ((2919 / 10000 : ℝ) * (773 / 2500)) * v₀ := by
    rw [hs4_v]
    exact (mul_le_mul hp2_hi hv2_hi hv2_nonneg (by norm_num)).trans_eq (mul_assoc _ _ _).symm
  have hv6_nonneg_lo :
      (0 : ℝ) ≤ (2802 / 10000 : ℝ) * ((2802 / 10000 : ℝ) * ((121 / 400 : ℝ) * v₀)) :=
    mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) hv0_pos.le))
  have hv6_lo : (2802 / 10000 : ℝ) * ((2802 / 10000 : ℝ) * ((121 / 400 : ℝ) * v₀)) ≤
      (s 6).2.1 := by
    rw [hs6_v]
    exact mul_le_mul hp4_lo hv4_lo (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) hv0_pos.le))
      hp4_pos
  have hv6_nonneg : 0 ≤ (s 6).2.1 := hv6_nonneg_lo.trans hv6_lo
  have hv6_hi : (s 6).2.1 ≤
      ((2919 / 10000 : ℝ) * ((2919 / 10000 : ℝ) * (773 / 2500))) * v₀ := by
    rw [hs6_v]
    exact (mul_le_mul hp4_hi hv4_hi hv4_nonneg (by norm_num)).trans_eq (mul_assoc _ _ _).symm
  have hb6 := nineQuadBatchAvg_bounds (bSeq 6)
  set r16 := 1 + (1 / 5 : ℝ) * nineQuadBatchAvg (bSeq 6) * u6
  have hr16_lo : 5095 / 10000 ≤ r16 := by
    dsimp only [r16]; nlinarith only [hb6.1, hb6.2, hu6_lo, hu6_hi]
  have hr16_hi : r16 ≤ 5249 / 10000 := by
    dsimp only [r16]; nlinarith only [hb6.1, hb6.2, hu6_lo, hu6_hi]
  have hr16_nonneg : 0 ≤ r16 := (by norm_num : (0 : ℝ) ≤ 5095 / 10000).trans hr16_lo
  have hs7_v : alg4V 0 7 ω = r16 * (s 6).2.1 := by
    rw [alg4V, alg4EpochPair, alg4EpochState_succ, alg4Step_eq]; dsimp only
    rw [show (s 6).1 + (1 / 5 : ℝ) * (s 6).2.2.1 - (s 6).1 = (1 / 5 : ℝ) * (s 6).2.2.1 by ring,
      hs6_d]; dsimp only [r16]; ring
  have hv7_lo : (269 / 100 : ℝ) ≤ alg4V 0 7 ω := by
    rw [hs7_v]
    have hmul := mul_le_mul hr16_lo hv6_lo hv6_nonneg_lo hr16_nonneg
    dsimp only [v₀] at hmul; rw [nineQuadAvg_def] at hmul; norm_num at hmul ⊢; linarith only [hmul]
  have hv7_hi : alg4V 0 7 ω ≤ 308 / 100 := by
    rw [hs7_v]
    have hmul := mul_le_mul hr16_hi hv6_hi hv6_nonneg (by norm_num)
    dsimp only [v₀] at hmul; rw [nineQuadAvg_def] at hmul; norm_num at hmul ⊢; linarith only [hmul]
  have hd_u : ∀ d v c : ℝ, d = -v → 0 ≤ v → v ≤ c * v₀ → -(c * v₀) ≤ d ∧ d ≤ 0 :=
    fun d v c hd hv1 hv2 ↦ ⟨by linarith only [hd, hv2], by linarith only [hd, hv1]⟩
  have hd_r : ∀ d v r rMax c : ℝ, d = -(r * v) → 0 ≤ r → r ≤ rMax → 0 ≤ v → v ≤ c * v₀ →
      -(rMax * c * v₀) ≤ d ∧ d ≤ 0 := fun d v r rMax c hd hr0 hr hv1 hv2 ↦ by
    have hrv : r * v ≤ rMax * c * v₀ := by
      rw [mul_assoc]; exact mul_le_mul hr hv2 hv1 (hr0.trans hr)
    exact ⟨by linarith only [hd, hrv], by rw [hd]; nlinarith only [hr0, hv1]⟩
  have hd_nu : ∀ d v u c : ℝ, d = u * v → -109 / 100 ≤ u → u ≤ -107 / 100 → 0 ≤ v → v ≤ c * v₀ →
      -(109 / 100 * c * v₀) ≤ d ∧ d ≤ 0 := fun d v u c hd hu1 hu2 hv1 hv2 ↦ by
    have h1 : (-109 / 100 : ℝ) * (c * v₀) ≤ u * v := by nlinarith only [hu1, hv1, hv2]
    exact ⟨by linarith only [hd, h1], by rw [hd]; nlinarith only [hu2, hv1]⟩
  have hr10_nonneg : 0 ≤ r10 := (by norm_num : (0 : ℝ) ≤ 11 / 20).trans hr10_lo
  have hr12_nonneg : 0 ≤ r12 := (by norm_num : (0 : ℝ) ≤ 5095 / 10000).trans hr12_lo
  have hr14_nonneg : 0 ≤ r14 := (by norm_num : (0 : ℝ) ≤ 5095 / 10000).trans hr14_lo
  have hd0_le := hd_u (s 0).2.2.1 (s 0).2.1 1 (by rw [hd0_eq]; ring)
    (by rw [hs0_v]; exact hv0_pos.le) (by rw [hs0_v, one_mul])
  have hd1_le := hd_r (s 1).2.2.1 (s 0).2.1 r10 (27799 / 50000) 1 (by rw [hs1_d, hs1_v])
    hr10_nonneg hr10_hi (by rw [hs0_v]; exact hv0_pos.le) (by rw [hs0_v, one_mul])
  have hd2_le := hd_nu (s 2).2.2.1 (s 2).2.1 u2 (773 / 2500) hs2_d hu2_lo hu2_hi
    hv2_nonneg hv2_hi
  have hd3_le := hd_r (s 3).2.2.1 (s 2).2.1 r12 (5249 / 10000) (773 / 2500) (by rw [hs3_d, hs3_v])
    hr12_nonneg hr12_hi hv2_nonneg hv2_hi
  have hd4_le := hd_nu (s 4).2.2.1 (s 4).2.1 u4 (2919 / 10000 * (773 / 2500)) hs4_d hu4_lo hu4_hi
    hv4_nonneg hv4_hi
  have hd5_le := hd_r (s 5).2.2.1 (s 4).2.1 r14 (5249 / 10000) (2919 / 10000 * (773 / 2500))
    (by rw [hs5_d, hs5_v]) hr14_nonneg hr14_hi hv4_nonneg hv4_hi
  have hd6_le := hd_nu (s 6).2.2.1 (s 6).2.1 u6 (2919 / 10000 * (2919 / 10000 * (773 / 2500)))
    hs6_d hu6_lo hu6_hi hv6_nonneg hv6_hi
  have hd_eq : ∀ k, alg4D 0 k ω = (s k).2.2.1 := fun _ ↦ rfl
  have hd_nonpos : ∀ k < 7, alg4D 0 k ω ≤ 0 := fun k hk ↦ by
    rw [hd_eq]; rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [hd0_le, hd1_le, hd2_le, hd3_le, hd4_le,
      hd5_le, hd6_le]
  have hsum_d : -496 ≤ ∑ k ∈ Finset.range 7, alg4D 0 k ω := by
    simp only [hd_eq, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    dsimp only [v₀] at hd0_le hd1_le hd2_le hd3_le hd4_le hd5_le hd6_le
    rw [nineQuadAvg_def] at hd0_le hd1_le hd2_le hd3_le hd4_le hd5_le hd6_le
    linarith only [hd0_le.1, hd1_le.1, hd2_le.1, hd3_le.1, hd4_le.1, hd5_le.1, hd6_le.1]
  have hsum_d2 : ∑ k ∈ Finset.range 7, (alg4D 0 k ω) ^ 2 ≤ 73000 := by
    simp only [hd_eq, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    dsimp only [v₀] at hd0_le hd1_le hd2_le hd3_le hd4_le hd5_le hd6_le
    rw [nineQuadAvg_def] at hd0_le hd1_le hd2_le hd3_le hd4_le hd5_le hd6_le
    have hsq : ∀ x a : ℝ, -a ≤ x → x ≤ 0 → x ^ 2 ≤ a ^ 2 :=
      fun x a h1 h2 ↦ by nlinarith only [h1, h2]
    linarith only [
      hsq _ (1 * (50027 / 22500 * 100)) hd0_le.1 hd0_le.2,
      hsq _ (27799 / 50000 * 1 * (50027 / 22500 * 100)) hd1_le.1 hd1_le.2,
      hsq _ (109 / 100 * (773 / 2500) * (50027 / 22500 * 100)) hd2_le.1 hd2_le.2,
      hsq _ (5249 / 10000 * (773 / 2500) * (50027 / 22500 * 100)) hd3_le.1 hd3_le.2,
      hsq _ (109 / 100 * (2919 / 10000 * (773 / 2500)) * (50027 / 22500 * 100)) hd4_le.1 hd4_le.2,
      hsq _ (5249 / 10000 * (2919 / 10000 * (773 / 2500)) *
        (50027 / 22500 * 100)) hd5_le.1 hd5_le.2,
      hsq _ (109 / 100 * (2919 / 10000 * (2919 / 10000 * (773 / 2500))) *
        (50027 / 22500 * 100)) hd6_le.1 hd6_le.2]
  have he7_eq : alg4V 0 7 ω - nineQuadAvg * alg4W 0 7 ω =
      ∑ j ∈ Finset.range 7, (1 / 5 : ℝ) * (nineQuadBatchAvg (bSeq j) - nineQuadAvg) * alg4D 0 j ω :=
    alg4_sarah_err_exact 100 (nineQuadAvg * 100) bSeq 7
  have he7_lo : -(264 / 100 : ℝ) ≤ alg4V 0 7 ω - nineQuadAvg * alg4W 0 7 ω := by
    rw [he7_eq]
    have hs := Finset.sum_le_sum fun j hj ↦ show (1 / 5 : ℝ) * (299 / 11250) * alg4D 0 j ω ≤
        (1 / 5 : ℝ) * (nineQuadBatchAvg (bSeq j) - nineQuadAvg) * alg4D 0 j ω by
      have := (nineQuadBatchAvg_sub_avg_bounds (bSeq j)).2
      nlinarith only [this, hd_nonpos j (Finset.mem_range.1 hj)]
    rw [← Finset.mul_sum] at hs
    have hmul : (1 / 5 : ℝ) * (299 / 11250) * (-496 : ℝ) ≤
        (1 / 5 : ℝ) * (299 / 11250) * ∑ k ∈ Finset.range 7, alg4D 0 k ω :=
      mul_le_mul_of_nonneg_left hsum_d (by norm_num)
    linarith only [hs, hmul]
  have he7_hi : alg4V 0 7 ω - nineQuadAvg * alg4W 0 7 ω ≤ 33 / 100 := by
    rw [he7_eq]
    have hs := Finset.sum_le_sum fun j hj ↦
        show (1 / 5 : ℝ) * (nineQuadBatchAvg (bSeq j) - nineQuadAvg) * alg4D 0 j ω ≤
          (1 / 5 : ℝ) * (-(299 / 90000)) * alg4D 0 j ω by
      have h1 := nineQuadBatchAvg_bounds (bSeq j); rw [nineQuadAvg_def]
      nlinarith only [h1.1, hd_nonpos j (Finset.mem_range.1 hj)]
    rw [← Finset.mul_sum] at hs
    have hmul : (1 / 5 : ℝ) * (-(299 / 90000 : ℝ)) * ∑ k ∈ Finset.range 7, alg4D 0 k ω ≤
        (1 / 5 : ℝ) * (-(299 / 90000 : ℝ)) * (-496 : ℝ) :=
      mul_le_mul_of_nonpos_left hsum_d (by norm_num)
    linarith only [hs, hmul]
  have haw7_pos : 0 < nineQuadAvg * alg4W 0 7 ω := by linarith only [hv7_lo, he7_hi]
  have hw7_pos : 0 < alg4W 0 7 ω :=
    pos_of_mul_pos_right haw7_pos (by rw [nineQuadAvg_def]; norm_num)
  have hinit1 : -⟪alg4V 1 0 ω, alg4D 1 0 ω⟫_ℝ ≤ (1 / (1 - (3 / 5 : ℝ))) * ‖alg4V 1 0 ω‖ ^ 2 := by
    rw [alg4V_one_zero, alg4D_one_zero, inner_neg_right, neg_neg, RCLike.inner_apply, conj_trivial,
      Real.norm_eq_abs, sq_abs]
    have h1 : alg4V 0 7 ω ≤ (5 / 2 : ℝ) * (nineQuadAvg * alg4W 0 7 ω) := by
      have hmul : (5 / 2 : ℝ) * (alg4V 0 7 ω - 33 / 100) ≤
          (5 / 2 : ℝ) * (nineQuadAvg * alg4W 0 7 ω) :=
        mul_le_mul_of_nonneg_left (by linarith only [he7_hi]) (by norm_num)
      linarith only [hv7_lo, hmul]
    have h2 : alg4V 0 7 ω * (nineQuadAvg * alg4W 0 7 ω) ≤
        ((5 / 2 : ℝ) * (nineQuadAvg * alg4W 0 7 ω)) * (nineQuadAvg * alg4W 0 7 ω) :=
      mul_le_mul_of_nonneg_right h1 haw7_pos.le
    linarith only [h2]
  refine ⟨hv7_lo, hv7_hi, hsum_d2, hw7_pos,
    ⟨-alg4V 0 7 ω / (nineQuadAvg * alg4W 0 7 ω), ?_, ?_, ?_⟩, hinit1⟩
  · rw [le_div_iff₀ haw7_pos]; linarith only [hv7_lo, he7_hi]
  · rw [div_le_iff₀ haw7_pos]; linarith only [hv7_lo, he7_lo]
  · rw [div_mul_cancel₀ _ haw7_pos.ne']

private lemma alg4EpochPair_depends_on : ∀ e < 2, ∀ ω ω' : (Fin 2 × Fin 7) → Fin 9,
    (∀ p ∈ coordUsed 2 7 e 0, ω p = ω' p) → alg4EpochPair e ω = alg4EpochPair e ω' := by
  intro e he ω ω' hω; rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
  · rfl
  · simp only [alg4EpochPair, alg4PairStep_eq]
    have hst : ∀ k ≤ 7, alg4EpochState 100 (nineQuadAvg * 100) (bSeqOf 0 ω) k =
        alg4EpochState 100 (nineQuadAvg * 100) (bSeqOf 0 ω') k := by
      intro k hk; induction k with
      | zero => rw [alg4EpochState_zero, alg4EpochState_zero]
      | succ k ih =>
        rw [alg4EpochState_succ, alg4EpochState_succ, ih (by omega),
          bSeqOf_prior_depends_on 0 1 0 zero_lt_one ω ω' hω k]
    rw [hst 7 le_rfl]

private lemma alg4EpochState_depends_on (e : ℕ) (he : e < 2) (j : ℕ) (hj : j ≤ 7)
    (ω ω' : (Fin 2 × Fin 7) → Fin 9) (hω : ∀ p ∈ coordUsed 2 7 e j, ω p = ω' p) :
    ∀ k < j, alg4EpochState (alg4EpochPair e ω).1 (alg4EpochPair e ω).2 (bSeqOf e ω) k =
      alg4EpochState (alg4EpochPair e ω').1 (alg4EpochPair e ω').2 (bSeqOf e ω') k := by
  have hp := alg4EpochPair_depends_on e he ω ω'
    (fun p hp ↦ hω p (coordUsed_mono 2 7 e (Nat.zero_le j) hp))
  intro k hk; induction k with
  | zero => simp [alg4EpochState_zero, hp]
  | succ k ih =>
    rw [alg4EpochState_succ, alg4EpochState_succ, ih (by omega),
      bSeqOf_depends_on e j he hj ω ω' hω k (by omega)]

private lemma alg4_martingale_variance :
    let μ := epochProdMeasure 2 7 9 (by omega)
    ∫ ω, ‖TauCeti.finiteSumGrad nineQuadGrad (alg4W 1 0 ω) - alg4H 1 ω‖ ^ 2 ∂μ ≤ (3 / 5 : ℝ) ^ 2 ∧
    ∫ ω, |‖alg4D 1 0 ω‖ ^ 2 - ‖alg4V 1 0 ω‖ ^ 2| ∂μ ≤ (10 : ℝ) * (3 / 5) ^ 2 := by
  let μ := epochProdMeasure 2 7 9 (by omega)
  let X : ℕ → ((Fin 2 × Fin 7) → Fin 9) → ℝ :=
    fun k ω ↦ nineQuadBatchAvg (bSeqOf 0 ω k) - nineQuadAvg
  let eDiff : ℕ → ((Fin 2 × Fin 7) → Fin 9) → ℝ := fun k ω ↦ (1 / 5 : ℝ) * X k ω * alg4D 0 k ω
  have hX_eq : ∀ k (hk : k < 7), X k =
      fun ω ↦ (fun i ↦ nineQuadBatchAvg i - nineQuadAvg) (ω (⟨0, by omega⟩, ⟨k, hk⟩)) :=
    fun k hk ↦ by ext ω; simp [X, bSeqOf_apply_lt 0 (by omega) ω k hk]
  have hX_int : ∀ k < 7, ∫ ω, X k ω ∂μ = 0 ∧
      ∫ ω, (X k ω) ^ 2 ∂μ = 89401 / 1012500000 := fun k hk ↦ by
    have hX_eval : ∀ (g : Fin 9 → ℝ),
        ∫ ω, g (ω (⟨0, by omega⟩, ⟨k, hk⟩)) ∂μ = (9 : ℝ)⁻¹ * ∑ i : Fin 9, g i := fun g ↦ by
      dsimp only [μ]; rw [epochProdMeasure_def]
      rw [MeasureTheory.integral_comp_eval
          (μ := fun _ : Fin 2 × Fin 7 ↦ ProbabilityTheory.uniformFinMeasure 9 (by omega))
          (measurable_of_finite _).aestronglyMeasurable,
        integral_fintype Integrable.of_finite, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_eq_mul, Measure.real_def, ProbabilityTheory.uniformFinMeasure_apply_singleton,
        ENNReal.toReal_inv, ENNReal.toReal_natCast]; norm_num
    have hx2 : (fun ω ↦ (X k ω) ^ 2) = fun ω ↦
        (fun i ↦ (nineQuadBatchAvg i - nineQuadAvg) ^ 2) (ω (⟨0, by omega⟩, ⟨k, hk⟩)) := by
      ext ω; simp [hX_eq k hk]
    have h1 : ∫ ω, X k ω ∂μ =
        ∫ ω, (fun i ↦ nineQuadBatchAvg i - nineQuadAvg) (ω (⟨0, by omega⟩, ⟨k, hk⟩)) ∂μ := by
      rw [hX_eq k hk]
    have h2 : ∫ ω, (X k ω) ^ 2 ∂μ = ∫ ω, (fun i ↦ (nineQuadBatchAvg i - nineQuadAvg) ^ 2)
        (ω (⟨0, by omega⟩, ⟨k, hk⟩)) ∂μ := by rw [hx2]
    rw [h1, h2,
      hX_eval (g := fun i ↦ nineQuadBatchAvg i - nineQuadAvg),
      hX_eval (g := fun i ↦ (nineQuadBatchAvg i - nineQuadAvg) ^ 2)]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, add_zero,
      nineQuadBatchAvg_apply, nineQuadAvg_def, nineQuadCoeff_apply, Finset.sum_erase_eq_sub,
      Finset.mem_univ]
    constructor <;> norm_num
  have hind_coord : ∀ (k : ℕ) (hk : k < 7), ∀ (g : Fin 9 → ℝ)
      {f : ((Fin 2 × Fin 7) → Fin 9) → ℝ},
      (∀ ω ω', (∀ p ∈ coordUsed 2 7 0 (k + 1), ω p = ω' p) → f ω = f ω') →
      ProbabilityTheory.IndepFun (fun ω ↦ g (ω (⟨0, by omega⟩, ⟨k, hk⟩))) f μ := by
    intro k hk g f hf
    let p₀ : Fin 2 × Fin 7 := (⟨0, by omega⟩, ⟨k, hk⟩)
    have hindep_coord : ProbabilityTheory.iIndepFun (fun (p : Fin 2 × Fin 7) ω ↦ ω p) μ := by
      dsimp only [μ]; rw [epochProdMeasure_def]
      exact ProbabilityTheory.iIndepFun_pi
        (μ := fun (_ : Fin 2 × Fin 7) ↦ ProbabilityTheory.uniformFinMeasure 9 (by omega))
        (X := fun _ (x : Fin 9) ↦ x) (fun _ ↦ aemeasurable_id)
    have hind_set := ProbabilityTheory.indep_iSup_of_disjoint (μ := μ)
      (m := fun p : Fin 2 × Fin 7 ↦
        MeasurableSpace.comap (fun ω : (Fin 2 × Fin 7) → Fin 9 ↦ ω p) inferInstance)
      (fun p ↦ (measurable_pi_apply p).comap_le) hindep_coord (S := {p₀})
      (T := coordUsed 2 7 0 (k + 1))
      (Set.disjoint_singleton_left.2 (notMem_coordUsed_succ 2 7 0 k hk (by omega)))
    have hL : MeasurableSpace.comap (fun ω : (Fin 2 × Fin 7) → Fin 9 ↦ g (ω p₀)) inferInstance ≤
        ⨆ p ∈ ({p₀} : Set (Fin 2 × Fin 7)),
          MeasurableSpace.comap (fun ω : (Fin 2 × Fin 7) → Fin 9 ↦ ω p) inferInstance := by
      rw [_root_.iSup_singleton,
        show (fun ω : (Fin 2 × Fin 7) → Fin 9 ↦ g (ω p₀)) = g ∘ (fun ω ↦ ω p₀) from rfl,
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_iff_comap_le.1 (measurable_of_finite _))
    exact ProbabilityTheory.indep_of_indep_of_le hind_set hL
      ((stronglyMeasurable_of_depends_on hf).measurable.comap_le.trans_eq
        (epochFiltration_apply_eq 2 7 9 0 (k + 1)))
  have hd_dep : ∀ m < 7, ∀ ω ω', (∀ p ∈ coordUsed 2 7 0 (m + 1), ω p = ω' p) →
      alg4D 0 m ω = alg4D 0 m ω' := fun m hm ω ω' hω ↦ congrArg (fun s ↦ s.2.2.1)
    (alg4EpochState_depends_on 0 (by omega) (m + 1) (by omega) ω ω' hω m (Nat.lt_succ_self m))
  have heDiff_dep : ∀ N < 7, ∀ ω ω', (∀ p ∈ coordUsed 2 7 0 (N + 1), ω p = ω' p) →
      ∀ m < N, eDiff m ω = eDiff m ω' := fun N hN ω ω' hω m hm ↦ by
    have hm7 : m < 7 := lt_trans hm hN
    have hb : bSeqOf 0 ω m = bSeqOf 0 ω' m :=
      bSeqOf_depends_on 0 (N + 1) (by omega) (by omega) ω ω' hω m hm
    have hω' : ∀ p ∈ coordUsed 2 7 0 (m + 1), ω p = ω' p := fun p hp ↦
      hω p (coordUsed_mono 2 7 0 (Nat.le_trans (Nat.succ_le_of_lt hm) (Nat.le_succ N)) hp)
    dsimp only [eDiff, X]
    rw [hb, hd_dep m hm7 ω ω' hω']
  have hsum_sq : ∀ N ≤ 7, ∫ ω, (∑ k ∈ Finset.range N, eDiff k ω) ^ 2 ∂μ =
      ∑ k ∈ Finset.range N, ∫ ω, (eDiff k ω) ^ 2 ∂μ := by
    intro N hN; induction N with
    | zero => simp
    | succ N ih =>
      have hN7 : N < 7 := by omega
      let A : ((Fin 2 × Fin 7) → Fin 9) → ℝ := fun ω ↦ (∑ k ∈ Finset.range N, eDiff k ω) ^ 2
      let B : ((Fin 2 × Fin 7) → Fin 9) → ℝ := fun ω ↦
        2 * (X N ω * ((∑ k ∈ Finset.range N, eDiff k ω) * ((1 / 5 : ℝ) * alg4D 0 N ω)))
      let C : ((Fin 2 × Fin 7) → Fin 9) → ℝ := fun ω ↦ (eDiff N ω) ^ 2
      have hsplit : (fun ω ↦ (∑ k ∈ Finset.range (N + 1), eDiff k ω) ^ 2) = fun ω ↦
          (A ω + B ω) + C ω := by
        ext ω; dsimp only [A, B, C, eDiff]; rw [Finset.sum_range_succ]; ring
      have hcross : ∫ ω, X N ω *
          ((∑ k ∈ Finset.range N, eDiff k ω) * ((1 / 5 : ℝ) * alg4D 0 N ω)) ∂μ = 0 := by
        have hind := hind_coord N hN7 (fun i ↦ nineQuadBatchAvg i - nineQuadAvg)
          (f := fun ω ↦ (∑ k ∈ Finset.range N, eDiff k ω) * ((1 / 5 : ℝ) * alg4D 0 N ω))
          fun ω ω' hω ↦ by
            have hS : ∑ k ∈ Finset.range N, eDiff k ω = ∑ k ∈ Finset.range N, eDiff k ω' :=
              Finset.sum_congr rfl fun m hm ↦
                heDiff_dep N hN7 ω ω' hω m (Finset.mem_range.1 hm)
            rw [hS, hd_dep N hN7 ω ω' hω]
        have hx1 : ∀ ω, X N ω =
            (fun i ↦ nineQuadBatchAvg i - nineQuadAvg) (ω (⟨0, by omega⟩, ⟨N, hN7⟩)) :=
          fun ω ↦ congrFun (hX_eq N hN7) ω
        simp_rw [hx1]
        rw [hind.integral_fun_mul_eq_mul_integral
            (measurable_of_finite _).aestronglyMeasurable
            (measurable_of_finite _).aestronglyMeasurable]
        simp_rw [← hx1]; rw [(hX_int N hN7).1, zero_mul]
      rw [hsplit]
      have hint1 : ∫ ω, (A ω + B ω) + C ω ∂μ = ∫ ω, A ω + B ω ∂μ + ∫ ω, C ω ∂μ :=
        integral_add ((epochProd_integrable _).add (epochProd_integrable _))
          (epochProd_integrable _)
      have hint2 : ∫ ω, A ω + B ω ∂μ = ∫ ω, A ω ∂μ + ∫ ω, B ω ∂μ :=
        integral_add (epochProd_integrable _) (epochProd_integrable _)
      have hB0 : ∫ ω, B ω ∂μ = 0 := by dsimp only [B]; rw [integral_const_mul, hcross, mul_zero]
      rw [hint1, hint2, hB0, add_zero, ih (by omega), Finset.sum_range_succ]
  have heDiff_sq : ∀ k < 7, ∫ ω, (eDiff k ω) ^ 2 ∂μ =
      (89401 / 1012500000 : ℝ) * (1 / 25) * ∫ ω, (alg4D 0 k ω) ^ 2 ∂μ := fun k hk ↦ by
    have hind := hind_coord k hk (fun i ↦ (nineQuadBatchAvg i - nineQuadAvg) ^ 2)
      (f := fun ω ↦ ((1 / 5 : ℝ) * alg4D 0 k ω) ^ 2) fun ω ω' hω ↦ by rw [hd_dep k hk ω ω' hω]
    have heq : (fun ω ↦ (eDiff k ω) ^ 2) = fun ω ↦
        ((fun i ↦ (nineQuadBatchAvg i - nineQuadAvg) ^ 2) (ω (⟨0, by omega⟩, ⟨k, hk⟩))) *
          ((1 / 5 : ℝ) * alg4D 0 k ω) ^ 2 := by
      ext ω; dsimp only [eDiff]; rw [hX_eq k hk]; ring
    have hx2 : (fun ω ↦ (X k ω) ^ 2) = fun ω ↦ (fun i ↦ (nineQuadBatchAvg i - nineQuadAvg) ^ 2)
        (ω (⟨0, by omega⟩, ⟨k, hk⟩)) := by ext ω; simp [hX_eq k hk]
    rw [heq]; dsimp only
    rw [hind.integral_fun_mul_eq_mul_integral
      (measurable_of_finite _).aestronglyMeasurable (measurable_of_finite _).aestronglyMeasurable,
      ← hx2, (hX_int k hk).2]
    have hmul : (fun ω ↦ ((1 / 5 : ℝ) * alg4D 0 k ω) ^ 2) =
        fun ω ↦ (1 / 25 : ℝ) * (alg4D 0 k ω) ^ 2 := by ext ω; ring
    rw [hmul, integral_const_mul]; ring
  have he₇_eq : ∀ ω, alg4V 0 7 ω - nineQuadAvg * alg4W 0 7 ω = ∑ k ∈ Finset.range 7, eDiff k ω :=
    fun ω ↦ alg4_sarah_err_exact 100 (nineQuadAvg * 100) (bSeqOf 0 ω) 7
  have he₇_int : ∫ ω, (alg4V 0 7 ω - nineQuadAvg * alg4W 0 7 ω) ^ 2 ∂μ ≤ 258 / 1000 := by
    simp_rw [he₇_eq, hsum_sq 7 le_rfl]
    have hsum_eq : ∑ k ∈ Finset.range 7, ∫ ω, (eDiff k ω) ^ 2 ∂μ =
        (89401 / 1012500000 : ℝ) * (1 / 25) *
          ∫ ω, (∑ k ∈ Finset.range 7, (alg4D 0 k ω) ^ 2) ∂μ := by
      rw [Finset.sum_congr rfl fun k hk ↦ heDiff_sq k (Finset.mem_range.1 hk), ← Finset.mul_sum,
        ← integral_finsetSum (Finset.range 7) fun _ _ ↦ epochProd_integrable _]
    rw [hsum_eq]
    have hle_sum : ∫ ω, (∑ k ∈ Finset.range 7, (alg4D 0 k ω) ^ 2) ∂μ ≤ 73000 :=
      (integral_mono (epochProd_integrable _) (integrable_const (73000 : ℝ))
        fun ω ↦ (alg4Epoch0_bounds ω).2.2.1).trans (by simp)
    nlinarith [hle_sum]
  have hσ_1 : ∫ ω, ‖TauCeti.finiteSumGrad nineQuadGrad (alg4W 1 0 ω) - alg4H 1 ω‖ ^ 2 ∂μ ≤
      (3 / 5 : ℝ) ^ 2 := by
    have heq : (fun ω ↦ ‖TauCeti.finiteSumGrad nineQuadGrad (alg4W 1 0 ω) - alg4H 1 ω‖ ^ 2) =
        fun ω ↦ (alg4V 0 7 ω - nineQuadAvg * alg4W 0 7 ω) ^ 2 := by
      ext ω; rw [nineQuadGrad_finiteSumGrad, alg4W_one_zero, alg4H_one, Real.norm_eq_abs, sq_abs]
      ring
    rw [heq]; linarith
  have hdev_1 : ∫ ω, |‖alg4D 1 0 ω‖ ^ 2 - ‖alg4V 1 0 ω‖ ^ 2| ∂μ ≤ (10 : ℝ) * (3 / 5) ^ 2 := by
    let f₁ : ((Fin 2 × Fin 7) → Fin 9) → ℝ :=
      fun ω ↦ (716 / 100 : ℝ) * (alg4V 0 7 ω - nineQuadAvg * alg4W 0 7 ω) ^ 2
    let f₂ : ((Fin 2 × Fin 7) → Fin 9) → ℝ := fun _ ↦ (154 / 100 : ℝ)
    have hpt : ∀ ω, |‖alg4D 1 0 ω‖ ^ 2 - ‖alg4V 1 0 ω‖ ^ 2| ≤ f₁ ω + f₂ ω := fun ω ↦ by
      obtain ⟨_, hv7_hi, _, _, _, _⟩ := alg4Epoch0_bounds ω
      set e := alg4V 0 7 ω - nineQuadAvg * alg4W 0 7 ω
      have heq : ‖alg4D 1 0 ω‖ ^ 2 - ‖alg4V 1 0 ω‖ ^ 2 = 2 * alg4V 0 7 ω * e - e ^ 2 := by
        rw [alg4D_one_zero, alg4V_one_zero, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
        dsimp only [e]; ring
      have htri : |2 * alg4V 0 7 ω * e - e ^ 2| ≤ 2 * (308 / 100 : ℝ) * |e| + e ^ 2 := by
        calc |2 * alg4V 0 7 ω * e - e ^ 2| ≤ |2 * alg4V 0 7 ω * e| + |e ^ 2| := abs_sub _ _
          _ = 2 * |alg4V 0 7 ω| * |e| + e ^ 2 := by rw [abs_mul, abs_mul, abs_two, abs_sq]
          _ ≤ 2 * (308 / 100 : ℝ) * |e| + e ^ 2 := by
              have hab : |alg4V 0 7 ω| ≤ 308 / 100 := abs_le.2 ⟨by linarith, hv7_hi⟩
              nlinarith [abs_nonneg e]
      have h2e : 2 * |e| ≤ 2 * e ^ 2 + 1 / 2 := by nlinarith [sq_nonneg (2 * |e| - 1), sq_abs e]
      rw [heq]; dsimp only [f₁, f₂]; linarith
    have hint := (integral_mono (epochProd_integrable _)
      ((epochProd_integrable _).add (epochProd_integrable _)) hpt).trans_eq
      (integral_add (epochProd_integrable _) (epochProd_integrable _))
    have hf1 : ∫ ω, f₁ ω ∂μ = (716 / 100 : ℝ) *
        ∫ ω, (alg4V 0 7 ω - nineQuadAvg * alg4W 0 7 ω) ^ 2 ∂μ := integral_const_mul _ _
    have hf2 : ∫ ω, f₂ ω ∂μ = 154 / 100 :=
      (MeasureTheory.integral_const (154 / 100 : ℝ)).trans (by simp)
    rw [hf1, hf2] at hint; linarith
  exact ⟨hσ_1, hdev_1⟩

private lemma alg4Epoch_w7_contraction {wInit hInit : ℝ} {bSeq : ℕ → Fin 9}
    (hv0 : nineQuadAvg * wInit ≠ 0)
    (hu0 : ∃ u : ℝ, -6 / 5 ≤ u ∧ u ≤ -1 / 2 ∧ -hInit = u * (nineQuadAvg * wInit)) :
    (alg4EpochState wInit hInit bSeq 7).1 ^ 2 ≤ (1 / 8 : ℝ) * wInit ^ 2 := by
  let s := alg4EpochState wInit hInit bSeq
  have hs0_ne : (alg4EpochState wInit hInit bSeq 0).2.1 ≠ 0 := by
    rw [alg4EpochState_zero]; exact hv0
  rcases hu0 with ⟨u₀, hu0_lo, hu0_hi, hd0⟩
  have hs0_d : (alg4EpochState wInit hInit bSeq 0).2.2.1 =
      u₀ * (alg4EpochState wInit hInit bSeq 0).2.1 := by
    rw [alg4EpochState_zero]; exact hd0
  obtain ⟨r10, _, u2, hr10_lo, hr10_hi, _, _, _, _, hs1_v, _, hs1_d, hs2_v, hv2, hu2_lo, hu2_hi,
      hd2, _, hv2_sq, _⟩ :=
    alg4_two_step_gen (wInit := wInit) (hInit := hInit) (bSeq := bSeq) (k := 0) rfl (by omega)
      hs0_ne hu0_lo hu0_hi hs0_d
  obtain ⟨r12, _, u4, hr12_lo, hr12_hi, _, _, _, _, hs3_v, _, hs3_d, hs4_v, hv4, hu4_lo, hu4_hi,
      hd4, _, hv4_sq, _⟩ := alg4_two_step_gen (k := 2) rfl (by omega) hv2 hu2_lo hu2_hi hd2
  obtain ⟨r14, _, u6, hr14_lo, hr14_hi, _, _, _, _, hs5_v, _, hs5_d, hs6_v, _, hu6_lo, hu6_hi,
      hd6, _, hv6_sq, _⟩ := alg4_two_step_gen (k := 4) rfl (by omega) hv4 hu4_lo hu4_hi hd4
  let v₀ := (s 0).2.1
  have hv_half : ∀ a b : ℝ, ‖a‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖b‖ ^ 2 → |a| ≤ (1 / 2 : ℝ) * |b| :=
    fun a b h ↦ by
      simp only [Real.norm_eq_abs, sq_abs] at h
      exact (abs_le_of_sq_le_sq' (by rw [sq_abs, mul_pow, sq_abs]; linarith only [h])
        (mul_nonneg (by norm_num) (abs_nonneg _))).2
  have hv2_le : |(s 2).2.1| ≤ (1 / 2 : ℝ) * |v₀| := hv_half _ _ hv2_sq
  have hv4_le : |(s 4).2.1| ≤ (1 / 4 : ℝ) * |v₀| := by
    have h1 := hv_half _ _ hv4_sq
    linarith only [h1, hv2_le]
  have hv6_le : |(s 6).2.1| ≤ (1 / 8 : ℝ) * |v₀| := by
    have h1 := hv_half _ _ hv6_sq
    linarith only [h1, hv4_le]
  have hb6 := nineQuadBatchAvg_bounds (bSeq 6)
  set r16 := 1 + (1 / 5 : ℝ) * nineQuadBatchAvg (bSeq 6) * u6
  have hr16_lo : 23 / 50 ≤ r16 := by
    dsimp only [r16]; nlinarith only [hb6.1, hb6.2, hu6_lo, hu6_hi]
  have hr16_hi : r16 ≤ 77799 / 100000 := by
    dsimp only [r16]; nlinarith only [hb6.1, hb6.2, hu6_lo, hu6_hi]
  have hv7_eq : (s 7).2.1 = r16 * (s 6).2.1 := by
    dsimp only [s]; rw [alg4EpochState_succ, alg4Step_eq]; dsimp only
    rw [show (s 6).1 + (1 / 5 : ℝ) * (s 6).2.2.1 - (s 6).1 = (1 / 5 : ℝ) * (s 6).2.2.1 by ring,
      hd6]; dsimp only [r16]; ring
  have hv7_le : |(s 7).2.1| ≤ (1 / 10 : ℝ) * |v₀| := by
    have hr16_nonneg : 0 ≤ r16 := (by norm_num : (0 : ℝ) ≤ 23 / 50).trans hr16_lo
    rw [hv7_eq, abs_mul, abs_of_nonneg hr16_nonneg]
    have hmul : r16 * |(s 6).2.1| ≤ (77799 / 100000 : ℝ) * ((1 / 8 : ℝ) * |v₀|) :=
      mul_le_mul hr16_hi hv6_le (abs_nonneg _) (by norm_num)
    nlinarith only [hmul, abs_nonneg v₀]
  have hd_u_le : ∀ u x y c : ℝ, -6 / 5 ≤ u → u ≤ -1 / 2 → x = u * y → |y| ≤ c * |v₀| →
      |x| ≤ (6 / 5 : ℝ) * c * |v₀| := fun u x y c hu1 hu2 hx hy ↦ by
    rw [hx, abs_mul]
    have hab : |u| ≤ 6 / 5 := abs_le.2 ⟨by linarith only [hu1], by linarith only [hu2]⟩
    have hmul : |u| * |y| ≤ (6 / 5 : ℝ) * (c * |v₀|) :=
      mul_le_mul hab hy (abs_nonneg _) (by norm_num)
    linarith only [hmul]
  have hd_r_le : ∀ r x y c : ℝ, 0 ≤ r → r ≤ 78 / 100 → x = -(r * y) → |y| ≤ c * |v₀| →
      |x| ≤ (78 / 100 : ℝ) * c * |v₀| := fun r x y c hr0 hr1 hx hy ↦ by
    rw [hx, abs_neg, abs_mul, abs_of_nonneg hr0]
    have hmul : r * |y| ≤ (78 / 100 : ℝ) * (c * |v₀|) :=
      mul_le_mul hr1 hy (abs_nonneg _) (by norm_num)
    linarith only [hmul]
  have hr10_nonneg : 0 ≤ r10 := (by norm_num : (0 : ℝ) ≤ 23 / 50).trans hr10_lo
  have hr12_nonneg : 0 ≤ r12 := (by norm_num : (0 : ℝ) ≤ 23 / 50).trans hr12_lo
  have hr14_nonneg : 0 ≤ r14 := (by norm_num : (0 : ℝ) ≤ 23 / 50).trans hr14_lo
  have hv0_one : |(s 0).2.1| ≤ 1 * |v₀| := (one_mul |v₀|).ge
  have hd0_le := hd_u_le u₀ (s 0).2.2.1 (s 0).2.1 1 hu0_lo hu0_hi
    (by dsimp only [s]; rw [alg4EpochState_zero]; exact hd0) hv0_one
  have hd1_le := hd_r_le r10 (s 1).2.2.1 (s 0).2.1 1 hr10_nonneg (by linarith only [hr10_hi])
    (by rw [hs1_d, hs1_v]) hv0_one
  have hd2_le := hd_u_le u2 (s 2).2.2.1 (s 2).2.1 (1 / 2) hu2_lo hu2_hi hd2 hv2_le
  have hd3_le := hd_r_le r12 (s 3).2.2.1 (s 2).2.1 (1 / 2) hr12_nonneg (by linarith only [hr12_hi])
    (by rw [hs3_d, hs3_v]) hv2_le
  have hd4_le := hd_u_le u4 (s 4).2.2.1 (s 4).2.1 (1 / 4) hu4_lo hu4_hi hd4 hv4_le
  have hd5_le := hd_r_le r14 (s 5).2.2.1 (s 4).2.1 (1 / 4) hr14_nonneg (by linarith only [hr14_hi])
    (by rw [hs5_d, hs5_v]) hv4_le
  have hd6_le := hd_u_le u6 (s 6).2.2.1 (s 6).2.1 (1 / 8) hu6_lo hu6_hi hd6 hv6_le
  have hsum_abs : ∑ j ∈ Finset.range 7, |(s j).2.2.1| ≤ 4 * |v₀| := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    linarith only [hd0_le, hd1_le, hd2_le, hd3_le, hd4_le, hd5_le, hd6_le, abs_nonneg v₀]
  have herr7 : |(s 7).2.1 - nineQuadAvg * (s 7).1| ≤ (1 / 5 : ℝ) * (299 / 11250) * (4 * |v₀|) := by
    rw [alg4_sarah_err_exact]
    calc |∑ j ∈ Finset.range 7, (1 / 5 : ℝ) * (nineQuadBatchAvg (bSeq j) - nineQuadAvg) *
          (s j).2.2.1|
        ≤ ∑ j ∈ Finset.range 7, |(1 / 5 : ℝ) * (nineQuadBatchAvg (bSeq j) - nineQuadAvg) *
            (s j).2.2.1| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range 7, (1 / 5 : ℝ) * (299 / 11250) * |(s j).2.2.1| := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 5)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (abs_le.2 (nineQuadBatchAvg_sub_avg_bounds (bSeq j))) (by norm_num)) (abs_nonneg _)
      _ = (1 / 5 : ℝ) * (299 / 11250) * ∑ j ∈ Finset.range 7, |(s j).2.2.1| := by
          rw [← Finset.mul_sum]
      _ ≤ (1 / 5 : ℝ) * (299 / 11250) * (4 * |v₀|) :=
          mul_le_mul_of_nonneg_left hsum_abs (by norm_num)
  have havg_pos : 0 < nineQuadAvg := by rw [nineQuadAvg_def]; norm_num
  have htri : nineQuadAvg * |(s 7).1| ≤ |(s 7).2.1| + |(s 7).2.1 - nineQuadAvg * (s 7).1| := by
    have h1 : nineQuadAvg * |(s 7).1| = |(s 7).2.1 - ((s 7).2.1 - nineQuadAvg * (s 7).1)| := by
      have h2 : (s 7).2.1 - ((s 7).2.1 - nineQuadAvg * (s 7).1) = nineQuadAvg * (s 7).1 := by ring
      rw [h2, abs_mul, abs_of_pos havg_pos]
    exact h1 ▸ abs_sub _ _
  have hw7_abs : |(s 7).1| ≤ (1 / 4 : ℝ) * |wInit| := by
    have hv0_eq : |v₀| = nineQuadAvg * |wInit| := by
      dsimp only [v₀, s]; rw [alg4EpochState_zero, abs_mul, abs_of_pos havg_pos]
    have hmul : nineQuadAvg * |(s 7).1| ≤ nineQuadAvg * ((1 / 4 : ℝ) * |wInit|) := by
      have h1 : |(s 7).2.1| + |(s 7).2.1 - nineQuadAvg * (s 7).1| ≤ (1 / 4 : ℝ) * |v₀| := by
        linarith only [hv7_le, herr7, abs_nonneg v₀]
      linarith only [htri, h1, hv0_eq]
    exact le_of_mul_le_mul_left hmul havg_pos
  have hsq : (s 7).1 ^ 2 ≤ ((1 / 4 : ℝ) * |wInit|) ^ 2 := by
    rw [← sq_abs (s 7).1, sq, sq]
    exact mul_self_le_mul_self (abs_nonneg _) hw7_abs
  rw [mul_pow, sq_abs] at hsq; linarith only [hsq, sq_nonneg wInit]

/-- Non-degenerate multi-epoch (`s = 2`, `m = 7`, `b = 8 < n = 9`, `t = 2`, `q = 3`, `L = 12 / 5`,
`η₁ = η₂ = 2 / 5`, `γ = 1 / 2`, `c₂ = 3 / 5`, `α = 4`, `βHat = 1 / 4`, `h 0 = ∇f (w 0 0)`,
`h 1 = v 0 7`, `σ = 3 / 5 > 0`, `τ = 10`, `0 < β_k`) joint witness for `Algorithm 4`
(`theorem3_alg4_sharp`, `theorem3_alg4`, and `theorem4_repaired_smooth`) on `nineQuad`. -/
theorem alg4_smooth_joint_witness :
    let μ := epochProdMeasure 2 7 9 (by omega)
    let η : ℕ → ℕ → ((Fin 2 × Fin 7) → Fin 9) → ℝ≥0 := fun _ _ _ ↦ ⟨2 / 5, by norm_num⟩
    HasAvgSmoothGrad (12 / 5) nineQuadObj nineQuadGrad ∧
    (0 : ℝ) < 3 / 5 ∧
    (∀ e < 2, ∀ k ∈ switchingConjSteps 7 2, ∀ ω, alg4D e k ω ≠ -alg4V e k ω) ∧
    (∀ e < 2, ∀ k ∈ switchingConjSteps 7 2, ∀ ω, 0 < alg4Beta e k ω) ∧
    (((7 + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range 8,
        ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad nineQuadGrad) (0 : ℝ → EReal)
          (η 1 k ω) (alg4W 1 k ω)‖ ^ 2 ∂μ ≤
      1 / (((7 : ℝ) + 1) * (1 / 2) * (2 / 5) ^ 2) *
        ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj nineQuadObj) (0 : ℝ → EReal)
            (alg4W 1 0 ω) -
          TauCeti.compositeObj (TauCeti.finiteSumObj nineQuadObj) (0 : ℝ → EReal) 0) ∂μ +
      scgXiSt 7 3 4 (1 / 4) (2 / 5) (2 / 5) *
        ∫ ω, ‖TauCeti.finiteSumGrad nineQuadGrad (alg4W 1 0 ω)‖ ^ 2 ∂μ +
      (scgCSt 3 4 (1 / 4) 10 (3 / 5) / 2) * scgXiSt 7 3 4 (1 / 4) (2 / 5) (2 / 5)) ∧
    (((7 + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range 8,
        ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad nineQuadGrad) (0 : ℝ → EReal)
          (η 1 k ω) (alg4W 1 k ω)‖ ^ 2 ∂μ ≤
      (scgXiSt 7 3 4 (1 / 4) (2 / 5) (2 / 5) * (1 - 1 / 4) ^ 2) /
          ((1 / 2) * (1 + 2 * (2 / 5 : ℝ) ^ 2) * (1 / 4) ^ 2 * (1 - (1 / 4 : ℝ) ^ 3) ^ 2) *
        ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj nineQuadObj) (0 : ℝ → EReal)
            (alg4W 1 0 ω) -
          TauCeti.compositeObj (TauCeti.finiteSumObj nineQuadObj) (0 : ℝ → EReal) 0) ∂μ +
      scgXiSt 7 3 4 (1 / 4) (2 / 5) (2 / 5) *
        ∫ ω, ‖TauCeti.finiteSumGrad nineQuadGrad (alg4W 1 0 ω)‖ ^ 2 ∂μ +
      scgCSt 3 4 (1 / 4) 10 (3 / 5) * scgXiSt 7 3 4 (1 / 4) (2 / 5) (2 / 5)) ∧
    (let δStMax := (Finset.range 2).sup' (Finset.nonempty_range_iff.2 (by omega))
        (fun k ↦ ((1 - (1 / 4 : ℝ)) ^ 2 * (1 + 1 / 4)) /
            ((1 / 2) * 4 * (1 + 2 * (2 / 5 : ℝ) ^ 2) * (1 / 4) ^ 2 * (1 - (1 / 4 : ℝ) ^ 3)) *
          ∫ ω, (TauCeti.finiteSumObj nineQuadObj (alg4WTilde k ω) -
            TauCeti.finiteSumObj nineQuadObj 0) ∂μ);
      let ΔSt := scgXiSt 7 3 4 (1 / 4) (2 / 5) (2 / 5) *
          (δStMax + scgCSt 3 4 (1 / 4) 10 (3 / 5)) /
        (1 - scgXiSt 7 3 4 (1 / 4) (2 / 5) (2 / 5));
      ∫ ω, ‖TauCeti.finiteSumGrad nineQuadGrad (alg4WTilde 2 ω)‖ ^ 2 ∂μ - ΔSt ≤
        (scgXiSt 7 3 4 (1 / 4) (2 / 5) (2 / 5)) ^ 2 *
          (∫ ω, ‖TauCeti.finiteSumGrad nineQuadGrad (alg4WTilde 0 ω)‖ ^ 2 ∂μ - ΔSt)) := by
  dsimp only
  let μ := epochProdMeasure 2 7 9 (by omega); let ℱ := epochFiltration 2 7 9
  let η : ℕ → ℕ → ((Fin 2 × Fin 7) → Fin 9) → ℝ≥0 := fun _ _ _ ↦ ⟨2 / 5, by norm_num⟩
  let y : ℕ → ℕ → ((Fin 2 × Fin 7) → Fin 9) → ℝ :=
    fun e k ω ↦ alg4W e k ω + (2 / 5 : ℝ) • alg4D e k ω
  have hconj_eq : ∀ e < 2, ∀ ω,
      (∀ k ∈ switchingConjSteps 7 2,
        0 < (1 / 4 : ℝ) * betaFR (alg4V e (k - 2) ω) (alg4V e k ω) ∧
        ‖alg4V e k ω‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖alg4V e (k - 2) ω‖ ^ 2 ∧
        |⟪alg4V e k ω, alg4D e (k - 2) ω⟫_ℝ| ≤
          -(3 / 5 : ℝ) * ⟪alg4V e (k - 2) ω, alg4D e (k - 2) ω⟫_ℝ ∧
        alg4D e (k - 2) ω ≠ 0) := fun e he ω ↦ by
    rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
    · exact alg4Epoch_conj_props (wInit := 100) (hInit := nineQuadAvg * 100)
        (by rw [nineQuadAvg_def]; norm_num) ⟨-1, by norm_num, by norm_num, by ring⟩
    · obtain ⟨_, _, _, hw7_pos, hu1, _⟩ := alg4Epoch0_bounds ω
      simp only [alg4V, alg4D, ← alg4W_zero_seven, ← alg4V_zero_seven]
      exact alg4Epoch_conj_props (wInit := alg4W 0 7 ω) (hInit := alg4V 0 7 ω)
        (mul_ne_zero (by rw [nineQuadAvg_def]; norm_num) hw7_pos.ne') hu1
  have hβ_pos : ∀ e < 2, ∀ k ∈ switchingConjSteps 7 2, ∀ ω, 0 < alg4Beta e k ω :=
    fun e he k hk ω ↦ (hconj_eq e he ω k hk).1
  have hd_conj : ∀ e < 2, ∀ k ∈ switchingConjSteps 7 2, ∀ ω,
      alg4D e k ω = -alg4V e k ω + alg4Beta e k ω • alg4D e (k - 2) ω := fun e _ k hk ω ↦ by
    rw [mem_switchingConjSteps] at hk
    rcases (by omega : k = 2 ∨ k = 4 ∨ k = 6) with rfl | rfl | rfl
    · exact alg4D_conj_step (m := 0) ⟨rfl, by omega⟩
    · exact alg4D_conj_step (m := 2) ⟨rfl, by omega⟩
    · exact alg4D_conj_step (m := 4) ⟨rfl, by omega⟩
  have hd_ne : ∀ e < 2, ∀ k ∈ switchingConjSteps 7 2, ∀ ω, alg4D e k ω ≠ -alg4V e k ω :=
    fun e he k hk ω ↦ by
      rw [hd_conj e he k hk ω]; intro h
      have h0 : alg4Beta e k ω • alg4D e (k - 2) ω = 0 := by linarith
      rcases smul_eq_zero.1 h0 with hb | hd
      · linarith [hβ_pos e he k hk ω]
      · exact (hconj_eq e he ω k hk).2.2.2 hd
  have hd_nonconj : ∀ e < 2, ∀ k ∈ Finset.Icc 1 7 \ switchingConjSteps 7 2, ∀ ω,
      alg4D e k ω = -alg4V e k ω := fun e _ k hk ω ↦ by
    rw [Finset.mem_sdiff, Finset.mem_Icc, mem_switchingConjSteps] at hk
    have hnot : ¬ (k % 2 = 0 ∧ k ≤ 6) := fun ⟨h1, h2⟩ ↦ hk.2 ⟨hk.1.1, h2, h1⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [alg4D, alg4V, alg4EpochState_succ, alg4Step_eq]; dsimp only
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
  have hβ_fr : ∀ e < 2, ∀ k ∈ switchingConjSteps 7 2, ∀ ω,
      |alg4Beta e k ω| ≤ betaFR (alg4V e (k - 2) ω) (alg4V e k ω) := fun _ _ _ _ _ ↦ by
    rw [alg4Beta, abs_of_nonneg (mul_nonneg (by norm_num) (betaFR_nonneg _ _))]
    exact mul_le_of_le_one_left (betaFR_nonneg _ _) (by norm_num)
  have hv_fr : ∀ e < 2, ∀ k ∈ switchingConjSteps 7 2, ∀ ω,
      ‖alg4V e k ω‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖alg4V e (k - 2) ω‖ ^ 2 :=
    fun e he k hk ω ↦ (hconj_eq e he ω k hk).2.1
  have hwolfe : ∀ e < 2, ∀ k ∈ switchingConjSteps 7 2, ∀ ω,
      |⟪alg4V e k ω, alg4D e (k - 2) ω⟫_ℝ| ≤
        -(3 / 5 : ℝ) * ⟪alg4V e (k - 2) ω, alg4D e (k - 2) ω⟫_ℝ :=
    fun e he k hk ω ↦ (hconj_eq e he ω k hk).2.2.1
  have hw : ∀ e < 2, ∀ k ∈ Finset.range 8, ∀ ω,
      alg4W e (k + 1) ω = scgMomentumStep (1 / 2) (alg4W e k ω) (y e k ω) := fun _ _ _ _ _ ↦ by
    rw [alg4W_succ]; dsimp only [y, scgMomentumStep_def]; rw [smul_eq_mul]; ring
  have hv0 : ∀ e < 2, ∀ ω, alg4V e 0 ω = TauCeti.finiteSumGrad nineQuadGrad (alg4W e 0 ω) :=
    fun _ _ _ ↦ by rw [alg4V_zero, nineQuadGrad_finiteSumGrad]
  have hv_step : ∀ e < 2, ∀ j < 7, ∀ ω, alg4V e (j + 1) ω = sarahGradUpdate nineQuadGrad
      (epochBatch e (j + 1) ω) (alg4W e j ω) (alg4W e (j + 1) ω) (alg4V e j ω) :=
    fun e he j hj ω ↦ by
      rw [epochBatch_succ_eq e j he hj ω, sarahGradUpdate_nineQuad_eraseCoordBatch,
        alg4V_succ, alg4W_succ, bSeqOf_apply_lt e he ω j hj, add_sub_cancel_left]
  have hd0 : ∀ e < 2, ∀ ω, alg4D e 0 ω = -alg4H e ω := fun e _ ω ↦ alg4D_zero e ω
  have hinit : ∀ e < 2, ∀ ω, -⟪alg4V e 0 ω, alg4D e 0 ω⟫_ℝ ≤
      (1 / (1 - (3 / 5 : ℝ))) * ‖alg4V e 0 ω‖ ^ 2 := fun e he ω ↦ by
    rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
    · simp only [alg4V, alg4D, alg4EpochState_zero, alg4EpochPair, RCLike.inner_apply,
        conj_trivial, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (nineQuadAvg * 100)]
    · exact (alg4Epoch0_bounds ω).2.2.2.2.2
  have hmart := alg4_martingale_variance
  have hσ : ∀ e < 2, ∫ ω, ‖TauCeti.finiteSumGrad nineQuadGrad (alg4W e 0 ω) - alg4H e ω‖ ^ 2 ∂μ ≤
      (3 / 5 : ℝ) ^ 2 := fun e he ↦ by
    rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
    · simp_rw [nineQuadGrad_finiteSumGrad, alg4W_zero, alg4H, alg4EpochPair, sub_self, norm_zero,
        zero_pow two_ne_zero]
      simp only [integral_zero]; positivity
    · exact hmart.1
  have hdev : ∀ e < 2, ∫ ω, |‖alg4D e 0 ω‖ ^ 2 - ‖alg4V e 0 ω‖ ^ 2| ∂μ ≤ (10 : ℝ) * (3 / 5) ^ 2 :=
    fun e he ↦ by
      rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
      · simp_rw [alg4D_zero, alg4V_zero, alg4W_zero, alg4H, alg4EpochPair, norm_neg, sub_self,
          abs_zero]
        simp only [integral_zero]; positivity
      · exact hmart.2
  have hB : ∀ e < 2, ∀ j < 7, IsUniformMiniBatchGiven μ (ℱ e (j + 1)) 8 (epochBatch e (j + 1)) :=
    fun e he j hj ↦ isUniformMiniBatchGiven_epochBatch e j he hj
  have hw_meas : ∀ e < 2, ∀ j ≤ 7, StronglyMeasurable[ℱ e j] (alg4W e j) :=
    fun e he j hj ↦ stronglyMeasurable_of_depends_on fun ω ω' hω ↦ by
      cases j with
      | zero =>
        rw [alg4W_zero, alg4W_zero]; exact congrArg Prod.fst (alg4EpochPair_depends_on e he ω ω' hω)
      | succ k =>
        have hp : alg4EpochPair e ω = alg4EpochPair e ω' :=
          alg4EpochPair_depends_on e he ω ω'
            (fun p hp ↦ hω p (coordUsed_mono 2 7 e (Nat.zero_le (k + 1)) hp))
        have hst : ∀ m ≤ k, alg4EpochState (alg4EpochPair e ω).1 (alg4EpochPair e ω).2
            (bSeqOf e ω) m =
            alg4EpochState (alg4EpochPair e ω').1 (alg4EpochPair e ω').2 (bSeqOf e ω') m := by
          intro m hm; induction m with
          | zero => simp [alg4EpochState_zero, hp]
          | succ m ih =>
            have hb : bSeqOf e ω m = bSeqOf e ω' m :=
              bSeqOf_depends_on e (k + 1) he hj ω ω' hω m (by omega)
            rw [alg4EpochState_succ, alg4EpochState_succ, ih (by omega), hb]
        rw [alg4W, alg4W, alg4EpochState_succ, alg4EpochState_succ, alg4Step_eq, alg4Step_eq,
          hst k le_rfl]
  have hv_meas : ∀ e < 2, ∀ j < 7, StronglyMeasurable[ℱ e (j + 1)] (alg4V e j) :=
    fun e he j hj ↦ stronglyMeasurable_of_depends_on fun ω ω' hω ↦ congrArg (fun s ↦ s.2.1)
      (alg4EpochState_depends_on e he (j + 1) (by omega) ω ω' hω j (Nat.lt_succ_self j))
  have hParam : Thm3ParamCond 9 8 7 ((7 - 1) / 2) (12 / 5) (1 / 2) (2 / 5) := by
    rw [thm3ParamCond_iff]; norm_num
  have hxi : scgXiSt 7 ((7 - 1) / 2) 4 (1 / 4) (2 / 5) (2 / 5) < 1 := by
    rw [scgXiSt_def]; norm_num
  have hα : phiAux (3 / 5) ≤ 4 := by rw [phiAux_def]; norm_num
  have hlsc : LowerSemicontinuous (0 : ℝ → EReal) := continuous_const.lowerSemicontinuous
  have hwStar0 : ∀ x, TauCeti.finiteSumObj nineQuadObj 0 ≤ TauCeti.finiteSumObj nineQuadObj x :=
    nineQuadObj_min_zero
  have hwStar_er : ∀ x, (0 : ℝ → EReal) x ≠ ⊤ →
      TauCeti.compositeObj (TauCeti.finiteSumObj nineQuadObj) 0 0 ≤
        TauCeti.compositeObj (TauCeti.finiteSumObj nineQuadObj) 0 x := fun x _ ↦ by
    simpa [TauCeti.compositeObj_zero_right] using nineQuadObj_min_zero x
  have hy_eq : ∀ k ∈ Finset.range 8, ∀ ω, y 1 k ω =
      scgProxStep (0 : ℝ → EReal) ⟨2 / 5, by norm_num⟩ (alg4W 1 k ω) (alg4D 1 k ω) :=
    fun _ _ _ ↦ (scgProxStep_zero_regularizer ⟨2 / 5, by norm_num⟩ _ _).symm
  have hη₂_pos : (0 : ℝ≥0) < ⟨2 / 5, by norm_num⟩ := by change (0 : ℝ) < 2 / 5; norm_num
  have hwTilde_succ := nineQuad_hwTilde_succ (wTilde := alg4WTilde) (w := alg4W) fun e _ ω ↦ by
    rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
    · rw [alg4WTilde, alg4EpochPair, alg4PairStep_eq, alg4W_zero, alg4EpochPair]
      exact alg4Epoch_w7_contraction (wInit := 100) (hInit := nineQuadAvg * 100)
        (bSeq := bSeqOf 0 ω) (by rw [nineQuadAvg_def]; norm_num)
        ⟨-1, by norm_num, by norm_num, by ring⟩
    · obtain ⟨_, _, _, hw7_pos, hu1, _⟩ := alg4Epoch0_bounds ω
      rw [alg4WTilde, alg4EpochPair, alg4PairStep_eq, alg4W_one_zero,
        ← alg4W_zero_seven, ← alg4V_zero_seven]
      exact alg4Epoch_w7_contraction (wInit := alg4W 0 7 ω) (hInit := alg4V 0 7 ω)
        (bSeq := bSeqOf 1 ω) (mul_ne_zero (by rw [nineQuadAvg_def]; norm_num) hw7_pos.ne') hu1
  refine ⟨hasAvgSmoothGrad_nineQuad_12_5, by norm_num, hd_ne, hβ_pos, ?_, ?_, ?_⟩
  · exact theorem3_alg4_sharp (μ := μ) (n := 9) (b := 8) (m := 7) (t := 2) (L := 12 / 5)
      (γ := 1 / 2) (η₁ := 2 / 5) (c₂ := 3 / 5) (α := 4) (βHat := 1 / 4) (η₂ := 2 / 5) (τ := 10)
      (σ := 3 / 5) (wStar := 0) (φ := 0) (ℱ := ℱ 1) (w := alg4W 1) (y := y 1) (d := alg4D 1)
      (v := alg4V 1) (η := η 1) (B := epochBatch 1) (β := alg4Beta 1) (h := alg4H 1) (by omega)
      (by omega) (by omega) (by omega) (by omega) hasAvgSmoothGrad_nineQuad_12_5 isProper_zero_er
      hlsc convex_epigraph_zero_er hwStar_er (by simp) (by norm_num) (by norm_num) (by norm_num)
      (fun _ _ _ ↦ le_rfl) (by norm_num) (by norm_num) hα (by norm_num) (by norm_num)
      (fun _ ↦ by simp) hy_eq (hw 1 (by omega)) (hv0 1 (by omega)) (hv_step 1 (by omega))
      (hd_conj 1 (by omega)) (hd_nonconj 1 (by omega)) (hβ_fr 1 (by omega)) (hv_fr 1 (by omega))
      (hwolfe 1 (by omega)) (hB 1 (by omega)) (hw_meas 1 (by omega)) (hv_meas 1 (by omega))
      (epochProd_memLp _) (fun _ _ ↦ epochProd_memLp _) (epochProd_integrable _)
      (epochProd_integrable _) (fun _ _ ↦ epochProd_integrable _) (fun _ _ _ ↦ le_rfl)
      hParam (hd0 1 (by omega)) (hinit 1 (by omega)) (hσ 1 (by omega)) (hdev 1 (by omega))
      (epochProd_memLp _) (fun _ _ ↦ epochProd_integrable _)
  · exact theorem3_alg4 (μ := μ) (n := 9) (b := 8) (m := 7) (t := 2) (L := 12 / 5) (γ := 1 / 2)
      (η₁ := 2 / 5) (c₂ := 3 / 5) (α := 4) (βHat := 1 / 4) (η₂ := 2 / 5) (τ := 10) (σ := 3 / 5)
      (wStar := 0) (φ := 0) (ℱ := ℱ 1) (w := alg4W 1) (y := y 1) (d := alg4D 1) (v := alg4V 1)
      (η := η 1) (B := epochBatch 1) (β := alg4Beta 1) (h := alg4H 1) (by omega) (by omega)
      (by omega) (by omega) (by omega) hasAvgSmoothGrad_nineQuad_12_5 isProper_zero_er hlsc
      convex_epigraph_zero_er hwStar_er (by simp) (by norm_num) (by norm_num) (by norm_num)
      (fun _ _ _ ↦ le_rfl) (by norm_num) (by norm_num) hα (by norm_num) (by norm_num)
      (fun _ ↦ by simp) hy_eq (hw 1 (by omega)) (hv0 1 (by omega)) (hv_step 1 (by omega))
      (hd_conj 1 (by omega)) (hd_nonconj 1 (by omega)) (hβ_fr 1 (by omega)) (hv_fr 1 (by omega))
      (hwolfe 1 (by omega)) (hB 1 (by omega)) (hw_meas 1 (by omega)) (hv_meas 1 (by omega))
      (epochProd_memLp _) (fun _ _ ↦ epochProd_memLp _) (epochProd_integrable _)
      (epochProd_integrable _) (fun _ _ ↦ epochProd_integrable _) (fun _ _ _ ↦ le_rfl)
      hParam (hd0 1 (by omega)) (hinit 1 (by omega)) (hσ 1 (by omega)) (hdev 1 (by omega))
      (epochProd_memLp _) (fun _ _ ↦ epochProd_integrable _)
  · exact theorem4_repaired_smooth (μ := μ) (n := 9) (b := 8) (m := 7) (t := 2) (s := 2)
      (L := 12 / 5) (γ := 1 / 2) (η₁ := 2 / 5) (c₂ := 3 / 5) (α := 4) (βHat := 1 / 4)
      (τ := 10) (σ := 3 / 5) (η₂ := ⟨2 / 5, by norm_num⟩) (wStar := 0) (wTilde := alg4WTilde)
      (w := alg4W) (y := y) (d := alg4D) (v := alg4V) (η := η) (B := epochBatch) (β := alg4Beta)
      (h := alg4H) (ℱ := ℱ) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hasAvgSmoothGrad_nineQuad_12_5 (by norm_num) (by norm_num) (by norm_num) hParam (by norm_num)
      (by norm_num) hα (by norm_num) (by norm_num) hxi (fun e _ ω ↦ alg4W_zero e ω)
      (fun _ _ _ _ _ ↦ le_rfl) (fun _ _ _ _ _ ↦ le_rfl) hw hv0 hv_step hd0 hd_conj hd_nonconj
      hβ_fr hv_fr hwolfe hinit hσ hdev hB hw_meas hv_meas (fun _ _ ↦ epochProd_memLp _)
      (fun _ _ _ _ ↦ epochProd_memLp _) (fun _ _ ↦ epochProd_memLp _)
      (fun _ _ _ _ ↦ epochProd_integrable _) hη₂_pos hwStar0 hwTilde_succ
      (fun _ _ _ _ _ ↦ rfl) (fun _ _ ↦ epochProd_integrable _)
      (fun _ _ ↦ epochProd_integrable _) (fun _ _ _ _ ↦ epochProd_integrable _)

end Alg4IntervalAndMartingale

end Papers.arxiv_2310_13251

end
