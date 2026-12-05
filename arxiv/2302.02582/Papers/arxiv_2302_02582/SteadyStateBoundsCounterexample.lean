module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subrata Dey, S Ghorai, Malay Banerjee,
   "Analytical detection of stationary and dynamic patterns in a prey-predator model with
   reproductive Allee effect in prey growth", arXiv:2302.02582v1,
   https://arxiv.org/abs/2302.02582, DOI: https://doi.org/10.1007/s00285-023-01957-x. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_02582/README.md.
-/

public import Papers.arxiv_2302_02582.Defs
public import Papers.arxiv_2302_02582.SteadyStateBoundsContraction

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Counterexample to Proposition 1's Pointwise Predator Bound (§3.3.1)

This module proves the Banach contraction fixed point for `mapT` on `closedBall (0 : StateSpace)
rBall` (`exists_fixedPoint_mapT`), reconstructs a strictly positive, spatially non-constant `C²`
coexisting Neumann steady state `(u, v)` of `IsNeumannSteadyState`, and refutes Proposition 1's
printed pointwise bound `v(x) < M^* = steadyStatePredatorBound σ η γ` (`main.tex` line 516 &
line 529, where the `+ 1 / d` term of line 528 was dropped).

Taking `τ = 1 / 10`, `σ = 4`, `η = 1 - τ¹⁶`, `γ = 2`, `β = 1`, `α = 1 / 2 - τ¹⁰`, `d = 800`, and
`L = 80000 * π`, the spatial rescaling `θ = x / 80000 ∈ [0, π]` and amplitude ansatz
`u(x) = 1 / 2 + τ¹⁰ * Φ(θ)`, `v(x) = τ¹⁶ * (1 + τ⁴ * Ψ(θ))` satisfy `v(0) > M^*`.

## Main declarations

* `exists_fixedPoint_mapT`: existence of a fixed point `z ∈ closedBall 0 rBall` of `mapT`.
* `exists_coexisting_neumannSteadyState_gt_predatorBound`: genuine-carrier counterexample showing
  a strictly positive `C²` Neumann steady state with `steadyStatePredatorBound σ η γ < v 0` and
  interior violation `∃ x ∈ Ioo 0 L, steadyStatePredatorBound σ η γ < v x`.
* `not_forall_coexisting_neumannSteadyState_lt_predatorBound`: explicit refutation of
  Proposition 1's printed pointwise bound on `(0, L)`.
-/

public section

open Metric NNReal Real Set
open scoped ENNReal

noncomputable section

namespace Papers.arxiv_2302_02582

open scoped Papers.arxiv_2302_02582

/-! ### 1. Zero-Point Residual Bound and Contraction Fixed Point for `mapT` -/

private def kLip : ℝ≥0 := ⟨3 / 5, by norm_num⟩

private lemma kLip_coe : (kLip : ℝ) = 3 / 5 := by rfl

private lemma state_zero_bounds :
    statePhi 0 = Phi0Seq ∧ statePsi 0 = Psi0Seq ∧ stateQ 0 = Q0Seq ∧
      ‖stateH 0‖ ≤ 422 / 100 ∧ ‖remR1 0‖ ≤ 3 / 1000000 ∧
      ‖remR2 0 - (τR ^ 4) • paSeq‖ ≤ 2 / 1000000 := by
  have hP0 : statePhi 0 = Phi0Seq := by rw [statePhi_def, Prod.fst_zero, add_zero]
  have hS0 : statePsi 0 = Psi0Seq := by
    rw [statePsi_def, Prod.snd_zero, Prod.fst_zero, smul_zero, add_zero]
  have hQ0 : stateQ 0 = Q0Seq := by
    rw [stateQ_def, Prod.snd_zero, Prod.snd_zero, smul_zero, add_zero]
  have hs : ‖cosUnit 0 + (τR ^ 4) • Psi0Seq‖ ≤ 11 / 10 := by
    refine (norm_add_le _ _).trans ?_
    rw [cosUnit_norm, norm_smul_pos (τR_pow_nonneg 4), Psi0Seq_norm, τR_def]; norm_num
  have hH0_norm : ‖stateH 0‖ ≤ 422 / 100 := by
    have hH0 : stateH 0 = (Phi0Seq - cosUnit 0) + (τR ^ 6) • (cosUnit 0 + (τR ^ 4) • Psi0Seq) := by
      rw [stateH_def, hP0, hS0]
    have h1 : ‖Phi0Seq - cosUnit 0‖ ≤ 421 / 100 :=
      (norm_sub_le _ _).trans (by rw [Phi0Seq_norm, cosUnit_norm]; norm_num)
    have h2 : ‖(τR ^ 6) • (cosUnit 0 + (τR ^ 4) • Psi0Seq)‖ ≤ 1 / 100000 :=
      (norm_smul_le_of_nonneg (τR_pow_nonneg 6) hs).trans (by rw [τR_def]; norm_num)
    exact hH0 ▸ (norm_add_le _ _).trans (by linarith)
  have hP2 : ‖Phi0Seq ⋆ Phi0Seq‖ ≤ (321 / 100) ^ 2 :=
    (cosConv_norm_le _ _).trans (by rw [Phi0Seq_norm]; norm_num)
  have hP3 : ‖(Phi0Seq ⋆ Phi0Seq) ⋆ Phi0Seq‖ ≤ (321 / 100) ^ 3 :=
    (cosConv_norm_le _ _).trans
      ((mul_le_mul hP2 (by rw [Phi0Seq_norm]) (norm_nonneg _) (by norm_num)).trans (by norm_num))
  have hPS : ‖Phi0Seq ⋆ Psi0Seq‖ ≤ (321 / 100) * (25317 / 1250) :=
    (cosConv_norm_le _ _).trans (by rw [Phi0Seq_norm, Psi0Seq_norm])
  have hQS : ‖Q0Seq ⋆ Psi0Seq‖ ≤ (421 / 100) * (25317 / 1250) :=
    (cosConv_norm_le _ _).trans (by rw [Q0Seq_norm, Psi0Seq_norm])
  have hPQ : ‖Phi0Seq ⋆ Q0Seq‖ ≤ (321 / 100) * (421 / 100) :=
    (cosConv_norm_le _ _).trans (by rw [Phi0Seq_norm, Q0Seq_norm])
  have hPQS : ‖(Phi0Seq ⋆ Q0Seq) ⋆ Psi0Seq‖ ≤ (321 / 100) * (421 / 100) * (25317 / 1250) :=
    (cosConv_norm_le _ _).trans
      (mul_le_mul hPQ (by rw [Psi0Seq_norm]) (norm_nonneg _) (by norm_num))
  have hR1_0_norm : ‖remR1 0‖ ≤ 3 / 1000000 := by
    let u1 := -((1 / 2 : ℝ) * τR ^ 6) • Q0Seq
    let u2 := -((τR ^ 10) • ((4 : ℝ) • ((Phi0Seq ⋆ Phi0Seq) ⋆ Phi0Seq) + Phi0Seq ⋆ Psi0Seq +
        (1 / 2 : ℝ) • (Q0Seq ⋆ Psi0Seq)))
    let u3 := -((τR ^ 16) • (Phi0Seq ⋆ Q0Seq))
    let u4 := -((τR ^ 20) • ((Phi0Seq ⋆ Q0Seq) ⋆ Psi0Seq))
    have hrem : remR1 0 = u1 + u2 + u3 + u4 := cosSeq_ext fun _ ↦ by
      simp only [u1, u2, u3, u4, remR1_def, hP0, hS0, hQ0, cosAt_add, cosAt_sub, cosAt_neg,
        cosAt_smul]
      ring
    have hu1 : ‖u1‖ ≤ (1 / 2 : ℝ) * τR ^ 6 * (421 / 100) := by
      dsimp only [u1]
      rw [norm_neg_smul_pos (mul_nonneg (by norm_num) (τR_pow_nonneg 6)), Q0Seq_norm]
    have hu2 : ‖u2‖ ≤ τR ^ 10 * (4 * (321 / 100) ^ 3 + (321 / 100) * (25317 / 1250) +
        (1 / 2 : ℝ) * ((421 / 100) * (25317 / 1250))) := by
      dsimp only [u2]; rw [norm_neg, norm_smul_pos (τR_pow_nonneg 10)]
      have h4p := norm_smul_le_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) hP3
      have hqs := norm_smul_le_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hQS
      exact mul_le_mul_of_nonneg_left ((norm_add3_le _ _ _).trans (by linarith)) (τR_pow_nonneg 10)
    have hu3 : ‖u3‖ ≤ τR ^ 16 * ((321 / 100) * (421 / 100)) := by
      dsimp only [u3]; rw [norm_neg]; exact norm_smul_le_of_nonneg (τR_pow_nonneg 16) hPQ
    have hu4 : ‖u4‖ ≤ τR ^ 20 * ((321 / 100) * (421 / 100) * (25317 / 1250)) := by
      dsimp only [u4]; rw [norm_neg]; exact norm_smul_le_of_nonneg (τR_pow_nonneg 20) hPQS
    calc ‖remR1 0‖ ≤ ‖u1‖ + ‖u2‖ + ‖u3‖ + ‖u4‖ := hrem ▸ norm_add4_le u1 u2 u3 u4
      _ ≤ (1 / 2 : ℝ) * τR ^ 6 * (421 / 100) + τR ^ 10 * (4 * (321 / 100) ^ 3 +
            (321 / 100) * (25317 / 1250) + (1 / 2 : ℝ) * ((421 / 100) * (25317 / 1250))) +
          τR ^ 16 * ((321 / 100) * (421 / 100)) +
          τR ^ 20 * ((321 / 100) * (421 / 100) * (25317 / 1250)) := by linarith
      _ ≤ 3 / 1000000 := by rw [τR_def]; norm_num
  have hR2_rest_norm : ‖remR2 0 - (τR ^ 4) • paSeq‖ ≤ 2 / 1000000 := by
    let v1 := -(τR ^ 6) • (cosUnit 0 + (τR ^ 4) • Psi0Seq)
    let v2 := -((τR ^ 10) • (stateH 0 ⋆ Q0Seq))
    let v3 := (2 * τR ^ 10) • (Phi0Seq ⋆ Q0Seq)
    let v4 := (2 * τR ^ 14) • ((Phi0Seq ⋆ Q0Seq) ⋆ Psi0Seq)
    have heq : remR2 0 - (τR ^ 4) • paSeq = v1 + v2 + v3 + v4 := cosSeq_ext fun _ ↦ by
      simp only [v1, v2, v3, v4, remR2_def, paSeq_def, hP0, hS0, hQ0, Prod.fst_zero,
        Prod.snd_zero, smul_zero, add_zero, cosAt_add, cosAt_sub, cosAt_neg, cosAt_smul]
      ring
    have hv1 : ‖v1‖ ≤ 1 / 1000000 * (11 / 10) :=
      (norm_neg_smul_le_of_nonneg (τR_pow_nonneg 6) hs).trans (by rw [τR_def]; norm_num)
    have hv2 : ‖v2‖ ≤ τR ^ 10 * ((422 / 100) * (421 / 100)) := by
      dsimp only [v2]; rw [norm_neg]
      refine norm_smul_le_of_nonneg (τR_pow_nonneg 10) ((cosConv_norm_le _ _).trans ?_)
      rw [Q0Seq_norm]; exact mul_le_mul_of_nonneg_right hH0_norm (by norm_num)
    have hv3 : ‖v3‖ ≤ 2 * τR ^ 10 * ((321 / 100) * (421 / 100)) :=
      norm_smul_le_of_nonneg (by positivity) hPQ
    have hv4 : ‖v4‖ ≤ 2 * τR ^ 14 * ((321 / 100) * (421 / 100) * (25317 / 1250)) :=
      norm_smul_le_of_nonneg (by positivity) hPQS
    calc ‖remR2 0 - (τR ^ 4) • paSeq‖ ≤ ‖v1‖ + ‖v2‖ + ‖v3‖ + ‖v4‖ := heq ▸ norm_add4_le v1 v2 v3 v4
      _ ≤ 1 / 1000000 * (11 / 10) + τR ^ 10 * ((422 / 100) * (421 / 100)) +
          2 * τR ^ 10 * ((321 / 100) * (421 / 100)) +
          2 * τR ^ 14 * ((321 / 100) * (421 / 100) * (25317 / 1250)) := by linarith
      _ ≤ 2 / 1000000 := by rw [τR_def]; norm_num
  exact ⟨hP0, hS0, hQ0, hH0_norm, hR1_0_norm, hR2_rest_norm⟩

private lemma nextDa0_zero_le : |nextDa0 0| ≤ 73 / 100000 := by
  have hR2 := state_zero_bounds.2.2.2.2.2
  have heq : nextDa0 0 = -(τR ^ 4 * cosAt paSeq 0 + cosAt (remR2 0 - (τR ^ 4) • paSeq) 0) := by
    rw [nextDa0_def]; simp only [cosAt_sub, cosAt_smul]; ring
  have hr0 := (abs_cosAt_le_norm (remR2 0 - (τR ^ 4) • paSeq) 0).trans hR2
  calc |nextDa0 0|
      = |τR ^ 4 * cosAt paSeq 0 + cosAt (remR2 0 - (τR ^ 4) • paSeq) 0| := by rw [heq, abs_neg]
    _ ≤ |τR ^ 4 * cosAt paSeq 0| + |cosAt (remR2 0 - (τR ^ 4) • paSeq) 0| := abs_add_le _ _
    _ ≤ τR ^ 4 * (28741689 / 4000000) + 2 / 1000000 := by
        rw [abs_mul, abs_of_nonneg (τR_pow_nonneg 4), paSeq_zero,
          abs_of_pos (by norm_num : (0 : ℝ) < 28741689 / 4000000)]; linarith
    _ ≤ 73 / 100000 := by rw [τR_def]; norm_num

private lemma nextDa0_bound {z : StateSpace} (hz : z ∈ closedBall (0 : StateSpace) rBall) :
    |nextDa0 z| ≤ 1 / 1000 := by
  have h0 := (remR2_lip hz (mem_closedBall_self (by norm_num [rBall_def]))).2
  have h0' : |nextDa0 z - nextDa0 0| ≤ (56 / 10000 : ℝ) * ‖z‖ := by
    rw [nextDa0_def, nextDa0_def,
      show -cosAt (remR2 z) 0 - -cosAt (remR2 0) 0 = -cosAt (remR2 z - remR2 0) 0 by
        simp [cosAt_sub]; ring, abs_neg]
    simpa using h0
  have hz_norm : ‖z‖ ≤ rBall := by rwa [mem_closedBall_zero_iff] at hz
  have htri : |nextDa0 z| ≤ |nextDa0 z - nextDa0 0| + |nextDa0 0| := by
    simpa using abs_add_le (nextDa0 z - nextDa0 0) (nextDa0 0)
  have hbase := nextDa0_zero_le; rw [rBall_def] at hz_norm; linarith

private lemma mapT_zero_norm_le : ‖mapT 0‖ ≤ 13 / 1000 := by
  obtain ⟨_, hS0, hQ0, hH0_norm, hR1_0_norm, hR2_rest_norm⟩ := state_zero_bounds
  have hda0 := nextDa0_zero_le
  let remR2Rest : CosSeq := remR2 0 - (τR ^ 4) • paSeq
  have hR2_0_norm : ‖remR2 0‖ ≤ 5 / 1000 := by
    have heq : remR2 0 = (τR ^ 4) • paSeq + remR2Rest := by
      dsimp only [remR2Rest]; rw [add_comm, sub_add_cancel]
    calc ‖remR2 0‖ ≤ ‖(τR ^ 4) • paSeq‖ + ‖remR2Rest‖ := heq ▸ norm_add_le _ _
      _ = τR ^ 4 * (179041824 / 4000000) + ‖remR2Rest‖ := by
          rw [norm_smul_pos (τR_pow_nonneg 4), paSeq_norm_eq]
      _ ≤ 5 / 1000 := by rw [τR_def]; linarith
  have hdPhih0 : ‖nextDPhiHigh 0‖ ≤ 116 / 10000 := by
    have h00 : (0 : CosSeq) ⋆ (0 : CosSeq) = 0 := cosConv_zero_left 0
    have hrhs : nextDPhiHigh 0 = -applyP ((F0a0Seq - op4 ((τR ^ 4) • paSeq)) -
        (4 * nextDa0 0) • a0Seq + highPart (remR1 0) - op4 remR2Rest) := by
      have happ_eq : F0a0Seq - (2 : ℝ) • highPart (highPart 0 ⋆ highPart 0) -
          (4 * nextDa0 0) • (a0Seq + highPart 0) + highPart (remR1 0) - op4 (remR2 0) =
          (F0a0Seq - op4 ((τR ^ 4) • paSeq)) - (4 * nextDa0 0) • a0Seq +
            highPart (remR1 0) - op4 remR2Rest := by
        have hop : op4 (remR2 0) = op4 ((τR ^ 4) • paSeq) + op4 remR2Rest := by
          rw [op4_add]; congr 1; dsimp only [remR2Rest]; rw [add_comm, sub_add_cancel]
        rw [highPart_zero, h00, highPart_zero, smul_zero, sub_zero, add_zero, hop]
        exact cosSeq_ext fun _ ↦ by simp only [cosAt_sub, cosAt_add]; ring
      rw [nextDPhiHigh_def, Prod.fst_zero, linErr_zero, zero_sub, happ_eq]
    have hap_eq : applyP ((F0a0Seq - op4 ((τR ^ 4) • paSeq)) - (4 * nextDa0 0) • a0Seq +
          highPart (remR1 0) - op4 remR2Rest) =
        (applyP F0a0Seq - applyP (op4 ((τR ^ 4) • paSeq))) -
          (4 * nextDa0 0) • applyP a0Seq +
          applyP (highPart (remR1 0)) - applyP (op4 remR2Rest) := by
      rw [← applyP_sub, ← applyP_add, ← applyP_sub, ← applyP_sub, applyP_smul]
    have h12 : ‖applyP F0a0Seq - applyP (op4 ((τR ^ 4) • paSeq))‖ ≤ 39 / 10000 + 45 / 10000 :=
      (norm_sub_le _ _).trans (add_le_add applyP_F0a0Seq_norm_le applyP_op4_pa_tau4_norm_le)
    have h3 : ‖(4 * nextDa0 0) • applyP a0Seq‖ ≤ 4 * (73 / 100000) * (218095 / 200000) := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        applyP_a0Seq_norm]; gcongr
    have h4 : ‖applyP (highPart (remR1 0))‖ ≤ (649 / 1000 : ℝ) * (3 / 1000000) :=
      (applyP_norm_le _).trans
        (mul_le_mul_of_nonneg_left ((highPart_norm_le _).trans hR1_0_norm) (by norm_num))
    have h5 : ‖applyP (op4 remR2Rest)‖ ≤ (649 / 1000 : ℝ) * (4 * (2 / 1000000)) :=
      (applyP_norm_le _).trans
        (mul_le_mul_of_nonneg_left ((op4_norm_le _).trans (by linarith)) (by norm_num))
    rw [hrhs, norm_neg, hap_eq]
    have htri : ‖(applyP F0a0Seq - applyP (op4 ((τR ^ 4) • paSeq))) -
          (4 * nextDa0 0) • applyP a0Seq + applyP (highPart (remR1 0)) -
          applyP (op4 remR2Rest)‖ ≤
        ‖applyP F0a0Seq - applyP (op4 ((τR ^ 4) • paSeq))‖ +
          ‖(4 * nextDa0 0) • applyP a0Seq‖ + ‖applyP (highPart (remR1 0))‖ +
          ‖applyP (op4 remR2Rest)‖ :=
      (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
    linarith
  have hdPhi0 : ‖nextDPhi 0‖ ≤ 13 / 1000 := by
    rw [nextDPhi_def]
    calc ‖(nextDa0 0) • cosUnit 0 + nextDPhiHigh 0‖
        ≤ ‖(nextDa0 0) • cosUnit 0‖ + ‖nextDPhiHigh 0‖ := norm_add_le _ _
      _ = |nextDa0 0| + ‖nextDPhiHigh 0‖ := by
          rw [norm_smul, Real.norm_eq_abs, cosUnit_norm, mul_one]
      _ ≤ 13 / 1000 := by linarith
  have hdPsi0 : ‖nextDPsi 0‖ ≤ 13 / 1000 := by
    have ha_diff : cosAt ((a0Seq + nextDPhi 0) ⋆ (a0Seq + nextDPhi 0)) 0 -
        cosAt (a0Seq ⋆ a0Seq) 0 = cosAt (((2 : ℝ) • a0Seq + nextDPhi 0) ⋆ nextDPhi 0) 0 := by
      have h1 : (a0Seq + nextDPhi 0) ⋆ (a0Seq + nextDPhi 0) - a0Seq ⋆ a0Seq =
          ((2 : ℝ) • a0Seq + nextDPhi 0) ⋆ nextDPhi 0 := by
        rw [cosConv_add_left, cosConv_add_right, cosConv_add_right,
          cosConv_comm (nextDPhi 0) a0Seq, cosConv_add_left, cosConv_smul_left]
        exact cosSeq_ext fun _ ↦ by simp only [cosAt_add, cosAt_sub, cosAt_smul]; ring
      rw [← cosAt_sub, h1]
    have hc0 : |cosAt ((2 : ℝ) • a0Seq + nextDPhi 0) 0| ≤ 131 / 100 := by
      simp only [cosAt_add, cosAt_smul, a0Seq_zero, mul_zero, zero_add]
      exact (abs_cosAt_le_norm (nextDPhi 0) 0).trans (hdPhi0.trans (by norm_num))
    have hc1 : ∀ n : ℕ, |cosAt ((2 : ℝ) • a0Seq + nextDPhi 0) (n + 1)| ≤ 2 * (131 / 100) := by
      intro n; have ha := a0Seq_max_le (n + 1); have hn := abs_cosAt_le_norm (nextDPhi 0) (n + 1)
      calc |cosAt ((2 : ℝ) • a0Seq + nextDPhi 0) (n + 1)|
          = |2 * cosAt a0Seq (n + 1) + cosAt (nextDPhi 0) (n + 1)| := by
            simp only [cosAt_add, cosAt_smul]
        _ ≤ |2 * cosAt a0Seq (n + 1)| + |cosAt (nextDPhi 0) (n + 1)| := abs_add_le _ _
        _ = 2 * |cosAt a0Seq (n + 1)| + |cosAt (nextDPhi 0) (n + 1)| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 2 * (131 / 100) := by linarith
    have hconv0 : |cosAt (((2 : ℝ) • a0Seq + nextDPhi 0) ⋆ nextDPhi 0) 0| ≤
        (131 / 100) * (13 / 1000) :=
      (abs_cosConv_zero_le hc0 hc1).trans (mul_le_mul_of_nonneg_left hdPhi0 (by norm_num))
    have hr1_0 := (abs_cosAt_le_norm (remR1 0) 0).trans hR1_0_norm
    have h0_bound : |-4 + 8 * nextDa0 0 -
        4 * cosAt ((a0Seq + nextDPhi 0) ⋆ (a0Seq + nextDPhi 0)) 0 +
        2 * cosAt (remR1 0) 0 - cosAt Psi0Seq 0| ≤ 1 / 10 := by
      have hsq0 : -4 + 8 * nextDa0 0 - 4 * cosAt ((a0Seq + nextDPhi 0) ⋆ (a0Seq + nextDPhi 0)) 0 +
          2 * cosAt (remR1 0) 0 - cosAt Psi0Seq 0 =
          8 * nextDa0 0 - 4 * cosAt (((2 : ℝ) • a0Seq + nextDPhi 0) ⋆ nextDPhi 0) 0 +
            2 * cosAt (remR1 0) 0 := by rw [Psi0Seq_zero_eq_a0, ← ha_diff]; ring
      rw [hsq0]
      calc |8 * nextDa0 0 - 4 * cosAt (((2 : ℝ) • a0Seq + nextDPhi 0) ⋆ nextDPhi 0) 0 +
            2 * cosAt (remR1 0) 0|
          ≤ |8 * nextDa0 0 - 4 * cosAt (((2 : ℝ) • a0Seq + nextDPhi 0) ⋆ nextDPhi 0) 0| +
            |2 * cosAt (remR1 0) 0| := abs_add_le _ _
        _ ≤ (|8 * nextDa0 0| + |4 * cosAt (((2 : ℝ) • a0Seq + nextDPhi 0) ⋆ nextDPhi 0) 0|) +
            |2 * cosAt (remR1 0) 0| := add_le_add (abs_sub _ _) le_rfl
        _ = 8 * |nextDa0 0| + 4 * |cosAt (((2 : ℝ) • a0Seq + nextDPhi 0) ⋆ nextDPhi 0) 0| +
            2 * |cosAt (remR1 0) 0| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
              abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 1 / 10 := by linarith
    have htail_bound : ‖(2 : ℝ) • op4 (nextDPhi 0 + remR2 0)‖ ≤ 15 / 100 := by
      rw [norm_smul_pos (by norm_num)]
      linarith [(op4_norm_le (nextDPhi 0 + remR2 0)).trans
        (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num))]
    rw [nextDPsi_def, norm_smul_pos (by norm_num)]
    have hsub_le : ‖((-4 + 8 * nextDa0 0 -
        4 * cosAt ((a0Seq + nextDPhi 0) ⋆ (a0Seq + nextDPhi 0)) 0 +
        2 * cosAt (remR1 0) 0) - cosAt Psi0Seq 0) • cosUnit 0 +
        (2 : ℝ) • op4 (nextDPhi 0 + remR2 0)‖ ≤ 1 / 10 + 15 / 100 :=
      (norm_add_le _ _).trans (add_le_add
        (by rw [norm_smul, Real.norm_eq_abs, cosUnit_norm, mul_one]; exact h0_bound) htail_bound)
    linarith
  have hdQ0 : ‖nextDQ 0‖ ≤ 13 / 1000 := by
    have h1 : ‖-(0 : StateSpace).1 - (τR ^ 6) • (cosUnit 0 + (τR ^ 4) • statePsi 0)‖ ≤
        2 / 1000000 := by
      have hs : ‖cosUnit 0 + (τR ^ 4) • Psi0Seq‖ ≤ 11 / 10 := by
        refine (norm_add_le _ _).trans ?_
        rw [cosUnit_norm, norm_smul_pos (τR_pow_nonneg 4), Psi0Seq_norm, τR_def]; norm_num
      rw [Prod.fst_zero, neg_zero, zero_sub, norm_neg, hS0]
      exact (norm_smul_le_of_nonneg (τR_pow_nonneg 6) hs).trans (by rw [τR_def]; norm_num)
    have h2 : ‖(τR ^ 10) • (stateH 0 ⋆ stateQ 0)‖ ≤ 1 / 1000000 := by
      rw [hQ0]
      have hhq : ‖stateH 0 ⋆ Q0Seq‖ ≤ (422 / 100) * (421 / 100) :=
        (cosConv_norm_le _ _).trans
          (by rw [Q0Seq_norm]; exact mul_le_mul_of_nonneg_right hH0_norm (by norm_num))
      exact (norm_smul_le_of_nonneg (τR_pow_nonneg 10) hhq).trans (by rw [τR_def]; norm_num)
    rw [nextDQ_def, norm_smul_pos (by norm_num)]
    linarith [norm_sub_le (-(0 : StateSpace).1 - (τR ^ 6) • (cosUnit 0 + (τR ^ 4) • statePsi 0))
      ((τR ^ 10) • (stateH 0 ⋆ stateQ 0))]
  rw [mapT_def]
  exact max_le hdPhi0 (max_le hdPsi0 hdQ0)

private lemma nextDPhiHigh_lip {z₁ z₂ : StateSpace} (hz₁ : z₁ ∈ closedBall (0 : StateSpace) rBall)
    (hz₂ : z₂ ∈ closedBall (0 : StateSpace) rBall) :
    ‖nextDPhiHigh z₁ - nextDPhiHigh z₂‖ ≤ (589 / 1000 : ℝ) * ‖z₁ - z₂‖ := by
  obtain ⟨hz₁1, _, _⟩ := state_bounds_of_mem hz₁
  obtain ⟨hz₂1, _, _⟩ := state_bounds_of_mem hz₂
  have hd1 : ‖z₁.1 - z₂.1‖ ≤ ‖z₁ - z₂‖ := le_max_left _ _
  obtain ⟨hR2_norm, hR2_zero⟩ := remR2_lip hz₁ hz₂
  have hR1 := remR1_lip hz₁ hz₂
  let d := ‖z₁ - z₂‖
  have hda0_diff : |nextDa0 z₁ - nextDa0 z₂| ≤ (56 / 10000 : ℝ) * d := by
    have heq : nextDa0 z₁ - nextDa0 z₂ = -cosAt (remR2 z₁ - remR2 z₂) 0 := by
      rw [nextDa0_def, nextDa0_def, cosAt_sub]; ring
    rw [heq, abs_neg]; exact hR2_zero
  have hda0_2 := nextDa0_bound hz₂
  have hlin : ‖linErr z₁.1 - linErr z₂.1‖ ≤ (17 / 40 : ℝ) * d := by
    rw [linErr_sub]; exact (linErr_norm_le _).trans (mul_le_mul_of_nonneg_left hd1 (by norm_num))
  have hhd : ‖highPart z₁.1 - highPart z₂.1‖ ≤ d := by
    rw [highPart_sub]; exact (highPart_norm_le _).trans hd1
  have hsq_diff : ‖(2 : ℝ) • highPart (highPart z₁.1 ⋆ highPart z₁.1) -
      (2 : ℝ) • highPart (highPart z₂.1 ⋆ highPart z₂.1)‖ ≤ 4 * rBall * d := by
    have heq : (2 : ℝ) • highPart (highPart z₁.1 ⋆ highPart z₁.1) -
        (2 : ℝ) • highPart (highPart z₂.1 ⋆ highPart z₂.1) =
        (2 : ℝ) • highPart (highPart z₁.1 ⋆ highPart z₁.1 - highPart z₂.1 ⋆ highPart z₂.1) := by
      rw [← smul_sub, highPart_sub]
    rw [heq, norm_smul_pos (by norm_num)]
    have hconv := cosConv_sub_norm_le hhd hhd ((highPart_norm_le _).trans hz₂1)
      ((highPart_norm_le _).trans hz₁1)
    linarith [(highPart_norm_le _).trans hconv]
  have hcross_diff : ‖(4 * nextDa0 z₁) • (a0Seq + highPart z₁.1) -
      (4 * nextDa0 z₂) • (a0Seq + highPart z₂.1)‖ ≤ (55 / 1000 : ℝ) * d := by
    have heq : (4 * nextDa0 z₁) • (a0Seq + highPart z₁.1) -
        (4 * nextDa0 z₂) • (a0Seq + highPart z₂.1) =
        (4 * (nextDa0 z₁ - nextDa0 z₂)) • (a0Seq + highPart z₁.1) +
          (4 * nextDa0 z₂) • (highPart z₁.1 - highPart z₂.1) :=
      cosSeq_ext fun _ ↦ by simp only [cosAt_add, cosAt_sub, cosAt_smul]; ring
    have ha1 : ‖a0Seq + highPart z₁.1‖ ≤ 2245 / 1000 := by
      calc ‖a0Seq + highPart z₁.1‖ ≤ ‖a0Seq‖ + ‖highPart z₁.1‖ := norm_add_le _ _
        _ ≤ 221 / 100 + rBall := by
            rw [a0Seq_norm]; gcongr; exact (highPart_norm_le _).trans hz₁1
        _ = 2245 / 1000 := by rw [rBall_def]; norm_num
    have h1 : ‖(4 * (nextDa0 z₁ - nextDa0 z₂)) • (a0Seq + highPart z₁.1)‖ ≤
        4 * ((56 / 10000 : ℝ) * d) * (2245 / 1000) := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hda0_diff (by norm_num)) ha1
        (norm_nonneg _) (by positivity)
    have h2 : ‖(4 * nextDa0 z₂) • (highPart z₁.1 - highPart z₂.1)‖ ≤ 4 * (1 / 1000 : ℝ) * d := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hda0_2 (by norm_num)) hhd
        (norm_nonneg _) (by positivity)
    calc ‖(4 * nextDa0 z₁) • (a0Seq + highPart z₁.1) -
          (4 * nextDa0 z₂) • (a0Seq + highPart z₂.1)‖
        ≤ ‖(4 * (nextDa0 z₁ - nextDa0 z₂)) • (a0Seq + highPart z₁.1)‖ +
          ‖(4 * nextDa0 z₂) • (highPart z₁.1 - highPart z₂.1)‖ := heq ▸ norm_add_le _ _
      _ ≤ (4 * (56 / 10000) * (2245 / 1000) + 4 * (1 / 1000)) * d := by linarith
      _ ≤ (55 / 1000 : ℝ) * d := mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)
  let rhs : StateSpace → CosSeq := fun z ↦ F0a0Seq -
    (2 : ℝ) • highPart (highPart z.1 ⋆ highPart z.1) -
    (4 * nextDa0 z) • (a0Seq + highPart z.1) + highPart (remR1 z) - op4 (remR2 z)
  have hrhs_diff : ‖rhs z₁ - rhs z₂‖ ≤ (252 / 1000 : ℝ) * d := by
    let p1 := -((2 : ℝ) • highPart (highPart z₁.1 ⋆ highPart z₁.1) -
        (2 : ℝ) • highPart (highPart z₂.1 ⋆ highPart z₂.1))
    let p2 := -((4 * nextDa0 z₁) • (a0Seq + highPart z₁.1) -
        (4 * nextDa0 z₂) • (a0Seq + highPart z₂.1))
    let p3 := highPart (remR1 z₁ - remR1 z₂)
    let p4 := -op4 (remR2 z₁ - remR2 z₂)
    have heq : rhs z₁ - rhs z₂ = p1 + p2 + p3 + p4 := cosSeq_ext fun _ ↦ by
      simp only [rhs, p1, p2, p3, p4, cosAt_sub, cosAt_add, cosAt_neg, cosAt_smul,
        highPart_apply, op4_apply]; split_ifs <;> ring
    have h3 : ‖p3‖ ≤ (1 / 10000 : ℝ) * d := (highPart_norm_le _).trans hR1
    have h4 : ‖p4‖ ≤ 4 * ((14 / 1000 : ℝ) * d) := by
      dsimp only [p4]; rw [norm_neg]
      exact (op4_norm_le _).trans (mul_le_mul_of_nonneg_left hR2_norm (by norm_num))
    calc ‖rhs z₁ - rhs z₂‖ ≤ ‖p1‖ + ‖p2‖ + ‖p3‖ + ‖p4‖ := heq ▸ norm_add4_le p1 p2 p3 p4
      _ ≤ (4 * rBall + 55 / 1000 + 1 / 10000 + 4 * (14 / 1000)) * d := by
          dsimp only [p1, p2]; rw [norm_neg, norm_neg]; linarith
      _ ≤ (252 / 1000 : ℝ) * d :=
          mul_le_mul_of_nonneg_right (by rw [rBall_def]; norm_num) (norm_nonneg _)
  have hdiff : nextDPhiHigh z₁ - nextDPhiHigh z₂ = (linErr z₁.1 - linErr z₂.1) -
      applyP (rhs z₁ - rhs z₂) := by
    rw [nextDPhiHigh_def, nextDPhiHigh_def]; dsimp only [rhs]; rw [sub_sub_sub_comm, applyP_sub]
  have hap := (applyP_norm_le _).trans (mul_le_mul_of_nonneg_left hrhs_diff (by norm_num))
  calc ‖nextDPhiHigh z₁ - nextDPhiHigh z₂‖
      ≤ ‖linErr z₁.1 - linErr z₂.1‖ + ‖applyP (rhs z₁ - rhs z₂)‖ := hdiff ▸ norm_sub_le _ _
    _ ≤ (17 / 40 + (649 / 1000) * (252 / 1000)) * d := by linarith
    _ ≤ (589 / 1000 : ℝ) * d := mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)

private lemma nextDPhi_lip {z₁ z₂ : StateSpace} (hz₁ : z₁ ∈ closedBall (0 : StateSpace) rBall)
    (hz₂ : z₂ ∈ closedBall (0 : StateSpace) rBall) :
    ‖nextDPhi z₁ - nextDPhi z₂‖ ≤ (595 / 1000 : ℝ) * ‖z₁ - z₂‖ := by
  have heq : nextDPhi z₁ - nextDPhi z₂ =
      (nextDa0 z₁ - nextDa0 z₂) • cosUnit 0 + (nextDPhiHigh z₁ - nextDPhiHigh z₂) := by
    rw [nextDPhi_def, nextDPhi_def, sub_smul]
    exact cosSeq_ext fun _ ↦ by simp only [cosAt_add, cosAt_sub]; ring
  have hda0 : |nextDa0 z₁ - nextDa0 z₂| ≤ (56 / 10000 : ℝ) * ‖z₁ - z₂‖ := by
    have h := (remR2_lip hz₁ hz₂).2
    have h0 : nextDa0 z₁ - nextDa0 z₂ = -cosAt (remR2 z₁ - remR2 z₂) 0 := by
      rw [nextDa0_def, nextDa0_def, cosAt_sub]; ring
    rw [h0, abs_neg]; exact h
  have hdhigh := nextDPhiHigh_lip hz₁ hz₂
  calc ‖nextDPhi z₁ - nextDPhi z₂‖
      ≤ ‖(nextDa0 z₁ - nextDa0 z₂) • cosUnit 0‖ + ‖nextDPhiHigh z₁ - nextDPhiHigh z₂‖ :=
        heq ▸ norm_add_le _ _
    _ = |nextDa0 z₁ - nextDa0 z₂| + ‖nextDPhiHigh z₁ - nextDPhiHigh z₂‖ := by
        rw [norm_smul, Real.norm_eq_abs, cosUnit_norm, mul_one]
    _ ≤ (56 / 10000 + 589 / 1000) * ‖z₁ - z₂‖ := by linarith
    _ ≤ (595 / 1000 : ℝ) * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)

private lemma nextDPhi_bound {z : StateSpace} (hz : z ∈ closedBall (0 : StateSpace) rBall) :
    ‖nextDPhi z‖ ≤ rBall := by
  have h0 : ‖nextDPhi 0‖ ≤ 13 / 1000 := by
    have hT := mapT_zero_norm_le
    rw [mapT_def] at hT
    exact (le_max_left _ _).trans hT
  have hl := nextDPhi_lip hz (mem_closedBall_self (by norm_num [rBall_def]))
  rw [sub_zero] at hl
  have hz_norm : ‖z‖ ≤ rBall := by rwa [mem_closedBall_zero_iff] at hz
  have htri : ‖nextDPhi z‖ ≤ ‖nextDPhi z - nextDPhi 0‖ + ‖nextDPhi 0‖ := by
    simpa using norm_add_le (nextDPhi z - nextDPhi 0) (nextDPhi 0)
  rw [rBall_def] at *; linarith

private lemma nextDPsi_lip {z₁ z₂ : StateSpace} (hz₁ : z₁ ∈ closedBall (0 : StateSpace) rBall)
    (hz₂ : z₂ ∈ closedBall (0 : StateSpace) rBall) :
    ‖nextDPsi z₁ - nextDPsi z₂‖ ≤ (3 / 5 : ℝ) * ‖z₁ - z₂‖ := by
  obtain ⟨hR2_norm, hR2_zero⟩ := remR2_lip hz₁ hz₂
  have hR1 := remR1_lip hz₁ hz₂
  have hdPhi := nextDPhi_lip hz₁ hz₂
  have hb1 := nextDPhi_bound hz₁; have hb2 := nextDPhi_bound hz₂
  let d := ‖z₁ - z₂‖
  have hda0_diff : |nextDa0 z₁ - nextDa0 z₂| ≤ (56 / 10000 : ℝ) * d := by
    have heq : nextDa0 z₁ - nextDa0 z₂ = -cosAt (remR2 z₁ - remR2 z₂) 0 := by
      rw [nextDa0_def, nextDa0_def, cosAt_sub]; ring
    rw [heq, abs_neg]; exact hR2_zero
  let a₁ := a0Seq + nextDPhi z₁; let a₂ := a0Seq + nextDPhi z₂
  let W := (2 : ℝ) • a0Seq + nextDPhi z₁ + nextDPhi z₂
  have hsq_diff : a₁ ⋆ a₁ - a₂ ⋆ a₂ = W ⋆ (nextDPhi z₁ - nextDPhi z₂) := by
    have ha12 : a₁ - a₂ = nextDPhi z₁ - nextDPhi z₂ := cosSeq_ext fun _ ↦ by
      simp only [a₁, a₂, cosAt_sub, cosAt_add]; ring
    have ha12' : a₁ + a₂ = W := cosSeq_ext fun _ ↦ by
      simp only [a₁, a₂, W, cosAt_add, cosAt_smul]; ring
    calc a₁ ⋆ a₁ - a₂ ⋆ a₂
        = (a₁ - a₂) ⋆ a₁ + a₂ ⋆ (a₁ - a₂) := by rw [cosConv_sub_left, cosConv_sub_right]; abel
      _ = a₁ ⋆ (a₁ - a₂) + a₂ ⋆ (a₁ - a₂) := by rw [cosConv_comm (a₁ - a₂) a₁]
      _ = (a₁ + a₂) ⋆ (a₁ - a₂) := (cosConv_add_left _ _ _).symm
      _ = W ⋆ (nextDPhi z₁ - nextDPhi z₂) := by rw [ha12, ha12']
  have hW0 : |cosAt W 0| ≤ 133 / 100 := by
    have h1 := (abs_cosAt_le_norm (nextDPhi z₁) 0).trans hb1
    have h2 := (abs_cosAt_le_norm (nextDPhi z₂) 0).trans hb2
    simp only [W, cosAt_add, cosAt_smul, a0Seq_zero, mul_zero, zero_add]
    refine (abs_add_le _ _).trans ?_; rw [rBall_def] at h1 h2; linarith
  have hW1 : ∀ n : ℕ, |cosAt W (n + 1)| ≤ 2 * (133 / 100) := fun n ↦ by
    have ha := a0Seq_max_le (n + 1)
    have h1 := (abs_cosAt_le_norm (nextDPhi z₁) (n + 1)).trans hb1
    have h2 := (abs_cosAt_le_norm (nextDPhi z₂) (n + 1)).trans hb2
    calc |cosAt W (n + 1)|
        = |2 * cosAt a0Seq (n + 1) + cosAt (nextDPhi z₁) (n + 1) + cosAt (nextDPhi z₂) (n + 1)| :=
          by simp only [W, cosAt_add, cosAt_smul]
      _ ≤ |2 * cosAt a0Seq (n + 1) + cosAt (nextDPhi z₁) (n + 1)| +
            |cosAt (nextDPhi z₂) (n + 1)| := abs_add_le _ _
      _ ≤ |2 * cosAt a0Seq (n + 1)| + |cosAt (nextDPhi z₁) (n + 1)| +
            |cosAt (nextDPhi z₂) (n + 1)| := add_le_add (abs_add_le _ _) le_rfl
      _ = 2 * |cosAt a0Seq (n + 1)| + |cosAt (nextDPhi z₁) (n + 1)| +
            |cosAt (nextDPhi z₂) (n + 1)| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * (133 / 100) := by rw [rBall_def] at h1 h2; linarith
  have hconv0 : |cosAt (a₁ ⋆ a₁) 0 - cosAt (a₂ ⋆ a₂) 0| ≤ (133 / 100) * ((595 / 1000 : ℝ) * d) := by
    rw [← cosAt_sub, hsq_diff]
    exact (abs_cosConv_zero_le hW0 hW1).trans (mul_le_mul_of_nonneg_left hdPhi (by norm_num))
  have hr1_0 : |cosAt (remR1 z₁) 0 - cosAt (remR1 z₂) 0| ≤ (1 / 10000 : ℝ) * d := by
    rw [← cosAt_sub]; exact (abs_cosAt_le_norm _ 0).trans hR1
  let c0 : StateSpace → ℝ := fun z ↦
    -4 + 8 * nextDa0 z - 4 * cosAt ((a0Seq + nextDPhi z) ⋆ (a0Seq + nextDPhi z)) 0 +
      2 * cosAt (remR1 z) 0 - cosAt Psi0Seq 0
  have h0_diff : |c0 z₁ - c0 z₂| ≤ (322 / 100 : ℝ) * d := by
    have heq : c0 z₁ - c0 z₂ = 8 * (nextDa0 z₁ - nextDa0 z₂) -
        4 * (cosAt (a₁ ⋆ a₁) 0 - cosAt (a₂ ⋆ a₂) 0) +
        2 * (cosAt (remR1 z₁) 0 - cosAt (remR1 z₂) 0) := by dsimp only [c0, a₁, a₂]; ring
    rw [heq]
    calc |8 * (nextDa0 z₁ - nextDa0 z₂) - 4 * (cosAt (a₁ ⋆ a₁) 0 - cosAt (a₂ ⋆ a₂) 0) +
          2 * (cosAt (remR1 z₁) 0 - cosAt (remR1 z₂) 0)|
        ≤ |8 * (nextDa0 z₁ - nextDa0 z₂) - 4 * (cosAt (a₁ ⋆ a₁) 0 - cosAt (a₂ ⋆ a₂) 0)| +
            |2 * (cosAt (remR1 z₁) 0 - cosAt (remR1 z₂) 0)| := abs_add_le _ _
      _ ≤ (|8 * (nextDa0 z₁ - nextDa0 z₂)| + |4 * (cosAt (a₁ ⋆ a₁) 0 - cosAt (a₂ ⋆ a₂) 0)|) +
            |2 * (cosAt (remR1 z₁) 0 - cosAt (remR1 z₂) 0)| := add_le_add (abs_sub _ _) le_rfl
      _ = 8 * |nextDa0 z₁ - nextDa0 z₂| + 4 * |cosAt (a₁ ⋆ a₁) 0 - cosAt (a₂ ⋆ a₂) 0| +
            2 * |cosAt (remR1 z₁) 0 - cosAt (remR1 z₂) 0| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
            abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ (8 * (56 / 10000) + 4 * (133 / 100 * (595 / 1000)) + 2 * (1 / 10000)) * d := by linarith
      _ ≤ (322 / 100 : ℝ) * d := mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)
  have htail_diff : ‖(2 : ℝ) • op4 (nextDPhi z₁ + remR2 z₁) -
      (2 : ℝ) • op4 (nextDPhi z₂ + remR2 z₂)‖ ≤ (488 / 100 : ℝ) * d := by
    have heq : (2 : ℝ) • op4 (nextDPhi z₁ + remR2 z₁) - (2 : ℝ) • op4 (nextDPhi z₂ + remR2 z₂) =
        (2 : ℝ) • op4 ((nextDPhi z₁ - nextDPhi z₂) + (remR2 z₁ - remR2 z₂)) := by
      rw [← smul_sub, op4_sub]; congr 2
      exact cosSeq_ext fun _ ↦ by simp only [cosAt_sub, cosAt_add]; ring
    rw [heq, norm_smul_pos (by norm_num)]
    have hop := (op4_norm_le ((nextDPhi z₁ - nextDPhi z₂) + (remR2 z₁ - remR2 z₂))).trans
      (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num))
    nlinarith [norm_nonneg (z₁ - z₂)]
  have hdiff : nextDPsi z₁ - nextDPsi z₂ = (1 / 22 : ℝ) • ((c0 z₁ - c0 z₂) • cosUnit 0 +
      ((2 : ℝ) • op4 (nextDPhi z₁ + remR2 z₁) - (2 : ℝ) • op4 (nextDPhi z₂ + remR2 z₂))) := by
    rw [nextDPsi_def, nextDPsi_def]; dsimp only [c0]; rw [← smul_sub]; congr 1; rw [sub_smul]
    exact cosSeq_ext fun _ ↦ by simp only [cosAt_add, cosAt_sub, cosAt_smul]; ring
  rw [hdiff, norm_smul_pos (by norm_num)]
  have hc0u : ‖(c0 z₁ - c0 z₂) • cosUnit 0‖ ≤ (322 / 100 : ℝ) * d := by
    rw [norm_smul, Real.norm_eq_abs, cosUnit_norm, mul_one]; exact h0_diff
  calc (1 / 22 : ℝ) * ‖(c0 z₁ - c0 z₂) • cosUnit 0 +
        ((2 : ℝ) • op4 (nextDPhi z₁ + remR2 z₁) - (2 : ℝ) • op4 (nextDPhi z₂ + remR2 z₂))‖
      ≤ (1 / 22 : ℝ) * ((322 / 100 : ℝ) * d + (488 / 100 : ℝ) * d) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hc0u htail_diff))
          (by norm_num)
    _ = (1 / 22 * (322 / 100 + 488 / 100)) * d := by ring
    _ ≤ (3 / 5 : ℝ) * d := mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)

private lemma nextDQ_lip {z₁ z₂ : StateSpace} (hz₁ : z₁ ∈ closedBall (0 : StateSpace) rBall)
    (hz₂ : z₂ ∈ closedBall (0 : StateSpace) rBall) :
    ‖nextDQ z₁ - nextDQ z₂‖ ≤ (3 / 5 : ℝ) * ‖z₁ - z₂‖ := by
  obtain ⟨_, hSdiff, hQdiff, hHdiff⟩ := state_lip_bounds z₁ z₂
  obtain ⟨_, _, hQ₁, _⟩ := state_norm_bounds hz₁
  obtain ⟨_, _, _, hH₂⟩ := state_norm_bounds hz₂
  let d := ‖z₁ - z₂‖
  have hd1 : ‖z₁.1 - z₂.1‖ ≤ d := le_max_left _ _
  have hHQ : ‖stateH z₁ ⋆ stateQ z₁ - stateH z₂ ⋆ stateQ z₂‖ ≤ 14 * d :=
    (cosConv_sub_norm_le hHdiff hQdiff hH₂ hQ₁).trans (by nlinarith [norm_nonneg (z₁ - z₂)])
  have heq : nextDQ z₁ - nextDQ z₂ = (1 / 2 : ℝ) • (-(z₁.1 - z₂.1) -
      (τR ^ 10) • (statePsi z₁ - statePsi z₂) -
      (τR ^ 10) • (stateH z₁ ⋆ stateQ z₁ - stateH z₂ ⋆ stateQ z₂)) := by
    rw [nextDQ_def, nextDQ_def]; refine cosSeq_ext fun _ ↦ ?_
    simp only [cosAt_sub, cosAt_add, cosAt_neg, cosAt_smul]
    rw [show τR ^ 10 = τR ^ 6 * τR ^ 4 by ring]; ring
  have h1 : ‖-(z₁.1 - z₂.1)‖ ≤ d := by rw [norm_neg]; exact hd1
  have h2 := norm_smul_le_of_nonneg (τR_pow_nonneg 10) hSdiff
  have h3 := norm_smul_le_of_nonneg (τR_pow_nonneg 10) hHQ
  rw [heq, norm_smul_pos (by norm_num)]
  have htri := (norm_sub_le (-(z₁.1 - z₂.1) - (τR ^ 10) • (statePsi z₁ - statePsi z₂))
    ((τR ^ 10) • (stateH z₁ ⋆ stateQ z₁ - stateH z₂ ⋆ stateQ z₂))).trans
    (add_le_add (norm_sub_le _ _) le_rfl)
  calc (1 / 2 : ℝ) * ‖-(z₁.1 - z₂.1) - (τR ^ 10) • (statePsi z₁ - statePsi z₂) -
        (τR ^ 10) • (stateH z₁ ⋆ stateQ z₁ - stateH z₂ ⋆ stateQ z₂)‖
      ≤ (1 / 2 : ℝ) * (1 + τR ^ 10 * 22 + τR ^ 10 * 14) * d := by linarith
    _ ≤ (3 / 5 : ℝ) * d := mul_le_mul_of_nonneg_right (by rw [τR_def]; norm_num) (norm_nonneg _)

private lemma mapT_lip :
    ∀ z₁ ∈ closedBall (0 : StateSpace) rBall, ∀ z₂ ∈ closedBall (0 : StateSpace) rBall,
      ‖mapT z₁ - mapT z₂‖ ≤ (kLip : ℝ) * ‖z₁ - z₂‖ := by
  intro z₁ hz₁ z₂ hz₂
  have h1 : ‖nextDPhi z₁ - nextDPhi z₂‖ ≤ (kLip : ℝ) * ‖z₁ - z₂‖ := by
    rw [kLip_coe]
    exact (nextDPhi_lip hz₁ hz₂).trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))
  have h2 : ‖nextDPsi z₁ - nextDPsi z₂‖ ≤ (kLip : ℝ) * ‖z₁ - z₂‖ := by
    rw [kLip_coe]; exact nextDPsi_lip hz₁ hz₂
  have h3 : ‖nextDQ z₁ - nextDQ z₂‖ ≤ (kLip : ℝ) * ‖z₁ - z₂‖ := by
    rw [kLip_coe]; exact nextDQ_lip hz₁ hz₂
  rw [mapT_def, mapT_def]
  exact max_le h1 (max_le h2 h3)

private lemma mapT_mapsTo :
    MapsTo mapT (closedBall (0 : StateSpace) rBall) (closedBall (0 : StateSpace) rBall) := by
  intro z hz
  rw [mem_closedBall_zero_iff] at hz ⊢
  have h0 := mapT_zero_norm_le
  have hl := mapT_lip z (mem_closedBall_zero_iff.mpr hz) 0
    (mem_closedBall_zero_iff.mpr (by norm_num [rBall_def]))
  rw [sub_zero, kLip_coe] at hl
  have htri : ‖mapT z‖ ≤ ‖mapT z - mapT 0‖ + ‖mapT 0‖ := by
    simpa using norm_add_le (mapT z - mapT 0) (mapT 0)
  rw [rBall_def] at hz ⊢; linarith

/-- Existence of a fixed point `z ∈ closedBall 0 rBall` of `mapT` via Banach contraction. -/
theorem exists_fixedPoint_mapT :
    ∃ z ∈ closedBall (0 : StateSpace) rBall, mapT z = z := by
  have hk : kLip < 1 := NNReal.coe_lt_coe.mp (by rw [kLip_coe]; norm_num)
  have hLip : LipschitzWith kLip
      (mapT_mapsTo.restrict mapT (closedBall (0 : StateSpace) rBall)
        (closedBall (0 : StateSpace) rBall)) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact mapT_lip x.1 x.2 y.1 y.2
  have hContr : ContractingWith kLip
      (mapT_mapsTo.restrict mapT (closedBall (0 : StateSpace) rBall)
        (closedBall (0 : StateSpace) rBall)) := ⟨hk, hLip⟩
  have hz0 : (0 : StateSpace) ∈ closedBall (0 : StateSpace) rBall :=
    mem_closedBall_self (by norm_num [rBall_def])
  obtain ⟨z, hz_mem, hz_fix, _⟩ := hContr.exists_fixedPoint' isClosed_closedBall.isComplete
    mapT_mapsTo hz0 (edist_ne_top 0 (mapT 0))
  exact ⟨z, hz_mem, hz_fix⟩

/-! ### 2. `C²` Classical Solution Reconstruction and Refutation of Proposition 1 -/

private lemma cosEval_rescaled_c2 {c : CosSeq}
    (hc : Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * |cosAt c n|)) (a b : ℝ) :
    let w : ℝ → ℝ := fun x ↦ a + b * cosEval c (x / 80000)
    let L : ℝ := 80000 * π
    ContDiffOn ℝ 2 w (Icc 0 L) ∧
      (derivWithin w (Icc 0 L) 0 = 0 ∧ derivWithin w (Icc 0 L) L = 0) ∧
      (∀ x : ℝ, deriv (deriv w) x =
        -(b / 80000 ^ 2) * ∑' n : ℕ, (n : ℝ) ^ 2 * cosAt c n * Real.cos (n * (x / 80000))) := by
  intro w L
  obtain ⟨hc2, hd1, hdd⟩ := cosEval_contDiff_two hc
  have hw_c2 : ContDiff ℝ 2 w :=
    contDiff_const.add (contDiff_const.mul (hc2.comp (contDiff_id.div_const 80000)))
  have hw_d1 : ∀ x : ℝ, HasDerivAt w ((b / 80000) * deriv (cosEval c) (x / 80000)) x := by
    intro x
    have hdiv : HasDerivAt (fun y : ℝ ↦ y / 80000) (1 / 80000 : ℝ) x :=
      (hasDerivAt_id x).div_const 80000
    have hc1 : HasDerivAt (cosEval c) (deriv (cosEval c) (x / 80000)) (x / 80000) :=
      ((hc2.differentiable (by norm_num)) (x / 80000)).hasDerivAt
    have hw_comp : HasDerivAt (cosEval c ∘ fun y : ℝ ↦ y / 80000)
        (deriv (cosEval c) (x / 80000) * (1 / 80000)) x :=
      hc1.comp x hdiv
    have hw_mul : HasDerivAt w (b * (deriv (cosEval c) (x / 80000) * (1 / 80000))) x :=
      (hw_comp.const_mul b).const_add a
    exact hw_mul.congr_deriv (by ring)
  have hw0_deriv : deriv (cosEval c) 0 = 0 := by
    rw [hd1 0]; simp [Real.sin_zero]
  have hwpi_deriv : deriv (cosEval c) π = 0 := by
    rw [hd1 π]; simp [Real.sin_nat_mul_pi]
  have hL_pos : 0 < L := by positivity
  have hud : UniqueDiffOn ℝ (Icc 0 L) := uniqueDiffOn_Icc hL_pos
  have hw0 : derivWithin w (Icc 0 L) 0 = 0 := by
    have h0 : HasDerivAt w 0 0 := by
      have h := hw_d1 0
      rwa [zero_div, hw0_deriv, mul_zero] at h
    exact h0.hasDerivWithinAt.derivWithin (hud 0 (left_mem_Icc.mpr hL_pos.le))
  have hwL : derivWithin w (Icc 0 L) L = 0 := by
    have hL : HasDerivAt w 0 L := by
      have h := hw_d1 L
      have hdivL : L / 80000 = π := by dsimp [L]; ring
      rwa [hdivL, hwpi_deriv, mul_zero] at h
    exact hL.hasDerivWithinAt.derivWithin (hud L (right_mem_Icc.mpr hL_pos.le))
  have hw'_eq : deriv w = fun y ↦ (b / 80000) * deriv (cosEval c) (y / 80000) :=
    funext fun y ↦ (hw_d1 y).deriv
  have hw_dd : ∀ x : ℝ, deriv (deriv w) x =
      -(b / 80000 ^ 2) * ∑' n : ℕ, (n : ℝ) ^ 2 * cosAt c n * Real.cos (n * (x / 80000)) := by
    intro x
    have hdiv : HasDerivAt (fun y : ℝ ↦ y / 80000) (1 / 80000 : ℝ) x :=
      (hasDerivAt_id x).div_const 80000
    have hc2_d : HasDerivAt (deriv (cosEval c)) (deriv (deriv (cosEval c)) (x / 80000))
        (x / 80000) :=
      (hc2.differentiable_deriv_two (x / 80000)).hasDerivAt
    have hd2_at : HasDerivAt (deriv w)
        ((b / 80000) * (deriv (deriv (cosEval c)) (x / 80000) * (1 / 80000))) x := by
      rw [hw'_eq]
      exact (hc2_d.comp x hdiv).const_mul (b / 80000)
    rw [hd2_at.deriv, hdd (x / 80000)]
    ring
  exact ⟨hw_c2.contDiffOn, ⟨hw0, hwL⟩, hw_dd⟩

private lemma fixedPoint_hq_inv (z : StateSpace) (hz3 : nextDQ z = z.2.2) :
    (cosUnit 0 + (τR ^ 10) • stateH z) ⋆ (cosUnit 0 + (τR ^ 10) • stateQ z) = cosUnit 0 ∧
      (2 : ℝ) • statePhi z + stateQ z =
        (a0Seq + z.1) - (τR ^ 6) • (cosUnit 0 + (τR ^ 4) • statePsi z) -
          (τR ^ 10) • (stateH z ⋆ stateQ z) ∧
      (2 : ℝ) • statePhi z + stateQ z = a0Seq + (2 : ℝ) • z.1 + (2 : ℝ) • z.2.2 := by
  have hHQ_eq : stateH z + stateQ z + (τR ^ 10) • (stateH z ⋆ stateQ z) = 0 := by
    have hz3' : (2 : ℝ) • z.2.2 =
        -z.1 - (τR ^ 6) • (cosUnit 0 + (τR ^ 4) • statePsi z) -
          (τR ^ 10) • (stateH z ⋆ stateQ z) := by
      have h2 := congrArg ((2 : ℝ) • ·) hz3
      rw [nextDQ_def, smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul] at h2
      exact h2.symm
    refine cosSeq_ext fun n ↦ ?_
    have h2n := congrArg (fun c : CosSeq ↦ cosAt c n) hz3'
    simp only [stateH_def, statePhi_def, stateQ_def, Phi0Seq_def, Q0Seq_def, cosAt_add, cosAt_sub,
      cosAt_neg, cosAt_smul, cosAt_zero] at h2n ⊢
    linarith
  have hHQ_inv :
      (cosUnit 0 + (τR ^ 10) • stateH z) ⋆ (cosUnit 0 + (τR ^ 10) • stateQ z) = cosUnit 0 := by
    simp only [cosConv_add_left, cosConv_add_right, cosConv_unit_left, cosConv_unit_right,
      cosConv_smul_left, cosConv_smul_right]
    refine cosSeq_ext fun n ↦ ?_
    have h0n := congrArg (fun c : CosSeq ↦ cosAt c n) hHQ_eq
    simp only [cosAt_add, cosAt_smul, cosAt_zero] at h0n ⊢
    linear_combination τR ^ 10 * h0n
  have h2PhiQ_a : (2 : ℝ) • statePhi z + stateQ z =
      (a0Seq + z.1) - (τR ^ 6) • (cosUnit 0 + (τR ^ 4) • statePsi z) -
        (τR ^ 10) • (stateH z ⋆ stateQ z) := by
    refine cosSeq_ext fun n ↦ ?_
    have h0n := congrArg (fun c : CosSeq ↦ cosAt c n) hHQ_eq
    simp only [stateH_def, statePhi_def, Phi0Seq_def, cosAt_add, cosAt_sub, cosAt_neg, cosAt_smul,
      cosAt_zero] at h0n ⊢
    linarith
  have h2PhiQ_w : (2 : ℝ) • statePhi z + stateQ z = a0Seq + (2 : ℝ) • z.1 + (2 : ℝ) • z.2.2 := by
    refine cosSeq_ext fun n ↦ ?_
    simp only [statePhi_def, Phi0Seq_def, stateQ_def, Q0Seq_def, cosAt_add, cosAt_sub, cosAt_neg,
      cosAt_smul]
    ring
  exact ⟨hHQ_inv, h2PhiQ_a, h2PhiQ_w⟩

private lemma fixedPoint_psi_modes (z : StateSpace) (hz1 : nextDPhi z = z.1)
    (hz2 : nextDPsi z = z.2.1) :
    cosAt z.1 0 = nextDa0 z ∧
      cosAt (statePsi z) 0 =
        -4 + 8 * nextDa0 z - 4 * cosAt ((a0Seq + z.1) ⋆ (a0Seq + z.1)) 0 +
          2 * cosAt (remR1 z) 0 ∧
      (∀ {n : ℕ}, 1 ≤ n →
        cosAt (statePsi z) n = (8 / (n : ℝ) ^ 2) * cosAt (a0Seq + z.1 + remR2 z) n) ∧
      (∀ n : ℕ, -(1 / 8 : ℝ) * (n : ℝ) ^ 2 * cosAt (statePsi z) n +
        cosAt (a0Seq + z.1 + remR2 z) n = 0) ∧
      Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * |cosAt (statePsi z) n|) := by
  have hz1_0 : cosAt z.1 0 = nextDa0 z := by
    rw [← hz1, nextDPhi_def, cosAt_add, cosAt_smul, cosUnit_apply, nextDPhiHigh_zero_apply]
    simp
  have haNew_0 : cosAt (a0Seq + z.1) 0 = nextDa0 z := by
    simp only [cosAt_add, a0Seq_zero, zero_add, hz1_0]
  have hPsi_eq : statePsi z = Psi0Seq +
      ((-4 + 8 * nextDa0 z - 4 * cosAt ((a0Seq + z.1) ⋆ (a0Seq + z.1)) 0 +
        2 * cosAt (remR1 z) 0) - cosAt Psi0Seq 0) • cosUnit 0 +
      (2 : ℝ) • op4 (z.1 + remR2 z) := by
    have h22 : (22 : ℝ) • z.2.1 =
        ((-4 + 8 * nextDa0 z - 4 * cosAt ((a0Seq + z.1) ⋆ (a0Seq + z.1)) 0 +
          2 * cosAt (remR1 z) 0) - cosAt Psi0Seq 0) • cosUnit 0 +
        (2 : ℝ) • op4 (z.1 + remR2 z) := by
      have h2 := congrArg ((22 : ℝ) • ·) hz2
      rw [nextDPsi_def, smul_smul, show (22 : ℝ) * (1 / 22 : ℝ) = 1 by norm_num, one_smul, hz1]
        at h2
      exact h2.symm
    refine cosSeq_ext fun n ↦ ?_
    have h22n := congrArg (fun c : CosSeq ↦ cosAt c n) h22
    simp only [statePsi_def, cosAt_add, cosAt_smul] at h22n ⊢
    linarith
  have hPsi_zero : cosAt (statePsi z) 0 =
      -4 + 8 * nextDa0 z - 4 * cosAt ((a0Seq + z.1) ⋆ (a0Seq + z.1)) 0 +
        2 * cosAt (remR1 z) 0 := by
    rw [hPsi_eq]
    simp only [cosAt_add, cosAt_smul, cosUnit_apply, op4_apply, ↓reduceIte, mul_one, mul_zero,
      add_zero]
    ring
  have hPsi_succ : ∀ {n : ℕ}, 1 ≤ n →
      cosAt (statePsi z) n = (8 / (n : ℝ) ^ 2) * cosAt (a0Seq + z.1 + remR2 z) n := by
    intro n hn1
    have hn0 : n ≠ 0 := by omega
    rw [hPsi_eq]
    simp only [cosAt_add, cosAt_smul, cosUnit_apply, hn0, ↓reduceIte, mul_zero, add_zero,
      op4_apply, Psi0Seq_succ_eq_a0 hn1]
    ring
  have hPsi_mode : ∀ n : ℕ,
      -(1 / 8 : ℝ) * (n : ℝ) ^ 2 * cosAt (statePsi z) n + cosAt (a0Seq + z.1 + remR2 z) n = 0 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        cosAt_add, haNew_0]
      rw [nextDa0_def]
      ring
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
      rw [hPsi_succ hn1]
      field_simp
      ring
  have hPsi_summable_sq : Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * |cosAt (statePsi z) n|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((cosSeq_summable_abs (a0Seq + z.1 + remR2 z)).mul_left 8)
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [abs_nonneg]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hnR : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      rw [hPsi_succ hn1, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8),
        abs_of_pos hnR]
      have heq : (n : ℝ) ^ 2 * (8 / (n : ℝ) ^ 2 * |cosAt (a0Seq + z.1 + remR2 z) n|) =
          8 * |cosAt (a0Seq + z.1 + remR2 z) n| := by field_simp
      exact heq.le
  exact ⟨hz1_0, hPsi_zero, hPsi_succ, hPsi_mode, hPsi_summable_sq⟩

private lemma fixedPoint_phi_modes (z : StateSpace) (hz1 : nextDPhi z = z.1)
    (hz1_0 : cosAt z.1 0 = nextDa0 z)
    (hPsi_zero : cosAt (statePsi z) 0 =
      -4 + 8 * nextDa0 z - 4 * cosAt ((a0Seq + z.1) ⋆ (a0Seq + z.1)) 0 + 2 * cosAt (remR1 z) 0)
    (hPsi_succ : ∀ {n : ℕ}, 1 ≤ n →
      cosAt (statePsi z) n = (8 / (n : ℝ) ^ 2) * cosAt (a0Seq + z.1 + remR2 z) n) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * |cosAt (statePhi z) n|) ∧
      ∀ n : ℕ,
        -(25 / 16 : ℝ) * (n : ℝ) ^ 2 * cosAt (statePhi z) n + 4 * cosAt (a0Seq + z.1) n -
          2 * cosAt ((a0Seq + z.1) ⋆ (a0Seq + z.1)) n - (1 / 2 : ℝ) * cosAt (statePsi z) n +
          cosAt (remR1 z) n - 2 * cosAt (cosUnit 0) n = 0 := by
  let aNew : CosSeq := a0Seq + z.1
  let h : CosSeq := highPart z.1
  have hh_eq_high : h = nextDPhiHigh z := by
    refine cosSeq_ext fun n ↦ ?_
    by_cases hn0 : n = 0
    · subst hn0; simp [h, highPart_apply, nextDPhiHigh_zero_apply]
    · have h1 := congrArg (fun c : CosSeq ↦ cosAt c n) hz1
      rw [nextDPhi_def] at h1
      simp only [h, highPart_apply, hn0, ↓reduceIte, ← h1, cosAt_add, cosAt_smul, cosUnit_apply,
        mul_zero, zero_add]
  have hz1_decomp : z.1 = (nextDa0 z) • cosUnit 0 + h := by
    rw [← hz1, nextDPhi_def, hh_eq_high]
  let rhs1 : CosSeq := F0a0Seq - (2 : ℝ) • highPart (h ⋆ h) - (4 * nextDa0 z) • (a0Seq + h) +
    highPart (remR1 z) - op4 (remR2 z)
  have h_eq_lin : h = linErr z.1 - applyP rhs1 := hh_eq_high.trans (nextDPhiHigh_def z)
  have h_mode_all : ∀ {n : ℕ}, 1 ≤ n →
      muR n * cosAt h n - 4 * cosAt (a0Seq ⋆ h) n + cosAt rhs1 n = 0 := fun hn1 ↦
    eq_linErr_sub_applyP_modes rfl h_eq_lin hn1
  have hPhi_summable_sq : Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * |cosAt (statePhi z) n|) := by
    let errSeq : CosSeq := (4 : ℝ) • (a0Seq ⋆ h) - rhs1
    have hs_shift :
        Summable (fun k : ℕ ↦ ((k + 6 : ℕ) : ℝ) ^ 2 * |cosAt (statePhi z) (k + 6)|) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
        ((cosSeq_summable_abs errSeq).comp_injective (add_left_injective 6))
      have hk6 : 6 ≤ k + 6 := by omega
      have hPhi_k : cosAt (statePhi z) (k + 6) = cosAt h (k + 6) := by
        simp only [statePhi_def, Phi0Seq_def, h, highPart_apply, cosAt_add, cosAt_neg,
          cosUnit_apply, a0Seq_supp hk6, show k + 6 ≠ 0 by omega, ↓reduceIte]
        ring
      have hsq_le : ((k + 6 : ℕ) : ℝ) ^ 2 ≤ |muR (k + 6)| := by
        have hneg := muR_neg_of_six_le hk6
        rw [abs_of_neg (by linarith)]
        exact sq_le_neg_muR_of_six_le hk6
      have hmode := h_mode_all (by omega : 1 ≤ k + 6)
      have hmul_eq : muR (k + 6) * cosAt h (k + 6) = cosAt errSeq (k + 6) := by
        simp only [errSeq, cosAt_sub, cosAt_smul]
        linarith
      calc ((k + 6 : ℕ) : ℝ) ^ 2 * |cosAt (statePhi z) (k + 6)|
          = ((k + 6 : ℕ) : ℝ) ^ 2 * |cosAt h (k + 6)| := by rw [hPhi_k]
        _ ≤ |muR (k + 6)| * |cosAt h (k + 6)| :=
            mul_le_mul_of_nonneg_right hsq_le (abs_nonneg _)
        _ = |muR (k + 6) * cosAt h (k + 6)| := (abs_mul _ _).symm
        _ = |cosAt errSeq (k + 6)| := by rw [hmul_eq]
    exact (_root_.summable_nat_add_iff 6).mp hs_shift
  have hPhi_mode : ∀ n : ℕ,
      -(25 / 16 : ℝ) * (n : ℝ) ^ 2 * cosAt (statePhi z) n + 4 * cosAt aNew n -
        2 * cosAt (aNew ⋆ aNew) n - (1 / 2 : ℝ) * cosAt (statePsi z) n + cosAt (remR1 z) n -
        2 * cosAt (cosUnit 0) n = 0 := by
    intro n
    have haNew_0 : cosAt aNew 0 = nextDa0 z := by
      simp only [aNew, cosAt_add, a0Seq_zero, zero_add, hz1_0]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        haNew_0, hPsi_zero, cosUnit_apply, ↓reduceIte]
      linarith
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have ha_decomp : aNew = a0Seq + (nextDa0 z) • cosUnit 0 + h := by
        simp only [aNew, hz1_decomp]
        refine cosSeq_ext fun m ↦ ?_
        simp only [cosAt_add]; ring
      have ha_sq : aNew ⋆ aNew = (a0Seq ⋆ a0Seq) + (2 : ℝ) • (a0Seq ⋆ h) + (h ⋆ h) +
          (2 * nextDa0 z) • (a0Seq + h) + (nextDa0 z ^ 2) • cosUnit 0 := by
        let s : CosSeq := a0Seq + h
        have ha_s : aNew = s + (nextDa0 z) • cosUnit 0 := by
          rw [ha_decomp]
          refine cosSeq_ext fun m ↦ ?_
          simp only [s, cosAt_add]; ring
        rw [ha_s]
        simp only [cosConv_add_left, cosConv_add_right, cosConv_smul_left, cosConv_smul_right,
          cosConv_unit_left, cosConv_unit_right]
        have hs_sq : s ⋆ s = (a0Seq ⋆ a0Seq) + (2 : ℝ) • (a0Seq ⋆ h) + (h ⋆ h) := by
          dsimp only [s]
          rw [cosConv_add_left, cosConv_add_right, cosConv_add_right, cosConv_comm h a0Seq]
          refine cosSeq_ext fun m ↦ ?_
          simp only [cosAt_add, cosAt_smul]; ring
        rw [hs_sq]
        refine cosSeq_ext fun m ↦ ?_
        simp only [s, cosAt_add, cosAt_smul]
        ring
      have hsq_n : cosAt (aNew ⋆ aNew) n = cosAt (a0Seq ⋆ a0Seq) n + 2 * cosAt (a0Seq ⋆ h) n +
          cosAt (h ⋆ h) n + 2 * nextDa0 z * (cosAt a0Seq n + cosAt h n) := by
        rw [ha_sq]
        simp only [cosAt_add, cosAt_smul, cosUnit_apply, hn0, ↓reduceIte, mul_zero, add_zero]
      have hrhs_n : cosAt rhs1 n = (muR n * cosAt a0Seq n - 2 * cosAt (a0Seq ⋆ a0Seq) n) -
          2 * cosAt (h ⋆ h) n - 4 * nextDa0 z * (cosAt a0Seq n + cosAt h n) + cosAt (remR1 z) n -
          (4 / (n : ℝ) ^ 2) * cosAt (remR2 z) n := by
        simp only [rhs1, cosAt_sub, cosAt_add, cosAt_smul, F0a0Seq_apply, highPart_apply,
          op4_apply, hn0, ↓reduceIte]
      have hop4_rem2 : (4 / (n : ℝ) ^ 2) * cosAt (remR2 z) n =
          (1 / 2 : ℝ) * cosAt (statePsi z) n - (4 / (n : ℝ) ^ 2) * cosAt aNew n := by
        have hps := hPsi_succ hn1
        rw [cosAt_add] at hps
        rw [hps]
        ring
      have haNew_n : cosAt aNew n = cosAt a0Seq n + cosAt h n := by
        rw [ha_decomp]
        simp only [cosAt_add, cosAt_smul, cosUnit_apply, hn0, ↓reduceIte, mul_zero, add_zero]
      have hPhi_n : cosAt (statePhi z) n = cosAt aNew n := by
        rw [statePhi_eq z, cosAt_add, cosAt_neg, cosUnit_apply]
        simp [hn0, aNew]
      have hmu_eq := muR_def n
      have hunit_n : cosAt (cosUnit 0) n = 0 := by simp [cosUnit_apply, hn0]
      have hm := h_mode_all hn1
      rw [hrhs_n, hop4_rem2] at hm
      rw [hsq_n, hunit_n, hPhi_n, haNew_n]
      rw [haNew_n, hmu_eq] at hm
      linarith
  exact ⟨hPhi_summable_sq, hPhi_mode⟩

private lemma fixedPoint_pos_and_inv (z : StateSpace)
    (hz_mem : z ∈ closedBall (0 : StateSpace) rBall)
    (hHQ_inv :
      (cosUnit 0 + (τR ^ 10) • stateH z) ⋆ (cosUnit 0 + (τR ^ 10) • stateQ z) = cosUnit 0) :
    (∀ x : ℝ,
      0 < (1 / 2 : ℝ) + τR ^ 10 * cosEval (statePhi z) (x / 80000) ∧
        0 < τR ^ 16 + τR ^ 20 * cosEval (statePsi z) (x / 80000)) ∧
      (∀ x : ℝ,
        ((1 / 2 - τR ^ 10) + (1 / 2 + τR ^ 10 * cosEval (statePhi z) (x / 80000)) +
          1 * (τR ^ 16 + τR ^ 20 * cosEval (statePsi z) (x / 80000)))⁻¹ =
          1 + τR ^ 10 * cosEval (stateQ z) (x / 80000)) := by
  obtain ⟨hP_norm, hS_norm, _, _⟩ := state_norm_bounds hz_mem
  have hv_form : ∀ x : ℝ, τR ^ 16 + τR ^ 20 * cosEval (statePsi z) (x / 80000) =
      τR ^ 16 * (1 + τR ^ 4 * cosEval (statePsi z) (x / 80000)) := by
    intro x; ring
  have hpos_all : ∀ x : ℝ,
      0 < (1 / 2 : ℝ) + τR ^ 10 * cosEval (statePhi z) (x / 80000) ∧
        0 < τR ^ 16 + τR ^ 20 * cosEval (statePsi z) (x / 80000) := by
    intro x
    have hP_eval : |cosEval (statePhi z) (x / 80000)| ≤ 325 / 100 :=
      (abs_cosEval_le _ _).trans hP_norm
    have hS_eval : |cosEval (statePsi z) (x / 80000)| ≤ 211 / 10 :=
      (abs_cosEval_le _ _).trans hS_norm
    obtain ⟨hP_lb, _⟩ := abs_le.mp hP_eval
    obtain ⟨hS_lb, _⟩ := abs_le.mp hS_eval
    have hu_pos : 0 < (1 / 2 : ℝ) + τR ^ 10 * cosEval (statePhi z) (x / 80000) := by
      have h1 : -(325 / 100 : ℝ) * τR ^ 10 ≤ τR ^ 10 * cosEval (statePhi z) (x / 80000) := by
        nlinarith [τR_pow_nonneg 10]
      have h2 : τR ^ 10 * (325 / 100 : ℝ) < 1 / 2 := by rw [τR_def]; norm_num
      linarith
    have hv_pos : 0 < τR ^ 16 + τR ^ 20 * cosEval (statePsi z) (x / 80000) := by
      rw [hv_form]
      have h1 : -(211 / 10 : ℝ) * τR ^ 4 ≤ τR ^ 4 * cosEval (statePsi z) (x / 80000) := by
        nlinarith [τR_pow_nonneg 4]
      have h2 : τR ^ 4 * (211 / 10 : ℝ) < 1 := by rw [τR_def]; norm_num
      have h3 : 0 < 1 + τR ^ 4 * cosEval (statePsi z) (x / 80000) := by linarith
      exact mul_pos (by rw [τR_def]; positivity) h3
    exact ⟨hu_pos, hv_pos⟩
  have hinv_eq : ∀ θ : ℝ,
      ((1 / 2 - τR ^ 10) + (1 / 2 + τR ^ 10 * cosEval (statePhi z) θ) +
          1 * (τR ^ 16 * (1 + τR ^ 4 * cosEval (statePsi z) θ))) *
        (1 + τR ^ 10 * cosEval (stateQ z) θ) = 1 := by
    intro θ
    have h1 : (1 / 2 - τR ^ 10) + (1 / 2 + τR ^ 10 * cosEval (statePhi z) θ) +
          1 * (τR ^ 16 * (1 + τR ^ 4 * cosEval (statePsi z) θ)) =
        cosEval (cosUnit 0 + (τR ^ 10) • stateH z) θ := by
      rw [cosEval_add, cosEval_smul, cosEval_unit_zero]
      have hH_eval : cosEval (stateH z) θ =
          cosEval (statePhi z) θ - 1 + τR ^ 6 * (1 + τR ^ 4 * cosEval (statePsi z) θ) := by
        simp only [stateH_def, cosEval_add, cosEval_sub, cosEval_smul, cosEval_unit_zero]
      rw [hH_eval]
      ring
    have h2 : 1 + τR ^ 10 * cosEval (stateQ z) θ =
        cosEval (cosUnit 0 + (τR ^ 10) • stateQ z) θ := by
      rw [cosEval_add, cosEval_smul, cosEval_unit_zero]
    rw [h1, h2, ← cosEval_cosConv, hHQ_inv, cosEval_unit_zero]
  have hinv_div : ∀ x : ℝ,
      ((1 / 2 - τR ^ 10) + (1 / 2 + τR ^ 10 * cosEval (statePhi z) (x / 80000)) +
        1 * (τR ^ 16 + τR ^ 20 * cosEval (statePsi z) (x / 80000)))⁻¹ =
      1 + τR ^ 10 * cosEval (stateQ z) (x / 80000) := by
    intro x
    have hmul := hinv_eq (x / 80000)
    rw [← hv_form x] at hmul
    exact (eq_inv_of_mul_eq_one_right hmul).symm
  exact ⟨hpos_all, hinv_div⟩

private lemma fixedPoint_u_eq (z : StateSpace)
    (hPhi_summable_sq : Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * |cosAt (statePhi z) n|))
    (hPhi_mode : ∀ n : ℕ,
      -(25 / 16 : ℝ) * (n : ℝ) ^ 2 * cosAt (statePhi z) n + 4 * cosAt (a0Seq + z.1) n -
        2 * cosAt ((a0Seq + z.1) ⋆ (a0Seq + z.1)) n - (1 / 2 : ℝ) * cosAt (statePsi z) n +
        cosAt (remR1 z) n - 2 * cosAt (cosUnit 0) n = 0)
    (hinv_div : ∀ x : ℝ,
      ((1 / 2 - τR ^ 10) + (1 / 2 + τR ^ 10 * cosEval (statePhi z) (x / 80000)) +
        1 * (τR ^ 16 + τR ^ 20 * cosEval (statePsi z) (x / 80000)))⁻¹ =
        1 + τR ^ 10 * cosEval (stateQ z) (x / 80000))
    (hu_dd : ∀ x : ℝ,
      deriv (deriv (fun y ↦ 1 / 2 + τR ^ 10 * cosEval (statePhi z) (y / 80000))) x =
        -(τR ^ 10 / 80000 ^ 2) *
          ∑' n : ℕ, (n : ℝ) ^ 2 * cosAt (statePhi z) n * Real.cos (n * (x / 80000))) :
    ∀ x ∈ Ioo 0 (80000 * π),
      deriv (deriv (fun y ↦ 1 / 2 + τR ^ 10 * cosEval (statePhi z) (y / 80000))) x +
        reactionF₁ 4 (1 - τR ^ 16) (1 / 2 - τR ^ 10) 1
          (1 / 2 + τR ^ 10 * cosEval (statePhi z) (x / 80000))
          (τR ^ 16 + τR ^ 20 * cosEval (statePsi z) (x / 80000)) = 0 := by
  intro x _
  let θ : ℝ := x / 80000
  let aNew : CosSeq := a0Seq + z.1
  have hinv := hinv_div x
  have hF1 : reactionF₁ 4 (1 - τR ^ 16) (1 / 2 - τR ^ 10) 1
      (1 / 2 + τR ^ 10 * cosEval (statePhi z) θ)
      (τR ^ 16 + τR ^ 20 * cosEval (statePsi z) θ) =
      τR ^ 20 * (4 * cosEval aNew θ - 2 * cosEval (aNew ⋆ aNew) θ -
        (1 / 2 : ℝ) * cosEval (statePsi z) θ + cosEval (remR1 z) θ -
        2 * cosEval (cosUnit 0) θ) := by
    have hdiv : ∀ A : ℝ,
        A / ((1 / 2 - τR ^ 10) + (1 / 2 + τR ^ 10 * cosEval (statePhi z) θ) +
          1 * (τR ^ 16 + τR ^ 20 * cosEval (statePsi z) θ)) =
        A * (1 + τR ^ 10 * cosEval (stateQ z) θ) := fun A ↦ by
      rw [div_eq_mul_inv, hinv]
    rw [reactionF₁_apply, hdiv]
    have hp_a : cosEval (statePhi z) θ = cosEval aNew θ - 1 := by
      rw [statePhi_eq z, cosEval_add, ← neg_one_smul ℝ (cosUnit 0), cosEval_smul,
        cosEval_unit_zero]
      ring
    have hsq : cosEval (aNew ⋆ aNew) θ = cosEval aNew θ * cosEval aNew θ :=
      cosEval_cosConv _ _ _
    have hr1 : cosEval (remR1 z) θ =
        -((1 / 2 : ℝ) * τR ^ 6) * cosEval (stateQ z) θ -
        τR ^ 10 * (4 * (cosEval (statePhi z) θ * cosEval (statePhi z) θ *
            cosEval (statePhi z) θ) +
          cosEval (statePhi z) θ * cosEval (statePsi z) θ +
          (1 / 2 : ℝ) * (cosEval (stateQ z) θ * cosEval (statePsi z) θ)) -
        τR ^ 16 * (cosEval (statePhi z) θ * cosEval (stateQ z) θ) -
        τR ^ 20 * ((cosEval (statePhi z) θ * cosEval (stateQ z) θ) *
          cosEval (statePsi z) θ) := by
      simp only [remR1_def, cosEval_sub, cosEval_add, cosEval_smul, cosEval_cosConv]
    rw [hr1, hsq, cosEval_unit_zero, hp_a]
    ring
  have hcoeff : τR ^ 10 / 80000 ^ 2 = τR ^ 20 * (25 / 16 : ℝ) := by rw [τR_def]; norm_num
  have hcomb : -(25 / 16 : ℝ) *
        (∑' n : ℕ, (n : ℝ) ^ 2 * cosAt (statePhi z) n * Real.cos (n * θ)) +
      (4 * cosEval aNew θ - 2 * cosEval (aNew ⋆ aNew) θ - (1 / 2 : ℝ) * cosEval (statePsi z) θ +
        cosEval (remR1 z) θ - 2 * cosEval (cosUnit 0) θ) = 0 := by
    have hsPhi_neg : Summable (fun n : ℕ ↦
        (-(25 / 16 : ℝ)) * ((n : ℝ) ^ 2 * cosAt (statePhi z) n * Real.cos (n * θ))) :=
      (Summable.of_norm_bounded hPhi_summable_sq fun n ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
        calc (n : ℝ) ^ 2 * |cosAt (statePhi z) n| * |Real.cos (n * θ)|
            ≤ (n : ℝ) ^ 2 * |cosAt (statePhi z) n| * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
          _ = (n : ℝ) ^ 2 * |cosAt (statePhi z) n| := mul_one _).mul_left (-(25 / 16 : ℝ))
    have hsA : Summable (fun n : ℕ ↦ 4 * (cosAt aNew n * Real.cos (n * θ))) :=
      (cosEval_summable aNew θ).mul_left 4
    have hsB : Summable (fun n : ℕ ↦ 2 * (cosAt (aNew ⋆ aNew) n * Real.cos (n * θ))) :=
      (cosEval_summable (aNew ⋆ aNew) θ).mul_left 2
    have hsC : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) * (cosAt (statePsi z) n * Real.cos (n * θ))) :=
      (cosEval_summable (statePsi z) θ).mul_left (1 / 2)
    have hsD : Summable (fun n : ℕ ↦ cosAt (remR1 z) n * Real.cos (n * θ)) :=
      cosEval_summable (remR1 z) θ
    have hsE : Summable (fun n : ℕ ↦ 2 * (cosAt (cosUnit 0) n * Real.cos (n * θ))) :=
      (cosEval_summable (cosUnit 0) θ).mul_left 2
    have hs_rhs :
        -(25 / 16 : ℝ) * (∑' n : ℕ, (n : ℝ) ^ 2 * cosAt (statePhi z) n * Real.cos (n * θ)) +
          (4 * cosEval aNew θ - 2 * cosEval (aNew ⋆ aNew) θ -
            (1 / 2 : ℝ) * cosEval (statePsi z) θ + cosEval (remR1 z) θ -
            2 * cosEval (cosUnit 0) θ) =
        ∑' n : ℕ, (-(25 / 16 : ℝ) * (n : ℝ) ^ 2 * cosAt (statePhi z) n + 4 * cosAt aNew n -
          2 * cosAt (aNew ⋆ aNew) n - (1 / 2 : ℝ) * cosAt (statePsi z) n +
          cosAt (remR1 z) n - 2 * cosAt (cosUnit 0) n) * Real.cos (n * θ) := by
      have hs_all := (hsPhi_neg.hasSum.add
        ((((hsA.hasSum.sub hsB.hasSum).sub hsC.hasSum).add hsD.hasSum).sub hsE.hasSum)).tsum_eq
      simp only [_root_.tsum_mul_left] at hs_all
      simp only [cosEval_def]
      refine hs_all.symm.trans (tsum_congr fun n ↦ by ring)
    rw [hs_rhs]
    dsimp only [aNew]
    simp_rw [hPhi_mode, zero_mul, tsum_zero]
  rw [hu_dd x]
  change -(τR ^ 10 / 80000 ^ 2) *
      ∑' n : ℕ, (n : ℝ) ^ 2 * cosAt (statePhi z) n * Real.cos (n * θ) + _ = 0
  rw [hF1, hcoeff]
  linear_combination τR ^ 20 * hcomb

private lemma fixedPoint_v_eq (z : StateSpace)
    (h2PhiQ_a : (2 : ℝ) • statePhi z + stateQ z =
      (a0Seq + z.1) - (τR ^ 6) • (cosUnit 0 + (τR ^ 4) • statePsi z) -
        (τR ^ 10) • (stateH z ⋆ stateQ z))
    (h2PhiQ_w : (2 : ℝ) • statePhi z + stateQ z = a0Seq + (2 : ℝ) • z.1 + (2 : ℝ) • z.2.2)
    (hPsi_summable_sq : Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * |cosAt (statePsi z) n|))
    (hPsi_mode : ∀ n : ℕ,
      -(1 / 8 : ℝ) * (n : ℝ) ^ 2 * cosAt (statePsi z) n +
        cosAt (a0Seq + z.1 + remR2 z) n = 0)
    (hinv_div : ∀ x : ℝ,
      ((1 / 2 - τR ^ 10) + (1 / 2 + τR ^ 10 * cosEval (statePhi z) (x / 80000)) +
        1 * (τR ^ 16 + τR ^ 20 * cosEval (statePsi z) (x / 80000)))⁻¹ =
        1 + τR ^ 10 * cosEval (stateQ z) (x / 80000))
    (hv_dd : ∀ x : ℝ,
      deriv (deriv (fun y ↦ τR ^ 16 + τR ^ 20 * cosEval (statePsi z) (y / 80000))) x =
        -(τR ^ 20 / 80000 ^ 2) *
          ∑' n : ℕ, (n : ℝ) ^ 2 * cosAt (statePsi z) n * Real.cos (n * (x / 80000))) :
    ∀ x ∈ Ioo 0 (80000 * π),
      800 * deriv (deriv (fun y ↦ τR ^ 16 + τR ^ 20 * cosEval (statePsi z) (y / 80000))) x +
        reactionF₂ (1 / 2 - τR ^ 10) 1 2
          (1 / 2 + τR ^ 10 * cosEval (statePhi z) (x / 80000))
          (τR ^ 16 + τR ^ 20 * cosEval (statePsi z) (x / 80000)) = 0 := by
  intro x _
  let θ : ℝ := x / 80000
  let aNew : CosSeq := a0Seq + z.1
  have hinv := hinv_div x
  have hF2 : reactionF₂ (1 / 2 - τR ^ 10) 1 2
      (1 / 2 + τR ^ 10 * cosEval (statePhi z) θ)
      (τR ^ 16 + τR ^ 20 * cosEval (statePsi z) θ) =
      τR ^ 26 * (cosEval aNew θ + cosEval (remR2 z) θ) := by
    have hdiv : ∀ A : ℝ,
        A / ((1 / 2 - τR ^ 10) + (1 / 2 + τR ^ 10 * cosEval (statePhi z) θ) +
          1 * (τR ^ 16 + τR ^ 20 * cosEval (statePsi z) θ)) =
        A * (1 + τR ^ 10 * cosEval (stateQ z) θ) := fun A ↦ by
      rw [div_eq_mul_inv, hinv]
    rw [reactionF₂_apply, hdiv]
    have h2pq_a : 2 * cosEval (statePhi z) θ + cosEval (stateQ z) θ =
        cosEval aNew θ - τR ^ 6 * (1 + τR ^ 4 * cosEval (statePsi z) θ) -
          τR ^ 10 * (cosEval (stateH z) θ * cosEval (stateQ z) θ) := by
      have he := congrArg (fun c : CosSeq ↦ cosEval c θ) h2PhiQ_a
      simp only [cosEval_add, cosEval_sub, cosEval_smul, cosEval_unit_zero,
        cosEval_cosConv] at he
      simpa only [aNew, cosEval_add] using he
    have h2pq_w : 2 * cosEval (statePhi z) θ + cosEval (stateQ z) θ =
        cosEval (a0Seq + (2 : ℝ) • z.1 + (2 : ℝ) • z.2.2) θ := by
      calc 2 * cosEval (statePhi z) θ + cosEval (stateQ z) θ
          = cosEval ((2 : ℝ) • statePhi z + stateQ z) θ := by rw [cosEval_add, cosEval_smul]
        _ = cosEval (a0Seq + (2 : ℝ) • z.1 + (2 : ℝ) • z.2.2) θ := by rw [h2PhiQ_w]
    have hr2 : cosEval (remR2 z) θ =
        -(τR ^ 6 * (1 + τR ^ 4 * cosEval (statePsi z) θ)) -
        τR ^ 10 * (cosEval (stateH z) θ * cosEval (stateQ z) θ) +
        τR ^ 4 * (cosEval (a0Seq + (2 : ℝ) • z.1 + (2 : ℝ) • z.2.2) θ *
          cosEval (statePsi z) θ) +
        2 * τR ^ 10 * (cosEval (statePhi z) θ * cosEval (stateQ z) θ) +
        2 * τR ^ 14 * ((cosEval (statePhi z) θ * cosEval (stateQ z) θ) *
          cosEval (statePsi z) θ) := by
      simp only [remR2_def, cosEval_add, cosEval_sub, cosEval_smul, cosEval_unit_zero,
        cosEval_cosConv]
      ring
    have hprod : (1 + τR ^ 4 * cosEval (statePsi z) θ) *
          (2 * cosEval (statePhi z) θ + cosEval (stateQ z) θ +
            2 * τR ^ 10 * (cosEval (statePhi z) θ * cosEval (stateQ z) θ)) =
        cosEval aNew θ + cosEval (remR2 z) θ := by
      linear_combination (1 : ℝ) * h2pq_a +
        (τR ^ 4 * cosEval (statePsi z) θ) * h2pq_w - hr2
    calc 2 * (1 / 2 + τR ^ 10 * cosEval (statePhi z) θ) *
            (τR ^ 16 + τR ^ 20 * cosEval (statePsi z) θ) *
            (1 + τR ^ 10 * cosEval (stateQ z) θ) -
          (τR ^ 16 + τR ^ 20 * cosEval (statePsi z) θ)
        = τR ^ 26 * ((1 + τR ^ 4 * cosEval (statePsi z) θ) *
            (2 * cosEval (statePhi z) θ + cosEval (stateQ z) θ +
              2 * τR ^ 10 * (cosEval (statePhi z) θ * cosEval (stateQ z) θ))) := by
          rw [show τR ^ 26 = τR ^ 16 * τR ^ 10 by ring]
          ring
      _ = τR ^ 26 * (cosEval aNew θ + cosEval (remR2 z) θ) := by rw [hprod]
  have hcoeff : 800 * (τR ^ 20 / 80000 ^ 2) = τR ^ 26 * (1 / 8 : ℝ) := by rw [τR_def]; norm_num
  have hcomb : -(1 / 8 : ℝ) *
        (∑' n : ℕ, (n : ℝ) ^ 2 * cosAt (statePsi z) n * Real.cos (n * θ)) +
      (cosEval aNew θ + cosEval (remR2 z) θ) = 0 := by
    have hsPsi_neg : Summable (fun n : ℕ ↦
        (-(1 / 8 : ℝ)) * ((n : ℝ) ^ 2 * cosAt (statePsi z) n * Real.cos (n * θ))) :=
      (Summable.of_norm_bounded hPsi_summable_sq fun n ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
        calc (n : ℝ) ^ 2 * |cosAt (statePsi z) n| * |Real.cos (n * θ)|
            ≤ (n : ℝ) ^ 2 * |cosAt (statePsi z) n| * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
          _ = (n : ℝ) ^ 2 * |cosAt (statePsi z) n| := mul_one _).mul_left (-(1 / 8 : ℝ))
    have hs_rhs :
        -(1 / 8 : ℝ) * (∑' n : ℕ, (n : ℝ) ^ 2 * cosAt (statePsi z) n * Real.cos (n * θ)) +
          (cosEval aNew θ + cosEval (remR2 z) θ) =
        ∑' n : ℕ, (-(1 / 8 : ℝ) * (n : ℝ) ^ 2 * cosAt (statePsi z) n +
          cosAt (aNew + remR2 z) n) * Real.cos (n * θ) := by
      have hs_all := (hsPsi_neg.hasSum.add
        ((cosEval_summable aNew θ).hasSum.add (cosEval_summable (remR2 z) θ).hasSum)).tsum_eq
      rw [_root_.tsum_mul_left] at hs_all
      simp only [cosEval_def]
      refine hs_all.symm.trans (tsum_congr fun n ↦ ?_)
      simp only [cosAt_add]
      ring
    rw [hs_rhs]
    dsimp only [aNew]
    simp_rw [hPsi_mode, zero_mul, tsum_zero]
  rw [hv_dd x]
  change 800 * (-(τR ^ 20 / 80000 ^ 2) *
      ∑' n : ℕ, (n : ℝ) ^ 2 * cosAt (statePsi z) n * Real.cos (n * θ)) + _ = 0
  rw [hF2, show 800 * (-(τR ^ 20 / 80000 ^ 2) *
      ∑' n : ℕ, (n : ℝ) ^ 2 * cosAt (statePsi z) n * Real.cos (n * θ)) =
    -(800 * (τR ^ 20 / 80000 ^ 2)) *
      ∑' n : ℕ, (n : ℝ) ^ 2 * cosAt (statePsi z) n * Real.cos (n * θ) by ring, hcoeff]
  linear_combination τR ^ 26 * hcomb

private lemma fixedPoint_predator_gt_and_nonconst (z : StateSpace)
    (hz_mem : z ∈ closedBall (0 : StateSpace) rBall)
    (hPsi_summable_sq : Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * |cosAt (statePsi z) n|)) :
    let u : ℝ → ℝ := fun x ↦ 1 / 2 + τR ^ 10 * cosEval (statePhi z) (x / 80000)
    let v : ℝ → ℝ := fun x ↦ τR ^ 16 + τR ^ 20 * cosEval (statePsi z) (x / 80000)
    (u 0 ≠ u (80000 * π) ∧ v 0 ≠ v (80000 * π)) ∧
      steadyStatePredatorBound 4 (1 - τR ^ 16) 2 < v 0 ∧
      ∃ x ∈ Ioo 0 (80000 * π), steadyStatePredatorBound 4 (1 - τR ^ 16) 2 < v x := by
  intro u v
  have hM_eq : steadyStatePredatorBound 4 (1 - τR ^ 16) 2 = τR ^ 16 * (1 + τR ^ 8) := by
    rw [steadyStatePredatorBound_apply, axialRoot₁_def]
    have hdisc : Real.sqrt (4 ^ 2 - 4 * 4 * (1 - τR ^ 16)) = 4 * τR ^ 8 := by
      rw [show (4 : ℝ) ^ 2 - 4 * 4 * (1 - τR ^ 16) = (4 * τR ^ 8) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    rw [hdisc]
    ring
  obtain ⟨hz1_norm, hz21_norm, _⟩ := state_bounds_of_mem hz_mem
  have hv0_gt : steadyStatePredatorBound 4 (1 - τR ^ 16) 2 < v 0 := by
    have hPsi0_eval : cosEval (statePsi z) 0 = cosEval Psi0Seq 0 + 22 * cosEval z.2.1 0 := by
      simp [statePsi_def, cosEval_add, cosEval_smul]
    have hz21_0 : |cosEval z.2.1 0| ≤ 7 / 200 := by
      simpa [rBall_def] using (abs_cosEval_le z.2.1 0).trans hz21_norm
    obtain ⟨hz21_lb, _⟩ := abs_le.mp hz21_0
    have hPsi0_lb : (57 / 2500 : ℝ) ≤ cosEval (statePsi z) 0 := by
      rw [hPsi0_eval, Psi0Seq_eval_zero]
      linarith
    have hv0_eq : v 0 = τR ^ 16 * (1 + τR ^ 4 * cosEval (statePsi z) 0) := by
      dsimp [v]; rw [zero_div]; ring
    rw [hM_eq, hv0_eq]
    have h1 : τR ^ 4 * (57 / 2500 : ℝ) ≤ τR ^ 4 * cosEval (statePsi z) 0 :=
      mul_le_mul_of_nonneg_left hPsi0_lb (τR_pow_nonneg 4)
    have h2 : τR ^ 8 < τR ^ 4 * (57 / 2500 : ℝ) := by rw [τR_def]; norm_num
    nlinarith [show (0 : ℝ) < τR ^ 16 by rw [τR_def]; positivity]
  have hv_int : ∃ x ∈ Ioo 0 (80000 * π), steadyStatePredatorBound 4 (1 - τR ^ 16) 2 < v x := by
    have hv_cont' : Continuous v := by
      obtain ⟨hc2, _, _⟩ := cosEval_contDiff_two hPsi_summable_sq
      exact continuous_const.add (continuous_const.mul (hc2.continuous.comp
        (continuous_id.div_const 80000)))
    have hopen : IsOpen (v ⁻¹' Ioi (steadyStatePredatorBound 4 (1 - τR ^ 16) 2)) :=
      isOpen_Ioi.preimage hv_cont'
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hopen 0 hv0_gt
    let L : ℝ := 80000 * π
    let x₀ : ℝ := min (L / 2) (δ / 2)
    have hx₀_pos : 0 < x₀ := lt_min (by positivity) (half_pos hδ_pos)
    have hx₀_lt : x₀ < L := (min_le_left _ _).trans_lt (by linarith [show 0 < L by positivity])
    have hx₀_ball : x₀ ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx₀_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
    exact ⟨x₀, ⟨hx₀_pos, hx₀_lt⟩, hδ_ball hx₀_ball⟩
  have hnonconst : u 0 ≠ u (80000 * π) ∧ v 0 ≠ v (80000 * π) := by
    have hL_div : (80000 * π) / 80000 = π := by ring
    have hPhi_diff : cosEval (statePhi z) 0 - cosEval (statePhi z) π =
        (cosEval a0Seq 0 - cosEval a0Seq π) + (cosEval z.1 0 - cosEval z.1 π) := by
      rw [statePhi_eq z, cosEval_add, cosEval_add, cosEval_add, cosEval_add]
      have hu0 : cosEval (-(cosUnit 0)) 0 = cosEval (-(cosUnit 0)) π := by
        rw [show -(cosUnit 0) = (-1 : ℝ) • cosUnit 0 by simp, cosEval_smul, cosEval_smul,
          cosEval_unit_zero, cosEval_unit_zero]
      linarith
    have hz1_0_abs : |cosEval z.1 0| ≤ 7 / 200 := by
      simpa [rBall_def] using (abs_cosEval_le z.1 0).trans hz1_norm
    have hz1_pi_abs : |cosEval z.1 π| ≤ 7 / 200 := by
      simpa [rBall_def] using (abs_cosEval_le z.1 π).trans hz1_norm
    obtain ⟨hz1_0_lb, hz1_0_ub⟩ := abs_le.mp hz1_0_abs
    obtain ⟨hz1_pi_lb, hz1_pi_ub⟩ := abs_le.mp hz1_pi_abs
    have hu_gt : u (80000 * π) < u 0 := by
      dsimp [u]
      rw [zero_div, hL_div]
      have hdiff_pos : 0 < cosEval (statePhi z) 0 - cosEval (statePhi z) π := by
        rw [hPhi_diff, a0Seq_eval_zero_sub_pi]; linarith
      nlinarith [show (0 : ℝ) < τR ^ 10 by rw [τR_def]; positivity]
    have hz21_0_abs : |cosEval z.2.1 0| ≤ 7 / 200 := by
      simpa [rBall_def] using (abs_cosEval_le z.2.1 0).trans hz21_norm
    have hz21_pi_abs : |cosEval z.2.1 π| ≤ 7 / 200 := by
      simpa [rBall_def] using (abs_cosEval_le z.2.1 π).trans hz21_norm
    obtain ⟨hz21_0_lb, hz21_0_ub⟩ := abs_le.mp hz21_0_abs
    obtain ⟨hz21_pi_lb, hz21_pi_ub⟩ := abs_le.mp hz21_pi_abs
    have hPsi_diff : cosEval (statePsi z) 0 - cosEval (statePsi z) π =
        (cosEval Psi0Seq 0 - cosEval Psi0Seq π) + 22 * (cosEval z.2.1 0 - cosEval z.2.1 π) := by
      simp only [statePsi_def, cosEval_add, cosEval_smul]
      ring
    have hv_gt : v (80000 * π) < v 0 := by
      dsimp [v]
      rw [zero_div, hL_div]
      have hdiff_pos : 0 < cosEval (statePsi z) 0 - cosEval (statePsi z) π := by
        rw [hPsi_diff, Psi0Seq_eval_zero_sub_pi]; linarith
      nlinarith [show (0 : ℝ) < τR ^ 20 by rw [τR_def]; positivity]
    exact ⟨hu_gt.ne', hv_gt.ne'⟩
  exact ⟨hnonconst, hv0_gt, hv_int⟩

/-- **Explicit genuine-carrier counterexample to Proposition 1's pointwise predator bound**
(`main.tex`, Proposition 1 / `\label{prop5}`, lines 516 & 529): at `σ = 4`, `η = 1 - τ¹⁶`,
`α = 1 / 2 - τ¹⁰`, `β = 1`, `γ = 2`, `d = 800`, `L = 80000 * π` (`τ = 1 / 10`), all standing
hypotheses including `transcriticalThreshold α γ η < σ` hold, yet there exists a strictly
positive, spatially non-constant `C²` solution `(u, v)` of `IsNeumannSteadyState` violating
`v(x) < steadyStatePredatorBound σ η γ` at `x = 0` and on an interior subinterval of `(0, L)`. -/
theorem exists_coexisting_neumannSteadyState_gt_predatorBound :
    ∃ (σ η α β γ d L : ℝ) (u v : ℝ → ℝ),
      0 < σ ∧ 0 < η ∧ 4 * η < σ ∧ 0 < α ∧ 0 < β ∧ 1 < γ ∧ 0 < d ∧ 0 < L ∧
        transcriticalThreshold α γ η < σ ∧
        IsNeumannSteadyState σ η α β γ d L u v ∧
        (∀ x ∈ Icc 0 L, 0 < u x ∧ 0 < v x) ∧
        (u 0 ≠ u L ∧ v 0 ≠ v L) ∧
        steadyStatePredatorBound σ η γ < v 0 ∧
        ∃ x ∈ Ioo 0 L, steadyStatePredatorBound σ η γ < v x := by
  obtain ⟨z, hz_mem, hz_fix⟩ := exists_fixedPoint_mapT
  rw [mapT_def] at hz_fix
  have hz1 : nextDPhi z = z.1 := congrArg Prod.fst hz_fix
  have hz2 : nextDPsi z = z.2.1 := congrArg (fun p : StateSpace ↦ p.2.1) hz_fix
  have hz3 : nextDQ z = z.2.2 := congrArg (fun p : StateSpace ↦ p.2.2) hz_fix
  obtain ⟨hHQ_inv, h2PhiQ_a, h2PhiQ_w⟩ := fixedPoint_hq_inv z hz3
  obtain ⟨hz1_0, hPsi_zero, hPsi_succ, hPsi_mode, hPsi_summable_sq⟩ :=
    fixedPoint_psi_modes z hz1 hz2
  obtain ⟨hPhi_summable_sq, hPhi_mode⟩ :=
    fixedPoint_phi_modes z hz1 hz1_0 hPsi_zero hPsi_succ
  obtain ⟨hpos_all, hinv_div⟩ := fixedPoint_pos_and_inv z hz_mem hHQ_inv
  obtain ⟨hu_c2, hu_neumann, hu_dd⟩ :=
    cosEval_rescaled_c2 hPhi_summable_sq (1 / 2) (τR ^ 10)
  obtain ⟨hv_c2, hv_neumann, hv_dd⟩ :=
    cosEval_rescaled_c2 hPsi_summable_sq (τR ^ 16) (τR ^ 20)
  have hu_eq := fixedPoint_u_eq z hPhi_summable_sq hPhi_mode hinv_div hu_dd
  have hv_eq := fixedPoint_v_eq z h2PhiQ_a h2PhiQ_w hPsi_summable_sq hPsi_mode hinv_div hv_dd
  obtain ⟨hnonconst, hv0_gt, hv_int⟩ :=
    fixedPoint_predator_gt_and_nonconst z hz_mem hPsi_summable_sq
  have hsol : IsNeumannSteadyState 4 (1 - τR ^ 16) (1 / 2 - τR ^ 10) 1 2 800 (80000 * π)
      (fun x ↦ 1 / 2 + τR ^ 10 * cosEval (statePhi z) (x / 80000))
      (fun x ↦ τR ^ 16 + τR ^ 20 * cosEval (statePsi z) (x / 80000)) :=
    { u_c2 := hu_c2, v_c2 := hv_c2, u_eq := hu_eq, v_eq := hv_eq,
      u_neumann := hu_neumann, v_neumann := hv_neumann }
  have htc : transcriticalThreshold (1 / 2 - τR ^ 10) 2 (1 - τR ^ 16) < 4 := by
    rw [transcriticalThreshold_apply]
    have hden : (0 : ℝ) < (1 / 2 - τR ^ 10) * (2 - (1 / 2 - τR ^ 10) - 1) := by
      rw [τR_def]; norm_num
    rw [div_lt_iff₀ hden, τR_def]
    norm_num
  refine ⟨4, 1 - τR ^ 16, 1 / 2 - τR ^ 10, 1, 2, 800, 80000 * π,
    fun x ↦ 1 / 2 + τR ^ 10 * cosEval (statePhi z) (x / 80000),
    fun x ↦ τR ^ 16 + τR ^ 20 * cosEval (statePsi z) (x / 80000),
    by norm_num, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num, by positivity,
    htc, hsol, fun x _ ↦ hpos_all x, hnonconst, hv0_gt, hv_int⟩
  · rw [τR_def]; norm_num
  · rw [τR_def]; norm_num
  · rw [τR_def]; norm_num

/-- **Refutation of Proposition 1's printed pointwise bound `v(x) < M^*`**
(`main.tex`, Proposition 1 / `\label{prop5}`, line 516 & line 529): even under all standing
assumptions including `transcriticalThreshold α γ η < σ` and strict positivity `(u, v) > 0` on
`[0, L]`, `IsNeumannSteadyState` does not imply `v(x) < steadyStatePredatorBound σ η γ` for all
`x ∈ (0, L)`. -/
theorem not_forall_coexisting_neumannSteadyState_lt_predatorBound :
    ¬ ∀ (σ η α β γ d L : ℝ) (u v : ℝ → ℝ),
      0 < σ → 0 < η → 4 * η < σ → 0 < α → 0 < β → 1 < γ → 0 < d → 0 < L →
      transcriticalThreshold α γ η < σ →
      IsNeumannSteadyState σ η α β γ d L u v →
      (∀ x ∈ Icc 0 L, 0 < u x ∧ 0 < v x) →
      ∀ x ∈ Ioo 0 L, v x < steadyStatePredatorBound σ η γ := by
  intro hall
  obtain ⟨σ, η, α, β, γ, d, L, u, v, hσ, hη, h4η, hα, hβ, hγ, hd, hL, htc, hsol, hpos, _, _,
    x₀, hx₀, hgt⟩ := exists_coexisting_neumannSteadyState_gt_predatorBound
  exact not_lt_of_gt hgt (hall σ η α β γ d L u v hσ hη h4η hα hβ hγ hd hL htc hsol hpos x₀ hx₀)

end Papers.arxiv_2302_02582
