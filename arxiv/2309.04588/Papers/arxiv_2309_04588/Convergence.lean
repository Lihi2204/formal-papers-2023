/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apostolos I. Rikos, Wei Jiang, Themistoklis
   Charalambous, Karl H. Johansson, "Distributed Optimization via Gradient Descent with
   Event-Triggered Zooming over Quantized Communication", arXiv:2309.04588 (v1),
   https://arxiv.org/abs/2309.04588. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.DistributedGradient
public import Papers.arxiv_2309_04588.Assumptions

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Neighborhood Convergence and Zooming Precision (`arXiv:2309.04588v1`)

This module proves the repaired and full-range convergence theorems for Algorithm 1 (GraDeZoQuC)
and Remark 2 (`ε_s = 0` asymptotic precision) inside `namespace Papers.arxiv_2309_04588`.

## Main declarations

- **Gradient-step contraction and heterogeneous initial deviation**:
  `nodeMean_gradHalfStep_const`, `nodeMean_gradHalfStep_eq_sub_avgGrad_add`,
  `norm_gradStep_avgCost_sub_sq_le`, `theorem1_step_zero_nonconsensus`.
- **Repaired Theorem 1 (rescaled step size `α ∈ ((μ + L) / (4 μ L), 2 / (μ + L))`)**:
  `theorem1_repaired_consensus_step`, `theorem1_repaired_run`, `theorem1_repaired_scalar`,
  `theorem1_repaired_phase_unroll`.
- **Normalized step-size variant recovering literal `theta`**:
  `theorem1_normalized_step_exact_theta`.
- **Full-range Theorem 1 (`α ∈ (0, 2 / (μ + L))`, covering Section V `α = 0.12`)**:
  `fullRangeRate`, `fullRangeFloor`, `fullRangeRate_pos_and_lt_one`,
  `theorem1_full_range_step`, `theorem1_full_range_run`, `theorem1_full_range_phase_unroll`.
- **Remark 2 (infinite zooming convergence precision)**:
  `zoomedQuantLevel_tendsto_zero`, `remark2_exact_convergence_of_infinite_zooming`.

## Source correspondence

Corresponds to `arXiv:2309.04588v1`:
- Section IV.A, Theorem 1 (Eqs. (7), (8a), (8b)): repaired and normalized convergence theorems.
- Section IV.A, Remark 2 (Convergence Precision): `zoomedQuantLevel_tendsto_zero`,
  `remark2_exact_convergence_of_infinite_zooming`.
- Section V (Simulation Results): full-range convergence covering `α = 0.12` via
  `theorem1_full_range_run` and `theorem1_full_range_phase_unroll`. See
  `README.md#formalization-notes` for formalization notes.
-/

public section

namespace Papers.arxiv_2309_04588

/-! ### Gradient-Step Contraction and Young Decomposition Helpers -/

section ContractionHelpers

private lemma norm_add_sq_le_two {E : Type*} [NormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have htri : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
  have hsq1 : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (u + v), norm_nonneg u, norm_nonneg v]) htri
  have hsq2 : 0 ≤ (‖u‖ - ‖v‖) ^ 2 := sq_nonneg (‖u‖ - ‖v‖)
  linarith

private lemma norm_add_sq_le_young {E : Type*} [NormedAddCommGroup E] (u v : E) {η : ℝ}
    (hη : 0 < η) :
    ‖u + v‖ ^ 2 ≤ (1 + 1 / η) * ‖u‖ ^ 2 + (1 + η) * ‖v‖ ^ 2 := by
  have htri : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
  have hsq1 : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (u + v), norm_nonneg u, norm_nonneg v]) htri
  have hsq2 : 0 ≤ (‖u‖ - η * ‖v‖) ^ 2 := sq_nonneg (‖u‖ - η * ‖v‖)
  have hmul : 2 * η * (‖u‖ * ‖v‖) ≤ ‖u‖ ^ 2 + η ^ 2 * ‖v‖ ^ 2 := by nlinarith
  have hdiv : 2 * (‖u‖ * ‖v‖) ≤ (1 / η) * ‖u‖ ^ 2 + η * ‖v‖ ^ 2 := by
    have hinv : 0 ≤ (1 / η) := (div_pos one_pos hη).le
    have hmul' := mul_le_mul_of_nonneg_left hmul hinv
    have hl : (1 / η) * (2 * η * (‖u‖ * ‖v‖)) = 2 * (‖u‖ * ‖v‖) := by
      field_simp [hη.ne']
    have hr : (1 / η) * (‖u‖ ^ 2 + η ^ 2 * ‖v‖ ^ 2) = (1 / η) * ‖u‖ ^ 2 + η * ‖v‖ ^ 2 := by
      field_simp [hη.ne']
    linarith
  linarith

/-- On a consensus profile `∀ i, x i = xHat`, the empirical mean of local gradient half-steps
`gradHalfStep α g x` equals the average-cost gradient step `xHat - α • avgGrad g xHat`. -/
theorem nodeMean_gradHalfStep_const {V ι : Type*} [Fintype V] [Nonempty V]
    (α : ℝ) (g : V → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    {x : V → EuclideanSpace ℝ ι} {xHat : EuclideanSpace ℝ ι} (hx : ∀ i : V, x i = xHat) :
    nodeMean (gradHalfStep α g x) = xHat - α • avgGrad g xHat := by
  rw [nodeMean_def, avgGrad_def]
  have hsum :
      ∑ i : V, gradHalfStep α g x i = ∑ i : V, (xHat - α • g i xHat) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [gradHalfStep_apply, hx i]
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul]
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [one_div_mul_cancel hn, one_smul, ← Finset.smul_sum, smul_comm]

/-- Decomposition of `nodeMean (gradHalfStep α g x)` into the mean-iterate average gradient step
plus the gradient discrepancy across heterogeneous node estimates. -/
theorem nodeMean_gradHalfStep_eq_sub_avgGrad_add {V ι : Type*} [Fintype V] [Nonempty V]
    (α : ℝ) (g : V → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : V → EuclideanSpace ℝ ι) :
    nodeMean (gradHalfStep α g x) =
      (nodeMean x - α • avgGrad g (nodeMean x)) +
        ((1 : ℝ) / Fintype.card V) • ∑ i : V, α • (g i (nodeMean x) - g i (x i)) := by
  set xHat := nodeMean x
  have hconst : nodeMean (fun _ : V ↦ xHat) = xHat := nodeMean_const xHat
  rw [nodeMean_def, avgGrad_def]
  have hterm :
      ∑ i : V, gradHalfStep α g x i =
        (∑ _i : V, xHat) - (α • ∑ i : V, g i xHat) +
          ∑ i : V, α • (g i xHat - g i (x i)) := by
    have hrhs :
        (∑ _i : V, xHat) - (α • ∑ i : V, g i xHat) + ∑ i : V, α • (g i xHat - g i (x i)) =
          ∑ i : V, (xHat - α • g i xHat + α • (g i xHat - g i (x i))) := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    have hlhs :
        ∑ i : V, gradHalfStep α g x i =
          ∑ i : V, (x i - α • g i (x i)) :=
      Finset.sum_congr rfl fun i _ ↦ gradHalfStep_apply α g x i
    rw [hlhs, hrhs]
    calc ∑ i : V, (x i - α • g i (x i))
        = (∑ i : V, x i) - ∑ i : V, α • g i (x i) := Finset.sum_sub_distrib _ _
      _ = (∑ _i : V, xHat) - ∑ i : V, α • g i (x i) := by
          congr 1
          have hmean : ((1 : ℝ) / Fintype.card V) • ∑ i : V, x i = xHat := by
            rw [← nodeMean_def]
          have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
          calc ∑ i : V, x i
              = (Fintype.card V : ℝ) • (((1 : ℝ) / Fintype.card V) • ∑ i : V, x i) := by
                rw [smul_smul, mul_one_div_cancel hn, one_smul]
            _ = (Fintype.card V : ℝ) • xHat := by rw [hmean]
            _ = ∑ _i : V, xHat := by
                rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
      _ = ∑ i : V, (xHat - α • g i (x i)) := (Finset.sum_sub_distrib _ _).symm
      _ = ∑ i : V, (xHat - α • g i xHat + α • (g i xHat - g i (x i))) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_sub]
          abel
  rw [hterm, smul_add, smul_sub, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [one_div_mul_cancel hn, one_smul, smul_comm]

/-- Nesterov strong-smooth gradient contraction for `avgCost f`: for `0 ≤ γ ≤ 2 / (μ + L)`,
`‖(xBar - γ • avgGrad g xBar) - xStar‖² ≤ (1 - 2 * γ * μ * L / (μ + L)) * ‖xBar - xStar‖²`. -/
theorem norm_gradStep_avgCost_sub_sq_le {V ι : Type*} [Fintype V] [Nonempty V] [Fintype ι]
    {f : V → EuclideanSpace ℝ ι → ℝ} {g : V → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {μ L : V → ℝ} (hf : HasSmoothStronglyConvexCosts f g μ L)
    {xStar : EuclideanSpace ℝ ι} (hmin : IsMinOn (globalCost f) Set.univ xStar)
    {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 2 / (globalConvexConst μ + globalSmoothConst L))
    (xBar : EuclideanSpace ℝ ι) :
    ‖(xBar - γ • avgGrad g xBar) - xStar‖ ^ 2 ≤
      (1 - 2 * γ * globalConvexConst μ * globalSmoothConst L /
        (globalConvexConst μ + globalSmoothConst L)) * ‖xBar - xStar‖ ^ 2 := by
  have hmin_avg : IsMinOn (avgCost f) Set.univ xStar := by
    rw [isMinOn_univ_iff] at hmin ⊢
    intro y
    have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
    have hmul := hmin y
    rw [globalCost_eq_card_mul_avgCost, globalCost_eq_card_mul_avgCost] at hmul
    exact le_of_mul_le_mul_left hmul hn
  have hgrad0 : avgGrad g xStar = 0 := (avgCost_hasLipschitzGrad hf).grad_eq_zero_of_isMin hmin_avg
  set μG := globalConvexConst μ
  set LG := globalSmoothConst L
  have hnest := TauCeti.norm_gradStep_sub_sq_le_of_strongConvexOn_of_hasLipschitzGrad
    (globalConvexConst_pos hf) (globalSmoothConst_pos hf)
    (avgCost_strongConvexOn hf) (avgCost_hasLipschitzGrad hf) hγ0 hγ1 xBar xStar
  rw [hgrad0, smul_zero, sub_zero] at hnest
  have hμpos : 0 < μG := globalConvexConst_pos hf
  have hLpos : 0 < LG := globalSmoothConst_pos hf
  have hsum_pos : 0 < μG + LG := add_pos hμpos hLpos
  have hrate_le : (1 - μG * γ) ^ 2 ≤ 1 - 2 * γ * μG * LG / (μG + LG) := by
    have hmul : γ * (μG + LG) ≤ 2 := (le_div_iff₀ hsum_pos).1 hγ1
    have hdiff_nn : 0 ≤ μG ^ 2 * γ * (2 - γ * (μG + LG)) :=
      mul_nonneg (mul_nonneg (sq_nonneg μG) hγ0) (sub_nonneg.2 hmul)
    have hid :
        (μG + LG) * ((1 - 2 * γ * μG * LG / (μG + LG)) - (1 - μG * γ) ^ 2) =
          μG ^ 2 * γ * (2 - γ * (μG + LG)) := by
      field_simp [hsum_pos.ne']
      ring
    have hmul_nn : 0 ≤ (μG + LG) * ((1 - 2 * γ * μG * LG / (μG + LG)) - (1 - μG * γ) ^ 2) := by
      linarith [hdiff_nn, hid]
    have hsub_nn : 0 ≤ (1 - 2 * γ * μG * LG / (μG + LG)) - (1 - μG * γ) ^ 2 :=
      nonneg_of_mul_nonneg_right hmul_nn hsum_pos
    linarith
  exact hnest.trans (mul_le_mul_of_nonneg_right hrate_le (sq_nonneg _))

end ContractionHelpers

/-! ### Repaired Contraction and Normalized Step-Size Bounds -/

section RepairedTheorem1

/-- Repaired single-step neighborhood contraction on a consensus iterate `x`: under
`IsRepairedValidStepSize` (`α ∈ ((μ + L) / (4 μ L), 2 / (μ + L))` and
`δ ∈ (0, repairedDeltaUpperBound μ L α)`), FiTQuAC after `gradHalfStep α g x` contracts by
`repairedTheta` with error floor `8 * p * Δ²` (and hence also
`quantErrorBoundDim p n (α / n) L δ Δ`). -/
theorem theorem1_repaired_consensus_step
    {V ι : Type*} [Fintype V] [Nonempty V] [Fintype ι] [Nonempty ι] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] {D : ℕ} (hG : G.IsStronglyConnectedWithin D)
    {f : V → EuclideanSpace ℝ ι → ℝ} {g : V → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {μ L : V → ℝ} (hf : HasSmoothStronglyConvexCosts f g μ L)
    {xStar : EuclideanSpace ℝ ι} (hmin : IsMinOn (globalCost f) Set.univ xStar)
    {α δ Δ : ℝ} (hΔ : 0 < Δ)
    (hvalid : IsRepairedValidStepSize (globalConvexConst μ) (globalSmoothConst L) α δ)
    {x xNext : V → EuclideanSpace ℝ ι} (hcons : ∀ i j : V, x i = x j)
    (hftqac : IsFtqacConsensusOutput G D Δ (gradHalfStep α g x) xNext) :
    ‖nodeMean xNext - xStar‖ ^ 2 <
        repairedTheta (globalConvexConst μ) (globalSmoothConst L) α δ *
          ‖nodeMean x - xStar‖ ^ 2 + 8 * (Fintype.card ι : ℝ) * Δ ^ 2 ∧
      ‖nodeMean xNext - xStar‖ ^ 2 <
        repairedTheta (globalConvexConst μ) (globalSmoothConst L) α δ *
          ‖nodeMean x - xStar‖ ^ 2 +
          quantErrorBoundDim (Fintype.card ι) (Fintype.card V)
            (α / Fintype.card V) (globalSmoothConst L) δ Δ := by
  set μG := globalConvexConst μ
  set LG := globalSmoothConst L
  have hμpos : 0 < μG := globalConvexConst_pos hf
  have hLpos : 0 < LG := globalSmoothConst_pos hf
  have hv := hvalid
  rw [isRepairedValidStepSize_iff] at hv
  rcases hv with ⟨hα_low, hα_high, hδ_low, hδ_high⟩
  have hαpos : 0 < α := lt_trans (by positivity) hα_low
  have i₀ := Classical.arbitrary V
  have hft := isFtqacConsensusOutput_consensus_and_accuracy hG hΔ hftqac
  have hmean_next : nodeMean xNext = xNext i₀ := hft.2.1 i₀
  have hquant_lt :
      ‖xNext i₀ - nodeMean (gradHalfStep α g x)‖ < 2 * Real.sqrt (Fintype.card ι) * Δ :=
    hft.2.2.2 ‹Nonempty ι› i₀
  have hquant_sq_lt :
      ‖xNext i₀ - nodeMean (gradHalfStep α g x)‖ ^ 2 < 4 * (Fintype.card ι : ℝ) * Δ ^ 2 := by
    have hnonneg : 0 ≤ ‖xNext i₀ - nodeMean (gradHalfStep α g x)‖ := norm_nonneg _
    have hsq := sq_lt_sq' (by linarith [hnonneg, hquant_lt]) hquant_lt
    have hrhs : (2 * Real.sqrt (Fintype.card ι) * Δ) ^ 2 = 4 * (Fintype.card ι : ℝ) * Δ ^ 2 := by
      have hp0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
      calc (2 * Real.sqrt (Fintype.card ι) * Δ) ^ 2
          = 4 * (Real.sqrt (Fintype.card ι)) ^ 2 * Δ ^ 2 := by ring
        _ = 4 * (Fintype.card ι : ℝ) * Δ ^ 2 := by rw [Real.sq_sqrt hp0]
    exact hsq.trans_eq hrhs
  have hmean_half :
      nodeMean (gradHalfStep α g x) = nodeMean x - α • avgGrad g (nodeMean x) := by
    refine nodeMean_gradHalfStep_const α g fun i ↦ ?_
    have hfun : x = fun _ : V ↦ x i := funext fun j ↦ (hcons j i)
    conv_rhs => rw [nodeMean_def]
    have hconst : nodeMean (fun _ : V ↦ x i) = x i := nodeMean_const (x i)
    rw [← nodeMean_def, hfun, hconst]
  have hnest := norm_gradStep_avgCost_sub_sq_le hf hmin hαpos.le hα_high.le (nodeMean x)
  rw [← hmean_half] at hnest
  have htri :
      ‖nodeMean xNext - xStar‖ ^ 2 ≤
        2 * ‖xNext i₀ - nodeMean (gradHalfStep α g x)‖ ^ 2 +
          2 * ‖nodeMean (gradHalfStep α g x) - xStar‖ ^ 2 := by
    rw [hmean_next]
    have heq : xNext i₀ - xStar =
        (xNext i₀ - nodeMean (gradHalfStep α g x)) + (nodeMean (gradHalfStep α g x) - xStar) := by
      abel
    rw [heq]
    exact norm_add_sq_le_two _ _
  have hsub_pos :
      0 < 1 - 2 * α * μG * LG / (μG + LG) := by
    have hdub := deltaUpperBound_pos (n := 1) le_rfl hμpos hLpos
      (by simpa using hα_low) (by simpa using hα_high)
    have hnum_pos : 0 < (μG + LG) - 2 * α * μG * LG := by simpa using hdub.1
    have hr : 1 - 2 * α * μG * LG / (μG + LG) =
        ((μG + LG) - 2 * α * μG * LG) / (μG + LG) := by
      field_simp [(by positivity : μG + LG ≠ 0)]
    rw [hr]
    exact div_pos hnum_pos (by positivity)
  have htheta_ge :
      2 * (1 - 2 * α * μG * LG / (μG + LG)) ≤ repairedTheta μG LG α δ := by
    rw [repairedTheta_def]
    have hle1 : 1 ≤ 1 + α * δ := by linarith [mul_pos hαpos hδ_low]
    nlinarith [hsub_pos]
  have hstep1 :
      ‖nodeMean xNext - xStar‖ ^ 2 <
        repairedTheta μG LG α δ * ‖nodeMean x - xStar‖ ^ 2 +
          8 * (Fintype.card ι : ℝ) * Δ ^ 2 := by
    have h1 : 2 * ‖xNext i₀ - nodeMean (gradHalfStep α g x)‖ ^ 2 <
        8 * (Fintype.card ι : ℝ) * Δ ^ 2 := by linarith
    have h2 : 2 * ‖nodeMean (gradHalfStep α g x) - xStar‖ ^ 2 ≤
        repairedTheta μG LG α δ * ‖nodeMean x - xStar‖ ^ 2 := by
      calc 2 * ‖nodeMean (gradHalfStep α g x) - xStar‖ ^ 2
          ≤ 2 * ((1 - 2 * α * μG * LG / (μG + LG)) * ‖nodeMean x - xStar‖ ^ 2) := by
            linarith [hnest]
        _ = (2 * (1 - 2 * α * μG * LG / (μG + LG))) * ‖nodeMean x - xStar‖ ^ 2 := by ring
        _ ≤ repairedTheta μG LG α δ * ‖nodeMean x - xStar‖ ^ 2 :=
            mul_le_mul_of_nonneg_right htheta_ge (sq_nonneg _)
    linarith
  refine ⟨hstep1, ?_⟩
  have hextra : 0 ≤ (32 * (Fintype.card V : ℝ) ^ 2 * (α / Fintype.card V) ^ 2 * LG ^ 2 +
      32 * (Fintype.card V : ℝ) ^ 2 * (α / Fintype.card V) * LG ^ 2 / δ) * Δ ^ 2 := by
    positivity
  rw [quantErrorBoundDim_def]
  linarith

/-- Repaired single-step contraction along any active GraDeZoQuC trajectory `tr` at any step
`k ≥ 1` (or at `k = 0` when all nodes start in consensus `∀ i j, x₀ i = x₀ j`). -/
theorem theorem1_repaired_run
    {V ι : Type*} [Fintype V] [Nonempty V] [Fintype ι] [Nonempty ι] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] {D : ℕ} (hG : G.IsStronglyConnectedWithin D)
    {f : V → EuclideanSpace ℝ ι → ℝ} {g : V → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {μ L : V → ℝ} (hf : HasSmoothStronglyConvexCosts f g μ L)
    {xStar : EuclideanSpace ℝ ι} (hmin : IsMinOn (globalCost f) Set.univ xStar)
    {α εs δ Δ₀ : ℝ} {cr : ℕ} (hcr : 0 < cr) (hΔ₀ : 0 < Δ₀)
    (hvalid : IsRepairedValidStepSize (globalConvexConst μ) (globalSmoothConst L) α δ)
    {x₀ : V → EuclideanSpace ℝ ι} {tr : ℕ → GraDeZoQuCState V ι}
    (htr : IsGraDeZoQuCRun G D α εs cr f g x₀ Δ₀ tr)
    (k : ℕ) (hk : 1 ≤ k ∨ ∀ i j : V, x₀ i = x₀ j)
    (hact : ∀ i : V, (tr k).terminated i = false) :
    let Δk := (tr k).delta (Classical.arbitrary V)
    0 < Δk ∧
      ‖nodeMean (tr (k + 1)).x - xStar‖ ^ 2 <
        repairedTheta (globalConvexConst μ) (globalSmoothConst L) α δ *
          ‖nodeMean (tr k).x - xStar‖ ^ 2 + 8 * (Fintype.card ι : ℝ) * Δk ^ 2 ∧
      ‖nodeMean (tr (k + 1)).x - xStar‖ ^ 2 <
        repairedTheta (globalConvexConst μ) (globalSmoothConst L) α δ *
          ‖nodeMean (tr k).x - xStar‖ ^ 2 +
          quantErrorBoundDim (Fintype.card ι) (Fintype.card V)
            (α / Fintype.card V) (globalSmoothConst L) δ Δk := by
  have hinv := graDeZoQuCRun_invariant hG hcr hΔ₀ htr k
  have hcons : ∀ i j : V, (tr k).x i = (tr k).x j := by
    rcases hk with hk1 | hx0
    · exact hinv.2.1 hk1
    · exact (hinv.2.2.2 hx0).1
  have htr' := htr
  rw [isGraDeZoQuCRun_def] at htr'
  have hkstep := htr'.2 k
  rw [isGraDeZoQuCStep_def] at hkstep
  rcases hkstep with ⟨hterm, _⟩ | ⟨_, Δ, hdelta, hΔpos, xNext, hout, hxNext, _⟩
  · have h1 := hterm (Classical.arbitrary V)
    have h2 := hact (Classical.arbitrary V)
    simp_all
  · have hΔeq : (tr k).delta (Classical.arbitrary V) = Δ := hdelta (Classical.arbitrary V)
    have hx_eq : (tr (k + 1)).x = xNext := funext hxNext
    have hstep := theorem1_repaired_consensus_step hG hf hmin hΔpos hvalid hcons hout
    rw [hΔeq, hx_eq]
    exact ⟨hΔpos, hstep.1, hstep.2⟩

/-- Scalar specialization (`p = Fintype.card ι = 1`) of `theorem1_repaired_run`, matching the
dimension-independent `8 * Δ²` and `quantErrorBound` error floors. -/
theorem theorem1_repaired_scalar
    {V ι : Type*} [Fintype V] [Nonempty V] [Fintype ι] [Nonempty ι] [DecidableEq V]
    (hdim : Fintype.card ι = 1)
    {G : Digraph V} [DecidableRel G.Adj] {D : ℕ} (hG : G.IsStronglyConnectedWithin D)
    {f : V → EuclideanSpace ℝ ι → ℝ} {g : V → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {μ L : V → ℝ} (hf : HasSmoothStronglyConvexCosts f g μ L)
    {xStar : EuclideanSpace ℝ ι} (hmin : IsMinOn (globalCost f) Set.univ xStar)
    {α εs δ Δ₀ : ℝ} {cr : ℕ} (hcr : 0 < cr) (hΔ₀ : 0 < Δ₀)
    (hvalid : IsRepairedValidStepSize (globalConvexConst μ) (globalSmoothConst L) α δ)
    {x₀ : V → EuclideanSpace ℝ ι} {tr : ℕ → GraDeZoQuCState V ι}
    (htr : IsGraDeZoQuCRun G D α εs cr f g x₀ Δ₀ tr)
    (k : ℕ) (hk : 1 ≤ k ∨ ∀ i j : V, x₀ i = x₀ j)
    (hact : ∀ i : V, (tr k).terminated i = false) :
    let Δk := (tr k).delta (Classical.arbitrary V)
    ‖nodeMean (tr (k + 1)).x - xStar‖ ^ 2 <
        repairedTheta (globalConvexConst μ) (globalSmoothConst L) α δ *
          ‖nodeMean (tr k).x - xStar‖ ^ 2 + 8 * Δk ^ 2 ∧
      ‖nodeMean (tr (k + 1)).x - xStar‖ ^ 2 <
        repairedTheta (globalConvexConst μ) (globalSmoothConst L) α δ *
          ‖nodeMean (tr k).x - xStar‖ ^ 2 +
          quantErrorBound (Fintype.card V) (α / Fintype.card V) (globalSmoothConst L) δ Δk := by
  have hrun := theorem1_repaired_run hG hf hmin hcr hΔ₀ hvalid htr k hk hact
  simpa [hdim, quantErrorBoundDim_one] using hrun.2

/-- Normalized step-size variant (`α̂ = α / n` in the gradient half-step): when each node uses
step size `α / Fintype.card V`, `IsValidStepSize` (`α ∈ (n(μ+L)/(4μL), 2n/(μ+L))`) and
contraction factor `theta n μ L α δ` hold with error floor `8 * p * Δ²` (and
`quantErrorBoundDim`). -/
theorem theorem1_normalized_step_exact_theta
    {V ι : Type*} [Fintype V] [Nonempty V] [Fintype ι] [Nonempty ι] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] {D : ℕ} (hG : G.IsStronglyConnectedWithin D)
    {f : V → EuclideanSpace ℝ ι → ℝ} {g : V → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {μ L : V → ℝ} (hf : HasSmoothStronglyConvexCosts f g μ L)
    {xStar : EuclideanSpace ℝ ι} (hmin : IsMinOn (globalCost f) Set.univ xStar)
    {α δ Δ : ℝ} (hΔ : 0 < Δ)
    (hvalid : IsValidStepSize (Fintype.card V) (globalConvexConst μ) (globalSmoothConst L) α δ)
    {x xNext : V → EuclideanSpace ℝ ι} (hcons : ∀ i j : V, x i = x j)
    (hftqac : IsFtqacConsensusOutput G D Δ (gradHalfStep (α / Fintype.card V) g x) xNext) :
    ‖nodeMean xNext - xStar‖ ^ 2 <
        theta (Fintype.card V) (globalConvexConst μ) (globalSmoothConst L) α δ *
          ‖nodeMean x - xStar‖ ^ 2 + 8 * (Fintype.card ι : ℝ) * Δ ^ 2 ∧
      ‖nodeMean xNext - xStar‖ ^ 2 <
        theta (Fintype.card V) (globalConvexConst μ) (globalSmoothConst L) α δ *
          ‖nodeMean x - xStar‖ ^ 2 +
          quantErrorBoundDim (Fintype.card ι) (Fintype.card V)
            (α / Fintype.card V) (globalSmoothConst L) δ Δ := by
  set n := Fintype.card V
  set μG := globalConvexConst μ
  set LG := globalSmoothConst L
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 Fintype.card_pos
  have hμpos : 0 < μG := globalConvexConst_pos hf
  have hLpos : 0 < LG := globalSmoothConst_pos hf
  have hv := hvalid
  rw [isValidStepSize_iff] at hv
  rcases hv with ⟨hα_low, hα_high, hδ_low, hδ_high⟩
  have hvalid_rep : IsRepairedValidStepSize μG LG (α / n) δ := by
    rw [isRepairedValidStepSize_iff]
    have hlow' : (μG + LG) / (4 * μG * LG) < α / n := by
      have hmul : (n : ℝ) * (μG + LG) < α * (4 * μG * LG) :=
        (div_lt_iff₀ (by positivity : 0 < 4 * μG * LG)).1 hα_low
      rw [div_lt_div_iff₀ (by positivity : 0 < 4 * μG * LG) hn]
      linarith
    have hhigh' : α / n < 2 / (μG + LG) := by
      have hmul : α * (μG + LG) < 2 * n := (lt_div_iff₀ (by positivity : 0 < μG + LG)).1 hα_high
      rw [div_lt_div_iff₀ hn (by positivity : 0 < μG + LG)]
      linarith
    have hdub_eq : repairedDeltaUpperBound μG LG (α / n) = deltaUpperBound n μG LG α := by
      rw [repairedDeltaUpperBound_def, deltaUpperBound_def]
      field_simp [hn.ne']
    exact ⟨hlow', hhigh', hδ_low, hdub_eq.symm ▸ hδ_high⟩
  have hrep := theorem1_repaired_consensus_step hG hf hmin hΔ hvalid_rep hcons hftqac
  have htheta_eq : repairedTheta μG LG (α / n) δ = theta n μG LG α δ := by
    rw [repairedTheta_def, theta_def]
    field_simp [hn.ne']
  rw [htheta_eq] at hrep
  refine ⟨hrep.1, ?_⟩
  have hge : 8 * (Fintype.card ι : ℝ) * Δ ^ 2 ≤
      quantErrorBoundDim (Fintype.card ι) n (α / n) LG δ Δ := by
    rw [quantErrorBoundDim_def]
    have hαpos : 0 < α := lt_trans (by positivity) hα_low
    have hextra : 0 ≤ (32 * (n : ℝ) ^ 2 * (α / n) ^ 2 * LG ^ 2 +
        32 * (n : ℝ) ^ 2 * (α / n) * LG ^ 2 / δ) * Δ ^ 2 := by positivity
    linarith
  linarith [hrep.1]

end RepairedTheorem1

/-! ### Full-Range Convergence `α ∈ (0, 2 / (μ + L))` and Initial Non-Consensus -/

section FullRangeAndNonConsensus

/-- Optimal-Young contraction rate `1 - α * μ * L / (μ + L)` on the full Nesterov interval
`α ∈ (0, 2 / (μ + L))`. -/
noncomputable def fullRangeRate (μ L α : ℝ) : ℝ :=
  1 - α * μ * L / (μ + L)

/-- Definitional unfolding of `fullRangeRate`. -/
theorem fullRangeRate_def (μ L α : ℝ) :
    fullRangeRate μ L α = 1 - α * μ * L / (μ + L) := by
  rfl

/-- Associated full-range quantization error floor `((μ + L) / (α * μ * L) - 1) * (4 * p * Δ²)`. -/
noncomputable def fullRangeFloor (p : ℕ) (μ L α Δ : ℝ) : ℝ :=
  ((μ + L) / (α * μ * L) - 1) * (4 * (p : ℝ) * Δ ^ 2)

/-- Definitional unfolding of `fullRangeFloor`. -/
theorem fullRangeFloor_def (p : ℕ) (μ L α Δ : ℝ) :
    fullRangeFloor p μ L α Δ = ((μ + L) / (α * μ * L) - 1) * (4 * (p : ℝ) * Δ ^ 2) := by
  rfl

/-- For every `0 < μ`, `0 < L`, and `0 < α < 2 / (μ + L)`, the full-range rate satisfies
`0 < fullRangeRate μ L α < 1` and `0 ≤ fullRangeFloor p μ L α Δ` (no `L / μ < 3 + 2√2` bound). -/
theorem fullRangeRate_pos_and_lt_one {μ L α : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hα0 : 0 < α) (hα1 : α < 2 / (μ + L)) :
    0 < fullRangeRate μ L α ∧
      fullRangeRate μ L α < 1 ∧
      0 < 1 - 2 * α * μ * L / (μ + L) ∧
      ∀ p : ℕ, ∀ Δ : ℝ, 0 ≤ fullRangeFloor p μ L α Δ := by
  have hmul : α * (μ + L) < 2 := (lt_div_iff₀ (by positivity : 0 < μ + L)).1 hα1
  have hquad : 4 * μ * L ≤ (μ + L) ^ 2 := by
    have hsq : 0 ≤ (μ - L) ^ 2 := sq_nonneg (μ - L)
    linarith
  have h2α : 2 * α * μ * L < μ + L := by
    have h1 : (2 * α * μ * L) * (μ + L) < 4 * μ * L := by
      have := mul_lt_mul_of_pos_right hmul (by positivity : 0 < 2 * μ * L)
      linarith
    have h2 : (2 * α * μ * L) * (μ + L) < (μ + L) * (μ + L) := by linarith
    exact lt_of_mul_lt_mul_right h2 (by positivity : 0 ≤ μ + L)
  have hc_pos : 0 < 1 - 2 * α * μ * L / (μ + L) := by
    rw [sub_pos, div_lt_one (by positivity : 0 < μ + L)]
    exact h2α
  have hrate_pos : 0 < fullRangeRate μ L α := by
    rw [fullRangeRate_def, sub_pos, div_lt_one (by positivity : 0 < μ + L)]
    linarith [mul_pos hα0 (mul_pos hμ hL)]
  have hrate_lt : fullRangeRate μ L α < 1 := by
    rw [fullRangeRate_def]
    linarith [div_pos (mul_pos (mul_pos hα0 hμ) hL) (by positivity : 0 < μ + L)]
  refine ⟨hrate_pos, hrate_lt, hc_pos, fun p Δ ↦ ?_⟩
  rw [fullRangeFloor_def]
  have hge1 : 1 ≤ (μ + L) / (α * μ * L) := by
    rw [one_le_div (by positivity : 0 < α * μ * L)]
    linarith
  exact mul_nonneg (sub_nonneg.2 hge1) (by positivity)

/-- General step inequality (including `k = 0` without initial consensus) for all
`α ∈ (0, 2 / (μ + L))`, explicitly exhibiting the heterogeneous-profile term `nodeMeanDev x`. -/
theorem theorem1_step_zero_nonconsensus
    {V ι : Type*} [Fintype V] [Nonempty V] [Fintype ι] [Nonempty ι] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] {D : ℕ} (hG : G.IsStronglyConnectedWithin D)
    {f : V → EuclideanSpace ℝ ι → ℝ} {g : V → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {μ L : V → ℝ} (hf : HasSmoothStronglyConvexCosts f g μ L)
    {xStar : EuclideanSpace ℝ ι} (hmin : IsMinOn (globalCost f) Set.univ xStar)
    {α Δ : ℝ} (hΔ : 0 < Δ)
    (hα0 : 0 < α) (hα1 : α < 2 / (globalConvexConst μ + globalSmoothConst L))
    (x : V → EuclideanSpace ℝ ι) {xNext : V → EuclideanSpace ℝ ι}
    (hftqac : IsFtqacConsensusOutput G D Δ (gradHalfStep α g x) xNext) :
    let μG := globalConvexConst μ
    let LG := globalSmoothConst L
    ‖nodeMean xNext - xStar‖ ^ 2 <
      fullRangeRate μG LG α * ‖nodeMean x - xStar‖ ^ 2 +
        ((μG + LG) / (α * μG * LG) - 1) *
          (2 * Real.sqrt (Fintype.card ι) * Δ + α * LG * nodeMeanDev x) ^ 2 := by
  intro μG LG
  have hμpos : 0 < μG := globalConvexConst_pos hf
  have hLpos : 0 < LG := globalSmoothConst_pos hf
  obtain ⟨hrate_pos, hrate_lt, hc_pos, _⟩ := fullRangeRate_pos_and_lt_one hμpos hLpos hα0 hα1
  set c := 1 - 2 * α * μG * LG / (μG + LG)
  have hc_lt : c < 1 := by
    have hsub_pos : 0 < 2 * α * μG * LG / (μG + LG) := by positivity
    dsimp only [c]
    linarith
  set η := (1 - c) / (2 * c)
  have hηpos : 0 < η := div_pos (sub_pos.2 hc_lt) (mul_pos (by norm_num) hc_pos)
  have h1ηc : (1 + η) * c = fullRangeRate μG LG α := by
    dsimp only [η]
    rw [fullRangeRate_def]
    field_simp [hc_pos.ne', (by positivity : μG + LG ≠ 0)]
    dsimp only [c]
    field_simp [(by positivity : μG + LG ≠ 0)]
    ring
  have h1η_inv : 1 + 1 / η = (μG + LG) / (α * μG * LG) - 1 := by
    dsimp only [η]
    field_simp [hc_pos.ne', sub_ne_zero.2 hc_lt.ne', hα0.ne', hμpos.ne', hLpos.ne']
    dsimp only [c]
    field_simp [(by positivity : μG + LG ≠ 0)]
    ring
  have h1η_inv_pos : 0 < 1 + 1 / η := by positivity
  have i₀ := Classical.arbitrary V
  have hft := isFtqacConsensusOutput_consensus_and_accuracy hG hΔ hftqac
  have hmean_next : nodeMean xNext = xNext i₀ := hft.2.1 i₀
  have hquant_lt :
      ‖xNext i₀ - nodeMean (gradHalfStep α g x)‖ < 2 * Real.sqrt (Fintype.card ι) * Δ :=
    hft.2.2.2 ‹Nonempty ι› i₀
  have hdecomp := nodeMean_gradHalfStep_eq_sub_avgGrad_add α g x
  set gradErr : EuclideanSpace ℝ ι :=
    ((1 : ℝ) / Fintype.card V) • ∑ i : V, α • (g i (nodeMean x) - g i (x i))
  have hgradErr_norm : ‖gradErr‖ ≤ α * LG * nodeMeanDev x := by
    have h1 : ‖gradErr‖ = ((1 : ℝ) / Fintype.card V) *
        ‖∑ i : V, α • (g i (nodeMean x) - g i (x i))‖ := by
      dsimp only [gradErr]
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h2 : ‖∑ i : V, α • (g i (nodeMean x) - g i (x i))‖ ≤
        ∑ i : V, α * LG * ‖x i - nodeMean x‖ := by
      calc ‖∑ i : V, α • (g i (nodeMean x) - g i (x i))‖
          ≤ ∑ i : V, ‖α • (g i (nodeMean x) - g i (x i))‖ := norm_sum_le _ _
        _ = ∑ i : V, α * ‖g i (nodeMean x) - g i (x i)‖ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg hα0.le]
        _ ≤ ∑ i : V, α * (L i * ‖nodeMean x - x i‖) := by
            have hf' := hf
            rw [hasSmoothStronglyConvexCosts_iff] at hf'
            exact Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left ((hf'.1 i).2.lipschitz (nodeMean x) (x i)) hα0.le
        _ ≤ ∑ i : V, α * LG * ‖x i - nodeMean x‖ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [norm_sub_rev (nodeMean x) (x i), ← mul_assoc]
            have hLi : L i ≤ LG := by
              dsimp only [LG]
              rw [globalSmoothConst_def]
              exact Finset.le_sup' L (Finset.mem_univ i)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hLi hα0.le) (norm_nonneg _)
    calc ‖gradErr‖
        ≤ ((1 : ℝ) / Fintype.card V) * ∑ i : V, α * LG * ‖x i - nodeMean x‖ := by
          rw [h1]
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = α * LG * nodeMeanDev x := by
          rw [← Finset.mul_sum, nodeMeanDev_def]
          ring
  set u : EuclideanSpace ℝ ι := (xNext i₀ - nodeMean (gradHalfStep α g x)) + gradErr
  set v : EuclideanSpace ℝ ι := (nodeMean x - α • avgGrad g (nodeMean x)) - xStar
  have huv_eq : nodeMean xNext - xStar = u + v := by
    rw [hmean_next]
    change xNext i₀ - xStar =
      (xNext i₀ - nodeMean (gradHalfStep α g x)) + gradErr +
        ((nodeMean x - α • avgGrad g (nodeMean x)) - xStar)
    rw [hdecomp]
    abel
  have hu_lt : ‖u‖ < 2 * Real.sqrt (Fintype.card ι) * Δ + α * LG * nodeMeanDev x := by
    calc ‖u‖
        ≤ ‖xNext i₀ - nodeMean (gradHalfStep α g x)‖ + ‖gradErr‖ := norm_add_le _ _
      _ < 2 * Real.sqrt (Fintype.card ι) * Δ + α * LG * nodeMeanDev x :=
          add_lt_add_of_lt_of_le hquant_lt hgradErr_norm
  have hu_sq_lt :
      ‖u‖ ^ 2 < (2 * Real.sqrt (Fintype.card ι) * Δ + α * LG * nodeMeanDev x) ^ 2 := by
    have hp : 0 ≤ 2 * Real.sqrt (Fintype.card ι) * Δ + α * LG * nodeMeanDev x := by
      have hdev : 0 ≤ nodeMeanDev x := by
        rw [nodeMeanDev_def]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      positivity
    exact sq_lt_sq' (by linarith [norm_nonneg u, hp]) hu_lt
  have hv_sq : ‖v‖ ^ 2 ≤ c * ‖nodeMean x - xStar‖ ^ 2 :=
    norm_gradStep_avgCost_sub_sq_le hf hmin hα0.le hα1.le (nodeMean x)
  have hy := norm_add_sq_le_young u v hηpos
  rw [← huv_eq] at hy
  calc ‖nodeMean xNext - xStar‖ ^ 2
      ≤ (1 + 1 / η) * ‖u‖ ^ 2 + (1 + η) * ‖v‖ ^ 2 := hy
    _ < (1 + 1 / η) * (2 * Real.sqrt (Fintype.card ι) * Δ + α * LG * nodeMeanDev x) ^ 2 +
          (1 + η) * (c * ‖nodeMean x - xStar‖ ^ 2) := by
        have h1 : (1 + 1 / η) * ‖u‖ ^ 2 <
            (1 + 1 / η) * (2 * Real.sqrt (Fintype.card ι) * Δ + α * LG * nodeMeanDev x) ^ 2 :=
          mul_lt_mul_of_pos_left hu_sq_lt h1η_inv_pos
        have h2 : (1 + η) * ‖v‖ ^ 2 ≤ (1 + η) * (c * ‖nodeMean x - xStar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hv_sq (by positivity)
        linarith
    _ = fullRangeRate μG LG α * ‖nodeMean x - xStar‖ ^ 2 +
          ((μG + LG) / (α * μG * LG) - 1) *
            (2 * Real.sqrt (Fintype.card ι) * Δ + α * LG * nodeMeanDev x) ^ 2 := by
        rw [h1η_inv, ← mul_assoc, h1ηc, add_comm]

/-- Full-range consensus step contraction for every `α ∈ (0, 2 / (μ + L))`, independent of
condition-number ratios `L / μ`. -/
theorem theorem1_full_range_step
    {V ι : Type*} [Fintype V] [Nonempty V] [Fintype ι] [Nonempty ι] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] {D : ℕ} (hG : G.IsStronglyConnectedWithin D)
    {f : V → EuclideanSpace ℝ ι → ℝ} {g : V → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {μ L : V → ℝ} (hf : HasSmoothStronglyConvexCosts f g μ L)
    {xStar : EuclideanSpace ℝ ι} (hmin : IsMinOn (globalCost f) Set.univ xStar)
    {α Δ : ℝ} (hΔ : 0 < Δ)
    (hα0 : 0 < α) (hα1 : α < 2 / (globalConvexConst μ + globalSmoothConst L))
    {x xNext : V → EuclideanSpace ℝ ι} (hcons : ∀ i j : V, x i = x j)
    (hftqac : IsFtqacConsensusOutput G D Δ (gradHalfStep α g x) xNext) :
    ‖nodeMean xNext - xStar‖ ^ 2 <
      fullRangeRate (globalConvexConst μ) (globalSmoothConst L) α * ‖nodeMean x - xStar‖ ^ 2 +
        fullRangeFloor (Fintype.card ι) (globalConvexConst μ) (globalSmoothConst L) α Δ := by
  have hgen := theorem1_step_zero_nonconsensus hG hf hmin hΔ hα0 hα1 x hftqac
  have hdev0 : nodeMeanDev x = 0 := by
    have i₀ := Classical.arbitrary V
    have hfun : x = fun _ : V ↦ x i₀ := funext fun j ↦ hcons j i₀
    rw [hfun, nodeMeanDev_const]
  dsimp only at hgen
  rw [hdev0, mul_zero, add_zero] at hgen
  have hsq : (2 * Real.sqrt (Fintype.card ι) * Δ) ^ 2 = 4 * (Fintype.card ι : ℝ) * Δ ^ 2 := by
    have hp0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    calc (2 * Real.sqrt (Fintype.card ι) * Δ) ^ 2
        = 4 * (Real.sqrt (Fintype.card ι)) ^ 2 * Δ ^ 2 := by ring
      _ = 4 * (Fintype.card ι : ℝ) * Δ ^ 2 := by rw [Real.sq_sqrt hp0]
  rw [hsq, ← fullRangeFloor_def] at hgen
  exact hgen

/-- Full-range trajectory step contraction along any active GraDeZoQuC step `k ≥ 1` (or `k = 0`
with initial consensus) for all `α ∈ (0, 2 / (μ + L))`. -/
theorem theorem1_full_range_run
    {V ι : Type*} [Fintype V] [Nonempty V] [Fintype ι] [Nonempty ι] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] {D : ℕ} (hG : G.IsStronglyConnectedWithin D)
    {f : V → EuclideanSpace ℝ ι → ℝ} {g : V → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {μ L : V → ℝ} (hf : HasSmoothStronglyConvexCosts f g μ L)
    {xStar : EuclideanSpace ℝ ι} (hmin : IsMinOn (globalCost f) Set.univ xStar)
    {α εs Δ₀ : ℝ} {cr : ℕ} (hcr : 0 < cr) (hΔ₀ : 0 < Δ₀)
    (hα0 : 0 < α) (hα1 : α < 2 / (globalConvexConst μ + globalSmoothConst L))
    {x₀ : V → EuclideanSpace ℝ ι} {tr : ℕ → GraDeZoQuCState V ι}
    (htr : IsGraDeZoQuCRun G D α εs cr f g x₀ Δ₀ tr)
    (k : ℕ) (hk : 1 ≤ k ∨ ∀ i j : V, x₀ i = x₀ j)
    (hact : ∀ i : V, (tr k).terminated i = false) :
    let Δk := (tr k).delta (Classical.arbitrary V)
    0 < Δk ∧
      ‖nodeMean (tr (k + 1)).x - xStar‖ ^ 2 <
        fullRangeRate (globalConvexConst μ) (globalSmoothConst L) α *
            ‖nodeMean (tr k).x - xStar‖ ^ 2 +
          fullRangeFloor (Fintype.card ι) (globalConvexConst μ) (globalSmoothConst L) α Δk := by
  have hinv := graDeZoQuCRun_invariant hG hcr hΔ₀ htr k
  have hcons : ∀ i j : V, (tr k).x i = (tr k).x j := by
    rcases hk with hk1 | hx0
    · exact hinv.2.1 hk1
    · exact (hinv.2.2.2 hx0).1
  have htr' := htr
  rw [isGraDeZoQuCRun_def] at htr'
  have hkstep := htr'.2 k
  rw [isGraDeZoQuCStep_def] at hkstep
  rcases hkstep with ⟨hterm, _⟩ | ⟨_, Δ, hdelta, hΔpos, xNext, hout, hxNext, _⟩
  · have h1 := hterm (Classical.arbitrary V)
    have h2 := hact (Classical.arbitrary V)
    simp_all
  · have hΔeq : (tr k).delta (Classical.arbitrary V) = Δ := hdelta (Classical.arbitrary V)
    have hx_eq : (tr (k + 1)).x = xNext := funext hxNext
    have hstep := theorem1_full_range_step hG hf hmin hΔpos hα0 hα1 hcons hout
    rw [hΔeq, hx_eq]
    exact ⟨hΔpos, hstep⟩

private lemma phase_unroll_bound {u : ℕ → ℝ} {ρ ε : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hε : 0 ≤ ε)
    (hu0 : ∀ j, 0 ≤ u j) (m : ℕ) (hstep : ∀ j < m, u (j + 1) ≤ ρ * u j + ε) :
    u m ≤ ρ ^ m * u 0 + ε / (1 - ρ) := by
  let w : ℕ → ℝ := fun j ↦ if j ≤ m then u j else 0
  have hw : ∀ j : ℕ, w (j + 1) ≤ ρ * w j + ε := by
    intro j
    dsimp only [w]
    split_ifs with h1 h2 h2
    · exact hstep j (by omega)
    · omega
    · have hj_nonneg : 0 ≤ ρ * u j := mul_nonneg hρ0 (hu0 j)
      linarith
    · linarith [hε]
  have hrec := Optimization.geom_inhomog_recurrence_le hρ0 hρ1 hε hw m
  simpa [w] using hrec

/-- Unrolled geometric phase convergence under `fullRangeRate` across any `m`-step active phase
starting at `k₀ ≥ 1` (or `k₀ = 0` under initial consensus) where `delta` stays bounded by `Δ`. -/
theorem theorem1_full_range_phase_unroll
    {V ι : Type*} [Fintype V] [Nonempty V] [Fintype ι] [Nonempty ι] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] {D : ℕ} (hG : G.IsStronglyConnectedWithin D)
    {f : V → EuclideanSpace ℝ ι → ℝ} {g : V → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {μ L : V → ℝ} (hf : HasSmoothStronglyConvexCosts f g μ L)
    {xStar : EuclideanSpace ℝ ι} (hmin : IsMinOn (globalCost f) Set.univ xStar)
    {α εs Δ₀ Δ : ℝ} {cr : ℕ} (hcr : 0 < cr) (hΔ₀ : 0 < Δ₀) (hΔ : 0 < Δ)
    (hα0 : 0 < α) (hα1 : α < 2 / (globalConvexConst μ + globalSmoothConst L))
    {x₀ : V → EuclideanSpace ℝ ι} {tr : ℕ → GraDeZoQuCState V ι}
    (htr : IsGraDeZoQuCRun G D α εs cr f g x₀ Δ₀ tr)
    (k₀ m : ℕ) (hk₀ : 1 ≤ k₀ ∨ ∀ i j : V, x₀ i = x₀ j)
    (hact : ∀ j < m, ∀ i : V, (tr (k₀ + j)).terminated i = false)
    (hδle : ∀ j < m, (tr (k₀ + j)).delta (Classical.arbitrary V) ≤ Δ) :
    let ρ := fullRangeRate (globalConvexConst μ) (globalSmoothConst L) α
    let E := fullRangeFloor (Fintype.card ι) (globalConvexConst μ) (globalSmoothConst L) α Δ
    ‖nodeMean (tr (k₀ + m)).x - xStar‖ ^ 2 ≤
      ρ ^ m * ‖nodeMean (tr k₀).x - xStar‖ ^ 2 + E / (1 - ρ) := by
  intro ρ E
  have hμpos : 0 < globalConvexConst μ := globalConvexConst_pos hf
  have hLpos : 0 < globalSmoothConst L := globalSmoothConst_pos hf
  obtain ⟨hrate_pos, hrate_lt, _, hfloor_nn⟩ := fullRangeRate_pos_and_lt_one hμpos hLpos hα0 hα1
  have hE0 : 0 ≤ E := hfloor_nn (Fintype.card ι) Δ
  have hstep : ∀ j < m,
      ‖nodeMean (tr (k₀ + (j + 1))).x - xStar‖ ^ 2 ≤
        ρ * ‖nodeMean (tr (k₀ + j)).x - xStar‖ ^ 2 + E := by
    intro j hj
    have hk_j : 1 ≤ k₀ + j ∨ ∀ i j' : V, x₀ i = x₀ j' :=
      hk₀.imp (fun h ↦ Nat.le_trans h (Nat.le_add_right k₀ j)) id
    obtain ⟨hΔj_pos, hlt⟩ :=
      theorem1_full_range_run hG hf hmin hcr hΔ₀ hα0 hα1 htr (k₀ + j) hk_j (hact j hj)
    have hΔj_le : (tr (k₀ + j)).delta (Classical.arbitrary V) ≤ Δ := hδle j hj
    have hfloor_le :
        fullRangeFloor (Fintype.card ι) (globalConvexConst μ) (globalSmoothConst L) α
          ((tr (k₀ + j)).delta (Classical.arbitrary V)) ≤ E := by
      dsimp only [E]
      rw [fullRangeFloor_def, fullRangeFloor_def]
      have hcoef : 0 ≤ (globalConvexConst μ + globalSmoothConst L) /
          (α * globalConvexConst μ * globalSmoothConst L) - 1 := by
        have hmul : α * (globalConvexConst μ + globalSmoothConst L) < 2 :=
          (lt_div_iff₀ (by positivity : 0 < globalConvexConst μ + globalSmoothConst L)).1 hα1
        have hquad : 4 * globalConvexConst μ * globalSmoothConst L ≤
            (globalConvexConst μ + globalSmoothConst L) ^ 2 := by
          have hsq : 0 ≤ (globalConvexConst μ - globalSmoothConst L) ^ 2 := sq_nonneg _
          linarith
        have hle1 : α * globalConvexConst μ * globalSmoothConst L ≤
            globalConvexConst μ + globalSmoothConst L := by
          nlinarith
        have h1 : 1 ≤ (globalConvexConst μ + globalSmoothConst L) /
            (α * globalConvexConst μ * globalSmoothConst L) :=
          (one_le_div (by positivity : 0 < α * globalConvexConst μ * globalSmoothConst L)).2 hle1
        linarith
      have hsq_le : ((tr (k₀ + j)).delta (Classical.arbitrary V)) ^ 2 ≤ Δ ^ 2 :=
        sq_le_sq' (by linarith [hΔj_pos, hΔ]) hΔj_le
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsq_le (by positivity)) hcoef
    rw [show k₀ + (j + 1) = (k₀ + j) + 1 by ring]
    linarith [hlt, hfloor_le]
  exact phase_unroll_bound (u := fun j ↦ ‖nodeMean (tr (k₀ + j)).x - xStar‖ ^ 2)
    hrate_pos.le hrate_lt hE0 (fun _ ↦ sq_nonneg _) m hstep

/-- Unrolled geometric phase convergence under `repairedTheta` across any `m`-step active phase
starting at `k₀ ≥ 1` (or `k₀ = 0` under initial consensus) where `delta` stays bounded by `Δ`. -/
theorem theorem1_repaired_phase_unroll
    {V ι : Type*} [Fintype V] [Nonempty V] [Fintype ι] [Nonempty ι] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] {D : ℕ} (hG : G.IsStronglyConnectedWithin D)
    {f : V → EuclideanSpace ℝ ι → ℝ} {g : V → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {μ L : V → ℝ} (hf : HasSmoothStronglyConvexCosts f g μ L)
    {xStar : EuclideanSpace ℝ ι} (hmin : IsMinOn (globalCost f) Set.univ xStar)
    {α εs δ Δ₀ Δ : ℝ} {cr : ℕ} (hcr : 0 < cr) (hΔ₀ : 0 < Δ₀) (hΔ : 0 < Δ)
    (hvalid : IsRepairedValidStepSize (globalConvexConst μ) (globalSmoothConst L) α δ)
    {x₀ : V → EuclideanSpace ℝ ι} {tr : ℕ → GraDeZoQuCState V ι}
    (htr : IsGraDeZoQuCRun G D α εs cr f g x₀ Δ₀ tr)
    (k₀ m : ℕ) (hk₀ : 1 ≤ k₀ ∨ ∀ i j : V, x₀ i = x₀ j)
    (hact : ∀ j < m, ∀ i : V, (tr (k₀ + j)).terminated i = false)
    (hδle : ∀ j < m, (tr (k₀ + j)).delta (Classical.arbitrary V) ≤ Δ) :
    let ϑ := repairedTheta (globalConvexConst μ) (globalSmoothConst L) α δ
    let E := 8 * (Fintype.card ι : ℝ) * Δ ^ 2
    ‖nodeMean (tr (k₀ + m)).x - xStar‖ ^ 2 ≤
      ϑ ^ m * ‖nodeMean (tr k₀).x - xStar‖ ^ 2 + E / (1 - ϑ) := by
  intro ϑ E
  have hμpos : 0 < globalConvexConst μ := globalConvexConst_pos hf
  have hLpos : 0 < globalSmoothConst L := globalSmoothConst_pos hf
  obtain ⟨hϑ0, hϑ1⟩ := repairedTheta_pos_and_lt_one hμpos hLpos hvalid
  have hE0 : 0 ≤ E := by positivity
  have hstep : ∀ j < m,
      ‖nodeMean (tr (k₀ + (j + 1))).x - xStar‖ ^ 2 ≤
        ϑ * ‖nodeMean (tr (k₀ + j)).x - xStar‖ ^ 2 + E := by
    intro j hj
    have hk_j : 1 ≤ k₀ + j ∨ ∀ i j' : V, x₀ i = x₀ j' :=
      hk₀.imp (fun h ↦ Nat.le_trans h (Nat.le_add_right k₀ j)) id
    obtain ⟨hΔj_pos, hlt, _⟩ :=
      theorem1_repaired_run hG hf hmin hcr hΔ₀ hvalid htr (k₀ + j) hk_j (hact j hj)
    have hΔj_le : (tr (k₀ + j)).delta (Classical.arbitrary V) ≤ Δ := hδle j hj
    have hsq_le : ((tr (k₀ + j)).delta (Classical.arbitrary V)) ^ 2 ≤ Δ ^ 2 :=
      sq_le_sq' (by linarith [hΔj_pos, hΔ]) hΔj_le
    have hfloor_le :
        8 * (Fintype.card ι : ℝ) * ((tr (k₀ + j)).delta (Classical.arbitrary V)) ^ 2 ≤ E :=
      mul_le_mul_of_nonneg_left hsq_le (by positivity)
    rw [show k₀ + (j + 1) = (k₀ + j) + 1 by ring]
    linarith [hlt, hfloor_le]
  exact phase_unroll_bound (u := fun j ↦ ‖nodeMean (tr (k₀ + j)).x - xStar‖ ^ 2)
    hϑ0.le hϑ1 hE0 (fun _ ↦ sq_nonneg _) m hstep

end FullRangeAndNonConsensus

/-! ### Asymptotic Convergence Precision under Infinite Zooming -/

section Remark2Precision

/-- For `2 ≤ cr` and arbitrary `Δ₀ : ℝ`, the zoomed quantization level `Δ_β = Δ₀ / cr ^ β` tends
to `0` as `β → ∞`. -/
theorem zoomedQuantLevel_tendsto_zero {Δ₀ : ℝ} {cr : ℕ} (hcr : 2 ≤ cr) :
    Filter.Tendsto (fun β ↦ zoomedQuantLevel Δ₀ cr β) Filter.atTop (nhds 0) := by
  have hinv_nn : (0 : ℝ) ≤ (1 : ℝ) / cr := by positivity
  have hinv_lt : (1 : ℝ) / cr < 1 := by
    rw [div_lt_one (by positivity : (0 : ℝ) < cr)]
    exact_mod_cast (by omega : 1 < cr)
  have hpow : Filter.Tendsto (fun β : ℕ ↦ ((1 : ℝ) / cr) ^ β) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nn hinv_lt
  have hmul := hpow.const_mul Δ₀
  rw [mul_zero] at hmul
  refine hmul.congr fun β ↦ ?_
  rw [zoomedQuantLevel_def, div_pow, one_pow]
  ring

/-- Asymptotic precision under zooming refinement: for any desired tolerance `0 < ε` and initial
phase squared-distance bound `R₀`, once `β` refinements make `Δ_β = zoomedQuantLevel Δ₀ cr β`
sufficiently small and `m` active iterations keep `(tr (k₀ + j)).delta (·) ≤ Δ_β`, the mean
iterate achieves `‖nodeMean (tr (k₀ + m)).x - xStar‖ < ε`. -/
theorem remark2_exact_convergence_of_infinite_zooming
    {V ι : Type*} [Fintype V] [Nonempty V] [Fintype ι] [Nonempty ι] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] {D : ℕ} (hG : G.IsStronglyConnectedWithin D)
    {f : V → EuclideanSpace ℝ ι → ℝ} {g : V → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {μ L : V → ℝ} (hf : HasSmoothStronglyConvexCosts f g μ L)
    {xStar : EuclideanSpace ℝ ι} (hmin : IsMinOn (globalCost f) Set.univ xStar)
    {α εs Δ₀ ε R₀ : ℝ} {cr : ℕ} (hcr : 2 ≤ cr) (hΔ₀ : 0 < Δ₀) (hε : 0 < ε) (hR₀ : 0 ≤ R₀)
    (hα0 : 0 < α) (hα1 : α < 2 / (globalConvexConst μ + globalSmoothConst L)) :
    ∃ B M : ℕ, ∀ β ≥ B, ∀ m ≥ M, ∀ x₀ : V → EuclideanSpace ℝ ι,
      ∀ tr : ℕ → GraDeZoQuCState V ι,
      IsGraDeZoQuCRun G D α εs cr f g x₀ Δ₀ tr →
      ∀ k₀ : ℕ, (1 ≤ k₀ ∨ ∀ i j : V, x₀ i = x₀ j) →
      ‖nodeMean (tr k₀).x - xStar‖ ^ 2 ≤ R₀ →
      (∀ j < m, ∀ i : V, (tr (k₀ + j)).terminated i = false) →
      (∀ j < m, (tr (k₀ + j)).delta (Classical.arbitrary V) ≤ zoomedQuantLevel Δ₀ cr β) →
      ‖nodeMean (tr (k₀ + m)).x - xStar‖ < ε := by
  set μG := globalConvexConst μ
  set LG := globalSmoothConst L
  set ρ := fullRangeRate μG LG α
  have hμpos : 0 < μG := globalConvexConst_pos hf
  have hLpos : 0 < LG := globalSmoothConst_pos hf
  obtain ⟨hρpos, hρlt, _, _⟩ := fullRangeRate_pos_and_lt_one hμpos hLpos hα0 hα1
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hρlt
  set C : ℝ := ((μG + LG) / (α * μG * LG) - 1) * (4 * (Fintype.card ι : ℝ)) / (1 - ρ)
  have hC : 0 ≤ C := by
    have hmul : α * (μG + LG) < 2 := (lt_div_iff₀ (by positivity : 0 < μG + LG)).1 hα1
    have hquad : 4 * μG * LG ≤ (μG + LG) ^ 2 := by
      have hsq : 0 ≤ (μG - LG) ^ 2 := sq_nonneg (μG - LG)
      linarith
    have hle1 : α * μG * LG ≤ μG + LG := by nlinarith
    have hge1 : 1 ≤ (μG + LG) / (α * μG * LG) :=
      (one_le_div (by positivity : 0 < α * μG * LG)).2 hle1
    dsimp only [C]
    exact div_nonneg (mul_nonneg (sub_nonneg.2 hge1) (by positivity)) h1ρ.le
  have hfloor_tend :
      Filter.Tendsto (fun β : ℕ ↦ C * (zoomedQuantLevel Δ₀ cr β) ^ 2) Filter.atTop (nhds 0) := by
    have ht := zoomedQuantLevel_tendsto_zero (Δ₀ := Δ₀) hcr
    simpa using (ht.pow 2).const_mul C
  have hpow_tend : Filter.Tendsto (fun m : ℕ ↦ ρ ^ m * R₀) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρpos.le hρlt).mul_const R₀
  rw [Metric.tendsto_atTop] at hfloor_tend hpow_tend
  obtain ⟨B, hB⟩ := hfloor_tend (ε ^ 2 / 2) (by positivity)
  obtain ⟨M, hM⟩ := hpow_tend (ε ^ 2 / 2) (by positivity)
  refine ⟨B, M, fun β hβ m hm x₀ tr htr k₀ hk₀ hkR hact hδle ↦ ?_⟩
  have hcr_pos : 0 < cr := by omega
  have hΔβ : 0 < zoomedQuantLevel Δ₀ cr β := by
    rw [zoomedQuantLevel_def]
    positivity
  have hunroll := theorem1_full_range_phase_unroll hG hf hmin hcr_pos hΔ₀ hΔβ hα0 hα1 htr
    k₀ m hk₀ hact hδle
  have hE_eq :
      fullRangeFloor (Fintype.card ι) μG LG α (zoomedQuantLevel Δ₀ cr β) / (1 - ρ) =
        C * (zoomedQuantLevel Δ₀ cr β) ^ 2 := by
    dsimp only [C, μG, LG]
    rw [fullRangeFloor_def]
    ring
  have hBβ := hB β hβ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC (sq_nonneg _))] at hBβ
  have hMm := hM m hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hρpos.le m) hR₀)] at hMm
  have hsq_lt : ‖nodeMean (tr (k₀ + m)).x - xStar‖ ^ 2 < ε ^ 2 := by
    calc ‖nodeMean (tr (k₀ + m)).x - xStar‖ ^ 2
        ≤ ρ ^ m * ‖nodeMean (tr k₀).x - xStar‖ ^ 2 +
            fullRangeFloor (Fintype.card ι) μG LG α (zoomedQuantLevel Δ₀ cr β) / (1 - ρ) :=
          hunroll
      _ ≤ ρ ^ m * R₀ + C * (zoomedQuantLevel Δ₀ cr β) ^ 2 := by
          rw [hE_eq]
          gcongr
      _ < ε ^ 2 / 2 + ε ^ 2 / 2 := add_lt_add hMm hBβ
      _ = ε ^ 2 := by ring
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq_lt

end Remark2Precision

end Papers.arxiv_2309_04588

end
