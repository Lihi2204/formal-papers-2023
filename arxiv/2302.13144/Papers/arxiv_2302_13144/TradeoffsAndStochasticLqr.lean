module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangyuan Zhang, Tamer Başar, "Revisiting
   LQR Control from the Perspective of Receding-Horizon Policy Gradient", arXiv:2302.13144,
   https://arxiv.org/abs/2302.13144. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Riccati.Basic
public import PaperLib.Optimization.Control.Riccati.Perturbation
public import PaperLib.Probability.LinearQuadraticGaussian.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2302_13144.DynamicProgrammingBias
public import Papers.arxiv_2302_13144.FiniteHorizonFormulation
public import Papers.arxiv_2302_13144.Formulation
public import Papers.arxiv_2302_13144.InfiniteHorizonDescent
public import Papers.arxiv_2302_13144.InfiniteHorizonLandscape
public import Papers.arxiv_2302_13144.RhpgConvergence
public import Papers.arxiv_2302_13144.RhpgSampleComplexity
public import Papers.arxiv_2302_13144.StageConvergence
public import Papers.arxiv_2302_13144.StochasticLqrFiniteHorizon
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Section 5.1 Horizon Tradeoffs & Section 5.2 Stochastic LQR Extensions

Formalization of Section 5.1 (`discussion.tex` `\label{sec:tradeoff}`) and the infinite-horizon
additive-noise stochastic LQR extension of Section 5.2 (`discussion.tex` `\label{sec:extension}`)
of Xiangyuan Zhang and Tamer Başar, *"Revisiting LQR Control from the Perspective of
Receding-Horizon Policy Gradient"* (`arXiv:2302.13144`, Jan. 2024; see also
`Papers.arxiv_2302_13144.StochasticLqrFiniteHorizon` for the finite-horizon additive-noise
trajectory and trace decomposition):

1. **Section 5.1 Horizon Selection Tradeoffs & `O(log(δ⁻¹) + log log(ε⁻¹))` Scaling**:
   - Target failure probability `δ` by substituting `δ / N` into `theorem_rhpg_end_to_end` and
     `theorem_rhpg_end_to_end_stabilizing`: `theorem_rhpg_end_to_end_of_target_prob`,
     `theorem_rhpg_end_to_end_of_target_prob_stabilizing`.
   - Total iteration budget `rhpgTotalIters` and logarithmic-in-horizon decomposition
     `rhpg_log_horizon_div_delta_eq`, `rhpg_stage_iters_target_prob_le`, and
     `rhpg_stage_iters_horizon_log_log_le`.
2. **Section 5.2 Infinite-Horizon Stochastic LQR**:
   - Time-average expected cost `stochasticLqrTimeAvgCost`, convergence and trace evaluation
     `stochasticLqrTimeAvgCost_tendsto`, `stochasticLqrTimeAvgCost_eq_trace_closedLoopLyap`,
     `stochasticLqrTimeAvgCost_eq_infLqrCost`, optimality and uniqueness of the stationary gain
     Eq. `(2.3)` (`stochasticLqrTimeAvgCost_opt_eq`, `stochasticLqrTimeAvgCost_opt_le`,
     `stochasticLqrTimeAvgCost_eq_opt_iff`), and carryover of gradient domination and
     policy-gradient descent (`hasGradientAt_stochasticLqrTimeAvgCost`,
     `stochasticLqrTimeAvgCost_gd_tendsto`).

## Main declarations

- `Papers.arxiv_2302_13144.rhpg_log_horizon_div_delta_eq`,
  `Papers.arxiv_2302_13144.rhpgTotalIters`,
  `Papers.arxiv_2302_13144.theorem_rhpg_end_to_end_of_target_prob`,
  `Papers.arxiv_2302_13144.theorem_rhpg_end_to_end_of_target_prob_stabilizing`,
  `Papers.arxiv_2302_13144.rhpg_stage_iters_target_prob_le`,
  `Papers.arxiv_2302_13144.rhpg_stage_iters_horizon_log_log_le`.
- `Papers.arxiv_2302_13144.stochasticLqrTimeAvgCost`,
  `Papers.arxiv_2302_13144.stochasticLqrTimeAvgCost_eq_stageCost`,
  `Papers.arxiv_2302_13144.stochasticLqrTimeAvgCost_tendsto`,
  `Papers.arxiv_2302_13144.stochasticLqrTimeAvgCost_eq_trace_closedLoopLyap`,
  `Papers.arxiv_2302_13144.stochasticLqrTimeAvgCost_eq_infLqrCost`,
  `Papers.arxiv_2302_13144.stochasticLqrTimeAvgCost_opt_eq`,
  `Papers.arxiv_2302_13144.stochasticLqrTimeAvgCost_opt_le`,
  `Papers.arxiv_2302_13144.stochasticLqrTimeAvgCost_eq_opt_iff`,
  `Papers.arxiv_2302_13144.hasGradientAt_stochasticLqrTimeAvgCost`,
  `Papers.arxiv_2302_13144.stochasticLqrTimeAvgCost_gd_tendsto`.

## Source correspondence

In `discussion.tex` (`arXiv:2302.13144`):
- Section 5.1: Section 1 declarations.
- Section 5.2: Section 2 declarations (see also
  `Papers.arxiv_2302_13144.OnePointExtensions` and `Papers.arxiv_2302_13144.Extensions`).

## Formalization Notes

None under the repaired Theorem 3.1/3.2 conditions of Sections 3.1–3.2 (see
`README.md#formalization-notes`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2302_13144

/-! ### Section 1: Section 5.1 Horizon Selection Tradeoffs & Complexity Scaling -/

section SectionFiveOneTradeoffs

open scoped Matrix.Norms.L2Operator

/-- Exact logarithmic horizon-over-confidence identity (`discussion.tex` §5.1):
$\log(N / \delta) = \log(\delta^{-1}) + \log N$. -/
theorem rhpg_log_horizon_div_delta_eq {N : ℕ} (hN : 1 ≤ N) {δ : ℝ} (hδ : 0 < δ) :
    Real.log ((N : ℝ) / δ) = Real.log (δ⁻¹) + Real.log (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [div_eq_mul_inv, Real.log_mul hN_pos.ne' (inv_ne_zero hδ.ne'), add_comm]

/-- Total inner-loop iteration count across all $N$ stages of Algorithm 1 when targeting overall
confidence $1 - \delta$ via the union-bound per-stage confidence $\delta / N$. -/
noncomputable def rhpgTotalIters {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Nonempty n] [Nonempty m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {R : Matrix m m ℝ} {S₀ : Matrix n n ℝ}
    (QN Pstar : Matrix n n ℝ) (hR : R.PosDef) (hS₀ : S₀.PosDef)
    (N : ℕ) (Kinit : ℕ → Matrix m n ℝ) (η ε δ : ℝ) : ℕ :=
  N * rhpgUniformStageIters A B QN Pstar hR hS₀ N Kinit η ε (δ / N)

/-- Definitional formula for `rhpgTotalIters`. -/
theorem rhpgTotalIters_def {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Nonempty n] [Nonempty m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {R : Matrix m m ℝ} {S₀ : Matrix n n ℝ}
    (QN Pstar : Matrix n n ℝ) (hR : R.PosDef) (hS₀ : S₀.PosDef)
    (N : ℕ) (Kinit : ℕ → Matrix m n ℝ) (η ε δ : ℝ) :
    rhpgTotalIters A B QN Pstar hR hS₀ N Kinit η ε δ =
      N * rhpgUniformStageIters A B QN Pstar hR hS₀ N Kinit η ε (δ / N) := rfl

/-- **End-to-end sample complexity at target failure probability `δ`** (`discussion.tex` §5.1):
setting the per-stage failure probability to $\delta / N$ ensures
$\mathbb{P}[\|K_{0, T_0} - K^*\|_2 \le \varepsilon] \ge 1 - \delta$. -/
theorem theorem_rhpg_end_to_end_of_target_prob {n m Ω₀ : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Nonempty n] [Nonempty m] [MeasurableSpace Ω₀]
    {ν : Measure Ω₀} [IsProbabilityMeasure ν] {x₀ : Ω₀ → n → ℝ}
    (hx₀_meas : Measurable x₀) (hx₀ : ∀ i : n, MemLp (fun ω₀ ↦ x₀ ω₀ i) 4 ν)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Pstar QN : Matrix n n ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (hP : Pstar.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R Pstar = Pstar) (hQN : (QN - Pstar).PosSemidef)
    (hS₀ : (vecSecondMoment ν x₀).PosDef) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {N : ℕ} (hN1 : 1 ≤ N) (hN0 : (N : ℝ) ≥ rhpgHorizon A B R QN Pstar hR ε)
    (r η : ℕ → ℝ) (Kinit : ℕ → Matrix m n ℝ) (T : ℕ → ℕ)
    (hr : ∀ h < N, r h ≠ 0) (hη0 : ∀ h < N, 0 < η h)
    (hη_le : ∀ h < N, η h ≤ rhpgUniformMaxStepsize ν x₀ A B QN Pstar hR hS₀ ε (δ / N))
    (hT_lo : ∀ h < N,
      rhpgUniformStageIters A B QN Pstar hR hS₀ N Kinit (η h) ε (δ / N) ≤ T h) :
    1 - δ ≤ (rhpgMeasure m n ν).real {ω |
      ‖rhpgAlgorithm A B Q R QN N r η x₀ Kinit T ω 0 - Matrix.lqrGain A B R Pstar‖ ≤ ε} := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have h := theorem_rhpg_end_to_end hx₀_meas hx₀ A B hQ hR hP hdare hQN hS₀ hε
    (div_pos hδ hN_pos) hN1 hN0 r η Kinit T hr hη0 hη_le hT_lo
  rwa [mul_div_cancel₀ δ hN_pos.ne'] at h

/-- **End-to-end closed-loop stability at target failure probability `δ`** (`discussion.tex` §5.1):
under the stability ball condition, setting per-stage failure probability $\delta / N$ yields
$K_{0, T_0} \in \mathcal{K}$ with probability at least $1 - \delta$. -/
theorem theorem_rhpg_end_to_end_of_target_prob_stabilizing {n m Ω₀ : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Nonempty n] [Nonempty m] [MeasurableSpace Ω₀]
    {ν : Measure Ω₀} [IsProbabilityMeasure ν] {x₀ : Ω₀ → n → ℝ}
    (hx₀_meas : Measurable x₀) (hx₀ : ∀ i : n, MemLp (fun ω₀ ↦ x₀ ω₀ i) 4 ν)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Pstar QN : Matrix n n ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (hP : Pstar.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R Pstar = Pstar) (hQN : (QN - Pstar).PosSemidef)
    (hS₀ : (vecSecondMoment ν x₀).PosDef) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {N : ℕ} (hN1 : 1 ≤ N) (hN0 : (N : ℝ) ≥ rhpgHorizon A B R QN Pstar hR ε)
    (r η : ℕ → ℝ) (Kinit : ℕ → Matrix m n ℝ) (T : ℕ → ℕ)
    (hr : ∀ h < N, r h ≠ 0) (hη0 : ∀ h < N, 0 < η h)
    (hη_le : ∀ h < N, η h ≤ rhpgUniformMaxStepsize ν x₀ A B QN Pstar hR hS₀ ε (δ / N))
    (hT_lo : ∀ h < N,
      rhpgUniformStageIters A B QN Pstar hR hS₀ N Kinit (η h) ε (δ / N) ≤ T h)
    (hball : √(Pstar.l2CondNumber) * ‖B‖ * ε <
      1 - Matrix.weightedOpNorm Pstar (A - B * Matrix.lqrGain A B R Pstar)) :
    1 - δ ≤ (rhpgMeasure m n ν).real {ω |
      rhpgAlgorithm A B Q R QN N r η x₀ Kinit T ω 0 ∈ stabilizingPolicies A B} := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have h := theorem_rhpg_end_to_end_stabilizing hx₀_meas hx₀ A B hQ hR hP hdare hQN hS₀ hε
    (div_pos hδ hN_pos) hN1 hN0 r η Kinit T hr hη0 hη_le hT_lo hball
  rwa [mul_div_cancel₀ δ hN_pos.ne'] at h

/-- **Explicit `log(δ⁻¹) + log N` decomposition for stage iteration complexity**
(`discussion.tex` §5.1): replacing $\delta$ with $\delta / N$ separates the logarithmic confidence
term into $\log(\delta^{-1}) + \log N$. -/
theorem rhpg_stage_iters_target_prob_le {n m Ω₀ : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Nonempty n] [Nonempty m] [MeasurableSpace Ω₀]
    (ν : Measure Ω₀) (x₀ : Ω₀ → n → ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Pstar QN : Matrix n n ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hP : Pstar.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R Pstar = Pstar)
    (hS₀ : (vecSecondMoment ν x₀).PosDef) {N : ℕ} (hN1 : 1 ≤ N)
    (Kinit : ℕ → Matrix m n ℝ) {η ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hη : 0 < η)
    (hη_le : η ≤ rhpgUniformMaxStepsize ν x₀ A B QN Pstar hR hS₀ ε (δ / N)) :
    let α_lo := rhpgUniformStrongConvexity hR hS₀
    let D₀_hi := rhpgUniformInitSuboptCap A B QN Pstar hR hS₀ N Kinit
    let tol := rhpgErrorTol A B R QN Pstar hR ε
    (rhpgUniformStageIters A B QN Pstar hR hS₀ N Kinit η ε (δ / N) : ℝ) ≤
      (2 / (η * α_lo)) *
        max (Real.log (2 * D₀_hi / (tol ^ 2 * α_lo / 2)) +
          Real.log (δ⁻¹) + Real.log (N : ℝ)) 0 + 1 := by
  intro α_lo D₀_hi tol
  have hle := rhpgUniformStageIters_le ν x₀ A B QN Pstar hR hS₀ N Kinit hη hη_le
  dsimp only at hle
  have hα_pos : 0 < α_lo := rhpgUniformStrongConvexity_pos hR hS₀
  have hD₀_pos : 0 < D₀_hi := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  have htol_pos : 0 < tol := rhpgErrorTol_pos A B QN hQ hR hP hdare hε
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hlog_eq : Real.log (2 * D₀_hi / (tol ^ 2 * α_lo / 2 * (δ / N))) =
      Real.log (2 * D₀_hi / (tol ^ 2 * α_lo / 2)) + Real.log (δ⁻¹) + Real.log (N : ℝ) := by
    have ha : (0 : ℝ) < 2 * D₀_hi / (tol ^ 2 * α_lo / 2) := by positivity
    have hsplit : 2 * D₀_hi / (tol ^ 2 * α_lo / 2 * (δ / N)) =
        (2 * D₀_hi / (tol ^ 2 * α_lo / 2)) * ((N : ℝ) / δ) := by
      field_simp [hN_pos.ne', hδ.ne', htol_pos.ne', hα_pos.ne']
    rw [hsplit, Real.log_mul ha.ne' (div_pos hN_pos hδ).ne',
      rhpg_log_horizon_div_delta_eq hN1 hδ, add_assoc]
  rwa [hlog_eq] at hle

/-- **`O(log(δ⁻¹)) + O(log log(ε⁻¹))` horizon complexity scaling** (`discussion.tex` §5.1):
when the horizon is selected from `rhpgHorizon` ($N = \lceil \max(N_0^{\mathrm{DP}}(\varepsilon), 1)
\rceil$, hence $N \le \max(N_0^{\mathrm{DP}}(\varepsilon), 1) + 1 \sim O(\log(\varepsilon^{-1}))$)
and initial policies are bounded ($\|K_{\mathrm{init}}(s)\|_2 \le B_{\mathrm{init}}$), the stage
and total iteration bounds isolate the explicit $\log(\delta^{-1}) + \log\log(\varepsilon^{-1})$
contribution of the horizon $N$. -/
theorem rhpg_stage_iters_horizon_log_log_le {n m Ω₀ : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Nonempty n] [Nonempty m] [MeasurableSpace Ω₀]
    (ν : Measure Ω₀) (x₀ : Ω₀ → n → ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Pstar QN : Matrix n n ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hP : Pstar.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R Pstar = Pstar)
    (hS₀ : (vecSecondMoment ν x₀).PosDef) (Kinit : ℕ → Matrix m n ℝ)
    {η ε δ Binit : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hη : 0 < η)
    (N : ℕ) (hN1 : 1 ≤ N)
    (hN_le : (N : ℝ) ≤ max (rhpgHorizon A B R QN Pstar hR ε) 1 + 1)
    (hKinit_bd : ∀ s < N, ‖Kinit s‖ ≤ Binit)
    (hη_le : η ≤ rhpgUniformMaxStepsize ν x₀ A B QN Pstar hR hS₀ ε (δ / N)) :
    let α_lo := rhpgUniformStrongConvexity hR hS₀
    let L_hi := rhpgUniformSmoothness B R QN Pstar hS₀
    let tol := rhpgErrorTol A B R QN Pstar hR ε
    let Ncap := max (rhpgHorizon A B R QN Pstar hR ε) 1 + 1
    let Kstar_hi :=
      (hR.isHermitian.eigenvalues₀
        ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)⁻¹ *
        ‖B‖ * rhpgTailValCap Pstar QN * ‖A‖
    let D₀_cap :=
      max (L_hi * (Fintype.card m * Fintype.card n : ℝ) * (Ncap * Binit ^ 2 + Kstar_hi ^ 2)) 1
    (rhpgUniformStageIters A B QN Pstar hR hS₀ N Kinit η ε (δ / N) : ℝ) ≤
        (2 / (η * α_lo)) *
          max (Real.log (2 * D₀_cap / (tol ^ 2 * α_lo / 2)) +
            Real.log (δ⁻¹) + Real.log Ncap) 0 + 1 ∧
      (rhpgTotalIters A B QN Pstar hR hS₀ N Kinit η ε δ : ℝ) ≤
        Ncap * ((2 / (η * α_lo)) *
          max (Real.log (2 * D₀_cap / (tol ^ 2 * α_lo / 2)) +
            Real.log (δ⁻¹) + Real.log Ncap) 0 + 1) := by
  intro α_lo L_hi tol Ncap Kstar_hi D₀_cap
  have hα_pos : 0 < α_lo := rhpgUniformStrongConvexity_pos hR hS₀
  have hL_pos : 0 < L_hi := rhpgUniformSmoothness_pos B QN Pstar hR hS₀
  have htol_pos : 0 < tol := rhpgErrorTol_pos A B QN hQ hR hP hdare hε
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hNcap_pos : 0 < Ncap :=
    lt_of_lt_of_le zero_lt_one (le_add_of_le_of_nonneg (le_max_right _ 1) zero_le_one)
  have hD₀_le : rhpgUniformInitSuboptCap A B QN Pstar hR hS₀ N Kinit ≤ D₀_cap := by
    rw [rhpgUniformInitSuboptCap_def]
    dsimp only [D₀_cap, Kstar_hi, L_hi]
    refine max_le_max_right 1 (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity))
    calc ∑ s ∈ Finset.range N, ‖Kinit s‖ ^ 2
        ≤ ∑ _ ∈ Finset.range N, Binit ^ 2 := Finset.sum_le_sum fun s hs ↦
          pow_le_pow_left₀ (norm_nonneg _) (hKinit_bd s (Finset.mem_range.mp hs)) 2
      _ = (N : ℝ) * Binit ^ 2 := by simp
      _ ≤ Ncap * Binit ^ 2 := mul_le_mul_of_nonneg_right hN_le (sq_nonneg _)
  have hD₀_pos : 0 < rhpgUniformInitSuboptCap A B QN Pstar hR hS₀ N Kinit :=
    lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  have hD₀cap_pos : 0 < D₀_cap := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  have hlogD : Real.log (2 * rhpgUniformInitSuboptCap A B QN Pstar hR hS₀ N Kinit /
        (tol ^ 2 * α_lo / 2)) ≤
      Real.log (2 * D₀_cap / (tol ^ 2 * α_lo / 2)) :=
    Real.log_le_log (by positivity) (by gcongr)
  have hlogN : Real.log (N : ℝ) ≤ Real.log Ncap := Real.log_le_log hN_pos hN_le
  have hstage := rhpg_stage_iters_target_prob_le ν x₀ A B hQ hR hP hdare hS₀ hN1 Kinit
    hε hδ hη hη_le
  dsimp only at hstage
  have hstage_le : (rhpgUniformStageIters A B QN Pstar hR hS₀ N Kinit η ε (δ / N) : ℝ) ≤
      (2 / (η * α_lo)) *
        max (Real.log (2 * D₀_cap / (tol ^ 2 * α_lo / 2)) +
          Real.log (δ⁻¹) + Real.log Ncap) 0 + 1 :=
    hstage.trans (by gcongr)
  refine ⟨hstage_le, ?_⟩
  rw [rhpgTotalIters_def, Nat.cast_mul]
  exact mul_le_mul hN_le hstage_le (Nat.cast_nonneg _) hNcap_pos.le

end SectionFiveOneTradeoffs

/-! ### Section 2: Infinite-Horizon Stochastic LQR (`limsup` Time-Average Cost, §5.2) -/

section StochasticLqrInfiniteHorizon

open scoped Matrix.Norms.Frobenius

variable {n m : Type*} [Fintype n] [Fintype m]

/-- **Section 5.2 infinite-horizon time-average stochastic LQR objective**:
$J_\infty(K) := \limsup_{N \to \infty} \frac{1}{N} \mathbb{E}_{x_0, w_t}\big[\sum_{t=0}^{N-1}
(x_t^\top Q x_t + u_t^\top R u_t)\big]$ under $x_{t+1} = (A - B K) x_t + w_t$. -/
noncomputable def stochasticLqrTimeAvgCost {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (K : Matrix m n ℝ) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) : ℝ :=
  Filter.limsup (fun N : ℕ ↦
    ((N : ℝ)⁻¹) * ∑ t ∈ Finset.range N,
      ∫ ω, noisyClosedLoopStateTV A B (fun _ ↦ K) x₀ w t ω ⬝ᵥ
        ((Q + Kᵀ * R * K) *ᵥ noisyClosedLoopStateTV A B (fun _ ↦ K) x₀ w t ω) ∂μ) atTop

/-- Definitional formula for `stochasticLqrTimeAvgCost`. -/
theorem stochasticLqrTimeAvgCost_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (K : Matrix m n ℝ) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) :
    stochasticLqrTimeAvgCost μ A B Q R K x₀ w =
      Filter.limsup (fun N : ℕ ↦
        ((N : ℝ)⁻¹) * ∑ t ∈ Finset.range N,
          ∫ ω, noisyClosedLoopStateTV A B (fun _ ↦ K) x₀ w t ω ⬝ᵥ
            ((Q + Kᵀ * R * K) *ᵥ noisyClosedLoopStateTV A B (fun _ ↦ K) x₀ w t ω) ∂μ) atTop :=
  rfl

/-- Expanded state-plus-control stage-cost form of `stochasticLqrTimeAvgCost` (`discussion.tex`
§5.2): $x_t^\top (Q + K^\top R K) x_t = x_t^\top Q x_t + u_t^\top R u_t$ with $u_t = -K x_t$. -/
theorem stochasticLqrTimeAvgCost_eq_stageCost {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (K : Matrix m n ℝ) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) :
    stochasticLqrTimeAvgCost μ A B Q R K x₀ w =
      Filter.limsup (fun N : ℕ ↦
        ((N : ℝ)⁻¹) * ∑ t ∈ Finset.range N,
          ∫ ω,
            (noisyClosedLoopStateTV A B (fun _ ↦ K) x₀ w t ω ⬝ᵥ
                (Q *ᵥ noisyClosedLoopStateTV A B (fun _ ↦ K) x₀ w t ω) +
              (-(K *ᵥ noisyClosedLoopStateTV A B (fun _ ↦ K) x₀ w t ω)) ⬝ᵥ
                (R *ᵥ (-(K *ᵥ noisyClosedLoopStateTV A B (fun _ ↦ K) x₀ w t ω)))) ∂μ) atTop := by
  rw [stochasticLqrTimeAvgCost_def]
  congr 1; funext N; congr 1
  refine Finset.sum_congr rfl fun t _ ↦ integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  set xt := noisyClosedLoopStateTV A B (fun _ ↦ K) x₀ w t ω
  have hu : xt ⬝ᵥ ((Kᵀ * R * K) *ᵥ xt) = (-(K *ᵥ xt)) ⬝ᵥ (R *ᵥ (-(K *ᵥ xt))) := by
    rw [Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec xt Kᵀ,
      Matrix.vecMul_transpose]
  change xt ⬝ᵥ ((Q + Kᵀ * R * K) *ᵥ xt) = xt ⬝ᵥ (Q *ᵥ xt) + (-(K *ᵥ xt)) ⬝ᵥ (R *ᵥ (-(K *ᵥ xt)))
  rw [Matrix.add_mulVec, dotProduct_add, hu]

private lemma tendsto_cesaro_of_tendsto {f : ℕ → ℝ} {L : ℝ}
    (hf : Tendsto f atTop (𝓝 L)) :
    Tendsto (fun N : ℕ ↦ ((N : ℝ)⁻¹) * ∑ k ∈ Finset.range N, f k) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at hf ⊢
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := hf (ε / 2) (half_pos hε)
  set C : ℝ := ∑ k ∈ Finset.range K₀, |f k - L|
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨max K₀ (max N₀ 1), fun N hN ↦ ?_⟩
  have hNK₀ : K₀ ≤ N := (le_max_left _ _).trans hN
  have hNN₀ : N₀ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN1 : 1 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  rw [Real.dist_eq]
  have hdiff : ((N : ℝ)⁻¹) * ∑ k ∈ Finset.range N, f k - L =
      ((N : ℝ)⁻¹) * ∑ k ∈ Finset.range N, (f k - L) := by
    have hsum : ∑ k ∈ Finset.range N, (f k - L) =
        (∑ k ∈ Finset.range N, f k) - (N : ℝ) * L := by
      simp [Finset.sum_sub_distrib]
    rw [hsum]; field_simp [hN_pos.ne']
  rw [hdiff, abs_mul, abs_inv, abs_of_pos hN_pos, ← Finset.sum_range_add_sum_Ico _ hNK₀]
  have htail : |∑ k ∈ Finset.Ico K₀ N, (f k - L)| ≤ ((N - K₀ : ℕ) : ℝ) * (ε / 2) := by
    calc |∑ k ∈ Finset.Ico K₀ N, (f k - L)|
        ≤ ∑ k ∈ Finset.Ico K₀ N, |f k - L| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.Ico K₀ N, (ε / 2) :=
          Finset.sum_le_sum fun k hk ↦ (hK₀ k (Finset.mem_Ico.mp hk).1).le
      _ = ((N - K₀ : ℕ) : ℝ) * (ε / 2) := by simp [Nat.card_Ico]
  have hsub_le : ((N - K₀ : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N K₀
  have htail2 : |∑ k ∈ Finset.Ico K₀ N, (f k - L)| ≤ (N : ℝ) * (ε / 2) :=
    htail.trans (mul_le_mul_of_nonneg_right hsub_le (half_pos hε).le)
  have hhead : |∑ k ∈ Finset.range K₀, (f k - L)| ≤ C := Finset.abs_sum_le_sum_abs _ _
  have hC_lt : (N : ℝ)⁻¹ * C < ε / 2 := by
    rw [inv_mul_eq_div, div_lt_iff₀ hN_pos]
    have h1 : 2 * C < (N₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hN₀
    have h2 : (N₀ : ℝ) * ε ≤ (N : ℝ) * ε := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hNN₀) hε.le
    linarith
  have htri : |∑ k ∈ Finset.range K₀, (f k - L) + ∑ k ∈ Finset.Ico K₀ N, (f k - L)| ≤
      C + (N : ℝ) * (ε / 2) := (abs_add_le _ _).trans (add_le_add hhead htail2)
  have htot : (N : ℝ)⁻¹ * |∑ k ∈ Finset.range K₀, (f k - L) + ∑ k ∈ Finset.Ico K₀ N, (f k - L)| ≤
      (N : ℝ)⁻¹ * C + ε / 2 := by
    calc (N : ℝ)⁻¹ * |∑ k ∈ Finset.range K₀, (f k - L) + ∑ k ∈ Finset.Ico K₀ N, (f k - L)|
        ≤ (N : ℝ)⁻¹ * (C + (N : ℝ) * (ε / 2)) :=
          mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hN_pos.le)
      _ = (N : ℝ)⁻¹ * C + ε / 2 := by field_simp [hN_pos.ne']
  linarith

variable [DecidableEq n]

private lemma rhpgLyap_zero_const_eq_partial_sum (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (K : Matrix m n ℝ) (N : ℕ) :
    ∀ k ≤ N,
      rhpgLyap A B Q R 0 N (fun _ ↦ K) (N - k) =
        ∑ j ∈ Finset.range k, ((A - B * K) ^ j)ᵀ * (Q + Kᵀ * R * K) * ((A - B * K) ^ j) := by
  intro k hk
  rw [rhpgLyap_apply, show N - (N - k) = k by omega]
  induction k with
  | zero => simp [rhpgLyapBack_zero]
  | succ k ih =>
    rw [rhpgLyapBack_succ, ih (Nat.le_of_succ_le hk), Matrix.lyapunovStep_def,
      Finset.sum_range_succ', Matrix.mul_sum, Matrix.sum_mul, add_comm]
    have h0 : ((A - B * K) ^ 0)ᵀ * (Q + Kᵀ * R * K) * ((A - B * K) ^ 0) = Q + Kᵀ * R * K := by
      simp
    have hsum_eq :
        ∑ x ∈ Finset.range k,
            (A - B * K)ᵀ * (((A - B * K) ^ x)ᵀ * (Q + Kᵀ * R * K) * (A - B * K) ^ x) *
              (A - B * K) =
          ∑ x ∈ Finset.range k,
            ((A - B * K) ^ (x + 1))ᵀ * (Q + Kᵀ * R * K) * (A - B * K) ^ (x + 1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [h0, ← hsum_eq]
    abel

private lemma finiteLqrCost_zero_const_eq_partial_sum (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (S₀ : Matrix n n ℝ) (K : Matrix m n ℝ) (N : ℕ) :
    finiteLqrCost A B Q R 0 S₀ N (fun _ ↦ K) =
      ∑ t ∈ Finset.range N,
        (((A - B * K) ^ t)ᵀ * (Q + Kᵀ * R * K) * ((A - B * K) ^ t) * S₀).trace := by
  have hgram : ∀ t : ℕ, closedLoopGramianTV A B (fun _ ↦ K) S₀ t =
      ((A - B * K) ^ t) * S₀ * (((A - B * K) ^ t)ᵀ) := fun t ↦ by
    induction t with
    | zero => simp [closedLoopGramianTV_zero]
    | succ t ih =>
      rw [closedLoopGramianTV_succ, ih, pow_succ', Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
  rw [finiteLqrCost_def]
  simp only [Matrix.zero_mul, Matrix.trace_zero, add_zero]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [hgram t]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm]
  simp only [← Matrix.mul_assoc]

/-- **Convergence of time-average stochastic LQR cost (`discussion.tex` §5.2)**:
for any $K \in \mathcal{K}$, independent zero-mean $\{w_t\}$ with stationary second moment
$\mathbb{E}[w_t w_t^\top] = W$, and $x_0$ independent of $\{w_t\}$ with finite second moment, the
Cesàro time-average expected cost converges to $\mathrm{tr}(P(K) W)$. -/
theorem stochasticLqrTimeAvgCost_tendsto {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (W : Matrix n n ℝ)
    {K : Matrix m n ℝ} (hK : K ∈ stabilizingPolicies A B)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ)
    (hx₀_meas : Measurable x₀) (hw_meas : ∀ t, Measurable (w t))
    (hx₀_lp : ∀ i : n, MemLp (fun ω ↦ x₀ ω i) 2 μ)
    (hw_lp : ∀ t (i : n), MemLp (fun ω ↦ w t ω i) 2 μ)
    (hw_zero : ∀ t, ∫ ω, w t ω ∂μ = 0)
    (hw_cov : ∀ t, vecSecondMoment μ (w t) = W)
    (hindep : iIndepFun (fun i : Option ℕ ↦ i.elim x₀ w) μ) :
    Tendsto (fun N : ℕ ↦
        ((N : ℝ)⁻¹) * ∑ t ∈ Finset.range N,
          ∫ ω, noisyClosedLoopStateTV A B (fun _ ↦ K) x₀ w t ω ⬝ᵥ
            ((Q + Kᵀ * R * K) *ᵥ noisyClosedLoopStateTV A B (fun _ ↦ K) x₀ w t ω) ∂μ)
      atTop (𝓝 ((closedLoopLyap A B Q R K * W).trace)) := by
  let S₀ := vecSecondMoment μ x₀
  have heq : ∀ N : ℕ,
      ∑ t ∈ Finset.range N,
        ∫ ω, noisyClosedLoopStateTV A B (fun _ ↦ K) x₀ w t ω ⬝ᵥ
          ((Q + Kᵀ * R * K) *ᵥ noisyClosedLoopStateTV A B (fun _ ↦ K) x₀ w t ω) ∂μ =
        finiteLqrCost A B Q R 0 S₀ N (fun _ ↦ K) +
          ∑ k ∈ Finset.range N,
            ((∑ j ∈ Finset.range k,
              ((A - B * K) ^ j)ᵀ * (Q + Kᵀ * R * K) * ((A - B * K) ^ j)) * W).trace := by
    intro N
    have hsplit := stochasticLqrFiniteHorizonCost_eq_finiteLqrCost_add_trace μ A B Q R 0 N
      (fun _ ↦ K) x₀ w hx₀_meas hw_meas hx₀_lp hw_lp hw_zero hindep
    rw [stochasticLqrFiniteHorizonCost_def] at hsplit
    simp only [Matrix.zero_mulVec, dotProduct_zero, integral_zero, add_zero] at hsplit
    rw [hsplit]
    congr 1
    simp_rw [hw_cov]
    rw [← Finset.sum_range_reflect _ N]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN : k < N := Finset.mem_range.mp hk
    rw [show N - 1 - k + 1 = N - k by omega,
      rhpgLyap_zero_const_eq_partial_sum A B Q R K N k hkN.le]
  let L : Matrix n n ℝ → Matrix n n ℝ →L[ℝ] ℝ := fun M ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun P ↦ (P * M).trace
        map_add' := fun P₁ P₂ ↦ by rw [Matrix.add_mul, Matrix.trace_add]
        map_smul' := fun c P ↦ by rw [Matrix.smul_mul, Matrix.trace_smul, RingHom.id_apply] }
  have hsum := (mem_stabilizingPolicies_iff.mp hK).hasSum_steinSeries (Q + Kᵀ * R * K)
  have htend_det : Tendsto (fun N : ℕ ↦ finiteLqrCost A B Q R 0 S₀ N (fun _ ↦ K))
      atTop (𝓝 ((closedLoopLyap A B Q R K * S₀).trace)) := by
    have hL := ((L S₀).hasSum hsum).tendsto_sum_nat
    refine hL.congr fun N ↦ ?_
    rw [finiteLqrCost_zero_const_eq_partial_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [L]
  have htend_det_avg : Tendsto
      (fun N : ℕ ↦ ((N : ℝ)⁻¹) * finiteLqrCost A B Q R 0 S₀ N (fun _ ↦ K)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [zero_mul] using hinv.mul htend_det
  have htend_W : Tendsto (fun k : ℕ ↦
      ((∑ j ∈ Finset.range k,
        ((A - B * K) ^ j)ᵀ * (Q + Kᵀ * R * K) * ((A - B * K) ^ j)) * W).trace)
      atTop (𝓝 ((closedLoopLyap A B Q R K * W).trace)) := by
    have hL := ((L W).hasSum hsum).tendsto_sum_nat
    refine hL.congr fun k ↦ ?_
    simp [L, Matrix.sum_mul, Matrix.trace_sum]
  have htend_ces := tendsto_cesaro_of_tendsto htend_W
  have htot := htend_det_avg.add htend_ces
  rw [zero_add] at htot
  refine htot.congr fun N ↦ ?_
  rw [heq N, mul_add]

/-- **Exact trace evaluation of infinite-horizon time-average stochastic LQR** (`discussion.tex`
§5.2): for $K \in \mathcal{K}$, $J_\infty^{\mathrm{stoch}}(K) = \mathrm{tr}(P(K) W)$. -/
theorem stochasticLqrTimeAvgCost_eq_trace_closedLoopLyap {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (W : Matrix n n ℝ)
    {K : Matrix m n ℝ} (hK : K ∈ stabilizingPolicies A B)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ)
    (hx₀_meas : Measurable x₀) (hw_meas : ∀ t, Measurable (w t))
    (hx₀_lp : ∀ i : n, MemLp (fun ω ↦ x₀ ω i) 2 μ)
    (hw_lp : ∀ t (i : n), MemLp (fun ω ↦ w t ω i) 2 μ)
    (hw_zero : ∀ t, ∫ ω, w t ω ∂μ = 0)
    (hw_cov : ∀ t, vecSecondMoment μ (w t) = W)
    (hindep : iIndepFun (fun i : Option ℕ ↦ i.elim x₀ w) μ) :
    stochasticLqrTimeAvgCost μ A B Q R K x₀ w = (closedLoopLyap A B Q R K * W).trace :=
  (stochasticLqrTimeAvgCost_tendsto μ A B Q R W hK x₀ w
    hx₀_meas hw_meas hx₀_lp hw_lp hw_zero hw_cov hindep).limsup_eq

/-- **Equivalence with deterministic infinite-horizon LQR cost (`infLqrCost`) on
`stabilizingPolicies`**: for $K \in \mathcal{K}$,
$J_\infty^{\mathrm{stoch}}(K) = J_\infty(K; W)$. -/
theorem stochasticLqrTimeAvgCost_eq_infLqrCost {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (W : Matrix n n ℝ)
    {K : Matrix m n ℝ} (hK : K ∈ stabilizingPolicies A B)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ)
    (hx₀_meas : Measurable x₀) (hw_meas : ∀ t, Measurable (w t))
    (hx₀_lp : ∀ i : n, MemLp (fun ω ↦ x₀ ω i) 2 μ)
    (hw_lp : ∀ t (i : n), MemLp (fun ω ↦ w t ω i) 2 μ)
    (hw_zero : ∀ t, ∫ ω, w t ω ∂μ = 0)
    (hw_cov : ∀ t, vecSecondMoment μ (w t) = W)
    (hindep : iIndepFun (fun i : Option ℕ ↦ i.elim x₀ w) μ) :
    stochasticLqrTimeAvgCost μ A B Q R K x₀ w = infLqrCost A B Q R W K :=
  (stochasticLqrTimeAvgCost_eq_trace_closedLoopLyap μ A B Q R W hK x₀ w
      hx₀_meas hw_meas hx₀_lp hw_lp hw_zero hw_cov hindep).trans
    (infLqrCost_eq_trace_closedLoopLyap A B Q R W hK).symm

section StochasticTimeAvgOptimality

variable [DecidableEq m]

omit [DecidableEq n] in
/-- Value of `stochasticLqrTimeAvgCost` at the DARE optimal policy `Matrix.lqrGain A B R Pstar`:
equals $\mathrm{tr}(P^* W)$ (`discussion.tex` §5.2). -/
theorem stochasticLqrTimeAvgCost_opt_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (W : Matrix n n ℝ) {Pstar : Matrix n n ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hPstar : Pstar.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R Pstar = Pstar)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ)
    (hx₀_meas : Measurable x₀) (hw_meas : ∀ t, Measurable (w t))
    (hx₀_lp : ∀ i : n, MemLp (fun ω ↦ x₀ ω i) 2 μ)
    (hw_lp : ∀ t (i : n), MemLp (fun ω ↦ w t ω i) 2 μ)
    (hw_zero : ∀ t, ∫ ω, w t ω ∂μ = 0)
    (hw_cov : ∀ t, vecSecondMoment μ (w t) = W)
    (hindep : iIndepFun (fun i : Option ℕ ↦ i.elim x₀ w) μ) :
    stochasticLqrTimeAvgCost μ A B Q R (Matrix.lqrGain A B R Pstar) x₀ w =
      (Pstar * W).trace := by
  classical
  have hKstar := lqrGain_mem_stabilizingPolicies_of_dare hQ hR hPstar hdare
  rw [stochasticLqrTimeAvgCost_eq_trace_closedLoopLyap μ A B Q R W hKstar x₀ w
      hx₀_meas hw_meas hx₀_lp hw_lp hw_zero hw_cov hindep,
    closedLoopLyap_lqrGain_of_dare hQ hR hPstar hdare]

/-- **Global optimality of Eq. (2.3) (`Matrix.lqrGain A B R Pstar`) for infinite-horizon
stochastic LQR (`discussion.tex` §5.2)** over all `K ∈ stabilizingPolicies A B`. -/
theorem stochasticLqrTimeAvgCost_opt_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {W Pstar : Matrix n n ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hW : W.PosSemidef) (hPstar : Pstar.PosDef)
    (hdare : Matrix.riccatiStep A B Q R Pstar = Pstar)
    {K : Matrix m n ℝ} (hK : K ∈ stabilizingPolicies A B)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ)
    (hx₀_meas : Measurable x₀) (hw_meas : ∀ t, Measurable (w t))
    (hx₀_lp : ∀ i : n, MemLp (fun ω ↦ x₀ ω i) 2 μ)
    (hw_lp : ∀ t (i : n), MemLp (fun ω ↦ w t ω i) 2 μ)
    (hw_zero : ∀ t, ∫ ω, w t ω ∂μ = 0)
    (hw_cov : ∀ t, vecSecondMoment μ (w t) = W)
    (hindep : iIndepFun (fun i : Option ℕ ↦ i.elim x₀ w) μ) :
    stochasticLqrTimeAvgCost μ A B Q R (Matrix.lqrGain A B R Pstar) x₀ w ≤
      stochasticLqrTimeAvgCost μ A B Q R K x₀ w := by
  have hKstar := lqrGain_mem_stabilizingPolicies_of_dare hQ hR hPstar.posSemidef hdare
  rw [stochasticLqrTimeAvgCost_eq_infLqrCost μ A B Q R W hKstar x₀ w
      hx₀_meas hw_meas hx₀_lp hw_lp hw_zero hw_cov hindep,
    stochasticLqrTimeAvgCost_eq_infLqrCost μ A B Q R W hK x₀ w
      hx₀_meas hw_meas hx₀_lp hw_lp hw_zero hw_cov hindep]
  exact infLqrCost_opt_le hQ hR hW hPstar hdare hK

/-- **Uniqueness of the stabilizing stationary optimal policy in stochastic LQR (`discussion.tex`
§5.2)**: when $W \succ 0$, `stochasticLqrTimeAvgCost` attains its minimum over
`stabilizingPolicies A B` if and only if $K = K^*$ from Eq. `(2.3)` (`Matrix.lqrGain A B R Pstar`),
which also stabilizes the closed-loop system. -/
theorem stochasticLqrTimeAvgCost_eq_opt_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {W Pstar : Matrix n n ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hW : W.PosDef) (hPstar : Pstar.PosDef)
    (hdare : Matrix.riccatiStep A B Q R Pstar = Pstar)
    {K : Matrix m n ℝ} (hK : K ∈ stabilizingPolicies A B)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ)
    (hx₀_meas : Measurable x₀) (hw_meas : ∀ t, Measurable (w t))
    (hx₀_lp : ∀ i : n, MemLp (fun ω ↦ x₀ ω i) 2 μ)
    (hw_lp : ∀ t (i : n), MemLp (fun ω ↦ w t ω i) 2 μ)
    (hw_zero : ∀ t, ∫ ω, w t ω ∂μ = 0)
    (hw_cov : ∀ t, vecSecondMoment μ (w t) = W)
    (hindep : iIndepFun (fun i : Option ℕ ↦ i.elim x₀ w) μ) :
    stochasticLqrTimeAvgCost μ A B Q R K x₀ w =
        stochasticLqrTimeAvgCost μ A B Q R (Matrix.lqrGain A B R Pstar) x₀ w ↔
      K = Matrix.lqrGain A B R Pstar := by
  have hKstar := lqrGain_mem_stabilizingPolicies_of_dare hQ hR hPstar.posSemidef hdare
  rw [stochasticLqrTimeAvgCost_eq_infLqrCost μ A B Q R W hK x₀ w
      hx₀_meas hw_meas hx₀_lp hw_lp hw_zero hw_cov hindep,
    stochasticLqrTimeAvgCost_eq_infLqrCost μ A B Q R W hKstar x₀ w
      hx₀_meas hw_meas hx₀_lp hw_lp hw_zero hw_cov hindep]
  exact infLqrCost_eq_opt_iff hQ hR hW hPstar hdare hK

omit [DecidableEq m] in
/-- **Gradient equivalence for infinite-horizon stochastic LQR (`discussion.tex` §5.2)**: on the
open set `stabilizingPolicies A B`, `stochasticLqrTimeAvgCost` has Frobenius gradient
`infLqrGrad A B Q R W K` whose unique zero is `Matrix.lqrGain A B R Pstar`. -/
theorem hasGradientAt_stochasticLqrTimeAvgCost {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {W : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hW : W.IsSymm)
    {K : Matrix m n ℝ} (hK : K ∈ stabilizingPolicies A B)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ)
    (hx₀_meas : Measurable x₀) (hw_meas : ∀ t, Measurable (w t))
    (hx₀_lp : ∀ i : n, MemLp (fun ω ↦ x₀ ω i) 2 μ)
    (hw_lp : ∀ t (i : n), MemLp (fun ω ↦ w t ω i) 2 μ)
    (hw_zero : ∀ t, ∫ ω, w t ω ∂μ = 0)
    (hw_cov : ∀ t, vecSecondMoment μ (w t) = W)
    (hindep : iIndepFun (fun i : Option ℕ ↦ i.elim x₀ w) μ) :
    HasGradientAt (fun K' ↦ stochasticLqrTimeAvgCost μ A B Q R K' x₀ w)
      (infLqrGrad A B Q R W K) K := by
  refine (hasGradientAt_infLqrCost A B hQ hR hW hK).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_stabilizingPolicies A B).mem_nhds hK] with K' hK'
  exact stochasticLqrTimeAvgCost_eq_infLqrCost μ A B Q R W hK' x₀ w
    hx₀_meas hw_meas hx₀_lp hw_lp hw_zero hw_cov hindep

/-- **Gradient-descent carryover to infinite-horizon stochastic LQR (`discussion.tex` §5.2)**:
when $W \succ 0$, policy-gradient descent on `infLqrCost A B Q R W` from any $K_0 \in \mathcal{K}$
stays in `interior (stabilizingPolicies A B)`, decreases `stochasticLqrTimeAvgCost` geometrically,
and converges in Frobenius norm to `Matrix.lqrGain A B R Pstar`. -/
theorem stochasticLqrTimeAvgCost_gd_tendsto [Nonempty n] [Nonempty m]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {W Pstar : Matrix n n ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hW : W.PosDef) (hPstar : Pstar.PosDef)
    (hdare : Matrix.riccatiStep A B Q R Pstar = Pstar)
    {K₀ : Matrix m n ℝ} (hK₀ : K₀ ∈ stabilizingPolicies A B)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ)
    (hx₀_meas : Measurable x₀) (hw_meas : ∀ t, Measurable (w t))
    (hx₀_lp : ∀ i : n, MemLp (fun ω ↦ x₀ ω i) 2 μ)
    (hw_lp : ∀ t (i : n), MemLp (fun ω ↦ w t ω i) 2 μ)
    (hw_zero : ∀ t, ∫ ω, w t ω ∂μ = 0)
    (hw_cov : ∀ t, vecSecondMoment μ (w t) = W)
    (hindep : iIndepFun (fun i : Option ℕ ↦ i.elim x₀ w) μ) :
    ∃ η_max > 0, ∃ γ > 0, ∀ {η : ℝ}, 0 < η → η ≤ η_max →
      (η * γ < 1) ∧
      (∀ t : ℕ, infLqrGdIter A B Q R W η K₀ t ∈ interior (stabilizingPolicies A B) ∧
        stochasticLqrTimeAvgCost μ A B Q R (infLqrGdIter A B Q R W η K₀ t) x₀ w -
            stochasticLqrTimeAvgCost μ A B Q R (Matrix.lqrGain A B R Pstar) x₀ w ≤
          (1 - η * γ) ^ t *
            (stochasticLqrTimeAvgCost μ A B Q R K₀ x₀ w -
              stochasticLqrTimeAvgCost μ A B Q R (Matrix.lqrGain A B R Pstar) x₀ w)) ∧
      Tendsto (infLqrGdIter A B Q R W η K₀) atTop (𝓝 (Matrix.lqrGain A B R Pstar)) := by
  obtain ⟨η_max, hη_pos, γ, hγ_pos, hgd⟩ :=
    tendsto_infLqrPolicy_gd A B hQ hR hW hPstar hdare hK₀
  refine ⟨η_max, hη_pos, γ, hγ_pos, fun {η} hη0 hη_le ↦ ?_⟩
  obtain ⟨hημ, hiter, htend⟩ := hgd hη0 hη_le
  have hKstar := lqrGain_mem_stabilizingPolicies_of_dare hQ hR hPstar.posSemidef hdare
  refine ⟨hημ, fun t ↦ ?_, htend⟩
  obtain ⟨hmem_int, _, hcost⟩ := hiter t
  have hmem : infLqrGdIter A B Q R W η K₀ t ∈ stabilizingPolicies A B := interior_subset hmem_int
  rw [stochasticLqrTimeAvgCost_eq_infLqrCost μ A B Q R W hmem x₀ w
      hx₀_meas hw_meas hx₀_lp hw_lp hw_zero hw_cov hindep,
    stochasticLqrTimeAvgCost_eq_infLqrCost μ A B Q R W hKstar x₀ w
      hx₀_meas hw_meas hx₀_lp hw_lp hw_zero hw_cov hindep,
    stochasticLqrTimeAvgCost_eq_infLqrCost μ A B Q R W hK₀ x₀ w
      hx₀_meas hw_meas hx₀_lp hw_lp hw_zero hw_cov hindep]
  exact ⟨hmem_int, hcost⟩

end StochasticTimeAvgOptimality
end StochasticLqrInfiniteHorizon

end Papers.arxiv_2302_13144
