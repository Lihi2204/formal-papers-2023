module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Linglong Dai, Xibi Chen,
   Changhao Liu, Fan Yang, Robert Schober, H. Vincent Poor, "Active RISs: Signal Modeling,
   Asymptotic Analysis, and Beamforming Design", arXiv:2301.00161 (v1),
   https://arxiv.org/abs/2301.00161v1, DOI: https://doi.org/10.1109/GLOBECOM48099.2022.10001687.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_00161/README.md.
-/

public import Papers.arxiv_2301_00161.BeamformingADMM

import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 1 Alternating Optimization Convergence and Stale-Weight Analysis

Formalization of Algorithm 1 (joint transmit precoding and reflect beamforming design) from
Section IV of `arXiv:2301.00161v1`: explicit uniform sum-rate upper bound over feasible
configurations, monotone sum-rate and surrogate ascent and convergence of `Algo1Trajectory`,
intended-domain benchmark instantiation (`exists_benchmark_algo1Trajectory`), four-block
coordinate ascent (`Algo1CoordinateTrajectory`) with monotone surrogate convergence, and an exact
rational counterexample (`exists_algo1Coordinate_sumRate_decrease`) showing that a single-step
`optRho` update with stale $\bm{\varpi}^{(t)}$ can strictly decrease `sumRateMerged`.

## Main declarations

* `Papers.arxiv_2301_00161.sumRateUpperBound`,
  `Papers.arxiv_2301_00161.sumRateMerged_le_of_isFeasibleMerged`: explicit finite upper bound on
  the achievable sum-rate across all feasible beamforming designs when $\sigma_v^2 > 0$.
* `Papers.arxiv_2301_00161.Algo1Trajectory`, `Papers.arxiv_2301_00161.algo1_feasible`,
  `Papers.arxiv_2301_00161.algo1_surrogate_monotone`,
  `Papers.arxiv_2301_00161.algo1_sumRate_monotone`,
  `Papers.arxiv_2301_00161.sumRateMerged_bddAbove_of_sigmaVSq_pos`,
  `Papers.arxiv_2301_00161.algo1_sumRate_tendsto`,
  `Papers.arxiv_2301_00161.algo1_recoverFactors`: Algorithm 1 trajectory with exact auxiliary
  SINR updates, monotone sum-rate and surrogate ascent, convergence, and polar factor recovery.
* `Papers.arxiv_2301_00161.exists_algo1Trajectory`,
  `Papers.arxiv_2301_00161.exists_benchmark_algo1Trajectory`: existence of `Algo1Trajectory` from
  any feasible initial point, instantiated on the 4-antenna, 4-user, 256-element `benchmarkNetwork`.
* `Papers.arxiv_2301_00161.Algo1CoordinateTrajectory`,
  `Papers.arxiv_2301_00161.algo1Coordinate_feasible`,
  `Papers.arxiv_2301_00161.algo1Coordinate_surrogate_monotone`,
  `Papers.arxiv_2301_00161.algo1Coordinate_surrogate_tendsto`,
  `Papers.arxiv_2301_00161.exists_algo1CoordinateTrajectory`: four-block coordinate ascent
  trajectory updating $\bm{\rho}^{(t+1)}$ via `optRho` with $\bm{\varpi}^{(t)}$ fixed, together
  with general existence from any feasible initialization.
* `Papers.arxiv_2301_00161.exists_algo1Coordinate_sumRate_decrease`: non-degenerate 2-antenna,
  2-user, 2-element `ActiveRISNetwork 2 2 2` (all channel entries non-zero and active RIS
  amplification $> 1$ on every element) and `Algo1CoordinateTrajectory` whose first iteration
  strictly increases `surrogateSumRate` while strictly decreasing `sumRateMerged`.

## Source correspondence

* Section IV (`Algorithm 1`, `eqn:rho_update`, `eqn:update_varpi`, `eqn:problem_9`,
  `eqn:problem_10`): `sumRateUpperBound`, `Algo1Trajectory`, `algo1_feasible`,
  `algo1_surrogate_monotone`, `algo1_sumRate_monotone`, `algo1_sumRate_tendsto`,
  `algo1_recoverFactors`, `exists_algo1Trajectory`, `exists_benchmark_algo1Trajectory`,
  `Algo1CoordinateTrajectory`, `algo1Coordinate_surrogate_monotone`,
  `algo1Coordinate_surrogate_tendsto`, `exists_algo1CoordinateTrajectory`,
  `exists_algo1Coordinate_sumRate_decrease`.

## Formalization Notes

In `arXiv:2301.00161v1` Section IV (`Algorithm 1` and `eqn:rho_update`), updating
$\bm{\rho}^{(t+1)}$ by a single step of `optRho` with $\bm{\varpi}^{(t)}$ fixed yields monotone
ascent and convergence of `surrogateSumRate` (`Algo1CoordinateTrajectory`,
`algo1Coordinate_surrogate_monotone`, `algo1Coordinate_surrogate_tendsto`), but does not guarantee
monotone ascent of `sumRateMerged` when $\bm{\varpi}^{(t)}$ is stale
(`exists_algo1Coordinate_sumRate_decrease`). Updating $\bm{\rho}^{(t+1)}$ via `optAuxRatio`
(equivalently, iterating `optRho` and `optAuxWeight` to stationarity at each iterate, as in
`Algo1Trajectory`) restores monotone ascent and convergence of both `surrogateSumRate` and
`sumRateMerged`.
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2301_00161

/-! ### Explicit Sum-Rate Upper Bound and Algorithm 1 Convergence -/

/-- Explicit finite upper bound on `sumRateMerged net mb` when `0 < net.σvSq`. -/
def sumRateUpperBound {M K N : ℕ} (net : ActiveRISNetwork M K N) : ℝ :=
  ∑ k : Fin K, Real.logb 2
    (1 + (∑ m : Fin M,
      (‖net.h k m‖ + ∑ n : Fin N,
        ‖net.f k n‖ * Real.sqrt (net.pAMax / net.σvSq) * ‖net.G n m‖) *
      Real.sqrt net.pBSMax) ^ 2 / net.σSq)

/-- Definitional unfolding of `sumRateUpperBound`. -/
theorem sumRateUpperBound_def {M K N : ℕ} (net : ActiveRISNetwork M K N) :
    sumRateUpperBound net =
      ∑ k : Fin K, Real.logb 2
        (1 + (∑ m : Fin M,
          (‖net.h k m‖ + ∑ n : Fin N,
            ‖net.f k n‖ * Real.sqrt (net.pAMax / net.σvSq) * ‖net.G n m‖) *
          Real.sqrt net.pBSMax) ^ 2 / net.σSq) := rfl

private lemma norm_entry_le_of_bsPowerUsed {M K : ℕ} {w : Fin K → Fin M → ℂ} {B : ℝ}
    (hw : bsPowerUsed w ≤ B) (k : Fin K) (m : Fin M) : ‖w k m‖ ≤ Real.sqrt B := by
  have h1 : ‖w k m‖ ^ 2 ≤ euclideanNormSq (w k) := by
    rw [euclideanNormSq_def]
    exact Finset.single_le_sum (f := fun r ↦ ‖w k r‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ m)
  have h2 : euclideanNormSq (w k) ≤ bsPowerUsed w := by
    rw [bsPowerUsed_def]
    exact Finset.single_le_sum (f := fun j ↦ euclideanNormSq (w j))
      (fun _ _ ↦ euclideanNormSq_nonneg _) (Finset.mem_univ k)
  exact Real.le_sqrt_of_sq_le (by linarith)

private lemma norm_entry_le_of_risReflectPowerUsed {M K N : ℕ}
    {net : ActiveRISNetwork M K N} {w : Fin K → Fin M → ℂ} {ψ : Fin N → ℂ}
    (hσv : 0 < net.σvSq)
    (hψ : risReflectPowerUsed net w (risBeamformingMatrix ψ) ≤ net.pAMax) (n : Fin N) :
    ‖ψ n‖ ≤ Real.sqrt (net.pAMax / net.σvSq) := by
  rw [risBeamformingMatrix_def, risReflectPowerUsed_diagonal] at hψ
  have h1 : 0 ≤ ∑ k : Fin K, euclideanNormSq (fun r ↦ star (ψ r) * (net.G.mulVec (w k)) r) :=
    Finset.sum_nonneg fun _ _ ↦ euclideanNormSq_nonneg _
  have hmul : (∑ r : Fin N, ‖star (ψ r)‖ ^ 2) * net.σvSq ≤ net.pAMax := by linarith
  have hdiv : ∑ r : Fin N, ‖ψ r‖ ^ 2 ≤ net.pAMax / net.σvSq := by
    simp_rw [norm_star] at hmul; exact (le_div_iff₀ hσv).mpr hmul
  exact Real.le_sqrt_of_sq_le
    ((Finset.single_le_sum (f := fun r ↦ ‖ψ r‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ n)).trans hdiv)

/-- Uniform upper bound `sumRateMerged net mb ≤ sumRateUpperBound net` for feasible `mb`. -/
theorem sumRateMerged_le_of_isFeasibleMerged {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (hσv : 0 < net.σvSq) {mb : MergedRISBeamforming M K N} (hmb : IsFeasibleMerged net mb) :
    sumRateMerged net mb ≤ sumRateUpperBound net := by
  rw [isFeasibleMerged_def] at hmb; rw [sumRateMerged_def, sumRateUpperBound_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hden : net.σSq ≤ userInterferencePlusNoise net mb.w (risBeamformingMatrix mb.ψ) k := by
    rw [userInterferencePlusNoise_def]
    have h1 : 0 ≤ ∑ j ∈ Finset.univ.erase k,
        ‖dotProduct (equivChannelConj net (risBeamformingMatrix mb.ψ) k) (mb.w j)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ risNoiseGainSq net (risBeamformingMatrix mb.ψ) k * net.σvSq :=
      mul_nonneg (risNoiseGainSq_nonneg _ _ _) net.σvSq_nonneg
    linarith
  have hdot_le :
      ‖dotProduct (equivChannelConj net (risBeamformingMatrix mb.ψ) k) (mb.w k)‖ ≤
        ∑ m : Fin M,
          (‖net.h k m‖ + ∑ n : Fin N,
            ‖net.f k n‖ * Real.sqrt (net.pAMax / net.σvSq) * ‖net.G n m‖) *
          Real.sqrt net.pBSMax := by
    rw [dotProduct, risBeamformingMatrix_def]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    rw [equivChannelConj_diagonal, norm_mul]
    have hh : ‖star (net.h k m) +
        ∑ n : Fin N, star (net.f k n) * star (mb.ψ n) * net.G n m‖ ≤
        ‖net.h k m‖ + ∑ n : Fin N,
          ‖net.f k n‖ * Real.sqrt (net.pAMax / net.σvSq) * ‖net.G n m‖ := by
      refine (norm_add_le _ _).trans (add_le_add (by simp)
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)))
      simp only [norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (norm_entry_le_of_risReflectPowerUsed hσv hmb.2 n) (norm_nonneg _)) (norm_nonneg _)
    exact mul_le_mul hh (norm_entry_le_of_bsPowerUsed hmb.1 k m) (norm_nonneg _) (by positivity)
  have hsinr_le :
      userSINR net mb.w (risBeamformingMatrix mb.ψ) k ≤
        (∑ m : Fin M,
          (‖net.h k m‖ + ∑ n : Fin N,
            ‖net.f k n‖ * Real.sqrt (net.pAMax / net.σvSq) * ‖net.G n m‖) *
          Real.sqrt net.pBSMax) ^ 2 / net.σSq := by
    rw [userSINR_def]
    exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hdot_le 2)
      net.σSq_pos hden
  refine Real.logb_le_logb_of_le one_lt_two ?_ (by linarith)
  linarith [userSINR_nonneg net mb.w (risBeamformingMatrix mb.ψ) k]

/-- Closed-form fractional-programming alternating optimization trajectory for Algorithm 1. -/
@[ext]
structure Algo1Trajectory {M K N : ℕ} (net : ActiveRISNetwork M K N) where
  /-- Sequence of BS transmit precoding configurations $\mathbf{w}^{(t)}$. -/
  w : ℕ → Fin K → Fin M → ℂ
  /-- Sequence of vectorized active RIS beamforming vectors $\bm{\psi}^{(t)}$. -/
  ψ : ℕ → Fin N → ℂ
  /-- Sequence of auxiliary SINR variables $\bm{\rho}^{(t)}$. -/
  ρ : ℕ → Fin K → ℝ
  /-- Sequence of auxiliary quadratic-transform weights $\bm{\varpi}^{(t)}$. -/
  ϖ : ℕ → Fin K → ℂ
  /-- Primal feasibility of the initial configuration $(\mathbf{w}^{(0)}, \bm{\psi}^{(0)})$. -/
  init_feasible : IsFeasibleMerged net ⟨w 0, ψ 0⟩
  /-- Domain positivity $\rho_k^{(0)} > -1$ of the initial auxiliary SINR vector. -/
  init_rho : ∀ k : Fin K, -1 < ρ 0 k
  /-- Exact auxiliary SINR ratio update $\bm{\rho}^{(t+1)} = \mathrm{optAuxRatio}$ at step $t$. -/
  ρ_update : ∀ t : ℕ, ρ (t + 1) = optAuxRatio net ⟨w t, ψ t⟩
  /-- Closed-form quadratic-transform weight update $\bm{\varpi}^{(t+1)}$ at step $t$. -/
  ϖ_update : ∀ t : ℕ, ϖ (t + 1) = optAuxWeight net ⟨w t, ψ t⟩ (ρ (t + 1))
  /-- Feasibility of $\mathbf{w}^{(t+1)}$ in QCQP subproblem $\mathcal{P}_2$. -/
  w_feasible : ∀ t : ℕ, IsFeasibleP2 net (ψ t) (w (t + 1))
  /-- Global optimality of $\mathbf{w}^{(t+1)}$ for QCQP subproblem $\mathcal{P}_2$. -/
  w_opt : ∀ t : ℕ, ∀ w' : Fin K → Fin M → ℂ, IsFeasibleP2 net (ψ t) w' →
    precodingQCQPObj net (ψ t) (ρ (t + 1)) (ϖ (t + 1)) w' ≤
      precodingQCQPObj net (ψ t) (ρ (t + 1)) (ϖ (t + 1)) (w (t + 1))
  /-- Feasibility of $\bm{\psi}^{(t+1)}$ in QCQP subproblem $\mathcal{P}_3$. -/
  ψ_feasible : ∀ t : ℕ, IsFeasibleP3 net (w (t + 1)) (ψ (t + 1))
  /-- Global optimality of $\bm{\psi}^{(t+1)}$ for QCQP subproblem $\mathcal{P}_3$. -/
  ψ_opt : ∀ t : ℕ, ∀ ψ' : Fin N → ℂ, IsFeasibleP3 net (w (t + 1)) ψ' →
    risQCQPObj net (w (t + 1)) (ρ (t + 1)) (ϖ (t + 1)) ψ' ≤
      risQCQPObj net (w (t + 1)) (ρ (t + 1)) (ϖ (t + 1)) (ψ (t + 1))

private lemma algo1_rho_gt_neg_one {M K N : ℕ} {net : ActiveRISNetwork M K N}
    (traj : Algo1Trajectory net) (t : ℕ) : ∀ k : Fin K, -1 < traj.ρ t k := by
  cases t with
  | zero => exact traj.init_rho
  | succ t => rw [traj.ρ_update t]; exact optAuxRatio_gt_neg_one net ⟨traj.w t, traj.ψ t⟩

/-- Primal feasibility of every iterate `(traj.w t, traj.ψ t)` along `Algo1Trajectory`. -/
theorem algo1_feasible {M K N : ℕ} {net : ActiveRISNetwork M K N}
    (traj : Algo1Trajectory net) :
    ∀ t : ℕ, IsFeasibleMerged net ⟨traj.w t, traj.ψ t⟩ := fun t ↦ by
  cases t with
  | zero => exact traj.init_feasible
  | succ t => exact (isFeasibleMerged_iff_isFeasibleP3 net _ _).mpr (traj.ψ_feasible t)

private lemma algo1_surrogate_step_le {M K N : ℕ} {net : ActiveRISNetwork M K N}
    (traj : Algo1Trajectory net) (t : ℕ) :
    surrogateSumRate net ⟨traj.w t, traj.ψ t⟩ (traj.ρ (t + 1)) (traj.ϖ (t + 1)) ≤
      surrogateSumRate net ⟨traj.w (t + 1), traj.ψ (t + 1)⟩
        (traj.ρ (t + 1)) (traj.ϖ (t + 1)) := by
  have hw_step :
      surrogateSumRate net ⟨traj.w t, traj.ψ t⟩ (traj.ρ (t + 1)) (traj.ϖ (t + 1)) ≤
        surrogateSumRate net ⟨traj.w (t + 1), traj.ψ t⟩ (traj.ρ (t + 1)) (traj.ϖ (t + 1)) := by
    rw [surrogateSumRate_eq_precodingQCQPObj, surrogateSumRate_eq_precodingQCQPObj]
    exact add_le_add (traj.w_opt t _ ((isFeasibleMerged_iff_isFeasibleP2 net _ _).mp
      (algo1_feasible traj t))) le_rfl
  have hψ_step :
      surrogateSumRate net ⟨traj.w (t + 1), traj.ψ t⟩ (traj.ρ (t + 1)) (traj.ϖ (t + 1)) ≤
        surrogateSumRate net ⟨traj.w (t + 1), traj.ψ (t + 1)⟩
          (traj.ρ (t + 1)) (traj.ϖ (t + 1)) := by
    rw [surrogateSumRate_eq_risQCQPObj, surrogateSumRate_eq_risQCQPObj]
    exact add_le_add (traj.ψ_opt t _ ((isFeasibleMerged_iff_isFeasibleP3 net _ _).mp
      ((isFeasibleMerged_iff_isFeasibleP2 net _ _).mpr (traj.w_feasible t)))) le_rfl
  exact hw_step.trans hψ_step

/-- Monotone ascent of `surrogateSumRate` along `Algo1Trajectory`. -/
theorem algo1_surrogate_monotone {M K N : ℕ} {net : ActiveRISNetwork M K N}
    (traj : Algo1Trajectory net) :
    ∀ t : ℕ,
      surrogateSumRate net ⟨traj.w t, traj.ψ t⟩ (traj.ρ t) (traj.ϖ t) ≤
        surrogateSumRate net ⟨traj.w (t + 1), traj.ψ (t + 1)⟩
          (traj.ρ (t + 1)) (traj.ϖ (t + 1)) := fun t ↦ by
  have h1 := lemma4_surrogateSumRate_le net ⟨traj.w t, traj.ψ t⟩
    (algo1_rho_gt_neg_one traj t) (traj.ϖ t)
  have h2 : Real.log 2 * sumRateMerged net ⟨traj.w t, traj.ψ t⟩ =
      surrogateSumRate net ⟨traj.w t, traj.ψ t⟩ (traj.ρ (t + 1)) (traj.ϖ (t + 1)) := by
    rw [traj.ϖ_update t, traj.ρ_update t]
    exact (lemma4_surrogateSumRate_opt net ⟨traj.w t, traj.ψ t⟩).symm
  exact (h1.trans_eq h2).trans (algo1_surrogate_step_le traj t)

/-- Monotone ascent of `sumRateMerged` along `Algo1Trajectory`. -/
theorem algo1_sumRate_monotone {M K N : ℕ} {net : ActiveRISNetwork M K N}
    (traj : Algo1Trajectory net) :
    ∀ t : ℕ,
      sumRateMerged net ⟨traj.w t, traj.ψ t⟩ ≤
        sumRateMerged net ⟨traj.w (t + 1), traj.ψ (t + 1)⟩ := fun t ↦ by
  have h1 : Real.log 2 * sumRateMerged net ⟨traj.w t, traj.ψ t⟩ =
      surrogateSumRate net ⟨traj.w t, traj.ψ t⟩ (traj.ρ (t + 1)) (traj.ϖ (t + 1)) := by
    rw [traj.ϖ_update t, traj.ρ_update t]
    exact (lemma4_surrogateSumRate_opt net ⟨traj.w t, traj.ψ t⟩).symm
  have h3 := lemma4_surrogateSumRate_le net ⟨traj.w (t + 1), traj.ψ (t + 1)⟩
    (algo1_rho_gt_neg_one traj (t + 1)) (traj.ϖ (t + 1))
  exact le_of_mul_le_mul_left ((h1.trans_le (algo1_surrogate_step_le traj t)).trans h3)
    (Real.log_pos one_lt_two)

/-- Boundedness from above of the sum-rate sequence along `Algo1Trajectory` when `0 < net.σvSq`. -/
theorem sumRateMerged_bddAbove_of_sigmaVSq_pos {M K N : ℕ} {net : ActiveRISNetwork M K N}
    (hσv : 0 < net.σvSq) (traj : Algo1Trajectory net) :
    BddAbove (Set.range fun t : ℕ ↦ sumRateMerged net ⟨traj.w t, traj.ψ t⟩) :=
  ⟨sumRateUpperBound net, by
    rintro _ ⟨t, rfl⟩
    exact sumRateMerged_le_of_isFeasibleMerged net hσv (algo1_feasible traj t)⟩

/-- Monotone convergence of the achievable sum-rate sequence along `Algo1Trajectory`. -/
theorem algo1_sumRate_tendsto {M K N : ℕ} {net : ActiveRISNetwork M K N}
    (hσv : 0 < net.σvSq) (traj : Algo1Trajectory net) :
    ∃ R_lim : ℝ,
      Filter.Tendsto (fun t : ℕ ↦ sumRateMerged net ⟨traj.w t, traj.ψ t⟩)
        Filter.atTop (nhds R_lim) :=
  ⟨⨆ t : ℕ, sumRateMerged net ⟨traj.w t, traj.ψ t⟩,
    tendsto_atTop_ciSup (monotone_nat_of_le_succ (algo1_sumRate_monotone traj))
      (sumRateMerged_bddAbove_of_sigmaVSq_pos hσv traj)⟩

/-- Factor recovery at iteration `t` of `Algo1Trajectory`. -/
theorem algo1_recoverFactors {M K N : ℕ} {net : ActiveRISNetwork M K N}
    (traj : Algo1Trajectory net) (t : ℕ) :
    ∃ bf : ActiveRISBeamforming M K N,
      IsFeasibleOriginal net bf ∧
        sumRate net bf = sumRateMerged net ⟨traj.w t, traj.ψ t⟩ := by
  refine ⟨fromMerged ⟨traj.w t, traj.ψ t⟩, ?_, ?_⟩
  · rw [isFeasibleOriginal_iff_isFeasibleMerged, toMerged_fromMerged]; exact algo1_feasible traj t
  · rw [sumRate_eq_sumRateMerged, toMerged_fromMerged]

private def algo1NextW {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (ψ : Fin N → ℂ) (ρ1 : Fin K → ℝ) (ϖ1 : Fin K → ℂ) :
    Fin K → Fin M → ℂ :=
  if h : 0 ≤ precodingPowerBound net ψ then
    Classical.choose (exists_precodingQCQP_maximizer net ψ ρ1 ϖ1 h)
  else 0

private def algo1NextPsi {M K N : ℕ} (net : ActiveRISNetwork M K N) (hσv : 0 < net.σvSq)
    (ψ : Fin N → ℂ) (ρ1 : Fin K → ℝ) (ϖ1 : Fin K → ℂ) :
    Fin N → ℂ :=
  let w1 := algo1NextW net ψ ρ1 ϖ1
  if h : bsPowerUsed w1 ≤ net.pBSMax then
    Classical.choose (exists_risQCQP_maximizer net w1 ρ1 ϖ1 h hσv)
  else 0

private lemma algo1Next_spec_aux {M K N : ℕ} (net : ActiveRISNetwork M K N) (hσv : 0 < net.σvSq)
    {w : Fin K → Fin M → ℂ} {ψ : Fin N → ℂ} (hfeas : IsFeasibleMerged net ⟨w, ψ⟩)
    (ρ1 : Fin K → ℝ) (ϖ1 : Fin K → ℂ) :
    let w1 := algo1NextW net ψ ρ1 ϖ1
    let ψ1 := algo1NextPsi net hσv ψ ρ1 ϖ1
    IsFeasibleP2 net ψ w1 ∧
      (∀ w', IsFeasibleP2 net ψ w' →
        precodingQCQPObj net ψ ρ1 ϖ1 w' ≤ precodingQCQPObj net ψ ρ1 ϖ1 w1) ∧
      IsFeasibleP3 net w1 ψ1 ∧
      (∀ ψ', IsFeasibleP3 net w1 ψ' →
        risQCQPObj net w1 ρ1 ϖ1 ψ' ≤ risQCQPObj net w1 ρ1 ϖ1 ψ1) ∧
      IsFeasibleMerged net ⟨w1, ψ1⟩ := by
  dsimp only
  have hP2 := (isFeasibleMerged_iff_isFeasibleP2 net ψ w).mp hfeas
  have hquad_nn : 0 ≤ (star (stackPrecoding w) ⬝ᵥ
      (precodingConstraintMat net ψ).mulVec (stackPrecoding w)).re :=
    (Complex.nonneg_iff.mp ((posSemidef_precodingConstraintMat net ψ).dotProduct_mulVec_nonneg
      (stackPrecoding w))).1
  have hbound : 0 ≤ precodingPowerBound net ψ := by linarith [hP2.2]
  have hw1_eq : algo1NextW net ψ ρ1 ϖ1 =
      Classical.choose (exists_precodingQCQP_maximizer net ψ ρ1 ϖ1 hbound) := by
    simp only [algo1NextW, hbound, ↓reduceDIte]
  have hw1_spec := Classical.choose_spec (exists_precodingQCQP_maximizer net ψ ρ1 ϖ1 hbound)
  have hw1_P2 : IsFeasibleP2 net ψ (algo1NextW net ψ ρ1 ϖ1) := hw1_eq ▸ hw1_spec.1
  have hw1_bs : bsPowerUsed (algo1NextW net ψ ρ1 ϖ1) ≤ net.pBSMax := by
    rw [bsPowerUsed_eq_stackPrecoding]; exact hw1_P2.1
  have hψ1_eq : algo1NextPsi net hσv ψ ρ1 ϖ1 =
      Classical.choose (exists_risQCQP_maximizer net
        (algo1NextW net ψ ρ1 ϖ1) ρ1 ϖ1 hw1_bs hσv) := by
    simp only [algo1NextPsi, hw1_bs, ↓reduceDIte]
  have hψ1_spec := Classical.choose_spec
    (exists_risQCQP_maximizer net (algo1NextW net ψ ρ1 ϖ1) ρ1 ϖ1 hw1_bs hσv)
  have hψ1_P3 : IsFeasibleP3 net (algo1NextW net ψ ρ1 ϖ1)
      (algo1NextPsi net hσv ψ ρ1 ϖ1) := hψ1_eq ▸ hψ1_spec.1
  refine ⟨hw1_P2, fun w' hw' ↦ hw1_eq ▸ hw1_spec.2 w' hw', hψ1_P3,
    fun ψ' hψ' ↦ hψ1_eq ▸ hψ1_spec.2 ψ' hψ',
    (isFeasibleMerged_iff_isFeasibleP3 net _ _).mpr hψ1_P3⟩

/-- Existence of an `Algo1Trajectory` starting from any feasible initial configuration. -/
theorem exists_algo1Trajectory {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (hσv : 0 < net.σvSq) (w₀ : Fin K → Fin M → ℂ) (ψ₀ : Fin N → ℂ)
    (hinit : IsFeasibleMerged net ⟨w₀, ψ₀⟩) :
    ∃ traj : Algo1Trajectory net, traj.w 0 = w₀ ∧ traj.ψ 0 = ψ₀ := by
  let step : ((Fin K → Fin M → ℂ) × (Fin N → ℂ) × (Fin K → ℝ) × (Fin K → ℂ)) →
      ((Fin K → Fin M → ℂ) × (Fin N → ℂ) × (Fin K → ℝ) × (Fin K → ℂ)) :=
    fun st ↦
      let ρ1 := optAuxRatio net ⟨st.1, st.2.1⟩
      let ϖ1 := optAuxWeight net ⟨st.1, st.2.1⟩ ρ1
      (algo1NextW net st.2.1 ρ1 ϖ1, algo1NextPsi net hσv st.2.1 ρ1 ϖ1, ρ1, ϖ1)
  let ρ0 := optAuxRatio net ⟨w₀, ψ₀⟩
  let seq : ℕ → (Fin K → Fin M → ℂ) × (Fin N → ℂ) × (Fin K → ℝ) × (Fin K → ℂ) :=
    fun t ↦ step^[t] (w₀, ψ₀, ρ0, optAuxWeight net ⟨w₀, ψ₀⟩ ρ0)
  have hfeas : ∀ t : ℕ, IsFeasibleMerged net ⟨(seq t).1, (seq t).2.1⟩ := fun t ↦ by
    induction t with
    | zero => exact hinit
    | succ t ih =>
        rw [show seq (t + 1) = step (seq t) from Function.iterate_succ_apply' step t _]
        exact (algo1Next_spec_aux net hσv ih _ _).2.2.2.2
  have hstep_eq : ∀ t : ℕ,
      (seq (t + 1)).2.2.1 = optAuxRatio net ⟨(seq t).1, (seq t).2.1⟩ ∧
      (seq (t + 1)).2.2.2 =
        optAuxWeight net ⟨(seq t).1, (seq t).2.1⟩ (seq (t + 1)).2.2.1 ∧
      (seq (t + 1)).1 =
        algo1NextW net (seq t).2.1 (seq (t + 1)).2.2.1 (seq (t + 1)).2.2.2 ∧
      (seq (t + 1)).2.1 =
        algo1NextPsi net hσv (seq t).2.1
          (seq (t + 1)).2.2.1 (seq (t + 1)).2.2.2 := fun t ↦ by
    have hs := Function.iterate_succ_apply' step t (w₀, ψ₀, ρ0, optAuxWeight net ⟨w₀, ψ₀⟩ ρ0)
    have h3 : (seq (t + 1)).2.2.1 = optAuxRatio net ⟨(seq t).1, (seq t).2.1⟩ :=
      congrArg (fun p ↦ p.2.2.1) hs
    have h4 : (seq (t + 1)).2.2.2 =
        optAuxWeight net ⟨(seq t).1, (seq t).2.1⟩ (seq (t + 1)).2.2.1 := by
      rw [h3]; exact congrArg (fun p ↦ p.2.2.2) hs
    have h1 : (seq (t + 1)).1 =
        algo1NextW net (seq t).2.1 (seq (t + 1)).2.2.1 (seq (t + 1)).2.2.2 := by
      rw [h4, h3]; exact congrArg Prod.fst hs
    have h2 : (seq (t + 1)).2.1 =
        algo1NextPsi net hσv (seq t).2.1
          (seq (t + 1)).2.2.1 (seq (t + 1)).2.2.2 := by
      rw [h4, h3]; exact congrArg (fun p ↦ p.2.1) hs
    exact ⟨h3, h4, h1, h2⟩
  refine ⟨{
    w := fun t ↦ (seq t).1, ψ := fun t ↦ (seq t).2.1
    ρ := fun t ↦ (seq t).2.2.1, ϖ := fun t ↦ (seq t).2.2.2
    init_feasible := hinit, init_rho := optAuxRatio_gt_neg_one net ⟨w₀, ψ₀⟩
    ρ_update := fun t ↦ (hstep_eq t).1, ϖ_update := fun t ↦ (hstep_eq t).2.1
    w_feasible := fun t ↦ by
      rw [(hstep_eq t).2.2.1]; exact (algo1Next_spec_aux net hσv (hfeas t) _ _).1
    w_opt := fun t w' hw' ↦ by
      rw [(hstep_eq t).2.2.1]; exact (algo1Next_spec_aux net hσv (hfeas t) _ _).2.1 w' hw'
    ψ_feasible := fun t ↦ by
      rw [(hstep_eq t).2.2.1, (hstep_eq t).2.2.2]
      exact (algo1Next_spec_aux net hσv (hfeas t) _ _).2.2.1
    ψ_opt := fun t ψ' hψ' ↦ by
      rw [(hstep_eq t).2.2.1] at hψ' ⊢
      rw [(hstep_eq t).2.2.2]
      exact (algo1Next_spec_aux net hσv (hfeas t) _ _).2.2.2.1 ψ' hψ'
  }, rfl, rfl⟩

/-- Non-vacuity witness: existence and monotone sum-rate convergence of an `Algo1Trajectory`
initialized at `benchmarkBeamforming` on `benchmarkNetwork`. -/
theorem exists_benchmark_algo1Trajectory :
    ∃ traj : Algo1Trajectory benchmarkNetwork,
      traj.w 0 = benchmarkBeamforming.toMerged.w ∧
        traj.ψ 0 = benchmarkBeamforming.toMerged.ψ ∧
        ∃ R_lim : ℝ,
          Filter.Tendsto (fun t : ℕ ↦ sumRateMerged benchmarkNetwork ⟨traj.w t, traj.ψ t⟩)
            Filter.atTop (nhds R_lim) := by
  have hσv : 0 < benchmarkNetwork.σvSq := by rw [benchmarkNetwork_σvSq]; norm_num
  have hinit : IsFeasibleMerged benchmarkNetwork benchmarkBeamforming.toMerged :=
    (isFeasibleOriginal_iff_isFeasibleMerged benchmarkNetwork benchmarkBeamforming).mp
      isFeasibleOriginal_benchmarkBeamforming
  obtain ⟨traj, hw0, hψ0⟩ := exists_algo1Trajectory benchmarkNetwork hσv
    benchmarkBeamforming.toMerged.w benchmarkBeamforming.toMerged.ψ hinit
  exact ⟨traj, hw0, hψ0, algo1_sumRate_tendsto hσv traj⟩

/-! ### Four-Block Coordinate Ascent Trajectory (`optRho`) and Sum-Rate Non-Monotonicity -/

/-- Four-block coordinate ascent trajectory corresponding to updating $\bm{\rho}^{(t+1)}$ via
a single step of `optRho` with $\bm{\varpi}^{(t)}$ held fixed. -/
@[ext]
structure Algo1CoordinateTrajectory {M K N : ℕ} (net : ActiveRISNetwork M K N) where
  /-- Sequence of BS transmit precoding configurations $\mathbf{w}^{(t)}$. -/
  w : ℕ → Fin K → Fin M → ℂ
  /-- Sequence of vectorized active RIS beamforming vectors $\bm{\psi}^{(t)}$. -/
  ψ : ℕ → Fin N → ℂ
  /-- Sequence of auxiliary SINR variables $\bm{\rho}^{(t)}$. -/
  ρ : ℕ → Fin K → ℝ
  /-- Sequence of auxiliary quadratic-transform weights $\bm{\varpi}^{(t)}$. -/
  ϖ : ℕ → Fin K → ℂ
  /-- Primal feasibility of the initial configuration $(\mathbf{w}^{(0)}, \bm{\psi}^{(0)})$. -/
  init_feasible : IsFeasibleMerged net ⟨w 0, ψ 0⟩
  /-- Domain positivity $\rho_k^{(0)} > -1$ of the initial auxiliary SINR vector. -/
  init_rho : ∀ k : Fin K, -1 < ρ 0 k
  /-- Single-step `optRho` update $\bm{\rho}^{(t+1)} = \mathrm{optRho}(\bm{\varpi}^{(t)})$. -/
  ρ_update : ∀ t : ℕ, ρ (t + 1) = optRho net ⟨w t, ψ t⟩ (ϖ t)
  /-- Closed-form quadratic-transform weight update $\bm{\varpi}^{(t+1)}$ at step $t$. -/
  ϖ_update : ∀ t : ℕ, ϖ (t + 1) = optAuxWeight net ⟨w t, ψ t⟩ (ρ (t + 1))
  /-- Feasibility of $\mathbf{w}^{(t+1)}$ in QCQP subproblem $\mathcal{P}_2$. -/
  w_feasible : ∀ t : ℕ, IsFeasibleP2 net (ψ t) (w (t + 1))
  /-- Global optimality of $\mathbf{w}^{(t+1)}$ for QCQP subproblem $\mathcal{P}_2$. -/
  w_opt : ∀ t : ℕ, ∀ w' : Fin K → Fin M → ℂ, IsFeasibleP2 net (ψ t) w' →
    precodingQCQPObj net (ψ t) (ρ (t + 1)) (ϖ (t + 1)) w' ≤
      precodingQCQPObj net (ψ t) (ρ (t + 1)) (ϖ (t + 1)) (w (t + 1))
  /-- Feasibility of $\bm{\psi}^{(t+1)}$ in QCQP subproblem $\mathcal{P}_3$. -/
  ψ_feasible : ∀ t : ℕ, IsFeasibleP3 net (w (t + 1)) (ψ (t + 1))
  /-- Global optimality of $\bm{\psi}^{(t+1)}$ for QCQP subproblem $\mathcal{P}_3$. -/
  ψ_opt : ∀ t : ℕ, ∀ ψ' : Fin N → ℂ, IsFeasibleP3 net (w (t + 1)) ψ' →
    risQCQPObj net (w (t + 1)) (ρ (t + 1)) (ϖ (t + 1)) ψ' ≤
      risQCQPObj net (w (t + 1)) (ρ (t + 1)) (ϖ (t + 1)) (ψ (t + 1))

private lemma algo1Coordinate_rho_gt_neg_one {M K N : ℕ} {net : ActiveRISNetwork M K N}
    (traj : Algo1CoordinateTrajectory net) (t : ℕ) : ∀ k : Fin K, -1 < traj.ρ t k := by
  cases t with
  | zero => exact traj.init_rho
  | succ t => rw [traj.ρ_update t]; exact optRho_gt_neg_one net ⟨traj.w t, traj.ψ t⟩ (traj.ϖ t)

/-- Primal feasibility of every iterate along `Algo1CoordinateTrajectory`. -/
theorem algo1Coordinate_feasible {M K N : ℕ} {net : ActiveRISNetwork M K N}
    (traj : Algo1CoordinateTrajectory net) :
    ∀ t : ℕ, IsFeasibleMerged net ⟨traj.w t, traj.ψ t⟩ := fun t ↦ by
  cases t with
  | zero => exact traj.init_feasible
  | succ t => exact (isFeasibleMerged_iff_isFeasibleP3 net _ _).mpr (traj.ψ_feasible t)

/-- Monotone ascent of `surrogateSumRate` along `Algo1CoordinateTrajectory`. -/
theorem algo1Coordinate_surrogate_monotone {M K N : ℕ} {net : ActiveRISNetwork M K N}
    (traj : Algo1CoordinateTrajectory net) :
    ∀ t : ℕ,
      surrogateSumRate net ⟨traj.w t, traj.ψ t⟩ (traj.ρ t) (traj.ϖ t) ≤
        surrogateSumRate net ⟨traj.w (t + 1), traj.ψ (t + 1)⟩
          (traj.ρ (t + 1)) (traj.ϖ (t + 1)) := fun t ↦ by
  have h1 : surrogateSumRate net ⟨traj.w t, traj.ψ t⟩ (traj.ρ t) (traj.ϖ t) ≤
      surrogateSumRate net ⟨traj.w t, traj.ψ t⟩ (traj.ρ (t + 1)) (traj.ϖ t) := by
    rw [traj.ρ_update t]
    exact surrogateSumRate_le_optRho net _ (algo1Coordinate_rho_gt_neg_one traj t) _
  have h2 : surrogateSumRate net ⟨traj.w t, traj.ψ t⟩ (traj.ρ (t + 1)) (traj.ϖ t) ≤
      surrogateSumRate net ⟨traj.w t, traj.ψ t⟩ (traj.ρ (t + 1)) (traj.ϖ (t + 1)) := by
    rw [traj.ϖ_update t]
    exact surrogateSumRate_le_optVarpi net _ (algo1Coordinate_rho_gt_neg_one traj (t + 1)) _
  have h3 : surrogateSumRate net ⟨traj.w t, traj.ψ t⟩ (traj.ρ (t + 1)) (traj.ϖ (t + 1)) ≤
      surrogateSumRate net ⟨traj.w (t + 1), traj.ψ t⟩ (traj.ρ (t + 1)) (traj.ϖ (t + 1)) := by
    rw [surrogateSumRate_eq_precodingQCQPObj, surrogateSumRate_eq_precodingQCQPObj]
    exact add_le_add (traj.w_opt t _ ((isFeasibleMerged_iff_isFeasibleP2 net _ _).mp
      (algo1Coordinate_feasible traj t))) le_rfl
  have h4 : surrogateSumRate net ⟨traj.w (t + 1), traj.ψ t⟩ (traj.ρ (t + 1)) (traj.ϖ (t + 1)) ≤
      surrogateSumRate net ⟨traj.w (t + 1), traj.ψ (t + 1)⟩
        (traj.ρ (t + 1)) (traj.ϖ (t + 1)) := by
    rw [surrogateSumRate_eq_risQCQPObj, surrogateSumRate_eq_risQCQPObj]
    exact add_le_add (traj.ψ_opt t _ ((isFeasibleMerged_iff_isFeasibleP3 net _ _).mp
      ((isFeasibleMerged_iff_isFeasibleP2 net _ _).mpr (traj.w_feasible t)))) le_rfl
  exact ((h1.trans h2).trans h3).trans h4

/-- Monotone convergence of `surrogateSumRate` along `Algo1CoordinateTrajectory` when
`0 < net.σvSq`. -/
theorem algo1Coordinate_surrogate_tendsto {M K N : ℕ} {net : ActiveRISNetwork M K N}
    (hσv : 0 < net.σvSq) (traj : Algo1CoordinateTrajectory net) :
    ∃ S_lim : ℝ,
      Filter.Tendsto
        (fun t : ℕ ↦ surrogateSumRate net ⟨traj.w t, traj.ψ t⟩ (traj.ρ t) (traj.ϖ t))
        Filter.atTop (nhds S_lim) := by
  refine ⟨⨆ t : ℕ, surrogateSumRate net ⟨traj.w t, traj.ψ t⟩ (traj.ρ t) (traj.ϖ t),
    tendsto_atTop_ciSup (monotone_nat_of_le_succ (algo1Coordinate_surrogate_monotone traj))
      ⟨Real.log 2 * sumRateUpperBound net, ?_⟩⟩
  rintro _ ⟨t, rfl⟩
  exact (lemma4_surrogateSumRate_le net ⟨traj.w t, traj.ψ t⟩
    (algo1Coordinate_rho_gt_neg_one traj t) (traj.ϖ t)).trans
    (mul_le_mul_of_nonneg_left
      (sumRateMerged_le_of_isFeasibleMerged net hσv (algo1Coordinate_feasible traj t))
      (Real.log_pos one_lt_two).le)

/-- Existence of an `Algo1CoordinateTrajectory` starting from any feasible initial configuration
and initial auxiliary variables $(\bm{\rho}_0, \bm{\varpi}_0)$ with $\rho_{0,k} > -1$. -/
theorem exists_algo1CoordinateTrajectory {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (hσv : 0 < net.σvSq) (w₀ : Fin K → Fin M → ℂ) (ψ₀ : Fin N → ℂ)
    (ρ₀ : Fin K → ℝ) (ϖ₀ : Fin K → ℂ)
    (hinit : IsFeasibleMerged net ⟨w₀, ψ₀⟩) (hρ₀ : ∀ k : Fin K, -1 < ρ₀ k) :
    ∃ traj : Algo1CoordinateTrajectory net,
      traj.w 0 = w₀ ∧ traj.ψ 0 = ψ₀ ∧ traj.ρ 0 = ρ₀ ∧ traj.ϖ 0 = ϖ₀ := by
  let step : ((Fin K → Fin M → ℂ) × (Fin N → ℂ) × (Fin K → ℝ) × (Fin K → ℂ)) →
      ((Fin K → Fin M → ℂ) × (Fin N → ℂ) × (Fin K → ℝ) × (Fin K → ℂ)) :=
    fun st ↦
      let ρ1 := optRho net ⟨st.1, st.2.1⟩ st.2.2.2
      let ϖ1 := optAuxWeight net ⟨st.1, st.2.1⟩ ρ1
      (algo1NextW net st.2.1 ρ1 ϖ1, algo1NextPsi net hσv st.2.1 ρ1 ϖ1, ρ1, ϖ1)
  let seq : ℕ → (Fin K → Fin M → ℂ) × (Fin N → ℂ) × (Fin K → ℝ) × (Fin K → ℂ) :=
    fun t ↦ step^[t] (w₀, ψ₀, ρ₀, ϖ₀)
  have hfeas : ∀ t : ℕ, IsFeasibleMerged net ⟨(seq t).1, (seq t).2.1⟩ := fun t ↦ by
    induction t with
    | zero => exact hinit
    | succ t ih =>
        rw [show seq (t + 1) = step (seq t) from Function.iterate_succ_apply' step t _]
        exact (algo1Next_spec_aux net hσv ih _ _).2.2.2.2
  have hstep_eq : ∀ t : ℕ,
      (seq (t + 1)).2.2.1 = optRho net ⟨(seq t).1, (seq t).2.1⟩ (seq t).2.2.2 ∧
      (seq (t + 1)).2.2.2 =
        optAuxWeight net ⟨(seq t).1, (seq t).2.1⟩ (seq (t + 1)).2.2.1 ∧
      (seq (t + 1)).1 =
        algo1NextW net (seq t).2.1 (seq (t + 1)).2.2.1 (seq (t + 1)).2.2.2 ∧
      (seq (t + 1)).2.1 =
        algo1NextPsi net hσv (seq t).2.1
          (seq (t + 1)).2.2.1 (seq (t + 1)).2.2.2 := fun t ↦ by
    have hs := Function.iterate_succ_apply' step t (w₀, ψ₀, ρ₀, ϖ₀)
    have h3 : (seq (t + 1)).2.2.1 = optRho net ⟨(seq t).1, (seq t).2.1⟩ (seq t).2.2.2 :=
      congrArg (fun p ↦ p.2.2.1) hs
    have h4 : (seq (t + 1)).2.2.2 =
        optAuxWeight net ⟨(seq t).1, (seq t).2.1⟩ (seq (t + 1)).2.2.1 := by
      rw [h3]; exact congrArg (fun p ↦ p.2.2.2) hs
    have h1 : (seq (t + 1)).1 =
        algo1NextW net (seq t).2.1 (seq (t + 1)).2.2.1 (seq (t + 1)).2.2.2 := by
      rw [h4, h3]; exact congrArg Prod.fst hs
    have h2 : (seq (t + 1)).2.1 =
        algo1NextPsi net hσv (seq t).2.1
          (seq (t + 1)).2.2.1 (seq (t + 1)).2.2.2 := by
      rw [h4, h3]; exact congrArg (fun p ↦ p.2.1) hs
    exact ⟨h3, h4, h1, h2⟩
  refine ⟨{
    w := fun t ↦ (seq t).1, ψ := fun t ↦ (seq t).2.1
    ρ := fun t ↦ (seq t).2.2.1, ϖ := fun t ↦ (seq t).2.2.2
    init_feasible := hinit, init_rho := hρ₀
    ρ_update := fun t ↦ (hstep_eq t).1, ϖ_update := fun t ↦ (hstep_eq t).2.1
    w_feasible := fun t ↦ by
      rw [(hstep_eq t).2.2.1]; exact (algo1Next_spec_aux net hσv (hfeas t) _ _).1
    w_opt := fun t w' hw' ↦ by
      rw [(hstep_eq t).2.2.1]; exact (algo1Next_spec_aux net hσv (hfeas t) _ _).2.1 w' hw'
    ψ_feasible := fun t ↦ by
      rw [(hstep_eq t).2.2.1, (hstep_eq t).2.2.2]
      exact (algo1Next_spec_aux net hσv (hfeas t) _ _).2.2.1
    ψ_opt := fun t ψ' hψ' ↦ by
      rw [(hstep_eq t).2.2.1] at hψ' ⊢
      rw [(hstep_eq t).2.2.2]
      exact (algo1Next_spec_aux net hσv (hfeas t) _ _).2.2.2.1 ψ' hψ'
  }, rfl, rfl, rfl, rfl⟩

/-! ### Non-Degenerate Rational Counterexample for Stale-Weight `optRho` Sum-Rate Decrease -/

private lemma concaveQuad_le_of_mulVec_eq {ι : Type*} [Fintype ι]
    {Q : Matrix ι ι ℂ} (hQ : Q.PosSemidef) {c x₀ : ι → ℂ} (hc : Q.mulVec x₀ = c) (x : ι → ℂ) :
    (2 * (star c ⬝ᵥ x) - star x ⬝ᵥ Q.mulVec x).re ≤
      (2 * (star c ⬝ᵥ x₀) - star x₀ ⬝ᵥ Q.mulVec x₀).re := by
  have hnn : 0 ≤ (star (x - x₀) ⬝ᵥ Q.mulVec (x - x₀)).re :=
    (Complex.nonneg_iff.mp (hQ.dotProduct_mulVec_nonneg (x - x₀))).1
  have hexp : star (x - x₀) ⬝ᵥ Q.mulVec (x - x₀) =
      star x ⬝ᵥ Q.mulVec x - star x ⬝ᵥ c - star x₀ ⬝ᵥ Q.mulVec x + star x₀ ⬝ᵥ c := by
    rw [Matrix.mulVec_sub, hc, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
    ring
  have hcx : star x₀ ⬝ᵥ Q.mulVec x = star c ⬝ᵥ x := by
    rw [← hc]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hij : star (Q j i) = Q i j := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hQ.isHermitian i) j
    rw [hij]
    ring
  have hxc_re : ∀ y : ι → ℂ, (star y ⬝ᵥ c).re = (star c ⬝ᵥ y).re := fun y ↦ by
    have hconj : star (star c ⬝ᵥ y) = star y ⬝ᵥ c := by simp [dotProduct, mul_comm]
    rw [← hconj, Complex.star_def, Complex.conj_re]
  have hre2 : ∀ z : ℂ, (2 * z).re = 2 * z.re := fun z ↦ by simp [Complex.mul_re]
  rw [hexp, hcx] at hnn
  simp only [Complex.add_re, Complex.sub_re, hxc_re] at hnn
  rw [hc, Complex.sub_re, Complex.sub_re, hre2, hre2, hxc_re x₀]
  linarith

private lemma kronecker_one_mulVec_stackPrecoding {K M : ℕ}
    (B : Matrix (Fin M) (Fin M) ℂ) (w : Fin K → Fin M → ℂ) (k : Fin K) (m : Fin M) :
    ((Matrix.kronecker (1 : Matrix (Fin K) (Fin K) ℂ) B).mulVec (stackPrecoding w)) (k, m) =
      (B.mulVec (w k)) m := by
  change ((Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin K) (Fin K) ℂ) B).mulVec
    (stackPrecoding w)) (k, m) = _
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, stackPrecoding_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro k' _ hk'; simp [hk'.symm]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private def staleCounterNet : ActiveRISNetwork 2 2 2 where
  G := fun _ _ ↦ 1 / 2
  h := fun k _ ↦ if k = 0 then 1 else 1 / 4
  f := fun k _ ↦ if k = 0 then 1 / 2 else 1 / 4
  σvSq := 1
  σSq := 4
  pBSMax := 10
  pAMax := 50
  σvSq_nonneg := by norm_num
  σSq_pos := by norm_num
  pBSMax_nonneg := by norm_num
  pAMax_nonneg := by norm_num

private lemma staleCounterNet_equivChannelConj_zero (r : ℝ) (m : Fin 2) :
    equivChannelConj staleCounterNet (risBeamformingMatrix (fun _ ↦ (r : ℂ))) 0 m =
      ((1 + r / 2 : ℝ) : ℂ) := by
  rw [risBeamformingMatrix_def, equivChannelConj_diagonal, Fin.sum_univ_two]
  have hG0 : staleCounterNet.G 0 m = 1 / 2 := rfl
  have hG1 : staleCounterNet.G 1 m = 1 / 2 := rfl
  have hh : staleCounterNet.h 0 m = 1 := rfl
  have hf0 : staleCounterNet.f 0 0 = 1 / 2 := rfl
  have hf1 : staleCounterNet.f 0 1 = 1 / 2 := rfl
  rw [hG0, hG1, hh, hf0, hf1]
  have hs1 : star (1 : ℂ) = 1 := by norm_num
  have hs2 : star (1 / 2 : ℂ) = 1 / 2 := by norm_num
  have hsr : star (r : ℂ) = (r : ℂ) := by simp
  rw [hs1, hs2, hsr]
  push_cast; ring

private lemma staleCounterNet_equivChannelConj_one (r : ℝ) (m : Fin 2) :
    equivChannelConj staleCounterNet (risBeamformingMatrix (fun _ ↦ (r : ℂ))) 1 m =
      ((1 / 4 + r / 4 : ℝ) : ℂ) := by
  rw [risBeamformingMatrix_def, equivChannelConj_diagonal, Fin.sum_univ_two]
  have hG0 : staleCounterNet.G 0 m = 1 / 2 := rfl
  have hG1 : staleCounterNet.G 1 m = 1 / 2 := rfl
  have hh : staleCounterNet.h 1 m = 1 / 4 := rfl
  have hf0 : staleCounterNet.f 1 0 = 1 / 4 := rfl
  have hf1 : staleCounterNet.f 1 1 = 1 / 4 := rfl
  rw [hG0, hG1, hh, hf0, hf1]
  have hs4 : star (1 / 4 : ℂ) = 1 / 4 := by norm_num
  have hsr : star (r : ℂ) = (r : ℂ) := by simp
  rw [hs4, hsr]
  push_cast; ring

private lemma staleCounterNet_equivChannel_zero (r : ℝ) (m : Fin 2) :
    equivChannel staleCounterNet (risBeamformingMatrix (fun _ ↦ (r : ℂ))) 0 m =
      ((1 + r / 2 : ℝ) : ℂ) := by
  rw [equivChannel_apply, staleCounterNet_equivChannelConj_zero]; simp

private lemma staleCounterNet_equivChannel_one (r : ℝ) (m : Fin 2) :
    equivChannel staleCounterNet (risBeamformingMatrix (fun _ ↦ (r : ℂ))) 1 m =
      ((1 / 4 + r / 4 : ℝ) : ℂ) := by
  rw [equivChannel_apply, staleCounterNet_equivChannelConj_one]; simp

private lemma staleCounterNet_risNoiseGainSq_zero (r : ℝ) :
    risNoiseGainSq staleCounterNet (risBeamformingMatrix (fun _ ↦ (r : ℂ))) 0 =
      r ^ 2 / 2 := by
  rw [risBeamformingMatrix_def, risNoiseGainSq_diagonal, Fin.sum_univ_two]
  have hr : ‖star (r : ℂ)‖ ^ 2 = r ^ 2 := by
    rw [norm_star, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hf0 : ‖staleCounterNet.f 0 0‖ ^ 2 = 1 / 4 := by
    rw [← Complex.normSq_eq_norm_sq]; change Complex.normSq (1 / 2) = 1 / 4; norm_num
  have hf1 : ‖staleCounterNet.f 0 1‖ ^ 2 = 1 / 4 := by
    rw [← Complex.normSq_eq_norm_sq]; change Complex.normSq (1 / 2) = 1 / 4; norm_num
  rw [hf0, hf1, hr]; ring

private lemma staleCounterNet_risNoiseGainSq_one (r : ℝ) :
    risNoiseGainSq staleCounterNet (risBeamformingMatrix (fun _ ↦ (r : ℂ))) 1 =
      r ^ 2 / 8 := by
  rw [risBeamformingMatrix_def, risNoiseGainSq_diagonal, Fin.sum_univ_two]
  have hr : ‖star (r : ℂ)‖ ^ 2 = r ^ 2 := by
    rw [norm_star, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hf0 : ‖staleCounterNet.f 1 0‖ ^ 2 = 1 / 16 := by
    rw [← Complex.normSq_eq_norm_sq]; change Complex.normSq (1 / 4) = 1 / 16; norm_num
  have hf1 : ‖staleCounterNet.f 1 1‖ ^ 2 = 1 / 16 := by
    rw [← Complex.normSq_eq_norm_sq]; change Complex.normSq (1 / 4) = 1 / 16; norm_num
  rw [hf0, hf1, hr]; ring

private def staleW0 : Fin 2 → Fin 2 → ℂ :=
  fun k _ ↦ if k = 0 then 1 else 1 / 2

private def staleW1 : Fin 2 → Fin 2 → ℂ :=
  fun _ _ ↦ 13 / 10

private def stalePsi0 : Fin 2 → ℂ :=
  fun _ ↦ ((2 : ℝ) : ℂ)

private def stalePsi1 : Fin 2 → ℂ :=
  fun _ ↦ ((793 / 388 : ℝ) : ℂ)

private def staleRho0 : Fin 2 → ℝ := 0

private def staleVarpi0 : Fin 2 → ℂ :=
  fun k ↦ if k = 0 then 0 else 2

private def staleRho1 : Fin 2 → ℝ :=
  fun k ↦ if k = 0 then 0 else 3

private def staleVarpi1 : Fin 2 → ℂ :=
  fun k ↦ if k = 0 then 2 / 13 else 8 / 39

private lemma stale_optRho_eq :
    optRho staleCounterNet ⟨staleW0, stalePsi0⟩ staleVarpi0 = staleRho1 := by
  have hpsi0 : stalePsi0 = fun _ ↦ ((2 : ℝ) : ℂ) := rfl
  ext k
  rw [optRho_apply, Optimization.optDualAuxVar_def, dotProduct, Fin.sum_univ_two, hpsi0]
  fin_cases k
  · dsimp only [Fin.zero_eta, Fin.isValue]
    rw [staleCounterNet_equivChannelConj_zero, staleCounterNet_equivChannelConj_zero]
    have hv : staleVarpi0 0 = 0 := rfl
    have hr : staleRho1 0 = 0 := rfl
    rw [hv, hr]; norm_num
  · dsimp only [Fin.mk_one, Fin.isValue]
    rw [staleCounterNet_equivChannelConj_one, staleCounterNet_equivChannelConj_one]
    have hv : staleVarpi0 1 = 2 := rfl
    have hw0 : staleW0 1 0 = 1 / 2 := rfl
    have hw1 : staleW0 1 1 = 1 / 2 := rfl
    have hr : staleRho1 1 = 3 := rfl
    rw [hv, hw0, hw1, hr]
    have hre : (star (2 : ℂ) *
        ((((1 / 4 + 2 / 4 : ℝ) : ℂ)) * (1 / 2) + (((1 / 4 + 2 / 4 : ℝ) : ℂ)) * (1 / 2))).re =
        3 / 2 := by
      push_cast; norm_num
    rw [hre, show (3 / 2 : ℝ) ^ 2 + 4 = (5 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num

private lemma stale_optAuxWeight_eq :
    optAuxWeight staleCounterNet ⟨staleW0, stalePsi0⟩ staleRho1 = staleVarpi1 := by
  have hpsi0 : stalePsi0 = fun _ ↦ ((2 : ℝ) : ℂ) := rfl
  have hσv : staleCounterNet.σvSq = 1 := rfl
  have hσ : staleCounterNet.σSq = 4 := rfl
  ext k
  rw [optAuxWeight_apply, Optimization.optQuadWeight_def, userInterferencePlusNoise_def,
    dotProduct, Fin.sum_univ_two, hpsi0, hσv, hσ]
  fin_cases k
  · dsimp only [Fin.zero_eta, Fin.isValue]
    have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by ext j; fin_cases j <;> simp
    rw [herase, Finset.sum_singleton, dotProduct, Fin.sum_univ_two,
      staleCounterNet_risNoiseGainSq_zero, staleCounterNet_equivChannelConj_zero,
      staleCounterNet_equivChannelConj_zero]
    have hr : staleRho1 0 = 0 := rfl
    have hv : staleVarpi1 0 = 2 / 13 := rfl
    have hw00 : staleW0 0 0 = 1 := rfl
    have hw01 : staleW0 0 1 = 1 := rfl
    have hw10 : staleW0 1 0 = 1 / 2 := rfl
    have hw11 : staleW0 1 1 = 1 / 2 := rfl
    rw [hr, hv, hw00, hw01, hw10, hw11]
    have hn1 : ‖(((1 + 2 / 2 : ℝ) : ℂ)) * 1 + (((1 + 2 / 2 : ℝ) : ℂ)) * 1‖ ^ 2 = (16 : ℝ) := by
      rw [← Complex.normSq_eq_norm_sq]; push_cast; norm_num
    have hn2 : ‖(((1 + 2 / 2 : ℝ) : ℂ)) * (1 / 2) + (((1 + 2 / 2 : ℝ) : ℂ)) * (1 / 2)‖ ^ 2 =
        (4 : ℝ) := by
      rw [← Complex.normSq_eq_norm_sq]; push_cast; norm_num
    rw [hn1, hn2]; push_cast; norm_num
  · dsimp only [Fin.mk_one, Fin.isValue]
    have herase : (Finset.univ.erase (1 : Fin 2)) = {0} := by ext j; fin_cases j <;> simp
    rw [herase, Finset.sum_singleton, dotProduct, Fin.sum_univ_two,
      staleCounterNet_risNoiseGainSq_one, staleCounterNet_equivChannelConj_one,
      staleCounterNet_equivChannelConj_one]
    have hr : staleRho1 1 = 3 := rfl
    have hv : staleVarpi1 1 = 8 / 39 := rfl
    have hw00 : staleW0 0 0 = 1 := rfl
    have hw01 : staleW0 0 1 = 1 := rfl
    have hw10 : staleW0 1 0 = 1 / 2 := rfl
    have hw11 : staleW0 1 1 = 1 / 2 := rfl
    rw [hr, hv, hw00, hw01, hw10, hw11]
    have hsqrt : Real.sqrt (1 + 3) = 2 := by
      rw [show (1 + 3 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hn1 : ‖(((1 / 4 + 2 / 4 : ℝ) : ℂ)) * (1 / 2) +
        (((1 / 4 + 2 / 4 : ℝ) : ℂ)) * (1 / 2)‖ ^ 2 = (9 / 16 : ℝ) := by
      rw [← Complex.normSq_eq_norm_sq]; push_cast; norm_num
    have hn2 : ‖(((1 / 4 + 2 / 4 : ℝ) : ℂ)) * 1 + (((1 / 4 + 2 / 4 : ℝ) : ℂ)) * 1‖ ^ 2 =
        (9 / 4 : ℝ) := by
      rw [← Complex.normSq_eq_norm_sq]; push_cast; norm_num
    rw [hsqrt, hn1, hn2]; push_cast; norm_num

private lemma stale_risReflectPowerUsed_const (w : Fin 2 → Fin 2 → ℂ) (r : ℝ) :
    risReflectPowerUsed staleCounterNet w (risBeamformingMatrix (fun _ ↦ (r : ℂ))) =
      r ^ 2 * (‖w 0 0 + w 0 1‖ ^ 2 / 2 + ‖w 1 0 + w 1 1‖ ^ 2 / 2 + 2) := by
  rw [risBeamformingMatrix_def, risReflectPowerUsed_diagonal, Fin.sum_univ_two,
    euclideanNormSq_def, euclideanNormSq_def, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  have hσv : staleCounterNet.σvSq = 1 := rfl
  have hr : ‖star (r : ℂ)‖ ^ 2 = r ^ 2 := by
    rw [norm_star, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hG : ∀ (k n : Fin 2),
      (staleCounterNet.G.mulVec (w k)) n = (w k 0 + w k 1) / 2 := fun k n ↦ by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h0 : staleCounterNet.G n 0 = 1 / 2 := rfl
    have h1 : staleCounterNet.G n 1 = 1 / 2 := rfl
    rw [h0, h1]; ring
  have hterm : ∀ (k n : Fin 2),
      ‖star (r : ℂ) * (staleCounterNet.G.mulVec (w k)) n‖ ^ 2 =
        r ^ 2 * (‖w k 0 + w k 1‖ ^ 2 / 4) := fun k n ↦ by
    rw [hG, norm_mul, mul_pow, hr, norm_div, div_pow]
    norm_num
  rw [hσv, hterm, hterm, hterm, hterm, hr]
  ring

private lemma stale_w0_feasible :
    IsFeasibleMerged staleCounterNet ⟨staleW0, stalePsi0⟩ := by
  have hpsi0 : stalePsi0 = fun _ ↦ ((2 : ℝ) : ℂ) := rfl
  rw [isFeasibleMerged_def, bsPowerUsed_def, Fin.sum_univ_two, euclideanNormSq_def,
    euclideanNormSq_def, Fin.sum_univ_two, Fin.sum_univ_two, hpsi0,
    stale_risReflectPowerUsed_const]
  have hpBS : staleCounterNet.pBSMax = 10 := rfl
  have hpA : staleCounterNet.pAMax = 50 := rfl
  have hw00 : ‖staleW0 0 0‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]; change Complex.normSq 1 = 1; norm_num
  have hw01 : ‖staleW0 0 1‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]; change Complex.normSq 1 = 1; norm_num
  have hw10 : ‖staleW0 1 0‖ ^ 2 = 1 / 4 := by
    rw [← Complex.normSq_eq_norm_sq]; change Complex.normSq (1 / 2) = 1 / 4; norm_num
  have hw11 : ‖staleW0 1 1‖ ^ 2 = 1 / 4 := by
    rw [← Complex.normSq_eq_norm_sq]; change Complex.normSq (1 / 2) = 1 / 4; norm_num
  have hs0 : ‖staleW0 0 0 + staleW0 0 1‖ ^ 2 = 4 := by
    rw [← Complex.normSq_eq_norm_sq]; change Complex.normSq (1 + 1) = 4; norm_num
  have hs1 : ‖staleW0 1 0 + staleW0 1 1‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]; change Complex.normSq (1 / 2 + 1 / 2) = 1; norm_num
  rw [hpBS, hpA, hw00, hw01, hw10, hw11, hs0, hs1]
  norm_num

private lemma stale_w1_psi0_feasible :
    IsFeasibleMerged staleCounterNet ⟨staleW1, stalePsi0⟩ := by
  have hpsi0 : stalePsi0 = fun _ ↦ ((2 : ℝ) : ℂ) := rfl
  rw [isFeasibleMerged_def, bsPowerUsed_def, Fin.sum_univ_two, euclideanNormSq_def,
    euclideanNormSq_def, Fin.sum_univ_two, Fin.sum_univ_two, hpsi0,
    stale_risReflectPowerUsed_const]
  have hpBS : staleCounterNet.pBSMax = 10 := rfl
  have hpA : staleCounterNet.pAMax = 50 := rfl
  have hw : ∀ (k m : Fin 2), ‖staleW1 k m‖ ^ 2 = 169 / 100 := fun k m ↦ by
    rw [← Complex.normSq_eq_norm_sq]; change Complex.normSq (13 / 10) = 169 / 100; norm_num
  have hs : ∀ k : Fin 2, ‖staleW1 k 0 + staleW1 k 1‖ ^ 2 = 169 / 25 := fun k ↦ by
    rw [← Complex.normSq_eq_norm_sq]; change Complex.normSq (13 / 10 + 13 / 10) = 169 / 25
    norm_num
  rw [hpBS, hpA, hw, hw, hw, hw, hs, hs]
  norm_num

private lemma stale_w1_psi1_feasible :
    IsFeasibleMerged staleCounterNet ⟨staleW1, stalePsi1⟩ := by
  have hpsi1 : stalePsi1 = fun _ ↦ ((793 / 388 : ℝ) : ℂ) := rfl
  rw [isFeasibleMerged_def, bsPowerUsed_def, Fin.sum_univ_two, euclideanNormSq_def,
    euclideanNormSq_def, Fin.sum_univ_two, Fin.sum_univ_two, hpsi1,
    stale_risReflectPowerUsed_const]
  have hpBS : staleCounterNet.pBSMax = 10 := rfl
  have hpA : staleCounterNet.pAMax = 50 := rfl
  have hw : ∀ (k m : Fin 2), ‖staleW1 k m‖ ^ 2 = 169 / 100 := fun k m ↦ by
    rw [← Complex.normSq_eq_norm_sq]; change Complex.normSq (13 / 10) = 169 / 100; norm_num
  have hs : ∀ k : Fin 2, ‖staleW1 k 0 + staleW1 k 1‖ ^ 2 = 169 / 25 := fun k ↦ by
    rw [← Complex.normSq_eq_norm_sq]; change Complex.normSq (13 / 10 + 13 / 10) = 169 / 25
    norm_num
  rw [hpBS, hpA, hw, hw, hw, hw, hs, hs]
  norm_num

private lemma stale_precodingQuadMat_mulVec :
    (precodingQuadMat staleCounterNet stalePsi0 staleVarpi1).mulVec (stackPrecoding staleW1) =
      precodingLinearVec staleCounterNet stalePsi0 staleRho1 staleVarpi1 := by
  have hpsi0 : stalePsi0 = fun _ ↦ ((2 : ℝ) : ℂ) := rfl
  have hv0 : ‖staleVarpi1 0‖ ^ 2 = 4 / 169 := by
    rw [← Complex.normSq_eq_norm_sq]; change Complex.normSq (2 / 13) = 4 / 169; norm_num
  have hv1 : ‖staleVarpi1 1‖ ^ 2 = 64 / 1521 := by
    rw [← Complex.normSq_eq_norm_sq]; change Complex.normSq (8 / 39) = 64 / 1521; norm_num
  ext ⟨k, m⟩
  rw [precodingQuadMat_def, kronecker_one_mulVec_stackPrecoding, precodingLinearVec_apply,
    Fin.sum_univ_two, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hpsi0]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.vecMulVec_apply, staleCounterNet_equivChannel_zero,
    staleCounterNet_equivChannel_one, staleCounterNet_equivChannelConj_zero,
    staleCounterNet_equivChannelConj_one, hv0, hv1]
  have hw : ∀ (i j : Fin 2), staleW1 i j = 13 / 10 := fun _ _ ↦ rfl
  rw [hw, hw]
  fin_cases k
  · dsimp only [Fin.zero_eta, Fin.isValue]
    rw [staleCounterNet_equivChannel_zero]
    have hr : staleRho1 0 = 0 := rfl
    have hv : staleVarpi1 0 = 2 / 13 := rfl
    rw [hr, hv]; push_cast; norm_num
  · dsimp only [Fin.mk_one, Fin.isValue]
    rw [staleCounterNet_equivChannel_one]
    have hr : staleRho1 1 = 3 := rfl
    have hv : staleVarpi1 1 = 8 / 39 := rfl
    rw [hr, hv, show (1 + 3 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    push_cast; norm_num

private lemma stale_w1_opt (w' : Fin 2 → Fin 2 → ℂ)
    (_ : IsFeasibleP2 staleCounterNet stalePsi0 w') :
    precodingQCQPObj staleCounterNet stalePsi0 staleRho1 staleVarpi1 w' ≤
      precodingQCQPObj staleCounterNet stalePsi0 staleRho1 staleVarpi1 staleW1 := by
  rw [precodingQCQPObj_def, precodingQCQPObj_def]
  exact concaveQuad_le_of_mulVec_eq
    (posSemidef_precodingQuadMat staleCounterNet stalePsi0 staleVarpi1)
    stale_precodingQuadMat_mulVec (stackPrecoding w')

private lemma stale_G_mulVec_w1 (j : Fin 2) :
    staleCounterNet.G.mulVec (staleW1 j) = fun _ ↦ 13 / 10 := by
  ext n
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  change (1 / 2 : ℂ) * (13 / 10) + (1 / 2 : ℂ) * (13 / 10) = 13 / 10
  norm_num

private lemma stale_risQuadMat_mulVec :
    (risQuadMat staleCounterNet staleW1 staleVarpi1).mulVec stalePsi1 =
      risLinearVec staleCounterNet staleW1 staleRho1 staleVarpi1 := by
  have hv0 : ‖staleVarpi1 0‖ ^ 2 = 4 / 169 := by
    rw [← Complex.normSq_eq_norm_sq]; change Complex.normSq (2 / 13) = 4 / 169; norm_num
  have hv1 : ‖staleVarpi1 1‖ ^ 2 = 64 / 1521 := by
    rw [← Complex.normSq_eq_norm_sq]; change Complex.normSq (8 / 39) = 64 / 1521; norm_num
  have hσv : staleCounterNet.σvSq = 1 := rfl
  have hr0 : Real.sqrt (1 + staleRho1 0) = 1 := by
    change Real.sqrt (1 + 0) = 1; norm_num
  have hr1 : Real.sqrt (1 + staleRho1 1) = 2 := by
    change Real.sqrt (1 + 3) = 2
    rw [show (1 + 3 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  ext n
  rw [risQuadMat_def, risLinearVec_def]
  simp only [stale_G_mulVec_w1, Fin.sum_univ_two, Fin.isValue, hv0, hv1, hσv, hr0, hr1,
    Matrix.diagonal_mul_diagonal, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
    Matrix.diagonal_apply]
  fin_cases n <;>
    · dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, staleCounterNet, staleW1, stalePsi1,
        staleVarpi1]
      simp only [Fin.isValue, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide,
        show (1 : Fin 2) ≠ 0 by decide]
      push_cast
      norm_num

private lemma stale_psi1_opt (ψ' : Fin 2 → ℂ)
    (_ : IsFeasibleP3 staleCounterNet staleW1 ψ') :
    risQCQPObj staleCounterNet staleW1 staleRho1 staleVarpi1 ψ' ≤
      risQCQPObj staleCounterNet staleW1 staleRho1 staleVarpi1 stalePsi1 := by
  rw [risQCQPObj_def, risQCQPObj_def]
  exact concaveQuad_le_of_mulVec_eq
    (posSemidef_risQuadMat staleCounterNet staleW1 staleVarpi1)
    stale_risQuadMat_mulVec ψ'

private lemma stale_sumRate_decrease :
    sumRateMerged staleCounterNet ⟨staleW1, stalePsi1⟩ <
      sumRateMerged staleCounterNet ⟨staleW0, stalePsi0⟩ := by
  have herase0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by ext j; fin_cases j <;> simp
  have herase1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by ext j; fin_cases j <;> simp
  have hσv : staleCounterNet.σvSq = 1 := rfl
  have hσ : staleCounterNet.σSq = 4 := rfl
  have hpsi0 : stalePsi0 = fun _ ↦ ((2 : ℝ) : ℂ) := rfl
  have hpsi1 : stalePsi1 = fun _ ↦ ((793 / 388 : ℝ) : ℂ) := rfl
  have hrate0 : sumRateMerged staleCounterNet ⟨staleW0, stalePsi0⟩ =
      Real.logb 2 (169 / 60) := by
    rw [sumRateMerged_def, Fin.sum_univ_two, userSINR_def, userSINR_def,
      userInterferencePlusNoise_def, userInterferencePlusNoise_def, herase0, herase1,
      Finset.sum_singleton, Finset.sum_singleton, hσv, hσ, hpsi0]
    simp only [dotProduct, Fin.sum_univ_two, Fin.isValue,
      staleCounterNet_equivChannelConj_zero, staleCounterNet_equivChannelConj_one,
      staleCounterNet_risNoiseGainSq_zero, staleCounterNet_risNoiseGainSq_one]
    have hw00 : staleW0 0 0 = 1 := rfl
    have hw01 : staleW0 0 1 = 1 := rfl
    have hw10 : staleW0 1 0 = 1 / 2 := rfl
    have hw11 : staleW0 1 1 = 1 / 2 := rfl
    rw [hw00, hw01, hw10, hw11]
    have hn00 : ‖(((1 + 2 / 2 : ℝ) : ℂ)) * 1 + (((1 + 2 / 2 : ℝ) : ℂ)) * 1‖ ^ 2 = (16 : ℝ) := by
      rw [← Complex.normSq_eq_norm_sq]; push_cast; norm_num
    have hn01 : ‖(((1 + 2 / 2 : ℝ) : ℂ)) * (1 / 2) + (((1 + 2 / 2 : ℝ) : ℂ)) * (1 / 2)‖ ^ 2 =
        (4 : ℝ) := by
      rw [← Complex.normSq_eq_norm_sq]; push_cast; norm_num
    have hn11 : ‖(((1 / 4 + 2 / 4 : ℝ) : ℂ)) * (1 / 2) +
        (((1 / 4 + 2 / 4 : ℝ) : ℂ)) * (1 / 2)‖ ^ 2 = (9 / 16 : ℝ) := by
      rw [← Complex.normSq_eq_norm_sq]; push_cast; norm_num
    have hn10 : ‖(((1 / 4 + 2 / 4 : ℝ) : ℂ)) * 1 + (((1 / 4 + 2 / 4 : ℝ) : ℂ)) * 1‖ ^ 2 =
        (9 / 4 : ℝ) := by
      rw [← Complex.normSq_eq_norm_sq]; push_cast; norm_num
    rw [hn00, hn01, hn11, hn10,
      show (1 : ℝ) + 16 / (4 + 2 ^ 2 / 2 * 1 + 4) = 13 / 5 by norm_num,
      show (1 : ℝ) + (9 / 16) / (9 / 4 + 2 ^ 2 / 8 * 1 + 4) = 13 / 12 by norm_num,
      ← Real.logb_mul (by norm_num) (by norm_num)]
    norm_num
  have hrate1 : sumRateMerged staleCounterNet ⟨staleW1, stalePsi1⟩ =
      Real.logb 2 (76335642056317136 / 28658261293557609) := by
    rw [sumRateMerged_def, Fin.sum_univ_two, userSINR_def, userSINR_def,
      userInterferencePlusNoise_def, userInterferencePlusNoise_def, herase0, herase1,
      Finset.sum_singleton, Finset.sum_singleton, hσv, hσ, hpsi1]
    simp only [dotProduct, Fin.sum_univ_two, Fin.isValue,
      staleCounterNet_equivChannelConj_zero, staleCounterNet_equivChannelConj_one,
      staleCounterNet_risNoiseGainSq_zero, staleCounterNet_risNoiseGainSq_one]
    have hw : ∀ (k m : Fin 2), staleW1 k m = 13 / 10 := fun _ _ ↦ rfl
    rw [hw, hw, hw, hw]
    have hn0 : ‖(((1 + (793 / 388 : ℝ) / 2 : ℝ) : ℂ)) * (13 / 10) +
        (((1 + (793 / 388 : ℝ) / 2 : ℝ) : ℂ)) * (13 / 10)‖ ^ 2 =
        (416037609 / 15054400 : ℝ) := by
      rw [← Complex.normSq_eq_norm_sq]; push_cast; norm_num
    have hn1 : ‖(((1 / 4 + (793 / 388 : ℝ) / 4 : ℝ) : ℂ)) * (13 / 10) +
        (((1 / 4 + (793 / 388 : ℝ) / 4 : ℝ) : ℂ)) * (13 / 10)‖ ^ 2 =
        (235714609 / 60217600 : ℝ) := by
      rw [← Complex.normSq_eq_norm_sq]; push_cast; norm_num
    rw [hn0, hn1,
      show (1 : ℝ) + (416037609 / 15054400) /
          (416037609 / 15054400 + (793 / 388) ^ 2 / 2 * 1 + 4) =
          102637252 / 56410851 by norm_num,
      show (1 : ℝ) + (235714609 / 60217600) /
          (235714609 / 60217600 + (793 / 388) ^ 2 / 8 * 1 + 4) =
          743742068 / 508027459 by norm_num,
      ← Real.logb_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hrate1, hrate0]
  exact Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)

/-- **Counterexample to monotone `sumRateMerged` ascent under single-step `optRho`**:
there exists a non-degenerate 2-antenna, 2-user, 2-element `ActiveRISNetwork 2 2 2` with
$\sigma_v^2 > 0$, $P_{\mathrm{BS}}^{\max} > 0$, $P_{\mathrm{A}}^{\max} > 0$, all channel entries
$G_{n,m}, h_{k,m}, f_{k,n}$ non-zero, and a valid `Algo1CoordinateTrajectory` with active RIS
amplification $\|\psi_n^{(0)}\| > 1$ and $\|\psi_n^{(1)}\| > 1$ on every element, along which
`surrogateSumRate` strictly increases at $t = 0$ while `sumRateMerged` strictly decreases
(`sumRateMerged net ⟨traj.w 1, traj.ψ 1⟩ < sumRateMerged net ⟨traj.w 0, traj.ψ 0⟩`). -/
theorem exists_algo1Coordinate_sumRate_decrease :
    ∃ (net : ActiveRISNetwork 2 2 2) (traj : Algo1CoordinateTrajectory net),
      0 < net.σvSq ∧ 0 < net.pBSMax ∧ 0 < net.pAMax ∧
      (∀ n m, net.G n m ≠ 0) ∧ (∀ k m, net.h k m ≠ 0) ∧ (∀ k n, net.f k n ≠ 0) ∧
      (∀ n, 1 < ‖traj.ψ 0 n‖) ∧ (∀ n, 1 < ‖traj.ψ 1 n‖) ∧
      surrogateSumRate net ⟨traj.w 0, traj.ψ 0⟩ (traj.ρ 0) (traj.ϖ 0) <
        surrogateSumRate net ⟨traj.w 1, traj.ψ 1⟩ (traj.ρ 1) (traj.ϖ 1) ∧
      sumRateMerged net ⟨traj.w 1, traj.ψ 1⟩ <
        sumRateMerged net ⟨traj.w 0, traj.ψ 0⟩ := by
  have hσv : 0 < staleCounterNet.σvSq := by change (0 : ℝ) < 1; norm_num
  have hρ0_gt : ∀ k : Fin 2, -1 < staleRho0 k := fun _ ↦ by change (-1 : ℝ) < 0; norm_num
  have hρ1_gt : ∀ k : Fin 2, -1 < staleRho1 k := by
    rw [← stale_optRho_eq]; exact optRho_gt_neg_one _ _ _
  obtain ⟨tail, htail_w0, htail_ψ0, htail_ρ0, htail_ϖ0⟩ :=
    exists_algo1CoordinateTrajectory staleCounterNet hσv staleW1 stalePsi1 staleRho1 staleVarpi1
      stale_w1_psi1_feasible hρ1_gt
  let traj : Algo1CoordinateTrajectory staleCounterNet := {
    w := fun t ↦ match t with | 0 => staleW0 | s + 1 => tail.w s
    ψ := fun t ↦ match t with | 0 => stalePsi0 | s + 1 => tail.ψ s
    ρ := fun t ↦ match t with | 0 => staleRho0 | s + 1 => tail.ρ s
    ϖ := fun t ↦ match t with | 0 => staleVarpi0 | s + 1 => tail.ϖ s
    init_feasible := stale_w0_feasible
    init_rho := hρ0_gt
    ρ_update := fun t ↦ by
      cases t with
      | zero => exact htail_ρ0.trans stale_optRho_eq.symm
      | succ s => exact tail.ρ_update s
    ϖ_update := fun t ↦ by
      cases t with
      | zero =>
          change tail.ϖ 0 = optAuxWeight staleCounterNet ⟨staleW0, stalePsi0⟩ (tail.ρ 0)
          rw [htail_ϖ0, htail_ρ0, stale_optAuxWeight_eq]
      | succ s => exact tail.ϖ_update s
    w_feasible := fun t ↦ by
      cases t with
      | zero =>
          change IsFeasibleP2 staleCounterNet stalePsi0 (tail.w 0)
          rw [htail_w0]
          exact (isFeasibleMerged_iff_isFeasibleP2 _ _ _).mp stale_w1_psi0_feasible
      | succ s => exact tail.w_feasible s
    w_opt := fun t w' hw' ↦ by
      cases t with
      | zero =>
          change precodingQCQPObj staleCounterNet stalePsi0 (tail.ρ 0) (tail.ϖ 0) w' ≤
            precodingQCQPObj staleCounterNet stalePsi0 (tail.ρ 0) (tail.ϖ 0) (tail.w 0)
          rw [htail_ρ0, htail_ϖ0, htail_w0]
          exact stale_w1_opt w' hw'
      | succ s => exact tail.w_opt s w' hw'
    ψ_feasible := fun t ↦ by
      cases t with
      | zero =>
          change IsFeasibleP3 staleCounterNet (tail.w 0) (tail.ψ 0)
          rw [htail_w0, htail_ψ0]
          exact (isFeasibleMerged_iff_isFeasibleP3 _ _ _).mp stale_w1_psi1_feasible
      | succ s => exact tail.ψ_feasible s
    ψ_opt := fun t ψ' hψ' ↦ by
      cases t with
      | zero =>
          change IsFeasibleP3 staleCounterNet (tail.w 0) ψ' at hψ'
          change risQCQPObj staleCounterNet (tail.w 0) (tail.ρ 0) (tail.ϖ 0) ψ' ≤
            risQCQPObj staleCounterNet (tail.w 0) (tail.ρ 0) (tail.ϖ 0) (tail.ψ 0)
          rw [htail_w0] at hψ' ⊢
          rw [htail_ρ0, htail_ϖ0, htail_ψ0]
          exact stale_psi1_opt ψ' hψ'
      | succ s => exact tail.ψ_opt s ψ' hψ'
  }
  have hsurr_lt :
      surrogateSumRate staleCounterNet ⟨traj.w 0, traj.ψ 0⟩ (traj.ρ 0) (traj.ϖ 0) <
        surrogateSumRate staleCounterNet ⟨traj.w 1, traj.ψ 1⟩ (traj.ρ 1) (traj.ϖ 1) := by
    change surrogateSumRate staleCounterNet ⟨staleW0, stalePsi0⟩ staleRho0 staleVarpi0 <
      surrogateSumRate staleCounterNet ⟨tail.w 0, tail.ψ 0⟩ (tail.ρ 0) (tail.ϖ 0)
    rw [htail_w0, htail_ψ0, htail_ρ0, htail_ϖ0]
    have hstep1_lt :
        surrogateSumRate staleCounterNet ⟨staleW0, stalePsi0⟩ staleRho0 staleVarpi0 <
          surrogateSumRate staleCounterNet ⟨staleW0, stalePsi0⟩ staleRho1 staleVarpi0 := by
      have hle := surrogateSumRate_le_optRho staleCounterNet ⟨staleW0, stalePsi0⟩
        (ρ := staleRho0) hρ0_gt staleVarpi0
      rw [stale_optRho_eq] at hle
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      rw [← stale_optRho_eq] at heq
      have hfun := (surrogateSumRate_eq_optRho_iff staleCounterNet ⟨staleW0, stalePsi0⟩
        hρ0_gt staleVarpi0).mp heq
      rw [stale_optRho_eq] at hfun
      have h1 := congrFun hfun 1
      change (0 : ℝ) = 3 at h1
      norm_num at h1
    have hstep2 := surrogateSumRate_le_optVarpi staleCounterNet ⟨staleW0, stalePsi0⟩
      (ρ := staleRho1) hρ1_gt staleVarpi0
    rw [stale_optAuxWeight_eq] at hstep2
    have hstep3 :
        surrogateSumRate staleCounterNet ⟨staleW0, stalePsi0⟩ staleRho1 staleVarpi1 ≤
          surrogateSumRate staleCounterNet ⟨staleW1, stalePsi0⟩ staleRho1 staleVarpi1 := by
      rw [surrogateSumRate_eq_precodingQCQPObj, surrogateSumRate_eq_precodingQCQPObj]
      exact add_le_add (stale_w1_opt staleW0
        ((isFeasibleMerged_iff_isFeasibleP2 _ _ _).mp stale_w0_feasible)) le_rfl
    have hstep4 :
        surrogateSumRate staleCounterNet ⟨staleW1, stalePsi0⟩ staleRho1 staleVarpi1 ≤
          surrogateSumRate staleCounterNet ⟨staleW1, stalePsi1⟩ staleRho1 staleVarpi1 := by
      rw [surrogateSumRate_eq_risQCQPObj, surrogateSumRate_eq_risQCQPObj]
      exact add_le_add (stale_psi1_opt stalePsi0
        ((isFeasibleMerged_iff_isFeasibleP3 _ _ _).mp stale_w1_psi0_feasible)) le_rfl
    exact lt_of_lt_of_le hstep1_lt ((hstep2.trans hstep3).trans hstep4)
  have hdec : sumRateMerged staleCounterNet ⟨traj.w 1, traj.ψ 1⟩ <
      sumRateMerged staleCounterNet ⟨traj.w 0, traj.ψ 0⟩ := by
    change sumRateMerged staleCounterNet ⟨tail.w 0, tail.ψ 0⟩ <
      sumRateMerged staleCounterNet ⟨staleW0, stalePsi0⟩
    rw [htail_w0, htail_ψ0]
    exact stale_sumRate_decrease
  refine ⟨staleCounterNet, traj, hσv, by change (0 : ℝ) < 10; norm_num,
    by change (0 : ℝ) < 50; norm_num,
    fun _ _ ↦ by change (1 / 2 : ℂ) ≠ 0; norm_num,
    fun k _ ↦ by fin_cases k <;> simp [staleCounterNet],
    fun k _ ↦ by fin_cases k <;> simp [staleCounterNet],
    fun n ↦ ?_, fun n ↦ ?_, hsurr_lt, hdec⟩
  · change (1 : ℝ) < ‖((2 : ℝ) : ℂ)‖
    rw [Complex.norm_real, Real.norm_eq_abs]; norm_num
  · change (1 : ℝ) < ‖tail.ψ 0 n‖
    rw [htail_ψ0]
    change (1 : ℝ) < ‖((793 / 388 : ℝ) : ℂ)‖
    rw [Complex.norm_real, Real.norm_eq_abs]; norm_num

end Papers.arxiv_2301_00161

